import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033720928) (lf 57349) (lf 57349)) (lf 127005338427527) (lf 5436399625) (lf 1071986469257216176)) (node (node (lf 92368641532036) (lf 14362001475) (lf 92368641532036) (lf 92368641532036)) (lf 16040452239) (lf 14698586323) (lf 3293455)) (node (lf 117110136283269) (lf 136352328237224) (lf 53332690034775) (lf 3547567)) (node (lf 1302559) (lf 106115691372719) (lf 1612349146718330918) (lf 3441023))) (node (node (node (lf 1409392645) (lf 13087604776) (lf 1409392645) (lf 1409392645)) (lf 11342766217) (lf 1925327) (lf 696373)) (node (node (lf 87420906365063) (lf 123159530176596) (lf 87420906365063) (lf 87420906365063)) (lf 97318390276241) (lf 1761367) (lf 3375389)) (node (lf 118209782145171) (lf 35738222026781) (lf 123710025195679) (lf 3293515)) (node (lf 88521357631633) (lf 9371810785588483047582) (lf 8121032745) (lf 86871887822876))) (node (node (node (lf 1543577607) (lf 123157382692916) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 5436465223) (lf 16980590828)) (node (node (lf 7674638256168252850316) (lf 15772418144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 123709622509781) (lf 3457321)) (node (lf 10404369013426366930962) (lf 106115557138605) (lf 9371954918371161129118) (lf 3375457)) (node (lf 1368227) (lf 1630403) (lf 2056427) (lf 139648446742556))) (node (node (node (lf 1122313) (lf 136351656640566) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 8781650092566125265038) (lf 3162371)) (node (node (lf 3556941843) (lf 139654620758136) (lf 3556941843) (lf 3556941843)) (lf 12819292327) (lf 1126021967331868826) (lf 3424565)) (node (lf 10478164980977407000588) (lf 69823350956091) (lf 15906660549) (lf 3342703)) (node (lf 1368103) (lf 6912925767) (lf 69826438094895) (lf 11274616867)))) (node (node (node (node (lf 1335429) (lf 1335403) (lf 1335429) (lf 1335429)) (lf 8486322021408760414342) (lf 1477224662940811272) (lf 2056419)) (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 26941189333009) (lf 14698569875) (lf 3522833)) (node (lf 3691175955) (lf 4094124059) (lf 69825498701911) (lf 3293509)) (node (lf 10551960982613777399822) (lf 140200686117039) (lf 128108608413863) (lf 9663963152))) (node (node (node (lf 4630814725) (lf 126455112319016) (lf 4630814725) (lf 4630814725)) (lf 15637815465) (lf 5436448837) (lf 16712007896)) (node (node (lf 113811198713999) (lf 136353669906516) (lf 113811198713999) (lf 113811198713999)) (lf 11879686289) (lf 1540282755446259734) (lf 3490079)) (node (lf 118209782145159) (lf 68723839311925) (lf 140202833862863) (lf 3391829)) (node (lf 123705863954577) (lf 1441187619047702576) (lf 16712016103) (lf 98966515908636))) (node (node (node (lf 4765048839) (lf 136351522422836) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 6375989319) (lf 16980476092)) (node (node (lf 1543675923) (lf 15435915366) (lf 1543675923) (lf 1543675923)) (lf 103915996995749) (lf 123159866687700) (lf 3195179)) (node (lf 120407194837147) (lf 139101174472877) (lf 1585320401457348688) (lf 3514795)) (node (lf 29140078370853) (lf 5704884293) (lf 1941709) (lf 98966650126366))) (node (node (node (lf 2751537159) (lf 13087801408) (lf 2751537159) (lf 2751537159)) (lf 3154436111) (lf 53331750395921) (lf 3252619)) (node (lf 5704491029) (lf 12953510069) (lf 68725718605853) (lf 3424567)) (node (lf 88521223397525) (lf 35738356146207) (lf 15906414757) (lf 3424633)) (node (lf 56628540203047) (lf 56630687883271) (lf 16040911023) (lf 12214255651)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (lf 10920688686960707141640) (lf 647245) (lf 1859763)) (node (node (lf 112711552966797) (lf 1597547) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605713) (lf 1531274456545656852) (lf 3375385)) (node (lf 5838725143) (lf 12819325107) (lf 69825498701855) (lf 3424585)) (node (lf 122606352326811) (lf 140200551866527) (lf 1071984270166999206) (lf 105562780467216))) (node (node (node (lf 11074117765) (lf 138549740404776) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318609442) (lf 6241755205) (lf 17114816731)) (node (node (lf 44533509398537) (lf 126458199326806) (lf 44533509398537) (lf 44533509398537)) (lf 12953460881) (lf 122610110881943) (lf 3326245)) (node (lf 153933104447496) (lf 68723570810909) (lf 122610245099679) (lf 3473751)) (node (lf 123708011454621) (lf 12953575585) (lf 1908905) (lf 13087506460))) (node (node (node (lf 11208302727) (lf 12214362166) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 16040730831) (lf 210015244632126)) (node (node (lf 10403094675) (lf 139653412798566) (lf 10403094675) (lf 10403094675)) (lf 846776247694688404) (lf 1794139) (lf 3326251)) (node (lf 120407194820755) (lf 139100905971869) (lf 123710025179345) (lf 3457383)) (node (lf 95119098552453) (lf 14295867589) (lf 15906480301) (lf 116558836432926))) (node (node (node (lf 2751602697) (lf 126456722931776) (lf 2751602697) (lf 2751602697)) (lf 91277957943850287122137102) (lf 123709085573265) (lf 3350935)) (node (lf 29139004465157) (lf 16711688375) (lf 68725987057741) (lf 3277117)) (node (lf 103914654638229) (lf 69823216705567) (lf 129757540286628) (lf 3539321)) (node (lf 100617059377319) (lf 127007486173319) (lf 140203773452495) (lf 548899)))) (node (node (node (node (lf 1089541) (lf 98967321215016) (lf 1089541) (lf 1089541)) (lf 10920940892388331913224) (lf 1794253) (lf 991317)) (node (node (lf 1171471) (lf 16913031292) (lf 1171471) (lf 1171471)) (lf 11879702697) (lf 118761551708308) (lf 3490073)) (node (lf 47832447049751) (lf 16845856923) (lf 69825364418591) (lf 3162443)) (node (lf 8191210140627843104918) (lf 140200551768223) (lf 1908841) (lf 123154966773776))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 13758931085) (lf 2072701)) (node (node (lf 114910844559501) (lf 138552827412566) (lf 114910844559501) (lf 114910844559501)) (lf 12148170899) (lf 999917878962176150) (lf 3326247)) (node (lf 18790645768) (lf 139101174472891) (lf 140202699579551) (lf 3293533)) (node (lf 1335331) (lf 1597507) (lf 909419) (lf 126454307012636))) (node (node (node (lf 11208417415) (lf 123157516910646) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 13893165199) (lf 140204511707326)) (node (node (lf 14161240211) (lf 16913358972) (lf 14161240211) (lf 14161240211)) (lf 170428463505430) (lf 16846151899) (lf 3244337)) (node (lf 981886983818403986) (lf 9298010295745849426076) (lf 123709957996704) (lf 3309933)) (node (lf 11342749829) (lf 954875284410613892) (lf 139104127393965) (lf 10604077086))) (node (node (node (lf 92918464454791) (lf 138551351017536) (lf 92918464454791) (lf 92918464454791)) (lf 12819226791) (lf 14027432081) (lf 3547567)) (node (lf 117110136283283) (lf 16711590057) (lf 68725718491165) (lf 3440961)) (node (lf 846764701413228692) (lf 69823216607263) (lf 61029942616103) (lf 3416479)) (node (lf 127005875314855) (lf 1035941177349128326) (lf 9372022478413690945710) (lf 14228414548))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874339) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298439) (lf 7047012361) (lf 130857723101360)) (node (node (lf 1155085) (lf 14362894422) (lf 1155085) (lf 1155085)) (lf 8781505959783715618958) (lf 14295916691) (lf 3326223)) (node (lf 810733704834072708) (lf 136352328220840) (lf 69825498701915) (lf 3178821)) (node (lf 52228882882575) (lf 106115691372703) (lf 1612345848116068390) (lf 3506559))) (node (node (node (lf 2483134469) (lf 116559507521576) (lf 2483134469) (lf 2483134469)) (lf 11879653541) (lf 1794243) (lf 2039929)) (node (node (lf 96216999387271) (lf 126458065109076) (lf 96216999387271) (lf 96216999387271)) (lf 11879686313) (lf 188022797295686) (lf 3391773)) (node (lf 100615985488007) (lf 68723839311931) (lf 123710025162959) (lf 3342667)) (node (lf 106113677910173) (lf 1581121) (lf 1908967) (lf 10469269532))) (node (node (node (lf 2617319431) (lf 126455917625396) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 6376005711) (lf 139105000063164)) (node (node (lf 7674638256168252850312) (lf 136354475212896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33538661720085) (lf 136903762043093) (lf 3506473)) (node (lf 10404369013426501148690) (lf 106115557138589) (lf 1843297) (lf 3408225)) (node (lf 1466531) (lf 1728707) (lf 1941613) (lf 10603487262))) (node (node (node (lf 1140924423) (lf 138550679928886) (lf 1140924423) (lf 1140924423)) (lf 3288719375) (lf 1712209) (lf 3187075)) (node (node (lf 5704425491) (lf 139654889193596) (lf 5704425491) (lf 5704425491)) (lf 12819292311) (lf 53332555817045) (lf 3506485)) (node (lf 10478164998020038606868) (lf 35738356211759) (lf 15235326117) (lf 3482023)) (node (lf 56628003282983) (lf 5839052807) (lf 13503516619794991923246) (lf 11275624488)))) (node (node (node (node (lf 1597573) (lf 1925283) (lf 1597573) (lf 1597573)) (lf 8486322024707295297670) (lf 1477237857080344584) (lf 2056403)) (node (node (lf 112710479126669) (lf 15436636262) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622097) (lf 8043744303020015894674) (lf 3227925)) (node (lf 5838659603) (lf 12819341499) (lf 53332690001951) (lf 3342661)) (node (lf 10551960982613777367054) (lf 140200686117023) (lf 127008828350631) (lf 92368640737296))) (node (node (node (lf 9463472261) (lf 11275165736) (lf 9463472261) (lf 9463472261)) (lf 15637749897) (lf 6241787981) (lf 17114833147)) (node (node (lf 96217938911367) (lf 138552693194836) (lf 96217938911367) (lf 96217938911367)) (lf 106114751733905) (lf 1540282755446259734) (lf 3522847)) (node (lf 819742003734659206) (lf 35738221912093) (lf 123710025097375) (lf 3539285)) (node (lf 123708011454623) (lf 175926223028284) (lf 15638257833) (lf 100066027552796))) (node (node (node (lf 79187223900077411688054791) (lf 138550545711156) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12685025453) (lf 7449862223) (lf 2089087)) (node (node (lf 1812111379) (lf 15772467302) (lf 1812111379) (lf 1812111379)) (lf 12685058213) (lf 136354006221012) (lf 3244331)) (node (lf 102814874558611) (lf 139101174472861) (lf 193520556818524) (lf 3539297)) (node (lf 24741763391493) (lf 5167947781) (lf 1941677) (lf 100066161770526))) (node (node (node (lf 1140924421) (lf 116561118134336) (lf 1140924421) (lf 1140924421)) (lf 7449468967) (lf 6510223377) (lf 3260675)) (node (lf 3556941829) (lf 12282405033) (lf 53332555767885) (lf 3473719)) (node (lf 103914654638235) (lf 69823350956079) (lf 129757943185604) (lf 3449251)) (node (lf 56628540137479) (lf 98531217821735768159698950) (lf 17114718415) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (lf 10920940892388331929636) (lf 12175328519692063703106) (lf 1728691)) (node (node (lf 774704907479523460) (lf 16643981379) (lf 774704907479523460) (lf 774704907479523460)) (lf 35737416572945) (lf 119311307530437) (lf 3408153)) (node (lf 3691175943) (lf 12819325083) (lf 69825364451415) (lf 3457353)) (node (lf 105014032031887) (lf 105015642808479) (lf 1044962122311188646) (lf 9664225296))) (node (node (node (lf 13221601413) (lf 139649252048936) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 14027432133) (lf 17114816699)) (node (node (lf 10035244958226898321416) (lf 14362173526) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 7084346957107568115856) (lf 119311441649815) (lf 3211559)) (node (lf 18790662164) (lf 95509714816837451367415836) (lf 140202699612319) (lf 3490135)) (node (lf 123708011454609) (lf 12953559217) (lf 16712016041) (lf 116558702215196))) (node (node (node (lf 13355786375) (lf 13087719478) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 14027448463) (lf 210015244501054)) (node (node (lf 12013707411) (lf 16643981419) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 6376104027) (lf 3457327)) (node (lf 120409073901723) (lf 139100905906333) (lf 123709622460577) (lf 3506535)) (node (lf 11611218085) (lf 117111747289221) (lf 16980484301) (lf 117658348077086))) (node (node (node (lf 139273) (lf 12885778496) (lf 139273) (lf 139273)) (lf 11879702695) (lf 14027448465) (lf 3449251)) (node (lf 83418980840616371454885892) (lf 16711606441) (lf 53332555702301) (lf 3350935)) (node (lf 103914386137229) (lf 34638307647519) (lf 129757942939812) (lf 3187075)) (node (lf 96218610196615) (lf 127008023044231) (lf 140203773452463) (lf 1335363)))) (node (node (node (node (lf 872488965) (lf 100066832859176) (lf 872488965) (lf 872488965)) (lf 97318121824421) (lf 1925325) (lf 991285)) (node (node (lf 17043571204103) (lf 17046683715) (lf 17043571204103) (lf 17043571204103)) (lf 106114751783057) (lf 972894631594852500) (lf 3522841)) (node (lf 84023517546408279781031942) (lf 9224227824150620029082) (lf 105785658223678075989245982) (lf 3195211)) (node (lf 8191210140627843104910) (lf 7084410014100092207262) (lf 8121032807) (lf 136349106503696))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925295) (lf 15906480269) (lf 8389369917)) (node (node (lf 6493974569610265067656) (lf 139652339056726) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550856883) (lf 972895731106496662) (lf 3375401)) (node (lf 1269787) (lf 103916399665309) (lf 140202699514015) (lf 3342685)) (node (lf 303139) (lf 565315) (lf 1941739) (lf 10469859356))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 16040845519) (lf 140204511576254)) (node (node (lf 7748434236364146507923) (lf 17046683755) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 170427993604118) (lf 14967070875) (lf 3309873)) (node (lf 981886983952621714) (lf 1564735) (lf 1013431976446263456) (lf 3211631)) (node (lf 12148121765) (lf 1630279) (lf 1957999) (lf 136350046027806))) (node (node (node (lf 92918464454789) (lf 139650862661696) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 15101206673) (lf 3383707)) (node (lf 99516339626117) (lf 16711688361) (lf 105181121531399715726917660) (lf 3473729)) (node (lf 846764701413228684) (lf 106115691405495) (lf 57731273252903) (lf 3539325)) (node (lf 127004935774343) (lf 1035945575395639430) (lf 16040960209) (lf 14362001443))))) (node (node (node (node (node (lf 1106053) (lf 15436374118) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 7047094281) (lf 130857454665904)) (node (node (lf 86321394720901) (lf 15033172035) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 14698602707) (lf 3440913)) (node (lf 1237015) (lf 1531963) (lf 53332690034719) (lf 3227973)) (node (lf 10551960965571011592206) (lf 140200686117047) (lf 13208364209916567142438) (lf 3539327))) (node (node (node (lf 2483200005) (lf 117659019165736) (lf 2483200005) (lf 2483200005)) (lf 11342749833) (lf 1053962173398220994) (lf 25233924200)) (node (node (lf 96217938927759) (lf 14227955796) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766673) (lf 188022797295638) (lf 3440925)) (node (lf 118208171532423) (lf 35738221977645) (lf 140202833862871) (lf 3178833)) (node (lf 123705863954589) (lf 35738356260913) (lf 16712016103) (lf 10940022812))) (node (node (node (lf 2617434119) (lf 12080472116) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 7449747535) (lf 16980590780)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136010772) (lf 136904298930391) (lf 3522857)) (node (lf 87421711769747) (lf 139101174472885) (lf 53332690051153) (lf 3440993)) (node (lf 1859747) (lf 1859779) (lf 1639370194860736556) (lf 10940039198))) (node (node (node (lf 2751537159) (lf 139650191573046) (lf 2751537159) (lf 2751537159)) (lf 7449485359) (lf 6510223439) (lf 3195139)) (node (lf 1946329093) (lf 12282290327) (lf 68725987057755) (lf 3522869)) (node (lf 10478164998020038606860) (lf 35738356211743) (lf 15906709669) (lf 3252619)) (node (lf 56628540153895) (lf 6912794631) (lf 17114718439) (lf 12080021539)))) (node (node (node (node (lf 1204359) (lf 16643981347) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 1477237857751449608) (lf 2056371)) (node (node (lf 112711552868493) (lf 876611) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605737) (lf 1744981) (lf 3277077)) (node (lf 2080563207) (lf 12685107355) (lf 69825498701903) (lf 3227975)) (node (lf 88521357615255) (lf 105015911309471) (lf 131407143297191) (lf 98965710602256))) (node (node (node (lf 11074084997) (lf 15771959336) (lf 11074084997) (lf 11074084997)) (lf 8560081976655523119240) (lf 7315529805) (lf 16980599003)) (node (node (lf 113811198828687) (lf 139652204838996) (lf 113811198828687) (lf 113811198828687)) (lf 12953460905) (lf 119311441748167) (lf 3178789)) (node (lf 1543675913) (lf 68723839311917) (lf 140202833862815) (lf 3359063)) (node (lf 106113677893777) (lf 175926223028272) (lf 136904835915945) (lf 105563585773596))) (node (node (node (lf 9597689991) (lf 139650057355316) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 14027448519) (lf 69826438225983)) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (lf 12148056213) (lf 136354476007638) (lf 3260715)) (node (lf 120407060603027) (lf 103915996946589) (lf 193520556818512) (lf 3359079)) (node (lf 29139809902597) (lf 5704818693) (lf 16980484301) (lf 105563719991326))) (node (node (node (lf 2751537157) (lf 117660629778496) (lf 2751537157) (lf 2751537157)) (lf 4228243471) (lf 12396644407632502292496) (lf 3293443)) (node (lf 5704425477) (lf 16711606453) (lf 68725987057749) (lf 3506487)) (node (lf 86322065875085) (lf 69823350956063) (lf 129757943185572) (lf 3473785)) (node (lf 88859811084653856798556166) (lf 127008023109831) (lf 17114718383) (lf 12885426211)))) (node (node (node (node (lf 1597587) (lf 17046683683) (lf 1597587) (lf 1597587)) (lf 10920940888539839889416) (lf 1695949) (lf 137454121795762)) (node (node (lf 918828891648401540) (lf 16644595832) (lf 918828891648401540) (lf 918828891648401540)) (lf 11215841098488869093392) (lf 119311307415701) (lf 3424537)) (node (lf 5838659591) (lf 16845889723) (lf 52232909938719) (lf 3490121)) (node (lf 7010483411371519295630) (lf 140200551833775) (lf 1071984270166769830) (lf 116557896908816))) (node (node (node (lf 11074183301) (lf 100067638165556) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 15906513101) (lf 16846119099)) (node (node (lf 10035389073414974177288) (lf 15772336214) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12282405043) (lf 118211661586583) (lf 3227943)) (node (lf 153933104447496) (lf 106115557187765) (lf 140202699579599) (lf 3539287)) (node (lf 1008911880453079196) (lf 12953559201) (lf 16712016041) (lf 117658213859356))) (node (node (node (lf 11208351879) (lf 116560447045686) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 14966972615) (lf 1720444884026638398)) (node (node (lf 10403111059) (lf 16644923512) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 6241869851) (lf 3178801)) (node (lf 981871590655615122) (lf 7084401006900703232156) (lf 123709958062288) (lf 3539303)) (node (lf 99517145063557) (lf 13758931077) (lf 16980484269) (lf 123155906297886))) (node (node (node (lf 2751602697) (lf 15772155968) (lf 2751602697) (lf 2751602697)) (lf 12819243183) (lf 15101206733) (lf 3482023)) (node (lf 99516339626131) (lf 12953493673) (lf 68725987057693) (lf 3375425)) (node (lf 6936696433977169445004) (lf 69823216672815) (lf 1892455) (lf 3219847)) (node (lf 127005338443943) (lf 1035945575865442498) (lf 131407143362735) (lf 1597603)))) (node (node (node (node (lf 1409359877) (lf 105564391079976) (lf 1409359877) (lf 1409359877)) (lf 11342766245) (lf 1695939) (lf 1024085)) (node (node (lf 9961593105863934074886) (lf 17047249022) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12953460911) (lf 117112082825364) (lf 3293467)) (node (lf 100615985488019) (lf 1548349) (lf 123710025195735) (lf 3244363)) (node (lf 8191210140627843072142) (lf 9371810785588751548590) (lf 66527500754985) (lf 138548129792016))) (node (node (node (lf 1105927) (lf 116560312827956) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 1062963875027648652) (lf 1711436585126035516)) (node (node (lf 7674566190327676371080) (lf 126458870415456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282388627) (lf 999917878962077846) (lf 3408169)) (node (lf 17044376608787) (lf 139100906021045) (lf 9371954918371161194702) (lf 3211615)) (node (lf 319523) (lf 581699) (lf 1958123) (lf 136349911810076))) (node (node (node (lf 13356032135) (lf 12214689846) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 14966972559) (lf 140203706269886)) (node (node (lf 1220629) (lf 17047576702) (lf 1220629) (lf 1220629)) (lf 1396149973036613654) (lf 14698569883) (lf 3375413)) (node (lf 1286173) (lf 35738356244535) (lf 123709555343520) (lf 3285391)) (node (lf 12148056197) (lf 5839118407) (lf 69826438291535) (lf 138549069316126))) (node (node (node (lf 92368171745412) (lf 14227767363) (lf 92368171745412) (lf 92368171745412)) (lf 16040452263) (lf 1008921229322190992) (lf 3490055)) (node (lf 117108525670533) (lf 105565331554472) (lf 105181121517887267174711324) (lf 3506497)) (node (lf 846763051944411276) (lf 106115691405471) (lf 61029808136231) (lf 3359103)) (node (lf 100617059360903) (lf 5436399685) (lf 130857723298000) (lf 14362632278))))) (node (node (node (node (node (lf 1204357) (lf 1925155) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 1477237857751449668) (lf 129757943038128)) (node (node (lf 112709673787525) (lf 15033983072) (lf 112709673787525) (lf 112709673787525)) (lf 35737416622121) (lf 14430134419) (lf 3457297)) (node (lf 2080563219) (lf 4228358203) (lf 53332690001999) (lf 3260741)) (node (lf 10551960982613777399830) (lf 106115691307167) (lf 131407277777095) (lf 86871082516496))) (node (node (node (lf 4630683653) (lf 123156577386536) (lf 4630683653) (lf 4630683653)) (lf 15637749925) (lf 1679437) (lf 16712016089)) (node (node (lf 113810124972175) (lf 15772319828) (lf 113810124972175) (lf 113810124972175)) (lf 12953460909) (lf 188022327394326) (lf 3522845)) (node (lf 118209782210711) (lf 35738221977629) (lf 123710025162911) (lf 3375445)) (node (lf 106113677910161) (lf 1441187619047702576) (lf 15638257833) (lf 92369446043676))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 5436465167) (lf 139105000063164)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 12148170917) (lf 136904298930389) (lf 3162411)) (node (lf 102815008792731) (lf 106115557073053) (lf 1585320401457348688) (lf 3490145)) (node (lf 1351717) (lf 1613893) (lf 2072813) (lf 92369580261406))) (node (node (node (lf 73735) (lf 12885450816) (lf 73735) (lf 73735)) (lf 4228243495) (lf 6510223437) (lf 3227907)) (node (lf 3557007381) (lf 855784546461073558) (lf 53332555816989) (lf 3359031)) (node (lf 10478164998020038557708) (lf 69823350956087) (lf 15637979301) (lf 3375481)) (node (lf 56627600613383) (lf 56630687948871) (lf 16040911055) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (lf 57727112241161) (lf 1477237857751433224) (lf 1859795)) (node (node (lf 112710479093893) (lf 1925187) (lf 112710479093893) (lf 112710479093893)) (lf 26941055115281) (lf 51132995510293) (lf 3277079)) (node (lf 3691241495) (lf 16845873339) (lf 53332689936415) (lf 3375433)) (node (lf 105014166282395) (lf 140200551866551) (lf 1071984270166999238) (lf 100065222246416))) (node (node (node (lf 10000375941) (lf 136350717116456) (lf 10000375941) (lf 10000375941)) (lf 385069) (lf 5436448781) (lf 16980598971)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 11879653521) (lf 122610110881991) (lf 3309861)) (node (lf 153933104447496) (lf 68723839311901) (lf 140202699612375) (lf 3424599)) (node (lf 123705863938193) (lf 175926223011888) (lf 2040041) (lf 10469531676))) (node (node (node (lf 10134560903) (lf 105565330604086) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 14966989007) (lf 210015244632158)) (node (node (lf 10134659219) (lf 138553901154406) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 136354476007636) (lf 3309867)) (node (lf 120409073885339) (lf 139100905971885) (lf 193520556802128) (lf 3424615)) (node (lf 10773132750418740527108) (lf 11953868503918561476612) (lf 16980484269) (lf 10603749406))) (node (node (node (lf 73733) (lf 123158187999296) (lf 73733) (lf 73733)) (lf 7449600047) (lf 15101206735) (lf 3326211)) (node (lf 5704687637) (lf 12953510057) (lf 53332555767837) (lf 3522871)) (node (lf 103914386186381) (lf 69823216705591) (lf 127558517031076) (lf 3506553)) (node (lf 88859811120685952352403462) (lf 118211393151111) (lf 16040714415) (lf 12886237248)))) (node (node (node (node (lf 873787397950718084) (lf 17046986878) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331929608) (lf 1679555) (lf 1024121)) (node (node (lf 918828892453707908) (lf 16912449603) (lf 918828892453707908) (lf 918828892453707908)) (lf 11215908654132681342992) (lf 118761551708356) (lf 3473689)) (node (lf 5838921751) (lf 12550824091) (lf 69825364418639) (lf 3539273)) (node (lf 8191075032088930599054) (lf 140200551833759) (lf 1071983720075411622) (lf 117657408552976))) (node (node (node (lf 13221666949) (lf 105565196386356) (lf 13221666949) (lf 13221666949)) (lf 1925293) (lf 15906480325) (lf 9372081034554964132026)) (node (node (lf 10035389090457605734408) (lf 136353804124246) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12550840499) (lf 999917878962176198) (lf 3309863)) (node (lf 18790662152) (lf 106115557187741) (lf 122609976598687) (lf 3277149)) (node (lf 1008911880453062800) (lf 869299194305052832) (lf 893035) (lf 123155772080156))) (node (node (node (lf 13355835527) (lf 117659958689846) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 16040714439) (lf 140204511707358)) (node (node (lf 12013756563) (lf 16912449643) (lf 12013756563) (lf 12013756563)) (lf 170428463505446) (lf 14967070931) (lf 3211569)) (node (lf 981886983952629915) (lf 9298023808194401632412) (lf 123709958062240) (lf 3178861)) (node (lf 12148088997) (lf 14295801989) (lf 15906480301) (lf 126454441230366))) (node (node (node (lf 335881) (lf 136352327729216) (lf 335881) (lf 335881)) (lf 16040468655) (lf 123709085556881) (lf 3514795)) (node (lf 117108525670547) (lf 16711688373) (lf 68725718556701) (lf 3408193)) (node (lf 720662262378037388) (lf 69823216672799) (lf 61029942616135) (lf 3391869)) (node (lf 100616656707719) (lf 963883583311200390) (lf 140203773255855) (lf 14227767331)))) (node (node (node (node (lf 4630585349) (lf 11274838056) (lf 4630585349) (lf 4630585349)) (lf 11879653543) (lf 1794255) (lf 1024053)) (node (node (lf 9961593105864873598982) (lf 117661971955796) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879702673) (lf 118761551593620) (lf 3326235)) (node (lf 118208171532435) (lf 35738222026805) (lf 140202833862875) (lf 3260747)) (node (lf 8191210140077751713934) (lf 9371810785588751548574) (lf 7047274537) (lf 139647641436176))) (node (node (node (lf 1006706695) (lf 117659824472116) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 1695823) (lf 139105067180221)) (node (node (lf 7674638247921714299016) (lf 15033262176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 999917328870719638) (lf 3424553)) (node (lf 50029859676187) (lf 139100906021021) (lf 8265145767599913156766) (lf 3318163)) (node (lf 1351843) (lf 1614019) (lf 1925347) (lf 138548935098396))) (node (node (node (lf 7305658333200028598407) (lf 15772074038) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 16040714383) (lf 1148555359906676926)) (node (node (lf 1946329107) (lf 138555109113976) (lf 1946329107) (lf 1946329107)) (lf 12282388647) (lf 16846119067) (lf 3391797)) (node (lf 10478020865789331144716) (lf 35738356244511) (lf 1892579) (lf 3309935)) (node (lf 6641602578041397330052) (lf 6912860231) (lf 69826438291503) (lf 139648580960286))) (node (node (node (lf 92368641532038) (lf 14228676692) (lf 92368641532038) (lf 92368641532038)) (lf 16040583343) (lf 14430150867) (lf 3211535)) (node (lf 117110136348821) (lf 136351657132200) (lf 1826911) (lf 3522881)) (node (lf 846764701413179532) (lf 140200686117051) (lf 1612349146718330950) (lf 3383707)) (node (lf 127005875364007) (lf 4765294601) (lf 130857723297968) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x128a472c3650755 0xc7432348e787c2 0x1a543b5874491d3 0x194a476c54b11d7) (w 0x9440ba48ef86ee 0xe2411e4175849e 0x1cb4254437f86fe 0x23c609b86910cf6)) (q (w 0x10e404a48f38a16 0x23de28584a891eb 0x1cb247cc535096d 0x23f638788fb8efe) (w 0x1cc433a87510b05 0x167c0f284a90ceb 0x1dfc37348ff87c2 0xb64481c6911203))) (q (q (w 0x3bc483c133120b 0x242e28888ee9213 0x5f23bbc7790eed 0x45c099490d8872) (w 0x24460eb82d0921f 0x1902489c60b0cad 0x245e31689158b8e 0x129448cc8fb0d21)) (q (w 0x2476039891b826e 0x1cbc33987810ca5 0x247e30584988ce7 0x1902490c11905b1) (w 0x1dfc3be49238c56 0x249e08c84a6924b 0x1464494c6730949 0x44447b492b8232)))) (q (q (q (w 0x24b62e3884a91ef 0x1f72497c5c71155 0x24c646288790356 0xdf61be83870479) (w 0x1912351c7790d45 0x6ac43b49338c56 0x248a49ac8c30fb6 0x21e443d89378b8e)) (q (w 0x20cc49b88309273 0x24f63ba871a9277 0x1d0249fc3451265 0x250e3be89418efe) (w 0x1dac37049458a9a 0x251e1c5865a8dc3 0x1de439449498a72 0x252e2e3856a8e53))) (q (q (w 0x128c4a0c9410e59 0x253e0fc8592929b 0x1bf44a8c7490e8d 0x12e24aac54d12a7) (w 0x18ac32149578a4e 0x256e1b3865292b3 0x1bd24aec77f0de9 0x9a416b495f9202)) (q (w 0x171c324426984da 0x1b3c39f872092c3 0x8f24b1c2310826 0x5a4b2c5bd0bda) (w 0x19c4368496781f2 0x11fc24c46d18462 0x25ae1a8864492d3 0xeb24b6c62f0479))))) (q (q (q (q (w 0x254c1d6496f86b6 0x1de436f49718a9a 0x203c44a801692e7 0x25d62e68648912b) (w 0x25aa4bbc145002d 0xe3c11e49798c56 0x1df64ae877c871f 0x1be43b4c76b0ed1)) (q (w 0x25ee3bf874c92bb 0x17fa4bec5c70bf9 0x1b3c118497f8b8e 0x12240a684e08d9f) (w 0x260e0eb822c9303 0x26162e782a30c0d 0x261e33d872d0949 0x8e415f49898e82))) (q (q (w 0x70417d82f7040a 0x26364af83aa9317 0x15aa4b3c10112cd 0x125a4c7c433086a) (w 0xd9c16b499187a2 0xd9c4c682d69327 0x1afc3b586f8932b 0x12ac33c8734932f)) (q (w 0x18d430a49998dde 0x104c49e875a9337 0x1ccc251499d8bc6 0x142416b86ed0cee) (w 0x1dac397499f86ce 0xeb24d0c7810e5f 0x1cb425149a386da 0x1dac388472d8cf6)))) (q (q (q (w 0x10344d2c7450e23 0x195a4d4c54d134f 0x1dac37449ab8c56 0x194c16b86e98f02) (w 0x26be3b28666935b 0x1afa4d8c34f0479 0xcf44d846bf8ed6 0xc4d7871c9363)) (q (w 0x1b9c16d49af8826 0x142425149b38cf6 0x26de0a484e0936b 0x8f24dcc5d30ad9) (w 0x15b24ddc33f06a6 0x250c32949bd83ae 0x2706288854d137f 0x19c433749c386da))) (q (q (w 0x19c615c80da8cdf 0x18524e2c24f0479 0x137c31b49c78576 0x35425a898b0c2a) (w 0x12d602e819b033a 0x1bb431bc7490e65 0xb1c16f82fc9393 0x273631686149397)) (q (w 0x18bc21285d90479 0x26ec32486450c5a 0x27461e3856e939f 0x274e28883771359) (w 0x152c4eac9530755 0x25364a6854a93af 0x17fc22685d10849 0x17f24ecc3c10c0a)))))) (q (q (q (q (q (w 0x18a24edc605049a 0x277e32e89dd895e 0x18a24eec9dd0cad 0x187c41e49e18986) (w 0x81417c89e113c7 0x7044ef827905c2 0x187c41f49e580ba 0xb8410282f913cf)) (q (w 0xfdc22a865d04f2 0x1740e083c113ca 0x1ea404480be93cb 0xeac039832f0f1a) (w 0x19ec34886f5026e 0x20d408b82dd0dce 0x187c41b49e98c3e 0xbe410f822113d2))) (q (q (w 0xb841c5823d040a 0x1974319835b04f2 0x116422684550cae 0x7041e083f70842) (w 0x2794250805d03c2 0x19dc39984a693d3 0x30a4f5c2dd0dda 0x1bb416d49ed8342)) (q (w 0x12a433bc7330cee 0x16242c689e88e67 0x1154318853e93d3 0x14fa4f7c65d0cb2) (w 0x195c30a845509ae 0xbec1cd83150622 0x27bc13c82e1040a 0x150c4f284a113d2)))) (q (q (q (w 0x16342c4805d0382 0x87c10243118b16 0x1874188439b84e6 0x14fe319823c8623) (w 0x87c10282ed13cd 0x26524f2c1c10c0a 0x9cc30249e78652 0xf041fb844d13ca)) (q (w 0x27962c4858d00ba 0x1812399c1170e65 0x27be1fb89e9889a 0xf04178820504e6) (w 0x27ba4f8c05d0382 0x81413989ef8782 0x23ca4f9c05d0382 0x23ec35048f38222))) (q (q (w 0x13d419881630946 0x4ec0a387ad01ce 0x8f447987cd033e 0x1164226845513b6) (w 0x207441b807707ee 0x27d61ed83c110ea 0x27de3c981a10f5d 0x27e60a389db0479)) (q (w 0xca43028285075d 0x152c27a89f90f52 0x67c39686f50e82 0xfdc210844d08aa) (w 0x23ca210c3db0782 0x187c40c87c900ee 0x27e422c842093f3 0xb9417689f507ee))))) (q (q (q (q (w 0x14244f981ff05c2 0x1740e083db0782 0x16242c689e513e2 0xbb430f884c8843) (w 0x7043028273040a 0x1c563a4871493e3 0x10841fb844d13e1 0x16242c6805d0782)) (q (w 0x267c30f88348843 0x267c399884e933f 0x27b43e0499f8a12 0x4cc03980e70f3e) (w 0x1f7c33d8691026e 0x142c22c844d0dce 0x45c39983f705b6 0x8844cf8865109a))) (q (q (w 0x7e417c82fb043e 0xf6c1e089e50842 0x21aa110c05d03c2 0xbec42a883d13ce) (w 0x10860f081f905f2 0x6843d9832f1329 0x270c23e87d1033a 0x18142ff8463086a)) (q (w 0x215413d827904e6 0x7840e08543040a 0x1a6e33c869a933f 0xbb44f149e58272) (w 0x16342c4805d133e 0xbdc4f144218842 0x12cc456842110d6 0x8841f689e1095e)))) (q (q (q (w 0x88618885890c52 0x1ea2188c105026d 0x199c001442181d2 0x71c2b946678cd2) (w 0x9e413983b68cd3 0x23b64768138933f 0x4da4f3c1470331 0x187411049ed80e2)) (q (w 0xe421983d88443 0x27d62b6860113e3 0x4ca4fcc4851335 0x1d5c2e249fb820a) (w 0x27f620987190cc6 0x15aa4ffc4630c01 0x19e436249f593ea 0x1bbe33c86ee8d8b))) (q (q (w 0x7d411e4a0185ae 0x28160a3817a9407 0x4e233cc6790dc9 0x26942a746e581d2) (w 0x27460e389d0940f 0x102a365c6cb0461 0x1c742094a0980ee 0xcd619a823c8e3b)) (q (w 0x282e1a6833b0479 0x271a4eec62b13b9 0x87c11e82050c5e 0x70430289db04e6) (w 0x25ac30682d0941b 0x14cc4db4a0f86a2 0x175c2b64a118c62 0x18cc10e8425047a))))))) (q (q (q (q (q (q (w 0xb8432b82050c62 0x18a44ef84af04f2 0x284e02e81c10782 0x16342c488d911c6) (w 0x213250ac3ed0b16 0x171c2b64a178c42 0x1b7c3bc86929433 0x171c4f8856a8dbf)) (q (w 0x12b446e8a19141a 0xf0450a862913ba 0x162c2c6858900ba 0x93c0ef4779891a) (w 0x15ac01c86490596 0x272e10e89ca93e3 0x27c610e81c113e1 0x272c0ef80071315))) (q (q (w 0x18b430a82df058e 0x16ec12985d3084a 0x1740e083c113e2 0x162431484ad043a) (w 0x20624c5c3ed0b16 0x68406249cb8c42 0x43c1bb890893e3 0x283610f897e9213)) (q (w 0x283250ac60d0c89 0x264a506c5890b1a 0x287633d8a1b8dce 0x1a5c389c7630e25) (w 0x10860778420943f 0x96a15fc0d7057d 0x26e42124a218112 0x153450e87409373)))) (q (q (q (w 0x289631088349447 0x1e2a513c6f90759 0x153a514c07700e6 0x28b609c8a2b91d6) (w 0x15b24dcc62d1371 0x43c16e4a2f8baa 0x265418e8a149463 0x276412586489467)) (q (w 0x17044dc45d98bb2 0x16241e082df0c2a 0x18a24dcc3ed0b16 0x26e62c489b9095a) (w 0x814139858d12fd 0x28344dc805d0382 0x26ba4bfc5891316 0x38c076811309c6))) (q (q (w 0x1d0409c81370a96 0x119450d867b0d22 0x4da4c5ca2308ce 0x26e616e89af9206) (w 0x286a506c7290d25 0xa50dc86303c2 0x67a330c6630cc2 0x144408287dd0292)) (q (w 0x9e44c5813709fe 0x814212807704f6 0x27d417c85c91062 0x235c24681e10382) (w 0x218c44b881111b2 0x1741e080e90f7e 0x1dc17c88308cc7 0x212a331c6630272))))) (q (q (q (q (w 0xa14331898b8c42 0x19ec34886f5075a 0x162c2c685891436 0x1de4431836707da) (w 0x198c176898a8cc7 0x198c17888788cc7 0x12d60d384b48cf7 0x11f425a89090fb9)) (q (w 0x9cc2ff86050b92 0x212c11c827b04f2 0x12bc17d82f7040a 0x150c33d88630c52) (w 0x16342c4805d0382 0x1de432583ed0b16 0x12be331887911b2 0x12ba25ac3771461))) (q (q (w 0x129a257c61d12fe 0x19de08b86638cee 0x1d8c360467b90c6 0x129a3bcc6970d83) (w 0x45c487897f9232 0x286e277854a93eb 0x4da29fc5c10a7d 0x45c16d4a238226)) (q (w 0x1a563b58694946b 0xd9416e4a378df2 0x28ee31586589473 0x18a21cdc1c10735) (w 0x12bc2c48a3d8992 0xb72257c543091a 0x13bc3d54a3f86b6 0x290e2468a3c9483)))) (q (q (q (w 0x27ca522c1110f95 0xfda4f9c86b0986 0x28cc4e64a478782 0x21542ff85cd084a) (w 0x291c4f084ad115a 0x1740f083c113d2 0x18a4257858b0b1a 0x7fc51d89f30b12)) (q (w 0x8ec13c827303ea 0x162431484af0b1a 0x27ce0378138939b 0x25f2519c249145d) (w 0x29261e083f7089a 0x22b44ca83270f65 0x21ac42a883d139e 0xfb44f089dd114e))) (q (q (w 0x7e417c821f13de 0x1740f081c10782 0x27342c484af0b1a 0x10942ec823c939f) (w 0x12b430a862d0c5e 0xf0445384c907da 0x162c2c685890a86 0x1740e0820505be)) (q (w 0xb7c2618a4885bf 0x163402e89cd139e 0xb7e2c48629095e 0x176631484c313dd) (w 0x17644e6c92f0bfd 0x17416f82f10736 0x18e4257858d0b12 0x176623f84b885bf)))))) (q (q (q (q (q (w 0x2244e7c1a102fd 0x39c4f2873493bb 0x19dc45d49e5936a 0x2926176820493df) (w 0x15ba525c7410a95 0x130c4b44a4d87ae 0x70402e8967149f 0x16244f449678782)) (q (w 0x1741e083f70b1a 0x4da4b3c96704e6 0x2922528c3af146e 0x1740e082f912ce) (w 0x12bc11088aa92cf 0x259e4b384af85be 0x26ca524c0eb0271 0x187c4314a53821e))) (q (q (w 0x295e0a2817894ab 0x30252cc05d148d 0x19dc45c4a5b8112 0x5e4042897694bb) (w 0x21e24bbc49502fe 0x25042a64a5f8c3e 0x287c09b4a618952 0x298e15480c0943f)) (q (w 0x1272532c3830339 0xf5c24f4a6787ae 0x2094284883294d3 0x29b60a280da94d7) (w 0xe4432f4a6f81ee 0x22e40f0867a94e3 0x6844f287be8cf7 0x23cc15987dd033a)))) (q (q (q (w 0x1dc471860513b6 0xb8417288310cba 0x19ec17981ff05e2 0xfb4110884b1172) (w 0xf6c22a844d08b2 0x259c16f858d0b12 0xf044f083f68443 0x1624257822105bf)) (q (w 0x254c2a7422180ba 0x19ee3bf870e895f 0x1aea4b3c6211155 0x1b9e373877f8efe) (w 0x12624f2c62110d5 0xddc4954a738906 0x29de31088ac94eb 0x5e253cc62110a9))) (q (q (w 0xc5c30a4a7b8292 0x24f439e4a7d8632 0x29c228dc51b0826 0x1bf41d7473d8c66) (w 0x1d1e2a787470e92 0x20f249ec293075d 0xd0419a4a718c3a 0xfde22a83f6866b)) (q (w 0x9e453fc9df0cba 0x1741e081c1040a 0x2a0e30f88409503 0x2a0c263861d13c5) (w 0x297443149e38c52 0xf6c0f0862b13c6 0x278c1fb865693c7 0x16241108a8105f2))))) (q (q (q (q (w 0xfde02e83c10b1a 0x3bc16e89030265 0x216442088a1021e 0x278e29c85250faa) (w 0x278c32b85c11425 0x277c1ad89e103c2 0x2a0417c83f707da 0x8842c6858b0b12)) (q (w 0xfdc1708a7e87ef 0x16342c4805d0782 0x18a426289ee87ef 0x784463886507b6) (w 0x162e2c4822107ee 0x213431484c714ed 0xfdc463858b05da 0x238a1fbc2210b12))) (q (q (w 0x10dc2b645898c3e 0x1874471458b8ade 0x27d24f1c8ad13bf 0x11fc24d49ef81d2) (w 0x297619783ae9427 0x29fe28c836d0ca5 0x2a0630284350bfd 0x26be08789af1461)) (q (w 0x85a518c7790271 0x14642544a8380ee 0x3a43d54a8587c2 0x2a2605280c2950f) (w 0x164a545c76b0f01 0x8f2546c5a50abe 0x148c25b4a8f8be6 0x121428e84b69523)))) (q (q (q (w 0x2a5609088949527 0xcde19b83470479 0x5fa54bc52d0cb5 0x177c4b14a9984a2) (w 0x157c2c84a9b8bba 0x2a2e545874e953b 0x156a3a8c7630ea1 0x148c2ad4a9f88de)) (q (w 0x1dfc3a6455b88de 0x7841ed85928eff 0x2a8e47d87669543 0x1292552c1470635) (w 0x13042ec49a19342 0x2aa630c88aa954f 0x171c3214aab8c2e 0x16ec32188d8955b))) (q (q (w 0x182432c4aaf8b82 0x10ee21d80969563 0x12f2337c66f0005 0x168c2c94ab38a4a) (w 0x1d42074ab58abe 0x2ae61f089ea956f 0xe3a55dc0a50339 0x8e41ab438f872a)) (q (w 0x2af63be8654872b 0x185255fc5250971 0x1c0437f4ac1861e 0x2b0e018817e8dff) (w 0x268628c89a114fd 0x102a562c53f0cb1 0x1d3a33dc74d0cf6 0xce411e474d8ed6)))))))) (q (q (q (q (q (q (q (w 0x8e41ac474f8692 0x157c2c743598466 0x2b1e47e840c8ed7 0x14fa355c7010d55) (w 0x2b2632e865b0bda 0x2b2e467832f0f71 0x1904566c6090ae1 0x8f41c8865a959f)) (q (w 0xcc47a4ad18a7e 0x8260e0820891eb 0xfd22fcc5bd0bf1 0xf041fc43f58782) (w 0x122e1e1848a87f3 0x8121ecc3bf07b1 0x70410542058382 0x81e0e082068417))) (q (q (w 0x77a1fdc3c107f5 0xc5c15f41df837e 0x17162db85c4857f 0x7b20f7c1bd03dd) (w 0xeec1e741ed837a 0xfae1de83ea879f 0x73a2f1c5b90bc5 0x44454241cf8376)) (q (w 0x2b4e08c8a38950b 0x2a6a4ecc23713b1 0xefc4bb4a9b8b72 0x19b6336800292ef) (w 0xa332c6650005 0x19f402540038cd6 0x19ae36382308097 0x8c233ec6c90461)))) (q (q (q (w 0x1b4c13842318d9a 0x1b1e38c841284e3 0x104a364c71b0825 0x1c8420946cd8e3e) (w 0x104e39184128da7 0x9c2343c7630d0d 0x1d2434c42718ec6 0x1aa63a486a88d33)) (q (w 0x1a9a025c7490095 0x1c0434446a78e02 0x19ae3b9866a8d13 0x1992363c7730d8d) (w 0x1dd433e46658eea 0x1b263ba86c88cfb 0x1ad2345c7650d15 0x1d9438246b58eca))) (q (q (w 0x1c163b2870c8e03 0xa383c75d0e0d 0x1d7411840038eba 0x1b363ae86cc8463) (w 0x1a72340c73f0d01 0x1cfc384469d8e7e 0x1c3639f87388e13 0x1b4a336c73f0cd9)) (q (w 0x1bcc34146d38e7e 0x1ac637986b08d07 0x1ae234fc6f30d3d 0x107400b46b98de6) (w 0xf0e1e18016883b 0x5a1dfc3bf002d 0xee400b46f39122 0xf061e080168773))))) (q (q (q (q (w 0x5a1e2c3c5002d 0x108c00b4417882e 0x1c6641080168847 0x5a38dc87f002d) (w 0x226400b471f90d2 0x1c8e44e80168e43 0x5a39cc883002d 0x222c00b473f90a6)) (q (w 0x1d7644380168e93 0x5a3b1c83b002d 0x5421240178f62 0x1d963fa8424802b) (w 0x1092005c00b0849 0x202c3b240118022 0xafe0e182be884b 0xee2379c8090de5))) (q (q (w 0x7141e243b98fe6 0x1c663f18718878b 0x1c7a38dc7f90e35 0x204c390471f8fde) (w 0x1c8e40b87228e43 0x1cfa39cc7fd0e71 0x20143a4473f8fd6 0x1d76400875c8e93)) (q (w 0x5a3b1c7e70ec5 0x6844bb40178f4a 0x4400a88948ecb 0x24823b9c8d50016) (w 0x1bbc16c477586ca 0xd523fac7850f63 0x1904303862f0546 0x20262d885c70c92)))) (q (q (q (w 0x202e2e484750bf9 0x208628f85290021 0x248241dc2570c89 0x25741d5485386ee) (w 0x21fe1f0884290d3 0x220e2d585e50bfd 0x221e194832f0f51 0x1642445c46f0aa9)) (q (w 0x1272448c5e503f2 0x28342484899878e 0x3a44bbc139113b 0x281c2074a0d89de) (w 0x1914126896c940f 0x18ac32d424d8c92 0xa9414d823c92db 0x2b5e084866695ab))) (q (q (w 0x12ea56cc5030ca5 0x39409c4adb8c16 0x2b7e282854a95bb 0x85a570c2b71549) (w 0x84a571c13705aa 0x26da109c1bd0376 0x2b963168531090a 0x121c573c11f01b5)) (q (w 0x3d40a282b915d3 0x1b1434d8ae295d7 0x46c001868e95c7 0x1a3e4a1854a8237) (w 0x2bb6271850315b2 0x1db2577c10905b1 0x140c2a54af18d82 0x25b257ac4e315e7)))))) (q (q (q (q (q (w 0xe2c3e54af78a72 0xe143ef4af990ca 0x2b7a57ccaf90706 0x41c0994afb89c6) (w 0x14bc3b94afd81c6 0x2c06317864495ff 0x8c619982310de1 0x2bca001c0030d19)) (q (w 0x10e404b433389ce 0x1bc60f285828d1b 0x2bce1bb85110ca9 0x2c0e07c81010771) (w 0x1262582c0ff0931 0x14c43b94b078202 0x37c3364b098a6e 0x4400a871e9617))) (q (q (w 0x2140624b0d8016 0x2c0088722961f 0x22405d4b1191ba 0xdc43294b138142) (w 0x194086813686e3 0x2b5e0898ad6962b 0x1e1a58bc077026d 0xb623c3c1ad0346)) (q (w 0x24943484b19821e 0x2c7635581869637 0x225258fc9250ca5 0x2a52590c11f024a) (w 0x9943284a958252 0x99432a4b2384c2 0x37409c4b2584c2 0xb4415a8300964f)))) (q (q (q (w 0x2cae33586d49653 0x1b1c3924b2d852e 0x2cbe1b782d68e4b 0x852598c39712d9) (w 0x3ca599c1bd0376 0x11c2c140038006 0x1b40768138966b 0x1124225857e966f)) (q (w 0xd141a187be9673 0x2cd60228b349677 0x1b6259ec69b0ee1 0x14e43ee46d98cce) (w 0x17943024b3f91c6 0x2d0e03b82149683 0x13f25a2c4650e39 0x199c39b80e301be))) (q (q (w 0xb425a3c71d0d9a 0x16e43274a15942a 0x2d2e1b086529693 0x2d3613082630315) (w 0x4dc59ecb3d0c49 0x2d462f2865c969f 0x12725a9c3970fb9 0x1dc2064b5588fe)) (q (w 0x1534222864e96af 0xeaa5adc50d16b3 0x3240014b5d86c2 0x2d8601c83be96bf) (w 0xeaa5b1c0770271 0x103a5b2c32306be 0x1945114b6788d6 0x2da601282149447))))) (q (q (q (q (w 0x1c825b5c3c716a9 0x1db43124b6d8202 0x1c543b7476d8d82 0x11fc07f849c96df) (w 0x2d860df8b6096e3 0xebc4aec95d0c49 0x2dd609382e696e7 0x251a586c8751619)) (q (w 0x251e47187dd167e 0x25625bbc10f05b5 0x2de61a789598b9e 0x2dee05384730181) (w 0x11cc2f383ed08c1 0xeda5bec537014e 0xe2c0d18ac9054e 0x2e063b085e296ff))) (q (q (w 0x4da5c1c62f1549 0xc8c5ae4b8591d6 0xa1c14686ce96bb 0x3fc1a88b28970f) (w 0x17a40ff85909713 0x2c00887389717 0x103a5c6c8b5002a 0x85a4d2c54d134a)) (q (w 0x197a5c7c3ad132e 0xcbc3de4b918c12 0x2e5654a84b89727 0x12fa5cbc6ff0755) (w 0x269c2a74b9988fe 0x2e6e0f08214934f 0xf1c34d8b2716a9 0x2c9e2a689a50e96)))) (q (q (q (w 0xeaa5cecb4b12c5 0x4e25cfc6950df2 0x249432a4ba1946e 0x2af655e83ac9747) (w 0xb625d2c62f0c8d 0xdfc5644ba79202 0x1a5c389840e9753 0xa741bf8ac49757)) (q (w 0x18b43224ac5854e 0x1dfe3bf8214975b 0x1dca5d7c1e50429 0x69c1db4bb18c5a) (w 0x193a5dac2b11767 0x9f411e4bb78bb6 0x182431785930b1e 0x2ee632486450b9e))) (q (q (w 0x242a5ddc5e70ee5 0x25d43b9490b8dd2 0x1a3e3478652977b 0x25b44d5827f15a1) (w 0x14444714bbf96f2 0x17a42ca4bc18fba 0x26c42e786429787 0x2cdc3334bc5847a)) (q (w 0x102a58acb1515fa 0x445b04b37878e 0x195c3048590978f 0x163a5e4c5a90bca) (w 0x179411086570c12 0x2b225e4c5a91792 0xd345058bcb8732 0x143428186d2979b))))))) (q (q (q (q (q (q (w 0x1434281871c979f 0x2f4e3c2865097a3 0x2c4646e80151621 0x1f425d1cba30e81) (w 0x19525eac8ad0a72 0xd944d74bd78f0a 0x2f664a9854a935f 0x2f6e44d85390f9d)) (q (w 0x2c325eec35112e9 0x4ba5efc5310a6e 0x4da5f0c6ed0d32 0x13b42a547798ef2) (w 0x11a6234854e97c7 0x8f25f2c4f50a95 0x1a425f3c2a7053a 0xf6c25f4a5394a6))) (q (q (w 0x15325f5c10517d3 0x2fbe09c8bed91d6 0x5a5f8c4ed10c5 0x1bd25f9c0ff0202) (w 0x3e41e04bf5974e 0x2fe63a5854e97ef 0x2e9a5f9c0f917e5 0x9f41024bfb86ce)) (q (w 0x289a5fec5930b1e 0x1bd41d64a278d2a 0x1d525ffc36717f6 0x250c3274c018d36) (w 0xe4432c49438a96 0xaa414f853f047a 0x3016045817e9807 0x58a603c5cd1245)))) (q (q (q (w 0x2940604c098d4e 0xe6432c4c0b853e 0x1a6c1884c0d8bda 0x304605080ba981f) (w 0x304e288836d1579 0x1f4a601cc030c09 0x1cc5b34c15821e 0x101c224854c96cf)) (q (w 0xd9416c4c1788ca 0xf6c2044c19821e 0x2ce659c854c9837 0x307608783650315) (w 0xb5a595cb2b0529 0xb6a60fc36303d2 0x1b2c3368ad703d6 0x11042bf4c218d9e))) (q (q (w 0x2ce659c8c23888a 0x3096061802b0181 0x1532613c291075d 0x16ac4484c298a1e) (w 0x28e60878a389123 0xfde2c783f70b21 0x115c1fc4c2b8c96 0x25443b745878b0e)) (q (w 0x30be3ab85c4985b 0x25a618c46b0a99 0xae06080c30056 0xe8204bc0990185) (w 0x291a1cfc39f0472 0x179456243a1889a 0x26264c4854a958b 0x652619c3e11299))))) (q (q (q (q (w 0x23ec4734c35814a 0x12e422a83f8986f 0x30ee2cd88289873 0x15b261ec61b1031) (w 0x127261fc5cb03b6 0x8842c84c418ad2 0x142c2a642218b1e 0x31162af856c9887)) (q (w 0x311e2d2855f0ad5 0x312608e81230e31 0x1c62625c47f0975 0x2a32626c10101f2) (w 0x2a2c2c04c4f8406 0x31461a589329517 0x314e2d2855f0441 0x129408581150cdd))) (q (q (w 0x14443e34c558826 0x315e1c283831066 0x129a62cc4c112d1 0x13fc2524c5b91f6) (w 0x1394280898898bb 0x31860de82d698bf 0x1e4a631c117094d 0x11ec2048c6580e6)) (q (w 0x319e1dd83bd08c6 0x1d9a634cc65026d 0x157c30a4c6b9202 0x137c20f83f918db) (w 0x136c25b82c1057e 0x187443e4c6f89ba 0x31ce310887c98e3 0x2832637cc6f0986)))) (q (q (q (w 0x221443e8c7580ee 0x1ebc25c84c50986 0x137c1dd898101aa 0x12624c0c4db09ba) (w 0x221263bc497006e 0xeec03b8a0d0aae 0x5243d78b0710fa 0x137425c812b031a)) (q (w 0x207c4c083b909b6 0x636637883905f2 0x25ac4c0c61d112d 0x21f403b8a0d0f5e) (w 0x63426284c3110a 0x31bc41c82f9103e 0x4ca0c6c4df0776 0x188441c489d913a))) (q (q (w 0x31be17c881e960f 0x5243e74c799072 0x31ee07387750f5e 0x207c63d82f91071) (w 0x31ee09b813300ee 0x1cd434d86ef022e 0x4ca63ec3bd18c6 0x20e43d78c7f81ce)) (q (w 0x219c32283450696 0x1a6c08b84df18fa 0x31f61de8c630e6a 0xbe409b8077103d) (w 0x318c39a869b1903 0x20e4641c117077a 0x220463e88970c3e 0x32162638c7298fb)))))) (q (q (q (q (q (w 0x321e28c86730955 0x1242644c9ef10f9 0x19ca645c0e909de 0x207a646c50906ce) (w 0x16a42da88890de2 0x323e3a883bd0b32 0x31f2648c61f1071 0x318a0c6c851031a)) (q (w 0x1ec439a4c7d877a 0x32562f6865c9927 0x225a64bc61910f9 0x186c41c4c998c2e) (w 0x327626f89149937 0x2a8c3124c9f912e 0x11ec2ac4aa398c6 0x328e1de89269943))) (q (q (w 0x6344498617193d 0x327e0ee82d0831b 0x672652c61b1072 0x179432b4ca7815a) (w 0xc341a881589953 0x32b63c186529957 0x32be4da85090ce5 0x2c7439a4cb1877a)) (q (w 0x2c76651850b0232 0x321e08c83bd190d 0x1972651cb6f0815 0x32d62f58cb38a52) (w 0x32de00a800b0771 0xeec1de85a10815 0x32ee2d0881e9973 0x192265ec25303bd)))) (q (q (q (w 0x33062e38cbf8696 0x1912661c3bd0de1 0x2dbc3124cc58696 0x2dbe03b85a11972) (w 0x332617a8cc7903e 0x1972653c52b194d 0x318a665c5eb0a76 0x190a666c76711f6)) (q (w 0x333e2ea862b0692 0xee2668c30d0c89 0x326a669c0d101fa 0x75c1804cc99992) (w 0x130464b4cd585a2 0xeac18e8cd4992f 0x226a66ac8670c46 0x222266bc367126e))) (q (q (w 0x171c2b6855f0b36 0x18942cc8cbb03ae 0x335c66a86f90ed2 0x3264664886710a2) (w 0x35e64d80d701a2 0x186c6528cab1071 0xb440ea8300994b 0x24543068ca49957)) (q (w 0x32961dc87af19a6 0x326c655cb031955 0x5740ac8317061a 0x186443e8623031a) (w 0x329466480d70772 0x326406b861910fa 0x30340ad40d7831a 0x1fcc322830d1376))))) (q (q (q (q (w 0x562652c62b111e 0x32943158cd199a2 0x335623f8c76994b 0xee465888810986) (w 0x3296652889b06ce 0xc340ac8cd314d1 0x131c63b860b0c8a 0x32944424cd78772)) (q (w 0x31d440f4ca599ae 0x335e310883905f2 0x327a66cc3bb0f5e 0x2c1c64fc35101f6) (w 0x18ac6064cd999b2 0x21f466c83b899b7 0x35c4498867194a 0x2a5a66cc851031a))) (q (q (w 0x2a66ec62b0732 0x337e2ae852b086a 0x564670c351160d 0x337c2ab4ce3861a) (w 0x45c6498c7c99bf 0x337c262888119cb 0x18bc1b3815b034a 0x24cc32486451136)) (q (w 0x191266fcce3111e 0x337c0ac83198632 0x21f466c888519c6 0x224c0c68851194a) (w 0x329643383b901ae 0xc5c0ac860d12d5 0xafe0c68ca5057e 0x334c0bf80330939)))) (q (q (q (w 0x18bc0ad81a318e6 0xd2c1dc86450c16 0xafc0c682f71072 0x4ca15fc0d71126) (w 0xc3418c43179232 0xafe0c682bf02b2 0xc6625c84550975 0x129a25dc4c30971)) (q (w 0x39c1de8ca5862e 0x293c6394cd3822e 0x1ec608b87b099b3 0x32261de84c71911) (w 0x21f266fc3bd13dd 0x32266448cdf0932 0x1ebc0a28c870f9d 0xd9c06880d91912))) (q (q (w 0x148c4ba8014990f 0x321c44084c50972 0x321e06a80d9111e 0x1e14355810f030d) (w 0x226c3e785110ca6 0x11e43034c89910a 0xa4c3c985d30b5e 0xa1441c82f9103e)) (q (w 0x1bfc1d583ad064e 0x14dc32980150f0a 0x337e440888f09fe 0x337c25d8cd710f9) (w 0x32bc1b383bb1102 0x221464481450f5e 0x4ec1de8367190e 0x321e44d80d501b2))))))))) (q (q (q (q (q (q (q (q (w 0x39c644c3170955 0xef417b8839022e 0x31ca66bc509195f 0x335c4428c850932) (w 0xbdc41c862b1136 0x255e2628956990b 0x321466bccd91101 0xbdc41c80d90f5e)) (q (w 0x3443158c8710ce 0x1cd43778920990b 0x46428c8cdf8956 0x1f3c1bb8cd91102) (w 0xbdc41c8c85028a 0x18ac44d8c8710ce 0x321606883bd0c8a 0x322a643c5b3103d))) (q (q (w 0xd9c1d586f70e52 0x6044ab8bdb110a 0x33841dd87af02ae 0x34425c8a4f10fa) (w 0xc3418e80d501b2 0x13bc604872a81ab 0x33843d780e91916 0x1314261888510fa)) (q (w 0xc7409d83bb01aa 0xd444f787ae81ab 0x255e1de86211072 0xeac1b38cdb1135) (w 0x27bc4d8883893df 0x1bfc34d813301ce 0x45c18e888f0fe6 0x1ebc0ab8c630e6a)))) (q (q (q (w 0x22120abc30d077a 0x12641b284c7163a 0x21f40ab81450f9e 0x4ec06a888112ae) (w 0x335a06ac0d901a2 0xd143d7883919a6 0x321406a88670696 0x63442882bf01a2)) (q (w 0x2202068c0d71126 0x20e45818a4f1906 0x224c06888970c3e 0x330a06ac85101ae) (w 0x2fd41d540d78b3e 0x31c20c6c32902af 0x346068889701aa 0x337a06ac7130815))) (q (q (w 0x324215fc3650232 0x131c638495785f2 0x330c03b867a93df 0x2c762d486288cf7) (w 0x12aa4f7c9ef112d 0xddc58c44ab822e 0x2f6e2d288889633 0x1d4c5fac63718c5)) (q (w 0x320e2d786289813 0x16c25c4c85898a 0x330c5ed4c91896e 0x2f6e205870f12f6) (w 0x21441dd83bd00ee 0x2c1a643cc870b32 0x130c6484b0785f2 0x1aa43764cc388fe))))) (q (q (q (q (w 0x30641b2818719a7 0x130c6384cd7821e 0x278443e4c718c52 0x31ba66cc8390c42) (w 0x19ec40f4c6f8b3e 0xef466c8c6f05f2 0x19ee64388510776 0x15ac4dd897507b1)) (q (w 0x157c2e387af0402 0x207c03b8a0d156a 0xeec44787f3160e 0x278443e83f3000a) (w 0x31be31484c5110a 0x31be6378c71112d 0x18a2638c125097d 0xf642b74cd9898a))) (q (q (w 0x19ec637888899bf 0x318a33dc0d1190e 0xd9c4334c6f91fa 0x188441c82f705b2) (w 0x45c63e87350dde 0x1eba643c88110fa 0xd9c4338caf1982 0x20e430f82d9112e)) (q (w 0x1cd4377869b1902 0x221428489b5022e 0x22041de8c87098e 0x19643048c2a9903) (w 0xb641ad8c8f0bca 0x318c39a87310dde 0xef4640889b022e 0x2c74428867b1102)))) (q (q (q (w 0x188406b8c78990f 0x21f463e87310ea2 0x15b263cc885098e 0x31e46414caf8596) (w 0x1cc09b4c799112 0x31a60d48c6899c3 0x214433d8c791101 0xd9c6584c79990e)) (q (w 0x1d4c31b8c7c9963 0xabc3024ce381ae 0x11ac2ed879319cf 0xef4203857f08c6) (w 0x45c09b4ce98776 0x33a439a869b080a 0x1cc43898751191e 0x255c44b4ceb98fa))) (q (q (w 0x31924abc6070b8e 0x31ec4334c65855e 0x11e4239801105f6 0x255c08b80730f26) (w 0x323c675840918ca 0x1cc4377869b0e26 0x338c40f8c7d0e6a 0x3441dd888f077a)) (q (w 0x2224428867b1102 0x32b233dcc79190e 0x224a4abc1870d52 0xfbc25f4c658c32) (w 0x18bc26f815898f3 0x3426d8cd098f7 0x32644494c878c56 0xd4441c4cad8cf6)))))) (q (q (q (q (q (w 0xfbc00889750c36 0x31ec305888f097e 0x34317815b024a 0x25d2668c89309be) (w 0x1e1437f83ab063a 0x13fc29b895b0022 0x56c44d836719a2 0x223c317862b09be)) (q (w 0x224c6648867001a 0x19ec4288cad122a 0x321c4b6415b81a2 0x20e416c897906b6) (w 0x1cd430d889b0dde 0x220408b8c7d1962 0x33244338cad02b6 0x214433d889301a2))) (q (q (w 0xc3464e815882b7 0x3440068c7b0c8a 0x20e44bc889a89bf 0x321e672861b06ce) (w 0x137c6438cc110cd 0x137e428867b1126 0x321e26d852702a9 0x191c1f785d30021)) (q (w 0x4941868c97097a 0x321c63d815502b2 0x32420aac88f001a 0x13740068c87192e) (w 0x325c440415582aa 0x221433d889309be 0x2c1464d4c7b82b6 0x220430c887d08fe)))) (q (q (q (w 0x32763058c90990f 0x22040aa8c7b190d 0x224c0ad888509be 0x2ad2068c0d10cf6) (w 0x22240aac3f303f6 0x34464c415b8b36 0x132a068c67b1126 0xd0c0bc41fb992e)) (q (w 0x14b42ac44df8362 0x1f3c1b38c691136 0x1bbc08b8c1905b2 0xef463187350d36) (w 0x318c398871318ce 0x7ec1de84c11102 0x25820fdc8510c46 0x225c41c867b868a))) (q (q (w 0x33244334c698c36 0x171c64c41fb83f6 0x2dbc40f81d70ada 0x15843208c9898f7) (w 0x183c30c887d092e 0x7ee0fd8c7b0c12 0x1d4c38a80771971 0x16c4444881f01ae)) (q (w 0x7ee42881fb0b46 0x15864478011196d 0x1d4e22784510cb9 0xf020fdc1fb1935) (w 0x26644294c7b9922 0x182c32048538232 0x10cc21a8999892e 0x325e1bb82d8990f))))) (q (q (q (q (w 0xb62656c9011831 0x32de08b8cb186ce 0x224a65cc2fb10ce 0x27bc664c1fb1906) (w 0x28ca4f7c1fb1126 0x2c04321823d0c12 0x17f430382771362 0x1fcc63385c70b5e)) (q (w 0x188441c89ef111e 0x21f463187310e26 0x332426284c71102 0x21441de81fb1126) (w 0x9de3778bd683f7 0x19524f7c3670ca1 0x22c0624945928a 0x14cc2b08a3388f2))) (q (q (w 0x8b40ba8ac90a76 0x1ebc3c989f7055e 0x39c3e7806100e6 0x4cc60c813701ba) (w 0xbec65c88671136 0x19dc16c81e106b6 0x1fcc1de82f91072 0x1a6c377811701a2)) (q (w 0x31f43988c8f0e6a 0x320444d417590a2 0x222462986290bca 0x323c0ba881f01ae) (w 0x128463e87310ea2 0x35e0fd888510a2 0x26020bac35112c1 0x327c1ec456186a2)))) (q (q (q (w 0x2ab4304860d0ad6 0x187444b85c717ba 0x1ebc31088390ac2 0x22044f0887d141a) (w 0x7ec44283bb01ae 0x16645ed456180ee 0xeec1de80770ac2 0x2784440456190a2)) (q (w 0x158440f85b501ae 0x35c583887c81af 0x319406bc561103e 0x1cc62d88cc68ac3) (w 0x1e4e30384510bfd 0x219c06b8c691125 0x1ebe06b88930c2e 0x224a4c0c3d70ae5))) (q (q (w 0x26024fbc0d70c2e 0x1da42e386250b32 0x226c1b383ab0df2 0x27dc44b89b119b6) (w 0x223c3f98cab063a 0x2dbc40f81d50746 0x158443e88510f5e 0x2caa3b4c0d71126)) (q (w 0x24523f8c88d0fe2 0x224c3b48c990c1a 0x30643e7476981ae 0x1ebc42889010ed2) (w 0x7542e389808ed3 0x185c2cc8cbb112e 0x224c3b487670c4a 0x7562b0887d01ae))))))) (q (q (q (q (q (q (w 0x189418e89111975 0x214437a876711ca 0x1f3c65680d71126 0x7541dc82b915ce) (w 0x1ebc42880d11606 0x3462b0887d08fe 0x75606b8b6f1125 0x157c0ad8ce91111)) (q (w 0x75440f81d70ada 0x185c44b85c70e62 0x35c449876f0e2a 0x25ec06881fb110a) (w 0x18940ad8cc683ab 0x35c44981d502b7 0x1d9c0ad41d581a2 0x35c44980d103aa))) (q (q (w 0x207c14c898281a3 0x2ab4030820f1362 0x78439881370c4a 0x225c34d87670c56) (w 0x1cd447d889b0cc6 0x31f408b8c8d0c2e 0x1fcc1de80d11102 0x35c4498851111e)) (q (w 0x326c0fd88850f5e 0x17fa068c0d71126 0x142c2a540d78bde 0x7561fc84b682b7) (w 0x15aa0fdc4850971 0x28ea107c56f197a 0xe5c17345618bb6 0x1da61c88ae08e63)))) (q (q (q (w 0xa7c11e853f1416 0xa642ff47af8552 0x214632489bb0bd2 0x258a446c5e50b29) (w 0x18a2488c36f06ea 0x18bc4e24981898e 0x15b413e864112c2 0x157c54685c70b1e)) (q (w 0xe40ef49838b52 0x27de2b5824f138b 0x258432086090ada 0xd443d64ae18b8e) (w 0x253e2af894e95cf 0x2e92581c4ed1285 0x28ea583c23d1376 0x45c16c4b2b871e))) (q (q (w 0x8f25ebc901174b 0x191432082570616 0x744150822c97b7 0x175c2b841d180f6) (w 0x253e2d3894e8baf 0x1f92632c5090949 0x16cc3f04c678c3e 0x2e7e5cf813298d3)) (q (w 0x31f603b83e111e5 0x2032640c5110ca5 0x6f45a14c8f8c2e 0x4444d04c998376) (w 0x2a760ff8a9c9343 0x326264dcb3d0265 0x16843f04c998eda 0xbb440682eb193f))))) (q (q (q (q (w 0x32b6284864e9957 0x203265cc5811005 0xbac3f082ed1932 0x1c409c4cab9956) (w 0x1b9e37389929977 0x75c65ec5c71889 0x331e2cc859b1006 0x20541ad852512d9)) (q (w 0x33260de899318c2 0x332416d81170ff5 0x331c64f4cc9837a 0x24043b38625198f) (w 0x32ac3f48cc919a3 0x326417a87e09993 0x32666638cc90fda 0x331e64c82f71019))) (q (q (w 0xb2c2cf8cbd1005 0x166417c87e112c2 0x1fda65ecc99101a 0x25ac4c087a30dca) (w 0x1a644c988150c56 0x85435d86c31202 0x1f8465e81bb037a 0x1fa466387ed05f2)) (q (w 0x1dc64c880d1956 0x326440682f90fc2 0x26c44ac8ad08dcb 0x1f0c40a852d19ba) (w 0x201c0dc8a391326 0x1dc10a86bb1202 0x1fa40dd81bd197a 0xbdc3f649599956)))) (q (q (q (w 0x31a464c880d12b2 0x1b9664c880d0dca 0x160440a835b0ac1 0x24044bd899318c2) (w 0x167c03b82150d76 0x1fb40dd81bd1006 0x1fa417c87e105ee 0x2c1ec45619956)) (q (w 0x2f742f38ae50ad6 0x4e407487a30b8e 0x157c40386ed0d32 0x1fdc37287ff18a6) (w 0x76c517495980ee 0x14e42f98ad117bb 0x1f0c4ac8993102a 0x157c6298077135e))) (q (q (w 0x6e40de87fb13c2 0x1f8417b87ed100e 0x1fa437287ff05f2 0x2c5a2b0c5611956) (w 0x256616d86ed0d32 0x1fa40de8561022e 0x16bc17c87e11956 0xa145d987888ac3)) (q (w 0x1b1410a821300e2 0x6ec0de86250ee2 0xd1417a87e1193e 0x1fa41ad83670fda) (w 0x84e2b0880d1956 0x1fa41098cd118c1 0x84e2b0880d1956 0x6f410989d30f85)))))) (q (q (q (q (q (w 0x1b943ff8cab0fd2 0x1f0c1ad8af68427 0x33440de8b7718c2 0x1fa43fd8213102a) (w 0x84e2b0880d1956 0x84c08b8cd105b5 0x32ac3f48561101a 0x179451d4213837a)) (q (w 0x176c2f98cb88ac3 0xbe43f046e5837a 0x1f0e2d28cd88f13 0x41440a83db1565) (w 0x25ec16d89930b06 0x2d0a559c1bd1202 0x18a42cc8ab30d76 0x6f426287c31006))) (q (q (w 0x1f8465587e90376 0x6ee17b87ed05f2 0x20542ed84ff0cb9 0x264c2c08be306b6) (w 0x24044bd895118c2 0x1dc59986bb0d86 0x6f464184c30fee 0xbe43f08cab0fd2)) (q (w 0x6ec3ff82131022 0x1f842cf82f70fda 0x1ba432846bb85f2 0x6f44c986e986ce) (w 0x20523f0ccab0fd2 0x314c2ed87e10bca 0x6ec3ff86bb1006 0xf620ddc2f70fda)))) (q (q (q (w 0x182c25f46bb886e 0x6f451a47e18cbe 0x4dc03b87888fdb 0x45c3f686ed0d32) (w 0x32ac3f481bb0ff6 0x1e2627a854e8377 0x323a401caf10429 0x6ee10988110376)) (q (w 0x2f0a109c46b0a9d 0x41425f4a3583ea 0x2bc60dd8c669567 0x164457bc457148d) (w 0x2ece2f28c2a9667 0x2f0e0dd86210fc9 0x31865e189810fed 0x100c27f86e50cad))) (q (q (w 0x19144dd8677094a 0x1e8c63288150c56 0x18dc099813701ce 0x1bac37687510d32) (w 0x6e40de87ed022e 0x20440dd87e5100e 0x6ec57041b995e2 0x20440dc87e905e6)) (q (w 0x6e663087ff15e2 0x31920dec60b0939 0x19de08b8403991a 0x1d3a0dcc5af0371) (w 0x113c2ae46e58bda 0x1e8e1b683aa8ea3 0x2a923f4c42b09f9 0x118c2a647ed8576))))) (q (q (q (q (w 0x201e30d880c8fff 0x6e60dd87e50372 0x2eca406c3c7188d 0x16bc4f048118b52) (w 0x1fec5e187f7102b 0x11442fc41b98372 0xf623fbc5ff0c0e 0x173c32447fb8072)) (q (w 0x173423a860695e3 0x2f0e1a589749767 0x6ec3f281b9100d 0x6ee23f84ba8373) (w 0x214225dc5ab1469 0x1404047e58b56 0x16bc570407f80fe 0x201e21c817a8103))) (q (q (w 0x138e27184eb0825 0x21460dc80e51615 0x192450a860b1881 0x3fc1a88a358c8a) (w 0x2c2e00a8bc695c3 0x8525e3c5a11875 0x181a61dc1e700ca 0x1f32620c5cf0552)) (q (w 0x1424285887b177e 0x318643a87ef09fe 0x25aa18bc3170949 0x10dc3244c678c5a) (w 0x323e231840c98d3 0x16542f489b11771 0x1a4448082db03c2 0x23c409b887107b6)))) (q (q (q (w 0x21d43f7807711fe 0x45c4c0886f18c2 0xbb442789e110da 0x318617c881d0b5e) (w 0x4d448cc91918c5 0x326608b807707c2 0x20740ba87ad01d2 0x21ac176884f05f2)) (q (w 0xf6c4c14c9f98c2 0x4d434888fb18c6 0x45c64f887100ee 0x3a442788750fde) (w 0x5d43d68c6110d6 0x260e17682f9103a 0x15cc30482cb1559 0x1dc50683c70ad6))) (q (q (w 0x21b466c886f0b8e 0x21ac17c881d1306 0x16bc0ba87ad18c2 0x318608584a69307) (w 0x132c2ab4c9f87c2 0xa543f886d89957 0xc1c16b46d98372 0x160613285808fe3)) (q (w 0x4d265cc3e10afd 0xd3c3244cbd822e 0x42c2524cc78b9e 0x31ae63582d89993) (w 0x1d02668c3e1094d 0x2fda62dc54f18b6 0x121425f4bf78202 0x339612081ce99c7)))))))) (q (q (q (q (q (q (q (w 0x33a6288850b1175 0x33a43e985090fbd 0x33ae30b88d499d3 0xa042f783f500bd) (w 0x33b62f985948503 0x12a2677c5f30cbd 0x146425249419282 0x185c45c4cf18232)) (q (w 0x165c2de8a8e99e7 0x1d463a885568b2f 0x125a547c4750ab1 0x14542524cf58982) (w 0x183c24e45158222 0x33e6088813699ef 0x33ee2a6842b0a95 0x198254dc1b91535))) (q (q (w 0x6e433246618372 0x19be0dc866e8ccb 0x19b2333c1b90ccd 0x6e4367466d8372) (w 0x1b460dc86d08d9f 0x19aa365c1b90d95 0x6e433e466b8372 0x46e0dc811a8cfb)) (q (w 0x258a5cec1b91739 0x6e45c349638372 0x2cb60dc8b2c970f 0x2c52118c1b90461) (w 0x6e45a34b158372 0xe0dc8002968f 0x2b5a5afc1b916bd 0x6e46104ad78372)))) (q (q (q (w 0x31560dc8c549843 0x181a0dcc1b91221 0x33f6142891188c6 0x320267fc46512c5) (w 0x33ec2094c8186da 0x19b435b81ec9a03 0x341636687369a07 0x19b436747e98fd2)) (q (w 0x32406581869a0f 0x27fe14289fe9a13 0x3204685cb970f09 0x9243004c8186da) (w 0x45c18b4d0d84a6 0x1d72688c0e91a1f 0x230400a800b0022 0x345633784129a27))) (q (q (w 0xeac1d7835d170d 0x34662d885fe9a2f 0x346e24381210971 0x6460be819102fd) (w 0x1eca372c6e51475 0x5fa68ec0ef01ce 0x280a68fc25904ae 0x44418b4a038382)) (q (w 0x8cc11c83549a43 0x141c280871c9a47 0x349e13285e29a4b 0x2392694c38f0cbd) (w 0xd9416c895f92be 0x34b61e48d149a57 0xc6a697c1010939 0x15b2698c6090c22))))) (q (q (q (q (w 0x106c699c56b0ff6 0x2aba20dc5bf0b76 0x168c2c84aaf8c2e 0x164402e858e9a6b) (w 0x31c61f98c709a6f 0xb5a69cc61b108d 0xf642b94d3b83ca 0x15b417b89c49a7b)) (q (w 0x16ec11b85af0ad6 0xd143214d3f8b7e 0x185c30d88d9108e 0x34fc46a85bb0b82) (w 0x350634d81349a7f 0x31fa6a1c1e5042d 0x88c2b64c7f8d32 0x16fc2dd82291a8b))) (q (q (w 0x185269fcd3f1a8f 0xad42df85c108fe 0x352e07382c49a93 0xf626a6c1171365) (w 0xf6c2c74d4f806e 0x15b44e2856a9aa3 0x16fc2dd82371aa7 0x355e23d85fc9aab)) (q (w 0x16f41108d599182 0x2a0a6adc5bf0b76 0x168431287710d8a 0x2ffe08b8bfe9abb) (w 0x32362848c8d0951 0x235441682851ab9 0x8ec11b82b31ab6 0x16fc2c881e11a7e)))) (q (q (q (w 0x2c7c37a4d5b8b7a 0x356a6afc3ad1abb 0x16ec4de4d5b8b46 0x356c30d88470b7e) (w 0x16424decd5b0b4e 0x26f446a85ad043e 0x87e6ad85bf0b7a 0x258a4dec47f19e9)) (q (w 0x16ec6a24cf586c6 0x3bc6904d458b7e 0xc7c19286d09ab7 0x22d423f841a9ac3) (w 0x3554163861517fe 0x16fc2dd85c10ada 0x106e69f8875050a 0x106c42f82ed1aa9))) (q (q (w 0x1dc5c7441b9a8a 0x1bbc0f289928b7f 0xcb44b14bff8ee2 0x35626b1c3231aab) (w 0x8dc15985bb0b7a 0x356669f8d450476 0x79c06480250235 0x85c10c81370272)) (q (w 0x12842ce80771a86 0x1a6c36286ff1346 0x18943b8888f050a 0x23546a2882d0b3a) (w 0x232c69f88750836 0x1424473488f843e 0x1d9c47d888f116a 0x23542ce8d590c4a)))))) (q (q (q (q (q (w 0x20b410f88cb0836 0xa144b7441b9a8a 0x355a447cd3f10ea 0x25c24b7c5bb0b7a) (w 0x17f41ad84ff08c6 0x25bc46086590cae 0x3514159841b11ba 0x8ec2de85c1046e)) (q (w 0x34fc43a82850b76 0x223a11dc5af046f 0xace31287710dfe 0xacc2de85c10cb1) (w 0x8dc2cc823b11aa 0x106e1cb8a968567 0xc02447c11111e1 0x8ec11b82d30452))) (q (q (w 0x1dc10c48c19a7e 0x211c6a488a692df 0x230442f861b0c32 0x2f2423c23b11aa) (w 0x41466848a7810a 0xea418e8aae9183 0xa1446082e706b6 0x1dc437f821f1196)) (q (w 0x22d4312876711f6 0x235411b8599108e 0xea669f88750476 0x351c4168bff0c49) (w 0x8dc2cc83a910be 0x8ec46a821f1196 0xacc46e8d3f10ea 0x217c15a8d388753)))) (q (q (q (w 0x1664416862517fe 0x235410f88cb046e 0x237469f88750476 0x8dc11483a90566) (w 0x351c541882c8453 0x166c31287710d8a 0x78410f88cb050a 0x1741fc421f8452)) (q (w 0x8de16183ae8453 0x87e10f823b11a9 0x17fa11dc98d1749 0x87e2dd85bd043e) (w 0x45c1b387f50ca9 0x23ec66842b38a12 0x32342be89ac8587 0x45c1b382b30a12))) (q (q (w 0xea60e382c48567 0x32b43c0872f11cd 0x16bc10f45bb8a12 0x16f65ec83ae843f) (w 0xeba416c97f026d 0x1fd44ad48479742 0x32e242fc367022e 0x265c10c474d8e9a)) (q (w 0xfe245ac3af10eb 0xd40ef48c180ae 0x12ae28484aa9197 0x33aa46ac1090265) (w 0xd6c56c421f843e 0x14342ee864e91bb 0x25c60138b5e92b7 0x2e1a3abc66b0ead))))) (q (q (q (q (w 0x1c94236498d8cda 0xaf408e8a6e88db 0x10c42a747258906 0x24524cbc467081e) (w 0x87e10f88d90b82 0x1bc03386650dad 0xd8432845c1852a 0x29be03b840e91b3)) (q (w 0x2abe08581150cdd 0x2c7e3128b1f0ecd 0xb6a5ecc4eb0a9d 0x1aca5ffc1170086) (w 0x11242034ceb8cfa 0x33ac0f644498886 0xdac1b086ce99d7 0x29a607e8a689a73))) (q (q (w 0x11a2222c44512c5 0x21a4312446989e2 0x34fe2968b3090d3 0x2abc33783e9094d) (w 0x233c4bc88d09a8b 0x1cdc27d4d478f72 0x3d406d44fb8d9a 0x1b361a28ae681eb)) (q (w 0x85410c825f03dd 0x68c0d887d495cf 0x85467282169a93 0x2dfc1a38ac89aaf) (w 0xf341ee8d14868f 0x356630882e696ff 0x164a6b2c2e910c5 0x745b44d678406)))) (q (q (q (w 0x740128b9a96d3 0xa2614486ca9737 0x7260e483250589 0x17a6b4c5c70c05) (w 0xc1c3294d6b8142 0x168c2f2876a9adb 0xa2614782889adf 0xa3e1af83690d95)) (q (w 0x212a6b8c3210755 0xea45674d73926e 0xea62e38961063a 0x2dfe1e483e316fd) (w 0x34d26bac38512d9 0x102a69ac55f0bca 0x21026bbc3e300d2 0x15aa6bcc86f05d2))) (q (q (w 0x17cc4d54d7b8c12 0x35fe2d1856a9afb 0x36064268d351085 0x35fa6c1c5d503bd) (w 0x210c4968d7f8abe 0xdfe10f837e9b0b 0xdf211ec21f0479 0x87c4dd437d843e)) (q (w 0x282e10f8a0a9377 0xcda19ac21f0669 0x87c1c74337843e 0x1d3e10f874e871f) (w 0x2b424d8c21f1361 0x87c0054ad1843e 0x93610f824c8017 0x4256ac21f15a9))))))) (q (q (q (q (q (q (w 0x87c00a4011843e 0x208610f8820802b 0x2ee25dfc21f177d 0x87c5e24bb9843e) (w 0x2ea610f8ba8978b 0x2f9a5e6c21f1799 0x87c6014be7843e 0x2b1610f8ac49807)) (q (w 0x2caa5edc21f17b5 0x87c3f24b2b843e 0x1ebe10f87ae8fcb 0x2c2a583c21f160d) (w 0x87c6944b0b843e 0x280e10f8a029a53 0x1d8a10fc21f0dc9 0xd8c36746e58016))) (q (q (w 0x2c00a873e9b0f 0x362e00a87209b13 0x2c00a80110e91 0x363e1ed84a69b1b) (w 0x1b9600a80110dc9 0x74c6c8c5cb0ad9 0x74c2e585729b27 0x5438c4d958b62)) (q (w 0x30345684d978016 0x32561cc8c949b33 0x19026cdc3990479 0x21401d4435886a) (w 0x2c0088d8a8077 0xc7c19286ce9b17 0x367e19787a69b3b 0x33ba6d0c5ed1361)))) (q (q (q (w 0x29405d4cef8732 0x18e03181369b47 0x369614c82a30479 0x2246d3c1470479) (w 0x36a64dd817f02f2 0x36ae0d281b10f99 0x36b61c9838d0479 0x2c326d7cd651095)) (q (w 0x19026d8c5330a76 0x2ac02f4db38b9a 0x93c3244db583e6 0x14cc29d8d129b6f) (w 0x33bc30485969a27 0x17fa2cbc23d1406 0x33be2d585e50546 0x36226cbc0111b2d))) (q (q (w 0xdec11e4d898022 0x1f962e387e486f7 0x104a133c26703d9 0x2bd467d8aaf0882) (w 0xef428480ed0a9a 0x36ee1ad819c9b73 0x34621bdc38106f5 0xf346964d19925a)) (q (w 0x38c076866e9a5b 0x36fe23785589b7b 0x279e6d689e70479 0x16c46bdc5c71af5) (w 0x10ac2034dc1922a 0x37165f383b69b87 0x476091811d1129 0x16b4599cb330b25))))) (q (q (q (q (w 0x372607487bc9b8f 0x1eda6e5c0e90f81 0x36e42514dcd81d2 0x36e631b8951094a) (w 0x28ba6e7c0e90f41 0xbac4244dd183a6 0x16426e9c61905e6 0x11dc3b94dd58bd2)) (q (w 0x14fc3b44dd788e2 0x19d46314769847a 0x376628589888ceb 0x14ac5de4ddb8232) (w 0x14ac3b94bbd8c5a 0x25ac5de8caa9bbb 0x2ef60d288df06a2 0x180a655c52b1b7d))) (q (q (w 0x14cc3b94ddf8bde 0x2c4e03c8b129bc3 0x378e2e385b10ad9 0x27d26f2c5d50479) (w 0x165c4664de787c2 0x165e27f83db07c2 0x37a62b786bb0ad9 0x1aea6a0cd410e69)) (q (w 0xde2b7856d006e 0x27aa6f5c61d10c5 0x2c4a6f6c3e903d6 0xf6c6314b138542) (w 0x37c630e88c49bdf 0x1cd469686ef15dd 0x37b608b8cd11bda 0x20da6f9c61d1095)))) (q (q (q (w 0x11226fac7a90696 0x4da224c3dd18de 0x283c6e44a27944e 0x283e0eb861901ba) (w 0xb643768699121d 0x283c6fbc11718df 0x318a507c61911be 0x2a5a1ffc13507fe)) (q (w 0x23843ed8df98c56 0x283c1ad836706ca 0x283e30c88c311be 0x23846fdc9791b91) (w 0x241c6fec1170806 0x186446f8a0f022e 0x38062fb865e9bff 0x184c50887730a76))) (q (q (w 0x27d42cb8d0e9c07 0x8e470182d101ba 0x191c2ea85d30ed2 0x203c27787bd06a2) (w 0x37f22cbc62b03ae 0xff45fc4dfd8c32 0x4cc4fa889d0d36 0x100c47085971bfa)) (q (w 0xd943ed8619022e 0x237c5078dff06b6 0xbe443b88610c3a 0xff630c8dd305ea) (w 0x37ba2cbcbab026d 0x32843c6489d91f6 0x1f240d2859700e6 0x283e21081171256)))))) (q (q (q (q (q (w 0x25b44d5827f1375 0x283c4268bab9266 0x134c22484fb0856 0x212c42087e709fe) (w 0x374c06888350c3a 0x123c1fe80e90842 0x1dd466e87c88893 0x213437789331376)) (q (w 0x112425289290e6a 0x210408b87e70842 0xbec41b861d1096 0x374c41a86191092) (w 0x374c41a8df707fa 0x37e43e4444987fa 0xd6c1b38365109a 0x20d430e884b0892))) (q (q (w 0x210417d88371ba6 0x112630c83fd1092 0x15b421981d907b1 0x16cc32086090ad6) (w 0x13ee389840c89a7 0x34b46318067158d 0x15642318a0f16fe 0x34421080e3034a)) (q (w 0x24ac3e485130a2e 0x20d408b892909fe 0x24ae1fe88411ba6 0x1ec624887b10e55) (w 0x2a3437683db17e9 0x157c2b7821d05b2 0x3441e38ded1086 0x144c28b88490b66)))) (q (q (q (w 0x374c41a81171252 0x24ac3d883fd0c32 0x11241fe8dd3106a 0xf6c546887e8f63) (w 0x23ec16e8c6303c2 0x45c39587270dde 0x23ec6688d809257 0x33e44dc869103c2)) (q (w 0x6943c687c900e6 0x1e32507c117035e 0x30741428061012e 0x1aac1d68cf9123a) (w 0x1f2439a86f50d22 0x14b42a884a517ae 0x212a04bc11709fe 0x283c04b861d1756))) (q (q (w 0xbec41b87e70842 0x21242d9884d0c52 0x18dc1ff40978c32 0x124416c86ed0d32) (w 0x21243d8892b012e 0x374c41a8619022e 0x25e22483fd1082 0x1f2454b862b1be5)) (q (w 0xd6c1b38365109a 0x374c41a8841012e 0x186442482fb106e 0x16cc314409787fa) (w 0x25c2a184c907ff 0xff442484a1091a 0x2f2c56840978c32 0xb0e161869087fb))))) (q (q (q (q (w 0x1dca224c2e90fdd 0x378a248c51f0a52 0x14ec6f045518abe 0x24762af88108f63) (w 0x18bc11e8a031ba9 0x324c668492b8c12 0x2a5e28b8d2c941f 0x25a3a6c74d0f01)) (q (w 0x78416d4ac78c42 0x2f2e61b87409757 0x3523abc7570b89 0x11bc3b940d587c2) (w 0x2fe62e5860297eb 0xb9a147c667051d 0x11d42ae4c938726 0x2e865d083aa99bb))) (q (q (w 0x249e49389c90ee9 0x34520bbc14902ed 0x30a1f3c3e907ce 0x118c20349c9814e) (w 0x361e1ae8d869ba7 0x37862f983991475 0x32ac48a84751761 0x24543048de29bdb)) (q (w 0x181c3178da49bdf 0x16c42e38ded122a 0xc740bf4ded901e 0x26ec6d280d69be7) (w 0x36943c94dfd867e 0x16c42e38dfd1602 0x37f628c8d208f27 0x184415d8dd50479)))) (q (q (q (w 0x2c2a6ffcdad05ce 0x3704316846f08ea 0x37be48a8def1012 0x13fc28c8d7511c1) (w 0x380e235840c9aeb 0x12ee25d89bb1771 0x4ca5dcc6ef1961 0x14ec6c44e058222)) (q (w 0xf6c47b4d898a66 0x38264dd86449c0f 0x882705c1bf1bc5 0x132458e4e0d976e) (w 0x7841ed86629c1f 0x1562331c5910b1e 0x2ada708c455089a 0x333c1bf4ab788d6))) (q (q (w 0x196422d896c9c27 0x2bdc5fe4e158c56 0x12842468e0e9c2f 0x45c47f4e0f8a86) (w 0x142417b8843106a 0x386e17b88189c33 0x383c31082f11c32 0x35042524e0f958e)) (q (w 0xf6c0f08a8c9c33 0x35066a08cd09c3b 0x387e08885191c31 0x2102696c3bb1a59) (w 0x267c6ea4e2185ee 0x18bc2ea823d133f 0xd2c32281b1197e 0x157c17b87e70842)))))))))) (q (q (q (q (q (w 0x36ec16e4e238b4a 0x2ff40f0805900aa 0x23ec25383db151a 0x13fc34881ab1202) (w 0x387c70c81350f92 0x45c03b85a50abe 0x36ee71182f7106a 0x18e4210892d197d)) (q (w 0x326441a4e1f85ee 0x36ec70f82f71086 0x188470d86211c42 0x2b1e5638e0f05e2) (w 0x20d264cc2f71099 0x13fc6884e0f85e2 0x33141bf87a912da 0xbdc688c62b0fce))) (q (q (w 0x18845638c99199e 0x326617b8e0e958f 0x20da563c621158e 0x386e3108e0f9306) (w 0x13fc18b4ac7958e 0x188417b88449c3f 0x290a563cac710e6 0x2b1c2cc85430942)) (q (w 0x38862e7837e9487 0x210440c8dbb1085 0xbc417d82f70c42 0x167c4e54a439486) (w 0x2b1c17d82f71486 0x32646678d109397 0x272c17b8621109a 0x93c0ef49cb9c36)))) (q (q (q (w 0x2b1e055823c9487 0x17cc688c74f1265 0x28ee667837f1476 0x2f0c6994ccf901e) (w 0x2f0e2af85c70b46 0x15ba699c6211091 0x17fa6c1c56b1b06 0x2b142f285611c42)) (q (w 0x386e02c85929b77 0x2f9a710c2f5105d 0x71450c4e239602 0x1542712c599037e) (w 0x272c699455183ae 0x24a628489289c4f 0x1f6a714c5091a1d 0x45c4944e2b8222))) (q (q (w 0x38b617488609253 0x206a717c37d1b89 0x1b7c1624e3185d2 0x389e30c8e268dbf) (w 0x23fc6e48bc31199 0x45c03b848d1c32 0x230c49a855691ff 0x23fc27f85190a12)) (q (w 0x272c250848d0996 0x38844e58e271c5a 0x23fe30c89cb1c4e 0x333c4668dfb1a81) (w 0x38846998077022e 0x238469982e910c2 0x23fe30c88ff1396 0x181a5e1c5cf19dd))))) (q (q (q (q (w 0x186443b4ccf8b9a 0x23fe4e588ff19df 0x8f243ac29310e9 0x8842f485e7084a) (w 0x173c304862d0c5e 0x179c58849cb8b9a 0x37943244b118bca 0x1914304862f1716)) (q (w 0x38661c8823c9a83 0x17fa710c29f0c09 0x2a22713c5cf0496 0x48c5234a89853e) (w 0x7fc65585951bfe 0x17fa716c9bb034a 0x38d66ea8e3384e6 0x26ec1a985ed1655))) (q (q (w 0x38ce13e8e329c6f 0x15b271cc7b11661 0x191a71dcd530492 0x2c441104e3d8c5a) (w 0x366e1c88d9a9c7f 0x18bc720cb8b0479 0x17a47164e438c12 0x2a5a716c9bb06a6)) (q (w 0x2dfc25384a3022a 0x15b463487fa952f 0x171c55686090ad6 0x36b40ce4b7f8b5e) (w 0x391e0408d329c8b 0x3832622c5a31889 0x17cc5954e0d8c12 0x392e12e89629c93)))) (q (w 0x2cc26f2c62f1bc9 0x19409b4b319a26 0x344e03b8bee80cb 0x363269dc35b1a75) (w 0x37943244d8d8a66 0x39364dd8de58c8a 0x727c1ff1925 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(21,515044718053547161499015979150),(27,1044959372592316565),(29,59243416400319521383055493),(37,129659876868988179732037639),(49,153933104422919),(50,153934379532295),(63,11275468937),(64,139104932495528),(75,6235476935654773530676),(104,1491011),(106,15680200893645053263880),(107,1062977069301235887),(122,63475284052849770200481939),(141,212945636025492529259076435972),(142,9150409306713055330424),(170,127008022798471),(171,292768064666525718),(173,1585320401323089951),(186,16980025501),(187,8080394567646874599564),(198,4611978786491718869014),(200,8228094621026117386380),(220,2576128490155799620174094440783916),(221,1121518367436087446),(222,138003005079700),(228,11363487112520941248532),(231,1315079681447600132),(232,8560068465856640852101),(234,69521425955105635693084806),(239,810742502202318980),(246,10847144907794660253702),(247,10847144912193109417990),(253,999919528296767638),(258,819750800968704134),(259,1035923583082487942),(260,1035927981128999046),(261,1035927981531652230),(263,8560307171481238175876),(265,193520556802065),(271,9408978994413220372642),(272,9187550532977523703905),(276,126457663250599),(280,307041168527758110209454997532),(283,11806208970290171781141),(285,391848905870377015),(286,102266259734690),(294,1139514071697440930),(307,10847144917140509089798),(308,170427993677839),(312,128452426897000134244352014),(315,1400689310483333182),(320,591804859909034297331337461895),(324,14610298719827592028177),(327,2150098845719631791801134055735300),(345,4685936918815998222391),(351,3468379737512246435871),(353,154488296628246),(367,9187523500932721074310),(392,18791718920),(395,51682885156884),(396,972895731106570390),(409,1585336894333083677),(410,869298644079460514),(411,869298643609600157),(419,77077212224100529488519325),(428,1135011022027219100),(440,1720444882952609823),(445,869299743725289634),(446,869299742987010207),(447,1148524020670759074),(455,1148522920622260386),(458,9298023808193663434908),(461,100067437764742),(463,1144019871287656606),(464,117661771554950),(468,1387247786604797972),(476,80273342496835),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(487,1459212463857246212),(492,116561924366468),(499,2150190460839210870385628521054212),(501,12027736550504854511622),(506,126458200178887),(507,9187550532977523703934),(508,126457663250566),(509,126458200121478),(510,1148539962314211487),(511,16711876777),(513,4685909891719199383574),(521,15053020595190753755202),(523,923326993851793540),(525,1148555359033942175),(526,932334193106534532),(528,98966516178965),(529,986377388634980484),(530,119860593524899),(538,139104999841997),(541,1067447680156934276),(546,2251609936497483573855380341899308),(548,100617461981248),(564,1585335794821341201),(566,262472305868950137102397882384),(581,981902380739747986),(584,9408956494009484279928),(597,12618144956902162350135),(599,176478126571600),(602,1396185707164516383),(605,76473118420315873448575133),(617,9335174027360849240233),(623,8301904127413720400020),(625,123314344747336099095494722),(637,1914087021606387720),(650,188022595969055),(653,2555846082063747991168796903096350),(671,1148555905367113890),(680,139103724544169),(685,1013428677844263072),(688,140204712976574),(704,13208337187765423038502),(707,131407277514886),(708,139654889193525),(709,127558517104804),(715,468418346275225608),(733,572017632728588375),(734,3579091739246523285552),(735,3837215535395447840806),(736,163422896224259110650398244873),(738,200118431744044),(747,1017926228882333860),(748,999917878962200726),(753,1648378493358686254),(764,1144045712428351662),(795,3514711),(816,1751936540138848260),(817,71939646596776401702412310),(818,1769950938648330244),(819,1787965337157812228),(820,129757942939685),(821,1751958533056086060),(822,1823994134176776196),(823,1842008532686258180),(824,7748447747163028619411),(825,188574767759422),(826,3837386685926659776550),(827,572010484829003831),(828,3547445),(829,16980123829),(830,1769972931565568044),(832,3318031),(833,3350799),(835,3481873),(836,3547409),(837,3252501),(838,887303695062114436),(839,572010485298987070),(842,3449113),(844,3514649),(845,3547417),(846,3318043),(847,3350811),(849,3416349),(851,3547421),(852,3514655),(853,3547423),(856,3350821),(858,3252519),(860,3350823),(861,130306356584580),(863,3449129),(864,3481897),(866,3547433),(867,14352044320389790793794),(868,14499618272979467206722),(869,1783483730447679532),(870,1139514621720789020),(871,1819512527466643500),(872,1842030525603495980),(873,14942340130748496445506),(876,1176501089039917271056484411686916),(879,1265544484197007380),(880,3449141),(882,981897982156111924),(883,1337638912679927846),(884,1400689310483095607),(887,3547447),(888,13208337187766832390185),(889,80273342496875),(895,3547457),(896,3252549),(898,3252551),(899,3285317),(900,3318085),(902,3318109),(904,3449161),(905,3481929),(906,3514697),(908,756685010740740136),(909,954843394345042004),(910,14610298737421724516418),(911,864771401797632064),(912,1134987379439861884),(913,1143994578694602878),(914,959367336615452819),(916,3416405),(918,227055460081734),(919,3449175),(920,9408663734191356371094),(921,423386198426705958),(924,963850593599782998),(926,1148548761762881695),(927,819735405523927094),(931,3579082725450198777904),(932,1035908187637710950),(934,1724939137402593367),(935,1139516821281816738),(936,123709555335328),(937,140201759989950),(939,4021867631414518071340),(942,1008886589873487968),(945,810728206269186100),(946,4401810305995681375456423547379846),(948,631406246227570903356657623197),(949,130857454854342),(950,19932323944),(953,1117012568181407864),(954,1396163717603188767),(955,3416445),(956,19931512840),(958,3137857),(959,13245230641827243393032),(963,869283249304879120),(964,1585335794821365789),(969,1139524516520935581),(977,1441221704109490207),(983,77075699519013497903227025),(984,9408956492908697215096),(993,136904701649111),(1008,77077802650529023699435670),(1010,1139537710660468893),(1012,20605184100368234344513846969725632540),(1014,75564874335441879613825181),(1016,1396149423549374502),(1018,210560637919254),(1019,9372008966515296960686),(1021,116561924366501),(1023,193528073035870),(1025,13909313428480787251208),(1027,7564052382712339865754),(1028,9334989355584723427484),(1029,130857454805197),(1030,136905037242437),(1032,140204444541154),(1034,16711868629),(1040,1148541615004549255),(1046,47833453608968),(1053,139105000071341),(1059,292766964349304840),(1064,1823994134915096582),(1065,4685896380920652816415),(1071,572008835561562167),(1076,544992733879058492),(1082,97020134239597841040416776),(1087,1035926876180766772),(1089,1148547662855143593),(1091,810733703222796349),(1093,123709958062287),(1094,1148545463832068262),(1095,423386198426509320),(1096,1148544913740587177),(1098,1116972980930379896),(1100,117112082432069),(1102,227062506512439),(1107,62870046285209169761992837),(1114,31434469656952309457125384),(1120,126457663250575),(1125,810742502202318997),(1130,153935319040019),(1132,1720444884026400827),(1134,1720480069539602523),(1138,1441187618913443871),(1139,188023401332823),(1140,139105000063037),(1141,2892057),(1142,436900847075622920),(1143,1720444882952577055),(1144,423386198426435592),(1145,436896997308620808),(1146,108313439240333),(1147,1540284404713701407),(1148,9408812373322977894598),(1149,3383639),(1150,2810185),(1151,139094060081216),(1152,3383607),(1153,2547993),(1154,154485544902678),(1155,34088551628820),(1156,572003885611655199),(1157,1400689309610598431),(1158,7564052382712138514580),(1159,153937466810388),(1160,129757942775889),(1161,140203706269907),(1162,2072826),(1163,2072795),(1164,154487222747191),(1165,51682885156872),(1166,17114800359),(1167,138003206545556),(1168,1396163717401862175),(1169,17114833132),(1170,3383679),(1171,391851654850732063),(1172,572010484828979255),(1173,76473819401112416182149282),(1174,130304208502836),(1175,130306355986516),(1176,9297884160865784561694),(1177,17114833084),(1178,9150310206077084893214),(1179,2089213),(1180,105561572999232),(1181,92367433465896),(1182,1441187618913329169),(1183,140204712665269),(1184,1589822351347335190),(1185,572017632325910620),(1186,4685968444013859700798),(1187,76171550976138523995766814),(1188,1148555358362935455),(1189,139103792021700),(1190,436900847076171846),(1191,127006882062505),(1192,3514721),(1193,2892097),(1194,176478126587984),(1195,4685896367174139985942),(1196,30239321538582),(1197,1720444883556900943),(1198,21542936680),(1199,1400655222267109407),(1200,2072764),(1201,262470492037476332793191841836),(1202,1148549309102653602),(1203,138552693194805),(1204,118761685950612),(1205,139104999612573),(1206,140204712902846),(1207,1333122667527872548),(1208,207994783005536658841307095046),(1209,3416373),(1210,16980222140),(1211,414377899525832712),(1212,140204712566941),(1213,3383655),(1214,139104194724048),(1215,154487222747158),(1216,136904768757973),(1217,1139547607808778304),(1218,1139538263033618601),(1219,227055460081686),(1220,436900847076171798),(1221,138550545711189),(1222,2150098845719447346883892655210500),(1223,127558517137613),(1224,118761551708365),(1225,1396185707835744294),(1226,571992890830938150),(1227,12987985065750416695304),(1228,1139540462594072772),(1229,1017933926403367090),(1230,274854729019115366590001463342),(1231,70126220951330177221517472),(1232,69824827367455),(1233,1441221704109391903),(1234,3837359668177857445896),(1235,3837359667078345834504),(1236,3837359668177857462280),(1237,140204713033950),(1238,572008833883758630),(1239,292764214899236872),(1240,1139514621721690274),(1241,227052842434582),(1242,1540300898059345990),(1243,9224371956382669463709),(1244,279253416017051656),(1245,1139514621251829917),(1246,123709488275652),(1247,194072325898302),(1248,572010484359217183),(1249,572010484359241759),(1250,887308094182588581),(1251,1126024165750956215),(1252,62871780364728738858016904),(1253,76473819477676912409370721),(1254,8781695130759341244500),(1255,6936691930377139396748),(1256,127558515990565),(1257,572010482681298975),(1258,194068164886588),(1259,3579091739246523301948),(1260,8781695134059420057773),(1261,130857454665901),(1262,6936754981872038215825),(1263,139654889193557),(1264,136904768676053),(1265,139654889898110),(1266,116561117970485),(1267,4503148070659668846165739286274198),(1268,1071984268556165296),(1269,3210048754887929675798),(1270,153934379532305),(1271,1720444884026400823),(1272,62870636590033324993511560),(1273,18790645765),(1274,47833453879316),(1275,71335183664430754255143077),(1276,1017933926738911410),(1277,18791718932),(1278,32947139699609123953328172),(1279,1071986469256175665),(1280,238048428613670),(1281,1040433780048076967),(1282,6936818032816711508108),(1283,3837359667078345818120),(1284,1477237857080344617),(1285,851279847053607069),(1286,436895897662758920),(1287,463918594536169494),(1288,1148538315596882077),(1289,972895731307806868),(1290,1139514071965794452),(1291,139650057355349),(1292,139103792021668),(1293,1585320401457291293),(1294,1860056469454905382),(1295,22078996488),(1296,71333560125763489279221905),(1297,153935319212039),(1298,100067638419510),(1299,292768063860949000),(1300,11275468809),(1301,154487894016080),(1302,436899746758688776),(1303,1139538264241578148),(1304,19931496456),(1305,7563957791726800871560),(1306,1139527816331042964),(1307,2629913),(1308,1396151622304055327),(1309,1148557008704118946),(1310,1121523865598214356),(1311,1396220891536605206),(1312,6715317457704702353462),(1313,851279296895164548),(1314,819741999438938135),(1315,117661570228358),(1316,153935184723973),(1317,226505905651804),(1318,1044959372659425413),(1319,136903627808916),(1320,292766964349321224),(1321,154485075001375),(1322,138550679355445),(1323,6936696435076882399379),(1324,117661570228391),(1325,62870636653085369849487502),(1326,1441220604597764125),(1327,138551350526005),(1328,3579091736498750930966),(1329,7674624745369370738828),(1330,67102504256071074493677710),(1331,117112082432133),(1332,118761551274117),(1333,9371909852130196578344),(1334,63475173286816934754680979),(1335,1477237857751433257),(1336,116560313163828),(1337,118761551200403),(1338,69824827285535),(1339,139652204838965),(1340,116560446799925),(1341,8080520668986331078804),(1342,124258908332187),(1343,1720444882482896927),(1344,130857454641328),(1345,1333122667527872550),(1346,1540300898461999135),(1347,819740899793092629),(1348,7674633752569565028488),(1349,1724939137402593318),(1350,136904701427878),(1351,123709957972128),(1352,8302007728900404797638),(1353,1013430327178879174),(1354,9150553435095270719608),(1355,6936898553258704797160626622840850),(1356,6936754985170774499476),(1357,314470321470415540720478142508),(1358,1071984270166646959),(1359,1013431976446255264),(1360,1044962122310148135),(1361,544992735355519031),(1362,75564874335441879278280861),(1363,1013431976379195542),(1364,138552693194873),(1365,16913170553),(1366,16980590780),(1367,1842020080779714564),(1368,140203706310846),(1369,999917328870719511),(1370,15503769766),(1371,12101532540045590077457),(1372,3800421126440300625942),(1373,67102393539577835217404049),(1374,4685968442362645954608),(1375,9408852906269715611798),(1376,1017928977191755954),(1377,6936718953624775065733),(1378,1148544911525945506),(1379,6862963503626974257287),(1380,1148539963522252962),(1381,9298194926832661831741),(1382,138004548583588),(1383,139104060211364),(1384,9408839372378203242655),(1385,11437373174605322436639),(1386,869296994543485073),(1387,1787965339640979460),(1388,1720444883154198590),(1389,1130522268155822230),(1390,153933574111237),(1391,1585320401323122719),(1392,139102516584605),(1393,130870057179807956064346120),(1394,1139531116677685405),(1395,6004321182859828938078344638955526),(1396,7932901679850289528979),(1397,968373436358566035),(1398,572010485097603134),(1399,170428463505427),(1400,16980082861),(1401,14093884489946423025695),(1402,1585336894333083733),(1403,131406002446470),(1404,869299739899117598),(1405,1585320401255964703),(1406,153937332396051),(1407,77078171589914098054824056),(1408,16980082875),(1409,4686036005155297280085),(1410,972894631594729629),(1411,9335115446478148223133),(1412,9150589481488032718968),(1413,981897982156251301),(1414,981897982156210240),(1415,62870636594536924620849285),(1416,1076487319165960318),(1417,52292277418492987725455495),(1418,14647975849154721423391),(1419,18790817814),(1420,170432825581599),(1421,3137817),(1422,16711999704),(1423,572023680109625406),(1424,9150553421901131186296),(1425,210015244132399),(1426,1720444882952527919),(1427,64987621585689412278812680),(1428,74960485212607560323203220),(1429,9408979019151762096290),(1430,32038895664264827462058000),(1431,1396185707433091110),(1432,77078356061852385919885408),(1433,8560329705974331129990),(1434,1612345848115683335),(1435,1477288986652753928),(1436,13209454081026391023695),(1437,869298644079050780),(1438,18858582120),(1439,9298163434072474353694),(1440,1148545463832150192),(1441,1333122667058085924),(1442,119687567288490562035482690),(1443,20605184100368234123130393486312914948),(1444,210015244607582),(1445,1720444882952659003),(1446,10551960975468025602070),(1447,66527432982536),(1448,140203236507838),(1449,9408974489713611079710),(1450,118211795779732),(1451,1477237857751449641),(1452,14094897809208430542927),(1453,1720568580225638479),(1454,1441221708136063035),(1455,207993875794555024665588318212),(1456,108312969494662),(1457,18790817812),(1458,1441220604597854239),(1459,1477237858892283921),(1460,10920940888539839766533),(1461,118211795386437),(1462,76170185763930494244798588),(1463,8120721449),(1464,968391031027835037),(1465,544992733879042096),(1466,7932955736241568268447),(1467,170427993604127),(1468,140204712566957),(1469,7637744768021773295756),(1470,1040449725315408017),(1471,139104932757692),(1472,1837529677708247086),(1473,76471568700152851159310493),(1474,23689609224),(1475,14905446628855839596585),(1476,626472621138396292153590710429),(1477,1044962122311065775),(1478,981902380337037398),(1479,31434469665959508711882760),(1480,1148548762098712766),(1481,9150287690829337731133),(1482,614085362838499057492575682680),(1483,238048629997628),(1484,999917329072046230),(1485,10921224649951181709317),(1486,519972560299795235629690440237428496515116),(1487,292768064666255380),(1488,292768064666238984),(1489,1589840494832894014),(1490,170430141284407),(1491,227053312335894),(1492,1148539963723579554),(1493,170435509936150),(1494,16980336828),(1495,89464348038150891455676424),(1496,9335183041156771053688),(1497,1139538264174731440),(1498,869299194304913553),(1499,210022760964190),(1500,1950128462002315286),(1501,9150661547879103561848),(1502,5030594719408646270371490887073912),(1503,9408979010355534774431),(1504,9372080983420290474079),(1505,1148557008703955113),(1506,9335178503470605254818),(1507,126455112474729),(1508,1148554809681100897),(1509,194070715285591),(1510,77077212206081183176712349),(1511,122408425186410819356295234),(1512,119688342092277903713206338),(1513,237503035326526),(1514,8228216247351033626654),(1515,227054990114871),(1516,1585320400853270605),(1517,1139548157497426082),(1518,1139538264241643693),(1519,8228216242957416915008),(1520,170975534678024),(1521,1585335794821480533),(1522,1585335794821480477),(1523,106115355779234),(1524,999917328870326343),(1525,999917328869679127),(1526,154487894032464),(1527,436900846270316552),(1528,9297978721614351212598),(1529,959366236432547868),(1530,9150598490336890814584),(1531,7859209291242790887558),(1532,130855843791021),(1533,1860056469454905366),(1534,70126220951332925597876358),(1535,1396163716931723271),(1536,2941209),(1537,77077802695561169266270353),(1538,7564011834922329342097),(1539,17114833101),(1540,197368176230455),(1541,7674633752569565028492),(1542,140204511191199),(1543,29059375112),(1544,53198639737299335484866695),(1545,4685968444011913281567),(1546,963857187447693335),(1547,12987985065750416711748),(1548,170428664832031),(1549,1477290084553752584),(1550,10551960984264655495182),(1551,1396172513696210991),(1552,51509735027119074660969475826635653124),(1553,1612345848116158543),(1554,7674638256168252850309),(1555,1441187618913361937),(1556,1585320400517718047),(1557,9408961004756541432034),(1558,3088737),(1559,213312571277356),(1560,193520556818449),(1561,463924094242095191),(1562,57430433512784046031290513),(1563,227056064118871),(1564,69521204589670402033369222),(1565,10920940922624901677063),(1566,98967321780264),(1567,127558516908205),(1568,1139538263033618577),(1569,1585320400987488287),(1570,15839584420),(1571,136905037242564),(1572,6752265023136403062824),(1573,972895731307823254),(1574,7859128219301800099880),(1575,1121523314097315975),(1576,140204712665245),(1577,136905171460193),(1578,6936846556150277352341345514569732),(1579,58337718276893112024162344),(1580,123709488275604),(1581,3579082729299496189974),(1582,188031454339094),(1583,563003285842878486),(1584,188022327394323),(1585,188022327394359),(1586,1540300898059345942),(1587,139102919237789),(1588,139101979844796),(1589,207262103035926),(1590,137454457340082),(1591,391847256132861972),(1592,8523395679382683246727),(1593,14227628085),(1594,436895897662857245),(1595,118761551708293),(1596,8191322758109539254407),(1597,549710667370013849059780083844),(1598,463924093771915295),(1599,235848801165334),(1600,572010483352567839),(1601,2040024),(1602,16711950551),(1603,1139529467276435661),(1604,423386198426435604),(1605,1531277205324726301),(1606,38386973832966430800666646),(1607,1477295583722520584),(1608,999917878962176135),(1609,6752310067929776644246),(1610,140202632143007),(1611,1396185707164459030),(1612,136902150111284),(1613,66527432982548),(1614,1130525566757953671),(1615,188023401275411),(1616,123709957603473),(1617,1697914238821498888),(1618,47833453608980),(1619,68009715161149554038136982),(1620,140204511650014),(1621,123708950970527),(1622,1720444884026662999),(1623,1062977070576410805),(1624,1396185707835744278),(1625,1148548761964372158),(1626,140202833731774),(1627,1396185709312221239),(1628,1612349146718330967),(1629,153934379515921),(1630,1261055728110698504),(1631,139104060186781),(1632,16980123805),(1633,1121518367436087431),(1634,139104999710877),(1635,16980025517),(1636,188022797295635),(1637,140201625632927),(1638,207263780880439),(1639,1139538263033880752),(1640,188023401275414),(1641,2547999),(1642,118761685950597),(1643,423374102791970842),(1644,136904768757975),(1645,140204712517791),(1646,123709555318944),(1647,8560307180278941778052),(1648,18790662161),(1649,999919528229519510),(1650,1315079681783144452),(1651,1071984268623028369),(1652,1144031963700273247),(1653,262474118076930293647676858374),(1654,9408884439712303276198),(1655,136352327442496),(1656,1540300897387995167),(1657,138552827387990),(1658,17614096554156082120668585983862038572),(1659,124808865546388),(1660,153937466613768),(1661,193520556818509),(1662,129757941997617),(1663,2150175605558518084890695901233196),(1664,1010265461440143036158426333250),(1665,252559716987521837668862312452),(1666,12876304794493026664514),(1667,262463237744553761983627837444),(1668,10551960982613777358867),(1669,210560839303228),(1670,1071984268623061157),(1671,51682885427220),(1672,1148557006153826466),(1673,436900846270488596),(1674,262470492037476332790507159556),(1675,122113314174702019414515753),(1676,8781460923787038916660),(1677,999917878961954963),(1678,116558701961237),(1679,1067448230181314708),(1680,51682885230612),(1681,864795044384989340),(1682,119687567288493311217205314),(1683,1648378493358686257),(1684,77078245444448234050519202),(1685,292766964819157014),(1686,32039855016569794759639046),(1687,959382182505652357),(1688,1022421581635739802),(1689,136351522422869),(1690,17114652838),(1691,1071984270166999175),(1692,14905541226988472623148),(1693,1396220894757969961),(1694,8707908154466382413956),(1695,1148557008301383839),(1696,9335097463416794046626),(1697,89464348038150891925479432),(1698,123625283092460845251313668),(1699,8486317494716502687772),(1700,869283249305419806),(1701,1387141674136010781),(1702,227054990057510),(1703,116561924366485),(1704,1071984270166999111),(1705,8707908162161353261224),(1706,20771337592410081520240230993746149422),(1707,732948758678933967724783665156),(1708,1022421581300023446),(1709,423386199433322527),(1710,176480139853886),(1711,572008834085142576),(1712,15089914069593136472110),(1713,2535563670948496279326200072478766),(1714,1135013221117165622),(1715,8560329705973257527431),(1716,139104194527408),(1717,59847953106111429574983815),(1718,1720444882952626235),(1719,17114652870),(1720,1441187619047694365),(1721,140199813152820),(1722,626472620400485963268558086175),(1723,12101532534548031938567),(1724,1008906928287907892),(1725,139105067139268),(1726,1148557008704356527),(1727,15839584452),(1728,810739200848347188),(1729,76473118397796776538341508),(1730,882804491333451828),(1731,14905446628856175190060),(1732,9408843892471176093750),(1733,1135026966690889852),(1734,77077507507122496574054502),(1735,188029843726358),(1736,127558516842660),(1737,127558516842665),(1738,13154754729),(1739,981897982156013608),(1740,9408965499556048683167),(1741,1148522919883980959),(1742,14905446628856040955950),(1743,6198808639032118452264),(1744,9408979019701920637090),(1745,53199193144132843315757192),(1746,102266461036706),(1747,6420241645857945133211),(1748,626450254129021398712042291345),(1749,1013398437381013534),(1750,860288145685758111),(1751,1135013217291386932),(1752,9408843892471847182400),(1753,16980590797),(1754,59848285192545700758487175),(1755,139104060022949),(1756,1062190941012775684812911058965),(1757,9408979015856448610466),(1758,1842018981268070406),(1759,123709957988512),(1760,16980148393),(1761,12101532537847171039300),(1762,7121298999747663904928),(1763,75264155684703894810968198),(1764,1116978477548609557),(1765,1144000075715485717),(1766,1008892084881104917),(1767,711654508736004117),(1768,1139538264241578153),(1769,1477295583722520644),(1770,1044962122311000230),(1771,9150598490336890331256),(1772,436899747228540950),(1773,436899747228737567),(1774,74961702855362755492569208),(1775,1062963875161702575),(1776,1148557008703971487),(1777,139103388901540),(1778,139100838805666),(1779,56630687752212),(1780,1044959372592316548),(1781,138550679609398),(1782,76473708689088690867396728),(1783,9335065916778388725916),(1784,138553498271829),(1785,720662261975318589),(1786,9334903780586948034588),(1787,47832917008404),(1788,1148557008301441183),(1789,77078356169926128364593173),(1790,69824827088916),(1791,574474000446782233771974582422),(1792,9408965499558397722799),(1793,12101532540045724098568),(1794,153937466613780),(1795,1540340480477945887),(1796,1139548156356477085),(1797,139103388901539),(1798,945862059296734858826667008094),(1799,1139547607807819828),(1800,123708951290016),(1801,1148557006153965730),(1802,140204712779966),(1803,591805464999363113123472277638),(1804,9408699760789754757279),(1805,8560329705973257265287),(1806,136904700387367),(1807,122601385148436),(1808,1071984268623077521),(1809,1139516821214732450),(1810,16979877993),(1811,1139541563179245741),(1812,572010484828921876),(1813,1116979577060253719),(1814,42041541457722319791378008431584862365),(1815,58337607609941672034828447),(1816,869294245159551016),(1817,129757942767783),(1818,8781713156156658827439),(1819,9408978992213727133853),(1820,77078356169938776976777336),(1821,8707908162161353302184),(1822,139104060399804),(1823,616564265785070720821954068577),(1824,70126220951326328595251362),(1825,76473819401112416920371362),(1826,549700692145365843807275499662),(1827,1139509673046507605),(1828,77078356093366037902622882),(1829,433311053604868139712348897324),(1830,139099899183261),(1831,8523220018653901873302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ba423c077108d 0x15c2517c5d51b6e 0x2f5c3484db7849e 0x36426e848a9ca3) (w 0xaec4e3831b01b3 0x1a603482168577 0x338a26ec0330d19 0x130466a468d8a5e)) (q (w 0x338e0e28e0a938f 0x350a705c539177d 0x18e46c24d438b3a 0x1da650587689b0b) (w 0x2cc24e5c5a91395 0xef41f34b319a7e 0xa062f4828087cf 0xd1a2c0c1e90b01))) (q (q (w 0x16ac25d43478716 0x2c4e0d08b128977 0x3762140c27d0501 0x35f45ed4dd98222) (w 0x1dc65e4d7d92da 0x394e4d98690997b 0x1a444b68901147d 0x45c687813309fe)) (q (w 0x343e2648c82947f 0x37da5dfc52d177d 0xb2c6224e5586ce 0x190272bc5c716fe) (w 0x16bc165856d0c12 0x396624685c716fe 0x391a72dc2ed1035 0xbcc5124e599cb2)))) (q (q (q (w 0x285a72ece59144b 0xf6c2c981e1147e 0x16b472e89f50abe 0x15ec04b4a179cb2) (w 0x21344228843147e 0x396450b89f50c42 0xbcc41a49f59cba 0x28fe0eb8de2942f)) (q (w 0x181a72ec0730271 0x283a269c4d30532 0x176c5e94a0f822e 0x157c16c86630dde) (w 0x18841b38a0f1086 0x23fc2d98a25022e 0x396417c8e5913ea 0xb9a4facd330cc7))) (q (q (w 0x14846ee4a0f8c1a 0x2f4e64a8e4c944b 0x8f26eec3c71b81 0x26c47218dad0576) (w 0xad42af8e4f17ba 0x397e46685a31cb3 0x20ba5dec6391779 0x41472f4e6196c6)) (q (w 0x123425084a511ce 0x2a5c2054e5f901e 0x1dc1f0859f193e 0x168c08e8e58952f) (w 0x2a5c4668c4503ba 0x23ec3898e5f0a26 0x37f434886970fb6 0x1234250882f1cc2))))) (q (q (q (q (w 0x27d4407889311a6 0x198c2e3886111c2 0x198c43089f505d6 0x36b455d89e6952f) (w 0x2aee1b38c6e93cf 0x2a5c47f8e5511c1 0x17a44d84a978cc6 0xf6423a8c690bfa)) (q (w 0x157c622856b03ba 0x2caa637c5c70b46 0x2de440789331b42 0x18ac3d88d989657) (w 0x2de64078c0716f2 0x2a5c5bc8d210fb5 0x249a6ccc66313ea 0x13fc65488cd07c2))) (q (q (w 0x21845bc87db1b32 0x27d447f86631656 0x1f02331ca970c56 0x249e07487ab0cee) (w 0x289a4fac1e51329 0x12345bf407180e2 0x23fc4938a2786a2 0x289c6e6492785da)) (q (w 0x249e3318e47124e 0xa1c1468d6d0461 0x842513c3ad0756 0x11942714211970e) (w 0x4dc2a6854b155e 0x1cd447d869b0e82 0x21843ed80771cbe 0x1e0c513836706da)))) (q (q (q (w 0x3a46dc88490dfa 0x198c31c80ed01de 0x1424417889311a6 0x249c46188e111fe) (w 0x289e07487a4924f 0x2a5e250848d1a1d 0x249c7238dfb0cc5 0xe647004927952e)) (q (w 0x17c461543998a76 0x1e9a54bc55f0b4a 0xbb45434b2b81d2 0xf8433a4b7982ea) (w 0x11c42ac4d6d83ca 0x2ae60f28ab888e3 0x45c55c8c6f0f71 0xd9c513848d01d2))) (q (q (w 0x5d46e58b2b11fe 0x391c493866316f2 0x17cc4d8893296f3 0x30ae2af85a51856) (w 0x2ae461580e91a8d 0x2efc6e783650232 0x18e45138b2b150e 0x18ac4b5864b11fe)) (q (w 0x198c7238b7905da 0x28942ac40e9924e 0x4740ce496b834a 0x6946d68a25015a) (w 0x1dcc18089a10fb6 0x192447081dd0ba6 0xd446338933142a 0x23fc42482330746)))))) (q (q (q (q (q (w 0x3746e480ef1c9a 0x3a440789270cc6 0x249e5eb86f481d3 0x9dc60f4a15875a) (w 0x134a13bc3670bbe 0x39342468639125a 0x25c2cc84210fce 0x198c07480ef108a)) (q (w 0x34cc04bc0e905f2 0x19dc4bc88e089a7 0x198c1758dc910c2 0x25c46180e911fe) (w 0x17d452348ff89a6 0x29d45de87da92f3 0x21841a8893311c2 0x123425082eb1b92))) (q (q (w 0x23fc04b80e90cc6 0x389c321409789a6 0x15842f2838f0b9e 0x186404b40e98c56) (w 0x157c4fb8c44812f 0x15845e1838e89a7 0x198e0a984e08c87 0x190e32181c51121)) (q (w 0x176c173835b0ca9 0x4142c985950c22 0x24944da84a507b6 0x220a448c50911f6) (w 0x171c6228d350436 0x220e67187e48437 0x23fe4d88b010479 0x71440b85e50b21)))) (q (q (q (w 0x182432249f78382 0x2a1e6d682e6944f 0x29b255cc10b062d 0x134c4b04a6d8906) (w 0x21aa595c5a30b8e 0x3dc5394b7985e2 0x267e513899e94e7 0x289e41a82f1106d)) (q (w 0x2eea5dec5e90c09 0x38ec2ff891707a2 0x157c2d185c70ad6 0x2eee04080971152) (w 0x9361db829b0499 0x16845dfcb3d0271 0x186c41a4bc380ee 0x18ac41d89229857))) (q (q (w 0x319e30d88369077 0x2eea637c0a50e9d 0x2eee5dd8c3d1786 0xd2c726829d076d) (w 0x366630d883c9a8f 0x18926d0c61b1099 0xef44da4db98b42 0x372e6dc8c3c936b)) (q (w 0x373604280fd02fd 0x14ac6e7c0a70339 0x4446ff87da9bf7 0x329440781f9020a) (w 0x169c4a78dd107b6 0x32965dd82f30abe 0x20226fec2750479 0x1b62700c54d08c6))))) (q (q (q (q (w 0x2c94120836100de 0xebc1d58e5d0272 0x1d0437f869b124a 0x213c1068e010e96) (w 0x38ee49b88649c4f 0x181c4e5c9cb0c89 0x15343c78463055e 0x1912723c5ad1862)) (q (w 0x391c3a089251c1a 0x1f947134e0d8b5a 0x389e41a87eb058a 0x4e42a684010945) (w 0x1b8c47d869912a2 0x383418e8e270dba 0x42c08a8e3b0a12 0x18ac5ed85608dbb))) (q (q (w 0x1f2a706c7eb10ca 0x7d46f08ced1c0e 0x23ec63288651c1a 0x16b436e81330d22) (w 0x2eec652886110b2 0x2ecc2378bb08dbb 0x95c15189850c82 0x203c0fc8d411bfe)) (q (w 0x4443ed810505e6 0x37ba5d8c5a705e6 0x203c2508d411c5a 0x1e8c4704ca585e6) (w 0x24cc53f88e099db 0x18ac70f865a9c0f 0x1e8c5cf88e106b6 0x249437e8e07063a)))) (q (q (q (w 0x381e70286910d32 0x381c3ed85a71949 0x2ec617988771762 0x260227dc4fb0d2d) (w 0x218442a8ca58b5a 0x2eec04b86dd1762 0xbbc17d88608dbb 0x1d0236ecbbb0dba)) (q (w 0x390c48a4bb19122 0x2ec42a68463130a 0x1f9c420884d0a12 0x1b7432181f90c36) (w 0x11ec3c646439776 0x7e46ff89851cba 0x37fa4c2c9fb0fce 0x1a4447d84a7020a))) (q (q (w 0x253c6e883db130a 0x186c3f381f90abe 0x23ec6c7894e894f 0x1f240888e050d22) (w 0x2ef2253c61b094e 0x253e72682af08f6 0x190c5dd84a70db9 0x190e0b780ba894f)) (q (w 0x2616190832b0d9d 0x129e5dd85a7094d 0x2ec6315852d1af9 0x129e36e84a71855) (w 0x45c30d8abb106d 0x186c10d884c8dbb 0x2eb210dc4a70dba 0x179c2f48b0b0e9e))))))) (q (q (q (q (q (q (w 0x378c1e882ad1a32 0x15d431c8d850abe 0x186c36ec83d0fce 0x1d8a10dc21b012e) (w 0x86c17f4abb81ee 0x86e25382d30c46 0x129a52bc0f714ad 0x32944354b0b921e)) (q (w 0x24046588bad90ee 0x45c04b8b0b0d22 0x261a585c21b094e 0x31944374bbb822e) (w 0x1a4448088fb1962 0x129c08b8b0b121e 0x1f6c5d888e09617 0x1f425d8cca5101e))) (q (q (w 0xd6c5d888ad1bf2 0x1a444808ba50eea 0x25c08b8bad0266 0x231c62e896c975b) (w 0xf8c21884089763 0x1ad423381ed0a9e 0x140428386cb12c6 0xb1412083ae977b)) (q (w 0x2ef42524c5d864a 0x1b2c35a81ed17fe 0x1ad608b82d301a2 0x317435a856111b5) (w 0xd6c08b82db0aea 0x2ec45d2836306ba 0x1d2c5d2835b022e 0x240447d87130dfa)))) (q (q (q (w 0x1a5c34c869b12e6 0x83448786930d22 0x129c10d8b0b175a 0x2eb61ad85608d6b) (w 0x4cc3488901174a 0x45c58586b510f6 0x12463146b5894e 0x2c2e2848bba8093)) (q (w 0x33c43ed89351bd9 0xe8c487869111f6 0x66a5d8c2fb0a86 0x114422782831b4e) (w 0x2ec471488c29777 0x2ec451d88e09763 0x86c35a82fb101e 0xd9411d46b5894e))) (q (q (w 0x21345d68df69477 0x210409986911616 0x212441e85ad1302 0x86c25381170d6a) (w 0xb4c17f421b812e 0x2c72253c4a70436 0x86c04046b5898e 0x23ec632421b894e)) (q (w 0x1ad441e44a78d22 0x2ec62138962975b 0x291a5decdab0f59 0x164c2c884570022) (w 0x18b424e8a0307a2 0x169c2af860b0c5e 0x181409183a097ff 0xd4c14c85e91bfe))))) (q (q (q (q (w 0x16ac6a084bb1c9a 0x186c3de43a183f2 0x329610d80e71106 0x328268cc61b1185) (w 0x6bc6504d418352 0x4400a83be9943 0x35f61eb83d1084a 0x2242652cca50605)) (q (w 0x1f943d5489183f2 0x16ac4484d8f8fd6 0xef61de84a29123 0xf8e03383e311e1) (w 0x2ffa4bcc9790b25 0x36ae65f86450baa 0x347c47a837b0499 0x1332126c34b02fe))) (q (q (w 0x127424c824d0362 0xd2c65f86450c16 0x218440788a90f7a 0x37404b84a10c36) (w 0x936652821b01ce 0xc0a47acdef1655 0x128447a83a18742 0x26843e488350fce)) (q (w 0x380247ac24d106e 0xc0c28488910e82 0x93447a8841106a 0x20d43f384a10742) (w 0x93441b89a10f92 0x19608a80648743 0x2caa448c11507c5 0x11945a348f585de)))) (q (q (q (w 0x20d447a83a09343 0x12044db424d849a 0x45c63243a18c5a 0x2fd65fa896a91eb) (w 0x186c3de88831655 0x2f5c3b3488381ce 0x37445ff89149657 0x20f425085ab0abe)) (q (w 0x2cac6e54bff812e 0x212441b836717fe 0x93410d80dd1106 0x12841a58daa9107) (w 0x1ef417f80971152 0x220c16980dd0c36 0x2ffe10d80e7049a 0x2ffc17f80970db9))) (q (q (w 0x93612682d31106 0x363a36ec5091495 0x93410d80e705e6 0x8de11b82189107) (w 0x220e44180810499 0x246a525c691026d 0x1f94040491b80ee 0x131c3db880117ff)) (q (w 0x1f943d64c65963a 0x32fa652c2fb0fde 0x2024e5c34b1396 0x9346328403194a) (w 0x220c08b821b01ce 0x1e5434c8ce098cb 0xbf4658894f0dda 0x253e3fc82d310d6)))))) (q (q (q (q (q (w 0x253c1a581b1133d 0x1ecc3fc88a11c9a 0x253c2a184c8929f 0x12846328b1d0b52) (w 0x86c073824d012e 0x2ffa441c883022e 0x253e441824d0fce 0xeac4cfc361170d)) (q (w 0xbcc0404bff875e 0x220c126883518cb 0x33ec19989a0994b 0xf8c3a0854d0a96) (w 0x39465281171616 0x211431c894f0f52 0x1ad442085091072 0x86c1268097107a))) (q (q (w 0x2264205424d9106 0x22666f08e089107 0x3924704494f8c56 0x25d24d0c62b1076) (w 0x45c5224ca59c6e 0xc7437a88e4948b 0x21dc43087db17ae 0x26844a7835b0c8a)) (q (w 0x1ef4315856118a2 0x93430d880f11c2 0x8da4a7c21b01ce 0x253a11bc6ff0d8a) (w 0x1f9417e49a198ca 0x205c3e089a11396 0x1ad4073824d118e 0x4da3f2c21b129e)))) (q (q (q (w 0x27dc07449cb97da 0x14ec4d540e98b52 0x15844fb8bda97db 0x32fe3158de10b52) (w 0x1bb46ce86a91699 0x1eb44908a150476 0x16a42b08dbb06b6 0x1eac28583e30cda)) (q (w 0x1e943dd87b70f42 0x21ba1f1ca4501a2 0x15863ea88591476 0x3824501800f1b8d) (w 0x157c62985f305fa 0x191419f883b18a2 0x191418e85610c56 0x3a465f83e318a2))) (q (q (w 0x128435a87e50c56 0x38407580e7049a 0x2262074c94f0436 0x21aa19fc62b0ff2) (w 0x24cc662831d1476 0x268442a862b012e 0x22b43d9833f0fa2 0x39c126809701d2)) (q (w 0x24dc42640e98436 0x36a210dc0e9049a 0xccc5a2424d8342 0x283a19fccfb0a9a) (w 0x28405e43e38726 0x17ce3a88d7c8ac3 0x2e02354cd191081 0x173c71747e58da2))))) (q (q (q (q (w 0x20ee32286490c5e 0x348244cc1e51365 0x39c18b492181ce 0x171c2d184d2929f) (w 0x20ee0d1883a89a7 0x26863cf84730c05 0x26ce57c8bb50f3d 0x4645d28c7f0dd9)) (q (w 0x1dd648087748233 0x87a501c0730f35 0x335a10fc34906fe 0x87c4994b458196) (w 0x2fb62f58bec9703 0x441e181030939 0x35f421280150016 0xddc08c4c7f8ba6))) (q (q (w 0x13ee27d8138997f 0x4e268ccc7d0fbd 0xc9c07386df8dbe 0x287e50f840c9a43) (w 0x24546e0862d1af9 0x35f26d4c7931b1f 0x314c62385e7122e 0x129c65e4dab8b8e)) (q (w 0x204440244a7822e 0x3741d44805838a 0x116c3014dbb893a 0x372e2378dbf1b8f) (w 0x232e2b888cb0939 0xce43a78be71bbd 0x377e28f8ca88673 0x36826f0c07719f1)))) (q (q (q (w 0x14ec64a4ded926e 0x180c23987989bdf 0x1c5a6fcc2850526 0xc042058a0f181e) (w 0x9d42d188d107c2 0x17bc30185fd04e6 0x12741e38d7d08de 0xf1c06a42758c16)) (q (w 0x3114567869711a2 0x9d406e82cf0272 0x205c47f85a100ee 0x24dc66386391276) (w 0x25841a2862d0b8e 0x1d3c6f240d5922a 0x303e1c58cca84eb 0x37446d280d70479))) (q (q (w 0x16c42e386090c5e 0xe261c48cb281af 0x1182429c51910a5 0x35c6c743fb87f6) (w 0xe2206bcce3122a 0xd146d043898bee 0x3026604857e8bef 0x33e2671c0cf0205)) (q (w 0x32ba6f2cbd70d22 0x24544b080810c12 0x2602657c5af0b8e 0x31fc4cc4e018b5e) (w 0x10941e149999afa 0x182c6d980111c0f 0x266424b8a7314d2 0x394470249999afa)))))))) (q (q (q (q (q (q (q (w 0xd9c6f24db386ca 0x1a4444e85949bcb 0x45c4dc813703c2 0x381666388fe913b) (w 0x35b2447c519111d 0x17b47104e0d8b3e 0x332c6f78e189c3f 0x363629d8d8c9bdf)) (q (w 0x2e1a41dc34b1075 0xa7c0154e198da6 0x9744c24e218466 0x1b4c66388ff1a2e) (w 0x152c67d846509ce 0x261468b48ff8a9a 0x119c279854e9c4f 0x38b614383ac9c53))) (q (q (w 0x1b4c713ce2706c6 0x23fc28385011c52 0x23fe46d88170f82 0x38b26b8c3611ae1) (w 0xd1461e4e2d86d6 0x258261ec81d12c2 0x18e449c89370bee 0x180c43f8dd28bef)) (q (w 0x1f9c4658be7078e 0x171c1a2834909a6 0x18bc305860912c2 0x11ac3c84be7922a) (w 0x15342318603053e 0x2f9c3f788371c0a 0x171c32785db0c36 0x1d9c49285f70a12)))) (q (q (q (w 0x18943b789510e2a 0x30412a802a8bef 0x1f9c19c86e497cf 0x16842fb4dd3868a) (w 0xb3c24e45f7987a 0xa4c4d04acf959e 0x17bc2d08b73050a 0x205c7028acf1afa)) (q (w 0x171c31c893b109a 0x2454316860b126e 0x180a49dc961063a 0x1dbc14289510ffe) (w 0x2f1a3ffc62516e6 0x17bc3ff85991c6a 0x20647028acf1afa 0x182c30485c70fc6))) (q (q (w 0x258418e89150c5a 0x268630d893b0a12 0x249432785db0ffd 0x16743ffc6250ece) (w 0xc742e384d31086 0x186c49d850912c2 0x14243ff44d39342 0x38142f38e348fff)) (q (w 0x1ffc2cc8e25178e 0x24ec2698acf1afa 0x182c316831d0c36 0x171c48a89610c12) (w 0x19ec35444d38bee 0x1f522fbc4d30c46 0xa7c11e46a99476 0x1bfc6fc83ae8fff))))) (q (q (q (q (w 0x17bc2d086250ee2 0x21044d88acf1afa 0x2454305862d0c36 0x21bc41388010b8e) (w 0x258418e84d30bee 0x17de3668df489a7 0x57a366cb250759 0x1a6c07281390036)) (q (w 0x341427e401b8d4e 0x24ee0368aae9003 0x29224d0c06d15b9 0x24945ad4a4980da) (w 0x34165a488da95bb 0xeba6fac0a51c41 0x86a6fcc32b051a 0x142461b4e2185d2))) (q (q (w 0x193c13785e29c5f 0x38d633087028bc7 0x2d1a71dc1c71889 0x1952723c4e709e6) (w 0x2c944c24e4986f2 0x395602186669ca3 0xf3a72cc2850c0d 0x7e2068407003e)) (q (w 0x3332616cc2d0c49 0x3843374e5f87c2 0x12541264e6181d6 0x39962cd88709cc7) (w 0x210a733c59b11a1 0x8741734e698b36 0x35b43eb4e6b8c22 0x39be6558d7c9cdb)))) (q (q (q (w 0x319c1a481ab1196 0x23ec6788c3d1cda 0x182432486250ece 0x19043058bc70c5a) (w 0x30ac2698ded0b8e 0x213c6b6887098cf 0x19246338345103a 0x21a2633c5c7178e)) (q (w 0x192418e8cf186ce 0xf1c5044e6d8b8e 0x37b47368c2a9ce3 0x2822615cc67178e) (w 0x206c42d8a0987c2 0x18943b7871519e2 0x30ac06a8acf078e 0xc743058bc718ce))) (q (q (w 0x171c26986490c82 0x3745e14c2b8c46 0xebc428899e98cf 0x1a6c37f813910d2) (w 0x374a4cfc6250ee2 0xf446be846f0c36 0x25842e383491196 0x2454316860b0c12)) (q (w 0x1dc59b8dba9ba7 0x182c6e9883707c2 0x19e438a8c3d122a 0x134c31287710ede) (w 0xf847384e6d978e 0x30f43058acf1ce3 0x1c542e38961122a 0x2f1c73686250ede)))))) (q (q (q (q (q (w 0x30f46e98870987b 0x30f443882e909a6 0x6a43c54c3d9856 0x35f42058cab00e6) (w 0x1f1c1f08dbb078e 0x18b430588291032 0x36dc4654dbb922a 0x267c0d287b89b6f)) (q (w 0x1f5c03b8d771956 0x35f473888891192 0x29fc6dd8db7078e 0xc74304860b0c5a) (w 0x171c4b089151bda 0x1dbc33c89250e2a 0x134c31287710ece 0x180a6ddcc3d178e))) (q (q (w 0x36b450785ef04e6 0x1f8c3e38c491c0a 0x35dc4cf4cc7998e 0x222446487b900ee) (w 0x35f42378cc71ce2 0x2b3c53f83c707ae 0x35418e860b0c5a 0x1c542e38961122a)) (q (w 0x18943b3876f124a 0x2f1c61e8dbb15c2 0x3562698c2b0c46 0xf3c269caaf0e15) (w 0x26124cfc9a1026e 0x12045084a7f90a2 0x7f409182e69423 0x30f617788349857)))) (q (q (q (w 0x1adc332885113e5 0x3744874cc78d66 0x35606b80d49aef 0x29662c78a590b21) (w 0x27ce42889f30cd9 0x35221bc4370c8d 0x45c5a74dbb8436 0x37b62d08dd380ee)) (q (w 0x36ec51a8345103a 0x168459e8cbc9cdb 0x39b406e867b103a 0xc447274cbd9b76) (w 0x1dc434d8cf90f9a 0x168403b82b50c4a 0xd144d8881d109e 0x36ec65e80d5146a))) (q (q (w 0x2f0c718881c946b 0x32f46dd8a3501ba 0x28d422487ea946b 0x3752224cdbb197a) (w 0x157c2d185c71c66 0x25846dd89b101aa 0x1abc67283ae8fd7 0x331c4f9831d15ce)) (q (w 0x37c08a811705a2 0x2f0c4d0813701ba 0x1dc437f869b0d8a 0x2e2431280770f4a) (w 0x6fc3f98e250fc6 0x15d431187eb0386 0x11241d18dbb0582 0x1b5206ac0d701aa))))) (q (q (q (q (w 0x2532224c2950cd6 0x394557841309ce 0x1fae1b089628f4b 0x1fce41983671035) (w 0x2e2c2c789d90479 0x196430486310c66 0xe161c285e5158a 0x22924ecc61f11ad)) (q (w 0xbb44224a358c3a 0x2e2630c88a495cf 0x2e2265ec61711ad 0x186c4224cf9954e) (w 0x2c00a86f29b77 0x20544524e258022 0x38c617688450c42 0x22cc7188cbd11a5))) (q (q (w 0x32f646d893710ba 0x12da718c61711a5 0x2ed2727c47f0982 0x31be1c1819d18de) (w 0x13142608b8911a5 0x39b623788b30aaa 0x163a3b5c5e70ed5 0x187c5734e718b4a)) (q (w 0x125c1eb86f295cf 0x28d4262847f1986 0x38c446b84c51a36 0x28d642e88b311ae) (w 0x48437989c71711 0x21744598cf90252 0x10d621a8e249713 0x33e625c81fb0c16)))) (q (q (q (w 0x10d630584850869 0x12dc1ed8077143d 0x166467c8105086a 0x1554314882b08c6) (w 0x2e2446984c505e6 0x22cc42e8e6d146a 0xbcc1768080886b 0x2e266be89bc946b)) (q (w 0x234a67cc619114a 0x125a67cccf9146a 0x2b9c46b4e259afa 0x33e446b8e3119f2) (w 0x22cc21a85230a3a 0x1544464443590ba 0x2b9e2d0859b1056 0x15fc10a8e3b1191))) (q (q (w 0x12fc17383db03c2 0x1f64415812700ee 0x14441ad82eb0b8e 0x2494682865109fe) (w 0x1dc43b386c512f6 0x229423f8ae70c4a 0x234c30b861911ae 0x192c45985b905da)) (q (w 0x36ec67cc8bf056a 0x341642e8cbd086a 0x234c4228c6513b1 0x32f421a8cf91a0a) (w 0x187c418443590ba 0x3196154823c93b3 0x32f643580d510d9 0x4dc67ccbeb0819))))))) (q (q (q (q (q (q (w 0x1dc43b7869b0e2a 0x36ee30d883e9a0b 0x18521cec27f0739 0xb9a718c1c3038a) (w 0xd243244e3b80ba 0x25c41f45cf8b9e 0x186c45b4e6d907a 0x35404b871a9ce7)) (q (w 0x2400787fd1ceb 0x3544244e778026 0x22a2513c83d144e 0x39ee30d8e7985e2) (w 0x39f61d182d3144e 0x232c1d98dcb1af9 0xbbc48b83490c7e 0x258430582e90c12))) (q (q (w 0xe8c1748a271cf6 0x23321d9c91505a6 0x1cc47883e11c42 0x35d408881b30f36) (w 0x3542a183a3126a 0xba473e83b305e2 0x271c08184988767 0x109231fc47f0982)) (q (w 0xd2c0d88c690ea2 0x1fe426089bd0c7e 0x39e231fc0130ffa 0x2662465c2e91b32) (w 0x13044e38b950a46 0x31ea513c8b708fe 0x26642918e4f1a36 0x266623f84c1138e)))) (q (q (q (w 0x26641788dbb144d 0xba431f88cb122e 0x22521d9c3b3122e 0x115c301463f8c32) (w 0xbc41748d329197 0xece1d986190766 0x2666226801107f1 0x2122513c61910c1)) (q (w 0x186441e4b958c32 0x2b6c3204c699092 0x38a403b8b8495b7 0x17c41f6858e98f7) (w 0x4a409083be9a37 0x4dc00e81329a67 0xa3419688b4803b 0x35d61b38156916b))) (q (q (w 0x10c60e8cd315a5 0x4dc5f18003007e 0x1a443a08b45003a 0x45c28587751b66) (w 0x4dc058854c807f 0x45c5eb86910e82 0x7472a81368087 0x1bbc34d8aef05ba)) (q (w 0x141c20984690e96 0xa2c36586d10086 0xeac1d6832d0646 0x10e493811718be) (w 0x39c2058c61f11bd 0x17469a44698abe 0x16ac49549279ade 0xc3618683569257))))) (q (q (q (q (w 0x3162569c4e50825 0x48406d4be381fe 0xb5a15ec487057a 0xf0c25b4c1d84be) (w 0x154438c4cd38782 0x166c2d087210e92 0x186c31286170ec6 0x366630b87208aa3)) (q (w 0x21526ddc6190e35 0x32f26e5c857012e 0x35741d54e218c32 0x39c61938c809cab) (w 0x26a273cc5a50add 0x32043e84e7b88d6 0x39fe28988e69cfb 0x3a0607382c30265))) (q (q (w 0x3a0e04b80d51141 0x3a160e081c50b25 0x3a1e29a852f0dc9 0x3a2641f80d51cd9) (w 0x2d3a107c5af041d 0x171c6224b4f80ee 0x38c623f8e309d17 0x7140e0800f1665)) (q (w 0x370e2188dc29667 0x2e72718c62b1c61 0x18643fc4e8d8486 0x308c1ef84069d1f) (w 0x6fc2e385709d23 0x117c3f04e93838a 0x393a22fc19d08b2 0x11341fc47e187f2)))) (q (q (q (w 0x3a5e28785469d2b 0x7160e281bf0b15 0x22522c5cbcf1a71 0xdbc3284e998c2e) (w 0x3a762928aa69d37 0x1f8274fc51d0aad 0x1cc23f0c41f0a3a 0x38445234ea1824e)) (q (w 0x3a8e09389e69c23 0x1c6a752c63f0e35 0x3aa63908ea78c3a 0x126a755c4c10935) (w 0x1fd43294ead8986 0x3abe6cc88948feb 0x1272758c61d0e41 0x2a625f9c4f517e6))) (q (q (w 0x2a6668f8571049e 0x366268fc61f0e41 0x148c6484eb39cea 0x3ade28e8c909d6b) (w 0x3ae609b89710271 0x25c75dc61d11bd 0x1be434a8b169d7b 0x361c1d64ebf875e)) (q (w 0x345c191832d170e 0x45c09b86990dfa 0x20cc43d886500ee 0x3b0617c82f705da) (w 0x199221bc609086d 0x13b4471466581c2 0x3b160eb884c9d87 0x31ec62f85070da5)))))) (q (q (q (q (q (w 0x238c1978be51a2e 0x1a6c37e874b11fe 0x219408b81370d32 0x236c17b82ed10f6) (w 0x231c0ae80771136 0x20cc26188bb098e 0x1de63bc821891ff 0x31ee28383dd11e1)) (q (w 0x345e23384f10a9d 0x317c3a58c7b0da6 0x238c09b8ec10d36 0xbb44328ae1022e) (w 0x131c463889b11b6 0x23fc3e084c31176 0x272a47fc83300ee 0xfb43b549cb80ee))) (q (q (w 0x126c2b386289d83 0x314a763c8bb08fe 0x35b44684ec99622 0x20cc3148599163a) (w 0xb3476382ed10ca 0x92412987f69adb 0x23fc6b647f78466 0x238476288ad109a)) (q (w 0x35b6706886491ff 0x2344762c21b0b11 0x3b2e64188e09d8f 0x238a766c3290dbd) (w 0x348476687c11c9a 0x383443282f110f6 0x8cc1298c4711a2 0x37401a849503be)))) (q (q (q (w 0x22ec16081c7102e 0xd641980770986 0x311c3fbc5af0fed 0xf6c6274c4784a6) (w 0x52439187df11e6 0x88417e8b11029a 0x158c1e8817d0fee 0x93c1288c470ace)) (q (w 0x380446382c103be 0x1f0401a84c31176 0x1dc0e3887b1a42 0x21d449e45639066) (w 0x29c23980bc8fef 0x34643fb879f0342 0x2c71f88d10b3e 0x33dc240856b0b92))) (q (q (w 0x16bc1eb8077093a 0x34843e088c70652 0x20447147f780ee 0x158c01680310fee) (w 0x130c45d8e010582 0x20cc0e3887b006a 0x31422980ba805b 0x38344d94563835a)) (q (w 0x56c468846b0fbe 0xcc4471821b0a9e 0x25cc3a582c5063a 0x39c09c86930d36) (w 0x21923fbc0770582 0x21d64688e0d05e2 0x20cc24e84811d92 0x181a4d9c4c31176))))) (q (q (q (q (w 0x23441ed876b08fa 0x68c3ef8d1911e6 0x93c128817f035a 0x27142b385690492) (w 0x130c45d88c71366 0x15aa124c83300ee 0x9462d7824f8b92 0x9241e8847d99ee)) (q (w 0x1fde27a87f68493 0x238c3fb82490f81 0x231c41982c1038e 0xd426188bb1c02) (w 0x86c43a4035805a 0x130c45d802d006a 0x20cc16088e11d96 0xd629881fa805b))) (q (q (w 0x92623584af1279 0x89c4f08de71175 0x278476288ba844f 0xb0411388d10b5a) (w 0x12be1798864844f 0x1fde283846514c1 0x176c2ff85c70b11 0x7ac729813690eb)) (q (w 0x246409b41eb80ce 0x36a44714919822e 0x349462d881709e2 0x302448c840514c2) (w 0x199c1f088db10ea 0x21d644d811703d6 0x45c0f4836313d5 0x22ec43a8ec69233)))) (q (q (q (w 0x26044f088c70446 0x39c07587c10b66 0xb04257822701c2 0x12be23f8eac844f) (w 0x16ce08f81250e45 0x22b447f82270059 0xdcc681402d91c2 0x2f5c6a6801d1992)) (q (w 0x20cc0eb8da0844f 0x189443ac5a106e7 0xb346d048ff805a 0x185c47149b3805a) (w 0x22b44d98968938b 0x2ebe03b8bae93d7 0x19c03780c70ccd 0x2fa65f4840a9813))) (q (q (w 0x311e456847f078e 0xb4623807706e5 0x313e3b788fe988f 0xd2c4268d4b0f81) (w 0x153262dc31d068a 0x316c43d8b7319fa 0x1ffa62dc1c7063a 0x116c22786011a1a)) (q (w 0x191c317862d1afa 0x1dbc33c895118b6 0xb440b88ff0ee2 0x22b42b484c1118e) (w 0x311c4e289eb09fe 0x231c0168b670f3e 0x27ac45683c70982 0x36e30680da88b7))))))))) (q (q (q (q (q (q (q (q (w 0x1dbc38a887508b5 0x4da22dc02d11fe 0x2d52022c067008a 0x116e45689b308b6) (w 0x22b422d856716a9 0x1dc682445b9366 0x4dc34c8c4e8ad3 0xdcc22d810500ee)) (q (w 0x386c5fe4373805a 0x1e7e1f68a9088b7 0x1b5c08a80630529 0x984367867d0cda) (w 0x25ba031c3af0756 0x21445c346d78b42 0x22ec06a89c490eb 0xb601688ad06e6))) (q (q (w 0x7ea1b9c429079d 0x157c73c48ff8a3a 0x27162988d7c9367 0xea4f5c0771351) (w 0x157c1fb4a9187ae 0x31dc67188fe87ef 0x311e24284c10932 0x313e7168bcf0d9d)) (q (w 0x12a262dc5091285 0x45c47d8d4d1542 0x33f61e8849e9543 0x20da686c27f0479) (w 0x212a68cc2fb0566 0x34644214d21995e 0x3484179821b106a 0x86e6b9884d1096)))) (q (q (q (w 0x86c41f84c307fd 0x21341b38a1687ff 0x11e46054a179ae6 0x1f9c4dd8b7e9a33) (w 0x10cc3724d219096 0x24b43c98dc10c0e 0x1f9c5728d210532 0x20fc42585b507fe)) (q (w 0x19c5a347938436 0x119400e81370266 0x15342a58cfb0d22 0x144408789bf17f6) (w 0x2fec3c987c897f7 0x20f457682f3106a 0x35cc42683ff142e 0x17e23c9c839108a))) (q (q (w 0x11cc4044a1796f6 0x333e23c8cce9013 0xabc66788090dc9 0x17fc69185f89013) (w 0xabc404841f0c92 0x28ac72e48098aea 0x20243c68a2b88d6 0x1ea421084ef125a)) (q (w 0x212c1d185b50f26 0xffe1ff883d1ae6 0xffe1ff82fb106d 0x10865be8ccf0dc9) (w 0x11ac6ee8c1b0975 0x12ee38b87e700e6 0x1fc2210c2af0841 0x8c407681131a06))))) (q (q (q (q (w 0x397409b82910516 0x1a6c1d683ab15de 0x1cc25d86ff0dde 0x57457284210f1a) (w 0x83442588451072 0xf1c6c242919086 0x2f3c4c244219916 0xeac714854b1646)) (q (w 0x1bfc4928743075a 0x108439587270e52 0x1f2414887a909de 0x20f41b38aed17f6) (w 0x20dc17989e1106a 0xffc42182fb0b5a 0x213442588451072 0x86e10d883f1ae6))) (q (q (w 0x202148c0050205 0x1b9210dc84b0436 0x39b21ffc46f08ea 0x86c420884b1c02) (w 0x86e10d8841190a 0x210c40c8e0d1931 0x108617d8c85107e 0x181c30282571a19)) (q (w 0x49c55344bb8616 0x1ca630b884a8e4f 0x1cae2fe829d0bf1 0x86a3c9cab10441) (w 0x36453e47f18c3a 0x202629c834681b3 0x256608781e512b1 0x21223f8c7f11091)))) (q (q (q (w 0x130c5384bfb9906 0x212410d8bfb1837 0x340e538821a9917 0xd6c3c94d0d9092) (w 0x383442185e5113a 0x3264313881900ee 0x2104645883f05f6 0x2fec4248d0d098e)) (q (w 0x1cae39586069917 0x19424e2c5371389 0xbec4244a8b9516 0x34862f48c529a1b) (w 0x45c5858691162d 0x2134261883f1932 0x20644248bfb1916 0x5243724bfb9a1a))) (q (q (w 0x86c5fd8a709917 0x1747084a719092 0x16942af84690b22 0x164402e839a88d3) (w 0x1fc45d6439b8b1e 0x212453888410842 0x1a361ed868c8843 0x388a3f8ce890e51)) (q (w 0x18523a7c29d0e9e 0x33c06984b909b2 0x34e2af847f0932 0x35f426cc5c91afd) (w 0x54406d84e094e3 0x11fc24a8d7d0a62 0x2eb66c2872881b7 0x212c496892b0c81)))))) (q (q (q (q (q (w 0x16645fdcd930c2e 0x39a42af85a11032 0x47c06d4c998fce 0x157c2d18bfa81b7) (w 0x185c4964bfb8fce 0x2fec2d1855f1aa6 0x352e59289629a1b 0x305c4cb821906e2)) (q (w 0x1b14492871512a2 0x1dc43b3876f0a22 0x36c31288410f92 0x134406980770982) (w 0x31141e38d7d038e 0x343411f85cb0ad6 0x157c64c88451072 0x2fec40c85a31d82))) (q (q (w 0x8544e8840a81a7 0x1dc43b786c50e2a 0x7841ed80770c4a 0x15d44268d811ade) (w 0x2eb206dc5a30abe 0x2c8c36549d18aea 0x20d474d87050482 0x176c1f58217042a)) (q (w 0x163c22081e10406 0x1dc2058a6f156a 0xf5c3b1803d07e6 0x249438a89d1078e) (w 0x1dc43b3876f0d8a 0x15d425088450c4a 0x36c06985a30abe 0x34e64c8bfb1032)))) (q (q (q (w 0x36e5b4857d0c9d 0x2da41208b251a0d 0x12fa1f5c215042e 0x19c3334705824e) (w 0x34145d6c06f13a3 0x35bc4938a4697f7 0x23e648988f89a0f 0x45c3e483971069)) (q (w 0x113447c49138222 0x8409c445188a2 0x12da010c06b016a 0x206205ac4c308fe) (w 0x1c0400f44b785e6 0x34367438ca891f3 0x3536288836d0ca9 0x354e29885370dc9))) (q (q (w 0x2f9a6b9c11f0ec5 0x360614d81a7014a 0x26aa6c2c5110a99 0x3b026c9c5eb0a6a) (w 0x178c3294da18b46 0xffe1ff85548bc7 0x151a6d4c1a11d45 0x2c3a2a3c50d08ca)) (q (w 0xddc41a4b0f80f6 0x1c5475c8b669b83 0x1cc01e88390d32 0x16840aa88189bbb) (w 0x199c19f41559cd2 0xdc456c8d4a9bcf 0x21a43b38243124a 0x14441b68d5f0c4a))))) (q (q (q (q (w 0x176c49686029a97 0x249423186170caa 0x1fa2496c6250ece 0x32433780e50c2e) (w 0x104c09c81371b7a 0x1dc17788189c23 0x24b41bb88351c22 0x1a6c01e88451072)) (q (w 0x351a70dc6250ee2 0x1ea4425835b035a 0x386c27384e515b2 0x1f9c3128767124a) (w 0x352c41b82b10a22 0x55441c884508ca 0x30c43c68cfb0a96 0x212a0aacd850a22))) (q (q (w 0x351e3f384f504ea 0x2aea70dc50512c5 0x33c1e04abb81fa 0x2d605a8cc30376) (w 0xd9c711c5110d1d 0x39a606988489c7f 0x152a6b9c1251ae5 0x11fc4c84e6d8a22)) (q (w 0xfbc4db86e49cf3 0x354c09284bd193a 0x11fc55d81550f92 0x1dbc4a88e7912d2) (w 0x320c4248c990c4a 0xa460068290993b 0x1762744cad70e39 0x37464c8c9b020a)))) (q (q (q (w 0x17664b48c831092 0x1f24083806f1bcd 0x1042ec84ff1aa6 0x32743d48c9b0272) (w 0x1dc43b7869b12a2 0x326442288390c4a 0x25a406e8c831092 0x148c37245d99cf2)) (q (w 0x4145534c9d8a3a 0x212464c8c9b1d47 0x32744b48c8301ba 0x176673c85d91082) (w 0x2c4c6da8da7032d 0x25a60d081250142 0xcdc05283870339 0x1d9418e8cf1106e))) (q (q (w 0x212464c87e716aa 0x1c1441a85d90986 0x27ec55d81a108fe 0x1d9631287710d36) (w 0x176426188491932 0x1f244b4c7e712d2 0x2d9c3c689511b0a 0x101c1ed840f00c2)) (q (w 0x1dbc38a8a6f1032 0x326426088410c4a 0x27ee2ec84c31092 0x326c7148c171d11) (w 0x20d44fd87a90666 0x101c03783db0e0a 0x11fc4228839081e 0x25446c287c90e2a))))))) (q (q (q (q (q (q (w 0x212464c86250ede 0x176426088410986 0x16ac0fc822c93f7 0x1bc38083ce9627) (w 0x38a409c854d17a2 0x1a6c24688451072 0x18943b789510ee2 0x210426188491932)) (q (w 0x32764fd85d90982 0x65a4fdcb6b13f5 0x49405083ef1916 0x6844fd8abb12d2) (w 0x1f2403080730f1a 0x18943b789511b0a 0x210426188491932 0x32743d485d90982))) (q (q (w 0x25a467c813492d3 0x1c543b8869b08fe 0x212464c86250ede 0x4d24b4c5d90986) (w 0x206403b8b5717d6 0x1dc434d847f12d2 0x3264312876f0e2a 0x25a62ec84c31092)) (q (w 0x4d404280610179 0x4d60d081051ae6 0x30944fdcc0b18c9 0x51c1f78763010a) (w 0x4d40cb84bf028a 0x1a6c23f87e7014e 0x212464c86250ee2 0x2d5e0d085d90986)))) (q (q (q (w 0x4d60d08135032d 0x2aec11e808902ed 0x18d409a80a1014a 0x2d5c3728149136e) (w 0x1a6c23f87e70342 0x212464c86250ee2 0x11ac3c684630986 0x1764260884112d2)) (q (w 0xfe40188b12826b 0x30c05080a70ec6 0x37fa4dbc2af018a 0xfe40fc85ab03a2) (w 0x1f9c05080a70ec6 0x261469c86cc83a3 0x5840af85450656 0x20dc0e880bf0106))) (q (q (w 0x20d438289b7034e 0x199c56b80c7019a 0x104030806f055e 0x1c743698819020a) (w 0xccc5e18c9b0272 0x211441c81350f52 0x1a9c34d86ff08fe 0x25443b389250ee2)) (q (w 0x212464c86250ede 0x119423384630986 0x21044b4846b0f1a 0x30f209ac5d90982) (w 0x326c41b8819021e 0x4d43e48d4b1786 0x20e44b4846708ca 0x13044208c99108a))))) (q (q (q (q (w 0x4d62ec84c31092 0x20dc1778c971069 0x2c5c2328d4b1032 0x20e42888d8519f6) (w 0x1dc434d86ef108a 0x414312876f12a2 0x4dc4e8871c82c3 0x2c3c3d480df0666)) (q (w 0x20e4231846708ca 0x2f420e8c019108a 0x37c714854d17f6 0x1b922d5c76f12a2) (w 0x1ea404281770ac6 0xaac0d381d10b56 0x37423f88451072 0x1dbc4a887710d36))) (q (q (w 0x35cc03d81050c4a 0x326409a81610f92 0x130c42484c11082 0x90c1d641d18bb2) (w 0x18945dc87708557 0x1e340e882fe8ac7 0x20d42b1883719c2 0x12cc0b087c90e0a)) (q (w 0x1dc434d847f020a 0x326426088410c4a 0x7462ec84c31092 0x6740cc80a71915) (w 0x2246f988688b57 0x20d41c18da9106e 0x1f9c2d5835b15de 0x20e400187a90dde)))) (q (q (q (w 0x7409b8067091a 0x3740e88ce10f1a 0x326431287710d36 0x4d42ec84c31092) (w 0x118c04c88a68707 0x5546c281850ec6 0x1aac1c187c90a22 0x1ea4030876f12a2)) (q (w 0x20e400180cb018e 0x7409b8067091a 0x1dc434d8ce10f1a 0x326426088410c4a) (w 0x4d42ec84c31092 0x14441b68d088133 0x6840d687c9106e 0x20e43d480030132))) (q (q (w 0x19c00e86ab091a 0x1a6c670878d026e 0x210409a86250ee2 0x130c4248c990982) (w 0x2f4419f40998bb2 0x37c71486670707 0x7409b80670132 0x1dc434d88451072)) (q (w 0x4d4312876f12a2 0x212464c84c11082 0x2ba204cc5d90986 0xdcc205415182a2) (w 0x199c0238373881a 0x211441c8bd10e02 0x4b44cb80c9091a 0x1dbc38a89510132)))))) (q (q (q (q (q (w 0x130442081350c4a 0x176426188491932 0x11c59b8b548d9b 0x211441c833f0cce) (w 0x212426088411932 0x39436685d90986 0x26409680c901ba 0x18943b7871512a2)) (q (w 0x130c4248c99026a 0x11c75c46cd8bb2 0x1c062358b67081a 0x11941ad8ad90e39) (w 0x103434581a10b56 0x43402380f30f92 0x4b442288390002 0x2fa22d5c7a90192))) (q (q (w 0x1c043c685ab1d72 0x26409689970d9a 0x249438a895103a2 0x1dc43b3876f0d36) (w 0x123441c81350c4a 0x13044208c9908fe 0x2662ec84c31092 0x37409ac3d116a9)) (q (w 0x32645df41d18132 0x16ae2ec84c31092 0x211441c8bd1175a 0x109c2ec84c11082) (w 0x326461646cd8132 0x1c062ec84c31092 0x41c4a88bad0705 0x1f243128c9b0ede)))) (q (q (q (w 0x212464c88451072 0x16ac04c84270986 0x7442ec84c11082 0x2eb4380833e914f) (w 0x16ac42288390d9a 0x7442ec84c11082 0xfe41488b548d9b 0x130c42480d307a2)) (q (w 0x1c140ae85d9082a 0x1b3464d8109106a 0x212464c847f114e 0x74404c85d90986) (w 0x17642618e6881a7 0x1f2461681548d9b 0x212426088411932 0x15820aac5d90986))) (q (q (w 0x14c0aa81a108f2 0x22c20a86cd07f2 0x55604c80d30f52 0x51c23c89fb0181) (w 0x1f9c09280a1032e 0x32643b281a10116 0x7442ec84c31092 0x55404c80d30f52)) (q (w 0x1f240b084be8133 0x13044208c9908fe 0x5542ec84c31092 0x2dac5b340998132) (w 0x374312876f0e2a 0x2643c680730b56 0x212426088411932 0x1fa204cc5d90986))))) (q (q (q (q (w 0xe0456c86171a8e 0x34e422883906b6 0x7843d48a0f1989 0x32470883eb0666) (w 0x1dc5e18b17021a 0x1b1434d82ef1032 0x20dc06983710ee2 0x119441c88451a96)) (q (w 0x24946c28e6d19f6 0x1ca424686250ece 0x20dc158892d1b82 0x361467d84651a96) (w 0x30c43c688451072 0x26427f84b10e02 0x130442088491932 0xcda0aac5d90986))) (q (q (w 0x2aec04581911816 0x333a0b0c1a70fce 0x212c54482ff0456 0x69c15884f51a8e) (w 0x58405080c08323 0x69c0c887a90116 0x9ac74641618562 0x28741d68ad90caa)) (q (w 0x58441b836719e2 0x13fc4228839106a 0x1d9c49287710dfe 0x58621388490c4a) (w 0x21a43f486d31ca1 0x249456c8d5f0c2e 0x1fa20c8c6250ece 0x65e369832d130a)))) (q (q (q (w 0x35f42b98e6b0ad5 0x185c42585cd0b62 0x65c1d78b871032 0x1dc437f86d3173a) (w 0x118c0b085370a62 0x24945a58c310f1a 0xdac1ad86250ece 0x354c21384650322)) (q (w 0x12c438081550f92 0x210464c809909fe 0x176426188490982 0x20dc41c8845091a) (w 0x302c731843c8323 0x212c0d0808b0b9a 0x1f9c19984e50f52 0x190413e8a0e832f))) (q (q (w 0x1ca42e682750c06 0x65c0c882b101a6 0x1e3424687e702c2 0x18943b389251862) (w 0x326427f84b10e02 0x354c21384c31092 0x118c04c81550f92 0x1764260884108ca)) (q (w 0x176426088410a96 0x34e04c870109fe 0xa6c56a83371409 0x1c04069854c82ab) (w 0x1304420809909fe 0x14bc63f40998bb2 0xd241bf896d1c2a 0x212c31589330c82)))))))) (q (q (q (q (q (q (w 0x26442687e709ea 0x1cc50f40d38f52 0x6cc3c6846307b6 0x393c2ab81050aaa) (w 0x11fc2608abf0a4a 0x108464c8099109a 0x6461eb8b5482c3 0x21040698c510e51)) (q (w 0x264426842102c2 0x3264635862481a7 0x3a1c261899082c3 0x65e04c884d08fe) (w 0xeb41d783691aa9 0x172421e41d196ca 0x1e34115c08b1afa 0x25442a68c3108c6))) (q (q (w 0x212464c86250ede 0x13fc27a87a9032e 0x1494420852f0a6a 0x65e04c884d1d0e) (w 0x3a1c0cb8c071095 0x26aa0cbc099109a 0x18ac32d8bdb04fe 0x264603884c84d7)) (q (w 0x2d4527429b9096 0x2d623f84c318ee 0xe060cb84c107fd 0x11e40458057017d) (w 0x1843c682af097e 0x2efc72e8819020a 0x37455d8bc31936 0x1dc434d84f50f52)))) (q (q (q (w 0x10641c088410c4a 0x212464c829b08fe 0xa6e3f38197016a 0x20d40b0c36502c1) (w 0x41409281290f92 0x4dc5f5840a87d7 0xa6c09a43ff975a 0xa6e2328c28826b)) (q (w 0x31c60b83ff0e39 0x6445aa8763078e 0x11fc42288391576 0x254438a87710d36) (w 0x212464c86250ede 0xffe3f38197016a 0x2d442483eb106d 0xfae06987e7032e))) (q (q (w 0x118c0b48b6b080d 0x34a22b0c0bf0176 0xaa42b045ab92ca 0x43c0b045618112) (w 0x53c2b085ab106a 0x284431884e10f92 0xfbc02980570dca 0x1e341f584bf07b6)) (q (w 0x13c427283ff1bba 0x2104312876f0e2a 0x326441b847f091a 0x21240ae813501a6) (w 0x65c135884b016a 0x34e3f38099109a 0x32443188d0d0fc1 0x11fc06984c10702))))) (q (q (q (q (w 0x65c09a8099109a 0x4d6135884a81a7 0x264426884109ea 0x34c3d487e7032e) (w 0x53c0698c46829f 0x5865d6871c81a7 0x34e0a780d30701 0x37420a7c3670759)) (q (w 0xf620cbc55f0b4e 0x1992019c0330872 0x92c6fe438181d6 0x39c3da424b8616) (w 0xf4c043843c87d7 0x41c086828e810f 0xebc09b828d051f 0x21a43b886ff0d36))) (q (q (w 0x199a1e9c5a11b72 0x237a1ffc107021a 0x12244cd44398c32 0x158617286708913) (w 0x16ae2af81db1bd1 0x7fc54e827f05cd 0x157c57b859284ff 0x37a22ecc487001a)) (q (w 0x1c2af82bb0596 0xaee24384830c16 0xaec17085d90b21 0x48452342bb8abe) (w 0x1644173845705c3 0x185418a800d0b26 0x121e2af82b50576 0x3e42ecc2cd006d)))) (q (q (q (w 0xaec53e84870ac2 0xcbc3d942bb8abe 0x3e42d5448790d6 0x76c2b6825705a2) (w 0xad42af81ff047a 0x1e15d8013000e 0x9fc11e82cd1b21 0xaec00982b5019e)) (q (w 0x95c16845618abe 0x22a212bc1db0ada 0x199630b85ab8c3a 0x9fa338caa911bd) (w 0x158412b823d05c2 0x1c2c9859108ae 0x157c00680130576 0x122c5604007856a))) (q (q (w 0x172c20f82d1047a 0x7742b68a47006e 0x390c32242bb800a 0x164c02d827f1362) (w 0x157c5ee82b50406 0x1c6c04b873885c3 0x3a2a170c00705c2 0x18644704561837e)) (q (w 0x142458146cd915a 0x1c0630b88a91186 0x1b343808617116d 0x1c062b088128d9b) (w 0x26c40ff89791539 0x140ee803705a2 0xb8615a855f05c2 0x19c636687010ce2)))))) (q (q (q (q (q (w 0x70410182bb0781 0x157c2c8858f153a 0x17940e0c007056a 0x76c01b82568577) (w 0x155212bc2b50abe 0x10641ec856b0bf6 0xc5430a848b09ae 0xbb417384cb0ce2)) (q (w 0x157c101859300b6 0x7042ed8007056a 0x8f417080071d52 0x1552170c2570576) (w 0x17ec30a800b09ae 0x19c4265830f0bce 0xdc17683d505a2 0xb840ee856f0ada))) (q (q (w 0xad42af823d0576 0xde12b81c10bb6 0x9fc2c9805b148d 0x157c01b81ff0bea) (w 0x203a01bc1c1056a 0xdc38082ed0c2e 0x35f41278010806f 0xb9c18a86150902)) (q (w 0xad42c68a4700b6 0x157c5c58c3f047a 0x7062f380371666 0x93e10181dd1d5d) (w 0x9fe2b78a4d077d 0x9fc2e382ed049d 0x1c0e085930406 0x15ac01b8b330abe)))) (q (q (q (w 0x164c101827f16c2 0x2ccc003855f0382 0x77413f41c1806e 0x16442c782030782) (w 0xdc59980070abe 0x200c2a840378382 0x1dc17688950b42 0x1c641e08ab503c2)) (q (w 0x9fc0e381d703ba 0x36e20e0c55f000e 0x93e03b85a11946 0x203c12782eb0e31) (w 0x15bc1ed83c705da 0x70400481bf1d0a 0x359a0e0c55f000e 0x179c005427f87e6))) (q (q (w 0x3ac215dc3bf07aa 0x15ac0ee871b0b8e 0x8f44fc82bb0ade 0x163c74281ff04ae) (w 0x70400382b50b26 0xaee2af803704fe 0xf5400589f91c81 0x95c1e081dd0ade)) (q (w 0x9fc0e08007056a 0xdc15d83ed0abe 0x6fc0e28cde800f 0x9fc0e080070012) (w 0x22aa003c55f006e 0x185c41840378c2e 0x76c1a782d08383 0x9fe0ed85d684af))))) (q (q (q (q (w 0x1a15dc6191045 0x35f42b540078b46 0x122e30f88b885c3 0x132e4548ebd116d) (w 0x135e4548097116d 0x22a22a8cebb1151 0xad4181458d8c42 0xa4c52e430385ce)) (q (w 0x175e07381388b27 0x17d64d080650ccd 0x3a3a1fbc5a507ed 0x4c73a87391c62) (w 0x33fa2fdc00f0012 0x33ec2a5854d09ca 0xb6413382da8ce3 0x194c137864e84cf))) (q (q (w 0x66e0a3819a84df 0x1c9a329c6191d79 0x6a46fd46cd8a4e 0x1ca62d1876a8e4f) (w 0x3aaa3b1c4851d6d 0x14d4228476588fe 0x117e29d845e88a3 0x28223b5c0fd1521)) (q (w 0x92c25d478d8b3e 0x12ee2dc87e48497 0x1fda3d4c1a113cd 0x167c5d747e187ba) (w 0x5560d681548fcb 0x1922038c29300e1 0x10ac3f447f7959e 0x1fa61ba8c1c8857)))) (q (q (q (w 0x7aa229c4531775 0x1dc1e941eb8226 0x200e1dd899e87a7 0x216a453c59b119d) (w 0x3bc425492d8b36 0x25a63188dde92cb 0x309a4bcc38f1591 0x9cc2c84991865a)) (q (w 0x1ee229fc6090a7e 0x1684418499b8b36 0x104c28985e2933f 0x8cc1ca47618ec2) (w 0x4dc0898dbc872b 0x104c5d689b78272 0x2f624e8c50d17a2 0x2d1c09949e788ce))) (q (q (w 0x36f446a49fb95ae 0x26dc03780670cde 0x2442e8843c91ab 0x26de30f88ce8ba3) (w 0x94400883f10e51 0x2240bd47298abe 0x5ee1c3837d066e 0x27ba502c5251921)) (w 0x155a504c3671a16 0x3544514a1d8a4e 0x35743d14a91812e 0xa9d86da))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,207993875794555023565875363844),(3,15503646901),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1950091625946628101),(14,18790662149),(15,99143871166979902219583558),(16,10331401704357599756293),(21,515044718053547161499015979150),(22,139649050722388),(25,14228693133),(26,986407080079646870),(27,138552693170260),(29,59243416400319521383055493),(31,2535541387120652006366866890285084),(33,2535563673064448460008581669249041),(34,18790801415),(36,1540278905007824903),(37,129659876868988179732037639),(49,3568500365629886830938179358595844207177515012),(50,153937466695687),(52,10920940892388331929607),(56,292768063391186961),(63,11275468937),(64,139104932495528),(67,8707822583874506072197),(75,16979255381),(76,968391029953650740),(88,138555109081141),(90,1121518367436087458),(104,1491011),(105,968391029953372212),(106,139102516093015),(107,16980287657),(108,1017931177758515355),(109,63476640706440619675851502282241908741),(116,1139537711398051893),(122,63475284052849770200481939),(140,3210012722242485739549),(141,212945636025492529259076435972),(142,9150409306713055330424),(154,9408839375676066725940),(167,1441221704109449264),(168,8080642276071874658451),(170,58337201673478512206553228),(171,292768064666525718),(173,1585320401323089951),(176,32039854985043497655091209),(186,16980025501),(187,8080394567646874599564),(189,477902587349509127898139934865),(198,4611978786491718869014),(200,118211795386501),(203,139103724478633),(205,67102393593621030745907342),(220,2576128490155799620174094440783916),(221,1121518367436087446),(222,138003005079700),(224,138549740380200),(226,15570935971),(228,11363487112520941248532),(231,1315079681447600132),(232,53171655395067583412431608611286155295),(234,69521425955105635693084806),(239,810742502202318980),(245,6912663559),(246,10847144907794660253702),(247,10847144912193109417990),(253,999919528296767638),(258,819750800968704134),(259,1035923583082487942),(260,1035927981128999046),(261,1035927981531652230),(263,9187496469987362930820),(264,8194826372417464354146006098804744),(265,193520556802065),(269,136901278269492),(271,1148557006153949346),(272,9187550532977523703905),(275,4605569436299570413555795699227390606405976070),(276,126457663250599),(277,65894316418834676239802513),(280,307041168527758110209454997532),(283,1072087508490764745174706987016),(285,391848905870377015),(286,102266259734690),(292,3579082717203525869585),(293,1044949475578585250),(294,76470978287233507569860753),(295,66525151658025),(296,136904365940932),(299,1139510223473844372),(307,93702598165046503502168070),(308,170427993677839),(309,140204712902818),(311,210015244501039),(312,128452426897000134244352014),(314,139101174349986),(315,4685936917165254303791),(319,1017926228882399405),(320,8818507533770757832839),(324,14610298719827592028177),(327,262463238002884740210099412996),(328,98966516703367),(333,193520556695583),(341,1441187619047710765),(345,4685936918815998222391),(349,116559507824680),(350,968374535534575763),(351,3468379737512246435871),(353,154488296628246),(367,9187523500932721074310),(368,8707908162163903733966),(385,74960485221615859089588374),(390,9298023808193461977243),(392,18791718920),(395,51682885156884),(396,972895731106570390),(409,1585336894333083677),(410,869298644079460514),(411,869298643609600157),(412,76473265890690621108625570),(415,980554901272097694702830632989),(419,9408839382822892593309),(428,1135011022027219100),(440,1720444882952609823),(441,99143871166979901547937796),(445,869299743725289634),(446,869299742987010207),(447,1148524020670759074),(448,1769950940997263366),(449,980554901272097694701622673437),(450,9408884439711967797410),(452,1148541613930717359),(455,1148522920622260386),(458,1135012671898640540),(460,1148555357825917087),(461,8781695141208057626801),(462,9372022455321329352886),(463,1144019871287656606),(464,9335052420825128099997),(468,1387247786604797972),(473,139103321989303),(476,80273342496835),(478,188022797295683),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(487,1459212463857246212),(489,299613528476544798892258222084),(492,116561924366468),(497,9261089779952412516502),(499,262474421489161483201370275844),(501,963856087936049173),(506,126458200178887),(507,136905171460222),(508,126457663250566),(509,589328980125787105439928926342),(510,1148539962314211487),(511,1787965338030366724),(513,4685909891719199383574),(521,15053020595190753755202),(523,923326993851793540),(525,1148555359033942175),(526,932334193106534532),(528,106114952658996),(529,986377388634980484),(530,119860593524899),(533,2515281262251981731508037960089628),(538,7181353014),(539,1139535514053419196),(540,138555109113941),(541,1067447680156934276),(546,2251609936497483573855380341899308),(548,32038674262801896899411984),(552,1148536666665394383),(553,34730280319139297086324912641604313245),(557,70126220951332925597876375),(559,77076954032733892203765910),(564,9187550532427365138592),(566,262472305868950137102397882384),(568,1013431975841890449),(574,1121513418962534548),(579,7822284264151601283133),(580,1017933924859789459),(581,138552827101237),(584,9408956494009484279928),(595,4685909891718528180244),(597,12618144956902162350135),(599,1121514519011033236),(602,1396185707164516383),(603,1121496924609216552),(605,4095636594410358423596),(613,136353804877944),(617,1463717712080592900),(619,1139547059529613432),(620,15503827140),(622,108313439338637),(623,8301904127413720400020),(625,123314344747336099095494722),(637,468418346409426952),(650,188022595969055),(653,2555846082063747991168796903096350),(671,631425288912419899384035377314),(675,1585336894333091919),(680,138555109834872),(685,1013428677844263072),(688,16980435107),(689,4686017987456105111574),(692,113949449821436902342524969),(704,13208337187765825708079),(707,131407277514886),(708,139654889193525),(709,2576128492272046993798201755557932),(710,136353669906485),(713,11806479192864413949969),(715,468418346275225608),(725,136353669947512),(729,9371914350785645805694),(733,572017632728588375),(734,3579091739246523285552),(735,3837215535395447840806),(736,163422896224259110650398244873),(738,200118431744044),(743,16980123821),(744,936861435589664925),(747,153935184896008),(748,1044959372592455829),(753,14094960859603549274190),(761,8302016736649616597152),(762,119996218165282677155143698),(763,1139514613868953628),(764,1144045712428351662),(765,140204712419449),(795,3514711),(799,1116972980930379861),(801,467994533489602041545992814728),(809,16643711061),(816,1751936540138848260),(817,9224371956382669693087),(818,16644735101),(819,1787965337157812228),(820,129757942939685),(821,1751958533056086060),(822,1823994134176776196),(823,1842008532686258180),(824,7139717697535322645810782765695020),(825,188574767759422),(826,3837386685926659776550),(827,572010484829003831),(828,3547445),(829,16980123829),(830,1769972931565568044),(832,3318031),(833,3350799),(835,3481873),(836,3547409),(837,3252501),(838,1148538315932352583),(839,572010485298987070),(842,3449113),(844,3514649),(845,3547417),(846,3318043),(847,3350811),(849,3416349),(851,3547421),(852,67705675501939923347800119),(853,3547423),(856,3350821),(858,136904701649109),(860,3350823),(861,130306356584580),(863,3449129),(864,3481897),(866,3547433),(867,14352044320389790793794),(868,14499618272979467206722),(869,1783483730447679532),(870,1013428127954034847),(871,1819512527466643500),(872,1842030525603495980),(873,14942340130748496445506),(875,1333132013376708644),(876,1176501089039917271056484411686916),(878,1855552871975321687),(879,270245117116448776),(880,3449141),(882,981897982156111924),(883,1337638912679927846),(884,1400689310483095607),(887,3547447),(888,13208337187766832390185),(889,80273342496875),(895,3547457),(896,15503483004),(898,8191322758108935544991),(899,3285317),(900,3318085),(902,3318109),(904,3449161),(905,3481929),(906,3514697),(908,756685010740740136),(909,954843394345042004),(910,14610298737421724516418),(911,864771401797632064),(912,1134987379439861884),(913,1143994578694602878),(914,959367336615452819),(915,8301967182756440096913),(916,1121523315439599751),(917,76775497453693314849685697),(918,227055460081734),(919,3449175),(920,9408663734191356371094),(921,423386198426705958),(924,963850593599782998),(926,1148548761762881695),(927,819735405523927094),(931,3579082725450198777904),(932,1035908187637710950),(934,1724939137402593367),(935,139101174374562),(936,123709555335328),(937,140201759989950),(939,4021867631414518071340),(942,1008886589873487968),(944,8276168942867201505423600160178242),(945,1013430327178879111),(946,1013428127954141332),(948,77075699505508196780597405),(949,7859051652060552429701),(950,19932323944),(953,1117012568181407864),(954,1860034479222349855),(955,3416445),(956,3837138962656104988680),(958,3137857),(959,13245230641827243393032),(963,869283249304879120),(964,1585335794821365789),(966,1477237308465381417),(969,77078208550965587410927713),(975,8523409190731657134287),(977,1441221704109490207),(978,144295842370688728500380171103282193948693),(980,549700692145365843257385468049),(983,77075699519013497903227025),(984,9408956492908697215096),(993,136904701649111),(1008,53332153065494),(1010,1333122118241820708),(1012,1396185707164606511),(1013,21103644591356310488466182758950354988),(1014,75564874335441879613825181),(1016,117659824758836),(1017,9371765736939972976680),(1018,572008833883758614),(1019,9335115467921175380149),(1021,116561924366501),(1023,837766849014022289),(1024,2515281262251981731506388558430236),(1025,693272719235784888018847113224),(1026,140204443983974),(1027,7564052382712339865754),(1028,9408807857625500999837),(1029,130857454805197),(1030,136905037242437),(1032,140204444541154),(1034,16711868629),(1040,1148541615004549255),(1046,47833453608968),(1053,1139516819469754525),(1059,292766964349476884),(1064,1823994134915096582),(1065,572004986129932319),(1071,572008835561562167),(1076,544992733879058492),(1082,2150098845719447346883893393530886),(1087,1035926876180766772),(1089,99139776467212285183049736),(1091,810733703222796349),(1093,123709958062287),(1094,1148545463832068262),(1095,572004986129735688),(1096,6308945927),(1098,1116972980930379896),(1100,1860043274644168726),(1102,71939646596699983966560264),(1107,1135033558257049705),(1114,37782769078483210838769672),(1120,126457663250575),(1125,1062963875161890992),(1130,1842126184927215671),(1132,1720444884026400827),(1134,1720480069539602523),(1138,1441187618913443871),(1139,188023401332823),(1140,139105000063037),(1141,2892057),(1142,436900847075622920),(1143,1720444882952577055),(1144,423386198426435592),(1145,436896997308620808),(1146,1540300898059345975),(1147,1540284404713701407),(1148,119997989129284845159678022),(1149,3383639),(1150,2810185),(1151,1013430327178879126),(1152,3383607),(1153,2547993),(1154,154485544902678),(1155,34088551628820),(1156,572003885611655199),(1157,1400689309610598431),(1158,7564052382712138514580),(1159,153937466810388),(1160,129757942775889),(1161,9408699764082584485911),(1162,2072826),(1163,2072795),(1164,3800421130839018364975),(1165,51682885312534),(1166,17114800359),(1167,138003206545556),(1168,423386197285658653),(1169,17114833132),(1170,3383679),(1171,17114652807),(1172,572010484828979255),(1173,9335183031808640229538),(1174,1035927977974374454),(1175,130306355986516),(1176,9297884160865784561694),(1177,17114833084),(1178,9150310206077084893214),(1179,2089213),(1180,105561572999232),(1181,15089828501748629823497),(1182,1441187618913329169),(1183,140204712665269),(1184,1589822351347335190),(1185,572017632325910620),(1186,4685968444013859700798),(1187,76171550976138523995766814),(1188,1148555358362935455),(1189,139103792021700),(1190,436900847076171846),(1191,423386197285642262),(1192,3514721),(1193,2892097),(1194,176478126587984),(1195,4685896367174139985942),(1196,56628540153887),(1197,1720444883556900943),(1198,21542936680),(1199,1400655222267109407),(1200,2072764),(1201,262470492037476332793191841836),(1202,1135006070466060309),(1203,138552693194805),(1204,140203236532443),(1205,74961702787801061480702072),(1206,140204712902846),(1207,1333122667527872548),(1208,207994783005536658841307095046),(1209,3416373),(1210,16980222140),(1211,414377899525832712),(1212,1148539963052490914),(1213,3383655),(1214,139104194724048),(1215,154487222747158),(1216,136904768757973),(1217,1139547607808778304),(1218,14905446628856040898589),(1219,227055460081686),(1220,436900847076171798),(1221,138550545711189),(1222,2150098845719447346883892655210500),(1223,127558517137613),(1224,1441220604597739537),(1225,1396185707835744294),(1226,571992890830938150),(1227,12987985065750416695304),(1228,1035947775090065607),(1229,1035913684323213340),(1230,274854729019115366590001463342),(1231,1134999473396588649),(1232,153934379589637),(1233,1441221704109391903),(1234,3837359668177857445896),(1235,3837359667078345834504),(1236,3837359668177857462280),(1237,140204713033950),(1238,572008833883758630),(1239,292764214899236872),(1240,1139514621721690274),(1241,136904701411492),(1242,1540300898059345987),(1243,138553900974133),(1244,279253416017051656),(1245,1139514621251829917),(1246,123709488275652),(1247,194072325898302),(1248,572010484359217183),(1249,572010484359241759),(1250,1004420928699408543),(1251,123709488275589),(1252,62871780364728738858016904),(1253,436900846270488598),(1254,8781695130759341244500),(1255,6936691930377139396748),(1256,381137354596059771688469349600866230263826),(1257,572010482681298975),(1258,194068164886588),(1259,3579091739246523301948),(1260,138549739823144),(1261,130857454665901),(1262,6936754981872038215825),(1263,139654889193557),(1264,136904768676053),(1265,139654889898110),(1266,116561117970485),(1267,193520556744781),(1268,1071984268556165296),(1269,3837359668177857462313),(1270,153934379532305),(1271,1720444884026400823),(1272,62870636590033324993511560),(1273,14943123743886230568966),(1274,4685936901222000156713),(1275,127558852305022),(1276,1017933926738911410),(1277,4427079058764464245042153179811416827928559620),(1278,32947139699609123953328172),(1279,1071986469256175665),(1280,238048428613670),(1281,136349106503689),(1282,9408852906269715611783),(1283,3837359667078345818120),(1284,572017630178148407),(1285,851279847053607069),(1286,436895897662758920),(1287,1130507972356915350),(1288,1148538315798208669),(1289,972895731307806868),(1290,391848905870336048),(1291,5152323844186031364923433679986828),(1292,139103792021668),(1293,1585320401457291293),(1294,1013428677843878047),(1295,468418346409443336),(1296,71333560125763489279221905),(1297,153935319212039),(1298,9150598493085333971064),(1299,136351656353846),(1300,11275468809),(1301,53332488126481),(1302,436899746758688776),(1303,139103792021677),(1304,19931496456),(1305,7563957791726800871560),(1306,16980582583),(1307,2629913),(1308,1396151622304055327),(1309,391848905736118303),(1310,1121523865598214356),(1311,139103388999849),(1312,6715317457704702353462),(1313,851279296895164548),(1314,100066162040855),(1315,117661570228358),(1316,153935184994309),(1317,27649032200),(1318,1044959372659425413),(1319,136903627808916),(1320,292766964349321224),(1321,154485075001375),(1322,138550679355445),(1323,7859159740101816459411),(1324,8781695141208057888974),(1325,62870636653085369849487502),(1326,1441220604597764125),(1327,138551350526005),(1328,3579091736498750930966),(1329,7674624745369370738828),(1330,67102504256071074493677710),(1331,117112082432133),(1332,118761551274117),(1333,9371909852130196578344),(1334,64381867651527906635710611),(1335,1477237857751433257),(1336,1040451374985887949),(1337,118761551274131),(1338,69824827285535),(1339,139652204838965),(1340,116560446799925),(1341,8080520668986331078804),(1342,124258908332187),(1343,262463238002875734110222065670),(1344,130857454641328),(1345,1333122667527872550),(1346,1540300898461999135),(1347,55314924062969931588952214),(1348,7674633752569565028488),(1349,4685968447862754230310),(1350,136904701427878),(1351,123709957972128),(1352,1139537157682937943),(1353,1013430327178879174),(1354,9150553435095270719608),(1355,140204444541135),(1356,8338811121962176454804),(1357,314470321470415540720478142508),(1358,572008834085126175),(1359,1013431976446255264),(1360,124830151204916428565831735),(1361,544992735355519031),(1362,75564874335441879278280861),(1363,1013431976379195542),(1365,16913170553),(1366,16980590780),(1367,1842020080779714564),(1368,140203706310846),(1369,999917328870719511),(1370,15503769766),(1371,12101532540045590077457),(1372,51682885140499),(1374,4685968442362645954608),(1377,6936718953624775065733),(1378,1148544911525945506),(1379,6862963503626974257287),(1380,1148539963522252962),(1381,9298194926832661831741),(1382,138004548583588),(1384,9408839372378203242655),(1385,1010196854899879905402200621122),(1386,869296994543485073),(1387,1787965339640979460),(1388,1720444883154198590),(1389,9335115469570778382486),(1390,1860180168674123855),(1391,1585320401323122719),(1392,139102516584605),(1393,130870057179807956064346120),(1394,1139531116677685405),(1395,1139510219648098409),(1397,968373436358566035),(1398,572010485097603134),(1399,170428463505427),(1400,16980082861),(1401,14093884489946423025695),(1402,1585336894333083733),(1404,869299739899117598),(1405,1585320401255964703),(1406,153937332396051),(1407,77078171589914098054824056),(1408,16980082875),(1409,4686036005155297280085),(1410,972894631594729629),(1411,9335115446478148223133),(1412,9150589481488032718968),(1413,1860056471602651191),(1414,981897982156210240),(1416,1076487319165960318),(1418,14647975849154721423391),(1419,18790817814),(1420,170432825581599),(1421,3137817),(1422,16711999704),(1423,572023680109625406),(1424,9150553421901131186296),(1425,210015244132399),(1426,1720444882952527919),(1427,64987621585689412278812680),(1428,74960485212607560323203220),(1429,207263780814903),(1430,32038895664264827462058000),(1431,1396185707433091110),(1432,9408979000460064317536),(1433,127558852722851),(1434,1612345848115683335),(1435,1477288986652753928),(1436,13209454081026391023695),(1437,869298644079050780),(1438,18858582120),(1439,9298163434072474353694),(1440,1148545463832150192),(1441,1333122667058085924),(1442,3468280650071825096723),(1443,20605184100368234123130393486312914948),(1444,210015244607582),(1446,10551960975468025602070),(1447,66527433138198),(1448,140203236507838),(1449,9408974489713611079710),(1450,118211795779732),(1452,14094897809208430542927),(1453,1720568580225638479),(1454,1441221708136063035),(1455,207993875794555024665588318212),(1456,108312969494662),(1457,18790817812),(1458,1441220604597854239),(1459,1477237858892283921),(1460,10920940888539839766533),(1461,118211795386437),(1462,76170185763930494244798588),(1463,8120721449),(1464,968391031027835037),(1465,544992733879042096),(1466,7932955736241568268447),(1467,170427993604127),(1468,1121512867729408064),(1469,7637744768021773295756),(1470,1040449725315408017),(1471,139104932757692),(1472,140204712665250),(1473,76471568700152851159310493),(1474,23689609224),(1475,14905446628855839596585),(1476,1013429777355940046),(1478,981902380337037398),(1479,31434469665959508711882760),(1480,1148548762098712766),(1481,9150287690829337731133),(1482,136351522136116),(1483,238048629997628),(1484,999917329072046230),(1485,10921224649951181709317),(1486,519972560299795235629690440237428496515116),(1487,292768064666255380),(1488,292768064666238984),(1489,1589840494832894014),(1490,170430141284407),(1491,227053312335894),(1492,1148539963723579554),(1493,170435509936150),(1494,218257487446025),(1496,507587455961990950708201242668),(1497,1139538264174731440),(1498,869299194304913553),(1499,210022760964190),(1502,8301899612812734611484),(1503,66527432966152),(1504,9372080983420290474079),(1505,8120508436),(1506,9335178503470605254818),(1507,126455112474729),(1508,1148554809681100897),(1509,194070715285591),(1510,77077212206081183176712349),(1511,122408425186410819356295234),(1512,119688342092277903713206338),(1513,9408979010354259681437),(1514,8228216247351033626654),(1515,227054990114871),(1519,8228216242957416915008),(1520,170975534678024),(1521,1013428127954018461),(1522,1585335794821480477),(1523,515044718533180521813973803150),(1526,140204712779935),(1527,436900846270316552),(1528,9297978721614351212598),(1529,527425932573040667241065750621),(1530,74961702832837057754407032),(1531,7859209291242790887558),(1532,130855843791021),(1534,70126220951332925597876358),(1535,122113314269300151913250857),(1536,2941209),(1537,77077802695561169266270353),(1538,7564011834922329342097),(1539,17114833101),(1540,218262923657225),(1541,7674633752569565028492),(1542,140204511191199),(1543,140201625657503),(1544,53198639737299335484866695),(1545,4685968444011913281567),(1546,963857187447693335),(1547,12987985065750416711748),(1548,170428664832031),(1549,9187455948036076707892),(1551,1396172513696210991),(1552,51509735027119074660969475826635653124),(1553,1612345848116158543),(1554,7674638256168252850309),(1557,7010587004609718640775),(1559,213312571277356),(1560,193520556818449),(1561,463924094242095191),(1562,57430433512784046031290513),(1563,227056064118871),(1564,69521204589670402033369222),(1565,10920940922624901677063),(1567,127558516908205),(1568,1139538263033618577),(1569,1585320400987488287),(1570,15839584420),(1572,6752265023136403062824),(1573,972895731307823254),(1574,7859128219301800099880),(1575,435582533303409925842092692381444505698345),(1576,140204712665245),(1577,136905171460193),(1578,6936846556150277352341345514569732),(1579,58337718276893112024162344),(1580,123709488275604),(1581,572017632325894231),(1582,11807303351597028188180),(1583,563003285842878486),(1584,188022327394323),(1585,188022327394359),(1587,10000212009),(1588,136353670398004),(1590,137454457340082),(1591,5131999333438738360508656397762705),(1592,8523395679382683246727),(1593,14227628085),(1594,436895897662857245),(1595,118761551708293),(1596,8191322758109539254407),(1597,436896997912526856),(1598,463924093771915295),(1600,572010483352567839),(1601,2040024),(1602,16711950551),(1603,1139529467276435661),(1604,423386198426435604),(1606,38386973832966430800666646),(1607,1477295583722520584),(1608,999917878962176135),(1609,6752310067929776644246),(1610,140202632143007),(1613,66527432982548),(1615,188023401275411),(1616,123709957578897),(1618,9408979001009820156061),(1619,68009715161149554038136982),(1620,140204511650014),(1621,123708950970527),(1622,1720444884026662999),(1623,16980582568),(1624,1396185707835744278),(1625,1148548761964372158),(1626,140202833731774),(1627,1396185709312221239),(1628,1612349146718330967),(1629,153934379515921),(1630,9335016377178527531072),(1631,4685864838129934131229),(1632,16980123805),(1633,1121518367436087431),(1635,10884840047670129213446),(1636,188022797295635),(1637,140201625632927),(1638,207263780880439),(1639,1139538262832316561),(1640,188023401275414),(1641,67103352950414751847989380),(1642,118761685950597),(1643,423374102791970842),(1644,136904768757975),(1645,140204712517791),(1646,123709555318944),(1648,18790662161),(1649,810733704968315012),(1650,1315079681783144452),(1651,1071984268623028369),(1652,1144031963700273247),(1653,262474118076930293647676858374),(1654,96723437632118461076832287),(1655,136352327442496),(1656,4686017987456105152567),(1657,138552827387990),(1658,17614096554156082120668585983862038572),(1659,124808865546388),(1661,193520556818509),(1662,118761551667348),(1664,1010265461440143036158426333250),(1665,136903426211892),(1666,113949449821436902342524936),(1667,140203236442318),(1671,136904231796948),(1672,1148557006153826466),(1673,436900846270488596),(1674,262470492037476332790507159556),(1675,193522435891277),(1676,7563953288127307718796),(1677,9408884439714182652111),(1678,116558701961237),(1679,1134987379439861813),(1680,136904701239393),(1681,864795044384989340),(1682,119687567288493311217205314),(1683,1648378493358686257),(1685,292766964819157014),(1686,32039855016569794759639046),(1687,959382182505652357),(1688,1022421581635739802),(1689,7932987261437885997188),(1690,17114652838),(1691,1071984270166999175),(1692,14905541226988472623148),(1693,1396220894757969961),(1694,8707908154466382413956),(1695,1148557008301383839),(1696,123709957595281),(1697,89464975227449398050234376),(1698,123625283092460845251313668),(1700,869283249305419806),(1702,14093884489946423107615),(1703,116561924366485),(1704,1071984270166999111),(1706,20771337592410081520240230993746149422),(1707,732948758678933967724783665156),(1708,1022421581300023446),(1709,423386199433322527),(1711,572008834085142576),(1712,15089914069593136472110),(1713,2535563670948496279326200072478766),(1714,1135013221117165622),(1716,139104194527408),(1717,59847953106111429574983815),(1718,9371765713852779126825),(1719,17114652870),(1720,1441221704109482013),(1722,571992890830938134),(1723,153941627822135),(1724,1008906928287907892),(1725,139105067139268),(1726,119861063303365),(1727,15839584452),(1728,515044718680813029445344657553),(1729,76473118397796776538341508),(1730,1585336894332993567),(1731,14905446628856175190060),(1732,9408843892471176093750),(1733,1135026966690889852),(1734,9408875428115404546150),(1735,139102516789417),(1737,140204712845519),(1738,13154754729),(1739,981897982156013608),(1740,1134987379439861881),(1741,1148522919883980959),(1742,14905446628856040955950),(1743,6198808639032118452264),(1744,15503909071),(1745,53199193144132843315757192),(1746,102266461036706),(1748,549710363957796167558068674705),(1749,1139547610426286177),(1750,860288145685758111),(1751,1135013217291386932),(1752,9408843892471847182400),(1753,391848905400377364),(1755,584376010710766555387598897320),(1756,25233924137),(1757,954843394345042041),(1758,1842018981268070406),(1759,123709957988512),(1761,1477237858623922246),(1762,7121298999747663904928),(1763,1062972121566273712),(1764,1116978477548609557),(1765,1139528367697477686),(1766,7859159740101682143365),(1767,67103020796430335752716433),(1769,544992735355396137),(1770,1044962122311000230),(1771,9150598490336890331256),(1772,53332488675359),(1773,436899747228737567),(1776,153937466695711),(1777,139103388901540),(1778,4685864843627626487816),(1779,58488607943028570417822764366278213636),(1781,138550679609398),(1782,66526292402217),(1783,1148531715977003167),(1784,138553498271829),(1786,62871669679760696973426833),(1787,47832917008404),(1788,1441187617906696221),(1791,574474000446782233771974582422),(1792,16711950549),(1793,12101532540045724098568),(1794,139100369043618),(1795,65894242622850078675615876),(1796,1139548156356477085),(1797,9408979006507244077215),(1798,56630687752233),(1799,1139547607807819828),(1801,1148557006153965730),(1803,591805464999363113123472277638),(1804,2150158270771006118245676664365097),(1805,17614238573113873849913672600012554271),(1806,136904700387367),(1807,1148545462288375953),(1808,1139528366354800704),(1809,572010485164523551),(1810,981903480318476494),(1811,122113314174702019078856733),(1812,193520556679197),(1813,1116979577060253719),(1814,1441221704109383721),(1815,1860056472005386327),(1816,1148557007630540963),(1817,129757942767783),(1818,1463706163987136516),(1819,9408978992213727133853),(1820,77078356169938776976777336),(1821,7342659925882862485639),(1822,139104060399804),(1823,4685909894467978453023),(1826,549700692145365843807275499662),(1827,20605184110272661131733090320148119556),(1828,14093884489946221633567),(1829,433311053604868139712348897324),(1830,139099899183261),(1831,1013431976379195590),(1833,154485075001366),(1834,572008834085142588),(1835,1139547610426278069),(1836,129757943038001),(1837,1121495824292298792),(1838,18790645777),(1839,207264854761527),(1840,1842008535035191302),(1842,1035933475532513344),(1843,1144040757646008425),(1844,9150625510285655834676),(1846,1585336894333091871),(1847,8302016734999275110559),(1848,4685909879623765975069),(1849,136353803845685),(1851,139102583545977),(1853,3837359668177185939464),(1854,64078898182713123105415228),(1855,1540300898462031959),(1856,463918593931976726),(1857,1139533859148005463),(1861,16980435108),(1864,13209345994635333984324),(1865,16980148387),(1866,126457864577158),(1867,12986944727638283509791),(1868,1116972980930379901),(1869,1720444884026351671),(1870,1148541614467752086),(1871,1013430327178879136),(1872,9408807852129016660127),(1873,1013431976379195415),(1874,1117009265619419268),(1875,954843394345042045),(1881,657599221734514775),(1882,8302007728900404797575),(1885,138555109081173),(1887,292766964349476886),(1889,9372080965826292457557),(1890,9371986419922877734965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aa641880d51045 0x22aa2abc5210aad 0x188441885b51302 0x212e41882f91096) (w 0x45c03b8bd71495 0x35ba55dc3671497 0x38344678c6307b6 0x4dc471869111f6)) (q (w 0x2afc55d884a957f 0x2afe425811700ee 0x2afc560cc851171 0x212c7068ac0957f) (w 0x212c58e88ce9097 0x188417b821a9097 0x21e442584c71156 0xbb410d484b957e))) (q (q (w 0x18844258abf90c6 0xdca425c4c71156 0x212c6414ac19c6a 0x1d961eb87649097) (w 0x1a4434d874b15b9 0x10e64258438959f 0x2ff2574c609187d 0x24744714a47948e)) (q (w 0x231417b88790cee 0x194c467898b0872 0x10e470688308873 0x1e4a21cc653157e) (w 0x14cc32d47938bca 0x188421c45338c62 0x188417c821a8873 0x21a221cc6530872)))) (q (q (q (w 0x2f04477498b86ca 0x9fa477c8e30fba 0x12e46c584cf07a2 0x14cc304860b1752) (w 0x1f744a38b3f181e 0x233a25cc8e31026 0x2afe0f081e51a6a 0x294e0878a53162d)) (q (w 0x19b442881091935 0x1a6c4d086ff1c4e 0xa5257bc6250ee2 0x214436a8bbf00d6) (w 0x1fa44c2866b0cda 0x42437f86ef029e 0x1dc4190832b0226 0x2bdc3128cf10ac6))) (q (q (w 0x344035c5630226 0x1dc476429585a6 0x1b5630e84388ac7 0x1fa6099893b0271) (w 0x2a2a137c50904dd 0xc8c0ab48ed83ca 0x1ffe15487fe9277 0x2a2e2d789811a05)) (q (w 0x349257bc36d1c45 0x2d7c3d2810b0bea 0x21140328139162e 0x1dc54588411072) (w 0x38b43be826e8f4b 0x1bf44a88adc8efb 0x72c45a4add8dea 0xcbc27a87468397))))) (q (q (q (q (w 0x142c4a0815a8e8f 0x25061b383aa82b7 0x84254bca971a0d 0x1df45ae802503de) (w 0x435c86770fd2 0x31545d684b70003 0x119420986d30e3a 0x1cbc4a88cc90a9a)) (q (w 0x13c437f869b0d8a 0x1e143c0878309ca 0x8842ed8cad1286 0x19dc28488350b52) (w 0x211441f8811109a 0x2a2c420821b1072 0x15d43118421106e 0x86c60d8c8283df))) (q (q (w 0xf744d441ef83de 0x157c0f7421188ca 0xf76280894c83df 0x13d4179803f1069) (w 0x44463e815b1032 0x2a2c420821b1072 0x12de3118421106e 0xbcc40c897f162d)) (q (w 0x88c4888a608d73 0x1724564857309fe 0x14cc6be86e51b2a 0x2a2c42087e71996) (w 0x28446be42238b5e 0x17fc1d585eb110e 0x36942e58d950dea 0xd6c1c88d9b174e)))) (q (q (q (w 0x1ae441a82fd0446 0x108441b821b0fce 0x12dc3e485af0c46 0x7843bf8cb88447) (w 0x71c32c87310bb6 0x167c2b986090c22 0x20642e4825100ee 0x14cc1798d7d0dca)) (q (w 0x45c48988351996 0x12dc3e48223020a 0x9c3c642238b5e 0x1a4438787a50272) (w 0x119c2328c3700ee 0x206403b859f1352 0xbcc54588410a12 0x88c42682b3106a))) (q (q (w 0x128443f84c9091a 0x20dc54588411906 0x7bc42186230842 0x7bc60d883e83df) (w 0x298a0f7cc830436 0x7bc634421b8112 0xe46507865e8447 0x21221c2c5a30709)) (q (w 0x39a2210c1ef0fe2 0x88e210822303de 0x36f225bc1ef1729 0x2eb409c8137021a) (w 0x196657e84130e3a 0x196235cc4650a99 0x196657d89e70536 0x10820e7c1cf1875)))))) (q (q (q (q (q (w 0x26625b883d0132 0x1fc2210c545080d 0x1dbc4a8854b01a6 0x7bc424859b0c4a) (w 0x4d630b813481a7 0x13fc04c884d0fce 0x21040f7884901a6 0x88c42184b7107a)) (q (w 0x97c132858481a7 0x27406581848447 0x1f9c29281348197 0x21240698099109a) (w 0x7841c8409983de 0x34e2bf85830bb6 0x4d6254801d07cd 0x7bc42480990fe1))) (q (q (w 0x7be08884a88133 0x27421c8c3630cd5 0x157c55043e795de 0x96612c843a896f) (w 0xc6a21dc4591181 0x186444f431b8c6a 0x19ae30e889e8b0b 0x33ec2a682430889)) (q (w 0x35345928ad906e2 0x1bfc49289510f46 0x357c3b887670ede 0x14a454f424386da) (w 0x1b96709896c888b 0x262398c5291b7d 0xbd404c4335866a 0x1df61a2809885eb)))) (q (q (q (w 0x23b23bfc61f0131 0x3e45b647a586ce 0x1db63b687e48f93 0x1f9e3b18eb50021) (w 0x1c544a889970705 0x27b23f8c6250ede 0x1e740878819967a 0x20d60d181ad0fba)) (q (w 0xfcc3628b9b1569 0x1db455b88cf0e2e 0x6401280270e42 0x1f745758bc316be) (w 0x45c089810f1172 0x1efc44b82c1091a 0x663ce8819118a 0xeda012cb2f1659))) (q (q (w 0x20d459d80190562 0x20c46b2899f0f7e 0xdfc1be88ee8033 0x168c61f437f9026) (w 0x233c1bf876d8abe 0x1d9c37789251a76 0x231400c86250ee2 0x664cf88311aca)) (q (w 0x18941ad8b2b1171 0x2084390437f97c6 0x37120a5c14b0ab2 0x204c53a87dd028e) (w 0x22e40d880ff02f2 0x1efc00c837f17c6 0x20666b2899f1676 0x22c56a80b90295))))) (q (q (q (q (w 0xedc4f6879d1b9a 0x1dc434d881911c6 0x5fc0bc88130c4a 0x22e408b81b101fe) (w 0x1efc00c837f17c6 0x20c46b2899f1676 0x2e62608e9e8033 0x267c3ee810f169d)) (q (w 0x20c20a5c8311aca 0xdfe45c899f1ba6 0x2b5c58b48199aca 0x2f0c3b880e50d36) (w 0x1fc603b87f11b72 0x67425f8b510875 0xe2c59f8b4f020a 0x235c46287f111c6))) (q (q (w 0x208623f8181112e 0x1d9241ac527154d 0x47c09287210f92 0x52c40c8821106a) (w 0x646b2899f1062 0x20c44cf8b4e8297 0x6ac3f884b88ecb 0x41408787dd1262)) (q (w 0x225c46b83a30eca 0x640a583b10c46 0xdfc4188d65133e 0xbdc46f40199aca) (w 0x13bc45540198032 0xcdc0aa8da28297 0x5bc61a833682ab 0xe1c19b437f8342)))) (q (q (q (w 0x11e42e6843c8763 0x1d9629a8afe8973 0x1b5240cc0070131 0x10e445546d5812e) (w 0xbdc04c48219172 0x20de30f8820906b 0xfda41cc61f1069 0x1884450483d8bca)) (q (w 0x21064858b18907f 0x2152421c61d1141 0x187441048458c3a 0x7a42c082709093) (w 0x9a61ba82690bbe 0x2620fdc52f03f5 0x186c04c427185d2 0x652174c2e9109b))) (q (q (w 0x26222ec19908ba 0x1d3c303487f978a 0xa0a443c5a30b8e 0x104a051c1fd0146) (w 0x13d43d945058a0a 0x186445048c189da 0x23be30b88c491db 0x262485ca911161)) (q (w 0xbe43bf491194aa 0x24524a1c8631227 0x2620cbc1971256 0x36ac42a892b8c42) (w 0x372a4cfcdab1cae 0x267c42c84c7098a 0x21546f5899f963a 0x295658e8859098e))))))) (q (q (q (q (q (q (w 0x154c1cdc39b0c09 0x298e02d819c8aa7 0x250a488c99f1221 0x130c4224943933e) (w 0x2a2e4cf8863163a 0x176c4088c5b10c9 0x16942af8a550442 0x104a545ca8b10ae)) (q (w 0x119400186d30002 0xbdc427854d0272 0x33242f38a47007a 0x1a6c362872f12a2) (w 0x1e143c087830dfe 0x24744328cad0a12 0x2154261885700ee 0x13b427a84e509e2))) (q (q (w 0x217406885751516 0x176c4cf8863163a 0x16942af8a550442 0x244416089431036) (w 0x236471686d08003 0x249437e87610392 0x1a64567846712e6 0x4e468986930d22)) (q (w 0x2ffa0e4c50900ee 0x1d82488ce2d1b3a 0x2b74492895119f6 0x19bc48886f50dfa) (w 0x72407580e10cda 0x130c45c85091122 0x235c44b86211156 0x15d41798b1d1062)))) (q (q (q (w 0x8842ed80070132 0x157c40888e30b4a 0x1d86003877e8393 0x722244c4890029) (w 0x1c49541c98ec2 0x451a81c88ec3 0xbc43b0886a8393 0x1d846d58a5e8ec3)) (q (w 0xbc40e480070132 0xf5400541c98002 0x1d8630e882287ab 0x2312495c61d10d5) (w 0x267e30f89439096 0x40038099195e 0x600082f30392 0x1c5a0e4ccc90be9))) (q (q (w 0x8de03a8ab7046e 0x268a51ac32d0da1 0x2ac24aac51112aa 0x158a523c8110bca) (w 0x118c5304a558a22 0x179c1f685949517 0x136458883f69523 0x1b5445d4aa1878e)) (q (w 0x277a3e1c7c31563 0x205c2f48a0b16fe 0x188404c83f7091a 0x2b5617c809893bf) (w 0x27e411e4afb8c42 0x94c16385e91542 0x28341e3880d1366 0xfdc17c883300ee))))) (q (q (q (q (w 0x26455888170abe 0x231c4ef87c10c42 0x3e416842c78f86 0x125458e43f78572) (w 0x2623e1c2c7115a 0x1f0c52788bb1d8a 0x35f23e1c2c7115a 0x18d4636480d8bce)) (q (w 0x20343b6823d056e 0x16a440b82210bd2 0xb1c4568b1d0926 0x140425242218abe) (w 0x231c11087c28927 0x88616388ad0d6a 0x125a252c4c31639 0x26ca24bc47f0986))) (q (q (w 0x886163802d0442 0x2f241578a811b61 0x8843c885ad0bca 0x19c6638266858f) (w 0x89a35ac13701be 0x1d2c3a0869b11f6 0x89e08b82d301a2 0x16b423185e519cd)) (q (w 0x142c44882270a9a 0x15d43c882c70f9a 0x89e110820d0002 0x1d2c2a684ff1791) (w 0x89c670846b0d36 0x89e1108001022e 0x8ec163c35b0f25 0x411082270b5a)))) (q (q (q (w 0x41638a148f87 0x5fc0c7817c858f 0x14ec5e4417d8122 0x1e4c6cd817d1b16) (w 0x63e2ba88051422 0x310c28a84410855 0x1f746ed850b057e 0x1bb431b8951031e)) (q (w 0xc7416383a5174a 0x16b416980d10f86 0x208446b80ef01ba 0x89c30f87bf0942) (w 0x3a407380010442 0x124133418f8582 0x15d446b867d0d66 0x23ec16080e9041a))) (q (q (w 0x2e941ae836305b6 0x45c09986911202 0x1bf462e861f0002 0x4cc349869912e6) (w 0x89c0008117031e 0x18f412383ae8093 0x1a4c34c87770dfa 0x28dc670418f865a)) (q (w 0xd7449d42279322 0xbec0248ad484cf 0xb1e49289ee8093 0x1a3a1d2c5f11965) (w 0xbf2220c51106ee 0x120424c45158582 0x59609d81648b5b 0x120463682c90c8d)))))) (q (q (q (q (q (w 0x45c60a42c98c5a 0x1a3e1978a088be3 0x3232359c00b1c0d 0x1d7439c89f7022e) (w 0x1f0e1ed83c10e3e 0x1b72402cd9f1061 0x33d402146dd9616 0x1e2c13387e118be)) (q (w 0x344415881d1062 0x1ca2021c11705a6 0x21b2406c5e71afa 0x2072347c7b50d1e) (w 0xcbc3da4817900a 0x2414670493b90da 0x277e33f809e920b 0xf560ee83d51365))) (q (q (w 0x274420984651289 0x2bb416980d111aa 0xeb41468c4e93a3 0x249437e8e9b0caa) (w 0xb4c06886910d32 0x4244e849f786ce 0x27461b389f7162e 0x1f343e387d10fb2)) (q (w 0x27de08781368fb3 0x1cbc16e8e1d18c5 0x27bc3c287810dde 0x1e06000811706ce) (w 0x1e040ae8bbd02f1 0x19ae335800114ea 0x19ac34787811255 0x176c2f4823d01b2)))) (q (q (q (w 0x8843b68b330002 0x2c7426485d91022 0x36604c855f0b4a 0x4169855308d1) (w 0x26ca234c5a50abe 0x14165856d0d76 0x250c2348e1701b2 0x416982f9195e)) (q (w 0x13242d2855f0132 0x25c43640d9963a 0x1314421446990d6 0xbe46578943163a) (w 0x26e206cc09901b2 0x291c11044c59566 0x154e000835b06ce 0x34dc2c7847305bd))) (q (q (w 0x16a4169855f0736 0x209c2a980710f32 0x21bc26188af022e 0x2c7406c84c70002) (w 0xb7c2ed878085bf 0x22bc437891d0442 0x2c7406c84c70986 0x26417b809905f2)) (q (w 0x19dc3c9822081b3 0x3643488b17103a 0xb7e0008117106a 0xbde3c98b0b0441) (w 0x2c74000862705be 0xc6a16fcad501b2 0x8f424082b714fa 0x385c2f4880d1416))))) (q (q (q (q (w 0x1ff42af876d18a6 0x26400082d30986 0xbe62d480d9163a 0x28a409c8b1b0c9d) (w 0x13fc2a080dd0342 0x29f425f8807121a 0x1ca450585db0c96 0xadc4fc8da10022)) (q (w 0x17a404c876d047a 0x13241f9845b18a6 0xb4c06c8543163a 0xc6e2af85a90002) (w 0x182c55289d30fb1 0x2a3421381e10636 0x441a83f30022 0x27e450585db1b42))) (q (q (w 0xb7c17c84c9056e 0x1db411e8543163a 0x36462985e90132 0x29f407a431b8abe) (w 0x2ff425684b30782 0xadc4fc83d50636 0x16a400082d3047a 0x368404c876d0abe)) (q (w 0x2c7416f82f90992 0x36462985e90a86 0x7141ec89b281eb 0x16a407a8009037e) (w 0x1d8207ac2df05f2 0x16a43c941bf8986 0x2b5406c80f50442 0xb7e0878b1681eb)))) (q (q (q (w 0x1bbc34d842707cd 0xadc4fc8785161a 0xe745768b030ca2 0x157c629886b0bb6) (w 0x21b443c84c31b42 0x26406888731306 0xb4c1ad80d9163a 0x3d448e80010442)) (q (w 0x243412842f9906a 0x120424284c88637 0xf0600886b28737 0x28a409c43d58912) (w 0xc6c40380dd0342 0x31b41cd83d504a2 0x3642a18b1d0abe 0x247400082d3073e))) (q (q (w 0x26415b883515aa 0x3d418983150616 0xe744f787850d36 0x416985db0bce) (w 0x88417c883501ea 0x24a406c8c53123a 0x3d41ad891d0442 0x207ac0d90002)) (q (w 0xd6c17b42f997ae 0x2c5c34885a905f2 0xbde000811701b2 0x20d440e855305f1) (w 0x4dc06f8bac85f3 0x1c7417c8691121e 0x408b82d301a2 0xbe607a87a71056)))))))) (q (q (q (q (q (q (q (w 0xc2e28084e71311 0x1bbc34d86b5121d 0xc2c17c8e290e96 0x45c17b87a70fc2) (w 0x416980d10aea 0x22e217bc0d901ea 0x2a5c6d582210d1e 0x132417b8c530bb6)) (q (w 0x3642a18b1d0002 0x274217bc0f5106a 0xcbc24384670f76 0x1bfc4a883ab0a9e) (w 0x23044f787850f06 0xf244e842f986ce 0x1efc46b88ab141a 0x88217cc07705f2))) (q (q (w 0x3d400082f9107a 0x36462985db106a 0xbdc58e84c3195e 0x8f415b89f885f3) (w 0x179c2f484d9161a 0x28341e389b303b6 0xbe43f787ad10d6 0x26403b855f18a6)) (q (w 0x130c06c883501ea 0x88217bcb1d05ee 0x20442ed88171412 0x42af8c53195e) (w 0x36407a8835103a 0x152a06ccad505ee 0x65c65740f59746 0x17844a242f78ac2)))) (q (q (q (w 0xddc4df8d8485f3 0x1bbc58c43138a22 0x188406c43158f0a 0x187c17b84a51156) (w 0x784446431b81b2 0xbdc18d848a8737 0x292c418431b81b2 0x192c3c9804906b6)) (q (w 0x16a44a1831b0002 0x240c58c404985ee 0x12da1cec7dd162e 0x2dec6c5439f8a12) (w 0x29ec1be817d0112 0xac46908337176a 0xe7c34889ed0f3a 0x39c3df839d0346))) (q (q (w 0xbec41884a701ba 0x124110840310f2 0x3644a188130b52 0x418d811705ee) (w 0x632000c0d90c3e 0x49438f404986ce 0xd741c840d9823e 0x6363ff8c2482fb)) (q (w 0x8863c58a291c05 0xbde24285310cc5 0x365a18dc3430131 0x32bc41843378a5e) (w 0x16410443439072 0xe4630e88308413 0x20ba18ac31515e5 0x20ba1cec3430c2e))))) (q (q (q (q (w 0x2aa21cfc3430c32 0x6421e4c8250c2e 0x2fcc04c43d581fa 0x20bc49f884c87cf) (w 0xd0c41781c10686 0x116e30c8aa88807 0x122641284878c2e 0x126a252c53b1b9d)) (q (w 0x100c419449b8c16 0x129e15d882e8807 0x2f1a08fc11f0e31 0x8d40c644ad9b42) (w 0x1c940d08da90e32 0x88c4c2418d8fc6 0x562111c3ab075a 0x6c11c83731812))) (q (q (w 0x67c4c282070276 0x88c1ad836b0606 0x1b1c369871d0e06 0x207c40e8e290666) (w 0x10fc20f86231056 0x1d9c4bd87710dfe 0x18943b789510e2a 0x299211ac7a71052)) (q (w 0x8840c68235034e 0xfb41f7844d08b2 0x1c54093870507b6 0x123429b86250ede) (w 0x309403e418d88fe 0x35a441842358186 0x69c3e3851117ca 0xfbc22b844d046a)))) (q (q (q (w 0x190220fc2b10876 0x283c41880bf04b2 0x361440d8be508c6 0x143d388410a22) (w 0x14c423c899884b3 0x1f1c0d3819d0186 0xfe4029805b04b2 0x884158841f0452)) (q (w 0x1c541ed87a70876 0x966312876f12a2 0x29ac30c8be51551 0x1dbc4a8864b104a) (w 0x2eb4647443f8c4a 0x206c0d38aef0186 0x14445e88c570f8e 0xd6c1fc8053163e))) (q (q (w 0x10fc7148259083e 0x1bbc415881f0f4e 0xac421d89510ee2 0x18943b787150442) (w 0xd0c41783db0806 0x2ec0298e9484b3 0x107e21d808914b6 0x10fe21d8e950469)) (q (w 0x1f1c1be81490329 0x118c23c89991b0a 0x10fc029805b0186 0xac412c81ad083e) (w 0xf6c3f1843b0442 0x18943b789510e2a 0x9661a1882f0806 0xa0c1a281ff05fd)))))) (q (q (q (q (q (w 0x17a40ffc0a51b8a 0xac413a8239070e 0x1f1c0d3839d1062 0x8844a887e31cda) (w 0x18943b7871504b2 0xd0c41783db0806 0x69c1c381fe868b 0x7fe2f482390562)) (q (w 0x1f1c6c28463110d 0x25443f1827503fe 0x18943b787150442 0x20c41a1882f0806) (w 0x26720ffc3db04b2 0x29ac656826f16b2 0x192c415881f104a 0x1dbc4a88767124a))) (q (q (w 0x1d6c2f142398c4a 0x9be23285450d92 0xe1e6e68a570e31 0xec4042811f06fd) (w 0x6b43f1838702aa 0x47c6c287c6823f 0xfcc137840d00c2 0x13d427287a70472)) (q (w 0x208c1a28dc303fe 0x9642ba8221073e 0x1dbc492871512a2 0x100c41786250ece) (w 0xf6c415881f0686 0x5562888242823f 0xffc0998b4d0195 0x32e0378067175a)))) (q (q (q (w 0x13946cb8c071061 0x151400f41ff89a2 0x12343b787151b86 0x4dc01383fe8473) (w 0x8e4065840b0272 0x1c740e886830e06 0x1bfc40084130d8e 0x370c3b886ab0d36)) (q (w 0x574246876f0e2a 0xa6c0aa883303fe 0x2bc4a8882b103e 0x18943b787150442) (w 0x32e1ed811f103a 0x8d405289bb0381 0x6843f1854d08c6 0x21320ffc2850f8e))) (q (q (w 0x151420383c716e2 0xe1c18e8b7303fe 0x254406587c70342 0x1dbc38a83db0442) (w 0x20bc08f881d0c4a 0x32e1f983ed0002 0x1c620ffcbf71099 0x19bc06382358322)) (q (w 0x305c03780670826 0x7fc5aa83c70816 0x25443f1882b103e 0x1dbc38a83db1b86) (w 0xfcc000882f0c4a 0xaec06587a709ce 0x128a065c001105e 0x3fc24f83c70842))))) (q (q (q (q (w 0x13d43d3861b0132 0x133430c8aa91046 0x23ec2a180cb104a 0x18943b787150ece) (w 0x32e1ed8001105e 0x102c09c802701e5 0x3184692868b175a 0xfcc575823481e7)) (q (w 0x208c07f80f3104a 0x1dc434d882b103e 0x119c2a5876711f6 0x5744a880cb0a9e) (w 0x20bc312876f0e2a 0x186404c83db0002 0x20bc30d8001105e 0x1c3f940f38002))) (q (q (w 0x102a003c8311c16 0x2f441e38b611812 0x2ca4705883316aa 0x20ac40f831d100a) (w 0x152c38a83db0fc6 0x186441183f308ce 0x2544065854f01e6 0x441786250ede)) (q (w 0x1a079c11f103a 0x7fc07988690c2e 0x1f8c1f9861b0132 0x20bc3e386191046) (w 0xf2408f881d0002 0x1e000882f0c32 0x20cc2f289ab0381 0x152c27f80071cda)))) (q (q (q (w 0x18943b789510196 0xcda003c001105e 0x1f8c6c9826b180e 0x23dc41281c10197) (w 0x20cc3b388fb07b6 0x47c40e862502aa 0x88a079c81f1056 0x38a4369851b0c9a)) (q (w 0xc0411987a88383 0x2c1407f84b3049a 0x209423f81c10f4e 0x2ce404c88231552) (w 0x207c30d86190afe 0x188c1ed87e31056 0x1d9c4bd87710dfe 0x2074312876f12a2))) (q (q (w 0x140c27f88310f8e 0x186c04c8e0b1066 0x88400388290fc6 0x47c312876f0e2a) (w 0x20c407987c707b6 0x8a20e0c45b104a 0x1fcc0828303031a 0x88c64d883306b6)) (q (w 0x208c3698b470196 0x20ac40f8a1b09ce 0x1c414862307b6 0x1d9c4bd87710dfe) (w 0x209441880f30f8e 0x11942a58cfb08b6 0x1dbc4a881c10a9a 0x1bc08f881d0c4a))))))) (q (q (q (q (q (q (w 0x11540cd418d80ce 0x22c1d68d9706b6 0x30c05e82850ffe 0x6343d381a115ca) (w 0x1c21d87e300c2 0x1c5411087710dfe 0x20c407987c707b6 0x1534231845b104a)) (q (w 0x18943b789510382 0x208a003c11f103a 0xf1c06e848f16aa 0x152c003840b0272) (w 0xf6c22d88250382 0x254438a87710d36 0x1e30b86250ede 0x26407f8817173d))) (q (q (w 0x37431c810f0092 0x2f641183a306ee 0x2072079cbe30131 0x2f630e80bd073a) (w 0xbf407f881711c9 0x43c09986990dfa 0x207406e863905a6 0x187441180bd0806)) (q (w 0x47e07f8098817b 0x207431c88170652 0x7ec18c8d96831b 0x70623a85548337) (w 0x7ee2e38d7d1afd 0x1d820ffc53907f9 0x20c2110c831102a 0x243c72d42358ec2)))) (q (q (q (w 0x8e641286f90d2a 0x258c3a5850717c9 0x35dc185869b031e 0xbb440d811706ba) (w 0x8e41d583af04c2 0x63407f87a709ea 0x2074415881f01ba 0x8e604c88250686)) (q (w 0x23c403087af13e1 0xacc01f88330f8e 0x20a43f1881f022e 0xd0c40e80990002) (w 0x1e2c0458e5b0f4e 0x1e9c23183e11862 0x44148be50a9a 0x396a121c8250132))) (q (q (w 0x332409a4259822e 0x1d2c3a0869b11f6 0x96462f882b0486 0x44148099084e) (w 0x273c0214135904a 0x2f343b4823f0122 0x209421387e3192a 0x29ac27f83430442)) (q (w 0x206c09a850b0f8e 0x20c4213823905da 0x90e11088250132 0xd6c6c3823f1591) (w 0x206c12188170756 0x29ac28386d305da 0x96462f813509fe 0x20743f1882b103e))))) (q (q (q (q (w 0x88404c88250686 0x58209ac831084e 0x317c09b87e1193e 0x1be447d869504b2) (w 0x207c04c81350dea 0x209421388311056 0x4d600088290442 0x4d20b0c4e507b9)) (q (w 0x4d611a88310c3e 0x1f1a11ac6d51049 0x13fc6cb8531153a 0xd0c40e81bb0632) (w 0x12404c41bb88fe 0x4940938c4d1036 0x6ec0828c810f8e 0x1261a1818d103a))) (q (q (w 0x330c0ddcc4d0efd 0x4a40dd42438a72 0x90c3e380bd1036 0x208c09a80491066) (w 0x20cc0cd88310722 0xe44411847f0092 0x262024c1351062 0x5a40ce40bd85da)) (q (w 0x10bc11c4169833e 0x13d430f81670a9e 0x37411a8823031a 0x1d2c34986a30686) (w 0x26407f87a70d36 0x3fe11a88230c3e 0x45c40d861f0179 0x37441280ff0266)))) (q (q (q (w 0x3fc0df804881ff 0x14cc6cb40499062 0x14dc6cb40ff9996 0x66e15c8098831b) (w 0x6ee0008c331051 0x20cc3e3835b01fd 0x206c159803f174a 0x4414881f05da)) (q (w 0x1bbc04c8343103a 0xf8427a84a90e6a 0x20a404c82590376 0x20c430f84ff0002) (w 0x3fe1108825026a 0x376427a803f1cb5 0xd0c40e881f0132 0x396a01fc7c70c3e))) (q (q (w 0x20744198a6b10be 0x27220dfc8250686 0x28a423181a10f5e 0x1f8c4788a6100c2) (w 0x3124104423987c2 0x30c042808908a6 0xd6c14284a50176 0x1cd437f83ab075e)) (q (w 0x207c0308bad193e 0x207400088290fc6 0x300a05dc0a70686 0x287c2cc85eb08e6) (w 0x20a41f087e30176 0x10c72d40bb8002 0x2074418878b044e 0x10e11088250686)))))) (q (q (q (q (q (w 0x151402181a10175 0x6fc5088d970472 0x26412c87e10e3a 0x20a4415881f0c3e) (w 0x209401f81350002 0x1e9c27884e50442 0x20c4276882309ea 0x1da44ee80428177)) (q (w 0x6fc3f0896304ba 0xcb4191809904b2 0x207c05d831d0652 0xd0c40e87e31056) (w 0x1241108825007e 0x13d43d384f109ca 0x29ac0dd40439062 0x208a024c8251422))) (q (q (w 0xfc6cb8049046a 0x2ba46cd4049904a 0x16bc2f58ccb0cae 0x20943f1898914d6) (w 0x276404c82590177 0x3fc01f81350092 0x10c4188221104a 0x206c1ad81568093)) (q (w 0x207431882ed0cb6 0x29ac4c441bb8686 0x96405d8d970376 0x187c04c8825007e) (w 0x3fc0218049102e 0xd0c41881350442 0x10e1cb8532807f 0x12646b80d51149)))) (q (q (q (w 0x2ee1f0859b1545 0x5ea07fc0e718b9 0xdf41528a5b0326 0x5ee1a68098826b) (w 0x2620c9c3410131 0xb0408141bb85a2 0x3ee07d80988207 0x26207cc0f90131)) (q (w 0xb3404c41018202 0x8261758098837f 0xd52110c2b50131 0xadc04c42278582) (w 0x8e619d8098846b 0x262121c33d0131 0x76c04c41d783ae 0x7760ee809883b7))) (q (q (w 0x77a12cc2c105fd 0xb2c04c41df8582 0x9be167809884c3 0x262152c3510131) (w 0x282c04c42b5869e 0xae64d88098856f 0x26215dc2c106b1 0x2bac04c42cb960a)) (q (w 0xb3e5948098859b 0x262168cbcd0131 0x137c04c42eb9676 0x206160808085db) (w 0x2620bac1750131 0x2fdc04c42fd95c2 0xc0e697809885ff 0x262185c2c11a45))))) (q (q (q (q (w 0xb046c143198ed2 0xcee51f8098866f 0x36da074c2c101d1 0x1fdc04c433d8582) (w 0xd0e70280988683 0x262107c2c1041d 0xb04671434595ce 0xd3e1608a42869b)) (q (w 0x2621a8c2c112c9 0x30fc04c427f84fe 0x95e12b809886ab 0x262148c2c10521) (w 0xfdc04c42c196e2 0xdfe3e4809886b3 0x26200cc0190131 0x1db404c43878cf6))) (q (q (w 0x2661648098873b 0xb2645480011145 0x175a1cfc57d06e5 0xe1c67943b180e6) (w 0x16bc6bd8aac8793 0xbec040883487bb 0x15ca1f9c8350916 0xfde2e486070866)) (q (w 0x1f421fecbe105b5 0x1852201c0d5012e 0x6ea210c633046a 0xcd211cc2350472) (w 0x25ec37843359b02 0x114e1918a34887f 0x1be447d86950391 0x37e469c41c98dea)))) (q (q (q (w 0x1b4c38e81c90756 0x116627984e70a12 0x19433388511571 0x26841b08d390d96) (w 0x2b3c1d58df91c5a 0x1166284845915ba 0x1d2c1998cfb1739 0x1a4434d8acf124a)) (q (w 0x2ae222dce2d1bf2 0x24dc46f448f81be 0x1d2c4708be5093f 0x7242fa869b08b6) (w 0x726247889311a6 0x195a22dc1a5151d 0x208a251c6310a5e 0x445182fb12b2))) (q (q (w 0x22b45ea8346894b 0x18921a3c7d10ff2 0x33ec38e44b38b36 0x372c1d98cbc896f) (w 0x13262508e8301aa 0x1f7445c86cd10c5 0x32f226cc8ab118a 0xecc43587cd0d9a)) (q (w 0x6ac48b85f289bf 0x1f2c42784c1137a 0x137e26f885510ae 0x137c43782e910b1) (w 0x186c00c44df89b2 0x137c26488791156 0x1324431887905de 0x25c21c401989be))))))))) (q (q (q (q (q (q (q (q (w 0xdd430c80188873 0x33ba00cc36b06f2 0x1faa1bac86b0002 0xde61d58e2d1bf2) (w 0x29b2181c3d70605 0xfcc73944c98336 0xf261e488b689bf 0xf2229dc5a10fe1)) (q (w 0x215a1e4c4df07e6 0xf0226fca450be2 0x38ea1e0c4830902 0x76c2b9405b80b6) (w 0x8046ea44818b96 0x150613888768403 0x1fa22a9c27110c1 0x2c22aac5f501be))) (q (q (w 0x8c16245618ba6 0x8e351897302be 0x365a0afc8990d21 0x12b65e384ad14e2) (w 0x31dc24c80cf19a5 0x12b447f87630a3a 0x33e260847f0fc6 0x41409980dd0931)) (q (w 0x33c31287710d36 0x33e55384c108fe 0x33c291851d1c49 0x33e24484c108fe) (w 0x33aa244c1db0375 0x14c40c6458f9842 0xdc62888370831b 0x12b624384ad1049)))) (q (q (q (w 0xbf22d2c5351af9 0x185c41882fd8c36 0x185c1c388308b53 0x32c41245d38c36) (w 0x32e30b8831090e 0x1c145d684ff067d 0x1a6c4a887c7026e 0x1dc43b781551036)) (q (w 0x20ac3128295000e 0x26474545d7903e 0x2f1c25685c70133 0x12b630d86171062) (w 0x4b408d80471105 0x37407280df0bae 0x1e9c14a876f0e2a 0x121c412847f0b52))) (q (q (w 0x2074256862502aa 0x20ac06588330ba6 0x175e40f80cf104e 0x34e4317823f0479) (w 0x20a415c82230c8e 0x1c646b5820303fa 0x119420080870da6 0x153423c85cd018e)) (q (w 0x19c27f818d0236 0x326c030806f1452 0x4e47148705024e 0x25443e383330bae) (w 0x206c37f869b12f6 0x1dc43b3876f02aa 0x12b43128295000e 0x207430d80cb1066))))) (q (q (q (q (w 0x207c3f1882b0ba6 0x20c4243882508fe 0x1e9c06788270c2e 0x380441740078b52) (w 0x32bc01f40cb800e 0x32c4138007105e 0x208c6578390800f 0x1c253403f800e)) (q (w 0xaac4344007807e 0x1a62d08068807f 0x32e3a883b512c1 0x39c1f580d50f79) (w 0x23841c48d10819f 0x186c407893506ee 0x6ac26f80cf120e 0x131c1d185430362))) (q (q (w 0x33e06584c105a6 0xd6c29487530ab1 0x46665f811911c2 0x1ef408c8cab0fb5) (w 0x32c26384c1116e 0x14ac23840cf819e 0x33e30d80ce8233 0x238453a883b0fb5)) (q (w 0x314430d880f116e 0x32c26384c1019e 0xbec70680068197 0x33e06584d707e6) (w 0x33c64280cb0b19 0x33c31082c8819f 0xb22065c61b0196 0x63604b80cf9c1a)))) (q (q (q (w 0x182c3168d7d0679 0x171c4b089150c12 0x32c1e48007031a 0xbec6c784d6831b) (w 0x1dca0c6c0cb031a 0x161c56d42038a3a 0x321c2e68bb30c06 0xa743b98291069a)) (q (w 0x9d448b84990696 0x271c23f84c112c2 0x634065880f0b1a 0x32e30d818d190a) (w 0xe1a0c6c2f5000d 0x2a411e42238196 0x3222015c4150056 0xb5466840a9822e))) (q (q (w 0xaae2e68602853b 0x1fe42cd81971215 0x65a16ac09701aa 0x65e04b80d50ff2) (w 0x18940cb8e5f1215 0x65e6f6800705aa 0xb560878377120d 0xcf6524866d1221)) (q (w 0xd2e38e846d11f1 0xdde09481fd1925 0x386a1c4c209000d 0x19821c8c6710536) (w 0x21521e4c1090226 0x187416443eb97e2 0x23040a587be87e7 0x11c652088548297)))))) (q (q (q (q (q (w 0x22a2243c61910a9 0x2bec44f44a7806e 0x11e023811a895b 0x1b6075806d0dbd) (w 0x1a6c3628c3b0679 0x83404044df8dfe 0x1dc51887e48103 0x9861308b7e8b0f)) (q (w 0xe0a2d4c20d195d 0x4cc714806f15ae 0xe0e34c89510272 0x1a0ebc1d7000d) (w 0x1a2e9c5a901ae 0x12b62e985a9095a 0x16a611183b310ad 0x24f22e9c36d10d1))) (q (q (w 0x1f4c0d4879712ba 0x22ec18e85a10ba6 0x21a22ebc93712c2 0x2584003831d0b42) (w 0x24dc45d836701ae 0x17662d4886d10ae 0x12b42f1c585116d 0x1f4c73781bc8be3)) (q (w 0x16845e185d301ba 0x35c48a80070c5a 0x22dc2d4886d0be2 0xc7449b88bb095a) (w 0x35c2eb80068ba7 0x12b445b85a910da 0x12b445b85d30b0a 0x110206bc5c70c92)))) (q (q (q (w 0x21843ed87bd09ea 0x161656a80068883 0x27a217dc2fb000d 0x35bc2f28d07158a) (w 0x182465445a98b46 0x16422e9c5351a36 0xe6a2ebc1171756 0xd6c66682dd07b6)) (q (w 0x179408b85d71722 0x1b421cdc7710dde 0xeac1d78361051a 0x6522f8ce2d1ac2) (w 0x20643eb45f38142 0x2c5a2fac0070b3a 0x1f3c07680e30236 0x18042f78b0681c7))) (q (q (w 0x29bc36b8463050a 0xb041e38d7d0ace 0x71c61d80e30fa2 0x1f141528e3d059e) (w 0x1a6c2e380dd000e 0x1dbc38a87710d8a 0x1f6c20187d30c4a 0x2c5c59a811a81c7)) (q (w 0x38c3d089a101be 0x1dc43b3869b12f6 0x206412b86250fae 0xe8c11082d301ba) (w 0x17d400384030f9e 0x1c5e180bd0fb6 0x8243ee80bd0fb6 0x2f0c07283d281c7))))) (q (q (q (q (w 0x215c06a8dca81db 0xb3e2d8894a8413 0xf4e28e85230849 0x28643908c851d31) (w 0x393a201cb61078a 0xf441e9824f07b6 0x100c2d88007078e 0xf4e6428895077e)) (q (w 0x100e1d982230e7d 0x321444a83d31b75 0x3acc700880e87a7 0xf4e1df83d30e72) (w 0x203c2d781c507b1 0xefc1e9871b0c32 0x2d8450c8d98838b 0x1a1e9c599078a))) (q (q (w 0x43a4859f1226 0x1c841df83d3101e 0xf145b085991432 0x16bc50c8d1e87a7) (w 0x1a1ecc3c516c2 0x2b5439f867503ca 0x1ce41f083d3017a 0x43a485af13c2)) (q (w 0x28643908ea707b2 0xf665b083c50b5e 0xccc1bc44259d4a 0xa943be80170fde) (w 0x25440dd8997063a 0xf7c06e86ff0e2a 0x93c5e187710ede 0x38c403b87231b72)))) (q (q (q (w 0x378c73b8749000e 0x185c30d88130e02 0xf4c1ec8895084a 0xefc0e181c50eba) (w 0xf1437983c716c2 0x1c8474981c38772 0xefe3908b81038b 0x1c29d82710e7d)) (q (w 0x1d741dc86f305ea 0x5c30d87210806 0x1c8417e83bf0e46 0xbd66608720802f) (w 0x7141e181c30939 0x40c3be83dc85fb 0x5c3b982f505fa 0x105c211841d0386))) (q (q (w 0x32ba00bc721038a 0x108c06a877315aa 0x1c840e28417083a 0x40c167820e8207) (w 0x70c1e280d50ee6 0x71420b8423083a 0xcec00341038e42 0x205444a83c51786)) (q (w 0x83e08187390e42 0xf0c10780dd0939 0x1c8a107c1c3038a 0x24cc070877109be) (w 0x16645e18db90e92 0x1c6bf81c7069e 0xb3c2e38571066e 0x70c1dc83c50de6))))))) (q (q (q (q (q (q (w 0x40c39c8815112a 0x1c8410780170e3e 0x12621c8048802f 0xbda081c0130389) (w 0x105453841c58c6a 0x4660d48118841f 0x27f2167c5b70ead 0x141c10842f58b6e)) (q (w 0x8e07880228423 0x8da078c31b0669 0x16d400342378526 0xa86150800685ef) (w 0x1a151c2a3000d 0x16c400342ad855a 0xcd62d3800685fb 0x1a179c2f3000d))) (q (q (w 0xabc00342ef85de 0xa6614c8006855f 0x1a03dc07b000d 0x7c4003407980f2) (w 0x7ce0f9800683e3 0x1a0fac1f5000d 0x74c00341f983f2 0x7660ec800683a7)) (q (w 0x1a10ec21d000d 0x7dc0034225844a 0x1e116800683ef 0x81a102c20d0409) (w 0x8340ef4207841a 0x1fe106807e83bf 0x1f2116c20d0601 0x83412c407d841a)))) (q (q (q (w 0x836106851484b3 0x171c2b585af0c7d 0x5c38d81c3078a 0xc0630b80178e42) (w 0x2e6219bc4e515bd 0x16bc74c433b8a72 0x75c2b7434f802e 0xefe30f80168773)) (q (w 0xee200bc61d002d 0xd3c0e183c5077e 0x1c6c0df84ae87a7 0x94c1e981df002e) (w 0xc0444a856b0ade 0x1ce41a781c3078a 0x6fe13c8204802f 0xf4a0e1c2fd0771))) (q (q (w 0x94e00087491c1a 0x225412980bd0e7d 0xc0400bc017077e 0x9e6591844884a7) (w 0x1945e18971026d 0x1272032c0771006 0x74c00343018906 0x18d4270434f8546)) (q (w 0xefe17e86008773 0xf1646980011191 0xf4e15182990479 0x7be45b83e103dd) (w 0x1f42101c5230405 0x15ca1ecc89f0a4e 0x181a201c5c907a2 0x186c0eb4417855a))))) (q (q (q (q (w 0x10762d085990806 0x181a211c419041d 0x1a6472e879b055e 0x21dc19482c50dc6) (w 0x105c162c0dd08ea 0x182467b864111be 0x17240e381d705c2 0x23342cf84750806)) (q (w 0x10542cc841d0846 0x105e26383d10832 0x107615682fd0c0d 0x45c177c2ef10c1) (w 0x11d42e4841c884b 0x12be0508206883b 0x131c4668e0d0aa5 0x21842b0827089bf))) (q (q (w 0x22dc466841d1c1a 0x145626383d1137a 0xc601881df04e1 0x5cc0b68d311b89) (w 0x33dc01780930362 0xbe1bd80310ae2 0x176c1d88c010afd 0x24430187bd04e2)) (q (w 0x11d421e802f054e 0xf8440784170f36 0x233420e8e0d10c2 0x131c1e889bd116e) (w 0xaec103402f8a2a 0xd341db829105ce 0x184467b82b104e2 0xc60d983b30ae2)))) (q (q (q (w 0xdec01881df09bd 0x21c21e808b011a 0x218428a802f08ee 0x22dc407841d1c1a) (w 0x131c46683d1137a 0x13a4611834a805f 0x1c4c1978167081a 0x1a5c46f86a312f6)) (q (w 0x4e44ba86930d22 0x150c21380dd04de 0x1dc1f0889311a6 0x13a4221834a8063) (w 0x1c4c0b388e7081a 0x1a4434b86a311f6 0x2461f081390d26 0x1f6c08281e1150d))) (q (q (w 0x1b146f08137042a 0x1c2c1b987170d36 0x24407280df0cde 0xf0c46f803d065e) (w 0x6f424e86410906 0x71c0ef82210062 0x105c2468543084e 0xf84449880f11a6)) (q (w 0x218403b802f10ee 0x26f445b88cd1c1a 0x242018c4c707a2 0x190406e88df065e) (w 0xc42b88acd19ee 0x20c045808d0f7a 0x150c2138087087a 0x224c4698417091a)))))) (q (q (q (q (q (w 0xf444de88b7119a 0x131c03b802f10ee 0x2b02018c477015e 0x2a0c10c81e70052) (w 0xf8439786bf193e 0xa6388878d00ee 0x27a018c5c90061 0x71c01e87790222)) (q (w 0x1a0418081bb002e 0x1b3c110811f011e 0x164c4c883290f7a 0xc1c136897511be) (w 0x234c49e83ad063a 0x38ac47840878526 0x23e27f852d011b 0x2cc05b8447010d))) (q (q (w 0x11d42e4843d0106 0xa4c01486f90d0a 0x383443080310f36 0x224c20b848d00ee) (w 0xf444de88b7119a 0xc6263802f10ee 0x75c32082c511bd 0x15cc3048cf7038e)) (q (w 0x10542e482fd05c2 0xbc26383d10832 0xe24430402f8062 0x20e07480b08063) (w 0x136062804d0181 0x22da017c423005d 0x15f406940878106 0x24e64188c28123)))) (q (q (q (w 0x293204fcc391895 0x2ce19a855f03b2 0x5a04fc47f013d 0x6740a28147158e) (w 0x361c16b40b78332 0x1e460840c1851a 0xdac2ef865081a7 0x5b62cd88bc828b)) (q (w 0x12fa0b9c44d1195 0x14bc13541bd9b8e 0x2400781028433 0x2e6426784bc8207) (w 0x15c0cf426f87f2 0x4943198b9902b2 0x2cfc1c588090a66 0x3408187dd128e))) (q (q (w 0x15e6be8b54801b 0x76c30681930375 0x40c0c081ff128e 0x64e52987dc82b3) (w 0x79430d837f02b2 0xba44314159919e 0x40c1c2415982b2 0x240455f8b76854f)) (q (w 0x2d4215dc2df0d22 0xaec3ee8b3f0716 0x22ac0ac82a710c6 0x17ac228860482b3) (w 0xaee22784be854f 0x6f2162c6091431 0x7d46ea41bd82e6 0x5412942e9866a))))) (q (q (q (q (w 0x1fea005c00b0022 0xf4c2b58a191766 0x258448a830f0c12 0xbf42e386390206) (w 0x56291888a8023 0x21ac11183b310a9 0xc0657889788207 0x15ca183c03903bd)) (q (w 0x752187c2fd03ae 0xc3a0eac525140a 0x202a1b5cd7d0b92 0x276c29f437b8b46) (w 0x161a1bfc5e51682 0x233c455886306a2 0x233c706886286a3 0xede28f8558870b))) (q (q (w 0x28721e1ccdd0015 0x12ba0d5c4c10356 0x2e41e1440d814a 0x2a1e1c4c10ab6) (w 0x311220bc5570a56 0x96a20cc1d30b96 0xa860e980890542 0x10762ea81d30ad9)) (q (w 0x104a211c61b0711 0x12040ff443d9ac2 0x24dc555444385fa 0x113e2328e96888f) (w 0x86610c85cd0015 0x32d4228c5330015 0x12be053800a88ef 0x4c004800f04a5)))) (q (q (q (w 0x3e2e58d3c8013 0x38dc005852f0601 0xa82009cd93194a 0x11d400542a18baa) (w 0x32a4304837f1a36 0x2a180c9690a4a 0x11d62f284a30ba6 0x364c60384a30015)) (q (w 0x11d654084748947 0x81a034c1e700d1 0x108411e44bd84f6 0x3ec56181ba8843) (w 0x5ee0bd848881f7 0x288211ac23513f1 0x122615281db0baa 0x355a1c8cd170721))) (q (q (w 0x2da41e4812d0d5a 0x15602a84bc8793 0x6fa25ecb5310c5 0x2a0dfcd35124e) (w 0x149465a865b0c62 0x13a658a86ca89bf 0x24cc25185ed0571 0x25a41bd800a8947)) (q (w 0x49463c437b8bca 0x14564fd871c824b 0xf6c20083111731 0x100603985c08623) (w 0x261200fc3df003d 0x5a414843df8b02 0x94c04580d282d3 0x126a069c3d50016)))))))) (q (q (q (q (q (q (w 0x17ec135449b87ae 0x14fe1eb84428a3f 0x152c4c2801b0a29 0x138428d86d30276) (w 0x18c450887bf1c52 0x11fc250864b09a2 0x4ee3ee869b11ae 0x172c1ac82cd06ad)) (q (w 0x11cc39e83bf04a6 0x4ec00585eb024a 0xf1c5b3879d055e 0xbf422183d70806) (w 0x307c0f58b3903ae 0x1c544a88c190fba 0x1d9c3b786ef12f6 0x233c43186250ee2))) (q (q (w 0x344223847f114e 0x12fa09dc51f0c36 0x1a114c22900b2 0x13c003c1d705fa) (w 0x13e1f784bf00b2 0x4ea02cc1a101a5 0x147c47740d38c2e 0xfe2069c0d30277)) (q (w 0x1daa1f7c43b14c6 0x34c43c41d983b2 0x63430b800904d6 0x7d421040d38c36) (w 0x2469a855f073a 0x11fc069861b03eb 0xa9a069c423088e 0x195c31983d305fa)))) (q (q (q (w 0x130423f81d50bd6 0xcd418042a78012 0x111c06982a70012 0xa9e20f870481a7) (w 0xc06311822d01a5 0x30ea20fc6230459 0x1984358806919ca 0x9c1e787030e16)) (q (w 0x4dc18880c9049e 0x1dc4233869b0d8a 0x36e44678bc30ad2 0x9ac44b80771032) (w 0x111c23f848d0b42 0x186c180800901a6 0xb7c006815880d3 0x1dc434d8447091a))) (q (q (w 0x34c32586e51b72 0x1b946d7800900d2 0x185c004861b00d2 0xf1c127400d8276) (w 0x34c30d82ff1426 0xf6c260847f140a 0x24223800d1c9e 0x2c1b58446801b)) (q (w 0x186c00685350a5e 0x2f0c06e805680d3 0x342978535088e 0x3340a0400d80d2) (w 0x30a034c18b0312 0x30e0d08a33095e 0x28cc06184730015 0x27bc21a40d3855e))))) (q (q (q (q (w 0x3464005413b8b72 0x36a40ca853702de 0x26ec1a98393014a 0x2457281a1024e) (w 0x86c29b8e448283 0x6840938473014e 0x17c420941598012 0x258a0b7c50308ce)) (q (w 0x11720c4ca9b1c92 0x254432c418b828e 0x65637c86fd0d2a 0x246c982191245) (w 0x1bfc33c8c5c8433 0xc060d080d285bf 0x97c500431180c2 0x178432a8abd0f0a))) (q (q (w 0x23821b5c3670a1a 0xc443cd43cf926e 0x1a2188ce5d0272 0x2af43c282630d56) (w 0x1a611785df0312 0x143423285dd1289 0x171c1508b06845f 0x1d5459c42638012)) (q (w 0x182420e42a18e96 0x26ec2e38647160e 0x263c005441d8012 0x181c2ff86090bde) (w 0x171c48a8ae50843 0x9ac60387648847 0x3ac36c44af8012 0xc44192831f09c3)))) (q (q (q (w 0x1f6c1d583ad1862 0x42437f869b12a2 0x1fd43c2878319ae 0x140c56c84d504ee) (w 0x9de0f5836709a2 0x26941928b450801 0x144464082d512aa 0x280c559859685ab)) (q (w 0xefc23989990a2b 0x2b9458487730bde 0x97414c82d50fb6 0x10c417e85c7083a) (w 0x9dc400842b084e 0x57431c88cd045e 0xd9c23f889311a6 0x188445484af11c2))) (q (q (w 0x15346b089d484ef 0x1434232836b0e76 0xdae1b3880109fa 0xc9418f825f09c1) (w 0xeac1d683111862 0x1bfc34d89510fb6 0x1e0c66b81090226 0x13543fa89ad0f0a)) (q (w 0xd9c268850315b2 0x2df41f6851489c3 0x14565728b090ee6 0xc544aa826505a9) (w 0x10c423385150fb6 0x9dc270836b084e 0x224c469815d0c72 0x22a425788e108fe)))))) (q (q (q (q (q (w 0x8fc6ff42778c42 0xeac3ed8d39024e 0xb5600488d31902 0xc946b08d3905f1) (w 0xcd416ac1f905aa 0x1bfc388801f119a 0x1534383874b0e8a 0x119439b873b0e1a)) (q (w 0x234c40084fd0a1a 0xc7c224401f9126 0xeac1d68c31064a 0x1e143c186ff12a2) (w 0x16217cc50315b2 0x16639282af02b2 0x1e6c501846b164d 0xbe412e8262862b))) (q (q (w 0xdb4640831d11a6 0x140c18a80590fb6 0x22a425788e109a2 0x2bc2ef844884c7) (w 0xc544a28325063e 0x234c2888c8112aa 0x4941ea8016815f 0x2b943928b090ee6)) (q (w 0x2ba224c8a908fe 0x238422487db06da 0x12ea057c8a9095e 0xc9418f844984ca) (w 0xdb46408955128a 0x233428a87db0a22 0x109c2188467015e 0x2184131801f0822)))) (q (q (q (w 0x11fc0ae863904ee 0x188445484af11c2 0x1d04492895a803f 0x2be232850d0a9a) (w 0x1bfc05782d51199 0x1cec386854d0e96 0x13f4430850d08ca 0x224c469836b1002)) (q (w 0x1be4388840884c7 0xd9c4ca83ab0af6 0x15ac01c8b2084ef 0x23a430484bf1432) (w 0x11cc4cc8a0304ee 0x171c14c85ef0c02 0x238423f88cd083a 0x1dcc5848599095e))) (q (q (w 0x784262403995ca 0x2df41f68a911406 0x2b9458487730072 0x11fc1b389c10fb6) (w 0xe62cc84af11c2 0x12fc2f7844d0c01 0x2b940938b090ee6 0x171c14c89c30fb6)) (q (w 0x12bc470847f083a 0xe443082778b32 0x7c213843108ce 0x9da01cc6211152) (w 0x184423582e1082a 0x1f6c02c8b750f36 0x7c417c835b06da 0x234c20e85c704ba))))) (q (q (q (w 0x13442cc84af11c2 0xb56107877284ef 0x98c270827710c1 0x238400f85990072) (w 0x22a40ae8639095e 0x17bc4e6401f8c42 0x27043e88ae50016 0xbe41b5842b084e)) (q (w 0x22b44528367045e 0x34442a82190592 0xbcc4f0825d0532 0x57431c82f71c9a) (w 0x7e004801f0c42 0xe64a083830df9 0x18242fc830b0c89 0xe8c17e82e1077e))) (w 0x173423c82af041e 0x2c242988537062a 0x238473887db09fe 0x131c7bd095e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,207993875794555023565875363844),(3,792724803009544232),(4,163),(5,14631420108),(6,17114521721),(7,8560244125484031705220),(8,139103322144808),(9,9408979006507378294941),(10,123709555400911),(11,80273342496888),(12,4686031507602916499503),(13,1950091625946628101),(14,18790662149),(15,5131981991395531406129042106523688),(16,10331401704357599756293),(17,15384854802590412783621),(18,51510160965147787008143367013698682896),(20,1042376948950021310359271768105),(21,4219253760957356236317245979197585),(22,139649050722388),(23,1013429227465842808),(24,1116958681909854248),(25,14228693133),(26,986407080079646870),(27,138552693170260),(28,2576128492270977033099031494238228),(29,59243416400319521383055493),(31,11806461199907992092717),(33,140202430881951),(34,18790801415),(35,212947147625596995554257289220),(36,68177841971287),(37,129659876868988179732037639),(38,7674638256168252833927),(39,549710364954077981220312350760),(42,126455045546025),(43,981902930562629780),(44,539806844750367307727948095528),(45,896320791733747847),(49,3568500365629886830938179358595844207177515012),(50,5679374296809210752665832963604521),(52,1728750012462785400515650242660890895220494952491670298652),(53,314473343895708086632830132253),(54,270245117452124165),(56,292768063391186961),(60,79723788034088),(61,79723788017704),(62,75325540171817),(63,9664798761),(64,139104931455017),(65,1117019709234667573),(67,1117019715543171125),(70,74959230527717939220103176),(71,631424381738399249070123696136),(72,59488125375526724659727941389310025767),(73,123159798808672),(75,16979255381),(76,9335115477817384149044),(79,8486475169637701173382),(81,71938096854073946101915783),(84,423386198426705940),(87,69825901371471),(88,138555109081141),(89,127007888285736),(90,1121518367436087458),(91,36889930966756450204000665196936855672),(92,1013430327111753888),(93,66527366406199),(94,16711606324),(96,1000349247404609903721594560550),(97,65894131807252909323853960),(101,1139534413735321653),(103,7821959967042527748137),(104,1491011),(105,65892360843259539224592424),(106,139102516093015),(107,139103322161238),(108,7932964730244871258176),(109,63476640706440619675851502282241908741),(113,6752219967892903854110),(116,139103723774005),(118,299613528476544798892258222109),(120,515044718680813022298518986804),(121,1013428127953821748),(122,4685968444013859799102),(124,117107988783156),(125,6936777500419930759220),(127,11807303351597028188189),(128,117107988668468),(129,1139534415010627648),(140,123708950962321),(141,212945636025492529259076435972),(142,9150409306713055330424),(143,117108525670452),(146,8191322758109539328135),(154,515041394060900507483999805585),(157,1720444883825246273),(160,76472491041857935965921425),(162,1720444883556638767),(165,1135023664799686749),(167,1441221704109449264),(168,8080642276071874658451),(170,113945944449108413187104799),(171,292768064666525718),(172,7933032297433958424721),(173,3579082729298824781846),(175,1265568123831263254),(176,563003285842878534),(178,10478448742390829391884),(180,549702807285880774247899521077),(182,1035951067718557792),(183,435582533303409925842277213865927355310121),(185,129756265242800),(186,16979828788),(187,8080394567646874599564),(189,801735851965055028),(190,14352044306644888641580),(196,4259615213976105121872004117032728697103548447),(197,62568921770066171340759190),(198,12952436776),(199,1265580220942393389),(200,118211795386501),(201,9297870650064150798374),(202,11843287130214052151327),(203,1139528361589792823),(205,12013690932),(213,1013428127954116767),(220,2576128490155799620174094440783916),(221,846774597487591476),(222,71334556403085101264928918),(223,1148544911391768617),(224,123709958062285),(225,124257967702056),(226,120410953179295),(228,8052730667180552387098781711409181),(229,37782769078483210838540293),(231,6004316231099708681039842809798660),(232,53171655395067583412431608611286155295),(233,11611185192),(234,77077507516135194125549774),(235,11073388584),(236,7859020120265487065128),(237,11611185204),(238,11074052148),(239,774709854475821097),(245,6912663559),(246,10847144907794660253702),(247,103372308125947652242915359),(248,100617059360808),(249,96218475716648),(250,1148544912665772072),(251,100616522227752),(252,127005875298344),(253,1139537713949221070),(255,1148536114023514271),(256,1044962122311000199),(257,9150598493086072537208),(258,819750800901324841),(259,1035923583015108649),(260,1139528365683712054),(261,1035927981531652230),(262,105565330513961),(263,127008224485581),(264,468427693399597064),(265,193520556802065),(268,17114833111),(269,7674624745370176069774),(270,11208532008),(271,1148557006153949346),(272,12282388532),(273,139103321989175),(274,11074084904),(275,7084401006900166230069),(276,69521425950599287017889927),(277,65894316418834676239802513),(278,136352328237097),(279,572013784035090494),(280,307041168527758110209454997532),(282,1017933926738911284),(283,257520847131534709076592336913),(284,842263300809064500),(285,391848905870377015),(286,102266259734690),(289,139100906020916),(292,3579082717203525869585),(293,1044949475578585250),(294,76470978287233507569860753),(295,66525151658025),(296,136904365940932),(297,9798992004),(299,1139508573870653492),(300,136351656091689),(304,1139547609150824500),(305,2821381864778701026338948365659333535969222696),(307,562985691509088278),(308,1052357243690982083009507156015),(309,140204712902818),(311,614087780985317719877992235142),(312,12953509940),(314,139101174349986),(316,945824577319774273845028257808),(319,1017926228882333748),(320,8818507533770757832839),(324,14610298719827592028177),(327,262463238002884740210099412996),(328,85771907293237),(330,38387859362269053476855837),(332,11879702568),(333,193520556695583),(334,12618036865011936583719),(336,1945612220541706319),(337,11879686184),(338,139100905775156),(339,313096668005384472718237000841203834658961),(341,1139541561568764080),(342,12953460776),(343,11879456808),(345,4685936918815998222391),(346,139100905906228),(347,851275997957562420),(348,1139514621251829812),(349,7933045822529713258646),(350,968374535534575763),(351,3468379737512246435871),(352,968391031027638324),(353,154488296628246),(354,139105067139236),(355,1860056472474886199),(356,116556286443604),(357,972894631594532916),(358,968361341596360756),(359,490934144717930540),(360,77077212206070737614905396),(362,9150625511934923489400),(367,1950094376336465940),(368,8707908162163903733966),(372,127008761045032),(373,869298640253255708),(374,8301904114219379490868),(375,1116998818513469480),(377,16711606312),(378,4021795574921199894572),(379,16712015912),(381,16711688232),(382,1908776),(383,7859209280796557885492),(384,8043496574799511093288),(385,117112082309172),(387,887303695665373225),(389,864795044049289269),(390,9298023808193461977243),(391,129755525840936),(392,693321383444125635750173933588),(393,572010484359159839),(394,614083247107314462392394195038),(395,51682885156884),(396,77075441242078467832651828),(397,106115556941876),(409,1585336894333083677),(410,15638257704),(411,1585335794821455903),(412,76473265890690621108625570),(413,9408807868623033196694),(414,53174799220554466331840345984330776582),(415,980554901272097694702830632989),(416,9335115467921175380020),(417,139099899183156),(418,1139477233359724596),(419,64987585093054619192033310),(421,446468079780823724670510323153420084068368),(422,702644564997996597),(423,1044930232446943272),(424,623991300856698710285013557284),(426,127558516842548),(428,959370085729984564),(437,11602052036812193162290271924571325034913914593308),(440,1720444883153936415),(441,99143871166979901547937796),(442,127007821660224),(443,7932924208295196221575),(444,435582533303392589543607963695422059651101),(445,140203236532430),(446,869299742987010207),(447,9408970008657193992354),(448,1769950940997263366),(449,1062190941012775669417600327700),(450,9298194941127789568041),(451,16980123700),(452,12281348136),(455,1148522920622260386),(456,7139717697535322519705594347487263),(458,1135012671898640540),(460,1148555357825917087),(461,113950667383118513629225015),(462,15503564852),(463,6653432568694733706463067963981828),(464,9335052420825128099997),(466,1148544913673674942),(468,1387247786604797972),(472,153935184896017),(473,139103321989303),(475,1148541614736146592),(476,999919527893885082),(478,188022797295683),(479,1071986467646341160),(480,117112150016204),(481,123709488275616),(482,8053940326),(484,6003850754158371204284777993789461),(487,139104864944248),(489,102266460979240),(490,118211795460229),(492,8302039252440206442526),(494,139104932626620),(495,67133275152251083079786674996017242141),(497,9261089779952412516502),(499,527425932572828993108897931316),(501,9298113876332685008950),(503,69521425910060841983803551),(505,116556622135398),(506,126458200178887),(507,127557107581092),(508,126457663250566),(509,589328980125787105439928926342),(510,247718871702863880),(511,1787965338030366724),(512,19949084011750379718066185),(513,127557644689572),(518,8486254462465070981161),(521,15053020595190753755202),(523,8302039254647149166751),(524,15503564840),(525,1148555359033942175),(526,1139538260751786024),(527,105565331071017),(528,9261328502072234344623),(529,76473118348246185185370269),(530,9150454321264556572695),(533,2515281262251981731508037960089628),(538,7181353014),(539,1139535514053419196),(540,8322211925),(541,15436669071),(542,2150158270771006118245676865724462),(543,15237479035874883067945),(544,614073271440214840638880809057),(545,77076953983178903071916072),(546,1148541614534811808),(547,17114497145),(548,4095636594410358448172),(551,1585320401323024415),(552,1148531168368902303),(553,15089999660526313381934),(556,21103644608692004916113431088352010269),(557,1013431975707664541),(558,7637807818416556556438),(559,77076954032733892203765910),(564,1139528367697559616),(566,262472305868950137102397882384),(568,7822239228153448603702),(570,9408911461862038233264),(571,1148541613729366175),(574,1121513418962534548),(576,127556503576628),(579,116560447348790),(580,9334845229949743407156),(581,138552827101237),(583,51682885214227),(584,9408956494009484279928),(585,1540284404982276118),(587,136903627808964),(589,1130522268021194885),(591,140204376555640),(593,1148557007630123060),(594,9187433417936868925471),(595,138555109834836),(597,12618144956902162350135),(598,139104932773974),(599,1148557009845149816),(601,25233924199),(602,1396185707164516383),(603,980554900497293909560847351874),(604,1139523418821107852),(606,9408974489709651083294),(612,64381166666242057993084980),(613,136353804877944),(617,1463717712080592900),(619,1139547059529613432),(620,76166901860644766840438814),(622,108313439338637),(623,1148541614467678398),(625,123314344747336099095494722),(628,5679337158002905117586178705793055),(637,468418346409426952),(642,1010191112170186327141122588703),(665,140202430939295),(669,314473343895676561434767335453),(671,631414407657390872476697133096),(672,1116993320955412532),(675,1585336894333091919),(680,138555109834872),(682,123627313031446087346757661),(683,1013430327178428575),(689,436900847075794964),(706,16710533160),(707,463901000940683284),(708,139654889193525),(709,2576128492272046993798201755557932),(710,136353669906485),(711,3456759796463128546016421143246086678668951556),(713,11806479192864413949969),(722,9408843900169972523205),(724,1148544912935362722),(725,136353669947512),(726,120411020501140),(729,9371914350785645805694),(733,572017632728588375),(734,3579091739246523285552),(735,3837215535395447840806),(738,200118431744044),(743,16980123821),(744,936861435589664925),(747,93700532715274969096577079),(748,76472860089345895058841686),(753,136353804877910),(761,57429880105955486069825671),(763,1139514613868953628),(764,1144045712428351662),(795,3514711),(801,467994533489602041545992814728),(809,16643711061),(816,1751936540138848260),(818,16644735101),(820,129757942939685),(822,1823994134176776196),(823,1842008532686258180),(824,7139717697535322645810782765695020),(825,188574767759422),(826,3837386685926659776550),(827,572010484829003831),(830,1769972931565568044),(835,3481873),(836,3547409),(838,1148538315932352583),(842,3449113),(844,3514649),(845,3547417),(846,3318043),(847,3350811),(849,3416349),(851,3547421),(852,67705675501939923347800119),(853,3547423),(856,3350821),(860,193520556818511),(864,3481897),(866,3547433),(867,14352044320389790793794),(869,1783483730447679532),(871,1819512527466643500),(873,14942340130748496445506),(874,712789),(875,1333132013376708644),(878,572010485164728375),(879,270245117116448776),(880,3449141),(883,1337638912679927846),(884,1400689310483095607),(887,3547447),(895,3547457),(898,8191322758108935544991),(900,3318085),(902,3318109),(904,3449161),(905,3481929),(906,3514697),(910,14610298737421724516418),(914,959367336615452819),(915,8301967182756440096913),(917,76775497453693314849685697),(918,227055460081734),(920,140202833731744),(921,423386198426705958),(931,4612122911576070422557),(934,1724939137402593367),(935,139101174374562),(945,1013430327178879111),(946,9408956492909435781240),(953,1117012568181407864),(954,1860034479222349855),(955,3416445),(958,139101174472756),(963,869283249304879120),(964,1585335794821365789),(966,1477237308465381417),(975,8523409190731657134287),(977,1441221704109490207),(978,38387453524891682856165417),(980,549700692145365843257385468049),(984,9408956492908697215096),(993,38552297669042826323946995117030670391),(1008,53332153065494),(1010,1333122118241820708),(1011,8302007728900404772999),(1014,75564874335441879613825181),(1018,572008833883758614),(1023,102266460979345),(1024,2515281262251981731506388558430236),(1028,9408807857625500999837),(1034,16711868629),(1036,15503646772),(1040,138552828133500),(1046,47833453608968),(1050,16711688244),(1051,138552828133429),(1053,1139516819469754525),(1055,123159530176565),(1056,69825498374175),(1058,116560447381558),(1059,292766964349476884),(1060,138552828133461),(1061,138555177050236),(1065,572004986129932319),(1076,544992733879058492),(1082,2150098845719447346883893393530886),(1087,9335178503470135394356),(1095,572004986129735688),(1096,6308945927),(1098,1116972980930379896),(1102,71939646596699983966560264),(1107,1135033558257049705),(1114,37782769078483210838769672),(1130,1842126184927215671),(1132,1720444884026400827),(1134,1720480069539602523),(1138,1441187618913443871),(1141,2892057),(1142,123159530381408),(1144,423386198426435592),(1145,436896997308620808),(1146,1540300898059345975),(1147,1540284404713701407),(1149,3383639),(1150,2810185),(1152,3383607),(1153,2547993),(1154,34088551628817),(1156,572003885611655199),(1157,1139537163924217958),(1160,122113314269300151913193513),(1162,2072826),(1163,2072795),(1164,3800421130839018364975),(1165,51682885312534),(1167,138003206545556),(1168,423386197285658653),(1170,3383679),(1171,17114652807),(1172,572010484828979255),(1173,116561118470208),(1174,1035927977974374454),(1175,130306355986516),(1176,9297884160865784561694),(1177,17114833084),(1178,9150310206077084893214),(1179,2089213),(1180,105561572999232),(1181,7896071240446439505981),(1182,1441187618913329169),(1184,1441221704109490231),(1185,138555176222816),(1186,4685968444013859700798),(1188,1148555358362935455),(1190,436900847076171846),(1191,423386197285642262),(1192,3514721),(1193,2892097),(1194,4685909887870908629023),(1195,4685896367174139985942),(1197,1720444883556900943),(1199,1400655222267109407),(1200,2072764),(1201,262470492037476332793191841836),(1203,138552693194805),(1205,74961702787801061480702072),(1206,140204712902846),(1207,1333122667527872548),(1209,3416373),(1210,16980222140),(1211,414377899525832712),(1212,1148539963052490914),(1213,3383655),(1214,139104194724048),(1215,154487222747158),(1216,136904768757973),(1218,14905446628856040898589),(1219,227055460081686),(1221,4464580475937112907807),(1222,2150098845719447346883892655210500),(1223,127558517137613),(1224,1441220604597739537),(1225,1396185707835744294),(1227,12987985065750416695304),(1229,1035913684323213340),(1231,138555175993397),(1232,153934379589637),(1233,1441221704109391903),(1234,3837359668177857445896),(1235,3837359667078345834504),(1236,3837359668177857462280),(1238,572008833883758630),(1239,292764214899236872),(1242,1540300898059345987),(1243,138553900974133),(1244,279253416017051656),(1245,1139514621251829917),(1246,123709488275652),(1249,572010484359241759),(1250,1004420928699408543),(1251,123709488275589),(1253,436900846270488598),(1257,572010482681298975),(1259,3579091739246523301948),(1261,130857454665901),(1263,14462598659850004193286),(1264,136904768676053),(1265,139654889898110),(1266,116561117970485),(1267,193520556744781),(1269,3837359668177857462313),(1270,153934379532305),(1271,1720444884026400823),(1273,14943123743886230568966),(1274,4685936901222000156713),(1275,153935319130120),(1279,1071986469256175665),(1281,136349106503689),(1282,9408852906269715611783),(1283,3837359667078345818120),(1284,572017630178148407),(1286,436895897662758920),(1288,1148538315798208669),(1291,5152323844186031364923433679986828),(1292,139103792021668),(1295,468418346409443336),(1297,153935319212039),(1298,9150598493085333971064),(1299,136351656353846),(1301,53332488126481),(1302,436899746758688776),(1303,139103792021677),(1305,7563957791726800871560),(1307,2629913),(1308,1396151622304055327),(1309,391848905736118303),(1310,1121523865598214356),(1314,100066162040855),(1316,153935184994309),(1318,1044959372659425413),(1319,136903627808916),(1320,292766964349321224),(1322,4685909894466367643668),(1324,8781695141208057888974),(1326,1441220604597764125),(1327,138551350526005),(1328,3579091736498750930966),(1331,117112082432133),(1332,118761551274117),(1335,1477237857751433257),(1337,118761551274131),(1338,69824827285535),(1339,139652204838965),(1340,116560446799925),(1341,8080520668986331078804),(1342,124258908332187),(1343,262463238002875734110222065670),(1345,1333122667527872550),(1346,1540300898461999135),(1348,7674633752569565028488),(1349,7711175923657333063702),(1353,1013430327178879174),(1354,9150553435095270719608),(1356,8338811121962176454804),(1358,572008834085126175),(1359,1013431976446255264),(1363,1013431976379195542),(1365,16913170553),(1366,16980590780),(1367,1842020080779714564),(1370,15503769766),(1371,12101532540045590077457),(1373,572004985794388009),(1375,9408974452871380934695),(1378,1148544911525945506),(1380,1148539963522252962),(1381,9298194926832661831741),(1382,138004548583588),(1383,154489907322959),(1384,9408839372378203242655),(1385,1010196854899879905402200621122),(1387,1787965339640979460),(1388,1720444883154198590),(1393,130870057179807956064346120),(1394,1139531116677685405),(1398,572010485097603134),(1399,170428463505427),(1402,1585336894333083733),(1403,572010485164548127),(1404,869299739899117598),(1408,16980082875),(1411,9335115446478148223133),(1412,9150589481488032718968),(1413,1860056471602651191),(1418,14647975849154721423391),(1419,18790817814),(1424,9150553421901131186296),(1425,210015244132399),(1432,9408979000460064317536),(1435,1477288986652753928),(1439,9298163434072474353694),(1441,1333122667058085924),(1442,3468280650071825096723),(1444,210015244607582),(1450,118211795779732),(1453,1720568580225638479),(1454,1441221708136063035),(1455,207993875794555024665588318212),(1457,18790817812),(1458,1441220604597854239),(1459,1477237858892283921),(1461,118211795386437),(1463,8120721449),(1466,7932955736241568268447),(1468,1121512867729408064),(1471,139104932757692),(1473,76471568700152851159310493),(1474,23689609224),(1475,14905446628855839596585),(1476,1013429777355940046),(1478,981902380337037398),(1479,31434469665959508711882760),(1481,9150287690829337731133),(1483,238048629997628),(1484,999917329072046230),(1488,292768064666238984),(1491,227053312335894),(1494,218257487446025),(1496,507587455961990950708201242668),(1497,1139538264174731440),(1498,869299194304913553),(1499,210022760964190),(1505,8120508436),(1509,194070715285591),(1511,122408425186410819356295234),(1512,119688342092277903713206338),(1513,9408979010354259681437),(1514,8228216247351033626654),(1519,8228216242957416915008),(1522,1585335794821480477),(1523,515044718533180521813973803150),(1526,140204712779935),(1527,436900846270316552),(1530,74961702832837057754407032),(1532,130855843791021),(1538,7564011834922329342097),(1539,17114833101),(1541,7674633752569565028492),(1542,140204511191199),(1543,140201625657503),(1545,4685968444011913281567),(1548,170428664832031),(1553,1612345848116158543),(1554,7674638256168252850309),(1557,7010587004609718640775),(1559,213312571277356),(1560,193520556818449),(1563,227056064118871),(1568,1139538263033618577),(1570,15839584420),(1576,140204712665245),(1580,123709488275604),(1583,563003285842878486),(1585,188022327394359),(1587,10000212009),(1591,5131999333438738360508656397762705),(1592,8523395679382683246727),(1593,14227628085),(1594,436895897662857245),(1595,118761551708293),(1597,436896997912526856),(1598,463924093771915295),(1600,572010483352567839),(1601,2040024),(1602,16711950551),(1604,423386198426435604),(1608,999917878962176135),(1610,140202632143007),(1615,188023401275411),(1616,123709957578897),(1619,68009715161149554038136982),(1620,140204511650014),(1624,1396185707835744278),(1626,140202833731774),(1627,1396185709312221239),(1629,153934379515921),(1630,9335016377178527531072),(1632,16980123805),(1637,140201625632927),(1639,1139538262832316561),(1642,118761685950597),(1644,136904768757975),(1645,140204712517791),(1646,123709555318944),(1648,18790662161),(1652,1144031963700273247),(1654,96723437632118461076832287),(1656,4686017987456105152567),(1659,124808865546388),(1661,193520556818509),(1662,118761551667348),(1664,1010265461440143036158426333250),(1666,113949449821436902342524936),(1667,140203236442318),(1671,136904231796948),(1673,436900846270488596),(1674,262470492037476332790507159556),(1675,193522435891277),(1678,116558701961237),(1683,1648378493358686257),(1685,292766964819157014),(1686,32039855016569794759639046),(1689,7932987261437885997188),(1691,1071984270166999175),(1692,14905541226988472623148),(1695,1148557008301383839),(1696,123709957595281),(1697,89464975227449398050234376),(1698,123625283092460845251313668),(1700,869283249305419806),(1703,116561924366485),(1704,1071984270166999111),(1706,20771337592410081520240230993746149422),(1707,732948758678933967724783665156),(1708,1022421581300023446),(1709,423386199433322527),(1713,2535563670948496279326200072478766),(1718,9371765713852779126825),(1719,17114652870),(1720,1441221704109482013),(1722,571992890830938134),(1724,1008906928287907892),(1726,119861063303365),(1727,15839584452),(1731,14905446628856175190060),(1732,9408843892471176093750),(1734,9408875428115404546150),(1741,1148522919883980959),(1742,14905446628856040955950),(1744,15503909071),(1748,549710363957796167558068674705),(1750,860288145685758111),(1751,1135013217291386932),(1753,391848905400377364),(1756,25233924137),(1758,1842018981268070406),(1764,1116978477548609557),(1765,1139528367697477686),(1767,67103020796430335752716433),(1771,9150598490336890331256),(1776,153937466695711),(1778,4685864843627626487816),(1779,58488607943028570417822764366278213636),(1781,138550679609398),(1783,1148531715977003167),(1784,138553498271829),(1786,62871669679760696973426833),(1787,47832917008404),(1788,1441187617906696221),(1791,574474000446782233771974582422),(1792,16711950549),(1796,1139548156356477085),(1798,56630687752233),(1799,1139547607807819828),(1804,2150158270771006118245676664365097),(1807,1148545462288375953),(1808,1139528366354800704),(1810,981903480318476494),(1811,122113314174702019078856733),(1812,193520556679197),(1814,1441221704109383721),(1815,1860056472005386327),(1817,129757942767783),(1819,9408978992213727133853),(1820,77078356169938776976777336),(1822,139104060399804),(1823,4685909894467978453023),(1826,549700692145365843807275499662),(1827,20605184110272661131733090320148119556),(1829,433311053604868139712348897324),(1830,139099899183261),(1831,1013431976379195590),(1833,154485075001366),(1834,572008834085142588),(1836,129757943038001),(1838,18790645777),(1840,1842008535035191302),(1842,1035933475532513344),(1843,1144040757646008425),(1846,1585336894333091871),(1848,4685909879623765975069),(1853,3837359668177185939464),(1854,64078898182713123105415228),(1855,1540300898462031959),(1856,463918593931976726),(1861,16980435108),(1864,13209345994635333984324),(1866,126457864577158),(1869,1720444884026351671),(1870,1148541614467752086),(1872,9408807852129016660127),(1873,1013431976379195415),(1885,138555109081173),(1887,292766964349476886),(1889,9372080965826292457557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614025 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc15181b71c89 0x171c1df42778012 0xfe474a84570547 0x39c43ed88610e0a) (w 0x89c32342f98f7a 0x15c1a7862d038a 0x7dc02982fd0b8e 0x9dc17c8291024a)) (q (w 0x1c1409385430876 0xe8c073803910c2 0x11fc4698893064e 0x12bc4708e710fb6) (w 0x10646ff41c58f7a 0x71419a81f783f2 0xe44308263024e 0xc9c44988d301ce))) (q (q (w 0x12bc4708e710fb6 0x34aa0fcc0090f7a 0x22a2113c327021e 0x8745ba41f983f2) (w 0xb840e986111b5a 0x14c429b85cd0806 0x74e00485991612 0x49c0e981f70389)) (q (w 0x234c073803910c2 0x1f6c2cc83271126 0x1ef425788e11ce2 0x13bc45481f90012) (w 0x22b20e2c01f0f7a 0xc9c68e82190072 0x11c431087b3114a 0x71400f82f301a2)))) (q (q (q (w 0x7de17b862883a7 0x31dc1a68291013d 0x27e23f84c3149e 0x7c0e2800103a6) (w 0x259a0e2c0b1003f 0x27844b341d38c3e 0x7c0e2861f05ee 0x7166d082d4803f)) (q (w 0x46c01e8191002d 0x2c5c09c80dd01c2 0x224c25086951492 0x2e1c4aa401780ee) (w 0x200427e84650e1a 0x2514224895483f3 0x8761b6841108ce 0x7e426881c51199))) (q (q (w 0x3204192831f043a 0x2384246889311a6 0x187c46f84ff095e 0x5c3a24263803e) (w 0x218423287250a9a 0x224c469836b1002 0x12bc47087bd091a 0x1f6c00f861f11be)) (q (w 0x1f6c57281c484ef 0x23343de82630523 0x237a131c61f11be 0x98c16ac61f04d6) (w 0x13440e242638012 0xc9418f821d03f2 0x98c47085111902 0x123444988d30c3e))))) (q (q (q (q (w 0x9aa10ec01f119a 0x87414842638012 0x1ef430f88df119a 0x10ac21889a4843b) (w 0x1a6c19e41f983f2 0x43408382918dfe 0x135456c89570f0a 0xdb418f822f03f2)) (q (w 0x7e62cf80771902 0x2c2404589c50971 0x238418a81f90fb6 0x224c46984ff095e) (w 0x1ef430f88df091a 0xb8610e801f0b3e 0x7e217cc00905a9 0x14c03e41f98a22))) (q (q (w 0x11cc2f780c308c2 0x15c0c8829f015a 0x14e0048ae5049a 0x2840b4892511b9) (w 0x4e459082530d22 0x2b606e80fd01ee 0x2b4689846704ed 0x237c18a805301ba)) (q (w 0x1f6c2cf80770f7a 0xb8417c88e103f2 0x234c449848d043a 0x1e6a056c01f0c3e) (w 0x4e406e823700a6 0x10c453787170d36 0x140c2a2850d1002 0x23840fc87db015a)))) (q (q (q (w 0x1dc2cf82e105f2 0x237c44988d3003e 0x8743de848d0c3e 0x1b7c0e38e8a80a7) (w 0x2b6073832700ee 0x1bf447082a106f1 0x4e434c869b095e 0x224c46980770b3e)) (q (w 0xc9c07380ad119a 0x7c02984f309ce 0x14e2c6861f11be 0x182450c83070ad5) (w 0x2b62d785c7122a 0x1ee407bce4d0466 0x233c40a82c909de 0x14c000861f003e))) (q (q (w 0x404f41698012 0x22ac10c88ac843b 0x7e43ee4237902a 0x22ac05a8497138a) (w 0x7e6004889711ae 0xc7473e812707c5 0x2dfc2d789151c66 0x39341068815125e)) (q (w 0x5a411b815d03f2 0xe8c00f861f00a6 0x28bc11e401f8012 0x245418586090c5e) (w 0x2410e8b7f0b5e 0x5a404f88aa82d3 0x7c04fc3a30002 0x7e31080530c3e)))))) (q (q (q (q (q (w 0x2282029c00901ed 0x14c17b89e119b2 0x188400f899f003e 0x32ec51b893c81ef) (w 0x302c2fc85fc82d3 0x68423c808b0b92 0x14c41538da883f3 0x87600481a1090a)) (q (w 0x3dc310861f013d 0x25840b883c2813f 0x7c46188a918b2 0x3de04f80b1013e) (w 0x5c61d68a3716c5 0x694398845b0015 0x3de31080f6846f 0x149c4708a9d0fb5))) (q (q (w 0x1ef419384ff0a4a 0x230c260858c84ef 0x2a153c09f003e 0x560e08917002a) (w 0x3dc13b82a70162 0x7e04f801f1186 0x27e43784ed10f1 0x19043038609131d)) (q (w 0x24243e68bdf0b9a 0xbdc14c82f3109e 0x1eb47268233015a 0x24437886b09de) (w 0x7062e780ac81ef 0x3dc040c08105f5 0x3de64184c3003e 0x2b8a04fc09f10d5)))) (q (q (q (w 0x1d2c0758ad70512 0x118c6188bef1396 0x17240fc872b0f2a 0x14c429b836f0016) (w 0x21040f287d1135a 0x42d782f107d6 0x22940a584ff0c96 0xb242cf807710fa)) (q (w 0x19a41a841f98986 0x2c2e4872b0866 0x24243ee85310a6e 0x13b42d782f107d6) (w 0x130c325800103f2 0x130c07b809f107e 0x27c17d801f1906 0x7c64184c301ee))) (q (q (w 0x24542e3842081ef 0x242421187cc83f3 0xbdc14c82f3109e 0x1eb47268233015a) (w 0x24437886b09de 0x3dc05a801f0102 0x3dc05a81d30012 0x13b445140818012)) (q (w 0x70443d40f7919e 0x21ea13bc01f0432 0x7c13b821905f6 0x125c29785a484ef) (w 0x2443d809f016a 0x2d676188ac813f 0x64a144c4a5068d 0x794404828909da))))) (q (q (q (q (w 0x3dc0a582f107d6 0x205400480b50002 0x7c13b809f05f6 0x130c049409f8102) (w 0x182c1f784be8127 0x252429c838b08be 0x41408787d51a92 0x21640f2807707fa)) (q (w 0x3bc00088bd05e2 0x228427b87b705f6 0x231c10c89430126 0x7c040809f10de) (w 0x7c66088768103 0x5cc15d83388127 0x18b41eb8d7d1a66 0x171c3a789150752))) (q (q (w 0x25cc004847f12c2 0x21dc03b81390d26 0x24c3de80e7003e 0x24e04082590102) (w 0x7e204fc3130fb5 0x245417e80b58c5a 0x3de0048275055a 0x204049801f10ee)) (q (w 0x20405880810b1a 0x2eb456b81368103 0x1e6c5018e7a8127 0x88c1d988608297) (w 0x14742918b8882e7 0x21dc0b980b08327 0x3214040801f04eb 0x1bc506401f8102)))) (q (q (q (w 0x3dc0584081879a 0x280c2358a2c84ef 0x14e416a42898f36 0xe43ed88e1054f) (w 0xc9c44988d3044e 0x243de80e710ee 0x152c714858a844f 0x1bf43a580ff0756)) (q (w 0x1a4c34c869b12e6 0xd8413c42ad864e 0x1bdc07f83ab075e 0x1a9435189250dc2) (w 0x46c06681630d42 0x4cc09c804100de 0x28ac1938e71055a 0x13fc13540cd81ce))) (q (q (w 0x187c3a588df0a96 0x9ae004801f0d36 0x9e600482a70fb5 0x152c714844f0a09) (w 0xb7c14783aa854f 0x19bc153874b0dfe 0x1040378279020e 0x238413581330272)) (q (w 0x234c00f84a1019a 0x21dc07383271126 0x230c13b87bd044e 0x97c233843c8083) (w 0xeac0a7854f0a8e 0x1bf43a5899315b2 0x1a6434d8901124a 0x153a066c3670d22))))))) (q (q (q (q (q (q (w 0x1bf45e8895108ce 0x55c1d589d715ae 0x392c126422786ce 0x151c3cd850308ce) (w 0x234c109854b0a9e 0x163a12fc0091126 0x32c44c98b230226 0x1bfc3778925029e)) (q (w 0xc7c12f874b0e82 0x3ac0708227064a 0x237c572831101ba 0x38fc3ed80cd0c3e) (w 0x9e644988d3003e 0xa3e47084af0161 0x9e6461887704f2 0x100202ccae500b1))) (q (q (w 0x4cc09c8265020e 0x1d2c37f869b075a 0x1444736832501ea 0x2c2083cc8106da) (w 0xa2408387db00b2 0x1022153c893003e 0x1a6c3888ce1008e 0x84c235874b0e8a)) (q (w 0x60402c879b1406 0x16643088930942 0x100436583ff026d 0x1bfc34d89a304ca) (w 0xc9418f80f50e96 0x32041b685111cda 0x2c45b5805881eb 0x3ac07080f50fb6)))) (q (q (q (w 0x234c00f82a701ba 0x218446188771126 0x4c058405984f2 0x9e4430805911c2) (w 0xf1c25c40598012 0x1dcc030808b12ee 0xd40d0815901a6 0x238408387db024e)) (q (w 0x187414488df0026 0x16445484cf01de 0x230c43b8893003e 0x9dc020827910c2) (w 0x49c63740138012 0x1f6c43b81a704b2 0x238446f8e6d055a 0x1a6c135861f0e96))) (q (q (w 0x1dc2b1813909fe 0x224c469801f0512 0x2407388c30026 0x295447040418f7a) (w 0x2441d84af0fb6 0x34e68b82f480b3 0x4c02080590161 0x16643b801f1186)) (q (w 0x12bc232816f11c1 0x1bf43a588df0a9e 0x4e434c869b0c3e 0x234c00f80770ac6) (w 0x4c46180591126 0x21dc66080b080b3 0x41e5c28e6c81eb 0xc7c37e895104bd))))) (q (q (q (q (w 0x89c511833d064a 0x33644988d3019a 0x152c2a7854702dd 0x1c9400b86f90e8a) (w 0x12bc47080cd10c2 0x60444988d3003e 0x43414840178162 0xa3c73681070e96)) (q (w 0x7c03b80170fb6 0x38407a889311a6 0x10402c80dd01d6 0x2a009c0131186) (w 0x163200bc159006a 0x375c2ae40138026 0xd60d984c10172 0x1c14309805505cd))) (q (q (w 0x2411e40418876 0x166004837c80ab 0xada05cc0091375 0x241c740cd8012) (w 0x41e00482b881eb 0x2b220d3c00915a1 0x2443f41b38012 0x8f600482d08427)) (q (w 0x2c1a12cc0091589 0x2417f425f8012 0x9ae0048dac84cb 0x393213bc0090631) (w 0x243d442798012 0xa3e0048e368513 0x382210fc009043d 0x2412642a78012)))) (q (q (q (w 0xab6004883a849b 0x92a15bc0090685 0x246cd424b8012 0xaee00489788573) (w 0x4d2168c0090ffd 0x240ff41358012 0x3c600480f083ff 0xaa16ac0090b51)) (q (w 0x245e9402b8012 0xb860048dee85bf 0x202205bc009016d 0x241e942f98012) (w 0xc1e004844285ff 0x128a185c00906fd 0x2429f43118012 0x13040c980148013))) (q (q (w 0x2c4009858d002b 0xc4e020819c8027 0x96612c85e508e9 0x85a189c1270625) (w 0x5ba0f1c1e31646 0xbcc53c416f946e 0xc7e1d1820c8633 0xbec0fb84c313c9)) (q (w 0x16bc00943258026 0x2dfc1a480ac866b 0x187c31089e11156 0xc960098325066a) (w 0x4a19acc85107d 0x5045bf4339902a 0xc9419c89e48283 0x7de26181f6864b)))))) (q (q (q (q (q (w 0xd9c113806f1741 0xb4c06888a5115a 0x89c45643398c42 0xce407780eb114a) (w 0x259a19cc2d301a2 0xce418e8b7f0652 0x20fc0fb83190653 0x4e20fbcc8503ee)) (q (w 0x119403b856302de 0x1e520b7c077145a 0x3bc68e87d10282 0x504639816e8283) (w 0x2dfc18e8c810492 0x7dc1d1820d14ee 0x128440a8329086a 0x22ac077816e8283))) (q (q (w 0x5044f1861f112e 0x7dc2508329086a 0x3be40a8335102a 0x14c410e82a90511) (w 0x4c00f80ee8283 0x8640e9401f864a 0x4e009801f102a 0x7e172840d0339)) (q (w 0x1dca077c14700a9 0x33f20cece25005e 0x4c04341d3805e 0x104c7308316810f) (w 0x22da0fbc8910fc2 0x1dca106c0131912 0x14244708c0f180e 0x1ef448b80e7041a)))) (q (q (q (w 0x22dc0b982ad1186 0x3ba0b9c8770026 0x47444a845d0146 0x11cc053821b184a) (w 0xf840b980b081df 0x5ce00988b7119a 0x83620a846f12d5 0x87667088eb1861)) (q (w 0x21dc212808702e5 0xea20b9c013116e 0x25cc389878d078e 0x39c09c86930d2e) (w 0x22dc43b82ad0f7a 0x23340b980770026 0xb9623584fa82e7 0x21e04381730161))) (q (q (w 0x3452017c02f19b9 0x4fc09e842f08ca 0x13d40b181670a92 0x1bc07b88df0662) (w 0x224c073813100ce 0x142c088887711a6 0x4c45b80870fb6 0x238462880b081ef)) (q (w 0xf8404387db10a6 0xbbc43b8013116e 0x31f443b80f70f7a 0x23ec34d86a70e82) (w 0x142c46681ef0e6a 0x4c45b80870fb6 0x21e00988b70106 0x21e04382751185))))) (q (q (q (q (w 0xcfa07bcc370d21 0x3dc09c8bad1796 0x3a0408580e70a12 0x23846038e3881ef) (w 0x2184469889301ee 0x4c45b8e81022e 0x356450c40b18162 0x2ac1418281044a)) (q (w 0x474129839303e2 0x29cc17e8a69083a 0x1fb208ec86109ae 0xbfc05c862f071a) (w 0xacc430811d0532 0x1ec416f40b9916e 0x237c05c88e1180e 0x1841808a028173))) (q (q (w 0x1ef430f80b8823b 0x21c46184cd0162 0x27205cc013119a 0x13540c2818704da) (w 0x1f840ad8cfb1002 0x27628588d31126 0x27462f8cfb03ed 0xe0435587410cfe)) (q (w 0x322439a88fb00e6 0x23dc47988911ab6 0x1f6c088850b1242 0x224c46683e10172) (w 0x230c00988b711a6 0x20e00988b70106 0x10ac2098e610ac5 0xa4439a409d88ce)))) (q (q (q (w 0x26a4085809d1cfe 0x10e4284889111e2 0x1dc2cf821107c2 0x23841478932813b) (w 0x218405887bd013a 0x233463e8e0d0fb6 0x234c44988df01d2 0x230c0098087116e)) (q (w 0x8a041c61f0106 0xd8434e866d0286 0x3fc4708d390a26 0x21844b986fd1a7e) (w 0x45408586930d32 0x3a041d88ba1022e 0x234c449832701ce 0x60445b80e9119a))) (q (q (w 0x13fc6a0879b1406 0x8e04380830026 0x1ef41d0845b17e9 0x20c00984d70046) (w 0x14641e7402389fe 0x22dc46f80230fb6 0x1cb434840238026 0x17e41558a248163)) (q (w 0x4641578d411512 0x1e6c03081a908f6 0x34fc05883b10272 0x39c740811710c2) (w 0x23341f080830f7a 0x4c45b88df01d2 0xe843b940b98046 0xbf45d940ff944a)))))))) (q (q (q (q (q (q (q (w 0x9e4106829901fe 0x237c04184d70172 0x367467640b98026 0x28cc336825d0922) (w 0x1bfc65081af055e 0x280c03780e104f2 0x32243de873500c2 0x24840f7889111e2)) (q (w 0x224c05c87db0222 0xf84041808711a6 0x22dc46f80e9119a 0x4e2043c0230026) (w 0x22dc3de80e70162 0xbc07f40b18026 0x2c404681a5041a 0xf84011808700ee))) (q (q (w 0x237c07484d7119a 0x187c0418013116e 0x20e50882368047 0x2632043c393194d) (w 0x124c680408d86c2 0xfa447d874b1cc2 0x23c4348869b159e 0x28dc4f640b1826e)) (q (w 0x167c4d440b9927a 0x16405b40e987c2 0x1d423580e881ff 0x30c44a9893c80eb) (w 0x11ac14989548233 0x4f627a894c8263 0x216a007c3f7001d 0x21c209fc001022e)))) (q (q (q (w 0x12b4245415b85e2 0x1b20b1c0230026 0x12b445c406d839a 0x13c423389a682cf) (w 0x61670688d082e7 0x11f2014c0290df1 0xe5c665800b1afa 0x1cc05841878086)) (q (w 0x21bc43987910a12 0xbcc06882fb02c6 0x2c60b181170046 0x1e0c1ad8bb70505) (w 0x18dc33980a503c2 0x1424255824d0e66 0xbec43788790f5a 0xabc0b183e10046))) (q (q (w 0x6bc17d87cc835f 0xf8401188530162 0x2c607380dd02c6 0x2a20d7c2fb0045) (w 0x213c28483e10162 0x40d7886f10e2 0x2a601182f302c6 0x2a605481af1271)) (q (w 0x2a442589810205 0x188430f802305ee 0x17bc23983fa8153 0xc0400580a500f2) (w 0xabc66783a104f2 0x1f543cc84ff1286 0x3384254861f0f6e 0x4c1f08e81150a))))) (q (q (q (q (w 0x22f434c811705ee 0x1bb431b88f50002 0x8c0548163196e 0x1bb431b88f51142) (w 0x2960b180a9196e 0xd944b68d8d0fad 0xc7449940b186b6 0x234460380b10476)) (q (w 0x58c0118001119e 0xa641d081f88163 0x322413c84ff19d2 0x4c47188c70f82) (w 0x2c474083e105ee 0x8c0548163022e 0x18c45d8800a835f 0x196c2f5823f11ae))) (q (q (w 0x141c32e81b312da 0xd741b184ff0a02 0x3446fb8c8906b6 0x1aa20e6c163022e) (w 0xa9c3228cdb063a 0x7344a187b70c56 0x2c474083e1035e 0x8c0548163022e)) (q (w 0x7361628914835f 0x8c17b88e3005a 0xd6c5f6845083df 0x367451d823b0f42) (w 0x18120f8c1630f76 0x17b414c84ff1516 0x19b40f882a704c6 0xf8417b891903d6)))) (q (q (q (w 0x2a40b181171d02 0x7c6603862b0046 0x336c27f82bf0fa9 0x7c43db82a704c6) (w 0x45c74083e10c56 0x1e720f8c0a902c6 0x7de03080730602 0x23ec5d3829d05b5)) (q (w 0x7dc09b86911202 0xafa0fbc1171422 0x1efc0fb87dd0a16 0x3840f781f11286) (w 0xf8406881af01d6 0x8c05280b11d02 0x28f40548163022e 0x29601182f70026))) (q (q (w 0x292054ccdb04f1 0x2d448a40a58c3e 0x3dc3d582790532 0x442d80d105ee) (w 0x58c42c802310ba 0x118c70f82a68163 0x87453087ab0f1e 0x13fc6c48a45129e)) (q (w 0x18ac60383e104c6 0xbdc43180b110ca 0x2164011800110b6 0x29630f8163014a) (w 0x8c17b89810021 0x2942a18023133e 0x58a008c02305e6 0x246a008c0110daa)))))) (q (q (q (q (q (w 0x14240088023027e 0x70401140a582c6 0x294706884f0022 0x440118001070a) (w 0xe12052c61f02c6 0x32c42d40b18c3e 0x8c00088bd10e2 0x38340e0884e816b)) (q (w 0x440b18023016a 0x105c54f800a816b 0x32e2638cdd0aae 0x4405ac0b50161) (w 0x294011800102c6 0x24ca052c011063e 0x21c446880b1043e 0x29400880230002))) (q (q (w 0x301c1c240b182c6 0x35f412840e18002 0x187c07040eb8016 0x303c57c85330016) (w 0x38344328c7d0f96 0x8c0b18011014a 0x58c0588e0d109e 0x8c00080b50022)) (q (w 0x4418f801102c6 0x8c000815b014b 0xc9c22c816e8163 0x14c3dc40b581ce) (w 0x222446480b1016a 0x8c00081630022 0x14e0118001136e 0x22f2070c1a50195)))) (q (q (q (w 0x402980f79c02 0xbc405240538046 0xd4c056413f8046 0x171c011864902b7) (w 0x1e4462080ac82df 0x16bc4f5807508c6 0x58c1f080110b3e 0x58c2848023027e)) (q (w 0x4fc52f40ad80a6 0x380443740ad815a 0x8c056813f035f 0x27605a809c815b) (w 0xeec4da88fd0f19 0x16e43a68b48816b 0x70430f809c8383 0x2762cf8509016a))) (q (q (w 0x1e3448884290da5 0x1a5c34c87130dfa 0x167c03b8a1f026e 0x2d628b851307c2) (w 0x211c036808d1741 0x23603b80e7064e 0x16bc0b789810f6d 0x70604680230022)) (q (w 0x27405a810b022a 0x58c0088053015a 0x23c408581c0816b 0x1dc1f080b51122) (w 0x4402980ad013a 0x285c2ff40b582c6 0x8cc15485cb0112 0x8c05a899e8383))))) (q (q (q (q (w 0x4402980ad013a 0x380444240b582c6 0x380445f41ef8046 0x2b404e81ef016a) (w 0x14c0b180230022 0x20dc178846880a7 0x4c02980a50046 0x8c0ad87b2813b)) (q (w 0x42c08a808c815b 0x445bf80ad1d02 0x44518163013a 0x14c011887d114a) (w 0x18840298013106e 0xdcc6a2870a80a7 0x1a5c47d8713193e 0x39c03681390d22))) (q (q (w 0x1b61f0859f00ee 0x1f3443c80a90f59 0x1b4046c2f110f6 0x2c463e8053014a) (w 0x27601181630022 0xf1c17883dd10f1 0x4e434b87130f1a 0x1dc05281630046)) (q (w 0x39c04640a98022 0x14c04e831d0152 0x2c463e8023014a 0x8aa046c1630022) (w 0xe5c665800b08f2 0x1f343c887ad0086 0x294172813f10f6 0xf842cf807700a6)))) (q (q (q (w 0x58c008809d98fa 0x21ec0c387cc8153 0x2a4056c0dd05e2 0x2945bc805300da) (w 0x440588c7d0046 0x27405840a982c6 0xcc405681630022 0x2de4029808d0152)) (q (w 0x2c463e8023014a 0x219a046c1630022 0x27601180a505e2 0x27404682f1035d) (w 0x188401180a516f2 0x2c60389b6811b 0x2941cb8ccb0086 0x8c000805311a2))) (q (q (w 0x1ee40b789b6813b 0x1f5c088850b129e 0x40088163013a 0xc9c036409d8046) (w 0x1f040b7858880db 0x44046805300da 0x232054c163013a 0x58c008809d00da)) (q (w 0x23649b87be80db 0x13ec0ef84630ba1 0x61c20180dd01fa 0x10c6658d7d0016) (w 0x2340b787dd097a 0x1dc05282d30b5e 0x31f403680230022 0x2742cf83e10c3e))))))) (q (q (q (q (q (q (w 0x343c05481630022 0x10e2a180230026 0x160c08284ff0121 0x25ec58b83bd0afe) (w 0x1c5c387869b11f6 0x226c3e7878d072e 0xf8463e80430776 0x440b1809d0b3e)) (q (w 0x228a021c053014a 0x10c011800101ee 0x22b470088c680db 0x44470087d4811b) (w 0x98c59884ff11e2 0x4403b899f180e 0x2340b1806d07c2 0x8c05280530086))) (q (q (w 0x23469f88368123 0x8c052801300a6 0x4e02180911142 0x8e088897f1bc1) (w 0x4404880130fa2 0x460b1806d07c2 0x32d42f589db01e9 0x4631080108027)) (q (w 0x10e3ee8a7510c5 0xe0a029c60901d5 0x42036c2d301a2 0x13fc68240118c36) (w 0x242c467408d9862 0x27bc11188728123 0x16e421a88db11ae 0x29608188aa813b)))) (q (q (q (w 0xdca054c3e506e5 0x232056c12d09a6 0x34432408d88d6 0x11c20540b190ae) (w 0x83c0054047826e 0x238c00688b8816b 0x7841ed8ab481cf 0x71c1e38215049e)) (q (w 0x16842e38e8b1afe 0x36e43b886c500ee 0x1f4c00687de81d7 0x21ec006886c81ef) (w 0x2544039808c81fb 0x176c15140738ede 0xcdc68b8188811b 0x2a2081c95b0a22))) (q (q (w 0x1b2c384866d175a 0x1dbc38a859b0d9e 0x82443140a98966 0x4b629383128223) (w 0x4fe0ac814100ad 0xccc5e786b90da5 0x29f41dc41419c52 0x56e6d081fa82b3)) (q (w 0x11bc1d28013037d 0x2282009cd070b46 0x9ac5ba40a5814a 0x5be29b8dce82c7) (w 0x10d20c3ce2d09d1 0x49412941898092 0x11fc6be8191138a 0x12602488b2824b))))) (q (q (q (q (w 0x194204ec09d117d 0x1ed200cc5df0032 0x2b4a0c8c7c1001a 0x14b404141af89e2) (w 0x14a41858ca88107 0x21b20efc37b08de 0x27ba0f7c86b0daa 0x62c02a41f18af2)) (q (w 0x29c239821b04d6 0x29ec602800a8317 0x9ac2f9825283ef 0x5240bb8089010a) (w 0x33dc54c40858e4a 0x21429e8d7d0512 0x33741db800a810b 0x31144684089888a))) (q (q (w 0x5044c283788293 0x44152864682ef 0x3a6c2be8b3683f3 0x8c44c981c30802) (w 0xfc57786111646 0x249438a81bb029e 0x1dbc18e86ff0dde 0xa5443487710ece)) (q (w 0x235c44b859b0966 0x440eb80e706ce 0x826008823483f7 0xba40e18d7d00aa) (w 0x442af839d1b42 0x7ec08f87be8387 0x70c45388cf052a 0x4407388b911ae)))) (q (q (q (w 0xe8c31182d3045a 0x49c40c813e83f7 0x1abc0e7413f8022 0x26846fc81410236) (w 0x4dc064813f0f7e 0x1b144a880e30f3a 0x1cc06e86ff0d36 0x2f0c3b8876f02aa)) (q (w 0x233c1c4862500ee 0x7ec4318819114e 0x11fc07388d7112e 0x1d9a0e7c0111172) (w 0x128404884b31c5e 0x128433b81111032 0x1f0a0fdc011039e 0xbf405981f50906))) (q (q (w 0x2ce00889271ade 0x2cc2d1839b1b71 0x2446838d6f08aa 0x12842a183a30176) (w 0x7d60fd88e3039e 0x1dc127899700c9 0x1a6c38a89510712 0xf8425987710ede)) (q (w 0x44440c8091114e 0x128444b848d03ea 0x70a032c011039e 0x2a20e7c8a70b42) (w 0xc844d08bc301be 0xfc46783891646 0x20641b689a30f46 0x136437f869b124a)))))) (q (q (q (q (q (w 0x1ac3b8876710c6 0x3cc3df81cf0c4a 0x225c24688b901ce 0x4403288c511ae) (w 0x176c6a88c62807f 0xb6437686e90c6e 0xbf405d80910abe 0xfc08b83670942)) (q (w 0x77c05d809080d7 0x128403288c505fa 0x8b403588e3007e 0x1961d1862305a6) (w 0x194035c3890221 0x2ee008803f0942 0xf8409b80270159 0x1a6c03b878d1786))) (q (q (w 0x18943b787150ee2 0x24445380bb015b 0x128403281111032 0x4444b848d007e) (w 0x196008818c807f 0x4401f818d10f1 0x235c03980248177 0x78c0f286ef08fe)) (q (w 0x1f941208767124a 0x1dc436280771a86 0x6ac46240259b72 0x79425a87dd004a) (w 0x36e43b886ef10f2 0x1e1c08f81f6804b 0x1f743df82eb0f3a 0x225c420853b00e6)))) (q (q (q (w 0x446dc847f11ae 0xf0c4fb893083bf 0x233c6d081df118a 0x36e43b8869b004a) (w 0xfc43c81cf00ee 0x36bc05d80e71172 0x96008803f10f2 0x13fc6708d410f39)) (q (w 0x10c5858987118a 0x1dc43b388e30d36 0x6341c28db905aa 0x12841388863022e) (w 0x44012803f10f2 0x25041ef83ac804b 0xb5a01fc3670282 0x1bd4480892503e2))) (q (q (w 0x1140f640439282 0x25440a082d70d6e 0x166c1a289010d2a 0x1be437e899b02da) (w 0xd9c1d588690dea 0x11600882d301a2 0xf6c3818bad06e5 0x37c25f86c70e3a)) (q (w 0x3a441998e2901ca 0x254403689c501b2 0x1dbc3e6897b0e2a 0x21bc31288410ece) (w 0x17dc4398e6510e2 0x34423f848d008a 0xf1c0e1801505a6 0x97418e81f907ae))))) (q (q (q (q (w 0x1824323877d020e 0x171c18782fd1432 0x232022c01103ae 0xf6c203857f08c6) (w 0x16cc4bd8715097e 0x3dc3b3876f138a 0x524733898b0966 0xa643be804501fa)) (q (w 0xf5c323831d020e 0x28641878609078e 0x3542e382fd0386 0x44006847f03ae) (w 0x441c44045804a 0x7cc03c800680db 0x11a03cc0110532 0x1a7c5d681430036))) (q (q (w 0x38a419984130e3a 0x1a6c0aa886906c2 0x1dbc4a887150ee2 0x1e412980c7109e) (w 0x1e3c4bd87151d22 0x12cc03987670ede 0x2c43d58859125a 0x41c03680d110b6)) (q (w 0x7e4323831d0efa 0xc3c30483c707ae 0x171c17e81c31432 0x11fc0eb80d5002a) (w 0x9402281890022 0x1f4c66d88ba8037 0x25447108c19007e 0x41c37f86ef12f6)))) (q (q (q (w 0x1dc43b3876f0efa 0x166c25986470f6a 0x244304860f0596 0x3a2c50c88af099a) (w 0x75c2ec85c705fa 0x188c00d88810092 0x44169802501aa 0x6e008801b00d6)) (q (w 0x442e3809902b5 0x1161d1822c807f 0x6da023c2d30c46 0xb3413984dd017e) (w 0x3a54129807d040e 0x1c14189804100b6 0x49c23f83d7138a 0x44110816304d6))) (q (q (w 0x95c035cb550083 0x3242039c0110442 0x94c23f8495138a 0x23600880f90202) (w 0x441c382d3083d 0x150c03980e28123 0x3741d1802501d6 0x266008801b1786)) (q (w 0x37e44c28d3910d1 0x1dbc4a88b6f0282 0x18943b886ff1c5a 0x26411640b18b42) (w 0x2dbc31183a302aa 0x2440c485a10c4a 0xa05dc0250036 0x2fe008815d01b6))))))))) (q (q (q (q (q (q (q (q (w 0x2fc3d689a11bcd 0x4345aa83c7049e 0x2f0c58b80dd0192 0x1a6c5b7848d0a22) (w 0x1d9c49287710d8a 0x1684312876f12a2 0x2f0c06e8072817f 0x213c43880bf0f9a)) (q (w 0x1ce07580910a86 0xe1a05fc77d0c91 0x2ec03940d98022 0x6c04880d90312) (w 0x3b40c84073804a 0x3740dd831d054a 0x3f411080991786 0x364039802d10ca))) (q (q (w 0x35424680910312 0x6c5b7800d004a 0x2fc437402d8022 0x11e00885c7008e) (w 0x159c53789ff0dad 0xf1c6be85ef038e 0xb0471e825f0376 0x95c2e385a1054a)) (q (w 0x35c405440738022 0x1cc3db89a11bf2 0x2f0c09b80dd0192 0x1bfc5b78077091a) (w 0x1c543b886c50d36 0x231c2d086250ede 0x5407588bd001a 0x21646bc80110442)))) (q (q (q (w 0x231c45e8019008e 0xb404e801501d6 0x16843128767124a 0x9406a800d0036) (w 0xab4116400d8022 0x210429d87d30f6a 0x354440862305a6 0x6648f81f8802b)) (q (w 0x2c45e187b501ba 0x9c465e402d81aa 0x6c00a8111005a 0x9424685c70092) (w 0x150c311800d099a 0x24dc45d40158022 0x9406a800d002a 0x6e169822c802b))) (q (q (w 0x3400a80d7115d 0x1612006c02501aa 0x205446f40158022 0x24c38e4025801a) (w 0x1a544a88ad91c52 0x1bf406f80e5124a 0xeac01c86f50df2 0x7e432387bd063a)) (q (w 0x28644668609045e 0xd9c2e382fd0386 0x3440eb88d310ee 0xc44470801100da) (w 0x44036801510c2 0x440c6800d004a 0x22541e887e6805b 0x271c26089bd01f2))))) (q (q (q (q (w 0xb4023c8c318b2 0x4423f800d002a 0x180200dc01b005b 0x270c18a846305a2) (w 0x97c2f787db0a22 0x159c31787730082 0x38f40bd81bb07a2 0x47c15282c103f2)) (q (w 0x23842e388770a86 0xfc466859f0622 0x2184110802d004a 0x126008800d0036) (w 0x1dcc16884630055 0x18b431783d11386 0x23842e3864716aa 0x4c43cd80110622))) (q (q (w 0x150c01687db036a 0x12418888e110ee 0x6c430822104ae 0xae0088025001a) (w 0xac039c0410939 0x150c016847f04ae 0x21841108025007e 0xae008800d0036)) (q (w 0x78c1998e2902ed 0x1b0437e874b0542 0x1a5c34c869b124a 0x391a048c59f0d22) (w 0xdb408689d7045e 0x1cc3ed40938a22 0x95c015831d0126 0x268409c8b1701ba)))) (q (q (q (w 0x88402487bd0122 0x2384466801b10c2 0x9423f8311007e 0xb403b889311a6) (w 0x4400688770a86 0x4423f800d008e 0x44138401b902a 0x6c06c80248057)) (q (w 0x75c17e81cc8037 0x3446f80258022 0x4408f8018805b 0x29fc69c8e548033) (w 0x37e4716813913e6 0xcfc3a586ff0d36 0x142444881c9091e 0xfe03b889311a6))) (q (q (w 0x171c00c87bd079e 0x6c45b8543099a 0xb4006887711be 0x233401483ae8033) (w 0x180c2cc85a3050a 0x35f423785ef12fa 0xc74305862d0682 0x171c4b08915056e)) (q (w 0x6c45b8893091a 0x64461802d10ee 0x364008800d11be 0x1614006c00d11be) (w 0x2f41c240198022 0x6c00681670002 0x2c02016c0110032 0x181a023c0110486)))))) (q (q (q (q (q (w 0x3a43c7846305a2 0x12603b8e0d00ea 0x14240248abb10b5 0x22f470688588093) (w 0x20d470780470092 0x42e385af017a 0x59c00c80111c02 0x66016800d0036)) (q (w 0x24dc05e8d6d11a1 0x640088001002a 0x6c0068167005a 0x660088834801b) (w 0x3200dc32f13e9 0x44264402d8c2e 0x1ce0cd81508093 0x1d629585210169))) (q (q (w 0x24e008831b03ed 0x26600881dd1499 0x94c1eb807b0075 0x6840e0805500f2) (w 0x75c08f82cd0472 0xd5201dc01105fa 0x18ec5cb40798c22 0x9c5b38a070e2e)) (q (w 0x280c2358e5d16be 0x43c3ed803b0f36 0x192c16980d1091a 0x7ac3de8367001a) (w 0x4401681c3119a 0x1e1408187da80f7 0x1bbc196803b12a2 0x32c40ab8a030dda)))) (q (q (q (w 0x34403d813704ce 0x70c46688d305a6 0x1ef41b3800d0c96 0x345c6b1407b805a) (w 0x9a404ecad90756 0x25ec49286fd0e96 0x1a5c34c869b1202 0xb4c068807b0d22)) (q (w 0x2334057836711a6 0x1ee016800d0386 0x84145867d13bd 0x1a240a78b5d1322) (w 0x15dc4f740b58dfe 0x2d438b87850812 0x11ac72e8b5f004e 0x1f6c01d879b1406))) (q (q (w 0x344246810f0226 0x2bc32588d305a6 0x1ef400681c3119a 0x2d6008807b005a) (w 0x280c202803b013d 0xee32581c3005a 0x1ec01d80b5026d 0x27201dc02d0f7a)) (q (w 0x249437e874b028a 0x2bc34886990d36 0xe4072822680f7 0x1ec01d84f5065e) (w 0x234c16980d106ce 0x230c00681c3119a 0x63443b403b805a 0x44016803b013b))))) (q (q (q (q (w 0xc1c50881248077 0x47c08787db059a 0x13c114409f8022 0x76400380c7112a) (w 0x1840338a030006 0x123409b8133003a 0x70c23f82d301a2 0x1ef408f823905fe)) (q (w 0x19e00881d7005a 0xcdc14d81e91aa9 0xb4c0688a3911ca 0x13c3b940b59a2e) (w 0xb340048a11112a 0x1bf43a580b50fb6 0x1a4434c869b1202 0xbfc04f826700ce))) (q (q (w 0x234c3de811f0472 0x1d940e188cd08fe 0xb40eb82fd0806 0x592027c011001a) (w 0xd6c6c3819f048a 0x1bfc35383ab14ba 0x67a033c32f09ea 0x184415c81bb061a)) (q (w 0x170c2e2856d047e 0x1d2c3bd8d170c7a 0xc1c3ac808d00ce 0x12fc3ed89f30876) (w 0x414084810f0226 0x234c16980d10c72 0x100c3b281c308fe 0x5741d181d705fa)))) (q (q (q (w 0xb4027832f09ea 0x28e2033c011001a 0xe541ac408d92be 0x12fc02e88950416) (w 0x2343ed80091642 0x11fc169863903c2 0xbf420187650386 0x5741d1802d03ae)) (q (w 0x26008800d065e 0x18450182af000d 0x19c09b40078022 0xb40278009000e) (w 0xd741b182ce8013 0x1d2c31e83ab1a2e 0x1a6c0c787770dfa 0xcbc00486930d32))) (q (q (w 0x274006804f09ea 0xb4461803b11c2 0x3a8c6ba40098022 0x75c17e84030406) (w 0x340328877065e 0x22dc00480f30f7a 0xd6201dc011005a 0x393c44a8e950496)) (q (w 0xec47084df140a 0xbf420181c30406 0x130466a847f03ae 0x4401688b70012) (w 0x224403780028013 0x142c4798db3168a 0xe00882d301a2 0xc3ed811d1059))))))) (q (q (q (q (q (q (w 0x12343de811f0b5a 0x230c08b84a1099a 0x63c4b140038022 0x7a4003813702e6) (w 0xb4c068867503c2 0x1f8462f826711a6 0x18f2003c3e1022e 0x1bfc3bb8063048e)) (q (w 0x1e243a3874b0e86 0x74099840501be 0x99c16980d1026e 0x7619784f5022e) (w 0x1ddc3a580d30c79 0x74349869b031e 0xc27a832f000e 0x34405988cd07c2))) (q (q (w 0xe8c25088d305a6 0x1f8462f867711c2 0x230c0048117001a 0x44016809d005a) (w 0xc7453d811c8007 0x1bd434883ab026e 0xd9c3ed8ba7034a 0x4408f811714ea)) (q (w 0x1e6c1b28904800f 0x12440418ca10fb6 0x1e08b800711c2 0xd9447084770fb5) (w 0x55a00ec35b06ce 0x3408b80071726 0x75c201801d0012 0x44016800305fa)))) (q (q (q (w 0xe008802d013a 0x53402a820104a5 0xc6c02b81790412 0x168c04c839d023e) (w 0x1e0088da10abe 0xf22004c193154d 0x1ec4dc81390dce 0xb4c06881e50b3e)) (q (w 0x76008836700ee 0xee00182d30089 0x118c049813502dd 0x1c5455b840f0f36) (w 0xf245af86c3004e 0x1dc16980d1091a 0x167c0f280f31186 0x4143de81a3023e))) (q (q (w 0x19c2013c0110226 0x9041b781b90a06 0x78c10b8d1705ae 0x240449286c10e96) (w 0x4e434886970d36 0xb4c06880af0b0e 0x9c2cf81e500ee 0x7944e987db11a6)) (q (w 0x443de80f31186 0x309459080fe804f 0x2c2405384730436 0x1e6c1588c050126) (w 0x68c013815f19c2 0x230c08f89d30fb6 0x7943de831b01e6 0x57c09b40278022))))) (q (q (q (q (w 0x238417c87db021e 0x9e3de8077004e 0x238408785110439 0x6b412c87db0f36) (w 0x233400385a30346 0x3401d8877004e 0x1ef407988c30006 0x389a003c011005a)) (q (w 0x34437a869113e6 0x10fc089810905a6 0x167c082833b07b6 0x18f468b8c2e804f) (w 0x63c3bb874b02fa 0x4dc4dc86930d36 0x26bc47087db004e 0x1dc469832f0036))) (q (q (w 0x2f92013c1e509ea 0x1b0c4a88d1717a2 0x4e44d083c915ae 0x79403b82d301a2) (w 0xa5a01dc0110b3e 0x504120846b0db6 0x78c3f282170a9e 0x1a6c49286c10e96)) (q (w 0xb4c06886910d2e 0x13e2cf81e500ee 0x1dc027803b026d 0x182413f403b89ea) (w 0x7fc299800b1afa 0x441c58c0f1292 0x43c72989f6809f 0xec470804f0fb6)))) (q (q (q (w 0x234c006802710ee 0xb40f2800700ee 0x14bc32f40278006 0x7142f281bf0c62) (w 0x99403982528077 0x14c45908c71097e 0x11fc2d181c50132 0xb4c22080110abe)) (q (w 0x2334003800d02ba 0x13e01688b7004e 0x2334027803b11c1 0x22dc00182d3004e) (w 0xf940254027805a 0x355c35686610136 0x1a6409780df01ca 0x12d437586ed0d82))) (q (q (w 0xd43ed879b021e 0x1dc16980d10356 0x21dc008859f03ca 0xed4116401b8036) (w 0x1b043f281c706b2 0x32d41ad82dd0dd6 0x440f282d30112 0x414590812b1d2a)) (q (w 0x3a7450281d51c9e 0x15d400d88e10a4a 0x11fc00182d3001a 0x230c2608cd5000e) (w 0x1e01688b7004e 0x12643b182651525 0x1c466879f033a 0x11fc01388c30982)))))) (q (q (q (q (q (w 0x1e008802d116e 0x1f402883f10b29 0xac423980c28037 0x21dc3ed821d0f36) (w 0x45c33b8a750a12 0x238416a822c804f 0x26400d8027006b 0x157c16985a30bce)) (q (w 0x2c0018e0d119a 0x150c2668cfd0b5a 0x47c01680070942 0x176c16340278022) (w 0x45c09b889d0d22 0x2a24102403b86ce 0x296469b801b0b22 0x179c06681f68037))) (q (q (w 0x1e6c23d801b0bd2 0xd9c3ed8071034a 0x45c03b82d31bca 0x157c2d18099023e) (w 0x230c250801311c2 0x1c70688cd004e 0x4e008802d0006 0x181426d85e70015)) (q (w 0x254158847b1942 0xc6c0d882ed02fe 0x168c04c801310ee 0x3834466855f073a) (w 0x230c0e98003000e 0x4408f802d004e 0x4e27a86dc8017 0x1541e081590ee5)))) (q (q (q (w 0x24042eb85e90bce 0x1d41ce855f0d22 0x4c4618a750fb6 0x233400587bd0b46) (w 0x3400380031c1a 0x2ed200dc011005a 0x33843cd847b01e2 0x4c46181170036)) (q (w 0xe7453a87db00b2 0x1ef42d1803b10ee 0x1c70688cd0016 0xb4006800300ee) (w 0x29d449a802f0022 0x4c46180770076 0x233400587bd0b46 0x3400380031c1a))) (q (q (w 0x12841698035005a 0xc0038e0d119a 0x4a41294003805a 0x13040048cd50242) (w 0x441108c2a800f 0x7dc03f805e8013 0x21c0fe80ab07ea 0x47c0bc814700aa)) (q (w 0x2e0088123034a 0x4401680030061 0x1a7c03484528027 0x13c427281af0646) (w 0x14441b68af71902 0x6c03587da8037 0x234c3de811f02f6 0xe8c00982211126))))) (q (q (q (q (w 0x3440c88cd015e 0xc43080071186 0x17e200dc011005a 0x172c1548bf9037a) (w 0x88440c820702c6 0x159430140278022 0x58c0dd827d0c0a 0x9c1198395053e)) (q (w 0xf41f289a708c6 0x37406f811b020a 0x268458b87db0f36 0x24464082490272) (w 0x6c0ae832f09ea 0x224c46986390c96 0x4c2cf80770442 0xe8c23f8819119a))) (q (q (w 0x218445b80071186 0x44006802d0006 0x1a1c010866e8037 0x32408681830d2a) (w 0x1be437d850f035e 0x46412480b902d2 0x190a010c46b127a 0xb9c15e827b02d6)) (q (w 0xf5454a889500fa 0x843cd82d10146 0x6ec02a831d0bda 0x224c469800d0472) (w 0x3d400388c30026 0x218408f822102f6 0x860088003005a 0xa6c5b28e1903a1)))) (q (q (q (w 0x254437d8997066e 0x85436186c10e2a 0x77454a82e703c2 0x224c4698021038e) (w 0x2334009859f00ee 0x3400388c31032 0x47c110817b01ea 0x44001802d10c2)) (q (w 0xf9c23589a68043 0x1043cd83db00b6 0x1f6c093813f0676 0x47c0bd80f50042) (w 0x4c2cf80770442 0xe8c23f8819119a 0xc43080071186 0x86008800d005a))) (q (q (w 0x13fc2b188750b79 0xd5c02d83051732 0xf41d1822101ea 0x1dca013c0110252) (w 0x11cc23c89a70d1a 0xaa412a804d08c6 0x224c4698129004e 0x9243cd87bd00ee)) (q (w 0xbe3a58390804f 0x3afc34d818f050e 0xb9c1828105162e 0x88431c80f506ae) (w 0x2f9a018c0110746 0x9bc21d8e95082a 0xd6c4eb84ff097e 0xd6008822105ce)))))))) (q (q (q (w 0xf5c2588acd0cb5 0xd454a82e319aa 0x81c01885cb0552 0x234c31c8395004e) (w 0x2064466859f1126 0x13d4124879b08fe 0x4c00687bd065e 0x840c081b51186)) (q (w 0xc0168861000e 0xba013c0110746 0x1a6c0c7836906be 0x13d419781391742) (w 0x88401381ba805f 0x843de802f01ba 0xc43080071186 0x234c449801300ee))) (q (q (w 0x9e008800d005a 0x265c19b829b05e9 0x1ddc38a89510c7a 0x78410a86bd0d86) (w 0x22d407a8a9505ce 0x9c0e381db03ba 0x167c03b82211126 0xcbc40c88cd0026)) (q (w 0x3401087bd09ea 0xc43080071186 0x1aa010c011005a 0x16c13282070466) (w 0x49c1cb8ea10676 0x218400382211032 0x1e0088003005a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,16644743223),(3,77078171553884200584339497),(4,855784546259689607),(5,313097166445607911609688906057722467770409),(6,1745020),(7,8560244110090868916356),(8,53),(9,16644743208),(10,2039848),(11,534855084261184393301579710609),(12,2040001),(13,1117009814099771457),(14,314474552821523214704807698473),(15,4665503911648055598564895873966121),(16,9408956488511253913631),(17,47833453764639),(18,2072616),(20,794788941092945255379446923305),(21,1581239),(22,1745017),(25,14228693133),(27,138552693170260),(28,2576128492270977033099031494238228),(31,614056647307976855513528082461),(33,38387269052926455211065399),(34,136351656189993),(35,2072763),(36,7859029134062751219859),(41,1130540410299130062),(42,12483674284),(54,1499176),(60,127555362725940),(62,75325540171817),(64,53332018438149),(66,2832499568775319850416987255750045195320852625),(71,631424381738399249070123696136),(72,46691709480439255545211382885062516744),(75,16979255381),(82,954831297166606400),(84,20106723626705877624966715837033627652),(86,36573843430028460134252585),(87,69825901371471),(88,38387859362265205186043933),(91,4503165401215313196312055503683704),(94,16711606324),(96,1000349247404609903721594560550),(101,1121520016568877215),(102,103915527053364),(103,7821959967042527748137),(104,1491011),(107,139103322161238),(108,2072769),(112,1121520016568869021),(119,2765616387828734504866291245387716078613962872),(125,6936777500419930759220),(143,117108525670452),(150,569520428081583985585034616873),(157,1720444883825246273),(158,4612122919274128392221),(165,74958714018889373582082118),(167,1441221704109449264),(170,113945944449108413187104799),(176,563003285842878534),(177,7932924208294994952351),(179,136903559970902),(184,292768063861104660),(185,4612154446120116338696),(186,16979828788),(189,801735851965055028),(194,9371981886633818906665),(195,435607955214782193932870705013816843116575),(197,512562491040582404105995206801),(199,1265580220942393389),(202,11843287130214052151327),(203,1139528361589792823),(211,1148539962448511135),(217,140202632265900),(221,846774597487591476),(229,37782769078483210838540293),(230,16980443300),(233,1013427027905249400),(235,11073388584),(237,11611185204),(238,11074052148),(247,117661972824128),(255,140202162356383),(264,468427693399597064),(265,1139548157161881652),(268,17114833111),(272,12282388532),(273,139103321989175),(278,136352328237097),(279,572013784035090494),(280,307041168527758110209454997532),(286,9408839380623667994676),(292,3579082717203525869585),(297,9798992004),(299,1139508573870653492),(303,1139540459775164573),(304,1139547609150824500),(307,562985691509088278),(309,105015642783903),(315,9408623198495705374772),(338,139100905775156),(346,139100905906228),(348,140200551743647),(349,140202632208556),(353,154488296628246),(356,116556286443604),(358,968361341596360756),(368,140201625485471),(378,4021795574921199894572),(382,1908776),(385,117112082309172),(391,129755525840936),(392,140204712845364),(421,446468079780823724670510323153420084068368),(426,127558516842548),(440,1720444883153936415),(442,127007821660224),(443,7932924208295196221575),(449,1062190941012775669417600327700),(451,16980123700),(460,1148555357825917087),(463,6653432568694733706463067963981828),(480,117112150016204),(482,8053940326),(484,6003850754158371204284777993789461),(492,8302039252440206442526),(505,116556622135398),(521,15053020595190753755202),(525,1148555359033942175),(538,7181353014),(539,1139535514053419196),(540,8322211925),(547,17114497145),(548,4095636594410358448172),(553,15089999660526313381934),(566,262472305868950137102397882384),(571,1148541613729366175),(576,127556503576628),(579,116560447348790),(580,9334845229949743407156),(589,1130522268021194885),(591,140204376555640),(595,138555109834836),(603,980554900497293909560847351874),(613,136353804877944),(625,123314344747336099095494722),(637,468418346409426952),(665,140202430939295),(672,1116993320955412532),(675,1585336894333091919),(680,138555109834872),(682,123627313031446087346757661),(713,11806479192864413949969),(725,136353669947512),(726,120411020501140),(733,572017632728588375),(734,3579091739246523285552),(735,3837215535395447840806),(753,136353804877910),(809,16643711061),(818,16644735101),(822,1823994134176776196),(823,1842008532686258180),(842,3449113),(844,3514649),(845,3547417),(856,3350821),(864,3481897),(866,3547433),(869,1783483730447679532),(873,14942340130748496445506),(895,3547457),(905,3481929),(906,3514697),(910,14610298737421724516418),(914,959367336615452819),(915,8301967182756440096913),(953,1117012568181407864),(954,1860034479222349855),(955,3416445),(966,1477237308465381417),(978,38387453524891682856165417),(1018,572008833883758614),(1034,16711868629),(1036,15503646772),(1040,138552828133500),(1050,16711688244),(1058,116560447381558),(1059,292766964349476884),(1060,138552828133461),(1076,544992733879058492),(1095,572004986129735688),(1098,1116972980930379896),(1130,1842126184927215671),(1132,1720444884026400827),(1142,123159530381408),(1144,423386198426435592),(1145,436896997308620808),(1149,3383639),(1152,3383607),(1153,2547993),(1170,3383679),(1172,572010484828979255),(1173,116561118470208),(1175,130306355986516),(1181,7896071240446439505981),(1182,1441187618913329169),(1192,3514721),(1195,4685896367174139985942),(1200,2072764),(1207,1333122667527872548),(1210,16980222140),(1211,414377899525832712),(1213,3383655),(1233,1441221704109391903),(1239,292764214899236872),(1244,279253416017051656),(1267,193520556744781),(1283,3837359667078345818120),(1284,572017630178148407),(1288,1148538315798208669),(1292,139103792021668),(1295,468418346409443336),(1298,9150598493085333971064),(1299,136351656353846),(1320,292766964349321224),(1331,117112082432133),(1338,69824827285535),(1345,1333122667527872550),(1365,16913170553),(1366,16980590780),(1367,1842020080779714564),(1375,9408974452871380934695),(1381,9298194926832661831741),(1382,138004548583588),(1387,1787965339640979460),(1398,572010485097603134),(1402,1585336894333083733),(1403,572010485164548127),(1418,14647975849154721423391),(1425,210015244132399),(1439,9298163434072474353694),(1441,1333122667058085924),(1453,1720568580225638479),(1457,18790817812),(1466,7932955736241568268447),(1473,76471568700152851159310493),(1475,14905446628855839596585),(1478,981902380337037398),(1479,31434469665959508711882760),(1488,292768064666238984),(1505,8120508436),(1511,122408425186410819356295234),(1514,8228216247351033626654),(1523,515044718533180521813973803150),(1541,7674633752569565028492),(1542,140204511191199),(1545,4685968444011913281567),(1553,1612345848116158543),(1583,563003285842878486),(1587,10000212009),(1594,436895897662857245),(1597,436896997912526856),(1598,463924093771915295),(1601,2040024),(1602,16711950551),(1610,140202632143007),(1619,68009715161149554038136982),(1624,1396185707835744278),(1632,16980123805),(1656,4686017987456105152567),(1662,118761551667348),(1675,193522435891277),(1683,1648378493358686257),(1686,32039855016569794759639046),(1692,14905541226988472623148),(1703,116561924366485),(1707,732948758678933967724783665156),(1756,25233924137),(1758,1842018981268070406),(1764,1116978477548609557),(1765,1139528367697477686),(1781,138550679609398),(1784,138553498271829),(1786,62871669679760696973426833),(1788,1441187617906696221),(1792,16711950549),(1798,56630687752233),(1799,1139547607807819828),(1811,122113314174702019078856733),(1814,1441221704109383721),(1834,572008834085142588),(1836,129757943038001),(1855,1540300898462031959),(1861,16980435108),(1866,126457864577158),(1869,1720444884026351671),(1885,138555109081173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2614025 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x238400380210fb5 0xe8c45b80130036 0xb44308541005a 0x3ba003c0110006) (w 0x214135818b053e 0x68408f817b0092 0x52c2ed87bd020a 0x14242dd803f11e2)) (q (w 0x12842cf82210c96 0xf8447987db0a86 0xc4308819119a 0xb40098077000e) (w 0x126c44a401b8022 0x9dc3b980090732 0x5ec67e85ad0e4a 0x21841cb8221023e))) (q (q (w 0x260088003005a 0x63c3bb82f50c79 0xcbc27a85550d26 0x6c47080090f7a) (w 0x1f6c2508543099a 0x584209871d11e6 0x234c44983e102e6 0x23342cf800d0422)) (q (w 0x1c00980771032 0x44001802d10c2 0x2c07d88948013 0x440d287250442) (w 0x2dc1e083028017 0x47c0e981a5194e 0xb0c09b401b8022 0x2c066801b020a)))) (q (q (q (w 0x5ec0e9826b144a 0x20644668221023e 0x1c250801300ee 0x24461800310c2) (w 0x1dca005c011005a 0xa42c9401b82a6 0x6a010c59f0526 0x28940d481990e4e)) (q (w 0x13e4216863c8037 0x145c289846d0eee 0x4dc4788a1f0d26 0x9ac00d8054804f) (w 0xf04533807c8037 0x95405080a7018a 0x76c15481bb17ce 0x8840e98df50036))) (q (q (w 0x11ec001802d10c2 0x1e3200dc0110352 0x39fc611834b0796 0x23ec4bd87130cda) (w 0x1a4434b8361170e 0x4e45d0884709f6 0x42c08a801b01ba 0x843cd8027020a)) (q (w 0x1f6c00587bd065e 0x234c006848d111e 0x4c2cf80771126 0x2064466800707c2) (w 0x24461800310c2 0x5ea005c011005a 0x8a00dc011023e 0xf4423b402387c2))))) (q (q (q (q (w 0x1f6c20d8397159a 0xaec0ed85cb0046 0x1dc00588e1011e 0x233400383e10026) (w 0x230c00188611032 0x1504008802d0012 0x44016800310c2 0x742dc87a48007)) (q (w 0x205400140078b3e 0x2e00a80028013 0x6a009cc830005 0x4400185af00f2) (w 0xb840298c0c8037 0xc508801b04ee 0x118c503401b8022 0x120415483c70c0e))) (q (q (w 0x16f200ec0110b96 0x13fc23c85c91cb2 0xb840d98533171a 0x9243cb801d0572) (w 0x6c3da893b09ea 0x167c00683a30b5e 0x1f4c00180011162 0x1dc00389af1176)) (q (w 0x131c457800b03ca 0x2442b88b10026 0x4e0018001001a 0xc004883510d9) (w 0x21c2004c0110026 0x20d44274013906a 0x29d407087d68047 0x24a40008e0d117a)))) (q (q (q (w 0xd9c00480030016 0x112c1468448804f 0x282452887f504ce 0x9c7068acb00ee) (w 0x40048639022e 0xc1b3800d0016 0x24706800a804f 0x1b4c71387b88053)) (q (w 0x1d2c3eb8d170036 0x1a6434d87750dfa 0x31ec09b8c5f0d22 0xa41e288bd00ee) (w 0x188c00681851c02 0x2c001800101a2 0x9e0048117004e 0x114c72a81cb1a71))) (q (q (w 0x177c3698413155e 0x2bc0b0817311e2 0xf8403b85090b76 0x843c7402d8b3e) (w 0x38406587ab0352 0x223c3e5802d10b2 0x1dc42e80d1091a 0xb6000885b07c2)) (q (w 0x1e3c64a801d034d 0x13d409e802109fe 0x31f43e5801b0f56 0xb44328e0110b2) (w 0x16bc03b83e10b3e 0x24068800d091a 0x4013885b0016 0xa400940098006)))))) (q (q (q (q (q (w 0x4400480030002 0x4400180090046 0xe0088003017a 0xc55540098cca) (w 0x3600185aa8017 0xd9c18e804319e1 0x353a009c447115a 0x4c00dc1bb086e)) (q (w 0x286418788a30c22 0x185c455892f1d16 0x4417e81d70006 0x8b400184870c32) (w 0x2d6c69340138746 0x2e1c0608e9b03ca 0x763af813b029e 0x440018387006d))) (q (q (w 0x4c30c800310d6 0x2bd446a84128027 0xc3c308801a8043 0x237c2e382a51432) (w 0xc0eb82fd001a 0x1bf400e400d8022 0x1a4434c8901124a 0x151c4f38021179e)) (q (w 0x114006401b8a96 0xc2a8400d8026 0x3443b8cc10026 0x2b5c658400d8026) (w 0xc840a78b230d96 0x1bf437687830656 0x234c04083830072 0x127a00ec0031152)))) (q (q (q (w 0x22a400e88e10c3a 0x36475d401d8006 0x22a46e4801d10ee 0x218400687bd0006) (w 0x732006c01301a2 0x16bc455801384c2 0x30200ec0110006 0x138c36988d51206)) (q (w 0x1b141e4402189d6 0x8400d89770e96 0x16fc08481131a5a 0x7942cf822f1372) (w 0x1dc21c88cf11ae 0x4c008836715da 0x4400185af0002 0xc00988e28037))) (q (q (w 0x96a010c0110b5e 0xd6c11e85bf050a 0x182463a865b0f7e 0x12041aa83c70066) (w 0x2cfc0ff81db0b96 0x2afc2cf89af0fba 0x6c0108311119e 0xc2d7800100ee)) (q (w 0x5400e843902ce 0x383c43c401b8022 0x6e00888350036 0xc00d801310c5) (w 0x4400685af01a2 0x12fc0028e948027 0xa14082800f0c0e 0x196c1ad85bf1372))))) (q (q (q (q (w 0x172c1aa86090c1e 0x1f445ea81ff03b6 0x1c44f89af115a 0x38342cf807703ca) (w 0x188c00082c9002a 0x187400880030b5e 0x3400c892a8003 0x3400980010006)) (q (w 0x400188448003 0x18740b340018026 0x1e00881ba800b 0x76a006c0110441) (w 0x440ee400f8022 0x6e00882a48027 0x2f200ec0110569 0x4416640218022))) (q (q (w 0x9e00882128047 0x5d2014c0110461 0x446ab402d8022 0xc60088256805f) (w 0x982019c0111031 0x4424440358022 0x400188ec8023 0xc01a81cc806f)) (q (w 0x44508df10b5e 0x401b88c30006 0xc01288aa806b 0x9400588de806f) (w 0x22005c035190a 0x260058035190a 0x241d18c850459 0x65c06b4009806a)))) (q (q (q (w 0xd4005c0031556 0x33c01b40258012 0xc41080d7012e 0xc00a85aa806f) (w 0xd40048025006e 0x1874706889e8073 0xc01c83f30006 0xd40048025006e)) (q (w 0xc30c80a48013 0x9600486170002 0x2443b82231d75 0x321400180251152) (w 0xc0f74025806a 0xc00a84ca806f 0x6470688b6802b 0x940058037002a))) (q (q (w 0x21c200ac0350012 0x88c424401986ea 0xc00a82c90032 0xd400480250016) (w 0x19bc0f3802e8013 0x3214513400b8d62 0x2442c800310aa 0x372c6f540018002)) (q (w 0x2400188550002 0x2600185e28003 0x1a00ac06d0001 0x400a800d18ce) (w 0x58c0f08b428033 0x167400681c7001e 0xcc00188a3002a 0x2c43d9400f8002))))))) (q (q (q (q (q (w 0x1f4400780190036 0x18943b881550d8a 0xb4c25084351142 0x167410c88ad10fa) (w 0xcc00188a3002a 0xe7c46c400f8002 0x71c054870b042a 0x1c7168df90016)) (q (w 0x1bfc36289250e2a 0x1dbc06e80e501be 0x36e45e187710ece 0x128421a800d00ee) (w 0x864456887d05a6 0xcc45180150b3a 0xc01687b30002 0x1e540d4801e8017))) (q (q (w 0x1f441ec893d02c6 0x1dc41ad836d0dfe 0xc7400e862510d2 0x342ce800f0016) (w 0xcc45184a1002a 0x22ac10c88ad0002 0x84454400b8006 0x2e00180010016)) (q (w 0x2c31c8003094d 0x1864005c0010042 0x254458a84b6801f 0x1be437e85dd0d2a) (w 0x2bb428889a31826 0x2e0c02a401986da 0x34011825306ee 0x4346de8b62803f)))) (q (q (q (w 0x1e144ab84e30d36 0x14441b8830915ee 0xdb444981950756 0x61c04880288047) (w 0x38b41d5828d0046 0xdb40ca8019045e 0x97a00cc0771126 0x4423c808b1816)) (q (w 0x49c2e380170342 0x2445b140118002 0x1dc4498dc90f7a 0xa4c008879a802f) (w 0x58a008c015050a 0x5c40f080dd0062 0x167c03b800d171e 0x540008033119a))) (q (q (w 0x1c009801e8047 0x1a645b180dd0062 0x2dd40f08a830d86 0x6c008802306b6) (w 0x167c00c87db002e 0x540068003099e 0x233416984a1086a 0x237c46180010066)) (q (w 0x2382008c00f0016 0x4e00788df0432 0x9ac09640118022 0x176c1b68650802f) (w 0xa4c3cd847b0c06 0x1a4449285c7050a 0x2c0168dc916c6 0x353c5664019802a))))) (q (q (q (w 0x25d455680070037 0xe9c4b7831d038e 0x34001836d0032 0xcc466859f0b8e) (w 0x1a6437e86970d82 0x2c0168dc916c6 0x5a003c0150002 0x25843cd801d0352)) (q (w 0x400a80330526 0x9c4ba801a802f 0x58c119801d0062 0x2a0c4b781e1038e) (w 0x1b0400387db002e 0x11c5b1859f0d2e 0x237c01685c71b92 0x34001800f119a))) (q (q (w 0x4400580010066 0x2c30e8013002a 0x24003c0010042 0x1c001889f000a) (w 0x167443e80ac800b 0xc45480331146 0x194c00a8001000a 0x160008021000a)) (q (w 0x4001802b10d5 0xac43b4003800a 0xc00280010c32 0x10042) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h12 h16 h28 h36 h44 h58 h59 h64 h92 h100 h110 h114 h120 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,Z981,(R u36 Z1825 36),(R u120 Z2908 120)⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4083,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u85 Z1171 85),(R u121 Z2096 121),Z3388⟩,⟨Z505,(R u92 (R Z1445 u76 76) 92),Z2383,Z3620⟩,⟨Z724,Z1584,(R (R Z2616 u49 49) u59 59),Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4021,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u92 Z1023 92),(R u101 Z1896 101),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z331,Z4115,Z331,Z331⟩,Z1220,Z2170,Z3451⟩,⟨Z554,Z1503,Z2412,Z3668⟩,⟨Z805,Z1604,(R u36 Z2667 36),Z3940⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4041,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u37 Z1959 37),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z403,Z4136,Z403,Z403⟩,Z1288,Z2250,Z3512⟩,⟨(R Z643 u5 5),Z1537,Z2432,Z3758⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3960⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,(R u21 Z1131 21),Z2009,Z3317⟩,⟨⟨(R u12 Z462 12),Z4166,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u92 Z1372 92),(R Z2325 u110 110),Z3566⟩,⟨(R Z693 u16 16),Z1557,(R u114 Z2573 114),Z3825⟩,⟨Z936,(R u36 Z1773 36),Z2826,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,Z986,(R (R u36 Z1840 36) u44 44),(R u121 Z2939 121)⟩,⟨⟨Z287,Z4089,Z287,Z287⟩,Z1188,(R u121 Z2109 121),Z3399⟩,⟨(R u12 Z515 12),(R u21 Z1455 21),Z2388,Z3639⟩,⟨(R Z748 u16 16),Z1588,Z2630,Z3898⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1033 92),(R u37 Z1906 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z336,Z4121,Z336,Z336⟩,(R u120 Z1224 120),(R (R Z2195 u44 44) u59 59),Z3465⟩,⟨Z558,Z1513,Z2416,Z3708⟩,⟨Z812,(R (R Z1628 u28 28) u64 64),(R u120 Z2678 120),Z3944⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4047,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4148,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1319,(R (R Z2271 u76 76) u100 100),Z3519⟩,⟨Z648,Z1541,(R (R Z2457 u16 16) u44 44),Z3763⟩,⟨Z894,(R u36 Z1723 36),(R u120 (R u114 Z2791 114) 120),Z3964⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4066,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1141 21),Z2026,Z3322⟩,⟨(R u12 Z472 12),(R u92 Z1421 92),Z2339,Z3575⟩,⟨Z698,Z1561,(R u114 Z2586 114),Z3860⟩,⟨Z954,Z1785,(R u120 Z2839 120),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4013,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1010 u28 28),(R u37 Z1873 37),(R u121 Z2943 121)⟩,⟨⟨Z293,Z4093,Z293,Z293⟩,Z1196,(R (R Z2139 u41 41) u44 44),Z3432⟩,⟨(R u12 Z519 12),(R u85 Z1484 85),Z2392,Z3654⟩,⟨Z754,Z1595,(R Z2642 u123 123),Z3903⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),(R u121 Z3143 121)⟩,⟨⟨Z372,Z4126,Z372,Z372⟩,(R u120 Z1228 120),Z2203,Z3496⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z1519,Z2421,Z3721⟩,⟨Z819,(R u92 Z1638 92),(R u120 (R u114 Z2686 114) 120),Z3948⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u101 Z1987 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4153,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1339 u122 122),Z2276,Z3525⟩,⟨Z657,Z1545,Z2466,Z3789⟩,⟨Z921,(R u114 Z1755 114),(R u120 Z2795 120),Z3970⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4072,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1154,Z2046,Z3328⟩,⟨Z476,(R u92 Z1427 92),Z2343,Z3602⟩,⟨Z709,Z1569,(R (R u114 Z2592 114) u122 122),Z3864⟩,⟨Z967,Z1810,Z2849,Z3989⟩⟩⟩,⟨⟨⟨⟨Z35,Z4017,Z35,Z35⟩,(R Z1015 u28 28),(R u101 Z1891 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z300,Z4100,Z300,Z300⟩,(R u120 Z1215 120),(R (R Z2166 u110 110) u122 122),Z3437⟩,⟨Z531,(R u85 Z1493 85),Z2401,Z3661⟩,⟨Z773,Z1599,Z2647,Z3909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u101 Z1938 101),Z3158⟩,⟨⟨Z395,Z4131,Z395,Z395⟩,(R u121 Z1271 121),(R Z2219 u123 123),Z3506⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1530,Z2427,Z3747⟩,⟨Z830,Z1659,(R u37 (R u21 Z2716 21) 37),Z3954⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4056,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R u101 Z1997 101),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4159,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2316 101),Z3547⟩,⟨(R Z669 u69 69),Z1551,(R (R Z2485 u110 110) u128 128),Z3816⟩,⟨(R u114 Z925 114),(R Z1760 u100 100),Z2799,Z3975⟩⟩,⟨⟨⟨Z173,Z4077,Z173,Z173⟩,(R u85 Z1166 85),(R u120 Z2053 120),Z3339⟩,⟨Z495,(R u92 Z1435 92),Z2349,Z3616⟩,⟨(R Z720 u110 110),Z1573,Z2601,Z3875⟩,⟨Z971,(R Z1814 u100 100),Z2858,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4003,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,(R u36 Z1828 36),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z247,Z4084,Z247,Z247⟩,Z1180,(R u121 Z2100 121),Z3390⟩,⟨(R Z506 u76 76),(R u92 (R Z1446 u76 76) 92),Z2385,Z3632⟩,⟨Z742,Z1585,(R (R Z2618 u49 49) u59 59),Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4023,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u92 Z1026 92),(R u101 Z1898 101),Z3052⟩,⟨⟨Z332,Z4117,Z332,Z332⟩,(R u120 Z1221 120),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3452⟩,⟨Z555,Z1504,Z2413,Z3670⟩,⟨Z806,Z1606,(R u120 (R u114 Z2674 114) 120),Z3941⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),(R u37 Z1960 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z404,Z4138,Z404,Z404⟩,Z1305,Z2252,Z3514⟩,⟨(R Z644 u5 5),Z1538,Z2435,Z3759⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1703 65) 101),Z2753,Z3961⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4063,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1132 21),Z2011,Z3318⟩,⟨⟨(R u12 Z463 12),Z4167,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u92 Z1373 92),Z2330,Z3569⟩,⟨(R Z694 u16 16),Z1558,(R u114 Z2577 114),Z3830⟩,⟨Z943,(R u36 Z1774 36),(R Z2829 u56 56),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4008,(R u65 Z23 65),(R u65 Z23 65)⟩,Z988,(R (R u36 Z1842 36) u44 44),(R u121 Z2940 121)⟩,⟨⟨Z288,Z4090,Z288,Z288⟩,Z1190,Z2112,Z3415⟩,⟨(R u12 Z516 12),(R u85 Z1475 85),Z2389,Z3641⟩,⟨(R Z749 u16 16),Z1589,Z2636,Z3900⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 Z1035 92),(R u37 Z1907 37),(R u121 Z3132 121)⟩,⟨⟨Z343,Z4122,Z343,Z343⟩,Z1225,(R (R Z2196 u41 41) u59 59),Z3467⟩,⟨(R Z559 u76 76),Z1514,Z2417,Z3715⟩,⟨Z813,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u120 Z2680 120),Z3945⟩⟩,⟨⟨⟨Z113,Z4048,Z113,Z113⟩,(R u85 Z1104 85),(R u37 Z1972 37),Z3211⟩,⟨⟨(R u1 Z411 1),Z4149,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 Z1325 92),(R (R Z2273 u76 76) u100 100),Z3521⟩,⟨Z650,Z1542,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3764⟩,⟨Z895,(R u36 Z1725 36),(R u120 (R u114 Z2792 114) 120),Z3965⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4068,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1142 21),(R u36 Z2029 36),Z3323⟩,⟨(R u12 Z473 12),(R u92 Z1422 92),Z2340,Z3577⟩,⟨Z700,Z1562,(R (R u114 Z2588 114) u122 122),Z3861⟩,⟨Z956,Z1791,(R u120 Z2840 120),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1011 u28 28),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121)⟩,⟨⟨(R Z294 u69 69),Z4097,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1199,Z2145,Z3433⟩,⟨(R u12 Z520 12),(R u85 Z1487 85),Z2394,Z3656⟩,⟨Z764,Z1596,(R Z2644 u123 123),Z3904⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4033,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R u121 Z3144 121)⟩,⟨⟨(R Z374 u16 16),Z4127,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1229,Z2205,Z3500⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1525,Z2424,Z3722⟩,⟨Z823,(R u92 Z1643 92),(R u114 Z2688 114),Z3950⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u101 Z1988 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1341,(R u37 Z2278 37),Z3540⟩,⟨Z660,Z1546,Z2479,Z3791⟩,⟨(R u114 Z922 114),Z1756,(R u114 Z2796 114),Z3971⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4073,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u85 Z1156 85),(R u120 Z2047 120),Z3333⟩,⟨Z484,(R u92 Z1429 92),Z2344,Z3613⟩,⟨Z714,Z1570,(R (R u114 Z2593 114) u122 122),Z3866⟩,⟨Z968,Z1811,Z2850,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4018,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1016,(R u101 Z1892 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z305,Z4101,Z305,Z305⟩,Z1216,(R Z2167 u122 122),Z3439⟩,⟨Z538,Z1496,Z2408,Z3663⟩,⟨Z774,Z1600,(R u36 Z2655 36),Z3915⟩⟩,⟨⟨⟨Z87,Z4037,Z87,Z87⟩,(R u85 Z1068 85),(R u101 Z1941 101),(R u58 Z3177 58)⟩,⟨⟨Z400,Z4132,Z400,Z400⟩,(R u121 Z1274 121),(R Z2220 u123 123),Z3508⟩,⟨Z618,Z1532,Z2428,Z3749⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3955⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4058,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,(R u101 Z1998 101),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2317 101),Z3550⟩,⟨(R Z670 u69 69),Z1553,(R Z2486 u128 128),Z3820⟩,⟨(R u114 Z927 114),Z1765,Z2806,Z3978⟩⟩,⟨⟨⟨Z179,Z4078,Z179,Z179⟩,(R u85 Z1167 85),(R u120 Z2057 120),Z3341⟩,⟨Z502,(R u92 Z1438 92),Z2353,Z3617⟩,⟨(R Z721 u110 110),Z1580,Z2604,Z3879⟩,⟨Z972,(R Z1815 u100 100),(R u120 Z2888 120),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,Z983,(R u36 Z1837 36),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z284,Z4085,Z284,Z284⟩,Z1182,(R u121 Z2102 121),Z3394⟩,⟨Z512,Z1447,Z2386,Z3635⟩,⟨(R Z746 u16 16),Z1586,(R Z2619 u59 59),Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1029 92),(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z334,Z4118,Z334,Z334⟩,Z1222,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3454⟩,⟨Z556,Z1511,Z2414,Z3689⟩,⟨Z807,Z1608,(R u114 Z2675 114),Z3942⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1079 21),(R u37 Z1961 37),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z405,Z4139,Z405,Z405⟩,(R (R Z1309 u25 25) u28 28),Z2255,Z3515⟩,⟨Z645,Z1539,Z2437,Z3760⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1704 65) 101),(R (R Z2776 u50 50) u56 56),Z3962⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4064,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1133 21),(R u36 Z2016 36),Z3319⟩,⟨(R u12 Z470 12),(R u92 Z1375 92),Z2332,Z3570⟩,⟨(R Z695 u16 16),Z1559,(R u114 Z2580 114),Z3854⟩,⟨Z945,(R u36 Z1775 36),(R u120 Z2837 120),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4011,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R (R u36 Z1843 36) u44 44),(R u121 Z2941 121)⟩,⟨⟨Z289,Z4091,Z289,Z289⟩,Z1193,Z2117,Z3417⟩,⟨(R u12 Z517 12),(R u85 Z1481 85),Z2390,Z3645⟩,⟨Z751,Z1591,Z2639,Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4029,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1038,(R u37 Z1908 37),(R u121 Z3137 121)⟩,⟨⟨Z346,Z4123,Z346,Z346⟩,(R u120 Z1226 120),Z2198,Z3488⟩,⟨(R u12 Z567 12),Z1515,Z2418,Z3716⟩,⟨Z817,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2682,Z3946⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4049,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),(R u101 Z1985 101),Z3231⟩,⟨⟨(R u1 Z417 1),Z4151,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 Z1328 92),(R (R Z2274 u76 76) u100 100),Z3522⟩,⟨Z651,Z1543,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3784⟩,⟨Z897,(R u36 Z1727 36),(R u120 Z2793 120),Z3966⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4069,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1143 21),(R Z2035 u56 56),Z3325⟩,⟨(R u12 Z474 12),(R u92 Z1424 92),Z2341,Z3578⟩,⟨Z702,Z1563,(R (R u114 Z2589 114) u122 122),Z3862⟩,⟨Z959,Z1808,(R u120 Z2841 120),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1013 u28 28),(R u101 Z1889 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z296 u69 69),Z4098,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1205 u56 56),Z2158,Z3434⟩,⟨(R u12 Z521 12),(R u85 Z1488 85),Z2395,Z3658⟩,⟨Z771,Z1597,(R Z2645 u123 123),Z3907⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4034,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R u121 Z3150 121)⟩,⟨⟨(R Z375 u16 16),Z4128,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u121 Z1265 121),Z2211,Z3501⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1527,Z2425,Z3724⟩,⟨(R Z826 u76 76),(R u92 Z1644 92),(R u120 Z2691 120),Z3951⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4054,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),(R u101 Z1995 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4157,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1358,(R u37 Z2285 37),Z3545⟩,⟨(R Z666 u69 69),Z1547,(R (R Z2482 u110 110) u128 128),Z3792⟩,⟨Z923,(R u114 Z1757 114),(R u114 Z2797 114),Z3972⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4074,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1157 85),(R u120 Z2051 120),Z3335⟩,⟨Z491,(R u92 Z1431 92),Z2345,Z3614⟩,⟨Z718,Z1571,Z2594,Z3868⟩,⟨Z969,(R Z1812 u100 100),Z2851,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4019,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1017 92),(R u101 Z1894 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R Z323 u5 5),Z4102,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u120 Z1217 120),(R (R Z2168 u110 110) u122 122),Z3447⟩,⟨Z550,Z1500,Z2409,Z3665⟩,⟨Z775,Z1601,Z2656,Z3916⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R Z1957 u110 110),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z401,Z4134,Z401,Z401⟩,(R u121 Z1277 121),(R Z2221 u123 123),Z3509⟩,⟨Z619,Z1533,Z2429,Z3752⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3958⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4059,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u101 Z1999 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z459,Z4161,Z459,Z459⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2320 101),Z3563⟩,⟨Z671,Z1554,(R (R Z2487 u110 110) u128 128),Z3823⟩,⟨(R u114 Z929 114),(R u36 Z1770 36),Z2823,Z3979⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4081,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u85 Z1168 85),(R Z2059 u100 100),Z3347⟩,⟨Z503,(R u92 (R Z1441 u76 76) 92),Z2354,Z3618⟩,⟨(R Z722 u110 110),Z1582,Z2613,Z3880⟩,⟨Z979,(R u36 Z1819 36),(R (R u120 Z2906 120) u128 128),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,Z985,(R (R u36 Z1839 36) u44 44),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z286,Z4086,Z286,Z286⟩,Z1187,(R u121 Z2106 121),Z3395⟩,⟨(R u12 Z513 12),(R u21 Z1449 21),Z2387,Z3637⟩,⟨(R Z747 u16 16),Z1587,Z2626,Z3897⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4025,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1030 92),Z1905,(R u92 Z3098 92)⟩,⟨⟨Z335,Z4119,Z335,Z335⟩,(R u120 Z1223 120),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3458⟩,⟨Z557,Z1512,Z2415,Z3707⟩,⟨Z811,(R (R Z1627 u16 16) u28 28),(R u114 Z2677 114),Z3943⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),(R u37 Z1962 37),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z406,Z4140,Z406,Z406⟩,(R u92 Z1316 92),Z2261,Z3517⟩,⟨Z647,Z1540,(R (R Z2456 u44 44) u64 64),Z3762⟩,⟨Z883,Z1712,(R u120 (R u114 Z2790 114) 120),Z3963⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4065,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u21 Z1140 21),(R u36 Z2022 36),Z3321⟩,⟨(R u12 Z471 12),(R Z1393 u123 123),Z2333,Z3572⟩,⟨(R Z697 u16 16),Z1560,(R u114 Z2583 114),Z3858⟩,⟨Z946,Z1782,(R u120 Z2838 120),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,Z999,(R (R u36 Z1844 36) u44 44),(R u121 Z2942 121)⟩,⟨⟨Z291,Z4092,Z291,Z291⟩,Z1194,Z2135,Z3427⟩,⟨(R u12 Z518 12),(R u85 Z1482 85),Z2391,Z3652⟩,⟨Z753,Z1592,(R Z2641 u123 123),Z3902⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4031,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1044 21),(R u37 Z1909 37),(R u121 Z3138 121)⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,(R u120 Z1227 120),Z2201,Z3495⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1516,Z2420,Z3719⟩,⟨Z818,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u120 (R u114 Z2684 114) 120),Z3947⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R u101 Z1986 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4152,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1331,(R (R Z2275 u76 76) u100 100),Z3524⟩,⟨Z654,Z1544,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3787⟩,⟨(R Z908 u50 50),(R Z1737 u50 50),(R u120 Z2794 120),Z3967⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4070,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u21 Z1144 21),(R u120 Z2045 120),Z3327⟩,⟨(R u12 Z475 12),(R u92 Z1425 92),Z2342,Z3579⟩,⟨Z705,Z1566,(R (R u114 Z2591 114) u122 122),Z3863⟩,⟨Z962,Z1809,(R u120 Z2842 120),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1014 u28 28),(R u101 Z1890 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z298 u69 69),Z4099,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1206 u56 56),(R (R Z2164 u110 110) u122 122),Z3436⟩,⟨(R u12 Z522 12),(R u85 Z1490 85),Z2399,Z3660⟩,⟨Z772,Z1598,(R Z2646 u123 123),Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4035,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1064 85),(R u101 Z1937 101),Z3155⟩,⟨⟨(R Z379 u16 16),Z4130,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u121 Z1268 121),(R Z2217 u123 123),Z3505⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1529,Z2426,Z3746⟩,⟨(R Z829 u76 76),(R Z1656 u128 128),(R u37 (R u21 Z2710 21) 37),Z3952⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R u101 Z1996 101),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4158,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2313 101),Z3546⟩,⟨(R Z668 u69 69),Z1550,(R (R Z2484 u110 110) u128 128),Z3810⟩,⟨(R u114 Z924 114),(R u114 Z1758 114),(R u114 Z2798 114),Z3974⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4076,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u85 Z1159 85),Z2052,Z3337⟩,⟨Z492,(R u92 Z1433 92),Z2348,Z3615⟩,⟨(R Z719 u110 110),Z1572,Z2600,Z3874⟩,⟨Z970,(R Z1813 u100 100),Z2852,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4020,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1020 92),(R u101 Z1895 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R Z326 u5 5),Z4114,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u120 Z1218 120),(R (R Z2169 u110 110) u122 122),Z3449⟩,⟨Z551,Z1501,Z2411,Z3666⟩,⟨Z776,Z1602,(R u36 Z2657 36),Z3917⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4040,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,Z1958,Z3193⟩,⟨⟨Z402,Z4135,Z402,Z402⟩,Z1282,(R Z2222 u123 123),Z3510⟩,⟨Z622,Z1536,Z2430,Z3756⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3959⟩⟩,⟨⟨⟨Z139,Z4060,Z139,Z139⟩,(R u21 Z1130 21),(R u101 Z2000 101),(R Z3263 u123 123)⟩,⟨⟨(R u12 Z460 12),Z4165,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u92 Z1369 92),(R u101 Z2322 101),Z3564⟩,⟨(R Z692 u16 16),Z1556,(R u121 (R u114 Z2516 114) 121),Z3824⟩,⟨Z930,(R u36 Z1771 36),Z2824,Z3980⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4082,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u85 Z1170 85),(R u121 Z2093 121),Z3384⟩,⟨Z504,(R u92 (R Z1444 u76 76) 92),Z2382,Z3619⟩,⟨(R Z723 u110 110),Z1583,(R (R Z2615 u49 49) u59 59),Z3881⟩,⟨Z980,(R u36 Z1822 36),(R (R u120 Z2907 120) u128 128),Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
