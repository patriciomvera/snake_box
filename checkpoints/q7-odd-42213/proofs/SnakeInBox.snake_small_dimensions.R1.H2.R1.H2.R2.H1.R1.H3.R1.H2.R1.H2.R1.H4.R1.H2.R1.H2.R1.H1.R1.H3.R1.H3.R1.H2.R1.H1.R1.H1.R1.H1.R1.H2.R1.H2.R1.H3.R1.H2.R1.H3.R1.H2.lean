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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772467302) (lf 57349) (lf 57349)) (lf 8707709976289488437388) (lf 14698569875) (lf 3211559)) (node (lf 87420906365063) (lf 12953510069) (lf 69825498701911) (lf 3473761)) (node (lf 118209782210711) (lf 35738356146207) (lf 7047274537) (lf 100066161770526)) (node (lf 24741763391493) (lf 963883583311200390) (lf 25233924200) (lf 138550545711156))) (node (node (lf 1409392645) (lf 16040583343) (lf 122610110881943) (lf 3211569)) (node (lf 1204243) (lf 4228341787) (lf 140202833862815) (lf 3375481)) (node (lf 120407194820755) (lf 105015911309471) (lf 1925347) (lf 12215148598)) (node (lf 56627600613383) (lf 1794255) (lf 210015244632158) (lf 116561118134336))) (node (node (lf 79187223900077411688054791) (lf 11879686313) (lf 136354476007636) (lf 3408193)) (node (lf 3557007381) (lf 68723839311925) (lf 15101272273) (lf 9663963152)) (node (lf 12684861595) (lf 12953575585) (lf 13503516619794991923246) (lf 1925283)) (node (lf 10920940892388331929636) (lf 5436465223) (lf 3293443) (lf 15436636262))) (node (node (lf 73733) (lf 1387141674136010772) (lf 16980386005) (lf 3244363)) (node (lf 2080563219) (lf 106115557073053) (lf 61029942616103) (lf 98966515908636)) (node (lf 106113677910161) (lf 14295867589) (lf 130857454665904) (lf 11275165736)) (node (lf 1925295) (lf 6510223439) (lf 3375385) (lf 138552693194836)))) (node (node (node (node (lf 1335429) (lf 16643981419) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 14564368581) (lf 3424553)) (node (lf 113810124972175) (lf 16711688375) (lf 69825498701855) (lf 3359079)) (node (lf 153933104447496) (lf 69823216705567) (lf 15638257833) (lf 117658348077086)) (node (lf 95119098552453) (lf 5436399625) (lf 16980599003) (lf 13087719478))) (node (node (lf 9463472261) (lf 35737416622121) (lf 999917878962176198) (lf 3424565)) (node (lf 10134659219) (lf 12819325107) (lf 140202699579599) (lf 3506553)) (node (lf 981886983818403986) (lf 140200551833775) (lf 2072813) (lf 1335363)) (node (lf 96218610196615) (lf 1679437) (lf 140203773386943) (lf 12885778496))) (node (node (lf 11208351879) (lf 106114751733905) (lf 1794203) (lf 3522881)) (node (lf 5704687637) (lf 33538661785629) (lf 15906660517) (lf 105562780467216)) (node (lf 1302559) (lf 1597507) (lf 17114718415) (lf 16912769148)) (node (lf 97318121824421) (lf 14027448519) (lf 3482023) (lf 16643981379))) (node (node (lf 335881) (lf 846776247694688404) (lf 16980385949) (lf 3375445)) (node (lf 3691241495) (lf 139100905971885) (lf 1612345848116068390) (lf 13087506460)) (node (lf 123708011454609) (lf 1630279) (lf 2056371) (lf 139649252048936)) (node (lf 4094042157) (lf 15101206735) (lf 3490073) (lf 14362173526)))) (node (node (node (node (lf 1597575) (lf 17046683755) (lf 1597575) (lf 1597575)) (lf 7449600047) (lf 1761367) (lf 3162411)) (node (lf 10035389073414974177288) (lf 16711590057) (lf 123710025195735) (lf 3539303)) (node (lf 18790645768) (lf 69823216607263) (lf 2040041) (lf 136350046027806)) (node (lf 11342749829) (lf 1477237857080344584) (lf 16846119099) (lf 126456051843126))) (node (node (lf 13221666949) (lf 35737416572945) (lf 999917328870719638) (lf 3408183)) (node (lf 12013756563) (lf 16845856923) (lf 8265145767599913156766) (lf 3391869)) (node (lf 1279038238836817932) (lf 9371810785588751548590) (lf 16980484269) (lf 14362001443)) (node (lf 100617059360903) (lf 1712333) (lf 140203706269886) (lf 139650862661696))) (node (node (lf 13356032135) (lf 7084346957107568115856) (lf 16846119067) (lf 3293509)) (node (lf 117110136283283) (lf 106115557187741) (lf 15906414757) (lf 123154966773776)) (node (lf 8191075032088930599054) (lf 1630403) (lf 140203773452463) (lf 100066832859176)) (node (lf 11879653541) (lf 14966972615) (lf 3490055) (lf 17046683715))) (node (node (lf 1155085) (lf 170428463505430) (lf 16980222109) (lf 3424599)) (node (lf 5838921751) (lf 9298023808194401632412) (lf 131407143297191) (lf 126454307012636)) (node (lf 303139) (lf 5839052807) (lf 137454121795762) (lf 13087703092)) (node (lf 12685025453) (lf 14027432081) (lf 3391773) (lf 139652339056726)))) (node (node (node (node (lf 1089541) (lf 139654889193596) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 1540282755446259734) (lf 3309867)) (node (lf 7674638247921714299016) (lf 136352328237224) (lf 140202833862871) (lf 3309935)) (node (lf 87421711769747) (lf 140200686117047) (lf 893035) (lf 11275624488)) (node (lf 1368103) (lf 1695949) (lf 16980599021) (lf 138550679928886))) (node (node (lf 1543577607) (lf 106114751783057) (lf 136904298930389) (lf 3522871)) (node (lf 1946329107) (lf 35738222026781) (lf 23623114846) (lf 3383707)) (node (lf 103914654638235) (lf 175926223028284) (lf 15906480301) (lf 15435874339)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 3195139) (lf 14362894422))) (node (node (lf 73735) (lf 12550856883) (lf 16980336853) (lf 3457353)) (node (lf 117110136283269) (lf 139100906021021) (lf 129757540286628) (lf 86871887822876)) (node (lf 8191210140077751713934) (lf 5704884293) (lf 130857723298000) (lf 116559507521576)) (node (lf 1433773) (lf 14966972559) (lf 3522833) (lf 126458065109076))) (node (node (lf 112710479126669) (lf 12819292327) (lf 53332690034775) (lf 3318163)) (node (lf 118208171532435) (lf 69823350956091) (lf 1071984270166769830) (lf 139648446742556)) (node (lf 1466531) (lf 127008023109831) (lf 1024085) (lf 126455917625396)) (node (lf 11611185293) (lf 14698586323) (lf 3522847) (lf 136354475212896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136354877866086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 8043744303020015894674) (lf 3309863)) (node (lf 96216999387271) (lf 12282405033) (lf 53332690001951) (lf 3490145)) (node (lf 118209782145159) (lf 69823350956079) (lf 8121032745) (lf 105563719991326)) (node (lf 29139809902597) (lf 1035941177349128326) (lf 16712016089) (lf 139650057355316))) (node (node (lf 2483200005) (lf 16040452239) (lf 119311441649815) (lf 3309873)) (node (lf 1543675923) (lf 12819341499) (lf 140202699612375) (lf 3424633)) (node (lf 120409073901723) (lf 140200551866551) (lf 2056427) (lf 12885426211)) (node (lf 56628540203047) (lf 1925327) (lf 210015244632126) (lf 117660629778496))) (node (node (lf 9597689991) (lf 106114751766673) (lf 1827035) (lf 3440961)) (node (lf 5704491029) (lf 35738221912093) (lf 15101272225) (lf 92368640737296)) (node (lf 12684894365) (lf 12953559201) (lf 17114718439) (lf 16643981347)) (node (lf 10920940888539839889416) (lf 7449747535) (lf 3326211) (lf 876611))) (node (node (lf 2751602697) (lf 12148170917) (lf 15101239453) (lf 3293515)) (node (lf 3691175955) (lf 139101174472877) (lf 61029808136231) (lf 100066027552796)) (node (lf 123705863954577) (lf 13758931077) (lf 129757943038128) (lf 15771959336)) (node (lf 1053944579064430754) (lf 6510223437) (lf 3408153) (lf 139652204838996)))) (node (node (node (node (lf 1597573) (lf 16644923512) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 119311307415701) (lf 3457321)) (node (lf 113811198713999) (lf 16711606441) (lf 69825364451415) (lf 3424615)) (node (lf 18790662164) (lf 34638307647519) (lf 16712016103) (lf 123155906297886)) (node (lf 11611218085) (lf 7047094281) (lf 16980598971) (lf 116560447045686))) (node (node (lf 10000343173) (lf 35737416622097) (lf 999917878962176150) (lf 3473717)) (node (lf 10403094675) (lf 12819325083) (lf 122609976598687) (lf 3539321)) (node (lf 981886983952621714) (lf 140200551833759) (lf 1941709) (lf 1597603)) (node (lf 127005338443943) (lf 5436448837) (lf 140204511707358) (lf 15772155968))) (node (node (lf 13355835527) (lf 12953460905) (lf 14967070931) (lf 3547567)) (node (lf 83418980840616371454885892) (lf 68723570810909) (lf 15235326117) (lf 9664225296)) (node (lf 52231030431759) (lf 565315) (lf 17114718383) (lf 17046683683)) (node (lf 11342766245) (lf 14966989007) (lf 3514795) (lf 16644595832))) (node (node (lf 92918464454791) (lf 1499191) (lf 16980287693) (lf 3391829)) (node (lf 5838725143) (lf 139100905971869) (lf 13208364209916567142438) (lf 116558702215196)) (node (lf 1008911880453079196) (lf 5839118407) (lf 1859795) (lf 100067638165556)) (node (lf 3288702989) (lf 123709085573265) (lf 3522841) (lf 15772336214)))) (node (node (node (node (lf 1335443) (lf 17047576702) (lf 1335443) (lf 1335443)) (lf 91277957943850287122137102) (lf 188022797295686) (lf 3195179)) (node (lf 10035389090457605750792) (lf 16711688361) (lf 140202833862875) (lf 3178861)) (node (lf 1269787) (lf 106115691405471) (lf 1908905) (lf 138549069316126)) (node (lf 12148121765) (lf 1477237857751449608) (lf 9372081034554964132026) (lf 12214689846))) (node (node (lf 13221798021) (lf 11215841098488869093392) (lf 123709622509781) (lf 3424567)) (node (lf 14161240211) (lf 9224227824150620029082) (lf 1843297) (lf 3416479)) (node (lf 1279055281468424212) (lf 1581121) (lf 15906480301) (lf 14362632278)) (node (lf 127005875364007) (lf 15906513101) (lf 1148555359906676926) (lf 14227767363))) (node (node (lf 1122313) (lf 12282405043) (lf 15101288661) (lf 3342661)) (node (lf 99516339626117) (lf 139101174472891) (lf 129757943185604) (lf 136349106503696)) (node (lf 8191210140627843104918) (lf 1728707) (lf 131407143362735) (lf 105564391079976)) (node (lf 15637815465) (lf 16040714439) (lf 3178765) (lf 17047249022))) (node (node (lf 9887797121270329483268) (lf 170427993604118) (lf 1008926177527169180) (lf 3473751)) (node (lf 47832447049751) (lf 1564735) (lf 1071984270166999238) (lf 10469859356)) (node (lf 319523) (lf 6912794631) (lf 1024121) (lf 116560312827956)) (node (lf 11879686285) (lf 15101206673) (lf 3440925) (lf 126458870415456)))) (node (node (node (lf 872488965) (lf 12819226791) (lf 1540282755446259734) (lf 3326251)) (node (lf 7674638256168252850316) (lf 136352328220840) (lf 123710025162911) (lf 3342703)) (node (lf 102815008792731) (lf 106115691307167) (lf 909419) (lf 12080021539)) (node (lf 30239724216359) (lf 1679555) (lf 16980484285) (lf 139650191573046))) (node (node (lf 2617434119) (lf 12953460911) (lf 123159866687700) (lf 3277117)) (node (lf 3556941843) (lf 68723839311931) (lf 193520556818512) (lf 3441023)) (node (lf 10805813403) (lf 175926223028272) (lf 1957999) (lf 15436374118)) (node (lf 8486322024707295297670) (lf 1941709) (lf 3227907) (lf 15033172035))) (node (node (lf 2751537159) (lf 12282388627) (lf 14698586269) (lf 3490121)) (node (lf 810733704834072708) (lf 106115557138605) (lf 129757942939812) (lf 10469269532)) (node (lf 88521357631633) (lf 5167947781) (lf 130857723297968) (lf 117659019165736)) (node (lf 1532077) (lf 16040714383) (lf 3227925) (lf 14227955796))) (node (node (lf 918828892453707908) (lf 12819292311) (lf 69825498701915) (lf 3375457)) (node (lf 118209782145171) (lf 35738356211759) (lf 1908841) (lf 10603487262)) (node (lf 1859747) (lf 118211393151111) (lf 1024053) (lf 12080472116)) (node (lf 15906218149) (lf 14295916691) (lf 3178789) (lf 138553498501216))))) (node (node (node (node (node (lf 1106053) (lf 138553901154406) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 1744981) (lf 3375401)) (node (lf 113809185431687) (lf 16711606453) (lf 69825498701903) (lf 3514795)) (node (lf 819742003734659206) (lf 69823350956063) (lf 1908967) (lf 10603749406)) (node (lf 10773096719422698307588) (lf 5436399685) (lf 16712007896) (lf 105565330604086))) (node (node (lf 4630683653) (lf 8781505959783715618958) (lf 122609976631447) (lf 3375413)) (node (lf 1812111379) (lf 12685107355) (lf 122610245099679) (lf 3449251)) (node (lf 981871590655615122) (lf 140200551866527) (lf 1941613) (lf 12886237248)) (node (lf 56628540137479) (lf 1794243) (lf 210015244501054) (lf 123158187999296))) (node (node (lf 10134560903) (lf 12953460909) (lf 1794259) (lf 3473729)) (node (lf 3556941829) (lf 68723839311917) (lf 1013431976446263456) (lf 98965710602256)) (node (lf 10537312397) (lf 12953460897) (lf 16040911055) (lf 16644333688)) (node (lf 10920940892388331929608) (lf 6375989319) (lf 3350935) (lf 1925187))) (node (node (lf 139273) (lf 12685058213) (lf 16980385997) (lf 3342667)) (node (lf 5838659603) (lf 139101174472861) (lf 1612349146718330950) (lf 105563585773596)) (node (lf 123708011454623) (lf 14295801989) (lf 2056419) (lf 136350717116456)) (node (lf 1417261) (lf 6510223377) (lf 3424537) (lf 123159664394326)))) (node (node (node (node (lf 1204359) (lf 16912449643) (lf 1204359) (lf 1204359)) (lf 3154436111) (lf 14295802005) (lf 3506473)) (node (lf 96217938911367) (lf 12953493673) (lf 69825364418639) (lf 3457383)) (node (lf 153933104447496) (lf 69823216672815) (lf 15638257833) (lf 126454441230366)) (node (lf 99517145063557) (lf 1477237857751449668) (lf 17114816731) (lf 117659958689846))) (node (node (lf 10000375941) (lf 35737416605737) (lf 972895731106496662) (lf 3522869)) (node (lf 10403111059) (lf 16845889723) (lf 140202699579551) (lf 3187075)) (node (lf 1286173) (lf 140200551768223) (lf 1941677) (lf 14227767331)) (node (lf 127005875314855) (lf 7315529805) (lf 140204511707326) (lf 136352327729216))) (node (node (lf 11208417415) (lf 11879653521) (lf 14967070875) (lf 3178821)) (node (lf 99516339626131) (lf 95509714816837451367415836) (lf 15906709669) (lf 116557896908816)) (node (lf 10551960982613777399830) (lf 581699) (lf 16040714415) (lf 17046986878)) (node (lf 11879653543) (lf 16040730831) (lf 3547567) (lf 16912449603))) (node (node (lf 92918464454789) (lf 34638307581975) (lf 14295867549) (lf 3539285)) (node (lf 3691175943) (lf 139100905906333) (lf 128108608413863) (lf 117658213859356)) (node (lf 1008911880453062800) (lf 6912860231) (lf 1859763) (lf 105565196386356)) (node (lf 7315267629) (lf 14027448465) (lf 3326235) (lf 136353804124246)))) (node (node (node (node (lf 1597587) (lf 138555109113976) (lf 1597587) (lf 1597587)) (lf 11879702695) (lf 188022797295638) (lf 3244331)) (node (lf 6493974569610265067656) (lf 105565331554472) (lf 123710025195679) (lf 3309933)) (node (lf 50029859676187) (lf 140200686117051) (lf 16712016041) (lf 139648580960286)) (node (lf 12148056197) (lf 1477237857751433224) (lf 2072701) (lf 15772074038))) (node (node (lf 7231862348606289805445) (lf 11215908654132681342992) (lf 136903762043093) (lf 3473719)) (node (lf 7748434236364146507923) (lf 1548349) (lf 193520556818512) (lf 3539325)) (node (lf 1279055281468424204) (lf 1441187619047702576) (lf 16980484301) (lf 15033172003)) (node (lf 127005875298439) (lf 1679557) (lf 3162371) (lf 14228676692))) (node (node (lf 1140924423) (lf 12550840499) (lf 16980386011) (lf 3375433)) (node (lf 117108525670533) (lf 103916399665309) (lf 129757943185572) (lf 138548129792016)) (node (lf 8191210140627843104910) (lf 1859779) (lf 140203773255855) (lf 11274838056)) (node (lf 8560081976655523119240) (lf 13893165199) (lf 3211535) (lf 117661971955796))) (node (node (lf 86321394720901) (lf 1396149973036613654) (lf 1135030266031079580) (lf 3490135)) (node (lf 84023517546408279781031942) (lf 35738356244535) (lf 1071984270166999206) (lf 136349911810076)) (node (lf 1351843) (lf 56630687948871) (lf 991317) (lf 117659824472116)) (node (lf 15906250925) (lf 1008921229322190992) (lf 3522845) (lf 15033262176)))) (node (node (node (lf 1409359877) (lf 11745419407) (lf 119311441748167) (lf 3457327)) (node (lf 7674638256168252850312) (lf 1531963) (lf 140202833862863) (lf 3482023)) (node (lf 120407194837147) (lf 140200686117039) (lf 1941739) (lf 12080930868)) (node (lf 56628003282983) (lf 1925325) (lf 139105000063164) (lf 12885450816))) (node (node (lf 4764917767) (lf 11879702673) (lf 136354006221012) (lf 3350935)) (node (lf 5704425491) (lf 35738221977645) (lf 23623114832) (lf 3506559)) (node (lf 103914386186381) (lf 175926223011888) (lf 69826438291535) (lf 1925155)) (node (lf 1384489) (lf 1679501) (lf 3252619) (lf 15033983072))) (node (node (lf 1140924421) (lf 6863008549520194945170) (lf 16980336797) (lf 3539273)) (node (lf 954848892909928580) (lf 106115557138589) (lf 1892455) (lf 10940022812)) (node (lf 106113677910173) (lf 5704818693) (lf 1071986469257216176) (lf 123156577386536)) (node (lf 1925293) (lf 8781650092566125265038) (lf 3277077) (lf 15772319828))) (node (node (lf 17043571204103) (lf 12282290327) (lf 53332690034719) (lf 3408225)) (node (lf 100615985488007) (lf 35738356211743) (lf 8121032807) (lf 92369580261406)) (node (lf 1351717) (lf 127007486173319) (lf 696373) (lf 15772057652)) (node (lf 12684992653) (lf 14698602707) (lf 3309861) (lf 139653010145376))))) (node (node (node (node (node (lf 1204357) (lf 139653412798566) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 186922681532436) (lf 3408169)) (node (lf 96217938927759) (lf 12953510057) (lf 53332689936415) (lf 3539297)) (node (lf 1543675913) (lf 69823216705591) (lf 16712016103) (lf 116558836432926)) (node (lf 10773132750418740527108) (lf 4765294601) (lf 17114833147) (lf 12214362166))) (node (node (lf 4630814725) (lf 1450033) (lf 118211661586583) (lf 3391797)) (node (lf 1812127763) (lf 16845873339) (lf 140202699612319) (lf 3473785)) (node (lf 981886983952629915) (lf 105015642808479) (lf 1639370194860736556) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 1720444884026638398) (lf 126456722931776))) (node (node (lf 13355786375) (lf 11879686289) (lf 2056411) (lf 3506497)) (node (lf 5704425477) (lf 68723839311901) (lf 1892579) (lf 100065222246416)) (node (lf 6936696433977169445004) (lf 869299194305052832) (lf 16040911023) (lf 16912449571)) (node (lf 10920940892388331913224) (lf 7449862223) (lf 3449251) (lf 1597547))) (node (node (lf 2751602697) (lf 12148056213) (lf 15101173917) (lf 3178833)) (node (lf 2080563207) (lf 103915996946589) (lf 1612349146718330918) (lf 10469531676)) (node (lf 106113677893777) (lf 954875284410613892) (lf 2056403) (lf 138549740404776)) (node (lf 3288703013) (lf 12396644407632502292496) (lf 3473689) (lf 126458199326806)))) (node (node (node (node (lf 1335431) (lf 16913358972) (lf 1335431) (lf 1335431)) (lf 4228243471) (lf 972894631594852500) (lf 3522857)) (node (lf 113810124955783) (lf 16711688373) (lf 69825364418591) (lf 3506535)) (node (lf 18790662152) (lf 69823216672799) (lf 136904835915945) (lf 10604077086)) (node (lf 12148088997) (lf 1477224662940811272) (lf 17114816699) (lf 123157516910646))) (node (node (lf 13221601413) (lf 35737416605713) (lf 999917878962077846) (lf 3359031)) (node (lf 12013723795) (lf 12550824091) (lf 140202699514015) (lf 3219847)) (node (lf 10478020865789331144716) (lf 7084410014100092207262) (lf 16980484301) (lf 14228414548)) (node (lf 127004935774343) (lf 14027432133) (lf 140204511576254) (lf 138551351017536))) (node (node (lf 13355901063) (lf 12953460881) (lf 14698569883) (lf 3227973)) (node (lf 117108525670547) (lf 106115557187765) (lf 15637979301) (lf 117657408552976)) (node (lf 7010483411371519295630) (lf 1614019) (lf 140203773452495) (lf 98967321215016)) (node (lf 11342766217) (lf 14027448463) (lf 3383707) (lf 16913031292))) (node (node (lf 92368171745412) (lf 170428463505446) (lf 16980287645) (lf 3359063)) (node (lf 5838659591) (lf 7084401006900703232156) (lf 127008828350631) (lf 123155772080156)) (node (lf 1335331) (lf 6912925767) (lf 1728691) (lf 12080144436)) (node (lf 11879686309) (lf 15101206733) (lf 3375389) (lf 138552827412566)))) (node (node (node (node (lf 873787397950718084) (lf 139654620758136) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819243183) (lf 188022327394326) (lf 3260715)) (node (lf 7674566190327676371080) (lf 136351657132200) (lf 123710025162959) (lf 3285391)) (node (lf 10404369013426501148690) (lf 106115691372703) (lf 16712016041) (lf 11274616867)) (node (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 208915598770236) (lf 136351656640566))) (node (node (lf 1105927) (lf 11879702697) (lf 136904298930391) (lf 3506487)) (node (lf 1220629) (lf 35738222026805) (lf 193520556818512) (lf 3359103)) (node (lf 1279055281468375052) (lf 1441187619047702576) (lf 16980484269) (lf 15033720928)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 3187075) (lf 14362001475))) (node (node (lf 2751537159) (lf 12148170899) (lf 15101288605) (lf 3424585)) (node (lf 117110136348821) (lf 139100906021045) (lf 127558517031076) (lf 139647641436176)) (node (lf 8191210140627843072142) (lf 1613893) (lf 9372022478413690945710) (lf 13087604776)) (node (lf 10994736881380318609442) (lf 16040845519) (lf 3457297) (lf 123159530176596))) (node (node (lf 95118293082253) (lf 12282388647) (lf 1826911) (lf 3539287)) (node (lf 100615985488019) (lf 35738356244511) (lf 1044962122311188646) (lf 138548935098396)) (node (lf 1368227) (lf 56630687883271) (lf 991285) (lf 123157382692916)) (node (lf 12684992677) (lf 14430150867) (lf 3490079) (lf 15772418144)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 122610110881991) (lf 3178801)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 123710025097375) (lf 3252619)) (node (lf 102815008776339) (lf 140200686117023) (lf 1958123) (lf 12214255651)) (node (lf 56628540153895) (lf 1695939) (lf 2089087) (lf 13087801408))) (node (node (lf 4765048839) (lf 97318390276241) (lf 136354476007638) (lf 3375425)) (node (lf 1946329093) (lf 35738221977629) (lf 15101321433) (lf 3539327)) (node (lf 10537361549) (lf 12953575601) (lf 69826438291503) (lf 1335403)) (node (lf 57727112241161) (lf 1695823) (lf 3260675) (lf 15435874371))) (node (node (lf 2751537157) (lf 1482805) (lf 15101239501) (lf 3162443)) (node (lf 1237015) (lf 139101174472885) (lf 61029942616135) (lf 92369446043676)) (node (lf 123705863954589) (lf 11953868503918561476612) (lf 130857723101360) (lf 126455112319016)) (node (lf 1532079) (lf 1712209) (lf 3277079) (lf 136353669906516))) (node (node (lf 9961593105864873598982) (lf 855784546461073558) (lf 53332690001999) (lf 3440993)) (node (lf 118208171532423) (lf 69823350956087) (lf 66527500754985) (lf 98966650126366)) (node (lf 29140078370853) (lf 127008023044231) (lf 2039929) (lf 136351522422836)) (node (lf 15906349229) (lf 14430134419) (lf 3326245) (lf 15435915366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x104a40dc2fd0671 0x1094258481d86de 0x10962b7844b04fe 0x207e2f286a50cfd) (w 0xc3c2d248218972 0x7dc0fc81469047 0xc5418e81e2828f 0x173c337841883f3)) (q (w 0x120c18ac10f0bc2 0x20962418418863b 0x19ba413c4a90851 0x20ae32a88298d72) (w 0x19cc2e4868d09d1 0x14040cf84190b93 0x1ae4317482d86de 0x9c4418c5e1105f))) (q (q (w 0x32441ac10b1067 0x20e62448822906f 0x9ba358c6b30d61 0x6140eb830d0336) (w 0x16dc2de85fb0c2a 0x61600185b50b76 0x9a20cdc0f10215 0x21404c483b831e)) (q (w 0x16aa042c3a700f6 0x20a42f0483d8ace 0x21060878415107f 0x19c42e386bb0b49) (w 0x210e07982708b8f 0x105a422c6b90d6d 0x171c20a484781e6 0x212e079848f1093)))) (q (q (q (w 0x6ea412c0eb1049 0x1e02426c21b04f2 0x14a43f0484f8a52 0x1ebc0b2871290a3) (w 0xc6c0f148538ff6 0x1acc2f843138626 0x1eb242ac67d0be3 0x215e3fc871102ca)) (q (w 0x1adc42cc6b90cf5 0x18a242dc4bb0d6f 0xc7c2d746298d4a 0x19aa42fc4ad10bb) (w 0x218633e866b8d66 0x19ba431c52909a5 0x2196209885990b2 0x1a0a433c1ad09ed))) (q (q (w 0x21ae32388698d0a 0x18fa436c5870b39 0x7e43f1486f905e 0x9ba438c72f0fba) (w 0x1672106c20f041a 0x19e4331420f8ad2 0x21ce0eb83970c32 0x186a43ac0d1002d)) (q (w 0xcea30dc1d70b8a 0x21ac19d487785e6 0x1acc31348798976 0x1d143e5801690f7) (w 0x21f619181e28f97 0x1a8a43fc53703c5 0x220632186a38d4a 0x1562441c6b90d11))))) (q (q (q (q (w 0x14a42ad48858a52 0x222622e83a6910f 0x155a30cc61903ad 0xed41d3488b87a6) (w 0x63c0ea488d8886 0x14c41208562911f 0x173c33784149123 0x972449c67b0cdf)) (q (w 0xa4c14781b703be 0x21bc19c489582ee 0x21d606c8874912f 0x103a44cc365081d) (w 0x36444c488d911a 0xfdc1a880f9002e 0xebc1d984d29137 0x227e17f826e913b))) (q (q (w 0x228617f889704dd 0x228e30486a50c85 0x104a452c5910ae1 0x9bc31b85cb0cea) (w 0x19c2453c2ff0902 0x22a635d86718d4a 0x195a455c3050675 0x22b633f86578d4a)) (q (w 0x22c625d88af8726 0x18ca459c5870b55 0x9bc319c6bb0d4a 0xba40f148b58b4a) (w 0x18263528608916f 0x9ca45bc2d7116d 0x104a45cc5cf0c5e 0x14d426a48bb8902)))) (q (q (q (w 0xb6417681e2917b 0x22262388888917f 0x1692460c18f09a9 0x122425d88c38d6e) (w 0x17142e148c5860a 0x171612b80b48b87 0xe5c2e986ad0cbd 0x231e12c85708ba7)) (q (w 0x22542b884510b25 0x5540ab80ad084e 0x1a1433a442780a2 0xa52464c6370b27) (w 0x22d2465c26304ee 0xce2466c489061e 0x12e2467c4b910d6 0x14cc1d3486590ca))) (q (q (w 0xd442b0855b0792 0x15840fa85588a67 0x234642c84b883eb 0x16c4469c41f0b09) (w 0x234e46985aa91ab 0x1dca46bc4350b09 0xa4446b88d98af6 0x235410d8279036e)) (q (w 0x1dd246dc05102ee 0x6dc14888dd8af6 0xf442d8821b04f2 0x5dc1a888db0702) (w 0x1dc04c48db80a2 0x19416386c50dc2 0x178431f810f0672 0x3c413a862f0b9e)))))) (q (q (q (q (q (w 0x1db246fc57b0ed6 0x7340e788df0af6 0xc7c0f181b70522 0x163c179821b04f2) (w 0xf241e885ab0b62 0xd441c083a307aa 0x1044028819902ee 0x19d420b43a391b6)) (q (w 0x237e13a86370b96 0x9ca470c15b0139 0x172e33a85cb0c6e 0x13c41d146758832) (w 0x163425843a389da 0x16c42d683d111c7 0xf4422584b091cb 0xab415485ab0ae2))) (q (q (w 0x9e40db8293065e 0x10441d188e50436 0x1440bb84b311b6 0xaa627784f109da) (w 0xe8e10a81cd036d 0x78a154c5790551 0xa1446e444b8b1e 0x5dc2b081cd036e)) (q (w 0x237616088a091b7 0xf2446d82150ac1 0x13c402883510702 0x3c433a48db89da) (w 0x23961e485608ceb 0x854473c3510702 0x23a60288177036e 0x1b9a18ec0eb0639)))) (q (q (q (w 0x12e2475c6cb02b6 0xda443248ed8cf6 0x1e0a477c8db0902 0x8540db82850af6) (w 0x196a478c1770ac2 0xf24478465b8d0a 0x1441a888ef0702 0x1daa477c4ed09e2)) (q (w 0x1e12453c8a70af6 0x229e24088a70cea 0x30436b88e10df1 0x1784087810b00ca) (w 0xf2431787150b9e 0xe04139848307aa 0x1e6c3c180f10cea 0xa4c0e681cf114e))) (q (q (w 0x236c47781ad0522 0x1440cc836906a2 0x1dcc46e87a0839f 0x6b414882930f16) (w 0xb1c45046758332 0x1c1c0ab815b0dd6 0xf7c1d988c507ea 0x86c10a85610ab6)) (q (w 0x12cc0db878b043a 0x17aa453c19902ee 0x231608885eb8b9a 0x144453828511b1) (w 0x19d633a84f109da 0x19d43d0828f11b1 0x235c20f84230fc6 0x13b42c281cf06f2))))) (q (q (q (q (w 0x37c08741cf8552 0x19d606186e08553 0xa453c3df0979 0x4422ddc5bd0b76) (w 0x46c0a945bd9042 0x236e031810e9043 0xd9a0e7c579039d 0x157446ec033075e)) (q (w 0xff445248e189aa 0x23c606f810a91df 0x197c2db86930a4d 0x238426948f3872e) (w 0x183e2e6860e91c3 0x9bc47ac5cd0c71 0x12f4456838e91ef 0x18b62e6862c91f3))) (q (q (w 0x12f247dc0c30221 0xf9447c48ad915a 0x185630a81d691f3 0xe5a47ec0690721) (w 0xb3c0f146618cc2 0xb9c16a81e2859f 0x234e2c388d291ff 0x78c0db858b118d)) (q (w 0x15840fa8215039a 0x14e426a490182ee 0x163c0e583a703c6 0x9e42d581b70b1a) (w 0x161446a841f0436 0x240e028817706a2 0x13c4276880f1032 0x1352482c37909de)))) (q (q (q (w 0x1acc2f149078a52 0x237426946278c4e 0x204c48389010a52 0x24142c288d3083a) (w 0x13c4276805106a2 0xd9a359c40509de 0x23762698033076a 0x2372465c1cb1195)) (q (w 0x1c44a48dd880a 0x9dc13188cb032e 0x14d41d385890ae2 0xd4446e851d03f6) (w 0x10740e5805102ee 0xde427784ed0b0a 0x232e2be874e912b 0x20de074830f106d))) (q (q (w 0x13b427881cd110d 0x2416317889e91bb 0x179c32cc69d0cb1 0x19d606486749213) (w 0xe9a12ec0b104b9 0x190c19d48bd917a 0x1a403286c29217 0x243e41b86fc921b)) (q (w 0x444488c81f0979 0x22f62c488bc9227 0x9d248ac53709a9 0x1734343491781d2) (w 0x173644f8639097a 0x18e602883b11201 0x9dc2b885231179 0xde427784ed06a2))))))) (q (q (q (q (q (q (w 0x22f420e8584917b 0x13c444348bd89da 0x1440bb81b7042a 0x13b444a88dd117a) (w 0x24142e788ec910f 0x22f6418810e912b 0x19ac2f148dd84ea 0x1e640cc890491db)) (q (w 0x16dc2da80029203 0x1c4c08e81588b6b 0x43c23b848901be 0x1a410e821b112a) (w 0x14ac3b381b7074e 0x6640bb88e10522 0x1bdc3cc880f080a 0x16de02883510186))) (q (q (w 0x44403482910ecd 0x15f43c045b78b6e 0xcec11385b7112b 0x24042e785e10c7e) (w 0xde427784f109da 0x16de359879905fe 0x16de2db82851129 0x173e2db82890f5d)) (q (w 0x1c4a213c161084d 0x14ac1fa8427106e 0x86c10a855b0ac2 0x6dc3c081df043a) (w 0x161420f8293051e 0x5dc25985cf0f32 0x13bc27884ed00a2 0x203c359859f06f2)))) (q (q (q (w 0x245a1fac5b70f5e 0x221c1fa441f861e 0x172c20b43f58af2 0x1e642dbc0f1084f) (w 0x173e34e860a8b97 0x20fc20b460b8bce 0x221e078819b0d67 0x43a225c5230895)) (q (w 0x3c413948e181da 0x179635285e49203 0xbf413a49058c86 0x120446888ba9233) (w 0x24762c385ac9237 0x16121d1c1770745 0xfd4276891f8876 0x1e321fac4b3080a))) (q (q (w 0x1c02490c7a30512 0x10d4474492381d6 0xd441c048e98f42 0x15841ef85cc924b) (w 0x249446b87e30f16 0x13c4028819911ca 0x247447484ed07ea 0x86c10a81ab0366)) (q (w 0x13b42c283f509e2 0x23a603081108b9b 0x2212493c1ef1229 0x24a61a883810792) (w 0x1f8c45082bf0dd5 0x1e843c587731112 0xde446b88d30fba 0x6b414881cd11ce))))) (q (q (q (q (w 0x13c4028819906a2 0xe9a444c4ed07ea 0x10742b885890c72 0xd443ee843b06f2) (w 0x13bc27884ed0966 0x1440bb81b704ee 0x9dc21a892884ef 0x13c402885cd1112)) (q (w 0x9de276858507ea 0x17362c2843511cd 0xe8c2e688510ab5 0x13b402882770512) (w 0x9de2ca83f509e2 0x19da2e6c3f70855 0x18e645d80c1118a 0x6da444c5b70fe1))) (q (q (w 0xd9426b48d3850a 0x95c44d810491cf 0xed41d384470ae2 0xfdc446840f0856) (w 0x21d42778379086a 0x6cc1a8817700a2 0x13b4472487583c2 0x1441a8838109e2)) (q (w 0x43a43ac875042a 0x234a446c33d120a 0x1440bb829110ea 0xfd40e787e090eb) (w 0x21d643a83f584ee 0x44244dc57b0fc1 0x3a445c48d3818a 0x24ae03b809a9253)))) (q (q (q (w 0x1eba496c5b70fdd 0x216425d492f8af6 0x242408749318832 0x24ce123809a9213) (w 0x1da249ac31702ad 0x2d249bc75b0902 0x24ee06789398232 0x16ca49ec3fb04b6)) (q (w 0x6642e5493f864a 0x18e437b45cb8fde 0x944389815702b6 0x20642b081f5063a) (w 0x9f43b385b100d2 0xa2c0d9828904f2 0x73c3c087ef0b96 0xf441e483d506f2))) (q (q (w 0x9dc27884ed06d2 0x235c1c041cf90ea 0xfd40e7827786a2 0x12f20e7c05109da) (w 0x1ae432a43f590d6 0x18e62be87e08b97 0x18bc35cc6b90c09 0x21d62be87a08c5f)) (q (w 0x1f8a425c30f1095 0x15f43c549418afa 0x25162be87d49287 0x251e15882af0ae1) (w 0xcf249fc58f127d 0x12f434186850c8e 0x2526118833c8d07 0xb3a4a5c5790ee5)))))) (q (q (q (q (q (w 0xf441c042cf85b6 0x253646a85b10703 0xd440bb81b70436 0x15ec3bb494f80a2) (w 0x10e42bc88d892a3 0x1e6246cc58512a2 0x6642c388d9125a 0xe042d548d986d2)) (q (w 0x73c4a7829111b2 0x1441a884f109da 0x9d4418810a8703 0x1ddc3eb80e90192) (w 0x12b424c870b0f1e 0x16ac291890291b3 0xbcc46b819911b2 0xa441c0837911aa))) (q (q (w 0x13c427784ed129e 0x9e44a64381839e 0x13b402883510702 0x10dc444438189e2) (w 0x1ff43cd83690b0a 0x13b40e783810332 0x161421c894089df 0x1ff427782850f06)) (q (w 0xe060e784ed0702 0x1352276c57b1031 0x2062277c4d7076e 0x23563f188898af2) (w 0x103a46cc0c3110d 0xb1c19e490387ee 0x123c18285a4925b 0x253e07988de929b)))) (q (q (q (w 0xece2b083b30ab5 0x22f607488bd122d 0x71248bc60b0221 0x30c371495180d2) (w 0x255635286ba92a7 0x255e28384c709ed 0x1f2a4acc4970851 0xb840f1495b81f6)) (q (w 0x12842d742d185a2 0x14f429f887292bb 0x258626384f492bf 0x1a324aac9550d15) (w 0xfa4262468d8d3a 0x259624d84c492c7 0x259e1f484970989 0x103a35cc6b90d11))) (q (q (w 0xda427b4969899e 0x20a4350496b8332 0x25be08d82b292db 0x1732454c8a90829) (w 0x15d43f049718866 0x14a42ce49738ae6 0x14742ce880e92eb 0x15942d649778a46)) (q (w 0x170e2e1800292f3 0x13da4bdc499085d 0xe524bec4c70a0a 0xdbc46f497f80ce) (w 0x260e04381569303 0xbc2194c32910f9 0xa9c2b8487d83be 0x19263258648930b))))) (q (q (q (q (w 0x22a624788a91299 0xe424c3c44b0b59 0x1a2a2e5c6890b96 0xb4c0f146898d4a) (w 0x131c279468b85c6 0x17e632585f88d4b 0x16c42d7854b0895 0x201416386f09313)) (q (w 0x26362b284d89317 0x112c0f183250b5d 0x155e28f8556931f 0x100a1c1c3510705) (w 0xd3c1b3440386a6 0x6de0bb81b686cf 0x6e20ddc1770375 0x5d40cb41b982ee))) (q (q (w 0x21360bb884c832f 0x972445c51f1115 0x1464293425d855e 0x69e0b981a68a4f) (w 0x15021afc34b06bd 0x5c40c345418a36 0x14ce0ee8532830f 0x2124afc51b12bd)) (q (w 0x5c40c240858022 0x17062e08002830b 0xa2dcc5b90005 0x174402040038b7e) (w 0x16fe30881d68083 0x75a2e8c61303ad 0x187410941d78c2e 0x184632f83968427)))) (q (q (q (w 0xe5a309c663072d 0x1a742eb43978cca 0x84e34e82128baf 0x17da2f4c6850bd1) (w 0x1a1402045f78d0a 0x17d632585f48083 0x16fa2ecc64b0bb1 0x1ab430845bf8d5a)) (q (w 0x16e635785b88c23 0x176a2e8c6af0ba1 0x1a7c32745db8d3e 0xe34b80028c2f) (w 0x19420ebc69703ad 0x19e42e0461d8cf2 0x184e33c86128b83 0x17b22ffc63d0bfd))) (q (q (w 0xe7c00b45ed8c7a 0xd4e1a98016873f 0x5a1a7c34f002d 0xd2400b463d8f8e) (w 0xd461a880168693 0x5a1aac355002d 0xe9400b439b8736 0x192e3ab8016874b)) (q (w 0x5a327c7b5002d 0x1f3c00b46518f3e 0x198e3e980168cbf 0x5a332c7b9002d) (w 0x1f0400b46798f12 0x1a5e3de80168d0b 0x5a34ec771002d 0x541d340178dd2)))))))) (q (q (q (q (q (q (q (w 0x1a7e39583a6802b 0xe9a005c00b074d 0x1d0434f40118022 0x9760bc825c874f) (w 0xd2231ec73f0c79 0x5ec1aa43498e52 0x192e38c864a86ab 0x1942327c72f0c9d)) (q (w 0x1d2432f46518e4a 0x198e3a686628cbf 0x19e2332c7330cc9 0x1cec34246798e42) (w 0x1a5e39b86968d0b 0x5a34ec71d0d39 0x1404240178dba 0x4400a87ca810b))) (q (q (w 0x210a34fc80b0016 0x23d413846ad85fa 0x1562374c6bf0d5f 0xce2395c52b07de) (w 0xdbc3bc47419102 0x14342a1855a8eaf 0x16bc110832e8ee3 0x1b82197c5871166)) (q (w 0x13d23c4c2c1058e 0x101a3cfc543035a 0x1ee608887b591da 0x22b41ca47bd8186) (w 0x1f1e2c385ae8f83 0x90e121823903c5 0x26a3e7c0e30b75 0x11ec2d247d387be)))) (q (q (q (w 0x23b605f8110915b 0x25ba4c8c47d0971 0x5c40e0499384aa 0x3e405a499582e6) (w 0x95c4ccc3ff132f 0x177a4cdc0cd0232 0x12e207ac0f50006 0x11ec45685df8d6e)) (q (w 0x267e0718270933b 0x12e24d0c5cf0d4d 0x12b43e349a388f6 0x1e6c18f8700934b) (w 0xc5c18c8714934f 0x38408549a7934e 0x128c34f49a9817a 0xb340eb863a9357))) (q (q (w 0xb3618f87c683af 0x13a2001c0030bb9 0x3641a445dd833e 0x129434f463b81a2) (w 0x2e42e049ad8956 0x4400a8650935f 0x1d404f49b18016 0x2c00886629367)) (q (w 0x1dc04a49b59026 0xc242d249b78102 0x1f3e07687ce8613 0x9c24dcc069021d) (w 0x17e40a649bb81d2 0x26fe42285a4937b 0x270607c80ff0f95 0x168a4adc10312b5))))) (q (q (q (q (w 0x169a4e1c2070412 0xa624e2c2070412 0x187a4e3c26904a6 0x272e11a89c98b7e) (w 0x9ba333c6110ccd 0xcac3e349cd860e 0x147c10f88b6939f 0x5c40e149d182ee)) (q (w 0xc06549d382e6 0x275601e84e88007 0x275e1e283c709c9 0x276616f82dd0ded) (w 0x1aaa4eac03b13a9 0x12b438949db8bd6 0x150c2b049dd9032 0x278603481c293bf))) (q (q (w 0x16024f1c51b0b41 0x279608789db93b6 0x1c4a4f3c5430b61 0xf0c2d049e98656) (w 0xce24f5c4850976 0x28c00149ed85f2 0x27c6019834e93df 0xce24f9c0690221)) (q (w 0xe524fac2bb05ee 0x15c47049f787ca 0x27e601181c291c3 0x197a4fdc5430b65) (w 0x1a9c2c049fd81b2 0x182c0e349ff8b9e 0x196c354460b8222 0x27c60ba89f09403)))) (q (q (q (w 0x220619e88810b01 0x10ba501c10104fd 0x1eac4d84a0588ee 0x28161b48a049363) (w 0x206438989dd10b9 0x28260748272940f 0x282e20783b508e9 0x21b2506c5491165)) (q (w 0x28461748a0f8a62 0xfb40a8813f0135 0x3fc04080110956 0x2241f6809a9427) (w 0x15141bc83dc942b 0xf76255808907da 0xd1a50bc19904fd 0xc7c0ae8989048a))) (q (q (w 0x286e34d85409433 0x43a4b7c58b12dd 0xaec4f64a1d903e 0x8a4116861893db) (w 0x151c0d984f4943f 0x2c00886649443 0x712511c7eb002a 0x16ca512c33b1146)) (q (w 0xb1c37a4a278aca 0x284419485ae9453 0x192419c4a2b8b0e 0x28be1fb8430945b) (w 0x70a457c8af0979 0x24140884a318332 0x28d642285a69467 0x28de238845d0d3d)))))) (q (q (q (q (q (w 0x262251cc82f04e1 0x7e44c34a3b83f2 0x70a4c3c2450476 0x67c0e146b98d72) (w 0x28fe0b08346947b 0x20c420f4a41849e 0x151434f4a43821e 0x290e0748a42948b)) (q (w 0x1672523c6331071 0x177c2d24a498b16 0x22cc110898e8bbf 0x2062525ca110f8e) (w 0x1672526c7130912 0x293e0f188b70a62 0x27c2528c3570721 0x159427a4a538022))) (q (q (w 0x295628585430b56 0x73c2d5856509e5 0x29562858a550a86 0x23fc52bc32d1311) (w 0x11ec3094a5985ce 0x11ec3304a5b890a 0x544da4a5d890a 0x28d433d49b59026)) (q (w 0x1f8c2568706946b 0x22f617e88bc94bf 0x1c12435c86b0971 0x422530c7d1095a) (w 0x78a531c6370bd2 0x1782532c2450476 0xda421849299252 0x12ea534c0df14cf)))) (q (q (q (w 0x5a40fc111103e 0x18fa535c0d701b2 0x3441a84a6d9472 0x29c634384bc94df) (w 0x28e2535c0d114d5 0x87c0db4a7385fe 0x242a53ac4f709e6 0x18fc19d490b8bca)) (q (w 0x21b2539c2ff14e6 0xffc1a94a778776 0x12e435b85a094f3 0x29ee2fa81328d6f) (w 0x29f611e80870135 0x29fe2a5832d0b59 0x1c22540c40d04d1 0x1944fb4a8381d2))) (q (q (w 0xe341e284ba93ef 0xbf413843c587c2 0x275c25d4a8581d2 0x27264e4823293af) (w 0x1392426c84d03a9 0x275c1e0c3c30782 0x274014809a8787 0x2a1e117833c93af)) (q (w 0x10a2243c4870975 0x14343cf4a898946 0x246607489188f3f 0xe06279838109e9) (w 0x2c1a84a8b8b3e 0x103c22f84530152 0x21a43544a8d809e 0x2a463498526951f))))) (q (q (q (q (w 0x1ea549c3e50975 0xa604d809d0052 0xb41de814500f5 0xb604b809d03e6) (w 0x12e20a2c543130d 0xdbc43241f39126 0x261e414881c9127 0x1d7a039c5d300e5)) (q (w 0x15dc3a745d389fa 0x14b40c984d4952b 0x21fe196887e952f 0x73e27981cf09e9) (w 0x135254cc4830975 0x131c2694a9b898e 0x25542734a9d8a0e 0x2a7e1ef855e92ab))) (q (q (w 0x73a550c36f0831 0x105a551c507098e 0x19541c94aa59052 0x2aa623b8414954f) (w 0x9ba555c47903e5 0x3c420b4aad82e6 0x2ac603286ca955f 0xd341ef83f3071e)) (q (w 0x131c2b84ab38696 0x2ade2bc87b2956b 0x10d455cc57d0f65 0x2af603487bc9577) (w 0x42a55fc5790f99 0xc3c0a647b58f6a 0x20e424486bf0bf2 0x2b062be876e9073)))) (q (q (q (w 0x1dbc561c2910ea9 0x1b9c08e8704958b 0x1dba563c0c10d5a 0x1a43aa8ac70522) (w 0x1d52563c10f0216 0x2b26148810f00d2 0xd3455786770bd6 0x15ec3b78acb81e2)) (q (w 0x123c2e3841a959b 0x2b460618406959f 0x2b4e24082ff0b8d 0x145c3df85dd0ea9) (w 0x1a341a684fb0a16 0x2b5e2bd876e95ab 0x19da56cc34d155d 0x152c2d846af8d5e))) (q (q (w 0x2b762ba87b295b7 0x1dba56fc5730f99 0x25b42c04ae18aee 0xd34423496d955e) (w 0x2b960ca826895c7 0x1f143948adb149d 0x11ac00a4ae78b0e 0x150c2d54ae98f8a)) (q (w 0x22ec24085c695d7 0x19da576c34d0b8f 0x120c07989bd937a 0xd345674ae395c6) (w 0x26f420d4acf81e6 0x28041c849bd869a 0x152424e85b095df 0x54005834895e3))))))) (q (q (q (q (q (q (w 0x2bd623087b295e7 0x2bde2b985750f9a 0xd2c1a685030721 0x2bee281875495f3) (w 0x160257ec34d0bb9 0x1a42818af91402 0x2be6294886c9403 0xa3457fca010ea9)) (q (w 0x152425785b09603 0x1a844148aae9607 0x161c171859c960b 0x3541a44b078a6e) (w 0x2c045704b098156 0x9a40c782989603 0x2ac2bf82eb1617 0xa945854b0d8162))) (q (q (w 0x2c4055857f024e 0xce415a8b0a961f 0x2b9a585c79d0afe 0xbfc3e88ae9095e) (w 0x1efa08fc11f05e6 0x14a426a84c709fa 0x160427d8afb031e 0x47c58586430d46)) (q (w 0x2c3458785750f66 0x2c043ce87870892 0x2b8405880ab15be 0x9a40c68298823f) (w 0x2ba623786e695cf 0x2b84573c63b15cd 0x4b409482af054a 0x15d43d9857f0892)))) (q (q (q (w 0x2ba4580811f0692 0x47e56f85750f66 0x263c53b84af0015 0x4940ed81df054a) (w 0x11bc3e287290252 0x2dc41a4b0b8692 0x10ac06f8365081e 0x11ac092800b0956)) (q (w 0x1edc21a83f708de 0xbfc1a487c515da 0x11843dd8b0b0fa2 0xa4455e87549617) (w 0x1b9c586c57d0ede 0x34c5724b0f8696 0x2c3c56080d385d6 0x2c3e2c38a7e95cb))) (q (q (w 0x2c2c3d98ae50691 0x112408f87c90f3a 0xcb44ae4ae58f0e 0xbac5604b0b8b0e) (w 0x3c43578ad89623 0xd3403288f88d5f 0x89c3e948f98696 0x1924340833b097a)) (q (w 0x293a340c65d0cb2 0x1ca41ef809b047a 0x1a456147d38f8a 0x22434087d3071e) (w 0xd2c1a688f90d96 0x21fc3e3468185fe 0x1ca434087d1095e 0x4ec005859d0f8a))))) (q (q (q (q (w 0xbac3e28471027e 0x15a415784690f76 0xabc09581290f3a 0x11243c38ae504ba) (w 0x4ee1a4811f0f92 0x1dbc09fc46f1571 0x47c3e4813b051e 0x9761f584c48277)) (q (w 0x25d2157c83f0215 0x4ec09482a50562 0xf44216413b8892 0x10d421542b18856) (w 0x1f4e15784168d03 0x21fe07880c1069a 0x11bc3d980c9110d 0x2b961a6887f0dce))) (q (q (w 0x2b943db8abb0561 0xeec00a828f0ede 0x2b405987c50b3a 0x1f4417e85de8563) (w 0x12ac25487bb0e0a 0x2ae2572c477092e 0x1672572cae50d02 0x2b943b782690992)) (q (w 0x2cc055879d0ae2 0x1f1400a80b1015a 0x12e44308ad08163 0x11c43dd87b30dce) (w 0x13261a5846508d6 0x2c605883bb0b39 0x1eec436891b0fa1 0x21861a684650776)))) (q (q (q (w 0x1f4438284af0b5d 0x1abc17982ff05fa 0x1edc3e28861002a 0x2c6158879d0162) (w 0xac657a834d11b1 0x1b9c08c8acf0e09 0x52158c2ff0562 0x10dc215849708ca)) (q (w 0x2cc3e282b10f6e 0x3a40a642b1815a 0x12242d286bf0bf2 0x1abe3dd87d10e0a) (w 0x14d428883f10ac5 0xa443aa82310d96 0xcec15f82270ede 0x5435f86490672))) (q (q (w 0x1f1423b84ab0b4a 0x2c343d948618f6e 0xd2c3db88610d02 0x46437385c705fe) (w 0xbfc15887bb0d5e 0x2b40598113069a 0xabc20d42b18fa2 0x1dbc07880c10b8f)) (q (w 0x1204357c34d051e 0x1eec2308ab890c3 0x1dbc2c387d110c2 0x11ac3d94861851e) (w 0x10ac25580150afa 0x21843db8abb0f8a 0x2b405986e7024e 0xac43ce828f0ede)))))) (q (q (q (q (q (w 0x210a430c58b0b0e 0x106e20d867711ea 0xa3c3b7813f10c1 0x2c42c382b10f3a) (w 0x4fe28a87548163 0xce4320866b15a1 0x52453082b185fe 0x2c441a586e7024e)) (q (w 0xf4400a846b0f66 0x2cc3e2842b085a 0x210e15282b5015a 0x30c5688a7b0cd9) (w 0x10d43d98b110dce 0xad4089834b1086 0xbfc58787d09087 0x22dc3b748618672))) (q (q (w 0x17ac08580c110c2 0xad43e287290c92 0x49c557867701e2 0x504152834d0dce) (w 0x520a0c8430f6e 0x1ecc340846b0956 0x1dbc43f87b70afa 0xb9416f86e7024e)) (q (w 0x2c415281410f3a 0x1f1409d80b3015a 0x47c3e484490f0e 0x49e1da840e8163) (w 0x4ee1fb84351415 0x18ec09d8acb0f6d 0x4ee3e6857b0ede 0x4ec1a48b091131)))) (q (q (q (w 0x112408f87c90162 0x2b2456b41418f0e 0x210e55786770bd6 0x5041fb8acd0f6d) (w 0x47c3e480b10f9a 0xa3c56b41418f0e 0x3c442148618f3a 0xd340a084350f6e)) (q (w 0x47c3e480b10f9a 0xbf443041418f0e 0x1edc0788483137a 0x1a02421c7bb086a) (w 0x2b8c3e887b70952 0x1e7407482fd1072 0x542bd876f051e 0x4643828843024e))) (q (q (w 0x2c240a080b3015a 0x44c3c387c50276 0x1f3408f87c90892 0x2bf2056c7bb0162) (w 0x29b419c413b8a02 0x1f340568ab68283 0x8c419d40ad8162 0xbf4079841a9073)) (q (w 0x210e1488ad68837 0x1614430c439156d 0x2bf403485ca90ff 0x236628585848b97) (w 0x26ea430c8610f99 0x141c3df49bb861e 0x1a3c2c98aae937b 0x1d543df8afd1417))))) (q (q (q (q (w 0x21fc27d85150a0e 0x14442c2487f869a 0x1edc536c43714c3 0x2c43e680ad10fe) (w 0x2b63c3811f0f92 0x2c6214804f0855 0x19544418afd1379 0xd34034811f8722)) (q (w 0x4fc27d87870696 0x21fe1488ac0827f 0x26f61fb84350161 0xbf40a685f70c6d) (w 0x2ada2fbc0e9150a 0x1eca53dc585086a 0x2ade3b7857d11ae 0x1d5255dc5011585))) (q (q (w 0x2adc55d82910b96 0x4fc3c3834b069a 0x134c23883668b97 0x1ef426385290dce) (w 0xd2c43f875500d2 0x2ade46b87b3000a 0x29ee55b8a7b0f99 0x161255bc0ff0861)) (q (w 0xd9c26b4abb886e 0x172c53d87be9583 0x1e7209fc0ad027e 0x1dbc147827105fe) (w 0x2b6433b88f50afa 0x172e3db87b301e2 0xbfc3ce86af15d1 0x1dbc2bd82710f9a)))) (q (q (q (w 0x19dc47a85eb1592 0x1eec24088bb01e2 0x1edc1a685cb0872 0x16b42b28a8a8b97) (w 0x9c41798ad50a86 0x2abc33b867311ea 0xd342e587d101e2 0x23643c3813f0f6e)) (q (w 0x15f409d8ac48d5f 0x1ecc56c86730d1a 0x1efc53087bb0872 0x2b0e032810e94f7) (w 0x1e1c09f8a7b0f6d 0xbfc5764a7b8d5e 0x1a3c2c98ad8958b 0x9342b0468f8276))) (q (q (w 0xf9429d86cb1593 0xd341c684e507be 0x3c40874acb8696 0x2b2c33b85eb0716) (w 0x19cc32c868d15aa 0x210c3e64acd95b2 0x2ac2421c5630a52 0x2b1c3ce4ab1849a)) (q (w 0xfc41f680110526 0x210c07880650d96 0x2b54566838f1562 0x19cc47a85eb0cb2) (w 0x1a3c3aa8ad90cee 0x2b41a587c5069a 0x1efc3c3813f0f6e 0x1f2209fca7b0d5e))))))))) (q (q (q (q (q (q (q (q (w 0xdec218468f8aea 0x162c22881288d5f 0x12bc23580109087 0x2b7c3e44a7b889a) (w 0x11c40084ab1827e 0x1f14218837b158f 0x4ac07f88430ace 0x2b36228800d0b16)) (q (w 0x4ac56684ab158d 0x1f142c584511086 0x11bc56e412b801a 0x12ac264801088a3) (w 0x11dc2268451024a 0x212226c00d0f8a 0x1d54035824d07da 0x23c0ab816d1402))) (q (q (w 0x4407f81db0556 0x11241dd81250252 0x12cc00687c50b3a 0xa942248128810b) (w 0x4ac226800d010a 0x4fc3e48b011562 0x4fc3e48451015a 0x29ec3e340859562)) (q (w 0x1ab4138870505e6 0x15d43e888f50f66 0x3c456c8ac50cee 0x1e7455880850f6e) (w 0x1f2405687c51602 0x1eea042c787027e 0x1f2456e808508c2 0x159c0584085827e)))) (q (q (q (w 0xdfc0d7897c811f 0x2b7a056c4fd0f7e 0x21609f87c9010a 0x2bca095c24b0ac5) (w 0x14a4524413f8022 0x4fe3e2813e8557 0x16c2226c2170abd 0x2a12228c3cb079a)) (q (w 0xbfc13844c9905e 0x1e74524c0f11087 0x29843e44a7b8526 0xff40584ab195ee) (w 0x1f244308ab0958b 0x1594493486195ee 0x22dc155859d03c6 0x14442ac85630432))) (q (q (w 0x1f143948ab30a52 0x19642be876f10c2 0x1edc3d98aaf0ce6 0x1f2455884370872) (w 0x8663c3834d15ee 0x169a430c2ff0b45 0x1e404f485b90b6 0x129c09f807987e2)) (q (w 0x7540a38989095e 0x1b9c36588eb049a 0x304382805300ca 0x42c542810f016e) (w 0xa4c53d879d0fa2 0x16dc138819905e6 0x1ca41a682910ede 0x17ac47a80f1010a))))) (q (q (q (q (w 0x2b643398ad50cee 0x172c3e841478f0e 0x1efc55185850a86 0x2b540a387550276) (w 0x104456c86730d1a 0x4ee10c87bb0f0e 0xd9a0a3c2eb157d 0x15942b484d301a6)) (q (w 0x1f34294847112ea 0x15f43b781470af2 0x235c3d987bd0dce 0x1a41a5813b0f6e) (w 0x161c175897481a7 0x16de2a18aa2828f 0x1a406984fb023d 0x34e3c3834b069a))) (q (q (w 0x145c09d88d70f6d 0x1eca08fc0d30eaa 0x34c3aa811f10fe 0x2bfa08fc68f01a7) (w 0xf342ad413b8a26 0x4fc09d85cb8ac6 0xaac2c4846b14ca 0x1f14394852912ea)) (q (w 0x47c3d980d30f92 0x4fc16f8ae0827f 0x1e7406987c90f9a 0x4fe06987c90ae6) (w 0x1f22339c36509b5 0x19ca347c0d30ae6 0x1a8c294858109f6 0x1f4417f83390c86)))) (q (q (q (w 0x1a3c3e688b7161e 0x1f143948ae7056a 0x28043aa818d0666 0x47c3d98787027e) (w 0x239a347c0d30f92 0x47c3d9858109f6 0x2722365c0d30f92 0xae44e187c30e4e)) (q (w 0xcec0f4846f0dce 0x1ecc3c382ff0672 0x1f42373c13f023e 0x23e423b86e71496) (w 0x28043e287290972 0x34c3e482190f76 0x1aa4324886915be 0x1a3c2b686cb0d56))) (q (q (w 0x28043aa818d108a 0x1c12347c0d30f92 0x1e1c417868f150a 0x14a4339468f827e) (w 0x13ec57d87cd031a 0x1a3c35085810ae6 0x47c3d980d30f92 0xad441d8afa831b)) (q (w 0x18fc350881b0b02 0x132406987c90f0e 0xd2412b89970e0a 0x1e1c042863b031a) (w 0x47c3d983f7027e 0x34c50087c8810b 0x2b456587be823f 0x1d540c784d5098e)))))) (q (q (q (q (q (w 0x1f34294813b023e 0x1f24354865b0ae6 0x21410c87bb01a6 0x2b457f411f9106) (w 0x1f2408f80ad8b02 0x2b208fc08501a6 0x1f24042811f0d42 0x8dc447408581a6)) (q (w 0x14c0df88b70eaa 0x4ec087858112ea 0x17ac35085870332 0x20a43e884270f9a) (w 0x3c456985730cee 0xd3404287b715b2 0x1f243c387c50e52 0x8643dd813f01a6))) (q (q (w 0x21606987c915c2 0x12e2056c54d0ab5 0xe0c21440d38906 0x4ee228855e823f) (w 0xce209fc3fd0855 0x14ec48e418d857e 0x86624e8a0c837f 0x193a213c32b04fd)) (q (w 0x1f74008800b002a 0x18ee19289928993 0x10bc215837f14f1 0x1a3e2a184f88ce7) (w 0x1b2e183830d10e5 0xd9a373c4390b09 0x1ca60198727876a 0x1f0e269878789aa)))) (q (q (q (w 0x7dc41dc033032d 0xbac372487f89a6 0x219e2638866911f 0x9c2475c3291239) (w 0x249e41788f981e2 0x7524c9c3fd1511 0x265e0368189047e 0x219a29cc53909b1)) (q (w 0x120420a48678a12 0x28362bd871a9393 0xc7253cc5150e2d 0x169253dc06906de) (w 0x15cc3a14a898912 0x5c40b989e09563 0x22a607588a89567 0x42a4b0c1b312c1))) (q (q (w 0x27fc5594abf93b6 0x2b2e2818716958f 0x2b3614287430506 0x1d0a567c4810b41) (w 0xa0c38b8285158e 0x18bc44f4acd959a 0x63c2948a9a8c5f 0x2b5627d84fd0e72)) (q (w 0xbcc56bc4990f8d 0x5cc44f8aad0e96 0x18d434684e695b3 0x9cc07887308d1b) (w 0x2b2a56cc17315b2 0x1a842c08ad595aa 0x1c7c56c8add905e 0xa3438b4ad9959a))))) (q (q (q (q (w 0x2b5456c8723158e 0x11940ca8366958f 0x14a437384d509a6 0x1c5c2808739098e) (w 0x2b1c3a184fb0522 0x1b6c47d872c95ab 0x18342f484690dce 0x2b540b881730386)) (q (w 0x2b1c3a182910e2e 0x1d0c148871700d2 0x283c4c748fb958e 0x1d2c2508b0b116e) (w 0x5bc48c889f0df6 0x70c302882f0e7a 0x5c40b98ad500d2 0x1c8a56acacd0e3e))) (q (q (w 0x2b1c3a18ad5051e 0x2b1c3a188fb14f2 0x1d2c17981be91f7 0x220c44f8aad09ce) (w 0x1a40e18605105e 0x5c40b987390a02 0xa4438b828f0e46 0xd9a0dfcacd0e3e)) (q (w 0x151422e84d30016 0x30c36d852908e2 0x1cf431b85e90222 0x23ec39a8aa3098e) (w 0x245253cc0690e5a 0x15444c78ac78326 0x29e444f874b095a 0x2a8c03488bd0df6)))) (q (q (q (w 0x5cc39888d7098e 0xa3c391873d02de 0x23ec39a82910e2e 0x5be0df8acd0e3e) (w 0x9cc31b85e91371 0x5cc0b780f1037f 0xa4438b8acd0e3e 0x28fc360416f8a22)) (q (w 0x70c4ca8063044e 0x5cc2c086ab0c1e 0xa3438b8acb02e2 0xbcc17f872305be) (w 0x5bc3a18acd0e3e 0x1b0456e8aac8d83 0x5bc3a18acd0e3e 0x1b0446686fa8d83))) (q (q (w 0x1cd4566871f02e6 0xbcc4d246c191f6 0x5cc5048aad0df6 0x1cc4360874b15ba) (w 0x5bc3a18acd0e3e 0x3c456e82728d83 0x1c7c0b787430d82 0x24720b7c173159a)) (q (w 0xa4438b46c18a86 0x1cf62838aba8df7 0x37c3a5836912f5 0x220c139889f09d2) (w 0x278247dc173105e 0x161427d88fb0c0a 0x5cc21b873d0e72 0x1c5c566871f02e2))))))) (q (q (q (q (q (q (w 0x5c614787230522 0x14ec39ec4770b61 0x139c25c82f30e96 0x220c4348aad113e) (w 0x274c302860d105e 0x2b3438f817300d2 0x5c439a82910e2e 0x1c5c280828f0e46)) (q (w 0x18cc2d146058522 0x5cc44f863385fe 0x1d2a47dcacd0e3e 0x2a8c29d88fb0a86) (w 0x5c439a86050e72 0xd9a0b8c28f0e46 0x5cc48043b7876e 0x43c03486fa82e7))) (q (q (w 0x3c40b986370bd2 0x2b3438f81710e62 0x18164d081c282e3 0x5bc3a381711561) (w 0x5c61f284bc82df 0x283237dc0df0861 0xf4c492472382de 0x1ce2480c4f511f7)) (q (w 0x2a2a2dbc5010b6e 0x15f438d497b8a86 0x1b9c396499582de 0x11bc36d49a1932a) (w 0x17a408586db8182 0x1c6c0b980f10c6e 0x1d1c4ca872d02de 0x1b6c08841738e46)))) (q (q (q (w 0x1cb40b7871b0bd2 0x1c8c3a38069132a 0x18342db8ab28db7 0x102454e45b78db6) (w 0x1ce44e9c5290db7 0x1ce638b8ab30a02 0x1834506c8690971 0x16dc3a584810e72)) (q (w 0x5cc38f828b0e2e 0x1d1c4ca872d0b0a 0x5ce4d087350e46 0x3c42dbcad31391) (w 0x5ce28881728e2f 0xce238fc54b0d15 0x120425c4723860a 0x1ce62bb87428e6b))) (q (q (w 0x5ce0b7871b02e6 0x25ea3a1c3571539 0x144446b47478a16 0x1cc44ca872d0e97) (w 0xf342ab417382e6 0xd9a396c55b0ac6 0x134c23887318066 0x152c48e497b89aa)) (q (w 0x1c6c0b98738932b 0xfdc340416f82de 0x1a060ad8a1282e7 0x1c6e0b780bf135d) (w 0x174a39cc01514a5 0x15c0e145d38a06 0x292c38149a18342 0x11dc24084830f62))))) (q (q (q (q (w 0x9ca4d7c7ab0e4a 0xabc20a4a13833e 0x25d42b284d4855f 0x25ea529c529147f) (w 0xbac29489750aca 0x26c253cc51108de 0x13e42a2846b08b2 0x178441782730332)) (q (w 0xc5408787a706d2 0x1e944d78069105a 0x235c3d180f10dce 0x1d4c28882850f0a) (w 0x20fc55749af8522 0x1a41b7810d107f 0xd5c3dc4aad81e2 0x159413289749563))) (q (q (w 0x1ef41ab84d309b6 0xa443a9852900d2 0x29e437289af0f42 0x39420b49af8a22) (w 0xa7c1374a7986de 0x2aee10484e69567 0x432565c36f09c9 0x161c2b84acd81e2)) (q (w 0x2b66072841495ab 0x19ea56ec36f082d 0x29ba56fc4bd154a 0xff42184a6f81b2) (w 0x2b8e0f3818695c3 0x2b9624484830fe1 0x2b9438484810e29 0x2b9e2b9880a95cb)))) (q (q (q (w 0x10ba42cc8590831 0x43a574c045008e 0x5bc4af4aed81d6 0x16d60b785b492bf) (w 0x170a2dcc16f0b71 0x5bc2dd45c382de 0x17060b785c08b77 0x186a30cc16f0c31)) (q (w 0x5bc30a461b82de 0x16fe0b785be8c2b 0x3d22e8c16f0ba1 0x5bc43940f582de) (w 0x287e0b78a1e90e7 0x75a4e5c16f1395 0x5bc00141d782de 0x27be0b789ee8007))) (q (q (w 0x1b2a3e7c16f0f9d 0x110c258416f82de 0x2bce1ef85628d97 0xc145444af5844e) (w 0x170430181a69513 0x28c052814c95ef 0x28b651686be829b 0x1e62544c3051512)) (q (w 0xaba57dc79b1166 0x2bfe0618afd81e2 0x5400580110d2d 0x170c1cb4b018fee) (w 0xcf417a8a1e9613 0x59c1a34b0b8672 0x1a8444184e6961b 0x144c2ad44e7833e)))))) (q (q (q (q (q (w 0xffc07d842a9623 0x16742c484729627 0x1c7e38f891c962b 0x2c5e06480c10dd5) (w 0x2c663398383085d 0xbba58dc0eb055d 0x13da58ec1d903be 0x19820d7c1af06fe)) (q (w 0x150258fc47f08f2 0x21bc40d4b218412 0x2c8e1ac8b0890df 0xe74269873109a9) (w 0x25da1cec5210a3a 0x141427a47318ae6 0x13d402884f292ef 0x2ade1bf8ab6964b))) (q (q (w 0x1f7247bc8f70d55 0x15dc3be4b278aea 0x2cae0cf826e9653 0x20ea596c36709b5) (w 0x144426984d5051e 0x2cbe290851d03ba 0x203c3be82df0b39 0x147429185730aee)) (q (w 0x432597cb2f1016 0x67c0e24b318bd6 0x2cd60e884d49667 0x2cde290851d03a6) (w 0xfdc2b84b2f965e 0x2ce612985210a46 0xd9a59dc0f11171 0xda42794b3d8062)))) (q (q (q (w 0x135441d84d2967f 0x148428e81dd1683 0x2d161f985589687 0x147c0e78b478fee) (w 0x25425a4c5210a3a 0x140c2c086ab0c1e 0x29ce0788a729697 0x2b4e2408ad30831)) (q (w 0x202c3b182271695 0x7840ee82511692 0x148427a8199165e 0x26fc31f4b498a3e) (w 0x2d225a5c33b137f 0x14744604b498a0a 0x2d242bb877d0a42 0x13d2460cb490a12))) (q (q (w 0x2304405850f039a 0x7365a485210a3e 0x2306290851d1669 0x2cd615b82bd0c35) (w 0x29cc3f583f70739 0x13545a182630ae2 0x89c290851d0a46 0x2d0a1cecb2f0f56)) (q (w 0x23041ce8795050a 0x14860348a24873b 0x1aac47a819f113d 0x2d0e162887294e7) (w 0x147c5a34b498576 0x7840ee82510a3a 0x3d25a3cb2f1182 0x4440d080a30046))))) (q (q (q (q (w 0x2ccc0e281c7021e 0x22ac20884ff00d2 0x89c2f5860f0c92 0x13fc2c086ab0f8a) (w 0xe7440588c10ec6 0x7344008b2f0f56 0x1fac240881c8f8b 0x160435088290f8a)) (q (w 0xe7440584ff168e 0x23043b181cd1002 0x1eac1138876873b 0x147c5a247c5965e) (w 0xf7c43c48778a3a 0x16ac2ac82f308ee 0x204c43b87f70b5a 0x7744608251073a))) (q (q (w 0x14740f0851f0a46 0x77659787ab044e 0x19243e241e18a22 0x16b2128c5810d56) (w 0x202c128851f0a46 0x9460ee84fb03c2 0xc521cec32b12b9 0x67c47b452381d6)) (q (w 0x9ac0e982988f8b 0x21de59781e103ba 0x1f7243cc069038d 0x15dc2ba877d1672) (w 0x78440588770f2a 0x1f7606f8adc8efb 0xbcc19b82b50e61 0x200411387dd04fe)))) (q (q (q (w 0x20a43558649039a 0x1df43f585810d42 0x78440581dd09f6 0x160219bcb2f0f56) (w 0x1e5459b876314e6 0x20040ee84fb066e 0x1eac0f0880b039a 0xcde1288813165e)) (q (w 0x29cc3ca82531651 0x77427d87630b02 0x78440581cd1002 0x9444098b2f0f56) (w 0x74e0ee81d3066e 0x183c59b89510ec5 0x89c27e85810d56 0x74c0cc81cd1002))) (q (q (w 0x74e0288382839b 0x7360e681e11015 0x156a0eec89711f1 0x78628e851f039a) (w 0x3c417f86e90b4d 0x20a456e42518902 0x2b4c27188b4866f 0x3c417f82510902)) (q (w 0x1aec338881c84a3 0x782398c481159e 0x21ac19e41e18a22 0x1df6359810e8ec7) (w 0x2b2a3caca330679 0x228c0e346898d12 0x12c1c147ab867a 0x1fae071810a8fbb)))))))) (q (q (q (q (q (q (q (w 0x1682400c1e115cd 0x27ba409c4850a7a 0x194c1af4877804a 0x16fc34948978b86) (w 0x228e2e08a1e8d27 0x24ea1f3c66707cd 0x199e1fd825b01ee 0x2c9a45ac3e30979)) (q (w 0x203c0f0880b08c2 0x21a425e48019002 0x1fdc407c5810d52 0x157c27d83df1002) (w 0x73428e851f0ab6 0x18820e6c1e11016 0x8cc03080590b72 0x147617c85a283c3))) (q (q (w 0x170a28fc0690729 0x18623fbc0e501de 0x1cf2400c30305f2 0x1d042c0473d85e6) (w 0x202e25089ce8e83 0x1fdc2e18377082d 0x1bc423488049183 0x33405a48f78fe6)) (q (w 0x223e16f888e819b 0x115e22b84671361 0x119e0e18ae30389 0x1a7249dc2bf04c1) (w 0xb844c44a73802a 0x445394a199432 0xdac5844a738016 0xa043cc4acf86ba)))) (q (q (q (w 0x2c9e0da84f695cf 0x28c24fcc01d13f1 0x982518c01d0046 0x157a594c17f057a) (w 0x5fc0c24b2f8a52 0x2cde29b84d8830b 0x1a9214fc29f0b49 0x185259cc5050a86)) (q (w 0xce25a2c2f70602 0x166c26c4b478572 0x2d3e140879a969b 0x2b3e1ac8371159d) (w 0x5fe0bf82c904c1 0xb26263854312ed 0x25de3d282810eed 0x1154232821914e5))) (q (q (w 0x29ce0e687770f06 0x134a5a8c56509a5 0x14dc0cb4b538a0a 0x2d4e2638b5296ab) (w 0x7e25abc779109e 0x7340f141f9839a 0xc4e0e6831283c7 0x23fa45fc1cd117d)) (q (w 0x73416748ff839a 0xb460e682d0859f 0x1a2a194c1cd0651 0x73445b468b839a) (w 0x263e0e6898e916f 0x90a005c1cd0015 0x7340084243839a 0x560e680148023))))) (q (q (q (q (w 0x292a515c1cd1455 0x7345274a4b839a 0x1a060e68680949f 0x296251dc1cd1475) (w 0x7345324a59839a 0x2a360e68a8c94cb 0x23aa0a2c1cd0289 0x73439c48eb839a)) (q (w 0x7360e6871e8e73 0x1bfc3b682cd0f05 0x1d34164873a859b 0x2c34e471f82ee) (w 0x2d6617d86188e77 0x2d6e00580150cf1 0x1a125aec0150cbd 0x2d7e00580150022))) (q (q (w 0x1cea5b0c369082d 0x135239dc0150022 0x14b426d4b638a5a 0x192a5b2c5130316) (w 0x263a5b3c00b002a 0xcb456d4b6994fe 0x2dae5088b6895b7 0xd25b6c32d03c5)) (q (w 0x445ae4b6f80ea 0xaf430c4b5d8016 0xb1c36f42b7856e 0x2dce2a588b696e3) (w 0x2dd6289852909b5 0x78a02ac055021d 0x78a5bbc2370482 0x1e02190c3270642)))) (q (q (q (w 0x12bc4d84b7995ce 0x152c2af4b7b894e 0xec416b88b716ee 0x2df62c3852f0b3a) (w 0x2c00a8011002d 0x129c2578b0096ff 0x150c120855a9703 0x445b34b838a1a)) (q (w 0x2d6e0088b5a96cf 0x55a105c20b034d 0x213c5884b8585e6 0x2c8e1ae8b229623) (w 0x2e1e07b80fd0d2d 0x2f605e80c70b85 0x2086190882103c5 0xd1a5a8c52916a1))) (q (q (w 0x3dc3e54b8994ca 0x240427b40f781fa 0x2e2e06186f49203 0x1bba5c6c0c30df1) (w 0x21a439a4b8f8186 0x2e4e06186d89723 0x1dfa48ac18b1229 0x2e562ba828b0506)) (q (w 0x18ea5cbc54709e9 0x2aba31dc1e30896 0x120c0f94b998b92 0x1a7a5cec0f31737) (w 0x15342af4b9f893e 0x22dc2cd82371743 0x2e96253869e9747 0x13524dbc06b136d)))))) (q (q (q (q (q (w 0x13525d3c5290a26 0x19da5d4c4d7076e 0xc41db4b319662 0x1e62018c4d709aa) (w 0x8fc4db43b78af2 0x26de1b48aae847f 0x1bfa5d5c5790ff5 0x15e43c0485d90ba)) (q (w 0x1b84172876c975b 0x242e485810e975f 0x15d45d8c4691715 0x18dc2f4819a9767) (w 0x2ede0788bb584e2 0x15d43fc88151766 0x4341c38aae9767 0x2ee62c3895c870f))) (q (q (w 0xbfc17e88170e22 0x1fe440a8bb305e6 0x51c5c54bb38aea 0x3c42db8817028f) (w 0x2ef62aa85b29777 0x29c25ddc5751775 0x221c3da85eb070a 0x2ecc0788bbb0216)) (q (w 0x1eb43cb8579102a 0x15d45ca828d0522 0x1ed641489b6870b 0x19d24dbc6590725) (w 0x15e43c08a7188d2 0xda44ab87569767 0x20a413a8aaf0332 0x3c4336866911ea)))) (q (q (q (w 0x17a42c983869777 0x2ecc20382710c6e 0x15d4078877f1776 0xe143bb8b950ed6) (w 0x25742c38bac870f 0xbfc17e87830dfe 0x1dac3bb838705e6 0x1dfc149876d172a)) (q (w 0x16121c3c3850aea 0x12cc21d895d8a2a 0x1dfc2088405070e 0x263a1c2c575070a) (w 0xcdc2f0438794ae 0x295e2638ba6866f 0x11ca5cac4af1749 0x120c42e4ba58886))) (q (q (w 0x131c3a3485d88ee 0x1154232873a975b 0x2eee2468b229767 0xe12344c6890d75) (w 0x6641394bbf8afa 0xdbc5528aa69783 0x1a4e3498526954b 0x157a553c3e90d3d)) (q (w 0x16ec5a24bc38a5a 0x2f16193827e968b 0x19b2519ca330671 0x232435648c5918a) (w 0xdd45844847908e 0x119434f437586ee 0xbd45ac437788aa 0x1544196891c9193))))) (q (q (q (q (w 0x22fc5bb80ac9613 0x2ddc2e542d985b2 0x144c29482d90556 0x2d662478b1a85b3) (w 0x15b412c8b9703c5 0xe4a5e3c32104fe 0x23d44214bc987ca 0x2f36075810a9797)) (q (w 0x2f3e25384af16b5 0x6125e8c175174d 0x10ec46c41858306 0x25fe1f2897e97a7) (w 0x1f1a5eacb0703f1 0x2f5e2c385ad07ae 0x2f4a5ecc8fb14e9 0x2f4e2598411080a))) (q (q (w 0x1de43b580f11059 0x1d3a5edc481051e 0xa245ed8bdd851e 0x2f4e5df8bd30afa) (w 0x255a5edcb310829 0x2b725efc3690332 0x123c5ed4b319662 0xd2c5914be181d6)) (q (w 0x2f8e14787769647 0x9d2538c28f14e1 0x6640268049170a 0x105c1b4895714ea) (w 0x17840b2882f1052 0x2f6c08686ff08ee 0x1a428384c717c2 0x29c4147876b01e2)))) (q (q (q (w 0x1de4556876a92af 0x2f8c4ab8a71051e 0xa242be8bdd0afa 0x1e0a4abcbbf17a6) (w 0x2ab62c38a71851e 0x2e1617282df0ce9 0x7e422e8bd70e75 0xa3c3c1871d0cea)) (q (w 0x2ab42ce83bb0a6e 0x110c39d4b85970a 0x2c1c0fc87c717ae 0xa3c3c1871d14ee) (w 0x2ab442e8afc97a7 0x2e145e982df0f06 0x1daa42ec57d12ae 0x2f4c16f8aad8512))) (q (q (w 0x21762be895710ba 0x1b843e3847715fd 0x1ddc38e846903f2 0x255c5388b07051e) (w 0x2ab242ec57d10ba 0x15f442e8957851e 0x26be4d7876c90bb 0x65a42ec85d0afa)) (q (w 0x2340f14a7183ee 0x2ab6221869e811b 0x1544345886d0776 0x7e43e3891d17ae) (w 0x25ea57fc745160e 0x25ee26385290a0a 0x135a583c57d0efd 0x1c9a5aac4d316aa))))))) (q (q (q (q (q (q (w 0x13545c2c4d3032a 0x2f4e27d84c70a52 0x156a5eec28d0ec9 0xaac5324be38a76) (w 0x5d40bd890697cb 0x63c52b4be789f6 0x2fa642e8b0694af 0x2bf2424c4811091)) (q (w 0x3ac3884afd8902 0x2126078884897d7 0x1e5a346c68d04e5 0x189c1304bed8502) (w 0x2fa62ba8be88c4f 0x20b45c5897b1005 0x3c4034840517b6 0x131422a8aa692f7))) (q (q (w 0x12043fc885708ca 0x10f44bd8477091e 0x10f642e8411080a 0x13162808bd31005) (w 0x21745f4843d17d9 0x15d442e8be917ba 0x200c0a38b30887b 0x2c1c03480f115fe)) (q (w 0x2c1c140879717ba 0x15d421e885d102e 0x215e2988b82887b 0x1eb24bdc52f0ac5) (w 0x217421e8aa78aea 0x150c2a289b4887b 0x2bfe19281e290bb 0x2e0e29881f10ab5)))) (q (q (q (w 0x16ba5e9c54d0ab1 0x23ac1948549155a 0x1d1443685310a5e 0x2e544e74aad8b0e) (w 0x131c3c38a9c97b7 0x7bc26a47878a22 0xc945b64b419682 0x2f7651081e296db)) (q (w 0x2eea5f4c5650b16 0x2b3c20b841301de 0x25d42b287c2959f 0x55a3e1c5110a52) (w 0x37c37f8bbb8642 0x2cc45f083db03e2 0x29cc33a85590ac6 0x130426184bf00d2))) (q (q (w 0x247c25984691766 0x1c742c28411080a 0x1f0c2be8779052a 0x101429485110f0e) (w 0x2c1c465843d0666 0x232e2828a9a87b7 0x273a316c62d1275 0x15c087493b9702)) (q (w 0x207e034881e80af 0x2d7a539c2f31655 0xa8c1774a9b894e 0x2cc60d98bc485df) (w 0x17823cac0690f29 0x113c2014b81924e 0x96446382b30166 0x16e02d81c48167))))) (q (q (q (q (w 0x2f4212cc4a315c1 0x12b4525444f82f6 0x2b8627f8b32918f 0x18ea599c59516ad) (w 0x202c49d463b91fe 0xdd61a683749277 0x286255dc1a31575 0x56c11f4a19863e)) (q (w 0x2d5e0758b9a847f 0x2b325cdc0690c15 0x22e42f04acd80d2 0x2f46525832e9767) (w 0x29825f0c325149d 0x12845254bed8876 0x253e17e894e9497 0x232a5f7c2ff176d))) (q (q (w 0x2fc629487c304ca 0x2ac426d4bf3880a 0x14a43e1851104ca 0x1d425fac069080a) (w 0x221c5fa8bf7850a 0x2fd45f9875f06de 0x2e9a443cbbf07b6 0x1940884bbf831e)) (q (w 0x2fd64438b0697e7 0x2e7a5fcc56904fd 0x2cc0f14495892a 0x2b1c45b8be90642) (w 0x2cc612984c71662 0x1d925cfc8030a0a 0x37c5cf4be993e6 0x10142088415103a)))) (q (q (q (w 0x2b3c1c84b9f8e8a 0x1a41b7850114f2 0x141407b8b30959f 0x2b3c40188cb032a) (w 0x20a432c8b9f0916 0x2d642f085e70e22 0x1014208876517d2 0x2fd43a287c91012)) (q (w 0x221c2948797102e 0x221c3cb8bf50506 0xc844c18820959f 0x260e17f8bb49043) (w 0x2b3c21e8bef102d 0x2e144654acf910e 0x2cc62948505098e 0x1d145568b7311d5))) (q (q (w 0x2e545b44aad9422 0x2c245f086c096b3 0x172440e4b098b0e 0x2c24401836f033e) (w 0x1e5c3a28405098a 0x221c5fa8acf155a 0x20b45988802898b 0x1014262871101e6)) (q (w 0x2fd45678aad0f2e 0x2dac38844c5910e 0x200c1b7819f129e 0x1d14262847715d6) (w 0x2ab43cb8587087a 0x13164438bf5159e 0x2df4508858716b1 0x2c6c38845c98e8a)))))) (q (q (q (q (q (w 0x2b3c26287650b92 0x211a4a7c88717ea 0x11dc575880306de 0x1d942e48711129e) (w 0x221c5568797098a 0x2b3c2c38bf5087a 0x1b8c38b86f8898b 0x15340f145c98186)) (q (w 0x221e0cf88a0908f 0x1f0a031c0631215 0x1724450c2eb080a 0x2e3a2e4c285087a) (w 0x13141ed85c91142 0x8b414f81d68b93 0xa7e19d83390452 0x1e5c38888d1173d))) (q (q (w 0x1af414f82ff060a 0x30c5c8877f0c8e 0x202426285950192 0x205c21e84810eca) (w 0x1b7214fc5c90ff2 0x10145f645c98186 0x51c26246dd8822 0x51e36e829f07b6)) (q (w 0xa7e257832d1779 0xcb6360821b0591 0x131c283854f1515 0x228606186de8dbb) (w 0x242e234828512a5 0x253e0cf836f1731 0x1bc24c0c19f1301 0x30c07889811662)))) (q (q (q (w 0x228421e82ff080a 0x13144858469171a 0x100a485c3db028e 0x95422a8571002a) (w 0x154445b81e314ee 0x141c36e8a8b158e 0x23da2a8c587098e 0x3cc4c085510186)) (q (w 0x254c5258b9305fa 0x165420885c91142 0x11a421e84b3080a 0x13141ed890b050a) (w 0x2ec426243db828e 0xe120a3c3db028e 0x51e26281470192 0x1fca1c2c5531249))) (q (q (w 0x1b021edc75d09fe 0x201a21eca110652 0xd9a262c76909fe 0x15d40a34551875e) (w 0x131c43f88ca828f 0x1b0442b83288b93 0x215c0bd879e90af 0x9fc17985a68f3f)) (q (w 0x13dc27c856d0a76 0x22ec20a836901be 0x215e2408829108a 0x232c16481c90ee1) (w 0x2c2438041c98a52 0x150c27a47218e42 0x1dc60bb817b0e9a 0x4400a800b06a9))))) (q (q (q (q (w 0x228607282ae90ff 0x10ea47bc3fb1271 0x1b6e46c85290db6 0x14a436d86e70f0d) (w 0x2d9a36dc4110a0e 0x1e823c3c45908d6 0x120c166490b8512 0x2912166c4770902)) (q (w 0x2d042ad845906c2 0x131c282852909a6 0x24e636d81470fbe 0x140c4c0c9db0221) (w 0x15dc3b54a4580d2 0x2a2e043868a9497 0x24e454a8a451271 0x2ab62bb87729273))) (q (q (w 0x1602567c5770f05 0xd3445d4b1b8a06 0x2a5658d8a949177 0x2d0624f808902ad) (w 0x2d6622a84650991 0x1a7a5b4c5770eed 0x1c425b5c45908d6 0x6b406f80eb178e)) (q (w 0x24541b487d30e8a 0xa2c263850910ce 0x85c0f147d39272 0x1e2c2048b7496e7) (w 0x11ac5ad4b7d828e 0x165457d854f08b2 0x72c5be4afb8f36 0x2f3a0e5c50f0b0a)))) (q (q (q (w 0x2d6e3cd8afb08d6 0x11bc0be862d0dc5 0x1b1c029824d03aa 0x1a1c2f58bf30222) (w 0x2d6c240850f0972 0x1dac07587010396 0x72e0a3878b0f0a 0x2bec316c4770971)) (q (w 0x17ac41486871392 0x1e2c0e5810b0bc2 0x1f4c3cb878f028e 0x11843ef41cb9272) (w 0x2bee0a3828b0fa7 0x1b9a4dbc9b70bcd 0x1e5c3c58b5b8a1e 0x24e40a381cb15f6))) (q (q (w 0xa1c14987968397 0x2dfa0e5c9390396 0x2bee237845908d6 0x1e0c39a88570cf5) (w 0x1e7c0d685770eee 0x1baa3cfc9390396 0x1b125bec46108d2 0x2f1c4488bf307e6)) (q (w 0x2246478871d035a 0x20a420b80df178d 0x24541b488910bc2 0x1c740d684c710ce) (w 0x2d8443348918aee 0x3ac5e685e11052 0x72c2bb88910dfe 0x2523cfc79f1272)))))))))) (q (q (q (q (w 0xb0c30c4867827a 0x14243cf48918572 0x72e0e58a4b1272 0x3c42bb89830ed9) (w 0x15dc0e487828f3f 0x1ce20e4c1cb0f3e 0x92c588854508b2 0x2ccc2638ba706c2)) (q (w 0x1e7e3b984dd0b2a 0x7260e481470aee 0xa5a067c0cf0d39 0x72c135857f0392) (w 0x23c60cd81ca8393 0x24e63d68b5b0f41 0x23c42f0882f1086 0x7240e580f1028e))) (q (q (w 0x19be078866e91e3 0x20a442189c90f49 0x23c40cd85e1105e 0x1c1a478c1cb01e2) (w 0xbcc23087e31772 0x178441788f90d5a 0x51c07889390216 0x1ff455487c69273)) (q (w 0x11fc45a88729307 0x79c19e4a4b88f2 0x1052554c2bd04c2 0x3c413580851496) (w 0x10543608810882b 0xbec17a82f31552 0xbcc078898311f2 0x20a4323868711f2)))) (q (w 0x17a42f5887b105e 0x24e40cd85e30bc2 0x10560e581c911e2 0x23e449cc2f30d81) (w 0x1ec408585e1105e 0x72c07888f1082a 0x82b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(20,515044718053547161499015979150),(22,7674566192526900969608),(24,1044959372592316565),(32,129659876868988179732037639),(42,153933104422919),(43,153934379532295),(45,10920940892388331929607),(49,2398355979150169391121),(57,2150158270771006118234128973406212),(60,7563957791726800871560),(66,1491011),(70,6862963503626974257287),(71,1130525566757953671),(86,1062977069301235887),(88,999917878962176135),(89,619038331847659695132846284983),(94,1842018981268070406),(102,63475284052849770200481939),(103,64381941429492603098791988),(105,193520556761119),(122,212945636025492529259076435972),(123,9150409306713055330424),(143,69521425955105635693084806),(147,972894631594926228),(149,1062977069368484009),(157,9408911464059450671280),(159,999919528296767638),(160,292768064666525718),(162,1148544911525945506),(163,16979255381),(166,10551960982613777358867),(183,2576128490155799620174094440783916),(184,23623114769),(185,1121518367436087446),(191,11363433064927097757716),(194,421971238626495623837783361260723659489286),(195,1315079681447600132),(198,1441187619047645213),(203,810742502202318980),(205,153937466810388),(211,10847144907794660253702),(215,8560329705974398263431),(219,819750800968704134),(220,1035923583082487942),(221,1035927981531652230),(223,30239321538582),(228,9335092931775123087380),(229,9335092931772841115668),(230,9408978994413220372642),(231,9187550532977523703905),(233,126457663250599),(235,307041168527758110209454997532),(238,391848905870377015),(240,163422896224259110650398244873),(241,102266259734690),(249,53332622893078),(250,130857454665901),(252,1148524020670759074),(261,10847144917140509089798),(262,170427993677839),(263,139104060145843),(265,128452426897000134244352014),(268,140204712927439),(287,6383334645262242160775),(289,869296994543485073),(296,4685936918815998222391),(300,1148538315932745878),(302,8302034751047723122833),(315,9187523500932721074310),(335,1148555357825917087),(340,18791718920),(341,16980082875),(343,51682885156884),(344,38386531025537519736774685),(347,14905446628856040955950),(356,17114652838),(358,76471199355393227235000372),(359,869298644079460514),(360,869298643609600157),(364,1139524516520935581),(375,7084410015749225414812),(388,1720444882952609823),(393,869299742987010207),(394,423386198426435592),(398,436896997308620808),(400,860288145685758111),(404,1148522920622260386),(406,140204712976559),(407,77078356052838589796892830),(411,154488296628246),(420,80273342496835),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(431,1459212463857246212),(435,116561924366468),(442,262474421489161483201370275844),(443,1139547060267761784),(448,9187550532977523703934),(449,126457663250566),(450,8818584116408188526726),(451,1148539962314211487),(459,15053020595190753755202),(461,923326993851793540),(462,1148555359033942175),(463,932334193106534532),(465,100067437764742),(466,986377388634980484),(467,119860593524899),(473,130857454641328),(475,138550679609398),(480,1612345848116158543),(481,13209454081026391023695),(482,12987985065750416711748),(493,8486511172590022500448),(494,1040449725315408017),(499,262472305868950137102397882384),(506,21542740048),(513,981902380739747986),(522,626467482428845629085762101268),(525,3468379737512246435871),(527,1396185707164516383),(530,554664542999747723825853546654),(531,9408663734191356371094),(542,9408979015303471472802),(549,1148555905367113890),(550,1071986467646464175),(551,16979927203),(552,140201759989950),(555,1013423178742210624),(563,732948758678933967724783665156),(579,1585320400517718047),(586,9150598493085333971064),(610,9371981909726180876393),(612,981901280825409620),(627,13909340484717529980969),(630,139654889193525),(631,127558517104804),(654,1720444884026400827),(655,1477237857751433257),(656,3837215535395447840806),(657,423386198426509320),(659,200118431744044),(665,8781695134059420057773),(668,1017926228882333860),(672,1648378493358686254),(680,116562259910788),(683,1144045712428351662),(713,3514711),(730,1751936540138848260),(731,4685909891719199383574),(732,1769950938648330244),(733,1787965337157812228),(734,53332622344200),(735,1751958533056086060),(736,1823994134176776196),(737,1842008532686258180),(738,7748447747163028619411),(739,423386198426435604),(740,8707908164910736375976),(741,129757943029936),(742,999917878962200726),(743,3481897),(744,1769972931565568044),(745,126455112474729),(747,3481873),(748,3547409),(749,3252501),(750,13208337187766832390185),(751,69825498693694),(754,3449113),(756,3514649),(757,3547417),(758,3350811),(760,3416349),(762,3547421),(763,423374102791970842),(764,3547423),(767,3350821),(770,13909313428480787251208),(772,3449129),(773,3837138962656104972296),(775,3547433),(776,14352044320389790793794),(777,14942340130748496445506),(778,1783483730447679532),(779,3252549),(780,1819512527466643500),(781,1842030525603495980),(782,3318085),(787,1265544484197007380),(788,3449141),(790,23624147041),(791,1337638912679927846),(793,1400689310483095607),(796,138552693194805),(797,77075699505508196780597405),(798,80273342496875),(804,3547457),(805,756685010740740136),(807,954843394345042004),(808,864771401797632064),(811,3449161),(812,3481929),(813,3514697),(815,1134987379439861884),(816,14610298737421724516418),(817,1143994578694602878),(818,963850593599782998),(819,959367336615452819),(821,3416405),(823,227055460081719),(824,3449175),(825,69823657410009289765077124),(826,98966516178965),(828,819735405523927094),(832,539806844418294389203784573063),(833,436893148682616880),(834,1035908187637710950),(836,1724939137402593367),(837,1139516821281816738),(838,4058752127205888016406),(839,1148545463832068262),(841,4021867631414518071340),(843,1008886589873487968),(846,810728206269186100),(847,1117012568181407864),(849,3449209),(850,130857454854342),(854,1396163717603188767),(855,8191322758109539254407),(856,3416445),(857,154487222747158),(859,69826371133534),(860,13245230641827243393032),(864,140204712976574),(869,1008928926440472734),(877,139104932913239),(878,140204444541135),(883,136904768757973),(884,210560637919254),(893,999917328870719511),(907,572010484829003831),(909,1823994134915096582),(911,10939777126),(912,77078356093365488548495390),(913,1441221704109490207),(915,14228693124),(916,14228693157),(917,130857454805197),(918,9372008966515296960686),(920,572017632728588375),(922,193522570109015),(924,981897982156251301),(925,981897982156111924),(926,140203705229375),(928,544992733879058492),(929,136905037242437),(931,140204444541154),(933,16711868629),(939,1035926876180766772),(945,436900845264011312),(952,127558852305022),(958,47833453608968),(963,1139527817538895912),(964,810733703222796349),(970,292766964349476884),(975,76473081355681044584103988),(981,31434469656952309457125384),(986,227062506512439),(988,46733807747080),(990,46733807820808),(992,468427692929744904),(993,139104932757692),(994,1697913688528707625),(995,140204712902846),(997,1116972980930379896),(999,1787965339640979460),(1001,1139547060267057236),(1006,126457663250575),(1013,153935319040019),(1019,1842020080779714564),(1024,14905541226988472623148),(1029,1148557008301383839),(1031,66527433597008),(1033,1720444883556900943),(1037,1441187618913443871),(1038,188023401332823),(1039,436900846270488596),(1040,4503148070054836992469201363058833),(1041,1720444882952577055),(1042,1540284404713701407),(1043,9408812373322977894598),(1044,3383639),(1045,2810185),(1046,3800452665381587591190),(1047,3383607),(1048,2547993),(1049,154485544902678),(1050,34088551628820),(1051,572003885611655199),(1052,1441187619047546897),(1053,887308094182588581),(1054,140203706269907),(1055,154487222747191),(1056,51682885156872),(1057,1396185707835744278),(1058,3383679),(1059,1076474122878681250),(1060,572010484828979255),(1061,69824827285535),(1062,574473698510493251341944684678),(1063,130304208502836),(1064,130306355986516),(1065,9297884160865784561694),(1066,2892061),(1067,1022608598670481767612419940439),(1068,1589822351347335190),(1069,4685968444013859700798),(1070,1076487319165960318),(1071,1148555358362935455),(1072,1720444884026400823),(1073,139103792021700),(1074,53332622893126),(1075,467994533489602041545992814728),(1076,3514721),(1077,21542740062),(1078,140204713017532),(1079,1400655222267109407),(1080,7822288786995836600404),(1081,262470492037476332793191841836),(1082,116561117970485),(1083,207994783005536658841307095046),(1084,1333122667527872548),(1085,3416373),(1086,9298023808193663434908),(1087,124809201172684),(1088,544992733879042096),(1089,3383655),(1090,139104194724048),(1091,4685936901222000156713),(1092,139654889193557),(1093,1144045712428294318),(1094,292766964349321224),(1095,1139514621720789020),(1096,14905446628856040898589),(1097,56631359160407),(1098,138550545711189),(1099,25390246427791075900964868),(1100,972894631594459269),(1101,138552692867125),(1102,127558517137613),(1103,1396185707835744294),(1104,51682885140499),(1105,2150098845719447346883892655210500),(1106,1017933926403367090),(1107,23624032353),(1108,69824827367455),(1109,1441221704109391903),(1110,1720444883154198590),(1111,468427692929761288),(1112,3837359668177857462280),(1113,140204713033950),(1114,23623114829),(1115,1139514621721690274),(1116,227052842434582),(1117,1540300898059345987),(1118,292764214899236872),(1119,1139514621251829917),(1120,123625283092460845251313668),(1121,194072325898302),(1122,22884286472),(1123,9408979006507244077215),(1124,14905446628856175190060),(1125,15839584420),(1126,572010482681298975),(1127,436900845264027708),(1128,23019135070),(1129,153935184723973),(1130,139654889898110),(1131,136904768676053),(1132,16711999704),(1133,153934379532305),(1134,279253416017051656),(1135,3210048754887929675798),(1136,153935319212039),(1137,77078282274886538522902686),(1138,1071984268556165296),(1139,1044959372659425413),(1140,18790645765),(1141,9408979019151762096290),(1142,153933574111237),(1143,1017933926738911410),(1145,32947139699609123953328172),(1146,3547447),(1147,64381867651527906635710611),(1148,170430141284407),(1149,131406002446470),(1150,1477237857080344617),(1151,851279847053607069),(1152,8560329705974331129990),(1153,972895731307806868),(1154,2629913),(1155,139103792021668),(1156,22078996488),(1157,1121512867729408064),(1158,11275468809),(1159,50780714166945603167625256),(1160,18858385488),(1161,53331682820104),(1162,1139538264241578153),(1163,19931496456),(1164,1396151622304055327),(1165,69825498636358),(1166,140204713033918),(1167,1121523865598214356),(1168,1121513960731312182),(1169,819741999438938135),(1170,117661570228358),(1171,227054990114871),(1172,154485075001375),(1173,62870636653085369849487502),(1174,1441220604597764125),(1175,138551350526005),(1176,3579091736498750930966),(1177,7674624745369370738828),(1178,67102504256071074493677710),(1179,9371909852130196578344),(1180,140204712976447),(1181,9408979000460064317536),(1182,7859137221553789517971),(1183,1148548761762881695),(1184,139652204838965),(1185,116560446799925),(1186,117661971955765),(1187,124258908332187),(1188,1441187618913329169),(1189,116560313163828),(1190,1720444882482896927),(1191,468430991934283817),(1192,1333122667527872550),(1193,819740899793092629),(1194,1724939137402593318),(1195,136902150111284),(1196,8302007728900404797638),(1197,9150553435095270719608),(1198,16711876777),(1199,314470321470415540720478142508),(1200,1071984270166646959),(1201,1013431976446255264),(1202,8302007728900270194847),(1203,1013428677844263072),(1204,8597155632980245651604),(1205,1044962122310148135),(1206,544992735355519031),(1207,76471568700152851159310493),(1208,1013431976379195542),(1209,16913170553),(1210,16980590780),(1211,1008906928287907892),(1212,140203706310846),(1213,1139538263033880752),(1214,15503769766),(1215,12101532540045590077457),(1216,66527432966152),(1218,1017928977191755954),(1219,227056064118871),(1220,1148539963522252962),(1221,9298194926832661831741),(1222,138004548583588),(1223,9408839372378203242655),(1224,193520556793887),(1225,1148538315999994054),(1226,140204712640687),(1227,8560068465856640852101),(1228,7932901679850289528979),(1229,968373436358566035),(1230,69825498669118),(1231,170428463505427),(1232,10920940922624901677063),(1233,193522570109019),(1234,1148557007630352543),(1235,869299739899117598),(1236,153937332396051),(1237,77078171589914098054824056),(1238,9150589481488032718968),(1239,1139547607807819828),(1240,981897982156210240),(1241,62870636594536924620849285),(1242,1144034165945630846),(1243,1265568675265036296),(1244,18790817814),(1245,170432825581599),(1246,1121518367436087431),(1247,176480139853886),(1248,9150553421901131186296),(1249,210015244132399),(1250,1720444882952527919),(1251,74960485212607560323203220),(1252,1540300898059345942),(1253,32038895664264827462058000),(1254,1396185707433091110),(1255,1148557008100057247),(1256,1139542110049312935),(1257,1139547610426319061),(1258,1612345848115683335),(1259,7674638256168252850309),(1260,869298644079050780),(1261,18858582120),(1262,9298163434072474353694),(1263,1148545463832150192),(1264,1333122667058085924),(1265,210015244607582),(1266,66527432982536),(1267,140203236507838),(1268,9408974489713611079710),(1269,1720568580225638479),(1270,1441221708136063035),(1271,207993875794555024665588318212),(1272,108312969494662),(1273,18790817812),(1274,1441220604597854239),(1275,1477237858892283921),(1276,10920940888539839766533),(1277,1148555359436914878),(1278,76170185763930494244798588),(1279,19932323944),(1280,8120721449),(1281,7932955736241568268447),(1282,972895727079120967),(1283,76171550976138523995766814),(1284,170427993604127),(1285,197368176230455),(1286,28790497374),(1287,140204712624301),(1288,140204712566957),(1289,1396172513025007638),(1290,7637744768021773295756),(1291,855784546460942375),(1292,9408839382822892593309),(1293,1837529677708247086),(1294,23689609224),(1295,14905446628855839596585),(1296,1044962122311065775),(1297,981902380337037398),(1298,31434469665959508711882760),(1299,1148548762098712766),(1300,9150287690829337731133),(1301,9408979010355669147810),(1302,210560839303228),(1303,999917329072046230),(1304,10921224649951181709317),(1305,292768064666238984),(1306,1589840494832894014),(1307,1139547058992291960),(1308,227053312335894),(1309,1148539963723579554),(1310,89464348038150891455676424),(1311,1139540463667609764),(1312,869299194304913553),(1313,571987391796207624),(1314,8120508436),(1315,1400689309610598431),(1316,1396185709312221239),(1318,9372080983420290474079),(1319,9335178503470605254818),(1320,1477288986652753928),(1321,139103791710372),(1322,1148554809681100897),(1323,139103724544169),(1324,77077212206081183176712349),(1325,122408425186410819356295234),(1326,119688342092277903713206338),(1327,8228216247351033626654),(1328,2040024),(1329,170975534678024),(1330,106115355779234),(1331,999917328870326343),(1332,999917328869679127),(1333,959366236432547868),(1334,16711950551),(1335,7859209291242790887558),(1336,851279296895164548),(1337,1396220894757969961),(1338,70126220951332925597876358),(1339,140204712763580),(1340,188023401275411),(1341,463924093771915295),(1342,7674633752569565028492),(1343,140204511191199),(1344,7859200287893102149796),(1345,963857187447693335),(1346,170428664832031),(1347,1441187618913361937),(1348,572010483352567839),(1349,76471679385107147873460367),(1350,4564077015301645584507787325751447),(1351,3088737),(1352,213312571277356),(1353,193520556818449),(1354,206720266993785),(1355,127558516908205),(1356,1585320400987488287),(1357,77077507507122496574054502),(1358,136905037242564),(1359,130857722839121),(1360,1540287703718486038),(1361,136905171460193),(1362,3837386685927330594824),(1363,136352327442496),(1364,11807303351597028188180),(1365,53332421566486),(1366,116560313131092),(1367,188022327394359),(1368,108307599753224),(1369,1396149423549374502),(1370,137454457340082),(1371,8523395679382683246727),(1372,14227628085),(1373,13208337187765825708079),(1374,46733807919133),(1375,66527432982548),(1376,8560307180278941778052),(1377,18790662161),(1378,999919528296767623),(1379,1139538264241643693),(1380,1071984268623028369),(1381,1612349146718330967),(1382,1261055728110870548),(1383,139650057355385),(1384,186922681532445),(1385,38386973832966430800666646),(1386,1148557008368713906),(1387,1148557008301646014),(1388,188022797295635),(1389,140202632143007),(1390,188023401275414),(1391,436896997980028950),(1392,89464975227449398050234376),(1393,1315079681783144452),(1394,1144031963700273247),(1395,1135013221117165622),(1396,999917878961578119),(1397,140204511650014),(1398,153937466613768),(1399,1697914238821498888),(1400,140202833731774),(1401,129757942775889),(1402,129757941997617),(1403,252559716987521837668862312452),(1404,17114833084),(1405,139102516789276),(1406,572010484828921876),(1407,9408699760789754757279),(1408,1008926177124515936),(1409,140201625632927),(1410,207263780880439),(1411,136351522422869),(1412,9408979015303337099423),(1413,122113314174702019414515753),(1414,7121298999746992775313),(1415,140204712517791),(1417,999917878961954963),(1418,76473265962750964663812252),(1419,116558701961237),(1420,549710667369995814319500083332),(1421,25233924137),(1422,864795044384989340),(1423,119687567288493311217205314),(1424,1648378493358686257),(1425,32039855016569794759639046),(1426,1071984270166999175),(1427,8560329705973257527431),(1428,11363487112520941248532),(1429,1396172513494884393),(1430,8707908154466382413956),(1431,139104194527408),(1432,139103724798133),(1433,1139518469944688692),(1434,15089914069593136472110),(1435,1139534963693428900),(1436,17114652870),(1437,227054990057510),(1438,116561924366485),(1439,1071984270166999111),(1440,68009715161141307633746065),(1441,20771337592410081520240230993746149422),(1442,2150098845719631791801134055735300),(1443,1441187619047694365),(1444,2535563670948496279326200072478766),(1445,572008834085142576),(1446,1139534963693559972),(1447,1144020420371922998),(1448,139105067139268),(1449,15839584452),(1450,76473118397796776538341508),(1451,6510272543),(1452,1139534415011627092),(1454,1135026966690889852),(1455,1035947774888738918),(1457,127558516842660),(1458,13154754729),(1459,981897982156013608),(1460,123157382897760),(1461,1139547059462455416),(1462,1148522919883980959),(1463,59243416400319521383055493),(1464,6198808639032118452264),(1465,860289795288826018),(1466,139101375635620),(1467,102266461036706),(1468,1135013217291386932),(1469,9408843892471847182400),(1470,139103321096220),(1472,154487222681655),(1473,1139541563179245741),(1475,8264965591174996852832),(1476,7121298999747663904928),(1477,1116978477548609557),(1478,1144000075715485717),(1479,1008892084881104917),(1483,1044962122311000230),(1484,3837386685926659776550),(1485,468400752277356564),(1486,53332152868895),(1488,1062963875161702575),(1489,76472232868508997336244386),(1490,1008928926306238620),(1491,139103388901540),(1492,1044959372592316548),(1493,138553498271829),(1494,17114800359),(1495,9334903780586948034588),(1496,9335169517707732885525),(1497,154485075001366),(1498,391847256132861972),(1499,47832917008404),(1501,549700692145365843807275499662),(1503,139103388999849),(1504,170435509936150),(1505,130855843791021),(1506,6752310067929776644246),(1507,574474000446782233771974582422),(1508,12101532540045724098568),(1509,1950128462002315286),(1510,153937466613780),(1511,9408843892471176093750),(1512,631425892784853727616146251938),(1513,1062977069368598703),(1514,1148557006153965730),(1515,140204712779966),(1516,591805464999363113123472277638),(1517,77078356169938776976777336),(1518,70126220951326328595251362),(1519,136904700387367),(1520,631425893817866889394937675935),(1521,129757942775919),(1522,1139516821214732450),(1523,16979877993),(1525,1116979577060253719),(1526,136904231796948),(1528,1139547610426278069),(1529,18790645777),(1531,1121495824292298792),(1532,1130507972356915350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ba01fc03f155d 0xa4c3e9466f8902 0x2bf43fc47d3828e 0xbcc5da47d38fa6) (w 0x1f4c40b8b6b17ae 0x3c420a82930fbe 0x10560e581470392 0x2eda3e9c2fd03b9)) (q (w 0x178433787831272 0x143c37387770216 0x3c420a877f0ee6 0x7260a381c90396) (w 0x72c0e4826b052d 0x72e21c88d88393 0x27220e4c6db0391 0x1dca20ac5e11052))) (q (q (w 0xea443941cb8396 0x24e62bb87f891e3 0xd3a4c1c231038d 0xd841d38011002a) (w 0x15dc3ef4a4b86ca 0x215e0d6885695fb 0x1bd2588c46f0dc5 0x3042bb8b5b88de)) (q (w 0x143442b4b618392 0x51c5b08afc90af 0xd361a6841295fb 0xdc602c83710629) (w 0x1f7a1c2c38509ed 0x3040a3857716b6 0x2d6e23087728827 0x1cd25b0c14715fa)))) (q (q (q (w 0xa6c42b87358cf6 0x2bf45b087770ed6 0x15e077805690af 0x2d6a1b8c0ef06e1) (w 0xb3425c4b5b828e 0x21a45ad87770666 0x215c1438a950d52 0xb3657e877f0ed6)) (q (w 0x1dda42bc0f11391 0x18dc2c9885708c2 0x51c3b980f104e2 0x724209876d05fe) (w 0x51c3cf41c9859a 0x9ac0e48afd052e 0x43a0e4c6db059a 0x1a442042cd8bc2))) (q (q (w 0x1e7e23786e48827 0xcf419c82f9143d 0x248e07889229083 0x1be236dc6db15f9) (w 0x12bc45949c988de 0x2bf6235873a952b 0x161c57584a7095e 0x7243c181470ee6)) (q (w 0x1b6c5ad4b618db6 0x12c41e88b3896b7 0x2d845ad8aeb08b2 0x161c0a387730822) (w 0x7260e486db0f06 0x1dda57ec45915f9 0x186c50d49399272 0x2d6e5ea8bd69437))))) (q (q (q (q (w 0x157a45cc19f1171 0x3043714b618796 0x2e1654f84b696ff 0x4ec2584b918b36) (w 0x12c62d884590b36 0x3041574b938a96 0x17225cfc0f1172b 0x1b5a2e4c5290a0a)) (q (w 0x2e4a5dac9a71482 0x1c7434581f914ca 0x12cc16f82e305a6 0x29962c389750822) (w 0x1da25c9c0f31059 0x78a5c9cb93051a 0xaac2ad8ac70a8e 0x14a4263850517ca))) (q (q (w 0xb7c3a68b93100e 0x20b43a94ac78f06 0x3cc20884b1046e 0x2a82258c54b0e06) (w 0x85c5c8867b1052 0x3cc24184b30962 0x1db445b854b0e06 0xcb43d340f38e4a)) (q (w 0x1db439288b701e6 0x2b6a079c58712ea 0x1c7439d81e3094e 0x2c0c16f82e305a6) (w 0xb4e2358af9063e 0x3c432e85eb11b5 0x1b5c1f280670726 0x2a0426c44b19482)))) (q (q (q (w 0x12c41898193105b 0x15942b48bbf0ed2 0x13f4294897506de 0x12c63c182df0e9a) (w 0x156c22c846b10b9 0x201c294850517ca 0x1e0c3a682df0962 0xc9458144b185a6)) (q (w 0x1ab2540ca4f1362 0xcb440146ad905e 0x2a8603286d2865b 0x73617181f90399) (w 0xf2c29881f10abd 0x29605285f685c7 0x2a522fbc1cd15f1 0x26dc0884a958a92))) (q (q (w 0x189e3138110936f 0x134a5c8c2bf0182 0x24241c94b938812 0x274e4e988d89213) (w 0x105607884151599 0x22ca566c3d70abd 0xb8e2a488eb05c6 0x2bb25dcc49315d5)) (q (w 0x2a943f94aed80d2 0x157c078850507be 0xa042a6878f0ab6 0x20b40c9873703c6) (w 0x16242358b0100d2 0xaac28185650ad2 0x1cdc16f897517ca 0x12bc56d4aa58a52)))))) (q (q (q (q (q (w 0x157c1f686d0977b 0x2c0a5f4c2270462 0x11ac5804bef863e 0x282c2724bf588b2) (w 0x2fee28886e69417 0x2f325fec3a706a5 0x13e25c0c2fd1702 0x43c0cc85e10f6a)) (q (w 0x148a3dac0f111ba 0x14044a7448f891e 0xb4e1698a648a47 0x29965818bbd15fd) (w 0x287a54dc4af1535 0x2b1c38a4aff8c26 0x12c620884b115ca 0x2b1e0ec823d0051))) (q (q (w 0xcea572c8911615 0x2b9417d8bcd8452 0x11e445a861315cb 0x204437c84b908fe) (w 0x260e033898297ff 0x2a025a3c2f9168d 0x3cc22c8b7b15b6 0xb4c392846b0b0e)) (q (w 0x2ef45f040f384be 0x1e1c540c5871606 0x1c643b4874f0dfa 0x2f361818bcc977b) (w 0x1d4c3b4857705a5 0x1adc5f28be297c3 0x16043a784fb05be 0x12e433f86a30aee)))) (q (q (q (w 0x2f8424087190a52 0xb4c3c14be18ea6 0x1e12600c5770eda 0x21b439289b105c6) (w 0x300e12f82d301e6 0x300c3d884b1169d 0x11ac600852904be 0x7f40144b4f88b2)) (q (w 0x28343544c018136 0x2d3c2408a0d8b02 0x2e125a7cbe10a06 0x2204354822710d2) (w 0x1ab433d4b858b02 0x1e1c17180d30ea2 0x2ef638c8769177a 0x1d0411382f30275))) (q (q (w 0x15243bc84ff1102 0x14a43c1873b0b92 0x1cf45c2413b856a 0x134c2a584fb0e82) (w 0x541d38355116e 0x292c4da80110016 0x22da39ec2b50a52 0x2e162a685490e9a)) (q (w 0x89c43488a70abd 0x229e2c088810d52 0xf2422884f90989 0x156445b8217042a) (w 0x229c27d8be70ab6 0x14a409d873d170a 0x2ef415a846b08b2 0xf8c439413b8aee))))) (q (q (q (q (w 0x21a425c84bd08f2 0x229c35482c30572 0x140c3e888110b02 0x64c0f182030a9a) (w 0x26d43c1882d077e 0x15a43b4874d0df2 0x25d4155886d0aca 0x116423785290276)) (q (w 0x168209dc57708d6 0x1a8c2c084fb17c6 0x19ec33f8227108a 0xad424084b90ec6) (w 0xda427985d2842f 0x1a8c2c084fb1236 0x12e435b867f0a76 0x85c4ba85650902))) (q (q (w 0x4ee2948b4f0276 0x1d742bf8aa51271 0x1f4c38542178276 0xb8c3c782b51502) (w 0x21b45fa8b690e6e 0x4ec10b87a50a52 0x131611e81e288a3 0x1aac3248be90679)) (q (w 0x22dc2a685030b02 0x14a415a8bf516d2 0x85c3d2875d0e6e 0x140c3ae44f98276) (w 0x1e3c5c3827e8cff 0x66419d82f305fe 0x2fa44a681c10e16 0x1534324860f108a)))) (q (q (q (w 0x16040f186ab0d42 0x20b40be81950326 0x2fd433f85770eee 0x25d415585650ad2) (w 0x1e9422887fd09f2 0x4ec39b875d042e 0x223c5d741c18a52 0x541aa8b4c842f)) (q (w 0x1164008800b1496 0x67c346445188d6 0x44400d812e89f3 0x6e2fa85eb017e) (w 0x23b2097c05f0fed 0x17c469467f80be 0x1a8e42289ea8d1b 0x2b1a39ec9e31021))) (q (q (w 0x8b419e488f810e 0x12044c348a78586 0x1684108854091a7 0x15062da864c8423) (w 0x232a476c5770ef1 0xb4c258491b82fa 0x12c618885a685a7 0x220249cc2270ac5)) (q (w 0x25d415a84bd15ea 0xd7a440c5290b0e 0x7e1c9838d003e 0x22044a6ca8f0b01) (w 0x2c124dac5131103 0x2ec2e14a8186de 0xe2425e4a8f818a 0x21a4078810f082e))))))) (q (q (q (q (q (q (w 0x1a8435485eb1052 0x1a8220bc5810d56 0x23b4552c581130e 0x273c37f4ac78392) (w 0x105c2bb876b0f06 0x2b1c241848108ee 0x2d361468784958f 0x1f1a5a7c2830f09)) (q (w 0x1e6a5a7cb4f134e 0x11dc5a78b858506 0x4ec5638481136a 0x2e1455284170906) (w 0x105c09d8aa50902 0x1c843cd49b5958e 0x26d43c88483158e 0xa0c20b8a0d0902))) (q (q (w 0x13f420bc13b158e 0x724476c8ed0e43 0x12f457a833c936b 0x161c2948975056a) (w 0x1aa443486ab0c92 0x4ec0798b4c954b 0x15241e588b281e7 0x113c4ba84511746)) (q (w 0x113e09d8587031e 0x19ec087838b0975 0x105c240866f0bc2 0xb4c3d8441781e2) (w 0x3cc5a6825f082e 0x201a079c9b50276 0x295c078844f0b6e 0x295c3c842d38276)))) (q (q (q (w 0x4ec39080f305a6 0x13f43d340f3936a 0x441aa84d285a7 0xf3400a8a4b0016) (w 0x4ac2ad84590762 0x201a095c5290496 0x13f43bc441789fa 0x540088354889f)) (q (w 0x21b4235845905c6 0xa0c47644518a52 0x722390c0f30276 0x4ec07987210506) (w 0x4ee17f874081e7 0x2da2390c36f11f9 0x2dc52248ed81e6 0x26d623081c091fb))) (q (q (w 0xd7c563c7f70ca5 0x224257ac67f021e 0x3f413f4b4d8e36 0x2e0c17740fd8362) (w 0xdbc4b64b4f8a92 0x1ddc141878f16d3 0x2e0e27e80f30aee 0x23a25c2c2870ed5)) (q (w 0x180430185b90e36 0x26d42308b828b73 0x3cc23087f2936b 0x23a42e040f3936a) (w 0x295c47648e98e36 0x2792079c0f30382 0x3ca0e0c06901e2 0xd9426c40f388c2))))) (q (q (q (q (w 0x16fc30f48ed832a 0xbe443949b58466 0x13cc29981e29707 0x15942c6858f1442) (w 0xc642a181450b5a 0x14ce2bc87da8633 0x1f6a5c3c2850ef5 0x15cc4064ba38aea)) (q (w 0x2ef62bb877a975f 0x18f25f0c57d0fb5 0x2f8e008800b002a 0x1dec2be874b0fb5) (w 0x2ebc4044be7850a 0x2fa63c987e917ce 0x114425484a30015 0x94c56a846b1456))) (q (q (w 0x15dc3ed877b07ee 0x2f9c404873f0aea 0x1fa44088be90f26 0x2b562b9880888a3) (w 0x2f9e1fb84330851 0xc5c0ab8a8b1481 0x20242308ba2862f 0x2022261c4c314c2)) (q (w 0x259c21b84331746 0x1a92261c7e90986 0x15ec5c346a58a8a 0x20345d788091517) (w 0x18f2261c7930986 0x2f9c4de8a8d06ca 0x10dc39f83f712e2 0x203421b8b130a66)))) (q (q (q (w 0x1e4c3f4880d15aa 0x11945f145338986 0x130c299873f88aa 0x1cfc545880c8987) (w 0x125c39f880d15aa 0x130e3c987e90986 0x13f43b08a570ffd 0x246c3ff45338a06)) (q (w 0xda40cc84e50386 0x404034843104fe 0xa0c294870f0ec2 0x168c23b848905e6) (w 0x183c44188450e7a 0x14cc2c086ab0d42 0x15d440687db07ee 0x146c14288090ae6))) (q (q (w 0x1fd4129859f0fd2 0x11442618bbd0e7b 0x2f843bd473f8f26 0x1224387810102e6) (w 0x146c35b417388ee 0x1cf439f880902e6 0x1fa422884c30fea 0x15ec3b341738f26)) (q (w 0x130e12381e288a3 0x13d42798051036d 0x1e8407987a28e1f 0x43c53483928e7b) (w 0x1aac35485eb0cb6 0xcc611083308e7f 0x246e0bc817b0ae1 0x1dd24dec05104fd)))))) (q (q (q (q (q (w 0x193a534c773028e 0x1ccc545c0f3028e 0x2a360098009001e 0xa0455682890fbd) (w 0x15d43e54aad88c2 0x2c4e1e9855e95ab 0x2ab41448281160d 0x1322556caad0aea)) (q (w 0x1e5a583ca23028e 0x15d43bf4b878aea 0x97624b825c9747 0x4125d7c57506ed) (w 0xde42794bbd800a 0x3ec1a7454f8a9e 0x740854be18206 0xb143d5401d821e))) (q (q (w 0xbfc0a047ab845a 0x2fa62bd881497c7 0x2fd659c80510591 0x2d2152c2a505e1) (w 0x2d61ff825b01f6 0x192a12dc20504dd 0x140c32f868514ae 0x16042b9869d09fa)) (q (w 0x15cc32f4a578aee 0x30162ba864e9807 0x301e3c681470f15 0xce2604c5750e79) (w 0xafc54449bf937e 0x303628384d69817 0x2072607c3e51161 0xcdc0854c118916)))) (q (q (q (w 0x3cc3eb43378182 0x5ec27b4c13828e 0x128c39d4c1582ee 0x29a260cc4a9182f) (w 0x279260dc77501e6 0x14a446549e580d2 0x307e1fb891a983b 0x5ec0bb800f1201)) (q (w 0x30862b987489203 0x3c00487331516 0x161c60f4c238026 0x30962ba872e983f) (w 0xf04613c36d0719 0x5d429484d89853 0xe0c2184c2b82f6 0x16bc2d885670a92))) (q (q (w 0x30be1e48382985b 0x5ee0bd817509dd 0x1f2a277ca5b1001 0x29ac1344c318ae6) (w 0xc1c2d14a6b8e3a 0x30d624c89709867 0xad416082c714d5 0x29ae0ba800f02f2)) (q (w 0x193a61bc1011041 0x15e43274c3995aa 0x103a61ec65f1877 0x10d42074c3f8866) (w 0x1ba637485a49883 0x197a621cc030f95 0x15ec32f4c458af2 0x31265458c02988f))))) (q (q (q (q (w 0x312e08788770221 0x51c626c5791029 0x190c2f289b8989f 0x232419d4c51867a) (w 0x2c2c15d82c5143e 0x3c408785e90c8e 0x1da43d8879b00d2 0x2c2e148828f050a)) (q (w 0x2ffa629c18f0f05 0x17a42f586470d0e 0x1ec43cd80f1021e 0x1a43e8828f050a) (w 0x1fc421c87fd025a 0xc525ffc769086a 0x184a62ac47f06d6 0x2aac3438c55116a))) (q (q (w 0x20640878b0b0bd6 0xa143cd846f01e2 0x10e43fe87d11022 0x2ffc37c84350fe2) (w 0x1a92585c76900d2 0x133c2c24bff86f2 0x133e3f883f7081e 0x13ec46c894f100d)) (q (w 0xa143cd87690b0a 0x1cb2267c267099e 0x7be0ec81ef03f6 0x1f8c3c18b0b099d) (w 0x1e6a267c81718a6 0x11bc276494f8a46 0x2e465c88b0b8df2 0x314e40381c909d9)))) (q (q (q (w 0x2e4262bca61102d 0x1da40be87b100d2 0x27c1e780949723 0x148c5da43cf82ce) (w 0x34c40383e50e2a 0xb2c40c81c9097a 0x21ec3438261056a 0x30408885e30bd6)) (q (w 0x5f4585806904be 0x10d43f88bfb0ffa 0x134a5c8cb910ed2 0x31662888bb58a56) (w 0x2e4640b8b9118ad 0x252262bc4a5027d 0x1e6a1fac3e507ea 0xf844984c5b8516))) (q (q (w 0x14a42764c5d88fe 0x43a276c53b0ab6 0x69602c81a51766 0x20fe078883f021d) (w 0x282c41f838b15bd 0x13b6078836f09da 0x3c40d182fb11bd 0x1fc42768c52907f)) (q (w 0x1b9c46b87fd03a2 0x13b612f8c5b0a2a 0x198a46fc3f71881 0x2e42505c0f901fe) (w 0x205c3f184cf09da 0x2b641858af6899f 0xc2e4938b3b003a 0x1da2276c1910cc5)))))))) (q (q (q (q (q (q (q (w 0x105c28184c7035e 0x13b43b441af89f6 0x2b3a0d7c503035e 0x2b7e3b484ed831e) (w 0x133c2c08b918a06 0x133c1338ace9883 0x110c1e88a4a959f 0x10b61fb8673085a)) (q (w 0x15c42238bff1495 0x105c0d7842d015e 0x132c01983f70e9a 0x16ec05d8782815f) (w 0x11f43b48661031e 0x12e4034805907c6 0x21a4087801d097a 0x2afc35586a90bd6))) (q (q (w 0x2bc3e888111882 0x1c5406f84cf12d2 0xfdc20780331416 0x20620d7c7e3159e) (w 0x132e23084478ae6 0x132c3fe83bf035d 0x133a0d7c7e3099e 0x6bc52546738ae6)) (q (w 0x103c339881908b2 0x6be3f18acf07ee 0x19ce1e983d7085d 0x28161c68a050969) (w 0x2c6403d8ae90131 0x110c0ec823d0446 0x19cc39c855708b6 0x1b5c50283df0ab2)))) (q (q (q (w 0x1aa432d886913ee 0x13441ab81271882 0x10b42678969015e 0xfdc2078033035e) (w 0xce3a687e3159e 0x1f8c01984cb0ff9 0x1a451e4033899e 0x18405085ba815f)) (q (w 0x299c1c8412780b2 0x10b63548c40835f 0x132e01984090fc5 0x13462678529088d) (w 0xee02c803b021d 0x10c42ae82211115 0x12e425e847707be 0x9fc62086a910d2))) (q (q (w 0x6640cf82270f36 0xfdc0be81c310f2 0x13b43b480690ada 0x13442698b53100e) (w 0x10cc3fe84cb1722 0x132e3f184cf0066 0x132c2e786a71881 0x9405188968997)) (q (w 0x29144d08391021e 0x10c43b4836900d2 0x12e41f184770a26 0x183c32d8869097a) (w 0x310435586a90bd6 0x133c1fb817d0fa2 0x13ec01984330ffa 0x1cfa019c7e30996))))) (q (q (q (q (w 0xcc40344d180d2 0x10b2019c4cb0a0a 0x37c034810f0bd2 0xce2678adf0066) (w 0x2b92216c37912b1 0x15411944cb8e36 0x17442e0862101de 0xcf419c82070c32)) (q (w 0x81e38d8a1e80ab 0xcc3f880f3088d 0xd7a019c4cf0fc6 0x124409f44478756) (w 0x133e2638c0c827f 0x2dba276c4a51495 0x131c1c0462186ca 0x2f3452d86188703))) (q (q (w 0xe641d084748d4f 0x1ce624086b68daf 0x110c1e583b10e75 0x2cec4b584189117) (w 0x25d244bc0f11052 0x2f5c5ea8511169e 0x161c38e846f15fa 0x2f5c60b49598f02)) (q (w 0x14d429b83290f8e 0x19d45cd45358e3a 0x136c113817d0a02 0x2a743bc85110ac6) (w 0x222c39d83b508e2 0x1d3c3e38bd70946 0x14d63b585350516 0xed44b5c51109b5)))) (q (q (q (w 0x136c1ab8abc940b 0xa2c3a787730a22 0x6f414a4a3d8ed6 0x14c002884c94cf) (w 0xd5c1da87bd06ce 0x145448a84db098e 0xbbc0f88a670e9e 0x28f4135812d0ee6)) (q (w 0x14563c0895910da 0x2f5c2518a050e75 0x256453485150f8e 0x21b438e81cd0f02) (w 0x155445945158f02 0x22fc22e873b0952 0x21b428a86e108e2 0x1e044ac8a690e3a))) (q (q (w 0x155611081e28a2b 0x21363e388b30546 0x144414a81d10ac5 0x1a2c177853504d6) (w 0x3064238888b0ee6 0x21b428a81f7109a 0x1e044ac8a690e3a 0x73458e42ef909e)) (q (w 0x213460c847105de 0x213c436851503ee 0x1e044ac8a690e3a 0xbbe240889283ef) (w 0x1de228ac1f70f06 0x14563c085150392 0x14543ba843512b9 0x21361f88a7c8a6b)))))) (q (q (q (q (q (w 0x1c7423882d90e75 0x177a16cc78108ba 0x28542ab45df8912 0x12cc1cc84729117) (w 0x25661f8897a922b 0x9344ac89150e75 0x257658e8556922b 0x24541d08b150ab6)) (q (w 0x1374259824d12b2 0xf944888bf2922b 0x213c48a86c51223 0xccc28b82d90cea) (w 0x14d43b981f70f02 0xb64149876c85b3 0xf744ac873a85b3 0x14d6343817087bb))) (q (q (w 0x2aca1eec24d07b9 0x75c06380ed15ee 0x2fcc087822f0456 0x17ac19d8339133e) (w 0x19429a864911ea 0x4b422e83dd0d8a 0x6f43c0877b0ede 0xd5c59940c78ef2)) (q (w 0x296c448422f95a2 0xce445a84b91386 0x1924422867d0676 0x8bc33686690cd6) (w 0x177c37f80c70dc2 0x235c3b5877305fe 0xa4c287876d0516 0x1dec3b782d90ef2)))) (q (q (q (w 0x1dd40fb87830f02 0x231411740c78a2a 0x31c3a780690f02 0x1d3c03488c4845f) (w 0xf344ae42d9818e 0x2bc2ad856312ae 0x179c30585cf044e 0x144426d811102fa)) (q (w 0xb6456883570f86 0x8bc26e8501109e 0x1d3c03481f70f02 0x1b8433a8405018e) (w 0x7dc3a5877283ef 0x1f0a0fbc5150eea 0x1e040fb822f85ca 0xb660fb878108de))) (q (q (w 0x117411e80ad0e75 0x22fc1fa84710d8a 0x10d43e18511056a 0x7dc063874f0e3a) (w 0x1db43c085150eea 0x2b6530884f05b2 0x1ddc3c08bfb14d1 0x2b43bb8a6d015a)) (q (w 0x1d3c2918956815b 0xa4c53687750ef2 0x15840ff8554818f 0x25c20fbc2a30ac6) (w 0x15cc3c042d98202 0x14564bc81ce87bb 0x286229ac5790159 0x67c0df4555895a))))) (q (q (q (q (w 0x14d43bf41bf81d2 0x19a6530877e8a6b 0x19a4336c4351295 0x2b233ac77f015a) (w 0x24563bf88c59296 0x150c3da82f30a29 0x1d3c03485230ef2 0x1dd414989570b06)) (q (w 0x245421c87770cea 0x13b233ac6690efe 0x25542d144ed8956 0x2556149877e922b) (w 0x26e24acc5471545 0x255c078866f0bc2 0x19d43c184350eea 0x25543a7877f0cd2))) (q (q (w 0x47608e873a8cd3 0x1dfc05686691295 0x13d402883a28cd3 0x14d40e543a389e6) (w 0x1dfc3348777018e 0x72e1b48258818f 0x2f9229acc1b07b9 0x2d4a11dc23b0d16)) (q (w 0x19d652586698a56 0x2ffc2b98afd0f01 0x113e22784fb1297 0x21ca4a5c5051295) (w 0x2b141c14955938a 0x284c3b549579326 0x10bc38e80df17c2 0x23d432d839106d2)))) (q (q (q (w 0x113c2c086ab0d52 0x15724aec06906ae 0x15cc5a5884f044e 0xf2c3c186ff060a) (w 0x11dc60c84ab07ae 0x264e080843092f7 0x1bfc4c988610ed5 0x14ec1e985a10912)) (q (w 0x1b1412683ed0aba 0x211432d878313ee 0x160435086a9154a 0xd5c1fb84610eee) (w 0x113c1b0851312f6 0x25ee02c85ba8b43 0x281639f89c580c2 0x284e59c8bf51249))) (q (q (w 0x1daa413c83d104d 0x3ac07886ff0656 0xf341e48826907b 0x2440108110904f) (w 0x185c00f402180ba 0x24607c869c803f 0x8e40b080871801 0x299e24484ba947b)) (q (w 0x22ca534c24f1619 0x2ffa54ec5490952 0x8442d24aa58a0a 0x16960ad8c368423) (w 0x121425ac3e10969 0x26ce03689b29567 0x144c2d0812b0ed9 0x22b44aa412b909e))))))) (q (q (q (q (q (q (w 0x1a840f488450612 0xc145a585810e82 0x122425c43098912 0x11f623e88728b43) (w 0x33a427c3f71131 0x113c50640cf81aa 0x226623b8a610efe 0x1ddc24b845f0e75)) (q (w 0x24244cc4431132 0x4ac57e409181fe 0x25743a785730f02 0x1dfc4a583650ef2) (w 0xfdc207889914c2 0x1dfc23583dc8257 0x1cea44cca6107bb 0x1f3c330494b88b6))) (q (q (w 0x2afc06f85cc92ab 0x29843bf80b7089e 0x1aa4434862d0256 0x29843bf844f0b02) (w 0x124424b873a8b9b 0x2b1606f897092bb 0x2dc3bf844f157e 0x1ddc4ae812b14c2)) (q (w 0x2552095c8990b9a 0x268c55f88b5078a 0x1841b489930ed6 0x1dec3b78395071a) (w 0x299c37f865b07ee 0x113c2c086a910d2 0x10cc3bb84350efe 0x185c1af43958256)))) (q (q (q (w 0x44425d8a5d00c2 0x10143bd876f116a 0x1aa443486ab0bd6 0x10d43bf844f0b02) (w 0xe5409584330eee 0x1a740c48034872b 0x24f411f8077019e 0xd638e85a50202)) (q (w 0x43403a8053012d 0x25e0ad80df0122 0x1d44eb8a7d0985 0x46408d837b0d3a) (w 0x22404b81510862 0x1aac2f583f70e3a 0x10d43bf844f0b02 0xf7c4a5815b0256))) (q (q (w 0x1ddc1ca83e50d8a 0x2f1a04bc12b0866 0xe0c0d6850d132e 0x1c7404080890d3a) (w 0x2640388130819f 0x29c3b58993019e 0x9342dd87cf0142 0x37c01c805300c2)) (q (w 0x2afc08886610e9e 0x25c37089a3148a 0x17ac1fb877b0ede 0x1aa443486ab0bea) (w 0x10d43bf844f0b02 0x1b141f083e307be 0x10cc3bb839507ca 0x3a45c240718256))))) (q (q (q (q (w 0x291455f876d0e9e 0xf8403886ff0612 0x1dec3b7839507c6 0x1dfc2198777089e) (w 0x1682038c12b086a 0x160404bc6a910d2 0x43c4bd8660819f 0x26cc37080b91346)) (q (w 0x1dbc1ef83e307c2 0x2972098c0190ef6 0x2e445a84bb140a 0x1cea0a8c6a910d2) (w 0x1b8403a845b079e 0x9240b0813102a2 0x17ac1fb877b0ede 0x160435488690d56))) (q (q (w 0x1bfc048806d01be 0x1ddc2278071019e 0x4ac21a877f0866 0x2460f4833a80eb) (w 0x4c62c08bcb0d55 0x2b0c3628075052d 0x264c3b581310eda 0x37c21180cf0dfe)) (q (w 0x160435585eb07ee 0x1dfc22784330eee 0x47203ac12b086a 0x4760ab81530112) (w 0x267c3b584090069 0x1d3c47a811d05e6 0xc37080531372 0x43c02c84050ede)))) (q (q (q (w 0x1d456186c5003a 0x113c2c086ab0bd6 0x1c409584350efe 0xd42d086fe806b) (w 0x1ddc2c086a910d2 0x10d43bf844f0866 0xc140a640358256 0x59c37f876d0912)) (q (w 0x1b84001803502b6 0x742fc84050ede 0x2b0c362810f00b2 0x1c42c086ab0bd6) (w 0x1dfc22784330eee 0x12e201ac12b086a 0x22d42dd814d94ba 0x43c02c80350172))) (q (q (w 0x17ac3bd876f003a 0x160435488690d56 0x113c219877700e2 0xd609584350efe) (w 0xe42090c1211331 0xf40a8c393088e 0x1dbc52e86170b76 0x22d405184050ef6)) (q (w 0x196c4348035020e 0x1ddc03885810d52 0x10d43bf844f0866 0x12e43bb41898256) (w 0x6240d6c12b0866 0x16043548869017e 0x10d43bf844f00e2 0xf462541898256)))))) (q (q (q (q (q (w 0x7a61f289f70726 0xf8417988ad0cc1 0xe4c2ed815b023a 0x39c01e80cb0dfe) (w 0x41c3bd876f0002 0x6ba000c6e10146 0x7a436280011896 0xd408388b50312)) (q (w 0x211432d886900ea 0x1aac35086a90bd6 0x10143b780710b02 0x10cc3bb844f07ee) (w 0x609584350efe 0x10d43bf844f1299 0x10d41ee40358256 0x6b2000c0010256))) (q (q (w 0x6000803508ee 0xcec19e83011685 0xf84243403593ea 0x1d64e2866080e3) (w 0xd9a065c2ff0675 0x2dca017c02f0772 0x1bb208ec2a303e2 0x39c5a2412b8182)) (q (w 0xcf4087822d01c2 0x1d0435586490bd6 0x20520c4c5031636 0x100445241ad8aea) (w 0x7a613e85c4835f 0x7c626381931751 0x6cc4b0822104fd 0x131c47d84f6847f)))) (q (q (q (w 0x2ea2124c3ff001a 0x1c26380b304ca 0x2ce1ff83fb0ace 0x2cc13c824909e9) (w 0x3ec49240b3898e 0x13d413f83d30493 0x15c4156800d09ee 0x9e626382530166)) (q (w 0x7a406882670061 0x131c059894704f2 0x1e8416386ea8167 0x9a406881f083d3) (w 0x78c0c984d503fe 0x1c12984c70366 0x2d8a0f8c0b30026 0x2a411f81e304ce))) (q (q (w 0x131c059801304a6 0x13540ff82688153 0x15e43ef41ff8326 0x8fa151c57304f3) (w 0x2a40ff81e30492 0x7c427b84f507a6 0x131c00680130166 0x100c4c240a984a6)) (q (w 0x14b41d0826903c6 0x65426a89250062 0x1c9c26940b3800a 0x30720f8c4c70a52) (w 0x2582124c74902ea 0x9a445b81b3070a 0x7c400281950062 0xd420f8c253098e))))) (q (q (q (q (w 0x25840bb81b50166 0x94c26384f509e6 0xc40ff40b38152 0x5de12984c70326) (w 0xab42b884450805 0x6d427b804f04fe 0x30f40548253098e 0x5dc0f181f10152)) (q (w 0x15c4222800a83e3 0xd8c13482a70a8a 0x7c40ca84d70062 0x2cc12984c703c6) (w 0x13c492403182ee 0x6cc2a9823f09ee 0x2cc12984c70062 0xa142b987448063))) (q (q (w 0x42018c0310492 0x15c41fc8a4b176a 0x2494027827f055a 0x2a5c0f1825309e2) (w 0xc448084c71442 0x65462140b38a8a 0x239c1a741f1836a 0xa140f841ff89ae)) (q (w 0x13dc0da81ff0a52 0x240426380a90166 0x7fc4f884d30062 0x131c05984f7036a) (w 0x2ce01889010152 0x6d41a8819503fd 0x2a426384f509e6 0xc605980311202)))) (q (q (q (w 0x1f2c281860514ad 0x25f40cc8069050a 0x63c0ca864b06a2 0x131c05481ff02fa) (w 0x140c5778b1a8167 0xa0c32541b580d2 0xd5c1428745036a 0x5d460a84d706d2)) (q (w 0x131c05480b30012 0x7c61bf8b268167 0xd3c1b185450015 0x193c2948c4483ff) (w 0x7fc26b84d3032a 0x6cc0bb81e311de 0x94c27b84f3182a 0xc40f880b30152))) (q (q (w 0x23bc5ee41b3898e 0x65426b83630016 0x2a4129817706a2 0xde426381f10166) (w 0x2b02054c0310366 0x2a4004817502f6 0x131c01881f10166 0x2a62b987e08063)) (q (w 0x9a2059c5730ecd 0x14e20bbc19305d2 0x15d43ac41b38326 0x7fe2ba87a083e3) (w 0xc211fc193166d 0x292c26940318a0a 0xc262bd87ee854f 0xe163ef8c4f0fd9))))))))) (q (q (q (q (q (q (q (q (w 0xe4e3ef81470fd9 0x1f7a1cacc4d0fbd 0x94c14d43b98afa 0x8c4496429b84fe) (w 0x7240798b30878b 0x9760b4825c8393 0xf3e33f80570b75 0x14a45a987291839)) (q (w 0xe06283838087a7 0x21c46118c1f1841 0xf762ba81f90b3e 0x2a2c3328c1f1849) (w 0x100600780090026 0xce2201c4fd0e3d 0x19242ba872f14d6 0x1d2420185810d56))) (q (q (w 0xbcc2cf87250802 0x9c410582728803 0x114c22f869e8417 0x11162ba8c4e8807) (w 0xb62223c46116b1 0x58c5a042d98936 0x121e28286a4889f 0x209a261c3f7187d)) (q (w 0x35431044f18952 0x13de280872081ab 0x286a0fbc11d03ed 0x56c410450d8a36) (w 0x154e1b58c5c8a73 0x18a057c501015d 0xc3412d40638462 0x69607681a484b7)))) (q (q (q (w 0x2bd20c4c0690311 0x13f440245bb8696 0x173627e87908b8b 0x1c3a2edc0c90f01) (w 0x17e62ae84f5042a 0x2622302c58d1771 0xb1454346178652 0xf7420083288c43)) (q (w 0x112c10a84f487bb 0x140c3b344018aca 0xe5c24582108897 0x76443e42118d36) (w 0x43c07680bc8d37 0xe5c4e2869d8222 0x1faa352c48514ba 0x18402c85c3017a))) (q (q (w 0x15ec402469d8d3a 0x1b864c689748d8b 0xdf4243470f8a52 0xdf62638c590022) (w 0x2182243c4990161 0x17e238fc2ff145a 0x131c0ca818f0aa2 0x15462828b531196)) (q (w 0x1f622fcc3b112c9 0x1d62390c14701e6 0x1f82393c76701e6 0x15f43b385170dce) (w 0x1ca63b382910f02 0x3c403489270599 0x2ce23f5c2ff059b 0x148c4028aaf06d2))))) (q (q (q (q (w 0x43c40c85e11052 0x20843f587289043 0x208639480f100d2 0x2084413ca6d0fdd) (w 0x1ca429188269043 0x1ca446c88048e53 0x15f414780ac8e53 0x1ebc39484390fc2)) (q (w 0xa1405647299042 0x15f439488218f32 0x542394c4390fc2 0x1ca453045418a82) (w 0x130e1b284c28e53 0x17842f586870d45 0x6b639481ac8d47 0x2062413c565152d))) (q (q (w 0xa3c3d78717175a 0x201444a81ad0ff6 0x148c3b341ad888a 0xa243cc41ad835a) (w 0x11140d6882090e3 0x14562a18514835b 0x129e2c684a70b5d 0x2b20d6c57d0359)) (q (w 0x11140d6857d0522 0xef61de809a835b 0x208a410c2fd0e81 0x208e40c8713149a) (w 0x2d7422083610365 0x15942b38a3b0856 0x281c4ee8bef094e 0x21f640c87490e26)))) (q (q (q (w 0x6640cf82c91009 0x3a449489b8912b 0x1c6c0718abe9133 0x19fc3248ae50b82) (w 0x22962c086ab0bd6 0x187c4c0805d0465 0x22442df85c10e36 0x192447a80cb04b6)) (q (w 0xae416180ed01c6 0x160409d81310d56 0x17609880ed114a 0x1f9a098c26b010a) (w 0x8ce27f87750062 0x6b212dc0690b79 0x4bc08845bd8af2 0x104429a412f8216))) (q (q (w 0x1c6e0cf89148c3f 0x1312452c2bb0281 0x1b9c46244c5848e 0xc142ef48c58a22) (w 0x3941e78b1e8bbf 0x4444dc89ef10ca 0x1ddc3b7877b00ae 0x1eaa3b7c069118a)) (q (w 0xb1c34141818302 0x120c42c80d28d07 0x1dee17f833881a7 0x1ada36ec6dd1425) (w 0x120428581cf0a76 0x1ddc3ba87470f06 0x19b453046b7918a 0x22c235bc6b7015a)))))) (q (q (q (q (q (w 0x1ada1b5c3e106d6 0x11e443246b7898e 0x34e07580d290b3 0x26e247dc8c50eee) (w 0x2406145874f0d66 0x11dc0e88af31261 0x2d94295898909b6 0x2c0c2538a4b0e76)) (q (w 0x144446287770e3a 0x1e2422d8a4a83a3 0x18fc2ad83390a92 0x28e45bb852d16ca) (w 0x744179832516da 0x1c74480876b052a 0x15fc063876d015a 0x74647d86ff0a22))) (q (q (w 0x14ec0cc86b91595 0x15b40be85ad084e 0x1a428084db0aca 0x1cec3a7852b18b2) (w 0x2c0c253828b1496 0x37c078883d0ed6 0x144447d86ff03a2 0x44401284f683a3)) (q (w 0x1a42f086550ede 0x140445883e3130e 0x1ddc240874f00d2 0x9443b5828b118a) (w 0x10ec20281d10f06 0x1ddc53084110eae 0x15fc063876d118a 0x1dd2063c6b70ef2)))) (q (q (q (w 0x298405680c70cda 0x31e03b8932815b 0xc620e8cbf90b65 0x14d43bf43198a0a) (w 0x2b45d14325815a 0x14d60178200884f 0x44408780e70179 0x26a41cb8661138a)) (q (w 0x2f64c888b500e2 0xc920c3c1871341 0x621387730002 0x15cc3c08a9d15f9) (w 0x1dfc00087830eea 0x187c2138773015a 0x13aa000c0ad0efe 0x742056c2050412))) (q (q (w 0x1394274853b0332 0x106400e837483a3 0xdd617d85be864b 0x1f72213c4c7112d) (w 0x164415944eb87aa 0x16fe2ba87d48b23 0x258a30fc5790fa9 0x2f543e3466d893a)) (q (w 0x16c408e855e8d6f 0x288c24e854907d2 0x14a44ba845508ca 0x235cc5870e66) (w 0xa3400042cf859e 0x11542328a22851b 0x1c7616f80008dff 0x1c6a39dc57b0001))))) (q (q (q (q (w 0x3444fe471b85fe 0x1d5e4ff80ae8e9f 0x1dae43488b50299 0x236a3b6c5810d52) (w 0x1b54074876f93b6 0x59e0ae81670e26 0xdfc3078a3112f9 0x1d5c4bf88050cba)) (q (w 0x6401180250cbe 0x1c4c4cd8a4513de 0x3c407680e90fde 0x1bdc3e6825f080a) (w 0x8e36a876f0ff6 0xd1a1bfc9cd1395 0x59c4ec8023049e 0x1d9c573844b0dee))) (q (q (w 0x7e418988228047 0x141454b41678e92 0x20140b381f9898e 0x1a8447a884514e6) (w 0x1fec01185810d56 0x118c225876715ce 0x3a44f240238dee 0x1d9c573844b0e26)) (q (w 0x112c0e0876682cf 0x1d5e57381c18fde 0x2fc2f587cf1371 0x1db458d8a450d56) (w 0x10c44f384ea8edb 0x27744f280df02ae 0x1fec3b68819063e 0xfdc0a487cd101a)))) (q (q (q (w 0x1dce24d89708edf 0x3fc32f874f0985 0x1d5c3b7877301f2 0x2b9c225876702ce) (w 0x112c4f241678046 0x1db443e44c38ece 0x3a4389885302ca 0x203419984c301be)) (q (w 0x59c1a0857f0f9a 0x1d9c573844b0046 0x2052011cae70382 0x26aa011c023051e) (w 0xc400041678952 0xd060a385bc8383 0x112e3f781ad0fc1 0x112a261c28f0001))) (q (q (w 0x14b439645bd8af6 0xcfe19f83130636 0xe02396c57b0985 0x235c3ad47578a86) (w 0x15f4261476f8eb2 0x1dd62be87d68ee7 0x1d623bbca471375 0x15e43eb47798afa)) (q (w 0x1e062bc878a8eff 0x84a3c1c5790895 0x83429f81a31576 0xa04000420d861a) (w 0x1e262bb80008427 0x1e223eec4ab1325 0xf640a742818502 0x293c00043d982a6))))))) (q (q (q (q (q (q (w 0x6c404182248f13 0x208e2ba87d68107 0x1f9a41ec5730ff5 0x304c3f247218e42) (w 0x225e148873a90fb 0x1e2c462c57d0001 0x23ee4e98bf113a6 0x1e3c21c878b076e)) (q (w 0xe8c2b0490191b2 0x236421a87808747 0x1e6a47dc8fb0f32 0x73c29d87470e72) (w 0x1e3428384c71202 0x274c1e9473991f6 0x14745e6861a91f7 0x211432382111652))) (q (q (w 0x17a435183e310f6 0x44440f85e30bc2 0x2102108c48100d2 0x21ac351cbcd056e) (w 0x84406280bb0b82 0x10d43f7848106e2 0x20343e6857d0fc2 0x137414588d90ece)) (q (w 0x73c29d80310002 0x131c3a388190a0e 0x846018873a839f 0x73a0d7c1af0029) (w 0xc446241cf8422 0x1ce447d81ce8423 0xa2c2e487c2839f 0x8443d045c98062)))) (q (q (q (w 0x274c49742118512 0x73c01880010422 0x2a0e7c7390512 0x15e43ac421186c6) (w 0x1cee2bc87a086c7 0x172240fc7290ff5 0x131c29488d91726 0x15ec40f45c98a0e)) (q (w 0xc400085c91083 0x1062018c1cf0e72 0xb1430d41cf91a2 0x1d1c2a189788b93) (w 0x117423884c88e73 0x19a442e83808993 0xd043f8485d86ae 0x23fc3e1888890d7))) (q (q (w 0xe04202874d0a8e 0x2444c57d0002 0x23462be88c58522 0x151c42e88ef03c5) (w 0x1d0c26781fb04c6 0x1da403487bd06ae 0x1d3426383810522 0x1be42be800110d6)) (q (w 0x34413442639112 0x10d446c438184ae 0x1f8c20488d88e87 0x98c01984cf04c6) (w 0x9341d98b7a84c7 0x1b24287854314aa 0x16e410543b384c6 0x16e608780b900b2))))) (q (q (q (q (w 0x19ec2f588290615 0x3c413580850d0e 0xf7c2a18ac88617 0xdc418584bb0a1e) (w 0x1b241d987030906 0x98c0de803109ba 0x12ec23b8a548617 0x2b0c1f285eb0d0e)) (q (w 0x98c01880f10616 0x2d742578a548617 0x1c4a1d9c45b08da 0x104422583b3173a) (w 0xc4131857b0dee 0xece12f86db0182 0x1744300803f0415 0x1b6c0de84dd101a))) (q (q (w 0xbec139882904be 0x178441788f905ea 0x15ec01880f10216 0x17a443d86471552) (w 0x3c41d9810b0bc6 0xcf201fc30b0062 0x1ac4323859703da 0x82e16285e30bd2)) (q (w 0x2312185c2f51149 0x218201fc293007e 0x13041d143b3908a 0x141c263803104d6) (w 0x97c14a44af91b2 0x13061358333052b 0x1bb209ac1130269 0x3c4541450788de)))) (q (q (q (w 0x1806163871e8a1f 0x2b4a364c00b17f9 0x1a5c332877101e2 0x1d361b483510ca2) (w 0x1cd23b8cb710ecd 0x292c1be47358cde 0x18043d1485d8a8a 0x1dc43a946018dda)) (q (w 0x1e8c16386ec8ee3 0x22264198ac290d7 0x133a03fc5d500fd 0x216a108c1950422) (w 0x1a74352839707c2 0x17564ce826b010a 0x169c19d822d0d4d 0x17a442286471866))) (q (q (w 0xbfc13580850bc2 0x26e407185d48b4f 0x43a2d3c2ff0b4e 0x2f7c55745d581d2) (w 0x1aec47a867104ea 0x3c417f88610d7e 0x187c22b86a58062 0x1804352873a88af)) (q (w 0xc429d854508ae 0x236421d874704c6 0xf4c40f84af098e 0x1e8a22bc8d90876) (w 0x1dfa257c7a1028e 0xf4c40f88d9086e 0x1bec46e443788ae 0xbfc39c826288af)))))) (q (q (q (q (q (w 0x9da30fc03105e6 0xe8c59284f307da 0x1b44285826b098e 0x3c43ae861f00c6) (w 0xc43d284350fca 0x18e46c84370872 0x98c031853b0d49 0x10d43f287a5175a)) (q (w 0xa4446c84370872 0x18e000828f0002 0x1d4c38b851504c5 0x130c03185e11372) (w 0x98a13bc03101e2 0x9dc148c5150cde 0x18c46c80310b06 0x251c2c84277918a))) (q (q (w 0x23fc0f183f904aa 0x2a8c5ec854710ba 0x10d439984c703f2 0x2364000803104d6) (w 0xdf21d1c50b00c6 0x23bc5528011076a 0x40fc81e304aa 0x236421d8aa30a8e)) (q (w 0xe8c26380630966 0x251c066437d84ee 0x29d420e842306a2 0x954477821106fa) (w 0x142c018826b03c6 0x2a9400081f9098e 0x236413b83a30876 0x18c55185470966)))) (q (q (q (w 0x5ec1b384ce819b 0x142c066800902ea 0x33646282770746 0x3162108c0e91371) (w 0xff421d4277876a 0x44364437d87f2 0x2ad41be8277035e 0x18c25988d9098e)) (q (w 0x334156800104aa 0xc413585450662 0x2a8c5d684c3019a 0x249c01840cd80c6) (w 0x6bc1798290835f 0x18c4dc85e10a16 0x6ba13bc03101e2 0x6be26187530c3e))) (q (q (w 0x66c08780b91389 0x21433081af0bc2 0x1d8401880f104d6 0x66a0d7c0cd0dbe) (w 0x1a1c47a85eb0b72 0x154c55581af116a 0x137407882770dbe 0x334018826b010a)) (q (w 0x18043f7419b80c6 0x14ec36e89d304c6 0xc421d819b1546 0x130c03184b311b2) (w 0x1bcc2d3419b819a 0x12f416381e907c6 0x1af432488690672 0x6be17f88610d7e))))) (q (q (q (q (w 0x1f843de83590b4d 0x1a40d786f7101a 0x6bc3ab8262835f 0x14ec26180cd0062) (w 0x10d41e980631546 0x23ba0d7c19b11b2 0x19a44d881e304aa 0x133c0c985450a8e)) (q (w 0x1b943d087bd06ae 0x131c55181af0e4a 0x130c066800100d2 0x23640cd843500c6) (w 0x1dc438f8262835f 0x2a8c1e987470a76 0x130c3a98031098e 0x10d40d78063019a))) (q (q (w 0x18e46288d90336 0x299a066ca350971 0x66e244830f1186 0x1d0c3f0857d00c5) (w 0x6be031857b11f6 0xc220f4c1990d1d 0x6be03188fb035e 0xfc17982cd0ecd)) (q (w 0x6bc018859f0a2a 0xfe47d850b103e 0x1c4c4dc88311375 0xa46240842684ef) (w 0x11b403b8a1516b9 0xb44520845b0626 0x236c36a824f12b2 0x9dc0ae82910bc2)))) (q (q (q (w 0x1d9c20a80c10dee 0x98c2db87af0526 0x1d24225850b007e 0x104447d8063103e) (w 0x15ec01881af01e2 0x15e43ec403180c6 0x3e407f8650807f 0x3e617a837480c7)) (q (w 0x2f220d7c4c513ad 0x2131c6c3121a 0x1dcc3b7427785ba 0x11dc50c42918822) (w 0x1c6441284190dfa 0x21c04588e2855b 0x28ec2a582250b5a 0x66453482e105a2))) (q (q (w 0x3c447c827305e6 0x17ac56186c3049e 0x1c64156867711ea 0x3c4018875f06de) (w 0x1142112c75d0eb6 0x20d423b82f30f8e 0xa3c00080c10b8e 0x1d7c1b782250dbe)) (q (w 0x8963ad80f10062 0x130c1128bfb0ef1 0x8941448750844b 0x8942888290844b) (w 0x5544878000844b 0x884111834305be 0x110c22487590f86 0xf345b387870aae)))))))) (q (q (q (q (q (q (q (w 0x158c2ad87510762 0x144414485290476 0x1da401887190ece 0x2e7a0aac72d044a) (w 0x15d43b2422188ee 0x15cc2ba8726844b 0xa462b3840e851f 0x174a0f8c1f10ec9)) (q (w 0x76c0d742ad954a 0x199c0ad85a50c96 0x2b444841db8e32 0x4a2056c3390676) (w 0x6c0ef8151024e 0x56444881b90226 0x2b417983030536 0x184430986610c9a))) (q (q (w 0x1d543a988b51346 0xefc1d0857f0ec2 0x1a8444186ab0c92 0x160435488690cb6) (w 0x24d2056c6df0ebe 0x98c0ed80ad02c2 0xde41bd83c907aa 0x196c080899306d2)) (q (w 0x101425585810d52 0x11c61740ad87ee 0x13ac03b892b012a 0x25623786de808f) (w 0x2059c4610165 0x292c5a940d781ae 0x11342d641278a52 0x12b41c341db8a96)))) (q (q (q (w 0x1d9c3a5836283bf 0xa6e1b1876684c7 0xc92166c0f117ed 0x19ec2f5882915b2) (w 0x2aac3b084b90d0e 0x1d7c00083a9059a 0x2622168c75b0062 0xce417988c903ca)) (q (w 0xa143a8846d0ee2 0x11dc49b847f0c26 0x1d541668aab05a2 0x5543a987190ec2) (w 0xea413180010eb6 0x154c53c807485a3 0x17941668aab021e 0xb4431f86431052))) (q (q (w 0xea43b087550002 0xc43af82630eb6 0x5c203ac7670af6 0x1d414d417190d2) (w 0xa6e1a0875a80eb 0x255a168c2850001 0x216ec3a10946 0x224c3af425784ae)) (q (w 0x98c3ad84770062 0xb865ab86fc85bf 0x2d9c22d829b0eb1 0x16ac4138b6c8537) (w 0x24dc28885491606 0xc963ad871903e6 0xa6c2288001059a 0x1d6c16f82e100ea))))) (q (q (q (q (w 0xbcc0a0429b84c6 0x163414285af0ea2 0x7ca142c1550ea6 0xc945b38285126e) (w 0x43ad82e1059a 0xb7c14d87710af6 0x5543b3807504c6 0x7ce19584a680eb)) (q (w 0x98e40680f30fb5 0xa161b784fd12d9 0x214dc0c11551 0xb6c00042cd85ce) (w 0x9a6134800085b7 0x206dc25f01b5 0x36400040d181a2 0x99e133800081b3))) (q (q (w 0x2141c2830001 0x954000425384a6 0xb5616a800084ab 0x216bc2d70001) (w 0x64c000418f831e 0x6560ca80008327 0x65a14bc25f052d 0x994000419784be)) (q (w 0xb7e175800084cb 0x2170c2e90001 0x266c00042e7916e 0xbae515800085d3) (w 0x2192ca110001 0x271c0004331918e 0xdd652c800086b3 0x20ea1bec9d10001)))) (q (q (q (w 0x29bc000438784be 0xea631d80008747 0x2d521dfcbd10001 0x2c2400043cd84be) (w 0xfe65df800087ab 0x1b6a207c43d0001 0x20b4000441584be 0x107647680008833)) (q (w 0x29c2211c5330001 0x97c2ed442784be 0x6ce0d9800084bf 0x221bca970001) (w 0x8fc000417782ee 0x10f62a88000847f 0x21c0c3810001 0x8c00044498e9e))) (q (q (w 0x60fc80008047 0x7e63ef80310fb1 0x25aa226c4e302a1 0xad4130817d0b36) (w 0x27dc15089ca88a3 0x1964099826f038a 0x179c2f8882f0b9e 0x1a408885e30bc2)) (q (w 0x1f9422883570a02 0x15f410187d508c2 0x1ccc3f482b50d16 0x5fc01887e7033e) (w 0xccc490812b0dda 0xa86149875b0986 0x1444228c4090b09 0x1c3a267c2a10f86)))))) (q (q (q (q (q (w 0x1fc2279c0af02fa 0x2d444ba450b95f2 0xa8426785158a22 0x133e17285148543) (w 0x4ac299c46f0fa9 0x154626185478192 0xd5c23784070fa9 0x1546318866b0aa2)) (q (w 0x18c42a8887b0541 0x15f429982a08aa3 0x173c05745338986 0x2484299c5330c56) (w 0x1f9c149875b0666 0xc1c0c245838062 0x129c5eb8a228b23 0xed42c185910fe2))) (q (q (w 0xbcc38480e301da 0x15441378a0904e6 0x67c26187b70fd2 0xa4c3ad83331242) (w 0x142a2a8c0310fce 0x142e39987f1039a 0x18c443d84cf0541 0x61429942a18aa2)) (q (w 0x9cc18380e301da 0x1fa428582a104de 0x24840cf84c30f6e 0x1f9c149875b0666) (w 0x61626183090062 0x14ac2b183af09b5 0xc1e53182728543 0xebe07981470e0d)))) (q (q (q (w 0x133e0fc81470fcd 0x142e2c782550ae1 0xb5612a82d504d1 0x1772299ca3d059d) (w 0xaec2e445519106 0x110c1d8869e8577 0x160e05c88a08ae3 0x15cc39785f70fc1)) (q (w 0x163425185aa8b23 0xa4c0df87588b4f 0x9a20dfc0310fb2 0x1c3c1da8569167a) (w 0x16022d6c71d12ea 0x2ab439e45b789fa 0x104460980f3180e 0x1fbc16c87988b73))) (q (q (w 0x17263f087fb0e26 0x1e8438182d90e79 0x11843c542d9955a 0xa043c742d985b2) (w 0xb662e482d90f4a 0x1ebc3f085770045 0x1ebc14382d90b72 0x8e16c85b90f32)) (q (w 0x8a0d6c1470359 0xc0c188830d0aea 0x1e840188aa68047 0xb6615f8140850f) (w 0xb0415f85070fdd 0xc460c287a2861b 0x47648e811d0ab5 0xce45e688a71705))))) (q (q (q (q (w 0x176e12b88f68b73 0x1db22eec5770381 0x14a415346018a06 0x1e32153c47510fe) (w 0xa9a23ac9230a1e 0x26f2287c46f08b2 0x64c26d404f809e 0x84c3d6461f8a5a)) (q (w 0x18c65e982e68c57 0x14cc11c80870779 0x4ba11cc161059e 0x4ca097c3cf0172) (w 0x1782167c4b910aa 0x19d45b343bd9172 0xb2156c5d3055a 0x9a2015c0890056))) (q (q (w 0xab43ad402d8326 0x11bc3b342ad851e 0x2e840f143cf8ae6 0xab4407819307be) (w 0x15a42c484190f0e 0x8ec4ba82ab0aca 0x2cc3ae87190a52 0x15dc2b987670e3a)) (q (w 0x1d6c54e87868b13 0x18ee2b98767051e 0x15cc3b384590559 0x1bf40568786855b) (w 0x160409880970ea2 0x1d4c31d8769055a 0xa3c3ad87610b12 0x2cc3ae85730ece)))) (q (q (q (w 0x1d92056c3cf0dbe 0x1d92059c0ad0e96 0x1e1a147c0ad17f6 0x1d7403a88b30a92) (w 0xab60568765051e 0x1b0c179808902b1 0x244446780df0226 0xabc3c386fd059e)) (q (w 0xb4460580c1057e 0xc43af82510ea2 0x5543a980750eb6 0x24dc3b480ad0eca) (w 0xa3c3ae80b3055a 0xa3c3ae8075012a 0x156204ac0ad0eca 0x14a43c383cb07ae))) (q (q (w 0x2b43b280950a22 0x1d45fd875c812b 0x1d60568765012a 0x1d40f8409586c6) (w 0x2ce03a8778815b 0x472048c0910e81 0x25d429482e70a96 0x1d9c2c387190a22)) (q (w 0x1d43ac8225012a 0xb7c36f41138166 0x1d4426d83570562 0x1f0c16882b504ca) (w 0x5543a985290a22 0x44c3b480b3015a 0x1d43ac80950ece 0x16e281805a80eb))))))) (q (q (q (q (w 0xc4c29b81930dc1 0x8ec1a3871d1856 0x51c2df40958e3a 0x1c5de40ad880a) (w 0xa4c2918074800f 0x2ce2308393030a 0x29b4089c4610771 0x15f40fc40b38166)) (q (w 0x2ce2bb84610166 0x55634f803116bd 0x1d4280846508aa 0x7c629181f8830b) (w 0xe4a112c4910d3d 0xa3403a428f8986 0x1d2157c503055b 0xabc4ed828d1372))) (q (q (w 0xabe05984c30fbe 0x16b404a819506cd 0x1c1c0b284650e5e 0x118405982af01d2) (w 0xabe059828c812b 0x2cc2618497175d 0x41458c42b1812a 0x440058015074e)) (q (w 0x5e40ba8268859f 0x10a20bac39f01ba 0xd144ba85991626 0xfa405983ff0e3a) (w 0x119415882cf12ce 0x25d21a2c26b08aa 0x1c741a28175011e 0x11a404a84050166)))) (q (q (q (w 0x115423282b1059e 0x8ec597408f84d6 0x23c00480070ce6 0x9ac15882cf07d2) (w 0x2eba003c46508aa 0x130c003816512ce 0x2222003c0950166 0x1c4440b86d3061e)) (q (w 0x136406f81951382 0x15942b385990862 0x13cc401408f92ea 0x2d6c1ab808f06f2) (w 0x173c25f8377080e 0x4442f185e70cd6 0x1a43a280070e3a 0x25415784c300ea))) (w 0x2542618bb10166 0x78166 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15503564852),(1,207993875794555023565875363844),(3,76472860093838497019789367),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,1950091625946628101),(14,18790662149),(15,119997989129284845159678022),(16,10331401704357599756293),(17,4686031507602916499503),(20,515044718053547161499015979150),(21,62871780292670594393186437),(22,846774598091571252),(23,14228693133),(24,2040039),(25,139649050722388),(26,53171655395067583412431608611286155295),(29,18790801415),(31,126458065297510),(32,129659876868988179732037639),(35,69520577224711166858862737),(39,896320791733747847),(42,3568500365629886830938179358595844207177515012),(43,153937466695687),(45,10921017453581997228039),(46,314473343895708086632830132253),(49,7932964730244871258176),(56,193520556695583),(57,2150158270771006118234128973406212),(58,1376296),(60,7563957791726800871560),(63,14462598659850004193286),(65,71938096854073946101915783),(66,1491011),(70,6862963503626974257287),(72,11806461199907992092717),(74,1139534413735559223),(75,207266465456159),(82,3468280650071825096723),(84,138552693170260),(86,139102583201877),(87,1333122118241820708),(88,999917878962176135),(89,1139534413735321653),(90,968374535534575763),(94,106395802780203537243062303),(99,7674624745370176069774),(101,1441221704109449264),(102,572017632325910590),(103,572023680109649951),(104,117107988783156),(105,53332152991775),(106,7859051652060552429701),(107,117108525670452),(108,117107988668468),(109,702643465285042229),(121,139102516093015),(122,212945636025492529259076435972),(123,9150409306713055330424),(124,14352044306644888641580),(126,7010587004609718640775),(137,1139547060267057205),(142,77078356124920376177696930),(143,69521425955105635693084806),(144,8080642276071874658451),(147,1139537713949221070),(149,963856087936049173),(151,123627313031446087346757661),(152,38387859362269053476855837),(154,1279107510351142924),(157,4686017987456105152567),(159,1013430327178879126),(160,292768064666525718),(162,1148544911525945506),(163,16979255381),(166,119696643221691613122756674),(168,99143871166979901547937796),(170,981897982155620454),(179,9408956492909435781240),(183,2576128490155799620174094440783916),(184,28790497297),(185,7181353014),(187,1139508573870653492),(189,15570935971),(191,11363433064927097757716),(192,37782769078483210838540293),(194,9335065924474164412521),(195,6004316231099708681039842809798660),(196,299613528476544798892258222084),(198,1441187619047645213),(199,11342749748),(201,11611185204),(202,11074052148),(203,774711505958502453),(205,572010484359159839),(210,6912663559),(211,10847144907794660253702),(214,8322211925),(215,62871005538427247334113413),(217,1017926228882333748),(218,66525151658025),(219,819750800968704134),(220,1035923583082487942),(221,1035927981531652230),(223,9187433417936868925471),(224,15503646772),(228,139103724052567),(229,1148538315932352583),(230,1148557006153949346),(231,436900846740488214),(232,7261734054629727131314445500604486),(233,126457663250599),(235,307041168527758110209454997532),(237,1148555359772344495),(238,391848905870377015),(239,1148536114023514271),(240,163422896224259110650398244873),(241,102266259734690),(244,1148545463832068135),(247,1144041864137384101),(248,7821959967042527748137),(249,140202430881951),(250,130857454665901),(251,1044949475578585250),(252,116556286443604),(255,116561118437440),(259,2150098845719447346883893393530886),(261,154489772843053),(262,1052357243690982083009507156015),(263,139104060145843),(264,153935319212063),(265,12953509940),(267,1139514613868953628),(268,140204712927439),(272,1004350549350850589),(274,74961702855361106359713912),(279,1139547609151053981),(281,64684283402706923586748457),(284,515041393987113530639204360244),(285,139101174374562),(287,1139534963693428788),(289,869296994543485073),(292,15503483004),(296,4685936918815998222391),(297,12282388532),(298,12550823988),(299,12013690932),(300,1148538315932745878),(301,53332622516244),(302,8302007728900203356305),(303,1134975281522974741),(305,558512881428783188),(306,12684927028),(307,11074183220),(308,846774597487591476),(315,106115556941876),(316,136353669947512),(320,12953510009),(321,12282306612),(322,66527366406199),(323,127007821660224),(326,12953395252),(327,9335016388178475941940),(328,1130522268021588116),(330,105565331456053),(331,136351657033781),(333,11807303351597028188189),(335,1148555357825917087),(336,127557107581092),(337,16644735101),(338,9298023808193461977243),(339,70125962660895344593305756),(340,18791718920),(341,16980082875),(342,12952436776),(343,1139534413736255543),(347,14905446628856040955950),(349,15089999660526313381934),(356,17114652838),(358,103915459944500),(360,16711606324),(361,1035933475532513344),(362,842263300809064500),(363,139100906020916),(364,2398355982999265452054),(365,106115557072948),(366,1148544363515281623),(367,139100905775156),(368,139100905906228),(369,9408979002109734609058),(371,1139514621251829812),(372,968361341596360756),(373,9408979010355668992052),(375,69825901371479),(387,247718871702863880),(388,138552827101237),(389,562985691509088278),(390,7896165777551680577589),(392,136903559659584),(393,869299742987010207),(394,423386198426435592),(395,5131999333438738360508656397762705),(396,1148544911525994658),(398,436896997308620808),(400,860288145685758111),(402,140204712501300),(404,1148522920622260386),(406,9408979024648782938214),(407,77078356052838589796892830),(408,9408979006505968984116),(411,463918593931976726),(415,76775349870713183812206751),(416,712789),(420,80273342496835),(422,188022797295683),(423,887298196832829572),(424,896305396087570564),(425,950348591616016516),(426,124804368744580),(428,74960485212600413229056052),(431,1459212463857246212),(435,116561924366468),(437,3837359668178327298056),(440,6308945927),(442,77077212206070737614905396),(443,1139547060267761784),(446,1139542110049198132),(447,51510160965147787008143367013698682896),(448,959370085729984564),(449,126457663250566),(450,136353804877944),(451,887303695867617333),(457,1139547059529613432),(458,138555109834872),(459,15053020595190753755202),(461,923326993851793540),(462,1148555359033942175),(463,932334193106534532),(465,7859209280796557885492),(466,986377388634980484),(467,119860593524899),(468,77075441242078467832651828),(471,1139497575264215070),(473,1860056472474886199),(475,138550679609398),(476,136353669906485),(478,1265568123831263254),(479,631425892784853727616146096180),(480,1612345848116158543),(481,13209454081026391023695),(482,11806479192864413949969),(486,76473118397796775732740149),(489,16980435156),(490,9408979015302062006324),(492,7637807818416556556438),(493,8486511172590022500448),(494,1148522920622260345),(499,262472305868950137102397882384),(506,436884902009708561),(508,139103388901428),(512,631425288912419899384035377314),(513,1117016416941883512),(519,9408979015303471317044),(521,51682885312534),(522,139103723774005),(523,1144040757646008425),(524,71334962244954524694642740),(525,3468379737512246435871),(526,1062973771168653364),(527,1396185707164516383),(529,1139477233359724596),(530,554664542999747723825853546654),(531,851272699623800885),(534,8523409190731657134287),(539,127558516842548),(542,8781713155605627584564),(546,16643711061),(547,139103322095700),(548,9298118361792853803060),(549,138552828133500),(550,6653432568694733706463067963981828),(551,8301967182756440096913),(552,136904768659653),(555,549710364954037386146134409224),(563,732948758678933967724783665156),(570,117659959279639),(574,17614238573113873849913672600012554271),(579,9408852906269715611783),(583,572004986129735688),(586,9150598493085333971064),(595,140202430939295),(599,1139528367697559616),(600,14093884489946221633567),(602,193520556818511),(608,92363339259957),(609,16711688244),(610,102266460979345),(612,1139527267782991956),(613,6490633536406537384372884090298374),(615,9335088446873300566118),(616,113949449821436902342524969),(627,13909340484717529980969),(629,15436669071),(630,1004420928699408543),(631,2576128492272046993798201755557932),(632,1148536666665394383),(635,1477237308465381417),(636,4058752127205888040982),(643,1139528367763800092),(645,1148542163887808564),(646,4095636594410358423596),(647,9335097459570181259468),(650,139104932626620),(654,1720444884026400827),(655,1477237857751433257),(656,3837215535395447840806),(657,56630687752233),(659,200118431744044),(665,4219246335433220278669468278857780),(666,71334445664062866655125668),(668,549700692145365843257385468049),(672,6652887866915944311476880993730564),(675,1139528359240704021),(679,9408884439714182652111),(680,15237479035874883067945),(681,53332153065494),(682,9408807857625500999837),(683,1144045712428351662),(696,1117015317161820280),(705,51682885214227),(712,1148534466165022804),(713,3514711),(720,193522570108959),(722,549710363957796167558068674705),(723,140203706245335),(726,1139527266910634036),(730,1751936540138848260),(731,25233924199),(732,435582533303392589543607963695422059651101),(733,693272719235784888018847113224),(734,138552828133429),(735,117661972242518),(736,1823994134176776196),(737,1842008532686258180),(738,1135033558257049705),(739,423386198426435604),(740,76166901860644766840438814),(741,129757943029936),(742,1035927977974374454),(743,3481897),(744,1769972931565568044),(745,126455112474729),(746,153935319130120),(747,3481873),(748,3547409),(749,64381166666242057993084980),(750,15503646841),(751,69825498456095),(754,3449113),(756,3514649),(757,3547417),(758,3350811),(760,3416349),(762,3547421),(763,140204712665250),(764,8302007728900068868255),(767,3350821),(768,314473343895676561434767335453),(770,140203236532443),(772,3449129),(773,3837138962656104972296),(775,3547433),(776,14352044320389790793794),(777,14942340130748496445506),(778,1783483730447679532),(779,1148539963052490914),(780,1819512527466643500),(781,1842030525603495980),(782,3318085),(783,127556503576628),(784,1441220604597739537),(787,270245117116448776),(788,3449141),(789,1116993320955412532),(790,23624147041),(791,1337638912679927846),(792,626468995061985794956127911988),(793,1400689310483095607),(796,138552693194805),(798,80273342496875),(804,3547457),(807,954843394345042004),(808,864771401797632064),(811,3449161),(812,3481929),(813,3514697),(815,1134987379439861884),(816,14610298737421724516418),(817,1143994578694602878),(818,963850593599782998),(819,959367336615452819),(822,1148541614534811808),(823,1860056471602651191),(824,3449175),(826,1040451374985887949),(828,819735405523927094),(831,153934379589637),(832,539806844418294389203784573063),(833,4612122911576070422557),(834,1035908187637710950),(836,1724939137402593367),(837,1139516821281816738),(838,153935184994309),(841,4021867631414518071340),(843,1008886589873487968),(845,1135012671898640540),(846,1842126184927215671),(847,1117012568181407864),(849,122113314269300151913193513),(854,1860034479222349855),(855,8191322758109539254407),(856,3416445),(857,154487222747158),(859,1148557008100139170),(860,1148557008301637718),(864,140204712976574),(866,138553900974133),(869,1008928926440472734),(875,138553499181212),(883,136904768757973),(884,572008833883758614),(895,1139534415145844822),(907,572010484829003831),(909,38387453524891682856165417),(910,139101174472756),(911,572017630178148407),(912,1139537163924217958),(913,1441221704109490207),(916,138555177050236),(917,130857454805197),(920,572017632728588375),(922,69825498636343),(925,116561118470208),(926,9335016377178527531072),(927,113949449821436902342524936),(928,544992733879058492),(933,16711868629),(934,38552297669042826323946995117030670391),(945,436900845264011312),(949,15829089910521336700994),(954,123159530176565),(955,69825498374175),(957,1441221704109490231),(958,47833453608968),(960,116560447381558),(961,138552828133461),(964,9335178503470135394356),(970,292766964349476884),(975,1139527816598519836),(981,37782769078483210838769672),(986,71939646596699983966560264),(988,46733807747080),(990,46733807820808),(992,468427692929744904),(993,139104932757692),(994,1697913688528707625),(995,140204712902846),(997,1116972980930379896),(999,1787965339640979460),(1001,391848905736118303),(1006,7933045821429597528223),(1013,572004985794388009),(1019,1842020080779714564),(1024,14905541226988472623148),(1029,1148557008301383839),(1031,66527433597008),(1033,1720444883556900943),(1037,1441187618913443871),(1038,188023401332823),(1039,138555176222816),(1040,4464580475937112907807),(1041,123159530381408),(1044,3383639),(1045,2810185),(1047,3383607),(1049,154485544902678),(1050,34088551628820),(1051,572003885611655199),(1052,1441187619047546897),(1054,138553498476640),(1055,3800421130839018364975),(1056,138555175993397),(1057,1396185707835744278),(1058,3383679),(1059,1076474122878681250),(1060,572010484828979255),(1061,69824827285535),(1062,7563953288127307718796),(1063,972895731307413637),(1064,130306355986516),(1065,9297884160865784561694),(1067,1540300898059345975),(1068,53332421566534),(1069,4685968444013859700798),(1071,1148555358362935455),(1072,1720444884026400823),(1073,139103792021700),(1074,53332622893126),(1075,467994533489602041545992814728),(1076,3514721),(1077,7896071240446439505981),(1078,140204713017532),(1079,1400655222267109407),(1080,1135044008248049718),(1081,262470492037476332793191841836),(1082,116561117970485),(1083,207994783005536658841307095046),(1084,1333122667527872548),(1085,3416373),(1086,1139533865389334624),(1088,77078356097835547904188481),(1089,3383655),(1090,139104194724048),(1091,4685936901222000156713),(1093,5152323844186031364923433679986828),(1094,292766964349321224),(1095,62871669679760696973426833),(1096,14905446628856040898589),(1098,9408974452871380934695),(1099,16711491709),(1100,30239321538591),(1101,138552692867125),(1102,127558517137613),(1103,1396185707835744294),(1105,2150098845719447346883892655210500),(1107,1441187617906696221),(1108,69824827367455),(1109,1441221704109391903),(1110,1720444883154198590),(1111,468427692929761288),(1112,3837359668177857462280),(1113,140204713033950),(1114,23623114829),(1117,1540300898059345987),(1118,292764214899236872),(1119,1139514621251829917),(1120,123625283092460845251313668),(1122,16711491636),(1124,14905446628856175190060),(1125,15839584420),(1126,572010482681298975),(1127,436900845264027708),(1128,16711491669),(1129,1860056472005386327),(1130,139654889898110),(1131,136904768676053),(1134,279253416017051656),(1135,1121514519011033236),(1136,153935319212039),(1138,1071984268556165296),(1139,1044959372659425413),(1140,14943123743886230568966),(1141,9408979019151762096290),(1143,1017933926738911410),(1144,507587455961990950708201242668),(1145,32947139699609123953328172),(1146,3547447),(1150,10000212009),(1153,972895731307806868),(1154,2629913),(1155,139103792021668),(1156,468418346409443336),(1157,1121512867729408064),(1160,6509723665),(1161,53331682820104),(1163,19931496456),(1164,1396151622304055327),(1165,16778936483),(1166,140204713033918),(1167,1121523865598214356),(1169,100066162040855),(1174,1441220604597764125),(1175,138551350526005),(1180,129757943038001),(1181,9408979000460064317536),(1183,1148548761762881695),(1184,139652204838965),(1185,116560446799925),(1186,117661971955765),(1188,1441187618913329169),(1191,9371765713852779126825),(1192,1333122667527872550),(1193,819740899793092629),(1197,9150553435095270719608),(1199,314470321470415540720478142508),(1201,1013431976446255264),(1203,1013428677844263072),(1204,8597155632980245651604),(1207,76471568700152851159310493),(1208,1013431976379195542),(1209,16913170553),(1210,16980590780),(1211,1008906928287907892),(1214,15503769766),(1215,12101532540045590077457),(1217,10920940901734180749329),(1219,227056064118871),(1220,1148539963522252962),(1221,9298194926832661831741),(1222,138004548583588),(1223,9408839372378203242655),(1224,193520556793887),(1225,8191322758108935544991),(1226,140204712640687),(1230,69825498669118),(1231,170428463505427),(1232,10920940922624901677063),(1233,193522570109019),(1234,1148557007630352543),(1235,869299739899117598),(1238,9150589481488032718968),(1239,1139547607807819828),(1242,32038674262801896899411984),(1243,468418346409426952),(1244,18790817814),(1247,572008834085142588),(1248,9150553421901131186296),(1249,210015244132399),(1250,218257487446025),(1252,1144053407868239900),(1255,1148557008100057247),(1258,1612345848115683335),(1259,7674638256168252850309),(1262,9298163434072474353694),(1263,1148545463832150192),(1264,1333122667058085924),(1265,210015244607582),(1267,140203236507838),(1268,9408974489713611079710),(1269,1720568580225638479),(1270,1441221708136063035),(1271,207993875794555024665588318212),(1272,108312969494662),(1273,18790817812),(1274,1441220604597854239),(1275,1477237858892283921),(1276,10920940888539839766533),(1277,1148555359436914878),(1280,8120721449),(1281,7932955736241568268447),(1283,76171550976138523995766814),(1284,170427993604127),(1285,9371914350785645805694),(1286,66527433597022),(1287,140204712624301),(1289,140203236442318),(1291,855784546460942375),(1294,23689609224),(1295,14905446628855839596585),(1297,981902380337037398),(1298,31434469665959508711882760),(1299,1148548762098712766),(1300,9150287690829337731133),(1303,999917329072046230),(1305,292768064666238984),(1307,1139547058992291960),(1308,227053312335894),(1311,1139540463667609764),(1312,869299194304913553),(1313,571987391796207624),(1314,8120508436),(1316,1396185709312221239),(1317,119861063303365),(1320,1477288986652753928),(1321,139103791710372),(1325,122408425186410819356295234),(1326,119688342092277903713206338),(1327,8228216247351033626654),(1328,2040024),(1330,1148531715977003167),(1334,16711950551),(1339,140204712763580),(1340,188023401275411),(1341,463924093771915295),(1343,140204511191199),(1344,207264854761527),(1346,170428664832031),(1348,572010483352567839),(1350,139102583545977),(1351,1842008535035191302),(1352,213312571277356),(1353,193520556818449),(1354,140204712779935),(1356,1585320400987488287),(1357,9408875428115404546150),(1358,140204712845519),(1359,130857722839121),(1360,136349106503689),(1362,15503909071),(1365,53332421566486),(1366,139103321989303),(1367,188022327394359),(1368,108307599753224),(1369,193522570109007),(1371,8523395679382683246727),(1372,14227628085),(1373,13208337187765825708079),(1374,46733807919133),(1377,18790662161),(1378,1013431976379195415),(1379,1463717712080592900),(1382,1062972121566273712),(1386,1116972980930379861),(1387,1148557008301646014),(1389,140202632143007),(1390,188023401275414),(1392,89464975227449398050234376),(1393,1315079681783144452),(1394,122113314174702019078856733),(1397,140204511650014),(1398,153937466695711),(1400,140202833731774),(1404,17114833084),(1405,139102516789276),(1407,2150158270771006118245676664365097),(1408,1008926177124515936),(1409,140201625632927),(1410,207263780880439),(1411,9335034403677772824780),(1413,1144031411796615196),(1415,140204712517791),(1416,1139527815927349276),(1417,1062963875161890992),(1419,116558701961237),(1421,25233924137),(1424,1648378493358686257),(1425,32039855016569794759639046),(1429,1396172513494884393),(1430,8707908154466382413956),(1434,15089914069593136472110),(1436,17114652870),(1438,116561924366485),(1439,1071984270166999111),(1441,20771337592410081520240230993746149422),(1443,1441221704109482013),(1444,2535563670948496279326200072478766),(1446,262463238002875734110222065670),(1449,15839584452),(1453,1148557007093506210),(1456,1071986468653228208),(1460,544992736429400119),(1461,1139547059462455416),(1462,1148522919883980959),(1463,59243416400319521383055493),(1466,139101375635620),(1468,1135013217291386932),(1470,139103321096220),(1471,819740897712709653),(1472,391848905400377364),(1475,136351656353846),(1476,7121298999747663904928),(1477,1116978477548609557),(1478,1144000075715485717),(1479,1008892084881104917),(1482,423386197285642262),(1483,1044962122311000230),(1484,3837386685926659776550),(1490,1008928926306238620),(1491,139103388901540),(1493,138553498271829),(1497,154485075001366),(1499,47832917008404),(1501,549700692145365843807275499662),(1504,170435509936150),(1505,130855843791021),(1506,6752310067929776644246),(1510,1441221704109383721),(1511,9408843892471176093750),(1514,1148557006153965730),(1515,140204712779966),(1517,77078356169938776976777336),(1521,571992890830938134),(1523,1013431976379195590),(1524,138555109081141),(1525,1116979577060253719),(1526,136904231796948),(1527,140201625657503),(1529,18790645777),(1530,17114652807),(1532,1130507972356915350),(1533,16711950549),(1536,515044718533180521813973803150),(1537,1134987379439861881),(1538,954843394345042041),(1539,1139528367697477686),(1540,1139528366354800704),(1541,4685909879623765975069),(1543,3837359668177185939464),(1544,1540300898462031959),(1550,16980435108),(1551,1148557007630540963),(1555,12101532543344930578500),(1556,13209345994635333984324),(1557,16980148387),(1558,77077507502623843809411206),(1559,126457864577158),(1560,1116972980930379901),(1561,1720444884026351671),(1562,1148541614467752086),(1564,1117009265619419268),(1565,954843394345042045),(1571,1134987379439861813),(1572,657599221734514775),(1574,138555109081173),(1576,292766964349476886),(1578,436896997912526856),(1579,986407080079646870),(1580,136904365940932)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14044018aa50309 0x22c0f1408f80ea 0x8fa014c3990052 0x90c01481930a6a) (w 0x1c742ce85650b16 0x3a4419810c8053 0x1d1417983130e22 0x3740158124821b)) (q (w 0x182a015c3a10156 0xacc015826902fa 0xd1c113824304aa 0xa42cc8537021a) (w 0x1c741f584691716 0x1a43a28095080a 0x23c003816900ea 0xddc05984c3055e))) (q (q (w 0x2542ba80b30986 0x2cc056828e800f 0x1e0038095080a 0x2b72014c0f10b8d) (w 0xf4c390402b84da 0x1c82047c0f309fa 0x23c2c081c91502 0x1a342e086a2811f)) (q (w 0x19841f3801e812b 0x40c0d88bc4803f 0x2b614180748157 0x37625c807108f9) (w 0x43607180ed0b69 0x1fc2092c57903f1 0x1e2a0b4c7e3028e 0x2a43ef41758aea)))) (q (q (q (w 0x14a42888a3e830b 0x7260de84c08363 0x144437f83e90c61 0x72439985290362) (w 0x22141558846847f 0x8fc1f4863103de 0x167c29486ff0392 0x1c3d185110e66)) (q (w 0x1ae43f841c98062 0x23443ea41c98392 0x72403a8461047f 0xb4437389448393) (w 0x72628881c90f1a 0xe1a01ec03d01e9 0x2be40d8851503de 0x6f428882b50062))) (q (q (w 0x31402f86268363 0x183c4d0809480bf 0x189a0f7c6490bd6 0x6c62a381b100d2) (w 0x14a426d84091289 0x14442c281b102fa 0x1614204843a8363 0x14440e4852909b6)) (q (w 0x1a448b80ae8393 0x99613287c28487 0x99423784cb0dd9 0x173c2f4864511c2) (w 0x5f405782430c1a 0x6c4168878d0392 0xc43f387b70fd2 0x1843e7814c8363))))) (q (q (q (q (w 0x21a4088810b116a 0x63c03a414d8bd2 0xc340e4c1b1031f 0x2a543bd87f084db) (w 0x20bc3208a850e12 0x288c130862510f6 0x11bc23584590256 0x1e340be81c904da)) (q (w 0x4ae0d880750516 0x4ac28b845116e9 0x1d2095c1b100ea 0x4ae09581b1047e) (w 0x6c61cc83a108e5 0x1d02095c12b0621 0x16fc3f641c9860a 0x986230812b047f))) (q (q (w 0x1c1a136c71d14ed 0x1c42147c7d70906 0x1d2157c7970eee 0xa4c03a42b1918a) (w 0x284c0a288e48527 0x5162828b390a86 0xb3e0788bc109e9 0x2c1413a836903d1)) (q (w 0x3c41678a2705e6 0x7a635588f50a86 0xcf417c822d0c35 0xc365e68b350672) (w 0xc3e22183bb1445 0x8ce03a82330fd9 0x1c32188c5750e0d 0xd1603a84ff0382)))) (q (q (q (w 0xc46388846f0621 0x2e44dc89d501e9 0x220c18886d90cfe 0x1c3435586a10bd6) (w 0x1c1413581c10b02 0x1c441a28075075e 0x1c4403a8a4505a2 0xc46141871305a2)) (q (w 0x5a645480f302d1 0x2f5c221852f160d 0xc941ee82eb10da 0xd1654680f302d2) (w 0xbac4368bd7061d 0x21f2187ca8d07ba 0xd8e3f885df04c2 0xd141b18325061d))) (q (q (w 0xd161ee8994861f 0x15fc11981c90fe1 0xb84173834502d2 0x5a6546830f056a) (w 0x62652280bf0311 0xad4135841102e6 0x72416f86f90fa2 0xad4141816900ea)) (q (w 0x7240e085d28393 0x109448d41c98506 0xd1456b837d05ce 0x161c1ee87c7123a) (w 0x5a417081c9153a 0xcc1ac41c98506 0x2f652280bd016e 0x43c0e180df142d)))))) (q (q (q (q (q (w 0xd642f5860f02fa 0x291458d80b70d56 0xccc12983db00d2 0x8ce0e080750afe) (w 0x21a450080970179 0x160435586a90bd6 0x1d42bf83330ba6 0x10440b981c10466)) (q (w 0x7240b48af904d6 0x301a05ec3110506 0x13220b4c78d01e6 0x144c43141c988de) (w 0x124424b83a68467 0x197c5368c308507 0xc3e4f88355120e 0xa0c0da836917cd))) (q (q (w 0x144c03a835706c2 0x29b43e5834f061e 0x2ab400386788507 0x1f2c1418c04861f) (w 0x2fec3a2428394da 0xd3c14186651892 0x14440bd83668507 0xa0c32785750e8a)) (q (w 0x241c601417b869e 0xa0e27d835513e2 0x1a14280889700e9 0xd3c14187450062) (w 0x27c427d89070cbe 0x241c623428386aa 0xd161aa89f10a22 0x19e45cc819f00e9)))) (q (q (q (w 0xdbc14182d1118a 0x1a1428888d70cca 0x197c61d83450062 0x27c41aa8511120e) (w 0x16e21a2cc390507 0x1c7400b87251346 0x9a445a82b505be 0xdb405b864910d2)) (q (w 0x6d452286ab0d52 0x1d460f86631636 0x9245d38a8d0d0a 0xd142b985770e92) (w 0x5ec34b82830f96 0xd5c4f8834f02f2 0x5e61a483550c7a 0x17dc0bdc65f1856))) (q (q (w 0x84c33c42498cbe 0x18f414680750c02 0x197c18786970692 0x92433180170aee) (w 0x197a141c65f08de 0xa2433c428d88de 0x12041b781cf01e2 0x198c0bc88df0cca)) (q (w 0xa0c34f81550492 0x5ec1cd839f074a 0x55632f830f0d2e 0x55406d871d0a29) (w 0x5e4141869f051a 0x5ec1cd83a5073e 0x144415340db8cbe 0x3cc34f846f0872))))) (q (q (q (q (w 0x5ec1cd839f074a 0x3cc34f8a610cbe 0xe7c1d2839b0cbe 0xfe403a415582f6) (w 0xd4421841cf948a 0xd540e7424986a6 0x199432f874b0f96 0xcc419741cf82aa)) (q (w 0x297433182eb0a16 0x92406f810f138a 0x17ac43484b908ee 0x203c35586a907c6) (w 0xd241aa863d0b02 0x118434b874b0f96 0x11bc00b80b901b6 0x197c0e781550cca))) (q (q (w 0x143a00bc17b06a6 0xe6c1cf801709f6 0x5e32f817b08c2 0x2ec35581ef0cc5) (w 0x291458d868515f2 0x2d4c0be842709f6 0x14a426c83cd00ea 0xd241aa863d0466)) (q (w 0x19943a587cb02f2 0x5c06d865102aa 0x6b413140178cbe 0x556009817a81b7) (w 0x133a0bdc3cb0ae1 0xe6433a41cf8e42 0x6be00481ae83df 0x23ca119c5190d25)))) (q (q (q (w 0x11fc1b542498a32 0x8e613b823884c7 0xefa13bc2770a65 0x166c318428385a2) (w 0xa9e28b8074851b 0x1d2120c24100e9 0x144c03a424b8496 0xcbe2848074861f)) (q (w 0x1d2145c28b00e9 0x8dc03a424d849a 0x1b60368074846f 0x1d2035c06b00e9) (w 0x6ac03a41a98352 0x62e0c580748357 0x1d20c8c19100e9 0x6f40db407583aa))) (q (q (w 0x6e60de81b8836f 0xa620cbc1bd032d 0x6f403741d5837a 0xa5e0de829680df) (w 0x2b520dec1bd0529 0xd5429484d30a22 0x197c00b864f02f2 0x28ba14ac573002f)) (q (w 0x14446184299895a 0x63c26b4345802e 0xd3e2bd80168693 0xd2200bc579002d) (w 0xd140bc8355069e 0x193c13388de86a3 0x7ec1a88197002e 0xa543e584d309ae))))))) (q (q (q (q (q (q (w 0x19941a2817906aa 0x65e10d81b682f3 0xd420dbc30f0691 0x7ee01886850a46) (w 0x1f2c0fd82d10cf1 0xa540bcc179069e 0x86e4e189b483f7 0x15c5228877021d)) (q (w 0x157202bc0690b76 0xc43ff4267861e 0x8dc0f142959012 0x125c11243458482) (w 0x1f5424d8706844b 0x14ac1b084da8693 0x20604081b8869f 0x71c0d080270a81))) (q (q (w 0x19c43048a7912a2 0x195c27b806906de 0x12845f58314804f 0x2b43cb41c788ee) (w 0xd4e20a8be886a3 0x10e04f80430135 0x239a04dc4e303a1 0x27e19784c70322)) (q (w 0x5e20e8c3d716c1 0x55c08c811b011a 0x2324137408d82a6 0x14fc2d14119845a) (w 0x13f43f941798606 0xd561e48b128607 0x208a1accacd0861 0x21f454e8b0108d6)))) (q (q (q (w 0x14ec27c878e86c7 0xd8c25185a70c2e 0xdae192887d0e6e 0x1fcc2a185a706c5) (w 0x2f21b1c87d06d6 0xd8c074878f07ba 0x1cdc198870b064a 0x76a05ec7fb10fa)) (q (w 0x14bc53b82e70762 0x2f43d241db8b0e 0x3c0aa40bd8aee 0x110421741558012) (w 0x562198c383145e 0x163c51781290096 0xc7c2aa84a701fe 0x5543898a0713ba))) (q (q (w 0xb6c134400d801a 0x77c50381930ad2 0x1c4a025c1550292 0x15dc224804b1132) (w 0x1e62025c805033e 0xc62025c04b0502 0x2254504412982aa 0xa0610885e1105e)) (q (w 0x1c4c4ee831f13cd 0x12c09487990502 0x13c42b0404b8fc2 0xd541ac41298a92) (w 0xcbc0d58b968503 0xc6638e859c85b7 0x2c008801503f5 0x4623284550017))))) (q (q (q (q (w 0x1e840038aad0f15 0x63c1468a52802b 0x5562ca8155061e 0xd66187818f09b5) (w 0x47e24c8487023d 0xd8e525852b06b1 0x10021b5c5050e55 0x7d62a189df03ea)) (q (w 0xdb640285230f31 0x2a1bbc45f0015 0x5942fc845312ce 0x21c04041658866) (w 0xde622983768103 0x2a1bec43312ce 0x2b21c3c453093e 0x2cd41cb439b8aee))) (q (q (w 0xe861878880873f 0x77a1d2c1db0015 0xe821d3c30f0c3e 0x15d44b987d909fa) (w 0x2a0ffc82303fe 0xebe57883a1894e 0x7ea1ddc0890015 0xefe0098009001e)) (q (w 0x15d44b98219088d 0x2d6c00541ff83fe 0x14b4596426d84da 0xb7413689728793) (w 0x7fc2bf85770882 0x25ca136c5750e5e 0xccc2ba826d002a 0x2da43c541ff83fe)))) (q (q (q (w 0x1f643ea84fd015a 0x7fe2bb81ff0aea 0x2a74238845d0015 0x24007801684db) (w 0x2a004c72f0026 0x15940fa854f07de 0x3e302849915d6 0x2a740ed85a70015)) (q (w 0x5e10c83a48027 0x76e4b983d303fd 0x6e202dc1a100b5 0x142c0f141ff843a) (w 0xb6166802c8433 0x372166c25511dd 0x17ec23340dd916a 0x4364fc810d020e))) (q (q (w 0x1e62024c04903fd 0x2fd40cb41ff93d2 0x163400541978592 0xe9624c8af10b5e) (w 0x2be4009854b05cd 0x163425189fa8027 0x65c21e852b0016 0x6321e5c543154a)) (q (w 0xbac3e386eb05e6 0x1e2c4b9800904da 0x160435586490aea 0x160435488690c5a) (w 0x139a1e6c5750fae 0x16044b988b30a76 0xbf43e243cf83b6 0x167c2c083cf14be)))))) (q (q (q (q (q (w 0x1f641e681db0aea 0xa3c40e43cd8aea 0x15d43ea87d9139e 0xf342c086a11052) (w 0xa3e2ba878b12e6 0x2a7a1e7c4771419 0x1c1c3668a99098a 0xca419588390a62)) (q (w 0x2417983230b52 0x1f5c1e7828e8647 0x48c005428f8aea 0x299412a82b314ee) (w 0xc943c482e716da 0x242c38adb0aee 0x1a8414786ad0e0e 0x15d41e687d50b02))) (q (q (w 0x11dc4c3425592e6 0x1f542c086a104aa 0x9562ba87d9079a 0x1f540c6826d0dd5) (w 0x1b0445982f30646 0x25cc2a18009081e 0x1f5c12a86a910d2 0x76c2c086ab0c92)) (q (w 0x6362ba878b0aea 0x9542ba83cb0fa9 0x15dc0ed818d04d6 0x1c1c1ea8972851f) (w 0x1a842bb828f0d5a 0x9542ba80090b02 0x124c175418d831a 0x242bb8973002e)))) (q (q (q (w 0xdac0054255831a 0x15d412a878a851f 0xbcc578844684ab 0x23d42ba81db1656) (w 0xace2ba87e10d56 0x1f643028577002d 0x15d400487e10566 0x15cc12a8581031a)) (q (w 0x13fc2ee87d88013 0x5e2ba81db0012 0x5c0cb86c112e5 0x76c00484ff0fb2) (w 0x181414740098aea 0x16443d040178a86 0x1aba004c5750012 0xaa451740ff81fe))) (q (q (w 0x7820c6c3690712 0x2aec44841db80ca 0x95622c800a83c3 0xa42147c46b153a) (w 0xa3c004429186ca 0xace1b283a68553 0xbc216ec40905b9 0x7ec296838105d2)) (q (w 0x3fc1f6893f04ce 0x93416e800b0a92 0xd3c1ab89f70daa 0x63c18783a706ca) (w 0x23d432d8a850e26 0x1e642c086ab0d52 0x15dc00483f70b8a 0x13421842dd8552))))) (q (q (q (q (w 0xc3c03a41d383a6 0x1340228075831e 0xb72022c37b0862 0xaa441e404d8ae6) (w 0x352026c04d0553 0x1343d740d58322 0x15cc1df8009051e 0x862026c577055a)) (q (w 0xb2426380010356 0x1342bb8191877e 0x1361cd800907ee 0x163c1a2830f0251) (w 0xfdc08f85490b56 0x3a094c3bf0866 0x13409483bf065e 0x11c4c9400f8012))) (q (q (w 0x15fc0ea800e808f 0x4a62bf81d4809b 0x17fc02d8ae31341 0xd7c32686530b6a) (w 0x63405181b5004a 0xf8c2f5860f021e 0x201452284d10d56 0x1f3403481c11636)) (q (w 0xfdc2028503051e 0x15dc026800f0012 0x844006804a809b 0x1aac2f58009080a) (w 0x3c2cf86b71636 0x1adc5bc83bf009a 0x15cc1df8577009a 0xd5c0da400d8552)))) (q (q (q (w 0x3c2bb83a31206 0xda421983f7090e 0xefc004800d17ce 0x2c1b18008801b) (w 0x15dc00684a90946 0x21a4316800c801f 0x3c28185810d52 0x136236800a8097)) (q (w 0x13437782c70311 0x1e3c10987a5017a 0x12a4004810f01d2 0x1c2c3dd87f50946) (w 0x1aac2f58069095a 0x12c00785030b02 0x362bb800d0932 0x56c03c83bb0139))) (q (q (w 0x3c1f6800a801f 0x5ca007c24d00f2 0x2a025c51b10c2 0x53c255813d109a) (w 0xbb419380870b4a 0x11740ad8101117e 0x12ac5dd405b877e 0x4041f68089018e)) (q (w 0xe5a03cc3bf02b6 0x21e23d83e3061a 0x2764af84b110e5 0x2c05ec11b07b1) (w 0xb9422e84711712 0x3a09ec3bf02ba 0x1b4c029800f82b6 0x216a0a7cbf30222)))))))) (q (q (q (q (q (q (q (w 0x63624283e10a7a 0x6ae34386910785 0x1432108c89d0015 0x211440942198412) (w 0xf8424284bb0cf6 0x7be0f7869e8553 0xb263bd814d0c8d 0x1612133c52904cd)) (q (w 0x15ec31c42dd854e 0x7be55281ee85d7 0x30b42b381d317f1 0xcac0808b030b5e) (w 0x17ac04a42ed8062 0x12b417640958c92 0x129402385a485db 0x11e1df815b07fa))) (q (q (w 0xc3619d890513e5 0xc6e0ae831b068d 0x43a0cdc19b0e21 0x303a191c9c50f9e) (w 0x1e5a193c6d31542 0x20d2197c007155a 0x172c5b5434781d2 0x92c187852906bf)) (q (w 0xd7403087bc8497 0x2fa412583b886bb 0x11b422d800a8497 0x2a841f2891286c7) (w 0x52c25b436b8da6 0xa3c5f440938126 0xb24147c8170297 0x1eb415f87c91012)))) (q (q (q (w 0xdee1dc86f50182 0xce425c88b509dd 0x21ec32386870536 0xafc2f185e90bd6) (w 0xcf417c821a8713 0x18a4320829b0672 0x17bc2f985f1108a 0x18407a80a70266)) (q (w 0xe2408581110072 0x30448882bf1816 0x1f244048411051e 0x1bd41bd83b90f5a) (w 0xe7a01cc7f90496 0x12f4559820507c6 0x227c45683390196 0x20bc42286470d0e))) (q (q (w 0xbfc2f085e90bd6 0x297443488b4814f 0xce446787cf0c8e 0x2052102c2ff0282) (w 0x53a10dc57b08de 0x20dc053871108ba 0x205406487c91012 0x2a7451b40a78af2)) (q (w 0x15e440a80a7102e 0x1fe43d6821b0fbe 0x82407081da814f 0x17ac19d810b0222) (w 0xaf406686870c92 0x2a2418284890b42 0x1c4403c8a3681c3 0x2054136881701c2))))) (q (q (q (q (w 0x1f7c064857906d6 0x1fe43d687c90436 0x92c01c80a70f2e 0xa5c08083168073) (w 0xe2438887ad02c2 0x1a1c40b88150b42 0x11dc2f5814b0af6 0xdac034825b0222)) (q (w 0x1fe401c87c91012 0xe637a83bf0182 0xe2053c8b50491 0x28742d040398436) (w 0x1e462b800a81c3 0xe601c83b88297 0x4dc0c1811500e5 0x5fc2f886270266))) (q (q (w 0x30408885e310f6 0xd540e8842880e7 0x8ec4ba8a370ace 0x4561df82e50a52) (w 0x4ce219825d0805 0x264c2b7804904fd 0xefc0f1404989d6 0x53e1df8312826f)) (q (w 0xca20b0c3bf117d 0xefc345417f877e 0x78e1df82e683a3 0x2622104c3bf131d) (w 0xefc3c4421b877e 0x9761df83748497 0xe8a147c3bf11d5 0xefc1904297877e)))) (q (q (q (w 0xaf61df83a88537 0x14e2141c3bf0505 0xefc5ea42e5877e 0x7361df81cc85cf) (w 0x7da171c3bf05c5 0xefc5b641f7877e 0x8ee1df823a8627 0x131218bc3bf0c2d)) (q (w 0xefc19f4321877e 0x77e1df81de8653 0x47211cc3bf0471 0xefc146411d877e) (w 0x9de1df8276851b 0x29920a2c3bf0289 0xefc046433d877e 0xcfe1df8554811b))) (q (q (w 0xe9a1a2c3bf0689 0xefc0fa436b877e 0x4e1df801283eb 0xe2159c3bf0565) (w 0x55a01ccbe90226 0xf8461341138092 0x19c049833486eb 0x44a049c23107ca)) (q (w 0x270c0e241138202 0x2414043419d833a 0xdee2be87d8810f 0xdda1c4c0e9060d) (w 0xc41bd4377892e 0xfe01f880486f7 0x1e821cdc28b1285 0x21c43d7439f8526)))))) (q (q (q (q (q (w 0xe9e19981bc8747 0xb741d4c43510e9 0x1c1a1dcc0390526 0x144401c41bf837e) (w 0xec45d281568777 0x156c0e883430446 0x8ec3e1813d0ac6 0x6fc42887e10652)) (q (w 0x12cc2be88d70062 0x67c034830701be 0x4f62bd88d706f6 0x32458b822f1135) (w 0x250a09ec8d7027a 0xeec46b813d0512 0x1dd209ec0390772 0x144446b81bf94da))) (q (q (w 0x4f601c813d03a3 0x1f0a111c74b0071 0x88c43a405b80b6 0x7343e1413d827a) (w 0x16341088562839b 0x217c122852d0aca 0x84628881df17de 0x97c38988950711)) (q (w 0x8442bd87e10746 0xee41118069039a 0x298209ec039027a 0x4f601c813d0752) (w 0x1f8a0e6c43505b9 0x9ac04287db0592 0x8143f142118afa 0x84406480c50fb6)))) (q (q (q (w 0x18e2108c26b010a 0x84415a87c30582 0x1dd40e6839b0423 0x4420e6ca6d039a) (w 0xf84034825b010e 0x1b32043c0691226 0x32458b870700b6 0x16c55c808680b7)) (q (w 0x1f0c15a8a8907ea 0x73419981bd1282 0x10443a5821102e6 0x1f84064808680b7) (w 0x16c46a857b0f9a 0x734208821102e6 0x16e3a581bf0e96 0x1294023824705c9))) (q (q (w 0x4f402d8038808f 0x964002838280b7 0x20d4239836701be 0x62c17982a109b6) (w 0x2a740ef89a50482 0xbf41a340c98a52 0x15f43c580c90e0e 0x4742a58161162e)) (q (w 0x12cc01887c30a52 0xbac14582a70e96 0xf8c03940c98e96 0x24c1ab851f06ea) (w 0x1964323868709b6 0x17a42f5817d0bae 0x140408886270bce 0x1ecc38386eb00d2))))) (q (q (q (q (w 0xad458b857d0fb2 0xc43e1852904da 0x5cc17685110e96 0xccc06481bd04d6) (w 0x16c3a582eb0822 0xe40e88039027a 0x9f404081568073 0x20c08d813680b7)) (q (w 0x275c07b87cb07b2 0x1ce1f68089018e 0xbbc40b846b17b5 0xcdc07887970726) (w 0x2065f480390fda 0x24e40a846f0725 0x326029800f1541 0x20437a857b0125))) (q (q (w 0x20601c88030ff2 0xdbc04080d30e21 0x1fe401c87ed1006 0x20601c87ed06a6) (w 0xf8c1cb8a8f04b5 0x304404a86768127 0xc5445880e50126 0x98c1b7848106e2)) (q (w 0xe4a049c0690a02 0xe440a808108c2 0xbe445140818af6 0xdbc28088b0812b) (w 0x2360a7808c81a7 0x19e03383e501a5 0xb8c2a48a0f051d 0xa841e440f796d6)))) (q (q (q (w 0xc407887908237 0x55e14487a6827b 0x20d417982210f8d 0xe4095830882c3) (w 0x60c02f418b8102 0x4ae09587ee80bf 0x73c2918289180d 0x4ac0d687e10062)) (q (w 0x6f61f188ae8307 0x190a0dfc523100d 0x1e7c3d74027804e 0x73606080810526) (w 0xa20e8c2930101 0x1e14240836f039a 0xc40e887a50f4e 0xa6040828b0316))) (q (q (w 0x11bc07881610dc9 0x3043cf41618316 0x1ebc3c287b102c2 0xe7c014828b03a2) (w 0x1b9c00a40298102 0x20415380290e52 0x207a014c57d0af6 0x15ec0b0c6ef08de)) (q (w 0xc43f980f1066e 0x292431b859310ae 0x1f5c04080290316 0x292431b859310ae) (w 0x1c320e6c18b0052 0xbcc17e87c71536 0x84623786f083a3 0x201c23581d105b2))))))) (q (q (q (q (q (q (w 0xc401c8805039e 0x7460c580f10102 0x88619b89c91031 0xa40c580f103a2) (w 0x1634478800a8447 0x16bc2a481e5101a 0x11fc2d8821b0f8e 0xbd417d847708f2)) (q (w 0x2145db85c705e6 0x88c0b0818b01e2 0x3c40e8833706de 0x58604080290316) (w 0x8860c580f10441 0x1b641798a950741 0x1bcc15b87d303ba 0x6942e0846f0316))) (q (q (w 0x3c419b836f107e 0x77623580290316 0x14c032800f0da9 0x28e40158272801f) (w 0x43c2f0882f1052 0x3e078845b001e 0x3c38984830835 0x8840ee881f0dee)) (q (w 0x2140b080c50176 0x7340e8833706de 0xa40c580f10102 0x2041538039123e) (w 0xa654a81c8801f 0x1e42007c57b001d 0x1e3c040803105de 0x152412a402b8316)))) (q (q (q (w 0x2c4205dc46b1166 0x11dc5e78923172a 0xac3cd846b0176 0x62c007878b0f32) (w 0xcdc5be400f8af6 0xc401c86e7039e 0x62c0788081054e 0x3c25980811082)) (q (w 0x20415386e68057 0xa2c007802b0f16 0xd040c5400f8102 0x4f4209400f801e) (w 0x62c240800f0102 0x31612d800e8057 0x3143c5846f16fd 0x6b41b6802b0a46))) (q (q (w 0x120400780810062 0xdb2015c57b0316 0x2cc3c840c58af6 0x20401887f30f4e) (w 0x1e3c2308c068167 0x62c01c80b30a46 0x258c00540b3801e 0x10e422f8453070e)) (q (w 0x2ce05980c4827b 0x204018818b001e 0xae00783a70056 0x2ec5eb8a9b0d95) (w 0x31401882e708d6 0x1e9c403857d0fb2 0x3c04080310072 0x316259818b0056))))) (q (q (q (q (w 0xc41b6846b0305 0x2c5258c5882c3 0x2c2bd81608307 0x1c045f789a7094e) (w 0xac291879b14f6 0xe4040818b001e 0x62c06285230f0a 0x20401880b3001e)) (q (w 0x3c1d3800f0316 0x20401881570057 0x84406080868167 0x3c3df87ff0166) (w 0xc436280810062 0x57c09e40878102 0x55e5fd87f2818b 0x21e0408031010e))) (q (q (w 0x57e04082890055 0x11bc37280c104b5 0x62c240815f001e 0x5840af892e82c3) (w 0x7265fd87a482c3 0x586040816102be 0xd2c45d882b09ed 0x146c34489e2839b)) (q (w 0x140424081cd0126 0x1a8c1d586128127 0x17a432c864709ee 0x1a4484810f0bce) (w 0x1234245836f0a02 0x17c04a8a32839b 0x1a406082bf0f2a 0x11bc37386ee812b)))) (q (q (q (w 0x74604a80810a22 0x24c0e680e501de 0x62c007808702c2 0xc5407281d0839b) (w 0x1a41b781cd06e2 0x3c04381610126 0x222c2ad41cd8316 0x764123852d00ee)) (q (w 0x2040e6884080ef 0x3c04381610126 0x2fec3dd41cd8316 0x2fec3fa41d18102) (w 0x58404981d1039a 0x21c0c58081001e 0x16f414484ae810f 0xe4043802b0102))) (q (q (w 0x24c0e7803e82c3 0x204018803902c2 0xfe043800f0316 0xcdc07280ef0129) (w 0x62c0b0800f16fa 0x1ecc3ed80310fb2 0x21c01f87d70102 0x15f404380390b7a)) (q (w 0x5444608652807f 0x179c414865914f2 0x30402f81110bc2 0x17e1b7850100d2) (w 0x1c0c3d780290dc9 0x17c014c2890f62 0x2cc53d803f0056 0x21e040818b001e)))))) (q (q (q (q (q (w 0xd5c14485150f5d 0x4442f3865909ee 0x1a4015818b0102 0x3040144093801e) (w 0xfc04382b50126 0x2cc53d80810056 0xd8a014c18b001e 0x1b9419580879606)) (q (w 0xac0af87b10e06 0x3c049ca7b007e 0xac485805f0316 0x62c00780b30102) (w 0x3c04980b2812b 0xa404a82cb0316 0xa6040802b1216 0x20401582890f39))) (q (q (w 0xa414481c88127 0x204015890b0126 0x11ac36240298afa 0xcac58181f30016) (w 0xc401f88070056 0x11bc36240938102 0x3ac2418b950de2 0xc40c580930e1a)) (q (w 0x20401887d90102 0x17e15f805e8127 0x3c014803f1616 0xa204ac18b0126) (w 0x62c007809300be 0x1bdc54a8afa8053 0x7fc043405f8db2 0x9ac02f846f0e26)))) (q (q (q (w 0x2543f1405f8056 0xa402f4087807e 0x3c049857b14f6 0xe45f680870316) (w 0x26a014c4b30102 0x139427480df08ee 0x20a444189b9069a 0xcac32e86550bd6)) (q (w 0xd2c3e8870509ee 0x14041b78a7b0052 0xac007818b0126 0x55c3ec4029807e) (w 0x17e01480810062 0x21e3f18bfb0ff9 0xc540758bfb0e15 0x11ac05d893b08ee))) (q (q (w 0xdbc00780691082 0xa4043818b00be 0x24e040802b007e 0xfc043880b0b79) (w 0x1f5c040802b0072 0x2bb2014c0290126 0x1c1c015c0eb0d66 0xdbc00780930052)) (q (w 0x3e2be818b00be 0xa6389884b0f31 0x53201cc5650305 0x3a01fc26b010a) (w 0x11dc39f400f8aee 0x1c84402405f9526 0x218400387a88103 0x146c0b98811101a))))) (q (q (q (q (w 0x5600a87e0810f 0x542049c37302a1 0x17a04ac107158e 0x343cd405f87ca) (w 0xf41c8409b8f1a 0x343f7403d821e 0xda44be40b39032 0xd5c0e181b50332)) (q (w 0x14a460e8b5302fa 0x1aac30780690a06 0x3438a40c19636 0x343d140eb8e12) (w 0x19402f41078f62 0x294a02fc6a910d2 0x14ec1334065861e 0x264445a809c82af))) (q (q (w 0x24a04ec8130912 0x185430e85c1138a 0x1aa432d84fd0c32 0x5a43cc40938b6e) (w 0x58624d811282bf 0x11e03c80470099 0x268c52d84b50c25 0x2a94093404d916a)) (q (w 0x49e235825480f3 0x280a00ac0150fad 0x36c0b941698536 0x36e06d87e88307) (w 0x168a043c0870fe9 0x1bb2011c53f0046 0x2baa0c5c6f9001a 0x5c1f4849d03ea)))) (q (q (q (w 0x1e841a087a2802f 0x73627088608393 0x4da09fc13f06ed 0xfb4063829b017a) (w 0x19b41bc40bd8112 0x7464658806839f 0x77602688910b71 0x76c61984e314a1)) (q (w 0x270c0eb889f036e 0x32c048899f0ada 0x23d4422865b04d2 0x1a8435482b50c92) (w 0x16dc09887410d56 0xbfc40687cd09fa 0x75e007818f0166 0x292c09b800f0599))) (q (q (w 0x455282db036e 0x1bda0dbc00f098e 0x201409881d701ae 0x1fbc40681b70b8a) (w 0x9ac0ea800f0166 0x11a098c3330afe 0x11e00781010382 0x13407a85fd030d)) (q (w 0x11c37b867f114e 0xc4436a810f0146 0x19242f5860f10d2 0x1aac354809700be) (w 0x2b42c08069148a 0x1e640e085c5100a 0x2cc40687cd0262 0x4c600787ef07ee))))))))) (q (q (q (q (q (q (q (q (w 0x2042db88d30d41 0x1c5c0af81c10822 0x61e00781310822 0x27c0c883fb0e99) (w 0x3c5fa8b39061e 0x14140f48b1a813f 0x284c59c83d1013e 0x12cc19982850102)) (q (w 0x61c40c81310822 0x6d445a8056830f 0x1aa42f58869015a 0x2041b785b70d56) (w 0x10140c3815f0382 0x3c09884110f9a 0x171428181b680af 0x291405c80928263))) (q (q (w 0x2b44e182b90cfe 0x22ac3918091100a 0x17ac42281c1060a 0x1a843cc85c90c92) (w 0x4c42c0805d0d56 0x1fbc05984630dee 0x1fec40687cd080a 0x2aba02ec00f00ae)) (q (w 0x18cc2c9853b167e 0x20426382710c6e 0xbfc208830f050a 0x202048c05d01e2) (w 0x1fec1878017050a 0x206402e841100ae 0x15fc13581d50122 0x2b40af40178666)))) (q (q (q (w 0x174208801700af 0x9404a4091801e 0x13dc522836f021e 0x196c35585eb00d2) (w 0x24404ac5810d52 0x57c0e080810b8a 0x101402e8411002e 0xab200bc00f0f9a)) (q (w 0xab43d7405d801e 0xdfa048c00f002e 0x23d41fb880d00be 0x1a84422819d033e) (w 0x1a457080af03ce 0x61e58d86ab0c1e 0x1c4c0c381650ff5 0x23d43d7819f083e))) (q (q (w 0x1bda0c3cb1b0d56 0x20343e6860106c6 0xdf42ea88528323 0x201455281910ff6) (w 0x2c6c35585eb030e 0x1fbc00b813100d2 0x1ebc5bc80910166 0x2902048c00f002e)) (q (w 0x2b0c36a83f30472 0xa4337814f0ff6 0x1aac35088190bd6 0xdb458d8001028a) (w 0x84c3cc80f1055a 0x24400b87af0822 0x78419d4017801e 0xa617f804d0ef6))))) (q (q (q (q (w 0x9ba048c40d04d1 0x18fc4178845039a 0x3c04840b38ef6 0x180c01d81a68123) (w 0x1794434804d04de 0xc0c27e8423105e 0x1d0431f86430c8e 0x9ac04282ff0672)) (q (w 0x27140a8403b801e 0x184433083690c9a 0x22d405f80b90862 0x13b40318c291346) (w 0x220c32d8869007e 0x1ddc35086a90e06 0xb4c3d387a50b02 0x101401d82170f52))) (q (q (w 0x1184135808507ee 0xad41b28357036e 0x24438e81e30406 0xd6418789070ada) (w 0xee007818f0a52 0xe3427283df02ad 0x220c32d843106d2 0x1a8435484ed1416)) (q (w 0x105c41085b701d6 0x1c7401d810703a2 0x24415a81e3046e 0xd642b6835706ca) (w 0x14a418781b7120e 0x341fb818f01e6 0x2b201dc017001e 0x1ac03a403f801e)))) (q (q (q (w 0x18e00782370352 0x271408b801b0079 0x268c1cb86610bda 0x25c3a082f9116a) (w 0x21a432d86ab0bd6 0x7ec05087850d52 0x220c32d8c2900c6 0x17c35086a90d8e)) (q (w 0x1b8c3c785cd0b6e 0xfc04287910136 0x24415a871d03c6 0x15b41ab836508de) (w 0xc3c0db890706b2 0x63c07984610a52 0xec0c1800f07ee 0x2c3c3f8401b802e))) (q (q (w 0x302454280290e12 0x192447a888310d2 0x1a84354871d03c6 0x16dc04886ed0d56) (w 0x2042b6846f09fa 0x307448387e506b2 0x63c2308529061e 0x3cc00d87b701b6)) (q (w 0x6c02b800f002e 0x116403c401b801e 0xee19981d48053 0x13a201ec26b0afe) (w 0x66409387dd06d2 0x94c1fb817702d2 0x140c2c086a11106 0x13b40584057801e)))))) (q (q (q (q (q (w 0x3640fd83f70816 0x4a2035c00f01a2 0x1804378407984d6 0x10640be80af0ffe) (w 0x11bc4ba820f0aca 0x183c50080790e3a 0x14a428185810d56 0x4344dc4079801e)) (q (w 0x183c2f58a01148a 0x3c28185810d56 0x1e603c8807033e 0x2dc00b80570621) (w 0x206007801b148a 0x229c44888010e81 0x1aa44348a01009a 0x16043558649179a))) (q (q (w 0x204108409b8a06 0xccc04b809b03aa 0x60c28185810afe 0x6c00680c100f2) (w 0x140c06740ad802e 0x291405b80568163 0x1e143d380b10e06 0x15e00680c100f2)) (q (w 0x84c2af83ed0d8d 0x10640c981370a9a 0x83c2b2812700be 0x8ec38e82ab12ea) (w 0x17e007852907ee 0x1e402f80ad00ad 0x140c2c0800d0182 0x62a02bc0170036)))) (q (q (q (w 0x9a415a82df0312 0x94c0408a45016e 0xcc3cd8807020e 0x1e40c1805f00ae) (w 0x5c07984050182 0x140c2c08a01001a 0x1062019c00f0036 0x1c744ba820f0aca)) (q (w 0x2bc0be803d0f4a 0x140c2c086ab0c1e 0x24a01ec00f0a52 0x1bbc33f88a7168e) (w 0x291408780a308de 0x19245008069080a 0x140c2c086ab0bd6 0x3043f9800d0ffa))) (q (q (w 0xf43c7897708c2 0x3043fe87f30046 0x2114019808708c2 0x6c28185810d42) (w 0x3c00b80f3001a 0x1edc3008506801b 0x26c283402381e6 0x84c39e403381e6)) (q (w 0x6c011815f0066 0x3400b840501b6 0xcf423a4023801e 0xc9409389b905c6) (w 0x17ac01187f115f2 0x3400d8b1b0d56 0x6e007801701e6 0x1f92011c26b03a9))))) (q (q (q (q (w 0x3cc006801b04c2 0x3c158400d802e 0x343a58814802f 0x22d419186608037) (w 0x21142f28869115a 0x190c32380b9017e 0xad419c82c90c7e 0x63423780910dea)) (q (w 0xd6448388030ada 0xbfc294830f036e 0x2140c788090f5a 0x4c40b800f007e) (w 0x3c01f80170f2e 0xf606c884e8067 0xab400680330035 0x11843fc4033801e))) (q (q (w 0x3400b803300af 0x8e01180338036 0x2d3202fc46f0035 0x38412d853f01ce) (w 0x122418280cd119e 0x1a43e488090e22 0x4c40b87ad0066 0x17c37a80291006)) (q (w 0x1e6007801b001a 0x6e40b6823d0131 0x44c0248c2f00de 0x26b403d87dd01fe) (w 0x5a414d846b024e 0x5dc0ca895b00f2 0x12cc01983f704d2 0x1e5c129801b0052)))) (q (q (q (w 0x3c02f800d0046 0x268c45a81dc8093 0x191c34381ab033a 0x17a42f588450b9e) (w 0x1e628085e10bce 0x85409383550fb9 0x78c544871102d2 0x2dc0bb8049056a)) (q (w 0x17c37a80790222 0x200c011879704a6 0x14a40098029102e 0x1f24404801b07ee) (w 0x343d6803300d2 0x6c0068057001e 0x270438840238e96 0x67c0bd8a430862))) (q (q (w 0x84c2a687970abe 0x107420c8193026e 0x200c093856506aa 0x205c1558319041e) (w 0x14a400980290476 0x3c034871d07ee 0x12600782128053 0xcc00d800d0051)) (q (w 0x3c01184c30046 0x3c12883508037 0x8c60e88028047 0x1fb402b800f031e) (w 0x8e00688150036 0x2be41af82d70689 0x20540078529061e 0x343d68023102e))))))) (q (q (q (q (q (q (w 0x2d3440089be8047 0x229c5e6811111d2 0x12e434386490bd6 0x202424083710b06) (w 0xcb2014c0690f92 0x2be43cb81e30a46 0x1bd4014881701ee 0x6c3f6800f08de)) (q (w 0x8c00687ad102a 0x8e006881500ae 0x106412d80b712d1 0x205c2b285670902) (w 0x2be418c820f06be 0x1fe438e85290476 0x10fc02e800f065e 0x20543f68023065e))) (q (q (w 0xac4006c01b001a 0xb441b64023801e 0x6c006812b0062 0x49a019c00f0046) (w 0x2be405d811d07ae 0xaaa02bc5290a22 0x158a02fc00f05ae 0x34c36383df0642)) (q (w 0x19e034852300ce 0x120403387eb0f21 0x1fcc291878e80cf 0x130c4d7805f00ce) (w 0xc4294851105a2 0x4ac011800f17f6 0x8e019800d0036 0x15c168894f100d)))) (q (q (q (w 0x8c0078031002e 0x6c006812b0066 0x6e00784c2801b 0x32011c2c7110d) (w 0x3c2ed40338ae6 0x19e12b812080af 0x1ee007819511cd 0x7ec1b2806d16dd)) (q (w 0x56c03b813700c6 0x63c06b82e905aa 0x10da031c00f061e 0x3c01e406d8ada) (w 0x27bc01287c0807b 0x1b4c55083e517e6 0x1014074871100c6 0x1bd42cf826b010a))) (q (q (w 0xcc0db8803034a 0x2743884077801e 0xb1403188690d7e 0x504550863711ea) (w 0x1dc087830b1086 0x200c404826b010a 0xbfc006859f036e 0x2d2203bc0330dea)) (q (w 0x2064568339116a 0x21143238687041a 0x17a42f5882f1106 0x21403b85e10bce) (w 0xaa417f880904d6 0xcc00681b71006 0x8ac2e8807e80ef 0x32c4f686210042))))) (q (q (q (q (w 0x2182010c6490bb2 0x197435f838f09be 0x2fcc4f780250042 0x18c3698aa107ca) (w 0x101407480ed0e22 0x167c404826b010a 0x340db88030552 0x3c03b80330dea)) (q (w 0xe2c031819a8043 0x167c0db80331542 0x18c010810e80c7 0x8601986f500ee) (w 0x191c34381790101 0x17842f485eb108a 0x2fc10240638552 0x18c01082c70592))) (q (q (w 0x2024135808505fe 0x1fe400681b71006 0xab43d640218066 0x3c019802100ef) (w 0x1c44204836a8043 0xfdc06f80e90856 0x63c187834f02ce 0x1140e9407f801e)) (q (w 0x35403a80a10f96 0x14c02c8aa10006 0x1014087810b003a 0x6dc1fb826b010a) (w 0x1bd406b82d5068a 0x166007818f0066 0x264403881a31685 0x9ac04289191036)))) (q (q (q (w 0x11434f4081916a 0xba4159845b0f96 0x191c34380810e22 0x17842f485eb105e) (w 0xd1403f830b00b2 0x202437a80d705aa 0x59c0db880307ee 0xcc0c7830f069e)) (q (w 0x4d2022c00f001a 0xbcc464815903d6 0x19242fa8339125a 0xa940ac4059858e) (w 0x7942b6831304d2 0x165c292852709aa 0x16434386b5116a 0x13ac1b5869500d6))) (q (q (w 0x3b4218871111d2 0x165406f80e301d2 0xfdc404826b010a 0xc3c1a78167036e) (w 0xb1c0968333031e 0x3c0068033008a 0x1ae437891880b3 0x1f2c0dd869b0701)) (q (w 0xacc4e0843100a2 0x16540cc806b0e22 0x59c0db83f704d6 0xcc0c7830f069e) (w 0x34163812d0666 0x93403a4051801e 0x14e00780531542 0x1440298059021d)))))) (q (q (q (q (q (w 0x8ca028c033008a 0xce445a82f505f6 0x1ac432386870b2e 0x178c2f485eb0416) (w 0x3402282c700a2 0x1fe4010881700ee 0x2f8a010c00f0066 0xc3c1a78225158a)) (q (w 0x1743d682c7031e 0x8423186f5001a 0x11600780330fda 0x1f2c61781f70701) (w 0x205c1d2848717ce 0xd3c0db8225008a 0xf41fb818f061e 0xcc3f680210866))) (q (q (w 0x1840014021801e 0xc745c080a506e2 0x3c13580850906 0x1c44064877c8007) (w 0x101437a845b0006 0x21ca001c7f901e2 0x14c08781bd0416 0x2145cc81990346)) (q (w 0x2aac185880904d6 0x1161b780f10aa6 0x1ac402a81ed0b2d 0x1a0c343867d0c92) (w 0x42c1c580b9097a 0x9ac042810f003a 0x7616380f10616 0x1ac434380a70b2d)))) (q (q (q (w 0x742f185eb0416 0xdbc00182c7008a 0x9ac042809f1006 0x205c19984111012) (w 0x342a98aab0e2e 0xcc3fc802101e2 0xe007803300ee 0xbf440b83af0e21)) (q (w 0x50200ec2f305fe 0x3407884631452 0x63c1a7801d0042 0x3c0198003061e) (w 0xe007803300ee 0x25c200ecaa506c5 0x432010c433027e 0x18c46e81110c5e))) (q (q (w 0x9ac042819f0a02 0x11600782ff00d2 0x146001826b0075 0x1b4c127846d0d01) (w 0x9432d81fb12fe 0x4344f7860d0032 0x1fe41358085080a 0xba4280819f08c6)) (q (w 0x3c07686f508b6 0x79c4d1816e8033 0x1a1c0e288b504de 0x179c2f5882f0b9e) (w 0xaa412181110bc2 0x67c034826b010a 0x1c4440480190a02 0x118c3fc819f119a))))) (q (q (q (q (w 0x270404640198dea 0x2241f680c713ae 0x93c2368363135a 0x641de8ac30da6) (w 0x1fe4466871102ba 0x660cf86f508c6 0x1c4407483bd021d 0x1a400c8817067e)) (q (w 0x7440140198dea 0xc02887ad0032 0x2b9200cc0330dea 0x21431f85e111d2) (w 0x154407680e304d6 0x140406f829906d2 0x165c45a8a90803b 0x82c358868701f2))) (q (q (w 0x43c46e85e30bd6 0x22f440b8711003a 0x1a440482c70046 0x1dac306401d833e) (w 0x44433f810d0f9e 0x67c034826b010a 0x8d2012c00f0a02 0x1340f383e50c46)) (q (w 0x67405781c5097a 0x17ac42285cf0d0e 0x9ac04285e10bce 0x136280819f00d2) (w 0x1a40268025021d 0x292c2b281b2804b 0x217c0ef84a70016 0x2e007831f17de)))) (q (q (q (w 0x1c440748bb30ba9 0x1eb401288170016 0x1a4404800d003a 0xc019819f0032) (w 0x163425185b28017 0x760f78543032e 0x10c414b806703f5 0x1ec25289c1156e)) (q (w 0x131c1fb850503de 0x200c13582af001e 0x9601987ed0016 0x200c012801d102d) (w 0x1fb4001826b0016 0xdcc020400b8066 0x119c2fd85b500fa 0x17a408480b9017e))) (q (q (w 0x107c31a86370b9e 0x4cc38886d301d2 0x1a4135808502ca 0x1eb40078501033e) (w 0xd0c0ea401d8046 0x173c057817d0702 0x2bc417982750c6a 0x3c0cf826b039e)) (q (w 0x47c06f89c1020a 0x7440b8c35090e 0xc135800d09ba 0x10cc01e801907ee) (w 0xcc3f6800b0ff2 0x200c21684028033 0x2c3fc84330032 0x2e01987ed07ee)))))))) (q (q (q (q (q (w 0x6640b814503a9 0x1ed42f0853b0765 0x7617f80f1021e 0x100a011c4630ff1) (w 0x178441782cf0a8a 0x141439a87f9098e 0x2c00185231006 0x9dc52040258066)) (q (w 0x9456186d307e6 0x53c39a87f901e2 0x1eb4000884b0e22 0x148c4018505003a) (w 0xcc00180690016 0x1cd43fc845f001e 0x9ac00c80330016 0x2c29188030822))) (q (q (w 0x7ea000c0330006 0x8401e80fb0206 0x94c07e40038866 0x41a8400b801e) (w 0x1b4a00cc00f0066 0x2a24388804707ea 0x1fe400c8269056a 0xcc3cb82530006)) (q (w 0x7600780d70002 0x1b4c4c181710c19 0x5f42ef8711008e 0x6428086f5003a) (w 0xc3fc81c11006 0x3c01980010f2e 0x2f0c1408556803b 0x6e40b4852d048e)))) (q (q (q (w 0x8600782530382 0x87c2b084cd0abd 0x1a6c11e816904d2 0x22bc1ef802103b2) (w 0x3d406f803706e6 0x1c4436980b70172 0xfd4088867f1372 0x4b416380791512)) (q (w 0x20242ca859f003a 0x140403482530f92 0xfdc0e088030032 0x1fb400187f90666) (w 0x3401980010f2e 0x22c0d7401d801e 0x861b1814307da 0x2d410e813910cd))) (q (q (w 0x256c3e5806f04fe 0x1b4c19080830042 0x4dc15a854b07ea 0x1fe400c82d504d2) (w 0x94c016817f0006 0x4019879701ae 0x2bfc01a4021801e 0x22d44c8807113ea)) (q (w 0x18342e788690c8a 0x256c13f81990386 0x2024010817d032a 0x6428080690f92) (w 0xc3fc81c11006 0x94c016817f001a 0x4019879701ae 0xf944574021801e))))) (q (q (q (q (w 0x11c14c86d306d2 0x1a401087110202 0x70440180190a02 0x43cb80030ff2) (w 0x1d8a010c00f0066 0x28bc23b825b040e 0x5fc178804f053a 0x40c01b833304a6)) (q (w 0x72c34f4025801e 0xf7c1f683f1115e 0x9412381fd0086 0x1a43e488090206) (w 0x961fa86d30dea 0x8a401ac68701b9 0x26e462885eb0416 0xbc413f829d01be))) (q (q (w 0xccc129859502fe 0xe646004037801e 0x10c419884eb185e 0x9fc17988cf08ee) (w 0x16ba020c00f04a6 0xf41b28421131a 0x91c020895b04f6 0x940dc80370a5a)) (q (w 0x1f2440485950d36 0xfdc0e088030a02 0x1bd416383f50da6 0x5ac3fc8019001a) (w 0x1e5c00180210292 0x3c19980010066 0xc0417b8034804b 0x44451985eb0416)))) (q (q (q (w 0x941344035858e 0x1bd401a80b704a6 0x1e5c00187f90042 0x1f2400c80690002) (w 0x3c00680331012 0x26440388248804b 0x1ac44348597116a 0x6640e186070c1a)) (q (w 0x1eac0bf895b04fe 0x940be8193032a 0x140403482530f92 0xb1c0e088030032) (w 0x1fe400680210dea 0xcc00087970006 0x1b5c1c14025801e 0x4041958299009e))) (q (q (w 0x94c0e0800d0b2a 0x401987970006 0x943884003801e 0x7440b80210006) (w 0x1e5c31580330fda 0xe00780010066 0xa6c05e823d00e5 0x35c016805706c6)) (q (w 0x14ec37a80df02b6 0x1cc40148315064e 0x1c4428082530902 0x704401836f063a) (w 0x1a400180010f2e 0x7600780330032 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644743223),(1,16644743254),(3,139103321989175),(4,17114497145),(5,855784546259689607),(6,1745020),(7,53),(8,16980385998),(9,140204712845364),(10,954831297166606400),(11,2039848),(12,16644743208),(13,2040001),(14,1117009814099861569),(15,446468079780823724670510323153420084068368),(17,1117009816113315936),(19,794788941092945255379446923305),(21,47833453764639),(22,801735851965055028),(23,14228693133),(24,2040039),(25,1745017),(28,1130540410299130062),(29,136351656189993),(31,1499176),(34,314474552821523214704807698473),(36,1581239),(37,1720444883825246273),(45,4665503911648055598564895873966121),(47,2072763),(50,139100838723624),(54,127555362725940),(60,46691709480439255545211382885062516744),(66,1491011),(71,1139528361589792823),(73,20106723626705877624966715837033627652),(74,36573843430028460134252585),(75,207266465456159),(77,38387859362265205186043933),(84,138552693170260),(85,7932924208295196221575),(89,38387269052926455211065399),(98,1121520016568869021),(101,1441221704109449264),(107,117108525670452),(134,6003850754158371204284777993789461),(138,76473708648581585203077240),(140,1000349247404609903721594560550),(141,8560244110090868916356),(146,116556622135398),(149,136903559970902),(151,123627313031446087346757661),(155,12483674284),(157,4686017987456105152567),(158,1121520016568877215),(163,16979255381),(165,534855084261184393301579710609),(166,129661980104098592458203156),(170,1139525068825985064),(176,569520428081583985585034616873),(180,7932924208294994952351),(185,7181353014),(186,116560447348790),(187,1139508573870653492),(192,37782769078483210838540293),(194,138555109834836),(198,572013784035090494),(199,11073388584),(201,11611185204),(202,11074052148),(214,8322211925),(216,123159531085980),(222,468427692728434696),(223,9371981886633818906665),(224,15503646772),(227,631424381738399249070123696136),(228,117661972824128),(234,136352328237097),(239,140202162356383),(248,7821959967042527748137),(252,116556286443604),(253,9798992004),(260,1148539962448511135),(261,154489772843053),(268,4095636594410358448172),(269,140202632265900),(285,16980123825),(287,136353804877910),(289,463901000940683284),(292,4021795574921199894572),(293,1139548157161881652),(297,12282388532),(302,9408839380623667994676),(304,139103322161238),(305,468427693399597064),(306,1139547609150824500),(308,846774597487591476),(316,136353669947512),(320,71334556403085101264928918),(321,77078356174452272812998708),(323,127007821660224),(326,9335097450773685444660),(328,1130522268021194885),(330,8053940326),(333,105015642783903),(335,1148555357825917087),(337,16644735101),(340,69825901371471),(344,16710533160),(349,15089999660526313381934),(350,9408623198495705374772),(356,314468810091672001110721617940),(360,16711606324),(367,139100905775156),(368,139100905906228),(372,968361341596360756),(389,562985691509088278),(390,292768063861104660),(391,1908776),(393,140200551743647),(394,423386198426435592),(395,140202632208556),(397,7121289985950601175197),(398,436896997308620808),(414,140201625485471),(420,8302039252440206442526),(428,129755525840936),(430,5704491013),(435,116561924366468),(449,126457663250566),(450,136353804877944),(457,1139547059529613432),(458,138555109834872),(459,15053020595190753755202),(462,1148555359033942175),(471,1148541613729366175),(475,138550679609398),(480,1612345848116158543),(482,11806479192864413949969),(489,16980435156),(499,262472305868950137102397882384),(506,436884902009708561),(513,1117016416941883512),(539,127558516842548),(546,16643711061),(547,139103322095700),(549,138552828133500),(550,6653432568694733706463067963981828),(551,8301967182756440096913),(555,549710364954037386146134409224),(563,732948758678933967724783665156),(583,572004986129735688),(586,9150598493085333971064),(595,140202430939295),(609,16711688244),(635,1477237308465381417),(654,1720444884026400827),(656,3837215535395447840806),(657,56630687752233),(726,1139527266910634036),(736,1823994134176776196),(737,1842008532686258180),(743,3481897),(751,69825498456095),(756,3514649),(757,3547417),(767,3350821),(768,314473343895676561434767335453),(775,3547433),(777,14942340130748496445506),(778,1783483730447679532),(783,127556503576628),(789,1116993320955412532),(804,3547457),(812,3481929),(813,3514697),(816,14610298737421724516418),(819,959367336615452819),(846,1842126184927215671),(847,1117012568181407864),(854,1860034479222349855),(856,3416445),(884,572008833883758614),(909,38387453524891682856165417),(910,139101174472756),(911,572017630178148407),(920,572017632728588375),(925,116561118470208),(928,544992733879058492),(933,16711868629),(945,436900845264011312),(955,69825498374175),(960,116560447381558),(961,138552828133461),(970,292766964349476884),(988,46733807747080),(992,468427692929744904),(993,139104932757692),(997,1116972980930379896),(999,1787965339640979460),(1019,1842020080779714564),(1024,14905541226988472623148),(1041,123159530381408),(1044,3383639),(1047,3383607),(1057,1396185707835744278),(1058,3383679),(1060,572010484828979255),(1061,69824827285535),(1064,130306355986516),(1068,53332421566534),(1074,53332622893126),(1076,3514721),(1077,7896071240446439505981),(1084,1333122667527872548),(1089,3383655),(1094,292766964349321224),(1095,62871669679760696973426833),(1098,9408974452871380934695),(1107,1441187617906696221),(1114,23623114829),(1118,292764214899236872),(1134,279253416017051656),(1150,10000212009),(1155,139103792021668),(1156,468418346409443336),(1180,129757943038001),(1188,1441187618913329169),(1192,1333122667527872550),(1193,819740899793092629),(1207,76471568700152851159310493),(1209,16913170553),(1210,16980590780),(1221,9298194926832661831741),(1222,138004548583588),(1230,69825498669118),(1233,193522570109019),(1239,1139547607807819828),(1243,468418346409426952),(1247,572008834085142588),(1249,210015244132399),(1262,9298163434072474353694),(1264,1333122667058085924),(1269,1720568580225638479),(1273,18790817812),(1281,7932955736241568268447),(1295,14905446628855839596585),(1297,981902380337037398),(1298,31434469665959508711882760),(1305,292768064666238984),(1314,8120508436),(1325,122408425186410819356295234),(1327,8228216247351033626654),(1328,2040024),(1334,16711950551),(1341,463924093771915295),(1343,140204511191199),(1365,53332421566486),(1368,108307599753224),(1369,193522570109007),(1374,46733807919133),(1389,140202632143007),(1394,122113314174702019078856733),(1421,25233924137),(1424,1648378493358686257),(1425,32039855016569794759639046),(1438,116561924366485),(1475,136351656353846),(1477,1116978477548609557),(1478,1144000075715485717),(1479,1008892084881104917),(1490,1008928926306238620),(1493,138553498271829),(1510,1441221704109383721),(1533,16711950549),(1536,515044718533180521813973803150),(1539,1139528367697477686),(1544,1540300898462031959),(1550,16980435108),(1559,126457864577158),(1561,1720444884026351671),(1574,138555109081173),(1578,436896997912526856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614025 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2c14f82910f95 0x116c33382bd0d3e 0x94c06b802d08da 0x401987970656) (w 0x9242cb400b801e 0x4bc2f1820b0d62 0x205c00586f5058e 0x1044259843f003a)) (q (w 0xe5c330831d0e22 0x1f241b781bd10b2 0x140400682631012 0x6403481c11006) (w 0x401987970006 0xcc011800b801e 0x86091869e803b 0x140411880270789))) (q (q (w 0x54c22780208047 0x165a010c49502c6 0x122c1f386b1075a 0xc5448485e3091a) (w 0x8409b4025821e 0x22420140218536 0x64c12382691802 0x94c22f888f0042)) (q (w 0xfcc00080330f2e 0x13da010c00f02c6 0x30441e0801f06b6 0x20a444186590b82) (w 0x17842f382f9143e 0x4445198795136e 0x3940778021016e 0x8c369802501be)))) (q (q (q (w 0x1c4400e86f5058e 0x20240068405091e 0x6428080690f92 0x704401800306de) (w 0x2c3fc80010f2e 0xb200ec00f0066 0xaa00fc00f01ae 0xd841d7402186de)) (q (w 0x1c441ce832b131a 0xc5c0c9852d0042 0x1a400e8817038e 0x200c001836f0032) (w 0x1fe400087970382 0x18ac00780330016 0x3c01980010f2e 0x11428d871a8003))) (q (q (w 0x1d2c00040038a02 0x6600b80008017 0x7a00eca610001 0x3c000851100da) (w 0xcf401c8a7e803f 0x422d801f057a 0xf7c3e0401f801e 0x187c12383570ac6)) (q (w 0x1d8a010c00f0a5a 0x11dc1f8852b1272 0xcf410d84a71446 0xfd436780210626) (w 0xccc288801f10d6 0xc43f38501001a 0x22f43f887090002 0x640cf80690006))))) (q (q (q (q (w 0x1f9c00e84390fca 0xc4006800b0f1a 0x130c3d1401d8002 0x3c00e80010016) (w 0x7626187a68017 0x1c32012c4c30f09 0x148c3f9884b018a 0x400c88490062)) (q (w 0x862013c2ff0016 0x1ba418583c7045a 0x262c034871f111a 0x165407880270a46) (w 0x3400c80310016 0x62013c00105fe 0x1bc2014c00b0a46 0x22d400f861315ca))) (q (q (w 0x1ab432386870e1a 0x2aac2f085e90bd6 0x1fcc0348c55021e 0x6fc5fd8029052a) (w 0x401880850afe 0x2c07880270032 0x26fc0c08800804f 0x184c1cb87f70576)) (q (w 0x21640de83150a7e 0x1a424087310552 0x1b1a015c50106de 0x4f437181630046) (w 0x1c04015878f018a 0x1e4c0428405091e 0xc43c8836f00d2 0x2b6c01082088057)))) (q (q (q (w 0x219401184770d8e 0x29ec380801f0dc6 0xac3cd8bfb0f1e 0x1444034836f0a02) (w 0x2c042800d080a 0xc401387910032 0xa400e400b8002 0x3c00580010062)) (q (w 0x3c000800b004a 0x6007800105a2 0x44b9400b8546 0x660008278801b) (w 0xbfc15a80b30275 0x2cf200ec0090fc6 0x7400fc269076a 0x241c1ac87d90ada))) (q (q (w 0x15cc3f08851183a 0x3c187818f0002 0x75400081750aea 0x27ac590401d8666) (w 0x287c08c8c33033e 0x8634c804b0196 0x40c785ad0151 0x18043754023801e)) (q (w 0x17c0c981370636 0x1f6c38e85ad0476 0x243f187770e0e 0x2a400780230002) (w 0x2142ba80010f42 0x260008175003a 0x764d1869d072d 0x241c1ac856d003d)))))) (q (q (q (q (q (w 0x6440a852905be 0x3c000818f061e 0x211432380208033 0x296c2f085e9105e) (w 0x12e455988b5003a 0x2401d8018803b 0x2400083948033 0xe4c2208114803f)) (q (w 0x643d6801f0002 0x210a00cc0090966 0x32c4e186150f9e 0x18dc35e82c30572) (w 0xd740a682c90c8e 0x7e00087df1012 0x6b440a80130fd9 0x15e400780010fbe))) (q (q (w 0x43ef801f102e 0x63c1218802803f 0x42d683d302fa 0x7c3d68c4d001e) (w 0x1bd400087df1716 0x2404287970032 0xe0c17f84568013 0xd9c14180050fc6)) (q (w 0x6c41da8ba50faa 0x67c29180690ad6 0xac448384db0f42 0x17c132871d05be) (w 0x7e442887e10f86 0x14442bf80310966 0x43200cc00f0002 0x743dc86870c1e)))) (q (q (q (w 0x237407180ed1646 0x20340cf8501031a 0x267403481ad100a 0x7200fc00f05fe) (w 0x30c32386f310d2 0xb7c15a8a330672 0xc417f801f0f86 0x3c03481ad0002)) (q (w 0x136c5c68ab0803b 0x1f0c294826505be 0x3c28880011032 0x14841138200803f) (w 0x16bc37b82f304ba 0xd5c0178565157a 0x64c296861f086e 0x22f438989dd03be))) (q (q (w 0x4c40288950a02 0xc4034801d003e 0x6b409580010a22 0x6600780170032) (w 0x130c00c89af0f5d 0x1a45584019801e 0xb7c15884db12a6 0x1e643e1852904ca)) (q (w 0x21400080190f16 0x6600780090a22 0x158c2188005185d 0x237411380df0236) (w 0x15ac2d782f30a42 0x64c29684370aca 0x1f8c3838a5f03be 0x67c00187d5117a))))) (q (q (q (q (w 0x5c291850100d2 0x14442bf803103f2 0xe2bc800f0002 0x4004801b0e75) (w 0xe00480190006 0x6400180010f01 0x162bc812a8007 0x94a004c00f04d1)) (q (w 0x3c0c94019801e 0x7e0078194803b 0xb82010c00f05bd 0x3c1684023801e) (w 0x9e00782e8804b 0x119a014c00f0495 0x3c0bb402b801e 0xbe00781c0805b))) (q (q (w 0x992018c00f0519 0x3c0c74033801e 0xde0078154806b 0x208a007c00f0025) (w 0x2ac2009c0030002 0x1a401084db171e 0x14a400b87c30066 0x2eac28880010fae)) (q (w 0x1fe400080030fae 0xda009c0030026 0x43f0844707d2 0x441f480308067) (w 0xc6187803500ca 0x29b4018800d1029 0x29b4005400d8026 0x752005c00d0026)))) (q (q (q (w 0x4c005833314da 0x25cc04782608017 0x2c009800d8002 0x51c0f880328063) (w 0xce000844b04c2 0xcc000801704f1 0xd6009800b0062 0x42bc85230fa9)) (q (w 0xcc0008035024a 0x2e009800b0062 0xc00085750029 0x313200ac00b0ae6) (w 0x1f7c00587ad000e 0x4c5368001002a 0xc600081c8802b 0x5e00080170709))) (q (q (w 0x5c00d85230fd9 0x2c00a800d0062 0xa1c3d340178026 0x6c00387828037) (w 0x34000801703f2 0x1e009800b002a 0x17fc2e181a10055 0x1e2c5368b868017)) (q (w 0xc003878f0002 0xc60383b68007 0xe00380010f16 0xa003c001047d) (w 0x23f4004400d807e 0x4e001800d0032 0x740b4819913c1 0x3427f801902fa))))))) (q (q (q (q (q (w 0xc01780010fb2 0x8404d86ea802b 0x183c38380150026 0x1f5c2c086ab012e) (w 0x1f8c135841102e6 0x1f6400684ff001e 0x4e001802f0002 0x194c0e1844d0a39)) (q (w 0x229c005817d0126 0x211432d8009179a 0x2fc05c86490c1e 0x1aac35086a9016e) (w 0x640348b1b148a 0x1ecc135841102e6 0x3427f800f0fc6 0x1bac001802f0fb2))) (q (q (w 0x2e000801308d2 0x5a4366816300b5 0x192438383491292 0x1d0435582f3060a) (w 0x2c15a80230b02 0x3400c84ff0026 0xc01787d90822 0x43f0800f0fc6)) (q (w 0x2c01287de8017 0x612005c0010006 0x9400585950002 0x4e2ba800b8006) (w 0x7ec055896f026d 0x52a00ac019004e 0x5e001810108e2 0x2e2c37a807913e5)))) (q (q (q (w 0x1b4a00dc0690f92 0x5e0068231002e 0x66405b802d02d1 0x1a400c8a25061a) (w 0xc01788030a02 0x7c00a401d801a 0x27cc05b802d0012 0x6644a8860d0bd2)) (q (w 0x5c00e82f31406 0x177c388801b0042 0x6400084410a02 0x9ac2088173001a) (w 0x1fe4001802f1006 0x56009800b102a 0x4c40a800f102d 0x58200ac015001f))) (q (q (w 0xfa414040178536 0x14a44ba80110ace 0x14ec18285a28023 0x8c436983f30abe) (w 0x17844228529044e 0x2c2348b8b13e6 0x2cf44c6401b801a 0x11944ba8009003b)) (q (w 0xcd443c82b502fa 0x6400083050036 0xbc40185010a52 0x17a432385e70b9e) (w 0x2c2348b8b13e6 0x5a004c00d0006 0x44369802302c6 0x3401782270462))))) (q (q (q (w 0x72008c0030202 0x764016802908ca 0x21e40cc817d02d2 0x24388801112a2) (w 0x27cc28085e70b9e 0x11a42948b8b00be 0x40098803102a 0x2c001802f0032)) (q (w 0x15e4007800d002a 0x2600180250016 0x43ea8005000e 0x1ecc04a40058012) (w 0x1f7c01787d909fe 0x3400180050002 0xc0128005088a 0x402487a0800b))) (q (w 0x1eb2000c0050006 0x1400185750092 0x180250002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4149,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1128,(R u121 Z2109 121),Z3500⟩,⟨Z331,(R u92 Z1421 92),Z2388,Z3761⟩,⟨Z557,Z1561,(R u36 Z2657 36),Z3965⟩,⟨Z895,(R Z1813 u100 100),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4048⟩⟩,⟨⟨(R u1 Z40 1),(R u85 Z1170 85),Z2203,Z3546⟩,⟨Z406,(R u21 Z1461 21),Z2418,Z3858⟩,⟨Z657,Z1591,(R u101 (R u85 Z2745 85) 101),Z3986⟩,⟨Z946,(R u101 Z1895 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4068⟩⟩,⟨⟨Z113,(R u120 Z1221 120),(R (R Z2275 u76 76) u100 100),Z3615⟩,⟨(R u12 Z471 12),Z1513,(R u110 Z2472 110),Z3898⟩,⟨(R u110 Z707 110),(R u92 Z1638 92),(R Z2829 u56 56),Z4008⟩,⟨(R Z1011 u28 28),(R u37 Z1959 37),Z3325,Z4090⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R Z1309 u25 25) u28 28),(R u110 Z2367 110),Z3665⟩,⟨(R u12 Z513 12),Z1540,Z2601,Z3944⟩,⟨Z811,(R u114 Z1755 114),(R (R u120 Z2910 120) u128 128),Z4028⟩,⟨(R u85 Z1068 85),(R u36 Z2016 36),Z3432,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4156,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),(R u110 Z2154 110),Z3510⟩,⟨Z335,(R u92 Z1427 92),Z2392,Z3784⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1569,(R u114 Z2677 114),Z3971⟩,⟨Z921,(R u36 Z1825 36),(R u121 Z3137 121),Z4052⟩⟩,⟨⟨(R u65 Z62 65),Z1187,(R Z2217 u123 123),Z3566⟩,⟨(R u65 Z434 65),(R u85 Z1484 85),Z2425,Z3863⟩,⟨(R Z669 u69 69),Z1597,(R u120 (R u114 Z2790 114) 120),Z3991⟩,⟨Z968,Z1905,Z3257,Z4073⟩⟩,⟨⟨(R u65 Z126 65),Z1225,(R u110 (R u101 Z2311 101) 110),Z3619⟩,⟨(R u12 Z475 12),Z1517,(R u114 Z2574 114),Z3903⟩,⟨Z724,Z1659,(R u120 Z2840 120),Z4014⟩,⟨Z1016,(R u101 Z1985 101),Z3335,Z4097⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1339 u122 122),(R u110 Z2371 110),Z3707⟩,⟨(R u12 Z518 12),Z1544,(R (R Z2618 u49 49) u59 59),Z3948⟩,⟨Z823,Z1765,(R u121 Z2941 121),Z4033⟩,⟨(R u21 Z1078 21),(R u120 Z2045 120),Z3437,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4160,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1144 21),Z2170,Z3517⟩,⟨(R Z375 u16 16),(R u92 Z1435 92),Z2409,Z3792⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1573,(R u120 (R u114 Z2684 114) 120),Z3978⟩,⟨(R u114 Z925 114),(R (R u36 Z1842 36) u44 44),(R u121 Z3150 121),Z4058⟩⟩,⟨⟨(R u65 Z70 65),Z1199,(R Z2222 u123 123),Z3574⟩,⟨(R u65 Z449 65),(R u85 Z1493 85),Z2430,Z3874⟩,⟨(R (R Z693 u16 16) u46 46),Z1601,(R u120 Z2794 120),Z3997⟩,⟨Z979,(R u110 (R u101 Z1933 101) 110),(R (R Z3262 u123 123) u128 128),Z4078⟩⟩,⟨⟨(R u65 Z130 65),Z1229,(R u101 Z2322 101),Z3639⟩,⟨Z495,Z1529,(R u114 Z2586 114),Z3909⟩,⟨Z772,(R u101 (R u65 Z1698 65) 101),Z2850,Z4018⟩,⟨(R u92 Z1026 92),(R u101 Z1995 101),Z3347,Z4101⟩⟩,⟨⟨Z247,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u110 Z2375 110),Z3719⟩,⟨(R u12 Z522 12),Z1550,Z2639,Z3954⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1774 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4037⟩,⟨(R u85 Z1104 85),(R u120 Z2053 120),Z3452,Z4132⟩⟩⟩,⟨⟨⟨⟨Z35,Z4167,Z35,Z35⟩,(R u85 Z1159 85),(R (R Z2195 u44 44) u59 59),Z3524⟩,⟨Z402,(R u92 (R Z1445 u76 76) 92),Z2414,Z3824⟩,⟨Z645,Z1586,(R u37 (R u21 Z2710 21) 37),Z3982⟩,⟨Z936,(R u101 Z1889 101),(R u110 Z3192 110),Z4063⟩⟩,⟨⟨(R u1 Z90 1),Z1216,Z2261,Z3579⟩,⟨(R u12 Z460 12),Z1503,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3881⟩,⟨Z700,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u114 Z2798 114),Z4003⟩,⟨Z985,(R u101 Z1938 101),Z3319,Z4084⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u121 Z1274 121),(R u110 Z2361 110),Z3656⟩,⟨Z505,Z1536,(R (R u114 Z2592 114) u122 122),Z3940⟩,⟨Z776,(R u36 Z1723 36),(R (R u120 Z2906 120) u128 128),Z4023⟩,⟨(R u85 Z1060 85),(R u101 Z1999 101),Z3399,Z4117⟩⟩,⟨⟨Z288,(R u92 Z1372 92),Z2383,Z3756⟩,⟨Z551,Z1557,(R Z2645 u123 123),Z3960⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,(R u58 (R u57 Z2952 57) 58),Z4043⟩,⟨(R u85 Z1108 85),(R u121 Z2096 121),Z3467,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4151,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,Z2112,Z3505⟩,⟨Z332,(R u92 Z1422 92),Z2389,Z3762⟩,⟨Z558,Z1562,(R u36 Z2667 36),Z3966⟩,⟨Z897,(R Z1814 u100 100),(R u92 Z3098 92),Z4049⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1171 85),Z2205,Z3550⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),Z2420,Z3860⟩,⟨Z660,Z1592,(R u101 (R u85 Z2746 85) 101),Z3987⟩,⟨Z954,(R u101 Z1896 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4069⟩⟩,⟨⟨(R u65 Z115 65),Z1222,(R u110 (R u101 Z2304 101) 110),Z3616⟩,⟨(R u12 Z472 12),Z1514,(R u110 Z2474 110),Z3900⟩,⟨(R u110 Z713 110),(R u92 Z1644 92),(R u120 Z2837 120),Z4011⟩,⟨(R Z1013 u28 28),(R u37 Z1961 37),Z3327,Z4091⟩⟩,⟨⟨(R u12 Z158 12),(R u92 Z1316 92),(R u110 Z2368 110),Z3668⟩,⟨(R u12 Z515 12),Z1541,Z2613,Z3945⟩,⟨Z812,(R u114 Z1757 114),(R (R u120 Z2911 120) u128 128),Z4029⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2022 36),Z3433,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4157,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1140 21),Z2158,Z3512⟩,⟨Z336,(R u92 Z1429 92),Z2394,Z3787⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1570,(R u120 Z2678 120),Z3972⟩,⟨(R u114 Z922 114),(R u36 Z1837 36),(R u121 Z3138 121),Z4054⟩⟩,⟨⟨(R u65 Z63 65),Z1190,(R Z2219 u123 123),Z3568⟩,⟨(R u65 Z437 65),(R u85 Z1487 85),Z2426,Z3864⟩,⟨(R Z670 u69 69),Z1598,(R u120 (R u114 Z2791 114) 120),Z3992⟩,⟨Z969,(R u37 Z1906 37),(R (R Z3258 u123 123) u128 128),Z4074⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1226 120),(R u101 Z2313 101),Z3620⟩,⟨Z484,Z1519,(R u114 Z2577 114),Z3904⟩,⟨Z744,(R u37 (R u1 Z1666 1) 37),(R u120 Z2841 120),Z4015⟩,⟨(R u92 Z1017 92),(R u101 Z1986 101),Z3337,Z4098⟩⟩,⟨⟨Z173,Z1341,(R u110 Z2372 110),Z3708⟩,⟨(R u12 Z519 12),Z1545,(R Z2619 u59 59),Z3950⟩,⟨(R Z826 u76 76),(R u36 Z1770 36),(R u121 Z2942 121),Z4034⟩,⟨(R u21 Z1079 21),Z2046,Z3439,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1154,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3519⟩,⟨(R Z378 u16 16),(R u92 Z1438 92),Z2411,Z3810⟩,⟨Z618,Z1582,(R u120 (R u114 Z2686 114) 120),Z3979⟩,⟨(R u114 Z927 114),(R (R u36 Z1843 36) u44 44),Z3155,Z4059⟩⟩,⟨⟨(R u65 Z71 65),(R Z1205 u56 56),Z2250,Z3575⟩,⟨(R u65 Z450 65),Z1496,Z2435,Z3875⟩,⟨(R (R Z694 u16 16) u46 46),Z1606,(R u120 Z2795 120),Z3998⟩,⟨Z980,(R u101 Z1934 101),(R Z3263 u123 123),Z4081⟩⟩,⟨⟨Z141,(R u121 Z1265 121),(R u110 Z2356 110),Z3641⟩,⟨Z502,Z1530,(R (R u114 Z2588 114) u122 122),Z3915⟩,⟨Z773,(R u101 (R u65 Z1703 65) 101),Z2851,Z4019⟩,⟨(R u92 Z1033 92),(R u101 Z1996 101),Z3372,Z4102⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u110 Z2377 110),Z3721⟩,⟨Z531,Z1553,(R Z2641 u123 123),Z3955⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1775 36),(R u58 (R u57 Z2947 57) 58),Z4039⟩,⟨(R u85 Z1105 85),(R u120 Z2057 120),Z3454,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1166 85),(R (R Z2196 u41 41) u59 59),Z3525⟩,⟨Z403,(R u92 (R Z1446 u76 76) 92),Z2415,Z3825⟩,⟨Z647,Z1587,(R u37 (R u21 Z2716 21) 37),Z3983⟩,⟨Z941,(R u101 Z1890 101),(R u110 Z3204 110),Z4064⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1217 120),(R (R Z2271 u76 76) u100 100),Z3602⟩,⟨(R u12 Z462 12),Z1504,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3883⟩,⟨(R u110 Z701 110),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2806,Z4004⟩,⟨Z988,(R u110 (R u101 Z1939 101) 110),Z3321,Z4085⟩⟩,⟨⟨(R u36 Z151 36),(R u121 Z1277 121),(R u110 Z2362 110),Z3658⟩,⟨(R Z506 u76 76),Z1537,(R (R u114 Z2593 114) u122 122),Z3941⟩,⟨Z805,(R u36 Z1725 36),(R (R u120 Z2907 120) u128 128),Z4024⟩,⟨(R u85 Z1062 85),(R u101 Z2000 101),Z3415,Z4118⟩⟩,⟨⟨(R Z298 u69 69),(R u92 Z1373 92),Z2385,Z3758⟩,⟨Z554,Z1558,Z2647,Z3961⟩,⟨(R u85 (R u65 Z875 65) 85),Z1809,(R u58 (R u57 Z2953 57) 58),Z4044⟩,⟨(R u85 Z1109 85),(R u121 Z2100 121),Z3488,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4152,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),Z2117,Z3508⟩,⟨Z333,(R u92 Z1424 92),Z2390,Z3763⟩,⟨(R Z559 u76 76),Z1563,(R u120 (R u114 Z2674 114) 120),Z3967⟩,⟨(R Z906 u50 50),(R u36 Z1819 36),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4050⟩⟩,⟨⟨(R u1 Z44 1),Z1180,Z2209,Z3563⟩,⟨(R u1 Z411 1),(R u85 Z1481 85),Z2421,Z3861⟩,⟨(R Z666 u69 69),Z1595,Z2753,Z3988⟩,⟨Z956,(R u101 Z1898 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4070⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1223 120),(R u110 (R u101 Z2307 101) 110),Z3617⟩,⟨(R u12 Z473 12),Z1515,(R Z2486 u128 128),Z3901⟩,⟨(R u110 Z715 110),(R u92 Z1649 92),(R u120 Z2838 120),Z4012⟩,⟨(R Z1014 u28 28),(R u37 Z1969 37),Z3328,Z4092⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u92 Z1325 92),(R u110 Z2369 110),Z3670⟩,⟨(R u12 Z516 12),Z1542,(R (R Z2615 u49 49) u59 59),Z3946⟩,⟨Z813,(R u114 Z1758 114),(R u121 Z2939 121),Z4031⟩,⟨Z1076,(R u36 Z2029 36),Z3434,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1141 21),(R u110 Z2161 110),Z3514⟩,⟨Z343,(R u92 Z1431 92),Z2399,Z3789⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1571,(R u120 Z2680 120),Z3974⟩,⟨Z923,(R (R u36 Z1839 36) u44 44),(R u121 Z3143 121),Z4055⟩⟩,⟨⟨(R u65 Z66 65),Z1193,(R Z2220 u123 123),Z3570⟩,⟨(R u65 Z443 65),(R u85 Z1488 85),Z2427,Z3866⟩,⟨Z671,Z1599,(R u120 (R u114 Z2792 114) 120),Z3995⟩,⟨Z971,(R u37 Z1908 37),(R (R Z3259 u123 123) u128 128),Z4076⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1227 120),(R u101 Z2317 101),Z3632⟩,⟨Z491,Z1525,(R u114 Z2580 114),Z3907⟩,⟨(R Z747 u16 16),(R u37 (R u1 Z1672 1) 37),(R u120 Z2842 120),Z4016⟩,⟨(R u92 Z1020 92),(R u101 Z1987 101),Z3339,Z4099⟩⟩,⟨⟨Z179,Z1358,(R u110 Z2373 110),Z3715⟩,⟨(R u12 Z520 12),Z1546,Z2630,Z3951⟩,⟨(R Z829 u76 76),(R u36 Z1771 36),(R u121 Z2943 121),Z4035⟩,⟨(R u21 Z1080 21),(R u120 Z2047 120),Z3449,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4165,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1156 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3521⟩,⟨Z400,(R u92 (R Z1441 u76 76) 92),Z2412,Z3816⟩,⟨Z622,Z1583,(R u114 Z2688 114),Z3980⟩,⟨(R u114 Z929 114),(R (R u36 Z1844 36) u44 44),Z3158,Z4060⟩⟩,⟨⟨Z87,(R Z1206 u56 56),Z2252,Z3577⟩,⟨Z455,Z1500,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3879⟩,⟨(R (R Z695 u16 16) u46 46),(R (R Z1627 u16 16) u28 28),(R u114 Z2796 114),Z3999⟩,⟨Z982,(R u110 (R u101 Z1936 101) 110),Z3317,Z4082⟩⟩,⟨⟨(R u12 Z146 12),(R u121 Z1268 121),(R u110 Z2358 110),Z3652⟩,⟨Z503,Z1532,(R (R u114 Z2589 114) u122 122),Z3916⟩,⟨Z774,(R u101 (R u65 Z1704 65) 101),Z2852,Z4020⟩,⟨Z1038,(R u101 Z1997 101),Z3384,Z4114⟩⟩,⟨⟨Z284,(R (R Z1366 u28 28) u59 59),(R u110 Z2379 110),Z3722⟩,⟨Z538,Z1554,(R Z2642 u123 123),Z3958⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,(R u58 (R u57 Z2949 57) 58),Z4040⟩,⟨(R u85 Z1106 85),(R Z2059 u100 100),Z3458,Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1167 85),Z2198,Z3540⟩,⟨Z404,Z1447,Z2416,Z3830⟩,⟨Z648,Z1588,(R u101 (R u85 Z2736 85) 101),Z3984⟩,⟨Z943,(R u101 Z1892 101),(R (R Z3206 u122 122) u128 128),Z4065⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1218 120),(R (R Z2273 u76 76) u100 100),Z3613⟩,⟨(R u12 Z463 12),Z1511,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3885⟩,⟨Z705,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2823,Z4006⟩,⟨Z989,(R u110 (R u101 Z1940 101) 110),Z3322,Z4086⟩⟩,⟨⟨(R u12 Z152 12),Z1282,(R u110 Z2365 110),Z3660⟩,⟨(R Z507 u76 76),Z1538,Z2594,Z3942⟩,⟨Z806,(R u36 Z1727 36),(R u120 Z2908 120),Z4025⟩,⟨(R u85 Z1064 85),Z2009,Z3417,Z4119⟩⟩,⟨⟨Z305,(R u92 Z1375 92),Z2386,Z3759⟩,⟨Z555,Z1559,(R u36 Z2655 36),Z3963⟩,⟨Z883,Z1810,(R u58 (R u57 Z2956 57) 58),Z4045⟩,⟨(R u85 Z1110 85),(R u121 Z2102 121),Z3495,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4153,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),(R (R (R Z2139 u41 41) u44 44) u46 46),Z3509⟩,⟨Z334,(R u92 Z1425 92),Z2391,Z3764⟩,⟨(R u12 Z567 12),Z1566,(R u114 Z2675 114),Z3970⟩,⟨(R Z908 u50 50),(R u36 Z1822 36),(R u121 Z3132 121),Z4051⟩⟩,⟨⟨(R u1 Z45 1),Z1182,Z2211,Z3564⟩,⟨(R u1 Z417 1),(R u85 Z1482 85),Z2424,Z3862⟩,⟨(R Z668 u69 69),Z1596,(R (R Z2776 u50 50) u56 56),Z3989⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),(R (R Z3236 u59 59) u64 64),Z4072⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1224 120),(R u110 (R u101 Z2310 101) 110),Z3618⟩,⟨(R u12 Z474 12),Z1516,(R u121 (R u114 Z2516 114) 121),Z3902⟩,⟨Z718,(R Z1656 u128 128),(R u120 Z2839 120),Z4013⟩,⟨(R Z1015 u28 28),(R u37 Z1972 37),Z3333,Z4093⟩⟩,⟨⟨(R u36 Z160 36),(R u92 Z1328 92),(R u110 Z2370 110),Z3689⟩,⟨(R u12 Z517 12),Z1543,(R (R Z2616 u49 49) u59 59),Z3947⟩,⟨Z817,(R Z1760 u100 100),(R u121 Z2940 121),Z4032⟩,⟨(R u21 Z1077 21),(R Z2035 u56 56),Z3436,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4159,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1143 21),(R Z2167 u122 122),Z3515⟩,⟨Z344,(R u92 Z1433 92),Z2401,Z3791⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1572,Z2682,Z3975⟩,⟨(R u114 Z924 114),(R (R u36 Z1840 36) u44 44),(R u121 Z3144 121),Z4056⟩⟩,⟨⟨(R u65 Z68 65),Z1196,(R Z2221 u123 123),Z3572⟩,⟨(R u65 Z446 65),(R u85 Z1490 85),Z2428,Z3868⟩,⟨(R Z692 u16 16),Z1600,(R u120 Z2793 120),Z3996⟩,⟨Z972,(R u101 Z1932 101),(R (R Z3260 u123 123) u128 128),Z4077⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1228 120),(R u101 Z2320 101),Z3635⟩,⟨Z492,Z1527,(R u114 Z2583 114),Z3908⟩,⟨Z771,(R u101 (R u65 Z1692 65) 101),Z2849,Z4017⟩,⟨(R u92 Z1023 92),(R u101 Z1988 101),Z3341,Z4100⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u110 Z2374 110),Z3716⟩,⟨(R u12 Z521 12),Z1547,Z2636,Z3952⟩,⟨Z830,(R u36 Z1773 36),(R u121 Z2944 121),Z4036⟩,⟨(R u85 Z1103 85),(R u120 Z2051 120),Z3451,Z4131⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4166,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1157 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3522⟩,⟨Z401,(R u92 (R Z1444 u76 76) 92),Z2413,Z3823⟩,⟨(R Z644 u5 5),Z1585,(R u120 Z2691 120),Z3981⟩,⟨Z930,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3182 u46 46) u61 61) u64 64),Z4062⟩⟩,⟨⟨Z88,(R u120 Z1215 120),Z2255,Z3578⟩,⟨Z459,Z1501,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3880⟩,⟨(R (R Z697 u16 16) u46 46),(R (R Z1628 u28 28) u64 64),(R u114 Z2797 114),Z4000⟩,⟨Z983,(R u101 Z1937 101),Z3318,Z4083⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1271 121),(R u110 Z2359 110),Z3654⟩,⟨Z504,Z1533,(R (R u114 Z2591 114) u122 122),Z3917⟩,⟨Z775,Z1712,Z2858,Z4021⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),Z3395,Z4115⟩⟩,⟨⟨Z287,(R u92 Z1369 92),Z2382,Z3724⟩,⟨Z550,Z1556,(R Z2644 u123 123),Z3959⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,(R u58 (R u57 Z2950 57) 58),Z4041⟩,⟨(R u85 Z1107 85),(R u121 Z2093 121),Z3465,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1168 85),Z2201,Z3545⟩,⟨Z405,(R u21 Z1449 21),Z2417,Z3854⟩,⟨Z656,Z1589,(R u101 (R u85 Z2742 85) 101),Z3985⟩,⟨Z945,(R u101 Z1894 101),Z3211,Z4066⟩⟩,⟨⟨(R u1 Z104 1),Z1220,(R (R Z2274 u76 76) u100 100),Z3614⟩,⟨(R u12 Z470 12),Z1512,(R u110 Z2462 110),Z3886⟩,⟨(R u110 Z706 110),(R u92 Z1637 92),Z2824,Z4007⟩,⟨Z999,Z1958,Z3323,Z4089⟩⟩,⟨⟨(R u12 Z155 12),Z1288,(R u110 Z2366 110),Z3661⟩,⟨Z512,Z1539,Z2600,Z3943⟩,⟨Z807,(R Z1737 u50 50),(R (R u120 Z2909 120) u128 128),Z4027⟩,⟨(R u85 Z1066 85),Z2011,Z3427,Z4121⟩⟩,⟨⟨(R Z326 u5 5),(R Z1393 u123 123),Z2387,Z3760⟩,⟨Z556,Z1560,Z2656,Z3964⟩,⟨Z894,Z1811,Z3052,Z4047⟩,⟨(R u85 Z1111 85),(R u121 Z2106 121),Z3496,Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
