import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s2601304 : Store4 := (node (node (node (node (node (lf 57349) (lf 34638307680295) (lf 1810525) (lf 3211543)) (node (lf 1204243) (lf 1613893) (lf 1892579) (lf 3277149)) (node (lf 1351717) (lf 14631420108) (lf 17114718415) (lf 123157382692916)) (node (lf 12684992677) (lf 14295916691) (lf 17114833147) (lf 12684992677))) (node (node (lf 10000375941) (lf 2039977) (lf 139103322218701) (lf 3227941)) (node (lf 12147925125) (lf 47834058006599) (lf 495453140528185382) (lf 3309933)) (node (lf 56628003282983) (lf 1695823) (lf 811059) (lf 138551887888456)) (node (lf 12819243183) (lf 9003002017000365523092) (lf 139104127525053) (lf 12819243183))) (node (node (lf 11208417415) (lf 8389107765) (lf 15101321435) (lf 3178801)) (node (lf 14429905047) (lf 127007083520135) (lf 15638257865) (lf 100065222246416)) (node (lf 1035927981531652230) (lf 16040845519) (lf 1859763) (lf 138553901154406)) (node (lf 11879702673) (lf 9076798002144061472918) (lf 9445881521099733975230) (lf 11879702673))) (node (node (lf 13490004101) (lf 12819325111) (lf 53332690051153) (lf 3211591)) (node (lf 12550627475) (lf 468418346611146760) (lf 1941677) (lf 2031736)) (node (lf 163831125229612) (lf 123709085556937) (lf 17114783975) (lf 163831125229612)) (node (lf 12550824083) (lf 9150593986187843240136) (lf 3227907) (lf 12550824083)))) (node (node (node (lf 1106053) (lf 34088551858214) (lf 53332555767885) (lf 3326231)) (node (lf 3025491222364862709779) (lf 1459212463857246212) (lf 1099005867595432100) (lf 3277151)) (node (lf 29140078338053) (lf 7315529805) (lf 1144045712428351662) (lf 109963377180726)) (node (lf 15906349229) (lf 1744981) (lf 17114816699) (lf 15906349229))) (node (node (lf 1105927) (lf 8254890043) (lf 1135028616763703500) (lf 3162407)) (node (lf 1237015) (lf 47833655336967) (lf 9076870068535266394310) (lf 3285391)) (node (lf 56628540203047) (lf 6375989319) (lf 2056437) (lf 126458065109076)) (node (lf 16040452263) (lf 52232641372183) (lf 9445872513899808129212) (lf 16040452263))) (node (node (lf 40134925950983) (lf 139100906021045) (lf 140202833862863) (lf 3162431)) (node (lf 12282159239) (lf 1035941177416278150) (lf 15638257833) (lf 126453501706256)) (node (lf 26940786663433) (lf 53331750412361) (lf 2040053) (lf 26940786663433)) (node (lf 1466419) (lf 136904298930391) (lf 141304359002361) (lf 1466419))) (node (node (lf 112161729912964) (lf 140200551833775) (lf 53332622934096) (lf 3342663)) (node (lf 999887088542466190) (lf 7969930299079227113608) (lf 16980484301) (lf 100066832859176)) (node (lf 1417261) (lf 123709085556881) (lf 16577781943) (lf 1417261)) (node (lf 33538661834773) (lf 6376087635) (lf 3318163) (lf 33538661834773)))) (node (node (node (lf 1409359877) (lf 12819292327) (lf 12839366271999406669900) (lf 3178785)) (node (lf 12013756563) (lf 14295834821) (lf 61029942616135) (lf 3162467)) (node (lf 12148088997) (lf 7315628109) (lf 1071986469257216176) (lf 126456051843126)) (node (lf 7449485359) (lf 50583239802900) (lf 68727731888189) (lf 7449485359))) (node (node (lf 2617434119) (lf 12685107355) (lf 53332690001999) (lf 3309863)) (node (lf 1252047976952643590) (lf 12027664488512367419398) (lf 9076870068535266164902) (lf 3187075)) (node (lf 127005338443943) (lf 7449731087) (lf 2056439) (lf 123159664394326)) (node (lf 3288719401) (lf 51682885550102) (lf 69827243532351) (lf 3288719401))) (node (node (lf 9740205138888510980100) (lf 4228341815) (lf 14967070935) (lf 3350935)) (node (lf 1237141) (lf 57729259987013) (lf 1908937) (lf 1376296)) (node (lf 468396903785332744) (lf 12396576851988690042896) (lf 16980549845) (lf 468396903785332744)) (node (lf 3959873587) (lf 16711885015) (lf 17249067233) (lf 3959873587))) (node (node (lf 13892968591) (lf 4228358193) (lf 9445746397716005191888) (lf 3260747)) (node (lf 999903581216882830) (lf 8560262142083443753096) (lf 69826438291503) (lf 123156577386536)) (node (lf 4094009381) (lf 1728595) (lf 2056315) (lf 4094009381)) (node (lf 32988906012692) (lf 16846135515) (lf 3211529) (lf 32988906012692)))) (node (node (node (lf 4630683653) (lf 1499305) (lf 139103322218715) (lf 3293473)) (node (lf 46732801122309) (lf 13758931077) (lf 61029808136231) (lf 3342691)) (node (lf 810742502202318980) (lf 15906513101) (lf 1007715) (lf 117661166649416)) (node (lf 4228243471) (lf 9003002018649834406084) (lf 68727664771132) (lf 4228243471))) (node (node (lf 11208302727) (lf 4094124085) (lf 69825364418639) (lf 3244331)) (node (lf 1237127) (lf 127007486189767) (lf 57731273269289) (lf 3309947)) (node (lf 127005338427527) (lf 14027448463) (lf 2056419) (lf 126458870415456)) (node (lf 26941055115281) (lf 9076798002144061571270) (lf 69826371108926) (lf 26941055115281))) (node (node (lf 13490004103) (lf 8523341871) (lf 17114587351) (lf 3260741)) (node (lf 1777801) (lf 44535120437257) (lf 1941613) (lf 1736788)) (node (lf 11879653543) (lf 114912858284177) (lf 16443416757) (lf 11879653543)) (node (lf 12550840499) (lf 16711885013) (lf 3162371) (lf 12550840499))) (node (node (lf 7674638247921714299016) (lf 4161241136) (lf 9445746397715736690848) (lf 3211601)) (node (lf 1319057) (lf 181425459019852) (lf 1648386740299874350) (lf 100067638165556)) (node (lf 11879686309) (lf 6107619411) (lf 8523833435) (lf 11879686309)) (node (lf 12685058197) (lf 14967070875) (lf 3227925) (lf 12685058197))))) (node (node (node (node (lf 155653) (lf 34638307680279) (lf 53332555817045) (lf 3227927)) (node (lf 1543675923) (lf 46734412161093) (lf 1099008067021586628) (lf 3342685)) (node (lf 29140078370853) (lf 1679437) (lf 17114718383) (lf 126455917625396)) (node (lf 11611185293) (lf 14698602707) (lf 16980599003) (lf 11611185293))) (node (node (lf 13221666949) (lf 136351657132200) (lf 139103053717709) (lf 3260709)) (node (lf 14295408773) (lf 56630151028807) (lf 128108608413863) (lf 3342701)) (node (lf 30239321546759) (lf 5436465223) (lf 679987) (lf 139651399532616)) (node (lf 16040468655) (lf 9003002018649834291348) (lf 9445872513900345131228) (lf 16040468655))) (node (node (lf 13355901063) (lf 8389107757) (lf 123710025162959) (lf 3227955)) (node (lf 12282159251) (lf 127008023109831) (lf 15638257833) (lf 116557896908816)) (node (lf 1384489) (lf 16040714383) (lf 1728691) (lf 139653412798566)) (node (lf 11879686313) (lf 9076798001593970114710) (lf 9445881521099197104318) (lf 11879686313))) (node (node (lf 13490069641) (lf 140200551866551) (lf 53332690051105) (lf 3227975)) (node (lf 119859250946194) (lf 114912455614661) (lf 16980484301) (lf 2064508)) (node (lf 1433773) (lf 14027432137) (lf 17114783959) (lf 1433773)) (node (lf 837769598330101906) (lf 1794139) (lf 3252619) (lf 837769598330101906)))) (node (node (node (lf 1204357) (lf 34088551858198) (lf 68725987057749) (lf 3244315)) (node (lf 10134659219) (lf 117111747322053) (lf 1099008066618687652) (lf 3293535)) (node (lf 1315075283132653572) (lf 6241755205) (lf 17248936173) (lf 116560447045686)) (node (lf 1433647) (lf 51132995625029) (lf 16846119099) (lf 1433647))) (node (node (lf 1543577607) (lf 4228341787) (lf 1826911) (lf 3211559)) (node (lf 47832446984211) (lf 56629748359175) (lf 9076870068535266394278) (lf 3309935)) (node (lf 56628540137479) (lf 7449731143) (lf 2007267) (lf 136353669906516)) (node (lf 12819226767) (lf 51682885648454) (lf 9335178535360133824700) (lf 12819226767))) (node (node (lf 40134925950981) (lf 139100905971885) (lf 15101321423) (lf 3211583)) (node (lf 14429642887) (lf 1035945575865442438) (lf 136904835915977) (lf 136349106503696)) (node (lf 26940786647049) (lf 53331750412305) (lf 16712114389) (lf 26940786647049)) (node (lf 3691421747) (lf 15101272279) (lf 17249067261) (lf 3691421747))) (node (node (lf 9731956871) (lf 17114325175) (lf 53332622934048) (lf 3162443)) (node (lf 999903581619568790) (lf 8560226109437932765320) (lf 16980484269) (lf 109962437656616)) (node (lf 3288703013) (lf 15101206729) (lf 16577650871) (lf 3288703013)) (node (lf 29140480991253) (lf 8255168603) (lf 3326211) (lf 29140480991253)))) (node (node (node (lf 2483101701) (lf 16577388711) (lf 12839492374438441861196) (lf 3211553)) (node (lf 14161240211) (lf 117111478853765) (lf 57731273252903) (lf 3195235)) (node (lf 11342749829) (lf 6241755149) (lf 1153052362329948336) (lf 138550679928886)) (node (lf 4228243495) (lf 46734747664404) (lf 68726792364093) (lf 4228243495))) (node (node (lf 4764917767) (lf 16845873339) (lf 69825498701911) (lf 3326247)) (node (lf 1252047979033059334) (lf 12027736546106405347334) (lf 1908841) (lf 3195259)) (node (lf 127005875314855) (lf 4058707078566841466894) (lf 2023651) (lf 126458199326806)) (node (lf 26941189333009) (lf 122610110881991) (lf 69827176546398) (lf 26941189333009))) (node (node (lf 9740205152082650513412) (lf 8523341883) (lf 17114587355) (lf 3178821)) (node (lf 1319063) (lf 40136939708425) (lf 1908905) (lf 1474612)) (node (lf 468400752277372936) (lf 12396644407632502292496) (lf 16980549813) (lf 468400752277372936)) (node (lf 3691405331) (lf 136904298930389) (lf 17249050873) (lf 3691405331))) (node (node (lf 927837190414786694) (lf 4228358177) (lf 8302034753247350751392) (lf 3293515)) (node (lf 1318945) (lf 647245) (lf 69826438094895) (lf 126455112319016)) (node (lf 3020201997) (lf 5839167571) (lf 8523849851) (lf 3020201997)) (node (lf 29140413874196) (lf 14832853147) (lf 3293449) (lf 29140413874196)))) (node (node (node (lf 4630814725) (lf 2039991) (lf 139103053766869) (lf 3326241)) (node (lf 1243022085866012676) (lf 14295801989) (lf 495453140528414790) (lf 3178861)) (node (lf 1368103) (lf 14832738501) (lf 1007699) (lf 123158724870216)) (node (lf 7449600047) (lf 8117540287063797563540) (lf 563017030879117372) (lf 7449600047))) (node (node (lf 13355786375) (lf 8389107771) (lf 12913288357932669026382) (lf 3260715)) (node (lf 1499287) (lf 113812943986823) (lf 66527500509225) (lf 3342715)) (node (lf 127005875298439) (lf 14966972615) (lf 2056403) (lf 138553498501216)) (node (lf 3288670225) (lf 8191327264458147414166) (lf 141304358985951) (lf 3288670225))) (node (node (lf 9731907717) (lf 69823216705591) (lf 17114587343) (lf 3293509)) (node (lf 972865490509791368) (lf 468418346611163204) (lf 200118431744044) (lf 1753174)) (node (lf 8560081976655523119240) (lf 15101206735) (lf 17114800375) (lf 8560081976655523119240)) (node (lf 12148170899) (lf 15101272265) (lf 3187075) (lf 12148170899))) (node (node (lf 7674638256168252850316) (lf 4161241120) (lf 9445746396616225063072) (lf 3293521)) (node (lf 1843361) (lf 1695949) (lf 17114718439) (lf 109963242962996)) (node (lf 12685025453) (lf 5839151123) (lf 8523833403) (lf 12685025453)) (node (lf 12148056213) (lf 14698569883) (lf 3277077) (lf 12148056213))))) (node (node (node (node (lf 155655) (lf 30239992635415) (lf 68725987057755) (lf 3277079)) (node (lf 3422724115) (lf 46734143692805) (lf 1099008067021586596) (lf 3211615)) (node (lf 24741763391493) (lf 5436448837) (lf 140203773452495) (lf 138550545711156)) (node (lf 15906218149) (lf 14430134419) (lf 16980598971) (lf 15906218149))) (node (node (lf 13221798021) (lf 4228358203) (lf 1008927827197329612) (lf 3309861)) (node (lf 14295670933) (lf 43435608825863) (lf 127008828350631) (lf 3211631)) (node (lf 56628540153895) (lf 6376005711) (lf 67076786634802) (lf 117661971955796)) (node (lf 12819226791) (lf 1761367) (lf 9445872513900345131196) (lf 12819226791))) (node (node (lf 13356032135) (lf 68723570810925) (lf 140202833862871) (lf 3277107)) (node (lf 14429642899) (lf 127008023044231) (lf 16712016103) (lf 117657408552976)) (node (lf 26940786663461) (lf 8781650092566125265038) (lf 9224480056518695862450) (lf 139654620758136)) (node (lf 11879686289) (lf 14564384981) (lf 9445881518900173848766) (lf 11879686289))) (node (node (lf 13490266249) (lf 17114325179) (lf 53332689952801) (lf 3260743)) (node (lf 14966841505) (lf 119311039013061) (lf 16980484269) (lf 2080894)) (node (lf 1532079) (lf 114912724066449) (lf 17114783927) (lf 1532079)) (node (lf 1482805) (lf 6376104027) (lf 3260675) (lf 1482805)))) (node (node (node (lf 1204359) (lf 30239925518358) (lf 68725987057741) (lf 3293467)) (node (lf 12013707411) (lf 13758963909) (lf 1099008067021340836) (lf 3318163)) (node (lf 1315079681447600132) (lf 7315497029) (lf 1153052362330144976) (lf 117659958689846)) (node (lf 3288719399) (lf 51132995510293) (lf 1144052860663316666) (lf 3288719399))) (node (node (lf 2617319431) (lf 8254906427) (lf 53332690034775) (lf 3227943)) (node (lf 47832446984199) (lf 56630687948871) (lf 8781695141208057757862) (lf 3342703)) (node (lf 10847144907794660253702) (lf 5302181903) (lf 2007251) (lf 138552693194836)) (node (lf 16040583343) (lf 51682885648406) (lf 9445872510601273245884) (lf 16040583343))) (node (node (lf 40134926016521) (lf 103916332548268) (lf 17114603743) (lf 3277119)) (node (lf 14429905047) (lf 1646665) (lf 128108608430249) (lf 138548129792016)) (node (lf 57727649128485) (lf 53331750395977) (lf 16712114357) (lf 57727649128485)) (node (lf 3959857203) (lf 136903762043081) (lf 141304359002337) (lf 3959857203))) (node (node (lf 11745239183) (lf 17114325167) (lf 53332622835744) (lf 3195211)) (node (lf 999903581619568782) (lf 8560262138234951729288) (lf 1957999) (lf 116559507521576)) (node (lf 4094042157) (lf 14027399313) (lf 2039929) (lf 4094042157)) (node (lf 33538661720085) (lf 4501428942933745877018) (lf 3350935) (lf 33538661720085)))) (node (node (node (lf 4630585349) (lf 9076653868811560468630) (lf 12839492372788973043788) (lf 3244321)) (node (lf 1220629) (lf 13490495621) (lf 61029808365639) (lf 3228003)) (node (lf 12148121765) (lf 14027432133) (lf 1153052362061512880) (lf 139650191573046)) (node (lf 3154436111) (lf 50583239688212) (lf 68727664902236) (lf 3154436111))) (node (node (lf 4765048839) (lf 12819325083) (lf 69825498701903) (lf 3162411)) (node (lf 1237139) (lf 12027736550504854511622) (lf 66527500755017) (lf 3219847)) (node (lf 127004935774343) (lf 14027448519) (lf 2023635) (lf 138552827412566)) (node (lf 3288719377) (lf 122609976631495) (lf 69827176546366) (lf 3288719377))) (node (node (lf 9731907719) (lf 4228309039) (lf 140202699579599) (lf 3195205)) (node (lf 1777815) (lf 57729796874311) (lf 15638012073) (lf 1490998)) (node (lf 468400752277356552) (lf 123709085573321) (lf 2007253) (lf 468400752277356552)) (node (lf 11289668611578937106450) (lf 15101272277) (lf 17249050849) (lf 11289668611578937106450))) (node (node (lf 2951695233922430500872) (lf 4228259873) (lf 9445746397716005191840) (lf 3342667)) (node (lf 6509830161) (lf 745549) (lf 1648386740300070990) (lf 138549740404776)) (node (lf 7315234853) (lf 6107603027) (lf 8389615707) (lf 7315234853)) (node (lf 32988905898004) (lf 14967070931) (lf 3326217) (lf 32988905898004)))) (node (node (node (lf 10000343173) (lf 1482921) (lf 123709890928845) (lf 3178789)) (node (lf 1243039678052057092) (lf 954875284611965060) (lf 495453140528414758) (lf 3195245)) (node (lf 30239724216359) (lf 15906480325) (lf 1007667) (lf 126457259802696)) (node (lf 4058562945784431820814) (lf 9003002018649834406036) (lf 68726725247036) (lf 4058562945784431820814))) (node (node (lf 11208351879) (lf 68723570860085) (lf 123710025195735) (lf 3309867)) (node (lf 1761431) (lf 127008023060679) (lf 1908967) (lf 1179664)) (node (lf 819750800968704134) (lf 16040714439) (lf 2056371) (lf 139653010145376)) (node (lf 11215841098488869093392) (lf 9076798002144061571222) (lf 9445881521099734106334) (lf 11215841098488869093392))) (node (node (lf 110510650499205) (lf 69823216672815) (lf 9371954918371161194702) (lf 3342661)) (node (lf 155035032051730) (lf 468414498119122952) (lf 2072813) (lf 1835104)) (node (lf 385069) (lf 123709085573265) (lf 16712130791) (lf 385069)) (node (lf 12550856883) (lf 16711950553) (lf 3195139) (lf 12550856883))) (node (node (lf 7674638256168252850312) (lf 4161142816) (lf 1859683) (lf 3178845)) (node (lf 15100813457) (lf 1794253) (lf 16040911055) (lf 116560312827956)) (node (lf 11879686285) (lf 14430150867) (lf 8255135803) (lf 11879686285)) (node (lf 9002857884217955877012) (lf 16846119067) (lf 3293461) (lf 9002857884217955877012))))) (node (node (node (node (lf 141838207991812) (lf 34638307581975) (lf 68725718605909) (lf 3293463)) (node (lf 3422740499) (lf 1459208065542299652) (lf 1062977070576468132) (lf 3244383)) (node (lf 29139809902597) (lf 6241787981) (lf 140203773452463) (lf 139650057355316)) (node (lf 12684992653) (lf 14698569875) (lf 17114816731) (lf 12684992653))) (node (node (lf 7231862348606289805445) (lf 4094124083) (lf 1135030266232520908) (lf 3326245)) (node (lf 954862087049461892) (lf 56630687899719) (lf 131407143297191) (lf 3244399)) (node (lf 56627600613383) (lf 7449747535) (lf 2023669) (lf 123159530176596)) (node (lf 11745419407) (lf 47834326425623) (lf 9445872513900345000124) (lf 11745419407))) (node (node (lf 1122313) (lf 11658900734477227950124) (lf 15101321431) (lf 3277117)) (node (lf 118209782145171) (lf 963883583378350214) (lf 15638257865) (lf 123154966773776)) (node (lf 22542605918217) (lf 1712209) (lf 16980582645) (lf 139654889193596)) (node (lf 11879653521) (lf 123709622509769) (lf 9408965512754617893054) (lf 11879653521))) (node (node (lf 112709673787525) (lf 12819292335) (lf 53332555735073) (lf 3293511)) (node (lf 855771900466610318) (lf 8560262142083443769540) (lf 15906480301) (lf 98967321215016)) (node (lf 12483674284) (lf 15101206733) (lf 16577781975) (lf 12483674284)) (node (lf 33538661834789) (lf 8255152219) (lf 3293443) (lf 33538661834789)))) (node (node (node (lf 9798992004) (lf 34088551759894) (lf 68725718556749) (lf 3326235)) (node (lf 12013723795) (lf 112713432342661) (lf 1892455) (lf 3342687)) (node (lf 11611218085) (lf 5167947789) (lf 1153052362330144944) (lf 123157516910646)) (node (lf 4228259887) (lf 50583239802948) (lf 2072701) (lf 4228259887))) (node (node (lf 4764803079) (lf 12819341499) (lf 69825498701915) (lf 3260711)) (node (lf 1252030384766599174) (lf 56630687883271) (lf 9076843046387410583718) (lf 3252619)) (node (lf 10847144912193109417990) (lf 7449862223) (lf 2007219) (lf 139652204838996)) (node (lf 1450033) (lf 47834259308566) (lf 2089087) (lf 1450033))) (node (node (lf 9740061023700435124228) (lf 1564735) (lf 140202699612375) (lf 3309887)) (node (lf 118209782145159) (lf 44535120453701) (lf 2040041) (lf 139647641436176)) (node (lf 468400752277372964) (lf 53331750363153) (lf 2072821) (lf 468400752277372964)) (node (lf 3557187603) (lf 14564384969) (lf 17249067257) (lf 3557187603))) (node (node (lf 13892722831) (lf 1144019321196298414) (lf 53332488618016) (lf 3244363)) (node (lf 999903581619536014) (lf 8560262142083443769480) (lf 69826438291535) (lf 117659019165736)) (node (lf 7315267629) (lf 15101206673) (lf 9445854497302812360920) (lf 7315267629)) (node (lf 32988906012708) (lf 14967087323) (lf 3178761) (lf 32988906012708)))) (node (node (node (lf 2483200005) (lf 1499317) (lf 123709890978005) (lf 3277089)) (node (lf 46732801122323) (lf 14295867589) (lf 56631493189671) (lf 3309923)) (node (lf 12148056197) (lf 14832771277) (lf 1153051262549885104) (lf 116561655005256)) (node (lf 7449468967) (lf 121510330671253) (lf 68727664902204) (lf 7449468967))) (node (node (lf 10134560903) (lf 1548349) (lf 69825364451415) (lf 3195179)) (node (lf 14429642899) (lf 118211393167559) (lf 66527500754985) (lf 3277179)) (node (lf 127005875364007) (lf 14966989007) (lf 2023603) (lf 139652339056726)) (node (lf 3288703017) (lf 122609976533143) (lf 69827176415294) (lf 3288703017))) (node (node (lf 11342520455) (lf 8523341879) (lf 14967038159) (lf 3227973)) (node (lf 1777825) (lf 44535120453641) (lf 15638012073) (lf 1638472)) (node (lf 97318121824421) (lf 14027448521) (lf 2007221) (lf 97318121824421)) (node (lf 12282405043) (lf 14564368585) (lf 17249018081) (lf 12282405043))) (node (node (lf 7674566190327676371080) (lf 4094042145) (lf 9445746397716005126304) (lf 3178833)) (node (lf 158336117121040) (lf 745551) (lf 1648378493358686254) (lf 139649252048936)) (node (lf 7315365933) (lf 5704933395) (lf 8389615675) (lf 7315365933)) (node (lf 12685058213) (lf 16846151899) (lf 3178773) (lf 12685058213)))) (node (node (node (lf 13221568645) (lf 2039989) (lf 139103322218709) (lf 3195173)) (node (lf 14295408787) (lf 1630279) (lf 468430992672604198) (lf 3244397)) (node (lf 25841275035655) (lf 14832738445) (lf 811091) (lf 136352864600136)) (node (lf 11879702695) (lf 9002984002601856041108) (lf 141304224768221) (lf 11879702695))) (node (node (lf 13355835527) (lf 4094074925) (lf 140202833862875) (lf 3326251)) (node (lf 14429642887) (lf 118210990497927) (lf 16712016103) (lf 98965710602256)) (node (lf 1035923583082487942) (lf 13893165199) (lf 1859795) (lf 136354877866086)) (node (lf 11879702697) (lf 9076770979996205891734) (lf 9445881521099734106302) (lf 11879702697))) (node (node (lf 11342520453) (lf 11732696719070832541742) (lf 1843297) (lf 3162439)) (node (lf 155037179789339) (lf 468418346611163144) (lf 1941709) (lf 1884262)) (node (lf 483373) (lf 14027448465) (lf 16712130775) (lf 483373)) (node (lf 12282388627) (lf 16711885001) (lf 3219847) (lf 12282388627))) (node (node (lf 7674638256168252833928) (lf 4026925088) (lf 23757373539) (lf 3244381)) (node (lf 15100813457) (lf 1794255) (lf 16040911023) (lf 117659824472116)) (node (lf 15906250925) (lf 14698586323) (lf 13946306041455445753914) (lf 15906250925)) (node (lf 1499191) (lf 9224371956933029675162) (lf 3326229) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeaa3a4c2a70755 0x16da3a5c2ad0862 0xdcc1d6474d8ae6 0x165428d838e8e9f) (w 0x1d4e28d85b68ea3 0x1d5602c8061001d 0x16a62d685290b51 0x12322d6c2a70761)) (q (w 0x822243c4870a56 0x42c0b0825d023a 0x176c2f1861d0c72 0x123600385d90bc2) (w 0x14de29b85410955 0x1d5e29a853b0b79 0x15442c184dd0b45 0x1d6e28e820a8eb3))) (q (q (w 0xe6a3aec5230759 0x82a1cdc3a30a5a 0x16042d143a38396 0xdcc1c8475f8aa2) (w 0x1d8e2b183bc8ec3 0x2e40074765817a 0x14d41e040b9816a 0x8440a043bb8776)) (q (w 0x1aa431743c1834a 0x18be26e87048a6b 0x1c5a396c4dd0e59 0x1caa3b3c3d907be) (w 0x1c7e3b3871f07ae 0xeaa3b3c0a50739 0x13743af476986e6 0x1bb637686f70dea)))) (q (q (q (w 0x169a3afc6b50cd9 0x151c2b7476b8b02 0x1dbe07d80da8edb 0x120a3b8c26d02cd) (w 0x1354241477389ba 0x1dde15e84ae8eeb 0xef23bcc2bd077d 0x146c2d9477b888e)) (q (w 0xe623bfc3ab0efb 0xf6c39e47818516 0x16042d247838e46 0x1d9e2ac87668f0b) (w 0x16da3c3c2bf0775 0x17343b5478984ae 0x1e2e30080ae8ed7 0x8223c6c6010161))) (q (q (w 0x11ea0cac199032a 0xf6c36e419986d6 0x72c0f9478f8dae 0x15342a387048f23) (w 0x1e4e26e85a88a9b 0x19ca2f4c5e90c0d 0x58417c863d0d1a 0x1e5628181668c0f)) (q (w 0xcc619683310efd 0x18fe0b085ed0c7d 0xeaa3bfc37d0739 0x11643b247978ea6) (w 0x180e35786028ecb 0x1e6637382190df1 0x1e6410e82170dd1 0x1e6e10c86d48f33))))) (q (q (q (q (w 0xc54177479d8da2 0x17b4304479f85da 0x16a23d0c0af0c13 0x98c0b347a389c6) (w 0x1e961b9839284c7 0x16da3d3c4470775 0x160c1ff47a98af2 0x1eae291839287ff)) (q (w 0x11e231ec63d02c1 0xc023d6c0fb089a 0x145a3d7c3ef0636 0xeb23d8c4e50386) (w 0xfc42a247b38ea6 0xbc418b839a8f6b 0xe0418087550516 0xa441cf428b86fe))) (q (q (w 0x3a145c28b0f6f 0xa2c3dcc0a3013e 0x1eee03180da8517 0x1ee41cf87af0739) (w 0xfdc2dd858c8f5f 0x1ebc1de47bd82ca 0x14ec2e347af86fa 0x16623dfc4590eca)) (q (w 0xc6424147c18ae6 0x87c37c47c3862a 0x137c28847c58436 0x1f2610d870a8f8f) (w 0xe740f1859f0a89 0xdf43d780d1016e 0x167e12b820881a3 0x7ba3e5c2410f81)))) (q (q (q (w 0xfe422e47cd8396 0xfe607780e70676 0x128c02282b90515 0x162e2c585448517) (w 0xeaa3e7c51d0b31 0x1d7c35247d18866 0x1f4e27b875f85f2 0x1e223eac101029d)) (q (w 0x10cc2cf87d78a3a 0x1f6e0e582088fb3 0x17823eec5810b79 0x1f7e00386390d5e) (w 0x59a3f0c2810905 0x165a124c2490496 0x6c0a847e389b2 0x17742ef878a8fcb))) (q (q (w 0x93c10445df800e 0x1f9e1b987d08f17 0x120a3f4c281071d 0x13a424247eb89d2) (w 0x3a411a826e8fdb 0x17b42f5426f81de 0x17b604a83948bd7 0x1fbe2b984d90b29)) (q (w 0x26a3f8c18102cd 0x74c1c78391050a 0x176c2fb82090a46 0x5dc11d81610c6a) (w 0x15cc20585950b32 0x1f841c747f384ae 0x176c32982868fc3 0x1fde17c866b0feb)))))) (q (q (q (q (q (w 0x16521fdc3fb0a89 0x95c3ed47f98ae6 0x1ff628e82088ff7 0x1ffe0e5811b0b3d) (w 0x15ba400c34f08dd 0x139c18048038a92 0x201628a850f066a 0x5fe28a817f0a19)) (q (w 0x16fc1d985290add 0x56409e43b38b8a 0x16240b34159833e 0x20260e5820c900f) (w 0x1a405c34708dd 0x120a2f0c5e30bc2 0x9408c45e38a92 0x203e31f86ac901b))) (q (q (w 0x136a408c30d0b29 0x19ac2ed88138d36 0x4c40b3481585f2 0x1f7e3ef8160902f) (w 0x7c240cc51d03e1 0x2076120881b8396 0x82231cc63902c1 0x19bc17c481f8a42)) (q (w 0x208628d85988cdf 0x174c3a34823871e 0x2440f148258b9e 0x13ae27584848123) (w 0x1a413c51d0b6d 0x17622edc5db0bb2 0xec22ecc0070fea 0x10ac23547f58152)))) (q (q (q (w 0x161c22985c69053 0x20b62cf87369057 0x20be36a87d90dc9 0x16fa418c373075d) (w 0x94c40748338b02 0x16cc2db819b09ee 0x72c2cf872e906b 0x20e614d8488906f)) (q (w 0x1f8a41dc43308d5 0x2a41fc47e38482 0xfe6104820d049e 0x1fd23e7c7cf03e1) (w 0xfdc22e47f5853e 0x1bda2ddc33b0b76 0x171a377c6ef0866 0x174c382483d84ca))) (q (q (w 0x1f9c385483f843e 0x1f6438347e78fb2 0x1c1437f833b0fba 0xf7c3e2821f058e) (w 0x46c41f856f07a2 0x129c25180450aba 0x2034241454d8a9a 0x1fb627487ed107f)) (q (w 0x2c08c829d0911 0xc042c1854503c6 0xe0c18048418fda 0x3443f688411087) (w 0x88409e816302ca 0x15741e882c30ade 0x79425284a3008a 0x1452068c21b0a9a))))) (q (q (q (q (w 0x88409e819f0ba6 0xcd410d84a70946 0x34602280d1058e 0x1f403d805b00d1) (w 0x117c0e583f88fdb 0x20be417873687f3 0xa7c3f382bd0db5 0x15bc2e4828b105e)) (q (w 0xaf4251855d07be 0x34608d821b01a2 0x34441287ff0e25 0x1512068c54d0436) (w 0x3ba049c0e30126 0xb1c0d381a50676 0xf7c06b80d5027a 0x3442b7822107a2))) (q (q (w 0x86c25180450aba 0x72c41640d18a92 0x46c1e880d58e1a 0xe0c1c280e281af) (w 0x69407880d5077a 0x88409e8165034e 0x86c022811b01ae 0x3562ae842b0866)) (q (w 0x35e2b987890da9 0x35a145c3df058d 0x35606880d50436 0xfea049c58d0125) (w 0x4f2049c09307fa 0xdf41de40d78442 0xff616187ae87f7 0x2d407681e30125)))) (q (q (q (w 0x4f40b281a7034a 0x163c10d822101a6 0x1294022855d03ca 0x24e06a854901a2) (w 0x78c11081650279 0xfd405d80b50a8a 0xedc19d85bb08ba 0x157406a8093008a)) (q (w 0x15240f2845f094a 0x2d60dd827e8127 0x34e12080f90d9e 0x2441da87bd0a89) (w 0x59405e80e701de 0x794252811b07f2 0x2460d281a70e2a 0x1bdc04880f301a5))) (q (q (w 0x157410d8221027a 0x1524068858f008a 0x162441e40918126 0x34e0d380728127) (w 0x4f206ac0f50d79 0x242076c2210436 0x6943df40918b9e 0xf4410d8221027a)) (q (w 0x4f40c587f283c7 0x46c10d87c50442 0x87c37d8707008a 0xff20f1c04503c6) (w 0x78c37e854b017a 0x157415e83d1043e 0x24406884a7008a 0x1f642e7870681a3))))))) (q (q (q (q (q (q (w 0x46c3e2821f0dfe 0x35a048c0d10122 0xa2c2b740d1808a 0x16fc2e285290676) (w 0xcd428a40d78766 0x200c1e883df058e 0x86c068819f008a 0x157425184a70122)) (q (w 0x1cf41ee88028123 0x35c0d280ec81a3 0x11da068c04501a2 0x7d206bc40101e6) (w 0x157406840ed8202 0x34604884a70946 0x34404885d70e79 0xa2e19a847283c7))) (q (q (w 0x34606885cf03c5 0x98406180e101e1 0xebc28f849a8187 0x12fc24084ae81c3) (w 0x11342e041e38aba 0xed635a86548767 0xede27784f10c0d 0x12821fac51f093d)) (q (w 0xd8423d43f9824a 0x15cc2d943fd8842 0x128e1ad847888bb 0xeba252c44708f1) (w 0x12dc38e44a787ea 0x13742d2454b8976 0x162629c85be8a9b 0x12ba2c6c5eb000d)))) (q (q (q (w 0x16ee24084bd0ace 0xeba2f5c04d05c1 0xa9c2504655854e 0x1bfe26885168dfb) (w 0x1d8a131c26904c5 0x15c42d54269888a 0x1ebe24084a88ec7 0x201a3dec5730b69)) (q (w 0x1efe2e285c10a06 0x158427d80930ee2 0x168c29c848a8f8b 0x59c13285c08fcf) (w 0x14c42e247f3900e 0xf406945c38b86 0x13ae2a784ea81a7 0x1f9a2e2c5551071))) (q (q (w 0x10e419847e78a9e 0x179e2f380068663 0x1a2eec5dd000d 0x18d40b040078bca) (w 0x18d631b81608bcb 0x7520b0c63b02c1 0x19140ea46378c86 0x18ee33582f883ab)) (q (w 0xbe2321c66d05f1 0x19cc17c46458ce2 0xbe633a82f88cd7 0x11fa336c69508fd) (w 0x1a4c23f46718d32 0x19d634b847e8ce7 0x15fa23fc69108fd 0x1aec2bf46918d6e))))) (q (q (q (q (w 0x1a56359857e8d27 0x19222bfc6b90afd 0x1ac431446498d62 0x197e358865e8c53) (w 0x18ea2f2c6b10bc9 0x1ac423f463b8d62 0x187e35a861e88ff 0x177234bc6b50d39)) (q (w 0x1ad431a45dd8d6a 0x190e35a86428c6b 0x1a52339c6b50ce5 0x1abc2fc46958d6a) (w 0x188635786208bf3 0x195a316c6af0c59 0x1abc33146578d5e 0x18de35786368cc7))) (q (q (w 0x188a336c6af0cd9 0x1aa432c46238d52 0x199635486648cb3 0x582003c6a9000d) (w 0x1aa432241618d52 0x17ce34685f28c8b 0x18322fec68d0bf9 0x1a3430c460d8d1a)) (q (w 0x196e346865a8c33 0x19ea333c68d0ccd 0x1a34345467b8d1a 0x179e34685e68d17) (w 0x189a335c68d0cd5 0x194430746278ca2 0x18ce32886328c1f 0x17fa2fac6510be9)))) (q (q (q (w 0x194430d45ff8ca2 0x194612086e28c37 0x1a360e781cd0fbd 0x13441b5829505e1) (w 0x4cc2b484ae8d33 0x16140e1824c8d3b 0x13742d485a30a2e 0x1432354c4d30a9e)) (q (w 0xc02357c4df06ce 0xbba358c43f0892 0x1c0a359c36b09ae 0x143a35ac6fb054e) (w 0x1782264c4c909f6 0xeb41d8837b0552 0x11241ad84708d6f 0x1aee27685b48d73))) (q (q (w 0x17023d5c7ab03e1 0x49424e47ff8b02 0x209621787a89007 0xe3a416c1d30415) (w 0x10bc235482f8806 0x11643ff48398806 0x1ffa420c563107b 0x113c18048458ac6)) (q (w 0x91c0b08646908f 0x191e21585b6848f 0x1e02424c125093d 0x48c10647818846) (w 0x1e1e06587869097 0xeea426c1d10a49 0x15dc2cc484f88ae 0x214e2b185c690a3)))))) (q (q (q (q (q (w 0x32e06280cb001d 0x21560c781910b69 0x215e0c781910b71 0x63c0c687fd10a9) (w 0x19de31d86768ffb 0x1ffa42cc5cb0fb9 0x172c422485b84d6 0x217e290849e90bb)) (q (w 0x21860c7818d041d 0x2142431c16d0b39 0xcc24f48658476 0x11642e048678062) (w 0x21a62c0826b0ac6 0x1452435c4590e8d 0x15ec2db486d89f6 0x12a2438c25310df))) (q (q (w 0x21ce27d84c7057a 0x20f62b185cb1079 0x10d423683270b65 0x21de129827a90eb) (w 0x3a43cc4590e29 0x5c0a8487b804a 0x21fe18682f890fb 0x171a431c16f10c5)) (q (w 0x1a9c27b488189f6 0x22160e285129107 0x1f72443c57b0b69 0x13943c248898a02) (w 0x2212125c5530496 0xc243a8488589da 0x5dc40a4751860a 0x223635684f69117)))) (q (q (q (w 0x12aa447c5750b31 0x21da448c4c709f6 0x6dc31e48778476 0x96413e48938362) (w 0x225e2e5824a912b 0x171a44cc64d04bd 0x98c2e0489b8a72 0x22762c085cb0496)) (q (w 0xe3a44fc8710c0d 0x1f5c10548a186ea 0x228e1b8838e8faf 0x2296054829f0775) (w 0x229e26382bd05dd 0x22a61ab83630601 0x1fca455c5850b49 0x92c42287dd035a))) (q (q (w 0x92427285a48497 0x47c0a9484582ce 0x22b613687be823f 0x22be21a842f0cd5) (w 0x22c621a842f0cdd 0x1c8a417c375105d 0xcf42e348b388b2 0x2a414f83c2916b)) (q (w 0x22e62058712916f 0xeea45dc2b70601 0x95c3eb48bd857a 0x12a40d4813c8faf) (w 0x4940a741a9895e 0xa3c1b282e8917f 0xe14007405d80ba 0x140c13685be851f))))) (q (q (q (q (w 0x156c2e7856e9183 0xe5e1cb81fc9187 0x1a82462c0350561 0x231e26d82870cb6) (w 0x23261c881770032 0x232e12a81290411 0x233619383230935 0x12aa439c56310e5)) (q (w 0x165a068c4a901a2 0xcf416448cf8482 0x234e2f2881291a3 0x4b246ac34f08d9) (w 0x13742d548d7815a 0x3a40d5807291b3 0xc7c03441ab81d6 0x1dc03e817d0042))) (q (q (w 0x1a601d82c88043 0x1de1e580bd0ef5 0x121a0bec4d9090d 0x3041de477b89be) (w 0x237602c800e91b7 0x237e1de833b0591 0x238637584b50de5 0x3ba471c32b0565)) (q (w 0xfd43a4407380e6 0x138408a848487eb 0x12a404884aa91cb 0x239e24084848123) (w 0x23a625f84810bc5 0xe6a475c37d077d 0x120404848ed8522 0xcca477c55d097e)))) (q (q (q (w 0xdac28b43318662 0x33e06788ea8667 0x23c6121886304fd 0xf1c479c36b08f1) (w 0xf941f48390878f 0x23d62b9852487d3 0x149247bc1250419 0x140c2e148f98396)) (q (w 0x1d9e1ea876691f7 0x175447ec36f08ed 0x22062b0888091ff 0x16f2480c2b90951) (w 0x2132481c56109f6 0xf143b249058452 0x110c145490786fa 0x13742a785a28517))) (q (q (w 0x170a485c5811213 0x1eb2486c5010892 0xce407747ad8ba2 0x24462b383be921f) (w 0x1de2489c1850231 0x11342e147798ace 0x140422d85c2922b 0x2466310810a922f)) (q (w 0xefa48dc5811181 0x1eea48ec3bd0676 0x15742b747bb81f2 0xe7418d839e923f) (w 0x248e0dd827c9243 0x15ba492c5730f11 0x24a62ae8927898a 0xef2495c41d0735)))))))) (q (q (q (q (q (q (q (w 0x210a496c3b90086 0x1e7c1df83bb066e 0x1042af83cd05de 0x1aec47742ef8072) (w 0x175c2b743cd8ae6 0x12121e4c55f0792 0x152449346bb89ba 0x10cc49248438aba)) (q (w 0x1f6609287d8924f 0x1e023dbc5550f6d 0xafc3cf47818aa2 0x24c616082ec925f) (w 0x24ce298853b1259 0x1e1e1ed84470f0d 0x22aa476c0a511d9 0x68428948ab89ba))) (q (q (w 0x1a660308698926b 0x12221c0c3810f6d 0x112c23949378902 0xffe21e83fe9273) (w 0x9e22a6c54f0a99 0xaf4258493b84ae 0x95c105493d8ace 0x3aa4a0c1cb127f)) (q (w 0xbbc0d440eb849e 0xe143bc41e383c6 0xaf42af81e285df 0x246a0f1c4810996) (w 0x172c12544cb8b96 0xa4424084828497 0x23b61eb88ec8ef3 0x1dfa48dc40b071d)))) (q (q (q (w 0xef23bfc0a5078a 0x8524a1c38308a2 0xd8c1784945849e 0x25261c183bc928f) (w 0x120a4a5c53f0905 0x14b429f84891226 0x25361b582f09227 0x85204fc09f0701)) (q (w 0x17543c9438184d6 0x25462b58214929f 0x160426e85cb0b45 0x15ac1fd49538a9e) (w 0x9ac2e587fe87f7 0x10042d549558aca 0x2226224888892af 0x18c24acc62d025d))) (q (q (w 0xe024adc3530cf6 0x120443943818aca 0xef4162828e90e7 0x1f7a147c5670776) (w 0x232c10682510106 0x158425447df8412 0x13ec2b084b092bb 0x96c12e860692bf)) (q (w 0x178c0c0880c92c3 0x1e4c2d18539090a 0x1a722f1c5d309ba 0x2642c6480d8902) (w 0x102c4114963812e 0x10641c183fe92cb 0x259e11a80e287ff 0xd861aa83610601))))) (q (q (q (q (w 0x168c0c4822f02cd 0x1a340f841898b4e 0x1a364b380e88b4f 0x177a4b4c2450b31) (w 0x7d40e581cf0036 0xeea4b5c38d03e2 0x20324b6c0c10796 0x5d4469480d8986)) (q (w 0x25be2cc85970622 0x1884056884b0215 0x25c631e86390bce 0x7bc4b9c1750b39) (w 0xd41d74975848a 0x1eca4bbc0ad041a 0x1a9a3d9c2570866 0x1df41d649798cc6))) (q (q (w 0xece2b083b28efb 0x21024bdc11509d5 0x15844194841849e 0x17d4028497d89f6) (w 0x260618682da92ff 0x16ca18ec31d0539 0x1d824c1c5730866 0x136c2cb49858816)) (q (w 0x26261678468930f 0xb1a4c5c75f09f1 0x263634e84ab067a 0x24220ccc3db0331) (w 0x153c46c498f8baa 0x153246cc38f0802 0x19406d49918b96 0x265619b847a9327)))) (q (q (q (w 0x1f424cbc3070829 0x21d643a83230a36 0xbba4ccc34708d9 0x9414e42ef816e) (w 0x138c1b385169337 0x3fc1b78478933b 0x25f62e5897c933f 0x1dfa04fc3d7013d)) (q (w 0xf3c177477f8ab2 0x1ae62e886b885df 0x22aa048c55d0121 0x15ac06748ab8a9e) (w 0x1a661ed8698819f 0x22723acc41b0eb1 0x15242f1489d8aca 0x21162a988448bc7))) (q (q (w 0x12b625685330961 0x1d42258c4cf0bc5 0x158c12545e3881e 0x100c20482f88497) (w 0x23862a588e08ea3 0x16344d0c6710a49 0xaa415380ab0406 0x80e1d583ad0e9a)) (q (w 0x23f24d1c5cd0fb9 0xc6c4cd48fd8ba2 0x216a4d3c485134b 0x89c104485b8aca) (w 0x207c24e49a9844a 0x26ae0c8818f103f 0x267a4d6c2a70935 0x1c4a4cfc4450796)))))) (q (q (q (q (q (w 0x29a4d7c705042e 0x10ea006c00d0012 0xf0a4d8c6430d0a 0xe3a4d9c5630706) (w 0x17644dac2f9080e 0x74c10649b78b1a 0x20441c749b98156 0x17dc04d4811881e)) (q (w 0xc9416f49bb8bb6 0x4323b4c2a10ed2 0x187408649bd82d6 0x26564ca8474937f) (w 0x26ea2e4c5c90fb9 0xf0a4e0c0ab015a 0x11da4e1c563088a 0x16624e2c3550892))) (q (q (w 0xc405849c78486 0xeea4e4c20b0412 0xa3a01bc0370076 0x2e0058447018a) (w 0x3162bc84370b65 0xaca4e5c75b0b69 0xd7418049cd8cd2 0x173442d436986d2)) (q (w 0x11b4183846a939f 0x157c2e9876c93a3 0x179c318812c8abf 0x274e10c87128edb) (w 0x265c4eac6450d01 0x275e155849e932f 0x120409984c30955 0x14441a1807893b3)))) (q (q (q (w 0x144203cc4e50306 0x17ba0c1c18502f2 0x179c31241858bb6 0x156c2e449db8216) (w 0x277621c85b88b93 0x1a444efc4330b71 0x15743a146918a4a 0xd8c28649e18ab6)) (q (w 0x163417c49e389c6 0x9fc128889293cb 0xa8416d49e784f6 0x148424e49e98692) (w 0xef24f5c125041a 0x31e1c2856b018e 0x36a4f6c4dd0a2d 0xfea01bc0bf006e))) (q (q (w 0x19f420843fb8182 0x5c4ed44118c76 0x1f6a4f7c1ef03e2 0x258430387bd032e) (w 0x91411e840f080e 0x10e415083aa93e3 0xaa44b1867093e7 0x59412649f5854e)) (q (w 0x58444c416582c6 0x27de04189ba9133 0x27e6218842d0cdd 0x27924fdc19109ed) (w 0xf5c1cd49fd8506 0x27624ffc2930146 0x102c1c849d98ad2 0x280e219874c9403))))) (q (q (q (q (w 0xaca502c4bd0955 0x19ba503c66f0cc6 0x4941044a098cda 0x283609281529417) (w 0x2022505c1cb1415 0x15842df4809824a 0x27362c689cc941f 0x12123fac7f50429)) (q (w 0x19b4292483f907e 0x284e2d885249423 0x9ba50ac0ab0759 0xfc1374a1781e6) (w 0x209c104426f8086 0x18ac0b886349433 0x28761d4820e9437 0x287e11c823f0c7d))) (q (q (w 0x217c2cf4a218ea2 0x15ac03b4a23824a 0x90c303407786fa 0x1e362ee878c944b) (w 0x1432513c10702a9 0xa9c1fa4a298ba2 0x6160c2805087eb 0x129e15780ad094d)) (q (w 0x1652515c12507e9 0x822516c575080e 0xeea42fc12510be 0x3cc13e4a2f817a) (w 0x28ce2158a189463 0x1a61df806901b5 0x286251ac0970bbd 0x49412b8a23143a)))) (q (q (q (w 0x28de02282c8943b 0x165a51cc10103dd 0x95c2dc4a3b8ae6 0x28fe1b9838e947b) (w 0x26b2520c405076d 0xb22521c7490a3e 0x4042454a45807e 0x29260e681ee948f)) (q (w 0x292e21a84ef0b65 0x224a526c49902a1 0x19dc1a94a4f8bce 0x18e409185e08cef) (w 0x15d41f2859494a3 0x15dc11e85968aeb 0x2956204846e94a7 0x18aa115c22b01bd))) (q (q (w 0xca416d4a578c6a 0x295c0964a59864a 0x964129863c94af 0x29761b9881094b7) (w 0x9e40aa810314b5 0xbe252fc1bb009a 0x146424e4a618656 0x299609289b894c7)) (q (w 0x18e2533c04d05bd 0x5143ed4a6984a2 0x129a536c27914d7 0x49c4eb4a6f8256) (w 0x1f6c0a281ee93af 0x1c3024a7184f2 0x102c2cc4a739392 0x29de142839494eb))))))) (q (q (q (q (q (q (w 0x3a2491c0f51245 0x153c242403f807e 0x93c08d87da94f3 0x29f604c85e094f7) (w 0xacc017803502a5 0x2a0601989f694ff 0x2a0e1b9874f0756 0x5524e7c44d139d)) (q (w 0xca41d74a858036 0x1ffe2e687fe950f 0x2282544c5d9071d 0x197417c828707ca) (w 0x54c01588309517 0x2772546c127055e 0xa1c3fb865b14b6 0x197414389b4951f))) (q (q (w 0x2a461f38524936b 0x10e41d5832b08b9 0x191434084129527 0xcfc03582ca952b) (w 0x104a54bc2eb00fa 0x113447e4a9985ee 0x9ac2e885c29537 0x1c4c3a384fb089a)) (q (w 0x2a7e4fd8886953b 0x18e2550ca5b0872 0x223a353c6a7153e 0x100c337488f880e) (w 0xeac4e8846b0646 0x4ba54fc37308da 0x2a8e0a88155031a 0x104a552c03502a1)))) (q (q (q (w 0x15c42d94aa78cfa 0x15dc4c34aa98b56 0x18ec303869b130f 0x75c1c04aab880e) (w 0xe062bb859683af 0x4340a9815d025d 0x2a9a556caa3137a 0x261a553c63b1556)) (q (w 0xc341c749878476 0x2ac612b85b4955f 0x2ace48485810dc9 0x2ab255ac57f0a49) (w 0x17742f3862b0c4a 0xbe414189cc956f 0x95c50e820f0246 0xdcc1d78329086e))) (q (q (w 0x5444de81529573 0x2af60b881549577 0x2afe00a82d30bb1 0x95c4e58499041d) (w 0x17744e686850876 0x273c3834ac18652 0x2b0e37c87050e02 0x2b1622e832b0c0d)) (q (w 0xbe2563c2ad0c0d 0x10dc21c857314ba 0x16e41f38a609593 0x29862f38a5b0b6e) (w 0x11743a6819b1589 0x1c244e78722958b 0x2b3610b870e9597 0x2b3e263836b05cd))))) (q (q (q (q (w 0x662568c2170da9 0x85c3844ad381f6 0x2b4e2e88ad295ab 0x12542924ad78dae) (w 0xbdc1f380c50566 0x197c33f841315b3 0xa1c04386530cae 0xeac019830b0bb2)) (q (w 0x18743168aac95b7 0x1bfa56ec63b0cde 0x2ac55646ff89ba 0xbe431386330b1a) (w 0x2b7e15082d3054e 0xb4c15382031559 0x18cc31385730fee 0x2934503420385f2))) (q (q (w 0x80c14280150036 0x80e203845d0656 0x293629282051575 0x19c430e86331559) (w 0xa9c2928ae188fe 0x177c56d808705a6 0x2b8e1d580330f12 0x2b8c1f38adf15b5)) (q (w 0x1d3c1d580330616 0x2b645634adb86e6 0x18ac31c8637025e 0x238c2dc46378c6a) (w 0x199c31b8257143a 0x63443881b71126 0x5400d815502a2 0xc2c56d8003050a)))) (q (q (q (w 0x1d3c1b983ab0066 0xeac019830b0406 0x2b0a101c74f06e6 0xcc2ec80ab15a2) (w 0xf9c56e46378616 0x2adc0438ae10a4a 0x18941f38a4c91c7 0x179c17c8a4d8ce2)) (q (w 0xa9c47180ab0b1a 0xdcc31b82a105a6 0x242a31bc0330616 0x1c14383890b8b9a) (w 0x17a40574ac78e02 0x1c8c3c18ace95b3 0x2b4c39047838e86 0x257a485c7831216))) (q (q (w 0x1cf439c895f8982 0x4944858acf8e36 0x54408d8ac715a2 0x18dc14280150036) (w 0xa7c14084010e9e 0x18de10183730756 0x5740c9810d029d 0x1644449827904be)) (q (w 0x11fc31385250aee 0x194c32e865b0c92 0x176414382ad010e 0x1926019830b0fee) (w 0x101c303823b154d 0x2a9e11d83809217 0x1a5e34b89870c69 0x242c1568aa30c56)))))) (q (q (q (q (q (w 0x5540a8818d036e 0x261e18580150036 0xa8416982a711c5 0xc2c1b989870c92) (w 0x1762324c4070066 0x2afc15381250fca 0xa1415089e48fcb 0x2b4e1ed87ba93cb)) (q (w 0x46c5678ad70f05 0x27942ec801b02a2 0x19240558abf0fca 0x10041018637080e) (w 0xe441c9830b0502 0xdcc1d58033053e 0x189c55642038e9e 0xa1c329865d0c52))) (q (q (w 0x16342f38a4c8c53 0x2afc1b9828513ca 0xc2c01980ab0fca 0x19262c68a608c6f) (w 0xcac236827513b9 0x21c40d886070646 0x25664ac86388f07 0x14923c1c1b70f05)) (q (w 0xc0574a4d8452 0x29863a887f70c12 0xa84169863711c5 0xc2c1b98749050a) (w 0x81c4ee46378066 0x281c00d832b02a2 0x2ac3f28abf0bb2 0xc2c53048e38066)))) (q (q (q (w 0x25fc32e49dd8806 0x2a12314c2870c52 0x3d4314897f802a 0x27743a5832308da) (w 0x18dc47180330f06 0xdcc1d5830b0806 0x130417546298e9e 0x1b3c3a1806306da)) (q (w 0x257c3a042eb8e46 0xbac4a987838e42 0x5540a881bb0236 0x1f9455f85d90036) (w 0xa042008ad10156 0x102c019829f0616 0x1304317848285d7 0x153c3a587030902))) (q (q (w 0xc3f248e38e0a 0x238c3fb8a0713ba 0x18dc31482eb0df6 0xeac019830b0502) (w 0x102c201874f06e6 0xdcc1c883930406 0xbae09d84ae8407 0x552314c01110f9)) (q (w 0x27ea31bc011002e 0x2a0c31b81b7101e 0x16e450c832b032e 0xdcc1d58a1d04ae) (w 0x21f61018ad110e2 0x18dc471cad91125 0x29862ef80330106 0x75e37281d70da9))))) (q (q (q (q (w 0x4400b81510236 0x2a163a780a91506 0x1af454dc0fb1535 0x1b32567c6e50dba) (w 0x2b3a54dc73b1536 0x100454186370376 0x21f6101887d159f 0x21f20ebc0a903ad)) (q (w 0xcc2ef487d83ca 0x27da56cc3ab15af 0xcc43e838f0032 0x80c3a783730756) (w 0xdcc56c487d83ca 0x6cc31c4ad98e9e 0x82407180ea8367 0x7f40e481d903b6))) (q (q (w 0x7d2071c14f0202 0x209a075c103047e 0x7cc0fa815504e2 0x28d20ecc0150036) (w 0x76432441db8132 0x7661c980eb0616 0x18e4449823f1275 0x2982324c5e10bce)) (q (w 0x28d643880830066 0x80c51a81ff0445 0xdcc1d5887d0ada 0x15e417c487d8e9e) (w 0x28d62dc85b70656 0x28d2530c16f02a9 0x2b6e0d882710c7e 0x16e42bc832b1529)))) (q (q (q (w 0x4bc0a94add8b6e 0x18b414382d3054e 0x96452d86390cb6 0x21c4097cadb15ba) (w 0x279412d87a895b7 0x1e4408185d9091a 0xeac01981cb0156 0xe441c9830b0e9e)) (q (w 0x4bc0f847a986e6 0x21c407581d9039e 0x1d3c1d580330f52 0xe441c9830b0b1e) (w 0xc0ec412f86e6 0xeac0198391025e 0x1922097c74f06e6 0xcc43887fb023a))) (q (q (w 0x2643a783730756 0x4bc0ed887d012e 0xdcc1d5803310fa 0x6455b412f8e9e) (w 0x120426886b48c93 0xb9a55bc48b090e 0xb9e1ed836b09a2 0x1ea63c881070f51)) (q (w 0x2b7616982a71545 0x123256fc25b10dd 0x2b62246c1cb0206 0x2b6a571c0970132) (w 0xc2c3a783ab0066 0x7c41b983910726 0x101c11e8ac495b7 0x2b640e781f115b6))))))))) (q (q (q (q (q (q (q (q (w 0xc2c1d581070206 0x2b161b983910726 0x7660f981cf03b1 0x1d3c1d58033158a) (w 0xcc0ed83730722 0x2b163a783730756 0x1d34122825d0c71 0x2b7c24681ef0dc6)) (q (w 0x2ac3d480990bc2 0x4bc43e8ac50396 0xdcc3a783ab0066 0x14d43a58aa2825f) (w 0x2bc30086050c86 0x5c1c7882f0812 0xcc54180110032 0x1d3c04183730756))) (q (q (w 0x19ac35589fa8a6b 0x49420485b90656 0x5441c7882f040e 0x4400c80170c6e) (w 0x1d3c10185351506 0x14d609783730756 0x21f63a587490fed 0x2b162bd82250b6d)) (q (w 0x54c52d81970b71 0x19ac30382d310ae 0x2b142048403140e 0xcac1508a8e95b7) (w 0x73c0f8887d15b6 0xcc083810315b2 0x100c1c9874f0756 0x7641b983910812)))) (q (q (q (w 0xdcc1d580330722 0xeac01981db0e9e 0x13da0ecc74f06e6 0x1f6c2dc811d0656) (w 0x258c35682571416 0xcc29a81d90f52 0x4bc3a783730756 0x13ec240895c825f)) (q (w 0x177a29ac4bd03b3 0x5523d4c033020e 0x73456b801511c6 0x1ea601987a903e6) (w 0x1d3c1b983ab0726 0x153c26e848a90fb 0xf9c292847d0502 0x2a743a048e386e6))) (q (q (w 0xb9c3904a8f854e 0xa04471873b151e 0x238e1208101053e 0x18ec32c82a1050d) (w 0xc2c209867d0d02 0x238e12088e30d03 0x2a3e15082a71411 0x1fdc32982ad08fd)) (q (w 0x16442928a8f050e 0x2ad254ec30b0d02 0x2b661508a8f0cd6 0x73c0f988e303e1) (w 0xe441c9887d0006 0x4bc10183730756 0x103c203866e90fb 0x6ce0dc81b291c7))))) (q (q (q (q (w 0x137424584810dbd 0x134424341b98a9e 0x6140a84adb89ba 0x178431c81b3031a) (w 0x292611e8a488367 0x192615382d30c91 0x21f254cc2f31531 0xc1c4ad4ae395c6)) (q (w 0x18dc1708aa30376 0xe3c5418011002e 0xdcc15082a70c92 0x2b9604185de92b7) (w 0x1d3c1b983ab0066 0x1bec56986be95cf 0x18dc0dd8a850e02 0x254097895b15ce))) (q (q (w 0xcc43e80830152 0x2b8c3a783730756 0x279433a8a9090fb 0x72c1c883930616) (w 0xb824adc2a706e6 0xc1c3ed8a85828e 0xf9c349841304a2 0x72c1b989f50a4a)) (q (w 0x18e2548c38d0d06 0x672569c14f023a 0x224c12a811d032a 0xa0c4f2857d12e2) (w 0x2a444fa838f0a4a 0xa8415384f512b6 0x163435685e706e6 0x17622bec1030396)))) (q (q (q (w 0x25c61c883930616 0x2a22548c1250fbd 0x1a4a544c2f31532 0x122a571c3e70452) (w 0x1e42573c54f0b42 0x25c2574c099020e 0x2ba42f3837312b6 0x2b4574857c92b7)) (q (w 0x224c569457d8156 0x72c0f7823f0472 0x167455782f895a7 0x7b42be888f11c6) (w 0x17842c6837315a6 0x2b44ad8ae90bce 0x1f6a2bec2a10156 0x1a0c5444aaf828e))) (q (q (w 0x40c5484a898b1a 0xdcc54489cd0396 0x5b44d481b295d7 0x494575814f03de) (w 0xdcc0e58a89139a 0x8b412a863882db 0x19d40dd852504f2 0x40c4f38a9101ee)) (q (w 0x18540e58ad30482 0x2736186859c8367 0x17842f383730365 0x2ba44ad857d02da) (w 0x9220b6c0ad0156 0x2adc57385330996 0x132e2a7854d09ba 0x80a2bec20704f1)))))) (q (q (q (q (q (w 0xdcc1d5816d1506 0x2ade43e874f025e 0xe3a575c51d0b29 0x80c55b8019159e) (w 0x4bc3a783ab02da 0x2b620b6c37310fa 0x100c4b581e70472 0xb3c141815508d2)) (q (w 0xdcc1d5803305a6 0xe4c4b1875083cf 0xcc0f3838f10fb 0xdcc1d582a10e9e) (w 0x11b413b896a83cf 0xdcc43e8033059e 0xe3a43ec2a10066 0xdcc43e89899312))) (q (q (w 0x2b6452681f090fb 0xdcc54789e5039e 0x1d444b18393149b 0xa841b984030812) (w 0xeac43e81e6956f 0x26220f3c3730e9e 0xdcc1d581e70816 0x9cc23f869083cf)) (q (w 0x11b432986590472 0xc8c195828703e2 0x277400181cf0e96 0xdcc1d580330f52) (w 0xe3420484030e9e 0xcc055895a8cb3 0xdcc1d5874f0cb2 0x289a32cc38d03ce)))) (q (q (q (w 0x15f2348c5d9157e 0x614569815303da 0x178454f80f50bbe 0xcc04180990bce) (w 0x6163a783730756 0x9d40f78a6b0bbd 0x224c54f81cd0472 0x20c04c85e70bc2)) (q (w 0x6141b983ab0066 0x19641c981e70e9e 0xc14234418586e6 0xe3c04180990bb2) (w 0xeac01981850722 0x5b40f3874f06e6 0xc144da4185825e 0x11a404c89630646))) (q (q (w 0x6142058391071e 0x1d3c1d5803303ce 0x6160b6812f06e6 0x79e38389530e09) (w 0x119c292822913cd 0xb8456c8a8f0cd6 0x254c37242298542 0x15f43c187468afb)) (q (w 0x75c10281250452 0xeac08d829f03ce 0x2a0c008801702a2 0x100409783730e9e) (w 0x5b420584090806 0x4be0c28203071a 0xdcc1c780191505 0x4be09781850406))))) (q (q (q (q (w 0x299a0b6c40112a5 0x11dc3668721068e 0x6162e888fd0332 0x29320ebc1cd1125) (w 0x254c37141e78552 0x75c0f942038802 0xc00081070d22 0xe420ebc1e70fee)) (q (w 0x1f9a101c3730406 0x1754076c23701da 0x1e4a114c4dd129e 0x291a076c4dd01da) (w 0x73c2d581f30a72 0x10044b580af046e 0xa1a32cc54f0502 0x1964000802b05be))) (q (q (w 0xeba32cc30b0752 0x180c32b865903ae 0x10c423089f90cd6 0x1d1c26e82290e7a) (w 0x100418582810406 0xdcc1c8839307d2 0xa0c15489e483af 0x1f7411787948407)) (q (w 0x120c0c085330f7e 0x13742a784d115b6 0x6e2114c5810a9a 0x144c23e84ed0936) (w 0x6bc08083470916 0xac0a9815105be 0x153c1d485df0062 0x7ac56e41b989ba)))) (q (q (q (w 0xfac2ee85250c56 0xebc10189f50552 0xdcc11486d70372 0xa0404b80990856) (w 0xdcc0b6838f0b96 0x6e61ed88f282db 0x4bc0eb816d0dc5 0xbc552416d8dca)) (q (w 0xc4015815083af 0x2a520ebc1d7075e 0xe441c986598616 0x7b452f83528d23) (w 0x80c02481d705be 0x190c3fb89630cf2 0x2641b982f90cd6 0x6ec07b4353812e))) (q (q (w 0x7b452d827904f6 0x6e436b46798206 0xa0c36e80fb0baa 0x160c180435386a6) (w 0x3ec23b835b1212 0x1004097842b0baa 0xc0c36e8373071e 0x10ac1a9838f152a)) (q (w 0x10cc21b84390d22 0x1b8c1b9816d025e 0xebc05585da82db 0xc2c20986810cfa) (w 0x104e055808886a7 0x79c340c0ab075d 0x10cc4fc87f70bc2 0xfa418583530862))))))) (q (q (q (q (q (q (w 0x25dc57483910726 0xb7a0f3c3730396 0xc945448251155e 0x1a3c21d86930652) (w 0x19c4292867907d6 0x258c56981031522 0x176c30885e10bce 0x72c4bb81e7012e)) (q (w 0x1a4a1a9cae906e6 0x12843388525045a 0x2682116c1cb0fb6 0xd4c09746118b62) (w 0x51413c435382da 0x13d41d7822d040e 0x40c0f68a910566 0x1ab433485e715a6))) (q (q (w 0xe3c141842d0866 0x27e44b184310ea2 0x2ba40f380970bc2 0x5161b981cb12ee) (w 0xd4a0f3c4fb141d 0x5160b6812f028a 0x41c07585db1025 0x5b60f881cf03ea)) (q (w 0x181c0248893023d 0x179208fc7f70cd6 0x136c0a9869b0362 0xca41d7802b0062) (w 0x7342cb816d023e 0x7d40f881070a3a 0x128208fc24101d6 0x1a14090843b076e)))) (q (q (q (w 0x19bc32186070cda 0x12840a382de82db 0x8b632e8671050e 0xfa41c8840f023d) (w 0xeba08fc3730726 0xc342ec85df15ba 0x7a428e838d0b36 0x7ac0eb85dd0c56)) (q (w 0x7a604b809906e6 0x178447185df150d 0x25c04c837303ae 0x7ac0f4838f06a7) (w 0x136a0f4c11f06e6 0x13d62ce81eb861a 0x166e351824112ea 0x281233cc3eb0a49))) (q (q (w 0x1a462b0848109f6 0xe340f489630b35 0x136c2ce4693823e 0xb7c143865b0d42) (w 0xca419283af0056 0x40c1c680991362 0x27341b981d703da 0x75c0f687c1111e)) (q (w 0x47c1b9838d0d26 0x20523c1c12f028a 0x10c4216859d061a 0x75c08181ed0f06) (w 0x51408f838d0d26 0xeba349c373025e 0x18143c1c329015e 0xdcc4b1800705f2))))) (q (q (q (q (w 0x2aaa003c0970132 0x10ea3cac40f0362 0x1a143ca827914b6 0xf94205866b0c86) (w 0x97c13d4795881e 0x58430c864d01ee 0x19b434f47a98c7a 0xe04292869f89b6)) (q (w 0x6ec0d887a90aee 0xac01881530942 0xca41978439075e 0x103c20583730f2a) (w 0x149434f85968703 0x7b41c080068d3f 0xf9420783530206 0x47c0f48693071e))) (q (q (w 0x47e1b98145025e 0xc94197858d0459 0x14941d7816d0156 0x40c11e8591153a) (w 0xfa40f8840b081e 0x2ba41c883930f22 0x7a61b981cb12ee 0x17842f3840b0365)) (q (w 0x72c4bb81e9012e 0xe3a0d9cae906e6 0x7a44b181b30b36 0x72c4bb8145025e) (w 0x2ab208fc11f06e6 0x5161d7865505a6 0x6ce143858d010e 0x1f9c0b285850fe1)))) (q (q (q (w 0x18bc2a785a90b46 0xd9c1ad830082cb 0x3ec2c1847703d3 0x59456684011212) (w 0x1c020b2c2810802 0x175456641ed8baa 0x47c215816503da 0xe4c08f89af025e)) (q (w 0x18920b2c3730722 0xb7c55d82870cb6 0xc941d7802b0062 0xeba116c0010652) (w 0xaa40248abb0062 0x8b433587f70c4a 0x10042be43538002 0x26bc1b983910703))) (q (q (w 0x47c09781650866 0x1084444830082cb 0x1c1c2e68ac70832 0x18c40a2459b8e02) (w 0x1b520a2c0830c4a 0x1432349c6e5113a 0x19241d747e7867a 0x192600c83730bbe)) (q (w 0x10ac4d786931585 0x19ac0a286488d27 0xdcc00c828306a6 0xd1c2f586be828b) (w 0xe3c200847711fe 0x7b40dc86fb028a 0x1c0407d842b06e6 0x7b63498439086e)))))) (q (q (q (q (q (w 0x1a4e00c81450fed 0x1c3a35fc5390905 0x2b440f647f18baa 0x59408f812f135e) (w 0x1c1c4aa86f882cb 0xe3a0f6c4330856 0x2b440f643818702 0x47c0978165135e)) (q (w 0x2b1c21c8a9482cb 0xe4c18583e90802 0xfe20f6c3730722 0x12f4241481389da) (w 0x1d0c24084dd10fb 0x23ce2a98953113b 0x23f6194832f07f2 0x2ac41648ff9362))) (q (q (w 0x6dc5508892905b 0x163400d801502aa 0xd4c33582f90d56 0x2874416894f8872) (w 0x23fe14088ff04ae 0x256e0e98a131059 0x5441598205075d 0x163400d8285002a)) (q (w 0xdcc33a895b0a4a 0x540a849898872 0x26864dc858d0036 0x10041f488ff03d9) (w 0xdcc1c883930616 0x26c4194818483db 0x1cec07d842b0e8e 0x19d44ad894e830b)))) (q (q (q (w 0x19ac17c89a1024a 0x7b41a981850872 0xe4c1f484010616 0x2aea0f6c3730722) (w 0x253e09188ff805e 0x2b409188ff075d 0x88a47fc61f0bba 0x5944d7c1ff0ada)) (q (w 0x197c09282b2936b 0x189c329894f1342 0x253e17a8a8b050e 0x224c0aa81010995) (w 0x179c338852503a2 0x160400c82810b1a 0x93c1d944cb8b9a 0x254c265882d0dbe))) (q (q (w 0x195415485810b9a 0x1f121d9c2d306e6 0xecc39c85cb112e 0xea44a78655113a) (w 0xa042a9842b06e6 0x170a1d9c3eb0032 0x127c27685210f16 0x1fca265c12507f2)) (q (w 0x168424585331182 0x40408681fd02d2 0x7441028893029e 0x19c44a985250392) (w 0x154c04a85cd0996 0x18742f3858d0502 0x160400c80830bb6 0x225e2e584ca8b43))))) (q (q (q (q (w 0x13a444987d50915 0x109424081d1040a 0x19c44a987390a4a 0x10ac1c485a1112e) (w 0x16341408553025e 0x2b4041811f0bce 0x168600c8373075e 0x3bc071806d0491)) (q (w 0x2a44367824f036e 0x2aec290804d0412 0x154c04a8125093e 0x38c0808ae680db) (w 0x7441028893029e 0x19c447984810a4a 0x1cf407d806d0e86 0x179c2ec861d0b42))) (q (q (w 0x20c056858d0bb6 0xfac1d983af0152 0x10ac1b982f507c6 0x154c04a811f025e) (w 0xaca036c0190502 0xebc09289b10506 0x199400280ab1372 0x10ec342868911fe)) (q (w 0x47c097837300da 0x1064180406d8032 0x3e406d40e38842 0x13407183e10d8e) (w 0x17641668769008e 0x23f41d780a90106 0xc841798329045a 0x15b4140801900da)))) (q (q (q (w 0x2541b983a50712 0x4bc08f816503da 0xdcc1c0406d936a 0x48c2c6406d80da) (w 0x95c4168ab9041e 0x18d21c0c0191382 0x26ec3528637036e 0x744091811d09ee)) (q (w 0x95c105820f1396 0x185c07b827a8767 0x14942bd8161048e 0x6ec10286a70cda) (w 0x18dc0a881b1036e 0xecc4e08011002e 0x10e412b882d143a 0x1a42123c1ed06e6))) (q (q (w 0x187455d83b38236 0x253c15482d30bb6 0xdcc47f86850876 0xecc4dc43e18e8e) (w 0x2b021f0c74707c2 0xabc32a89b9129e 0xea41f08741024a 0x12f424442af86e6)) (q (w 0x814449814f0202 0x19c4240852503a2 0xf8638285570e82 0xfac1f085d10995) (w 0x16342f386850876 0xebc04180ad11fe 0x1cec2158373055e 0xa04123806d0e8e)))))))) (q (q (q (q (q (q (q (w 0x47c0b281ed0032 0x15c42de42af825e 0x15842e884fb07c2 0x20c3a0858d0bce) (w 0xcbc11683af07f2 0x6415782f30652 0x7b421583730502 0x91c03687470e76)) (q (w 0x7b6097811f02ca 0x17440cc85eb0e41 0xf940c283071536 0x3ec0f6838f0802) (w 0x91c036873b0e8e 0x4bc08f816506e6 0x616240887c80db 0x7b60a1858f00d9))) (q (q (w 0x91e4dc86290135 0x29fa157c0191375 0xc14141846f04ea 0x48c1a983af041e) (w 0x23fc33082af015a 0x163c0b2811f06e6 0x50c097842d0862 0xf8600c838d03da)) (q (w 0x15ee33986950a49 0x1984159828315b1 0x20b41d782510af6 0xf8400280ab010a) (w 0x10c42c7816506e6 0x4bc0f6842d0866 0x80429243e18286 0x2414449857f04fa)))) (q (q (q (w 0x19d44f382470af7 0x10243a8866b0bfe 0xdcc1f0838f08c6 0x10cc2168431023e) (w 0x4bc2c7816503da 0x15ec4d043e18286 0x19ac1a9867513ce 0xe4c23184090ea2)) (q (w 0x47c1b983e10722 0x10cc218858f02ca 0x7b40a1812f085a 0x15ee31489ba87c3) (w 0xe4c20489a105f1 0x26e4253857b0722 0x10c421683e1024a 0xdcc2c7816503da))) (q (q (w 0x7b60a1811f025e 0xf862fd86230219 0x752253c1750219 0x188c23f8525044e) (w 0x15d444784a70c3a 0x640b2869307d6 0x47c11681d7000a 0x7561b98143025e)) (q (w 0xebc29282d315c1 0xdcc3248083010a 0x89e00c8143023e 0x214329847f0a49) (w 0xfac11389b7050e 0x47c09783730d26 0x75400c814302ca 0x89c5728a86844f))))) (q (q (q (q (w 0x50c00c812f03aa 0xac55d41d586e6 0x29fc113c3af0062 0xeba23fc1d7137a) (w 0x199423f8ae50566 0x10ec34286890c3e 0xbd4141830d0ff2 0x4bc1b981d505e6)) (q (w 0xe340a18165023e 0xca411341d58032 0x17dc2fd863b0c46 0x89e00280010136) (w 0x281c54788f51361 0x26ec1d780850652 0x17a43c1447f95ca 0x2a8c31586310c86))) (q (q (w 0x11fc0018011002e 0x27ec2da447f844e 0x14944dd82010c6e 0x19b409186ab12b6) (w 0x238c2ff82470cd6 0xdcc5648573081e 0x50c09783e5023e 0x15ee2bb884c8403)) (q (w 0x17fc32a80830135 0x15fe00c82f90fee 0x75c54686231379 0xdcc04d89bb0bf6) (w 0xeba2d0c143023e 0xbcc194822d15ca 0x198c0928988845b 0x2b3438045fb9342)))) (q (q (q (w 0x80c3f28a068c2f 0x47c097837306a6 0xd4c2fd46238286 0xdcc56488e30cd6) (w 0x4bc21c8437023e 0x17ee20785730286 0x197c315c12114fd 0xebc2f885ef0c6a)) (q (w 0x53c0aa8ae500a2 0x18ac0a9463b83ae 0x140418051075e 0x17942f985fd0136) (w 0x43430e86250cbe 0x3d412182770c76 0xc14186846f0b3a 0x10c408f8693028a))) (q (q (w 0x102c432812f085a 0xdcc48d80190286 0x17ce53285a0828b 0x20b41078123055d) (w 0x554253859c8247 0x188444982d30486 0x27e433587f70c0e 0xabe432842d0862)) (q (w 0xc3423782730b39 0x48c12a82af060a 0x640a289c1075e 0x4bc1b9840b1236) (w 0x53a0a2c143023e 0x90c31a810d0242 0xc3430f88930b3a 0x10ec4d886850d16)))))) (q (q (q (q (q (w 0x51408f812f03aa 0x50c1c7801910ca 0xf8404d42af86e6 0x53a0ebc00503ae) (w 0x189c31f84a70362 0x19542928a8b092e 0x20c04289c7075e 0x168417a83eb0aea)) (q (w 0x47c09781d5055e 0xe3c00c8865028a 0x6411683730286 0x47c0978373071e) (w 0xca44d841d58286 0xdcc4fb822d875e 0x4bc1f28145023e 0x1802157c40f0286))) (q (q (w 0xebc1f0c0af0d2e 0x6c40db890b0652 0x89c15780030c6e 0xdcc0ea83e5081e) (w 0x5140a1811f025e 0x19b433c843a83ab 0x4740b086390d12 0x75c4dd80851372)) (q (w 0x75e4e083af0652 0x223c2ce830d1361 0x21940a281d70486 0x27041d783290be6) (w 0x75408f838f0032 0x75e0a1812f06e6 0x47c1b989c10459 0x4bc1f281d5028a)))) (q (q (q (w 0x8b60eb840f0286 0x8ec2c88a110c71 0x3dc30c8892855f 0xabc34f827b0aee) (w 0xebc102c205040e 0x6ec092890b0652 0x18dc31481b1036e 0xdcc0eb840f045a)) (q (w 0x7540a28143025e 0x90c4b7814e83ab 0x9641298a5b0376 0x125455d87bd00a2) (w 0xebc32a8525092e 0x89c2d089f7010a 0x297423f84390cd6 0x47c21b81450ae6))) (q (q (w 0x2b242fa862706e6 0x1460a1812f03aa 0x18dc0d881b71215 0xdcc349838f00a2) (w 0x10e421b8145023e 0x7542b98a5d025e 0x8041c740518286 0x10e40288381143a)) (q (w 0x47c097837303aa 0x3dc13e40518286 0x53c0268193028b 0x186c32d810d050e) (w 0x19c433a81b10c4e 0x14941218ae1055e 0x5240a241d58b22 0xa1c12f82df009a))))) (q (q (q (q (w 0x58432e86190c9a 0x1284090863f0c7a 0xebc2ef808703aa 0x26c41948325065e) (w 0x516121823b06a6 0x5860d881bb0f51 0x196c07b804d050d 0x54c08686250c32)) (q (w 0x64c4ac41d5829e 0x58413c827f03aa 0x9fa0b0c69f0aee 0x1340a481d581ee) (w 0x186c32d828705be 0x165c26d86a30d42 0x58424d84a10a32 0xa1c53380f68293))) (q (q (w 0x192c32783b50c32 0x6dc13c827f04be 0x21c0a4815f02ba 0xc9419783af0bbe) (w 0x5141a989b10652 0x4bc1f48393023e 0x1441c8840f130a 0xf820a2c14306e6)) (q (w 0x5541d781b1036e 0xc00d8015130e 0x103c1c98353130a 0x47c02883e90722) (w 0x5261b98143025e 0x57611d824302d9 0x9fc0aa804d01ed 0x1e542cb81b702ea)))) (q (q (q (w 0x6cc2928a8f02ba 0x189c319861b0cae 0x15cc564866f0fee 0xd4c0a481450872) (w 0x4bc1f48393023e 0x1441c8840f130a 0x18f20a2c14306e6 0x9f4121814984aa)) (q (w 0x15ec07b889313ce 0x1da43098675009a 0xd4c4b888ff0bce 0x2ac19783f9023e) (w 0x17ec4d88329075e 0x103c4c283e90726 0x50c09780510722 0x8120aec14506e6))) (q (q (w 0x5440d881b70376 0x57400d801502aa 0xca419783af07f2 0xfa41c985fb1362) (w 0xdcc1c8840f130a 0x50c0978051028a 0x188c0428ad880a3 0x9441d784330fee)) (q (w 0xe3c00c89c10246 0x10b421883730722 0x59408f806d025e 0x2572091c14300a2) (w 0xa0c39084c109f6 0x1d0414f84810246 0x644e085f3075e 0x47c1b98391071e))))))) (q (q (q (q (q (q (w 0x1b4219874702ca 0x1440f68143025e 0x49434887408247 0x26820a2c7470236) (w 0x514123839306a6 0x48c20487510bfe 0x1b42188433085a 0xdcc0f6805102ca)) (q (w 0x1460a1811f025e 0x258c036c1cb12ed 0x19426b894c823f 0x4be4ba89ee8247) (w 0x134c08784e1090d 0x54613688fa828b 0x218208fc373023d 0x20b413e85e1015a))) (q (q (w 0x23c431e415d84aa 0x25c0e5812e82c3 0x582097c24100da 0x28e4243416190ca) (w 0x5962cc84d90a3a 0x4b20aec15d02c1 0x20b44dc82550afe 0x17e4316809b000a)) (q (w 0x64216843113f2 0x7bc4ba891882c3 0x1664186851d13f2 0x1bd437382410b3a) (w 0x6ce08f816082db 0x1c4c0ebc2410b39 0x9cc3ad41ed8df2 0x2704100ca5d0b3a)))) (q (q (q (w 0xe3c18680190e0a 0x27043ad420586e6 0x2974237859d04e6 0x1bd40b08305061a) (w 0x640f2821d0f32 0x136a0b0c373071e 0x9042cc851d12ea 0x8643cc89d303da)) (q (w 0xbe433586a10366 0x5840b6842d0862 0xdcc1c787610032 0x24c40b41b380a2) (w 0x2a5c2b084fb0d22 0x514032836d038e 0x75c39086cd09a6 0x7b407980f5040a))) (q (q (w 0xc14141830d08de 0x5840b682190366 0xa042158051074a 0x1d841b9838f0032) (w 0xe3c18682008127 0x14740f741b386e6 0x47c43f81d68403 0x1d1c38a81610e0e)) (q (w 0xe3c3b080510126 0x24e218842d06e6 0x8640b64161842e 0xe3c00c809302c2) (w 0x24e02883730ec2 0xd42f28255041d 0x58604d89bb0bee 0x95424b863f0ce1))))) (q (q (q (q (w 0x21441689b90a4a 0x271c4e083af02c2 0x5720b0c9b107d6 0x10ec0d986870d16) (w 0xbd417980191382 0xeba0aec373071e 0xe3c00c83291382 0x5860b0876106e6)) (q (w 0x79404980510f32 0x1d841b9838f0032 0x1504244416d90ca 0x155c26a823703fa) (w 0x1c242ce86e90222 0x5b4141830d02ba 0x2540f2809300a2 0xdcc1c782810ec2))) (q (q (w 0x6ce261893682db 0x1440b6821d0de9 0x126c261871082db 0x26c4194832f090e) (w 0x147428c81ef0202 0x90426c8599111e 0x14437486f903da 0x5b41c782810126)) (q (w 0x4bc1c8420586e6 0x8140b0812f86e6 0xe3c00c809300a2 0x58643283730722) (w 0xc340f681d702b9 0xe3c1c8809302c2 0x264a0aec37302da 0x5ac13c416187b6)))) (q (q (q (w 0x4b20b6c1ef13de 0x83412a81ed892e 0x18f2102c3a90416 0x1b8a113c239047e) (w 0x8b610b815d82ba 0x1baa123c2010b31 0xac37984c105be 0x4041d7849b090e)) (q (w 0x7bc1948325065e 0x1c28e85191362 0x13641868599111e 0x7fc37381d70482) (w 0xdcc1c7822d0502 0x144049815d0ec2 0x1aca003c15d0432 0x1b8a049c3db00ca))) (q (q (w 0x13742434007800e 0x94455a415d89a6 0x21441683af040a 0x1604d89c1000a) (w 0xeba042c0510da1 0x87404242058552 0x48e1ed8122845b 0x12114c5cb0451)) (q (w 0xbe42fc862d023e 0x10c41b989f90cd6 0x8a436b4005885a 0x14436a80050506) (w 0xa04003858f0856 0xdcc1c8838f0032 0x14cc2698482800b 0x153c2c7859b0c5e)))))) (w 0x81605682048453 0x1c02882290dcd 0xdcc116838f0502 0x5800a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,42372834076189521796135840132845183028),(3,623959865427730011800096923733),(5,1040455223477985427),(6,116560313360519),(16,66800826099900788803485832),(27,8191327264454791561351),(31,8191250673024153862279),(40,544992735355641897),(46,7969916788280344584325),(52,40878426359450087458638502489129926804),(54,391858251249393671),(57,549707644132965457773498335366),(59,123709488275639),(60,5132024096773881398442093855252616),(66,756671264831758421),(72,9187550532977523703905),(73,123708548628649),(79,14295834771),(90,32988100558865),(92,1237124),(97,999901933895573646),(98,69826371084375),(99,999917878961954963),(101,14429642884),(103,7969961830873688367239),(104,75264709141079201391853694),(105,113260906021007),(106,9664471073),(107,9445746397715198877729),(112,4058752127208035762198),(113,139103322218702),(117,29140078370836),(118,9445872497404447989780),(143,15089828512194930057237),(145,123708548612265),(151,37782326455726624783900712),(162,13154754729),(164,1819488887966720044),(168,140754602934447),(172,100067437764742),(174,139101375635620),(176,8301940149613870891156),(178,70124929224335269256724533),(182,18740564052033868079972358),(190,127556503502957),(191,1153052362061512877),(193,1071984268623061157),(194,134156258173124),(196,77380587633871626241040558),(202,30239925592079),(204,1153045214430568608),(212,609136625549358428175966994566),(213,67102983767830900373586054),(217,1099005315826131108),(220,1153045214564786336),(234,1297089473267761168),(235,68726725247029),(236,140203303690438),(237,3136189716049103593478),(241,9187518998432269648040),(243,1153061709118496958),(244,15101280465),(245,200118431686700),(246,88859700516782703827542022),(256,67623992074276),(257,27204041057644087159070738),(258,391858252457369607),(275,222105442885678),(277,155037179830299),(278,815218059987574869),(291,563000534983155748),(292,139100905971886),(293,1148557008100319413),(305,140200551833772),(308,9408852906269715611798),(311,76774980796214072717869191),(325,68010194893611054185111712),(327,8523395679932774531204),(371,123708548628676),(373,74357498236005667501957255),(375,127008023060627),(380,224306412503116),(398,1067469673342738564),(408,38387453479846891496267846),(409,9445795942809799827632),(432,123709689569481),(436,123709689569425),(459,604181540181999570305777287332),(461,990910679573102740),(465,34088551882774),(473,17114652711),(475,38387490413869084560539692),(477,999917878962077846),(480,126456656355462),(483,9445746397715669524640),(484,1121530463204942039),(486,9187518950048657055806),(506,3837386689776091471910),(508,4058752127206894788649),(509,999917878962200759),(510,77380587521266241387438240),(511,1139534415481462938),(520,3542193746401240399948),(521,26297162090371741957390355),(558,69827377872990),(579,129757942939812),(582,2576009637333004807194080471728132),(593,9445746397715736682656),(594,9445746394417134698656),(598,1071984270166769830),(600,1139547609687818408),(612,9445881513402145570985),(613,633902377325937933076073472041),(629,1139538264241578148),(634,13429792686196140769324),(666,17114652870),(667,1071984270166614182),(677,1035937873579024425),(678,140754468946108),(687,1139547610493419735),(698,68726725271643),(702,16980344958),(708,9445881518900173889726),(709,74357940935341590908985522),(710,224851335888900),(719,69822679760934),(723,18135842856281024290144260),(724,1153060608667254972),(726,463922444504735766),(733,127008023036070),(737,1153061708313116862),(738,1044959372659425413),(740,1148557009912447198),(748,2804229396311381688324),(749,213856219611140),(750,216055242866692),(752,218254266122244),(753,68725181653069),(754,213858904293420),(755,222652312633348),(756,3318039),(757,3837283095438514528273),(758,81919790981188),(766,3318037),(767,3350805),(769,3252503),(771,3320765255823988736044),(772,3350807),(774,3318043),(775,3350811),(776,123315119533106292343693362),(779,123151745204276),(783,3219749),(784,3252517),(787,3350821),(788,468396903785209861),(790,3252519),(793,3350823),(794,216057927548972),(795,468400752277233669),(796,217707194990636),(798,222105241501740),(799,224854020571180),(801,216060075294796),(802,220458121805900),(803,122604070322238),(808,16911933493),(810,463918595878494230),(811,3252549),(812,4575224926977527496773),(813,3318085),(817,3252551),(819,3318087),(821,222657145061452),(823,217709342736460),(824,27381252195),(826,27112816739),(827,3542180230654153293840),(829,3318097),(832,391858252256043027),(838,67103426629303556386209934),(840,17114652838),(844,15101141125),(846,8560329705973257527465),(852,9445872497405254336681),(855,1153052362061652173),(856,140202833862860),(857,8302007721203017785480),(858,8486403092793753395252),(859,14647138180724011745284),(860,1148541614803321039),(861,1139544861714432164),(863,1130537662728175812),(886,77379369779402714336886824),(887,9371909852130196578344),(894,4058752127208035786790),(895,1153060606788051120),(911,119305065365576),(918,130306355986516),(932,463922444504809545),(933,463924093772251215),(934,69827377741886),(935,51682885672982),(936,1837521980522930254),(937,69825297276990),(938,13490077833),(939,1153061708313116883),(940,140754468692181),(941,67624126308374),(942,51682885394454),(943,201766424133708),(944,50583374045204),(945,9335151509363249086587),(946,140202229817554),(947,1013430876733325493),(949,9408979022453115945148),(950,30829305680793252013326340),(951,1013428673481703560),(952,140200551858348),(953,1139544861714432196),(954,9003074081740625051817),(955,74357498236005668642955430),(956,9003074085041173340361),(957,127557107744932),(958,572017632124526614),(959,120960709206197),(960,9335025395928628043977),(962,9445881522748867313852),(963,123709488177287),(964,69827176415287),(965,105007051849766),(966,387322213545590788),(967,14563409992),(968,30240126828564),(969,140754468700348),(971,572008835561603134),(972,3624304680),(973,1384502),(974,442408),(975,8560262140434176327816),(976,1842001935952134150),(977,1153060607593390268),(978,47834460618772),(979,1013428677844189334),(981,382843355748802580),(982,140202833805520),(983,1108016365787996358),(984,9445872504002324045993),(985,572010484828921878),(986,74357940935342691024781490),(987,972894631594893460),(988,14295408774),(989,972888030498160785),(990,69827377872958),(991,9445881518899099844780),(992,69827377725500),(993,1099005867595538637),(994,1153061707843354796),(995,1071984268623323312),(996,136903425425462),(997,69827377725493),(998,32989040255012),(999,563000534983155732),(1000,572010484829143110),(1001,4095636601008770613294),(1003,69825297047574),(1004,4685936918815998140457),(1005,34088551882790),(1006,9445881522749001547998),(1007,255032272667680624427061526532),(1008,73753182904654535104045138),(1009,130300517498933),(1011,9445795942808659026119),(1012,108308070047826),(1013,9335151507164628623556),(1014,62871669684270893737582734),(1015,130300651741276),(1016,1157564204669730870),(1017,9445881518899099713708),(1018,609126650398519927660924878935),(1019,3320765255824928448516),(1020,69827377856604),(1021,69822679785510),(1022,69822679752751),(1023,9408979023552627589310),(1024,436899746289025041),(1025,4058752127208773836841),(1026,77380034150470326601253037),(1027,140204578291884),(1028,463901001746030614),(1029,114905475416096),(1030,127006882062505),(1031,201764276387884),(1032,563017029335531597),(1033,8818012098223959105577),(1034,490941842641748012),(1035,1040433780048076967),(1036,67623992074260),(1037,32989040254996),(1038,68723168157716),(1039,4058752127206357917734),(1040,68725651431484),(1041,563000536661000252),(1042,69825498669118),(1043,69825297104947),(1044,122602056810528),(1045,1148553160883396798),(1046,47832917008403),(1047,53332421550148),(1048,47834460635158),(1049,9445881522749001547966),(1050,4686022489958167199788),(1051,9371900798748634554406),(1052,572010485097603104),(1053,572010485164728352),(1054,140204712845502),(1055,73753182904654541010337960),(1056,1153061709319692351),(1057,140754200355032),(1058,9445872513896452366510),(1059,1148540514956067020),(1060,3837386691973973729321),(1061,247725470047715335),(1063,972895730905170070),(1064,68725651243067),(1065,9408965508355497582782),(1066,69827176046639),(1067,69825296998447),(1068,1148557009711120606),(1069,1153061709319749815),(1070,1148557008100319422),(1071,3837386676580274069545),(1073,68725651152941),(1074,8389361723),(1075,468430992672219143),(1076,1153061709319692471),(1077,1135029716073300092),(1078,9445881511203122577584),(1079,69825297104955),(1080,8523595835),(1081,140203236450505),(1082,4685909891720273322016),(1083,69827377455136),(1084,1004420926618452022),(1085,108312969494662),(1088,1148555359436914878),(1089,1783486482179801134),(1090,9445795929612170174575),(1091,69826370846779),(1092,9445881522749001441487),(1093,490941842641748029),(1094,1837529677708247086),(1095,68725584339004),(1096,9408947490108965724326),(1097,222105241526313),(1098,69822209974304),(1100,4648863265240792809516),(1101,9408947493957323702462),(1103,38386863166017186210103340),(1104,50583642480708),(1105,116004651442244),(1106,999917878961037335),(1107,8523368657784785150088),(1108,14631444681),(1109,140754468438203),(1110,9445881518899099721900),(1111,1824027674583752780),(1112,1783495277937418316),(1113,1004420927826411592),(1114,77078245480477032680317118),(1115,9076798001593969074199),(1116,9297978721614351212598),(1117,981902929958609095),(1118,8523395679932774949014),(1119,3837386668332997222436),(1121,1148554810553598168),(1122,12027664488512367419431),(1123,4021732521227411881988),(1124,269898736994379865885369737277),(1125,56628540227631),(1126,468430992672694351),(1127,68727664902197),(1128,1076486768202145926),(1129,490934144717930540),(1130,436900845800652817),(1131,727939573918184966781059522583),(1132,9335178504563673677892),(1133,9076798002144061571255),(1134,110510717608068),(1135,4990042280206309504225034221305990),(1136,1035937876733272169),(1137,1783494178157273166),(1138,1099005867595309229),(1139,1099008067021627556),(1140,136905037242564),(1141,9076770979996407218326),(1142,120960574890165),(1143,136905171460193),(1147,463901001544704022),(1148,549493036112338997),(1152,74357719601440902302261449),(1153,1153061709118496990),(1155,17114521813),(1156,140754468946140),(1158,1153061707440578750),(1159,8191295734861366821014),(1160,8523368657784919343254),(1161,8560239617486827618436),(1162,1153061708313141438),(1163,140754602811582),(1166,9076770979996205965462),(1167,9445854496202495418584),(1168,9002984002601856114836),(1169,53330475032593),(1170,69827377741879),(1171,572025878663061559),(1172,1153058410180960472),(1173,8302007727800557535380),(1174,9076798002144061571207),(1175,70125667499474967975755911),(1176,70126220906298579530875015),(1177,1130525566757953671),(1178,9445804952206936891567),(1180,8302025743848535875744),(1181,69823015346224),(1182,8781695141207319584934),(1183,69822679760918),(1184,69822679785494),(1185,1108005919353659542),(1186,9076622340864584368191),(1187,8560262140434176311432),(1188,9076798003793396162710),(1189,1099008067021463748),(1190,8560302678878136598664),(1192,7932955736241568268438),(1193,17114833116),(1194,140204712902839),(1195,9335178535360133562461),(1198,9408911461862038323398),(1199,1148544912062988454),(1200,38386715538020300621275180),(1201,1842018980395655174),(1202,563003285440069692),(1203,119859586490514),(1204,563017029805056045),(1205,28110661563314022130049030),(1206,1013431976379072695),(1208,25692699257109127823933444),(1209,563000534983090213),(1210,563000534513369133),(1211,391858251249369095),(1212,3006791),(1213,1139538264241643693),(1214,140204712976574),(1215,468412297619251205),(1216,4021858626415561875526),(1217,572025879535558743),(1218,563003285574426644),(1221,4649079455616703496238),(1222,40878466961410820634091620507504132230),(1223,139104999973084),(1224,140204713132220),(1226,9445746396616225054880),(1227,37480131907821365780660300),(1228,114905475432480),(1229,954875284611965093),(1230,9445872504003465158832),(1231,1153061707440644241),(1233,9408979023553500029150),(1234,995412079304810661),(1235,604186074354930022499361554629),(1236,33539064520742),(1237,3837386668333064380454),(1238,4058752127208774099017),(1239,98967321780279),(1240,4649011904371877331020),(1241,9408839397120100843670),(1245,234198726703366148),(1247,1747425245675167748),(1248,3209981195393813356548),(1249,9408852905719624155286),(1250,77380661308244735383117984),(1251,68727664771117),(1252,10256777048639016419346),(1254,563000536124137532),(1255,140204712927415),(1256,53332622811168),(1257,138549807513654),(1258,191870819483724),(1259,3837386691974174941191),(1260,130857387352233),(1261,1623493642813708484612),(1262,1967624014094070795037493210308614),(1263,572017632325853246),(1264,136905774579814),(1265,9445872507302469804233),(1268,3837359664329499680836),(1269,4058752127205888040982),(1270,1153060608398721200),(1271,18135842874295424141901830),(1272,314474552341826793549437788213),(1273,572004986935435337),(1275,234199826416320516),(1276,1783478785128718412),(1277,1648378493358686257),(1278,222854899623056136557652131844),(1279,120960574890117),(1280,563003285440184340),(1281,572025878663061566),(1283,30830929165428868883472390),(1284,459421593857802316),(1285,463904850171043881),(1286,3837386668332997222408),(1290,423386199232012307),(1291,76774980719648479395299361),(1292,572008833883758630),(1293,1328595429071634469),(1294,4685941425714160394281),(1295,224854221955118),(1296,29319882602901320837275694),(1297,4685941425713019543593),(1298,37782252628212985899728942),(1300,9408911464061128679632),(1301,31435871762645741338026025),(1302,68726725238869),(1303,122060287959238),(1304,10805035056),(1305,1004372540053184550),(1306,15053115172981817532478),(1307,1035941177416278183),(1308,90713736257586),(1309,69827377856572),(1310,69826371108919),(1311,50583374045252),(1312,2576175538225075449395465706487852),(1313,4058752127208505663561),(1314,1035941177416278159),(1316,68723436593188),(1317,572024229798355023),(1319,2140043011473245519876),(1320,143617668984422448746939432964),(1321,68726724976693),(1322,436895898468458528),(1323,30829748429675369062522886),(1324,468426593351049284),(1325,222109872152620),(1326,563017029469773901),(1328,4021858607171692167176),(1329,554003234286264358),(1332,1783460090746355756),(1334,2287666511357753499685),(1335,468430991934283783),(1336,2287666511357753573417),(1337,25994192765705135744663556),(1338,563017030140862524),(1339,414377899861377029),(1340,1139540463667921060),(1341,105014568083509),(1342,14647097629632178044934),(1344,319784162389303300),(1346,31435023117832311015792677),(1353,572025877991931983),(1354,4575224926977527496780),(1356,1567320846489067599),(1363,8389492795),(1364,626471413061253009550160543838),(1368,69827176546359),(1369,140754468700286),(1371,20937856192591756162153659048044961798),(1374,3837197513300155637768),(1378,69825297096763),(1381,9335065921172810563638),(1384,1482806),(1386,109963310071862),(1387,319785261900906500),(1389,139101711401124),(1391,69825297080375),(1393,15053110685878018875453),(1394,243207025671061508),(1396,382836208453361669),(1397,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28e2114c0fb0db9 0x172c2a6815d046e 0x1b5400281cb010a 0xe3c14080070b02) (w 0x1af2002c6e506e6 0x7fc3ce400781f2 0x160028051010b 0x6ce2ab81110365)) (q (w 0x1daa116c22d0da5 0x70c0b3425f8a9e 0x102c36e426d837e 0x8ac20942a9800a) (w 0xe4c00d85e1105a 0x1b40e5811f03e6 0x1b54115c60f06e6 0x10c43a884090cde))) (q (q (w 0xabe116800507ca 0x10ac15789550dc5 0x86438742af8552 0xd4e15780510de2) (w 0xc2c34789630725 0xe061f289b10876 0x2a64341822b0cfd 0xdcc03683e50702)) (q (w 0xaa415783530457 0x42a154c22d000a 0x1443ce42af8c3a 0x1bd44e786e886a7) (w 0x58436b438180a2 0x25452c8229135e 0xebc40d896b0152 0x103c4d883290482)))) (q (q (q (w 0x117c0f2800507ca 0xd4c1b9806d0552 0x7b429243b5845a 0x141da822a83db) (w 0x8b41a982a908be 0x99c1308166800b 0x1600286e48457 0x16f2130c2190e29)) (q (w 0x6c4b842a9867a 0x68e0d18248876b 0xd8c4f185a50a2e 0x2ada1f0c55309c6) (w 0xed43c843e98816 0xb3c2ec43b58726 0xe3c0418019060a 0xeac019876108d2))) (q (q (w 0x1b4a167c74f06e6 0x104e36883eb843a 0x1d2c3a084cd03b1 0x2ac1da89630ea2) (w 0x14437a872113a6 0xcc1f4840b053e 0x8b41b983ab0e9e 0x25f20ecc005059e)) (q (w 0x1b7c21dc95f14f6 0xed44b187510e96 0x76436b83530156 0xcc167822d07d2) (w 0xdcc3a783ab053e 0x1ad41d541d9800a 0x6c1018970859f 0x7c40fa8393039e))))) (q (q (q (q (w 0x752101c88f06e6 0x14c0b9816b00ea 0xc8c19682a113de 0x72c09781ef11c6) (w 0x17842f8861303b6 0x80c04180990bba 0x8e431e412f8482 0x76436e417393de)) (q (w 0x80e11b825e83ab 0x1af212fc80d0e81 0x1d407b432d81fe 0xcc028812e80eb) (w 0x4be48186de81ef 0x16042e6844d054e 0x1b440b086e30dae 0x2a402880950452))) (q (q (w 0x1d3c1b983ab01ee 0x76411681d5000a 0xeac07b8380876b 0x754002874f06e6) (w 0xc021c0c1d9045a 0x271423a83fd087e 0x274c36b85cd07b6 0xfa61b983910802)) (q (w 0x25aa12fc25f0e25 0xa9c12f84010406 0xe44019829f07d2 0x8a41c083730726) (w 0x143a783ab01ee 0xdcc1da81d903aa 0x8fc4ed40f7845a 0x2ac3c881f10036)))) (q (q (q (w 0xed41c980f70396 0x8b43a783ab0066 0x1b94002805106e6 0x16c412e81ec800b) (w 0x223207bc20b041a 0xb720eac12d0c66 0x76614283930022 0x7520f6c28513f9)) (q (w 0x28641958499032e 0xcc02882570b72 0x143a783730756 0x80e0ba81ee83ab) (w 0x97e2da89fb04f1 0x19621c0c85504f1 0x1421c84370866 0x2642f088e2876b))) (q (q (w 0xfa61c9838f012e 0x3dc10586330c21 0x72c1b983a9054e 0x11fe18382da87fb) (w 0x2ac2c681ed05f2 0x1441fe83af03b2 0x8b41a9837300da 0x7660028439086e)) (q (w 0x199c29284970565 0x83410586310b62 0x3de21c83a901ee 0x1ff40ca807504f9) (w 0x8fc0b9407584ae 0x14c03ac07502da 0xc1c18986150bde 0x2a542f085db0bce)))))) (q (q (q (q (q (w 0x95c1c983e90132 0x27c44b541738396 0x10e421b8173076a 0x76407b83af0156) (w 0x14400281cb00da 0x10cc1a98373045a 0x3de1a981d5000a 0xc140e5825700e9)) (q (w 0x7b417c8053061e 0x14421984370872 0x179c08f838f000a 0x176c2f785e10c2a) (w 0xe4404b806d0132 0x8b41a9837301ee 0x13aa002c35303aa 0x13fc2554051821e))) (q (q (w 0x1d607a880080a7 0xc0207bc44b0601 0x134c242417388a6 0xc7424241d589ba) (w 0x8b62058a3e83b3 0x1fca01fc043007d 0xa342434307915a 0x12040ea430f89be)) (q (w 0xaee15d83008627 0x233a18ec2590701 0xe0612083539032 0x121a1d4c4ed0959) (w 0xed626a8113052a 0x26b21f4c01b0f55 0x102c3e543fd8a32 0xb74016849e8913)))) (q (q (q (w 0x103c2038606805b 0x99e1338214892f 0x145a253c36708f5 0xa7c1d444eb86c6) (w 0x7cc11f810a8753 0x187c2f8457783e2 0x52612881488af7 0x15040ee805302cd)) (q (w 0x7762b4822b042a 0x7a22bfc3670601 0x166e4c786a90b06 0x1232096ca1b0259) (w 0xd3c2f5448d820e 0x25f42728262869f 0x16c627e850c8b43 0x1aea2dec041095d))) (q (q (w 0x141c25545d98a9e 0x155c08883128a0f 0x100429c87e08627 0x153c26e87930a9a) (w 0x17ae27487848bbf 0x141a2f7c36b0dfd 0x141e2b08167102e 0x143a2f9c28d0fd5)) (q (w 0x24022fac4e502f6 0x5e428b45f989fa 0x23a441f848505ca 0x247c4d384cf0902) (w 0x5e6267848111d2 0x153441f81810909 0x13742a785310a66 0x1b5a172c4cf0ba6))))) (q (q (q (q (w 0x174c172856f07be 0xb9637084cf0a9e 0x1dc22b7c11b0751 0x11f424f45fb84ca) (w 0x1b5409287e90906 0x133c20084dd06e6 0x1b7c25c82a70a8e 0x137425881790436)) (q (w 0xb941c485d30a8e 0x239a0bcc6e10da2 0x179c11342e5897a 0x179e12b8a0a88fb) (w 0x1fea308c48d03dd 0x93c5054613823a 0x18660e686068c2b 0x99a30dc22f0499))) (q (q (w 0x40c0f74137826e 0x4de2b4813684cf 0x26ca30fc04902a5 0xf141fd4623889e) (w 0x16462c88ae287f7 0x2222187c4d1061d 0x17444cf45cd8b9a 0x18be2ea899c8c57)) (q (w 0x17ba0eac54f03a9 0x131c2fc45ef8baa 0x92e22c824a8bf3 0x26aa318c4b71419) (w 0x71403c46338252 0x87c0bc407986be 0x18ee132884482f3 0x5e2324c5790f11)))) (q (q (q (w 0x14f410a41798442 0x5e4370464b8a62 0xa0435f85aa82f3 0x13443b9464d8802) (w 0x19664bc84f68c9f 0xb2a0d1c1a30a19 0x1acc1b584dd0fce 0xfbc2e1465f89aa)) (q (w 0xf8428784250342 0x140c48484dd09a2 0x172c2c0854d0492 0x10962e9892887c3) (w 0xe422e9c0f511a9 0x12cc1b987a50c9a 0x1ce2326c179000a 0x1b7a332c6f1096e))) (q (q (w 0x12dc3a1466d896e 0x14ac2d246738dee 0x84427285f50956 0x172c4be84fb04c6) (w 0x2062108c5690b02 0x16e40ed85a584e6 0xc8c195846d0b66 0x10cc1d687d10066)) (q (w 0x15bc2dc45f586e6 0x15be21987d11432 0x1f44554832b1069 0x16ac2b883730866) (w 0x177c20085d50dba 0x5a40c086e5071e 0xdcc10b8211107e 0x120c14082e5091e))))))) (q (q (q (q (q (q (w 0x12cc26e854f0902 0xa7233cc179000a 0x1444171c2e3062a 0x14c254813902b2) (w 0x14c42c2816709fe 0x88c4bd81f711b2 0x120c14080250cf2 0xdcc1c4848105ca)) (q (w 0x5e400284b30ada 0x1e720acc4dd0a9e 0x140ac86df096e 0x143218ac1ff02f2) (w 0x15341b582490a06 0x13742c085cb07c2 0x124451e879887c3 0x10cc3e886df096e))) (q (q (w 0x5e40f2800506e6 0x17bc0d185de89ff 0x13fc33285d506d6 0xc5411183e10ce6) (w 0xe2426e815911c2 0x14259856d06e6 0xd5449c415982f2 0xc5612b856e8347)) (q (w 0x20fa1aac5cb0dc9 0xf8624082e50302 0x141a27fc2c1001d 0x2574229826d100a) (w 0x25f427d890304ca 0x20c2132c5810b96 0x77434e80a9053e 0x77600284b30266)))) (q (q (q (w 0x13b410a824f0b71 0x2a425784ad0a82 0x15a43e883ad053e 0xc5438044538866) (w 0x164447c44af8df2 0x47c1c781ef0ce2 0x1e940ee87150396 0xeb2283c48f06e6)) (q (w 0x10cc18a87d115ae 0x25c04c86dd0b23 0x1441b985070f4a 0x120c14082e50202) (w 0x1204132854f09ba 0x5e400284b302b2 0x1c1c0ee84ae8a0f 0x1441b982650a0e))) (q (q (w 0x1425981590902 0x55c264405182f2 0x153c17285cb0d22 0xdac2d8415789ba) (w 0x1064210829d0602 0x44c02885d50b36 0xe2424082e50906 0x5640bc80050966)) (q (w 0x562028c4dd0a9e 0x47c3a841dd8432 0x254c3a187150e96 0xdcc3d2838f0802) (w 0x26423e411f80a2 0x1b446581ef012e 0x1d0c38a81cb0f22 0x1f3436a426586e6))))) (q (q (q (q (w 0x9942e58785046e 0x47c140815d0202 0x14426e854f02b2 0x75651c81d4823f) (w 0x47e0ee811f0db9 0x9fc0d7880b0a2d 0x47e08f86d284cb 0xe441c982d113b9)) (q (w 0x17d41d6803303b6 0x141b984330fa2 0x4040ae41db82f2 0xe4c11b828103ea) (w 0x153c0ac83730c9a 0x12441d5415d89ba 0x124c0cb876c8923 0xcc12b87fb0b72))) (q (q (w 0x10cc3e881db0fae 0x5640a1800506e6 0x11f40b641db82f2 0x1fec0e5806d0252) (w 0x76c39c870f04ae 0x57404b809903ba 0x1440ac814306e6 0xc0208fc6d3023e)) (q (w 0x76e20c84210b9a 0x3a0eec9cf0e85 0xd0406180f10192 0x14241a188ab0462) (w 0x14340df826d0456 0xdac1da85ef0f62 0x175426e89cf1596 0x47c0ee84b503fe)))) (q (q (q (w 0x14259815900a2 0x14cc2e640c382f2 0x108411b81d50602 0x254c3c281cb0832) (w 0x13742a787430e22 0xaec32f40c98baa 0x1b5c3c7809300ca 0x1b944a984190842)) (q (w 0xe9406180c9096a 0x117c0288159000a 0x30e0bc811f0baa 0x95c0e5806d02d9) (w 0x177c11b82190daa 0xdcc061815d012e 0x50c0bc80050966 0x1b608f85d502b2))) (q (q (w 0x166c071833d0125 0x12d437d836b0a1a 0x47c2ea806d0e06 0x1425984dd00a2) (w 0x562028c15902f2 0xaca028c051043a 0xd74239406d8cce 0x106c21183008187)) (q (w 0x3c643a846c8193 0x225208fc1c90429 0x1bc07741598362 0x5e60d0816682bb) (w 0x68609985691319 0x75624081130b89 0x13b425685370fe9 0x146c3a985b3049e)))))) (q (q (q (q (q (w 0x7762b4843308a6 0x10dc1bc857907d9 0x9b60e780888457 0x9fa0e6c1cd03e1) (w 0xaee11f81f502d6 0xcf621987530add 0x2b410680350761 0x250446b87fa806b)) (q (w 0xd0e0dd81548683 0x220a1aec2970601 0xec43be86b70656 0xeb40cd8752876b) (w 0xcf21dac3b50efa 0x94c449445384ae 0x18e2249c27f04f6 0xd02257c1ef0206))) (q (q (w 0x2721a0c6390c5a 0x7ba264c5db0bee 0x2852283c4c9002e 0x148c0f7450d86f6) (w 0x2b941bd83ac8a6f 0xea43e8456f8992 0x167c3a985b90236 0x212a2cdc2570866)) (q (w 0x1d642bf45b1815a 0xf5420f847b132a 0x223220fc0fb0baa 0x141c40d45cd8c7e) (w 0x107c36e45078396 0x177c02886d88bbf 0x17be2a782e48bbf 0x1eda2fac4cf1185)))) (q (q (q (w 0x137414884d11296 0xdfc1cc45f78aa2 0xf82316c5510836 0xeaa1f0c4dd097a) (w 0xe5c245464d8a3e 0x122e2918748872f 0x197e272817b0a25 0x15441d0809501d9)) (q (w 0xe8621f890281db 0x1e020a8c45b02a1 0x5fc131466587ae 0x19c612d863c8ccf) (w 0x16b43a482070ea5 0x7043f6467987ea 0x1341a1467f82c6 0x1b9442d86d48687))) (q (q (w 0x1a0e06486e508b6 0x160448b81510c75 0xcac32c82b282a3 0x8243e88499032e) (w 0x2b43a985b9104e 0xace21987b304ae 0x184224cc6290fbd 0x72c2d8850d04b6)) (q (w 0x16c4437848c84b7 0x72c286825b03de 0x1ec0c387ec84b7 0x39e11880e680f7) (w 0x15c40b388850b65 0x192a0c3c54d1156 0x93c37480a90236 0x16dc3c485ad07ea))))) (q (q (q (q (w 0x1bb437786f30dd6 0x8c64708571074a 0xfd43a481470a6d 0x1bc0d7807c828f) (w 0x51c232827f01f2 0xb743678347008e 0x1c8c153834f05b6 0x6bc28940478e86)) (q (w 0x1f6236827f068e 0xce419b80b901dd 0x51c32f824c828f 0x93c276807d01e6) (w 0x11c21985b70b66 0xa6c1ae88e10462 0xf8407682810522 0x1544028858f03ca))) (q (q (w 0x15c429d84dd12a6 0x8dc48485830b0a 0x2b42023c6d30f26 0x2acc02384330f12) (w 0x245a023c9090ae2 0x32436f86830c2a 0x15441f086d10dca 0x1b9203ec04703ca)) (q (w 0x13742a8807d0f0a 0x186c05d80e680fb 0x96c0e286d5049a 0x61c0f2823700f6) (w 0x32435e806f0cfe 0xd1c07980f50da2 0x1f4219846908d6 0x11c211840109ba)))) (q (q (q (w 0x1b4c0a880c880fb 0x39e03e80470dca 0x1c41af81c100f5 0x1b4c06486bd0492) (w 0x100441d80f301ea 0x19fc0b340718846 0xe5c1af806f022a 0x3d436980c90d7a)) (q (w 0x14e429e883b01e6 0x39c038854d1156 0x11c200842300fa 0x11e36e84dd0aa2) (w 0x1322038c3d70731 0xa44038407b8a1a 0x1f64ea841480e3 0x13da073c43301e1))) (q (q (w 0x1d4c076c5b30336 0xcc50340f18a36 0x3c208ac3ab075a 0x1b920a3c66b0d56) (w 0x40417241518866 0x23b42688912830f 0x11ac20089ff00e2 0x172c02341c18522)) (q (w 0x2af413f41c588be 0x1b443728835036e 0xf9c1d5874905ae 0x163c1a4899706f2) (w 0x11b423589d100a2 0x7140a881c50dae 0x8c62198354838b 0x11c2a881c50382)))))))) (q (q (q (q (q (q (q (w 0x1242ed41c188be 0xeac16f801506f6 0x105415089e90cfa 0x4ec00741c580fa) (w 0x1b5414d808103ba 0xe9c18a84830b22 0x1b7c1da84bd0902 0x12c040c2a70dca)) (q (w 0x71418582db05c2 0x1544028858f08d2 0x11c2e584dd0da2 0x61c0aa413b88be) (w 0x61e15382d70dbe 0x3c43c48867015d 0xec428d851f06f6 0x21c444981870756))) (q (q (w 0x191430286ab0dca 0x4ec1a4834d0cd6 0x172c26e86d10aa2 0x552057c45f008e) (w 0x20d40258275020a 0xbdc37280810b6e 0x15441bc87490756 0x2bc372857909ba)) (q (w 0x11c2e586d10382 0xc02025c6d708be 0x1af4332805900f2 0x28c29f800f0232) (w 0x17dc3168483014a 0xf5c04f84d115b6 0x154426e804b0522 0x11a025c1c101ea)))) (q (q (q (w 0x11e025845f0462 0x1b5a025cad50df5 0x12dc25d86df0ef2 0x11c25985510da2) (w 0x192403e404789ba 0xd0203cc0510b1e 0x95c11f85b9032e 0x1f643885070ff6)) (q (w 0x1b92040c379028d 0xd244e8895300f2 0x1e6235840108da 0xd4286867900f9) (w 0x172c28a407d8396 0x1b941af8501038e 0x134c2be80c90d7a 0xcf43a982ce815f))) (q (q (w 0x3d4057825700fa 0x50c02884d3043a 0x1e603c82cd008e 0x1e403ec79b008d) (w 0x19426a82f080f3 0x1c8a057c29107ae 0x11c05789530566 0xd1c05786d6820b)) (q (w 0xc0209dc04708da 0x2bc1b2862d06b2 0x1b5c35e829107ae 0x11c09d80f5028f) (w 0x8dc132407980f2 0x254c2e5854d0802 0x1b9409dc4dd0b02 0x1e4219804709a6))))) (q (q (q (q (w 0xb6c00a828882ab 0x134c09d418785be 0x61c32b89f88277 0x4ee09d80468383) (w 0x13240e2c37b0d01 0x17720e3c2a714de 0x71602785f1038a 0x71c027857b0aed)) (q (w 0x29bc16d82df002a 0x4ba027c1cb054e 0x3d402785810b96 0x10ac023814300a2) (w 0x13e03c815508ca 0xb6c16f80150389 0xfaa00ac2a714de 0x10cc3728047009e))) (q (q (w 0x11a027c07d00f2 0x3d4027807d828e 0x1e421986e50276 0x1e600b810a809f) (w 0xbb2097c61903e1 0x19404f829109fe 0x1c220a3c1d507ae 0xd1c20080af020a)) (q (w 0x544023846d08d6 0x2be09d804f096a 0x95c23682d50f2d 0x1c443a184330566) (w 0x72c2cd86e4820b 0xeaa0a8c04f0966 0x11b44e882d50102 0x1c54384843301ce)))) (q (q (q (w 0x11c082814702a2 0x2bc09d804f0966 0x1c1c22987028103 0x13c25980810df2) (w 0x11a040c0af0276 0x1f2040c081043a 0x20407a86df096a 0x114c383407d809e)) (q (w 0x12cc023815702a2 0xc4c03e86d5009e 0x11a027c04700fa 0x1c8a023c04f0432) (w 0x1b7a027c743096a 0x11c36e407d896a 0x28c4894047883e 0x38410384a08103))) (q (q (w 0x38604184c8815f 0x39e0de85e50c81 0x1eba082c4cf0abd 0x14b41dc413b89fa) (w 0xd8c2848182828f 0x53a0a8c16305f6 0x87c36941558026 0x60e08e8a5082af)) (q (w 0x6f62f088e30991 0x11ca0e2c5d70db9 0xe620e3c441082e 0x30a040c39b0102) (w 0x243c23940c38896 0xc9432641d58896 0x11409e41dd919a 0x263a103c4ab0952)))))) (q (q (q (q (q (w 0xb22118c4190b06 0x11410a424d925a 0x96e2b189a2842b 0x51a132c3350601) (w 0xb0c4ae41478a4e 0xea41d5429b8a0a 0x11143ff42a188ba 0x11434842b38ac6)) (q (w 0x91413340458a6a 0x15c432383bc84cf 0x2482164c5310a76 0x15ba167c52f0a86) (w 0x101417c407b80f6 0x1c34028870a85ab 0xde421b874885af 0x14743f1848685ef))) (q (q (w 0x9040fa81f10202 0x14402387268627 0xcde26e85ee862b 0xce61bc83e50755) (w 0x10421a0c30b08fd 0x111412d434f8622 0xd5604a876e84b7 0x29ca1acc5811321)) (q (w 0xd7e0e580970132 0xe421b1c09714f9 0x3a21b2c09706ee 0x3a61dd81ab067e) (w 0x126a0d5c0cd12a1 0x11d21bdc49d118a 0x105c23a4397862e 0xf2c05e87a68737)))) (q (q (q (w 0xea622c83c2874f 0xec61bc85750755 0xe7a1dac51b075d 0x3d405a40a38146) (w 0x1442058746816b 0x4ee161813a81eb 0xd721f0c2410f99 0xa3c1df83ef0676)) (q (w 0x6a21dfc56706fa 0x107425343e78b7a 0x5dc0b7827e87d7 0x11ac192835087eb) (w 0xc14144435188de 0x105621e8948860b 0x1e9425982810625 0x11441ae4313800a))) (q (q (w 0x28e14980a28833 0x34624089e101a1 0x11ba149c5d110d9 0x13aa20fc40b0bc6) (w 0xa5c495442389ce 0x11462768914887b 0x9f2065c0cb051d 0x33a147c5b908c6)) (q (w 0x162404840cf858a 0x7440c140918ab6 0x114e2a485f48307 0x151220cc4570831) (w 0x22c04683bd07ee 0xefc04785448117 0x22c1ce839f07e2 0x12042b3855506fa))))) (q (q (q (q (w 0x2362b3813a8117 0xf0a047c4df0309 0x236a09dc0cd0ad6 0x114163439f8ad6) (w 0xc5c21343bf8a6a 0x5f60be859c87e3 0x1fda1fbc657030d 0x109e1c783910032)) (q (w 0x20a222bc0bd0f75 0x158c42c447f8802 0x23222ac50108aa 0x3b42db408d897a) (w 0x16cc19582da81db 0xad2246c4350692 0xad616d82e1005e 0x127621a834908d1))) (q (q (w 0xef2253c2c51221 0x2b1451244c98ace 0x15cc2db845d0336 0x296c42b827c89cf) (w 0xb7c18282dc89d7 0x6240d687dc860b 0x248a0c4c5810b82 0xc8c0ee41ad84ae)) (q (w 0x8bc0bd817883bb 0x14ac293889082f3 0x2b140cd880e82f7 0x10dc062874d01da) (w 0xcec45a40c58ae6 0x364013422f858e 0x15a416082ea804f 0xb061c387b481b3)))) (q (q (q (w 0x1c8a175c3870b15 0x2392191c6f70976 0xf943e943878aae 0x16dc2da8191065e) (w 0x15cc467831104f2 0xc0227bc2410f82 0x71a20ec417083a 0x269419b41c781f6)) (q (w 0x167a27fc4dd030a 0xc443af45018a3a 0x15cc3e0859704be 0xcbc2b9859907ca) (w 0x34212fc7bd0e9a 0x134453c40d1897e 0x10541b443e589ba 0x27ec3fe880e8a0b))) (q (q (w 0x9e40b785968a13 0xc244c0416f8486 0x1172289c3410ff2 0x14ae3a685158336) (w 0x15a401e81a70279 0xd1625484ad068a 0x342212c5470849 0x153c2f940d1891e)) (q (w 0x1c62aa80708a5f 0x1a2040c5550101 0x12d43a04069923a 0xdac14945318e42) (w 0x1c2425a87108a6f 0xe340b281d68a7b 0x5820b2c2410502 0x20c404a80a901f6))))))) (q (q (q (q (q (q (w 0x48c14f82810f4a 0x47c29241618126 0x1ef4418824f0152 0xcca08fc3730ae6) (w 0x144371433389c2 0x151e22f82288a8b 0x151e2a383db08e5 0x10ac2a3454d8802)) (q (w 0x112c15c83448aa3 0x23a1a2c36b09fa 0x10042a8408f851a 0xdac1668427022a) (w 0x2a4c2b98a5d091e 0x5dc062444b86e6 0x2a4c225888f145a 0x31624783730a8a))) (q (q (w 0x223c51688c91141 0xbd61b982f5080e 0x1425983450601 0x81a1a2c1610902) (w 0x81e28884ab033e 0x149c10384fb0dc9 0x12cc1a284df011e 0x584240836b000a)) (q (w 0x13ec514408f818a 0x17e418084df0dca 0x14259808f0ad2 0x23e062848106d6) (w 0xd162e885870741 0x23e062808f0dca 0xa0402183550f49 0x19404981230596)))) (q (q (q (w 0x109a062c3a507b6 0x151a1aaca5d1526 0x2a4c21384010882 0xb341b9857314ba) (w 0x1d021d0c3e306d6 0x3141d086f5096e 0xbfc0478051000a 0x8a40dc43a18dca)) (q (w 0xe8421f85d108be 0xe86248845c8453 0x10a2131c2630f7d 0x31407d81a305f6) (w 0x1bd4114838907b6 0x140478741096e 0x159413140c580a2 0xc0420086b88347))) (q (q (w 0x19cc140828d071e 0xe8414f809305ce 0x8a404783730756 0x24e00283db018a) (w 0x8a6215836b0a99 0x20442b987ad0ce5 0x1641658321084e 0xa0409182e7129a)) (q (w 0xbd40498229071e 0xb342598373074a 0xf6c062808f06d6 0x19b40024093800a) (w 0x23c04981610de6 0x201c0cf84aa811f 0x5fa049c5610a72 0x12cc27d834503d2))))) (q (q (q (q (w 0x84c2e040c58ba2 0x10fc0ad81410782 0x24180801f0b0e 0x145c1ad8367053a) (w 0x70c2708145021e 0x12cc0b180c511c2 0x17443e2401f8ba2 0x1f603e86d6818b)) (q (w 0x11341c4801f018a 0x11da00fc005011e 0x37411540c581f6 0x50650485248247) (w 0x155c0d9811103b1 0x13b408f41458902 0x20344ec8569053e 0x7b44b187a4823f))) (q (q (w 0x10dc08f870905f2 0xdcc1508a5d1526 0x148428e80050966 0xa402889d3039e) (w 0x10dc335411f826a 0x19d44f982a102c3 0x1c4c2b98a5d0a4a 0x98408f82190e12)) (q (w 0x14259837300a2 0x58208fc135091e 0x149433a82a11526 0x12cc1b9857314ba) (w 0x4d42a2848f000a 0x23c00f811f0396 0x514369801f0dca 0x23c00284b30712)))) (q (q (q (w 0x3cc137411f8012 0x1424256818b04fa 0x2ac40b784ed0b9a 0x15cc0ff848f04ae) (w 0x10ac21b814103a2 0x15cc1508a9314ba 0x123c00284b306e6 0x1c8425d86f4828b)) (q (w 0x14028814502c3 0x516047811f003e 0x7442848a1704f9 0x2ac40b7859f0856) (w 0xf409c8257124a 0x7c0a2811b0082 0xdcc5498573091e 0x23c08f816103fe))) (q (q (w 0x1b9a020c00500a2 0x12c25d86e9042e 0x14418981608097 0xbe209cc0050096) (w 0x258c35680ed086e 0x2a4c020804b0272 0x123c1b9857314ba 0x23c08f81610052)) (q (w 0x47c191800500a2 0xa600f808f000a 0x1a8c3fc896909b5 0x26404b8963037a) (w 0x21c0f640418ae6 0xb4420388310282 0x29741b987a50722 0x68436a404b800a)))))) (q (q (q (q (q (w 0x23c00284b3074a 0x12ec36884810052 0x1b5c1b98205000a 0x15cc0254029811e) (w 0x1b92025c3731526 0x104369401f803e 0x2a4c247821d0096 0x1b442b98a5d06e6)) (q (w 0x7c01480050976 0x144371808f0dae 0x7e002808f00fa 0x91451d81750f99) (w 0x1061a68a548053 0x159c24084c10eed 0x44417182068097 0x12042b384a9022e))) (q (q (w 0x155c25e818505ca 0x47e26783c8811f 0x4e622383970949 0x50602880470e51) (w 0x516193832508b9 0x5860c9819b0941 0x51a0b1c4410735 0xc7c03f419f849a)) (q (w 0x68628085b480ff 0x115a0d9c3cf1179 0xb1c0d441d9879e 0x173c27d80908353) (w 0x16c02a800e8123 0xdfc20b876680ab 0xdd41bb81ec80b7 0x9a20f4c3950722)))) (q (q (q (w 0x2de1e580b7070a 0xbe44b086091391 0x816291837506ee 0x14aa103c36b0f59) (w 0x152408f42138866 0x67e296819e823f 0x1a8c17c84db1459 0x8762aa82e48433)) (q (w 0x8a6161844312d9 0xd142e886af0601 0x77417c422b89f6 0x11a41848594849b) (w 0x11840e04261881a 0x83445b849e8383 0x98e29183710a3e 0x83a134c2550bc9))) (q (q (w 0x49425b8a23114a 0xcfc522426f84ae 0xb0e4be87328543 0x682163c3290935) (w 0xe1a0d0c257024a 0x29a2168c481097a 0x17f404e882d04aa 0x5c08586250c42)) (q (w 0xd601a807a85c7 0x129a03dc2170da5 0x74c0c140bf817e 0x10cc54981148307) (w 0x1444c286e2822b 0x34627d80d0842f 0x13c409486330339 0x672172c25d032a))))) (q (q (q (q (w 0x65427881290ffa 0x8f4428412984ba 0x67618688c6832b 0xb9e2b1844f1291) (w 0x1cba0d1c4450345 0x1b6217dc737003e 0x1ca2184c6db003e 0x7d2189c733003e)) (q (w 0x102c36c431f82ea 0xc9e0a087328647 0x290218ac3150e61 0xf9c2534371881a) (w 0x16bc06842c5858a 0x5641138492870f 0xbae1758300872f 0x1b521cdc1651045))) (q (q (w 0xa6418043ab8436 0xf06121863e8533 0x111c066850508e5 0x1b6402886da819b) (w 0x7160e288428793 0x102c120839b0f9d 0xd7e018835e8737 0x95c4a087fb03e6)) (q (w 0xd7c10443e38396 0x83a1afc1cb0416 0x29c20c1c20b0306 0x101e12083e78396) (w 0x71636e83dd0389 0x101a20bc0bd109d 0x244372440784ae 0x7141d5824f04ae)))) (q (q (q (w 0xf340e24091898a 0x34437240918122 0x13f447740918122 0x87c25840d1838a) (w 0xc0427488e90636 0x34404882210dc6 0x24421286e281a3 0x277c39a421f87be)) (q (w 0x1b9412b8091084a 0x71447784ed070e 0x1374474431b8756 0xc6c1ec86e3053a) (w 0x157410f81a90012 0xeac048822103fe 0x120406882fd05fe 0x22c14e4009897e))) (q (q (w 0x1214474802510f6 0xe0c42182c50a16 0x23bc00483d103c6 0xbf42a48481097e) (w 0xeac0ff855d01a2 0xbaa004c1c50442 0x80c2cb408b83c2 0xaa40cf4091848a)) (q (w 0x9a2068c529028e 0xfc165414784a2 0x67e22d815c807f 0x11e423d84490839) (w 0xc0421f84748353 0xfac0d4835b083a 0xadc1e78416838b 0x78e263893c83c3))))))))) (q (q (q (q (q (q (q (q (w 0x144c53a888b0ff1 0x10d421785730816 0xf5c14880808407 0x87e26385368103) (w 0x1374134c35d0309 0x24d42df42a98aaa 0x116418342b78a06 0xb2e12087ce858b)) (q (w 0x250c18088bb109d 0x63c15d812e85d7 0x242097c27b04fe 0x5ac100418f8a46) (w 0x8fc1fa827f119e 0x29605286d28403 0x1b4a0fec1fd0da5 0x79405342fd8aae))) (q (q (w 0x28605086d2814f 0x1b4a0fcc1f90da5 0x154c36941fb83f6 0xc1e2ac86d285ff) (w 0x1b4a088c1110da5 0x7941114117822e 0x4660f281188447 0x1b4a0fbc1f70da5)) (q (w 0x92c36942498492 0xc6e47686d28497 0x321aec77f0da5 0x2b44369400d83ca) (w 0x16e02d86d28707 0x1b4a047c08f0da5 0x79404042d185a2 0x1cac00487288103)))) (q (q (q (w 0x2641f481f483cb 0x794028873283eb 0xe1e22283c683cb 0x28ba1d5c23b0781) (w 0xc2437043c188b2 0xf360818a60878f 0x120a1e1c0bd0785 0xf7e14684df09a2)) (q (w 0xe441ca830d0409 0xfa618884da840b 0xaba0ebc40b03ad 0x2641af87cd028e) (w 0x20cc0bc850e855f 0x65c0cd87da82f3 0xece1d987328337 0x83c01981d30161))) (q (q (w 0x49425b885f0b3e 0x95c31c85cd0c06 0x57c1f48a5287eb 0xf5c26882f087d3) (w 0x105e148809f0eaa 0xdfc20b836107e1 0xd84268808086c3 0xbb418c82648103)) (q (w 0xa442aa84d50eea 0x1d541bf853f07ae 0x99218cc417013e 0x134429f82ed0a5e) (w 0x1d541eb82910102 0xc6404f837f082e 0xc5c1ab83008103 0xdfc20b80810636))))) (q (q (q (q (w 0xc6626089308103 0xfa178c8dd05e1 0xafc36e846f01e6 0xc6417683ef07e6) (w 0xd1c20080590602 0xd5c1b58071062e 0x155405184d105e2 0xa441eb8081013e)) (q (w 0xf5c04080a3001e 0xc0201fc555013e 0x10c10a407186fe 0x206299889a8087) (w 0x163204fc5d11219 0x155449040a3805e 0x22bc28a882481e7 0x1a6c35088150bca))) (q (q (w 0x5dc2c984db093a 0x85611c81cc82ef 0x1fe4130822502ed 0x15cc3a68a750816) (w 0xf3c05e82ea82ef 0xa461e58470844b 0x234115c4bd0455 0xbae0b587cc857f)) (q (w 0x1ea178c3250431 0x136404743198736 0xc9603d808e8637 0xdea1a3c3cb073d) (w 0x16d431a85190cc2 0x6345314357910e 0x13c43de418d90aa 0x1f6c01883a286c3)))) (q (q (q (w 0x72c4ba82ae86f7 0x25d2157c2410596 0xd8c0f4437f8a3a 0xf5e2f681fc873f) (w 0x1e8a1f7c4bb0c3d 0x117c2ef43f18842 0x19bc33b83f687e7 0x13bc21c833087ef)) (q (w 0xe340e64145828a 0xa4a198c23b10ca 0x440514417897a 0x26ea051c2e105b6) (w 0xb8416d8011005e 0xbe12b84f68023 0x97612e80290ce1 0x1b8a170c8b90e15))) (q (q (w 0x14439b43238646 0x1fe438a40518e5e 0xe6c397441d8e26 0x1c2c00f870c8843) (w 0xa643bd44258e1e 0x45c01344278602 0x44608886d0804f 0x152a0aec0f902b9)) (q (w 0x8b42a244298b76 0x1d140278004845b 0x15e02b86d0809f 0x1c2221fc4b91455) (w 0xbbc0074441807e 0x94c0db863e8887 0x56450f827b04fe 0x2ac419785cc8897)))))) (q (q (q (q (q (w 0x38600b80e088af 0x1b14365801f0d85 0xfc62ea83f088b7 0xb5e386804705ad) (w 0x11761af837b03d1 0x2512238c54f0c9d 0x135c36844758ad6 0x158c05e83a888f3)) (q (w 0x79619381e48753 0x30a103c3db040d 0x153c27f40c381fa 0x68e2e881a281fb) (w 0x1512162c5630589 0x149c06842f585ea 0x6360c8818c81a3 0x33218ec5730639))) (q (q (w 0x172c0bc40cd8ad6 0x516156814482f3 0x1b42110c2210da1 0x134c36841c38386) (w 0xf6e26186d0855b 0x1b4223dc4cd0da1 0x19436841bf837e 0x17e02f86d080cb)) (q (w 0x1b42098c1310da1 0x4cc3684135826a 0x43e08786d08267 0x1b42089c1130da1) (w 0x50c09e415b82b6 0x4fe0a1813e827b 0x88a08cc1430231 0xf3451d41438286)))) (q (q (q (w 0x1941764223848a 0x69409e42ed879e 0x39e42a80e6834b 0xc561d283f30629) (w 0x59a0fec30703f9 0x42a0dfc1c3037e 0x1794058861d0006 0x89c11c823f0bd2)) (q (w 0x82c09581f103e6 0x42e0e5820906be 0x214a0f9c53f07bd 0x212427685210f16) (w 0x23aa183c12507f2 0x44c2e243cd91be 0x462089c3db0902 0x13444a3415182a2))) (q (q (w 0xf8c088428d851a 0x28cc13741118202 0xf361be83cc87e7 0x234a1ecc3d908a5) (w 0x95c12f449184ce 0x6c00c87908927 0x73611e81cc8037 0x8f61d783290759)) (q (w 0x11c2194c25906c1 0xc5c15b43618902 0x138c2f585a30492 0x1c8a124c2ff0b02) (w 0x4c402942b7807e 0x49440f405387b6 0x1764317899a8263 0x8cc29c81bf0906))))) (q (q (q (q (w 0x153c26e87931212 0x137419241bf855a 0x1a643c3800e8467 0x5fc04940b7816e) (w 0xab627d829302ff 0x13b405487571385 0x132c098820f053e 0x3da17fc445024a)) (q (w 0x138410e40f782c6 0x1344199410f821e 0x15c02f800e843b 0x1c2c002870c80af) (w 0x72c465810a80bf 0x25c1c680a2862f 0xcce127835e864b 0xee2157c40b055d))) (q (q (w 0x170c29d893311a2 0xd7a1d6c5630b82 0xd6411b881b1082 0x1e741e480050b96) (w 0xebc12583c8875f 0x1415786e2875f 0x1f420983af0f3a 0x6221d7c6dd0db2)) (q (w 0xf2c06886e303b6 0x3462b184450ba2 0xebc00f86db075e 0x139407185a88313) (w 0xffa0edc5d108aa 0x140c1808167046a 0x96c22a83f103b6 0xccc1d641db8566)))) (q (q (q (w 0x111400f85d10796 0x90404286d51036 0xebc1848189075e 0x2ba0c4c6d90826) (w 0x214a057c24f08a2 0x14ec1dc423589da 0x22ec0e1842284b7 0x2f41e082c505ce)) (q (w 0x1b8c2e58479079e 0x1e741d28189055e 0xb9c18041c38dba 0x7861e781e1017a) (w 0x70e0c480b70385 0x7360e688d30701 0x1d020e1c1c30db1 0x1b8a157c1e50736))) (q (q (w 0x8dc12082c586b2 0x1d2c18687f685cf 0xdcc17a822d03ae 0x7d416686db0a8a) (w 0x11e436e82af05ce 0x70c18481c30312 0x80423189748313 0x6260c486d88387)) (q (w 0x72c17181c30069 0x70e40e83e1002e 0x1214140854107ad 0x1364100c2fd090e) (w 0x6260c48412855f 0xcce20588211401 0x5f6411828102f9 0x110a157c237055d))))))) (q (q (q (q (q (q (w 0xaf423d82ed052a 0x254a025c04b026a 0xe6c36e413581fa 0x62409a83db0dc6) (w 0x16840bc878485db 0x5e627d85610b96 0xe060c4887305d9 0x5e21d6c3db0735)) (q (w 0x4ce1ed813302f6 0x1c3421d82b902e5 0x172c3ee89e30266 0x13ec2b085450dc6) (w 0x1b72099c18907b6 0x6241768133075a 0xa6c2bf41338702 0x11144818539055a))) (q (q (w 0x1b6a0b9c3450ba2 0x4cc0b98179803e 0x1b64209818907b6 0x49e09383ee8267) (w 0xeec29d829f060d 0x5ee0548563077a 0x169a09fc1a7027d 0xe3454241a786c6)) (q (w 0x1304297429b83de 0x12cc1cd42ed8902 0x27ac1278234860f 0x280211ac125041e) (w 0x5ec11a434593ee 0xa7c12d417b896e 0x12dc2b184cb02f6 0x8d631b8a7682f7)))) (q (q (q (w 0x4fa0a1c56d0285 0x5540a9403d807a 0xe4c2048286827f 0xc04b837706ca) (w 0x96e16186e282ab 0x12ec2a5897d0e41 0x20f437142c38266 0x172c43443818db6)) (q (w 0x15141278380875b 0xee6439871a875f 0x1a6c0c983ef0bb5 0x40c0f5819d1132) (w 0xe3c123833103ae 0x1f3c04c80971042 0x1f1a0f5c2410816 0x6740eb43bb8f86))) (q (q (w 0x16bc0f543bd92ea 0x7ae36e83af0266 0xf5e38488730e21 0x2840338299004d) (w 0x188c1c2800f0602 0xa8403583a90782 0x1b040ae80f901de 0x9e05e82cd00ea)) (q (w 0xf3c0f081f30ec9 0x93c17e80270e12 0x1652013c5af10f2 0x13ec44085710636) (w 0x102c127802700cf 0x7ac03d85af10f2 0xf7c1804027875e 0xbf441582b900d7))))) (q (q (q (q (w 0x158427d85350902 0x12dc25d87110e12 0x1ec050c13300be 0x185c0f58027049e) (w 0xcbc1fc402783d6 0x1d4416c82d308da 0xd9413981550726 0x1e340d3865306ee)) (q (w 0x51c31c863f0fbe 0x494015814f0206 0x95412886311012 0x1d0207cc1cb15d2) (w 0x25f43714155907a 0x93c09980f902aa 0x55207cc3a5004e 0x4cc25b82c310e6))) (q (q (w 0x1154124884682bb 0x7862b185cb10ba 0x57407c81eb8dc6 0xc3446940f9849e) (w 0x75c4b2826702bb 0x26fa0f9c2410396 0x90c4b94249828e 0x4940a780130492)) (q (w 0x13d44b242498c62 0xbc423742678816 0x99c139841f08d6 0x9440a3863f0d36) (w 0x1b7a0a3c40b04aa 0x5d40a7811b0d22 0x9240a382430b3a 0x95407c81f30816)))) (q (q (q (w 0x5d6099802704a2 0x13ec44081e31165 0x20c106811b0dbe 0x19742ff85af0136) (w 0x15c400c830d050e 0xccc4b2859d0a3a 0x12ec0a38243138e 0x102c0f98175096e)) (q (w 0x944099824f01f2 0x1b6a07cc02704aa 0x1b6a0bac0f90a8a 0x92607c81e3800a) (w 0x20c106823d0765 0xa1c32e85ff0136 0x146c00c830d0fee 0x2594447859d0a3a))) (q (q (w 0x51c12189c70666 0x7cc12484b70976 0x95407c81750816 0x9e013813304a2) (w 0x26e4bf86370729 0x220427688030e71 0x3e62b885190b8e 0x16642cb840f11a5)) (q (w 0x9e01386dc828f 0x1704389853b068d 0x17442b182b3088a 0x1b6c013824f02eb) (w 0x16620f9c027003e 0x31206bc27f01ae 0x1a8c26d85950802 0x54c009810d0c4e)))))) (q (q (q (q (q (w 0x8ec44c8193029e 0x4cc2d780d70482 0xd9c181857103e6 0x158c2e085870602) (w 0x93c04f85d1088a 0x5e40134013804e 0x87c263817e818b 0xdac2e884fb03ce)) (q (w 0x4e00980c481af 0x234c2ca84010521 0xc0437183670606 0x11142e085710b0e) (w 0x27c2e885630566 0x93c12882550db6 0x4e013801f0026 0x14a429c858700d5))) (q (q (w 0x11140b985c10a96 0x27c2e881330ac6 0x35c38c406b8966 0x12dc25d806b0626) (w 0x11143df406b8266 0x5a418485d10ac6 0x9c00f806b0026 0x9041c14013849e)) (q (w 0x4c13c8381004f 0x282c0aa409f800a 0x4c371897d03c2 0x98c1a240c58266) (w 0x26c31881250056 0x19c36f40d78816 0x102c04d818301ae 0x31412081ff0ac6)))) (q (q (q (w 0x27c009813304f2 0xd62033c4590dba 0x27e0098279046e 0x27c062c26b0e25) (w 0x9c13c409f80ce 0x43602481ec804f 0x27e0098027013d 0x55634880450349)) (q (w 0x158c06b81798dbe 0xd64371824103fe 0x4c0998279046e 0x102c04d818308b2) (w 0x8dc03383590dc6 0x27c009813304f2 0x19e00286db0dba 0x9e411b82430589))) (q (q (w 0x312033c0670026 0x5d413c823703b6 0x1436d80670026 0x1b7a013c013004e) (w 0x11142e885c309f6 0x7fc2e882ff02f2 0x4c0998067004e 0xe6c1c0402783c6)) (q (w 0xe94259873900f6 0x9c25d84b707ae 0x21cc16140678266 0xee4183807a8137) (w 0x12dc1eb80670136 0x19e09980270976 0x26e43981350e41 0x19a04fc1330976))))) (q (q (q (q (w 0x12ec25b83d704d6 0x1512033c133004e 0x1ccc39c87110632 0x9e206bc4b70966) (w 0x2820bac01305ce 0x35c0ba807b02aa 0x19e099802700ce 0x234a050c66d0265)) (q (w 0x148c06bcaeb1022 0x4f4104818b0a3a 0x7fc34880450236 0x1b8c4d4840b0486) (w 0x28434883590236 0x1b740098279046e 0x19e0338133004e 0x4cc25b826b0e21))) (q (q (w 0x19c013801f00d6 0x1c641b586668143 0x28427d817302aa 0x174409984bb0966) (w 0x19c013801f00d6 0x152c51883868143 0x174425b80130626 0x55403380270266)) (q (w 0x7c03580a103fe 0x4e099802700ce 0x9e42e847f12a5 0x1b8a033c0050701) (w 0x572035c6d5075a 0x102c0eb896510ca 0xa8c16e40a18482 0x292418888150296)))) (q (q (q (w 0x6dc55388650662 0x275a0aec241111e 0x18e40a381a70a32 0x7d40db81b102ba) (w 0x103c0e6415d8482 0x6c405086dc82eb 0x4cc009806b036e 0x1b52050c1eb00d7)) (q (w 0x862050c0a104d6 0x107c23783510692 0x19ec34d826704ee 0x219431e85e50c7e) (w 0x28430b81798816 0x6ec0d881b700d6 0x1ae0f180130266 0x1d02050c5cb13d9))) (q (q (w 0x1b241b680a102f2 0x1ce40dd81b1036e 0x1ac25984b70a96 0x1ae00981af0266) (w 0x93c13a80270dc5 0x1b7c09980131416 0x9c12586e2804f 0x9e03586dd03c6)) (q (w 0x218c0dd81b102f1 0x4cc00980a18816 0x148c0e880d682f3 0x116407c40d78a3a) (w 0x93c1288271028e 0x35a07cc1b70ac6 0x82419581d1092e 0x49407c813110be)))))))) (q (q (q (q (q (q (q (w 0x1ce439881b70c66 0x4c002802702f2 0x1f32013c13300d6 0x1ccc1ac824b046e) (w 0x1b7405085450e82 0x1ac01384b7029a 0x19a013c0130266 0x9c4398135018a)) (q (w 0x1ae10886e280cf 0x9c25e806700be 0xc0429483ba80cf 0x25f4435882b1102) (w 0x12f42408155011a 0x4c0d781330b5e 0x7fc01384fb0ac2 0x55412d40c580ce))) (q (q (w 0x9c24780c50263 0x4cc03381ff000a 0x4cc00980a100cf 0x1245248a4e818b) (w 0x25c0b282dd0296 0x25c0ba87ce812f 0xee414f824103ea 0x6c425e853500f6)) (q (w 0x9c0338013036e 0x4cc00280c50e62 0x90407c8a6c812f 0x4c0d8806707c2) (w 0x1c3c09980050e62 0x2202033c0c5012e 0x137c1808587089e 0x13ec0468155011e)))) (q (q (q (w 0x314398809700ce 0x19e0138133000a 0x12cc04f806b0e19 0x26c247813080d7) (w 0x9c2a2806b03fe 0x28409980670976 0x9e36e81330026 0xafc01380b701a2)) (q (w 0x9c00f86db004e 0x1b5c0ae86de80cf 0x87403381330026 0x4c0d786d50346) (w 0x1b02035c0270ba2 0x4cc0dd807b0c56 0x1ae0358013004e 0x1ae03582bf004d))) (q (q (w 0x1c4438e821d0345 0x12cc25b84bb02e6 0x4c0d7813300d6 0x1b22035c0270ba2) (w 0x174431583cb02f6 0x4c0dd84450266 0xafc099802700d6 0x57403d406b804e)) (q (w 0x18c03f86b0812f 0x25c38c81990372 0x174400f81af01fe 0x15b422d836f00ce) (w 0xc4c00981330376 0x7a2031c02700d6 0xaac15180d70932 0x49423b84cb0802))))) (q (q (q (q (w 0x6c403385d1089a 0x15b422d836f036e 0xc4c09980130376 0x9c22f8063084a) (w 0x81c38c406380d6 0x116c00f80ff00c6 0x4c09981bb0ada 0x6bc20b806b004e)) (q (w 0x15b4035845b06de 0x9c00981330376 0x12dc149831280c7 0x116c1b780630966) (w 0x4cc2b681bb00d6 0x1b640138013035e 0x61a013c9070027 0x14c40340638cb6))) (q (q (w 0x19e27d88810102 0x1ae0af881514a5 0xc0203fc5ff0cb9 0x63450f408181e6) (w 0xaec52d827b04fa 0x15dc28e80e6812f 0x89c142827d036a 0x4bc15a8a5b0472)) (q (w 0xbe419280970576 0x25e23780411072 0x227a04dc25708b9 0xb204fc66b09d6) (w 0x147429080ed0556 0x258c1c6816b03de 0x27c11f82bb04fe 0x19ac35582f908d6)))) (q (q (q (w 0x10441c846d0692 0x17840418576805b 0x27c00180b0813f 0x31601386e4816f) (w 0x10d43358625012d 0x1044588663085e 0xe9404d879c8083 0xe940208461086a)) (q (w 0x1b64062802d018a 0x4b440d40418dae 0x16e41af83170336 0xf8c3fd82570062) (w 0xc643881cb127e 0x18041ca801b0bb9 0x72c1bd89c906be 0x16942dc401b86ca))) (q (q (w 0x118c00d40978b66 0xe9437282570062 0x1b643ce8041004e 0x1b8c08883368063) (w 0xe94062848900fa 0xc636c80310f3a 0x1060e48475104d 0x1d4204dc32501d5)) (q (w 0x34621a84630896 0x13bc1db809b0ea1 0x298a04dc4090806 0x25c139851d0536) (w 0x119c04d85b90b66 0x26e068802d10e2 0xd34232844b05f1 0x43416f40d7885e)))))) (q (q (q (q (q (w 0x7b445140e785b6 0x39c14f82ab0786 0xd94215842f01ae 0x49c1cf40e7893a) (w 0x3ce335866f1126 0x374093839f0c15 0x15e441283ed04ea 0x11a41a680f306ea)) (q (w 0x1274073802d10e2 0x22206ec09b06ca 0x14741f781ed0166 0x3c415a8607032e) (w 0x37c075809701da 0xc9435588930cc2 0x19ac321860f0c12 0x21c420484030ea2))) (q (q (w 0x226068802d08ce 0x178405980df04d9 0xe2c02485e90c1a 0xb7c31e8639050a) (w 0x25c19584f305b6 0xd8c257404981d6 0xa9428e825904e6 0xc9416d848d146a)) (q (w 0x119c0448049071a 0x1024068802d10e2 0x9c372809b0806 0x28a016c3a50062) (w 0xc0c41a82f901ae 0x46414e851b02d2 0x944178395071e 0x1b7c0c283370502)))) (q (q (q (w 0x13742a7856b01ba 0xd9424486e30daa 0xb401386e5093a 0x11f2012c6d70062) (w 0x184c12b83e706f6 0x40419b86de805b 0xe9412b83e31416 0x9401386e50646)) (q (w 0xb437240498062 0x2ba4013804906ca 0x1232012c031004a 0x41c40a865b0512) (w 0x294c1f48a490d42 0x1014206857302be 0x1260c885cc805b 0x1b82001c003013d))) (q (q (w 0xf4408240898442 0x26e0808336812f 0x16541ba82831029 0x254204fc391072a) (w 0xa8409d8543007a 0x105407d868d01de 0xf2c063856b0182 0x54201ec96d0542)) (q (w 0x1344146830f00c2 0x22a43aa88a68147 0x159c1e780bd1286 0x6340a940b385de) (w 0x4e413240d18242 0x35e07d83a7094a 0x282c06ec4070e81 0x157c37286d504ae))))) (q (q (q (q (w 0x8841e88009099e 0x1b841e884530436 0x1f041a7859681bf 0xef441140e78ae6) (w 0x102c16580990482 0x3b62e881c481d7 0xe72078c0fb07aa 0xfc0f2407180e2)) (q (w 0x1d04370800901be 0xc02079c6e10012 0xfac0b180f70946 0x94c46940f787a6) (w 0x1b8400486de81f3 0x1b6c3ec86d481ff 0x3fc370821b01be 0x2b428340ff8112))) (q (q (w 0x3fc37241058156 0x241ec872881ff 0x3fa083c6e101fe 0x1722086c6e107b2) (w 0x141a088c6e11026 0x10ac08886e30482 0x2ac15384b901fe 0x72c04488f7015a)) (q (w 0x1b8408687c9020e 0x1f2421f80df0db6 0x1b840448107021a 0x1c72056c0df0db6) (w 0x3ce370800901e6 0x1b6c05687d9056d 0x2b4079808901be 0x3fe10d844081e7)))) (q (q (q (w 0x3ce37080ad01e6 0x1b8400480dd0e85 0x3742f382b681bb 0x1b8407980ff0b1e) (w 0x1b842298089015a 0x20da06ec0ad0e3e 0x2439487c9024a 0x22406e84530dc2)) (q (w 0x22637080ad0e3e 0x1b842eb80fb01ed 0x1cba056c0890dba 0x1ca43e485e708a6) (w 0x1b8411083dd0012 0x2604486dd015a 0x1b7437084cf0735 0x2406f86db0a8a))) (q (q (w 0x1b8420382208113 0x37c36d80090a8a 0x1b94370821b0daa 0x1b8404483dd08a6) (w 0x2261bd8a568013 0x9600480250db1 0x1b6a056c3270e81 0x1c9206ec6e3008e)) (q (w 0x37e00487270062 0x3ce3a180270e65 0x3de38680270e29 0x3fe2ea80fd037d) (w 0x3e63e0831101f1 0x1c4a083c0c50db5 0xc7c1a9410d85ae 0x5c43c84111848a))))))) (q (q (q (q (q (w 0x95c1af41219036 0x3e618e80f8824f 0x4b611f82eb1275 0xe31080031391) (w 0x1f341bd812701c1 0x90412b8941103a 0x26b41978748824f 0x42428c851b037a)) (q (w 0x1f3405589750122 0x12d40e58a6f0242 0x702055c2450012 0x16b432a88210682) (w 0x2425a8005054e 0x4860e0848a8213 0x1415387cf03e2 0x91a097c009096a))) (q (q (w 0xa9c07089ef0242 0x20c00484b5000a 0xb6a098c109025e 0x4ce1a6840d139a) (w 0x4d62b9818f0fa1 0x140a282f701cd 0x39e1208009096a 0x72c05583b50121)) (q (w 0x2341544091854e 0x12ec01681948157 0x3e451d402d8012 0xb431e40f984be) (w 0x2425d80050426 0x1340688606805b 0x12ec28983f700d6 0x144c335802d0012)))) (q (q (q (w 0x12ec00282f7028a 0x932016c2a70012 0x1446981870762 0x18fc32e82a70012) (w 0x1a840ee806280d7 0xd0419c83e9102a 0x12ec002819514a6 0xfda031c2a70012)) (q (w 0xb41118135009a 0x1417b81450a26 0xb615380090976 0x3460d8816104f1) (w 0x1ab42cc84f907f9 0x1ac31f82f30682 0xa9c00484bb00c6 0x1e440d4063805a))) (q (q (w 0x2243fd406b8f9a 0x151438b407984ae 0x4c02840898e32 0x16e428c82c6826b) (w 0x4e612b8ab106ae 0x25a209dc40d05a9 0x4440e6414586fe 0x4e609681388223)) (q (w 0x151400283730741 0x52e1568902828f 0x1ee4007843d0115 0x43c1be8167017e) (w 0x2341e585550226 0x3e2b3848100a6 0x3ec005805701b5 0x1b8a005c3cb017a))))) (q (w 0x35a007c00f01fe 0xbc3ce40538462 0xd6c224814a80af 0x12c02b800e8117) (w 0x25400540578db6 0x15c07b800f103a 0x1b6c36f80850096 0xb8012))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,65968578013640692493899283115903475718),(2,66527433515093),(3,1318928),(4,983093),(5,1013365997023174696),(6,116558232870965),(8,31435023117832311753842706),(9,17114497145),(10,257522661221307970811783872528),(13,3394588265863916740661),(15,123703179010133),(16,66800826099900788803485832),(18,7933054824774252634165),(19,17114521721),(20,572025875844210733),(22,38388006922701498959175721),(23,572025878998343733),(24,64987585124560023427915816),(26,28412966872745219692077060),(27,8191327264454791561351),(30,69521536662591675043340329),(31,1745097),(32,64986515060297305875529779),(33,9076694405056833142919),(34,17114652807),(35,139102516093015),(36,4095636594410358448172),(37,127008023060520),(39,76775940166527386445865045),(40,1144053407936053374),(41,1153060607929024727),(42,9799082121),(45,123709756710964),(46,7969916788280344584325),(47,7896161326732369788982),(49,2535556242401381662828099562471465),(50,13490004008),(51,77078097838970447452274728),(52,4990042280206309504225031604060308),(53,10773168785264147267624),(54,14942322109752514502662),(56,73752592536779443186270356),(57,549707644132965457773498335366),(58,53332488560657),(59,123709488275639),(60,314467599726956802538291429416),(61,1499188),(62,126457259958377),(63,2662677),(64,8043753310768959438996),(66,1499176),(68,963886881912619080),(69,9445881511203122716879),(70,15503909071),(71,71939794170722952454520884),(72,37782732284089649324269613),(73,77078282337941882249027756),(75,16980582615),(77,16980434981),(79,309521885453427073331346374676),(80,563003285439914025),(81,76775276020693091930775593),(82,14295408692),(83,954845044417790005),(85,1139537713949237461),(86,1035945570361876582),(87,5192928275960777912479512619638839),(89,15503909065),(90,53330340814865),(91,8052839653656173362303276259926022),(92,1237124),(95,1040450275608510599),(97,1013430876934627473),(98,14429438073),(99,999917878961954963),(100,139103053717710),(101,1040453574210543748),(102,68010194893611052574179473),(103,8523368657785120546951),(104,3837386676580139786281),(105,113260906021007),(106,9664471073),(108,8560329705973458854023),(110,117662039375993),(111,67707668218673696745103400),(112,378322711207911430),(113,139103322218702),(115,38388006922706447701188661),(116,549710667369788644338594611334),(117,4612122914325319295026),(118,1148541614534860960),(120,17114603733),(121,1035897191648772182),(122,9371513496330056687701),(123,819724409534857270),(124,572025878998384684),(126,1139537714150539464),(130,3210111804183201357847),(131,8456708182),(132,309516143240260349029465366550),(133,255041643134135797104123428904),(134,963870384137904182),(135,127007888613416),(136,562991738420314132),(137,127007888285736),(138,2576175535504770962805170025103432),(139,11074052148),(140,774709854475821097),(143,16711950551),(144,17282053273581560826584784789771436083),(145,85233956170207278378991634),(147,572025877924601909),(148,572013781216280623),(150,69822679785517),(151,2535556245424212792767326460485652),(152,170158299238524118616882695080334604959750),(153,37782769222615993248432188),(154,1139528367697019001),(155,1040432131183337622),(156,2576138397908276654110475494531118),(157,1837537373954220110),(158,819750800901324841),(159,468400752277372933),(160,1139537157682937943),(161,100063678734377),(162,68725651185709),(163,4686017986908295716949),(164,222105577119788),(170,1148544911391768617),(171,2039860),(172,69822142816288),(173,8560081975006121230376),(182,18740564052033868079972358),(183,68727664525357),(187,4686035998008270299209),(190,8560027909265772159036),(193,2287643987311497232388),(194,134156258173124),(196,1148544363044741160),(206,490931946432856068),(207,9408771827179080302737),(208,572017632728244265),(212,77380661308242536762572960),(213,968378385771675814),(214,572010482681323537),(217,1040453574143320214),(224,2109610787862814789968349610188870),(225,37782510923166812123602984),(227,1013430327178862800),(234,68010194893606654997430422),(236,118210990080145),(238,468430991934496847),(251,12684927028),(252,12684795956),(253,11074183220),(254,7859159749997756579892),(256,71335183493280218613456948),(257,314474552747709215714035966022),(258,2576135918400793430707230954848276),(265,572025878663061551),(266,3959857172),(267,53332153114644),(274,135254360293577),(275,222105442885678),(276,1040455223410811063),(277,140203236532430),(278,53332153114692),(279,631424986976031819071848169606),(281,9335124485016370446388),(282,31435465893736024822325253),(286,47834259382294),(302,14905541237433698803765),(303,572025878998401084),(304,563017030140936269),(308,9003074084490545111246),(311,549710667369640007405794680873),(325,68010194893611054185111712),(327,4685968444013792444464),(343,70123748560647611488903220),(352,74357940935342691024519315),(356,9261238420729274294334),(359,972894631259168916),(360,15503564852),(363,1139528365683712054),(368,9298113876332685008950),(369,26297235877344739200376853),(370,4685941425712012869679),(374,139103724740809),(375,127008023060627),(378,50033618231368),(380,224306412503116),(381,9371959417022582866041),(382,2007092),(386,97926828689894800309157892),(387,563007684292026421),(388,123709421158521),(391,13758963876),(394,139096341872727),(404,69827377815599),(406,15100813328),(411,16980435108),(414,70126220505421030774784055),(417,468414496172703761),(419,1013431976379170999),(426,2576175541549215593437579004493896),(430,120960709206068),(431,3173222820734921252885),(432,139103724708036),(436,123709689569425),(440,314474553005990655443782287404),(445,34088551882759),(459,1819524072003149856),(465,34088551882774),(467,15101255878),(469,224858516987950),(474,67625804152854),(479,1148544912935469256),(483,136354543091924),(484,16980295892),(486,609136020532996767301737037958),(493,15638257704),(496,68723168157732),(497,4685860351023115575332),(498,139103389163684),(505,4381532826993512873825977080553510),(506,21103948879496264838898684770952511529),(509,122060220833975),(520,3542193746401240399948),(521,426024),(522,9076811514592278274198),(524,122609976647877),(526,9372080996613356224566),(528,76775349789611552450289717),(530,7896161326732369723446),(531,1044954974143152261),(532,64987142393719795766599721),(542,1013428677710028948),(543,3800452665382795665449),(545,1040449724912550020),(555,314473645979548500905083387948),(573,128108608430120),(580,572025878663045173),(584,309517955854095904492445089833),(585,572025878998384695),(590,572010485164662857),(612,8523395679932775022742),(627,38388006882170751916015677),(635,572025878998401077),(646,51682885427219),(664,9298194951023394496617),(666,17114652870),(670,8486403093895547002934),(674,8322211925),(677,1035937873579024425),(703,123709689569486),(719,69822679760934),(742,4095636594410358423596),(745,53332622778385),(750,216055242866692),(751,16979329111),(753,68725181653069),(756,3318039),(764,1108012517094449353),(765,17114325164),(772,3350807),(774,3318043),(784,3252517),(795,468400752277233669),(796,217707194990636),(801,216060075294796),(808,16911933493),(821,222657145061452),(828,38387232159454252388393015),(840,17114652838),(894,4058752127208035786790),(918,130306355986516),(932,463922444504809545),(934,69827377741886),(938,13490077833),(941,67624126308374),(942,51682885394454),(945,9335151509363249086587),(974,442408),(975,8560262140434176327816),(976,1842001935952134150),(988,14295408774),(989,972888030498160785),(990,69827377872958),(992,69827377725500),(998,32989040255012),(1000,572010484829143110),(1004,4685936918815998140457),(1005,34088551882790),(1015,130300651741276),(1016,1157564204669730870),(1020,69827377856604),(1032,563017029335531597),(1034,490941842641748012),(1037,32989040254996),(1038,68723168157716),(1046,47832917008403),(1052,572010485097603104),(1071,3837386676580274069545),(1074,8389361723),(1075,468430992672219143),(1083,69827377455136),(1085,108312969494662),(1111,1824027674583752780),(1119,3837386668332997222436),(1125,56628540227631),(1127,68727664902197),(1141,9076770979996407218326),(1166,9076770979996205965462),(1170,69827377741879),(1171,572025878663061559),(1175,70125667499474967975755911),(1184,69822679785494),(1185,1108005919353659542),(1195,9335178535360133562461),(1203,119859586490514),(1211,391858251249369095),(1217,572025879535558743),(1221,4649079455616703496238),(1228,114905475432480),(1248,3209981195393813356548),(1251,68727664771117),(1276,1783478785128718412),(1281,572025878663061566),(1294,4685941425714160394281),(1295,224854221955118),(1296,29319882602901320837275694),(1297,4685941425713019543593),(1307,1035941177416278183),(1309,69827377856572),(1313,4058752127208505663561),(1317,572024229798355023),(1335,468430991934283783),(1344,319784162389303300),(1353,572025877991931983),(1368,69827176546359),(1391,69825297080375),(1394,243207025671061508),(1397,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xbc007c0850e19 0x2e00586dc80af 0x1c206bc3d5038d 0x4440ea8297012a) (w 0xc4407d80b9030a 0x93c12c88cf09b2 0x9043e084f70802 0x15541d2810d0ae6)) (q (w 0x5b2038c00907aa 0x95c1bd882d0ca2 0x1b7404280710396 0x24089800b008e) (w 0x1744045822a80e3 0x1c436e83db0dca 0x24042842480e3 0x177c27b86e28117))) (q (q (w 0x22c009872f04ae 0x1b74004801f00e2 0x1c636f800b074a 0x43c19d85fb00cd) (w 0x1d1c2b08535077e 0x1e741d283890386 0x24023848f00e2 0x22e0e1807080cf)) (q (w 0x19e0048067020d 0x2e60f780e103e1 0x132207fc0dd0011 0x10ac07f83c506fa) (w 0x8e403c81970b72 0x4b42cf837b0172 0xe2424783a30152 0xbc3ce82570396)))) (q (q (q (w 0xfc033879d091e 0x7bc00b803480cf 0x108200bc1cb03e2 0xd60048013124e) (w 0x4c01a80570e6d 0x24033848f00e2 0x37c04d83e2806b 0x1b8c0288257067a)) (q (w 0x117c00983db006a 0x24033848f00e2 0x4c075872e806b 0x108202bc0090396) (w 0x26e01780090026 0x1e40d78197051d 0x6c080821502b6 0x46c39283e306be))) (q (q (w 0x95c096859f067a 0x11ec04d86e300a2 0x123c038803500ca 0x240e580670026) (w 0x12e0258030806b 0x19c2478071006a 0xc1c37140358012 0x1cbc0288737000a)) (q (w 0x1c2a028c0090026 0xd404280658912 0x144247807100ce 0x146247807100ce) (w 0x14403cc0850219 0x19c0258009006a 0xd6004848f00e2 0x1aa025c3890385))))) (q (q (q (q (w 0x287c3e6827f02d6 0xd344fc82f90c42 0x10c40e588cb08ca 0xc2c0e04051885a) (w 0x14400a82db00ea 0xd344c54051854e 0x174c1bc801503ba 0x232c02887491486)) (q (w 0x12c29880ad0e42 0x11c0e58389006a 0x24417140158012 0x12e1f0881d0712) (w 0x12c39180fb01d9 0x82a025c3d500e2 0x1f340e581f101c2 0x1442e880ae80a3))) (q (q (w 0x1c8453782a70ca2 0xd402585310e8e 0x1c400480470712 0x2408380150dba) (w 0xd40458740802b 0x5601f80148097 0x272033c0350dbd 0x4015830500fe)) (q (w 0x4840a240018106 0x4bc00081310172 0xae15381090266 0x1f412083890dae) (w 0x1ae0338009006a 0x1b7404280f10e29 0x5403c801500d6 0x54007803f0012)))) (q (q (q (w 0x14f40158708802b 0xd4493824100ce 0xae00a80090712 0xc4421c84370821) (w 0x90451d87c10e9a 0x1c22033c38904ae 0xac038806701ce 0x1944028402b802a)) (q (w 0x43412b87db0256 0xe2401a802b015a 0xae0048047002a 0x48a023c4330cf1) (w 0x292c1b884e70c1a 0x143400b8adf04ba 0x16dc4c1804b0052 0xaa00bc4330ae6))) (q (q (w 0x3a014c085007e 0x3e0148015024e 0xdec4a081cb016d 0x1884014801504ae) (w 0x8e411386390bd2 0x4b44a0837b0172 0x72c094838904ae 0xd40148733002a)) (q (w 0x3e004800f00f2 0x19200ac04f0e5d 0x9040824029924e 0x1b74212801f1282) (w 0x62400a80290057 0x2401a800f0ada 0xc5425a80468053 0x1b8c0568089021a)))))) (q (q (q (q (q (w 0x15b400a80290012 0x2401a800f0312 0x151402b86dc802b 0x62439782fb0e2a) (w 0xb340048035001e 0xbc3884015802a 0x51c00b870a8053 0xd421982610052)) (q (w 0x15cc2c78009001e 0x54007802b002a 0xf2437140158012 0x1b6c042800f002a) (w 0x5600480c5001f 0x89c31c85e90005 0x2e411c86df0252 0x95c096894106f6))) (q (q (w 0x5401a83890396 0xe36a800f074a 0xd7c00d8a211035 0x4a409c84ef0db2) (w 0xe940e58031059a 0x1b7c004800f04ae 0x41c36a80350006 0x5e004800f074a)) (q (w 0x95c172810b0db1 0x5c00580030396 0x14a001c00f074a 0x1c4c38783cb0fe2) (w 0x41c00780170006 0xe00783a50012 0x3c1d281270da9 0x3c1d281070006)))) (q (q (q (w 0x1f400440038012 0x4a4085400b806a 0x72c005803f0db2 0x1b7c00783a504ae) (w 0x5436a8003006a 0x50c0044003810a 0x394021400b8006 0x23ac1fd8069059e)) (q (w 0x24744a18301079a 0x3e2b580c106fa 0x155420c80c90731 0x3c04a81f10ca2) (w 0x24744758a370082 0x10ac2b580c106fa 0x202007c03f07f6 0x3c06787b91286))) (q (q (w 0x15ac060837d123a 0xd2c35e400f8016 0x1b6441c846d0cd6 0x1eec06a8397115e) (w 0x89418180030182 0x28c00140158ad6 0x8940048027002f 0x266200dc00b0ad6)) (q (w 0x8c02e82e901aa 0x10ac1128015014e 0xbbc15e81b30eaa 0x2c060856b0036) (w 0x1b740078025001e 0x5648e8080801f 0x3e00780c50011 0x3c1e283cf0049))))) (q (q (q (q (w 0x15fc239400f8dba 0x111c1d383cb0516 0x10043e086e28037 0x2c2b584150036) (w 0x3ec05e83cb0ca2 0x4dc039401b801e 0x3a401e89670452 0x36c01b80550eaa)) (q (w 0x105406380fb0006 0x150c1e580bd0ad6 0x34a011c447068e 0x259c07781ab067e) (w 0x38a012c0c701d2 0x3341b4802100de 0x34053801d004a 0xd1c20a85430046))) (q (q (w 0x2c2b58077018e 0x2f41d383cb0036 0x41c007844701f6 0x10a2006c009074a) (w 0x2401d80590072 0x184221400f8006 0x12cc007892e8037 0x6c15e879e801f)) (q (w 0x9c112800f002e 0x3e2b584b30012 0xc00bc4bb0dad 0x2c006800f0012) (w 0x3c1e786d6801f 0x24001800d0976 0x2f44a18014801b 0xf141be80bf0f72)))) (q (q (q (w 0x3406e400f8ace 0x1e8409d40158012 0x1d743e88a930066 0x94c2488523039e) (w 0x10cc3e08a3b04c2 0xc10985731406 0x3436d401b8482 0x90405a86bc803b)) (q (w 0x8600186dd002a 0x6dc31b800115c9 0x34409980630222 0x2c0ff82a70212) (w 0xc00e8241000a 0x67c1df40018012 0x1c36f80bb04d6 0x2d401f86d70002))) (q (q (w 0x6c37280210482 0x7fc00686dd002a 0x6001801d0016 0x3c403180f90dc9) (w 0x9e40a981030326 0xc0dd8343009a 0x400a8241003a 0x6a2003c03f0dae)) (q (w 0x35c134401b8ba2 0x100426c86df0186 0x1b943e08a3b005a 0xcb435e836f0036) (w 0xfc2aa86d7000e 0x54120801d0006 0x1436c800107aa 0x22000c009003a))))))) (q (q (q (q (q (q (w 0xfc36b40078612 0x2400084bb002b 0x45436e401b8006 0x7c17a85731022) (w 0x1c6438b872306e6 0x425b84bb0112 0x2400d80130006 0xb042d5401f801a)) (q (w 0xc040c081df0b06 0x17e414a811910f6 0x15143968361066e 0x6c37182ed0a9e) (w 0x2c24080d90ad2 0x12dc00680ad003e 0x425980090006 0x6c36c400b803a))) (q (q (w 0x6743fc86e4803f 0x85c11681450132 0x12ec00e801f0816 0x6c00980030002) (w 0x1a000c00b0012 0x3400086dd0036 0x9ba001c4130003 0x4941f940078856)) (q (w 0x1b5436f800984ae 0xc1d28107078a 0x1b8c1ae841b0156 0x2e000807b0002) (w 0x55a006c0970dc1 0x2c006401b8002 0x4fc2ee400b8dc6 0x2c41fa8601036e)))) (q (q (q (w 0x83c15581d1010e 0x49451184f10b3e 0x95c25d81a109de 0x2e00580dc801b) (w 0x1b8200ec00100f5 0x1b7a005c00b0036 0x95c3a6842b04de 0x2c1e2800f0dc2)) (q (w 0x2a007c0030db6 0x4040fe401f924e 0x4742cf814f0392 0x8dc11d80490b9a) (w 0x1ef450e825f02de 0x5c00082570ae6 0x16c1808321007e 0x2c1ea80a5087a))) (q (q (w 0x1b8400f86dd0002 0x4ca007c003001e 0x1a9435686430756 0x10b442f825509f2) (w 0x10fc15386fd0862 0x4ea00bc4bb024a 0x13642cb85950756 0x15c4049818b0a22)) (q (w 0xc8419a822f027a 0x1140aa856109f6 0xb441df85350d22 0x1b7c3728001097a) (w 0xe9401f81ff002e 0xc00a800b020e 0x3c4372400b801e 0x1b84007800b0dba))))) (q (q (q (q (w 0x21dc22b89248017 0x1b52007c57302b2 0x2e00d800b003a 0x417e89570401) (w 0x5f415787f8802b 0x1c3a640178002 0x1cbc385872904ae 0x134400b8106800f)) (q (w 0x7e25b88be802f 0x102c00b81010dbe 0x2c00380a10daa 0x1e37080b3079e) (w 0x1cbc38b800d0e51 0x271c52583f4802f 0x21942b981a10652 0x1b8c00b840b020e))) (q (q (w 0x2a040c140218016 0x8d41218203040a 0x95c49287f9093a 0x84079871d0926) (w 0x152c00b840b0142 0x5e000800b0dc6 0x3c04784630fdd 0x2494558816f09da)) (q (w 0x123c005857304ae 0x1b8c00b81070002 0xa0c1bb8010801f 0x27c40a85e31022) (w 0x12ec0bb8243085e 0x10743e0849d0ae6 0x1c2c17080f70e12 0x4371800b001e)))) (q (q (q (w 0xc37180070dc2 0x1cbc0048728800f 0x7ec0fc8014801f 0x1b2405e81d90592) (w 0xf3c12b81ad0012 0x14cc11240118002 0x1b3a00ac3e5061e 0x7ec00f81bb03b2)) (q (w 0x4407980150202 0xf3c26e800b001e 0x1b5400080b309a2 0x7dc3b18ab0801f) (w 0x3f4119833709da 0x2c430486688023 0x12540e988670562 0x288c2cf820f09de))) (q (q (w 0x95c09281a1001a 0xbf4008854b0dbe 0x1b94000800b09ba 0x1c370800f0daa) (w 0x4c37040078006 0x1e36d80070016 0x2874006c33d0281 0x12dc006400f84ae)) (q (w 0x1b8c12b84d1001e 0x12f4007400d924e 0x2243ec84bb0282 0x2c49386e3001a) (w 0xbd41aa400d874a 0xb841b985730976 0x1c2c08682d700be 0x361d2800b001a)))))) (q (q (q (w 0x1d6c11e806d0291 0x27041da824312ee 0x642ca859d15d6 0x1d0c0c2821709b2) (w 0xe3c25d84b70502 0x3d43718373000a 0x3409a872f0e2a 0x4c1d282fd0006)) (q (w 0x1b8400080070016 0x45a002c00102ae 0x1436e40018002 0xf2c00486e4800b) (w 0x47c00586e10026 0x2c00d83c6800f 0xc00280070013 0x32c00084268007))) (q (q (w 0xf2c05e84471286 0x62b3808d097a 0x1e00180050dbe 0x14003800b0611) (w 0x47c000873e800f 0x1c00280030012 0x1d0daa 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h44 h58 h59 h64 h76 h78 h79 h92 h114 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1352,Z2329,Z3424⟩,⟨Z406,Z1712,(R u121 (R u114 Z2516 114) 121),Z3746⟩,⟨Z883,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2840 120),Z4041⟩,⟨(R u85 Z1107 85),(R u121 Z2100 121),(R u121 Z3132 121),(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u92 (R u76 Z1440 76) 92),Z2369,Z3491⟩,⟨(R u76 Z499 76),Z1770,(R (R Z2619 u59 59) u179 179),Z3816⟩,⟨Z943,Z1958,(R u57 Z2927 57),Z4112⟩,⟨(R u85 Z1157 85),Z2168,Z3204,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1513 32),(R u79 Z2412 79),Z3545⟩,⟨(R u76 Z548 76),Z1801,(R u114 Z2676 114),Z3902⟩,⟨(R Z988 u81 81),(R u101 Z1998 101),(R u121 Z2943 121),Z4152⟩,⟨(R u120 Z1218 120),Z2221,Z3260,(R u120 Z1218 120)⟩⟩,⟨⟨(R u76 Z182 76),(R u79 Z1591 79),Z2437,Z3644⟩,⟨(R u79 Z656 79),(R (R Z1844 u44 44) u164 164),(R u120 (R u114 Z2792 114) 120),(R (R Z3958 u14 14) u78 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2048,(R u121 Z3036 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1280 121),Z2270,Z3321,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2340,Z3430⟩,⟨(R Z429 u137 137),(R (R Z1737 u33 33) u50 50),(R u114 Z2591 114),Z3754⟩,⟨Z900,(R u37 Z1908 37),(R Z2858 u117 117),Z4053⟩,⟨(R u85 Z1111 85),Z2117,(R u121 Z3144 121),(R u85 Z1111 85)⟩⟩,⟨⟨Z88,(R u21 Z1456 21),(R Z2380 u78 78),Z3498⟩,⟨Z512,Z1774,Z2641,Z3823⟩,⟨Z954,(R u37 Z1969 37),(R u121 Z2931 121),Z4117⟩,⟨(R u85 Z1168 85),Z2188,Z3208,(R u85 Z1168 85)⟩⟩,⟨⟨Z151,Z1533,Z2416,Z3606⟩,⟨(R u79 Z555 79),(R Z1814 u97 97),(R u120 Z2680 120),Z3911⟩,⟨Z995,Z2016,(R u121 (R u114 Z2974 114) 121),Z995⟩,⟨Z1235,Z2255,Z3291,Z1235⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1597,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩,⟨(R u79 Z772 79),Z1866,(R u114 Z2796 114),Z4018⟩,⟨Z1076,Z2052,(R u121 Z3040 121),Z1076⟩,⟨Z1294,(R u37 Z2287 37),Z3326,Z1294⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 Z1372 92),(R Z2351 u14 14),Z3469⟩,⟨(R u65 Z449 65),(R u114 Z1752 114),Z2600,Z3765⟩,⟨(R u114 Z924 114),(R u37 Z1913 37),(R u120 Z2908 120),Z4058⟩,⟨(R u21 Z1133 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3168,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1481 85),Z2387,Z3505⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1787 u33 33),Z2645,Z3866⟩,⟨Z969,(R u37 Z1974 37),(R u121 Z2935 121),Z4124⟩,⟨(R u32 Z1187 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3227,(R u32 Z1187 32)⟩⟩,⟨⟨(R Z163 u12 12),(R u32 Z1554 32),(R u79 Z2421 79),Z3613⟩,⟨(R u92 (R u76 Z594 76) 92),Z1821,(R u120 (R u114 Z2685 114) 120),(R (R Z3943 u14 14) u78 78)⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2034 u56 56),(R u121 Z2978 121),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u57 Z1248 57),(R u76 Z2259 76),(R u120 Z3298 120),(R u57 Z1248 57)⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1608 32),Z2482,Z3666⟩,⟨(R u79 Z776 79),Z1870,Z2824,Z4025⟩,⟨(R u21 Z1081 21),Z2064,Z3105,(R u21 Z1081 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3352,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u92 (R u76 Z1428 76) 92),Z2358,Z3473⟩,⟨Z479,(R u114 Z1757 114),Z2613,Z3774⟩,⟨(R Z930 u81 81),(R u101 Z1934 101),(R u57 Z2923 57),Z4104⟩,⟨(R u21 Z1143 21),Z2164,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1501 32),Z2399,Z3521⟩,⟨(R u79 (R u76 Z543 76) 79),Z1797,Z2657,Z3871⟩,⟨Z981,(R u101 Z1988 101),(R u121 Z2939 121),Z4134⟩,⟨Z1194,Z2217,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1194⟩⟩,⟨⟨(R u76 Z176 76),(R u32 Z1562 32),(R u79 Z2427 79),Z3637⟩,⟨(R u92 (R u76 Z611 76) 92),Z1831,Z2753,(R (R Z3950 u14 14) u78 78)⟩,⟨(R u92 Z1020 92),Z2044,(R u121 Z2982 121),(R u92 Z1020 92)⟩,⟨(R u121 Z1268 121),(R u76 Z2265 76),Z3317,(R u121 Z1268 121)⟩⟩,⟨⟨Z402,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2486,Z3690⟩,⟨(R u79 (R u76 Z808 76) 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2830 u53 53) u56 56),Z4034⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),(R u57 Z3117 57),(R u85 Z1103 85)⟩,⟨(R u92 Z1326 92),(R u101 Z2317 101),Z3415,(R u92 Z1326 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1353,Z2330,Z3425⟩,⟨(R u1 Z408 1),Z1723,(R u114 Z2588 114),Z3749⟩,⟨Z894,Z1905,(R u120 Z2841 120),Z4043⟩,⟨(R u85 Z1108 85),(R u121 Z2102 121),(R u121 Z3137 121),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z70 65),(R (R u92 Z1442 92) u96 96),Z2372,Z3493⟩,⟨(R u76 Z500 76),Z1771,Z2630,Z3817⟩,⟨Z944,(R u37 Z1959 37),(R u57 Z2928 57),Z4113⟩,⟨(R u85 Z1159 85),Z2169,Z3205,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1515 32),Z2413,Z3557⟩,⟨(R u79 Z550 79),Z1808,(R u114 Z2677 114),Z3907⟩,⟨Z989,(R u101 Z2000 101),(R u121 Z2944 121),Z4153⟩,⟨(R u120 Z1221 120),Z2222,Z3261,(R u120 Z1221 120)⟩⟩,⟨⟨(R u76 Z185 76),Z1592,Z2439,Z3645⟩,⟨(R (R Z669 u69 69) u78 78),Z1845,(R u120 Z2793 120),(R (R Z3959 u14 14) u78 78)⟩,⟨(R u85 Z1060 85),(R u120 Z2049 120),(R u121 Z3037 121),(R u85 Z1060 85)⟩,⟨(R Z1282 u81 81),Z2276,Z3322,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2341,Z3445⟩,⟨(R u65 Z434 65),Z1749,(R u114 Z2592 114),Z3755⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1910 37),(R u120 Z2887 120),Z4054⟩,⟨Z1129,Z2122,(R u121 Z3150 121),Z1129⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1461 21),Z2382,Z3500⟩,⟨Z528,Z1775,Z2642,Z3824⟩,⟨Z956,(R u37 Z1970 37),(R u121 Z2932 121),Z4121⟩,⟨(R u85 Z1169 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3209,(R u85 Z1169 85)⟩⟩,⟨⟨Z157,Z1544,(R u79 Z2417 79),Z3608⟩,⟨(R u79 Z556 79),(R Z1817 u97 97),Z2681,Z3915⟩,⟨Z1001,Z2020,(R u121 Z2975 121),Z1001⟩,⟨(R u57 Z1239 57),(R u76 Z2256 76),(R u120 Z3292 120),(R u57 Z1239 57)⟩⟩,⟨⟨(R u79 Z331 79),(R u79 Z1598 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩,⟨(R u79 Z773 79),Z1867,(R u114 Z2797 114),Z4022⟩,⟨(R u21 Z1077 21),(R u120 Z2054 120),(R u121 Z3041 121),(R u21 Z1077 21)⟩,⟨Z1296,(R u37 Z2290 37),Z3327,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 Z1376 92),(R Z2353 u14 14),Z3470⟩,⟨(R u65 Z450 65),Z1753,Z2604,Z3767⟩,⟨(R u114 Z925 114),(R u37 Z1914 37),(R u120 Z2909 120),Z4063⟩,⟨(R u21 Z1140 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3178,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1482 85),Z2388,Z3506⟩,⟨(R (R Z537 u12 12) u15 15),(R Z1788 u33 33),Z2647,Z3867⟩,⟨Z971,(R Z1983 u167 167),(R u121 Z2936 121),Z4126⟩,⟨Z1188,Z2201,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1188⟩⟩,⟨⟨(R Z165 u12 12),(R u32 Z1557 32),(R u79 Z2424 79),Z3632⟩,⟨(R u92 (R u76 Z597 76) 92),Z1822,(R u120 (R u114 Z2686 114) 120),(R (R Z3944 u14 14) u78 78)⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2035 u56 56),(R u121 Z2979 121),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u57 Z1251 57),Z2261,(R u120 Z3301 120),(R u57 Z1251 57)⟩⟩,⟨⟨(R Z349 u69 69),(R u32 Z1609 32),Z2483,Z3668⟩,⟨Z777,(R u37 Z1873 37),Z2826,Z4027⟩,⟨(R u21 Z1082 21),(R u57 Z2067 57),(R u57 Z3106 57),(R u21 Z1082 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3357,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u92 (R u76 Z1430 76) 92),Z2361,Z3475⟩,⟨(R (R Z480 u12 12) u14 14),(R u114 Z1758 114),(R (R Z2615 u59 59) u179 179),Z3810⟩,⟨Z936,(R u101 Z1936 101),(R u57 Z2924 57),Z4105⟩,⟨(R u21 Z1144 21),Z2165,(R (R Z3183 u58 58) u190 190),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1504 32),(R Z2406 u15 15),Z3522⟩,⟨(R u79 (R u76 Z544 76) 79),Z1798,Z2667,Z3872⟩,⟨Z982,(R u101 Z1995 101),(R u121 Z2940 121),Z4139⟩,⟨(R u32 Z1199 32),Z2218,Z3240,(R u32 Z1199 32)⟩⟩,⟨⟨(R u76 Z178 76),Z1566,(R u79 Z2428 79),Z3639⟩,⟨(R u76 Z613 76),(R (R Z1839 u44 44) u164 164),(R (R (R Z2776 u50 50) u53 53) u56 56),(R (R Z3951 u14 14) u78 78)⟩,⟨Z1038,(R u120 Z2045 120),(R u121 Z3026 121),Z1038⟩,⟨(R u121 Z1271 121),(R u76 Z2267 76),Z3318,(R u121 Z1271 121)⟩⟩,⟨⟨Z403,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2487,Z3694⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 Z1889 101),(R u120 Z2837 120),Z4038⟩,⟨(R u85 Z1104 85),(R u57 Z2080 57),(R u57 Z3118 57),(R u85 Z1104 85)⟩,⟨(R u92 Z1328 92),(R u101 Z2320 101),Z3417,(R u92 Z1328 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1355,Z2332,Z3427⟩,⟨(R u1 Z414 1),Z1727,(R u114 Z2589 114),Z3752⟩,⟨Z895,(R u37 Z1906 37),Z2849,Z4048⟩,⟨(R u85 Z1109 85),(R u121 Z2106 121),(R u121 Z3138 121),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1449 21),(R Z2377 u78 78),Z3495⟩,⟨(R u76 Z501 76),Z1772,Z2636,Z3820⟩,⟨Z945,(R u37 Z1960 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4114⟩,⟨(R u85 Z1166 85),Z2170,Z3206,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1518,Z2414,Z3559⟩,⟨(R u79 Z551 79),Z1811,(R u120 Z2678 120),Z3908⟩,⟨Z990,Z2009,(R u121 Z2945 121),Z4166⟩,⟨(R u120 Z1224 120),(R u76 Z2253 76),Z3262,(R u120 Z1224 120)⟩⟩,⟨⟨(R u76 Z187 76),(R u79 Z1595 79),Z2444,Z3647⟩,⟨(R u79 Z760 79),Z1855,(R u120 Z2794 120),(R (R Z3960 u14 14) u78 78)⟩,⟨(R u85 Z1066 85),Z2050,(R u121 Z3038 121),(R u85 Z1066 85)⟩,⟨Z1288,(R u37 Z2278 37),Z3323,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2343,Z3447⟩,⟨(R u65 Z440 65),(R u114 Z1750 114),(R u114 Z2593 114),Z3756⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1911 37),(R u120 Z2906 120),Z4055⟩,⟨(R u21 Z1130 21),Z2135,(R Z3155 u117 117),(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1462 21),Z2383,Z3501⟩,⟨Z532,Z1782,Z2643,Z3825⟩,⟨(R Z959 u17 17),(R u37 Z1971 37),(R u121 Z2933 121),Z4122⟩,⟨(R u85 Z1170 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3210,(R u85 Z1170 85)⟩⟩,⟨⟨Z160,(R (R Z1547 u78 78) u96 96),(R u79 Z2418 79),Z3610⟩,⟨(R u79 Z557 79),Z1818,Z2683,Z3916⟩,⟨Z1002,Z2022,(R u121 Z2976 121),Z1002⟩,⟨(R u57 Z1242 57),Z2257,Z3293,(R u57 Z1242 57)⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1599 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨(R u79 Z774 79),Z1868,Z2806,Z4023⟩,⟨(R u21 Z1078 21),(R u120 Z2056 120),Z3052,(R u21 Z1078 21)⟩,⟨Z1305,(R Z2299 u173 173),Z3328,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1393,(R Z2354 u14 14),Z3471⟩,⟨Z459,(R u114 Z1754 114),Z2606,Z3769⟩,⟨(R u114 Z927 114),(R u101 Z1932 101),(R u120 Z2910 120),Z4064⟩,⟨(R u21 Z1141 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1487 85),Z2390,Z3517⟩,⟨(R u79 (R u76 Z539 76) 79),(R Z1791 u33 33),Z2655,Z3868⟩,⟨Z972,(R u101 Z1985 101),(R u121 Z2937 121),Z4131⟩,⟨(R u32 Z1190 32),Z2207,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u32 Z1190 32)⟩⟩,⟨⟨(R u76 Z172 76),(R u32 Z1558 32),Z2425,Z3633⟩,⟨(R u92 (R u76 Z601 76) 92),Z1824,(R u114 Z2689 114),(R (R Z3945 u14 14) u78 78)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2042,(R u121 (R u114 Z2980 114) 121),(R (R Z1015 u28 28) u148 148)⟩,⟨(R Z1256 u17 17),(R u76 Z2262 76),(R u120 Z3304 120),(R Z1256 u17 17)⟩⟩,⟨⟨(R Z376 u136 136),(R u32 Z1614 32),Z2484,Z3670⟩,⟨(R u32 Z797 32),(R u37 Z1875 37),(R (R Z2827 u53 53) u56 56),Z4032⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),(R u57 Z3111 57),(R u21 Z1083 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3359,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u92 (R u76 Z1434 76) 92),Z2366,Z3488⟩,⟨(R (R Z481 u12 12) u14 14),(R Z1760 u97 97),(R (R Z2616 u59 59) u179 179),Z3811⟩,⟨Z941,(R u101 Z1937 101),(R u57 Z2925 57),Z4107⟩,⟨(R Z1154 u151 151),Z2166,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z126 65),Z1507,Z2409,Z3524⟩,⟨(R u79 (R u76 Z545 76) 79),Z1799,(R u120 (R u114 Z2674 114) 120),(R (R Z3896 u14 14) u78 78)⟩,⟨(R Z983 u81 81),(R u101 Z1996 101),(R u121 Z2941 121),Z4140⟩,⟨(R Z1205 u56 56),Z2219,Z3258,(R Z1205 u56 56)⟩⟩,⟨⟨Z180,Z1571,Z2429,Z3641⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R Z1842 u44 44) u164 164),(R u120 (R u114 Z2790 114) 120),(R (R Z3952 u14 14) u78 78)⟩,⟨(R u21 Z1044 21),Z2046,(R u121 Z3027 121),(R u21 Z1044 21)⟩,⟨(R u121 Z1274 121),(R u76 Z2268 76),Z3319,(R u121 Z1274 121)⟩⟩,⟨⟨Z404,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2488,Z3742⟩,⟨(R u79 Z812 79),(R u101 Z1891 101),(R u120 Z2838 120),Z4039⟩,⟨(R u85 Z1105 85),(R u121 Z2093 121),(R u57 Z3124 57),(R u85 Z1105 85)⟩,⟨Z1339,(R u101 Z2322 101),Z3418,Z1339⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1358,Z2335,Z3428⟩,⟨(R u1 Z420 1),(R (R Z1735 u33 33) u50 50),(R u114 Z2590 114),Z3753⟩,⟨Z897,(R u37 Z1907 37),Z2850,Z4049⟩,⟨(R u85 Z1110 85),(R u121 Z2109 121),(R u121 Z3143 121),(R u85 Z1110 85)⟩⟩,⟨⟨Z87,(R u21 Z1452 21),(R Z2379 u78 78),Z3496⟩,⟨(R Z510 u78 78),Z1773,Z2639,Z3821⟩,⟨Z946,(R u37 Z1961 37),(R u121 Z2930 121),Z4115⟩,⟨(R u85 Z1167 85),Z2185,Z3207,(R u85 Z1167 85)⟩⟩,⟨⟨Z141,(R Z1525 u14 14),(R u79 Z2415 79),Z3602⟩,⟨Z554,(R Z1813 u97 97),(R u120 Z2679 120),Z3909⟩,⟨Z992,Z2011,(R u121 Z2973 121),Z4167⟩,⟨(R u120 Z1227 120),Z2254,Z3263,(R u120 Z1227 120)⟩⟩,⟨⟨Z286,(R u79 Z1596 79),Z2450,Z3649⟩,⟨(R u79 Z771 79),Z1865,(R u120 Z2795 120),Z4017⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 Z2051 120),(R u121 Z3039 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1293,(R u37 Z2284 37),Z3325,Z1293⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2346,Z3449⟩,⟨(R u65 Z446 65),Z1751,Z2594,Z3757⟩,⟨(R u114 Z922 114),(R u37 Z1912 37),(R u120 Z2907 120),Z4056⟩,⟨(R u21 Z1131 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3158,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1475 85),Z2385,Z3503⟩,⟨(R (R Z533 u12 12) u15 15),Z1785,Z2644,Z3854⟩,⟨(R Z962 u17 17),(R u37 Z1972 37),(R u121 Z2934 121),Z4123⟩,⟨Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3211,Z1182⟩⟩,⟨⟨(R Z162 u12 12),Z1553,Z2420,Z3611⟩,⟨Z558,Z1819,(R u120 (R u114 Z2684 114) 120),Z3917⟩,⟨(R (R Z1011 u28 28) u148 148),Z2029,(R u121 (R u114 Z2977 114) 121),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u57 Z1245 57),(R u76 Z2258 76),(R u120 Z3295 120),(R u57 Z1245 57)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1601 u96 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u79 Z775 79),Z1869,Z2823,Z4024⟩,⟨(R u21 Z1080 21),(R u120 Z2057 120),Z3099,(R u21 Z1080 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3351,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u92 (R u76 Z1423 76) 92),Z2356,Z3472⟩,⟨Z469,(R u114 Z1755 114),Z2610,Z3773⟩,⟨(R u114 Z929 114),(R u101 Z1933 101),(R u120 Z2911 120),Z4103⟩,⟨(R u21 Z1142 21),Z2161,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1500,Z2394,Z3519⟩,⟨(R u76 Z542 76),Z1796,Z2656,Z3870⟩,⟨Z980,(R u101 Z1986 101),(R u121 Z2938 121),Z4132⟩,⟨(R u32 Z1193 32),Z2214,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u32 Z1193 32)⟩⟩,⟨⟨(R u76 Z175 76),(R u32 Z1560 32),(R u79 Z2426 79),Z3635⟩,⟨(R u92 (R u76 Z610 76) 92),Z1825,(R u120 Z2692 120),(R (R Z3949 u14 14) u78 78)⟩,⟨Z1016,(R u120 Z2043 120),(R u121 (R u114 Z2981 114) 121),Z1016⟩,⟨(R u121 Z1265 121),(R u76 Z2264 76),(R u120 Z3307 120),(R u121 Z1265 121)⟩⟩,⟨⟨Z401,(R u32 Z1620 32),Z2485,Z3689⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u37 Z1879 37),(R (R Z2829 u53 53) u56 56),Z4033⟩,⟨(R u21 Z1085 21),(R u57 Z2074 57),(R u57 Z3112 57),(R u21 Z1085 21)⟩,⟨(R u92 Z1325 92),(R u101 Z2316 101),Z3412,(R u92 Z1325 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u92 (R u76 Z1436 76) 92),Z2367,Z3489⟩,⟨(R u76 Z489 76),Z1765,(R (R Z2618 u59 59) u179 179),Z3813⟩,⟨Z942,(R u101 Z1940 101),(R u57 Z2926 57),Z4111⟩,⟨(R u85 Z1156 85),Z2167,Z3187,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1511 32),Z2411,Z3525⟩,⟨(R u76 Z547 76),Z1800,(R u114 Z2675 114),Z3901⟩,⟨(R Z985 u81 81),(R u101 Z1997 101),(R u121 Z2942 121),Z4151⟩,⟨(R u120 Z1215 120),Z2220,Z3259,(R u120 Z1215 120)⟩⟩,⟨⟨(R u76 Z181 76),(R Z1579 u15 15),Z2435,Z3642⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1843 u44 44) u164 164),(R u120 (R u114 Z2791 114) 120),(R (R Z3954 u14 14) u78 78)⟩,⟨(R u21 Z1046 21),(R u120 Z2047 120),(R u121 Z3028 121),(R u21 Z1046 21)⟩,⟨(R u121 Z1277 121),(R u76 Z2269 76),Z3320,(R u121 Z1277 121)⟩⟩,⟨⟨Z405,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3745⟩,⟨(R u76 Z821 76),(R u101 Z1895 101),(R u120 Z2839 120),Z4040⟩,⟨(R u85 Z1106 85),(R u121 Z2096 121),(R Z3129 u53 53),(R u85 Z1106 85)⟩,⟨Z1341,Z2325,Z3420,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
