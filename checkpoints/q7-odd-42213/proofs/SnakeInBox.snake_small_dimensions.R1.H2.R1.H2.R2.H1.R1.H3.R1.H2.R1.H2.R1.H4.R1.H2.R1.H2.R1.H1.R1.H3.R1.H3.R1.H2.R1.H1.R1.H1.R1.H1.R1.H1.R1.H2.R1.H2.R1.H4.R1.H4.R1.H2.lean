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
private def s2601304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080472116) (lf 57349) (lf 57349)) (lf 1053944579064430754) (lf 14027448463) (lf 15638077617)) (node (node (lf 110510650499205) (lf 136354475212896) (lf 110510650499205) (lf 110510650499205)) (lf 33538661834789) (lf 9076798002144061571222) (lf 139105067049149)) (node (lf 1499287) (lf 11732696719070832541742) (lf 69825364451415) (lf 3277083)) (node (lf 11611218085) (lf 8486430125394151096454) (lf 9076870068535266394278) (lf 3195259))) (node (node (node (lf 1335443) (lf 139650191573046) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 14027448521) (lf 2007267)) (node (node (lf 13892968591) (lf 17047715966) (lf 13892968591) (lf 13892968591)) (lf 34638307581975) (lf 15101272277) (lf 69826438225983)) (node (lf 1777813) (lf 4161142816) (lf 140202699579599) (lf 3309867)) (node (lf 88859811084653856798556166) (lf 8560262142083443769540) (lf 15638257833) (lf 16912613392))) (node (node (node (lf 11074183301) (lf 16644595832) (lf 11074183301) (lf 11074183301)) (lf 12819226767) (lf 5839151123) (lf 16712114389)) (node (lf 10134659219) (lf 136351657132200) (lf 14832853147) (lf 141304358969569)) (node (lf 414348759649124364) (lf 117111747322053) (lf 8302034753247350751392) (lf 3211591)) (node (lf 26940786663433) (lf 1794253) (lf 1958123) (lf 15435874339))) (node (node (node (lf 13355835527) (lf 126458065109076) (lf 13355835527) (lf 13355835527)) (lf 797232803100295312) (lf 121510330671253) (lf 16577650871)) (node (lf 12147925139) (lf 4094074925) (lf 139103053766869) (lf 3326211)) (node (lf 15100813457) (lf 56629748359175) (lf 1099008067021340836) (lf 3293535)) (node (lf 8560081976655523119240) (lf 14832738501) (lf 13503584176538449985582) (lf 117659019165736)))) (node (node (node (node (lf 155655) (lf 139650057355316) (lf 155655) (lf 155655)) (lf 3288702989) (lf 16040845519) (lf 1153052362329948336)) (node (node (lf 13490266249) (lf 15772467302) (lf 13490266249) (lf 13490266249)) (lf 29140413874196) (lf 123709622509781) (lf 141304224522429)) (node (lf 14429905047) (lf 12819292335) (lf 123710025195735) (lf 3309861)) (node (lf 11611185285) (lf 57729259987013) (lf 9076870067985174806694) (lf 10939924496))) (node (node (node (lf 1409359877) (lf 14228676692) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 123709085556937) (lf 2023651)) (node (lf 2951695242168969035784) (lf 34088551759894) (lf 15101272265) (lf 69826371108926)) (node (lf 1269787) (lf 581699) (lf 9371954918371161194702) (lf 3326257)) (node (lf 127005875314855) (lf 8560262142083443769480) (lf 1908937) (lf 12080021539))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (lf 3288719401) (lf 14698602707) (lf 16980549813)) (node (lf 12013756563) (lf 4228341811) (lf 16846119067) (lf 17249050849)) (node (lf 855771900466610318) (lf 117111478853765) (lf 9445746396616225063072) (lf 3342663)) (node (lf 468396903785332744) (lf 1925327) (lf 1941709) (lf 16643981347))) (node (node (node (lf 7305658333200028598407) (lf 16913170516) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3557187603) (lf 9002984002601856041108) (lf 8523833435)) (node (lf 14295670933) (lf 139100906021045) (lf 139103053717709) (lf 3293449)) (node (lf 417827) (lf 98531217785703672605851654) (lf 61029808365639) (lf 3228003)) (node (lf 385059) (lf 14832738445) (lf 17114718415) (lf 15771959336)))) (node (node (node (node (lf 9518817198302440767492) (lf 116560447045686) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 53331750412361) (lf 1007699)) (node (node (lf 112709673787525) (lf 16643981419) (lf 112709673787525) (lf 112709673787525)) (lf 12685058197) (lf 123709622509769) (lf 9445872513900345000124)) (node (lf 14429905047) (lf 1144019321196298414) (lf 140202833862871) (lf 3227943)) (node (lf 30239724216359) (lf 468418346611163204) (lf 57731273269289) (lf 9664225296))) (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 15101206729) (lf 2056403)) (node (lf 7674638256168252850316) (lf 105015642742935) (lf 1794139) (lf 9445881521099733975230)) (node (lf 14698373275) (lf 1630403) (lf 53332689952801) (lf 3326271)) (node (lf 127005875298439) (lf 745549) (lf 15638012073) (lf 548899))) (node (node (node (lf 2617434119) (lf 126457259802696) (lf 2617434119) (lf 2617434119)) (lf 3288670225) (lf 1744981) (lf 17114800375)) (node (lf 3556941843) (lf 12819325083) (lf 6510321755) (lf 3187075)) (node (lf 999903581216882830) (lf 14295801989) (lf 15235326117) (lf 3260747)) (node (lf 11342766245) (lf 1679437) (lf 15906480301) (lf 17046683683))) (node (node (node (lf 40134925950981) (lf 14362173526) (lf 40134925950981) (lf 40134925950981)) (lf 12282405043) (lf 52232641372183) (lf 17114833147)) (node (lf 47832446984211) (lf 1564735) (lf 1135028616763703500) (lf 3277077)) (node (lf 1466531) (lf 113812943986823) (lf 495453140528414758) (lf 3244399)) (node (lf 1433773) (lf 6376005711) (lf 140203773452463) (lf 100067638165556)))) (node (node (node (node (lf 1597573) (lf 12214689846) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 53331750363153) (lf 679987)) (node (node (lf 11745239183) (lf 17046683755) (lf 11745239183) (lf 11745239183)) (lf 1499191) (lf 14564384969) (lf 2089087)) (node (lf 1237129) (lf 4094042145) (lf 17114603743) (lf 3162411)) (node (lf 56627600613383) (lf 468418346611146760) (lf 15638257865) (lf 123154966773776))) (node (node (node (lf 13221568645) (lf 1925187) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 5839167571) (lf 1728691)) (node (lf 1543675923) (lf 2039991) (lf 6376087635) (lf 141304359002361)) (node (lf 6241394709) (lf 46734412161093) (lf 53332622934048) (lf 3260741)) (node (lf 8486322024707295297670) (lf 876635) (lf 909419) (lf 14228414548))) (node (node (node (lf 10134560903) (lf 16913072200) (lf 10134560903) (lf 10134560903)) (lf 11879702673) (lf 46734747664404) (lf 17114783959)) (node (lf 5704425477) (lf 1548349) (lf 6510321741) (lf 3252619)) (node (lf 794657) (lf 56630151028807) (lf 1099008067021586596) (lf 3211601)) (node (lf 11342766217) (lf 5167947789) (lf 1957999) (lf 11274838056))) (node (node (node (lf 9731907719) (lf 139652339056726) (lf 9731907719) (lf 9731907719)) (lf 12282388627) (lf 51682885550102) (lf 17114816699)) (node (lf 1237139) (lf 8523341879) (lf 69825498701915) (lf 3277079)) (node (lf 29139809902597) (lf 127008023109831) (lf 128108608413863) (lf 3342703)) (node (lf 1532079) (lf 7449862223) (lf 17248936169) (lf 116560312827956))))) (node (node (node (node (node (lf 155653) (lf 15772057652) (lf 155653) (lf 155653)) (lf 1417261) (lf 14966972615) (lf 1153052362330144976)) (node (node (lf 13490004101) (lf 16913268832) (lf 13490004101) (lf 13490004101)) (lf 33538661720085) (lf 9076770979996205891734) (lf 141304224719037)) (node (lf 1761431) (lf 12819325111) (lf 69825364418639) (lf 3178789)) (node (lf 12148088997) (lf 8486466157489704943750) (lf 8781695141208057757862) (lf 3219847))) (node (node (node (lf 1597587) (lf 13422362691) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 15101206735) (lf 2007251)) (node (lf 927837190414786694) (lf 34088551858214) (lf 136903762026697) (lf 69827176546398)) (node (lf 1777825) (lf 4026925088) (lf 14967038159) (lf 3326251)) (node (lf 88859811120685952352403462) (lf 7969930299079227113608) (lf 136904835915977) (lf 139647641436176))) (node (node (node (lf 13221666949) (lf 2064451) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 14430150867) (lf 16712114357)) (node (lf 10403094675) (lf 4228358203) (lf 16846151899) (lf 17249067233)) (node (lf 414364153214615564) (lf 13758963909) (lf 9445746397716005191840) (lf 3227975)) (node (lf 26940786647049) (lf 1925325) (lf 1925347) (lf 15436374118))) (node (node (node (lf 11208417415) (lf 14227955796) (lf 11208417415) (lf 11208417415)) (lf 1466419) (lf 9003002018649834406084) (lf 2039929)) (node (lf 14295408787) (lf 499765) (lf 123709890928845) (lf 3350935)) (node (lf 15100813457) (lf 56630687948871) (lf 1892455) (lf 3318163)) (node (lf 385069) (lf 15906480325) (lf 17114718439) (lf 123156577386536)))) (node (node (node (node (lf 286727) (lf 12214362166) (lf 286727) (lf 286727)) (lf 4094009381) (lf 16040714383) (lf 1153052362061512880)) (node (node (lf 7379454313395251101828) (lf 136354877866086) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 32988905898004) (lf 119311441764553) (lf 139104127525053)) (node (lf 14429642899) (lf 140200551833775) (lf 140202833862875) (lf 3326245)) (node (lf 12148056197) (lf 40136939708425) (lf 1908841) (lf 92368640737296))) (node (node (node (lf 2483101701) (lf 14362001475) (lf 2483101701) (lf 2483101701)) (lf 3154436111) (lf 14027432137) (lf 2023635)) (node (lf 114908697059465) (lf 12819292327) (lf 16711950553) (lf 141304358985967)) (node (lf 1270064576834265106) (lf 680003) (lf 1843297) (lf 3227955)) (node (lf 127004935774343) (lf 8560262142083443753096) (lf 1908905) (lf 12080930868))) (node (node (node (lf 1543577607) (lf 116561655005256) (lf 1543577607) (lf 1543577607)) (lf 3288719377) (lf 14430134419) (lf 2007253)) (node (lf 14161240211) (lf 12819341499) (lf 9224371956933029675162) (lf 17249018081)) (node (lf 999887088542466190) (lf 13490495621) (lf 1859683) (lf 3162443)) (node (lf 468400752277372936) (lf 1794243) (lf 1941677) (lf 16644333688))) (node (node (node (lf 1122313) (lf 139652204838996) (lf 1122313) (lf 1122313)) (lf 3959873587) (lf 9003002017000365523092) (lf 8523833403)) (node (lf 117110136283269) (lf 139100905971885) (lf 1008927827197329612) (lf 3326217)) (node (lf 811043) (lf 98531217821735768159698950) (lf 61029808365607) (lf 3309923)) (node (lf 483375) (lf 8707854109071898083468) (lf 17114718383) (lf 136350717116456)))) (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (lf 11879686285) (lf 53331750412305) (lf 1007667)) (node (node (lf 112711552868493) (lf 16644923512) (lf 112711552868493) (lf 112711552868493)) (lf 12148056213) (lf 136904298930391) (lf 9445872513899808129212)) (node (lf 118209782145159) (lf 4228358193) (lf 15101321431) (lf 3260711)) (node (lf 56628003282983) (lf 360328107062231048) (lf 66527500509225) (lf 13087408144))) (node (node (node (lf 4630814725) (lf 15435874371) (lf 4630814725) (lf 4630814725)) (lf 4058562945784431820814) (lf 14027399313) (lf 2056371)) (node (lf 7674638256168252850312) (lf 9076653868811560468630) (lf 6376104027) (lf 9445881521099197104318)) (node (lf 119859250946194) (lf 1728707) (lf 53332555735073) (lf 3350935)) (node (lf 6715398561535624495238) (lf 647235) (lf 16712016073) (lf 1335363))) (node (node (node (lf 4764917767) (lf 13422649416) (lf 4764917767) (lf 4764917767)) (lf 11215841098488869093392) (lf 51132995510293) (lf 16712130791)) (node (lf 5704425491) (lf 12550824091) (lf 6241869909) (lf 3195139)) (node (lf 1318945) (lf 7822338331541218279556) (lf 15637979301) (lf 3293515)) (node (lf 11879653543) (lf 5436448837) (lf 16980484301) (lf 17046986878))) (node (node (node (lf 40134926016521) (lf 15772336214) (lf 40134926016521) (lf 40134926016521)) (lf 12550840499) (lf 51682885648454) (lf 16980599003)) (node (lf 47832446984199) (lf 4228341815) (lf 1135030266232471756) (lf 3293461)) (node (lf 1859747) (lf 127008023060679) (lf 468430992672604198) (lf 3260783)) (node (lf 1417379) (lf 7449747535) (lf 9372022478413690945710) (lf 12080144436)))) (node (node (node (node (lf 1204359) (lf 15772074038) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 12396576851988690042896) (lf 67076786634802)) (node (node (lf 13892722831) (lf 17047576702) (lf 13892722831) (lf 13892722831)) (lf 34638307680295) (lf 16711885015) (lf 69827243663455)) (node (lf 1777815) (lf 34088887386144) (lf 140202699612375) (lf 3195179)) (node (lf 56628540203047) (lf 114912455614661) (lf 15638257833) (lf 126453501706256))) (node (node (node (lf 10000375941) (lf 1597547) (lf 10000375941) (lf 10000375941)) (lf 12819226791) (lf 6107603027) (lf 9224480056518695862450)) (node (lf 3422724115) (lf 1482921) (lf 8255168603) (lf 17249067261)) (node (lf 6241624085) (lf 46734143692805) (lf 53332622835744) (lf 3293509)) (node (lf 1384489) (lf 12175328519692063703106) (lf 876643) (lf 14362001443))) (node (node (node (lf 11208302727) (lf 139651399532616) (lf 11208302727) (lf 11208302727)) (lf 11879686313) (lf 50583239688212) (lf 17114783927)) (node (lf 5704687637) (lf 4094124085) (lf 6241820749) (lf 3260675)) (node (lf 6509830161) (lf 43435608825863) (lf 1062977070576468132) (lf 3293521)) (node (lf 11879653541) (lf 14027432133) (lf 69826438291535) (lf 13087604776))) (node (node (node (lf 11342520455) (lf 126458870415456) (lf 11342520455) (lf 11342520455)) (lf 12550824083) (lf 122610110881991) (lf 16846119099)) (node (lf 12282159251) (lf 8523341871) (lf 53332690001999) (lf 3293463)) (node (lf 29140078338053) (lf 118211393151111) (lf 127008828350631) (lf 3252619)) (node (lf 1925295) (lf 14027448519) (lf 17248936145) (lf 117659824472116))))) (node (node (node (node (node (lf 286725) (lf 136351522422836) (lf 286725) (lf 286725)) (lf 3288703013) (lf 16040714439) (lf 1153052362330144944)) (node (node (lf 11342585993) (lf 139653010145376) (lf 11342585993) (lf 11342585993)) (lf 32988906012708) (lf 9076798002144061472918) (lf 141304224653533)) (node (lf 12282159239) (lf 140200551866551) (lf 12913288357932669026382) (lf 3195173)) (node (lf 11342749829) (lf 1646665) (lf 9076843046387410583718) (lf 3277179))) (node (node (node (lf 873787397950718084) (lf 13423370312) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 123709085573265) (lf 2007219)) (node (lf 1187857) (lf 34088551858198) (lf 14564368585) (lf 69827176546366)) (node (lf 1777801) (lf 1597507) (lf 17114587351) (lf 3178801)) (node (lf 100617059377319) (lf 8560226109437932765320) (lf 128108608430249) (lf 11274616867))) (node (node (node (lf 13221798021) (lf 2064579) (lf 13221798021) (lf 13221798021)) (lf 16040452239) (lf 14698586323) (lf 2072821)) (node (lf 12013707411) (lf 4094124083) (lf 14967070875) (lf 17249050873)) (node (lf 12819112091) (lf 112713432342661) (lf 9445746397716005126304) (lf 3260743)) (node (lf 57727649128485) (lf 1695939) (lf 2056427) (lf 1335403))) (node (node (node (lf 13355901063) (lf 15772319828) (lf 13355901063) (lf 13355901063)) (lf 3691421747) (lf 8117540287063797563540) (lf 9445854497302812360920)) (node (lf 12147925125) (lf 499757) (lf 139103322218709) (lf 3178761)) (node (lf 303139) (lf 56630687883271) (lf 61029942616135) (lf 3162467)) (node (lf 483373) (lf 13758931085) (lf 16040911055) (lf 126455112319016)))) (node (node (node (node (lf 548871) (lf 13087719478) (lf 548871) (lf 548871)) (lf 3020201997) (lf 8781650092566125265038) (lf 1153051262549885104)) (node (node (lf 3020038157) (lf 16913317990) (lf 3020038157) (lf 3020038157)) (lf 103915996995749) (lf 136903762043093) (lf 9445872513900345131228)) (node (lf 118209782145171) (lf 17114325175) (lf 15101321435) (lf 3162407)) (node (lf 6641602578041397330052) (lf 57729796874311) (lf 66527500755017) (lf 98965710602256))) (node (node (node (lf 4630585349) (lf 14362894422) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 15101206733) (lf 2023603)) (node (lf 6493974569610265067656) (lf 16577454263) (lf 16711885001) (lf 9445881521099734106334)) (node (lf 12550627475) (lf 811075) (lf 53332690051153) (lf 3309875)) (node (lf 127005875364007) (lf 647245) (lf 16712016073) (lf 12214255651))) (node (node (node (lf 2617319431) (lf 117661166649416) (lf 2617319431) (lf 2617319431)) (lf 3288703017) (lf 14698569875) (lf 2007221)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 1810525) (lf 1157564759124410592)) (node (lf 999903581619568790) (lf 14295867589) (lf 13060772241828601151522) (lf 3195211)) (node (lf 468400752277356552) (lf 1925339) (lf 16980484301) (lf 2064419))) (node (node (node (lf 40134925950983) (lf 123159664394326) (lf 40134925950983) (lf 40134925950983)) (lf 3691405331) (lf 9003002018649834291348) (lf 8255135803)) (node (lf 954862087049461892) (lf 103916332548268) (lf 1135030266232520916) (lf 3293453)) (node (lf 1351843) (lf 118211393167559) (lf 61029808136231) (lf 3342691)) (node (lf 876591) (lf 1695823) (lf 16040714415) (lf 16912810024)))) (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 53331750395977) (lf 811091)) (node (node (lf 112161729912964) (lf 2064491) (lf 112161729912964) (lf 112161729912964)) (lf 103915996881045) (lf 15101272279) (lf 9335178535360133824700)) (node (lf 1237141) (lf 4228358177) (lf 140202833862863) (lf 3309863)) (node (lf 30239321546759) (lf 468414498119122952) (lf 1908967) (lf 116557896908816))) (node (node (node (lf 10000343173) (lf 15436636262) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 15101206673) (lf 1859795)) (node (lf 7674638256168252833928) (lf 1499317) (lf 6241869907) (lf 9445881518900173848766)) (node (lf 6241624091) (lf 1859779) (lf 53332622934096) (lf 3178821)) (node (lf 8486322024707362447522) (lf 745551) (lf 15638012073) (lf 1597603))) (node (node (node (lf 4765048839) (lf 15772221512) (lf 4765048839) (lf 4765048839)) (lf 97318524493969) (lf 50583239802948) (lf 16712130775)) (node (lf 46732801122323) (lf 16845856923) (lf 53332555767885) (lf 3219847)) (node (lf 270353) (lf 1630279) (lf 15906414757) (lf 3342667)) (node (lf 97318121824393) (lf 6241787981) (lf 16980484269) (lf 98967321215016))) (node (node (node (lf 9740061023700435124228) (lf 136353804124246) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12148170899) (lf 51682885648406) (lf 16980598971)) (node (lf 1252030384766599174) (lf 8523341883) (lf 1826911) (lf 3211543)) (node (lf 1351717) (lf 118210990497927) (lf 495453140528185382) (lf 3285391)) (node (lf 1925293) (lf 6375989319) (lf 17248936173) (lf 13087703092)))) (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (lf 12684992653) (lf 12396644407632502292496) (lf 2023669)) (node (node (lf 11745222791) (lf 16913465464) (lf 11745222791) (lf 11745222791)) (lf 34638307680279) (lf 123709622493385) (lf 69827243663423)) (node (lf 1319061) (lf 4161241136) (lf 14967070935) (lf 3244331)) (node (lf 56628540137479) (lf 110514274869385) (lf 16712016103) (lf 15771762704))) (node (node (node (lf 11074117765) (lf 1925315) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 5704933395) (lf 16980582645)) (node (lf 3422740499) (lf 2039989) (lf 14967087323) (lf 141304359002337)) (node (lf 6241624077) (lf 11953832472922519257092) (lf 53332488618016) (lf 3342661)) (node (lf 26940786663461) (lf 1695949) (lf 1007723) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 117661971955796) (lf 13355786375) (lf 13355786375)) (lf 11879686289) (lf 121510599237829) (lf 16577781975)) (node (lf 46732801122309) (lf 499771) (lf 123709890978005) (lf 3293443)) (node (lf 1319057) (lf 56630687899719) (lf 1099005867595432100) (lf 3211615)) (node (lf 11342749833) (lf 14832771277) (lf 69826438291503) (lf 109962437656616))) (node (node (node (lf 13490004103) (lf 15033262176) (lf 13490004103) (lf 13490004103)) (lf 6863008549520194945170) (lf 9076798002144061571270) (lf 9372081034554964132026)) (node (lf 14429642899) (lf 69823216705591) (lf 69825498701911) (lf 3326231)) (node (lf 10773096719422698307588) (lf 127008023044231) (lf 131407143297191) (lf 3162491)) (node (lf 1532067) (lf 14966989007) (lf 17248886993) (lf 123157382692916))))) (node (node (node (node (node (lf 548869) (lf 16912908340) (lf 548869) (lf 548869)) (lf 4094042157) (lf 13893165199) (lf 1071986469257216176)) (node (node (lf 13490069641) (lf 15435915366) (lf 13490069641) (lf 13490069641)) (lf 32988906012692) (lf 9076798001593970114710) (lf 141304224653501)) (node (lf 14429642887) (lf 17114325179) (lf 12913288357382577635406) (lf 3227941)) (node (lf 12148121765) (lf 44535120453701) (lf 9076870068535266164902) (lf 3309947))) (node (node (node (lf 872488965) (lf 14227767363) (lf 872488965) (lf 872488965)) (lf 7449485359) (lf 14027448465) (lf 2056439)) (node (lf 44533509398537) (lf 30239925518358) (lf 16711885013) (lf 69827176415294)) (node (lf 972865490509791368) (lf 565315) (lf 17114587343) (lf 3211569)) (node (lf 127005338443943) (lf 8560262138234951729288) (lf 2040041) (lf 11275624488))) (node (node (node (lf 7231862348606289805445) (lf 17046683715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450033) (lf 14295916691) (lf 16980549845)) (node (lf 12013723795) (lf 8254890043) (lf 14698569883) (lf 141304224751841)) (node (lf 14966841505) (lf 14295834821) (lf 9445746397715736690848) (lf 3293511)) (node (lf 468400752277372964) (lf 1794255) (lf 2072813) (lf 1925283))) (node (node (node (lf 13356032135) (lf 136353669906516) (lf 13356032135) (lf 13356032135)) (lf 3959857203) (lf 9003002018649834406036) (lf 2056315)) (node (lf 14295408773) (lf 4094074925) (lf 139103322218701) (lf 3211529)) (node (lf 319523) (lf 98530627489893313900199942) (lf 57731273252903) (lf 3195235)) (node (lf 876589) (lf 15906611405) (lf 16040911023) (lf 11275165736)))) (node (node (node (node (lf 548883) (lf 109963377180726) (lf 548883) (lf 548883)) (lf 11879686309) (lf 1712209) (lf 1007715)) (node (node (lf 9887797121270329483268) (lf 139653412798566) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685058213) (lf 14564384981) (lf 9445872513900345131196)) (node (lf 14429642887) (lf 17114325167) (lf 123710025162959) (lf 3211559)) (node (lf 1368103) (lf 44535120437257) (lf 66527500754985) (lf 100065222246416))) (node (node (node (lf 2483200005) (lf 15033172035) (lf 2483200005) (lf 2483200005)) (lf 4228243471) (lf 123709085556881) (lf 2056419)) (node (lf 7674566190327676371080) (lf 16577388711) (lf 9150593986187843240136) (lf 9445881521099734106302)) (node (lf 14698111123) (lf 1614019) (lf 53332690051105) (lf 3162431)) (node (lf 127005338427527) (lf 630851) (lf 16712016041) (lf 12215148598))) (node (node (node (lf 4764803079) (lf 123158724870216) (lf 4764803079) (lf 4764803079)) (lf 3288702993) (lf 8043744303020015894674) (lf 16443416757)) (node (lf 1220629) (lf 16845873339) (lf 53332555817045) (lf 3162371)) (node (lf 999903581619536014) (lf 13758931077) (lf 1892579) (lf 3244363)) (node (lf 97318121824421) (lf 1053962173398220994) (lf 16980484269) (lf 2064547))) (node (node (node (lf 22541129293829) (lf 126458199326806) (lf 22541129293829) (lf 22541129293829)) (lf 92484965266054652776169490) (lf 1761367) (lf 13946306040904549089338)) (node (lf 1237015) (lf 138551150198956) (lf 1135030266232520908) (lf 3178773)) (node (lf 1368227) (lf 127007486189767) (lf 495453140528414790) (lf 3211631)) (node (lf 10994736881380318609442) (lf 5436465223) (lf 140203773452495) (lf 139649252048936)))) (node (node (node (node (lf 1335429) (lf 126456051843126) (lf 1335429) (lf 1335429)) (lf 12684992677) (lf 53331750395921) (lf 811059)) (node (node (lf 9731956871) (lf 2064619) (lf 9731956871) (lf 9731956871)) (lf 9002857884217955877012) (lf 136903762043081) (lf 9445872510601273245884)) (node (lf 1319063) (lf 4228259873) (lf 15101321423) (lf 3326247)) (node (lf 56628540153895) (lf 468418346611163144) (lf 16712016103) (lf 117657408552976))) (node (node (node (lf 11074084997) (lf 876611) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 1728595) (lf 1859763)) (node (lf 1204243) (lf 1499305) (lf 8255152219) (lf 9408965512754617893054)) (node (lf 4093911061) (lf 1613893) (lf 436900847076114464) (lf 3227973)) (node (lf 8486285992611741450374) (lf 745539) (lf 1925227) (lf 13423108168))) (node (node (node (lf 9597689991) (lf 136352864600136) (lf 9597689991) (lf 9597689991)) (lf 11879702697) (lf 50583239802900) (lf 17114783975)) (node (lf 3556941829) (lf 9224227824150620029082) (lf 6510321749) (lf 3227907)) (node (lf 6509830161) (lf 47834058006599) (lf 1099008067021586628) (lf 3178833)) (node (lf 128104984289447) (lf 6241755205) (lf 15906480301) (lf 100066832859176))) (node (node (node (lf 9740205138888510980100) (lf 16913186902) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12550856883) (lf 47834259308566) (lf 17114816731)) (node (lf 1252047976952643590) (lf 4228309039) (lf 53332690034775) (lf 3227927)) (node (lf 29140078370853) (lf 127007083520135) (lf 495452590436827174) (lf 3309935)) (node (lf 1433763) (lf 7449731143) (lf 16040960177) (lf 109963242962996)))) (node (node (node (node (lf 1597575) (lf 16912924726) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 123709085573321) (lf 2056437)) (node (node (lf 13892706439) (lf 139654620758136) (lf 13892706439) (lf 13892706439)) (lf 30239992635415) (lf 136904298930389) (lf 69827243532351)) (node (lf 1220745) (lf 4161241120) (lf 17114587355) (lf 3260715)) (node (lf 88858040197222780681601030) (lf 119311039013061) (lf 15638257865) (lf 136349106503696))) (node (node (node (lf 13221601413) (lf 16643981379) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 6107619411) (lf 2040053)) (node (lf 3025491222364862709779) (lf 2039977) (lf 16846135515) (lf 17249067257)) (node (lf 270233571573268492) (lf 11953868503918561476612) (lf 9445746397716005191888) (lf 3162439)) (node (lf 22542605918217) (lf 1679555) (lf 1941739) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 123159530176596) (lf 11208351879) (lf 11208351879)) (lf 11879653521) (lf 119311307415701) (lf 16577781943)) (node (lf 10182981059645083369476) (lf 4094124085) (lf 139103322218715) (lf 3318163)) (node (lf 1843361) (lf 47833655336967) (lf 1099008066618687652) (lf 3277151)) (node (lf 15637815465) (lf 15906513101) (lf 13503516619794991923246) (lf 116559507521576))) (node (node (node (lf 9731907717) (lf 15772418144) (lf 9731907717) (lf 9731907717)) (lf 1482805) (lf 8191327264458147414166) (lf 141304224768221)) (node (lf 1237127) (lf 69823216672815) (lf 69825498701903) (lf 3244315)) (node (lf 10773132750418740527108) (lf 7896134315035445444742) (lf 9076870068535266394310) (lf 3187075)) (node (lf 1925307) (lf 16040730831) (lf 17248886961) (lf 126455917625396))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ca337c5bd0cdd 0x13ec23948a386ba 0x10e423a48a586c6 0x22a630886a6914f) (w 0x22ae03e80830049 0x1a4e34b861f0d25 0x1a5e2b98617054d 0x1582456c35d08f1)) (q (w 0xa8a2adc55b0c42 0x5f40f782ff0322 0x1b4436c87030e3a 0x158600886cf0dae) (w 0x22be31586310d59 0x191c33985c70d19 0x22ce30982a49163 0x22d628b850d079d))) (q (q (w 0x119245bc61908e9 0xa92232c46d0c46 0x19c4346446d84ca 0x115a45dc6471173) (w 0x196424048bd8872 0x92460c103117f 0x1212461c0f901fe 0xdb423fc47f0c56)) (q (w 0xd2423444858a1e 0xaac0dc40eb81d6 0x1dd438948c58476 0x18f435c88b88e27) (w 0x231e2e388069173 0x1a32464c5c710d1 0x12b442548cb8c4e 0x129443348cd894e)))) (q (q (q (w 0x213a466c8cd10ae 0x215a467c4ad0956 0x234646788810952 0x11ca469c0e908cd) (w 0x171c45d48d58872 0x235e3ef87ef0fda 0x1a4246cc7830e99 0x18f433248db8ce2)) (q (w 0xaec15e87ea91bb 0x23860af812691bf 0x217a471c30f0401 0x212a472c84f094a) (w 0x239647284a90942 0x21b2473c6b90cc9 0x2132474c84f0932 0x23a647484950952))) (q (q (w 0x155a475c37500d1 0x16c42ab48ed8b8e 0x19740d4858491df 0xdcc2c248f186e6) (w 0x23d61b9848291e7 0x118a47bc5130901 0x12a444248f98682 0xafc40248fb90b6)) (q (w 0x1a3a47ec8df0faa 0x193c46948ff8ce2 0x24061ba847e91a7 0x2402481c2f90d4d) (w 0x1af446d49058a22 0x242637a80f4920f 0x2012485c6f501ed 0xa8a486c7f7095a))))) (q (q (q (q (w 0x1522115c22f0456 0x994144422f8862 0x99c3518300921f 0x18f440349118c26) (w 0x149423f46438c86 0x24562e386929227 0x219a36fc6df0df5 0x21aa37dc63d0c8e)) (q (w 0x1d4a48bc80901d2 0x7bc1dd87210ec6 0x246e2f582009233 0x50248ec3750049) (w 0x1b8c391491f89ae 0x110c233472383de 0x248e45484729243 0x1bda460c5251181))) (q (q (w 0xadc3f846f78ef6 0xad43eb49258faa 0xea2492c9250576 0x1bf2493c3a707b6) (w 0x83c10046fd8dc6 0x1f2c42080249253 0x1f9c15b88189083 0x24b62e686929257)) (q (w 0x2472182c3050401 0x10e422c491d8662 0x24c6289847e925f 0x180a499c6690d4d) (w 0x19cc26549358b8e 0x24e6273853e926f 0x7ba49dc61908b1 0x14642a347218e42)))) (q (q (q (w 0x13042a1493d82be 0x250620285f2927f 0x250e25e83e1079d 0x25162a385490806) (w 0x11d24a3c6250d19 0x20b446149499152 0x2132461c1030f7a 0x18ea4a5c37906de)) (q (w 0xf74232494d897e 0xf3c45583410756 0x11a2455c445088e 0xcc4455894f868e) (w 0x39c07180249157 0x22ae19888ab12a3 0x21da4a9c087024d 0x250c23349558d8a))) (q (q (w 0x110c240895108d2 0x254631886b69287 0x255e1ed83df0aad 0x1fc24acc2bd0ff1) (w 0x181a4adc2b9057a 0xae4408495d8b92 0x9f433f863a92bf 0x250c08a80fd08ce)) (q (w 0xd34231467f8886 0x258617c82a29287 0x22aa4b1c2650509 0x15e4033816f06de) (w 0x25961a3855c9157 0xa2a4b3c67b0c75 0x18641434969819e 0x25b627e847292d7)))))) (q (q (q (q (q (w 0x1dba4a1c4e91285 0x177c4b7c3bb11b2 0x25ce0ba81c692e3 0x15624bac3370721) (w 0x240a4bbc1c702ea 0x25ee4b089798c26 0xb8c191497d89fa 0x260613282a292ff)) (q (w 0x1b5a4c1c6710d59 0x4438e89858ef6 0x262619b8556930f 0x262e17482eb0401) (w 0xeec00889850e9d 0x263601981c8930b 0x4436986d51211 0x263e17882a28dab))) (q (q (w 0x25b24c8c13302a1 0x174c2ab49938872 0x265e2e98558932b 0x14f24ccc1830ab1) (w 0x1b8c370499b82b2 0x1b8e13a80cc8dc3 0x8024cec0cf08b5 0x262422a499f842e)) (q (w 0x1b4439a833c9313 0x268e1dd874b1343 0x11ca4d2c2f91301 0x36c22b49a789ea) (w 0xa8a4d5c4d71353 0x63c4b049ad8c26 0x106429e49af84ca 0x26ce31f86649363)))) (q (q (q (w 0x18141fd85d1079d 0x180a4dac3310c16 0x199210ac60b042a 0x1ad4357847b0c3e) (w 0x8d40e981b2936f 0x26ee33c82009373 0x14f24dec265054d 0x1b5c00849bf881e)) (q (w 0x18fc2ab46d78db2 0x270630c84568db3 0xa224e1c1750ab5 0x11244b349c19382) (w 0x271e022818c938b 0x200a4e4c7230ef1 0x69c10049cb84e2 0x273e17886a4939b))) (q (q (w 0xa1a4c3c98703dd 0x99414349d18c26 0x1c7638e81ee93a7 0xeea4eac6170545) (w 0x1b14450474f8e9e 0x135c29e49d78d7e 0x326064827c93b3 0x15624edc5d50d29)) (q (w 0x184c35349dd8baa 0x1b44367801093bf 0x278626b84568da3 0x1b3e00889a10d9d) (w 0x26ea4d0c4d70a71 0x147c35b49bb8b8a 0x10e423b49e38cee 0x279e33886ae93cb))))) (q (q (q (q (w 0x27224dcc16f1371 0x1a9c11885df05ea 0x258443549c98d46 0x13f423c49e984ca) (w 0x27b61a8855c93d7 0x1ada4f7c61908ed 0x27ce27a89f1861a 0x15624fac4f5117d)) (q (w 0xd4423241cf839e 0x27e61a383aa93ef 0x1fba4fdc34708c5 0x1ada4fec7e109fa) (w 0x56419049ff860e 0xaf436288069403 0x25f44c988109407 0x260c4be8808940b))) (q (q (w 0xdfc40387fb0806 0x126c256895b057a 0x194c0c78a030cca 0x15f42bc80670662) (w 0x135c45e495b8c86 0x155a503c0db1407 0x265e2e98997138e 0x540c683530ab9)) (q (w 0xf3c339863b04fa 0x11241e7427d932e 0x7ec33f899704fa 0xafc0d981f103f2) (w 0x5bc24d83790cca 0x15e403383310ca6 0xae44ad827f0af6 0x15ee04280b284fb)))) (q (q (q (w 0x6cc11a86c50c15 0x15f42bc816f057e 0x9f41bf83fb0572 0x25213ec0670662) (w 0x19fe05980b100fe 0x265e43c8a0710d5 0x15e4332837312a9 0xd545028653095a)) (q (w 0x6cc0fd88ab132e 0xafc35c806702de 0x15e432984ad0cca 0x256c15c827d06e6) (w 0x26bc40f427d831e 0x256c15c827d13ae 0x8ec201814e84fb 0x46c0d9837f047a))) (q (q (w 0xafc24d84ad0246 0x194c0b7827d0cca 0xae42bc80670662 0x36c143427d8c7e) (w 0x255648188129157 0x12024adc4ad06fd 0x94419149978886 0x271e0778476935f)) (q (w 0x141c1dd88d90eb9 0x19e633c89fe91b3 0x6ca4ffc23d0145 0x15ea502c2bf0572) (w 0x256c332457b84be 0x1abc35a861f0806 0x26ca4adc331136e 0x28124dbc8850956))))))) (q (q (q (q (q (q (w 0x5bc4db895b0476 0x5d4145495b80ce 0x256a502c55d136f 0x9f42be85790ca6) (w 0x256e28985408af3 0x15e413e86cb1109 0x282e1fd85409413 0x2822506c2bd1011)) (q (w 0x11a22bcc5790d7e 0xf7c3024a098886 0x18542b74a0f8c16 0x2640594a1188ee) (w 0x165c2a785849427 0x143c23e4a158ca6 0x4342258482942f 0x4344204a198cc2))) (q (q (w 0x287628c86b09437 0x15ca50fc3370abd 0x153c2c04a218c2a 0x28960cb85749447) (w 0x1522513c5d90ae9 0x22d2514c4e70852 0x151a45ac7f51006 0x144c2a34a2b8846)) (q (w 0x108c2878546945b 0x154e2a98468945f 0x11da518c0e708cd 0x163c4284a339442) (w 0x2c40454a358b26 0x171c3474a37812a 0x28ee34788969473 0x1612494c2371251)))) (q (q (q (w 0x3a42344a3d80ba 0x29063278443147f 0x1612370c6e10021 0x290e2a785950cba) (w 0x11da522c0730731 0xd742ba4a4786ba 0x292e2d4860c9493 0xea2182c30b0609)) (q (w 0x144445f430b86ee 0x293e3338694949b 0x2946218859f0751 0x1a3a529c4e508cd) (w 0x153c2bf4a558c8a 0x296601c846894af 0x26ea528c37714a1 0x296e35a86b10bd6))) (q (q (w 0x195c2f1867911c6 0x1a34317855e8cf3 0x80418386b094bb 0x189c35a4a5f9376) (w 0x17c4ff46b38d66 0x6d60b781b48d6b 0x17ca33ec5c50cf9 0xcc41c145f38b82)) (q (w 0xe0619883808707 0x113a1bfc33106fd 0xcbc1a9444f8666 0x1216248848486a7) (w 0x6e20d9c16f0365 0x5bc0db41b982de 0x6360b6818c836f 0x2502462c16f1189))))) (q (q (q (q (w 0xb4c06449418b82 0xb4e2478a408193 0x67a494c16d1251 0x59c0d1419f82ce) (w 0x6860b381a08347 0xcfa137c16904dd 0xc9c19e433f864e 0xd9e1948366867b)) (q (w 0xda21b5c32906d5 0x16e42f043698652 0x177e2dc85de8bc3 0x5f22a6c5bb0a99) (w 0x5940bf417d82ca 0x2416248890482ff 0x27724b2c64b12c9 0x192c4f649dd8c8a))) (q (q (w 0x27fe3278a3e93db 0x251251fc64514b9 0x7d44da4945865e 0x24461328910936b) (w 0x422b0c1650ac1 0x1b4c00846dd8dba 0x4636d80108da7 0x7ba36dc71903dd)) (q (w 0x1c7c0f747198e36 0x1c6e395826e83df 0xeea137c72d04dd 0x1d341dd471f8e96) (w 0x1cb63a883ba8e57 0xeea3a5c7530775 0x1da42a643bb8eaa 0x1d463b6854c8e9b)))) (q (q (q (w 0x15323a9c7670a99 0x1d942a647558ed6 0x1d963c2866e8a9b 0x19ba3b3c7810cdd) (w 0x1df433747698f0e 0x1cbe3bf872e8cdf 0x1cfa386c77f0e19 0x1dfc36d473f8efe)) (q (w 0x1c7e3bf871e8db7 0x19ba2a6c77f0a99 0x1e0c382466f8efe 0x1b4e3c186d28e0b) (w 0x1caa38cc7830e31 0x1e0c3a9472b8f06 0x1d9e3c187668ea7 0x1c42383c77b0e0d))) (q (q (w 0x1dec39b47118ef6 0x1d0e3bd87428e6f 0x1d3238dc77b0e35 0x1dd43b9474d8ef6) (w 0x1ce63ba87388ed7 0x423a2c7750e89 0x1dd40f740118eea 0x1cb63ba872c83df)) (q (w 0x1bb2374c7630dd1 0x1d8c37946ed8ec6 0x1cee3b1873a8de7 0x1d6a3a3c7630e8d) (w 0x1d8c3b0475b8ec6 0x1b763b186dc8ec3 0x1cc23a5c7630e95 0x1ccc38547318e66)))))) (q (q (q (q (q (w 0x1c5e39987168e17 0x1ca2375c7330dd5 0x20f401247298e66 0xf161e280248e67) (w 0x92199c3330049 0x20ec012432f865e 0xc9619280248ec7 0x92198c3310049)) (q (w 0xefc0124335866a 0xf2e1e58024877f 0x923b6c7db0049 0x20a40124773904a) (w 0x1dee42280248eeb 0x923bec8490049 0x2034012477f905a 0x1e0e41a80248f03))) (q (q (w 0x923c2c8310049 0x1e4c01247878fea 0x8e01183ce804b 0xf3a3c9c7b5079d) (w 0x7c1e740198032 0xf3e3e38792803f 0x322399c7c70e65 0x1f143b140c982e2)) (q (w 0xc963d983248ec7 0x1d4219ac1730669 0x5ac3aa475182d6 0x15360b5854c8eab) (w 0x1d323a9c16b0ea5 0x1e9c3b6474d82d6 0x1dce3db87728edb 0x1dea3bac7b90ee9)))) (q (q (q (w 0x1f4c3be477b8f9e 0x1dfe3de877e8efb 0x1e0a3c0c7af0f01 0x1efc3c247838f86) (w 0x1e1e3d587868f0b 0x2942012c7890049 0x99c4c3478980fa 0xa1c0bc879384d2)) (q (w 0x16a44fc47af8516 0x8c42047b58862 0x1ede4498019003e 0x16a4218834b0755) (w 0x41407d832e8f8b 0x1fd632f85848fb7 0x96c176480d8352 0x1a4c346860d0cea))) (q (q (w 0x20962d586450b8e 0x20a62e4842d0c05 0x1162416c21f0d21 0x39c3b6483181b6) (w 0x16d41d4483581c6 0xd743ff483b8862 0xd7c36b483d8fee 0x211623a84790882)) (q (w 0x212628a84230a7d 0x11944698447065d 0x29060d4858093f3 0x2612528c2d90645) (w 0xa1a4c2c43d0876 0x6644c3493b9276 0x19c43584a5d8326 0x5d40c781c694c3))))) (q (q (q (q (w 0x299627c893294c7 0x299e0b38165038d 0xa92534c4cf0775 0x33c22c4a6b84da) (w 0x29be267845494db 0x133c538c4f90a71 0x29d60d181c694e7 0x196453bc52514c1)) (q (w 0x29ee32c8a6094f3 0x1a4253ec51b0f6d 0x13445384a7f8cea 0x2a061f2809494e3) (w 0x15ca541c4f50d4d 0x13a447c4a85832e 0x148c28e87b6950f 0x2a2e0ca82a69513))) (q (q (w 0x226c00c801f0ef9 0x2a3e2668456951b 0x119a480c10f1201 0x9ac30d4a91819e) (w 0x2a56291847e9527 0x2102075c64f01d5 0x286a54bc10b021e 0x89c3524a1b8226)) (q (w 0xc9c22a4a99844a 0x89c3544a9b8656 0x16e43524a9d844a 0x26b454c4a9f8b7a) (w 0x1c924d6c2250446 0x1c7c3ab47258db6 0x11f254cc41b0eaf 0x1202550c65d06e6)))) (q (q (q (w 0x260a551c4430916 0x2a9e2f18aa58d76 0x29ea554c30d14c1 0x185c2b94aab8d76) (w 0x1440298572955b 0x2ac629288a0955f 0x1d3a305c5e30c15 0x16e43514ab38822)) (q (w 0x19ac3534ab58b7a 0x10cc3034ab785ea 0xdcc2bf4ab98b3e 0x2af62f1859f1577) (w 0x29de32c86bb14ed 0x13fc29d83f30d45 0x2b06022832e957f 0x722561c4190731))) (q (q (w 0xf4c22a4ac5805e 0x2b262f186b6958f 0xaca560c16d1581 0x13d423f4acb8222) (w 0x19ac3524acd86aa 0x2b460958142959f 0x2b4e23483e109dd 0x23fa56ac5e91305)) (q (w 0x19241758ad78b9e 0x273e2ec89ce95b3 0x192446dc6bb11b5 0x2b760c782b295b7) (w 0x177a56fc0230661 0xac42434ae18ef2 0x178c2c042b18d6e 0x9343904ae38b3e)))))))) (q (q (q (q (q (q (q (w 0xbec1904ae58492 0x179c0d6858095cf 0x2bae35d8ad895d3 0x8c00c801f0efd) (w 0x18bc35b4aed90e6 0x198450d848095df 0xdd408984829437 0xc143584af18cc2)) (q (w 0x2bce33886bb15b2 0x246257ac18f0391 0x10ec22a4af7956e 0x2bee33a869495f3) (w 0x2bf654b8a8908fd 0x2bd24bcc9790549 0x110c5504af582ea 0xd5423f4aa18916))) (q (q (w 0xdcc1d44aff81de 0x10ac3db4b018b3e 0x19d43474b038842 0x260c1218a5e960b) (w 0x1a3a53dcad914f6 0x2b66100898b0b9e 0x2b02583c3370729 0x7c3c04b09803e)) (q (w 0x13fc27c874a9617 0x13fc27c874e961b 0x29be21d8a6e961f 0x2a3644d80231519) (w 0x21aa588c4cd0a71 0x12342334b138a4a 0x14944234b158886 0xdb41ba8ade962f)))) (q (q (q (w 0xd161a283aa95bf 0x25e258cc37308fd 0x8fc0d9497985f2 0xe8258dc5850afe) (w 0x71a58ec3a90072 0x12fc33e4b1f832e 0xdd4089847e8cfb 0x2c8e22583329643)) (q (w 0x2c962e684e91175 0x2c9e12c80990161 0x2ca62f5830f0d5d 0x2cae32886bf0cc9) (w 0x14ea230c461052d 0x2cb6208839107ea 0x1ada597ca9b104d 0x1c440d04b318a4a))) (q (q (w 0x2cd602a83669667 0x782392c72504a5 0x66c1514b378372 0xfbc2b74b3985ee) (w 0xe444114b3b87e6 0x11f259ec329064e 0x196455e4b3f8a36 0x15fc2bc8580957b)) (q (w 0x2d0632886990af3 0x13b627983c109d9 0x1a52279c4190a75 0x5644d04b438b8e) (w 0x2d1e04a80b4968b 0x2d2628b841f0a8d 0x5340a582410145 0xec1f480948483))))) (q (q (q (q (w 0xee05780b30426 0x279a04ac64108d1 0x1b2434643e98cb6 0x11925a6c5c71697) (w 0xb340994b4f89ca 0x2d4e02e838096a3 0x23de24a810311ed 0x156a51ec05b1479)) (q (w 0x17243064b558b92 0x2d66084848096af 0x19c11f857d036d 0x2d6e27a85348afb) (w 0xe025aec07d0665 0x24025afc4810806 0x16343f24b6189ea 0xfdc1b44b638fba))) (q (q (w 0x1874314855c96cb 0x28e051814e96cf 0x1562510ca211145 0x16025b4c5cb030e) (w 0x156213ec57f04fa 0x153c36c4b6b8a9e 0x8d40564b6d8b2e 0x120a5b7c1b30132)) (q (w 0xd1c2324b718886 0x9f25bac4a316e7 0x2dde32985970a9e 0x118a5bcc7070e9d) (w 0x19445304b7b8886 0x27ee24e89fa96fb 0x2dc25bfc4e50d25 0x10c42a341138226)))) (q (q (q (w 0x115a5c1c4911703 0xa8a25cc4b30972 0x18ea5c2c16702d2 0xbe44234b878a9e) (w 0x2e2e3208a309713 0x12025c6c197054d 0x103c1c94b8f8206 0x2e4e06183249723)) (q (w 0x186a5cac15f0a85 0xcb41958b9784ca 0x2e6e36388429733 0x14e25cec96d108d) (w 0x13f45a24b9f82b2 0x2e8e4b6882e9743 0x53a5d2c5eb0d65 0x2e4a5d3c6b3048a))) (q (q (w 0x25b44154b9381ce 0xca45c98467091e 0x192c2334ba98656 0x24ba5c9cb931757) (w 0x12844694bad81b6 0x10c4248853e975f 0x2ece32288429763 0x2ed641384d7165d)) (q (w 0xa1a5dbc3471045 0x2eee1328bb985c6 0x7bc3b24bbd8fe6 0xbe41798205177f) (w 0xc7c142832305ee 0x20dc3d882e302b2 0xc7a5e0c265076e 0x1a3416c86bb1712)))))) (q (q (q (q (q (w 0x2f0e2e38b898d2a 0x13042648bb302b2 0x13245a64bb39086 0x210c5d9882f0982) (w 0x2f1621a85449767 0x19145d94bc78d92 0x2b225d9c80b1086 0x15dc4198ac98cae)) (q (w 0xcb41d983290bc2 0x1aec3594bc9908e 0x2f360c582969797 0x271e1958329138d) (w 0x37c04682e5027d 0x19bc3b286ef03de 0x11dc14e861b1782 0x20dc3d8832b0652))) (q (q (w 0xedc196800f000e 0xbe417b8129011b 0xbdc04646ef85e6 0x2f0a046c2f305f2) (w 0xdbc2bf4bc38c8e 0x2f4632b85ef179f 0x20e401184e91785 0x13a435d869097a7)) (q (w 0xc940998019059a 0x5740a7809b17a6 0xbc441c86ef0f22 0x271c17c88470ce2) (w 0x56441388430c8e 0x1bbe1958329134e 0x186c3b2876b1791 0x11dc27a829d0542)))) (q (q (q (w 0x1bbc421867111aa 0xbdc17c82f3108e 0xcb4195832905e2 0x19c45e146ef876e) (w 0x23c06f8140934f 0x2b9412886ed0de6 0x3c00388370f62 0xaec3ec46f3875e)) (q (w 0xb743f986f38de6 0x81c4d384cd05c6 0x1144094831f0642 0x195c2f186ac934f) (w 0xcac194896c9787 0x211c4d38bb49793 0x2ecc0ac86ef1792 0x56418f46ef9016))) (q (q (w 0x1bbe377884297a7 0xb6c30d8223177d 0x2b6c3f982651302 0x1a644d38b2f099a) (w 0xcb441b87b10656 0xc7c10382d9076e 0x1c724d3c8430642 0x11b416d80f70dee)) (q (w 0x3c00688370f62 0x209c2218ba8977f 0x1bca5d4c4cd09ae 0xc9c1958ba908aa) (w 0x1fcc324882b0252 0xc8410389ad177e 0x2a4a379c843063e 0xcb41958a93858e))))) (q (q (q (q (w 0x1bce18f86f31753 0x2efe221848f1181 0x1bce37989a7108d 0x210a4d3c4d71535) (w 0xbe44238b171556 0x20bc0ac86f305e2 0x202c41786ef1056 0x12542218b928ddf)) (q (w 0x210c3138b4c8de7 0x143c5054b178c3a 0x15040358b909417 0x57c0818513024e) (w 0x208c24a83270652 0x209c193832b14da 0x10a400c46f38de6 0x40c28984850a82))) (q (q (w 0x107c2a04b4d892a 0x2d341924b918a1e 0x197455d4b4d9072 0x8c214895a9727) (w 0x125441c8b91169a 0x11da379c15f0de6 0x1f624adc32b0652 0x1b244214b4d8b26)) (q (w 0x10b421180189723 0x13d441c8b910a8a 0x57c195832908e6 0x2ecc37786f31056) (w 0x186c3b087689723 0xbe4179829d0a0a 0x2cbc09d8139063e 0xc9c19583b3125e)))) (q (q (q (w 0xede41383b7065a 0xcac1948bd588e6 0x12845d54bd78a56 0xc9406180cb17ae) (w 0x1bcc415895b1722 0x1bce4058bb30dde 0x2e462e386450d19 0x14543594bab8ce2)) (q (w 0x641924bb38bd2 0x2f662118bd78046 0x210a5edc6c31279 0x1bbc3798bdd89ca) (w 0x2f7e06d8bb88ddf 0x133454d4be184ca 0x1bbe37986ef104e 0x53a379c34b0745))) (q (q (w 0xe525f1c5470802 0x2f9619383290b26 0x6325f3c65d0905 0x15bc4194be98436) (w 0x2fb623b882a97d7 0xcac19480ef0206 0xc9c195883097df 0x23d632e88f497e3)) (q (w 0x2fce19683291509 0x2f625facbf10fe5 0x171c47f4bd9885a 0x2fe628c86b297ef) (w 0x2fee2f485270d65 0xcb419586670c35 0x294e3238a5297fb 0x120a5ffc6711651))))))) (q (q (q (q (q (q (w 0x1202600c4810806 0x254a601c655091a 0x1ae45be4c0582ba 0x301e5e4884696fb) (w 0xc7a604c6530cc9 0xf842344c0b85f2 0x2b4c2334c0d88ce 0x303e2f3860695a7)) (q (w 0x2fca608c72704a5 0x9441904c138b22 0x2f6641c8bd8982b 0xb5616a82d10d61) (w 0x1f6260bc4731055 0x16743324bf397e6 0x20aa60cc6530b3b 0x138c2324c1b8a26))) (q (q (w 0x162c2d78bf2983b 0x16be2cb88331016 0x2fce23e80650901 0x307e087837b08fd) (w 0x2fca610c4e7003e 0x308e32a8443091a 0x18f424d86c50cc9 0x30962d786551086)) (q (w 0x11fc1fe8449003d 0x125c1d489270906 0x309e02d80630caa 0x195424986cb0cc9) (w 0x30ae36288429853 0x171c2ac4c2d8cca 0x30c60318482985f 0x1b0416a801b0265)))) (q (q (q (w 0x5142a142d58ca6 0xb5426484c10d62 0x146437786c10ca6 0x194c31f859c85ab) (w 0x16762eb818c8993 0x7c1a685570aba 0x32431d84c7089e 0x17bc35582bf057a)) (q (w 0x6c41c854f16ee 0x194c61286ef0026 0x18fc2cb82d5105e 0x2e6c41740c98992) (w 0x32426488471792 0x264a064cc251056 0xb56413882b0652 0xb54227c4ab105d))) (q (q (w 0xb5424f8ba285ab 0xb56415832b0652 0x12ac41785e316ed 0xb5616a88470baf) (w 0x1aae195832908e5 0x3260648c2505a9 0x245216ac28f0ab1 0x2d4627288b116a2)) (q (w 0x13141fe842d003d 0x53a5cdc5430a92 0x27c168815f01fe 0x138c00f81330a2e) (w 0x13342608a9b104e 0x2a6e417801b1072 0x2a6c41c815f1735 0x113e227882f0d96))))) (q (q (q (q (w 0x1bba54dc2bf0fb1 0xd1c2ab444f889e 0x30ce0cb897c9747 0x18f43328651180d) (w 0x20ac42185ad186b 0x30de256844f184a 0x30dc4118c131535 0x32606488331016)) (q (w 0xcac19486bf1739 0x3094415844f0192 0x84c16888e28193 0x25c057814f0166) (w 0x1064035879102ba 0xca459e8395081e 0x208c19388390f66 0x178c0d58a22815f))) (q (q (w 0x16343ec88330cae 0x13d4057858b0b26 0xca44ad847301de 0xca45ce88230656) (w 0x23419042138656 0x113e35d8842811b 0x2ef2471cbc9108e 0x253a5cec0cf01d2)) (q (w 0x2d8429c494f8c96 0x122c2218467099a 0x2a1e3238a8696c3 0x14f40a08419011d) (w 0x234c5b084cd1046 0xb8c3f980df01d2 0x7bc39086f10dda 0xc7c4d68ba9040e)))) (q (q (q (w 0x1c41b87b10642 0xbe409483af001e 0x191c413848f0886 0x56441589a7104e) (w 0x211c29586cd011f 0xcac536812681bf 0x113c06f4141864e 0x202c06486ef11c6)) (q (w 0x7be1ba892681bf 0x23e237808f1085 0x2ed40478bbf108d 0x2ba047c80b0dde) (w 0x1f403d8823169a 0x2e74093407b81fe 0xb8c3f940af81fe 0xa840f0831f0306))) (q (q (w 0x15bc2bb858b031e 0x9443ec85e31066 0x1e442ec808d048e 0x54c0a2815d0d66) (w 0x209c094832d015e 0x25b4423807b12b6 0xcac194847309ea 0x1ec252821280f7)) (q (w 0x23c41589a7104e 0x202c064883f0dde 0xddc1d3407b81be 0x6c3648b50811b) (w 0x23e03d882f0dde 0xcac1948bd512b5 0x23e03d880b011e 0x2be313863117e5)))))) (q (q (q (q (q (w 0x57c61086c91735 0x2eea064c4951072 0x2c5c5f940df819e 0x144c06484c70982) (w 0x1bbc047882b092a 0x240203dc07b105e 0x20aa047c4a90a26 0x326077810712b6)) (q (w 0x210a0a2cbe50fb1 0x131449f407b80f6 0x23541db895a8427 0x1254415852b0652) (w 0xebe40584a1104e 0x10b4211801f17b1 0x171c34685490ce6 0x193442188390d92))) (q (q (w 0x113e0748b72876f 0xede1d7815f076d 0x20cc4118c130fb1 0x15de2ca85a90b56) (w 0x38413a844b0199 0x144429f46ed81fa 0x1bc600f8bd68ddf 0x2cba471c5c71609)) (q (w 0xede1db84cd17ba 0x1822378c8390de1 0x20c3e24901846e 0x24fe223894e8f8b) (w 0x1502536c54f0ab9 0x142449b4b058a2e 0xc9c1948394962f 0x28e63228a38969b)))) (q (q (q (w 0x2d461db8bf5104d 0x2d86284850f0de1 0x306a5b9c2f90639 0x19dc2654b9b88e6) (w 0xffc3594b9d8a16 0x13d45cd4ba987fa 0x9025cdc32b0652 0x49c02b84010156)) (q (w 0x2e6c2a08bef0296 0xb8c14380cf02be 0x1fcc13283af00f6 0x2d445ee880b076e) (w 0x2ae1a383a080af 0xa921d7c0830de5 0x2fca1dbc26505f2 0x38c19246f38892))) (q (q (w 0x2ed6178814c96a3 0x2c6a5dec4cd0a79 0x23d25e4ca15184e 0x19545e44bd58896) (w 0x2f262a785a306e6 0x30b25ebc4f50d51 0x16cc32a8bd98c7e 0x30d44174c1b892e)) (q (w 0x306c41585b300ae 0x306e42184ad0d8a 0x20ca5ecc5af17b1 0x194432988471866) (w 0x15c417880b17b2 0x26ca5ecc2bf0fb2 0x30ac5ec882b0caa 0x175c41945af8b5e))))) (q (q (q (q (w 0xca44b68c13108e 0x20ac60d88230656 0x16bc02b882f0936 0x28e22d7ca9b1016) (w 0x1aec5ff45d785b2 0x20dc3d887249537 0x1ec635d8a7a8e4b 0x2aa41bc0cf13a5)) (q (w 0x2ae1b684210b52 0x33c48785771385 0x202c16984690fe6 0x18124e1c443091e) (w 0x2f045cc4a7b8bda 0x2f064058057105e 0x11fc5ecc4f5173d 0x1fcc37683c50192))) (q (q (w 0x20bc03d87b31782 0x15dc40540c980ae 0x2ffe0ac897e8aef 0x181c37682470fe6) (w 0xdec20283fb064a 0x270c1a885770192 0x15c417807b0b8e 0x1bc42478647099a)) (q (w 0x180a064c4e909c2 0x211c20786bb0bd2 0xcac194896d0722 0x171c02b882f064e) (w 0x60c5e087f29387 0x1f64419854f0ab2 0x171c4e185930b1a 0x16be2bb85af107e)))) (q (q (q (w 0xdc401b8b51129d 0x156c1d083ab0c6a 0x171c25283470aae 0x16bc41184210c8e) (w 0x2f4a01bc6470aee 0xdc415457785e2 0x13a427086f10192 0x32603e83c4806f)) (q (w 0x182201bc0371085 0x115441345af9752 0xc9c19584cd006e 0x113e252844e806f) (w 0x2b6a4e1c1b30b01 0x1ecc5e582451316 0x54401b88431072 0x276c100407b80f6))) (q (q (w 0x1ec18783071316 0x1ecc194847309ea 0x192401b832b1072 0x210c3388bc10fe6) (w 0x15c4178c07138e 0x209c16c88aa80f7 0xdc35d88bb0d26 0x54640582651086)) (q (w 0x20ba392c2050e49 0x24824d3c057134e 0x209a490c0e9091e 0x20ac01b8921134e) (w 0x1ee421864500f6 0xc7411181bd0e49 0x2e2417c89a502b6 0x1a5433582d9050a))))))))) (q (q (q (q (q (q (q (q (w 0x5445cc8bfd108e 0x20bc03d87f304ca 0x191401b880b00ae 0x2dea01bc8430b8e) (w 0x3241d34057868e 0x1ecc56f86f11432 0x120203dc0371072 0x1ec064c4490a3a)) (q (w 0x1ee01b81090cc2 0xeaa0a8c2f10565 0x1ee03d87258856 0xbc4159818f0395) (w 0x202e128815b0642 0x163c40588f7105d 0x9e422588f51066 0x1f43ec8791064a))) (q (q (w 0x1ec0358089010e 0x198415c883f0212 0x1124240407b806e 0xdc33080c89017) (w 0x269c21586f0934f 0x20c1d583a707f6 0x1ee03d80370212 0xc940c588310fe5)) (q (w 0x112c1bd855d104e 0x11fc31186350886 0x424193832b0902 0x210a4d3c0370cc2) (w 0x188c31a85570b8e 0x4244d384030906 0x26824d3c0370cc2 0xadc3ec49c782a6)))) (q (q (q (w 0x2d4601b859313b7 0x118a4e3c9c70281 0x20bc4e388270c96 0x120427a8b61097a) (w 0x4244d386f10892 0x210a4d3c0370cc2 0x110c325846309d2 0x2dee31a855696c3)) (q (w 0x13d424085c90c46 0x269c5b08827138e 0x271e01b86610212 0x1e4403988311249) (w 0x20bc5a6814102c6 0xa64193832b138e 0x2d444d38b61104e 0xdc15c883f0212))) (q (q (w 0x5120a0c07b1046 0x208c0a0806b056e 0xdc15c883f00f6 0x15745f4855680f7) (w 0xeaa0a0c6230c6a 0x2ffc41741458862 0x163c2b984e5037a 0x15742a788331086)) (q (w 0xcb4194828b02ea 0x118c06782e30c96 0x2fc4413864b08d2 0xae441f82b70fb2) (w 0x269e01b82b50fe6 0xc14358868509dd 0x2f74417896d108e 0x11941f3847309ea))))) (q (q (q (q (w 0x15742ab80e70312 0x18c431a84450282 0x209c32589a70c56 0xad415b87f317e2) (w 0xcac41c87b30652 0x1ee03d882b006e 0x2fb20c4c0e3127d 0xcac19480ef0212)) (q (w 0xdc15a8bf4927f 0x271e18682b2934f 0xc725a8c5a900f5 0x197c0d882b305e2) (w 0x6fc0e185731066 0xb8c143828b04c6 0x33c07180e7064a 0x1cc3c8815d024e))) (q (q (w 0x2d444118be500d6 0x1ec2c5832d0652 0xad43f982b70fb2 0x1ee01b82b9107e) (w 0xcac03d8831104d 0xdc15a87f3064e 0x23b203dc037127e 0x16542a788430c8a)) (q (w 0xc9615c883e8387 0x20bc3c8c6c91229 0xc8416c85331086 0xaca299c4cd063a) (w 0x20ac13188318cc2 0x1a8434e84730c36 0xcb4195832905e2 0xad43f9469d806e)))) (q (q (q (w 0x1d43748714927f 0x1c0e080a7033e 0x14cc01b8299001a 0x2cf40c7822d0d3a) (w 0x2d3459785730ade 0x16341c2832d0652 0x1aec346400788a2 0x29e32286710b8e)) (q (w 0x211c59784cd1086 0x1782003c451000e 0x1dac2b9856f045a 0xca423b80f50df2) (w 0x3c006832b0766 0x163401b8299065a 0x123c417882b12da 0xca400388270942))) (q (q (w 0x196c4f840078656 0x13d42ec8671001b 0x11cc2b78843108e 0xcb4195832912da) (w 0x163c4ed400f806e 0x1264417882b001e 0xdc00388230952 0x70c4198bef00f6)) (q (w 0x118a003c037064a 0x22ea007c4e50c8e 0x1f6a03dc4e50d7a 0x19844cb41c386a2) (w 0xc3435d8a60864b 0x13d442383b38cb6 0xcac194847312da 0x123c417882b006e)))))) (q (q (q (q (q (w 0xd1c59e45338942 0x1c0af8541081e 0x210c5cd84e50a66 0x1bc428d8c168d3b) (w 0x1a3427a840907c6 0xcac1948a610d5e 0x19c401b865b000e 0xc3442186470d76)) (q (w 0x17bc5f546e9806e 0x13d417886b70bb2 0x5641718539063e 0x133427484e10de2) (w 0xca432d86710dd2 0x1a744178037065a 0xd3437846e99086 0x110c240851d0a46))) (q (q (w 0x211c4b6882b0cc2 0xdc19583290dd2 0x14cc34e882f000e 0x14ce01b893f1086) (w 0x20fc3ec8593176d 0xdc29982b9056e 0xdc3d981c3000e 0x133434a4007800e)) (q (w 0x14ce28886ac8387 0x209a34ec51515a9 0x632003c007134e 0x196c4e346e98432) (w 0x1dae2ca857e8de3 0xe8a3d9c54f1579 0x22dc15340818102 0x6401187748fb7)))) (q (q (q (w 0x1dd2411c865003e 0x2c8a415c0e101ca 0x197423f848106fa 0xbcc05c89869067) (w 0x24fe1518b39054e 0xeac202805d0705 0x195c2bf49878742 0x160c32e837e932f)) (q (w 0x195c2c349a78b02 0x1140c649c78bc6 0x156436c821713b7 0x171c48a868d0c5e) (w 0x8b40cf4abd8d8a 0x203256ac56f0ae6 0x3743704b2f8a9e 0x112458b4b3d81aa))) (q (q (w 0xb440994b1789be 0x287635e8a1c969b 0x2d4620f8429003d 0x8021f4c30507d1) (w 0x1a44346821f0596 0x1e4e3c98286843f 0x2cfa02bc64b00ad 0x52a59fc6590892)) (q (w 0xcc36a4b61969a 0xa1c145826504d2 0x125423f46d588a6 0x166c5974b898212) (w 0x23e627188f8965f 0x1c1c0798a8b02f9 0x2a2e390871d0dba 0x3cc153805508ed))))) (q (q (q (q (w 0x2e6e1f783689733 0x252617c84fd1291 0x1eb25dbc35d0ae5 0x1cac4844bc192c2) (w 0x2f7619b855a9797 0x2ede0b58167176d 0x120a5f2c4a713fd 0x12940754beb8212)) (q (w 0x1dc63a1877081d7 0x2ca49ac6c91269 0x24825f6c43502c6 0x27725f7c64909ca) (w 0x122c4a74bf5830e 0x195c4f34bfd8886 0x1bac03b4bff8bc6 0x299c2f082510ef2))) (q (q (w 0x15c42b983630392 0x2ffc3e0858f176e 0xbc43e88a790f76 0xaec3d28b8512c2) (w 0x2c002816902ce 0x1f240f4816b02ca 0x1aec15a87ad057a 0x2e2a78aba800b)) (q (w 0x59c0b482b51781 0x1aca002c0050fa2 0xf8c1a9416789ea 0x7a6318848682d7) (w 0x143e647a58d6e 0x1eb62c78570800b 0x17823ddc3870a69 0x10141bf47c192de)))) (q (q (q (w 0x8ba3e4c80d0b02 0xb8c142422f8952 0x1f463648b908f9b 0x115426686451685) (w 0x299e35d8a3892df 0x1f324b4c2d912d1 0x5a400287a902ca 0x59612a8a12800b)) (q (w 0x15220b4c089024d 0x19a430d425587fa 0xfbc308896c8f53 0x103c29d4abb957e) (w 0x2e162d386649687 0x2f52478c54f11e1 0x8441304bb781fa 0x2f5602283529783))) (q (q (w 0x301e2e6842d0c19 0x151a609c49911e9 0xe6260bc163086a 0xcb43aa4c1b80d6) (w 0x1d36196874c8eab 0x15323a8c32d0ea1 0xcb43a9454d865a 0x1d4e3208b14865b)) (q (w 0x2ffa58ac4431805 0x3a44154bff8d76 0x15e24580569057 0x24820c4c4a50311) (w 0x12645db49218c9e 0x1ed624e87b4976f 0x21223c4c4a90f11 0x194c13e48498d86))))))) (q (q (q (q (q (q (w 0x27ee32589fa84fb 0x44a471c64511c5 0x12a43e241138cc2 0x2ae24580aa8f8b) (w 0x22c2478c59b11e1 0x3a44fc48b189c2 0x2bce32d8af293f3 0x2b6255ec63f1579)) (q (w 0x19841584ad98c92 0x160c31485868563 0x161e2d38abc8b07 0x11523d8c6590f61) (w 0x1b44c28b3d14d2 0xe441ca84150822 0xeea534c00501ba 0x261255ec4cf09aa))) (q (q (w 0x2af422a8535082a 0xd842438b3d09ea 0x374534835506b2 0x8c5844a69800a) (w 0x2d8e51a8b629613 0x260a367c0050d9d 0x1b0c5e24c038d7a 0x173c12e860c978b)) (q (w 0x3096547868c9843 0x1a4a613ca9b14bd 0xf845ea43e387c6 0x2aa2616c5591857) (w 0x27542b84aa98cb6 0x30de1138225186b 0x1a4a61cc35d0add 0x115a61dc5cf05d6)))) (q (q (q (w 0xad440f4c3d8c2a 0x1df2620c807187f 0x3b2621c10701fa 0x1412622c01b0026) (w 0x2264623c72b0eba 0x11242434c49908e 0x9b41534c4b8cb2 0xfc41cb4c4d81e2)) (q (w 0x5fa46ac35711aa 0x1c0c0bf4c4f840a 0x314e2f886b698a3 0x260a12ac2550a85) (w 0x14442434c558d72 0x14407b4c578cb2 0x11fa62cc2a50546 0x20202cc05900ba))) (q (q (w 0x140435140818692 0x5840a54c5b8cd2 0x22ce45986a498bb 0x150262fc74906d1) (w 0x109400c4a8f951e 0x1af45544c61885e 0x188431a846a98c7 0x14ec1ea853898cb)) (q (w 0x195436288dc98cf 0x272600289c891bb 0x29723d7c0050f5d 0x143684a5d800a) (w 0x4600280108da3 0x2612369c0050da5 0x143704985800a 0x1b5e00286d68dc3))))) (q (q (q (q (w 0x1c8236ec0050db9 0x143914721800a 0x1c76002871c8e47 0x1c6236dc0050db5) (w 0x144224719800a 0x2bde0028af6908b 0x2b9248cc0051231 0x1449f4ae5800a)) (q (w 0x1b5600286d4927f 0x2cf23c9c0050f25 0x145454b3d800a 0x129c2478874800b) (w 0x31a624d885c9517 0x682635c7370679 0x207a636c6dd0e2a 0x16640054c6f856e))) (q (q (w 0x31c61b085728017 0x31ce54c824f1231 0x31a63318a8b18d1 0x153c0d4859b0b01) (w 0x216420c87a098eb 0x86c107860698ef 0x1b9636886e48437 0x31e60be86dd0e11)) (q (w 0x1aa262ac65118a9 0x13f43544c7b8a06 0x31fe30d876518fb 0x32063288653111d) (w 0x8c00c801f0f09 0x10ac3014c8390fe 0x1b841dd4c858b9a 0xc8c1798ae4990f)))) (q (q (q (w 0x4342404c89863e 0x1832086c44b0cc2 0xf841f14c8b8b8e 0x251e319894687c7) (w 0x4ca4e6c16f1399 0x49a065c0cb098e 0xc92263c10700b2 0xe0423f43258212)) (q (w 0xbc63c4c8d9066 0x11ca647c285050e 0x2422648c50306ae 0x7e417649098da6) (w 0xdf42c24c9383e2 0x254a64ac65d0356 0x13dc3a749538932 0x89c2ef4c9789f6))) (q (q (w 0xf9c1ef85409933 0x327619c8c869937 0xd2407384a508c9 0x32860d48588993f) (w 0x29562df85c514a9 0xf0c2ab8bd50ab1 0x225a651c5c30b7e 0x197c63a4a5594aa)) (q (w 0x16645d14c759036 0x32962e185bf0c96 0x1602520c65f1481 0x19c2bf4ca78b2a) (w 0x170c2e08ca98b02 0x32b665288549957 0x1d0e3a7874306d1 0x1a3a3a6c74d0e9d)))))) (q (q (q (q (q (w 0x32be2df85c50c92 0x72a658c1970545 0x9946584cb3832e 0xd1c32585569963) (w 0x215465ac5c30b7e 0xe640ba8a1e996f 0x287e2e185bf039a 0x26f265cc1570a79)) (q (w 0x38c39949bd832e 0x32ee30e85588e67 0x18ea65ec5b11969 0x170c2e284430cc2) (w 0x33063278271197f 0x219265eccbd10c9 0x195c3574cc3994a 0x11cc21c8cc2998b))) (q (q (w 0x317e3708c5e9987 0x1a32663c04306a5 0x33262df85c50c7a 0x332e2ac89db0aad) (w 0x33362e185bf03ea 0x186a667c0d510c9 0x3c423a469f8d3e 0x194030899099a3)) (q (w 0x17c4c84cd38036 0x1a524c8c01b00c6 0x180a66ac64909d6 0x9f443f86cb086a) (w 0x9f62e185bf0b82 0x180c66bc6c9112d 0x17042df8cd9886a 0x336e0fd81f504c2)))) (q (q (q (w 0x200a5eec5bf17b9 0x1b8422c80d5056a 0x29bc20883bb130a 0x21945ee8391082a) (w 0x1b40388175091e 0x21542c981cb038e 0xd5441c85b706e6 0x264c252886497bb)) (q (w 0xd541e4887306fe 0x91c44d8bdd1327 0x224c66d887f0fd2 0x63c0fa826104fa) (w 0x16040fd8cab0366 0x27c25eec5c10b86 0x17042e2837f08f6 0x17144f9447b8792))) (q (q (w 0x330c43949f18b82 0x27c42e085c31726 0x32ac0d98bdd08f6 0x7ec2e185c10b02) (w 0x334c4c9447b86aa 0x197444d83110a52 0x7fc23d86570cbe 0x21fc0fd83cd0792)) (q (w 0x14a44c8447b99b6 0x197c32e83110366 0x17042bf8583132e 0x170c1e683c903fe) (w 0x334a4c8c1fb19b6 0x7ec0ff8311079a 0x10c06183309327 0x3bc0a68c050187))))) (q (q (q (q (w 0x57404383ab13d6 0x63c4c989a70866 0x1704237897d0a52 0x170c1e683c90f8e) (w 0x7d41308cdb10fe 0x226c4c8847b06aa 0x7ec0ff83111036 0x19741be89c292fb)) (q (w 0x7ec2e0897d10e6 0x331a4bec9910b86 0xad4666855b0c96 0x5d4084815d024e) (w 0x164c0e581c700d6 0x16fc1e1837310aa 0x9f444987e9048e 0x11ec0fd81f504c2))) (q (q (w 0x197c2c0818f1322 0x9f62e085c312fa 0x301406182ab0299 0x21c080815d0756) (w 0x7d413084330f8e 0x9f4294837f03f6 0x25f432f85811956 0x170c1e683c90b82)) (q (w 0x30e4c8847b19b6 0xc841788bff112d 0x336c43f80c302b2 0x166c061c595048e) (w 0x1714323868c84fb 0x16fc4cc447b8b7e 0x170452045298b86 0x277c15147c78b86)))) (q (q (q (w 0x26460e980c292fb 0x26442c0861d0a51 0x264e06185c30b82 0x266612382e30639) (w 0xbe444d86570d6d 0x270e2e085c505e2 0x270c4c989991005 0x200a4c9c0c30b36)) (q (w 0x264c63a499985c6 0x248a4c9c0c30b82 0x27ae32b889b05f2 0x9f43e385811036) (w 0x1704033837d10e6 0x264c27a80c30b86 0x14944c949f386aa 0x25ee4bd889a9483))) (q (q (w 0x63c4c984f51482 0x19742e085c30b02 0x77c3e34a4184fa 0x27cc1bf8a411036) (w 0x32824f9c0c30792 0x29062e185c10cbe 0x9f62e0827d0b05 0x63c0eb899712f5)) (q (w 0x1704520881b04fa 0x264c27a80c30b86 0x1cce073873284fb 0x206c4c889eb0b01) (w 0x167c1b987c710e6 0x13d413e835513e6 0x170c2e080c31326 0x9f615b881a8187)))))))) (q (q (q (q (q (q (q (w 0x15644bdc645112d 0x76e2e185bf03b6 0x14a24c8cb311135 0x11c415445298c9a) (w 0xbc417c89909327 0x226a4c8c5c10b8a 0x26464c882f90cb2 0x14ca4f5c58d196d)) (q (w 0x14ce2e085c50cb2 0x27ce16d82e10e45 0x225a520c8a91145 0x21c1d44bdd9992) (w 0x328615e8ccc98eb 0x258265bc1db0c7e 0x23da661c197155a 0x21fa663c4430cc2))) (q (q (w 0x9842df85c119b2 0x33260ed81fb03ea 0x332465a8ba110c9 0x272c4184cb590e6) (w 0x272e19082f112fe 0x3366088824702a6 0x272e12381591395 0x336e31282711999)) (q (w 0x4444e54cdd9062 0x1fa42c78cc31036 0x32dc44980c31112 0x272e65a81db1992) (w 0x272c1aa849918e9 0x7d41308433196a 0x33724e5c1db03f6 0xad44cc4c7585e2)))) (q (q (q (w 0x91c0818c75063a 0x1b4c485499983b6 0x1b4038826d18eb 0xbe465982a912c2) (w 0x11bc4cc881b032e 0x163c4e588551072 0x76c06188890fd2 0x26661238cb71126)) (q (w 0x200c65ac1790399 0x20e448482b500e2 0x11045578cdd9036 0x228c23c8cc30c2a) (w 0x266443984fd06ba 0x163c66489cb10aa 0x22241238cb71126 0x26660ed87e90186))) (q (q (w 0xc340808cdb0565 0x226c32d81db1397 0x1b0c3014cb79332 0x16fc2e084351993) (w 0x170c2df8cba99b7 0x1b4c1ae890a9977 0xa8c30b826d0ae6 0x222441c82f10552)) (q (w 0x2882485c81b0186 0x14944394a2186ba 0x242c35b84f51442 0x5d403680711976) (w 0x206c0cb81c70396 0x91c2e085c5196e 0x30c44487e90b1e 0x32de0ed89991136))))) (q (q (q (q (w 0x32ee12389911401 0x28ca372c6e500ed 0x1b94519c36501e6 0x20e465d8873189a) (w 0xac0618889014a 0x206c32d89ca814b 0x71c0e580a51397 0x1fa42c78cb7048e)) (q (w 0x336c43f80c31112 0x76c13089991136 0x272a052c1fb03ea 0x30c44480a5032e) (w 0x76c4cc889b0fd2 0x272e2668bdc814b 0x17143288b5b0d59 0x180c20789cb0b82))) (q (q (w 0x224c2e085bf0d7e 0x226c66d887f014a 0x7d40ed82611332 0x1c448540a583f6) (w 0x206c0cb8cb300da 0x30c4448247061a 0x1afe0cb8a2083b7 0x196c27a88731036)) (q (w 0x171435786b30cb2 0x30c44481db0b82 0x21520edc0a50b16 0x76e05281db0b52) (w 0x2940ed81df0fd1 0x242e123832083b7 0x76e05285ff03b5 0x29524ccc5190d6d)))) (q (q (q (w 0x91c4e5c31d05b2 0x17041788bf896b7 0x65c55682a297bb 0x32de081847e955b) (w 0x25f265dc1530641 0x17fc5ad4cdb89ea 0x76c44d80a505f2 0x2942ff8a5496b7)) (q (w 0x2956123831d05b2 0x16fc2e282d91475 0x120c5a981269477 0x123c534886496a7) (w 0x157c42a8b53066e 0xa1c0ba80cf12a6 0x23dc43f8a3b050a 0x189431c82711006))) (q (q (w 0x44466c82b304c6 0x9842ff8a5505e2 0xf240fd81f50fd2 0x20e42e185bf0b6e) (w 0x30c44480a50b16 0x77c5ad881b0cc2 0xbc44e54a55814a 0xacc05285ff048e)) (q (w 0x56443f49cb8202 0x1524272889694d3 0xc8c0a98a690942 0x3544844b5b848e) (w 0x115c029803119b3 0x1334453847308aa 0x10e460b854909ea 0x30f406a8cdc99bf)))))) (q (q (q (q (q (w 0x15d42b784cd0332 0x11cc27a86a10a8a 0x12a442a835d148e 0x162c123883919be) (w 0x18042ff80c31112 0x9843f481db1136 0x7ec0fa80a503be 0x29a452a88730872)) (q (w 0xc8c0a98b5b10ca 0x272c30e8a3b063a 0xa6412385ff0c02 0x180605282b51006) (w 0x25f24e5c5ab0149 0x65c17c8cc31326 0x206c4e587e91327 0x2224052858b0c02))) (q (q (w 0x21cc0ed889b0186 0x2e4456460194aa 0x1b42ba86d70d42 0xcdc1ae8395037e) (w 0x1c742d4855f10aa 0x5e40bb82f505f6 0xa14143831d02ea 0x206c13888031476)) (q (w 0x16dc3f485ff1326 0x91c41c85c30b7e 0x30c44480a50b16 0x295443981db1136) (w 0x77c300862504c6 0x7540db40a5814a 0x19c08941d580b6 0x30c20edc1b7036a)))) (q (q (q (w 0x149415841df80ce 0x17140ef81b90702 0x2941e481fb0b82 0x123c22186590186) (w 0x1adc4c7881a83bf 0x63c2e085c513e2 0x73a138c4f5014a 0x196c0da81cf83ae)) (q (w 0x15cc30b864b04e2 0x170c2df81fb1442 0xd742c680a5031e 0x73a138c0c31112) (w 0x73e05285c30b7e 0x21540ef827110e5 0x17c155814e83bf 0x9840db81b502c2))) (q (q (w 0x73c07784f510fe 0x192c523847312da 0x7d41ae85730c2a 0x226c052818f03f6) (w 0x222442a858d03be 0x192c0e741df8186 0x9c424781da84e3 0x30c0fd81df10e6)) (q (w 0xd1c1d141db814a 0x98421981d503bf 0x76c0db806703ea 0x129406180a503f6) (w 0xe020eac27103b6 0x25ec0e741db80ce 0xd4c4bd855e83eb 0x6dc0e3801302ea))))) (q (q (q (q (w 0xf0c0fd81d70fd2 0x63c12385c30b7e 0x222442a858d014a 0x328a0ebc1d50186) (w 0x7560ea81d712f6 0x14a432689770fd1 0x63c12385c30b7e 0x73c66641d7814a)) (q (w 0x16a40eb88970c8a 0x7d43f441cf83aa 0x30c44481cf0b1e 0x7d415c81b4839f) (w 0x224c06180a503f6 0xafc65040a5839e 0x248443240c38c7e 0x73e0cb8a48836b))) (q (q (w 0x75645186151871 0x118a061c5a70185 0xb6418e41d789de 0x9c6030838083eb) (w 0x1fa2158c1750abd 0x9ac15146018a52 0x13fc2ed86a292ef 0x144c244854092f7)) (q (w 0x1d5e3ab841c9397 0xfce1f983f10d45 0x21ca51dc5a90c0d 0x206c1318647197e) (w 0x240c30d88651146 0x14e425b8a73096a 0x29263698726896b 0x1b5a52ac2f5159d)))) (q (q (q (w 0x2a534c71d032a 0xc344cc400b8cba 0x11ee272847a9333 0xa1c26682d90d25) (w 0x17144cc4b5b88ae 0x24ba4ccc65b0b82 0xc343574c31866e 0x226c32d85c10b8a)) (q (w 0x32861e98918987b 0x13f444d865b13e1 0x328e26a853c93e3 0xf341e185c519a9) (w 0x1c3a1e1c52b0b7e 0xbc418f4cbf8e32 0xfc41fa839099ab 0x32fe65f81a099bb))) (q (q (w 0x337e17d82f50e41 0xb643ce8155063d 0x1b243048caf086a 0x338615d87e8995f) (w 0x2942df85c1195d 0x225c15a881b05f2 0x3cc01586d6995f 0xaa462681c70396)) (q (w 0x1dbc2ef8c99045a 0x20e42db874f0e56 0x1cc3228a1e99c7 0xadc42a87e904a2) (w 0x103c21884350f3a 0x16fc2e086c90c12 0x2f7c4324a1f814a 0x206c13286c908f6))))))) (q (q (q (q (q (q (w 0x32bc4018897143e 0x5dc3d74a1f90fe 0x4e418f4caf8516 0x339e1fb83ba99cb) (w 0x9942df843916b5 0x67e38b819e96b7 0x2ab2674c18f0ae9 0x1ab432b888906ba)) (q (w 0x17042e28bdd0a32 0x1fa43618bdd9036 0xad415d84a910aa 0x2f746704ceb9136) (w 0xad449e843110aa 0x226c67588970d7a 0x2d6a49ec87f143e 0x1af423d886501b6))) (q (q (w 0x21fc4cc881b112e 0x24f44018a1f1136 0x21cc361853288f7 0x21fc50f889b08f6) (w 0x224c2c9860088f7 0xa12299c58b0186 0x335c3024601840a 0x21fc05285bf0b82)) (q (w 0x1e7223dc47b0b16 0x103c219853b02b6 0x170451d887f88f6 0x11ec27e80a50b7e) (w 0x222432f876a927b 0x22a44b688a306aa 0x338c0ac8c668ed7 0x1aa4532896d07ee)))) (q (q (q (w 0x206c4c982f91152 0x11ec44d84fd056a 0x21fc30349998fd2 0x266615d8998943f) (w 0x272251dc15908f5 0x2464334843f1146 0x10441718323049a 0xbec51d853b18ce)) (q (w 0x13f455b88390b6e 0x1fa449e885508f6 0x2d6e44d89991006 0x13f42e185c10ed5) (w 0x24f442a8b5b08f6 0x9444bf476b9136 0x54c0ae879d127b 0x30c3b582c096b7))) (q (q (w 0x183c2b8476b9332 0x17042da8a1e97bb 0xa1250fc0a50b7e 0x1c6436982e102f6) (w 0x8b42b681a10e1e 0x3cc45486a912da 0x25e44d282f901e2 0x2adc41c85b704ca)) (q (w 0x9f40bdc47b09fa 0x200c44d876b0376 0x3294667427d9332 0xa140178177000a) (w 0x99441c85b713a6 0x140cb8c4c8ed7 0xbc0bb89999112 0x16dc4e982850ed6))))) (q (q (q (q (w 0x21123b5c2651072 0x1cc1cb484581e2 0x33363228ccc994b 0x32ae2bf8cab06fd) (w 0x30f466bc6bb112d 0x266a61ec27d0d32 0x1a34670c40f099a 0x171432486bb0c12)) (q (w 0x9f405285bf0b82 0x11ea671c47b1006 0x170455c4ceb97a6 0x225a55cc0a50b7e) (w 0x211442a4ce399c6 0xbdc38e876b000a 0xc740bc817705e6 0x99441c85b7050a))) (q (q (w 0x1dae6718c3d1036 0x1b5a0b3c2f102cd 0x1f6e62687db01e6 0x1f6c4c082f30e39) (w 0x5e40bb8249037a 0x20e42db82850ed6 0x338c61e881b04ca 0x1dae67187e905c6)) (q (w 0xbcc17b89c31331 0x26023edc8390b6e 0x266618e8845837a 0xa140bc81770fb6) (w 0x187434747db84ca 0xb6444b86bb0d5a 0x1fa43b584f50fb6 0x9f42df85c10b8a)))) (q (q (q (w 0x1dae6718c3d1036 0x17042d086571955 0x94a3edc5c30792 0xc7c393820502b6) (w 0x3c415086d3063a 0x2ce4510819d115a 0x287c42a87db1112 0x20e41438285005e)) (q (w 0x206c132827d08de 0x1dac0dd8ce3187a 0x1c9e67182e308f6 0x1aca50fc19d1465) (w 0x13d42e082f119ae 0x3c452482529957 0x88c102815b01e6 0xc7418f8981054a))) (q (q (w 0xa1c142802f1956 0x206c132827d1072 0x1dac0dd8ce3187a 0x338c171847b0e4e) (w 0x71c1318adc84fb 0x33343664727850a 0x2942df85c10c0a 0x1b3623d852b0186)) (q (w 0x18e4432848f16a5 0x63c52e883101aa 0x42441c85b70792 0x1dae06788890cc2) (w 0x49c36b848f199d 0x33c41c806b00da 0x104426883ba9493 0xc5c29c853b18ce)))))) (q (q (q (q (q (w 0x20e43b58a490396 0xbc413e88730212 0x2adc38e872316b6 0xbec15a880308f6) (w 0x31c23b5c8550b6e 0xa1c3d786170332 0x16a444488550ed6 0x5e40bb86cd0b2a)) (q (w 0xad440188390b6e 0x1b3644d82fb0fd2 0xeec20d84b5112d 0x319c391875b1392) (w 0x9345728abf0a76 0x184c30b831704a2 0xbec36682850e4e 0x20e42db889b156e))) (q (q (w 0x9f443986610212 0xad4401847b05e2 0x17042e28b310fd2 0xbc413e88730cc2) (w 0x33aa25acceb056e 0x206c13e88731322 0x6f414244b5896a 0x171618e89810b6f)) (q (w 0x1b3662c80110df1 0x65c444865d194d 0x21cc2e185c1031e 0x28ec4d0472784fa) (w 0x11ec660876b90ca 0x11ec074876a9477 0x29264d0847a8ed7 0x54c0ad89530f39)))) (q (q (q (w 0x13340da4a5d88f6 0x11ec52e85391492 0x1fa20dac8030ed6 0x21cc51d881b0e4e) (w 0x1c463a472784fa 0x292418c81cb00da 0x1c9c15482a304da 0x26443f484b51072)) (q (w 0x21cc4018a3b1036 0x13345cf472784fa 0x1c9c43289210ed7 0x9f443981b510aa) (w 0x21cc081880308f6 0x6d640182bb04fa 0x6d60da82e30969 0x200c23d84510785))) (q (q (w 0x12d631c8bcc8787 0x2f4a1e1c3c3112d 0x264423d872785b2 0x206c1e1827d10e6) (w 0x30521e1c803056a 0x18644d5483982b6 0x11ec1e1889797be 0x1ccc4a783808787)) (q (w 0x7fc0fd831119a6 0xc9422183cd0792 0x9f4439848f09ea 0x1840a541fb836a) (w 0x22fc32e81fa80c3 0x110c247847f0902 0x9f443983c310ca 0x15620dac1b509ea))))) (q (q (q (q (w 0x63c4c041fb8c8a 0x40c0da41ff85e2 0x206a0dac27d10e6 0x21fc27a89f11386) (w 0x21cc0ad82510642 0x181c55c8b930f3a 0x163c2c9888910aa 0x170c2df85c10fd2)) (q (w 0x224c0da858b014a 0x200a052c47b0186 0x6d42c58529112e 0x1b5a052c0a508f6) (w 0x164c656427d81ba 0x29443289eb1112 0x6d42c580c31126 0x1fa40528cbc8787))) (q (q (w 0x5ec44d43cd8786 0x215429988030fb6 0x1fa43e3881b079a 0x21944f588890786) (w 0x21cc0da858b014a 0x15620bdc0c31126 0x2e4c4d3864b03a2 0xf0c3f4817b192a)) (q (w 0x29443289eb1112 0x30c44981b50b16 0x17041e485bf0b86 0x13c02a81ca814b) (w 0xb9466f40c386d2 0x1464631417b8646 0xc8409b831c836b 0xf0e07986e0826f)))) (q (q (q (w 0x11da1e4c6bd14c1 0x12cc57c43cd86ca 0x11ee39e83bb067a 0x268c39d8cdf18f5) (w 0x186a294c327067a 0x2e6c2394533896e 0x170628c8bc48b7f 0x2ffa2e1c6c30d65)) (q (w 0x32645674733861a 0x1c743ceccdf0a06 0xfbc267874e8f8f 0x14ec2398c670a72) (w 0xb2413747db8872 0x73411181a28593 0x1540e447e98392 0x5fc0f2826e9007))) (q (q (w 0x1a5433386a29037 0x72c0f181a290ab 0x21963f48c4f02fe 0x78c10583010635) (w 0x78e627817f03ca 0x14f2180c56b0c35 0x15b4352456b87a6 0xbe435248738cd6)) (q (w 0x22263b4861a90ff 0x1b74387870910c9 0xce462f48938da6 0xaa42dc81950776) (w 0x140417c89931166 0x10e423b83f512b6 0x32cc62781c89137 0x1b7462f8709032e)))))))))) (q (q (q (w 0x72462781ca917f 0xb41c586ce92b7 0x22cc2b682a89323 0x317c3ae850505f2) (w 0xc824d3c3f50da6 0x2adc572817b82f6 0x1ff40da88089387 0xa2a4f5c7f1100e)) (q (w 0x8c3c349f185c6 0x29261b189189477 0x28ee00c801f1475 0x339a52ec3d30d9d) (w 0x337c35386a9096e 0x1b241174ab98dba 0xc3c4f34add82be 0x205257cc6570be2))) (q (q (w 0x10c41d04b31856a 0x57c1174b5b8b3e 0x2e6e15a880e9727 0x1dea5c9c6c31725) (w 0x15a430d4bcd80fa 0xed425b8c5b06d2 0x21940aa8076982b 0x30544d183631386)) (q (w 0x1c3439f870b0dd6 0x2f439a873d0e76 0xf5c00386cf067a 0x21924e1c47300a6) (w 0x1c7c3a787030e22 0xe23 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144294180267714720978730915843553859092484),(3,67),(5,130857387614409),(6,1148555359906676919),(7,9335065929974743187652),(8,1805979735667294212),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,657604719426961424),(27,1491011),(29,66800826099900788803485832),(43,120960709206217),(44,999917878961578119),(48,8191250673024153862279),(61,1148557009039925461),(64,65289853509024612403519621),(70,70126220906298579530875015),(71,123709488177287),(74,9187451443338951557268),(81,549707644132965457773498335366),(82,235),(83,17114833116),(85,118211795869897),(87,1130525566757953671),(97,807168341448865030987638505513),(100,1108005919353659542),(101,14161494171),(111,9999671349),(117,959382182841196677),(134,999917878961954963),(137,7969961830873688367239),(155,4161142805),(160,8560239617486827618436),(162,8560302678878136598664),(168,9076622340864584368191),(178,7674633757517434462344),(179,1153061708312076351),(180,7969898756287098962068),(181,1067469673342738564),(189,1819524075559976992),(190,1315075283132653572),(191,1315079681447600132),(196,14295834771),(198,810742502202318980),(207,15089679871965743341574),(208,10847144907794660253702),(209,10847144912193109417990),(217,819750800968704134),(218,140204712927415),(219,1035923583082487942),(220,1035927981531652230),(225,9335178535360133562461),(231,33249297426088229165522985),(234,4058752127208505663561),(235,5111771402567281864138860839665860),(237,1035941177416278183),(239,7969952820925856006280),(241,787418121219156452310067183620),(244,9261373532570748764310),(247,70125667499474967975755911),(250,12684083248),(253,1139540463667921060),(255,105014568083509),(265,9445746396066468855963),(266,1153052362061512877),(269,1071984268623061157),(271,5192923331761572821935160869372066),(277,30239925592079),(279,1153045214430568608),(288,67102983767830900373586054),(298,9445746396616225054880),(311,14905230450026009223186),(312,1035941177416278159),(318,119989023840511190087385094),(344,1099008066618687525),(356,14905252968024146075666),(361,118211795779765),(362,9003074085040837599413),(384,4501505510174120886311),(386,9408893424920318804130),(389,70126220906302428157116551),(402,999917878962200759),(406,26374619235),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(414,1459208065542299652),(415,1459212463857246212),(418,70125667467949770584162437),(425,954875284611965060),(435,12027664488512367419398),(436,12027736546106405347334),(437,12027736550504854511622),(447,963883583378350214),(448,1035941177416278150),(449,1035945575865442438),(471,972891882211819653),(473,140204712902839),(475,69822679785494),(477,15053020595190753755202),(479,923326993851793540),(481,123615875086332472095555588),(482,932334193106534532),(484,9408979023552627589310),(485,986377388634980484),(486,463918595878076423),(487,119860593524899),(497,1153060606586691772),(500,633902378470239620021729198242),(505,69827176308815),(551,120960574890165),(560,604181540181999570305777287332),(562,990910679573102740),(566,34088551882774),(573,8275485590293334547251287871209476),(575,999917878962077846),(578,1013428127551529110),(602,9002961470857877291141),(604,52232909922324),(611,8191327264454791561351),(612,140754200355032),(630,138553499295956),(633,436900845800652817),(660,21103725760612433535612300698828767236),(665,441403896880578610),(678,26106183779),(681,73753072152125359902728340),(685,129757942939812),(688,172881056005563541084852520398541734068228),(693,436899746557763616),(699,12818587708),(700,75264709141079201391853694),(701,936841641964216462),(702,131404995559591),(705,1071984270166769830),(707,1139547609687818408),(718,8744680027829260558468),(727,77380661366800326631866544),(731,2213848007116476194855),(735,807167736690847856388574085126),(736,1148541614802862225),(737,1148548761964495038),(738,2287666511357753573417),(747,140754468945981),(751,1648378493358686254),(752,1648386740299874350),(761,1144045712428351662),(768,270245118056210477),(773,9445881511203122577584),(801,16712114228),(823,1751969532534800442),(828,77380661348783180349800610),(830,1144052860663341242),(831,62871669684270893737582734),(841,1153060608667254972),(843,3837386676579804168214),(846,9445881522749001441487),(847,4685914399718014181426),(853,6308945987),(857,1153061708313116862),(858,113260906021007),(863,31435871762645741338026025),(870,212945636320753039272520499204),(871,22972247214609227875139588),(872,1751936540138848260),(873,1769950938648330244),(874,230282539526695494737429979142),(875,1787965337157812228),(876,1121526065158439108),(877,1751958533056086060),(878,1823994134176776196),(879,3318039),(880,1842008532686258180),(881,7748447747163028619411),(882,21763099804354644795244548),(884,810740302977540228),(885,3350793),(886,118209647952019),(887,77380661308244735987212496),(888,1148518522240155798),(889,9076798003793396162695),(891,3252503),(893,139104663568468),(894,3350807),(898,3219749),(899,3252517),(901,3350821),(902,3186983),(904,9683608124917716526414381190792737462341878202372),(905,3285287),(907,3350823),(908,1769972931565568044),(909,14646976032994075500562),(910,1783483730447679532),(911,14352044320389790793794),(912,1819512527466643500),(913,1842030525603495980),(914,8560262140434176311432),(915,12684369982),(916,3350833),(917,14499618272979467206722),(918,14794766178158820032578),(919,3187007),(920,3350847),(921,140204712976567),(923,3252549),(924,3285317),(925,3318085),(927,3187015),(929,2150187984958800258232302042628102),(930,3285319),(931,3318087),(933,14942340130748496445506),(934,32040297801484556246286402),(935,14610298737421724516418),(936,27381252195),(937,1121517267924459668),(938,27112816739),(939,262472305868950137102397882384),(941,3318097),(944,3318111),(945,80273342496875),(946,1801509128435875898),(947,1769983931044282426),(948,1819523526945357882),(949,14831853662),(950,756685010740740136),(952,3006791),(953,900800198816596040),(954,954843394345042004),(957,138548264091780),(958,1143994578694602878),(959,963850593599782998),(960,819735405523927094),(961,1035908187637710950),(962,1008886589873487968),(963,810728206269186100),(964,127008694149255),(968,139103322210492),(969,2150098844208105591415719610859524),(974,67133437463521998369287479569699708972),(978,631423777755100336306609701014),(980,572011034853392434),(982,4464607518428148080678),(983,2150098844208105591415721020260358),(984,77078356106898279945904290),(985,140203236450505),(986,123709353959560),(987,1117012568181407864),(989,3579091739247060246597),(992,311994441502525245713119985710),(994,15101141125),(995,549962109153704294039309749282246177964076),(996,40878466961410820634091620507504132230),(998,3557179428),(1000,139104999973084),(1005,980480551227332701892322541600),(1012,727940178934492589958258294790),(1018,8560329705973257527462),(1025,3837242545447534395399),(1029,9076798003793396162710),(1030,8560329705973257527465),(1037,1000343805319901705229530447876),(1041,981901280825409620),(1042,9445872497405254336681),(1044,1153052362061652173),(1045,99515802632276),(1046,77380587633871627382128813),(1048,7932955736241568268438),(1049,69823657410009289765077124),(1050,959359089606967336),(1051,81917643251765),(1052,53330475032593),(1053,8302007721203017785480),(1054,8486403092793753395252),(1056,1116972980930379896),(1058,2287643992259836583973),(1060,1148541614803321039),(1066,626471413061253009550160543838),(1074,48855051566222282389220541967431155716),(1081,4685936904520669290535),(1087,69827176546359),(1092,122106156801986368461291570),(1097,17282032914407886421013769330475712516),(1099,6510256181),(1101,4549524901224533947156238233581989253286608900),(1105,463922444504809545),(1106,463924093772251215),(1107,51682885672982),(1108,69825297276990),(1109,46733271146546),(1110,463922444504735766),(1111,1153061708313116883),(1112,140754468692181),(1113,572017629976780822),(1114,1013432525396541492),(1115,51682885394454),(1116,1148557009912430812),(1117,9445881522748330311893),(1118,50583374045204),(1119,1159744930386563912731269882125535891851100164),(1120,140202229817554),(1121,10134519894),(1122,126456656355462),(1123,15906275380),(1124,15906537556),(1125,9445872512251077689564),(1126,119305065365576),(1127,136903761068104),(1128,119305065463880),(1129,990910679573217461),(1130,3837314627233714348040),(1131,9445723850024745074728),(1132,311992929939422362203222278210),(1133,1148557009576755388),(1134,1139547610493419735),(1135,12147687464),(1136,1013428673481703560),(1137,140754468438203),(1138,119303454752840),(1139,77078356174465470442569944),(1140,119303454769224),(1141,64987179143083960426365063),(1142,1139544861714432196),(1143,9003074081740625051817),(1144,1040449724912951465),(1145,74357498236005668642955430),(1146,8523368657784919367830),(1147,135255031472338),(1148,73752777004220180550230217),(1149,1144033610820223048),(1150,8053489704),(1151,9445881522748867313852),(1152,9445804952206936891567),(1153,69827176415287),(1154,9408852905719019782279),(1155,9408979022453115945148),(1156,2435213424755130548228),(1157,11878776864),(1158,977380083239551028),(1159,30240126828564),(1160,96113661366432238636785710),(1161,1148536666665304214),(1162,140754468700348),(1163,1143996227424780340),(1164,262470492037476332793191841836),(1165,9408915966558156980386),(1166,7933005284632488460420),(1167,3579051173861910544396),(1168,120960709206197),(1169,572008835561603134),(1170,3624304680),(1171,8560262140434176327816),(1172,1053947328648847525),(1173,7181090856),(1174,1153060607593390268),(1175,47834460618772),(1176,1013428677844189334),(1177,69825297342526),(1178,1139541563179540688),(1179,9335052421375286984858),(1180,77380587521269540660576461),(1181,382843355748802580),(1182,29139809861649),(1183,17614360195764021198591594200123359236),(1184,1144045712428294318),(1185,9335151498367663227085),(1186,633896030576569881606447734944),(1187,1153060608667254963),(1188,572010484828921878),(1189,1040445326731427912),(1190,74357940935342691024781490),(1191,972894631594893460),(1192,9408947493956988068030),(1193,7933005263191206428817),(1194,7896026188507045937238),(1195,1099005867595538637),(1196,136903425425460),(1197,88255421988844984502124548),(1198,1071984268623323312),(1199,136903425425462),(1200,69822679760934),(1201,32989040255012),(1202,1044959372659728548),(1203,74357940935341590908985522),(1204,103913848479780),(1205,45633759518740),(1206,572010484829143110),(1207,9335178504563673677892),(1208,274854729019115366590001463342),(1209,743151116342337574),(1210,887266306565939270),(1211,34088820334630),(1212,69825297047574),(1213,572024229798355023),(1214,572008833883758630),(1215,3557163040),(1216,34088551882790),(1217,9445881522749001547998),(1218,262468981064678267941168398340),(1219,591805464962424588981524570308),(1220,73753182904654535104045138),(1221,9335106447525834768546),(1222,3837233538248413872133),(1223,105007051849766),(1224,22972210321121080456060934),(1225,4685941425714160394281),(1226,9335151507164628623556),(1227,9408911461862038323398),(1228,2287666511357753499685),(1229,6510313552),(1230,81919790981188),(1231,8633927509091902857378),(1232,53332622876704),(1233,262470492037476336092465086468),(1234,69822679785510),(1235,130684215305685465001102530964950765060100),(1236,50583239802933),(1237,53332018872373),(1238,69822679752751),(1239,32988100558865),(1240,436899746289025041),(1241,1153058410315186392),(1242,77380034150470326601253037),(1243,90713736257556),(1244,100067437764742),(1245,1148555905367113890),(1246,463901001746030614),(1247,114905475416096),(1248,414377898519330836),(1249,95042366073918660532704401875774282758195758458134532),(1250,74357940935341591244529842),(1251,1148545463832068262),(1252,38387896255756103330676780),(1253,8302025743299115614368),(1254,8634116660276118233255),(1255,131404458352762),(1256,67623992074260),(1257,32989040254996),(1258,54429986775078),(1259,17249017982),(1260,53332018855968),(1261,887308094182588581),(1262,1139538264241578148),(1263,69825297104947),(1264,53332018872340),(1265,1148553160883396798),(1266,47834460635158),(1267,9445881522749001547966),(1268,9371900798748634554406),(1269,810717208602132532),(1270,1044959372659425413),(1271,47833453846550),(1272,3557064724),(1273,1842030525804879918),(1274,9408812373322977427551),(1275,990910679572709509),(1276,66498890031610684440100996),(1277,1013430876733325513),(1278,9371909852130196578344),(1279,972894631594852533),(1280,6510067760),(1281,53332153114644),(1282,73753035303663852841246740),(1283,53332153114677),(1284,9002984003701568995476),(1285,68010194893611054185111712),(1286,139654687866932),(1287,1153052362061488304),(1288,4058752127208035762198),(1289,7674638264415596716168),(1290,136904701427878),(1291,74357239914028594649227462),(1292,972895730301067411),(1293,614085362838499057492575682680),(1294,9408979025753060155582),(1295,468430991934283783),(1296,3837386689776091471910),(1297,1108016365787996326),(1298,4058752127206894788649),(1299,1076417492458979366),(1300,77380587521266241387438240),(1301,9445746397715736682656),(1302,9445746394417134698656),(1303,9445746394417134690464),(1304,9003002018649834406021),(1305,3837386685925653004295),(1306,1035937873579024425),(1307,283148828649031044570458329201318871220356),(1308,140754468946108),(1309,8634058124478226268212),(1310,9076843046387410083975),(1311,9445872506202152796324),(1312,4685936917166730846270),(1313,127008023036070),(1314,3837283095438514528273),(1315,463918595878494230),(1316,17614360255194815450199068847160803372),(1317,1153051260939215024),(1318,9408852906269715611798),(1319,9335151509363249086587),(1320,12683968544),(1321,9335065929974743187604),(1322,8523726907),(1323,1108016365787996358),(1324,73752444949314401467441285),(1325,77380661402821425928437922),(1326,24483404489127514343522308),(1327,633902378211967181993612247202),(1328,9445881522749001416894),(1329,752191854459879465),(1330,69825498669118),(1331,140204713132220),(1332,17613609726801645310645872814238875652),(1333,34088551628819),(1334,1099005867930976420),(1335,53332421550148),(1336,69825498669088),(1337,572010485097603104),(1338,5963285945831363328468749115490310),(1339,140204712845502),(1340,1153061709319692478),(1341,9445795942808591663279),(1342,77078171589914098054824056),(1343,9445872510600199241915),(1344,108313439215748),(1345,122604070322238),(1346,3837386691973973729321),(1347,9335025395928628043977),(1348,1117015317564457080),(1349,119311306784854),(1350,1144034165945630846),(1351,557140121031340012155456602132),(1352,9003002018649834405909),(1353,441397847553171511),(1354,972895730905170070),(1355,1117010915222388856),(1356,262470492148165809933201719312),(1357,140204713099439),(1358,69825296998447),(1359,8523702334),(1360,1040453574143418569),(1361,9076798001594171465878),(1362,1148557009711120606),(1363,1148557009711063262),(1364,1153061709319749815),(1365,1148557008100319422),(1366,3837386676580274069545),(1367,468430992672219143),(1368,138553432137854),(1369,980480551227314684194674253890),(1370,8523702366),(1371,8523595835),(1372,4549524901556820678545424012304464993990000644),(1373,4685909891720273322016),(1374,123314344747336099095494722),(1375,572024229395554336),(1376,108312969494662),(1377,3837359656632179630088),(1378,3837107435808439205893),(1379,414377900465856589),(1380,1148555359436914878),(1381,9076766462650871070886),(1382,972895727079120967),(1383,69826370846779),(1384,698225990771489792647470661644),(1385,623995532539951399431013286036),(1386,727940178971584252433408524294),(1387,9445881522748866920621),(1388,633901773896631307477961785506),(1389,1148557007965880501),(1390,139103322210505),(1391,579421832775745762476176982148),(1392,1837529677708247086),(1393,9408947490108965724326),(1394,1819512527466668073),(1395,69822209974304),(1396,9076843046387410460847),(1397,140204712566957),(1398,981902380337037398),(1399,9408947493957323702462),(1400,7969961829224622252167),(1401,77078356106898277798420642),(1402,752191854459822088),(1403,2576128491365168170659189658861612),(1404,1153061709319823535),(1405,9335151509363249086651),(1406,74961370777932934717407352),(1407,999917878961037335),(1408,8523368657784785150088),(1409,1117012568382709880),(1410,8302025743848535875744),(1411,887266306096152584),(1412,8634058124478226407589),(1413,579421832443704358700487573558),(1414,122408425186410819356295234),(1415,119688342092277903713206338),(1416,121502545199136),(1417,1004420928631717972),(1418,1121518367436087446),(1419,1139534415481462938),(1420,8523395679932774949014),(1421,609136625549358428175966994566),(1422,8560262142083443769477),(1423,3837386668332997222436),(1424,8191327264457543311495),(1425,968389929234120836),(1426,1153061709319676109),(1427,936844940499099788),(1428,1153061709118619823),(1429,1148554810553598168),(1430,3837359659931050475552),(1431,127006882062505),(1432,123157449801782),(1433,14647174186978827886598),(1434,12027664488512367419431),(1435,4706088535477877643381044008779910),(1436,56628540227631),(1437,468430992672694351),(1438,15089819494550180372486),(1439,1148538315999994054),(1440,9408961004756541432034),(1441,114905475432480),(1442,6510329941),(1443,515044718053547161498277707908),(1444,9445746394416597770400),(1445,9335178535360133865692),(1446,119859586490514),(1447,9335065929974743072916),(1448,8634089656273023344775),(1449,40878426359450087458638502489129926804),(1450,127557107744932),(1451,1153049061915992240),(1452,9076798002144061571255),(1453,8523409190730717511876),(1454,7785431311700773118084),(1455,4990042280206309504225034221305990),(1456,67103426629303556386209934),(1457,1035937876733272169),(1458,12027777091697191215110),(1459,135805256892580),(1460,1099005867595309229),(1461,1099008067021627556),(1462,136905037242564),(1463,450660955346235410771977764998),(1464,9076770979996407218326),(1465,69823015346224),(1466,1121517267790143636),(1467,136905171460193),(1468,10810269458237556883522),(1469,1099008067021463748),(1470,1148557009912316094),(1471,9445872506202488479932),(1472,9445746397715736633504),(1473,9445746397715669524640),(1474,1153058410315284696),(1475,9224480056519031406770),(1476,1013431976379072695),(1477,9187469459386929922181),(1478,463901001544704022),(1479,1108007568621101266),(1480,140754468946140),(1481,140202833838281),(1482,1153045214564942040),(1483,549493036112338997),(1484,391858251249369095),(1485,109963310071862),(1486,9408852908469007302810),(1487,6510329948),(1488,69825498636373),(1489,9003074085040837796041),(1490,1153061707239112879),(1491,77380661294717441678770326),(1492,1153061706366836926),(1493,140754603188444),(1494,47834460618805),(1495,1013430876733325493),(1496,9445746397716005183689),(1497,1153061707440578750),(1498,999887088542466111),(1499,127008023060627),(1500,3557179412),(1501,3691421716),(1502,121502545084448),(1503,17114521813),(1504,851277648030400656),(1505,1153061709118496990),(1506,9408852909568585629841),(1507,9335065933273747423377),(1508,75264266387686887108559016),(1509,2150158270771006118239627001348102),(1510,1135017616814973060),(1511,74357719601440902302261449),(1512,9408884439714182586569),(1513,6510067772),(1514,954875284611965093),(1515,122604070223934),(1516,14966071388),(1517,140202833805520),(1518,554003234286264358),(1519,5704687666),(1520,5704704053),(1521,633893310382795283698187239574),(1522,1121513419298078901),(1523,8523368657784919343254),(1524,1067452079008948356),(1525,9076770979996205891767),(1526,1013406682913554568),(1527,1139534415213011125),(1528,5704802357),(1529,9076798002144061571207),(1530,1139538264241643693),(1531,1153061709319930044),(1532,1153061708313141438),(1533,140754602811582),(1534,118211795820692),(1535,140204712976574),(1536,9076770979996205965462),(1537,9408979023553500029150),(1538,972888030498160785),(1539,9445872504003465158832),(1540,9445854496202495418584),(1541,69823015346208),(1542,9002984002601856114836),(1543,8707908164912011411631),(1544,14462468055461750177808),(1545,1040449725517078678),(1546,54168616924539339162553746534389137414),(1547,1153045214564909201),(1548,1153058410180960472),(1549,617050328923709508),(1550,8302007727800557535380),(1551,999917878962151559),(1552,9445872504002324045969),(1553,1121518367436087431),(1554,633901773896676370955582980116),(1555,633902378470275648821365407906),(1556,1121530463204942039),(1557,995412079304810661),(1558,604186074354930022499361554629),(1559,1139544861714432164),(1560,108307734503444),(1561,4685936918815998140457),(1562,4058752127206357917734),(1563,3837386668333064380454),(1564,4058752127208774099017),(1565,1153060607593193645),(1567,16912916534),(1568,16911876148),(1569,1144032512986611838),(1570,116560313360519),(1571,311992929976338370547801489474),(1572,76771438557433324471173196),(1573,9408839397120100843670),(1574,47832447107091),(1576,1747425245675167748),(1577,77078245480481981489201327),(1578,1148557009912447198),(1579,9408852905719624155286),(1580,10256777048639016419346),(1581,69826371084375),(1582,8302034716959037333646),(1584,8634089656273022886021),(1586,1022438075987951764),(1587,53332622811168),(1588,136903760986196),(1589,1787970838340345860),(1590,252559716987521837668862312452),(1591,16912818230),(1593,17614096561584327188257083268694155310),(1594,3173137230899041058820),(1595,1135017066924613713),(1596,19948899517284195091136516),(1598,572017632325853246),(1599,66463631096967762800802967368812150834),(1600,136905774579814),(1601,1008926177124515936),(1602,9445872507302469804233),(1603,262470492037476332790507159556),(1604,14905446626106859135008),(1605,1153060608398721200),(1606,4503229787095005882048728666259588),(1607,163426221028544491710826299398),(1608,572004986935435337),(1609,12685050031),(1610,8560329705974398263431),(1611,119687567288493311217205314),(1612,1648378493358686257),(1613,8744770122914773704864),(1614,17614096571487847391846150224063021060),(1615,120960574890117),(1616,2150158271677774283444292021501996),(1617,436895898468458528),(1618,3837283095438648746001),(1619,1108016365720846502),(1620,9076870068535266394247),(1623,262463237818372264576912883718),(1624,463904850171043881),(1625,3837386668332997222408),(1626,3837161484502867968005),(1627,122060287959238),(1628,53332488618001),(1629,10805035056),(1631,262474118076930293647676858374),(1633,4685941425713019543593),(1634,9445881521099197178046),(1635,123709488275639),(1636,9408911464061128679632),(1637,73753182904654541010337960),(1640,423386199232012307),(1642,12818284576),(1644,210469755947025351500909035524),(1645,1004372540053184550),(1646,468426593351049284),(1647,1819524075560099884),(1648,14832771169),(1650,51131451932693),(1652,752161617890566214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2192525c5c71495 0x1c2c38b86e101e2 0xd5c1c5835d0776 0x186c14f895a987b) (w 0x1c0c38b8864989f 0x186c62fc54d0ea2 0x270c05e838b06ba 0x14c00389031212)) (q (w 0x3c44e14c6388e6 0x14c1eb80070d9e 0x318c25b8c3d08e6 0x11cc02983d7000e) (w 0x29224e1c439114e 0x1c7438d81a3182a 0x1aa20d1c7190e1e 0x68c17c899316ca))) (q (q (w 0x2adc1268ae50e8e 0xcc0e681c90446 0x270c001833b005a 0x11cc02983d7000e) (w 0x268a0d1c8a70872 0x1c6e1eb836309a6 0x19bc0f181eb14e9 0x1dc30d825102aa)) (q (w 0xda44328755076a 0x1cec05e84390e36 0x1c02986cf01e2 0x1cd439f870d0e5e) (w 0xcf439e86eb0e16 0x12dc388407787ae 0x224c05e8c5f0c36 0x1c2425b8c4e83c7)))) (q (q (q (w 0x1b8436e83bb0ea2 0xe2c1ae81e301e2 0x1c21c807706ae 0x2eaa03bc05307ae) (w 0x201c40481e38d7a 0xed60038bca83d7 0x3d20f5c1eb0ff9 0x1fa438a84b78dbe)) (q (w 0x14c26983b506c6 0x216c47d8b5a876b 0x2e4c42c466f911e 0x271a337c66f03c6) (w 0x221443d86eb8b32 0xed40cb866f109e 0xb401981c9031e 0x229c03b80030676))) (q (q (w 0xd541eb8337099a 0x1de0d1843908e6 0x1b3a0d1c17f038d 0x26441ae8197131a) (w 0xcec1ab8c86876b 0x115c03b84588cdf 0x2eac44a40778872 0x2ad4386c8990d86)) (q (w 0x21f421c8457099a 0x1b8455c407780ee 0xb1e163861a8e23 0x268c37e800301e9) (w 0x133c1eb8007157a 0x115c26b80768e37 0x6c42c240778872 0x134c26d8c868363))))) (q (q (q (q (w 0xa4562472f81b2 0x1c06c89088e7b 0xbc0e647478172 0x14c3a348fb8052) (w 0x1d1e453843908e6 0xfdc397498d80ee 0x2e400382f90d52 0x229c21c847300a6)) (q (w 0x263603b898d156a 0x23ec25bc4b715c9 0x270e48480530172 0x220c3d0815f0b81) (w 0x16f42dd861a8b83 0x4e444c8c88938f 0x292606c86dd0276 0x29d635e84cd1755))) (q (q (w 0x186c39783630ea1 0xbcc14e8769138e 0x4ec09c84390636 0x36436e86e109a6) (w 0x322218dc0530172 0x4e45248a7510fa 0x2e406c86dd0276 0x229c21c847300a6)) (q (w 0x17044504139800e 0x1d1c18d82510272 0x133403b8007131a 0x4e621c8473114e) (w 0x14c484498d84fe 0x29d60038a4988e6 0x2adc17c8ae5026d 0xce41dd4ab9956a)))) (q (q (q (w 0x1b7455c8a74958b 0x263422a80310172 0x10e42398053000e 0x263613f8077114e) (w 0x1c45384391491 0xa8c0998bb49493 0xa5c131827304ea 0x24ca53ac1c702ea)) (q (w 0xce44ad866f0542 0x11cc02986dd0e12 0xa2a55cc8a70872 0x277a5adc17705c2) (w 0xa2414581cd0626 0x3362189c02d0066 0x2e4e0038b6581ba 0x2d6c1eb83130e21))) (q (q (w 0xb845b9431388b2 0x1b5c36e871d15ca 0x14c00389c28e23 0xb024e1cab70172) (w 0x1dc40089c30532 0x10e4239898d0cc6 0x19a41dd498d914e 0x2ed600389089387)) (q (w 0xbf44994bcb80a6 0x5dc36785610cde 0x14c13280f1121e 0x11641eb88a708e6) (w 0x2f7a17ec43908ae 0x1c189893384d2 0x2ad4453847300a6 0x1c4260ac43908ae)))))) (q (q (q (q (q (w 0x1c55b89a50322 0x229c21c847300a6 0x263406a80dd156a 0x14c4c68c151726) (w 0x1c46453843908e6 0x20f2449c0311125 0x157c2ad854f0b52 0x10c42d483a0931b)) (q (w 0xe2c55c4c158952 0xbf255cc43908e6 0x242217ec90f02f2 0x158261ec05301ba) (w 0x157a2b0c26502ee 0x9a41894c4f8baa 0x25c03443138512 0x14d455c8a5c80d3))) (q (q (w 0x2ad400384d708aa 0x2e421c847300a6 0x326252ec747114e 0x1aa41fb874b0eee) (w 0x29bc150819709aa 0xbc47d81c908aa 0x1d1c52e80290062 0x11cc453800700ee)) (q (w 0x29763888ab50872 0x2ae645288a31345 0x19ae33582c30d4d 0x72c66f822d0d51) (w 0x1d2c48c838b153a 0x13542678ab50e86 0xd5c294466b8cd6 0xa1c55c866b07ee)))) (q (q (q (w 0x5e40bb8a4904d2 0x229c2398053000e 0x115c26a84cf08b2 0x115c1898ab50872) (w 0x11cc0298ab5000e 0x1c5b288a70872 0x229c21c847300a6 0x6441fb85de8627)) (q (w 0xbe465889810d52 0xc4c17e8b3d0ef2 0x14c55a800714ba 0x1c44453843908e6) (w 0xc4e5d5882085fb 0x16542f1854f132d 0x1c0bc89088a53 0x732388c0530cd7))) (q (q (w 0x99c5e5802d096e 0x12de02987110512 0x229c21c847308b2 0x19142e3855e8e23) (w 0xd5c1ae874c9493 0x1d343a588888e9b 0x24cc388488986ae 0x1c44386887c8e23)) (q (w 0x10e403b8457099a 0x16a42ad470d85fa 0xe2c44947118b8e 0x2e461e489386ba) (w 0xc7a499c473000e 0x2e45da4a5d85ba 0x1c363a3870c953b 0xf5c33787550a65))))) (q (q (q (q (w 0x9944e3845708b2 0x1c72299c35d0872 0x1b3a3a3c1c70322 0x2ae622b845907ae) (w 0x157a5b2c197127d 0x243a5e5c6450d16 0x2ae261ec0dd02f2 0x30f436e84390a66)) (q (w 0xb6c572874698bf 0x1d1e132828505c2 0x317a562cac508a9 0x3cc078800701b6) (w 0x5cc54d898a98c7 0x171c4c68bcb0c52 0x263605286451472 0xa7c22a89c70e5d))) (q (q (w 0x2a6e0e681c70716 0x4ac37281550285 0x1b3c1d683b1117e 0x1bfc21c831b08aa) (w 0x1c07980f10dae 0x31c6150831c8dff 0x1cbc22a838b12b6 0x2a6c0bf820b03ce)) (q (w 0x79e00386dd0e12 0x186c572866d0cdd 0xce44ad829f138e 0x1c2409c84550716) (w 0x1b741ae875503ce 0x318c03b8357000e 0x229c07880f308e6 0x1bfa0f3c4390e1a)))) (q (q (q (w 0x271c38e83d90416 0xbdc17986cf038e 0x4dc22a82a1053a 0x3c436b84390636) (w 0x10e4239800701e6 0xeb4367429d914e 0x1b9409c88bf08aa 0x3cc078800704a2)) (q (w 0x318c03b81e7053a 0x1c34453843908e6 0x318c03b80d905fa 0x10e438688a708e6) (w 0xb6c4e388888273 0x14d426786d50502 0xe2c1c38339039a 0x10e42398053000e))) (q (q (w 0x2264053889483cf 0xa7659e8abd0503 0x79c22a8459099a 0xd5c4538053000e) (w 0x1b520f3c43908e6 0x1c1c3853b0632 0xa7422c431b80a6 0x1c21c84cd0636)) (q (w 0x115214ec35700a6 0xa7621c829d0f76 0x9a444482c7050d 0xb1e21c874d0cde) (w 0x229c239829d03cd 0x153463f41e78872 0x1cd439c82db062a 0xfdc19e82870a76))))))) (q (q (q (q (q (q (w 0xc13488a507de 0x11cc02984b70e36 0x135426788a70872 0x3c462f429d88a6) (w 0xa0414e431b80a6 0x11cc45380070636 0x114c26681e70872 0x1b3c4c88cb4853b)) (q (w 0x72c1418c708637 0x56c48486e50e8e 0x37436e86d70fb6 0x11cc02980070172) (w 0x2422141c8a70872 0x1c14189c704ca 0x2e421c847300a6 0x2422141c0dd114e))) (q (q (w 0xb6c18b8285108a 0x1b5c57287db04ce 0x1c05c80dd0dba 0xa0421c847300a6) (w 0x13340f388a70506 0xa0621c829d08b2 0x37436783d30a69 0xa0422b84550172)) (q (w 0x10e42398053000e 0xbf409c81e7114e 0x2024053880683cf 0xa0e26b81388503) (w 0xa7602980311539 0x22fc29b81570dc9 0x1c36783ad07a6 0xc4029829d0f76)))) (q (q (q (w 0x229c05c845508e6 0x79c03b81390872 0x133405340778506 0x21642078ca48273) (w 0x2f1411785450f42 0x220c0af81e78d86 0x133427a84710272 0xa761338ae48507)) (q (w 0x2164163c35f058d 0x4e444a8883182a 0x1c141847706aa 0xcdc22b83d70972) (w 0xa22141c43908b2 0x40bc831b053a 0x5e616389a30006 0xa0e21c89ab0505))) (q (q (w 0xb1e16c89b7147d 0xbf62e387910d92 0xb1e2e382c71229 0x1a54144862f0561) (w 0x1b5407a82d904d2 0x191419b84cd000e 0x12c1cb833c8563 0xf5c23882b10002)) (q (w 0xac40bc84768563 0x325c3a586f70e6e 0xbf444284fb0a5a 0xa0c44c88a10b8e) (w 0x12e426683d7066e 0x1c21c845708b2 0xce41af866e82f3 0x260c165891a8507))))) (q (q (q (q (w 0x5b410b862914b6 0x19142d487110aae 0x2943388a390b8e 0xc6e2548b808563) (w 0x5e603b80db02f1 0x7221ecc04f1005 0xf6423b80510096 0x2f7c14e831c87b3)) (q (w 0x12de3a58cdf05c6 0x12dc43e82fd1129 0x2d6c266833707ae 0x140c06d845708b2) (w 0x5e403b84fd0a02 0x1ba20bcc439000e 0x1b41cb42fd807a 0x2fe07880be896f))) (q (q (w 0x186c1fc85750ea9 0x1d9429983bb0322 0x2ae43708561000a 0x4d405f80110dba) (w 0x2e644e38c3d05be 0xf5c13282870972 0x5dc21c845708b2 0x3c423b4005921e)) (q (w 0x1c06d80048023 0xb7e322855c800b 0x160bc800500ed 0x329a0bcc5e31989) (w 0x14ce32b854f0bc6 0x14de1af806d0729 0x11dc523838b10c9 0xcf437080bd0a9b)))) (q (q (q (w 0x141443984768ac3 0x1cac3ae86f501ea 0x1c3a587150fd2 0x14bc18f466d8392) (w 0x9bc16482c50cda 0x15840018033005a 0xeec38487150e6a 0x12e4003874b0e3e)) (q (w 0x10e422b845907ae 0xb438987e884df 0x3d448486f90066 0xfe423b856f017a) (w 0x185c003826f07ea 0x206a137c43908b2 0xfc425b42c58e12 0x1cec3a5833d07ea))) (q (q (w 0x2400083d9058a 0x116425c83d704de 0x9be003843908ae 0x1da082c1050f09) (w 0x2062137c00504de 0x9bc0028801056a 0xb1615a882084df 0x1b2444242c99756)) (q (w 0xb2616484b78d76 0x158626689eb1882 0x324c33a816d133d 0x1914349868d147e) (w 0x2c2a336c0a5118e 0x15140c5842d0846 0x2e440af8a3f0ce6 0xcdc26682b50b8e)))))) (q (q (q (q (q (w 0x13343368b31014a 0x1b243fe466f866e 0x9440aa817a8dcb 0x1b8405b866e82f7) (w 0x19be00383d70776 0x2b942b68cdf159d 0x7340e48477049a 0xcc01680f50fd2)) (q (w 0x2cc207ac7150006 0x19bc37286e98d92 0x1bd407a800509ea 0x140c21c874b0e56) (w 0x31041eb800700ee 0x9bc4e380050ac2 0x115c22c80770972 0x1cec38440f58872))) (q (q (w 0x1441cb895b067a 0xfd41f884770096 0x14423b45618002 0x1c241af806d12b6) (w 0x42b0874b1346 0x12e41eb80f50cdf 0x10e44e3845708b2 0x9bc0028077000e)) (q (w 0x13340f540f59406 0x28ea137c4cd0592 0x7ac26f84e70d3a 0x2943fe88090d7a) (w 0x1c2438a854c8df3 0xac4407454d8172 0x11da158c6bb056a 0x1c21c89091126)))) (q (q (q (w 0x5cc61346ff8062 0xf640ba8bcb0c52 0xac45758a390dfe 0xcdc21c86710d76) (w 0x31044f582c901a6 0x11544f582c5014a 0x310427a843904de 0x1d2c2a686fe84df)) (q (w 0x10e401883390cde 0x29143c642b1800e 0x13342a28bc7081e 0xc6c3fb82b108aa) (w 0x200427a84390dca 0x140c28087fd02be 0xac44d142c584de 0x155a164c031000e))) (q (q (w 0xc6c40743d98c5e 0x206440a82b102be 0x140c28084f5056a 0x153636488148563) (w 0x1cba158c6e90561 0x14dc40746ff81a6 0x20540af831b0dfe 0x13d400382b51032)) (q (w 0xac4374843908aa 0x3104162826f0a06 0x9be07a800500ee 0x13d440483b30fe1) (w 0xf4c4cd42b189fa 0x114c15a88190592 0x1152162c4f709f6 0x10e416282c989ae))))) (q (q (q (q (w 0x3d41378c410562 0x1e3207ac00500ee 0x140c3a5817b178e 0x133427a815f03d6) (w 0xf5c25c88010ffa 0x5ee21c845708b2 0x5ea0f5c5d91449 0x16542ab417b800e)) (q (w 0xac62a785c704df 0x192405382c5911e 0xfd41fc8a250dd3 0x311c0f1887c8e1b) (w 0x29aa0f1c70d1892 0x1e74572471381e2 0xcc01681cd049a 0x1d2c1dd87770dc2))) (q (q (w 0x2a7c397c5030cde 0x78c17c89930e26 0x1a7c38941e3866e 0xb40e4469f84da) (w 0x1ce662686e10066 0x133425c81e302f5 0x10e422b845907ae 0xfd40f3417b800e)) (q (w 0x225427a88a1188e 0x1cba0f1c88302be 0x1ce40cb87550d3e 0x78c281874b0776) (w 0xf5c0bd88950cde 0x115c22c84b9099a 0x256a0bdc0070872 0x1a7e0ca81e7809e)))) (q (q (q (w 0x3cc0ca81e708ed 0x6320f3c7050da6 0x198c16047058baa 0xda2397c0f50532) (w 0x1a7c39c873f032e 0x11ec19e870b0e6a 0x263223dc3b10772 0x9ac57281cd02ea)) (q (w 0x1b8436e87510c36 0x19c40188337000e 0xd7c05380d30d7a 0x1a7e1c58439148e) (w 0x1aec39dcaeb0cf1 0xb1434f87bf10f6 0x10e4238847b148e 0xcdc32484f5000e))) (q (q (w 0x29425d83b90062 0x185c4c786b2858b 0x65c51285730bb2 0x5cc5948a5e8d3f) (w 0x80c345855f0c52 0x71c0ba817f052e 0x98c135829f15ca 0x1a7c3a880a70c36)) (q (w 0xcdc32480cf0d7a 0x1b4438186dd0dc2 0x19c401880070172 0x1aec34f468b814a) (w 0x2b944b9855e8e7f 0x153c135829f0ba6 0x29c43d861b09d6 0x1144345873f0ea2)))))))) (q (q (q (q (q (q (q (w 0xcdc324807709ea 0x2e400286dd0dc2 0x1c21c847701e6 0x2644c5468b8062) (w 0xbc4126814f14ea 0x1cc1518b650f46 0x65c2b9895b0c2e 0x2943e98649019e)) (q (w 0x29d40ba8bca8e7f 0x9ac14f8ae5038e 0x1d44374854f0c36 0x22140af873f111e) (w 0x1b7436787030d16 0x2e407986e10da2 0x12ec162847701de 0x10e41dc83b10962))) (q (q (w 0x1403b84f5000e 0xc419b8649019e 0x311c19c8368858b 0x313423b89c7032e) (w 0x1d1400480f10176 0x14143ae875f03ce 0x1dc0038439058a 0x1e0a162c031000a)) (q (w 0x6401183cf0e76 0x1af427384df003e 0x57409343b1814a 0x2a321dcc4af0f32) (w 0xee427384df0762 0xe1446a806b00e6 0x289407780b90d9e 0xfe42b0870d08ee)))) (q (q (q (w 0xb141f683ad07ea 0x114433183370062 0x13d4003843908de 0x1407a817b019e) (w 0x3122162c72f00ee 0x13341fa80a709b6 0x3640f343b18966 0x2e425985050eba)) (q (w 0x1c22a83b108ee 0x216a1dcc17b0872 0xe44053888515ba 0x13341d883b907e2) (w 0x3d421c82c508aa 0x1b82162c077000a 0x1c4c44d82a9032a 0x16f435243b185f2))) (q (q (w 0x9241268c990f8e 0x3cc36b86dd026e 0xc40f3876f0762 0x1c4c28180070872) (w 0x33921d8c99305f2 0xbe41d884550276 0x14ca09dc17b0872 0x1c0c4ad83b1831e)) (q (w 0x11ec1af838b0da2 0x10e40f3875d0a0a 0xec462643b99142 0x269a1d8c8a10772) (w 0xd945238c4d08f6 0x11c41d8888d032e 0x16542ae43658872 0xa7c57281c702ea))))) (q (q (q (q (w 0x1d442a7861b04d6 0x201c3268895111a 0xa7c361869e853f 0x1b743ae85050976) (w 0x2e407981e70dc2 0x1c21c836508ee 0xb14450888309ea 0x5ec01883370276)) (q (w 0xd9603b800501ea 0x178c14f86670d59 0x1b8436e86570d86 0x11dc51280b9111a) (w 0xeb41fa83f90ac2 0x10e419b803106ca 0x220c0bd84f5000e 0x3d409d82c51142))) (q (q (w 0x21620bdc077000a 0x1704361822f148a 0x133425981e307aa 0x22840af817b08aa) (w 0x10e409d82c51106 0x1dc00280f5000e 0x5ee2a7826e8277 0x78e3ff88c70c8a)) (q (w 0x2512100c0a50401 0x29433c422f814a 0xa7e052892884df 0x262a162c0a50609) (w 0x29452f4305814a 0x66052801886cb 0x8a00fc0a5003d 0x2945794023814a)))) (q (q (q (w 0xec605287b0875b 0x2b7a1dcc0a515b1 0x29410f43d5814a 0xfa605283e8843f) (w 0x2d42238c0a51791 0x294630447b814a 0x12ee0528b08895f 0x4ea052c0a51399)) (q (w 0xed451245058376 0x15ac1dd43b58b72 0xc400386e102b2 0x14f418b80c28ac3) (w 0x11dc15483d30672 0x158407981950cde 0x1421c81e70e82 0x13dc27d80f5000e))) (q (q (w 0x114c28281bb00ee 0x1d9c30d40c38062 0xce44444195865a 0xbcc0ca874106d2) (w 0x3c405d871308ee 0x1c21c80c30012 0x13dc27e84fb01ea 0x2ee0dd80770a0a)) (q (w 0x22644438657154d 0xc8414d861a8187 0x6565498ae50ed2 0x30c21c80bb0591) (w 0x1dc27a850509fa 0x65439c40bb8376 0x1d2c33787551912 0x116429784d5157a)))))) (q (q (q (q (q (w 0x10e406180bb08ae 0x3d427a8007000a 0x1dc27b84fd09f6 0x1b3a05dc5050376) (w 0x14f44ad83d3071e 0x135c0ac870308aa 0x30e003873d0da2 0x135439c83b50775)) (q (w 0x28cc061845708b2 0x13dc05d8197189a 0x10e407a850509f6 0x6ec003800500ee) (w 0x30e07d81048177 0x1ff207ac0f90ef5 0x643c340fb9662 0x65617b8720820b))) (q (q (w 0xf4c069866f0ac1 0x135c29e845708aa 0x1c002843902b2 0x1dc27b84fb112a) (w 0x1605d81bb0276 0x1e0203bc6ff08b1 0x1dea05dc0190046 0x7c3c1413b8046)) (q (w 0xc6a0f3c0190046 0xd5423b429b8d92 0xc6e1328b988593 0x16d40a2432d967a) (w 0x7c08243b58112 0x172c2ad41058046 0x2022282c5ab0302 0x8c3b6456b81b6)))) (q (q (q (w 0x2ca41b245c18032 0x19e61878ba48cdf 0xc3c100468b860a 0x27c5b0814e8da3) (w 0x10e4196409f81fe 0x1ba652389a2865b 0x29b2386caaf15a9 0xaec3f6472f8b36)) (q (w 0x7c09d4739800a 0x12a40b4413b8032 0x323c102831c82d3 0xb84390473b850a) (w 0x36c403473f85b6 0x10e439c84570e8b 0x12a4044883a8e73 0x1d362f583048e8f))) (q (q (w 0x1d562d585c70ab5 0x268c1afc35f08ed 0x14f42b083d301e6 0x143eb815901a6) (w 0xc427b84fb000e 0xaec45e843908aa 0xed625483b48ebb 0x2e9a3afc0051249)) (q (w 0x1a2c51c4765861e 0x1f8c33886bd0ecf 0x13d400287a70fde 0xad439c875d0576) (w 0x195c1878c528ebb 0x1e7644b87f08ed3 0xf4c0f180f30dd1 0x564069853d0ac2))))) (q (q (q (q (w 0x225c01883370872 0x1ce427d84f70f3a 0x1d7422b8455006e 0x16ac2ab45618872) (w 0x191437c88c70c52 0xd7e079835e8dd3 0x1ce400286e90fa9 0x10e43ae8455066e)) (q (w 0x10e422b80db0ac2 0x36c14c89248ac3 0x15862b08005117a 0x2b6a374c9a91011) (w 0x1f8a345c6bb0d16 0xc1237cc0050576 0x1a2c3f647398eca 0x13d400282bb0f4e))) (q (q (w 0x1cba345c561099a 0x1ff2397c64d0306 0x1d76345856109ae 0x136e26d84b3188d) (w 0x136c66e83370cd9 0x12a43fb852b0fe6 0x201c35e815f0a86 0x1d742b084cd09ea)) (q (w 0x96c10044db8d16 0x16d40f0866d84ae 0x1d7626b85608d17 0x1f8c3cec2b71029) (w 0x136c5f0875d000a 0x1ec6381817c8ebb 0x143f681b50fad 0x207c35e8312836b)))) (q (q (q (w 0x158426681b5056e 0x2fc63c41b58eba 0x1164019813505ce 0xdc06d890f050e) (w 0x6d414c831b04ca 0x1584002843909b6 0xc241818200817f 0x6d6597888e826b)) (q (w 0x1fbc173c2b71041 0x136e05f8313800a 0x158600282bb0fdd 0x2f84404475d817e) (w 0x2fe05f84db0eba 0x2ae226dc4050d59 0x8e4182475d8066 0x3214347860d0f77))) (q (q (w 0x1f1e32485cd0856 0xc41e983870d9d 0x22f429a84550172 0x10e42398053000e) (w 0x7fc5ff47db914e 0x135c3ed41ff8dd6 0x149c64146eb817e 0xc145fb47db8a3e)) (q (w 0x1af428c815f0eca 0xaec3d387ed0c92 0x1437c88a701de 0x11ca37cc0bf0dd6) (w 0x17542af854f107a 0x115419b81810c8a 0x201c00287d50872 0x5a441e865706ca))))))) (q (q (q (q (q (q (w 0x14640af80cf0eca 0x229c077845708e6 0x1eac3fe88070d7a 0x1421c86f90faa) (w 0x1da3b2c0bf0dd6 0x134c21c83570506 0x1bac37c89ea80ef 0x12a403b87f686af)) (q (w 0x14640af854308e6 0x229c1ab80f101e6 0x1be43fe88070d7a 0x10e40038765099a) (w 0x2ae203bc6eb017e 0xa221abc0330506 0x1da375c4590eba 0xd5c14546f981b6))) (q (q (w 0x2f7c17184d304d2 0x116422b8053000e 0x7c2e043578872 0x2ee00f80ba8b83) (w 0x11ca3aec2b7101d 0x1be405f88a706ae 0x6d203bc0770872 0x15820dac35506ba)) (q (w 0x1dc2b5835780ee 0xc4e03b83128ac3 0xc4c13280f10dd5 0x10e42398053108e) (w 0x1dc1ab8809114e 0x2282189c561017e 0x153c487817505be 0x6d444788210b36)))) (q (q (q (w 0x116419b831306ba 0xd5c40484730ac2 0x10e405f80770fde 0x8a40d04077800a) (w 0x80205fcc4d0e26 0x1b8456241a5834a 0x6d606c80d30dfe 0x8a60d0871715c1)) (q (w 0xaa42b6822d00aa 0x140c21c84771166 0xb7e002807705f2 0x327214dc15f0535) (w 0x6d422c43138676 0xa6c3ee83578626 0x13d43ec84390fda 0x13f43f185030a02))) (q (q (w 0xb7c079800500ee 0x1dc49282f90e26 0x8b4114429b800a 0x1aa44be83f70ada) (w 0x11cc029800505f2 0x8a603b88a70872 0xa6e002829b124a 0xbe4389843906ad)) (q (w 0xa6a1abc0f300ee 0x1d443d4429b8576 0x33c2188a8e8ac3 0x1fdc254815f02d2) (w 0xb7c3fe80ef06ae 0x13d427e85010a06 0x1fcc3ea875f0452 0x1dc00284390536))))) (q (q (q (q (w 0x151214dcbad0453 0xe5a16fc6c90846 0x4fc0258155083a 0xa0c095820d08ee) (w 0x9a4133817d0626 0x10e41718bdf0516 0x114c27e8229000a 0x1cb4380872b0eb2)) (q (w 0x14041eb83bb0e16 0xcec19380770a06 0xa2c019833c827f 0x114c114813f05c6) (w 0x140c1eb871f0e6a 0x26a419380770a02 0x1de11484390536 0x4fe19382e30da9))) (q (q (w 0x16ac2e3864507b1 0x14c09f420d9722 0x1dc453843908e6 0x229a09fc29b0452) (w 0x10e422b80771266 0x1f8a03bc229027e 0x2f84114413f9356 0x1b842b0407780ee)) (q (w 0x2002114c33b0626 0x1dc00287e70576 0x994002892a84d3 0x16ec21c85bd0c36) (w 0x2772002c07704d2 0x179c2c040778302 0xa0e0ad89b084d3 0xb7a14dc5170f6d)))) (q (q (q (w 0x147c3db43578a2e 0x158628c85c288a7 0x15620dac5010369 0x22f22e1c5c70b56) (w 0x3e43c0461b899a 0x5ae0b585588dab 0x1be635285d90b01 0x1b72030c06500c1)) (q (w 0x6141a9404d809a 0xd8c28184728dff 0x17bc32b8c0286c7 0x17241a1855a8e17) (w 0x114e29384528e3f 0x1d7e1f384bd09d5 0x19d410080a504d1 0x139c08247658c5e))) (q (q (w 0x3fc07a47a989be 0x1fa62ec858281eb 0x16c40c2834b0ab5 0x206e019893a9007) (w 0x1b5241dcbe1103d 0x16fc29a40ff81fe 0xc2618482b28b7f 0x220a36ac42d0a91)) (q (w 0xd543f44845940e 0x21961db881c8fd3 0xc439c4d51345 0x1bae375845908ae) (w 0x1eda000c00110e5 0x1eda439c4df09ce 0x28a42a18b4909be 0x1622444c85711a2)))))) (q (q (q (q (q (w 0x2344514489386fe 0x1eda44dc88110ae 0x652452cb490a1a 0x57c444419585e6) (w 0x18bc2e148899102 0x222a45fc6450fa2 0x226c45248d59146 0x57c42b88d11112)) (q (w 0x1ad415948899102 0x9dc13482009137 0x197c09a82b30c6e 0x108c21684ba914b) (w 0x22fc412820d0ce6 0x2f8440a48258fa2 0x24262558546917f 0x2ea48dc2e3136d))) (q (q (w 0x24ea494c4df09ce 0x5b42e1492b866e 0xf3607983cc9267 0x29824a2c4191489) (w 0x256e33886af0812 0xd7433881eb0d5d 0xc4e193831292e7 0xc3c1828ad706c9)) (q (w 0x864058498b94c2 0x2ffc2e782c4931b 0x264610b818c931f 0x1eda4cfc5e50c05) (w 0x1c142ae49a3897a 0x1572382c6450aae 0x16124d3c34b0316 0x2cf43a4406380c6)))) (q (q (q (w 0x16fe21c84570b7e 0x5cc4dbc645185d 0x28124e3c58b02da 0x16024e6c92f066e) (w 0x1d7c47f45f18be2 0x277606d89d28ebf 0x28e4266862f1311 0x27ae32285c7122a)) (q (w 0x280e4408a071009 0x281626686851311 0x292a514c5d311fd 0x7c3b94a338862) (w 0xb1a3b9c0230032 0x145c5f14a3b899a 0x80405285f0948b 0xd0c4ca40a58cae))) (q (q (w 0x178c2f28a8c8be3 0x291e1838200932b 0x292e2e782110c09 0x2f3a509c2591425) (w 0x233c3324a5f8bca 0x17a44d186b0919f 0x173c2e683e9058a 0x19c43e588ff0d22)) (q (w 0x1832348c65b0d76 0x332c2ac839f041e 0xe7e2d3854f16da 0x30b24d1c6711849) (w 0x153c5b68c09073e 0x85c2ac439f8b4e 0x18a451c8a6b9996 0x1b142e386450c4e))))) (q (q (q (q (w 0x26ac4674a6d8b4e 0x19143628a6d0872 0x29b4332890d0b4e 0x233e32286c50b4e) (w 0x171c32284391345 0x268e5d0889e921b 0x1a74439490d921a 0x156253acbab0cb6)) (q (w 0x305a107cccb041e 0x844204826111a2 0x18bc2a78a390be6 0x180c11c8a75041e) (w 0x19144408a330862 0x234642b85a90b8e 0x243253ac1010565 0x233c40288d101b6))) (q (q (w 0x23445f0881c91a3 0x1fa2468c8cf100a 0x268c44047e9831e 0x233c46886c90d76) (w 0x1b4618386d0919f 0x1b642ac83e317a9 0x1b1431e8a390c5e 0x22f2468c5a70b8e)) (q (w 0x161c26688bd81b6 0xbb40f58a4a921b 0x30cc40489730596 0xae43f884ab0ffa) (w 0x24343ff883d0b22 0x29b41cf866511a2 0x11442e385a70b0e 0x1b1431e88cf070a)))) (q (q (q (w 0x1994255813e873f 0xe7c3ea85a714da 0x4fe21c863d0d8a 0x13344d4439f9406) (w 0x20f63648439122a 0x28fa467c59516d5 0x19d417682171256 0x1b242e3861b1722)) (q (w 0x201406d883d05b2 0xc8a09fc13f073e 0x1b7439f439f82b2 0xfb411089188c37) (w 0x115c0008458907b 0x147c2e040018dd6 0x234617c8cb08dd7 0x32c2486c613157d))) (q (q (w 0x99c48c492b85e2 0x18f42558c1892e7 0x2a3e16582ec9407 0xc22549c2b91029) (w 0xd4c38241ad835a 0x2a6e1788a008613 0x22d2501c6c71405 0x1b1c2a4890909ce)) (q (w 0x6b2484c15f0956 0x91444941ad8cbe 0x2a0204ec0a1013a 0x146c6254893807e) (w 0xc9624783249503 0x1c7a07fc10101fd 0x1af434e471f8b52 0x2a763648c068d3b))))))))) (q (q (q (q (q (q (q (q (w 0x24ca2e1c6450b85 0x19344d3493382e6 0x28ce3648a32934f 0x297a54fc65f15d1) (w 0xcac4c24a5f8b3e 0xec629283b08657 0x32ca367c3270d9d 0xca43a149858b1e)) (q (w 0x27e00d809e8653 0x30da04ec23d0139 0x2405f47438336 0x2fe55a89c88013) (w 0x24ca114c3270451 0xf1c04f43278c8a 0x24ce15e813e813f 0x28e24e4c3070771))) (q (q (w 0x2d22553c5c705aa 0xfec2bf4ab982be 0x2b1615f8932957f 0x24a634e8929014d) (w 0x2b3e31386330565 0x4fa14dc50d0535 0x2eec4024ad5856e 0x2b565628ad5103a)) (q (w 0x133419b83d90d29 0x23b62d488ec87b3 0x268e4408ac51345 0x18bc5fa4ad9958a) (w 0xc144718a390402 0x171c2d486030472 0x2b143e584311466 0x2b7656c86c915aa)))) (q (q (q (w 0x2b1456a82b51039 0x1dc63b885de95bf 0xf8c30185e70609 0x155c0c58353085a) (w 0x19242ca854f119e 0xc4a1f1c5c70d92 0x3c422c845709a6 0xd741e6836308ee)) (q (w 0x10e422883e31116 0x2b7c56a87cb1122 0x2b6456e8857113e 0x1d341f440f1958a) (w 0x1aec32487cb0d22 0x18a4553469195d6 0x2bac32484530cde 0x19c43e585a90f8e))) (q (q (w 0x215c56a80f10d76 0x27245ff466f958a 0x1d3635d867115f2 0x3c43e5843911aa) (w 0x1d9a46acac515aa 0x1f2c33788d509ea 0x2b5407886bb0ce2 0x1eec30140f1958a)) (q (w 0x1d9e0ac8c0a8cdf 0x268a3ddca6d0cc9 0x19244c548d59266 0x14ca4c5c6b90ca2) (w 0x1aca4d1cbff0476 0x8dc5818a6d897a 0x1644302860310ae 0x29b2553c5eb0b16))))) (q (q (q (q (w 0x1f1c30284eb046e 0x17ac5c885c70b52 0x1aec3388a39060a 0x1acc27a8a208f8f) (w 0x2a9c3e38857061e 0x17ac4d1888b032e 0x28e45c8881d060a 0x114435d86910b8e)) (q (w 0x24cc3f587cb0ce2 0x2d02187c8d5027e 0x1a462a785970bde 0x28aa46ac0db0ffd) (w 0x268e27388730536 0x15242a1842d0535 0x1ce214dc15f1346 0x57c28c88ff0236))) (q (q (w 0xf340da88a28e73 0x227c15a881d06c6 0xf8c14d888b0e72 0x10e4228813f0b8e) (w 0x1f2c41f889101e2 0x14ac44483850c8a 0x2ed209fc933061e 0x6d6508857500a2)) (q (w 0x3c607880db1009 0x4fe18786c9027d 0x239a14dc6c51831 0x13ca187c63d0ca2) (w 0x2b14078436382b6 0x4fc0dd88de81e3 0xf6422b40f181e2 0x142c58439125e)))) (q (q (q (w 0x163c43d413f81e2 0x163c44743cd8fc6 0x188434743d98fde 0xaac2e78a4b0b02) (w 0x1aec5ff85e3058a 0x2742155c65f0ce2 0x1a8c3548b93062a 0x14c1f783f70a76)) (q (w 0x10e427e847512da 0x1354267832887c7 0x10e423a80530b7e 0x10e427e896d07c6) (w 0x25f43f486a88653 0x24ba279c4fd12da 0x162c2ab83370ad6 0x171c2a780f1000a))) (q (q (w 0xfdc05f456b8c8a 0x10e427e896d10aa 0x1ff22dfc6950cce 0x133436485bf01b6) (w 0x15ac497845513d6 0xaac6658203042e 0x158c4e38439056a 0x153c2ab8337119e)) (q (w 0x142c585c70c8a 0xf6c1a9456b81e2 0x26e4303839b8736 0x179c134857f035e) (w 0x25bc31386750402 0x15ac1608bf5051e 0x233c2ab8337008a 0x198c21c84510a9e)))))) (q (q (q (q (q (w 0x3c400289c70b16 0x115a2b5c5c70c8a 0x29c266843911aa 0x163c4d489248b7f) (w 0x10e405384cd0b7e 0xa6407880050ad6 0x30c44c345bf856a 0x10c4254860311aa)) (q (w 0x221c19483cd0d92 0x1c2c5846f0ffe 0x3c40028b63070a 0x184c5c980008653) (w 0x14c2b28c5b0d46 0x13f44b683e3114e 0x30c2000c0050872 0x12a4301898701b6))) (q (q (w 0x43f186c90862 0xca42c787e7124a 0xa6415a85bf07b2 0x171c003858b08de) (w 0x142b58b63070a 0x17ac301400181e2 0x1f1c51c8431060a 0xca62e386710d76)) (q (w 0x10c4519866f13d5 0xf645d083cd0d92 0x2d8c00082c10652 0x10e422885c70ad6) (w 0x144e3858b0cc6 0xb8c4e6400181e2 0x1596002858b01b6 0x2c122b5c6451409)))) (q (q (q (w 0xbe427945bf883e 0x233c10b8cca8cdf 0xddc198468f8a9e 0x19b44da80a48e73) (w 0x2f0c18389970a3e 0x19c435d8bff0bc6 0x3bc1aa89e48f8f 0x162c0d488a5101a)) (q (w 0x4c426547e9800a 0x1fc433787fc901b 0x153c32285649113 0x1fa4444456581e2) (w 0x10e43e385651012 0x42a78077064e 0x159607880050b16 0xd4c25d8431133d))) (q (q (w 0x1b2441284df09ce 0x233c2ab81850aca 0x142c584510a9e 0x171c322800101e2) (w 0x1f1e15b80008acb 0x1fa63e38a07117d 0xc8c12389bf0c19 0x133416c81591113)) (q (w 0xa043fe86bb11fe 0x142c587e91012 0x1fa62e3864501e2 0x115c22c83890e35) (w 0x2ad423a80531726 0x10e427e896d07c6 0x1d521c4c0f1000a 0xb6419b828b02ea))))) (q (q (q (q (w 0x421c813f08b2 0x31b209fc5c70c8a 0x26943548567045a 0xe244bc805305f2) (w 0x1421c84fd12da 0x3c45f880010376 0x66c30d873a8713 0xbe44d282650636)) (q (w 0xe2443d887d102a 0x4fc06a80dd0f8e 0x40dd843917e2 0x1ff218dc7e90aca) (w 0xc6e18d87e91742 0x1d1a09fc0db027d 0x180c41287a9080a 0x1ffc2c687f70862))) (q (q (w 0x159418d86c9027e 0x3c4002858b0b8e 0xaec00040f18002 0x29fc100400181e2) (w 0xcd2078c649060a 0x4fe00f80230032 0x2dd218dc4a30cc9 0x1b6438286850082)) (q (w 0xc6e1a389650636 0x12743828041169d 0x153c2cc834712ca 0x171c34787908713) (w 0x10942a043e38b2a 0x138427485c088eb 0x27b402084648acb 0x20b445d456786a2)))) (q (q (q (w 0x14ea30dc6470ce2 0x924573471b9576 0x1f1e04d814e8eab 0x139c41147e98a2e) (w 0x16644b2482589be 0xd342af482d8a9e 0x1eda45dc6470ba6 0x80245fc4e109d2)) (q (w 0x197c3e44237846e 0x273c2c047c98352 0x1a543178667159e 0x229632f88a50b9e) (w 0x23562a7818513d9 0x237e16e82e50e41 0xc8a473c267050d 0x24ce170828b040a))) (q (q (w 0x13f445485a10cdd 0x22a4279466f85f2 0x15423c44f389fa 0x1be24b7c0f3054e) (w 0x1be6313862f0cce 0xcba4c3c161178d 0xd341e7801f0046 0xf4c1ca499f86a2)) (q (w 0x26a617c84f29347 0x4124dac445133d 0x18d42f849b989d2 0x26e627089b8939b) (w 0x6824e7c2cd05d9 0x4dc14289ad037a 0x1c369870f05c6 0x4de4d282f904ca))))))) (q (q (q (q (q (q (w 0x2aca0d0c44119a1 0x6f6633853b14e2 0x2462387c6190509 0x12844fb49d189b2) (w 0x281606886dc93d7 0x281e07180e70f09 0x7a536cbbb0f01 0x2ea1edc3db07fe)) (q (w 0x152412a88b1085a 0x57c36484a109ca 0xccc197800e94ff 0x64011800f879e) (w 0x954458842d003e 0x1b2425084e50a92 0x2b92559c15f154f 0x63c0e3873d140a))) (q (q (w 0x1a3c3df887d114a 0xa2c142853704ce 0x16542ab8175066e 0xb8c2a785c7119e) (w 0x23942c98647000e 0x40415b87e30002 0x1cf422e82b08e7b 0x18c454842b18c8e)) (q (w 0x1a3c0ba86950516 0xb8c2e38595119e 0x2afc303473d8c8e 0x153c2e38595041e) (w 0x13842748c830bca 0x191c15b82b10e7a 0x1c8c57042b18cbe 0xa1401781368e7b)))) (q (q (q (w 0x3cc171826513a6 0x4de17c83b70e26 0x220415888150ac6 0x34406b86dc8563) (w 0x2acc1588884914b 0xac455987fc8563 0x191c253829a8563 0x28cc1a942b18562)) (q (w 0x155c10784e7008a 0x153c2ca83e3119e 0x217c15b88c90c8a 0x21aa502c0010562) (w 0x20440008563026e 0x415887f9140a 0x2296452873e826f 0xe9a502c645119d))) (q (q (w 0x169c5954a918b32 0x16a45bd894e957f 0x2b1632385c7068e 0x191c270844508c5) (w 0x171c2ca868e95ab 0x2b7630a847295b3 0x2b7e3d184270c11 0x1822230c4610abd)) (q (w 0xff4570c5cf0422 0x834339899e95cf 0x19cc5c8420d9722 0x24ae495887a95d3) (w 0x191c23580cf058d 0xb7c2048608858f 0x2b9c4c142df8846 0xfa62f4865b07d2))))) (q (q (q (q (w 0x2a9a573c50b1785 0xe5403987a302c6 0x216c1ae82c7066e 0x29c40487ef111e) (w 0x27ec32383e316c6 0xf8e2728b910c62 0x1e62579c5270cf1 0x9443048af9884e)) (q (w 0x18c45d74b05848e 0x320a584c4e51722 0x834585c4e109d2 0x19b453d82009653) (w 0x171c317867500ee 0x2e441068a7b8b56 0x2a1a106c4e5064e 0x2ebc4e74327894a))) (q (q (w 0x13944838445173a 0x2ebc54749cf8c8e 0x14fc1ff8ba9115e 0xb52543c5150942) (w 0x2e4448a85870c5e 0xcca16ac5a70b8e 0x14543854b2b879e 0x3c661d80f08e17)) (q (w 0x291a597c2150589 0x22a2523cbfb15e6 0x288445688a30542 0x2d0612c867e967b) (w 0x8b45994b4983e2 0x1aa44be81bd1146 0xbe40ac80f31152 0x1f9c3f789fd12f2)))) (q (q (q (w 0x237c64441bd88de 0x105426c853c92f3 0xbdc12483209667 0x228c05f497992f2) (w 0x297205fc43f0cd2 0x26c33f4a5d85ea 0x2fec57989c896a3 0x1dc41b449c98ce2)) (q (w 0x25b42b6822d07ee 0x22a435489df0546 0x13f44a482f901e6 0x2c410e867e86d3) (w 0x2a3c166814887ef 0x63c567414985da 0x288417887d701de 0x1f743538903115a))) (q (q (w 0x11bc46b89fd0fca 0x1c3a33fcb630cce 0x6fe51088a3037e 0x57404d82470165) (w 0x1ac0df85310646 0xe441ca87a3081e 0x223c42d835d128a 0x103c1238608837f)) (q (w 0x53a387c53b0646 0x3fe20083fd01fe 0x54c07f8ae105d9 0x240c17885d90e1e) (w 0x6fc27e86a70d46 0xd444cf8b630cfe 0x2b641638337068e 0x29c323800104fe)))))) (q (q (q (q (q (w 0x19d433386310b8e 0x245416c8b910ce6 0x28fc14a846a85db 0x94456f42958c8e) (w 0x267c2f68323048e 0x1f4c0788159052a 0x29c2e388d71012 0xb645c886730c62)) (q (w 0x5643874401922a 0x199c2e386a30bb2 0x13f448a82d91722 0xbb600082ed0802) (w 0x15940ac8cd517f5 0x289405d44018fde 0x1dcc358835d0cb6 0xfda0f3ca8d03ce))) (q (q (w 0x102c3d1846b82ba 0x17642d481e70bd2 0x13d420786090c1a 0x14f4123825105e2) (w 0xb64191831f0a72 0x103c2c5860c83cf 0xc8c29e81e7048e 0x1a0456c840102b2)) (q (w 0x13842e3864705b2 0xbb4266827f09d2 0x5744c6855e83cf 0x16a410081bf066e) (w 0x26c2f285ed0b16 0x103c3d186090c1a 0xc8c29e824704a2 0x1f4c546815905c6)))) (q (q (q (w 0x238c47f862f0fde 0x171c32381e71472 0xbb426684e909c2 0x79e27e8b9e837f) (w 0x6fe17684cd037e 0xc7c12382f10b5d 0x202408285e90646 0x1c3a200c2d90b8e)) (q (w 0xc142f5831f02ce 0xb642e38a8d079e 0x17a43e9830482cf 0x26fc30445af8bda) (w 0x16bc33fc323048e 0x13342e3840102ce 0x6fc16c84e909c2 0x16a442d416785da))) (q (q (w 0x103c48c8603082a 0xb7429c853d09ee 0x211c44c867f05ca 0x61c10082210bda) (w 0x2a34404846107da 0x23fc31786330fa6 0x5640b38a3911c6 0x138426685c70c8e)) (q (w 0x79c0df82ed09d2 0x27220b3c2ed099a 0x24ac5fd41bf8f7e 0x20540df87fd15b2) (w 0x29c47f8b0b07d2 0x1f8c3df85c70c8e 0x96410041bf82ce 0x574059821103cf))))) (q (q (q (q (w 0x1ac03987990136 0xd741c88395081e 0xcdc1a3899f109e 0x2b6443d83cd058e) (w 0x1f8c3df864704fe 0x19cc33a863102ce 0x2c9c3cc42ed9722 0x54c0aa82f101fe)) (q (w 0x2c141918b73063a 0x224c1a8899f0bda 0x1ff461d8305052a 0x2e44318867305da) (w 0x22143f187bf0b8e 0x3fe16c8167037e 0x1e641ff840b08d5 0x25fc1238251160a))) (q (q (w 0xfdc1088148852b 0x1e64213809b0202 0x205414a815302aa 0x2b6443d83cd1326) (w 0x5263f185c70ffa 0x164c3018421109d 0x109c5a442958b16 0xc8c0a981550f32)) (q (w 0xc142f68b050142 0x3fc2748b0b0292 0x1efc2e3864705b2 0x59c0df88850fc6) (w 0x15d430b85b681ff 0x16a4427835d1872 0x17941ff887b0c1a 0xc8c1238b050bb2)))) (q (q (q (w 0xf342f282948293 0xbec65042958fc6 0x316c1cb839505ea 0x1764035835d0d4a) (w 0x1824059884f10f6 0x308412e85a90b2a 0x26c5a482010406 0x54c0aa8799084e)) (q (w 0x20bc2e382e30292 0x5261f687bf10fa 0xbe440a80c30565 0x109c5a040c385e2) (w 0xc840a981550f32 0x71c0c780a10186 0x61c10085ed160a 0x1ff423081750316))) (q (q (w 0x13a458582950292 0x189c31786330cce 0x3fc51c88e3122a 0x1efc3f181bf110a) (w 0x28632385c702ce 0x30e1a384a508c5 0x1d6c3a580bf0835 0x14ec6338cdf1576)) (q (w 0xc8c1268251063e 0x6841e140bf89fa 0x22dc4b740ff8d56 0x68435586e101fe) (w 0x52655a889881ff 0x2bda0b3c0991691 0x1c6c172875514e2 0x6860ac84fd017e)))))))) (q (q (q (q (q (q (w 0x2fe0ac82e3017d 0xc8a0dfc4fd0e35 0x1c1214ac2e5049a 0xbb61a3844f193e) (w 0x83c42a85d90c0d 0x171c2ca854f15b2 0x1a8c11885de8787 0x1ddc30888a90463)) (q (w 0x64c2f043e98e96 0xd7451086150ade 0x1c3423c43ff9146 0x1006451835d0c2a) (w 0x10043f282b50785 0x191c0de87ef0fae 0x19cc4ca41bd800e 0xd34347821b0d2a))) (q (q (w 0x233c2ab82b513b6 0x208444785950a9e 0x6f40d0897907fe 0x171c3a587150eee) (w 0x103c20880a70292 0x191c29c853b09a2 0x15d20decb33000e 0x2b942f082670b6e)) (q (w 0x1ddc171897f0492 0xf0c15a88088787 0xa121e1c89906ba 0xa04171897f053a) (w 0x223c46782b502ea 0x1d2c4bc88210786 0x29c4fe88990b8e 0x6f427e84fb09ee)))) (q (q (q (w 0x2ccc003864708de 0xc8412488de837b 0x4040a782f1063e 0x26c0ae89791042) (w 0x226454687a30e96 0x13f427b86bb13fa 0x14e420c841109ea 0x133427084e90a7a)) (q (w 0x2842378b33037a 0x14e20dec0070a56 0x216a14ec4f709a2 0x319c0d083c38d76) (w 0x13f41e141a190a6 0x2840de87dd0342 0x5020d0c0070a56 0x327c061844f0b52))) (q (q (w 0x6f61a38539099a 0x25fc49982490f5d 0x33c4f889168787 0x1c4456283ff82ea) (w 0x13f435d84a5068e 0x191c00081a1037a 0x20320d0c52b0142 0x5640d0441b888a)) (q (w 0x233c147868e8343 0x86c10044618b8e 0x26c21385e51692 0x1a5433a8673133e) (w 0xd34467815d08c2 0x191c2e3854f0aae 0x14ec26684190f16 0x162c1c28b630a72))))) (q (q (q (q (w 0x11860ac81a1138e 0x56423081bd0fb9 0x2e6c3fb44618c8e 0x216c05f836908d7) (w 0x2fe2c9800710a6 0x1aec05f86470379 0x684230852b0142 0x2e8c42d40bf82b2)) (q (w 0x27f41ec85930a9e 0x162c32386bb0b8e 0x11bc0d080bf09fa 0xfa205fc52b0142) (w 0xaec40441a1887e 0xb8c06b89d2837b 0x59404d85f287b3 0x181c0ae80850af6))) (q (q (w 0x1e34404825f0cde 0x5241dd80ff07b2 0x16ac2e382bb014e 0x106426684d1000e) (w 0x14e4633840f0822 0x3fe0ac80bf0a76 0x18020b2c1bb1249 0x89464c82531222)) (q (w 0x594171897f063e 0x1c5c394876f0802 0x5241dd872b0e62 0x106426684d1014e) (w 0x14ec29c8c670822 0x2fc0ac80070376 0x16c41d540ff81fe 0xd1c25281498112)))) (q (q (q (w 0x29c1b4885a82cb 0x103c266825382ca 0x3fc05f853b0a72 0x94c05f43d982b2) (w 0x103c0b2875c84a7 0x2fc07f853b07b2 0x65418f40ff82b2 0xf6659982e30e96)) (q (w 0x28e426682d91111 0x19c405386bb07d3 0x18041ec44018b8e 0x2264132897f05c6) (w 0x1c05f85ab0802 0x3fc27b84fb09fa 0xe44016833e87b3 0x10044044461872e))) (q (q (w 0xf642d582bb08f3 0xf6607f84fd017e 0x325a2bdc5ab0801 0x2fa2d7c4610e6e) (w 0x13f417345b78af6 0x3fc05f83d90b6e 0x1b4c220801087b3 0xf62008c0750dce)) (q (w 0xb4008407582b2 0xd7450f8391072e 0x8143914011800e 0xa141dd82f705e6) (w 0x25fc17184d9063e 0x105c608402d84ca 0x16da1eccc730e32 0x8141ec45df82b2)))))) (q (q (q (q (q (w 0xa1429e82f705e6 0x25fc171802d063e 0x22640de815904ca 0x1c05f81bb0bbe) (w 0x3fc27b84fb09fa 0xbc0be402d80ea 0xb42ef82e680eb 0xb605f80ff09fa)) (q (w 0xa1a07fc3b31031 0xd542ba41bd92e6 0xd1c39c83a685cf 0x235425280890312) (w 0x4e609c85388bbf 0x19c42e383e9014d 0x20b40b685de87d3 0x594129880e8bbf))) (q (q (w 0x14ec29c840f099a 0x20dc5624253817e 0x208442d84a505c6 0xb42c6825309fa) (w 0x1fc41b4880884a7 0x16dc016858d04a6 0x14ec1c6892284a7 0x223c27e836905f2)) (q (w 0x9943e64369902e 0xe340d084728c03 0x13f40df853b18ce 0x180440c8821101e) (w 0xda42ef88cf02ea 0x162c05f86470b8e 0x94c2db8037005a 0x20244d487fe8343)))) (q (q (q (w 0xb42c581a10fe2 0x2fa016c2530b6e 0xb60ac802d0576 0xe0c00f89cd064d) (w 0x59456a83a707f6 0xd1c32384a50112 0xb415b80be8343 0x2fe00c8332805b)) (q (w 0x94e447858d10b5 0xc9e3ff858d0fed 0x191c63289690d29 0x155c2ad81750c5e) (w 0x20544c984b686d3 0x21ec05087e3079a 0xb1c082438d805a 0xb7c2a2899f085a))) (q (q (w 0x2dcc481824709ea 0xb6417c831f02a6 0x19cc33386c916fe 0x191c2e38b4b0c62) (w 0x1b241f18a7f09ca 0xe343648b09071a 0x22b42208bb4858f 0x2dc3c242df9146)) (q (w 0x1a840a781b5012e 0x181a0dac4f505e2 0xc7412381c1144e 0x1cc3cc82df036a) (w 0xe441ca840f00e2 0xd7419b83510a6e 0x171c3238369109e 0xb340a641b5805a))))) (q (w 0x87404c81350402 0x13d40e0c0b50166 0x1c403982df0f32 0xa6429b839500d6) (w 0x10ec35d0f7e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,66527433515093),(3,67),(4,10847144930335655264275),(5,130857387614409),(6,1148555359906676919),(7,42041399448665933088354105327849881732),(8,257522661221307970811783872528),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,657604719426961424),(22,1139527811834060887),(27,1491011),(29,66800826099900788803485832),(38,14942159958721828036612),(43,120960709206217),(44,999917878961578119),(48,999908529421893767),(49,74357498236005667501695111),(52,7305658333200229924999),(58,1315075283132653589),(59,1139538264241578153),(61,1148557009039925461),(64,65289853509024612403519621),(70,70126220906298579530875015),(71,123709488177287),(74,9187451443338951557268),(78,74357461319992925010387087),(79,122059683528839),(80,77380587516760990008942679),(81,549707644132965457773498335366),(82,631419546256495266526410383522),(83,17114833116),(85,118211795869897),(87,1130525566757953671),(93,981897982156128310),(95,65894242622850079749456006),(97,1098999269653364937),(100,1108005919353659542),(101,14161494171),(111,9999671349),(117,959382182841196677),(120,9445872497403442348194),(122,16912670852),(125,123151745204276),(127,1148557008099434550),(130,981897982156111924),(134,999917878961954963),(137,7969961830873688367239),(154,105015642783906),(155,9372085527155850346583),(156,1148556999710720032),(157,138553096519884),(159,124809201172684),(160,8560239617486827618436),(162,8560302678878136598664),(164,972891882211803305),(168,9076622340864584368191),(178,117111948648617),(179,936860884424458385),(180,8301940149613870891156),(181,604184865207686417045010022532),(188,1153061709118496958),(189,134156258173124),(190,1315075283132653572),(191,1315079681447600132),(196,14295834771),(198,810742502202318980),(202,1819512527802261548),(207,15089679871965743341574),(208,76473118415821072867336361),(209,722988416932649641539545645060),(210,6863013048721104756898),(214,1040432131183337622),(216,74357498236005667501957255),(217,819750800968704134),(218,104089814924667807464535689308845883643184805795167796880881393705),(219,1035923583082487942),(220,1035927981531652230),(222,17614096554156082120646062487361650708),(223,572010484829118496),(224,36890296092225624720633525204052746376),(225,9335178535360133562461),(231,33249297426088229165522985),(234,4058752127208505663561),(235,5111771402567281864138860839665860),(237,1035941177416278183),(239,7969952820925856006280),(241,1139518469944688692),(243,837766849014022289),(244,9261373532570748764310),(245,8818012098223959105577),(247,70125667499474967975755911),(250,12684083248),(253,1139540463667921060),(255,77078356093375935049818165),(256,102266259734690),(262,1153060607929000105),(263,73753182904654541010378920),(265,9445746396066468855963),(266,1153052362061512877),(269,1071984268623061157),(270,167635701411161432820872332045952074152787631961309225),(271,633901773896676362166604251298),(276,172881056735797143739716496884345524600838),(277,30239925592079),(279,77379554463061318557016224),(280,110621398517228527652814911),(283,860289795288826018),(288,67102983767830900373586054),(297,9371981927318366920809),(298,9445746396616225054880),(308,9076843046387410395302),(311,9445881510652762488994),(312,1035941177416278159),(318,119989023840511190087385094),(320,120958359683124),(321,53332488560657),(330,3020234784),(333,1139547611298848984),(334,53332421566496),(335,105015844151461),(341,9408979015856448528546),(344,76776124638478873618284631),(354,1148522920622260386),(355,76473044552265989157232727),(356,109407246106646),(361,118211795779765),(362,9445872513350589186216),(371,896276805966422054),(374,76473118397809972892737704),(382,98967322140813),(384,4501505510174120886311),(386,1139514621721690274),(388,5132024102214232180264296217116804),(389,70126220906302428157116551),(391,1148557009912398040),(393,262470492295739760873408970758),(397,42041886295829526110229229605458706600),(402,122060220833975),(403,8486403092796035375156),(404,77078356097885582193500322),(405,32039670540121858879045636),(406,123615875171906914477318165),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(414,1459208065542299652),(415,1459212463857246212),(418,70125667467949770584162437),(425,954875284611965060),(427,1139534415548506272),(431,391858252457369607),(433,53332622778385),(434,77380661402821424854696098),(435,12027664488512367419398),(437,12027736550504854511622),(447,963883583378350214),(448,1035941177416278150),(449,1035945575865442438),(452,76473081499814376750088360),(461,954878033323925636),(463,6510051376),(470,9408979010355669147810),(471,972891882211819653),(472,1148557007630278818),(473,140204712902839),(474,123708548612265),(475,69822679785494),(476,77380587633839737786450082),(477,15053020595190753755202),(479,923326993851793540),(481,262463237818372261827529834502),(482,932334193106534532),(484,9408979023552627589310),(485,986377388634980484),(486,8486511172590022500448),(487,119860593524899),(490,65894390187793823386845316),(492,1182071540035946371523825441774055499969691688),(493,1076480171736342663),(500,9445881522748060868640),(505,69827176308815),(507,62871669742819887916654734),(511,1144005025061650516),(512,1148557008770441248),(525,9224371956933029699771),(551,120960574890165),(553,1148554259388268664),(560,97926828689898649003040838),(562,990910679573102740),(565,109955995058228),(566,34088551882774),(568,9187518998432269648040),(570,68010268698602297288294545),(572,76473118190592705201340448),(573,1013429776953188487),(575,999917878962077846),(578,1013428127551529110),(599,1013429776952729733),(602,9002961470857877291141),(603,141304223744096),(604,52232909922324),(605,981897982156251301),(611,8191327264454791561351),(612,140754200355032),(621,77380661420849020725223623),(630,138553499295956),(633,70126220505421030774784055),(642,13154754729),(660,17114652870),(665,17114652838),(667,3837314620635906121735),(678,1157564204669730870),(681,73753072152125359902728340),(685,129757942939812),(688,140203706294462),(690,9335047913926496157736),(691,8560307184677793996933),(693,77682819007700594703638610),(699,12818587708),(700,75264709141079201391853694),(701,1148557004542582816),(702,131404995559591),(705,1071984270166769830),(707,1139547609687818408),(718,8744680027829260558468),(727,144297005506052078873730826370291860029506),(735,8302025743848468717728),(736,981897982156013608),(737,139103388901540),(738,2287666511357753573417),(747,140754468945981),(751,1044962121438797993),(752,1648386740299874350),(760,9335151507164628623561),(761,1144045712428351662),(773,9445881511203122577584),(781,9445881522747256512685),(801,16712114228),(821,16322454104337234301960198),(822,102266461036706),(828,140754602934447),(830,1144052860663341242),(837,60755385385630143480086664),(840,140204444541135),(841,1153060608667254972),(843,3837386676579804168214),(846,1148557009711014095),(847,633902377325937933076073472041),(857,1153061708313116862),(858,113260906021007),(863,31435871762645741338026025),(870,212945636320753039272520499204),(871,2804229396311381688324),(872,140200551743650),(873,1769950938648330244),(874,9445746396616225038496),(875,1787965337157812228),(876,1121526065158439108),(877,1751958533056086060),(878,1823994134176776196),(879,3318039),(880,1842008532686258180),(881,7748447747163028619411),(882,1157564204535513140),(884,9371756706652786171986),(885,9408843893572164190248),(886,118209647952019),(887,77380661308244735987212496),(888,1148518522240155798),(889,9076798003793396162695),(891,3252503),(892,9261310487120478986302),(893,139104663568468),(894,3350807),(895,7822338331541218074789),(898,76473118397796776538341508),(899,3252517),(901,1148557008704381135),(904,139101711401124),(905,47832917008403),(907,3350823),(908,1769972931565568044),(910,1783483730447679532),(911,13758963876),(912,1819512527466643500),(913,1842030525603495980),(914,8560262140434176311432),(915,12684369982),(917,14499618272979467206722),(918,14794766178158820032578),(919,127006747828393),(921,140204712976567),(923,3252549),(925,163426825749722230154764369926),(926,33551602663459632861003820),(927,1819512527668027438),(929,468430989786751023),(930,138550545391637),(931,123708548628649),(933,14942340130748496445506),(934,1148557008704020642),(935,14610298737421724516418),(936,27381252195),(937,1121517267924459668),(938,69822142816288),(939,262472305868950137102397882384),(943,5192928284428424283132887354212540),(944,3318111),(945,80273342496875),(946,626473529050426283463456137378),(947,69825498415159),(948,1148555359436914863),(949,14831853662),(950,756685010740740136),(954,954843394345042004),(957,138548264091780),(958,1143994578694602878),(959,963850593599782998),(960,819735405523927094),(961,1035908187637710950),(962,1008886589873487968),(963,810728206269186100),(964,127008694149255),(968,139103322210492),(969,2150098844208105591415719610859524),(974,123156644495414),(978,631423777755100336306609701014),(980,9335065932723052249140),(982,4464607518428148080678),(984,1747420847360221188),(985,140203236450505),(986,123709353959560),(987,1117012568181407864),(989,633901773859782880617932685480),(992,311994441502525245713119985710),(994,15101141125),(995,8191286718314249896081),(996,574474002033391393988452622470),(998,3557179428),(1000,139104999973084),(1005,1148541065248735328),(1012,8301967182756507205777),(1018,8560329705973257527462),(1025,129755862343813),(1029,9076798003793396162710),(1037,3136216737647807332357),(1041,981901280825409620),(1042,9335065932723455115348),(1044,1153052362061652173),(1045,99515802632276),(1046,127007888842916),(1048,7932955736241568268438),(1049,69823657410009289765077124),(1050,959359089606967336),(1052,53330475032593),(1053,138550679609397),(1054,512560070679870683213390626860),(1056,1116972980930379896),(1058,1135030257238843445),(1060,1148541614803321039),(1074,9150404785519160893462),(1081,9335169517714511872120),(1087,69827176546359),(1097,13221855373),(1099,6510256181),(1101,609128766018704253260907282575),(1105,463922444504809545),(1106,32038969464754120205443078),(1107,51682885672982),(1108,69825297276990),(1109,46733271146546),(1110,463922444504735766),(1111,1153061708313116883),(1112,140754468692181),(1113,572017629976780822),(1114,1013432525396541492),(1116,1148557009912430812),(1117,1139534964834541732),(1118,50583374045237),(1119,9335169515514951745656),(1120,140202229817554),(1121,10134519894),(1122,126456656355462),(1123,15906275380),(1124,15906537556),(1125,9445872512251077689564),(1126,119305065365576),(1127,134156258173092),(1128,572013781216305193),(1129,990910679573217461),(1130,1044962121438535813),(1132,311992929939422362203222278210),(1133,1148557009576755388),(1134,1139547610493419735),(1135,222108462850094),(1136,1013428673481703560),(1137,140754468438203),(1138,119303454752840),(1139,32989308690452),(1140,119303454769224),(1141,64987179143083960426365063),(1142,1139544861311574212),(1143,9003074081740625051817),(1144,1040449724912951465),(1145,74357498236005668642955430),(1146,8523368657784919367830),(1147,135255031472338),(1148,73752777004220180550230217),(1149,468400752277233669),(1150,8053489704),(1151,9445881522748867313852),(1152,9445804952206936891567),(1153,69827176415287),(1154,9408852905719019782279),(1155,9408979022453115945148),(1156,9335174021313266614324),(1157,11878776864),(1158,572010484292018208),(1159,30240126828564),(1161,1148536666665304214),(1162,140754468700348),(1163,1143996227424780340),(1164,262470492037476332793191841836),(1165,11073396756),(1166,7933005284632488460420),(1167,3579051173861910544396),(1168,120960709206197),(1170,3624304680),(1171,8560262140434176327816),(1172,9408979023552627261494),(1174,1153060607593390268),(1175,47834460618772),(1176,1013428677844189334),(1177,29140078297108),(1178,1139541563179540688),(1179,9335052421375286984858),(1180,77380587521269540660576461),(1181,382843355748802580),(1182,29139809861649),(1183,17614360195764021198591594200123359236),(1184,1144045712428294318),(1185,9335151498367663227085),(1187,1153060608667254963),(1189,1040445326731427912),(1190,74357940935342691024781490),(1191,972894631594893460),(1192,9408947493956988068030),(1193,7933005263191206428817),(1194,7896026188507045937238),(1195,1099005867595538637),(1196,136903425425460),(1197,9445881522749001294014),(1198,1071984268623323312),(1199,136903425425462),(1200,69822679760934),(1201,32989040255012),(1202,1044959372659728548),(1203,74357940935341590908985522),(1205,45633759518740),(1206,572010484829143110),(1208,274854729019115366590001463342),(1210,887266306565939270),(1211,34088820334630),(1212,1819512527265275936),(1213,572024229798355023),(1214,572008833883758630),(1215,3557163040),(1216,34088551882790),(1217,9445881522749001547998),(1218,4464575966839121977352),(1219,1139534415682830481),(1220,73753182904654535104045138),(1221,9408979025201693368482),(1223,9408979018605227597986),(1224,851279296895164548),(1225,4685941425714160394281),(1227,9408911461862038323398),(1228,2287666511357753499685),(1229,6510313552),(1230,81919790981188),(1231,119861063303365),(1232,53332622876704),(1233,3837287601237500936200),(1234,69822679785510),(1235,1044959371854258309),(1237,53332018872373),(1238,69822679752751),(1239,32988100558865),(1240,436899746289025041),(1241,1153058410315186392),(1242,117112150016197),(1243,139103792021668),(1244,9335047913926496256052),(1245,1148555905367113890),(1246,463901001746030614),(1248,414377898519330836),(1249,123315119627687931564097602),(1250,74357940935341591244529842),(1253,8302025743299115614368),(1255,9408979012007352770732),(1256,2150175606465544500002193808932908),(1257,32989040254996),(1258,54429986775078),(1259,17249017982),(1260,53332018855968),(1262,46733271162933),(1263,69825297104947),(1264,53332018872340),(1265,1148553160883396798),(1266,47834460635158),(1267,9445881522749001547966),(1268,9371900798748634554406),(1269,1013430876732817541),(1270,1044959372659425413),(1271,47833453846550),(1272,3557064724),(1273,1842030525804879918),(1274,9408812373322977427551),(1275,990910679572709509),(1276,66498890031610684440100996),(1277,1013430876733325513),(1278,9371909852130196578344),(1279,972894631594852533),(1280,6510067760),(1281,139104932913377),(1282,139104060498084),(1283,1008923424519667808),(1284,9002984003701568995476),(1285,68010194893611054185111712),(1286,139654687866932),(1287,1153052362061488304),(1288,4058752127208035762198),(1289,936844940499099784),(1290,136904701427878),(1291,74357239914028594649227462),(1292,972895730301067411),(1293,614085362838499057492575682680),(1294,9408979025753060155582),(1295,468430991934283783),(1296,3837386689776091471910),(1297,1108016365787996326),(1298,4058752127206894788649),(1300,9445881522748867059900),(1301,9445746397715736682656),(1302,9445746394417134698656),(1303,9445746394417134690464),(1304,9003002018649834406021),(1305,139103322054832),(1306,1035937873579024425),(1307,283148828649031044570458329201318871220356),(1308,140754468946108),(1309,9445872484203396243476),(1310,9076843046387410083975),(1312,4685936917166730846270),(1313,127008023036070),(1314,77379554463060768196919446),(1315,1153061706232332450),(1316,139103389122724),(1317,9445872507302469673133),(1318,9408852906269715611798),(1319,9335151509363249086587),(1320,12683968544),(1321,9335065929974743187604),(1322,8523726907),(1323,1108016365787996358),(1324,73752444949314401467441285),(1325,77380661402821425928437922),(1326,8523309088),(1327,1108012517094449353),(1328,9445881522749001416894),(1329,752191854459879465),(1330,69825498669118),(1331,140204713132220),(1332,17613609726801645310645872814238875652),(1333,73753182904654541614383272),(1334,6715272442052010745876),(1335,53332421550148),(1336,69825498669088),(1337,572010485097603104),(1338,1107989974220161190),(1339,140204712845502),(1340,1153061709319692478),(1341,9445872514447617368226),(1342,77078171589914098054824056),(1344,1148538315932745878),(1345,122604070322238),(1346,3837386691973973729321),(1347,633902377437140875557440299180),(1348,1117015317564457080),(1349,119311306784854),(1350,1144034165945630846),(1351,105016045502636),(1352,8523368650087532626056),(1353,136904230830134),(1354,972895730905170070),(1355,1117010915222388856),(1356,262470492148165809933201719312),(1357,12818587696),(1358,1139538264174731440),(1359,1044962122311065775),(1360,1040453574143418569),(1361,9076798001594171465878),(1362,1148557009711120606),(1363,139103322153120),(1364,1153061709319749815),(1365,1148557008100319422),(1366,3837386676580274069545),(1367,468430992672219143),(1368,138553432137854),(1369,16980386005),(1370,8523702366),(1371,8523595835),(1372,1153045214162182345),(1374,123314344747336099095494722),(1375,140204444647640),(1376,108312969494662),(1377,3837359656632179630088),(1378,1139529467276370068),(1379,414377900465856589),(1380,1148555359436914878),(1381,9076766462650871070886),(1382,972895727079120967),(1383,1130507972356915350),(1384,698225990771489792647470661644),(1385,623995532539951399431013286036),(1386,1139531116745236676),(1387,9445881522748866920621),(1388,9335151506612389576872),(1389,1148557007965880501),(1390,54432134520902),(1392,9445872507300859060397),(1393,9408947490108965724326),(1394,1819512527466668073),(1395,9445881521098727366875),(1396,140754468700379),(1397,140204712566957),(1398,981902380337037398),(1399,9408947493957323702462),(1400,7969961829224622252167),(1401,140754602811567),(1402,752191854459822088),(1404,1008921229388414992),(1405,9335151509363249086651),(1406,74961370777932934717407352),(1407,999917878961037335),(1408,8523368657784785150088),(1409,1117012568382709880),(1411,887266306096152584),(1413,9335061429123894853728),(1414,122408425186410819356295234),(1415,119688342092277903713206338),(1416,121502545199136),(1417,1004420928631717972),(1418,1121518367436087446),(1419,1139534415481462938),(1420,8523395679932774949014),(1421,609136625549358428175966994566),(1422,8560262142083443769477),(1423,3837386668332997222436),(1424,8191327264457543311495),(1425,968389929234120836),(1426,1153061709319676109),(1428,77380587516760992559472736),(1429,65894242622850078675615876),(1430,3837359659931050475552),(1431,633902377916810261919564226722),(1432,123157449801782),(1433,53331481927712),(1434,12027664488512367419431),(1435,4706088535477877643381044008779910),(1436,56628540227631),(1437,468430992672694351),(1438,38387232159454252388393015),(1439,1148538315999994054),(1441,114905475432480),(1442,6510329941),(1443,515044718053547161498277707908),(1445,9335178535360133865692),(1446,119859586490514),(1447,9335065929974743072916),(1448,62871780490838325389951121),(1449,40878426359450087458638502489129926804),(1450,127557107744932),(1451,1153049061915992240),(1452,9076798002144061571255),(1453,29140078370836),(1454,7785431311700773118084),(1455,4990042280206309504225034221305990),(1456,67103426629303556386209934),(1457,1035937876733272169),(1459,135805256892580),(1460,1099005867595309229),(1462,136905037242564),(1463,450660955346235410771977764998),(1464,9076770979996407218326),(1465,69823015346224),(1467,136905171460193),(1468,10810269458237556883522),(1470,1148557009912316094),(1471,9445872506202488479932),(1473,9445746397715669524640),(1474,1153058410315284696),(1475,9224480056519031406770),(1476,1013431976379072695),(1477,9187469459386929922181),(1478,463901001544704022),(1479,1108007568621101266),(1480,140754468946140),(1481,3136189716049103593478),(1482,1153045214564942040),(1483,549493036112338997),(1488,69825498636373),(1490,1153061707239112879),(1494,47834460618805),(1495,1013430876733325493),(1496,9445746397716005183689),(1497,1153061707440578750),(1498,243207025469734916),(1499,127008023060627),(1500,3557179412),(1502,121502545084448),(1503,17114521813),(1504,851277648030400656),(1505,1153061709118496990),(1510,1135017616814973060),(1512,9408884439714182586569),(1513,6510067772),(1514,954875284611965093),(1515,122604070223934),(1516,14966071388),(1517,140202833805520),(1518,554003234286264358),(1519,5704687666),(1520,5704704053),(1522,1121513419298078901),(1523,8523368657784919343254),(1524,1067452079008948356),(1525,9076770979996205891767),(1526,1013406682913554568),(1527,1139534415213011125),(1529,9076798002144061571207),(1530,1139538264241643693),(1532,1153061708313141438),(1533,140754602811582),(1534,118211795820692),(1535,140204712976574),(1536,9076770979996205965462),(1537,9408979023553500029150),(1538,972888030498160785),(1542,9002984002601856114836),(1543,8707908164912011411631),(1545,1040449725517078678),(1546,123708548628676),(1547,1153045214564909201),(1549,617050328923709508),(1550,8302007727800557535380),(1551,999917878962151559),(1553,1121518367436087431),(1556,1121530463204942039),(1557,995412079304810661),(1560,108307734503444),(1561,4685936918815998140457),(1562,4058752127206357917734),(1566,382836208453361669),(1567,16912916534),(1568,16911876148),(1569,1144032512986611838),(1570,116560313360519),(1574,47832447107091),(1575,9335151503864080212132),(1576,1747425245675167748),(1578,1148557009912447198),(1579,9408852905719624155286),(1580,10256777048639016419346),(1582,8302034716959037333646),(1588,136903760986196),(1589,1787970838340345860),(1591,16912818230),(1593,17614096561584327188257083268694155310),(1594,3173137230899041058820),(1595,1135017066924613713),(1598,572017632325853246),(1600,136905774579814),(1601,1008926177124515936),(1602,9445872507302469804233),(1605,1153060608398721200),(1606,4503229787095005882048728666259588),(1608,572004986935435337),(1609,12685050031),(1610,8560329705974398263431),(1611,119687567288493311217205314),(1613,8744770122914773704864),(1615,120960574890117),(1617,436895898468458528),(1620,9076870068535266394247),(1623,262463237818372264576912883718),(1624,463904850171043881),(1626,3837161484502867968005),(1627,122060287959238),(1628,53332488618001),(1629,10805035056),(1631,262474118076930293647676858374),(1633,4685941425713019543593),(1635,123709488275639),(1636,9408911464061128679632),(1637,73753182904654541010337960),(1645,1004372540053184550),(1647,1819524075560099884),(1648,14832771169),(1652,752161617890566214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2abc16fc66b0509 0x22b430c86150882 0x94465a43699146 0x1d6439b841d067e) (w 0xe5c1e9872b0e9e 0x1cc0e08798871b 0x17f410e838d00d6 0x20bc00081b50bfe)) (q (w 0x4041ae87bf10fa 0xda4280850309ea 0x12dc14c884f05b2 0x9443cc41c1805a) (w 0x7040a9815d0646 0x320a0e0c02d05b2 0x26404d82010126 0x1cc3cc80b50166))) (q (q (w 0xe52049c7bf00d6 0x17f404940b5871a 0x1e640ae81b50bfe 0x140c28080b500e6) (w 0x21f4417800106d2 0xb425b884f06ba 0x1a5433a867305c6 0x171c14c86470382)) (q (w 0x2843fe81010fc6 0x97409a4093805a 0x109c04d80b3029e 0x1ac039879902ba) (w 0xda427a8501016a 0x24c58583ed05c6 0x20bc14c80010202 0xd743f187bf10fa)))) (q (q (q (w 0x28425b87fd109e 0x23945624093805a 0x5d4171828b019e 0x24c1c283470e22) (w 0xad401680010ffa 0x2ce36e88de8127 0xb443d83cd0125 0x502049cab3058e)) (q (w 0x264434a40b581ce 0xdc400f85d31176 0x1e1c03e847b0746 0x2b543238c9f089e) (w 0x18d4318849d068e 0x6d627289fb088e 0x706210842b0031 0x12dc4428bfb1651))) (q (q (w 0x17a45258a8e843b 0x2214594821d11fe 0x16ac2e384b7041a 0x1cea10ec27f0c8e) (w 0x1c4c50f82c785c6 0x2d3a1b4c1bb04ca 0x128454389cf133e 0x139432389070d7a)) (q (w 0x3a1b8c07b0baa 0x273c07180e7003e 0x1af42508371150e 0x174c2728647120e) (w 0x872007c07b0baa 0x15d203dc093005a 0x1e7210eca110542 0x1e741b4802d05f2))))) (q (q (q (q (w 0x1ec0038093005a 0x836364820c80f7 0x213a03dc09300f6 0x162c2c6820d0342) (w 0x1ec15d87fc8343 0x11bc01680930342 0x21ea03dc093041a 0x1ec049802d041a)) (q (w 0x1a1c607830480f7 0x68617d831c8127 0xa8633886571439 0xac21b4c68714d5) (w 0xb4050807b0d76 0x103c60d80ac86e3 0x24e18280930132 0x8040d7812516dd))) (q (q (w 0x18c433a86f911a6 0x1e640ae80930d2a 0x1efc323824704a2 0x2ca049c4b70fc6) (w 0xc74056c19100e2 0x14dc04981c7039a 0x1c4c0ba83371126 0xbe45fa85590aae)) (q (w 0x191c25b85950b8e 0x21f4417807b0a9e 0x1f8c2c983710142 0xb44278299005a) (w 0x24e01683711662 0x2dcc0e380ad0399 0x2be430340ad8b26 0x14dc056824704a2)))) (q (q (q (w 0x155c0ba8713066e 0x16542f288cf05f2 0x21f4417854f096e 0x24c58586850b26) (w 0x28403d86471662 0xb442787e306e2 0x17bc20d8c828127 0x1f6c1b286b70d0a)) (q (w 0x153c32388bb0ab2 0x7e432b86710f7e 0x5d43e640ad860e 0xb403d8265015a) (w 0x1ff415880a50f3a 0x166c03b802d0f7e 0x24c15d807b0a9e 0x2961a8855e8127))) (q (q (w 0x1ec016800f0561 0x2ebc31887d0801f 0x62c052402d89ca 0x24c016800e814b) (w 0xbb434280a0801f 0xd1c2ab8389005b 0x16642ef854f0c8e 0xb2049c00f00f6)) (q (w 0x191c1a38557036a 0x1ec2cc85df0a9e 0x3e049827f001e 0x1f5a016c2d9149d) (w 0x27e203dc7ef05f2 0x18d43158039147a 0x424609409391a6 0x2b62c7856e8143)))))) (q (q (q (q (q (w 0x226444a852501fd 0x226c0a740b390e2 0x305c0af8639148a 0x198424a88f70d92) (w 0x225c43e40ff8212 0xbc4192886301fe 0x200455a86a509ea 0x16e42de8895056a)) (q (w 0x16e43d640ff9032 0x169c46e41258b76 0x6d62f28a56835f 0x2ca158c62308f9) (w 0x118a059c87101fe 0x25ac22b40ff933e 0x10ac2f9821a85db 0x71a10dc1f1077a))) (q (q (w 0xaf440343078056 0xdc60c88a6886cb 0x15021c4c6cb1105 0x118a1c6c50d09ba) (w 0x11d205ac465016a 0x1ed442c43cd8a2e 0x2b721e9c88310d2 0x8021f1cb3b07e2)) (q (w 0x52c5f682d104ba 0x108c50987e90136 0x148c1c0441b82c6 0x19c0d9441d8906) (w 0x1f4223ac5810afe 0xe0224ec4df0ce6 0x55449e45b797e6 0x5c40b9863a8b77)))) (q (q (q (w 0xace03382b28bab 0x177e3fc80010ff5 0x17f600780010ee9 0x2faa300cbdd0d49) (w 0x4411466b8cc2 0x18d42c4466f95da 0x19fe31a847c8b13 0xe02340c6591805)) (q (w 0x232a343c3fb003e 0x1874158468f8c3a 0x1aae1fd8cb68563 0x17be2f78379132d) (w 0x4d408881d31061 0x196428883c8826b 0x14a4033853283a7 0x11bc4a581b480cf))) (q (q (w 0x138c23143c98cba 0x1202386c99f0dcf 0x189c31886671506 0x16862d087648e1f) (w 0x1c5631286391819 0x11f2125c24b1531 0x9238dc3310666 0xd4c191895304a2)) (q (w 0x148c0a6472988a2 0x13841888133079e 0x5643948775177e 0x7dc0f982d905de) (w 0x40c1f0832f03fa 0x5744d780248267 0x9616c813302a6 0xfc417c87610a0d))))) (q (q (q (q (w 0x268418f89790a7a 0x1dd4537815909ae 0x1d8c16c80251242 0x1e043b683370efe) (w 0x204c0008810804b 0x7de2cb855c8267 0x141e21f85011145 0x1ca6000800f10bd)) (q (w 0xdcc0b781730b09 0x177a0b7c7bd0cba 0x1b62398c7fb001e 0x169c31f855d17d2) (w 0x15642e387ce8abb 0x5cc0b6863f0b4e 0x171c50246d98f96 0x1f0c3e7816d0e73))) (q (q (w 0x1a0628886808eb3 0xf3a3adc2f91165 0x12742a3854307ba 0xf3e35e849502c6) (w 0x5c3bf88c31225 0x5ba3aec01d0042 0x33c470416f8b32 0x842fe87ce8ec3)) (q (w 0x17f636c801d002e 0x1984084841d0649 0x1f4a20ec48f0886 0x294c5df87bf0ece) (w 0x1f3c53682e3019e 0x123c221841d0f02 0x7401080170eea 0x1d942d489648ecb)))) (q (q (q (w 0x1d642b1817302da 0x5c010877f0eea 0x13941774765803a 0xa5c15a80250f7e) (w 0x193c49089ff0576 0x123c3b287ab1056 0x5c40f987750886 0x843bf81fd02da)) (q (w 0x330a012c01d002e 0xf3c12047658b1e 0x1a0446084050196 0x11fc1aa87650efa) (w 0x1254081851302be 0x743ac878103fa 0x1df21e7c0170042 0xc7c17882f914ee))) (q (q (w 0xbbc1e787bf02b2 0x5c3c081fd03e6 0x1db416c8021003a 0x5b40b882970576) (w 0x1eac36c85fd0efe 0x5c6010801d002e 0x5342b982f113a9 0x1dfc3ae852506aa)) (q (w 0x1e0400e8021002e 0x7400b80210eb2 0x196433885d50196 0x843e7877f03fa) (w 0x25f20fec01d002e 0x65c17c8765159a 0xbbc0fe877c85df 0x65c0908115023a))))))) (q (q (q (q (q (q (w 0x5c3c0877f0eb2 0x1e9a00bc021003a 0x1eac00b801d8576 0x762c7801c802f) (w 0x1eac00e864d002d 0x19340b840178eb2 0x1b643d585fd002e 0x157a00bc7ab056a)) (q (w 0x19c4533401d8ba6 0x5cc0b68a488043 0xb8c06d893a823b 0x4740b8c33702db) (w 0x1b32012c0250f9e 0x47613280d501ba 0x5e2fe8025002d 0x1964203840b0f49))) (q (q (w 0x35413e4025829e 0x7f621e845682e7 0x101c0a5427d81aa 0x121a0a5c47f0482) (w 0x1acc31885e90702 0xe02120c6590d62 0x44441842ef87f6 0x15c459a856e879f)) (q (w 0x17f61ee85428bab 0x1bc236cc4dd0a85 0x40c49847598222 0x123404a475d892a) (w 0x1dc62448462812b 0x1dce32985a31635 0x75e32084a703ad 0x27e28b815f013d)))) (q (q (q (w 0x5f23bbc0e708d1 0x99c142828701ba 0x56c4d7479d85b6 0x1eb600088a08f4b) (w 0x6d23d7c4fb0e95 0x283444f41b586f2 0x1f0e0ae87a28f6b 0x258a3e5c0cf13e1)) (q (w 0x20843e6c2e302ea 0x243a3edc89f0572 0x4bc265480d82ea 0x25622180949047) (w 0x294a3dac7db0f69 0x1f2e25088a10f96 0x14244cf86e71519 0x1b9e32584430a1e))) (q (q (w 0x243c3be8af11041 0x110c0ba89170312 0x2ff402080cf0916 0xa7c51b47db90d6) (w 0x4b40c18187024e 0x1f2c404815f029e 0x20cc606868702ea 0x33420387db0fa6)) (q (w 0x13744cf837b0efa 0x1204316847f08ce 0x11a40228c430dce 0x110c32583ff091e) (w 0x10643e1429f90d6 0x133409381530a7a 0x11a40228c4308ce 0x216c3258443091e))))) (q (q (q (q (w 0x221443587db07fe 0x12f425d437b853e 0xd54303847f0812 0xe641ca8247081e) (w 0x119c0ba87ef039a 0x155419b8553181a 0x123c23480451886 0xffc42d864b0886)) (q (w 0xdec035886b0fb6 0x21456187a28977 0x123c23483370976 0xffc42d864b0886) (w 0xa7c442886b0fb6 0x267a14fc37b00d6 0x20cc24184bd0806 0xa7c129865d06f7))) (q (q (w 0x11a423380451886 0x110c3da87d3091e 0xffc3ed886b0c96 0x1974221837a853f) (w 0x15fc204847c86f7 0x102423f43ff8cba 0x18cc06644bb880a 0x18e0318b1a8aab)) (q (w 0x18ce32e8379142d 0x1fd2373c4e30da9 0x3c45047c38a9e 0x21ac14f88790f97) (w 0x1bfc0bd429f8f6a 0x28ea37fc6450e72 0x1ed622c8457066e 0x14fa3e9c5091015)))) (q (q (q (w 0x7da3edc4230d96 0x267a0fbc63f0a9e 0xd243bb47f58a3a 0x169c36287ba8eef) (w 0x153c64085788f77 0x4343e2871a8af3 0x1443b86611642 0x21da417c4a90f9e)) (q (w 0x22343e28833117a 0x1504266882f0b1e 0x1f3c27a815f0202 0x20de21884a90fda) (w 0x14c60a8b931861 0x10e423988a706aa 0x1f143bd8bb710ee 0x144c43b48478f12))) (q (q (w 0x2232417c005105e 0xa64417858f108e 0x182a417c7ed106e 0x2c34390460b8d86) (w 0x3f424148378eaa 0xf541b68018908f 0xff41ee810487ab 0xd3460e4853897a)) (q (w 0x222626e810490ab 0x150c2a4842d1169 0x108c3d488068a93 0x1526255815f0a92) (w 0x15262a48909100d 0x11fa449c5d917f1 0x95429f811707f6 0x1b1c1b241178a1e)))))) (q (q (q (q (q (w 0x3f43c342558a92 0x201a2a4c10706cb 0x23f244dc6430f76 0x1eea453c1bb0cc6) (w 0x11bc2ef8643094e 0x1c6a2efc8a7100e 0x43e419810f0216 0x1fec24d82bf1135)) (q (w 0x14bc19045df8bbe 0x1b54082452f8d52 0x190e24e8a2f0f52 0x121c31186351311) (w 0x44e1be81128e37 0x20123ddc63f157d 0x1fd212ac7fd04aa 0x10ac5ab47f58a46))) (q (q (w 0x229e1aa8a809137 0x15c05588f91111 0x222624484430c96 0x1c36325870d0209) (w 0x13743e980c108cd 0x325446a87870e1a 0x153c319864b0faa 0x1fdc19385930cba)) (q (w 0x162c22184891112 0x1204261863a8c67 0x18ea062c0c1018a 0x11a425f837b018e) (w 0x192c22180c508ce 0x6d2063c54f0cba 0x17240bd41b58cba 0x41425fc99f06f7)))) (q (q (q (w 0x23543c380c7036a 0x164c2a787d5192a 0x162c3d587f7064e 0x214c1d044c38c96) (w 0x15a31dcaa106e6 0x10cc3c68157177a 0x163c3ea8165081e 0xd1c02b863b0ffe)) (q (w 0x15220abc58b0986 0x15542654165993e 0x11744cf851d025e 0x201a22fc44308be) (w 0x6d42c6845f03c6 0x325446a87870216 0x1fdc2c987d50b16 0x55c24583270a9e))) (q (q (w 0x55c31987fc82af 0x5600a80c682af 0x117e59f86f30701 0x1ff4261c7270d29) (w 0x192c10689b90ce6 0x132e1238606841b 0x15560888661090d 0x18ce39888530d55)) (q (w 0xf74319848f09d5 0x18ce398852b078e 0xfec319875d0ff9 0x33843fe46338e62) (w 0x1522319c6330f52 0x18ee24c8481030a 0x1f52355c66116b1 0xc9c2c985c70dfe))))) (q (q (q (q (w 0x126435546f38fee 0x14a4033837e8dff 0x18ce31988068e1b 0x202a429c3dd09dd) (w 0x18cc12a48898206 0x194431f8b8484ab 0x195424d8888916b 0x95667082549113)) (q (w 0x1954246844308f9 0x22ee2e5817a916f 0x32da230c73708c1 0x95402b48bd89ea) (w 0x1142a48c129197 0x19142e388cf03c6 0x201439885630892 0x2ba408248d38bbe))) (q (q (w 0x226c30682550842 0x276244dc5c70b16 0x103c219878d02b6 0x55c3fc8a330ffa) (w 0x23562ef88050e62 0x184427a856b1045 0x249417c887f0d52 0x1a2c4758551065e)) (q (w 0x126404481490a92 0x19cc22485d90f56 0x1f54401824503f2 0x17cc11f87ff0b1e) (w 0x235430383c711a6 0x1aec404858b0b8e 0x1cc40ab87f91136 0x23aa0a4c5df100a)))) (q (q (q (w 0x170c3c381d103ba 0x4442aa86350896 0x201439885c71006 0x126423f41d18bbe) (w 0xf542ec875b01de 0x52408284090f56 0x162c2e388d50c0e 0x226c35d88090fe2)) (q (w 0x7442ef88050e62 0x102c3ff858f0faa 0xf5408284090792 0x181c1c287ab0292) (w 0x201439885c711aa 0x18ea0a4c58b0bbe 0x1fc417c86a909ea 0x8fc12187d51596))) (q (q (w 0x153c0f185f30b1e 0xd0c31486370c6a 0x5241de85f10e3e 0x202446a86070bb2) (w 0x19142c5889b0d76 0x177c40287310b8e 0x147429181048293 0x1f542c781e283a3)) (q (w 0x20142e388030696 0x153c3ff41f98bbe 0x162c3ea820f0b1e 0x9160ad8320847f) (w 0x11e21e4c49d0ff9 0x56c3f8824505f2 0x121402c8364848b 0xf5408283a90812)))))))) (q (q (q (q (q (q (q (w 0x139c24884310f56 0xf2421887d10c06 0x7e42c587fd0dca 0x171c11f866d0cea) (w 0x201439887ab0c8a 0x4d20fcc1490bbe 0x7e4122813584ee 0x96c12f866d0f1a)) (q (w 0x171c0a48247047e 0x1cc43d5858b0c8a 0x4d20a4c5df100a 0x4d63d5866d04b6) (w 0x1cc43e884850f51 0x1ff20fcc5df100a 0x19d409a81f9048a 0x97c33685490f1a))) (q (q (w 0x201439887ab1006 0x91c2d485c70bbe 0x1fc454d8830826b 0x1ff42b9818f032e) (w 0x52424181f906aa 0x177c40287310932 0x201439887d50206 0x2ac4dc41f98bbe)) (q (w 0x177c402873100ae 0x153c0fc87fe847f 0x18bc31b86350a96 0x191409a820f0c52) (w 0x4d612385a90b8e 0x171c3228a510d29 0x18542a5856a83f3 0x1540cf8748841f)))) (q (q (q (w 0x83c2b785710baa 0x14e430683f10d42 0x11bc26686330a7a 0x16a42e38149070a) (w 0x1fe409a8a330ffa 0x23c43ff81bb047e 0x1fc42ef88050e62 0x2b3c03b81a480ab)) (q (w 0x15434a862f0cea 0x16a42e386450f56 0x156202ac7f105e2 0x67e3178acf14c6) (w 0x71c39088fb0099 0x80c21e845b039a 0x332c2b5833702ea 0x20043f985570ab2))) (q (q (w 0x13626687d50c8a 0x13d402686350dfd 0x7e451c84cd0a72 0x44402a87d5033e) (w 0xb0c17c82fb0fe2 0xc8416c880905e2 0x191439883230802 0x1ff40a485a90b8e)) (q (w 0x8fc3fc81351466 0x1ff2026c5df100a 0x4d4519805582b2 0x18545638c72833f) (w 0x17644a0856f0442 0xd541b986070ffe 0x14f427f88bd081e 0x1fcc26b8a5d1342))))) (q (q (q (q (w 0x52453983851002 0x201439884991012 0x67c02684010bbe 0x1fe409a8a330ffa) (w 0x1362e385a9047e 0x2d7209ac1031809 0x74423f41498106 0x1964552419f8206)) (q (w 0x7e62f48521034b 0x5fc19d802f08b1 0x6d62ca81b482ff 0xdaa107c2310d4d) (w 0x8861c88399009e 0x8c627f84110a69 0x8fe2a382550a85 0xf52122c37d17cd))) (q (q (w 0x211c55180cd098a 0x11941a087ab02ca 0x122c23386250c3a 0x232c0ef40cd8886) (w 0x1fdc245837500fa 0x77e0738a5882cb 0x1e1c0718b0708d1 0x148c0cf805906aa)) (q (w 0x26e427487f703be 0x1ac221804d0c8e 0x166403848f02ae 0x20c3c380e3019a) (w 0xe52066c7f702ca 0x187419b848306aa 0x47c221846708ca 0x123c0ab80cd00b2)))) (q (q (q (w 0x12f44cf405980d6 0x1e1c0718753012a 0x77c2418c0100ba 0x20143208655162a) (w 0x40c247844300b2 0x256323894280b3 0x123c22181d1100e 0x55e4d8878c819b)) (q (w 0x54c0ae84cd0ffa 0x1fdc093846714a6 0x171c1064165809a 0x1e1c60f8095020a) (w 0x201c0b280e701c6 0x16417c87650faa 0xd545df88090fe2 0x19743ff861d08fe))) (q (q (w 0x123c22180cd0902 0x33419240598206 0x57c11f405980b2 0x1642ef8804812b) (w 0x2c54060833080b3 0xc82060c8b71846 0x13440340cd840e 0x59635d8b24820b)) (q (w 0x1ac410f82431305 0x3043a9419f8ce2 0x306221848d1716 0x74632386bb033d) (w 0x119a0efc2f91071 0x166c03b42079516 0xf941a940778a9e 0xafc3f6403f807e)))))) (q (q (q (q (q (w 0x16141ce81f6841b 0x153c2d681d903ba 0xfbc1f141d98ca6 0xb2c108823683bb) (w 0x188430e8ae28423 0x1f0c57a855a846f 0xd546748aca8487 0x444240847f0c72)) (q (w 0x16fc286813a84ab 0x197c1bb81b084bf 0xb2e226894c8587 0x2da219dc44d12cd) (w 0xdf40d843418c9a 0xd3c00e41b18cbe 0x76326818b0032 0x19340c5834f0abd))) (q (q (w 0x61c175829686cb 0x43f042eb8c9a 0x61c627439d8fbe 0x267c2ab43c98c9a) (w 0x201400287fa87c7 0x192c1f143e58ff2 0xbf617e83ea87c7 0x267c1f1859d03ed)) (q (w 0x22ea0fbc5970a9e 0xe321f7c64b068e 0xcbc548440182be 0x30ac39c440b8662) (w 0x2462226c5c702f6 0x2582233ca5d1666 0x165c2bc44798c26 0x171c2d481fa8917)))) (q (q (q (w 0x14d63258b8683f7 0x6ca257c7d3095d 0x103432f805f047a 0xa6a2a1c57f0b06) (w 0x1394412429b8c7a 0x122e2b1848a8a8f 0x2ae22a4c51d1111 0x19142f845518952)) (q (w 0x15be0b087e88ad7 0x292061c64b0185 0x1aec56b40a58c9a 0x15ce22588468ae3) (w 0x2b622bcc01714f5 0x18fc16a45838c8a 0x96293802485ab 0xffa2c2c6270b41))) (q (q (w 0x197408743ff86f2 0x16762dc873c821f 0xda2194c5a90651 0x163c51243698d06) (w 0x2d632580b48b43 0x92a20dc5170835 0x30045a941ed83da 0xc6e31f831a8497)) (q (w 0x4720f6c1ed18e5 0x1634446411d800e 0x10c430545c390b2 0x203c2c688168bab) (w 0x3bc0af81688be3 0xcdc49789e5019e 0x5a63a383b506aa 0xbf62e482fd0e3d))))) (q (q (q (q (w 0xad44038169105d 0x97c2a046218002 0x45d6880684bf 0x57c12f4625866e) (w 0x115c26682fd0952 0x10e400086250e8a 0xc8212fc1690862 0xbe4312c25102aa)) (q (w 0x3e460287a10c67 0x1e243bd80e10952 0xdbc2a140f98002 0x150e21885e50a2e) (w 0x207a31dc34306f5 0x5a400087ed01f2 0x162c2a789a70c42 0x14a207cc25f000a))) (q (q (w 0x8c00f80190662 0x162c2a1825f951a 0x5c0b4854f000a 0x8d423a454381f2) (w 0x2282310c6070b02 0x18ec30e86210bc6 0x162c00085430b92 0x5a42a78431000a)) (q (w 0x178c664454381f2 0x172417e84cd0dd2 0x197c52f825f0686 0x162c21c8543056a) (w 0x5a42a78431000a 0x2b9a0b4c0f9002e 0x1eb417ec6c30cee 0x24ba07cc0f902d2)))) (q (q (q (w 0xe0c19b80650ec2 0x12a40448747076a 0x163c446416988de 0x400281690fda) (w 0x296a1dac3c701f2 0xef427842c5858a 0x12a40b4815f0b7e 0x163c3f683b508a2)) (q (w 0x400280f9111a 0x5a632d82c481f3 0x18bc4dd82350b01 0x10b412f42c58cae) (w 0x178c17e82150846 0x7cc36186990b16 0x231415786b083e7 0x19dc28581e10372))) (q (q (w 0xd4c00980190072 0x6043068423085a 0x2d8c12d85cb0a0a 0x1b0c2c581f103e6) (w 0x5c28c81688373 0x1407c81b90d86 0x5c137416988a2 0x108c20641f18d86)) (q (w 0x5c36886b283e7 0x11440dc85190d86 0x1b4212fc00501f2 0x11440dc826f802e) (w 0x243a157c00501f2 0x5d40c1832701b6 0x5a42f88b63064f 0x146422881b903e2))))))) (q (q (q (q (q (q (w 0x2cda1dac00501f2 0xd4c01c85f70026 0x18a41da8b670ab2 0x162c1578a5b0c3a) (w 0x2d8c0b486c3002e 0x11440dc851903e2 0x97c2f580f9000a 0x10b40af85448073)) (q (w 0x97e28c80390d86 0x97c1f083270ab5 0x2d8c2f880390b92 0x6e40b4851903e2) (w 0x3e4002858b08a2 0x1cbc0c1816a8073 0x31ba0b4c54f0c9a 0x8a4497416b8002))) (q (q (w 0x99438b832d0012 0x10e46488299006e 0x6e619c8bac8013 0x1d445cb86690776) (w 0x12421c8c910012 0x225414c80370376 0x158c00080f910b2 0x201c01c87ad02d6)) (q (w 0x162c000845102d2 0x5a600980f9000a 0x5ae42c85930fd9 0x164c3eb82b50fa9) (w 0x5a40b541f188d6 0x5a6002800101f2 0x1de41dd8501041d 0x201c00481b91386)))) (q (q (q (w 0x210c44a85630576 0xe44508c910b26 0x5ac3e4881f06be 0x142c5854f08de) (w 0x442c843902d2 0x407c85c301f2 0x19ac3c04009800a 0x328a01cc3310666)) (q (w 0x166447940f9882a 0x2dfa0b4c65d0a9e 0xe6c31041b98d92 0x19742bf818b0306) (w 0x16540bd88cf0a9e 0x169c61441838c9a 0x144c2fe8a2c841f 0x400788608453))) (q (q (w 0x11f4214838084bf 0x189c1de853f015e 0x3c3ef40af8c62 0x84c09d42af8fda) (w 0x1b0c0a68bfb0dce 0x84e28c815f0942 0x11fc006857d0de1 0x1bfc24c86310c72)) (q (w 0x4ea193c5250202 0xcb630f86770c76 0x1254434800910ed 0x12ac45a435f8942) (w 0x103628686d8876b 0x2232235c5b70561 0xe2426484f19962 0x201c17c820d0a56))))) (q (q (q (q (w 0xed2106c4ab057a 0x207c10688a10d82 0x2f84403420d8572 0x4ea280c2bd076b) (w 0x40c43b4505885a 0x11e623c86a48a1b 0x2c62117c22f0289 0x126409a45438932)) (q (w 0x834004889c826b 0x15f45d088828afb 0x3843bd45b79142 0xaec1da40e581ca) (w 0x3423a43b598de 0x11cc27a832d0ed2 0x153c2948bd106aa 0x163c44686570bc6))) (q (q (w 0x16dc1da87ed02d6 0x10e444e80050b16 0xae440f8501001b 0x15f4422432d801a) (w 0xdfc58d43b5900e 0x10e606789e086ff 0x1ac2239c0831799 0x243a280c6770a3e)) (q (w 0x1dea2bec963114a 0x18a2dbc07f00f2 0x197428e84870aaa 0x1044a745bf8892) (w 0xddc09d877b088a 0x11cc1d583a70842 0xd1c41684a50312 0xcb4434864b0c76)))) (q (q (q (w 0x1fb42c7888d0bef 0x14d22fec58b02d6 0x4ec13b867b088a 0x197c54f8a5f0402) (w 0x18ec1f7854f0f9e 0x10ac1d243ef8c96 0x16c2df813b0686 0x5a41b986699636)) (q (w 0x162c2a7865d036a 0x163c44685fd10ee 0xe82335c16b0fda 0x19b61a1842b0932) (w 0x19b409d84490141 0x21dc1b981b50cd6 0x5ac2c7888d0bfa 0x16fa0b5c7ed0b16))) (q (q (w 0x1ac12145bf8a9e 0xd0c21585c9074a 0x3443b85bf0276 0x197c1f78a5f10d2) (w 0x153c0b586630fda 0x6d432e8668801b 0x36006854f02d2 0x34121c5f710ed)) (q (w 0x341b98242801b 0x41c07e877a801b 0x59c188856e8487 0x1b8c42a813b025a) (w 0x16dc5ed838d088e 0x57c09382b5086a 0xbe410988a0825b 0xd7c096421385e2)))))) (q (q (q (q (q (w 0x4b607482bd113a 0x84c09686250f41 0x84e15d87ed187e 0xbe445085e30ac1) (w 0x2614446862505e2 0x1fb461f807304a2 0xaec15e889d10b2 0x7cc30c82c88623)) (q (w 0x26c28b82a50bb2 0x228409d82f91166 0x27ac5ed838d09c6 0x21dc18887a1086a) (w 0x84c07780f50206 0x22741af80e9187e 0x2fb20f9c15f057a 0x51420385510bfe))) (q (q (w 0x138c1a480810276 0x3d408c89eb03e6 0x3a421a812d071a 0x57c15e889d06be) (w 0x2f6c31988a08103 0x1e840f9835f0862 0xaec3f68c3f0102 0x20644182bd113a)) (q (w 0x11a2096c35101e9 0x193c074812d096a 0x244277412d81ea 0x11a42328047088a) (w 0xa3c3d287a106a2 0x46407a812d05b2 0x1fb4295864f01d2 0x2b4a023c0810576)))) (q (q (q (w 0x193c22386e3025e 0x14f409e80a88123 0x31dc0ad82510f4a 0x1ac04885b70f42) (w 0x14ac0748047024e 0x2a615d80810fda 0x3a4093809108e5 0x24605480810a56)) (q (w 0x11dc1aa81c10745 0x3ac43b8437088a 0x46407a81030692 0x246054809101de) (w 0x14ec25984d90f5d 0xa7448c40a98a7a 0x2a420b841301d7 0xb7441c897905ee))) (q (q (w 0x210c44a832305ca 0x1fb412881530102 0x2440ae87a10576 0x5ac6614091987e) (w 0xd5444682bb0fda 0xc9423f865d103e 0x152425e80c9113a 0x110c5df8ad31142)) (q (w 0x11c04888771242 0x204295864f01d2 0x92420880ea808f 0x2ccc19082dd0152) (w 0x5645e9829512f2 0x30fc42188950123 0x2164040848f10ee 0x11c15d87ed094a))))) (q (q (q (q (w 0x1c4126898481d7 0x17843b786d30e32 0x8745108c4d07f2 0x3d61ae8197143e) (w 0xbcc4508657111a 0x225407582f905ee 0x30fc24788771086 0x1fb4252885902d6)) (q (w 0x11c253889d0576 0xbdc17c80f48233 0x165423a40f585e6 0x18bc44688a10bc6) (w 0x2284178888d1592 0x2b24317809d05f2 0x53c45080f5111a 0x210c44a82f105f2))) (q (q (w 0x1fb442c887702d6 0x225408c8091113a 0x48c08d82b51086 0x2042478877187e) (w 0xaec3f684a510b2 0x2462048c047094e 0xa5429c841109a2 0xf440ac89790152)) (q (w 0x2284293851f0276 0x3ac17c82f705e6 0xaec3f6809109ea 0x2044218895187e) (w 0x123c43b84a510b2 0xcb42864047808e 0xc4a040c04710d2 0x116c22b843b087a)))) (q (q (q (w 0x276661888c8123 0x23d432e83730b11 0x63c0cb85d9111a 0x272054c97d0d52) (w 0x13d423f835506e6 0x21dc24c80810152 0xaec3f6816b065a 0x27617c804710d2)) (q (w 0x18d409d85c906c9 0x20cc1bc84811016 0xd54661888d0cba 0xcb443b87cf08fe) (w 0x21a415d816b0fda 0x165451140a9808e 0xcb443b865d0bb2 0x1aa40c78197111a))) (q (q (w 0x1fb405484f512fa 0xbe402388690576 0xa5423340a99142 0x2d140ac84ff0eaa) (w 0x12544418a6501d7 0x21dc42188950152 0x21a415d87ed065a 0x27442c82f9008e)) (q (w 0xcb443b81031142 0x32e204ec04710d2 0x21a2054c7a118ee 0x27461f40f589ae) (w 0x10dc4fa8b44813b 0xcb443b81210872 0x72208cc04710d2 0x34c06c838f06e2))))))))) (q (q (q (q (q (q (q (q (w 0x10ec25c8a6f02fe 0x92438e874b0e0e 0xa544bc82dd0822 0x2f4c29e80f90642) (w 0x22545a284d702b2 0x30fc3f6827f1086 0x11c43482bb02d6 0x4ec453839081b3)) (q (w 0x21dc1e884150672 0x6cc299411b865a 0x22343d080970132 0xfc41cb85a100e6) (w 0xa643f683f507f2 0xaec0b5809d187e 0xcb443b8103029e 0x364178804710d2))) (q (q (w 0x2542039c4f51106 0x90438d84870bf2 0x6cc29985c90702 0x266c63b80970132) (w 0x12c421d84cf0276 0x53c08d807311b2 0x225427a8103004a 0x21dc32c86991086)) (q (w 0x30fc14c8385065a 0x21a415d816b013a 0x220c06c82f1008e 0x11c5a2886880e7) (w 0x2232039c88300e6 0x11cc1288bb7130a 0x254c09387a100d6 0x216424c80810232)))) (q (q (q (w 0x21dc4418c3f00e6 0x11c43487ed065a 0x2932039c09d0576 0x26624a80fd0896) (w 0x125448280e5024d 0x274039809908e6 0x11c434832d10ee 0x1b0c35640d98102)) (q (w 0x293431885110976 0x1cc32c84950102 0x21a41968877013a 0xd9404540e5808e) (w 0xaec09384c70b6e 0x293431a80d90132 0x1f4c072813b1936 0x27428886590102))) (q (q (w 0x21a41968877092a 0x157a045c073008e 0x33c22c83370526 0x18d421b86230116) (w 0x39409d8c9b149a 0x144432c80810fa6 0xcb443b8495013a 0x1ce039804710d2)) (q (w 0x1cc040c2bd1139 0x12c06986ce80e7 0x12e4537869700de 0x23640cb898506aa) (w 0x20dc446847f1882 0x26842d4800d09ea 0xe1424c84170826 0x2a429e82dd05ca))))) (q (q (q (q (w 0x1e8426b82510646 0x57c081815d1106 0x21dc13f8843112a 0x1cc0a987ed065a) (w 0xaec0b5804710d2 0x10c45ed400d8102 0x1be4d18396808f 0x79a039c9ef0549)) (q (w 0x18fc107408184ba 0x276311846a8117 0xf543c3842b0689 0x202c225814906ea) (w 0x2a63d5848108fe 0x26ca069c6171509 0x1a4438640d98b5a 0x466208853a81cb))) (q (q (w 0x2e2208dc64b119d 0x1e42090c3790a1e 0x1cc409087a90b06 0x201c0dd85df100a) (w 0x56453841238ffa 0x1343fb80eb81d6 0x1fe43f98801100e 0x48e0918809009b)) (q (w 0x164096c731100d 0x177c4028123027b 0x201a091c299124a 0x48c186812317fe) (w 0x56e15b81b68247 0xa020b5c5a90151 0x5740ab417f899a 0x56c3ac415782a6)))) (q (q (q (w 0x17ac1c085550c72 0x15520adc5250bd2 0x941c086b70c62 0xa0c3c6809702b6) (w 0x4040bf8157029e 0x2024292830d0cc2 0x252012c123070a 0x25629286c3092a)) (q (w 0x126419385b50151 0x2543fe80250fee 0x198408088090a4a 0x404330816a804b) (w 0x25e07587d4812b 0x1fdc01287f31002 0x177c22883e5012a 0xadc04b4095856e))) (q (q (w 0x1ff404a84990fee 0xf9401287f31002 0x201a012c5df08a2 0x12540af823f0d92) (w 0x177c22883e5004a 0x144c5a287fc804b 0x11441f2802509ea 0x163c49240258bbe)) (q (w 0xa642ef8805004a 0x1fe2012c1230ffe 0x177c4028025027a 0x88c1138574804b) (w 0x25e29685ae812b 0xed2054c0590e61 0x20143fc87fb0e62 0xbdc36d40eb8bbe)))))) (q (q (q (q (q (w 0x13602687d48247 0x175c35d857714f1 0x13440486710d76 0x1363fe80eb100e) (w 0x3ae30c843d18b1 0x201c2ef80a91009 0xbe43f8404d809a 0x2abc18940a9804a)) (q (w 0x9b4189413d8172 0x4f415482a5033a 0x78c2ab858d0a96 0x231c19b85ab0c8a) (w 0x1fc4400845708aa 0x20143fc804d004a 0xcaa09ec8070bbe 0xe441ca84150052))) (q (q (w 0x15b452187fe82af 0x25c20adc18f06aa 0x2004379858d07a2 0x1fdc2ef88050fe6) (w 0x5ac0ad815682d7 0x8b402883130122 0x10f415182a50d4a 0x200409e86190c22)) (q (w 0x4143fb82310ff2 0x1fc43fe805914ca 0x135c0548807004a 0x4b43fe80590ff2) (w 0x132012c5df100a 0x1ff401288090af6 0x57c012c055100e 0x1b2424a8642809b)))) (q (q (q (w 0x942ef88050e62 0xaa2012c04d100e 0x65c2c78cc315fe 0x101c138404d85f2) (w 0x1665a2886c80ab 0x1822048c5151455 0x17a421186b30422 0x137c2738aed0a2a)) (q (w 0x1ef43e885c71472 0x2ffc43740a98ce2 0x137c2738aec820b 0xbe40cb8478825b) (w 0x153c2ca8340827b 0x56e364893882af 0x21609380850581 0x920b5c52114f9))) (q (q (w 0x41c122417f856a 0x21dc1968868820f 0x2594020855c83c7 0x128c2d98347129e) (w 0x79e2f1848a8083 0x17740cd89ad0465 0x202a0cdc2ff0456 0x21aa0f9c6590a36)) (q (w 0x2182107c8790012 0x92109c86f0012 0xf5424342278772 0x8ce12f886e8457) (w 0x91211fc72910d9 0x207a120c37d00c6 0x129c122c4c90d8a 0x9c424d813284e3))))) (q (q (q (q (w 0x11345c84245848a 0xb5203bc0770b0a 0x1a640f34271889a 0x916122881e83cf) (w 0x8a138c63f04e1 0xae412242818676 0x9dc4e28018848b 0x332c100818d0b92)) (q (w 0xad61a7801884ef 0x1502164c20d1105 0xbfe2898111095e 0xea2117c431045d) (w 0x1dcc02d83118bf6 0x153c1228299142a 0xc9e3d688788627 0x9c2195c5f50ab1))) (q (q (w 0x6ec45084510d8a 0x9c415f87ee84e3 0xcee15e802484e3 0x36423881d90621) (w 0x168c24b83730916 0xa64329832704e2 0xcac26440d9848a 0xa7c2a785970916)) (q (w 0x129c06c886b0c82 0x132206cc0d910d6 0x123423141d98712 0x92138c6410886) (w 0x14408e42bb8576 0xedc4d28289023b 0xa8a188c26505f2 0x47613282a5023a)))) (q (q (q (w 0xc9e26486b90711 0xc9c24d84ad01c9 0xc9e13285c481cb 0x126c15e813710d9) (w 0x39607282c90536 0x39450184ab03b1 0x7660818a9481cb 0xcba184c0190611)) (q (w 0x9041ff899f018a 0x110c13887530ace 0xa6432986631516 0x153c31f82bf048a) (w 0x28f418540c58b2e 0x14d414686948617 0xa3633984e1088a 0xcae07285e516ed))) (q (q (w 0x110c34283e703ad 0x14ac062899f07c6 0x165c2a7801701ca 0x31624d84c908de) (w 0x126c062829b10d1 0x31f442e40c58656 0x17640f380d905f2 0x75e12280e516ee)) (q (w 0x7c0eb82bd03ed 0x194c062837f0026 0xcac15f82450532 0x161a062c5970a9e) (w 0x2db41f081d7857a 0xafc0f1866f0ba6 0x7de06284510656 0xd3c1218bd71065))))))) (q (q (q (q (q (q (w 0xbe400b829b06f6 0x18fc0f380d9048a 0x126c0728b770bb2 0x90c184813a8487) (w 0x31422881f7057a 0xafc195854f0b2e 0x4ec18d866e818b 0x132418984050c76)) (q (w 0x18fc2a78b7708e2 0xafc12282990ca6 0x12b415e85a301ca 0x111402040c5818a) (w 0x10414d81e28083 0x12b4062854f057a 0x31f443b4041857e 0x79c06c82f90536))) (q (q (w 0x9140728b770bb2 0xd4c2e38b6c81b3 0x4c06c84a703c6 0xa64329804106fe) (w 0xf041e38245057e 0x4e2cb854f018a 0x11456080c706a5 0x9042fa855916da)) (q (w 0x126c23884490992 0x153c2cb8b770026 0x194c06283c10c7e 0x39415f82450532) (w 0x1ae40cf4013802e 0x107c23d80be8083 0x28f41d340bf8852 0x6459540c586ee)))) (q (q (q (w 0x366031847e818f 0x18e1bc80630975 0x3c206cc67f01b1 0x3962f285e70a8e) (w 0xa02063c01f018d 0x136c04e40f184f6 0x120204ec61f0562 0x48a085c44b0216)) (q (w 0x1841c1412385e6 0x3063fa80c080c3 0x1baa0f3c3511411 0x12640ec41f78a4e) (w 0x6d45b1424186da 0xc8404a88de8487 0xd1c05a409597a6 0x167c2ea40b5894a))) (q (q (w 0x110c52987ec848b 0x1b5213dc835091e 0xa0651785c109ce 0x56a14dc50f0fb5) (w 0x267c0bd415b885a 0x1aba158c64b0b8e 0x46215ec5eb1202 0xf5454a430989f6)) (q (w 0xc4e3d380c90b82 0xc6e1e3851b08bd 0x92195c5230b81 0x24cc0de427584ea) (w 0x6f618f8323044a 0x218a112c64b097d 0x25b21a0c895001e 0xd1663e88a90ada))))) (q (q (q (q (w 0x92074c0e90049 0x19340124297852e 0x3b613f80ec8693 0x92070c0e10049) (w 0xa4c01242918522 0xd3e32480248527 0x921afc64f0049 0xba4012427384e6)) (q (w 0x61e0c3802485d3 0xb020c5c18b0049 0x9fc0c642c184fe 0xa3e1478024831b) (w 0x921b8c9ff0049 0xc1401242d385a6 0xdde4fc8024860b 0x921bfc3ad0049))) (q (q (w 0xec4012438195d6 0xe2656d80248707 0x921c6c44f0049 0x2fbc01243a58dda) (w 0xec64158024875b 0x5021dac6e30049 0x2484012414184fe 0xf0613f8c448773)) (q (w 0x921e3c27f1925 0x9fc38243e59316 0x10163a6802487df 0x160a194c3290049) (w 0x9fc09b441184fe 0xda613f8368826f 0x1572052c0a50049 0x24c012441384fe)))) (q (q (q (w 0x105e5f280248127 0x921b2c3650049 0xbac012401d803a 0xf261e4802485d7) (w 0x920c1c1830049 0x9fc13b400d801a 0x21613f808484ef 0x920abc1570049)) (q (w 0x394012428d851a 0x2d613f80b4804b 0x396433801310c1 0xa2a13fc4950635) (w 0x21d206ec0dd1036 0x283c09f431b8572 0x4437413f8b02 0x14445c140e581ca))) (q (q (w 0x110c32580fe8853 0x39c4fb44398912 0x2f4c14a8cde888f 0x4ea224c1590e96) (w 0x139426e84e30156 0x139c1ea444f80ae 0x228c425445789be 0xd7406982a288bf)) (q (w 0x34e0cb858f1096 0xbc417c82a110d5 0xcb6000832c8543 0x155a12cc2590c11) (w 0x11961a185c90b52 0x21d2233c1230f61 0x844302446b857e 0x22ac634421193ce)))))) (q (q (q (q (q (w 0x28e42d382d9061e 0x21d443c86b90ce2 0x269418d881304ca 0x21bc18d8813032e) (w 0x11ac3f088750026 0xc3e43a833b10ee 0xaa4029826d01ed 0x65c2c78aad12c2)) (q (w 0xbe438e859d0dee 0xc6e28f8aec80a7 0x52425285a90755 0x11ae1a38189002e) (w 0x214a238c3fb0031 0x111400b846b017e 0x13444e840bf8312 0x2fc2d480b488e7))) (q (q (w 0xf7c1fd80c6816b 0x192c2d888ef074e 0x111431a84a5068e 0x11ac0c480170292) (w 0x5042b58470817f 0x2d42d48635074e 0x11ac0a484a5068e 0x2fc0c48445002e)) (q (w 0xf7421080c6816b 0x111423580b5071a 0x166404640b58312 0xe8403e8330811b) (w 0x54c03040bf8756 0x13841ba83d30a7a 0x2341d384bd0982 0x11441c2807d003e)))) (q (q (q (w 0x30c1ee840f099a 0x1ddc2d480bf0842 0x2d400b81890c96 0xfba030c347094a) (w 0xcd41d384ef0112 0x10c403083310796 0x1ddc2d480bf07ba 0x129405a83710186)) (q (w 0xd1c32580170312 0x19603282b280c3 0x132a046c62915dd 0xb8c1f240b58bb2) (w 0x1e9c5be82f1063e 0x2fe00787eb02b2 0x1ec18f82e311f9 0x2fe0078159017e))) (q (q (w 0x1fac5be816503ed 0xc34000839d055e 0xcb415740c38fc2 0x90c11285c0818f) (w 0xb04074414196c6 0x331c289827b098e 0x54e244866302be 0x31e0a980c70fc1)) (q (w 0x1b820a9c6c31765 0x3c3f6404f809e 0x7de3258c0c8313 0x2822121c51d0655) (w 0x18740358395066e 0x1fba13dc12706aa 0x5043f042af977e 0x2543f241418312))))) (q (q (q (q (w 0xc9432e835500f6 0x90c60081d90e96 0xcdc1f08565165a 0x1fb422182d30772) (w 0x29c434c8b33091e 0x1f743f3810302b2 0x1f843ec80c70fc6 0x24340de40958312)) (q (w 0xb8c0ac8a711772 0x33c60682428567 0xc7c03d82b30d56 0x1f9c34c809505c6) (w 0x1fb432384430fb2 0x2ccc0c487e1091e 0x31c3f187dd02b2 0x2560c487e1055e))) (q (q (w 0x22c434a83690519 0x1ce42a784e10ce6 0x2d8c0a085c70cba 0x1f843f686470b16) (w 0x159204ac0950312 0x1fb40c487e10156 0x6243f08057012a 0x159407f4057812a)) (q (w 0x110c320851d0a46 0x2e3c02b87eb091a 0x1fac32a848d0886 0x2e5204ac7ed00ae) (w 0x15c3f586cb093e 0x15c3f5820d09ca 0x1fb406180be8157 0x2ac3f180950fc2)))) (q (q (q (w 0x1b1458882d4817f 0x15c3f581590fda 0x1f8c04a80bf13fa 0x194402040958156) (w 0xff420486028083 0x169c2e382d50aca 0x15c3f586c5012a 0xb6c47340578fda)) (q (w 0x2ae0eb87ec812b 0x2fe02b8b450fbd 0x2d2c347863111ed 0x171c05f87e30d92) (w 0xcb43f687e10c8a 0xc4a05fc0570fbe 0x67a061c4990206 0x191435e86590a22))) (q (q (w 0x31e02b87a7073a 0x1fb207fc6c90a89 0x258a0a0c7ef014e 0x286458d4189840a) (w 0x2c7200dc65d0036 0xf6c18541c18382 0x6c0e0876d018a 0x2c32e85990a9e)) (q (w 0x16642df400b86e6 0x1264005401b86e6 0x124591400b8036 0x11bc1aa836b090e) (w 0x7c200dc65d0ac6 0x1fac025875b112e 0x31602b87df0026 0x9c0148159123d)))))))) (q (q (q (q (q (q (w 0x1f6405b812b0dae 0x3da013c0570fbe 0x10dc3ad84590172 0xdf40d884870fae) (w 0xe4c06280270eda 0x19742b1846f0442 0x1bd43a7833714aa 0x1d0400d872d0e02)) (q (w 0x40c1a983d10e56 0x171c2ab8739008a 0x1f7c3f387d909f2 0x153c00587dd00ae) (w 0x13d427f87ed0c8a 0x9da00dc7a7017e 0x1ec66f817f0406 0x14b422a86110d4a))) (q (q (w 0xd4c1e88b0d0036 0x1ce42ab8045066e 0x1a640da85e70b8e 0x2fc3ec87a70fce) (w 0x191402b87df0cba 0x153c00587ed0bb2 0x6c2f187ee8037 0x9e0bf81828037)) (q (w 0xcdc26b845b01b6 0x6c2a786450aae 0x171c02b87df0fda 0x171c3f6401b8fda) (w 0x188424a810c816f 0x15640228ac10736 0x2fc27a80b70aae 0x15fc00d87e300ae)))) (q (q (q (w 0x11632e854f1952 0x1fb205bc4950d55 0x1e42022c0450c8a 0x6c3f187ed0822) (w 0x32343e9801c818b 0x18c1be875b01de 0x153c3d3849501b2 0x5fc3eb85d90cba)) (q (w 0x2fc27a80c70fde 0x11400d87e30016 0x2e2ca87ed018a 0x171c34a822303e9) (w 0x1fb43338bdd0c8a 0x1f942ee82fb0d4a 0x199c261401b8016 0x135c0a1401d8d4a))) (q (q (w 0x1e2c0ae814d0252 0x3e448c8209049e 0x1f7c3ec87e7062e 0xe7c08882f100ae) (w 0x63c173404585b2 0x1a543188acf0aaa 0xbc403d8111008a 0x163434c8a55003a)) (q (w 0xe4200ec7e50fd6 0xc7a022c339082a 0x11448c8159019a 0x1f9c081848706aa) (w 0x1f942c684f50fb2 0x13fc27c80570fbe 0x1fac31886270d42 0x3ac180896080c7))))) (q (q (q (q (w 0x7943ce892504d6 0x2c3c38486f700c6 0x121c1aa8045161a 0x1f9c31386310206) (w 0x163423784f50fb2 0x15c3ef87e50fd6 0x1a8426186a10d36 0x13fc27c84f5003a)) (q (w 0x11606d82ec803b 0x163400d801d017d 0x2c3f280ab0fd6 0x1ed200dc5c70c8a) (w 0x7606d8bdf0c32 0x11f429f80af0d0d 0x1a3c33984950c62 0x6c3f186c90fa2))) (q (q (w 0xe1405f84f50b8e 0x30a00dc7ed0016 0x1a54313862f08ca 0x191400d87dd0b8e) (w 0x2ec2031c2d90fda 0x126412a40ab8d92 0xbc4350807b0cc2 0x1a6427a8531063e)) (q (w 0x5644ec40af8fba 0x18c05587e3015e 0x2c3f280bf09ea 0x15c3ef801b0fba) (w 0x2ac3f6400b8fda 0xc8405a86a480c7 0x19cc232822a8157 0x2be322862f0c62)))) (q (q (q (w 0xc8c0f683d10185 0x444057869505b2 0x1e9c03d82f50cc2 0x1fb42e386450d32) (w 0x1f8c27c84ff02b2 0x1f7405f84f500c6 0x2be3f387d90036 0x2bc18f802d0155)) (q (w 0x171c322858b081e 0x18c3f181590fda 0x6c3ee80bf09ea 0x1f8c0ac89d90016) (w 0x13d402b87df00c6 0x50400d87dd017e 0x6e19687e08017 0x2e02b87df0016))) (q (q (w 0x15c3ef808b0035 0x137c0af82808037 0x243f084950016 0x1fb436480570fbe) (w 0x2de200dc01b0fd6 0xcc0be843b0672 0x2604028846c805b 0x171c15e830480a3)) (q (w 0x14f420786bb1472 0x2c26687a702b2 0x1fb4338801b0fc6 0x1f7c19687e10cb2) (w 0xb8c176406380ae 0x15c3ef80ab81b6 0x18e00584cd00c6 0x26ac22d82310059)))))) (q (q (q (q (q (w 0x36c4e082ed0416 0x2c26687d90fce 0x1f7c3ee801b0fc6 0xb603187ef00ae) (w 0x3e2057ccdf17a5 0x1f7400d87e302b2 0x237a05ac0570fbe 0x1d9c5868321135a)) (q (w 0x2d40ac8b4505f2 0xb43ec87e7124a 0x18c3f7801b0fc6 0xf6200dc0570fbe) (w 0xc8417282dd135a 0x1f9c3eb807b0ece 0x13fc53886990fb2 0x56402b87df1342))) (q (q (w 0x56444b853d02fe 0x2c26680570fbe 0x246a016c01b070a 0xf841b2855f01b6) (w 0x18d4275876d07ce 0x1aac0f98b21021a 0x6c3ef84990212 0x2c2768645073a)) (q (w 0x1fbc4d084f500ae 0x15c29587df005a 0x2f84194406382b2 0x1e9c27680630fae) (w 0x1fbc295801b0016 0xb602b87df005a 0x1f7a031c99d052d 0x1db202bc057065a)))) (q (q (q (w 0x107c24280fd075e 0x139c26f84570b82 0x23c248800b0f4e 0x15c3f0802d0fc6) (w 0x24b2005c7ed0036 0x151c483401b89ce 0x94119402d8e16 0x34c36484350c12)) (q (w 0x1ee412383171192 0x1a2012c001001e 0xa5c1d88115023e 0x1cc16c826306aa) (w 0x63c150831d054a 0x26140e581750466 0x40078025039a 0x2e34150823280af))) (q (q (w 0x4007826508da 0x55402b879480d3 0x164c322838500d2 0x8ca02bc00f0002) (w 0x7344c281750e72 0x26642be40698b26 0x92418c8317004a 0xe1414c803700d2)) (q (w 0x15c07980010682 0x940aa8794804b 0x8ca012c001001e 0x18342ec8595039e) (w 0x1e5436484350c12 0x3c12382511192 0x1a7a02bc0010b26 0x8cc35e851906ba))))) (q (q (w 0x3c17c82a1041e 0x68a034c0010b26 0x1c2446f82e50322 0x1b401686dd026e) (w 0x9416c823300e2 0x1c4c190831d01a6 0xdc2c9805700d2 0x19141c2852b0532)) (w 0x960008341001e 0xb402bc1370575 0x14ac150831d05b2 0xb6000800f0c8a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,66527433515093),(3,67),(4,123703179010133),(5,1376296),(6,2064436),(7,139102516093015),(8,257522661221307970811783872528),(9,2040039),(10,69823546729544850930417811),(11,163),(12,119860593524869),(13,1153060607928934588),(14,140754467594293),(15,119860593524871),(16,17114833084),(17,119860593524883),(18,626465669851507188926289207337),(19,8781713155605829156916),(22,626467483646281171966412382256),(27,1491011),(28,65289927088805083517845558),(29,66800826099900788803485832),(31,116561655931021),(32,77078356174464369454448802),(34,50583239622709),(35,140202833805513),(38,549710667369640007405794680873),(39,15089756444153048276996),(40,34088551882759),(41,172883549220882921580418963362592489570345),(42,126457260597391),(43,9372085527155112149079),(44,1008923970584100949),(48,1745097),(49,604171565252566992884712636468),(50,9076694405056833142919),(51,17114652807),(55,468416697343721480),(58,1315075283132653589),(59,633901773675256882089491243170),(64,102266460979345),(66,614083548195143307569361199157),(69,16711950551),(70,1148548762098712766),(71,123709488177287),(72,9445881507353825239200),(73,4706091022844227415662246226894900),(74,3959857172),(75,144297005506052080687230254271076388880450),(76,140202833797267),(78,5192928282312841019316481390469320),(79,15101190279),(80,1040449725517078711),(81,549707644132965457773498335366),(82,1062973771168653364),(83,17114833116),(84,9445881522747592065110),(85,6174711861),(86,4464607518428148318249),(87,14905541226990620082220),(89,7181353014),(91,1013431976379170999),(93,981897982156128310),(96,9187469458837174001826),(100,1108005919353659542),(101,14161494171),(110,46733271146501),(111,9999671349),(112,10000425012),(114,9335088446873300566118),(116,14295408692),(118,954845044417790005),(120,74357940935334443680751763),(122,138552692973661),(124,436895898267099168),(125,123151745204276),(127,9335065933273747816608),(130,9408979005958091751510),(131,1040450275608510599),(133,1108007568621101203),(134,999917878961954963),(135,8523395679932774629508),(137,8523368657785120546951),(139,9445746396616225120463),(140,436900846203641888),(141,129757875970212),(142,3173222820734921252885),(144,1040455223410811063),(145,1751958533391704108),(146,544994385696464934),(150,9335065932723589333078),(153,1139528367697477686),(154,118210990080145),(155,9372085527150213128245),(156,1148556999710720032),(157,138553096519884),(158,572017632728244265),(159,5192905996973802632397758341185702),(162,8560302678878136598664),(164,950370033166598281),(165,549710667369788644338594611334),(168,9076622340864584368191),(169,140202833731774),(171,15503564852),(173,1139534415682797773),(178,140204712829133),(179,936860884424458385),(180,127008023060646),(181,9408956492909435781240),(182,5704810549),(183,127007083225174),(184,13221142581),(185,14647097636781151133702),(188,1153061709118496958),(189,134156258173124),(190,1315075283132653572),(191,1499188),(193,71939794170722952454520884),(195,11611185204),(196,270246217769164845),(197,11074052148),(198,774711505958502453),(202,1819512527802261548),(205,572013781216280623),(207,633902378470275654318923940002),(208,69823015288879),(210,1148557009174118615),(214,1040432131183337622),(215,139104932790487),(217,819750800968704134),(218,15503909071),(219,1035923583082487942),(220,1139540463198052540),(222,2150158270771006118242927549612052),(223,572010484829118496),(225,9335178535360133562461),(232,77078356160941475810156706),(233,1148557008301646014),(234,4058752127208505663561),(236,118761685901510),(237,1035941177416278183),(238,468430991934496847),(239,572010482681323537),(241,16913187028),(243,9002984003701568602245),(244,9261373532570748764310),(245,8818012098223959105577),(247,70125667499474967975755911),(249,1148538315999994006),(251,972894631594926228),(252,140204712845519),(253,139103389163684),(254,50583239294995),(255,77078356093375935049818165),(256,102266259734690),(259,73752592523266991143714902),(263,9371959417022582866041),(264,5192928284428498133166724539195554),(265,8486515701484524347494),(266,1153052362061512877),(269,76775349870719781553152165),(270,33249297426088228964261943),(271,633901773896676362166604251298),(274,1040451374985887949),(275,77380587633839737316589620),(276,9445746394417134674080),(279,633895426113660070443569381512),(281,1139537163924217958),(283,1148552610657673382),(287,1139533865389334624),(288,14430101705),(290,1148544913673625776),(293,4990042280206309504225031604060308),(297,9371981927318366920809),(300,9445804952206936760465),(303,1139537157682937943),(308,9076843046387410395302),(311,17114325164),(312,1121517267924459716),(313,12550823988),(314,12013690932),(317,41044295902712265871849412552695808073),(318,50583239565331),(319,77078097834468499038855368),(321,53332488560657),(327,12684927028),(328,12684795956),(329,11074183220),(330,3020234784),(331,9002857882567748780084),(333,9187491979584291397839),(334,53332421566496),(335,139649050722388),(341,9408979015856448528546),(344,1139537713949221070),(346,119860593467525),(349,1384500),(350,77380661420849021664755887),(352,136351657033781),(353,8560329705973458854023),(354,631425288912419899384035377314),(355,19949563658624792092884998),(356,16913473632),(357,74357940935342691024519315),(361,118211795779636),(367,148569127168390504817866457094),(372,139100906020916),(373,1139508573870653492),(374,414377898989232148),(375,1035942826683719814),(382,140203236532443),(383,4990029902014879386033711494602885),(386,1139514621251829812),(387,3837138962656239099909),(388,436896997912944672),(391,14362280022),(392,4685860351023115575332),(397,9408843897970345214038),(402,122060220833975),(403,279256165937225769),(404,9408979004859318812724),(406,712789),(407,887298196832829572),(409,950348591616016516),(410,124804368744580),(413,2039860),(414,1459208065542299652),(415,1459212463857246212),(416,66527634841684),(418,38387195238944507204976679),(420,2007092),(423,16980549684),(427,1139534415548506272),(431,16443416628),(433,53332622778385),(435,12027664488512367419398),(443,66498890031600237200572468),(445,134155922415812),(447,9408979010355668992052),(448,140204712501300),(449,1148557007630123060),(452,1148557007965880372),(463,6510051376),(466,118207835955252),(470,1139534415213010996),(473,140204712902839),(474,7748326147773932134452),(475,69822679785494),(476,120960709206068),(477,15053020595190753755202),(479,923326993851793540),(480,116558232870965),(481,262463237818372261827529834502),(482,932334193106534532),(483,12685008949),(484,1139534963693428788),(485,986377388634980484),(486,8302025743848468381841),(487,968378385771675814),(489,1134981879331192904),(490,8043748802220925706402),(497,8707908162163903733966),(500,9445881522748060868640),(505,69827176308815),(507,62871669742819887916654734),(511,70126220951342823417462991),(512,1013430327178862800),(514,1148557008703864884),(517,571993587560425658023180025988),(518,9445746396066469290144),(521,9187496469986557329461),(523,1121513419298078772),(525,8301967167362673287304),(526,8486470664937690030214),(532,9445881507353758081184),(540,8302025744948517314766),(547,120960776315013),(548,2576128492271862535370161540005929),(550,9335151506614537322696),(551,123709488275657),(553,1148554259388268664),(559,64080447601127274584899666),(560,119989724897865631441428550),(562,134155586871497),(563,32038858757263131979063300),(569,262472608211071987804788867116),(575,999917878962077846),(578,1013428127551529110),(590,16980386011),(603,141304223744096),(605,1076479072627450006),(611,8191327264454791561351),(632,9298194875152461111337),(633,70126220505421030774784055),(640,1153061708849963198),(642,1135030815786934478),(643,572013783632502857),(660,17114652870),(663,4685968444013792444464),(665,17114652838),(666,9224480049370997866674),(667,3837314620635906121735),(673,1040453574143320214),(675,1139534415615606868),(678,1157564204669730870),(681,73753072152125359902728340),(682,999917328870719671),(685,129757942939812),(693,1139538264241840329),(695,1013423728363749521),(696,1148557009576493229),(697,1108004270018969747),(700,1153060609673781417),(731,138548264181897),(733,3557105681),(737,1135033563357323369),(759,9408884439714182652111),(760,8486403093895547002934),(761,1144045712428351662),(768,4685968447862754230310),(773,9408884439714115485872),(781,9445881522747256512685),(786,4161085457),(823,9335034403677772824780),(828,140754602934447),(830,1144052860663341242),(832,1148557009174143191),(835,8486484173537817460935),(839,1153060609405583580),(841,1153060608667254972),(846,1148557009711014095),(847,633902377325937933076073472041),(853,999917878962176183),(857,1153061708313116862),(858,113260906021007),(863,31435871762645741338026025),(870,212945636320753039272520499204),(872,140200551743650),(873,1769950938648330244),(877,1751958533056086060),(878,1823994134176776196),(879,3318039),(880,1842008532686258180),(883,9445746394417000456352),(887,77380661308244735987212496),(892,9261310487120478986302),(893,139104663568468),(894,3350807),(899,3252517),(902,1148544912935469256),(903,9261238420729274294334),(904,139101711401124),(905,47832917008403),(906,972894631259168916),(910,1783483730447679532),(911,13758963876),(913,1842030525603495980),(914,8560262140434176311432),(915,12684369982),(918,14794766178158820032578),(921,140204712976567),(923,3252549),(924,16980435108),(925,163426825749722230154764369926),(927,1819512527668027438),(929,468430989786751023),(933,14942340130748496445506),(935,14610298737421724516418),(938,69822142816288),(939,262472305868950137102397882384),(942,15101255878),(943,5192928284428424283132887354212540),(945,80273342496875),(947,69825498415159),(949,14831853662),(952,73752777022235678772707524),(954,954843394345042004),(957,138548264091780),(958,1143994578694602878),(959,963850593599782998),(960,819735405523927094),(961,1035908187637710950),(962,1008886589873487968),(968,139103322210492),(969,2150098844208105591415719610859524),(985,140203236450505),(987,1117012568181407864),(989,17114800344),(992,311994441502525245713119985710),(994,15101141125),(995,8191286718314249896081),(997,1144031411797172311),(998,11073413173),(1001,9076811514592278274198),(1018,122609976647877),(1030,90713400713236),(1044,1153052362061652173),(1048,7932955736241568268438),(1049,69823657410009289765077124),(1053,138550679609397),(1054,512560070679870683213390626860),(1056,1116972980930379896),(1060,1148541614803321039),(1066,1013428677710028948),(1074,9150404785519160893462),(1081,9335169517714511872120),(1087,69827176546359),(1097,1153061707440439407),(1099,6510256181),(1105,463922444504809545),(1110,463922444504735766),(1111,1153061708313116883),(1116,1148557009912430812),(1119,9335169515514951745656),(1120,140202229817554),(1121,10134519894),(1124,15906537556),(1126,119305065365576),(1128,572013781216305193),(1132,311992929939422362203222278210),(1133,1148557009576755388),(1134,1139547610493419735),(1135,222108462850094),(1137,140754468438203),(1138,119303454752840),(1140,119303454769224),(1142,1139544861311574212),(1146,8523368657784919367830),(1147,135255031472338),(1151,9445881522748867313852),(1153,69827176415287),(1157,11878776864),(1159,30240126828564),(1162,140754468700348),(1164,262470492037476332793191841836),(1166,7933005284632488460420),(1171,8560262140434176327816),(1172,9408979023552627261494),(1177,29140078297108),(1178,1139541563179540688),(1179,9335052421375286984858),(1182,29139809861649),(1183,17614360195764021198591594200123359236),(1187,1153060608667254963),(1194,7896026188507045937238),(1195,1099005867595538637),(1196,136903425425460),(1197,9445881522749001294014),(1198,1071984268623323312),(1199,136903425425462),(1200,69822679760934),(1201,32989040255012),(1206,572010484829143110),(1210,887266306565939270),(1211,34088820334630),(1212,1819512527265275936),(1213,572024229798355023),(1214,572008833883758630),(1215,3557163040),(1216,34088551882790),(1217,9445881522749001547998),(1218,4464575966839121977352),(1219,1139534415682830481),(1223,9408979018605227597986),(1225,4685941425714160394281),(1231,119861063303365),(1234,69822679785510),(1242,117112150016197),(1243,139103792021668),(1245,1148555905367113890),(1246,463901001746030614),(1253,8302025743299115614368),(1257,32989040254996),(1259,17249017982),(1262,46733271162933),(1263,69825297104947),(1265,1148553160883396798),(1268,9371900798748634554406),(1270,1044959372659425413),(1272,3557064724),(1273,1842030525804879918),(1280,6510067760),(1283,1008923424519667808),(1284,9002984003701568995476),(1285,68010194893611054185111712),(1289,936844940499099784),(1293,614085362838499057492575682680),(1295,468430991934283783),(1296,3837386689776091471910),(1298,4058752127206894788649),(1300,9445881522748867059900),(1301,9445746397715736682656),(1302,9445746394417134698656),(1304,9003002018649834406021),(1305,139103322054832),(1306,1035937873579024425),(1308,140754468946108),(1312,4685936917166730846270),(1313,127008023036070),(1315,1153061706232332450),(1319,9335151509363249086587),(1321,9335065929974743187604),(1327,1108012517094449353),(1328,9445881522749001416894),(1335,53332421550148),(1336,69825498669088),(1338,1107989974220161190),(1339,140204712845502),(1346,3837386691973973729321),(1348,1117015317564457080),(1349,119311306784854),(1353,136904230830134),(1355,1117010915222388856),(1358,1139538264174731440),(1363,139103322153120),(1364,1153061709319749815),(1365,1148557008100319422),(1367,468430992672219143),(1368,138553432137854),(1369,16980386005),(1371,8523595835),(1374,123314344747336099095494722),(1376,108312969494662),(1380,1148555359436914878),(1384,698225990771489792647470661644),(1392,9445872507300859060397),(1394,1819512527466668073),(1398,981902380337037398),(1401,140754602811567),(1405,9335151509363249086651),(1406,74961370777932934717407352),(1408,8523368657784785150088),(1409,1117012568382709880),(1414,122408425186410819356295234),(1415,119688342092277903713206338),(1416,121502545199136),(1417,1004420928631717972),(1419,1139534415481462938),(1423,3837386668332997222436),(1431,633902377916810261919564226722),(1433,53331481927712),(1436,56628540227631),(1437,468430992672694351),(1438,38387232159454252388393015),(1441,114905475432480),(1442,6510329941),(1443,515044718053547161498277707908),(1445,9335178535360133865692),(1446,119859586490514),(1447,9335065929974743072916),(1448,62871780490838325389951121),(1450,127557107744932),(1453,29140078370836),(1455,4990042280206309504225034221305990),(1456,67103426629303556386209934),(1464,9076770979996407218326),(1465,69823015346224),(1473,9445746397715669524640),(1476,1013431976379072695),(1480,140754468946140),(1490,1153061707239112879),(1498,243207025469734916),(1499,127008023060627),(1500,3557179412),(1503,17114521813),(1504,851277648030400656),(1505,1153061709118496990),(1513,6510067772),(1514,954875284611965093),(1516,14966071388),(1519,5704687666),(1520,5704704053),(1532,1153061708313141438),(1533,140754602811582),(1534,118211795820692),(1535,140204712976574),(1536,9076770979996205965462),(1538,972888030498160785),(1542,9002984002601856114836),(1545,1040449725517078678),(1551,999917878962151559),(1561,4685936918815998140457),(1562,4058752127206357917734),(1566,382836208453361669),(1569,1144032512986611838),(1576,1747425245675167748),(1578,1148557009912447198),(1579,9408852905719624155286),(1580,10256777048639016419346),(1582,8302034716959037333646),(1589,1787970838340345860),(1594,3173137230899041058820),(1601,1008926177124515936),(1602,9445872507302469804233),(1605,1153060608398721200),(1611,119687567288493311217205314),(1623,262463237818372264576912883718),(1624,463904850171043881),(1629,10805035056),(1631,262474118076930293647676858374),(1633,4685941425713019543593),(1635,123709488275639),(1645,1004372540053184550),(1647,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2601304 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4451c85790a8d 0xc74034c2d90d92 0x1ce00080250016 0x83c2ec86bd17f1) (w 0x1ee17882f9043a 0xb4119835d00e6 0xb6012800b001e 0x163411986c900ed)) (q (w 0x3c3dc8645070a 0x191403b40738002 0x1de000800f0f72 0xa6401b82650e75) (w 0x1dc1198a1f0576 0xc5c3898319070a 0x940058073005a 0x1af402b402d8d92))) (q (q (w 0x1ea02bc52b00ee 0x1a418f4077801e 0x15c119835d00ee 0x940058073005a) (w 0x1182012c001070a 0x13a016c74f0eae 0xa61cc83910052 0x21e2027c4d71021)) (q (w 0x204a02bc86b0002 0x1a640a88110012 0x1ce00c82b516a9 0x1de3ca80010f2d) (w 0x2045e0823514e9 0x10b441486090b56 0xbc42ec835715da 0x19cc33a86a70d46)))) (q (q (q (w 0x2e4434789470cce 0x2a443c85c70f7a 0x17b4182407b8d92 0xc8c1238609003a) (w 0x171c3de812d0846 0x255205ac2d90d92 0x10b407f84f500f6 0x19cc1ab8aed00f7)) (q (w 0x217405a8b910cce 0x2a9c36480a910f2 0x2a403d8878816b 0x1ee3648b910cce) (w 0x19cc03d835715d9 0xc1203dc6c91722 0x5543cb8167008a 0x1334273812d0846))) (q (q (w 0x2d4553885d00f6 0x1ee0af82d90f7a 0x189417c817f1025 0xf2205ac00b0f2e) (w 0x8040588a33007e 0x2d40b3809b0102 0x21e43de815f003a 0x18bc27388e30152)) (q (w 0x1e4409685790846 0x6e442e86c91472 0x1f1a01fc5c700f6 0x290c51a407b82ba) (w 0x2c60b7840a8153 0x2d607c88d90a71 0x219a05fc061109d 0x94c00240c380c2))))) (q (q (q (q (w 0x18442c40c5913e 0x3362c886be818f 0x7a069c061101d 0x2c206cc4e909c2) (w 0x2c624c846f176e 0x3ae291851d1905 0x3ce25e84e915d9 0x3e621885a91269)) (q (w 0x4ca00dc6c90035 0x23b207ec813001e 0x5c19740ff8c8a 0x45636186ee8223) (w 0x157a08fc66102a1 0x44419a85c7101a 0x123c01c8a09019e 0x1dec32380170222))) (q (q (w 0x1edc15f84128253 0xcd4094877f001e 0xefc1e583c50222 0x2102094c77b002e) (w 0xb4c20b877f001e 0xccc3bd81110252 0x16d40054129802e 0x4a444b87748257)) (q (w 0x12545f08038825b 0x19bc3ba812d0f0a 0xefc3bd83cb0252 0xd02096c017078a) (w 0x148c60f4133865a 0x39611980e48283 0x11a075c51301d5 0xef411240478952)))) (q (q (q (w 0x5360b083cc8287 0xca2020c63d0081 0x1914226415180c2 0x59e32c827e82c3) (w 0xbfa04ec61d0139 0x1aec108416f8cc2 0x68e0038c748323 0x2a0d8c2bf0015)) (q (w 0x16ac00541b984b6 0x73e2cd800a8383 0x2a0ebc5a50015 0x22400541e584ae) (w 0x7b615b800a8113 0x2a0d3c1a70015 0x6a400541ab8356 0x6060c0800a8353))) (q (q (w 0x2a0c2c1850015 0x78400541f18576 0x6ce0dd81b28017 0x6320dbc1bb036d) (w 0x6ec130418d8376 0x6ee0dd82c083c3 0x25f41fa826b00a5 0x330c09e82f912c2)) (q (w 0x9343a183830efa 0x43b18197038e 0xefc1e283cb0cde 0x7042af8175002e) (w 0x4a43ba817b0f06 0x155c2c585a71082 0xd3c19a81110b8e 0x1e02000c12d0ef6)))))) (q (q (q (q (q (w 0x6096800102fe 0x44624c8089074d 0x8fa094c23b0365 0xa5a096c46f004a) (w 0x4c44341f586be 0x79410042039122 0xc0be41e58372 0x1b7c36d80f70e06)) (q (w 0xa2439f82db05c2 0x474152819d050e 0x2220bec2650546 0xea20cec1270376) (w 0xa6a106c0890256 0x31ac38e42118926 0x144c42e422196b6 0x89622187708447))) (q (q (w 0xfac10c803d0319 0x22b4407403d8abe 0x212a10cc813102e 0xd44169422b801e) (w 0x90e5af8b708463 0x73c2a7818513d9 0x86e10d818c830b 0x9561a185a90e49)) (q (w 0x90a026ccdb0099 0x129c3dd42438886 0x95c196885e84af 0x4c468887a84b7) (w 0x96c442833b1526 0x8fc441425b8362 0x96e12d888108de 0xc60198031121d)))) (q (q (q (w 0x934572819512ed 0x21ec2c680be8067 0x3fe2a780fe817f 0x220c11f87bf0705) (w 0xc141ee82bc832b 0x19c42e68a290d1a 0x138442f4261869e 0x217a13bc0a7003a)) (q (w 0x9dc6418165003a 0x65400ec23f03f2 0x7444141959106 0x1a7c27a80cc803b) (w 0x18442d427786ba 0x73c0d3826884ff 0x9a60cb8c34834f 0x6400f80230001))) (q (q (w 0x7e27384df0033 0x2f52011c1f9014e 0x7942ab89b7153a 0x24545c882cf0c5e) (w 0x70432285c7002e 0x2b840f0860883cb 0x171c01341e18be6 0x4544248504804f)) (q (w 0x208ac49502ce 0x264047c7c5011e 0x6d4414813a8133 0x36c434413b8b2a) (w 0xa262ca88288503 0x182c10ac2150589 0x22bc62b428d8bc6 0xaa41aa85d901de))))) (q (q (q (q (w 0x14440cb869f04d2 0x13742858544852f 0x10b42e886088537 0x103428b80188543) (w 0x6042e5811a8547 0x60644b88108237 0x204a157c25b10d9 0xe0a159c811000a)) (q (w 0x225c0f842b7802e 0x1aec0e083e88577 0xaec0e0c86902b2 0x220c35d801c8577) (w 0xafe15b800c857b 0x1634002886d057a 0xaec42f884f10f6 0x59c0ad80188577))) (q (q (w 0x144440f869d092a 0x1a7400f41678cb2 0x274140819f833e 0x144400b86c3092a) (w 0x173400c42818cb2 0x59c14089d28583 0x78a0b3c2bb03da 0x240b38281807e)) (q (w 0x7c34941678576 0xb1636181f90b9e 0x6410082d1162d 0x7e400d82c50bd6) (w 0x59a162c1d30d02 0x24a440f416785c6 0x59e0b381f0859f 0x196428886c3033d)))) (q (q (q (w 0x1b0c24a809d10d2 0x59c15d85110f72 0x1a742a380a6813b 0xb460f68810833f) (w 0xb4e42e802510d1 0x87617888930439 0x212c04e82d305a1 0x205204ec2bb02ce)) (q (w 0x59e5f081ed112e 0x90408181f30031 0x5c40a241f38932 0x224248812b028b) (w 0x119a0b3c09d02ce 0x1c7c0f94171840a 0xb8c132828502ea 0x59e0b3809d05a2))) (q (q (w 0x59c142c897055d 0x224254814482cf 0x4ae0b3809d0256 0x4ae09581c110bd) (w 0x27609580470139 0x4ae35d8bd91551 0x13ac5e982f10a01 0x5d438f89b70c52)) (q (w 0x1334095881112c6 0x1aec01080a705b2 0x18dc031412b90be 0xd242ad8559066e) (w 0x27604e81f080c7 0x620a2c1590539 0xd2c05841678a36 0xdcc0eb80890222))))))) (q (q (q (q (q (q (w 0x29a058c1690356 0x6a441d411182c2 0x5a604e81110a66 0x1aec4c7819111fd) (w 0x5a20c8c5e30cae 0x6420d5c09d0f66 0x6460e781a9046e 0x204c0ff836f0635)) (q (w 0x1aec4c18c850322 0x195c00b832d03c6 0x5a404e81cf0bc6 0x10b400c41698356) (w 0x18bc14685ef0323 0xbf436185111786 0x70601f88768357 0x14ca0b4c16903e1))) (q (q (w 0x4fa0d4c09d0352 0x147c4c081b9031e 0x260c17886d10a4e 0x178c32b86bb17fe) (w 0x27400b8869039e 0x7c40b481a91022 0xd540f486b0827f 0x26f434f82f101de)) (q (w 0x6da0b4c6591962 0x5cc3c941a9847a 0x153c2cc856a82e7 0x6e633181ba836f) (w 0x72a02fc05f0351 0x135419e41a9860e 0x35421e827d08b2 0x4140f140038006)))) (q (q (q (w 0x28d45ff885881ab 0x3f2082c13f0b26 0x6ee00b837f1556 0x72e171839f0579) (w 0xc8c16c875f0711 0x56435d834f0376 0xbc40e580fb001a 0x6ee4ab895c81f7)) (q (w 0x28920e5c4650031 0xe3c1c5853b07f2 0xc540018459157a 0x5cc39a843d04fa) (w 0x1c74391893f0346 0x4940e381770246 0x26144de81970096 0xbdc1798299006e))) (q (q (w 0x2232001c265187a 0x2ffc41d404b94ee 0xbc409f80030096 0x49623780fb0532) (w 0x163c08287b30095 0x9840b3404b827e 0x196435d8aab03f2 0x4940b3c00d020b)) (q (w 0x12e17880170096 0xa091c12318a1 0x82c1cf40038b1e 0x71c01580030246) (w 0x21c42c78985032e 0x4fc178832d01aa 0xa9a001c04b01f6 0x412015c26d0172))))) (q (q (q (q (w 0x220c43686bb003a 0xc1788017065a 0x207c31880b68007 0x19640e985110d62) (w 0xc178801d8d86 0x12e00180090502 0x5e4122859f0429 0x2e621886c30bc6)) (q (w 0x3ee44681690019 0x144435985e30a22 0xa0409f86c303a6 0xc004804b05e2) (w 0x18bc33b81ca8097 0x6ac3588a350c3e 0x4fc00b86590a22 0x4162c581530d86))) (q (q (w 0x41410980b91099 0x4fc00b858f0b26 0xc004804b0173 0xc3440f400385e2) (w 0x14cc03381288097 0x48e0018a00820b 0x4960ca86bb1105 0xb1402541238246)) (q (w 0x5c00e831d05b2 0x1414081230006 0xbf409d401d8246 0x1b0c14b888d0bc6) (w 0x7418e82d9058a 0x48c00b8003027e 0x740028280803b 0x16540d5401d8246)))) (q (q (q (w 0x1ecc08888588097 0x4a609f85930223 0x4fc2c7830d102d 0x48c00e80090172) (w 0x21342188b2e8277 0x4ec2f181ab020a 0x4fc2c9858b002e 0x7400480b90d86)) (q (w 0x32ec214413b8246 0x163c0018213146a 0x48c00e813f0d86 0x2e409d8299020a) (w 0x4fc00e81230012 0x7644b81248007 0x7600e801702cd 0xc3440f87270041))) (q (q (w 0x76092801d05e2 0x225c5a284f506fd 0xacc43681e3002e 0x322a00ec005003a) (w 0x1e6c219888d0d76 0x162c2c78a3504a2 0xc123813f003a 0x2f841c1800c8173)) (q (w 0xbc45d24123802e 0xc1402c8bd309ea 0x5c01082d917c2 0x48c0f186bb000a) (w 0x258a091c0b9024a 0x21bc010838305b2 0x714092c32d111a 0x5c05c81230b1e)))))) (q (q (q (q (q (w 0x78a05cc003027e 0x187c0dd41238556 0x2ac44f18ac90032 0x153c08281b517fe) (w 0x91c09f86990b2a 0x2e42f186570006 0x35209dc01d0532 0x158c09d80d5820a)) (q (w 0x7414c80050172 0x48c409401d827e 0x48e2c580170252 0xa64088856301a9) (w 0x164c05c832d0246 0x45200ec13f003a 0x133405540b9814e 0x7404c801d0172))) (q (q (w 0x5c1bf800c8173 0x144432c82cf0172 0x7400b804b003a 0x2e600e80090502) (w 0x1b0c07d80230039 0x4fc00e80b90a22 0x8e00e80170096 0x163c0e281ab0249)) (q (w 0x7400b80230b16 0xa04001813f0172 0x21a2001c01d0012 0x2600188110766) (w 0x7600186991626 0x2aac2ec82f104d1 0xc09f8869034a 0x7400186991626)))) (q (q (q (w 0x8e0018861003b 0x564001813910d1 0xc42f800909ea 0xc2d4812a8013) (w 0x28a409880188097 0x1b44523827305ae 0xe041a78227060a 0x19e413b884b0096)) (q (w 0x218400b86710d76 0x8c42e813f0012 0x2e600188690006 0x21a400b804b02a1) (w 0x2e427a80cd1096 0x2184011885d0012 0xc9a011c003027e 0x21a45ff82f105c6))) (q (q (w 0x4fc00480230006 0x2420288688013 0x260118003002e 0x24001819f10d1) (w 0xa2400c40238cb6 0xc01188108097 0xd74023884a8047 0x146434f801d10ba)) (q (w 0x4fc00486c30006 0x4145fc401d8046 0xa6400e88610bc6 0x1b0c09f80030046) (w 0x1ccc43440098012 0x4fc004858f10c2 0x10ac4ae401d8006 0x6cc11a89e30032))))) (q (q (q (q (w 0x195c2c5801d020a 0xdbc03385330bc6 0x21842c9884b0a52 0xc09f80090b1e) (w 0x1b0c17e804a8007 0x2efc00140098bc6 0x8e2708018803b 0x2b2404681a71375)) (q (w 0x79a023c0170bc6 0x2025c0e70c96 0x3a4606406781ce 0x2361af8443091e) (w 0x28d205cc1f70031 0x135c43540d58286 0x16e443f80b281cf 0xcfc01440fb8b7a))) (q (q (w 0xb8c0de80d101ae 0x13fc1dd8b0f0e6e 0x2ccc5388863104e 0x2b42014c01d10d6) (w 0xbd466f80d10412 0xa418f81bd0a5a 0x1cb438082e312fe 0x209c4318b0d09fe)) (q (w 0x744358a711666 0x1d9c0f6804e8053 0x74435853905c6 0x212a014c8970052) (w 0xa6014804f912e 0x1bd422d80310da5 0x1c0288c59023a 0xa2018c27d04ca)))) (q (q (q (w 0x1f3439c402982b2 0x7b44088869020b 0x225c425858d10c2 0x47c4ef40298052) (w 0x183c056411184c6 0x2b64bd85db06b2 0x45603681990391 0x19640e8816502d5)) (q (w 0x50c3db411f802e 0x4961a68a888247 0x49450d87671039 0xb8c2478a3108c6) (w 0x1bec08f889f0886 0x41c000412590ce 0x492094c44301c6 0xb02092c4cd09ae))) (q (q (w 0x7e445c80410a36 0x6c40924041802e 0x9c2095c89d024b 0x133400b80c18182) (w 0x496092812b01ea 0x2072091c1b50245 0x227c3fa86ab11a2 0x222c44e8443023e)) (q (w 0x81c51884630252 0x1bec43384431516 0x227409284cd08de 0x304434412589ae) (w 0x4a624d81ae8183 0x49426680170182 0x114409480f48183 0x62060c1250182)))))))) (q (q (q (q (q (q (q (w 0xa8207ac425085e 0x19d410085f30102 0x6c5a583c703c2 0x84400c85cd085a) (w 0x1b1c020863d0026 0x2a4a00dc017093a 0x4c43d888511a2 0x133416480410362)) (q (w 0x133400d82c88083 0x6e06081b10082 0x56c24e81170031 0x5d439c40418d92) (w 0x3bc08488648103 0x12542898040822f 0x6c44084cd024b 0x6e00d889d0182))) (q (q (w 0x306284850f0871 0x300424084c50f6d 0x7e445f811e8257 0x4c65f08866823f) (w 0x20c209cc0c90031 0x1542aa863900be 0x4ee00b820080bf 0xcca09fc0170609)) (q (w 0x5c1ea4143802e 0x54e00b883282a3 0x106a0adc017043d 0x5c0494167802e) (w 0x43e00b810e8127 0x52200ac0170029 0x5c01c4149802e 0x5a600b81d08073)))) (q (q (q (w 0x24720b5c01706ed 0x5c5234173802e 0x5e00b828c82ef 0x122427280c10081) (w 0x3063fa84628083 0x53a0bcc0150001 0x130434a405f80be 0xb8c3b341958ce6)) (q (w 0x68e0f6881c833f 0x1f4c0af8b6100bd 0x125408686610212 0x5e202acb8900aa) (w 0x2a2c08381230096 0x1b32025c44308de 0x17e13280d101ae 0xb8c08f8767113d))) (q (q (w 0x227208fc131113a 0x4c408f88810082 0x1bec06c80c08083 0x11bc545844308a2) (w 0x11bc5458c01113a 0xc9433081090886 0x106020881d083a 0x10400d80ab10cd)) (q (w 0x2ac02588668083 0x49200dc0410036 0x67c44f404190e6 0x1c7c041821a8097) (w 0x7b4060c5a904aa 0x207433080c90f6e 0x126408182410096 0x52412a40d98036))))) (q (q (q (q (w 0x149446081f30216 0x36432c801b0932 0x52458040d99102 0x40c06488f51606) (w 0x3645db865d0932 0x121402040d98036 0x227400d80d9022e 0x6c06c8099113e)) (q (w 0x10841b6820c8037 0x8a434340418932 0x2660af875d145a 0x13c206cc54b1509) (w 0x2374450881f05f2 0x6c424d80130b4e 0x6c24d87bb0572 0x45e19688668037))) (q (q (w 0x50a08fc5911441 0x19a03cc07900fe 0x12c0d1406781c6 0x186422082de8097) (w 0xc24224407f8332 0xb8c0ac8b3314e2 0x215c44f8891107e 0x12e025801b10ea)) (q (w 0x6c43a832d0185 0xb3449b404b8096 0x18ac5fd813b0f6e 0x236c0b4815b0c36) (w 0x59433884510df6 0xa0a061c6bb0cf2 0x15c2071c0c3099a 0x109c5a8412387ee)))) (q (q (q (w 0x114c58880c2824b 0x48a098c89d02ca 0x5dc213809b04ba 0x30c3cf88bf02ba) (w 0x1bec35d816501c6 0x12c27a889d10ce 0x6c43a8857065a 0x12c19688670262)) (q (w 0x1840ac801b10ea 0x12e00d8875022e 0x12c4408ab31139 0x12e00d8875022e) (w 0x18407240c38362 0x223402580130036 0xea2071c04b0026 0x28ac00c40e5845e))) (q (q (w 0x127c373840d0546 0xae40cf88168247 0x25b2098c04b0026 0xb8c08f821900fe) (w 0xd741c2804b0026 0x6c18784fd1866 0x30c098804b0572 0x1564314866480ff)) (q (w 0x275c45085a70b8e 0x21ac32084a7053e 0x218203fc07f0096 0x12c03f801304ae) (w 0x12c12b807e823f 0x12c0f58c548263 0x164403f84f503c6 0x257c08f80c306ba)))))) (q (q (q (q (q (w 0x6c187804b0262 0x47c098895f019a 0x6c187804b0186 0x4c071885080ff) (w 0x30cc13f40cd8096 0x30c00d830f00fe 0x34a066c07f019a 0x12c03f80cd0572)) (q (w 0x1fc466804b0f76 0x257c0cb89e8819b 0x1eec025801310c2 0x1fc46680c3019a) (w 0x57c091407f8096 0x1fc157804b0d96 0x1eec43540c38036 0x4c430895f11a2))) (q (q (w 0x30c02581b10956 0xcb400d807f055e 0x32fa00dc01b061e 0x8cc446404b80a2) (w 0x11bc3e5820e80ff 0x217c014885c8187 0x7443740cd8036 0x225c44240e3911e)) (q (w 0x47e00d800310d6 0x48e409801d1041 0x4c6364816103c9 0x50e450801d10ed) (w 0x56e436801d1109 0x1d2a07ec0fd103d 0x2ccc5388b0d0232 0xb8c057811982b2)))) (q (q (q (w 0xb840c48b72815f 0x5a60da82b082cb 0x274a011c4e90045 0x218203ac96300ea) (w 0x5de428807f17fa 0x12e17c804b1349 0x212a0bcc6c91705 0x21c20c4c84d065a)) (q (w 0xc02b41338266 0x64c17d86008333 0x217a0c9c58f0bba 0x8ac42640bf817e) (w 0x2214227886a8347 0x216a0d2c01d10b6 0x21aa0d5c84d003a 0x113c40841af8006))) (q (q (w 0x70415741b19026 0x5e00b8bc28367 0x19c000885501e1 0x46c221813b020e) (w 0x6d424a864b030a 0x3c632e854f034e 0x4c440f8be110d1 0x127404c40f181e2)) (q (w 0x2ee20d3c6c90263 0x144132800700be 0x7b440b805f85f2 0x5a0ddc01b01c6) (w 0x3c200bc4230a2a 0x6cc0dd81ed0162 0x6ee0f6881281e3 0x56a0e2cbe10245))))) (q (q (q (q (w 0x3c40f6881500be 0x128420040f18036 0x6c23780fc838f 0x14438982c683a3) (w 0x7b40e8826505f2 0x22028c0f1000e 0x73c06186c3002e 0x144078825b0036)) (q (w 0x3c4237801b00fe 0x1e3c0ae80848013 0x5460680ba802f 0x41c0f6803900ce) (w 0x6ec247844307fe 0x192c0c2854f039e 0x7b407e801a802b 0x11a00ac01508de))) (q (q (w 0x1c3408d840304de 0x11bc45086570a52 0x5201cc01b001e 0x6c01c8143020a) (w 0x158c0cf80088073 0x560308039002a 0x13cc06680810621 0x73c0f1805705f2)) (q (w 0x158c004852b0006 0x14ba01cc01b002a 0x2c0258247045a 0x4740188175012a) (w 0x13cc0c7885d0622 0x15c17c816512c2 0x2240eb81e30266 0xc2b180090072)))) (q (q (q (w 0x2e00d8265002a 0x2c014c0b10051 0x6c00a85630012 0xc60f680fc8017) (w 0x4e2005c01b0016 0xe624c81030482 0x2400a80290015 0x1d2005c01b0ac6)) (q (w 0x27cc4b18323040a 0x105464b83bb0e0e 0x99459c80070a62 0x25a00ac4f709f6) (w 0x441c8828307ae 0x561ae8007002a 0x440ee84150f81 0x228c0ea8363087e))) (q (q (w 0x1fc42c8b39002a 0x2c00388950b86 0x6c007826508a2 0x55404287a08023) (w 0x198c152831f01de 0x5600d82650532 0xb8c00a86c30439 0x216406f835d02be)) (q (w 0x3c00585c31142 0xabc25080090036 0x119c5e940098022 0xb8c1438963005e) (w 0x46004887104ca 0xb844b18205073d 0x18400481b30022 0x29a004c01b0062))))))) (q (q (q (q (q (q (w 0xbc4530895b01e6 0x196c35d82e317a6 0x57c17180148023 0x290427e82af0942) (w 0x3f442c80df05f2 0x3c004800b00fe 0x13f459e40158036 0x7b403080148053)) (q (w 0x5402f8008802b 0x21aa004c01b0062 0x16340144015818a 0x1fc0c480fd025a) (w 0x198c00a801b03c6 0x6c0058009013a 0x274196886a802b 0xa600d800b0012))) (q (q (w 0xbe427e834512f9 0x12e0678bb8808f 0x198c1db80ef033a 0x57c1c288e504ca) (w 0x3f400d8047047e 0x2c0f1807f065a 0xa400a80090036 0x5f442e401583da)) (q (w 0x21bc132819b10e2 0x27400a887905f2 0xc400d800b0012 0x5c419140098036) (w 0xbc44c815917a6 0x74171896313a6 0x6c004846f0246 0x57c13d88f6802b)))) (q (q (q (w 0x56c0d2875d0206 0x274c0678451002a 0x48c221848f05c6 0x5600d800908de) (w 0xa6004846f00be 0x24cc12780cf002d 0x34a00bc01b0cc6 0x5641918017015e)) (q (w 0x3ec014810305c6 0x24247846f000e 0x25d41124017802a 0x272c1aa861d081e) (w 0x110c3ae815f11ee 0x11bc02f4029901e 0x6c4014402f8012 0xbc40f881509ca))) (q (q (w 0x1144004846f002e 0xbc0c04015802a 0x7144354017802a 0x7423780170053) (w 0x5e00d80150012 0x57c289854d1705 0x11e0048031902a 0x11c028c54d0261)) (q (w 0xbc40f8815092a 0xa400480170016 0x11bc00a801b003a 0x27741e940158012) (w 0x11bc00d80f10b1a 0x5e04482e30012 0x6c0058be1017d 0x88c0af81788053))))) (q (q (q (q (w 0xa45f0844f08de 0x213a00bc009002e 0x23a400b8859034e 0x6c0cf80f10b1a) (w 0x54004846f0016 0x17c40308180802f 0xa6005801b002a 0x2ec014849d1029)) (q (w 0x126404482550082 0x6c00b881f0be2 0x5e00a80090016 0x94c0308be110d5) (w 0x2c00a80170246 0x6c004801d08de 0x6e400d400983da 0xa54057400b8012))) (q (q (w 0x51c032401582b2 0x2dc4192824b0e2a 0x300406480190486 0x12c33081090886) (w 0x30045b881db0222 0x13d433081090886 0x2e200bc061064a 0x5c08980670192)) (q (w 0x198408484431802 0x24f43ca40178016 0x30140ac88970012 0x30400440298212) (w 0xe400d801d005f 0x2d0a020c00b0cc2 0x3b402183a302b2 0x150c0a484f50052)))) (q (q (q (w 0x1045db83730142 0xa600b800b0212 0x5600480070029 0x5c0148041809e) (w 0x11bc00582990166 0x30142dd8798802f 0x21ea014c1090012 0x37411081b70326)) (q (w 0x254171816d1106 0x18442f8029019e 0x19841c2803907a2 0x11bc00582990166) (w 0xa600b801b0012 0x110c19281f701d5 0x2412481a08087 0xd6c1f98396808f))) (q (q (w 0x11c657891900da 0x2d6c19c861309a6 0x5b45ef82ed012a 0xb8c021885f01b6) (w 0x2c14c80b3000e 0xa4427800908de 0x2cec43d4043802e 0x12e1ad83970e72)) (q (w 0x220c19c84d31232 0x281c42f816d05da 0x5d4657804900da 0x2ee44f880470c2e) (w 0x33c04a8b5b05c6 0x5c014884f0086 0xa640598009000e 0x11200bc46f0016)))))) (q (q (q (q (q (w 0xbb2014c86b01ce 0x2e2021c86b01ce 0x42433084431802 0x7444282e30052) (w 0x42400b801b0192 0xf0a014c00b0cc2 0x2400380670092 0x33c23782990166)) (q (w 0x564171804305c6 0x5c4428029019e 0x5e005801b003a 0x2c14c80b30081) (w 0x11bc2478499023e 0x1b40254029802e 0x32bc0ba84d31232 0x99c5ad88830672))) (q (q (w 0x11c14582ed0c2e 0xb8c5ef80db02da 0x23a442f8009000e 0x5c247811f0052) (w 0x11bc00582990166 0x282c0c88540802f 0xa6289875d092a 0x21a2020c5bb0011)) (q (w 0x1f4c01484cd0156 0x12540058661198e 0xa600b815f0206 0x2d3409081ad0145) (w 0x1e40a4814b00aa 0x57c0048127098e 0x40c33087d3021a 0x144c05b8639092a)))) (q (q (q (w 0xf3c20386b48087 0x4340a58b4d029e 0xec04d801e808b 0xd4022816f01ea) (w 0x18e402183c101da 0x331c08680b70fa6 0x1254014800b0cc2 0x144c0af81030eba)) (q (w 0x16c0544017802e 0x2400d805d00fa 0x20c5db8000803f 0x162c00f81ee8053) (w 0xa41b98926803f 0x7401c801f005e 0x7e330858b0036 0x6c0048593009d))) (q (q (w 0x188c15a837a8053 0x213c28988f702a6 0x32400c80d50052 0x164c00f8a35036a) (w 0x198400d8009002e 0x23a200fc00b0212 0x7c2478499009e 0x2400b859308de)) (q (w 0x188c23240178036 0x197408180391826 0x5c0d9401f8a9e 0x18400a884c8053) (w 0x5c157885d10e2 0x540088878802b 0xabc42e88770016 0x26d45294011802e))))) (q (q (q (q (w 0x7040084015969e 0x4600b8285002e 0x46008852b0051 0x244373829b0031) (w 0x3c06340298d86 0x14da017c01b0022 0x35c06886e1067e 0xeec3a781bd0e6e)) (q (w 0x56444a8b330612 0x14003814505c6 0x5c157800f0012 0xd6017801b0022) (w 0x172423186350079 0x2400c899f09c6 0x1fa00cc64b0942 0xcdc29a839506ba))) (q (q (w 0x32c13c82ad08d2 0x19f403585b718ba 0x59c04d80670606 0x27c2b7814d0a2e) (w 0xbc00b864b0032 0xa40e3800b0202 0x1e8421a84a102c6 0x6c008800f0082)) (q (w 0x11cc29c4019806a 0x5640238295037e 0x2adc431800705c6 0x2400b82af09fa) (w 0x1400c800310d6 0x392014c01b0022 0x10403b815f010e 0x68c47285a90862)))) (q (q (q (w 0x64364852b002e 0xd600d8011000a 0x2ee455780d71769 0x22b430c86150882) (w 0xe14005829908be 0x6c00880050032 0x59c035806e8077 0x140c4c3802d0a8e)) (q (w 0x10403b803b09ea 0x84c1ae85070202 0x5c0038035026e 0x218c001886b0016) (w 0x44002801910d2 0x16014852b0036 0x6c0028593005d 0x164c0c440198012))) (q (q (w 0x6c00c8009000a 0xb2c34a4029802e 0x19bc10b82790ce6 0x297c1a5818d1582) (w 0xcb446480ff0e72 0x640f181b70c8a 0x2c2a782c30cbe 0x163c00b807f0052)) (q (w 0x142c5801b0012 0x260f880058022 0x2e17c81970099 0x5dc661835503b1) (w 0x123c074845101a6 0x1400683b90046 0x5e46f84488023 0x1d5407d8a710232))))))))) (q (q (q (q (q (q (w 0x564008853d082a 0xfb4266846f000e 0x28d400683b90046 0x96409f4011800a) (w 0x18b43d181f50d12 0x300425d840f0832 0xa7c62181590a7a 0x3a4228801104fe)) (q (w 0x8c2668443091e 0x1400e800d0772 0x1842e381690012 0x341dc84e10462) (w 0x2c43d4011800a 0x5a40088815110a 0x7427083ad091e 0x1400683b90012))) (q (q (w 0xde42b980008023 0x42000c65d020e 0x181a008c00502fe 0xb640fa85531216) (w 0xbbc3b3800505f2 0x110c0ac8afd0282 0x207460084bb0c5a 0xadc094889f152e)) (q (w 0x18407483490b8e 0xee40118001011a 0x1424784430462 0x66002833a8003) (w 0x641d680011101 0x2a5c6008661000a 0x8c401180110032 0x3424784430772)))) (q (q (q (w 0x6a43694001800a 0x3dc02986f5049a 0xaa41b0826b017a 0x65c66185dd12c2) (w 0x164c003813d0bb6 0x91c092401185f2 0x1ac04981cd0046 0x140ae80e9024e)) (q (w 0x13d411d807a8037 0x1be448183e30276 0x1a5433386730cea 0xd34461801b08ba) (w 0x5ec0528175051e 0x16542a781570e72 0x77c3cb801100fe 0x3f4099834905f2))) (q (q (w 0x164c0bf85c70366 0x7c403084510346 0x14000800d001e 0x4fc57980228037) (w 0x7635d8021014e 0x34007801b10f2 0x52007c0050002 0x56223816b013e)) (q (w 0x20f200dc2d90ecd 0x136426882e505ba 0x14e418f87b70276 0x6c34a86730cea) (w 0x5ec1a681590ed6 0x13f4003888b02ae 0x30cc10182f90b8e 0x1e00280090692))))) (q (q (q (q (w 0x207200dc00502fd 0x1400c800702fe 0x6400e889e800f 0x1e1878005000e) (w 0xabc25084e50029 0x3c00280e9000e 0x6002800d0002 0x1e00282e911c5)) (q (w 0x141a481c300c5 0x562c78b1e801f 0x218c425801110c1 0x14006401d90d6) (w 0x21ac00588608043 0xa4c148800e8047 0x1e6c08181350e1e 0x126417c81df0016))) (q (q (w 0x18a401c400f800a 0x1e8a014c1fb0e3e 0xa4c00a8251026a 0x3c071802902ea) (w 0x12642e380010046 0x3e002801f0b52 0x42c09786290395 0xa4c0b9844b076a)) (q (w 0x13d423f80290316 0x20440818241168a 0x41a48499001e 0x293c43f400f800a) (w 0x9c39c85d9051e 0x21ac00e802382c2 0x1400085c70692 0x3dc37e8748803b)))) (q (q (q (w 0x15a41368aaf06ce 0x330c4b082a90bb6 0xbe40cb813d0022 0x4644bc402981f6) (w 0xa4428802d82b2 0xd2401180fb146a 0x8e00280010b8e 0x157a014c00101cd)) (q (w 0x29bc19b838701b2 0x2d1429e83f1016a 0x171c1a4802902b2 0x140d585931132) (w 0xac07381fc8053 0x72401980710dba 0xa40ba8015022a 0x164c44c8001032e))) (q (q (w 0x2bec09d40158356 0x1ce40ab85e7051e 0x41a48161004e 0x38a014c0050b8e) (w 0xa400e8023002a 0x29c43aa8016802b 0x2b40ac81191666 0x2064091880f102e)) (q (w 0xdc0078029002a 0x120c1d28172801f 0x18d41a58a970256 0x7ec38f87110c52) (w 0xed200ac0050932 0x5cc0a8844b032a 0x21c21982550752 0x16a424c85c70692)))))) (q (q (q (q (q (w 0x77c3cf4017800a 0xa4c1478a97002e 0x1444f80150316 0x215c448802c802b) (w 0x3c40e889f002a 0xafc00480370042 0xf445a3400f800a 0x2c340c3818b048e)) (q (w 0x5644bc80630642 0x171c09f805909ae 0x21c2198a130042 0x1e5c0ae82f90b52) (w 0xc43c881303be 0x2174295800910e2 0x3c01b88750002 0xb44264015800a))) (q (q (w 0x21c40018879002a 0x400788751026 0x97a001c009006e 0xbe44c9800f89e6) (w 0x542c7800e802b 0x11bc0f182f90b52 0x165400a400f8002 0x624619859304be)) (q (w 0x11bc00081e3001e 0x32007c46f01fa 0x11bc004800f0332 0x3e00280030002) (w 0x3c0018001022d 0x1400089588007 0x1419d8002801f 0xfc24a800a8007)))) (q (q (q (w 0x3407c884b025a 0x6bc004813d0bb2 0x14000800310be 0xfc0128188802b) (w 0x4ec2f3802701f2 0x400686c9000e 0x2184006c00502ae 0x217c0078867002a)) (q (w 0x382007c0030002 0x1413a4015800a 0x760028348802f 0x4fa011c0050315) (w 0x141754025800a 0xae00281828053 0x9a016c00502ad 0x1415b4027800a))) (q (q (w 0x2e0058880800b 0x5c00a80290275 0x23c00380158472 0x2c3648a3301f2) (w 0x213a005c1290932 0x4643e88810022 0x4436484950261 0x6cc09485630016)) (q (w 0x84001800f065a 0x5404740098012 0x264005ca3301f2 0x144428495093a) (w 0x1c19685630366 0x3c0108003096e 0x9452740058012 0x5842ec85e70d4a))))) (q (q (q (w 0x400e85c7004e 0x56c00f82f90042 0xabc12d80131102 0x26002800310f6) (w 0x1c005800d0131 0x843648495093a 0xac2f3813a8017 0x222a006c001005a)) (q (w 0x1c045800d0016 0xcb42e386c9007e 0x8c03940078042 0x40c28980c9021e) (w 0x19740da8595092a 0x1400380088017 0xc0188005801e 0x125402840078042))) (q (w 0x158c0018815000e 0x205a003c021000a 0xc40a80070016 0x6440e4007800a) (w 0x14000800700d2 0x1b0006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h14 h15 h28 h32 h44 h58 h59 h62 h64 h76 h78 h79 h92 h114 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4044,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),(R u120 Z2904 120)⟩,⟨⟨Z180,Z4138,Z180,Z180⟩,Z1293,Z2219,Z3194⟩,⟨(R u79 (R u76 Z544 76) 79),(R Z1579 u15 15),Z2394,Z3446⟩,⟨(R u114 Z922 114),Z1814,Z2642,Z3867⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,(R u120 Z2043 120),(R u121 Z2932 121)⟩,⟨⟨(R u79 Z346 79),(R Z4167 u62 62),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1358,(R u76 Z2262 76),Z3231⟩,⟨(R u92 (R u76 Z607 76) 92),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2425,Z3524⟩,⟨Z959,Z1865,(R u120 Z2680 120),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4098,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1169 85),(R u57 Z2080 57),(R u121 Z2975 121)⟩,⟨(R u65 Z434 65),(R (R u92 Z1442 92) u96 96),(R u101 Z2311 101),Z3296⟩,⟨(R (R u14 Z693 14) u142 142),Z1749,Z2483,Z3644⟩,⟨Z995,(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101),Z4003⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4117,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1229 u96 96),Z2161,(R u121 Z3041 121)⟩,⟨(R u76 Z488 76),(R u32 Z1511 32),Z2361,Z3327⟩,⟨(R u79 Z812 79),Z1775,(R u114 Z2593 114),Z3755⟩,⟨Z1038,(R u101 Z1936 101),(R Z2830 u56 56),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1079 21),(R u101 Z1998 101),(R u120 Z2909 120)⟩,⟨⟨(R u76 Z187 76),Z4149,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2250,Z3200⟩,⟨(R u76 Z548 76),(R u79 Z1596 79),Z2409,Z3495⟩,⟨(R u114 Z928 114),Z1821,Z2646,Z3899⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4082,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),Z2048,(R u121 Z2936 121)⟩,⟨(R Z379 u136 136),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u76 Z2267 76),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z618,(R u37 (R u1 Z1672 1) 37),Z2429,Z3551⟩,⟨Z971,Z1869,(R u120 (R u114 Z2685 114) 120),Z3983⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,(R u32 Z1187 32),(R u121 Z2102 121),(R u121 Z2979 121)⟩,⟨(R u65 Z449 65),(R u21 Z1458 21),(R u101 Z2322 101),(R u120 Z3304 120)⟩,⟨(R u79 Z771 79),Z1753,Z2487,Z3651⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1896 101),(R u120 (R u114 Z2791 114) 120),Z4011⟩⟩,⟨⟨⟨Z139,(R Z4122 u62 62),Z139,Z139⟩,(R u57 Z1245 57),Z2167,(R u57 Z3117 57)⟩,⟨(R u76 Z501 76),Z1533,Z2372,Z3357⟩,⟨(R u21 (R u1 Z847 1) 21),Z1788,Z2606,Z3769⟩,⟨(R u21 Z1049 21),(R u101 Z1940 101),(R u120 Z2840 120),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4054,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),Z2016,(R u57 Z2924 57)⟩,⟨⟨Z286,Z4156,Z286,Z286⟩,(R u92 Z1326 92),Z2254,Z3207⟩,⟨(R u79 Z557 79),(R Z1601 u96 96),Z2414,Z3501⟩,⟨Z941,(R (R Z1839 u44 44) u164 164),Z2657,Z3904⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4086,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),(R u120 Z2054 120),(R u121 Z2940 121)⟩,⟨Z403,Z1384,Z2276,Z3260⟩,⟨(R u79 Z660 79),(R u101 (R u65 Z1698 65) 101),Z2444,Z3612⟩,⟨Z982,(R u37 Z1875 37),(R u114 Z2689 114),Z3989⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4107,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1199 32),Z2117,(R u121 Z3026 121)⟩,⟨(R u14 Z465 14),(R u85 Z1487 85),(R u14 Z2333 14),Z3318⟩,⟨(R u79 Z776 79),(R u114 Z1758 114),(R u114 Z2577 114),Z3666⟩,⟨(R u92 Z1017 92),Z1905,(R u120 Z2795 120),Z4015⟩⟩,⟨⟨⟨Z157,Z4127,Z157,Z157⟩,(R u121 Z1265 121),Z2188,(R u121 Z3132 121)⟩,⟨Z528,Z1553,(R Z2380 u78 78),Z3417⟩,⟨(R u85 (R u65 Z873 65) 85),Z1798,(R (R Z2616 u59 59) u179 179),Z3821⟩,⟨(R u85 Z1060 85),(R u37 Z1960 37),Z2850,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),Z2029,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z334 79),Z4160,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1341,(R u76 Z2258 76),Z3211⟩,⟨(R u92 (R u76 Z599 76) 92),(R u32 Z1620 32),(R u79 Z2418 79),Z3517⟩,⟨Z946,(R (R Z1844 u44 44) u164 164),(R u114 Z2676 114),Z3909⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4092,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨(R u1 Z408 1),(R u92 (R u76 Z1430 76) 92),(R u37 Z2287 37),Z3291⟩,⟨(R u14 Z684 14),Z1723,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3637⟩,⟨Z988,(R u37 Z1885 37),(R u37 (R u21 Z2716 21) 37),Z3996⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4112 u62 62),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1218 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R u14 Z477 14),Z1500,(R u14 Z2344 14),Z3322⟩,⟨(R u32 (R u14 Z793 14) 32),Z1771,(R u114 Z2589 114),Z3690⟩,⟨(R u92 Z1023 92),(R u37 Z1912 37),Z2806,Z4020⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4132,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u121 Z1277 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u32 Z1560 32),Z2385,Z3427⟩,⟨Z897,Z1808,Z2630,Z3825⟩,⟨(R u85 Z1066 85),(R u37 Z1972 37),(R u120 Z2890 120),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4045,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1076,(R u101 Z1995 101),(R u120 Z2906 120)⟩,⟨⟨(R u76 Z182 76),(R Z4139 u62 62),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1305,Z2220,Z3197⟩,⟨(R u79 (R u76 Z545 76) 79),(R u79 Z1591 79),Z2399,Z3488⟩,⟨(R u114 Z924 114),Z1817,Z2643,Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4079,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),(R u120 Z2045 120),(R u121 Z2933 121)⟩,⟨(R Z349 u69 69),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2263,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u92 (R u76 Z610 76) 92),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u79 Z2426 79),Z3525⟩,⟨Z962,Z1866,Z2681,Z3917⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4099 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),(R u121 Z2093 121),(R u121 Z2976 121)⟩,⟨(R u65 Z437 65),(R u21 Z1449 21),(R u101 Z2316 101),(R u120 Z3298 120)⟩,⟨(R (R u14 Z695 14) u142 142),(R u114 Z1750 114),Z2484,Z3645⟩,⟨Z1001,(R u101 Z1892 101),(R u101 (R u85 Z2745 85) 101),Z4004⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4118,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1235,Z2164,Z3052⟩,⟨(R u76 Z489 76),(R u32 (R u14 Z1512 14) 32),Z2366,Z3328⟩,⟨(R u76 Z821 76),Z1782,Z2594,Z3756⟩,⟨(R u21 Z1044 21),(R u101 Z1937 101),(R u120 Z2837 120),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4051,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1081 21),(R u101 Z2000 101),(R u120 Z2910 120)⟩,⟨⟨Z190,Z4151,Z190,Z190⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2251,Z3204⟩,⟨(R u79 Z551 79),Z1597,Z2411,Z3496⟩,⟨(R u114 Z929 114),Z1822,Z2647,Z3900⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4083,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1141 21),(R u120 Z2049 120),(R u121 Z2937 121)⟩,⟨Z386,(R u92 Z1372 92),(R u76 Z2268 76),Z3239⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 (R u1 Z1677 1) 37),Z2435,Z3557⟩,⟨Z972,Z1870,(R u120 (R u114 Z2686 114) 120),Z3984⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4103,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1190 32),(R u121 Z2106 121),(R u121 (R u114 Z2980 114) 121)⟩,⟨(R u65 Z450 65),(R u85 Z1475 85),Z2325,(R u120 Z3307 120)⟩,⟨(R u79 Z772 79),(R u114 Z1754 114),Z2488,Z3661⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1898 101),(R u120 (R u114 Z2792 114) 120),Z4012⟩⟩,⟨⟨⟨Z141,Z4123,Z141,Z141⟩,(R u57 Z1248 57),Z2168,(R u57 Z3118 57)⟩,⟨Z505,Z1544,(R Z2377 u78 78),Z3359⟩,⟨(R u21 (R u1 Z849 1) 21),Z1791,Z2607,Z3773⟩,⟨(R u21 Z1050 21),Z1957,(R u120 Z2841 120),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4055,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1105 85),Z2020,(R u57 Z2925 57)⟩,⟨⟨Z289,Z4157,Z289,Z289⟩,(R u92 Z1328 92),Z2255,Z3208⟩,⟨Z558,(R u32 Z1608 32),(R u79 Z2415 79),Z3503⟩,⟨Z943,(R (R Z1840 u44 44) u164 164),Z2667,Z3905⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4089,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1154 u151 151),(R u120 Z2056 120),(R u121 Z2941 121)⟩,⟨Z404,Z1393,(R u37 Z2278 37),Z3261⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 (R u65 Z1703 65) 101),Z2450,Z3613⟩,⟨Z983,(R u37 Z1878 37),(R u120 Z2690 120),Z3991⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4108,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1205 u56 56),Z2135,(R u121 Z3027 121)⟩,⟨(R u14 Z466 14),(R u85 Z1490 85),(R u14 Z2336 14),Z3319⟩,⟨Z777,Z1760,(R u114 Z2583 114),Z3668⟩,⟨(R u92 Z1020 92),(R u37 Z1906 37),(R u114 Z2796 114),Z4016⟩⟩,⟨⟨⟨Z160,Z4128,Z160,Z160⟩,(R u121 Z1268 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨Z532,(R u32 Z1554 32),(R Z2381 u78 78),Z3418⟩,⟨(R u85 (R u65 Z875 65) 85),Z1799,(R (R Z2618 u59 59) u179 179),Z3822⟩,⟨(R u85 Z1061 85),(R u37 Z1961 37),Z2858,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R Z2034 u56 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u79 Z335 79),Z4161,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1352,(R u76 Z2259 76),Z3225⟩,⟨(R u92 (R u76 Z601 76) 92),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2420,Z3519⟩,⟨Z954,Z1845,(R u114 Z2677 114),Z3911⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4093,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1166 85),(R u57 Z2070 57),(R u121 Z2945 121)⟩,⟨(R u1 Z414 1),(R u92 (R u76 Z1434 76) 92),(R u37 Z2290 37),(R u120 Z3292 120)⟩,⟨(R u14 Z690 14),Z1727,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3639⟩,⟨Z989,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2719 21) 37),Z3997⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4113,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1221 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨(R u14 Z478 14),(R u32 Z1501 32),(R u14 Z2347 14),Z3323⟩,⟨(R u32 Z797 32),Z1772,(R u114 Z2590 114),Z3694⟩,⟨(R u92 Z1026 92),(R u101 Z1932 101),Z2823,Z4021⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4134,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u121 Z1280 121),Z2201,(R u121 Z3150 121)⟩,⟨(R u76 Z541 76),(R u32 Z1562 32),Z2387,Z3428⟩,⟨Z900,Z1809,Z2636,Z3854⟩,⟨(R u85 Z1068 85),(R u101 Z1985 101),(R u120 Z2893 120),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4047,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1077 21),(R u101 Z1996 101),(R u120 Z2907 120)⟩,⟨⟨(R u76 Z184 76),Z4140,(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2221,Z3198⟩,⟨(R u76 Z546 76),Z1592,(R Z2406 u15 15),Z3489⟩,⟨(R u114 Z925 114),Z1818,Z2644,Z3870⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4080,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),Z2046,(R u121 Z2934 121)⟩,⟨Z353,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u76 Z2264 76),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u92 (R u76 Z611 76) 92),Z1659,(R u79 Z2427 79),Z3545⟩,⟨Z967,Z1867,Z2683,Z3981⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4100 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1171 85),(R u121 Z2096 121),(R u121 (R u114 Z2977 114) 121)⟩,⟨(R u65 Z440 65),(R u21 Z1452 21),(R u101 Z2317 101),(R u120 Z3301 120)⟩,⟨(R u79 Z753 79),Z1751,Z2485,Z3647⟩,⟨Z1002,(R u101 Z1894 101),(R u101 (R u85 Z2746 85) 101),Z4007⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4119,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1239 57),Z2165,Z3099⟩,⟨(R u76 Z499 76),(R u32 (R u14 Z1514 14) 32),Z2367,Z3351⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,Z2600,Z3765⟩,⟨(R u21 Z1046 21),(R u101 Z1938 101),(R u120 Z2838 120),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4052,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1082 21),Z2009,(R u120 Z2911 120)⟩,⟨⟨(R u14 Z261 14),(R Z4152 u62 62),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1319,Z2252,Z3205⟩,⟨Z554,(R u79 Z1598 79),(R u79 Z2412 79),Z3498⟩,⟨Z930,Z1824,Z2655,Z3901⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),(R u120 Z2051 120),(R u121 Z2938 121)⟩,⟨Z400,(R u92 Z1374 92),(R u76 Z2269 76),Z3258⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1678 1) 37),Z2437,Z3560⟩,⟨Z980,(R u37 Z1873 37),(R u114 Z2687 114),Z3985⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4104,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1193 32),(R u121 Z2109 121),(R u121 (R u114 Z2981 114) 121)⟩,⟨Z455,(R u85 Z1481 85),Z2329,(R Z3313 u96 96)⟩,⟨(R u79 Z773 79),(R u114 Z1755 114),(R Z2511 u50 50),Z3663⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1901 101),(R u120 Z2793 120),(R Z4013 u62 62)⟩⟩,⟨⟨⟨Z151,Z4124,Z151,Z151⟩,(R u57 Z1251 57),Z2169,(R u57 Z3124 57)⟩,⟨(R Z510 u78 78),(R (R Z1547 u78 78) u96 96),(R Z2378 u78 78),Z3378⟩,⟨(R u85 (R u65 Z862 65) 85),Z1796,Z2613,Z3774⟩,⟨(R u21 Z1052 21),Z1958,(R u120 Z2842 120),(R Z4032 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),Z2022,(R u57 Z2926 57)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4158 u62 62),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1331,(R u76 Z2256 76),Z3209⟩,⟨(R u92 (R u76 Z594 76) 92),(R u32 Z1609 32),Z2416,Z3505⟩,⟨Z944,(R (R Z1842 u44 44) u164 164),(R u120 (R u114 Z2674 114) 120),Z3907⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4090,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),(R u120 Z2057 120),(R u121 Z2942 121)⟩,⟨Z405,(R u92 (R u76 Z1423 76) 92),(R u37 Z2281 37),Z3262⟩,⟨(R u14 Z681 14),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩,⟨Z984,(R u37 Z1879 37),(R u120 Z2692 120),Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4109,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1214,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3028 121)⟩,⟨Z469,(R u85 Z1493 85),Z2340,Z3320⟩,⟨(R u32 (R u14 Z791 14) 32),Z1765,(R u114 Z2586 114),Z3670⟩,⟨Z1021,(R u37 Z1907 37),(R u114 Z2797 114),Z4017⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4130,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u121 Z1271 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R (R Z533 u12 12) u15 15),(R u32 Z1557 32),Z2382,Z3424⟩,⟨Z883,Z1800,(R (R Z2619 u59 59) u179 179),Z3823⟩,⟨(R u85 Z1064 85),(R u37 Z1969 37),(R u120 Z2887 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4062,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1110 85),(R Z2035 u56 56),(R u121 Z2930 121)⟩,⟨⟨(R u79 Z343 79),(R Z4165 u62 62),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1353,Z2260,Z3226⟩,⟨(R u92 (R u76 Z603 76) 92),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u79 Z2421 79),Z3521⟩,⟨Z956,Z1848,(R u120 Z2678 120),Z3913⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),(R u57 Z2074 57),(R u121 Z2973 121)⟩,⟨(R u1 Z420 1),(R u92 (R u76 Z1436 76) 92),(R u101 Z2304 101),Z3293⟩,⟨(R u14 Z691 14),(R Z1735 u50 50),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3641⟩,⟨Z990,(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37),Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1224 120),Z2154,(R u121 Z3039 121)⟩,⟨Z479,(R u32 (R u14 Z1503 14) 32),Z2356,Z3325⟩,⟨(R u79 (R u76 Z808 76) 79),Z1773,(R u114 Z2591 114),Z3752⟩,⟨(R u92 Z1029 92),(R u101 Z1933 101),Z2824,Z4022⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4135,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1282,Z2217,Z3155⟩,⟨(R u76 Z542 76),Z1566,Z2388,Z3430⟩,⟨(R Z906 u50 50),Z1811,Z2639,Z3865⟩,⟨(R u85 Z1069 85),(R u101 Z1986 101),(R u120 Z2902 120),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4048 u62 62),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1078 21),(R u101 Z1997 101),(R u120 Z2908 120)⟩,⟨⟨(R u76 Z185 76),Z4148,(R u76 Z185 76),(R u76 Z185 76)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2222,Z3199⟩,⟨(R u76 Z547 76),(R u79 Z1595 79),(R Z2408 u15 15),Z3491⟩,⟨(R u114 Z927 114),Z1819,Z2645,Z3871⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4081,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1133 21),(R u120 Z2047 120),(R u121 Z2935 121)⟩,⟨Z372,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u76 Z2265 76),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z613 76),(R u37 (R u1 Z1666 1) 37),(R u79 Z2428 79),Z3546⟩,⟨Z969,Z1868,(R u120 (R u114 Z2684 114) 120),Z3982⟩⟩,⟨⟨⟨Z87,Z4101,Z87,Z87⟩,Z1182,(R u121 Z2100 121),(R u121 Z2978 121)⟩,⟨(R u65 Z446 65),(R u21 Z1456 21),(R u101 Z2320 101),Z3302⟩,⟨(R u79 Z760 79),(R u114 Z1752 114),Z2486,Z3649⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1895 101),(R u120 (R u114 Z2790 114) 120),Z4008⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4121,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1242 57),Z2166,Z3105⟩,⟨(R u76 Z500 76),(R u14 Z1517 14),Z2369,Z3352⟩,⟨(R u21 (R u1 Z842 1) 21),Z1787,Z2604,Z3767⟩,⟨(R u21 Z1048 21),(R u101 Z1939 101),(R u120 Z2839 120),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4053,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1103 85),Z2011,(R u57 Z2923 57)⟩,⟨⟨(R Z270 u5 5),Z4153,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1325 92),(R u76 Z2253 76),Z3206⟩,⟨(R u79 Z556 79),(R u79 Z1599 79),Z2413,Z3500⟩,⟨Z936,Z1831,Z2656,Z3902⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4085,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1143 21),Z2052,(R u121 Z2939 121)⟩,⟨Z401,(R u92 Z1376 92),Z2270,Z3259⟩,⟨(R u79 Z657 79),(R u101 (R u65 Z1692 65) 101),Z2439,Z3606⟩,⟨Z981,(R u37 Z1874 37),(R u114 Z2688 114),Z3986⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4105,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1196 32),Z2112,(R u121 Z2982 121)⟩,⟨Z459,(R u85 Z1482 85),Z2330,Z3317⟩,⟨(R u79 Z775 79),(R u114 Z1757 114),(R u121 (R u114 Z2516 114) 121),Z3665⟩,⟨Z1016,(R u101 (R Z1904 u69 69) 101),(R u120 Z2794 120),(R Z4014 u62 62)⟩⟩,⟨⟨⟨Z153,Z4126,Z153,Z153⟩,Z1256,Z2170,(R Z3129 u62 62)⟩,⟨Z512,(R (R Z1550 u78 78) u96 96),(R Z2379 u78 78),Z3412⟩,⟨(R u85 (R u65 Z868 65) 85),Z1797,(R (R Z2615 u59 59) u179 179),Z3820⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),Z2849,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1107 85),Z2026,(R u57 Z2927 57)⟩,⟨⟨(R u79 Z331 79),(R Z4159 u62 62),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1339,Z2257,Z3210⟩,⟨(R u92 (R u76 Z597 76) 92),(R u32 Z1614 32),(R u79 Z2417 79),Z3506⟩,⟨Z945,(R (R Z1843 u44 44) u164 164),(R u114 Z2675 114),Z3908⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4091,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),Z2064,(R u121 Z2943 121)⟩,⟨Z406,(R u92 (R u76 Z1428 76) 92),(R u37 Z2284 37),Z3263⟩,⟨(R u14 Z683 14),Z1712,(R (R Z2457 u44 44) u176 176),Z3635⟩,⟨Z985,(R u37 Z1882 37),Z2700,Z3994⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4111,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u120 Z1215 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R u14 Z476 14),Z1496,(R u14 Z2342 14),Z3321⟩,⟨(R u14 Z792 14),Z1770,(R u114 Z2588 114),Z3689⟩,⟨Z1022,(R u37 Z1910 37),(R u114 Z2798 114),Z4018⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4131 u62 62),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u121 Z1274 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨(R (R Z534 u12 12) u15 15),(R u32 Z1558 32),Z2383,Z3425⟩,⟨Z894,Z1801,(R (R Z2620 u59 59) u179 179),Z3824⟩,⟨(R u85 Z1065 85),(R u37 Z1970 37),(R u120 Z2889 120),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4063 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),Z2042,(R u121 Z2931 121)⟩,⟨⟨(R u79 Z344 79),Z4166,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1355,Z2261,Z3227⟩,⟨(R u92 (R u76 Z605 76) 92),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u79 Z2424 79),Z3522⟩,⟨Z957,Z1855,(R u120 Z2679 120),Z3915⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4097,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R u57 Z2076 57),(R u121 (R u114 Z2974 114) 121)⟩,⟨(R Z429 u137 137),(R u92 (R u76 Z1440 76) 92),(R u101 Z2310 101),(R u120 Z3295 120)⟩,⟨(R (R u14 Z692 14) u142 142),(R Z1737 u50 50),Z2482,Z3642⟩,⟨Z992,(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101),Z4000⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4115,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1227 120),Z2158,(R u121 Z3040 121)⟩,⟨(R Z483 u12 12),(R u14 Z1506 14),Z2358,Z3326⟩,⟨(R u79 (R u76 Z810 76) 79),Z1774,(R u114 Z2592 114),Z3754⟩,⟨(R u92 Z1033 92),(R u101 Z1934 101),(R Z2829 u56 56),Z4023⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4136,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1288,Z2218,Z3187⟩,⟨(R u79 (R u76 Z543 76) 79),Z1571,Z2390,Z3445⟩,⟨(R Z908 u50 50),Z1813,Z2641,Z3866⟩,⟨(R u85 Z1073 85),(R u101 Z1987 101),(R u120 Z2903 120),Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
