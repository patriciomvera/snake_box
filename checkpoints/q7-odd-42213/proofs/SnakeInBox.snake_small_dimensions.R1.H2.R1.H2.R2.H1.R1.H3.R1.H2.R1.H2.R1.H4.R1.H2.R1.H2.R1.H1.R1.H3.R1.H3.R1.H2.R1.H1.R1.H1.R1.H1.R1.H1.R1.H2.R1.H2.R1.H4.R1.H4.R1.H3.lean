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
private def s2601304 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686309) (lf 50583239802948) (lf 16443416757)) (node (lf 11342520453) (lf 12282290327) (lf 9224371956933029675162) (lf 3350935)) (node (lf 12282159239) (lf 14295801989) (lf 141302345441441) (lf 98965710602256)) (node (lf 99517413499013) (lf 14027432133) (lf 2056427) (lf 116560447045686))) (node (node (lf 873787397950718084) (lf 11745419407) (lf 1761367) (lf 9445854497302812360920)) (node (lf 927837190414786694) (lf 9224227824150620029082) (lf 761941) (lf 3326245)) (node (lf 972865490509791368) (lf 127008023060679) (lf 1099008066618687652) (lf 12215148598)) (node (lf 127005338443943) (lf 7449862223) (lf 17114718383) (lf 15435874371))) (node (node (lf 7231862348606289805445) (lf 797232803100295312) (lf 123709622509781) (lf 8188166236)) (node (lf 12013723795) (lf 17114325175) (lf 12913153249393756520526) (lf 3342661)) (node (lf 999903581619568790) (lf 114912455614661) (lf 9076843046387410583718) (lf 16643981347)) (node (lf 468400752277372964) (lf 53331750363153) (lf 1071986469257216176) (lf 136352864600136))) (node (node (lf 13356032135) (lf 3557179428) (lf 136904298930377) (lf 9408965512754617893054)) (node (lf 12147925125) (lf 1728707) (lf 14967038159) (lf 3228003)) (node (lf 417827) (lf 1794253) (lf 2040041) (lf 139649252048936)) (node (lf 10994736881380318609442) (lf 15101206673) (lf 2056439) (lf 15033262176)))) (node (node (node (lf 548871) (lf 15906218125) (lf 50583239688212) (lf 16712130743)) (node (lf 13490266249) (lf 12282405033) (lf 6510321755) (lf 3178765)) (node (lf 118209782145171) (lf 56630151028807) (lf 9445746397716005126304) (lf 116557896908816)) (node (lf 1368103) (lf 15906480325) (lf 1941677) (lf 12214689846))) (node (node (lf 4630585349) (lf 1450033) (lf 51682885648406) (lf 1007675)) (node (lf 114908697059465) (lf 1564735) (lf 1008927827197329612) (lf 3162411)) (node (lf 14698111123) (lf 118211393151111) (lf 495453140528414790) (lf 13422362659)) (node (lf 127005875298439) (lf 14966989007) (lf 16040960233) (lf 1597547))) (node (node (lf 4764803079) (lf 3557187603) (lf 123709622509769) (lf 69826438225983)) (node (lf 1220629) (lf 4161142816) (lf 140202833862875) (lf 3195211)) (node (lf 1318945) (lf 7969930299079227113608) (lf 66527500755017) (lf 98967321215016)) (node (lf 97318121824421) (lf 14027448521) (lf 1007715) (lf 126458065109076))) (node (node (lf 40134925950983) (lf 9002857884217955877012) (lf 9150593986187843240136) (lf 17249018081)) (node (lf 954862087049461892) (lf 46734143692805) (lf 1843297) (lf 3244397)) (node (lf 1466531) (lf 1925327) (lf 16712016041) (lf 109963242962996)) (node (lf 1925293) (lf 6107603027) (lf 2056419) (lf 15435915366)))) (node (node (node (lf 1204357) (lf 4228259887) (lf 121510599237829) (lf 16577781975)) (node (lf 95117487743109) (lf 2039991) (lf 53332555767885) (lf 3277079)) (node (lf 118209782145159) (lf 56629748359175) (lf 13060772241828601151522) (lf 15771762704)) (node (lf 30239321546759) (lf 8707854109071898083468) (lf 69826438291535) (lf 13422362691))) (node (node (lf 9463472261) (lf 3288702993) (lf 122609976631495) (lf 17114816731)) (node (lf 7674638256168252850312) (lf 8523341879) (lf 1826911) (lf 3309867)) (node (lf 17593931038732) (lf 8486466157489704943750) (lf 495452590436827174) (lf 14362001443)) (node (lf 8486322024707295297670) (lf 16040714439) (lf 17248936145) (lf 17046683715))) (node (node (lf 9597689991) (lf 12550840499) (lf 14564384969) (lf 69826371108926)) (node (lf 3556941829) (lf 393248) (lf 15101321431) (lf 3342667)) (node (lf 6509830161) (lf 647245) (lf 1908967) (lf 109962437656616)) (node (lf 128104984289447) (lf 123709085556937) (lf 811059) (lf 139652204838996))) (node (node (lf 9740205138888510980100) (lf 30239992635415) (lf 14832853203) (lf 3195139)) (node (lf 1252030384766599174) (lf 13758963909) (lf 53332622934096) (lf 3244399)) (node (lf 29139809902597) (lf 1679437) (lf 1925227) (lf 126455917625396)) (node (lf 1532067) (lf 14430150867) (lf 1859763) (lf 16643981419)))) (node (node (node (lf 1335431) (lf 7449600047) (lf 9003002018649834406036) (lf 17249018101)) (node (lf 9731956871) (lf 136351657132200) (lf 6510321741) (lf 3178789)) (node (lf 1220745) (lf 98530627489893313900199942) (lf 1099008067021586628) (lf 11275624488)) (node (lf 56628540137479) (lf 7449747535) (lf 17114718439) (lf 14362001475))) (node (node (lf 13221601413) (lf 11879702673) (lf 9076798002144061571222) (lf 8255283293)) (node (lf 3422740499) (lf 140200551866551) (lf 69825498701911) (lf 3350935)) (node (lf 10403111055) (lf 360328107062231048) (lf 131407143297191) (lf 15435874339)) (node (lf 26940786663433) (lf 8781650092566125265038) (lf 17248886961) (lf 123158724870216))) (node (node (lf 11208351879) (lf 12550824083) (lf 15101272277) (lf 9445881521099734106302)) (node (lf 10182981059645083369476) (lf 680003) (lf 140202699612375) (lf 3211615)) (node (lf 15100813457) (lf 745539) (lf 16712016103) (lf 126455112319016)) (node (lf 385069) (lf 14027432081) (lf 2056437) (lf 15772336214))) (node (node (lf 11342520455) (lf 30239925518358) (lf 16846151899) (lf 3260675)) (node (lf 14429642899) (lf 13490495621) (lf 141302345490649) (lf 3252619)) (node (lf 95119098552453) (lf 6241755205) (lf 1007723) (lf 139650057355316)) (node (lf 3288703013) (lf 14430134419) (lf 16712114389) (lf 139654620758136))))) (node (node (node (node (lf 286725) (lf 15906250925) (lf 50583239802900) (lf 17114800375)) (node (lf 13490004101) (lf 16577388711) (lf 1810525) (lf 3178761)) (node (lf 14429642887) (lf 7822338331541218279556) (lf 9445746397716005191888) (lf 100065222246416)) (node (lf 12148121765) (lf 14832771277) (lf 1941613) (lf 117659958689846))) (node (node (lf 1089541) (lf 16040452263) (lf 52232641470487) (lf 2056315)) (node (lf 1187857) (lf 12685099188) (lf 761933) (lf 3211559)) (node (lf 1269787) (lf 118210990497927) (lf 1099008067021340836) (lf 548899)) (node (lf 127005875314855) (lf 7449731087) (lf 140203773452495) (lf 15436636262))) (node (node (lf 1105927) (lf 1466419) (lf 119311441764553) (lf 884828)) (node (lf 12013756563) (lf 17114325167) (lf 12913288357932669026382) (lf 3227975)) (node (lf 999903581619568782) (lf 110514274869385) (lf 9076870068535266164902) (lf 16644333688)) (node (lf 468396903785332744) (lf 12396576851988690042896) (lf 1153052362329948336) (lf 139651399532616))) (node (node (lf 7305658333200028598407) (lf 3557179412) (lf 15101272265) (lf 17249067257)) (node (lf 14295408773) (lf 1859779) (lf 17114587351) (lf 3309923)) (node (lf 811043) (lf 1925325) (lf 1908937) (lf 100067638165556)) (node (lf 1433773) (lf 8265082710607389065360) (lf 2023651) (lf 15772418144)))) (node (node (node (lf 548883) (lf 8707709976289488437388) (lf 121510599237843) (lf 17114783975)) (node (lf 7379454313395251101828) (lf 1499317) (lf 6241869909) (lf 3277077)) (node (lf 12282159239) (lf 43435608825863) (lf 9445746397715736690848) (lf 117657408552976)) (node (lf 30239724216359) (lf 13758931085) (lf 15906480301) (lf 15772074038))) (node (node (lf 2483200005) (lf 3288719401) (lf 47834259308566) (lf 8523833435)) (node (lf 6493974569610265067656) (lf 4228341815) (lf 123160135155924) (lf 3195179)) (node (lf 14698373275) (lf 127008023044231) (lf 495453140528414758) (lf 13423108168)) (node (lf 6715398561535624495238) (lf 16040730831) (lf 17248936173) (lf 1925315))) (node (node (lf 2617434119) (lf 3959873587) (lf 136904298930391) (lf 69827176546398)) (node (lf 3556941843) (lf 507952) (lf 15101321435) (lf 3244363)) (node (lf 270353) (lf 8560262138234951729288) (lf 66527500754985) (lf 100066832859176)) (node (lf 11342766245) (lf 15101206735) (lf 1007699) (lf 14227955796))) (node (node (lf 40134925950981) (lf 1499191) (lf 6376104027) (lf 141304291852512)) (node (lf 1237015) (lf 11953832472922519257092) (lf 53332690051153) (lf 3309933)) (node (lf 1859747) (lf 1794243) (lf 15638012073) (lf 116560312827956)) (node (lf 1433763) (lf 5704933395) (lf 2056403) (lf 15772467302)))) (node (node (node (lf 1335429) (lf 7449485359) (lf 119311307415701) (lf 16577781943)) (node (lf 112709673787525) (lf 1482921) (lf 6510321749) (lf 3293463)) (node (lf 10805764245) (lf 56630687948871) (lf 1892579) (lf 136349106503696)) (node (lf 56628540153895) (lf 1695823) (lf 69826438291503) (lf 13423370312))) (node (node (lf 11074084997) (lf 3288670225) (lf 122609976533143) (lf 17114816699)) (node (lf 7674638256168252833928) (lf 8523341871) (lf 53332690034775) (lf 3326251)) (node (lf 50579682574348) (lf 1646665) (lf 131407277777095) (lf 14362632278)) (node (lf 1384489) (lf 13893165199) (lf 17248936113) (lf 17047249022))) (node (node (lf 10134560903) (lf 12148170899) (lf 16711885015) (lf 141304358985967)) (node (lf 5704425477) (lf 1597507) (lf 140202833862863) (lf 3178833)) (node (lf 1319057) (lf 630851) (lf 16712016103) (lf 116559507521576)) (node (lf 11879653541) (lf 14027432137) (lf 679987) (lf 123159664394326))) (node (node (lf 9731907719) (lf 34638307581975) (lf 16846135515) (lf 3219847)) (node (lf 1252047976952643590) (lf 112713432342661) (lf 53332622934048) (lf 3260783)) (node (lf 29140078338053) (lf 5436448837) (lf 893035) (lf 12080472116)) (node (lf 1925307) (lf 14698586323) (lf 1728691) (lf 16644923512)))) (node (node (node (lf 1597575) (lf 11879702695) (lf 9002984002601856041108) (lf 17249018089)) (node (lf 11745239183) (lf 12819325083) (lf 794717) (lf 3195173)) (node (lf 1777813) (lf 98531217785703672605851654) (lf 1099008067021586596) (lf 12080021539)) (node (lf 88858040197222780681601030) (lf 6375989319) (lf 16040911055) (lf 14362894422))) (node (node (lf 11074183301) (lf 11879686313) (lf 9076770979996205891734) (lf 8188166236)) (node (lf 10134659219) (lf 17114325179) (lf 69825498701903) (lf 3178821)) (node (lf 14966513807) (lf 468414498119122952) (lf 9076870068535266394310) (lf 15436374118)) (node (lf 26940786647049) (lf 1712209) (lf 15638077617) (lf 126457259802696))) (node (node (lf 13355835527) (lf 6863008549520194945170) (lf 136903762026697) (lf 9445881521099733975230)) (node (lf 12147925139) (lf 811075) (lf 14967070935) (lf 3244383)) (node (lf 1335331) (lf 12175328519692063703106) (lf 15638257865) (lf 11275165736)) (node (lf 483373) (lf 15101206729) (lf 2007267) (lf 136353804124246))) (node (node (lf 13490004103) (lf 34088551759894) (lf 14967070875) (lf 3293443)) (node (lf 1237127) (lf 14295867589) (lf 123709890961617) (lf 3187075)) (node (lf 11611218085) (lf 7315497029) (lf 1941739) (lf 12214362166)) (node (lf 7315267629) (lf 8043744303020015894674) (lf 16712114357) (lf 7315267629))))) (node (node (node (node (lf 548869) (lf 11611185293) (lf 46734747664404) (lf 16712130791)) (node (lf 11342585993) (lf 105015642742935) (lf 53332555817045) (lf 3293449)) (node (lf 14429905047) (lf 1630279) (lf 8302034753247350751392) (lf 9664225296)) (node (lf 12148056197) (lf 15906513101) (lf 1639370194860736556) (lf 123157516910646))) (node (node (lf 1409359877) (lf 12819226767) (lf 52232641372183) (lf 1040507)) (node (lf 44533509398541) (lf 12685099180) (lf 123709890978005) (lf 3309863)) (node (lf 1270064576834265106) (lf 127007083520135) (lf 1892455) (lf 1335363)) (node (lf 127004935774343) (lf 4058707078566841466894) (lf 140203773452463) (lf 876611))) (node (node (lf 1543577607) (lf 3691421747) (lf 136903762043093) (lf 2089087)) (node (lf 14161240211) (lf 1144019321196298414) (lf 12913288357382577635406) (lf 3342663)) (node (lf 999903581619536014) (lf 128107132035271) (lf 9076870067985174806694) (lf 17046683683)) (node (lf 468400752277372936) (lf 12396644407632502292496) (lf 1153052362061512880) (lf 117661971955796))) (node (node (lf 1122313) (lf 29140413874196) (lf 16711950553) (lf 141304358969569)) (node (lf 14295670933) (lf 1613893) (lf 17114587343) (lf 3342691)) (node (lf 1351843) (lf 1695939) (lf 1908905) (lf 12080144436)) (node (lf 1417379) (lf 1728595) (lf 2023635) (lf 136354475212896)))) (node (node (node (lf 9518817198302440767492) (lf 1433647) (lf 121510330785941) (lf 17114783959)) (node (lf 1155085) (lf 16711606453) (lf 6241869909) (lf 3211543)) (node (lf 14429642887) (lf 56630687899719) (lf 9445746396616225063072) (lf 123154966773776)) (node (lf 25841275035655) (lf 14832738445) (lf 15906480301) (lf 136351656640566))) (node (node (lf 4630683653) (lf 3288719377) (lf 51682885550102) (lf 8523833403)) (node (lf 7674566190327676371080) (lf 8523341883) (lf 123160135155916) (lf 3244331)) (node (lf 119859250946194) (lf 7896134315035445444742) (lf 468430992672604198) (lf 14227767331)) (node (lf 8486322024707362447522) (lf 14027448463) (lf 16040960177) (lf 16643981379))) (node (node (lf 4764917767) (lf 3691405331) (lf 15101272279) (lf 69827176546366)) (node (lf 5704425491) (lf 507936) (lf 123710025162959) (lf 3260747)) (node (lf 6509830161) (lf 8560262142083443769480) (lf 57731273269289) (lf 11274838056)) (node (lf 11879653543) (lf 123709085573265) (lf 1007667) (lf 15772319828))) (node (node (lf 40134926016521) (lf 34638307680295) (lf 8255152219) (lf 3162371)) (node (lf 47832446984211) (lf 11953868503918561476612) (lf 53332690051105) (lf 3342701)) (node (lf 1351717) (lf 1925339) (lf 16712016073) (lf 117659824472116)) (node (lf 1532079) (lf 6107619411) (lf 2056371) (lf 136354877866086)))) (node (node (node (lf 1597573) (lf 4228243495) (lf 9003002018649834406084) (lf 16577650871)) (node (lf 112711552868493) (lf 2039989) (lf 6510321749) (lf 3244315)) (node (lf 1319063) (lf 56630151012359) (lf 15637979301) (lf 139647641436176)) (node (lf 56627600613383) (lf 5436465223) (lf 13503516619794991923246) (lf 14227767363))) (node (node (lf 13221568645) (lf 11215841098488869093392) (lf 9076798002144061571270) (lf 16846119099)) (node (lf 1204243) (lf 11732696719070832541742) (lf 69825498701915) (lf 3211569)) (node (lf 12819112091) (lf 40136939708425) (lf 128108608413863) (lf 15033172003)) (node (lf 26940786663461) (lf 16040845519) (lf 17248919785) (lf 116561655005256))) (node (node (lf 11208302727) (lf 12550856883) (lf 123709622493385) (lf 141304358985951)) (node (lf 5704687637) (lf 565315) (lf 15101321423) (lf 3211601)) (node (lf 1843361) (lf 745549) (lf 15638257865) (lf 117659019165736)) (node (lf 15637815465) (lf 15101206733) (lf 67076786634802) (lf 126458199326806))) (node (node (lf 92918464454791) (lf 34088551858214) (lf 14832853147) (lf 3227907)) (node (lf 1237139) (lf 14295834821) (lf 53332622835744) (lf 3285391)) (node (lf 10773096719422698307588) (lf 6241787981) (lf 909419) (lf 15772057652)) (node (lf 1053944579064430754) (lf 14295916691) (lf 9224480056518695862450) (lf 17046683755)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 9003002017000365523092) (lf 17249018073)) (node (lf 13892722831) (lf 12550824091) (lf 6241820749) (lf 3227941)) (node (lf 1777825) (lf 118211393167559) (lf 1062977070576468132) (lf 12080930868)) (node (lf 88859811084653856798556166) (lf 7449731143) (lf 16040911023) (lf 15033172035))) (node (node (lf 13221666949) (lf 11879686289) (lf 9076798002144061472918) (lf 999532)) (node (lf 10403094675) (lf 12819292335) (lf 69825364451415) (lf 3227973)) (node (lf 855771900466610318) (lf 468418346611163144) (lf 9076870068535266394278) (lf 1335403)) (node (lf 57727649128485) (lf 53331750412361) (lf 1153052362330144976) (lf 13422649416))) (node (node (lf 11208417415) (lf 1482805) (lf 14564368585) (lf 9445881521099197104318)) (node (lf 14295408787) (lf 1614019) (lf 17114587355) (lf 3318163)) (node (lf 303139) (lf 1695949) (lf 15638257833) (lf 15771959336)) (node (lf 876589) (lf 123709085524113) (lf 2007251) (lf 139652339056726))) (node (node (lf 9731907717) (lf 12282388647) (lf 14698569883) (lf 3318163)) (node (lf 1499287) (lf 117111747289221) (lf 141302345474257) (lf 3219847)) (node (lf 12148088997) (lf 5167947789) (lf 1958123) (lf 13087719478)) (node (lf 3020201997) (lf 1744981) (lf 2007253) (lf 3020201997))))) (node (node (node (node (lf 286727) (lf 15906218149) (lf 414377900465750036) (lf 16712130775)) (node (lf 13490069641) (lf 9076653868811560468630) (lf 6510321755) (lf 3326217)) (node (lf 14429642899) (lf 47834058006599) (lf 9445746397716005191840) (lf 109960827043856)) (node (lf 6641602578041397330052) (lf 14832738501) (lf 1941709) (lf 126456051843126))) (node (node (lf 2483101701) (lf 16040452239) (lf 51682885648454) (lf 1007707)) (node (lf 44533509398537) (lf 12685050028) (lf 123709890928845) (lf 3326247)) (node (lf 12550627475) (lf 127008023109831) (lf 61029808136231) (lf 1597603)) (node (lf 127005875364007) (lf 14027448519) (lf 9372022478413690945710) (lf 1925187))) (node (node (lf 2617319431) (lf 3959857203) (lf 14564384981) (lf 69827243663423)) (node (lf 7748434236364146507923) (lf 4228259873) (lf 123710025195735) (lf 3162443)) (node (lf 999903581216882830) (lf 8560262142083443769540) (lf 1908841) (lf 17046986878)) (node (lf 468400752277356552) (lf 123709085573321) (lf 1153051262549885104) (lf 123159530176596))) (node (node (lf 40133315338247) (lf 3557064724) (lf 16711885001) (lf 17249067233)) (node (lf 117110136283269) (lf 46734412161093) (lf 9371954918371161194702) (lf 3178861)) (node (lf 1368227) (lf 1794255) (lf 16712016073) (lf 13087703092)) (node (lf 1532077) (lf 5839167571) (lf 2023603) (lf 139653010145376)))) (node (node (node (lf 1106053) (lf 3288719399) (lf 117112149942421) (lf 17114783927)) (node (lf 9887797121270329483268) (lf 1499305) (lf 761947) (lf 3227927)) (node (lf 14429905047) (lf 47833655336967) (lf 1859683) (lf 126453501706256)) (node (lf 56628003282983) (lf 15906480269) (lf 1957999) (lf 139650191573046))) (node (node (lf 4630814725) (lf 3288703017) (lf 122610110881991) (lf 8255135803)) (node (lf 7674638256168252850316) (lf 4228309039) (lf 123160135106764) (lf 3260715)) (node (lf 6241394709) (lf 8486430125394151096454) (lf 495453140528185382) (lf 14228414548)) (node (lf 8486285992611741450374) (lf 14966972615) (lf 17248936169) (lf 16644595832))) (node (node (lf 4765048839) (lf 12282405043) (lf 136903762043081) (lf 69827176415294)) (node (lf 46732801122323) (lf 4161142816) (lf 140202833862871) (lf 3293515)) (node (lf 794657) (lf 8560262142083443753096) (lf 66527500509225) (lf 13087604776)) (node (lf 97318121824393) (lf 14027448465) (lf 811091) (lf 136353669906516))) (node (node (lf 9740061023700435124228) (lf 34638307680279) (lf 14967087323) (lf 3187075)) (node (lf 47832446984199) (lf 117111747322053) (lf 53332689952801) (lf 3211631)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 15638012073) (lf 123157382692916)) (node (lf 1925295) (lf 5839151123) (lf 1859795) (lf 139653412798566)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 8117540287063797563540) (lf 2039929)) (node (lf 112161729912964) (lf 2039977) (lf 6510321741) (lf 3277083)) (node (lf 1777815) (lf 56630687883271) (lf 15906414757) (lf 11274616867)) (node (lf 56628540203047) (lf 6376005711) (lf 13503584176538449985582) (lf 14228676692))) (node (node (lf 11074117765) (lf 11879702697) (lf 8191327264458147414166) (lf 1144052309766652090)) (node (lf 1543675923) (lf 12819325111) (lf 53332690001999) (lf 3277119)) (node (lf 14966841505) (lf 468418346611163204) (lf 127008828350631) (lf 15033720928)) (node (lf 22542605918217) (lf 16040714383) (lf 17248919761) (lf 117661166649416))) (node (node (lf 13355786375) (lf 12282388627) (lf 136904298930389) (lf 9445881521099734106334)) (node (lf 46732801122309) (lf 581699) (lf 17114603743) (lf 3293521)) (node (lf 15100813457) (lf 647235) (lf 15638257833) (lf 123156577386536)) (node (lf 8560081976655523119240) (lf 123709085556881) (lf 2023669) (lf 14362173526))) (node (node (lf 110510650499207) (lf 34088551858198) (lf 14967070931) (lf 3252619)) (node (lf 12282159251) (lf 117111478853765) (lf 53332488618016) (lf 3342703)) (node (lf 10773132750418740527108) (lf 7315529805) (lf 876643) (lf 136351522422836)) (node (lf 1417261) (lf 14698602707) (lf 2040053) (lf 17047576702)))) (node (node (node (lf 1597587) (lf 12819226791) (lf 9003002018649834291348) (lf 16712016089)) (node (lf 13892706439) (lf 16845856923) (lf 6241820749) (lf 3309861)) (node (lf 1777801) (lf 127007486189767) (lf 1099005867595432100) (lf 12214255651)) (node (lf 88859811120685952352403462) (lf 5302181903) (lf 17114718415) (lf 15033983072))) (node (node (lf 13221798021) (lf 11879653521) (lf 9076798001593970114710) (lf 999516)) (node (lf 12013707411) (lf 140200551833775) (lf 69825364418639) (lf 3293509)) (node (lf 999887088542466190) (lf 468418346611146760) (lf 8781695141208057757862) (lf 1925283)) (node (lf 216195324652584968) (lf 53331750395977) (lf 1153052362330144944) (lf 15772221512))) (node (node (lf 13355901063) (lf 29140480991253) (lf 16711885013) (lf 9445881518900173848766)) (node (lf 117110136283283) (lf 1630403) (lf 140202699579599) (lf 3342687)) (node (lf 319523) (lf 1679555) (lf 136904835915977) (lf 136350717116456)) (node (lf 385059) (lf 14027399313) (lf 2007219) (lf 126458870415456))) (node (node (lf 110510650499205) (lf 12819292327) (lf 16846119067) (lf 3326211)) (node (lf 1761431) (lf 13758931077) (lf 123709890896033) (lf 92368640737296)) (node (lf 11342749829) (lf 7315628109) (lf 1925347) (lf 109963377180726)) (node (lf 7315234853) (lf 51132995510293) (lf 2007221) (lf 7315234853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193a3fdc30d084d 0xf9c21447fd8c4a 0x20062e5864e8fff 0x200e30684df0869) (w 0x201629685d104f1 0x148a403c30d0859 0x195a28ec51d0bb6 0x9da291c5e50bd6)) (q (w 0x132c1b745db8b9a 0x177420b480989aa 0x91413b4417883e 0x202e1f38402883f) (w 0x3fc406c60d0871 0x3d407d8020901f 0x10dc2f2843c9023 0x10f6266831d086f))) (q (q (w 0x39e07382f70835 0x204e10f827f0361 0x205622f84670f69 0x20543e0845d0f9d) (w 0x119c23287b8902b 0x1f9423187c0902f 0x11743b54817902e 0x39420c48198ed2)) (q (w 0x20761f384269037 0x1d5a40fc6fd0d91 0x1882410c75308b2 0xa543af48238bf2) (w 0x55409048258526 0x20a616181f4904f 0x20ae3dc845d0f8d 0x20ac23184590f69)))) (q (q (q (w 0xfc4271880c9057 0x20b63b6876b0ef2 0x20be3dc84510fa5 0x20bc22684630f6d) (w 0x20c62b58518905f 0x10e2419c3210875 0x172c325483589a2 0xbbc20a4837884e)) (q (w 0x1d2414b87769073 0x180440d4825904a 0x20ee19184369037 0x3c241ec2b10c9d) (w 0x1a34079483f8d1a 0x210e17784169083 0x992422c3db0a19 0x181c3ee4847848a))) (q (q (w 0x3943a448498c06 0x138c21b484b8ea6 0x19f633e8692909b 0x1a4e3bc80e50fa1) (w 0xd6c35886dd0d9d 0xe8c41b484f83c2 0x1a04359439f873e 0xfc420c43a383c2)) (q (w 0x20de40084268d67 0x1a3a407c4e3101d 0xa3c3b148518df2 0xa2c3a548538e92) (w 0xd32429c8530526 0x1b6a42ac34b0702 0x7d2347c68f0df2 0x1ebc01046db8402))))) (q (q (q (q (w 0xa3c3c447af8e86 0xc8c21d48578eb6 0xae615c81f490b3 0x10da42dc3e70809) (w 0x18ac327485d89a2 0x21862e9840490bf 0x142a358c6b103c1 0xdba431c15509ae)) (q (w 0x2042432c46f070e 0x204607f87330f36 0x219e193831f0f6d 0x106a434c49b0c7d) (w 0x374010486b85ea 0x21c090486d81c6 0x21c6180841a90df 0x21b420d88650831))) (q (q (w 0x11e432a863690cb 0x10e2436c1ef03da 0x1982439c3f110ca 0x21d6271880f0bd6) (w 0x146243bc6250c7d 0x1daa43cc381070a 0xa543b1487b852a 0xa443c0487d8522)) (q (w 0x2206158827490ff 0x982441c2330e11 0x11ec2734885848a 0x221e0a2813d075e) (w 0x147a444c6fb0d51 0x2224344488b85ea 0x17d2047c08f03c2 0x173431f46358c6a)))) (q (q (q (w 0x22262e982628d13 0x1bba446c4b9084d 0x1654447c35b103e 0x224e17283369123) (w 0x22560e0816d0a35 0x220444bc5cd1079 0x9d244dc4b91133 0x1be433a489d848a)) (q (w 0x228600686ad113f 0x1b2a451c4830839 0x227e1ad800d113e 0x20fa452c02f0385) (w 0x19ce00686710ce6 0x9d2453c5ed0cc1 0x126c27b48a98552 0x22b609681469157))) (q (q (w 0x1462457c0650671 0xf9c44648b18b06 0x22d60be851a9167 0xb1245bc14f09ed) (w 0x22e60a2813f0536 0x31a33fc6810cfd 0x9542fa468184a6 0x22ee249863e84ab)) (q (w 0x1fc1a748bd8c4a 0x19bc35d82ea917f 0x230e1ad86c71183 0x18ea462c47d0be9) (w 0xac444e48c78c4a 0x232e25884269193 0x100a466c16d0a3d 0x234624a88cf81aa)))))) (q (q (q (q (q (w 0x22c631288b10c75 0x234e12281891101 0x188246ac3c109ed 0x162c1b748d78bee) (w 0xb7c2e285bf074e 0x171410185bc8b17 0x10bc2ec86208407 0x7d2217c65f0cb2)) (q (w 0x91413c48d98c66 0x23761dd84f691b7 0x19d633b86750019 0x18d233bc16d0a39) (w 0xe8c37b463587ee 0x23861bd863a91bf 0x1612471c1c90a39 0xd6c363866f0dce))) (q (q (w 0x6860d081f491cb 0x98a450c8a103c1 0x91413148e78b9a 0x18cc12c85f491d3) (w 0x1ab635681e084b3 0xd6a475c5d104e9 0x172c31f46cb8d96 0x96a477c40111db)) (q (w 0x173432740c38186 0x19bc336800c91e3 0x34460866c8cdf 0x230624a84f28cdb) (w 0x198246cc58111b1 0x23d631888f389ba 0x10aa47bc8810fb9 0xab446f48f987ce)))) (q (q (q (w 0x192c32782190b2a 0x91444087d091f7 0x324241841891fb 0x2406180851e91ff) (w 0x1982481c4b909e5 0x241e25889058582 0x9e415480eb110d 0x1a24131488784ea)) (q (w 0x7260e4851a8d13 0x105a484c62510d1 0xbd41a7490b8602 0x195423c84e6921b) (w 0xbd420a4655875e 0x1d5425c8760921f 0x244e15d86609223 0x70a48ac14f059d))) (q (q (w 0x21405848cd919a 0x2bc03e8096922f 0x91444349198162 0x3142fa488789d2) (w 0x354131491b825a 0x1e0c12288f6923b 0x247e0c4845311ef 0x10e41fb83f90259)) (q (w 0x88410f814711ee 0x247c14b81ab03da 0x23de03081670312 0x181425884b90522) (w 0x17d4121891c923f 0x6ac47b843110da 0x23de0308167052e 0x189447b883d0f05))))) (q (q (q (q (w 0x2486233832c91ef 0x247c459829111ed 0x17dc29b83050c0a 0x246e31b891a91ef) (w 0x231648d847f1189 0x88410f81470186 0x6ac0f681ef028f 0x9740308167052e)) (q (w 0x21cc41e87809237 0x1f1248fc16708a6 0x119c43287811136 0x247c273832d08ee) (w 0x18416f81670312 0x6aa432c3af09d2 0x21940f7891f852e 0x18140b382911236))) (q (q (w 0x18942fb853700c2 0xfc421c486591ee 0x1f343ec845f1237 0xb7c19388729247) (w 0x6ac0f6814690e7 0x18140b38291052e 0x12e4491853700c2 0x181447b88650962)) (q (w 0x23120a3c5f704ba 0x87c07a814304b6 0x4540d581ed0442 0x9740b38291052e) (w 0xa7c14e85f4822b 0x184302811490cb 0x4560a385f70a6e 0x96c14b81ed0355)))) (q (q (q (w 0x11dc07e80f50bea 0x10cc1d7865509ce 0x247a12dc06102ce 0x96c08a81ef01fa) (w 0x1843028167028e 0x17dc12e84e90a6e 0x51e11982d0822b 0x17d212dc1530e2a)) (q (w 0x514061843110da 0x221c0f680ff027a 0x97429b81670312 0x4f610f82210f1e) (w 0x1d8409e814904b5 0x59c14882970356 0x4542fb80610c0a 0xd6c40f86d8822b))) (q (q (w 0x244a0f6c4c5027b 0xa440d5425b8c66 0x198c08a4431852e 0x10ce2ee880e822b) (w 0xa5c0d5821f10e9 0x11de22981670522 0x11dc14a88bd0ef1 0x3fc439447780c2)) (q (w 0x1dd423b876b0bf2 0x18140b38453052a 0x11de08a853900c2 0x226c262c6630ef1) (w 0x62443e82950eda 0x190a08ac477022a 0x8fc48b44778b06 0xa8c0f382a689cf))))))) (q (q (q (q (q (q (w 0x1840b3891e8547 0x14de22f8822854f 0x17641d789210c41 0xb7c21786590cbe) (w 0xcb41d385c4885f 0x235c16f845308ce 0xa44153821b00c2 0x181429a8539022a)) (q (w 0x1f9c23288d6822b 0x10bc10f8430854f 0xa9e0308167054e 0x10be24181490a11) (w 0x14e429a8605054d 0x134428242a7822a 0x45433487e68863 0xe9c2824535854e))) (q (q (w 0x207e14a87788cab 0xa9e15386630a69 0x18fa29ac3f10835 0x128440548238942) (w 0x14a2439c0d510db 0x100a43ac42b0b9e 0x144c2a048878942 0x10d2462c6050aa6)) (q (w 0x131c21a48f7899a 0xfe421d491387ee 0x196a48bc6150212 0x164c427491f89ae) (w 0x173c29649218b22 0x2496289853c9247 0x14ba493c1930a5d 0x189432549298b1e)))) (q (q (q (w 0x1d9c3ba88089257 0x24b61e5850a9013 0x24be1e584cd0a15 0x106228ac5150835) (w 0x248c215493181c6 0x24d625088769267 0x246a49bc3050a59 0x152c3dd49398882)) (q (w 0x2bc04547bb8a9e 0x160c290408b812e 0x1b6e10e86da9277 0x106a49ec0570a81) (w 0x17a432c493f81ca 0x250e30885449283 0x251630083f1127d 0x321c7c38f012d))) (q (q (w 0x182c29e467f8cfe 0x15443088540928f 0xdc05949498a26 0x2536186842a9297) (w 0xae24a7c30d0a5d 0x133c40642b9857e 0xf6c2ad834c857f 0x254e231876892a3)) (q (w 0x14ea443c0d5110d 0xd420d49558a26 0x2566312864c92af 0x23624a8c32512a1) (w 0x256e32f865b0b42 0x182c2cc825b1052 0x7d415d865a9053 0x178432f495d91b2))))) (q (q (q (q (w 0x59c0d6465d8cba 0x18de2c08636835b 0xcc22d3c57d0b4d 0xb7c197433185be) (w 0xcb616f832c865f 0xc0a1fdc2e107f5 0x112421e430385ba 0x6ae0b381aa887b)) (q (w 0x6ba0d8c1670361 0x5940c341af82ce 0x197e0b38812830f 0x2512061c29d0185) (w 0x59436d429d888e 0x16162b985848db7 0x67a0cdc15f0335 0x57c0ce419f82be))) (q (q (w 0xbb616a82ec833b 0xc62175c2d505d5 0xb5c18d431985ae 0x165e2ba85968637) (w 0x14422cac5750b29 0x5740ba45118aee 0x5de0ae817682eb 0x2402409c5fd1115)) (q (w 0x180449f488b8bfa 0x162e0f4858a9203 0x24821cfc4bf073d 0x19ec00649218aea) (w 0x19c6338800c8cf7 0x782006c6790019 0x1aac0f046798d52 0x78635781e08d53)))) (q (q (q (w 0xd6a355c6c706b5 0x1b341ad46af8d92 0x1b26367835a8d8f 0x14421adc6d106b5) (w 0x1b9428846cd8dc2 0x144637185108d9f 0x1aaa33cc6fb0cf1 0x1bf434d46ab8df6)) (q (w 0x19c637e86708d37 0x1aba354c6fd0d51 0x1be434e46af8dfa 0x1af637c86bc8d3b) (w 0x1b32361c6f90d85 0x1bd437946cd8df2 0x3637a800c8da3 0x1b1a0f0c6f503c1))) (q (q (w 0x1b7434246c78dea 0x1afe36e86be8d0b 0x19ea36bc6dd0dad 0x1b74364467b8dba) (w 0x1a8635c86a08d93 0x1a1a353c6b90d4d 0x1eac01046878d72 0xd961b280208d73)) (q (w 0x82170c2e10041 0x1ea401042dd85ba 0xb4e16980208dbb 0x8216fc2df0041) (w 0xd7c01042e385c6 0xdae1b5802086bf 0x82370c74f0041 0x1e5c01046e38f26)))))) (q (q (q (q (q (w 0x1bce3d980208dcb 0x8237ac79b0041 0x1e8c01046f98efa 0x1bf63cf80208df7) (w 0xdba010c7670041 0x1c9c1b7401f803e 0x5600a836e8e4f 0x1c9a00dc01b06dd)) (q (w 0x1cfc35c436f8e7e 0x30e0b480c28d73 0xb4a36ec73d0db9 0x5ac17142d38e4a) (w 0x1b3e0b186ce85c7 0x1b32288c1630a21 0x1c6437046cd82c6 0x1b8e39586e28dc3))) (q (q (w 0x1bca372c72f0dc9 0x1ccc37a46f38e8e 0x1be639086f88deb 0x1bf237dc73b0df5) (w 0x1c7401046fd8e6e 0x17bc49d86428043 0x17f420b841b0906 0x1cae03d89508e4f)) (q (w 0x1d3e12482471141 0x1d9e133826302e2 0x1df61ed85631219 0x5400d801f0f5d) (w 0xbe41a747938fe6 0xb723cbc56307b6 0x16f23cdc10101ee 0x6a3cfc58707aa)))) (q (q (q (w 0x10123d1c4c909a6 0x38c37047a981aa 0x15bc1a647ab81ba 0xc343b847b387b6) (w 0xf2c281490d8ed2 0xfd416e493b89a6 0x8249fc4171036 0x14f24a2c10101ee)) (q (w 0x163c32649518346 0xfac1f4889e92bf 0x21864308262913f 0x25860c781951141) (w 0x217a4b1c1930a55 0x5740e0485f896a 0x12141ad496582be 0x25a6126827692cf))) (q (q (w 0x13ca4b5c0c90809 0x13643c9496d896a 0x25b6244896c92df 0x14b24b8c38b012d) (w 0x64413c49738326 0x5400d86f292eb 0x120c20149778fee 0x228e06488a292f3)) (q (w 0x18f24bdc10d1075 0x18ea4bec5730af2 0x138421b497f8af2 0x260e314863e9303) (w 0x39a4c2c60d0cc1 0x4343d740e78c02 0x84c3264987820e 0xb5420049898422))))) (q (q (q (q (w 0x1aac369498b85b2 0x10d21e1c3c3131b 0x10e24c7c6110642 0x14b24c8c3f10886) (w 0x15cc4bf49938ba2 0x12c026852c92ff 0x17162cc85c4932b 0x265e156862d0c9d)) (q (w 0x17024ccc5990cb9 0x14ea4cdc55b07be 0x16642ad899d8642 0x13d41cc864a933f) (w 0xab416649a18976 0x2696271878e9347 0xcfa4d3c03f05b9 0xac0e149a98782))) (q (q (w 0x26b60fd86429357 0x20ca4d7c5990cc1 0xa1a4d8c3f10886 0x5944d349b38352) (w 0x26d60878286934f 0x19324dbc6230cc1 0xe1c256462d8c5a 0x62414349b98836)) (q (w 0x26f600f82de9377 0x10fa4dfc6f70b29 0x18fa142c661050a 0x8bc35849c18c4e) (w 0xacc16749c38456 0x16740d3853c938b 0x5400d86f48b3b 0xad24e3c7d9003e)))) (q (q (q (w 0x44421d42b58d6e 0x10fa35bc6150646 0x225c13b49c987e2 0x110c1f8898e912f) (w 0x3ac1828436931f 0x27361b384ac9397 0x269a0c6c18d0389 0x126c27949cf8036)) (q (w 0x274e161895a93a3 0x12d625d84b50d91 0x25de3fb801f12ed 0x27561f884450831) (w 0x19824ebc4e30f61 0xc8c4de49d98762 0xbcc1a749bd863a 0x276e190843685e7))) (q (q (w 0xd3244bc2b1112d 0x6aa03fc3df00fe 0x27762a0853b0446 0x277e03b83df0699) (w 0xb824f0c0df0835 0x80405549e387f2 0x2ae04c80aa93cb 0x279e30186630c41)) (q (w 0x19824f4c98b0f29 0x1afc37549eb89c6 0x75a4f6c58505d6 0x65c13a49ef8362) (w 0x66413c49f1855e 0xe641ca852893e7 0x27de377859693eb 0xb5c16a83370f21)))))))) (q (q (q (q (q (q (q (w 0x2c401880ae93f3 0x2be26c84348063 0x14f24cfc60d133d 0x1914153c53b054e) (w 0xec419749fb8c06 0x12aa299c53313fb 0x23021b0c4af06c2 0x25c05944ab829e)) (q (w 0x4fc11280a0895f 0xd9c26582258282 0x27fe2fc841a9183 0x20d2500c057065d) (w 0x24f241ac44d01fe 0x161c28e493d80aa 0x2816019888a9407 0x6ba503c1050871))) (q (q (w 0x14e603082230a72 0xb82504c4b109e1 0xebc1974a0b80f6 0xfe421d8a0d8872) (w 0x15243ac4a0f8c0e 0x178c28f4a118ea2 0x248c3fd4a138bae 0x16240c1851a9247)) (q (w 0x14ec08a853c942b 0x285e289851a822b 0x10ea50cc3e70ff5 0xbd420b4a1b87e2) (w 0x154c2898114943b 0xe7c1d24a1f8c0a 0xe961f88414873f 0x286a510c455121d)))) (q (q (q (w 0x12cc27941118222 0xb42512c4871447 0xf6c2854a27935a 0x57c0b082749453) (w 0x28b628985f49457 0x24c2517c6250ba9 0x64c13c4a318bf2 0x28d6249898a9467)) (q (w 0xb4a19cc3bb0671 0x159c3104a37817a 0x28ee51a87949473 0x175251ec1550a0d) (w 0x28fe16d82d9048a 0xa543b24a418c4a 0x1ec2521c7b11482 0x12844c54a45911a))) (q (q (w 0x2926446879c948f 0x89e32e82270289 0x1e5251bc0e3146d 0x17fc3b24a4b91a2) (w 0x293e2fe8418949b 0x35442d4a51946e 0x295622c881a94a7 0x140a523ca470f29)) (q (w 0x1d9252bc3db0892 0x55c2824a5991d2 0x11f451b841894b7 0xf842844a5d88ea) (w 0x298648e879494bf 0x29343bd82450bfa 0x291c22c8a5c949b 0x2940474a4d949a))))) (q (q (q (q (w 0xb3416882af011f 0x13dc0998983144e 0x29343ce814f0936 0xd4c00287a50e46) (w 0xb42052c1230ef6 0x13dc0998a27011e 0x1e94391849b029e 0x26ba047c353000a)) (q (w 0x14c43d083538c16 0xb6c1ab82d70b2e 0x48c0474a4d8f62 0x2932047c2ab055e) (w 0x1e94391823111be 0x293618f853a91bf 0x195a52ec60b0b46 0xb32531c60b0b32))) (q (q (w 0x1dec0478a65829e 0xfc4223880e811f 0x29a6047879c94cf 0x294622683f114a1) (w 0xce232ac4cd0ca9 0x1344090850500ca 0xb5416b815501fe 0xb644b58791089a)) (q (w 0xce6528879505aa 0x10f428283d10029 0x294622680ff09a2 0x29ae26683c70a09) (w 0x29463d38a5105a5 0x10c24cec6111339 0x29ac528801f07a2 0x55419c844d0f4e)))) (q (q (q (w 0xb6416b842a8673 0x38c42d879494a3 0x118c04181210192 0x22bc0904a6b85aa) (w 0xb5416b885b0192 0x105c01a8120915f 0x22bc3ca8a3714db 0x29ac3c885050776)) (q (w 0x28de22c8a46915f 0xb5c21384b1115e 0x55452880eb05b2 0x29453483390f32) (w 0x291c22c8a4e8673 0xce416980bd018a 0x11644f440bd94d2 0x134c32e40c58906))) (q (q (w 0xb4a457c59f0673 0xf2c535c01f002a 0x29c63d3838314df 0x21da539c66710c5) (w 0x29cc3d88a758906 0x29a405e80c514e2 0x91448e40a5814a 0x3161d68144817b)) (q (w 0xb5416b854f0675 0x29c6308843a94d3 0x277253bc06d14d1 0x29e630883210a26) (w 0x1c9a53dc207030d 0x10ac3cc4a7d85ea 0xb5c07580ff14ff 0xb643d44a8185b2)))))) (q (q (q (q (q (w 0x18444194a8385aa 0xb6c16b89729067 0x2a1e5418764950b 0x1972537c3d514dd) (w 0x188c2ea4a8989ae 0x2a3634e81749517 0x2a3e21c83af0875 0x2a4630384450871)) (q (w 0xb32549c15310dd 0xe1c20d4a958562 0x26e420c4a978832 0x1e4446a87049373) (w 0x1c1254cc08300fa 0x2a6603e8a9902a2 0x2a1254dc23f0165 0x28d43ce4a9d8a9a))) (q (q (w 0x2a862fb89e6953f 0x163c2944aa38ada 0x29be3d38a6e954b 0xa7e14f829b0cb5) (w 0x1ec4553c6251079 0x2aae542874c9553 0x1e62556c5590c41 0x129c20b4aaf89a2)) (q (w 0x151c2b48aaa9563 0x15a62a987a10ef6 0x2aae21a805f0871 0x2ace0868329086d) (w 0x181c1f884451555 0x2ade54e8790956b 0x2ada55cc44b153d 0xa5c21b874d0646)))) (q (q (q (w 0x2ad43ca8ab90206 0x12c455389d6956f 0x2943bd8ab71573 0xea41fb801a956f) (w 0xd3442a843b086e 0x15402e8607089e 0x18944af8a1e9577 0x112c334862092bf)) (q (w 0x10ec2ee8abd8c0e 0xcac2a0805d0896 0xfc451d4abf8c0e 0x1e7422986070876) (w 0x144c2a0805d157e 0x15a455b87a10656 0x10ea55bc607014a 0x5c0964abf80ba))) (q (q (w 0xa7e3028665053e 0x11d432d81350a0d 0x1994302829f08fe 0x2ab209ac4d7014a) (w 0x61a14fc6050bee 0x146428f858d8b1a 0x11f41fd801b05f6 0xa5c14a80c30bea)) (q (w 0x144c50f85a30ca6 0x29400780170f4e 0x4d43ce8605156e 0x290c14f85f70aa6) (w 0xb5c45940c38ef6 0x1e7209ac7950f32 0x4d609a83fb88ca 0xb5c09a84571491))))) (q (q (q (q (w 0x287a09ac79905b2 0x194e232879d0b32 0x30c55b81350f62 0xea41ea801a8187) (w 0x4d6283850d08f6 0xa6c0aa80fb0289 0x6c09684d5013e 0x11d44c58795094e)) (q (w 0x1e7400b87a70906 0x1e9c0aa8134943f 0xfec3ce8669143e 0xfee14b874c826b) (w 0x2a9a09ac1350149 0x180c46b4a1f8972 0x290e2b38a1f0f62 0x226a524c2f50a31))) (q (q (w 0x290c3cc489b8326 0x119c09a877b156e 0x1e4454e83fa9487 0x30c3d0877b1486) (w 0xb5c3318a448187 0x3243934a4385b2 0x2916130826302da 0x30a556c0c904c5)) (q (w 0x2adc3cc81351486 0x4d60728a588187 0x482435c5fd10d5 0x25ae16a82d912d6) (w 0x1062521c32310a9 0x2aaa23ec47d08ea 0x21aa2f0c5e10bd6 0x13444bd4a598192)))) (q (q (q (w 0x4d43ca4ab788c6 0xb54064885b026b 0x482560cab70f32 0x1ec2318ac101f6) (w 0x294047879d02aa 0x29443cc4ac18ef6 0x4d2561c0eb0206 0x4d6090896b0192)) (q (w 0x1e44b5ca690e99 0x4d6561813500ca 0x2b043c88a3702aa 0x30c3d6808f0f3a) (w 0x2aa2047c77b014a 0x141428684b10cce 0x30e00d8a6e814b 0x141c1ea83cb0996))) (q (q (w 0x24fa537c7a70a1a 0x6144d3830301be 0x1e4428d8519026a 0x2941ed83d50b6e) (w 0x37e2ff8a6f0e4a 0x37a2dbc0e51439 0x37e51b877b02aa 0x28dc1ed81550a19)) (q (w 0x199c49a87b094df 0x28dc40d879514de 0x27e2537c0df0bde 0x15240aa80a50776) (w 0x28dc3bd8a6f0f22 0x29606f85130f42 0x1e843c88a9d0e99 0x37e2a885630aca))))))) (q (q (q (q (q (q (w 0x31a052c77b014a 0x3e406d825307f2 0x29ae00d8a6a94df 0x30a554c14b05a1) (w 0x27a2061c3cb0f4e 0x30a4f4c483094a 0x21dc3d840c38706 0x1e62560c4830cce)) (q (w 0xb6416b84271572 0x30c560850b0962 0x29451b877b13d2 0x1e9c53540a582aa) (w 0x29ae041879693d3 0xcea55cc3f510d5 0x1e52560c2d505ae 0xb2a543c0a5150e))) (q (q (w 0x109c5574ac38562 0x2abe16c82d70962 0x1441d680a90449 0x2a04054c13f0242) (w 0x3240aa8aaf0a0a 0x91451b808f04c6 0x8963bd80a50eca 0x55406186670a15)) (q (w 0x27a431287b109a6 0x28fc11284a5094e 0x1d943bd8a37150e 0xbd41a340a5814a) (w 0xb6c16c8a2e8187 0xeb60aa8504844b 0x279c4f4ca410f61 0x1eb453085f9145f)))) (q (q (q (w 0x1dec3b28245014a 0x2943d682950ac2 0x29061fb8aaa946f 0x28da530c0dd05a5) (w 0x29605287ad08ca 0x120c27b4a37953e 0x231455d89dc950f 0x2abe1fc8832953f)) (q (w 0x157c1908607153d 0x29860718a60953f 0x17ec4f389090f61 0x113c2b680a50f3a) (w 0x28be517877a8bf7 0x28ba4f4c66313d1 0x15b42fd87650bee 0x116c51d444f889e))) (q (q (w 0x1ec222dc0a50f3a 0x1e7422d8aa3143e 0x1dec2278799014a 0xa544f48764889f) (w 0x15a446b845b8ef6 0x1ec444d87a08bf7 0x1dec2fd86030c0a 0xa5c3a680a50f3a)) (q (w 0x1e6430388d68bf7 0x116e2b4845b0bf6 0x2a743d886530f41 0x1e4416c82d7111a) (w 0x1e742298799089e 0xfec3bd845b014a 0xf242b180c287f7 0xaa453240c3863a))))) (q (q (q (q (w 0x40c07c82d2889f 0x31c19182d288b7 0x15a6047845b0876 0x109c2fdca670f31) (w 0x21c2329c2d905ae 0x183421c845b01c6 0x21c62fe844707e2 0x27a6052844f0f39)) (q (w 0x1e8453282730a61 0xb5c330858f0b32 0x1dec052879d05b6 0x117452c4a2f8962) (w 0x28bc3c885e504c6 0x54c27b87050782 0x3ac4f481410292 0x12c4438879914a2))) (q (q (w 0x2943ce808f0ca6 0x1ec431182450906 0x17963bd8a3f0c4a 0xc043c8813505a5) (w 0xfec3d6877b10d6 0x29bc1f8844701ca 0x52409ac29d011e 0xb5c21384f30f32)) (q (w 0x194e052879d05b2 0xb4a438c07b0241 0x1e44073845b1076 0x13dc0a987050782) (w 0xfc453781350292 0x12c4052879d011e 0x9cc46f40e78ca6 0xb341688623055e)))) (q (q (q (w 0x1c144c1863f089e 0x2234528814902a6 0xb6416b80a50f3a 0xfd4340483b8ef6) (w 0x4840288a9905a6 0x2944075883b027e 0x1e7404780e70f32 0x194c25880e5014a)) (q (w 0xa4c53b874c81cf 0xfec3d680990e0a 0x1d3453b870491bf 0x60402082930122) (w 0x1a0446f82d31532 0x4fc16182bb03ea 0x20ec3d880eb0282 0x1e443cc888d14a2))) (q (q (w 0x1174223840b0822 0x39432984b101ce 0x1c9416b85e50eca 0x1e7404782d90f4e) (w 0xfec3d68483014a 0x606197843481cf 0x120c07384010f29 0x16da073c2d505b2)) (q (w 0x1e443ca840b88ba 0xa4c3a6854f146a 0xfec3d680a50f3a 0x6ac29e45b781ce) (w 0x182c2cc809b11be 0x3ac3d884b1027e 0x1e64528888d084e 0x54c3d081350a26)))))) (q (q (q (q (q (w 0x23c16c874d150a 0xcdc1e0870501be 0x1e4416b82d50ef6 0x2943ce80e70816) (w 0x124c20040df8526 0x28dc06f8794826b 0x177c2b440df8b6e 0x39c20b841905ee)) (q (w 0x324474456987e2 0x1dec06f87650b6f 0x17940738a1c8bcb 0x2943ce8a350f2a) (w 0x3ac52885fa8ca7 0xf0438281530242 0x1e44560833700ca 0x1e5416a82d70ca6))) (q (q (w 0x91411287b1146a 0x37c3b280a50f3a 0x502112c5e50ef6 0x3ac258815313d2) (w 0xf0452884270e0a 0x111c4fc87910f32 0xb6416b822508ba 0x1e7451a8795011e)) (q (w 0x27a45174225814a 0x1e8452884270c16 0x188c31285490f62 0x111c51f87910f32) (w 0x1e5416c82d708ba 0x1dec06f8765146a 0xfec3d680a50f3a 0x275c3cc45e5844a)))) (q (q (q (w 0xaa45178661084e 0x14f40c4889d04f2 0x144c3d8860b0b32 0x28fc3d086230c4a) (w 0x91416c82d70a92 0x1eb43bd80df0eca 0x37e112854707f6 0x37422d885905a5)) (q (w 0x1e442f2856901c6 0x28d43ca83f101be 0x243a112c0a50f3a 0x39c1f882250bae) (w 0x2943ce8a350f2a 0x37e06f87910bca 0x27a40a0849b1075 0x294421380eb0962))) (q (q (w 0xb6416b80df0f32 0x23e052879d011e 0x29607284470d65 0x10e206fc2f50749) (w 0xa1a073c3f709b6 0xf4c1a742258552 0xfee1fb8438874b 0x25aa22dc5fd0829)) (q (w 0x14622b4c08f051e 0x17742f7851f14f6 0x17ee1ed834e8bcb 0x5b428e85830c81) (w 0x120c13182670b9a 0x17f420d84150192 0xa2c3b28a830f2a 0x120c3214641811e))))) (q (q (q (q (w 0x38c2c184170ca7 0x19042f785e50a32 0x1d9454187950bfa 0x1906047828b051e) (w 0x2ae2340c28b011d 0x41453f46b381ba 0x1dee16c82d701d6 0x190241dc2c1050d)) (q (w 0xaa416548598ac6 0x184c0d4828711bf 0x6dc0dd852d0f42 0xb4c13182670486) (w 0x48406480dd01c6 0x194036870502a6 0xb5c42c879114d2 0x1d34320854705b6))) (q (q (w 0x1eb41458765051e 0x1e52320c08f0522 0xb5416c86410f52 0x1dec047828b0eca) (w 0x1a3c0784641811e 0x2c00483570986 0x109c047826b06b2 0xb6416b83598856)) (q (w 0x1e7422687990c8a 0x69c0fa468f8c82 0x146429e825b0b12 0xccc23485fd0b32) (w 0x23c30987a70e4a 0x19042a886170a26 0x292a12dc68f09d2 0x1d9412d879108ba)))) (q (q (q (w 0x190416c84210d02 0x28ea12dc4b10d1e 0x109a234c641088e 0xb5c234879904b6) (w 0x1eb212dc68f05b2 0x23c12d84698522 0x1164529879484b7 0xb6416b888d0f3a)) (q (w 0x1e72340c76505aa 0x1134223868f9476 0x23c14586810f32 0x96e12d87b10c82) (w 0x90c340c615050d 0x191c21385d50f32 0xb6416b82a90c92 0x1a92323c08f05b6))) (q (q (w 0x29c0cd806f0d0a 0x9ac00480050372 0x85c32382cb011e 0x14b429489f90312) (w 0xccc16d82d71582 0xd643cc40058a92 0xb6416b84e9089a 0x160028a350f3a)) (q (w 0x14b429482170b2d 0x10ac07886910da2 0x2416c835705ae 0x23c13582db0016) (w 0x1e743cc888d0a92 0x143ca8459088e 0x2412002c2d905ae 0x117434743578c1e))))))))) (q (q (q (q (q (q (q (q (w 0x1904002879108c6 0x11a412d87a11502 0xc043cd4005811e 0x22340aa879c84b7) (w 0x246a1acc2d905ae 0x12c428244698c2a 0x109c1ac84830f3a 0x1ec43cc8877111a)) (q (w 0xb6416b860f0c2a 0xaa44d94359811e 0x90c29682cb0f42 0x99c13181b70376) (w 0xb6c16b80c914c2 0x153c2b4828b0eca 0xbd43c8828f0e9a 0x23c14887ad000a))) (q (q (w 0xeec03283590242 0x1b4382815313f2 0xa3c3a6854f0ad2 0x1eb400282f50f22) (w 0xb420dbc08f0522 0x13bc33e89831386 0x294421380f109d6 0x1164223879d0f32)) (q (w 0x1d342a789f9036e 0x1e44148828f0f5a 0x1c8c16c82d705ea 0x9ac00580090f4a) (w 0x1c9412d8005011e 0x165238005011e 0x20ea004c205030d 0x163c453800b8c1e)))) (q (q (q (w 0x6de29685290312 0x267a12dc5510a75 0x7c37242d98a26 0xd663e6801b002a) (w 0x13be06d80e10dc9 0x10dc21c832b13c5 0x2dc45045698c22 0x9d44f882790556)) (q (w 0x191e305853a8c83 0x14f429f86110659 0xdfc235835a8cfb 0x1a3e30889b08d0b) (w 0x61a12ac61304a9 0x85c0cd46a5807e 0x19fa0cdc5290a5a 0x23ba368c0cf01ae))) (q (q (w 0xa6c09647058926 0xf1c1e8801a8537 0xac33f86848e47 0x98431f82630c7a) (w 0x1d3e3a782628d0b 0x2ba06fc5fd01bd 0x4fa057c60d07ee 0xbc339429b8536)) (q (w 0x98c13382450492 0x113421b467387fe 0x129c41c477b820a 0x3bc4ba81748f23) (w 0x1ac4356867b0d3a 0x9840ff86428d3b 0x9e4027842a8f37 0xc3429647a181de))))) (q (q (q (q (w 0x1ea6357883e8f4b 0x1e9241cc2e50a39 0x202a3d2c16302be 0xf6c2e0483b8192) (w 0x22860d3892490b3 0x229e1f081590161 0x24160b0815f1101 0x152c3948a790e71)) (q (w 0x1ca62a387170a9e 0x243e1f8844310d5 0x8cc37b868700e1 0xc4c0e189650b2e) (w 0x152c3d2852b0a5a 0x574003800302be 0x1c5a001c1df02c6 0xdec19b40078526))) (q (q (w 0x19842f5843e83bf 0x1e9603281c28d0f 0x246e31284b90c95 0x12c42118a8b0cc1) (w 0x1ce2211c16302c2 0x108c2c785990a62 0x9e40b189d1084a 0x24143a2816102be)) (q (w 0xa2c38f8a2b0552 0xc39c4423829e 0x24143a284230c16 0xa2c38f82950e82) (w 0x266439c4423800e 0xaa400184d70cce 0x1c5c4828a2b0e8a 0x1c7c14a87410526)))) (q (q (q (w 0xe21187350516 0x1d12211c54b0a55 0x1c7c25884cf154e 0x14c600187310516) (w 0xa543a0854b000d 0x138c34340078e72 0xaa42c783050c1a 0x14ac296874501d6)) (q (w 0x1c48282791456 0x58c0b0815f0e72 0xc398828b0e3e 0x26bc311863e800f) (w 0x299c271872d0926 0x241451587450552 0x1844145871f0e6a 0x58e0018731000e))) (q (q (w 0x48438b87290f49 0x15a419580e10526 0x57c0aa80ff086e 0xa543a0815d02b6) (w 0x1cc422680070516 0xe0b185310006 0x165a003c46f0959 0xec4196415b911e)) (q (w 0x16644fd415f8a7a 0x14c6231884482c7 0xc38d815d04c1 0x224090400382c2) (w 0x58630988a082bb 0x58a38bc3bb09e9 0x158431041638ab2 0x1c7e30384530e37)))))) (q (q (q (q (q (w 0xc0a394c0f9155d 0x1144419472d807e 0x5641f0850a8e63 0x144616d85108e6b) (w 0x1b3a366c2db0d99 0x17e44ea42db85b6 0x1ce61f88a908d9f 0x37a277c0e509dd)) (q (w 0x117435940df8886 0x29630080a48d67 0x1df2394c4510e51 0x118c395474188aa) (w 0x1d16333893a8e57 0x288208ac6050229 0x1854088477d8bfa 0x1e962318a6a8223))) (q (q (w 0x283a061c4430185 0x39449f4833802e 0x22861ae89cc908b 0x150a142c6150509) (w 0x100229fc53f0bc6 0x1a444f86d112ce 0xcdc19d83bf077a 0xd6a2a1c00301ae)) (q (w 0x227a242c4850922 0x121420084f1077e 0xc4421f86d10962 0x35c2a183050612) (w 0x7c4e744858006 0x150e3dd8a108923 0x9bc33f82db0ba9 0x1ff4187830d01da)))) (q (q (q (w 0x9ac04784270852 0x10041f382e90006 0xc336426f87ce 0x19b63338a5e85b7) (w 0x84444fc8eb0a55 0xc3429448eb8426 0xf6c22a8502920b 0x133c2268734924b)) (q (w 0x24fe2e784029277 0x259608180f90de5 0x259e00b800f01d1 0x25ae35786d90985) (w 0x266630683f7087d 0x267e076824d04f1 0x238624e88e10801 0xc1c40e83970679))) (q (q (w 0x26be0fc8176903b 0x3ca4d8c69902ed 0x26ce13b82750096 0x14e0298057086d) (w 0x4426881070ad1 0x12f432549cd803a 0x176c32649cf8c56 0x2756362831a8bb7)) (q (w 0x213a4bcc9790a09 0x275e00184bd097e 0x278e1eb83cd0029 0x27a627a837509e5) (w 0x248247dc00311f5 0xc3b349218006 0x258600189608ecf 0x32337c0030cdd))))) (q (q (q (q (w 0xc338400d8006 0x19fe001867e8ce3 0x19ea33ac0030ce9 0xc358467b8006) (w 0xe8e00183a28d63 0x19e2356c0030d59 0xc35446798006 0x78600181e08d53)) (q (w 0x270a427c003109d 0xc32049c38006 0x19ce00186728c83 0x1a123a7c0030e9d) (w 0xc36846858006 0xe001869c8da3 0x1a7622f84470fb5 0x14b24fcc67b0d61))) (q (q (w 0x19d43784a0f8622 0x155c29e46f18b2a 0x1702508c5130346 0x1a0a50ec2070402) (w 0x19ec34f4a218cde 0x18143f74a2b82ea 0x6c37e4a2f8c06 0x28d63f1801f002a)) (q (w 0x270a51bc67f06b5 0x28ee16682d10556 0x14aa4e8c14f13a1 0x28fe0c982790ba2) (w 0xfe430a81090871 0x6860b381a08213 0x14e08180530241 0x28aa234c10508d1)))) (q (q (q (w 0x28ae13082630056 0x291e25f8307084d 0xad241fc671107d 0xcac2a041e183c2) (w 0x21ba0d2c611034a 0x12cc36542b588a2 0x84c2ca486f896e 0x296606a86889497)) (q (w 0xb9c51b4a5f8942 0x100406980cd14c3 0xc3c18383e710da 0x29ae22e841694d3) (w 0x1512537c2f701c6 0x1cb428d45458346 0x15fc2bd83630a32 0x1e2c3098a108e5b))) (q (q (w 0x17f42aa8a489423 0x2542524c57f0af6 0x154429e49518c26 0x14f4030853a94ef) (w 0x29ee2bf857d14f3 0xc6a524ca490f7d 0x9d218dc6cb0d86 0x12e413746c38326)) (q (w 0x64c0e2426f8c4a 0x1b0e12286c294ff 0x15ec17a85fd0a31 0x2a163df8a818afe) (w 0x236a545c14d09ed 0x37435c4a918326 0x2a762eb851a9533 0x2a063e6856b1501))))))) (q (q (q (q (q (q (w 0x20e2551c60b0cb1 0x2abe0e3833b02da 0x14624eac67f13a9 0x7a4352c51b0d4a) (w 0x1f3255cc57f0af6 0x38435c4abb819e 0x16c4564ac181b6 0x20d2456c01700be)) (q (w 0x174c5564ac587e2 0x1f6419684271526 0x120c28284b109a2 0xda43ba81590c7e) (w 0x7bc0f4824107c2 0x1f32563c3050c4a 0xf941f385f50c02 0x12c426887d9084e))) (q (q (w 0x18fc0a484830a0a 0x8a42bf858105a2 0x199c3fb83050c4a 0x15f42bd83e10b7a) (w 0x2b1c0f781e90482 0x199c3fb827d0502 0x9042bd83e10b7a 0x7bc53d81ab03d2)) (q (w 0x9f62be857f0a7a 0x9f43098ac30f15 0x16f433387f70452 0x9042be857b07c2) (w 0x22e213ec1ef03d2 0x16416784b10292 0x6ac1588aa700ba 0x14ec29f86130f16)))) (q (q (q (w 0x199c3fb82290afe 0x15f42bd83e10b7a 0x2b0e0f781e90482 0x2b1e02f805b1171) (w 0x2b1c564c4630659 0xda40f786130c22 0xda42108ac89597 0x2b3622687d89593)) (q (w 0x14045658a7b1592 0x199c561827d09f2 0x15ec2be83e10b7a 0x9f60f781e90482) (w 0x241a280c57b1071 0xb4241cc57d0b02 0x9f43f18907829e 0x155c13ec5510452))) (q (q (w 0x15fc2bd88b49587 0x15fc2be8950916b 0x2b26478827492a3 0xb2a565c1cd04f9) (w 0x182c3304acf8452 0x160415482b10fee 0x28445678ad18afa 0x20da508c27d0afa)) (q (w 0x20de30587f70562 0x2b0c4a8853d0f16 0x15f4030832b0fb2 0x2844258827d0afe) (w 0x138c5084ad3860a 0x226644c87f695ab 0x62450884b115aa 0x18442be857f0a7a))))) (q (q (q (q (w 0x7544a84ad59586 0x2b4c1968ad50f16 0x1512569c27d06d2 0x15162bf857d0c26) (w 0x2b0e2be8ac30a7d 0x6240e886471131 0x15f42a2878b1586 0x2844258827d0afe)) (q (w 0x22660718a988a8b 0x1e2c56588370a79 0x156c19089510fb2 0x12c42a2830515a6) (w 0x15fc2be827d1422 0x1516147878a84fb 0x17f441bca5f0f99 0x15fc2bd81d30a36))) (q (q (w 0x28464f587f683a7 0x9ea45ac5ff1169 0xac45084a99884a 0x28462be85810552) (w 0x74e0e988b50ee9 0x2844158860d0fed 0x2a162a48a849423 0xd32561c4bf0d09)) (q (w 0xa5455c4acb810e 0x2b560e985f715a7 0x146413285ff0ee9 0x19d40b680b70172) (w 0x1a403582e50a02 0x1b541e2833d066e 0x238425e86cb0d5e 0xf9c47c8a47084e)))) (q (q (q (w 0x15c418684590f9a 0x1f8c3d3857f0af6 0x9f43f5854b0c4a 0x2aba132c7e3159a) (w 0x15ec33b4aaf8af6 0xa2c13387748cef 0x8a40e081930f16 0x146a566c27d0fd6)) (q (w 0xf41818ad78bfa 0x324566816d0cee 0xd8c55780650242 0x152c114857f0af6) (w 0xd8e3df827d0fd6 0x5641b1830510b9 0x9821b1c7f301fe 0x20fc3ba867782e2))) (q (q (w 0x173c1f7828b132a 0x2a9c213878b0ba6 0x1fac2a587a7085a 0x29d42824aaf84fa) (w 0xf8455784b1159b 0x7a4120875d02a6 0x1f641868aaf83de 0x99413e87eb06c6)) (q (w 0x2b543f987e30f7e 0x7bc0f482410146 0x2202132c1d30eba 0x20d21b1c1931326) (w 0x1b1256cc3f10c2a 0x10941ce83190cfe 0x19340228027049a 0x22041b181c104f6)))))) (q (q (q (q (q (w 0x64c1588aa714fe 0xb7218cc54b0c4a 0xd1c03f891713be 0x1096268810880ff) (w 0x1ae422483430f2d 0x109435c88bf0646 0x1cfc224807f0646 0x99419983190f16)) (q (w 0x7bc0f4824107c2 0x1d7456a87f30fc6 0x8a413e87eb03a6 0x118c565407f8f4e) (w 0x109613e83690662 0x8a427c88df0289 0x2640318305155e 0x55c212810b00ee))) (q (q (w 0xc643c5807f0fb2 0xf842de82650666 0x1e9c2bd857d0fc6 0x7bc0f482410452) (w 0x9f43f581d30eba 0xb4203bcad50fe6 0x241a03fc2290292 0x93c55c42658452)) (q (w 0x99403b43198bbe 0x1dd40b881c680ef 0x1e9c41f828b00d6 0xc6414342658f16) (w 0x74c18cc2c101fa 0x109603b87f70c1e 0xf8427cc6670b79 0x2a72362c57b0afa)))) (q (q (q (w 0x210245fc57f0af6 0x9342968671061a 0xaa413d82750ba2 0x1e2c13e87eb0f4e) (w 0x237e18689229083 0x12c446f84e30fb1 0x1ac45f88410cc2 0x7040e2816d00d2)) (q (w 0x1604212878b0326 0x1d742a582290afa 0x1dc3fb827d0fd6 0x284448a442583a6) (w 0x288403848bf8452 0xc5c077893280e3 0x1f644cf8071122b 0x1fac05187a7117e))) (q (q (w 0xc62051c02704fa 0x28c18cc78b0c1e 0x109411481c1038a 0x9f43f5875d0a96) (w 0x1dc3fb86c50fc6 0x7bc0f481d30482 0x28c0c983188147 0x1fdc3ae827d0fd6)) (q (w 0x195a051c1d300ee 0x15f42c086031412 0x180c29b87cd0926 0x15ec33185bd0776) (w 0x1f8c05187f30afa 0x90403b87f70d8a 0x1de0f781e903a6 0x29fc034806b1081))))) (q (q (q (q (w 0x8a4160878b0326 0x237a051c27d0fd6 0x1f643c581d38326 0x1974306860f0962) (w 0xc662be85810cb2 0x151c13e87eb0146 0x158c3df40a380ee 0x1d72051c0770146)) (q (w 0x16e403b80a303aa 0xb0448f40a380ee 0xaa454444258c1e 0x264c13a45bd8afa) (w 0x3fc21b46c58326 0x22fe2588ac89083 0x28c3fb82b1159d 0x10ec5008120922f))) (q (q (w 0x111c24287cc9247 0x14843df892305ca 0x98c0b680c9056a 0x1dd441a87e304c2) (w 0x90c2ef85f3049e 0xaa4087807f050e 0x7a43ae8241159e 0x15ec2b8836903de)) (q (w 0x1dc2a387a70afe 0x1e2c30a827d0fd6 0x1fe03b81d5122e 0x1432127c14f0fc5) (w 0x524127845914ea 0x28c3fb822905a2 0xb4067883e890b 0x109c2008403009a)))) (q (q (q (w 0x143425884830ffe 0x99248bc3e70e6a 0x120c0ca893f019e 0x1924284852f0a52) (w 0xc344a684270962 0x1e9c48b84630f7e 0x9f43f585470452 0x28c3fb85bb0b72)) (q (w 0x1dc0ea82410eba 0x1f641f381ef03d2 0x12143e6824f00fe 0x16ec16582d10292) (w 0x1dd413582290b72 0x1da0eac0770516 0x2a64564424f8aca 0x9960c982b106c6))) (q (q (w 0x7543c5824f0eba 0x9f43f580770a8e 0x1fc3ec80a30fee 0x1540e781ae80ef) (w 0x6b4030811080ff 0x18455f40a3835e 0xcbc2718284839f 0x15f42c081cf0362)) (q (w 0x9f403b836903de 0x73e22383f10c1a 0x20e433088a90f15 0x1dc0c4857d0b02) (w 0x7440e441d58962 0x75430781ad0393 0x237c29685d10bfa 0x6242bf857b03de)))))))) (q (q (q (q (q (q (q (w 0x1fac186854900ee 0x15ec0e441d584fa 0x1f620e4c0770afe 0x73e3df81cf03aa) (w 0x55c02c827f0289 0x1f8c12081af035a 0x22340e480eb0962 0x173c2fe894d084e)) (q (w 0x7bc0f4830d0a5a 0x73c3fb80770312 0x9f43f587bf0a92 0x7262fe81c8839f) (w 0x1f640e484470145 0x1dc13e81ef039e 0x73e17a83488147 0x7a412083df00fe))) (q (q (w 0x7bc05181af00c2 0x28c22e827d00ee 0x184197407f8392 0x7260e888e28147) (w 0x75603f89350f99 0x2b3a0e6c1cd00ed 0x7543fb86670b7a 0x21dc3fb41d58fc6)) (q (w 0x2b3c15483190926 0x1dc0e8875d0b72 0x1fac3df854903aa 0x74603f87cd04fa) (w 0x14040f4c16d04c1 0x124c31f87050b9a 0x74439685ff0eea 0x7460ea807f0f9a)))) (q (q (q (w 0xb6c29683151185 0x33c1bd85c90c4e 0x1c1431f8643005a 0x6243d385710d12) (w 0xccc13e87eb00ee 0x1fc3e6849303a2 0x22543ae424183aa 0x15fc2bd88b50bfe)) (q (w 0x93e03b81890452 0x158c12782410ee9 0xb9438241d183a2 0x7442a5875d0392) (w 0x9f43f580770af6 0x1fe0ea807f0f9a 0x7bc0e682910359 0x1fc3f9827d00ee))) (q (q (w 0x1fe14b8ad280ef 0x1fa0d6c6250c79 0x234c3c5407f8bee 0x15fc2be89510a7a) (w 0x736258892a8393 0x13c203fc56100fd 0x16c19741d18972 0x9060b6852083ab)) (q (w 0x192a127c8b50eb9 0x189427584871242 0x9fe123826084fb 0x1412142c24b04e9) (w 0x1b9a18ac4d10882 0x16144c483198cf2 0x18f4168837f03f6 0x268c312857110ee))))) (q (q (q (q (w 0x13c64b0852c890b 0xf12280c67b1385 0xe5c32545bb931a 0x158c2e0472d8732) (w 0x234e33886b4912b 0x10c2471c2ad0c59 0xf7428244318892 0x189c235863a87bb)) (q (w 0x24ce314863c922f 0x12e43fb860f1071 0x24fe15482cc9073 0x26361cb839b066d) (w 0xab4358499385ca 0x52c16649df8566 0x1d72504c7111403 0x9c33a4a218526))) (q (q (w 0x267c0e081c501de 0x1654525821704f6 0x15c436586af0dde 0xf9c47045958f4e) (w 0xf842a885c09533 0x39409080510142 0xda40f7857d08b2 0x7bc45c80770af6)) (q (w 0x8c378405182aa 0x1ae4126818b0322 0x3d407d827704f6 0x2a643e6805101d6) (w 0x1e9c13287eb0b2a 0x19341d084b10c8a 0xac455384bd0c4a 0x8e510828b0f16)))) (q (q (q (w 0x1fac090807d0ad1 0x2b1c1b18ac10142 0xa4c21b875d060a 0x1cfc07f81551172) (w 0x12c4322836903de 0x1134145878b154e 0x2582011c0230fb2 0x71c0e2817102de)) (q (w 0x1f32028c7a70ae2 0x8c3ba845910e6 0x1bc606e88368317 0x1fac39fc613050d) (w 0xab40e280510312 0x1212028c2cb0552 0x141425887fd058e 0x144119871107c2))) (q (q (w 0x95c378812100ca 0x21dc24186b9016a 0x8c3ba815501fa 0x5bc3b340518eba) (w 0x1e9c2b8848584ce 0xb4416582b3025e 0x1cc09046b98086 0x8cc3b387110192)) (q (w 0x10c35c822f1312 0x18943d3857100a2 0x1dd40aa80fd10ee 0xa3c3ae818b0046) (w 0x1f340718a6c80a3 0x120c0c5805114be 0x1dd40aa80fd10ee 0x20da028c7e30046)))))) (q (q (q (q (q (w 0x1dd402887d915b2 0xb32028c7e30046 0xac4474818b825e 0x1dd443b80510f16) (w 0x1b12011c7e30046 0x16f45044051861a 0x15f433385c307c2 0x1fdc3f180770af6)) (q (w 0x153c12740238046 0x93e2a3807f0fe6 0x1dc2bd857d10b1 0x1efc01185470fc6) (w 0x1efa2dec023049e 0x15f42a785c390b2 0x1fc3f980770af6 0x1ae601185470fc6))) (q (q (w 0x15ec2be85490b85 0x1f8c03f87f300ee 0x2b0a2e1c0230a8e 0x9dc3fe804b01da) (w 0x15c415886251192 0x25443c582450f4e 0x1ae43ae85c30fd6 0x16f43ba80230a8e)) (q (w 0x1f6430881c88de3 0x1d742e187eb0de2 0x1dd401185470d72 0x2b4444e41c98b7a) (w 0x16f43ba87e309ae 0x1ae43ae89510f16 0x1fdc305853d0312 0x170c3f5857f0392)))) (q (q (q (w 0x8e01185470afa 0xf7c27a81510e21 0x22540e4c0230776 0x16f603b857b0afa) (w 0x96a2e1c0230972 0x1fec18287eb0c26 0x27a212dc801111a 0x22341ce8595029e)) (q (w 0xac4400865110be 0x12e4145878b04ca 0x16563ae80230fee 0x165235cc1c90b81) (w 0x53c01145958526 0xfb43fd88fa8de3 0xb44117884f0c56 0x1bc427a89e9077a))) (q (q (w 0x265c3d385710566 0x170c3df80230972 0x96a315c7f70eba 0x8c25c857f0afa) (w 0x1fdc2e187bf0c56 0x54c0a3871084b7 0x96c14c45c38292 0x14aa12dc59500fe)) (q (w 0x15bc35c462b8b92 0x1ae603b857b0afa 0x1aa4338817304c1 0x85c293819d0d46) (w 0x3bc4008651111a 0x225c46482b101da 0x265c3d38571048a 0x1514354c0230972))))) (q (q (q (q (w 0x1dd43fb825b0366 0x20e42de425b8b2a 0x19dc41f45458046 0x237c0ca85d307de) (w 0x9ac3d387fb100e 0xcb22cac0231072 0x15442dec53b14f6 0x15143df85950fd6)) (q (w 0xa2c3ba857f0eba 0x10841b4857d0c1e 0x22da2a2c28f04b6 0x8a2cac3bb0906) (w 0x7fc4fc467793a2 0x29fc0e08643004e 0x1e9c2b882c709da 0x64c15782ab0046))) (q (q (w 0x1bc62588ad10fd6 0x125c27b83770c85 0x267c3788a3b0d92 0x2b443f58193122a) (w 0x19dc25884b70966 0x15143c587a70ae2 0x299401146778046 0x19de3ae86770de3)) (q (w 0x1dc2bd857d1335 0x1dd414986768fc7 0x21660778674906f 0x217e16581b51139) (w 0x15f42ae860b0b79 0x8d22dec57f06d2 0xb3435a81f902a2 0x3b413986710596)))) (q (q (q (w 0x27c446f8199100e 0x1ae43df85bd0fd6 0x1e9c13182610056 0x1e2c122825b0842) (w 0x19dc0d988370a8a 0x2a34356425b8046 0x245235cc5710d6b 0x13b416848958332)) (q (w 0xabc35c81f90f36 0x1ae601182450556 0x3bc07688d30469 0x9dc10781f902a2) (w 0x1ae416582cd113a 0x1e9c13182610056 0x20dc2a2878b048a 0x8c12d86770366))) (q (q (w 0x70412189ba846b 0x19ac2df425b84c2 0x1fc03b857b0afa 0x248a13bc02309d2) (w 0x33c2f987cd088e 0xda40c489610d02 0x185408287a70ae2 0x2aea2a2c0c90fd6)) (q (w 0x1a40908675088e 0x19ae06487a700ca 0x27a41de848906b5 0x71416384f309ea) (w 0x4143d385450cd6 0x170c15482350fb2 0x8c4cb86ad0746 0x15c4159828b0eea))))))) (q (q (q (q (q (q (w 0x65450744898f7e 0x98c3b385d10a8b 0x158c3f587bf0912 0x5c40b782770aa2) (w 0xa2c3ba87a70ae2 0x9de3fb82b30eba 0x13d44f4827d11f5 0xb1c11789a109e6)) (q (w 0x9dc130825b0b9a 0x1e9c2b887f7132e 0x8d43ec8615020a 0xa2c3ba80230552) (w 0x15f42c089eb0eba 0xaa411a87d90c2a 0x1bc212dc6f1051e 0x8d43ec82779422))) (q (q (w 0x98212dc25b0f16 0x6d6165889d036a 0x9f64d9800d0d21 0x1dd414582770f15) (w 0x234213bc2350fb2 0x9dc163c91d0ba6 0x21ac19742778046 0x7bc16288ad1132)) (q (w 0xfc41b6836903e6 0x1f6422384b108d2 0x2034308825b046a 0xfc422384370872) (w 0x8d43ec82770f9a 0x1f6407f825b0962 0x2b443c541ef846a 0xb3c0e484b11072)))) (q (q (q (w 0x1c443ec81510466 0x1efc2e087e3133a 0x1d742a5854f0fd6 0x1dc2bf857b0afa) (w 0x1fc3f981ef0a8e 0xb1c3ba40778046 0x8c0f78547116a 0x35c33a402380ee)) (q (w 0x1fac2a78a4880ef 0x1fcc01187cd150a 0x7260f7854700fe 0x7243ae80231501) (w 0x16f435487f683e7 0x7cc3df824f0eea 0x7243ae89510f16 0x8c3e68a850fd6))) (q (q (w 0x1fcc3ec81ef0a8e 0x72c28d41f380fe 0x6944ce867d0bfa 0x1fac0e4875d03e6) (w 0x151c01187cd150a 0x15fc03f87f303de 0x8e2be83690af6 0x175203fc3170855)) (q (w 0xe7449541c988da 0x19b20e5c4bf084e 0x292c31641ef89ae 0x7ce35689df097e) (w 0x67a11ac48b1381 0x93e0e181c7041e 0x5dc0e281d9033d 0x13da0ecc24f135e))))) (q (q (q (q (w 0x1a7c0ec424f86e6 0x766338867b0d46 0x6441ad82e713a9 0x9942ed827b0aea) (w 0xe6c52884bd0562 0x70a12dc3e70856 0x1a7c0c98a7f135e 0x71213bc67b13aa)) (q (w 0xd6a18bc1c3135e 0x12f425f86251532 0xdb6145878486d3 0x156c236c3db068d) (w 0x15c6145877e8913 0x15ee1748307146d 0x15022bec4631525 0x127c51b457f8352))) (q (q (w 0x26aa24fc0d3091a 0x34c41f4025804a 0x109c02680b7000a 0x160643687ff07ce) (w 0x17520f7c15503dd 0xd6a2dec5790aee 0x5bc13345c385ce 0x19ae0fd81c68c5b)) (q (w 0x762336c005107d 0x158c1a341d9805a 0x20fa33bc46307b6 0x191a354c04d01ae) (w 0x1ae62a885990a26 0x1bc60028171107d 0x762388c8a70e01 0x1aa20ecc30d066a)))) (q (q (q (w 0x1aa62138005016e 0xc341ad86a7033d 0x14440e4419f860e 0x100c20283790af6) (w 0xc341f382450b7a 0x10141bc82da8393 0x5c4423475d8806 0x7243ae477581ae)) (q (w 0x7263ba867b07ce 0x7222e1c5c30801 0x3bc076800501aa 0x10042de849e8393) (w 0x71c0e0833504e2 0x1c40a581328ebb 0xd441aa8277024a 0xf9c250840105b6))) (q (q (w 0x3bc07686750d2a 0x9cc1654695800a 0x127c2008335062e 0x1a7c3ae817703ba) (w 0x15ea0eec0050cf6 0x16f42ea89c30c5e 0xcd4173831704e2 0x77434f84a10802)) (q (w 0x1433d830d0a22 0x109c0e4886d060e 0x16043ff80ed01de 0xdf434a41dd87ce) (w 0xb2c20082ab05b6 0x3bc07683e70942 0x1ffc1f38427000a 0x10041a882da84e3)))))) (q (q (q (q (w 0x8cc03884a104ee 0x9c407780ed000a 0xf9c21381c903ba 0x18ea038c5810ffe) (w 0x34c03841c98b9a 0xc3c2bd407190da 0x118c51441dd85ce 0x2601b800884e3)) (q (w 0x63213bc5991545 0x1b2442780691386 0x8ac33c418d9186 0x12c2c281c50dce) (w 0x6341cd842b008a 0x190c1bd8584831b 0x144c2cc8a76866b 0xdec0c6437d8c16))) (q (q (w 0xf9c4c182350c86 0xe6c078842a831b 0x1b44006835b0d22 0x33c06b800507ce) (w 0x161436686e881e3 0xa2c3c445118baa 0x1afc34f457b8ee6 0x12c19e831705d6)) (q (w 0xe6c1cb842b008a 0x12c21545818002 0x1a7c1878069062e 0x42c086c91186) (w 0x20fc0ec842a8003 0xb6c016800507ce 0x127e066849e83b3 0x249a2c0c373116d)))) (q (q (q (w 0x154428c45bd8b1e 0x1a4607689688c5f 0xc5a34ac37d0ee1 0x3bc0c8842b0092) (w 0x197218bc69b0ce2 0x14b42c785d11152 0x19fa34dc193124e 0x1a4412d827b0322)) (q (w 0x15e432641918562 0x8ac1178a4b03e6 0x3bc33a867b0596 0xb418b86ef0322) (w 0x1a4425f800507ce 0x18ba0c8c2650562 0x8c0fa41f38a26 0x96e011882883eb))) (q (q (w 0xae2317c0230db5 0x8c4ae42b98046 0x5601180148d3f 0x7a00dc0230035) (w 0x8c3d1401f8046 0x1b4601189bc8d9b 0x1c8a36dc023153d 0x8c4f146e98046)) (q (w 0x124601184908e47 0xd6a011c0230341 0x1433f814f049e 0x7fc0bb41a1805a) (w 0x1d1c1be873a82ef 0x24f82ce 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1182081068773170219138751092532070464880975879),(1,144294180267714720978730915843553859092484),(2,67),(3,123160269398220),(4,98967322140813),(5,1148518522240155798),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,810728206269186100),(17,1040433780048076967),(18,468396903785209861),(24,7674638256168252850309),(40,31435871731112846626840617),(41,8191327264454791561351),(56,468426044132204585),(59,119989023840511190087385094),(63,463918595878076423),(69,283148828649031044570458329201318871220356),(71,1491011),(81,1035941177416278183),(82,120960709206197),(84,67103352923392055109140628),(85,6493974569610130817159),(87,1148538315999994054),(94,5704704053),(97,118211795869897),(98,8191295734861366821014),(111,120960709206217),(115,1108005919353659542),(120,17614197995917986568899581996653780998),(132,999917878961954963),(136,7969961830873688367239),(138,9187550532977523703905),(154,53332018872388),(158,12950091770787864870978),(163,2751725585),(173,311994441502525245713119985710),(174,7969898756287098962068),(175,4990047236500344315685013342699654),(176,1071984270166646959),(177,140204444541154),(186,1315075283132653572),(187,1315111018065862660),(192,4990042282019735149658621567631494),(195,810742502202318980),(197,6241632277),(198,1182081068773210783958864831969689405082361860),(200,21103604038919223993128169156439777301),(205,727940178971584252433408524294),(206,10847144907794660253702),(207,144294679154188313281223648958407906746374),(208,2150175606163313045100183299440646),(210,8560329705974398263431),(213,819750800968704134),(214,1040492),(215,1035923583082487942),(216,1035927981531652230),(218,279253417023914025),(219,42374132388109499931057606114581168198),(228,7248511027),(229,69824827506767),(230,14966317166),(231,7969952820925856006280),(232,572010485164728400),(233,31435871762645741338026025),(234,1035941177416278159),(236,9500730840775638869159329554308792814300404170756),(238,2150158273491421285300415744196626),(239,4021858626415561875526),(240,38085074311363111413989420),(244,11073396786),(246,311992929939422362203222278210),(247,140202833838225),(249,134156258173124),(250,102266259734690),(257,1153052362061512877),(274,9076622340864584368191),(275,77380661294717441678770326),(282,745557),(288,1099008066618687525),(295,10939777126),(298,75566866777478066511241399),(300,77078097897519442973646995),(301,9445881510652762488994),(306,4685941425714160394281),(311,38386973855493776128679991),(312,1153045214564786336),(315,1153061709118496958),(318,212945636320753039272520499204),(319,3959857188),(322,34088820334630),(333,67103426629303556386209934),(334,118211795779765),(335,140754200355032),(337,1548468),(339,75264709141079201391853694),(346,7933005263191206428817),(348,1148522920622260386),(351,9408852906269715611798),(355,6510256181),(361,80273342496835),(364,140203236450505),(365,22972247214609227875139588),(366,887298196832829572),(367,896305396087570564),(368,950348591616016516),(369,124804368744580),(373,1459208065542299652),(374,1459212463857246212),(377,70125667467949770584162437),(385,954875284611965060),(394,8302025743299115614368),(395,65300434878959124280299824380154888196),(396,1643872141999194156),(397,2150187984958800258232302042628102),(406,963883583378350214),(407,1035941177416278150),(408,1035945575865442438),(410,200117290836012),(412,9445881514501254799550),(425,1148555359436914878),(427,1148555359906676919),(428,981901280825409620),(429,15053020595190753755202),(431,923326993851793540),(432,15034196180),(433,4685941425713019543593),(434,932334193106534532),(436,123315119551120691188899906),(437,986377388634980484),(438,123157449801782),(439,119860593524899),(446,17114652838),(455,130303671771268),(463,38387453479846891496267846),(465,1842030525603495980),(466,8560262140434176311432),(470,1013431976714764496),(481,262470492148165809933201719312),(494,68010268698602296885641361),(509,9076798003793396162710),(517,120960574890165),(523,990910679573102740),(527,34088551882774),(529,4464607518428148080678),(530,1153061709118447799),(535,9445746397715198877729),(536,8302025743298780012704),(537,140204175982807),(539,999917878962077846),(542,1013428127551529110),(551,1564769),(557,990910679573217476),(564,999917878962200759),(566,8560302678878136615108),(571,1941596),(574,9002997515050206584980),(578,32038969428721474560229382),(580,8523409190730717511876),(584,981897982156251301),(591,32039965697034236815646726),(597,6510329941),(599,515044718053547161498277707908),(602,122408425186410819356295234),(610,1157562005512503348),(627,936841641964216462),(631,99515802632276),(632,144297005627753958997277645950011090026500),(636,9408911464061128679632),(640,262463237744567271133242507268),(648,36876259347866505580003372),(650,73753072152125359902728340),(654,129757942939812),(657,1153061708313116883),(664,1153045214430568608),(665,1076488417469587590),(666,9002984003701568995476),(667,1153058410315186389),(668,131404995559591),(671,1071984270166769830),(673,1035937876733272169),(674,3837386691974174941191),(692,69823657410009289765077124),(696,109963310071862),(701,7181090868),(702,1013420427144495249),(703,74357498236005667501957255),(704,53332488593477),(706,200118431744044),(709,77380034150470326601253037),(710,8744680027829260558468),(714,14832771169),(715,1648386740299874350),(718,9076843046387410460847),(723,1144045712428351662),(731,9999671349),(733,262472305868950137102397882384),(734,8818012098223959105577),(737,8275485589386824681509549414883394),(738,9445881511203122577584),(749,572017629976780822),(752,1130525566757953671),(754,8560239617486827618436),(765,8560302678878136598664),(789,554003234286264358),(790,29140078370836),(791,105015844151461),(794,74357940935341591244529842),(795,139654822838458),(800,17614360195764021198591594200123359236),(803,9408911461862038323398),(809,1810540),(810,68010194893611054185111712),(814,1153061708313116862),(815,126456656355462),(821,4021858607171692167176),(822,243207025469734916),(823,1751936540138848260),(824,1769950938648330244),(825,28110661563317320664932358),(826,1787965337157812228),(827,123708548628676),(828,1751958533056086060),(829,1823994134176776196),(830,589329584920792348176835461254),(831,1842008532686258180),(832,7932955736241568268438),(834,2474716443648698497529500680732678),(835,631423777755100336306609701014),(836,6174449684),(839,1040449725718405270),(840,47832917008403),(841,1143996227424780340),(842,1148516872166883380),(845,633902377325937933076073472041),(846,119311306784854),(847,77380661402821424854696098),(848,3350821),(850,73753182904654541010337960),(851,3350823),(852,232759024658543927256024277013),(853,14352044320389790793794),(854,1783483730447679532),(855,14499618272979467206722),(856,1819512527466643500),(857,14295834771),(858,32038674249289998237212676),(859,7969961829224622252167),(860,17114652870),(862,3252549),(863,3318085),(865,463904850171043881),(866,3837386676580274069545),(867,14794766178158820032578),(868,14942340130748496445506),(869,14610298737421724516418),(870,1148541615004549255),(871,1121517267924459668),(872,65894390187793823386845316),(875,3318097),(877,75264155684704446714396840),(878,80273342496875),(880,756685010740740136),(881,900800198816596040),(882,954843394345042004),(884,1013429776953188487),(888,16322454104337234301960198),(889,1143994578694602878),(890,963850593599782998),(892,819735405523927094),(893,1035908187637710950),(894,1008886589873487968),(898,6510256196),(904,68008718973901035385815056),(907,114905475432480),(909,1153058410315284696),(911,140754200461527),(913,1013429776952729733),(915,972894630655066260),(916,127008023060627),(917,127008694149255),(918,69827176308815),(920,1040449725517078678),(922,1153045214564909201),(924,1121518367436087446),(927,8523251546600273920150),(928,123709353959560),(930,1148541614803321039),(935,262463237560086321246666539012),(947,262463237560086321248075939846),(957,1013431976379072695),(958,1013430876733325513),(968,73752777004220180550230217),(969,1117012568181407864),(971,1013428676904157317),(973,50581092057133),(975,1153052362061652173),(976,391858251249369095),(978,15101141125),(980,2150158270771006118239627001348102),(981,959359089606967336),(983,1116972980930379896),(985,8302007721203017785480),(989,1035937873579024425),(1021,463922444504809545),(1022,8523595838),(1023,51682885672982),(1024,69825297276990),(1025,9408812373322977894598),(1026,3837386676579804168214),(1027,463922444504735766),(1028,1013432525396541492),(1029,50583374045204),(1030,9408839395470833500310),(1031,140202229817554),(1032,10134519894),(1033,1044959372659728548),(1034,119305065365576),(1035,119305065463880),(1036,977380080823631924),(1037,990910679573217461),(1038,3837314627233714348040),(1039,139654687866932),(1040,977373484559269928),(1041,999509),(1042,8053489704),(1043,1013428673481703560),(1045,119303454752840),(1046,65288635762665729982890036),(1047,119303454769224),(1048,9003074081740625051817),(1049,75264118746180302954217619),(1050,135255031472338),(1053,81919790997589),(1054,69827176415287),(1056,122060287959238),(1057,8117540287063462060180),(1058,66498890031610684440100996),(1059,30240126828564),(1060,136905774579798),(1061,756686656652083240),(1062,1148536666665304214),(1063,262470492037476332793191841836),(1064,3252503),(1065,3624304680),(1066,8560262140434176327816),(1067,7181090856),(1068,119989097627488584571437060),(1069,47834460618772),(1070,1013428677844189334),(1071,279253417023840293),(1072,46733808017428),(1073,1153061707440652496),(1074,9076897086833086128283),(1075,1040445326731427912),(1076,999521),(1077,972894631594893460),(1078,5839167508),(1079,119687567288493311217205314),(1080,7969898751338625532039),(1081,5839167541),(1082,4058752127208035762198),(1083,1040476),(1084,1099005867595538637),(1085,136903425425460),(1086,16710549556),(1087,136903425425462),(1088,69822679760934),(1089,954842291477291049),(1090,3691421732),(1091,5704925237),(1092,5570469908),(1093,1044959372659425413),(1094,572010484829143110),(1095,13540387581146570522690),(1096,274854729019115366590001463342),(1097,887266306565939270),(1098,468430991934283783),(1101,4685936918815998140457),(1102,34088551882790),(1103,4058752127206357917734),(1104,15034196175),(1105,9002970490152766119957),(1106,3837233538248413872133),(1107,1013406682913554568),(1108,105007051849766),(1109,6510215200),(1111,1153061707440578750),(1112,9003056067341779460188),(1113,572010484829167686),(1115,6510313552),(1116,76774980719648480066453646),(1117,8188076117),(1118,8523620437),(1119,1004372540053184550),(1120,68010157747887788702957702),(1121,262470492037476336092465086468),(1122,136904701427878),(1123,8523710556),(1124,69822679785510),(1125,122601385640006),(1126,604184865207614306663943946248),(1127,50583239802933),(1130,436899746289025041),(1131,1153058410315186392),(1132,1148555905367113890),(1133,30240126844950),(1134,114905475416096),(1135,3837386689776091471910),(1136,67075914219597),(1137,8523726907),(1138,32947139699609123953328172),(1139,8254824468),(1140,3691421716),(1141,3837386668333064380454),(1142,753747),(1143,6174711876),(1144,69825297104947),(1145,9408965512754617868478),(1146,1148553160883396798),(1147,74357239914028594649227462),(1148,47834460635158),(1150,9371900798748634554406),(1151,9002984002601855197205),(1152,972894631594852533),(1153,572010485164728352),(1154,4058752127208774099017),(1155,794672),(1156,1040481),(1157,990910679572709509),(1158,8486403092793753395252),(1159,118211795820692),(1160,9371909852130196578344),(1161,9076811514592278274246),(1163,7248535643),(1164,62871669684270893737582734),(1165,69826371133527),(1166,5704687666),(1167,9445881521099733999806),(1168,314470321470415540720478142508),(1169,40878426359450087458638502489129926804),(1170,9445746397716005167305),(1171,4058752127206894788649),(1172,1076417492458979366),(1173,8523726942),(1174,9445746397715736682656),(1175,9445746394417134690464),(1176,9003002018649834406021),(1177,884795),(1178,1040469),(1179,896273507364388902),(1180,9076811516241478590614),(1181,1153061707440644241),(1182,9076843046387410083975),(1183,1564704),(1184,9445881518900173889726),(1185,8781690634858913120422),(1186,824257697989820468),(1187,9408911461862038323366),(1188,127008023036070),(1189,62870636617056572025143429),(1190,463918595878494230),(1191,4058752127208035786790),(1193,1013429225250160692),(1194,1108016365787996358),(1195,73752444949314401467441285),(1196,8523726910),(1197,77380661402821425928437922),(1199,1121523309331882046),(1201,4058752127208773836841),(1202,1144032512986611838),(1203,116560313360519),(1205,311992929976338370547801489474),(1206,69825498669088),(1207,77078171589914098054824056),(1208,108313439215748),(1209,3837386691973973729321),(1210,247725470047715335),(1211,1144034165945630846),(1212,557140121031340012155456602132),(1213,999917878962102407),(1214,107),(1215,876636),(1216,972895730905170070),(1217,753723),(1218,9408965508355497582782),(1219,1117010915222388856),(1220,69827176046639),(1221,6174711875),(1222,468426593351049284),(1223,1040453574143418569),(1224,9076798001594171465878),(1225,887266307572621385),(1226,468430992672219143),(1227,8523595835),(1228,9408839397120100843670),(1231,47832447107091),(1233,8523309088),(1234,1004420926618452022),(1235,108312969494662),(1236,3837359656632179630088),(1238,6174416941),(1240,1747425245675167748),(1242,9076766462650871070886),(1243,9408947493956987895931),(1244,73752740119740881854677140),(1247,1837529677708247086),(1249,1819512527466668073),(1250,69822209974304),(1251,981902380337037398),(1252,9076798001594171441302),(1253,999917878961037335),(1254,1040455223477985427),(1255,69826371084375),(1256,794718),(1257,77380661402821424921804962),(1259,2576128491667288936085707345477676),(1260,77078245480477032680317118),(1261,8523395679932774949014),(1262,609136625549358428175966994566),(1263,1819524075560099884),(1264,73752444949314404689027219),(1266,52292129844532700460974216),(1267,1148554810553598168),(1270,4021732521227411881988),(1271,4706088535477877643381044008779910),(1272,56628540227631),(1273,463901001544548359),(1274,468430992672694351),(1275,1765480330611507246),(1276,262463237744553761983627837444),(1277,9408961004756541432034),(1278,1076486768202145926),(1279,9187451443338951557268),(1280,507921),(1281,127557107744932),(1282,1044959372659204229),(1283,9076798002144061571255),(1285,7785431311700773118084),(1286,4990042280206309504225034221305990),(1289,135805256892580),(1290,1099005867595309229),(1291,1099008067021627556),(1292,463922444504834121),(1293,9076770979996407218326),(1294,1071984268623061157),(1295,69825498636343),(1297,436899747497435168),(1298,53332421566496),(1299,6174384160),(1301,19949231603717367903961094),(1302,9224480056519031406770),(1303,136905774579814),(1304,9187469459386929922181),(1305,463901001544704022),(1306,1008926177124515936),(1308,9445854497302812229833),(1310,1153045214564942040),(1311,4058752127205888040982),(1312,9076798003793396162695),(1313,70125667499474967975755911),(1314,972894630654156850),(1315,572004986935435337),(1317,1648378493358686257),(1318,74357719601440902302261449),(1319,990910679573217428),(1321,47834460618805),(1322,1013430876733325493),(1323,9445746397716005183689),(1324,6174711861),(1325,8302034753247350751377),(1326,9408884439714182586569),(1327,696373),(1328,17614096571487847391846150224063021060),(1329,1153061709118496990),(1330,794686),(1331,17114521813),(1332,262471096943157547919076810818),(1333,990909029500354708),(1335,120960574890117),(1336,8523368657784919343254),(1337,140202833805520),(1338,1810559),(1340,9076870068535266394247),(1342,972894630990610580),(1343,3837386668332997222408),(1345,5704802357),(1347,121502545084448),(1348,1153061708313141438),(1349,53332488618001),(1351,9076770979996205965462),(1352,463901001746030614),(1353,972888030498160785),(1354,8523276320),(1355,9002984002601856114836),(1356,67076048461901),(1357,7674606730970861240456),(1360,140204444549336),(1361,9445881521099197178046),(1362,1076417492459208774),(1363,8523595831),(1364,393233),(1365,9076798002144061571207),(1366,9999654962),(1368,8302007727800557535380),(1369,999917878962151559),(1370,1121518367436087431),(1371,123709488177287),(1374,1121530463204942039),(1378,135255031472341),(1380,572008833883758630),(1382,8302034751047790231679),(1387,1062977070576607396),(1388,123709488275639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x821b6c36d0edd 0x289c0c6475d802a 0x14066814f0342 0x25fc03884b3096e) (w 0xf9c09a802d0926 0xdec00081d8826b 0x15ec20082350c86 0xf9c06680d30942)) (q (w 0x6002887300e2 0x5dc16582730381 0x19ec21586991386 0x130c3d0839b0cde) (w 0x18fc32186d90b9a 0x12844c18317046a 0x1c41f380cd01a6 0x409a800510e6))) (q (q (w 0x4d4250897e826b 0x6442508400826b 0x1c41f381350002 0xabc358400190e6) (w 0x6000886c80e3 0x4d600a801f0df1 0x1e820c6c3050855 0x15bc2fd4191848a)) (q (w 0x6c3ae41a18112 0x162428d41d9803e 0x1e6c515431782f6 0x5ec2c4851c8af7) (w 0xd5426146d98aca 0x7c37044c386a2 0xb0c0fa4775802a 0x27c14d81448f17)))) (q (q (q (w 0x289c358429b81f6 0x33c122857a8f47 0x260c3d141918322 0x17340f4851c8af7) (w 0x66a0f4c63f0b06 0x844166419b932a 0x53c2bdc57b05a2 0x262c25984b70d92)) (q (w 0x16061f384010b02 0x25aa3d1c5cd04c1 0xdec32147a7846a 0x1d423dfc3e70802) (w 0x1bfc037881d0afa 0x19ec341857b0296 0x3ac05b80ef0cde 0x324000839b0856))) (q (q (w 0x202c1f38401005a 0x214c14987570f4e 0x97404785810002 0x155c3c347cd8f7e) (w 0xe6c1d0851d0a52 0x1724130816d12d6 0x160c31f82350b9a 0x43a587630c86)) (q (w 0x1004172808f0b02 0x100a3ecc3e70f9a 0x4820c8c3e70322 0x1bc042881d12a6) (w 0x1a0c2bd814b0e02 0x3bc0aa866f0cf6 0xe6c21580eb016e 0x43a480c907ce))))) (q (q (q (q (w 0x1f640c8876f0f4e 0xb404785810002 0x1f341f384030802 0x118c0ae406f8f7e) (w 0x28ac0fc82ca82bb 0xa2c037419184c2 0x1a0e3d1863e8af7 0x1d642aa833d0ea1)) (q (w 0x10ac294851d008a 0xe6c1cb83a102da 0x17342e4896b04c2 0xdec31f823501e2) (w 0x9ac3a486430b06 0x10042bd82e51316 0x1604037880b07ce 0x1be037828f0002))) (q (q (w 0x3c623180890f65 0x6821cdc30f0855 0xf8454d41a188c6 0x4429457b82b2) (w 0x89e16182268b03 0x214a1cdc0ef0735 0x233c3bc47a784d6 0x1be250806e8f67)) (q (w 0x8de11b823b03e9 0xf723dfc69902e9 0xadc0fa43dd88c6 0xa3c3c742b7857a) (w 0xec61d88656857b 0x190c534837b05b5 0x100405b80d3046a 0x109c02680050806)))) (q (q (q (w 0x2de25087ff07ce 0xb6e26e84e51469 0x1dd2037c06f016d 0x6c09a40b78036) (w 0x127c33f85c2826b 0x26fa066c0d3019a 0x13c0cec19d0d4e 0x176c13d8527042e)) (q (w 0xac425f83e70856 0x21b2027c00100de 0x118c43840d381a6 0xda4069867e893f) (w 0x34e000806f0e9a 0x10121b4c2e914c1 0x34a066c369019a 0xac4348804f01de))) (q (q (w 0x34e000806f10a6 0xe7429382170339 0x415886511592 0x1ffc1f38427009a) (w 0x34c429819d80de 0xb5446140d38002 0x1a441f380cc8a4f 0x336077806f0562)) (q (w 0x25e2069c29301a5 0x5540ae80c907b6 0x3ac066876908c6 0x12f425f804f0ede) (w 0x16040ce84b10972 0xf9c06987650e92 0x294c027c06f0002 0x34e0ff8260819b)))))) (q (q (q (q (q (w 0x6763268a4b0595 0x1140a583c50679 0x4940fe842b0262 0x91c0ba836903ba) (w 0xf9c48e82670492 0xffc25c804f0002 0x1b1c34b86af0daa 0x12f41bc835b0d42)) (q (w 0xba416a806f097e 0x4964c482ca808b 0x114133802f05d5 0x1aac35d83ff009e) (w 0x1bc25e84bf06f2 0xf9c06688cf05aa 0xb543394045809e 0x1ffc1f38427009a))) (q (q (w 0x1be066804f008a 0x100c02286a90ffd 0x116027806f07ce 0x13a037c375066d) (w 0x1dca022c045017a 0x114000875b0526 0x9140008856809f 0x15dc1f385790baa)) (q (w 0x1502000c045009e 0x3ec3d7404582be 0x54446a404f81ea 0x4c61f0850c819b) (w 0x23020afc4d50f25 0x3d437c41758252 0x7f6249826e83bb 0x1882137c4951075)))) (q (q (q (w 0x1a7a175c6030cca 0xbc428e437593a6 0x134c3c945798b0e 0xacc09245818992) (w 0x170e473863c824b 0x21822eac58f0a7d 0x1724482402f805e 0x77607d81dc8bb7)) (q (w 0x19ce07d80f50de5 0x1a5e24e848b109d 0x1e4a18cc3190b09 0xf5428646a18796) (w 0x6660cc89f88d4f 0x1c22eac3050ba9 0x119428540718556 0x1fe077807e8d53))) (q (q (w 0x18820c6c18d0a75 0x157e302855f08ce 0xda2230c4611471 0x1742a042d585aa) (w 0xda62d2853c80bb 0x1b8a363c06d0389 0x1b5600f80150036 0x182c0fa802306d1)) (q (w 0x16642cd89768047 0x1dd62cd8a4c86d3 0x1a9635282010a35 0x13c22eac1890ba9) (w 0x9262e88249048e 0x285a15dc2bb0f15 0x137405b44f18aa2 0x1f3636489de8f17))))) (q (q (q (q (w 0x247a361c2b10d85 0xa443c247d98552 0x5862d281608fc7 0x1eba2d2c16f04c1) (w 0xe44b847eb80e6 0x1fce26c89988073 0x772234c44708d1 0x158c2bc41dd81fa)) (q (w 0x1fde333893a8af3 0x15ea1eec15907b9 0x17dc230457b810a 0x1676309859c88c3) (w 0x29fa3bac55b0ee9 0x5c0ba47ff8a96 0xc6e16b831a82eb 0x23aa00bc0170535))) (q (q (w 0xc3c0cf4197832e 0x5e1b38016833f 0x1d2a0cfc2d7033d 0xa443c7428d851a) (w 0x57e265815e8537 0x48216bc14f1529 0x168c4fd430f80fa 0x1d72405c5130aa6)) (q (w 0x134c26486cd003e 0x1d842a587ee8d9b 0x2b242ea86508ebb 0xc0a2eac4b9111a) (w 0x8a1c0c3410702 0x251a11bc2370b16 0x59c0b587470b32 0x19461e685048b17)))) (q (q (q (w 0x271240ec03b082d 0x2740a248298456 0x204a41cc4d5106f 0x222a41dc5130aaa) (w 0x98a41fc51302fe 0x7e41684857848e 0x20042ea486d84ce 0x7c16e45d58972)) (q (w 0xc0417d836f0036 0x9140b780029003 0x1bf2438c26b011e 0x2b244bc0dd01c6) (w 0x3bc4ba48998132 0x22d61d189be915b 0xd2a460c0d10cf5 0x15844f348c38aaa))) (q (q (w 0x23462e78426919f 0xb82469c4c914c5 0xefc35748e786de 0x78c11c891891d7) (w 0xefc24c84f68473 0x23ee04e89188933 0x105248ac0250c81 0x107248cc2f508ba)) (q (w 0x4bc133441d81ca 0x8e604d8238923f 0xc6a49dc22f05a1 0xc6e2138429009a) (w 0x10b2214c66f0d75 0x1fec18685cf0336 0x21b411587668337 0x99c349476785a2))))))) (q (q (q (q (q (q (w 0x18a4a3c16d0192 0xbd453540638352 0x15c62b8876892a3 0xd3a4a9c12f11d1) (w 0x11744aec0890ad6 0x3b442c496185ea 0x1abc10b89f690b3 0xcdc01482ec92d3)) (q (w 0x541704971867a 0x1fbc2a487c292eb 0x1dc42a4876892f3 0x201c1f7866c9317) (w 0x1bc4130466d8ff6 0x179607185e48de3 0x27ca085c10b050d 0x1c4356867b10b2))) (q (q (w 0x9cc29748598556 0x184196487590ea 0xb2a4ccc53b0a7a 0x6a4085499b8566) (w 0x1d84158874a8217 0x1cc608287308353 0x267626784490869 0x26861f884410869)) (q (w 0x108e2bb85750845 0x10d22bbc59b12a9 0x222420149558bba 0x14642c384ac9113) (w 0x21ac20b85ef07e6 0x169c50e49ab85ea 0x169e0f1835d07a6 0x13124d7c0270381)))) (q (q (q (w 0x131614a849b10ee 0xa5426286690edd 0x19d424786ca9367 0x62c43b49bb800a) (w 0x19a433187e704c6 0x1d5a4dec9b3048a 0x9824dfc1a905d6 0x3444e0c24510e2)) (q (w 0x271615782ab0196 0x1f1c53389c10fa5 0xabc06a80cb01a2 0xbac13187e10556) (w 0x26f44df89b3048a 0x187430c861b0522 0x129428249c1852e 0x134439c49d38996))) (q (q (w 0x1f444e287dd01fe 0x1fd4122891d04c6 0x179420a49c58562 0x135432845e5882e) (w 0x27044e287e68ca3 0xa5c4de82b1137e 0xa4430d86190c3a 0x31428246199366)) (q (w 0x19a43c240c589aa 0x1ad230cc2910c32 0xe5c468461d8056 0x138419748d193ea) (w 0x1840d549bd8876 0x10124dfc53d0a76 0x2aac19742e985d2 0x27060a58146880b))))) (q (q (q (q (w 0x27160b4816b0be9 0xcba143c061050d 0x25524eac3a70036 0x18344ce49558bae) (w 0x168c1938646933b 0x289c4c186ac93c7 0x1ae4030837c93d3 0x27ae253841480c3)) (q (w 0x17cc54b49f39002 0xb8421a49f78bbe 0x193437949f985be 0xa924fdc58f0b32) (w 0x147a504c1f103ca 0x163c48d4a0f8aa6 0x24243e84a11822a 0xfb425e87fa942f))) (q (q (w 0x17bc12082669443 0x160c4a889190192 0x17f431f863d0906 0x5ac2a0424185ea) (w 0x1ccc308832102ce 0x137c26c81d892a3 0x5ac0b389429453 0x15b421989e69287)) (q (w 0x1b0c37d443388a6 0x1b8436d80210df2 0x5ac14b82950522 0x1d1c00c8013003a) (w 0x14cc21b44338866 0x203c27185eb0cae 0x181c210861b1022 0x2a8400c801308a6)))) (q (q (q (w 0x27ea219c43308a6 0x64009801d0562 0x1be2299c73b0c4a 0x64009801d0522) (w 0x1cec299853c8adb 0x1d1c303816b02ce 0x64c14b87188a67 0x842b685331192)) (q (w 0x64009801d052a 0x10ce2b084330e8e 0x166c2d5855f0659 0x6430288c50a7a) (w 0x5942b0851b02ce 0x1d1a299c16b0bee 0x279c37c86e10d86 0x742338291052e))) (q (q (w 0x17dc2b080190026 0x1b8444d87368abf 0xa5c33486f90e8e 0x117c29b829113ce) (w 0x4c00e855f0606 0x147c28d83890032 0x5ac2fb81650ac2 0x180c0d687468713)) (q (w 0x160c29986fb0712 0x5942fb85610a36 0x84219873302d6 0x4c00c8743052a) (w 0xac42c54389803a 0x7415489b50df2 0x184400c801302d2 0x25642c5443382ce)))))) (q (q (q (q (q (w 0x5ac308853d0b1e 0x93a219c43302ce 0x10cc39d424f92b2 0x59c00c80448867) (w 0x4b40a1404582d6 0x19f429f83670766 0x163c258873702aa 0x59c4ac87fd0baa)) (q (w 0x7400c81f102d6 0x1d1c37c82c50562 0x1ccc022860b0c26 0x1cec0f881eb0866) (w 0x11600e80190026 0x7ae1f6846b084d 0x1cfa037c37900dd 0xaa415886f903ba))) (q (q (w 0x1142a8873a858b 0x4f609e84c0808b 0xde6000883b0dc9 0x4c00e855512a2) (w 0xb12219c1650032 0x640098169003a 0x93c2c582c582ce 0x11439d84330a8e)) (q (w 0x1bd4408884c849f 0x10ce00c801d0026 0x250a127c58f049d 0x5941bc44c18642) (w 0x4c00e80190e76 0x3ac064882686f3 0x22cc47c885b0e6e 0x284c39782e50686)))) (q (q (q (w 0x5942aa853d1076 0x1304399816b02ce 0xde21a1c3050e76 0x175439b43798a8e) (w 0xd0c29f453388c6 0x14f430986f90a66 0x4c00e82c506f2 0x1ccc0b581670032)) (q (w 0x14f2162c73b0982 0xb14379860b0aaa 0x59c39d8045049e 0x64009801d02d6) (w 0x98c2e68240808b 0x7406480e50042 0x117453e80190026 0x5942a380010dca))) (q (q (w 0x90600c8013003a 0x9040b581651025 0xa4c44380208483 0xf9c000854b0e32) (w 0x7402282410e5e 0x2b5a120c0190026 0x160c127c16b02ca 0x437286250c7a)) (q (w 0x4c00e80190a92 0x24144b4852c858b 0x1724313806f13ea 0xb9431e8643066e) (w 0x17f4127851f0b06 0x1c940b58165058a 0x4372830d0e7a 0x4c00e80190a92))))) (q (q (q (q (w 0x85c1d0815a849f 0x1bc482852d084e 0x17242e586250c4e 0x1cf4392863d0c86) (w 0x1bca0adc549061a 0x19b432481dd0016 0x6e403586f90596 0x5a42b286e10326)) (q (w 0xcec023824f02ce 0x56c2c1852105ca 0x1b942fe816b02ca 0x1142a4830d0002) (w 0x4c1c482410dc6 0xeb2023c01d0032 0x13ac258873708b2 0x173c31f84270906))) (q (q (w 0xcdc1dd85290b92 0x56c2c1852105ca 0x1b942fe816b02ca 0x7400c85490002) (w 0x16ea0b3c30d0026 0x109c03681eb09d6 0x17242e786e10c7e 0x59c023852d0aca)) (q (w 0xcdc19d837711a2 0x56c2c1852105ca 0x1c940b581650bfa 0x4372830d0e7a) (w 0x904371824f0a92 0x4c00e8389008a 0x26f423440478032 0x111c1f88615020a)))) (q (q (q (w 0x188c30689c482b7 0x120c43b863f0de6 0xfc447480c90832 0x7400986e5088e) (w 0x1b940ad86f90032 0x59e00c801d0026 0x17f40b385631025 0x114292816b02ca)) (q (w 0x4c00e86f50dca 0xa9413441678032 0x59c38e84ef0c02 0x5940b481e50dca) (w 0x64009801d03e2 0x5a4504826882cf 0x10ca0b2c71d02ca 0x18fc37985c9126e))) (q (q (w 0x7400984a110ee 0x46c02281670032 0x4c37c80450326 0x1c62009c01d0032) (w 0x1c7400980198526 0x4c2a580188027 0x592009c0450e3a 0x1c7402380130bfe)) (q (w 0x4e38e828b0712 0x218200cc5910279 0x116172801d81aa 0x11c0098a5f02cd) (w 0xecc1db86868027 0x1da023c1450c1a 0xefc4274077819e 0x5961d3832e8237)))))))) (q (q (q (q (q (q (q (w 0x1a020b3c8ed0805 0x133c49c4169821e 0x6e6252850682d7 0xdba0f8c10f0015) (w 0x217210bc4a7094a 0x10fa120c44d01fe 0x120c22d424f89c6 0xa9622289fe84d3)) (q (w 0x1052162c4410829 0x111c21b43438c02 0xfb448b842686df 0xe2622c84ac86f3) (w 0x5a1d6c6010839 0x2aaa00bc4d502aa 0x8dc32343b7898e 0x15742f486310c66))) (q (q (w 0x8de3338a630b32 0x51a1dfc5cb0855 0xf5c4bb415182a2 0x5f43bc43d7879a) (w 0x10ae3118868883b 0x1fe2219c3270aed 0xfc40e44c1903e 0x13be0a9871489d7)) (q (w 0xa443c7816d1109 0x12dc21645298ff2 0x14b61f882a4885b 0xfc401f803b0549) (w 0x130629484c0854b 0x116434188ff04cd 0x20044f589768a53 0x17f41f884cd098e)))) (q (q (q (w 0x1bcc35b878e8a67 0x5b434986b3108e 0xec064844307e2 0x22a01dc7d1121e) (w 0x5f40c181210c5e 0x1de40aa8145024e 0x2a5c4ea816d0a52 0xecc01d87470ad2)) (q (w 0x200419486f3018e 0x179c21b8419094a 0xfc4b285330872 0x17f44a384470836) (w 0x13ba045c7d107e2 0x4840a484f70782 0xfc4b284190906 0x17f41f884470836))) (q (q (w 0x1f4401d89470f86 0x1242194c08b0fce 0x170421b83b508de 0xcec11483bb060a) (w 0x5b43b081c7067e 0xb9428a8a970832 0x106c01f89650a2e 0x1f0c2fe83f1088e)) (q (w 0x1943e8803b128e 0x26a438a44918652 0x106c1728491010a 0x1f0c2fe83f1088e) (w 0x1f9c3e8803b128e 0x22e19480650116 0x10ec23783af1001 0x25e430883298ad2))))) (q (q (q (q (w 0x106401f89650116 0x13043a384470836 0xec3e885fd07e2 0xfc4194403b928e) (w 0xed421a408b8c22 0x31a194c6110a76 0x1744ee43b58bda 0x184419388f680bb)) (q (w 0x13be30089e08923 0xb4228ac4a70d4d 0xfd4277451783f6 0x1076442841c89df) (w 0xb44166821103c1 0xa2614487788a53 0x17340f085170c79 0x1fd41448261048e))) (q (q (w 0x1e3c168821102da 0x5b420e4247859a 0x1ec3794247848e 0xa2635987a50e82) (w 0x13dc25b83770785 0x8cc313864313a2 0x1f9c24d82d10c7e 0x1ec43fa83330512)) (q (w 0xe5c42742898ec2 0x126451289d11306 0x109a1e1c49b09ee 0xddc1e28395072e) (w 0x60c03284ae883b 0xdc41bd833f030a 0x270c36b841d0632 0x23b44c186430ef2)))) (q (q (q (w 0x153c0b687f50d06 0x1c54117822b0452 0xe219fc7610466 0x22143bc4039840a) (w 0xcec422819f083b 0x2cc03280730386 0x13ac20b82e50072 0xcfc24184a3091e)) (q (w 0x1f9c22c815907c2 0x8bc38a89470786 0xb4411482330456 0x1d8414487c30a9e) (w 0x1ec43fa8747048e 0x1f4401d87dd02da 0xa4c20e40398982 0x12941eb833e833f))) (q (q (w 0x3740e38a4f0906 0x1f0c379854f07ea 0x194019808700e6 0x1f9c22c876102da) (w 0x80401b80968387 0xf5c04e80b1015a 0x25e25384a512ee 0x240c3809913c9)) (q (w 0x48406e80e50de6 0x70c04b84eb0ce6 0x53c38a87e708b2 0x1f7426087d10296) (w 0xe601c81490076 0xe40b6819f0579 0xee1b982ec8073 0x140a04bc4c707f5)))))) (q (q (q (q (q (w 0x283a056c3cb0cd2 0x20020cfc5f70a26 0x28bc15341c389b6 0x199c2e241c78a26) (w 0x91e07c843a8403 0xa26368831d0029 0x11bc1d4838303b1 0xaf605d890e854f)) (q (w 0x76219fc2fb1561 0xf5440443a9894a 0xb221e1c5070a1a 0x21dc3bc86030fb2) (w 0x1c04239814b0466 0xf541e583e103b2 0xf0c24182970e92 0x21f2164c46502aa))) (q (q (w 0x218c2588779154e 0x55423282c90d52 0xf0e2c78a888593 0xb221ebc5f31069) (w 0x56409842c99366 0x40c07c80208263 0x12be30b8824883b 0x15a4086810713f1)) (q (w 0xf2c1ea81d8821b 0x141c28684c70983 0xbae2b082ea89d7 0xea2299c3050481) (w 0x1104275892f0a2a 0x446195811089d7 0x157630189410229 0x1dda2afc5f7119d)))) (q (q (q (w 0x70a2b6c76f0592 0x11fc31b41c389c2 0xea223fc8650bea 0x17f406f80c30f22) (w 0x7621d4c44107e2 0x10622bbc5fd13e6 0x15dc25280970176 0x1d240d2883f0042)) (q (w 0x184428984910bfa 0xea43b4898b0a9e 0xea62a383f10882 0x2fc21c84790be9) (w 0x3042fa40bf8176 0x106420d84730116 0x18442fe83f1017e 0x1844219408b8a26))) (q (q (w 0x3062c381f2817f 0x2fc0ec84339002 0x69441f80210116 0x262c2a785130e92) (w 0x17f42a3871d0ed2 0xc84153834688f3 0x2a1c06f4347931e 0xeec1ef8701029a)) (q (w 0x1dc42a5874912c2 0x11e417a80df068e 0x29bc20e414d8a8e 0x4a41da8480868f) (w 0x104c208880109b6 0x126c31d43b587e2 0x17f428c85830c4a 0x8408380bf076a))))) (q (q (q (q (w 0x1d242a381a5107e 0x262c28987690a9e 0x8a1dac14d0886 0xed43bc402384b2) (w 0x20fc01083170046 0x144c2fe8749034a 0x1da44c5854f0c22 0xfc438e814d0886)) (q (w 0xea43b740238a8e 0x28a440640238046 0x2bc520832e829b 0x43c30a843e815f) (w 0x9661ed898a834b 0xc5e3b680010ed5 0x1dba1d4c44d08b2 0x185450343b58b2a))) (q (q (w 0xf7c54587008823 0x11e6228841087bf 0x120635c80610659 0xf6c1b044919316) (w 0x171643b87788b17 0x1da42a78749046e 0xa9c241871d0b16 0x130211bc36104b2)) (q (w 0x175611b858b894a 0x17542f6c3830959 0x12440e887788beb 0x120c1dd85f506ce) (w 0x8c3b685d50ede 0xeec1ef41d1846e 0x7442ea876f0906 0x11cc53185c483a3)))) (q (q (q (w 0xa9c24184fd0982 0xf7e07f83fa846f 0x22c211bc2370769 0xfec3bc85d70bc6) (w 0x11c407f8451029a 0x1c741448341068a 0x21041c182a70906 0x4fa1a0c2a708a2)) (q (w 0x10dc0b2805f0132 0xa9c1b0844701fe 0x5242748341046e 0xe0c1e781d908ea) (w 0xd1624183bb09ee 0xe9c25480ff06dd 0x13a41a283e306ce 0xd161a08383054e))) (q (q (w 0x3fc0b289670151 0x130423a83410482 0x13fc15384fb09d6 0x8dc1a2876f09fa) (w 0x59629188028153 0x43b5858b0769 0x15b40e880a90eda 0xeac1d381648153)) (q (w 0x7462fb871a82cb 0x8de303845307bd 0x10d2054c5950151 0xa9e303844507e2) (w 0x18243bc8a1f0ec5 0x16240f943418c06 0xdbe35e8970868b 0x149a1d5c0a901bd))))))) (q (q (q (q (q (q (w 0x1004201802d805a 0xf7e0418a0a876b 0x2fa1f1c0dd0041 0xe7419b40bf8aa2) (w 0x11c625d83bd0c96 0x141a239c0731131 0x29c223ac50b0152 0x12cc1da44918656)) (q (w 0x11ec14443b587ce 0xd1c1238991018e 0x175c20b82ef0e3a 0xfc422184190bbe) (w 0x1ec1d581ce848f 0x73e3b484430646 0x20b21a3c0e312ad 0xff421080ff14ea))) (q (q (w 0x1acc01043ab888e 0x3741d582468887 0x1da40e780830042 0x10ec182833a839f) (w 0x106420b85d705ca 0x73c1d5811907e2 0x8e03284470046 0x1b3c296846f1001)) (q (w 0x2a3c02b802101ba 0x181c39c83470876 0xfc401187770bf2 0x2a9a011c0ff088e) (w 0x299c3bc87630962 0x52c11487108233 0x21a43b782cd0596 0x554256405b80b6)))) (q (q (q (w 0x48454b841908fa 0x179c2eb80dd018e 0x8453a8930839f 0x175c312805b039e) (w 0x2354380405b8562 0x1d8c011805a839f 0x10e421b8a670ef2 0x3fc22383f10232)) (q (w 0x299c48487788047 0x16c41a876e80b7 0x8e1f880230c2a 0xb7a02dc15508e9) (w 0xa9c55a87390176 0x46625381d88177 0xee19e803b0675 0x111451880bb0d9d))) (q (q (w 0x129408c40bb87e2 0x1ec19280628233 0x91e1ca88d080c7 0x3de08080f70dc9) (w 0x40619683af13b1 0x2852020c11f0081 0xcac2bf411f8bfe 0x184c08542a78c26)) (q (w 0xcb640085188217 0xd1e3e2891d0ed9 0xe42196c5fd0659 0x16340cf40098012) (w 0x154c2898801065a 0xe842358890872b 0xb2c327864d0426 0x189431e837f12fa))))) (q (q (q (q (w 0x4a406343ab90ee 0xb7405b83f501ba 0x228221dc2f705de 0xc7c22e84170912) (w 0x374071836488f7 0x129c05b447b88f6 0x18a40f0447d894a 0x11f43ab89030c7e)) (q (w 0x2aa4166822d0462 0x2a4c24186ff0296 0x11743ad826b082e 0xb7412b843a845b) (w 0x8b63d5822d05ee 0x18a21dc2f508f5 0x230a031c43b013e 0xc9403d845d05ea))) (q (q (w 0x1a3c3aa8063045a 0xd12031c0130ea6 0x274a04fc5fd05ea 0xbbc1d2422d82aa) (w 0x20c3cb89aa864b 0x1464103818701c6 0x144c2aa883b05ea 0xa2c0d9845d0bfa)) (q (w 0xd141478062868b 0x213a031c0fd07fa 0x190c108c21106ee 0x289c4c182d1059a) (w 0x268c24c884e868b 0x11ee2e688808877 0x18f40ce837f111d 0x18fc235862510ee)))) (q (q (q (w 0x25643fe83a10c4a 0x71e2a981c6833b 0x2362244c5d30735 0x8761008a63043a) (w 0x5aa254c5fd1459 0x2a94330416b8c1a 0x1c8a256c6230b92 0x7ec31e44eb812e)) (q (w 0xddc0ef44fb8596 0x24aa0efc06f118e 0x1e4a1bbc7fd0432 0x6aa27ec4a5094e) (w 0xee430980590442 0xb6a02cc53b0a7e 0x14940e3422189ae 0x8de26d8236838f))) (q (q (w 0x246216dc1571071 0xfdc1db43b98bfa 0x59626f8164876f 0xca2023c4e5008d) (w 0x18440864329864e 0x13fe2ba88b4821b 0x1792216c3070859 0x2a3c49145238bfa)) (q (w 0xba606b82e88a4f 0xd1229fc97f13d1 0xf6c100434592fe 0x1dfc2a487868adb) (w 0xffc0f486428aeb 0x5540ae41e985ca 0x216c47c80c901d6 0x3c40d0830505ca)))))) (q (q (q (q (q (w 0x161c004857882bb 0x100c4bf802c8013 0x15fe250802d8802 0x166c26a831f00b1) (w 0xbc4060405987b6 0x2a64199857e8b17 0x8d41f381cb0c4a 0x5416f86b88b1b)) (q (w 0x16564bb801f0036 0x144c000854700b2 0x1662c6801302ba 0x170429e821b137d) (w 0x166444387788b37 0x162c2eb85ff0b36 0x151c1f380590b0e 0x57428983db0002))) (q (q (w 0x166427c40598b1a 0x161c00484830f66 0x184c3ba859505e2 0x151c1f380590516) (w 0x57428983db0002 0x234a004c58d0026 0x1de202cc6670c62 0x15f40ba415d94be)) (q (w 0x1de406d867302aa 0x1e9439586f3110e 0x1634004805907ce 0x2a640e5857e8013) (w 0xae44ad44f98c4a 0x4c15c457f8c1e 0x1894539875c8b17 0xcc41c9802d11c2)))) (q (q (q (w 0x68433b85fb00f6 0x8d4250840105ca 0xccc2a383e70842 0x4231800907b6) (w 0xb654c802c8013 0x17a446c821b0a79 0xf542ca421b8c16 0x166402c82030796)) (q (w 0x79433386450a8e 0x197c141865a83cb 0x18c426481d70362 0xc0c0078015006a) (w 0x5ec2e383cb07aa 0x150c11d85890db2 0x199c2a381e303ca 0x4c26b857e82f7))) (q (q (w 0x4004817b0cce 0x4c12d41e387fa 0xaec32e41e58cce 0x5ec26b86670026) (w 0x8ee000800907fa 0x5ec141c0130575 0xcc6000800907fa 0x5f44c580d5108d)) (q (w 0x15d42a1840182da 0xff40bd81e503c6 0x1636000800909ae 0xd42d6800f13dd) (w 0x1634509851b0606 0xcc44ad85d70bc6 0x78c33380130a8e 0x5ec26b81e50a86))))) (q (q (q (q (w 0x1684004800107fa 0x554284423b8476 0x135c11d866707aa 0xe1c200851c8607) (w 0x15d411d85870606 0x78c26b81e50a86 0x42a383fd02f6 0xa2c3a4417b8012)) (q (w 0x78e2b8854f0e96 0x7963e1823509f1 0x5ec3b0829302b9 0x79449a80010a9e) (w 0x26004817b07ce 0x576313846b0c7d 0x79630684cf1555 0x8ee25284a70da9))) (q (q (w 0x6140be83810b35 0x13c428986110a76 0xc0e2ff855103e6 0x7ca198c5611579) (w 0x4bc43b438785fe 0xe641cb892a8803 0x85410c852e8733 0xd5c29c800a89f3)) (q (w 0x11442f585f3086e 0x11e627180fd08f2 0x2ea0dcc4cb0371 0x594285453989a2) (w 0x141c1c1850a82cb 0x101620289548ae3 0x19321c6c38d0165 0x10a401d447b88f6)))) (q (q (q (w 0x152c0c988048077 0x163622889da8853 0x15722cac9f110b1 0x196a2aec6630b32) (w 0x295226ec63109ba 0xb522d6c3f3094a 0x102420183e907d6 0x20a449d843a85ab)) (q (w 0xfa6255814f0976 0x113407c83f9057d 0x13dc1cb8210857f 0x190c0ae82cd144e) (w 0x260c0a789d105a2 0x84624d87650ee6 0x1dba1f5c3db14e5 0x20641f582118422))) (q (q (w 0x1ec22144038ed2 0x10263b587690106 0x16fa1bbc4b906ed 0x1534412443b8d4a) (w 0x110e29283331316 0x77c2c8883d0f51 0xfb42e5830d0a92 0x1b3423a44bb87de)) (q (w 0x8722dfc6670a2a 0x16432e84c10406 0x876333871d0b32 0x10263b584090e81) (w 0xafc20e82e10299 0x3c43b682f10646 0x118c3a4817b12ba 0x110c2a587a50812))))))))) (q (q (q (q (q (q (q (q (w 0x8743b8898b04b2 0xb243bb871d0a8e 0xea43338474829b 0x199c492417b8ede) (w 0x966011876a843b 0xcc217ec2fd082d 0x177420243318bee 0x10764e8876e880b)) (q (w 0x1882221c4b10592 0xf4c17945c19366 0xf7c19182890042 0x10e421b83fb07f2) (w 0x17742e042f38e3a 0x158422186070872 0x53c455432381fe 0xb241a0876e87a7))) (q (q (w 0x235a191c3230eda 0xc8c0e843418ace 0x746164876f098a 0x202c24043238c3e) (w 0x16242f4843a8887 0x16f4113869f0cae 0x24342a68a190962 0x47408b84430ee2)) (q (w 0x6cc3b4871d0bee 0x114c3b6845f0ed6 0x21f4331832303a2 0x1da40fe887c822f) (w 0x117c3b582c90ede 0x7f60e884530eda 0x7f43bc81171049 0xef427a41178c2e)))) (q (q (q (w 0x1de450f876c83fb 0x182430186070ec6 0x119c164876f022e 0x145c0d6411783a2) (w 0x89e2fe84f083a3 0xb2619384cd0ef5 0x10442b485dd070d 0x1c742688587020a)) (q (w 0x113404b82c903b2 0xc8e3b78613020a 0x1c0424183e10a09 0x1de40aa89c110ee) (w 0x82193c76b08b2 0x38c06e85f30216 0x1ff419f85770552 0x12c440484d50996))) (q (q (w 0x1dac22c8779064e 0x1db408b87770012 0x1daa191c76f0646 0xc9e1918779117a) (w 0xe1e1f4814f12d9 0x8c3b684b913a1 0x1de4191832707d3 0x1a54191c26b10a6)) (q (w 0x19820d1c5250346 0xc9e2f583e51196 0x164333879f03b1 0x236412a44118b32) (w 0x144c2fe809f03ea 0x2a6204fc55502c2 0x12dc33083b50c46 0xf9c24984270962))))) (q (q (q (q (w 0x1dbc193809f0ed6 0x166435c8411060a 0x1c74199855514ba 0x1db419186130ee6) (w 0x287428d409f8a26 0x4041d388d90b12 0x154435c8481034e 0x144c309837d00c2)) (q (w 0xc5c2fe83230e3a 0x9ac3bb809f03c6 0xc8c2cc81170346 0x188c45d876e813f) (w 0x138c32e86610cce 0x27c19186130b32 0xc8c160809f04b2 0x58614781ae813f))) (q (q (w 0x1e942d381a1030d 0x6862b1857905e2 0x73a0d1c56305e5 0x7c20e7c14902a6) (w 0xcbc0d285f302c2 0x586271859f0b42 0xcbc33085eb0349 0x1c0404c8161008e)) (q (w 0x124c0e78145019a 0x138c160861501fa 0x11e04f83330ef2 0x138c333844d00b5) (w 0x11e42b782f280b7 0x1dbc023876908a2 0x3f43bc84e300b6 0x18540d140478c2a)))) (q (q (q (w 0xe1c3a4405b81fa 0x11c3b2877302c3 0xff418b805b0ed2 0xa3c0b0405b851e) (w 0x1dbc02d84510ed2 0xc5c02387650ee6 0x1304566405b87fa 0x16c226809702aa)) (q (w 0xc5c023861501fa 0x12ac3b7404787fa 0xc5c02384b109a2 0x152c429404787fa) (w 0x9ac08b8777008e 0x1df2023c09f0ee2 0x11c3b5805b94ea 0x25c455483c482c3))) (q (q (w 0x6b435d86d303f6 0x24340ef89d70d56 0xacc0b087691316 0x24ac4e7864d097e) (w 0x1db43b2877311c6 0x1ddc3b580230c4a 0x27c02384e9022e 0x173c4ca84ba82c3)) (q (w 0x1d943b988070ff6 0x25c20d1c1170eee 0xea40aa85050776 0x1aac43b86bb0906) (w 0x77c0d184b1097a 0x1dcc3b4898b121a 0x1db408b87770eca 0x1644023876b0046)))))) (q (q (q (q (q (w 0x58402d809f0ee2 0x1daa02dc0470ed6 0x1dba0b0c04707d2 0xd1202dc16100b6) (w 0x100c27b8a23077a 0x1db43b2849b029e 0x1de4023876b0046 0x91c1ad41a380b6)) (q (w 0x126c1a284f6839f 0x68e0d1876e83c7 0x1c020f8c45904d1 0x14140ac82d1014e) (w 0xb9419b833b0776 0x12c40d1845903e2 0x8c3b6830d0906 0x1ddc2a480470ed6))) (q (q (w 0x29e04f8771022e 0xeec19b82e508b5 0x45c3bb85490a0a 0xc3405381490752) (w 0x1dac24180230eda 0x152425881a3008e 0x45c3bb809f0ee2 0x16c0bd8778814f)) (q (w 0x152425881a309d2 0x27c3b881170eee 0x26843b6417b8292 0x14ba0f8c305121a) (w 0x25aa0fdc20f0426 0x16144b88917072e 0x260c51383a30dda 0x130c2a4853f0d7a)))) (q (q (q (w 0x1d943b983a30dbe 0x1ddc513898309d2 0x7ec1674255822e 0x152412a81fb89f2) (w 0x1dc40bd81170eee 0x12c419981f1014e 0x16c3bc860f0346 0x29e04f80470ed6)) (q (w 0x5ee4c18a270a51 0x120c0bd81490b7d 0x1da422a826b0ee6 0x16c3bc81a3014e) (w 0x1da43be80470ed6 0x11c3b581a3014e 0x5ee2048768814f 0x15da0dbc60f036d))) (q (q (w 0x16c3bc84c909a6 0x11c3b581a308b2 0xb3415481b683e3 0x1fec40385cf01d6) (w 0x5ec0a68149061a 0x27c3b881f10b7e 0x1164053805b0ef2 0x1dac011876d0346)) (q (w 0x2a41a44023808e 0x1c0202dca6f05ee 0x103c24f81591382 0x16c1a489450042) (w 0x243407883df0e92 0xfd404f871d060a 0x130422c83f10eda 0x11c3b5802307e6))))) (q (q (q (q (w 0x1c741ef87408043 0x11c3b5802307ea 0x484206850480b7 0x11644e0870102b2) (w 0x27040ae85ba814f 0xcf419d839706e6 0x1fec25880a700ca 0x1e9c2a5805b0ed2)) (q (w 0x27c3b887650ee6 0x1ddc1f8876d07ca 0xfcc26084e9022e 0x84023876b0046) (w 0x3ac4a6817a8043 0xf9404f87710042 0x1dac01183f10eda 0x6244944021808e))) (q (q (w 0x1de4258800b06ae 0x253407581610ff6 0x27c3b88549061a 0x1db41f285f30bd6) (w 0x11c3b5802307e2 0x45c3bb80210ede 0x27e010841c80b7 0x27c25c84030ef1)) (q (w 0x1dac01183f10eda 0x16c010876f008e 0x8e46c83568043 0x78a023c2af0cf1) (w 0x8241c7405b829e 0x13dc1cb81e2813f 0x11642df40a782ba 0x113423a40a98422)))) (q (q (q (w 0x1dac004876d099e 0x199c08b87770152 0x2a610881550422 0x1d8a078c1550421) (w 0x2a43bc8021152a 0x24c1f18120829b 0x274c28281d90276 0x26410884590232)) (q (w 0x208c3b54119813a 0x15ec04284e70232 0x5340a5870107c2 0x2a43bc82110c4a) (w 0x45c010829901e2 0xd8c4e5827a8043 0x2a615881930a96 0x482078c60b0951))) (q (q (w 0x75208bc15501fe 0x134c49641198766 0x132426989c6829b 0xac40c9847a82c3) (w 0x144c2a8811e82f7 0x68e24488ac823f 0x75609080850531 0x820ecc4df12dd)) (q (w 0x129c17e41f18516 0x84608184908413 0x95625c81cb0635 0x27b212cc599038d) (w 0x8540cc426986f6 0x666122841f04f2 0xa2e30684d907f5 0x394167c4a71085))))))) (q (q (q (q (q (q (w 0x297c3e242f388c6 0x1f7400487d085ef 0x271c004835885fb 0xc6e2638a56862f) (w 0x1f22167c455059d 0x99a191c7d50012 0xd160d6832783fe 0x1e021acc4650f09)) (q (w 0x246c3c7435b94be 0x1e1408a858f0cc6 0x1e0c14f85530a26 0x4542748618822b) (w 0x1742484115853e 0x13bc1ca405d8656 0x1be404581351002 0xfc402e83290e42))) (q (q (w 0x18142898553052e 0x174152888a80bb 0x21f202ec5530a26 0x45402e878114be) (w 0x962045c35900bb 0x144c50841158c8a 0x22c08a878f0aa6 0x22c22987828117)) (q (w 0x7a4477405d80ba 0x176148805c8117 0x1f1a08ac1891199 0xbfc00a413594be) (w 0xbfe2e6863c854b 0x134408784eb0a09 0x16642f48aa28653 0x24f4379416382c6)))) (q (q (q (w 0x8443987dc8657 0x16ac28d4359852a 0xa7c130816d06e7 0x174122835908a6) (w 0x71c2a985130bee 0xdee14b876086b3 0xd641c3c2950041 0x78e0ae81e286b3)) (q (w 0xd643e880391075 0x71c1b9829e871f 0x17e401c85130aa6 0x1f4420983590fa2) (w 0xd419541c786b2 0xdc41b4818c806b 0x1814117884f0ab2 0x1743fa826b011e))) (q (q (w 0x289415782ab05a2 0xe3c3e1842d059a 0xd4090418d80ba 0x54438a81530ab2) (w 0x117c302818d01d6 0xf940a783590fa2 0x10641f983f50bde 0x1b3c3ee837b08be)) (q (w 0x1f442fc81c70fce 0x186414f403586b2 0xd422b84e9031b 0x190a01ac3590fa2) (w 0x160c32941c78936 0xe428985530a36 0xd41ac87d10bf2 0xfc42228414806b))))) (q (q (q (q (w 0xd40cf429f8bf2 0xb3201ac3590072 0xa4c010419f8556 0x124c04586888527) (w 0x17415880348117 0xce62d183388657 0x186419582a902c5 0x6d612281b482c7)) (q (w 0x1d5c0b182950042 0x6320b1c05d052e 0x26020b1c16308ca 0x54c239418d81fe) (w 0xd662d980b28657 0x4ca1b4c2b10369 0x157401a41238246 0x58c02e82a90562))) (q (q (w 0x257c0b1405d8ab2 0x96401a405d80ba 0xb0c0a1403580ba 0x1ba44ba405d8136) (w 0x239a099c3d1078e 0x18f20a1c01b002a 0xec420240d381a6 0x58e26785d912aa)) (q (w 0x2a5443b812f04c5 0xaac0234259848a 0xb0e3038912808f 0xf9c14a88870041) (w 0xdee52f802086e7 0x14d205dc1c30175 0x1e8451541c38602 0x18fc47485cb0196)))) (q (q (q (w 0x126c1c7c2450f36 0xb61f3802c872b 0x20da1cbc4e50f15 0x134c23e43a989ca) (w 0x141a1d8c50b0a1a 0xf2c23e80b70992 0x6321d8c5150762 0x6321dac31d08a2)) (q (w 0x7444ef418d863a 0x268c28b89d683a3 0xc6218ec37f0296 0xc744cb814b0a2e) (w 0x18f4092887706fe 0x199c37f87610c4a 0x1d34282850707c2 0x11f41fe88210eb6))) (q (q (w 0x821e2c75702aa 0xf9418c881b01a6 0xf463128a470ba6 0x1abc44886a30335) (w 0xdc43ad874d091e 0xf461e881ac8337 0x1d6c1e8819b10ed 0xab415982b106e2)) (q (w 0x6820cdc92b0ffa 0x66c3a882f300c6 0x1d8405b87fd0352 0xf1425884d70996) (w 0x1d5c23e83fd1042 0x105c072852280c7 0x66e2a3845d05de 0x68622e82f50a45)))))) (q (q (q (q (q (w 0x20d2179c55b0ad9 0x111c1f884190bae 0x203c43b8760878b 0x111c1f883c50906) (w 0xc0437043c58f56 0xdd6271837487a3 0xf8e33185f70e3d 0x90c34085790145)) (q (w 0xaa4133826302da 0x1d2c0878a1b059a 0x181c1ae803511d2 0x17e41f88a970192) (w 0x1d4a087c14f088a 0xf8c3b0810f117a 0xa541bd410f870e 0x120c34442958ea6))) (q (q (w 0xf8e25b81fc86f7 0x1d2a1f4c49b0d11 0x21bc33a829100fe 0x1d643ad874d09e6) (w 0x126c06580d1006a 0xdc40648a9707ca 0x1d541f4845f0bf2 0xa5408784af029e)) (q (w 0x9bc1f4884a80ff 0x136c05b410f8192 0x1eac5558103151e 0x2da137c75307e2) (w 0x6362298237031a 0xa2c05b84df1565 0x1b8408189350ec2 0x1a2401080e101b6)))) (q (q (q (w 0x181c229826f0926 0x32403f810f0eaa 0x43e0a9830e8207 0x1b8408780cd0dfd) (w 0x2dc41984e11566 0x124c01a823701fe 0x114c3a8807f0206 0x43e03f818d0ea6)) (q (w 0x2be1b384d9015d 0x63623784e1016d 0x1ce455a810707a1 0x1b3c296807f031a) (w 0x1d2a083c103021e 0x94c010410f954e 0x1fc2748006831b 0xb3427281a8800f))) (q (q (w 0xfcc05b814f0522 0x17e4003845f0832 0xa32003c10300fe 0x841cb8761143e) (w 0x1fc003875314be 0x34a003c1070eaa 0x10ac32b41038ba6 0x2444301859f0cc6)) (q (w 0x113c32d425389e6 0x9be30186310cc6 0x2dc13789030ec1 0x126c0a7875504a6) (w 0x1e03f8107000e 0x82203fc5fd0865 0x1372083c45901c6 0x7e43d142098582))))) (q (q (q (q (w 0x94e28b82d10c7a 0x82072c0e50041 0x974074426f8bfe 0x36e06d802081d3) (w 0x82070c0e10041 0x944010428d8c02 0x5f60be802084a3 0x820c1c1830041)) (q (w 0x97414c4185830a 0x61e12e8186852b 0x8214cc25d0545 0x240401042a39036) (w 0xa7614e8020861f 0x821cbc8450041 0x29401043d18816 0xd0e1a18020814b))) (q (q (w 0x821d6c3ad0041 0x9741a343e989de 0xfee2d68020868f 0x752181c3030041) (w 0x47c01041d584ba 0x47e12e81a08043 0x2ba0d0c3d90165 0xe8409e40af889a)) (q (w 0x4f6312864d0ffa 0xbe06b802f04cd 0x976135808f0729 0x21021cac60d1391) (w 0x38c485440389c6 0x299449d89de880b 0x10f2204c14f0d92 0x129c252801f057a)))) (q (q (q (w 0x21dc4bb42bd81be 0x85c00a82df133a 0x129c15e80c30036 0xfc406f8483094a) (w 0x1ff424780188187 0x21da00cc87712b2 0x5a200cc0190946 0x59206fc61507ae)) (q (w 0x5bc3354165899e 0x161c2b1851882d3 0xdfc2c2421785e2 0xf5e31f863d057b) (w 0xbaa205c2910f05 0x11943ee82eb8bee 0x64c1c382451102 0xd43ea82910f06))) (q (q (w 0x1f6c14b87db0eaa 0x103e2498642881b 0xd1a208c0470f7d 0x1f7433185610a6e) (w 0x10343e989091092 0x1f6c20582450fb6 0x1ad21a3c7db070e 0x102e31f879b0c52)) (q (w 0x9ec026824d01e5 0x64c2a586c51102 0xac435684ff10a2 0x76c15e8932809b) (w 0x11742b1834e849b 0xbd4359801307be 0x13cc25b81e2857b 0x17b20f1c7550eae)))))))) (q (q (q (q (q (q (q (w 0xfcc00982bd0266 0x158c08f440d8d66 0xe9c0a1411f881a 0x15ac418834b070a) (w 0x17bc22e82f50bfa 0x1acc00983df07e6 0x50a08fc11f057a 0x47c1e883830792)) (q (w 0x47e35983f3057a 0x21ac15ec0c90d11 0x47c18783b90906 0x50a08fc2f508ba) (w 0x23ca0a1c3f507e6 0xa1a17ac4dd0b56 0x60c28e405f80be 0xae432c41838b12))) (q (q (w 0x53c3a681e2850f 0x13a424d81e38eae 0xc3e08f85428573 0x26620e8c1d10599) (w 0x151c2a186130a26 0x3f40aa80c500c6 0x6a42c782a90906 0x191449587fd10ee)) (q (w 0xff441087570842 0x199c0aa83b08707 0x1d5c41083830ec2 0x3921c1c3fd13a2) (w 0x13441e28053052a 0x110430b815515b2 0x21dc5398760870b 0x5641e686510906)))) (q (q (q (w 0xee633388ae874f 0x21dc251848f0f99 0x8c415483b90ec2 0x1d6c0a58aa9059a) (w 0xe9c37f83930e9a 0xf941318342874f 0x123c36481cb0ba6 0x72e312863f03a2)) (q (w 0x72a031c19b00c5 0xdc416782ef0192 0x1d343ad822d016e 0xe143aa83a708fa) (w 0x18c05b419b87b6 0x11f4274814913a6 0xf6c1c28755074e 0xc7437f40638336))) (q (q (w 0x14140d6812507c2 0xe0c258863f02aa 0x1d343ad862500c6 0xe9c23e83850eaa) (w 0x324129874e80c7 0xa403384170686 0xcdc19e81fb05ca 0x1643ac830f061a)) (q (w 0xf8405b81430dfe 0x1d343ad83bb07aa 0xec40a483a708fa 0x1d5403187610cce) (w 0x135c2814029870a 0xe9c23e87510052 0xa603187610cce 0x1d8401484d70439))))) (q (q (q (q (w 0x11641d3847d00c6 0x1d5c21082b88053 0x17f454b40638052 0xcec172853480cf) (w 0x48418285d700ca 0x21dc53387608337 0x1d5401487570936 0x115c51e402980c6)) (q (w 0x29d4014875f0cd2 0x1d8422b82ea80c7 0x18e03180290ebe 0x1d5c01480070ebd) (w 0x1824087406380c6 0x12c42fc85610c42 0x1c3ab845700c6 0x72e3b080290ebe))) (q (q (w 0x72a0c8c6910321 0x1c3ab806309ae 0x1d5c33480290ebe 0xa6014875f000e) (w 0x28a031c291021d 0x31428281090266 0x90426880df106a 0x1854082809702aa)) (q (w 0x11343fe82a90352 0x1d4c38c80090eaa 0x37e3af86450052 0x189406f88bb0ead) (w 0x1d4a06fc0290ea6 0x37a087c0290956 0x140a031c52500c6 0x133c1ea80df889a)))) (q (q (q (w 0x2bc3a280b68267 0x149452b860d089a 0x199c057c133099e 0x43c3ab80630ec2) (w 0xa452f87528267 0x241b9875e8397 0x1d420e8c0290ea6 0x180c33284610ff6)) (q (w 0x1d541f380090ebe 0x1d8408787570266 0x18e014875300c6 0x1d4c00484d10ea9) (w 0x1e7c05b410f8052 0x15442cc80590cce 0x1d4c0048755017e 0x2de01a875f0052))) (q (q (w 0x4340a283290141 0x167408282a702aa 0x1ff408782a90352 0x19142a885130e32) (w 0x1d5422680bf0c22 0x1d7c01487530012 0x2860318759006a 0x1d4c05084ab0ead)) (q (w 0x27443ab40a18052 0x1d640508761016e 0x6a44ac406380c6 0x163c2cc80a18ec2) (w 0x4ce04581f0821f 0x43e0148753021e 0x4ce01481330ea5 0x231c31d89b70ec1)))))) (q (q (q (q (q (w 0x7ee2c183028353 0x26fc10f808b0352 0x12c4087853d0266 0x124c308851300c6) (w 0x1d82087c0290ea6 0x128446341338b32 0x1d4c2c180b70ec2 0x2de08787570052)) (q (w 0xe042cd844d0211 0x146428d803f134e 0xa403184b1016e 0x29e429d810f0eae) (w 0x9ba01fc6110a26 0xa43a9803f14be 0x163c32280a0807f 0x4cc0e581f1007e))) (q (q (w 0xcba01fc551007e 0x181c22582c3076e 0xa449a87528143 0x2624107862a816f) (w 0xd3c43c82888213 0x177428f80330696 0x158c17c83f70bde 0x25ec17040338e32)) (q (w 0x12c438c83f90066 0x2dc3b0880f00c6 0x5740f6403388a2 0x16a087c74d0eb6) (w 0x18c3a6810f06aa 0x22da02dc0b70842 0x1d4c02d83bd0926 0xce01987510052)))) (q (q (q (w 0x1d8401980af0ead 0x199c01f8759016e 0x2dc3b080330eae 0x1d5c24981e28067) (w 0x1d4c01987550012 0x7443aa403f8052 0xfc3af80070eae 0xdcc3aa40078066)) (q (w 0xce01487530662 0xfe01a83670141 0x120c01481670ea5 0x614170405b800e) (w 0x17bc02985830a42 0x203c0aa864305ca 0x1d8426782bf11de 0x16c064844d10ee))) (q (q (w 0x120c38c8a5f04de 0x1d7c0048755000e 0xce01487530066 0x12e44e804b083d) (w 0xa40198361000d 0xa64ef8a64800f 0xce20385d31239 0x165413983ef1299)) (q (w 0xdba029c26b011e 0xe7a02dc6cb0b76 0x18e1cc8591097e 0x215a050c8ff0c7d) (w 0x1a0a057c98307fe 0x2de4c186890c3a 0xeaa087c5510401 0xabc05b41338562))))) (q (q (q (q (w 0x2de122879b113a 0x1e143c080090f05 0x541528a0282cf 0x1060c280408353) (w 0xca0bec17d000d 0x7c43c1403381aa 0x7460a988368397 0x1ee20f1c9490f75)) (q (w 0x83e3e381ed823e 0x210ec11f0f9d 0x1a139c7f912f2 0x15340e9407980f2) (w 0x28605088e883a7 0x28d2144c11f0efd 0x4f2153c4e109b6 0x1c9a15cc48b093a))) (q (q (w 0x2438442c38602 0xb72167c70b0e26 0x185411242dd8026 0xbae2b78006844b) (w 0x93e30680ff049d 0x8220b0c4cf02c1 0x134415342098c1e 0xbbe23183ea854f)) (q (w 0x194203fc35d00fd 0x18341ba415782ae 0xa1e307828685f3 0xbd2187c5730631) (w 0x15cc47242f58c62 0x58e30681628633 0x492084c2130211 0xc4c03141258c4a)))) (q (q (q (w 0x84e0b8887080c7 0x1a14bc297000d 0x1594003417982f2 0xca62ab8006863b) (w 0x1a11fc23f000d 0x2240034085810a 0x20604080068113 0x1a03ac075000d)) (q (w 0x5fc003428f851e 0xa4e149800682ff 0x6aa003c1d7000d 0x6cc0d741ab8366) (w 0x61e0d98186835f 0x1320d9c1b30529 0x22f415341d78496 0x28d445e86f2852b))) (q (q (w 0xb8416f8241049e 0xcbe1b2836b06be 0x1b9219bc8c70de5 0x5a40d64343865e) (w 0x15442b1815a82d3 0x138c1ca434b8686 0xd5648486f2869f 0xb7c46d80eb069e)) (q (w 0x90437e434f8326 0xd0c16f834f06bb 0x154437d834b0df2 0xb741a1829d063a) (w 0x69414a86e48687 0x1bcc199835f02b6 0x56e17082df049e 0xcbc372834f0539))))))) (q (q (q (q (w 0x90451a815b0df2 0xd7c16f82dd0a4a 0x6920adc36506d6 0x163c11181ab039a) (w 0x18442a0853b0de6 0xb8416f82e30d72 0x112423641cd8686 0x88c45e8a348447)) (q (w 0xdac16e82df0686 0x47c372835f06ca 0x14642c181c8852b 0x2a440c9826f04f2) (w 0x10fc0d280eb0df2 0xa54379860d09c6 0x1b941118a350926 0x1bec0ad86e3023e))) (q (q (w 0xb7c16e82e3039a 0xd941b5835f05c2 0x5f428f415b8686 0xb7452f81a584de) (w 0x160c0e341cd85c6 0xb8c0e686e5065a 0xd741a1836b06ca 0x61a0adc2df02b6)) (q (w 0x71e28f8519040e 0x73618e85fd0a3d 0x1a12103c2ff04c1 0x74c2e4899f096e) (w 0x225418689730326 0x99a0e9c2450a92 0xa1a111c6831146 0x16a42c4863d0c46)))) (q (q (q (w 0x5b429085830b6a 0x17f414781c70446 0x4c17082e305ba 0x160c103422386aa) (w 0xc740e6851902da 0x73617182dd0bfa 0x9e637a801302b5 0xa1e2a7811f0dc5)) (q (w 0xb4c11181d30df1 0x71c2a886fb0dba 0x1b8c17182dd0bfa 0x74e13c81cd023e) (w 0x98c31681710491 0x116420d80c904ce 0xb8418681d30dfa 0x71c2a880130df6))) (q (q (w 0xb4c08f85fd0dc6 0xa1c17182dd0dba 0x6aa0e6c279039a 0xe241d641d3843e) (w 0xb841af836b0836 0x73414680e50026 0xc740d241cd85ba 0xcda111c2e305ba)) (q (w 0x146437d85830d72 0x424985470a96 0x56c18b86f50dfa 0xdac1b2822304de) (w 0xb7400982df06be 0x56e0e686e505c6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,144294180267714720978730915843553859092484),(2,67),(3,8560081975006121230376),(4,123703179010133),(5,1148518522240155798),(6,1805979735667294212),(9,163),(10,119860593524869),(11,15101190279),(12,38387305946431646671061054),(13,119860593524871),(14,5704810549),(15,119860593524883),(16,15503564852),(17,77077802650511429902631074),(18,468396903785209861),(20,1819524075560378412),(22,36875632104527553310081096),(23,5704687621),(24,7674638256168252850309),(25,50583239688245),(26,2040039),(28,139649050722388),(29,2109578594771852717361470510252036),(31,1121520016971981000),(32,8006769714890166804532),(34,13221142581),(35,1751958533391704108),(37,34088551882759),(38,172883549220882921580418963362592489570345),(39,136349576364152),(40,31435871731112846626840617),(41,17614360247762943494430723688135712772),(44,140203236532443),(45,144297005485757288962770558487691243569168),(46,9408839372927153684625),(47,9076694405056833142919),(48,17114652807),(49,69825901289551),(51,972894631594926228),(55,468425493705203782),(56,1819512527802261548),(58,79723788034088),(59,14647097636781151133702),(60,9195020328),(63,127008224485581),(64,9195003944),(66,9731907624),(68,13490004008),(69,127549859078197),(71,1491011),(75,9076811514592278274198),(79,15905955972),(80,73752444949314399721938997),(81,1035941177416278183),(82,120960709206068),(83,436901396831813664),(84,549710667369640007405794680873),(85,6493974569610130817159),(86,9187491980684071469263),(87,46733875175477),(91,3911124105032269889574),(93,9187469458837174001826),(94,5704704053),(95,15503909071),(96,134155922415812),(97,123709488275657),(98,68010194893606654997430422),(102,53332488560657),(105,67073766473773),(109,10000425012),(111,9445746397716005183696),(112,10000310324),(114,14295408692),(115,1108005919353659542),(116,954845044417790005),(120,9408965504506602864818),(123,954863736451006548),(128,631424986976031819071848169606),(129,67075779764269),(131,123709353992325),(132,572014334193311791),(133,1040435979809603719),(134,8523395679932774629508),(135,1148544913673683120),(136,8523368657785120546951),(138,604184865207614341302788104200),(139,1013428677843779720),(140,126457260597391),(141,17614238560735380225243086713983975468),(143,1745097),(145,85218325430284),(146,1040431),(152,1153045214430691473),(153,69825834008631),(154,123159530176565),(158,314468810054886610900305330238),(161,117112150016204),(163,2751725585),(166,9445881507353825239200),(168,6509895697),(171,1013430876934627473),(173,657599221734514740),(174,778331),(175,1117016417612955768),(176,1148541615004549206),(177,633902378175055681099770028232),(178,77380661308242536896782496),(179,7896161326732369723446),(180,4685941398223551012872),(181,1148541614467752086),(186,8302021209458690121872),(187,1315111018065862660),(188,95118829854760),(189,572017632728244265),(190,11073388584),(191,11074052136),(192,4990042282019735149658621567631494),(193,127556503576628),(194,11074052148),(195,774709854475821097),(197,6241632277),(198,12013690932),(200,215421516399323801473733951494),(203,468430989786751023),(204,17614360195764928077464281604348329988),(205,41044295902712265871849412552695808073),(206,572015433637969982),(207,3959873568),(208,7563957791725995524232),(209,391853303446970375),(210,1044959371517657128),(212,1044954974143152261),(213,819750800901324841),(214,1040492),(215,1035923583015108649),(216,1035927981531652230),(217,136351656091689),(218,34088551882793),(219,5172564151739347282571593406758982),(220,9445746396066469290144),(225,9002984003701568602245),(227,73753035303663857673084969),(228,7248511027),(229,117653515976756),(230,959346993972412537),(231,8275485593014081778220100504617026),(232,999912929481638033),(233,860287595594170409),(234,614083548195143307569361199157),(235,172883549220882921580418949849594584203305),(236,9408956492909435781240),(238,10134519862),(239,572014332448677958),(240,38085074311363111413989420),(241,64987142393719795766599721),(242,9408852906269715611783),(244,1044881847425081365),(245,51133398310982),(246,123159597285448),(247,140202833838225),(248,1499188),(249,134156258173124),(250,102266259734690),(253,71939609631222970039771188),(254,436900846203641888),(256,9408884439714115485872),(257,1153052362061512877),(259,7248191524),(260,140754602909879),(263,123151745450056),(264,1040450275608510599),(265,2150150837085366486082543937691666),(267,134155586871497),(269,631425288912419899384035377314),(270,136352931709012),(272,140202699489376),(274,7932924208294592167999),(275,129757875970212),(278,1013430327178862800),(282,745557),(283,16711901399),(284,936860884424458385),(285,8302030245798761529416),(287,11879456808),(288,15101255878),(291,468430991934496847),(294,24428388411),(295,140202162667718),(296,12550823988),(297,3557138464),(298,2576128493783278118354723858382920),(300,8523276341),(301,9445881510652762488994),(302,436896996302168104),(306,4685941425714160394281),(308,490931946432856068),(311,2007092),(312,1153045214564786336),(313,76775940166527386445865045),(315,1153061709118496958),(316,80273342496854),(318,212945636320753039272520499204),(319,3959857188),(321,17114325164),(322,34088820334630),(324,117110202761270),(325,1148538315999994006),(326,16443416628),(327,1499176),(329,426024),(331,2039848),(332,1548341),(333,139654687866934),(334,118211795779636),(335,1121517267924459716),(337,990910679573217332),(338,119860593467525),(339,122609976574048),(346,7933005263191206428817),(347,105015642783906),(348,314468810054900121699791421502),(349,140200551743650),(350,9999974453),(351,140202833797267),(353,972894628507451525),(354,73752777022235678772707524),(355,6510256181),(356,1040455223410811063),(359,9150598488138068394000),(362,32039928803546089866297350),(363,8523620407),(364,140203236450505),(365,1013423728363749521),(366,108311694327940),(368,950348591616016516),(369,124804368744580),(372,382851053202612229),(373,15638011944),(374,1459212463857246212),(375,17114603721),(377,1148544913673625776),(378,1148553160816287934),(379,117661971955765),(380,1153061706769203362),(382,9371959417022582866041),(385,71939794170722952454520884),(391,490934144717930540),(394,8302025743299115614368),(396,4021795574921199894572),(397,9445746396616426447049),(398,1908776),(401,8486515701484524347494),(402,8560262144832491298952),(403,59926940852244),(404,15638257704),(405,114358941220999),(408,16711950551),(410,200117290836012),(412,9445881510652964102334),(415,1013428677710028948),(416,1153058410315055305),(418,69822545502228),(419,14362280022),(425,1148555359436914878),(427,1148555359906676919),(428,77682302390743850795761800),(429,116560446799925),(433,4685941425713019543593),(436,69822679785513),(438,123151745204276),(443,69825498636335),(444,59379735519302),(445,14831493140),(446,17114652838),(451,2039860),(454,66800826302577616448790664),(455,3394592759017713868840),(459,66498890031600237200572468),(461,391858252457369607),(465,1842030525603495980),(466,8560262140434176311432),(468,9408771827179080302737),(469,69825834008638),(474,14430101705),(476,140202833731774),(479,67625804152854),(481,1153061707440439407),(489,794704),(491,24428625964),(494,1013431976714641553),(495,950370033166598281),(497,436896997912944672),(500,972894630654926900),(509,123709756710964),(512,8523096085),(513,140202229817542),(514,120960776315013),(516,314468810091780094649677922345),(517,262471095577931831835665670148),(519,7248552021),(520,32038858757263131979063300),(527,34088551882774),(529,544994385696464934),(530,1153061709118447799),(532,4464575975085928947734),(535,9445746397715198877729),(536,8302025743298780012704),(539,999917878962077846),(564,122060220833975),(568,38387896246746154290192452),(571,1941596),(575,76775866442615785679896731),(576,1148544912935469256),(578,32038969428721474560229382),(588,53331481927712),(598,631423777164660360175984369734),(602,122408425186410819356295234),(622,1153061708849963198),(636,468430990793498671),(637,8187789357),(638,9150598491986426708088),(639,4095636594410358423596),(640,262463237744567271133242507268),(648,36876259347866505580003372),(650,9445746394417000456352),(651,7315234848),(654,129757942939812),(659,4990042280206309504225031604060308),(664,1153045214430568608),(665,15101255751),(668,9187491979584224272546),(674,3837386691974174941191),(687,17114800344),(692,69823657410009289765077124),(696,9445746397715736666272),(698,8486403093895547002934),(700,13758963876),(702,1013420427144495249),(703,9445881505702342918306),(704,9408956494009484279928),(709,140200551833772),(710,1040453574143320214),(715,1648386740299874350),(722,29140413947945),(723,76775349870719781553152165),(731,9999671349),(737,7248191508),(749,4538394495273078022217),(752,1130525566757953671),(765,8560302678878136598664),(780,17249017952),(790,29140078370836),(794,74357940935341591244529842),(800,17614360195764021198591594200123359236),(809,1810540),(810,68010194893611054185111712),(814,1153061708313116862),(823,1751936540138848260),(824,1769950938648330244),(825,139648111247486),(826,1787965337157812228),(828,1751958533056086060),(829,1823994134176776196),(831,1842008532686258180),(833,6174449700),(836,6174449684),(843,262471398990104467996261335084),(845,633902377325937933076073472041),(846,119311306784854),(848,9150598490336890814584),(854,1783483730447679532),(856,1819512527466643500),(860,17114652870),(863,3318085),(865,572013781216305193),(866,3837386676580274069545),(867,3837251556495415623697),(868,14942340130748496445506),(869,14610298737421724516418),(882,954843394345042004),(888,16322454144871829971550214),(894,1008886589873487968),(898,6510256196),(907,114905475432480),(916,127008023060627),(918,69827176308815),(920,1040449725517078711),(922,1153045214564909201),(935,262463237560086321246666539012),(947,32038969428718725177180166),(954,1108012517094449353),(969,1117012568181407864),(973,50581092057133),(975,1153052362061652173),(978,15101141125),(983,1116972980930379896),(989,1035937873579024425),(1009,136904230830134),(1013,9150242665829321703544),(1017,1148538315932745878),(1019,140202833797265),(1021,463922444504809545),(1022,8523595838),(1023,4464575966839121977352),(1024,119861063303365),(1027,463922444504735766),(1030,9408839395470833500310),(1031,140202229817554),(1034,119305065365576),(1035,119305065463880),(1045,119303454752840),(1047,119303454769224),(1050,135255031472338),(1063,262470492037476332793191841836),(1066,8560262140434176327816),(1067,3959857172),(1071,279253417023840293),(1075,1040445326731427912),(1078,29140078297108),(1081,5839167541),(1082,33249297426088228964261943),(1083,1040476),(1085,136903425425460),(1087,136903425425462),(1088,69822679760934),(1089,954842291477291049),(1090,3691421732),(1092,50583239565332),(1093,1044959372659425413),(1094,572010484829143110),(1097,887266306565939270),(1098,468430991934283783),(1099,1008923424519667808),(1101,4685936918815998140457),(1102,34088551882790),(1103,4058752127206357917734),(1106,3837233538248413872133),(1107,1013406682913554568),(1108,105007051849766),(1116,76774980719648480066453646),(1118,8523620437),(1119,1004372540053184550),(1120,14942159966418610831366),(1124,69822679785510),(1132,1148555905367113890),(1133,30240126844950),(1134,114905475416096),(1135,3837386689776091471910),(1136,67075914219597),(1140,3691421716),(1141,973052910991602402545413726274),(1143,6174711876),(1144,69825297104947),(1146,1148553160883396798),(1149,62871780490838325389951121),(1150,9371900798748634554406),(1154,4058752127208774099017),(1155,794672),(1156,1040481),(1162,144297005627674726300701199195155183345670),(1166,5704687666),(1167,51130847756321),(1168,314470321470415540720478142508),(1171,4058752127206894788649),(1174,9445746397715736682656),(1177,884795),(1178,1040469),(1181,3020234784),(1182,9076843046387410083975),(1183,1564704),(1189,62870636617056572025143429),(1190,463918595878494230),(1191,4058752127208035786790),(1193,51130982113313),(1196,8523726910),(1197,77380661402821425928437922),(1201,4058752127208773836841),(1205,311992929976338370547801489474),(1206,69825498669088),(1208,97926828689898649003040838),(1209,3837386691973973729321),(1212,9371981927318366920809),(1214,107),(1215,876636),(1217,753723),(1218,9408965508355497582782),(1219,1117010915222388856),(1222,468426593351049284),(1225,887266307572621385),(1229,8523218991),(1231,47832447107091),(1233,8523309088),(1234,1004420926618452022),(1238,6174416941),(1239,3837138962656239099909),(1240,1747425245675167748),(1244,73752740119740881854677140),(1245,32039965665507936691077124),(1248,335889),(1249,1819512527466668073),(1251,981902380337037398),(1254,1040455223477985427),(1256,794718),(1257,8302021240249244057760),(1263,1819524075560099884),(1265,9408884439714182652111),(1272,56628540227631),(1274,468430992672694351),(1275,972894631259168916),(1278,1076486768202145926),(1280,507921),(1281,127557107744932),(1282,1044959372659204229),(1286,4990042280206309504225034221305990),(1291,139652204601428),(1293,9076770979996407218326),(1295,69825498636343),(1296,572013783632502857),(1298,53332421566496),(1299,6174384160),(1301,19949231603717367903961094),(1305,463901001544704022),(1306,1008926177124515936),(1311,4058752127205888040982),(1313,70125667499474967975755911),(1314,972894630654156850),(1324,6174711861),(1325,8302034753247350751377),(1326,9408884439714182586569),(1327,696373),(1329,1153061709118496990),(1330,794686),(1331,17114521813),(1337,140202833805520),(1338,1810559),(1340,9076870068535266394247),(1343,3837386668332997222408),(1345,5704802357),(1348,1153061708313141438),(1351,9076770979996205965462),(1353,972888030498160785),(1354,8523276320),(1355,9002984002601856114836),(1363,8523595831),(1364,393233),(1366,9999654962),(1371,123709488177287),(1378,135255031472341),(1382,8302034751047790231679),(1388,123709488275639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c0e6808b0dc9 0x413c415b8a8e 0x56e0e686e502b6 0x56c37e800904f1) (w 0x1eba0adc1cd0dca 0xe1a0e6c15b052e 0xb742fb8561038e 0x7340ad87af05c6)) (q (w 0x7362fe852082b7 0x14720d0c23f0341 0xb12111c58705f6 0x2640d7424987e2) (w 0x81401b818684f3 0x1dfa01bc5210722 0x8163c18787100e 0x3d607d80f502b5))) (q (q (w 0xd0207dc5ef042d 0x2612143c6030c32 0x25cc2c785d11152 0xa7214ac193124e) (w 0x283450d429d8602 0x144c0bf888a858b 0x169c0c3417f8652 0xbc42b183a485a7)) (q (w 0x2a645f80a885bb 0xe1a162c3f10589 0xa443c281931192 0xb7e01a87df052e) (w 0xb7c3f38467050d 0xb7e22f855e850f 0x64c47485a50c81 0x1e74174839b048a)))) (q (q (q (w 0xf9c01a87df0fc2 0x1ee416f87c7070e 0xa1e3f18297050e 0x1f8c01a86c30fbd) (w 0xa5c14387e7070e 0x1e7428b8318850f 0x28840d6805b0296 0x83c18681df00c6)) (q (w 0x83e00087e10f3a 0x8d403184a10059 0x1ee408f87c70c4a 0xa1c3f2820f0a92) (w 0x17f418081f2805b 0x189431e8583026a 0x83e01687df03e2 0x31a171ca5f03e1))) (q (q (w 0x225c063c3f508fe 0x56c17187c70bfa 0x184c3228513041e 0x3f41d582a90216) (w 0x42e01687df0f3a 0x42c12185a5061d 0xab431f812506fe 0xa3c0f883ab0c7a)) (q (w 0x42e01686250f3a 0x1e74107c2b10339 0x42c3c2802d0fc2 0xb2c1158292805b) (w 0x42e0f88785055e 0x6d40c8c04b0321 0x28d20dac2af048a 0x16642bc8a5d11ea))))) (q (q (q (q (w 0xab63ef87b90a26 0x151c2a5854f02da 0xab20dfc1c5037e 0x2002156c54b0a9e) (w 0x17f428f851b05ea 0x144c29587de85c7 0x1c341d482e30a1e 0x1f1c08f87b900da)) (q (w 0xa1c3f282ad0002 0x1a0a156c02d0fce 0x524156816d123e 0xb2c15481bf05a2) (w 0xa1c3f2802d0fce 0x253c2a887de837f 0x43e3811f0f72 0x86407e81bf0a8e))) (q (q (w 0xa3c11582cb042a 0x42c0da87850c1e 0x42e01687e70f3a 0x15240dfc37d0fbd) (w 0x5b400380890f72 0x1f942a38293110a 0x1e1401687e7050e 0xc3401d4215851e)) (q (w 0x2d41be87df112a 0x22404087b902b6 0x1e74003806500f2 0x854000802d0fce) (w 0x2214474802b02da 0xc7414787850526 0x14e13680528077 0x28ac05b812f04a5)))) (q (q (q (w 0x91447488db01de 0xec0c4899f0526 0x1f843ce828f0f0a 0x8a4554870c8077) (w 0x2a01dc03b047e 0x26c04c85f1035e 0xea40a282e30902 0x183c07e822102a6)) (q (w 0x27043868223023e 0xec01687e70842 0xb416087e6816f 0x7344c9896a835f) (w 0x18fc287858306fe 0x57425681b70c7a 0x25343fd80eb0962 0x2dc2a887df061a))) (q (q (w 0x1f9c30787e10f3a 0x47c3dc854f005a 0x2de14387e50076 0xdfc187891f04a5) (w 0x5b4103868304fe 0x1f1c08581af016e 0x2de143803b0366 0x1eec4fa831312e1)) (q (w 0x1b2435f87b90fbe 0xdfc375811f044e 0x18fc1eb816d0b06 0xfb413085a50c7a) (w 0x2dc2e985cb0b9e 0xec3f0879d0f8e 0x144205bc2870fca 0x8a0aec16f04be)))))) (q (q (q (q (q (w 0x1e1418781a703ee 0x18e40ae888504fe 0xb2a011c7df0e6e 0x5bc0de821303c2) (w 0x12c401182071266 0x23bc182849d084e 0x7a42cc837d0d72 0x33c2a3854b0fbe)) (q (w 0x1f8405b800107ce 0xec085802d0fce 0x23d2011c2870fca 0x6ac3ba8a35043e) (w 0x7c42898061042e 0x9bc305859906fa 0x152c2a787df0f72 0x1f9401d802d0fce))) (q (q (w 0x3434540b7850e 0x267c01281a301b2 0x7c40c48785001b 0xb43f3879d06fa) (w 0x1f1c08f87b90076 0x9601180b70002 0x1f7c1b681930019 0x1e7408f87b9004a)) (q (w 0x2dc00087c70076 0x1c4142400d8046 0x109a011c22f1386 0x1b2c1768307131a) (w 0x190c2e586270946 0x8c0e081770c7a 0x19ec33a86c10d32 0x1f843ce867f0cde)))) (q (q (q (w 0x1f1c08f87b90346 0x1f7a011c99f0002 0x96182830d0d72 0xdf428985510229) (w 0x64c452802281b3 0xcec17280d90fbe 0x941b6828d0076 0x43e3811f0f72)) (q (w 0x9601687e7016e 0x3660c48193037d 0x1ee4012806b0046 0x43e3836d023e) (w 0xec01687e7016e 0x215c1bf830e8047 0x8c31685c30d12 0x36085803b001a))) (q (q (w 0x7b2011c0750155 0x1f0a012c7df0a92 0x64c44f403b823e 0x6c00f815a80d7) (w 0x8cc3ff4015802a 0x5f428e401f80da 0x7940c04075863a 0x56a055c60d099e)) (q (w 0xafc05bc7a5156e 0x44c0e1815a8217 0x5ac1f881e5057e 0x1e7a089c44102ca) (w 0x80c10d41158aa2 0x5962cc820102bb 0x5be25284c90a11 0x520bbc09b04f1))))) (q (q (q (q (w 0x56a0bec1b909aa 0x1f4a03cc0790102 0x43c14081801a 0x27f421a41818f02) (w 0x196c32e85eb0bc2 0xb1c14941898c1a 0x29e05384f28347 0xbe415d85ab1309)) (q (w 0x69403a81830bd2 0x104203ac31d09c6 0x29a0c1c2cd04a6 0x53c3ca80a78936) (w 0x22120d1c1a3034b 0xb9403a41838306 0x297c39b84a111de 0x1f7c2a480010fa6))) (q (q (w 0x1d60d187c70f72 0x1e0447480c9022d 0xafc2268079051e 0xee426e8014822f) (w 0x297c14941a38cce 0x1c241548a00834f 0x199c22687f70312 0x1d60d38075099e)) (q (w 0xe3a0c4c28f0f01 0x23a4015818312a6 0x1f143ca87cb110a 0xaa41e188748307) (w 0x6240c182928357 0x261203ac1a700ea 0x17ac21a41af8b1e 0xa3c1638784836f)))) (q (q (q (w 0xa2c00a41bd817a 0x6fe22883b501fe 0xbac022c0450bf5 0x1d40de80890892) (w 0x70e0fc8410837b 0x73642b830f0b85 0x9840b68579037d 0x6f403a8189048a)) (q (w 0x62416380808313 0x22423180448313 0x6260c4807505d6 0x6240dec1a50f8d) (w 0x62417780748313 0x626250864280eb 0x5203ac0750525 0x5944f181e187aa))) (q (q (w 0x199c2678a630bd2 0x69c0de41e580b2 0x7b40d3811683db 0x69c14787810306) (w 0xc1414a41178526 0x183421c84370bd6 0x1dc3a7418381d6 0x69e2a3808a80ef)) (q (w 0x9ec51f82a9035d 0x94431a41af8326 0x152c0c181ae83db 0x60c18281b68307) (w 0x60e2a5860d0d36 0x7120d7c6170365 0xb643dc41b7935e 0x152c2a787df040f))))))) (q (q (q (q (q (q (w 0x1e6c134840e8427 0x24c1528040842b 0xfe4170801501c2 0x26412784030fe6) (w 0x7440a981450232 0x3fc19980cd0e06 0x6fc07d880e8083 0x9bc020877f08a2)) (q (w 0x19144d282a90026 0x188c0fd863a8083 0xaa4020859906a6 0x7c432289a50926) (w 0x85c00a404194be 0x9bc47a831f019b 0x182c2cc86b90a26 0x152c2a787870efe))) (q (q (w 0xaa40f881170302 0x297c1b68a5f0082 0x38602389b08083 0x1b9c24983350e09) (w 0x124c4bf804701f7 0x4640a78a268233 0x1f7a08cc0410926 0x19841a9858f12c6)) (q (w 0xc3a0c0c6230b92 0x6fe31f863d093a 0x1f8402386e707ad 0x183415481170302) (w 0x46402087d309c6 0x46408b87d30426 0x702023c119001a 0x60431e81ff01b2)))) (q (q (q (w 0x43e9860d09c6 0xb6404040d9822e 0x153c3ef81fb8f72 0x11a109c1170a96) (w 0x10408c821301b2 0x10bc31f40418552 0xf54311804785a2 0x196c318801501b3)) (q (w 0xee433384cf0c1a 0x109208cc0410552 0xaa426b81a301b2 0x36630780410cce) (w 0x9dc179855b02b9 0x5761ed86670b32 0x2408c80d90f05 0x120c06f41198082))) (q (q (w 0xf541b8830f0c76 0x196c3118631002a 0xee4333860d099e 0x190447480e081bf) (w 0x70402485d1004e 0x1ffc0c9869b0a56 0x2a242c785990646 0xabc06f87d709ae)) (q (w 0x23c33382a90556 0x2408c811704d6 0x18c406640278082 0x196c3dd85d90bd2) (w 0x4c30684cf03ca 0x151c1dc8667022e 0xc8c0ae87b68093 0x4c2a5854f0092))))) (q (q (q (q (w 0x133c4ad4049822e 0x622066c6670c1a 0xc8c0c981c103fe 0x3640b384d704b6) (w 0x12401381f7019a 0x10427480090cce 0x9e08b80130552 0x1061be806103a5)) (q (w 0x1692013c0270595 0x15440f24049848a 0x724470830e819b 0x6ec184833a81b3) (w 0x2bc13f837f0632 0x2a0c11789331306 0x17242a240af846a 0x2bc35681bf00ee))) (q (q (w 0xbc541822f0456 0x2be24e81cc80ef 0x124c4c1867901f5 0x8bc52f836d01bf) (w 0x25f401381170456 0x8ac11780de81c3 0x8ac06f40fb8fd2 0x9c24989ad12fe)) (q (w 0x92c06c40df822e 0x60206cc5cd0ba6 0xaa415581bf09c6 0x36208cc22f0c1a) (w 0x9d41ce824b0d2e 0x23c08c806b0d8a 0x65c0c987e104d6 0x37c3ef87d3045e)))) (q (q (q (w 0x45c07080270002 0x152c07d821280d7 0x1ae013811700d6 0x6ec034827f0a01) (w 0x33e06781e90676 0xbc06780af0d11 0x1ae40f88207060a 0x8ac3f0879d0aa2)) (q (w 0x1f4c0358027045e 0xbe08b800101be 0x8ac442811910bd 0x45c00087d3004e) (w 0x2be06f802f0f0a 0x5431884d906a5 0x2fc02083030b0e 0x1f4c01780af0b32))) (q (q (w 0x1ac08b800101be 0x153c06f81fa805f 0xbe08b806b005e 0x8cc0f887f70e05) (w 0x297c013802f022e 0x11340c1870e80d7 0x133c08b86670fee 0xbc03580270466)) (q (w 0xbc00980cd022e 0x1f5c03b81f080d7 0x21c1c6816080ef 0x1dc3db853104e2) (w 0x199c004822902b2 0x8cc30b82cf07c2 0x1ac1918027022e 0x245416a4077805e)))))) (q (q (q (q (q (w 0x120c188830901b2 0x135c0c985090d36 0x1f5c117822b0cce 0xb3c1f080090f32) (w 0x45c01382330c2e 0x13a403b81670646 0x1eda03bc06b005e 0x240ac807705de)) (q (w 0x45c1198617059e 0x43c035802f004e 0x1ac16783e10452 0x9c08b82330c2e) (w 0x8041914077805e 0xf8403b85470a96 0x185c119806b059e 0xbc0138229022e))) (q (q (w 0xbe00980cc804f 0x692035c0270379 0x7bc4414077804e 0x18fc1ea8483008e) (w 0x109416086230346 0x45c035866709ae 0x52023c0270c1e 0x11c3c040af822a)) (q (w 0x14cc34d4047804e 0x11c035866709ae 0xbbc3da40cd822e 0x1a6c06687c5061a) (w 0x1ac333802709ae 0x2a22066c047022e 0x3343e485990082 0x45c013804704d6)))) (q (q (q (w 0x2ba023c06b0cce 0x1ae2cc866700b2 0xc7c03580770f8d 0x153c3e487b50d72) (w 0x9c08b80470a96 0x25c2023ca67004f 0x53c05340778d7e 0x76c18c8932814f)) (q (w 0x33604780a6815f 0x2a5a067c0e302b5 0xa341f8844701ca 0x37e033801481b3) (w 0x38617580890649 0x1f4207dc07f0f75 0xb1c3da410f892a 0x90c11288f0822b))) (q (q (w 0x1afc1768470822f 0x9fc37581710632 0x18940ed8933049a 0x146a08cc487092e) (w 0x2ec14f415d8652 0x19a418d803e8177 0x133c28180ad03c2 0x1f1a01fc44b0cca)) (q (w 0x1e02056c0130176 0x181c3618291158a 0x2ec29c87c88177 0x2ee00980ad006a) (w 0xfc05d85390fa1 0x128414b8013015a 0x10c201fc49b0906 0x13443f240ad87b6))))) (q (q (q (q (w 0x1c4a05dc03f0936 0x5240a5850507c2 0x2ec234878d152a 0x126c3f2844d0906) (w 0x2ee01f84a10f9e 0x1f3c0b58405130d 0x113405d87f90942 0x120c24d803f0fca)) (q (w 0x2ee05e87ce807f 0x7d20a4c0e70029 0x4c46c416b8026 0x606009895a82e3) (w 0xada0c1c0130ad1 0x4c08641898026 0x65e00983de821b 0xe5a0d1c0130afd))) (q (q (w 0x4c0b241a58026 0x59653387f88027 0x2b120ddc28f0f19 0x34413e41bd8c22) (w 0x592068c2450196 0x6fe05d814f152a 0x199c0b181130155 0xfc1f888770ff2)) (q (w 0x2ec0df87e5089a 0x1f9448481648157 0xfc52c87ce8227 0x2ac0dd41138226) (w 0x1e3405d8113037a 0x2b6408940bb851e 0x58c52f87ce82c7 0x280a055c0ab0f1a)))) (q (q (q (w 0x99c172816d0aa2 0x1f3c3c980d50066 0x4140b182c9012e 0x113401f83690f1a) (w 0x2ac30880bb0226 0xcc01787f88067 0x1fe2017c1130156 0x20c169403385ae)) (q (w 0x2ae2b182dd0af2 0x42c01f88770ff1 0x712017c02f0226 0x2a5a05dc18f0212) (w 0xb14547801b057a 0x181c01a83f10bf2 0x6e11b80ff08a6 0x4261b48a590f01))) (q (q (w 0xa5c0848a590fa1 0x114c2af82910036 0x8dc05580148037 0xd414b8453076a) (w 0xbc229855f0036 0x5dc0a2401b807e 0x57c52d402f8502 0x42622c833e807f)) (q (w 0x44e28985fd02b9 0x237a0aec8730f9d 0x374067415f8a9a 0x6ea0b1c099019f) (w 0xfbc37840338066 0x10220b2c1950ba6 0x53c24c896d07c6 0x1f043fc87f10f5a)))))))) (q (q (q (q (q (q (q (w 0xce019801b0fb6 0x8720b6c07d0fd5 0xce01987f9126a 0x5de3e083c107a5) (w 0x82a0c7c0930341 0x5e6048817908ee 0x1e4c04d812b02d5 0x54c0e881450282)) (q (w 0x6561e788fa8257 0xc609c88dd0061 0x16bc2d8894b000d 0xa842f381810cc2) (w 0xc402e816b0362 0x6543c9863106a6 0x63c0bc82830256 0x126c0428153001e))) (q (q (w 0x2340914007847e 0x3e04c8023027e 0x5ac3c980950341 0x50404d81270252) (w 0x2140a981d1028a 0x13c007815b127e 0xa6424d823f000e 0x12c40bb871302a6)) (q (w 0x1e4e8814f0066 0xabc27b85a50235 0x1fc43d682cd033e 0x126c122814f0f82) (w 0x1f6c3c684b3096e 0x1e4e880070036 0x24c1ec835906ad 0x26c0d1812b02e2)))) (q (q (q (w 0xb0407e8153028a 0x16c447a400f80fa 0x24409680b30412 0x1f400781e7047a) (w 0x54c0a0860f0022 0xba007c2c101fa 0x56c12b800b0902 0xea40a28099001e)) (q (w 0xb040a8871302a6 0xcc003828f01fa 0x12c44e840078036 0x23ba003c11f000e) (w 0x124c34480d7042a 0x4840b180b08017 0x572007c0fd02a6 0x1e00d87db000e))) (q (q (w 0x214453816303a9 0x460aa8459047e 0x29cc28a81b90d41 0x8e0aa84590cce) (w 0x4ec04e84fd0a09 0x8fc04288a70022 0x2a540a5871307c2 0x1e340aa80230ff2)) (q (w 0x57400387e508b2 0xbe147801b0fb6 0x153453f40318366 0x1760c3851c8067) (w 0x6c3ed845902b9 0xba042c0070fca 0x246389808d9382 0x2541c585b900b9))))) (q (q (q (q (w 0x5b4195800f013e 0xbc01880dd019e 0xf8401f81070262 0xfc08480070fca) (w 0x1f9404883e1010a 0x21cc3e78a75000e 0x3e3fc801b0fb6 0x1cd2017c1430831)) (q (w 0x199c22c85150b02 0x234389815d02b2 0x3c00387e50fb6 0x52c54a40078036) (w 0xc614b8006801f 0x6e40be892d0029 0x162a01fc4570a2a 0x1761dc859f0406))) (q (q (w 0xd414882d70f0d 0x5944464085800e 0x1c01a815f040a 0x12e444d830d0666) (w 0x1c148801b068e 0x1c2042c031010a 0xabc02484851182 0x3bc024c193113a)) (q (w 0x141228a3301da 0x1c01a87ef0fea 0xc4042801b068e 0x1c600380850536) (w 0x1c401a82df0f91 0xb7c0384085800e 0x140244071800e 0x28cc07780ed0f96)))) (q (q (q (w 0x21fc04282450062 0x6c1a3800700e2 0x1c614882888093 0x1c01a83690fdd) (w 0x214361803a810b 0xc4024800700e2 0x12440a80070abe 0x21fc0c988fc80e3)) (q (w 0x157c00380350f92 0x12440a803100e2 0x55401f4031800e 0xc404080070cd2) (w 0x157c3e8403f8036 0xd43e4887f0d86 0xfc003829708ca 0x21cc00d80310102))) (q (q (w 0x2562003c01b068e 0xd14490884f09f2 0x15240318a2103be 0x6e0038857061a) (w 0xc63f780470fa9 0x9c3e882c70fcd 0x11c3c7403f800e 0x1fc00a40498f06)) (q (w 0x1f4c02387e680e3 0x21619385c280ff 0x25b425a81fd0d91 0xa6014814f0932) (w 0x26ec48283a10ff5 0x5cc03785c90b96 0x2214076879b01a6 0x15241868245112a)))))) (q (q (q (q (q (w 0x277c0c5408d800e 0x288443b801b0d92 0x1524186806303be 0x40c4464091800e) (w 0x100400d40938c4a 0x2341df80d28037 0x260a046c30d048a 0x256003854f0232)) (q (w 0xf2c19c805d0081 0x17633384810aa2 0x41bb80950d61 0x213a04ac0070a9e) (w 0x16c057806d0176 0x254003854f03be 0x288403181df0d92 0xc34003854f0002))) (q (q (w 0x25c41bc81ce812b 0x1b041868001061e 0x91c03b40998746 0x7ac12683190dd6) (w 0x44c1893300de 0x1de18680070a9e 0x5a4049806d00b5 0x288403181df012a)) (q (w 0xc34003854f0002 0x18fc2cb85da80b7 0xe8c1a8806f0dee 0x1c2a780770132) (w 0x1f1a02dc05b061a 0x30c3e84025804a 0x18e02387c30fce 0x1be3db80470f85)))) (q (q (q (w 0x1e0203bc0270fa1 0x732049c7830186 0x4c5314085810a 0x273403c81208027) (w 0x25622680ff02aa 0x26643383c70699 0x9c02c80e10029 0xa3c3c181330fba)) (q (w 0xccc04484630132 0x1f541948005000e 0x20d41f8835a80b3 0xa3c30880050266) (w 0x1406882628133 0x12e158804b048a 0x1c018828f0f0e 0xf2c26980128137))) (q (q (w 0x1f7424086670027 0xa3c02c87830266 0x16600287d50652 0x32404a40998132) (w 0xa3c04c804911d2 0x16600380590136 0x12204ac28f0f05 0x12c03f4099817a)) (q (w 0x1c02c828f0f0a 0x26e22c822c80b3 0x31417d80c9005d 0x5540ee81f3010a) (w 0xacc31e858306fe 0x21dc1d584830552 0x11642fe80050c4a 0x9141588190805f))))) (q (q (q (q (w 0x1640068005005e 0x4c035402f82fe 0xfd403c40138cce 0x55433984190242) (w 0x170c32180c90906 0x4c01c81130b06 0x5fc2fe83290012 0x164006800708b2)) (q (w 0xa3c0b3402f805e 0x14099406b800e 0xbc03580270fa2 0x108400680070012) (w 0x289c001402f80b2 0x28424186290296 0x1c3c05a83f50832 0x3d409081d500f2))) (q (q (w 0xac064830102aa 0x22140da88e9148a 0x17f41478787048a 0x11643f480050c2e) (w 0x1084003802f0646 0x752001c059001a 0x29a017c70302a6 0x1494001806b800a)) (q (w 0x9c00587d0813f 0x2005c007048a 0x22f43c040a1834e 0x3fc1da8148814f) (w 0x14c0c540af88a2 0x23444a86410816 0x9144f880050a92 0x1c44288e90056)))) (q (q (q (w 0x53411d850680a7 0x1f0c0aa84d70cce 0x25f422c800300a6 0x2992029c25d0102) (w 0x98c442802b0822 0x23602987d7048a 0x23444281f9120d 0x5342b889c6811b)) (q (w 0x48403c81750cce 0x1c135861703aa 0x1e63ee84d702aa 0x1e6c0fc895305a1) (w 0x3ac20f82ab0332 0x221401580cb00f2 0x1f4c22c85b711d2 0x1f5c1228005011a))) (q (q (w 0x1c04f80530062 0x53400a4053823e 0x11640aa81b90a2a 0xa3c3c780798cce) (w 0x14e029806b0102 0x6c28b408d9212 0x1e243bf81ad0122 0x14046800304b2)) (q (w 0xe147811f00a6 0xdfc23584ed0279 0xb340d688770ffa 0x25415887d7000a) (w 0x1f42001c00300a6 0x287c053401b84e6 0x23612c816680a7 0x185c03a801b00a6))))))) (q (q (q (q (q (q (w 0x6e003809f0006 0xbf43c7800b0101 0x1c04f800300ea 0x2424005c01b0666) (w 0x1c0058003011a 0xae431f400b851e 0xac445e8625000a 0x2c00182f68037)) (q (w 0x29940e182d08007 0x23a401587f5029e 0x10840248047110a 0x20d2005c0070006) (w 0x90407f81550336 0xff4005807f00c6 0xfc422388e90192 0x1c00184210092))) (q (q (w 0xc210804b0017 0x8c4064802e8057 0xbe003861710da 0xb4401780290511) (w 0x25f401580ff029e 0x2c0018447000a 0xeec44982488057 0x20d418a83050bae)) (q (w 0x1dfc1f8824102aa 0x1e1443b80930906 0xc21083fd04b2 0x1f42005c00b0056) (w 0x9641ad402b8132 0x1084005802b0016 0x2e0038003008e 0x27c01287e10035)))) (q (q (q (w 0x6e0018421000e 0x6c0aa8a750159 0x44383401b8006 0x3fc05e800f0f6a) (w 0x1642a4801b0f72 0xc210861705ae 0x1e12007c00b000e 0x47c3c0808b008a)) (q (w 0x3c2ba84510112 0x151c003809f0006 0x2f43e8400f8016 0x3c0248979023e) (w 0x11c210809f0016 0xe14780070006 0x2e00181af000d 0x3e0a7893b0051))) (q (q (w 0x149c4fb813700bd 0x541628a1b08d2 0x4141f88a8f01ce 0x28c08b8aad0c2a) (w 0x4141f88a8f1436 0x47c23484b10c2a 0x33c07380de8023 0xfc454780110222)) (q (w 0x460058615020a 0xb1c00181470e11 0x6e0828a93029e 0x11c012c0ab0005) (w 0x2c30a80af000e 0xd240a787168053 0x12c400d80e9007a 0xc84398858d032e))))) (q (q (q (q (w 0x2c08280290e52 0x14007401b8022 0x6c007c1150006 0x4d2008c97d0022) (w 0xa9a00dc011023e 0xa61f8846900ce 0xae001822b1335 0x1a4185872d0679)) (q (w 0x12340158485109e 0x215c31682e70b9a 0x35400e891d1112 0x25f400280290f8e) (w 0x6c3dc80030016 0x225c09a401b8022 0x32401584850086 0xc00280110036))) (q (q (w 0x43c52c401192fa 0x43c444401b8fa2 0x2a3c06f401d8fa2 0x41430a83f10053) (w 0x39c02387e70036 0x18540828011000e 0x10c3b3401b8016 0x25f40018005019e)) (q (w 0x3240a7801d0192 0x11c00887e70036 0x25f40074011800e 0x442238451007e) (w 0x3e0088447026a 0x113432a81e10a09 0xa008c4d10482 0x29d4008401b9382)))) (q (q (q (w 0x11340058615012e 0x46007815501fe 0x2c56c8a5f0fa1 0x3c00380470022) (w 0x1ec02a81e2801f 0x46001800700ae 0x76041872902b5 0x462a380111485)) (q (w 0x9400e832110a9 0x1c02380af0022 0x452008c6150a8e 0x7600380030a9e) (w 0x60c2ee82a50181 0x743dc84d1106a 0x2fc073801501f6 0x3c2a780110f76))) (q (q (w 0x41430a80070006 0x45441740118016 0x1084008844708a2 0x1c001800f0a9e) (w 0x3fc0738028801f 0x111c1f88211019e 0xcfc4e340118c22 0x2140ab809b0192)) (q (w 0x21dc09284830946 0x6c38583e108b2 0x76007806b0102 0x1cd40b081590a29) (w 0x1c2c00e87dd0cce 0x1ac04084590036 0x7600782f7001e 0x53428a816f0029)))))) (q (q (q (q (q (w 0x1ac04040258cce 0x1fba015c00f0053 0x268c187402f844e 0x128c042812f1276) (w 0xc0d68877024a 0xfe03c803a807b 0xda021c02b007a 0x129c2c384150bde)) (q (w 0x116400180151002 0x16c01740378bfa 0xb2c0fb85890456 0x2c00282a90312) (w 0x401c897d0086 0x10e001801d007a 0xdc02180fd05b5 0x2c38a83e10136))) (q (q (w 0x1e4015803d0036 0xf43e8401b8056 0x74000801b004e 0xda401d4001800e) (w 0x153c08f87bb00ba 0x20400180070002 0x31a00dc00f00d6 0x24f4502815b04ae)) (q (w 0xff441585470242 0x184c289805d0bfa 0xa2407e811f0f76 0x42a781550036) (w 0x1ac0408003000e 0x16c40dc402b801e 0x5c53c880113a6 0xac07180cf038e)))) (q (q (q (w 0x1eec289861302aa 0x2042a3811f0bfa 0xff4035882b001e 0x42a7801b0512) (w 0x20200bc003000e 0x8d431288e104aa 0x1ef43e183e70012 0x152c2a787b70f6a)) (q (w 0x5c01380030002 0x285a00dc00f000e 0x2840038017004e 0x2704167402b803a) (w 0x5c00386170006 0xde007802b0102 0x54265837b07b9 0x21c2be82dd0192))) (q (q (w 0x1e943ba80f7006e 0x144c309801d0012 0xac040832308c6 0x5c00180010a96) (w 0x2c00d800f000e 0x2a2001c2930003 0x22e2003c2b10326 0xe1a005c09d0472)) (q (w 0x6dc338400f8002 0x3cc026868d045e 0x9ec188824b0172 0x64c1b185931102) (w 0x153c002817b0b22 0x40f840058562 0x6e0f8878c802f 0x29200ec00103d9))))) (q (q (q (q (w 0x9d2015c00114ea 0x1f5c0c9859303ae 0x189427d839312b2 0x5410783470562) (w 0x1f4c22c83fb067e 0x9ac047802b0fae 0x448480e50006 0x55426a8acc8057)) (q (w 0xcfc1fd80150796 0xb4000845901ca 0x1c2015c02b143e 0x332016c4d50996) (w 0x3fc005403784d6 0x1e426a87dd0e2a 0x541e5826b02aa 0x1f72005c00107f6))) (q (q (w 0x7c018801100f2 0x1fc22c833f0016 0x47c03780e5006e 0xb6c38a400b8002) (w 0x10a401282a901d6 0x7c18681550d8a 0x461e5854f08b2 0x5542c186530a09)) (q (w 0xe43f7802f005a 0xcfc00a83cb07fa 0x41fd80e508b2 0xcfc00a801100f2) (w 0x41fd80e508b2 0x2c01b800d007e 0x2032005c02b0006 0x36414e81d9130e)))) (q (q (q (w 0x41a3869d07e2 0x1b411980328023 0x1bbc47584f6803f 0x9ac04788750b2e) (w 0xabc1868a250a9a 0x126c4e884b714ca 0x222a012c7f1029e 0x26e2016c001030a)) (q (w 0xb40278145023a 0xecc08083670bd6 0x182c2408551075e 0x144c35c80610082) (w 0x9ac13780250fda 0x2043fc87c101ca 0x8c000811f0842 0xc00587f90022))) (q (q (w 0x29d4151400b8056 0x72a008c0010092 0x111c00840238002 0x2c00b802307e2) (w 0x4421080288023 0xc3407887868047 0xb943c786230676 0x6341f488770c7e)) (q (w 0x6940ad848307ea 0x4032807300fa 0x7740c282c2804b 0x1c0c0ac80250242) (w 0x153c01184591382 0x2c001828901ca 0x4600b80010022 0x4008800b0035))))))))) (q (q (q (q (w 0x4618289728017 0x21ec005c00f0015 0x99400c401b8002 0x1dc001854b0562) (w 0x2c06687cb011e 0x6c3e78077041e 0x66047800b0f96 0x9ba00dc00101b5)) (q (w 0x40c240238002 0xa60008302804b 0x1f92000c0010041 0x11443f2807f000e) (w 0x1403f4021801e 0x1f92002c7b90fc2 0x340108005001e 0x1600180cd0102))) (q (q (w 0x270438a81550569 0x3e400d844d000e 0x6e49a87f8800f 0xcc408580b7000e) (w 0x17240088240800f 0x462a584a10c7e 0x1fdc38982330d8d 0x1f042a689350ff2)) (q (w 0x64c19880070022 0x220427d81d6800f 0xac40bd85930b22 0x108c00482fd0c4a) (w 0x1fe2008c193004e 0xb3a010c00f05de 0x199c26b8735003e 0x2c00787c10ff2)))) (q (q (q (w 0x6ac2a68050803f 0x1fe42a6830d0cce 0x8400f8465102e 0x441a380cd126a) (w 0xc00280070016 0x8340b540038032 0x24cc00a84ff003a 0xe8401485830b0e)) (q (w 0x256455384fb0b1e 0x1f9403f82b10c4a 0x144c00080bf0c22 0x1f7c040800d006a) (w 0xc066800b0046 0xac43f4819c8003 0x43401281a8800b 0x113407f84d101ce))) (q (q (w 0x1e30880bf0aa2 0xc000808f000a 0x140038030800b 0x400c80090006) (w 0x9c49a82fc800b 0x400c80050016 0x1544009801a800b 0xc3f68019001e)) (q (w 0x60028001001e 0x400589350f01 0x9c007878c8007 0x2c00080030f1e) (w 0x2e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h15 h28 h32 h44 h58 h59 h62 h64 h76 h78 h79 h92 h114 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u30 := (R u62 (R u32 (R u14 Z1516 14) 32) 62)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1103 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨(R u76 Z181 76),(R u92 Z1375 92),Z2325,Z3328⟩,⟨(R u76 Z546 76),(R u114 Z1758 114),Z2480,Z3901⟩,⟨Z926,(R u101 Z1932 101),(R u101 (R u85 Z2746 85) 101),Z4054⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1167 85),Z2170,Z3099⟩,⟨(R Z349 u69 69),Z1496,(R u62 (R u14 Z2348 14) 62),Z3496⟩,⟨(R u76 Z613 76),Z1799,(R u114 Z2592 114),Z3986⟩,⟨Z969,(R u37 Z1972 37),(R u120 Z2841 120),Z4089⟩⟩,⟨⟨Z87,(R Z1229 u96 96),Z2250,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R u65 Z446 65),(R u79 Z1598 79),(R Z2404 u15 15),Z3641⟩,⟨(R u79 Z773 79),Z1845,Z2644,Z4011⟩,⟨(R (R Z1011 u28 28) u148 148),Z2029,(R u120 Z2908 120),Z4111⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2266,Z3263⟩,⟨(R u76 Z499 76),(R u101 (R u65 Z1703 65) 101),(R u79 Z2426 79),Z3769⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),(R u120 (R u114 Z2684 114) 120),Z4033⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2057 120),(R u121 Z2935 121),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u85 Z1112 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3029 121)⟩,⟨(R u76 Z187 76),(R u92 Z1422 92),(R u14 Z2333 14),Z3372⟩,⟨Z554,Z1771,Z2485,Z3907⟩,⟨Z936,(R u101 Z1937 101),(R u120 (R u114 Z2792 114) 120),Z4059⟩⟩,⟨⟨(R u1 Z39 1),Z1182,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z386,Z1553,(R Z2376 u126 126),Z3517⟩,⟨(R u79 Z657 79),Z1809,(R (R Z2615 u59 59) u179 179),Z3993⟩,⟨Z982,(R u101 Z1986 101),(R u120 Z2886 120),Z4093⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),Z2254,Z3231⟩,⟨Z459,(R (R u32 (R (R Z1627 u28 28) u30 30) 32) u160 160),Z2411,Z3663⟩,⟨Z777,Z1866,Z2655,Z4017⟩,⟨Z1016,(R u120 Z2043 120),(R u57 Z2923 57),Z4117⟩⟩,⟨⟨Z151,Z1339,Z2270,(R u120 Z3307 120)⟩,⟨(R Z510 u78 78),Z1727,Z2435,Z3813⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1896 101),(R u114 Z2688 114),Z4038⟩,⟨(R u85 Z1064 85),(R u57 Z2070 57),(R u121 Z2939 121),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1131 21),Z2154,(R u121 Z3039 121)⟩,⟨Z285,(R u92 (R u76 Z1430 76) 92),Z2340,Z3427⟩,⟨Z558,Z1775,(R Z2511 u50 50),Z3913⟩,⟨Z944,Z1957,Z2823,Z4079⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1196 32),Z2207,(R u121 Z3143 121)⟩,⟨Z404,(R u32 Z1560 32),Z2382,Z3524⟩,⟨(R (R (R u14 Z692 14) u30 30) u142 142),Z1817,(R (R Z2620 u59 59) u179 179),Z3997⟩,⟨Z988,(R u101 Z1996 101),(R u120 Z2893 120),Z4101⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1268 121),(R u76 Z2258 76),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z476 14),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R u79 Z2415 79),Z3670⟩,⟨(R u32 Z797 32),(R u37 Z1873 37),(R u120 (R u114 Z2674 114) 120),Z4022⟩,⟨Z1022,Z2048,(R u57 Z2927 57),Z4123⟩⟩,⟨⟨(R Z163 u12 12),Z1355,(R u101 Z2307 101),Z3319⟩,⟨(R (R Z533 u12 12) u15 15),(R u114 Z1750 114),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3821⟩,⟨Z897,Z1905,Z2700,Z4043⟩,⟨(R u85 Z1069 85),(R u121 Z2093 121),(R u121 Z2943 121),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1144 21),Z2166,(R u92 Z3091 92)⟩,⟨(R u79 Z331 79),(R (R u92 Z1442 92) u96 96),(R u14 Z2344 14),Z3488⟩,⟨(R u92 (R u76 Z605 76) 92),Z1787,(R u114 Z2588 114),Z3982⟩,⟨Z956,(R u37 Z1961 37),(R u120 Z2837 120),Z4083⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1218 120),Z2219,(R u62 Z3166 62)⟩,⟨(R u1 Z420 1),Z1592,Z2388,Z3613⟩,⟨(R u79 Z761 79),(R (R Z1840 u44 44) u164 164),Z2639,Z4003⟩,⟨Z995,Z2009,(R u120 Z2903 120),Z4105⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1280 121),(R u76 Z2262 76),Z3259⟩,⟨(R Z483 u12 12),(R u37 (R u1 Z1677 1) 37),Z2420,Z3752⟩,⟨(R u76 Z821 76),(R u37 Z1882 37),(R u120 Z2678 120),Z4027⟩,⟨(R u21 Z1044 21),(R u120 Z2053 120),(R u121 Z2931 121),Z4128⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3323⟩,⟨(R u76 Z542 76),(R u114 Z1754 114),Z2467,Z3854⟩,⟨Z921,(R u37 Z1910 37),(R u37 (R u21 Z2720 21) 37),Z4049⟩,⟨(R u21 Z1077 21),(R u121 Z2106 121),(R u121 Z2975 121),Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1106 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3026 121)⟩,⟨(R u76 Z182 76),(R u92 Z1376 92),Z2329,Z3351⟩,⟨(R u76 Z547 76),Z1760,Z2482,Z3902⟩,⟨(R u114 Z927 114),(R u101 Z1933 101),Z2753,Z4055⟩⟩,⟨⟨Z35,(R u85 Z1168 85),Z2183,Z3105⟩,⟨Z353,(R (R (R Z1549 u78 78) u96 96) u126 126),(R u62 (R u14 Z2349 14) 62),Z3500⟩,⟨Z618,Z1800,(R u114 Z2593 114),Z3989⟩,⟨Z971,(R u37 Z1974 37),Z2849,Z4090⟩⟩,⟨⟨Z88,Z1235,Z2251,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z449 65),(R u79 Z1599 79),(R Z2406 u15 15),Z3645⟩,⟨(R u79 Z774 79),Z1848,Z2645,Z4012⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2034 u56 56),(R u120 Z2909 120),Z4113⟩⟩,⟨⟨Z139,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u76 Z2267 76),(R u120 Z3295 120)⟩,⟨(R u76 Z500 76),(R u101 (R u65 Z1704 65) 101),(R u79 Z2427 79),Z3773⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1892 101),(R u120 (R u114 Z2685 114) 120),Z4034⟩,⟨(R u85 Z1060 85),Z2059,(R u121 Z2936 121),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1128,Z2144,(R u121 Z3036 121)⟩,⟨Z190,(R u92 (R u76 Z1423 76) 92),(R u62 Z2335 62),Z3417⟩,⟨(R u79 Z555 79),Z1772,Z2486,Z3908⟩,⟨Z941,(R u101 Z1938 101),(R u120 Z2795 120),Z4060⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1187 32),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨Z400,(R u32 Z1554 32),(R (R Z2378 u78 78) u126 126),Z3519⟩,⟨(R u79 Z660 79),Z1811,(R (R Z2616 u59 59) u179 179),Z3994⟩,⟨Z983,(R u101 Z1987 101),(R u120 Z2887 120),Z4094⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1248 57),Z2255,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z465 14),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),(R u79 Z2412 79),Z3665⟩,⟨(R u32 (R u14 Z791 14) 32),Z1868,Z2656,Z4018⟩,⟨(R u92 Z1017 92),(R u120 Z2045 120),(R u57 Z2924 57),Z4118⟩⟩,⟨⟨Z157,Z1341,(R u37 Z2278 37),(R (R Z3313 u96 96) u126 126)⟩,⟨Z512,(R Z1735 u50 50),Z2437,Z3816⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1898 101),(R u114 Z2689 114),Z4039⟩,⟨(R u85 Z1065 85),(R u57 Z2074 57),(R u121 Z2940 121),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1133 21),Z2158,(R u121 Z3040 121)⟩,⟨Z286,(R u92 (R u76 Z1434 76) 92),(R u62 Z2341 62),Z3428⟩,⟨(R u76 Z592 76),Z1782,(R u121 (R u114 Z2516 114) 121),Z3915⟩,⟨Z945,Z1958,Z2824,Z4080⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1199 32),Z2214,(R u121 Z3144 121)⟩,⟨Z405,(R u32 Z1562 32),Z2383,Z3525⟩,⟨(R (R (R u14 Z695 14) u30 30) u142 142),Z1818,Z2626,Z3998⟩,⟨Z989,(R u101 Z1997 101),(R u120 Z2894 120),Z4102⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1271 121),(R u76 Z2259 76),Z3239⟩,⟨(R u14 Z477 14),Z1659,Z2416,Z3689⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 Z1874 37),(R u114 Z2675 114),Z4023⟩,⟨(R u92 Z1026 92),(R u120 Z2049 120),(R u57 Z2928 57),Z4124⟩⟩,⟨⟨(R u76 Z172 76),Z1358,(R u101 Z2310 101),Z3320⟩,⟨(R (R Z534 u12 12) u15 15),Z1751,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3822⟩,⟨Z900,(R u37 Z1906 37),(R u37 (R u21 Z2710 21) 37),Z4044⟩,⟨(R u85 Z1073 85),(R u121 Z2096 121),(R u121 Z2944 121),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1156 85),Z2167,(R u92 Z3096 92)⟩,⟨(R u79 Z334 79),(R u85 Z1487 85),(R u62 (R u14 Z2345 14) 62),Z3489⟩,⟨(R u92 (R u76 Z607 76) 92),Z1788,(R u114 Z2589 114),Z3983⟩,⟨Z957,(R u37 Z1969 37),(R u120 Z2838 120),Z4084⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1221 120),Z2220,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z434 65),(R u79 Z1595 79),Z2390,Z3632⟩,⟨(R u79 Z768 79),(R (R Z1842 u44 44) u164 164),Z2641,Z4004⟩,⟨Z1001,Z2011,(R u120 Z2904 120),Z4107⟩⟩,⟨⟨(R u65 Z127 65),Z1282,Z2263,Z3260⟩,⟨(R u76 Z488 76),(R u37 (R u1 Z1678 1) 37),(R u79 Z2421 79),Z3753⟩,⟨Z830,(R u37 (R Z1888 u5 5) 37),(R u120 Z2679 120),Z4028⟩,⟨(R u21 Z1046 21),(R u120 Z2054 120),(R u121 Z2932 121),Z4130⟩⟩,⟨⟨(R u76 Z176 76),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3325⟩,⟨(R u79 (R u76 Z543 76) 79),(R u114 Z1755 114),Z2472,Z3866⟩,⟨(R u114 Z922 114),(R u37 Z1911 37),(R u101 (R u85 Z2736 85) 101),Z4051⟩,⟨(R u21 Z1080 21),Z2112,(R u121 Z2976 121),(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1108 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3027 121)⟩,⟨(R u76 Z184 76),Z1384,Z2330,Z3357⟩,⟨(R u76 Z548 76),Z1765,Z2483,Z3904⟩,⟨(R u114 Z929 114),(R u101 Z1934 101),(R (R Z2776 u50 50) u56 56),Z4056⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1169 85),Z2188,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z369,(R (R (R Z1550 u78 78) u96 96) u126 126),Z2356,Z3505⟩,⟨(R (R Z644 u5 5) u15 15),Z1801,Z2594,Z3991⟩,⟨Z972,(R Z1983 u167 167),Z2850,Z4091⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1239 57),Z2252,Z3211⟩,⟨(R u65 Z450 65),(R Z1601 u96 96),(R Z2408 u15 15),Z3651⟩,⟨(R u79 Z775 79),Z1850,Z2646,Z4015⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2035 u56 56),(R u120 Z2910 120),Z4114⟩⟩,⟨⟨Z141,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u76 Z2268 76),Z3296⟩,⟨(R u76 Z501 76),Z1712,(R u79 Z2428 79),Z3774⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),(R u120 (R u114 Z2686 114) 120),Z4036⟩,⟨(R u85 Z1061 85),Z2064,(R u121 Z2937 121),Z4138⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1129,Z2150,(R u121 Z3037 121)⟩,⟨Z247,(R u92 Z1424 92),(R u14 Z2336 14),Z3424⟩,⟨(R u79 Z556 79),Z1773,Z2487,Z3909⟩,⟨Z942,(R u101 Z1940 101),(R u114 Z2798 114),Z4062⟩⟩,⟨⟨(R u1 Z44 1),(R u32 Z1190 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨Z401,(R u32 Z1557 32),(R (R Z2379 u78 78) u126 126),Z3521⟩,⟨(R (R Z669 u69 69) u78 78),Z1813,(R (R Z2618 u59 59) u179 179),Z3995⟩,⟨Z984,(R u101 Z1988 101),(R u120 Z2889 120),Z4097⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1251 57),(R u76 Z2256 76),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z466 14),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),Z2413,Z3666⟩,⟨(R u14 Z792 14),Z1869,Z2657,Z4020⟩,⟨(R u92 Z1020 92),Z2046,(R u57 Z2925 57),Z4119⟩⟩,⟨⟨Z160,Z1352,(R u37 Z2284 37),Z3317⟩,⟨Z528,(R Z1737 u50 50),Z2439,Z3817⟩,⟨Z883,(R u101 Z1901 101),(R u120 Z2690 120),Z4040⟩,⟨(R u85 Z1066 85),(R u57 Z2076 57),(R u121 Z2941 121),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1140 21),Z2164,(R u121 Z3041 121)⟩,⟨Z289,(R u92 (R u76 Z1436 76) 92),(R u14 Z2342 14),Z3445⟩,⟨(R u92 (R u76 Z597 76) 92),Z1784,(R u114 Z2583 114),Z3917⟩,⟨Z946,(R u37 Z1959 37),(R Z2829 u56 56),Z4081⟩⟩,⟨⟨(R u65 Z65 65),(R Z1205 u56 56),Z2217,(R u121 Z3150 121)⟩,⟨Z406,(R Z1579 u15 15),Z2385,Z3546⟩,⟨(R u79 Z753 79),Z1822,Z2630,Z3999⟩,⟨Z990,(R u101 Z1998 101),(R u120 Z2896 120),Z4103⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1274 121),Z2260,Z3240⟩,⟨(R u14 Z478 14),(R u37 (R u1 Z1666 1) 37),(R u79 Z2417 79),Z3690⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 Z1875 37),(R u114 Z2676 114),Z4024⟩,⟨(R u92 Z1033 92),(R u120 Z2051 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4126⟩⟩,⟨⟨Z173,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3321⟩,⟨(R u79 (R u76 Z539 76) 79),(R u114 Z1752 114),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨(R Z906 u50 50),(R u37 Z1907 37),(R u37 (R u21 Z2716 21) 37),Z4045⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2100 121),(R u121 Z2945 121),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1157 85),Z2168,(R u92 Z3097 92)⟩,⟨(R u79 Z335 79),(R u85 Z1490 85),(R u62 Z2346 62),Z3491⟩,⟨(R u92 (R u76 Z610 76) 92),Z1796,(R u114 Z2590 114),Z3984⟩,⟨Z959,(R u37 Z1970 37),(R u120 Z2839 120),Z4085⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1224 120),Z2221,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z437 65),(R u79 Z1596 79),Z2394,Z3635⟩,⟨(R u79 Z771 79),(R (R Z1843 u44 44) u164 164),Z2642,Z4007⟩,⟨Z1002,Z2016,(R u120 Z2906 120),Z4108⟩⟩,⟨⟨(R u65 Z128 65),Z1288,(R u76 Z2264 76),Z3261⟩,⟨(R u76 Z489 76),(R u101 (R u65 Z1692 65) 101),(R u79 Z2424 79),Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),(R u120 Z2680 120),Z4029⟩,⟨(R u21 Z1048 21),Z2055,(R u121 Z2933 121),Z4132⟩⟩,⟨⟨(R u76 Z178 76),(R u92 Z1369 92),(R u101 Z2320 101),Z3326⟩,⟨(R u79 (R u76 Z544 76) 79),Z1756,Z2475,Z3868⟩,⟨(R u114 Z924 114),(R u37 Z1912 37),(R u101 (R u85 Z2742 85) 101),Z4052⟩,⟨(R u21 Z1082 21),Z2117,(R u121 (R u114 Z2980 114) 121),(R u21 Z1082 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1109 85),(R (R Z2142 u58 58) u170 170),(R u121 Z3028 121)⟩,⟨(R u76 Z185 76),Z1393,(R u62 Z2332 62),Z3359⟩,⟨(R u79 Z551 79),Z1770,Z2484,Z3906⟩,⟨Z930,(R u101 Z1936 101),(R u120 (R u114 Z2791 114) 120),Z4058⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1171 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z372,(R (R (R Z1552 u78 78) u96 96) u126 126),Z2366,Z3506⟩,⟨(R u79 Z656 79),Z1808,Z2613,Z3992⟩,⟨Z980,(R u101 Z1985 101),Z2858,Z4092⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1242 57),(R u76 Z2253 76),Z3226⟩,⟨Z455,(R u32 Z1614 32),Z2409,Z3661⟩,⟨(R u79 Z776 79),Z1865,Z2647,Z4016⟩,⟨(R (R Z1015 u28 28) u148 148),Z2042,(R u120 Z2911 120),Z4115⟩⟩,⟨⟨Z148,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u76 Z2269 76),(R u120 Z3298 120)⟩,⟨Z505,Z1723,Z2429,Z3810⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),(R u114 Z2687 114),Z4037⟩,⟨(R u85 Z1062 85),(R u57 Z2067 57),(R u121 Z2938 121),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1130 21),Z2152,(R u121 Z3038 121)⟩,⟨(R Z270 u5 5),(R u92 (R u76 Z1428 76) 92),(R u62 (R u14 Z2339 14) 62),Z3425⟩,⟨(R u79 Z557 79),Z1774,Z2488,Z3911⟩,⟨Z943,(R u101 Z1941 101),Z2806,Z4064⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1193 32),Z2201,(R u57 Z3124 57)⟩,⟨Z403,(R u32 Z1558 32),(R (R Z2381 u78 78) u126 126),Z3522⟩,⟨(R u14 Z684 14),Z1814,(R (R Z2619 u59 59) u179 179),Z3996⟩,⟨Z985,(R u101 Z1995 101),(R u120 Z2890 120),Z4098⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1265 121),Z2257,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z469,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2414,Z3668⟩,⟨(R u32 (R u14 Z793 14) 32),Z1870,Z2667,Z4021⟩,⟨Z1021,(R u120 Z2047 120),(R u57 Z2926 57),Z4121⟩⟩,⟨⟨(R Z162 u12 12),Z1353,(R u101 Z2304 101),Z3318⟩,⟨Z532,Z1749,Z2444,Z3820⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),(R u120 Z2692 120),Z4041⟩,⟨(R u85 Z1068 85),(R u57 Z2080 57),(R u121 Z2942 121),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1142 21),Z2165,Z3052⟩,⟨(R (R Z298 u69 69) u78 78),(R u92 (R u76 Z1440 76) 92),(R u62 Z2343 62),Z3446⟩,⟨(R u92 (R u76 Z601 76) 92),Z1785,(R u114 Z2586 114),Z3981⟩,⟨Z954,(R u37 Z1960 37),(R Z2830 u56 56),Z4082⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1215 120),Z2218,(R Z3155 u126 126)⟩,⟨(R u1 Z408 1),(R u79 Z1591 79),Z2387,Z3610⟩,⟨(R u79 Z760 79),(R (R Z1839 u44 44) u164 164),Z2636,Z4000⟩,⟨Z992,(R u101 Z2000 101),(R u120 Z2899 120),Z4104⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1277 121),Z2261,Z3258⟩,⟨Z479,(R u37 (R u1 Z1672 1) 37),(R u79 Z2418 79),Z3694⟩,⟨(R u79 Z812 79),(R u37 Z1878 37),(R u114 Z2677 114),Z4025⟩,⟨Z1038,Z2052,(R u121 Z2930 121),Z4127⟩⟩,⟨⟨Z174,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2313 101),Z3322⟩,⟨(R u76 Z541 76),Z1753,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3825⟩,⟨(R Z908 u50 50),(R u37 Z1908 37),(R u37 (R u21 Z2719 21) 37),Z4047⟩,⟨Z1076,(R u121 Z2102 121),(R u121 (R u114 Z2974 114) 121),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1166 85),Z2169,(R u92 Z3098 92)⟩,⟨(R u79 Z344 79),(R u85 Z1493 85),(R u14 Z2347 14),Z3495⟩,⟨(R u92 (R u76 Z611 76) 92),Z1797,(R u114 Z2591 114),Z3985⟩,⟨Z962,(R u37 Z1971 37),(R u120 Z2840 120),Z4086⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1227 120),Z2222,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z440 65),Z1597,Z2399,Z3639⟩,⟨(R u79 Z772 79),(R (R Z1844 u44 44) u164 164),Z2643,Z4008⟩,⟨(R (R Z1010 u28 28) u148 148),Z2022,(R u120 Z2907 120),Z4109⟩⟩,⟨⟨(R u65 Z129 65),Z1296,(R u76 Z2265 76),Z3262⟩,⟨Z495,(R u101 (R u65 Z1698 65) 101),Z2425,Z3757⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),Z2681,Z4031⟩,⟨(R u21 Z1049 21),(R u120 Z2056 120),(R u121 Z2934 121),Z4134⟩⟩,⟨⟨Z180,(R u92 Z1372 92),(R u101 Z2322 101),Z3327⟩,⟨(R u79 (R u76 Z545 76) 79),(R u114 Z1757 114),Z2476,Z3900⟩,⟨(R u114 Z925 114),(R u37 Z1913 37),(R u101 (R u85 Z2745 85) 101),Z4053⟩,⟨(R u21 Z1083 21),Z2135,(R u121 (R u114 Z2981 114) 121),(R u21 Z1083 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
