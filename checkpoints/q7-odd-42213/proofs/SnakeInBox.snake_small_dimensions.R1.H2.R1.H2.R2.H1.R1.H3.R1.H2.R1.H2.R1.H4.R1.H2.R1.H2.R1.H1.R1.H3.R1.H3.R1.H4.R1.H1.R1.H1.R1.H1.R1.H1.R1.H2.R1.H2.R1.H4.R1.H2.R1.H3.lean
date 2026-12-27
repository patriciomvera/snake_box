import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2736124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131953475846196) (lf 57349) (lf 57349)) (lf 128104984289447) (lf 1695939) (lf 2023651)) (node (node (lf 1207006484530044932) (lf 138554572243056) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12819226791) (lf 1810581) (lf 3162371)) (node (lf 10256632912558071889926) (lf 30239925518358) (lf 59380406698020) (lf 3211591)) (node (lf 1351717) (lf 140200551833775) (lf 132507057627309) (lf 11274616856))) (node (node (node (lf 873787397950718084) (lf 786499) (lf 873787397950718084) (lf 873787397950718084)) (lf 385069) (lf 15906480325) (lf 8389615675)) (node (lf 2951623176328392572936) (lf 7583703081) (lf 8255168603) (lf 3326221)) (node (lf 12684894363) (lf 12416630964) (lf 60480052543558) (lf 3162451)) (node (lf 125905424130181) (lf 680003) (lf 110620845065368920025317422) (lf 12080021539))) (node (node (node (lf 7231862348606289805445) (lf 786518) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064430754) (lf 14966989007) (lf 68727664902236)) (node (lf 1204243) (lf 3959857203) (lf 2072797) (lf 3326245)) (node (lf 14966595739) (lf 16845856923) (lf 16175145191) (lf 3342701)) (node (lf 88858040197222780681601030) (lf 13758931077) (lf 1974385) (lf 876579))) (node (node (node (lf 1122313) (lf 15301697636) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 16174948559) (lf 69827176546366)) (node (lf 1243022085866012676) (lf 32988906012692) (lf 53332690051153) (lf 3227955)) (node (lf 999903581216882830) (lf 16980091061) (lf 1941613) (lf 92368640737296)) (node (lf 1384489) (lf 1712325) (lf 141303419314385) (lf 125355600674856)))) (node (node (node (node (lf 286727) (lf 13087719478) (lf 286727) (lf 286727)) (lf 97318121808009) (lf 1053962173398220994) (lf 2056403)) (node (lf 11610988677) (lf 8781505959783715618958) (lf 52232641470487) (lf 3252619)) (node (lf 18143619768341) (lf 135802505339063) (lf 130307497681061) (lf 3162443)) (node (lf 55528894308389) (lf 4228358193) (lf 8855504637150434525356) (lf 1597464))) (node (node (node (lf 4630585349) (lf 15435874371) (lf 4630585349) (lf 4630585349)) (lf 483375) (lf 1695823) (lf 17114833147)) (node (lf 97316511015053) (lf 97318524493969) (lf 14967070875) (lf 3227925)) (node (lf 14832607387) (lf 4228358203) (lf 495452590436827174) (lf 3277149)) (node (lf 6641602578041397330052) (lf 1728707) (lf 132507192058063) (lf 548899))) (node (node (node (lf 4764803079) (lf 1925206) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 13893165199) (lf 68726725247036)) (node (lf 3422740499) (lf 3959840787) (lf 69825498701915) (lf 3260711)) (node (lf 12819062935) (lf 8389107771) (lf 132506789388457) (lf 3285391)) (node (lf 96218610196615) (lf 56630687883271) (lf 62129722499121) (lf 16107044899))) (node (node (node (lf 13745036271621) (lf 139653278580836) (lf 13745036271621) (lf 13745036271621)) (lf 4228259887) (lf 14027432081) (lf 141304358887615)) (node (lf 12147925125) (lf 103916265447589) (lf 53332622934096) (lf 3277117)) (node (lf 6509830169) (lf 4228341815) (lf 68727060930637) (lf 13087408144)) (node (lf 26940786647049) (lf 1712265) (lf 8892402629997261095088) (lf 131952670539816)))) (node (node (node (node (lf 1106053) (lf 126456051843126) (lf 1106053) (lf 1106053)) (lf 101716705222793) (lf 7315529805) (lf 1728691)) (node (lf 9731956871) (lf 3288719377) (lf 51682885648406) (lf 3326211)) (node (lf 13745371906056) (lf 135801968320663) (lf 1062977070778040484) (lf 3293515)) (node (lf 88253503491431971867082756) (lf 34088887386144) (lf 69826572574823) (lf 15435874328))) (node (node (node (lf 4630814725) (lf 1597547) (lf 4630814725) (lf 4630814725)) (lf 1433773) (lf 6375989319) (lf 17114816699)) (node (lf 114910844559501) (lf 132503030833321) (lf 68725987057741) (lf 3211543)) (node (lf 12684796045) (lf 4228341811) (lf 9076870068535266394278) (lf 3211615)) (node (lf 1368103) (lf 1459221259950268482) (lf 132507191861423) (lf 704547))) (node (node (node (lf 10134560903) (lf 15301640288) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 1712209) (lf 1153060609606779068)) (node (lf 10403094675) (lf 12148170899) (lf 69825364451415) (lf 3195179)) (node (lf 12819030159) (lf 8389107757) (lf 893035) (lf 3187075)) (node (lf 127004935774343) (lf 13893165191) (lf 62129655382064) (lf 17046683683))) (node (node (node (lf 9740061023700435124228) (lf 138553901154406) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449468967) (lf 6107619411) (lf 9445881521099733975230)) (node (lf 1237015) (lf 846777897163571348) (lf 1859683) (lf 3326271)) (node (lf 303139) (lf 8523341871) (lf 110016382146554406048989228) (lf 126453501706256)) (node (lf 26391030841352) (lf 745549) (lf 1007715) (lf 12080144436)))) (node (node (node (node (lf 1335431) (lf 138550679928886) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 6241755149) (lf 16577781943)) (node (lf 13892706439) (lf 3288702993) (lf 6376104027) (lf 3227913)) (node (lf 1532059) (lf 9076626847213796245654) (lf 1892455) (lf 3244369)) (node (lf 95119098552453) (lf 4026925088) (lf 69826572574767) (lf 16912449560))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 6375989263) (lf 68727732019293)) (node (lf 7674638247921714299016) (lf 1080961229026328744) (lf 1810651) (lf 3178789)) (node (lf 990895282853200012) (lf 12685107355) (lf 9076870067985174806694) (lf 3178861)) (node (lf 56628540153895) (lf 1876165) (lf 140203773255855) (lf 15301640227))) (node (node (node (lf 11208417415) (lf 16107044960) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 53331750395921) (lf 69827243663455)) (node (lf 1220629) (lf 33538661834789) (lf 12913288357382577635406) (lf 3326251)) (node (lf 999887088542466190) (lf 139100906021045) (lf 1941739) (lf 3342715)) (node (lf 127005875298439) (lf 1630405) (lf 141303419347177) (lf 11274838056))) (node (node (node (lf 92918464454789) (lf 16912449643) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 1728659) (lf 141304359002353)) (node (lf 47830433718279) (lf 1499191) (lf 8634112179769926238370) (lf 3227973)) (node (lf 1351843) (lf 12819325111) (lf 132507057823949) (lf 138548129792016)) (node (lf 92919941079177) (lf 12175328519692063703106) (lf 811059) (lf 125356405981236))))) (node (node (node (node (node (lf 155653) (lf 138550545711156) (lf 155653) (lf 155653)) (lf 101716168335497) (lf 1925327) (lf 2023635)) (node (node (lf 9731940485) (lf 139654083887216) (lf 9731940485) (lf 9731940485)) (lf 16040452263) (lf 1613973) (lf 3187075)) (node (lf 10256777044238822162438) (lf 34088551759894) (lf 55531914428452) (lf 3227975)) (node (lf 29140078370853) (lf 17114325175) (lf 139104127590605) (lf 12080021528))) (node (node (node (lf 1089541) (lf 1597536) (lf 1089541) (lf 1089541)) (lf 368675) (lf 15906611405) (lf 8523833435)) (node (lf 2951695242168969052172) (lf 62125695639569) (lf 6376087579) (lf 3211535)) (node (lf 10403094669) (lf 12416630952) (lf 60480052543526) (lf 3277139)) (node (lf 99517413499013) (lf 811075) (lf 110621361578709332567638062) (lf 12080930868))) (node (node (node (lf 1105927) (lf 15301640278) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 16040730831) (lf 68727664902204)) (node (lf 1543675923) (lf 3557187603) (lf 16980353229) (lf 3162407)) (node (lf 10805764239) (lf 9224227824150620029082) (lf 132506789404841) (lf 3162479)) (node (lf 88859811084653856798556166) (lf 15369543813) (lf 62129856946257) (lf 1925155))) (node (node (node (lf 13745036271623) (lf 15772450916) (lf 13745036271623) (lf 13745036271623)) (lf 15906218125) (lf 14027448465) (lf 69827176415294)) (node (lf 12147925139) (lf 29140413874196) (lf 53332690051105) (lf 3277107)) (node (lf 1318945) (lf 16980091053) (lf 68727060930661) (lf 98965710602256)) (node (lf 26940786663461) (lf 1908933) (lf 141303419314353) (lf 126455112319016)))) (node (node (node (node (lf 548871) (lf 12214517814) (lf 548871) (lf 548871)) (lf 128104984289445) (lf 1679437) (lf 2056371)) (node (lf 13758472325) (lf 1450033) (lf 47834326425623) (lf 3260675)) (node (lf 13745439023113) (lf 101717107859607) (lf 130307766132901) (lf 3195211)) (node (lf 55528088969221) (lf 4228358177) (lf 9298240007368015970476) (lf 704536))) (node (node (node (lf 1409392645) (lf 15436636262) (lf 1409392645) (lf 1409392645)) (lf 876591) (lf 5436465223) (lf 16980599003)) (node (lf 97316511015049) (lf 132503030849705) (lf 9224371956933029675162) (lf 3277077)) (node (lf 10805747853) (lf 4094124083) (lf 131407143297191) (lf 3293533)) (node (lf 8412490009117514285188) (lf 1859779) (lf 132507192058031) (lf 1597475))) (node (node (node (lf 2617434119) (lf 16107044950) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 16040845519) (lf 141304224653533)) (node (lf 5570224147) (lf 92484965266054652776169490) (lf 53332690001999) (lf 3309863)) (node (lf 14966546583) (lf 68723570860085) (lf 15638241449) (lf 3309935)) (node (lf 127005338443943) (lf 12027664488512300269574) (lf 62129789829200) (lf 16107462768))) (node (node (node (lf 22541666164741) (lf 15435915366) (lf 22541666164741) (lf 22541666164741)) (lf 7449485359) (lf 132505178579089) (lf 140204578824383)) (node (lf 1220741) (lf 101716973625493) (lf 53332622934048) (lf 3211583)) (node (lf 6509830161) (lf 8523341883) (lf 68727060930605) (lf 9664380944)) (node (lf 216195324652584968) (lf 1908873) (lf 9445818464107209818288) (lf 138549740404776)))) (node (node (node (node (lf 1335429) (lf 12214689846) (lf 1335429) (lf 1335429)) (lf 128105521225897) (lf 6241755205) (lf 1126035161941164210)) (node (lf 113809185431687) (lf 7583703087) (lf 47834259308566) (lf 3350935)) (node (lf 17593863946248) (lf 7010591510958326464662) (lf 1044961022799544484) (lf 3342667)) (node (lf 88255274378863047984037892) (lf 4161241136) (lf 62129856897103) (lf 876568))) (node (node (node (lf 2508919334607006007301) (lf 1925315) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1417379) (lf 7449731143) (lf 16846119099)) (node (lf 97317584773257) (lf 132503030833297) (lf 1567305453124927564) (lf 3227927)) (node (lf 846764701211852940) (lf 8254906427) (lf 8781695141208057757862) (lf 3318163)) (node (lf 30239724216359) (lf 1459208065340948484) (lf 140203773452495) (lf 1335382))) (node (node (node (lf 11208302727) (lf 15435874400) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 62128917192783) (lf 1139548160517701820)) (node (lf 14161191059) (lf 12550856883) (lf 69825364418639) (lf 3244331)) (node (lf 14966513807) (lf 68723570810925) (lf 909419) (lf 3219847)) (node (lf 100617059360903) (lf 15503777927) (lf 141303419363565) (lf 17046986878))) (node (node (node (lf 92918464454791) (lf 139653412798566) (lf 92918464454791) (lf 92918464454791)) (lf 4228243471) (lf 5839151123) (lf 9445881521099197104318)) (node (lf 30238247673875) (lf 828761849185206420) (lf 6913040483) (lf 3350935)) (node (lf 319523) (lf 69823216705591) (lf 110016824881924623630434348) (lf 9664552976)) (node (lf 26391030824968) (lf 876621) (lf 1007699) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 139650191573046) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 14832771277) (lf 2056315)) (node (lf 13892968591) (lf 7583703085) (lf 6241869907) (lf 3260681)) (node (lf 1794203) (lf 9076653869361651826838) (lf 61029808365639) (lf 3260753)) (node (lf 125905692598437) (lf 1597507) (lf 69826438291535) (lf 17046683672))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 7449731087) (lf 68727732019261)) (node (lf 7674638256168252850316) (lf 1080961229026328720) (lf 16980353243) (lf 3195173)) (node (lf 990895282450497676) (lf 16845873339) (lf 132506789404901) (lf 3195245)) (node (lf 56627600613383) (lf 1613957) (lf 8855513644349823500462) (lf 15302156388))) (node (node (node (lf 13355901063) (lf 16912449632) (lf 13355901063) (lf 13355901063)) (lf 12684992677) (lf 62128917192721) (lf 69827243532351)) (node (lf 29138736029715) (lf 29140480991253) (lf 17114587355) (lf 3178801)) (node (lf 999903581619568790) (lf 16980091067) (lf 1958123) (lf 9663873040)) (node (lf 6715398561535624495238) (lf 15637995717) (lf 141303419347153) (lf 13087604776))) (node (node (node (lf 9731907717) (lf 16913358972) (lf 9731907717) (lf 9731907717)) (lf 12819243183) (lf 1810643) (lf 17249059068)) (node (lf 47832447000599) (lf 34638307581975) (lf 1876069) (lf 3293509)) (node (lf 1368227) (lf 140200551866551) (lf 132507057823917) (lf 139647641436176)) (node (lf 128104447402149) (lf 1695949) (lf 679987) (lf 126455917625396))))) (node (node (node (node (node (lf 286725) (lf 139650057355316) (lf 286725) (lf 286725)) (lf 128105521160359) (lf 1794243) (lf 2023603)) (node (node (lf 11611021453) (lf 139654889193596) (lf 11611021453) (lf 11611021453)) (lf 16040583343) (lf 120960373522580) (lf 3195139)) (node (lf 12282159251) (lf 101717107957927) (lf 486444291670442020) (lf 3293511)) (node (lf 55528357437477) (lf 17114325167) (lf 139104127590573) (lf 12214255640))) (node (node (node (lf 1409359877) (lf 15301640259) (lf 1409359877) (lf 1409359877)) (lf 483373) (lf 15906480269) (lf 8523833403)) (node (lf 2951695242168969052168) (lf 7583703057) (lf 14967087323) (lf 3326223)) (node (lf 12684845197) (lf 12416614568) (lf 56631426072614) (lf 3342675)) (node (lf 125906229502117) (lf 1614019) (lf 110621361574202983892762670) (lf 12214255651))) (node (node (node (lf 1543577607) (lf 15435874390) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 14966972615) (lf 68727664771132)) (node (lf 3422724115) (lf 3959873587) (lf 1826911) (lf 3211559)) (node (lf 14966595735) (lf 1548349) (lf 15638257833) (lf 3211631)) (node (lf 88859811120685952352403462) (lf 1630279) (lf 62129856946225) (lf 1335403))) (node (node (node (lf 22541129293831) (lf 131956697071716) (lf 22541129293831) (lf 22541129293831)) (lf 1433647) (lf 132505178595473) (lf 69826371108926)) (node (lf 1220755) (lf 32988905898004) (lf 53332689952801) (lf 3309875)) (node (lf 2214797329) (lf 1135011022429913260) (lf 62129722662989) (lf 100065222246416)) (node (lf 22542605918217) (lf 1613961) (lf 9445818464107210014928) (lf 11275165736)))) (node (node (node (node (lf 548883) (lf 12214599734) (lf 548883) (lf 548883)) (lf 101716168319113) (lf 5436448837) (lf 1859795)) (node (lf 13758734477) (lf 3288719401) (lf 52232641372183) (lf 3293443)) (node (lf 18143619751945) (lf 135802102669463) (lf 130307497435301) (lf 3244363)) (node (lf 55528894341157) (lf 4228259873) (lf 9298226494919463764140) (lf 786456))) (node (node (node (lf 2483200005) (lf 876611) (lf 2483200005) (lf 2483200005)) (lf 876603) (lf 6376005711) (lf 16980598971)) (node (lf 97316510998665) (lf 132503030849681) (lf 1810525) (lf 3293461)) (node (lf 14832377997) (lf 4094124059) (lf 135805189808295) (lf 3342685)) (node (lf 8412526037914533249156) (lf 1613893) (lf 140203907735759) (lf 1335363))) (node (node (node (lf 4764917767) (lf 16912449622) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 16040714383) (lf 1153060609606910172)) (node (lf 3025491222364862709779) (lf 12282405043) (lf 69825498701911) (lf 3326247)) (node (lf 12819062927) (lf 4094074925) (lf 16175145129) (lf 3342703)) (node (lf 100616656707719) (lf 12027736546106338197510) (lf 62129789829168) (lf 16912449571))) (node (node (node (lf 22541666230281) (lf 15772467302) (lf 22541666230281) (lf 22541666230281)) (lf 4228243495) (lf 16174948497) (lf 9445881521099734106334)) (node (lf 1482901) (lf 103915996881045) (lf 53332622835744) (lf 3277119)) (node (lf 1319057) (lf 4228309039) (lf 68726792429645) (lf 9664462864)) (node (lf 26391030841380) (lf 1044949476048404616) (lf 9445818464106941382832) (lf 139649252048936)))) (node (node (node (node (lf 1597573) (lf 15772074038) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 7315497029) (lf 17114783975)) (node (lf 11745239183) (lf 62125695688721) (lf 51682885550102) (lf 3178761)) (node (lf 17593863929864) (lf 9076653869361651925158) (lf 1062975421309026468) (lf 3178833)) (node (lf 88255274414894044026257412) (lf 4161241120) (lf 62129856897071) (lf 1925144))) (node (node (node (lf 10000343173) (lf 16107044931) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 5302181903) (lf 9372081034554964132026)) (node (lf 6493974569610265067656) (lf 132503030800529) (lf 1567320846287716428) (lf 3277079)) (node (lf 990879889287708812) (lf 12819341499) (lf 9076843046387410583718) (lf 3228003)) (node (lf 56628003282983) (lf 1679557) (lf 140203773452463) (lf 786467))) (node (node (node (lf 13355786375) (lf 876640) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 53331750412305) (lf 1153060608667254972)) (node (lf 14161207443) (lf 12282388627) (lf 12913153249393756520526) (lf 3260715)) (node (lf 14966841495) (lf 11658900734477227950124) (lf 876643) (lf 3277179)) (node (lf 127005875364007) (lf 1035941177349128326) (lf 132507192107217) (lf 98967321215016))) (node (node (node (lf 9731907719) (lf 16107044971) (lf 9731907719) (lf 9731907719)) (lf 7449600047) (lf 12470404365078690807826) (lf 9445881518900173848766)) (node (lf 47830433718291) (lf 846776247694688404) (lf 106993846205060452603936802) (lf 3178821)) (node (lf 417827) (lf 69823216672815) (lf 110016824868412175078228012) (lf 15771762704)) (node (lf 97318121824421) (lf 745551) (lf 1007667) (lf 12080300084)))) (node (node (node (node (lf 1335443) (lf 704579) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 15906513101) (lf 8523849851)) (node (lf 1187857) (lf 62125695672337) (lf 8255152219) (lf 3293449)) (node (lf 12550627475) (lf 9076653868811560468630) (lf 56631493189671) (lf 3293521)) (node (lf 99517145063557) (lf 565315) (lf 69826438291503) (lf 11274616867))) (node (node (node (lf 11074183301) (lf 17046683715) (lf 11074183301) (lf 11074183301)) (lf 1925295) (lf 4058707078566841466894) (lf 68727731888189)) (node (lf 7674638256168252850312) (lf 1466419) (lf 16980353229) (lf 3227941)) (node (lf 990895282853150860) (lf 16845889723) (lf 15638257893) (lf 3244397)) (node (lf 56628540203047) (lf 15369543813) (lf 9372026984762365821102) (lf 15435874339))) (node (node (node (lf 13356032135) (lf 17046683744) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 12396644407632502292496) (lf 69826438225983)) (node (lf 29138736029701) (lf 33538661720085) (lf 17114587343) (lf 3211569)) (node (lf 999903581619568782) (lf 12685058221) (lf 1925347) (lf 9663963152)) (node (lf 8486322024707362447522) (lf 1712327) (lf 141303419347121) (lf 11274993704))) (node (node (node (lf 11342520453) (lf 17046683755) (lf 11342520453) (lf 11342520453)) (lf 11879702671) (lf 1728661) (lf 17249059056)) (node (lf 47832446984211) (lf 34088551858214) (lf 59930162520101) (lf 3342661)) (node (lf 1466531) (lf 17114325179) (lf 139104396091597) (lf 286744)) (node (lf 101716705222823) (lf 1679555) (lf 67076786634802) (lf 12080472116))))) (node (node (node (node (node (lf 155655) (lf 12214362166) (lf 155655) (lf 155655)) (lf 101716705222821) (lf 1925339) (lf 2056419)) (node (lf 13758505101) (lf 16040452239) (lf 52232641470535) (lf 3227907)) (node (lf 12282159239) (lf 105015777091735) (lf 59380406452260) (lf 3342663)) (node (lf 29139809902597) (lf 1144019321196298414) (lf 139104127393965) (lf 548888))) (node (node (node (lf 2483101701) (lf 15302418532) (lf 2483101701) (lf 2483101701)) (lf 385059) (lf 8707854109071898083468) (lf 114248139091603012690067514)) (node (lf 2951695242168969035784) (lf 91882494582086001678942224) (lf 16846135515) (lf 3178773)) (node (lf 14832328845) (lf 1531963) (lf 60480052314150) (lf 3178845)) (node (lf 125906229436549) (lf 1630403) (lf 140203907735783) (lf 12215148598))) (node (node (node (lf 2617319431) (lf 876630) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 16040714439) (lf 563017030879117372)) (node (lf 5570207763) (lf 3691405331) (lf 53332690034775) (lf 3227943)) (node (lf 10403111055) (lf 4094124085) (lf 16175145189) (lf 3244399)) (node (lf 100617059377319) (lf 56630687948871) (lf 62129856716849) (lf 1925283))) (node (node (node (lf 22541666164743) (lf 138553766936676) (lf 22541666164743) (lf 22541666164743)) (lf 3288719399) (lf 16174948557) (lf 141304358887647)) (node (lf 12147925139) (lf 99517816152213) (lf 53332555735073) (lf 3178813)) (node (lf 53328528744465) (lf 1564735) (lf 62129722662957) (lf 9664225296)) (node (lf 26940786663433) (lf 1908945) (lf 9445818464107210014896) (lf 15771959336)))) (node (node (node (node (lf 9518817198302440767492) (lf 125356540198966) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521160357) (lf 6241787981) (lf 1859763)) (node (lf 1216014783430647814) (lf 62125695688745) (lf 51682885648454) (lf 3318163)) (node (lf 17593863946260) (lf 105015642742935) (lf 1062977070778040516) (lf 3260747)) (node (lf 55528894275589) (lf 4094042145) (lf 1957999) (lf 15301640216))) (node (node (node (lf 4630683653) (lf 1925187) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 7449747535) (lf 17114816731)) (node (lf 114908697043081) (lf 97318390276241) (lf 68725987057755) (lf 3326229)) (node (lf 14832607393) (lf 8254890043) (lf 9076870068535266394310) (lf 3162463)) (node (lf 8412526040113556504708) (lf 55530505150469) (lf 140203907735727) (lf 1597603))) (node (node (node (lf 4765048839) (lf 17046683734) (lf 4765048839) (lf 4765048839)) (lf 4094009357) (lf 8781650092566125265038) (lf 1153060609606910140)) (node (lf 10134659219) (lf 12550840499) (lf 69825498701903) (lf 3162411)) (node (lf 14966841499) (lf 8389107765) (lf 1925227) (lf 3252619)) (node (lf 127005875314855) (lf 15503843527) (lf 62129789599792) (lf 16912769148))) (node (node (node (lf 9739988966106397196292) (lf 131956831289446) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3154436111) (lf 1728595) (lf 9445881521099734106302)) (node (lf 12147925125) (lf 846777897163571364) (lf 53332488618016) (lf 3309887)) (node (lf 1335331) (lf 8523341879) (lf 68726792429613) (lf 125353990062096)) (node (lf 22542538801160) (lf 647245) (lf 9445818463007429755056) (lf 100067638165556)))) (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 7315628109) (lf 17114783927)) (node (lf 13892722831) (lf 3288703017) (lf 1794139) (lf 3211529)) (node (lf 1269907) (lf 9076653869361651925142) (lf 1062977070777794724) (lf 3211601)) (node (lf 99517413531813) (lf 4161142816) (lf 69826572574799) (lf 16107044888))) (node (node (node (lf 11074084997) (lf 16107724912) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 7449862223) (lf 2072701)) (node (lf 7674566190327676371080) (lf 797232803100295312) (lf 16980353243) (lf 3293463)) (node (lf 990895282853200020) (lf 12685107379) (lf 9076870068535266164902) (lf 3342691)) (node (lf 30239321546759) (lf 15369609413) (lf 131407143362735) (lf 1335392))) (node (node (node (lf 11208351879) (lf 1925216) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 62128917192781) (lf 2089087)) (node (lf 7748434236364146507923) (lf 1482805) (lf 12913288357932669026382) (lf 3309867)) (node (lf 855771900466610318) (lf 12685107381) (lf 1007723) (lf 3309947)) (node (lf 127005338427527) (lf 14027382981) (lf 141303419363561) (lf 100066832859176))) (node (node (node (lf 11342520455) (lf 16108052592) (lf 11342520455) (lf 11342520455)) (lf 4058562945784431820814) (lf 1794259) (lf 9408965512754617893054)) (node (lf 30238247673863) (lf 846777897163456660) (lf 15504023779) (lf 3195205)) (node (lf 811043) (lf 11732696719070832541742) (lf 139104396091621) (lf 131951059927056)) (node (lf 101716168335525) (lf 745539) (lf 811091) (lf 12080382004)))) (node (node (node (node (lf 1597587) (lf 1597526) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 14027432077) (lf 8389615707)) (node (lf 44533509398537) (lf 3288670225) (lf 6376087635) (lf 3326217)) (node (lf 14698373275) (lf 101717107974313) (lf 61029808136231) (lf 3342673)) (node (lf 125906229469349) (lf 581699) (lf 69826438094895) (lf 11275624488))) (node (node (node (lf 13221798021) (lf 17047249022) (lf 13221798021) (lf 13221798021)) (lf 1925307) (lf 14027448519) (lf 68726792364093)) (node (lf 7674638256168252833928) (lf 3691421747) (lf 1810637) (lf 3309861)) (node (lf 10805797007) (lf 12550824091) (lf 128108608659625) (lf 3309933)) (node (lf 56628540137479) (lf 15369609413) (lf 9372022478413690945710) (lf 15436374118))) (node (node (node (lf 7305658333200028598407) (lf 126459138850916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218149) (lf 12396716465226540220432) (lf 69827176546398)) (node (lf 1243006692703223812) (lf 32988906012708) (lf 139652943790286) (lf 3195187)) (node (lf 999903581619536014) (lf 139100905971885) (lf 2056427) (lf 10939924496)) (node (lf 8486285992611741450374) (lf 1630345) (lf 132507057660081) (lf 11275075624))) (node (node (node (lf 11342585993) (lf 17047576702) (lf 11342585993) (lf 11342585993)) (lf 16040468655) (lf 14161584277) (lf 17249042672)) (node (lf 47832446984199) (lf 34088551858198) (lf 59380406698052) (lf 3162439)) (node (lf 1859747) (lf 12819292335) (lf 139104396091565) (lf 1335320)) (node (lf 97318121824393) (lf 1794253) (lf 2056439) (lf 15772057652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x123a313c5570c4d 0x194a443c3c70996 0x222e1a288898982 0xc4e18986050635) (w 0x3a40d1835d05ed 0x223616683168637 0x198a447c61d0cc5 0x15141f648918be6)) (q (w 0x14942fc83009127 0xdd40d982fc912b 0x1ae43698193045e 0x1a0434386830d12) (w 0x183c2984897801e 0x164433048998c0a 0x22762fa82fe9137 0xbfa44fc5fb0921))) (q (q (w 0x18a432648a1857e 0x229618682f09147 0x1fe2364c7490d91 0x229e40088030aee) (w 0x1c2a454c4f30a41 0x18a432848ab8ea6 0x22be1c18312915b 0x22c630b8383062d)) (q (w 0x22ce1dc85770a1d 0x123c45ac5f30cbd 0x22e6314864e916f 0x65c0cf88630481) (w 0xdbc33148bb82f2 0x22fe3588100917b 0xbf2460c60505e1 0xb8a137c27304de)))) (q (q (q (w 0x158432948c3857e 0x10e404748c5895a 0x15dc32a443984e6 0x1a3e34786b6918f) (w 0xfe436b87330e21 0x16bc12046b7845e 0xb4417848c98ab6 0x39c01048cb81ce)) (q (w 0x10d421d88b6919b 0x8bc34986d8886b 0x1b6630b83168877 0x140a467c891091d) (w 0xd8432848d18bf2 0x2356316824091a7 0x1e6a359c74f0d65 0x18a446948d78c52))) (q (q (w 0x186429b48d98982 0xd8417848db839e 0x71c18948dd81da 0x23861bd824091bf) (w 0x238e17a86110909 0x86a472c19f0772 0x1952473c17902f6 0x188c33148e98ac2)) (q (w 0x180c308831891d7 0x23be30b831891db 0x199236bc6d7045d 0x74410e48f18b22) (w 0x111c2df48f38a8a 0x23d621085e48b7f 0x23de2bf82b10bdd 0x233247cc8910921))))) (q (q (q (q (w 0xafc17048cd81de 0x23f630e864491f7 0xbf247fc36f072d 0x62416f490186de) (w 0x12a625484de9207 0x24160af8157088a 0xb92483c3b90a25 0x17d4322490981b2)) (q (w 0x2436266848e9217 0x243e1fc88ab0e89 0x244e1b889118b42 0x22f248ac18103d9) (w 0x246648089178bea 0xbf248dc16d02bd 0x18a4336491d857e 0x1b4c3a78686923f))) (q (q (w 0x97c2c54921801e 0x902491c50f0a26 0x6240f6492586be 0x24a62b085d0924f) (w 0x2492495c4ad0909 0xd3c321492586b2 0x24be2b185d0925b 0x1c32498c2bf05bd)) (q (w 0xe2417e49338e9e 0x24de2f88500926b 0x174249cc2cd05e5 0x12ec255493b8542) (w 0x24fe2c1850e927b 0xd6e1ad83630481 0x1a424a0c1890a05 0xb4406b46918d26)))) (q (q (q (w 0xde412d82408d27 0xb3444682f305e2 0x251616986129287 0x4f24a3c2d30481) (w 0x18ac309494981d2 0x203c2b188169297 0x10fc2c08408929b 0x253e1d385ed0bce)) (q (w 0x25462f682590bc9 0x16324a9c34f0729 0x254a4aac5e512a2 0x18c4120495382d2) (w 0x25661a7839892af 0x3ec24a495b82d2 0x257e15f830092bb 0x190a4aec4cd12b9))) (q (q (w 0x5b43b349618ad6 0x2596150895892c7 0x13b24b3c0f10225 0x1a1c007496988b6) (w 0x10742c646878d12 0x56a344c5e70bda 0x1b4089496b8232 0x25be21d874c92db)) (q (w 0x19024b8c0f1021d 0x251c18b4973882a 0xbba4a3c17b03aa 0xcf43094975859a) (w 0x5ec120894705a6 0x72c120433d83aa 0x25e61b3866092ef 0x1902490c921045d)))))) (q (q (q (q (q (w 0x1b4c117497b8ac2 0x25f62fc82fc8da7 0x13fa4bfc3670ced 0x1c341fc49818be2) (w 0xd741ab82408e1b 0x261626286769307 0x136c4c3c11b0955 0xa8449349898c5e)) (q (w 0x26360b680be9317 0x13b24c7c25b05e1 0x1614288499182d2 0x26562fa86629327) (w 0x1a063418681001d 0x1252341c0fb0925 0x157c4ab499781e2 0x261630d898492af))) (q (q (w 0x18bc4ccc4db0ced 0x267607b81129337 0x267e07880d9021d 0x25ba4d0c6290cdd) (w 0x198c13a85a106d6 0x37408a496f8cbe 0x269607d83009347 0x269e24985fb0601)) (q (w 0xf0c28949a981f6 0x26b62fd84929357 0x19da090c12102c1 0x45c09b41618706) (w 0x26c61528398935f 0x13a24d9c90b05c1 0xf144cb49b5899a 0x26de2fd890c932f)))) (q (q (q (w 0xc5a4dcc4cd09d5 0xacc05d49bb857a 0x26fe1508398937b 0x27063ee84cd0fd9) (w 0x270e23c82d50c25 0x35a4e2c4711219 0x272607289c7822e 0x19da4e5c47905aa)) (q (w 0x46c09b49cd86fa 0x27460688158939f 0x184a4e9c5630c81 0x190a19fc341067e) (w 0xe621a0c56b06a6 0x3c424949d5853e 0xfe4455873093af 0xce619c83649157))) (q (q (w 0x18c40ed837b0ced 0x27321b2c17b0476 0x166432f437b8c62 0x144c2108510939b) (w 0x276e2b085cc93b3 0xb8c4eec5f90a01 0x27862fb852093bf 0x26c0ae49e38926)) (q (w 0x25d401e88a493cb 0x25405e48a5859a 0x27a62c8865e93cf 0x9024f5c0850279) (w 0x13cc29149ed8b6a 0x1bde3a986f693df 0x60417b49f18e2e 0x27d622385bc93e7))))) (q (q (q (q (w 0x27de2cd859d0d6d 0x23324fcc5f70a49 0x13dc29848cd874e 0xc5c14081de93f7) (w 0x149a476c61111da 0x164429149fd8372 0x280630e865e93ff 0x14e2501c5630c85)) (q (w 0xa22502c58f078a 0x75418a4a07812a 0x27e64fc84929413 0x140a505c1190685) (w 0xdc17b4a0d875a 0x193c43d4a0f806a 0x284e02a85349423 0x14d250ac5911401))) (q (q (w 0x1a440074a178c2a 0x286630a85308d23 0x57a50dc61d0c81 0x24405e4a1d812a) (w 0x23861c088e0943f 0xc52510c1a705e5 0xa0418c4a238506 0x904512c2cd111a)) (q (w 0xbca513c5ff0c5a 0xd9c189498f931e 0x16442e64a298362 0x27ce1a289f29457) (w 0x1dda516c58f0ced 0x2232517c2a1053e 0xec09e4a3191c2 0x28d627985249467)))) (q (q (q (w 0x250a51bc61b0ca5 0x185c5184943944a 0x28e604b844e9463 0x28ee3bc82a31101) (w 0x28f62bc83b70a1d 0x255a51fc61d0cc1 0x290633a86710b5e 0x186c17f83670ce1)) (q (w 0x24cc37c4a438bea 0x181c28a493387f2 0xdf43384a458c9a 0x19d2523c9570482) (w 0x6aa339c6730bfe 0x19d60bc803b04ba 0x18d20eec17b03b9 0xe9c1ea46358abe))) (q (q (w 0x16ee2ad85ba87ab 0x76a27cc3ab09f1 0x5ec0ef41db82f6 0x16f62ad85bc83bf) (w 0x162a2c4c5590b11 0x15642c6458b8ab2 0x6ae0bc81aa8b1b 0x6b20d4c1790351)) (q (w 0x5e40d741ad82f2 0x16fe2ad85be835f 0x15d24fac55b13e9 0x15442b945758aa2) (w 0x15c62a885708ae7 0x7120e0c1730381 0x5cc0e141c582e6 0xb2e0ba82ca8387))))))) (q (q (q (q (q (q (w 0xec223ac3a108e9 0xe7c1e543b1873a 0xf361cf83cc8797 0x168a0c8c1710321) (w 0xe741d945a38aa6 0x16962a985a48767 0x13d22d0c5530b41 0x5c40c944f58aaa)) (q (w 0x6560b881948327 0x2292479c07711e5 0x18644a348a5861a 0x253e11b894e928f) (w 0x10d2476c60311d9 0x154c4fb443589a6 0xcf630c833c93ef 0x3a44bc171112d))) (q (q (w 0x1a14007468d8d1a 0x3e345800e8d0b 0x8ba345c6cf045d 0x1b5411746cf8da2) (w 0x1b4637082ca845f 0xb2a36ac6e30595 0x1b9416546df8dbe 0x1b8638483f88597)) (q (w 0xfe2371c70b07f1 0x1c441fc46e58e1e 0xfe638983f88e13 0x11d2385c72308e9) (w 0x1c8423a470f8e4a 0x1c4639a84f488eb 0x189a27ac73709e9 0x1d6431347138eaa)))) (q (q (q (w 0x189e3ab86268e43 0x1bfa361c7510d85 0x1d4439746ff8ea2 0x1c963a887428e47) (w 0x1b82345c7510d15 0x1d4423a46e18ea2 0x1aee3a986ba88eb 0x1a12397c7530e75)) (q (w 0x1d4c36746858ea6 0x1b7e3a986de8d9f 0x1a62371c7530dc5 0x1d3c35446998e9e) (w 0x1af63a786bc8d53 0x1be2363c74f0d8d 0x1d3c38146f98e9e 0x1b463a786d08e07))) (q (q (w 0x1a6a388c74f0e21 0x1d2438d469b8e92 0x3e3a4800e8e37 0x1b92117c749045d) (w 0x1ccc34e46e58e92 0x1ab639986ac8d3b 0x1c1237dc7330df5 0x1ccc38e47058e66)) (q (w 0x1cae399872a8e3b 0x1c22346c7330d19 0x1bcc37847098e66 0x1a9637986a48de3) (w 0x1b32360c6f30d81 0x1bcc34f46cd8de6 0x1abe37986ae8d3f 0x82350c6f30d41))))) (q (q (q (q (w 0x100401046f39066 0xea61d480208803 0x821d2c3a50041 0x20c401047338f56) (w 0xe6e1cd80208e6b 0x821d3c3a70041 0xff401043ab8756 0x1016202802087fb)) (q (w 0x8239bc7db0041 0x20ec010473b904e 0x1d2641f80208e87 0x823a7c8370041) (w 0x20240104751903e 0x1d5641580208ea7 0x823abc7890041 0x1fcc01047599046))) (q (q (w 0x863b480208f13 0x102200fc01f0811 0x5420447698f5e 0x6e00d8408802b) (w 0x1bca204c7c70ed1 0x5fc27c46f38f8e 0x1cce0b7873289f3 0xe6a39ac7c50e69)) (q (w 0x5fc1d5439b8f5a 0x13d60bb84f48757 0x1cda388c1770e21 0x1eec39d47378f3e) (w 0x1d0e3e787428e77 0x1d3a3a4c7d30e91 0x1ecc3a8474f8f96 0x1d4e3d387528ea3)))) (q (q (q (w 0x1d5a3aac7bf0ea9 0x1edc3ac47578efe 0x1da63d187888eb3 0xc4a010c75f0041) (w 0x17e4171475f928e 0x1eae0c489de8f13 0xb7a3d7c1890a0d 0x24823edc18911a2)) (q (w 0x61c3f9c2c30582 0x6aa404c2e505c2 0x207e179898f006e 0x14d2411c9dd05bd) (w 0x20ae0e788278c32 0x1624418c2610ca1 0x86c12981ae9067 0x20de0e8854511e6))) (q (q (w 0x1ada41dc8e10db1 0x140c2a88249082a 0xa941cb483f8a02 0x23ce0ce82f291a3) (w 0x20cc3264947859a 0x169c2a188989067 0x29261d684fe93bf 0x169c525c1cf0a61)) (q (w 0x293e03681f2949b 0x13043284a518546 0x29561d6848494a7 0x240a52bc16912c9) (w 0x198252cca030bea 0x181c30d85390b1e 0x29761a2839894b7 0xeca52fc03d05dd)))))) (q (q (q (q (q (w 0x13fc370818b0dea 0x19d409e4a618a02 0x14042f8864094c7 0x299e22b84ee94cb) (w 0x1954328825911a9 0x6d40dd892091ab 0x29ae314867094d3 0x29b62b0858f0b99)) (q (w 0x604537c1b103d9 0x29ce079868694e3 0xfe2475c4c911d5 0x197a53ac45308ae) (w 0x194a53bca750c46 0x21c17a85890c16 0x29e609e8675010a 0x27ba53dc5650b95))) (q (q (w 0x23142e84a7d8372 0x1bac1bb48c589de 0x2a061678a0a94ff 0x2a0e08982fb03e1) (w 0x2a162a885530b99 0x2a1e0b9817103d9 0x2a26081800f0d69 0x15d2545c74b0b49)) (q (w 0xbfa546c7090e7e 0x2a460798a8f858e 0x23a2549c1c503d9 0x2a5627785d1095a) (w 0x20f427f85611171 0x2a5e1ce83a3104a 0xbfa54cc58f0b9d 0x1840f94a9b8bf6)))) (q (q (q (w 0xd5411786e8953b 0x13040768a78953f 0x58c0b38aa18ed6 0xeca551c5c103c2) (w 0x2a9627f85010316 0x2a9e37087270969 0x2222554c251153d 0x2ab62e68aab8ac2)) (q (w 0xe6a557c1b90a49 0x1daa558c0e701de 0x2a8622d8aa102da 0x17040f0867d152a) (w 0x2a844624a959546 0x7845518a950c52 0x16442904a958b82 0xd8454a4aa189e6))) (q (q (w 0x2a8e2fa82fc952b 0x1d22559c1b70601 0x2ad643f80150036 0x2ade041807b017d) (w 0x172a50fc075143d 0x118c05f4ab98ac2 0x2aee041807b002a 0x2af604880850169)) (q (w 0x5c40bb85010f71 0x29ce07b8a72957f 0x13fa54ac2a11529 0x209441c8ac18ac6) (w 0x21e2561c39d0746 0x2b162a885570c86 0x13b2563c61d1405 0x29d41fc85cf086e))))) (q (q (q (q (w 0x187c5304ac9950a 0x155c3204a618be2 0x2b3603583b29597 0x223a567c1f30a0e) (w 0x2b462d2843b0652 0x2b44569c275072d 0x2a942798acf030a 0x1b8437186f50e8a)) (q (w 0x12bc27384e11592 0x115c5308a030c82 0x158c2e885cd08a6 0x17f2530ca85150e) (w 0x18843224ac9858a 0x21341508a6095a3 0x298654a8ac31086 0x2a562ca81b50a45))) (q (q (w 0x2b56134826b0cc1 0xc8a56bc0d90229 0x2b6617b82f5059a 0x19c089804b03dd) (w 0x1b8439c857295b7 0x1544124841115bb 0x9242a88adc95bf 0x99c5518ad495bb)) (q (w 0xbc2834aa384d2 0x2b8e370871495c3 0x21d441a8ae588be 0x1b8c1d18aa495cf) (w 0x2ba622f87170dee 0x1bf2575c2490ae5 0xe7401783b30d22 0x1a0435380e095db)))) (q (q (q (w 0x2ba42aa8aa495df 0x1c5c37b872f15d6 0xdfc503472f88be 0x2a961c18a6a940f) (w 0x1402355c6ab01c1 0x1b443694ae98aaa 0x1492579c33115e3 0x99c1814af58bf2)) (q (w 0x62c0f74af784d2 0x2bee13482fc95f3 0x1ada565c5511595 0x163c2f588350f92) (w 0xe241a4867b0cc2 0x2b5432b86370516 0x15842b682470c3a 0x187447e84c90c82))) (q (q (w 0x10b42288acb14c2 0x91c3244afd89de 0x2c061a48ad095ff 0x15b420689810c81) (w 0x2c1638e845e9607 0x2c0c2168acb0dae 0x117a583cb0109de 0x13f42fe49f193e2)) (q (w 0x2c260c08ad889fb 0x1492585c16909d5 0x99c4f74b0d809a 0x13cc2804b0f84d6) (w 0x10c421b85209623 0x2c5637e83b29627 0x140a586c04b1619 0xeca58bc18b005e)))))))) (q (q (q (q (q (q (q (w 0x13cc27f4b19881a 0x2b860c58ae09637 0xfc61fa83f108bd 0x2c7620984170a0d) (w 0x2c7e17a860b0ca1 0x1aaa590c41715b9 0x10ec3a046ab845e 0x197a575c55115d6)) (q (w 0x1aaa591c5570aa6 0x2b641a2839506d6 0x44c08a80d90186 0x6040b881e90316) (w 0xa5c14681e105ae 0x23aa355cb2302d2 0x2c865758b2106d6 0x140458885f112dd))) (q (q (w 0x1402590cb231642 0x197c1b585f115d6 0x103c590842f0cca 0x2c9631286629643) (w 0x1aac5904b2786d6 0x11b42f446ab89da 0x2c32590c5a70a82 0x11b41f64b2989e6)) (q (w 0x2cb62b0864c9657 0x133c276842f0cbd 0x2ba62a88ae8965f 0x2cc62b782470c85) (w 0x13f2599c36b0729 0x260432144fd8c72 0x26060ea89828c73 0xe9259ac0c315dd)))) (q (q (q (w 0x24dc5984b37807e 0x75418e4b318ade 0x2676033899c9673 0x1cea59dc02d03dd) (w 0x2cf600a801f0036 0x2b6257fc24915fd 0x169c33f4b3f81da 0x2cfa5a0c6710cee)) (q (w 0x2cfe13681ed0302 0xe641948a87153d 0x1b3437e4b43872e 0x2b6c5888acf038a) (w 0x61412881ed163a 0x7ca567c3991686 0xc0256dc18b00d6 0x6c40f84b4383ca))) (q (q (w 0x7cc06c8b08968b 0x3b42424b09822a 0x298e5318ad8968f 0x2cda5a4c3670cc5) (w 0x7845844b3782f2 0x2d2e26786629613 0x9b436986b30205 0x2a1c1cb8b011506)) (q (w 0x30c0f8804b1596 0x7cc0c28113022a 0x2c6420689f08d67 0x141c1368aa893e3) (w 0xca454381ed15d2 0xfcc1b88a9e9507 0x1c6c1f8845f09b2 0xd5437386e90e46))))) (q (q (q (q (w 0x10b45438a83030a 0x2c2403689f10652 0xb5c1cc8397068a 0x13bc275842d15b6) (w 0x15442aa84fe87e7 0x1ba6312866089b3 0x1c8e1af857f1171 0x27c604b84650175)) (q (w 0x22b24bcc58f12f1 0x1cfc2b84a838cf2 0x1d342d04aa98e12 0x2adc50f873a9613) (w 0x12125a6c16d08da 0x292630684f11492 0x1bd432183490d15 0x141c28083b30be2))) (q (q (w 0xa5c146806b03d2 0x2b644c0880a969f 0x2b8459a818101ee 0x2d3c089811503de) (w 0x158452485310362 0xb5c2a085a70bd2 0x1ec43d9884903c2 0xa2c0768847103a)) (q (w 0x260614f876b08da 0x2bb45a7c18b0a05 0x45458680c3166a 0x24ca5a8c4f30226) (w 0x28d44f783b30866 0x1ac0f481e70a06 0x260442284f316a2 0x211c40e87b105ae)))) (q (q (q (w 0x15042d385309267 0x2c440f688450362 0x18fc56c8a490302 0x3b44998399068a) (w 0x24ce0f084b1095e 0x16bc1ca83671341 0x2a0c33c8925068a 0x1ecc4248933109a)) (q (w 0x168c1468ad29267 0x10cc1e587030e8e 0x26740dc8a7d146a 0x185430b88451016) (w 0x16bc49249818cae 0x29265418679123e 0xa7c1468297160d 0x2cfc5834b5189d6))) (q (q (w 0x1acc1a2835100da 0x1ace5a88399072e 0x13ac2628a49109a 0x212c0f089811266) (w 0x24ce3d887b31092 0x1b5a524c3491665 0x1ada583c28d052e 0x2cce1cb835106e2)) (q (w 0x1c245248b070732 0x187425884af165e 0xa5c14686aa967f 0x3b41b08ad88d57) (w 0x2d4e58e818116a3 0x1aac24c84cf154d 0xdc456746ab967e 0x2d4c355839706de)))))) (q (q (q (q (q (w 0x78416b8b3f109a 0x1aae423881d0f62 0x2cca567c371072d 0x23f45808b0315fa) (w 0x10b4423881d0f62 0x210c27584c909de 0x16ac0ea853095fb 0x150456c89251667)) (q (w 0x211406c880b0c32 0x13c427981151202 0x6040f481e30bf2 0x1cbc206850709fe) (w 0x21341f9829f15be 0x13bc21684c915fa 0x24cc42786ab09d6 0x2124530884b03c2))) (q (q (w 0xfce421881d0f66 0x13ac3d881e10d65 0x202c53e88448d57 0x247c470858f0b4e) (w 0x19e43d9884914d6 0x213433c87231302 0x1314530884b0d56 0x210c1f984ad09d6)) (q (w 0x1ace33c87228d57 0x2bf4397c4c11099 0xfcc25686ab109e 0x5400d875087e7) (w 0x1374355c849003e 0xfce0b483f29267 0xe524c0c6ed06ed 0x19da530c34906d2)))) (q (q (q (w 0x2c9c35b4adf8c0e 0x2cfe316865295fb 0x140a48bc91705fd 0x1d2c2d04b5389e6) (w 0x2d5e208864096ab 0x2e25acc58f0cbd 0x9020a1c0bf0286 0x18b429a852f0506)) (q (w 0x1954328857f0c0e 0x11940b680b696b7 0xdbc4474b5d812e 0x2d862d5853696bf) (w 0x904492857f0c9d 0x2d960c2850696c7 0x2cda5b3c4ad09d5 0x163c4f74b698036))) (q (q (w 0x133c264870896d7 0x133c264870c96db 0x16a41e7853696df 0x21fc00f8ab496e3) (w 0x2dce2d285cc956b 0xbba5bac45909dd 0x1d3a5bbc17d02f2 0x2de643b801f0036)) (q (w 0xbd25bdc40d09fd 0x187c3204b7d81da 0x2e061a8839896ff 0x102248bc36f122d) (w 0xeac1d3817d1296 0x13e62ae84f89297 0x7b252fca5f05e1 0x2e160c08b838372))))) (q (q (q (q (w 0x4f231ac4a70c69 0x12f44514b87810e 0x2a643394b898afa 0xab404a80ba9533) (w 0x16bc1c2866e9717 0x28261bf8a08971b 0x2e3e076898305e1 0x2e463f0831f101d)) (q (w 0x6425c9cb0f072d 0x13b25cac02d0d7a 0x13c1e54b139626 0x2e660308218972f) (w 0x2e6e1b681bd05f9 0x29cc5cec1bf0601 0x2e7e36b86d30d1a 0x2e86217842b0a41))) (q (q (w 0xe8c27f4b139626 0x168c4f74ba3873a 0x2e9e15e85fc974b 0x150c5d4c5a70bd1) (w 0x2eb614c83989757 0x19225d7c1c70629 0x9340c84bb18ac2 0x169c2a0852e9767)) (q (w 0x29362a18a4c976b 0x6aa5dbc58f0a45 0x14342424bb98772 0x2ef607883129777) (w 0x17325dfc44507a9 0x185c4d04bc18ac6 0x2f16262848e9787 0x18e25e3c5770c99)))) (q (q (q (w 0x15b43234bc98ac6 0x284e0298a128c8f 0x77a5e5c34f1791 0x14ae02e82830a56) (w 0x13ba5e6c45b0ba1 0xeec5dc4bcf88b6 0x2f4622883ec9773 0x12125e9c085017d)) (q (w 0x13143384bd588ee 0x2f662b18a1a97af 0x288a5edc4f70a21 0x41c39b4a23850a) (w 0x39c39b4bdd820a 0x1640ef4bdf81de 0x2f8e0d8831297c3 0x2b0221ac4350879))) (q (q (w 0x3a4510443d89e6 0x2f9e083831897cb 0x5160a2814b0269 0x2fa625784c709d5) (w 0x2bfe1a88aff0731 0x2fae1d0839f0d05 0x2cda5f6c4f70c25 0x2fbe17b82f105a2)) (q (w 0x12125f8c169021d 0x1a0c3c34bef97de 0x2fd62d7867297e7 0x2fde339828702bd) (w 0xe841cf8bf31039 0x2fe6117871297e7 0x16cc5fdc3cf0a5d 0x169c3364bfd8c2a))))))) (q (q (q (q (q (q (w 0xe7c4864bff8c2a 0xcbc5644c018742 0xe8c1ce89409593 0x301612f81a89807) (w 0x301e2d684dd0ce5 0x145a604c4f7120d 0x18a45c64c0b8772 0x303e26e8670981b)) (q (w 0xb7a608cc011041 0xa2c10c4c13869e 0xa7c1cb4c158302 0x30662c78520982f) (w 0x13fa60dc1a71355 0xdbc44d4c1d8c76 0xe841cf848e983f 0x307e30e8c1e9843))) (q (q (w 0x143a611c0fb05fd 0x13345af4c258772 0x309e0b3896896bf 0xf4c27b81d1142d) (w 0x30a6131858a942f 0xe4a615c4f70a25 0x110c3394c2d86de 0x21c09c4c2f8882)) (q (w 0x25861a889609863 0xafc619c36f05fd 0x148261bc0fb186b 0x30e62c883a3073e) (w 0x2fa61dc2a10b9d 0x30fe2358c3d810e 0x17b2620c361118d 0x19e46064c4388c2)))) (q (q (q (w 0x201e5f98806981b 0x143a5f9c3d30a5d 0x30163068513180a 0xc72494c9290ca5) (w 0x23843af4c458706 0x311e403882f0f5a 0xe7c32e848f1039 0x19e43264c498742)) (q (w 0x168a625c6290aee 0x73c18c4c4d84e2 0x31463078318989f 0x6a2629c6c70389) (w 0xb541cd4c5584ba 0x20ac0d0831d07a6 0x97c623832503ee 0x13dc29e85130a1e))) (q (q (w 0x2fe2623c8070c2e 0xcbc1a7834d04ca 0xb4c2fe82df0482 0xe8441787ad057a) (w 0xfdc1d1882d0f52 0x7dc1924bf9900e 0x97c5fc86d9063a 0xb5c289850f0302)) (q (w 0x2fe6403883d0c2e 0xc742c781b10a51 0xe7c303860f0cee 0x14a640386170746) (w 0x152c292832517c5 0x311c414852917f2 0x243441e83b90706 0x3c416b88070746))))) (q (q (q (q (w 0xe84249848f098a 0x14a6410881d073e 0x158410c82551111 0x9045d1839b0332) (w 0x16d433f83d307be 0x22644ef86710a6a 0x182c30782d305aa 0x243441e8383063a)) (q (w 0x18640e785451042 0x3c4403882f0f5a 0xe84249848f098a 0x2e8e60187d9073e) (w 0x17f408483330729 0x1b3c1a382c105c2 0x9c40c681c10d8a 0x20a451a85210a06))) (q (q (w 0x14a44128c031746 0x1ea41d0839f0926 0xe8c1ce800b105a 0x20743c3880705f2) (w 0x2e8e30b81608a53 0x201c30d8659107a 0x2bc232cc58f098a 0x1ea457983950656)) (q (w 0x201c17c800d105a 0xe5c6248376905b 0x1b2437581c1052e 0x20b411286d50dbe) (w 0x201c17c800d0016 0x5a441046c984e2 0x149432c85fd0d92 0xe8c1d0839f0a42)))) (q (q (q (w 0xe841cf848f0f0e 0x311232cc529103a 0x304440e46c98c2e 0x20b627b88b28dbf) (w 0x255c1cd811d0685 0x6940d382e90482 0x1eb427b853d120e 0x201c1c182cd105e)) (q (w 0x20d459087669167 0xe64561828b053e 0x158456c8345124a 0x209428184ff0302) (w 0x2ac441081691166 0xc7c0ea81d90fb2 0x20f41c186d90d92 0x20bc3d680f10dbe))) (q (q (w 0xb343c383a3073a 0x20a440385290fe2 0xe841cf84930cb2 0xc7c1784529903a) (w 0xc7c0cf89388cb3 0x22ce44f83008dbf 0x260c540c37d1501 0xacc156824112ae)) (q (w 0xda406189209563 0x2bc617e8b9b0602 0xd6c2d582ab0bcd 0x186418a4b218caa) (w 0x2fe630a852e97c7 0x311620b849907f1 0x14da4a2c6191289 0x1ada623c5a70c2a)))))) (q (q (q (q (q (w 0x702624c37306ea 0x315e290852504e2 0x28e262cc4f71055 0x3b41794a3988c6) (w 0x9041ad8b3e98b7 0x6c00f8756967f 0x274262ec795002a 0x23845e149d1819e)) (q (w 0x317e44f82fe9787 0xcd41204c6181f6 0x318e328864d04c2 0x319643b87cb06b5) (w 0x2de643b801516f1 0x8623f9c7f305c1 0x319e03c8199055e 0x64a62cc53f18b1))) (q (q (w 0x1a3435e80ff1566 0x1c82634c6d70da6 0x9343244c6b8942 0xa1c22685ba98db) (w 0xd4c63682de889b 0xc04027849298db 0x10ac1e64c6f81fe 0xdbc26688f898e3)) (q (w 0x31d61508a8698e7 0x1e840b881751825 0x31e6083873298ef 0x31ee3e1816f1305) (w 0x2e605e812b0171 0x14f43e489ff0f79 0x4ae0bb81730a8e 0x27fe24284ad11f9)))) (q (q (q (w 0x166c37084710795 0x1bfc3de85230a4a 0xecc3e486f50a82 0x2afc281856d0ac6) (w 0x5cc09585fd0f72 0x5c4004800502ea 0x18743e087a902ee 0x23ce07788f28013)) (q (w 0x263c0fd88e10629 0xb343e1816f05e6 0x2f9a0fdc31f0c2e 0x7ec0738733039a) (w 0x1f4430b82cd063e 0x1c942d14be78012 0x27bc1d983c70dea 0x1ef4281856d146a))) (q (q (w 0x151c2a087b9157e 0x5cc54382a10f92 0x89c0bb8171000a 0x2f9c002c79d0f62) (w 0x7ec00242278012 0x243e8822701de 0xc7c16688dc800b 0x7ee00287cd0013)) (q (w 0x1c8c5e18bb70f79 0xa843e486790a82 0x1f0c0b78173150e 0x1e7400287cd02ee) (w 0x2c4c22f422783f6 0x150439f87bd0e3a 0xa8427687c90ae6 0x2a1c111817702d2))))) (q (q (q (q (w 0x5c40b981ef00da 0x1c8e2568a368447 0x140426684150445 0x4ac3dc83f30a06) (w 0x1e743be82270fa2 0x140bb817103f6 0x186450440058f6a 0x7ee47987328257)) (q (w 0xb3418c81cd01ce 0xd410d4223863e 0xc3c113cc79033a 0x1c96067831f000a) (w 0x7ea46ec56314c9 0x33c392831500b2 0x88e18f82cd0446 0x140678311044d))) (q (q (w 0xbba113c223063e 0xc4618f82cd18f6 0x71c189827b042d 0x89c18f80050622) (w 0x1c961bf83128623 0x3443994a09838e 0xde41898343039a 0xbb40cb8a090482)) (q (w 0x17fc1138311007a 0xb343e1816f0446 0x283424240d1863e 0x17f4256846f0447) (w 0x24943e6861d11fa 0x5c43e1816f02ea 0x31e2113c34502ee 0x71c1bf8313020a)))) (q (q (q (w 0xbc4179819d044e 0x1b7c3dc831f059a 0x41c0fd40d181a2 0x3443e888b1020a) (w 0x23ca068c31f059a 0x12420fdc31f059a 0xc4633b8227898a 0x14021a1c1d513f5)) (q (w 0xd0c2f487b90ac2 0x1f243ae85ab08da 0x2a1c14582a1053e 0x1ef430c817702e2) (w 0x23ce38187468e67 0x158458883b90f71 0x1d7423685e907da 0x1841e2858f0f92))) (q (q (w 0x148c14582a1053e 0x5cc54381ef0a4a 0x143dcc17702e2 0x1439980d10f3a) (w 0x25ea399c0d10f3a 0x1ed24bdc50f095a 0x1f4430e865f099a 0x12424fdc58f0b4e)) (q (w 0x1c8c27548b5916a 0x13340b489250cbe 0x1f0c0b787b50cf6 0x1f442c785ef0e66) (w 0x1d7423685e90b4e 0x5c40b981ef00da 0x2a1c15087c90516 0x1e743be87b90f7a))))))))) (q (q (q (q (q (q (q (q (w 0x1d2a391c00501a2 0x2cbc2d0845f0e3a 0x13b4275840f0cbe 0x19ea506c4cd02d2) (w 0x5bc237861312ae 0x13141b287d0946f 0x28dc2fe848f0c3a 0x14bc29883c507a6)) (q (w 0x9043e689fb0bda 0x2afc2bd857709ee 0x1f243de846d0c32 0x1c8c2b082a10f72) (w 0x5dc3e1816f02ea 0xa2c3998005059a 0x1df4036875d150e 0x1e740b8817303de))) (q (q (w 0x452002c7b101a2 0x5cc4d240d180da 0x1c8e3be836582ea 0x1cce2d386151341) (w 0x15843dcc3450ca5 0x13bc2e88399095a 0x27ee152845b02d6 0x19ca51bc6e50e15)) (q (w 0x27a2543c58f098a 0x197a5dbc61d099a 0x22f25f3c61d099a 0x1c8c3d24c79899a) (w 0x2d82002c7b1000a 0x1463b47238396 0x31de1dc848496c3 0x275a621c5ad1885)))) (q (q (q (w 0x31f62378c7b878a 0x22ca20ec41d0a1d 0xd144744c7f81f6 0x3206131858891d3) (w 0xd144844c83884a 0x32161a28a529213 0x294a643c6090909 0xaa44f34a538c52)) (q (w 0x11c431185fc9913 0x12d2645c17702ea 0x13345854c8d881e 0x323e3be87b51617) (w 0x2cbc21585f31219 0x103c39386e11923 0x322c0b484ed191a 0x2d843e087a9099a))) (q (q (w 0xd0a3d4cc8f0efa 0x1ea43da43438c32 0x1f061698a0a8f53 0x14fc29885b50482) (w 0x238430b84f7039e 0x13b2645c7c302de 0x19dc1f684c508a2 0xf141dc854b00fe)) (q (w 0x1ef429185250b1e 0x23844fd875d1916 0x1e9430b8abf0b0a 0x1f2463a83650f3a) (w 0x158432881690cf2 0xb7c1a288890982 0x1ea43e886290f6a 0x5bc0ba81730efa))))) (q (q (q (q (w 0x1f340bb81710f86 0x1600287a116c2 0x183c24a8a051169 0x1864189831501e2) (w 0x5a41cc416f899a 0x1600287b082e3 0x1c420b9c4230b15 0xe8c27a41758746)) (q (w 0xd962128c2882ef 0x1cca27acbeb0f0d 0xc7c4a347118cf2 0x1d7630a8a4c8e67) (w 0x1c8a3bec5511889 0x4441b47238a86 0x1e862a88a8c8f3b 0x2cc23d2c5ff14b5))) (q (q (w 0x18545a047a9848a 0x1ed62a18b208f63 0x14ce29986010a6d 0x2c0a29bc0770f39) (w 0x624461479d881e 0x1f0e27989408f7b 0x195458f86091775 0x3b41b084c10ca2)) (q (w 0x16c400f8b688f93 0x83c10383e10bda 0xfc21081ab0b12 0x97c24282f10482) (w 0x182c316862b02f2 0x2c7c32a855f0c12 0x1304076836111a6 0x1954641813c841f)))) (q (q (q (w 0x30c58689208f9b 0xb8c16f82690652 0xafc48e830103da 0xb7a3e8c0050372) (w 0xafc3e881ed048e 0x9417147d18372 0xbe440382bf0fa2 0x20de20a83b28fa3)) (q (w 0x13cc0dc87d103dd 0x1f4653e85530312 0x1c34469c6f90765 0x251e0c782e29243) (w 0x28160dd806703dd 0x29362bf82b30bdd 0x296e23980f50925 0xbf2546c6171549))) (q (q (w 0x148a552c3290656 0x25f6135826912fa 0x2cf255fc0fb0221 0x185c3094b0390c6) (w 0x2bb2590c629163f 0x1408a81130186 0x2cf607a84909663 0x1b8434084c708e2)) (q (w 0x2d0600283b30dea 0x2d86371873109ad 0x12125b4c83d10fa 0x2fae4668bbb87b2) (w 0x30a607e82c70601 0x14ca622c2710b49 0x16d433b4c758b6a 0x158c49b8a029907)))))) (q (q (q (q (q (w 0x14e42ad89ec9917 0x9342b949ed8c2a 0x82647c50309fe 0x1dd400d8015003e) (w 0x99c13885ce9927 0x127e24f870a992b 0x2eb232cc2cd0cb1 0xe144f2470b82ca)) (q (w 0x10542b386b693cb 0x325e00285030a02 0x326631184d10cbd 0xf3264dc89d0cc1) (w 0x134c35b4c9d8e0e 0x121264fc00509a2 0x103c2754ca18c1a 0x144b74ca389da))) (q (q (w 0x27de00289f692df 0x29a2404c0051011 0x1441f4a69800a 0x1a060028680907f) (w 0x1a12007c005001d 0x143484685800a 0x1a1e00286868d23 0x1b5a346c0050d19)) (q (w 0x1421d46d7800a 0x1b4e00286d28877 0x1b3a345c0050d15 0x1411746cf800a) (w 0x2a260028a88845f 0x1ada57ec00515f9 0x1457946b7800a 0x2c1e0028b0695e7)))) (q (q (q (w 0x2bb254fc005153d 0x145774aed800a 0x2cd60028b3495df 0x29ca575c00515d5) (w 0x145cf4a73800a 0x2bc60028af0973f 0x1fca624c0051891 0x1463447f3800a)) (q (w 0x1a3436581c2800b 0x3234372872898d3 0x210c60488448e53 0x329634686d69813) (w 0x329e34686cb0381 0x1ada654c6870e8d 0x14c2655cae50532 0x32b627b81cf0a7e))) (q (q (w 0x1f0c28084150ae5 0x17a22b9c18909e6 0x1a52657c25f04a6 0x32ce0388cb18d02) (w 0x32d60c9868d0d7d 0x32de36986c70381 0x7c00a801b0eb1 0x1a441fc4cb990ae)) (q (w 0x32f625d8c5c9977 0xda45834cbf8986 0x148a660c3950732 0x2472661c3010bf2) (w 0x4f2662c1bd06ea 0xb8a0a0c13b0282 0x15b435b4cc78312 0x191432486210c3e))))) (q (q (q (q (w 0x87401b82169993 0x98c130813c9997 0x25de0bd8976999b 0x333e37087270965) (w 0xb7c170802d1969 0x197c21685ca996b 0x1a1445f4cd18b2e 0x26061178980917f)) (q (w 0x25d2669c18d05bd 0x131c3864cd5863e 0x9ac2d04cd78996 0x336e470867699b3) (w 0x1212627c619189d 0x187444d40ef81de 0x308e15f8c2299bb 0x193a66fc1cf0a71))) (q (q (w 0x32b2670c5590abe 0x14f46124ce38c32 0x223a672c55d0ab2 0x145c4314ce7899a) (w 0xf640f681810312 0x156c298852f0362 0x1bd2674c55d0ab2 0x18645254ceb8d16)) (q (w 0x33b629d85309497 0x2fca677c5411131 0xf32678c55d0ab6 0x297a679c70d0e06) (w 0x6e417e4cf58c0a 0x338443d4cf7857e 0x15742ac8c2499c3 0x33e60dc81f0984b)))) (q (q (q (w 0x145267dc5470a1d 0x2b8c22e4cfd8772 0x326426684d30822 0x164451588b50b9e) (w 0x33f2571c82f0a9e 0x1ada67ec55d0ab2 0x6e44af4cff8ad6 0x1ffa681c0fb1a03)) (q (w 0x7b40c0818905de 0x181430b88150372 0x341e06d8aec9a0b 0xc5a5e8c3c517a1) (w 0xc0a5f0c31517c2 0x152c6124d098cba 0x43c06c8c769a17 0x343e22d85ce9a1b))) (q (q (w 0x14ca688c6150cdd 0x11cc5774d13878a 0x345e1f987fe9a2b 0xc7264ec6911939) (w 0x186429c8997932e 0x346e444887a9a33 0x347618085fb0d05 0x73c1e289a91029)) (q (w 0x2124298852f0362 0x218a68fc55b0aba 0x157c3264ce599ca 0x11cc2fe4d218ab2) (w 0x349607e84909a47 0x349e256865310f5 0x8dc2a085450571 0x11bc3094d29847a))))))) (q (q (q (q (q (q (w 0x1e52695c55d0abe 0x17cc4488371141a 0xf1442484cd121a 0x27428c8a0d90fe) (w 0xadc15c88570b82 0x582696c23d046e 0x5862ad855f098a 0x33a43ff82cd1a55)) (q (w 0x34b40b08849091e 0x156c2988cf103b6 0x8f43f3828b0aba 0x18545064ce9878a) (w 0x170404e851919d2 0x8f411b82b70572 0x15c48d4a0d90ae 0xe1c0ed84df00b2))) (q (q (w 0x14bc2998bf90c32 0x101c201823f0ab6 0x8f411b82b70aba 0x133407d8916870f) (w 0xe1e506838699d3 0x28361a2834f19c1 0x1e521c3cd29070d 0x13344244ce182d2)) (q (w 0x218c45d85109a5b 0x15742ac823f047a 0x15742ad8a4a9177 0x34be67083969497) (w 0x21fc525881506de 0xe1c42b828b1a52 0x34ce4ca82fc9a63 0x185433b83671a5d)))) (q (q (q (w 0x156c2af88571a62 0x2a6c3414d318516 0xd3c68d4a9b81f6 0x346e1a285590abe) (w 0x185443f836f119d 0x1b1412586ce919f 0x17c431181c3192e 0x22f402585970b32)) (q (w 0x245c6168b270cca 0x20bc2a7836f1a66 0x13140f085190516 0x21dc29f88631a62) (w 0x21fa48bc3870a86 0x186466f49199232 0x21fa66fc55d0ab6 0x8dc29989ed122e))) (q (q (w 0x157411f87c70ab6 0x245e1c38cdf102a 0x6c41008bf91231 0x156c66f8815122e) (w 0x34c426283870aba 0x14b468f8794922f 0x14b61c389171a52 0x205429688cf0a61)) (q (w 0xf146948a4b1092 0xe1c69884c5122e 0x137a1c3c55d0ab6 0x14b632b84070806) (w 0x32dc467c34d19a5 0x19f466e8a10922f 0x5ac3ba82b510ee 0x21b42ac855f10ae))))) (q (q (q (q (w 0xd1448cc657070e 0xa2c1b78c2d072e 0x14842468ae29423 0x164444d86650be2) (w 0xa2c3ba82b510ee 0x349a525c38710da 0x246426684eb111e 0x15642af834510ae)) (q (w 0x246614583931092 0xe1c436828b15c5 0x8c12687f295c7 0x45c3ff86f305ca) (w 0x57c0ad831f0122 0x3c407c81090626 0xad443b8a2b15c6 0x153c0b181650eea))) (q (q (w 0xe1c436828b105e 0xe641b3879506e2 0x12b45854cd38516 0x21ec32988571a4f) (w 0xd142ac855f069e 0xbc44cf83129a53 0xe2c69487ff063e 0xd9c3ca8cd3068a)) (q (w 0x284440a88491232 0xbd2296c52d0c0a 0x43c06c82f1040e 0xd141c5879501f6) (w 0x267e0b488569233 0x334e1cc8a118f2a 0x2124302828b1232 0x14b443f8617102a)))) (q (q (q (w 0x284650883969a53 0xe62694c28b1a52 0x138c6644d31933e 0xf1c250871309ae) (w 0x11cc24984910bfa 0x20bc18081bf0d0e 0x1cc411786d309e6 0x2bc226bc54f0d9e)) (q (w 0x63c26b80ff05f6 0xb7c1708369031a 0x20bc2a783930732 0x21b415f8b9b0516) (w 0xb7a26bcd1b070e 0x218c28881811a36 0x34a43ff82bf09ae 0x21fc30b8849102a))) (q (q (w 0x14b62ae85590a5a 0x215c68d8ce10731 0xa2c66947318516 0x334e16683149993) (w 0x184a694c48d0605 0x157c166865908fa 0x267c1cb4d358aba 0xa2c48c8a109a6f)) (q (w 0x34e601681909233 0xe2c3698b95021d 0x1e5407d82ff06d2 0x2e560f0854f0496) (w 0x19dc26284ed10ad 0xd9c1b7838b10fe 0x1e5269dc55b0abe 0x246415e82ff01f6)))))) (q (q (q (q (q (w 0x33241a28d35102a 0x14b439887ff1092 0xf14238848e9a7b 0x19dc1f68709098a) (w 0x1b5c43f84511742 0xd9c1b4836f1a76 0xeb420a82511a7a 0x157c5ca85030a02)) (q (w 0x13cc417854f0ab6 0x205448c82bd1736 0x22ec66483451a6a 0x1cc43ff838710da) (w 0x1bca45dc8490a5a 0x22ec1088a0f00ee 0x34d440a891905a2 0x14b44248cc9068a))) (q (q (w 0x1402108c7310ffe 0xe4a296c24b04a2 0x9d435b4731869e 0xd1c1a6843a9177) (w 0x283e0b483969233 0x24025caca3510c5 0x29a2480c1b915ea 0x153c4868a3508e6)) (q (w 0x31cc40a4af5905e 0x24402f80f1020e 0x16743694d3580ea 0x29a434389ef1a77) (w 0x34d41e486f30182 0x6140c58af5078a 0xeec43184f30a06 0xadc417854f184a)))) (q (q (q (w 0x1334593823d046e 0x8441c3886d0fce 0x24aa57ac3ad10ae 0x1bcc585847913a2) (w 0x2ac059807b0f2a 0xadc23683ed1a6a 0x137c11e82370572 0x84420384030cae)) (q (w 0x2ae4248af510ae 0x2244059c3671235 0xf5402d890d0122 0x137c26680ab078a) (w 0xadc20384031092 0x84432b823d046e 0x7ca055c857070e 0x32c4037491b830e))) (q (q (w 0xc0c0b480ff1257 0x3fc4fc4af5872e 0x92c1cc49f98792 0x1a1c49586d302d2) (w 0x2bd41b4836d13f2 0x20bc2a788491852 0xe1c436809d0516 0xf1c5ca4af5804e)) (q (w 0x328c2578ae5184a 0x153c0b484eb09da 0x21241c3886d105e 0xe0c33b84c50f2a) (w 0x7c457a88150c2e 0x274145855f03da 0x179433c887b0b82 0x1f9c2ad855908da))))) (q (q (q (q (w 0xae4055887f10ae 0x8f411b8211056e 0x2e842798862972b 0x328c2578ae5184a) (w 0x153c0b484ed09d6 0x32c61c3886d105e 0xe0c33b84c50f2a 0x2e540dc88150c2e)) (q (w 0x11b42f2867910f6 0x21b42ac855b0abe 0x170404e87e7070e 0xae4055887f10ae) (w 0x8f411b8211056e 0x8461c1866e8157 0x6e467c8af503d9 0xa2c30b8af5902a))) (q (q (w 0x21b411e8237056e 0x2bd25cac1e1070e 0xadc5ca866f0706 0x156c2af823703c2) (w 0xe1c436828b047a 0xd9c1458d2e95eb 0xbbc1a28cc8972b 0x212440a84d70ffe)) (q (w 0x2e5433786050c2e 0x156c2af854b10c6 0x1f9c109820b0cae 0xe62105c0ab15ea) (w 0x15642af867f1116 0x82c67085e30516 0x1af4369420b8156 0x215a445c19109af)))) (q (q (q (w 0x151c0d5420b8416 0x292c4ba8a5f0572 0xe5c1c98165068a 0x8dc18983670f2a) (w 0x21fc055828b047a 0x34c257ac8490416 0x4143798cf5068a 0x2bd41458795020e)) (q (w 0x2e5604180b695eb 0x2bd418a83671421 0x133442b4a118516 0x34da57ac0f10922) (w 0x34ac57a831d06ce 0x21fc42487950516 0x25243794af58416 0x45c04880a9068a))) (q (q (w 0x56c0af8399095a 0x215c26f81691616 0x2bd4184830d02da 0x284410982b70f2a) (w 0x101c201823d046e 0x82c43f80ab0516 0x283469840a99092 0x178c3ca87ff0516)) (q (w 0x2ef2054c0a90156 0x84c5258ae306ce 0x21dc15d82b9013a 0x2ac11e82370152) (w 0x2a6424820b10fe 0x27415c8a4b1091 0x21fc11b823d0576 0x20541b783098416)))))))) (q (q (q (q (q (q (q (w 0xc36105887f0152 0xc36186854d0155 0xdbc4808d291a65 0x151c43149018372) (w 0xc3448087e69293 0xe1c43680a9102a 0x2a6424820b10fe 0x283416f81891291)) (q (w 0x240440a82cd0ffe 0x8dc3f382b90bc6 0xe1c43680ab047a 0xaf4424820b10fe) (w 0x2ac2a680a98152 0x2b8c5de8814861b 0xc2404e836706de 0x8dc18688770576))) (q (q (w 0x2124105887f047a 0x2a605580a90426 0x2ae02981ff03bd 0x1e540b480b3072d) (w 0x100c32b885709be 0x8dc15b828b080e 0x2a40ef805700b2 0x21ea02bc387047a)) (q (w 0x19bc33c85e31962 0x156c2af81610706 0x215c3ca86170b82 0x77415c805710fe) (w 0x2a411b82b7013a 0x1d3202bc23d070e 0xaf44d2409d8876 0x1ffc66a82ef102a)))) (q (q (q (w 0x5a41cc83451a36 0x6c414587951092 0x2a402b81f503fa 0x7d428b405790ae) (w 0x165435b40a98402 0x77616e83988167 0x158c0fac1891621 0x7fe30e864283fb)) (q (w 0x2d02100c26d0d6d 0xa845c1420b8062 0xade0b084ec8427 0x3d462b868d0d95) (w 0xc2625789f68577 0x194a186c18105c9 0xe1e27584ad14ba 0x100e2b385650d6d))) (q (q (w 0x179a203c2a10725 0x36c5cf44df8a9a 0xf9c2f345e381ba 0x15c2ac855b0bd6) (w 0x252653986d29203 0x251a4d2c03d0351 0x2ecc27f4a0d81ba 0x2443794a118a06)) (q (w 0xb0416f46f38182 0x133c2cd865e9497 0x2b8e0178b3494bb 0x2bba57ac2c11301) (w 0x1ce257cc1b115f2 0x333c47e4b418d16 0x61414b81f29707 0x123407d8c56977b))))) (q (q (q (q (w 0x2eca658c4f31652 0x1a4428184ff01b6 0x43c01280630766 0x1be44248cb10226) (w 0xfe438686bf0d96 0x218c2798b130e12 0x13b425784b1184a 0x5a4417854f09de)) (q (w 0x21b430a8d1e9767 0x215c33d87751766 0x15342f4845108da 0x15c2ac855b03c2) (w 0x6d41bb4bb38c6e 0x7c41cb8cf90692 0x309614f806d0732 0x2ca45768b4f0d21))) (q (q (w 0x20bc08981150186 0x1bcc3484b4f89e6 0x1840358067017a 0x218a379c057105e) (w 0x2adc3798547169e 0x1dd4236816d0bd2 0x1c241fc86ef184a 0x12bc25888490996)) (q (w 0x153c2ad84ef09da 0x5a402b882f0ab2 0x2cc43e146ef8cae 0x2d3e0b481131652) (w 0x20541668af90d91 0x2d3c3ff83f301f6 0x4540788b290186 0x218c0b4882f0226)))) (q (q (q (w 0x131c1a78d1695f3 0x187c25784eb0c8a 0x2c4c57c806d15ca 0x151c43184f30f3a) (w 0x156c37784510bd2 0x15c41785590a9e 0xada377c16910ee 0x14c42f481db08a2)) (q (w 0x21b430a854119e2 0x156c0b4867b0dde 0x15c2ae8559047a 0x21dc5d987e70c6e) (w 0x29a458381f0847b 0x2c5c417854f0d1a 0x4545de8b290186 0x272215bc4f30226))) (q (q (w 0x1bbe23c82d5020a 0x6ee0dd83c91469 0x24043ca823d10ad 0x2adc379423d90ee) (w 0x1dd422f871f02da 0x13b465182b700da 0x13cc58984cd164e 0x1504436854710c6)) (q (w 0x15642ad80570bd2 0x1f9c424816910ee 0x21ec42b867910fe 0xade3ca8877047a) (w 0x1b40538419154d 0x1dd424c84cf053e 0x114423684ef09da 0x1f9c417854f056e)))))) (q (q (q (q (q (w 0x215c0b4867910fe 0x1e5443b823d10f6 0x13bc2568d20814f 0x17ac228899f10ae) (w 0x15c2ac855b014e 0x8f443d879510ee 0x114469684ec814f 0x15642ad854d0bd2)) (q (w 0x5a433c887f00ae 0x137c43b887b10ae 0x156c43b823d014e 0x29e3ca80570ab2) (w 0xc5211ec36b0dd1 0x31408742b78362 0x29c2b18ce48833 0x103c66744df90da))) (q (q (w 0x1b4c0db86868de7 0x12b433e8d208e3f 0x29c32b85c109d6 0x34b43ca887b02d2) (w 0x27a426f477590ae 0x137e696861d014e 0xca443bc3510d6d 0x20bc2a7888f139a)) (q (w 0x190c25884af19a2 0x187405384df0c82 0x137e42b87751a5a 0x20544368b8519f9) (w 0x1dd63f386170c2a 0x240630f84990c81 0xe1a3dcc4ad0f71 0x1e542ac855f02d2)))) (q (q (q (w 0x3414431438790ae 0x185c43687750646 0xe643378d11068a 0x156c2af81690cfe) (w 0x1e5426f887f0b82 0xd9c05388570fce 0x12bc53a4387870e 0x1a423bac4eb09da)) (q (w 0x283a4cfc0f501f2 0xe1e42b8795070e 0x174413a824d0dad 0x17e41628a750a46) (w 0x30a4180868d0d22 0x6e4035806703da 0x21b426380fb19f2 0x185c30a8849102a))) (q (q (w 0x156c2af83670cee 0x137c43f882f0a9e 0x29c42b87e70f2a 0x1e545078387098a) (w 0xd2c321438790ae 0xa841c349c98c42 0x337a1c3c0a70fce 0x27a4247886d078a)) (q (w 0xe1c053862308e2 0x223618f888c8fcf 0x14ca4e6c2470d6d 0x156c4f4886d0a8a) (w 0x17cc0d88387014e 0x2c5e2a28d1e95f3 0x2d3e1a8829b0725 0x1e541c38619162d))))) (q (q (q (q (w 0x5a453a84ec970b 0x3e413681c10d9a 0x16442f888b50a46 0x1f9c5c2886d13d2) (w 0xe1c0f0882f0a9e 0x29c42b879505f2 0x173c12485ca8fcf 0x1f9e3f38848970b)) (q (w 0x13fc290804f0415 0x153c58884f313de 0x342c431820b905e 0xd141cc85c70b92) (w 0x15642af88490ca6 0x114c27584ad1946 0x1e540b484ed070e 0x2c5c4368857014e))) (q (q (w 0xe1c3f3887f0c2e 0x2a9a58bc87b0f2a 0x328c5d9c47108a6 0x5a424884eb09da) (w 0x215c053882f0a9e 0x1b4a612c79501f6 0x30944244cb18d32 0xe5258bcb17102a)) (q (w 0x157c0b484eb0f72 0x21ec3ca88570ab2 0x19fc33747b9962e 0x21fc30b8367162f) (w 0x29c2e0855b0abe 0x1f9e3f387b90c6e 0x185c2ad855f0421 0x18dc2e0867f10fe)))) (q (q (q (w 0x1ee405387e7111e 0x1904258820a8423 0x147c1e388630ac6 0x21fc4f6886d1a16) (w 0x6c41e285f315f2 0x3ec45984950922 0x157411f87c7046e 0x215c3ca87b9070e)) (q (w 0x21241088815014e 0x21fc30b81608417 0x11c68e4161899a 0x1c2108c0fb0092) (w 0x153c3dcccd70d32 0x82c1c381e1105e 0xd8432947e7804a 0x157c22b84ef095a))) (q (q (w 0x8443f345598ab2 0x3ec087811313f6 0x82c2af8161102a 0x215c3ca81690ab2) (w 0x156642480a710f6 0xc8424283e30439 0x6c433b86030982 0xc041b380d900c2)) (q (w 0xafc611810f0226 0x58443f881501f6 0x156c2af8849099a 0x82c262838700ae) (w 0x15643ff879502d2 0x1b1202bc87b10ae 0x103c2e543878d9e 0x70a2acc5690c82))))))) (q (q (q (q (q (q (w 0x156435b4387870e 0x1f9e33f86728abf 0x13142e0855b06ce 0x21fc05380570c6e) (w 0x157a2adc20b09be 0x21b428f81bd12c2 0xf1416281b113da 0x2a6c44e82ff0606)) (q (w 0x58440a80fb0ab6 0x1f1c11b84cb098e 0x20bc2ae854f047e 0x15c3ca88570416) (w 0x212426f887f014e 0xdc41b586d680af 0x1a1a0b0cb6d014f 0x7b40f880ff004e))) (q (q (w 0x189444d420b9852 0x8fe36681c0846f 0xb7a26fc1b10605 0x17c4291454f848a) (w 0x15762c889e90ab7 0x1ada2afc4af0d6d 0x12c45ba4795898e 0x1ffe07f86868f8f)) (q (w 0x37a40ac3690da5 0x27e2417c6810d4e 0x9d42914849837e 0x78c16f485784da) (w 0x218e15f8393123a 0x305a436c2510ba1 0x6bc10c487b82d6 0x1c240c286d690ff)))) (q (q (q (w 0x19c07c811093f3 0x12402781f095f3 0x10b42e74b75879a 0x5944684c17886e) (w 0x1a441e48492984b 0x1b542fe4cc9933e 0x28d421985a28dab 0x338624e85fc99bf)) (q (w 0x123c672c4331401 0x2441ea4cf189a6 0x33f61f680bd0892 0x2dd2682c26d03d9) (w 0x1c42685c4930862 0x15bc3214d178706 0x7542d585329a37 0x7cc13381c49a3f))) (q (q (w 0x13c0f74d2183de 0x34ae30d865e9a53 0xb343644d2d8ca6 0x190a697c819110a) (w 0x14742fe4d318c42 0x34de28f83029a6b 0x147c4934d3d9936 0x350645888049a7f)) (q (w 0x185c4394d438fde 0xb2a6a2c3190c32 0x63417242cb8d1a 0xd4468d4d47869a) (w 0x6560ca81ec9a37 0x2a126a4c3491a61 0x314c3694a858542 0x352e30d89e898a7))))) (q (q (q (q (w 0x28a62ae8a2911e1 0x14d2513c057144d 0x2d2418b4d4d83b2 0x2cea6a7c5ff0c36) (w 0xb40f94b3b804a 0x15542fe4d51804a 0x15046234d538aae 0x10ac21985ca9aab)) (q (w 0x60c1a682e49aaf 0x356e12481f29ab3 0x225a6aec5990cc9 0x225e0c482bf0306) (w 0x198a6afc09100bd 0x2fe26b0c6250652 0x358e29d85a709ee 0x145a6b2c6170639))) (q (q (w 0x292a6b3c5770a8e 0xcbc3904a4b8696 0x9cc0474d69893a 0x35ae19985fc84e7) (w 0x20026b6c5f50c81 0x20143fc88031896 0x35c66aa88709adf 0x2c1a6b9c67910b1)) (q (w 0x19e45464d758582 0xd141868a449aef 0x34a2522c577118e 0x1140f74d298092) (w 0x34a669484930096 0x31526bcc6870e79 0x5ec18a4c558076 0x6d42934d7b82fa)))) (q (q (q (w 0x13dc2d38cec9afb 0x14ec2874ced8c2a 0x2a3e07e8a8e9aff 0xf326c0c5850351) (w 0x13dc6bf4d838372 0x90602b82409aff 0xcf23afc0570ebd 0x15c4a1433d80ae)) (q (w 0x1a2602b86889287 0x260a1adc05706b5 0x15c491498380ae 0x255602b89549247) (w 0x2492470c05711c1 0x15c523492580ae 0x28c602b8a30948f 0x5241dc0571075))) (q (q (w 0x15c46a401580ae 0x6e02b801a91ab 0x2d6a00fc057003d 0x15c5b14b5b80ae) (w 0x2aee02b8aba96c7 0x318a5c7c057171d 0x15c5e14c6380ae 0x1ed602b87b49787)) (q (w 0x2cfa558c0571561 0x15c66d4b3f80ae 0x15e02b897699b7 0x2a4a4bbcacb10f1) (w 0x30c45f4a938496 0x543b44d858f0e 0x362608383129b0f 0x19226c5c36d0dad)))))) (q (q (q (q (q (w 0x16224f9ca6513e6 0x33363298425199a 0x1d4a6c6c13d1506 0x281a6c7c015003e) (w 0x7541568d918b56 0x365600f87429b27 0x3632666cccd0279 0x124a6c6c3610c52)) (q (w 0x158c4f94d97878a 0x366615f8c6e93e7 0x361e00f801b1b0d 0x15240cd857b0a21) (w 0x66c2bd85169b37 0x7c39b4d9d8a92 0x2e345234d9f802a 0x2fd61c28bf49b43))) (q (q (w 0xe141204da3924a 0xb3c46486769b4b 0x2c3462b4da78c16 0x36ae04180409b53) (w 0xb7a6d6c34f0c91 0x14fc6154daf8bea 0x5400d8d949857 0x32d412283929b2b)) (q (w 0xd3436b4db185be 0x36bc3224db3868e 0x36de226815e9b6b 0x19ca5fbc38517ed) (w 0x21c2c44db9870a 0x36ee09e8653010a 0x320e30a83851905 0x36f600e80130ea5)))) (q (q (q (w 0x45c12080890ea5 0x36f409e81370232 0x36fe4c48b789b7b 0x1ada6e0c60f0a69) (w 0x368c5414dc3869a 0x158c2834da38cf2 0x2ebe4708bae9b8b 0x51c1ad82a90169)) (q (w 0x371e0418135027a 0x44a6e4c0950169 0xac41204dcb80c6 0x153410c8dcd8556) (w 0x1e9c1ad8dbc9b9f 0x374608c82409b7b 0xd6c09e8137010a 0x64a6eacc831ba7))) (q (q (w 0x67c66a4dd78d72 0xdfc1bc82409bb3 0x376e2798c5686f3 0x2fc09e82a906b5) (w 0x19526eec469010e 0x23bc3d34ddf84b6 0x1d5a477c17d02f6 0x32e26f0c0e301d2)) (q (w 0x32e26f1c4db09ba 0x35cc5e34de589b6 0x179a6f3c62910b2 0x179e2a185a70562) (w 0x363a6cfc01b1b3d 0xb346274d8f8036 0xdb41498396989f 0x37ae13681c29bd3))))) (q (q (q (q (w 0x20aa6f6cc29151e 0x36226f7c7550a8a 0x41c3ac4d89839a 0xeac6f74df1820a) (w 0x237c08287569bdf 0x263c49283791b12 0x1dfc3cc87330cb2 0x16643304df3859a)) (q (w 0x33540cb83789beb 0x27d46564df7924a 0x36f2656c61918b2 0xe4a6dec1cb03a2) (w 0xd0405386610b8a 0x37e630e834f0c86 0x37ee3308cd90725 0x25ae1bc896b0481))) (q (q (w 0x17326fecad50725 0x27bc3c84dff8b32 0x1c32700c1b1039e 0x148c4354e038d8e) (w 0x15542a981b1039e 0x381e1b280409c0b 0x3e43464e098a2e 0x66e0cd89929c17)) (q (w 0x2a02706c5ab0a61 0x872540c24112ae 0x43a0e4c2ab0392 0x136c3394e0f81f6) (w 0x2af60398abc9c23 0x37fa709c5850481 0x9941204e1595aa 0xb3c0cb82409c2f)))) (q (q (q (w 0x2af270cc2f105ee 0xf1c24a4abd855e 0x6f42914e1b8996 0x15a467f4e1d8b2a) (w 0x174421785cc99ff 0x38862dc86769c3f 0x388e2bc83b70a2d 0x37f2712c37d1b99)) (q (w 0xa4c6ff4dfd86e2 0x38a61e2848e9c4f 0x19da715c58f0a65 0x145a716c15f089a) (w 0x38be2a581a1077a 0x381e0d083bd1c0e 0x117a718c6010a25 0x11c2924e3382d6))) (q (q (w 0x41408387429c6b 0x2d065a085709c6f 0x26c25e7c167179d 0xdfc18e49b182ca) (w 0x38ee1e28bc49c73 0x38f603083c507d9 0x32ea71fc6c719ad 0x329265dc3c9078e)) (q (w 0xf147154e41837e 0x390e0b588d09c57 0x2f250bc54b142d 0xd340c94e45812e) (w 0x64a723c2e105c6 0xa945e644d789ae 0x37762618ddc9c93 0x26826c5c3691b15)))))))))) (q (q (q (q (q (w 0x392e30a85b5070a 0x902726c0691345 0xc7430782d31c1a 0x2d6a727c61906f2) (w 0x278a5adc72306b6 0x32da728c0f90792 0x13746c74e538536 0xd6c3284e5589b6)) (q (w 0x15fc26e8a469caf 0xd6c328864f197e 0x291e3bf8629171a 0x7ca44bc187112d) (w 0x15843d74e598516 0x3c45144e5b8caa 0x6242804a298922 0x397e13285ba9cbb))) (q (q (w 0x18a4337844b14d5 0x25b60b3896c9cc3 0x1eaa068c16701a1 0xfb2474c2e511d2) (w 0x16a42994e6388c6 0x399e03f8c889ccb 0x144a734c2871209 0x14c26c0c50f1b02)) (q (w 0x6846154e6b8b6a 0x15dc4074c2b877a 0x39be15e812a9cdb 0x22641208e690a69) (w 0x3992182c2d3060a 0x15fc2f34e65879e 0x90402b8e6a8bcf 0xedc49f4e698c2a)))) (q (q (q (w 0x39ae15585e8927f 0x39c62d385a91569 0x1954739c57f0481 0x1944303862d1666) (w 0x39de1be82409ceb 0x2fea73cc2ad13cd 0x1f0412045a98b52 0xd8c2d78bc28f83)) (q (w 0x12ec3294bfb86b6 0x6c471544bb8c56 0x36961be8da49c57 0x2ce25edc53b17b5) (w 0x34ac3284b3986f2 0x39ee2628a8c9a57 0x2fc05b827d0571 0x39f61bc875e84fb))) (q (q (w 0x39f41bc860f0609 0x39fe22a84ec860b 0x1b4740c1650229 0x3a163468db29d07) (w 0x2a3426d84dd16f1 0x384e3168e129d0f 0x1f02744cde31519 0x1f06329858506f2)) (q (w 0x3a2e2c184c30c99 0xb7a746c4db1b3d 0xdc2894e8f912e 0x19c08940398072) (w 0x1944725835a9d23 0x9042db83429d27 0x18b42c18585156a 0x1f4c32886550c56))))) (q (q (q (q (w 0x194470986548b6f 0x75471c4e1386b6 0x16146ef89929c73 0x377e32e85ce9327) (w 0xd0a74ac2931b65 0x164c0594e978b6a 0x11a404384268167 0x130e2c183b70986)) (q (w 0xb7a74cc5611621 0xc1459c4e9b8306 0x186427b89931c26 0x2ce630c8e389327) (w 0x35a2055c2790155 0xc7c6274d698c7a 0x388e2a38e22989f 0x2bb271cc5411cc9))) (q (q (w 0x13744f24e658826 0x2cce30c8b3293cb 0x2baa2d4c5410b51 0x185c66d4aeb8492) (w 0x24ae3c3892a99b7 0x327245fc787117d 0x260c5404c9d873e 0x381e03e8e069503)) (q (w 0x2fea70ccb771c31 0xe7c6794bfb8cf2 0x369e3028da699e7 0x33fa6f9c31f1be5) (w 0x15442014cff8aa2 0x32ee1cf8cba8807 0x25f2059c5530165 0x182c6a7497d837a)))) (q (q (w 0x37b60038dec9a9f 0x291a6eec07f1bb9 0x73c6de4a478cf2 0x25be591896e9b7b) (w 0x2d6a6e3c0131b8d 0x2ba464b4b5b8a86 0xf8c0e48588992f 0xb3c120842107ca)) (w 0x4412f81ab16ee 0x1844242850d17de 0x1304178860b0ca6 0x7261b080ed05ee)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(4,139100503318697),(7,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(28,1044961022799061125),(43,1040433780048076967),(78,1652879341253935148),(83,1819524075560099884),(84,8707894634869595381927),(85,126455716831369),(89,279808000370424893023302664236),(92,7674638250120938897544),(104,436871705521192977),(119,990907379897245829),(144,8191210156570895892622),(149,1040432681274720431),(160,1004423675800354956),(161,7674638251220450508936),(162,1004423673317326988),(176,314468810091802611547632033836),(183,571985728915503451014106456151),(184,53330340872217),(185,1135039063399309484),(186,218259904036963),(187,224307217989731),(200,10773132750418941878276),(201,10773348923201055662084),(202,722987208006830026910370938884),(205,9335097462319832473769),(212,810742502202318980),(213,1026915284316102788),(214,1026919682362613892),(215,1026919682631049348),(221,463926292795170823),(224,10846928735012546469894),(225,10847144907794660253702),(226,10847144912193109417990),(228,16980050101),(237,819750800968704134),(238,238717171012993045),(239,1035923583082487942),(250,486445391383273513),(253,100617462030469),(254,4612194981816908029993),(255,69827377856572),(256,2150158270771006118244577152696359),(261,982950687764386498554651525143),(263,140754468765877),(264,391843405828792327),(265,508963386433019940),(273,8117513229724589768740),(275,122601385639958),(279,1806001728584532012),(283,572019281995743291),(286,8523726907),(287,15089679871965743341574),(288,102266259734690),(311,30239925592079),(313,1216014784571498502),(318,594274089346039146732810502280),(347,9076653869361651925031),(349,140212619979117979238817142179346224562180),(357,163425616602537183589726994436),(386,42207978913407577722433927455618367638),(388,21104030009139818081447655068085469228),(390,90713736257556),(392,631424986976139899957829845014),(393,855785096552431766),(397,101167217877125),(412,1135011022027194523),(414,571996610207115187458072174742),(415,1108009767241474203),(416,563017031214342189),(417,8781695141208258961583),(429,139100905914530),(434,138554573168781),(444,105015642783906),(445,1148553160883421371),(451,262474118076930293647676858374),(461,80273342496835),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(472,178127595208773),(473,178125984538628),(485,1468220762757849094),(486,1468229558850871302),(490,126457663250566),(504,1513271053555212304),(505,8412530502476195242009),(508,15053020595190753755202),(510,923326993851793540),(512,932334193106534532),(513,279807395833728110513388732462),(514,986377388634980484),(515,62126568210473),(516,119860593524899),(524,229701174859841555),(526,8560320698774741164228),(538,38387453479846891496267846),(540,1216024130420334598),(541,1842030525603495980),(542,563012082741321796),(550,131957436235919),(570,1751949738842415122),(591,1801492083522560018),(596,139652943691931),(605,139104060399804),(609,139103590523025),(619,262473513614020486333089488900),(620,7181475908),(623,91813382119446),(634,5839020087),(636,15436906723),(638,37782953708079925550268453),(660,67),(661,131404995559591),(662,55531914371117),(665,1071984270166769830),(667,8523422683936004055175),(679,270245118056210477),(684,563017031214809165),(685,67627347927078),(686,572019281996005414),(687,20771337609745775615891122542405337132),(696,13429734148748914294828),(697,901257829432699492432431382569),(698,13429788191944442740780),(708,1080994217999302828),(709,1135039063399170220),(710,1135037413527748780),(720,13503521126143398363182),(721,13503584177088541343790),(722,13503584176538181550126),(724,1108018014988288207),(731,42540448223624421556576783449265201278),(733,1080995317645164718),(734,1144046262788145326),(735,1144045712428294318),(753,144296838723706290810587421937615168020501),(755,77380661434357071431966889),(787,14905536733288342437946),(794,1144052860663341242),(796,563009333827764284),(803,4612235513113438953532),(812,846777347407683732),(825,1153061708313116862),(826,125355601207437),(832,1751936540138848260),(833,391858252256043033),(834,1769950938648330244),(835,1787965337157812228),(836,633901471333153050184327233708),(837,1751958533056086060),(838,1823994134176776196),(839,3318039),(840,1842008532686258180),(841,7748447747163028619411),(844,3252489),(845,3285257),(846,3318025),(847,3350793),(848,3350797),(850,3350799),(852,3252501),(853,119860593524822),(854,3318037),(855,3350805),(857,1148557009375109293),(859,262470492037476332793191841836),(861,3219749),(862,3252517),(864,3350821),(865,3186983),(867,3252519),(868,1148518522240155798),(870,3350823),(871,1769972931565568044),(872,14646976032994075500562),(873,1783483730447679532),(874,990388907281733631615105925138),(875,1819512527466643500),(876,9408695262688423854230),(879,1031424932129874068),(880,14352044320389790793794),(881,14499618272979467206722),(882,14794766178158820032578),(884,69826370846779),(887,1499283),(888,3350847),(889,32040076413534074168787010),(891,3219781),(892,3252549),(893,3318085),(895,3187015),(897,3252551),(898,3318087),(900,14942340130748496445506),(901,32988368936977),(902,14610298737421724516418),(903,1837518131762454546),(904,1148557009375518910),(905,14757962780698666025018),(909,3285329),(910,3318097),(911,17613609726801645310645872814238875652),(912,15053110685878018850874),(913,9076883578782177681577),(914,828762948495523990),(916,307041169708493862060008505410),(917,3318109),(919,14832074838),(920,68723637919792),(921,824258248953725061),(922,80273342496875),(923,756685010740740136),(925,1026900988382969956),(929,1134987379439861884),(932,1143994578694602878),(935,1080944183911415920),(936,80273342496854),(937,819735405523927094),(938,1035908187637710950),(939,80273342496792),(940,80273342496864),(942,9408924972110828724393),(943,8523251547150365327510),(948,810728206269186100),(954,1010196855158174857030877593632),(958,15053034108739421585474),(964,54429382639636),(970,17614238573116594006839822205619388460),(974,68726255394893),(976,307042076661112988414421516332),(978,9261305965378909757502),(980,68726255132717),(981,486444288650321940),(983,486444289657053225),(984,9408974522152426127550),(986,633901773564598946092073427106),(988,144295842390971137499199861702962712723460),(990,454893802491289620),(992,626473226191728014465747501218),(993,463926291520200745),(995,563003284902903825),(996,140754468774069),(998,633901773527669423098173849748),(1000,463926290647785513),(1005,454900949786730537),(1011,9408974516655337750718),(1017,2150098844208105591415719610859524),(1023,119989097627488584571437060),(1027,1491011),(1028,2150098844208105591415721020260358),(1034,14610298722576773791788),(1039,68915560935102388437680265),(1041,486444289120182308),(1043,8560329705973257527462),(1045,8560329705973257527465),(1046,1139543212447031525),(1047,2435078315666797805572),(1048,9445872513899875238061),(1049,77380587633869427754893516),(1051,178128199131140),(1053,77075810226508334890238102),(1055,2048766033420227578026672261546020),(1060,56630687752199),(1067,56631426015279),(1073,279256165937225769),(1078,508950742452011053),(1083,2535563670948496279326199804018734),(1085,53330475032593),(1087,4706083583113257583045430704406660),(1091,463924093772251215),(1092,139105000063164),(1093,262460819671553603842240454660),(1094,9076653868811761819798),(1095,69827377741886),(1096,69825297276990),(1097,8523332619641111781512),(1098,463909248217432086),(1099,21103644531929143198848045331077283846),(1100,1071984270166614182),(1101,572024230469492798),(1102,67624126308374),(1103,51682885394454),(1104,34088551882774),(1105,1153061709319864540),(1106,9113538349759926034565),(1107,8744567407048492089396),(1108,60480052568134),(1109,12950091770787864870978),(1110,1153061709319733436),(1111,1148519072331514006),(1112,1148519072331612310),(1113,423386197419933718),(1114,572017632124526614),(1115,572017632124526662),(1116,1153061709319864508),(1117,2251609936497372893390938420232236),(1118,69827176415287),(1119,1992356458997280194564),(1120,1112492474403037332),(1121,30240126828564),(1122,626473224678613065226743316512),(1123,9445872508951536042172),(1124,9408924976506190790818),(1125,103366442524819),(1126,896315842521899142),(1127,55528894382125),(1128,62126567981073),(1129,218258158952452),(1130,77380587498732848208527522),(1131,139105066270744),(1132,140754603188405),(1133,8781695141206178586793),(1134,563012082607030308),(1135,7010591510958125162646),(1136,1148522920622260386),(1137,8117450201325408387220),(1138,8449599681043237249172),(1139,1044936279962443912),(1140,633901772789227611178028793876),(1141,69825498669118),(1142,569516195697485668369336287366),(1143,1148519070989205558),(1144,572019281996005438),(1145,3006791),(1146,77380144857964063808397509),(1147,77380587593332631719485609),(1148,572008835561537558),(1149,32989040254996),(1150,69827377725500),(1151,69822679744544),(1152,68726725271643),(1153,454896551270432809),(1154,9371842310234642235534),(1155,127558718603428),(1156,103913848479780),(1157,68725651243059),(1158,572010484829143110),(1159,13540387581146570522690),(1160,2271904730338006202848682145497134),(1161,21103766337815877488550785764095967295),(1162,90712930852902),(1163,17614319611137471145937248689284505606),(1164,1842030525804879918),(1165,238717171281231877),(1166,34088551882790),(1167,9445881522749001547998),(1168,32039854985043497856811012),(1169,76171182117838041390874820),(1170,1139514621721690274),(1171,454892702644117542),(1172,76473782453557429774450736),(1173,885524789128048197636),(1174,68727664902197),(1175,563012082606932016),(1176,32989040255012),(1177,1148540515157377110),(1178,274749817195208742),(1179,67627213692964),(1180,828762948898160788),(1181,62129655382057),(1182,9335178523264364986522),(1183,1139538264443338957),(1184,454917442998018089),(1185,74355727132377067843403924),(1186,9224412492627606724791),(1187,454892702778163205),(1188,2150098843603716468584700197396484),(1189,5132058759699407531524040141357188),(1190,8855464076159572877366),(1191,633898146676441616215547707565),(1192,9445818464106941382829),(1193,563003283896442905),(1194,633901471333153050184327495884),(1195,1148555905367113890),(1196,68723033899040),(1197,563003283292422169),(1198,4685909891719534927897),(1199,30240126844950),(1200,68727664943149),(1201,10805075984),(1202,563012079385387040),(1203,83015275585544),(1204,508960090515308561),(1205,67102135280663800927486102),(1206,436871705521209361),(1207,38387896282777701094899756),(1208,83015275585556),(1209,563017029805252677),(1210,846777897297813668),(1211,16912310364),(1212,131404458352762),(1213,70126147164369276082561146),(1214,56628540219439),(1215,9408965512754617892927),(1216,38085074311363111413989420),(1217,103915996954786),(1218,9408947493954839863391),(1219,1126021967399051474),(1220,140202498285778),(1221,508962286787174438),(1222,936845489248239752),(1223,828761849185280148),(1224,53332622835737),(1225,348491351847931261391477010013630340792470),(1226,69825297104947),(1227,609126650398519927660924878935),(1228,9408965512754617868478),(1229,1148553160883396798),(1230,247720521641435143),(1231,15089828501747556081668),(1232,9445881522749001547966),(1233,238708374114467845),(1234,810742502202318997),(1235,391851654179504150),(1236,391851654179504153),(1237,1044961022799282309),(1238,47833453846550),(1239,990895282853150867),(1240,62126433706001),(1241,563000534983155732),(1242,572010485164728400),(1243,572010484829044787),(1244,572010485164728352),(1245,9076653869361651695667),(1246,72845455256526777146785932),(1247,62126433837088),(1248,1144006670839177256),(1249,1126035161940942995),(1250,572010485097619526),(1251,945853788350218387),(1252,68726724976693),(1253,12282151059),(1254,2150158270771006118243477641109550),(1255,990912327162527892),(1256,999887088206897294),(1257,563017031214735452),(1258,32988100558865),(1259,83018967040070),(1260,1044961022799618212),(1261,130299712094256),(1262,59380406312996),(1263,9408924972107674493094),(1264,60480052420678),(1265,495452589698629654),(1266,1148531716178313370),(1267,7674638264415596716168),(1268,572024230469492830),(1269,8117414164280642797713),(1270,631419243840446821342454792354),(1271,60480052568102),(1272,8892262985418631422092),(1273,55617266090229096805867612),(1274,1144046262788087982),(1275,314470321470415540720478142508),(1276,17614319690372888063741565640026431525),(1277,1139548152262303761),(1278,495452588557656105),(1279,7748515297857360601148),(1280,69827377872990),(1281,563017031214735420),(1282,463893304023654407),(1283,8781474434586324025489),(1284,828762948495548566),(1285,1126004373065261234),(1286,454892702778204165),(1287,53330475089945),(1288,88255311515560969450618884),(1289,9076843046387410083975),(1290,572025879736934494),(1291,1148544913941799047),(1292,9408911461862038323366),(1293,69827377856604),(1294,8191210148874247389329),(1295,936845490254913671),(1296,8449437547608159715461),(1297,9076874545743393079471),(1298,9076626847213997645974),(1299,626473526762809314453939830934),(1300,455617247499249268558897274962),(1301,572019282331623472),(1302,9408965512753543889007),(1303,131951059410985),(1304,77075810226509984157679766),(1305,8117414159882596286597),(1306,56631627399206),(1307,262470492332655769768214151186),(1308,1071978770998018193),(1309,9298239956233342033961),(1310,1085495068914893005),(1311,69827377872958),(1312,633902378211998707192077582498),(1313,77380661402821421431185430),(1314,633901773564567414845756317716),(1315,1148557009711144984),(1316,69827377455136),(1317,68723436593188),(1318,77380587593332631719485585),(1319,216195324518277137),(1320,508929300297359377),(1321,140754603188412),(1322,120960373129285),(1323,4612194978515151822873),(1324,4612194980714644938793),(1325,47833453633555),(1326,572024229798355023),(1327,846777897163571333),(1328,68723436609568),(1329,68916889132202542184530068),(1330,563009333827960868),(1331,508960090381459488),(1332,2150190453584585897409895756611588),(1333,9445881522749001416894),(1334,131407545245744),(1335,91812442480676),(1336,91820294275113),(1337,14647012062339038109700),(1338,123314603042287727034376258),(1339,8275537589216073184804686313168962),(1340,42041703709569996652487871197344858257),(1341,508967237811044429),(1342,495452590638030889),(1343,14462814841979846180910),(1344,1148517422460141730),(1345,1148557009375428796),(1346,7584178217),(1347,1153061705090981983),(1348,25994340335139282386731012),(1349,14905536726140107472942),(1350,1153061709319749815),(1351,47832917008403),(1352,34088551653395),(1353,5963280981679716535897700746731526),(1354,508963389318750249),(1355,9445872501801958228035),(1356,77380661294717437517365296),(1357,391851654649405465),(1358,75319768064036),(1359,37480611392548597437677612),(1360,572019281996062790),(1361,69822679752751),(1362,33539064520742),(1363,37480611536681379444654146),(1364,2271899778577775274351287710793772),(1365,139104999669869),(1366,9335178504565552955440),(1367,463924642386993193),(1368,9408924944619749523601),(1369,247725470047715335),(1370,1144034165945630846),(1371,936845490254913669),(1372,130299712094288),(1373,8043699247229109936261),(1374,779215655006249095),(1375,391843405828882440),(1376,563012082607079492),(1377,138553766846531),(1378,16912310332),(1379,572025879736918076),(1380,441397847553171511),(1381,8389484636),(1382,11953832471271372431369),(1383,69822209974304),(1384,68725651243067),(1385,61026116952096),(1386,69827176046639),(1387,81915763957768),(1388,846776247023599764),(1389,454889953395154949),(1390,307042983687519092713074475057),(1391,9408947493957323702462),(1392,486444287844851717),(1393,2545947948336170573830),(1394,277330608654923736974124138512),(1395,72539681652918763341316112),(1396,7181475876),(1397,37480832969660160073408558),(1398,342311506240749574),(1399,2435204416456364179460),(1400,17614360195764021198591594200123359236),(1401,262462330902642123870004674578),(1402,311992928758668593755471593516),(1403,30239858483222),(1404,391835709247488007),(1405,247725470584791078),(1406,2576128491365168170659189658861612),(1407,68725651120160),(1408,8389361723),(1409,1026940575633997924),(1410,14942367147398458343440),(1411,1819512527466668073),(1412,15053047628335000698926),(1413,572010485164728345),(1414,56631425687559),(1415,56631627227183),(1416,59380540940324),(1417,463924644199129120),(1418,224305472905220),(1419,77078319285480922382450878),(1420,178126320082948),(1421,59380540940356),(1422,55531578957860),(1423,9408965501757622247602),(1424,9408979012556504359090),(1425,8523702366),(1426,69825297104955),(1427,8523595835),(1428,56631627014151),(1429,8892375587506359509128),(1430,1153060609606778989),(1431,572024229395554336),(1432,2804215865172004241414),(1433,8892375605650314944687),(1434,2435204417556077133828),(1435,108312969494662),(1436,1040432131183337622),(1437,22542538678277),(1438,423386199231766547),(1439,9335115471767049961634),(1440,277331515939669825596911108140),(1441,2029367050631890780169),(1442,91812442480648),(1443,120960373522613),(1444,105011884277854),(1445,572024229395554366),(1446,8892357561009866678372),(1447,68727060545581),(1448,139100368994468),(1449,56631627382820),(1450,14905473675745324285998),(1451,563017029805285453),(1452,131400163344478),(1453,5192923330552536308345291024965794),(1454,1085481319381696648),(1455,572025878663061559),(1456,311992929976338370547801489474),(1457,633901773896662832675353378978),(1458,486444289656987689),(1459,121502545199136),(1460,76771438557433324471173196),(1461,131398552559654),(1462,122408425186410819356295234),(1463,119688342092277903713206338),(1464,9076883579334148350118),(1465,906210194089666827543604756526),(1466,12027736546106338050089),(1467,103366442524835),(1468,1080983771162443888),(1469,486444291670548557),(1470,103366241173668),(1471,68726725247067),(1472,68722698330144),(1473,2576175536713659888926703575646268),(1474,62129789599789),(1475,8117490733720645304465),(1476,1153061709319905485),(1477,8892267488468502978700),(1478,9445881521099734130863),(1479,828761849185288354),(1480,8412548563055132721192),(1481,463926291117498400),(1482,7674566190327676338309),(1483,1468220762757849127),(1484,8560081976655523119113),(1485,56628540227631),(1486,463901001544548359),(1487,144296838723706290810476723457673614475268),(1488,56631426162767),(1489,1148555359906676919),(1490,906210194052750820848292970534),(1491,98414478770258),(1492,77077913394053208803508400),(1493,77077913394052657503928489),(1494,32988368994321),(1495,5172623571047844377542671662915746),(1496,130300517253180),(1497,20605326109424016879879445022568448066),(1498,9408947495606859612358),(1499,4686036006804967399511),(1500,108313439436965),(1501,120960373547156),(1502,55528357437448),(1503,126458804101254),(1504,563012083211083824),(1505,77380661434355418943291554),(1506,122601385640006),(1507,9445872513900143747292),(1508,563012082606833724),(1509,563012082606833717),(1510,508966138030718993),(1511,508960090381033489),(1512,1044942874816946247),(1513,7674638263316085088392),(1514,120960977502356),(1515,9445881521099733712991),(1516,572025879736918108),(1517,1085497268072390820),(1518,824251100920053800),(1519,815243901531111464),(1520,609136019573626447386241253544),(1521,8523251547150365376678),(1522,1031425481885761669),(1523,572025879535558743),(1524,563003285842878496),(1525,8117513257767505510534),(1526,9224480049372071608498),(1528,53327991848980),(1529,9076870068535266394247),(1530,1153061708514443439),(1531,9445881505701805949078),(1532,9408911461862038323398),(1533,9408979020801432281250),(1534,1148545463832297679),(1535,9445881521099398504670),(1536,69825498636355),(1537,55529833930793),(1538,70126147096801536703266948),(1539,1153061708514320574),(1540,1044925280349356118),(1541,129757943210148),(1542,1148557009711145135),(1543,9445881521099733852350),(1544,8523538499),(1545,68723033915428),(1546,8560050449806849876005),(1547,62128782958640),(1548,131398552535110),(1549,1044961022799421573),(1550,4612240016713468903485),(1551,572025879736934455),(1552,6308945987),(1553,391847256133115929),(1554,62126567923729),(1555,508960090515251217),(1556,47832447107091),(1557,127008962322565),(1558,69823015346224),(1559,1153061706366836926),(1560,8117490733720645353617),(1561,69822679760918),(1562,69822679785494),(1563,572004985123282969),(1564,69826572509251),(1565,62129789599785),(1566,7674768869354546274440),(1567,8892253978219376681096),(1568,9445872508951536042165),(1569,9445881516150992003248),(1570,13503584176538181550119),(1571,9408924972660920205478),(1572,2576128490155799620174094440783916),(1573,1148557009375502556),(1574,13503584177088541343783),(1575,1040432131384615062),(1576,9076820502547864535190),(1577,262474118076966323544475885574),(1578,98967322140813),(1579,88859848212345678522023942),(1580,1040457421293019305),(1581,101167217918116),(1582,119860593524760),(1583,423386197889835030),(1584,423386197889835033),(1585,77380587633858430155210914),(1586,1139542659805069424),(1587,8560068465856640852101),(1588,252559716987521837668862312452),(1589,15053110685878018891834),(1590,563000534513369133),(1591,391858251249369095),(1592,1468229559052197894),(1593,572010484828921878),(1594,9408884439712303276198),(1595,125908847050900),(1596,572024229395619895),(1597,109411541114962),(1598,116011832631383),(1599,423386197419933721),(1600,1080994217999302797),(1601,1148555359436914863),(1602,140754468945981),(1603,138003474841748),(1604,7674633757517434462344),(1605,563012082606768164),(1606,1567320846287716433),(1607,110016824881920225047052356),(1608,4685909891720273322016),(1609,981897982155816976),(1610,62127776063527),(1611,2292162378722577750530310229311524),(1612,69826371084375),(1613,572017629976780822),(1614,3763487110841554223108),(1615,2576128491667288936085707345477676),(1616,124809335308436),(1617,53332622811168),(1618,262463237744553761983627837444),(1619,163424407381515613988601249796),(1620,1652857348336697348),(1621,18611342099260499994968268333337944110),(1622,76775645023141753464930473),(1623,8892402627796626940069),(1624,1193512179262144556),(1625,19948751844240868136501252),(1626,2028404386586195586886435954900998),(1627,262460819745340580137078677510),(1628,119860593524832),(1629,262474421489161483201370275844),(1630,1139532215585701912),(1631,139103053660184),(1632,14905446626106859135008),(1633,495452587550883862),(1634,572013781216305199),(1635,454892702778335252),(1636,1012666085185398941849200246788),(1637,8560118009301034123397),(1638,626473226597592430476898074772),(1639,32040076413534073967444034),(1640,572024230469533775),(1641,9076653869361651949734),(1642,846777347407683748),(1643,119687567288493311217205314),(1644,13503521126143398363185),(1645,77078245444448234050519202),(1646,572025879736934462),(1647,906210194052786850746367066150),(1648,441403896880578610),(1649,1071983720276615337),(1650,572025878461669447),(1651,572025878663061566),(1652,572010484828921881),(1653,1463728156904374316),(1654,1148550411634647206),(1655,1085498367583608998),(1656,572025877991931983),(1657,32040297760945562395926534),(1658,1112492474403037317),(1659,463904850171043881),(1660,463901001410486280),(1661,1085497267938148548),(1662,574473699137772625688639185032),(1663,309519165997544756919495245870),(1664,463901001746030614),(1665,3800421122591875735577),(1666,283753167957860388),(1667,2804215876716876439558),(1668,4685972946511357853718),(1669,807167736727741344533778341910),(1670,8449599693127864754198),(1671,508967237542346769),(1672,9445881521099197178046),(1673,1071984270166507591),(1674,26297199033400584453537796),(1675,1148557009375518903),(1676,4827785482278566801817606686490711),(1677,68727664844845),(1678,3210048751038498021398),(1679,8892375605648435896495),(1680,88859811120683203371794438),(1681,549493036447842323),(1682,423386199232012307),(1683,995365343147515929),(1684,391858250309730311),(1685,77380587498732844852559966),(1686,76473265944723366846775390),(1687,76169005104756330836492342),(1688,68726724984891),(1689,572008833883758630),(1690,4501469469831491633191),(1691,4095641094161963606038),(1692,10773132750418941878293),(1693,119688342114800850189107244),(1694,4685936904520669257750),(1695,33551491978487742350098473),(1696,55617340021349719261298740),(1697,55617229331862682975256628),(1698,55617340012335922936791142),(1699,55528894341140),(1700,8389492795),(1701,1130473333042503774),(1702,74357498236005667501957255),(1703,9261094287949012394078),(1704,26391030702085),(1705,7181320242),(1706,1148550411634393254),(1707,62129655373895),(1708,29140078370836),(1709,490917101146767368),(1710,572019281391763503),(1711,7305658333200229924999),(1712,69825297096763),(1713,1148550411634647238),(1714,9408695262138332397718),(1715,1139543212245418148),(1716,1837537925454864445),(1717,441397847687389234),(1718,68726725247027),(1719,66497561474192870334038068),(1720,77078319244922132490059878),(1721,1157565308946219104),(1722,14905446622258300067881),(1723,1148557009375445175),(1724,1643850149081956356),(1725,1107989974287311011),(1726,495452588557590569),(1727,1085497268072390852),(1728,626467786025566774630070681732),(1729,98530332310453589293457414),(1730,1992356458997481521156),(1731,981897982156111924),(1732,855785096552456327),(1733,1819512527802261548),(1734,77078356079875580388180116),(1735,981897982156128310),(1736,72846303851798962166349969),(1737,1085494516071653521),(1738,1135026966690889852),(1739,109407246106646),(1740,391858251249393671),(1741,1085493419445690537),(1742,1085493417432424617),(1743,981897982156013608),(1744,633902378359595188227398795426),(1745,77078356138423477673042082),(1746,140200551743650),(1747,631422266007385873780386922658),(1748,88859848212345678522023959),(1749,7231862348606625349765),(1750,68726725247029),(1751,67623992074276),(1752,2028404387190916764624879892971526),(1753,1819512527668027438),(1754,563000534983155748),(1755,72544367756494956485935254),(1756,1153061708313116847),(1757,5132068672287477190466749028532369),(1758,626467483461813756522984013878),(1759,77077876428495371040817264),(1760,9076843046385531379878),(1761,2150158270771006118243477641142318),(1762,563012082606833700),(1763,5131994374424177701526197203173509),(1764,6494042131851214160008),(1765,144128933447737351),(1766,1085469776657326242),(1767,72844643581776435227148424),(1768,95669055668379),(1769,76472675441733133845823633),(1770,42374274434313760621544240701655646353),(1771,14315123785353289572356),(1772,1031427681043259561),(1773,88859848225856477404135430),(1774,76472122016892924422422673),(1775,4685981953712290521136),(1776,99515802632216),(1777,140202699489376),(1778,1148540514352070752),(1779,9408979014206442307680),(1780,62126098341920),(1781,10847144917140509089798),(1782,10847144930335655264275),(1783,59848580340443732211957862),(1784,100615448461408),(1785,6752323575428915626008),(1786,572024230469156911),(1787,76471605571119701638324386),(1788,14905541237437054664757),(1789,906210496653181138926179958844),(1790,69827176136751),(1791,572019282331172911),(1792,6752269531131325227032),(1793,10884056434532395089986),(1794,100616656707691),(1795,9298240002965606924421),(1796,5111761501465224958596606862622853),(1797,122406949266701350246432772),(1798,74357830281905344559308966),(1799,391843406298685460),(1800,1153061708313092286),(1801,9445872502353861918882),(1802,572024230469533743),(1803,102266125434927),(1804,6936804533563708219540),(1805,463924093772226582),(1806,508963389318815791),(1807,62129655373872),(1808,77078245480477032680243375),(1809,132506520756388),(1810,9408924950117307719842),(1811,69826572550191),(1812,109407715909714),(1813,1044962114592628775),(1814,5172633493308612027649046307143830),(1815,129757741392005),(1816,1112516666678870180),(1817,101553901355195060925857825),(1818,463924642386616327),(1819,1135007721545826428),(1820,132506654990502),(1821,122608901873746),(1822,1044949475913162761),(1823,89162190343223924555874370),(1824,17614360195764928077432756408097587204),(1825,62128917037073),(1826,7674777876553801015432),(1827,88255274419400942389723140),(1828,62129655521297),(1829,1153061709319823535),(1830,238708374114541573),(1831,596757225156310956348273868950),(1832,495452589698260999),(1833,2292174746032384111998074867736582),(1834,1148540514217672758),(1835,9445872513898734010530),(1836,97309530816520),(1837,633901772789619450735701172265),(1838,486444291670319145),(1839,1080995317645164591),(1840,9445881522749001294014),(1841,8560221604188903317640),(1842,418872699906048006),(1843,936844941103202449),(1844,631419546256495266526410383522),(1845,72846562344937562890952873),(1846,9335137999111571931190),(1847,1040432681274695731),(1848,8892407130847169839230),(1849,9335137999111840972962),(1850,42540427923886377474907663915743109282),(1851,1148522920018280610),(1852,8892267488468502978696),(1853,1153061709319430239),(1854,8523224525002107011222),(1855,436900846203306001),(1856,13745237663752),(1857,22541666254865),(1858,262463237855265752722788368388),(1859,77380661434356519864295536),(1860,9445881522746182525024),(1861,1153060609606852813),(1862,9408843893572164190248),(1863,172881056005568493751888534610895322628102),(1864,184665178586136583),(1865,77380661434362019234676898),(1866,14905478176593420918833),(1867,9408884439714383716527),(1868,130299040931876),(1869,270245118056177705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2736124,get4 s2736124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2736124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2af2107c7c9041d 0x5f46d3450d82da 0x1f061ad87c08f93 0x317255ec16d1b8d) (w 0xdf45b14bef89b6 0x18a43dd838516c7 0x371e0bd89249b4f 0x194432a862d1ce5)) (q (w 0x16c42f64e7386b6 0x66c1204e9d88c2 0x3a7e3e086070c5a 0xc72750c3d107d9) (w 0x19ca751c5ff0c16 0x310e2d68c431c4a 0x3272712cbf51ce5 0x25aa752c5970b22))) (q (q (w 0x16824b5c379143a 0x2d8c38848f391e6 0x287633c86291c96 0x3a9e26e85b31471) (w 0x3aa6492819712e9 0x56a755c09d0b49 0x61c1714ead8236 0x3ac602983ec9d5f)) (q (w 0x3ace03681650225 0x2a7a53cc36114f1 0xe5414682971ac2 0xfb275ac169141e) (w 0x388275bc11300c2 0x399a710c4dd070a 0x249470c4e6788da 0x34cc71586649c33)))) (q (q (q (w 0x14d275cc4cd121a 0xdbc75c4ebb9c52 0x180430783169d7b 0x1c442f388e09d7f) (w 0x253c73445e78cf2 0xdf45fc84db1b9a 0x19e438885a717fe 0x5fc3ae437d8c52)) (q (w 0xd9c33245e78bce 0x14cc307858f063a 0x12441e280f10a6a 0x253e2668619121a) (w 0x2872760c1070e91 0x169c50c4a1d8f4e 0x28660bd817f0fa6 0x6c00f80150755))) (q (q (w 0x3b1630386509d87 0x3b1e30782d31cd1 0x3a7a764c2851959 0x1dfc65f879b1d2e) (w 0x32fe62c8ce3088e 0x3b2e11283471969 0x244a766c7050799 0x244e448865f165e)) (q (w 0x1db42608d931ce5 0x23a60c488e89b27 0x25ba767c2c305c5 0xe5a768c5f5165e) (w 0x3d40874ed3814e 0x39423c89c69dab 0x186418e81d90e6e 0x63c3f949c797ba))))) (q (q (q (q (w 0x123a76bcd4705ca 0x1c143848c710936 0x3b6e07c84909db3 0x3b763848ed90936) (w 0x3b7276fc0a70729 0x11c0e24ee188a6 0x3b8e6428398838b 0x367a772c6110255)) (q (w 0x357a773c4b7097a 0xf4c0838ee980ea 0xf45194eeb83b2 0x14f41dc89071b02) (w 0x39f2519c4f70982 0x39c42a089511432 0x254473d888292a3 0x13bc22884b7097a))) (q (q (w 0x25462568b0b09d6 0xb926c0cb071da5 0x1022769c39903d2 0x150473a85a90afa) (w 0x18ac32a8ec50c32 0x13346a74e758ca2 0x3bb473a88829ddb 0x3b4c1a286510c52)) (q (w 0x45408780f112a2 0x11b45268e7c92a3 0x344087876301e2 0x254440085410f46) (w 0x9d454b879492a3 0x12b42e68b0b09d6 0x115c22985610b0a 0x182c462864f0ca2)))) (q (q (q (w 0x3c43af83170486 0x43c54283670652 0xa841cc8345141e 0x206a327c61912a2) (w 0xe5c1b884c1115a 0xd141a38b071b66 0x1ac76980f50d1a 0x204c57c8115021e)) (q (w 0x193e32788070fde 0x2c2c2758e7b0fd9 0x18a441888a2915b 0x1944130864c9063) (w 0x12b441887ed1dda 0x43c0788e7d115a 0xc94327879f0fae 0x1eac39d464f82d2))) (q (q (w 0xf8c5fe48ad8ed2 0x22b40758015090a 0x15fc2c3867d1312 0x76444487c10ac2) (w 0xd8c305861105aa 0x3afc18b83130462 0xc9430c8d7b0ebe 0x22b61a38b068b0f)) (q (w 0x20f41ca8a0f0d1a 0x182c7768d4110fa 0x194a4a8c38306ce 0x293673e835b0afe) (w 0x2a5e0be817b0631 0xe0c4a88a4d0cf9 0x4540358af90b0e 0x8c432784c101ea)))))) (q (q (q (q (q (w 0xc9430c8a971cfa 0x219273dc10f01e2 0x1732777c8010f56 0x1a3436b829315a6) (w 0x9c1a387e90ac2 0xb8c1708a4d0ca6 0x1f943ec82bd0c16 0x39f41b182430462)) (q (w 0x3bb45264ad38f3e 0x22c43f6867d1de3 0x1e7c73e823115a6 0xb841b389ba95a7) (w 0x3d42608ad29377 0x454087804501e2 0x193c1928e7b0faa 0x2b4e64884ec8c9f))) (q (q (w 0x28cc1368927101d 0x36cc583816d072e 0x1f5c7698345068e 0x39ee34687ef1026) (w 0x43c3b2806b01ea 0x1f5c0688af9022a 0x1212327c64f100e 0x4f41dd835b1dca)) (q (w 0x3ba2772c08301d6 0x193a774c1d907a6 0x98473e464f82d2 0x3bce3bf86510c9a) (w 0xb945ed81890f1d 0x15fc329834504b6 0xa342178afc84b7 0xd9c1cb88eb0cca)))) (q (q (q (w 0x3bcc33e825b0ebe 0x13ac2768ca3095a 0x1e1c3cd84cd1dda 0x20c212dcd590f26) (w 0x2ffc47084c516ce 0x3b8a5b3c6290e22 0x1e045b387970542 0x1e3a5b3c6290efe)) (q (w 0x1d7c2b085850f56 0xe5c1a283671112 0x19e43cb82a10732 0x1e0412d862916ce) (w 0x3ac774875684b7 0x13041b189cb027a 0x5ac73e875b010a 0x96e3bf825b02c6))) (q (q (w 0x11c444884331175 0x328c2488495116a 0x1ada3afc4cd164e 0x163c13a831108e2) (w 0x115c22985610b9a 0xd1c1b388c51112 0xa841cc8397068a 0x18a45b386790f2e)) (q (w 0x1e043c3875f0f36 0xb8245dc6190f26 0x4f41a2835b1cde 0x1d5c260808301d6) (w 0x5ac08381050eb6 0x96c07888bb02c6 0x1e0c3bf83251ab2 0x170c696425b8f02))))) (q (q (q (q (w 0x9d434548bb8ac2 0x22fe69488be96cf 0x96e327825b0f09 0x15fc2c282a11ddd) (w 0xc641b3833d072e 0x18243058561062e 0x186476286510caa 0xc942608ed3068a)) (q (w 0xcf63ef811501e2 0x161a327c67910b9 0x1304327867d0706 0x1a341a38d8097b7) (w 0x21544108d591da6 0x3d4078806b17b6 0xcf619e811501f2 0x29c1ca8e95072d))) (q (q (w 0x96c19e87de97b7 0x1d9219ec25b0fee 0x1f5c036806b1cf6 0x11407a833d100e) (w 0x384a19ec115021e 0x384c4284d2d83aa 0x39f4260823111d2 0x36061928619152e)) (q (w 0x2ec30385e11425 0x29341598759016a 0x4e433e80eb029a 0xd8c1188383027a) (w 0x13042c389cb010a 0xc9454b876d1cfa 0x58c0b281398c32 0x3c419e825b1b02)))) (q (q (q (w 0x3b920a6c25b0fee 0x1edc3b68df10982 0xc9412d8d810b0f 0x444036833d02c6) (w 0x2a5c73e45e1829a 0x58c09c4a978c32 0x3ac09e413980da 0x161c09c4d818106)) (q (w 0x58c192825b0bc2 0x534088806d067a 0x96c3ef825b0fee 0x57a09cc25b101a) (w 0x36043ac414d812e 0x14f4483433d9396 0x110405e45e189ee 0x2142737c09702be))) (q (q (w 0x39ee0c081890bc2 0x39f612682450ba1 0x4e609c825b0f19 0x85c665825f035d) (w 0x332e13d824084b7 0x322274ac9710d91 0x30541724ed382da 0x20ac59c89f4982b)) (q (w 0x1944762860b0a62 0x1212771c1cf0c32 0x1e405a4ee581d6 0x22470b4eef8106) (w 0x4dc09e8db30232 0x22601180eb0d1a 0x385e03c80eb1579 0xb8459783711b85))))))) (q (q (q (q (q (q (w 0x17ec2f984711122 0x13344a78b271946 0x39d62608e749b87 0xe6408a828b1731) (w 0x364e3db8d929733 0x6045cc816902ca 0x393a779c1cf05ca 0x13b422888f712e2)) (q (w 0x1fdc4028169099a 0x179c0e78ef30f46 0x217247bce75068a 0x43c0b4838b0cc2) (w 0x27d41428ea301e2 0x186c298882b0b1e 0x186426086511d8a 0x3b8a73aca53039e))) (q (q (w 0x3b14314882b18f6 0xb842fd84c10ca2 0x1e46f84e759cea 0xd6c1548b390432) (w 0x5a40b287b70eda 0xb9415e81811732 0x73c73a834505c2 0x12b44b88ee280f3)) (q (w 0x39d60b488051616 0x1374779c4db1b0d 0x22e454686510846 0x29a73ace750c52) (w 0xe5476e8ef58536 0x13b465184530732 0x5a428c84cd1616 0x9041698e949def)))) (q (q (q (w 0x136c6c384bd1062 0x20145468e4b09ba 0x5a473a83451dee 0x1fc43d187f71002) (w 0x23dc0e780790ffa 0xa44575850080f3 0x39c4507877b0816 0x1d2429883670a1a)) (q (w 0x6643038ea30f12 0x194c25d88690302 0xac42bf8e9f0432 0x1f4c72789cb0462) (w 0x17040e786190c6e 0x253c1d08dc291ef 0x23da6e1c4cd1646 0x43c07883470982))) (q (q (w 0x5a46e1811500c2 0xc345cc48f7839e 0x73c0b488f7061b 0x3a8c4bc853091ef) (w 0x15fc32986070c36 0x1db24bcc6191c9e 0x3ac0b28061157a 0x3c46f8810f0222)) (q (w 0x1edc0e784c112f2 0x19e447b864f11ee 0xd6c15a8d9091ef 0x5a40b287b70eda) (w 0xd1417281811732 0x244a47bc1cf11ee 0x328c4a785f308e2 0x1fdc4028169099a))))) (q (q (q (q (w 0x19e447b87fd0fe2 0x23de0e785190b82 0x60410c82591111 0x183c16982e31cd2) (w 0x18a40e782bd02fa 0x97c12c82189227 0x73c48986c8957b 0x244c1a2830c9227)) (q (w 0x43c08a80f100c2 0x244a186c1cf02d2 0x43c08a80f100c2 0xcf43078a129733) (w 0x73c30c86c91226 0x385c6f84d918982 0x58c0b2876d1b22 0x38ea5ccc4c11732))) (q (q (w 0xb846418c750bf6 0x1edc5cc834506b6 0xc3631481cf061a 0x2e6627b81a11355) (w 0x1d8c633850d0ed1 0xb4c16a8e6913f6 0x5a44b886c90c1e 0xc343d187f71002)) (q (w 0x73c47b867d0c52 0x265a03cc13900f2 0xd9c2c785331132 0x253c2f988910cbe) (w 0x281a186c619099a 0xd6c47bc5b50552 0xa43c48502929f 0x5fc6314d91804e)))) (q (q (q (w 0xe9c4154dc38c0e 0x3b246714e178756 0x392e0248c9c9c77 0x3b5a73acdb31dad) (w 0x3b261b88e958716 0xe2c08780f51c15 0xe62705c2e1128e 0x1e277ac3951dea)) (q (w 0x395203cc1390a8a 0xa42814ef7897a 0x282e1b38a0a9df3 0x2f6c77a82211b65) (w 0x3b6277dc68d17b7 0x3bf62668bdb08a6 0x1c477fc291141d 0x1a3434b8e75014e))) (q (q (w 0x251a780cd470d0a 0x5a46a38f011da2 0x3b44416880e9da3 0x13b46518efd102e) (w 0x201c28c8b0b099a 0x3e407a81151026 0x32ca416c169021e 0x201c40789fb1b22)) (q (w 0x47449e4d91902e 0x1d4c72a8d8f08f2 0x39a450b893f17fa 0x364427b819b1732) (w 0x3e407a87a703c2 0x3bdc6e1411d8c52 0xdf43888b8d17fe 0x18a430a811d0cf2)))))) (q (q (q (q (q (w 0x43c08a882d1036 0x1e9c0f0880d02d2 0x4e403c87ef0a8a 0x1ce0398d5e80f3) (w 0x4760e785450619 0x66e1a2838f1251 0x1d5a1bec2c105c1 0x36ec48980cf020e)) (q (w 0x1e142f386291b02 0x32fc4a7882d8982 0x58c0b5875b00fe 0x1e6c3c281cf0efe) (w 0x5b441649138a8a 0x30541cc482d868a 0x27ec3ad807f105a 0x179c3cb8629039e))) (q (q (w 0x1d5a2f3c5450f0a 0x13dc5cc8a171386 0x244c2f385450c32 0x1e1408e879b0c52) (w 0x1e43c181390f1a 0x14e43078be280f3 0x22441e2858f06ce 0x18642488495116a)) (q (w 0x163c6898a9a823b 0x3ec26f80fb1936 0x1fda26fc5430273 0x31a229cc0fb17e2) (w 0x354c36745e788e6 0x70c63486c508e6 0x9c108824b0652 0xc0455f88fb04da)))) (q (q (q (w 0x201c15f88c31846 0x22d2416c0fb05f2 0x244e4ae88b31c56 0x20b2494c0e50ed1) (w 0x3ec15f88c31686 0x1e428c8abf0a72 0x46461885888a73 0xabc1548241167e)) (q (w 0x253e07289ae927b 0x22cc24883750bcd 0x3ec17c880718c2 0xb9412283988bcf) (w 0x130474949af869a 0x133407d8912967f 0x18a463c879a9227 0x150c75e4b438c36))) (q (q (w 0xdbc266867d1122 0x24f410f4c158cae 0x27ec3ad807f02da 0x19e43cb85450bc2) (w 0x19443bf8c150f36 0xd14260878d1686 0x31862f0878e9863 0x23ec61887810f7a)) (q (w 0xbe419088c30302 0x1e629c878300f2 0x3ae229cc07f1c89 0x1252618c4cd1122) (w 0x3fc1808c79809e 0x344e2608e56997f 0x370e0bd81cb1ce5 0x20aa715c6090445))))) (q (q (q (q (w 0x181c3048bbb9776 0x365c4154e578a8a 0x32844cf8d9788de 0x102c1da83f9090a) (w 0x13042a28e571066 0x3a4e1ec8ca09caf 0x150c5ad8e731666 0x264a5adc4c10c32)) (q (w 0x37c41438ee30242 0x2e646718cad1c76 0x13045ad8e570a7e 0x203441088550f6e) (w 0x36426284d109a6 0x48603c80dd0cae 0x182c30d8b591a31 0xa1e30d8b490c0e))) (q (q (w 0x338c1e2858f116d 0x11bc75d48b798b2 0x10842428ca10a8a 0x1086260864d1066) (w 0x73c1438b5b116e 0x36440687b70c32 0x208a090c12100f2 0x7c1d248238312)) (q (w 0xf0c1df84090036 0xf0e0ea8e72877f 0x37408680671df5 0x39ec0f948b781b6) (w 0x1f7c42c82a1116e 0x2a5a45bc8551042 0x8c4036816512ce 0x130445b8e731b26)))) (q (q (q (w 0xc9440687df0f6e 0x2f6a090c0790242 0x13b465188b79dc2 0x14fc21049679616) (w 0x18640e78287061a 0x5a44b34421899a 0x2c8c2108807102e 0xc324b3c4cd0a32)) (q (w 0xaac12d4993839e 0x1ed47398dc30aee 0x150c3d383210982 0x3644b385431326) (w 0x22da12dc12100f2 0x13340b48ca31646 0x5bc1bf8d128f6b 0x1f3245bc4cd050e))) (q (q (w 0x249c6328a2f02da 0x219406c81b103aa 0x1f343e588b68f9b 0x146429487b50fd2) (w 0x5a42768b0b0982 0x5e469647cd899a 0x1f3429e85e1061a 0xeec1d247cd8982)) (q (w 0x353c242810512cf 0x7640ea8d130c12 0x22de26084cd116e 0x1ed658587b509d9) (w 0x1f34403881702d2 0x1ed23e6c4cd0a32 0x2a5a3dac169099a 0x47432880f106c6)))))))) (q (q (q (q (q (q (q (w 0x5ec1e1411d850e 0xf0e0b48394850f 0x47626682870239 0x203c3b28189149d) (w 0x17b42bb828b055a 0x16ac22885410bca 0x1f5c739816909da 0x1334260811d0f4e)) (q (w 0x1e412d83250f9a 0x150c4c9411d8242 0x96e32b867c8243 0xd8c72747cd823a) (w 0x25e60e7854312f2 0xeec2428ca11b2d 0x25e40788df11693 0x25e626087b70a86))) (q (q (w 0x2a5c77483630679 0x13043b6816d0b0e 0xdc407c8e84867b 0x5941cb83990226) (w 0x1f7c19e806d053e 0x208442a8979064a 0x37406c87cd101a 0x194a2c3c07901b6)) (q (w 0x3834298835b0ba6 0x392a3e6c6090c1a 0x42c24a88b50866 0x25e626680db01ba) (w 0x1cb463889c51919 0x44c07c899f0e0e 0x5a42768b0b12f2 0x18dc0908707900e)))) (q (q (q (w 0x19f426680dd0a32 0x3c477849c58cae 0x25e40b4811316b3 0x5ec0ea84c10a32) (w 0x195c33e8541061a 0x37428c86370e0e 0x161c4e28325099a 0x124208ec079023a)) (q (w 0x364210458788de 0x1c1e08e87ef00f2 0x1c1c45bc325116d 0x1fbc3d1807901b2) (w 0x2f8a383c11d0fee 0x16ac1bf832519de 0x1c1c739828716b6 0x1e8c03c80d90982))) (q (q (w 0x3a422d5c11d0fde 0x96c2d5470781f2 0x10cc2388ae484b7 0x12544b68491116a) (w 0x7545ac85ab899a 0x13b4651836702de 0x48419287d51d6a 0x1fdc26681690982)) (q (w 0x1ff431b825b0b82 0x4743f787a30fe2 0x18ac23b8986823b 0xdbc618416f8982) (w 0x25e62a287f704b7 0x2a3c6a881b715dd 0x25e43ea82a10606 0xbe440380fb1002))))) (q (q (q (q (w 0x150409c497986de 0x1e461b836f12f2 0x60c002411d823a 0x31e42f340058312) (w 0x7ca2f3c0fb1166 0xdac58341dd83ba 0x124bcc399072a 0x1617c8807057e)) (q (w 0x374c1928dbd11ed 0x58c0b2876d067a 0x23de3db880d0982 0x276a4e2c629167d) (w 0xd146d9888904ea 0x32cc1528c250732 0x5b46ea49db8d1a 0x18c24a876d098a))) (q (q (w 0x2cfe31487b70092 0x215441081e113b5 0x1b419e49db8c52 0x2cfc4ed83250fbe) (w 0x203426080db01ba 0x47442e88f70226 0xe6219ec07901b2 0x18445dd48f79b66)) (q (w 0x73c2a286c90c1e 0xc4c1508b4493b7 0xe0c4ed83250fbe 0x217419e80f10216) (w 0x36408e84c1101a 0xaa4144433d80f2 0x142da80950fbe 0xe2c3b682df1ba6)))) (q (q (q (w 0x1edc42a816302ca 0x308c1b6836906ce 0xafc07d83010362 0x2d166d98cc0967f) (w 0x2d66108868d18d2 0xc041b68b3f0226 0x201c42a885d1846 0xcf417c80fb057e)) (q (w 0x130406d80dd0a32 0x216403c80d9023a 0x1edc4e2885c867b 0xcf608e833d0c9e) (w 0x132c26385b71cad 0x116c1cc84ed068a 0x220c41e887d054a 0x16de0b4867d0982))) (q (q (w 0x118c262816f1569 0x32cc0248c89092a 0x78441e811300c2 0xc7259fc77b02da) (w 0xdfc59f80f1060a 0x5b46e98ddd0462 0x15140e785b70ef6 0x18640b484c10fa6)) (q (w 0x182c0d88be2860b 0xb741b3865103da 0xa841cc8a0f068a 0x19f444183250fda) (w 0x37406c830502d2 0x47403c84c101b6 0xdb45ac4305867a 0xafc61181130602)))))) (q (q (q (q (q (w 0x5a4182881b01f6 0x1e406d80dd0a32 0x47441e887d067a 0x2541c28288860b) (w 0x16d40e585b78552 0x20aa59fc16d1ba6 0x1214650846f18f6 0x4140838e170776)) (q (w 0x20ae260854513b6 0x1b246f78c7d1641 0x5f4009801902fe 0x14640e7882b003a) (w 0x4ac6e9482b81b2 0x2ff2590c61102da 0xe0c6cf89c70c1e 0xb746828db2938f))) (q (q (w 0x19c50783990d1a 0x14a44e38a850542 0x26241f183bb076a 0x36c06e80d9090a) (w 0x392a4e3c1690982 0x2d6624884930996 0x146408989c708de 0x5a406e882b01b6)) (q (w 0x7644b38484938f 0x272c36c83130c22 0xe0c30a8d7b0982 0x1214590877692cf) (w 0x1fa43a783bb12da 0x3c40828107138e 0x20ac1928d7b12ce 0x130430a80d90706)))) (q (q (q (w 0x20ae1828079067a 0xd6c4448abd0b11 0x31dc1ec83b518ea 0x15142608629090a) (w 0x1626260848507ca 0x4ea0eec2a103b9 0xd6c08b88891902 0xed429b81cb074a)) (q (w 0x121463b85890776 0x239c23784c10c52 0x44c030854516b2 0x14de190851902d2) (w 0x390c052843909d9 0x1d9440b82a508b6 0x23bc3428b3f0d46 0x3ec07c810b0212))) (q (q (w 0x37406c853701e2 0xc8440384c101b6 0x1f5c1088cb2814b 0x29d44624439900e) (w 0x19c1cc8691068a 0x27ec21c8a850542 0x219221cc169100e 0x31dc21c87e91282)) (q (w 0x17dc2388485075a 0x13040898b5908de 0x7743eb443982d2 0x10e407d810b102e) (w 0x36c06e80d902d2 0x14de1da84848873 0x18a428c80a50871 0x20ac1828079067a))))) (q (q (q (q (w 0xd6c2e984ba814b 0x38e43918533156a 0x1f3424283d9076a 0x18642a181cf16b6) (w 0xc162608d170fa6 0x12146e983d91a3d 0x2d643bd846f02da 0x1f4c28c811312da)) (q (w 0xf6668b85410982 0x29343058951062d 0x3c407c8a970462 0x374192816907b2) (w 0x13043e9861901b6 0x36419e83050fda 0x4740528d1700f2 0xf662158aa6860b))) (q (q (w 0x84421cc1690225 0x5a45a244bb81f6 0x9b425d868d18d2 0x3ec15f8c230602) (w 0x47428c887d1036 0xcf403c80db01ba 0x271219ec305100e 0x554611832111de)) (q (w 0x19e43888bff06ce 0xc14052833d0c52 0x41c5a48768814b 0x15144ed80f1020a) (w 0xcf62c78ba2860b 0x136c26e84bd1b0d 0x1c445ff8b8d18c6 0x185431487a30cf2)))) (q (q (q (w 0x1d8c0b68d808977 0x41c1a2896d0ed2 0x259c1cc80f1020a 0xc143ea83250542) (w 0x1304400807901b2 0x20143fb84bb02d2 0x1d8a182c0a5023a 0x1fdc3148b3f13f6)) (q (w 0x130425d88010f46 0x5b45198dba8d47 0xe641a2896d0ec6 0x3ec35187d50542) (w 0x13040b483050fde 0x3643fb84bb1002 0x474402862900f2 0x11c424840a5814a))) (q (q (w 0x1e32351c4d1060b 0x1e1c4174723814a 0x1f3401682de8f9b 0x22da417cc851057) (w 0x1dfc03c80d90842 0x32fc4174421814a 0xafc1b78a8f1686 0x1e433e84210f0a)) (q (w 0x1e6c39184cd0f06 0x6246304421814a 0x11cc692482f8302 0x239e0b68dd2916f) (w 0x11546d980651db1 0x13b41b8839903d6 0x21ec14f84eb1946 0x1304473875b02d6))))))) (q (q (q (q (q (q (w 0x1e4c3bf87870a32 0x4843c0882f099a 0x150418681d50362 0x2943c1807901b2) (w 0x1e142a0825a80cb 0x1e6c391842100ca 0x11cc2484065814a 0x1f32090c7cd1b0a)) (q (w 0xa1c18641eb8186 0xdd40d9891c84b7 0x10862608b3e850f 0xf32391c9fb0eb6) (w 0x1bfc24884930996 0x24ac34a84730186 0x7b40f9804700de 0x25064fd82a11aa2))) (q (q (w 0x1c8a4a8c781105e 0x25443cb86290efe 0x18a403c80d90a32 0x1e5c3c1878d00ca) (w 0x18540528a47014a 0xa943b0407980ca 0x24405b47238542 0x259e07f8ab292a3)) (q (w 0x1f6a4e3c4790909 0x277448149db868a 0x21442b08822948f 0x2952526cbc70c9a) (w 0x23a43ed8a5581b2 0x15dc72e88509567 0x10ec5844abd8ac2 0x20ae41588fa9613)))) (q (q (q (w 0xafc4814b21857e 0xb941618aec967f 0x2d1611787129687 0x28625a4c6171ca9) (w 0x17dc2474b5b8a82 0x295652a87ae971b 0x88e23785f70445 0x39bc0ab84a902bd)) (q (w 0xf842f644a9812a 0x17b607d896c87c3 0xf825ccc20f1009 0x168a1f0c4850a9a) (w 0x11dc3094bbb8e96 0x30c60be817f0812 0x11042bf82550bd5 0x18a41c28c6298b3))) (q (q (w 0x21440fa885298c3 0x2932631c7f70fbe 0x1eba526cab30c12 0x18242b08485075a) (w 0xd14632c6510caa 0x293647480d9149a 0x291624280d91489 0x31c628a89a50909)) (q (w 0x247a63acb891d11 0x16b430b8bc318b2 0x316626e8bf4923f 0xf8c14183bb10fd) (w 0x8c424283e107ca 0x39cc1558c0d0c06 0xd143db82e101b2 0x1fdc15f86290ca2))))) (q (q (q (q (w 0xf861078c75101a 0x36c06e82110d19 0x21fe363874687c7 0xdb41b483e30dad) (w 0x308c467810f0226 0x1e3a1f1c2bf01f6 0x26a20fac78103ea 0x89c5354c758372)) (q (w 0x364242860308de 0x3ec61188fb06ce 0x161e2c38484844f 0x113a63cc4090751) (w 0x83c3fb4c7b8132 0x301c62c8e7698fb 0x137426d8b029903 0x1f8c6428902995b))) (q (q (w 0x32145ad89c4990b 0x2ffa642c6290cae 0xafc642885f195a 0x1a325ffcb890c52) (w 0xb0c0178b071a52 0x1f6c17285fb0582 0x32160c48ae91206 0x368a660c20f0fa9)) (q (w 0x2c0c25b8ce389b6 0x33be3fc8da7180e 0x3192682c07910a5 0x240c06c83450982) (w 0x319615f87ed0f7a 0x347e59485fb122d 0x1fe2692c28d072d 0x12b472d4d2d841e)))) (q (q (q (w 0x361665184eb15da 0x228c1a28561148d 0x291e31481890ca2 0x30c6c28aed13b5) (w 0x36411184911a52 0x328c27584ad11d2 0xeb411349db8312 0x15841a284ff0f02)) (q (w 0x1f4426088a30ca2 0x31943148bff09e6 0x2a346038e8c98cb 0x1fb43eb8b890706) (w 0x2c4420a870c9b0b 0x21cc69486870f86 0x19411180dd01b6 0x291c47480d90f36))) (q (q (w 0xb5c26584c70982 0x88e0c48ae91806 0x5a42608a470f35 0x31946c2822313b6) (w 0x301c62c8b628447 0x3b9c6714a478c52 0x1f545c48a471b3e 0x3842574c79f0fda)) (q (w 0x301c53e8d870b1e 0x2e2425d8c610ff6 0x2ba410788050f46 0x13cc58944bb8982) (w 0x247c7798a8c94fb 0x194410787a30fde 0x2e642608b890c52 0xf32111c2230976)))))) (q (q (q (q (q (w 0x147c138843311e6 0x19944ca82fd121a 0x31cc1b780ff1122 0xb6c58844bb899a) (w 0xb6e1cc8ed715d6 0xd1416c8e990ca9 0x12442fe804d05b6 0x1ca42388623121a)) (q (w 0x300431b84f31626 0x13ac2768b271646 0x96a479c4cd1946 0x23cc3f1425b8a82) (w 0x1e7c739826504b6 0x23ce2e084bb0fae 0x23cc48fc1690f01 0xe3c64248f38982))) (q (q (w 0x2d8e6a8812095d3 0x2d8c6638ec91329 0x2ba449381f3008e 0x23cc0c489db02d2) (w 0x12ec2668b231802 0x1ac5de48f38b82 0x2ba657982cb13b7 0xb2c0c28ef91779)) (q (w 0x13cc2fe80c915e6 0x83c3f7825b0ff6 0x24342488371009a 0x1ca4238862311d6) (w 0x13ac65184ad1922 0x2c8c600863709da 0x23cc66084cd164e 0x1e0a12dc5c10976)))) (q (q (q (w 0x96c0b48c07841e 0x2bc2111c22311e6 0x23ec0dc89671676 0x203c14b82bf17fe) (w 0x19441a28bfb0732 0x20943dd88610982 0x96e31482230fc2 0x33ba479c1690f1d)) (q (w 0x23cc3dd8b8904b6 0xa7c3b7425b8446 0x9e41a28b4d0732 0xc946a783130ca2) (w 0x12441b380f11396 0x1ca4739847111d6 0x328c40784ad1922 0xb5c25d84eb09da))) (q (q (w 0x1eec43085c10c6e 0x133447987e1104a 0x88c12d88691a5a 0x3be1dd80ee8447) (w 0x21443ef8a4d18f9 0xdc469242238446 0x88e260822284b7 0x3a3a526c3b918e1)) (q (w 0xafc4b388b706e6 0x18241dc8a4495e3 0x2c9444b4a45978e 0x22dc57882df12ce) (w 0x17aa44bcb23057e 0x13b41cc84510516 0x312c62088048bd7 0x17ac0b4878295e3))))) (q (q (q (q (w 0x186c2bb865f0b1e 0x13344638345178e 0x13041078a4515e2 0x291411145eb8446) (w 0x88e26085eb18fa 0x17ae0f981c503d9 0x21a43f68ab31009 0x42401788be918f)) (q (w 0xb942fd82c3113e 0x225c3ed81891206 0x22fe52a88e8912f 0x341c27f48e99732) (w 0x22a41e484f31dae 0x171c3c080790fc6 0x1f943f487d50b92 0xe6413487d90fc2))) (q (q (w 0x29162768ca3072a 0x20d44328c851001 0x362c3eb4a558542 0x19c420586170e12) (w 0x131426584c71066 0x1fb4522829b0c52 0x29543ec87e50fd2 0x83c1ca83670732)) (q (w 0x231a419c223068a 0x231e451864d0c12 0x1e43c181f50f21 0x83c1a288c70ac2) (w 0x7d6260883302d2 0x171c419cc990e11 0x2952463c3991dea 0x324446387e9041e)))) (q (q (q (w 0x30041cc84ed1946 0x247c522c4cd1646 0x2bc6107880094ab 0x1334603889711e5) (w 0x2914592c1691802 0x88c0fa834514aa 0x11c4026890c83eb 0x1d7c05386b71db2)) (q (w 0x34640ea82410486 0xd9c2c787e30fae 0x198c32f89e9117a 0x389c305861b0c5a) (w 0x22ec64886511d8a 0x13ac2768ca3095a 0x2c9c3f2879f0fb2 0x1fb44e0891f0c5b))) (q (q (w 0x220a3afc7e914a6 0x23a44344a5594a6 0x19442b086090c52 0x9d42e648e98caa) (w 0x23a23d0c7a10d6e 0x2bc2474c75f0982 0x2a4a45fc865117e 0x3bf476c8a9f0d96)) (q (w 0x11c44868491009a 0x22fc4f487291527 0x186c33188bd0712 0x195432885610c12) (w 0x13b465184ad1922 0x18dc522825b09d6 0x2c9c5918c010ebe 0x2c9245fc8e9099a))))))))) (q (q (q (q (q (q (q (q (w 0x194430d86630716 0x23a445f84c1099a 0x7d611181f50ebe 0x340c0dc8c290f99) (w 0x23ec59d82bf12ce 0x22dc3e6475f8372 0x23a630d8b2c917f 0x28a64f485f31451)) (q (w 0x205a522c5b91b71 0x20044378e870ebe 0x1f2c46c89c51d16 0xd1444186290fd2) (w 0x2c1246cc22303ea 0x13b465180a71922 0xe6414b829f072a 0x21d41a28af1899a))) (q (q (w 0x5a43cb4b058fd2 0x88c46c8b05164b 0x367c24b872891b3 0x160c3eb86171cc2) (w 0x12b422988a3044e 0x13ac2768ca306ce 0xd1431b87d5072a 0xee43c087e50fb2)) (q (w 0xa6c5cf4227841e 0x37406d836d06d2 0xafc61187e30732 0x1f643ea8079021e) (w 0x2c163c080fb0fca 0x131454687d7041e 0xd140fa87ed044e 0xdac65b422791b2)))) (q (q (q (w 0x3944149829b0aba 0x1ed41cc8591072a 0x1f943ec87d5160a 0x83c4df8781099a) (w 0x23641a289bf044e 0x19cc5a489a0844f 0x15842c185cd0b1e 0x13043c8875f1146)) (q (w 0x5a43cd878300f2 0xd14150839306ce 0x28a43c8455d841e 0x1e141078065064a) (w 0x157432b84cd185a 0x89c0b487810542 0x89e0fa834511b2 0x3c410783251dd9))) (q (q (w 0x22f440b87970b56 0x13b425686510c36 0x21d441a84eb1946 0x89c52a84cd0fd2) (w 0x15761118b250446 0x1fb22d5c20f1465 0x2a1c27548d994a6 0x19442b084ad0b9a)) (q (w 0x260245cc6291172 0x340c53f4a3384ea 0x994439834d0d9e 0x83c70980a5100a) (w 0x22e43e9879b0982 0x26fc1cb832906ce 0x1942052ca850542 0x2940b484c111ae))))) (q (q (q (q (w 0x157411381f511b2 0x247c266862c814b 0x1ca45158a928c5b 0xdbc25684531176) (w 0xe5c2758ca309da 0xa8431b89bf04b6 0x13345918b271802 0x16442d587909173)) (q (w 0x5a40b184cd1a56 0x29431684c11172 0x2960fa82270aba 0x2f0c429875f1019) (w 0x17341b3858f1a22 0x158410787f70726 0xd143db88a31062 0x216442e82a10c52))) (q (q (w 0x130405287df0446 0x27a44748a2a83eb 0x181c3048a4c844f 0x157651585610c9a) (w 0x2acc41186091659 0x1e42ae88528b57 0xd8c3fb85ab10a2 0xa840fa8345041e)) (q (w 0x2943ef822310b2 0x294c42e41f58982 0x31fa2aec0a503ea 0x28ac68245ab9a12) (w 0x2164150855d0ac2 0x88c05282d70fbe 0x130410786550fee 0x362a052c1f5014a)))) (q (q (q (w 0x7d61cc83950536 0x88e15e80f10db1 0x1c743468e4d07e1 0x23ac1b881691b66) (w 0x1576238849101ea 0x6ac58880231939 0x2b64121824b04a2 0x15743ea8a9f01da)) (q (w 0x2c9c3f287d9068a 0xdc40b484ed1922 0x3d4486804d11d6 0x1e043f084710922) (w 0x1f8c5988b1a8c5b 0xb5c76b811d0216 0x1e040b487e50fb2 0x2cc40148c9c8217))) (q (q (w 0x2b640c085071622 0x42c3ea836101da 0x1704316839915d6 0x1344758371164e) (w 0x11c424880f5121a 0x328c2768c910e52 0x1fb458587e502d2 0x19e44e086370fb2)) (q (w 0x42e3c087e1014a 0x5b455b8a1f0e6d 0x1d40e98d5e823b 0x360412c87370572) (w 0xa2c1cc83451112 0x5b43eb89cb023a 0x12441e280f101f6 0x114c3948471091e)))))) (q (q (q (q (q (w 0x328c27584ed08a2 0x13043f287d90c6e 0x29433e86290fd2 0x3b46c642b982d2) (w 0x11a455d462d8982 0x38b44e18bdd023a 0xa2c58287d70c2e 0x5a41e1839906ce)) (q (w 0x27ec3b0816d0f02 0x1fa4052867d0c52 0x38b2326c07902de 0x360430b838317ba) (w 0x19341f183450fae 0x18b43ea807909f2 0x5a415c84c502da 0x18a44fd87610f02))) (q (q (w 0x1304085867d0fd2 0x2943ec87e10fca 0x193658e8aa68217 0x2c42411c3b5084d) (w 0x2d0c3ed48a39556 0x240a3edc1891206 0x130466648b98582 0x235e035899e9177)) (q (w 0x22a246cc06b1345 0x29362c988e9878e 0x2b92529c0ed14f1 0x2a9c27584e902ce) (w 0x13045294a559842 0x29e6316807894a7 0x2b9253fc3450fb5 0x2a9c27584e902d6)))) (q (q (q (w 0x1b340e24a878c6e 0x6145de874d03da 0x2a4e45e896f0b42 0x7b4064818b0595) (w 0x2a4c279851f0bfa 0x1341c6838b112e 0xdc445e8491091e 0xe2469f8ed88193)) (q (w 0x13ac1b88af11b66 0x2c8c43e489789da 0x17c4279896e917b 0x2c7420984ff030a) (w 0x2a1443a4a93882e 0x1eac28f89409557 0xa842e6898b0312 0x2c4476c8a8a9283))) (q (q (w 0x9d44a08a9f030a 0x194c02685610b9a 0xd14194848f0922 0x1ca44df839708e2) (w 0x1e1c31b84ad09ce 0x36cc45c49418542 0x24ec4c58c950806 0x2a2e2b2893a9173)) (q (w 0x2ace4c5826d1b65 0x267c277896d08bd 0x1b841fc8aa70e2a 0x1a4423984929577) (w 0x38cc2744aeb933e 0x17045434b0589d6 0x29433c88bd1842 0x198c59380c8950f))))) (q (q (q (q (w 0x5a424e879b0cbe 0x11c461084ed09d2 0x31742be8822964b 0x50409d813f089e) (w 0xd8456c8675027a 0x163c44b878301da 0x30843cd88eb1932 0x1341e28497117a)) (q (w 0x1144238848f0922 0x17040528679164a 0x2a1c27584ad0216 0x2cc40148d788277) (w 0x19443987c30ae6 0x18dc16b87db069a 0x208e14f8a4e827f 0x19d409e816d0ef6))) (q (q (w 0xd840768ad90302 0x2d5209fc13f100a 0x2ba42fe84f31dba 0x23ac64c825b112e) (w 0x3ec07a813f164e 0x13ac256849d0276 0x124402688bd1842 0x2a1c5928471091e)) (q (w 0x42c2e080a50cf2 0x23ac0648c988277 0x5a43cd8b270c46 0x42c54384710276) (w 0x308405286790b82 0x3e407a813e8193 0x12b4215879b092a 0x42c27584ed1922)))) (q (q (q (w 0x308405286790b82 0xd84531413b8192 0x23a209fc4c101da 0x4fc03287910b36) (w 0x4ec0b181690f36 0x19605286790192 0x1e0c208840d0f5d 0x1e6c549813f09d2)) (q (w 0xfbc651816302d2 0x19e42e0810b00ca 0x2b745704065814a 0x2aec0358adb022a) (w 0x6245a888048193 0x1034283413b8302 0x19341f7c4ef0822 0x21f40b480c90276))) (q (q (w 0x132c263879b107a 0x170433c8065099a 0x19608580a50c6e 0x1e41a288a310dd) (w 0x4ee16b81890fb6 0x35940c08a2f14dd 0x18b41668ad902da 0x4ec40080ed06c2)) (q (w 0x13407d88170706 0x11c4247849101e2 0x2aac31b879714aa 0x19433e86290216) (w 0x2c6458d413b814a 0x13407a86fd193a 0x123c248899f0ac2 0xd142388adb0ca6))))))) (q (q (q (q (q (q (w 0x26fc2568aa71282 0x308431b84eb09da 0xaf418a47af8542 0x2d8c30b8383198e) (w 0x1f440dd81b10f0a 0x1e0c19287911316 0x58c0b4862d00f2 0x2aac09d82a10f5e)) (q (w 0x19f431486570216 0x1e209dc0a500ca 0x1ddc437816d14a6 0x10ac21784551152) (w 0x1ebe3cb816909da 0x58c0b48a790f21 0x1ebc2298a4d09da 0x2a2a3d7c0a50cfa))) (q (q (w 0x5a43cb87d188ae 0x42c3d7813b1946 0x5a4064413b80ca 0x32655588350f2e) (w 0x5b45298ab30f05 0x1ebe3c3875b0e12 0x2c641aa856716c9 0x1c2437c86e71566)) (q (w 0x131c2658cd70dc2 0x258c31643558652 0xd52373cc030fe2 0xe5c27787af15b6) (w 0x1b9c55382a1137e 0x19f431480c913f6 0x19455584cb014a 0x18dc09d84c70216)))) (q (q (q (w 0x22e4316878286ab 0xd540b1816909ca 0x3244fd86e70e12 0x18a40858aab0c6e) (w 0x132c05280650cfa 0x2002064c13b098e 0x4ee0c0818916a2 0x5a409d8b1d07dd)) (q (w 0x19406487d10f2e 0x133456940658216 0x5a42ae8af08193 0x1334238849101f2) (w 0x604411876e8277 0xd8409f8ad902da 0x2a9c09d87f901da 0x133431b84eb09da))) (q (q (w 0x21a43c781690192 0x20942e080a50cf2 0x4ee032810b10c2 0x133409d88f31945) (w 0x194052867910d2 0x1fe41a686ce8277 0x5b41bb862d0dd6 0x2a9c238849101f6)) (q (w 0x2094430863709d6 0x1fe21aac3290cae 0x1c246d9816d0c5a 0x9d43c78355098e) (w 0x222422985610b9a 0x26fc1cb8345118a 0x1dbc150882510c2 0x23cc314886513f6))))) (q (q (q (q (w 0x4ec052867d0216 0x23cc277435580ca 0xd5422b893b082e 0x42c032813b10ca) (w 0x42e2c785e880cb 0x4ee32f82750b41 0x14f40c08a9d07d9 0x34321aac3b90bc2)) (q (w 0x28e21f7c46f0912 0xf1447380bd04fe 0x44c24980d900c2 0x12262318097021e) (w 0x17f2080c2c30201 0x118c6cf46e78662 0x4c45c547af88d2 0x181c65087c10ca6))) (q (q (w 0x35d416f47d18a1e 0x2b9c4cf896c912f 0x3ada451c87507f2 0xc7245cc3c5091a) (w 0x180430784f70156 0x151c28785e907da 0x163c07883c50772 0x3264248848f06ce)) (q (w 0x1ca43eb847111d6 0x15dc3f680c919d2 0x1f943c087e90cf2 0x308403280a50c6e) (w 0x1ac69040ab88a2 0x3ec4cf81811626 0xee46b385f701f2 0x1b0c3cd848f092a)))) (q (q (q (w 0x1c9c3968ad30856 0x13b431b8c8d154e 0x23a645e8c211946 0xbb408a82e50f05) (w 0x18432980d9068a 0xfb40c086071942 0xee42a38d670a1e 0x23a4238848f078a)) (q (w 0x13ac25686790aee 0x36fa176c4ed08a2 0x123c3bb846f0986 0x23a6214842b08aa) (w 0x21c1a28a2f0731 0xefc2c184271112 0x185c3e08e2116f2 0x11c424880fb102e))) (q (q (w 0x18a44748729092e 0x19f43e588750f2e 0x29431b80ab05da 0x12b46108ca300ca) (w 0x2ae276845109d6 0x17043c082b90ec1 0xae627680ab08b6 0x9c1258cb100dd)) (q (w 0x1e4428f81f103da 0xca037c3c506aa 0x93c125806b1aa2 0x1bdc36786850762) (w 0x3d407d83770dd6 0x1342e6827500de 0x194c248848f0ac2 0x1ca41a2832908e2)))))) (q (q (q (q (q (w 0xa8454289bf072e 0x19f432b86290572 0x2ac2e0845b08a6 0x328c61084ad08a2) (w 0x29431b84eb09da 0x1f5a019c06509f6 0x3c407d815f0706 0x130c6cf80970912)) (q (w 0x5bc260879f07de 0x27ec3b0816d098a 0x270431486790fd2 0xcc03280a50f02) (w 0xd141728d6e80df 0x328444480d901da 0x359c28781810c0e 0x15dc26083b90a8e))) (q (q (w 0x2ae26684fb0c6e 0x228c14f8d5101a1 0x2a9c38a84ef08be 0x93e43a88350dc2) (w 0x25b43bb816d0911 0x38843e042b98f96 0xae407d88170c2e 0xfbc127840b16f2)) (q (w 0x1e5c31484c102de 0x18dc055867d0f96 0x2ae26384cb098a 0x7b42e681b91889) (w 0x944378874b06ee 0x29d438482210496 0x88622b83290f42 0x2224078858512d5)))) (q (q (q (w 0xe843b389630926 0x8841cf88070f5a 0xd1431488c513f6 0x2a144df867d072e) (w 0x1bc05585c10542 0x131426684cb098e 0x13ec05286370066 0xab4254403380ca)) (q (w 0x11b43e8878480df 0x1e6c25d83b90a8e 0x58c2e086790aee 0x13040b5875b0efe) (w 0x388462e40ab82d2 0x31dc473860308ee 0x130c31484c10efe 0x74c08388ae8443))) (q (q (w 0x20241c58cf70f0a 0x10c3c9878704ca 0xe2c67b424f9ab2 0x93c3e087850ebe) (w 0x1e43c183250f22 0x3ac07680e50eae 0x19f4314822101b2 0x1dfc3ad84c10156)) (q (w 0x5a403280a50f02 0x31da019c03302d6 0xea2032c61305ce 0x164464c40ab8036) (w 0x19441a2882a8443 0x32d426c86d6849f 0x9a412283690d1a 0xe641ca8e65005a))))) (q (q (q (q (w 0xae615f88fb05be 0x93e31482bf049d 0x1c6c6d98bad07e1 0x1ac435a868f0d9e) (w 0xbb62608c4a85cf 0xe1a07ec0fd0ffd 0x2284180836d06d2 0x2fd43d38d1286ab)) (q (w 0xec63148679151a 0x7d21f7c54d1885 0x90225dc7091b66 0x11dc255811f1062) (w 0x1e9c6218d8f096e 0x2e242a68a8d17ea 0x2a9a26cc6290cf2 0x1a42358c5cb082e))) (q (q (w 0x239a35ac0dd01b6 0x322405b815d0246 0x1bde4728d8c8de3 0x146c28e89350b99) (w 0x12d4238848f0bfa 0x1cac2b087971ad2 0x36cc4448a830876 0xae41a28347069a)) (q (w 0x18dc45b84eb1946 0x195c403803303c2 0x2e6c42487930c52 0x130417c82bf0f22) (w 0xfba15cc2d700f2 0x118c72243ef8cf2 0xa2c3ad816d00fe 0xfbc3cb85d113f6)))) (q (q (q (w 0x2a9c205841718ba 0x1dfc314863709de 0x19e471243ef8f26 0x1e5c22b84ba896b) (w 0x131c0b783ef096a 0x130415c84c50996 0x1dfc3c987911736 0xafc17c88070066)) (q (w 0x323215cc2d700f2 0x13b4275849108e2 0x278c2438d3487df 0x189c65989fb0b46) (w 0x1c9c1f784cb098e 0x1a14340868d0e8a 0xdb41b4821118d2 0x44c18080dd01b6))) (q (q (w 0xae407d8bf11846 0x201c01981e10c6e 0xafc17c86290cae 0x212433c824e8573) (w 0xae40b484c10f22 0x357a127c2d700f2 0x6c407884711c52 0x317c21d8a750eae)) (q (w 0x66c044894f123a 0xd141c58347069a 0x1fc12787971642 0x18a44038033116e) (w 0x1d6c3c9877f02c6 0x1e445cd884902d6 0x5a426082f9057e 0x22616b80790572)))))))) (q (q (q (q (q (w 0xaa404a85b90511 0x239c0d8836718ba 0x3646148a8f1bba 0x1e5c0cd88fb1642) (w 0x1314272816f096a 0x1d6c42484c10112 0x5a40b5877f0f22 0xb5c03c82b902c6)) (q (w 0x2fba044c6290066 0x19e45c48da3148e 0x5b437b424f8efe 0x1d6c15cc0ed06c2) (w 0x12b4127879708b6 0x1e0c01984ed09d6 0x291c65e424f8112 0x1dfc33c8b891b46))) (q (q (w 0x1d6c26082b887df 0x13141f7879713f6 0x18a40198783049e 0x22dc577424f8112) (w 0xfbe01282f9100e 0x2fd410787a31a25 0x21ba25dc6290cf2 0xbd428e86110b12)) (q (w 0x1934209818109fe 0x21d40d88637154e 0x18a444485610f96 0xd8426088e510ca) (w 0xe6428e852c8b13 0x11646558cf30d6e 0x5b43bb858909de 0xd8447288651176)))) (q (q (q (w 0x12ec43a88010982 0x2a44249826d06d2 0x201c57784731852 0x131401280d90c52) (w 0x8441f784c70996 0x93c07d8bf10226 0x12ee01982f90112 0x5b42448ddd1b0d)) (q (w 0x1e8c3b184c102de 0x162635884ee8913 0x1b3c53a851f1709 0x5b436187731bda) (w 0x22ec34b86950d3e 0x13041b088e500e2 0x124c13683690912 0x2bbc2398c291522))) (q (q (w 0x131c25d85c113f6 0x84401283ef098a 0x3ec5f8811301b2 0x201c01981e1049e) (w 0x93e04482f90c52 0x1304076836111c9 0x5a43c1862d07df 0xcc044824f02c6)) (q (w 0x328c23883d88113 0x125424884ed09d6 0x374416424f917a 0x13c219851f193a) (w 0x10ce38286ca87b3 0x1e4403c8c15041d 0x2244332848f0a3e 0x1e6c266836f1a66))))) (q (q (q (w 0xe62244c0890066 0x31a45cf8db30a9e 0xc04765836d0d1a 0xafc1f18c2301b6) (w 0x3ec0b482f9100e 0x153e296870a8977 0x1c4c34d822f00e2 0x147447288690bfa)) (q (w 0x189e239887d03c2 0x14cc371840b1ce1 0x21cc6f685430d8a 0x9b41b483c50c4e) (w 0x2a4433e86830362 0x83c2398c29058e 0x12ec4028aef06c2 0x131426584c702de))) (q (w 0x844012824f0982 0x33a408980d910fa 0x12240b480fb17e2 0x18dc17c88070112) (w 0x2a0a044c03303c2 0x3592127c77f17f6 0x12260d8851d174e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(4,139100503318697),(7,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(25,139099495997527),(28,1044961022799061125),(43,1040433780048076967),(50,619044377030223157378940313765),(55,628946384748155926971948343432),(57,7305671852795540676743),(60,139103724535895),(68,139094731186231),(78,1652879341253935148),(82,140754468274263),(83,1819524075560099884),(84,8707894634869595381927),(85,65894242622850079749456004),(89,279808000370424893023302664236),(92,7674638250120938897544),(100,572010484829118496),(104,436871705521192977),(119,120960373399685),(126,14647106643980540108804),(128,84022336950295507681599494),(133,8892393620597372223599),(142,7674638260566366494760),(144,28412966737620186494451716),(149,1040432681274720431),(156,70126220505415531538866201),(157,906210496653181138927253831743),(159,1139536062198382752),(160,1004423675800354956),(161,7674638251220450508936),(162,1004423673317326988),(166,8191286718314249896081),(176,314468810091802611547632033836),(183,16980361435),(184,53330340872217),(185,1135039063399309484),(186,218259904036963),(187,224307217989731),(200,10773132750418941878276),(201,10773348923201055662084),(202,722987208006830026910370938884),(205,76473782453516195873660961),(212,810742502202318980),(213,1026915284316102788),(214,1026919682362613892),(215,1026919682631049348),(221,463926292795170823),(224,10846928735012546469894),(225,10847144907794660253702),(226,10847144912193109417993),(228,16980050101),(237,819750800968704134),(238,4169202873980745326600),(239,1035923583082487942),(245,108099036849946628),(250,14905478176593353826336),(253,100617462030469),(254,4612194981816908029993),(255,69827377856572),(256,2150158270771006118244577152696359),(261,982950687764386498554651525143),(263,17181941941),(264,391843405828792327),(265,508963386433019940),(272,572019281995980887),(273,9408695262688422813719),(275,633901772789344737757850484784),(279,1806001728584532012),(283,572019281995743291),(286,8523726907),(287,15089679871965743341574),(288,102266259734690),(295,9408979020803512655896),(301,69822142816288),(311,30239925592079),(313,1216014784571498502),(318,594274089346039146732810502280),(323,571987392802971689),(347,9076653869361651925031),(348,9408979009256023203985),(349,140212619979117979238817142179346224562180),(357,163425616602537183589726994436),(365,92798047644405389431682494942322004509909707770822662),(371,5659069610027507865495407992094752),(374,140204713058533),(386,51683154124822),(388,21104030009139818081447655068085469228),(390,70126220757660545743331415),(392,631424986976139899957829845014),(393,855785096552431766),(397,101167217877125),(412,1135011022027194523),(414,1148555358832615535),(415,1108009767241474203),(416,563017031214342189),(417,8781695141208258961583),(426,2150187974379776882291625731211270),(429,139100905914530),(434,138554573168781),(444,105015642783906),(445,1148553160883421371),(446,32989308690452),(451,262474118076930293647676858374),(461,80273342496835),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(472,1148557009375445046),(473,178125984538628),(479,125908712800453),(481,53330475188249),(485,1468220762757849094),(486,1468229558850871302),(490,126457663250566),(492,2251562889032633751946526342717458),(496,633902378470253127524559429728),(497,262473816915476624306270896153),(503,139103590326441),(504,1513271053555212304),(505,8412530502476195242009),(508,15053020595190753755202),(510,923326993851793540),(512,932334193106534532),(513,279807395833728110513388732462),(514,986377388634980484),(515,62126568210473),(516,119860593524899),(524,229701174859841555),(526,8560320698774741164228),(528,77078356093358340448616593),(537,2679079),(538,38387453479846891496267846),(540,53327991848968),(541,1842030525603495980),(542,563012082741321796),(550,131957436235919),(570,1751949738842415122),(580,5172484921459995222698193244971047),(591,1801492083522560018),(596,628930970427447006386103394440),(602,9408979020803647176866),(609,139103590523025),(619,262473513614020486333089488900),(620,9408979020803646758966),(623,596756920637207539235638665241),(634,5839020087),(636,15436906723),(638,37782953708079925550268453),(646,95119098388615),(660,67),(661,131404995559591),(662,55531914371117),(665,1071984270166769830),(667,120960373596308),(668,7674777876554405118097),(679,454917441454284817),(684,563017031214809165),(685,67627347927078),(686,11601918232341001998836309100870762478751747088390),(687,20771337609745775615891122542405337132),(696,13429734148748914294828),(697,901257829432699492432431382569),(698,13429788191944442740780),(707,8117450179329336729622),(708,20605326119330257424844081876494204960),(709,1135039063399170220),(710,1135037413527748780),(720,13503521126143398363182),(721,13503584177088541343790),(722,13503584176538181550126),(724,1108018014988288207),(725,38387490341792246518718486),(731,9408911430521795690641),(733,1080995317645164718),(734,1144046262788145326),(735,1144045712428294318),(752,15504023716),(753,144296838723706290810587421937615168020501),(755,314467601055266492132563820548),(757,88859811120687052333850660),(758,3579060193706555678737),(790,1148557008502694048),(794,1144052860663341242),(796,563009333827764284),(803,4612235513113438953532),(807,1157564208629399648),(812,846777347407683732),(825,1153061708313116862),(826,125355601207437),(832,1751936540138848260),(833,391858252256043033),(834,1769950938648330244),(835,1787965337157812228),(836,633901471333153050184327233708),(837,1751958533056086060),(838,1823994134176776196),(839,3318039),(840,1842008532686258180),(841,7748447747163028619411),(844,3252489),(846,3318025),(847,3350793),(848,3350797),(849,69825095983126),(850,3350799),(852,3252501),(853,119860593524822),(854,3318037),(855,3350805),(857,1148557009375109293),(858,15089733919008555704326),(859,262470492037476332793191841836),(861,3219749),(862,3252517),(864,3350821),(867,3252519),(868,1148518522240155798),(870,3350823),(871,1769972931565568044),(872,14646976032994075500562),(873,1783483730447679532),(874,990388907281733631615105925138),(875,1819512527466643500),(876,9408695262688423854230),(879,1031424932129874068),(880,14352044320389790793794),(881,14499618272979467206722),(882,14794766178158820032578),(883,549493036112404539),(884,69826370846779),(887,1499283),(888,344402645863517909730330555692535451336840),(889,32040076413534074168787010),(892,3252549),(893,3318085),(895,3187015),(897,3252551),(898,3318087),(899,391835709717291015),(900,14942340130748496445506),(901,32988368936977),(902,14610298737421724516418),(903,1837518131762454546),(904,1148557009375518910),(910,3318097),(911,17613609726801645310645872814238875652),(912,15053110685878018850874),(913,92368641335345),(914,828762948495523990),(916,307041169708493862060008505410),(917,3318109),(919,14832074838),(920,68723637919792),(921,824258248953725061),(922,80273342496875),(923,756685010740740136),(925,1026900988382969956),(929,1134987379439861884),(932,1143994578694602878),(935,1080944183911415920),(936,80273342496854),(937,819735405523927094),(938,1035908187637710950),(939,80273342496792),(940,80273342496864),(942,9408924972110828724393),(948,810728206269186100),(954,1010196855158174857030877593632),(958,15053034108739421585474),(964,54429382639636),(970,17614238573116594006839822205619388460),(974,68726255394893),(978,9261305965378909757502),(980,68726255132717),(981,486444288650321940),(983,981899629007347752),(984,9408974522152426127550),(986,314470925896463391132351897625),(988,144295842390971137499199861702962712723460),(990,454893802491289620),(992,76473782494107423305220258),(993,463926291520200745),(995,563003284902903825),(996,77077913330979720920457388),(998,108097937136992260),(1005,3726584609449915523078),(1011,9408974516655337750718),(1017,2150098844208105591415719610859524),(1027,1491011),(1028,2150098844208105591415721020260358),(1034,14610298722576773791788),(1039,68915560935102388437680265),(1041,22542404493329),(1043,8560329705973257527462),(1046,30830818381368988665061396),(1047,1040360653732487192),(1048,1153061709319733421),(1049,1002769819274691912755181092930),(1051,178128199131140),(1053,77075810226508334890238102),(1055,2048766033420227578026672261546020),(1060,56630687752199),(1067,56631426015279),(1073,279256165937225769),(1078,508950742452011053),(1083,2535563670948496279326199804018734),(1085,53330475032593),(1087,3006759),(1091,463924093772251215),(1092,139105000063164),(1093,262460819671553603842240454660),(1094,9076653868811761819798),(1095,69827377741886),(1096,69825297276990),(1097,8523332619641111781512),(1098,463909248217432086),(1099,122105418761066291059302436),(1100,1071984270166614182),(1101,572024230469492798),(1102,67624126308374),(1103,51682885394454),(1104,34088551882774),(1106,9113538349759926034565),(1107,8744567407048492089396),(1108,60480052568134),(1109,12950091770787864870978),(1110,14905446626656480796713),(1112,1148519072331612310),(1113,423386197419933718),(1114,572017632124526614),(1115,51682885427219),(1116,574467049602587974962543591449),(1118,17046528094),(1119,28412966742123786121822212),(1120,1112492474403037332),(1121,30240126828564),(1122,626473224678613065226743316512),(1123,21103786607840337574906942082263777312),(1124,9408924976506190790818),(1125,103366442524819),(1126,896315842521899142),(1127,55528894382125),(1128,62126567981073),(1129,218258158952452),(1130,77380587498732848208527522),(1131,123615875086324775648419849),(1132,238713322386694149),(1133,8781695141206178586793),(1134,563012082607030308),(1135,7010591510958125162646),(1136,1148522920622260386),(1137,8117450201325408387220),(1138,8449599681043237249172),(1139,9335043388883439091857),(1141,69825498669118),(1142,569516195697485668369336287366),(1143,1148519070989205558),(1144,572019281996005438),(1146,77380144857964063808397509),(1147,14905446622258098716704),(1148,572008835561537558),(1149,32989040254996),(1150,69827377725500),(1151,69822679744544),(1152,68726725271643),(1153,454896551270432809),(1154,9371842310234642235534),(1155,127558718603428),(1156,103913848479780),(1157,68725651243059),(1158,572010484829143110),(1159,13540387581146570522690),(1160,2271904730338006202848682145497134),(1161,70126220505421030774726681),(1162,90712930852902),(1163,17614319611137471145937248689284505606),(1164,1842030525804879918),(1165,238717171281231877),(1166,34088551882790),(1167,92365486620705),(1168,32039854985043497856811012),(1169,76171182117838041390874820),(1170,1139514621721690274),(1171,454892702644117542),(1172,810729855536627764),(1173,885524789128048197636),(1174,68727664902197),(1175,563012082606932016),(1176,32989040255012),(1177,1148540515157377110),(1179,67627213692964),(1180,828762948898160788),(1181,62129655382057),(1182,42041703709569996652469857348725506193),(1183,1139538264443338957),(1185,74355727132377067843403924),(1186,9224412492627606724791),(1187,454892702778163205),(1188,2150098843603716468584700197396484),(1189,5132058759699407531524040141357188),(1190,8855464076159572877366),(1191,120958896832659),(1192,7674566190327542120583),(1193,563003283896442905),(1194,633901471333153050184327495884),(1195,1148555905367113890),(1196,68723033899040),(1197,563003283292422169),(1198,4685909891719534927897),(1199,30240126844950),(1200,68727664943149),(1202,563012079385387040),(1203,391843407506776071),(1204,508960090515308561),(1205,67102135271651103980306577),(1206,436871705521209361),(1207,38387896282777701094899756),(1208,83015275585556),(1209,563017029805252677),(1210,846777897297813668),(1211,16912310364),(1212,14905541226988136898592),(1213,70126147164369276082561146),(1214,56628540219439),(1215,9408965512754617892927),(1216,38085074311363111413989420),(1217,103915996954786),(1218,9408947493954839863391),(1219,1126021967399051474),(1220,140202498285778),(1222,936845489248239752),(1223,828761849185280148),(1224,53332622835737),(1225,70126220757662195010773079),(1226,69825297104947),(1227,609126650398519927660924878935),(1228,9408965512754617868478),(1229,1148553160883396798),(1230,247720521641435143),(1231,15089828501747556081668),(1232,9445881522749001547966),(1233,238708374114467845),(1234,810742502202318997),(1235,391851654179504150),(1236,391851654179504153),(1237,1044961022799282309),(1238,47833453846550),(1239,29140078297108),(1240,62126433706001),(1241,563000534983155732),(1242,572010485164728400),(1243,572010484829044787),(1244,572010485164728352),(1245,609122116668293273752850309140),(1246,72845455256526777146785932),(1247,62126433837088),(1248,1144006670839177256),(1249,1126035161940942995),(1250,1153061709319823522),(1251,120959433605267),(1252,68726724976693),(1253,12282151059),(1254,2150158270771006118243477641109550),(1255,990912327162527892),(1256,999887088206897294),(1257,563017031214735452),(1258,32988100558865),(1259,83018967040070),(1260,1044961022799618212),(1261,454888304127713285),(1262,59380406312996),(1263,9408924972107674493094),(1264,60480052420678),(1265,495452589698629654),(1266,1148531716178313370),(1267,7674638264415596716168),(1268,572024230469492830),(1269,8117414164280642797713),(1270,631419243840446821342454792354),(1271,60480052568102),(1272,8892262985418631422092),(1273,55617266090229096805867612),(1274,1144046262788087982),(1275,314470321470415540720478142508),(1276,17614319690372888063741565640026431525),(1277,1139548152262303761),(1278,495452588557656105),(1279,7748515297857360601148),(1280,69827377872990),(1281,563017031214735420),(1282,463893304023654407),(1283,8781474434586324025489),(1284,828762948495548566),(1285,1126003273486450751),(1286,454892702778204165),(1287,53330475089945),(1288,88255311515560969450618884),(1289,9076843046387410083975),(1290,572025879736934494),(1291,1148544913941799047),(1292,1085495069048594558),(1293,69827377856604),(1294,77078356138428422925230134),(1295,936845490254913671),(1296,8449437547608159715461),(1297,9076874545743393079471),(1298,9076626847213997645974),(1299,626473526762809314453939830934),(1300,55617339782623201728381015),(1301,572019282331623472),(1302,9408965512753543889007),(1303,131951059410985),(1304,77075810226509984157679766),(1305,38085258972461381534007340),(1306,56631627399206),(1307,262470492332655769768214151186),(1308,1071978770998018193),(1309,9298239956233342033961),(1310,1085495068914893005),(1311,69827377872958),(1312,633902378211998707192077582498),(1313,77380661402821421431185430),(1314,1153061707239252143),(1316,69827377455136),(1317,68723436593188),(1318,508963389520404559),(1320,508929300297359377),(1323,4612194978515151822873),(1324,4612194980714644938793),(1325,47833453633555),(1326,572024229798355023),(1327,846777897163571333),(1328,68723436609568),(1330,563009333827960868),(1331,508960090381459488),(1332,2150190453584585897409895756611588),(1333,9445881522749001416894),(1334,131407545245744),(1336,91820294275113),(1337,14647012062339038109700),(1338,123314603042287727034376258),(1339,8275537589216073184804686313168962),(1341,508967237811044429),(1342,463926293466570784),(1343,6973324165209573892102),(1344,1148517422460141730),(1345,1148557009375428796),(1346,7584178217),(1348,25994340335139282386731012),(1350,1153061709319749815),(1351,47832917008403),(1352,34088551653395),(1354,508963389318750249),(1355,1040432681274671254),(1356,77380661294717437517365296),(1357,391851654649405465),(1359,37480611392548597437677612),(1360,572019281996062790),(1361,69822679752751),(1362,33539064520742),(1363,37480611536681379444654146),(1364,2271899778577775274351287710793772),(1365,16107003945),(1366,9335178504565552955440),(1367,463924642386993193),(1368,9408924944619749523601),(1370,1144034165945630846),(1371,936845490254913669),(1372,130299712094288),(1374,76473450488675817503498281),(1375,391843405828882440),(1376,563012082607079492),(1377,138553766846531),(1378,16912310332),(1379,572025879736918076),(1380,441397847553171511),(1381,8389484636),(1382,11953832471271372431369),(1383,69822209974304),(1384,68725651243067),(1385,4685909895568966672416),(1386,69827176046639),(1387,81915763957768),(1388,846776247023599764),(1389,454889953395154949),(1391,9408947493957323702462),(1392,486444287844851717),(1393,2545947948336170573830),(1394,277330608654923736974124138512),(1397,123615875104352918053109764),(1398,342311506240749574),(1399,2435204416456364179460),(1401,262462330902642123870004674578),(1402,311992928758668593755471593516),(1403,30239858483222),(1404,391835709247488007),(1405,247725470584791078),(1406,2576128491365168170659189658861612),(1407,68725651120160),(1408,8389361723),(1409,1026940575633997924),(1410,101553901355202208690978892),(1411,1819512527466668073),(1412,277332120402588641210264829996),(1413,572010485164728345),(1414,56631425687559),(1415,56631627227183),(1416,59380540940324),(1417,463924644199129120),(1418,224305472905220),(1419,77078319285480922382450878),(1420,178126320082948),(1421,59380540940356),(1422,55531578957860),(1423,9408965501757622247602),(1424,2213857015963320467462),(1425,8523702366),(1427,8523595835),(1428,56631627014151),(1429,8892375587506359509128),(1431,572024229395554336),(1432,2804215865172004241414),(1433,8892375605650314944687),(1434,2435204417556077133828),(1435,108312969494662),(1436,1040432131183337622),(1437,22542538678277),(1438,423386199231766547),(1439,454896551404675113),(1440,277331515939669825596911108140),(1442,311998371138700355953962106924),(1443,120960373522613),(1445,572024229395554366),(1446,8892357561009866678372),(1447,68727060545581),(1448,139100368994468),(1449,56631627382820),(1451,563017029805285453),(1452,252569087675446006927650267140),(1453,132506654630014),(1454,1085481319381696648),(1455,572025878663061559),(1456,311992929976338370547801489474),(1459,14352066847183013888044),(1460,76771438557433324471173196),(1461,131398552559654),(1462,122408425186410819356295234),(1463,119688342092277903713206338),(1464,9076883579334148350118),(1465,906210194089666827543604756526),(1466,12027736546106338050089),(1467,103366442524835),(1468,1080983771162443888),(1469,486444291670548557),(1470,103366241173668),(1471,68726725247067),(1472,68722698330144),(1473,2576175536713659888926703575646268),(1475,8117490733720645304465),(1476,1153061709319905485),(1478,54432134520902),(1479,828761849185288354),(1480,8412548563055132721192),(1481,463926291117498400),(1482,7674566190327676338309),(1483,1468220762757849127),(1485,56628540227631),(1486,463901001544548359),(1487,144296838723706290810476723457673614475268),(1488,56631426162767),(1489,1148555359906676919),(1490,906210194052750820848292970534),(1492,77077913394053208803508400),(1493,77077913394052657503928489),(1494,32988368994321),(1495,5172623571047844377542671662915746),(1496,130300517253180),(1497,20605326109424016879879445022568448066),(1498,9408947495606859612358),(1499,4686036006804967399511),(1500,108313439436965),(1501,14905536726690467266606),(1503,126458804101254),(1504,563012083211083824),(1506,122601385640006),(1508,563012082606833724),(1509,563012082606833717),(1510,508966138030718993),(1511,508960090381033489),(1512,1044942874816946247),(1513,7674638263316085088392),(1514,120960977502356),(1515,9445881521099733712991),(1516,572025879736918108),(1517,14905541230839514701856),(1518,824251100920053800),(1519,815243901531111464),(1520,609136019573626447386241253544),(1521,8523251547150365376678),(1522,1031425481885761669),(1523,572025879535558743),(1524,563003285842878496),(1525,8117513257767505510534),(1526,9224480049372071608498),(1528,53327991848980),(1529,9076870068535266394247),(1531,9445881505701805949078),(1532,9408911461862038323398),(1533,9408979020801432281250),(1534,1148545463832297679),(1536,69825498636355),(1538,70126147096801536703266948),(1540,1044925280349356118),(1541,129757943210148),(1542,1148557009711145135),(1543,9445881521099733852350),(1544,8523538499),(1545,68723033915428),(1547,62128782958640),(1548,131398552535110),(1549,1044961022799421573),(1550,4612240016713468903485),(1551,572025879736934455),(1552,6308945987),(1553,391847256133115929),(1554,62126567923729),(1555,508960090515251217),(1556,47832447107091),(1557,127008962322565),(1558,69823015346224),(1559,1153061706366836926),(1560,1126035160598937763),(1561,69822679760918),(1562,69822679785494),(1563,572004985123282969),(1564,69826572509251),(1565,62129789599785),(1566,7674768869354546274440),(1567,8892253978219376681096),(1570,13503584176538181550119),(1571,9408924972660920205478),(1572,2576128490155799620174094440783916),(1573,1148557009375502556),(1574,13503584177088541343783),(1575,1040432131384615062),(1576,9076820502547864535190),(1577,262474118076966323544475885574),(1578,98967322140813),(1579,88859848212345678522023942),(1581,101167217918116),(1582,119860593524760),(1585,8486529193588755890272),(1587,8560068465856640852101),(1588,252559716987521837668862312452),(1589,15053110685878018891834),(1590,563000534513369133),(1591,391858251249369095),(1592,4787215711312213245700121644335272),(1594,3800421130838347161625),(1595,125908847050900),(1596,65894242622850078675615876),(1597,8781650092566125265031),(1599,423386197419933721),(1600,9445881516149313994914),(1601,1148555359436914863),(1603,138003474841748),(1604,7674633757517434462344),(1605,563012082606768164),(1606,1567320846287716433),(1607,110016824881920225047052356),(1609,981897982155816976),(1610,62127776063527),(1611,2292162378722577750530310229311524),(1612,69826371084375),(1613,572017629976780822),(1615,2576128491667288936085707345477676),(1616,124809335308436),(1617,53332622811168),(1618,262463237744553761983627837444),(1619,163424407381515613988601249796),(1620,1652857348336697348),(1621,18611342099260499994968268333337944110),(1622,1148543264271990884),(1623,8892402627796626940069),(1625,19948751844240868136501252),(1626,2028404386586195586886435954900998),(1627,262460819745340580137078677510),(1628,119860593524832),(1629,262474421489161483201370275844),(1631,423386197420032007),(1633,495452587550883862),(1634,572013781216305199),(1635,454892702778335252),(1636,1012666085185398941849200246788),(1637,860289795288826018),(1639,32040076413534073967444034),(1640,572024230469533775),(1641,9076653869361651949734),(1642,846777347407683748),(1643,119687567288493311217205314),(1644,13503521126143398363185),(1645,77078245444448234050519202),(1646,572025879736934462),(1647,906210194052786850746367066150),(1648,441403896880578610),(1650,572025878461669447),(1651,572025878663061566),(1652,572010484828921881),(1653,1463728156904374316),(1654,1148550411634647206),(1656,572025877991931983),(1657,32040297760945562395926534),(1658,1112492474403037317),(1660,463901001410486280),(1661,1085497267938148548),(1662,574473699137772625688639185032),(1663,309519165997544756919495245870),(1664,463901001746030614),(1665,3800421122591875735577),(1669,807167736727741344533778341910),(1671,508967237542346769),(1672,9445881521099197178046),(1673,1153060609606402210),(1674,26297199033400584453537796),(1675,1148557009375518903),(1677,68727664844845),(1678,3210048751038498021398),(1679,144296839433652524847091427499431833165847),(1681,549493036447842323),(1683,995365343147515929),(1684,391858250309730311),(1687,76169005104756330836492342),(1688,68726724984891),(1690,4501469469831491633191),(1691,4095641094161963606038),(1692,10773132750418941878293),(1693,119688342114800850189107244),(1694,4685936904520669257750),(1696,55617340021349719261298740),(1697,55617229331862682975256628),(1698,55617340012335922936791142),(1699,55528894341140),(1700,8389492795),(1701,1130473333042503774),(1702,74357498236005667501957255),(1704,26391030702085),(1705,7181320242),(1706,1148550411634393254),(1707,62129655373895),(1709,490917101146767368),(1710,572019281391763503),(1711,7305658333200229924999),(1712,69825297096763),(1713,1148550411634647238),(1714,9408695262138332397718),(1715,1139543212245418148),(1717,441397847687389234),(1718,68726725247027),(1720,77078319244922132490059878),(1721,1157565308946219104),(1723,1148557009375445175),(1725,1107989974287311011),(1726,495452588557590569),(1727,1085497268072390852),(1728,990895282853126277),(1729,98530332310453589293457414),(1731,981897982156111924),(1732,855785096552456327),(1733,1819512527802261548),(1735,981897982156128310),(1736,23112782560153677655607977964007168685231807995910),(1738,1135026966690889852),(1740,391858251249393671),(1741,1085493419445690537),(1742,1085493417432424617),(1744,633902378359595188227398795426),(1746,140200551743650),(1748,88859848212345678522023959),(1749,7231862348606625349765),(1750,68726725247029),(1751,67623992074276),(1752,2028404387190916764624879892971526),(1753,1819512527668027438),(1754,563000534983155748),(1755,72544367756494956485935254),(1757,5132068672287477190466749028532369),(1760,9076843046385531379878),(1762,563012082606833700),(1763,1139514621721690279),(1764,6494042131851214160008),(1765,144128933447737351),(1766,1085469776657326242),(1767,72844643581776435227148424),(1768,95669055668379),(1769,76472675441733133845823633),(1771,14315123785353289572356),(1772,1031427681043259561),(1773,88859848225856477404135430),(1774,76472122016892924422422673),(1775,4685981953712290521136),(1776,99515802632216),(1777,140202699489376),(1778,1148540514352070752),(1779,9408979014206442307680),(1780,62126098341920),(1781,10847144917140509089798),(1782,10847144930335655264275),(1783,59848580340443732211957862),(1784,100615448461408),(1785,6752323575428915626008),(1786,572024230469156911),(1787,76471605571119701638324386),(1788,14905541237437054664757),(1789,906210496653181138926179958844),(1790,69827176136751),(1791,572019282331172911),(1792,6752269531131325227032),(1793,10884056434532395089986),(1794,100616656707691),(1795,9298240002965606924421),(1796,5111761501465224958596606862622853),(1797,8214625979663433999105997542727700),(1798,74357830281905344559308966),(1799,391843406298685460),(1802,572024230469533743),(1804,76471347307691621823561876),(1805,463924093772226582),(1806,508963389318815791),(1807,62129655373872),(1808,1148555360443424943),(1809,132506520756388),(1811,69826572550191),(1813,9261256398290855673892),(1814,5172633493308612027649046307143830),(1815,129757741392005),(1816,1112516666678870180),(1818,463924642386616327),(1819,1135007721545826428),(1820,132506654990502),(1822,1044949475913162761),(1823,89162190343223924555874370),(1824,17614360195764928077432756408097587204),(1825,62128917037073),(1827,88255274419400942389723140),(1828,62129655521297),(1831,596757225156310956348273868950),(1833,2292174746032384111998074867736582),(1834,1148540514217672758),(1836,97309530816520),(1839,1080995317645164591),(1840,9445881522749001294014),(1841,8560221604188903317640),(1842,418872699906048006),(1843,1085463728806428817),(1844,631419546256495266526410383522),(1845,72846562344937562890952873),(1846,9335137999111571931190),(1847,62568921720526574835605640),(1850,1000287592003346619396503273478),(1852,8892267488468502978696),(1854,62127776047141),(1855,436900846203306001),(1856,13745237663752),(1857,22541666254865),(1858,262463237855265752722788368388),(1862,9408843893572164190248),(1865,124809335333012),(1866,2150185501824613263864678278397958),(1867,9408884439714383716527),(1869,270245118056177705),(1870,9445818460806728515759),(1871,626467786025539745885078233250),(1872,8560226112736332939399),(1873,1130507972356915350),(1874,38387564236863727164506116),(1875,1148544912465641617),(1876,626453277218428270220366127266),(1877,311994441502579288907440308268),(1878,999919526551486614),(1879,238718270792957957),(1880,8560226107788530868359),(1881,22541666271249),(1887,1022421581367271574),(1888,9371770231199187894398),(1889,124809201172684),(1891,631419546256301607894142754978),(1893,247607957310054215329660420102),(1894,1824013929413140486),(1895,29139474219027),(1897,936844941103079560),(1898,391830761445163027),(1899,262473816140686350512724017158),(1901,423386199231766535),(1902,551275048751903001356574278560723528859673),(1903,14905541226988136923168),(1906,120960373522565),(1909,127005875118215),(1911,6494015110253449953413),(1916,454917440850173957),(1919,436883251869720593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2736124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35944f782bd1969 0xe640e385c70536 0x12ee0f0834506b6 0x189e2a583b907d9) (w 0x170c1cc82d91621 0x380436442d98b8e 0x13cc2fe82bd05b2 0x3c41e286270f1e)) (q (w 0x11c424e8491091e 0x114c3ad807f0e52 0x18a4127879713f6 0x1e4c3c380330c6e) (w 0x1e43c880890f0a 0x13b42288ca305ae 0x17f22e1c4eb095a 0x146c02682e70202))) (q (q (w 0x3264248848f06e2 0x1ca4238849d11d6 0x328c27584ed0f0e 0x20ca026cb2715a6) (w 0x2b4c0268bdb0b22 0x1e4465185c30f36 0x22431b82d700f2 0x2492026c7930f0e)) (q (w 0xb3418f835f175e 0x39c3ab41018c2e 0x1e14004803285cf 0x13602687830112) (w 0x170e2fb84870a41 0x172c64a823f0ef9 0x9b41cb423f89de 0x29d436681c10526)))) (q (q (q (w 0x2ae4287423f847e 0x189c2a583b908a2 0x27bc291878f09e2 0x7841e283c9047e) (w 0x131c26587930f0e 0x149c025823e8c9b 0x1fc2e1864d0926 0x1e43c889fb0eb6)) (q (w 0x1e4c3c3803303c2 0x2e8c2c784c70996 0x2a3433c87970c52 0x1e6c0448785098a) (w 0xb9a11fc04d099a 0xc7c0fd8df31b12 0x13343cd8383047e 0x1e140198637009a))) (q (q (w 0xb4090404d8112 0x173211fc2e105be 0x222422b85610166 0xe3c1a3834d0336) (w 0x227c238823f068a 0x1e43c887870922 0x93c3cb86290f06 0x2243c2804d0982)) (q (w 0x3ac4a8875685cf 0x31742348ddd010e 0x38b44e584db09ba 0xe0c30b86290efe) (w 0xf24173464d80fe 0x93c32680f1092a 0x58c04487850066 0x134260816b0eb6))))) (q (q (q (q (w 0x8fa173c0790f22 0x23e41e4823f8716 0x239a326c89f092a 0x399c23683ed0906) (w 0x1dfc1e2854d00fe 0x2c3411f44838982 0x19342fd85f71122 0x23c41c68226847f)) (q (w 0x123c24187970cfa 0x1e44173879b047e 0x22401980790f06 0x13040b5875b02c6) (w 0xa2c777423f809a 0x41408385cf0eae 0x1e5c716858f089a 0x185c1c1824f1746))) (q (q (w 0x1334272879b0c52 0x2403c823f098a 0x58c0b5875b0982 0x2240198785009a) (w 0x8fe06e8cb2809b 0x1244087811308e6 0x93e24a83c91842 0x30842488471154d)) (q (w 0x1362173cca309d6 0x205c33c8b891caa 0x2aa241c0890066 0xcdc26d8613002a) (w 0x39842d78c310482 0x270c1b38a6b0cde 0x20c41a284f90786 0x19e45c48a831896)))) (q (q (q (w 0x185c314804d00f2 0x93c22a82e68157 0xed41f642e789da 0x1374101820516f2) (w 0x163c15e86770d92 0x185c27989ef0bfa 0x1f43a742038706 0xaf445844d980ee)) (q (w 0x219427982030bfa 0x127424484d90c4e 0x122c39489cb092e 0x21d422883c5078e) (w 0x1ca2101c0f10706 0x19362fb84711626 0x21d41738203091e 0x328c61084830156))) (q (q (w 0x13b42758629095a 0x18dc01981e1009a 0x3646c881148407 0x7840b68c891ba6) (w 0x1e9c07a80f90b82 0x123c23887288907 0x120c31383c50d2b 0x18dc409876500fe)) (q (w 0x328c61080890066 0x27ec27584ad08a2 0x120e02684ed08a6 0x17f2039c1cd00e5) (w 0xb6627989ef05b2 0x12ec6c080730e75 0x270c3b787bb02da 0xe0c30b862909f2)))))) (q (q (q (q (q (w 0x1f44e5802080e7 0x1cc313807700fe 0x1ca424e848905b2 0x18dc1e2848b0706) (w 0x27ec25684510066 0x3e407884530c52 0x308434a804d01ea 0x93c24184531946)) (q (w 0x13427684eb13f6 0x18a431b803303c2 0xe0c245848880e7 0x154c2aa85210a46) (w 0x3c424180730aae 0x78410189fb049e 0x18a402680790066 0x940248d1480e7))) (q (q (w 0x44c0878491092a 0x7044f742039842 0x361c49e8c3c849f 0x38b464484dd06b6) (w 0x3084394816d092e 0x13ac25684511946 0x13b422986170f46 0x18a44fd876300fe)) (q (w 0x80c1c180f11002 0xb663f786370ffa 0x17dc2388e031b51 0xb6431383c5091e) (w 0x114c3b1807f0406 0x1ff4055880113f6 0x78431480730fde 0x308403c80890066)))) (q (q (q (w 0x12b427684511946 0x17a2039c04d09d6 0x17f414582db1cda 0xdc42c7851b0732) (w 0x23ac64c855d091e 0x15343948471093a 0x206c40b80c9164e 0x3e42288ca31842)) (q (w 0x22f427684eb05ce 0x3be216cc63703c2 0x323a16dc9a3031e 0x1a4437e87411632) (w 0x1a32244c4f305b6 0x1c2c04f80a71346 0xe641458b4d0ede 0x21a4475855d1396))) (q (q (w 0x12ee45e84ed1842 0x8340fc860118a1 0xee431385170a1e 0x11442a684bb0aee) (w 0x3e424482d901e2 0xb9c07a8729078a 0x308401981e10112 0x13ac2768ca3117a)) (q (w 0x83631b83c7009a 0x21944e584d90c4d 0x3c422883c5041a 0x3e407a848905b2) (w 0x78404488bd05ce 0x30842768ca30066 0x120a106c637009a 0x224173881b1a96))))) (q (q (q (q (w 0x123c106803303c2 0x13ac65188bd0c9a 0x13431b8c2109da 0x120e048874885b3) (w 0x239c46a8d810172 0x1fc0b68c8906b6 0x27a43e9877b1396 0x19f416c8729093a)) (q (w 0x123c10685c108b6 0xb9c078864d110e 0x308401981e10c6e 0x12b427684511946) (w 0x83602688bd09d6 0x1c64296870b07e1 0xb662fe86d115e6 0x1fe44538e6b1d3d))) (q (q (w 0xb9e40087a30c6e 0xb9c23884f305b1 0x23ac64c83710b1e 0x20042a68729093a) (w 0x13ac25684ed08a2 0x3d459380c90fde 0x308465186370406 0x19f41c4822685cf)) (q (w 0xb9c2e088c711e2 0x22f410688050192 0x3084044803300e6 0x13ac2568ca309da) (w 0x2446f74073809a 0x272c49e8d810172 0xf141ad88e70f82 0x12442478c8901e2)))) (q (q (q (w 0x1fc394847102da 0x21bc229845b0ee2 0xcc31b86290156 0x13b42288ca31842) (w 0x22440884eb095a 0x1e403987bf10d6 0x32641b885a08157 0x3b743a5872911d6)) (q (w 0x21cc06487b50173 0x1cc43587fb0156 0x308427684eb1946 0x1ce03c804d0c6e) (w 0x267c01387891b51 0x2ae0878115091a 0x83626384cb154d 0x89e26384cb0b11))) (q (q (w 0x3322055c6cd0155 0x2ae05580dd01b6 0x2ac2638a75044d 0x2241d842e78b86) (w 0xfc603983b1898a 0x16e43e08b1b10c9 0x1f2c5d1816f16f2 0x104c20b83f1102e)) (q (w 0x18dc256820d0816 0x18a403984c50112 0x170c62685248913 0x1d1405585f7090e) (w 0x1bc225dc6e307f2 0x130403f816d089a 0x1f2c3bb83831746 0x12ec22c83f1102e))))))) (q (q (q (q (q (q (w 0x78424484ef08a2 0x131403c80890066 0x1cc26384cb099a 0x21d21f8c629009a) (w 0x20d2244c8131aee 0x12241f888071aee 0xfc603984c50112 0xdfc2d8809b0511)) (q (w 0x21a474f81c70556 0x5bc55a854d1636 0x13bc2568413082e 0x206c3e984c50066) (w 0x1cc26688830112 0xee467e44898816 0x1fc0b6886909b3 0x1dec58d854d056a))) (q (q (w 0x114422c8411081a 0x20f444184bb0912 0xcc0f083f110fa 0x132c26680790112) (w 0xfc60268073098e 0xee46c7846319f9 0x1fc0b6816f0a96 0xa2c5d18765101e)) (q (w 0x105c20585d11636 0x1e4277820d0826 0x163c31489fb098a 0x13403983f105ce) (w 0x18dc01981e10112 0x171c38488f68913 0x165424484bb88ae 0xcc0f0863705ce)))) (q (q (q (w 0x1cc26384cb0112 0x43a244c3f1009a 0xf241618113047e 0x170c2908d53091a) (w 0x27ec24485530aaa 0x1cc01981e10c52 0x281a11fc3f1009a 0x3a7c3bd8489838e)) (q (w 0x21a414582a50a96 0x104c20b8b1b0ba2 0x1f4c27784ad041a 0x18dc173858f1036) (w 0x12ec26681e110fa 0x8fc43e82e70b2a 0x22401981e10c6e 0x1cc26384cb099a))) (q (q (w 0x28b2106c3f1009a 0x185c1c185210c52 0xe7c40383a3107a 0xd6c3e0893c847f) (w 0x13040b68c89017a 0x89c173c45100fe 0x113440089fb0ec6 0x18a433b86790b1e)) (q (w 0x1e8c30b8383151a 0x8343f788050ffa 0x2240198637047e 0x1cc26684c500f2) (w 0x1dc41738588841b 0x163c226886f13f6 0x2a3431486770cf2 0x1efc43986170706))))) (q (q (q (q (w 0x834408886b1052 0x131426684cb098e 0xcc31b807900e6 0x19e410740738112) (w 0x185c446420d80e6 0x3c410688170706 0x22403982d70406 0x1d92106c04d0066)) (q (w 0x83431489fb0572 0x1cc04484eb095a 0x3aa4518420d8066 0x185c18f8a2511de) (w 0xb5c10180f1041a 0x134019808900e6 0x146c16c880e841b 0x3264472848f06e2))) (q (q (w 0xd84238849d11d6 0x324593872901da 0x328c27680891036 0x80c07a84eb095a) (w 0x1cc16b820d117a 0x89e02686370066 0xd9c46f8dc70625 0xae618f83450786)) (q (w 0x8740e68dd90e75 0x15842ec85dd1622 0x194432980610cfa 0x6040cb8a27022a) (w 0x25d45bb80d901ce 0xc7c0fd82b90cb2 0x164464c872885b3 0xb6440d82270192)))) (q (q (q (w 0x328c10184ad01e2 0x83445e84ed09d6 0x13404480330c6e 0x1ca106c07305ae) (w 0xeb4471422786c2 0x158458884ff0302 0x1304173c4f30ca6 0x134113810f01b2)) (q (w 0x159458d43f180e6 0x1b1434286e3075e 0x123407c80f51b52 0x132c0f084f307e2) (w 0x134019820d098e 0x241a1f8c0891026 0x183c5be444d8a96 0x203c0cf8227089a))) (q (q (w 0x8341d8881707e2 0x18a4019808900e6 0xf0c1b38d7a844f 0xc7c30b83450202) (w 0x65c4b8883a8203 0x19644ba8b7701b2 0x89c18f82cd0202 0x406026803300e6)) (q (w 0x3622113c1051d81 0x65c20083b186f2 0x19644ba8ab501ce 0xb6415c84b7097a) (w 0x206c18f81fb044e 0x83426681010fa6 0x1cc02680890066 0x3004262823e8203)))))) (q (q (q (q (q (w 0x16da080c1011842 0xd6449280570b6a 0x10843b2405786be 0x204450e881713f6) (w 0xcc03987a70202 0x141a106c0890c52 0x32cc11fc0270052 0x3e410680d9022a)) (q (w 0x15c329856101ea 0x287440b89fb0eca 0x20440f082d70406 0xcc03987a70202) (w 0x22427584ad0c52 0x67c2f04057809a 0x1cc0198057101e 0x15e08080891022))) (q (q (w 0x40440986370171 0x328c27584ed0192 0x13404480571036 0x170433e820e8173) (w 0x15e03980570172 0x1d9426080ed11cd 0x18a4641881713f6 0x1314266881b143a)) (q (w 0x2243d3881100ae 0x1cc004810100e6 0x275c62740578066 0xe7c40383a11052) (w 0xcc039810100ae 0x143a019c04d02d2 0xee46b3404d9942 0x3afc0fb831c80af)))) (q (q (q (w 0x194a039c60f0c02 0x2263038ca11212 0x22205cc1070755 0x67c03c41018302) (w 0x167433042038bc2 0x1ce430d868b06e2 0xd1c1a685731112 0x2c4420a87db068a)) (q (w 0x6243e181bb157a 0x21542e0863709e6 0x1304044420d8066 0x151c6b3850f0302) (w 0x83442885770772 0x29432787df0fee 0x151c026420d8066 0x2cc2026c5770772))) (q (q (w 0x140c0b18b11082a 0x214409f818109e6 0xd84076804d15b2 0x4fa15cc0330f1a) (w 0x1db4076816d009a 0x1e343ef82b900da 0x60402b404d8066 0xcc0dd8a0510a2)) (q (w 0xb9c0c08e2a80af 0xae607684f315b2 0x1f7c3c680570099 0x214c10684c10066) (w 0x309422e404d8066 0x1c2437180a70e2e 0x17342e785670aca 0x83601987de80af))))) (q (q (q (q (w 0x1e3216cc5f910ad 0x29fc32943598066 0x1fdc63185610aca 0xd8415c43f190a2) (w 0x19f431481bb07e2 0xcc106885910a2 0xae626080a5009a 0x32e41f8c4771311)) (q (w 0x5943b68e210986 0x1edc1a2835b0732 0x38846f244218c52 0x185c31487b70f82) (w 0x17342c78cdb093b 0x194c2b085830b0a 0x340c40686170842 0x18a415080330f6e))) (q (q (w 0x1842288ea08843 0xea40f9893b1972 0x15842c1847908ee 0x31dc0c081a70a16) (w 0xd840768b510ca6 0x19f431484210fee 0x216405287b70542 0xae426083b90066)) (q (w 0x136106804d06b2 0x214a106c1070639 0x1a12026c033009a 0x7042fe86c50586) (w 0x2e7215cc8570cb6 0x362c369868d01fa 0x91451540fd86d2 0xf242018c97196e)))) (q (q (q (w 0x2a8452689ef1932 0x13cc40b88130b22 0x100c14d8a2a8843 0x27bc64c83c9196e) (w 0xdac2c88aa1149a 0x13041f044bb86e2 0xf86019864f10ba 0x3ec1b78d3d1535)) (q (w 0x11b4385876c8987 0x1a341f680a71b66 0x123c59480f5078a 0xdc442a88210922) (w 0x22a41e482b889f3 0x208427c865d13de 0x3b9227fc4c309e6 0x1f41dd84ff08de))) (q (q (w 0x13fe0f0854d0046 0x197c1e485f5122d 0xdc41b589ef1152 0x125468f848e8a37) (w 0x36c76a455d8a3e 0x1db40b282db0d1a 0x272c3ac81cd1abe 0x13e22b9cdf11042)) (q (w 0x3742fd8503075a 0x29c73a88cf031a 0x153440688210ae6 0x157429283c9078a) (w 0x130c1b583710a36 0x13e627981e110aa 0x1dc1f289c70eb1 0x32dc06e8d4687cb)))))))) (q (q (q (q (q (q (q (w 0x22a42e183c90572 0xdac279865d13de 0x36474042b986e2 0x18403f83e50eda) (w 0x208427f82b909f2 0xae60f084c310aa 0x1d6446f80e71c31 0xc7c0fd8d891be2)) (q (w 0x130415c43e58f6e 0x20341b383e50fee 0x329215cc0330986 0x16744678b2901ea) (w 0x1994593899511f2 0x1184233801489f3 0x124c59482ba89ff 0x11dc27f83ed078a))) (q (q (w 0xeec01184f308de 0x1f41dd80eb090a 0x13e215dc54d03c2 0xfe227cc995141a) (w 0x59400d80ab0816 0x357c02f876d0132 0x215441083c5090e 0xf442308c7a8133)) (q (w 0x1b14371840b1972 0x2644548c570b1e 0x131426984d102de 0x10c03b81cd09f2) (w 0xaec6f889cb0eb2 0x13cc42a882103c2 0xae401984c3101a 0xf941bf8df68133)))) (q (q (q (w 0x130404c40ab8f6e 0x130c40680ab0fee 0x134019885107c2 0x374346409986b2) (w 0x233c1708d8b01b6 0x21241f182bf0716 0x11cc07a83108573 0x22a41e48ca68577)) (q (w 0xccc37343e193de 0x1bb4386837708e2 0x1252007c00f0d0e 0x3a1f1c0f90792) (w 0x136c15d8cb90816 0x2154410866709ba 0x2174406861706ce 0xaee2398b3c801f))) (q (q (w 0x3c1f2c33d07c1 0x13cc42b885d1042 0x37474a400f901a 0xaec007848785b6) (w 0x13cc42b8a4d07c6 0x3e41088550572 0x13e616180db1c15 0x1b2c27c848707c1)) (q (w 0x27bc45483c90382 0x3a243c4f310ae 0x163c4d08677098a 0xae44068617090e) (w 0x217431488551042 0x3b4173400f86ce 0xae63fb84c106c2 0x217431481e1001e))))) (q (q (q (q (w 0x308c15c400f8066 0x12241ad42b98066 0x36414581631b76 0x36cc73a8393072a) (w 0xaec1f0868d0b1e 0x1edc42a882103c2 0x203442c8c250eda 0x203441083e485cf)) (q (w 0xcb42518b4487cb 0x33446785fd05c2 0x11cc07a82c301b6 0x18dc17384c507ca) (w 0x18a442a84f303c2 0x11740cd40cd90ba 0x39d476b83af0e3a 0x63c16d80dd0a06))) (q (q (w 0x215441084f3019a 0x309442e8629149a 0x131419e40cd90b2 0x1c00083e307c2) (w 0x18a441081e1019a 0x2ab2066c80d10ba 0x994149859506b6 0xae43db84c1019a)) (q (w 0xcc42c885d0c52 0x33405587f6819b 0x18a400782b9101a 0x3e019885910ba) (w 0x374503858f07c1 0x3b5c0e382a901b6 0x2ae0f0834506b6 0x132066c3b10e91)))) (q (q (q (w 0x214404c8359001e 0x2ac328400f8066 0x186c3b684c1161e 0x198461283c900ae) (w 0x12ec5268aa11932 0x216433e880d0b22 0xcc41088550f6e 0x2ae261865703c2)) (q (w 0x1cd20cdcc391069 0x7ec1898d89020a 0x12ec3fe8e05063e 0xdac1b8842110b2) (w 0x130c0f0803306ce 0x2440042b98336 0x2c3c72942e7902e 0x1ba41e4855700ae))) (q (q (w 0x2a8444d8c9913de 0xae41738591149a 0x130c0f080330156 0xcc42840578336) (w 0x264007804d00ae 0x37c4039400f86b2 0x152c717850f0a2e 0x23ec1c58e0e80af)) (q (w 0xf6434140999846 0x143c14d85610b9a 0x121465080fd08de 0x26406c80db01ba) (w 0xc046f383b90a96 0xafc611885d1736 0x215441080fb0986 0x26601981e10982)))))) (q (q (q (q (q (w 0x160c24e816f1971 0xe0c3e080571c42 0x1edc31486170772 0xcc04c880d0982) (w 0x1db403f8ed28157 0x28ac2e582a508a2 0x15842bb88590b22 0x152c74f837f00ae)) (q (w 0x2034055885d0772 0xcc3db84c10132 0x15c1f787f680af 0xb0476540578066) (w 0x13402b800e8133 0x3e019885306b2 0x136222844902b9 0x5b40c088230ed9))) (q (q (w 0x1e3403c813f16a2 0x15e019800f0fbe 0x3b32055c079001d 0x37b434186cb1aae) (w 0x8440128aef08e6 0x58c2b08e0f0226 0x18a43168d730ca6 0x2084007851910ba)) (q (w 0xd8426082d703c2 0x20343c680fb041e 0xcc02b80ab0012 0xdbc26f867c81fb) (w 0x20343c680fd0cae 0x3c0558009041e 0x4e2004c0570066 0x764106405786de)))) (q (q (q (w 0xc7c30c8cd281fb 0x137433b4139839e 0x32e41e98e62827f 0x11e423b83a91426) (w 0x3b463b416f8c06 0x192c528876d02de 0x2943ef88590f1a 0x80c0c081790066)) (q (w 0xee42878577127e 0x2ac0d384f70a7a 0x3e004800f0bc2 0xce153868b0db5) (w 0x29631283730cc5 0x63c367834705bd 0x233c0e18c690d8a 0x247454782ff01fe))) (q (q (w 0x24b43fe40ab857e 0x15542a9852282df 0x8360d9871e8407 0x2e3215cc5611259) (w 0x24b2173cba1085a 0x29cc180432d8c3a 0xafc06d80dd041a 0x14bc02e81da867b)) (q (w 0x17418e41db8a62 0xebe00787b286b3 0x145a1d8c4b907e1 0x43a1ecc3b90a96) (w 0x26a2012c113004a 0x2e020dfc1bf0792 0xd2464f43e1852e 0x2c0436943e586a2))))) (q (q (q (q (w 0x151c45c43ef95fe 0xacc05f43f18772 0x18a433e42b388da 0x33b2210c6550ca6) (w 0x3a6a02ecd6300ba 0x22fc090444986a6 0x121e1a28bb08243 0xfe2244c24b03d9)) (q (w 0x2c2c651849d895e 0xddc30e8b2f099a 0x5a421d86cf0dd6 0x11c02485248947) (w 0x2b9225dcb290226 0xe5a261c2910526 0x11c65244df95ee 0xc0c0128113058a))) (q (q (w 0x13e654884df05fe 0x146e25684e10b0d 0x187c44e82010601 0x19046b6824b0c42) (w 0x114c28d864914ca 0xe6c39a893b0f3a 0x1d4439d80090e86 0x10ec3a085748013)) (q (w 0x157622b8a7a8403 0x15ce310861f19fd 0x6042fa82b90a2d 0xae61a782e505c2) (w 0x7b22bac00f0fe9 0x6160c28b110492 0x19022c3c36f0cc1 0x105c66745898962)))) (q (q (q (w 0x135645584d48b43 0x2f022d8c36f1935 0x151c48345b78542 0x1e8a2e1c17f02f2) (w 0x254c1a285c796fa 0x5f400787cf0786 0x27622ecc36702f2 0x14442c5817f02f2)) (q (w 0x5e40be8c5a8c5b 0x5e4119862c8c97 0x27242e3462d82fe 0x19041a284b10d6e) (w 0x1eb40bc817d0c86 0xdcc374464d8f8a 0x148c5cb852086e7 0x12c421d8b148c9f))) (q (q (w 0xa6c01786491a62 0xf0c1cc863904d2 0x158c3bf87c502d2 0xbd232ac3af0f9e) (w 0x5f43d18655068a 0x124232ac0d902f2 0x1ecc4cf866599ae 0x17dc1d986fd0df2)) (q (w 0x299428385010962 0x1992333c7c50f5a 0xecc3d986f901f2 0x19242f984b11cca) (w 0x199c16e86391406 0x158c32a80dd01b6 0xebc3e787c50f5a 0x12bc5bf46558efe))))))) (q (q (q (q (q (q (w 0x221c66483f90ccb 0x102c2118c7708de 0x1d5428a85610b16 0x36c2f083b90f66) (w 0x4c00e823301ba 0x1eb40bf81790032 0x199e06c87cf0f8a 0x1f4c30185d9162d)) (q (w 0x186c30e85bb18ee 0x162c32183fb0846 0xee43d985150ac2 0x1f3c11c817f0466) (w 0xbd41a2862d0a7a 0x1e8c11cc17902fa 0x1dfc32a87bb0cce 0x16ee1d785c101b2))) (q (q (w 0xebc2e080ed0471 0x17d431e82e08473 0x114c147864c8bb3 0xd0405985cb0b9a) (w 0x27246d684af0bb2 0x14542b0858b0816 0x11341dc87550e6e 0x5e411985c10bc2)) (q (w 0xebc3e787ad02fe 0x4c11c87690b76 0x1dfc3dd8019003a 0xd4413a84a28167) (w 0x383c1cb8bc10692 0xfcc0b482a1137e 0x1eb439b87ab0f46 0x158c3bf84fb0f8a)))) (q (q (q (w 0xebc3e785bb0166 0x5fe00c801d0026 0x392465980f50ea1 0x43c08a8045047e) (w 0x158c3bf87ad02d2 0xebc3e785bb0166 0x78400c801d0026 0xd3c2e340b382fe)) (q (w 0x192c3d1417f868a 0x5e40be817e8473 0x2ce05987b682ff 0x1a3423884d11db5) (w 0x1cac06e80db0966 0x171e2b187aa8b77 0x14f43698a950ea9 0x36c69489230d0e))) (q (q (w 0x17c42f98b0301ba 0x19045328c6d05c6 0xeac2e084ad1ada 0x1d5c1d2839b0e6a) (w 0x1aac00787431392 0x2cc20283fd0802 0x17dc6948aec8bb3 0x2994280841301b6)) (q (w 0x31dc39d8dc50b8e 0x3c3a183a90bb2 0x100420287570d56 0x822ecc0b307fa) (w 0xd9412c8bcf131a 0x12b41f383eb0b16 0x2c0c63b89070a2a 0xeac2e081810312))))) (q (q (q (q (w 0x32e400783a9074a 0x10141fe84010d56 0x2632316c7570166 0x97412983e707d6) (w 0x2c0c28a89230352 0x176401085610ac6 0xeac2e0862d14a2 0x1d0c0f082d7074a)) (q (w 0x10143ab86ab001e 0x176605983fd0802 0x145404282531319 0x9644c6462d98e2) (w 0xfac316858b06ca 0x84581892307ce 0x36424080d10b8e 0x3c3a187570bb2))) (q (q (w 0xeac2e081e11972 0x101435583a9074a 0xb5c05983fd0802 0x12ec07a8cb287cf) (w 0xfae2798115021e 0xa742ecc4cb0d6d 0x174427684af052a 0x59c22d8bcf0f8e)) (q (w 0x12c425785d8852b 0x174427784ed04d6 0x36c1f5429d8b96 0x12ec16d8b311966) (w 0x224c3aa84f31636 0xe9c1d2845108ae 0x272414a802100fe 0x1aac00787430ac6)))) (q (q (q (w 0x100420287350736 0xf9c39b80b307fa 0x17443d4829c852b 0x27241cd8735052a) (w 0x1aac00787430ac6 0x2cc20283fd0802 0xd4c0c68dae852b 0x5a414a429d8682)) (q (w 0x10042028cb90eae 0x248a14ac0b307fa 0xa54581800f0a96 0x1aac1d283ab0b82) (w 0x2cc1fe8401080a 0x2d1a14ac3e70e6e 0x2d9c35c42db895a 0x11440c882ff0b96))) (q (q (w 0x1d4c1f6803101f6 0x92c2f88cd51582 0x35b40c08345065e 0x158c532864913a6) (w 0xe9c2e089230e76 0x2f3c010807f03c2 0x1d5c65c83a905b6 0xe9414a87690e6a)) (q (w 0x1aac00787430756 0x2cc1fe8401080a 0x1ae470e868a87cf 0xd1466a81910ea6) (w 0x60431080310a5a 0x274c58d84f30c92 0x1cec3aa856314ca 0xb6c1f3854b0a8a)))))) (q (q (q (q (q (w 0x3c3a181e10752 0xff420086ab074a 0x1da439a80b3080a 0x397c33943e7852a) (w 0x1d2426283670946 0x2c042758aff141e 0x19fc15081691616 0x1cd42e08cb90eae)) (q (w 0x100420286ab0736 0xf9c39b80b307fa 0xe94491853d0c6e 0xff42e083ab0c6e) (w 0x165467f43eb8166 0x330c26382c51ada 0x3ec63f83c70602 0x6e465c875718ea))) (q (q (w 0x248c29e875507d6 0x18dc1cd83ab0b82 0xff435583e70e6e 0x2cc20283a50802) (w 0x3b407d800887d7 0x32e41f5873b0ac6 0x1da43ab83e70e6e 0x10041fe86ab052a)) (q (w 0x260598405074a 0x1d4a1f3c2cd163d 0x186c3a483e70012 0x1cec2b189d31436) (w 0x2cc1d483ab07d6 0xe9416d82950ed2 0xa543b480b30752 0xa5600787428013)))) (q (q (q (w 0x100420286ab0012 0x2f5a004c0b307fa 0x12b453243eb86ce 0x18b62f984928bb3) (w 0x192e0898ae30229 0x280220ec41d1245 0x1a12326cc170b2e 0x2c3c1c8465581b6)) (q (w 0x2bba1c8c4f310ae 0xbe44038a8f1846 0x7a4122888a8ccf 0xe641ca8333107e) (w 0x13cc001800d0722 0x79449d8ba48d2b 0x1d3435c879d0322 0x1a2c35b863b0c3a))) (q (q (w 0xc0068a9f0876 0x215c5c9400d865e 0x18ec28041e589e6 0x14b40f28a9f001a) (w 0x354c2508695065e 0x43c06d80c50bfa 0x22006c4f30226 0x2542250cb79002a)) (q (w 0x242c481463b80ea 0x1a6e0b589d48d2b 0x1ac66f68e3f116d 0xe641ca826906ed) (w 0x13ba31ec6210c7a 0x2d4c43946c38962 0x1bb61a789308dd3 0x21a2378c2a10e61))))) (q (q (q (q (w 0x1bde44288831916 0x1be625f84b90029 0x1212374c6e910d1 0x9241cc47138982) (w 0xd2c106471584a2 0x24c422480db01ba 0x1c5e15f83011186 0x60441e887d100a)) (q (w 0x1fb407d800f110a 0xf4c03a83ec8e37 0x1ac65485a28e3f 0x7b40f78cc315ee) (w 0x31d40dc83c71852 0x10c4679472981f6 0x15a466b845c8ebf 0x1c642d285cd0b9e))) (q (q (w 0x2dd438287030e96 0x124c0dc81e70862 0xaec2398c2904da 0x19c07d8aef0cce) (w 0x44c4b6845d80d6 0x370238cc16901f6 0x260c5c783c51182 0x30a473c84930362)) (q (w 0x1f4c577816d08e6 0x3c44280fb0e2e 0x1c6c43e883d0302 0xbe40f08323109e) (w 0x11b4439854101b2 0x18438c88830e52 0x1dec089899d004a 0x3ec38b896d02d2)))) (q (q (q (w 0x604427800f110a 0x1c5e42e887d107a 0x3ec38b8bf110b9 0x37b40704717909e) (w 0x37ac0008211157e 0x362c36786ad0d8a 0xbfc1b683690602 0x5a426f471981f6)) (q (w 0x1c2466786b71b16 0x1414480841306a2 0x20f443e8d6d0c86 0x1bb4402819f10d2) (w 0x17d438b87ed0302 0x124c21882c50bf2 0x221407d889f0bf6 0x2bb2282c84f001e))) (q (q (w 0xb1c28285030ada 0x20140cf88690bf2 0x5a4089821117e2 0x60437687170fda) (w 0x213c007888501f6 0x2c743588c688a0b 0x1ada358ca651622 0x15bc2b6871914fa)) (q (w 0xc041b4836d0d62 0x94108850505fe 0x21f40b48be90226 0x67c43480fb107a) (w 0x3c44286ed100a 0x1c5c3f68181109e 0xaac5c7450590ba 0x11dc16d46b18fa6))))))))) (q (q (q (q (q (q (q (q (w 0x114423384ef156a 0x1ac434485ef0886 0x153442e867b02d2 0x201418f884f001e) (w 0x1f4c07380cc8887 0x89c4a140cd863e 0x140c1d684850c06 0x12b418f85f90fa6)) (q (w 0x33432c83450c8a 0x3c2fa8885100a 0x20140cb819d109e 0x372c15340cd8302) (w 0x1b3c34686dd01f2 0xe641ca82690dae 0x10c424c8b688d13 0x5a4084889f0926))) (q (q (w 0x36d406e86890d63 0xd3c16182c105ca 0x20f443e87ed019a 0x213c00788850302) (w 0xd3c3ed40cd8bf6 0x9b41988cea8e2f 0x7b41c98adb0766 0x1a2c16486808e33)) (q (w 0x2172164c3b30dea 0xc579871b8786 0x141441e887d0592 0x17ec0c0884f1a52) (w 0x140c43e8719051a 0x17ec69487170bf2 0x604427800f110a 0x192c37d8acc8e33)))) (q (q (q (w 0x342a325c38f160e 0x6d407a82bb0dfe 0xecc16482cb0dea 0xd2432581ed15b6) (w 0x140c69487170e32 0x158c2b7856d019a 0x22140c0883d10fa 0x141440d884f001e)) (q (w 0x2172066c5fb0bf2 0x9b44c042c9941e 0x7b416483310597 0x1c6a281c18110fa) (w 0x1ce434583490662 0x3c442887d0ae2 0x124a198c0cd109e 0x151c07a82bb1172))) (q (q (w 0xe3c36883b908da 0x2c0432286d3069e 0x1dec4418331082e 0x140c14f82a1051a) (w 0x213c007888510fa 0x21a42fd85f50a0a 0x5a442e4331819a 0xcc619887150c97)) (q (w 0x2602358c5fb0d61 0x1c541cc839504d2 0xb946da84170d62 0x67c402834f0582) (w 0x33443483310fda 0x3c442818110fa 0x1062066c505109e 0xe3c36986d101ea))))) (q (q (q (q (w 0x19643f68503051a 0xd441a4880501da 0x334321892d068a 0x3c442887d0bea) (w 0x336282881b109e 0x21f40f682cb0591 0x3b432c87ed0302 0x206c1a283510692)) (q (w 0x33460988050a0a 0x213c00788850302 0x2e3c1138a088593 0xe62198c31f033a) (w 0x117a164c2c90c96 0x104427784eb085a 0x2c1c38e885d09de 0x19643f6829f0542))) (q (q (w 0xd141a4863f071e 0x3b4282881b10fa 0x6040668c13100a 0xb24427800f110a) (w 0x2adc50f87488833 0x44c078816d1396 0x2adc24180bc88bf 0x120e078816d1396)) (q (w 0x124c1f886751319 0x43c57782bb08e6 0x184033806b0906 0x1dec441846d08be) (w 0x20f40f0829f0542 0x33460985051036 0x2214164828b0302 0x110a22fc84f001e)))) (q (q (q (w 0x4e437b86e9075a 0x117c3f6819f032e 0x2014166839506ce 0x22140c080cd1826) (w 0x141440d884f001e 0xcc209cc4190ac2 0x4e2198c2cd0fa6 0x1d424141398c96)) (q (w 0x13ac27687490a36 0x11b45dc885d156e 0x272c4b584c50c96 0xa2c282881b0fa6) (w 0x334609880501da 0x213c00788850302 0x1dec0b682a11106 0x106616487ed053e))) (q (q (w 0x69c6c085d910d1 0x176409e44438302 0x6040d2825d10d2 0x206c22182270832) (w 0x304c40280ed0a0a 0x3c4428181019a 0x1dec0b68139109e 0x89e16487ed053e)) (q (w 0x1b3c375864b0c79 0xd1469886430c92 0x3c442887d044e 0xa3409c8505109e) (w 0xcc416487ed052e 0x6040668c13100a 0x206c427800f110a 0xce409e40cd8a0a)))))) (q (q (q (q (q (w 0x3343cd4139826a 0x89e2f88c1c819b 0x241425482791abd 0x1fc3b1425d8122) (w 0xcc61ec87f88593 0x359219cc413199d 0xd144df43d9820e 0xee4278850e8833)) (q (w 0x117e162820c8887 0x35fa241c1190265 0x59c08a45038af2 0x146e07284848a0b) (w 0x11322ecc28b0bd1 0x264c402463d8342 0x5a4277464b8eba 0x28401581148ceb))) (q (q (w 0x15ec6bf402b80d2 0x15842b183308143 0x16440538a3e8663 0x1ba604584268d63) (w 0x2e2209dc13b0cc5 0xf4431346f78cf2 0x11e428d46ff80ee 0x22a43fc451b8772)) (q (w 0x1c6607589288e2f 0x280413a8d6110ed 0x261a38dc61d0cc6 0xdbc1e147298972) (w 0x1d9e12383968e73 0x5a41b784f90e72 0x1e8604880ba8f13 0x1ada3d4c24709f1)))) (q (q (q (w 0x1eb658d81e50e2a 0x336a3d9c5751005 0xa142de47b59192 0x195606e86548b7b) (w 0x332a173c42b05cd 0x112212ac33504aa 0x230a19ac9610bea 0x1efe4d180dd004e)) (q (w 0xeca31dc4690c75 0x3c41c43b38052 0x18641e98d4c8f87 0x129c2d48d948f8b) (w 0x69424284230b16 0x11e407389c30a1e 0x1d0c30c83b90bc2 0x14f427b87c51836))) (q (q (w 0xbc418586928b17 0xa1418e430b859a 0x1a4e30c81d50686 0x111c4fa8a3d003d) (w 0x255c31988270a62 0x13dc16684790c26 0x8d411d801d0c32 0x1f44073830a8fa3)) (q (w 0x11e4309833f0676 0xc2e16684f70c32 0x144413080e705e9 0x13dc0ea8241034a) (w 0x39e185801d059a 0x19ac288857b0b79 0xc64309824105d6 0x33c0698693063a))))) (q (q (q (q (w 0x111c185801d059a 0x13dc0738531104e 0x98417a40d38c32 0x7a175c1a50a22) (w 0x2faa18cc93f0c56 0x35430983190c6a 0xbac1208e970d26 0x209c298844701a6)) (q (w 0x5c00e830b01ce 0x5e16684f70c32 0x34e05985c30f95 0x39e28989ab0749) (w 0x14bc0ec83a7034e 0x34c00b84f70a62 0x243a7430b8c32 0x39e07381a70633))) (q (q (w 0x694175847f0a25 0x27d433588e10c26 0x209c02d8693063a 0xb3427b80e703b2) (w 0xc2c30c80d3002e 0x162c5f3875881cf 0x3343a8850f0aee 0x1f1460d83b90bc2)) (q (w 0xc2c2c780e70b4e 0x1f2a00bc01709ee 0x3a402040e78166 0x5e29e801685d7) (w 0x2602185c63113d9 0xa6c4c0433f851a 0x186407e447f8526 0x38c074831881fb)))) (q (q (q (w 0x1f7c61d88588b17 0x170e1df850e8b7b 0xc9231acc55084d 0x19ae18e8313059a) (w 0x171421b84991221 0xe4c331866104d6 0x24b420b8637158a 0x1a4e1a788fd0c3a)) (q (w 0x1ada050c3b90141 0xe5432482690822 0x1d3e57f8b010732 0x11e0248047134d) (w 0x10ce1e684331bd5 0x190c6fd8417121d 0x191424c861d11fa 0x28fc44784370c3a))) (q (q (w 0x181c3188e688fa3 0xbc416880088c63 0x1f2a3ffc2f7034e 0xf0a059c0b316b6) (w 0x313445447cb82fe 0x1f2c3db4823946a 0xd9c3bf83af0f9e 0x940278666875f)) (q (w 0x3ec54d8e0f0606 0x17c460c8676904f 0x2a8c04e482b8c36 0x924321409d99b2) (w 0x2802418c3510726 0x39a419c88f04ea 0x3b438c40e79432 0x1ca623b87288e33))))))) (q (q (q (q (q (q (w 0xc2a100c5510401 0x13c219430b8c0e 0x20ee2a98b088867 0x3b3a43bc16d12d5) (w 0xdb426f488b81b6 0x32ac11584c289bf 0xfbe56583ee8457 0x1d3a261cb230e35)) (q (w 0x18d4711471b9596 0x15440b746358af2 0x140e1db850282df 0x14e23a7c8e11481) (w 0xd443854539856a 0x1d3e30b874e9123 0x2552449c3af11c1 0x934498489b91ea))) (q (q (w 0x286a44ec35303fe 0x1b843938cff0966 0x187c24c86448e4f 0x2342c084269147) (w 0x229e12285008b03 0xbfa455cafb03d9 0x18ea195c32b0652 0x1d7c248463b810e)) (q (w 0x33923afc0fb0d06 0x10b450048af8862 0x366c12048bb885e 0x222245ec60f05a6) (w 0x9540ae48bf86b6 0x231e4e881170266 0x149a464c00f0fd5 0x225246fc26d04ea)))) (q (q (q (w 0x35ac54848958372 0x1a2c34082c5018e 0xb41268a110d72 0x1a062798b531636) (w 0x22d2471c1670ef1 0x91c1e148e98a3e 0x23be0b484f9141e 0x17340cf8dcf1101)) (q (w 0x6e428f88670fd6 0x11cc24987cf1622 0x23c661481b101f6 0x23c4438830b0f61) (w 0x124c0d884c5078a 0x11cc61488b70476 0x9444018aef1502 0x20e4121834d0496))) (q (q (w 0x2a7a125c0fb0f9e 0x92c36b868d01b6 0xd9c41c88790712 0x34d2125c36906da) (w 0x79c26381c30e42 0x30a445b82c70926 0x10ec34686c708e6 0xda41b686d70da6)) (q (w 0x184108824b0732 0x1e2444280250226 0x20e407d88ef021e 0x399a0f3c16910f2) (w 0x36c4018a8102da 0x24c4577430b8f9e 0x1fac3bc88810616 0xa5c122870b0536))))) (q (q (q (q (w 0x92c1cc81e70486 0x44c01280610422 0x1e24477810f110a 0x3ec41c887902d2) (w 0x92e1998c6a83cf 0x8b4112836909f1 0x18bc26d8670845b 0x14ac75881de8617)) (q (w 0x11e022804683bf 0x2f426d841f1b29 0x107e73780b502be 0x2fb430a895d1109) (w 0x20643a184a705a2 0x5c60d88cd17aa 0xf141dc84f70f9e 0x11dc5f644f988ee))) (q (q (w 0x9046ca82d30c66 0x1f3c30c8b330b52 0x14ae28180a109ee 0x21343cc891310b5) (w 0x358c442852b1032 0x1c8625c8c768a57 0x216c27c81a9007a 0x140c3cc8d9508ee)) (q (w 0xf4c42685e10142 0x269227cc52b079e 0x3a12295cc7717d6 0x1f3e17c88070f7e) (w 0x252a466cce91099 0x1e941e7801f0036 0x19442ff86090c56 0x29d433e84ef095a)))) (q (q (q (w 0x1d342058cd90b82 0x8c36286cd0dc6 0x2d2c0d88c690386 0x2a7c1978aa5047a) (w 0x23ac1a28657119a 0x1e2407b87cf048e 0x23fc55182f9100e 0x5a439c836f1522)) (q (w 0x33fc2c4432f8a32 0xd245a5809d0d6e 0x1464197861d147e 0x23ac55182f9100e) (w 0x5a447f824706de 0x33a4422409d8e72 0x235c08a409d813a 0x29d4361432f821e))) (q (q (w 0x1dd426584c707f2 0x1fe41d687ac8bff 0x1c41f888b90f8e 0x94070800714b6) (w 0x15343fe810f0226 0x131c2288b010faa 0x13bc3f884eb085a 0x18ae357869f02d2)) (q (w 0x19dc45e858f0e2d 0x1da40e686c91d46 0x8c30b86ef0706 0x3ec4cf848d0fde) (w 0x10ec132862b01e2 0x2bfc3ea87fd0f46 0x1fc427584c51602 0x5b429c462b82d2)))))) (q (q (q (q (q (w 0x102c3e38d870ec6 0x1ec4303864a8ca3 0x362c3fd83670fde 0x8ac384862b141e) (w 0x11441d8865107f2 0x13bc262842d098e 0x1ff457f8b0109d6 0x153431b81690fe2)) (q (w 0x10b63fa88010faa 0x73c4ef89971aa9 0x734364462b8c2e 0x943b480f1117a) (w 0x27bc34887f90046 0x1bbc31587fb07c6 0x9b413a836d0fde 0x1adc507826506ce))) (q (q (w 0x1fc43fe87a30456 0x8ae15d880102d2 0x2eac07c824f0ff5 0x158455483690226) (w 0xe646988395013e 0x8a41a48dcd0b46 0x2b94448822b064e 0x20040b487a309c2)) (q (w 0x1d2c32b87d50d9a 0x12c43f884af0e12 0x14343da42298ffa 0x1b24751876305a6) (w 0x8c3b481cd0056 0x1fc407c899f04e6 0x3c41c187a30d4a 0xfe427184c50f06)))) (q (q (q (w 0x1fc43fe84af0996 0x200c3f786ef0962 0x2aa2115c7f50aea 0x168c0e08d3113de) (w 0x28c1c482910876 0x9cc03888910102 0x43c01280e1000e 0x138c32b822b0226)) (q (w 0x335c36386a90d32 0x1d2c1fc86a10d4a 0x1fc425784cb0e12 0x1f543c187fd0962) (w 0x15d440187f51002 0x5b426c87f88103 0x1d8c4f7807f08da 0x1adc148826b04ce))) (q (q (w 0xe5414583510692 0x1fc43fe8081072e 0x138c25884af0a9a 0x1f5440087f50996) (w 0x20628c85751006 0x361a051c8270f05 0x5b405f8539010e 0xa643b1807f08da)) (q (w 0x362c1a883990516 0x15d440187fd0146 0x1d7430387b08147 0x1fbc04083830ff6) (w 0x132c38483b10146 0x1fc43fe84c509c6 0x200c25884af0faa 0x20640087f50aea))))) (q (q (q (q (w 0x1fc43fe822907f1 0x15d440184b1095e 0x1fec17384510fea 0xe0c3c1862b09da) (w 0x1fd42e087ef0faa 0x98c212858c8147 0x15bc29681fe8453 0x93e26688328457)) (q (w 0x1c243a588231551 0x1784538853084c7 0x2582139c53d09ee 0x139c4e942998c3a) (w 0xecc1cb8393044e 0x31142d281f104ea 0x1c24370874b0dea 0x158c3f887fd0cca))) (q (q (w 0x1ecc3ce842f0542 0x9d44fc8500844f 0x280c1c985f10c3e 0xa845e0842f1a62) (w 0xb4e2b1893b0f3a 0x2f0432b82270fed 0x1ecc2b1893b0542 0x1adc25787f6844f)) (q (w 0x2f6449d8dff0f3a 0x187414c8d4919a2 0x1fc43fe8227100a 0x89e15087b30ac6) (w 0x2c6214ccd57091d 0x29d2193c6d70df6 0x24ea212c5630cca 0xb4c1a48351064e)))) (q (q (q (w 0x1ff42ca85631636 0x1e0c1508adb0fe2 0x1ecc5e087b3044e 0x26b417f42278542) (w 0xc9e5118be085a7 0xe630680391809 0x350a26cc5f9155d 0x2cd2286c0f101f6)) (q (w 0x1c540ff45399aa2 0x128c25784c30b4b 0x2cbc44784eb1946 0x18740b48a49049e) (w 0x1fc43fe84a3899a 0x201403c880305f2 0x192e44c831c8c57 0x7fa328c0851379))) (q (q (w 0x1fda350c8fd0b42 0x18ae3c187f50c56 0x18ac16a81050d91 0x183c36446c3839e) (w 0x18ac0e785450f8a 0xeec0204717820e 0x1d760b2810f01b2 0x17341b3858f0c95)) (q (w 0x158c3ae80f1072e 0x20040b28e2f0ff2 0x1d8c145825704b2 0x1f463382191b9e) (w 0x1b0c38b87690332 0x73c30c87a3046a 0x1e0c2ba88030a8a 0xf1424a87f4846b)))))))) (q (q (q (q (w 0x18c466d88db098a 0x15147638d6501e2 0x1e8c11a88e1039e 0xec0a142578c56) (w 0xa9422882190ec6 0x158c2e685cb0516 0x169c4008c2b0ff2 0x15d440182570b1e)) (q (w 0x73c2a28ec71aca 0x18ac3d1823511c2 0x169c12b403b80fa 0x3545f642598c56) (w 0x186450b8c2b0ed2 0x15147638d650c62 0x1e8c11a88e1039e 0xb2410c40d58c56))) (q (q (w 0x17340d7828b054a 0x3543fc85630076 0x15140e782570b1e 0x200411a85751006) (w 0x94577403b84b2 0xaec0b48707021e 0x19dc28684c50fee 0x1fc45fc86070c1e)) (q (w 0x150419285a70cae 0x186431587f50f06 0xec3ea82271002 0x8d60b487f681ab) (w 0xacc09c42578e0e 0x361c041807b097e 0x1bbc1d8816d0ed2 0x2bbc38c8e830ec6)))) (q (q (w 0x15d411388010fe2 0x966315803b0faa 0x1da40f782d5056d 0x964011806b0316) (w 0xf3c1e98a5b04ae 0x1e0c19280d5078a 0xec3fa87d50c32 0x11bc5e2867681ab)) (q (w 0x255c4a242578c12 0xf1412b80a10482 0x169c29d8d630686 0x13dc31586190f46) (w 0x96606a87f90fea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(4,80273342496881),(6,2089338281779071533655992570134547),(7,2072663),(10,119860593524869),(11,127008962437301),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(18,17593863946245),(21,2951623180726640427013),(25,277330607474187983474303238160),(28,70126147096801536703266953),(29,1040432131317506100),(35,47832446869511),(38,932354537024651418),(43,8560329651539981819929),(46,1148550411634647175),(50,619044377030223157378940313765),(55,628946384748155926971948343432),(57,8375677594009993519254),(60,139103724535895),(64,5172460141198820740458526567465000),(68,76473265976266161054457892),(76,30225580726324976785965062),(78,38387305941928594718916633),(80,132506655170733),(81,42374030872046407563650325368212357152),(82,69825297080375),(83,1819524075560099884),(84,8707894634869595381927),(85,17614340000019892293831591029203386408),(89,15503483006),(92,1022417730861678724),(100,572010484829118496),(102,17047003262),(104,436871705521192977),(105,1876131),(106,8523251546600407605300),(115,127558852305022),(119,120960373399685),(126,1040435979809603719),(128,76473265976266161055375413),(133,8892393620597372223599),(142,7674638260566366494760),(144,3468379712220525805572),(149,1040432681274720431),(156,76170444013856571874508940),(157,110621398517234025747955790),(159,9408965512754617770174),(160,1004423675800354956),(161,7674638251220450508936),(162,1004423673317326988),(166,8191286718314249896081),(176,314468810091802611547632033836),(183,98964436107371),(184,53330340872217),(185,1135039063399309484),(186,218259904036963),(187,224307217989731),(191,10939768893),(194,463926289976598566),(200,10773132750418941878276),(201,10773348923201055662084),(202,722987208006830026910370938884),(205,131949919002691),(212,810742502202318980),(213,1026915284316102788),(214,1026919682362613892),(215,1026919682631049348),(221,463926292795170823),(223,463918594066161671),(224,10846928735012546469894),(225,10847144907794660253702),(226,10847144912193109417993),(228,16980050101),(237,609138438975003871658447847592),(238,4169202873980745326600),(239,591805464962388550286618984615),(242,56631627210784),(243,9297717512835560824857),(245,108099036849946628),(250,14905478176593353826336),(253,100617462030469),(254,4612194981816908029993),(255,69827377856572),(256,37480722248663321169739820),(257,7181492262),(261,982950687764386498554651525143),(262,2150098843603716459575852614696964),(263,17181941941),(264,391843405828792327),(265,508963386433019940),(272,572019281995980887),(273,9408695262688422813719),(275,810710062112079913),(276,138554371768461),(277,572025878931587117),(278,2435235960346393124886),(279,1806001728584532012),(282,98959536431129),(283,572019281995743291),(284,12349366324),(286,8523726907),(287,59380405968901),(288,102266259734690),(293,15053110685878018891839),(295,572025878663061551),(298,105016045478050),(299,77078097870489597529219142),(300,8892371079507813498932),(301,69822142816288),(302,628930970390485958746379976839),(305,171520924331139095627282652605510150799404),(311,30239925592079),(313,9076870067985374904361),(318,594274089346039146732810502280),(323,571987392802971689),(330,657599221734539351),(332,4169450601101000327247),(334,563012082606710829),(348,8560320682276428357652),(349,51682885181459),(357,38085074311363111413973031),(361,391851654649405462),(364,56629077106735),(365,115461875736669),(371,56630687965263),(373,7231938918596048126085),(374,140204713058533),(386,51683154124822),(388,21104030009139818081447655068085469228),(389,1153061708849963198),(390,70126220757660545743331415),(392,631424986976139899957829845014),(393,855785096552431766),(396,131951194325124),(397,101167217877125),(403,609138741132487128346504085672),(405,33539064520726),(406,69827377856565),(407,123615875086324776118198292),(408,54407897620814292639916084),(410,563012079385419817),(412,32040076413534073967386690),(414,65965089389670053909351535265074847765),(415,311992928758686608703602655273),(416,563017031214342189),(426,2150187974379776882291625731211270),(428,74356280566225577106915463),(429,139100905914530),(434,138554573168781),(441,69826370822199),(444,105015642783906),(445,1148553160883421371),(446,32989308690452),(451,262474118076930293647676858374),(456,463926290983280672),(461,80273342496835),(466,887298196832829572),(467,896305396087570564),(468,950348591616016516),(469,124804368744580),(471,1564835),(472,2089179),(473,178125984538633),(479,125908712800453),(481,53330475188249),(485,1468220762757849094),(486,1468229558850871302),(490,126457663250566),(492,9408695262138332397703),(496,68722496970784),(497,463922444504342535),(498,2576175536713622981926657091674158),(499,9408965501757622247605),(501,9445881521099732934719),(503,1783494178089844768),(504,596756317612999654482924273689),(505,8412530502476195242009),(508,15053020595190753755202),(510,923326993851793540),(512,932334193106534532),(513,279807395833728110513388732462),(514,986377388634980484),(515,62126568210473),(516,119860593524899),(524,103911432462368),(526,76171182117838041390915780),(527,42374254003334727237896956154400014460),(528,1139542662959562940),(530,1010196855158174859230102298690),(534,5172460145128383065534930291589145),(537,3763487110844574400551),(538,38387453479846891496267846),(540,53327991848968),(541,1842030525603495980),(542,563012082741321796),(545,129757943210083),(548,562979093835259945),(550,125909249368228),(558,11510719344381012528741759888323730130937057509385),(559,2150098842696874520912291057254404),(570,1751949738842415122),(575,38085332759437676372213809),(577,846779545021481100),(579,130304812490844),(580,274745968568901670),(590,1010196854899879905402200621122),(591,1801492083522560018),(592,8855419053362740609158),(593,314474552821496187609552437273),(596,628930970427447006386103394440),(602,9408979020803647176866),(605,3800484196624749502471),(609,314474552378742799696000467005),(618,262472306053458114634320543810),(619,262473513614020486333089488900),(620,463909248217538601),(623,30239724142614),(634,5839020087),(636,76171219011327288522637436),(638,37782953708079925550268453),(639,132505782591621),(641,132506655170765),(642,436862909092601864),(653,15369732243),(660,67),(661,4645216556329466203025750191521926),(662,55531914371117),(665,1071984270166769830),(667,120960373596308),(668,19949194701220370821849094),(679,454917441454284817),(684,563017031214809165),(685,67627347927078),(686,508967237811183693),(687,20771337609745775615891122542405337132),(696,13429734148748914294828),(697,37783470270965980770877486),(698,16980017204),(704,8892321549808993599661),(707,69827176546359),(708,563017030879158349),(709,131953543258246),(710,1135037413527748780),(720,32947139726638968994381890),(721,13503584177088541343790),(722,572025876179689504),(724,1108018014988288207),(725,38387490341792246518718486),(728,69826370789398),(731,563012083211083817),(733,67294743390343628106073905321132367893),(734,1080956276928413776),(735,1144045712428294318),(737,8707908163813708087502),(739,4612194980714175078420),(748,8892402629997261094961),(752,15504023716),(753,144296838723706290810587421937615168020501),(755,314467601055266492132563820548),(757,88859811120687052333850660),(758,3579060193706555678737),(767,1010196855158174857030407831584),(787,1031438677166071944),(789,1144041311227510836),(790,67625804152854),(794,596756318056230483889422237864),(796,563009333827764284),(797,112710680453255),(798,125909249368197),(803,4612235513113438953532),(806,572025879736737840),(807,12027772588649064611918),(808,8892267487368991350926),(810,14499438108649850052614),(812,846777347407683732),(818,68726725288027),(819,26296424220595049344319492),(821,9076653868810889379990),(825,1153061708313116862),(826,53332488618009),(832,1182079708640177267210661022146486275846348806),(833,391858252256043033),(834,1769950938648330244),(835,1787965337157812228),(836,1248986025297982615599645584302426789517606916),(837,1751958533056086060),(838,1823994134176776196),(839,3318039),(840,1842008532686258180),(841,4686036000755170132021),(842,4612140932571314167849),(844,3252489),(845,53330340814865),(846,3318025),(847,3350793),(848,314474552821491685659997913148),(849,69825095983126),(850,3350799),(852,3252501),(853,119860593524822),(854,3318037),(855,3350805),(856,122106193817084351814098988),(857,1148557009375109293),(858,15089733919008555704326),(859,262470492037476332793191841836),(861,3219749),(862,3252517),(864,3350821),(867,3252519),(868,1148518522240155798),(870,3350823),(871,1769972931565568044),(872,14646976032994075500562),(873,1783483730447679532),(874,990388907281733631615105925138),(875,1819512527466643500),(876,9408695262688423854230),(879,1031424932129874068),(880,14352044320389790793794),(881,14499618272979467206722),(882,14794766178158820032578),(883,549493036112404539),(884,8707854109071898083461),(886,68723168157732),(887,1499283),(888,563012079989465129),(889,32040076413534074168787010),(891,140204713058509),(892,14832746629),(893,3318085),(895,1031438677770051719),(897,3252551),(898,3318087),(899,391835709717291015),(900,14942340130748496445506),(901,32988368936977),(902,14610298737421724516418),(903,1837518131762454546),(904,1148557009375518910),(905,139102315380884),(906,7315234848),(909,309512818435974972918718758944),(910,3318097),(911,8560329696077518348423),(912,125908779942036),(913,92368641335345),(914,828762948495523990),(915,172884213875445636268416117091897860112430),(916,16779034843),(917,3318109),(919,14832074838),(920,68723637919792),(921,824258248953725061),(922,80273342496875),(923,756685010740740136),(924,572010483016982553),(925,1026900988382969956),(929,1134987379439861884),(932,1143994578694602878),(935,77380661380303427321823394),(936,80273342496854),(937,819735405523927094),(938,1035908187637710950),(939,80273342496792),(940,80273342496864),(943,2150187984959132326649424527958022),(947,34088954470432),(948,810728206269186100),(958,15053034108739421585474),(970,17614238573116594006839822205619388460),(974,68726255394893),(976,7674638256168252833927),(980,2150098844812863689663359781904406),(981,486444288650321940),(983,981899629007347752),(984,9408974522152426127550),(986,631424986791600399434116333730),(988,144295842390971137499199861702962712723460),(990,454893802491289620),(991,247727118711201797),(992,76473782494107423305220258),(993,8322211907),(994,1044962122311065735),(995,563003284902903825),(996,77077913330979720920457388),(997,734155465248194585),(998,108097937136992260),(1000,314474553042897657137050665020),(1005,3726584609449915523078),(1011,9408974516655337750718),(1017,2150098844208105591415719610859524),(1023,69217939977471082215030897),(1027,1491011),(1028,2150098844208105591415721020260358),(1034,14610298722576773791788),(1039,68915560935102388437680265),(1041,110621361578704934185582662),(1043,391847256132943897),(1045,77078097798420454123036742),(1046,30830818381368988665061396),(1047,1040360653732487192),(1048,68727664525357),(1051,178128199131140),(1053,33854018585804027250196524),(1055,2048766033420227578026672261546020),(1060,56630687752199),(1067,56631426015279),(1073,279256165937225769),(1078,508950742452011053),(1083,8191178622027722571921),(1085,53330475032593),(1087,3006759),(1091,463924093772251215),(1092,139105000063164),(1093,29139474259987),(1094,9076653868811761819798),(1095,69827377741886),(1096,68722496839697),(1097,140200551833772),(1098,463909248217456662),(1099,122105418761066291059302436),(1101,633901471333153050184327495877),(1102,572025875844210733),(1103,51682885394454),(1104,34088551882774),(1105,68725852823612),(1106,9113538349759926034565),(1107,486444291670286381),(1108,60480052568134),(1109,2029367053930694230052),(1110,14905446626656480796713),(1111,69827377619015),(1112,1148519072331612310),(1113,423386197419933718),(1114,572017632124526614),(1115,51682885427219),(1116,574467049602587974962543591449),(1117,69827377635407),(1119,1139548160517324962),(1120,1112492474403037332),(1121,30240126828564),(1122,626473224678613065226743316512),(1123,67101913865685122807873676),(1124,92367298945064),(1125,103366442524819),(1127,55528894382125),(1128,62126567981073),(1129,218258158952452),(1130,77380587498732848208527522),(1132,238713322386694149),(1134,563012082607030308),(1135,56629546967087),(1136,1148522920622260386),(1137,9297807599672186118169),(1138,8449599681043237249172),(1139,9335043388883439091857),(1140,38387195225429858958237718),(1141,69825498669118),(1142,569516195697485668369336287366),(1149,32989040254996),(1150,69827377725500),(1151,69822679744544),(1152,68726725271643),(1153,454896551270432809),(1155,127558718603428),(1158,572010484829143110),(1159,13540387581146570522690),(1160,2271904730338006202848682145497134),(1161,70126220505421030774726681),(1162,90712930852902),(1164,1842030525804879918),(1165,238717171281231877),(1166,34088551882790),(1167,92365486620705),(1168,32039854985043497856811012),(1169,76171182117838041390874820),(1171,454892702644117542),(1173,885524789128048197636),(1174,68727664902197),(1175,563012082606932016),(1176,32989040255012),(1177,1148540515157377110),(1179,67627213692964),(1180,828762948898160788),(1181,62129655382057),(1187,454892702778163205),(1188,2150098843603716468584700197396484),(1190,8855464076159572877366),(1191,120958896832659),(1192,7674566190327542120583),(1193,563003283896442905),(1195,1148555905367113890),(1196,68723033899040),(1197,563003283292422169),(1198,4685909891719534927897),(1199,30240126844950),(1200,68727664943149),(1202,563012079385387040),(1203,391843407506776071),(1204,508960090515308561),(1206,436871705521209361),(1207,38387896282777701094899756),(1209,563017029805252677),(1210,846777897297813668),(1211,16912310364),(1212,14905541226988136898592),(1213,70126147164369276082561146),(1214,56628540219439),(1215,9408965512754617892927),(1216,38085074311363111413989420),(1217,103915996954786),(1218,9408947493954839863391),(1223,828761849185280148),(1224,53332622835737),(1226,69825297104947),(1228,9408965512754617868478),(1229,1148553160883396798),(1230,247720521641435143),(1231,15089828501747556081668),(1237,1044961022799282309),(1239,29140078297108),(1240,62126433706001),(1241,563000534983155732),(1242,572010485164728400),(1243,572010484829044787),(1244,572010485164728352),(1245,609122116668293273752850309140),(1247,62126433837088),(1248,1144006670839177256),(1249,1126035161940942995),(1250,1153061709319823522),(1252,68726724976693),(1254,2150158270771006118243477641109550),(1255,990912327162527892),(1261,454888304127713285),(1262,59380406312996),(1264,60480052420678),(1265,495452589698629654),(1266,1148531716178313370),(1267,7674638264415596716168),(1269,8117414164280642797713),(1271,60480052568102),(1272,8892262985418631422092),(1273,55617266090229096805867612),(1275,314470321470415540720478142508),(1277,1139548152262303761),(1278,495452588557656105),(1279,7748515297857360601148),(1280,69827377872990),(1281,563017031214735420),(1282,463893304023654407),(1283,8781474434586324025489),(1285,1126003273486450751),(1287,53330475089945),(1288,88255311515560969450618884),(1290,572025879736934494),(1293,69827377856604),(1295,936845490254913671),(1296,8449437547608159715461),(1298,9076626847213997645974),(1300,55617339782623201728381015),(1301,572019282331623472),(1303,131951059410985),(1305,38085258972461381534007340),(1306,56631627399206),(1307,262470492332655769768214151186),(1308,1071978770998018193),(1309,9298239956233342033961),(1311,69827377872958),(1313,77380661402821421431185430),(1314,1153061707239252143),(1316,69827377455136),(1317,68723436593188),(1318,508963389520404559),(1320,508929300297359377),(1323,4612194978515151822873),(1324,4612194980714644938793),(1325,47833453633555),(1326,572024229798355023),(1327,846777897163571333),(1328,68723436609568),(1330,563009333827960868),(1331,508960090381459488),(1332,2150190453584585897409895756611588),(1334,131407545245744),(1337,14647012062339038109700),(1338,123314603042287727034376258),(1339,8275537589216073184804686313168962),(1342,463926293466570784),(1344,1148517422460141730),(1345,1148557009375428796),(1346,7584178217),(1348,25994340335139282386731012),(1351,47832917008403),(1352,34088551653395),(1355,1040432681274671254),(1356,77380661294717437517365296),(1357,391851654649405465),(1359,37480611392548597437677612),(1361,69822679752751),(1362,33539064520742),(1363,37480611536681379444654146),(1364,2271899778577775274351287710793772),(1365,16107003945),(1367,463924642386993193),(1368,9408924944619749523601),(1371,936845490254913669),(1375,391843405828882440),(1376,563012082607079492),(1377,138553766846531),(1379,572025879736918076),(1380,441397847553171511),(1381,8389484636),(1383,69822209974304),(1384,68725651243067),(1386,69827176046639),(1387,81915763957768),(1388,846776247023599764),(1389,454889953395154949),(1391,9408947493957323702462),(1392,486444287844851717),(1394,277330608654923736974124138512),(1397,123615875104352918053109764),(1399,2435204416456364179460),(1401,262462330902642123870004674578),(1402,311992928758668593755471593516),(1404,391835709247488007),(1406,2576128491365168170659189658861612),(1407,68725651120160),(1408,8389361723),(1409,1026940575633997924),(1410,101553901355202208690978892),(1411,1819512527466668073),(1413,572010485164728345),(1416,59380540940324),(1417,463924644199129120),(1421,59380540940356),(1422,55531578957860),(1424,2213857015963320467462),(1425,8523702366),(1427,8523595835),(1429,8892375587506359509128),(1431,572024229395554336),(1432,2804215865172004241414),(1434,2435204417556077133828),(1435,108312969494662),(1436,1040432131183337622),(1437,22542538678277),(1439,454896551404675113),(1440,277331515939669825596911108140),(1445,572024229395554366),(1446,8892357561009866678372),(1447,68727060545581),(1449,56631627382820),(1451,563017029805285453),(1452,252569087675446006927650267140),(1454,1085481319381696648),(1455,572025878663061559),(1456,311992929976338370547801489474),(1461,131398552559654),(1462,122408425186410819356295234),(1463,119688342092277903713206338),(1464,9076883579334148350118),(1465,906210194089666827543604756526),(1469,486444291670548557),(1473,2576175536713659888926703575646268),(1475,8117490733720645304465),(1479,828761849185288354),(1480,8412548563055132721192),(1482,7674566190327676338309),(1485,56628540227631),(1487,144296838723706290810476723457673614475268),(1489,1148555359906676919),(1492,77077913394053208803508400),(1494,32988368994321),(1496,130300517253180),(1497,20605326109424016879879445022568448066),(1498,9408947495606859612358),(1499,4686036006804967399511),(1501,14905536726690467266606),(1503,126458804101254),(1504,563012083211083824),(1508,563012082606833724),(1509,563012082606833717),(1510,508966138030718993),(1511,508960090381033489),(1512,1044942874816946247),(1513,7674638263316085088392),(1514,120960977502356),(1516,572025879736918108),(1517,14905541230839514701856),(1518,824251100920053800),(1519,815243901531111464),(1520,609136019573626447386241253544),(1521,8523251547150365376678),(1522,1031425481885761669),(1523,572025879535558743),(1524,563003285842878496),(1525,8117513257767505510534),(1528,53327991848980),(1529,9076870068535266394247),(1531,9445881505701805949078),(1533,9408979020801432281250),(1534,1148545463832297679),(1536,69825498636355),(1538,70126147096801536703266948),(1540,1044925280349356118),(1541,129757943210148),(1542,1148557009711145135),(1543,9445881521099733852350),(1544,8523538499),(1545,68723033915428),(1547,62128782958640),(1549,1044961022799421573),(1551,572025879736934455),(1553,391847256133115929),(1554,62126567923729),(1555,508960090515251217),(1556,47832447107091),(1558,69823015346224),(1559,1153061706366836926),(1561,69822679760918),(1562,69822679785494),(1563,572004985123282969),(1567,8892253978219376681096),(1571,9408924972660920205478),(1572,2576128490155799620174094440783916),(1577,262474118076966323544475885574),(1578,98967322140813),(1579,88859848212345678522023942),(1582,119860593524760),(1588,252559716987521837668862312452),(1590,563000534513369133),(1591,391858251249369095),(1595,125908847050900),(1596,65894242622850078675615876),(1599,423386197419933721),(1600,9445881516149313994914),(1603,138003474841748),(1605,563012082606768164),(1606,1567320846287716433),(1609,981897982155816976),(1611,2292162378722577750530310229311524),(1612,69826371084375),(1615,2576128491667288936085707345477676),(1616,124809335308436),(1617,53332622811168),(1622,1148543264271990884),(1623,8892402627796626940069),(1625,19948751844240868136501252),(1626,2028404386586195586886435954900998),(1627,262460819745340580137078677510),(1628,119860593524832),(1629,262474421489161483201370275844),(1631,423386197420032007),(1633,495452587550883862),(1634,572013781216305199),(1635,454892702778335252),(1636,1012666085185398941849200246788),(1639,32040076413534073967444034),(1640,572024230469533775),(1643,119687567288493311217205314),(1644,13503521126143398363185),(1645,77078245444448234050519202),(1646,572025879736934462),(1647,906210194052786850746367066150),(1648,441403896880578610),(1651,572025878663061566),(1652,572010484828921881),(1654,1148550411634647206),(1656,572025877991931983),(1657,32040297760945562395926534),(1658,1112492474403037317),(1660,463901001410486280),(1661,1085497267938148548),(1663,309519165997544756919495245870),(1664,463901001746030614),(1665,3800421122591875735577),(1671,508967237542346769),(1672,9445881521099197178046),(1673,1153060609606402210),(1675,1148557009375518903),(1677,68727664844845),(1678,3210048751038498021398),(1681,549493036447842323),(1683,995365343147515929),(1684,391858250309730311),(1687,76169005104756330836492342),(1688,68726724984891),(1691,4095641094161963606038),(1692,10773132750418941878293),(1693,119688342114800850189107244),(1696,55617340021349719261298740),(1698,55617340012335922936791142),(1700,8389492795),(1704,26391030702085),(1705,7181320242),(1706,1148550411634393254),(1709,490917101146767368),(1710,572019281391763503),(1713,1148550411634647238),(1714,9408695262138332397718),(1715,1139543212245418148),(1718,68726725247027),(1720,77078319244922132490059878),(1726,495452588557590569),(1727,1085497268072390852),(1728,990895282853126277),(1729,98530332310453589293457414),(1731,981897982156111924),(1732,855785096552456327),(1733,1819512527802261548),(1735,981897982156128310),(1738,1135026966690889852),(1740,391858251249393671),(1742,1085493417432424617),(1744,633902378359595188227398795426),(1746,140200551743650),(1749,7231862348606625349765),(1750,68726725247029),(1751,67623992074276),(1752,2028404387190916764624879892971526),(1753,1819512527668027438),(1754,563000534983155748),(1755,72544367756494956485935254),(1762,563012082606833700),(1764,6494042131851214160008),(1765,144128933447737351),(1766,1085469776657326242),(1768,95669055668379),(1771,14315123785353289572356),(1772,1031427681043259561),(1773,88859848225856477404135430),(1775,4685981953712290521136),(1776,99515802632216),(1777,140202699489376),(1780,62126098341920),(1782,10847144930335655264275),(1784,100615448461408),(1786,572024230469156911),(1788,14905541237437054664757),(1790,69827176136751),(1795,9298240002965606924421),(1796,5111761501465224958596606862622853),(1798,74357830281905344559308966),(1799,391843406298685460),(1802,572024230469533743),(1805,463924093772226582),(1806,508963389318815791),(1807,62129655373872),(1808,1148555360443424943),(1809,132506520756388),(1811,69826572550191),(1816,1112516666678870180),(1818,463924642386616327),(1819,1135007721545826428),(1820,132506654990502),(1822,1044949475913162761),(1824,17614360195764928077432756408097587204),(1825,62128917037073),(1827,88255274419400942389723140),(1828,62129655521297),(1831,596757225156310956348273868950),(1834,1148540514217672758),(1836,97309530816520),(1852,8892267488468502978696),(1854,62127776047141),(1855,436900846203306001),(1857,22541666254865),(1858,262463237855265752722788368388),(1862,9408843893572164190248),(1865,124809335333012),(1870,9445818460806728515759),(1872,8560226112736332939399),(1873,1130507972356915350),(1874,38387564236863727164506116),(1875,1148544912465641617),(1877,311994441502579288907440308268),(1878,999919526551486614),(1879,238718270792957957),(1880,8560226107788530868359),(1881,22541666271249),(1887,1022421581367271574),(1889,124809201172684),(1899,262473816140686350512724017158),(1903,14905541226988136923168),(1909,127005875118215),(1919,436883251869720593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2736124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee41398a6d0a1d 0x96440082a10a7a 0x13dc01d87d50c32 0x18ac1c180d50ff2) (w 0x35606285fc8077 0x96626883e51705 0x1fc417c84a30f05 0x15d440187f50ffa)) (q (w 0x36da159c7f704e7 0x19fc3b1867302da 0xade3fb85c108b6 0x175c4f785c30ff1) (w 0x19c42c785d30b5a 0x3afc0d8860b1746 0x784192866b1a82 0xec415b8801085a))) (q (q (w 0x15d440186170cea 0x20141c1803b0ff6 0x2dac5d142c98fee 0x6c463b860b0ff2) (w 0xc9433580d91a82 0x185c3f881e1065e 0x1fd41c187fb02d2 0xacc402803b0f06)) (q (w 0x7dc19885ca85ab 0x182c751858f1a82 0x170433f86710ce6 0xfe416a87d50102) (w 0xb2425684b109c2 0x200c30b87f10ffa 0x131c26583830aea 0xacc40287830fea)))) (q (q (q (w 0x138404042c98fee 0xb5417383f88103 0x12bc15b88010146 0x328c27584ed095a) (w 0xbe43f887fd0592 0x1fec2ba880302d2 0x1fdc3c187f50706 0xade15988050076)) (q (w 0x1c240f28bbb13dd 0x18d417381b10ff2 0x200405181e10cd6 0x185c17c87f10ffa) (w 0x328c40287f50706 0x114427584af095a 0x1fec2ba880309da 0x1da2051c3b50076))) (q (q (w 0x1d8c011816d0c76 0x28c2ff845b0d22 0xf8c2768d870dde 0x131426e84db0576) (w 0x5a43f887fd056e 0x1fd43fd85751006 0x201401d87f70f06 0xc9419340a38566)) (q (w 0x19cc703860b056f 0x3426287f90ce2 0x1abc07084730576 0x17042ff8e1b0cfe) (w 0x9430b87f10ffa 0x200c0b4810f01b2 0x1fdc01d87fb0aea 0xfc400687f88593))))) (q (q (q (q (w 0xec42398a5b09fe 0x1fec087802501c2 0x38638d84ee801b 0x1d8c04b816d1729) (w 0x1b8420587c71b0e 0x341d886a709fe 0x2fa43f887fd0996 0x200c0b4811300c2)) (q (w 0xf8c577400d8aea 0xb24400800d0576 0x414012810f0ed2 0x1fd405180f1020e) (w 0xec3fd87f10706 0x1e0c0b482b3100a 0x9ac29340a38fee 0xace46f839704ce))) (q (q (w 0x361a16ac0251975 0x137433f83ed08ce 0x22c45d1866f040a 0x184430486030706) (w 0x1f41dd857508ee 0x28c23c81cd0ed2 0x8163fb8273100a 0x124418884cd1009)) (q (w 0x182430180f1061e 0x1fdc05187f508de 0x27bc1e2858f040a 0x1da431e87f9146a) (w 0xec3fd81b1039a 0x81605184790c1a 0x1244164800d1001 0x1da425188050706)))) (q (q (q (w 0x1ff407881070f06 0x11bc01d82f90fe2 0x15d440187f508f2 0x2012006c7f70146) (w 0x184400682730d92 0x3610287f70146 0x3c413983251a81 0x1fd423786110922)) (q (w 0x8163fb800d0146 0x20141c182b71745 0xec10284c5099a 0x1fd430886090c06) (w 0x3600687f70146 0xee2588b5709d1 0x28e236807f0c4d 0xfc2102c36d0d15))) (q (q (w 0x200445b8a5b08da 0x1c1c3b1845d15de 0x17b40878113004a 0x1fc43fe816901f6) (w 0x1e0c00687ef0fea 0x35543fd42738faa 0x296c0d881b9078a 0x43c0128aef1852)) (q (w 0x5a44ce87f501f6 0x1fe411388010f06 0x1fdc3f8880504e6 0x89e00687d50fde) (w 0x1fbc139cb5f0fe9 0x200c3fb8227001a 0x9cc40142278aea 0x343f787f70aea)))))) (q (q (q (q (q (w 0xade24585fc84e7 0x3ec24a842b1321 0x343f784cb0f06 0x5a401242c98fee) (w 0x11c401d83f90d22 0x1254248804f0be6 0x1fc43fe88b3116e 0x1fdc3c180fb0592)) (q (w 0x15d4401800d0fde 0x172c2b985fc8623 0x296c28f851d04da 0x11cc6f68c29058e) (w 0x94365804715de 0x1c244138113021e 0x1ff425884e309c2 0xb2411381e10fe2))) (q (q (w 0x343f7878301f6 0xc4426385751006 0x19d43c142c98fee 0x1c2193c2c90fee) (w 0x44c012869f008e 0x2f3c19384e514ea 0x1ff418884c70592 0x3ec11381e10fe2)) (q (w 0x343f787f70f06 0x89c0f0842c8593 0x1e0c1648273100a 0xc462ba88030fee) (w 0x22da11ac2350f05 0x940238aef0102 0xc4411a8113021e 0x1fc43c180fb0592)))) (q (q (q (w 0x89c0f0800d0fde 0x1fd43fb8273100a 0x20607d85aa801b 0x76a0d9c1b31155) (w 0x18542d384f70a76 0x89e209897283b7 0x2bba11ac0f3173d 0xbc49042739676)) (q (w 0x1c6798a5a8593 0x21c429d85328623 0xf140d881b90b1e 0x3ec4ae8c7f116a) (w 0x196c21d824a864f 0xdb440a424b8666 0x1af435680df151e 0xcc601681930d7e))) (q (q (w 0x21a21a1ccbf0241 0x35a1f2c80f16be 0x90439d8477066e 0x25c04a80911606) (w 0x90206bc7bb02ae 0x2c0c39483378676 0x1eec04b8153012a 0x1cea0a9c087010a)) (q (w 0x2c0a19dc6ef020e 0x33a43c743f189ba 0x117619d880f085b 0x54c0ae8cad10d2) (w 0x214041813101ae 0x210c043812502da 0x2d7c43340d790a2 0x21442168842824b))))) (q (q (q (q (w 0xd141e188508263 0x35e06b83670f1e 0x203a057c0af089d 0xcec1f2415396be) (w 0x2c0c428815913ca 0x130425c812710ce 0xa24058844e87cb 0x214467488690b72)) (q (w 0x16c02c878f101e 0x1cec00d81490676 0x5b404a83e5129e 0x46c043808301ae) (w 0x15602a80ae80b3 0x15402f843f0179 0x57c140828504f6 0x1cec08d801b00b2))) (q (q (w 0x5b41f2894f026e 0x25406b8083010e 0x117412e40559086 0x210c041816d04f6) (w 0x273a02cc85110d2 0x14c144405f8972 0x53c0a5825d015a 0x281c0a940af812a)) (q (w 0x2f2056c0ad00a6 0x130443380ad00b2 0x210c04a80af026e 0x112c4288cad10d2) (w 0x35c02f8b030882 0x16602a808702da 0x253c40784c10249 0x214402c873b0dde)))) (q (q (q (w 0x210c02a8cad10d2 0x35c041808702da 0x369426e815c80ab 0x1eec1bc815280b3) (w 0x55c19d8152815b 0x1644348843015a 0x4dc260886710a2 0x1eec02a82410232)) (q (w 0x2c0c04b8083010a 0x21c0b680d700be 0x21a461a880e80ab 0x55c65680f10676) (w 0x48c043816d02ba 0x1cec04880ed001a 0x156041805501ca 0x203c6d2813110d1))) (q (q (w 0x2143dd805506f2 0x1661d88b0280ab 0x219c47e8869097e 0x4d41a2835b095a) (w 0x25c04a80e50266 0x45c02a816d0f76 0x106c2208b02815b 0x4d412a84a50176)) (q (w 0x56407287bb0266 0x45c02a816d015a 0x18421c8850815b 0x5543c788c7016a) (w 0x1eec05680f102a2 0xfc2056c05502da 0x25c02c40af894a 0x12fc0b680af02ba))))))) (q (q (q (q (q (q (w 0xd141e1405990d2 0x2bc1b78058815f 0x1e3c407813510a2 0x1540b68105019e) (w 0x2c0a02cc0ad022e 0x25c0ad84a5097e 0x2be0b6811702ae 0x16405780e50269)) (q (w 0x2b408b805502da 0x164072813280b3 0x15602a816d022e 0xc6202cc2c708bd) (w 0x9da056c0eb01ca 0x9bc2ce81bd12fa 0x1efc53940af86ea 0x35e1a58ad08163))) (q (q (w 0x2284180826d1c81 0x297435b4117857e 0x7ec00640af815e 0x46e00788808233) (w 0x48e1fc8cd71cfd 0xc4a092c2c31a45 0x2802098c05300a2 0xb9209ac4cf0b3e)) (q (w 0xd4c0ff8137849a 0x52e2568c768293 0x21120a7cca3154d 0x3c4204151801e) (w 0x556007884282a7 0x2c445a984150765 0x56e258830882af 0x57e12d8db312f1)))) (q (q (q (w 0x36c65a41fb8d1a 0x136c756425d85c2 0x9de2fa892c84df 0x9ee6c0894f0011) (w 0x36b2142cb6d17b5 0xd4421d4309895a 0x9de13b82e08677 0x321f2c32f0bfd)) (q (w 0x260c09e43f187e6 0x10561a788fa87e7 0x2aa182c4c70609 0xb434640ab84ce) (w 0xb844678d8b01fe 0x24741808c2905be 0x3fe15f82f9100e 0x3aaa20dc0ed0019))) (q (q (w 0xc0a216c36f06da 0xbe440382ff00b2 0x10fe1a7886280b3 0x24b2220c3cf1d4d) (w 0x109449d444b926e 0xe140ae44258ac6 0x214540445d812a 0x31e2099c45d0266)) (q (w 0x6c250445f802a 0x12862b389dc8917 0x1352245c01f0915 0x260c00644a38c46) (w 0x117e00d845e8a1b 0x191a293c59719fd 0x29cc450453b8962 0x6c462345679892))))) (q (q (q (q (w 0x23ec19e86d28aeb 0xafc17c88070892 0x8161b48204867b 0x322cfc28b0239) (w 0x137474642db85b6 0x16e652f800c8b57 0x2f620a6c4dd0299 0x169405345c3999e)) (q (w 0x108c23c85368b4b 0x1c7c287873717be 0x13dc1dc8c1b1246 0xb46e245d78a7a) (w 0x1a1c11f81151662 0x158c332870d0622 0xd3c6d7892c847f 0x60400683118ac2))) (q (q (w 0xee42f085d70a1e 0x8fc3f0853d09ee 0x115c22d84530ec2 0x18dc3f287d902d2) (w 0x8fe28c84510b82 0xf6c1eb810b1151 0x13b43ef410b878a 0x98c454842f086e)) (q (w 0x98e32b87e50fb2 0x32ec35b86210249 0x2d4c0c78263078e 0x158c2b7856d0722) (w 0x1f643f184f31636 0x98e1a787e10fca 0x1a43b087af0239 0x25421ebc7d90d0e)))) (q (q (q (w 0x27c3b0808702da 0xf5c66b84ed08a2 0x102c3f287d90516 0x18407a804307fe) (w 0x4541a781690732 0x2f9a04fc737021e 0xb4400643d782b6 0xf6e25784ea85a3)) (q (w 0xc2a076c0ed07e5 0x2b542e743f38706 0x377c1cb43ff8b32 0x175e0078878885f) (w 0xe6449682451b5d 0x32313c34d0e2a 0x68c006435d86ba 0x65e0cb800c8347))) (q (q (w 0x32177c2ef0019 0xc6c00642f385e6 0xbc6178800c8637 0x3217ac2f50019) (w 0x3a400642f785ee 0x38e071800c81d3 0x320cec19d0019 0xb34006431f863e)) (q (w 0xb3e167800c859b 0x321abc3570019 0x694006419f833e 0x69e0d3800c834b) (w 0xc82192c2d70649 0xb5c0d4432185ae 0x6b616b81ac8353 0x320d7c2d7035d)))))) (q (q (q (q (q (w 0xd8400642e985d2 0xd7e1af800c86c3 0x32315c8e50019 0x2294006463192ea) (w 0x192e4c7800c8c8f 0x3233aca250019 0x1ccc00646ad9442 0x1b0e40f800c8d5f)) (q (w 0x32359c6b30019 0x2e3c006471795b2 0x1c7e5c8800c8e33 0x3012394cbe50019) (w 0x1b7c006473385ae 0x1d7649c800c8dbf 0x323b1cab10019 0x1964006476997d6))) (q (q (w 0x83e107800c8cb3 0x323baccf50019 0x34bc0064783911a 0x1e8e4f9800c8f13) (w 0x323d2c7c90019 0x2a0400647ad9bc2 0x1eee465800c8f67 0x323e4cdd90019)) (q (w 0x72400647cf9182 0x1f5660d800c8393 0x1e2032c0650019 0xb5c09c407985ae) (w 0xf9e1f3800c8273 0x323f7c2d718a9 0xb5c0b74017802e 0x18d616b863482df)))) (q (q (q (w 0x32175c2eb0019 0x1ffc006458b8b16 0xe616b80388fe3 0x32077c0ef0019) (w 0x3b400641338266 0x13cc2c8864e801b 0x41c082875081db 0x12e425f848a85af)) (q (w 0x145665085148feb 0x3aba3fbca510ed5 0x24042e147f981ba 0x170e30e856319a2) (w 0x24041948ad51399 0x28fc0ff8cd10b9a 0x1fee30e85591402 0x1ff63c78bc90f2d))) (q (q (w 0x1ada3ffc34505e9 0x27ac3d948018f3a 0xd5c17a48038a1a 0xd2419d4357859e) (w 0x4cc22e850c8677 0x6f401384d68267 0x117615f830105c6 0x1682402c8fd0f31)) (q (w 0x168647e81ff1146 0x2060dc80811985 0x18744478831193d 0x207e12488a6902b) (w 0x297425884af1551 0x20ce30e86450c86 0x267417e83cb09b1 0x181417942fd8372))))) (q (q (q (q (w 0x18160c18d5a89b3 0xede1db857919f5 0xa9c04784590055 0x23e12f81a88057) (w 0x15c212fc34f0e5d 0x19144968459882e 0x2cbc35b4571869e 0x152c0cf85168e5f)) (q (w 0x22661028dd6911b 0x1924310856309ad 0x116226bc64518da 0x89452589c90312) (w 0xfec28183d488b3 0xea423086fe87f7 0x34c23c845f0e66 0x1dea37fc5470772))) (q (q (w 0x1dac64983b1136a 0x26d43cd48a582ce 0x22943c58c5d0762 0x229e20d8720914b) (w 0x13ba454cc5d08ee 0x106c5ea48a5914a 0x22a40b38c931157 0x130c40448a98772)) (q (w 0x187452e824f0292 0xec463b877b01b2 0xf8c24b84770962 0x1dac3b88c930ef2) (w 0x14a427181670ee6 0x20ca3b9c4ad1152 0x187452e81490986 0x31dc06c83b10f36)))) (q (q (q (w 0x1e4425884af08ee 0x1dcc3cc879318ba 0x247c27185291152 0x229425685c109f6) (w 0x1144236846708c2 0x13341d8879a8293 0x1dce3c58c5d09da 0x3443b584cd0ef5)) (q (w 0x36427683b11382 0x1dcc256847718ee 0x118423688a50292 0x143a0a4c45108ce) (w 0x13fc7618907011e 0x119c2a383b90292 0xea416d408f88c2 0x119c27f801b003e))) (q (q (w 0x12b404788ab08c2 0x11441dc80d3114a 0x23e230846708da 0x12dc0b38ad718ed) (w 0x1aac3b5860d00da 0x3c287878b0fba 0x151c1dc808f0aee 0x23e230846708da)) (q (w 0x31dc01e81a90835 0x6a20a4c4ef095a 0x12b463b88a9007a 0x14bc30181491436) (w 0x15842bb85d509f2 0x358c6bf80a1019a 0xee404784f70bc2 0x119c23684510a8e)))))))) (q (q (q (q (q (q (q (w 0xcb2047c3dd08c2 0x3640a5432d8ac2 0xd3c15c814b9b6a 0x1dce1dc854707bb) (w 0x20ce047819f0302 0xb921eec3b907b9 0x22a4276414b8296 0x238426284a50642)) (q (w 0x19b6069866f0cda 0x1e6a452c41b18ed 0x12b450d84ef02d2 0x59c3cd48a9914a) (w 0x22ae50d84ef0ef6 0x31dc459c0d90571 0x19b445488bd8972 0x177c2ea85db043e))) (q (q (w 0x145c3038ec30ac2 0x151c4198e31120e 0x1184233846d08a2 0xee40478d9d07d2) (w 0x1756471879887d3 0x3c3c581670ed5 0x40428745db8baa 0xee42bb8d67111a)) (q (w 0xec444241018a8e 0x4044268d95099a 0x114427784ed095a 0x176c047846108ce) (w 0x117a047c46d07d2 0xae2080c47908ee 0x36439043e98a8e 0x32e21f4c3e90bbf)))) (q (q (q (w 0x1184080808f114e 0x151c1dc88bd08ce 0x23c0a9885b1972 0x23e23384610202) (w 0xee40a983e910b5 0x388433d43e9914e 0xd5c6e682411d3a 0x36740a980d30836)) (q (w 0x241c30383b91c62 0x3a82230c547033e 0x1c86200866d80ee 0x67c71184611971) (w 0x394200446187d2 0x23c33680d301d6 0x31da419c3b90a8e 0x32e42b088330612))) (q (q (w 0x151c1dc8e230a2e 0x11841f4815310b6 0x54c3b9885a87d3 0xfa61f4818108c2) (w 0x52a230ca0b0481 0x1dce0c0814b869e 0xedc31e86ff033d 0xfa43068477120e)) (q (w 0xc9447643e98a8e 0x340c406849301e2 0xfb42d483c510a6 0xe41db845f0022) (w 0x183423c84770e66 0xee4069860308de 0x1f7c420808f0a8e 0x216a01cc78d07d2))))) (q (q (q (q (w 0x117e01c81530ee6 0xe40a9814b10b5 0xc2c2e989988e67 0x148a3b9c8e10617) (w 0x49453486871a76 0x1dcc42e861d1392 0x2be43998183030e 0x215441080d30bbe)) (q (w 0x13c43038e310072 0x145c2bd8561120e 0x340c40685470772 0x117c2f088531082) (w 0x216c3c683e90fbe 0x14418e403982a6 0x145a029c3ed00a6 0x216c2a383b9065a))) (q (q (w 0x4fa0c1c45f02a6 0x60c42e85ad11c2 0x340c40680391972 0x145c42986070af6) (w 0x38c42f08e23120e 0x151c1dc80d308be 0x1e341f487df1082 0xdec04d82408073)) (q (w 0x26e2d684dd089e 0x181c31783b71971 0x60472c85e8827f 0x19dc6f18e230af2) (w 0x16bc3d941838a8e 0xf7c04d813f0306 0x34c47087df00c2 0x16e02d83588307)))) (q (q (q (w 0x19dc3b4860712f5 0x2efc2d6882b04ae 0xfb41e2805b07aa 0xb3447088530306) (w 0x151c1dc80d3002e 0x54c42d8841011e 0x214a0c1c03907d2 0x26c1e283cf112a)) (q (w 0xfa43ef808f01a6 0x21040c1880d01f6 0x25fc181432d8f1a 0x330c63f858f098a) (w 0x3ec3ef88530372 0xe9c168861286b3 0x1746b187d50202 0x4fc1ac84f70a06))) (q (q (w 0x34c0c1880d065a 0xfa4420878d0a8e 0x69428b413f8072 0x38f40f741838af6) (w 0x214c07d81b9112a 0x185c30a8181101a 0x2104047813f1c62 0x60c3c683e90fbe)) (q (w 0x4fe1dc85470072 0x158450d84ad1149 0xee430086030a1e 0x4fc42e80390a8e) (w 0x19aa196c15310b6 0xea46f883d11d62 0x1c5c63b81a70202 0x12b41a2841b0dde)))))) (q (q (q (q (q (w 0x15842bc8a1b0c86 0x54c42d861d011e 0x21741bc832d07d2 0xe40c180d3027e) (w 0x19aa1acc3b90a8e 0x69c13f8df103be 0xd6428b85e50bde 0x34c00b867b06f2)) (q (w 0x60c1f48153011e 0x4fc1dc85470072 0x20442941df865a 0x38321acc0fb0fbe) (w 0x38c120875903ae 0x12b40328c770c66 0x158465c81011436 0x140c6bf85a90faa))) (q (q (w 0x20341ac84f70bc2 0x4fc42e832d03be 0x216c1f480390306 0x34c3c6884102a6) (w 0x244201cc5470772 0x2c8c45a88af0a3e 0x12c42578c7f12ba 0x201c6738a1b06ea)) (q (w 0x19607d84cd05f2 0x170403283270fd5 0x19626685770ac2 0x6e44fb82470911) (w 0x1e6209fc2f9100e 0xe403281d796be 0x230c20d40658aee 0x10a40808c7701b2)))) (q (q (q (w 0x13ec60489110302 0xbe440385470b82 0xdd409f81df908e 0x4fe0528a01111e) (w 0xf2c4fe865d05f9 0x16a408042fd933a 0x302427b81490c06 0xe42a384fb108a)) (q (w 0x1c0c17e857b0af2 0x13842678b6f09c6 0x12c425781ff027e 0x21343ee8a1b095a) (w 0x201c03288470f16 0x15e42b0803905f2 0x272405740658aee 0xbe440382bf113a))) (q (q (w 0x286c25784b10c3a 0x4fe20d862a815f 0x2dbc27187bf0acd 0x52617c8807099e) (w 0x130c500813503bd 0x4fc44e80af0292 0x12c425781ff068a 0x1e2c4268a1b095a)) (q (w 0xe417c8807108e 0x1942bb85790ac2 0x2be1e983ec80cb 0x4d601c8b5f00c9) (w 0x257445a851f10e1 0x1e6407d891318fe 0x15dc03284cd026a 0x179a032c0390a8e))))) (q (q (q (q (w 0x3ec63f895d11d2 0x4fe06e8135899a 0x78412f800f0f32 0x21146628b9e8293) (w 0xbe440380dd026a 0xec2614135857e 0x13342388a5d03bf 0x31c09a878b0f22)) (q (w 0x22745258acb0bfa 0xb7c25681490c3a 0xafc46180d918ee 0xbe440381e1111a) (w 0x13c43068d7f0072 0x19428b81810a1e 0x149209ac5470772 0x5260dc81ef1c7a))) (q (q (w 0x20217ec7dd108a 0x33a40eb408181f6 0x4d417e81d7801e 0x35fc28b84f10302) (w 0x151c1dc80650a1e 0x1e42032c039011e 0x2d6209ac7810292 0x30a4180806b0bf6)) (q (w 0x832193c0fb03de 0x1914320832b04a2 0x18b43438cd70962 0xfb41e2849514b6) (w 0xbe4403806100d6 0xcb621c81b701f6 0x5244358871064e 0xe404785470772)))) (q (q (q (w 0x296a0a4c0fb001e 0x1bb457782bb1172 0x1fac0878025037e 0xe40a4891f0fc6) (w 0x3ec00782f9100e 0xee42a3808f026a 0x1d7c2c48870826b 0x1a0c18083050a3a)) (q (w 0x17dc2f885f901f6 0x2a944e641498aaa 0x190c0f684b1095e 0x6e444381b30c82) (w 0x5243c087910f32 0x13c4637850f0ac2 0x17e42f885f70aaa 0xe42a383b9026a))) (q (q (w 0x4d600782f9100e 0x168c3a28d490d9d 0x1840f8897d048a 0x148c1e283c707da) (w 0x1e443cc81b9155e 0x5262e087930f02 0x35b434184e31171 0x3ec63f83010bf6)) (q (w 0x36842e986768367 0xc9e3f685ab1b4a 0x15840d980fb065a 0x21ac0dc87e4865b) (w 0x79c2b081b3065a 0x13c42b0857b0292 0x388c48385170c0e 0x34c09a81811c62))))))) (q (q (q (q (q (q (w 0xe404785470772 0x184a09ac00f00ca 0x304c30d84a50f4a 0x6cc6b6864118ba) (w 0x14ac0d88281095a 0x76c30a8ced0202 0x15845fe805d1ac6 0x28427c8181019a)) (q (w 0x13dc2f085031afe 0x151c1dc80d3026a 0xbe40328039011e 0x60417e405d801e) (w 0x143c6bf851709e2 0x17404785470772 0x5263008ade826b 0xa5c03589490601))) (q (q (w 0x7b40f785f912fa 0x524483818105fa 0xec435585ad09ba 0x151c1dc88450372) (w 0x15846a485790fba 0x213409a857b1b4a 0x211c3c5808f05da 0xbe44038065109e)) (q (w 0x1aaa0d9c0d300ba 0x2ff430a85a71336 0x15ec6d281b309ee 0x17442781350af2) (w 0x176032854701a6 0x4d60c086ed033d 0x16b40d9c4dd0291 0x181c18586ab03b7)))) (q (q (q (w 0x38c471189070a2e 0xbb44268da5026a 0x1942a380d3109e 0x79e1dc805d1b3a) (w 0x1746ce80d31b49 0x3b0a0edc1db0772 0x388c28b81db0616 0x369430386010a8e)) (q (w 0x34c1dc805d1b3a 0x21c41a6811683b7 0xb7c4bb8329026a 0x230c06d80dd1142) (w 0x60427b82f9100e 0x45e07d819f057e 0x45c140c1350f31 0x230c06c8ca1095a))) (q (q (w 0xee40ed8181033e 0x45e0f3800f00ba 0x22e427280a31155 0x17cc3168491078a) (w 0x3ec01c808f0c82 0x33428b85610f36 0x19444285470772 0x76e02e81e7001e)) (q (w 0x23ec4e4835308b9 0x328406c841b0222 0x3ec2b081db095a 0x21f4439879b0a2e) (w 0x13dc08b80cd110a 0x1942a383b909f6 0x79c007805d03c2 0x76e23b86fe822f))))) (q (q (q (q (w 0x4d4438834d173d 0x33b463b84ad12ee 0xb7c13683290362 0x36c06e8c2312be) (w 0xbe440388c301b2 0x1940668181001e 0x241c0cf81db057e 0xedc02e863d0a8e)) (q (w 0xa040f380fb022e 0x79c0078117120e 0x145a02ec54700ba 0x52c1a781811762) (w 0x11ec25685470772 0x1963c5800f0f32 0x82415585bf07d9 0x45e33d85ef0bca))) (q (q (w 0xc5209ac14b1031 0x3b0a054c0a9040e 0x2a42f485ad097e 0x45c09a88e10972) (w 0x145c300860f0302 0x151c069850f1afe 0x367423d805d011e 0x1d0a054c4c10772)) (q (w 0x19046ca866d0dde 0x45e256861b094e 0x1c8425c814b1b29 0x45c28480d31386) (w 0x17423d8181026a 0x2a42b085790342 0xee42a3808f0982 0x79e585884c822f)))) (q (q (q (w 0x45c30b80cd1436 0x11ec256805d026a 0x158401c84c100ca 0x13208bc1810152) (w 0x1041f68127025a 0x19b437783ab00fa 0x13425c8ec2809b 0x2062026c48106f2)) (q (w 0x45c483804d1b5a 0x130405485610af2 0x151c1dc80d31b3a 0x136256805d011e) (w 0x36946c785ad0ced 0x286c40d84b91caa 0x336a054c4ad1032 0x12e476185ad09ba))) (q (q (w 0xc244268d27110a 0x15ec05480650c0e 0x241c28b86070ac2 0x34c7188e231ace) (w 0x17401c85470772 0x45e33d85e48153 0x13345ae85db09d5 0x45c2b08a1b109a)) (q (w 0xdc1f687ef088e 0x23c2a383b90352 0x2a406684ad009a 0x2a40d486f90072) (w 0x25b43bc4117809a 0x3c40a186410fd6 0x143c18b85610bba 0x524192860b0c36)))))) (q (q (q (q (q (w 0x111c222874f0cee 0x238430b84b9002a 0xdc1f683fb022e 0xee406981a90022) (w 0x12b401c808f0a8e 0x19402680a90fde 0x19a41928be080cb 0x1804307867b022f)) (q (w 0x94c657850f0bde 0x19411880a10af6 0x2a404785470772 0x4d2026c4c1009a) (w 0x604026880b001e 0x13623d805d0152 0x202c3c28b0b1035 0x196256805d0072))) (q (q (w 0x9fc2c784610cc1 0x143c2f785e50c0e 0x286c3228561068a 0x1e62054c4ad0c3a) (w 0x2a625680a903ce 0x221428b84870e2d 0x60c25680a9019a 0x163c2ec40a98cf6)) (q (w 0x19ac0d8852303da 0x180427882d706f2 0x143c0c081a70fba 0x15dc6b3800f02a2) (w 0x5c36f82cd0152 0xe404780d300ca 0x151c02681830902 0x16c3a140658772)))) (q (q (q (w 0x19046ca86ef0136 0xf9c3ea861b094e 0x2384166847b095a 0x34c1dc85470306) (w 0x194176804d0c2e 0x2a62bc8561011e 0x13ac262812f0265 0x1a6c3cc877902d2)) (q (w 0x1c5c1a281290c92 0x2a43038509064e 0x34c0c186170cae 0x19417684810dbe) (w 0x151c01c84ad009a 0x2a62bc85610772 0x12fc25c8e211d85 0x2a428786070f66))) (q (q (w 0x34c1dc85470306 0x2a6032804d0c2e 0xbd4178819f0645 0x131c3d2871b068a) (w 0x13ac27784c50996 0x1e1440381691b4a 0x2a440582ed1032 0xe402e84ad0902)) (q (w 0x151c026818301a6 0x2432026c0650772 0x206c0f78be70a3e 0x20441f6809b00c2) (w 0x67c2d483d10fae 0x11e408083a90302 0xedc3ea860308de 0x106c6508c77120e))))) (q (q (q (q (w 0x151c1dc80d30306 0x3c40c804d011e 0x19601c805d1016 0x243440d8da504ad) (w 0xdc1f683c5088e 0x11bc08081db0af6 0x241c28783b70c06 0xee40698ca118ee)) (q (w 0x202c026808f0a8e 0x22cc032803900ba 0x202c007881900ca 0x17602e85470772) (w 0x3642a383b90571 0x241c1928ebe80cb 0x38dc1c185470352 0x3652054c2ed00ba))) (q (q (w 0x2a437783b10e42 0x1742a383b901a6 0x196032808f05da 0x136c255811f0f69) (w 0x33c05c40a98c5e 0xedc711863500e6 0x13404783b900ca 0x522032c05d0706)) (q (w 0xfb400a8bbf0b5a 0xd42f08e23120e 0x2a40328011007a 0x23c2a383b901a6) (w 0x1741c1847d009a 0x32bc08b85ee806b 0x143c28b860f04a6 0x8c46ce80a10af6)))) (q (q (q (w 0x185c04785470772 0x14a01ac03500ba 0x1414010405380b6 0x26dc171405b8eae) (w 0x28c030805a80cb 0x34c07283a707da 0x6a401c80d9011e 0xf41dc850f0af6)) (q (w 0x213202dc547120e 0xfb41e2806507ba 0x15ec0d4805b00ee 0x60401e80cd0aee) (w 0x151c1dc89070a1e 0x11f406c8039011e 0x52c426405b806a 0xee40c0808908fa))) (q (q (w 0x19602d8509009a 0x3c465780730351 0x198c44f858f06ce 0x17d403284cd0cbe) (w 0x174047854705c6 0xf40c0805b01b2 0xd601c8035019a 0xeac01ec37900a5)) (q (w 0x3ac307860101ca 0x16c01a85170af6 0x23c2a383b901a6 0x35f421d403580ba) (w 0x12c41a983f902b6 0x272450d81ff095e 0x211c42688450fba 0x336c0668529121a))))))))) (q (q (q (q (q (q (q (q (w 0xfb41e28bbf088e 0x10a42d48011006e 0x6842b085770af6 0x1824237810103b6) (w 0x241c28783b70c06 0x34c01a8ca118ee 0xe404785470772 0xea201ac05d009a)) (q (w 0x1f543018479007a 0x23c0698ca118ee 0xee42a38183009a 0x106c02e8035059a) (w 0x1f1c66b4035806a 0x9da01ec68709da 0x158428a405b869e 0x19620d82f480bb))) (q (q (w 0x1ce19787070d69 0x164c1e389e1091d 0x1ac08a40898996 0xc940fb844c811f) (w 0x328430886c9062e 0xe0c30b83b918ee 0x1fac2cf89588143 0x14340d187168147)) (q (w 0x182c07588b1064a 0x7643d889570e6e 0x3c377879f03aa 0x185c1c1866b0fba) (w 0x14ec25786e28153 0x1d34367833b1602 0x346c2e085a30e8a 0x19dc339861b0cfe)))) (q (q (q (w 0x27bc0f28b130b1e 0x1f9405487e309e6 0x1f7400788c90fb2 0x6c43ef878102d2) (w 0x195c30b83830cd6 0x22c4192841a8153 0x12fc304860b0a6e 0x106c075809e8173)) (q (w 0x27e464816901b2 0x98c22a82c91dad 0x28413487610fc2 0xd3c4a989590146) (w 0x12fc20587d90fca 0x114446484eb095e 0x1bbc04f816909da 0x1f8c1f185ab001e))) (q (q (w 0x2863ef87dd098a 0x14343d9808d0281 0x32ec011873703a6 0x2841f3846f091e) (w 0x1e7c3f283b51942 0x102c30b83830cd6 0x13ac25782bb097e 0x2e44648169098a)) (q (w 0x16ac3ee86ef013e 0x2363f187df0f02 0x14341308325152d 0x22c1e08141084e) (w 0x2340ea81d90e6e 0x12fc2768451013e 0x13142d587dd0dde 0x185c1c1866b0f3e))))) (q (q (q (q (w 0x22e3ef878102d2 0x189c12e82bd0db1 0x1e043ec8325069e 0x172401a87e8811b) (w 0x1f843f289811a62 0x21dc3b0409f84d2 0x2863cf82431122 0x33e52483d71371)) (q (w 0x19fc0b68bf71005 0x132c55485c10e46 0x12c4257809f09da 0x26045808d31095a) (w 0x9a420d80cf0fda 0x1f940b48171072a 0x232400787d90f3e 0x1f8400b87e305f2))) (q (q (w 0x223c26687de813f 0x56c58540cf9192 0x1f8468d87df022f 0x1f642c887e9006a) (w 0x33c1b588c90c3a 0x23245f387de819f 0x16941ca40cf819e 0x1adc4b08910823f)) (q (w 0x2c2c0678b27095e 0x2f9c3ec87e5115e 0x1f7c266803b049e 0x2442093c8c90c3a) (w 0x32427687e3047e 0x1f643f28169019e 0x133401d824f17ce 0x11c407c88c90c3a)))) (q (q (q (w 0x1334093890d092a 0x22c05440cf8fbe 0x3ec01a87d70fc2 0x114c24a87e901e2) (w 0x1fb426584ed0856 0x49e3ef80cf02d2 0x4b617a81a50f65 0x74c166841b0a1a)) (q (w 0x1cdc335808d0fc2 0xe0c377808b0152 0x267c3eb80230c2e 0x1e7c07880f901f6) (w 0x124348408b8fb2 0x22c24a80250226 0x13ac65184af07f2 0x23243ec87e50576))) (q (q (w 0x1f7c06781690fda 0x1d8c13e4049824e 0xeec04182eb04a6 0x1bbc0518737023a) (w 0x1d843eb87af02da 0x1e7c02180630422 0x3c3ef83b102d2 0x18e03080cf0fda)) (q (w 0x1fa42ff833b1915 0x5a446487d90fca 0x114404d408d8fc2 0x121416d86f909de) (w 0x2cdc04687b50c12 0x13140b48181034e 0x8ec00886ef0c2e 0x1fb43cf87b304ca)))))) (q (q (q (q (q (w 0x463ef8049019e 0x186c32284ad01dd 0x1ed433f408d8c12 0xbd41a2808d0ce2) (w 0x1e7c3d9823b0022 0x185c262800f1192 0x33c3f680490706 0x68c17a4011859a)) (q (w 0xb34008835d011b 0x26e0d282f48023 0x27c0e983450259 0x284054866b0fc2) (w 0xf140088bdd0e6e 0x1e7c1668aef14b6 0x9426288c90fb2 0x44c031810f01b2))) (q (q (w 0x1fb41c1861702d2 0x1f7c06780490dde 0xfbc3be8d308023 0x9a434386911302) (w 0xd3c313895901b6 0x1f943eb801112a6 0x12409388c90fb2 0x44c0318025021e)) (q (w 0x463ef80cf02d2 0x1adc34e87c700e1 0x1ee204fc1691b16 0x27c4488aff0962) (w 0x4411684df104e 0x1f94012811300c6 0x49c0b488c90fb2 0x463ef8049098e)))) (q (q (q (w 0x2a43f480350fc1 0x3ec04587d70bfe 0x124262801101e2 0x1f9406787ed02d2) (w 0x463ef88c90fb2 0x1263b1808313e1 0x1e02031c33b1759 0x292439740118022)) (q (w 0xe6425884af0492 0x23f449681691bfa 0xf6a045c61d069e 0x12fc5c3409f8992) (w 0x4600887dc8143 0xa6c16f824d0b99 0x13c65b40a3869a 0x33e1a3837c8153))) (q (q (w 0x24c208ec3711ab9 0x1d9c1ca4127848a 0x2b54133855a825b 0x4d62ce8a3e825f) (w 0x12e48e804b1141 0x1c043a285a30c9d 0x1c06183548283 0x23640fd4007857e)) (q (w 0x1e5c4b287988287 0x21644ad88808297 0x258435841838f2e 0x156426884d30e12) (w 0x68e2c8861d1452 0x156411e8371193d 0x25842c88cdd142a 0x10943c641a98c3a))))) (q (q (q (q (w 0xcec20d86590022 0x158c5638e27068a 0x6a43c880170f1e 0x7563cd87930f0e) (w 0x20541c483b303e5 0xd2431f8b1d0a0e 0x17aa0ecc33b0dfa 0x286c2b688150712)) (q (w 0x60400886c703b2 0xd2417a86590da6 0x346c16682f9068a 0x11bc07741d98c3a) (w 0xfd445784b3121a 0x3f4395896f0eae 0xd9c1b580a7193e 0x7fc3e884ad0ada))) (q (q (w 0x1bbc20d81d911fa 0x146416687930f0e 0x187400b878f1a36 0x3bc127878c81df) (w 0xa341c4881481df 0xcec37e40fd8692 0x7cc0f683b3036a 0x445a9822701fa)) (q (w 0x106c17a86590302 0xb343c98787068a 0x56c3c640fd8c3a 0xe4c1b58c9f1402) (w 0x18746fe87930f0e 0x2adc50f875683b3 0x76e23686ef02da 0x1c643ab837f1b11)))) (q (q (q (w 0x4418f81190dde 0xa2c0ed875b053e 0x20140ff856d03b2 0x1e3c279822b01fa) (w 0x1e64166877f006a 0x134c21a40fd8f22 0x1e5a0ecc8bb0b36 0x7543cc80ef01fa)) (q (w 0x1e2c007879b0f32 0x3f633e820e81df 0x19140eac34f01dd 0x7520edc61d0cae) (w 0x138c66741d58cae 0x7541ca81ff082e 0x28fc2cd81db0932 0xd9c3c98787111e))) (q (q (w 0x1e1c34980ee83ab 0x7561b381d50cae 0xce20edc72d0965 0x1f2400841e78c3e) (w 0x7541c1879a83df 0x7ee502814283ab 0xe081800300e1 0x81e4cc89330ced)) (q (w 0x124401867f1489 0xcec56a8ace8413 0x27c38483f9023e 0x47e30e816b0f8e) (w 0xbc210fc21f0021 0x67c008422d8c1e 0x1d8c5e987b2833f 0x182c178423b9cf2))))))) (q (q (q (q (q (q (w 0x86e10d8010847f 0x17f430e857316e5 0x30a40ba874d03c6 0xafc00286d30876) (w 0x2522002c189030e 0x34720bac36d06d2 0x14bc29883c50362 0xf142ba418781f6)) (q (w 0x5241b38a9b0606 0x18542d380fb030e 0x2ae055891c8293 0x10ea0c3c1890895) (w 0xe541cc836b052e 0x20ea0f1c25b1232 0x17d44ca8587086e 0x283c20884a2849b))) (q (q (w 0x7ae01681ea84a7 0x2d212bc8a10096 0x71c12ec2790d86 0x1ca404187b3012a) (w 0x4143d687570636 0xb344588315020e 0x19fa130c3830c2e 0x9e405d866f08d6)) (q (w 0x2e400680950506 0x1e2c007800d897e 0x9bc0a68c5d010e 0x1dfc30b82cd063a) (w 0x1ec05a40b98706 0x51205ac0950106 0x36aa05dc4dd0df2 0x4f41e0807b05d2)))) (q (q (q (w 0x4f604186f918ba 0x30bc17a8037016d 0x124104867f0252 0x2ec0998147027a) (w 0x1d5c041800f0762 0x41c082878b0f5a 0xe0c130831f0172 0x58c166816b0eb6)) (q (w 0x3201bc78d0efe 0x1e0c65c8153010e 0xe0c364826f029a 0x58c16687b70eda) (w 0xdc0b481650c2e 0x1d8c13f87e6801b 0x232024c383016a 0x2ec02487b30a1a))) (q (q (w 0x3a43db82cd02a6 0x343b68df10106 0x58c01b816502d2 0xde51985b6801b) (w 0x1263ad81690ed9 0x2360b2816b0f19 0x1edc16686750e31 0x46404a825c816b)) (q (w 0x20c1bc83150e32 0x37c407486ad0636 0x2d63db82cd016a 0x13641a2803f13fd) (w 0x180c6f880e90c8e 0xc4c13c84a8807f 0x1abc1bc850d0d86 0x3a4356831b0eea))))) (q (q (q (q (w 0x4c425440b7859a 0x1bbc156837f0eb2 0xb340d188590e32 0x186442988551042) (w 0x54c42d803f016e 0x1edc420885d016a 0x23402480ef02d2 0x2c6a01fc163001a)) (q (w 0x96205ac56d044e 0x1984447859d0b36 0xaec34340b78c3a 0xdac64f86d315b6) (w 0x2d405b8371071a 0x2de30e81bb1a36 0x56205cc00d01dd 0x216a05dc15d060e))) (q (q (w 0x21442b180ef841e 0x21642c88853002e 0x228c64f84d4820b 0x280432683710716) (w 0x54c42d856b147e 0x41411e85bd0822 0xa8433e88551042 0x5a4006885d10b2)) (q (w 0xfc18f80110172 0xe2c2e1888e820b 0x21440778ac70f3a 0x17445158853002e) (w 0x19f442c82a1020a 0x2154410831f0022 0x5a401f800d10ba 0x2dc42040ef8172)))) (q (q (q (w 0x105c25983f51076 0xe2c39588fd03fe 0x280444780a706e2 0xc7c008861d1a36) (w 0x3bc2e088551042 0xfc006885d164e 0x216a05bc0b902d2 0x5a405b810582a6)) (q (w 0xe442840b78172 0x3bc05c8169016e 0x2ec73c8dd08073 0x119404b80610ca2) (w 0x17c0c08cb903e6 0xd141c787170142 0x210426985a10836 0xe4262815310b6))) (q (q (w 0x12418f801102c6 0x21543db882102ca 0x5a401f800d10ba 0x202a01cc0ef0172) (w 0x34c1d2403f801e 0x2e620b84ee816f 0xe9205dc8a307b5 0x27c57e40d38efe)) (q (w 0x1874266809f965e 0x13742d68a3881df 0xec43aa84090216 0x8407787d30166) (w 0xa2c12482690ada 0x5c431c869b072a 0x3c3a1858d02fe 0xeb41cd87350632)))))) (q (q (q (q (q (w 0xed43a8873b0466 0x34c1d2875902d2 0x3ec6b287a68167 0x42e0bd817d01e2) (w 0x44c030854d0431 0x15b407787d30216 0xd9c145824904d2 0x5fc3e581710c72)) (q (w 0xc64007874302d2 0x2cdc1d6839b0e6a 0x34c39d83a502f6 0x2cc00887510eb2) (w 0x36438940b3816e 0x34e14a8750816f 0xfca077c54d0021 0x23402441198c2e))) (q (q (w 0x2362ab816e8093 0x92a094c16d0c75 0x154c75541318aae 0x4f62a88b408267) (w 0x2aa202ac0551699 0xe7449041458aa2 0x5661ce82c8828f 0x10b20aec16d04f5)) (q (w 0x9ac09741638aa6 0x5be2cc8526825f 0x7620bdc61d1bf9 0x13cc25d417d878e) (w 0x192c19b823e8347 0xabc00841bb8c16 0x826158801083b3 0x420ccc1990021)))) (q (q (q (w 0x15240084197832e 0x92629f80108467 0x42125c54b0021 0x151400842598a86) (w 0x98615a801084bb 0x42131c2ab0021 0x1fc00842678552 0x1de03b801080ff)) (q (w 0x420cec19d0021 0x71c008426b863e 0x72e0e58010838f 0x420e8c1d10021) (w 0x68400841cf839e 0x1f603e80108343 0x420fbc1f70021 0x73400841f983f2))) (q (q (w 0x85e10b8010839b 0x4210ac2150021 0x864008421d843a 0x6ae0f081aa8023) (w 0xc8a0d6c1e10359 0x784192421983c2 0xe5c3d4839483c3 0xd4c30281fe84df)) (q (w 0x9ee0e7853484f3 0x9f6077807f1655 0x2ed213fc2330a25 0x79440042818c2a) (w 0x13439d82810eaa 0x132c263841b090a 0x2c0457f84eb09de 0xc6439a839b02d2))))) (q (q (q (q (w 0xea416d83a70756 0x1363ac80b301a6 0x5c41e1829115e9 0x90c13e80211826) (w 0x1bb401a81af035a 0x2cc18c873518ba 0x10141fe83a70302 0x195c3ac81790802)) (q (w 0x1f320bcc0d3069e 0x186413d40c7818e 0x39c1d3852e835b 0x1d241d583190b4e) (w 0x6be18c825901cf 0x9ee0b288911dbd 0xb7c3ed85fb1a51 0xa0e38381428503))) (q (q (w 0x1a1c583845907dd 0x1d0440480db0d1a 0xd3c039870711b2 0xa9c25881228523) (w 0x1a1c34886dd07de 0x3b5c06e80db0caa 0x9a40b4834f0176 0x18540d7412392a6)) (q (w 0x48c0d18755035f 0x9a4148827f0e76 0x1d240bc89530c4e 0xe6c0b4808b12b2) (w 0xc6406980090e6a 0x1d5c3ac83ab0166 0x2b5401941798ea2 0xb14138824c8067)))) (q (q (q (w 0xfba126c2ff0606 0x9fe0d181e50d0e 0x1d420d7c1af0e91 0xe9a02bc75700ae) (w 0x1d4c13581ad0472 0x9640bc83ab00ae 0x284202bc1af0632 0xe43a94295828e)) (q (w 0x9c08a8297957e 0x1d443ab81791a72 0x56414b8b308553 0x41548b5302ae) (w 0x1b8435f86f5052a 0x5e439a839b0e12 0x187405a84f30456 0x34c02b875502fa))) (q (q (w 0x2bca000c7570ea2 0x124444782bb01f6 0x326426885fd0b3a 0x1874115800108e2) (w 0x1d5427981790e6a 0x1d44069875700ae 0x3640dd86128003 0x3408783a9038e)) (q (w 0x22c411c831501e2 0xeac13586170706 0x1d62006c1790eae 0x343a980fb060a) (w 0x187c23885fd057a 0x363ab875101a6 0x1d640b380b505a9 0x1a0c1e2827d0042)))))))) (q (q (q (q (q (w 0x1cd42fa85fb058e 0x1d2400683190166 0x15c3aa84f30002 0x1d5c3a880fb01a6) (w 0x1f1c0ac86808377 0x843ac81671c1e 0xe6c1e283c704fa 0xc640bc80b30e6a)) (q (w 0x13cc0008749001a 0x6ec18081bd1092 0x1d5c02b875501f6 0x208a010c75101a6) (w 0x125421b80b5121e 0x3ec01089e30c5a 0x3400487350736 0x1d5427980010e92))) (q (q (w 0x1d44069875700ae 0x8611c804c801b 0x1d24006875304d6 0x1d440bc87570002) (w 0x11bc31086e68003 0x38440f82db1302 0x5fc3e580bb0732 0x7943ac804d14fa)) (q (w 0x2cc39a839b0072 0x1d44069875702f2 0x185c073875509e6 0x3639d87530e92) (w 0x7a4258814716a5 0x44c012839901c2 0xebc085817f060a 0xe6c3ac804d14fa)))) (q (q (q (w 0x34c3ab81790e6a 0x1d5401c80010ea2 0xc643a4800d0a82 0x363a9873b02f2) (w 0x327c23882bb0da9 0x13cc0be80b50e12 0x13611786d70c3a 0x1d6426680c90275)) (q (w 0x346c21d874d009a 0xe6c01c825b1492 0x1d5c0bc80090e6a 0x18743a980010ea2) (w 0x3639d800d01a6 0x5e43ab82190041 0x8617c80010ea2 0xdbc2c38d1b0499))) (q (q (w 0x1d24040804d8c3a 0x400680fb0042 0x1d5c3a880d30012 0x618c80350e76) (w 0xb8a004c9ef10cd 0x3606e8111004e 0x133c27083ff0d6d 0x902010c61d0962)) (q (w 0x382202bc20904c6 0x102040c1a1077a 0x14744af404181d6 0x2ce2fb80fb0d06) (w 0x64a05ac00f0f31 0x292c17080d3805a 0x1aec367834b0582 0x3ac072800081c3))))) (q (q (q (q (w 0x21445e4885881cb 0x42e0c087fe81cf 0x4461e981d10a65 0x92427b81a11355) (w 0x5fe104821e82f3 0x1d720d0c40f16c1 0x62414041bb833e 0x49406f41bd882e)) (q (w 0x2e6c0558db0824b 0x218c0258393151e 0x249a055c36d057e 0x7461478bc104e2) (w 0xdf2117c7f502b9 0x10c424842398696 0x95410b424d8926 0xdc409a4217862a))) (q (q (w 0x9c6035891a826b 0x9f62b7818d0a01 0x4420ccc1990021 0x219a088c0ef0b4e) (w 0x540004281806a 0x18c200ac01f0036 0x6e135835f032e 0x1cf200fc24710d9)) (q (w 0x8d20c9c1930d7a 0xe43c2428f935e 0x126c670429582d2 0x21c049848a852f) (w 0x15c2049c7a1017a 0x25c00a41938326 0xaa61528d0e812f 0xbe440380b1021d)))) (q (q (q (w 0x8e409e805a8163 0x18840c98a4a8557 0x1f1c15580dd1302 0x9a407086dd054e) (w 0x5a43138171072a 0x138c63640e1869e 0xb644c041938c4e 0x202153c23905c2)) (q (w 0x64c1a140818496 0x1bb401682bf0662 0xf2c62b4193882a 0x5fa155c4f30346) (w 0x95410a417f832e 0x6c40084215861e 0x88c08742559852 0x2c4369422385c2))) (q (q (w 0x1dc03e81ae8163 0x2140ec80be835f 0x72c10e408582da 0x1a9a05fc25904c6) (w 0xb406f8257040a 0xda438a816281bf 0x392415484ed182e 0x5ac152845b1c86)) (w 0x8e42b180d282c7 0x1b0421d8d491496 0x5c42ff86270526 0x69c34f02d2)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9798992004),(1,5639163528149804608873601035214854),(2,766332336755259649652655858479221937878390495480916549669),(3,262474117966281354402810994707),(4,9298185902041758228518),(6,238718269719232517),(7,2072663),(8,8560081975006121230376),(10,14631420108),(11,127008962437172),(13,1139511322648936488),(15,62127776178221),(16,172884213875445636570832106997983241257004),(18,17593863946245),(21,227504470936384110036926869848439179156593069816594437),(25,2576168110887181696817338991837200),(26,1974501),(27,20937876514619370596279745961473179689),(28,12281348129),(29,563017030140936269),(30,170158797699022539169002473085546618994692),(31,16980033590),(32,882795696314450053),(35,47832446869511),(36,1179681),(37,34088551882759),(38,38388006963242143821783062),(41,609136624700673088398527185031),(42,1085492866334204004),(43,1085469776657268776),(44,32038821863774984626946052),(45,68726724927508),(46,8449599685440142737517),(47,120409141018772),(49,123617277219021112790482961),(50,103366039732276),(55,628946384748155926971948343432),(57,123615875086331373792002073),(59,9195020328),(60,139103723774005),(62,9195003944),(63,9731907624),(64,76171182104282706247458856),(66,936843839980765224),(68,508963389251969103),(69,38388006936217794929664025),(70,8389484597),(71,184665178586120197),(73,594277112988789785409853915271),(75,119860458823823),(76,30225580726324976785965062),(77,8449455560357066211380),(78,38387305941928594718916633),(79,172884214057987323003660170750971936604192),(80,923341288442593425),(81,508967234589573165),(82,69825297080375),(83,1819524075560099884),(84,262464748901864310168371920935),(85,32039744250527063038402607),(86,16107348102),(87,8560329696077518274695),(88,2150079035656319750813035561951252),(89,3800475183379724541977),(90,8322211864),(91,139102315380757),(92,490945691066671136),(93,563003285842657312),(95,8892371076208741384232),(99,373811964620619780),(100,572010484829118496),(102,17047003262),(103,3959857172),(104,436871705521192977),(105,2535581006945450578922961417601049),(106,549493036112060435),(107,68725651234869),(111,262459913014073369969159217170),(112,20937876512143490480968617452496027673),(113,10000425012),(114,1220742),(115,8855464044821544992828),(116,10000310324),(118,98532140280550389485060174),(119,16175145000),(126,139654957236276),(127,32040260853936719080628262),(128,14161658060),(130,1015904),(133,801722101626470437),(136,1148550411633877032),(139,21104030009139818081420627972226121753),(140,140754602909879),(141,131949717749847),(142,69826572435503),(143,38388006936217795735076881),(144,3468379712220525805572),(145,11419230527675303808896059897464760018996167909382),(146,683379777538981838687467380740),(147,270246217769164845),(148,13758505095),(149,1040432681274720431),(150,4161118240),(151,69825900978223),(152,4575346525265165926444),(153,38085258954455229361668140),(154,69827377815599),(155,490925348289355796),(156,76170443977821176980406325),(157,110621398517234025747955790),(158,33853944789819433645621292),(159,314466089639593440526574231573),(160,970583076095590593494317121582),(161,2576128482901322207637952708886534),(162,277331515718263861816842534956),(163,3911115110478942609412),(164,631422266376505425373113540633),(165,9298239906199992795160),(166,9408771827179080302737),(167,2515281263461055165612601259868192),(168,16980426854),(169,2072672),(170,16980410468),(171,1459222910895161353),(172,3911115110478942609429),(173,2576175538225075449395465035399212),(174,990895281846403185),(175,14905541226987667136544),(176,314468810091802611547632033836),(177,508962839495893009),(183,314474553079813667132507963450),(184,53330340872217),(185,1135039063399309484),(186,262463237929061735117839589380),(187,224307217989731),(188,127008962027560),(189,69827377463343),(190,572025879065714767),(191,72846340749789057327202344),(193,1135039055009325104),(194,463926289976598566),(195,563009333827641385),(200,10773132750418941878276),(201,2535563673971511854171121753849880),(202,722987208006830026910370938884),(203,95118829191208),(204,70124191570776442023223336),(205,131949919002691),(206,90718635196456),(207,125905154768936),(208,2555846082366163945044986089291842),(209,463926289104052231),(210,125905692565556),(211,125905155432500),(212,38388006967747942606889026),(213,1026915284114505769),(214,8560329705973257527336),(215,1040411787466358824),(217,1148548762098589886),(221,8449437548705657290792),(222,32946955245684132468400169),(223,463918594066161671),(224,10846928735012546469894),(225,10847144907794660253702),(226,10847144912193109417993),(227,100617059360808),(228,16980049972),(229,127005338427432),(230,100616522227752),(231,127005875298344),(232,4612194980714175127593),(234,105015642398744),(235,69825498636343),(237,1837521430767157324),(238,4169202873980745326600),(239,2576175541549400078894363407040573),(240,12415574057),(241,15090008667724762652704),(242,56631627210784),(243,309522188201440358895081529410),(245,166646381895917574),(247,1031427681042202664),(250,14905478176593353826336),(251,101716034101288),(252,91820295004200),(253,21103644623539123883764392692480679954),(254,4612194981816908029993),(255,69827377856572),(256,37480722248663321169739820),(257,7181492262),(259,77078245480485828571938902),(260,132503030833192),(261,982950687764386498554651525143),(262,2150098843603716459575852614696964),(263,17181941812),(264,391843405828792327),(265,508963386433019940),(266,3874408231249658874001166062125096),(267,40878466857411162469216502701664518184),(268,12416630825),(269,8560118003803140194344),(271,8560118009300698333224),(272,572019281995980887),(273,5172484921763443883460047325569044),(275,68727664648261),(276,138554371768461),(277,572025878931587117),(278,1022420481855356980),(279,8855365000267647991921),(281,132506789388328),(282,144296838723706290810476723457673614516228),(283,572019281995743291),(284,68723436593172),(285,631422265490750927379799015476),(286,8523726907),(287,1130506872912248884),(288,102266259734690),(292,128108608659496),(293,15638241320),(294,47834259382294),(295,572025878663061551),(297,1416264757144101284433610294067160748562710553),(298,574457377015624084795383152659),(300,132506789404712),(301,69822142816288),(302,15638257704),(303,121501806731317),(304,132503030603816),(307,97318524297256),(309,101717106917416),(311,32038969469258818404950038),(312,238717171281371141),(313,19949194669693524028571654),(315,563009331076177940),(316,4686035973815725793288),(317,122106193817080500435755025),(318,563005485335617581),(319,2535556246633323034764154119536644),(320,138554639351908),(321,2576128489248662430008816125026322),(322,2576145826152753955805151369797664),(323,571987392802971689),(327,9683596925539139045952161058921978751829556756484),(328,1393949039022580203987372255935178107510849561),(330,53329938251809),(331,53882311630898),(332,4169450601101000327247),(334,563012082606710829),(339,20937876497287301949953648541106012180),(341,54172004111704972054859675352659394585),(345,56629546836000),(347,4501446954582133850135),(348,8560320682276428357652),(349,51682885181459),(357,38085074311363111413973031),(358,12282388532),(359,12550823988),(360,12013690932),(361,391851654649405462),(363,100615448461398),(371,56630687965263),(375,846777896962129972),(377,828760198978109492),(378,846774597487591476),(379,846777896022474804),(386,53332421566486),(390,70126220757660545743331415),(392,130300516933668),(393,855785096552431766),(400,12416630837),(405,33539064520726),(407,123615875086324776118198292),(410,563012079385419817),(413,1842040974185308206),(414,2535563661880814667870792604524569),(415,311992928758686608703602655273),(416,563017031214342189),(427,102815344263220),(429,139100905914530),(430,12684992564),(432,16980090932),(434,138554573168781),(441,69826370822199),(444,105015642783906),(451,262474118076930293647676858374),(456,463926290983280672),(472,2089179),(479,125908712800453),(481,53330475188249),(486,1468229558850871302),(492,9408695262138332397703),(496,68722496970784),(497,463922444504342535),(498,20771479608897131142536893335381155860),(501,9445881521099732934719),(503,1783494178089844768),(504,8412152194057900466201),(508,15053020595190753755202),(513,279807395833728110513388732462),(515,62126568210473),(522,68723168157716),(524,103911432462368),(525,1220660),(526,76171182117838041390915780),(527,42374254003334727237896956154400014460),(528,1139542662959562940),(535,4685981953712290398240),(537,3763487110844574400551),(541,1842030525603495980),(542,563012082741321796),(543,562984041973194793),(544,140203236384913),(545,129757943210083),(548,562979093835259945),(556,110016861775403971802210345),(570,1751949738842415122),(575,38085332759437676372213809),(577,846779545021481100),(590,1010196854899879905402200621122),(591,1801492083522560018),(592,508962286652989476),(602,9408979020803647176866),(619,170159960956072910758540519196124294455300),(623,30239724142614),(634,5839020087),(638,37782953708079925550268453),(639,132505782591621),(646,103915527094324),(653,15369732243),(660,67),(662,55531914371117),(668,19949194701220370821849094),(679,454917441454284817),(686,508967237811183693),(687,20771337609745775615891122542405337132),(704,8892321549808993599661),(709,131951395651636),(721,13503584177088541343790),(728,69826370789398),(731,563012083211083817),(732,846777896961876020),(733,67294743390343628106073905321132367893),(739,4612194980714175078420),(746,1134986279256858657),(747,8322375767),(752,15504023716),(753,144296838723706290810587421937615168020501),(758,3579060193706555678737),(767,1010196855158174857030407831584),(787,68723033874464),(805,828760199582089268),(810,14499438108649850052614),(818,68726725288027),(819,26296424220595049344319492),(834,1769950938648330244),(835,1787965337157812228),(836,1248986025297982615599645584302426789517606916),(837,1751958533056086060),(838,1823994134176776196),(839,3318039),(840,1842008532686258180),(841,4686036000755170132021),(842,4612140932571314167849),(844,3252489),(845,53330340814865),(846,3318025),(847,3350793),(848,314474552821491685659997913148),(849,69825095983126),(850,3350799),(852,3252501),(857,1148557009375043636),(858,15089733919008555704326),(859,262470492037476332793191841836),(862,3252517),(864,3350821),(867,3252519),(868,1148518522240155798),(870,3350823),(871,1769972931565568044),(872,14646976032994075500562),(873,1783483730447679532),(875,1819512527466643500),(882,14794766178158820032578),(884,8707854109071898083461),(886,68723168157732),(887,1499283),(888,563012079989465129),(889,32040076413534074168787010),(891,140204713058509),(893,3318085),(897,3252551),(898,3318087),(899,391835709717291015),(900,14942340130748496445506),(901,32988368936977),(902,14610298737421724516418),(903,1837518131762454546),(904,1148557009375518910),(908,828760199649312820),(910,3318097),(911,8412548518521824772136),(914,828762948495523990),(915,172884213875445636268416117091897860112430),(916,1031425481684066356),(917,3318109),(920,68723637919792),(924,572010483016982553),(945,9408924942419719495732),(948,8117513257766230212660),(958,15053034108739421585474),(964,76168451630363331237691444),(970,17614238573116594006839822205619388460),(974,68726255394893),(977,55616048501530842670792756),(981,486444288650321940),(982,81922609283096),(984,9408974522152426127550),(985,1148513574035144756),(989,103366442246196),(990,454893802491289620),(991,247727118711201797),(992,76473782494107423305220258),(993,8322211907),(994,1044962122311065735),(995,563003284902903825),(999,1112492474402766900),(1016,69217939977452939333476404),(1017,2150098844208105591415719610859524),(1018,16107937998),(1019,5313171247267995484185),(1020,238718270792998917),(1021,38388006967750141965844546),(1022,8855464044819665879064),(1027,1491011),(1028,2150098844208105591415721020260358),(1043,391847256132943897),(1046,30830818381368988665061396),(1047,1040360653732487192),(1048,68727664525357),(1051,178128199131140),(1053,33854018585804027250196524),(1055,2048766033420227578026672261546020),(1060,56630687752199),(1067,56631426015279),(1073,279256165937225769),(1085,53330475032593),(1087,3006759),(1092,139105000063164),(1093,29139474259987),(1095,69827377741886),(1096,68722496839697),(1097,140200551833772),(1099,122105418761066291059302436),(1100,262473513798528459466831339524),(1101,633901471333153050184327495877),(1103,51682885394454),(1110,14905446626656480796713),(1112,1148519072331612310),(1115,51682885427219),(1119,1139548160517324962),(1121,30240126828564),(1122,626473224678613065226743316512),(1127,55528894382125),(1128,62126567981073),(1129,218258158952452),(1130,77380587498732848208527522),(1132,238713322386694149),(1134,563012082607030308),(1135,56629546967087),(1139,9335043388883439091857),(1141,69825498669118),(1149,32989040254996),(1150,69827377725500),(1151,69822679744544),(1153,454896551270432809),(1155,127558718603428),(1158,572010484829143110),(1162,90712930852902),(1169,76171182117838041390874820),(1171,454892702644117542),(1173,885524789128048197636),(1174,68727664902197),(1175,563012082606932016),(1176,32989040255012),(1181,62129655382057),(1187,454892702778163205),(1190,8855464076159572877366),(1193,563003283896442905),(1199,30240126844950),(1200,68727664943149),(1203,391843407506776071),(1204,508960090515308561),(1206,436871705521209361),(1207,38387896282777701094899756),(1216,38085074311363111413989420),(1218,9408947493954839863391),(1230,247720521641435143),(1231,15089828501747556081668),(1239,29140078297108),(1240,62126433706001),(1241,563000534983155732),(1245,609122116668293273752850309140),(1247,62126433837088),(1250,1153061709319823522),(1252,68726724976693),(1261,454888304127713285),(1267,7674638264415596716168),(1271,60480052568102),(1277,1139548152262303761),(1280,69827377872990),(1281,563017031214735420),(1283,8781474434586324025489),(1287,53330475089945),(1290,572025879736934494),(1293,69827377856604),(1300,55617339782623201728381015),(1303,131951059410985),(1307,262470492332655769768214151186),(1309,9298239956233342033961),(1311,69827377872958),(1313,77380661402821421431185430),(1316,69827377455136),(1317,68723436593188),(1318,508963389520404559),(1323,4612194978515151822873),(1324,4612194980714644938793),(1325,47833453633555),(1326,572024229798355023),(1328,68723436609568),(1330,563009333827960868),(1331,508960090381459488),(1338,123314603042287727034376258),(1339,8275537589216073184804686313168962),(1345,1148557009375428796),(1346,7584178217),(1348,25994340335139282386731012),(1352,34088551653395),(1355,1040432681274671254),(1356,77380661294717437517365296),(1357,391851654649405465),(1359,37480611392548597437677612),(1361,69822679752751),(1362,33539064520742),(1365,16107003945),(1371,936845490254913669),(1375,391843405828882440),(1376,563012082607079492),(1377,138553766846531),(1379,572025879736918076),(1380,441397847553171511),(1389,454889953395154949),(1392,486444287844851717),(1394,277330608654923736974124138512),(1397,123615875104352918053109764),(1399,2435204416456364179460),(1401,262462330902642123870004674578),(1404,391835709247488007),(1406,2576128491365168170659189658861612),(1407,68725651120160),(1408,8389361723),(1410,101553901355202208690978892),(1413,572010485164728345),(1416,59380540940324),(1417,463924644199129120),(1421,59380540940356),(1424,2213857015963320467462),(1425,8523702366),(1427,8523595835),(1431,572024229395554336),(1432,2804215865172004241414),(1434,2435204417556077133828),(1436,1040432131183337622),(1439,454896551404675113),(1445,572024229395554366),(1447,68727060545581),(1449,56631627382820),(1455,572025878663061559),(1463,119688342092277903713206338),(1464,9076883579334148350118),(1469,486444291670548557),(1485,56628540227631),(1492,77077913394053208803508400),(1497,20605326109424016879879445022568448066),(1499,4686036006804967399511),(1509,563012082606833717),(1510,508966138030718993),(1511,508960090381033489),(1512,1044942874816946247),(1516,572025879736918108),(1517,14905541230839514701856),(1521,8523251547150365376678),(1523,572025879535558743),(1524,563003285842878496),(1528,53327991848980),(1529,9076870068535266394247),(1533,9408979020801432281250),(1534,1148545463832297679),(1536,69825498636355),(1540,1044925280349356118),(1541,129757943210148),(1542,1148557009711145135),(1543,9445881521099733852350),(1544,8523538499),(1545,68723033915428),(1547,62128782958640),(1551,572025879736934455),(1553,391847256133115929),(1554,62126567923729),(1555,508960090515251217),(1556,47832447107091),(1558,69823015346224),(1561,69822679760918),(1562,69822679785494),(1563,572004985123282969),(1567,8892253978219376681096),(1577,262474118076966323544475885574),(1579,88859848212345678522023942),(1588,252559716987521837668862312452),(1591,391858251249369095),(1599,423386197419933721),(1600,9445881516149313994914),(1603,138003474841748),(1606,1567320846287716433),(1611,2292162378722577750530310229311524),(1612,69826371084375),(1615,2576128491667288936085707345477676),(1616,124809335308436),(1617,53332622811168),(1625,19948751844240868136501252),(1629,262474421489161483201370275844),(1635,454892702778335252),(1636,1012666085185398941849200246788),(1639,32040076413534073967444034),(1640,572024230469533775),(1644,13503521126143398363185),(1646,572025879736934462),(1647,906210194052786850746367066150),(1652,572010484828921881),(1656,572025877991931983),(1657,32040297760945562395926534),(1660,463901001410486280),(1664,463901001746030614),(1665,3800421122591875735577),(1672,9445881521099197178046),(1673,1153060609606402210),(1675,1148557009375518903),(1677,68727664844845),(1691,4095641094161963606038),(1698,55617340012335922936791142),(1700,8389492795),(1704,26391030702085),(1705,7181320242),(1706,1148550411634393254),(1714,9408695262138332397718),(1720,77078319244922132490059878),(1728,990895282853126277),(1729,98530332310453589293457414),(1733,1819512527802261548),(1740,391858251249393671),(1746,140200551743650),(1750,68726725247029),(1753,1819512527668027438),(1754,563000534983155748),(1762,563012082606833700),(1764,6494042131851214160008),(1765,144128933447737351),(1773,88859848225856477404135430),(1780,62126098341920),(1782,10847144930335655264275),(1784,100615448461408),(1786,572024230469156911),(1788,14905541237437054664757),(1802,572024230469533743),(1805,463924093772226582),(1806,508963389318815791),(1807,62129655373872),(1811,69826572550191),(1816,1112516666678870180),(1818,463924642386616327),(1819,1135007721545826428),(1820,132506654990502),(1825,62128917037073),(1827,88255274419400942389723140),(1828,62129655521297),(1831,596757225156310956348273868950),(1854,62127776047141),(1855,436900846203306001),(1857,22541666254865),(1858,262463237855265752722788368388),(1865,124809335333012),(1873,1130507972356915350),(1874,38387564236863727164506116),(1881,22541666271249),(1909,127005875118215),(1919,436883251869720593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2736124 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1a003c00701bd 0xe1a06fc6c71bda 0x3fc4e485f31b32 0xd3c2b1829d1406) (w 0x76615f8c131132 0xe1404a82670511 0x37a102c5b50396 0x44c01286d3008e)) (q (w 0x5944488de914c2 0x22b41ca416581f6 0x1584210421d872e 0xd7404d42578b9a) (w 0x98e2c587f08137 0x12144c4b114cd 0x2ac1b484cb1a02 0xb409080c703d6))) (q (q (w 0x1054376834f0de2 0x1615f844912ce 0x33e461480271255 0xa840dc88490426) (w 0x5ac22d803c8157 0x33e40558c29004e 0xa840dc88490426 0x9b42db8194804f)) (q (w 0x1b0419d8d5104ea 0x5c42ff83e506a2 0xf61508a0f02d2 0x115c53a8cf315d5) (w 0x68424840ab88a6 0x187c49d8e1f0c92 0xd444b0856b0be6 0xbec10540c78542)))) (q (q (q (w 0x1ac6a88abe832b 0x296c60b83cc8343 0x6e40db820d116e 0x362c38283690542) (w 0x1a320dbc0fb018e 0x6dc61481f1008e 0x68407d80c71b16 0x31c0d080590542)) (q (w 0x26fa02cc0fb0542 0x31e19a83510072 0x6de3788039072d 0x249c0f9826d0389) (w 0x30c18041c58312 0xe0c40c40c3858e 0xda41a7833c83e7 0xa34148420b86da))) (q (q (w 0xa7603a80008523 0xc1438484cb1cfd 0xdb46c586d3032a 0x1a6c43d87c70692) (w 0x6560b583e1053e 0x5c4148c6270521 0xa3c5f842a982d2 0xa3e0b482bf1736)) (q (w 0xa3a157c4b70029 0x5a43df88fb068e 0x67c1198010851f 0x4c00c80008467) (w 0x1c20a4013803a 0x5144e440078dda 0x82c21f4019844a 0x51610c81c8803b))))) (q (q (q (q (w 0xca0e4c2591751 0x2f2019ca49023e 0x25e0b68c3f012e 0x30fc04b84650029) (w 0x12c742409784c2 0x12e143836f10c6 0x82e22489030279 0x144204bc16d012d)) (q (w 0x99c6e442258492 0x12fc25c801484c3 0x66603e8198850f 0xac61a583530da5) (w 0x902040c07d0101 0x4c1ad42418026 0xb16009850c856b 0x1c62164c01311a9))) (q (q (w 0x4c3b142d58026 0xb6e009876885b3 0x1eca16fc01306f1 0x4c72742e38026) (w 0xbae00987c085d3 0x344a176c01317f5 0x4c47342f18026 0xbf600989c485f7)) (q (w 0x22fa17fc0131b49 0x4c25a43018026 0x8ee009823a860f 0x852184c0131901) (w 0x4c02b42158026 0x4e009821680af 0x98415a84830481 0xc2e0188146842f)))) (q (q (q (w 0x8be2208eeb045d 0x8920aeceeb02b9 0x924298422589ee 0x372a124c4f7039e) (w 0x73c186416782ce 0xbb61768a82861b 0x1ec2187c0690d19 0x29a18bc1cf1d46)) (q (w 0x14c218cc3950e16 0x169c0e78d551d26 0x1ba18dc0ef0c2e 0x130417d406f86fe) (w 0xc7e1308240863b 0xb2613382b50591 0x13aa191c4630029 0x222c0fd414f829e))) (q (q (w 0x1f403b800083f7 0xc961e887f480fb 0x157a083c1070001 0xb7432443278962) (w 0x139454c432d94ca 0xa7405e4331898a 0xbc205ec16d156e 0x202214ec629181a)) (q (w 0xd43c742f182f6 0x4fe09f882c866f 0xce62cb84cf0cbd 0x21c2124c6190491) (w 0x3cc025415182a2 0x2604378404b986a 0x1484054852281e7 0xcf60e383148153)))))) (q (q (q (q (q (w 0x1cc414985c50151 0xb842b585f9054e 0xd0e00788848153 0x116420b85bb0e7d) (w 0x105c2dd43559392 0x23f413c81ff014e 0x1e3a13cc34f0d26 0x15842b18181044a)) (q (w 0x8961a7805b05ca 0xa721acc9bb080d 0x206214ec6790c2a 0x4fe0a8813f061a) (w 0x4ea1adca3709f9 0x215209dc74716de 0x20321aec55317ce 0xd7e04688070116))) (q (q (w 0xba442881791be1 0x9640e782431a36 0x22c2dd8853014e 0x23f420b808d0d26) (w 0xd7c30e892d069e 0xafc2f1435f986e 0x12bc1ad801886eb 0xb0452589c901ae)) (q (w 0x4bc1b88a0e8033 0xafc5cd8234825f 0xd6e007885a846b 0x9da01fc03f1031) (w 0x30b209bc353026e 0x2922093c34d024e 0x12bc57e86b709c6 0xaba1a9c61d14ba)))) (q (q (q (w 0x237c1c942af897a 0x11408a4379851a 0x2dec2e5437b821e 0x116c217437d8aca) (w 0xa152c2a512d2 0xe087811506f6 0x202c0a882491085 0x188c53a42498b1e)) (q (w 0xa1453b85ca86ff 0x80611e843b0402 0x80422b80b90b95 0xc743b240b98492) (w 0x9260e781cb1032 0x130418e82c9140d 0x924405884d0ed6 0x13b2124c58f02a2))) (q (q (w 0x10ec142865f06fe 0x2e4124823d0aba 0x1a3c152800301b2 0x27433e8bdb0d3a) (w 0x210432b85c102d2 0x2c606780b08173 0x13043b5820505f5 0x213c314823d93f6)) (q (w 0x21040b480b101b2 0x390c00140b1908a 0x1b5c347869d1302 0x2104067824982d2) (w 0x2c605c884d0162 0x5e60bc851b0001 0x213c314823d1081 0x2134058823d81b2))))) (q (q (q (q (w 0x37d2058c0b9108a 0xdc42e78c1704a6 0xa4c7138599023a 0x158412f86528173) (w 0x3c42e681cf1d46 0xd9c13a83451016 0x283c0b88de9021e 0x2134420829302d2)) (q (w 0x2e4422884d047a 0x1fc04b40b18162 0x430387c48173 0x8242bf81990602) (w 0x4760e782590462 0x40427f857d0dd1 0x43c1dd80b708ee 0x47417480f105ae))) (q (q (w 0x73c12c86ef0982 0x202c0e7861916e2 0x212c0a88259109a 0x2c44208169013a) (w 0xd1412f8a82816f 0x213c38883670786 0x21344258105108a 0x2c642380b1016e)) (q (w 0x2de27b87c502f1 0xd6a058c5290161 0x4060a8825d027e 0x844089816906b5) (w 0x36c4af836d18d2 0x20b407d8c2301ba 0x2ff43fa41058f86 0x97401a84f7016e)))) (q (q (q (w 0x309c4a38cb2816f 0xc5c6b284c5057a 0x43c0f980f101ea 0x73c3e1811506f6) (w 0x6ca08ec169007e 0x13b209fcbfd0b66 0x131424784eb1766 0x321c0d68671078a)) (q (w 0x5420583b51942 0x7cc1d8813f0fea 0x185412e87c30bae 0x47406c8881007e) (w 0x2dc43388810cfe 0xc6a08ec169007e 0x38e4088828701ca 0x4741ad4199839e))) (q (q (w 0x2214082803f0332 0x2c400781510202 0x4760c08c088163 0x2c41a688cf1262) (w 0xafc0a8807904ba 0x20c0758216835b 0x20e0b686ef0002 0x1c2c3b5807f1dd6)) (q (w 0x1e4405834d0486 0x3ae0a880b1035a 0x233a082c1051099 0x219c440818d0942) (w 0x41401f80b70332 0x3ac4268101110a 0x12a058c0b102a2 0xbe440382bf0ff2))))))) (q (q (q (q (q (q (w 0x2de23483228097 0x196c2768c8d09d5 0x5dc50785fd0c46 0x222c0658cc703d2) (w 0x45402281430586 0x57c39581e3021e 0x6042f0404582d2 0x32e3de88c31086)) (q (w 0x1e4423804b0161 0x15fc444404b82a2 0xeec54b8c8706c6 0x77400080f11096) (w 0x19c26086ef0226 0x36406d868d0086 0x5a4022815f11b2 0x210440e884702a2))) (q (q (w 0x2c4025880b03c2 0x26fa022c15100f2 0x212c4ce8de91d0a 0xbf4420867902d2) (w 0x207406580dd01b6 0x12e03c884f108e 0x97c036815d0ed5 0x5a44df8115068a)) (q (w 0xb740ae87f680cf 0x26fc033834504be 0x345c425884102d2 0x1e4427804b1016) (w 0x1160a880b1008a 0x13340b482bb0505 0x20e4058835b0097 0x19e022884d10f2)))) (q (q (q (w 0x2cfc0c085e110cd 0x132c3be406d9262 0x309c5e78bcd00e6 0x20e43bc85d51476) (w 0x2c42e08045109a 0x36c1a6820c80e7 0x2fc4036895f06d2 0x21e441c80fb1846)) (q (w 0x8ba036c16911b2 0x170403989bf068a 0xfc0b48067110a 0x544022884d00da) (w 0xe2444b40678162 0x1a34365821d038a 0xd443381891116 0x236403680671102))) (q (q (w 0x54405881690e0e 0x11442688791072 0x116022884d06b6 0x8d2033c5d7108d) (w 0x30d40938395068e 0xbe4403884706de 0x13cc58982aa80db 0x40c03482c31c8e)) (q (w 0x1c1435e86c70006 0x1b5c369869d0d1e 0x26bc087811506f6 0xc62001c169019e) (w 0x1efc03640699b66 0x20a036c16919d2 0x1dac021831d0462 0x20745ed82a50d1a))))) (q (q (q (q (w 0x1a40384073801e 0x2a2434686970226 0xd442181a30caa 0x37406d80731096) (w 0x5a4097800301b2 0x2074377807d00da 0x114036803f001e 0xd1c1ba400380ce)) (q (w 0x2e6c17c8807069a 0xda41ba4069857e 0xe641ca8931048a 0x201c0b4828f00d2) (w 0x1a615f8b9b05f2 0x9940f282eb1085 0x213c31481690492 0x1a40b480cf135e))) (q (q (w 0x279a036c00f0982 0x5b418e80b704ce 0x364039c07f0762 0x18a44fd876b00da) (w 0xbb4425800f109e 0xfc007884f0982 0x114001806700d2 0x114c07682008007)) (q (w 0x26fc2e7834d08ae 0x57c38282a10b22 0x62401a815480db 0x12c03681fb1096) (w 0x1b6033816904b6 0x11403687c31039 0x9d412b406d8006 0xd141a683471302)))) (q (q (q (w 0x212c15089bf072e 0x1304405884f05da 0x5a40338069001e 0xe022800300da) (w 0x1bec5a988370a01 0x19e2798db305ba 0x4541bd80f5061d 0xc0a9406d821e)) (q (w 0xd444d83ec8007 0x163c03e83c501de 0x3264377890d1102 0x206422884710442) (w 0x19ec06484ed029e 0x21e441c816900d2 0xc42684cd0cae 0x21e40254083808a))) (q (q (w 0xc42680831072 0x2041c00310b6 0x8c0b6841f0122 0x3094346828b0ef2) (w 0x7cc4c086d7141e 0x20e444288190dde 0xdec4d780cf10f2 0x5a408780f501e2)) (q (w 0x92c2214023909a 0x283c433856110ae 0x165414981e50b9a 0x1f40b480230123) (w 0x21e403488190dde 0x79403686d68047 0xd405c88670ef2 0x33c4d780231102)))))) (q (q (q (q (q (w 0x20e442683b102d2 0x1b5a011c88510f2 0x4021868d0132 0x21e441c88670102) (w 0xccc15b81128087 0x1b5c6598ddb0582 0x1a341e189b10d8a 0x13cc0d180670caa)) (q (w 0x1a40b488390086 0x36c06e80d910f2 0xa6c0b840438b82 0x2440214067869a) (w 0x22021c16900ce 0x1b143a281c10b46 0x68c0f28b130caa 0x220401a886709e6))) (q (q (w 0x206437780230086 0x21e441c816900d2 0x1140018083109a 0x24a004c00310b6) (w 0x8e55b800100ea 0x546c081290001 0xd140b6814d050e 0x43c111877901e2)) (q (w 0x10e37783b101a2 0xb0444089030501 0x21e46d98377137e 0x5c416e81ec80cf) (w 0x87403381b5051a 0x36c32a868d0dd6 0x78438388d90086 0x21e441c81f302d2)))) (q (q (q (w 0x246818819110a 0xc041884d008a 0x286a001c00310b6 0x223c475816f0042) (w 0x14a40454009947e 0x472010c003011a 0xd2c52586211406 0x1efc0ba81128087)) (q (w 0x91410f806112a6 0xc840b881810516 0xc1a782f90dda 0x10c23f404582d2) (w 0x66442581710786 0x202c001834f109e 0x211c422825d008a 0x1a22021c0210a52))) (q (q (w 0x1efc1b480db01a6 0x254c1a7882d09ea 0x1160b48627011a 0x2e407c81670ee1) (w 0xec4070886f0246 0x234414887301a6 0x5a4313834f02e2 0x1f40084067808a)) (q (w 0x97440d81cf0dde 0x109c04387768023 0x114407c81670392 0x131407084ed0246) (w 0x321c29487b101a6 0x189c0468637076a 0xa2c4a9836702d2 0x52036c34f02e2))))) (q (q (q (q (w 0x1b4041c13f0762 0x1584033825d0022 0x272406c84ad0302 0x260411c80d71496) (w 0xd9c134828b008a 0x254c04681710c4e 0x84021834f02d2 0x92c60540118006)) (q (w 0x23440e808a8043 0x158c58980188087 0x1584010884309e6 0x272406d84b10302) (w 0x207411c80d71496 0x1a413480431302 0x254c04681710c4e 0x44001834f02d2))) (q (q (w 0x30041ae808a8033 0x19e258849c808b 0x13b2036c1810041 0x44a045c4cb05ce) (w 0x33244cf85f71c6a 0x12bc0338cbb0d6a 0x22c06d80dd0962 0x17f2048c08d02d2)) (q (w 0x188404883a10746 0x2604160823901ae 0x5c4313806904d2 0xd3c0b48953011a) (w 0xc0088019008a 0x420e80528023 0x121428d8ca10c22 0x3e41e640198772)))) (q (q (q (w 0x134423886a3091e 0x1cac259806987ea 0x7fc6fc85690e0a 0x246046834f11fa) (w 0x2b40b680870271 0x2dc04180850fea 0x46403f84411dd6 0x19fc3b6825d0706)) (q (w 0x244429885d101a 0xd3c4d885c10c6e 0x2340cd81a8810f 0x33c05440918b82) (w 0x16e046834f00b6 0xfb400c83250001 0x24e12583b90102 0x158c50181e71b59))) (q (q (w 0x24c42880e7149a 0x1bbc30b807f016e 0x20343b683830762 0x16c06c882110ba) (w 0x23431b80870122 0x16e1a789b10b82 0x31a41a085f318dd 0x13d415f808d03b2)) (q (w 0x164c379408786da 0xdd40518e7d052e 0x135c06d80870166 0xda41b6895f001a) (w 0x13d461180fb082a 0xd3c02d82bf0dda 0x33c44b7405b811a 0x4dc1708c9f0bf6)))))))) (q (q (q (q (q (q (q (w 0x2164349836b06be 0x5ec30e808d1042 0xd3c47e81ff082e 0x2e4024408780b6) (w 0x233c06d86890127 0x10541b483b1001a 0x203415f8c2301f6 0x216401a88510332)) (q (w 0x21c429882110ba 0x4402d808d069e 0xf8c3f9400d8006 0x315a043c3f709a2) (w 0x21c35b8cbb0016 0x17e4161818f0d8a 0xb8417286cf027a 0x4d404680cf026e))) (q (q (w 0x7fc20b817d186e 0x1db2005c34f11fa 0x16ec24b827b0172 0x2c41088590d42) (w 0x23f40ff817d082e 0x2e02d808d069e 0x1ad414b841703b5 0x9fc0d182c11392)) (q (w 0xec405c80490d12 0x20841a780dd01b6 0x2144279827d011a 0x2c42e8859006a) (w 0xc008805b001a 0xe541d88092810f 0x9f40438415054e 0x216401a885109e6)))) (q (q (q (w 0x16c006800b10ba 0xc1a78011011a 0x2c00888408017 0x3602188408017) (w 0x2724256818100b9 0xa008c0d71496 0xd3c178400d801a 0x18741a08af90087)) (q (w 0x2be409b804280b7 0x1a8c67886a08087 0x57c10581090bf6 0x26fc086827880bb) (w 0x172043c34f0122 0x5ec1aa84170b76 0x18741a788fd125a 0x10e1ae804280bb))) (q (q (w 0xd74021804500b9 0x30441ae80868087 0x3044021835d00b6 0x34608835d0096) (w 0xcfa006c00b0006 0x254c0b8801d0c4e 0x624525834f02d2 0x212c42380351086)) (q (w 0x11620988d28087 0x3714158832d01ba 0x6240e885630b8e 0x295c021404b94b2) (w 0x3400580031082 0x61c0de86948087 0x227c126877c80b7 0x17ec16180f10d22))))) (q (q (q (q (w 0x26cc170835904e2 0xa841a78af904ee 0x16e1a7805a80bb 0xd3c42888250551) (w 0x60c0b48290810f 0x21c01a883510b2 0x2c001863700b6 0x21e001808d0086)) (q (w 0x440f8826d01e5 0xee402e80d9021a 0x208442e88510c2e 0x101c52b81e1101a) (w 0xd3c150801d137e 0x10c006804b066a 0x2e001800b010e 0x2a006c0b70045))) (q (q (w 0x1e2c001c003011a 0x76001878c8017 0xc34011cb5f0f09 0x1e43cc80ef003a) (w 0x1a021c0030016 0xafc0018793119e 0xcdc0cc80078f0a 0x1e43cc80430f36)) (q (w 0x10e001800b0a32 0x1e1c1a7835311f9 0x93c01d80030f26 0x2d4279861d0456) (w 0xc0218791066e 0x12e00e800b099a 0x1884354802d0249 0xa9c4c0870d1496)))) (q (q (q (w 0xe5405d83910f8e 0x2e43ad80490116 0x13cc13e87930762 0xd3c0218791066e) (w 0x12c3cd80b50f0e 0xbe4005801d0006 0x6c403e821a805b 0x2c8407f81810182)) (q (w 0x1e4c190834f0dda 0x212405a833701de 0x1e44005802d0f0a 0x2ba016c0030086) (w 0x1074211817900ee 0x13dc1dc850f1246 0x10e12e8637005a 0x1ec40ac84c50531))) (q (q (w 0x2f2c30d85f30962 0x1e6c112892d1b5a 0x18dc3c981d5061a 0x1e5c2b1866504ba) (w 0x10c3c7800b005a 0x932025c01d0006 0x12c40a38d9903d6 0x19243fe802f0be6)) (q (w 0x1e4c47d89311406 0x1e3c3cb85630cca 0x12c003402f8006 0x146400180430f1e) (w 0x13a42c78984800f 0x12c422b837d044e 0x1404332818f028e 0x1e4c2798563087a)))))) (q (q (q (q (q (w 0x10e30b800303aa 0x36b46da856100d9 0x3640408019095a 0x75431b834f0572) (w 0x1e3c1dc824b0c2e 0x2245db879b0086 0x2c0038791003a 0x1e001802d0f2e)) (q (w 0x6627d834f005d 0x1e1400c87930325 0xb400e8003000e 0xc00580b50016) (w 0xc02d80b4800f 0x1e5c19b80070016 0x2b8402240198006 0x74446e82b10f56))) (q (q (w 0x1e4c52c85631b8a 0x640058003016a 0xc44287402d800e 0x1e3c29e84f70772) (w 0x2d4003882f005a 0xde2016c0030016 0x4409089810792 0xa9c19880d91aa2)) (q (w 0x1bc41a7867f0296 0x18dc2e087930542 0x1e6c0ea82f9066a 0x1e3c1dc801d176e) (w 0x2d4016879103fa 0xc00380190016 0x4400287848023 0x1e1c00e8007016a)))) (q (q (q (w 0xc00c800b0f26 0x17c05080148007 0xc1b08888800b 0x27411b8a9e800f) (w 0x2e001836f0e72 0x16440448c99029d 0x5c0a880351102 0x20e42668ce9007e)) (q (w 0x21343cc816910f2 0x1ca471b40118006 0x6600182cd1162 0x53c718860707d5) (w 0xee412589070cce 0x386c0878025060a 0x5a443c8839037e 0xd433f8011110a))) (q (q (w 0x67c3cc884d01f6 0x17840a8401d8006 0x76001819f003a 0x2a7c10980ab003d) (w 0x2674182818106da 0xbdc507832b004a 0x8641a2810f01b2 0x3ec00e89bf0542)) (q (w 0x5a443c883905f2 0xd4440884d0f32 0x6c43c4401d8006 0x6040d381ed1c6e) (w 0xa841a280650006 0xb3400c826b137e 0xd4440801d007e 0x1e640b48011110a))))) (q (q (q (q (w 0x13c75240118006 0x16c454d8a910606 0xa840d080fb06de 0x46008885a8033) (w 0x7632b800301f9 0x163c2908bd10b95 0x1dac17f807f040e 0x212c00e884f1c92)) (q (w 0x181c2788841001e 0x241c2b085850b06 0x92c0108e311812 0x67c27d80350772) (w 0x7e0018011001e 0xee41258e310025 0x7bc13582cd033e 0xbe40a240138006))) (q (q (w 0xd400e402d8006 0xb400f401d8022 0x14c000402f8022 0x1c17a81a70a16) (w 0xb34260841b0a36 0x231422880030772 0x26fc507834506ce 0x185c31481690542)) (q (w 0xbc01f800f109e 0x7c01a884b003a 0x2104008800f0f16 0x2d7c003c011001e) (w 0x3442008c78d0f16 0xb1464385b5070a 0xec400283bf050e 0x1fc18f401d8006)))) (q (q (q (w 0x106c0b683570136 0x15843cb8e490eb6 0x13ec19b802106ca 0x241c30780070c6e) (w 0x1e34001824b033e 0x106c0b6801c803f 0x19fc3ad87910882 0x201c31b8195004e)) (q (w 0x1e2c3c6879305f2 0x1e5c00380110f36 0xc00f84fb066e 0x7601a884a8023) (w 0x842b088470ff5 0xbe440380070b22 0x302200fc003033e 0x67c27d801f0496))) (q (q (w 0xb8a00fc003003a 0x5b404d807f04c2 0x1584724876b0836 0x18dc2e0802106ca) (w 0x241c307884f000e 0x2104001819f0496 0xbca00fc01d003e 0x283a017c2d101c6)) (q (w 0x5a44188b4b0066 0x187417c880706de 0x10e01a88588067 0x15a022c00716be) (w 0xc0cf823306ae 0x92c7188a428097 0x12c441867f0772 0x1314219851d0bfa))))))) (q (q (q (q (q (q (w 0xaec52d824d0362 0x2bbc16384731852 0x209c06c80610422 0x5a45f88113004a) (w 0x67c17c88070c6e 0x7c02280fb000e 0x7e02180030022 0x17fc384833b03e9)) (q (w 0xb1c2398d53049a 0x44c012821115de 0x5a45f88de90512 0x3ec18282f9100e) (w 0x5cc65040438006 0x1c31b841b0136 0x8448380030c1e 0x67c010c3b90496))) (q (q (w 0x7e00f80030b82 0x2fca017c003005d 0xb8c42285b50a7a 0x60406681a50426) (w 0x98c17b822d0f9e 0x23fc1cc83450836 0xc00e82a10b82 0x740b48840803b)) (q (w 0x4400f82f90432 0x296c1268d82803b 0x1c0c34384731852 0x11607d82f9100e) (w 0x11436980351555 0x2984012870707c2 0x12e00380fb09be 0x2aac00cc01900b1)))) (q (q (q (w 0xbe4403803510b2 0x740258169000e 0x9ca008c01f0022 0x734009401d8006) (w 0x1e1413581bb0f5a 0x443c240138006 0x26fc08581ec803f 0x6c414a82a10836)) (q (w 0x75416680131aca 0xb8a025c003000e 0xd2435b804f84ca 0xa5406389bf0512) (w 0x4c3c3841b0136 0xc3c98007059a 0x1e6c02580f1060a 0x1e443cb8bb70112))) (q (q (w 0x1c00b84fb066e 0x4400f878d0006 0xd401040138f16 0x202a00fc003033e) (w 0xf440b40218022 0x1c4098807006a 0x2034010801f0006 0x6ea00fc0110026)) (q (w 0x86001826b0836 0x2854063828902c1 0x2074422829519ba 0x211c00b80071082) (w 0x13c4c0404b8006 0x213c4df81b70692 0x12c01c82a1018e 0x8400380351096))))) (q (q (q (q (w 0x106c166809b108e 0x12e008801f0006 0x13e5f38a49022d 0xc16681d307b1) (w 0x28bc0b6800c80a7 0xbd41a281710516 0x4640298001034e 0x1bbc16f888305c6)) (q (w 0x5c4378835009e 0xf8420d82cd0136 0x13e00180070072 0x20a460082b31301) (w 0xf40db8349073e 0x19fc02782a1137e 0x5c31b80351556 0x12c003803907c2))) (q (q (w 0x44009801f0042 0x6a442c40138006 0x7b2027c8530336 0xd2417a81810596) (w 0xa844df81b7068a 0xd4555804f10b2 0x5c01c83e10026 0x4400f8021059a)) (q (w 0xc20d80070096 0x4644886b6800f 0xa8c068853912d9 0x5b411d40138006) (w 0x1ec00040178006 0xc177401f80ea 0xd600182f28043 0x106a025c00305e9)))) (q (q (q (w 0xc074404f8006 0x16600182d080a7 0xb3202dc0030321 0xc167405d8006) (w 0x19600182c480bf 0x1b42036c0030c95 0xc35940758006 0x1e60018af280ef)) (q (w 0x2bba03dc003153d 0xc59a40818006 0x22600183f0810f 0x1c7a046c00305a9) (w 0xc2dc40918006 0x26600182d88127 0x83a04dc00305b5 0xc3d140a18006))) (q (q (w 0x2a600182e28147 0x1eea055c0030f9d 0xc1ab40ad8006 0x2c6001823e815f) (w 0xe2059c0030339 0xc13540398006 0x30600181968177 0x5fa00dc0030035)) (q (w 0xc14a40cb8006 0xe001803c819f 0x1b9201ec05f0481 0x1b6c35286910056) (w 0x22423a870f093e 0x3362015c00702d2 0x2b2427981c310fe 0xdcc0528b2f0056)))))) (q (q (q (q (q (w 0x91c03d8625154a 0x2a4455188eb01ee 0xcc507826f072a 0x202c421884706de) (w 0x1e2c403808902d2 0x2015c841000e 0xd2019c0ad0126 0xca029c0530166)) (q (w 0xc4c0e381cd056a 0x2ec02e801b05be 0x1f40b6806e8037 0x47c377808d0ed6) (w 0x6c426861d165e 0x22405d805305ae 0x195c40e884b0f16 0xac01c884700ba))) (q (q (w 0x22015c841000e 0x262b18b4f1a92 0x37a40058c1f0139 0x2843cc400b825a) (w 0x210c42380090067 0x2a02fc00706de 0xdbc02f808902d2 0x170433e880b108e)) (q (w 0x1c01588070cae 0xdc4193400b9082 0x2f644b08a490672 0x6c426861d0012) (w 0x22405d805305ae 0x210c42080390f16 0x2c02e8847103a 0x2d4004c0070056)))) (q (q (q (w 0x6e0eb80088017 0x2fc065803d0119 0x1c74582402b84b2 0x8ac01d80a702b6) (w 0x28041b585530b36 0x187426684f3111e 0xf600387870f1e 0x17405d81d50629)) (q (w 0x1e443c281cf0c32 0x6c004800b007a 0x2ec0e38724807b 0x38dc037c08d00bf) (w 0x2ec02e800f00a6 0x24e004801b007e 0x13b408f84af15c9 0x30441ae8b2f1616))) (q (q (w 0x2426681690076 0xf6049803d0c3a 0x1e204ecce90011 0xa5c247851f030a) (w 0x133423888eb1932 0x5a40a7407989e6 0x20ec4ed8686814b 0x188c64c80790276)) (q (w 0x3245858ca3014a 0x96c38382bb164e 0x133443388791072 0x2203cc00702d2) (w 0x2c6748079001e 0x27a005c03d0012 0x187401d824f07c2 0xe4011403b899a))))) (q (q (q (q (w 0x1e1c004835d0076 0xea011c00b007a 0x5a40048c1106ba 0x2e005803d0046) (w 0xca011c06d0355 0x2c2e0867d013a 0x55443340338cae 0x884034403b800e)) (q (w 0x32434280a50e02 0x20e43838adb0576 0x13341508b230076 0xe404980b50142) (w 0x195c00585c10cfa 0xce0048033007e 0x3344563866503bd 0x1e1c30e84cd007b))) (q (q (w 0x4ac42f40698ac6 0x24402e8a29011a 0x1b600384cd101e 0x18dc2668ac30079) (w 0xf600385630c3a 0x2c004801b00da 0x1c3c7401b8066 0xa034c06900db)) (q (w 0xf4003882510c2 0x2c004801b00d2 0xd6c004400b8066 0x34dc026401b8016) (w 0x3ec1b785b105a6 0x24005878d10a2 0x37c40374033800e 0x2c02e80bb00a6)))) (q (q (q (w 0x17f4238883e807b 0x1a3403a818b15b6 0x11cc06a810e809b 0x13cc0be804d01ea) (w 0x1b5c3c687071042 0x187468d825b0da6 0xe4524885510a2 0x1c004800b101a)) (q (w 0x296c12683cc809b 0x1a638380f508e6 0x1a4346801d011d 0x1b5c382804d18a6) (w 0x292401e825b0e0e 0x346c019880d0072 0x2154410878d10a2 0x24005801b0c3a))) (q (q (w 0x940224033800e 0x30ca022c0fb133a 0x1c9c1138ac10bf2 0x1e3407d86a30656) (w 0x2b1c66888551042 0xcc00485631c2a 0x6c30e800b10a2 0x1c1c6294069800e)) (q (w 0x352401c818103da 0x12c150804d018e 0x1a4406805d007a 0x2b1c70a804f068a) (w 0x187442a80090f1a 0x214400d80330ac6 0x17a004c0070016 0x14c04686ef020e))))))))) (q (q (q (q (q (q (q (w 0xd2005c0bb00ba 0x16a00dc0070046 0x42011c68b0d72 0x11cc3b7824d0f8e) (w 0x84404083b1012e 0x44c530802500c2 0x5a45f48bf109be 0x210c43080fb10d2)) (q (w 0x1c4288009000e 0x219402188508023 0x210c01d806d0022 0x460038807101e) (w 0xce0048cdf13dd 0xc1a01ec0b50f15 0xc24157801509b6 0x5637b867900ee))) (q (q (w 0x27ec3b5804f00e5 0x213c31480151096 0x136426800902a6 0x1de42fe854f0261) (w 0x20405c82c708e6 0x5a444283b1029e 0x945f888810012 0x51a029c0fb02d2)) (q (w 0x2c6c73e805b881a 0x14c64b84030046 0x2c4c137802506d2 0x13cc0b4830503ca) (w 0x3ec0df85d7001e 0x13401f800f10b6 0x13601e8011100e 0x1daa029c0090281)))) (q (q (q (w 0x14c05c86cf1122 0x213c1d888471096 0xa40a340538012 0x2b0414486651662) (w 0x79442380530ac6 0x13cc0b48b130346 0x202c026816914c2 0xa642080110f16)) (q (w 0x1e6a029c36d1dfd 0x18c35b405f8012 0x1e52031c4af00ce 0x1f1c03184eb15fe) (w 0x13cc53081e51626 0x2e43ad804900c7 0x17c3cb87930762 0x8c22b8e7c80d3))) (q (q (w 0x35243c98031028e 0x2b045888e1d0cca 0x13cc0348563149a 0x4402688070f1a) (w 0x5ac03140698052 0x1a6034878480c7 0x1a7c34c806707dd 0x11cc6a9806300e2)) (q (w 0x44c0128081058e 0x5a45898bf103ca 0x18e0df80fb09e6 0x362c01186fb02ad) (w 0x209c0f28113004a 0x1db4024889114c2 0x217442a83b10172 0x201c03180fb10b2))))) (q (q (q (q (w 0x1e7466740498012 0x258473e86490c3e 0x158c6a4802306a2 0x293470e803110aa) (w 0x1242b18ac11622 0x8e403806309e6 0x1b343a581c10065 0x1f1c5f483f90e12)) (q (w 0x201c40b80b90eca 0xc2a019c1691026 0x2b0458882890cca 0x13cc58980330ac6) (w 0x204c0b481e50346 0x24011881b0762 0x1340348023101a 0x1e2a008c0290022))) (q (q (w 0x71c0464023801e 0x7543cd8617062a 0xf4004805d0176 0x1741c0833c8053) (w 0x42019c6170176 0x174046400b8016 0x213a008c0330176 0x95404040338012)) (q (w 0x220c030804700ae 0x10c5f88113004a 0x13c057885d02d2 0x3c44280fb019a) (w 0x224436940498012 0x17c12e8048809b 0x2c40d88730066 0x26a019c009100e)))) (q (q (q (w 0x1266aa8e39050e 0x7dc0e580650095 0x13c02c84790092 0x8a40e440618222) (w 0x13fc057804100ae 0x1f400080b30776 0x1c027811100c2 0x81404280a88003)) (q (w 0x1d6a020c07f016e 0x1e5c02bc04102c6 0x1e4400783b10002 0x1e42030c00b0f1a) (w 0x7e402440638016 0x4440d78479005e 0x15a015c0090056 0xac3cb878d0762))) (q (q (w 0x1e14030800b00c6 0xaa017c0330f16 0x61d8829d0002 0x158c128836900f5) (w 0x212c72488d11362 0x1043b580530002 0x210c42381690762 0x21040058845000e)) (q (w 0xae019880b005e 0x11c06f804d0ee1 0x298426f80250172 0xec40b4886f0226) (w 0x54443588530086 0xf146aa404981f6 0x131463f84950362 0x10ca026c0fb0292)))))) (q (q (q (q (q (w 0x11cc52d8c29049a 0x9441380470102 0x3ec0b48bf10226 0xec4020876c808f) (w 0x201c1ad885502ca 0x974026804710b2 0x102023c8070092 0x203472487650762)) (q (w 0x1c0008817129a 0x2c0238811007e 0x601780330056 0x46004801110e5) (w 0x33406c83450095 0x3c401c810f072a 0x73c6a28be306ce 0xa400880bb00ba))) (q (q (w 0xa600480010016 0xd410a805101c9 0xa444980c10042 0x440e78d4517c6) (w 0x405d805d0016 0x5442540018012 0x2c00a811a8017 0x6a005c05f0f32)) (q (w 0x5c55b801f00b2 0x4604c846d02da 0x1e4c3c581950eb6 0x402787870432) (w 0x1e3402f800b0f2e 0x9b448a400b8f0a 0xd1400ac9810096 0xa7c43d869b0652)))) (q (q (q (w 0x5a00dc0090002 0x1d6c00bc46d003e 0xf8402786ef0036 0x1e4c3cb80b5019e) (w 0x17417c878d0f16 0x2e000805f0016 0x137c02283e10da5 0x22407d816914c2)) (q (w 0x221400fc0070002 0x24044887d001e 0x8600580070002 0x254156846d0179) (w 0x12c00d80650ef6 0x5a41f086ef009e 0x21f4044800f110a 0x2440d805d1106))) (q (q (w 0x2c01080070002 0x2442e8009019a 0x6e400f8d708037 0x30c6a983c50362) (w 0x204163847314b6 0x5a45f88707004a 0x1c000808901f6 0x4044800f100e)) (q (w 0x35440434021800e 0x4068896d053e 0xa400887648053 0x8410c81690e0e) (w 0x40448807009e 0x8600d800b000e 0x1db2015ceb30001 0x3ec10c802b0022))))) (q (q (q (q (w 0x13c000880d1082 0x46005801b0042 0x205c425801f0235 0x2c008885910ea) (w 0xa400b87788023 0x3c0b487070dde 0x7e00380010112 0x1a3424682b30dad)) (q (w 0x19c03584eb1602 0x22c00e832f022a 0x5a41f087070406 0x1c000808901ea) (w 0xed42338580803b 0x4fc04180a9050e 0xe0c02e85411672 0xa400b87708043))) (q (q (w 0x1b240d8801d0042 0x1c1c02e80f10dde 0x6c00f808902d2 0x7600380010016) (w 0x19c010c79d09dd 0x17f4310843b0d6e 0x354c1f084f303ca 0x12c4010402f8002)) (q (w 0x866a9802f19e6 0x843b7809900a9 0x11cc0628a5b049a 0x43c4b680250102) (w 0x6c00f801d17d2 0x2c04481690e0e 0x442948001000e 0xd141a48014803b)))) (q (q (q (w 0x341458a0f0732 0x1bbc1d8877702da 0xf843838029009e 0x20d443a811b02d2) (w 0xbe400d8089003a 0x4005801100ba 0x21a006c0070012 0x3a0c14f802b15b6)) (q (w 0x6c37780170eda 0x214438388591042 0x3442080110072 0x2e00380010016) (w 0x17c04480430685 0x1c00080090016 0x36004885d1036 0x28c00284e70831))) (q (q (w 0x24bc027816d0882 0x1e443c782190eb6 0x1e6401381950542 0x1e344038a85001e) (w 0x1e143c580070002 0x303a006c00d0016 0x5b400280b10156 0xd141b3877901b2)) (q (w 0x3ec2f6810f0cfe 0xb40018171141e 0xa842e0808902d2 0x1c5428219100e) (w 0x641ad40058002 0x2a1440380051082 0xc40540058002 0x2a14002880d007e))))))) (q (q (q (q (w 0x16a002c001100e 0x2c4449786650062 0x1e2c5268563087a 0x8c3cc8a850f1e) (w 0x4003800b0542 0x387c13a81328023 0xe5c2b183490b9a 0xf403689bf07c2)) (q (w 0x2c150878d0022 0x4004800d0072 0x21f40018342801b 0x40048089107a) (w 0x34005885d000e 0x22442040118012 0x260200ac001000e 0xca427981e50a5a))) (q (q (w 0x8bc3bc40178012 0xd6c00b81510026 0xe5c17c85c10076 0x26fc1a28a850542) (w 0x4400280390e0e 0x2c00a800f1586 0x4e0038001001a 0xc063803710a1)) (q (w 0xe5c1948a8505f2 0x5401c89bf0542 0x4c00380090002 0x1400a800f1586) (w 0x1c008800d0016 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h64 h78 h79 h96 h100 h106 h108 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u108 (R u106 (R u100 Z2251 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2264 100) 106) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2736124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4046,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1022,(R u101 Z1894 101),(R u121 Z2936 121)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4163,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1166 85),(R u108 (R u106 Z2156 106) 108),Z3317⟩,⟨(R Z533 u15 15),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3644⟩,⟨Z883,Z1597,Z2795,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4085 u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1044 21),(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨(R Z375 u136 136),(R u32 Z1200 32),(R u37 Z2290 37),Z3380⟩,⟨(R u78 Z700 78),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3697⟩,⟨Z925,(R u37 (R u1 Z1677 1) 37),Z2829,Z3983⟩⟩,⟨⟨⟨Z87,(R (R Z4124 u107 107) u112 112),Z87,Z87⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z406,(R u57 Z1242 57),(R u106 (R u78 Z2374 78) 106),Z3496⟩,⟨(R u79 Z754 79),(R u85 Z1493 85),(R u100 Z2679 100),Z3817⟩,⟨Z957,(R u106 Z1756 106),Z2859,Z4005⟩⟩,⟨⟨⟨Z141,Z4142,Z141,Z141⟩,(R u85 Z1111 85),(R u100 Z2043 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z484 u14 14) u42 42),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2437,Z3557⟩,⟨(R u79 Z776 79),(R u78 Z1545 78),Z2753,Z3900⟩,⟨Z989,(R u108 (R u100 Z1855 100) 108),Z2902,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4052,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1027,(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121)⟩,⟨(R u78 Z290 78),Z1180,Z2183,Z3322⟩,⟨Z566,Z1374,Z2574,Z3661⟩,⟨Z898,(R u32 Z1608 32),Z2802,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4089,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1050 21),Z1958,(R u121 Z3132 121)⟩,⟨Z382,Z1214,(R u101 Z2317 101),Z3415⟩,⟨(R u78 Z707 78),(R u21 Z1449 21),(R (R Z2620 u59 59) u179 179),Z3746⟩,⟨Z930,(R u101 (R u65 Z1703 65) 101),Z2838,Z3989⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4128 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u101 Z1997 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z420 1),(R u57 Z1254 57),Z2385,Z3503⟩,⟨(R u79 Z762 79),(R u32 Z1504 32),Z2686,Z3823⟩,⟨Z968,Z1785,Z2875,Z4009⟩⟩,⟨⟨⟨Z152,Z4147,Z152,Z152⟩,(R u21 Z1131 21),(R u100 Z2050 100),Z3246⟩,⟨(R u78 Z502 78),Z1325,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3602⟩,⟨(R u32 Z796 32),(R u32 Z1554 32),Z2767,Z3905⟩,⟨Z1001,(R u108 (R u100 Z1862 100) 108),Z2908,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4058,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1032,(R u37 Z1908 37),(R u121 Z2944 121)⟩,⟨(R u79 Z331 79),(R u32 Z1190 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3327⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1387,(R Z2589 u122 122),Z3668⟩,⟨Z904,(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2811,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4093,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1060 85),(R u37 Z1969 37),(R u121 Z3144 121)⟩,⟨Z395,Z1221,Z2343,Z3424⟩,⟨(R u78 Z714 78),(R u21 Z1458 21),Z2642,Z3752⟩,⟨Z936,(R (R Z1733 u36 36) u42 42),Z2842,(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4133 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1085 21),Z2011,(R Z3207 u122 122)⟩,⟨(R u65 Z437 65),(R u121 Z1271 121),Z2394,Z3519⟩,⟨(R u79 Z767 79),(R u32 Z1515 32),(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨Z972,(R u100 Z1798 100),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4015⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4152,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1142 21),(R u57 Z2076 57),Z3260⟩,⟨Z512,(R Z1337 u122 122),Z2488,Z3612⟩,⟨(R u21 (R u1 Z836 1) 21),(R u32 Z1562 32),Z2776,Z3911⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1875 37),(R u57 Z2923 57),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,(R u37 Z1914 37),(R u121 Z3040 121)⟩,⟨(R u79 Z344 79),(R u32 Z1196 32),(R u37 Z2278 37),Z3353⟩,⟨(R u79 (R u78 Z647 78) 79),Z1391,Z2594,Z3691⟩,⟨Z921,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2815,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),(R u37 Z1973 37),Z3166⟩,⟨Z402,(R Z1230 u96 96),(R u106 (R u78 Z2362 78) 106),Z3488⟩,⟨(R u78 Z721 78),(R u85 Z1481 85),Z2646,Z3810⟩,⟨Z945,(R u106 (R u100 Z1752 100) 106),Z2852,Z4001⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4137 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),Z2026,Z3225⟩,⟨Z459,Z1293,(R Z2408 u15 15),Z3525⟩,⟨(R u79 Z772 79),Z1533,(R u101 (R u85 Z2736 85) 101),Z3872⟩,⟨Z982,(R u108 (R u100 Z1846 100) 108),Z2896,Z4020⟩⟩,⟨⟨⟨Z179,Z4158,Z179,Z179⟩,(R u85 Z1156 85),(R u121 (R u106 Z2100 106) 121),Z3292⟩,⟨Z521,Z1341,Z2537,Z3635⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1591 79),Z2791,Z3916⟩,⟨Z1018,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4048,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1023,(R u101 Z1896 101),(R u121 Z2937 121)⟩,⟨⟨(R u78 Z284 78),Z4164,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1168 85),(R u108 (R u106 Z2158 106) 108),Z3318⟩,⟨(R Z538 u15 15),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3645⟩,⟨Z894,(R u79 Z1598 79),Z2796,(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4086 u112 112),Z35,Z35⟩,(R u21 Z1045 21),(R u101 Z1939 101),(R u57 Z3117 57)⟩,⟨(R Z377 u136 136),Z1201,(R u37 Z2291 37),Z3384⟩,⟨(R u78 Z702 78),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3703⟩,⟨Z926,(R u37 (R u1 Z1678 1) 37),Z2830,Z3984⟩⟩,⟨⟨⟨Z88,(R Z4125 u107 107),Z88,Z88⟩,Z1076,(R u101 Z1987 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z408 1),(R u57 Z1245 57),(R u78 Z2375 78),Z3498⟩,⟨(R u79 Z755 79),Z1496,Z2680,Z3818⟩,⟨Z959,(R u106 Z1758 106),Z2862,Z4006⟩⟩,⟨⟨⟨Z146,Z4143,Z146,Z146⟩,(R u85 Z1112 85),(R u100 Z2044 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z491 78),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2439,Z3559⟩,⟨Z777,(R u78 Z1546 78),Z2764,Z3901⟩,⟨Z990,(R u108 (R u100 Z1858 100) 108),Z2903,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4055 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1028,Z1905,(R u121 Z2941 121)⟩,⟨(R u78 Z291 78),Z1182,Z2185,Z3323⟩,⟨Z567,Z1375,Z2580,Z3663⟩,⟨Z899,(R u32 Z1609 32),Z2803,(R (R Z3930 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4090,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1052 21),(R u37 Z1959 37),(R u121 Z3137 121)⟩,⟨Z385,Z1215,Z2325,Z3417⟩,⟨(R u78 Z708 78),(R u21 Z1452 21),Z2639,Z3747⟩,⟨Z932,(R u101 (R u65 Z1704 65) 101),Z2839,Z3990⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4129 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),(R u101 Z1998 101),Z3198⟩,⟨(R u1 Z421 1),Z1256,Z2387,Z3505⟩,⟨(R u79 Z763 79),Z1507,(R u100 Z2689 100),Z3824⟩,⟨Z969,(R Z1787 u36 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4010⟩⟩,⟨⟨⟨Z155,Z4148,Z155,Z155⟩,(R u21 Z1133 21),Z2053,Z3252⟩,⟨(R u106 (R u78 Z503 78) 106),Z1328,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3608⟩,⟨(R u32 Z797 32),(R u32 Z1557 32),Z2768,(R Z3908 u107 107)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u108 (R u100 Z1864 100) 108),Z2909,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1033,(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z333,(R u32 Z1191 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3328⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1388,(R Z2591 u122 122),Z3670⟩,⟨Z906,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2812,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4094,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1061 85),(R u37 Z1970 37),(R u121 Z3150 121)⟩,⟨Z396,Z1224,(R (R Z2351 u14 14) u42 42),Z3425⟩,⟨(R u78 Z718 78),(R u21 Z1462 21),Z2643,Z3756⟩,⟨Z941,(R (R Z1734 u36 36) u42 42),Z2849,(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4134 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),Z2019,(R Z3209 u122 122)⟩,⟨(R u65 Z441 65),(R u121 Z1274 121),Z2399,Z3521⟩,⟨(R u79 Z768 79),Z1518,(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨Z979,(R u100 Z1801 100),Z2887,Z4016⟩⟩,⟨⟨⟨Z173,Z4153,Z173,Z173⟩,(R u21 Z1143 21),(R u57 Z2080 57),Z3261⟩,⟨Z515,(R Z1338 u122 122),(R u57 Z2490 57),Z3613⟩,⟨(R u21 (R u1 Z842 1) 21),Z1566,Z2777,Z3912⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1876 37),(R u57 Z2924 57),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4064,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R u101 Z1933 101),Z3105⟩,⟨(R u79 Z346 79),(R u32 Z1197 32),(R u37 Z2281 37),Z3355⟩,⟨(R u79 (R u78 Z648 78) 79),Z1392,Z2606,Z3692⟩,⟨Z922,Z1659,Z2823,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u37 Z1974 37),Z3167⟩,⟨Z403,(R Z1232 u96 96),(R u78 Z2365 78),Z3489⟩,⟨(R u78 Z722 78),(R u85 Z1482 85),Z2674,Z3811⟩,⟨Z946,(R u106 (R u100 Z1753 100) 106),Z2855,Z4002⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4139 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1107 85),Z2031,Z3227⟩,⟨Z462,Z1296,(R u79 Z2424 79),Z3545⟩,⟨(R u79 Z773 79),(R u78 Z1536 78),(R u101 (R u85 Z2742 85) 101),(R Z3895 u76 76)⟩,⟨Z983,(R u100 Z1847 100),Z2899,Z4021⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4159,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1157 85),(R u108 (R u106 Z2144 106) 108),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨Z522,Z1358,Z2541,Z3639⟩,⟨(R u85 (R u65 Z868 65) 85),Z1592,Z2792,Z3917⟩,⟨Z1019,(R u101 Z1889 101),(R u57 Z2928 57),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4049,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1024,(R u101 Z1898 101),(R u121 Z2938 121)⟩,⟨⟨(R u78 Z287 78),Z4167,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1170 85),(R (R u106 Z2168 106) u122 122),Z3319⟩,⟨(R u79 Z550 79),Z1369,(R (R Z2566 u58 58) u178 178),Z3649⟩,⟨Z896,(R u79 Z1599 79),Z2797,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4087,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1046 21),(R u101 Z1941 101),(R u57 Z3118 57)⟩,⟨(R Z378 u136 136),(R u32 Z1202 32),(R u101 Z2304 101),Z3390⟩,⟨(R u78 Z705 78),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3706⟩,⟨Z927,(R u101 (R u65 Z1692 65) 101),Z2832,Z3985⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4126 u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u101 Z1995 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z414 1),(R u57 Z1248 57),Z2382,Z3500⟩,⟨(R u79 Z757 79),Z1500,(R u100 Z2683 100),Z3820⟩,⟨Z962,Z1765,Z2863,Z4007⟩⟩,⟨⟨⟨Z147,Z4144,Z147,Z147⟩,Z1129,Z2047,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u106 (R u78 Z492 78) 106),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2444,Z3560⟩,⟨(R u32 Z794 32),(R Z1548 u96 96),Z2765,Z3902⟩,⟨Z992,(R u108 (R u100 Z1859 100) 108),Z2906,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4056 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1029,(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨(R u78 Z293 78),(R u32 Z1187 32),Z2188,Z3325⟩,⟨Z576,Z1377,Z2586,Z3665⟩,⟨Z901,(R u32 Z1614 32),Z2804,(R (R Z3931 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4091,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1057 21),(R u37 Z1960 37),(R u121 Z3138 121)⟩,⟨Z391,Z1218,Z2329,Z3418⟩,⟨(R u78 Z712 78),(R u21 Z1455 21),Z2640,Z3749⟩,⟨Z933,Z1712,Z2840,Z3991⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4131 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),(R u101 Z2000 101),(R Z3205 u122 122)⟩,⟨(R Z429 u137 137),(R u121 Z1265 121),Z2388,Z3506⟩,⟨(R u79 Z764 79),(R u32 Z1511 32),(R u100 Z2692 100),Z3825⟩,⟨Z970,(R Z1788 u36 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4013⟩⟩,⟨⟨⟨Z158,Z4149,Z158,Z158⟩,(R u21 Z1140 21),(R u100 Z2056 100),Z3258⟩,⟨(R u106 (R u78 Z504 78) 106),Z1331,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3610⟩,⟨(R u79 (R u78 Z805 78) 79),(R u32 Z1558 32),Z2770,(R Z3909 u112 112)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z1867 100),Z2910,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4060,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1036,(R u37 Z1911 37),(R u121 Z3036 121)⟩,⟨(R u79 Z334 79),Z1192,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3351⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1389,(R Z2592 u122 122),Z3689⟩,⟨Z908,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2813,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4095,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),(R u37 Z1971 37),Z3155⟩,⟨Z400,Z1227,(R (R Z2354 u14 14) u42 42),Z3427⟩,⟨(R u78 Z719 78),(R u85 Z1475 85),Z2644,Z3769⟩,⟨Z943,(R u106 (R u100 Z1749 100) 106),Z2850,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4135 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1104 85),Z2020,(R Z3210 u122 122)⟩,⟨(R u65 Z447 65),(R u121 Z1277 121),(R Z2404 u15 15),Z3522⟩,⟨(R u79 Z769 79),(R Z1525 u14 14),(R u37 (R u21 Z2719 21) 37),Z3870⟩,⟨Z980,(R Z1817 u107 107),Z2888,Z4017⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4154,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1144 21),(R Z2086 u42 42),Z3262⟩,⟨Z516,(R Z1339 u122 122),Z2511,Z3632⟩,⟨(R u21 (R u1 Z847 1) 21),Z1571,Z2778,Z3913⟩,⟨Z1016,(R u37 Z1879 37),(R u57 Z2925 57),(R Z4040 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4083 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1040,(R u101 Z1934 101),(R u57 Z3106 57)⟩,⟨Z353,Z1198,(R u37 Z2284 37),Z3357⟩,⟨(R u79 Z656 79),Z1393,Z2610,Z3694⟩,⟨Z923,(R u37 (R u1 Z1666 1) 37),Z2824,Z3981⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4101,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1068 85),(R Z1983 u167 167),Z3168⟩,⟨Z404,Z1235,(R u106 Z2372 106),Z3491⟩,⟨(R u78 Z723 78),(R u85 Z1488 85),(R u100 Z2676 100),Z3813⟩,⟨Z954,(R u100 Z1754 100),Z2856,Z4003⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4140 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R Z2033 u36 36),Z3231⟩,⟨Z473,Z1305,(R u79 Z2428 79),Z3546⟩,⟨(R u79 Z774 79),(R u78 Z1543 78),(R u101 (R u85 Z2745 85) 101),Z3898⟩,⟨Z984,(R u108 (R u100 Z1849 100) 108),Z2900,(R Z4024 u107 107)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4160,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1158 85),(R u108 (R u106 Z2147 106) 108),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨Z528,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2548,Z3641⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1595 79),Z2793,(R Z3920 u76 76)⟩,⟨Z1020,(R u101 Z1890 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4051,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1026,(R u101 Z1901 101),(R u121 Z2939 121)⟩,⟨(R u78 Z288 78),(R u85 Z1171 85),Z2181,Z3321⟩,⟨(R u79 Z555 79),Z1373,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3651⟩,⟨Z897,(R Z1601 u96 96),Z2799,(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1049 21),Z1957,Z3129⟩,⟨(R Z379 u136 136),Z1205,(R u101 Z2310 101),Z3412⟩,⟨(R u78 Z706 78),Z1447,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3742⟩,⟨Z929,(R u101 (R u65 Z1698 65) 101),Z2837,Z3986⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4127 u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),(R u101 Z1996 101),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u1 Z415 1),(R u57 Z1251 57),Z2383,Z3501⟩,⟨(R u79 Z761 79),(R u32 Z1501 32),(R u100 Z2685 100),Z3821⟩,⟨Z967,Z1782,Z2869,Z4008⟩⟩,⟨⟨⟨Z149,Z4146,Z149,Z149⟩,(R u21 Z1130 21),(R u100 Z2049 100),Z3245⟩,⟨(R u106 Z495 106),Z1322,Z2450,Z3598⟩,⟨Z795,Z1553,Z2766,Z3904⟩,⟨Z995,(R u108 (R u100 Z1861 100) 108),Z2907,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4057,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1030,(R u37 Z1907 37),(R u121 Z2943 121)⟩,⟨(R (R Z326 u5 5) u15 15),Z1189,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3326⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1384,(R Z2588 u122 122),Z3666⟩,⟨Z903,(R u32 Z1620 32),Z2806,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4092,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),(R u121 Z3143 121)⟩,⟨Z392,Z1220,Z2332,Z3420⟩,⟨(R u78 Z713 78),(R u21 Z1456 21),Z2641,Z3750⟩,⟨Z934,Z1731,Z2841,Z3992⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4132 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1084 21),Z2009,(R Z3206 u122 122)⟩,⟨(R u65 Z434 65),(R u121 Z1268 121),Z2390,Z3517⟩,⟨(R u79 Z766 79),(R u32 Z1513 32),Z2700,Z3854⟩,⟨Z971,(R u100 Z1797 100),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4014⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4150,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1141 21),Z2064,Z3259⟩,⟨(R u106 Z505 106),(R Z1336 u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3611⟩,⟨Z830,(R u32 Z1560 32),Z2771,Z3910⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1873 37),Z2911,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4061,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,(R u37 Z1913 37),(R u121 Z3038 121)⟩,⟨(R u79 Z335 79),(R u32 Z1193 32),Z2276,Z3352⟩,⟨(R u79 (R u78 Z645 78) 79),Z1390,(R Z2593 u122 122),Z3690⟩,⟨Z920,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2814,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),(R u37 Z1972 37),Z3158⟩,⟨Z401,(R Z1229 u96 96),(R u106 Z2361 106),Z3428⟩,⟨(R u78 Z720 78),(R u85 Z1478 85),Z2645,Z3774⟩,⟨Z944,(R u100 Z1750 100),Z2851,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4136 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1105 85),Z2025,Z3211⟩,⟨Z455,Z1288,(R Z2406 u15 15),Z3524⟩,⟨(R u79 Z771 79),(R u78 Z1532 78),(R u37 (R u21 Z2720 21) 37),Z3871⟩,⟨Z981,(R u100 Z1845 100),Z2890,Z4018⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4155,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1154 u151 151),(R u121 (R u106 Z2096 106) 121),Z3263⟩,⟨Z520,(R Z1340 u122 122),(R u121 Z2516 121),Z3633⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1579 u15 15),Z2790,Z3914⟩,⟨Z1017,(R u37 Z1882 37),(R u57 Z2926 57),(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4084 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u101 Z1935 101),(R u57 Z3111 57)⟩,⟨Z372,(R u32 Z1199 32),(R u37 Z2287 37),Z3359⟩,⟨(R u79 Z660 79),Z1422,Z2613,Z3696⟩,⟨Z924,(R u37 (R u1 Z1672 1) 37),Z2826,Z3982⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4102,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1073 85),(R u101 Z1985 101),Z3178⟩,⟨Z405,(R u57 Z1239 57),(R u106 (R u78 Z2373 78) 106),Z3495⟩,⟨(R u79 Z752 79),(R u85 Z1490 85),Z2677,Z3816⟩,⟨Z956,(R u106 Z1755 106),Z2858,Z4004⟩⟩,⟨⟨⟨Z139,Z4141,Z139,Z139⟩,(R u85 Z1109 85),(R Z2034 u36 36),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R Z481 u14 14) u42 42),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2429 u107 107) u112 112),Z3555⟩,⟨(R u79 Z775 79),Z1544,(R u101 (R u85 Z2746 85) 101),Z3899⟩,⟨Z985,(R u108 (R u100 Z1853 100) 108),Z2901,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4161,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1159 85),(R u106 Z2152 106),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨Z532,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3642⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1596 79),Z2794,(R Z3921 u76 76)⟩,⟨Z1021,(R u101 Z1891 101),(R u121 Z2935 121),Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
