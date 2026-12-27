import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2744256 : Store4 := (node (node (node (node (node (lf 57349) (lf 97318390276241) (lf 1585320401457348688) (lf 3539287)) (node (lf 11745239183) (lf 1432213954964701230) (lf 68726792429613) (lf 3473791)) (node (lf 12550627475) (lf 6241787981) (lf 1153060608667254972) (lf 125356405981236)) (node (lf 10920940892388331929608) (lf 15101272277) (lf 3457321) (lf 16912449643))) (node (node (lf 872488965) (lf 103915996881045) (lf 57731139018789) (lf 3490145)) (node (lf 3422740499) (lf 1613893) (lf 16040935630) (lf 98966515908636)) (node (lf 999903581619568790) (lf 7449731143) (lf 3260675) (lf 1597542)) (node (lf 1532067) (lf 68725718605909) (lf 3391797) (lf 1532067))) (node (node (lf 4764803079) (lf 3959840795) (lf 13208364209916567371846) (lf 3211631)) (node (lf 46732801187861) (lf 12027664488512300269574) (lf 811091) (lf 14228414548)) (node (lf 55528894308389) (lf 14027448465) (lf 3522833) (lf 15772319828)) (node (lf 15906218125) (lf 105181121517887267174711324) (lf 3522881) (lf 15906218125))) (node (node (lf 92918464454791) (lf 33538661785629) (lf 15638233256) (lf 3473785)) (node (lf 1237139) (lf 647245) (lf 2072701) (lf 13087604776)) (node (lf 1368103) (lf 12544200348022960848916) (lf 3440925) (lf 15033368672)) (node (lf 1450033) (lf 53332690034775) (lf 3342667) (lf 1450033)))) (node (node (node (lf 548883) (lf 11289668610479358230546) (lf 9445746397716005191888) (lf 3277149)) (node (lf 10035244958226898321416) (lf 175926021685296) (lf 1067481769849749676) (lf 92368640737296)) (node (lf 51131384569877) (lf 7315628109) (lf 69826438225983) (lf 12080578612)) (node (lf 8560081976655523119240) (lf 6241869907) (lf 3195179) (lf 16912449656))) (node (node (lf 4630618117) (lf 103366241058964) (lf 13134550210374361710628) (lf 3391845)) (node (lf 10403094675) (lf 11953868503918561476612) (lf 7449944113) (lf 10469687324)) (node (lf 15100813457) (lf 100949364644900102929432590) (lf 3350935) (lf 1925315)) (node (lf 3288703013) (lf 68725987057749) (lf 3522869) (lf 3288703013))) (node (node (lf 10134560903) (lf 4094124085) (lf 1908841) (lf 3441009)) (node (lf 117108525670547) (lf 15638143175) (lf 25233924200) (lf 15302156388)) (node (lf 55528894275589) (lf 15101206673) (lf 3293463) (lf 15033172054)) (node (lf 4228259887) (lf 139103053766869) (lf 3293509) (lf 4228259887))) (node (node (lf 11342520453) (lf 95509714816837451367415836) (lf 876643) (lf 3219847)) (node (lf 153933104447496) (lf 876635) (lf 68726792364093) (lf 125355600674856)) (node (lf 10847144904496058220550) (lf 121510330671253) (lf 3227941) (lf 15301697636)) (node (lf 401455) (lf 69825498701903) (lf 3342673) (lf 401455)))) (node (node (node (lf 1597573) (lf 33538661720085) (lf 9445746397715736690848) (lf 3211615)) (node (lf 7674566190327676371080) (lf 21475328048) (lf 7449927759) (lf 116557896908816)) (node (lf 10478164998020038557708) (lf 15906611405) (lf 1720444884026638398) (lf 14228676692)) (node (lf 483373) (lf 8255168603) (lf 3326251) (lf 483373))) (node (node (lf 10000343173) (lf 12416614568) (lf 129757943210148) (lf 3408231)) (node (lf 3556941843) (lf 15369674949) (lf 1657385143260479568) (lf 15771861020)) (node (lf 417827) (lf 1712209) (lf 3547567) (lf 16913031292)) (node (lf 7315234853) (lf 68725987057693) (lf 3277119) (lf 7315234853))) (node (node (lf 7305658333200028598407) (lf 68723570860085) (lf 8121032807) (lf 3359091)) (node (lf 117110136348821) (lf 15638077577) (lf 25233924200) (lf 1925283)) (node (lf 99517413531813) (lf 5704933395) (lf 3473689) (lf 1925206)) (node (lf 7449600047) (lf 139103322218701) (lf 3227975) (lf 7449600047))) (node (node (lf 9887797121270329483268) (lf 103915996946589) (lf 1941613) (lf 3416479)) (node (lf 18790645768) (lf 1925325) (lf 14020088513050138345532) (lf 11275272232)) (node (lf 11342766215) (lf 120960574849172) (lf 3211559) (lf 15301853284)) (node (lf 3288702993) (lf 12913288357932669026382) (lf 3473749) (lf 3288702993)))) (node (node (node (lf 1335443) (lf 1387141674136010772) (lf 1876069) (lf 3375457)) (node (lf 1204243) (lf 680003) (lf 7449731119) (lf 9664659472)) (node (lf 8117414157133615939724) (lf 5436465223) (lf 3187075) (lf 15033983072)) (node (lf 10994736881380318609442) (lf 1810525) (lf 3277107) (lf 10994736881380318609442))) (node (node (lf 7231862348606289805445) (lf 8254890043) (lf 61029942616135) (lf 3539303)) (node (lf 5704491029) (lf 1630279) (lf 1657384043480219696) (lf 11275624488)) (node (lf 1351717) (lf 5436448785) (lf 3293449) (lf 123159530176596)) (node (lf 12684992677) (lf 68725718491165) (lf 3408193) (lf 12684992677))) (node (node (lf 1140924421) (lf 8389107765) (lf 7047258153) (lf 3375481)) (node (lf 1237015) (lf 1044949476048404616) (lf 8523833435) (lf 1032227)) (node (lf 125906229502117) (lf 51132995510293) (lf 3244315) (lf 125359358771296)) (node (lf 12819243183) (lf 139103053717661) (lf 3195211) (lf 12819243183))) (node (node (lf 918828891648401540) (lf 1135011022429847708) (lf 8389501005) (lf 3359103)) (node (lf 1270064576834265106) (lf 1925339) (lf 140754468831452) (lf 13087703092)) (node (lf 26940786647049) (lf 1540282755446358086) (lf 3326247) (lf 16912449638)) (node (lf 401449) (lf 1843297) (lf 3408215) (lf 401449))))) (node (node (node (node (lf 155653) (lf 3959857203) (lf 193520556818512) (lf 3359067)) (node (lf 13892722831) (lf 1564859) (lf 110016824868412175078228012) (lf 3506559)) (node (lf 1286173) (lf 7315529805) (lf 69827243663455) (lf 12080431156)) (node (lf 10920940892388331913224) (lf 15034163412) (lf 3506473) (lf 16913358972))) (node (node (lf 1409359877) (lf 103366442524836) (lf 59930162274341) (lf 3514795)) (node (lf 5570224147) (lf 55531042086981) (lf 7449976937) (lf 10469531676)) (node (lf 999903581619536014) (lf 5302181903) (lf 3293443) (lf 876611)) (node (lf 1925307) (lf 51133398294557) (lf 3424565) (lf 1925307))) (node (node (lf 2617434119) (lf 12685107355) (lf 13208364209916567371814) (lf 3285391)) (node (lf 46732801122309) (lf 12027736546106338197510) (lf 811059) (lf 704547)) (node (lf 55528088969221) (lf 123709085573265) (lf 3522835) (lf 14228062292)) (node (lf 8707709976289488437388) (lf 123709890978005) (lf 3547567) (lf 8707709976289488437388))) (node (node (lf 9731907719) (lf 68723570810925) (lf 1925227) (lf 3506553)) (node (lf 1237127) (lf 745549) (lf 68727732019293) (lf 116559507521576)) (node (lf 56628003282983) (lf 1531274456545656852) (lf 3490077) (lf 138553498501216)) (node (lf 3288719401) (lf 69825498701915) (lf 3359055) (lf 3288719401)))) (node (node (node (lf 9518817198302440767492) (lf 1482805) (lf 8302034753247350751392) (lf 3293533)) (node (lf 10035389090457605750792) (lf 21475344444) (lf 1135037413930401964) (lf 98965710602256)) (node (lf 51131384569869) (lf 14832771277) (lf 1720444884832075870) (lf 138550545711156)) (node (lf 8560118005452542083208) (lf 8255152219) (lf 3244331) (lf 1032312))) (node (node (lf 2483200005) (lf 846777897163456660) (lf 13134568226422339960868) (lf 3424613)) (node (lf 84672462880915) (lf 11953940561512599404548) (lf 7449747505) (lf 123155772080156)) (node (lf 123705863938193) (lf 14966972615) (lf 3416479) (lf 983107)) (node (lf 4094042157) (lf 53332555767837) (lf 3277117) (lf 4094042157))) (node (node (lf 11208302727) (lf 4094124061) (lf 7047274597) (lf 3457393)) (node (lf 117110136283283) (lf 15637995657) (lf 25233924200) (lf 835619)) (node (lf 88253503491431971867082756) (lf 1008921229322190992) (lf 3375385) (lf 15301640278)) (node (lf 7449485359) (lf 123709890928845) (lf 3342661) (lf 7449485359))) (node (node (lf 11342585993) (lf 103916399665309) (lf 1007723) (lf 3342715)) (node (lf 18790662164) (lf 12175328519692063703106) (lf 1711436586065690716) (lf 11275124776)) (node (lf 10847144907794593103878) (lf 120960776315076) (lf 3260709) (lf 15772450916)) (node (lf 3288719377) (lf 69825364451415) (lf 3375445) (lf 3288719377)))) (node (node (node (lf 1204359) (lf 1387141674136125476) (lf 9445746396616225063072) (lf 3244383)) (node (lf 7674638247921714299016) (lf 1597507) (lf 7449927727) (lf 9664380944)) (node (lf 103914654638229) (lf 15906480269) (lf 2105596) (lf 704579)) (node (lf 876589) (lf 104576584825608357357961242) (lf 3522863) (lf 876589))) (node (node (lf 11074084997) (lf 4228358203) (lf 127558718357668) (lf 3424615)) (node (lf 5704425491) (lf 14295801989) (lf 1657385143260479536) (lf 10469965852)) (node (lf 811043) (lf 6510223439) (lf 3383707) (lf 1032259)) (node (lf 7315365933) (lf 68725718556749) (lf 3326271) (lf 7315365933))) (node (node (lf 1122313) (lf 68723570860061) (lf 7047274537) (lf 3391859)) (node (lf 117110136283269) (lf 15638143113) (lf 8523849851) (lf 983075)) (node (lf 99517145063557) (lf 6107619411) (lf 3490073) (lf 983126)) (node (lf 7449468943) (lf 139103322218653) (lf 3293511) (lf 7449468943))) (node (node (lf 86321394720901) (lf 139100905971885) (lf 8389501029) (lf 3441021)) (node (lf 1269787) (lf 1695939) (lf 1711436585126035516) (lf 138549740404776)) (node (lf 1384489) (lf 990910679573102740) (lf 3227943) (lf 876646)) (node (lf 401453) (lf 15101321435) (lf 3490133) (lf 401453)))) (node (node (node (lf 1597587) (lf 103916265447589) (lf 59930162520133) (lf 3408225)) (node (lf 1543675923) (lf 811075) (lf 69826438291535) (lf 9664708624)) (node (lf 8117414157133615890572) (lf 6376005711) (lf 3195139) (lf 15301640259)) (node (lf 1433773) (lf 53332555817045) (lf 3309875) (lf 1433773))) (node (node (lf 1105927) (lf 4228341811) (lf 61029808365639) (lf 3178861)) (node (lf 3556941829) (lf 56630687948871) (lf 1007715) (lf 12080930868)) (node (lf 29140078370853) (lf 6510223377) (lf 3326221) (lf 125358553464916)) (node (lf 11611185293) (lf 105181121531399715726983244) (lf 3440961) (lf 11611185293))) (node (node (lf 2751537157) (lf 4094009373) (lf 66527500738601) (lf 3408249)) (node (lf 5838659603) (lf 1044953874094915720) (lf 8523833403) (lf 1335422)) (node (lf 125906229436549) (lf 1531274456545771588) (lf 3293467) (lf 15033221216)) (node (lf 16040468655) (lf 139103053652125) (lf 3244363) (lf 16040468655))) (node (node (lf 918828892453707908) (lf 1564735) (lf 8389500973) (lf 3383707)) (node (lf 10537361555) (lf 1053962173398220994) (lf 140754468831420) (lf 116560312827956)) (node (lf 10920688686960707141640) (lf 1540282755446358038) (lf 3375401) (lf 1032294)) (node (lf 3288670225) (lf 53332690051153) (lf 3424599) (lf 3288670225))))) (node (node (node (node (lf 155655) (lf 3557187603) (lf 193520556802128) (lf 3391835)) (node (lf 11745222791) (lf 1564847) (lf 139104127590605) (lf 3539327)) (node (lf 33537050976269) (lf 6241755205) (lf 69827243663423) (lf 12080472116)) (node (lf 6789194545579406164104) (lf 1794139) (lf 3522857) (lf 1032299))) (node (node (lf 2483101701) (lf 103366442524820) (lf 13134568226422340206660) (lf 3539297)) (node (lf 82814444134824463330082835) (lf 46734412128261) (lf 7449976913) (lf 13087506460)) (node (lf 10805813393) (lf 7449862223) (lf 3318163) (lf 1925187)) (node (lf 1053944579064430754) (lf 68725718605853) (lf 3473717) (lf 1053944579064430754))) (node (node (lf 4764917767) (lf 104466222637210) (lf 13208337187768711561254) (lf 3375473)) (node (lf 83418980840616371454885892) (lf 13893165191) (lf 679987) (lf 1335382)) (node (lf 29140078338053) (lf 15101206733) (lf 3277077) (lf 138552693194836)) (node (lf 1433647) (lf 139103322218715) (lf 3178821) (lf 1433647))) (node (node (lf 11342520455) (lf 68723570810909) (lf 893035) (lf 3539321)) (node (lf 1543675913) (lf 745551) (lf 68727732019261) (lf 11274993704)) (node (lf 56627600613383) (lf 121510599237781) (lf 3522845) (lf 15033417824)) (node (lf 3288719401) (lf 53332690001999) (lf 3211601) (lf 3288719401)))) (node (node (node (lf 1106053) (lf 33538661834789) (lf 9445746397716005191840) (lf 3342685)) (node (lf 10035389090457605734408) (lf 175926021685296) (lf 1957999) (lf 9664225296)) (node (lf 10478020865789331144716) (lf 15906513101) (lf 1720444884832075838) (lf 12080627764)) (node (lf 8560118009301034107016) (lf 6241869851) (lf 3260715) (lf 16912466044))) (node (node (lf 4630683653) (lf 104465954029718) (lf 130307766132901) (lf 3457381)) (node (lf 1220629) (lf 14295867589) (lf 7315529777) (lf 125354795368476)) (node (lf 303139) (lf 13893165199) (lf 3449251) (lf 1597560)) (node (lf 7315267629) (lf 68725987057741) (lf 3309885) (lf 7315267629))) (node (node (lf 13355786375) (lf 8389107771) (lf 66527500755045) (lf 3482023)) (node (lf 99516339626117) (lf 15638143173) (lf 3080313) (lf 1335398)) (node (lf 88255274378863047984037892) (lf 5839167571) (lf 3408153) (lf 835670)) (node (lf 4228243495) (lf 139103322218709) (lf 3162439) (lf 4228243495))) (node (node (lf 42333143965709) (lf 139100906021045) (lf 1941739) (lf 3375485)) (node (lf 153933104447496) (lf 1679555) (lf 1711436586065690684) (lf 11275165736)) (node (lf 11745435815) (lf 120960776315028) (lf 3309861) (lf 15301804132)) (node (lf 3288703017) (lf 69825364418639) (lf 3391829) (lf 3288703017)))) (node (node (node (lf 1335431) (lf 1387141674136125460) (lf 6913040483) (lf 3318163)) (node (lf 7674638256168252850312) (lf 565315) (lf 8523735119) (lf 123154966773776)) (node (lf 6936696433977169445004) (lf 8707854109071898083468) (lf 2105568) (lf 1597526)) (node (lf 876591) (lf 14967070875) (lf 3195187) (lf 876591))) (node (node (lf 11074117765) (lf 4094124083) (lf 129757741613220) (lf 3457383)) (node (lf 1946329093) (lf 15369543813) (lf 1657385143260282928) (lf 138548935098396)) (node (lf 1351843) (lf 6510223437) (lf 3178761) (lf 1597566)) (node (lf 11879686309) (lf 51132995575837) (lf 3350935) (lf 11879686309))) (node (node (lf 1140924423) (lf 4094074925) (lf 66527500754985) (lf 3424627)) (node (lf 810733704834072708) (lf 1044953874766020804) (lf 8389615707) (lf 1335416)) (node (lf 125906229469349) (lf 5839151123) (lf 3522841) (lf 16912449622)) (node (lf 91277957943850287122137102) (lf 139103053717709) (lf 3342663) (lf 91277957943850287122137102))) (node (node (lf 95118293082253) (lf 139100905971869) (lf 7315693645) (lf 3473789)) (node (lf 1270046982634954770) (lf 1925327) (lf 141304224653501) (lf 11275321384)) (node (lf 26940786663461) (lf 52232641470535) (lf 3260711) (lf 1925222)) (node (lf 3288702993) (lf 15101321423) (lf 3539285) (lf 3288702993)))) (node (node (node (lf 873787397950718084) (lf 103916265447573) (lf 59930162520101) (lf 3440993)) (node (lf 3422724115) (lf 1614019) (lf 69826438291503) (lf 10940022812)) (node (lf 855771900466610318) (lf 7449747535) (lf 3227907) (lf 15302418532)) (node (lf 1417379) (lf 68725987057755) (lf 3326259) (lf 1417379))) (node (node (lf 1543577607) (lf 4228341787) (lf 56631493189671) (lf 3309933)) (node (lf 5704425477) (lf 47834057990151) (lf 1007699) (lf 548899)) (node (lf 55528357437477) (lf 12396644407632502292496) (lf 3293455) (lf 14227914836)) (node (lf 15906218149) (lf 105180088500219139439820828) (lf 3473729) (lf 15906218149))) (node (node (lf 2751602697) (lf 8389107757) (lf 8121032745) (lf 3424633)) (node (lf 5838659591) (lf 1044953874766020744) (lf 8255135803) (lf 98967321215016)) (node (lf 6641602578041397330052) (lf 1531274456545771540) (lf 3326235) (lf 15033262176)) (node (lf 11745419407) (lf 9298167940976811278492) (lf 3260747) (lf 11745419407))) (node (node (lf 1216014783430647814) (lf 8523341883) (lf 7315497005) (lf 3408255)) (node (lf 12550643867) (lf 1679437) (lf 140754468700348) (lf 12080300084)) (node (lf 10920940892388331929636) (lf 1540278906820018198) (lf 3408169) (lf 983147)) (node (lf 401425) (lf 1585320401457348688) (lf 3473751) (lf 401425))))) (node (node (node (node (lf 548871) (lf 3959840787) (lf 141302345375905) (lf 3178845)) (node (lf 13892968591) (lf 4228358193) (lf 139104127590573) (lf 10939924496)) (node (lf 51129237020685) (lf 7315497029) (lf 69827243532351) (lf 15772057652)) (node (lf 8560118009301034123428) (lf 6376104027) (lf 3162411) (lf 1925246))) (node (node (lf 4630585349) (lf 101167217803412) (lf 13134568226422340206628) (lf 3228003)) (node (lf 10134659219) (lf 55531042021381) (lf 7449976881) (lf 116558702215196)) (node (lf 15100813469) (lf 7449731087) (lf 3326211) (lf 1597547)) (node (lf 1417261) (lf 53332555767885) (lf 3506485) (lf 1417261))) (node (node (lf 4765048839) (lf 1548349) (lf 13208364209916567142438) (lf 3408241)) (node (lf 99516339626131) (lf 113263053914246) (lf 1666398938913718322) (lf 15033720928)) (node (lf 55528894341157) (lf 14027432081) (lf 3277079) (lf 14228111444)) (node (lf 3288719399) (lf 123709890977949) (lf 3227973) (lf 3288719399))) (node (node (lf 9731907717) (lf 68723570745373) (lf 909419) (lf 3187075)) (node (lf 153933104447496) (lf 876623) (lf 68727731888189) (lf 123156577386536)) (node (lf 10846892702916925472774) (lf 119311307415701) (lf 3178789) (lf 15301656676)) (node (lf 3288719377) (lf 69825498701911) (lf 3293521) (lf 3288719377)))) (node (node (node (lf 1335429) (lf 29140480991253) (lf 9445746397716005126304) (lf 3162463)) (node (lf 6493974569610265067656) (lf 21475344432) (lf 8523735143) (lf 13087408144)) (node (lf 10478164998020038606868) (lf 15906480325) (lf 1720444884831944766) (lf 14227767363)) (node (lf 385069) (lf 6376087635) (lf 3309867) (lf 385069))) (node (node (lf 4630814725) (lf 12416622761) (lf 129757943210180) (lf 3359079)) (node (lf 1946329107) (lf 15369609413) (lf 7047094321) (lf 10469818396)) (node (lf 319523) (lf 8781650092566125265038) (lf 3514795) (lf 16912449603)) (node (lf 4094009381) (lf 53332555702301) (lf 3211583) (lf 4094009381))) (node (node (lf 13356032135) (lf 33539064504349) (lf 57731273498665) (lf 3539313)) (node (lf 117108525670533) (lf 15638143185) (lf 25233924200) (lf 1335403)) (node (lf 88255274414894044026257412) (lf 6107603027) (lf 3424537) (lf 876630)) (node (lf 7449468967) (lf 123709890928797) (lf 3211591) (lf 7449468967))) (node (node (lf 42333143932933) (lf 139100906021021) (lf 1958123) (lf 3391869)) (node (lf 18790662152) (lf 1794253) (lf 1711436586065559612) (lf 15771959336)) (node (lf 96218610196615) (lf 118761551593620) (lf 3326245) (lf 138553766936676)) (node (lf 3288703017) (lf 12913153249393756520526) (lf 3424597) (lf 3288703017)))) (node (node (node (lf 1597575) (lf 1387137825643986964) (lf 106993846205060452603936802) (lf 3342687)) (node (lf 7674638256168252833928) (lf 581699) (lf 8523735087) (lf 125353990062096)) (node (lf 8117414157133615939732) (lf 1695823) (lf 3162371) (lf 15033172035)) (node (lf 876603) (lf 122060556427418) (lf 3227955) (lf 876603))) (node (node (lf 11074183301) (lf 4094124059) (lf 1062977070777794724) (lf 3506535)) (node (lf 3557007381) (lf 125908377182341) (lf 1657385142991847472) (lf 10470015004)) (node (lf 1368227) (lf 53331750395921) (lf 3211529) (lf 14227783764)) (node (lf 15906250925) (lf 68725718556701) (lf 3375425) (lf 15906250925))) (node (node (lf 2751537159) (lf 4094074909) (lf 8121032805) (lf 3252619)) (node (lf 954848892909928580) (lf 972891882010476680) (lf 8389615675) (lf 16912769148)) (node (lf 125905424130181) (lf 1744981) (lf 3195163) (lf 1032278)) (node (lf 11879702695) (lf 121510330736797) (lf 3162443) (lf 11879702695))) (node (node (lf 112710479126669) (lf 139100905906333) (lf 7315693613) (lf 3539325)) (node (lf 1270064576834273307) (lf 1794243) (lf 139104127525053) (lf 12080144436)) (node (lf 22542605918217) (lf 52232641372183) (lf 3309863) (lf 983142)) (node (lf 3288670225) (lf 123160269373646) (lf 3359063) (lf 3288670225)))) (node (node (node (lf 1089541) (lf 101716973625493) (lf 55531981545509) (lf 3473761)) (node (lf 1812127763) (lf 1630403) (lf 110621361574202983892762670) (lf 92369446043676)) (node (lf 999887088542466190) (lf 6375989319) (lf 3252619) (lf 835651)) (node (lf 1925295) (lf 53332555816989) (lf 3375413) (lf 1925295))) (node (node (lf 2617319431) (lf 8254906427) (lf 61029808136231) (lf 3342701)) (node (lf 5704687637) (lf 56630687883271) (lf 1007667) (lf 1335363)) (node (lf 29139809902597) (lf 15101206735) (lf 3457297) (lf 14227955796)) (node (lf 15906349229) (lf 105181121531399715726917660) (lf 3506497) (lf 15906349229))) (node (node (lf 9740061023700435124228) (lf 8389107741) (lf 15638241449) (lf 3449251)) (node (lf 1252047976952643590) (lf 1044953874766004360) (lf 114248139091603012690067514) (lf 11274838056)) (node (lf 8412490009117514285188) (lf 1531270608053633044) (lf 3391773) (lf 15772418144)) (node (lf 8781505959783715618958) (lf 1826911) (lf 3293515) (lf 8781505959783715618958))) (node (node (lf 9731956871) (lf 8523341871) (lf 68726792429645) (lf 3441023)) (node (lf 14698127515) (lf 5436448837) (lf 139104060407996) (lf 123157382692916)) (node (lf 10920940888539839889416) (lf 1540282755446259734) (lf 3424553) (lf 1925240)) (node (lf 97318524493969) (lf 193520556818524) (lf 3490135) (lf 97318524493969))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde226fc46b09bd 0x18723c7c2bb07ca 0x143a30ec54f0cbe 0xd341bd479189a6) (w 0x1e5625e850e8f27 0x191c3cbc6710c51 0x14cc2fb837e8f33 0x1e76077879b8a96)) (q (w 0x17da3cfc0bf0429 0x19c433747a18cf6 0x13ac3d2c61b0f47 0x11fc1d687a787fe) (w 0x1eae247850c8f53 0xd723d6c7a10a95 0x19ec33c47af869a 0x191a3d9c66d0f63))) (q (q (w 0x1ed625884eb0f46 0x131412b80b70429 0x15d632185748f6f 0x157a3dcc4150881) (w 0x19ec32c455f8ce2 0x19ec2f547bb8cf2 0x19c42dc47bd8bee 0x1f0633d86188f7f)) (q (w 0x1f1620187c38cf2 0x19462998651098d 0x17f23e3c451096d 0x17b22fec6350c9a) (w 0x1f2e30d87c98ce2 0x17da3e6c45f085d 0x188c31047c18f82 0x16823e8c5bf0f9f)))) (q (q (q (w 0x197c2f747d38f7e 0x4441b085610fab 0x1f5e25e850a8ac3 0x1dac0d247d986f2) (w 0x1f6e09a815102aa 0x155a3eec67b0b6d 0x142c14045578cd2 0x19123efc4bf0406)) (q (w 0x14942a447e18cf6 0x152629785628a4b 0x198a2b1c6710c8d 0x1f8e31084cd0a5e) (w 0xbac2c786150bbd 0x32c11247e58332 0xc8c19387d88fcf 0x6642948590864f))) (q (q (w 0x1684338865a8b23 0x10a23f4c4cd0fb3 0x9d427e47eb8986 0x1fbe1ec836c8fdb) (w 0x723f8c6710b41 0x169a396c6d50e5a 0x85c3f9c5f30c46 0x18b432685f08feb)) (q (w 0x1fe6214835f0fef 0x8b23fdc2750449 0x1f7433c47fd82da 0xa423ffc28f0fbb) (w 0x188c2f948018fa6 0x4d409b818a9007 0x201e2388500900b 0x16ec404c65f0cb9))))) (q (q (q (q (w 0xa3c406c4cb1017 0x20463e4865a901f 0xd34409c4cd06be 0x205e33d862e902b) (w 0xd7a40cc4d90a1d 0x163c0cc481b898a 0x19e63f086788b1f 0x204426447e18a1a)) (q (w 0x207e3ee87aa903b 0x19ca3cac79506f5 0x200410c48218cbe 0xa42400c14103f2) (w 0x1efc337482383f2 0x15f6338857c8f7f 0x474195839507ed 0xac4219411d8246))) (q (q (w 0xfde32f85fa872b 0x14722fdc3790cfe 0x2c2c588258cae 0x10cc0de848a904f) (w 0x6f40c64829885e 0x692415c48b036e 0x197c2bf482d84e6 0x9b4416457f8c92)) (q (w 0x2c41285da84db 0x1f3c201482585d6 0x14ac33784ee905b 0x1e963d284ee905f) (w 0x109a418c6570bb5 0xf9c1bc48338976 0x20de1238224906b 0x9be13782770349)))) (q (q (q (w 0x149a13bc1410851 0x130421245278a52 0x14ac2f6862906b6 0x17fe31185fe8a53) (w 0x5f2314c0c70ff5 0x20ee22c88398282 0xffa41ec0cd0ff5 0x14ce2fb85330c32)) (q (w 0x134c27545f786f2 0x8543e9828a907f 0x1e963d283fe8fa7 0x1efc276484184b2) (w 0x211612c82911087 0x964423c47b09d9 0x155629885549093 0x212e0fc84731089))) (q (q (w 0x13aa426c33b0805 0x1f54339484f88e6 0x13bc25e835c90a3 0x14b429786730be6) (w 0x2a297c5a30b4e 0xd7228ec51f0a3a 0x19cc262852d0bde 0x147e29784ef042a)) (q (w 0x17b2296c7bd1069 0x96428f457d8afa 0x168e07e81208a3f 0x13aa28fc0bf0a3d) (w 0x14c42c245ef860e 0x14c629885a88b0b 0x88a2f9c8270331 0x14bc10a482782b2)))))) (q (q (q (q (q (w 0x147c12c80bf097e 0x662297c3a90a3f 0x21441ae458b8b16 0x109242ac4eb10a7) (w 0x176c17548578976 0x9c413581a48bb7 0x216625e84ee84d7 0x14ac2f6866f06b6)) (q (w 0x192e326864a90b7 0x101425c885d8c3e 0xe5e07f839690bf 0x1532430c05301e1) (w 0x20ea431c5a10ce2 0x206c10b483b83f2 0x219e092809690cb 0x85a0dcc1b90449))) (q (q (w 0x1d40e14869817e 0x21ae07e82448387 0x143a436c4870861 0x1f242a6486f897e) (w 0x3c4439c35f10e3 0x21de1d3835a90eb 0x145e28c85170015 0x154428cc64d0b01)) (q (w 0x21c643880ea8b03 0x197c2a7487986ba 0x3ac43dc5bb0a9f 0x21fe05680ea90fb) (w 0x220629585a10429 0x13b215bc2b70865 0x2ec078488384b2 0x221e07d8116910b)))) (q (q (q (w 0x19bc10a84bf09dd 0x100a295c52b0b42 0x1bd22d0c37f0f82 0x2aa337c6e507ce) (w 0x15ea444c0c901f6 0x16fc148488b8cf6 0x188620286210c46 0x12ca446c1f70521)) (q (w 0x125c0f2850b0cf2 0x10cc1878430911f 0x224e15083729123 0xa4244ac85106b5) (w 0x97c148487d90fa 0x85c2618426912f 0x197c2d4862b1133 0x16a633b86730b86))) (q (q (w 0x11023f0c7e10965 0x22761be889b8982 0x2e444fc3b70f5d 0x228e04080949143) (w 0xd72452c48f0a15 0x19e425b48a7876e 0x197c33f48a98a16 0x22b6410862a9157)) (q (w 0x1ef63c987bd06b9 0x13ba457c55501d1 0x134c429c3b710a6 0x12743f248b18172) (w 0x197c32448b38936 0x110c31984b30c93 0x22de3cc84b2916b 0x104a45cc4bb0881))))) (q (q (q (q (w 0x214427848bb868a 0xd86151847f06c2 0x1092278c65f0c55 0x22ac319462b8fee) (w 0x22a626988a88fef 0x18ba31ac64d0c69 0x11cc276462f9116 0x18b6326862c9117)) (q (w 0x19720efc08103bd 0x22ae27788219042 0x196245ec4d30992 0x1eec26448bf8f42) (w 0x132445f837a9183 0x1e42462c34d1187 0x20441ae48c79182 0xd3422e88118992))) (q (q (w 0x232e247873c9193 0x2a03dc31300f5 0x20409145278a4e 0x233e03f8094919b) (w 0x1442468c15b044d 0x105422148d38fba 0xd3440e88a691ab 0x12cc2b185ec903b)) (q (w 0x6e60dc82268ac7 0x8b22f6c6490cb9 0x12ca324c16104f6 0x170c2e0465d891e) (w 0x8b40ee81228b83 0x105422241dd850a 0x236626984ee91af 0x22c246dc083065d)))) (q (q (q (w 0x1fdc28848b1869a 0x18ce32f863291bb 0x1ef246fc3cd06d9 0x134c28647bd869a) (w 0x1334405828e91c3 0xbac41885c691c7 0x6ec0af48318556 0x128201ac135006a)) (q (w 0xa7c163446f88de 0x12262368488858f 0x57a245c46d0915 0x4d40ae415f826a) (w 0x120e232848282bb 0x59a0b4c12f02d1 0x4bc0b54167825e 0x4c6098820882d7))) (q (q (w 0xb02104c2950555 0xa5c16142ab852e 0x52e096814a8583 0x127a154c2950551) (w 0x11a420b42c388ce 0x536096814c882f 0x20aa0a7c12d029d 0xecc1b0449f88da)) (q (w 0xc9e1f6832686c3 0x2a250c4671165 0x146c00545238a46 0x2e290800a8a37) (w 0x662052c5430149 0x16240cc45218b0e 0x6662c681988a87 0x4c20eac59303a9))))))) (q (q (q (q (q (q (w 0x166409845878b2e 0x16362ca81308b13 0x4c22c9c59b0261 0x175c17541318b3a) (w 0x165e2ec82ea8b2b 0xbaa2ccc5dd05d5 0x1784175459b8bbe 0xca62f1832885d7)) (q (w 0xe4a2cec6030725 0x189c20b43938c0a 0x175e32984c6882f 0x137a263c655098d) (w 0x19ec19444df8cd6 0x167633d859c8653 0x175a1c9c6710725 0x193429f45d78ce2))) (q (q (w 0x131e32f84c68a7f 0x15922a9c6230aa5 0x170c2a045658b86 0x2962e180a48a83) (w 0x17320eac5c303a9 0x199c30745c38cce 0x148633385208b9b 0x146a2cac6670b29)) (q (w 0x19a42a1451b8cd2 0x1636334858c8a87 0x15a22cbc6690b2d 0x195c2b945698cae) (w 0x171e32b85c68ae7 0x161a2e8c6570ba1 0x195c20b45878cae 0x15ae321856a882f)))) (q (q (q (w 0x662005c6430015 0x190c2cc41998c86 0x14e630a85388b33 0x156a29ec6150a79) (w 0x18542e4455b8c2a 0x174e30a85d28b93 0x182a2ecc6150bcd 0x185429145dd8c2a)) (q (w 0x166e30a859a8a47 0x15ba2d9c5b50b65 0x16d42ae456f8b6a 0x15e62da85788abb) (w 0x4c229dc5b50a75 0x1ca400e41318b6a 0xbce179801c8b6b 0x7214ec29d0039))) (q (q (w 0xa4c00e45df8e4e 0xa7e14f801c8527 0x72176c2ed0039 0x1b8400e42f785ee) (w 0x178e38e801c8bc3 0x722f3c7110039 0x1cd400e46038e62 0x182e38a801c8c0b)) (q (w 0x72307c7210039 0x1be400e46158e32 0x189e347801c8c47 0xbea00ec6a50039) (w 0x4417d401b8036 0x5e00b82fa8023 0x177a17dc6d10b69 0x1afc14945b58d9e))))) (q (q (q (q (w 0x105e09984168527 0x178a2efc6b90bc1 0x1b042f345e18d92 0x179e36b86028bc7) (w 0x182a301c6db0c09 0x1b3430746058d8a 0x183e36386148c17 0x189a30ac6bb0c45)) (q (w 0x1a7400e46238d0e 0x189e2618216803b 0x10d2321c1411131 0x194e279864d88e2) (w 0x84a32ac80d0521 0x1ad232bc1410fd6 0x17ca32fc25704b2 0x4fc333c2050406))) (q (q (w 0x195a334c219042a 0x1cb232bc7f10f2e 0x1dfc00880170036 0x16e43cb84268cd7) (w 0x11cc42582910976 0x16e2338c4590282 0x6fc27e467b8a56 0x1f6410a46878912)) (q (w 0x554113468f8996 0x1a96405828a8d3b 0x132a368c2570ca9 0xc1c3f246a58d4a) (w 0x109c2148465035a 0x1be624787028dc3 0x89a388c1fd101d 0x97c350471582a6)))) (q (q (q (w 0x1a1c27c471984b2 0x1c7640584cc8d0f 0x1c8626485ed0971 0x60c2bfc57f0971) (w 0x1c9e0fd805d0676 0x16962d2862d084d 0x19c60fc82590ce1 0x88a394c2470521)) (q (w 0x17141544731806e 0x10942ca81430e6b 0x12ec27547d9884e 0x1fae3cb87a3084e) (w 0x202e1a8834f1049 0x130411581390851 0x1e5c1b1835b015a 0x206c10a480d8f92))) (q (q (w 0x17ca40dc7f10f92 0x2062415c16302ca 0xcd4175481987c6 0x11d4175484b8666) (w 0x212c26c850a9133 0x46c01a82289167 0x239623a84b0806b 0x37a473c0b501e1)) (q (w 0x12ca2a3c00b0a8e 0x5f2474c46508ce 0x193a096c12f025a 0x10c2a348eb8aaa) (w 0x60405e80b311db 0x4b42aa80f101de 0x18f424148ef8b0a 0x2cc075463d8b36)))))) (q (q (q (q (q (w 0x134428c866091e3 0x1342479c6d3025a 0x17b63be88e90bda 0x23d622e84590ed9) (w 0xe6c47bc3e307fd 0x23ee0b5817c91f3 0xd7447ec39909f9 0x15c405851d0166)) (q (w 0x1f242ed88ef00b6 0x23be47c83350666 0x12e4403c399100d 0x106c32848ff880a) (w 0x240609c82288837 0x1c6c1af8429015a 0x240e14c82950536 0x23fc32d88ef0cc9))) (q (q (w 0x198c3e786610c96 0x1454481875709a2 0x17b432d87c90f2e 0x23d41fc84d111e6) (w 0x11dc25945ed8e6e 0x9a40cc85aa91df 0x17b62f687528b57 0x1aa41ec80d10069)) (q (w 0x1516005854491e7 0x23b247bc39f11ed 0x3bc0c080af016a 0x23b62c2855501e2) (w 0x109421381430551 0x8cc13f85909207 0x241629d8071021a 0x27c482825b0521)))) (q (q (q (w 0x15c29380af01d6 0x15542e088ed00b6 0x212c2c2812d0aca 0x23b619a833b11ee) (w 0x23b4354812511e5 0x145447f833b0d26 0x1f3c0b983f90eae 0x198432588e90cc6)) (q (w 0x17042f6828f0e26 0x17b647a84d10cca 0x1d4a476c2c505ad 0x2bc29145ed8bda) (w 0x23fe247844091e7 0xccc2024905882a 0x91c47a8654920f 0x180a2f6c7530bda))) (q (q (w 0x24263c38011002e 0x25e0398067012d 0x23a467c063119d 0x1012485c07f00ea) (w 0x5e4078490d866a 0x244619284b0921f 0x17b2489c48f0961 0x11cc21245ed83f2)) (q (w 0xa5414d871b0e5e 0x11ac2768780922b 0x134c445491788ca 0x8e42c8884a9233) (w 0x13cc275840509aa 0x11cc1d487ea9237 0x12dc1928402923b 0x247e474884b05d6))))) (q (q (q (q (w 0x1f6625d84d50fb1 0x12cc14781d11235 0x1e8c48e8473027a 0x101248dc3a911d2) (w 0x16c15444ad895a 0x231a48ec1830856 0xb0e16185910466 0x4f416181d1051d)) (q (w 0x19044818415123a 0x247c2ca85970b8a 0x222c275839d07f6 0x12cc19983350fb2) (w 0x1e5c2e084730972 0x198c3e7865b0f46 0x23a43328585025a 0x4b626886610c96))) (q (q (w 0x4b2161c4d709dd 0x1d2c3aa81f91236 0x1f3c32589150d86 0x198c33085c10f2e) (w 0x23d426886650cb6 0x233c396412d8bda 0x58c45a4097812e 0x4b43a945ed8926)) (q (w 0x7240e5850c825b 0xa6414a835a8c83 0x1f6605680f08d87 0xb415485270b95) (w 0xa140ef48cf852a 0x240e234842683bf 0x8ec48dc5870b15 0x247e0d584f2923b)))) (q (q (q (w 0x248623f82a30a51 0x13aa161c24d0585 0x248e23f82ff10ae 0x1112062c5450189) (w 0x71c46a4545808a 0x2f407849258396 0x18b4330492780b6 0x105426784270c5b)) (q (w 0xd8c151880a9253 0x1102405c6c306ba 0x24b618f892b864a 0x1512497c5cb0551) (w 0x155433240438086 0x24c620a84248a8b 0x24ce18283090855 0x182405980af0781))) (q (q (w 0x24d62ed85990a3a 0x24de23584670a15 0x24e613e84db0a1d 0x109249dc359119d) (w 0x1514268493d8612 0x250620a8042927f 0x142a4a1c47109f1 0x25161f48403063a)) (q (w 0x13b2481c4651205 0xa2a4a3c4810356 0x1074328494984fa 0x215c276441d89c6) (w 0x1204419894689c7 0x251e06585e090af 0xd724a5c02b02fd 0x17824a6c0b30146)))))))) (q (q (q (q (q (q (q (w 0x253e008801b002e 0xd6a48fc1ad123d 0x16c0c1495185fe 0x154c07549538286) (w 0x255e06985e692ab 0x256607885810305 0x14a24adc2470ca9 0x222294c2ff0606)) (q (w 0x136c286407d80fa 0x133c31a86608113 0x17ce12e85f28c6b 0x163a4a4c24d1291) (w 0x8a24aec1e303da 0x5c302495f84ea 0x25863a8801b0022 0x258e2db87b10a1d))) (q (q (w 0xa0204bc125012d 0x258c14549658b62 0x24e43f249638496 0xd3e1a7835a92cf) (w 0x25a62a785bb0515 0xa3a43dc87b01e1 0x22b421248d391a6 0x11fe23f82ff09d6)) (q (w 0xa2a43dc87b051d 0xf8c2cd48439086 0x6c48443e387d2 0x19442f548ad8f0e) (w 0x1f463e883fe9213 0x10122c0c58101dd 0x91c42d496b866e 0x34c00e480d901a)))) (q (q (q (w 0x2174200496d81a2 0x25be26a84ea8803 0x25b24b8c7bf0521 0x32c1b7496d8196) (w 0xffc3e5835c92e7 0x1cc639882248f97 0x207e269881f051d 0x1f0e1ff87c30a15)) (q (w 0x8924bac4d30a15 0x1ba24bbc0d104d6 0x1f8c2024979845e 0x249414747e38662) (w 0x25f6361870e92f7 0xaaa496c92d0805 0x14c0c4497f808e 0xc7418c84408313))) (q (q (w 0xa42496c92d1303 0x196c26641f183e2 0xa9c05e83629307 0x202640484c8930b) (w 0x8b24c3c7cf0cc5 0x134c3da498981b2 0xcac16347b5891e 0x11cc26987e09317)) (q (w 0x26361a688108fc3 0x1f061ff87c106f5 0x12e24c7c4570dd1 0xcec42f49918676) (w 0x123c288499383fa 0x145c2e28208932b 0x125c26d87e4932f 0xde4288850f0642))))) (q (q (q (q (w 0x177a4ccc7a10f62 0x142a4cdc0e101c6 0xc9c194499d892a 0xdfc2fe8440864f) (w 0x3ce079810e8653 0x17f61c082b106d5 0x22763d088171139 0xdf2315c62b06bd)) (q (w 0x9c4413499f8f42 0x209e06688d084e3 0x234620a844b084d 0xf844d0c3530f81) (w 0x247c14849a3873a 0xe3c1ae491f84ba 0x22fc266438f870e 0x1964072899e917f))) (q (q (w 0xa6414b84cd102a 0x18b426449a5852a 0x1c6c22b8915134f 0xa6405f88129353) (w 0x25542d34813852a 0x26ae2aa80ea92ab 0xdca3f9c7f30429 0x10924d6c0cf0566)) (q (w 0x115c316c4cb0c5a 0x102a4d7c29b052a 0xd2420549b18252 0x22fe45f837c9367) (w 0x26d600d80110525 0x8524dbc2b106dd 0xf6427f40c18182 0x26ee31a84409373)))) (q (q (q (w 0x8524dec2b1086d 0x12224dfc6510b3e 0x1e64258430f861e 0x2fc1af4799884a) (w 0x270e14a82991383 0x8524e2c3f50811 0xf3c4be49c784ae 0x17443a497d8732)) (q (w 0x4a4351868d0172 0x1a3614a8299024e 0xdca43ac6630999 0x5c4da49c98562) (w 0x1c7638e8290936b 0x122a4dac7251369 0x26ac30049cb8382 0x27361fa840a9357))) (q (q (w 0xd7a4e7c275022d 0x1dc08c47f38fe6 0x211e12e88468233 0x122a4e8c25f1045) (w 0x7e425b41bf837e 0x275612c84f293a7 0x14424ebc64b0969 0x113421249d98f8a)) (q (w 0x19624edc29b052a 0xa6414b84cb133e 0x14241bc8712933f 0xdaa4eec299052e) (w 0xa5c47f49df879a 0x15cc0b548ff8536 0xa6441a873293c3 0x1c5a4f1c713052e)))))) (q (q (q (q (q (w 0x1c3c4f189e58702 0x133432c87a11026 0x279e281873293c7 0x247414582351235) (w 0x1af600487230d7a 0x7b414789dd0501 0x16342ba85af02ce 0x1c35e81910b12)) (q (w 0x279c2eb81cf0012 0xa6414b8441088a 0x279438740078536 0x2b4399835f07ce) (w 0x1c6c1178155044e 0x1c22a844d0dbe 0x1f243d0881706f2 0x199432d86590b82))) (q (q (w 0xa5414c8297099a 0x1c7c4f186f70e26 0x261178224800f 0x10ca0c8c22f0d39) (w 0x115c268436786ce 0x246e12c828a8d7b 0x178a48ec06705ad 0x1d0400b80110036)) (q (w 0x278e0aa822293bb 0xbaa45fc34d117d 0x1e9a4f2c309070e 0x59a4f3c3a909a6) (w 0x27a62208445039e 0x236a316c4730c59 0x134c3e148db8682 0x13fa4f6c3a913d7)))) (q (q (q (w 0x32c05549ef84de 0xcfc1a280168157 0xdc018818493e3 0x199e333821493e7) (w 0x98c10981b109e5 0xb024fac7a30fe2 0x24fc07549f78632 0x131c33f850e93f3)) (q (w 0xec412f87a4898f 0x25a64b480ea93f7 0x21ee02e81f710f5 0x27f626487bb1149) (w 0x22f24ffc48f0885 0x34c38a4a018732 0x281605c89f89407 0x13342a2c54501e1))) (q (q (w 0x54c018818a940f 0x3ac2a988749413 0x282e142822c90eb 0xe041b64a0d82da) (w 0x1f5e3eb837a941f 0x27fa508c05d01e1 0x21b2097c133025e 0x91c27f413382b2)) (q (w 0x237646e844290db 0x27fe26983e70a15 0xdc2509c3a90f5d 0x11742654a158562) (w 0xc4c0e08488942f 0x286e1d3890c9433 0x84a449c0ad1125 0x7fc45147e98fd2))))) (q (q (q (q (w 0x28761f383fe9147 0xf0250fc4d90bad 0xe0446f4a218602 0x1b2c228812e9447) (w 0x1b4c2668659102e 0x1b2e1428122825f 0x251418c84bd1069 0x289619884028da7)) (q (w 0x2292097c12f0db1 0xa6c20b46d98fee 0x1fde18989ca882f 0x235a4e5c22f0e29) (w 0x113446a48d7889a 0x25062268940944f 0x24124f2c46513c9 0x113449449058896))) (q (q (w 0x18f6232863c9253 0x18b223fc30108fd 0x6a442b462d88ae 0x28a61d9892090af) (w 0x248a294c3010a51 0x1ac34c49238602 0x1943964a2b8de2 0xe9c1754a2d8de2)) (q (w 0x105413b4a2f8736 0x4bc05a88f284ef 0x9d41ec84fc91e7 0xc4e18984889463) (w 0x196a50cca190235 0x85a519c4cf1036 0x15c0bf4a358292 0x4bc4cb4a3782ca)))) (q (q (q (w 0x28e61a48412932f 0x28ee1aa80db06f9 0x3ac3d6c7ad0f25 0x148c24b858e947b) (w 0x12fc10282030a16 0x4bc23b8423042e 0x13bc42888a6947f 0x253a520c4bf098a)) (q (w 0xfc0b3494f8ed6 0x3bc04d88ce9487 0xdea522c12f01e2 0x261c2024a4781b6) (w 0xaec41249878992 0x4bc3c9837901b6 0x165c30883f0904b 0x292e39987851493))) (q (q (w 0x293617583a106b5 0x293e0978527132e 0x1f241d985ef06b5 0xb42f945ef8f46) (w 0x1f241ae835b09de 0x53a2f9c12f0f46 0x20cc4454a518352 0x1ed2529c4731067)) (q (w 0xf4c27f47b588e6 0x71c0e784b694ab 0x267625e899c839f 0x196c29887970c85) (w 0x2fc52bc4cf0cca 0x296e3e288a494b3 0x2472455c8ab0999 0xfac28542b38566))))))) (q (q (q (q (q (q (w 0x4a408f491d89b2 0x29762ea82c0823f 0x4bc1f583ed0fc9 0x19dc2e0828894bf) (w 0x1e7e101879e94c3 0x298e201830107fd 0x19a2250c12f0941 0x4bc4154669825e)) (q (w 0x1b8609786e09057 0x2a28bc12f0a2d 0x4bc28d400b825e 0x149e09785268a37) (w 0x148a28ec12f0a39 0x4bc2c74523825e 0x164609785908b1f 0x14822c5c12f0b15))) (q (q (w 0x4bc2a14521825e 0x66609781988a87 0x151a405c12f1015 0x4bc4b34547825e) (w 0x1f9609787e492cf 0x16aa4aec12f12b9 0x4bc49d45ab825e 0x24d609789349277)) (q (w 0x233a062c12f0189 0x4bc4cc48cf825e 0x4be09786669333 0x2884333c5990c11) (w 0x2996291858e9443 0x299e291857702cd 0x2372534c0bf0fa5 0x237620a848f0896)))) (q (q (q (w 0x14d602f85170a69 0x29ae10b8a350282 0x29b60a685230ad9 0x21a45358179004a) (w 0x15cc0b34179817e 0xfb42884a6b8b16 0xf841cd87ca94df 0x4400b860e94e3)) (q (w 0xbaa539c75f0036 0x130c2214a758a4e 0x8540158a6c94ef 0xc6c2584a798426) (w 0x19643d884950a16 0x10aa53dc6610c96 0x6a40974a7d8422 0x3c410c80dd004a))) (q (q (w 0x6644b24a7f81d6 0x259611782228333 0x2a061f283e10bb5 0x280a060c2570181) (w 0x17441604a03845e 0x134c3d54a838bb6 0x2a1e24787e0950b 0x20c2544c0bf01d9)) (q (w 0x232448e835b005a 0x123c3928463069a 0xc6c207839912c2 0x142c23c833107be) (w 0x123c269865d096e 0xbe417a82f10f0e 0x1ec432d87c908a6 0x285c330864b0cb2))))) (q (q (q (q (w 0xbc63bf87410dde 0x297217ac47b0fc9 0x11b427c42f98a4e 0x23261aa85d689f3) (w 0x103a52ec2470451 0x6cc2134a8b879e 0x91c4b24a8d835e 0x2a1e2258a86951f)) (q (w 0x229c1db8a411211 0x96410c48a784be 0x290612e87e49213 0x1952548c13f0305) (w 0x15a42c54a93835e 0x13541d084ea952b 0x2a66415817c952f 0x16aa4c4c27b1311))) (q (q (w 0x124c3f24a9b89d2 0x20e431788d4953b 0x2a7e26984ec8c5f 0xa42550c27b1509) (w 0x11d43f247d18fa2 0x17ec4524aa388ee 0x2a960a082128bf7 0x2a9e54287dd0511)) (q (w 0x572554c1390869 0x80c1094037806e 0x2ab61d0834e9557 0x2abe09e81ed0305) (w 0x10544a0837713d1 0x222607088889563 0x2ace06d80b301d9 0x2ad60a182a70851)))) (q (q (q (w 0x2ade0b282bf11ad 0x222519c0bf1465 0x26741bc4ab984fa 0x9d452a4abb8632) (w 0x25342a34abd88da 0x2814078898d007a 0xf343a089270172 0x295427f86b10732)) (q (w 0x19942aa872508da 0x1dfc268865b0f92 0x17043af8291048e 0x1dfc22e84d10cca) (w 0x1d024a6c6ef03f2 0xe641d084130702 0x13ac19889230fca 0x118c23984b914f6))) (q (q (w 0x196c3d187970e4a 0x117426886610c96 0x104e269877f0dde 0xbc41ef83311515) (w 0x1dd424788a50f8e 0x9fc35881270826 0xa44147894904be 0x1e0c28984d3108e)) (q (w 0x17043af81f9129a 0x1ec432d87a30cca 0x1344330864b0cb2 0xbc63bf86ef08ba) (w 0x104e078805b0a45 0x1c1a491c3811365 0x212a4a6c6b1157a 0x145427c49b38b22)))))) (q (q (q (q (q (w 0x1e0c1fc83ff0732 0x28161f3875089f3 0x134433187cf09f2 0x1bbc178877f08ba) (w 0x2a2e32e877489f3 0x1ec455fc8a50ee9 0x1dfc22e84d10cb2 0xbc427c8a0509a6)) (q (w 0x13aa178c7870dde 0x21b227cc4d5070e 0xe7442546ef8732 0x149a436c3ff0806) (w 0x13b2502c0db01ba 0x2afa560c4d704a2 0x2a2a55fc7b109b2 0x123c3ba4a8b8606))) (q (q (w 0x2532562c4b71587 0x1f92563c25504b6 0x2b1455d8ac71516 0x1ec43258abf0522) (w 0x196433085c10f42 0x1c9423184d10cca 0x9f413f877f0ebe 0x2b1622887749517)) (q (w 0x2a2e3c3877f1516 0x19643d88ac30a21 0x2a2c3c3877f099a 0x2b143bf4a8b8f06) (w 0x2a2e54587509587 0x12ec06e8a6b0885 0x1dd424788a50fae 0x5cc231827d158f)))) (q (q (q (w 0x19643d888170f42 0x2b0c3bf82f1099a 0x118c49c8ac69593 0x1ec440b87a102e6) (w 0xbc426686591586 0x7cc0f487870efe 0x2b2e0d587e4958f 0x2a2e5458ac70ea1)) (q (w 0x134c13f88471591 0x1dfc266865b0f46 0x1e1a563ca8b0f0e 0x19643d88ac70f22) (w 0x2a2e3bf8a8b099a 0x1d42563c4d31149 0x231c3c34a8b9516 0x1dac3ed84349593))) (q (q (w 0x9740f98288959b 0x2b464258402959f 0x3740e681670af2 0x123c25d87d70886) (w 0x118c55f8775114a 0x1e8417881730e4a 0x1f3c32c87b1102e 0x2a2c56184d10cc6)) (q (w 0x1dd63c387510efe 0x11b41ff86ef0515 0x17043ba87831516 0x134433187cf0cca) (w 0x2b22377cac30efe 0x2b0c3bf86ef0eea 0x2fc05c894c8ddf 0x37401385268eeb))))) (q (q (q (q (w 0xbac07580f101b6 0x1c9423183ed07d6 0x1dd43c383050dde 0x20544c687830ebe) (w 0x134433285550eea 0x1dd63c1875f0efe 0x297c18083090961 0x9fc13e829103e6)) (q (w 0x170439284630a12 0x1344330864b0cca 0xa2c4a6c6ef0efe 0x1dfc26886650b82) (w 0x11b427f82470f0e 0x1e0c3ba8741079a 0xe042054a8b8ebe 0x2b0e0568a22957f))) (q (q (w 0x91c392846314fe 0x29fe1e6846d09fe 0x43c075809f01f1 0x2af43588a23015a) (w 0x163c2ad8a7f0e0e 0x9fc13e829103e6 0x14c42aa85c108c6 0x1dfc26886650aca)) (q (w 0x91c377878707d6 0xa2c1e6846d09fe 0xf3427f82471516 0x1e0c23687750e82) (w 0x134433285c10ebe 0x1e1a04fc7510efe 0x27c377875107ce 0x103a04fc77f158a)))) (q (q (q (w 0xa84566410f8692 0xe1c27c834f08e6 0xbc423681a3033e 0x10aa0cfc09f0dde) (w 0xbac1ac856f0296 0x134c1f6884709d6 0xbc40b9872508c6 0x27c23980bd0dde)) (q (w 0x1e8c0cf87970f0e 0x6443b58a290f92 0x196c38382f1015a 0x68e3bf809f09a2) (w 0x14742ed83ed0f0d 0xecc06d80dd004e 0x20544c680eb01e2 0x1c94231819f0346))) (q (q (w 0x1f2433285550dde 0x1d44268865b0f46 0x67e383877f013e 0x91c3b5813914a5) (w 0x8bc0048191044e 0x1e8c3cb809f05e2 0x118e18084b88347 0x5c4116827b0515)) (q (w 0x1ac417d80d904be 0x2b406880cb01d6 0xbc411781a31406 0x19942aa85c10cb6) (w 0x68e3bf809f09a2 0x1d02178c1f100bd 0x67e0cf87070346 0x11e427583010961))))))))) (q (q (q (q (q (q (q (q (w 0x1984325865b0f46 0x27c4a688bc8347 0x96414587870efe 0x1d4426886650b82) (w 0x27e0cf877f013e 0x163a0cfc4730961 0xf8c17dc27f04fa 0x1dfc562809e88db)) (q (w 0x156e45c87aa813f 0xbaa358c34d0bdd 0x12ec22146ef8642 0x1c9624788a50e0f) (w 0x25aa3a0c39d0fc9 0x7442214751875a 0xc84527475f839a 0xb0419084b68ed7))) (q (q (w 0x37428d85cf13ee 0xd343c9837901b6 0x1dfe32c87a10eeb 0x1e0e02b80dd01d9) (w 0x11c0c047878a4e 0x25ae160894d8082 0xbac2e78a0506fa 0xc6c25b4a298b2e)) (q (w 0xe3c5148a4f864a 0x1dfa529c7751453 0x28a426786610c96 0xa5432c87a10b0a) (w 0xd341ae835f060a 0x192c474865b0f92 0x133c33281f90cc2 0x1f241a6835f054e)))) (q (q (q (w 0xbea3bfc4cf0cb6 0x912514c65504b6 0x9ac0d280fb0506 0x1ae403f80810bbe) (w 0xa545294a7f813e 0xd341ae835f060a 0xc7c1be4a5391d2 0x8cc0d7858e9517)) (q (w 0x6040c18523039a 0x39406e88e30caa 0x5f4549814e957b 0x2b164cb835a9527) (w 0x1f1c259830313ca 0x149c2b68a93087e 0xdf452782bf0a46 0x16141a68abd0f26))) (q (q (w 0x1e8432d87c90cca 0x23a405980bd0cb2 0x133c330864b03f2 0x149c15f837c9593) (w 0xe1c1a74acd940a 0xd3e2e582eb0412 0xafc0c0803d117d 0x133c332858502ca)) (q (w 0x8ec11a828895a7 0x27942124ad58b26 0xe442ed82a306b6 0x2af43c9837d063e) (w 0x1f243328585069a 0x19643d0865b0f2e 0x11ac05980bd099e 0x148c28e8ad50ca2))))) (q (q (q (q (w 0x19942e0834d159a 0x2f426786590f42 0x2b4e20a8ad30166 0x238c32a82331535) (w 0x276c46b8aaf02c6 0xa5c39186c3134a 0x1f24332858515a6 0x196440b865b0f2e)) (q (w 0x24a24edc0b9099e 0x9a40a5865109ca 0x2a342b685ad15aa 0x238c32a85230466) (w 0x9a620a88171282 0xd6a120c2410b39 0x1942272c2a3127a 0x162623581970b12))) (q (q (w 0x16b62e582091499 0x2b541df838b0ca1 0x1e8456685230c1a 0x240c0bb88d4927b) (w 0x181c2ca8a4d88ce 0xdf41c7831f077e 0x24f406d8ab30f26 0x1e5c33285550b82)) (q (w 0xc1414a820b0f42 0xd341af82a706ba 0x2adc20a865b0f92 0x24f62678659102e) (w 0x24ae41282bb1255 0x19442358a8d85d6 0xd34566852315aa 0x24a254dc8170f42)))) (q (q (q (w 0x58c0bb87e50902 0x5f409e84a095a7 0x240c569413d91aa 0x1944103813d02ee) (w 0x81e20a881709a6 0xfc43088a4d0b2d 0x1e4c1be831f040e 0xe8454d80db1566)) (q (w 0x16142aa85c1069a 0x1e8432d87970cca 0x196440b8ab7082a 0x16245464207899e) (w 0x27e406d8a050016 0x2adc103893d0746 0x196440b87a1082a 0xd7418282950416))) (q (q (w 0x1f241a6835f054e 0x25d2250c4cf0cb6 0x24f61f683790642 0x14742c4892b0bb5) (w 0x205c3d0834d0016 0x166430483be9257 0x16142508a528b33 0x192c32c87a10cca)) (q (w 0xd341af82a70cc2 0x1286267865b0f92 0x254196807f058d 0x7e4250460985b2) (w 0xe3c30683be8943 0x1e841be8379140a 0xd7c18282950cb2 0x196c3e4834d06ba)))))) (q (q (q (q (q (w 0x2a6e17283be951b 0x2ace20189f706f1 0x23a4529878f145d 0x16144fc8a0503f2) (w 0x192c32c87a10cca 0xa9c14a835d0cc2 0x196c3e4834d06be 0x5dc09e4ad3899e)) (q (w 0xb041f881971206 0xc7c2e185cd0b2a 0xefc1038a52827b 0x19942c2813d0c0e) (w 0x196440b87a10f2e 0xc1414a86610c96 0xd341af82a706ba 0x133c32d87c9071e))) (q (q (w 0x4f60fc8ad300ae 0x24aa0bbcad30941 0xe8c4fc80db01ba 0xd7c18282950cb2) (w 0x196c3e4834d06ba 0x11cc2cc4197899e 0x123c32e82bb123a 0x19643d88817120a)) (q (w 0x65c37a86610c96 0xc1414a820b082a 0xd7c37682a706ba 0x133c32d87c9069a) (w 0x104160420782ee 0x28142e8837d01da 0xe3c52782eb0bb6 0x19942aa82070eea)))) (q (q (q (w 0x198432586590f42 0xa9c1ae8305052a 0x196c3e4834d06be 0x81e0bb86ed099e) (w 0x106423088610c11 0x78415086650aaa 0x1f241a6835f0692 0x1a2409484cf0cb6)) (q (w 0x5dc373820703fa 0x2a043c78ab2840f 0x281428e85d505d6 0xe6c4fc80db01ba) (w 0xa9c0bb86ed040e 0xd741af8295060a 0x1e8432d87c9069a 0x133c33187cf0cb2))) (q (q (w 0x82c0fc89da82ef 0x25341be420782ee 0x25aa250ca050a4e 0xd343c9837d063e) (w 0x5ac0ca8abc8b87 0x3740c0851b0ae2 0x12842ea85c301ca 0x1e843328585069a)) (q (w 0x2cc05e84cf0cb2 0x162623485888b87 0x17361d084d51155 0x170a304c1f91579) (w 0x5dc10385c383f2 0x73411985aa840f 0x2abc0c088e30caa 0xa6c4d281f90c5a))))) (q (q (q (q (w 0x82c1038723052a 0x2e426786650b0a 0xe6c2ed420782ee 0xde453183ff0632) (w 0x261a2d5c34d0806 0xf945408a2f0a52 0x147400585890b56 0x1e841a680dd140a)) (q (w 0x13642c986508a53 0x15c455886f51272 0x37428d85231256 0x1b7c32c87b1102e) (w 0x1f243cb841509ca 0x18b61a684cf0cb6 0xaec17583eb0de9 0x1394316879306fa))) (q (q (w 0x1f241a68415159a 0x19643d0865b0f2e 0x18b637686df099e 0xd613a83d30069) (w 0x2f4059862d0dd5 0x5de103820b02ee 0x3ba103c48109d9 0x9042c9462d8082)) (q (w 0x8ec2c94241897e 0x60c0e3816a8eeb 0x1740c1492b82fe 0x181c18f8594929b) (w 0xc141c783bf151a 0x1f241a6835d06be 0x281451746078cb6 0xd741f289f912d7)))) (q (q (q (w 0x133c32d87c9069a 0xdf400282c0934b 0x165c50287870b9e 0x11c0bf49db85d6) (w 0x5fe06e805706fa 0x374529c0db132d 0x1e841bc8a8d852e 0x7e40c14aaf860a)) (q (w 0x2af60138ab3805e 0x2aba56bc4d709d9 0x16141ae835f157a 0xd3432d87c90cca) (w 0x2b6646284cf0cb2 0x53c0c0818f02d5 0x15b4564892b14a2 0x24ae28d85230ae2))) (q (q (w 0x82c56c80bd01ca 0x36c332858502ee 0xde414b88c501ba 0x133c32c87a1069a) (w 0x36c14a899695b3 0x9c2c28ab295b7 0xd7c3c1830515b6 0xd74332855502ee)) (q (w 0x133c32d87c9069a 0x2cc4954add93f2 0x19942c280dd017a 0x2b7407284cf0416) (w 0x3fc4e7492b82ee 0xd1419f89b50a26 0x1e003840d0816 0x1a361ef87170d1a))))))) (q (q (q (q (q (q (w 0xe6434683e70e65 0x1f2449586c30d46 0x2b456c84cf0cb6 0x5fa346cadd0172) (w 0x15bc250852714a2 0x2c0a7817e9257 0x1e840c985890ad6 0x10ec11a86508327)) (q (w 0xbec26d80890516 0x15ae3d881ed12ba 0x2b54283843d0ca1 0x15b42b588e31526) (w 0x3bc02b852305f2 0x15542e083f1087b 0x267c49581930c2e 0x19942c280bd0166))) (q (q (w 0xdf418f820b02ee 0xd3432c87a10d1a 0x133c56e8ad9070e 0xdf418f8193145e) (w 0x1a344cf892b15b2 0x1e8456e80bd0166 0x133c33285850cb2 0x15ae1a6820b02ee)) (q (w 0x26d61f882e3069d 0xc7c2aa85c10879 0x267c0c987a106fa 0x19942c280bd0166) (w 0x26d41a684cf0cb2 0xc7c32d87c90326 0x267c495861706fa 0x19643d080bd0166)))) (q (q (q (w 0xd3426786650b0a 0x5dc56e868d15b2 0xbfc10441938416 0x198c3e78193080a) (w 0x1a344cf892b0b96 0x1e8456e80bd0166 0x5dc33285850cb2 0x1f242b5835b0416)) (q (w 0x64e1a684cf0cb6 0x1b2a21ec305132d 0x56407e81a514fe 0x265a2b5c229022e) (w 0x1b2e078868d804e 0x23144cfc0db01ba 0x19942aa86df02ee 0xd341ae835f060a))) (q (q (w 0x64c267865b0f92 0x1b7c0bb8996936b 0xd341ae835f060a 0x36c267865b0f92) (w 0x15aa4e7c19301ba 0x3c22b5c09f0d72 0x15544e78a51804e 0x1f241a6835f0cca)) (q (w 0x20c24e7c4cf0cb6 0xdf4076831f004e 0x155452889a494ff 0x1f241a6835f0cca) (w 0x29fa4d2c4cf0cb6 0x5dc4da838f139e 0x19942aa86ed0dbe 0xd7c18286590f42))))) (q (q (q (q (w 0x196c3e4834d06ba 0x29fa4dac193099e 0xd7c1828793071e 0x1bd24e7c34d06ba) (w 0xc1c549c2f91226 0x1b7c10482e105fe 0xde42e586610c96 0x133c32c87a1069a)) (q (w 0xe2c45282f895ab 0x2b6636f83bf05ca 0xd3456c876b12e9 0x1f2437a86ed0dbe) (w 0xd341bc87b10cb6 0x1dae26786590f42 0xb8418083091525 0x198432586df0ed6))) (q (q (w 0x19643d0834d06f2 0xd3456a835b099e 0x1834267865b0f92 0x5642b580788ed7) (w 0x9d4114811b02b6 0x20fc37983d30ad7 0xb8c17e830707e2 0xf7c373812705c2)) (q (w 0x1ba41ac89971527 0x2b4267865b0f46 0x2b5634f86df0c2e 0xd3c56cc3ed0de9) (w 0x196c3e486ed0dbe 0x15ac379434f899e 0xe641a782fd0766 0x1dac1ef8ad506b6)))) (q (q (q (w 0x1ba41a686e7024e 0x2b4267865b0f92 0x10121a7c0d90d3e 0xf945408a2f12a2) (w 0x281428e834f0b56 0x1bb436f834d01ba 0x1e8432d87c902ee 0x133c33187cf0cb2)) (q (w 0x26d405c80b3017a 0xafc375434f8326 0x1bca2b5c6df132e 0x266c41f815b12be) (w 0xc1c1718a9307e2 0x1844316851a8ed7 0xdf418f86df0ed6 0x1e4c3d186e90ad6))) (q (q (w 0xd641a687a106fa 0x19942aa865b02ee 0x1a7c05980bd015a 0x19641a789b50172) (w 0x149a2b5c193099e 0x1bb436f82eb0c5a 0xe1c3d0837d063e 0x5c1a1832e8c23)) (q (w 0x177c0d2848d010a 0x3ec07e80790962 0x49c08b811b01fe 0x9d4114815b02b2) (w 0xecc18083090de6 0xd6c1cc861105fa 0x1ba435c86e70ad6 0x1f24332855502ee)))))) (q (q (q (q (q (w 0x2b4330864b0cb6 0x2e434f80b3017a 0xae43c983df136a 0x19643d0834f06fa) (w 0x27c0c9834d099e 0xd6c17f898682ef 0x149c197c2eb145e 0x5dc1f080ef0082)) (q (w 0x19942aa86ed0dbe 0x2cc05e865b0f92 0xd341be831f136a 0x19643d0834f0f26) (w 0x20e20bbc193099e 0x25742c9891d087e 0x20ea0c9c2e91272 0x86410182551056))) (q (q (w 0x19440c9870d0282 0xba41c582f9082a 0x148c3d883bf05ca 0x13a410c4193852e) (w 0x1dfa174ca590282 0xe841748705104a 0x37429885850326 0x1f241ae835f060a)) (q (w 0xa5c3c3860d0cb6 0x19643d0834d06f2 0x19942aa88c501b6 0x220a1a1c103099e) (w 0x2aba1a7c46508d6 0xd7c32c88c50686 0x196c3e4834d06ba 0x29341754343899e)))) (q (q (q (w 0x205c32d879705f2 0x238a21fc2970cb2 0x13a649c895d1452 0x5042b5c2570431) (w 0x10fc17384e90e1a 0x16140c983a301e2 0xd7418287b10a62 0x1e1c30680dd0a46)) (q (w 0x19643d08379052e 0x19942aa88c501b6 0x196c3e4834d06be 0xba43504193899e) (w 0x19942988193113e 0x196c3e4834d06ba 0x23145578343099e 0xd341ae835f0cb2))) (q (q (w 0x2af4267865b0f92 0x19942c2834d06be 0x64e267865b0f92 0x2fc05e87050c11) (w 0x36c33285850326 0xd341bc8297118a 0x5dc26786590f42 0x276c20a81968327)) (q (w 0x1c14386860707da 0x19643d086650aaa 0xd741828295071e 0x196c3e4834d06be) (w 0x95c3034197899e 0x29640a0821908ca 0xd7c14a86650a62 0x133c32d87c9069a))))) (q (q (q (q (w 0x2b6c53f4197832e 0xa543c187a10e0a 0xd0e3c18a5285cf 0xc1414a86650aaa) (w 0x1f241a6835d06be 0x814328443f8cb6 0x273c346846b08d2 0xb9c21f84e981da)) (q (w 0x1e0c32c87a1032e 0xa541c786650aaa 0xd341ae835f060a 0x65e267865b0f92) (w 0x281417583ed0e19 0x4f4076443f8e0a 0x1554174843f06fa 0x19643d086650a62))) (q (q (w 0xd7c1828295071e 0x65c44f834d06ba 0x133c32d87c90326 0xa541a1413d82ee) (w 0x1e0c3d082e709d2 0xd7c1828295071e 0x155409e834d06ba 0x196432d87c90cca)) (q (w 0x4f60c98177099e 0x133c33285850c11 0x2fc38286f70166 0xb9e1f5870c832f) (w 0x1bdc17581f90941 0x170a173c2e70e0a 0xc7c17384e5082a 0x16141a6819706fa)))) (q (q (q (w 0x196c3cb87c90cca 0x2cc26786590f42 0x164a0cbc0bf0dee 0x1bdc30442e78a46) (w 0x2b2416042e98e0a 0x24ac2ea80ef00ae 0xdf418f86f7032e 0x1e8405f80b305d2)) (q (w 0x19942aa85850cb2 0xbaa0cbc34d099e 0xfac1f684d30d62 0x5dc0cb819285d3) (w 0x2acc1af413d827a 0x196c3e4834d017a 0x16c26786650b0a 0x2b4c557413d827a))) (q (q (w 0xd741af88c50cb2 0x133c32d87c9069a 0x133c3328555124e 0x65e15188768327) (w 0x2f428e87050b55 0x231406d80dd0326 0x1f3c1a68379052e 0x133c32c87a10cc6)) (q (w 0xd0e18c84028327 0x29645028465145e 0x231433187cf054e 0x19643d08379052e) (w 0xd3405f835d06be 0x1b2c267865b0f92 0x2fc1ae835f074e 0x36c06e82970326)))))))) (q (q (q (q (q (q (q (w 0x15541a688c506f2 0x1e8432d87c90cca 0x3ba0c9c4cf0cb2 0x147450284a180ae) (w 0x19942aa8a8105d6 0x2f41f083e5099e 0x64c38289a50166 0x1f241a681970dee)) (q (w 0xcba0cbc4cf0cb6 0x2f405981971256 0xd3437b8705134a 0x196c3e486650b0a) (w 0xf9426786590f42 0x4f40bb819307c2 0x2fc3c289a4832f 0x64c1f381971386))) (q (q (w 0x133c32d87c9027a 0x51c10c413d82ee 0xe2c377419384aa 0x148c17d850f0a22) (w 0xa9c0c98a05032f 0x37406d8305017e 0x155437a86cb065f 0x1b7c3d886650a62)) (q (w 0xd741af83050dda 0x196c3e486dd017e 0x19643d0834d06f2 0x231406e80db099e) (w 0x27e2274c13d02ee 0x2b641754593940a 0x1bb436f82a70b26 0xd341ae835f060a)))) (q (q (q (w 0x196c3e484e9071e 0x5dc36e80bf099e 0x9c44245ab827a 0x1bd41f682eb140a) (w 0x19942aa85ab139e 0x1bb436f86590f42 0xd341ae835f060a 0x1b7405f84e9071e)) (q (w 0x133c32d87c9027a 0x974103417782ee 0xb0421d8650840f 0x1ec4172838b123a) (w 0x13a60a7817c871f 0x23a22d5c24d15ad 0x149c0cb45c383f2 0xaec0b187e4832f))) (q (q (w 0x18464f0858a8c13 0x1a8639286491329 0x60a377c0231295 0x8623b5c0230056) (w 0xbaa3bfc13b04aa 0x1444287832109b2 0x1dd4190859a8f0f 0x24dc25f886f0a16)) (q (w 0x136c119850e8eeb 0x7bc0f2858a9073 0x21de184848283df 0x227e1d983a10bb5) (w 0x2a6a495c2511555 0x1374328494b85c2 0xbac49282410b16 0x1474293881705f2))))) (q (q (q (q (w 0x90600585890a46 0x10f61ae843d06bd 0x1376170894b1589 0x8e61c5823909bd) (w 0x1376293860d09b9 0x118a26fc4bf09d5 0x293c1c385990612 0x2546106865088c7)) (q (w 0x257e09d82610431 0x266e10485c90ad9 0x9ba0d2c09f0349 0x27c135426f813e) (w 0x20a604f882884d7 0x42136c09f04d9 0x27c00b4011813e 0x6e04f801a802f))) (q (q (w 0x27c24bbc09f12ed 0x27c4f749b5813e 0x23ee0d788fa813f 0x8b24edc0110c29) (w 0x58c0be49e181c6 0x4f60b9813c93df 0x4c641f81310835 0x67e18d8325033d)) (q (w 0xbaa20dc51509f9 0x1b0c05982a3159a 0xd344c2835d06b6 0xc9431a87b893e3) (w 0x1b0c1518a49063e 0x204231ac34d06b6 0x28a63868811817e 0x13e4524831b1221)))) (q (q (q (w 0x5c4ed491188e6 0x4d411349db8036 0x194e1508652949b 0xfc617082e307e1) (w 0x294e008801b0bbd 0x2b3252cc415084d 0x2a4e1a687030166 0xdf254dc04313d1)) (q (w 0x3bc2938aab8082 0x2abe1a680b3140a 0x5da559c4bf0425 0xbfc1754abd845e) (w 0x19942aa8987155e 0xb436186590f42 0x132432d87c906b6 0xf941f0898d069a))) (q (q (w 0x92412a858e958b 0x82431a877a9593 0xc7c1be8a050b96 0x19643d08ac51492) (w 0x1f241ad802d0d86 0x26341a684c90cb6 0x18d415187708c6b 0x263405681770322)) (q (w 0x132432d87c906b6 0x3842f04635869a 0x1e8c41b84ee95a7 0x2b455e84c90cb6) (w 0xe4631a8391131a 0x2b14151819f1491 0xd6c36186610c96 0xd34264865b0f92)))))) (q (q (q (q (q (w 0xdf406e8996833f 0x2b140598a49063e 0xb436186590f42 0x132432d87c906b6) (w 0x67e0cf898d069a 0x2754549861707e1 0x1e84562819f060e 0xb43d186c30cb2)) (q (w 0x132432d87c906b6 0x67e1c8898d069a 0x1b0c330864b1221 0x67c1718ac50f92) (w 0xfc6264865b0f46 0xfc41a68a930b59 0x67c17282e3017e 0xb436186590f42))) (q (q (w 0x132432d87c906b6 0x67e1c8898d069a 0x1e321c8cab309dd 0x714136419f833e) (w 0x2e43fd86b687e3 0x1f241ae85ad815a 0xd3455e84cf0cb6 0x5bc0c5419f833e)) (q (w 0xd340cf8a288c2f 0x18d605e8aae833f 0x23a361c4730855 0xe1c52448378102) (w 0x1e8431a89a49223 0x132433286590aaa 0x3ba4d2c3e5145e 0x24440cf405580aa)))) (q (q (q (w 0x28a60f9814c9223 0x692303ca510c0d 0x46c08b807501fa 0x159c0a64a4984de) (w 0x13b428b84230362 0x1a3c10c84bf005e 0x2fc06e80db1466 0x5544b24a33827a)) (q (w 0xa1414181a4955f 0x1dc411682710507 0x1dec22387b902c2 0xc7c192837d01b2) (w 0x205c52582718db6 0x2af426486590f42 0xecc1c3834d0e1a 0x67c1db86b70752))) (q (q (w 0x24445198a8a9497 0xecc1d48733069a 0x19942988259033e 0x19643d0865b0f46) (w 0xd7a525ca4b0992 0x9c40568599060a 0xe1c1a681030ff6 0x292c3c68733033e)) (q (w 0xfc45574271957a 0x2ac4223877102ce 0x9c28d877b0ae2 0xc7c19280dd01b6) (w 0x24441af89f901e2 0x9c435b83b50172 0x1b6c09e86f5069a 0x19942aa8a4b0f1a))))) (q (q (q (q (w 0x205c3d0865b0f92 0x1ccc4d284cf0cb2 0x292c3034271833e 0x1ccc4d286650aaa) (w 0xd3405f835f033e 0xfc6267865b0f92 0x30426184410ef5 0x244418f832507e2)) (q (w 0x1c3405f835f060a 0x1f2440b89a504e2 0x199432d86590a62 0x1ccc0cf834d099e) (w 0x2814528835e833f 0x1942138c34d0c6a 0x28d4293841f0472 0x8e61af8217042a))) (q (q (w 0x1421f8c15112c9 0x1d62028c16f010a 0xe4a0b7c6ff0322 0x17fc1bc439389aa) (w 0x14c412c8a328c0f 0x133c32d87a30cca 0x2446017843c8c6b 0xd7c1ae82170472)) (q (w 0x9540a382128473 0x28ce0f48288934b 0x29b2525c01714a5 0x29d2529c02f04aa) (w 0x9c45174a6d854e 0x247c120427187fe 0x203413482a3082a 0x64428e8771113e)))) (q (q (q (w 0x1e5c39980ad017a 0x1bd4386877b0f46 0x9a652888248483 0xd7c1ae83050742) (w 0x36c06e88a10482 0x2af43bd82bb0b82 0xd341bc813d0e1a 0x196c3e486590f42)) (q (w 0x231426786650aaa 0x13fa120c19f0e66 0x4e4494880d88e2 0x9d455782230ee2) (w 0xe8c134491f8ef6 0xe64182891f0d6e 0x1e342d6835f06ba 0x1c3455e877b0482))) (q (q (w 0x1ccc09e86f5069a 0x15540cf88c501ba 0x1e8432d87c90cca 0x12da120c4cf0cb2) (w 0x1d7c47142698926 0x148c0c9858f124a 0x80c2618817087a 0x2fc32d87c90472)) (q (w 0x199429880db0c6a 0x90439988c501ba 0x67c1a684cf0cb2 0xd3405f835f14a2) (w 0x155432d87c90482 0x67e3bd84cf0cca 0x298c502831905d5 0xf9c05e840311f2))))))) (q (q (q (q (q (q (w 0x28141744239852e 0x16b60b889e08483 0x1ff2122c2450349 0x247e13686358506) (w 0x38c3074a8b84e6 0xa9c2c94ac581c2 0x12040a54ad586b2 0xd7c2128429017a)) (q (w 0x1d6c4f8841515aa 0x4f41a682e90ade 0x1e8432d87970f92 0xfb41f584c90cb2) (w 0xf9c0bb816f0e2e 0x2b1448f414b833e 0x1b1c4e580090372 0x5bc0a5876282df))) (q (q (w 0x67c1f38177157a 0x2cc05e85268297 0x109656a8a7e82df 0xfac3328555131a) (w 0x1e841be829705d2 0x196c358834d0cb2 0x12060cf84d30992 0xd6441882c30261)) (q (w 0x1e8c24080b3017a 0xa5c17483ed07d6 0xd3432c87a106fa 0x134c264865b0d62) (w 0x18b40b74131833e 0x19942aa813106be 0x1e841be829705d2 0x196c3e4834d0cb2)))) (q (q (q (w 0x1aba098c19f0992 0x2b34161c7790ff6 0x120605c80b3069a 0x1fee3b787fb0d59) (w 0xbac27284150585 0x2e43fd80bd0902 0x196c3cb87c9069a 0xfb41f586590f42)) (q (w 0x64455e8297033e 0x19942aa84248903 0xd7c4c6830505d6 0xfb41f5865b0f92) (w 0x19643d0837d052e 0x10961a6819f0992 0x10940bb84810991 0x1e841a6837d0262))) (q (q (w 0x164a098c4c90cb2 0xc14175848194a2 0x25f4093800689cb 0x228405e82410d46) (w 0xf7c264865b0f92 0x1e098814b033e 0x45c11580fd0fb5 0x1ab409381dd04d6)) (q (w 0x9041538191149a 0xd7c40e8399052a 0x1f241a68007131a 0x67c1ef84c90cb6) (w 0x2af409880d90296 0x8d42c6400782ee 0x142428186510516 0x2ac43dc84150ae2))))) (q (q (q (q (w 0xd3405c87fb0586 0x205c33285c1027a 0x2af41bb84c90cb2 0xa54272414b81b6) (w 0x1c0a5898d06be 0x15541a681310322 0x132432d87c90cca 0x67c1f683eb02ee)) (q (w 0x19942aa8480800f 0xfac4c6830505d6 0x2b41af829507da 0x132432d87c9069a) (w 0x1432003c007033e 0x5441414131892e 0x23520a5c26d12ca 0x77613f850502ce))) (q (q (w 0xe8417580bd1409 0xde414b84d30d62 0xd7c1ad86590f42 0x132432d87c9069a) (w 0x25d4190819f118a 0x1e841a683790f62 0x8d60cf84c90cb2 0x90618483011225)) (q (w 0xe3c4a583bf05f2 0x5bc17385d50c1a 0x19641a680bd0172 0xa5c26486610c96) (w 0xde402287b11272 0x26c1ad86590f42 0x196c3e4834d06be 0x8d40cf88c50992)))) (q (q (q (w 0x1f241af8239000e 0x231433187cf0cb6 0x1e841a6800706f2 0x12060cf84c90cb2) (w 0x139604d83590be5 0x10ec2eb80a10ee9 0x13944c683a11506 0x25d4358827f0642)) (q (w 0x24e432d84d3118e 0xde402282970f62 0x132432c87a1069a 0x27c2050c19f118a) (w 0x1fec15d8415143e 0x1f241a681910586 0x2e432c87a10cb6 0x7742ce42c3815a))) (q (q (w 0xd6455e82c283bb 0x19643d0834d06f2 0xb4173819f0992 0x1ec449c81770136) (w 0xd341bc8045052e 0x231426486590f42 0x1c24080a1033e 0xb0e2aa8a5082ef)) (q (w 0xefc12d82f10a89 0x17543068537071e 0x149c28d82e7032e 0x1ec449c86650b82) (w 0xd341bc8045052e 0x15120cbc6590f42 0xc140cbc197004e 0x23140508177131a)))))) (q (q (q (w 0x4f40cf84c9000e 0x1c46280db0902 0xd34294843c85e3 0xbc406d8a510f92) (w 0x155432d848102ee 0xa5c33187cf0cca 0x1e841a68379008a 0x1c46284c90cb2)) (q (w 0x1bdc54982e8800f 0x1be42584177817a 0x1664184830105d3 0xd7c1ad80b902ee) (w 0x1e8432d87c9069a 0x1324330864b0cb2 0xf9c1f683eb0dee 0x2a0a0bbc007033e))) (q (w 0x1bdc15189f10c5a 0xbfc18382e885e3 0xddc178883105d3 0x196c3e486650aaa) (w 0xfb437b86610c96 0x19643d0800707d6 0x178c19f0992 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,54708357927066548812030004),(4,103366241099924),(5,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(26,626466576951970530033482834068),(27,810742502202318997),(33,13208337187768711176199),(40,7305698876042572267655),(42,153933104422919),(61,1067447680156934276),(62,5517483923390293037753372413853702),(68,1720444884026376251),(75,7674638254519052542072),(79,9335115471767049879709),(80,2535600813986337430961136148717620),(82,130869245464505973024653331),(85,959366236768223379),(96,1387155418031472669),(98,207993875794555023565875363844),(121,10478448742390829391892),(135,9445746397716004733073),(140,66498484090639526938230929),(142,8265037665812069138574),(143,8302034716959037333646),(150,1026920227353051177),(151,51177427936563469212387987540404125700),(152,1720444884831682607),(153,1139538264442970285),(158,544992735355641897),(165,9334912788343341523106),(166,10773348923201055662084),(167,10773348927599370608644),(174,810742502202318980),(175,1026915284316102788),(179,1324083581899038726),(180,1324114368224616454),(181,1324114368627269638),(183,1842018981268070406),(187,299613529878632471329365327924),(188,419242000432821672316582341865980309872646),(191,846840451219166216171825692679),(196,8560081976655523119113),(200,125906229469332),(201,1387164214124453908),(203,18932517434458488525044199796905171103458342812270878445961234),(204,4649056922773817245740),(207,4649124500410815144021),(209,13909408048608015351885),(210,102266259734690),(220,101167217877140),(223,138554371571901),(225,71333560125763489279221905),(231,1657381842846081063),(234,130870278536229392593764366),(238,2531950547771073424039312666341866751905906946355100860422),(239,1071953480082833553),(247,1783483730447704105),(248,175925887344657),(259,1711436586065633325),(260,1459221259950268420),(282,309521583738566580927873065028),(284,7139722649295479755817131203289109),(288,13577375652584423661645),(290,7010609520408630935706),(308,13577272069241694453807),(309,851279847053607069),(310,1139514621721690274),(311,1139514621251829917),(312,3925396717717206674748859626585602371797663767),(315,107598235332395619655786537),(321,12819202210),(329,80273342496835),(334,887298196832829572),(335,896305396087570564),(340,1459212463857246212),(341,1468220762757849094),(345,7969952820925654245509),(347,1044961021926867077),(352,1468229558850871302),(353,238048898088965),(355,13826056326),(371,19949416080169151068422148),(372,111227816804426751960195124),(373,15053020595190753755202),(374,923326993851793540),(376,164714279970284201647331199233571596697604),(377,932334193106534532),(378,2535571103424878000936832075251758),(379,986377388634980484),(380,30830486412040401280090116),(381,1819524075560099884),(391,130307430326444),(393,130307430121613),(403,68629144009654251201440942259461283910),(404,272378244514564324466885181462),(407,285874471558487552848804186221488600065286847733342231),(417,1585320401457242183),(423,208915598762037),(432,309521885785468468857410125844),(435,8560320693827206938773),(455,68628007662391953244709155911043006470),(456,114859316620739711664037924),(457,126035128804232467466305562),(458,127558718496932),(459,122060556427421),(497,122408425186410819356295234),(504,103366241132713),(507,3449175),(512,1661881595122647120),(521,122414069709922598025052166),(523,218259904036963),(525,139103255101628),(526,1022576255403432186992226877477),(530,299613529878632471329364951060),(542,6896266878942124250284575321800708),(543,3651068964468805915670577011679236),(561,61147003087371706902721048117766389788),(566,314468810091802611547632033836),(567,1958094),(575,37783433336941040001228877),(577,13429788191944442740780),(580,130307430383788),(581,138554371571884),(591,76171071437359852419358856),(592,153934379532295),(598,1585326998728441905),(611,38387896219722907459764274),(622,3791295480421495988646941484513358049496317956),(623,1711436585126035507),(625,940942028867007175288410374204),(628,49187358565167906820731697376048496644),(632,3449189),(636,1711436585126060123),(651,1751936540138848260),(652,3481897),(653,1769950938648330244),(654,1787965337157812228),(655,68725651447861),(656,1751958533056086060),(657,1823994134176776196),(658,3318039),(659,1842008532686258180),(661,15385147558008749203476),(662,12581251468754743345222),(663,68725986992181),(664,3547445),(665,188572754493532),(666,19948751844240868136501252),(668,3318025),(669,3350797),(670,3318031),(671,3481873),(672,3547409),(673,1769972931565568044),(675,3173137230899041058820),(676,3514653),(679,3449113),(681,3514649),(682,3547417),(683,3219739),(685,945894393560854487196821405758),(686,3350811),(687,3416349),(688,227806659927749087301724176396),(689,1535787953321476144),(690,3547421),(692,3252517),(693,1387137824704405524),(695,3350821),(697,3252519),(698,3285287),(700,3350823),(702,2793769),(703,1337628469936914480),(704,19931512840),(706,3547433),(707,1787960941393371154),(708,15238812103564413272082),(709,1783483730447679532),(711,1819512527466643500),(712,1842030525603495980),(714,14352044320389790793794),(715,14499618272979467206722),(716,2515281263158786803703400460992540),(717,14942340130748496445506),(720,3579091736498750930966),(721,8191210155471317213334),(722,11400574283493642354724),(724,115154169283443240294711316),(725,208915598770235),(726,104465954054279),(729,3350847),(730,80273342496875),(736,3547457),(737,202317321011241),(739,3252549),(740,3318085),(742,563016479982395452),(744,3252551),(745,3318087),(747,1878068121400131634),(748,3318097),(749,14610298737421724516418),(750,3318109),(751,756685010740740136),(752,1026900988382969956),(753,954843394345042004),(755,1134987379439861884),(758,32644834516286960214335529),(759,15385147574503101579341),(763,3579091739247999860806),(765,38387896242240905932324934),(766,125909182677205),(767,3514711),(769,80273342496894),(770,80273342496854),(771,1932095923027591238),(772,144296839210555928168030771995941166981159),(773,80273342496870),(775,1008886589873487968),(776,32040297616812779986280454),(778,810728206269186100),(779,70124486727690471777304711),(782,2892057),(784,436899746759016496),(785,657604719426961424),(787,1387163114612752404),(788,1139511872942481555),(789,267426484283635822124312592404),(791,272378244514577812723161440294),(793,3449191),(794,6789190043629247545494),(798,307042076661112988414421516332),(800,1720444884831576111),(801,881506399244266231986032812052),(804,101165136601127),(805,3481969),(806,125907236061293),(808,1860053722890649650),(809,114856402210834595111804988),(810,66527433293872),(811,126034354072493372836585513),(814,13577375654783514107952),(815,138548934582325),(819,12876304794493026664514),(820,51177427936563469212387987541813526534),(821,119860593524856),(823,92365487071272),(824,68726255165481),(828,3137905),(829,11843372695856515293204),(835,1153060608130384076),(838,30225949706249592599814150),(839,4464580473187864035348),(846,1031425481885687956),(848,945894395663963468229256208478),(850,66527433310268),(856,15385147574503235821645),(862,25233924197),(865,13134644787616005259300),(869,693276647949519203536243671046),(872,544992733073637405),(873,945892588104301574292467490895),(876,1616862093402497118),(880,484579372508127609298420768501293839138852),(887,10920940888539839766533),(892,98964570234932),(899,13208422760010325221414),(904,66527433310225),(906,828761848581095557),(908,98966516506685),(910,8120664112),(912,544994935519707184),(914,115465624213968196417077286),(915,3984965147611575386129),(916,21476384816),(918,80273342496888),(920,103366442524805),(922,1747442840008957956),(928,20771337609745775615891122542405337132),(936,1585335794821341201),(943,13208337187768711503919),(949,10920940892388331790341),(959,1387137825308483604),(961,1261055727171174407),(963,8276168942867201469388755357417534),(967,12618036870511105556559),(968,1720444885033271358),(969,1540282755446382614),(970,115465033918152339079282710),(971,3416421),(972,33249445004552116728627268),(973,1265563178176659478),(974,423386198426435592),(975,1387155418501308469),(976,3383639),(977,3416445),(978,4612235510914550038588),(979,4612235516962065334364),(980,4612235513113774637133),(981,1720444884832018494),(982,1265563178176782358),(983,1531274456680013844),(984,3383679),(985,3137917),(986,38388006927213896558936144),(987,169330361147421),(988,13208364209916567396422),(989,3137913),(990,3468402264857574031380),(991,3121473),(992,3579091739247999860758),(993,4686022494356415168604),(994,210562987049040),(995,13577348634285194215472),(996,3416405),(997,3579091739247865643028),(998,129757741613225),(999,3514721),(1000,436900847075950640),(1001,279256165802983444),(1002,3449173),(1003,115465033918161135642271766),(1004,18791702536),(1006,3137857),(1007,945882303675396962261567692846),(1008,38388006954236044078727216),(1009,114907086069852),(1010,262470492037476332793191841836),(1011,959370087072440467),(1012,544968543817842724),(1013,126035128867289459990429732),(1014,1153060607593193629),(1015,1139529467276009620),(1016,3416373),(1017,25692699239116721896177684),(1018,1535756613347213332),(1019,16913375373),(1020,257522057164249056065618214932),(1022,855785096015585430),(1023,25703202864),(1024,454896551270359060),(1025,3514709),(1026,1044936279962443912),(1027,1153060605445120093),(1028,28253823080),(1029,6896281739058667973788143892611076),(1030,139102986403949),(1031,66527433310256),(1032,4464580490782197825589),(1033,66526158282805),(1034,544983389372448788),(1035,3383655),(1036,1720444883154198590),(1037,15384967400829514850324),(1039,572025879065509936),(1040,3121529),(1041,21475328041),(1042,3813571725788028250200155760373684982306095108),(1043,1031425481885589637),(1044,1135034664815788228),(1045,2150190453584585897409895756611588),(1046,235851754487888),(1047,1878069772278267964),(1048,262473514794756239832709087236),(1049,940942028867007175288410308644),(1050,12618144956902162448454),(1051,6494042131851214160008),(1052,1720444882952626235),(1053,1333121018595975206),(1054,1139511872942481541),(1055,1711437685778645084),(1056,4612235510914550038581),(1057,563017030878871612),(1058,563017030878797872),(1059,208915598884909),(1060,1711436586065240109),(1061,15053020599039849799746),(1062,193520556818449),(1063,1711436586065633372),(1064,3121493),(1065,37783433251362199170162708),(1066,37783433354950489835978772),(1067,114861087508177387602190381),(1068,1711436584052219964),(1069,15385147558010427047996),(1070,3023201),(1071,3984965147614998298672),(1072,18791604244),(1073,2531609),(1074,102770058244436240212721684),(1075,7674638254518985392264),(1076,1387155418031472676),(1077,104466222637213),(1078,123323420671528301392281666),(1079,1720444882952634419),(1080,22884302868),(1081,1265558230038773780),(1082,8120352788),(1083,13429788191944442880044),(1084,414377900465373204),(1085,34087612088337),(1086,32988570238996),(1087,18791702550),(1088,1878034033519509524),(1089,1711436586065690677),(1090,153935184723973),(1091,8117414157133615890579),(1092,14295474323),(1093,1711436586065633340),(1094,175925887311889),(1095,38387896264764402096791593),(1096,127558718431396),(1097,990910679572062229),(1098,1715922041267961924),(1099,175930249445405),(1100,123314455468337336381194306),(1101,13208364209916567248966),(1102,124825649627337670324174870),(1103,119688268305299409180672066),(1104,1531292598621872157),(1105,7674633757517434462344),(1106,1720444884832018526),(1107,37783433309910645069815828),(1108,38388006954236043609112624),(1109,563017031751532604),(1110,119860593524862),(1111,238045743972360),(1112,4686035992510107975709),(1113,8276168942867349097396086977994818),(1114,33249445004553216239992870),(1115,1607845547359404080),(1116,13208422760010325221446),(1117,9445746396616225038496),(1118,4686036011203080978492),(1119,544983389372465174),(1120,25703686248),(1121,4464580491881843671062),(1122,4464580491881843695638),(1124,15385134050510213890067),(1125,116556756279380),(1126,8191210148874247389329),(1127,3099395315889445421062),(1128,1603340847884836900),(1129,572017632124321840),(1130,13208364209916567396390),(1131,13208413748962578186278),(1132,1711437685778513980),(1133,1071978770998018193),(1134,4685936921015491215398),(1135,1139534415280119956),(1136,1720444885033402430),(1137,8120680496),(1138,13577299091390624038989),(1139,153933574111237),(1140,202317321011248),(1141,3023129),(1142,7969930302377627287687),(1143,13577299091390623776813),(1144,153937332322323),(1145,1823994134915096582),(1146,15301681193),(1147,1585336894333083677),(1148,1585336894333083733),(1149,49187399129987718919023747011690438662),(1150,140754468438109),(1151,1612358492567167043),(1152,103366240927781),(1153,1603340298196131876),(1154,1612358492500041798),(1155,193520556802127),(1156,1387177408263913492),(1157,53199119357155448965890183),(1158,193520556802125),(1159,1261034836450385940),(1160,56494218272293881969218881507607855110),(1161,13577375654783514107984),(1162,1603420021110669379),(1163,208924121587772),(1164,1711437685778587708),(1165,175930249560117),(1166,1720444884026613847),(1167,626454788412596275554473492630),(1168,126035128849273411609469005),(1169,8302034753247149031569),(1170,13208337187768912715823),(1171,153937332477957),(1172,544994935452770340),(1173,1387177408666705956),(1174,108211847831768195333365839),(1175,1837514832556367876),(1176,13134568226422474448964),(1177,13134550210374026240036),(1178,20605184100368234123130393486312914948),(1179,210015244607582),(1180,210015244501051),(1181,3431436709216217350150),(1182,115465033918169381509677135),(1183,18858582120),(1184,13208413748962577801223),(1185,140754468700269),(1186,14094897809210108289103),(1187,68916630846242718391238756),(1188,175930384293947),(1189,12839492374438441771036),(1190,10920940892388331913233),(1191,1026940575633997924),(1192,124826092322162294972129317),(1193,10920940921525859852293),(1194,20736819220),(1195,76170185763930494244798588),(1196,3837138962656104972296),(1197,103911969849392),(1198,1819512527466668073),(1199,11363433064927097757716),(1200,119860593524822),(1201,4686022485557973049373),(1202,103366241099940),(1203,63473212927221098099327446318045315116),(1204,34088887173140),(1205,2150175606465433851069546549665796),(1206,959366236432547868),(1207,1711436585126035547),(1208,25568968752),(1209,972894630655205523),(1210,1720444885033402462),(1211,7859141737249185743005),(1212,1026922432013565992),(1213,108210667240147478123102255),(1215,1468220762757849127),(1216,13208337187768711651407),(1217,3407993),(1218,1531279404817883141),(1219,544992736026787920),(1220,101166210342935),(1221,14966907014),(1222,4464580490782332067860),(1223,1026913082138239016),(1224,13577290084191100600337),(1225,486445940870971409),(1226,1720444883556876350),(1227,30225949706249592599789572),(1228,562167573797991605099480959979389916266540),(1229,1319609671501783044),(1230,1720444882952806479),(1231,693276648355379100007599890452),(1232,3579091739248268337174),(1233,563003285842878486),(1234,1387164214124494893),(1235,23958855784),(1236,138553766912067),(1237,23018520596),(1238,990910679572783237),(1239,66527702065219),(1240,8302034753247350751377),(1241,262472608100405034161413668908),(1242,123709689569415),(1243,125908578640020),(1244,1139540462392541341),(1245,4464607518978239905862),(1246,1062977070777933988),(1247,36875853429412795251048468),(1248,1531270608053633077),(1249,186922681524277),(1250,9445746396616225063119),(1251,1387137825643929620),(1252,1031445275444158612),(1253,99517144924293),(1254,8302025743848535875744),(1255,56831393532348857358355310152226357268),(1256,175930249388061),(1257,1657385142991847465),(1258,1711436585126035509),(1259,1914090322020401200),(1260,4685968444013859700798),(1261,981897982156111924),(1262,981901280825409620),(1263,1139534415280120004),(1264,104465954029703),(1265,1031427681110368425),(1266,15053034108739421585474),(1267,4686036004055785652309),(1268,886453928013460644046087454726),(1269,4686036005155297280092),(1270,4686036005155297280085),(1271,89464348038147043567673380),(1273,6789194545579406041221),(1274,15385147558008279416877),(1275,1468229559052197894),(1276,66527432982548),(1277,563017030140936221),(1278,4686022500404198957150),(1279,14093884498193632993367),(1280,8154032906459895627836),(1281,117110136447109),(1282,1842020080779714564),(1283,8120336392),(1284,70124486754712069675851909),(1285,101166815166614),(1286,101166815191190),(1287,123709823819924),(1288,153934379515921),(1289,12544348973408069525524),(1290,125908847075476),(1291,25233924137),(1292,71637267518359673010102420),(1293,193520556744781),(1294,1585336894333091927),(1296,20605184100368234344513846969725632540),(1297,139103322153108),(1298,193528073035870),(1299,13208413752811003355174),(1300,10773348925949834731524),(1301,75324599894032),(1302,657600871001948200),(1303,123314344747336099095494722),(1304,1153060607123431581),(1305,175926021685295),(1306,11363649242107861958661),(1307,10920940922624901677063),(1308,9445746396616224669841),(1309,188022327394323),(1310,423386199433068564),(1311,34896786078917436165541591087193280535101471506436),(1312,2535563670948496279326199804018734),(1313,1324083581899038729),(1314,10330555025432120459270),(1315,1540282755446358035),(1316,626464157218677832465591206033),(1317,981897982156013608),(1319,1657381843852976176),(1320,153936258564101),(1321,2028411816040115190003808122060806),(1322,1139540463197847709),(1323,36573991008492343938850836),(1324,13134568226422474448932),(1325,4686022490508124471376),(1326,99516809379901),(1327,2576128491667288936085707345477676),(1328,209461126332464),(1329,193520556818509),(1330,262463237744553761983627837444),(1331,19948973304261589440970756),(1332,382840057213919282),(1333,32038674249289998237229062),(1334,17614319690375003757757909580850020358),(1335,14093884489945752133694),(1336,3579078225700204462100),(1337,1008926177124515936),(1338,262470492037476332790507159556),(1339,13208364209916566986790),(1340,51177306242105847302383458256748167174),(1341,13909417055807135875151),(1342,881445952805698018997334089749),(1344,119687567288493311217205314),(1345,262474119257666047147430658054),(1346,1720444885033345086),(1347,4686036001307274756144),(1348,1261054628464869384),(1349,76471531788647006091886742),(1350,30226355566147163803279364),(1351,99517145055293),(1352,89464347812967061796225029),(1354,1319612968828518444),(1355,1711436585126027349),(1356,3300654586388159899674493626128887334977028100),(1357,886453928013460644046087454743),(1358,2251609940426824538008949281472556),(1359,1711437685778645052),(1360,1720480069539831911),(1361,269902968825080357342314709038),(1362,11363649245956354228265),(1363,4686036001304657494064),(1364,129757741613093),(1365,12617964804666367746055),(1366,1531292598890307652),(1367,125906699329705),(1369,1387176309222187044),(1370,107598235323386772274356229),(1371,108203325431501441642864647),(1372,210015244632123),(1373,115465033918152339079438415),(1375,8302034753247149424800),(1376,1711436585125765173),(1377,139103322152981),(1378,123155436830816),(1379,1720444885033345118),(1380,1819512527668027438),(1381,2150158270771006118243477641109550),(1382,1012738319093439253098075930628),(1383,175930249560109),(1384,123323420585954960468557890),(1385,1026903737162039396),(1387,1711436585125773371)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744256,get4 s2744256 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744256 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc41be82e9087d 0x1e841a6802d06b2 0x1324330864b0cb2 0x5dc0cf83eb0dee) (w 0x294421f42e9800e 0xba44c68425060a 0x19942aa83eb02ee 0x1c37b819f0992)) (q (w 0xe3c120882482ef 0x1754306894b05f2 0x2f405c816f05ce 0xd6c11a809b0472) (w 0x1f3c32d87c906be 0x1bdc330864b0cc6 0x1143d88939000e 0x19643d0834d06f2))) (q (q (w 0x67c0bb88c50992 0xd6406d81968137 0xd0c1384197860a 0xbaa11ac34d06f2) (w 0x15c440b82f903ba 0xaec38141dd8a36 0x5bc151878703ba 0xb428e855901ea)) (q (w 0x65c1ae80b9008a 0x198c3e786f7046a 0xde405086650aaa 0xd3409e809b0f42) (w 0x1c06d865b0f92 0x1ec40bb8939118a 0x7760cf84c90cb2 0xbe417f83071225)))) (q (q (q (w 0x172c0ee84dd0412 0xd7401680b902de 0x28406d8235032e 0x23141bc80450136) (w 0x19942aa834d02ee 0x19643d0865b0f92 0x198432586630f9e 0x1c37b819f0992)) (q (w 0x6c41094007827a 0x143425382888137 0x964276884905f6 0xfb42cd80a189a6) (w 0x196c3e489c082df 0x5de003834d0992 0x65e14185a30349 0x297c0eec6410511))) (q (q (w 0x1a11ac19305f6 0x1e8c33285c10142 0x1ac42cd86590f62 0xfb426984c90cb6) (w 0x5dc14a819f07d6 0x9c624b84b28483 0x80c01782350411 0x1ec40608219097e)) (q (w 0x199432c85c10a62 0xd6400382570992 0xc142ca85c50b36 0xa540cf83eb07da) (w 0xfac1f383050b32 0x5dc14a819f07da 0x1c1a688110482 0xcbc06d86ca846b))))) (q (q (q (q (w 0x1141828359052a 0x15543c9834d06f2 0x1e843d886650a62 0x5dc00384c90cb2) (w 0x20420bbc19f046a 0x1e0038177069a 0x85c10a81af0299 0xbc20f899682ef)) (q (w 0x67e1af8217060a 0x59c11ac4430ee5 0x119c0ca85890aea 0x23c20cac81708d2) (w 0xafc3b9424181b6 0x1e840ca80dd06fa 0x199432c85550482 0x1c09e834d0992))) (q (q (w 0x119c0b08234827b 0x11043b9416188d2 0x205c23389f906ee 0x132423480bf0cb2) (w 0x1e1209ec007027a 0x19643d8813d0a16 0x1c233846b0992 0x38c070872c800f)) (q (w 0x65605c86b2827b 0x12da01cc7f70071 0x18d4135423590ba 0x1c5409e82250372) (w 0x1c05682418daa 0x148a173c007032a 0x8e41bc42e981ba 0xd342ff87cf0f26)))) (q (q (q (w 0x1c17387088473 0x906003824085cf 0xfc2178c3050b31 0x8b4142828304d6) (w 0x3343968171027a 0x1c36a8241018e 0xbfe26988a68483 0x1e2411281b9123d)) (q (w 0x4f43bb841505fe 0x272c0c8876d0daa 0xbfe00386b3069a 0xcbe269825f10a5) (w 0x153c2218a4301d1 0x3a62db85bb102e 0x22d43278a43115d 0xa3417d84770966))) (q (q (w 0x15cc247841501d2 0x1582074c5db0b36 0x1b61da82a300da 0xd0e1f583ed01d1) (w 0xca41d182bb01d1 0x105403683430f7a 0x1a64247845f0eda 0x27cc3bb81e103fe)) (q (w 0x9b40e2816d1412 0x36409e8731048e 0x1e2436a872b02e6 0x3a6003834d065e) (w 0x2a414187fd0489 0x1cc44b280d702a2 0x1b541ab80e91516 0xd34359832f0f12)))))) (q (q (q (q (q (w 0xb9c12082ff000e 0x1c38480070f16 0x28b4053822c8153 0x28240c3818b03b2) (w 0x5540c8817308be 0x1db4557826d02da 0x1c22053c6d50f12 0x2a600380a9045e)) (q (w 0x19aa06bc1e70519 0xa8c2cc40e987ea 0x7660ca8878830f 0xe641d587ed0d65) (w 0x906030890a83cf 0x278a122c48f1171 0x62c0c681d704da 0x6362e0864e8317))) (q (q (w 0x62e0aa88050315 0x18020ebc64104e1 0x3dc052428d915e 0x3de0328616814b) (w 0x2b32120c2010481 0xaec2d042e78bf2 0xbd217fc3e50666 0x3fc33542f588f2)) (q (w 0x12e418e84b28653 0xd7c1078428865f 0x83e3e487970bae 0x8141f68acd13c9) (w 0x17ac0a4841d0f26 0xd7c3fc862b0bf2 0x1054269834d041e 0x108c441420f817e)))) (q (q (q (w 0x17e429887a30432 0x2a0a1a1c2590c02 0x1e4c1be83ed0082 0xd342a685f901da) (w 0x77613f81dc86b3 0x8640c98149025e 0x16e433e85f50a62 0x12ca1adc35f1036)) (q (w 0x28140f482eb0932 0x192c0a48147025e 0x19dc33a85a90a62 0x7a413843a381ba) (w 0x1f9415e837884e3 0x80c138812f14be 0x83c1ac42bd842a 0xd3426983611036))) (q (q (w 0xae41bc420f8742 0x1fe44a885ea86b3 0x2814175436186be 0x55c15a843687e3) (w 0x55c15a803908be 0x154c40189ce8073 0x55e2cf85a70f42 0x11c41af88511105)) (q (w 0xad621984310542 0x9440d854d01d9 0x107e53a841d805e 0x16e433b816f158d) (w 0x167c3f885310f62 0x1096017881a82df 0x275221dc27f14d5 0x55c10a443f8f46))))) (q (q (q (q (w 0x120624a87e488d3 0x12661d983a10fc9 0x134c4ff84a510a9 0x186c1fe83a9069a) (w 0xd742f587c90f62 0x13761f383a9069a 0xaf2272c33b0809 0xd0c298864b028e)) (q (w 0x83c33b86750b52 0x9641a684731116 0xe841d984d3017e 0xe8c2d4841d0a3e) (w 0x2fc12c84731116 0x147c1d083b309a6 0x86409c82b4841f 0x964395877702de))) (q (q (w 0xecc1a684d3017e 0x2a43c5851f0742 0x83c003876d08be 0x2a4003872b0f16) (w 0x29d20b7c0070f12 0xd7a107c2bf0576 0x1f2410b843d005e 0x61c1ae42b58fe2)) (q (w 0x1fc43e480c106be 0xaf61518a6c830f 0x9542c88a7115a1 0x2a540a64343869a) (w 0x155c052851a8747 0x3aa052c05f0a6e 0x107605f81870a9a 0x130c25f836106b5)))) (q (q (q (w 0xd8610282bd06b7 0xbac2c5847504e1 0x14c451a85270a3a 0x1fcc2fa82550492) (w 0x36c15ec2bd06be 0xd840c3841d0c8e 0x2fc0b784e1069a 0x2aac076441d8152)) (q (w 0x140e06e854d0bf2 0x166c12b82fb12d1 0xd7c1ae82a30b32 0x140c3f887c90326) (w 0x13841a6841d01ba 0xfb405480bf0e56 0x1c0b7878b07d6 0x8141da841e8a0b))) (q (q (w 0x95c06081d90432 0x107e05f872b0206 0x14a61af82f106b9 0x55c20f854590e2) (w 0x2fc39584e1069a 0x1e2c1f583ed0152 0x107e003850502de 0x65c24382010385)) (q (w 0x1a6451583491146 0x70e09386d502e6 0x1642abc52305f5 0x70c0fe80f1051e) (w 0x14c435988690272 0x17d4123825704aa 0x2fc395835f0fe6 0x85452988688387))))))) (q (q (q (q (q (q (w 0x294421e4575817e 0x70c2ba85a71006 0xd3415a85b90a9a 0xf7c05f872b02e6) (w 0x5bc3b0878b0152 0x36c06c85050eda 0x3c20e1c007083e 0xbc2b542b5804a)) (q (w 0xd7c1ae843d05e2 0x18c42b5c5310f92 0x1ddc24784410c72 0x36c1bb81c30986) (w 0x1cac270834d083e 0xfac1f680a9017e 0x1c282816f0f16 0x864514887c8387))) (q (q (w 0xbc417582570ade 0x1f241af835d060a 0x406e850302ae 0xfb41f585050386) (w 0x13840b9834d0f16 0x1c0b780bf0e56 0xa9c4b541c38152 0xbc61a6835f06ba)) (q (w 0x1e2a20fc1e90971 0x1c0e1850587ce 0x162605f8a3c8387 0x191c15e458d8152) (w 0xa420c3c361030e 0x1fc417d85b903e6 0xefc12b80c10fa6 0xa9c50285230c1a)))) (q (q (q (w 0x2fc1a6835f06ba 0x12da060c0dd01b6 0x85455d8a6f050e 0x14c43d087b10c96) (w 0x3042fa85eb0be2 0x3740c3849505c2 0x138405f858d01b6 0x3061a680a902de)) (q (w 0xc8c0b481e903a9 0xde4412858f05f6 0x14c41fb85710326 0x1a1433f851b0a46) (w 0x80c1ad850b054e 0xb8424a80c1097e 0x13840b9834d030e 0x36c05480bf02de))) (q (q (w 0x131a060c58d01ba 0xd740c9819f05f6 0x5a61af82a70a46 0x167c3d0838f06f1) (w 0xa9c50285d502d2 0x2fc1a6835f06ba 0x5a626c80dd01b6 0x64c51a85570a1d)) (q (w 0x17d42f585310f62 0x37406d80bf02d2 0x125c469416989b2 0x163c17d81e9030f) (w 0x51c23b85a4833f 0xa9c291819f0326 0x5a4261820306b6 0x163406d80dd0182))))) (q (q (q (q (w 0x30605480bf069a 0x1ddc4ca843b0e49 0x9242f588170f62 0x15d410a835f04aa) (w 0x2a405f8173069a 0x1cac0e1878b0182 0x5a600380dd01b6 0x67e18288851061)) (q (w 0x1a340cf82bb0eed 0xde41af835d060a 0x169c3d085531006 0x2fc395834d0b3e) (w 0x1a142b5867c833f 0x1ddc2fd88a50576 0x3740cf8169097e 0x13841a6858901b6))) (q (q (w 0x1e2c06080a9017e 0x1c39581c302de 0x1364452877682d3 0xd7c4cf89ce83ab) (w 0x19fc2aa87c907ee 0xb8c0ea86850cfa 0xd343c580c102d2 0x2a405f80070e56)) (q (w 0x25ac1ff41698386 0x1f24298861b146a 0x70e05f82f10bea 0x924211841f0b1d) (w 0x854434835f0a46 0x1f243258193146a 0x189430d861f0a62 0xd340e183330806)))) (q (q (q (w 0x70e06e80db017e 0xaf60b483f90a29 0xcc422f835905b9 0x186c078840300a6) (w 0x17ac3e485550f42 0xd5c1fc83830bea 0x1a32178c0bf069a 0xb52191c0dd01b6)) (q (w 0x100c15c833108be 0x15543d0862506f2 0xd3419180f10a96 0xd5c1fc83830e56) (w 0xd7418282a10eda 0xd3405f82f106be 0x2642178c5890eda 0x23ac231435983fa))) (q (q (w 0x7f406e80eb10f2 0x103c1a48699083a 0xd341ef83ed07d6 0x2fc15e872b09c2) (w 0x5bc1e981030152 0x3040038761024e 0xd6e003872b0f16 0x1e7c17d80d70b21)) (q (w 0x154c3f885bf0326 0x35e12b80bf0a9a 0x3ac07880591409 0x1b4175859b01ae) (w 0xfb412b80bf069a 0x3cc08f406d87d6 0x3642fa80830aca 0xf440ec835d0cd6)))))) (q (q (q (q (q (w 0x4a40878399078a 0xd341ef806d0d32 0x1acc12b80bf0e56 0x1cac0b7878b0182) (w 0xd6c0548761057a 0x1f14285406d800e 0x12fc1b084950666 0x3741a68a710386)) (q (w 0x1cac05f83e7147a 0x1e2c003806d0152 0x244410c406d800e 0x3063f887c91036) (w 0x156206bc2910b72 0x9410c40f38a3a 0x5a428282f082df 0x1b6054800700da))) (q (q (w 0x9fc0f983b514bd 0x70e13f834282d3 0xafc44e854b01d5 0x1e7c0b441d981ba) (w 0x55c4b4887d10f2 0x29aa0abc257069a 0x2174201416983e6 0x1fd41ae42bd8962)) (q (w 0xdec06c86a085e3 0xd6e3d088170f62 0x19a2146c28d0f25 0x28fc321438392be) (w 0x1f243cb868306be 0x17fc02d80570a62 0xdec14686010bf2 0x8621c7c0bf069a)))) (q (q (q (w 0xccc49a43bf8a62 0x100c50d88f900ae 0x2f41a680ef0f82 0x1e8430c86010aaa) (w 0xd7a1e2c3e70f26 0x11744c743d18842 0x107e22e86f4883b 0x1c92263c45d0dd5)) (q (w 0x190a2acc8170f62 0x1f243cb835d100e 0xb0c4cb45658fe2 0xb0e26688150cca) (w 0x1d9a2b5c8630431 0x21ac0d2457588a2 0x164e05f87ca8b1b 0x21ba2cec44f14b1))) (q (q (w 0xf9c3e545a18fba 0x249c21e45a3869a 0x1a1433e85550f92 0x11c432384b28b4b) (w 0x159622c85010aca 0x7642dc80db0181 0x95c1a6829110fa 0x171645b88d08b53)) (q (w 0x27122f9c3f31495 0x15f41af460d867e 0x64a2bec2a712a6 0x140c1b046178a62) (w 0xd341ae82f10f92 0x24ca178c3eb07da 0x118c2cc86470f2e 0x13841f683eb05e2))))) (q (q (q (q (w 0x118e24b848085e3 0x234c312861705f5 0x28bc42584950806 0x29c42c98a050a46) (w 0x28f406d80dd069a 0xa4413e81c28a07 0x1f242e0861b051e 0x140c153835f0bea)) (q (w 0x206c2dc41c3869a 0x35e06b8291052a 0xd3443e80dd01b6 0x121c141858c8a07) (w 0x166c17d458d89fe 0xa5c29689c28b33 0x249c2ab452d869a 0x15542e081f9051e))) (q (q (w 0x37402b828c8aaf 0x185e06d8588851b 0x11a610280db08d1 0xccc4ac84531505) (w 0x20d42018323027e 0x1804312835f087a 0x169449b85570bea 0x140c1d380db04aa)) (q (w 0x164c1468a71147a 0x7e429683e7069a 0x187c43b89d68b4b 0x29c43e5863b1096) (w 0x9fc29085910686 0x14b41f384e1069a 0xd7a1a1c24904aa 0x152c2f580f10646)))) (q (q (q (w 0x1f4a191ca3d069a 0x1ec44cc886f04aa 0xa1c24083428c57 0x9fc13e852d04aa) (w 0x186c2c88ad08687 0xd0c28180c103e6 0xc8c315827d04fe 0x28f41d380dd01b6)) (q (w 0xf9c1a6859314e2 0xc0c31e43238a5a 0x12064e984b30687 0x5ec0c1845302d5) (w 0x9fc2bb82fb035e 0x39414782910a46 0xf142df858301ba 0x138411c80b3017a))) (q (q (w 0x148a072c3e703f2 0x9bc27e43c581b6 0x14b606d882a8a07 0x12021a1c34313a5) (w 0x17c4298864b0efe 0x21ea240c1f90bea 0x1204294459384f6 0x12da240c3ed07d6)) (q (w 0x19e447445f18a12 0x7a4564462b926e 0x18c62488a9c8c5b 0xf6c1a380770629) (w 0x1592157c485055e 0x91c12a824908c6 0xe641d3839b1002 0x16940fc834d0b46)))))))) (q (q (q (q (q (q (q (w 0xfe428a872b0efa 0xe6e2d087d2862b 0x167c2918ac90431 0x5941c7835b01b6) (w 0x7e4247862f02c6 0xd3420a87f9054e 0x29a21c7c14108a6 0x297c1b0825704fa)) (q (w 0xe3c1f683eb05e2 0x1df4395834d0462 0x11dc317816302ca 0x123c0a085c508ea) (w 0x1bc4229870903f2 0x1ddc3788709062a 0xd3424042f18f16 0x16c548436189c2))) (q (q (w 0xd6c2bd85eb087a 0x16a41b08617051a 0x1cac3be834d0462 0x114c384831503f2) (w 0x1e2c3bb848f0de2 0xbc638480bf05e2 0x9da18ac3051275 0x11742e14277889e)) (q (w 0xe3e228865c86c3 0x1a3217cc29705f1 0x1a401c43db852e 0x118e14a88308073) (w 0x29a240c2971505 0x119417a40a7845e 0x15962328aa285eb 0x18c2107c297041d)))) (q (q (q (w 0x113c317457b88ce 0x168622585c4889f 0x18222d1c2970f0d 0xc6c55d45a5852e) (w 0xf6e02083da8b53 0x168a120c1250481 0x9bc2c645a3926e 0x170e09b826c8b1b)) (q (w 0x3c428584bf02f1 0x18642aa85310f62 0x12bc25484030c4a 0xc8c0e181fd03e6) (w 0xf9c51e80dd01b6 0x1df4036872b0f16 0xfcc07441798ec2 0x484043832881d3))) (q (q (w 0x295424280e90246 0xf4c093858d050a 0x1b5412382570d66 0x12fc0cf8214810f) (w 0x30433e88a503aa 0x185c06c80dd010e 0x1db4395834d0b12 0x4863be806d0896)) (q (w 0x21c29480d910e1 0x1df4395834d04ae 0x21e270876d07f2 0xad434c81f1025d) (w 0x14c409182190102 0x16342fa81c5050a 0x40c1e981270a52 0x1b54395877d09c2))))) (q (q (q (q (w 0x1bc2b0408187f2 0x297c29183b5054a 0x7cc0f4827d05f6 0x20435980d70516) (w 0x37406085b90a9a 0x1df4395834d01b2 0xfb41f583df0eda 0x1bc0ab854480df)) (q (w 0xfac1f6808708d2 0xd34270878b0242 0x1b422583f90e56 0xbc40bc87770efa) (w 0x79c3e5406f8e12 0xf9c037834d0a2a 0x1dda040c78b0ec2 0x63c47d40878896))) (q (q (w 0x17042c285570522 0x123c2d040d783f2 0x35c1488477035e 0x11640fc85c10aae) (w 0x125424782f881af 0xa8c2d182fb11de 0x193c342835f06f2 0x15dc06b85f50c02)) (q (w 0x28f406d8a050a46 0xd3422c81f90afa 0x1bc4395877d051a 0x17d41af41218f16) (w 0xbac2bb82a301ae 0x36c06e8a050a46 0xd3422c81f90afa 0x166c17d828e81af)))) (q (q (q (w 0x154c1da825b0b7e 0x1514075887910fa 0xfac0fc834d01ae 0x1384378812107da) (w 0xfe43c5872b0efa 0x21c03640818102 0x10f2040c77d0102 0xa4449381b30ac6)) (q (w 0x7e42e085550aae 0x256206bc453091e 0xd7c21e802f004e 0x7e422980d70bea) (w 0x4860d984b281af 0x28f406d80d70eed 0x1e2c395877d069a 0x20405386f1051a))) (q (q (w 0x65a0abc06f09c2 0x10d20bcc283119a 0x5642438133059a 0x3a420586d502f2) (w 0x4ce1e98349055e 0x7641a680db01ad 0x166206bc453091e 0x12cc14783030366)) (q (w 0x154c32585bf13a6 0x35c075887d0aa2 0xfb40fc848f08a6 0x1bc40ab877707d6) (w 0x1cac3be84e1014e 0x1be040878b00de 0xa2a040c9ab06f5 0x39403740a78736)))))) (q (q (q (q (q (w 0x1e2c378877d0e56 0x49c01a40d78ec2 0xbc406b806f015a 0x295201ac06f032a) (w 0x4f40998079090a 0x49c08d812704ea 0x5640ad827507a6 0x2b40ca82750452)) (q (w 0xbc406b803500de 0x1e638387aa806b 0x35e03780bf0e11 0x3960f981e90b21) (w 0x892099c22f0069 0x21c3b6415784da 0x2b406b81330d3a 0x1df401a806d00de))) (q (q (w 0xf9c49b8238806b 0x21e22e86e680df 0x273206bc0db0585 0x11442634133867e) (w 0xd40cbc007032b 0x6be05f80ea833f 0x70e3b8844d0ef5 0x13f20eac0e30c05)) (q (w 0x115c2ba41e784da 0x273c06e80d68473 0xa3611c800681af 0x115c36442a5806a) (w 0xb0e22b8006856b 0x19942aa877301ad 0xc1414a86590f42 0x133432d87c906ba)))) (q (q (q (w 0xb362288815069a 0x35a178c4510e05 0x155440982a50832 0xc1432c87a10cca) (w 0x133432d87c906ba 0x11443b98815069a 0x1c1788035000e 0x1c17880bf006a)) (q (w 0x55421940d7806a 0xd416680068647 0x64201ac2a50832 0xa9406b8035015a) (w 0x17434c4035833e 0x67e425882c81af 0x81406d8955042d 0xbec0c3858e854b))) (q (q (w 0xd5406d8080830f 0x92412a81868103 0xb363cd80ea830f 0x64c10c8149025d) (w 0x27dc1c483788653 0x61a1cdc5d30b36 0x3741bd41878c5a 0xe6e2cd839b0712)) (q (w 0xe6a1dac2fb014d 0xfc0b5439b8666 0x9540e685430ae2 0x7e4400828f0492) (w 0x8d611a8402887b 0x3aa234c0c90fdd 0x24fc07844858c3a 0x12a6293884a890f))))) (q (q (q (q (w 0x238a190c32105f1 0x18b414744af84fe 0x4c2294c2fb0516 0xe0451c454584fe) (w 0xfd404181228aaf 0x15860f481988247 0x158e1e483d50cd5 0xca22bac1251145)) (q (w 0x286427f457d83d2 0x16261e68127019e 0xf643558a1d0d6d 0x7840c445998732) (w 0x86409c829101e2 0x168e0f982fa8313 0x17161e683d30d4d 0x10a4213830714bd))) (q (q (w 0x130c106886f0262 0x247444c45eb897e 0x162c24b827114de 0x17ac51a8a050a3a) (w 0x37406d81930492 0x9c42be828884e3 0x2b24194427181ba 0x3ac06d82e88afb)) (q (w 0x96c2c742e9946a 0x168c14845eb8496 0x9842c745f58516 0x9c2144601849e) (w 0x3c4261820d0c13 0xbec19482e90a46 0x63c564461784fe 0x148c0c7c5290bea)))) (q (q (q (w 0x18b610182148a53 0x27c07e81190911 0x27e10081ff034a 0xa4208cc0c9110d) (w 0x80612a82190352 0x2722244c2ad01d1 0x7f438e462f8702 0x2ec02b85288c63)) (q (w 0xe6c0c746358162 0x24dc3d086650b82 0xf9c53186590f62 0x287420186630f9e) (w 0xe6e1f386630f9e 0x2c405d80dd0a51 0x3bc020837e8a53 0x2c405d85290a46))) (q (q (w 0x17040c787a10aaa 0x19643d889370cca 0xa641bc4529899a 0x3ec2f14639852e) (w 0x3ee08b811b00e6 0x45e04685410c49 0xc8208dc0d90c91 0x3bc1bf87d700ae)) (q (w 0x128606e84a08643 0x20d21cbc3d9072d 0x257231dc2970532 0x190e148828b04fa) (w 0x19261f5835306f5 0x1a2233cc1251491 0x242344c1f903fa 0x814467409180fe))))))) (q (q (q (q (q (q (w 0xf241b5468d8432 0x15ae2b580f08d3b 0xde21a803706e1 0xa3a350c3af0809) (w 0x5d451346b183c6 0x20420941758b3a 0x374190441391e6 0x1ac613f86b08643)) (q (w 0x1e5c1c7848f02e9 0x192c32c88170cb6 0x7e437a41758cc2 0x19942e082910d97) (w 0x1b56123841d09a2 0x17d4255891d0b35 0x298c36986f78522 0x1f3c33285c10806))) (q (q (w 0x24dc3d0863b0cc6 0x134432c87b107ce 0x1b5612386d5083a 0x198c3e788fd07fd) (w 0x19bc3bac4d10e2b 0x11c427d466f883a 0x1ccc3f281d10966 0xf941f0833503f2)) (q (w 0x1344330864b06c2 0x1f940e884b28f0f 0x96c3c3479b8c7a 0xf6420286b70466) (w 0xa3c3ba84fd0732 0x19942e081f90caa 0x107426886630f9e 0xf9c38a466f8cde)))) (q (q (q (w 0x1b5420e84d10cde 0x229425e835a883b 0x7e422e865486b7 0x1c9413e8a6a8cdf) (w 0x7a40f988170f62 0x114424780a703b2 0xe6c294871d0cb2 0x1bb436f86dd099a)) (q (w 0x26ca053c66f07ce 0x24e420188f703e6 0x17043d887cf0522 0x76633286590cc6) (w 0x7140ec819509a1 0x29c518826d0d3e 0x1ae437686f507ce 0x29e123866f0dbe))) (q (q (w 0xf941f083350f35 0x7661cc83ff080a 0x11c425981d10331 0x138412d81d90a02) (w 0x1ccc11983610832 0x19942e0828f0cde 0x1f3c330864b03f2 0x6620ecc4d10cc6)) (q (w 0x140c38681c504aa 0x7642cc86b71462 0x19bc14782330db6 0x198c3e786650b82) (w 0x1984325836103f2 0x29c20e86f509a2 0xf9c3ba41d9883e 0x29e05381d9032a))))) (q (q (q (q (w 0x21c37381f912b5 0x250c1c741d9814e 0xb6a20ec6610c96 0x29c3b24529858a) (w 0x11c41c7875a8b33 0x192c37381f90b32 0x29c04384cb0cc2 0x1400083208d3f)) (q (w 0xe3c2f585090826 0xa3c35882910966 0x15543d087b10c96 0x199432c86610b82) (w 0x1d7438b847109a2 0x76404384fb03f2 0x1605386e70b32 0x1aac1ec869f0a01))) (q (q (w 0x160ec80a7000a 0x12043c3350d41 0x29e1fc80058a2a 0x195a0ecc6670781) (w 0xc860a08aa50d1a 0xf061ec8a191371 0x239a209c05b1409 0x16c44244fb80b6)) (q (w 0x124415d87b88a03 0x1e8436984028a13 0x1f3c32c85998f62 0x24dc3c246578cc6) (w 0xf9c32b84cc8d1b 0x96c0f682908caf 0xdec02284808d3f 0x2b3417c448186f2)))) (q (q (q (w 0x3ac07780af00ae 0x19643d08a0506fa 0xbe6332855509f6 0x19e404a81db11b5) (w 0xdf405680530572 0x19942aa80eb01de 0xd0404186590f42 0xffc1cf884a8107)) (q (w 0x123c48e40958806 0x1b4e12b86a483b7 0x1b56258830903b1 0x1b7605d80b10a4d) (w 0xdfc18c839f1269 0x1c5620183ff14c6 0x1c5454083370d41 0x147428d853700be))) (q (q (w 0x101219bc023015e 0x192c33187cf0daa 0xac416c45378cc2 0x117c0c546a188be) (w 0x13041ba84408317 0xd6e3d8835a8dab 0xd4c3db892d1441 0xd5406247158982)) (q (w 0xdfc0118041066e 0x18e407780eb06f6 0x22140a48608866f 0x1a3c2d987de8c13) (w 0x25425581e90d4a 0x1ec43688257016e 0x198c3e784030cb2 0x228c28145b389a2)))))) (q (q (q (q (q (w 0x1adc34d806b024a 0x28841c588a50db6 0x1e3c19d85150b66 0xfe401a84e10e2a) (w 0x205c3328531014e 0xcc453187a10c72 0x1f3c1ff83990806 0x19643d8868d0cc6)) (q (w 0xa1c20e438b89a2 0x195c37b89950a2a 0xfe4346838b0e1a 0x18e43d886650b82) (w 0x298c20186590f42 0x198c3e783ff0732 0xe6c3bd438b89a2 0x1e8431c838b0e06))) (q (q (w 0x2a6a1c5c4d10cb2 0xddc50280250c4e 0x2dc1cdc9f901e2 0x2a0417581d90ae6) (w 0x14c42aa83e107ca 0x133c32c88170cca 0x101429b8087083b 0x198c3e783e107ca)) (q (w 0x15541cd4537899e 0x196440b86650a62 0x2b321cdc579099e 0x1e841cd80bb0162) (w 0x14da1cdc4cf0cb2 0x1b541cd83e11096 0xe6e2678659102e 0x12ac2cd8ac90ca9)))) (q (q (q (w 0x5b40ef44ab866a 0x7840fe858d0d36 0x1adc49884b90ee2 0x10741d783050612) (w 0x198432584050732 0x13841cd848d0db6 0x1f3c32d87970f0a 0xd40b984d10cc6)) (q (w 0xe6c24984ab07ce 0x5cc01a84e10f0a 0xf841f283e7014e 0xf9c399870d0716) (w 0xe2c1f3877b0716 0x15543d083368717 0xcde26886650cb2 0x9ec3fe85c30459))) (q (q (w 0xe6e11782470d4a 0x36420dc3f90836 0x1a341ff83370732 0x196433187b10f9e) (w 0x5cc01a84e109a2 0xcde1c5820b014e 0x13fc23889011251 0x12ae22f8394883b)) (q (w 0x16b20eac0e103a9 0x54417985378506 0x2411188ad0196 0x106c1cd83c907aa) (w 0x1b6c1178a0303aa 0xe2c053833707ce 0x94013842a866f 0xe6e1ad86588717))))) (q (q (q (q (w 0xd4c48e84391069 0x10e622886ae8837 0x55a2bcc5ad15a5 0x8bc0b68171128e) (w 0x4d425545b39406 0x145c39185208b87 0x81406e814d0ace 0x80410c81c90406)) (q (w 0x1c74145821501d6 0x15542e08257016e 0x145e26686650a62 0x2dc28b816f01e1) (w 0x1994298855504ae 0x91c27e416f899a 0x62650a80ad0312 0x62228bc0ad1429))) (q (q (w 0xfe428a850302da 0x199429885550b82 0x10e41ec85c3099a 0xbc40b9845702de) (w 0x8e422482b10646 0x3aa053c0a7066e 0x2574479852301b6 0x1704352829104fa)) (q (w 0x62626886650aaa 0xc8e37489050de9 0xa4219bcab90b49 0xc0c2d4863d0366) (w 0x192c48e838f13a6 0x19842e087a10f62 0x7e426886650cb2 0x1c4419e45a9891e)))) (q (q (q (w 0x166c2cb82fb0bca 0x12cc25b847708ea 0x4cc15685f28b87 0xd2409482d50816) (w 0xae448e85c30d12 0x142437a8323091e 0x1bb436f84610dd2 0x29c3738381079a)) (q (w 0x192c32c87b1102e 0x17f422884d10cc2 0x4ce05386e7079a 0xb1a191c4c30ebd) (w 0xb7c16d833f136a 0x60c15080530d3a 0x17ce1c0814104ee 0x247423b8475066d))) (q (q (w 0x1be41c7890511aa 0xcde1b081f90e1a 0x189e16f804d05a9 0x92c12d875f14c9) (w 0x3ac148828f01b6 0x107405680d10d6e 0x15542e087330e52 0x134432c88170cca)) (q (w 0x24742e1441d882a 0xcdc20e88ff091e 0x2adc28489530be6 0x19942c283cd014e) (w 0x1ec440b865b0f2e 0x198432583610cb2 0x14228846109a2 0x1dc219bc13303f2))))))))) (q (q (q (q (q (q (q (q (w 0x138419b871b0b52 0xf342fe813308a2 0x18d421e4005800a 0x7e40a0883b0306) (w 0x1ac41e285ea8267 0x1e0c357818901d6 0x1c0c51180ad01a2 0x7e43bd89530266)) (q (w 0x19942e085550b0a 0x1bac26387670996 0x143ad87730e3e 0x1d6c1e685fd014e) (w 0x146a002c0a7000a 0x59c2eb8571040a 0x27e2099c75f0a0e 0x7cc1c74189816e))) (q (q (w 0xafc5358565066f 0x241428488d5123a 0x198440b87b10c96 0x9fc13e848f0cb2) (w 0x1ff40658156878b 0x16b4562860f083b 0x10f6363822f1406 0x26944a080db14c9)) (q (w 0x24e44378795093a 0x1e8433285310a22 0x131e32c87b1102e 0x21bc26380bb1469) (w 0x19643d886650a62 0x52e142814a898f 0x131a21ec6c7087a 0x131e32c87b1126e)))) (q (q (q (w 0x141e05880bb0a45 0x23543dc82bf14cd 0x8fc11d85d68b53 0x16c42ed828106a6) (w 0xdfa005c00b0a3a 0x291a11fc0dd057e 0x2c417445b186aa 0x29c3b242e9840a)) (q (w 0x10f621e86fe8be7 0x11d42be88931261 0x10543cb800b0a46 0x2c4174857c8017) (w 0x10543af83810016 0x3b2005c7850a12 0xafc46b803f1586 0x182400542e981ba))) (q (q (w 0x1994298855505d2 0x10541e6865b0f2e 0x17cc2688659102e 0x1074301400b8472) (w 0x8bc50185ad03aa 0x9ec36d800b0e1a 0x16a2005c0050e66 0x2c405d81df091a)) (q (w 0x9bc194816d03fe 0x23a20ec173048e 0x18403f82410626 0x4644dc809f0c06) (w 0x4ac36d83cd0b12 0x9bc0e2841c80c3 0x14c42aa82e900c2 0x199436d87850e66))))) (q (q (q (q (w 0x1a6c2688659102e 0x17cc36986b70e22 0x1860058239000a 0x544047c5370c05) (w 0x91c00489650196 0x1c341178a030d4a 0x1400580610db6 0x4ca005c7710472)) (q (w 0x24dc15f814906ea 0xf1448288d51206 0x205c32d8797091e 0x105426886590f62) (w 0x170c4928a6a80c3 0xafc25f846b134a 0x24143d588d50112 0x131c1f683eb091e))) (q (q (w 0x14c40b980a700c2 0x198432587b10cca 0x134432c881711fe 0x16b407085b480c3) (w 0x5841178a03045a 0x5cc13d83c50e0a 0x134432c881711fe 0x170c4928168813f)) (q (w 0x235404482bf08d6 0x142448287ab123a 0x29c030809f091e 0x198432587b102e6) (w 0x134432c881711fe 0xddc041846e80c3 0x15640ef84c107be 0x29ac34b8443088e)))) (q (q (q (w 0x19540f081f303fa 0x1da43648659102e 0x9f4247823909a2 0x91c137816d04fe) (w 0x4ba041c6c902e6 0x7cc10c80f1004a 0x2b4238838f050e 0x20c13f83c11372)) (q (w 0x192c33285310aaa 0x196440b88ff0cc2 0x49c1e684d10ed2 0x1d640b9816f0d5a) (w 0x1411c800b00c2 0xafc44e4083814e 0x248c34b408981ba 0x20c4ca871107be))) (q (q (w 0x5cc0b786ad024e 0x29c3ac83cd0f62 0x14030848f0112 0x8e426886590016) (w 0x52c2bc822c8107 0x1c044bc8a030b66 0x2c03086c90106 0x2e00281730472)) (q (w 0xe3a030c39b0991 0x15c40f9859708fa 0x15d2041c16714d6 0x7f4198869500d6) (w 0x11c4247838f0962 0x1d94158858d0f9a 0x5cc0b786ab07b2 0x192c05386c70832)))))) (q (q (q (q (q (w 0x29c21e84d10cc2 0xf342fe409f88a2 0x14005809f0233 0x95404d838e8017) (w 0x2c3bd409b83e6 0x9fc06e8328813f 0x1b4c05b82570312 0x4ae26486650a62)) (q (w 0x3ac13880db0c2d 0x33c0c9860b0076 0xe042348a23015a 0x1dcc38f812b0d5e) (w 0x15542e080a70eb6 0x196c3cb86650a62 0x198432586590f62 0x2c04f87670992))) (q (q (w 0x54429b860a813f 0x9b40ab89650196 0x364501822f141a 0x2b0c075412b8d9a) (w 0x155404f87030256 0x1d6c00284c90cca 0x1d6a002c0a70016 0x2c00280a70232)) (q (w 0x1d6c1e685fd0472 0x2532002c0a70016 0xafc3ce400b83f6 0x132a04fc0dd00ae) (w 0x11544dd40a79042 0xec413287a48233 0xc6c26083788257 0x116425941339302)))) (q (q (q (w 0x63425a414b88e6 0x5a60fe872082c3 0x30626282050181 0x1bf2087c129021d) (w 0x178a0c4c6fb006a 0x27720c6c005006a 0x3aa0efc961006a 0x297a011c0ef0046)) (q (w 0x1c2a11cc25d049a 0x90632a87190cbe 0x3ac078803d1015 0x40413c4271930a) (w 0x90e12182788203 0x2874531839d05d5 0xa04269894507ce 0xa062c885430b5e))) (q (q (w 0x3bc01f80410889 0x269c27142e99282 0x120a189c8090ce6 0x2392194c5910c7e) (w 0x135417a4375866a 0x964144439b89ae 0xd400287388513 0xf1612c87e88783)) (q (w 0x62637e80050311 0x107626988c10a19 0x10f61b9839909e5 0x10f2235c451000d) (w 0xd7221ec2a10846 0xf2c45d435186a2 0x1aec4b6822888df 0x122c09a889088fb))))) (q (q (q (q (w 0x10c609a819d0862 0xeb43f28ac108f9 0x13b427582470762 0x1b3c35f8135002a) (w 0x1cb40c6860488fb 0x120e00a8019001e 0x1316221897f0881 0xea41d68591125d)) (q (w 0xb43d184f315ae 0xc4c0e481f30cb6 0x1b3c352865509a2 0x64007872d08ae) (w 0x120c36b8473002a 0x2b409a86bb14ba 0x131e54088c2805b 0x172c2e386c5140a))) (q (q (w 0x109c1d684c10552 0x1b3c35f87eb0856 0x374263442b8f2e 0xc5415486c50b8e) (w 0x222c27984bd075a 0x1e8c21582110626 0x2ec05884d10cb6 0x115c239802d017e)) (q (w 0x120c36b86cf0d7e 0x5400c800f0e5a 0xc4e1ce896e805b 0x10d424583111429) (w 0x2fc2f183158562 0x540078019033a 0xc52215c0ad026a 0x216a18ac135033a)))) (q (q (q (w 0xc5436083a90ca6 0x91c268865b0f46 0x1aec21882290892 0x2b401686c90856) (w 0x1cb424186d7026a 0xb600a8019001e 0x12f4150864d09d5 0x4d41d4835d06c6)) (q (w 0x212c17c86c486c7 0x101425e84d50666 0x25b423883b109d6 0x178c1588315086a) (w 0x1f243d187cf06c6 0x177c264865b0cc6 0x4d4218844908be 0x120c36b86cf0d7e))) (q (q (w 0x5400c800f0e5a 0x10fc32d42f9805a 0x139c347431589a2 0x79423e4363897e) (w 0x15ec25884b30666 0xc541ce83631092 0xbf43d1864b1582 0x11c4245865b0cc2)) (q (w 0x177c224843509a2 0x12ac1ca82b10c16 0x1b5c35f8135033a 0xbe430a802d0906) (w 0x5400c800f0e5a 0xd8c29786c086c7 0x120c36b82f90c2a 0x1b2400a8019001e))))))) (q (q (q (q (q (q (w 0x9740e8828085f3 0x19bc147814b049a 0x1ec43e7864b03f2 0x198c330812d0b82) (w 0x134435d86650cb2 0x1b3c35f85df14ae 0xbe422b84730832 0x1cb424186d7005a)) (q (w 0xa0600a8019001e 0x182c1168aa10db5 0x540078019045e 0x36c3024137826e) (w 0xf41c583590a6a 0x1e5c32580eb01e2 0x199432d86610aaa 0x115c23986bf09a2))) (q (q (w 0x120c36b802d05f2 0x5400c800f0e5a 0x2562016c28102e6 0xf3c06a428183f2) (w 0x112421882b485f3 0xd661e1840c856b 0x6740d0848304f1 0x7e409b86b8833b)) (q (w 0x97c075829101b2 0x4d411480ad003a 0x1ec433285550b82 0x1b5c0ce84cb0cb2) (w 0x3c3968483056a 0xa4200ec0150032 0xf3c507413583fa 0x1c2f180d1026f)))) (q (q (q (w 0x74362818d056a 0x3c396802d0d8e 0x155a00ec0150032 0x1b1c09483990a26) (w 0x23642e081350c46 0xb436d865b0f46 0x1b5c266866504b2 0x1cb400e8615031a)) (q (w 0x67600a8019001e 0x1c1ef84a312e9 0xe640ce86c1021e 0x144c26988d909da) (w 0x1ec409a86230db6 0x196c32c85c10f46 0x1b1c12c84cd0cca 0x1b5c00e8615005a))) (q (q (w 0x64007872d031a 0xfc076401d802a 0x5400e8604805b 0x148a007c019001e) (w 0x253a00ac0b3017a 0x6622484571052 0xf3c1c080d5136d 0x117400385e30bfa)) (q (w 0xbb417989610e5a 0x188a00ec00f05ee 0x19c42f040b38692 0x19aa00ec20b003a) (w 0x740cec5e7031a 0xbdc17682f312c2 0x11cc52b401d801e 0x178c14e836a8343))))) (q (q (q (q (w 0xbcc4b0845d000e 0x9e600782f705da 0xc520d0c45d0341 0x25840c685e708ba) (w 0x3c17b82ed05e6 0x10d409c8908856b 0x6844a782b508e2 0x199429885e7015a)) (q (w 0x9e41cc829d031a 0x2584396845d0996 0x3c17b82ed05e6 0x11cc0a087ea856b) (w 0xe6415a89b70bc2 0x178c0c685e704f2 0x2584265865b000e 0x3c17b82ed05e6))) (q (q (w 0x182a13cc72d08ba 0x14742c581ef0bda 0x12f405d80b102fe 0x13ac4fa82170976) (w 0xa4c2da839909be 0x1e8433285310b0a 0x196c3d18ac10cb2 0x6342f3845d0996)) (q (w 0xbdc17682f312c2 0x233a0f7c72d001e 0xc1405884c102fe 0x1b0c0d087eb084e) (w 0x179c0f78a150bc2 0x161400385e3031a 0x1e8432d87970cca 0x11744b084cb0cb2)))) (q (q (q (w 0xbb417982f70e5a 0x219c311417f801e 0x122c3fb81b709ca 0xe641ee82cf05a6) (w 0x253c50a8395086a 0x63414e81390282 0x1c2f1801d14e6 0x258426586630f9e)) (q (w 0x3c17b82ed05e6 0x7be13c872d08ba 0x6d416782d310cd 0x20a41ee815d0376) (w 0x11cc4a78a15086a 0x2c0bf862308e2 0x5cc105829d03de 0x178c0c685e7003a))) (q (q (w 0x132c3328585000e 0x9e4396845d12c2 0x3c17682f305ee 0x1d40da8866803b) (w 0x219a01bc037086a 0xdc24587f7036e 0x253c41482cf05a6 0x35450881a10c46)) (q (w 0x9e400e80ad06ca 0x179c2f186650aaa 0x63422e80070996 0x258414e81730e5a) (w 0x3c17682f305ee 0x634396401d8416 0x14d201bc45f1052 0x3ac174817f81b6)))))) (q (q (q (q (q (w 0x1f920d0c415090e 0x7ac0fa81b587ca 0x1d4425c8403073a 0x6d20dbc33b09ca) (w 0x100c0e583ad073a 0x6d625884b9130e 0x291429a80b10341 0x105449882e90c12)) (q (w 0x19942aa83350c16 0x6dc32c88170f2e 0x192c32d87a31582 0x133c33187cf0cc2) (w 0x115c0c685e708e6 0xbdc2da829312c2 0x7400782ed05e6 0x12e442b81b48343))) (q (q (w 0x1e5c14985b50342 0x198432586630f9e 0x133c32d87a31582 0x6342f3847308ae) (w 0xbdc17682f312c2 0x1cb40d0ca73001e 0xbb417982f70702 0xdac0dac357001e)) (q (w 0x258414e80370bc2 0x3c17682f305ee 0x68201bc01d0bbe 0x3c17b82ed05e6) (w 0xb6c035834a8343 0x6842f041b785aa 0xa740db872d08be 0x3c17682f3053e)))) (q (q (q (w 0xbe41ab801d0bbe 0xdc105829d06de 0x117c4144037801e 0x1cb44a7818d0343) (w 0x258414e8037036a 0x3c17682f305ee 0x1b201bc01d0bbe 0xa742da872d0032)) (q (w 0xbdc0ef85e312c2 0x177c00782f305da 0xdc200ec037003a 0xde1cc83b112da) (w 0x1fac2798139151d 0x6d62f0806d88e6 0xdc32d87a31052 0x2a42f1838114e6))) (q (q (w 0x185400c84c90b6a 0x6342f3829d003a 0xbcc17b872d12c2 0x6d20dbc00f05da) (w 0x1e8c01b81b708be 0xe042648a730cb6 0x6405485e30bce 0x258414e872d031a)) (q (w 0x3c17b82ed05e6 0x6d600e86150b6a 0x253a036c7a300d9 0x132432d806d0342) (w 0x178c0da836b0732 0x63400c85e70152 0x258414e85b50e5a 0x3c17682f305ee))))) (q (q (q (q (w 0xb5a00cc01d0c2a 0x121c029805d0166 0xdbc05680d107ba 0xbb414f829d05ee) (w 0x1b600385e30bbe 0xe045398a1d0c05 0xbb417982f712c2 0x1b433187cf001e)) (q (w 0x138400c801d0c2a 0xbcc4b080070bc6 0x1b600782f705da 0x2a619983e107e1) (w 0x261c1ff808713f2 0x29cc056896d09f6 0x1f3c03685fd142a 0x16d433286630aaa))) (q (q (w 0x177c00e86150526 0x258400385e30032 0x3c17682f305ee 0x20fc301406d899e) (w 0x1e8c03685e108e6 0xbdc33584cf0cb6 0x1b600782ed05e6 0xdac01b838114e5)) (q (w 0xe6439680070bc6 0xbdc4b0829d00da 0x185400782ed05e6 0xbdc4b0819d003a) (w 0x7600782ed05e6 0x177c00e845d0cd5 0xbb417982f70032 0x75c3f24019801e)))) (q (q (q (w 0xee41d2825304ce 0x293c24a8974803b 0x29ec00e888a806f 0x1e8c23984d3107e) (w 0x192c32c87b10cb6 0x2c428d401d8cc2 0x10543af897a80db 0x4600880188167)) (q (w 0x6361a289b50036 0x208a048c0630121 0x97c0cec4f30f7e 0x1fc43d183908343) (w 0x6de2c08182836b 0x6d20ddc3ad0809 0x6b438e41df84b2 0x99410c41eb8366))) (q (q (w 0x32c04741ef816e 0x1e32047c22f0db6 0x1d5c3a3800508e6 0x7340cc41f58f16) (w 0x5f4147823b04a7 0x7e411dc1390f0a 0x133433285850b82 0x1e8c423878b08ba)) (q (w 0x143c684cd0cb6 0x12fc3c587570e8e 0xa442b0828a84cf 0x1c3412c820303d6) (w 0x1dc413386f502aa 0x19942e0878503ea 0x1d1c002878d099a 0x3aa0fac78b0eae)))))))) (q (q (q (q (q (w 0x162c2c380db013a 0x107c11d41e383c6 0x34400486f503c6 0x93412f870d0d6e) (w 0x13b4441824704ba 0x17043c284bf03ea 0x1e8c33285850aaa 0x143c684cd0cb6)) (q (w 0x78e3c587570e8e 0xa3a0fac3cf0c5d 0x4e43c2817d04a6 0x344004841f0dea) (w 0x974126825f0d6e 0x19942c285c1048e 0x78c1e2870d099a 0x1d5c002878d0272))) (q (q (w 0x283211dc7470f16 0x8bc0a9897703aa 0x1e2c11d871c84cf 0x99e36d82668477) (w 0x1c3413386cb0475 0x1e3409c81e3078a 0x1e2c3ab8747000a 0x2412180aa84cf)) (q (w 0x16b404781d50c06 0x1b2c117815102a6 0x1adc12f828b04f6 0xf14386823b04ce) (w 0x133433285c103c6 0x1d5c002878d0272 0xb72004c78b0e8e 0xf3c55f404f809e)))) (q (q (q (w 0x75624a8498811f 0x11dc1c781a911a1 0x11cc225893083c7 0x3f607e81148477) (w 0x20fa08ac4850809 0xe643f14243814e 0x1c6438e42678dfe 0xcfc4ed83c703fa)) (q (w 0x99c1a4868b0616 0x22aa133c1890e16 0x124c0cc427989a6 0x99e13387088527) (w 0x1c04345847302d1 0x99c19885fd0692 0x1ec42ad416988a2 0xdc2133c48f102e))) (q (q (w 0x290214fc2b10192 0x143c4ba81d11072 0x1e8c27142b589a6 0xc242cd42cf8f2e) (w 0x13b427783ed05f6 0x19dc48e89750a1a 0x134c2cf85310f62 0x1b605d806c85b7)) (q (w 0x1662099c3190265 0xd1c04842dd87ce 0xbce05b86a885db 0x1c3a17bc0270551) (w 0x43a17cc72f000a 0xa72185c39907be 0x6214ec433056e 0x20fa14ec29d02b6))))) (q (q (q (q (w 0x47a15bc4cd1042 0x6207fc0ff07e6 0x1bf2063c0c7019a 0x33637d8709000e) (w 0x47e3a180350ea5 0x147218ac1f7112d 0x19aa1a2c4fb0942 0x48a1a3c3c30796)) (q (w 0x119419441238252 0x5e609281788653 0x3ea152c0b10549 0xc0451040fb824a) (w 0x7622b801c8697 0xba2190c7f10641 0x24dc15a42e9889a 0xd8e2288778856b))) (q (q (w 0x155407683db117d 0x1f241ae83050cca 0x20541a684cd0cb6 0xc18f846286e3) (w 0x1e8445f83710f26 0x1a1b8c4cd0cb2 0xdc21c5c03506c6 0xc1421080c101ba)) (q (w 0x245c10c8215102a 0x96405f851f0b9a 0x199429880071026 0xd4266865b0f46) (w 0x3dc06340c18716 0x2abc117819104d6 0x112421c82f102aa 0x1f2400388a1001e)))) (q (q (q (w 0x65c1c584cd0cb6 0x1cea060c28d0182 0x123c3e140f7806a 0x134c427419787ce) (w 0x1de03b82ec851b 0x1cf2176c0c906d9 0x25d21b6c035000a 0x1b8a18dc31d0636)) (q (w 0x111a18ec6f3000a 0xd621b8c1cd03a2 0x114c32e435987e6 0xe461e789ac8717) (w 0x83a1e2c3c30bf9 0x189416e420f8162 0x1e221e3c54b0aaa 0x2a0404a43cb8182))) (q (q (w 0x31428e852707b7 0x3ac20980f087bb 0xbac42581ba87e3 0x6ee43683e507c2) (w 0x9021f9c2f10995 0x10241a4868b03fa 0x225a120c0cd0702 0xd244d8440983fa)) (q (w 0x81c52f89748827 0x9f43d185ef0f62 0x1f84323864504fe 0xd3426984590296) (w 0x83f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139102516093015),(3,66527433515093),(4,11073994836),(5,1333122667058069521),(7,163),(8,981897982155833478),(10,1824004582758588422),(11,119860593524871),(12,9798992004),(13,119860593524883),(14,933445177628180504013431128093),(17,18790662149),(22,1261029337617039367),(26,16979255381),(27,115465993148861215547187248),(28,1135033011521355909),(33,13208337187768711176199),(39,8560262142081161560199),(40,7305698876042572267655),(42,153933104422919),(48,55615273720260400692052055),(54,1769950940997263366),(55,129671388038151777913839637),(59,923325895078453383),(60,945894393560854487196821340198),(61,1067447680156934276),(62,5517483923390293037753372413853702),(64,51682885140499),(65,33615953920645153763243647081856244116683739160582),(67,193520556679197),(68,15237506058024617959431),(71,8302034749398522790045),(72,936836693155217543),(74,123323420585954960468361245),(75,7674638254519052542072),(77,911216960888168195677751754797),(79,463922444504473607),(80,1000371018179327176932072439861),(82,324017288850842237005538873922860986880914972435595268),(83,25569468520),(84,2150175607069896742861363115909124),(85,959366236768223379),(89,13209309965838315200559),(96,8120885333),(98,207993875794555023565875363844),(99,99516339626118),(102,116560312991796),(107,79172890599433),(114,224857241894961),(116,123710025072760),(121,1274554979637575684),(123,1139536064278200407),(125,544757697290689814531754999892),(126,6936818032816577216652),(127,8302021207809422663822),(128,9298010288047657279635),(135,1153045214564941969),(138,436899746758705172),(139,13023761630398553096200),(140,4464607518428148318249),(141,101159297933335),(142,8265037665812069138574),(143,16980279416),(144,13577299091387939422253),(145,1013423728363749521),(149,4612235510914549719069),(150,1026920227353051177),(151,51177427936563469212387987540404125700),(152,1720444884831682607),(153,108211478896886720404004943),(154,21475328017),(155,123709353599124),(158,10134519928),(165,13577366648683569217577),(166,10773348923201055662084),(167,10773348927599370608644),(171,9334881263145949872276),(174,810742502202318980),(175,1026915284316102788),(176,1445715960773869616),(179,1324083581899038726),(180,557137400689865342179276021812),(181,1324114368627269638),(183,4464562473632761446429),(186,113945944516668457394937897),(187,762659319474213650280250245124),(188,8191129076933927813265),(191,215421515587522926698720968708),(195,14905541226990418763829),(196,139100301500468),(197,9335083926778918805640),(198,123709689569486),(199,1819630179841818677),(200,125906229469332),(201,1387164214124453908),(202,11275280489),(203,4686022490508124454999),(204,4649056922773817245740),(206,563009333223718953),(207,129672347174268019105546306),(208,563009333223563293),(209,13909408048608015351885),(210,102266259734690),(215,153937332576278),(218,15385147558008749203492),(219,3837138962656104988680),(220,101167217877140),(221,123323420671528301392224322),(223,138554371571901),(225,125352782274665),(231,1657381842846081063),(234,21104030009140724628202379155176013868),(235,115465993148859566548385839),(236,2515281262251981731506388558430236),(237,1720444883556851799),(238,14094753694022032130095),(239,1878069770264682532),(241,111234310058350045316292653),(243,9445872497403442348194),(245,8121065517),(247,1387177408263913501),(248,175925887344657),(250,1031448024021442708),(256,1441321209106374676),(259,1711436586065633325),(260,1459221259950268420),(263,2150190460839210870385627648663556),(282,4058752123909970722864),(284,2576175536713622981926657091674158),(285,1603350193733673028),(287,1540287703718486023),(288,42540407589477549332656522395254587444),(289,4686036011203349512284),(290,13208440781555660283974),(297,4649056922773817229351),(307,15237582619218283118654),(308,13577272069241694453807),(309,851279847053607069),(310,1139514621721690274),(311,1139514621251829917),(312,841883855432596268745663037460),(315,13134545706772720951337),(316,572025880273715260),(320,468396903650983944),(321,12819202210),(324,1441220604396478512),(326,1711437685778587740),(329,38085258972483372102139948),(334,70126147105800488412659846),(335,1031445275242373267),(338,47832312872979),(340,1459212463857246212),(341,1468220762757849094),(343,1139536613564719249),(345,7969952820925654245509),(346,7748194943147316844747545991725117),(347,572025880273846364),(350,4058770142156972343376),(352,1468229558850871302),(353,66527232188501),(355,13826056326),(358,423386198426435604),(359,126035128867289459990233148),(365,6267579042081335271672296522612780),(366,15238595941778422685775),(371,1030089729150913121985339998212),(372,108209191577182775024566279),(373,15053020595190753755202),(374,990910679572783251),(376,98964167532596),(377,85767678763029),(378,37782953658532082238308398),(379,1459212463857246217),(380,558512880086581315),(381,1819524075560099884),(383,463924093772226582),(389,1153045209396535389),(391,130307430326444),(393,1711436585126076507),(394,1441220602986995729),(397,1720444885033164879),(398,6198664521646495924264),(400,8458022326779394266463513256206342),(401,13208337187766362595375),(403,68629144009654251201440942259461283910),(404,37480722248663321169739820),(407,1657384043480211504),(411,13577375661930608123949),(417,500916249372891043180126454845075102203945),(418,119996218165282677155143698),(419,1013431426489106552),(421,2515281262251981731508037960089628),(423,208915598762037),(424,1531274456545263635),(428,9445746396066469290144),(429,124828379849043921597087831),(432,202318260559913),(433,138546787590249),(435,8560320693827206938773),(438,139096341921879),(440,13208337187766832455727),(442,13577299091390624178253),(449,51177427936563469212387985891740778502),(453,13577375654783446548521),(455,13577375661930608123952),(456,1013428677709635717),(457,126035128804232467466305562),(458,127558718496932),(459,1139532766214004893),(461,4612240021110173220910),(465,262473513614020486333089488900),(474,1000293939048493141575093026836),(479,1950091627557322772),(480,1139533859148005463),(482,125909182669013),(483,1265581320789745743),(485,138546787311701),(488,102762568938409255967694868),(493,8276203673190378826876190141726749),(494,3925075450783618377343316166826187305271738372),(497,122408425186410819356295234),(504,15090697708023262289940),(505,206720266608692),(507,3449175),(512,1661881595122647120),(516,175930249289745),(521,1013431976714764433),(523,218259904036963),(525,945889557857553510131827433559),(526,4686036011203483729982),(527,21104030006664844844788541429882683433),(530,126033652911562739270451205),(541,314468808837257363755238744070),(542,7707850503865366739109016880250917),(551,33249260523574189116170278),(561,32040223973969267557703684),(564,1139529467276009619),(565,66527366406229),(566,314468810091802611547632033836),(567,9445746394417000456352),(575,37783433336941040001228877),(576,6936846558568276579038940627583052),(579,66527432966152),(580,1013432526000660600),(581,138554371571884),(588,2535563671855448907461402672087084),(591,76171071437359852419358856),(592,153937466695687),(596,262472608100405034158728986628),(597,125908376952996),(598,1585326998728441905),(599,69827108929583),(610,886463599641382996314285588558),(622,4686035998007800537108),(626,193520556802065),(628,49187358565167906820731697376048496644),(632,3449189),(636,1711436585126060123),(637,153934379589637),(640,153935184994309),(641,9445872497402972487837),(642,65977208004695),(643,1823994136525709318),(644,13208337187768913027151),(651,125908847075349),(652,3481897),(653,1769950938648330244),(654,1787965337157812228),(656,1751958533056086060),(657,1823994134176776196),(658,3318039),(659,1842008532686258180),(660,8560262141533351903367),(661,15385147558008749203476),(662,17614360247760827689729412805945384964),(663,68725986992181),(664,3547445),(665,188572754493532),(668,3318025),(669,3350797),(670,3318031),(671,3481873),(672,3547409),(673,1769972931565568044),(674,210015244730415),(675,3173137230899041058820),(676,3514653),(679,3449113),(681,3514649),(682,3547417),(684,15237582619218283315238),(686,3350811),(687,3416349),(689,1139532216055480440),(690,32946955232168386186657838),(692,3252517),(693,270245117116448776),(695,3350821),(697,3252519),(702,8194856082979735404881305390972934),(703,1337628469936914480),(706,3547433),(707,1787960941393371154),(709,1783483730447679532),(710,9335083946569658286237),(711,1819512527466643500),(712,1842030525603495980),(713,105006112079889),(714,14352044320389790793794),(715,14499618272979467206722),(717,14942340130748496445506),(718,13134568225872583925796),(720,4058770141607484588068),(721,1819524075560099889),(722,17614360255194815450199064448174727207),(725,208915598770235),(728,188022797295635),(736,3547457),(738,1139534415614607388),(740,3318085),(744,3252551),(745,3318087),(747,1878068121400131634),(748,3318097),(749,14610298737421724516418),(750,3318109),(757,1819512527667970077),(760,111225861345967199717154864),(762,1819630179841818684),(763,3579091739247999860806),(765,38387896242240905932324934),(766,125909182677205),(767,3514711),(768,14905446626656480772125),(770,80273342496854),(771,1932095923027591238),(774,1153045214430691535),(776,32040297616812779986280454),(782,2892057),(784,436899746759016496),(787,1044953874766004359),(788,1139511872942481555),(789,572015983528230960),(790,1387141674538803220),(791,1031448024491663508),(792,8120664081),(793,3449191),(797,1540300898059345987),(798,307042076661112988414421516332),(800,1720444884831576111),(801,14906410433264178659369),(804,1540300897656692758),(805,3481969),(806,125907236061293),(808,1860053722890649650),(810,66527433293872),(819,12876304794493026664514),(820,51177427936563469212387987541813526534),(823,8120664105),(824,68726255165481),(828,76472675441733133644497041),(829,11843372695856515293204),(835,1153060608130384076),(847,175924880678941),(848,8449568166842102784136),(850,66527433310268),(856,175930383654953),(862,25233924197),(865,13134644787616005259300),(873,544992733677658141),(874,108202919607636519708975187),(876,1616862093402497118),(878,1842008535035191302),(880,484579372508127609298420768501293839138852),(887,10920940888539839766533),(892,98964570234932),(899,13208422760010325221414),(904,66527433310225),(908,98966516506685),(910,8120664112),(914,115465624213968196417077286),(915,3984965147611575386129),(918,80273342496888),(920,103366442524805),(922,1747442840008957956),(928,20771337609745775615891122542405337132),(949,10920940892388331790341),(959,1387137825308483604),(967,12618036870511105556559),(968,1720444885033271358),(969,1540282755446382614),(971,3416421),(972,33249445004552116728627268),(975,1387155418501308469),(976,3383639),(977,3416445),(979,4612235516962065334364),(980,4612235513113774637133),(981,1720444884832018494),(982,1265563178176782358),(983,1531274456680013844),(984,3383679),(985,3137917),(986,38388006927213896558936144),(987,169330361147421),(989,3137913),(991,3121473),(995,13577348634285194215472),(996,3416405),(998,129757741613225),(999,3514721),(1000,436900847075950640),(1001,279256165802983444),(1002,3449173),(1003,115465033918161135642271766),(1004,18791702536),(1006,3137857),(1010,262470492037476332793191841836),(1011,959370087072440467),(1016,3416373),(1023,25703202864),(1030,139102986403949),(1031,66527433310256),(1035,3383655),(1036,1720444883154198590),(1037,15384967400829514850324),(1039,572025879065509936),(1040,3121529),(1041,21475328041),(1043,1031425481885589637),(1044,1135034664815788228),(1047,1878069772278267964),(1049,940942028867007175288410308644),(1051,6494042131851214160008),(1054,1139511872942481541),(1055,1711437685778645084),(1056,4612235510914550038581),(1057,563017030878871612),(1058,563017030878797872),(1059,208915598884909),(1060,1711436586065240109),(1061,15053020599039849799746),(1062,193520556818449),(1063,1711436586065633372),(1066,37783433354950489835978772),(1068,1711436584052219964),(1071,3984965147614998298672),(1072,18791604244),(1074,102770058244436240212721684),(1081,1265558230038773780),(1082,8120352788),(1086,32988570238996),(1087,18791702550),(1088,1878034033519509524),(1089,1711436586065690677),(1092,14295474323),(1093,1711436586065633340),(1094,175925887311889),(1095,38387896264764402096791593),(1098,1715922041267961924),(1099,175930249445405),(1101,13208364209916567248966),(1103,119688268305299409180672066),(1105,7674633757517434462344),(1106,1720444884832018526),(1108,38388006954236043609112624),(1112,4686035992510107975709),(1113,8276168942867349097396086977994818),(1114,33249445004553216239992870),(1116,13208422760010325221446),(1118,4686036011203080978492),(1120,25703686248),(1124,15385134050510213890067),(1125,116556756279380),(1128,1603340847884836900),(1129,572017632124321840),(1130,13208364209916567396390),(1131,13208413748962578186278),(1132,1711437685778513980),(1133,1071978770998018193),(1134,4685936921015491215398),(1135,1139534415280119956),(1136,1720444885033402430),(1137,8120680496),(1142,7969930302377627287687),(1145,1823994134915096582),(1146,15301681193),(1147,1585336894333083677),(1151,1612358492567167043),(1153,1603340298196131876),(1154,1612358492500041798),(1155,193520556802127),(1158,193520556802125),(1159,1261034836450385940),(1162,1603420021110669379),(1164,1711437685778587708),(1165,175930249560117),(1166,1720444884026613847),(1168,126035128849273411609469005),(1171,153937332477957),(1172,544994935452770340),(1173,1387177408666705956),(1174,108211847831768195333365839),(1175,1837514832556367876),(1177,13134550210374026240036),(1180,210015244501051),(1182,115465033918169381509677135),(1184,13208413748962577801223),(1185,140754468700269),(1186,14094897809210108289103),(1188,175930384293947),(1193,10920940921525859852293),(1195,76170185763930494244798588),(1196,3837138962656104972296),(1199,11363433064927097757716),(1201,4686022485557973049373),(1203,63473212927221098099327446318045315116),(1208,25568968752),(1209,972894630655205523),(1210,1720444885033402462),(1211,7859141737249185743005),(1212,1026922432013565992),(1217,3407993),(1220,101166210342935),(1221,14966907014),(1225,486445940870971409),(1226,1720444883556876350),(1229,1319609671501783044),(1230,1720444882952806479),(1232,3579091739248268337174),(1233,563003285842878486),(1236,138553766912067),(1238,990910679572783237),(1239,66527702065219),(1240,8302034753247350751377),(1243,125908578640020),(1246,1062977070777933988),(1247,36875853429412795251048468),(1249,186922681524277),(1251,1387137825643929620),(1256,175930249388061),(1257,1657385142991847465),(1260,4685968444013859700798),(1263,1139534415280120004),(1264,104465954029703),(1267,4686036004055785652309),(1268,886453928013460644046087454726),(1269,4686036005155297280092),(1270,4686036005155297280085),(1271,89464348038147043567673380),(1276,66527432982548),(1277,563017030140936221),(1278,4686022500404198957150),(1279,14093884498193632993367),(1280,8154032906459895627836),(1281,117110136447109),(1282,1842020080779714564),(1283,8120336392),(1285,101166815166614),(1288,153934379515921),(1289,12544348973408069525524),(1290,125908847075476),(1291,25233924137),(1297,139103322153108),(1298,193528073035870),(1301,75324599894032),(1302,657600871001948200),(1304,1153060607123431581),(1305,175926021685295),(1306,11363649242107861958661),(1307,10920940922624901677063),(1309,188022327394323),(1310,423386199433068564),(1325,4686022490508124471376),(1327,2576128491667288936085707345477676),(1328,209461126332464),(1329,193520556818509),(1330,262463237744553761983627837444),(1333,32038674249289998237229062),(1339,13208364209916566986790),(1340,51177306242105847302383458256748167174),(1341,13909417055807135875151),(1342,881445952805698018997334089749),(1344,119687567288493311217205314),(1346,1720444885033345086),(1347,4686036001307274756144),(1348,1261054628464869384),(1350,30226355566147163803279364),(1355,1711436585126027349),(1356,3300654586388159899674493626128887334977028100),(1359,1711437685778645052),(1363,4686036001304657494064),(1364,129757741613093),(1366,1531292598890307652),(1367,125906699329705),(1369,1387176309222187044),(1370,107598235323386772274356229),(1372,210015244632123),(1376,1711436585125765173),(1378,123155436830816),(1379,1720444885033345118),(1380,1819512527668027438),(1381,2150158270771006118243477641109550),(1383,175930249560109),(1387,1711436585125773371)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744256 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93413e8a6115ad 0x10ae2ca87348843 0x10c624981630885 0x2a0221cc25d1045) (w 0x25c4103443f868a 0xb7223ec25d03da 0x120e2db85bf0f9e 0x121612f83b10c41)) (q (w 0x131e1f083530bed 0x33204ec09d0bad 0x336384835705e2 0xf3c0938169081d) (w 0x1c2437d81890e16 0x1c64500824082d3 0x1c240c4870b02d2 0x5a41ef89fc82d3))) (q (q (w 0xbc438584d30e06 0x5a638481890a26 0x1c244ff87bb07e5 0x5a437f42418df2) (w 0x62438586fd0482 0x29ac46a41698e12 0x1c3406681688313 0x71c0e58446819b)) (q (w 0x196440b837111c6 0x2b4430416989a2 0xff418184ea8483 0x70403d42f1875a) (w 0x706065895680f7 0x8aa062c6ef0189 0x1407b436786ce 0xc9409887e481ef)))) (q (q (q (w 0x2292098c7910a1a 0xf2c3a24245848a 0xea41ae43258eaa 0x9c6483827086e3) (w 0x2a7a1f9c2051191 0x3043a340a7814e 0x30435343fd8eae 0x124116440f8d52)) (q (w 0x30439e40498096 0x2b043f2404b8e9a 0x6c60d88218888f 0x762037c06f1425) (w 0xdb43a644df94c6 0x138e1e0874886db 0xa4207bc0f70e95 0x9243cf416182c2))) (q (q (w 0x1ac4564864289cf 0x8540588a7889db 0x16e425f88808a1f 0x12fc441451f908a) (w 0xdfe299837e8a6b 0x2a1f1c3e3031d 0x62005c1fb0afe 0xd12176c9ad05da)) (q (w 0xf843d345338b62 0x11f43f2453789aa 0x107c2108495092e 0xecc23981f909a6) (w 0x107e01a83cb0742 0x8522abc25d0b21 0xd435445358a6a 0x2b04072455b8d4e))))) (q (q (q (q (w 0x16e433b81bb0522 0x169c3f885310f9e 0xfc40dd456184b2 0x4b609680cc8aeb) (w 0x20ca2bcc3b10341 0x15ee23987970f46 0x8a20a5c1f90295 0x2124223457f8196)) (q (w 0xb3c21e857a888f 0x42167c7a308e6 0x2e442a4011802e 0x97c4584017876e) (w 0x4600d8010876f 0xecc1518895109d 0xf841cf89a08037 0x10f624a82f48547))) (q (q (w 0x42138c3ab04e1 0x13921d5c3c907aa 0x24621eaca110c3a 0x1606563857b8f66) (w 0x65e26983a9032d 0x7cc23b81470b41 0xf241778686828f 0xbbe39880cc83e7)) (q (w 0x13ca068c0d10199 0x15543d18625095a 0xf2643e80eb0a9a 0x12b624b8641096d) (w 0x19942e085f1051d 0x1cfa2c4c6610c96 0x8522cac781000a 0x33412a857100da)))) (q (q (q (w 0x9fc1178a6b02ce 0x1c944ca835b097e 0x5cc11f8451114a 0x1ec449c88170f42) (w 0xbe42ca836d00db 0x1994298803509c2 0x644120818a8b33 0x78c0c44241845e)) (q (w 0x9fc120873b0313 0x55a120c45102e6 0x1ac09488a310fe 0x1b0438886910692) (w 0x114426886650aaa 0x8bc01a80050e7a 0x1654120826706ee 0x1ec455c881709c2))) (q (q (w 0x19942aa88cb0112 0x1984325865b0f2e 0xd439e845109a2 0x55e00283e709c6) (w 0x1cec51a80a501d9 0x228c33c858d015a 0x17141a4806b0252 0xddc25f86910ab6)) (q (w 0x99c3d587110da6 0xd436084e105f2 0x14c42aa800502e6 0x1ec455c83eb0cca) (w 0x114424786d50112 0x138c2668659102e 0x123c0c4406b87ce 0xc0c1c740a588a2)))))) (q (q (q (q (q (w 0x297c14385890313 0x110c261809b0a1e 0x1ac13f80a50106 0xfac0ab8ab9019a) (w 0x1ec4044864b07da 0x16642988797102e 0x199432d86590cc2 0x1654247845109a2)) (q (w 0x1cf40b984e105f2 0x29aa035c005006a 0x235449480890282 0x143a041c817089a) (w 0x19a204dca6b14ee 0x205c044809b0a0e 0x26c143838e8137 0x1984325853108a2))) (q (q (w 0x9f404182fb0e1e 0x133432c866504fe 0xa1c3e340838e7e 0x297c2b283030136) (w 0x1984325853107da 0x1ec422882fb123a 0x1964332827f04fa 0x1b4118409b899a)) (q (w 0x20c228809b00c2 0x1c3c32c85310416 0x1b626686650e7e 0xcda041c0b70401) (w 0x13340f586610c96 0x220c0d48ab28137 0x29612a81eb0522 0x169204dc09b0e79)))) (q (q (q (w 0x1b8c0fc89d30312 0x2ae425d844300d6 0x192c22882670f56 0x1cf446588170f62) (w 0x26c26686590cc2 0x1ae3a387370e7e 0x19e403a8091018d 0x4a436082850506)) (q (w 0x3ea03ac1030b8a 0x3fc0084091818e 0x1dc03a80e30246 0x9d4048807f0692) (w 0x40c2e28129019a 0x2474036806a80eb 0x1ec439b873d1196 0x1d0c04d84cd0cb2))) (q (q (w 0x332035c0750e8e 0x89c066406d82a2 0x1de11280cc80eb 0x33203fc2290199) (w 0x82c06a40918456 0x32e06580cc8137 0x33206ac21d0199 0x87c06640d381a6)) (q (w 0x3fe0a980cc81f7 0x332091c22f0199 0x564066415182aa 0x5560ad80cc82a7) (w 0x5720abc20b0461 0x86c06641598416 0x57611080cc82b7 0x3320c4c2730199))))) (q (q (q (q (w 0x20f406641a98446 0x82e13580cc83d7 0x3320dcc1b90199 0x25dc066421b84da) (w 0x87e4bc80cc843b 0x332110c8270199 0x64406640ab8156 0x88e51880cc8323)) (q (w 0x332112ca030199 0x18a40664227955e 0x79e0f380cc8453 0x3320c5c18b0199) (w 0x1f9c066422b92e6 0x8c614e80cc845f 0x332063c0c70199 0x15fc066424186ce))) (q (q (w 0x3360e080cc84cf 0x706013802510c9 0x9ae20a848f0989 0x192c32c87b1006d) (w 0x109410c40378cc2 0x1994298865b0186 0x38c07086048187 0x8cc3208aca81c3)) (q (w 0x29c53d84b309f2 0x1984325865b0f46 0x19643d88975083a 0x8ce26984cb0346) (w 0x1cb2136c8c112e9 0x1022139c0630566 0x19ec41142758b72 0xa7613280b70523)))) (q (q (q (w 0x1f920c6c33f0319 0x1e8c54b84991242 0x147c09a42b388e6 0x8c219bc25903fa) (w 0x8ac16a82df009a 0x1cb4069836e809b 0x9342ab433f8456 0x1e842a7853286cf)) (q (w 0xbea1b7c5b70b76 0x176c1b7828b0d3e 0xebc1cf83e70b36 0x1474479808086ef) (w 0x9f417d858b0942 0xa2c34f86b109f6 0xf9c1bb8483078e 0x23dc531896686ef))) (q (q (w 0x15541e387b10c4a 0xe3e358869f0a96 0x1e2a040c0af0101 0x1df41b78345071e) (w 0x14d2057c0810e56 0xf2a1b7c7f10f46 0x103c359438f806a 0xebe4a287e4873f)) (q (w 0xf1e22f8151086d 0x16e21e5c57b1509 0x9a220ec88d036a 0xd04476426983ca) (w 0x10de1e684e2884b 0x2852226c5551421 0xbc415a41138226 0x894065872c856b))))))) (q (q (q (q (q (q (w 0x34435941918322 0x32606489b6844b 0x1a642388aa90839 0xb2c3788273033a) (w 0x20a412c82d108be 0xe641eb83d90f12 0xac41b580c90562 0xf5c1ec88288193)) (q (w 0x5cc516829f04e7 0x10bc01981bd02b2 0xac406482d3072a 0xb4c15882728067) (w 0x26dc01980d1142a 0x1802019c03301a2 0x4d451540c983ca 0x154c2df82571046))) (q (q (w 0x1acc02980b701e2 0x1940c841598066 0x41c27241918de2 0x14fc3e78a11011a) (w 0x16ec2de85bf0a9e 0x1392083c33b03f2 0xcec0848105022e 0x42c29f808c820b)) (q (w 0x41407883d50aa2 0x7e419d8107026a 0x41604383dc811b 0x2d42c180dd0f9e) (w 0x114c1408183036e 0xd5c13381390eee 0x2640fc877d0e56 0x3c42508104816b)))) (q (q (q (w 0x16fc2a787cf09f6 0x2d412388230b76 0x19c031872d0132 0xd5c0c8808d0d32) (w 0x1acc029877d0e56 0x19e3a981590066 0x23628c85bd0811 0x6842dc839b105d)) (q (w 0x6040b1831504be 0xd1c3c48317011a 0x1acc3958399079a 0x13422481fb0066) (w 0xf140c682b10eee 0x1d8400780530702 0x18c34c85fd00ce 0xc404d8a2d0032))) (q (q (w 0x26dc03387610066 0xc603387610702 0xe6405b852b04e9 0x277c3c4826506d6) (w 0xc411580330d66 0x19c3b083810562 0x1341488a2a809b 0x9941b58399016e)) (q (w 0xcc35989df0f12 0xe0415880310456 0xcfa018c0670ec2 0x63416b8347058a) (w 0xe0401882b1078a 0x1e22026c5fd0067 0x1bc427e86b30af2 0x5440ae80d108e2))))) (q (q (q (q (w 0x10cc50a842f0a2a 0x1d84158836b0592 0x11e40544063809a 0x15e424283c90fa2) (w 0x16c3c483b104be 0x4e4216828109fe 0x11243b0877d0e56 0xf6a033c1a903f2)) (q (w 0xd141f8808d810e 0x16fc06d854f0f9e 0x91c411887d0b76 0x117c37881f900ce) (w 0x1d843a9877d0e56 0x34435980ad009a 0x5742194067942a 0x5f4125852c8153))) (q (q (w 0x161434f882301d6 0x16c32785c10aaa 0x4e423882810972 0x1e24054824109fe) (w 0x1cac0fc8453090a 0x1acc05687610efa 0xc3424f40a981a2 0x41615883c70316)) (q (w 0x41437880a90eed 0x285403382d90662 0x1d4c02680310562 0x18e158836b00c6) (w 0x1dc12385050fa1 0x1d840fc80630732 0x153c21f4067809a 0x21f42dd847901b6)))) (q (q (q (w 0x97c44b85790fa2 0x1a6421283ab0f12 0xd941ea86b30e5a 0x2b406880d30196) (w 0x1df439582b100ce 0xe6402687610062 0x1363a981f900c6 0xf1c0c58311093d)) (q (w 0x18c02686f108be 0x1cb2026c0310562 0x99c06983650a52 0x18e27b856300fe) (w 0x1aca033c1510955 0x6fc03f80d10342 0xc415880630f12 0x11c403386f10732))) (q (q (w 0x15dc0b540638622 0x23cc0bd84b503a6 0x1504325808b08a6 0x7ec00583d50b0a) (w 0x1a64312861f00ba 0xb641988341080a 0x2e395803b058a 0xd0434c805d0169)) (q (w 0xcc3b080670de2 0x15c02d84a88117 0x24c0f080b510be 0x1ddc22987270d32) (w 0xb6415c832d098e 0x2c11880990116 0xf643a986b300f6 0x54c0ad848b0ac6)))))) (q (q (q (q (q (w 0x3c031813902aa 0xc43be872b0562 0xcc3b08399009a 0xc4423880670de2) (w 0x27aa005c2b1085e 0x1cb2031c3e7091e 0x18c3c5407b884a 0x1ddc3c483990ec2)) (q (w 0x1d82045c7530066 0x27bc2c540938a0a 0x1894125825b0b0a 0x24c1ff80af0fa2) (w 0x22c1ec86b303f2 0xe643be81390ea6 0x19c37880330ec2 0x22e00587770892))) (q (q (w 0x99c069836500f5 0x1ee27b856300fe 0x6fc2bc822500fd 0x264c34c807b0f12) (w 0x10d41cc84710622 0x19c37880310562 0x1d84045800b0892 0xe2c149400b8066)) (q (w 0x92c27f84710966 0xa3c34f88230f12 0x154c32585bf112e 0x7e4229877d0aa2) (w 0x53c1258a988067 0x16fc2c1869f1046 0x232033c1f908a6 0x148c2b680670f9e)))) (q (q (q (w 0x3ac1f880db068a 0x48c378803309f6 0x1acc396803b0eee 0x34406980cb01aa) (w 0x1df43958419015a 0x28540058753009a 0x17f43b040338016 0x2e0058033009b)) (q (w 0xf34359829d0f11 0x1bc40268399079e 0xf140c682df08be 0xc415887610702) (w 0x129445c40338016 0x1b72026c4f309de 0x1d4a033c3f10942 0x1e24019877700c6))) (q (q (w 0x2852031c78b0732 0x1e241d886b3019e 0x299203dc03300c6 0x1284495826304d2) (w 0x155429881b50c96 0x212c312861b0c3e 0x22e15284530376 0x149c2a88519146d)) (q (w 0x77c30d408d80ce 0x7c03d808d0376 0x1bc4229877d0e56 0x1e2401982a50eee) (w 0x210203dc00b0ea6 0x1e241ce84d507c2 0x23600587530066 0x22e03385010115))))) (q (q (q (q (w 0x1cac04581df0a99 0xcc3a987890efa 0x2343bb86f10016 0x98c0f285908117) (w 0x146410c81831256 0x154405d805b0fe2 0xa9403385270a9a 0x205c44d83788127)) (q (w 0xf9424882bb0f42 0x6ec17586190133 0xa7c00c803b0126 0x22c1d883ad0d66) (w 0x1df4395807b011a 0x18c3a980330f12 0x1ddc37884530016 0x217c108890e80f7))) (q (q (w 0xbac1d6847909e6 0x3cc07a408b9096 0x13bc09585b1046e 0xe7426a83e10726) (w 0x19c04c808b06a6 0x15543d187a10942 0x114c312861b0c32 0x83c295408b827e)) (q (w 0x101419a8259009a 0x6ec50289a30eee 0x1363d1872b0efa 0xdea046c64d1581) (w 0x10c413484c107f6 0x2342c8409388a6 0x205c325804d0126 0x152c2a887a30f42)))) (q (q (q (w 0x6ec0338a050a9a 0x4e409d813f0116 0xac4378845300f6 0x1e24005877d0e56) (w 0x1363a987770066 0x1ee02681390955 0x22e02682b10f99 0x2b414f80390e59)) (q (w 0x15840f782190d66 0x2c3be872b04b2 0x18c3a987890066 0x22c238807b009a) (w 0x210c2d188448073 0x2ec25f878b0a46 0x9642b082190426 0x22c23880390076))) (q (q (w 0xcc152877d0e56 0x2c3a9878900f6 0x47408984fc8073 0x140c0288085050a) (w 0xfe4018800f0a2a 0x36401c83d90066 0x189451286a0809b 0x8c16685550572)) (q (w 0x2c05d8031009a 0xf6414f872d0066 0xa0200fc01f0072 0x1bc4229805b027e) (w 0x2c3bb80bb003e 0x18942c88094803f 0x1554130824f03ca 0x4fc27d856b12b2)))))))) (q (q (q (q (q (q (q (w 0x1cac378845300b6 0xde2011c0bb0efa 0xcc435082b90f6e 0x1fc43d086250806) (w 0xc42a6854b0aaa 0xa2a026c00b0066 0xe342ae80f9047a 0x16e40868111012a)) (q (w 0x169c3f885490f9e 0x9401082570432 0x1df4395804d01e2 0x1acc01180bb0006) (w 0x2c0198777003e 0x7e3a980330a0a 0x8615c850506fd 0x123408880c90965))) (q (q (w 0x18f429d88db00e2 0x257c04382eb0b36 0x157c3f8864b0c4a 0x1a642a685510aaa) (w 0x1bc422483d501d6 0xac420c86a105b2 0x1384018877d0e56 0xa8c01080b7003e)) (q (w 0xe642b183d90d66 0xe43a9877705fe 0x1f5a010c00b0066 0x452011c3e7091e) (w 0x1acc05b80210662 0x2c019839907b2 0x8c3c540218072 0x152c011c7a10f62)))) (q (q (q (w 0x1d4c3bb803301d6 0x8428b404d81b2 0x1a62010c04d01b2 0x140c426819b02f2) (w 0x3c3c5851507ce 0x843a9803307f2 0x8601c83d90c32 0x208c09a80dd02fd)) (q (w 0x2dc12b80eb01e2 0x2c39580210d66 0x152c2db8753003e 0x1d4c3bb80230043) (w 0x67c2df40238066 0x136247818f123a 0x2814291878b07ce 0x1ec401180dd01b6))) (q (q (w 0x7c3be872b0042 0x2c3a987770066 0x1df4026878a8043 0x16c429185270f62) (w 0x1e8411f872b003e 0x841ef800b0eee 0x4200fc0330ea6 0x40c15781d9070a)) (q (w 0x2852011c4e106ae 0x4c00680230136 0x4e1cc898b0656 0x7841c585151285) (w 0x254359829f012e 0x4c35086f100ce 0x1a6419883330f16 0x298c42684030732))))) (q (q (q (q (w 0x152c30c864507fe 0x1ddc01083df003e 0xcc1fc80390ea6 0x1cac3be80310016) (w 0x7e1c7831c8027 0xfb40ca82f50465 0x1b7c3768975123a 0x7c26686590f62)) (q (w 0x2a14247827d04fe 0x7c26686590f62 0xeba00fc6f50dd6 0xeb41ce81ad1292) (w 0x236444181dd0e3a 0x19942e084d304b2 0x198c3e786590f62 0x7c3724021899a))) (q (q (w 0xb6c33b8848803f 0x1bc2011c4d30a62 0x11c535401f803e 0xce124862c8063) (w 0x11e32081c70e0d 0xaca026c3a90519 0x149c4974051849a 0x109c013847500c7)) (q (w 0x1b6448240278852 0x140429184ec80cf 0x2ae413f8a5e80e3 0x123c5428ac70346) (w 0x1e8c42386590f62 0xc9a03dc4d30cb6 0x1e8418d849b07da 0x89c00f40858f62)))) (q (q (q (w 0x1d1c01a8756810f 0x161451b8070806b 0x17a045c5c10aaa 0x7a02fc0df0006) (w 0x1174003408d82a2 0x256009876c8127 0xca204bc455000d 0x72409740998606)) (q (w 0x1704298828b0106 0x21d438e8665007a 0x2dc12b84cd140e 0x2a61c083908137) (w 0x2d63548005081d 0x1652064c38f05f1 0x112c28440d9871e 0x3d626e838e81e7))) (q (q (w 0xe3a07cc38108dd 0xa542154105876e 0x11e0e58046820f 0xdba084c4970879) (w 0xe7429b410b84b2 0x44626981dc821b 0x182042c2bb0109 0x1bc1c7406188a2)) (q (w 0x2f605e81c080df 0xba2089c44b04d5 0x1b400f4115882a 0x45e22f801e80db) (w 0x7a08ec1ff003d 0x3fc00f406580ca 0x48e091801e81ff 0x7a095c16d003d)))))) (q (q (q (q (q (w 0x5c400f406980d2 0x7e0c2801e825f 0x118209dc17302bd 0x5cc0ab413f82e6) (w 0x2e605c8270829f 0x82098c4650261 0x1c20a8c4cd1042 0x9410b40718942)) (q (w 0x2a220a9c0bb01da 0xefa01fc941007e 0x26c5038665004a 0x9605b8257099a) (w 0x26e00a83510a45 0xfa41fd84ad0fc9 0x9120aac4d3075a 0x39a0abc6830c6e))) (q (q (w 0x4f411641598086 0x1ec267415b825e 0xae015814c82bb 0x18e22d895300c5) (w 0x5360588205042d 0x106020804501d9 0x8a022c7ff0a19 0x23403a40ed891e)) (q (w 0x5ae128862c82bf 0x5b61be831f06f5 0x420b8c3e7047d 0x6320b9c35907ea) (w 0xe04208840d0786 0x62403681a882f3 0x394175406d8246 0x5ee1048aac81cb)))) (q (q (q (w 0xe9c017899b02ed 0x6620bfc35d06be 0x6160b582150646 0x105408a82ab13d1) (w 0x1e8c42c8370822b 0x1d220c4c3a90f92 0x5fa0c5c75b08d6 0x1a400c417f87a2)) (q (w 0x11cc015406580ca 0x16442d5892b02d6 0x6ec05281e90ade 0x199429885c10e3a) (w 0x198c3e7865b0f46 0x12ca015c259099a 0xcbc19e4069901a 0x6461d6890c82d7))) (q (q (w 0x7440e6814b09d1 0x9742b783670ed6 0xa3c32a81bb0aea 0x16142aa85c103f2) (w 0x192c33187cf0cca 0x52e22e84d10cc2 0x65633285c10871 0x1d6a0cfc20906bd)) (q (w 0x97438e41a188aa 0x14c00f41a383da 0xbc231401f83c2 0x1704298820080a7) (w 0x8640c98052835b 0x252029c7f11036 0x20da04ac7770896 0xc40ab411d823a))))) (q (q (q (q (w 0x136c23b81c90ab2 0x8d44ec86190f9e 0x123c2018a5b057a 0x125c0ea41b58896) (w 0x69600781a4836f 0x82a0ddc00f04dd 0x3c10d41bf801e 0x71e007821c8383)) (q (w 0x79a0e5c00f0505 0x3c33c41d3801e 0x6ec07e81a4801f 0x112c3da40fd823a) (w 0xc241828798823b 0x1e3a0d2c1d90696 0x19c0ab84bd0bfe 0x110a0ddc3e70576))) (q (q (w 0x19b440b808902ce 0x59e2ed8573088e 0x75615d83ed0bf5 0x76618283010f31) (w 0x134c15d83ed00cd 0x77e33383ba83bb 0x77a0ecc30903b1 0x77e1c7838707ce)) (q (w 0x166c12b80b70769 0x29aa0d2c1d9034a 0x18cc10188d50166 0x19fc15f85c10bae) (w 0x76c03386850cfa 0x77c0d284d90712 0x10540ec8147071e 0x12f430341e1891e)))) (q (q (q (w 0xaec1f6806702ae 0xfcc013818282af 0x19f40b285850f2e 0x13640ed844f0d0a) (w 0x7840d281f90282 0x51c0ec815703be 0x123c009876d082a 0xe3c08f8777012a)) (q (w 0x1d4c3be872b0f12 0x7640b340278f16 0x254247841503b6 0x1d4c3be872b0eee) (w 0x19b43d8847309a6 0x1ec4088878b1232 0x246433b866d0b82 0x138401c876d0ce2))) (q (q (w 0xb9a0b2c78b04b2 0x2a9c17d8053028a 0x85410c80e5040a 0x2fc12c80ed09ce) (w 0x14e175859b069a 0x17e408783df0901 0x1df419b810b0d32 0x1d843a9834d017e)) (q (w 0xa22076c7430a5e 0x80c07281310fba 0x11ec20b82fb137e 0x166c02980ed08e6) (w 0xd341d983a1113e 0x1cac0b28743017e 0x144c26983990efa 0x1d4c3c5825909c2))))))) (q (q (q (q (q (q (w 0xbc5464053804e 0x1e4c40d821906f2 0xe43a180bf069a 0x1e8c1fb888b0eda) (w 0x8c4ba867d0cfe 0x14c170849507da 0x9c270825909a6 0x1d4c3c5877d0e56)) (q (w 0x14740a482188047 0xfdc0b885b10dba 0xf9c342867f0a62 0xcd42008374804f) (w 0x22436e87d280a7 0x4d402285b7097e 0x104a022c48f03fa 0xf9c3b083cd0702))) (q (q (w 0x1b742be408987be 0x192c19e823f039e 0x1a04013853107ee 0x265446e86850cfe) (w 0xbec02286990112 0x165c2cd82eb0bca 0x51c3be872b0bb6 0x123c08f80130eda)) (q (w 0x632013c7530f16 0x1d84093808f072e 0x61c022c3df07ce 0x166c01382570d66) (w 0x1db40ab877d0e56 0x1d4c3c5811f0026 0x7f419c8160804f 0x11d40448699011f)))) (q (q (q (w 0x26c2044c0130eda 0x3a634c834901d2 0x1d841e68381011e 0x11d417e808900a6) (w 0x10ea044c0130eda 0x168445a88d30282 0x123c0a3841503fa 0xe04176803b01d2)) (q (w 0xf6402280530ec2 0x22412482570d66 0x1df401382fd08ea 0x47c009876d012a) (w 0x1d4c3bb878b091e 0x28ca013c7890046 0x1161908a6b04fe 0x1acc46883d91019))) (q (q (w 0x1141238257041a 0x23542eb82bf0406 0x1db420a814700ce 0x17043cb86330026) (w 0x76c342867d0cfe 0xb8c26c83eb06a6 0x1ddc04a848f004e 0x1df43c4838f023e)) (q (w 0x41a009c7530f16 0x8ec468847f005e 0x1db42398415023a 0x1df41ab8039012a) (w 0x1eba013c4d309c2 0xfb40138743017e 0x1ec43ea84f1158e 0x76c3a9866d0ce6))))) (q (q (q (q (w 0x236433687b10eee 0x1e2c011801304b2 0x16429140138ea6 0xa2c0f882fa8047) (w 0x3e1ec800e804f 0xbd2017c12f0459 0xd0c1c5403987da 0x1160fc848f03b6)) (q (w 0x62029c4df07fd 0xeb43a0406781c6 0x76c01c838a8113 0x19d43d8864b158e) (w 0x189c16340398cda 0x6ac090408f85aa 0x12541f4850a812b 0x3b61b6877881d3))) (q (q (w 0x41e35a80050d51 0x1ae353806b0d21 0x862087c9c30e1d 0x110a08ec79f0746) (w 0x129c018c4410062 0x130c0c2828903d2 0x4c6002878c8243 0x5bc357413587fa)) (q (w 0x85425f888b0026 0x94009414584b2 0x130c2a28030804b 0x1d720a3c48f097e) (w 0x12ba0a4c46713fe 0x1d8a0abc013008e 0x6c429a41618782 0x5ac25c416584c6)))) (q (q (q (w 0x93c10a41678652 0xf4243416b8406 0x1344332855501d6 0x213419d858882e3) (w 0x60e33187cf03fa 0x3ac243817100bd 0x17e26886650aaa 0xca41f188b30961)) (q (w 0x1a20c2cab90b22 0x61e2888247050e 0x8140a680a302fd 0x3c401e80bd0a8e) (w 0x3f201ec0bf035e 0x222400c8073019e 0x3b40094073824a 0xf9c2d88070817b))) (q (q (w 0x1e8433285550b82 0x33e00984cd0cb2 0x45207ec0d90e9d 0x8140bb8415125a) (w 0x15cc02f80df00b2 0x14e429285d30ad2 0x3c40b8858f0b16 0x155401981ad13f2)) (q (w 0x196440b86650a62 0x4c26686630f9e 0x9e564802680b3 0xec007819b00e5) (w 0x63c0c185230d26 0x1438986650b82 0x2b405d80b10026 0x1ec440b815700b2)))))) (q (q (q (q (q (w 0x222403284cd0cb2 0x1438980250d52 0x3e00984510026 0x17e39b80bf00b1) (w 0x19616e81db00a5 0x55c02f838f07ce 0x1f3c32c87b1102e 0x1f2408780250cc6)) (q (w 0x4c00784cd0cb6 0x43c01e873680bf 0xb7420d805280e7 0x17c039838f07ce) (w 0x1554007810f004a 0x196c3e486650a62 0x1f3c32c87b10f42 0x4c05e84cd0cc6))) (q (q (w 0x1d5a007c01301fa 0xd4009805f800a 0x612007c00f00e7 0x95419a83330226) (w 0x7e4247866f0f8e 0x4c27685d308aa 0x14c40a6808a821f 0x4c22a84cd0cca)) (q (w 0x205c067810e8117 0x198432586590f62 0x199407e85c10d62 0x1c4a067c013099a) (w 0x4c067810f8192 0x1a2067c00f017a 0x954124819903a2 0x7e4337880f048e)))) (q (q (q (w 0xd4012810707b2 0x1334330864b01fa 0x33c087801308aa 0x3e05e8013001e) (w 0x2fc020803f11ad 0x9fc03c40358026 0xfe22a849d02c6 0x20c4e3816b028d)) (q (w 0x199429885c1016e 0x19643d8874f102e 0xaaa034c0130996 0x1e601889e90936) (w 0x406f81530986 0x149440b85550006 0x150c2b8858f0ba6 0x1d3c33285310066))) (q (q (w 0xe00984cb0cb2 0x104021802d0889 0x5dc26182050a46 0x163c29085670006) (w 0x19643a788170aaa 0x132c33285310066 0x132c33281ad0026 0x174c03c40038026)) (q (w 0xb62a185710b1e 0x13141f785d10c25 0x12ec26c8441063e 0x127413f850d0a22) (w 0x132c32c87b1102e 0x64c01640418026 0x205c33285310066 0x105400984cb0cb2))))) (q (q (q (q (w 0xb405688de805b 0x6401d85fd0e96 0x17141c084690152 0x3f403487370d52) (w 0x8a01dc01309c6 0x3ac078817101b6 0x148c06e80548047 0x9c01180bb0162)) (q (w 0xec002802500d6 0x132c33285550b82 0x8e00984e301fa 0x8c023827f051d) (w 0x1ec440b86650b82 0x8e00984cb0cb2 0x10400180350059 0x3f401180c1017e))) (q (q (w 0x199432c8555102e 0x2f400780130996 0xe05e801308a2 0x562011c10f0025) (w 0x271c1c184c300ae 0x14c42aa80b704ae 0x132c32c88170cca 0x59a013c01308aa)) (q (w 0x123c1c587c70606 0x148a016c45503f2 0x105455a8035029a 0x46c14740358282) (w 0x1740fb80e70302 0xcc2c785d9005a 0x16142aa85c10efe 0x3f4330864b0a62)))) (q (q (q (w 0x196440b87b1007e 0x4c22a84cb0cca 0x18bc03887368077 0x3dc01d80ad0162) (w 0x2d41e985550b82 0xfc33280fd004e 0x132c32c88170f62 0x4c271802308aa)) (q (w 0xc1c0fc8062804f 0x9dc51b814d0b3a 0x161401180270282 0x196c3cb86650a62) (w 0x9e00984550996 0x163c2ec80350059 0x2fc273877f1422 0x192c01f80fd004e))) (q (q (w 0x14c43cb88170f62 0x196c32c86610aaa 0x11540a784cb0cca 0x2f400780230006) (w 0x192001c0730026 0x1ec43c0872f004a 0x198c3e7875507ce 0x2f400184cd0cb2)) (q (w 0x55c02c400f8026 0xc3c0872f007a 0x205c33285310aaa 0x198c007806f017e) (w 0x19643d8865b0f92 0x8e00980bd099a 0x5041d380a3033d 0x5c42e4809b0a46))))))))) (q (q (q (q (q (q (q (w 0x6bc49384ed0116 0x3c05f802308aa 0x196c2e085550f92 0x4c05e84cd0cca) (w 0x3e00187810e5e 0xe040bc80f902e5 0x1ad4011c1270a26 0x1d8c3c0872f004a)) (q (w 0x3e001800f0e8a 0xc00783570649 0xada001c0030f1a 0x1e4440c810902aa) (w 0x192c32c87b111c2 0x26f2007c4cd0cc2 0x1c4c0104027822e 0x1dc2010c013069e))) (q (q (w 0x4e4238802708e6 0x1994298892b1582 0x1d1c266865b0f46 0x72401081990026) (w 0x246c1a7871d014a 0x170400182590a5e 0x196c3d186650a62 0x542010c013099a)) (q (w 0x1e841fc863b0292 0x4c26686590f62 0x19942988164805b 0xaa01ac65b0f46) (w 0x133432d87a3069e 0xa6c328402b8026 0x80c26b802b0532 0x1c7405281c90332)))) (q (q (q (w 0xb412c891b069e 0x170429887a30042 0x1334332865b0cb2 0x29f2010c0030026) (w 0x2b41b982cf0542 0x18bc3b884730f2e 0x2b41c086b7079e 0xde406e82c08057)) (q (w 0xb941f583530c92 0x2fc061811c805b 0x174c2ee802d077a 0x284424816f08f2) (w 0x44413c8919153e 0x14c42e0825909a6 0x19643d887a10cca 0x133432d87a3069e))) (q (q (w 0x4dc35b403b8026 0x4e40138766807b 0x42c10c847108e6 0x196c298803d015a) (w 0x1d1c12c84cd0cca 0x512013c0130182 0x14c40138103016e 0x133432d87a30cca)) (q (w 0x9e01d875b0026 0x205c01dc8ff00f5 0x196c3d1834f0cb2 0x196a01ec01308a2) (w 0x48410a402b8056 0x9640858033006a 0x205c33285310b82 0x196c3d1834f0cb2))))) (q (q (q (q (w 0xaa019c01308a2 0x1d1c0198765016e 0x9c228846b007a 0xc0108013099a) (w 0x2b409b82f2804f 0x1d2401380bf0e6e 0x1aa2015c0270042 0x44408e40238046)) (q (w 0x206c3d882190846 0x1d3c2e085310216 0x199432d8659006a 0x4c12c84cd0186) (w 0x13840118736806b 0x1d3c0124023806a 0xac01387130046 0x9c01087490006))) (q (q (w 0x114401984ca8043 0x4c01580030ef6 0x96433740218042 0xe01080030026) (w 0x4e1f6899d1279 0x2622010c1390c99 0x33414589f9025e 0x21c0af8247015a)) (q (w 0x134433285c10246 0x112011c00306c6 0x123c0d984b70266 0x208c3c681f90716) (w 0x205c3d8864b0046 0x196433085c10f42 0x3b41b184d10cca 0x8e39784190eaa)))) (q (q (q (w 0xc27f836900fd 0x9e2f585f4804b 0x23415881170865 0x26244fc402b8006) (w 0x25419440338d4a 0x1ac4337838b066a 0x17040fc8ab913a6 0x192c32c87b10cca)) (q (w 0x3b424784d10cc2 0xd6015845d0832 0x124c0be80210965 0x17a010c199039a) (w 0x17f201ac023006a 0x1401a8749086e 0x8e001800b0046 0x1abc3ad80d1026d))) (q (q (w 0xee441f40358006 0xc062403d88f2 0xc06881f4807f 0x225c00f84868083) (w 0x133433285c10246 0x644236401f8006 0x1d345428ac7032a 0x8c02087490e26)) (q (w 0x1f3c32c87b10e9e 0x134401587570cc6 0x8c4e886a88083 0xac26886650b82) (w 0x5a40cc40418082 0x93414b871f0c76 0x7e4411814b051e 0x1e8433285c106c2)))))) (q (q (q (q (q (w 0x132c330864b0cb2 0xac02080230346 0xec01a40438006 0xd60818659102e) (w 0x1fc09c825302f9 0x208c1478247049a 0x10c1b0803503f2 0x16142e0802b0346)) (q (w 0x132c330864b0cca 0xc06880230082 0x1ec1588020806b 0xa3c35186af049a) (w 0xd840fc89d11046 0x16142e0802b0346 0x132c330864b0cca 0x117402080350046))) (q (q (w 0x2e001800b0056 0x1da010c00300e9 0xc03f40238006 0xd600180908057) (w 0x32a01dc00301a1 0xc06a40418006 0x11600180d28087 0x6a2023c00301f5)) (q (w 0xc0f540558006 0x17600181be80b3 0x70202fc0030371 0xc2c340638006) (w 0x1a6001812c80cb 0x87a035c003038d 0xc177406f8006 0x1ce001822080e3)))) (q (q (q (w 0x88a03ac0030155 0xc11440778006 0x1fe00181d280f3 0x31a041c003045d) (w 0xc07f408b8006 0x2460018122811b 0x57a043c003010d 0xc036409b8006)) (q (w 0xe001814a80db 0x1132050c11f0649 0x76c04f8685002a 0x13ac23c82f514be) (w 0xe442382fb0932 0x7e440f827f04fa 0x27e1a684d303aa 0x22a2051c1f9103d))) (q (q (w 0x13ac23c8a5f067a 0x211c17d84990bb2 0x28c13f827d0072 0xca01cc1d5013e) (w 0x18c095874308a2 0x26c0568087048e 0xce005873d0122 0x1d0c3a3845102b9)) (q (w 0x1cf439b870f0e7e 0xce00580330e8a 0x27e4352812b1311 0xc943a6845100c6) (w 0x91c005838f0142 0x24404d80ad010e 0x6244c1409f8066 0x2b404382470316))))) (q (q (q (q (w 0xcc04f80910136 0x1d8407a878a8143 0x26c05680a10ea6 0x9b2050c0330122) (w 0x123c45e86930616 0xff4289863108a2 0x91c00580c10096 0x27c2708033010e)) (q (w 0xa140ad404b8142 0xe7c039805d0116 0x24404d800b020a 0x12c3a98033010e) (w 0x262019c04b0f16 0x2ae43e3838b012a 0x1ec432588230d62 0x199432c86610b82))) (q (q (w 0xcc22981f90832 0x25c3c5404b891e 0x2c3a380330ef6 0xbd4493817a80e7) (w 0x1f2401b85c908f2 0x9fc17d82330aaa 0x196c0258195049a 0x1954471848f0cca)) (q (w 0x1d4c3ab8453099a 0x1cdc3a787130e9a 0xcc0fc800b0832 0x114c03d804a806f) (w 0x1d1c22984d10066 0x1cfc387873d0e86 0x2e01b80330016 0x134c01c8197071d)))) (q (q (q (w 0xe3c1a681f9091e 0x1ddc229877d0e56 0xcc01b800b0126 0x62005c03700e6) (w 0x62019c08300e2 0x8201bc041008a 0x1060228039811a 0x4ac09780630065)) (q (w 0x24403681cb045a 0x2b3c2d5800e8067 0x9fc044400f88e6 0xa34423894901d2) (w 0xcc3aa84d3001e 0x1a4048804101c2 0x19642e087a30f62 0x115c26586650cb6))) (q (q (w 0x1c4c3a9874b0e92 0x3e005874f0e6e 0x12e03c80590031 0x12c0e580e1005d) (w 0xbe048806d00b2 0x1aa4017804d0649 0x1e8c3e780690172 0x196c33185550f92)) (q (w 0x1d3c3a484cd0cca 0x3c1ab87530e96 0x23401a400f8016 0xbe0418019008a) (w 0xd6048812b1415 0x116048812f13c1 0xe3c02983450bb5 0xddc3e8404b94c6))))))) (q (q (q (q (q (q (w 0x1361f381ed04b6 0x14e13f827d0b15 0x12a02cc4db12c5 0x1ec42a787cf1032) (w 0x16dc2dd85bf0906 0x20402c858b0d62 0x134029804d07ce 0x1df439583e7015e)) (q (w 0x14e02f813a809b 0x1dba02cc4cd0f11 0x18e005876d01ee 0x1e24036c06101d9) (w 0x71401340718122 0xffc2cd839900fe 0xcd42db861911ee 0x6d4225835b0376))) (q (q (w 0x1acc3bb809107ce 0x1403b872b0efa 0x18c28a83e700e2 0x76c0164027801e) (w 0xb7428d804b0b9e 0x1f3c25089530b62 0x15542c287a10f62 0x16433286590cc6)) (q (w 0x7e431580630e5e 0xb600583e711ea 0x1403b804d0d65 0x3c28a8027005a) (w 0xb6048806c804f 0xb433788cb030d 0x1f3c32583ff0732 0x196433186610f62)))) (q (q (q (w 0x1d0c19286bd08ae 0xf9c1c78063004e 0xc4c15a4027801e 0x1e8c3d887cf1232) (w 0x196c32c866314f6 0x1d9a016c6bd08ae 0xf9c3b6806f00c2 0x26a4016404b8016)) (q (w 0x11cc26984e107ce 0x16043bb402d8016 0x1acc01d8023048e 0x12c01689fb0122) (w 0x9c269800f07ce 0x1da4001876c8097 0x22a2026c00b0e36 0x10843f284950666))) (q (q (w 0x7e43d4810d08fa 0xb4447872b0efa 0x12c47a804d08e6 0x9c269800f07ce) (w 0x279c3a1404b8016 0x27b425189e6809b 0xf9c3b6873b000e 0xb402640598016)) (q (w 0x9c025805908e6 0x1d82013c00f07ce 0xb6013800f02c2 0xe943f280850eb5) (w 0x97c13c81110772 0x2b1401a806b0d56 0x1d7438b80910082 0x1e8c10386590f62))))) (q (q (q (q (w 0x25243ac84d30cb6 0xb426686650b82 0x12e005800f004e 0x254c2eb83530dc1) (w 0x1e5c29180650286 0xd5404e89f8809b 0x1054042804d01b6 0x6842c286590e2e)) (q (w 0x162c2c785550942 0x196c3d182070d62 0x25243ae875909a6 0x9c26686650b82) (w 0xb02026c00b001e 0x36c1aa8a3b02da 0x128430840598942 0x654210813902fa))) (q (q (w 0x12c01581f9009a 0x24640eb803b048e 0x1e8c3d8864b0d56 0x198400e85550b0a) (w 0x1324332865b0cb2 0x1d7438b800f08ae 0x1d64016847309a6 0x9c3b0800b004e)) (q (w 0x1ce41618760803b 0x9c3ac800f003a 0xec09b400f8016 0x22240338034803b) (w 0x1bc013c04100d6 0xdc511402d8016 0x10409e80328097 0x8c01d86b28067)))) (q (q (q (w 0x1d2026c24704be 0xdc00c805f0202 0x8a00cc041005e 0x4f2011c0450116) (w 0x22c02e80350072 0x121a011c0450046 0x16428e803f00b6 0x16442c586110baa)) (q (w 0x128432c87a10b0a 0xbe26586650aaa 0xd600580530041 0x249a01cc7ad01dd) (w 0x5429182a710e6 0xfe1a680dd01b6 0xe451e80570029 0xa342d581b6802b))) (q (q (w 0x1ec43d188e1108e 0x11cc26985b70b72 0x78c55c80308073 0x1e5c24784150166) (w 0x19643d888170cb6 0xc626586610c96 0x132c33285c10e9a 0x1d3c3a5875308ae)) (q (w 0x174c26240538016 0x1f1c0f1831905f6 0x1d3c24784150232 0x196440b865b0f2e) (w 0x170414786610c96 0x1d4c22c84cb0cca 0x2c02981f90e96 0x15940ba40538e9a)))))) (q (q (q (q (q (w 0xc407981db1572 0x170440b87b10166 0x32426586650cb2 0x123c031845701b2) (w 0x392018c0ed00a6 0x225c01e88d9074a 0x1ab44a4801304be 0x17043d187a10f62)) (q (w 0x199432d8659005a 0x1c6c3b4873b099a 0x2c01880530182 0x4014807c8027) (w 0x12e419e82a905ee 0x17a429e8791050e 0xd9c2c782390b96 0xfe436189031266))) (q (q (w 0x974126800f0182 0xc423984d303ae 0x152000c45700a6 0x1ec432580010272) (w 0x29ec12385410f2e 0x199432d86590cc2 0x90c4d784cb014e 0x244009847308ae)) (q (w 0xba000c03109a6 0x1ac448a836100f6 0x1e5c325825f049a 0x19840ca86550b82) (w 0x285c0fc86650cb6 0x14c060800108ba 0x6005803109c2 0xca009c01d0d65)))) (q (q (q (w 0xe3c3a187890122 0x23a014c0530002 0x18340c68011055a 0x3c1c083cd03e6) (w 0x15543ec40118016 0xcc44e9864f11be 0xb6247800f0702 0x12c20584890c4d)) (q (w 0xf34014813f0702 0xe3c3a1800f0f12 0xbe00580530002 0xbc1a480d70059) (w 0x1e2401488f50eee 0x41c78743001e 0x92016c00b00a6 0xe0446f80470086))) (q (q (w 0x2b42264025801e 0x6f41c5802b0c9e 0x7e423884f5061e 0x1a6431380250016) (w 0xe040168129080e 0x4fc3bb80110096 0x14c1c787430052 0x2c00780010f12)) (q (w 0x1a64226864e8023 0x123c198834913a6 0xd405688f50eee 0x1d0c025800d0022) (w 0x43c48053071e 0x960058029001e 0x164c1168049009d 0x9401781290d32))))) (q (q (q (q (w 0x38c0088035015a 0x341c08029027e 0x14c1c787430096 0x2c00780010f12) (w 0x11413d83ca801b 0x9c09e80190eee 0x1384000876d009a 0x2c0488041001a)) (q (w 0x19f40f480508023 0x2a141e58a87034e 0xe7c011827b0396 0x1df40ee844b002e) (w 0x3423984d30e56 0x1d0c1a680910eda 0x2c02980010022 0x2462008c0010eee))) (q (q (w 0x1db412f89d10f7e 0x2c008800d0002 0x3e00780010026 0x1cac3be8039051d) (w 0x3c3a1800d0eda 0x2c00881f90002 0x6c11c819c8027 0xbec20f803f002a)) (q (w 0x1df423e801304fe 0x3423984d30e56 0x1d0c1a680110eda 0x2c0008053001e) (w 0x1e32006c7570003 0x1600680050002 0xdc35b812f003d 0x2401080ad0076)))) (q (q (q (w 0x41ab80910386 0x1d5a002c0050016 0x1d1c0e18007800e 0x1e2c0058001000a) (w 0x2c47a80058002 0x1e1400181308013 0x1400080690e66 0x43b2878b0016)) (q (w 0x409a800c8007 0x34000878a801b 0x97c00e86b6801b 0x7e4004878b0caa) (w 0x3400180050002 0x1a001c0010e8e 0x143b8878b08b6 0x580010006))) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  intro h12 h16 h28 h32 h44 h56 h58 h59 h64 h79 h91 h100 h120 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2744256 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1220,(R (R Z2459 u16 16) u64 64),Z3724⟩,⟨(R u79 Z334 79),(R (R Z1579 u15 15) u27 27),Z2771,Z3884⟩,⟨(R u79 Z656 79),(R u37 Z1907 37),(R Z3210 u122 122),Z4042⟩,⟨(R Z1014 u28 28),(R u100 Z2260 100),Z3512,Z4158⟩⟩,⟨⟨(R u1 Z36 1),Z1331,Z2557,Z3762⟩,⟨(R u1 Z420 1),Z1712,(R (R (R Z2853 u115 115) u120 120) u127 127),Z3944⟩,⟨(R u79 Z773 79),(R u37 Z1970 37),Z3323,(R Z4090 u115 115)⟩,⟨(R u85 Z1069 85),Z2335,Z3564,(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1464 21),(R Z2615 u59 59),Z3820⟩,⟨Z478,(R Z1787 u36 36),(R u57 Z2926 57),Z3996⟩,⟨Z898,(R u100 Z2044 100),Z3399,Z4119⟩,⟨(R u85 Z1112 85),Z2354,Z3619,(R u85 Z1112 85)⟩⟩,⟨⟨Z173,Z1517,(R (R (R Z2695 u115 115) u120 120) u124 124),Z3862⟩,⟨(R u91 (R u79 Z550 79) 91),(R u37 Z1873 37),Z3158,Z4021⟩,⟨Z936,(R Z2142 u58 58),Z3454,(R Z4138 u124 124)⟩,⟨Z1182,Z2383,Z3670,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R Z1256 u27 27),Z2482,Z3746⟩,⟨(R Z374 u16 16),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2802 u120 120),Z3900⟩,⟨Z690,(R u37 Z1913 37),Z3231,(R Z4047 u124 124)⟩,⟨Z1038,(R u37 Z2281 37),Z3519,(R Z4165 u124 124)⟩⟩,⟨⟨(R u1 Z42 1),(R (R Z1339 u89 89) u122 122),(R Z2565 u58 58),Z3776⟩,⟨(R u65 Z437 65),(R Z1734 u36 36),(R u56 Z2866 56),(R Z3951 u107 107)⟩,⟨(R u79 Z812 79),Z1983,Z3328,Z4094⟩,⟨(R u21 Z1077 21),Z2341,Z3570,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1501 32),Z2647,Z3828⟩,⟨Z492,(R u100 Z1852 100),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4002⟩,⟨Z903,(R u100 Z2055 100),Z3428,(R Z4124 u107 107)⟩,⟨(R u21 Z1131 21),Z2361,Z3639,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z183 100),Z1525,(R u37 (R u21 Z2719 21) 37),Z3868⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u37 Z1885 37),Z3178,Z4026⟩,⟨(R Z960 u27 27),Z2161,Z3491,Z4142⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2390,Z3696,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1305,Z2486,Z3752⟩,⟨Z401,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u56 Z2812 56),Z3907⟩,⟨(R Z697 u16 16),(R u101 Z1939 101),(R (R Z3236 u59 59) u64 64),Z4082⟩,⟨(R u21 Z1046 21),(R u37 Z2290 37),Z3525,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R Z2589 u113 113) u122 122),Z3786⟩,⟨(R u12 Z462 12),(R u100 Z1752 100),(R (R u56 Z2880 56) u64 64),Z3956⟩,⟨(R u21 (R u1 Z847 1) 21),Z2011,Z3339,Z4100⟩,⟨(R u21 Z1083 21),Z2345,Z3610,(R u21 Z1083 21)⟩⟩,⟨⟨Z139,Z1507,(R u56 Z2652 56),Z3833⟩,⟨Z504,(R u100 Z1863 100),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4008⟩,⟨Z920,(R u57 Z2074 57),Z3436,(R Z4128 u107 107)⟩,⟨(R u21 Z1144 21),Z2369,Z3645,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1543,Z2753,Z3875⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u101 Z1892 101),(R Z3183 u58 58),(R Z4031 u124 124)⟩,⟨(R u91 Z970 91),(R (R Z2168 u105 105) u122 122),Z3500,(R Z4147 u127 127)⟩,⟨(R u32 Z1196 32),(R Z2406 u15 15),Z3712,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1314 u28 28) u58 58),Z2541,Z3758⟩,⟨Z406,(R u37 (R u1 Z1677 1) 37),(R u56 Z2816 56),(R Z3915 u124 124)⟩,⟨Z721,(R u37 Z1959 37),Z3318,Z4086⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2329,Z3559,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z87,(R u21 Z1456 21),Z2600,Z3792⟩,⟨(R u12 Z472 12),Z1765,(R (R u56 Z2885 56) u64 64),Z3982⟩,⟨Z883,(R u56 Z2027 56),Z3357,Z4115⟩,⟨(R u85 Z1107 85),Z2349,Z3615,(R u85 Z1107 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u32 Z1513 32),(R u56 Z2660 56),Z3858⟩,⟨Z512,(R u100 Z1867 100),(R u57 Z3117 57),(R Z4015 u127 127)⟩,⟨Z927,Z2135,Z3445,Z4133⟩,⟨(R u85 Z1157 85),Z2374,Z3663,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1550 u96 96),(R u56 Z2767 56),Z3880⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1901 101),(R (R Z3205 u122 122) u125 125),Z4037⟩,⟨Z1001,(R (R Z2191 u44 44) u59 59),Z3506,(R Z4152 u115 115)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2435,Z3718,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1242 57),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3733⟩,⟨(R u79 Z335 79),(R u91 (R u79 Z1591 79) 91),Z2778,Z3885⟩,⟨Z671,(R u37 Z1908 37),Z3225,(R Z4043 u115 115)⟩,⟨(R Z1015 u28 28),(R (R (R Z2272 u76 76) u107 107) u124 124),Z3514,Z4159⟩⟩,⟨⟨(R u1 Z37 1),(R (R Z1336 u89 89) u122 122),Z2560,Z3763⟩,⟨(R u1 Z421 1),Z1729,(R u56 Z2860 56),Z3947⟩,⟨(R u79 Z775 79),(R u37 Z1971 37),Z3325,Z4091⟩,⟨(R u85 Z1073 85),Z2336,Z3566,(R u85 Z1073 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1481 85),(R Z2616 u59 59),Z3823⟩,⟨Z479,(R Z1788 u36 36),(R u57 Z2927 57),(R Z3997 u107 107)⟩,⟨Z899,Z2046,Z3410,(R Z4121 u124 124)⟩,⟨Z1128,Z2356,Z3620,Z1128⟩⟩,⟨⟨(R u100 Z174 100),Z1518,Z2700,Z3863⟩,⟨(R u91 (R u79 Z555 79) 91),(R u37 Z1875 37),Z3166,Z4023⟩,⟨Z943,(R (R Z2143 u44 44) u58 58),Z3456,Z4139⟩,⟨(R u32 Z1187 32),Z2385,Z3680,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1288,Z2483,Z3747⟩,⟨(R Z378 u16 16),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2803 u120 120),Z3901⟩,⟨Z691,(R u101 Z1933 101),(R (R Z3232 u59 59) u64 64),Z4048⟩,⟨Z1039,(R u37 Z2284 37),Z3521,(R (R Z4166 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1340 u122 122),(R Z2567 u58 58),Z3778⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1735 u36 36),(R u56 Z2869 56),Z3952⟩,⟨Z818,(R u101 Z1995 101),Z3331,(R Z4097 u124 124)⟩,⟨(R u21 Z1078 21),Z2342,Z3602,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1503 32),(R u56 Z2648 56),Z3829⟩,⟨Z495,(R u100 Z1854 100),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R Z4003 u115 115)⟩,⟨Z904,(R Z2061 u120 120),Z3432,(R Z4125 u107 107)⟩,⟨(R u21 Z1133 21),Z2366,Z3641,(R u21 Z1133 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1532,(R u37 (R u21 Z2720 21) 37),Z3872⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),(R (R Z3179 u58 58) u64 64),(R Z4027 u115 115)⟩,⟨(R Z962 u27 27),(R (R Z2164 u105 105) u122 122),Z3493,Z4143⟩,⟨(R u56 Z1192 56),Z2394,Z3707,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1310 u28 28) u58 58),Z2487,Z3753⟩,⟨Z402,Z1659,(R u56 Z2813 56),(R Z3908 u107 107)⟩,⟨Z709,(R u101 Z1941 101),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R Z4083 u107 107)⟩,⟨(R u21 Z1048 21),Z2299,Z3543,(R u21 Z1048 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1449 21),(R (R Z2591 u113 113) u122 122),Z3787⟩,⟨(R u12 Z463 12),(R u100 Z1753 100),(R (R u56 Z2881 56) u64 64),(R Z3958 u124 124)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u56 Z2019 56),Z3341,(R Z4101 u127 127)⟩,⟨(R u21 Z1085 21),Z2346,Z3612,(R u21 Z1085 21)⟩⟩,⟨⟨Z141,Z1510,(R u56 Z2654 56),Z3835⟩,⟨Z505,(R u100 Z1864 100),(R u57 Z3106 57),(R Z4011 u124 124)⟩,⟨Z923,(R u57 Z2076 57),Z3437,(R (R Z4130 u107 107) u124 124)⟩,⟨(R u21 Z1145 21),Z2371,Z3649,(R u21 Z1145 21)⟩⟩,⟨⟨Z284,Z1544,(R u56 Z2764 56),Z3876⟩,⟨Z618,(R u101 Z1894 101),(R (R Z3184 u58 58) u64 64),Z4032⟩,⟨Z989,(R Z2169 u122 122),Z3501,(R Z4148 u115 115)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u79 Z2412 79),Z3713,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1325,Z2547,Z3759⟩,⟨(R u1 Z408 1),(R u37 (R u1 Z1678 1) 37),Z2823,(R Z3917 u127 127)⟩,⟨Z723,(R u37 Z1960 37),Z3319,Z4087⟩,⟨(R u85 Z1060 85),Z2330,Z3560,(R u85 Z1060 85)⟩⟩,⟨⟨Z88,(R u21 Z1458 21),Z2606,Z3810⟩,⟨(R u12 Z473 12),Z1782,(R u57 Z2923 57),Z3984⟩,⟨Z894,(R u56 Z2031 56),Z3380,Z4116⟩,⟨(R u85 Z1108 85),Z2350,Z3616,(R u85 Z1108 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u32 Z1514 32),Z2662,Z3859⟩,⟨(R u12 Z516 12),(R u100 Z1868 100),(R u57 Z3118 57),(R Z4016 u127 127)⟩,⟨Z929,(R (R Z2138 u44 44) u58 58),Z3447,(R Z4134 u115 115)⟩,⟨(R u85 Z1159 85),Z2375,Z3665,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1553,(R u56 Z2768 56),Z3881⟩,⟨(R u79 Z645 79),(R u101 (R Z1904 u69 69) 101),(R (R Z3206 u122 122) u125 125),Z4039⟩,⟨(R Z1010 u28 28),(R (R Z2193 u44 44) u59 59),Z3508,(R (R Z4153 u115 115) u127 127)⟩,⟨(R u56 Z1201 56),Z2437,Z3719,(R u56 Z1201 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1245 57),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3735⟩,⟨(R u79 Z343 79),(R u91 (R u79 Z1596 79) 91),Z2796,Z3886⟩,⟨Z688,(R u37 Z1910 37),Z3226,Z4044⟩,⟨Z1036,Z2276,Z3515,(R Z4160 u127 127)⟩⟩,⟨⟨(R u1 Z38 1),(R (R Z1337 u89 89) u122 122),(R Z2562 u58 58),Z3764⟩,⟨Z429,Z1730,(R u56 Z2862 56),Z3948⟩,⟨(R u79 Z805 79),(R u37 Z1972 37),Z3326,Z4092⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2339,Z3568,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1496 u89 89) u125 125),(R Z2618 u59 59),Z3826⟩,⟨Z484,(R u100 Z1798 100),(R u57 Z2928 57),(R Z3998 u107 107)⟩,⟨Z900,(R u100 Z2048 100),Z3417,Z4122⟩,⟨Z1129,Z2358,Z3632,Z1129⟩⟩,⟨⟨(R u100 Z177 100),Z1519,(R u37 (R u21 Z2710 21) 37),Z3864⟩,⟨(R u12 Z567 12),(R u37 Z1879 37),Z3167,(R Z4024 u107 107)⟩,⟨Z946,Z2156,Z3458,(R Z4140 u127 127)⟩,⟨(R u56 Z1189 56),Z2387,Z3690,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1293,Z2484,Z3749⟩,⟨(R Z379 u16 16),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2806,Z3904⟩,⟨(R Z692 u16 16),(R u101 Z1934 101),(R (R Z3233 u59 59) u64 64),(R Z4049 u127 127)⟩,⟨Z1041,(R u37 Z2285 37),Z3522,(R Z4167 u127 127)⟩⟩,⟨⟨(R u1 Z44 1),(R u91 (R Z1388 u89 89) 91),Z2580,Z3780⟩,⟨Z459,(R u100 Z1749 100),(R u56 Z2875 56),Z3953⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1997 101),Z3333,(R Z4098 u124 124)⟩,⟨(R u21 Z1080 21),Z2343,Z3603,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1504 32),Z2649,Z3830⟩,⟨Z502,(R u100 Z1858 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4004 u115 115)⟩,⟨Z906,(R u57 Z2067 57),Z3433,(R (R Z4126 u107 107) u115 115)⟩,⟨(R u21 Z1140 21),Z2367,Z3642,(R u21 Z1140 21)⟩⟩,⟨⟨Z262,Z1533,(R u101 (R u85 Z2736 85) 101),Z3873⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u101 Z1890 101),(R (R Z3180 u58 58) u64 64),Z4028⟩,⟨(R u91 Z967 91),(R (R Z2166 u105 105) u122 122),Z3495,(R Z4145 u124 124)⟩,⟨(R u32 Z1193 32),Z2399,Z3708,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1311 u28 28) u58 58),(R u57 Z2490 57),Z3756⟩,⟨Z404,(R u37 (R u1 Z1666 1) 37),(R u56 Z2814 56),Z3909⟩,⟨Z718,Z1957,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R Z4084 u107 107)⟩,⟨(R u21 Z1052 21),(R u101 Z2317 101),Z3555,(R u21 Z1052 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1452 21),(R (R Z2592 u113 113) u122 122),Z3789⟩,⟨(R u12 Z470 12),(R u100 Z1754 100),(R (R u56 Z2883 56) u64 64),Z3959⟩,⟨(R u85 (R u65 Z862 65) 85),(R u56 Z2025 56),Z3351,(R Z4102 u127 127)⟩,⟨(R u85 Z1103 85),Z2347,Z3613,(R u85 Z1103 85)⟩⟩,⟨⟨(R u12 Z146 12),(R u32 Z1511 32),Z2656,Z3837⟩,⟨(R Z506 u76 76),(R u100 Z1865 100),(R u57 Z3111 57),(R Z4012 u124 124)⟩,⟨Z924,(R u57 Z2080 57),Z3439,(R Z4131 u107 107)⟩,⟨Z1154,Z2372,Z3651,Z1154⟩⟩,⟨⟨Z287,Z1545,(R u56 Z2765 56),Z3877⟩,⟨(R (R Z639 u5 5) u15 15),(R u101 Z1896 101),Z3199,(R Z4033 u127 127)⟩,⟨Z990,Z2181,Z3503,(R Z4149 u115 115)⟩,⟨(R u56 Z1198 56),(R u79 Z2417 79),Z3715,(R u56 Z1198 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1326,Z2548,Z3760⟩,⟨(R u1 Z414 1),(R u101 (R u65 Z1692 65) 101),Z2824,Z3942⟩,⟨(R u79 Z771 79),(R u37 Z1961 37),Z3321,Z4088⟩,⟨(R u85 Z1061 85),Z2332,Z3561,(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1461 21),Z2610,Z3816⟩,⟨(R u12 Z474 12),Z1783,(R u57 Z2924 57),Z3989⟩,⟨Z896,(R Z2033 u36 36),Z3388,(R Z4117 u115 115)⟩,⟨(R u85 Z1109 85),Z2351,Z3617,(R u85 Z1109 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u32 Z1515 32),(R u56 Z2665 56),Z3860⟩,⟨(R u12 Z521 12),(R u100 Z1869 100),(R u57 Z3124 57),Z4017⟩,⟨Z930,(R (R Z2140 u44 44) u58 58),Z3449,Z4135⟩,⟨(R u85 Z1167 85),Z2379,Z3666,(R u85 Z1167 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u32 Z1557 32),(R u56 Z2769 56),Z3882⟩,⟨(R u79 Z647 79),Z1905,(R (R Z3207 u122 122) u125 125),(R Z4040 u107 107)⟩,⟨(R Z1011 u28 28),(R (R Z2194 u44 44) u59 59),Z3509,(R Z4156 u124 124)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2456 u44 44) u64 64),Z3721,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z1254 57),Z2481,Z3742⟩,⟨(R u79 Z346 79),(R u32 Z1608 32),Z2797,Z3899⟩,⟨Z689,(R u37 Z1911 37),Z3227,Z4045⟩,⟨Z1037,(R u37 Z2278 37),Z3517,(R Z4161 u127 127)⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1338 u89 89) u122 122),(R Z2563 u58 58),Z3769⟩,⟨(R u65 Z434 65),Z1732,(R u56 Z2863 56),Z3950⟩,⟨(R u79 Z807 79),(R u37 Z1974 37),Z3327,Z4093⟩,⟨Z1076,Z2340,Z3569,Z1076⟩⟩,⟨⟨(R u1 Z104 1),Z1500,(R Z2619 u59 59),Z3827⟩,⟨Z491,(R (R Z1817 u107 107) u115 115),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4000⟩,⟨Z901,(R u100 Z2050 100),Z3427,(R Z4123 u127 127)⟩,⟨(R u21 Z1130 21),Z2359,Z3635,(R u21 Z1130 21)⟩⟩,⟨⟨(R u100 Z180 100),Z1520,(R u37 (R u21 Z2716 21) 37),Z3866⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u37 Z1880 37),Z3168,Z4025⟩,⟨(R Z957 u27 27),Z2158,Z3488,(R Z4141 u115 115)⟩,⟨(R u32 Z1190 32),Z2388,Z3694,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1296,Z2485,Z3750⟩,⟨Z400,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u56 Z2811 56),Z3905⟩,⟨(R Z694 u16 16),(R u101 Z1937 101),(R (R Z3234 u59 59) u64 64),Z4081⟩,⟨(R u21 Z1044 21),(R u37 Z2287 37),Z3524,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u91 Z1422 91),(R (R Z2588 u113 113) u122 122),Z3784⟩,⟨(R u12 Z460 12),(R u100 Z1750 100),(R u56 Z2878 56),(R Z3954 u115 115)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2009,Z3337,Z4099⟩,⟨(R u21 Z1081 21),Z2344,Z3608,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1506,Z2651,Z3832⟩,⟨Z503,(R u100 Z1861 100),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4007⟩,⟨Z908,(R u57 Z2070 57),Z3434,(R Z4127 u107 107)⟩,⟨(R u21 Z1142 21),Z2368,Z3644,(R u21 Z1142 21)⟩⟩,⟨⟨Z265,Z1536,(R u101 (R u85 Z2742 85) 101),Z3874⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u101 Z1891 101),(R (R Z3181 u58 58) u64 64),Z4029⟩,⟨Z968,(R (R Z2167 u105 105) u122 122),Z3496,Z4146⟩,⟨(R u56 Z1195 56),(R Z2404 u15 15),Z3710,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1312 u28 28) u58 58),Z2511,Z3757⟩,⟨Z405,(R u37 (R u1 Z1672 1) 37),(R u56 Z2815 56),Z3910⟩,⟨Z720,Z1958,Z3317,Z4085⟩,⟨(R u21 Z1057 21),(R (R Z2325 u105 105) u125 125),Z3557,(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1455 21),(R Z2593 u122 122),Z3791⟩,⟨(R u12 Z471 12),Z1758,(R (R u56 Z2884 56) u64 64),(R Z3960 u127 127)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2026,Z3352,(R Z4114 u107 107)⟩,⟨(R u85 Z1106 85),Z2348,Z3614,(R u85 Z1106 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u32 Z1512 32),(R u56 Z2658 56),Z3854⟩,⟨(R Z507 u76 76),(R u100 Z1866 100),(R u57 Z3112 57),Z4014⟩,⟨Z925,Z2117,Z3443,(R (R Z4132 u107 107) u127 127)⟩,⟨(R u85 Z1156 85),Z2373,Z3661,(R u85 Z1156 85)⟩⟩,⟨⟨Z288,Z1546,(R u56 Z2766 56),Z3879⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 Z1898 101),Z3204,Z4036⟩,⟨Z992,Z2188,Z3505,(R (R Z4151 u115 115) u124 124)⟩,⟨(R u32 Z1199 32),(R (R Z2429 u107 107) u127 127),Z3716,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨Z35,Z1328,Z2551,Z3761⟩,⟨(R u1 Z417 1),(R u101 (R u65 Z1698 65) 101),Z2832,Z3943⟩,⟨(R u79 Z772 79),(R u37 Z1969 37),Z3322,(R Z4089 u115 115)⟩,⟨(R u85 Z1068 85),Z2333,Z3563,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1462 21),Z2613,Z3817⟩,⟨(R u12 Z475 12),Z1785,(R u57 Z2925 57),Z3991⟩,⟨Z897,(R u100 Z2042 100),Z3395,Z4118⟩,⟨(R u85 Z1111 85),Z2353,Z3618,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u32 Z1516 32),(R u100 Z2689 100),Z3861⟩,⟨(R (R Z538 u15 15) u27 27),(R u100 Z1870 100),Z3129,Z4020⟩,⟨Z932,(R (R Z2141 u44 44) u58 58),Z3452,Z4136⟩,⟨Z1180,Z2382,Z3668,Z1180⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1562 32),Z2770,Z3883⟩,⟨(R u79 Z648 79),(R u37 Z1906 37),(R (R Z3209 u122 122) u125 125),Z4041⟩,⟨(R Z1013 u28 28),(R (R Z2195 u44 44) u59 59),Z3510,(R Z4157 u124 124)⟩,⟨Z1214,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3722,Z1214⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
