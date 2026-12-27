import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912449571) (lf 57349) (lf 57349)) (lf 1417379) (lf 1098995421161226388) (lf 9445872513900345131228)) (node (node (lf 918828892453707908) (lf 139652339056726) (lf 918828892453707908) (lf 918828892453707908)) (lf 1396149973036711974) (lf 121510330736797) (lf 3457321)) (node (lf 12416458889) (lf 2621472) (lf 1053968771877191842) (lf 3277149)) (node (lf 1318945) (lf 14027432133) (lf 110621361574202983892762670) (lf 13087408144))) (node (node (node (lf 4630618117) (lf 139650057355316) (lf 4630618117) (lf 4630618117)) (lf 15906218149) (lf 8120967255) (lf 1153061709118554302)) (node (node (lf 7674566190327676371080) (lf 136354877866086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11585104751532957909018) (lf 69825364451415) (lf 3359031)) (node (lf 102814874558611) (lf 14295801989) (lf 128108608413863) (lf 3408231)) (node (lf 10805813393) (lf 14027448519) (lf 679987) (lf 116558702215196))) (node (node (node (lf 4764803079) (lf 14362894422) (lf 4764803079) (lf 4764803079)) (lf 11879694508) (lf 1810525) (lf 3260675)) (node (lf 29139004465157) (lf 139100905906333) (lf 122610245099679) (lf 3547567)) (node (lf 121506840682651) (lf 127008023044231) (lf 8121032805) (lf 3391859)) (node (lf 6778363941) (lf 14027448465) (lf 16980549845) (lf 116558836432926))) (node (node (node (lf 9731907719) (lf 117661971955796) (lf 9731907719) (lf 9731907719)) (lf 1482805) (lf 68725718491165) (lf 3293467)) (node (lf 14295670933) (lf 96114251522628260181950494) (lf 141302345490653) (lf 3211601)) (node (lf 52229017165847) (lf 745551) (lf 7315693613) (lf 3506557)) (node (lf 6912532487) (lf 14698602707) (lf 8523833435) (lf 1597603)))) (node (node (node (node (lf 1204357) (lf 100067638165556) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 6376054807) (lf 9335178535360133824700)) (node (node (lf 96216999387271) (lf 15772418144) (lf 96216999387271) (lf 96216999387271)) (lf 105015642841255) (lf 9298167940976811278492) (lf 3244331)) (node (lf 12349243528) (lf 680003) (lf 13134550210374361710628) (lf 3473761)) (node (lf 53328528793617) (lf 15906480325) (lf 140203773255855) (lf 9664495632))) (node (node (node (lf 10000343173) (lf 117659958689846) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488437388) (lf 189124053827668) (lf 141304359002361)) (node (node (lf 7674638256168252833928) (lf 16644923512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819325107) (lf 69825364353055) (lf 3506487)) (node (lf 837756402579759250) (lf 56630687883271) (lf 1044962122311188646) (lf 3309933)) (node (lf 1008894837821505680) (lf 16040714439) (lf 2007251) (lf 126454307012636))) (node (node (node (lf 4765048839) (lf 1597540) (lf 4765048839) (lf 4765048839)) (lf 3691421747) (lf 68725718605909) (lf 3416479)) (node (lf 10182981046450943836164) (lf 4228341815) (lf 140202699579551) (lf 3342661)) (node (lf 121508719730843) (lf 14027382921) (lf 1925227) (lf 3408249)) (node (lf 55528894341157) (lf 123709085556881) (lf 25233924200) (lf 126454441230366))) (node (node (node (lf 9731907717) (lf 14227955796) (lf 9731907717) (lf 9731907717)) (lf 1387137825643986964) (lf 139103322218715) (lf 3490077)) (node (lf 117110136283269) (lf 105015642808479) (lf 141302345490593) (lf 3424597)) (node (lf 86441664369572614550765582) (lf 1794253) (lf 68726792429613) (lf 3408255)) (node (lf 127005875364007) (lf 5704933445) (lf 16980598971) (lf 14362632278)))) (node (node (node (node (lf 1335431) (lf 117659824472116) (lf 1335431) (lf 1335431)) (lf 1053944579064430754) (lf 122609976631495) (lf 1720444884832075870)) (node (node (lf 96217938911367) (lf 15435874404) (lf 96217938911367) (lf 96217938911367)) (lf 104465954168998) (lf 69825498701915) (lf 3457325)) (node (lf 17044376608787) (lf 1728707) (lf 61029808136231) (lf 3342691)) (node (lf 6509830173) (lf 15906480269) (lf 202317522370664) (lf 138548129792016))) (node (node (node (lf 11074117765) (lf 12214689846) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 14967087323) (lf 141304291885304)) (node (node (lf 10403094675) (lf 17047576702) (lf 10403094675) (lf 10403094675)) (lf 16845856923) (lf 123710025195679) (lf 3211583)) (node (lf 981886983952621714) (lf 15503843527) (lf 7047274597) (lf 3375473)) (node (lf 417827) (lf 8781650092566125265038) (lf 2056371) (lf 138548935098396))) (node (node (node (lf 11208351879) (lf 1597547) (lf 11208351879) (lf 11208351879)) (lf 3691405331) (lf 68725987057749) (lf 3383707)) (node (lf 99516339626131) (lf 4228309023) (lf 1843297) (lf 3342663)) (node (lf 121508719730829) (lf 15637979273) (lf 1007723) (lf 3539321)) (node (lf 98967590576290) (lf 5839167571) (lf 140754200461544) (lf 138549069316126))) (node (node (node (lf 24740957921293) (lf 139652204838996) (lf 24740957921293) (lf 24740957921293)) (lf 6936804533563976614036) (lf 139103053766813) (lf 3178789)) (node (lf 30238650327047) (lf 860289795624386718) (lf 1153045214564942032) (lf 3424599)) (node (lf 122608365609119) (lf 1925339) (lf 1957999) (lf 3539327)) (node (lf 1035923583015338118) (lf 5704818709) (lf 9372081034554964132026) (lf 1335396)))) (node (node (node (node (lf 873787397950718084) (lf 12080472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 14899929286) (lf 141304358887647)) (node (node (lf 1187857) (lf 16912449636) (lf 1187857) (lf 1187857)) (lf 16711622839) (lf 53332690001951) (lf 3424565)) (node (lf 10404369013426366930962) (lf 55531042021381) (lf 13208337187768711561254) (lf 3457381)) (node (lf 123705863954589) (lf 7449747535) (lf 1007715) (lf 98966515908636))) (node (node (node (lf 7231862348606289805445) (lf 139650191573046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 14967070875) (lf 3162371)) (node (lf 1220629) (lf 139100906021021) (lf 140202833862863) (lf 3440961)) (node (lf 10478164982626875818004) (lf 15503777927) (lf 860263) (lf 3482023)) (node (lf 1466531) (lf 53331750395921) (lf 1126034062429536434) (lf 98966650126366))) (node (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 68725987057693) (lf 3244303)) (node (lf 12147990677) (lf 8523341855) (lf 6510321745) (lf 3260747)) (node (lf 8117414155484147122316) (lf 1044949476048404616) (lf 2056427) (lf 3391869)) (node (lf 3691372583) (lf 5839151123) (lf 2056315) (lf 12214255651))) (node (node (node (lf 112710479126669) (lf 14362173526) (lf 112710479126669) (lf 112710479126669)) (lf 9002857884217955877012) (lf 139103322218701) (lf 3309863)) (node (lf 10256777031044682629126) (lf 2621502) (lf 1153045214430625952) (lf 3227993)) (node (lf 999887088878043278) (lf 6241787981) (lf 8523735119) (lf 10939924496)) (node (lf 162734700544008) (lf 121510330671253) (lf 208915598884956) (lf 1335403))))) (node (node (node (node (node (lf 155655) (lf 16912769148) (lf 155655) (lf 155655)) (lf 1532077) (lf 1098999269653250196) (lf 9445872513900345131196)) (node (node (lf 43432789811215) (lf 15033204832) (lf 43432789811215) (lf 43432789811215)) (lf 1396149973036711958) (lf 139103053717661) (lf 3522857)) (node (lf 101165808386184) (lf 1597507) (lf 59930162274341) (lf 3293535)) (node (lf 18144022470673) (lf 14832771277) (lf 140203773452495) (lf 116557896908816))) (node (node (node (lf 2483200005) (lf 12214362166) (lf 2483200005) (lf 2483200005)) (lf 12684992653) (lf 8120967253) (lf 1153061709118423230)) (node (node (lf 7674638247921714299016) (lf 138553901154406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819341499) (lf 69825364451359) (lf 3408183)) (node (lf 120407060603027) (lf 954875284410613892) (lf 131407143297191) (lf 3424615)) (node (lf 15100813469) (lf 14966989007) (lf 1666398938913718322) (lf 117658213859356))) (node (node (node (lf 1543626759) (lf 15033172035) (lf 1543626759) (lf 1543626759)) (lf 11879694480) (lf 53332555817045) (lf 3293443)) (node (lf 46731190509573) (lf 851282596235411612) (lf 140202699612319) (lf 3178821)) (node (lf 86322065875085) (lf 8486466157489704943750) (lf 991337) (lf 3539315)) (node (lf 3557072901) (lf 123709085573265) (lf 16980549813) (lf 117658348077086))) (node (node (node (lf 9731907719) (lf 123159530176596) (lf 9731907719) (lf 9731907719)) (lf 169328347856932) (lf 105180088500219139439820828) (lf 3326235)) (node (lf 99516339626117) (lf 105015911309471) (lf 123710025212065) (lf 3293521)) (node (lf 52231030448159) (lf 12175328519692063703106) (lf 8389501005) (lf 3539325)) (node (lf 56628540203047) (lf 14430134419) (lf 8523833403) (lf 14227767331)))) (node (node (node (node (lf 1335429) (lf 12080144436) (lf 1335429) (lf 1335429)) (lf 1925295) (lf 5839052823) (lf 9445872510601273245884)) (node (node (lf 113809185431687) (lf 136354475212896) (lf 113809185431687) (lf 113809185431687)) (lf 855785096552530086) (lf 9298154428528259072156) (lf 3309867)) (node (lf 12349341832) (lf 811075) (lf 13134568226422339960868) (lf 3490145)) (node (lf 6509830175) (lf 13758931085) (lf 1076488969238724782) (lf 126453501706256))) (node (node (node (lf 11074084997) (lf 123157516910646) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 6376104027) (lf 141304359002337)) (node (node (lf 1204243) (lf 16912449643) (lf 1204243) (lf 1204243)) (lf 12819325083) (lf 105785658228184424664121374) (lf 3522871)) (node (lf 981871590655615122) (lf 12027664488512300269574) (lf 1071984270166769830) (lf 3342701)) (node (lf 1335331) (lf 13893165199) (lf 2007219) (lf 10469859356))) (node (node (node (lf 9597689991) (lf 15435874371) (lf 9597689991) (lf 9597689991)) (lf 3959857203) (lf 51133398294557) (lf 3449251)) (node (lf 10537312403) (lf 4228341791) (lf 140202699514015) (lf 3211591)) (node (lf 103914654638229) (lf 15637995657) (lf 893035) (lf 3424633)) (node (lf 55528894275589) (lf 15101206673) (lf 141303956283625) (lf 10604077086))) (node (node (node (lf 1122437) (lf 15772319828) (lf 1122437) (lf 1122437)) (lf 169328347742228) (lf 123709890977949) (lf 3522845)) (node (lf 7822230220957683957892) (lf 140200551833775) (lf 141302345474257) (lf 3490133)) (node (lf 105014166282395) (lf 1695939) (lf 110016824868412175078228012) (lf 3441023)) (node (lf 127005338427527) (lf 51132995624981) (lf 17114816731) (lf 15033172003)))) (node (node (node (node (lf 1597575) (lf 123157382692916) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 122060220809414) (lf 1720444884832075838)) (node (node (lf 113810124955783) (lf 876644) (lf 113810124955783) (lf 113810124955783)) (lf 104465887019174) (lf 53332690034719) (lf 3522861)) (node (lf 32437673631771) (lf 1859779) (lf 13208364209916567371846) (lf 3375461)) (node (lf 6509830161) (lf 1695823) (lf 202317522370640) (lf 139647641436176))) (node (node (node (lf 11074183301) (lf 15772074038) (lf 11074183301) (lf 11074183301)) (lf 11879702671) (lf 16846135515) (lf 141304291885280)) (node (node (lf 12013756563) (lf 138555109113976) (lf 12013756563) (lf 12013756563)) (lf 9224227824150620029082) (lf 123710025162959) (lf 3350935)) (node (lf 1286173) (lf 13893165191) (lf 66527500755045) (lf 3408241)) (node (lf 811043) (lf 1712209) (lf 1859795) (lf 139648446742556))) (node (node (node (lf 13355835527) (lf 1925315) (lf 13355835527) (lf 13355835527)) (lf 12282405043) (lf 53332555767837) (lf 3178761)) (node (lf 117108525670547) (lf 8523341879) (lf 6510338141) (lf 3162443)) (node (lf 8117288054694580748428) (lf 15638077577) (lf 1941739) (lf 3187075)) (node (lf 94569074278532) (lf 6107603027) (lf 140754200461496) (lf 139648580960286))) (node (node (node (lf 42333143965709) (lf 123159664394326) (lf 42333143965709) (lf 42333143965709)) (lf 9002857885867424759972) (lf 123709890928845) (lf 3227941)) (node (lf 47830836371463) (lf 1144019321196298414) (lf 1013431976714698912) (lf 3490135)) (node (lf 105014032031887) (lf 1053962173398220994) (lf 8523735143) (lf 85771570872336)) (node (lf 2617548809) (lf 12544200348022960848916) (lf 2072701) (lf 15435874339)))) (node (node (node (node (lf 1409359877) (lf 15772057652) (lf 1409359877) (lf 1409359877)) (lf 11879686285) (lf 122060220809414) (lf 141304358756543)) (node (node (lf 44532435656717) (lf 17046683748) (lf 44532435656717) (lf 44532435656717)) (lf 16711622837) (lf 69825498701903) (lf 3473717)) (node (lf 87421711769747) (lf 11953868503918561476612) (lf 13208364209916567142438) (lf 3506533)) (node (lf 10805829777) (lf 7449731143) (lf 1007699) (lf 100066027552796))) (node (node (node (lf 1105927) (lf 14227767363) (lf 1105927) (lf 1105927)) (lf 12819226767) (lf 14698569883) (lf 3187075)) (node (lf 29139004465171) (lf 103915996946589) (lf 123710025097375) (lf 3473729)) (node (lf 10478164982626875817996) (lf 127008023109831) (lf 8121032807) (lf 3506545)) (node (lf 1859747) (lf 6510223377) (lf 16980582645) (lf 100066161770526))) (node (node (node (lf 1140924423) (lf 16913031292) (lf 1140924423) (lf 1140924423)) (lf 12282388627) (lf 68725718556749) (lf 3178773)) (node (lf 14295474325) (lf 69823216705591) (lf 6510321697) (lf 3293515)) (node (lf 8117414157133615890572) (lf 127556637982856) (lf 1941613) (lf 3416479)) (node (lf 6912598055) (lf 14430150867) (lf 8523849851) (lf 12215148598))) (node (node (node (lf 112710479093893) (lf 15772336214) (lf 112710479093893) (lf 112710479093893)) (lf 9002857885867424645268) (lf 123709890863261) (lf 3375401)) (node (lf 10805747849) (lf 21475344416) (lf 1859683) (lf 3293529)) (node (lf 999903581619609754) (lf 7315529805) (lf 8523735087) (lf 98965710602256)) (node (lf 162734700527624) (lf 1098999269653364932) (lf 208915598770268) (lf 1925283))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683683) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925293) (lf 1761367) (lf 9445872513900345000124)) (node (node (lf 9961593105863934074886) (lf 126458870415456) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1396146124410372118) (lf 139103053652125) (lf 3162411)) (node (lf 10738630792) (lf 565315) (lf 13134568226422340206660) (lf 3318163)) (node (lf 2214846493) (lf 15906513101) (lf 140203773452463) (lf 117657408552976))) (node (node (node (lf 4630683653) (lf 13087719478) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 189124053745748) (lf 1153061708313116862)) (node (node (lf 7674638256168252850316) (lf 139653412798566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685107355) (lf 69825364418639) (lf 3424567)) (node (lf 102815008776339) (lf 1630279) (lf 1071984270166999238) (lf 3457383)) (node (lf 123705863938193) (lf 16040730831) (lf 2056437) (lf 123155772080156))) (node (node (node (lf 4764852231) (lf 15033983072) (lf 4764852231) (lf 4764852231)) (lf 11879678096) (lf 68725987057755) (lf 3326211)) (node (lf 46732801187861) (lf 1135011022429847708) (lf 140202699579599) (lf 3227973)) (node (lf 103914386186389) (lf 15637995717) (lf 16712016103) (lf 3252619)) (node (lf 6778429477) (lf 15101206733) (lf 16443416757) (lf 123155906297886))) (node (node (node (lf 1122439) (lf 14227898452) (lf 1122439) (lf 1122439)) (lf 169328347856916) (lf 105181121531399715726917660) (lf 3391773)) (node (lf 117108525670533) (lf 140200551866551) (lf 141302345490641) (lf 3375445)) (node (lf 86441664369572614550798358) (lf 1695949) (lf 8389500973) (lf 3359103)) (node (lf 56628540137479) (lf 14698569875) (lf 17114833147) (lf 14228414548)))) (node (node (node (node (lf 1597573) (lf 13087703092) (lf 1597573) (lf 1597573)) (lf 1532067) (lf 47834326425623) (lf 2089087)) (node (node (lf 96217938927759) (lf 138553498501216) (lf 96217938927759) (lf 96217938927759)) (lf 104465954169010) (lf 1826911) (lf 3326251)) (node (lf 101165808386184) (lf 1614019) (lf 1892455) (lf 3514795)) (node (lf 2214830097) (lf 15906611405) (lf 1144045712696787118) (lf 15771762704))) (node (node (node (lf 13221568645) (lf 12214632502) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 6241869851) (lf 141304358969569)) (node (node (lf 1543675923) (lf 16913358972) (lf 1543675923) (lf 1543675923)) (lf 16845889723) (lf 123710025195735) (lf 3359035)) (node (lf 981886983952629915) (lf 12027736546106338197510) (lf 1071983720075411622) (lf 3285391)) (node (lf 303139) (lf 16040845519) (lf 2056419) (lf 15771861020))) (node (node (node (lf 11208302727) (lf 15436636262) (lf 11208302727) (lf 11208302727)) (lf 3557187603) (lf 68725718605853) (lf 3514795)) (node (lf 12147925139) (lf 8523341883) (lf 9371954918371161129118) (lf 3227975)) (node (lf 121508719763613) (lf 15638077637) (lf 909419) (lf 3449251)) (node (lf 88255274414894044026257412) (lf 1008921229322190992) (lf 141303956283577) (lf 15771877406))) (node (node (node (lf 1187977) (lf 136353669906516) (lf 1187977) (lf 1187977)) (lf 103916265447589) (lf 139103053766869) (lf 3359007)) (node (lf 30238650327059) (lf 140200551833759) (lf 141302345474209) (lf 3539285)) (node (lf 122606352326811) (lf 1794255) (lf 139104127393965) (lf 3473791)) (node (lf 127005875298439) (lf 6241820741) (lf 17114816699) (lf 15033720928)))) (node (node (node (node (lf 1335443) (lf 12080414772) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 14899929298) (lf 1720444884831944766)) (node (node (lf 927837190414786694) (lf 1925220) (lf 927837190414786694) (lf 927837190414786694)) (lf 12416639157) (lf 53332690001999) (lf 3375413)) (node (lf 50029859676187) (lf 1613893) (lf 13208364209916567371814) (lf 3391845)) (node (lf 10805829789) (lf 5436465223) (lf 202317522337872) (lf 86871887822876))) (node (node (node (lf 13221666949) (lf 136351656640566) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 14832853147) (lf 141304291852512)) (node (node (lf 14161240211) (lf 139654620758136) (lf 14161240211) (lf 14161240211)) (lf 103916399665309) (lf 140202833862871) (lf 3375425)) (node (lf 51129237069845) (lf 15503909063) (lf 7047274597) (lf 3441009)) (node (lf 1351843) (lf 6510223439) (lf 1859763) (lf 10603487262))) (node (node (node (lf 13356032135) (lf 16643981379) (lf 13356032135) (lf 13356032135)) (lf 12550840499) (lf 68725987057741) (lf 3293449)) (node (lf 117110136283283) (lf 4228243487) (lf 53332690051153) (lf 3195211)) (node (lf 8117414157133615939732) (lf 127557309087940) (lf 1958123) (lf 3219847)) (node (lf 98967120789636) (lf 5704933395) (lf 136905574121656) (lf 12080021539))) (node (node (node (lf 86321394720901) (lf 14362116182) (lf 86321394720901) (lf 86321394720901)) (lf 9002857885867424759956) (lf 139103322218709) (lf 3211559)) (node (lf 47832447049751) (lf 1144019321196232862) (lf 1153045214564941984) (lf 3539287)) (node (lf 122606218076303) (lf 1679437) (lf 7449927759) (lf 86871082516496)) (node (lf 162730271342600) (lf 121510330785941) (lf 1711436586065690716) (lf 15436374118)))) (node (node (node (node (lf 2483101701) (lf 136351522422836) (lf 2483101701) (lf 2483101701)) (lf 12684992677) (lf 6510272597) (lf 140203773386943)) (node (node (lf 114908697043081) (lf 15435915366) (lf 114908697043081) (lf 114908697043081)) (lf 136351858475188) (lf 53332689936415) (lf 3506485)) (node (lf 102815008792731) (lf 14295867589) (lf 13208364209366475784230) (lf 3539301)) (node (lf 15100813471) (lf 7449862223) (lf 1007667) (lf 10469531676))) (node (node (node (lf 1543577607) (lf 14228676692) (lf 1543577607) (lf 1543577607)) (lf 16040583343) (lf 16846119067) (lf 3227907)) (node (lf 46731190509587) (lf 139100905971885) (lf 140202833862815) (lf 3506497)) (node (lf 10478164982626875768844) (lf 118211393151111) (lf 8121032805) (lf 3539313)) (node (lf 1351717) (lf 12396644407632502292496) (lf 16712114389) (lf 10603749406))) (node (node (node (lf 1140924421) (lf 17046683715) (lf 1140924421) (lf 1140924421)) (lf 12550824083) (lf 51132995575837) (lf 3277079)) (node (lf 12147925125) (lf 69823216705567) (lf 12986944728738600452128) (lf 3342667)) (node (lf 1302559) (lf 127557309087880) (lf 8389501029) (lf 3441021)) (node (lf 3691307015) (lf 14698586323) (lf 8389615707) (lf 1597475))) (node (node (node (lf 112711552966797) (lf 136353804124246) (lf 112711552966797) (lf 112711552966797)) (lf 1499191) (lf 139103322218653) (lf 3408169)) (node (lf 12416458901) (lf 21475344416) (lf 6913040483) (lf 3391835)) (node (lf 999903581619609742) (lf 7315497029) (lf 69826438291535) (lf 100065222246416)) (node (lf 10994736881380318609442) (lf 990909030104334484) (lf 141304224768221) (lf 16643981347))))) (node (node (node (node (node (lf 1106053) (lf 17046986878) (lf 1106053) (lf 1106053)) (lf 1433763) (lf 6376054855) (lf 9445872513899808129212)) (node (node (lf 87420906365063) (lf 15033262176) (lf 87420906365063) (lf 87420906365063)) (lf 1396149973036613654) (lf 9298167940976811344076) (lf 3195179)) (node (lf 12349341844) (lf 581699) (lf 13134568226422340206628) (lf 3408225)) (node (lf 2214846481) (lf 14832738501) (lf 131407143362735) (lf 123154966773776))) (node (node (node (lf 9463472261) (lf 116560447045686) (lf 9463472261) (lf 9463472261)) (lf 15906218125) (lf 189124053827670) (lf 1148555359906676926)) (node (node (lf 7674638256168252850312) (lf 16643981419) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16845873339) (lf 69825364418591) (lf 3473719)) (node (lf 120407194820755) (lf 56630687948871) (lf 1071984270166999206) (lf 3539303)) (node (lf 15100813457) (lf 14966972615) (lf 2007267) (lf 10469802012))) (node (node (node (lf 2617434119) (lf 819267) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 53332555816989) (lf 3350935)) (node (lf 46732801122309) (lf 1564735) (lf 122609976598687) (lf 3293509)) (node (lf 121506572230805) (lf 13356277897) (lf 16644907238) (lf 3375481)) (node (lf 6778298373) (lf 14027432081) (lf 2039929) (lf 10604019742))) (node (node (node (lf 9731907717) (lf 126458065109076) (lf 9731907717) (lf 9731907717)) (lf 1387137825643986964) (lf 123709890978005) (lf 3440925)) (node (lf 117110136348821) (lf 140200551866527) (lf 123710025113761) (lf 3391829)) (node (lf 86441664369572614550798350) (lf 1679555) (lf 68726792429645) (lf 3383707)) (node (lf 88859811120685952352403462) (lf 1744981) (lf 16980599003) (lf 14362001443)))) (node (node (node (node (lf 1204359) (lf 116560312827956) (lf 1204359) (lf 1204359)) (lf 1925307) (lf 12617996332616565440534) (lf 69826438225983)) (node (node (lf 113810124972175) (lf 139653010145376) (lf 113810124972175) (lf 113810124972175)) (lf 101167352135846) (lf 53332690034775) (lf 3440941)) (node (lf 1269787) (lf 1630403) (lf 56631493189671) (lf 3539297)) (node (lf 53328528777233) (lf 14832738445) (lf 1657385143260479568) (lf 136349106503696))) (node (node (node (lf 10000375941) (lf 126456051843126) (lf 10000375941) (lf 10000375941)) (lf 7449468943) (lf 104576584825608357357961242) (lf 141304224751841)) (node (node (lf 1812111379) (lf 17046683755) (lf 1812111379) (lf 1812111379)) (lf 12550824091) (lf 140202833862875) (lf 3391803)) (node (lf 981886983818403986) (lf 14430101703) (lf 1908841) (lf 3342703)) (node (lf 319523) (lf 16040714383) (lf 2056403) (lf 136349911810076))) (node (node (node (lf 13355786375) (lf 1925187) (lf 13355786375) (lf 13355786375)) (lf 3959873587) (lf 53332555767885) (lf 3547567)) (node (lf 14295408787) (lf 4228309039) (lf 9371950412022486253726) (lf 3293511)) (node (lf 121506572181645) (lf 14027366537) (lf 876643) (lf 3473785)) (node (lf 810742502000967812) (lf 1728595) (lf 141303956185273) (lf 136350046027806))) (node (node (node (lf 1155085) (lf 138552693194836) (lf 1155085) (lf 1155085)) (lf 103916265447573) (lf 121510733455517) (lf 3522847)) (node (lf 47832446984211) (lf 140200551768223) (lf 141302345375905) (lf 3359063)) (node (lf 105014166282383) (lf 1794243) (lf 130307833036972) (lf 3506559)) (node (lf 819750800901554310) (lf 6241820693) (lf 16846119099) (lf 819235)))) (node (node (node (node (lf 1597587) (lf 126455917625396) (lf 1597587) (lf 1597587)) (lf 1351139264859242508) (lf 14430126278) (lf 1720444884026638398)) (node (node (lf 927837191354310790) (lf 16643981412) (lf 927837191354310790) (lf 927837191354310790)) (lf 136901614297269) (lf 69825498701911) (lf 3391797)) (node (lf 10404224882845128286226) (lf 55531042086981) (lf 108202919607636519910162470) (lf 3424613)) (node (lf 88521357631633) (lf 6376005711) (lf 202317388120144) (lf 10940022812))) (node (node (node (lf 13221798021) (lf 138550679928886) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 14967070931) (lf 141304157634784)) (node (node (lf 945853788618653843) (lf 139654889193596) (lf 945853788618653843) (lf 945853788618653843)) (lf 139100906021045) (lf 123710025162911) (lf 3408193)) (node (lf 51129505521685) (lf 14430036103) (lf 8121032807) (lf 3457393)) (node (lf 1368227) (lf 6510223437) (lf 1728691) (lf 10940039198))) (node (node (node (lf 891803995215036551) (lf 16644595832) (lf 891803995215036551) (lf 891803995215036551)) (lf 12148170899) (lf 53332555702301) (lf 3326217)) (node (lf 10537312389) (lf 8523341871) (lf 6510338081) (lf 3244363)) (node (lf 8117414157133615939724) (lf 114362498449544) (lf 1925347) (lf 3375485)) (node (lf 1368103) (lf 6107619411) (lf 140754200363192) (lf 12080930868))) (node (node (node (lf 95118293082253) (lf 126458199326806) (lf 95118293082253) (lf 95118293082253)) (lf 9002839869819446395028) (lf 123709890928797) (lf 3227943)) (node (lf 47832446984199) (lf 21475344416) (lf 1153045214564843680) (lf 3178841)) (node (lf 855771900802187406) (lf 5436448837) (lf 7449927727) (lf 9663963152)) (node (lf 162734700544036) (lf 117112149942421) (lf 208915598884972) (lf 1925155)))) (node (node (node (node (lf 4630585349) (lf 138550545711156) (lf 4630585349) (lf 4630585349)) (lf 11611185293) (lf 8120885333) (lf 1153061709118554334)) (node (node (lf 6493974569610265067656) (lf 15772467302) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8254906427) (lf 69825498701855) (lf 3522869)) (node (lf 120407194837147) (lf 13758931077) (lf 131407277777095) (lf 3359079)) (node (lf 123705863954577) (lf 7449731087) (lf 811059) (lf 13087506460))) (node (node (node (lf 2617319431) (lf 14362001475) (lf 2617319431) (lf 2617319431)) (lf 16040452239) (lf 9224371956933029675162) (lf 3252619)) (node (lf 46732801122323) (lf 139100905971869) (lf 140202699612375) (lf 3522881)) (node (lf 103914654638235) (lf 127007486173319) (lf 860261) (lf 3359091)) (node (lf 3557138469) (lf 15101206735) (lf 16712114357) (lf 13087522846))) (node (node (node (lf 1188959098322862084) (lf 17047249022) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 6863008549520194945170) (lf 68725718556701) (lf 3162395)) (node (lf 14295408773) (lf 69823216672799) (lf 123710025212113) (lf 3178833)) (node (lf 34636831121431) (lf 127557309071496) (lf 7315693645) (lf 3473789)) (node (lf 6912663591) (lf 14295916691) (lf 8389615675) (lf 1335363))) (node (node (node (lf 918828892453732493) (lf 138552827412566) (lf 918828892453732493) (lf 918828892453732493)) (lf 34638307581975) (lf 139103053717709) (lf 3424553)) (node (lf 12416360585) (lf 21475344416) (lf 106993846205060452603936802) (lf 3178845)) (node (lf 999903581552459918) (lf 7315628109) (lf 69826438291503) (lf 9664225296)) (node (lf 1433773) (lf 1098999269653364884) (lf 141304224522429) (lf 16644333688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61445cc2d105f5 0x20a4210882a9177 0x21842108862917b 0x108c20f8872917f) (w 0x9ea45fc8bf1183 0xa32138c2710b56 0x176c30a427b84a6 0x73a462c2df1187)) (q (w 0x1852463c0d701b2 0x1ac00c48c98b36 0x1d6c38a48cb80ca 0x181a466c7330e2b) (w 0x104a303c60b0b4a 0x1d9c377460b898a 0x233e3b386a08ddf 0xa02468c75b0eb1))) (q (q (w 0x15cc30948d383b2 0x20404580a291ab 0x16bc30f408b86e6 0x56c15281308147) (w 0x167414148d782a6 0x1dac35488d98c2a 0x1bc4379864b0c9a 0x12ec25883728de3)) (q (w 0x100c2d483fc91b7 0x100e2d783fe87fb 0xa0a46ec5c10c02 0x238607a88df8492) (w 0x1704471c5e50c01 0x97412d82f291cb 0x23a63b3876491cf 0x17e430a88eb8eae)))) (q (q (q (w 0x23be2ed84a711db 0x12cc478c32f0831 0x23d6190840091e7 0x234439948f781d2) (w 0x23ee2c785f511f3 0x23f612d8259025d 0x238e2dd862911c5 0x23fe40e881f1042)) (q (w 0x24062df85c31165 0x144a481c19d0215 0x1d6c332490589fa 0x1d943b387468ccb) (w 0x242607083fe920f 0x242e34c874d0ccd 0x1812486c75b0d6d 0x1cfc2d1490f8bca))) (q (q (w 0x16f42e846518ca2 0x24460ce81048e7f 0x18ac2f282bd0c09 0x245631485d09227) (w 0x223c446888b0a8a 0x1d3434c4917910a 0x246e46786949233 0x1b9a48ec2ed0519)) (q (w 0x1c34385491f8eb6 0x1a5a490c6bd0e17 0xcd420b4923921a 0x249e2dd85d2924b) (w 0xfcc333874d0dd1 0x12dc20a4667827a 0x24a618e83fa8dd3 0x1062495c5e50c05))))) (q (q (q (q (w 0x24be264892d866e 0x1852498c5c51211 0x12d4496493385a6 0x24de3b386b4926b) (w 0x1ad249cc62b121d 0xbfc140893b919e 0x24fe0ca8176927b 0xbdc35c891904d5)) (q (w 0x1e6407087a09283 0x251618e83fc9287 0x99a4a3c19502f1 0x184417049498492) (w 0x1cc2170c59d0496 0x253638f894b8ece 0x16ec40f494f8b2a 0x132420c49518b7e))) (q (q (w 0x2074070886c92a7 0x1936326866892ab 0x19a62dd85c110d9 0x255e43780e1103d) (w 0x256641080e110e1 0x1b6a4adc8cd0b2d 0x7f41b1868b0e0a 0x257e12b827492bb)) (q (w 0x1a324b0c3370031 0x105a346c1fd0c8e 0xcdc2ea89638b52 0x1a5c3ad874892cb) (w 0x25a61ed83fe92cf 0x18124b5c59f0a11 0x10524b6c2bf0b86 0x654082496f8992)))) (q (q (q (w 0x36406d880e92e3 0x17041ff49439286 0xe041ae49738906 0x1d6c34b497586b6) (w 0x1ffc42b801892ef 0x1bac386869c90af 0x25ee19b841692f3 0xc7424080d307f9)) (q (w 0x25fe15f827492fb 0x1d92172c2e50421 0x260617f8937926e 0x1baa4c1c9230601) (w 0xc3c4b046eb8e1a 0x26162db841692c3 0x1f124c3c4e90c09 0x1d2a4c4c1a3032a))) (q (q (w 0x263635c898b8e9a 0x264617f898f8b92 0x13d24c9c4ad1259 0x4124cac19d08ea) (w 0x12dc20c49978346 0x266e3b3871e9333 0x178430a499d8e26 0x26862db828e933f)) (q (w 0xa3a4d1c5e7087d 0x1a2c0fe49a5848e 0x269e22084f88d17 0x26a60ce84bd09ed) (w 0x13d24a5c94b0ec9 0x252c30949ab886a 0x26be23e896c935b 0x10fa4d8c5ab0c01)))))) (q (q (q (q (q (w 0x2352091c3e50246 0x1efc00c49b3926e 0xa3c3ed47bf8f6e 0x25fa4dac1b70372) (w 0xbea4bfc2530b86 0x1d343ae49b79276 0x7144c1826a9373 0x26f62ae85fa9377)) (q (w 0x25124dfc4590bf1 0xe0c1fe49c18902 0xdcc465831d06be 0x18ca4e1c3dd07be) (w 0x10c423684330c4e 0x10041ff831d06e6 0x62219c30f1386 0xc3c21980df019e))) (q (q (w 0x21d40c889ba8867 0xa6c40880d70f46 0x248c13249c38172 0x1e8c3e188bb138b) (w 0x6405880cb02ee 0x92405c80fd1386 0x8dc14d88111052 0x6dc14c81ef046a)) (q (w 0x271e35b83009387 0x4124c1c98304c9 0x64c3c289c980da 0x71443a49cb8302) (w 0x192434b8263139b 0x272c12483010d6e 0x24f6169893c9397 0xa644e189cb1051)))) (q (q (q (w 0xcd42ea829b1022 0x270e18780550a42 0x98a4e5c1810601 0x14fc28449cf838a) (w 0x167c0e2826b07e2 0x192c34c8717139e 0x1372325c9bd0eba 0x1b4085418f831e)) (q (w 0x21d4228864a8d33 0x16f443f881110c2 0xcd44e185bb0b7e 0x26f647585f68c97) (w 0x13244b785af0c4d 0xbec26d85f89387 0x1a843b386b50eae 0x27462ed82d30502))) (q (q (w 0x20224e9c29b101d 0x209a4eac2990536 0x17f42dc49d78532 0x276e169828093b3) (w 0xbec4eec90d0eb1 0x21c24f0c5fb13bf 0x8d4310824913a2 0x16942dd81ef10de)) (q (w 0x17444eb89d30532 0x278e0eb81b70bae 0x279634b875b0cf9 0x71429f826303ee) (w 0x27a6124886513cf 0x209c0eb85bf101e 0x35c08649eb883a 0x41c06588ca93db))))) (q (q (q (q (w 0x2e44a048cb8216 0x6441468107058e 0x1ae2465c8cb0f42 0xc044f7c67f0e9a) (w 0x60429f81f713e3 0x21944f581c51196 0x16ac2df85cd101e 0x278c0eb81b7061e)) (q (w 0x1484291864b083a 0x27a44e948cb80aa 0x75c46585d513ae 0x192e290864b083a) (w 0x17f62dc85fd07fd 0x1aac207864f0de9 0x6dc19884329197 0x8d4291852100aa))) (q (q (w 0x134414c81ef0416 0x17442ea8055036e 0x10ce290864b0b7a 0xbfa325c5a104c9) (w 0x27a60c589e385b2 0x1a924f5c5e50c3d 0x18f2352c76b0e9a 0x1434489f38e8a)) (q (w 0x27de15e821093eb 0x27da33fc74d0cfd 0x27cc36b42b7856e 0x17e24f9c363000a) (w 0x98a4fbc6490eb2 0x166428349f98492 0x27f6129827693f7 0x27fe08f8471087d)))) (q (q (q (w 0xa02500c2550421 0x9241404a038b3e 0xae41608210940b 0x281e0e285088573) (w 0x5f40bc82ab05e5 0x191632386449413 0x842323c257016d 0x9dc13a82e3043a)) (q (w 0x1bca505c25304f6 0x3444af46f38e1a 0x257e0e281f68e1b 0x9641084a0d8a7e) (w 0x283e1698a0484b3 0x20b2508c5e70b71 0x277c2fc4a138aba 0x285e49182fa942b))) (q (q (w 0x16942e84a1984ca 0x17b41084a1b8c42 0x28764ee85f68bdb 0x15942fb4a1f8602) (w 0x287e2ae8a1e9443 0x18f631f863d0009 0x6dc0f482590519 0x18fe129827284b3)) (q (w 0x1aaa341c64f0d05 0x288e14086ab8c9e 0x7f2512c64f0d3d 0xa5c4fe49f593ea) (w 0x1a2634481fc93fb 0xd8a513c5990a09 0xad410846d78dae 0x27742fd42b58576))))))) (q (q (q (q (q (q (w 0x1cde39c87369453 0x18a444d47098e12 0x16c413c4a2b9132 0x130c08f843e945b) (w 0x8740e84a2f8bd6 0x1c5433e426d84da 0x165c327873c9463 0xcc13a464f8d7e)) (q (w 0x28d610e82749467 0x18fa12fc0b304bd 0xa5c13d4a37852e 0x28ee2ce86149473) (w 0x18e40024a3d93b6 0x71444c46398c76 0x1bbc34a463b92a2 0x290639c8680947f))) (q (q (w 0xa1a2f6c5590bd9 0x17943104a4385a2 0x1b9e48686e6948b 0xd7a486c4530f35) (w 0xb4c50a4a478766 0xbb43134a498bb6 0x29364db8a049497 0x17e2527c11b02a9)) (q (w 0x294e1328a518b3a 0x192632486970eb2 0x91c34bc2c71431 0x197e3a9865e8eb3) (w 0x34c52ac11b016d 0x99252bc3df04b6 0x1a745294a598b3a 0x48417a4a5b8ec2)))) (q (q (q (w 0x16f42ea41218236 0x297e3b3867a94bb 0x120c1ff46a18d42 0x271606289c494c3) (w 0x41a531c195020d 0xb445024a658302 0x285e50b826294cf 0x17d2534c2d90c29)) (q (w 0xf6c20a4a6b8aba 0x29be11b809494db 0x1a042fb87390ebd 0x15744f38a0d0b3a) (w 0x29c60c589b68d03 0x29ce14d85bf0ba9 0x164253ac21d0589 0x24ca53bc6111296))) (q (q (w 0x9244f34a798bb6 0xa6441088391136 0x29ee0eb85d714e6 0x8d42eb829903dd) (w 0x1540db8a7b1436 0x29ee48d82649437 0x29f617f893b050d 0x286e29085231435)) (q (w 0x226a53fc4b709e5 0x18bc45b81d70d02 0x2a0650d8433111e 0x2082541c31507f9) (w 0x2a062908a8114e6 0x220a542c52114e5 0x75c54288130d02 0x18b42198629111a))))) (q (q (q (q (w 0x7da50dca1b1502 0xf6c2004a818d06 0x2a1e3b38712950b 0xa32534c4a714d1) (w 0x167c2834a898532 0x1c5c546c2671517 0x1d74360874d0d3e 0x26b42c8469f8ec6)) (q (w 0x2a3e2b98610935b 0x2a46089811512b9 0x16523b2ca870ec9 0x1d343b5494b9296) (w 0x2a4e2de85d2950f 0x2a560ff820305e9 0x1c5a54bc5850421 0x2a6e2fb8a999372))) (q (q (w 0x28ce1298a33146d 0x2a761f084ad0825 0x188a54fc3e3082d 0x74c1394aa1897a) (w 0xa3a551c20304aa 0xea42c64aa580aa 0x2aa610f815a954f 0x15fe2be857f12b9)) (q (w 0x2aae2c8894d0a25 0x1cd2556c5450ba9 0x2abe39185910e9a 0xa34558c23503e1) (w 0x1452559c5b71342 0x1340854aaf955e 0xa345528ab0956b 0x9da558c417051e)))) (q (q (q (w 0x2ade06e810d0056 0x103a55cc4a71189 0x23342c84abb8b42 0x2afe2cc8512957b) (w 0x2b060bb84b1025d 0x11e4561c3c509f1 0x1c5e3a68716958b 0x1ee2543ca870e45)) (q (w 0x236e406881b11b6 0x13da392c7390e49 0x26d45584ac7896e 0x12b423584f49563) (w 0x269e1d989a69593 0x27b238fca5f0e3d 0x15742fb49ed80d6 0x2b2e2b8861e94bf))) (q (q (w 0x21fc45b84a70fa1 0x25e64bc83f2959b 0x2b3e20b8521051d 0x41a38cc7390e31) (w 0x29d2568c10b0052 0x29d613b82750546 0xa2a569c0d904e1 0x26e43a54ad583d2)) (q (w 0x26e619285188e97 0x9c2159c11d0565 0x219a56bc0290056 0x13c2944ad98ae6) (w 0x2b76070840095b7 0x2b7e2fa88f90b2d 0x2b862e283db15b9 0x12571c38509f1)))))) (q (q (q (q (q (w 0x1c454846458c8a 0x4f60c18139027a 0x1062572c5db15bd 0x7b41474ae7896a) (w 0x2bae15182f495d3 0xb92477c2d911dd 0x117c2fc42e585d6 0x2bbe10482c495db)) (q (w 0xa2a578c45f0bf5 0x179417586210472 0x9ec11a828e95e7 0x24dc30b4af584a6) (w 0x2be62b98af785fa 0x2baa57dc4fd0a29 0x9da575c27b15ea 0x12d420a4a35946a))) (q (q (w 0x1dbc379840e95fb 0x129c16c8af88edf 0x2c06163829095ff 0x15cc2c84b0383ae) (w 0x2c1e2b88626960b 0x432477c45f11dd 0x1b0435f4b0989da 0x2c2e172827a8d7f)) (q (w 0x1462586c03102b5 0x282c5754b0f89fa 0x282e129827515ea 0xec2588c5db0bf1) (w 0x2bcc15b4b13811e 0x74c13b4b1584a6 0x1c8e3a68722962f 0xffa3a6c27d1369)))) (q (q (q (w 0x123427a4b1988ea 0x27862ae89e09637 0xb642ed898114d1 0x19be360866e963b) (w 0x187a58fc9bd1185 0x176c309451f8a3e 0x2c8e2ed8a689643 0x16dc1c48a350add)) (q (w 0x11d448483fd11ba 0x154c46e490981c2 0x242607084751212 0x20da592c2531239) (w 0x188a593c7d101ea 0x2ca62f6821105ce 0x2cae018821f03a5 0x2caa537c05114dd))) (q (q (w 0x15642f84b2b836a 0xd0e18783428be3 0x14022c5c5550b15 0xc3419145018626) (w 0x7be0db81ee8647 0x16320f8c1b703e1 0x154c2b7458d8aaa 0x74e0da81d28adf)) (q (w 0x7520e7c1b5039d 0x6d40e841d5836a 0x28de2df8a3683a3 0x18ea136c1b504d9) (w 0x16fc4fe463b8b76 0x97e157825e93fb 0x2a9a592c2951649 0x152c2b54aa78aaa))))) (q (q (q (q (w 0x79e0d781e68ad7 0xcaa463c1b5118d 0xc1c196432b860e 0xc6e182831a865b) (w 0x13fa2c0c54d0b01 0x6b40e644ff8a9e 0x244e2e18912839b 0x2b72519c2971465)) (q (w 0x3d45214add8b8a 0x2a8e1068aa29487 0x15fa2fec5c10bf9 0x9f4558457f8a9a) (w 0x22e009808a9563 0x12170c24905c1 0x190400246438c86 0x190634281fc800b))) (q (q (w 0x85a0fec68703f9 0x1a3c10b46858d22 0x85e34982168d0f 0xa82347c6ad0541) (w 0x1b4c1b142a18d5e 0x1a4e36a83628d23 0xd8a356c6d906c5 0x1b741b146af8db6)) (q (w 0x10be37e842e86c7 0x168a27fc71109fd 0x1d0c2d146d38e82 0x19b63b3866c8b47) (w 0xa82347c7670d1d 0x1d6c21742a18eb6 0x1b4e3ad86d2885f 0x19aa342c7390d09)))) (q (q (q (w 0x1b0410b466b8d82 0x19063a98640842f 0x7f2348c7530d21 0x1d5434941fd8eaa) (w 0x19ce3a286728d27 0x1b1233bc7450ced 0x1d1436646c18e8a 0x1b363a286f88d8b)) (q (w 0x1ab2002c72d0009 0x1c1432a46ad8e5a 0x198638286608cab 0x1b3a363c7050d8d) (w 0x1c1437146cf8e0a 0x1b6638286fa8dab 0x190a36dc7050e05 0x1c1435746438e0a))) (q (q (w 0x198e35986628d5f 0x6232bc6b30cad 0xdac00c46b390a6 0xc46188801886d7) (w 0x62186c30d0031 0x214400c46dd8fba 0xc0e18180188dc7 0x62187c30f0031)) (q (w 0xd9c00c43138626 0xdbe1b7801886cf 0x6237cc8490031 0x216c00c46fb907a) (w 0x1c0e42f80188dfb 0x62382c8410031 0x213400c4711904a 0x1ce642280188e5b)))))))) (q (q (q (q (q (q (q (w 0x623a0c80d0031 0x1e7c00c47438f02 0x5e00b83728033 0xdca3a2c7e106e5) (w 0x4c1b9400d801a 0xdce3fd87448027 0x1402359c7fb0d65 0x6e412f45018376)) (q (w 0x1b760d586dc84bf 0xc0a371c7f90dc5 0x6ec18943038fbe 0x1d162df8a328627) (w 0x1be227fc1b309fd 0x1f9437d46f98fe2 0x1bf640186fc8df7 0x1c12381c8070e05))) (q (q (w 0x1f6c38847058fd2 0x1cb63fa872c8e23 0x1d0239cc7ed0e71 0x1de43a147418fae) (w 0x663cb80188e87 0x22a12cc2590521 0x714546408b800e 0x1d564c783008ea7)) (q (w 0x1d6e16889b711c1 0x98a3b3c1c50a15 0x26423bcc1c512d6 0xc84188478185b2) (w 0x11d41ff83fd07be 0x92c4fa479f8b82 0x9ac13281c3049a 0x28d401581d28fbb)))) (q (q (q (w 0x1c543bc47e184ee 0x5c42b477992ee 0x2036454800d0026 0x166435b87150a0d) (w 0x7142ae8a1f0602 0x192435b48258a7e 0x31422f883d8602 0x211654582629083)) (q (w 0x1d8c3ae8a250e2e 0x71429f855d0bee 0xb4407a82829093 0x12bc25c8012909b) (w 0x214e112860490a3 0xe242d7885b8ade 0x17041ff83fd10bf 0x287e23a896b91ba))) (q (q (w 0x1da4519c8d114bd 0x2a362ed8ab91517 0x99255cc2df11c1 0x259e12485c912ce) (w 0xbc2596c2e50519 0x17944f58623047a 0x2cc62b98816965f 0x2cce16c82d11071)) (q (w 0x22ea59ac2491099 0x14f444d4b37931e 0x2cee29e882c9673 0x180259ec53d10c9) (w 0xf7c186485b90b6 0x216a59fc3fd1262 0x23942f283fb0712 0x23825a0c4750b82))))) (q (q (q (q (w 0x29ee168824914f6 0x2d0e34d87190a0d 0x14fc42482630b32 0x16745a2c55d038a) (w 0x178c49948499092 0x2d261238282968f 0x2d2e118823b013d 0x9545a6c03304e5)) (q (w 0x1b0c18d4b4f9546 0x141c2828691038e 0x17742288455076a 0x297c2fd85970b32) (w 0x1aec38a88d10e6e 0x157429f83010d6e 0x9c4595815a8d87 0x141c2cc85f496a3))) (q (q (w 0x27ca5a9c71511a2 0x7ea1eac3d507a6 0x8842b749f38d06 0x76c0f089f496ab) (w 0x2d662f2862296af 0x9d25adc1d703ed 0x14525aec255169e 0x2d7e27e857303be)) (q (w 0xd8a5b0c491133d 0x105a5b1c3b5076e 0x77c57d4b658b5e 0x2da612a82b296cf) (w 0x2dae2a5854d0b21 0x2db60d781ad03ed 0x179c26083e113fd 0x95c1f180b693ff)))) (q (q (q (w 0x346068811b16df 0x1ca635787290ad5 0x1d3a5b8c2510505 0x14fc44b4b739482) (w 0x13245ac4b758a86 0x2de62b98afa96ef 0x14625bdc4c90825 0x2dfe27e8b7d83be)) (q (w 0x120c5c0c0e707fd 0xe343024b838b86 0x2e16197860a871b 0xffa494c47f1251) (w 0x13044064b8781d2 0x144a5c4c415098e 0x22845c5c4fd0ae6 0xc025c6c325066a))) (q (q (w 0x16741404b8f8d7e 0x2e4e0ee82849723 0x22c400680130e05 0xb7616e8614972b) (w 0x6b40d985070fdd 0x2e663378164972f 0x141246cc8e911b1 0x211c42c8b9b8aba)) (q (w 0x22aa5cec3050616 0x2e7e2a585510bee 0x21bc43285db14bd 0x15742288b529743) (w 0x2e962ef85f89747 0x104a47bc5c511ed 0x19143644ba7866a 0x9618280250636)))))) (q (q (q (q (q (w 0x1462364c54f0a0d 0x289c2fa4ba98b3e 0x159e2b383771757 0x1f425d6c7190e9d) (w 0xddc18d4baf8992 0x2ebe5d788b69763 0x14125d9c2c70501 0x15343084bb589fa)) (q (w 0x178c30a4bb78aa2 0x17144374bb9859a 0x2ef619a85249777 0x18025dfc4c90f75) (w 0x152c3644bc18ab6 0x289e51385f68d93 0xc325dfcbbf1071 0x7a41494bc3806e))) (q (q (w 0x5c00986f8978b 0x170c5dd4bc7801a 0x2dce5b981fa9777 0x10625e1c1b51785) (w 0x6f42854bc9891a 0x2f361928bc89797 0x12225e7c5e30c25 0x1d3a244c401070e)) (q (w 0x75c1494bd18e4a 0x2f5600b830e97a7 0x14225ebc2c70c41 0x4c3824bd9838e) (w 0x2f6e43d8017001a 0x27be17f89ef03f1 0x2c5a5eec6ab050d 0x171412b80d5146a)))) (q (q (q (w 0x11c44064b1791ee 0x17a43044bdf890a 0x2f8e543861697c3 0x233c46c4be596ce) (w 0x2f9e38f81f891b3 0x14125f4c8e90c29 0xf6c5d34beb9532 0x2fb63908518974f)) (q (w 0x2d725f7c3250831 0x277c58842a7854e 0x18fc3a281d293bf 0x1c9a5f8c2970b7e) (w 0x116450a4bf38d56 0x2fd650e82fa942b 0x2fde24d84910d5d 0x124624d84910dad))) (q (q (w 0x2e525fcca310a11 0x1f025cac8b1002e 0x28f25fdc8710992 0x2ff64678a3d91d2) (w 0x2ffe42e84c90f79 0x13f40ef8be70a31 0x18a44954be78a6a 0x6e40da82729803)) (q (w 0x301622888369807 0x2f56197833717a9 0x301e35a88cf0505 0x1372604c0d5061d) (w 0xf6c47b47098e12 0x302e2ee85f491ef 0xc02523c315148d 0x303e2b28c0d9452))))) (q (q (q (q (w 0x104a608c3350831 0xd72609c32f098e 0xc8c1ad4c1580c6 0x28441b94c1792ea) (w 0x2846189830f0372 0x7ba46cc2d311b1 0x306629485250472 0x140260dc5010b71)) (q (w 0xb41aa45018aae 0xc8c1aa4c1d86ba 0x236435a82fe983f 0x127c57b4c2185a6) (w 0x77c53e4c239666 0x309e06a8400984b 0x9d2614c1df13dd 0x309c1874b4d969a))) (q (q (w 0x23dc1ed8337068a 0x30ae11e858a984f 0xd5a616c38d1801 0x30be034831f078e) (w 0x26ce2ed89b305fd 0x16425f9cbf3050d 0xf8c1884c318e6e 0x30d619183569867)) (q (w 0x2d2261bc311009a 0x176c3084b498d56 0x27e10c809e9873 0x30ee14b8b1517e1) (w 0x28da56ac2e915a9 0x2c5461d86030442 0xa5c2df86290bca 0x127c16c8af69877)))) (q (q (q (w 0xbfc39186b8987b 0x31061d2858c987f 0xa02621c0490655 0xa12622c2cf03c6) (w 0xe5428941e583ca 0x12fc2094c478732 0x149450d85269893 0xd4c27c4a1b8c1a)) (q (w 0xefc27b4c4b8bae 0x252627c4bb189b 0x2560bd81790476 0x1da2628c36d0962) (w 0x176c53b4c538da6 0x162c3104a778ae6 0x315e317892698ab 0x20262cc62d0ba5))) (q (q (w 0x86c017838f029e 0xd0a62dc0a1014e 0x16f42004c5d874e 0x15742ed89ac98bf) (w 0x318619a8a9e935b 0x318e03580dd0219 0xff24c3c4e3130d 0x2b3c5584c6588ea)) (q (w 0x319e3f0810c959f 0x1652634c48d1265 0x15745134c6b8e6e 0x31be37583f298db) (w 0x13456d4c718e36 0xa3c026810895b7 0x15745f585fa98e7 0x31d61ed897a97d7))))))) (q (q (q (q (q (q (w 0x27de2ed89f70ed1 0x31de06b80670219 0x165a63cc9a1082d 0x1941884c7b8776) (w 0x31fe1a5841698fb 0x3206030819b0215 0x74a641c5730c2d 0x2a642fd4c85806e)) (q (w 0x321e19081d29533 0x9dc644ca3503a5 0x32362e282749917 0x10ce29284330a4d) (w 0x105a647c2e91511 0x321c1fe4c9187b6 0x2e6e27e8b9a9927 0x9da64ac3db07f5))) (q (q (w 0x117c4764c979926 0x2a1c30948ed8bb6 0x13f429885069933 0x327619083fa9937) (w 0x327e21c843b0829 0x3272650c2d310b9 0x18bc27a4ca38b7a 0x329e4ef885c994b)) (q (w 0x188c6534ca98c5a 0xaac0c282d11952 0x10f4099845f0252 0x2f0a094c7bd0872) (w 0x329e138827504ae 0x32a63ce811f0f79 0x328627a862d1941 0x1bc625386f1081d)))) (q (q (q (w 0xffc655c0b10605 0x10d421d85bd1946 0x151412f8c1a995b 0x10f42e985d10536) (w 0x20ea60dc84f0876 0x32c62de8caf883a 0x296a657ccad195d 0x18bc42c845f18de)) (q (w 0xc141848caf1086 0x32b441d880b0f3a 0x32be07e84f494b7 0x1b4c659c6b705f1) (w 0x176c18583090492 0x23bc3ce4cb585a6 0x6740d18cb78f7a 0x32d4405829b18c6))) (q (q (w 0x18b4317885d10b2 0x32ee20e88429973 0x20ec41f8c1b1972 0x32f64118c9f195a) (w 0x32b441d841d107d 0x32dc42c4cbf993e 0x18bc091812710ba 0x32f460d83030c5a)) (q (w 0x32b441d883f087a 0x10d464f8cbf1086 0x31453d4c1b8872 0x48c093879d0f7a) (w 0x32de21a8439087a 0x3140ce8a5b09e9 0x32b441d879d0252 0x4a621c84351016))))) (q (q (q (q (w 0x4a40d18cb909e9 0x202c42c8cb70606 0x210c60d85bf0b76 0x208c656883b197e) (w 0x327c41f84350872 0x2c8c253876e8253 0x1dbe184830701ea 0x18bc52dc19d09e9)) (q (w 0x327e65288429837 0x3296312823f02f9 0xff2655c0df1955 0x32de0728cad8642) (w 0x170465cc4231075 0x32ac1ff4cbd90b2 0x32f421a843b1972 0x17245d68504997b))) (q (q (w 0x32fe18583050a7a 0xbea660c3cb09e5 0x32fc4234cc385a6 0x14f44234cc58ab6) (w 0x1ae44c585c9198f 0x18ac42e82d305f6 0x10d421e8cc50c02 0x332642c8cbd1086)) (q (w 0x32a60c3818d1951 0x1dfc21a84391981 0x210c66481811952 0x105441f4ca9997a) (w 0x20ec21c843b083e 0x208c42c8ca90b82 0x32fa654c12910aa 0x32fe4238cbd8aba)))) (q (q (q (w 0x4a46548cc990aa 0x32a620f883a8253 0x1e74665c45f13bd 0x13d2666c1810346) (w 0xc841814ccf8c62 0x334e210883e99a3 0x33562c183310a49 0x1bd266bc5410a11)) (q (w 0xf6c4b74b999732 0x336e5ea841699b3 0x170423f84010642 0x213c3ef8cbf10b2) (w 0x336a66eccab07b6 0x33741fe8321063a 0x108c41d83db1956 0x1f7c4218421107e))) (q (q (w 0x216266dc129109e 0xffc2e08cdd997e 0x235a66fc3db1956 0x4ac0068ce180f6) (w 0x4aa671c84f0606 0x32672c1a3033a 0x12dc47984f3078a 0x12cc1df84f299cf)) (q (w 0x4ac06b8ce299d3 0x33a4427830319ce 0x61c663878099c7 0x13cc3bf84b70f7a) (w 0x4141e2885d00da 0x2c405a801715fa 0x338e4278ce919c6 0x10542748cc50c0d)))))) (q (q (q (q (q (w 0x2bf442e8ccd10b2 0x1ef405a82a505a2 0x68c0ce8ce5025a 0x337e66f883b19c6) (w 0x3d418483070de1 0xc1c5cc840e8de3 0x251441d4b998612 0x332442c4ce3883e)) (q (w 0x107c41d879f1993 0x171c3ef8ce50162 0x41a673ccdf107e 0xc8459f8ceb853a) (w 0x171c65583fd0fbe 0x208c0948cdb19ce 0x4a466f883f1952 0x189266fccdb1046))) (q (q (w 0x341814ce78972 0x25e41324ced802e 0xc241248979818a 0x107c41f4cef860a) (w 0x33ce588885899e3 0x20fc479801708f2 0x110442788d1083e 0x33de2a185c899eb)) (q (w 0x217420f8afd107d 0x2d467b874919ea 0x33e6035810499eb 0x339667a830319ca) (w 0x20ec67ac47519b9 0x4a466d8cdf19ca 0x374677880a99b7 0x32ac181879d1076)))) (q (q (q (w 0x110466d80b1028e 0x20fa66dc82319be 0x99266fc41f11e6 0x2eb42844ce5818a) (w 0xc140e28cd6975b 0x1d242e44cd78616 0x33f62c1852c99f7 0x2df267fc11b0f39)) (q (w 0x1822680c30b060e 0x307a681c5c10906 0x3941814c1f983a 0x2eb42e44d058162) (w 0x33fe67f87bc975b 0x32683c5c11631 0xa945948c2d0996 0x4bc09582030412))) (q (q (w 0x18a42dd884f0fbe 0x12645cc4d098bca 0x120c6564d0b81ea 0x1fc01c4cad81be) (w 0x41414d819b03a2 0xff423f806b0212 0x4bc095820319a2 0x1fe18180df195a)) (q (w 0x3141f986e705f5 0x2d320e8c3050612 0x74440586e78536 0x644152885d05a6) (w 0x1e740978d0908a6 0xafc3734cd18b76 0x1372684c5bb0dcf 0xbfc35e870b0776))))) (q (q (q (q (w 0x6543bf87bd093e 0x35c03581050342 0x19c0824d0d85a6 0x1dfc688c0d71a1f) (w 0x334468681810326 0x344e2a2884a9a1b 0x34561858305140d 0x77c540ca810e39)) (q (w 0x212c68bc1c51a2a 0x17442978545108e 0x202a68cc6290b76 0x21742dd8d190dce) (w 0x1942373ccd11a1a 0x343618583090bb2 0x35c0ad80270209 0x14bc19a852a9a33))) (q (q (w 0x1cdc507859703ae 0x1aec425855b119e 0x15c42b986090d6a 0xeec61182b105fe) (w 0x6543bf87bd0262 0x16ec0948d190342 0x18a442e82d30606 0x20fc4118cdb10aa)) (q (w 0x1d43bf4c23883a 0x346e0c0819302b6 0x343442e86b51985 0x346c61186050bca) (w 0x215406b82490b76 0x308e181882319b6 0x4fc661c0d719f1 0x1104684880b1846)))) (q (q (q (w 0x20ec1818cd10dce 0x4a466d885500fe 0xe14006407f9046 0x32373c4f90976) (w 0x11f460d84bb158a 0xa94098812f0332 0x13d260dc62f109e 0x17a409881990dce)) (q (w 0x213c23e86070c0a 0x1b9e60d862f0b76 0x34611c19d189d 0x4ac158860508f2) (w 0x18bc60d86e7025e 0x4a4427807f1086 0xc0c66d88550b76 0xa6c56b810c80ff))) (q (q (w 0x1b9e07182bf0282 0x1b9c14d819516a1 0x4c409782bf01c6 0x4a403f825f055e) (w 0x1fe1818cdb10aa 0x1c7212fc3c309ed 0x1b9e13382af944a 0x140256bc32f082d)) (q (w 0x16ec05985b9124a 0x32ec41d4b51816a 0x18141ff862f1837 0x306a668c5bb1977) (w 0x306e668847908fe 0x273a668c19b1391 0xbec67cc6b712ee 0xa6c13a4d098492))))))))) (q (q (q (q (q (q (q (q (w 0x18a426586229a1b 0xb4c168885d0f7a 0x34244054d1b858e 0x1e740c888471a1a) (w 0x16ec20e883b0906 0x62c0c88cfe9a3b 0x2cc0588d1c99ff 0x12ec12f4d1b9a36)) (q (w 0x6140c687bd0efe 0x242c09c4d1f8302 0x202c12480c504ca 0x1e7441d8d1f1a1a) (w 0x210c317847d08ea 0x2cc08784411a36 0x2d465d85bb0162 0x306c00b85bb0162))) (q (q (w 0x2c44278b51107e 0x1a54132490b816a 0xc2412480c50ca2 0x34344054b518616) (w 0x2c6441d4c1b96a2 0x1ef265dc5bb1836 0x32ec3ce811b0de2 0xb4c05880b3016a)) (q (w 0x18543b285049977 0x11e4303855b108e 0x1234259852f002e 0x32ec41f84150ba2) (w 0xc2c182884f0c5e 0x1d9616980b50b76 0x105420b83a70999 0x21743de86f1107e)))) (q (q (q (w 0x346e4c086149977 0xb4c41f8415091a 0x20ec68e83fe9a3f 0x46c3ce8d1f1836) (w 0x1d944218cff1976 0x2d405885bb05a6 0x25a23b2c85d0166 0x32ee41d8c1b88fe)) (q (w 0x242c2ec85e50ec9 0x242e3148b588ecb 0x10042ff83510bad 0x210c20e883b07fe) (w 0x16ec0838109033a 0x174268ec0b50162 0x77c4258d1f8a8a 0x210c2ff8cff127a))) (q (q (w 0x2c42dd8b1907fe 0xa6c4058249016a 0x1bac22083f29a43 0x1764317869d0c02) (w 0x3145a8884304ca 0xc24690883b083a 0x202c12485bb060a 0xc244bc4b518536)) (q (w 0x15142804979860a 0x11044bc883b0e7e 0x18a42f285b90c02 0x9241128b5110ba) (w 0x347414d880b0586 0x2d42dd811b0f3a 0x327a059c2a50166 0x1bcc207848d0932))))) (q (q (q (q (w 0x202c124884d0d52 0x3d415f813f0292 0xc1c05987bd025a 0x1332059c2a50612) (w 0xd2c2e8862f0c52 0x16ec08d813f020a 0x105420b83a70162 0x744405413f816a)) (q (w 0xb4c67f84530536 0x5b45ff8843020e 0x1e74096815d0dd2 0x52605a84150162) (w 0xe9c00b813f1976 0x2cc41f8415082e 0x2d405885bb109e 0x306a059c765054a))) (q (q (w 0x2cc03f413f8b76 0x336c42a81291046 0xffc1c3840080ff 0x74624483fe8167) (w 0x2164244cb45108d 0xa94686880b0492 0x7442db80b5025e 0x1dfa3b2c5bd1956)) (q (w 0xb446854b458326 0x4140c081950f7a 0xc0c682810f00d6 0x23d441183db107e) (w 0x341466d88550b7a 0x215403f87650606 0x210c411812919b6 0x306e1688b9896a3)))) (q (q (q (w 0x342c42e8b85107d 0x43c67f82d113be 0x2d42de83ff0882 0x46c3de80b3002e) (w 0x1d946828b51016a 0x4a4411884f0b7a 0x1fc42c8cdb10aa 0x301c17d47659086)) (q (w 0x23c626388f096a3 0x1d86375876119e5 0xc0c08d81250291 0xfcc05c810500d6) (w 0xc240b68bff0ec2 0x57442c8451060a 0x3144054125907e 0x4240ca829b0f3a))) (q (q (w 0x34020a4c0b9020a 0x1b944cd816d8a72 0x1ac425814907e6 0x10641f18311066a) (w 0xc243ef8125082a 0x20fc42c8451060a 0x4140c088b8824b 0x24035812b01ae)) (q (w 0x77c53341498f7a 0x212a3b0c29b1016 0xc0c05a892502da 0x266c37686bf0292) (w 0x16cc60c41498dca 0x212c49283350a8a 0xbec35a88cf0ec2 0x414084818105a2)))))) (q (q (q (q (q (w 0x26dc533416d9046 0x29cc0ef880b05a2 0x105c492834b1096 0x1ac18180b519fe) (w 0x5241f980b902da 0xc2441f81250f7a 0x21540948823060a 0x20ec421845119b6)) (q (w 0x107403f88590eca 0x49642187651076 0x4a615882ab0c45 0x29cc40582490911) (w 0x23820a4c52f10b2 0x20fc16880f51196 0xc1c25e84b50f7a 0x29e20b6c48d0612))) (q (q (w 0x5b442e85db18a6 0x9241858309091a 0x202c42488468913 0x110452d46e58536) (w 0x188c11e8beb05e2 0x4a42d288470c3e 0xc2c182862d18b2 0x4940a488590dca)) (q (w 0x208c66d885500fe 0x22e654385128ecb 0xc2c183857311aa 0x327e35f82f894b7) (w 0x21741698b9d0e3a 0x215403f81490eca 0x211a0a4c82319b6 0x14c4423476594be)))) (q (q (q (w 0x1da446887649957 0x176c0a4848d1266 0x1d96411807f10b2 0x31642df84891015) (w 0x1b940a4876510ba 0x49403f88591046 0x2a3a03fccdb10aa 0xc2c18385731172)) (q (w 0x1afc38e41258bb6 0xb7c2538b988293 0xecc22084f28dcb 0x165c2fa81810ecb) (w 0x1afc399875f05fe 0x2e7438e87150e32 0x2e6642c88470aba 0x26765ce899d1a01))) (q (q (w 0x194428985d91595 0xc2c18483071336 0x34540e286e69597 0x32ee31685d08dcf) (w 0x267266dc0650215 0x33ce689899d8a5e 0xe242b74cff9046 0x2a8c2e786029a0b)) (q (w 0x1822551c5bb054a 0x4bc15f8279028e 0x16bc2db83e11546 0x105440581bd0ab6) (w 0x211c68a85090a0a 0x1c007830b060a 0x10620a3c5bb0a5e 0x1d843de4aa3867a))))) (q (q (q (q (w 0xbfa3b0c4b718ae 0x320a685c2d10316 0x342c5ff8d0d85a6 0x51c3b08843091a) (w 0x1afc35587150eda 0x340439387210e4a 0x33fc2a2884b0a5e 0x296a0a3c07f1046)) (q (w 0xb4453847618a72 0x211c29a8d1694e3 0x144a5ffca731016 0x21742b982d317c6) (w 0x33fe18583070c52 0x2ffe0a38bff1045 0x10641d183e10025 0x1341ae8975082e))) (q (q (w 0x34762d984169a2f 0x345c2944d218682 0x212c1a08d211a2f 0x1fc427814717fe) (w 0x2ffe0d184f4828f 0x17445ccc52f1731 0x18942d285d9058e 0x11ec00985830c3e)) (q (w 0x4bc0cc84f508fa 0x18b4094800f109e 0x188c0b584f49a43 0x18b4690843d086a) (w 0x188c2c282f09a43 0x3484098843d0c3e 0x18b403f800f0252 0x3d40c08c1a8253)))) (q (q (q (w 0xb440c381649837 0x306c27c83c90efe 0x3d420786f50cde 0x21443de812b08f6) (w 0xc1c2468439097a 0x3c0878309109e 0x1fc41181290c5a 0x1742094c147107e)) (q (w 0x2124405466f9962 0x216437ac84714e6 0x1514690c6290eff 0x210c2a28cb10ba2) (w 0x4a60a3883f0252 0x3422658c1811a11 0x41406d879d0322 0x202c16988471962))) (q (q (w 0x107441d8a7300ca 0x15145394cb18a8a 0x216465a880b1a13 0x217465888430c5e) (w 0x16f456d8c169963 0x151419c85d10b4e 0x4a46588d23800e 0x51c41f807f1046)) (q (w 0x92416982828253 0xac41558c549963 0xe8c09884cf0412 0x3c27a84f90872) (w 0x43c2468c1a98ab 0x129c0924c1b8f7a 0x187c61586229a4b 0x349c372885c9a4f))))))) (q (q (q (q (q (q (w 0xf141df8013087a 0x31540c08c1b09e2 0x3d4421810f109e 0x2172372c83f0f7a) (w 0xefc27b88510ede 0x11ec0a088590026 0x1b9421a812b08fa 0x1ef4421800f109e)) (q (w 0x1dbc42c4141907e 0x504316862f10ba 0x506421883f0f7a 0x21642ed82d30ec1) (w 0x1b96316862f10ba 0x306e39386ab13b5 0x1d8428e8c558b3a 0x77c18583070ae6))) (q (q (w 0x4a44258d2985a6 0x313c6934d2b9046 0x242c697c16b1a5b 0x2a82698c4bd0bca) (w 0x26742e885a51a5e 0x34ac42e84bd1a62 0x1fc42181410dca 0x4a44258823028e)) (q (w 0x19be4ce866e8283 0x202a372c5bb0ba1 0x77c14d8d2b941a 0x4240708d2a9a5f) (w 0x19420e883b1a5e 0x77c68087270d06 0x19bc372852f108e 0x208c0a3883f00fe)))) (q (q (q (w 0x19be0a081291096 0x992686c4971a19 0x2a1c6804d2b8492 0x1dfa686c5391a1a) (w 0x2174314877f933a 0x212c0a0866f1a1a 0x208c0a3883f0252 0x16dc2ff82748253)) (q (w 0x3840a0cadd07fa 0x19be2108854828f 0xf6c494c5c11251 0x17a421e812e9a1b) (w 0x170406d8a60887b 0x32e2530c3db0bd3 0x4a442a807f18ea 0x34be094885519a6))) (q (q (w 0x24c2698c07911ad 0x89409782c30876 0x10f43028601054a 0x259a21ec5c108ea) (w 0x2e4070880b198e 0x1ef40ce8065020a 0x18ac42e82d30de2 0x215403f800f087a)) (q (w 0x34bc42188230252 0x10f609488551952 0x32a6094841f10a9 0x36c699c0650209) (w 0x1fc0d18ca91076 0x10f66978843087a 0x4ae21c84b70255 0x2f462e48bd10a25))))) (q (q (q (q (w 0x331430485a912f5 0x4c423e82a50562 0x3c21c84b70256 0x1fc21e883f125a) (w 0x34bc421812910aa 0x22ec49d884c80ff 0x6740d187bd0f3a 0xac625b892c8257)) (q (w 0x1fe094807f1991 0x13ca094c4391355 0xf6c498443d878a 0x32a63a385c89357) (w 0x3345b74cc59336 0x23cc4c9801296df 0x34be1ef83fe9993 0x33b269ac3db1249))) (q (q (w 0x2a8a676c84f0026 0xf141ab4d378966 0xc0c5b78cf09a73 0x34ee25d84f299e3) (w 0xb4c37887bd033a 0x4c31583bf10ba 0x31943cf8a1f063a 0x20fc65e885908ea)) (q (w 0x213c3ef83db07ba 0x32f442c4d3d908e 0x17144238d3d1632 0xc0a58cc82301c2) (w 0x32f601a897b019a 0x19419b8d391991 0x213c06e80cd0606 0x42a65eccbd1993)))) (q (q (q (w 0x180430484e904de 0x10642d78389070e 0x332419b8cbd0646 0x1942e1841f107e) (w 0x20ec06680dd0606 0x117c638426f9632 0x1e741378859173a 0xc1418480b901b2)) (q (w 0x2c6441d88470a7a 0x1ef4168899084df 0x31c629e8181033a 0x414032806b19e1) (w 0x208c638883b00fe 0x9be1378b19108e 0x2c6625684b319d9 0x10fa638c2d305f1))) (q (q (w 0x33b265ec4af0bd6 0x1a8a678c4bb0962 0x33bc3ce4d398da6 0x25e43ce4cef8346) (w 0x34fe220847b1a7b 0x1e742358cdf19d9 0x20ec69f844112f2 0x33b24bcc24919ea)) (q (w 0x33d62348cdf877e 0x1e743de8543166d 0xefc27981a3033a 0x2ae26a0c80b12f2) (w 0x20fc465c0f51196 0x12e425987bd10ba 0xc1c6a0848d0976 0x232a55cc80b0612)))))) (q (q (q (q (q (w 0x259a465c309060e 0xc0c032835f0a5e 0xc7405c80df019e 0x12c46768ce3078a) (w 0x9bc55c880b12f2 0x5b442e4ce39046 0x202c67187bd1196 0x232e246882304de)) (q (w 0xc242ed8c531189 0x343442c4c538616 0x1ef442e8ced18a6 0x20fc25b84b5095a) (w 0x202c124848d1196 0x232e411826f1572 0xe141fd85af0c01 0x268a629c5c10702))) (q (q (w 0x13ca4d1cced07ba 0x25e412483c50256 0x4ac686883e8257 0x232c65f88591346) (w 0x202c4bc807f1572 0x1052095c82304de 0x1ac1ab48cb87c2 0x33bc1f7896692f3)) (q (w 0x268c14e810a9347 0x202c095883b0b8e 0x9be663882304de 0x1d1c425899b1a01) (w 0x331c1f185c9124a 0x9bc032806b0606 0x20ec20f883f1046 0xc74570412b8256)))) (q (q (q (w 0x32d441f883b1016 0x1ef4168876f199a 0x18bc0ce885d10b2 0x9be27884f30c5a) (w 0x2ab4425899d14e5 0x34fa4cec5bf0536 0x20ec4ce880b0492 0x9bc4d1c47308f2)) (q (w 0x2ae60ce84ce84df 0xa6c65fc5bf0ba5 0x3334317899c999b 0x217465a8858933b) (w 0xbda671c62d0c5e 0x4fc41d89c5938a 0x133c2dd85d301fa 0xb44244816d10b2))) (q (q (w 0x6740d187bd0f3a 0x92467184f90302 0x9bc4d1899d1016 0x212a09fc36906ca) (w 0x5b6297854514b6 0x4ac42a813f1045 0x208c6808d12827f 0x14bc4cd812b10aa)) (q (w 0x21742448aca84df 0x266c18385311716 0x11ac69e44898492 0x33b465e899d8882) (w 0x19424d1ca1b0b06 0x212c4d1885d0bb6 0x216442382490912 0x16f42dd880b1076))))) (q (q (q (q (w 0x17442d385a90b7e 0x208c185830904de 0x4fc095885500fe 0x268c65a885c84df) (w 0x202c41d88590492 0x16a42df85bd0b76 0x1fc41185d10b4e 0x2e72244c12b10aa)) (q (w 0x17444d1c5bb1956 0x4ac42a84891096 0x12261378713027e 0x208c53389a90f79) (w 0x340439386ab1016 0x268c62c829b03be 0x9bc244852f0e26 0x2174411812b10aa))) (q (q (w 0x122468988231a52 0x1ef2137c12b10aa 0x2c6441f876f19e2 0x12245cc8a728913) (w 0x216440585db05a6 0x18b43178ce310ba 0x2154411813f04de 0x33c181413f8256)) (q (w 0x176c0b68a7284df 0x338c42e8ca11016 0x1744275862d09de 0x215441185f319e6) (w 0x26720b6c13f0256 0x10fc405883b0492 0x16942d485bf0b7a 0x1fc4118cdf02da)))) (q (q (q (w 0x5b609f812b10aa 0x337c244c5e710b5 0x18bc2dd813f19ea 0x4ac42a816d10b2) (w 0x1ef416f86f08257 0x33b425784b110ba 0x4ac58c83a3107e 0x4fc1e2813f1046)) (q (w 0x4fe14d85d28257 0x1c8438a8d151016 0x151442588471a02 0x5b62e8852f1046) (w 0x1c64277c53f1739 0x1dbe0b685bb108e 0x15743b7875f0bf5 0x16ec42c8451108e))) (q (q (w 0x16f441d812b1086 0x2d1417f416d82da 0x1c7405c86bf19a2 0x211c29f8d150dce) (w 0x202c37882490f7a 0x4ac42182d314e6 0x33fc42546e79046 0x18cc373852f0a8a)) (q (w 0x4ac421860d092e 0x2172373c82302da 0x15140b686e71a42 0x18a43bf88228de3) (w 0x212c0b686e710ba 0x13bc42346e78de2 0xcd468b8c1889df 0x37c13746f18a8a)))))))) (q (q (q (q (q (q (q (w 0x17cc67986f484df 0x16cc49246f59046 0x2174694884b0de2 0x213c37a88590c52) (w 0x1b9c41f816d1046 0x16f406d896882db 0x1bd60c882fa8dcf 0x108441f83db15ad)) (q (w 0x210c236847f19da 0x33740b688550256 0xc0a3b7c16d10aa 0x1fc20b80b7066e) (w 0x210c3b78cb880ff 0x1dbe0b688550256 0xffc19085ab00fd 0x1fe1ed876f07fa))) (q (q (w 0x37c067897b0605 0x20ec1ed807f0edf 0x215409588430846 0x4ac4218cd302da) (w 0x172203fc16d10aa 0x3844b4412b8a66 0x1dfe0c3878082db 0xd7a411c1910ea9)) (q (w 0x68c083499d877e 0x296e16382f89347 0x12d44f54acb8526 0x1dbc2004b458c56) (w 0x6343aa476f87b6 0x32860c287549733 0x32ae2dd86290ba5 0x2faa65ac28f00fd)))) (q (q (q (w 0x32d42db83fb0882 0x212c4cd851903ae 0x21645ce85450e26 0xc2c18283071956) (w 0x2fae2de852f108e 0x1c540a38d151015 0x2e2c092872110b2 0x16f42e98847060e)) (q (w 0x2fac42e84970a5e 0x344c20e883b14ba 0x19bc20e883b14ba 0x2fac14c866e97d7) (w 0x1c5467d466f80fe 0x21545f5c54119ae 0x1fc14a82991016 0x32e62d58ab0996b))) (q (q (w 0x25ec492826f0802 0x1fc211883b07b6 0x211c337883f196a 0x186c1d184cc997b) (w 0x24b419b835702e2 0x7c41f0806519b6 0x8d414485451562 0x1dba144c5d50ba6)) (q (w 0x20fc65e88550b7a 0x114c637476f8cde 0x35c68a879d0e36 0x42440583030172) (w 0x2ac41a5825304b6 0xc14184841712f6 0x31be2978cb500fe 0x16dc4d082890519))))) (q (q (q (q (w 0x13442ea8aad18de 0x21544238cb500fe 0x20ec337883f197a 0x249455842898ede) (w 0x32d414485a90b56 0x211c03f866f107e 0x1c643af8a5e8513 0x14bc42e85db173a)) (q (w 0x216442385d518b2 0xa64144884318ae 0x312c085466f80fe 0x110422f879d0346) (w 0x2164182830907e6 0x1dbe03f829918ae 0x1e725cec52f1739 0x2e406281070346))) (q (q (w 0x1bac03f82990ede 0x315c2e58b9d0e36 0x1fc14c82891086 0x16f441d85bf1016) (w 0x1c5c277466f8cde 0x21742ed8a5f0eba 0x216433785d70c5a 0x211c03f829918ae)) (q (w 0x2152277c2891086 0x1c72337c4ef198e 0xcd457346eb93e6 0x1dbe2db828c8e37) (w 0x13bc42a8beb108d 0x1d2438a8cd693e7 0x11d42e083fa973b 0x11d431588e497d7)))) (q (q (q (w 0x3842e282769897 0x1f842d4892498df 0xa3c57a810903e2 0x107c41f8cc918e6) (w 0x13bc42a82891086 0x27cc405829504a6 0x6f45d6428980fe 0x19bc144883b18de)) (q (w 0x27cc4058253052a 0xc1442384ef10aa 0x282a144c07f0616 0x3842e28a351616) (w 0x1fc129884f0fbe 0x2f0c1a38a9e89df 0x74a337cc730212 0x24d415889f3952a))) (q (q (w 0xdc33780cd1786 0x1fc129827b0512 0x16a457582728cdf 0x94c4bd89350562) (w 0xb401a810895d7 0x2f0e1a38108975b 0x2eb41818a9f019a 0x107c41f866f15d6)) (q (w 0xa2403f84ef1076 0xc0c5e18a9e89df 0x181a337c289175a 0x42c17a84e90546) (w 0x1e744768859068e 0x19bc13780cb1076 0x123458c83870712 0x1ba4163823510ba)))))) (q (q (q (q (q (w 0xa341478afd082a 0xc0c12d83e3153e 0x181e144807f175a 0x68c07583f712f5) (w 0x3c1448bad0216 0x1340278c788cdf 0x1e7433781088f3b 0x181e277807f0c0e)) (q (w 0x19be14787590521 0x1504425877917d9 0xc1418381d703da 0x2e4337807f0616) (w 0x19466d81090302 0x1d52337c07f108e 0x23b60c087598a86 0x20ec337826f020e))) (q (q (w 0x202c303883f083e 0x2e7442344ef89de 0x13bc14a880b0b92 0x422277c54300fe) (w 0x211c1a3826f196a 0x20ec1ed841712f6 0x210c2108423107e 0x1332137c28909de)) (q (w 0xc8c30d84ef86d2 0x42c52e85d702e2 0x10541a38345065e 0x96c1f18a9f051a) (w 0x1332191c299175a 0xa341b2861b02e2 0xf844d08c370ba6 0xd342d485b707b6)))) (q (q (q (w 0x25ec19b892d19b6 0x2eb4191830312ca 0x215414c82890fbe 0x9a2191c07f04de) (w 0x14640eb828f048e 0x1c743898a251336 0x3844058d15038a 0x211c084884b0172)) (q (w 0x297429783510a8a 0xc8c41f841d1076 0xa64144830b060e 0x210c03f826f10aa) (w 0x17541a2841684d3 0xb1c3b0884a8647 0x2684146830303da 0x176c19185b707c6))) (q (q (w 0x315c42c8c5910ba 0x215414c8bad04d2 0xc8e144807f04de 0xcd442585310249) (w 0x105c423885d091a 0xc8c2d48afd082a 0xa641348c5710b2 0x49603f826f10aa)) (q (w 0x202c42381d70d01 0x21642d585bf051e 0x215414c826918ae 0x1ef2191c07f04de) (w 0x217442589031a4a 0x3164556852f06a2 0x216414483230baa 0x9a4092883f18ae))))) (q (q (q (q (w 0x1fc13788550532 0x9a614c8a5c824b 0x79a137c7e10211 0x87c0e742898cee) (w 0x181e03483568647 0x4c00680170df5 0xb9c5b4466f90d6 0x33406e86fa8d03)) (q (w 0x10541a08c328ec3 0x2b44fa47bd8832 0xa0462282850592 0x1f862dd85d48fbf) (w 0x211e1bf842b06c5 0x1dd242cc3c11625 0x2f824b2c1930316 0x19124fac2110572))) (q (q (w 0x4ba575c0bf018e 0xf1400942ab8556 0xa8c1084b13877e 0x181430082251633) (w 0x8c322884696d3 0x98c2fc82650bee 0x2e761f08c48908f 0x26fa5d6c2ab02f1)) (q (w 0x37451a49bf8bb6 0x2e4e07b8b929787 0x162a5f0c68b0c86 0xcb25f6c23f075e) (w 0x1a845b64395872a 0x1ad417c4c3393b6 0x31263418b6c986f 0x30ea63cc29715e9)))) (q (q (q (w 0x1b7261dc1ab0fee 0xadc3a28275019a 0x16fc0d587f718f2 0x2bea65ac29704a6) (w 0x15cc1dd8cbd929e 0x315c3f58c810eee 0x7b43f98535035e 0x2d3c65a82f50fde)) (q (w 0xadc13a8805051e 0x94c0d587f718f2 0x28e461d85bf052e 0x2d3e14b8cbe8eef) (w 0x2a2261dc55d0a0d 0x28c45cb4c79858e 0x14bc3f7855d16da 0x1ddc4008a73172f))) (q (q (w 0x32d60c289908eef 0x14bc2e48c490ea1 0x29043a785c89893 0x1ddc62487fc998f) (w 0x332620f87e29893 0x334e06680dd0db9 0xbea66bcb530e91 0xa5457a4cdd830a)) (q (w 0x1b7463081f099bf 0xa540358065051e 0x305a671ccdf04a6 0x334c07080dd154a) (w 0x312412982950212 0x26740064ce399c6 0xf7c63986dd00d6 0x321c233847315ba))))))) (q (q (q (q (q (q (w 0x3846378a35192e 0x1fac3f182950b8a 0x338c3f38421083e 0x1ddc3fe82530fee) (w 0x3436e47779892 0x7d435089da933b 0x1640278ae7100a 0x7d60d681b1035e)) (q (w 0x1ef41d482090b15 0x12d45738b2f13d6 0x1c3bb81ab0c56 0x6bc4db89da8d43) (w 0x18bc2e949b78362 0x26dc4024c498ffa 0x6043da82d10d42 0x1f640fa810b1206))) (q (q (w 0x15043f741f58eee 0x276c46787470b92 0x1f640d881af0d43 0xea461549b78eee) (w 0x2b9c4f58b590f7a 0x26dc402862b096a 0x1c0fa829b0ffa 0xf8c4ce41f58356)) (q (w 0x1fdc5738afd0752 0x8f45b4847908d2 0x12d42f289eb16b2 0x26763fb81ab0c56) (w 0x20124dbc54316d9 0x1ff44ce86a18d42 0x1f640d881af0536 0x26760fa85c30eee)))) (q (q (q (w 0x28025b6c8cf1951 0x24ac13882750442 0x27ac5ac823d056e 0x1fdc0d5862b096a) (w 0x6c40d786a10b86 0x7d466987770fb2 0x170c4ce8c49133a 0x7d62db82768357)) (q (w 0x1f9c2e189091991 0x242662b87fd0356 0x2424350c62b0d41 0x6c40d78c570ffa) (w 0x1a82484c7770fb2 0x2652350c1b1035e 0x20143da87e3097a 0x233c4ed8a43083e))) (q (q (w 0x1ed60d881af0cf6 0x1b7600980170db9 0x1ff435087b5136d 0x6ac3f389090536) (w 0x174a0d5c7770fb2 0x17a350c29b0b86 0x2e1436e47b58cae 0xf6c68688f708da)) (q (w 0x108c3f387e302da 0x1fac2e187f70842 0x1a843fe88050356 0x1f9c69a87e282db) (w 0x1ff436ec4210846 0x1fde0d587eb0d42 0x24260d881af13b5 0xc543f785330a11))))) (q (q (q (q (w 0x108c3f387e315c2 0x242435187150842 0x6b40b687f70fe6 0x1fac3bb87d90366) (w 0x5b635087fd0356 0x1fca350c52f0ba9 0x1a8236ec6dd0a76 0x170c36e87fd0536)) (q (w 0x2012350c1ab0fd6 0x6c40d786291866 0x1fbc38a85088dbb 0x2b842e483150e92) (w 0x108421187e70fc6 0x6cc0d686dd0ffa 0x6ac3f587770fb2 0x14520b6c6a102da))) (q (q (w 0x1a9430941ab97c6 0x6ce2d78414835b 0x5b44008b970ba9 0x29720b6c29b0b7e) (w 0x33dc3fe46a18536 0x1a0c4db46a582da 0x5b43fe86a50ea2 0x157466b85c882db)) (q (w 0x1b761ef8b168d4b 0x15ba3bbc74919ed 0x1f8e1c887d9844e 0x315a3f3ca2504c5) (w 0x11f430247eb8532 0x1fde05c8a828fe7 0x1f540d881af13cd 0x13e20b6c7ef02da)))) (q (q (q (w 0x16a465c41af8746 0x290434d82628363 0x1fbe25a84f48fab 0x104a3fec3db1a0d) (w 0x2a1c5474801896a 0xc2e18584fe900b 0x25a227fc5bb1801 0x3843b049098b7a)) (q (w 0x25a62998b0e8ec3 0x2e1a4cac38318a5 0x15143f0499d8b8a 0x280629c8b5e936f) (w 0x1d6a541c5311715 0x5436e475b830a 0x2a1e2f28c2c8dbb 0x2cfa570c62b1681))) (q (q (w 0x152c3944b0f81c2 0x28560c88a148e53 0x51a58bc18b1879 0x14d45f241478b8a) (w 0x90c0ff8244967f 0x91629a8b668487 0x309a543c629150d 0xde42b34b418b8a)) (q (w 0xd6c01a8c168acf 0x281e27e8a0696bf 0x120c073840312d9 0x1f8c0ad496d8b82) (w 0x1f9e12487e68fc7 0x2d9e0ef853503ed 0x5b42a685610d11 0x2e2e31589ea970f)))))) (q (q (q (q (q (w 0x14225cbc3cb09f1 0x14525f1c267055e 0x9144424be59406 0x22545e34c019056) (w 0x3c00380ea978f 0x30260748c08984f 0x5f40bf8195025d 0x3bc1288284985b)) (q (w 0x312633881cc9867 0x31ba629c0cd020d 0x322607085c51912 0x297a64bc5850c4d) (w 0x2a6464d49fb93f6 0x14b42aa8a969533 0x274612489d0952f 0x27aa0d7c1af09e9))) (q (q (w 0x11f43044cb98c52 0x1d4e38a87529993 0x924603cc0705f1 0x88c58c4cd385a6) (w 0x251c0a981550476 0x11c07c422382f6 0x106207cc2830502 0x13c20c423b80aa)) (q (w 0x241e48385c89633 0x25724a5c94b0c2d 0x1424283837d0ac2 0xcd454e4cd782da) (w 0x181e1908606953b 0x30d600380631869 0x338e2f084a10c21 0x2572676c6d10659)))) (q (q (q (w 0x33be0b684a1094a 0x32678cc9f0ec5 0x2a42679c3c90786 0x5b409e4a9182da) (w 0x15fe0b6857e827b 0x2d5a3eec16d0fb9 0x5b431c4b5782da 0x160b680048c73)) (q (w 0x19121eac16d07a9 0x5b431e464582da 0x190e0b686428c7b 0x1a32345c16d0d15) (w 0x5b4344468d82da 0x19060b686408d13 0x25720fec16d03f9 0x5b4012495d82da))) (q (q (w 0x1f7e0b687de804b 0x2baa423c16d108d 0x5b45f04aeb82da 0x32c06b885682db) (w 0x28ec0c58a1897c3 0x59a67ac2d9093e 0x46467fc1650086 0x10c42664d0195d6)) (q (w 0xe9e20b83a71a27 0x21d41ed8a6d07fe 0x108c4324d158b82 0x108444c84d11a2a) (w 0x18340e28897038a 0xb6424f88c302ba 0x1adc4bb82630172 0x127c51d818b05f6))))) (q (q (q (q (w 0x1b5a68accf505b2 0x345e1db84250d9a 0x2be05680af02c9 0x32408c865f0cb5) (w 0x15341db86908233 0x62c0b4839f16c2 0x197e24f82d90c2e 0x212348c5c70849)) (q (w 0x18f432c86d70772 0x1bdc348840f008a 0x46409a84dd0cbe 0x5940b4822f073e) (w 0x1bbc011854d1192 0x2d84336818b015e 0x127c30a85e30c2e 0x15345b1408585b2))) (q (q (w 0x1b5c1cf8166845f 0x8bc26e8457026a 0x1534079863d0c8a 0x196c0648b610c2e) (w 0xb6424f818b015e 0x171c37b84250046 0x13741cc8d16845f 0x10c0b38119026a)) (q (w 0x214117863901e6 0x2bc01185c70a9a 0x185c5b0866d0316 0xb6424f86150bc6) (w 0xd8c3318d008087 0x31426e8399076e 0x178c2a6804307de 0x2bc30b8b610c2a)))) (q (q (q (w 0xb6424f818b0cda 0x1ad435e870b024a 0x33d416c818b05f6 0x28ec0c58a171a2a) (w 0x26da021c2d9093e 0x75c5bc40858532 0xb644c08042815f 0x14c40d540438316)) (q (w 0x194a079c4fd0ae6 0x4c39c41198c72 0x59e4448017001a 0x1452117c64506c5) (w 0xf8c20a439f8b3e 0x10960e282668773 0x56a32cc5b11361 0x4ba112c227044a))) (q (w 0x41205ac0b50876 0x82416142279632 0x314529443b83fe 0x197e468897708be) (w 0x22ea331c2e50c4d 0x1a4616882831276 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(18,3099395315889445421062),(33,69825498357791),(63,1491011),(66,139104932913335),(69,38884340957047103400135936313234882695),(74,67102983767833649421090950),(79,52292129844532700460974216),(81,1153061708313116883),(87,13208620927739778359397),(89,1098995421161300116),(90,116010960257179),(104,968373436358566035),(121,4685936921015491215398),(124,767606847874518221259964399634),(140,1193490186344906756),(144,9371806272641328963731),(145,9224371956933029240979),(146,67),(148,1153045214363123867),(149,206716307038309),(158,386578382959305069783817477890380000296977),(159,140754200461493),(160,636377653753746569048830156948),(163,9482765981703577469109),(164,2924865),(179,1008926177124515936),(182,421967749017640905964235237204143015870468),(199,106389051217826614903808017),(213,314470019275912684102266372134),(214,1400689311288770622),(215,1153045214430617760),(216,1103508366972879031),(217,16846143703),(230,10773348927599370608644),(231,98967590576260),(232,623995532539951397781544075412),(233,11544076420),(234,12080947332),(242,11437445226701466550279),(243,10847144912193109417990),(247,100067236438150),(248,126455515504774),(250,9002961468658854166676),(254,1769972931565568044),(267,1950118015299518476),(273,4746633559128831132593560606687380),(274,8744747577974843482260),(275,999917325514866823),(279,262470492037476332790507159556),(285,122060220457095),(289,1450128),(290,1612349146651205687),(300,8634116662475946909868),(303,9445746397715132317841),(308,136904768659639),(310,12685090981),(311,1098979476296319124),(312,846777897163456660),(317,104465954169013),(324,14647174191377277050886),(336,15385134030717125541914),(339,1130537659439448245),(341,981889732597473426),(343,2924853),(344,123709487833223),(345,75564874335441879278280861),(346,8633927506343123763357),(347,9335106447525834768546),(348,9335106447525364908189),(366,14093884496543291498527),(368,7748667831708851914846762539794462),(370,9408893424920318804130),(385,80273342496835),(389,224307217989731),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,124804368744580),(397,1459212463857246212),(401,98967120617604),(405,1468220762757849094),(406,1468229558850871302),(417,1035945575865442438),(433,15053020595190753755202),(435,923326993851793540),(437,932334193106534532),(439,986377388634980484),(441,119860593524899),(454,77380587633871627382005948),(458,1468229559052197894),(463,13208364209916566986790),(467,76775054691298201841582238),(476,14899929235),(490,262468981064678267941168398340),(510,120960574849172),(513,1130537661654278292),(530,1387164214124494868),(535,126035018123768025208995866),(537,9187550532977523703905),(541,103915929854108),(542,1013431976714674336),(580,9445872510600199495884),(584,119688342092277903713206338),(631,9371954918370355814558),(639,1148557009912430780),(640,1884387),(655,77380661420841874503745735),(691,114861087508177387602452557),(693,13429788191944442740780),(695,15906472108),(703,314470321470415540720478142508),(704,13503584176538181550126),(709,131407076245678),(710,139654017433774),(721,1945622115810689074),(756,139102516822173),(758,1148555905367113890),(760,1144052860663316666),(766,77682818980671849376399508),(771,959381083127947397),(773,1148536116574019782),(796,1751936540138848260),(797,136905640345637),(798,1787965337157812228),(799,9002857885867559002276),(800,1751958533056086060),(801,1823994134176776196),(802,1842008532686258180),(803,945855437886095507),(804,1878069770264682516),(805,169330361147412),(806,3514653),(807,176478864867408),(808,1860053722890649650),(810,3318025),(811,3350793),(812,1153060608667254963),(815,1878069769794920477),(816,3318043),(817,631424986680973997978596769954),(818,3416349),(819,227806659927749071908561387532),(820,139104663568468),(821,3547421),(822,3383583),(823,981901280825409620),(825,3252517),(827,3252519),(831,3449129),(832,77078245219249011094184093),(833,3547433),(834,1914089218280554508),(835,1891571220143702028),(836,1783483730447679532),(837,1819512527466643500),(838,1842030525603495980),(839,15237560078127449128986),(840,247725469376684054),(841,14499618272979467206722),(843,860216669241606164),(844,12349341841),(847,115154169283443240294711316),(848,136904768659637),(850,4612231011163683127332),(853,3547447),(854,14794766178158820032578),(855,14942340130748496445506),(857,129202415255684),(863,3547457),(864,3252549),(865,4612163455519736479776),(866,3252551),(867,3318085),(868,1603340298196131876),(870,3252569),(871,3318087),(873,1878068121400131634),(874,3318097),(875,14610298737421724516418),(876,3318105),(877,3318111),(878,117110337872019),(881,80273342496875),(882,140754468937960),(883,1121517267924459677),(884,123709488251039),(885,196269805174792),(887,3383639),(888,9187532518028922773686),(889,3514711),(890,175928370511901),(892,80273342496868),(893,954843394345042004),(894,1134987379439861884),(897,1143994578694602878),(898,963850593599782998),(900,13614134027244725207072),(901,3514721),(902,9002857885867424587923),(904,819735405523927094),(906,3416421),(907,3449189),(908,3481957),(909,140203236532439),(911,2941225),(913,3449191),(914,3481959),(916,307042076661112988414421516332),(918,1035908187637710950),(923,3481969),(924,1008886589873487968),(927,140754200363221),(928,810728206269186100),(929,657604719426961424),(930,1121499673590669445),(933,3121529),(934,12349530275),(937,126041880375620437686001684),(938,8121024544),(940,991264),(941,391843407708020765),(944,99515802632276),(946,1013431972687224913),(947,13134568226422339960885),(951,116011228922039),(955,3407993),(956,1878058225996693557),(959,572023680109109265),(960,572023680109117471),(974,968375087236456583),(975,9335065928322052685958),(986,1841981044291584004),(990,1040453574143000708),(991,711649014467035166),(1002,163281033904164),(1004,15906472077),(1006,762603103169222970812622077958),(1007,421967749342159458715783104809592705564676),(1008,139104932921528),(1009,8744747586221180690580),(1011,238047958835236),(1013,139104932864183),(1015,9445881507354093740192),(1017,77380587633871626576560285),(1019,120960573808661),(1022,1139534415213011092),(1024,1148541614467727558),(1026,1616862093402497118),(1030,1117012568181407864),(1041,66527433596957),(1042,68726255165472),(1054,563000534513221652),(1056,562996686222524445),(1058,107605761626497342771732516),(1059,4237560836368527143661732561939059442133909510),(1060,8389435445),(1062,1396163716932059167),(1064,9408893443614701092999),(1065,77380587633871627382128813),(1067,1116972980930379896),(1068,8781650092015765151889),(1069,9445872513900345000140),(1071,77380587606846180186284229),(1116,14130701413602044952646),(1117,175925551685661),(1118,1008923976489967670),(1119,123159665344633),(1120,123159664599125),(1121,1720444885033271358),(1122,14093884498192558907423),(1123,94569074237589),(1125,14899962071),(1126,3023205),(1127,3383607),(1128,3416445),(1129,1396149973036711983),(1130,1720444884832018494),(1131,544759509646406076895413289100),(1132,1860056471401062422),(1133,8302039248048467902494),(1134,9445872506202152935572),(1135,1396149973036736534),(1136,11437373172956055117855),(1137,1148557009912430812),(1138,9445881522748330311893),(1139,1144019320726470803),(1140,3383679),(1141,3137917),(1142,1319033),(1143,4686035992510107738141),(1144,14430101663),(1145,15101255887),(1146,1098995421160833157),(1147,118211795656837),(1148,3121521),(1149,37783433363966486458892368),(1150,981885336094474395),(1151,71334740735372763992096820),(1152,134702322122872),(1153,123707407458440),(1154,13208364209916567396422),(1155,25703686248),(1156,1121517267924459668),(1157,1148557009912316094),(1158,6715317457704702353462),(1159,9445881522748867182780),(1160,123705729646728),(1161,9408979012007419617453),(1162,1148557009912496360),(1163,73752739705359132359704672),(1164,3449141),(1165,2548021),(1166,1148519072331612319),(1167,3416405),(1168,2892097),(1169,2629941),(1170,15503909074),(1171,140754468937912),(1172,139102516822221),(1173,9445881522748867313852),(1174,14899929223),(1175,140202162249863),(1176,120960574963893),(1177,1720444884831944759),(1178,140202833797255),(1179,3137857),(1180,9408979022453115945148),(1181,2629943),(1182,571987392601571360),(1183,855771350912155790),(1184,279252316371288084),(1185,81919253839900),(1186,120960574922900),(1187,999886538988011662),(1188,1387138925356941332),(1189,4685968447862150398014),(1190,3023207),(1191,197369720012880),(1192,136905640345652),(1193,140202162569375),(1194,1116974629257904180),(1195,1134989028035821620),(1196,1143996227424780340),(1197,196270074167376),(1198,262470492037476332793191841836),(1199,1333122671084740646),(1200,968383332164452484),(1201,16443433158),(1202,86871083065377),(1203,544992733207896084),(1204,13208413748962578186278),(1205,1153060607593455764),(1206,1153060607123431581),(1207,140202162667679),(1208,87421711712392),(1209,1139527817807241364),(1210,127557107761288),(1211,3416373),(1212,114362498449541),(1213,14430126215),(1214,117111746961555),(1215,9334881264245931221140),(1217,29140413841428),(1218,14430027955),(1219,76473782561664169179316385),(1220,88521222914078),(1221,3449209),(1222,3088705),(1223,21542936680),(1224,66527433310240),(1225,123709756727431),(1226,1153060607123661005),(1227,123705595429000),(1228,123709488152735),(1229,3383655),(1230,990909030104211589),(1231,1720444882952871998),(1232,116010826260646),(1233,123707407442068),(1234,101167352037427),(1235,1153045210403151953),(1236,1153061707440586911),(1237,120960709206197),(1238,4686036005155767099454),(1239,9445872513899069612189),(1241,572025879065509920),(1242,12349366326),(1243,139104932913336),(1244,13208765030283403345958),(1245,55528894234644),(1246,210564866326636),(1247,1711437685778554909),(1248,117111746961556),(1249,1148548761293144223),(1250,3136225744847934586909),(1251,3407904),(1252,10738630801),(1253,2621601),(1254,117653515968549),(1255,169331569106994),(1256,4686035998005652791334),(1257,1121512867863625780),(1258,136901613240372),(1259,1121512867863625782),(1260,77682819061743790233108658),(1261,1396185707164614694),(1262,3121473),(1263,572025878327312416),(1264,563005484933038112),(1265,175930383532063),(1266,2531625),(1267,55528894382118),(1268,175930384064543),(1269,1153061709319880926),(1270,101165808459909),(1271,468408448657391624),(1272,2433056),(1273,1144019319786815620),(1274,5132053815798301307210009802981533),(1275,210565000568924),(1276,169328482099236),(1277,114861087508179586827198500),(1278,1121496924677243028),(1279,1139531116677685405),(1280,1612358492500041783),(1281,1396170314471628838),(1282,1396149973036736550),(1283,13134550211474074665013),(1284,76774980719648480066527374),(1285,628947293065874661473380483220),(1286,162734499340326),(1287,1396185707164639270),(1288,5132053807939250390002940544860292),(1289,100063947628598),(1290,563017030140674077),(1291,279252317310844960),(1292,279252317310812180),(1293,9408961004756541432034),(1294,176480005865580),(1295,1153060607929000084),(1296,208915598884909),(1297,1950092727203282982),(1298,3547445),(1299,114861087508179586827198532),(1300,176480005750876),(1301,1157562001888608356),(1302,9261364506677514371220),(1303,9408830389920510238877),(1304,2924841),(1305,229256563998821),(1306,9002839869819446468756),(1307,1121499673590669476),(1308,136901949841589),(1309,1720444882952634419),(1310,124833028428544996094173222),(1311,2810165),(1312,3481897),(1313,1396163716931960863),(1314,1153061709319880894),(1315,127552476291141),(1316,572025878327255072),(1317,9408965508355497320607),(1318,279253417023815712),(1319,66497856775239681491239059),(1320,208915598639155),(1322,7748434239113395339411),(1323,959367336615452819),(1324,169333045501972),(1325,2621631),(1326,136904768659640),(1327,208915598884965),(1328,139102651064477),(1329,101165741351060),(1330,12349243425),(1331,1396146124611698719),(1332,1720444884831887391),(1333,1711436586065633372),(1334,14899929301),(1335,113260906021007),(1336,170980568129567),(1337,16712007861),(1338,623995531322313148935049543828),(1339,4686036004056255488094),(1340,1720444885033271351),(1341,391843407708020756),(1342,279253416017133590),(1343,8302025743298779676831),(1344,196269805191204),(1345,1612358492500041798),(1346,1098996520874180756),(1347,9408979025203169960124),(1348,136901949841586),(1349,210564866326629),(1350,4686036000206823546911),(1351,1720444884832018526),(1352,2150128559605231334346751075393563),(1353,140754200207544),(1354,139650795937950),(1355,631419243840446821342454792354),(1356,4612172463818771496996),(1357,196271215165548),(1358,127008694296791),(1359,14430027923),(1360,9445881521098324426911),(1361,122060220784775),(1362,896317493198864519),(1363,139654017376430),(1364,66497856833789775383339156),(1365,4058770142157375029318),(1366,136905574113464),(1367,4058770142157375029286),(1368,8486470663287348846770),(1369,8486452634595120922758),(1370,101166278246535),(1371,9002839869819446362245),(1372,76775091584784699926102177),(1373,12617996332615759978518),(1374,196270208417896),(1375,13208422760010325221446),(1376,4564094339509986466144404324368526),(1377,1153045214430601376),(1378,1153060607928934560),(1379,9445746393866908729503),(1380,9445746396066401747101),(1381,175934142824614),(1382,9372081014208897974367),(1383,8597151127729606156466),(1384,12349341829),(1385,846777897163456669),(1386,8523224525002509770911),(1387,14430126287),(1388,1035944471051493460),(1389,1044962122310688903),(1390,117112082825397),(1391,4612235516962535080016),(1392,1148557008301629650),(1393,9445800442560800989344),(1394,4686036004056255397968),(1395,140202833797318),(1396,1040432681274720391),(1397,15089819494550180372486),(1398,1711436586065502237),(1399,1135011021691650204),(1400,1711436585125978141),(1401,77380661434325732129390767),(1402,101167352160431),(1403,572017632124321824),(1404,572013783833624608),(1405,13208364209916567396390),(1406,140202833797330),(1407,572013783363616799),(1408,101167352037439),(1409,101167351193639),(1410,1657394489109315687),(1411,1148555358832672879),(1412,9482639885311252005000),(1413,77077654905422054855901346),(1414,66497856797758229383905413),(1415,8117526758669507674244),(1416,208915733127260),(1417,1053966022494265479),(1418,5192928284428055190603983178080418),(1419,69826371133471),(1421,1153045214430232671),(1422,572025877991522335),(1423,4686036011753105244222),(1424,1720444885033402430),(1425,1720444885033213983),(1426,140200014946463),(1427,9297978755151536250903),(1428,633902377769191254640641196191),(1429,1351821),(1430,77077654905422054654574754),(1431,77380661434346623051677854),(1432,1035926878865449012),(1433,139650191056927),(1434,1396163716932083743),(1435,544992733207715869),(1436,139646433435753),(1437,100063679160374),(1438,116556353577044),(1439,38387453520386985663381559),(1440,8597151129379880214690),(1441,11400574283493642354724),(1442,1148557009174143191),(1443,1720444882952609847),(1444,1950157049103310870),(1445,7047444454062500708488),(1446,9002857885867424759941),(1447,140754199961781),(1448,279253416822439958),(1449,126035128867289459990429732),(1450,15906472101),(1451,262474420603587145679784525828),(1452,1153061709319749822),(1453,162738928943140),(1454,1098981675722277045),(1455,1044951675071275144),(1456,1720444883154198590),(1457,15053020599039849799746),(1458,16846086342),(1459,1333122121328943140),(1460,5192923331761572821935160869372066),(1461,24696938600),(1462,20871848040),(1463,118209647952019),(1464,1396149973036482579),(1465,207264921452552),(1466,2031721),(1467,9445881522746920779935),(1469,1148536116573946015),(1470,13208337187768711561271),(1471,13208337187768912887863),(1472,9003002017000365400221),(1473,1139527817807437981),(1474,140202162667727),(1475,14610321265866765189166),(1476,9150553449942234685560),(1477,1148557009174143198),(1478,886440029462144621684600930405),(1479,3547168),(1480,1396183508611162150),(1481,1396163716932059143),(1482,1144034165945630846),(1483,1153045214430232721),(1484,66527433039889),(1485,13134644787616139747396),(1486,140202431144134),(1487,25503432811),(1488,1711506411094007892),(1489,126035128849273411945013284),(1490,208915598639163),(1491,127008492937429),(1492,13208337187766832357414),(1493,940942028867007175288410570820),(1494,549711270947254738864305225870),(1495,9298163434072474353694),(1496,1459212464192790532),(1497,1396220891536703526),(1498,13134568226422474448964),(1499,210015244607582),(1500,210015244501051),(1501,134702322122836),(1502,1071984270166999255),(1503,8228216230858358964254),(1504,9445872513900345000045),(1505,9002839869819446468741),(1506,1040435979809603759),(1507,119860593524836),(1508,14430027871),(1509,13134824933800324931652),(1510,14429184071),(1511,1720444884026376251),(1512,4464607518978239905862),(1513,104465887019047),(1514,70730204196258027511496836),(1515,1153061709118554175),(1516,13134550210374361710597),(1517,981902380337037398),(1518,1950092727203184662),(1519,9335169515514481582200),(1520,1116979029250982008),(1521,257522057164172478927826354196),(1522,886458763938104537795170590758),(1523,463926291654434824),(1524,1860056473280430142),(1525,1139534415078768836),(1526,16040902799),(1527,14899929159),(1528,1121499673590669484),(1529,1616826354777767958),(1530,563017030878871584),(1531,122408425186410819356295234),(1532,10957834409676634619940),(1533,8228216247351033626654),(1534,15237582613717973393446),(1535,1153045214564941981),(1536,108207347366689597001867360),(1537,1098981675520925859),(1538,9297978721614351212598),(1539,34088551858198),(1540,7859209291242790887558),(1541,1711436585126035547),(1542,68726725247008),(1543,68725651120160),(1544,15503966423),(1545,118211594543263),(1546,1044949476047986823),(1547,1044951675071168644),(1548,8560329705973257519238),(1549,1616862088905768998),(1550,127557309087877),(1551,1044951675742814406),(1552,572008833413808150),(1553,140752589545631),(1554,463904850170871830),(1555,954862087519248519),(1556,3837386672181757607944),(1557,131407076245695),(1558,67103426624814251013980302),(1559,112713230590085),(1560,233653603762280),(1561,1396163716931960851),(1562,7822356348138817724551),(1563,3375166),(1564,1720444885033402462),(1565,13134644787616005505060),(1566,572017632325402655),(1567,24092590112),(1568,139654017458350),(1569,1468220762757849127),(1570,1396172513025081391),(1571,13208337187768711651407),(1572,14315123789751604518916),(1573,1148557009039925461),(1574,1153045214564835488),(1575,1153045213557817503),(1576,68010157747890537750462598),(1577,101167217770643),(1578,1616862093469212710),(1579,139104932864184),(1580,1148554810553540792),(1581,66800826099900788803485832),(1582,1035950524204638342),(1583,1121513419298078868),(1584,15503909011),(1585,101167217770629),(1586,1139534415078654100),(1587,9002839869819446362260),(1588,1720497661725851703),(1589,233653603729488),(1590,14021128846213060010052),(1591,959367887847833764),(1592,21475876919),(1593,828762948696703111),(1594,14430150791),(1595,828750302903672965),(1596,136901480038463),(1597,1657384043480358929),(1598,950348591616041092),(1599,128107534762121),(1600,101165741252743),(1601,1720444883556876350),(1602,13221855397),(1603,117111210213541),(1604,959367887847833732),(1605,9002839869819446263940),(1606,7859159753297432559764),(1607,1121496924476006559),(1608,14430150854),(1609,990909027553943700),(1610,1098999269787607236),(1611,9408965504507206680751),(1612,1616862093402554430),(1613,1603340847884836900),(1614,1098999269653364869),(1615,3547198),(1616,66527433056285),(1617,1121517267790217349),(1618,77380661294717441678770335),(1619,73751743860435318383739014),(1620,27649843304),(1621,140204713124024),(1622,139102516387973),(1623,9445746397716004937877),(1624,1396185707164639254),(1625,3407934),(1626,544992733677477917),(1627,120960574529669),(1628,1148557009912447198),(1629,1148554810553598177),(1630,4058752127208975368230),(1631,140754199969973),(1632,1013431976714305681),(1633,10738704517),(1634,24093073512),(1635,19932323944),(1636,76473782561670216627486877),(1637,4686035991409052614685),(1638,17181909173),(1639,76776087821558519753834656),(1640,10671521937),(1641,69822679785494),(1642,1148545463832297679),(1643,484579704875981214396874133141171615416356),(1644,140202162692255),(1645,12349341831),(1646,175926021447709),(1647,12282405039),(1648,4462669916623847844076646281920645),(1649,1720444884026613847),(1650,1387155418031472669),(1651,9445881514501254799550),(1652,1013430876867518624),(1653,1116992775226917012),(1654,1837524728295251974),(1655,2576128491667288936085707345477676),(1656,3121214),(1657,8634089656273022886021),(1659,3080313),(1660,176478394687538),(1661,27918278760),(1662,9408879933364501004454),(1663,86441664369572614550798343),(1665,9335178530960543547549),(1666,15906414764),(1667,1139534415078768788),(1668,16711999669),(1669,175928370454559),(1670,139102651064525),(1671,87970863521925),(1672,87971467501701),(1673,9371954918371362455710),(1676,990895282853224581),(1677,572024229194088480),(1678,15235473606),(1679,140754200461543),(1681,140754200354951),(1683,9445881521098660233422),(1685,169328482099220),(1686,633902378359523121837267746975),(1687,1098999269652856979),(1688,4462669916623847844076646281920657),(1689,10738630791),(1690,15503909077),(1691,123709488226439),(1692,1400686560898859058),(1693,8302025739450421870751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x232619080df07f9 0x154c2ac85c10c05 0x260607081068c07 0x26c636b86c50659) (w 0x2352529c1df1409 0x94c2dc4b198bb6 0x2fbe5f7851a96f3 0x7e267ac56512b9)) (q (w 0x7141354d0183be 0x19f44bb89f89a2b 0x2a042834d17838a 0x345e68b81f69503) (w 0x155c2ac83db0b71 0x7ea690c5c504a6 0x1f560e282490faa 0xef2676c64519d9))) (q (q (w 0x212440d4d258dbe 0x34f61ec86d29a53 0x1ba269fc0b912cd 0x6143c04d4187b6) (w 0x35164c585c89a87 0x30826a3c0531411 0x308624b80f50316 0xd601a80b1061d)) (q (w 0x41406b80cb061d 0xa5464440b18342 0x17043004d4984a6 0x28f26a5c5530ab2) (w 0x28f63a887470d56 0x10526a6c3db17d5 0x13243134d4f9342 0x12d43134d519162)))) (q (q (q (w 0x1f326a9c5550ab2 0xb1c16882d31aa2 0x22526a8c5550ab2 0x16ec48a4d558a66) (w 0x248e49182f8922b 0x9cc13b80d90589 0x356610782051aaf 0x345a6adc5ab0515)) (q (w 0x14d40ef8d17838a 0x357e036835c9abb 0x3586125824d16ad 0x1aac0ef8ba913b5) (w 0x2ea63a3899b0ea2 0x358e19586450da1 0x107c4354d658736 0x35a6210887a9acf))) (q (q (w 0x17a6b5c1c51129 0x60408541198232 0x35be14888329adb 0x17d26b8c6730d11) (w 0x35ba6b9c5dd0892 0x21aa6b7c2c705a6 0x2ea42e44d758846 0x35e60708d669aef)) (q (w 0x29b26bdc1810ea9 0x1546484d7d896a 0x15420b4d7f83e2 0x360e66289689b03) (w 0x25726c2c68d0e5d 0x1c7c57d4d878aee 0x2124456471f92be 0x36264678c3692bf))))) (q (q (q (q (w 0x22526c5c6e51159 0xa6c40d8d8d9092 0x176c2fb4d8b9b16 0x362e6c585d69b1f) (w 0x20cc40d8d5d1129 0x227c3f082990536 0x362c31788890866 0x294a3f0c5570aaa)) (q (w 0xb4c58c87710d56 0x22b45398d289b17 0x1d7a3f0c8950fc2 0x1b9c3d64c319862) (w 0x1104228845910d6 0x106402a8ab29b23 0x1c826c9cd4f082a 0x1e32519c5db1466))) (q (q (w 0x36560c081930d32 0x32fc2dd895f1035 0x2bda4afc8950ba6 0x32fe6b78d4f091a) (w 0x225442785490d85 0x120c16145499b2a 0x814301813f0c02 0x16f42a9820f0ab2)) (q (w 0x16dc2ff89308aa7 0xc846428c8904e2 0x20ca301c0e1028e 0x357438f8af71606) (w 0x125c2a986031036 0x22b465588b10ae6 0x10744358d950a92 0x151444f852f040a)))) (q (q (q (w 0x27822a4c7e1112a 0x231c13745539aa2 0x2fc412982c51ab2 0x209440d85531066) (w 0x83c10288ad1b22 0x21ec4af85cb112a 0x154e6ca87e10a92 0x180e6a88c3f1401)) (q (w 0x2be4559848d0475 0x94c16385b9051e 0x155c3fd85591472 0x75c65f4825913e) (w 0x20cc412881b0e3e 0x32ac45885730c06 0x257c2e58d950aa6 0x227c44a854910f6))) (q (q (w 0x15263f0852f0a8a 0x154e2b0855f12b9 0x34a22e5c5450fc1 0x316444a88ad0b7e) (w 0x180e2a488891956 0x15cc412cc3114bd 0x67456887bc909f 0x172c427889e918f)) (q (w 0x315c456855d0bb6 0x22243f0852f112a 0x152630188b10a92 0x1adc4bb89cf1129) (w 0x206c2e5c24905f2 0xb1c14c829b1066 0x15542ac88b10c42 0x180e3f085490b9e)))))) (q (q (q (q (q (w 0x297a3f0c2d31851 0x24dc17c484f99e2 0xb4c2e5495f9632 0xa6414d88331036) (w 0x30ea2a4c5490c06 0x18422e5c4fd038a 0x14622bec49b0afa 0x7040fd460396ae)) (q (w 0x71c18c85089633 0x78419489688633 0x2f3e1668bce97e3 0x30a634481dd0c79) (w 0x352a61dc5df0bed 0x176c5474c3f88ea 0x32fe48388c29913 0x165a678c0410c79))) (q (q (w 0xb34345437986f2 0x2afc46a4d2985ae 0x35664c0886a9a97 0x107c43580e104dd) (w 0xa542e185491152 0x2ad43594d6f84a6 0xf8c17a819d156e 0x21ec2dc828f04f6)) (q (w 0x83c10585591ade 0xa542e1860d0aae 0x1d442e4455984a6 0x2ade64f85491152) (w 0x15646b7c83305a6 0x30fc6b34559915a 0x40c06c812e987f 0x3c028804d02f2)))) (q (q (q (w 0xdc4107820b03e2 0x67420f8d58825f 0x1d1c4748b230f9a 0x152445485590b92) (w 0x231c0974371852a 0xa3c17a819d096e 0x94c1b8887b04f6 0x83c10587fb052a)) (q (w 0x327c3a8412f8c1a 0x35ba2acc5c906e3 0x35e4454412f825e 0x345444a4b238a92) (w 0x35ac0fd48958172 0x206c44a810500b2 0x17243a88a250d06 0x222409785491152))) (q (q (w 0x6743c087cc825f 0x22562a488a90302 0x4ba527c0cb149d 0x1f72097c889112a) (w 0x1ba244ac26b037e 0x1640fc4d598b52 0x6344c84d6783ae 0x22a43158c3e9ad7)) (q (w 0x359c1474c3f8a92 0x1d443418b230212 0xa542a488a90b92 0xd2c2934d6f84a6) (w 0x814680889f152e 0x155c10787fb0aaa 0x1d443418d6700b2 0x20cc2a488a90b92))))) (q (q (q (q (w 0x22ec3d642059ade 0x83e0ce81a30f9a 0x83c59182050209 0x1d4435f8d6f1066) (w 0x22c42a488a90b92 0x22b2102c889025e 0x222440d8c3f1b1a 0x816102812f1162)) (q (w 0x354c107c2c70ab1 0x81443d85491152 0x4be444812f1162 0x4bc2a485431151) (w 0x8162cc8514825f 0x25723fdc573151e 0x3dc31e4889888a 0x22a4210812e915b))) (q (q (w 0x34846ba48b18a92 0x21ec2a488a9025e 0x91c5e94a979162 0x2f4e06f81089647) (w 0x99435980b911e9 0x1ace12385ab04b6 0x28943598d7f0525 0xf6c4bd85c90ea2)) (q (w 0xb1c211886b1a6a 0x22c443d812f0416 0x15244548a971036 0x1432e420b956e) (w 0x36c668400581f2 0x1f343d6878d01f3 0xbec0c581910326 0x21ac2e487510d7e)))) (q (q (q (w 0x82c4198d510846 0x21ec09785491152 0xecc1ab420b9162 0x7143f3465d862a) (w 0x1e3612d8a548d67 0x18f23d6c19305fd 0x35a409747cd818e 0x227c5de85491152)) (q (w 0x22a4105852f1aaa 0x4be2aa85570a92 0x1abc105c1c10d15 0xe741cb85948a93) (w 0x15563158b58872f 0x1196356870108c9 0x1f122abc29504f5 0x6dc58546ad964a))) (q (q (w 0x4bc14a8253051e 0x7b406687388e03 0x1c041478bc3146a 0x2214447829504a6) (w 0x206e127868a8fcf 0x25fa419c0650df9 0x20aa435c0d9052a 0xa5414746ad8d5a)) (q (w 0xc9c0ed895c90f7 0x22a61448688913f 0x6e00d802303f5 0x21ea458c295106d) (w 0x69c3ba487b84a6 0x6fc13548f5833a 0xb762f182dc92ff 0x15a54bc57b0c2d))))))) (q (q (q (q (q (q (w 0x112436b4ab7810e 0xb543444bbd88b6 0x2d5c0fb4c3f8596 0xa7c3284d21824a) (w 0x16742fa429f8502 0x35462f38b948beb 0x2da6a9c19d0f29 0xdf42cb41218242)) (q (w 0x11941bf83789aab 0xc8e018832286f3 0xde61cb842b06f1 0x35565b18d5506c5) (w 0x34825abcb570a29 0x77c28d4d218496 0x16162c28b8a9acf 0x8425b8c0ef16e1))) (q (q (w 0x4bc0454211825e 0x96609782588117 0xad215cc12f0571 0x4bc17242b5825e) (w 0xade09782b685cb 0x282a594c12f1651 0x4bc58a4a0b825e 0x2c2e0978b0a962b)) (q (w 0x32596c12f1659 0x4bc009400d825e 0x5e09780168027 0x2f52428c12f10a1) (w 0x4bc5b44bd5825e 0x1bc609786f096d3 0x27d2589c12f1625 0x4bc67949f5825e)))) (q (q (q (w 0x88e097822299e7 0x1942097c12f0cc5 0x93c14f4651849e 0x198e10a81cc853f) (w 0x223a328c5df0ca1 0x1d02356c8130d5a 0xb3c3454d69801a 0x21ac0ca87ba9adf)) (q (w 0xe44112856e9aeb 0x1c42112c15b0c12 0x2c4c6bcc00d002e 0x36362b985949aff) (w 0x1bf26c8c06d1205 0x2c4c0068d95802e 0x8926cbc3c5077e 0x89615f85e50b86))) (q (q (w 0x2e52105c6430415 0x1cb26ccc3c5077e 0x366e00680170026 0x35a600b80131ad1) (w 0x2cba6cec2ef0421 0x2eb40be425584aa 0x4c6ca40938126 0x8ac15b4bad801a)) (q (w 0x156c2b0892b0d16 0x6d413b422b8b86 0x2fb40be4d958372 0x32961778ca49b3f) (w 0x2ca264bc2ef192d 0x354c3d24b29994a 0x66c3b94ca59312 0x6843ba4d53832a))))) (q (q (q (q (w 0x13d26a9cd530f2a 0x35c39c4da18c56 0x4741084da38196 0xae40ad815500ee) (w 0xba41718210823b 0x88e08d822285c7 0x1dca217c5dd085d 0x35e26d2c1a3034e)) (q (w 0x114c3d94d798026 0x36a62bb85949b4f 0x88a6d5c57b0c25 0x6743e34223802a) (w 0x12c425d8d689b5b 0x88611082109b5f 0x149a6d8c19d020d 0xc7c1ab4aa7954e))) (q (q (w 0x1cc3334db3878a 0x243a039c45d062e 0x18bc3f946678c52 0x243e235880c8fe7) (w 0x36d61e183c91019 0x17b610885ed0d01 0x3142340c4bb1019 0x24c42b4db7824e)) (q (w 0x20326dcc0cd01ba 0x15cc55f4dbb8986 0x2b4e15f8ad2957f 0x36f606c82b504e1) (w 0xe1427c8ab909e1 0x216c300836506d2 0x2a1c2b784fe9573 0x15dc0f185148adf)))) (q (q (q (w 0x33d62b18cf483c7 0x36fe235847b002d 0x16426e0c59919ad 0x189a6e1c5970732) (w 0x33442b45898b12 0x2e2e2c18b8a9b8b 0x243a09ec3ed0279 0x132c6dd43ed88f6)) (q (w 0x11a423c8d68921f 0x371e16b82f89b77 0xd6c1af83a10685 0x5f45f686269b93) (w 0x373608d88569b97 0x168a6e7c3c51019 0xc3a2d1caeb0616 0x11244ae4aeb954a))) (q (q (w 0x1640854dd188b6 0x375612d88569ba7 0x2032174c2e90525 0x12f46964dd7895e) (w 0xca4193822e9a5b 0x37662da852c845f 0xbe26edc3bb0b29 0x11e44064ddd8c9e)) (q (w 0x11a44064ddf88d2 0x378656284f5189e 0x20326f1cac51115 0x35ba6f2cc4f0962) (w 0x6746f04d6f8592 0xb646414de19116 0x37846f18de49bcf 0x22126f0c88b033a)))))) (q (q (q (q (q (w 0x1eca6f2c82f0fd6 0xb4c5294de9818a 0x20ba6f6c6ab1bd7 0x1a0c5b34def9a3e) (w 0x13f40e285070e3a 0xa7e467829e9be3 0x179431083ad16b1 0x313c2348d7e9be7)) (q (w 0x35e26bfc4f509ee 0x10c46bc4df58962 0x17942dd8605150e 0x37e651288949bef) (w 0x55a516cb2b1459 0xacc10847d98fb2 0x37ee0f688569657 0x37026fec4530f5d))) (q (q (w 0x185c30a857b0af2 0x19442b4dc185ba 0x38062a088829bff 0x7143538a4116cd) (w 0x266c47487fa96cf 0x2a9e55385289c07 0x5f40bb84b111f9 0xa4c0f48b2a91fb)) (q (w 0x381629b88909657 0x2caa703c67f03f5 0x1f44064b2b85c6 0x38260aa815b023e) (w 0x1ac6ff4e0b97be 0x294a706c11b1bff 0x38461698e0f96ce 0x1a6c2ad87191935)))) (q (q (q (w 0x385649b8a3a9c27 0x385e169893d05f6 0x185430882cd0afd 0xb9e1738d9c8aff) (w 0x174a6a8c1af1aa1 0x1dc46414d9d8532 0x1ccc2c84ded9bda 0x6bc2f38d9a9c33)) (q (w 0x386e0d18ab9158a 0x216a70ec58b1489 0x2b8e0d1860115c6 0x387e23e88a50bca) (w 0x68c55c8ac51aa1 0x11f470d4d5188fa 0x2af655e8c9a9c37 0x962696c19d1a59))) (q (q (w 0x32c396425985c6 0xa640838ad119b6 0x388e14c810a9c43 0x1a54133824d1a41) (w 0xa640834d218cf6 0x389e3bc8cb29c4b 0x20ac3dd819d1afd 0x1ee26bfc82b158a)) (q (w 0x38a616382d11542 0xefc25c89a9165d 0x15bc49c82031b76 0x6840854b2f8b76) (w 0x38b61c2885a9c57 0x3872717c1a309f1 0xa8c1614e1d9be6 0x38b671686009c63))))) (q (q (q (q (w 0x3392174c1e905d1 0x1ea46f28e338492 0x38d416989229c6b 0x11e46d74e359bca) (w 0x67431784f909ee 0x253e4a78d669b5f 0xb4416a8289187d 0x361e2ba8d868513)) (q (w 0x292e1768d9f1495 0x2e5a6cfcdd709e9 0x61c3d7878f08fa 0x38de4458181030a) (w 0x90a71cc1bf04c5 0x8a403281750142 0x382c03e8be102ae 0x139425d84b1101a))) (q (q (w 0x10fa03ec47d033a 0x8a44068e0b0286 0x13cc12183c5077e 0x16ac595807d1982) (w 0x6743ff8cc90b52 0x2f144fa415788fa 0x248c135417585c6 0x90e70a8a188453)) (q (w 0x27d63118df31bad 0x992595c2c7193d 0x1adc47489771476 0x9925e2c2f90d6a) (w 0x375e12482d31246 0x281a543c5bb150d 0x150c5b54a078a6a 0x38560d38cc09c17)))) (q (q (q (w 0xf523f9c5bb0fe5 0x14dc58243098612 0x38ee2de813e87ab 0x462680c53b1a01) (w 0xc1c6764119824a 0x172e29885ca99db 0x36da2f6c2b50bd9 0x16ec2b74db7801e)) (q (w 0x231e25b88c68adf 0x9524d8c3071361 0x3c049425584a6 0x33d62a58cf48127) (w 0x8ba2a9c54b0aa5 0x15346c3422f860e 0x36566ca8a0a9b0f 0x37c238fc5350e3d))) (q (q (w 0x14c455e4df18a6a 0x30c629c8c30957b 0x36e2183c307113d 0xc146aa489f86da) (w 0xde65b58378860b 0x1c3266bc6c919ad 0x2a4a386c5c3057e 0xdb40494d558c5e)) (q (w 0x88e06582228127 0xc1244fc0d9113d 0x18bc68f430596d6 0xa6c4db4db98b76) (w 0x38fe3928d669c7b 0x2bfa65ec1d71979 0xadc64787c5030a 0x2c6e0c08b1a95ff)))))))) (q (q (q (q (q (q (q (w 0x6ac3b8859f1445 0x220a0d5c5731906 0xa644158a239aba 0x223c48b88131956) (w 0x9aa720c5bb0be6 0x71423e86011c26 0x10ec6fb4e138bca 0xb1c4858df31c3a)) (q (w 0x1e6c3dd81851282 0x17940e28e131a5a 0x20e44048def1b72 0x37be3f5862f0b76) (w 0x22926fbc1df13cd 0x390e4108e139aba 0x387c3e4875b0f51 0x11f442d4e1f902e))) (q (q (w 0x6040c28ac50f32 0x290c46786b505ee 0x357471487b903be 0x390c2f28d2d1c3e) (w 0x37bc31785bb1b72 0x1b9631786e49bdf 0x34b440a8a7b0f8d 0x226c2f2862f1b72)) (q (w 0x39046f787eb105a 0xa642ea4def883a 0x32c42048bc49c3f 0x9241338695119e) (w 0x16ec70f882b05a6 0x41a720c1c5083a 0x390e4c48cdb1b46 0x23a438a83191a41)))) (q (q (q (w 0x348627e81c50ed2 0x8a2722c4a71bcd 0x75c1488e47858e 0x15cc415871f0532) (w 0x39042a288851aba 0x204c441841d038a 0x37bc3728e41883a 0x205c70d8e348dcb)) (q (w 0x36e4317860d0b76 0x2b146fa8d7e9c6b 0x1eec6bfc19d189e 0x2af42b08d211c8a) (w 0x71470888310ae6 0x2ae26fac7eb0c5e 0x2f7255cc5e708d2 0x2f760d587270812))) (q (q (w 0x2cc416981df048a 0x14bc71a8df51012 0x10742028db90dca 0x37d66f78e410fd6) (w 0x35fa48dc91b14a5 0x18bc2e84d7f82ba 0x1a9c2038e3e9c93 0x205452985731bda)) (q (w 0x14bc41682d31c6a 0x1fac20e84050dca 0x1b966f78e411bea 0x1c84143840b0a31) (w 0x2f745004def8d46 0x2f76169853503be 0x1e9412987ed15fd 0x19742ca4aff90d6))))) (q (q (q (q (w 0x266c38a87310a12 0xa3c0eb8afb0e42 0x33439c8aa500ca 0x18fc3a28275037a) (w 0x15cc2dd825315fe 0x13f414d8cab111e 0x20aa32ece3d110a 0x32ac447865d17ba)) (q (w 0x38f444285390536 0x197620e8883083a 0x1b96372829b18ae 0xa4a3a2c3870c01) (w 0x12c43404aff8b62 0x37d6032835c8d03 0x36c45688cdb1b89 0x5526e2c295033a))) (q (q (w 0xafc68c8d331b9a 0x5560ce80d908fa 0x385410482311581 0x316c050821b0482) (w 0x37442b8087014e 0x1b466883cb019a 0xefc0064ac1833a 0xe344954dcd878a)) (q (w 0x132c2c18858871b 0x24ac5ae82209c6b 0xa545798b1504e6 0x2bce29c81f68443) (w 0xd5a58acd850b01 0x96407f8be10672 0x1ffc2b683890fc6 0x1f42d8817484b3)))) (q (q (q (w 0x6743ff825902ae 0x1f634084e508fa 0x26c3b3802100bd 0x19542b086850b2e) (w 0x79c33a867903fa 0x2a0c50681fb008e 0x266c52087190e6e 0xb3416b86950d36)) (q (w 0x7145e289bb04d6 0x225c40e88a70a7e 0xb645e2409b916a 0x102c04d41758f9e) (w 0x20746eb86e50812 0x335a04dc6e5116a 0x82e29f83190416 0x16642f085e3112e))) (q (q (w 0x1adc47487151266 0xbfc2bc857b0d6a 0x3bc07b818d15ee 0x20d43d7878f05a6) (w 0x229c6e281551582 0x102420e888b10aa 0x139637288b50136 0xa3c06680dd1bf5)) (q (w 0x2bdc2b988a11416 0xa5443587af030a 0xb6407a883504a6 0x26c2e184e50f9e) (w 0x1b9445a87ff0812 0x9642d281568137 0x674279868100fa 0x1f640ab407d88fa)))))) (q (q (q (q (q (w 0xefc40685e7023e 0x11f40ce807d078a 0x55e5e2881c80fb 0x23c3c7818d1375) (w 0x11f46ef817d0f5e 0x75403e425989c2 0x24fa03ec19d1a32 0x14b4082823f028a)) (q (w 0x103c0fd832500b2 0x1a6c2da86ef1482 0x9ac17481e90d2a 0x14fc3ff807d0572) (w 0x5160ce881d038a 0x75c6178dd50525 0x28346138681064a 0x29046688e15081e))) (q (q (w 0x1a5434d878f0dde 0x1ebc4dd826b031a 0x7141e883e7028a 0x20740ce8de104b2) (w 0x516372841d1116 0xc1c1338a3f081d 0x34845478ce30b3a 0x1c7c55e85610abe)) (q (w 0xb340a288a10ae6 0x229c1e88157058e 0x71429f88b50136 0x20d40ba86e5103a) (w 0x516372881d116a 0x92446c869504cd 0x71445a809b028a 0x9620a2c6e5103a)))) (q (q (q (w 0x1a6a0abc1c51c8e 0x8a4135860f18d6 0x14fc0ab84f30766 0x674246881d038a) (w 0x378445a84a70f9e 0x222c0a284a70f9e 0x51637288b5083a 0x45402285990415)) (q (w 0x103c53482dd0222 0x23a438a816502d2 0x1ad435b866d0dde 0x2bdc17f85790af6) (w 0x1f3c0c284a705b2 0xf444358dc50f5e 0x10744458855114e 0x51437288b50136))) (q (q (w 0x26c46c8c36808b 0x22d4022883505a6 0x2d2437641118dca 0xc5401b83f304f2) (w 0x381a0abc06b06ae 0xbe413c86b9037a 0x215c082825700b2 0x24c44f833102ae)) (q (w 0x11042ff84eb1bbe 0x170c29f809b07a2 0x20d45ee88a105a6 0x37840ce848d008a) (w 0x44425387cf02aa 0x51420e888b116a 0x93c2a940938dca 0xa1c141859703b2))))) (q (q (q (q (w 0x1ad435d88cf0e6e 0x1e3c1d9818d05fe 0x1ebc0498e1509e6 0x12843e7819d02aa) (w 0x44424684a7094a 0x514022883505a6 0x107444588550a7e 0x225c37288b50136)) (q (w 0x246434340458dca 0x7144bf856100e2 0x250416389f480e3 0x1f3c2f28de31c6e) (w 0x714445862b1bc2 0xc9c09e8a068127 0x229c4508535120a 0x16c144409b90aa))) (q (q (w 0x14fc0388a0d03f6 0x18842b8809b0a1a 0x266c52087190c9a 0x1a6c34e82c705aa) (w 0x1cc13589410d2a 0x68c0d387af0f1e 0x229c1e880930302 0x18ac6f087cf0bca)) (q (w 0x71420e888b008a 0x6bc6cf40718dca 0x26e25c8c4c8127 0x18ac6f180931bbe) (w 0x1c444b40939116 0x882038c6e5103a 0x9e2088c5c304a6 0x2a040de827301fa)))) (q (q (q (w 0x22840ef84fd0a6a 0x9542ad8ddf1716 0x17944c3892b1272 0x26c209ec5c30c56) (w 0x103c0b481150106 0x22842c2848d02ca 0x1bbc52181dd03be 0xbdc35a866d119e)) (q (w 0xb4409e82b700e6 0xf44088883501ea 0x37843e787ff114e 0x68c3d781810c56) (w 0x11404981a70f1e 0x1c4372841d1116 0xbea022c6e5112e 0x2fcc50040718486))) (q (q (w 0x23a4722407383be 0x281c3d287131c86 0x220c6f28813018a 0x10741f8865d111e) (w 0x11413e8299010a 0x7ec3bc867c8107 0x16444181c50a7e 0x20ac07a8ca5020a)) (q (w 0x20ac05c8cd31026 0x204c062888f1026 0x20c20e83f10cba 0x10744454083808a) (w 0x15c412240838106 0x132c1778588822b 0x51651a8b0a827b 0x77c5038a311419))))))) (q (q (q (q (q (q (w 0x3674409882b1106 0x18a41f8865d122e 0x183420e888b0b76 0x20e02285f30106) (w 0x133a0aac29b18ad 0x13d42688d7f1572 0x55e23e81a3035e 0x2ae46a88bdd178d)) (q (w 0x6bc2028ac51c36 0x36e40ab847d0346 0x1fac2dd862f080a 0x2024062879a82af) (w 0x5a66f4882082cb 0x205c0bac0c50f51 0x205406287a683d3 0x1fac5ee81648443))) (q (q (w 0x16ec3178d1f03d2 0x1140ab81690442 0x11f457141578106 0x5a62dd85e50c5e) (w 0x10ec70e82a305e1 0x13fc2ad8df08453 0x7a46968229165e 0x8843f58d1f02ca)) (q (w 0x18bc0ab85e502d2 0x55402285bb0106 0x38dc4f141558106 0x1f3c5ba87790d6e) (w 0x24c45a88971bc2 0xba20abc4d10346 0xae4035885704b6 0x1ffc03e81051a66)))) (q (q (q (w 0x389a03ec1a308fa 0x1bac503416585b2 0x1f408288a100b2 0x68c44b881d038a) (w 0x5943e78ceb16ea 0x24c45a815716ea 0x3143d781a307e2 0x134402280b9103a)) (q (w 0x1f60aa88970106 0x1f8c0ad8a2d1991 0x68c15f847d0b86 0x1f404180450172) (w 0xa541298c6682af 0x5a6129826e82cb 0x170c41a81e9852a 0x190c11585048443))) (q (q (w 0x21340ee859f049e 0x1adc46787151486 0x20d416882f70d6a 0x1ffc42a88a70222) (w 0x13446f087cf112e 0x154c282411196ea 0x185416e85990bc2 0x15e42bd88e90e2a)) (q (w 0xbfc57b86b50d6e 0x44445a84a705b2 0x37843e7818516ea 0x215404184d107e2) (w 0x2f4061807d112e 0x1140aa81570f5e 0x15e42bd820a8187 0x3dc2cc85e10bc6))))) (q (q (q (q (w 0xb4c46c86150c2e 0x76410540f791d2 0xa1c2cf824f03ba 0x102425284a10506) (w 0x1adc467871501ee 0x2f416982f90d6a 0x30c31588b50442 0x225c03e81570f5e)) (q (w 0x229c04180450172 0x1a9a022c15510aa 0x1f1a03ec5970e6e 0x12c427a40838a82) (w 0xefc69d40bd88d2 0x3de20f80448187 0x44644d85331149 0x5563f885330fe9))) (q (q (w 0x1fc20abc53d1c09 0x25dc135420b8a7a 0xf7c52a4221838a 0x38644bb87528453) (w 0xf7c4b9422b8a7e 0x18c55b423f81a6 0xce01983fc8487 0x17042f2885311c9)) (q (w 0x7b419c824284ab 0x96616b8daa8487 0x5f2139c1d71349 0x2032151c4bb011e) (w 0x1e8216ec46d08fe 0x992174c47508fa 0x34c3a042f78496 0x13962a28a5c8943)))) (q (q (q (w 0x13fe0d789951ad1 0x23722c2c3390a55 0x17044b983fd10be 0xf746b445898906) (w 0x5b60df816c8c1f 0xf7c1ee8373061d 0xcc419c8321063a 0x15141ae835f07fe)) (q (w 0x2b6c0db83108c43 0xd1c2d983df0a52 0x18841ff83fd005a 0x9240b6402d8a8a) (w 0x183a0b6c27d00fe 0x6fc344434799aa 0x18e432d80c88c1f 0x65c08e4621824a))) (q (q (w 0x195622b895c823b 0x13e42ad83b30b2d 0x21c47e465d8c02 0x14b41d780568ceb) (w 0x37c39c43af867e 0x34ac3884679819e 0x1a1e04380a08d0b 0x1b961c083a50025)) (q (w 0x2112375c0b91a55 0x1fdc13546ed838a 0x38040e287538ef2 0x279413547d99106) (w 0x41c02c80b903f6 0x2c8c50647f78216 0x248c4e74845939e 0x217e12489ce90a7)))))) (q (q (q (q (q (w 0x9244fc0cf07fd 0x23f613588dd849a 0x11b4482c3dd07f5 0xf742dc49198b82) (w 0x248e0dc81bb06e6 0x24ae0ff820305e1 0x273a2b7ce310add 0xe241fe493f944a)) (q (w 0x17942e088e510b6 0xabe157826a92e7 0x3524632803718dd 0x26960708253052a) (w 0x26c6236847f02cd 0x278e23a80e112e5 0x3ec1ab83390621 0x14b207dc3df01be))) (q (q (w 0x27962c381eb067e 0xc424fac3bf09e1 0xb7c0394a2d86e6 0x38c421d8e1c80e7) (w 0x170449c82550296 0x24fc3934a3f88ea 0x295625c8b8a927f 0x596070819b02c9)) (q (w 0xffc08283df18f9 0x36c2418ac19192 0xb4c149882a95c7 0x338c3574b23858e) (w 0x2d260368356965f 0x2f025aec06d06bd 0x27940094b8b8bb2 0x2f0660187d693cb)))) (q (q (q (w 0x156c2c885711489 0x37cc4d848e591ca 0x1cdc17c82c711ca 0x17243a8874f0d7e) (w 0x108444784210a86 0x2a3c5c583d491cb 0x1d3c39b874711d2 0x3040f086449717)) (q (w 0x6fc4bf81f70176 0x16541bd83630e52 0x1a0c2b983d519c6 0x1d1c4748751144a) (w 0xdee2e4874f0e6e 0xb1c0b288451025 0x289463882f91056 0x1e1c3e286bf0d06))) (q (q (w 0x17240c681850ea2 0x5962e088830eaa 0x17cc5c584a506f5 0x150c0b24b8b8b92) (w 0x740e6416591ca 0x340434481f70ce6 0x2372339c57703be 0x273c3bc826b0abe)) (q (w 0x1c5451280f70dda 0x7ec506803f0e92 0x7142e487510d06 0x5943d248dd8a86) (w 0x220c46e881312da 0xa5450541658842 0x351439a48dd81c2 0x120c07382248e6b))))) (q (q (q (q (w 0x273c47e8778844b 0x36c1fe48e5838a 0xf1c1e08b9491fb 0x2fce0f6805697bb) (w 0x2b8a601c57319c5 0x3bc4564ae38b82 0x22b60ca8ae281df 0x51c571ca35190d)) (q (w 0x170414a80e118de 0x38450f414784a6 0x17944e5865c986f 0x31ae5e783068cbb) (w 0x13e2643c1a709e5 0x25cc4f18e2d147e 0x11d42e085e50c56 0x7431e8b8693c7))) (q (q (w 0xc5461981f7176a 0x77c68081e3053e 0x20ac60083fd079e 0x204c0a380e11262) (w 0x1aac27e88430fb2 0x1c543a88a250d06 0x1d1c4cd8bf10e92 0x108444185370b92)) (q (w 0xdf447247d982ca 0x1c540e28a071936 0x28fe0c6830086fb 0x30cc0fb801d0232) (w 0x51c41581df1a02 0x120c3d2837d1026 0x28944cd8bf10fb2 0x1d1c35f86ab0d06)))) (q (q (q (w 0x220c2e487510e92 0x10840b2853701ee 0x311c2cc8a8e828f 0x266c1bd8595094a) (w 0x1d3c39b874711d2 0x28ba1bdc5730b92 0x2c4c6fa437d87ba 0x2a0c3a083250fb3)) (q (w 0x30dc4ac80cf1572 0x170407b84051192 0x1cdc32e8a1f08ea 0x1d3c35f82211336) (w 0x17243a887490e8e 0x11d450f80b90b82 0x226c5c587a6945f 0x30dc4f180db102a))) (q (q (w 0x170450f8a2f1126 0x171c2a384750a6e 0xd0a4f1c147024a 0xd7c1ad83bf1626) (w 0x7ec18a80591232 0x31aa517c1c5140e 0x2bec67185610abe 0x208459883d51506)) (q (w 0x201c56043d59c16 0x2bec67183069573 0x2ae42b98a83059a 0x157c18082f90302) (w 0x319418a8bb50ac2 0x18ac23a85c101c2 0x1cdc7058a2f07aa 0x1a0c38a899b11d2))))))))) (q (q (q (q (q (q (q (q (w 0x1d243a3874f0d7e 0x14dc20285c90ea2 0x2b02183c1470c56 0xdec3d380db0346) (w 0x2f1a1bdc8930fe2 0x2c4c18e8df50666 0x24c45878c6507ba 0x23241bd881501c2)) (q (w 0x18ac18387f11136 0x17042f9812513c6 0x151c0a384750a6e 0x13c1aa41478b8e) (w 0xccc6cd430786be 0xf7418e8b131bea 0x1fd46838c650f3e 0x3454070881686f7))) (q (q (w 0x1d44512837b0172 0x171c2a388910b92 0x10840a388850a86 0x190c07781e4828f) (w 0x7961648d6f0d12 0xdee25380f511b1 0x23a454184071905 0x217c44143d59336)) (q (w 0x329411249e38842 0x60456042258f4a 0x28be2e085ff0602 0x16dc18a8bcb04f1) (w 0x182449883fd0ab6 0xbe25c3c0e10b82 0x63417f4b8b85a2 0x216416387871797)))) (q (q (q (w 0x160c19884cb0c4e 0x8945178b871362 0x204c0708b8b0f8a 0x289435f87ed13c6) (w 0x17243a487150ea2 0x223c0a385e51106 0xa22112c42102ca 0x221c37682f90ac2)) (q (w 0x7ec01f8a250d7e 0x220c3418a0d038a 0x1f1417688448513 0x289434188830512) (w 0x32843d242899056 0xa2440986ad10d6 0x1d4428682251056 0x51c2e487490e2a))) (q (q (w 0x18d2112c421111e 0x171c0b282250c1a 0x19720b2c4211c02 0x89623a85c10c56) (w 0x252405c8d7b1571 0x289444d8821038a 0x1a12144c5c90ea2 0x42c05c80cf00ca)) (q (w 0x197613e8d7b020e 0x6343a08c810ef5 0x2b0417f8799019e 0x1f5c3dc819d115a) (w 0xb4c1bd88c90cba 0x9f414e82250512 0x1d1c23a85c70b82 0x1cdc3a88a250d7e))))) (q (q (q (q (w 0x8960b285c90e9e 0x13e407e89b501f5 0x2b847168a1f07ee 0x11d42e085e50c56) (w 0x17046bd8ac081f7 0x2e468a428988ea 0x2084403828907ef 0x17243a88a251136)) (q (w 0xc543bc428981f6 0x1941d7465d98ca 0x2f1c37c882d03da 0xf7c1ee831d0cba) (w 0x23246838c650b66 0x289468a465d88ea 0x2252342c5c90ea2 0x1a1437c803b1b8e))) (q (q (w 0x197405c80cf1c16 0x1d3c39b86bf024a 0x289446482250512 0x11d42e487490ea2) (w 0x35a232ec14702ca 0xc740f68065075e 0x31943cf85b307ba 0x37621d7c7d71a0e)) (q (w 0xa4c0ce80c30b1a 0x1dec0c682ff058e 0x350c3dc82430122 0x7b4032833900ae) (w 0xebc06789430e82 0xa24464865d1012 0x1d4435f822501f6 0x51c23a80f70b92)))) (q (q (q (w 0xce43ec409182ca 0x3064198892281f7 0x16cc2d780fb161e 0x3ee464893107ba) (w 0x8963048b5504f1 0xa263cf89e5056d 0xeb43aa818109e5 0xa240db89230a5a)) (q (w 0x3ec1a2834d044a 0x16dc2d983dd063a 0x24c44d28c650b5e 0x11d40a385c101c2) (w 0x2462a181650122 0x285a07dc0ad0c41 0x256c64d41478322 0x237441a41658a6a))) (q (q (w 0xa2645a87ff05a6 0xd360c881930ee5 0xebe0c88cf90601 0x89232ec99f1b81) (w 0x16bc2db8d030712 0x39c15f8b8307fa 0x271a112c5c10906 0x1d6c41a46ed8ef2)) (q (w 0x21161d4858a8fb3 0x2bfc20d82390a46 0x106e31186250b5e 0xa5c12987f90289) (w 0x212444941458b7e 0x21ae14c8cab1156 0x21a4211871b110d 0x1b8a491c92507b6)))))) (q (q (q (q (q (w 0x1c045e180cd03da 0x94c2df814510f6 0x227414c886b1032 0x20c444e8923114e) (w 0x1b220a2c8af10f2 0x15442a581c51536 0x7c430d892c8e03 0x206443d8cdf1472)) (q (w 0x14d40d885d30e02 0x32ac455850d1126 0x1ac5e941b18532 0xa3412d86e30e03) (w 0x21ee29d8bd090d7 0x105c192854f0a9a 0x229c211886907b6 0x22bc41888790362))) (q (q (w 0x33743d541b1828a 0x2b4439381a30d7e 0x1f2c16386e30a3a 0x24741468aa503ae) (w 0xee42a7854d1a9e 0x16dc25a8ae7064a 0x21ec453451d95fa 0x2b9c192851d0532)) (q (w 0x1476418854f0a9a 0x221a3a5c74b0b91 0x22bc43c81b10a3a 0xbac4224145828a) (w 0x16a4311861f0826 0x12d43168c590b4a 0x152c2a885f68363 0x104a422c8d10a3b)))) (q (q (q (w 0x14bc5b5491d87b6 0xb1c24686169247 0x10624a4c2911a9e 0x2354246889d0a42) (w 0x256e2a685510c2e 0x28e440c8a0d1125 0x25240eb895b058e 0x1cf4398868311d2)) (q (w 0x15342dd8e1f1246 0x7145d1495b8532 0x224c4348721110e 0x2b44435851709d2) (w 0xc9429086e3113a 0x105420b8d810a5e 0x16dc12d85d31c3e 0x28e414688190b56))) (q (q (w 0x75c14c854f0a9a 0x152c4de861690d7 0x21ac163854d0aa2 0x145a4cfc95b1156) (w 0x14bc290889d1932 0x105419285a91c3e 0x15444cf848d0832 0xb1c0eb854f0a9a)) (q (w 0x145e4ad88ab10d6 0x145c4a488450ed1 0x153414c895b1156 0x1db439b8e0a8a2f) (w 0x2272290c48d176e 0x1064192833510f6 0x229c2a7854d0a42 0x104a28bc8310a2e))))) (q (q (q (q (w 0x14e455545218b52 0x21e428b81448a9f 0x145e2a28524828b 0x1372418ca5f1029) (w 0xcd440b449d893a 0xe5c40885390832 0x2d8c26e848d092a 0x2064092868d19ea)) (q (w 0x211416788d2908b 0x17ec5d2859d0bba 0x234439b870b0bf2 0x1adc35d86bd119e) (w 0x116460783010d6a 0x211614d89d50322 0xbe435b88d11061 0x18b441085db05a6))) (q (q (w 0x207c4ea88451026 0x30a2418c29b0f32 0x1a3c140886b83b2 0x233c09285f9026a) (w 0x70c0df88d10d6a 0x92413280bb04c6 0x1a3e17c86b712ee 0x1a3c2ef886b1409)) (q (w 0x1ad446781250176 0x98c0e181bf04ca 0xbe435b89770492 0x9244298b9f0f4e) (w 0x226417c86b711a2 0x1a3e418824910a6 0x1b5c5de844d0c41 0x220a43dc1250c7a)))) (q (q (q (w 0x32ec44688d39092 0x17362e685cf1062 0x22dc4adc8491135 0x20c434782d30b9a) (w 0x20dc424882c8b9b 0x173641882990b9a 0x17ea347cd8716ad 0xb444e2499f91a2)) (q (w 0x26f6129828e934b 0x278e2ae853f0b21 0x11a44f2c5e71c59 0x2a6e2dd8e2c945f) (w 0x1d52517c5c1145d 0x60407b88750a7a 0x2ae62a187809557 0x11a427a88cb1555))) (q (q (w 0x2a6c465887c9557 0x2aac07b84f10bce 0x27942784a9b88d2 0x35ec27a49e588d2) (w 0x28bc4f28669167a 0x279654d846909e2 0xbca517c5a916d1 0x6ec2dc42f3847a)) (q (w 0x1541494a9b8372 0x203c07b881080ab 0x21f402286689557 0x24407b86fa808b) (w 0x2d5e197841296ab 0x10924fac4b313e9 0x12cc5ab4b439686 0x2e0e2598c4c96af))))))) (q (q (q (q (q (q (w 0x2e1e5ed80f70cdd 0x104c5c5c5b30a59 0xdcc1868d4c977b 0x33cc3378013002e) (w 0x12cc12f466f8792 0x2f0e25689e484bf 0x258e5b289630c01 0x301a1bec46f06f9)) (q (w 0x12d42aa4bd19ade 0x29de2ae8a768aab 0x2da5e9c06d0ef5 0x104a5f8c3e304b6) (w 0x213a600c30f0622 0x1efa427c2d30bb6 0x1d62603c711166e 0x121a614c0190322))) (q (q (w 0x176466c85b907c2 0xc4c58885f90e06 0x1be2243c6fd0882 0x1d744c585c90a82) (w 0x134461482bf090e 0x262c67b4487870e 0x30de17d8c298d72 0x1bea623c2d10316)) (q (w 0x1efc24389ab0846 0x121e3888705188e 0x311e41480f7104d 0x15ae346872b0ad5) (w 0x2e843b18b2b0aad 0x16fc3f58c5910e2 0x904045472b8532 0x2a540d483650746)))) (q (q (q (w 0x186c1f08171099a 0x8ec6c0879d156a 0x16fc2e980d90ec2 0x94c1478af51472) (w 0xb94505408b8532 0x218451c808b146a 0x16fc12982990fca 0x1f94585408b8e56)) (q (w 0x94c14c85bf146a 0x16fc14c87e51416 0x125c07988649417 0x11644f088649657) (w 0x2cac438862910de 0x7b455a88670302 0x28e414782c703ae 0x2d3c50589430ec2))) (q (q (w 0x218c12982610532 0x1ad2045c08b0e56 0x2124432472b97d2 0x21bc2dd8e1e9417) (w 0x22c505880e9657 0x33d2595c5451656 0x21825d0c5df0bba 0x1a643c14be99b26)) (q (w 0x252c57b83bb0302 0x6fc1db856a8d33 0x1cc40fb85950b22 0x75c701871f0cf6) (w 0xb1c16682d70522 0x1a6629c88690d32 0x1a64246849717d1 0x32ac431887115b2))))) (q (q (q (q (w 0xa643f2886f0fd6 0x2cac433808b101e 0x22e045880f1416 0x1a6607b809110c5) (w 0xcd40db81bb0a51 0x12fc6b44b2b8fd2 0x2445554be9898a 0x269c4f04c4d9022)) (q (w 0x15743cc81851bba 0x31962b9872c934f 0x31ae0dd81b70a59 0x200c67cc8490fe1) (w 0x341e4bb885e9a07 0x77c29c8d170df1 0x1bc43a087110e5a 0x540dd829b0532))) (q (q (w 0x355a68bc0110016 0x6d40dc82010b7e 0x21243a04d19841a 0x348637c88031a32) (w 0x2c00a8d171956 0x212437c4d178022 0xa643788c649a5b 0x6ec008800b002a)) (q (w 0x544db8c649a77 0x1d02632c0110016 0x34826a2cd1919f2 0x345c4038d3b18ca) (w 0x3196008800b002a 0x1be41698a8b0c25 0x176c632874d0e22 0x345e008800b002a)))) (q (q (q (w 0x1cb416981ad14a5 0xa6437887410e22 0x6ec2ed8d170536 0x3194008800b002a) (w 0x235429c8204835b 0x1a9c35587250ee2 0x1cb468bc1df14a6 0x1d0438886f105a6)) (q (w 0x2c0dd829b0532 0x1c9a690c0150022 0xb4c69dc245193e 0x26dc38886f90e5a) (w 0x6b44018d210e9a 0x440058015100e 0xb1c70741ad98ca 0x1c4470e86f90e5a))) (q (q (w 0xa6c14c85450e82 0x5465589150c52 0x348610380110016 0x1cb437c893f0489) (w 0x1d0438886f10492 0x2c00a829b0532 0x200c6a281bb0022 0x5463281ad1a42)) (q (w 0x1d320d6c0110016 0x5449fc7110532 0x1d82632c0110016 0xa6c13b8d1901ee) (w 0x6d400881b90b7e 0x345a0d6c1ad0fd2 0x1d042b98c6505a6 0x540058011035a)))))) (q (q (q (q (q (w 0x28343f84c658ffe 0x1d0452986a71482 0x540ef87ff035a 0x387268bc0110016) (w 0xb1c6818d198c52 0x1c0c28682071a2e 0x1ffc0d6874118ca 0x24fc008800b002a)) (q (w 0x5400580110ffe 0x15143148aa6927f 0x81c0dd81b71a3e 0x1fd467c88030b76) (w 0x1ffc0d68741127e 0x6b6008800b002a 0x184a3a6c2950e99 0x1c4249fc5db120e))) (q (q (w 0x5416382d30526 0x6dc008800b0372 0x13d41c18372954f 0x18ac0d38bc309ee) (w 0x1be439a89e286e7 0x82c008800b002a 0x31964a987b68417 0xa4c381871105a2)) (q (w 0x6dc0dc82c7154e 0x4400a800b0e0a 0x2c6328704954f 0x1fb2632c011002a) (w 0xbfc0c582f10aaa 0x9f42e487510d7e 0x2d54382820d040e 0x57400880150016)))) (q (q (q (w 0xa4c30e841899f3 0x6e46328cf90e22 0x2d545538705036e 0x33e6008800b002a) (w 0x16341d6c3ad0831 0x2cac19a852f19f2 0x82c4018b550e0a 0x2c00a82070ae2)) (q (w 0x31aa105c7f50022 0x107c3f24b2b866a 0xff422085fa8fcb 0x1d243b088d118d7) (w 0x21242ae8cf70fae 0xd1420f86f90df6 0x2d5440185270a5a 0x1fd41058b2b0fd2))) (q (q (w 0x2c00a81bb036e 0x16468041bb8022 0x21343db8195020a 0x9e414a82c50e22) (w 0x6e41008c6f0b8a 0x2d540dd820d036a 0x82e00580150022 0x167410589cf0e81)) (q (w 0x1be41fe84410bf2 0x1d4451286830d56 0x5542e4874911a2 0x2d5440181bb0a1a) (w 0x82e00580150022 0x1c5410583151735 0x1be40aa85c90e92 0x2d5440181bb0a1a))))) (q (q (q (q (w 0x1f94008800b002a 0x1be40aa86848417 0x2e420f87610e82 0x540dd850d0416) (w 0x5560d680110016 0x82e18a850318d5 0x289437d89f918da 0x1d2446887150ea2)) (q (w 0x5400585330b92 0x2b2c38843458022 0x1afc0db81b9068a 0x2c29985c90ea2) (w 0x345405c8011002a 0x14cc2e48751144a 0x541978a10868b 0x170420b80110016))) (q (q (w 0x6ec1a288031a1a 0x2c38286fb07b6 0xd163f88011002a 0x1fb423a84770589) (w 0x2b7413c8295090e 0x1d8463785c51356 0x1bec1ed83450fae 0x8340da81b90402)) (q (w 0x4400580150e0a 0x121e29d8d76868b 0xea405a83730129 0x121c3818b4512de) (w 0x12dc0ce8419064a 0x14ec388820d180e 0x5400880190376 0x108c3f643738016)))) (q (q (q (w 0x80416283730a07 0xb2417c4201841a 0x157451085950ce6 0x17e422084f30766) (w 0x1a0c35f87f90bee 0x1cdc3a488d10ea2 0xb1629d85c90e9e 0xa0428c8325154d)) (q (w 0x12d4162859d0b32 0x266c3a886ab03be 0x1c1429d85c90e8e 0xb1600880150016) (w 0x68c1628c71100d 0x1d4435f84230fda 0x80415f88030b92 0x6d40dc82790a76))) (q (q (w 0x5541a287050376 0x2c38887d7035a 0x31920dac0150022 0x17e438185991372) (w 0x1d1c468899b1622 0x117c2e48b370e92 0xb1600880150016 0x5ec28c82c71405)) (q (w 0x1edc63284c9064a 0x4400a800b0e0a 0xbc42aa850286e7 0x1d1c4cd837302ba) (w 0x200c382820d040e 0x6ec1a28711058a 0x1724008800b002a 0x8342f28a9b016a)))))))) (q (q (q (q (q (q (q (w 0x1c4400c82c51006 0x2c00a81bb068a 0x2f3451e40b58022 0x77c16984870b92) (w 0x1c0c5b680b4840f 0x8045e080fd040e 0xd1438281bb03be 0x54008800b0e22)) (q (w 0x1c0a05ac7d701b2 0x1edc4688b1112de 0x117c2e48b370e92 0x642d485c31006) (w 0xd1438280d9016a 0x1c440dd87d70a76 0x2d600a80110016 0x77c4b48325082d))) (q (q (w 0x1be42e487471336 0x1c4405a81b50b52 0x4400580150e0a 0x6b40dd853b02aa) (w 0xa4a05ac7d70e9a 0x14ec0dc81b7041e 0x298c3db41b58376 0x314355879714ce)) (q (w 0x17244b387510172 0x171c14e81df0a76 0x1c4413083450376 0x54008800b036a) (w 0x4623d843c8017 0x92405f80c70009 0x55400580b4802b 0x2fc3e6400b835a)))) (q (q (q (w 0x2541d58178816b 0x11cc56140958832 0x31e2b98b16817f 0x144a0aac63510b5) (w 0x302a0d6c5151886 0x11dc1fe41b5888a 0x6e61c184f4836f 0x6ee52f88f913c5)) (q (w 0x14c42b985db1049 0x119c27a42018aba 0x83e1e58a7e840f 0x2c188830f082d) (w 0x14dc2b9893e858b 0xd1622485f885e3 0x18821b9c24916a1 0x1324600443d88a2))) (q (q (w 0x149411c858c888b 0x151460c44878a52 0x14964248bc68a07 0x34b437e8beb170d) (w 0xdac1628311061a 0x149e005836f06ce 0xb145c38d2d0df9 0x2c1b7836706d6)) (q (w 0x17d42cc8b428a67 0x14fc0e2869f14d6 0x317c05c86f90aba 0xc442de83fb0882) (w 0x14de299800b061a 0x92438889d91b39 0x2f1a339c313048e 0x120c00c8673075e))))) (q (q (q (q (w 0x16f41fd85370dfa 0x59c188830d0a66 0xdbc1b3836b0a4e 0x108442b45338016) (w 0x2f6c29381670a66 0xd9c1b5836f058a 0x2b7437d45278016 0x2f6c2938741083e)) (q (w 0xdac1b38311058a 0x14ce005836f061a 0x77c39685450a51 0x165a294c31303ae) (w 0x9146c3837786ee 0x1c9439b85050382 0x1a8c353871516a6 0x79229bc55d0606))) (q (q (w 0xb3c54081c1038e 0xc0c3718c330502 0x1cb429482c517b6 0xdac1b7827d0a06) (w 0xc4c005830f06ce 0x17742ef85370ce7 0x1be42ae859d0b32 0x203413e85030e5a)) (q (w 0xd9c1b5836f0a66 0x14de189800b061e 0x93c328840d0509 0x71c61986430d16) (w 0x146428383290382 0x1aac4cd87170aee 0x1d8c3ab875d1862 0x1cb429b84fd14d6)))) (q (q (q (w 0xc0c37185290a06 0x203437c855d061e 0x2f6c13e83130a66 0xdbc1b3836b058a) (w 0xecc5a4440d8016 0x59c63d85970e86 0xc3415385f118b2 0x1d0414b82530b72)) (q (w 0xd9c1b5836f0a4e 0xc4c005830f0622 0x1764535875f0e6e 0x103438882530b72) (w 0x14cc40686f90aba 0xdac1b783110626 0x149c3a0800b06ce 0x31642f8440d8be6))) (q (q (w 0x149c3a0829b054e 0xa9e005836f0be6 0x257435185df0da5 0x15dc2ba81c10ce6) (w 0xc0c3718aaf1502 0x112422d83d10aba 0xc4422083fb0df6 0x13f41628bdb081a)) (q (w 0xd9c1b5836f0df2 0x91c396800b061a 0xc4c2dc85030a52 0x11440b382a7061e) (w 0xc3418883fb0df6 0x2c1b7836706d6 0x2de4388840d0882 0x1bec2288167054e)))))) (q (q (q (q (q (w 0xc44186831307f6 0x2c1b3836b06de 0x103422085270e82 0x107c1fd86fa854f) (w 0x103422082a710ae 0xb145ed8311061a 0x2c1b3836b06de 0x1bf456e8b86854f)) (q (w 0xb14188830d054e 0x2c1b3836b06de 0x1bea153c5270e82 0x16fc2e28857083e) (w 0xdac1628bdb054e 0x1d04005836f06ce 0x14fc5e342a78a4e 0xd9c1b5836f054e))) (q (q (w 0x87455442a78016 0xc4e0c38b1c8607 0x30e2206c62b13c9 0x1a2a22dc3970af2) (w 0x164a293cd29152e 0x14a62ae8a6b11f2 0x14ce06680dd0e09 0xa9a29bc0e11919)) (q (w 0x2c4c00b8593801a 0x13e425785f1878a 0x19ce31684f5035e 0x307a342c0630d0d) (w 0x273a343c5450662 0x1a7e4bb88d114a2 0xc02369c1930601 0xf245ca46e3830e)))) (q (q (q (w 0xd4408446fb8786 0x16f471d8a730282 0x13b431941418536 0x14dc2db89310e0b) (w 0x38ec0a0829b1302 0xa6c38281068e5b 0x8746498e3b0282 0x208443889590e5a)) (q (w 0x77c27e8a808283 0x5060a088b4843b 0xca382c03703a9 0xac0844033806e) (w 0x9840ea80df0e5b 0x75613081d48e87 0xf323a6c4c11195 0xd7c1988bdd0706))) (q (q (w 0x13442e7835b1b92 0x10041ed83dd000e 0x226a3cbc0df0b7a 0x20e43cb8d1f1c26) (w 0xdc01985bd0532 0xde3a181d50056 0x11d43a1c03303a9 0x13da3cbc037111e)) (q (w 0xac08685cd1b32 0x2e5425d81d501be 0x1d0c239846708ee 0x233c42687d3033a) (w 0x9243cb89f90d2a 0x75601b888f037a 0x37c0158b090065 0xfec54a876e8e87))))) (q (q (q (q (w 0x73c3fb84ed033a 0xa6429787050e86 0x6f441c8d9d04d2 0xdc44782610b7a) (w 0x25dc5998cb28e0b 0xf6c37489f90fa6 0x1c1413e81d51102 0x22d40de8037111e)) (q (w 0x9aa01bc8710282 0xea41d641418172 0x1204237800c83ab 0x249408885c88753) (w 0x13f428487150e92 0x6f449288a50222 0x21c418a889b07b6 0x1a9445b4111806e))) (q (q (w 0xff420084410b82 0x28940a08958875b 0x6f41d685c90ea2 0x44459c889b07b6) (w 0xd62088c871006e 0x17ea0a0c33900c6 0x11dc64943598aca 0x14260328702875b)) (q (w 0x1722374c759006d 0xb1c6ad470596e6 0x88e0ca82228e87 0x11dc1d681a30605) (w 0x220406d8421111e 0xde01b88710222 0x28410c80310101 0x2e5437d808f014e)))) (q (q (q (w 0x27a018c47308ce 0x1c0c19181cf010e 0xcc08280cf01c2 0x1f4c447806d0062) (w 0x6340c281910f26 0x60443880370f66 0x12b446540318dd2 0x20614b85d4806f)) (q (w 0x1eca04fc0b90d2d 0x11bc1ff411181b6 0x6de06d81b6839f 0x184a10cc47709e5) (w 0x23a443d8a79073a 0x1ad401180bb008e 0x285c50c8b5108c2 0x92449e8a4905f6))) (q (q (w 0x21c214bc2d30bb6 0x2232181c86318b2 0x22da191ccab18b2 0xc0c191888f1aaa) (w 0xe764dd88988607 0x37c0678cdb0df9 0x6041ce43ad9aaa 0xf9c4ab80b9075a)) (q (w 0x214c44c43ad9aaa 0xc0c230c2d30492 0x1a5e6aa84d107ce 0xffc4f781d71341) (w 0x389408484ed00b2 0xb6470f852f1b3a 0x61426883e70606 0x268c3d88db10fa2))))))) (w 0x355434b8837075a 0x13b41a8810c8607 0x86c3ff15ba 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,51509329287318229683920250671667920900),(5,163),(6,119860593524869),(8,1013431975707672733),(9,119860593524871),(10,51509329334361160360861263422269071366),(11,119860593524883),(12,702641815212294172),(13,162734700404741),(18,3099395315889445421062),(22,75264635322571110884180116),(24,139649050722388),(25,120960574595205),(26,7342691439533838475398),(27,15101288663),(33,69825498357791),(34,1139547061610004600),(42,896320791733747847),(56,4685896367175616430100),(57,4685936921012873715734),(62,170981306728528),(63,1491011),(64,1121530463204597941),(65,86869539627038),(66,139104932913335),(69,136903426236500),(72,139102516093015),(73,9408979024647776305248),(74,67103315809226976193020038),(77,1153061707440578720),(79,860269446001213472),(81,1153061708313116883),(87,13208620927739778359397),(88,7342533810797430243462),(89,1098995421161300116),(90,14647097636781151133702),(94,9445872500154771439775),(95,1153045213960839328),(97,1013430876330262687),(99,69825901371423),(104,968373436358566035),(119,14647106643980540108804),(121,4685936921015491215398),(123,16979255381),(124,117108659953809),(125,3099179117818564100100),(134,5213183453305881551296094778335380),(136,1144031413340717084),(138,1612420065151197239),(140,81073589989720068),(142,626464157218677831915835392145),(144,628937015609960920239196766355),(145,9224371956933029240979),(146,67),(148,1153045214363123867),(149,206716307038309),(151,77078245444448234050519202),(158,1148555357825917087),(159,140754200461493),(160,8560329696077518348423),(162,7181353014),(163,3578947602616963858461),(164,2924865),(170,628950013739552868661871739084),(171,15436030057),(178,486445391383494692),(179,1008926177124515936),(180,1098979476430561428),(182,51509734987502575441508606129532452868),(186,8486204891529061244949),(199,106389051217826614903808017),(213,38387232159454250710523942),(214,886463599641382996314285588558),(215,1153045214430617760),(216,77078208514932941027475639),(217,16846143703),(218,1711436585126076507),(219,123709353918621),(220,9445746397715266904224),(221,68727664918629),(230,10773348927599370608644),(231,9002997513400737833108),(232,623995532539951397781544075412),(233,11544076420),(234,16040779983),(241,13208337187768711438383),(242,3456759802611396243639982158753626492445540356),(243,10847144912193109417990),(244,134152700993684),(247,100067236438150),(248,126455515504774),(250,9002961468658854166676),(254,1769972931565568044),(256,69827377815653),(258,13208422760010325221414),(259,9445746397715938058400),(261,114855811842966642972205093),(263,8302025743295558443153),(264,102266259734690),(267,1950118015299518476),(268,8302034749398522790045),(270,3984965150914136956964),(272,229254952820756),(273,999920074226901139),(274,139102516584605),(275,999917325514866823),(276,7859114703555652649107),(277,495455339417083924),(279,262474421489161483201370275844),(285,122060220457095),(287,139102516387987),(289,1040432129908023431),(290,1612349146651205687),(298,9445881522747256512685),(300,210015244730415),(303,9445746393866841620625),(308,136904768659639),(310,12685090981),(311,1098979476296319124),(312,846777897163456660),(313,101167351095335),(317,104465954169013),(324,76775940229584931745890367),(331,38388006936194704312893469),(335,15237452002731508555814),(336,15385134030717125541914),(337,8301967182756507279505),(339,9798992004),(341,981889732597473426),(343,196266382622740),(344,123709487833223),(345,75564874335441879278280861),(346,851279847053607069),(347,1139514621721690274),(348,1139514621251829917),(354,118207298977924),(366,9335169515514951745656),(368,7748667831708851914846762539794462),(369,860288145685758111),(370,1148522920622260386),(371,1148522919883980959),(372,1139534415614607388),(376,572025880273805374),(377,1144045709810942134),(379,169328750534676),(385,75264635295545662882414645),(386,123324010872758119650934853),(387,127557309071495),(388,32039670540121858879045636),(389,224307217989731),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,572025877991514129),(396,13134550210374361849861),(397,1459212463857246212),(401,9408961008051854213216),(405,1468220762757849094),(406,1468229558850871302),(417,1035945575865442438),(418,1711436586065551445),(419,5172588922933209345002986626514996),(422,85771571437601),(428,208915598639149),(433,15053020595190753755202),(435,923326993851793540),(437,932334193106534532),(439,986377388634980484),(440,3088446),(441,279253417023766550),(443,1657384043480195141),(444,911161349451803100959029608476),(445,1860056470931300383),(446,1148538315798208669),(454,77380661434362020106969276),(458,1468229559052197894),(459,202317119610959),(462,1134975279375319060),(463,13208364209916566986790),(467,76775054691298201841582238),(468,995412629462950021),(471,454916892235546653),(476,14899929235),(490,15237582618668393226302),(502,9150598491985956544632),(507,169334790725685),(510,120960574849172),(513,1130537661654278292),(518,1148557008301703387),(525,9445881505704490549431),(530,1387164214124494868),(535,126035128804232467466305562),(537,9187550532977523703905),(541,103915929854108),(542,309514329703691233527890755588),(546,77076953830054865602134148),(557,14094969866804347600975),(560,1134976933407678517),(562,2515281263158786803703400460992540),(579,9371990951566763475142),(580,9445872510600199495884),(584,119688342092277903713206338),(590,106389051208812818512216095),(592,64381941429492603098791988),(626,136904701550776),(631,9371954918370355814558),(639,42540427871886548447778810661801558068),(640,1884387),(641,9187519004479382274182),(644,1143994578895929470),(651,1121527164602958022),(654,25502392427),(655,77380661420841874503745735),(656,134705074331846),(658,981897982155661365),(659,122115601665565293843791916),(660,4612235518061845381200),(665,963869836059918422),(667,959370087072440498),(676,2150185509078721687468452836917285),(679,495455339551670342),(681,32946955232168386186657838),(682,1148557008301646014),(683,12752183477),(684,8121024574),(691,114861087508177387602452557),(693,307042076882518952194490089516),(695,77078356174435229577347228),(702,14093884496543895789647),(703,7748194942240954539450896461873196),(704,13503584176538181550126),(706,1071984270166507655),(708,1153060607123234964),(709,131407076245678),(710,139654017433774),(713,981897982155833478),(721,588028202835370778104799794103038349844486),(741,1603350193733673013),(742,9482761497894420971616),(756,139102516822173),(758,77075699505508196780597405),(760,123709689569486),(762,1711436585126035507),(766,77682818980671849376399508),(769,487301963811353673864000347711182460829700),(771,959381083127947397),(773,1148536116574019782),(775,14610298719827860504613),(784,3099179116718851145732),(796,1751936540138848260),(797,136905640345637),(798,1787965337157812228),(799,9002857885867559002276),(800,1751958533056086060),(801,1823994134176776196),(802,1842008532686258180),(803,945855437886095507),(804,1878069770264682516),(805,169330361147412),(806,3514653),(807,176478864867408),(808,15237573608719084118071),(810,17614238568165740544017971682778382365),(811,3350793),(812,1153060608667254963),(814,520010609877134895316269239687404719472671),(815,1878069769794920477),(816,3318043),(817,10773389486384832880644),(818,3416349),(819,9408979025203170083004),(820,139104663568468),(821,3547421),(822,3383583),(823,626465669999504546960073957460),(825,1148554809278431392),(826,4564012633351515192303627992703111),(827,3252519),(828,1008923424519667808),(831,3449129),(832,9150598493085333971064),(833,3547433),(834,7674566198024459092103),(835,9187518996783472173260),(836,1783483730447679532),(837,1819512527466643500),(838,1842030525603495980),(839,3991977687542609296299935846518997834526769156),(840,247725469376684054),(841,14499618272979467206722),(844,1139533859148005463),(847,1878069770868981813),(848,136904768659637),(850,4612231011163683127332),(853,3547447),(854,8264708851355110244382),(855,14942340130748496445506),(857,238051045859381),(863,3547457),(864,3252549),(865,4612163455519736479776),(866,3252551),(867,3318085),(868,1603340298196131876),(870,3252569),(871,3318087),(873,21475631121),(874,3318097),(875,14610298737421724516418),(876,3318105),(877,3318111),(878,117110337872019),(881,21475090449),(882,1076480171736342663),(883,1121517267924459677),(885,169334790348853),(886,468429891147571232),(887,3383639),(888,1121523315976626358),(889,3514711),(890,175928370511901),(892,80273342496868),(893,9371959419221404950654),(894,1134987379439861884),(896,14295695493),(897,1143994578694602878),(898,66527433097224),(900,13614134027244725207072),(901,3514721),(902,1139511872942481555),(904,819735405523927094),(906,3416421),(907,3449189),(908,3481957),(909,140203236532439),(911,495452590638014502),(913,3449191),(914,3481959),(916,307042076661112988414421516332),(917,1445725307562344510),(918,101166143930501),(922,24764162152),(923,3481969),(924,1008886589873487968),(927,140754200363221),(928,810728206269186100),(929,1103483076057808959),(930,77380587633871627314897093),(933,25569468520),(934,14698602655),(937,1032535088169644192046537678884),(938,8121024544),(940,991264),(941,391843407708020765),(944,99515802632276),(946,1013431972687224913),(947,13134568226422339960885),(955,3407993),(956,1878058225996693557),(959,572023680109109265),(960,572023680109117471),(966,7748456757111532191891),(974,968375087236456583),(975,9335065928322052685958),(982,175928370511889),(986,1841981044291584004),(990,1040453574143000708),(991,711649014467035166),(1002,468429890275155976),(1004,74960115971429626705862685),(1006,762603103169222970812622077958),(1007,421967749342159458715783104809592705564676),(1008,4685941425712012722184),(1009,8744747586221180690580),(1011,73752739962095647603867744),(1013,139104932864183),(1015,9445881507354093740192),(1017,9335178538108174434461),(1019,828750299346149412),(1021,115465624213968196417077286),(1022,1139534415213011092),(1024,1148541614467727558),(1026,1616862093402497118),(1030,1117012568181407864),(1037,14905446623357811671084),(1041,66527433596957),(1048,9482761497894420971572),(1049,1134987379641188476),(1054,563000534513221652),(1056,562996686222524445),(1058,9187311783364406968349),(1059,4237560836368527143661732561939059442133909510),(1060,8389435445),(1062,1396163716932059167),(1063,69827377799223),(1064,1148541615004549255),(1065,55529498386482),(1067,1116972980930379896),(1068,8781650092015765151889),(1069,9445872513900345000140),(1071,169331569123381),(1077,262463237744594294381683556356),(1092,20771337609745775615891122542405337132),(1098,93091199117336788429078534),(1103,1098999269653364883),(1108,262474118076966323544475885574),(1110,1139527814586032285),(1112,1135008823070654518),(1116,14130701413602044952646),(1117,175925551685661),(1118,1008923976489967670),(1119,123159665344633),(1120,123159664599125),(1121,1720444885033271358),(1122,14093884498192558907423),(1123,8523409190179820552351),(1124,14765695109),(1125,14899962071),(1126,3023205),(1127,3383607),(1128,3416445),(1129,123153691705397),(1130,1720444884832018494),(1131,544759509646406076895413289100),(1132,1860056471401062422),(1133,8302039248048467902494),(1134,9372044984863801385122),(1135,1396149973036736534),(1136,11437373172956055117855),(1137,1148557009912430812),(1138,1032535083889495152790862209030),(1139,1144019320726470803),(1140,3383679),(1141,3137917),(1142,1319033),(1143,4686035992510107738141),(1144,14430101663),(1145,15101255887),(1146,123705862897680),(1147,118211795656837),(1149,37783433363966486458892368),(1150,120960574849181),(1151,71334740735372763992096820),(1152,134702322122872),(1153,123707407458440),(1154,1098999270056042692),(1155,25703686248),(1156,1121517267924459668),(1157,1148557009912316094),(1158,6715317457704702353462),(1159,9408956492908697215096),(1160,123705729646728),(1161,9408979012007419617453),(1162,140204713124072),(1163,73752739705359132359704672),(1164,139102919499972),(1165,1391668913867513909),(1166,122060220833990),(1167,3416405),(1168,2892097),(1169,24697970795),(1170,15503909074),(1171,140754468937912),(1172,139102516822221),(1173,105015575683230),(1174,14899929223),(1175,140202162249863),(1176,120960574963893),(1177,1720444884831944759),(1178,140202833797255),(1179,3137857),(1180,9408979022453115945148),(1181,2629943),(1182,571987392601571360),(1184,279252316371288084),(1185,81919253839900),(1186,120960574922900),(1187,999886538988011662),(1188,115460348701911729182859374),(1189,4685968447862150398014),(1190,3023207),(1191,4058752127207566000183),(1192,136905640345652),(1193,140202162569375),(1194,1116974629257904180),(1195,1134989028035821620),(1196,1143996227424780340),(1197,139646433468469),(1198,262470492037476332793191841836),(1199,69827377815614),(1200,968383332164452484),(1201,9445872506202152952006),(1202,86871083065377),(1203,544992733207896084),(1204,13208413748962578186278),(1205,1153060607593455764),(1206,1153060607123431581),(1207,140202162667679),(1208,87421711712392),(1209,9445881522747256512660),(1210,127557107761288),(1211,3416373),(1212,114362498449541),(1213,14430126215),(1214,117111746961555),(1215,169328347815956),(1216,117110337872032),(1217,29140413841428),(1218,14430027955),(1219,76473782561664169179316385),(1220,88521222914078),(1221,3449209),(1222,3088705),(1223,21542936680),(1224,66527433310240),(1225,123709756727431),(1226,1153060607123661005),(1227,123705595429000),(1228,123709488152735),(1229,3383655),(1230,990909030104211589),(1231,229256563884124),(1233,123707407442068),(1234,25691703047377248202252317),(1235,348486531915652353968012135001029930811423),(1236,1153061707440586911),(1237,120960709206197),(1238,4686036005155767099454),(1239,9445872513899069612189),(1240,9335061429123894853728),(1241,572025879065509920),(1242,12349366326),(1243,139104932913336),(1244,13208765030283403345958),(1245,55528894234644),(1246,101167352160422),(1247,1711437685778554909),(1248,117111746961556),(1249,1148548761293144223),(1250,3136225744847934586909),(1251,3407904),(1252,10738630801),(1253,2621601),(1254,117653515968549),(1255,169331569106994),(1256,4686035998005652791334),(1257,1121512867863625780),(1258,136901613240372),(1259,1121512867863625782),(1261,1396185707164614694),(1262,3121473),(1263,572025878327312416),(1264,563005484933038112),(1265,202318529020005),(1266,1153060607929073883),(1267,55528894382118),(1268,175930384064543),(1269,1153061709319880926),(1270,101165808459909),(1271,468408448657391624),(1272,2433056),(1273,1144019319786815620),(1274,1153045214430683343),(1275,210565000568924),(1276,169328482099236),(1277,114861087508179586827198500),(1278,1121496924677243028),(1279,1139531116677685405),(1280,1612358492500041783),(1282,1396149973036736550),(1283,1603338098971279413),(1284,76774980719648480066527374),(1285,116556621840437),(1286,162734499340326),(1287,1396185707164639270),(1289,100063947628598),(1290,563017030140674077),(1291,279252317310844960),(1292,279252317310812180),(1293,9408961004756541432034),(1294,176480005865580),(1295,1153060607929000084),(1296,208915598884909),(1297,1008862947822723125),(1298,3547445),(1299,114861087508179586827198532),(1300,176480005750876),(1301,1157562001888608356),(1302,65894242622850078675615876),(1303,633901773896568270827745034402),(1304,2924841),(1305,197370861035621),(1306,9002839869819446468756),(1307,1121499673590669476),(1308,136901949841589),(1309,1720444882952634419),(1310,13909417040410885677094),(1311,21475074065),(1312,3481897),(1313,1396163716931960863),(1314,1153061709319880894),(1315,127552476291141),(1316,572025878327255072),(1317,77078245408419437031456927),(1318,279253417023815712),(1319,8117414157133750182035),(1321,1396172513494884405),(1322,1148557008704381135),(1323,959367336615452819),(1324,169333045501972),(1325,2621631),(1326,136904768659640),(1327,208915598884965),(1328,139102651064477),(1329,101165741351060),(1330,12349243425),(1331,1396146124611698719),(1332,1720444884831887391),(1333,1711436586065633372),(1334,14899929301),(1335,113260906021007),(1336,170980568129567),(1337,16712007861),(1338,623995531322313148935049543828),(1339,4686036001857165107294),(1340,1720444885033271351),(1341,391843407708020756),(1342,279253416017133590),(1343,8302025743298779676831),(1344,3984965149814423863332),(1345,1612358492500041798),(1346,1098996520874180756),(1347,1148557009912176828),(1348,136901949841586),(1349,210564866326629),(1350,4686036000206823546911),(1351,1720444884832018526),(1352,2150128559605231334346751075393563),(1353,140754200207544),(1354,139650795937950),(1355,1720444882952634415),(1356,4612172463818771496996),(1358,127008694296791),(1359,14430027923),(1360,9445881521098324426911),(1361,122060220784775),(1362,896317493198864519),(1365,1139528367697461300),(1366,136905574113464),(1367,4058770142157375029286),(1368,8486470663287348846770),(1369,8486452634595120922758),(1370,101166278246535),(1371,7305658338148032249991),(1372,69827108798495),(1373,12617996332615759978518),(1374,495455339551694884),(1375,13208440781555660283974),(1376,9003002016997144002708),(1378,1153060607928934560),(1379,9445746393866908729503),(1380,9445746396066401747101),(1382,9372081014208897974367),(1383,8597151127729606156466),(1384,12349341829),(1385,1139511872942538909),(1386,8523224525002509770911),(1387,14430126287),(1388,1035944471051493460),(1389,1044962122310688903),(1390,117112082825397),(1391,4612235516962535080016),(1392,1148557008301629650),(1393,604179121740005980045074276500),(1394,4686036004056255397968),(1395,140202833797318),(1396,1040432681274720391),(1397,60150848751903525773131908),(1398,1711436586065502237),(1399,1135011021691650204),(1400,1711436585125978141),(1401,162734633435172),(1402,101167352160431),(1403,572017632124321824),(1404,572013783833624608),(1405,13208364209916567396390),(1406,140202833797330),(1407,138001461469350),(1408,101167352037439),(1409,101167351193639),(1410,1657394489109315687),(1411,1148555358832672879),(1413,9408668240540769550498),(1414,66497856797758229383905413),(1415,8117526758669507674244),(1416,208915733127260),(1417,123709689569415),(1418,311994441502579288907440308268),(1419,69826371133471),(1420,1333122671084675080),(1421,1153045214429700129),(1422,572025877991522335),(1423,4686036011753105244222),(1424,1720444885033402430),(1425,8264943077023539789887),(1426,140200014946463),(1427,9297978755151536250903),(1428,77380661294707545201705119),(1430,9408668240540568223906),(1431,8215321714056394086118746592215106),(1432,1035926878865449012),(1433,139650191056927),(1434,1396163716932083743),(1435,544992733207715869),(1437,100063679160374),(1438,116556353577044),(1439,38387453520386985663381559),(1440,8597151129379880214690),(1442,1148557009174143191),(1443,1720444882952609847),(1445,7047444454062500708488),(1446,9002857885867424759941),(1447,140754199961781),(1448,279253416822439958),(1451,123709488251087),(1452,1153061709319749822),(1453,162738928943140),(1454,127557309071505),(1455,1044951675071275144),(1456,1720444883154198590),(1457,15053020599039849799746),(1458,16846086342),(1459,1400676115739500597),(1460,633901773896676362166604251298),(1461,24696938600),(1463,118209647952019),(1464,1396163717401862163),(1466,2031721),(1467,9445881522746920779935),(1469,1148536116573946015),(1470,13208337187768711561271),(1471,13208337187768912887863),(1472,9003002017000365400221),(1473,1153045214095073440),(1474,140202162667727),(1475,9335034403677772824780),(1476,9150553449942234685560),(1477,1071983719068778662),(1478,886440029462144621684600930405),(1479,3547168),(1480,1396183508611162150),(1481,1396163716932059143),(1483,1153045214430232721),(1484,66527433039889),(1485,13134644787616139747396),(1486,140202431144134),(1487,25503432811),(1488,4612240021110173220910),(1489,126035128849273411945013284),(1490,208915598639163),(1491,127008492937429),(1492,13909417045911195402295),(1493,940942028867007175288410570820),(1494,1135026966690889852),(1495,9298163434072474353694),(1496,1459212464192790532),(1497,1396220891536703526),(1498,13134568226422474448964),(1499,210015244607582),(1500,210015244501051),(1501,134702322122836),(1502,8781690632659889864870),(1503,8228216230858358964254),(1505,1153060607929049303),(1506,572008833883742228),(1507,119860593524836),(1508,14430027871),(1509,175926021431313),(1510,14429184071),(1511,210015244632123),(1512,14905446623357744545814),(1513,98965240840208),(1514,8043748802220791185540),(1515,1153061709118554175),(1516,13134550210374361710597),(1517,981902380337037398),(1518,1144034166146474110),(1519,9335169515514481582200),(1520,1116979029250982008),(1521,257522057164172478927826354196),(1522,886458763938104537795170590758),(1523,463926291654434824),(1524,9408843898519966613556),(1526,16040902799),(1527,108207052178212438181470246),(1528,968374535534575763),(1529,8523287575394876719239),(1530,563017030878871584),(1531,122408425186410819356295234),(1532,10957834409676634619940),(1533,8228216247351033626654),(1534,15237582613717973393446),(1535,1153045214564941981),(1537,1720444883556851799),(1538,9297978721614351212598),(1540,7859209291242790887558),(1542,68726725247008),(1543,68725651120160),(1544,15503966423),(1545,118211594543263),(1546,1044949476047986823),(1547,1044951675071168644),(1549,1616862088905768998),(1550,127557309087877),(1552,572010484828921887),(1553,140752589545631),(1554,463904850170871830),(1555,954862087519248519),(1556,2629753),(1557,131407076245695),(1558,67103426624814251013980302),(1559,112713230590085),(1560,209464347951207),(1561,1396163716931960851),(1562,7822356348138817724551),(1563,8120680480),(1564,1720444885033402462),(1565,208915598770235),(1566,572017632325402655),(1567,1783483730783207455),(1568,139654017458350),(1570,1396172513025081391),(1571,1139528367697477686),(1572,14315123789751604518916),(1573,1148557009039925461),(1574,1139528365549494324),(1575,1153045213557817503),(1576,68010157747890537750462598),(1577,101167217770643),(1578,1616862093469212710),(1579,139104932864184),(1580,1148554810553540792),(1581,66800826099900788803485832),(1582,1035950524204638342),(1583,1121513419298078868),(1584,15503909011),(1585,101167217770629),(1587,9002839869819446362260),(1588,1720497661725851703),(1591,959367887847833764),(1592,21475876919),(1593,828762948696703111),(1594,14430150791),(1595,828750302903672965),(1596,136901480038463),(1597,1657384043480358929),(1598,950348591616041092),(1599,128107534762121),(1600,101165741252743),(1601,1720444883556876350),(1602,13221855397),(1603,1013431976714698897),(1604,1720444885033345118),(1605,9002839869819446263940),(1607,1121496924476006559),(1608,14430150854),(1610,1098999269787607236),(1611,9408965504507206557855),(1612,1616862093402554430),(1613,1603340847884836900),(1614,1098999269653364869),(1615,3547198),(1616,66527433056285),(1617,1121517267790217349),(1618,88517128732700),(1619,73751743860435318383739014),(1620,27649843304),(1621,140204713124024),(1622,139102516387973),(1623,9445746397716004937877),(1624,1396185707164639254),(1626,544992733677477917),(1627,120960574529669),(1628,1148557009912447198),(1629,1148554810553598177),(1630,6161707973759518679120),(1631,4686036011203080994878),(1632,1013431976714305681),(1633,10738704517),(1634,24093073512),(1635,19932323944),(1636,76473782561670216627486877),(1637,4686035991409052614685),(1638,17181909173),(1639,76776087821558519753834656),(1640,10671521937),(1641,69822679785494),(1642,1148545463832297679),(1643,59152755433121046056936128967443071012),(1644,140202162692255),(1645,12349341831),(1646,175926021447709),(1647,12282405039),(1648,4462669916623847844076646281920645),(1649,1720444884026613847),(1650,1387155418031472669),(1651,9445881514501254799550),(1652,1013430876867518624),(1653,1116992775226917012),(1654,3763487110841554223108),(1655,2576128491667288936085707345477676),(1656,14647034586384019038212),(1657,1013429776952729733),(1658,37782953658532082238308398),(1659,3080313),(1661,27918278760),(1662,9408879933364501004454),(1663,86441664369572614550798343),(1664,1333132017067810824),(1666,15906414764),(1667,229254952837173),(1668,16711999669),(1669,175928370454559),(1670,139102651064525),(1671,87970863521925),(1672,87971467501701),(1673,9371954918371362455710),(1674,169331569106964),(1676,9408979025202230313134),(1677,572024229194088480),(1678,15235473606),(1679,140754200461543),(1681,140754200354951),(1682,14315105791298295660560),(1683,9445881521098660233422),(1684,1819524075560099884),(1685,169328482099220),(1687,1098999269652856979),(1688,4462669916623847844076646281920657),(1689,10738630791),(1690,15503909077),(1691,123709488226439),(1692,1400686560898859058),(1693,495452590638088247),(1694,15385134050510213890067),(1695,671102871911456821),(1696,123709488275615),(1697,572023680109109277),(1699,628940642682585683704784609415),(1701,945894393560854487196821405758),(1702,1139534415213011140),(1705,88512699531280),(1706,1139547610023633080),(1708,134705275658399),(1710,56631627276341),(1711,127557309087889),(1712,262474420603564631530274086916),(1713,25994783133581884581265412),(1714,33550864654078496276004868),(1715,13208364209916567142455),(1716,981897982156111924),(1717,544992733677461521),(1718,12349145121),(1719,1819512527802261548),(1720,1319612968828518444),(1721,1711436585126027349),(1722,9334867741350809747486),(1724,981897982156128310),(1726,140202833797333),(1729,4464580496830585421862),(1731,33551491928950896100589612),(1732,2547774),(1733,572025879065452597),(1734,1657394488840872016),(1735,208915733127276),(1736,123707407458449),(1738,9372044968920882782356),(1739,1135030815786934396),(1740,1144038015041675390),(1741,1035947774888738918),(1742,140754200461495),(1744,9408979012007554154656),(1745,1008892638194090080),(1746,123705862881296),(1747,9371648620262064889941),(1748,1657381844389855279),(1749,1720444884831682607),(1750,123705863471134),(1751,76473745582598280105418804),(1752,123707407458452),(1753,1013422629388877957),(1754,9150598490336890331256),(1755,8302021209459294101648),(1756,139104932913377),(1757,9335065932723052249140),(1758,6789217066326187851933),(1759,1013431426018943123),(1761,202317388120143),(1763,21475876911),(1764,8560325195776425787526),(1765,77078245408419437501218975),(1766,123709689569413),(1767,9150598490336890830968),(1768,2535563671855448907461402672087084),(1769,12349341705),(1771,69822679785492),(1773,1657385142991986705),(1774,59380607877182),(1775,9335169517714511872120),(1778,9335174024054931456054),(1779,1720444883556876319),(1780,9371648620261259255829),(1781,1396185710385881141),(1782,4685936917165052977205),(1783,1029997548557217048855180664870),(1785,1153061709319626942),(1787,463926290647785522),(1788,130870130980293950138646534),(1790,9150287688079015387221),(1791,136349240860792),(1792,123153423343712),(1793,15237582619218283315238),(1796,41210530509533317509903960959219826808),(1797,24697053291),(1798,9150301219222755287160),(1799,463926291117563957),(1800,572013784303329333),(1802,123709958094993),(1803,572008833413857312),(1806,9445881522747927412910),(1807,136905574121655),(1808,9187514477237704564838),(1809,136901479891080),(1810,136901479891092),(1812,633902378359500579089448099892),(1813,101165607035016),(1814,9445872513900345000145),(1815,1153045214430625949),(1816,860291444757594268),(1817,1387155418165714973),(1818,9408879922918536241297),(1820,169328347856941),(1821,140754200207541),(1822,139104932913333),(1828,1139547611298857185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41c64284ed07f9 0x4342db8a3518de 0x207c4ab8e3b14ba 0x4366aa83e70606) (w 0x1482181c18705fd 0x6c462c85a50a3e 0x27521d6c4b50c5a 0x64c5e944ed84fa)) (q (w 0x2f54197800c8a3f 0x1a5e29f8814865f 0x121c1b283a50d0d 0xe0c6b445178a2e) (w 0xffa1d1c4310746 0xf9c22084591286 0x185463c88088dd3 0x257a3b7c5db1266))) (q (q (w 0x2f427f479785a6 0x67431784751b5e 0x13fe6ac85d2817b 0x1ede4ea89f714f1) (w 0x151440a8a77102d 0x13dc4d4848d1042 0x207c2eb852f033a 0x1f3627f881101ee)) (q (w 0x151440a8b310a51 0x207c2eb85db0766 0x1f3427f881101ee 0x2a841638ddc8a53) (w 0x316440a85a50aba 0x1f341d985291042 0x175c29780f7103e 0x203a27fc4ff1022)))) (q (q (q (w 0x1cca27fc4ff1526 0x26a41d98597133e 0x157429f884f1042 0x2f440f8529902a) (w 0x275205ec4ff13aa 0x35a227fc4ff0a52 0x207a294c3c90786 0xe8420c47cd924e)) (q (w 0x14e41cf89da8fcb 0x33821cfc57303be 0x330a3f4c36908f6 0x175431788310346) (w 0x213c4ea47f58ba2 0x20423fcc951102a 0x67420a87b9163a 0x175c568818109d2))) (q (q (w 0x1fd44a885a90ff2 0x209606b81048ff3 0x38a44f18c9f0e79 0x286c2eb857113aa) (w 0x25443fc88210c5a 0x20543fa85a50b4e 0x35a403589748feb 0x12bc25a84b918ba)) (q (w 0x157455785710c3e 0x205c29a84fd000e 0x175c2d289d503be 0x205c40a862d1976) (w 0x326412247f98fea 0xe607e80389063 0xb4c43dcb311061 0x1fd440b881513aa))))) (q (q (q (q (w 0x23e63fc88210bb6 0x20244d687431c3d 0x28cc57d81d703be 0x23e459888150a62) (w 0x1fd440b87f91042 0x207c4a88e488e87 0x232455547438e86 0x13e408080388feb)) (q (w 0x9b41c48391070a 0x205a01cc6050c02 0x208416986f110f6 0xe42d685d90bca) (w 0x1fd45e189f51ad2 0x1f343f58809102a 0xe64a8881f0c5e 0x4066dd88f31555))) (q (q (w 0xe640f803908ea 0x29aa136ca29147d 0x30321c8c8c511d6 0x13fc3dc45ad8302) (w 0x303441081850c5a 0x1e6440a855d0402 0x18040d188248c03 0x11042a2806b102e)) (q (w 0x16b2300c0390e86 0x1fd60d1879908be 0x13d43cc85cf13d9 0x29dc535848d08be) (w 0x20842ed8b311862 0x203c2ae87f50ce6 0x14bc2a288c9102e 0x180440a80390e86)))) (q (q (q (w 0x15743fa86728073 0x2d42300c81f101e 0x15743a1cbf50b3a 0x207c4b98aaa8ff3) (w 0xf1427c80fd0ff2 0x20544ea82d101ea 0x61c41088110c5a 0x315c5498600904b)) (q (w 0x20843168815104a 0x69c29484f88c03 0x14a4300877a8a53 0x3032300c8210c5a) (w 0x60c40a88258aba 0x14c1a1487b8f32 0x2f4c2a283570142 0x1fe21a1c87b0ef6))) (q (q (w 0x27540c282d101ea 0x18b440a83430bae 0xe3c40f87991022 0xe8c271847b070e) (w 0x35a430084411b76 0x12bc25a84b90f72 0x205a1a1c821097a 0x207c53b838f8a8a)) (q (w 0xe8e29784051556 0x207c46d8a8d1011 0x16f423a84731b3a 0xd0c24688150746) (w 0x12343db460189c2 0x18042eb83430882 0x11d4555460189c2 0x18062028601103e)))))) (q (q (q (q (q (w 0x176c25b83910f71 0x11042468343102a 0x20442598dbb103e 0x2b3c40443918c02) (w 0x174c2d485ab0722 0x36ec40f87b70bae 0x138430088110966 0xe461a1848d0882)) (q (w 0x1ee416c818513bd 0x13861a18799096e 0x17542d589f70edd 0x174e24683430f6e) (w 0x33c300ccdb0e81 0xe8c54984e9020e 0xe427088110ba6 0x205424683430f6e))) (q (q (w 0x1d5c4748c688747 0x20541a185db14d6 0x268c065860089c3 0x68c27089d50ba7) (w 0x174a1d1c0390746 0x138601c89d50346 0x23a455a8b011185 0x297c06787570e82)) (q (w 0x203c54984e9020e 0x2754270879908be 0x176c24680391012 0xe8e1a188150746) (w 0x20542ed8a8b14f1 0xe8e1d18343091a 0x35a2270c5791ba1 0x6bc71689950bce)))) (q (q (q (w 0xe4450f80fd09f2 0x254440f862f0f9a 0x17842a445d38746 0x1c544998b470cba) (w 0x1adc2bd857911d2 0x61c1818af70d6a 0x14a43dc83750ef6 0x2f0c25984b71ad2)) (q (w 0xb4c29f85d31556 0x207c31787eb1012 0x12341a183910746 0xd0e40a88191016) (w 0x16ec55581b31c59 0x9b20d9c34309e2 0x6cc40f855d08be 0x69c0d1877b0f32))) (q (q (w 0x203c1a1881509ea 0x1dec13687988367 0x20542ae81a70346 0xe942a28c2a8723) (w 0x20842ec861f0c46 0x20542ae8ae515be 0x13dc2eb83b30a5e 0x6cc1a184410722)) (q (w 0xe9430f4391903e 0x2b946b485d91042 0xecc1c1846b15be 0x1fd416884f7134e) (w 0x1ee41c889d50a7e 0xd0c40f855d09fe 0x6cc2208815101e 0x287a080c1b30202))))) (q (q (q (q (w 0x37720d9c475195e 0x6741d987b905a2 0x1ee21c8c4f509e2 0x2f43cc8c0d030a) (w 0x15741c8844108ee 0x205429f81b3103e 0x16f46ce88090686 0x2f60808a930202)) (q (w 0x2a0a080c5bd1209 0x1ef419288171466 0x27520d9c7d70832 0x80440b43919402) (w 0x18b4410862f103e 0x268a1d1c815017a 0x28fc3bd44ff8196 0x1d8c6c886bf0a53))) (q (q (w 0x1e644778a5f0f72 0x145c19c874109fe 0x151427285a7101e 0x6cc40885db155a) (w 0x18b4410862f103e 0x205401c8343017a 0x1a1c6df45d38746 0x1ee411184eb08ee)) (q (w 0x20440088bd30626 0x18b4410881f0366 0xe8c40a80390686 0x13442e985cd0346) (w 0x32c08280bd0c5e 0x17340d180390e82 0x2f42e9862f09a2 0x34cc06d8c168367)))) (q (q (q (w 0xe40d9833900ca 0x17340d185cf0746 0x2f431784d10ba6 0xf7c12d85fc8073) (w 0x1943f087411012 0x4240c0805900d6 0x14342808531020e 0x2cfa0d9ccab1042)) (q (w 0x6cc6ce880905a6 0xe440984970b7a 0x207c65588210ae6 0xd0e16980f28367) (w 0x132c4cd81150c3d 0x15bc17f892b0d6a 0x35a40c88df3058e 0x162423f846d0f32))) (q (q (w 0x4562f2862912d6 0x45441084970685 0x6cc14c89d503be 0x45640f80391026) (w 0x2d845a3855318f5 0x15ec2bc88e90e6e 0x1eb457b86b50d76 0x22b4668877b069a)) (q (w 0x125c1698c210f72 0x151440489151042 0x45440b853f010a 0xe4409880b0fae) (w 0x31544184085903e 0x77c2b9839105a6 0x26e41ab411593aa 0x1ad402c8d051336))))))) (q (q (q (q (q (q (w 0xbfc4f78e2d11fe 0x35a42b7818b090a 0x12fc262892b0f72 0x15c465c8a450992) (w 0x14c427e85c71a76 0x17942dd85f303be 0x1ee20d9c8210c52 0x6cc16382d116ee)) (q (w 0x34e20d9c8210c52 0xd0e1288c3307b2 0x165c5d884430609 0x23443988bb514d6) (w 0x1464390899b0e2a 0x71c1a186430652 0x15745578575043a 0x1b1c29881df09fa))) (q (q (w 0xa145b1807c860b 0x3bc182859d0bba 0x1a2434689c31022 0x7040e385711ade) (w 0x4942ae821d155e 0x20640ef853109fa 0xe440981151042 0x1ee416782c9058e)) (q (w 0x1f614d89d505a2 0x2aac54388ad0585 0x130c6b481ff0412 0x242c6f98d1916ee) (w 0x1ee403e881f0c52 0x143400582c705a2 0xa6c08a882113aa 0x91c1fa85b880fb)))) (q (q (q (w 0x233c2b7828104aa 0xbfc2b886b5148a 0x6442f286291a76 0x45406d89431042) (w 0x25442868501010a 0x101440f8aab01ee 0x1f40ef80391026 0x2984495856e80fb)) (q (w 0x18a4549829919b2 0x34346b44115903e 0x4544858df3097e 0xe3a08ac81f0c52) (w 0x45440889d500fa 0x207c6558915102a 0x207c31480bc80fb 0x18a44a88d9c817b))) (q (q (w 0x6cc1c74115903e 0x18a42e888091556 0x183403e881512a2 0x2f44098115103e) (w 0xcd468e86f080fb 0x12442f08a8e817b 0x45636586c50d26 0x4540d684fd1029)) (q (w 0x1cdc2ca83b7076a 0x1ad435d899b11d2 0x1a5c07b88191016 0x6ce03e8821103e) (w 0x75c19289850525 0xc02142c5150a26 0x208440b8b310366 0x16cc28b41b380fa))))) (q (q (q (q (w 0x6cc2a28335124a 0x207c1f38aab00fa 0xb0e617877a8367 0x77c496848d0355) (w 0x35c1698817058a 0x272440480bd0196 0x64c3cc8e230ef6 0x6cc0c081910a3e)) (q (w 0x2aac03e86971042 0x20c20d9c81f07ce 0x1c9c35581df1722 0xe44094305848a) (w 0x105a0d9c1b30687 0x343453684c1065e 0x29b4408438f87b6 0x14e40d5848d092e))) (q (q (w 0x77c01c881305a6 0x203c03e8821102e 0x291a1d1c9d50366 0x2142cb850501fe) (w 0x2d1c40a84fb0aa6 0x1c5439b843316c2 0x15c42bd857911d2 0x2bdc35a86b70d76)) (q (w 0x22b43cc819105fe 0x125c61086970f72 0xb4c407880b0fae 0x208401c881313aa) (w 0x207c0d9854500fa 0xfd469a881087eb 0xe8e0d9880f0746 0x14e416981df0355)))) (q (q (q (w 0x34a41da8b2e8357 0x157c2b085950eda 0x2bec55787310e4a 0x15cc24b8e0301e6) (w 0x22417a43f589fa 0x1d04154819b00ae 0x33c148828f0216 0xc94303808517a6)) (q (w 0x320c3b587231506 0x252c1d983bb0ef6 0x20641fa81d71602 0x6ac40488151016) (w 0x205c2b98539092e 0xe8c6aa881309ca 0x20840d9880f103e 0x2c5c3dc408580fa))) (q (q (w 0x21440887d7071e 0x355427288131662 0x1f4410881f0746 0x7e203ec1b3101e) (w 0x2f92042c5051462 0x205a0d9c6ab0e46 0xbd619283351506 0x347a1d1c24f10d5)) (q (w 0x6cc3b543f58b7a 0x17520d9c6130ee2 0x6b223fc4330b4e 0x266c4748115822a) (w 0x12462a285d6835b 0x204a261cbe90829 0x147e40785018846 0x182a2b7c32f0831)))))) (q (q (q (q (q (w 0xe440e40a38146 0x16e61a1881c8b13 0x28e1d283a10145 0x38aa2e9c2d30c25) (w 0x1cd42cb45d580da 0x266c4748d4a8bfb 0x1d2c58846018ae6 0x63e1dd818e8c0f)) (q (w 0x2072305c423101d 0x1a1e2f9807d0a86 0xd5a34bc1811321 0x3132362c2a700ca) (w 0x17cc03e881d0832 0x331417a46c7891a 0x1a1c62686c705eb 0x17cc03e881d102a))) (q (q (w 0x1a1c17a8c4c8d8f 0x17cc03e881d102a 0x26641c7851e85eb 0x185c16c87b90fae) (w 0xbd42e4874711d2 0x207462686c70d0e 0x152217ac5f300fa 0x154c4078505062e)) (q (w 0x16642f08d3519ae 0x20644058bb91266 0x2cc42bc857b102a 0x1c544048c4d05ea) (w 0x17243a388e90e92 0x17cc03e881d0d0e 0x1dfc161451f8d8e 0x266447987b91ad2)))) (q (q (q (w 0x1f440e8c4d0d0e 0x7b415385010be6 0x24942d983e10a5a 0x15c469a880f18c2) (w 0xbd459883350a3e 0x17cc03e881d189a 0xf6c68684c28587 0x17cc03e881d189a)) (q (w 0xd5c1c4874485eb 0x31f2208c5a90822 0xbd430544c380d6 0x1f440e82c31042) (w 0x8f451742f58be6 0x18ac4798afd1b76 0xbd44098b450aaa 0x1f440e8c4d0fae))) (q (q (w 0xb0c41085e50be6 0xbd61b284ee8587 0xa3a277c341082d 0x25342c7450184b6) (w 0xb0e161881e8a3f 0x12822aac0db132d 0xd421f40e581ca 0x2c0c3fd403587f6)) (q (w 0x17ac69344a19906 0x182e2de83fa8b1f 0x188c5b4823d13d5 0xb4c3d646878bca) (w 0x1c544688a268d8f 0x8f611e858c8d97 0x68c00480d70fd1 0x19419c8bf28013))))) (q (q (q (q (w 0x34a41bf86ae8b1b 0x184c2fb85f9094a 0x23a43b18ce31872 0xdfe2ed8695144a) (w 0x38e2309c3e318fd 0x1d445128a210b3a 0x1a12391c74911a2 0x7c18d4735878e)) (q (w 0xb541658640803f 0x69423b8b968597 0x1d063ad887e8637 0xc023a2c8bf10f9) (w 0x129c57b476b830a 0x14b430e82928edb 0x1e1c0c387c48c3b 0x21b407b887c8edf))) (q (q (w 0x7b419f8cfc8f6f 0x1f363168b4e867f 0xf4e1e98449085d 0x2372217c54504d1) (w 0xa42224c5c5164a 0x7b42c68cdb02de 0x1adc34f889682df 0x1ebc44584590602)) (q (w 0x16360c08195033a 0x41c56880cf10ad 0x112440e816f0b1a 0xa322c6c42f0f9e) (w 0x33c12d80b702d6 0x1c04153416b87be 0xb1c04189908e03 0x41c146818102d6)))) (q (q (q (w 0x1ee20b5c0cf04b6 0x6041238253013e 0x2ba40b782910212 0x1c040f6806519b6) (w 0x250a04fc58d02d6 0xa4c12382650a52 0x1afc51282f9058e 0x90c2a185c90ea2)) (q (w 0x60408280b903da 0x34543e3416b80ca 0x17243a88a2502df 0x2e40b587b90106) (w 0x1943ac8181020a 0x5ae42488968107 0x10bc0418243903a 0x41403582a68107))) (q (q (w 0x14a60c080db14ae 0x1e642a081c50e09 0x2f4a2c6c18d0f4e 0x1b42c687891092) (w 0xa9a2c6c29500b2 0x41406fc0cf01be 0x1d640c085290b1a 0x57404f84490106)) (q (w 0x10bc121800b07ce 0x33ca041c00b0892 0x12b427b409f806e 0x1162dd80448487) (w 0x3672294c4751361 0x12bc206458d8b7a 0x39607380e4881b 0x432151c19f0545)))))))) (q (q (q (q (q (q (q (w 0x67c107410d8b7a 0x1c063178a1e841f 0xb2051c4c50145 0xf0c337402d8b7a) (w 0x15ae2a5856a8cdf 0xa223ebc00b1651 0x14d410e42898b8a 0x10462d78410843b)) (q (w 0x523f0c97711c9 0x1b2432e4015824a 0x28411980968cbb 0x31c441440978152) (w 0xd9424542339102 0xb9600582e48d93 0x17e20ffc1ff15dd 0x2192215c5dd0856))) (q (q (w 0xd523f4c87501ee 0x10cc19885871882 0x162c09745878a8a 0x56a097c2030412) (w 0x29aa2c5c47d057e 0x1e439a47f58bb6 0x1fe62358bfe8e6b 0x36823fdc2d30365)) (q (w 0x34c6974809896a 0x12dc0dc8ac681a7 0x20c61e48d9a8373 0x21ee07b809110cd) (w 0x11f427c8ac90cdd 0xc746cd466f834a 0x21ec43b88671a9a 0x23162568cc09187)))) (q (q (q (w 0x69443d88771186 0x11f446248c388fa 0x23160d280f710ee 0x17f2418c3c31061) (w 0x1a4c2a986e1077a 0x185c2f0857b0af2 0x22744258bb90c2a 0x1f2416c809909a2)) (q (w 0x22440ab8907114a 0x366c1ba862f1142 0x13e424684b3096e 0x2024462883109e6) (w 0x3dc43b81a508fa 0xf0c25984f28bfb 0x19bc31788a11186 0x18562fe81a508fa))) (q (q (w 0x244450862f0635 0x17f4433861510ee 0x366c21b85e88637 0x18bc23e81af09ea) (w 0x3dc433887b1142 0xefc6cd443790ee 0x10dc27389e50bfb 0x21ec450862f132a)) (q (w 0x10de43b80f710ce 0x229453482210ed1 0x1fcc49c85d91122 0x205c02280b90296) (w 0x13e40cc87c912da 0x228423e862f086e 0x21dc07b886710f6 0x21ec43388a10e02))))) (q (q (q (q (w 0x366a0a5c87701ee 0x11f4717443793ea 0xf1421b46158c5e 0x18bc5e1847d0c2a) (w 0x55c4c844378296 0x1f24452818705b2 0xc6c3c584b7096a 0x55e21b88a10296)) (q (w 0x228230ac47d17fe 0x18ac45284371572 0x185418d878b030e 0x27fc2fe84f28637) (w 0x11f418d87c90332 0x12b46cd431b8296 0x52e0a5831b0966 0x55c0a581a30021))) (q (q (w 0x55e16c876c8297 0x4fe03e8951027d 0x365c1e5812918a1 0x4a46138d328253) (w 0x81a094c261033a 0x6746cb82078962 0xe8448e87408637 0x119c23b8bad0f62)) (q (w 0x1d0221bc4df0706 0x6dc1fd87b107b6 0x1a443d841b78702 0xffc43f80db164e) (w 0x6bc5d683dd095a 0x207c12485bd09ea 0x163441b810d0536 0x29b43a041af8fa2)))) (q (q (q (w 0x6bc0d184e70f62 0x16f43e88437036e 0xa6c40f858d106e 0x384445141af821a) (w 0x2eb20dbc5451132 0x13dc1c180a31196 0x28e25a862d09ea 0x6743d889a50fa1)) (q (w 0x21bc05181810346 0x175a051c2491afa 0x28c41b8299075a 0x13da051c62d027e) (w 0x27121c0c4f50706 0x22dc169813f0492 0x13dc0c087b10146 0x27143d843ad906e))) (q (q (w 0x10de12481810346 0x139e16f818500e1 0x1ec22fec2491431 0xc6c4d446158eb6) (w 0x4a43fc8d968637 0x26a425e813f0636 0x12bc2398bac8253 0x19be27b84f90972)) (q (w 0xb1c5208b5b0515 0x1d6c4a0869b106e 0x68c3d880c51a2a 0x6344a046938302) (w 0xc6c0d7866e8dc3 0x6bc0d18614835f 0x163418d88370fa2 0x6be051887f027e)))))) (q (q (q (q (q (w 0x18ec44c852f0d25 0xa646ce85d70b56 0x1f440628a7b106e 0x21fc0d1819d0f62) (w 0x4fc0d7886f0146 0x18ec3fb813e835f 0x175c2978c590637 0x273c44c41af835e)) (q (w 0x92459a86a312ee 0x4fc0d78299106e 0x1f42051c0a310fe 0x1e42051c0a30252) (w 0x18ec1af806d0dc2 0x294c4518d1f0a8a 0x3146728695119e 0x13e423d83870f62))) (q (q (w 0x207c1248d97175a 0xa6441b82d30536 0x375a094c0a3116e 0x12c43fc87b1018a) (w 0x20dc05188b70252 0x313c14d881f0532 0x11cc27c4129833a 0x21bc1038d97175a)) (q (w 0x4a60ce8c4f0252 0x14bc0ce831b1b39 0x357445141af8bae 0x20dc40f84911132) (w 0x98409f41af835e 0x1052094c129035e 0x21fc24688371566 0xb640ab8af7060a)))) (q (q (q (w 0x1f44401810b0302 0x22dc2b988990252 0x6be24888a30146 0x2bdc43f848d1259) (w 0x15cc0c082d902ae 0x28c45b81af0216 0x124445181290fa2 0x3d4309887e835f)) (q (w 0x133a039c8a300e6 0x13dc27c84310d92 0x13fc31d887f0d26 0x367454f825b027e) (w 0x19437e8073106e 0x6bc03583530696 0x28c45b84911132 0x43443781290fa2))) (q (q (w 0x140a039c5d70a5e 0x22645b388a31a46 0x228a086c8370b4e 0x43468f81af9bce) (w 0x2b341e8840f064a 0x1dc435486f3164e 0x207c43f88e10d56 0x28c45b82df0536)) (q (w 0xa6441b81290fa2 0xfd40d7410d80e6 0x1aac3b8810d10de 0xb7c43f8acd11c2) (w 0x4a43e880a3116e 0xa6c40f8299106e 0x6dc39f410d80e6 0xa6441b80a3116e))))) (q (q (q (q (w 0x6be039829b103e 0xa640d184e30759 0x6bc437810d00e6 0x1ec406284e6836f) (w 0x12342598bad08f6 0x22dc0db84f70486 0x20dc09487d10146 0x6bc437810d0532)) (q (w 0x6de039829b103e 0x13e43d881811389 0x22dc16f81b71c5e 0x92409487d10146) (w 0xa6c40f8299106e 0x6de0d7886f00e6 0x10dc27a84ad1b2d 0x20dc16f829b103e))) (q (q (w 0x28c45b80730532 0x21bc08681290fa2 0x2eb2039c1b7035e 0x137c1c188cb0fca) (w 0x1ce08681b700e6 0xa6466d8ad10df9 0x43605c8dd68147 0x41c56880cd1065)) (q (w 0x1f4094c29b0216 0x18b423088b6835f 0x91c42941b780e6 0xa64148828f058e) (w 0x1aec17c42439132 0x90c0eb8a0d1482 0x67405142439132 0xb6414687d104b6)))) (q (q (q (w 0x18b445b8243058e 0x6dc41b829900e6 0x15cc0ab887e8147 0x13a445187d10476) (w 0x2ad40f689030302 0x33406e86fd009a 0x22dc1298169051e 0xa6c4a880730c5a)) (q (w 0x228a0abc0a300fa 0x233c4cd839f1a12 0x1f40c082ff0d6a 0x55c41b82d30146) (w 0x6bc039862d116e 0x15cc18240738146 0x28e29c8b0480fb 0x10fa0abc011065d))) (q (q (w 0x1eb20d7c11f08d6 0x2a220dbc5c9131a 0x77c38f423b84b6 0xc1630d828c8487) (w 0x16dc2e78ab3125a 0x107c459431b8a8a 0x33437e435380e6 0x1074446439f81ba)) (q (w 0x31140f2435386a6 0xeb6035883283cb 0x10c6137810904ae 0x21ba21bc3351abd) (w 0x69c4e444618846 0xb444c78bcb0f22 0x2e62267c8b10a86 0x137e14d88b30a86))))))) (q (q (q (q (q (q (w 0x137c3d884771581 0x6742e280e11006 0x137c668879089bf 0x30dc45944df81c2) (w 0x22c426f87d105a2 0x214431844e38536 0x232427984f9161e 0x138c0c287b108ee)) (q (w 0x1f4414d880306ca 0x119c49844e389be 0x3844a244e787ba 0x2b8c637450388e6) (w 0x16dc07083fd0b8a 0x38426746139262 0x137c3e880731166 0x138a30ac613099f))) (q (q (w 0x263c18187910786 0x2eb430a87b10346 0x22cc2a184e70a06 0x137c3e882d100e6) (w 0x137e44686131162 0x137c23b84cf0f61 0x32843d844cf911a 0x11dc03988b30a86)) (q (w 0x36c226fc88d09be 0x133e267888d01c2 0x133e26784df0fa1 0x74226fc98f0605) (w 0xf7c32381270236 0x38408283ad0b8a 0x1e42093c4cf09a2 0x1f4416881b71392)))) (q (q (q (w 0xa6c4598543024e 0x133c07089811162 0x42436e83ac824f 0x23b445941b781c2) (w 0x49e09381b70536 0x94c06e80cd15d5 0x11860938460836f 0x16a40fa44cf911a)) (q (w 0x184e5d488a289c7 0x15c44518b8b1249 0x28f430b81d703be 0x23a419b8419091a) (w 0x22c416985c90e8e 0x21bc1a9887f19b6 0x185645b8543024e 0x228c49283351715))) (q (q (w 0x185c0eb81df0ae2 0x185e3a388e9147a 0x106419283350c25 0xd4c43f8617091a) (w 0x49c43785430b92 0x41a309c8b705a6 0x18541cf86131162 0x18561f18afc8c27)) (q (w 0xeb449a839f0209 0x21fc30984cf0c2a 0xeb6093886f06a6 0x4a61d681291165) (w 0xa6c129831b159d 0x46218dcccd14e6 0xf4076871d0632 0xbfc4f78a7d0d7e))))) (q (q (q (q (w 0x1e440cd87d105a2 0x364218403d8302 0x77c01e80990352 0x200c319831b106e) (w 0x240455688a309fa 0x3334039829b1132 0x21fc4598a730a5e 0x49c437812906a6)) (q (w 0x24bc1cf8430807b 0x33344808633007a 0xd4c43f80730536 0xf6459812710de) (w 0x1f440c08781116d 0x466230803c8133 0xf409485430d2d 0x137a0d4c7d105a2))) (q (q (w 0x6740d4431985a2 0x6a60948119111a 0x20dc45881b702d1 0x2bf457385a90352) (w 0x464446819d0132 0x21bc1a9887f1006 0xf42a18129024e 0x466199835c8133)) (q (w 0x157413b81bd1531 0x8b42a48506824f 0x297c17c85990bba 0xe643a886bf1876) (w 0x1cdc2cb856713c6 0x1c54468855d0e9e 0x14fc2e4853f0e92 0x4a616188191016)))) (q (q (q (w 0x6a63cc84590685 0x162418dc63307e9 0x207440b82c30be6 0xd1a199c80f0252) (w 0x1ba42a289c10b66 0x1e6440785bd1286 0x2334282434388b2 0x16e41a182c2868f)) (q (w 0x4a440e88170666 0xc6e2f9831a8667 0xd0e099894319a1 0x1e641cfc1911819) (w 0xc740a080e4875b 0xce460a41419382 0x16418a80848863 0xd741aa84fb03ae))) (q (q (w 0x160c1988cd50a56 0x394016846f1ad2 0x1dec2a281410862 0x157429f83b30776) (w 0x216407881d0586 0x123424c8ba71021 0x2702072c18b09ba 0x189c2c18d691286)) (q (w 0x64c16384dd091a 0xdf41a1877b0f5a 0x4cc40780e50f72 0x1cec385873d0d7e) (w 0x21456f85d90b2e 0x1624409831b075a 0x157429f880f0666 0x205c094881d0586)))))) (q (q (q (q (q (w 0x10dc20e8810810b 0xe440983bb0ef6 0x207404285450766 0x17ea072c8170252) (w 0x234401c881308a2 0x157429f85970e66 0x207404280e50586 0x6a41d640858252)) (q (w 0x114447e880e81cb 0x27542ea41418882 0x1c940728b7d0353 0xc943bd808509fa) (w 0x31ec5e9831506ae 0xb0c2ae85970766 0x207401c88130a7e 0x11641d640e58252))) (q (q (w 0x5042fd431b8f32 0xc6c18a80e50ebe 0xe440982c30aba 0x17a072c129103a) (w 0x2df40fc81c70082 0x6a427e81df043a 0x1d7c0da83630cae 0x1c4c38c86831336)) (q (w 0x1dec0728bb50e3a 0x165c63d83b5076e 0x21429f880b1032 0x207401c88130636) (w 0x396161855d0252 0xc6c3bd8bd31c55 0x207401c88130aba 0x204c36982c30252)))) (q (q (q (w 0x1afc094881d0072 0xa020d4c0e50e7a 0x17d42e785d917ae 0x1640a0835b14d6) (w 0x2df40fc8571064a 0x275441081df048a 0x2ed418a81a90722 0x1a0c38a88d11336)) (q (w 0x1cf439987310d56 0xe4409831b01ca 0x157429f8129103a 0xe604284fd0586) (w 0x2162bb81db0a29 0x2052072c1490601 0x93c5a840398072 0x5061828d9c8253))) (q (q (w 0x2c619b806d0161 0x10620a4c2d30de9 0x181a0d4c33b0966 0xdc0ab41b58882) (w 0x91625a8ae70346 0x23a43008bcd1905 0xc162d586088587 0x163a18dc2cf0c81)) (q (w 0x55c573433386da 0x1afc63843439196 0x17241bec75106c7 0x11a423c8bda8723) (w 0x12bc25c8bda875b 0xb4c1248852886f 0x264c5ab801288c3 0x137e2f58622899f))))) (q (q (q (q (w 0x178c12782db0541 0xb6e229886e849f 0x1416048841f10c9 0x18820f4c5a903d1) (w 0x2d4401180ed01e2 0xb441248a171432 0x163e0ca87c68b13 0x2f1a2dcc421112d)) (q (w 0x2f1a25dc4b10976 0xec2260c4c70982 0x220a04ec04f013a 0x3e443284bb083a) (w 0xec603c84c110ea 0x48c12e81510565 0x2f1c10886f90bde 0x1fc4047808d010e))) (q (q (w 0xec403a807900ee 0x48e1d8819702fa 0x27405383a100ad 0x84417982350462) (w 0x15e3f882e705c6 0xb8c02b82091411 0x5e202bc7f105ce 0x65c02b8bc7023e)) (q (w 0x1dc09183b100f2 0x1be408d817880af 0xec403a819700ae 0x2dc0a7843e80af) (w 0x1be41f282ad0552 0x21c0b98bc70422 0x48c02b808f011a 0x1dc03c80750762)))) (q (q (q (w 0x13bc15340578fe2 0x27655f8a8e80ef 0x31ba05bc2510745 0x21ba08fc253052a) (w 0x2c7a091c87f06a6 0x169c378414f8bb6 0x5ce25881ae82a3 0xa9c65b8c130751)) (q (w 0x318419a86c482f3 0x41403282a6832f 0x12fc46541af9986 0x8c606582a68423) (w 0xa9a12ec4731289 0xaa66318c5319b6 0xab62e28ca71509 0x96c63083e31561))) (q (q (w 0xace66d8ad1054e 0x363a171c24d1a79 0x107c43842f38e96 0x107c3d043a19102) (w 0x13414843a38f46 0x21dc20f88668523 0x114422c87a08763 0x10fe43d887687cb)) (q (w 0x21d225dc69910e5 0x287417c44c18a0a 0x14163178bc289df 0x137a2e7c0731119) (w 0x3dc43944df895e 0x32dc06982a68bab 0x1fc599865c81a7 0x1adc38a86b511d2))))))))) (q (q (q (q (q (q (q (q (w 0x167c2af85068bc7 0x22b43cd83af0fc2 0x7ec01f85e30f76 0x1ae438a867f141a) (w 0x7141f3853f0d6e 0x178e41c8849106e 0x1eec0c888ad0f35 0x125c2f189e90602)) (q (w 0x36e448a882b1072 0x212441b800b0a8a 0x34d441445e3905a 0x13e22f1c9d50bc6) (w 0x2f441445eb8792 0xd4c42489d48bdf 0x178c41385ef01ee 0x54455645e3905a))) (q (q (w 0x17be424803882a3 0x17d641680f706a6 0x17d4300c5bf1559 0x54441445f58bc6) (w 0x209a2fac5e30bea 0x178e2f185f509ca 0x18022fac0db1345 0x184e424803913aa)) (q (w 0x185e56884ff054d 0x18860d1829915d2 0x1be231dc1851081 0x13fc004810b0f3a) (w 0x2f1c31d87a70346 0x6a446387c7006e 0x16ac31044ff8532 0x1e222d5c299155a)))) (q (q (q (w 0x21043e3818d1b22 0x226c2d587a711de 0x13fc43a84910c5a 0x178a248c2990016) (w 0x364633442f885e 0x31e417c44ff8346 0x117c58887630d7e 0x1f3444d84ff0f4e)) (q (w 0x124401c85bf04a6 0x184c14c842f0116 0x27c279442f8bc6 0x21243d3409f896e) (w 0x1e8407b87a28923 0x10bc6dc807289ff 0x7144bb8752885f 0x16ac220869e8b57))) (q (q (w 0x188614c85e28c27 0x18642a283350a2d 0x11fc2d385210bae 0x13942a28aad066a) (w 0xb34429447f8c42 0x212443f45178496 0x36c0d08e248a43 0x18ee20e88648baf)) (q (w 0x48a32bc4e510ea 0x195c2728849136e 0xe223fc62108fe 0x11fe310847f0c02) (w 0x157438a88d113f5 0x195e30085ee8c43 0x26dc446466f9106 0x10be23f842f0cde))))) (q (q (q (q (w 0x22342dd85c7122d 0x178c14c842e88ff 0x1b40cd8e22885f 0xe42df80808bc7) (w 0x3dc4ad83528103 0x19be68480391102 0x1a4e217827d0179 0x16f444f466f8cde)) (q (w 0x1b4c447469787be 0x414668819d0f26 0x233c35b8b350fa6 0x98c440869512ee) (w 0x9240e28c61019e 0x151444d8a730072 0x1a7e217866f10e2 0x22dc2f7cd090bdd))) (q (q (w 0xfd444d86970bfe 0x9e234bc66f10e2 0x1f5206ac25701aa 0x1a7c02c889b0a7e) (w 0x16f434b80d50072 0x10bc33788710062 0x1a403187028d2f 0x9240e28be280c7)) (q (w 0x1a61ff80b912b2 0x18cc29f84fb08da 0xf2c18a848707ba 0x10c41ad83c117ba) (w 0xfd42de842f0672 0x19bc438889b0a8a 0xf2c48c86328863 0xa9c190835f17ba)))) (q (q (q (w 0x21c41fa85450862 0xf32218c6970cde 0xa9c464838309d6 0xd7c1ad83390662) (w 0xd7e275863286b7 0xe434fc249075d 0x1ecc21985b504f2 0x11b424185ff0dca)) (q (w 0x13ac1fc888f06be 0xd74018889b0b7a 0xd6c19082a70672 0x1a5c21783f50862) (w 0xd7e33788710a8a 0x10cc2d984fb00d1 0x16f41e6853f074a 0xd7418e83151136))) (q (q (w 0xd6c19082a70672 0x151434b842f07ea 0x223c1af866f10e2 0xd1c2cb40698862) (w 0x121c29f855d09f6 0x1a46dc83bf00e6 0xa9c19c835d0766 0x10c41ad83150642)) (q (w 0x21c444d83f50a8a 0x3662034c6970cde 0xc42080c4eb0202 0x182c46485b315b6) (w 0xa438143478a8a 0x16cc2958c5f009a 0xe0c1e68587074a 0xd3c080888f068e)))))) (q (q (q (q (q (w 0x15141fa88070692 0x1a4031866f10e2 0x1ac38140638d2e 0x1a42a283550672) (w 0x1422031c0630d2e 0x1a5c03480630642 0xc42031c66f10e2 0x1a60828d1100c2)) (q (w 0x157438a88d11755 0xce62de8c948203 0x52094c2c90251 0x9241418281008e) (w 0xd1e2ea8862802b 0x188c2b885d90375 0x2dc14341bb8c4a 0x2de13e807f0506))) (q (q (w 0xd2621782d300c5 0x173a1a7c58319cd 0x12f43e388491b72 0x6ee0dd87c686ab) (w 0x6ec0ce83810a49 0xe41aa890b0b9e 0x137c1a782d1199a 0x6ee163842f0c5a)) (q (w 0x173c1a7c5bb1a3d 0x333444180391092 0xd6e1a481bb06ab 0xd7e31488d30b9d) (w 0xd7c1c1cd090071 0x6ee1a481bb06b6 0x32ac44186570b9d 0x173c31483548693)))) (q (q (q (w 0xa6c01c88831092 0x333401c43498692 0x10bc427888286ab 0xe21a4c34900c6) (w 0x38f401c435b94e6 0x25dc441885f06bf 0x173c21782f90d6e 0x2e1a1a4c1bb0692)) (q (w 0x340098017058a 0x2fd21d2c47908ea 0x2e42ed855d14ca 0x77442343cd9bae) (w 0x29e42e98a0f0af2 0x2b41fcc8cf12ee 0x1ad435b87630ee2 0x224c17c8c9f19a6))) (q (q (w 0xe41248dd7079a 0x10bc13e807f0c02 0xd246dc85cf0bb6 0x152c1fc43cd8376) (w 0x1adc3b18771015a 0x327c66984ef0d6a 0x176c13e807f05f2 0xa6c01c8dd70492)) (q (w 0x36e42e7842f079a 0x21aa1e6c1bb0692 0x177c5028283015a 0xfe6124827d00fe) (w 0x194409a83eb0191 0x18e418582a10cb6 0x774056864510d6 0x9f403f8a050506))))) (q (q (q (q (w 0x99413181c307f2 0x233c12489771c72 0x9940e183f90bf2 0x25dc4688e3904c6) (w 0x1ad435b8893119e 0xe412482f91092 0xf34031862d199a 0x10bc2868db90b9e)) (q (w 0xe209ac3490376 0x169c2e841bb855a 0x1514217827d0de2 0x73e1ee81ce855b) (w 0x1882185c3311c69 0x23442ae86cb0416 0xd260cd86848417 0x4121e6c63b0269))) (q (q (w 0x1b4190830d019e 0x2c0cd854516ba 0xd261a483cd061b 0x5dc332810f0275) (w 0x86c18082e70d6e 0x66c0438061014e 0xc3431d406f80de 0x1164524806300de)) (q (w 0xd2402b87a70322 0x15e09a800b085e 0x123c20486af17a1 0x303426e8563092a) (w 0x1be124827d00fe 0x1104228802d10c9 0x38e413280b900de 0x1adc35e89770e16)))) (q (q (q (w 0xe412483bb0da6 0x64c449854514e6 0x15c3c48135085e 0x6542de8ac0805b) (w 0x116422887a710ca 0x99403780b90882 0x1adc38789771c72 0xe412486d30d7e)) (q (w 0x2c0c9854514e6 0x10bc44983b3026a 0x1e9c07c863a80af 0x13940378844810f) (w 0x107435e88650e16 0x21c22c8301181e 0x10bc44983b3026a 0x2b7a037c0570f12))) (q (q (w 0x3e43d340878bb2 0x1e2409a806f0322 0xb409a863b00ae 0x3d41b98382805b) (w 0xb43e382d10316 0x17bc43a8135085e 0x15e0cd8106805b 0x18ca037c8490f8d)) (q (w 0xcd415685b316f6 0x1344217827d0de2 0x29e01685f3026a 0x1bc01c829b02a1) (w 0xb4217827d014e 0x303c1fc85f8805b 0x92450c8a170046 0x23445cf86b5119e))))))) (q (q (q (q (q (q (w 0x1be2f982fb0d6e 0x3c403784590879 0x286450b8023015a 0xdcc0c5824905a2) (w 0x10bc168803900df 0x342409a802d0316 0x2264515834e805b 0x1e0a053c60d005a)) (q (w 0x24a45e340ad8d8e 0x10cc29585b30662 0x2bdc70b857103ae 0x1f1c45687a70322) (w 0x3dc24b8c2110ca 0x18c21782d30016 0x15140168899026a 0x2f443a40f9814e))) (q (q (w 0x2f6217827d01f2 0xdbc2b881d70b09 0x6440678af71c2e 0x11b419087a707fe) (w 0x1f1c1ee8919115a 0x125c61088650a8a 0x16ec349887501ee 0xb4c016800b1132)) (q (w 0x4d40538063085e 0x121446b40a7817a 0x3e63148686817b 0x165c28383b70a91) (w 0x24cc5a385530b32 0x23a438a873716c2 0x1aec2a6857b0af2 0xbfc57b86b50d6e)))) (q (q (q (w 0x4ee169827d00fe 0x18c1698853014d 0xe412483f50c52 0x546217854514e6) (w 0x23a43218b470a4d 0x72405d86b5008e 0xbec49e8b510396 0x51e0c8814700e2)) (q (w 0x75c18a8bf91419 0x16cc27d852b18be 0x2eb466a83310b06 0x1ec406d81cf1382) (w 0x714319853f0d3e 0xfd40a8803d0072 0x134421785c70b7a 0x1514053802d026a))) (q (q (w 0xb43498122807b 0x6844e4402d807a 0x10bc23080a6807b 0xb42a2891500c6) (w 0x3072016c02d06be 0x3451640639b9a 0x3a401981f4801b 0x4c2c94033933a)) (q (w 0x11ec6df846b014f 0x29e00b80a681d3 0x29a09ac1a50bd5 0x69409a8ac904be) (w 0x36009800c82a3 0x5de2388485014d 0x29a0d2c3770ecd 0x26c07441cb895e))))) (q (q (q (q (w 0x99204dc62d0ce6 0x92414b8b11026e 0x9241698a18826f 0x29c589811883eb) (w 0x1d5c1db81ac8233 0x15742988a6b11f6 0x6b62ed84fd0ae6 0x115426a851f0229)) (q (w 0x13f4644857d035a 0x15cc2ae85db0a62 0x15840e48abc822b 0x7260ef8af2835b) (w 0x4d210dc2c90635 0xc846e4413588f6 0x170401a83fe84bf 0x122201ac5e708da))) (q (q (w 0x12bc199429786d2 0x14c45cd42ad805a 0x45447587f4861b 0xa5e2368296822b) (w 0x232218dc0db1381 0x2d3401c43218752 0xd2621584aa8667 0xe21a7c20b19f5)) (q (w 0x60466d435f9262 0x39e073803886df 0xe21b9c62d1999 0xb440374127824e) (w 0x36606c803880df 0x343a1bbca390071 0x95c01c43838336 0x24c42db8c8a84af)))) (q (q (q (w 0x31ca1d4c5bd0066 0xb1c14643cd8532 0xaee15d803887eb 0xe214dc29b0071) (w 0x9ec01c427784ee 0x9d613a803884f7 0xe2070c0e10071 0x9c401c427984f2)) (q (w 0x38e071803884e3 0xe2075c26101d5 0x37401c40cd819a 0xfe62df803881bb) (w 0xe2215c5c30071 0xa5401c442f8b8a 0x94e1298038852b 0xe214ec2610539))) (q (q (w 0xaf401c42bf857e 0x10c64808038857b 0xe2219c9130071 0x28dc01c443d8c7e) (w 0xad615a803888d7 0xe2236c9fd0071 0x2b7401c4471964a 0x121e51a8038890b)) (q (w 0xe2244ca750071 0x365401c42b7856e 0x12be58580388957 0xe226fcaf50071) (w 0x2c3c01c40d181a2 0x13ae5dd803889cb 0xe2277c9af0071 0x2dbc01c44fb9682)))))) (q (q (q (q (q (w 0x147e3b080388a13 0xe2137c26f0071 0x23dc01c45258c8e 0x14ae4d580388a4f) (w 0xe22a2c6a10071 0x25b401c454998a6 0x15f660480388aa7 0xe22c2c261184d)) (q (w 0x98421d458799be 0x164e3f380388877 0xe22d3c5ed0071 0x36f401c45b59aea) (w 0x170e56980388b7f 0x38c22e2c70d0071 0xa2401c45d184c2 0x17565a780388513))) (q (q (w 0xe22abc5570071 0x9846754225844a 0x14de29b803884c3 0xe22ecc7cd0071) (w 0x112401c416982d2 0x139e27380388893 0xe22c5c58b0071 0x26401c45df937a)) (q (w 0x138e27180388133 0xe20dbc1b70071 0xaa401c411f823e 0x14ce29980388553) (w 0xe20f4c1e90071 0x140c01c40d581aa 0xce01980388a07 0xe22f3cb810071)))) (q (q (q (w 0xea401c437386e6 0x21b401688668073 0x42c03285328753 0x150c3824533820e) (w 0x1d1c474845a8bd7 0x29a22dc74f0e6e 0x7c2237c46f0902 0x1f0a240c28f156a)) (q (w 0x21da2f6c7c101ee 0x1e3a2f7c3a901ee 0xefc2f84601947e 0xe642b3895c877f) (w 0x15744f18597045a 0x257418b8100845b 0x15744688d731ba2 0x4b621a812c8733))) (q (q (w 0xfb45648dcf09f1 0x25e40cb43ed9706 0x6443614197866a 0x15946b88662886b) (w 0xf6c5c245f18aba 0x33c00583668c17 0x188e12e8c751192 0x188c1ed84cf054d)) (q (w 0xdc00b44cf9192 0xf6c3118b57099e 0x17243248748899f 0xf6c5ab80a68c47) (w 0x11ce267847308ce 0x11e62348479065d 0x266c140859f16f9 0xd4e07b8352899f))))) (q (q (q (q (w 0x105211ec23d0a59 0xe8c3d7462583d2 0x35c06583668747 0x18e62dd866686cf) (w 0x274203ec2d300f9 0x212443a463b83be 0x191614d81088c7f 0x357441487eb0a41)) (q (w 0x21f443a802d10ee 0xb403e88768c8f 0xfe462c888110ea 0x28cc05746578536) (w 0x20443f828f0a5e 0x195c41487eb04a6 0xa6c1fc8c591102 0x21f401688770c8e))) (q (q (w 0x306c102408190ea 0x2be16981b30b3a 0x1a9c0d987250409 0x6ce1698a0f0ae6) (w 0x1fea102c4411635 0xb443e1464783be 0x1b1c5fe86b48caf 0x21dc0ef808110e6)) (q (w 0x30f2331c87d005a 0xb443b86678ae6 0x604040887310fa 0x20a41688e0e8cdf) (w 0x21dc09f8d9d10ea 0x22043148045005a 0x4fe43e887f0cde 0xfe4290c52110e9)))) (q (q (q (w 0x19ce31f813e8cdf 0xb4408086a30501 0x91c414831503be 0x49c2db82530802) (w 0x38401c844110ea 0x19bc01688770a72 0x278201cc87d0be6 0x40609f818105a2)) (q (w 0x94c14682c713c1 0x218422881011052 0x4fc0c086730072 0xe643a808110e6) (w 0xa6414d806f1051 0x4fc0c0887d0072 0x21d201cc08110e6 0x1e8c41f8879086a))) (q (q (w 0x21cc01c87c3032a 0x217c43a406f8102 0x9241d788748203 0xa6414d8829027f) (w 0x1e8c040887310fa 0xebe01c87c3032a 0x21d41dd85731979 0x94c70f828f0a5e)) (q (w 0x66c3c2808110e6 0x220402280390f86 0x1bc43f83af1956 0x100643e802d10ee) (w 0x21f4016853910ed 0x9446b18b7c886b 0x276c02d805d0b3e 0x233c4cd843513de)))))))) (q (q (q (q (q (q (w 0x1b1c33186b50936 0x100441481df05a6 0x21cc0168877107e 0x66c3c281810102) (w 0x32ac44080390f86 0x21f4037887f075e 0x14bc1dd8d8c84a3 0x20a435d8e1f0e6e)) (q (w 0x2204128813f0602 0x21fc02283af1956 0x66c3d1878500de 0x60401c87c3032a) (w 0x21cc43e802d10ee 0x27343fb40398102 0x11643e82990072 0xb443b824310e9))) (q (q (w 0x1be43e80451052 0x29141638e0f10e9 0xb443b806f0ae2 0x220431480451052) (w 0x20a40ef81b310fa 0x21f40168877008a 0xb443b85390a42 0xe4299404590fa)) (q (w 0xe643e80450536 0x8a2022c1910f45 0x604299406f84ae 0x20601c8c290602) (w 0x165209fc4470ca9 0x8a62b984970e12 0x90e0ef80f514f9 0x9461ef83dd0019)))) (q (q (q (w 0x165a12bc6bf147d 0x76c44a43af8e52 0x1d8c28d8a2503c2 0x176c32485f90e42) (w 0x358413343dd8ae6 0x1d8c51041f383e6 0x99e2ed8a2506fe 0x41a1bfc3bf09e1)) (q (w 0x8542c8440181b2 0xb5c54b421584c6 0x1d4071815a886b 0x281402388de80eb) (w 0x18ac206837e808f 0x11a41d2449b896a 0x11a61e48c86874b 0xbfa256c4ad1019))) (q (q (w 0x13c60c0819d0cae 0x146e07081e906bd 0x384129829504dd 0x387421d86048a67) (w 0x2014541443b8bca 0x3ce0eb80f28c0b 0x209a1a2c5dd0689 0xb6c3d84649980a)) (q (w 0x243441342db87ca 0xb46fe83a887cb 0x3dc44046558a1a 0x107c414465790e2) (w 0xcd44004663904e 0x19ce51f87828cdf 0x1a163c180f70f09 0x1812343c5c70071))))) (q (q (q (q (w 0xa54414432b8656 0x4ac21f40818102 0xe241c283568257 0x16a42db8274870b) (w 0x336c2a488568713 0x13c1c484168a93 0x22c43643898212 0x1a4e1298ae88c0b)) (q (w 0xa9a34bc5db15d9 0xa5425746a198c2 0x343401a832e895f 0x3ea01ac33707b6) (w 0x107c3c140238046 0x6207dc7850f1e 0x1e52353c7390322 0x1efa354c1910316))) (q (q (w 0x3740668019030a 0x6455a828e8033 0xa540c0825314ca 0xdbe14a836e8033) (w 0x36c406e80cd054d 0x6614a801906de 0x136129804d051d 0x364147c29514c9)) (q (w 0x25943b740198032 0x1e1c0c687a486df 0xac2c385bf069a 0x60406e810300ce) (w 0x19e00c800b052a 0x7a4026878d0e71 0x13614a80d90206 0x334081cc810d4d)))) (q (q (q (w 0x1e940c68787051e 0xa540c087c5009a 0xd32026c0670032 0x36406686a90206) (w 0x29940338019052a 0x1e92026c295009a 0x1340c2818b0802 0x660c082950032)) (q (w 0xd61ed80350825 0x311a026c5e50719 0x29a033c8290122 0x1c42081c4bf098a) (w 0x68414e8c771902 0x50c5a5428f8446 0x1a4030894702fa 0x34441878d4700a6))) (q (q (w 0x16ec07c8419082a 0x2ada0a1c2230342 0x30b46bc8235067a 0x824046807900c2) (w 0x1d408e815b0e22 0x50c14782bf01b2 0x27fc0d087db0446 0x2360d0873480eb)) (q (w 0x4764ff84c71af2 0x1c420a1c1a11a21 0xd9c0a981430236 0x1e40d087db023a) (w 0x1d44ff84c71af2 0x1f6c4568c4680eb 0xda405e407580ea 0x3600b800c817b)))))) (q (q (q (q (q (w 0x10da00bc42f01a9 0x18b415640d5896a 0x54e2638aa2823b 0x1a4a0adc43f0bdd) (w 0xb46f24209852a 0x6c601681b0851f 0xa5a156c42f0bcd 0x10bc01942978b82)) (q (w 0xc3e2628c108067 0x349a07cc5bb01f1 0x14e4042433d805a 0x6de14a81b6810b) (w 0x2c521b4c00b0f79 0x14e46d4438d8a9a 0x104e0168e208803 0xa220cfc19f0ce9))) (q (q (w 0x8340974289805a 0x8362a585f0825f 0x482034c1a100d1 0x14f4352412191ce) (w 0x5b60e1816c886f 0x2f420d2c55f0349 0x26d459644c78492 0x14e41ee45bf84fa)) (q (w 0x1724309874887bb 0x17be11a81ee8bcf 0x14de12982950a6d 0x10622f8c48703a5) (w 0x15ba291c6270a46 0xd961b683650ffe 0xdb61688a7114a5 0x111224ec3b50939)))) (q (q (q (w 0x1edc4b7892f07c6 0x111645987ff07ce 0x1ebc06b806b12e1 0x97a222c453088a) (w 0x12cc2564007800e 0x2a402580a484bf 0x29602c85548097 0xa9a054c44d19e9)) (q (w 0x8c2148c10b0522 0x8c608581070f3a 0x182c0b3444d95a2 0x38041a744ad8422) (w 0x12ec446888301b6 0x15be2a085e68967 0x36c4e084ad0965 0x12ce2178532895b))) (q (q (w 0xbfc3c381811a61 0x1f140b382d10632 0xcd41878953173a 0x1a0c0e4888518c2) (w 0x150c2e487510d7e 0x9e414a81bd1056 0xf43c345e784ea 0x1f142a186758632)) (q (w 0x16dc129896f1056 0x22322f3c5e70d27 0xc3c4418177086e 0x1d4434181c9110a) (w 0x6f441585430b92 0x1a4c13a8279052a 0x1f5a21bc5e70882 0xbe416887c50992))))) (q (q (q (q (w 0x1d543a881810d7e 0x12bc415854319ee 0x1fb415f82bb0c6e 0x7c42ef42bb8b8e) (w 0x25ec492829509be 0x38043e286751056 0xaec21b85a912de 0xa3417581f08577)) (q (w 0xa9c630825b0a02 0xbae084806b00ca 0x27241f1878d06dd 0x106221bc181035e) (w 0xcd42db85b30c3a 0x10dc3ac44df924a 0x68418c8786886f 0x171c13041a19312))) (q (q (w 0x10dc41581a10bcf 0x12b445f85430576 0x68414e8cda8577 0x151a0d0c5c704fa) (w 0x171c0d0882b03da 0x131400989750a86 0xcdc03282110832 0x25d426f85468343)) (q (w 0x10944bb8776886f 0x10dc41582491106 0x106426280130b8e 0x68403283370422) (w 0xaec05c8da301b2 0x17f20d0c4ad117e 0x60452642bb85a2 0x10de084810b01b2)))) (q (q (w 0x42c21b82d11311 0xb446c48a66886f 0xcf40ea861e895b 0xf8c15341d58992) (w 0x26244b7892f1986 0x383c14d433d8f8a 0x22140ef82d1086e 0xa640a04437805a)) (q (w 0x258420c84371056 0x1fb41f184c30b6e 0xa6441541418b52 0x35c21b81090bfb) (w 0x1fb41f184c30282 0x383c02c86448283 0x21bc2d117ce 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,51509329287318229683920250671667920900),(3,8560325195777566638213),(4,1013422626704695429),(5,163),(6,119860929085644),(8,1013431975707672733),(9,119860593524871),(10,767548819398283230912360726549),(11,959370085729984564),(12,12281348129),(13,162734700404741),(15,1459212463857246217),(17,3099219652964123844614),(18,3099395315889445421062),(22,2040039),(24,139649050722388),(25,990909028358987828),(26,1139532765945569442),(27,15101288663),(28,14362280022),(30,10537304209),(33,69825498357791),(34,963856088674517025),(35,1396149973036736519),(37,7674638256168252833927),(38,9445881522748867059900),(42,896320791733747847),(43,101165741277329),(49,1044958823239434373),(51,1139528365683712054),(52,7785255668566660890769),(55,7859029134062616993844),(56,4685896367175616430100),(57,138555177050236),(58,76472675477760281395994678),(59,1040449725516628100),(62,69825901404215),(63,1491011),(64,117653515976756),(65,1040448624193167485),(66,196819494387759),(67,9260828534336224198736),(69,136903426236500),(70,923325345322639495),(72,139102516093015),(73,9408979024647776305248),(74,67103315809226976193020038),(75,515045321926098099812703469702),(76,16912449588),(77,1148554809277939869),(78,115465624213968196417077318),(79,68010194889077214766309509),(81,202318663221351),(82,123709353598985),(83,14631420108),(84,309517956481375282138479706141),(86,96721887637245758666342455),(87,4685968447862754172966),(88,968383332164542609),(89,1098995421161300116),(90,14647097636781151133702),(91,93695662009130803884376068),(94,626459623230327427493937692812),(95,1153045213960839328),(97,1013430876330262687),(99,69825901371423),(102,10000425012),(104,968361341596360756),(105,1098999269652930694),(106,1148541615004549206),(108,10537312308),(110,10000310324),(111,14295408774),(112,14295408692),(113,86321663090740),(114,2924576),(115,117108525670452),(116,123709890871453),(117,7822122130718134927413),(119,14647106643980540108804),(121,6161784534403293888574),(123,16979255381),(124,9408979025201693687970),(125,1117010369560313872),(128,1387226338746097717),(129,140202699579596),(134,81922139545653),(136,1144031413340717084),(138,2576175536713918192893777844813890),(140,8560302679977849061511),(142,140204444491995),(143,117110270623796),(144,76774538038323107482206355),(145,138552828133500),(146,67),(147,4949363559028124375487693542096948),(148,32439284269078),(149,13873091080593507033189),(150,995397782834741403),(151,77078245408419438575182007),(154,1153045213423575185),(155,940927521831035338323241902109),(157,38387232150448702870708256),(158,1148555357825917087),(159,2150175606465101724096830399414301),(160,5172631010778519026200217549275167),(161,10537279621),(162,7181353014),(163,172881056715544448323342363025822066294813),(164,1441221706256932893),(165,1139537164662710374),(167,572025879401316414),(168,9445746396616157536401),(169,118211392823431),(170,628950013739552868661871739084),(171,557140121105158535093331165341),(173,1139537163924963430),(178,486445391383494692),(179,1008926177124515936),(180,1098979476430290996),(181,136347831435317),(182,6287809446716622978699781021671442),(183,1387195550205722644),(185,9224385467181551575197),(186,8486204891529061244949),(187,139103053660317),(188,64987622063105061868945542),(199,12986944728738600034321),(203,127008023118020),(207,557130448407167381323044233351),(208,1148541060818870368),(210,13578406976898957156405),(212,127008694264015),(213,69825901346871),(214,495452590638014509),(215,87971467526290),(216,9408960997608574615735),(217,4685941425712012894246),(218,995365345026842728),(219,896316942033526836),(220,9445746393866707402911),(221,64987621964039613358063668),(228,162734633574436),(229,1148541615004565708),(230,10773348927599370608644),(231,1098998719897116820),(232,623995532539951397781544075412),(233,11544076420),(234,9445881521099935244447),(241,13208337187768711438383),(242,421967749342211455522458759613479662010372),(243,10847144912193109417990),(244,116010758864948),(247,100067236438150),(248,126455515504774),(249,51177428028172845508226539878667591684),(250,571987392802848788),(254,1769972931565568044),(255,138551150108828),(256,69827377815653),(258,1153045206041075745),(259,9445746396066267529375),(260,127005875036212),(261,15385543905566645878885),(262,37782953514402599168942084),(263,1013430876867125393),(264,17114554583),(266,111232539094348426329341997),(267,1950118015299518476),(268,8302034749398522790045),(269,1751958533391704108),(270,486445391383289892),(272,229254952820756),(273,999920074226901139),(274,139102516387892),(275,999917325514866823),(276,314468205850262749114316488736),(277,495455339417083924),(278,4237642542518107394413941488705997618891145260),(279,262474421489161483201370275844),(280,7932928714642596012164),(281,1441291533098074198),(285,136901949841555),(286,76775312959217785179201702),(287,139102516387987),(289,3800421126440300576799),(290,1148541614467334301),(295,1878070867561734170),(296,117112150016204),(297,12282388532),(298,9445881522747256512685),(299,29058375697),(300,210015244730415),(302,123709353992340),(303,9150598493086072537208),(304,1116992773884641333),(307,93394205601235259647254594),(308,136904768659639),(310,563009333223464977),(311,1098979476094746676),(312,846777896022474804),(313,101167351095335),(314,9002857885867223187508),(315,9002839868169239298100),(316,9002857882567748780084),(317,104465954168884),(322,886430054901723530367471509602),(324,9371986438064416743476),(327,1139547601768284214),(328,7010591510957118341252),(330,12416639028),(331,140754468692181),(333,16711622708),(334,136351858475061),(335,15237452002731508555814),(336,15385134030717125541914),(337,1013423728363823249),(339,9798992004),(340,12349341748),(341,981889732597473426),(342,990909030104014900),(343,196266382622740),(344,123709487833223),(345,118209849516192),(346,851275997957562420),(347,1139514621251829812),(348,1139514621251829917),(349,247727118711250964),(350,139100905906228),(351,139100905775156),(353,15237978948629942820926),(354,118207298977924),(357,1751958533391613983),(365,1135023664799686749),(366,9335169515514951745656),(368,7748667831708851914846762539794462),(369,15385134050510213914643),(370,140200551833772),(371,1148522919883980959),(372,1139534415614607388),(373,1148536114828992660),(376,572025880273805374),(377,572025880273846376),(378,1144037465621373086),(379,169328750534676),(385,175926021447697),(386,9335178530961013309619),(387,127557309071495),(388,32039670540121858879045636),(389,1148544912465322129),(390,1603350193733673028),(391,140203236450511),(392,950348591616016516),(393,572025877991514129),(396,544992733207715857),(397,14295867549),(400,117111814070405),(401,9408961008051854213216),(405,6612380004436461027237247475892230),(406,1468229558850871302),(407,981902929958592674),(409,9002857885867223064628),(412,1121517267924459716),(414,9408848402116439179294),(415,9408879933364500881543),(417,77077323035183104834928797),(418,208915598630997),(419,1139533865390080096),(420,940940215515247798287283634206),(422,85771571437601),(423,7858979576872717582437),(425,8322211925),(426,17181909044),(428,208915598639149),(429,16712007732),(431,120960574963764),(433,29059178551),(434,1117014767808667768),(435,923326994590113926),(436,127008492937348),(437,932334193106534532),(438,463924091624529951),(439,123155906691105),(440,3088446),(441,140204444491828),(443,136901949841460),(444,911161349451803100959029608476),(445,1860056470931300383),(446,25301082167),(447,1153045214564942042),(448,1153045214564819104),(449,87421107708037),(450,130305886830728),(452,7932946729590055821364),(454,38085258954455229361668140),(455,1139528917520236703),(456,69827109388343),(458,1468229559052197894),(459,202317119610959),(460,567611759361752436411184634296069907660844),(462,1134975279375319060),(463,563009333559525405),(464,1144031967324389497),(465,1117010369560412188),(466,139103322218702),(467,76775054691298201841582238),(468,116556286443604),(470,9335065932723589333078),(471,61147003082418737598331421264404037676),(472,1035945576267456614),(476,14899929235),(479,15101280465),(486,1121496924475785351),(489,15385147559110341468186),(490,15237582618668393226302),(494,2576175536713918152346536046403604),(498,7822239228153448603702),(502,77380403053824951515848824),(506,101167352135743),(507,169334790725685),(508,16712114228),(510,120960574849172),(512,202317052379183),(513,1130537661654278292),(518,140204712927451),(520,633901772900421572850433499272),(521,1121496923267899494),(525,9445881505704490549431),(530,1387164214124494868),(533,16980549684),(535,16443416628),(536,134698496884788),(537,9408979012007419551796),(538,210015244501039),(539,75261092971182775807172639),(541,5192928284428424310152833770160181),(542,9002857885867558862900),(543,1139537163924217958),(546,631424379302983174978024480853),(548,959367336816795700),(550,968375087236645021),(557,1697926886896500815),(560,69825766809653),(562,2515281263158786803703400460992540),(564,1013431976714674321),(565,1121499673590530100),(566,1121496923536261172),(567,121510330744989),(568,140200014766132),(569,15101255893),(572,9335065932723656384674),(575,9187487424301442580576),(576,8486331036855090659488),(578,117112082825268),(579,9002839868169843277876),(580,623995531322313147284305641524),(584,85770296008732),(589,1148557008301686999),(590,12986944727638216015903),(592,945894395664112087016959434846),(597,9372044968920882511924),(598,30240126844959),(599,1148518521837469748),(601,14295687220),(605,1139533865389334624),(608,139102583201892),(609,116009349562505),(611,14905446623357945872406),(615,1022632168038130917407990407206),(623,1148544913002389670),(624,21104030009140724628202379155176013868),(625,950360687451996212),(626,8117526748222268145716),(627,123709756710964),(629,134698496589876),(630,136901614297140),(631,9445872513899069415476),(632,11806929634748820799543),(637,8597151129379880058932),(639,1139528367697264668),(640,101167352037523),(641,123709353992244),(642,1139547610023682263),(644,118207835955252),(651,69825766842421),(653,120960574742580),(654,25502392427),(655,81922609545268),(656,138552827101237),(657,77078245412923038806556839),(658,945840594076459060),(659,118211795263540),(660,1139532216055480416),(661,120960709206068),(665,134154714275892),(667,117110606323764),(674,136904768659508),(676,9150413810861163348020),(679,495455339551670342),(681,1153060607123234868),(682,123709353599112),(683,12752183348),(684,8121024574),(691,114861087508177387602452557),(693,37480722248663321169739820),(695,959335448227651637),(702,7859209280796557885492),(703,7748194942240954539450896461873196),(704,13503584176538181550126),(706,954848892909838389),(707,12282355764),(708,3099300731501915922460),(709,76472859846120726573711412),(710,140754200207543),(711,88521222946846),(713,73752739962065409423441972),(721,588028202835370778104799794103038349844486),(723,77075441242078467832651828),(725,15385575466496756064309),(726,88519075528796),(730,9334777667152326852638),(732,136346153525335),(735,1148519072331612332),(737,1139511871801630772),(738,1139511871331786804),(741,1603350193733673013),(742,9482761497894420971616),(743,138555176222816),(744,860291444220592181),(745,1720444884832075831),(746,140754199961652),(747,1121513417485820049),(748,1148554809278128180),(751,101167352037428),(753,136901479882897),(755,819743103044755509),(756,139102516822173),(757,8120467464),(758,1139528367697281054),(759,105015575634054),(760,73751264200042958086504500),(762,123709353820317),(766,1121519464933490742),(768,1441288229865062429),(769,487301963811353673864000347711182460829700),(770,116560514449492),(771,572025880273813596),(773,140202162692303),(775,14610298719827860504613),(777,15385543892920852848693),(778,140202833797267),(779,1013411081966821510),(784,1878069771070382116),(785,4612231011163078828052),(786,999917327058370612),(796,1148557009912299708),(797,4686036001307006263349),(798,1787965337157812228),(799,117656133484597),(800,1751958533056086060),(801,1823994134176776196),(803,4686022494356885004343),(804,9298113876332685008950),(805,169330361147412),(806,3514653),(807,176478864867408),(808,15237573608719084118071),(810,8523350610944776216669),(811,1144053407936053374),(812,1153060608667254963),(814,63477857651016838702289960075111202847),(815,1878069769794920477),(816,3318043),(817,963886880704634934),(818,3416349),(819,572013784034705439),(820,139104663568468),(821,3547421),(822,3383583),(823,1148544913673740498),(825,1441268438655467549),(827,3252519),(828,1008923424519667808),(831,3449129),(832,9150598493085333971064),(833,3547433),(834,1139528367697166352),(835,16711860310),(836,1783483730447679532),(837,1819512527466643500),(838,1842030525603495980),(839,3991977687542609296299935846518997834526769156),(840,247725469376684054),(843,1711437685778456605),(844,1139533859148005463),(847,454916892369788957),(848,127008022511748),(852,86871888371745),(853,3547447),(854,8264708851355110244382),(855,14942340130748496445506),(857,238051045859381),(863,3547457),(864,3252549),(870,3252569),(871,3318087),(873,21475631121),(874,3318097),(875,14610298737421724516418),(876,3318105),(877,3318111),(881,21475090449),(883,1121517267924459677),(885,169334790348853),(886,468429891147571232),(887,3383639),(893,9371959419221404950654),(896,1139547610023633044),(898,66527433097224),(901,3514721),(906,3416421),(907,3449189),(908,3481957),(909,140203236532439),(911,495452590638014502),(913,207266330877997),(917,1445725307562344510),(918,101166143930501),(923,3481969),(924,1008886589873487968),(927,140754200363221),(929,4612172441275695628310),(930,1117015867253227606),(934,14698602655),(938,8121024544),(940,991264),(941,391843407708020765),(946,1013431972687224913),(949,21475090461),(956,1878058225996693557),(959,572023680109109265),(960,572023680109117471),(966,7748456757111532191891),(971,69827377815607),(975,9335065928322052685958),(982,175928370511889),(986,1841981044291584004),(987,1139547059529613432),(1004,74960115971429626705862685),(1006,762603103169222970812622077958),(1007,421967749342159458715783104809592705564676),(1008,126034354072502170003349510),(1009,8744747586221180690580),(1012,139102583947364),(1013,139104932864183),(1015,9445881507354093740192),(1018,1711437685778587740),(1022,1139534415213011092),(1028,9408979012007419895968),(1030,1117012568181407864),(1037,14905446623357811671084),(1041,66527433596957),(1042,68726255484960),(1054,563000534513221652),(1056,562996686222524445),(1060,8389435445),(1062,1396163716932059167),(1063,69827377799223),(1065,55529498386482),(1067,1116972980930379896),(1068,8781650092015765151889),(1069,9445872513900345000140),(1071,169331569123381),(1092,20771337609745775615891122542405337132),(1108,262474118076966323544475885574),(1110,1139527814586032285),(1116,14130701413602044952646),(1117,175925551685661),(1118,1008923976489967670),(1119,123159665344633),(1120,123159664599125),(1123,8523409190179820552351),(1124,14765695109),(1125,14899962071),(1127,3383607),(1128,3416445),(1129,123153691705397),(1130,1720444884832018494),(1131,544759509646406076895413289100),(1132,1860056471401062422),(1137,1148557009912430812),(1140,3383679),(1144,14430101663),(1145,15101255887),(1146,123705862897680),(1150,120960574849181),(1153,123707407458440),(1156,1121517267924459668),(1159,9408956492908697215096),(1160,123705729646728),(1162,140204713124072),(1165,1391668913867513909),(1167,3416405),(1168,2892097),(1169,24697970795),(1170,15503909074),(1174,14899929223),(1175,140202162249863),(1177,1720444884831944759),(1179,3137857),(1181,2629943),(1185,81919253839900),(1188,115460348701911729182859374),(1189,4685968447862150398014),(1191,4058752127207566000183),(1193,140202162569375),(1194,1116974629257904180),(1196,1143996227424780340),(1198,262470492037476332793191841836),(1199,69827377815614),(1200,968383332164452484),(1201,9445872506202152952006),(1203,544992733207896084),(1204,13208413748962578186278),(1205,1153060607593455764),(1207,140202162667679),(1211,3416373),(1213,14430126215),(1214,117111746961555),(1215,169328347815956),(1217,29140413841428),(1219,76473782561664169179316385),(1221,3449209),(1223,21542936680),(1224,66527433310240),(1228,123709488152735),(1229,3383655),(1236,1153061707440586911),(1241,572025879065509920),(1245,55528894234644),(1247,1711437685778554909),(1248,117111746961556),(1251,3407904),(1252,10738630801),(1253,2621601),(1255,169331569106994),(1257,1121512867863625780),(1258,136901613240372),(1259,1121512867863625782),(1261,1396185707164614694),(1262,3121473),(1263,572025878327312416),(1265,202318529020005),(1267,55528894382118),(1268,175930384064543),(1270,101165808459909),(1271,468408448657391624),(1272,2433056),(1273,1144019319786815620),(1276,169328482099236),(1279,1139531116677685405),(1283,1603338098971279413),(1285,116556621840437),(1286,162734499340326),(1289,100063947628598),(1290,563017030140674077),(1292,279252317310812180),(1295,1153060607929000084),(1296,208915598884909),(1297,1008862947822723125),(1298,3547445),(1300,176480005750876),(1309,1720444882952634419),(1311,21475074065),(1312,3481897),(1313,1396163716931960863),(1314,1153061709319880894),(1317,77078245408419437031456927),(1318,279253417023815712),(1319,8117414157133750182035),(1321,1396172513494884405),(1322,1148557008704381135),(1323,959367336615452819),(1324,169333045501972),(1325,2621631),(1326,136904768659640),(1327,208915598884965),(1328,139102651064477),(1329,101165741351060),(1334,14899929301),(1335,113260906021007),(1342,279253416017133590),(1343,8302025743298779676831),(1344,3984965149814423863332),(1345,1612358492500041798),(1351,1720444884832018526),(1352,2150128559605231334346751075393563),(1354,139650795937950),(1358,127008694296791),(1359,14430027923),(1362,896317493198864519),(1367,4058770142157375029286),(1370,101166278246535),(1373,12617996332615759978518),(1376,9003002016997144002708),(1378,1153060607928934560),(1379,9445746393866908729503),(1384,12349341829),(1386,8523224525002509770911),(1387,14430126287),(1388,1035944471051493460),(1392,1148557008301629650),(1395,140202833797318),(1396,1040432681274720391),(1398,1711436586065502237),(1400,1711436585125978141),(1403,572017632124321824),(1404,572013783833624608),(1406,140202833797330),(1407,138001461469350),(1409,101167351193639),(1411,1148555358832672879),(1414,66497856797758229383905413),(1416,208915733127260),(1420,1333122671084675080),(1422,572025877991522335),(1424,1720444885033402430),(1425,8264943077023539789887),(1433,139650191056927),(1435,544992733207715869),(1437,100063679160374),(1438,116556353577044),(1452,1153061709319749822),(1455,1044951675071275144),(1457,15053020599039849799746),(1458,16846086342),(1461,24696938600),(1464,1396163717401862163),(1466,2031721),(1470,13208337187768711561271),(1471,13208337187768912887863),(1474,140202162667727),(1475,9335034403677772824780),(1476,9150553449942234685560),(1477,1071983719068778662),(1478,886440029462144621684600930405),(1479,3547168),(1481,1396163716932059143),(1484,66527433039889),(1486,140202431144134),(1488,4612240021110173220910),(1489,126035128849273411945013284),(1490,208915598639163),(1495,9298163434072474353694),(1497,1396220891536703526),(1499,210015244607582),(1502,8781690632659889864870),(1503,8228216230858358964254),(1506,572008833883742228),(1508,14430027871),(1510,14429184071),(1511,210015244632123),(1516,13134550210374361710597),(1519,9335169515514481582200),(1520,1116979029250982008),(1523,463926291654434824),(1526,16040902799),(1527,108207052178212438181470246),(1528,968374535534575763),(1531,122408425186410819356295234),(1533,8228216247351033626654),(1537,1720444883556851799),(1542,68726725247008),(1543,68725651120160),(1544,15503966423),(1547,1044951675071168644),(1552,572010484828921887),(1553,140752589545631),(1554,463904850170871830),(1556,2629753),(1559,112713230590085),(1561,1396163716931960851),(1562,7822356348138817724551),(1565,208915598770235),(1567,1783483730783207455),(1570,1396172513025081391),(1571,1139528367697477686),(1572,14315123789751604518916),(1573,1148557009039925461),(1579,139104932864184),(1580,1148554810553540792),(1581,66800826099900788803485832),(1583,1121513419298078868),(1584,15503909011),(1593,828762948696703111),(1594,14430150791),(1597,1657384043480358929),(1599,128107534762121),(1604,1720444885033345118),(1607,1121496924476006559),(1608,14430150854),(1611,9408965504507206557855),(1613,1603340847884836900),(1614,1098999269653364869),(1615,3547198),(1616,66527433056285),(1617,1121517267790217349),(1618,88517128732700),(1620,27649843304),(1621,140204713124024),(1622,139102516387973),(1624,1396185707164639254),(1626,544992733677477917),(1627,120960574529669),(1631,4686036011203080994878),(1633,10738704517),(1635,19932323944),(1636,76473782561670216627486877),(1637,4686035991409052614685),(1639,76776087821558519753834656),(1640,10671521937),(1644,140202162692255),(1645,12349341831),(1646,175926021447709),(1650,1387155418031472669),(1652,1013430876867518624),(1654,3763487110841554223108),(1655,2576128491667288936085707345477676),(1656,14647034586384019038212),(1658,37782953658532082238308398),(1659,3080313),(1663,86441664369572614550798343),(1664,1333132017067810824),(1666,15906414764),(1667,229254952837173),(1669,175928370454559),(1670,139102651064525),(1673,9371954918371362455710),(1674,169331569106964),(1677,572024229194088480),(1682,14315105791298295660560),(1684,1819524075560099884),(1685,169328482099220),(1689,10738630791),(1690,15503909077),(1691,123709488226439),(1695,671102871911456821),(1696,123709488275615),(1697,572023680109109277),(1705,88512699531280),(1706,1139547610023633080),(1710,56631627276341),(1711,127557309087889),(1714,33550864654078496276004868),(1715,13208364209916567142455),(1717,544992733677461521),(1718,12349145121),(1719,1819512527802261548),(1721,1711436585126027349),(1729,4464580496830585421862),(1731,33551491928950896100589612),(1732,2547774),(1733,572025879065452597),(1746,123705862881296),(1747,9371648620262064889941),(1749,1720444884831682607),(1750,123705863471134),(1752,123707407458452),(1753,1013422629388877957),(1754,9150598490336890331256),(1755,8302021209459294101648),(1761,202317388120143),(1763,21475876911),(1765,77078245408419437501218975),(1769,12349341705),(1771,69822679785492),(1773,1657385142991986705),(1775,9335169517714511872120),(1779,1720444883556876319),(1780,9371648620261259255829),(1781,1396185710385881141),(1782,4685936917165052977205),(1783,1029997548557217048855180664870),(1787,463926290647785522),(1788,130870130980293950138646534),(1791,136349240860792),(1792,123153423343712),(1796,41210530509533317509903960959219826808),(1797,24697053291),(1798,9150301219222755287160),(1802,123709958094993),(1806,9445881522747927412910),(1810,136901479891092),(1814,9445872513900345000145),(1815,1153045214430625949),(1817,1387155418165714973),(1820,169328347856941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10dc415829905d5 0x59c192833706ce 0x5045c28211082e 0xb444287ed1106) (w 0x5060d0833d1116 0x37ba0b3c92d03e1 0x2a040e0821b0416 0x10a441586f703be)) (q (w 0x21cc44383e70966 0xb444284fd0282 0xd6c2ae852f01b2 0xe6219bc1a11116) (w 0xcf62ae88d11876 0x1a8c6f78c3303c9 0x15d413b8247067a 0x6f40e381c10aee))) (q (q (w 0x13f40ef8a81155e 0x5a4415433d8aba 0x14bc19b8863067a 0xa6c06c83f906b6) (w 0x50443988871086 0x684445802d110a 0x216a19bc8831092 0x18a424180db1382)) (q (w 0x173c2dd83470bca 0x5040d0888b066e 0x1abc07784c68283 0x17ec2ee85630dae) (w 0xb240b640ef8bf2 0xb446c48a428343 0x173452e433783be 0x220a19ec9150e7e)))) (q (q (q (w 0x12ec21bc88d0ade 0xffc63a86788967 0x10dc2e0860b0a52 0xa9a21bc4b307b6) (w 0xf7e2db83df079a 0x20ac14c88d30645 0x722259c88b0b7a 0xa046198c450342)) (q (w 0x1a6c4678a410343 0x131e0ef82490d2a 0xb44428a230965 0x2e7221bc4371116) (w 0x10bc1ed81d109f6 0x1adc10588828967 0x1f1402b8787147e 0xa2a27dc0e1066e))) (q (q (w 0x7fe24481ff03e2 0x20ac1298537079a 0xc8c259887309f6 0xa6c442852f0c52) (w 0x1fb4016833d06aa 0xa2e21780e10f4a 0x94c29b8c7303fd 0x7fe21780e1052a)) (q (w 0xcf61ed821103a1 0x14ac19e8ad70a51 0xcf621780e107b6 0x22344418541069d) (w 0xa2c445833d0976 0xa2e0a0843701c2 0x143449285a90b25 0xb42a1888a867b))))) (q (q (q (q (w 0x6144dd8882869f 0x1f14306833d018a 0x222a19ec33512a6 0xcf4415802d166e) (w 0xcd44a987c5069e 0x1e94016888b117e 0xcf614588630282 0x254c1928d831105)) (q (w 0x1f121a7c1df0a76 0x221429d834f166e 0x9ec1638cb4869f 0x14ec30682950d5a) (w 0x1d521e6c82b110a 0x188a21bc8850a76 0x292a244c0c508be 0x6143e284b38992))) (q (q (w 0x22342f284370302 0x14ec3d283cd0912 0x22fc1a7882b110a 0xa2c43181410f4a) (w 0x1574446434f867a 0xa6438c8cab1936 0x357468a882b0d36 0x1e940628883038a)) (q (w 0x221414588630282 0xf361a7888b067a 0x15c42cf8bb30c4d 0x233c4cd8d6716fa) (w 0x2a4409c443783be 0x190469244bb830a 0x1ab40ef829f04da 0xfc40e085770976)))) (q (q (q (w 0x370c2cb831707d2 0x1cdc186850713c6 0x1d743af866b0e2e 0x15742fd87630eae) (w 0x14bc22f888309fa 0xa6c1fc835b0646 0x22141a7888b079a 0x210c1458863067a)) (q (w 0x5043d2860d110e 0x2e452c80e08283 0xa2e468820b14be 0x252424681d717dd) (w 0x15cc4cd88e90942 0x1d4451283f6853f 0x272c082430d8b92 0x17243a886bf061a))) (q (q (w 0x305a186c8831c02 0x1ce41048aa50a8e 0x42407080dd019a 0x171c186829504a6) (w 0x42c14e80dc8413 0x38041c8430d820a 0x50444782091056 0xb429c88848413)) (q (w 0x272a18bc2091116 0x221414f82b30d6a 0xa640a0888f005a 0x6b422443239116) (w 0x1fb416c8d290f8a 0x5044478573110e 0x1ad46b682fe867b 0x10a436c833d07aa)))))) (q (q (q (q (q (w 0xc8c439834706a6 0x220c03e882b0532 0xb44428141111e 0x223418b82091116) (w 0xd52191c8d3062f 0x504191833d8c66 0xc5c2f982091116 0xc5e2b986468413)) (q (w 0xc8e21782950955 0x37b21a7c0650411 0x31fc20a835b091a 0x1ce4630888507c6) (w 0xb4c1a7820900d6 0x34021e6c141111e 0xf34445853b198e 0x1ce4630888500b2))) (q (q (w 0xf361a7820900d6 0x7e40eb8b2305f1 0x17243a886bf0d06 0x318444280590a76) (w 0x20ac12d8141111e 0x8240358739079a 0x8d40f843d5869e 0xa6411ac501051a)) (q (w 0x20ac12d83d51116 0x1ac39c8c61079a 0x8d2146c34f0412 0x1f4447423584b6) (w 0x222c01688850282 0x220c14688730d32 0x19e41ef8c5e84b7 0x9a4032806b06a2)))) (q (q (q (w 0xd1c445825b1056 0xa3443982090d32 0x1ac11a873884b7 0x82414c802d00ca) (w 0xa542f8811e84d3 0x1ac21780e104a6 0x9a444588bf0ade 0x2234441828d0412)) (q (w 0x15041c8425b84b6 0x102c46c867a84d3 0x14d45f381f9080e 0x222c016888503be) (w 0x220c12d882b04d2 0x82402c8141111e 0x99a104c28d10e6 0x5844c8425b8ae6))) (q (q (w 0x14e40ef81b282c3 0x99e0db86248367 0x2c24d847915cd 0x1f4416f8a52868f) (w 0xb7e45b88a3106e 0xd3e27a8467077d 0x13da1a8c4b9014d 0x12e40e5434f869e)) (q (w 0x5a20e5c0bf069e 0xbb420d434f819a 0xf8c3c643918992 0xf560a587a8879b) (w 0xf0e1e483c3014d 0x9841088367014d 0xf2600588f1125e 0xf8e4788211014d))))) (q (q (q (q (w 0x29fa1f4c4230281 0x12243cd441b877e 0x112601b83be8853 0x2c25a826715cd) (w 0x171c57883a284cf 0x12262f284ee88cf 0x68c250c3bf09f1 0xf260ca83c889df)) (q (w 0x10da27dc54716bd 0x105420c85af064a 0xa4c11c81f08a03 0x296c02ac0550c4e) (w 0x2b9c20a85af0b6e 0x41a294c4b50a0f 0x1ea40d18d2b0172 0x14a4417829d1c66))) (q (q (w 0x296c5ac45298b8e 0x196414945358c56 0x8e42b885910ab6 0xe943158e1d148a) (w 0xec429d85350972 0x8dc0f8423994b6 0x141c1a38836846f 0x27b41534507896a)) (q (w 0x171c14e842919b6 0x14d62db80548853 0x10a420a8ae70b5e 0xbe418082c70302) (w 0x141c30a8543096a 0x17243a886bf07d2 0x140429444298a86 0x1d443a386bf144a)))) (q (q (q (w 0x12d42a184290b92 0x8e4290442987d2 0x1d4435f841f0cc6 0x14ec2e4874f0e6e) (w 0x8e621483e90762 0x3404278829d1ba5 0x1afc341823904fa 0xec429d85c90ea2)) (q (w 0x171c20f83e90852 0x5de0bb86088473 0xa4a1d8c2d1193d 0x1c6c11c44298a46) (w 0x314110450787d2 0x68c43a84ff138e 0x10341df84f90302 0x295420f83a50c56))) (q (q (w 0x141c20f83e90a42 0xb1c6e542398472 0x141e18082f90302 0xc42290cdc30779) (w 0xbac1dc892d01ba 0x2efa188c295082a 0x2c3413c45238316 0x1dac3cd40e381c6)) (q (w 0x36430a81ae8a53 0x1d4435f85290a77 0x8e41f4826719ee 0x1d4435f85290346) (w 0x8e41f4826719ee 0x2584035830c8a53 0x14a43dd8999033a 0x99c30a800b0b8e))))))) (q (q (q (q (q (q (w 0xfa2186c23907d2 0x29a294c2390a76 0x2a74187806b1b66 0x1ea229dc369066a) (w 0x1d1c1688cb50a02 0x14ec2c9c5430b92 0xc341f484b50a52 0x68c60885928a53)) (q (w 0xc341f484b50a52 0x235c64b82b48a53 0xac01380e904f2 0x16bc2d485b70676) (w 0x2bf41088419020a 0x12d406c8227054e 0x16bc28340278c2a 0x12d42808afd0f92))) (q (q (w 0x17243a886bf0e8e 0xfa425a853b0a86 0xd0a186c529061a 0x18ac244433b896a) (w 0x2b9c2d780548687 0x29a02ac4b515fa 0x65c1b48b9d063e 0x303218fc335061e)) (q (w 0x8e4040448988be 0x1882040c30d083e 0xb2443a822d0382 0x21e441f82f9068a) (w 0x1cdc3a488d10e2a 0x17243a886bf0e9e 0xd0c091841f0a86 0xefc06a84f6845b)))) (q (q (q (w 0x356315840d158a 0xc341f4822d0101 0x157443a422d8472 0x354091822d08ce) (w 0x1afc186841f09e2 0x17243a488d10ea2 0x2061f485430102 0x1f0206ac39b0b29)) (q (w 0x8b60c0818b0966 0x8e620a85350831 0x2042a1822d0ea9 0x27c4506422d8bca) (w 0x75c5fd818b10ca 0x183411684df1822 0x186c026422d8102 0xc4413d82bd0206))) (q (q (w 0x8b42758295095e 0x218c413800b10de 0x62c3ac404d8102 0x17cc31b83910f82) (w 0x218c41385c7009a 0x10a402a404d8102 0x16bc2db82f9058e 0x209c61484b5082a)) (q (w 0x32a2026c04d0102 0x150c60888670a02 0x342a02ac04d0102 0x183402a8bfb131e) (w 0x204431804d0a86 0x8b606881ae80ab 0x65a13dc19501b2 0xec43e042bd862a))))) (q (q (q (q (w 0x1404433829d118e 0x12d413e800b0b8e 0x17243a8874700aa 0xc3602680810a86) (w 0x3741c186730f41 0x14044338369004e 0x9e25a800b033a 0x250c1138143054d)) (q (w 0x1e0c65a81a70f42 0x9c3e0831905a2 0x15425a85430c2a 0x1d4435f8747061a) (w 0x9e040804d19ee 0x22fa026cad10521 0xba47174055804e 0x26a43e08ca10f42))) (q (q (w 0x21bc315840d077e 0x50e02a80810a86 0x292c57f8051046d 0xe5c1a4405182fa) (w 0xb8c5d08590844f 0x103c28783270a22 0x79e00183d903ce 0x18f413280491575)) (q (w 0x6c3ee40498192 0x79c024401b8002 0x192c20740498cee 0x17c00180410192) (w 0x58c00d804903f2 0x328418086e302be 0x1a0c35f87490a86 0x1d1c3778751144a)))) (q (q (q (w 0xb5467b874f0e6e 0xb2c32d8653187e 0x209c41d88690aae 0x9c4308143058e) (w 0x282c23840038102 0x1c8c00c83008037 0x1f02020c7510d7e 0x209c02080030036)) (q (w 0xbe4040814319ee 0xe67b87510d7e 0x9f469580b904c1 0xe5406a832c8037) (w 0x385433984628083 0x17e42fb84410ac6 0x104207859b07ae 0x77c0ee827f044e))) (q (q (w 0x1f0425e84d10c1a 0x1b3c10d86ff05a2 0x1064348d6f0db6 0x370c2cb85670779) (w 0x190c10681cd00b6 0x30cc0fb81f9003a 0x35bc33886df0082 0x134441d88690436)) (q (w 0x17ea020c2cf0592 0x1042b285970eca 0x1f0425e819d0036 0x1afc2a185c705a2) (w 0x1d4451286830d56 0x1bbc3a488d10e2a 0x33dc3a787370e8e 0x9c43080550286)))))) (q (q (q (q (q (w 0x33da001c0030102 0xe001801b86e2 0x38e2013c21b1891 0x2c46af40418492) (w 0x17fc1c481ba8093 0xd202ac52b01c2 0xd60058d0d0206 0xcba02dca6d0005)) (q (w 0xc84108896112fa 0x2ca02fc00b0c16 0x20621783db01c2 0x1aa2064c97b054d) (w 0x132400187590636 0x16c26284bf014e 0x16e02d84b50282 0x51206acda710e1))) (q (q (w 0x5062a8854d0ba6 0x1d641b80750ef9 0x28620a1ca590c21 0x24ec00a415f8496) (w 0x58e169804305f6 0x7d20ddc5b10609 0x9244c1416382c6 0x22842988896839b)) (q (w 0xf6c067807683cf 0x2c26480f8841b 0x10ec2b685d08437 0x3e431c86290206) (w 0x2c2dd802d11c6 0x17e02f8c90844f 0x8de0e282af140d 0x1e9a13fc0db0f51)))) (q (q (q (w 0x9fc11b829181b6 0xce448483150172 0x62c2c442af805a 0x88c66189608597) (w 0x1f045fd819512a6 0x192431d88710596 0xabc16d83a90c0a 0x17cc228845902d6)) (q (w 0x225a111c00b0882 0x8344508315046e 0xffc64e83fb0172 0x1104334886d07b6) (w 0xeba106c2231166 0x1aec4bb873712fe 0xfbc10642af8d6e 0xb8e0c589c68597))) (q (q (w 0x225c174c18b1375 0x29c261838485f7 0x23c431a892512c6 0xbec3e789ff088a) (w 0x110463083350596 0x1ebc11188b309a2 0x2c450820d08a6 0x1cdc2ba8594860b)) (q (w 0xabe29c86bb055e 0x13644dd830d8602 0x110c11188550316 0xb2c182820d089e) (w 0x156c5c689628623 0x225c110822b0e42 0x111445a86350ae6 0x14e416583110f9e))))) (q (q (q (q (w 0x88c45984d10882 0x1132106c305041a 0x4cc13f42218532 0x644376422b805a) (w 0x224429f822b0f52 0xb419c8909062a 0x1f2417488908457 0xd9a165c02d0436)) (q (w 0x64c3c58cd1011a 0x104c053882f039a 0x1f244ff819511e2 0xfbc16588a50086) (w 0x8ac1d484530f52 0xb411188a30882 0x326a0e6c00b041a 0x21940c581c501ca))) (q (q (w 0x238c07c855b17f6 0x209a072c00b10e2 0xb2e0d9822b8116 0x21bc05c890901ca) (w 0x88c22080b91212 0x21ba174c1cd041a 0x1b9c07243058dce 0xb2c22086e681cb)) (q (w 0x396220830501ca 0x3943d881910739 0x6444dd889a8597 0x31d415343058f66) (w 0xf6c6518909019e 0x25fc4ae43118882 0xed426a8435179e 0x1adc15788e912ee)))) (q (q (q (w 0x64418089bb0d6a 0x2b643d08457088e 0xc1418888691076 0xba407282cb044e) (w 0x83401682230882 0x6044dd40e5839a 0x357441b82af8442 0x148c4dd42cb87de)) (q (w 0xb2c157883901f2 0x2c1f784411aba 0x16bc35a850681f3 0x3e444c42af8a02) (w 0x226c10d87c68597 0xa64655889a8437 0x20b41b6821a85d3 0x110407c82cb05d2))) (q (q (w 0x23a4170842481f3 0x165439e8731144a 0x4945fb8b631296 0x1a2c34681fd0d62) (w 0x145c0d6871f03b6 0x7f606385730a72 0xc3210dc58f0441 0x1eec03a81930776)) (q (w 0x7f406384410436 0xfbc20281b3028a 0x49407c8443089e 0x1ecc0fe87a680eb) (w 0x1d416d87ab044e 0x110c229844f07de 0x88c22080e507ce 0x221203ac1cd041a)))))))) (q (q (q (q (q (q (q (w 0x202443840e58296 0x218c41381a30366 0xb407286e70116 0x226a07cc0750882) (w 0x12d41bf414b846e 0x1fba0e6c62d023a 0x362c438820d8c5a 0xea443188270346)) (q (w 0x3e42e786e70116 0xb0a07cc0750882 0x1d4146421b85a6 0x18bc28284ee8447) (w 0x8de2208223044f 0x3e016800f0469 0x12dc4cc874d02ad 0x1eea11ac00b0346))) (q (q (w 0x257c3cb82cb85b2 0x7741f585a285c3 0x9242568c9f1bae 0x1f24417884905b2) (w 0xb42ed823505c2 0xba60d18221024a 0x20e4182c1df0959 0x8d410688a50fa6)) (q (w 0x11040d1822105d2 0x8dc2e780f9005a 0x1e6a07cc22300ea 0x6cc1d4420d8366) (w 0x88662b847313ae 0x209a111c4730115 0xb6411187bb1a82 0x2242111c1b312be)))) (q (q (q (w 0x8842e782231092 0x52a110c209005a 0xce448483150172 0xb41108871114a) (w 0x246a0a5c209039a 0x2f12110ce3305a6 0xdfc24684b70596 0x1fac10680c50442)) (q (w 0x132110c62f0a0a 0xb1c16c800f194a 0x117c106895f0532 0xa3422082210b9e) (w 0x375c14785ce801f 0x3c3d4817508be 0x357444d400f805a 0x173c3f5820d9072))) (q (q (w 0x3c3d988a508be 0x110414681cd005a 0x1d422080f90296 0x3e6239886c801f) (w 0x52e29c83791bcd 0x68c25b844909e5 0x12341f78bc4839b 0x73445a87cf05b2)) (q (w 0x5443188a6110da 0x1d444584b50882 0x2d43074151801e 0x25dc5e282630542) (w 0x21b42f0842d19fe 0x229c2f98a6108ca 0x97c1ba813310aa 0x19b42bc857b0d6e))))) (q (q (q (q (w 0x23a451d818715ee 0x5443c783030d6a 0x11040e687cf05b2 0x222c25a88b5091a) (w 0xfb20a8c00f00ea 0x12d40d181510c62 0x54600780751116 0x2282111c8cb1b69)) (q (w 0x23a439b814b1822 0x1e3c18186b50d76 0xb6431885f30446 0x1f3c09988550c1a) (w 0x54427a84f3039a 0x1d4007888b0346 0x2c122414b8882 0x3c445814b116a))) (q (q (w 0x117c07c414b80ea 0x123403841519166 0x12dc3e782d9030a 0x3143fe886c839b) (w 0x67420d42238172 0x9ac0df868a846b 0x23a44bb86af1b56 0x1ad435b859d0952)) (q (w 0x337450c807102be 0x229c11a87cf05b2 0x1e3a038c03710aa 0x6040c684f30796) (w 0x3e4225845d00e2 0x1ebc2208223039a 0x1d4007888b0296 0x222c0a587af02a2)))) (q (q (q (w 0x54207cc075001e 0x1ebc07c88b50936 0x1d4007888b0296 0x15ec270400f8882) (w 0x295c4bd817880eb 0x1d3405340f987b6 0x23cc01b880c8297 0x23cc01b80a682a3)) (q (w 0x5e600582b882bf 0xada0dfc00b0569 0x2c3cf42238016 0x8de005836a846b) (w 0x231a122c00b0af9 0x2c2d3425f8016 0xa3600588ac84c7 0xb9a150c00b1581))) (q (q (w 0x2c26142b58016 0x2c600580b0856f 0x6da0abc00b02ad 0x2c1c741b78016) (w 0x1a600580688573 0x11e2165c00b09c9 0x2c1b342e78016 0xc36005896085d3)) (q (w 0x122188c00b0675 0x2104459400b8016 0xc8614f87308093 0xcb610d86b50291) (w 0x1f3c2ae8a291175 0x22d401a8cd91166 0x3c0f38897065a 0x43c0bf41e79142)))))) (q (q (q (q (q (w 0x1324313813917da 0x1f3c2f282c70c9a 0x12450c88b50d3a 0x3140b18e330576) (w 0x101412481e710da 0x376a087c191001e 0x4e62b9829f0e62 0x33920b1c4c506c9)) (q (w 0xae4142886d0b3e 0x26fc3e782c71166 0x266c02185730586 0x25bc2d7823882ff) (w 0x22ca0f3c4c905da 0xd4142c8971092 0x167c04284ba8577 0x21b40628ce512fe))) (q (q (w 0x79c3e7849d0576 0x8440b1880d06ea 0x2344385817f116a 0x1af44cd866512ee) (w 0x14e418086b50d6e 0x3c450810f106a 0x1ebc0c88855114e 0xecc15e40859116)) (q (w 0x123406284dd07e6 0x34d460883cf10da 0x1af4492891f0e16 0x64404283010d6e) (w 0x2163d7800f1116 0x43e2b983210b29 0x5fe0c689bb112d 0x7346ef84690f1e)))) (q (q (q (w 0x31401b81a9014e 0x1f3a15dc47310da 0x1240c081850372 0x11cc43682bb0c62) (w 0xdc0d480a70c1a 0x377c70a878e8093 0x22cc479818d039a 0x21b40628d8b03ea)) (q (w 0x1b3434441a988e6 0x2e941ac81f5884e 0x6a445a83471166 0x229c0078405188a) (w 0x1a54467824909a2 0x21b47198a250ec6 0x6a63d7808508e6 0xcd44cc88bb0f9d))) (q (q (w 0x25dc35b81a91142 0x214239886d1c66 0x128c57c41a98f5e 0x67403887cf05b2) (w 0x7346ef84f30302 0x6741c0407186ea 0xb6424687cf039b 0x1d5c47488d5151e)) (q (w 0x22cc31886970bb6 0x1c6062860d00e2 0x79c41e81850f9d 0x1c445a83471166) (w 0x21b4062800f1142 0x57c1e288f308e6 0x12457388b480e3 0x6a441a8071066a))))) (q (q (q (q (w 0x12024c7af010a 0x1612480bb0182 0x1244368a610509 0xc341c2896280e3) (w 0x330c5ef880d0196 0x65447889ff020a 0x6a602187ce810b 0x19407f83cd10ad)) (q (w 0x20f40c9878e8577 0x22cc05c8be1011a 0x203415d8085020a 0x23c43a68cc30566) (w 0x31c41a87cf032a 0x3c45a86350366 0x33d215dc88b0092 0x127420084dd0926))) (q (q (w 0x14e40c483bb18f6 0xdb41e487ce8313 0x56215ec04904fa 0xb94098807b0582) (w 0xee411c812f061a 0x179410881e70832 0x4be5c7870e80f7 0xeec0c5848d09ba)) (q (w 0x24b45f0807a8263 0x58c5ef8211101a 0xf405884fa80f7 0x1ec098878f00da) (w 0xf9c024800f1166 0x20d40f387cf00e2 0x228415d888b057a 0x1e3c5d2818880e3)))) (q (q (q (w 0xf446887370e16 0x2e435b86bb0d7a 0x62c038883d0602 0xaf441a81e70f9e) (w 0x12442a800f0576 0x18f2038c88b1142 0x54203dc0f101da 0x2c60d184b70022)) (q (w 0xc0c3c785470015 0xb0c01b86b5077e 0x2c43e788b505b2 0x228429c80710092) (w 0x12403881a30622 0x16cc11e82928017 0x1dc1a081ed0b6e 0x2ef2038c0cb17c2))) (q (q (w 0xadc49240778bde 0x22cc0d48c61010a 0x22d431a88971092 0x216445800b0092) (w 0x304403481310f1d 0x3c17d80b9124a 0x254c3e7888b18c2 0x1240058085066a)) (q (w 0x336c038829c80d3 0x241c58857017a 0x18c423e8ce9101a 0x68c1f680b118c2) (w 0x2a741df81970092 0xc7a004c00b00d2 0x2a741df8009096a 0x8da004c00b00d2))))))) (q (q (q (q (q (q (w 0x11f4113400b82a6 0x1fc08a882c8093 0x17841954069828a 0x2d45fb81fd06c2) (w 0x126024800880e3 0x21637683f11375 0x2c624f818b0275 0x2d601684611149)) (q (w 0x65404581751a29 0x1f2205ec02d0572 0x271c4bb80bd0086 0xa3c14c82b30302) (w 0x212445180b5105e 0x2d601688a51122 0x6cc0ef89e71135 0x1b4403840bd8492))) (q (q (w 0x1a3434586890456 0x20dc0ed81e11a1a 0x1a40d685170e3e 0x49441c882d0ae6) (w 0xdd405e8405028a 0x226c6f489ba80d3 0x14e418086b5053e 0x226c2e58bae80e3)) (q (w 0xa7c38a8a6d0572 0x1c435a86b70116 0xacc0c081950602 0x1d3405380690532) (w 0x2d429c815d11e2 0x20e406387ba80d3 0x273c1398a0c80e3 0xa7c4bb867f1136)))) (q (q (q (w 0xc0435a86b70d72 0xa6415981810a72 0x2f40348071022b 0xe941104069816a) (w 0x1cc115804911e6 0x20b4415884908e6 0x1a405a80bd1072 0x2d408a800f0012)) (q (w 0x341c17140498012 0x75423f882f0f92 0x179431483470532 0x224442488a31956) (w 0xaba034c60d005a 0x14e4016896f0992 0x279c3e3407180d2 0x9240ef836d00e2))) (q (q (w 0x14e4042407180d2 0x8ac0ea87bb0316 0x20dc01a85e50c52 0x1c4034882d1092) (w 0x60441e839c806b 0xbac1598cab0172 0x1f1a01ac0350532 0xf8a038c069060a)) (q (w 0x1c425a862d039a 0x1a60348d5d1106 0x20b444182990361 0x32ac1a385fc80e3) (w 0x1a403888490b9e 0x240078049006a 0x3e02187ba8013 0xc0201ac5a50805))))) (q (q (q (q (w 0x9240a340438c9e 0x1cac17c404985a6 0x37fc08240698bb6 0x6544368a5701b6) (w 0xc044ee80ee80e3 0x2d620e886c810b 0x28340fd803f0fc1 0x1c5433f8737034a)) (q (w 0xc0435b86b90d76 0x4560e2853f0322 0x23f40c583150dd9 0x1ebc14684830f9e) (w 0x212429f88b3022a 0x21f405a83e7112e 0x2fc40640b58012 0x2fe0ce82071846))) (q (q (w 0x19a423a810d0541 0x6741f380bf0c62 0x21f43d7875b0f9e 0x22d405a888b0012) (w 0x16dc12a85be817f 0x43623a8ae10c56 0x2c72098c0e91c11 0x11d43db4147830a)) (q (w 0xbe449b8b2082a3 0x41405c817e82a7 0x13cc1df8db71bfe 0x1e3c05a888b033a) (w 0x1674429889682b3 0x5760c182d91a36 0x22d40ac87cf094e 0x1ebc3c7800910fa)))) (q (q (q (w 0x25dc1fb889682b3 0xc043db86b704ba 0xf1427c8631031a 0x222c004819d0d02) (w 0x1f3a0b1c78f016a 0x564246816302ba 0x5663d7878f116a 0x176c2fc82570ec5)) (q (w 0x56422081511166 0x2d444580090f5e 0x9820acc78f116a 0x68c14e8cdb17c2) (w 0x1a020aec0b51116 0x3a427a84f9078a 0x1c407b86311846 0x36c0d740718346))) (q (q (w 0x22ca074c7b7047e 0x1c43e780e90626 0x21f40ac81a302ba 0x22d405a888b0012) (w 0x67c14940f78f1e 0xb1c0eb80df0f9e 0xbe45068105030a 0x20d435b867d0602)) (q (w 0x225c5ba80bf0b56 0x1b400487b702a2 0x2d444580f7034e 0x22ca05fc2850f5e) (w 0x572074c00901d2 0x222c004887d00e2 0x1a2038c0bf016a 0x1c43e784a705b2)))))) (q (q (q (q (q (w 0x21f445a80bf01d2 0x222c07b81a70012 0x24c1424069816a 0x1a405a888b033a) (w 0x243ec887c80e3 0x43407e8a1e817f 0x222c3db80930c56 0x1c43e780bf050a)) (q (w 0x1ebc00480b500d2 0x68c0b580e880d3 0x1a605a888b00d2 0xe2038c58d0115) (w 0x83445240938012 0x224205ac02d092e 0x1fc44e88a50092 0x2d405e8069005a))) (q (q (w 0x20b2024c09300d2 0xd4c02480b5822a 0x77c0d040498126 0xb448a89231122) (w 0x19fc39b88990492 0x1ad435c86bb119e 0x2d4034869f0602 0x24c024819106a6)) (q (w 0xedc10a895c8093 0x1654166859d064e 0x15cc6018a8f013a 0x10d4448853915f2) (w 0x1cdc44d8497176e 0x1aec4cd88e912ee 0x45418086b50d6e 0x1a41a98125005a)))) (q (q (q (w 0x22643148070816b 0xd4c03480b5022a 0x12604980490322 0x2e942cc85dd0d1d) (w 0x14e44cd88d10bf2 0x158c44886b50d6e 0x303c05d80c10a96 0x20f460688490602)) (q (w 0x1a40928459005a 0x1e9a024c1910092 0x1a401687a91bee 0x2c0c57b40b58492) (w 0x1ecc24b85730e3e 0xb43d487b11956 0x1e6c24887a70532 0x243d18069016a))) (q (q (w 0x2d43cd40bf8092 0x2fc354834d0bc6 0x12610480690092 0x13205ac4a519e9) (w 0x1282026c23b033a 0x355438080fd052e 0x1fa205fc62f08ea 0x56c12481df13ce)) (q (w 0xb400480bf188e 0x1a402484d10b9e 0x1243f58068817f 0x1a426885cf017e) (w 0x362c44d40bf8092 0x36b40e540c1905a 0x20b406083050c5a 0x1a401688491122))))) (q (q (q (q (w 0x38ca074c0bf0092 0x20b44488893098e 0xb4424809310ca 0x3a605f80e900d2) (w 0x212407bc02d1121 0x1f1c14c804c81fb 0x226c4af8147058e 0x1c2026c0fd1092)) (q (w 0xf9c049804d0c5a 0x2fc074804900d2 0xf742038142809b 0x1f1a038c57304b6) (w 0x18b408e83bf1352 0x6145b580711136 0x197c42087330ed2 0x49404580c508be))) (q (q (w 0x13404980f70a72 0x3a402480bf1092 0x1b0400f404980d2 0x12424880be803f) (w 0x1361e080a68093 0x20ba038c1951c49 0xa341ef87c91842 0x22942f4802d195a)) (q (w 0xb413f896b0c52 0x120c104813300d2 0xa3402440938092 0x3a61ef85e8817f) (w 0x32b405f87bb01b6 0x82402481b3018e 0x2403486870126 0x36c314896a817f)))) (q (q (q (w 0x2f624180bd018f 0x4cc08880e91071 0x2fc65680bd018e 0x1a1c04980490906) (w 0xf7a049c00900d2 0x36c2de83ff196e 0x281c00f8c3e817b 0x1a0c38a87ad03f6)) (q (w 0x137438787070d7e 0x110403887d10932 0x5942af8561017a 0x175c3c881930776) (w 0x22ac004868706a6 0x36c01688a30a72 0x273a00fc1c500d2 0x7c41b8249098e))) (q (q (w 0x24c45188ab1132 0x1a1c024802d0412 0x1fa200fc00900d2 0x21a411584c710be) (w 0xb400f886f02b6 0x24034868706a6 0x1cc06d8700803f 0x6cc04d86568127)) (q (w 0x394049822b0346 0xd4c00f84d100e6 0x1a401680090d0e 0x2e4c3ef401f8092) (w 0x24e07787630d56 0xb2416784551111 0x24a042ca4d010a 0x27e40e1808509b6))))))))) (q (q (q (q (q (q (q (q (w 0x77c26380411a56 0x1c43e340418492 0x1a402480db105a 0x82424c801f1092) (w 0x3032042c0090072 0x134c26b80410a96 0x8240928495010a 0x212444880090072)) (q (w 0x216034802d003e 0x224c05383930081 0x12406d831b039e 0x224410481250b7a) (w 0x1a4016801f1092 0x1372049c0090072 0xdbc1dd86e31242 0x1c43c484410f8e))) (q (q (w 0x20b406d85d7017a 0x1a442480850126 0x1c6104801f0092 0x68c05e809b0181) (w 0x7c01688491122 0x124038847700d2 0x15d4193894e80e3 0x209c29c8041076a)) (q (w 0xb443388690116 0x49400f807100d2 0xe420e80090072 0x8aa020c0090412) (w 0x21601688671b16 0x15fc0e1822f1171 0x9ac2cf824d19de 0x176c12d826512fe)))) (q (q (q (w 0xb3416b85730a72 0x33bc1e9408b92be 0x45c2b187210116 0xca4330854f0a26) (w 0x167c12687dd1a52 0x15cc29c826512fe 0x257c16682d705b2 0x2d4051408b84b6)) (q (w 0x23a439b8c891806 0x22a049c7570ebe 0x24c588851d07de 0x3f44af82d7059a) (w 0x226a042c125010a 0xe404281a30136 0x4cc03480091092 0x104038801f0092))) (q (q (w 0xa6466d86168013 0x123470a401f8346 0x1266e387dc8083 0xb40ce8c8f0901) (w 0x10fc45140698532 0x1ec404887a280e3 0x5142e988ae810b 0x20e2045c5510a9a)) (q (w 0x21fa049c82900b6 0x1f4a04dc8b700b6 0x20da051c7c300b6 0x58400a406780ce) (w 0x1aac1698cb11266 0x17243a388e90ea2 0x27e402380230012 0xb4c65881371a56))))) (q (q (q (q (w 0x14842cb40158bb6 0x3943d440238ad6 0x16c43a40b59146 0xf1c02640bd9136) (w 0x2fe0018656809b 0x16c447847310e1 0x23604682a68183 0x31e3d9805b0f45)) (q (w 0x29a072c00310e1 0x30c01a825102e6 0x1e9c0cc847704ba 0x108400440e98f8e) (w 0x3f66c38dda81df 0x4946a1800504c9 0xb4c0238249144a 0x242e487510d56))) (q (q (w 0x11e69f8008800b 0x52a086c42310e1 0xdf4417411191e2 0x45e2118208822b) (w 0x2208ec21b0e8d 0x108c3e041378bce 0x52e6a180088287 0x5463cd8deb0f51)) (q (w 0x259c13581c51059 0x242e48751144a 0x2b441341598172 0x56408440ad8846) (w 0x56600485c7053a 0xb7c08a863b001d 0x2402d8195047e 0x4dc63087510d56)))) (q (q (q (w 0x1b4c3be400f819e 0x1afc00781510292 0x2b463087510d56 0x242e487510d7e) (w 0x1ac03282a700da 0x3404049400f82b2 0xa9c630800f114a 0x56402c806b00ca)) (q (w 0x17243a88683080a 0x3e104800900b6 0x10e44648bf10619 0x1ae53684cd1a26) (w 0x1b4c3c4856f0f21 0x37c03582b919a2 0x3244004805b12f6 0x1d4435f83db15ae))) (q (q (w 0x2b600780090b92 0x1afc00489e90285 0x2b400485c90ea2 0x34cc1e682c4819f) (w 0x2208ac1951986 0x4541a681438eaa 0xec024414999a2 0x9f40a2812505d2)) (q (w 0x2e44bf8111080a 0x2441187a08223 0x33c0a481110846 0x1d4451286bf001e) (w 0x82405680090b92 0x324456b806a815b 0x434004805b07b6 0x1ae004805b111e)))))) (q (q (q (q (q (w 0x37e2067c0db0219 0x17244c8875105aa 0x2409280df0076 0x2e4202827d028a) (w 0x28c0c5806b021a 0x2402d888f080a 0x26c42480bc80d7 0x2b5c05380b30b82)) (q (w 0x434004840507b6 0x1ac3a6805b111e 0x3e00780ad0012 0x1ae004805b019d) (w 0x1ac06381910285 0x1014056888f001e 0x122007c00900b6 0x4da024c97f024a))) (q (q (w 0x18c2035c00f0346 0xf5204dc0090b8e 0x3184192809b013a 0xb1427c848d153e) (w 0x330c1df801108f6 0x4cc02d815f00ca 0x266c0d18105006e 0x242e4874711d2)) (q (w 0x171c6674011801e 0x26e25b800900b6 0x1e4c04ec1870ea9 0x1014051805b007a) (w 0x1ac08a80110012 0x23a40a080488023 0x1d443a386bf144a 0x2e420280090b92)))) (q (q (q (w 0x32c06b82a70076 0x1843c9403b8022 0xa74049810b0632 0x3c0d1805b0b8e) (w 0x4406580d7054e 0x24202803b0146 0x18604e8008807b 0x1843c986310269)) (q (w 0xec051805b0b8e 0xdc0098009080a 0x35c153800f1a6e 0x3322035c0110196) (w 0x5e412085a90ada 0x14c0448b65082e 0x1bec03c80a10096 0x4c03580610f26))) (q (q (w 0xf4118803701fe 0x16c202803b0146 0x3c69b81a30012 0x4406580d7054e) (w 0x32c06b82a70562 0x1ea2008c00f0022 0x25c01786a10586 0x1d1c23988f30b0a)) (q (w 0xdc1e180090b92 0xc0c6d287731392 0x52c3a886bf05b2 0x1dcc03680090b92) (w 0x1afc0a582d90606 0x4400485c90ea2 0x2e640044013801e 0x272405c816e805f))))) (q (q (q (q (w 0x1e5401788f50eea 0x17243a88a250026 0x4e008800f0012 0x242028ca10145) (w 0x242028013018e 0x18c40dc40138022 0x350401b809b0916 0x674008805b0b8e)) (q (w 0xee004800f0026 0x2ac000859f0c05 0xbdc4bf8265105e 0x2e400282a70092) (w 0x41c5688151009e 0x171c14e825f1206 0xc940ce8011024a 0x1afc00780131332))) (q (q (w 0x266c3a88a250d56 0x17243a388e90282 0x412000c009080a 0x10541dc819d056e) (w 0xeac5374005896e 0x254155817d0526 0x23c1d2403d8772 0xf404f83c318b6)) (q (w 0x142c280eb0052 0xee420a80370b6e 0x4401d80011a82 0x4c25b819d1332) (w 0x34fc0834001801e 0x242e3829d0126 0x23c1d286308077 0x27c37d8c5b158e)))) (q (q (q (w 0x1614075803d0052 0x105400280370b6e 0x401d8d410772 0x4c4cc819d096e) (w 0x16c20285c70022 0x242a1800f0012 0x1d4435988988003 0x1435984c0800b)) (q (w 0x163a880010012 0x1722007c0010201 0x240008067000a 0x28943558014800b) (w 0x1d24468851d0ea2 0x1d44512800e8023 0x22f400485c901de 0x3e004800109a2))) (q (q (w 0x327c1688db10145 0x1d4451286eb0022 0x41a008c0090b92 0x27e40b680bb194a) (w 0x34ac02382cf0592 0x28943558c9f109a 0x92400485c90ea2 0x234428e829d0022)) (q (w 0x142e385c90e92 0x3e00782090012 0x24007856f1059 0xa440744005800a) (w 0xc1b183a0801f 0x17243a880050cc6 0x552002c0090002 0x36c241831b006a))))))) (q (q (q (q (q (q (w 0x4600485c10b8e 0x21fc00888230f45 0x2430680010412 0x1d2438a8a068023) (w 0x130419f812b00e2 0xff42d98251062a 0x242f4831b01a6 0x120c06d85c10002)) (q (w 0x444408005010a 0x24000887f10c2 0x4600482091046 0x17243a485ab0981) (w 0x218443f84750012 0x2304008c0010022 0x1a12009c0090002 0xb643bf865d0082))) (q (q (w 0x1d1c47480bf024a 0x1d2438a84ff08fa 0x41f385c9038a 0x96445440158012) (w 0x25fc21281f30b3a 0x49402e81050172 0x1d1c4748a2504fa 0x2fc28b84ff0346)) (q (w 0x7140fd803f00b2 0x17243a88683141a 0x21e400980090982 0x443f801107ce) (w 0x2345c34029800a 0x30c66184b10196 0x68c0008e1519a2 0x17b4014868508fa)))) (q (q (q (w 0x21fc27f84c1002a 0x2400883e70002 0xdd45c340158026 0x1cdc70a80230962) (w 0x134400485c90e9e 0x1b541d680010d0a 0x1a141638d290546 0x25fc17c8dc70bda)) (q (w 0x52c017824b1a2a 0x4c00a8ce5018a 0x17243a886bf144a 0x21fc00883e7017e) (w 0x18fc00088790012 0x108410440118002 0x17aa009c0090022 0x24444c81c5014a))) (q (q (w 0x2400080850022 0x1b8c00740018026 0x17243a886bf0ade 0x3e00980010012) (w 0x3c3c4806d0aa9 0x400480130ade 0x92000c0010922 0x694382803f0176)) (q (w 0x107c5068d150ef2 0x1c543a88a250d06 0x17243a787370e92 0x22640e280090022) (w 0x400480110122 0x116c16680a8801f 0x49417986071b8e 0x17243a886bf05f2))))) (q (q (q (q (w 0x20c02840158012 0x1f1c00a889b097a 0xc041638ca10302 0x184c35f800505f2) (w 0x400787510026 0x600485c90e92 0x1d3c39b81a50fc1 0x1c1401f87490e2a)) (q (w 0x1a0c4328a0d038a 0x107c00085c90ea2 0x242a180090022 0xd5414d80548003) (w 0x154c02240058002 0x1834169863505fe 0x2442e3800109a2 0x3e000806e8013))) (q (q (w 0x133a008c3b10ea1 0x76440d4013919e 0xbc200ac2870506 0x84c00a402385a6) (w 0x24c0da835e802b 0x38419140258002 0x419e40298002 0x344005846e805f)) (q (w 0x2e00083db055a 0x406c85b50459 0xde0c887a8806b 0xc5a01dc00104f5) (w 0x359428a403d8a72 0x7242cf801d0a32 0x233c4cd867f0502 0x1ad435c80f101da)))) (q (q (q (w 0xb446858c2513de 0x10629c81df0316 0x18ca022c3530d0d 0x9da023c001057e) (w 0x413a40498002 0x13e00082788097 0x39a028c00104e1 0x406640538002)) (q (w 0x17600080dc80ab 0x10aa030c00107f1 0x4217406b8002 0x1c6000825280df) (w 0x250a03cc001057d 0x41af40838002 0x23600084308113 0x2552047c0010865))) (q (q (w 0x421e40958002 0x26e00089d2812f 0x275204ec00108d5 0x40df409f8002) (w 0x296000846c8143 0x1212054c00106b5 0x424340ab8002 0x2ce0008222815b)) (q (w 0x13aa05cc00101a1 0x41bb40bb8002 0x30e0008332817f 0xd52062c0010a11) (w 0x413740c78002 0x33600085248197 0x14aa067c0010a4d 0x42a240d18002)))))) (q (q (q (q (q (w 0x35e000855281a7 0x12aa06dc0010489 0x413140dd8002 0x3a600085c281cf) (w 0x2562075c0010b89 0x414440ed8002 0x3fe00085d481df 0x892080c0010aad)) (q (w 0x42ec410b8002 0x4460008168821b 0x162a070c00101c1 0x42ef41158002) (w 0x49e00081268257 0x138a04cc0010131 0x40db41358002 0x47e000811e826f))) (q (q (w 0x7a20a0c0010551 0x400b41438002 0x5160008502802f 0x147a0a4c00109cd) (w 0x414a414b8002 0x55600084ec82a3 0xdca0acc0010595 0x414d415b8002)) (q (w 0x36600080d882bb 0x1522019c0010065 0x41c4415f8002 0x66000801882c3) (w 0x14ca0b1c0010a35 0x42c341658002 0x5ae000853682d3 0x7fa0b6c001069d)))) (q (q (q (w 0x4071416f8002 0x9e000802681c7 0x99a040c0010101 0x57462b40018002) (w 0x4e0ef801282e7 0x2da0bac19d0281 0x173c459407b80f6 0x44e089824e816f)) (q (w 0x7646d5859d13b5 0x5e647488cf05a6 0x1eda00dc2d30035 0x502091c123008a) (w 0xf41d4417d8346 0x394436403d8b8e 0x16744688aec82ff 0xc44041838d6e))) (q (q (w 0x272407d418990fa 0x60c34840fb830e 0x60e1a980f51176 0x61e17f85010d69) (w 0x20e416c85591069 0x15cc0a98836831b 0xb404f882f18ae 0x20e441582d9031a)) (q (w 0x63620e820882a7 0x4020cfc8bf10d9 0x1afc17f81a1858e 0x150c0d2c5c90ea2) (w 0x640d241a78032 0x6a666587ae834b 0x5a0d6c15102e9 0x4b410182a503a6))))) (q (q (q (q (w 0x1ea200bc0d1018a 0xf6c06789250016 0xffc1d383b88017 0x33c4bd80e1054e) (w 0x3161ed860d00de 0x3e44bd80db03a1 0x1bc3a68c910572 0x8c00540d187b6)) (q (w 0xae404c85db142a 0x9404c400b85a6 0x3141ed800b0572 0x2e243e7400b96ea) (w 0xf6c0408b750162 0x2e0058897106a 0xda40c8848d0275 0x47402e808310ce))) (q (q (w 0x1eb43c1886519a2 0x172416987510d7e 0x209c59e80b10f82 0x2e005886d10ca) (w 0x110400487f510fd 0x38403788750542 0x234405887c30336 0x1afc3d687850e92)) (q (w 0x21d429e85c90ea2 0x20a4430887d05a6 0x312004c2090016 0x2642005c00901a2) (w 0x4041638019167a 0x2e004800b10da 0x692011c0190601 0x21f443a80258a7a)))) (q (q (q (w 0x6ba004c0090016 0x22005c0b901b2 0x2c3e74081822e 0x6040c8818b0f5e) (w 0x228419a8bc88017 0x2c44b807d0276 0x20441a8b751116 0x30440b3812a8107)) (q (w 0x1062058c15102d2 0x1ac0a88111026e 0x4846ff81088173 0x4040a880d90286) (w 0x5c454a40c582d2 0x30c04b815f03a6 0x1c404c808d0166 0x2c40b4810102a2))) (q (q (w 0xb1c00c860d13be 0x3143d784530202 0x1c41fa40c38c1a 0x204061888a818b) (w 0xf9c3a280090106 0x27cc04b40098012 0x298a040c05d02e2 0x1cb4153408381b2)) (q (w 0x11c0b080e901d6 0x31c0ae80d90c66 0x2ba023c0090c1a 0x42204bc57303be) (w 0xee4186834b00ba 0x4ec24680af8832 0x5040c080971122 0xb4054815d0a5e)))))))) (q (q (q (q (q (q (w 0xecc17a8c348187 0x7c409b81710f12 0x2c40958139021e 0x20b4080816901ba) (w 0xb40a0853900c2 0x18cc00280c3013e 0x346004860d018e 0x3ca06dc6670f75)) (q (w 0x2c409582c7091a 0x2f340c740e98202 0x1cec4cd870b1506 0x66c3be8ddb0e62) (w 0x6042b9853901b6 0x34407483e50f36 0x31c3198141000a 0x30c04f80470c1a))) (q (q (w 0x20424040058012 0x37431980b90166 0x31c038810102d2 0x30c04f8005105e) (w 0x24030802d0c1a 0x242e380390412 0x2620e822a800b 0xca023c42110d9)) (q (w 0x74a040c9ed029a 0x16dc09a80c3815a 0x17fc068c8c907fe 0x74c2ff803281b7) (w 0x18405280ad0096 0xce07f815500e2 0x4ea025c0671069 0x35c29f87af0322)))) (q (q (q (w 0x125c04c85b90122 0x11c3068635000a 0x2262052c00506a6 0x1a06bc8970982) (w 0x3a6202850d0a8e 0x1adc47487150cb9 0x2b5417e87cf0d6a 0xac07488a101de)) (q (w 0x2b405981bd03a6 0x5ac08f81510122 0x1834092809901c2 0x1c41a980bb092e) (w 0x2dd400c840501ae 0x1420280a50096 0xae0028353008e 0x157424b82d3029d))) (q (q (w 0xae01580050b72 0x1bc21081651069 0x67a015c02b000a 0x140158405083a) (w 0xb40d588908057 0x1f401b813a808f 0x26408580470a7e 0xac0168005092e)) (q (w 0x163407080da806f 0x27c030882d02d6 0x1df40368108808f 0x34422082290776) (w 0xcc417879b0322 0x42c030802d01c2 0x264023809f0a7e 0xce0158005006e))))) (q (q (q (q (w 0x17cc31980c70055 0x8aa019c60d0066 0x101402283a90356 0xac2e38005092e) (w 0x107401e40378066 0x176c019802b000a 0xac0198009006e 0xa9a002c209000a)) (q (w 0x2cc02e8987156a 0x4dc05c812b16ca 0x260b480dd02da 0x6a2015c1750f85) (w 0x544062886d02fa 0x183441a80190052 0x37c11a4029800a 0xde10f81d28067))) (q (q (w 0x17d43e781470f5d 0xf60a88005035a 0x13a023c0c30091 0x1f8c0dd80e3006e) (w 0x1ac06c81a3022a 0x264002847d00f2 0x13443068152806f 0x14f42ac4049800a)) (q (w 0xb6401b87a70f5e 0x7042b0850a806f 0x12c08981f48097 0x37fc1df8357062a) (w 0x22845c68c61153a 0x22c2e488970072 0x23a40bc87151316 0x1ad435b86b91336)))) (q (q (q (w 0x2dd402488bb012e 0xdc00284d10c1a 0x1f3c13487ba806f 0x2662027c0370f8e) (w 0x293c0d7407d866a 0x1e8c03c847d01b2 0x2dd404b80b500fa 0x26400284d1033a)) (q (w 0xd43cd408b809e 0xdc04c808b1052 0x35ac3c54035809e 0x1f417388a1041e) (w 0xa8201bc0051332 0x674035847501c2 0x1d4435f82328117 0x25c01b80390b92))) (q (q (w 0x13c04c860d16ea 0x20ba01ac2d3006a 0x1d1c4cd8a8300fa 0x14f44cc85c9064a) (w 0xd44168829106a 0x264201ac005009e 0x1465f8607040a 0x213c44b40378a86)) (q (w 0x18342f98631006e 0xbca027c03505a6 0x20b441a8a130a7a 0x2201ac035009e) (w 0x54403580050c1a 0x14f43c0802a8013 0x64002800910ea 0x2401c803502a2)))))) (q (w 0xdc0144009806a 0x26413e8101058e 0x183401a80090c62 0x20b404b88908013) (w 0x213c02487ba8053 0xb40a0819d0052 0x140b9809902ba 0xae00480a90a5e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,140202833797303),(1,17114497145),(2,1835135),(3,8560325195777566638213),(4,16644038742),(5,1117010913141727265),(6,119860929085644),(7,959354142341628051),(8,25300492319),(9,15237479035874883125303),(10,122112945541584260379893782),(11,7933059305287625891972),(12,1499169),(13,8523817015),(15,136904298651805),(17,2621623),(18,12281913445),(19,32040223852359431087235076),(20,1035927978377019492),(21,12214853718),(22,2040039),(23,139654890201312),(24,139649050722388),(25,139103322153094),(28,14362280022),(29,14429708445),(30,74961259953310968287526999),(32,3800466175631452200991),(33,59380607877152),(34,136903559970901),(35,1098979476094746756),(37,1603338648727093293),(38,14631444625),(40,103366442385556),(41,14295474325),(42,1220755),(43,101165741277329),(45,17114521721),(46,1220741),(47,140202162692253),(48,2040053),(49,1044958823239434373),(51,963870384137904182),(52,1121520014555758751),(55,2007253),(56,1499315),(57,138555177050236),(58,2576175538225186111841110736715820),(59,589329282357246507198218420358),(60,16980091037),(61,8052884167513039563336315427872772),(62,127008694263967),(63,1491011),(64,959370636828057733),(65,12349333661),(66,7896165816038547464220),(67,9260828534336224198736),(68,14765695186),(69,139103322153119),(70,16442687608),(71,1148557008301686957),(72,139102516093015),(73,819724409534857270),(74,136349442048084),(75,69825968529463),(76,2064508),(77,136903426252884),(78,136901815623844),(79,16711622710),(80,12685000861),(81,711638018477965342),(83,14631420108),(84,2040040),(85,14295908548),(87,128108004565176),(88,14899929271),(89,16980091054),(91,138546787582048),(94,69277353541718),(95,16711663799),(96,968343197238165588),(99,2097401),(100,118211594043524),(101,134152768077972),(102,115459056894099),(103,14430150789),(104,1098999269653151892),(105,16712007893),(106,9371900838335818244189),(107,136353804157028),(108,1286293),(110,1144048458120224916),(112,1745045),(114,116556689252436),(115,1148513574035120285),(118,139647976980564),(123,16710942820),(125,74961296977421648385024031),(126,61146597431749877791969449800911650833),(127,17181909175),(128,1556663),(129,140202699579596),(133,16980287645),(134,140204444491959),(139,15033376853),(140,8560302679977849061511),(143,14295687332),(145,963886876812312661),(146,67),(147,604170356326675338804650090588),(148,32439284269078),(151,2891808),(152,41210631921581335768256080695476256888),(155,13356163221),(158,1148555357825917087),(159,2150175606465101724096830399414301),(160,1507488),(162,15101239501),(164,15101288661),(165,10000318548),(168,1515703),(170,16711622839),(171,68010268689594547740868765),(172,120960574341252),(173,17114800353),(174,2039993),(177,14765695159),(180,1499311),(181,14295728311),(183,1135033564230246556),(185,16980582625),(186,15101001887),(187,76473782561670215352418461),(190,15101001885),(191,136353669955668),(193,391859900516655133),(195,631416523351100934803113304096),(196,1117010369560166486),(198,15033098325),(199,12986944728738600034321),(203,127008023118020),(208,1499199),(210,12281913448),(211,1499257),(215,87971467526290),(228,162734633574436),(231,1098998719897116820),(241,13208337187768711438383),(242,421967749342211455522458759613479662010372),(247,100067236438150),(256,69827377815653),(260,1835104),(261,15385543905566645878885),(267,1950118015299518476),(268,8302034749398522790045),(270,486445391383289892),(277,136903425425462),(289,3800421126440300576799),(296,117112150016204),(308,69827109363767),(310,563009333223464977),(325,15385971783265373978725),(326,139102516404381),(336,1098999269652955284),(339,9798992004),(346,140200551743647),(365,1135023664799686749),(366,9335169515514951745656),(368,819742002123874407),(373,1148536114828992660),(377,572025880273846376),(387,127557309071495),(388,32039670540121858879045636),(389,1148544912465322129),(390,118210855846020),(391,140203236450511),(397,14295867549),(411,56630687752223),(422,85771571437601),(424,1148541615004664012),(425,8322211925),(428,208915598639149),(436,127008492937348),(445,1860056470931300383),(449,87421107708037),(450,130305886830728),(454,38085258954455229361668140),(460,567611759361752436411184634296069907660844),(463,563009333559525405),(465,1117010369560412188),(468,116556286443604),(476,14899929235),(479,15101280465),(510,120960574849172),(520,633901772900421572850433499272),(539,1022615550695096432830133616695),(569,15101255893),(576,8486331036855090659488),(580,563009332753727517),(590,12986944727638216015903),(637,9150621005035754135688),(704,13503584176538181550126),(726,88519075528796),(762,123709353820317),(768,1441288229865062429),(778,140202833797267),(804,9298113876332685008950),(808,15237573608719084118071),(810,8523350610944776216669),(823,1148544913673740498),(833,3547433),(835,16711860310),(836,1783483730447679532),(855,14942340130748496445506),(863,3547457),(875,14610298737421724516418),(887,3383639),(896,1139547610023633044),(901,3514721),(906,3416421),(907,3449189),(923,3481969),(929,4612172441275695628310),(982,175928370511889),(986,1841981044291584004),(1018,1711437685778587740),(1041,66527433596957),(1042,68726255484960),(1062,1396163716932059167),(1063,69827377799223),(1068,8781650092015765151889),(1117,175925551685661),(1127,3383607),(1128,3416445),(1140,3383679),(1159,9408956492908697215096),(1160,123705729646728),(1174,14899929223),(1193,140202162569375),(1204,13208413748962578186278),(1207,140202162667679),(1228,123709488152735),(1229,3383655),(1241,572025879065509920),(1265,202318529020005),(1273,1144019319786815620),(1289,100063947628598),(1295,1153060607929000084),(1296,208915598884909),(1298,3547445),(1311,21475074065),(1342,279253416017133590),(1358,127008694296791),(1367,4058770142157375029286),(1396,1040432681274720391),(1411,1148555358832672879),(1420,1333122671084675080),(1422,572025877991522335),(1424,1720444885033402430),(1433,139650191056927),(1437,100063679160374),(1464,1396163717401862163),(1466,2031721),(1471,13208337187768912887863),(1477,1071983719068778662),(1479,3547168),(1486,140202431144134),(1489,126035128849273411945013284),(1516,13134550210374361710597),(1533,8228216247351033626654),(1542,68726725247008),(1543,68725651120160),(1544,15503966423),(1553,140752589545631),(1554,463904850170871830),(1559,112713230590085),(1561,1396163716931960851),(1565,208915598770235),(1573,1148557009039925461),(1579,139104932864184),(1580,1148554810553540792),(1584,15503909011),(1597,1657384043480358929),(1621,140204713124024),(1633,10738704517),(1640,10671521937),(1644,140202162692255),(1654,3763487110841554223108),(1656,14647034586384019038212),(1659,3080313),(1664,1333132017067810824),(1666,15906414764),(1669,175928370454559),(1689,10738630791),(1705,88512699531280),(1706,1139547610023633080),(1721,1711436585126027349),(1753,1013422629388877957),(1761,202317388120143),(1773,1657385142991986705),(1791,136349240860792),(1797,24697053291),(1798,9150301219222755287160),(1814,9445872513900345000145)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753178 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x120409b84e90831 0xb4306816901ba 0x3fc0aa807100c2 0x171c01c802b000a) (w 0x30ec03a40098012 0x23445908a210fea 0x176c35a86b711d2 0x25c1d4402b8aba)) (q (w 0x9a406b4035904e 0xde2e38009080a 0x1afc01b802300cd 0x35c29e85c90ea2) (w 0x8e2e38009080a 0x6c59d8a1305e5 0xa200dc1a70046 0x225c01688910a72))) (q (q (w 0x1ad445d40238036 0x22c3d787cf06f6 0x6c00488350216 0x213c05b4029800a) (w 0x6c26888350052 0x20ba014c0050046 0x2dc427817505c2 0xa4016815d1aaa)) (q (w 0x8c002801b09a2 0xde100882e8053 0xd41a9884f1069 0x2400d80290a7e) (w 0xdc1a940498046 0x6c014853f006a 0x12401680230012 0x14fc01a8353109e)))) (q (q (q (w 0x6c00480290046 0x21b423a81630047 0x1426880b706a6 0x22014c0090036) (w 0xa4011801b007a 0x229c01582fe806b 0x21b4014889710aa 0x8c00c801b006a)) (q (w 0x2da014c0230342 0x6c00284d118ae 0x6e011802902aa 0x8c03880690009) (w 0xb1c05f40058052 0x6400d80291366 0x143e4402b8046 0x2c74014802d0056))) (q (q (w 0x8c00c801b0012 0xff418e8250800b 0xf9c04a82dd0112 0x6e2b487428013) (w 0x22d407380a10261 0x1dd2011c0050332 0x19403682a7001e 0x354c0298cc3020a)) (q (w 0x5415a400f8266 0x5c0644015858e 0xf6c02f80cf19b2 0xa61688242802f) (w 0x5ac0b78081008d 0xefc1a882188057 0xd60d18149028a 0x5fa01bc1e50501))))) (q (q (q (q (w 0x47a01ec00502b6 0x11e00288710062 0x33443d98a3f0f25 0x220201dc0050076) (w 0x1afc076803b0842 0x226c29f85c90ea2 0x1afc68580050fa6 0x226c29f85c90ea2)) (q (w 0x17fc017403b800a 0x5740688051018e 0x14018806f01da 0x223c41c803b116a) (w 0x208c042402f800a 0x16c2a18099051a 0x289468580a30516 0x17243a887490d7e))) (q (q (w 0x142a18093017a 0xc601782090842 0x4fa014c18b0051 0x15840c78c250592) (w 0x78c63d84070816 0x1c3c393873d16fe 0xee0c884fd171e 0x1e3a024c0e119a1)) (q (w 0xa343d780490076 0x2dd445080290f9e 0x241c98897114e 0x33b418a8bd88077) (w 0x16842d9840f0156 0x21345b8852d0b3e 0x1bbc38a81d703ba 0x1ad435b8a7d119e)))) (q (q (q (w 0x3d424c8d0b05a2 0x52027c50d0316 0x63c204848f0d5e 0x156c2af86090882) (w 0x233c39b870b18f6 0x1eb435a86bb0d7a 0x189c3d780b3058e 0x132c146813d0f1e)) (q (w 0x160c02787cf0616 0x241c9803b0662 0x229c5ba806f0bca 0x64c0214009912e) (w 0x1f3c024878f0776 0x15745ba88a10052 0x370c1c64015912e 0x29f439b81d913c6))) (q (q (w 0xb4409486bb0036 0x15740c580f51a16 0xeec043403b800a 0x160c220800f0c3e) (w 0x654053890f0542 0x38403781cf0636 0x225c2ae863716ea 0x11641cf400f8f9e)) (q (w 0x143401d800f0f5e 0x2404c855d002a 0xe41048b75112e 0x71c61980368013) (w 0x87412386a30382 0x1f1c2ae81270416 0x1bc0ef80290f96 0x1f2401d8890801f)))))) (q (q (q (q (q (w 0x4a407e400f801e 0x1cf40c78409091e 0x2e3c2b185650e1e 0xd343d38789181a) (w 0x9b200ac34d104a 0x22443c587a90aba 0x3c02b8083002a 0x14bc06880990882)) (q (w 0x31c069815d0c52 0x1bc0708009005a 0x41a004c2090072 0x264220855d0b5a) (w 0x27c0708cab01a2 0x1bc004882d106a 0xbc018801700fe 0x14fc29c80f68013))) (q (q (w 0x544065400f96ea 0x56038806f01c2 0x1bc07081510055 0x54004401780e2) (w 0x52c1a581088013 0x1045fd892d0832 0x218c05481250072 0x8ac04d80e50752)) (q (w 0x56002800902fe 0x20c0a082db0b59 0x157400a80290f82 0x26c1158cab10de) (w 0x21c41d4886510c6 0x14004817f01ca 0x18c461187d28013 0x5140488011014e)))) (q (q (q (w 0x20e444085c90292 0x3042e3800f008e 0x56002800909a2 0x23c7168d05060d) (w 0x11d462580330bca 0x9a014c06f0c56 0x25a4009844106b2 0xd7408c832502b2)) (q (w 0x72402c801d000e 0x151c00781df1a02 0x1d4434185c70a1a 0x1d1c4cd874911a2) (w 0x33dc3a787371c16 0x1e0a483bf028a 0x384003820b1059 0x26467b8749001e))) (q (q (w 0x171c28685470052 0x151c00a8029002e 0x134406085c70a1a 0x287a003c0050012) (w 0x1e22009c62b01c2 0x160c51f87c710b2 0x22443d380110662 0xa2c3a886bf105a)) (q (w 0x51401a80a70972 0x1d44512800f0292 0x4c04c8cf70e92 0x1c004800f034a) (w 0x1adc45d4007802a 0x5d410587b30fa6 0x1c040ae80990bea 0x11c41c80ed116a))))) (q (q (q (q (w 0x46002800f1136 0x1802009c0130131 0x82c3e786b70092 0x225c3d78835066e) (w 0x3840ad8035002e 0x4c28685f3001e 0x1c23980390022 0xc2c3e740158012)) (q (w 0xc0451f81850f1e 0x2284053820b0d6e 0x51401a88970f5e 0x3c070814902b6) (w 0x1c0088013002a 0xf443840078012 0x1e0028009000e 0x45c45a400987ce))) (q (q (w 0x2292008c005000e 0x266403e832516fe 0xbe2009c0051136 0x62400987d31666) (w 0x1d4435f841f0126 0x15042e487471336 0x1c002889b116a 0x9444d40138012)) (q (w 0x4445a8013000a 0x1e40bb4011800a 0xc04c808d0bca 0x1ec36b40138012) (w 0x303c24e8d73038e 0xb44228855d1746 0x1adc46886b5119e 0x1c68586bd0e16)))) (q (q (q (w 0x14b40f580b2802b 0x10441c386190c12 0xa9c06481970b66 0xe14617804d06d2) (w 0x29c0018c611bfe 0x17941878335173a 0x24b403b40178012 0x63c2b8848d0c4e)) (q (w 0x195400b878f1bb6 0x23400985e50f5e 0xe141ba80150132 0x1c2c5ce8dff014e) (w 0xcd4630830f0e6e 0x342c45086bb0d7a 0x215444b88a70082 0xc43e800b106a))) (q (q (w 0x2c1c6ed40138012 0x10dc3c782c70e62 0x228402e8383030e 0x16bc6088325061a) (w 0x13244b789530772 0x2c41a80130f9e 0x24008800310fa 0x44001888b001e)) (q (w 0x38340bd400b8012 0x4e0ca80d9020a 0xc445841d0015 0x2e00480070022) (w 0xa9c6ff8ae909f5 0xbac02e813700aa 0x2c038887d02a2 0x107400480110006))))))) (q (q (q (q (q (w 0x2400880031116 0x36cc006400b800e 0x19bc19a8a9d061e 0x1ebc0ab8062801b) (w 0x10540c0818507c2 0x3c25a82d1030e 0x1f3a00ac0090006 0x22842a380151222)) (q (w 0x37fc153805d001a 0xc25a8615125a 0xc00588350012 0x2c00080090022) (w 0x1cdc6e140018022 0x1adc35d81d90732 0x4a400d82ff14fa 0x3ec003855d001e))) (q (q (w 0x225c45382d101ea 0x20d4091818910aa 0x2406c81a30006 0x2dfa006c005000e) (w 0x1c8461981f919e2 0xe6434486a30cfa 0x15d410e81c1038e 0x13f40ef8aaf0aee)) (q (w 0x56003800f0aba 0x5461d86510ead 0x1c2ae83d109fa 0x60c00683a2802b) (w 0x2400188350312 0x2e2a006c005000e 0x7bc06683310b06 0x34cc177811b0046)))) (q (q (q (w 0x12f40018013035e 0x228400480d9033a 0x225c42a8835002a 0x2400187cf114e) (w 0x8401f87b48027 0x2c64025872f03ee 0xe342c081c1042e 0x278c6e182c9059e)) (q (w 0x1a0c38b873705f2 0x1d8c3ae875f0d7e 0xe8c22f826d0bf6 0x1574007800d0026) (w 0x6240918835002a 0xc453889710aa 0x360048007000a 0x3e006815102f9))) (q (q (w 0x157400784890745 0x4091800d0032 0x2c0088003112e 0x63a000c009000e) (w 0x1e4c057848d025e 0x20c0cd87b301aa 0x229442e80410fa6 0xb405481410302)) (q (w 0x14202888f02ba 0x27cc04e40038012 0x2c4059805d02e2 0x20e4080816901ba) (w 0x31c31981410006 0x14000806102ba 0x68c24487b28007 0x1cc2ae81410302))))) (q (q (q (q (w 0x1c44d817302ba 0xe0008003000a 0x220c3e380411121 0x2a2005c07f105a) (w 0x36000815d015e 0x1c22881811049 0xc243288398801f 0x71c0e085750aee)) (q (w 0x2abc07886b50d6e 0xb4461282ff043a 0x1f142ae84fd03be 0xb40078887110a) (w 0x3e00381810002 0x20ac50986491819 0x40c0058375001e 0x5040c0800d0992))) (q (q (w 0x2a4655852f0132 0x1014000802d02ba 0x26004807f0006 0x31c080861b0161) (w 0x56c00180010012 0xe2001c0010006 0xc00085c7031a 0xc3434009800e)) (q (w 0x56c44d400b8002 0x3600280090002 0x402288af0029 0x9f403f80030016) (w 0x56c0038005001a 0x2292005c0090002 0xb4005800902b6 0x226a005c0050002)))) (q (q (w 0x24000882d021a 0x1224022400d800a 0x3e00380010006 0x64007801f0f65) (w 0xc02288390aba 0x2c0008009001a 0x3162001c007000a 0x40308003013e)) (w 0xb0012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h20 h28 h30 h32 h44 h56 h58 h59 h64 h75 h76 h100 h114 h120 h123
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4013,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1061 85),(R Z2167 u108 108),Z3205⟩,⟨⟨(R Z298 u69 69),Z4132,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1363 u28 28) u59 59),Z2373,Z3512⟩,⟨(R u76 Z608 76),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),(R Z2537 u114 114),Z3746⟩,⟨Z777,(R u101 Z1932 101),Z2832,Z3905⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4049,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1109 85),(R u44 Z2229 44),(R Z3259 u123 123)⟩,⟨⟨Z401,Z4151,Z401,Z401⟩,(R Z1470 u30 30),Z2394,Z3572⟩,⟨Z650,(R u100 Z1753 100),Z2630,Z3786⟩,⟨(R u76 Z814 76),(R u101 Z1985 101),(R u57 Z2928 57),Z3950⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4084,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1230 u84 84) u96 96) u120 120),Z2329,Z3323⟩,⟨Z476,Z1546,Z2421,Z3620⟩,⟨Z701,Z1811,(R u20 Z2662 20),Z3835⟩,⟨(R u20 Z896 20),(R u100 Z2044 100),(R u121 Z2978 121),Z3970⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4114,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1288,Z2349,Z3447⟩,⟨(R u76 Z501 76),Z1579,Z2464,Z3690⟩,⟨Z731,(R u37 Z1879 37),(R u56 Z2766 56),Z3878⟩,⟨(R u20 Z946 20),(R u121 Z2102 121),(R u57 Z3117 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4034,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u44 Z2177 44),Z3209⟩,⟨⟨Z332,Z4136,Z332,Z332⟩,Z1378,Z2379,Z3521⟩,⟨(R (R u76 (R Z615 u75 75) 76) u108 108),(R u37 (R u1 Z1677 1) 37),(R Z2565 u58 58),Z3761⟩,⟨Z786,(R u101 Z1937 101),Z2852,(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4055,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1128,(R u44 (R (R Z2249 u12 12) u36 36) 44),Z3291⟩,⟨⟨Z405,Z4157,Z405,Z405⟩,(R u85 Z1484 85),Z2402,Z3578⟩,⟨(R Z665 u69 69),Z1785,(R Z2644 u123 123),Z3816⟩,⟨(R Z827 u96 96),(R u101 Z1996 101),(R u121 Z2933 121),Z3954⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4088 u114 114),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1239 57),Z2335,Z3331⟩,⟨(R Z481 u12 12),(R u32 Z1554 32),Z2427,Z3641⟩,⟨Z707,(R u100 Z1851 100),Z2700,Z3859⟩,⟨Z901,Z2052,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3974⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4118,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R Z1313 u30 30) u58 58),Z2358,Z3456⟩,⟨Z505,Z1596,Z2471,Z3710⟩,⟨Z749,(R u101 Z1891 101),Z2771,Z3882⟩,⟨Z980,(R u44 Z2119 44),(R u121 Z3138 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2207,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z343,(R Z4141 u114 114),Z343,Z343⟩,(R (R Z1392 u75 75) u123 123),Z2385,Z3531⟩,⟨Z619,(R u101 (R u65 Z1703 65) 101),Z2613,Z3774⟩,⟨(R u32 Z793 32),(R u101 Z1941 101),(R (R u56 (R Z2881 u24 24) 56) u64 64),Z3916⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4059,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),(R u101 Z2304 101),(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R u65 Z437 65),Z4161,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1493 85),Z2412,Z3608⟩,⟨(R Z670 u69 69),(R u100 Z1797 100),(R u56 Z2648 56),Z3826⟩,⟨(R u21 (R u1 Z847 1) 21),Z2009,(R u121 Z2941 121),Z3959⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4093,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1251 57),Z2341,Z3341⟩,⟨Z491,(R u32 Z1559 32),Z2435,Z3651⟩,⟨Z717,(R u100 Z1860 100),(R u37 (R u21 Z2720 21) 37),Z3864⟩,⟨(R (R Z931 u84 84) u114 114),(R u57 Z2067 57),(R (R Z3099 u108 108) u123 123),Z3979⟩⟩,⟨⟨⟨Z261,Z4123,Z261,Z261⟩,Z1335,Z2365,Z3488⟩,⟨Z529,(R Z1600 u96 96),(R Z2482 u108 108),Z3719⟩,⟨Z760,(R u101 Z1901 101),Z2806,Z3886⟩,⟨(R Z985 u84 84),(R u44 Z2132 44),Z3155,(R Z4002 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4044,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1103 85),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3245⟩,⟨⟨Z353,(R Z4146 u114 114),Z353,Z353⟩,(R u76 Z1430 76),Z2389,Z3566⟩,⟨(R Z643 u5 5),Z1732,(R Z2618 u59 59),Z3780⟩,⟨Z807,(R u37 Z1961 37),(R u57 Z2923 57),Z3944⟩⟩,⟨⟨⟨Z87,Z4064,Z87,Z87⟩,(R u85 Z1168 85),(R u101 Z2317 101),Z3317⟩,⟨Z459,Z1536,Z2416,Z3616⟩,⟨(R Z694 u30 30),(R u100 Z1801 100),(R u56 (R u20 Z2654 20) 56),Z3830⟩,⟨(R u85 (R u65 Z873 65) 85),Z2026,(R (R u121 Z2945 121) u123 123),Z3964⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,(R u121 Z1274 121),Z2345,Z3385⟩,⟨(R u76 Z497 76),(R u32 Z1563 32),(R u44 Z2446 44),Z3666⟩,⟨Z722,(R u100 Z1867 100),(R u101 (R u85 Z2746 85) 101),Z3874⟩,⟨(R u20 Z941 20),(R u57 Z2080 57),Z3105,Z3985⟩⟩,⟨⟨⟨Z288,Z4127,Z288,Z288⟩,Z1339,Z2369,Z3505⟩,⟨(R Z534 u12 12),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),(R Z2487 u108 108),Z3727⟩,⟨(R Z772 u75 75),(R u37 Z1907 37),(R u56 Z2814 56),Z3899⟩,⟨(R (R (R u20 Z1014 20) u24 24) u28 28),Z2161,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4014,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),(R Z2169 u108 108),Z3206⟩,⟨⟨Z309,(R Z4133 u114 114),Z309,Z309⟩,(R (R Z1364 u28 28) u59 59),Z2374,Z3515⟩,⟨(R u76 (R Z612 u75 75) 76),Z1659,Z2560,Z3755⟩,⟨Z779,(R u101 Z1933 101),Z2849,Z3907⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4051,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1110 85),(R u44 Z2235 44),(R Z3260 u123 123)⟩,⟨⟨Z402,Z4152,Z402,Z402⟩,(R u85 Z1475 85),Z2398,Z3574⟩,⟨Z651,(R Z1763 u114 114),Z2639,Z3787⟩,⟨(R u76 Z816 76),(R u101 Z1986 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3951⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4085,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),Z2330,Z3325⟩,⟨Z477,(R Z1547 u96 96),Z2424,Z3632⟩,⟨Z702,Z1817,(R u56 (R u20 Z2665 20) 56),Z3841⟩,⟨(R u20 Z897 20),Z2046,(R u121 Z2979 121),Z3971⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4115,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2351,Z3449⟩,⟨Z502,Z1591,Z2465,Z3694⟩,⟨Z734,(R u37 (R Z1888 u5 5) 37),(R u56 Z2767 56),Z3879⟩,⟨Z954,(R u121 Z2106 121),(R u57 Z3118 57),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4036,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1068 85),(R u44 Z2179 44),Z3210⟩,⟨⟨Z333,Z4138,Z333,Z333⟩,(R Z1389 u123 123),Z2380,Z3524⟩,⟨(R (R u76 (R Z616 u75 75) 76) u108 108),(R u37 (R u1 Z1678 1) 37),(R Z2567 u58 58),Z3762⟩,⟨(R u32 Z787 32),(R u101 Z1938 101),(R Z2855 u120 120),Z3911⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4056,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R u37 Z2278 37),Z3293⟩,⟨⟨Z406,Z4158,Z406,Z406⟩,(R u85 Z1487 85),Z2406,Z3579⟩,⟨(R Z666 u69 69),(R Z1787 u36 36),(R Z2645 u123 123),Z3817⟩,⟨Z830,(R u101 Z1997 101),(R u121 Z2934 121),Z3955⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4089,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1242 57),Z2336,Z3333⟩,⟨(R u76 Z486 76),(R u32 Z1556 32),Z2428,Z3644⟩,⟨Z709,(R u100 Z1854 100),(R u37 (R u21 Z2710 21) 37),Z3860⟩,⟨Z903,(R u100 Z2055 100),Z3089,Z3975⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4119,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2359,Z3458⟩,⟨Z510,Z1597,Z2475,Z3713⟩,⟨Z753,(R u101 Z1894 101),Z2778,Z3883⟩,⟨Z981,Z2124,(R u121 Z3143 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4041,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,(R (R Z2217 u108 108) u123 123),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z344,(R Z4142 u114 114),Z344,Z344⟩,(R (R Z1393 u75 75) u123 123),Z2386,Z3534⟩,⟨Z621,(R u101 (R u65 Z1704 65) 101),(R Z2615 u59 59),Z3775⟩,⟨(R u32 Z797 32),Z1958,(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3917⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4060,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1158 85),(R u101 Z2310 101),(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R u65 Z449 65),Z4165,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1496,Z2413,Z3613⟩,⟨Z671,(R u100 Z1798 100),Z2649,Z3827⟩,⟨(R u21 (R u1 Z849 1) 21),Z2011,(R u121 Z2942 121),Z3960⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4094,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1265 121),Z2342,Z3351⟩,⟨Z492,(R u32 Z1560 32),(R u44 Z2436 44),Z3661⟩,⟨Z719,(R u100 Z1863 100),(R u101 (R u85 Z2736 85) 101),Z3866⟩,⟨(R (R Z932 u84 84) u114 114),(R u57 Z2070 57),(R (R Z3101 u108 108) u123 123),Z3980⟩⟩,⟨⟨⟨Z262,Z4124,Z262,Z262⟩,Z1336,Z2366,Z3491⟩,⟨Z530,(R Z1601 u96 96),(R Z2483 u108 108),Z3722⟩,⟨Z764,(R u101 (R Z1904 u69 69) 101),(R u56 Z2811 56),Z3896⟩,⟨(R u20 Z992 20),(R Z2142 u58 58),Z3158,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4045,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1105 85),(R (R Z2222 u75 75) u123 123),Z3247⟩,⟨⟨Z368,(R Z4147 u114 114),Z368,Z368⟩,(R u76 Z1436 76),Z2390,Z3568⟩,⟨Z645,(R Z1734 u36 36),(R Z2619 u59 59),Z3782⟩,⟨(R u76 Z808 76),(R u37 Z1970 37),(R u57 Z2924 57),Z3945⟩⟩,⟨⟨⟨Z88,Z4081,Z88,Z88⟩,(R u85 Z1169 85),(R u101 Z2320 101),Z3318⟩,⟨Z465,Z1543,Z2417,Z3617⟩,⟨(R Z695 u30 30),Z1808,(R u20 Z2656 20),Z3831⟩,⟨(R u85 (R u65 Z875 65) 85),(R u56 Z2031 56),(R u121 Z2973 121),Z3965⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4100,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u121 Z1277 121),Z2346,Z3412⟩,⟨(R u76 Z498 76),Z1566,(R u44 Z2448 44),Z3668⟩,⟨Z723,(R (R u100 Z1868 100) u108 108),Z2753,Z3875⟩,⟨(R u20 Z943 20),(R u121 Z2093 121),(R u57 Z3106 57),Z3986⟩⟩,⟨⟨⟨Z291,Z4128,Z291,Z291⟩,Z1340,Z2370,Z3508⟩,⟨(R u76 Z602 76),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2488,Z3730⟩,⟨(R Z773 u75 75),(R u37 Z1908 37),(R u56 Z2815 56),Z3901⟩,⟨(R (R (R u20 Z1015 20) u24 24) u28 28),(R Z2164 u108 108),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4015,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1064 85),Z2170,Z3207⟩,⟨⟨(R Z323 u5 5),Z4134,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1365 u28 28) u59 59),Z2375,Z3517⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u37 (R u1 Z1666 1) 37),(R Z2562 u58 58),Z3756⟩,⟨(R u32 Z780 32),(R u101 Z1934 101),Z2850,Z3908⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4052,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),(R u44 (R (R Z2247 u12 12) u36 36) 44),(R Z3262 u123 123)⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,(R u85 Z1481 85),Z2399,Z3575⟩,⟨Z656,Z1765,(R Z2641 u123 123),Z3789⟩,⟨Z818,(R u101 Z1987 101),(R u121 Z2931 121),Z3952⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4086,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R (R Z1234 u84 84) u96 96) u120 120),Z2332,Z3327⟩,⟨Z478,(R Z1550 u96 96),Z2425,Z3635⟩,⟨Z703,(R u100 Z1847 100),(R u100 Z2681 100),Z3854⟩,⟨(R u20 Z898 20),(R u100 Z2048 100),(R u121 Z2982 121),Z3972⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4116 u114 114),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2353,Z3452⟩,⟨Z503,Z1592,Z2469,Z3707⟩,⟨Z747,(R u101 Z1889 101),(R u56 Z2768 56),Z3880⟩,⟨Z956,(R u121 Z2109 121),(R u121 Z3132 121),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1069 85),Z2185,Z3211⟩,⟨⟨Z334,Z4139,Z334,Z334⟩,(R (R Z1390 u75 75) u123 123),Z2382,Z3525⟩,⟨(R (R u76 Z617 76) u108 108),(R u101 (R u65 Z1692 65) 101),Z2594,Z3763⟩,⟨(R u32 Z791 32),(R u101 Z1939 101),(R Z2856 u120 120),Z3913⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4057 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1144 21),(R u37 Z2285 37),Z3296⟩,⟨⟨(R u1 Z408 1),Z4159,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1488 85),Z2409,Z3589⟩,⟨(R Z668 u69 69),(R Z1788 u36 36),(R Z2646 u123 123),Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1998 101),(R u121 Z2939 121),Z3956⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4090,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1245 57),Z2339,Z3337⟩,⟨(R u76 Z488 76),(R u32 Z1557 32),Z2432,Z3645⟩,⟨Z713,(R u100 Z1856 100),(R u37 (R u21 Z2716 21) 37),Z3861⟩,⟨Z908,(R Z2061 u120 120),Z3091,Z3976⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4121,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1325,Z2361,Z3460⟩,⟨Z524,Z1598,Z2477,Z3715⟩,⟨Z754,(R u101 Z1895 101),Z2799,Z3884⟩,⟨Z982,(R u44 Z2128 44),(R u121 Z3144 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4042 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1083 21),(R (R (R Z2219 u75 75) u108 108) u123 123),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z349 u69 69),(R Z4143 u114 114),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u76 Z1423 76),Z2387,Z3563⟩,⟨Z622,Z1712,(R Z2616 u59 59),Z3776⟩,⟨(R u76 Z804 76),(R u37 Z1959 37),(R (R u56 (R Z2884 u24 24) 56) u64 64),Z3940⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4062,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1166 85),(R u101 Z2311 101),(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R u65 Z450 65),Z4166,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1532,Z2414,Z3614⟩,⟨Z678,(R u100 Z1799 100),(R u20 Z2651 20),Z3828⟩,⟨(R u85 (R u65 Z862 65) 85),(R u56 Z2019 56),(R u121 Z2943 121),Z3961⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4097,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1268 121),Z2343,Z3357⟩,⟨Z495,(R u32 Z1561 32),Z2437,Z3663⟩,⟨Z720,(R (R u100 Z1865 100) u108 108),(R u101 (R u85 Z2742 85) 101),Z3868⟩,⟨(R (R Z933 u84 84) u114 114),(R u57 Z2074 57),(R (R Z3102 u108 108) u123 123),Z3983⟩⟩,⟨⟨⟨Z284,(R Z4125 u114 114),Z284,Z284⟩,Z1337,Z2367,Z3500⟩,⟨Z531,(R Z1603 u96 96),(R Z2484 u108 108),Z3724⟩,⟨Z765,Z1905,(R u56 Z2812 56),Z3897⟩,⟨(R (R (R u20 Z1010 20) u24 24) u28 28),Z2150,(R (R Z3179 u58 58) u64 64),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4047,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1107 85),(R u44 Z2224 44),Z3257⟩,⟨⟨Z392,Z4148,Z392,Z392⟩,(R (R Z1442 u84 84) u96 96),Z2391,Z3569⟩,⟨Z647,(R u100 Z1749 100),(R Z2620 u59 59),Z3783⟩,⟨(R u76 Z810 76),(R u37 Z1972 37),(R u57 Z2925 57),Z3947⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4082,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1170 85),(R u101 Z2322 101),Z3321⟩,⟨Z466,Z1544,Z2418,Z3618⟩,⟨(R Z697 u30 30),Z1809,(R u56 Z2658 56),Z3832⟩,⟨Z883,(R Z2033 u36 36),(R u121 Z2975 121),Z3967⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4101,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u121 Z1280 121),Z2347,Z3427⟩,⟨(R u76 Z499 76),Z1569,(R Z2459 u64 64),Z3670⟩,⟨Z724,(R (R u100 Z1869 100) u108 108),(R u56 Z2764 56),Z3876⟩,⟨(R u20 Z944 20),(R u121 Z2096 121),(R u57 Z3111 57),Z3990⟩⟩,⟨⟨⟨Z293,Z4130,Z293,Z293⟩,Z1341,Z2371,Z3509⟩,⟨(R u76 Z603 76),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R u57 Z2490 57),Z3735⟩,⟨(R Z775 u75 75),(R u37 Z1911 37),Z2823,Z3902⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2165 u108 108),Z3187,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4016,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1065 85),(R u44 Z2175 44),Z3208⟩,⟨⟨Z331,Z4135,Z331,Z331⟩,(R (R Z1366 u28 28) u59 59),Z2376,Z3519⟩,⟨(R (R u76 (R Z614 u75 75) 76) u108 108),(R u37 (R u1 Z1672 1) 37),(R Z2563 u58 58),Z3759⟩,⟨(R u32 Z785 32),(R u101 Z1936 101),Z2851,Z3909⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4054,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1112 85),(R u44 (R (R Z2248 u12 12) u36 36) 44),(R Z3263 u123 123)⟩,⟨⟨Z404,Z4156,Z404,Z404⟩,(R u85 Z1482 85),Z2401,Z3577⟩,⟨Z657,Z1782,(R Z2642 u123 123),Z3792⟩,⟨(R u76 Z821 76),(R u101 Z1995 101),(R u121 Z2932 121),(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4087 u114 114),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,Z2333,Z3328⟩,⟨Z479,Z1553,Z2426,Z3639⟩,⟨Z704,(R u100 Z1848 100),(R (R (R Z2695 u84 84) u114 114) u120 120),Z3858⟩,⟨(R u20 Z899 20),(R u100 Z2050 100),Z3052,(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4117,(R u76 Z178 76),(R u76 Z178 76)⟩,(R (R Z1312 u28 28) u58 58),Z2356,Z3454⟩,⟨Z504,Z1595,Z2470,Z3708⟩,⟨Z748,(R u101 Z1890 101),Z2770,Z3881⟩,⟨Z962,Z2117,(R u121 Z3137 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1073 85),(R Z2196 u59 59),Z3231⟩,⟨⟨Z335,Z4140,Z335,Z335⟩,(R (R Z1391 u75 75) u123 123),Z2383,Z3530⟩,⟨Z618,(R u101 (R u65 Z1698 65) 101),Z2610,Z3764⟩,⟨Z792,(R u101 Z1940 101),(R (R u56 Z2880 56) u64 64),Z3915⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4058,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1145 21),Z2299,Z3302⟩,⟨⟨(R u1 Z411 1),Z4160,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1490 85),Z2411,Z3591⟩,⟨(R Z669 u69 69),(R u100 Z1796 100),Z2647,Z3825⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z2000 101),(R u121 Z2940 121),Z3958⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4092,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1248 57),Z2340,Z3339⟩,⟨(R u76 Z489 76),(R u32 Z1558 32),Z2434,Z3649⟩,⟨Z715,(R u100 Z1857 100),(R u37 (R u21 Z2719 21) 37),Z3862⟩,⟨(R Z930 u84 84),Z2064,Z3096,Z3978⟩⟩,⟨⟨⟨Z247,Z4122,Z247,Z247⟩,Z1326,Z2362,Z3467⟩,⟨Z528,Z1599,Z2481,Z3716⟩,⟨Z758,(R u101 Z1898 101),(R (R Z2802 u114 114) u120 120),Z3885⟩,⟨(R Z983 u84 84),(R u44 Z2130 44),(R u121 Z3150 121),(R Z4001 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1102 u24 24) u30 30),(R (R (R Z2220 u75 75) u108 108) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z352 u69 69),(R Z4145 u114 114),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1424,Z2388,Z3564⟩,⟨(R Z639 u5 5),Z1729,Z2617,Z3778⟩,⟨Z805,(R u37 Z1960 37),(R (R u56 (R Z2885 u24 24) 56) u64 64),Z3942⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4063,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),(R u101 Z2313 101),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R Z455 u75 75),Z4167,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1533,Z2415,Z3615⟩,⟨Z684,(R u100 Z1800 100),(R u56 Z2652 56),Z3829⟩,⟨(R u85 (R u65 Z868 65) 85),(R u56 Z2025 56),(R u121 Z2944 121),Z3962⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4098,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u121 Z1271 121),Z2344,Z3359⟩,⟨(R u76 Z496 76),(R u32 Z1562 32),(R u44 Z2442 44),Z3665⟩,⟨Z721,(R (R u100 Z1866 100) u108 108),(R u101 (R u85 Z2745 85) 101),Z3873⟩,⟨Z936,(R u57 Z2076 57),(R (R Z3103 u108 108) u123 123),Z3984⟩⟩,⟨⟨⟨Z287,Z4126,Z287,Z287⟩,Z1338,Z2368,Z3501⟩,⟨Z532,(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32),(R Z2486 u108 108),Z3725⟩,⟨(R Z771 u75 75),(R u37 Z1906 37),(R u56 Z2813 56),Z3898⟩,⟨(R (R (R u20 Z1011 20) u24 24) u28 28),Z2152,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4048,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1108 85),(R u44 Z2226 44),(R Z3258 u123 123)⟩,⟨⟨Z400,Z4149,Z400,Z400⟩,(R u21 Z1462 21),Z2392,Z3570⟩,⟨Z648,(R u100 Z1751 100),Z2626,Z3784⟩,⟨Z812,(R u37 Z1974 37),(R u57 Z2927 57),Z3948⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4083,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1171 85),Z2325,Z3322⟩,⟨Z469,Z1545,Z2420,Z3619⟩,⟨Z700,Z1810,(R u56 (R u20 Z2660 20) 56),Z3833⟩,⟨(R u20 Z894 20),(R u100 Z2042 100),(R u121 Z2976 121),Z3968⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4102,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1282,Z2348,Z3441⟩,⟨(R u76 Z500 76),Z1572,Z2463,Z3689⟩,⟨Z730,(R (R u100 Z1870 100) u108 108),(R u56 Z2765 56),Z3877⟩,⟨(R u20 Z945 20),(R u121 Z2100 121),(R u57 Z3112 57),Z3991⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4131,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1358,Z2372,Z3510⟩,⟨(R u76 Z605 76),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),Z2511,Z3742⟩,⟨(R Z776 u75 75),(R u37 Z1913 37),Z2824,Z3904⟩,⟨(R u85 Z1060 85),(R Z2166 u108 108),Z3200,Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
