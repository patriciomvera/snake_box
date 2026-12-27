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
private def s2610718 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874339) (lf 57349) (lf 57349)) (lf 1035923583015338118) (lf 6241820693) (lf 8523833403)) (node (node (lf 112710479126669) (lf 138552827412566) (lf 112710479126669) (lf 112710479126669)) (lf 9002857885867424759972) (lf 123709890928845) (lf 3244303)) (node (lf 30238650327059) (lf 21475344416) (lf 141302345490593) (lf 3260747)) (node (lf 86441664369572614550798358) (lf 1053962173398220994) (lf 16980484301) (lf 3359103))) (node (node (node (lf 2483101701) (lf 123157382692916) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 122060220809414) (lf 141304224653533)) (node (node (lf 927837190414786694) (lf 16913358972) (lf 927837190414786694) (lf 927837190414786694)) (lf 104465887019174) (lf 69825498701915) (lf 3178789)) (node (lf 101165808386184) (lf 1459208065340948484) (lf 15906660517) (lf 3539291)) (node (lf 6509830175) (lf 8707854109071898083468) (lf 1144045712696983758) (lf 15771762704))) (node (node (node (lf 1543577607) (lf 138550679928886) (lf 1543577607) (lf 1543577607)) (lf 11879702695) (lf 16846135515) (lf 141304358985967)) (node (lf 1812127763) (lf 139100906021021) (lf 140202833862875) (lf 3375413)) (node (lf 981871590655615122) (lf 15503843527) (lf 13208364209916567142438) (lf 3424615)) (node (lf 1335331) (lf 14966972559) (lf 2007251) (lf 15771861020))) (node (node (node (lf 1140924421) (lf 16913031292) (lf 1140924421) (lf 1140924421)) (lf 12282405043) (lf 53332555767837) (lf 141304157634784)) (node (lf 10537312403) (lf 8523341871) (lf 9371954918371161194654) (lf 3375425)) (node (lf 103914386186381) (lf 127557309087940) (lf 1908967) (lf 3375481)) (node (lf 810742502000967812) (lf 15101206673) (lf 2007253) (lf 136350046027806)))) (node (node (node (node (lf 1204357) (lf 1925283) (lf 1204357) (lf 1204357)) (lf 162734700527624) (lf 121510330671253) (lf 17114816731)) (node (node (lf 918828892453732493) (lf 15772418144) (lf 918828892453732493) (lf 918828892453732493)) (lf 9002857885867424645268) (lf 123709890863261) (lf 3277079)) (node (lf 47832447049751) (lf 21475344416) (lf 141302345375905) (lf 3293521)) (node (lf 122606352326811) (lf 5167947789) (lf 1135037413930401964) (lf 3473791))) (node (node (node (lf 9463472261) (lf 136351522422836) (lf 9463472261) (lf 9463472261)) (lf 11879686285) (lf 122060220809414) (lf 9445872513900345131228)) (node (node (lf 44532435656713) (lf 139654620758136) (lf 44532435656713) (lf 44532435656713)) (lf 136351858475188) (lf 53332690001951) (lf 3408169)) (node (lf 50029859676187) (lf 1745093) (lf 1099008067021586628) (lf 3293535)) (node (lf 6509830161) (lf 7449747535) (lf 202317522370664) (lf 86871887822876))) (node (node (node (lf 2617434119) (lf 14362001475) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 14698569883) (lf 1153061709118554334)) (node (lf 12013707411) (lf 139100905906333) (lf 123710025162911) (lf 3506485)) (node (lf 1286173) (lf 15503777927) (lf 131407143297191) (lf 3342701)) (node (lf 811043) (lf 6510223439) (lf 2056371) (lf 10603487262))) (node (node (node (lf 1122439) (lf 123159530176596) (lf 1122439) (lf 1122439)) (lf 12282388627) (lf 68725718556749) (lf 3252619)) (node (lf 117108525670547) (lf 69823216672799) (lf 1843297) (lf 3506497)) (node (lf 6936696433977169445004) (lf 127557309087880) (lf 893035) (lf 3473785)) (node (lf 3691307015) (lf 6107603027) (lf 25233924200) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 1098995421161226388) (lf 1711436586065690716)) (node (node (lf 9961593105863934074886) (lf 15435915366) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1396149973036711958) (lf 139103053717661) (lf 3391773)) (node (lf 12416458901) (lf 581699) (lf 1153045214564843680) (lf 3539285)) (node (lf 999903581619609742) (lf 15906513101) (lf 7449927727) (lf 86871082516496))) (node (node (node (lf 10000375941) (lf 13087719478) (lf 10000375941) (lf 10000375941)) (lf 15906218149) (lf 8120967253) (lf 9335178535360133824700)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 69825364451415) (lf 3162411)) (node (lf 87421711769747) (lf 13758931077) (lf 1099008066618687652) (lf 3473761)) (node (lf 123705863954589) (lf 14027448519) (lf 1007715) (lf 100066027552796))) (node (node (node (lf 11208302727) (lf 15435874371) (lf 11208302727) (lf 11208302727)) (lf 16040452239) (lf 53332555817045) (lf 1148555359906676926)) (node (lf 945853788618653843) (lf 1564735) (lf 140202699612375) (lf 3424567)) (node (lf 10478164982626875818004) (lf 8486466157489704943750) (lf 1071984270166769830) (lf 3441009)) (node (lf 1859747) (lf 6510223377) (lf 1126034062429536434) (lf 10603749406))) (node (node (node (lf 1187977) (lf 136353669906516) (lf 1187977) (lf 1187977)) (lf 169328347856932) (lf 105180088500219139439820828) (lf 3350935)) (node (lf 14295474325) (lf 140200551866527) (lf 6510321745) (lf 3227973)) (node (lf 8117414155484147122316) (lf 1695949) (lf 1941739) (lf 3219847)) (node (lf 56628540137479) (lf 14698586323) (lf 140754200461496) (lf 1335363)))) (node (node (node (node (lf 873787397950718084) (lf 12080144436) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 6376054855) (lf 208915598770268)) (node (node (lf 96217938927759) (lf 139653412798566) (lf 96217938927759) (lf 96217938927759)) (lf 855785096552530086) (lf 9298167940976811278492) (lf 3359007)) (node (lf 10738630792) (lf 1630403) (lf 1892579) (lf 3539287)) (node (lf 2214846493) (lf 13758931085) (lf 69826438291503) (lf 116557896908816))) (node (node (node (lf 13221666949) (lf 126456051843126) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 6241869851) (lf 1720444884832075870)) (node (lf 7674638256168252833928) (lf 16845856923) (lf 69825364353055) (lf 3309867)) (node (lf 120407060603027) (lf 56630687883271) (lf 61029808136231) (lf 3228003)) (node (lf 10805813393) (lf 14966972615) (lf 679987) (lf 117658213859356))) (node (node (node (lf 13356032135) (lf 1925315) (lf 13356032135) (lf 13356032135)) (lf 3959857203) (lf 51133398294557) (lf 141304224751841)) (node (lf 29139004465157) (lf 4228309039) (lf 122609976598687) (lf 3359035)) (node (lf 103914654638235) (lf 15638077639) (lf 860263) (lf 3359091)) (node (lf 10773132750418740527108) (lf 123709085573265) (lf 16712114357) (lf 123155906297886))) (node (node (node (lf 24740957888517) (lf 126458199326806) (lf 24740957888517) (lf 24740957888517)) (lf 101716973740181) (lf 123709890977949) (lf 3547567)) (node (lf 99516339626117) (lf 140200551768223) (lf 141302345490653) (lf 3342663)) (node (lf 52231030448159) (lf 1695939) (lf 1941613) (lf 3441021)) (node (lf 127005338427527) (lf 14698569875) (lf 8523849851) (lf 14362001443))))) (node (node (node (node (node (lf 155655) (lf 15436374118) (lf 155655) (lf 155655)) (lf 162730271342600) (lf 12544200348022960848916) (lf 17114833147)) (node (node (lf 112710479093893) (lf 139652339056726) (lf 112710479093893) (lf 112710479093893)) (lf 9002857885867424759956) (lf 139103322218709) (lf 3457297)) (node (lf 47832446984211) (lf 2621502) (lf 141302345474257) (lf 3293515)) (node (lf 86441664369572614550798350) (lf 1679437) (lf 16980484269) (lf 3383707))) (node (node (node (lf 2483134469) (lf 126455917625396) (lf 2483134469) (lf 2483134469)) (lf 7315234853) (lf 14899929298) (lf 141304224653501)) (node (node (lf 927837191354318991) (lf 17046683755) (lf 927837191354318991) (lf 927837191354318991)) (lf 12416639157) (lf 53332690034719) (lf 3227941)) (node (lf 1269787) (lf 14295867589) (lf 15906709701) (lf 3178845)) (node (lf 2214830097) (lf 1695823) (lf 1076488969238724782) (lf 136349106503696))) (node (node (node (lf 4764803079) (lf 139650191573046) (lf 4764803079) (lf 4764803079)) (lf 12819243183) (lf 14832853147) (lf 141304358887647)) (node (lf 5570224147) (lf 103915996946589) (lf 123710025195679) (lf 3391797)) (node (lf 981886983952629915) (lf 13893165191) (lf 13208364209366475784230) (lf 3457383)) (node (lf 303139) (lf 16040714383) (lf 2007219) (lf 136349911810076))) (node (node (node (lf 1188959098322862084) (lf 17046683715) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12550840499) (lf 68725987057741) (lf 3162371)) (node (lf 12147925139) (lf 8523341855) (lf 9371954918371161129118) (lf 3408193)) (node (lf 121508719730843) (lf 114362498449544) (lf 16712016103) (lf 3408249)) (node (lf 1368103) (lf 1008921229322190992) (lf 2007221) (lf 138549069316126)))) (node (node (node (node (lf 1335429) (lf 16643981347) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 1098999269653364932) (lf 17114816699)) (node (node (lf 918828892453707908) (lf 136354475212896) (lf 918828892453707908) (lf 918828892453707908)) (lf 1499191) (lf 139103322218653) (lf 3162395)) (node (lf 47832446984199) (lf 2621472) (lf 1153045214564942032) (lf 3375445)) (node (lf 855771900802187406) (lf 7315628109) (lf 1957999) (lf 3506559))) (node (node (node (lf 10000343173) (lf 138550545711156) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 6510272597) (lf 9445872513900345131196)) (node (node (lf 10035172900632860393480) (lf 139654889193596) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 8254873627) (lf 69825498701903) (lf 3424553)) (node (lf 10404224882845128286226) (lf 14295801989) (lf 1099008067021586596) (lf 3318163)) (node (lf 10625756950164884652048) (lf 7449731143) (lf 202317522370640) (lf 10469269532))) (node (node (node (lf 4764917767) (lf 14362894422) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 16846119067) (lf 1153061709118554302)) (node (lf 14161191059) (lf 851282596235411612) (lf 140202833862863) (lf 3522869)) (node (lf 51129237069845) (lf 127008023109831) (lf 1071984270166999238) (lf 3285391)) (node (lf 1351843) (lf 6510223437) (lf 1859795) (lf 10940039198))) (node (node (node (lf 9731907717) (lf 126458065109076) (lf 9731907717) (lf 9731907717)) (lf 6863008549520194945170) (lf 51132995575837) (lf 3260675)) (node (lf 117110136283283) (lf 96114251522628260181950494) (lf 53332690051153) (lf 3522881)) (node (lf 8117288054694580748428) (lf 127557309071496) (lf 909419) (lf 3506553)) (node (lf 6912663591) (lf 6107619411) (lf 141303956283577) (lf 12214255651)))) (node (node (node (node (lf 1597575) (lf 17046683683) (lf 1597575) (lf 1597575)) (lf 1925293) (lf 9003002017000365523092) (lf 208915598884972)) (node (node (lf 87420906365063) (lf 15772467302) (lf 87420906365063) (lf 87420906365063)) (lf 1396146124410372118) (lf 139103053652125) (lf 3440925)) (node (lf 12416360585) (lf 680003) (lf 1153045214430625952) (lf 3359063)) (node (lf 999903581552459918) (lf 14027432077) (lf 8523735119) (lf 98965710602256))) (node (node (node (lf 11074117765) (lf 116560447045686) (lf 11074117765) (lf 11074117765)) (lf 12684992653) (lf 189124053745748) (lf 9445872510601273245884)) (node (lf 7674638247921714299016) (lf 12819325083) (lf 69825364451359) (lf 3195179)) (node (lf 102815008792731) (lf 14295801989) (lf 1099008067021340836) (lf 3490145)) (node (lf 10805829777) (lf 14966989007) (lf 1007699) (lf 10469531676))) (node (node (node (lf 13355786375) (lf 15436636262) (lf 13355786375) (lf 13355786375)) (lf 11879694508) (lf 68725987057755) (lf 141304359002361)) (node (lf 1220629) (lf 4228341815) (lf 122610245099679) (lf 3473719)) (node (lf 10478164980977407000588) (lf 14027382981) (lf 1071983720075411622) (lf 3457393)) (node (lf 1351717) (lf 12396644407632502292496) (lf 16980582645) (lf 13087522846))) (node (node (node (lf 15944059559941) (lf 138552693194836) (lf 15944059559941) (lf 15944059559941)) (lf 169328347856916) (lf 105181121531399715726917660) (lf 3416479)) (node (lf 12147925125) (lf 105015642808479) (lf 6510321697) (lf 3211591)) (node (lf 8117414157133615890572) (lf 1679555) (lf 1958123) (lf 3375485)) (node (lf 88859811120685952352403462) (lf 14295916691) (lf 136905574121656) (lf 1597603)))) (node (node (node (node (lf 1089541) (lf 13087703092) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 6376054807) (lf 141304224768221)) (node (node (lf 113810124972175) (lf 16643981419) (lf 113810124972175) (lf 113810124972175)) (lf 104465954169010) (lf 9298154428528259072156) (lf 3522847)) (node (lf 12349341844) (lf 1728707) (lf 15906709731) (lf 3178841)) (node (lf 53328528793629) (lf 15906611405) (lf 140203773452495) (lf 117657408552976))) (node (node (node (lf 13221798021) (lf 12214689846) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 8255135771) (lf 1720444884832075838)) (node (lf 1204243) (lf 9224227824150620029082) (lf 105784551419033653416149022) (lf 3326251)) (node (lf 102815008776339) (lf 12027664488512300269574) (lf 13208364209916567371846) (lf 3342691)) (node (lf 15100813469) (lf 16040714439) (lf 1666398938913718322) (lf 123155772080156))) (node (node (node (lf 891803995215036551) (lf 16643981379) (lf 891803995215036551) (lf 891803995215036551)) (lf 3557187603) (lf 68725718605853) (lf 141304291885304)) (node (lf 46732801187861) (lf 4228309023) (lf 140202699579551) (lf 3391803)) (node (lf 121506840682651) (lf 15637995657) (lf 8121032807) (lf 3391859)) (node (lf 12148121765) (lf 15101206733) (lf 2072821) (lf 126454441230366))) (node (node (node (lf 9887797121271134789636) (lf 14362173526) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 103916265447589) (lf 139103053766869) (lf 3383707)) (node (lf 117108525670533) (lf 860289795624386718) (lf 123710025212065) (lf 3162443)) (node (lf 17044242358287) (lf 1794255) (lf 8389501005) (lf 3473789)) (node (lf 127005875298439) (lf 8043744303020015894674) (lf 8389615707) (lf 14362632278))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925155) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 162734700544036) (lf 121510330785941) (lf 16980599003)) (node (node (lf 112711552966797) (lf 126458870415456) (lf 112711552966797) (lf 112711552966797)) (lf 9002839869819446395028) (lf 123709890928797) (lf 3490067)) (node (lf 30238650327047) (lf 21475344416) (lf 123709890896033) (lf 3342667)) (node (lf 86441664369572614550765582) (lf 6241787981) (lf 15906480301) (lf 3408255))) (node (node (node (lf 4630618117) (lf 12080472116) (lf 4630618117) (lf 4630618117)) (lf 1351139264859242508) (lf 14430126278) (lf 141304224522429)) (node (node (lf 927837191354310790) (lf 17047576702) (lf 927837191354310790) (lf 927837191354310790)) (lf 16711622839) (lf 53332690001999) (lf 3227943)) (node (lf 17044376608787) (lf 1679557) (lf 15637979301) (lf 3277149)) (node (lf 53328528777233) (lf 5436465223) (lf 1144045712696787118) (lf 138548129792016))) (node (node (node (lf 1543626759) (lf 14227767363) (lf 1543626759) (lf 1543626759)) (lf 11879702671) (lf 14967070931) (lf 141304358887615)) (node (lf 82814444134824463330082835) (lf 139100905971885) (lf 123710025162959) (lf 3424565)) (node (lf 981886983818403986) (lf 15503909063) (lf 128108608413863) (lf 3539303)) (node (lf 319523) (lf 8781650092566125265038) (lf 2056419) (lf 138548935098396))) (node (node (node (lf 9731907719) (lf 17047249022) (lf 9731907719) (lf 9731907719)) (lf 12148170899) (lf 53332555702301) (lf 3187075)) (node (lf 14295408787) (lf 34638576148511) (lf 9371954918370892693662) (lf 3440961)) (node (lf 103914654638229) (lf 1044949476048404616) (lf 2040041) (lf 3424633)) (node (lf 3691372583) (lf 1728595) (lf 16443416757) (lf 139648580960286)))) (node (node (node (node (lf 1597573) (lf 16644333688) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 990909030104334484) (lf 9372081034554964132026)) (node (node (lf 25840603766799) (lf 138553498501216) (lf 25840603766799) (lf 25840603766799)) (lf 34638307581975) (lf 139103053717709) (lf 3293467)) (node (lf 10256777031044682629126) (lf 1597507) (lf 1013431976714698912) (lf 3391829)) (node (lf 999887088878043278) (lf 14027432133) (lf 8523735143) (lf 3539327))) (node (node (node (lf 11074084997) (lf 139650057355316) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 8120885333) (lf 9445872513900345000124)) (node (lf 114908697059465) (lf 11585104751532957909018) (lf 53332689936415) (lf 3457321)) (node (lf 10404369013426366930962) (lf 1613957) (lf 1062977070576468132) (lf 3375457)) (node (lf 10805829789) (lf 7449862223) (lf 202317522337872) (lf 10940022812))) (node (node (node (lf 4765048839) (lf 15033172035) (lf 4765048839) (lf 4765048839)) (lf 12819226767) (lf 9224371956933029675162) (lf 1153061709118423230)) (node (lf 12013756563) (lf 1135011022429913260) (lf 123710025097375) (lf 3359031)) (node (lf 51129505521685) (lf 118211393151111) (lf 1071984270166999206) (lf 3375473)) (node (lf 1368227) (lf 53331750395921) (lf 1859763) (lf 98966650126366))) (node (node (node (lf 9731907717) (lf 14227955796) (lf 9731907717) (lf 9731907717)) (lf 1482805) (lf 68725718556701) (lf 3293443)) (node (lf 10537312389) (lf 105015911309471) (lf 53332690051105) (lf 3547567)) (node (lf 8117414157133615939732) (lf 647245) (lf 876643) (lf 3539321)) (node (lf 6912532487) (lf 5839151123) (lf 141303956185273) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 17046986878) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 1098999269653250196) (lf 208915598884956)) (node (node (lf 96216999387271) (lf 136354877866086) (lf 96216999387271) (lf 96216999387271)) (lf 1396149973036613654) (lf 9298167940976811344076) (lf 3490077)) (node (lf 12416458889) (lf 811075) (lf 1859683) (lf 3424599)) (node (lf 1318945) (lf 14832738501) (lf 8523735087) (lf 100065222246416))) (node (node (node (lf 13221601413) (lf 117659958689846) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 189124053827670) (lf 2089087)) (node (lf 7674638256168252850316) (lf 16845889723) (lf 69825364418639) (lf 3244331)) (node (lf 120407194837147) (lf 1630279) (lf 1892455) (lf 3514795)) (node (lf 15100813471) (lf 16040730831) (lf 1007667) (lf 13087506460))) (node (node (node (lf 11208351879) (lf 1925187) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 53332555816989) (lf 141304359002337)) (node (lf 29139004465171) (lf 4228341791) (lf 140202699612319) (lf 3506487)) (node (lf 10478164982626875768844) (lf 15637995717) (lf 1908841) (lf 3482023)) (node (lf 3557138469) (lf 15101206735) (lf 2040053) (lf 116558836432926))) (node (node (node (lf 24740957921293) (lf 139652204838996) (lf 24740957921293) (lf 24740957921293)) (lf 1387137825643986964) (lf 123709890978005) (lf 3449251)) (node (lf 14295408773) (lf 140200551833775) (lf 6510223393) (lf 3227975)) (node (lf 1302559) (lf 1794253) (lf 1925347) (lf 3391869)) (node (lf 100617059360903) (lf 14698602707) (lf 140754200363192) (lf 14227767331)))) (node (node (node (node (lf 872488965) (lf 116560312827956) (lf 872488965) (lf 872488965)) (lf 1925307) (lf 5839052823) (lf 139105067180253)) (node (node (lf 113810124955783) (lf 16644923512) (lf 113810124955783) (lf 113810124955783)) (lf 101167352135846) (lf 9298167940976408625308) (lf 3211553)) (node (lf 12349243528) (lf 1859779) (lf 15638225093) (lf 3227993)) (node (lf 2214846481) (lf 14832738445) (lf 140203773452463) (lf 123154966773776))) (node (node (node (lf 7231862348606289805445) (lf 15772074038) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468943) (lf 104576584825608357357961242) (lf 1720444884831944766)) (node (lf 1543675923) (lf 103916399665309) (lf 105785658228184424664121374) (lf 3457325)) (node (lf 120407194820755) (lf 12027736546106338197510) (lf 13208364209916567371814) (lf 3359079)) (node (lf 123705863938193) (lf 13893165199) (lf 2056437) (lf 126454307012636))) (node (node (node (lf 1122313) (lf 16644595832) (lf 1122313) (lf 1122313)) (lf 3959873587) (lf 53332555767885) (lf 141304291885280)) (node (lf 46732801122309) (lf 8523341879) (lf 140202699514015) (lf 3277119)) (node (lf 86322065875085) (lf 15638077637) (lf 991337) (lf 3539315)) (node (lf 11611185285) (lf 14027432081) (lf 16980549845) (lf 10604077086))) (node (node (node (lf 86321394720901) (lf 15772336214) (lf 86321394720901) (lf 86321394720901)) (lf 101716973625493) (lf 121510733455517) (lf 3178761)) (node (lf 117110136348821) (lf 1144019321196298414) (lf 141302345490641) (lf 3195211)) (node (lf 52228882915351) (lf 1794243) (lf 8389500973) (lf 3506557)) (node (lf 819750800901554310) (lf 1744981) (lf 8389615675) (lf 15033172003))))) (node (node (node (node (node (lf 1106053) (lf 1335403) (lf 1106053) (lf 1106053)) (lf 162734700544008) (lf 117112149942421) (lf 16980598971)) (node (node (lf 918828891648401540) (lf 15033262176) (lf 918828891648401540) (lf 918828891648401540)) (lf 9002857884217955877012) (lf 139103322218701) (lf 3178773)) (node (lf 47830836371463) (lf 21475344416) (lf 141302345474209) (lf 3178833)) (node (lf 105014166282395) (lf 7315529805) (lf 139104127393965) (lf 3441023))) (node (node (node (lf 2483200005) (lf 15772057652) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 14899929286) (lf 139104127525053)) (node (node (lf 1187857) (lf 138555109113976) (lf 1187857) (lf 1187857)) (lf 16711622837) (lf 69825498701911) (lf 3375401)) (node (lf 32437673631771) (lf 13758931077) (lf 15906414757) (lf 3211615)) (node (lf 6509830173) (lf 6376005711) (lf 1657385143260479568) (lf 139647641436176))) (node (node (node (lf 4764852231) (lf 14228676692) (lf 4764852231) (lf 4764852231)) (lf 12819226791) (lf 14967070875) (lf 140204578824383)) (node (lf 10403094675) (lf 139100905971869) (lf 140202833862871) (lf 3473717)) (node (lf 981886983952621714) (lf 14430036103) (lf 127008828350631) (lf 3309933)) (node (lf 417827) (lf 1712209) (lf 2056403) (lf 139648446742556))) (node (node (node (lf 9731907719) (lf 117661971955796) (lf 9731907719) (lf 9731907719)) (lf 12550856883) (lf 68725987057693) (lf 3227907)) (node (lf 99516339626131) (lf 34638307647519) (lf 9371950412022486253726) (lf 3473729)) (node (lf 121506572181645) (lf 127556637982856) (lf 1925227) (lf 3449251)) (node (lf 6912598055) (lf 5839167571) (lf 2039929) (lf 12080021539)))) (node (node (node (node (lf 1204359) (lf 16912449571) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 1098999269653364884) (lf 2072701)) (node (node (lf 43433863667727) (lf 139653010145376) (lf 43433863667727) (lf 43433863667727)) (lf 1396149973036711974) (lf 121510330736797) (lf 3326235)) (node (lf 10805747849) (lf 565315) (lf 1153045214564941984) (lf 3490133)) (node (lf 999903581619609754) (lf 14832771277) (lf 7449927759) (lf 85771570872336))) (node (node (node (lf 13221568645) (lf 12214362166) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 8120967255) (lf 9445872513899808129212)) (node (lf 6493974569610265067656) (lf 12819341499) (lf 69825498701855) (lf 3522857)) (node (lf 10404369013426501148690) (lf 14295867589) (lf 1099005867595432100) (lf 3408225)) (node (lf 88521357631633) (lf 7449731087) (lf 202317388120144) (lf 98966515908636))) (node (node (node (lf 9597689991) (lf 15033983072) (lf 9597689991) (lf 9597689991)) (lf 16040583343) (lf 1810525) (lf 1153061708313116862)) (node (lf 14161240211) (lf 1135011022429847708) (lf 140202833862815) (lf 3408183)) (node (lf 51129505521677) (lf 127008023044231) (lf 1044962122311188646) (lf 3408241)) (node (lf 1466531) (lf 5436448785) (lf 1728691) (lf 100066161770526))) (node (node (node (lf 1122437) (lf 15772319828) (lf 1122437) (lf 1122437)) (lf 29140480991253) (lf 68725718491165) (lf 3326211)) (node (lf 12147990677) (lf 140200551866551) (lf 6510338081) (lf 3178821)) (node (lf 8117414157133615939724) (lf 12175328519692063703106) (lf 1007723) (lf 3187075)) (node (lf 56628540203047) (lf 14430150867) (lf 140754200461544) (lf 1597475)))) (node (node (node (node (lf 1597587) (lf 100067638165556) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 1761367) (lf 1711436586065690716)) (node (node (lf 113809185431687) (lf 138553901154406) (lf 113809185431687) (lf 113809185431687)) (lf 105015777091751) (lf 9298167940976811344028) (lf 3522845)) (node (lf 101165808386184) (lf 1614019) (lf 13060772241828601151522) (lf 3490135)) (node (lf 18144022470673) (lf 15906480325) (lf 69826438291535) (lf 9664225296))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (lf 15906218125) (lf 6376104027) (lf 69826438225983)) (node (lf 7674638256168252850312) (lf 12550824091) (lf 69825364418591) (lf 3260715)) (node (lf 102814874558611) (lf 56630687948871) (lf 56631493189671) (lf 3539297)) (node (lf 123705863954577) (lf 14027448463) (lf 811059) (lf 116558702215196))) (node (node (node (lf 13355835527) (lf 1597547) (lf 13355835527) (lf 13355835527)) (lf 3691421747) (lf 68725718605909) (lf 141304358969569)) (node (lf 46732801122323) (lf 8523341883) (lf 140202699579599) (lf 3522871)) (node (lf 88521223397525) (lf 13356277897) (lf 8121032807) (lf 3539313)) (node (lf 3557072901) (lf 14027448465) (lf 16712114389) (lf 117658348077086))) (node (node (node (lf 42333143965709) (lf 123159664394326) (lf 42333143965709) (lf 42333143965709)) (lf 169328347742228) (lf 139103322218715) (lf 3514795)) (node (lf 14295670933) (lf 140200551833759) (lf 12986944728738600452128) (lf 3293511)) (node (lf 34636831121431) (lf 1925325) (lf 2056427) (lf 3416479)) (node (lf 127005875364007) (lf 14430134419) (lf 2056315) (lf 14228414548)))) (node (node (node (node (lf 1409359877) (lf 117659824472116) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 12617996332616565440534) (lf 141304224719037)) (node (node (lf 113811198828687) (lf 16912449643) (lf 113811198828687) (lf 113811198828687)) (lf 104465954168998) (lf 1826911) (lf 3293473)) (node (lf 12349341832) (lf 1613893) (lf 15906660549) (lf 3391835)) (node (lf 53328528793617) (lf 15906480269) (lf 131407143362735) (lf 126453501706256))) (node (node (node (lf 1105927) (lf 136351656640566) (lf 1105927) (lf 1105927)) (lf 11142328850567594819598) (lf 14967087323) (lf 1720444884026638398)) (node (lf 1812111379) (lf 139100906021045) (lf 123710025195735) (lf 3457327)) (node (lf 837756402579759250) (lf 14430101703) (lf 13208337187768711561254) (lf 3408231)) (node (lf 15100813457) (lf 16040845519) (lf 2007267) (lf 10469859356))) (node (node (node (lf 1140924423) (lf 16912449603) (lf 1140924423) (lf 1140924423)) (lf 3691405331) (lf 68725987057749) (lf 141304291852512)) (node (lf 10182981046450943836164) (lf 4228243487) (lf 9371954918371161194702) (lf 3350935)) (node (lf 121506572230805) (lf 15637979273) (lf 16712016103) (lf 3252619)) (node (lf 12148056197) (lf 123709085556881) (lf 16980549813) (lf 15771877406))) (node (node (node (lf 95118293082253) (lf 136353804124246) (lf 95118293082253) (lf 95118293082253)) (lf 6936804533563976614036) (lf 139103053766813) (lf 3178765)) (node (lf 7822230220957683957892) (lf 1144019321196232862) (lf 123710025113761) (lf 3244363)) (node (lf 52228882882575) (lf 1925339) (lf 13429788191944845393964) (lf 3539325)) (node (lf 1035927981531652258) (lf 51132995624981) (lf 8523833435) (lf 15033720928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x664456c2db0609 0x219c2178868915f 0x10c421688769163 0xa22458c8b11167) (w 0xa6a13fc27f0b86 0x17e431e428984c2 0x5a245bc2e9116b 0x18f245cc22d045e)) (q (w 0x1bc00c48bb8b66 0xe6404348bd80d2 0x18cc2de862e917f 0x18ce26b84208c5f) (w 0x1b32389c7830e25 0x1ddc3ba48c18f06 0x14ca462c72f1187 0xa3a296c52d0b7e))) (q (q (w 0x944050453383ca 0x23262c6863a918f 0x4fa465c5c70c91 0x51a0abc157018e) (w 0x23360b581730562 0x233e31e85b50521 0x19d433b87870daa 0x103233ac7150e2e)) (q (w 0x103a206c4150b82 0x177431484158b8e 0x234612b82908e2b 0x180c31448d38212) (w 0x1e0246bc5dd11ab 0x18f43b988d98f06 0x236e2fc84b70c2a 0x131446ec33f084d)))) (q (q (q (w 0x2386195841091bf 0x169c30888c30e9d 0x9a4133814491c7 0x174c32988d491cb) (w 0x239e0da811e91ab 0x1d82474c7770d21 0x103a475c7810f06 0x1d9c34948ed81ee)) (q (w 0x1ddc37146938d8a 0x1bf2348c69111df 0x180c31648f18ee2 0x19ec3ac85ba91e7) (w 0x23d62eb85ee8eb3 0x17ba47bc1b50231 0x1d9c36248f98ca6 0x23ee2ab85ac8d8b))) (q (q (w 0x1b0247ec34700b5 0xbdc14f48ff9182 0x240e17b829a9203 0x153a482c7770e19) (w 0x1cd43994907868a 0x242647786c28e67 0x4be21d82ab025d 0x1092155c72f09ed)) (q (w 0x174c2f8443b868a 0x243626484229217 0x18aa487c3230815 0xd1c21349118c06) (w 0x23b248ac4db1227 0xb7431e49178bca 0x246e26389129233 0x23ca48ec7830dc1))))) (q (q (q (q (w 0x2304370491f8caa 0x248e184828f1243 0x9da492c1ad0315 0x249e18086e50d8a) (w 0x24a63d780f70f6d 0x632495c3230819 0x1884294492d835a 0x24c63c1874c925f)) (q (w 0x24d62d689338e7a 0x24de2ec85d31055 0x1a5249cc4db084d 0x3dc41546778cee) (w 0x3dc43a469590e6 0x1cac381493b905a 0x24f6105836f0d72 0x24fe2ef85d31051))) (q (q (w 0x1aea4a0c3470031 0x109235dc20b0ce2 0xd1c2f989438b82 0x1b0c3bb8762928b) (w 0x25261f7840e928f 0x18b24a5c2690535 0xc224a6c2c70bbe 0x136c211494f85a2)) (q (w 0x254e0d6811892a3 0x24a407780f11039 0x12442ee840e9253 0xd9c1c6836892ab) (w 0x25663bb86c292af 0x2176406885d0031 0x256e38787350d91 0xa0a4aec3470849)))) (q (q (q (w 0xbbc10f495f858e 0x247648e878085df 0x242418549618612 0x1c3e39a870e92c7) (w 0x10924a0c3191281 0x140431649658b9e 0x6ec0d687d892cf 0x25ae3b3876492d3)) (q (w 0x25be2f4896d8dca 0x12fc48949718612 0x6d4241850e92e7 0x25de0dd811892eb) (w 0x1cf24bcc4c9084d 0x17fc31e473d8f06 0x25f62e7829c92f7 0x82a4bfc6050899))) (q (q (w 0x133c28846b98d72 0x24c43c04981836a 0x24c6245894c8f03 0x11324c1c5c30c51) (w 0x23224c2c3f90272 0x1f4c00c4987923a 0xa743f647d38f96 0x257a4c4c1cd039e)) (q (w 0xc124afc2610bbe 0x1b143bc498b9242 0x1de63b387788d8b 0x1852362c6c50c29) (w 0x123c495498d88ce 0xdac1c7840c931f 0xfcc1c088bd0646 0x194432e499187e2)))))) (q (q (q (q (q (w 0xe0421f847b0882 0x2644208840f0646 0x39400c49918632 0x264618c899101ea) (w 0xe44c9c0370a5d 0x265e4848272932b 0x62c3dc87d7115e 0x265400c80c701c2)) (q (w 0x20d412b80d30222 0x91c12482a7103e 0x26560e682a503fa 0x9ca4ccc6e30615) (w 0x69c06d899b92c6 0x1e6a4cec3450f72 0xc2c0ca81a9016e 0x4624cfc35706a6))) (q (q (w 0x6a43cd89a180e2 0x267c29749a3832a 0x9cc36186730dc6 0x6cc45f499f84ae) (w 0x26140b8816d09ca 0x194c31086050c46 0xe0430c81391102 0x14bc29583250af2)) (q (w 0xc2c37186730eea 0x13a418c899f0802 0x4e600489a310fa 0x220c491c2dd1245) (w 0x4e44ce499f8ca6 0x20d412b800903c2 0x264443389950492 0x7f410682470482)))) (q (q (q (w 0x15241a0887d054a 0xa9c40f84e9039a 0x151c1a285f30bde 0x4e618c80590a8a) (w 0x18640e985790a55 0x19cc361877504e2 0x220422f830b0dc6 0x2ba4cac257133e)) (q (w 0x69c3cd87b900fa 0x644ca81950352 0x26444338139117a 0x207c12482470482) (w 0xa94153883503fa 0x13a418c85f30bde 0x151402c81e3039a 0x21f41a085470a92))) (q (q (w 0x69427b4139868a 0x4e62ea8138917b 0x19424cac8c10ee5 0x267626d89510b8e) (w 0xc144cfc4f30c29 0x1b343c186e10ee6 0x268e2fc82dd051e 0xb7430a8995051d)) (q (w 0xa9c40e49958bf2 0xa941538816934b 0x26a61528832934f 0x1dd24d5c2dd051d) (w 0x26be18289ad91de 0x192c12b89a310e9 0x174c0fe8873048e 0x26a44d282a50b7a))))) (q (q (q (q (w 0x78c0e685f50bde 0x1b0c3bb86a89363 0x26d607681209367 0x26de35587670dc9) (w 0x57405749b98616 0x62c08c87990f6e 0x6540d481a70faa 0x80c18582db00ba)) (q (w 0x1b3435486e3051e 0x1b04361867b0ce6 0x16224ddc25704e2 0x74c295852f072e) (w 0x92412382411376 0x269415281fd041a 0x7342ea85f31352 0x10ac437854703c6))) (q (q (w 0x26ee02c85450272 0x2bc492815d0231 0x1e643db87d500e2 0x6540d481a70342) (w 0x1b3433d86e10612 0xa3c12482470482 0xa9416e825703fa 0x17cc43a89a9134a)) (q (w 0x26c44dd85d30ca6 0x151402c81e3039a 0x4e609c842b0a92 0x62c1dc844709bd) (w 0x19e438c42418322 0x264226fc6d7083e 0x151402c81cd0682 0x7f410c82470a92)))) (q (q (q (w 0x1640e684e9054a 0x4e42eb85ef0be6 0xca429741398a8a 0x123e247840c8cf7) (w 0x8124c8c5b904e5 0xb8c18449a583a6 0x19224ddc1a11363 0x1d9c36849bd8c06)) (q (w 0x1d7c33346d18f0e 0x16224dfc0050d6a 0x2706294852f0462 0x1aaa162c2c5043d) (w 0xafc16246ab8ece 0x19cc3ba8614858b 0x271619989c09387 0x1bfa4e3c25704e1))) (q (q (w 0x11fc22649c98ebe 0x98c10f49cb826a 0x273e2c08528939b 0xa3a4e8c5b7051d) (w 0xb2410f49d384ae 0xacc17e42c18582 0x19ba4eac191031a 0x994068466f8ce2)) (q (w 0xbb4116821e8ce3 0x98414482850506 0x276613385d093af 0x87a38bc7350e2d) (w 0xb744e949db84ce 0x277e3b9861493bb 0xc124f0c9af0c29 0x279613989e39212))))))) (q (q (q (q (q (q (w 0x184a305c60b043d 0x27a618589e7935a 0x124f5c57d0c25 0x14a2333c6690cce) (w 0xe6c29446698baa 0x27be01d81e093db 0x7340fb89db0535 0x27c6130828093b7)) (q (w 0x1b5a357c6790d5d 0x27ce14786d78cf2 0x82a365c6790d95 0x76c4f849bf937e) (w 0x1ad635a820a93eb 0x87a37fc6ff06dd 0x186215ec2c3057a 0x1d543a949f7935a))) (q (q (w 0x1d5a4fcc7310ea7 0x19e637585af0cf2 0x9aa4fdc22d0505 0x160c29549fd819a) (w 0x28062da863c93ff 0x198c0024a039356 0x1d5435646638cca 0x182e2bb860a8ccb)) (q (w 0x192a356c2db0529 0x23bc3864a058c06 0x23be23087b08e1b 0x14ba503c2570525) (w 0xb744f04a098666 0xbdc3284a0b8bf2 0x283e4c589d2941b 0x284613985b50c29)))) (q (q (q (w 0x19ce33986c30eea 0x342345c76f0d15 0x9a407486c38262 0x16d4139477587e6) (w 0x1df43648a109427 0x285e2eb85f2942b 0x1b3636687830d4d 0x265a50cc491081d)) (q (w 0x6b408d4a1b81b6 0x287e0ca811a943b 0x9c2510c2db13a5 0xb8c31e49e393c6) (w 0x28961f784229447 0x289e15c82b70ba1 0x1c9e1b788f10e4d 0x282478c2b10599))) (q (q (w 0x6844c54a298492 0xa9c2ec85f29457 0x28be11682ce945b 0x129c518c5f91231) (w 0x28d62ea85ee9467 0xa5251bc8ff04e5 0x28d251cc3091242 0x13242864a3b8a8a)) (q (w 0xb42c281e0947b 0xc941b586690a5e 0x28fe13685d507b6 0x16244e089ef0a55) (w 0x7f41068a3f13df 0x1640e685f3054a 0x17541368659114a 0x4e444785470a8a))))) (q (q (q (q (w 0x28b44164a3f9476 0x17ca51fc545147e 0x290e1528a418baa 0x1bc1b54a458a8a) (w 0x14bc33481e10722 0x17544f785d5064a 0x8345168889039a 0x1640e68a4503fa)) (q (w 0x4e432985470a8a 0x151e51d8a3f0cae 0xa6a4f7c4b71445 0x163431c4a3b854a) (w 0x49c094893c947f 0x1e063c085ac948b 0x17c2523c7670f0d 0x84417f4a498bae))) (q (q (w 0x14642a74a4b841a 0x167410f4a4d8abe 0xfd425f8420949f 0x294e1fb842494a3) (w 0xa7252ac4cf0c99 0xeec2d24a5780b2 0x165c2cc893c94b3 0x16a4499853a94b7)) (q (w 0x297628c854c9267 0x1d4252fc5630be5 0x1d042d48a618ece 0x2996123820094c7) (w 0x47a531ca630a79 0x295c5324a6780a2 0x2996212829d0536 0x3cc090802d0509)))) (q (q (q (w 0x29ae2dc841e94d3 0x512536c5b10a75 0x144a537c18b0986 0x1d02538c48707b6) (w 0x1d543a14a47948e 0x29ce26485108e87 0x143a532c98914c9 0x26d253ac4bf08f2)) (q (w 0x256c20149b580de 0x47c015811a92b7 0x29e62af8a4094ef 0xa1414182af145d) (w 0x1de63bc8764945f 0xaea53dc3350a7d 0x16344354a7d8266 0x2a06029854e94ff))) (q (q (w 0x1042541c49f0321 0x17341424a8581ee 0x19bc00245bf8b7e 0x55403a8a448cdf) (w 0x109a03ac19702a2 0xabc17f4a87898e 0x236e17188da9513 0x1852177c2f505dd)) (q (w 0x85c1674a8b88da 0x2a3e2368618951b 0x2a462f181df0509 0xbd4325824b0531) (w 0x91c14e42998c06 0x18fa17ac2610512 0x1634549c307123a 0xa2417a8a88952b)))))) (q (q (q (q (q (w 0x2a5e1a483689513 0x1d924fdc9fb0509 0x131c211476594c2 0x1e2c38b841e94c3) (w 0x78c168829e8f17 0x2a6e2c685a89533 0x48254ec46d11b5 0x1bb43754a9f8a0e)) (q (w 0xa7c12481908dd7 0xbbc1444aa185e6 0xbd44eb8a889547 0x18524ebc2610506) (w 0xa641624a898bf2 0xca4208429984c2 0x14402a80ae954b 0x2aa606585d0954f))) (q (q (w 0x26223a0c7670e81 0x120c20747678516 0x17e44b089ee9313 0x1bb434d4aab85c6) (w 0x2ab62fc863a8d37 0x1bc2557c5f913dd 0x1bc6190836f1392 0x1c542e785270509)) (q (w 0x3dc24188ed081a 0x2726130890291db 0x18a4558c5c50a61 0x87c178864c9567) (w 0xf0c4634ab58c16 0xd601a88be918f 0x7fa45fc0551451 0x73c13541ff839a)))) (q (q (q (w 0x18362bb860c84d7 0xd422d0c5730b41 0x15cc2d143518632 0xfee18d83fa8b47) (w 0x8020fec1cd03f9 0x15cc2d24201839a 0x16262b885888b4b 0x27f20f0c1cb03c1)) (q (w 0xa8c4e449fd856e 0x28a62b98a589393 0x7ca2bfc5690afd 0xc3c19041f3838a) (w 0xcee188833a8643 0x145a19ec3110679 0x70c0ec45178ada 0x19ee2f0867a83b3))) (q (q (w 0x28224ffc5db13fd 0x17945424a098bc2 0x1ab608486ac94b3 0x2712542c5db1565) (w 0x15ac52d49c58bc2 0x29961458a6494b7 0x12336c66d0009 0x1a1406240058cd6)) (q (w 0x19ae358820a818b 0x82a342c6b30415 0x1af4112420b8d6e 0x8fe35f823e844b) (w 0xab2358c6d90559 0x1bec1b742ad8db6 0x1ade37e836e8d67 0xdba35ec70106dd))))) (q (q (q (q (w 0x1c141b746bf8e06 0x1b6638f843c86df 0x145a21ec7210879 0x1cec28b46db8e72) (w 0x1bee3ad85ba8a2f 0x1a622ddc75d0b75 0x1e0c35846998f06 0xab63bb82ac8d63)) (q (w 0x1bea36cc7770db1 0x1d5434146fb8eee 0x8963aa82248d07 0x31211fc755047d) (w 0x1bb434b40c58e6a 0x19ae3b7866a8d2f 0x1a12359c76f0d65 0x1dc435b46858ee2))) (q (q (w 0x1a8e3af86a28d6f 0x1bd2352c75f0d49 0x1d7c38e46ed8ebe 0x1b6e3af86da8deb) (w 0x82a002c74b0009 0x1d2c35e420b8e96 0x1a36395868c8d7b 0x1bda34fc72b0d3d)) (q (w 0x1cac38446f78e56 0x1c0639587288dfb 0x1afa336c72b0cd9 0x1b7c34746bf8e56) (w 0x1b7e42c80188d1f 0x621bcc3790031 0xc5c00c431b8636 0x1c0e3f78018862f)))) (q (q (q (w 0x62382c8570031 0xc6400c430d861a 0xc7618e80188633 0x621b9c3730031) (w 0x211c00c437d86fa 0x1c7643080188e13 0x6238fc8650031 0x20c400c47219096)) (q (w 0x1cae42980188e53 0x6239ac84f0031 0x1ed400c47399036 0x5e00b83808033) (w 0xe0239dc7f30701 0x4c1c0400d801a 0xe06404873a8027 0x27f236fc8090dbd))) (q (q (w 0x704381473b839e 0x1c1640387048e07 0xc72186c7f10619 0x72428b431d83a2) (w 0x1b6e0e486da8a2f 0x1c72384c7f70e11 0x205438f471d9022 0x1c863fd87208e3f)) (q (w 0x1caa394c7ed0e51 0x1ffc39a472b9006 0x1ce63f487388e6b 0xa7a00cc7ad0031) (w 0x15e4298474b93b6 0x104422785cb0c32 0xc2a3aac5e1081a 0x262c469475b92de)))))))) (q (q (q (q (q (q (q (w 0xb8c4b8475d85b6 0xfcc195831a8ebf 0x1774241840f081a 0x96c12c89be8edf) (w 0x9dc13981d70ee3 0x4c00b885c8eef 0x1b8a3c1c89d001a 0x11b43dac30b0ce6)) (q (w 0x42414847ef81b6 0x132c00947f385b6 0x8d4316481b8982 0x211e17488d29063) (w 0x95c2f4894704e5 0x213e177829a9097 0x26f4326824f05f5 0x163441148538c06))) (q (q (w 0xb8c16d884290af 0x218612b87f290b3 0xc5a432c96f115d 0x251e206891707e6) (w 0xb6c12b8a3711a5 0x27f64b1827093b7 0x28de121824d015d 0x26fa559c0370501)) (q (w 0x193255bc1e703da 0x12844bd4ab98c06 0xf241e5836e92f7 0x2af62e384249577) (w 0x2afe2b4856b0b51 0x2b060e281c30409 0x181426983f51395 0x9941fb80d09397)))) (q (q (q (w 0x39e07381311587 0x15fa562c3450aa5 0x1e0a3a3c6bf0e8e 0x7ac29f4ac789a2) (w 0x2b2e1a183629593 0x18ca566c39b0c59 0x12344874633867e 0x2b462c6853a959f)) (q (w 0xa4a569c6eb0615 0x4c38f4ad583d2 0x60256bc8a5001a 0x23644674ad98d36) (w 0x15bc309889e919f 0x34c2074adb8ad2 0x2b7e2b7861095bb 0x1082570c5fd0c29))) (q (q (w 0x16dc29f4ae3868a 0x2b7e2b48ade95cb 0x2b9e024804b0a7d 0x2ba645584db0fc5) (w 0x18b2575c2d1051d 0x18e2576c2870b92 0x18f2577c56f0ad6 0x2bb2578c2d70c02)) (q (w 0xd142a54aed8bbe 0x2bd62bc862895e7 0x2bde0e5803b062d 0x2be619a849f084d) (w 0x126257dc6010c75 0x1da257ec411072a 0x78c1504aff8e86 0x2c0e00b83189603))))) (q (q (q (q (w 0x1c82582c2d10c95 0x21f400b800d0026 0xbae36e82ea960f 0xc2436ec9b7040d) (w 0x2c262e28650936f 0x3ae2f280eb1549 0x1e0a578caf11279 0x18c2585c49308fe)) (q (w 0x291c31f4b0d8c0e 0x233e46088ce961f 0x2b8a588c8d90c79 0xcd42134ae387de) (w 0x26be4d78a889627 0x1d1258ac01315ed 0x119c4f04b178dae 0x12ac25086fe93c3))) (q (q (w 0x229400b8ad68943 0x21d426d87d495af 0x280e46c8a029633 0x136c3e84b1b9182) (w 0x194c4884b1d90c6 0x73c0e58280963f 0x10a42e5854e9643 0x2c9622f88409647)) (q (w 0x2c0e19f83471605 0x2c9e37088c10521 0xdaa4fcc9f909ed 0xc2a594c3dd064e) (w 0x2cb62be8b2b93ee 0xda2597c345084d 0xb744674b3180ce 0x152c12581fc919f)))) (q (q (q (w 0x1b45944b338a9e 0xda44ab83e280db 0xda401783609653 0x233c3708308966b) (w 0x12bc5494b3785ba 0x7ac51c4b3990b2 0x2ace55982829677 0x2c7a59ec24f0b45)) (q (w 0x261c1844acd959a 0xfdc18d49878bf2 0x2d061e384f6967f 0x2ba5a1c5f90c71) (w 0xb8c54940af844e 0x10241434b45895e 0x2d261da85a4968f 0xcea5a5c09b0f05))) (q (q (w 0x7bc1474b4d809a 0x7c414941ef85b2 0x2d462688420969f 0x151e2a585470a99) (w 0xdd424b4b538c6a 0xf542884497893a 0x238a5aac4cd093b 0x282471c58d0bf2)) (q (w 0x2d5e0c7818d049a 0x1e125acc37b0986 0x168c3254b5b8df6 0x242e32c890a96bb) (w 0x22a5afc6570be1 0x8a4018839d02ce 0x10420b3c0b1016e 0xd145294b618bae)))))) (q (q (q (q (q (w 0x1bc079812096c7 0x13ee27d896696cb 0x100a4b3c4830819 0x1445404b678e1e) (w 0x2da62ea8b5e9503 0x472462c8c509ed 0x25725b5c29d00a2 0x270c3c24b6d87de)) (q (w 0x1ac09049c38bf2 0x25f42124b6f81da 0x2dce1e885ae96e3 0x29025bac0690635) (w 0xd6c2124b778aca 0x1940d9811e96f3 0x2df62c6863e96f7 0xd8a5bfc3350a95))) (q (q (w 0x1bbc1904b8186a2 0x4e42a643218cc6 0x146429541398a96 0x157c28c86688ddf) (w 0x2e161f784249707 0x29325c3c3290819 0x146409c4b8983f6 0xfbc2054b8b8abe)) (q (w 0x2e3e194840a971b 0x27d25c8c4830c5d 0x71c14749f58586 0x14642e84b93838a) (w 0xcac2054b958baa 0x111c2248422972f 0x2e6e16e88629733 0x143a5cec5d7172d)))) (q (q (q (w 0xa9c40c4b9f8cb2 0x2e8e4d788629743 0x19345d14ba58cae 0xacc0cc82db174a) (w 0x112c0a4846d027e 0x1f425d1c7d1088e 0x2e6a5d2c7b3026a 0x107a5cdc50f0cae)) (q (w 0xc325d3c4b70cea 0x2e742078ba9818e 0x2e7622184490bae 0x21125d5c5650bdd) (w 0x2ebe2eb8bad8856 0x28525d6cb9d1759 0x196442f846d16ce 0xc3c1898bad109a))) (q (q (w 0x2e7442288190f66 0x2eb6371830296cf 0xc5418982570df6 0x1eca5d8c2dd0bf2) (w 0x6ec5d9c7d1153a 0x20641538b65036a 0x1964431885f1762 0x10ac4264bb58cae)) (q (w 0x21245d58bb5176f 0x20bc5cc8b9d108a 0x211421588489773 0x217a5ddcb99173a) (w 0x261409e88631766 0x2eac18686570cb2 0x2114424844b1772 0x2e645dd884d173a))))) (q (q (q (q (w 0x276a5d9c4470886 0x4f43d987d101b6 0x110c223844b130a 0x6d45b3850e93b7) (w 0x21143d98ba301b6 0x111c2218819173a 0x6ec5da850e96cf 0x217c4ed830d16ce)) (q (w 0x2ecc2ec85d31032 0x2e744228bbb109a 0x21242218447105e 0x12dc3c549db9732) (w 0xc4c1888109155e 0x2d9e0da850e8f17 0x2e7c4264b9d8cb2 0x193c1288190973f))) (q (q (w 0x2ea607a8ba89747 0x103a5d9c4311089 0xf842864bb59752 0xc125ddc1bd1773) (w 0x11245da4bbd85ba 0x68c5d24bb58886 0x111c5dc4ba5833a 0x108c4244bbf8886)) (q (w 0x155c2f44bc1885a 0x216c5e088449787 0x111c2248bc18bc2 0x155c4324bc593b6) (w 0x2f1e42887d10f66 0x1e5c5d2855712e1 0x21445e381bb177e 0x10b44248421068a)))) (q (q (q (w 0x111c2248bb5108a 0x216c41787d105b6 0x21125dfcbc513b6 0x21245da8bc7885a) (w 0x216c2248bbf121a 0x26ba5dacbc513b6 0x6540dd87b308da 0x2f1632d850e977f)) (q (w 0x21225e4c32b0619 0x21345cc8bcb885e 0x276e4ed885b176a 0x2e662cd83410a95) (w 0x254256ccad90e31 0x123c0064bb587de 0x215418681410656 0xc8c2f08410891f))) (q (q (w 0x18cc2478017179b 0x2ea41f78855176a 0x95c3ac89de891f 0x29624efc3150626) (w 0x277c40c8bcf8652 0x123c43183ef0bf2 0x2c0c212448f889e 0x1234208832b17a3)) (q (w 0x1fc4247885f0bba 0x123e5d483ef10aa 0x1034195832317a1 0x21141f78ba9091e) (w 0x213421788490862 0x276c41788550fe2 0x2ea42f0840e891f 0x22d44314bd187de))))))) (q (q (q (q (q (q (w 0x23325e9c49f098e 0x5040068bd58106 0x5025ebc855061a 0x325ecc1bb036a) (w 0x132446f850d07b6 0x13141ea850c97b7 0x5040768bd697bb 0x2f7442a830d17b6)) (q (w 0x2bce28c8af297af 0x15542ad858b10a2 0x1f440ce875f1526 0xb743cb849f0992) (w 0xf6c43180710a1a 0x33c00b8a610232 0x21545ee8bd7018e 0x108c2ed84fa97af))) (q (q (w 0x29844318bbf10be 0x33c15882b905b6 0x6d45ec81430fa2 0x2f444228bd70376) (w 0xc4c1888ba6977f 0x2b6420f4ba78212 0x211256cc3130622 0x103a5e8c42d1256)) (q (w 0x127c21688451782 0x33c16d810915b2 0x6d45ec87d1018e 0x21242f38123032a) (w 0xbc08c4bc1977e 0xaa408d4bd7881a 0x1fc4195894717b7 0x2f042f38ba9081a)))) (q (q (q (w 0x2f1c41789db091e 0x20bc4ed8bbf1092 0x341864947891e 0x256c1394bbf802e) (w 0xc4c12b895b81b6 0x10b44244bc1861e 0x2f7e544885e97bb 0x212446f8017090e)) (q (w 0x113c42a88c3085a 0x2f8e2ae85e897c3 0x218c2168a611091 0x33c5f1876317c2) (w 0x2f96037811897c3 0x2f865f0830d17b2 0x77c5f3c2a90241 0x16242e58531005a))) (q (q (w 0x51419982110822 0x17844ed830d17b2 0x2fa40678aa497d3 0x120c24084850bc2) (w 0x251c2f38be1108a 0x2062247c9db091e 0x1ecc42280f31782 0x31c0af8ba9061a)) (q (w 0x20bc4a3844f091e 0x123e1db819082bf 0x251e21688df1091 0x2cca5f0c0db04e5) (w 0x21445f4c3450a32 0x7825f5c5550ab6 0xca43aa4bed8462 0x2fc609887b297df))))) (q (q (q (q (w 0x2fce18a83111591 0xa0c0ef82650619 0x149c2094bf584fe 0x31c07d830c8a4f) (w 0x2fde28c867a81f7 0x26225f8cbf10fa1 0x13740064bf98bba 0x85c1588ab5159a)) (q (w 0x1fc40a281410422 0x180c32985d310aa 0x4242548ad8959b 0x159449785ee97f7) (w 0x2f245b0840d0b96 0x24be18685d301ea 0x36c201870d0609 0x2aca386c30f0626))) (q (q (w 0x1c3440c8ab3854e 0x69c158886305ba 0x1ecc0a28acd08c2 0xb1c5594acd8ba6) (w 0xf4427b4ab38ba6 0x12bc18486e90e66 0x6e40d687970fa2 0xb74076806f0232)) (q (w 0x2ff603581189793 0x6a43cb8bff81da 0x2f265668bc9032a 0x2eaa600c56310a1) (w 0x30163298c038ba6 0x1d625e4cbc910c6 0x301e18a83130bee 0x3b40b980290231)))) (q (q (q (w 0x15541a285509813 0x1d4c4ee85af03c6 0x1b9c42885791182 0x162c2c686310dc2) (w 0xf4459c82b90612 0x6b43cb87d1028e 0x174c4ed8c090372 0x194c43182dd061a)) (q (w 0x2124417815f10b6 0x1f43cb4b398856 0x302e0ca81a902e6 0x301c43186e11779) (w 0x302c59c862d0c06 0x216c07682570ba6 0x2ce6186882f02be 0x5645dec0ed17c9))) (q (q (w 0x113c55988191672 0x21141868acd1792 0x276c0af885b125e 0xe44006492f905e) (w 0x32559c513099a 0x122c5ce84cd14e2 0xac40a381450362 0x143a566c65910aa)) (q (w 0x181c0a381b11566 0x2154245862f0c5a 0x2ace56686590ba6 0x3459cc1b516a9) (w 0x50415c862d090e 0x19645668ab3028a 0x276c42a892f109a 0xc340af885b0ba6)))))) (q (q (q (q (q (w 0x3e41538bf4925f 0x1cec15b8145058e 0x216c2e989db125e 0x144215bc30d02be) (w 0xcfc212492f87b2 0x33c42a80171567 0x174c2c08630959b 0x1c345d0811a973b)) (q (w 0x218c27182dd0312 0x21143d98b1f034e 0x1234249839b109a 0x108c5ce844f090e) (w 0xdc406780c70ba6 0x2edc4224acd959a 0x18b42078659163f 0x2c7a5d0c5d3173b))) (q (q (w 0x2c7e5d08487091a 0xa0a5d0c1b31341 0x2a944224bb7854e 0x2fc25e4c5d30856) (w 0x2f225f2c1a1034e 0x24ba5f8c0cf018e 0x68c3e88797099a 0x5425fac1950332)) (q (w 0x95c06d82730d26 0x21145fa8bb71032 0x196424584830f66 0x48c2278bf1109a) (w 0x2e742e980c7019a 0x5c2e980c7019e 0x21545668849163e 0x9ca349c0cf018e)))) (q (q (q (w 0x36c3ac8acd8d82 0x2c7e18a831304ae 0x2e7658f8bb71031 0x174c5ce89891089) (w 0x4c45d387d0973b 0x3340678b9d0f66 0x18ba5cec2dd018e 0x131400b84870b02)) (q (w 0x19645ce88490846 0x18f25cec0cf10aa 0x2124211849f12c2 0x21345f28bc905ba) (w 0x218c06780c7173a 0x21142468948973b 0x17dc3018b9c9793 0xd7c2fa46938d26))) (q (q (w 0x211420784110c4a 0x4740da884d0856 0x33c06385d30236 0x2e762b185ee8beb) (w 0x2f9449181eb10a2 0x2624207884d0c4a 0x95c06780c70ba6 0x100a4c4c2a71032)) (q (w 0x1b24314870f089e 0x213413985f70cb2 0x211421580db163e 0x174c18783131312) (w 0x2626153881904ae 0x256e187831312b5 0x211447a851d0821 0x1744314844f12b6))))) (q (q (q (q (w 0x262443186530c06 0x20641658257046a 0x4c43d985f5054e 0x33406780c70ba6) (w 0x12a45cf40cd8562 0x1b5438b841f093e 0x58c40c82570fe6 0x50c08482c702b2)) (q (w 0xc4c18880cd0fa2 0x194c27140cd8562 0x4641ad85ef0cb2 0x31c2e9813102b2) (w 0x33c21184250772 0xa9c386881882b3 0x46c16e8be508c2 0x24340c48b1d109a))) (q (q (w 0x31c3d9814302ea 0x2f240a1c0cf0846 0x10941dc801702b2 0x215406688490846) (w 0xac406780c70ba6 0x276c41782b70d26 0x1042066c15f10b6 0x103a0acc40f072a)) (q (w 0x1bc08e416395fa 0xccc4f6840c856f 0x175c42a85ed138a 0x19340c48118872b) (w 0x17e4431806f072a 0x2edc40c82b713be 0x5140a082b10566 0x173c2e580cf0636)))) (q (q (q (w 0x119c5d481630b8e 0x213442f87f10f66 0xb6c5fd42b78bae 0x4640ca81ad0fa2) (w 0xc3407d812300de 0x238441783ef1092 0x3ec0af885b0bae 0x216c06682b7061a)) (q (w 0x213441789db02be 0x147616d8ad8872b 0x2fec43186331091 0x48c5f282db135e) (w 0x33c2eb840f089e 0x4c43e88159002e 0xadc07d8395019e 0x276c41788550bae))) (q (q (w 0x33442f815f10b6 0x2c9c18240fb909a 0xe5626c88dc856f 0x17d6387877d17bd) (w 0xc34098813b0285 0x100c069811900de 0xc4c0c48b1d0bea 0x5d442f845f061e)) (q (w 0x36c40c413b9092 0x4740d682a70f66 0x2fca0a1c0d30232 0x1c2c39e81898ab2) (w 0x1bc42881430806 0x109c1fb831b068a 0xc4c3f8813b0846 0x212442f845f061e))))))))) (q (q (q (q (q (q (q (q (w 0x4640ca88ac8277 0x24037814101da 0x7ac51045f58fa2 0x2142349c2a71032) (w 0xc34067843b0312 0x1cf438886eb0bea 0x172c59941898e16 0x214421d83450ac6)) (q (w 0xc1437088c10d26 0x46408e819505b6 0x262c51045f5905e 0x28b40f5881905b6) (w 0x109421d835b10a2 0x1bc18680cf17ca 0x62420180d30bea 0xc4c424813b0fa2))) (q (q (w 0x216c4ed882f061e 0x2114426845f02be 0x10ac066885f01f6 0x3ee42680fb108a) (w 0x4ee15c82b30c99 0x6261538bb11031 0x217c5d88a2d1031 0x195c51a45f58aaa)) (q (w 0x17d62aa85f510c6 0xb6c08484df11a5 0x133c26387d11092 0x1b5624f83130622) (w 0x218c2fc8b5b1461 0xc54189849f0daa 0x17545d5470b84ae 0x218c388c6570e1b)))) (q (q (q (w 0x217c5b481898312 0x57c42d80cd01f6 0x291c29d4717905e 0xc442c688c90efb) (w 0x1bac18148ad862a 0x22b453c885091bb 0x1c5c43185f905ba 0x217c07d81890bea)) (q (w 0x20bc0af885b019a 0x16343be8a3e819b 0x3ee2fc83150622 0x57e17484b715b1) (w 0x6261e3844f0a19 0x77c2fac32d0a5d 0x262632b85ee8e2f 0x109a4c5c069023d))) (q (q (w 0x68418449c5869a 0xb745be49db85b6 0x27b62ac88ac93bf 0x1a4c515c2db1455) (w 0x213422f8995163a 0x17cc40c82570e16 0x2b662ea81eb145a 0x244c56c8b6d1089)) (q (w 0xb74587853a95b3 0xc4432988630b1a 0x174c2f78559062a 0x244c24f8ad910be) (w 0x2b662b280cd105e 0x152c0fc83bf0b49 0xfd40094afd8a9e 0x255c21284270766))))) (q (q (q (q (w 0x109258ec05106d2 0x109a58fc34f0b96 0x2bf61a78a8715fa 0x2c7c58ecb1d0a9d) (w 0x159456c8851069e 0x2e7256cc0cd10aa 0x4c2cd86490b7a 0x5140d8850f0912)) (q (w 0x195c09d800f10aa 0x19340c3850e963f 0x195c58f844b0886 0x19342ce82fa963f) (w 0x2c7c0a3844b0c92 0x195c066800f0276 0x4240ca851c8277 0xb6c0ce81808a3b))) (q (q (w 0x147428983df0f2e 0x42420f87190d36 0x206c3e881410912 0xc4424f8447099e) (w 0x3c091831310aa 0x334417813b0cae 0x17ba09dcad91092 0x16140f0469b975e)) (q (w 0xcbc29487198a5e 0x174422483fb0026 0x166c3208a2d0e76 0x3c42a85191716) (w 0x213456c80cd000e 0x21245d785630276 0x17bc09d884d15b2 0x4ec4268563175e)))) (q (q (q (w 0xd9a09dcad91092 0x21141a480690652 0x28b258fc5630856 0x2ec440c8b9f8ac6) (w 0x2c7c426865910be 0x158c51a4b1f90c6 0x20bc09d8b1f1753 0x4ee56c8849019a)) (q (w 0x2c7e12b82dd0521 0x2ede1e3849f0a15 0x1c544b385230bdd 0x3c5ec81908e2b) (w 0xae41598b5c9793 0xecc0a384e7042e 0x3c2878513088e 0x48c24f851c96bb))) (q (q (w 0x12dc07d451d8fa2 0x192459e864c81f7 0x2f7c0af886297bf 0xf6c1ea80130896) (w 0x2d740ca851d0a16 0x424426812310aa 0x218a0afc8490fa2 0xf54288881b0f16)) (q (w 0x12240ad885f0026 0x57c22181410916 0x1f44426800f10aa 0x1e2c42f415b9092) (w 0x56c32b865910c6 0x56e42688490fa2 0x217c2fc82dd13d9 0x57e32b865910c6)))))) (q (q (q (q (q (w 0x14763a286d71355 0x16344f685430b6a 0xb740f583150622 0x4ec5aec8510f17) (w 0x2d545ef4be5905e 0x17bc2de8a55030e 0x2f9443184cf0aca 0x334426815b02be)) (q (w 0x4ec428882f15b2 0x57e2b2869a82b7 0x21220c3c5d30bdd 0x57e0ad8ad902be) (w 0x9ca34dc4a713bd 0x291c5f949df84ae 0x1d5234dc5590d36 0x9c413981d301a6))) (q (q (w 0xca412b86cb1186 0x2fcc40c87450e7e 0x217c2b28559145a 0x211434d88630ca6) (w 0x34c139469b8856 0x206419482570eaa 0x291e42f8565145a 0x21440ad869b02bd)) (q (w 0x20bc56c88490276 0x173c31282828277 0x2a920adca59081a 0x1774567415f8bc2) (w 0x10ec428469b87de 0x181c2258144954b 0x17740788a188897 0x2eca567c3ef1433)))) (q (q (q (w 0x4ec42d80cd16da 0x2b6609d885b1796 0x5141658449122d 0x18b431482b1046a) (w 0x112e2ee84830896 0xca45f2c34906cd 0x212c2aa855710a2 0x46406980f71032)) (q (w 0x2e9c3e881b500d2 0x112c32a886305ba 0x4ec42d80cd001e 0x2f1c56c884d105e) (w 0x216a225c13b10b6 0x4625f8c13b085a 0x21140788bf580d2 0x112c06681bb17e2))) (q (q (w 0x502225cad9109a 0x14ea5f8c4470992 0x257257fc5e915fe 0xae42c086310b82) (w 0x51c009848b0562 0x111c26484c517e2 0x2124489800f10aa 0x2b6442680cd0896)) (q (w 0x1e5c5d2830a8573 0x110c223850d07c2 0x22bc49087f28897 0x6d40dd87d10f66) (w 0x9cc069815e974b 0x2e9422586e312b2 0x211448b881904ae 0x110c224885b085a))))) (q (q (q (q (w 0x244a225c9731092 0x3bc40c4ba58992 0x464213870b17e2 0x2fc6034800f068e) (w 0x206408c80f7178d 0x4a385c0690e16 0x2f2402b809d12ae 0x51442582b30aaa)) (q (w 0x3dc07888190282 0x2154069842d108a 0x2fc4424870b00d2 0x1a408c800f17b2) (w 0x3c42d885f17b2 0x2b6442682b90896 0x33641780cd0276 0xd8a09dc3db0a19))) (q (q (w 0xae61ed8141864a 0x2112225c0f7170d 0xfbc5c7470b8cf6 0x2f261f7891695b3) (w 0xd841b5805317d5 0x2fc63b085e897b3 0x2fee4288bf30e7a 0x4a561c0e31585)) (q (w 0x103a603c8df12e6 0xfbc21d4c0b87e6 0x21540098bbe981b 0x303e26289c4977f) (w 0x1a41a382b9180d 0x301e42a8bdd0573 0xca45df83d51595 0x211422584750902)))) (q (q (q (w 0x1622603c069180e 0xf42988c11846e 0x172c1f9831b03be 0xca407b848314b2) (w 0x304e2f1844b0902 0x2fee2aa856117f5 0x2f7260acc110a5a 0x305e1ea8363067e)) (q (w 0x113260ccbfb105d 0x14bc60a85c508ee 0xc3407981df007a 0x33456183f5097e) (w 0x211460b8bbf0bc6 0x20bc3f88c071826 0x304c4228bdd1832 0xdaa60ac7f1180e))) (q (q (w 0x20bc60a83db17f6 0xc345618bdc97f7 0x304c4228bfb065a 0x2f7660380cd0fe2) (w 0x2f1c5fdc3f302bd 0x38c56188491827 0x301c5ee806f061a 0x13342864ac3819a)) (q (w 0x301e02e811897bb 0x305625f84c5177d 0x9ca60bc2dd0605 0xed43274c1992b2) (w 0x74c5f74c1b8766 0x1b2c4618c1d84e2 0x17a4069876d0ec6 0x120c42f82571096))))))) (q (q (q (q (q (q (w 0x30861a08360983f 0x15542ab88510652 0x120423a8bbf183e 0x6ec5e087b2983f) (w 0x308e4ad87b29783 0x2efa612c44f0912 0x1ecc23c8947928e 0x2114612844f12b6)) (q (w 0x2efa60fc257183e 0x11e45df4c2587aa 0x113c4ad87b307aa 0x11d4612495b871e) (w 0x307c1c7895b108a 0x1574432495b84ae 0x6ec0da87b30fa2 0x20644ad83d50a1a))) (q (q (w 0x42426f8846983f 0x1f44431884909bf 0x127c26684cb098a 0x20641898311183e) (w 0xc4c18884de908f 0xdac2aa884a89bf 0x3941868c1f80d2 0xf6c19180d301ea)) (q (w 0x256c2618bbf17a2 0x20bc56188471032 0x137c36a8862984f 0x2b0c40c8c270fa2) (w 0x22da26fc49f105e 0xc5418985f916b6 0x1b5434d885e8dab 0x12fc3e88863177e)))) (q (q (q (w 0x137c42484c9098e 0x211c40c8257093e 0x18a226fc82f1586 0xe341c8840b0b8e) (w 0x34c56646d58bba 0x16f42fb840f0eb2 0xc5418983f1089a 0xc6c1ed8c1e916f)) (q (w 0x10341f980d301ea 0x2efc2f0832f121e 0x211c26f87f1116e 0x2b0c40c825712b6) (w 0x108a26fc0cd105e 0x10b4424884787ea 0x21144a384df108a 0x10b44248c1509be))) (q (q (w 0xd8a45bc4df108a 0x1004425490f80de 0xaa408f49479782 0x137c42285e7128e) (w 0x251e4178ac31032 0x251c2aa832517b1 0x22dc1ed842d1092 0x2fca45bc4df108a)) (q (w 0x10ec3b088510e7a 0xc345f583f70bd2 0x20bc45b806900de 0x137c422842d1092) (w 0x22de2b28a2c89bf 0x251e15385d90be1 0x19644318bb110bd 0x286c180495b8cae))))) (q (q (q (q (w 0x158c45688509437 0x6c428648ad8aaa 0x113c23c8c229587 0x137c51a885a959b) (w 0x28844c087d0946b 0x1d1436b8819105e 0x2d7c15381eb17e6 0x216c51a85550baa)) (q (w 0x1e2c431882f09be 0x216c51a8c01105e 0x17e44f64a3589be 0x2e7c42849ed90be) (w 0x218c40c82dd13da 0x28d432b865912b6 0x27b626f885b105e 0x2e5c20780e50619))) (q (q (w 0x28b251ac47507e2 0x2e6c40c85f9115a 0x195c284895b10c6 0x20bc2b285ef0a06) (w 0x22b64f684df10b6 0x206442282571599 0x17042ec85d7089a 0x20bc61288ad0b7a)) (q (w 0x27b426f885b019a 0x256e32c8c02915b 0x137c42d88ad10be 0x1f441748ba689bf) (w 0x2efc26084c310c6 0x137c60a83b31092 0x27b41ed89ed105e 0x22b615385f089bf)))) (q (q (q (w 0x1e2427a87530b55 0x2e0c31f8a930af2 0x21145c583290b16 0x129c3c588510856) (w 0x20bc26f884d05ba 0x10ac0e9870a8b57 0xc0c371895904e2 0x2134516881904ae)) (q (w 0x158c28c882f09be 0x27041cd840c8e17 0x63c19481111706 0x1f44321842b108a) (w 0xb4416d85191716 0x21542b185f30e16 0x21345d7882f019a 0x16ac431865309be))) (q (q (w 0x74c523470b8e1a 0x1abc36588c3040a 0x156429f87450e7e 0xc44215884503d6) (w 0x20bc26f884d062a 0x1c342d588630ca6 0x2a922d5c70b10a2 0xfbc5da87d10d26)) (q (w 0xd1458e8b328e17 0x3bc08d478b8ac6 0x16ac606884893db 0x1c34329886316ba) (w 0x23043854a47905e 0x17cc06982730d82 0x175c12b856502be 0x20bc2d5884907de)))))) (q (q (q (q (q (w 0x1c3426f8a470cba 0x291e28c878a8e17 0x9cc3e8805d0285 0x1abc3658693040e) (w 0x15645f987450dae 0x2154523885103d6 0x20bc12b85ab1092 0x1594520870b108a)) (q (w 0x50c45b88188287 0x175c07889488287 0x1a4e29f88508b57 0xc12385c1d30a59) (w 0xecc1b14aa5834e 0xde2566c42700d2 0xfbc0af4b1d80d2 0x2134217884916b7))) (q (q (w 0x2d760a1885b09be 0xd1c425855506cd 0x102440c830d00d2 0x34c07b80f501ca) (w 0x21342178849105e 0x10260a1885b09be 0x109406883470619 0x10245ae40cd819a)) (q (w 0x216c26f884d1766 0x10c442644098286 0xcac2e180cc905f 0xfbc204840d081e) (w 0x3944ae830c819b 0xfbc066840981ea 0x137c4268431108a 0x21345e5814310b6)))) (q (q (q (w 0x3360a1885b09be 0x2efc5298b1d06cd 0x50e42a87f11606 0x137e21d811314c9) (w 0x1cbc26f8b4106d5 0x11840cd8403120a 0x38407287b3108a 0x1f4413480d101a6)) (q (w 0x3054269830d109a 0x108c4ae849f088e 0xc3c189814307ea 0x29940664143819a) (w 0x80416882a08627 0x7840d4820d12e2 0xfdc2ab83130546 0x14b4186885104d2))) (q (q (w 0xd1c1a28797109a 0xd9c1ee83db0722 0x334521885b06d6 0x78c10341438286) (w 0x1cbe0ce875e8627 0x243453087d110c6 0x21142ad8431109a 0x137c21d815f10a2)) (q (w 0x1e5c186826907ee 0x216c0a1807100d2 0x211a0a1c0cd1486 0xf6c26fcbbf182a) (w 0x13442c68862963b 0x17a43b0873d0a76 0x108c18a83110ab6 0x6a43ad4b5d87ea))))) (q (q (q (q (w 0x2d745df806d0f2e 0x21341a288510ab6 0xdac1b383b1163a 0x290c42d814300de) (w 0x2fb4294406d819a 0x50e2e085cb0a5e 0x1bc0348c130619 0x334152885b0226)) (q (w 0x1d6a58ec06d1092 0x120c4268b5d834e 0x185c428885f0ab6 0x14b429785790a32) (w 0x9cc13b85b503a6 0x1db43b186cb1186 0x1ecc5f1844f0bc2 0x1044078840b01a6))) (q (q (w 0x216c21688450bc2 0x3341518819054a 0xdaa30bc06d1092 0x10bc4268b9787aa) (w 0x10341cd8bbf1737 0xfc40a1852901ea 0x21142f086170b96 0xa9442d8b1d085a)) (q (w 0x1b442480cd0546 0x21340368bca8c2f 0x2e9e07a8142963b 0x17845c7840d0896) (w 0x1a45fd8378975f 0xdac5df806f021e 0x2ebc28284750902 0x3941bc410f8fe2)))) (q (q (q (w 0x2e6c03780690236 0x211408786170fe2 0x2c740368849085a 0x1fc60728bfa8a0b) (w 0x2efc07a848117a1 0x1fc44c58a35061a 0x21142f0810f0a0a 0x1b44248b1d085a)) (q (w 0x290442d406d8c2e 0x1594036c61700da 0x14161688302821f 0x1cf429f81e3053e) (w 0x17a43b687610dd6 0x214406683150622 0x216c03685610aaa 0x23645e9410f821e))) (q (q (w 0x10c42f4884d0ec2 0x218c17187d08c2f 0x2134530890d146b 0x2114520c4310c2e) (w 0x176c2f0842310be 0x108a58ec5550b82 0x28d2520c5551482 0x213430b84c70992)) (q (w 0x151434946178862 0x155418a831103c6 0x1a4e28282a08a8b 0x1cf430b84270a8a) (w 0x17a43b687610dd6 0x29042e780cd0aaa 0x195426389bc8a8b 0x162c2c688630c2f)))))))) (q (q (q (q (q (q (q (w 0x1cf42b088510a76 0xc5418885e90ec2 0x216c2a2885f0aaa 0x216c41780cd054a) (w 0x10422a2c0cd054a 0x151442283ef0812 0xa9442d806d163a 0x1942204c0cd021e)) (q (w 0x4642e38195129e 0xd4407a83b90822 0x173c3494545861a 0x68c3ad482f819a) (w 0x59c3d98797146b 0x1044205811101e2 0xd642a28057105e 0x78c3b686eb06b6))) (q (q (w 0x1cf429d858b0a7e 0xa9442d85e90ec2 0x21441888555019a 0x69c4264545862a) (w 0x1ecc5df875b08ea 0x104420580f1071e 0x16c1b183b7105e 0x17a43b686eb00d2)) (q (w 0x6544a782a08f2f 0x3d420881190b9e 0x15143cb830d00de 0x14ec0f1858d10c6) (w 0x1d84375873d0a7e 0x1fc442885e90eda 0x155418a83110ac2 0xa9442d840900da)))) (q (q (q (w 0x2f1c2f080cd021e 0xa9442d84091092 0x1d6a036c0cd021e 0x194c2f8410f8332) (w 0xd1454344098ba6 0x1e5e2e7829a8a8b 0x1ece24185dd0815 0x20be07b85e50509)) (q (w 0x253e01780390239 0x2906028805316e1 0x65458ec55d0eb5 0x237c19284de96e3) (w 0xca442244df80da 0x137c424842d1737 0x10c45cd44df80da 0x137e03684df109a))) (q (q (w 0xd5652983551485 0xd5418685651289 0x216c152806d129e 0x2e6a186c0cd09be) (w 0x1b418688490856 0x175442d4355909a 0x3ec3e8494589be 0xd7c431885111ce)) (q (w 0x17cc5af8a5f0aaa 0x242c42f806d128a 0xa941aa830d1092 0x1b606684df10b6) (w 0x290a07dc2a5142d 0xc44568430d8aca 0x8bc0f04355862a 0x3400b870889bf))))) (q (q (q (q (w 0x1c223e8c86f0026 0x2cfa428c0e301e6 0x217e2138423069e 0x218e07080ed0e11) (w 0xa4c16980bd137d 0x17ca4a2c28f03de 0x10dc1b749bf8ba6 0xec0f04b3f8716)) (q (w 0x6a40d087909737 0x87c1608b0c975f 0x35c06e866e961b 0xace15981449763) (w 0x2ece1ea83db0025 0x8d45dfc2af043d 0x9aa5e0c62d0c52 0x2cfa135c0c904f2))) (q (q (w 0x9cc30980270cde 0x9ca13cc2710c2a 0x178456c47718ee2 0x2d461fa8b5095b3) (w 0x26325e3c2b30319 0x42c56a498d8bf2 0x2f2e35c866d15ab 0x2f4612883c30b45)) (q (w 0x2f4e10682170599 0x2b021d2c3a50679 0x9c2366c9ab0d9a 0x80a5ecc1c3038e) (w 0x6540e181c51372 0x258c5ec4beb8236 0x34c5f549638fce 0x26cc5ec4beb80ba)))) (q (q (q (w 0x71415387e70406 0x1745f58bed8386 0x654153896297d7 0x34c5f58119023a) (w 0x2fae370830292c7 0x20025f9c6af1581 0xb4451d4c018b1a 0x304e2c6853c9807)) (q (w 0x1db260ac19912e1 0x2fce2aa85e917e6 0x307e33287690bd1 0x2fce1868bf31015) (w 0x1c0a611c42d0fe9 0xc12612c0e301e6 0x7dc52e4c278332 0xbd615182f494bb))) (q (q (w 0xa743818b630401 0x984151806f00d2 0x10c43fe4c2985ea 0x309407b82b90fea) (w 0x202c40282a3023a 0x32614cc29061a 0x2dac381806f172e 0x11d42408a5907e6)) (q (w 0xa8c07b8b870652 0x10bc21687fd0fea 0x9844028c290ff2 0x2dae5f9830d1016) (w 0x17c25cbc00d0e05 0xae25f9c80b0cb2 0xfdc5cb4c29900a 0x20145438a610776)))))) (q (q (q (q (q (w 0x93c5e0848708ee 0x131c30189bd1572 0x2e5e40281c10caa 0x2002615c55d1581) (w 0x17a42aa855b17d2 0x204c4d588c10ec2 0x714153880b172e 0x177c5b587eb038e)) (q (w 0x23045f84b979852 0xa0c11889cc97d3 0x93c162891104fe 0x195426389bd1572) (w 0x7062ef88050382 0x26ac36986651855 0x7140e089119026 0x30945b587eb038e))) (q (q (w 0x2e5c5f98b971852 0x71460941c18bbe 0x308a4e6c5550392 0x7043fc85df11da) (w 0x2442476c90b1016 0x202c47689118caa 0x1fac0e381c51216 0x71448848ed96d6)) (q (w 0x133c4ba4911838e 0x10b440987c90fea 0x1a9c46089ab0d5a 0x244461581c7038a) (w 0x1fe447682a71016 0x7065b587eb0382 0x17c2476c1db13fd 0x204a488c2a70bbe)))) (q (q (q (w 0x30343fa49759356 0x2e5e21784310ff2 0x1fe43fa80f716b5 0x1ff45f9c42f0862) (w 0x2446488880b0382 0x2002609c5550be5 0x304a5cbcb970ab6 0x177c5cb880b054e)) (q (w 0x204a5cbc1c10ffa 0x71c0e286530d9a 0x1b345f9880a8d9b 0x7043fe8b6b0fd6) (w 0x14f20e0cb971222 0x1b4431d46cd961e 0x7142fc89ab05ba 0x203c5b587eb038e))) (q (q (w 0x291c40041c18382 0x2b04353873d0a7a 0x2dac0e48805038a 0x1bbe2bc86ee8da3) (w 0x203e15385d91825 0x26743e446d18da2 0x23045c982d105b6 0x1b442c58ac10d4e)) (q (w 0x1b464078b6b0fd6 0x7042f9855f1801 0xa9c2ec86d11026 0x1b4639e853c8383) (w 0x25d2407c49f147d 0x1fac0e381c516be 0x204a488c5d916d6 0x157c40089cd16be))))) (q (q (q (q (w 0x244436987430be6 0x285a488c2a70bb2 0x1fd24bac565054e 0x7043fc89750856) (w 0x202a0e0c9110ffa 0x30aa488c1c117c6 0x202c488876d0d5e 0xfcc07541c18382)) (q (w 0x1f9c4ac8bd881d7 0x69c3d549118382 0x46432b80f10ffa 0x15540ca805d0bde) (w 0x175c560830b17da 0x1f9c4ee88130552 0x1aa437187f50382 0x71448886cf0fd6))) (q (q (w 0xa94615880a8f57 0x1eae48886a90f56 0x25d6294839106d5 0x24444cec76317c5) (w 0x2c3e1c88528939b 0x1eac5b5c565142d 0x1eae3fa89cd1016 0x10ac3fe865714a9)) (q (w 0xb4436087590bee 0x274c5ec87c91026 0x71c0e28a2113ba 0xf9c0e087e70392) (w 0x10b43d541c98f56 0x7260e4880b0f57 0x7260e489110d9d 0x1fac3d5830d1015)))) (q (q (q (w 0x1b2c13841c98392 0x71c4b182748f57 0x9d60e087e70386 0x144a3e4c2a51215) (w 0x99c53e47eb8766 0xd9c19687028feb 0xd145238b8914a6 0x15542ac805d1002)) (q (w 0x20140e28ac10406 0x19940e487f90386 0x143a0e2c2750d8e 0x1bc1b341c9898e) (w 0x1c0e3d5876c84eb 0x10823d5c3ef17f1 0x18342e847f9898e 0x1836513873b026a))) (q (q (w 0x1ff60e2855d1015 0x71440587030bd1 0x70c0e087e7038e 0xc5436d41c18ffa) (w 0x71618a85168387 0x25220e3c39f1821 0x3dc42843158bae 0x1b6e2f189f48a2f)) (q (w 0x1b52381c5e1171d 0x158c4df46d5871e 0x1ff62b48b3e8fcf 0x1d1a400c1990eb9) (w 0x69c4f047478ad2 0x202e0d08b44900b 0x1386270837b09c9 0x18bc57685c70a4d))))))) (q (q (q (q (q (q (w 0x5c58a44e58c5a 0x3f420a894c8a4f 0xc8207ec5dd0922 0x19544de43218382) (w 0x204e1f08512882b 0x3fa428c9d10a79 0x512488c00f000e 0x25260c88193035a)) (q (w 0x2536081825f0525 0x220a4b1c0e30235 0x1f924dfc4af0952 0x26fe4df87d7094e) (w 0x1ea24e6c59d0ca1 0x1e3a4f0c791034a 0x27864f0819b033e 0x27d62a98573149d))) (q (q (w 0x143a4d1c2571345 0x122c31847eb8fd6 0x29f65938302949f 0x2efa560c2dd04ae) (w 0x5ac0b6824d0466 0x432126c18f125a 0x2bb6148828f0092 0x109a58ac059084d)) (q (w 0x23ac2f44b2780a6 0x1e063c0863e91d7 0x18e2528c34514a1 0x24f259fc5ff0962) (w 0x2e260e084b1096a 0x2e4e1ef83d90019 0x29125cbc5830c51 0x70403a4a458382)))) (q (q (q (w 0x296e0e08a5a80eb 0x2ada3bbc1c10eed 0x7043314ab78382 0x160e080048cc7) (w 0x199a337c1c10cdd 0x70433646678382 0x1ae60e086b88cdb 0x1ad235dc1c10d75)) (q (w 0x70433546b58382 0x1a160e086848cd7 0x2bc2105c1c10415 0x70449e4af18382) (w 0x25160e08944927b 0x9e23b8c1c10ee1 0x7045d842798382 0x7060e08bca9763))) (q (q (w 0x2efe07080ed10b9 0x12bc50081a113c9 0x163444a4bcb85c6 0x604022818297b3) (w 0x2fce5d8812d17db 0x21e25fcc43f09c5 0x2bcc4584bf797ee 0x300621884e910d6)) (q (w 0x156c6008b5b17ed 0x74c2f4842f0aaa 0x2bce2b08af297ef 0x2f62600c58b17b2) (w 0x57c2e5867b0ac2 0x21fa5ecc42b10e2 0x162c5fb8bd91802 0x34c17184af0c7e))))) (q (q (q (q (w 0x9c40e986e512d6 0x68418286e312b2 0x2f2c17184af1402 0x2fde33686b897b3) (w 0xf2c21986f50dfd 0x2f405f81809803 0x4b43458686817f 0xf2c359412d81be)) (q (w 0x6141d7897b0ad6 0x12bc171863f0342 0x30462f384328d17 0x1a0437f83cd0121) (w 0x304420f80470cce 0x52c27b868b0e36 0x61411e83af025a 0x9c2b588bb0302))) (q (q (w 0x1a640d080bf0e26 0x18f4300863f12f6 0x2aea023c2e3095e 0xebc0c140918ad6) (w 0x13dc232814b0dfe 0x41c333866f0122 0x37c4bd863f0ad6 0x12bc0d080bf0d0e)) (q (w 0x1c6c219802705c6 0xea460040918bce 0x60c096814b09ee 0x2443318107008a) (w 0x9c2f3856b008e 0x25ec34c81a1017e 0x12bc31e86010c7e 0x1a3c5f9404585c6)))) (q (q (q (w 0x13dc1d483cb06de 0x15ac022840101b6 0x18fc4bd863d0c02 0x12bc0d08699017e) (w 0x1ba4399806d05c6 0xb8c0d083050dc2 0x6844f18bd91796 0x258417184af1402)) (q (w 0x18fa022c1a105c6 0x4c39a4047894e 0x2464448017001a 0x14f205fc66f06dd) (w 0xfdc21141078b6e 0x6062e48982825b 0x61611b823502e5 0x8f606784490289))) (q (q (w 0x11c21d7cb270231 0xb2a1e6c6b30e46 0x2842219c20d042e 0x230c4ac846d01b6) (w 0x3cc1518a90895f 0x1a0617786508c03 0x1a2e1cd83910a19 0xb6c1488921115d)) (q (w 0xcac07a840c8d1f 0x22ee07b811a8e37 0x23224b0c1eb13a5 0x2c4c2a0497b8bf2) (w 0x28462be893c9307 0x271a548c1eb040d 0x1742589c6a912b2 0x9842ba857707de)))))) (q (q (q (q (q (w 0x2e6c2944b278bca 0x15c41098b9b8a56 0xfb437d4bcb8aea 0x2f66069884a8df7) (w 0x25224a5c94b0dbd 0x46a5f9c00f00ae 0xfbc4864c0181ca 0x304e0cc875e9823)) (q (w 0x2752611c96b0bd1 0x68459b4c2580ae 0xc6259bc4a70212 0x6e408c80ed01c2) (w 0x15dc2ee86289853 0x1b5c5014c2b8ae2 0x2292501c76d0ec2 0x15dc16882dd0ca2))) (q (q (w 0xfbc3d94c2d8ae6 0x25f64be8422985f 0x30c645284db0ca1 0x15cc2bb84c70ca1) (w 0xb7461887de9867 0x15cc2bb82d105b6 0x23e62e988f89863 0x1ff2484c9090605)) (q (w 0x2a240f885971762 0x18ec48c82730c26 0x23644ac88c313a6 0xc0c37086e31182) (w 0x7c62fc82dd04ae 0xa0414280ef059d 0x30de0388368986b 0x30e612c825b156d)))) (q (q (q (w 0x26aa61dc2e30fbd 0x1db436b81eb15ca 0x1f7a572c7610e7a 0x2894486849f1446) (w 0x19bc37c4a2387de 0x1be61d5833b8676 0x9a426482ff0541 0x30f610e8219025a)) (q (w 0x30da61fc42d10dd 0x133c3284c37866a 0x15cc2bb8b049883 0x310e218886e960b) (w 0x30fa622cae50bd1 0x10b444e4c4781ee 0x3c416586309893 0x1d6a625c4830bba))) (q (q (w 0x131c5124c4d832a 0x80402c8b84989f 0x132461d88b498a3 0x164449e4c3b893e) (w 0x31564608bea98a7 0x258262bc5f90c25 0xb744bd878d0dae 0x28b42ea8bca98b3)) (q (w 0x2d8407884989797 0x29dc42f4c5b8816 0x15945e54c5d836a 0x317e48e83029797) (w 0x74c2984c6192f6 0x319601b81e098c7 0x18e2633c25904e1 0x14fa2cbc4ab0b2e))))) (q (q (w 0xb5c57d4c69956e 0x1ad40f4866695f7 0x310617b8c4098d7 0x3102615c4831855) (w 0x28fa620c5730aee 0x23ac45a4c6d8bf2 0x15c42ed853098df 0xe142d74c718aea)) (w 0x18441c285a698e7 0x1d4c3b188c30af6 0x3858ed2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(26,108313439240333),(34,69825498357791),(35,14093884489946423287870),(54,67),(58,386578382959305069783817477890380000296977),(72,1008926177124515936),(87,52292129844532700460974216),(95,262470492037476332790507159556),(98,129660319644891343849947155),(102,1491011),(115,968373436358566035),(117,14295670931),(125,136904768659639),(126,1153060607123431581),(131,13208364209916566986790),(135,66527433056285),(150,14899929235),(151,1270082716897075218),(156,9187550532977523703905),(157,1013431976714674336),(160,114362968227976),(161,1044951125181497476),(171,837758051981418645),(172,1098995421161300116),(173,636377653753746569048830156948),(175,14295908500),(177,623995532539951397781544075412),(179,66800826099900788803485832),(192,1153060608667254963),(194,8744747577974843482260),(195,140754468937960),(196,1013431972687224913),(224,421967749017640905964235237204143015870468),(225,26643054691),(226,27381252195),(227,16913375373),(228,9445881507354093740192),(236,1315079681447600132),(240,98967590576260),(247,1396172513025081391),(248,38388006922700398977802293),(249,10847144912193109417990),(254,100067236438150),(255,126456052433063),(256,126455515504774),(261,1806001728584532012),(274,1914089218280554508),(286,116010960257179),(287,15680227892700144517134),(288,628941247698974383220416831630),(294,4746633559128831132593560606687380),(309,837771247731761301),(314,127556637982853),(316,4237560836368527143661732561939059442133909510),(319,846777897163456660),(324,104465954169013),(332,5192928284428055190603983178080418),(341,15348127970173423058976),(342,15385134030717125541914),(345,981889732597473426),(347,279253416822439958),(348,128657961705607),(350,8633927506343123763357),(352,9335106447525364908189),(354,9335106447525834768546),(373,120897230824728158263427102),(375,9408893424920318804130),(378,12282405039),(390,2039991),(393,162738928943112),(394,1121517267924459668),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(400,2804215883863232135172),(413,25994783133581884581265412),(414,1468229558850871302),(424,1035945575865442438),(426,1612358492567167043),(439,15053020595190753755202),(441,923326993851793540),(444,932334193106534532),(446,986377388634980484),(448,119860593524899),(450,13909408048608015351885),(458,14430101663),(466,1468229559052197894),(471,999917325514866823),(486,2150173130585465956269840052797468),(509,981902380739747986),(516,140204713124024),(518,120960574849172),(522,1148557009174143198),(537,103915929854108),(541,15503909074),(542,130568489947322884614144026),(549,14765695157),(583,8191295734861366821023),(587,1135030266232471708),(590,1153045214564835488),(592,119688342092277903713206338),(599,1878069769794920477),(623,98967120617604),(624,1144037465621446814),(626,633901773675207343042540773524),(637,76473782561664169179316385),(642,2621631),(651,99515802632276),(654,1616862088905768998),(659,8634058124478226407589),(662,129757942939812),(665,1396149973036711983),(674,140203236532439),(675,9187550532977523703934),(703,1639378441399271468),(708,138554371571884),(715,14093884496543895789647),(720,139654017630414),(721,131407076245678),(722,139654017433774),(725,1121517267924459677),(733,1945622115810689074),(735,1022418282630906004),(762,1099005867595169925),(768,100617462104197),(773,1148555905367113890),(774,42208100637574250414168774627279741083),(779,1148557009174143191),(791,1153060608667254972),(793,140202162667727),(817,1751936540138848260),(818,3481897),(819,1787965337157812228),(820,1121526065158439108),(821,1751958533056086060),(822,1823994134176776196),(823,1842008532686258180),(824,945855437886095507),(825,1878069770264682516),(826,12655038443398636167190),(827,3514653),(828,176478864867408),(829,127558517170340),(832,631424986680973997978596769954),(833,3481873),(834,1769972931565568044),(837,1067476821644779680),(838,3318043),(839,247725469376684054),(840,2629917),(841,175934142824614),(842,1134989028035821620),(843,3547421),(844,3383583),(845,139102651064525),(847,3318049),(849,3252517),(850,3252519),(853,3449129),(854,1396163716931960863),(855,3547433),(856,15237560078127449128986),(857,14352044320389790793794),(858,1783483730447679532),(859,14499618272979467206722),(860,1819512527466643500),(861,1842030525603495980),(862,14794766178158820032578),(863,14942340130748496445506),(865,7748434239113395339411),(866,169882936098908),(869,3547445),(870,314470019275912684102266372134),(872,15237506058024618049574),(874,1153060607123661005),(875,3547447),(876,126035018123768025208995866),(877,828762948898234525),(878,176478595891208),(879,129202415255684),(885,3547457),(886,3252551),(887,1099005867930714221),(888,32039854985043497856811012),(890,3252569),(891,3318087),(892,33550864654078496276004868),(893,15385134050510213890067),(894,3318097),(895,14610298737421724516418),(896,3318111),(897,14765695186),(898,80273342496875),(900,954843394345042004),(901,129757942939685),(902,2097401),(903,3514709),(904,17114800353),(905,3383639),(906,633901773859782876769910694036),(907,1099005867595309189),(908,604186376586384917359488303236),(909,14765695109),(910,1134987379439861884),(911,1143994578694602878),(912,963850593599782998),(915,12950091770787864870978),(916,819735405523927094),(917,1035908187637710950),(919,572023680109109265),(921,3514721),(922,1008886589873487968),(924,810728206269186100),(925,100067639189659),(926,3383655),(928,3449191),(929,3481959),(931,37480722203628425615786028),(933,8634116662475946909868),(937,3481969),(938,14020484870503035732093),(940,1860053722890649650),(941,8121024544),(942,391843407708028959),(943,572023680109117471),(946,3088753),(947,12349530275),(951,9335065928322052685958),(952,6247244621162274576897000062631940),(954,959367336615452819),(955,762603103169222970812622077958),(956,3121529),(958,14130701413602044952646),(960,4685968447862150398014),(961,1117012568181407864),(965,9187532518028922773686),(971,116011228922039),(981,1139534415213011092),(985,1139534415078768836),(986,563000534513221652),(996,139104932864183),(1000,981901280825409620),(1001,711649014467035166),(1011,139104932913336),(1013,1153045214430617760),(1015,562996686222524445),(1016,1745043),(1017,1396163716932059167),(1018,75564874335441879613825181),(1020,1148541614467727558),(1022,15053034108739421585474),(1024,391843407708020765),(1026,563017030140674077),(1029,69826371133471),(1031,1720497661725851751),(1033,1153045214430232721),(1037,9408893443614701092999),(1047,959367887847833764),(1048,77380587633871627382128813),(1059,14899962071),(1061,544992733207896084),(1063,77077654905422054654574754),(1064,886458763938104537795170590758),(1065,77380661434346623051677854),(1067,1035926878865449012),(1068,139650191056927),(1070,1116972980930379896),(1071,1040453574143000708),(1072,1396163716932083743),(1073,954849442665644116),(1074,544992733207715869),(1110,140754200461493),(1111,175925551685661),(1112,123159665344633),(1113,123159664599125),(1114,1720444885033271358),(1115,2039989),(1116,6383316631413488566420),(1117,117110337872032),(1118,106389051217826614903808017),(1119,113260906021007),(1120,3383607),(1121,3416445),(1122,14056855885013754445856),(1123,131401304367238),(1124,1720444884832018494),(1125,1153061708313116883),(1126,544759509646406076895413289100),(1127,1860056471401062422),(1128,1396149973036736534),(1129,11437373172956055117855),(1130,1148557009912430812),(1131,9445881522748330311893),(1132,3383679),(1133,572025878327517215),(1134,3547198),(1135,15101255887),(1136,1098995421160833157),(1137,38388006945228844958449744),(1138,981885336094474395),(1139,123707407458440),(1140,3416349),(1141,25703686248),(1142,1139538264241643693),(1143,6715317457704702353462),(1144,1135011022027194523),(1145,9445881522748867182780),(1146,140754200363221),(1147,123705729646728),(1148,140204713124072),(1149,1657391190708641872),(1150,968365188880334983),(1151,2548021),(1152,1148519072331514015),(1153,1148519072331612319),(1154,3416405),(1155,1044962122311327910),(1156,2531390),(1157,139104932864184),(1158,123709488251039),(1159,114362498449541),(1160,954862087519248519),(1161,14899929223),(1162,140202162249863),(1163,120960574963893),(1164,1720444884831944759),(1165,140202833797255),(1166,3137857),(1167,9408979022453115945148),(1168,2629943),(1169,571987392601571360),(1170,855771350912155790),(1171,279252316371288084),(1172,81919253839900),(1173,120960574922900),(1174,999886538988011662),(1175,9445746397715132317841),(1176,9445872513899069612189),(1177,4058770142157375029318),(1178,197369720012880),(1179,136905640345652),(1180,140202162569375),(1181,1143996227424780340),(1182,262470492037476332793191841836),(1183,139104663568436),(1184,968383332164452484),(1185,16443433158),(1186,421967749342159458715783104809592705564676),(1187,17181909173),(1188,67103426624814251013980302),(1189,8670825499740041429124),(1190,1396163716931960851),(1191,13221953669),(1192,140202162667679),(1193,87421711712392),(1194,1139527817807241364),(1195,127557107761288),(1196,3416373),(1197,16980582625),(1198,14430126215),(1199,9334881264245931221140),(1200,1396172513494884405),(1201,101167217770643),(1202,14430027955),(1203,1139534415078654100),(1204,88521222914078),(1205,3449209),(1206,3088705),(1207,21542936680),(1208,66527433310240),(1209,123709756727431),(1210,9003056067342384005256),(1211,123705595429000),(1212,123709488152735),(1213,1720444885033345086),(1214,999917327125766310),(1215,9335052421375286984858),(1216,1153061707440586911),(1217,108207052178212438181470246),(1218,9224371956933029240979),(1219,572025879065509920),(1220,1148554810553598177),(1221,12349341831),(1222,1711437685778554909),(1223,117111746961556),(1224,169330361147412),(1225,9003056067341779640453),(1226,4686035995256873697318),(1227,176475173437460),(1228,3407904),(1229,29140413841428),(1230,3407993),(1231,1711436586065600545),(1232,10738630801),(1233,4686035998005652791334),(1234,162738794725414),(1235,136901613240372),(1236,1121512867863625782),(1237,1396185707164614694),(1238,3121473),(1239,572025878327312416),(1240,175930383532063),(1241,2531625),(1242,101165808459909),(1243,468408448657391624),(1244,2433056),(1245,175930384064543),(1246,1153061709319880926),(1247,1144031963700273247),(1248,76171329700799479589470404),(1249,210565000568924),(1250,122060220784775),(1251,169328482099236),(1252,140200014946463),(1253,1139531116677685405),(1254,9408965504507206680751),(1255,9335151507164628623556),(1256,1396170314471628838),(1257,1396149973036736550),(1258,76774980719648480066527374),(1259,628947293065874661473380483220),(1260,9224471039422762541239),(1261,175928370454559),(1262,1396185707164639270),(1263,169328482099220),(1264,711654512695975969),(1265,279252317310844960),(1266,279252317310812180),(1267,176480005865580),(1268,68727664902176),(1269,208915598884909),(1270,101167217770653),(1271,1720444884831887391),(1272,9002857885867559002276),(1273,1950092727203282982),(1274,631419243840446821342454792354),(1275,176480005750876),(1276,13614134027244725207072),(1277,9002839869819446468756),(1278,29140413874208),(1279,1139538264241578148),(1280,1720444882952634419),(1281,13909417040410885677094),(1282,1153061709319880894),(1283,1396146124611698710),(1284,1044959372659425413),(1285,572025878327255072),(1286,9408965508355497320607),(1287,279253417023815712),(1288,2535571103424878000936832075251758),(1289,169333045501972),(1290,1927609366165757972),(1291,136904768659640),(1292,139102516822173),(1293,3136225744847934586909),(1294,101165741351060),(1295,12349243425),(1296,1396146124611698719),(1297,115461086756339857627275386),(1298,14899929301),(1299,1099002567986733211),(1300,139654017376430),(1301,170980568129567),(1302,16712007861),(1303,623995531322313148935049543828),(1304,1720444885033271351),(1305,14093884498192760496183),(1306,66527433039889),(1307,7047444454062500708488),(1308,279253416017133590),(1309,136901949841586),(1310,8302025743298779676831),(1311,1720444884832018526),(1312,968375087236456583),(1313,16712007863),(1314,2150128559605231334346751075393563),(1315,1121524965579612342),(1316,140754200207544),(1317,139650795937950),(1318,136904701427878),(1319,76473782561670216627486877),(1320,127008694296791),(1321,14430027923),(1322,9445881521098324426911),(1323,896317493198864519),(1324,117112082825397),(1325,314470321470415540720478142508),(1326,1071984270166646959),(1327,136905574113464),(1328,140202833797330),(1329,4058770142157375029286),(1330,8486470663287348846770),(1331,101166278246535),(1332,9002839869819446362245),(1333,12617996332615759978518),(1334,13208422760010325221446),(1335,4564094339509986466144404324368526),(1336,1153060607928934560),(1337,9445746393866908729503),(1338,9445746396066401747101),(1339,12349341829),(1340,16711999672),(1341,13208765030283403345958),(1342,34088551858198),(1343,1035944471051493460),(1344,1044962122310688903),(1345,855771900802089055),(1346,9445872506202152796324),(1347,140202833797318),(1348,208915733127260),(1349,1711436586065502237),(1350,1135011021691650204),(1351,1711436585125978141),(1352,1333122671218974728),(1353,572017632124321824),(1354,572013783833624608),(1355,1044962121102721159),(1356,101167351193639),(1357,1657394489109315687),(1358,4686035992510107738141),(1359,9482639885311252005000),(1360,8191183131675536392351),(1361,77077654905422054855901346),(1362,175928370511901),(1363,6494006103054195196039),(1364,9224471039420614746259),(1365,572025877991522335),(1366,1720444885033402430),(1367,1720444885033213983),(1368,1130537662727880868),(1369,14430126287),(1370,633902377769191254640641196191),(1371,262474420603587145679784525828),(1372,1153061709319749822),(1373,15053020599039849799746),(1374,16846086342),(1375,24696938600),(1376,69822679785494),(1377,8302034753246813479069),(1378,1071983720075550886),(1379,77078171589914098054824056),(1380,13208337187768711561271),(1381,936862535100989575),(1382,968387732627292295),(1383,139102651064477),(1384,13208440771110232670278),(1385,3547168),(1386,1396163716932059143),(1387,1144034165945630846),(1388,14765711573),(1389,25503432811),(1390,1098999269653364757),(1391,208915598762076),(1392,208915598639163),(1393,127008492937429),(1394,13909417045911195402295),(1395,13208337187768711176199),(1396,9298163434072474353694),(1397,1396220891536703526),(1398,767606847874518221259964399634),(1399,210015244607582),(1400,63473212927221098099327446318045315116),(1401,15973802199),(1402,9445872513900345000045),(1403,108312969494662),(1404,14429184071),(1405,210015244632123),(1406,8560329705975069728903),(1407,4464607518978239905862),(1408,104465887019047),(1409,70730204196258027511496836),(1410,140754603040831),(1411,981902380337037398),(1412,1148548762098712766),(1413,9335169515514481582200),(1414,5132053815798301307210009802981533),(1415,9003056067342652514500),(1416,1860056473280430142),(1417,163281168146468),(1418,122060220457095),(1419,2941239),(1420,8228216247351033626654),(1421,15237582613717973393446),(1422,991264),(1423,1396185707164639254),(1424,1098981675520925859),(1425,8560329703775375245478),(1426,9297978721614351212598),(1427,1058464124227739829),(1428,8560298169780749336712),(1429,68726725247008),(1430,68725651120160),(1431,15503966423),(1432,1044949476047986823),(1433,8560329705973257519238),(1434,127557309087877),(1435,572010484828921887),(1436,140752589545631),(1437,463904850170871830),(1438,131407076245695),(1439,1720444884026613847),(1440,12987449133546267705376),(1441,1720444885033402462),(1442,572017632325402655),(1443,604181540181999570305777287332),(1444,139654017458350),(1445,74961444515344891086233720),(1446,1468220762757849127),(1447,11437445226701466550279),(1448,140202431144134),(1449,9408961004756541432034),(1450,1153045213557817503),(1451,67102983767833649421090950),(1452,68010157747890537750462598),(1453,14430150804),(1454,66527433596957),(1455,1148554810553540792),(1456,1121513419298078868),(1457,15503909011),(1458,101167217770629),(1459,1153045214564941983),(1460,140204444491960),(1461,16711852216),(1462,14430150791),(1463,828750302903672965),(1464,1319033),(1465,1657384043480358929),(1466,950348591616041092),(1467,2039992),(1468,128107534762121),(1469,101165741252743),(1470,1720444883556876350),(1471,1071984270166999111),(1472,69521130771166710578872454),(1473,136905037242564),(1474,14430150854),(1475,14765695124),(1476,2576128491667288936085707345477676),(1477,136905171460193),(1478,1098999269787607236),(1479,134155184283858),(1480,9445872506202488479932),(1481,8634089656273022886021),(1482,1126036811544150194),(1483,9445872513900345000109),(1484,1148545463832297679),(1485,9003074085040837525676),(1486,140754200461543),(1487,16711999669),(1488,10671521937),(1489,77380661294717441678770335),(1490,123709487833223),(1491,8560248632933493407893),(1492,17181909223),(1493,17181909236),(1494,3407934),(1495,86871083065377),(1496,15089819494550180372486),(1497,1053966022494265479),(1498,140202162692255),(1499,1153045214429700177),(1500,1013431976714305681),(1501,1013431976714281105),(1502,10738704517),(1503,1116979029250982008),(1504,5192923331761572821935160869372066),(1505,25233924199),(1506,76776087821558519753834656),(1507,549711270947254738864305225870),(1508,120960709206197),(1509,2040043),(1510,117112082899092),(1511,14295908533),(1512,16040902799),(1513,138551150149807),(1514,4462669916623847844076646281920645),(1515,990909026748498053),(1516,671102871911456821),(1517,1116992775226917012),(1518,8302025739450421870751),(1519,9445881521098660233422),(1520,1387155418031472669),(1521,3080313),(1522,1044962120297414791),(1523,9150404814658904162440),(1524,20871848040),(1525,3375166),(1526,86441664369572614550798343),(1527,1711484967396212861),(1528,27649843304),(1529,67103426665348848495616135),(1530,10738630791),(1531,262463237744553761983627837444),(1532,9371954918371362455710),(1533,14295400595),(1534,87970863521925),(1535,87971467501701),(1536,117110337699987),(1537,136901480038463),(1538,17114833145),(1539,10738630665),(1540,990895282853224581),(1541,1098999269652856979),(1542,15503909077),(1543,123709488226439),(1544,123709488275615),(1545,572023680109109277),(1546,544992733677477917),(1547,21475876919),(1548,229251731570708),(1549,1153061706366836926),(1550,114859317017087269560295474),(1551,19932323944),(1552,1044962121103302852),(1553,28253823080),(1554,628940642682585683704784609415),(1555,175926021447709),(1556,7342533810797430243462),(1557,1153060608600187093),(1558,129207514947639),(1559,1139534415213011140),(1560,129207045185591),(1561,1148547112696996030),(1562,623995531137845708197954158756),(1563,127557308653639),(1564,262474420603564631530274086916),(1565,115461086756344255808004221),(1566,76775460528671722023731347),(1567,129206844334167),(1568,1148547112696733855),(1569,129206844334177),(1570,4686017987458655371319),(1571,1058445428234592343),(1572,136355213140053),(1573,5132068671078440658861382035669141),(1574,10805518440),(1575,140202833797333),(1576,1035946126090813607),(1577,2251609940426824538008949281472556),(1578,2547774),(1579,208915733127276),(1580,572025879065452597),(1581,5111783788012525185950839473799364),(1582,69823768117495331263103135),(1583,3137598),(1584,69827377815614),(1585,1099008066618687525),(1586,98967590576277),(1587,169328750534692),(1588,487301963811353673864000347711182460829700),(1589,2150098843603716468584701136879620),(1590,1720444885033345118),(1591,4686036011203080994878),(1592,139103993102500),(1593,1657384043480326221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610718,get4 s2610718 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610718 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae2308c6610c91 0x232263ac2e105ae 0x22ec4374c7794da 0x21bc241844a98f3) (w 0x31ee5e5889d085a 0x6d45348a670dbd 0xa7414483f705fe 0x15dc63d887d0ba2)) (q (w 0x18d42ba821d0432 0x29a613082a30bbe 0x2f2c44e876d0bd1 0x20f416e8c7b91ba) (w 0x29a64508a6918fb 0x512615cc2b187d 0x1440c6811701de 0x864100800f00aa))) (q (q (w 0x31e20a2c37f043a 0x2abc3ef81b5085a 0x29a42f4876111b2 0x29a61518bcb113a) (w 0x6d42648c5d0289 0x21f4144829d05fe 0x2024151826114d2 0x51631a821d0432)) (q (w 0x17a4534c8dd0ed9 0x5160a28c7c987f 0x311e5e58c471139 0x17408c85db1551) (w 0x15dc15081e3040e 0x3122554c2690aea 0x31e64378c499796 0x31f601b803918e1)))) (q (q (q (w 0x464016802f18e1 0x2aa4638c6df18fa 0x31e263ec76d0d5e 0x8742bb82131896) (w 0x228444481450ae2 0x22841688c7d17ea 0xc0c5e5889d0bd2 0x22742f4876d0dd6)) (q (w 0x1d7c3ef45719796 0x2f2c44e8195036a 0x15c460b883c9897 0x17a43b686eb1896) (w 0x15c65e5889d1112 0x2aa661e82971551 0x1f7c2648bf3084d 0xdfc10e82d105c6))) (q (q (w 0x18d45548c710606 0x17a43b686af0dd6 0x2aa66258bcb113a 0x252c065890d05fd) (w 0x29dc08d8a410dbe 0x8646258aa9023e 0x224a17fc635043a 0x15d42b98961158a)) (q (w 0x1b5c16e89dd03c6 0x2f2c44e85e90eda 0x51441382ff107a 0x2224450857110fa) (w 0x21e043817285ff 0x3943e084af10dd 0x2c04103457181c2 0x1bac18182d11143))))) (q (q (q (q (w 0x22742f4876d0d5e 0x15c408c805d1796 0x6d43b186df04d2 0x1d8446c8aaf0fbe) (w 0x22740a288270bd2 0x7543bb45719796 0x21542b3894b84ee 0x1f0403280869553)) (q (w 0x2aa4069814d0232 0x84c185830305c2 0x15c401f844f06ee 0x2a243b686cb0dd6) (w 0x1f7c0da87631186 0x17a43b088d9155e 0x2f2c44e8145104e 0x21bc07a8bd6810f))) (q (q (w 0x21c60487c1095e 0x1d8c4618a89089e 0x236455787df036a 0x51441385e90ec2) (w 0x183c1668bcb113a 0xbfc0a28213043a 0x30ec5e240879112 0x21bc25787c10376)) (q (w 0x18d4043887d1446 0x183c2fc876111b2 0x1d8c4618a89089e 0x22240a288270bd2) (w 0x21e17f8bcb113a 0x1240a68bb10799 0xc141d684370ffa 0x28c442582910c76)))) (q (q (q (w 0x20f412b82dd13ba 0x184c544838b010e 0x230c46c82ff0bf2 0x1d8c3b086eb0dae) (w 0x21542b385e90eda 0x22744448145104e 0x78c2a040879796 0x78c02e8206828b)) (q (w 0x227432a8c2a85ff 0xbfc14e43779796 0x1db43578c47023a 0xa8c5e5889d0bd2) (w 0xd6c2a6456784c2 0x84c548889313ea 0x15d410e88090ae6 0x1db435782ff00ba))) (q (q (w 0x20f45e5889d0bd2 0x22bc3e042ff8ace 0xd6e0da81bb0fbe 0xd6c62382ff0231) (w 0x1db43758567107a 0x22945e5889d0bd2 0x51a17fc889010e 0x13e4078816d0fe2)) (q (w 0x66443786510f82 0x31241688b05032a 0x15cc2bb83030616 0x1bac3ef837f043a) (w 0x2f2c44e85e90eda 0x84c6208377059a 0x30b41814213843a 0x1fcc3ef84cf107a)))))) (q (q (q (q (q (w 0x17a43b686eb0dae 0x2224109883d04ae 0xbfc4138087114a 0x30fa109cbcb113a) (w 0x2274619821d85a2 0x2294109887d1796 0x2272043c889010e 0x21c109cbcb0aba)) (q (w 0xb362d8853c810f 0x24f217fc58d147e 0x42c333435b88a6 0x2274217808686ef) (w 0x8ec29e437f9796 0x2c9c62142398472 0x21f45e5889d010e 0x3d408e456786fe))) (q (q (w 0x1b7c06988e08ae3 0x9542e1826904e6 0x15cc62882a08ae7 0x25742f4876d0d96) (w 0x10c44378c0d07de 0x21f4043821905a2 0x22742b3882706fe 0x1a2210ccc7b1796)) (q (w 0x2e822b3caed000a 0x1f7c3e087a101e2 0xc140d081a70352 0x21bc2f4876d0dd6) (w 0x86441e8c310862 0x21f40438bcb113a 0x9a4361408786fe 0xdfe0d483088433)))) (q (q (q (w 0x21a2b9c0dd0ccd 0xbcc0c740878426 0xeb41d385ac8427 0x15d632a8ab8874f) (w 0x11ce35e872508e5 0x15de31885f70c71 0x1f6235ec2a30511 0x1a438e46c39392)) (q (w 0x3bc151895e8dbf 0x1b0e36188368e4b 0x153a3d0c2a30539 0x9c10447c183f6) (w 0xa8c420401f803e 0x1e8613087a08fbf 0x1ff60da81bf0f21 0x18fa404c1d504ed))) (q (q (w 0x160c29848278b2a 0x2156049805a907b 0x21be23484570dfd 0x21f616a82df0d69) (w 0x31ca444c1b50f51 0x137a449c4730716 0x2296298889d8066 0x224e1d384371125)) (q (w 0x1502062c1030189 0x160c0f048e183d6 0x87e043821e92bf 0xb023a5c0870e95) (w 0x21c15e42c1810e 0x270604389c0857b 0xb12177c08705dd 0x21c55a42c5810e))))) (q (q (q (q (w 0x275e04389d693eb 0x2a8a14cc0870531 0x21c4274a23810e 0x36043800c909f) (w 0x5a009c0870025 0x21c40d4017810e 0x2a8e0438b029037 0x2f0215cc0870571)) (q (w 0x21c3c54aa9810e 0x291e0438a468f17 0x2c3255ac0871765 0x21c5c94ac5810e) (w 0x936043824c95db 0x1a02293c0870a4d 0x1b0c4474087810e 0x3439c46819042))) (q (q (w 0x98415182828d87 0x1ae2580c8370bc6 0x1041034b0385b2 0x3400b8728960b) (w 0x2c9e00b871c961b 0xf6c1ea8ab5001a 0xf6c1ea8ad69727 0x5c009872a9767)) (q (w 0x4c3614bc1801a 0xbe410f4bcb802e 0x98e131885297af 0x27604e8bc70321) (w 0x2c9a429c5b504e1 0x1852593c00d0026 0x72c142485390a6 0x2f440c84bc7839e)))) (q (q (q (w 0x2e8e17c8ba297e7 0x27d24e6c2f91399 0x22243dd49f59746 0x1954287488992d2) (w 0x38407687349747 0x1fc099821e9857 0x1fe160817302da 0x30b62d1837b1291)) (q (w 0xbb617982ed043d 0x932618c22d0c5d 0xe441b2424d8262 0x1b662fd86d89867) (w 0x1e3a61dc2c90c61 0x2c3261ec1bb037e 0x11843e34b0d8026 0x31062c885ac987f))) (q (q (w 0x932621c5950c75 0x88c138424d802a 0x27ac63a83028447 0x6d408d4c478bf2) (w 0x312e514854c9893 0x31461ed832706c5 0x28be14182c5145d 0x1e0a479c65311e5)) (q (w 0x91c0c84c7188f2 0xf7c3c14c738492 0x13343c14c7987b2 0x2d6609e8b5898f7) (w 0x29b263ec09302cd 0x160c10f4c7f8b1a 0x320e1cb85889903 0x9fa642c52f0a56))))))) (q (q (q (q (q (q (w 0x153213fc0ef057a 0x15ec5084c878b16 0x11e424480169423 0x16bc1d485a89913) (w 0x29563018a548753 0x1052645c0e310b9 0x122463844158b36 0x1304265878298e3)) (q (w 0x11dc2438bca991b 0x32461708302991f 0xd9c1b583b106a1 0x6445e886509927) (w 0x325e098885c992b 0x16ea64cc3db0f05 0xc620e2cbb1038a 0x17408f45bb94ae))) (q (q (w 0x326e17982a09763 0x28ea64ec4c10f05 0xcdc05f4a3b85ee 0x26c05b40bf8672) (w 0x11dc2438782993f 0x2d5423b87829943 0x2fda651ca710a1e 0x222a5fbc2d305b2)) (q (w 0x130c3c14ca594e2 0xb4c5814b5596aa 0x222c0da8ca29607 0x329e1718b7c9947) (w 0x6d46518ca516a9 0x2b4c3ab4b559116 0x20e43e488849947 0x32ae06d87c69953)))) (q (q (q (w 0x1b5c656c2dd12c1 0xefc1e189d4995f 0x90452649d58b3e 0x1694125824f04a2) (w 0x192c1df8ab88483 0x2754120464b8c06 0x32c6365894a8483 0x2172659c22d03c1)) (q (w 0x257c2974cb583f6 0x21724afc5db0a52 0x16742a64cb780d2 0x1cf446c82fe9973) (w 0x55403b80749977 0x1de625854e80eb 0x32da4e7c325139d 0x1fd410f4c4b80de))) (q (q (w 0x32de19c853e8feb 0x14aa65ec91d1401 0x14aa65fcb9b045a 0x296a660cb9b044e) (w 0x296e31e863905ae 0x137a178c2f117ad 0x17c226fc1731812 0x8dc0b445f1854a)) (q (w 0x32bc3c68b7c97af 0x330e2d18a04995f 0x94a662c1e314c5 0x331e05c80b1048a) (w 0x29dc4c580e10e55 0x47a664c2a50236 0x181c6404ccb854a 0x160c17687f49903))))) (q (q (q (q (w 0x124c31447f58c62 0x84417e4ccd8b02 0x331666282a085fb 0xbe017802d0a5d) (w 0x162c2c68b8b1071 0x33460dc811e999f 0x18ba669c1bb0a25 0x3206160862d1902)) (q (w 0xb2a661c64b1985 0x30c44ff4cd5855e 0x95c5f04c318b06 0x33661108b9a99af) (w 0x238266dc48b1901 0x167452e4935926a 0x188c1648b9a99bb 0x314e2c78c5299bf))) (q (q (w 0x2fce17b8bf31419 0x124c1ee80810741 0x143a670c581064a 0x122c4094ce3993a) (w 0x6640ce87c30f46 0x9c2672c88b032a 0x242413b4ce783aa 0x2d245ee85a499d3)) (q (w 0x33ae2a5854f03ee 0xd241ab8bbf0231 0x14bc31184de99db 0xd246768bbf0a52) (w 0x158428c85db19d6 0x462677c48b036a 0x33c6037832d1326 0xd4c00b84c30a19)))) (q (q (q (w 0x33c44af885d064a 0x176c67583490682 0x33ae0da85610a32 0x331265eccbd13c9) (w 0x1fd452782f30af2 0x176c2e285cd0a2a 0x27fc01a42f38916 0x5cc08c84df00e2)) (q (w 0x19343258c9c806b 0x18a421985811552 0x180c2ed880d123e 0x11241fd44df8caa) (w 0x280413940cf819e 0x1b8437188d912b2 0x33c15d49ff8606 0x318a15dc26713b2))) (q (q (w 0xb441768ce90b06 0x242413949d98bb6 0x218a64ec25705ba 0x984300486381e2) (w 0x33162ae8abe8c03 0x1c5a679c1bf1771 0x176c66647178bc6 0x33d62ab8a9a999b)) (q (w 0x22b2190c30f0641 0x156c54848ad8bae 0x31612f80c49523 0x32025acc00f16b1) (w 0x176c66d4c818bb6 0xc3e18786f099b7 0x98a378c4c918b9 0x3c04e426384c2)))))) (q (q (q (q (q (w 0x27562cd89d4813b 0x2fa508c5691421 0x15ac62940bf8622 0x314e5e389d68623) (w 0x1fd2517cbc7145d 0x2afc44947f58bb6 0x292632c8a489127 0x272062c3ed0189)) (q (w 0x384126409d86f6 0x1fd616087f4849b 0x2afe2e986591739 0x8123f3c2a70fcd) (w 0x16dc4f94c5d8d56 0x16345be86cd0f1a 0x27ce602888e8d9b 0x27ca0c3c659030d))) (q (q (w 0x17ca4f9c42b12b6 0x12dc6534cf7854a 0xd5c615811899f3 0x18fc2c5854b0692) (w 0x153267dc6d70f1a 0x18d44ee81e30482 0x327441b42418a32 0x61c2158821061a)) (q (w 0x23fc4b0418793e6 0x61e2b2818691ff 0x106414a8b1711c1 0x7ac16e86cd0836) (w 0x16342ac830d106e 0x102444787e7110a 0x242c3f3c42b054e 0xa820c3c187054e)))) (q (q (q (w 0x130c63d49f38b92 0x31ee0348368962f 0x312453b898b1915 0x5b2645c2a3036a) (w 0xb1c6048bf5192e 0x325e0da80ef0916 0x33cc10b824314dd 0x59c058822904a6)) (q (w 0x3cc42e8093016e 0x1c45d083e101c6 0xbe44a44229836a 0xbe6168837e8487) (w 0x76c5114a6f8ca2 0xa6615182990502 0x62a67ec5590409 0xbcc15081610492))) (q (q (w 0xbb456285310b9a 0xe84041808503c2 0x13f458b8581064a 0x156424585db101a) (w 0xbce09a818e82c3 0xf543c0878305a2 0x58428683c707b6 0x122c44a858d0ab2)) (q (w 0x5860da88a919de 0x63c06788e50ba1 0x33ac27c861b08ee 0x1e062ed81b50a32) (w 0x1e1c0f187410a81 0x15de318857713e6 0x32ec4ac80491295 0x2b162ac86e10dc6))))) (q (q (q (q (w 0xac40c580931701 0x15dc2198233043e 0x13342c083250742 0x203427c84fd162e) (w 0x2d2a2bbc8950bb6 0x33cc0c88477090e 0x68c3d180710aee 0x16342ac8ac50616)) (q (w 0xb441708781112a 0x2d540b087c313fe 0x216c44d83fd036a 0x20fc45488291116) (w 0x33b43e08bbe958b 0x158428c895f006a 0xb8c4ff40359812 0x105c5628b4b8fc2))) (q (q (w 0x22a4414841b083a 0x20a464e81870856 0x217220ec1871152 0xd041a4878316b2) (w 0x146438b8551139e 0x280414781e30ac2 0x1b8444a88c111b2 0x2a4c184858b0b1a)) (q (w 0x1f0c3d182dd0346 0x6d464b8229107e 0x106c215888b1916 0x61c454841d0bbe) (w 0x38c0798cb4958b 0x163444a89d7053a 0x1c943e181991526 0x42441f82610546)))) (q (q (q (w 0x177c56287e105c6 0x22a4406841b083a 0x233c5f5441d830e 0xc2c3488150958b) (w 0x48c04d87a30346 0x13e4650818f0322 0x7b44a544f9889e 0x1b843718cbb12b2)) (q (w 0xcd40a046918ab2 0xf846798577162e 0xc2c0d187a300e2 0x16342ac84f90d22) (w 0xb441708781112a 0x2d540b087c313fe 0x222c42d889b036a 0x105c5a588291152))) (q (q (w 0x20a4454842b07fa 0x84c3fa4141830e 0xf543c18605026a 0x2034245850d07b6) (w 0x33ac310852a8427 0x232444a85190ac2 0x23644ac8be10b6a 0xc0c0e986e10dc6)) (q (w 0x20a42ed88a919d2 0x68c65185ac8aef 0x14342ac87a3078e 0x1e0427c889519e6) (w 0x1f0c2bb82d10c6e 0x1f840da8b550426 0x105c0a0849f096e 0x22a4215888b07fa)))))))) (q (q (q (q (q (q (q (w 0x327441f4141830e 0x61c45488290282 0x20fc16e8ac48283 0x22a4215888b1916) (w 0x2dfc20f44f9830e 0x225438985190ac2 0xc242c5858d0dc2 0x1c943e181991526)) (q (w 0x26822bbc8a905c6 0x6743e187a301de 0x1b8418481950332 0xb8c2bb883f119e) (w 0x22a41f384f90fc2 0x2d641be44f9830e 0xd041a482290f06 0x162c38b89cf0aa2))) (q (q (w 0x225431d85190ac2 0xa440f181eb0b6a 0x1b8446088d9052a 0x325c41f82dd0606) (w 0x12dc3f08c8b036a 0x10742ed814109f2 0x22a4215888b101a 0x1fac6714141830e)) (q (w 0x1076265849c8453 0x195465282291942 0x4a418742299116 0x5540a884030712) (w 0x75c37188e9120a 0x192c16889270602 0x137c2278ca10746 0x1f8444d83e71052)))) (q (q (q (w 0x1f0c0ca865516aa 0x222c0a082290376 0xa1a094c1870856 0xa060e982810222) (w 0x177c40682610531 0x199414082048533 0x7ac2ac86ad0da6 0x98c6508415112a)) (q (w 0x1f8430184fb123e 0x195414c883f0bbe 0x14642b08cb884c7 0x1ab40f181eb112a) (w 0xb1418086e11182 0x20fc131c2db04c6 0x8a40ca81290532 0x50432a8b550fc2))) (q (q (w 0x61c215888b101a 0x50665e83048253 0x61e1a481f91499 0x14641208cfb12bd) (w 0x32bc4428563082e 0x1bc410883705ba 0x4243ec88890232 0x2b043dd88370836)) (q (w 0x223c410883701a6 0x10ac3f3882101b6 0x222a0fcc129061a 0x288a0fcc1f90856) (w 0x2034151826113f6 0x157c2cd8b528483 0x301444542818a32 0x1ec20fcc1f90856))))) (q (q (q (q (w 0x20b214cc81701b6 0x36c3de43019956 0xe264ad81f8861f 0xe240fc84e916a9) (w 0x22542b08a5c89bf 0x2f6c5498a950b16 0x22a43d182e3033a 0x143c11483e1093e)) (q (w 0x122c66d81bb0a26 0x34c41480db0f86 0x20340fc84e90252 0x13e61c484df0fc2) (w 0x8a441f819504c5 0x176c40684e90482 0x28bc3a542638fc2 0x24c4151826114ba))) (q (q (w 0x23b43f985f7107e 0x14642b08a0113de 0x1b8444a88c111b2 0x2a4c184858b0b1a) (w 0x176c2748ce505c6 0x13e413188a9096e 0x4a406984df0fc2 0x84a131c38903f2)) (q (w 0x6ec32a8161093e 0xd20b0c1bb17b6 0x176c28c856119be 0xb8c62f8cf8806b) (w 0x225401a8bda8427 0x6ec0b087e10426 0x20a406d87c30916 0x1954454812901a6)))) (q (q (q (w 0xd61c481f904c6 0xf142a8809f03f9 0x5c1ea89d50682 0x2e845fa885d16b2) (w 0x158438b89cf162e 0x322c0da85db0a32 0x58616688c8813f 0x22542c6855903d6)) (q (w 0x1b8439e88d9013e 0x322c41f82dd0606 0xa8c629409f81a6 0x236450087f3107e) (w 0xb8c18186e11182 0xd404f87e1096e 0x176c13186551152 0x4a406981f90712))) (q (q (w 0x206c00b86c2806b 0x2f7204fc4cb0982 0x10b401a412987aa 0x7e62ab8822806b) (w 0x2e1a109c65911e9 0x257c3108263806e 0xca433d85ef0cd2 0x257c01b89668713)) (q (w 0x14642b083290cf6 0x137e1ec850c878b 0x3a607483f312a9 0xccc50480370819) (w 0x180c41888d689f3 0xb8462144fb8bba 0x133404d81908aa3 0x14642b0867a8aef)))))) (q (q (q (q (q (w 0x160419785308c6f 0x82c17546698bba 0x120c24587b68417 0x1a4612c827285d7) (w 0x1b0e19483e106d5 0xc5a392c3d90fa1 0xcbc1c08013002e 0x7540e0474b8666)) (q (w 0x1e0614580cd04ae 0x2f2a3f3c985002d 0x1ad240dc47b091a 0x1a1c06f483183aa) (w 0x1fa331c06d0cc6 0xf1c2d7407f835e 0x6be31485130af2 0x23b607280f50e69))) (q (q (w 0x2c2493c9df0e51 0x26cc13b49318126 0x46c02e80d30412 0xfc42054955823e) (w 0x14c24c2c5dd08f6 0x171c20549d5968e 0x14c46328412945f 0x11ec24680908827)) (q (w 0x232c48b8cd4958b 0x142c0dd83b51836 0x142a48bc4cb0fd6 0xf6c2854b4787aa) (w 0x2d562e387b29697 0x1c5624185dd0e29 0x2e44316852316a9 0xc6a291c4830bba)))) (q (q (q (w 0x148c1094b558702 0x33542198cc28427 0x177448f84fb02ca 0x132c20a44fb8906) (w 0x4641f98b74882b 0x1244291c71b081e 0xa8441b491f81e2 0x2bd25bfc2d105ba)) (q (w 0x28bc3164af58bee 0x2c843f44a2f8bba 0x13962ee84e49643 0x15e42d4858b1409) (w 0x192c56248d791ae 0x1d4c18182d111ae 0x17a43b687690dd6 0x10bc447842f0aba))) (q (q (w 0x28fc57a8cf48c97 0x1da43a9876111b2 0x171c194841291af 0x33d42bc86290b8a) (w 0x78431b44138bba 0x7b43374af58e36 0x202410280d501b2 0xe1c1b7874703aa)) (q (w 0x163467a8b3f0b5a 0x23643b686cb0d5e 0x17a43b487530ec2 0x14642b08b9a86df) (w 0x12d41b7466f8bba 0x2e062f4860f11ae 0x146457a85611861 0x17744108b81110a))))) (q (q (q (q (w 0x15743258887109a 0x22125c0c44b085e 0x1da43a98af50826 0x1eec07e82c90bd2) (w 0x10bc325855d1702 0x19bc11686368827 0x183c410836f110a 0x189c2ae8887109a)) (q (w 0x124456283a30f76 0x104e217864b0826 0x65407b82a30235 0x25bc60b830b106e) (w 0x10bc2ae864b0826 0x76601081d88827 0x2a4435a82050d46 0x257a337c59103d6))) (q (q (w 0xca42b0834104ea 0x3dc27242758a32 0x3dc15189d689cb 0x2bd413a8ac48d47) (w 0x15e42c18cf5110a 0x1da43a9826d0c96 0x160e217855d0bd2 0xe8c13a836f1109)) (q (w 0x9b42c1862f158a 0x1574443884d0c1e 0x9d6217864b0826 0x221419485611841) (w 0xdbe2d78cf5078e 0xdbc3a8cc230ea1 0x3dc580436f8af2 0x18ac2e38bce93af)))) (q (q (q (w 0x20842728ac506de 0x104c2ae85dd04ea 0x208213ac42f0c96 0x124407e862f0b06) (w 0x104c21782750f76 0x112c38d895e81fb 0x50c20542758652 0x104e2b0836a86df)) (q (w 0x2b5a272c0f10819 0x2cfa2c1c3dd07ae 0x177448f462b8b1a 0x40e08183768c5f) (w 0xdde2b4856b0b4d 0x327a2d3c1ad0c5d 0xe34294462f87ae 0x3418d438d8722))) (q (q (w 0x247e0df850c8c97 0x8e257ac1a30615 0xc0c4a582398b6e 0x1bac365873d04e6) (w 0x2c062f4876d0ec2 0x1cd441080d3007e 0x213438d844b170e 0x2e063f8842f110e)) (q (w 0xf5c5f9816717cd 0x1e7426e809b00e2 0x6540cc81a30fb2 0x81226ec5e70eb6) (w 0x172c4ea81d3183e 0x275c52c81eb0b9e 0x186c3dd865f09ba 0x124456286210c4a))))))) (q (q (q (q (q (q (w 0x179c2ee83291702 0x137621780fd0aae 0x1d4c46b8bb70b59 0x186e2f4858d0ed2) (w 0x13ec2f48765035d 0x6be24185dd04da 0x6bc22589171795 0x28bc11a8985170e)) (q (w 0x177431485810652 0x6be24187030b8e 0x6bc5d98c4d0a25 0xca44c285570c36) (w 0x6be26e84830bba 0xc0c13982390eed 0x1b438d871f007e 0x8b463244fb9012))) (q (q (w 0x33d42bc85310c62 0x1cf43a98cc509f6 0x1d843b486eb0d96 0x177413685e90eda) (w 0x13ee06983290aae 0x16043348cb30c61 0x2ad41b183430026 0x1c6c225873900d2)) (q (w 0x171c19489850bba 0x120c38183f30b96 0x171c5c384fb0c37 0x120c38183f30b96) (w 0x6be26e81af0caa 0x1f6c41c89d90541 0xd8c0cc884b00b2 0x1ef40348ab50eb6)))) (q (q (q (w 0x1c6c30d84e50636 0x173c19489851006 0x34c38183f30b96 0x22142ae8483170e) (w 0x233a0d7c42f035e 0x33d226ec4b70212 0x302c39a42238446 0x68c18444fb91da)) (q (w 0x188e3118cbe8c4b 0x19a60ef83330a61 0x3f613a862101f9 0x17741948529078a) (w 0x9d60d785610a32 0xca4294861b01f9 0x6bc2b085190bba 0x278a07ec27504da))) (q (q (w 0x6a43c741af834e 0xeec2d14275834e 0x27cc214824b0a92 0xf16326864f0b8e) (w 0x15a432989e9113d 0xa9453c44298ade 0x10c42a288868c37 0x193e21d83ef10da)) (q (w 0x193c44d861b1121 0x228c43d883b1122 0x15c603785708c9f 0x15ac3b2c55b15fd) (w 0xfbc21283350ada 0xc3444d843110da 0x227e327883b10f6 0x6ec3758c270f7d))))) (q (q (q (q (w 0x1c142a18a770e8a 0x295c0f187dd05a2 0x15ac4be89030536 0x2a1c19a812d0ada) (w 0x150e53085cf098e 0x150c15287651135 0x15b42b58a87066a 0x1de42f445439076)) (q (w 0x227c2a188868e0b 0x150e32788a310f6 0x193e2b4856f0c25 0x18fa3bcc3ef0841) (w 0xa7c4be82d1093e 0x1e243a98cc4913f 0x22423c4c49f15de 0x109c19a83450eca))) (q (q (w 0x226c2b6856b0f12 0x24ca2b6c83b061a 0x15b42a147658ab2 0x20043f1454390f6) (w 0x15b642087c51102 0x184a3c4c1a10615 0x78c147825d1422 0x208c2c585190a9a)) (q (w 0x18ec62184b90966 0x20b42fc8a311192 0x13da12ec2db0cae 0x284455d84ad895a) (w 0x17ec14781e50d76 0x18645708b2d0b6a 0x230416d8199100a 0x1ccc37188c30dc2)))) (q (q (q (w 0x200623388af0dd2 0x2364461825d1042 0x22bc37086e31182 0xca45c1425d904a) (w 0x109c1a28822900b 0x12941d3881f0ab2 0x284455d84f7093e 0x1296412806d0d76)) (q (w 0x17ec25282d90a65 0x185430c8ae10b6a 0x230446187530e66 0x1b8437186e70dd2) (w 0x69c2338b2d0616 0x7f2252c2a7134e 0x152c2a6805918e6 0x18ec24f858b0a32))) (q (q (w 0x208c37088d91462 0x17e416e8c610606 0x208432b81b5105a 0x269c12e87cd094a) (w 0x17b403687af1056 0x31aa12ec2a7054a 0x1ac414781e583ca 0x230403686150296)) (q (w 0x75c0ea88c30dc2 0x95c13980d504e2 0x14ce18186e312b2 0x233e2fe81e513a5) (w 0x230403680d50a66 0x75c0ea82730dc2 0x1b8c4ac825704e2 0x15e430945338606)))))) (q (q (q (q (q (w 0x14643e3852b0bf2 0x14cc3dd87bd0cae 0x17ac1388adb03a6 0x230c4ac82570bda) (w 0x1b8446089610dc6 0x94454145338606 0x162c514863f049e 0x27740f18a4d0a9a)) (q (w 0x146432b81b51156 0x14cc44687e3112e 0x23044b088d90bda 0x14ce12e83030dc2) (w 0x153424f858b1525 0x22ac4ee81e3144a 0x2f840cc865710e6 0x223444b88810a32))) (q (q (w 0x256412b85ed0f8a 0x1b8446088d30dc6 0x12e413c48d38606 0x2c7c51881050202) (w 0x1ad246bc2570bf2 0x1ac41d681e5047e 0x75c33381d504f2 0x5fc0be825704e2)) (q (w 0x75c08088cf020a 0x230412b827103aa 0x21bc22d866282fb 0x5fe03686670dfe) (w 0x23c0bd86b10d71 0x1eec32b87c6811f 0x23c0a5818282f7 0x18542bd817d02fe)))) (q (q (q (w 0x40433688cf0c26 0x1a64373806d020a 0x9cc46186e11182 0x95c13881d703aa) (w 0x66418186e312b2 0x79409382ac811f 0x23c06a8295119e 0x7540eb88d702f6)) (q (w 0x234c138827315b6 0x256446189610a66 0x1b8437188c111b2 0x97412b806d0606) (w 0x1b2c3c08270811f 0x1862093c2570dae 0x1b8c2be830b029a 0x9c433689591606))) (q (q (w 0x1dfc12b878115aa 0xb4c06a80d9024e 0x256460e414b85b2 0x49c3bf814b0d9e) (w 0x3644348bb510ee 0x1b406980db01aa 0x221c16982d904ae 0x242093c2db0fb2)) (q (w 0xef4295852f072e 0x211c21381910b96 0x70443b84db12a2 0x95c03681d303aa) (w 0x1e2c64a417d910e 0x136c4a885c70b96 0x8940a786188307 0x5f43368b030afa))))) (q (q (q (q (w 0xb4c16c82d100da 0x1b1c16d87d9110e 0x1b2c3bf86c11182 0x2564371830b032a) (w 0x53e12b812704e6 0x1e62be80790449 0x64426a874b06dd 0x21a41d184fb0126)) (q (w 0x11bc22d846d127a 0x5f6443806d089e 0x7ac43488051109 0x7401282030806) (w 0x16cc097857902a6 0x1a340be86150c32 0x6c0eb80791606 0xb4c16c82d1029e))) (q (q (w 0x199416d87d9110e 0x1b2438786770d8e 0x1e740ca86cb0efe 0x2564371830b0346) (w 0x262412b812704e6 0x2d4c321818e8037 0x48c0f588850a32 0x2b5400d80c5129a)) (q (w 0xc2c0ca818310ee 0x1b244ac88c10dc6 0x1f6409382730d82 0x95c1538989111a) (w 0x5ec16d82d104ba 0x17b4152808f05ba 0xca443a401b8bd6 0xc7c50a870f0806)))) (q (q (q (w 0xfc423a840e803b 0x34c06d88750e96 0x1b0200ec5b3003a 0x7ac2ac83110da2) (w 0x2e0c0e9889904e2 0xe8c00e82570a5a 0x18542d885fb1422 0x15ec2be857900da)) (q (w 0x14a42e5840a803b 0x113c23688750652 0x172c48640258af2 0x74c0a5852b1106) (w 0x1b5c365827104e6 0x15e4012801d0efe 0xb4c16c825700da 0xb7416d87e51146))) (q (q (w 0x52c6088882803b 0x1b2c5f0827310ea 0x228c12b806d0dae 0x9616d82dd0fca) (w 0x1e62068ba70815 0x1e2062c4cd09bd 0x11b443a81278652 0x943bf8619089e)) (q (w 0x6c44788ab003a 0x17ac04782dd02f6 0x6e12e82a70bda 0x76266848f0a19) (w 0x15e45cd820d05f9 0x20e446185190c26 0xb441818c610dc6 0x32da012c8430bf2))))))))) (q (q (q (q (q (q (q (q (w 0x20e441a8c390ab2 0x14bc2e58519121a 0x74c0eb8403063e 0x252c40485b70b72) (w 0x1b2c1708be104ee 0x28543bf83030e1e 0xa6454486e30e7e 0x20ec036846d095e)) (q (w 0x15dc3ca408f8f62 0x1dfc375830b0346 0x11d42408a89161a 0x23c4198127089e) (w 0x23e42087b1036a 0x3d40728afd0e51 0x20e422783150a32 0x31844d788351066))) (q (q (w 0x66442c8aab0fde 0x210c012808f0f9e 0x1ec442088370cae 0xa942f685eb0036) (w 0x14b200dc25d054e 0x9c40e980258652 0x186430a85790b6a 0x1b8c41989591186)) (q (w 0x69c23387890fde 0x23e3d888410f9e 0x18640e985790049 0x1b8c4ac88c304e2) (w 0x9612b81a70616 0x258430c86ef0f79 0x1b8c0e988c11186 0x6843c489e30dc2)))) (q (q (q (w 0x95c01287a905b6 0xc543f987b8804b 0x279437080d31182 0x1ea416d81a10f12) (w 0x9412b844f08ce 0x25845238896804b 0xb6c45786e11182 0x943e287e30ada)) (q (w 0x17b4152825d011e 0x1f52012c01b0bd6 0x69c21487ef1002 0x230c4678614824f) (w 0x1b8c06b80dd1182 0x117c4f28b2d0dc2 0x1edc16d81a10f12 0x95c09387bf0f52))) (q (q (w 0x1b42f682a5011e 0x6c274865d04ba 0xb6c50d4127804a 0x1f143f18873034e) (w 0x23c12b8025024e 0x9742f682a50036 0x74c28a852a804b 0x19943a182050a7a)) (q (w 0x152c02c81fc811f 0x11dc38141278a9a 0x2d9a097c87107e2 0x4541b3414b88ee) (w 0x148428f85bf06a2 0x174416585190a36 0xdec3168629172e 0x4fc132800f0c0a))))) (q (q (q (q (w 0x2e5c15882cb02ae 0x176c22486050c5a 0x1d7a08ac1bb08ee 0x157433c413f8aba) (w 0x170431485790616 0x18144238115089a 0x52c1e3850f032a 0x21fa08ac4770a16)) (q (w 0x45401a870d108e 0x1c3458e812e822b 0x45423b850f032a 0x73c0e885d0822b) (w 0x52e02c82a0825f 0x53e40e8035103d 0x54e07e80350e11 0x2d1a0abc33f0841))) (q (q (w 0x8bc5cd417b898a 0x13140ab417d8a56 0x60e262849c82af 0x80e58380350fa1) (w 0x23ea112c5cb0aa5 0x30ba117c7690ea6 0x4c00b8381062e 0x8fe1ef8aed0fa2)) (q (w 0x45214ac4c5125d 0x36c4254299897e 0x2af44a186288563 0xbf65818a7c8597) (w 0x15d2051c3c10145 0x1c43c9436f898e 0xfdc13480d08783 0xc6418d842081a3)))) (q (q (q (w 0x10a624f8c6e8843 0x112639488650fa5 0x11362188b5b0e11 0x1b94247c96b17c5) (w 0x11362268720893b 0x137e41a80351065 0x13ee35d87490afd 0x14ba28dcb110dc1)) (q (w 0x17ec508451f8abe 0xb8c18145218bfa 0x21a22a9c6eb0a67 0x9da2b6c03501fa) (w 0x34c2e5857598c6 0x113c2bc8b87171e 0xca42f086150c26 0x7340e8854e8aff))) (q (q (w 0x17ae3fd83450b7f 0x19e626b84d11795 0x1ac640f80fd029d 0x321235dc58d0e55) (w 0x72c10788f90baa 0x30d2368c56503a2 0x72c0e7820f0bb2 0x1e2c35d46ef8436)) (q (w 0x440058015054a 0x1b4440a8b7703a2 0x23242ac82cc8d77 0x1b4c36b87430f1a) (w 0x1cac3a4c1eb12c2 0x1ce4394878b05ba 0x2c0e882a7054a 0x20545bb80150022)))))) (q (q (q (q (q (w 0x321235dc6d10d76 0x83c30785d50abe 0x1d9a395c1d10396 0x2c00a8729054a) (w 0xd428b47898022 0x176415382850dde 0x1fec0e58011039e 0xb743a442858d76)) (q (w 0xa1439c858d0f12 0x203400a800b0022 0xa14368871e850b 0x440058015101a) (w 0x158c3298076850b 0x8540e881cd173a 0x200c39588110ba6 0x1d9a03bc80d050a))) (q (q (w 0xe2c1e642858546 0x12ee39384ba879b 0xb4416e82a10e51 0x4400581cf002a) (w 0xe3c1c045d9839a 0x6fc14c85110a1e 0x18dc38443818caa 0x542b085eb085a)) (q (w 0x200c0e580110016 0x1aee49c87ca8bd7 0xa8438f872905b6 0x7340e782d10bb2) (w 0x4400a800b0e42 0x2c35d87208bb3 0x109a35dc011002a 0x10b43fb43bf877e)))) (q (q (q (w 0x9cc2da857e8da3 0x34c07b87390aff 0x1bbe008800b002a 0x1c9e08c805d1521) (w 0x1b2c46186ef17dd 0x17a4384876d0ec6 0x20440e58555085a 0x44005801502a6)) (q (w 0x7440e5867a82a7 0x54e03b86d102a6 0x7440e585550cf5 0x187456e89268cf7) (w 0x542fb86131022 0x15e41f780110016 0x1b2c2f083ef025e 0x17a43b188c30eda))) (q (q (w 0xca429886930cf6 0x19ec2f4876d0dd6 0x7340e581cf0bc2 0x54390870903a2) (w 0xb3a0e8c0110016 0x11343ff8483090a 0x145c2f28bc9050e 0x83c38481d10fd2)) (q (w 0x1c8410d81cb039e 0x746008800b002a 0x2d5a226c55b1889 0x25441dd823d0702) (w 0xcd4226871f0c2e 0x112426481b5084e 0x17ac2ad87290436 0x2c00a80110032))))) (q (q (q (q (w 0x112621887fe8703 0x86c10782cf0702 0x19bc1698302841f 0x14341e389eb0b5a) (w 0x1bac4038615089e 0x1d8c461876d0d5e 0x156c2f487690ea6 0x14fc19a85d8859f)) (q (w 0xb3c2da85b1051e 0x1db436b81eb098e 0x156c2f487610e7a 0x4400a800b0e42) (w 0xb3c60b8814859f 0x1bac21887ff0376 0xb1c40885e90eda 0x73c143855b041e))) (q (q (w 0x74439085eb0396 0x1ca43f4807702a6 0xb3e00a80110016 0x1c7c2d88a7b0d75) (w 0x230c39e8a890c2a 0x17a443287630ec2 0x4400a800b08da 0x14fc16889d08703)) (q (w 0x1aec26d8335031e 0x5400587210f96 0xdbc22445178022 0x1cf428b817505f6) (w 0x1c8410d82150ec2 0x74439483811022 0x4400580150bd6 0x180c097823d0bd2)))) (q (q (q (w 0x641c088110436 0x542f581d10e52 0x280a097c0110016 0x85622685e915f2) (w 0x4ba11ec1eb05ba 0x44411e871f17d2 0x17ac0f5820f1642 0x2c39481d10e42)) (q (w 0x1fa407780150022 0x2a244a8871e825f 0x21943b187cb1186 0x177c408846d0bd2) (w 0x3bc09780190b82 0x1fa42ad81d10e42 0x4400587290bd6 0x178c167412f802a))) (q (q (w 0x1dc3f48153025e 0xa82097c7e9050a 0x156c0e781cd043a 0x28743e541cd8bd6) (w 0x36c36b87ad1442 0x17a4425876d01a6 0x179c15481eb0ab6 0x1ca413681d10bd6)) (q (w 0x54008800b039a 0x46244813a8017 0x95c06b80dd0acd 0x54c005812e8277) (w 0x35c2b9400b80ee 0x2d5c1de818c80ef 0x1634405412f884e 0x14f45a6853a82a7))))))) (q (q (q (q (q (q (w 0x73e242840c839b 0x29342a689891451 0x143a0e8c5d50abe 0xf8451e420f871e) (w 0x8f64758ca6843b 0x2c18d83190849 0xb3e22b8614850b 0x198a17dc257056d)) (q (w 0x136c210438188be 0x152c12585a48843 0x158c59944498a9e 0x57c069857e889b) (w 0x1d8c36588c30e12 0xc6c5f1842d0eda 0xdcc1bc8285160e 0x270228bc00b06fa))) (q (q (w 0x1e0c2b9c5650baa 0xdf418e85170aff 0x2c1b98379062e 0x1ecc10145178c1e) (w 0xc6c18b85170e3a 0xdf41b98379050a 0x183c2b945178016 0x2c18b8373063a)) (q (w 0x1c742b2895e8bb3 0x9b418b831d0bb2 0x10bc42e45d98016 0x2c1c28b80910bb2) (w 0xdcc1bc837d050a 0x296438445178016 0x2c1c28b8739085a 0xde41b9831b050a)))) (q (q (q (w 0x15fc005837d062e 0xde41be8317063a 0xc76307800b06e6 0xc7438e8a590405) (w 0xdf4142831b062e 0x1ce4005837306f2 0x1624298431d8a2e 0x145e2eb8c5a86fb)) (q (w 0x27626681b50139 0x4522bfc19d1555 0x2c3c4e045d98caa 0xb41b245df86c2) (w 0x14a4118839103c2 0x164c5a143659382 0x3d420845eb874e 0x38c07987208c3b))) (q (q (w 0x19ee006831c8cdf 0x1a4e1ed8ab5002e 0x143c3f585130982 0x19c49846bb8cae) (w 0x1b46461885280cf 0xc2a377c42b1105 0x2564368472b8352 0x1d260ce830a8da3)) (q (w 0x2b5a3b3c5b10c29 0x4723c4c3d907be 0x22b4516815b06be 0x19720adc2a70bae) (w 0x56c153811b0a0e 0x14942f9415b915a 0xa9c2eb815b081a 0x22a441688751276))))) (q (q (q (q (w 0xca40a1870282b7 0x1e2e5c380370aca 0x1eb60af83290285 0x1ece13b80d30aca) (w 0x33f23dfc26d03a6 0x7ac3df86c70cca 0x1efe0e98ba91132 0x1aa44ac826d0f65)) (q (w 0x1ece0f58559040a 0x22623e5c4d3108d 0x78411887b3100a 0xa94421826d03a6) (w 0xe3c1f147b396d6 0x324c1b583410b06 0x1c27485ed06ce 0x175c20883ef07e2))) (q (q (w 0x159447a441181ea 0xec13184110b07 0xee5b587b3005a 0x196424182630f7d) (w 0x1e2a208c03b111e 0x6c600478b84da 0x6d420887bf0e3e 0x11d42408ad7013a)) (q (w 0xec447878b090a 0x6c5d98510813b 0x27407a802d0242 0x11d42428ad7099a) (w 0x1f940da878b0902 0x271c36088c10fe6 0x223c0e982570822 0x2a7c131409d8076)))) (q (q (q (w 0x1e5a208c0f5005a 0x141c0da840b1496 0x149420881e112aa 0x17c407d82a50aaa) (w 0x9b42eb81d31086 0x2eb207dc03b111e 0x271c3f2895910b2 0x27444183ef121a)) (q (w 0xec44780fb0516 0x21d40ad88a903a6 0x1fc44ae871e8077 0x21d45ad803707de) (w 0x3ee1dd83be813b 0x2e1a0adc57d0c31 0x2c7401d43bf890a 0x9360d6824c8823))) (q (q (w 0x3c421783bf111d 0xec43a809d1106 0x89c019808a8077 0x1e2404d80b70162) (w 0x22e240847515ae 0x22740f08093015d 0x46407280f70e3e 0x223c038808b04c6)) (q (w 0x6640d387a70fca 0x21d401d87c70346 0x5ca01dc411032a 0x211a045c16b11e2) (w 0x146428f4093897e 0x134c3a5409d8baa 0x2de195861c815f 0x1caa113c0f10f8d)))))) (q (q (q (q (q (w 0x73a131c6d10dc6 0x14642a341cf81e2 0xdc06483188657 0x1bc20983508193) (w 0xeb431d43bf800e 0x12446c817f1462 0x11bc370802701aa 0xc144f189e5056e)) (q (w 0x17e412b89231416 0x2d7c43a441185ba 0x2d7c446441390d2 0x2924455446f8812) (w 0x104e209846f111e 0x230453c8961112d 0x104c16e83030dc2 0x104e52484e907fa))) (q (q (w 0x104c237c30d1081 0xd7c09044139492 0xd7e2078a590a0e 0x46c29285070819) (w 0x285c1af85cf105e 0x104c4158695115a 0x27fa1afca4907fa 0xc22209c7c501b6)) (q (w 0xdec24c44cd833a 0x6a41e0450786e2 0x2a8c19f800c8a3f 0x151e1eb87928a4b) (w 0x2e2c28c80fb0891 0x20a42aa80fb868a 0x18742ac88228c3b 0x17bc47c86591042)))) (q (q (q (w 0x53c2ae8829127e 0xe3c5e5461d8aaa 0x205a34ac43f0766 0x17e448c863d1806) (w 0x1c7e16e8c608c7b 0x269c3c5c9c31461 0x156408389aa8f2f 0x20b2083c58d03d6)) (q (w 0x196441586570e3e 0xc3440b47b38e1a 0x2f523d9c7b30f7f 0x2cca3f9c3750912) (w 0x11223fbca8106ae 0xd240938369076a 0x4640708739030e 0x146432b89c10fee))) (q (q (w 0x6ec2ea855f19ee 0x1ecc4118a7904ba 0x2e0a0c3c70d0cb2 0x17540c383250e32) (w 0x1ecc41185190abe 0x3b40178118830f 0x29e412e81bb030e 0x1ecc411855f0a32)) (q (w 0xbe2ea870d0cb2 0x2bd20c3c2510149 0x11f412e471993ee 0x24dc5d5425d88f6) (w 0x29b23d9c82b0ca6 0x236421388c9066a 0x2a4c370849f0e7a 0x17fc51f47f78612))))) (q (q (q (q (w 0x1bcc37686b70942 0x13ec2b28cd88943 0x15e425081cd0a2a 0x16b42d483cb0792) (w 0x1b9c39e88d90ea6 0x24dc41288190dc2 0x20ac1fe861d006a 0xa820e6c7b3105a)) (q (w 0x14ec0f1833512ca 0x73418543cb8a7a 0x215c3fb82d705c2 0x1ecc30e882d1046) (w 0x73641583fd029e 0x1ecc0e6856301f5 0x3ee41583fd029e 0x7ac489849f0d99))) (q (q (w 0x3b416e8823050a 0x268440b8a4701c2 0x6a43d78ccb0f26 0x3ec0ca81a70a3e) (w 0x53c3d9861d105a 0x208207dc82b07fa 0x3ee07d814f805e 0x289426985250849)) (q (w 0x207a0e6c3ef0d36 0x1b3424f84a7144a 0xbc41082dd0ab2 0x1ecc416882303d6) (w 0x12864d380fb103a 0x69c549858b1715 0x2cdc3e685a70f5e 0xb7440e87e9094e)))) (q (q (q (w 0x20b40178821134e 0x134e41580fb0f66 0x12842698c0d103d 0x1b3207dc0fb103a) (w 0x12862ac82dd03d6 0x3ec49b85650be5 0x1b5c3a0885081f7 0x147e59a873889a7)) (q (w 0x1e1a2f9c2e3130d 0x134e31d878d09a6 0x73a306c0cf0c19 0x10bc40e88210652) (w 0x28d43d7461d885a 0xd1434a83608d6f 0xca456c81f915c6 0x19e421146cd8aaa))) (q (q (w 0x61e1e181868ddb 0x207a1e1c4311041 0x29445e546f3885a 0xf545e5474187aa) (w 0x109a3d9c38f08ea 0x1a5451247f78a4a 0x10bc218881f103a 0x20043d988209003)) (q (w 0x200e4238bca8f67 0x2074216881f07aa 0x1a5440088210f66 0x53c41447b3871e) (w 0xd145ef414f8f66 0x2d4434a844106f6 0x20162b18bde9003 0x175c403c42b1039)))))))) (q (q (q (q (q (q (w 0x2014400881f0bde 0x20a40a7837b0882 0x18ea220c6950f66 0x170c2f8480185ba) (w 0x129c519863d102e 0x18f639688d901f6 0x211c40f84a709ee 0x10ac423881e8e5b)) (q (w 0x69c3d7847d103a 0xf1c220882d0e5a 0x20a40a78695089e 0xbe460d44418f66) (w 0x1cdc31e86eb105a 0xe3c0a784411796 0x145a17cc7b31052 0x20b446588f506ba))) (q (q (w 0x6a417c84f7094e 0x125434a844f078e 0x3ec307814f09d2 0x2f2c1da87b31052) (w 0x2f2c2a3838f0882 0x207a17cc38f0882 0x125434a82f90ef2 0x3ec307814f09d2)) (q (w 0x2f2c1d887b31052 0x334217cc38f0882 0x11f4403435d80e2 0x11060a7838f1796) (w 0x110424b825d16d5 0x13a4307838f1796 0x1ecc41480fb029e 0x172c2b9425d85f2)))) (q (q (q (w 0x183c078815f0652 0xdec24a850701f6 0x53c274838f04ba 0x1ecc41480fb0c1e) (w 0xec43bc849484bb 0x207c401838f06f6 0x183c0a784e904ba 0xe3c3d9882901f6)) (q (w 0xfc45c7814f8d2a 0x16ba12ec81d0bc2 0x10bc40f42f98ea2 0x1cf446c8c768883) (w 0x1c14544447d8b1a 0x2fcc1548a76892b 0x25442e383f70636 0x131c08787cd036a))) (q (q (w 0x207c1a385e70fd2 0x12544164497885a 0x125e23684970a2f 0x127c41689c318d9) (w 0x11b424b8427150e 0xf0c411842d103e 0x20845438516892f 0x207c24b83450862)) (q (w 0x1f3224bc46d085a 0x12544168bb5021e 0x113c38145178d9a 0x2d6a28bc3ef0a2e) (w 0x145e1fe85171252 0x2d3a2a3c3d11179 0x10c440e457395ce 0x1a562ae88288c7b))))) (q (q (q (q (w 0x215a366c60f01f6 0x2f2a396c58b15e6 0x15842cd89cf16a2 0x176c1a28af30a32) (w 0x183c07d88290d62 0x2b64319881a8b37 0x3ec41486b107de 0x208431e86338c1e)) (q (w 0x162c396882d0c2e 0x183c07d88290d62 0x1cb60ca89708c7b 0x19541688b3d0306) (w 0x10c4410861706de 0x1ac42cd8633103a 0x1b3430780fb1052 0x1584125854e86df))) (q (q (w 0x16842d283450a32 0x20a446f86b08b37 0x1f3230bc60f01f6 0x33cc24f84c9047a) (w 0x323c41686cd0f26 0xdbc2cd8af31046 0x183c07d88290d62 0x18ce0da8a3c847b)) (q (w 0x1b34319872f0f99 0x20a4358836f105a 0x8f4647860f01f6 0xf1c3a885ac847b) (w 0x18f43668617047a 0x8f630780fb1052 0xdbe18e806906c5 0x1fc43d980f50a4a)))) (q (q (q (w 0x2d6c34d832908f6 0x2084218881d15b2 0x20a435887e9047a 0x2dd211ec60f01f6) (w 0x53c287461780de 0x9a414e46338a22 0x1a6e43287ae8c7b 0x145c366c23d1055)) (q (w 0x3945b683188a2f 0x20b4376815901ea 0xfbc2eb84250fd2 0x208a0acc5171052) (w 0x17c440b84a11752 0x289424f860f0cba 0x56431a802f0bae 0x56628b882901f6))) (q (q (w 0x1f32250c4811795 0x2a6417f451785c6 0x18245ef42ff96fa 0x2aa412789bc8be3) (w 0x1432326c6030c9a 0x11d425046ed837a 0xe4c1ce850c8943 0x1de616e837e8ea3)) (q (w 0x163426985b114c5 0x93c2d247b385ba 0x2407687f29007 0xe2c35f40098376) (w 0x184c30a84b518ea 0x1dfc59f8b430c76 0x17e436086cb11b2 0x27ac2da8ce68fe7)))))) (q (q (q (q (q (w 0x230c3b686cb100b 0xf7403348078ec6 0x205645283a09017 0x173c19a81450541) (w 0x19aa0a2c423084e 0x204a40dc2df05aa 0x1f02409c1bd090a 0x200c2a6482f8692)) (q (w 0xaec141829705de 0x93c150485184c2 0x2142127c1f714ba 0x153c15083bb055e) (w 0x542f182610a32 0xfdc1f985c70422 0xa5c14148518196 0x321214bc261055e))) (q (q (w 0xaec14482bf04f6 0x171c10885e30a32 0x153213dc3f707e6 0x32c13d829710a2) (w 0x321213dc5e30a32 0xad4338828904fa 0x9ec2e88a270c0e 0x178c13085190422)) (q (w 0x8d4071828684f7 0x7dc10f81db0a56 0x542f182610a32 0x191c401427d84f6) (w 0x98406582a10ba2 0x15342a783bb0bc6 0xa1a065c51904fa 0x178c0ed852b046a)))) (q (q (q (w 0x9f4127821e84fb 0x146400a827b0196 0x1464417401584c2 0x1c2401a87208197) (w 0x146438b80150196 0x14ac4178af684f7 0xfec1ba85891382 0x98428c860b0ba2)) (q (w 0x9ee13d80150bc6 0x14bc01c882f062d 0x98428c81db04fa 0x112214bc0150bc6) (w 0x1464065831906f2 0x1c5c14b827b002a 0x2c130824f0a32 0x14bc50483168197))) (q (q (w 0x7ec18c81df04f7 0x178c28c854d0a96 0xabe065800b002a 0x178c13d81df0639) (w 0x9f4203852e84f7 0x191c17785d103b6 0x153c12782a11452 0x98428c827b03f6)) (q (w 0x32c00580150bc6 0xd3c3e040cb855e 0x14ac15f8588849f 0xe457b8331050e) (w 0x9ee2f18519062e 0x9ec29781df0509 0x16fc0fb8297043e 0x542f182610a9e))))) (q (q (q (w 0xd1428c80cb049e 0x18c200ac5610196 0x66418540cb891a 0x93e25b8a9283ef) (w 0x9844fd884f18a5 0x178c0ed883c84f7 0x1e740ce87d884fb 0xabe3a58528852f)) (q (w 0xad640e86f31051 0x21fa157c5e1055d 0x205215dc871006a 0xe741cf83990726) (w 0xe7c1cc8b82857f 0xc946198b82862f 0x14642af8a810692 0xfa422b86d8869f))) (q (w 0x39407a83788727 0x17944e486a286f3 0xfa61df81e0873b 0xfee07280f50639) (w 0x1e4294839b1381 0x14642b084078652 0x2c1ce860f0bc2 0x73b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(4,1013422626704695429),(5,163),(6,119860593524869),(8,1013431975707672733),(9,119860593524871),(10,15503646901),(11,119860593524883),(12,702641815212294172),(13,9482761497894420971616),(14,8302025738899525206175),(15,162734700404741),(18,9482761497894420988060),(23,136904298627124),(26,16979255381),(29,139649050722388),(34,69825498357791),(35,14093884489946423287870),(51,7674566198024459092103),(54,67),(58,386578382959305066760764996040463898279953),(59,14647097636781151133702),(60,9003056064044385992884),(63,626464157218677831915835392145),(67,77078245444448234050519202),(69,623988277361513036796581281932),(71,1052322786575477824428490678310),(72,1008926177124515936),(73,15101288663),(78,136904701411492),(79,9408852910117267865652),(81,1004398385019617423),(87,8228216247906159075487),(91,134154714497157),(95,262474421489161483201370275844),(98,8302025738897511932049),(100,7342610376390283010182),(101,76473782561670215822319804),(102,1491011),(103,117661972979867),(104,968374535534575763),(115,968373436358566035),(116,139102516387987),(117,14295670931),(125,136901278269492),(126,139102516093015),(129,14647106643980540108804),(131,1612459099424612407),(135,66527433056285),(138,1153060607929073883),(147,8781695141208057626798),(148,1013430876330262687),(150,14899929235),(151,67103315809226976193020038),(156,9187550532977523703905),(157,51509329334361160360861263422269071366),(159,69827108798495),(160,4685896367175616430100),(161,1044951125181497476),(162,886432171444276624983973494887),(165,896320791733747847),(167,121510062096436),(169,69825901371423),(171,123709488251087),(172,118211795648564),(173,208915598639149),(175,14295908500),(176,945894393560854487196821340198),(177,623995532539951397781544075412),(179,66800826099900788803485832),(189,1153045214430683343),(190,9003074085040837525645),(191,2535563671855190644012429787316228),(192,1153060608667254963),(193,1153045214095073440),(194,8744747577974843482260),(195,131402243891334),(196,1013431972687224913),(215,3578947602616963858461),(224,421967749017640905964235237204143015870468),(225,26643054691),(226,71780786478922563354044984573366018054),(227,16913375373),(228,9445881507354093740192),(230,1139528917520236703),(231,123709353918621),(232,9187519004481194148006),(236,1315079681447600137),(240,98967590576260),(242,262463237744594294381683556356),(247,1396172513025081391),(248,38388006922700398977802293),(249,10847144912193109417990),(251,21475090461),(252,1035926878462746676),(254,100067236438150),(255,126456052433063),(256,126455515504774),(257,9335034403677772824780),(261,311992928758686608703401328670),(263,9445746397715266904224),(265,9445872513349314060476),(266,532352604752066779510888390694),(268,7748456757111532191891),(270,8302025743295558443153),(271,102266259734690),(273,911216960888168195677751754797),(274,1071983719068778662),(275,1144031413340717084),(276,9408979024647776305248),(279,1697923587354976336),(284,13208337187766362595375),(286,16980017204),(287,626465669999504546960073957460),(288,77078171684472096365379704),(289,631416523462150734003743899790),(294,999920074226901139),(295,4685968438514153685023),(302,986403229439524916),(305,4612122918172334784529),(309,837771247731761301),(314,85771571437601),(316,4237560836368527143661732561939059442133909510),(317,9002839870919159333012),(318,1139534963693494445),(319,6789217066326187851933),(320,140204444541135),(322,118207298977924),(324,104465954169013),(330,9445746393866841620625),(331,1008893187614048289),(332,1153060607929049303),(341,15348127970173423058976),(342,15385134030717125541914),(343,8707908162163903733966),(344,4464580486931893624861),(345,981889732597473426),(346,1117010369560608820),(347,279253416822439958),(348,15101255815),(349,1139547059529613432),(350,851279847053607069),(351,1099002567651131533),(352,1139514621251829917),(354,1139514621721690274),(357,9445872506202152952006),(358,13208422760010325221414),(359,1711436586065551445),(373,1139534415614607388),(374,860288145685758111),(375,1148522920622260386),(376,1148522919883980959),(377,8191340761509778415773),(378,12282405039),(380,66527702089808),(381,279253417023766550),(382,14905446623357744545814),(383,945894395664112087016959434846),(384,9371756723147742289941),(390,2039991),(391,8486204891529061244949),(392,33551491928950896100589612),(393,162738928943112),(394,1121517267924459668),(395,136904701485197),(396,896305396087570564),(397,950348591616016516),(398,9798992004),(400,342311506039324676),(405,1121527164670107774),(413,25994783133581884581265412),(414,1468229558850871302),(423,136904701485191),(424,1035945575865442438),(426,1612358492567167043),(429,20771337609745775615891122542405337132),(430,12349317265),(431,9187577550725788926076),(434,623995532835135323510639329445),(439,936857587298746500),(441,923326993851793540),(443,202317321011280),(444,959380530956247174),(446,76171329664755287394189476),(447,175928370511889),(448,309514329703691233527890755588),(450,13909408048608015351885),(452,76473745668179870252441780),(454,1099005867595538637),(457,15385147559110341468186),(458,14430101663),(462,1040448624193167485),(466,1468229559052197894),(467,202317119610959),(468,202317388120143),(471,999917325514866823),(479,7896143325533235085445),(480,98965240840208),(481,1008905280698359860),(482,9445881505704490549431),(485,886430054901723530367471509602),(486,2211045119104011747347490360803356),(500,529901208557717600832312410277),(509,14295408774),(515,9298258019017209585844),(516,140204713124024),(518,120960574849172),(520,38388006936194704312893469),(521,623968932592828121845743468597),(522,1148557008704381135),(526,1153061707440578720),(528,77076953830054865602134148),(532,8227819882754733834302),(537,103915929854108),(541,15503909074),(542,130568489947322884614144026),(544,963869284424753204),(549,14765695157),(550,9187519004479382274182),(567,138555176222774),(569,2515281263158786803703400460992540),(574,15237582619218283118654),(583,3448953),(586,572025880273813596),(587,54406274113669475470835741),(590,2629753),(592,8302030245798761365556),(594,9187311783364406968349),(598,106389051208812818512216095),(599,1878069769794920477),(605,2150173131189928875084353894891550),(614,175926021447697),(617,314473646274736963220564008998),(622,1860056470931300383),(623,1139528367697477686),(624,1144037465621446814),(626,120960574849181),(636,1044959373129588869),(637,37480722275684918933962796),(642,2621631),(643,1135030266232430748),(651,810734802868625460),(653,1445725307562344510),(654,1616862088905768998),(655,70125372274994847371280436),(656,4612240021110173220910),(657,9003002016997144002708),(658,981902929958592674),(659,981897982156251301),(662,129757942939812),(665,21475876895),(673,7181353014),(674,140203236532439),(675,12986944728738600034321),(680,210015244730415),(681,29059178527),(691,51509329287318229683920250671667920900),(694,1139533859148005463),(696,14295695493),(697,886458763716739102561779728391),(698,93096291184408186740711444),(699,8301967182756507279505),(703,572025877991514129),(705,17181909205),(708,138554371571884),(715,14093884496543895789647),(717,139654017507534),(720,139654017630414),(721,131407076245678),(722,139654017433774),(723,1139527814586032285),(725,1121517267924459677),(733,60150848751903525773131908),(748,1148557008301703387),(751,9298258019017209462980),(757,14094969866804347600975),(760,9445881510103007060174),(761,572025879065264159),(762,1099005867595169925),(768,12282404997),(774,345768760423008260602903235024471647821979),(776,77078319285482021759746270),(779,116009349562505),(781,16711999671),(782,810734252710354996),(785,77682819061747089103364276),(786,175926021431313),(789,1720444883556851799),(791,7637744768021773295752),(793,9445746397713320378420),(795,15503892644),(798,101167352037523),(805,65894242622850079749456006),(806,77380661434358720095813794),(807,25502392427),(817,3099179116718851145732),(818,3481897),(819,1787965337157812228),(820,9003074081741430235269),(821,1751958533056086060),(822,1823994134176776196),(823,963869836059918422),(824,945855437886095507),(825,1878069770264682516),(826,12655038443398636167190),(827,3514653),(828,9408843898519966613556),(829,981897982155833478),(832,8264708851355110244382),(833,3481873),(834,1769972931565568044),(837,1067476821644779680),(838,3318043),(839,247725469376684054),(840,169328750534676),(841,123709689569486),(842,136351522299956),(843,3547421),(844,3383583),(845,54407417811802043449770015),(847,3318049),(850,3252519),(853,3449129),(854,1396163716931960863),(855,3547433),(856,1139528365549494324),(857,14352044320389790793794),(858,1783483730447679532),(859,6641530494604741607441),(860,1819512527466643500),(861,1148554809278431392),(862,12752183477),(863,14942340130748496445506),(865,1044958822903455880),(866,169882936098908),(869,3547445),(870,12080611380),(872,1878069770264682532),(874,1153060607123661005),(875,3547447),(877,828762948898234525),(878,176478595891208),(879,1134987379641188476),(885,3547457),(886,8302034753246813462673),(887,1144031961552789589),(888,8523409190179820552351),(890,3252569),(891,3318087),(892,33550864654078496276004868),(893,15385134050510213890067),(894,3318097),(895,14610298737421724516418),(896,3318111),(897,14765695186),(898,25569468520),(901,129757942939685),(902,2097401),(903,3514709),(904,17114800353),(905,3383639),(906,9445872513349314060436),(907,127558516908165),(908,563009333223464977),(909,14765695109),(910,1134987379439861884),(911,69827377815607),(912,963850593599782998),(914,68010121088617062100770900),(915,10921193148948415307831),(916,819735405523927094),(917,21475631121),(918,88518807060542),(919,572023680109109265),(921,3514721),(922,1008886589873487968),(924,810728206269186100),(925,100067639189659),(926,3383655),(928,69823768085966836678950964),(929,3481959),(931,37480722203628425615786028),(932,21475090449),(933,119861063303365),(936,1013431975707672717),(937,3481969),(938,14020484870503035732093),(940,1860053722890649650),(941,8121024544),(942,391843407708028959),(943,572023680109117471),(946,495455339551670342),(947,208915598696540),(951,9335065928322052685958),(952,6247244621162274576897000062631940),(954,959367336615452819),(955,762603103169222970812622077958),(956,1441221706256932881),(958,14130701413602044952646),(960,51509734987502575441508606129532452868),(961,1117012568181407864),(964,9371959419221404950654),(965,572025878461775927),(971,75262458138343817121333300),(976,12282405030),(981,1139534415213011092),(982,1044952223619121284),(985,4685959440663499431974),(986,563000534513221652),(991,136901277696052),(996,139104932864183),(997,14698602655),(1000,981901280825409620),(1001,711649014467035166),(1007,1135008823070654518),(1011,75566055071188231870718099),(1013,1153045214430617760),(1015,562996686222524445),(1016,1745043),(1017,765085332285319247030309634092),(1018,626473225859519980254772060317),(1019,999918978473754786),(1020,1148541614467727558),(1022,123705862897680),(1024,1720444884832075831),(1025,139654017433791),(1026,1711537191580508205),(1027,207266330877997),(1028,169328347815956),(1029,7563885733582201782407),(1031,1720497661725851751),(1033,1153045213960446097),(1034,604186074133542064869787336884),(1037,1751958533391613983),(1043,1720444882952634415),(1047,1044962122311065735),(1048,14610298719827860504613),(1059,14899962071),(1061,544992733207896084),(1066,7305658338148032249991),(1067,1035926878865449012),(1070,1116972980930379896),(1071,1040453574143000708),(1072,1396163716932083743),(1073,86321663098964),(1074,544992733207715869),(1086,1783483730783207455),(1092,88517128732700),(1097,911161349451803100959029608476),(1102,12080947341),(1103,115460348701911729182859374),(1104,10921328276182515122184),(1111,175925551685661),(1112,123159665344633),(1113,123159664599125),(1114,1720444885033271358),(1115,2039989),(1116,6383316631413488566420),(1117,117110337872032),(1119,113260906021007),(1120,3383607),(1121,3416445),(1122,14056855885013754445856),(1123,131401304367238),(1124,1720444884832018494),(1126,544759509646406076895413289100),(1128,1396149973036736534),(1130,1148557009912430812),(1132,3383679),(1133,572025878327517215),(1134,3547198),(1135,15101255887),(1136,13208364209916567142455),(1137,38388006945228844958449744),(1138,981885336094474395),(1139,123707407458440),(1140,3416349),(1143,6715317457704702353462),(1145,9408979025203170083004),(1147,123705729646728),(1148,140204713124072),(1150,968365188880334983),(1151,1391668913867513909),(1152,1148519072331514015),(1154,3416405),(1155,1044962122311327910),(1156,2531390),(1157,139104932864184),(1158,123709488251039),(1159,114362498449541),(1160,954862087519248519),(1161,14899929223),(1162,140202162249863),(1165,140202833797255),(1166,3137857),(1167,1013431976714698897),(1168,2629943),(1169,571987392601571360),(1170,855771350912155790),(1172,81919253839900),(1173,120960574922900),(1174,999886538988011662),(1178,4058752127207566000183),(1179,136905640345652),(1180,140202162569375),(1182,262470492037476332793191841836),(1184,968383332164452484),(1186,421967749342159458715783104809592705564676),(1187,17181909173),(1188,67103426624814251013980302),(1189,93091199117336788429078534),(1190,1396163716931960851),(1191,13221953669),(1192,140202162667679),(1193,87421711712392),(1195,127557107761288),(1196,3416373),(1197,16980582625),(1198,14430126215),(1199,9335097460668551823492),(1200,1396172513494884405),(1201,101167217770643),(1203,1139534415078654100),(1204,88521222914078),(1206,3088705),(1207,21542936680),(1208,66527433310240),(1209,123709756727431),(1210,9003056067342384005256),(1211,123705595429000),(1212,123709488152735),(1213,1720444885033345086),(1215,9335052421375286984858),(1216,1153061707440586911),(1217,108207052178212438181470246),(1218,139102919499972),(1220,1148554810553598177),(1221,12349341831),(1222,1711437685778554909),(1223,117111746961556),(1224,169330361147412),(1225,9003056067341779640453),(1226,4686035995256873697318),(1227,176475173437460),(1228,3407904),(1229,29140413841428),(1230,3407993),(1231,1711436586065600545),(1232,10738630801),(1233,4686035998005652791334),(1234,162738794725414),(1235,136901613240372),(1236,1121512867863625782),(1237,1396185707164614694),(1238,3121473),(1239,572025878327312416),(1240,175930383532063),(1241,2531625),(1242,101165808459909),(1243,468408448657391624),(1244,2433056),(1245,175930384064543),(1247,1144031963700273247),(1248,9298258019017209512132),(1250,122060220784775),(1251,169328482099236),(1252,140200014946463),(1253,1139531116677685405),(1254,9408965504507206557855),(1255,1139544861714432205),(1257,1396149973036736550),(1261,175928370454559),(1262,1396185707164639270),(1263,169328482099220),(1264,711654512695975969),(1265,279252317310844960),(1266,279252317310812180),(1267,176480005865580),(1268,68727664902176),(1269,208915598884909),(1270,101167217770653),(1271,1720444884831887391),(1272,9002857885867559002276),(1273,138001461469350),(1274,77380661294707545201705119),(1276,13614134027244725207072),(1278,29140413874208),(1279,572008833883742228),(1280,1720444882952634419),(1281,13909417040410885677094),(1282,1153061709319880894),(1283,1396146124611698710),(1286,9408965508355497320607),(1287,279253417023815712),(1288,37782953658532082238308398),(1289,169333045501972),(1290,1927609366165757972),(1292,139102516822173),(1293,3136225744847934586909),(1295,12349243425),(1296,1396146124611698719),(1297,9408668240540769550498),(1298,14899929301),(1300,139654017376430),(1301,170980568129567),(1302,16712007861),(1304,1720444885033271351),(1305,14093884498192760496183),(1306,66527433039889),(1307,7047444454062500708488),(1308,279253416017133590),(1309,1148554806459515039),(1310,8302025743298779676831),(1311,1720444884832018526),(1312,968375087236456583),(1313,16712007863),(1314,2150128559605231334346751075393563),(1315,136904701567158),(1318,136904701427878),(1319,76473782561670216627486877),(1320,127008694296791),(1321,14430027923),(1322,9445881522747591868575),(1323,896317493198864519),(1324,117112082825397),(1325,7748194942240954539450896461873196),(1327,136905574113464),(1328,140202833797330),(1330,8486470663287348846770),(1331,101166278246535),(1332,3088446),(1333,12617996332615759978518),(1335,96723474534678689473110033),(1336,1153060607928934560),(1337,9445746393866908729503),(1338,9445746396066401747101),(1339,12349341829),(1340,16711999672),(1341,13208765030283403345958),(1343,1035944471051493460),(1344,1044962122310688903),(1346,9445872506202152796324),(1347,140202833797318),(1348,208915733127260),(1349,1711436586065502237),(1350,1135011021691650204),(1351,1711436585125978141),(1352,1333132017067810824),(1353,572017632124321824),(1354,572013783833624608),(1355,1044962121102721159),(1357,1657394489109315687),(1358,4686035992510107738141),(1360,8191183131675536392351),(1362,175928370511901),(1363,6494006103054195196039),(1365,572025877991522335),(1366,1720444885033402430),(1367,1720444885033213983),(1368,1130537662727880868),(1369,14430126287),(1370,123709689569415),(1371,262474420603587145679784525828),(1372,1153061709319749822),(1374,16846086342),(1375,139104932913377),(1376,69822679785494),(1377,8302034753246813479069),(1379,77078171589914098054824056),(1380,13208337187768711561271),(1381,936862535100989575),(1382,968387732627292295),(1383,139102651064477),(1384,13208440771110232670278),(1385,3547168),(1386,1396163716932059143),(1388,14765711573),(1389,25503432811),(1391,208915598762076),(1392,208915598639163),(1394,13909417045911195402295),(1396,9298163434072474353694),(1397,1396220891536703526),(1398,1013429776952729733),(1400,63473212927221098099327446318045315116),(1401,15973802199),(1402,21475074065),(1404,14429184071),(1405,210015244632123),(1408,299613529878668488579364323334),(1409,1819512527802261548),(1410,1333122666856636423),(1411,981902380337037398),(1412,1148548762098712766),(1413,9335169515514481582200),(1414,981897982156128310),(1417,163281168146468),(1418,122060220457095),(1419,9150598493085333971064),(1420,8228216247351033626654),(1421,15237582613717973393446),(1422,991264),(1425,8560329703775375245478),(1426,9297978721614351212598),(1427,1135026966690889852),(1428,8560298169780749336712),(1429,68726725247008),(1430,68725651120160),(1431,15503966423),(1432,1044949476047986823),(1433,8560329705973257519238),(1434,127557309087877),(1436,140752589545631),(1437,463904850170871830),(1440,12987449133546267705376),(1442,572017632325402655),(1444,139654017458350),(1445,1153045214564942029),(1448,140202431144134),(1450,65894242622850078675615876),(1451,67102983767833649421090950),(1452,8302021209459294101648),(1454,66527433596957),(1456,1121513419298078868),(1457,15503909011),(1458,101167217770629),(1460,140204444491960),(1462,14430150791),(1463,828750302903672965),(1464,1319033),(1465,1657384043480358929),(1467,2039992),(1468,128107534762121),(1469,101165741252743),(1470,1720444883556876350),(1471,8264943077023539789887),(1473,136905037242564),(1474,14430150854),(1475,14765695124),(1476,2576128491667288936085707345477676),(1477,136905171460193),(1478,1098999269787607236),(1481,1135030815786934396),(1482,1126036811544150194),(1484,1148545463832297679),(1485,9003074085040837525676),(1486,140754200461543),(1487,16711999669),(1488,10671521937),(1489,9408979012007554154656),(1490,123709487833223),(1492,17181909223),(1495,86871083065377),(1496,12349341705),(1500,1013431976714305681),(1501,1013431976714281105),(1502,10738704517),(1503,1116979029250982008),(1504,1035947774888738918),(1505,25233924199),(1506,76776087821558519753834656),(1507,1098979476296196244),(1509,981897982156111924),(1510,117112082899092),(1512,16040902799),(1513,138551150149807),(1515,71635791567149200395419796),(1516,671102871911456821),(1517,1116992775226917012),(1520,1387155418031472669),(1521,3080313),(1522,1044962120297414791),(1524,20871848040),(1525,3375166),(1526,86441664369572614550798343),(1528,27649843304),(1529,77078245408419437031456927),(1530,10738630791),(1531,262463237929061735117369688068),(1532,9371954918371362455710),(1533,14295400595),(1534,87970863521925),(1535,87971467501701),(1538,17114833145),(1539,10738630665),(1542,15503909077),(1543,123709488226439),(1544,123709488275615),(1545,572023680109109277),(1546,544992733677477917),(1547,21475876919),(1548,229251731570708),(1551,19932323944),(1554,628940642682585683704784609415),(1555,175926021447709),(1556,7342533810797430243462),(1557,1008892638194090080),(1558,4848065414793214095374974354342030),(1559,1139534415213011140),(1563,127557308653639),(1565,76473782561670216291819677),(1566,123705862881296),(1567,9371648620262064889941),(1568,1657381844389855279),(1569,1720444884831682607),(1571,14906680755346102788202),(1572,123707407458452),(1573,136349240860792),(1574,10805518440),(1575,140202833797333),(1576,1013422629388877957),(1578,2547774),(1579,208915733127276),(1580,572025879065452597),(1582,231454177280036),(1584,69827377815614),(1587,169328750534692),(1588,487301963811353673864000347711182460829700),(1590,1720444885033345118),(1591,4686036011203080994878),(1592,9150598491985956544632),(1594,1819524075560099884),(1596,9150598490336890331256),(1597,127557309087879),(1598,547232367410432300073654222983),(1599,13208440781555660283974),(1600,9445872497402972487837),(1601,138554371514540),(1603,1044962122310926447),(1604,1013431426018943123),(1605,9150598471093557911672),(1606,9408956494009484279928),(1608,21475876911),(1609,8560325195776425787526),(1610,77078245408419437501218975),(1612,9150598490336890830968),(1613,824256600089084063),(1614,69822679785492),(1616,9335169517714511872120),(1619,1720444883556876319),(1620,9335174024054931456054),(1622,1396185710385881141),(1623,4685936917165052977205),(1624,130870130980293950138646534),(1625,103915929772164),(1629,15237582619218283315238),(1632,9003074085040837525681),(1633,9445881522747927412910),(1635,7674620241769743351944),(1636,9187514477237704564838),(1637,136901479891080),(1638,1153060609606656157),(1639,9187298273665976377398),(1641,1153045214430625949),(1642,860291444757594268),(1643,1387155418165714973),(1646,1148545463831945391),(1648,139101979517073),(1651,169328347856941),(1656,1099005867595137157),(1657,123709958094993),(1658,1657394489981763687),(1659,136905574121655),(1662,162734633435172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610718 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11262da8be91355 0x2bb2195c55f0655 0x6d466545298126 0xc0c4d68a888a97) (w 0x13042ec45bf85ba 0x3260e580c88bb3 0x15da0e5c5db139d 0x196438a4577836e)) (q (w 0x84e32c82128c0f 0xd7a305c5e30cd1 0x6dc10e435f8bae 0x32e2ee80ca843b) (w 0x13ea11fc3d9047d 0xf6c3a044fb8ad2 0x191e00589f48bbb 0x188a120c5e30481))) (q (q (w 0x14640e8461f8c3e 0x9ee5e3827a83a3 0xe2203cc5e100f1 0x65c03a43898baa) (w 0x4ee036813a80eb 0x2e405882450149 0x22c1168172814b 0x614045422d913a)) (q (w 0x2c177408b838e 0x9161068a8c830b 0x12c462b85511421 0x1d8c46185f9096a) (w 0x1852258c76111b2 0xd8221bc5fb086e 0x4e41a0859f1692 0x168c04341398ac6)))) (q (q (q (w 0x17d2108c211042e 0x158448345518ac2 0x204405459f8a32 0x188e16e84d28beb) (w 0x29ca334c4c71745 0x2f02107c4c9041e 0x3f443546a387be 0x29d411f46d9806a)) (q (w 0x8fe0de848b0a26 0x21ac61783231781 0x2ee2379c6d910f2 0x21e43798709897e) (w 0x1bce24581bd0db2 0xd443c848b0e11 0xf643514709837a 0x13146708bc08d47))) (q (q (w 0x122c38486a30a1a 0x1a8e01a8879037a 0x1bcc1ec84c50a19 0x122c11f8659112a) (w 0x204a11fc6a3037a 0x21e407e88950cb2 0x8fe351886b047e 0x143c5e084451431)) (q (w 0x225432c848b0fd6 0x21e401a886b0db2 0x1a8e1ea8bc0888b 0x1b5422284ff022a) (w 0x21ac36c88950cb2 0x84a08ac879006a 0x196408a851302ca 0x21ac36c88950916))))) (q (q (q (q (w 0x22543038879006a 0x21e401a86d910d6 0x5960bd8bc0822b 0x84e32c848b19a5) (w 0x122c10983db02c9 0x84e08a86590532 0x674171851b1361 0x2d2c24f84c90fb6)) (q (w 0x122c2fb86031132 0x333408a823f0f3e 0x454245829902ca 0x84c09f889482cb) (w 0x1e7c0ce86551132 0x1432222c165047e 0x1f6c0d889cb0d46 0x6c608a848b088a))) (q (q (w 0x6c426284bf1781 0x67409f41b1822a 0x225408a84c90fb6 0x59432a88990426) (w 0x4208ac23f0f3e 0x45608a81b10376 0x1d8425888d918d9 0x4fe63085e905ae)) (q (w 0xbca0b2c2e3049d 0x14420d8c4d5035a 0x1f12109c50f071e 0x95c0ca81bb1436) (w 0x93e12b89e4847f 0x2e4a056c0ad0141 0x29dc38e44458126 0xa944c587e70963)))) (q (q (q (w 0x13744f788410bee 0x1e9426686e111b2 0x13f428183db07c2 0x1c3432b88ab0a12) (w 0x12dc20983d51102 0x195c45584451102 0x262c25844138e1a 0x34c64e4445854a)) (q (w 0x2d64455871d17ea 0x4d400d44b19082 0x12c40038a7716ae 0x2e4c1f08b59088a) (w 0x142427e84e90cae 0x104c3f183d50e1a 0x7453380ac826b 0x332c550829f0322))) (q (q (w 0xb8c42087e3054a 0x195c45582d105ba 0x1c3428484fd0a06 0x29dc07186de803b) (w 0x2b6153811f0236 0x7409a841381f6 0x23a00ec70d0a12 0x16340f587b30af2)) (q (w 0xd2438e408f8ab2 0x2ef408c836901c2 0x274644822c826b 0x1c7422683570682) (w 0x33c409a80690226 0x17545bb85190036 0x8fc145826d003a 0x195c455856505ba)))))) (q (q (q (q (q (w 0x23a00ec4e90e1a 0x225c4b086d30baa 0x22ac16e8565003a 0x76237870d0cae) (w 0x2c542c681651101 0x65428088970fc6 0x14453381fb11ce 0xa7407180f30e3a)) (q (w 0x195c455826104f6 0x3ec15389370e1a 0x2e7c44b4135803a 0x1b84460873d020e) (w 0x7407d81950612 0x22ac09a884105ba 0x74209870d0cae 0x8b42e5852a803b))) (q (q (w 0x3c4242840f0116 0xa9c00d85ed0376 0x7443985d706be 0x2a6a00ec4e90e1a) (w 0x4429241078ab2 0xfc423a8702826b 0x17a44b6837e83f7 0x7421688a6847f)) (q (w 0x3cc071871c86bf 0xd7c215888c881f 0x104e03786de86bf 0xd92222c43110e5) (w 0x178428c86370652 0x11be217888c86cb 0x6fc4d044b1914e 0xb6c4b786250f4a)))) (q (q (q (w 0x28d226ec7df0aba 0x13f615388a70aba 0x13f43e284850a45 0x6d42f280f71022) (w 0x13f45d087a489fb 0x3dc26e44fd81ee 0x13f43f1801d114e 0x223422584850f8a)) (q (w 0x157408787c489bb 0x112c242801d114e 0x3dc62444fd911a 0x1f8a26ec4dd111a) (w 0x133226ec4dd09fa 0x4c40b144fd92de 0x17941f98671027a 0x13a407b81190826))) (q (q (w 0x26843d2416389ba 0x58c3f182db047e 0x1f7c15388a70aba 0x58e26e80f71176) (w 0x3dc08e80eb0825 0xa9c5b888a681d7 0x16ea075c16301d6 0x58e13080f301c6)) (q (w 0x223411fc0eb0889 0x1116572889687e7 0x162c44b82250875 0x280c31f81e303d6) (w 0x23641a38427093e 0x1f7c16e85e90ec2 0x21cc1af88811316 0x1376455855d01d6))))) (q (q (q (q (w 0x225c21d83450449 0x18fc0f181eb0b16 0x8963b088d91406 0x109c19a83450889) (w 0xd7c4408225093e 0x3ac439855d0bd2 0x46a112c8ab05ba 0x137420782250fbe)) (q (w 0x11161fb8a60844b 0x104c48d840f0231 0x220411283f3088a 0x896075887306be) (w 0x2b611280ad114d 0x22aa112c8b7114d 0xfce3f181950ebe 0x269211fc23f0449))) (q (q (w 0x1574396440f8d5e 0x1f8c16d8225015a 0x137616d84fc8827 0x8fc44681b50825) (w 0x58c13d4413815a 0x170420988410fbe 0x6d41f98a61150e 0x2204408823f111a)) (q (w 0x2b4075887306be 0x1102056c2250aba 0x3ae218881d02b2 0x1d4c2d6823b0605) (w 0x1db43b483d30dd6 0x1acc3838be30d6e 0x18642fd857b0a42 0x20a440c88250c2a)))) (q (q (q (w 0xe8c3828821005e 0x20740a4844f0942 0x20840178829092e 0x2bd46798792844b) (w 0x8ee2f4876d0dd6 0x2cc211fc0eb1041 0x79c29e43f38692 0x56440e44138b22)) (q (w 0x11b42df444188be 0x13f632e85ee8943 0xbc410844101f5 0x13fe3998b408883) (w 0x159419286e906c2 0x110401788210612 0x136c3e681a105b6 0x127c01788210cf2))) (q (q (w 0x127c220878a86c3 0x1efc07d8361105a 0x1ba427f836a86c3 0xc242b2832500ba) (w 0x208c2ac81eb136e 0xc3440b82db068a 0x19e41b0849f0882 0x208426d87cd0342)) (q (w 0x1c46144361805e 0x1e5c5bb44ff868e 0x3ec24f8361105a 0x13fc21343618882) (w 0x149419689748883 0x172c1fb86170636 0x109c1a38423108e 0x15942ea83610fd2))))))) (q (q (q (q (q (q (w 0xdac0a7807886c3 0xfa20a7c5650652 0x27042ef82310722 0x1ce21f4c09d1706) (w 0x53c034806f17f6 0x2084215881d1252 0x53e1b0881f005e 0x2dda1b0c2dd1549)) (q (w 0xbc410814f094a 0x1cec2e8402f81f6 0x294c28f40cf819e 0x131421340fb8bba) (w 0x145c45a414f8696 0x18ca252c49f0992 0x129432d87af0376 0x2f8c3b088d9092e))) (q (q (w 0x20b40ac881d0aba 0x8f4415802f1052 0xf0436144a59042 0x15fc63787930aaa) (w 0x10b440e84b705c6 0x1f321e0c02f1052 0x20ac41683c1073a 0x20a4216881d047a)) (q (w 0x2084252881f005e 0x3ae017882901d6 0x1ac415a85e1080d 0x14642b0802f1052) (w 0xabe2c282ae873b 0xd142b080fb047d 0xe74003802f1052 0x3ec3f4885e81f7)))) (q (q (q (w 0x131c11f40fb873a 0x20a41ce80eb01f6 0x24c09a40eb805e 0x3ee2638a870376) (w 0x125c3d784311042 0x3ac0fc82b50fd2 0x1b3401783fd1052 0x11f457c8b7c873b)) (q (w 0x3ac41183c191b2 0xe744168bf105c6 0xff407581f9056a 0x20a21cec02f1052) (w 0x101e411802f1786 0x215c23e82d10289 0x171c19a8bf3105a 0x243426481b512f2))) (q (q (w 0x208c01788290aae 0x1d841e1873d01d6 0x3ac41482b5080e 0xe743e6802f07fa) (w 0xbc11f8828828b 0x121411287ae856b 0x514381881c873b 0x13a407581f9073a)) (q (w 0x564358882b056a 0xbc4148145103a 0x1f342678bf282b3 0x1d6c41681950332) (w 0x206430e87af027e 0x20ac40f85c71046 0x20740ac83ef0d62 0x20a407581f9028a))))) (q (q (q (q (w 0xbc414823f005e 0x4fe16c866a81d7 0xad20a2c56106c9 0xf5415a409f813e) (w 0x56412e8bca82b3 0xbc414881f085a 0x1bb20acc2b507b6 0x73c34d423f890a)) (q (w 0x10b440e80eb102e 0xbc41482b5103e 0x27c3e683230aba 0x207c216881d099e) (w 0x27e15a802f1052 0x8ea0e7c02f0d29 0x8fc3d781cf044a 0x10b440e84e9013e))) (q (q (w 0x1ac441582b5103e 0x27e0ac802f1052 0x13743e684cf1585 0x1bac57a87af090a) (w 0x3ac40b85e90eda 0xad440f842d103a 0x1e4c0ac802f1052 0x27e41681cf013e)) (q (w 0xad20acc37b0be1 0x4d454342258376 0x1fa4112823b908e 0x20b404f82b5098e) (w 0x125c1a281f8844b 0xbc414823d1056 0x20b404f8c4f103a 0x109c11287af056a)))) (q (q (q (w 0xad4416809f098e 0x7e63758c16813f 0x73c2f482258eda 0x20a404f80eb102e) (w 0x121c583402f805e 0x132c583409f88ee 0x112426940eb8982 0x4a0e7c2dd03d6)) (q (w 0x21ca11ec97302ae 0x6c5ce423f88c2 0x9ea12ec4e914be 0x198a15ac5c10546) (w 0xadc0138101020a 0xb6c12b89e313ca 0xc8e26b8ac6856f 0x21ca1b2cc7f147d))) (q (q (w 0xdba1cec88106be 0x14ba1b7cb63068a 0x1a418e43c38aaa 0x211a203cbbd0232) (w 0x11b4362444989a2 0x1296070831c892f 0xc7227fc4811255 0x14065b289631316)) (q (w 0x9a45b183f714c9 0x140e4c58a77063a 0xd8a284c25b0df5 0x315a02cc05900a2) (w 0x10b443a45178e0a 0x10b43db451f9106 0x10b43e845238f72 0x14414f45d1960e)))))) (q (q (q (q (q (w 0x21e4216886a8bbb 0x117c23387b68bbf 0x17be36c88788bcb 0x16222b6c56d10ed) (w 0x175404e852b065e 0x17c60f0855f0a32 0x22e4295823517ad 0x20d42158832846b)) (q (w 0xabe1578b0c8bef 0xabc1ba83291381 0xe6c27c42af8a32 0xabc5cd85f10b12) (w 0x175432e82810bee 0x20dc2af85191752 0x22c116852a855f 0x8b60dd848501e2))) (q (q (w 0x28a45a48c7b03f9 0x157c28c812703a2 0x5ba0e8cba90cae 0xe6c34584e70c1a) (w 0x71c2c4837106ea 0x7441068bd31736 0x195c00d81bb045a 0x14642ea82af09d2)) (q (w 0x5be53c8ba90abe 0x29e40b7826d134d 0x8b64f3830282df 0x137a0b7ca4702dd) (w 0xabe0b783fd148e 0x72c09c89851619 0x157c47c85190652 0x2ea40b78659106e)))) (q (q (q (w 0x2e6a09cc2af1066 0x2e6a0b7c5a5041a 0x186c09c42af8b12 0xbce26a82f28273) (w 0x3214cc6590531 0x16d460c43318662 0x121618589e90dc6 0x223227cc5b50c25)) (q (w 0xd443b401d803a 0x17c61ef85128b4b 0x9ca2fbc1990fdd 0x14a428644f989f2) (w 0xd43dc45298992 0x2d241b4461b8f6e 0x2934226824b00a2 0x187628c81390516))) (q (q (w 0x62a319c9df0271 0x74412e82510c1a 0xb442ea85190656 0x21843f281b50606) (w 0x2304371842b111e 0xff431986c112b2 0x2e7c0178883006a 0x320a12ec1390516)) (q (w 0x74404e852b041a 0x9c40e985d50a32 0x158c09c82570516 0xabc18b8168813b) (w 0x18340e8823517a6 0x14640dd81390516 0x230443087e50baa 0x220c2b1809d0d82))))) (q (q (q (q (w 0x1bbc4478139005e 0x2e7c12e80d30602 0x2761fe8883006a 0x5a609c828b148d) (w 0xec31b409d813a 0xc6a04ec09d10ea 0x74608c8bff00ca 0x217a11ac5d71719)) (q (w 0x33c0c9425d89b6 0xa3c024813a8603 0x2c8a09dc2570522 0x21a218bc9dd03c6) (w 0x28a430e45a58b4a 0x146409c828b024e 0xb7404e41278abe 0x195c5d445d78272))) (q (q (w 0x1c5ff88c68c1b 0x33a12ec25d0322 0x30ac5de818f0f5a 0xa2c2ea85190abe) (w 0x6c404846338272 0x25a412e8633069e 0xcac00d86430c82 0x18d41368a790502)) (q (w 0xba12ec6530fb2 0xb6c5d4825d173e 0x4e416885d70c1a 0x291c43b434f8016) (w 0xc0c37088c110c2 0x2ea4195864504ba 0xa2c53c82a7005e 0xd3c00586350272)))) (q (q (q (w 0xcae4a3802e84bb 0x974307865d1751 0x18ce516802e8baf 0xcc404885811705) (w 0xc5c1a5884710be 0x157c09c8a2d005e 0x78c643863e862f 0x2b044ee841b0cc7)) (q (w 0x27409c8a2d005e 0x277220dc55f0a32 0xc5c017849f0cc6 0x157c20d8877145a) (w 0x2364460809d0a32 0x7409c83030dc2 0xd3c005825d0bae 0x5c142820284bb))) (q (q (w 0x121c241800d0026 0x164c0f48278862f 0x2564518880113ba 0x1e3405e85691182) (w 0x8b437086e30efe 0x33418188dd1582 0x327412b85f90516 0x4e453c82a7005e)) (q (w 0xd3c12e8abf003a 0xa4405e81e484f3 0xa2c06685fd13a6 0x183404e434f84ae) (w 0xfa212ec25d04f2 0x14642ea8563145a 0xfa6140832904f3 0x331c115c22b1981)))))))) (q (q (q (q (q (q (q (w 0x157c0388a2d0172 0x106e0d985d50a32 0x175451681c702f9 0x106c0bec55f0a32) (w 0x2a0454b441b8c1e 0x190432283008baf 0xa2c31b865d0c86 0x2e2c28c84e90272)) (q (w 0x28b42ea8b9d04ba 0x19140c945fd8abe 0x149c04e813d09aa 0x2e0c46c83251466) (w 0x78413882310d82 0x17f41a0831903a6 0x95c2eb8b33118e 0xa2c5ce8a2d005e))) (q (q (w 0x1754307800b0272 0x9745c5855f0a32 0x8c619683be827b 0x4f40038b330682) (w 0x4e414585190abe 0x2b545fb413d8836 0xa2c06686d711ba 0x154180434184ae)) (q (w 0x113432186410c8a 0xca41a9865d149a 0xed413c8b9d145a 0x175428c855f1716) (w 0x13a409c828b027a 0x2a9a09ec60f04ba 0xd245268b290372 0xc062af85191502)))) (q (q (q (w 0x14ac0e986d11331 0x2b4c3bf86190af2 0x1f9c059844f175e 0xc740c3835306ae) (w 0xabc1158301089a 0x190413c8325065a 0x9401782810c86 0x297c0be8a2d0cba)) (q (w 0x13a409c828b173a 0x157c28c85d50c1e 0x2ce09e825d1716 0x63c3dc81950fdd) (w 0x219c1928b070362 0xfa432280cf04f2 0x197432186410502 0x183c274828b173a))) (q (q (w 0x2e2c28c85d50272 0x1f5c5cf802f04ba 0x15e4116413d8166 0x754460852b069e) (w 0x279437081d303ae 0xb6c0d0830313c6 0x2e7c0178257027a 0x21ec2ea85190abe)) (q (w 0x2ce12e81390166 0x2ca09ec2a713d9 0xd3c30a40b382d2 0x27944f18027165a) (w 0x2b6c37088c104ae 0x183c18286e31186 0x5f4233838082fb 0x278c01380bd020a))))) (q (q (q (q (w 0x68412b82db13ca 0xfa41ce40bd85f6 0x5a42af80b311f2 0x5f63bc879882d3) (w 0x14642ea8a2d02dd 0xe24101416f8abe 0x72c32e4187964e 0x2ea430e83bb030e)) (q (w 0xa2c28c8b8b148e 0x2cc12e84e90272 0x5a42b18a2d0ac6 0xca41c489c0830f) (w 0x2a4a0d8c5d506ea 0x13844928ba104ea 0x2e544bf826b093e 0x162c04e82dd09d2))) (q (q (w 0x1814067880314be 0x5bc31081390516 0x85c2ea8b9d06f6 0x6c41ce812704a2) (w 0x61c28c855f145a 0x9745c581690166 0x5c40d7861a824f 0x154401b81d3113a)) (q (w 0x188409383f90636 0x18140b7861f019e 0xbc12b81b1073a 0x2e7430e8a2d0692) (w 0xb74059800b0516 0xdec0b4809d0272 0x157c28c85d5030e 0xa2c523825d1716)))) (q (q (q (w 0x194c32640378272 0x2ce09e802e813b 0x192a067c1b91341 0x49e1ed83d5156a) (w 0x4e61a48a8106cd 0x19ea09ec00d16a9 0x322423c81698026 0x5c0b4416f8912)) (q (w 0x61e0de85f082d3 0x61c53a829502d1 0x4c09e41af837a 0x11ec2468168827b) (w 0x1aec20e816e8363 0xb744f241bd8cae 0x7ac67e422b84ae 0x4fe169813e845b))) (q (q (w 0x28b464980070f59 0x159401b8b610c2e 0x61a128c7f10652 0x13040ac41878912) (w 0x3c44c7425d806e 0x9e619f8acc84d7 0x1e2140c4370979 0x6544c542958652)) (q (w 0x2f616d80bc855f 0x2ff2077c0ef005d 0x99401742fb8366 0xc060ce85f284cb) (w 0x1c9219fc5bd1561 0x218c5d0434f87be 0x3140b4808100ce 0xd3c0db814905d6)))))) (q (q (q (q (q (w 0x6dc1758bb90986 0xb0c01740678292 0x6de153802e818b 0xba144c289005d) (w 0x3dc01742838506 0xa1e143802e81ef 0x3fa07cc0f9005d 0x38c01740ff84da)) (q (w 0x3ce079802e81c7 0xba153c5e3005d 0x98401742a38546 0x76e0ed802e84c3) (w 0xaa20efc1df005d 0x9b40f042a984da 0xb0e163802e83c3 0xba163c9f1005d))) (q (q (w 0x272401742bd857a 0xd4e52c802e869f 0xba162c2c5005d 0x39c01743579446) (w 0xdd6225802e81cf 0x50a1c0c6db005d 0x9b4488414384da 0xbd617a802e8713)) (q (w 0x10ca1dfc601005d 0x1e8401743e984da 0x9fe13f802e87f3 0x257a20dcc8b005d) (w 0x904017441d84da 0x10ce38b802e8483 0xba21bc26d19a9 0x9b403c444b8c16)))) (q (q (q (w 0x113635e802e80f3 0x32ca23cc26d17b5 0x9ec017447b84da 0xafe13682be84f7) (w 0xba25ec26d1029 0x54017427d84fa 0x22e136808a802b 0x512056c0ad005d)) (q (w 0x58c017414584da 0x1356280802e82c7 0xba270c66f005d 0x9b414a402f856a) (w 0x21c401b886a84db 0x47c03484e0852b 0x14642a842b58236 0x107628c8561083a))) (q (q (w 0x18ec45a83ad0975 0x23642f543ad8bf2 0x12ee3b487530ec2 0x43417282e70d71) (w 0x16002866d0d12 0x1f5a086ca670e41 0x21e2172c7d5006a 0x1a4a173c295006a)) (q (w 0x3264289450187aa 0x60e0c18c7114ea 0xdba293c4a71975 0x26321b7c345121e) (w 0x14c22a8c467118a 0x10342e580f508f6 0x230c27c440b8816 0x2c1b9440d92b2))))) (q (q (q (q (w 0x13fc5b6871b01ca 0xfbc11e831c88f7 0x5a11ec71b08f6 0x11ec0ab823d0126) (w 0x19cc3b1401787de 0x55c0b4423d8bd2 0x5c240847507de 0x11dc2438524802f)) (q (w 0x11d60ea820482af 0x2bca1afc03506bd 0xbc211447b8b36 0x13e629187c2890f) (w 0x82227fc59302fd 0x126c3f5420983aa 0xdca292c37106f6 0x23ca1b9c0ed01c2))) (q (q (w 0x3c4128455f8ba6 0x158e3fd81a70f72 0xdc43c81eb1245 0x34c3da45bd8ac6) (w 0x220403c8251089e 0x158c2de888311f2 0xca42b282570ff6 0x7ac4d1407990ce)) (q (w 0x183c31a84fc8ac7 0x13f62ea856509d2 0x7b400f825b02fd 0x2bc423a880919ce) (w 0x32442cb830b09da 0x1bac35786cb11b2 0x1db43b0838b08a6 0x156c2f48517092a)))) (q (q (q (w 0x212443d84fd10fe 0x114c508417f8bf2 0x145c24a82e105ae 0x2f8c2ae84bb14d2) (w 0x5fc43c803710fe 0x29543eb417f9092 0x277451082d11106 0x2f8436088c112c2)) (q (w 0x21e40f5865904ae 0x1ee4195838b806e 0x1f24433883512ee 0x1f5a195c6070cb2) (w 0x1d52229ca2111ee 0x271c433833303a6 0x1b3c4ac88c319ae 0xdc43c81eb08a6))) (q (q (w 0x472199c32b1102 0x23c4414475836e 0xdc43c85ed0cae 0x6ec090870d0baa) (w 0x114c19986d30f72 0xdc43c883503d6 0xc043cd408f88ea 0x2da43eb81bf1106)) (q (w 0x23c152854b0242 0xdc43c832b1102 0x8ac3e48834811f 0x2da444187ef1102) (w 0x48606981950222 0x152c44085f70fad 0x220c64e88350f92 0x84c583430196d2))))))) (q (q (q (q (q (q (w 0x220c3eb825d099e 0x149446089951442 0x220400d86c108da 0x7ac12b838b19ae) (w 0x48418082a5106a 0x34c274803710f2 0x3d427088670f72 0x1bc003808f01da)) (q (w 0x16d428e82cc800f 0x134c3a182cc811f 0x27742c680f58da6 0x7ac311412185ba) (w 0x9a40da810c8603 0xb8c14d829f0fae 0x20d41528c6105a2 0x17e42ac858d0602))) (q (q (w 0x196432b88811106 0x1c01b88790e1a 0xb6c3eb400790fe 0xa7e0cd8550821b) (w 0x21dc3bc8b1b0dc1 0xdc43c81eb000e 0x16345a2432b90fe 0x21dc43f803710f2)) (q (w 0x220a199c195000e 0x2204199838b980a 0xc44166433390fe 0x11d65bb887e88a7) (w 0xa940db80bd1069 0xccc0ca887f08ea 0x151a05ec00710ee 0x1e6c57a86e90e66)))) (q (q (q (w 0x6b43dc84670366 0x1c43b80bd0fae 0xa2416889ae8667 0x1ee4233819502fe) (w 0xa940038877035a 0x5fe05e87d710fe 0x19445e8824b1859 0x24042e4826704d2)) (q (w 0x5fc4418a3b05ee 0x1f5c43f8037054a 0x5fe199849f017a 0x11d40db84af00f1) (w 0x5fc41a8af50dc6 0x1ee4003887710fe 0x1f5c0d9879b035a 0x248c1c54079817a))) (q (q (w 0xdc43c81eb04ae 0x21fc15281b7106a 0x5fe03c8881032a 0x21e2133c30d10fd) (w 0xcce43f80370ab2 0x16dc12f833b1591 0x26dc4d5805f00c2 0x12ac460873d0666)) (q (w 0xb743bc832b0dc2 0x2124133883503d6 0x1c43b803710f2 0x1f5c0d9879b032a) (w 0x5fc2048883017a 0x18643f80791102 0x220c329870d10fd 0x20d40f5812110fe))))) (q (q (q (q (w 0x21fc01b887904ce 0x1aa4603820680f3 0xdc43c81eb00c2 0x163c29040bd90fe) (w 0x13d430c86150b5a 0xc0c18582d909e6 0x230446187530dc2 0x267a0bfc6cf0da6)) (q (w 0x1b9c2b9830b0b62 0x81c35386650e7a 0x34c0138c07128a 0x230c4ef89c719ce) (w 0x7ac030887b12b2 0x1e4440817f04ae 0xdc43c800710ee 0x10f2013c84910fe))) (q (q (w 0x30c06086bf0a42 0x2c0c365858f0af6 0x277c2d685af000a 0x13d4010804103aa) (w 0x8b406984f309de 0x1d3c05e830b040e 0xa4c01386e30d52 0x95c0bf89d303de)) (q (w 0x21e4424887b03d6 0x1c43b887f006e 0x20d2002c0791102 0x156443f8005061a) (w 0x1643f803710f2 0x140db80610569 0x3d44b0400590fe 0x189c2c4400783d6)))) (q (q (q (w 0x57c30b811c804f 0x10607b87fb0fe2 0x127418581950569 0x3c40af4061800a) (w 0x2f6154811c80f3 0x77429882370079 0x2f604380bc8183 0x30e32f89670cb5)) (q (w 0xd0c18c82a90ae1 0xca41b1836b0aca 0x3d600587f10c2e 0x9c444b85b715a1) (w 0x162429881d30da2 0x1b2c3b185e101fa 0x17a43b0873d0eda 0xe1c11184fa82ff))) (q (q (w 0x2bec2db8cf505c2 0x14ec18184950b5a 0x1bac0bf88790b1a 0x236439e876d0d96) (w 0x17a43b487530ec2 0x3f41be417f889e 0xff40bf88830076 0x4cc24c417f8bc2)) (q (w 0xb4459c89490326 0x229c46d8c610fc2 0x149a099c44f06e2 0xb4437082a103c6) (w 0x129c0d38a930616 0x1dbc248888b0f86 0x2254454858d0266 0x173c061817f10fe)))))) (q (q (q (q (q (w 0xdc419a855507e2 0x30405e8b87077a 0xde418c85e10b96 0x15841dd83430772) (w 0xca41b1836b0aca 0x171c1f787f10c2e 0xa1a061c0f50016 0x30c0ef844b004e)) (q (w 0xde418c8b870182 0x173c2f083710686 0x2c30b83630b96 0x8b2013c3290fe2) (w 0x1d6c44a883f1372 0x464298819503a6 0xfe41ba80f70736 0x15942aa85cb0bc2))) (q (q (w 0xd4402c83f1027a 0xdac2b083ef004e 0x2c30b832906c6 0x12c444040c38fe2) (w 0xb4418286e30da2 0x6540e982a90542 0xe6c08c811d0a62 0x113c202848d0902)) (q (w 0xd4402c85650b9e 0xd8c1b5856107de 0x30c00586170652 0xfc4013813d0bc2) (w 0x223207ac5cb0fe2 0x17a44f08763081a 0x3184454413392e2 0x84c0998895114e)))) (q (q (q (w 0xbbc66384e70cb6 0xa8408882d105da 0x4ce069835114ae 0x6543ad8485114d) (w 0x34c09982a9023e 0x13942bc85850b02 0xafc07a8b87097a 0x4f41a880590186)) (q (w 0x15542b28561004e 0xca42f0836b06c6 0xfbc1f885cb0b9e 0x9e3f8800b0c2e) (w 0x126202cc1a70f69 0x119c02c40c3871e 0x229c44587c300b3 0x2e1c069826d0aca))) (q (q (w 0xfc401381270186 0x22a207ac00b0fe2 0x14c42bc88e30c22 0x51444a826303a6) (w 0xf5c1d883b30f46 0x4f4453888b076a 0x13944c78251089e 0xca42f080f501e2)) (q (w 0x49c1e385cb0b8e 0x1fc41f8800b004e 0xec400640f587de 0xd9c0a1838f001b) (w 0xca407a855504da 0x1fc4005861707e2 0x11bc44040f5804e 0x24f40e98c668267))))) (q (q (q (q (w 0x15ec2c884a30a62 0x16b427b85790afa 0x21e43eb819f0b5e 0x1db4365806d085e) (w 0x1da43a9876b0e66 0x17a43b188c315be 0x5fc217879a82ff 0x14c4308803a82ff)) (q (w 0x16bc2d685790b1a 0x22145f187690ea6 0x15544a9813302fe 0xec41d989c1028a) (w 0x4f41d183b507ae 0x113c202838f0186 0x171c19485e107fa 0xf1c30b83ef0b96))) (q (q (w 0xfc40058027024e 0xee07a85e70fe2 0x9cc3bb85b70825 0x221c58041459012) (w 0x119c339417f910a 0x6cc58087bc8367 0x1d8c3b4875306ee 0x4cc1e3817f0bd2)) (q (w 0x34c2aa8561007e 0x2e1c13684e50636 0x1b4194803b0e36 0x2c013812707de) (w 0xee07a87f107e2 0xd9c0a181cb0019 0x102c065400d8b96 0x178409e81b10722)))) (q (q (q (w 0x18c2065c3f10b8e 0x1d6a07ac5e10816 0x15b43dc879b034a 0x78c02d413381fa) (w 0x1cac37286ab040a 0x27e42d641438636 0x22a20eec58d094e 0x50c06081dd017a)) (q (w 0x22543d187c3034a 0xfbc09980051116 0x172c2f0853103a6 0x3d42488405089e) (w 0x6940ee40bd8b8e 0x222c44a87a30f86 0xa8441f40c1800a 0x11c0f181eb05a2))) (q (q (w 0x23642e7858d0a4e 0x11c53788a8808f 0x16bc3ab874d0dd6 0x1444588950f46) (w 0xecc05e857905f2 0x32c1da83b707ae 0x15542b2856106b2 0x171c194803b001a)) (q (w 0x49c1e3861707de 0x1fc41f8800b004e 0x7ac0848a38801b 0xb44178883f0fc2) (w 0x6944548651010e 0x9f424887c30182 0x22544458005089e 0x774454403b8f46))))))))) (q (q (q (q (q (q (q (q (w 0xec33081a90c92 0x222c002844f078e 0x8ba01dc7a3112a 0x221444785e90b1a) (w 0x20d2023c3c7085e 0x220c151858d039e 0x106023804110f2 0x1b940e981eb18b9)) (q (w 0x1e6c1bf8531106a 0x17bc2b68621010e 0x1784330827d01fa 0x104324865105a2) (w 0xd9c2aa85610076 0xed41eb83b10766 0x3dc1c78251027a 0x9c093800d06ea))) (q (q (w 0x172c1f883ef0c2e 0x1fc4194800b0b8e 0x141c0a285ee801b 0xf1c1c7837707c6) (w 0x1d8439e876d0d96 0x9e2f487690ea6 0x21dc3dc81b31101 0xec217817e8077)) (q (w 0xd8c1a1803b8362 0x17a43b1803f004e 0x2ad45658168804f 0x1c0c19481fb0902) (w 0x2dc3f8831d00d2 0x2b2a020c5e1001a 0x17a43b1803b07ae 0xfc069806d004e)))) (q (q (q (w 0x15845f2402780d2 0x6c421f80c28077 0xd1c13c842706c6 0x1574013404780d2) (w 0xec0af8353008e 0x1fc418e804100d2 0x1e438185e1016e 0xa7a013c329001a)) (q (w 0x229c3f088a9137e 0x1c340ac888b0f86 0x66c25482aa810f 0x1f0c45387e10366) (w 0x63404380251116 0x2f600280d30222 0x2ddc5bd8661010d 0x5a421f8443017a))) (q (q (w 0xec402b81b107c6 0xec227815f06a6 0xc74020804700d2 0x1e42f080b70fe2) (w 0xe3c1e380270652 0x229a043c00d0e06 0x1f0c44581b100b2 0x7fc10b824280b3)) (q (w 0x310403a40bd941a 0x1cdc39886970ea6 0x69444d84a909ee 0x1f8405e805a80eb) (w 0x304454860300ea 0x141c1da83b70f46 0xdec1d183d70766 0x222c44a87c300b2))))) (q (q (q (q (w 0x21c1b385550aca 0x34c1a9806d078e 0x1a401d844f02be 0x1040238027000a) (w 0x178405b87f1063a 0xca400680790e06 0x15941a18058808f 0x9c023836b06c6)) (q (w 0x1fc418e80690082 0x2dc03c832906a6 0x1c0c0af80d30bc2 0x1bac57a400d801a) (w 0x11e3a385ae804f 0x1b2c0f681e71295 0x185439f877f0a82 0x1662c685f90ce6))) (q (q (w 0x27aa02dc1db050d 0x17e436587f30efe 0x1e6280850a80eb 0x209a043c0ef0235) (w 0x3e40b940b785c2 0x2a741af407d80fa 0x274c02488d0817b 0x3062b286328093)) (q (w 0x2f82054c0a90615 0x100c2dc85b3092e 0x1e2061ca150e1e 0x32e26386550bb2) (w 0x247a07ac477062d 0xdc5e040f787be 0x12fc3c140f98f06 0x6d40868308824f)))) (q (q (q (w 0xfa4316410d832a 0x2e22099c6031986 0x31b41c28afb05c2 0x1d8446c858d12f6) (w 0x17e43b188c313d6 0x50e0fa8c9a827b 0x20ca0a2c5fb059d 0x8fc3e24159964a)) (q (w 0x23bc419415f8bca 0x21d401a888282ff 0x20cc2168834831b 0x69657a87988337) (w 0x6c63cc80350f35 0x18a20d9c5e70009 0x30a0e7c6030caa 0xa8c41a40c381b6))) (q (q (w 0x162c579406180c2 0x127c5be863f110a 0xd8a0eec347084e 0xe820f6c3970722) (w 0xc3443841f58af2 0x7fe2fc8a8a83f7 0xd5a111cb630639 0xdc43c422f8546)) (q (w 0x1e8c2168798846f 0x69c00c423f8f36 0x6843d442438e6a 0x6643e94251834e) (w 0x6607980e30032 0x287c00c8a670539 0x66151819504c2 0xc7212fc2a3055d)))))) (q (q (q (q (q (w 0x97c62480f301c6 0xa7200cc2a30032 0x287a028c26100a2 0x64077825f8546) (w 0x98e5d782968033 0x9d43ce81a30f75 0x1ac01682f504fe 0xa8c0ca80f3022e)) (q (w 0x1cd2035c0190016 0x45c01780510432 0x90a017c2a301de 0x97c071805196f6) (w 0xbc3dd81a30f3a 0x6415181950fb2 0x14413a402f80d6 0xa8c07780e304a2))) (q (q (w 0xbc50f806b0032 0x21c3dd402f8546 0x6401781990342 0x148a00cc1950546) (w 0x5a2017c7b901fa 0x1ca2028c4d109ae 0x6e41548b6f16f6 0x57451b406b849a)) (q (w 0x744032892d0322 0x2ffc18c8c2500ae 0x174c04e84270846 0x2152043c24d0372) (w 0x25245868247069a 0x85c04c808100ca 0x1f403f81730e52 0x21c03582c301de)))) (q (q (q (w 0x272c0dc87ed049a 0x1f60dc85f480d7 0x1fe4e584d9161a 0x1ca2043c1b917fd) (w 0xdcc0b580870262 0x2040dc87ed00fe 0x1ac4e584d9161a 0x1fb42d384de80d7)) (q (w 0x11fc586406b80d6 0x131c075407f8926 0x3ae32b825c8133 0xb9a08bc4d91389) (w 0xdc654415d8bde 0x5ce26b8b2e82d7 0x104a04ec5d30139 0xa8c0b141d18ab2))) (q (q (w 0x85e005885e82c7 0x3102121c5db0839 0xdc664425d8ab2 0x84610d821084bf) (w 0xbf210dc1d70f01 0x156402c426784ae 0x9b6227867280b3 0x9e63288549084d)) (q (w 0xdec1b8880d0fed 0x3384191844084fb 0xb6c515896084ff 0xa7e1e484ac852f) (w 0x254448a83f70841 0x229c40683fd0576 0x3b403789528557 0xaae23082ab0f86))))) (q (q (q (q (w 0xa4c4e9804b17ed 0x49e26281268097 0x13e05c804f0169 0xce1cf80330a61) (w 0x2d644085171105 0xc7205cc45b1421 0x1292149c11f0bba 0xabe08f811b1482)) (q (w 0x2cd418e42b594ee 0x14642cd83b50bae 0xafe1a28af30ac2 0x1e72167cb630c6a) (w 0x1f642ae84dd019e 0x173c1308951106e 0x22140f1859e85cf 0x1db4357822d040a))) (q (q (w 0x74c41b855d0bd2 0xb9c14182870546 0x1f6426d86468507 0x654375830305b6) (w 0x15745f1875b0eda 0x314330822f106e 0xb0e2f387ff0586 0xa0e16182a70505)) (q (w 0x98a161cc4d0231 0x101c4d083f70432 0x1e72173cb1d032a 0xbb64b481b909ba) (w 0xbb4177c5e708f1 0x157414182e7106e 0x1db2141c00d1162 0xc942f48531081e)))) (q (q (q (w 0x172c2e0855d03c6 0x135c00981ed084a 0xd1c0348449084e 0x78410680a285cf) (w 0xc941b1853107ba 0x25644ce40a383da 0x170448a80a285db 0x135c00984250b96)) (q (w 0x23f41a38449084e 0x3b407782e700d2 0x3445882831856 0xe541fa80908147) (w 0xb6c127428392a2 0xb6c62a8a20849f 0x2ef41fb831c85cf 0x1f644b48951122a))) (q (q (w 0xc3441b81eb05ce 0x222c01b88850182 0x6aa17ec0a305f3 0x1ad434e807700be) (w 0x277c16c82d30d0a 0xc2c181820719ce 0x213437086a70d82 0x8b218bc257110e)) (q (w 0xb4c10d82711366 0x23044a6828f03de 0x7ac2ac82e7062e 0x21a441b863304ae) (w 0x221c006830d0aca 0x221417e88770292 0x28e051888b006e 0x1bfc35f810304cd))))))) (q (q (q (q (q (q (w 0x18642fd857b0207 0xb4c10d42678c2a 0xb6c62a86ac8437 0x86c11642fd83d6) (w 0x1994147894d03de 0x95c36086c71182 0x15844ab421b83d6 0x2d8c3ff843b0c2e)) (q (w 0xd1422481730122 0x3401b888b1162 0xac62ad82b0862f 0x3cc01981df0079) (w 0x185c21083270562 0xa0c2e085cb07ee 0xce3ff8951122a 0x156c01988650fb1))) (q (q (w 0xb4460a4033910a 0x18d415186810512 0xa0e41b88850ab6 0xa26442855b0eb5) (w 0x8f606d846d0479 0x1f64158c4db17e5 0x180c14481950332 0x1eec141823d111a)) (q (w 0xcc41b88850ab6 0x21a405187bb1162 0x6a019c317001a 0x15945bb870d11f2) (w 0xcc44580a30507 0x1dfc3b38ac88067 0x28e36086cb0e7a 0x162c2db8aeb0ca1)))) (q (q (q (w 0x230439e88e11592 0x29140a8428983d6 0x78c4c143178332 0x236417f889f093e) (w 0x1e7217fc58d0e7a 0x22240dc82e3099a 0xc66019888f0f76 0xc6408c81dd1855)) (q (w 0x17a43dd876d0dd6 0xb3c442855b1826 0xcc44787d905c6 0x172c4a7899283bb) (w 0x4b421385bb0b82 0x155424f82550846 0x34c4b8814113ca 0xc2c12a8996859f))) (q (q (w 0x44416782d10536 0xcc44787ff032a 0xcc41e1411181a6 0x1d8c39a80c90bd2) (w 0x2acc0c5895900ae 0x9a44728273084a 0x9542e185cd0b9e 0x3260a480d30f96)) (q (w 0xd8c2ae8a7b1109 0x24419283dd06de 0x34c13985b7072a 0x2c740d1879d05da) (w 0xb4406482a103c6 0x2212064c1110f96 0x14bc579855508fa 0x172c39a83350072))))) (q (q (q (q (w 0x4b421383890b82 0x127c2c58a250846 0x16d450081d30c76 0x324484827304ee) (w 0x1cf4019888f0292 0x223201cc0d303ba 0x50c1c787f518da 0x173c1b1849f110a)) (q (w 0xd1c489803b0b8e 0x45c048832512ba 0x1ffc01c87bb1856 0x7743e58033111e) (w 0x221417f82a30586 0x223c1ca859b15e6 0xe60ee855d0066 0xe601c876117c5))) (q (q (w 0xe601c848f0f0d 0xe401dc00d1161 0x2465b182be8073 0x17a43b083c1110a) (w 0xe441b82dd0aba 0xe601d8033111e 0x46408f82a901e5 0xdc2ac88848193)) (q (w 0x18ca088c0391116 0x290c41b82dd000e 0xcc447858d0aca 0xe44458037110a) (w 0x163418040078222 0x4461e086e08073 0x32ba08bc069000d 0x2de42118633093e)))) (q (q (q (w 0x1cd45b1888507ee 0xb7408b800700de 0x2a420a1c033111e 0x50c445855b183e) (w 0x1cd45b1888500ba 0x50e08b800700de 0x81c0f18b7f0605 0x17a43b686eb0d5e)) (q (w 0x2d8c442805d0ab6 0x20dc1348033111e 0x1c03787350286 0x91c100418b822e) (w 0xa940eec63d0536 0x20dc134818b1116 0x1bc39a8b630286 0x77208bc117000e))) (q (q (w 0x2224059414384d2 0x15fc25081f10f76 0xc34434879d106e 0x223c426800d00e2) (w 0x221443b80070066 0x45c01d888b006e 0x223400685a4800f 0x1d2003c117000e)) (q (w 0x7ac090403b8b1a 0x58c24340758ab2 0x32c0ab8a868167 0xba44b041218016) (w 0x22ac44b88410fc6 0x62e071827a82c7 0x77626d82f70789 0x1e543e7807f00d5)))))) (q (q (q (q (q (w 0xfdc10c407f8f62 0x86608a87bc83e3 0x5a2123c57b0621 0x5a213dc3df07b2) (w 0x245423c844906e6 0x5a2161c00b072a 0xca167c3950892 0x140451e42e98862)) (q (w 0xbfe11e87b085db 0x82a180c0930a01 0x82e34882730472 0x2c26380b3150d) (w 0x179c54784f88167 0x6ec28085128473 0xb0e0d682c28633 0x109c2e383350511))) (q (q (w 0x92c100431b8846 0x52e0a586510542 0x108c2e385cf0a0a 0xc9e2638323950e) (w 0x6ec4ef80d30235 0x20e41548cd70f7a 0x2ae2193c5e7064e 0xa82195c6550a0a)) (q (w 0x162c2d485790302 0x19546618a050496 0x156c19584cb01ea 0x8020c0c5050bbe) (w 0x48442042018492 0xc72124c4c70646 0xaa417f898b136a 0x173c0a5424b8bce)))) (q (q (q (w 0x108c54385c705ff 0xc2c16881950496 0x11142ae84c70606 0x1db437582e90492) (w 0xc9a124c55d0bd2 0x1d8437586cb0636 0x157412485e90eda 0x2842124c2e9098e)) (q (w 0x113c0b786190746 0xb543a4823f19e6 0x92e18185e705be 0x63c0698131080d) (w 0x21ec12587d70416 0x1cf43b188c30d96 0xc0c16888070ec2 0x156c2f4876d0dd6))) (q (q (w 0x2040fa420b8376 0x1d24188823f0b52 0x14041c1832505aa 0x130404c816f0fae) (w 0x51410584cb099e 0x12bc40383030a46 0x179c0cd8181073a 0x1bac216806d0c6a)) (q (w 0x1d4c3b188c30eda 0x177c2ad85e90ed2 0x2ec20c0c24905d2 0xa2c548810d0552) (w 0x1db437586af0302 0x9242ef855b0bd2 0x6062f3842d05d2 0x23720fac0770ee1))))) (q (q (q (q (w 0x9e4150420b85b6 0xba42a281808493 0x9e65828a068497 0xb5628c85610395) (w 0x17442ed8581039d 0x73e20a80f50bb2 0x1c404c80810149 0x5bc11f83e11776)) (q (w 0x1d6c2918195033a 0x15845cc882f047a 0xe742ae85e702ea 0x10b417481cf0a32) (w 0xc720bac1810496 0x1c406383690462 0x20bc0508ba107c2 0x6442b08cdd1732))) (q (q (w 0x133c0da82f7031e 0xba428c81750fae 0x31e0c0824b085a 0x79435a827903e9) (w 0x1b2c46e82d305b2 0x1db440386d70d5e 0x212c5f180d701ba 0x73c1ce80c70336)) (q (w 0x21ec424855d0302 0x31e125842d05d2 0xc0c0ca82d11929 0xea41e941758616) (w 0x73e0fb87b08303 0x7d60778445080d 0x2f8c3b686eb039e 0x6ec06382e90166)))) (q (q (q (w 0x2f8c3b686eb039e 0x73e06382e90166 0x6d44a0806f0191 0x179c0e787cf12f2) (w 0xba405984450016 0x7d417441cf818e 0x31440b441f5818e 0xd14528817300de)) (q (w 0xc6c3de41f7842e 0x17a43b082db182a 0x7d40fb82318aba 0x7d60e782e9098e) (w 0x7d40dd8b2f0461 0x7d60e782e9098e 0xa1c46689cd0579 0xd2c016802902de))) (q (q (w 0x4642e385c10b9e 0xc745308449084e 0x111426380ef075e 0x1f6c2e381748053) (w 0x1d84263831b14c2 0x15742f4876d0dd6 0x73c17484c703ee 0x31402d402d83ea)) (q (w 0x131c11d405b854e 0x2a1c2e3814a818b 0xcc20a5c4c714c2 0x5cc1b7821716a2) (w 0x31c03041cf868a 0x17420fac02d085a 0x14642b08b9905e6 0x1f5c26780110fae)))))))) (q (q (q (q (q (q (w 0x43418182d105b6 0x15742f4876d0dd6 0x26428841f7885a 0x19542ec8a710a02) (w 0x7dc39385de8133 0x1db4375810d0d5e 0x3bc216855d0bd2 0x31c01682e903ea)) (q (w 0x8c60f5845283ef 0x15841f984e11741 0x1f5c1f0823110f2 0x15ec2be8ae1047e) (w 0x2a2c57a8199028a 0x7dc3dc823908da 0x43404c839d163a 0x10b442480c70bce))) (q (q (w 0x230c3b686eb005a 0x17a43b0873d0ec6 0xb6174855d03ea 0x1f5204cc3ab0b59) (w 0x31e0ca81a10562 0x43621182ff084d 0xb42ae80c70eb5 0xb5402840c78c06)) (q (w 0x21cc06381f5965e 0x31e01688691066 0x7743ea81a11639 0x179c063860f0cc2) (w 0x31e01688691066 0xc0c16882490295 0x131c21185c70b9e 0x31c0168833093a)))) (q (q (q (w 0x21ac18d8bf0818f 0x31c016855d165e 0x2c644b789da8297 0x31c2ae86350296) (w 0x101a0a5c02d10d2 0x7760d680ef01ce 0x146409c859d03f9 0xc94579859f0ac2)) (q (w 0x7de18f836e8273 0xaa4378820b0fa9 0x2c2f3831b10d6 0x1d840a584c70516) (w 0xb42ae85e90eda 0x6943db41fd818e 0x85c01480f305f6 0x2c0da831b10d6))) (q (q (w 0x21c18e4029898e 0x6fc3db8929075e 0x137416d8799182a 0x157422280290faa) (w 0x1d840fe814b098e 0x31c5f1876d0dd6 0x29dc1494029805a 0x31e01488b0810f)) (q (w 0x43c3db82eb19a5 0x176428089810faa 0xb42ae88730caa 0x154100414b818e) (w 0x1560c88bf313e6 0x2ef42b0882f0639 0xe9c14041fd8a32 0x142429085a88403))))) (q (q (q (q (w 0x107c29b83370a72 0x7ce00183ed03e6 0x199c139804d14d5 0x7c3bb404d81be) (w 0x7cc026401f8002 0x264420f404d8d4a 0x18c001804301be 0x5e400f804d040e)) (q (w 0x43c185874902ee 0x1abc37587630aba 0x1d84389876d0d96 0xb7c5f187690ea6) (w 0x206c343867d10fa 0x20cc422886d089a 0xa4433814b05a2 0x34c1364003805a))) (q (q (w 0x2e640508ba119e6 0x14642b0882f19ba 0x1540c8834f099e 0xc2a021c4cf036a) (w 0x1db437588070032 0xc02187d4809b 0x20cc026876305a2 0xb4063814b17c6)) (q (w 0x2f8c3b686eb0606 0x277c06984788007 0x26419e40438516 0x694238404d874a) (w 0x184c227857b19e6 0x107c2d983eb0c2a 0x7a41468201009a 0x133c274863503d6)))) (q (q (q (w 0x4fc39182db0faa 0x21b458187010dee 0x8140ec8206809b 0x21b409f86a1009a) (w 0x16bc0c48618809b 0x6d4021804d0afa 0x179c16d87d5099e 0x1b2c35786eb0aba)) (q (w 0x1c4c3b188c30eda 0x2f8c3b487530ec2 0xa443380c70296 0x2f8a001c003005a) (w 0xe001802994d2 0xa016c25719cd 0x9ac1284043944a 0x5a426d8003163a))) (q (q (w 0xcc02184d709a2 0x21d2019c043098e 0x20042a14043987e 0x1e52026c56f0ad6) (w 0x18e2031c84100d6 0x9644f2406b9426 0x286490813a8133 0x8ac16e8045060a)) (q (w 0x37e12b899a818f 0x1440998587086d 0x235404e855f0ca6 0x4ce00585d3006e) (w 0x2ba09dc00d10e1 0x3c43d440af89b2 0x1441138045015e 0x289411a8315065e)))))) (q (q (q (q (w 0x4fe0d082b6815f 0x24e41268bbd1281 0x4fc3ea8b19035a 0x7ec0ac856310ea) (w 0x4ec057815f052a 0x113c307845f08ce 0x202402340af8016 0x1b8c37389590ea6)) (q (w 0x4fe0fa82be808f 0x4fa0a5c4010275 0x229c09fc89516c6 0x2c13f4177815e) (w 0x1d4c2c785ac82f3 0x11e2ac86e7008e 0x68427881898616 0x117422880af10b6))) (q (q (w 0x52e0a581770276 0x160410681e11509 0x2ef40b48c81064a 0xaac0d683950cbe) (w 0x113c0a587e11396 0x1f0c05788a709d2 0x4ee005813b08c2 0x2743298ccd00a1)) (q (w 0xad204ec00b0c06 0x1f41b9414b854a 0x37c0d4879f1742 0xe5412f81691072) (w 0x1143ed89cb035a 0x1ef4200809d1132 0x113c56c829508c2 0x4ec01b80af112e)))) (w 0x27443a40df8016 0x696186883282ef 0xc540bb81d980ea 0x1f381a6)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17114497145),(2,14362280022),(3,1835104),(4,1013422626704695429),(5,163),(6,213),(8,1013431975707672733),(9,119860593524871),(10,15503646772),(11,15101255893),(12,12281348129),(13,9482761497894420971616),(14,138555176222816),(15,6247715050468342875520213946040325),(18,9482761497894420988060),(19,29058375697),(20,991294),(22,169328482099245),(23,1139528363938881564),(25,17114521721),(26,16979255381),(27,2040039),(28,572024229865513015),(29,93394205601233060422672450),(32,1843413),(33,9371900838335818244189),(34,69825498357791),(35,6510960523035089609734967674707988),(36,1396149973036736519),(37,421967748693122351399040358732620361777156),(38,210015244607574),(39,7674638256168252833927),(40,140202699579596),(42,77077507502610099444383903),(44,2576175536713918152346536046403604),(45,801735851965055028),(48,117653515976756),(49,66497635409806095622258704),(51,76472860080309007312625748),(53,115463779539564123392483348),(54,67),(58,69825901027381),(59,14647097636781151133702),(60,1153045214564942042),(62,923325345322639495),(63,76472158968868484644306960),(67,855785096552382610),(69,76171071383292465822990389),(71,38387933167259749374681126),(72,17047544023),(73,15101288663),(76,279255616047022100),(78,9408979025201559429277),(79,9335065932723589333078),(80,794783500262561596960141459477),(81,93394131719679523403907127),(82,515045321926098099812703469702),(84,175927296401417),(86,16912449588),(87,7932662967625736495157),(89,1148541614467506228),(90,76776087668378950167232598),(91,210015244501039),(92,309517956481375282138479706141),(94,572004987136368669),(95,262474421489161483201370275844),(96,2039860),(97,4612100396326914007069),(98,9408852905716402618525),(99,38386973828471076839399456),(100,1116992773884543109),(101,1148557008301686999),(102,1491011),(103,10537304209),(104,968374535534575763),(111,7932640439731994992693),(113,10000425012),(115,968361341596360756),(116,139102516387987),(117,140204444491995),(119,10537312308),(121,10000310324),(122,139103322218702),(123,1013431976714674321),(124,981897982155620454),(125,1148541614467334301),(126,139102516093015),(127,7822122130718134927413),(129,17614096576439607659654618922069884932),(131,202318663221351),(134,77078245408419439179186359),(135,66527433056285),(136,11843778039067385323582),(138,1139537164662710374),(139,15034146912),(144,140204712927447),(147,9150598493086072537208),(148,1013430876330262687),(150,14899929235),(151,67103315809226976193020038),(153,77078356174451174844629045),(154,557140121105158535093331165341),(156,1148544913002569910),(157,9150553400457030246453),(158,933445177628112948919643332674),(159,1139547059595968614),(160,4685896367175616430100),(161,1035929081647095942),(162,208915598630997),(165,1121514516997472413),(167,127008694264015),(169,69825901371423),(171,9335065932723656384674),(172,9298113876332685008950),(173,208915598639149),(174,1139537163924963430),(175,1135023664799686749),(176,945894393560854487196821340198),(177,767599600444676240520122433589),(178,572017631654314015),(179,66800826099900788803485832),(180,14631420108),(181,1139547601768284214),(183,123709890871453),(185,140203236450511),(186,11807064762533482840223),(187,626472923628209212675939352660),(188,77078356169944822545784952),(189,1153045214430683343),(190,96721887637245758666342455),(191,7822239228153448603702),(192,911225422667852658240935002128),(193,77380403053824951515848824),(194,140200551833772),(195,1153045213423575185),(196,2515273833704682683596897459109908),(197,1098979476430282804),(198,1144053407936053374),(205,963886880704634934),(210,136903425425462),(215,9445746396616157536401),(216,1139528367697166352),(217,16711860310),(219,16711622708),(222,1148554809277939869),(224,421967749017640905964235237204143015870468),(225,26643054691),(226,71780786478922563354044984573366018054),(227,16913375373),(228,9445881507354093740192),(229,139103792021709),(230,1139528917520236703),(231,1148544913472413904),(232,196819494387759),(236,9187433381654260514869),(237,11611185204),(238,118208171581492),(239,11074052148),(240,94569074032693),(242,262463237744594294381683556356),(246,130305886830728),(247,1396172513025081391),(248,7932924197848627708051),(249,5132066190362289622513626038837269),(251,127008023117893),(252,29059178551),(253,116560514449492),(254,1040432129975230610),(255,1711437685778456605),(257,9335034403677772824780),(260,1333122667863449608),(263,9445746393866707402911),(264,77078245408419438575182007),(265,1153045214564819104),(266,532352604752066779510888390694),(267,127008492937348),(268,1139537164662259740),(269,11400565275743691923509),(270,1013430876867125393),(271,102266259734690),(273,127008022511748),(274,25301082167),(276,9408979024647776305248),(277,571987392802848788),(278,162734633574436),(279,1148518521837469748),(280,59485447805278895799877928466896052268),(282,1121517267924459716),(283,136903559790678),(287,1117010369560313872),(288,9408956470914706243636),(289,1139537712472424501),(290,138551150108828),(291,309518561534693502997133475884),(295,247727118711250964),(302,202317052379183),(304,12282388532),(305,123155906691105),(306,12013690932),(307,517249969057423829026163666152093410230276),(314,85771571437601),(317,123709689569425),(318,1117014767808667768),(321,140204443926624),(322,118207298977924),(323,9002857882567748780084),(324,1022615550695096432830133616695),(330,116556286443604),(331,463924091624529951),(332,1139547610023682263),(335,12986944727638216015903),(337,12416639028),(339,2007092),(340,136351858475061),(342,15385134030717125541914),(343,7932928714642596012164),(345,981889732597473426),(348,15101255815),(349,1139547059529613432),(350,851275997957562420),(352,1139514621251829917),(353,77078171553867155939500085),(354,1139514621251829812),(355,9002857885867558862900),(357,9445872506202152952006),(358,13208422760010325221414),(359,140202162618527),(362,16980435149),(370,1139528367697281054),(371,30240126844959),(374,8302025744948516880543),(375,819743103044755509),(376,1148522919883980959),(378,12282355764),(380,9408848402116439375968),(382,56630687752223),(384,15101255889),(390,2039991),(391,8486204891529061244949),(393,162738928943112),(394,1121517267924459668),(395,386578382959305069783817477897526960168980),(396,1153045214430707869),(397,124830999714605375916138551),(398,9798992004),(400,342311506039324676),(408,119860593467525),(415,138004548583588),(416,1072088113765340301680749723652),(426,1612358492567167043),(429,20771337609745775615891122542405337132),(430,12349317265),(431,8322211925),(432,1441221706256932893),(434,115465624213968196417077318),(441,923326994590113926),(448,828762948361232436),(452,954848892909838389),(454,1099005867595538637),(457,15385147559110341468186),(458,14430101663),(462,138552828133500),(470,519972560685190730473846523740230540312606),(479,12282011700),(480,15237978948629942820926),(485,886430054901723530367471509602),(486,2211045119104011747347490360803356),(508,12282282036),(509,14295408774),(515,87971467526290),(520,38388006936194704312893469),(525,9150598471092081197108),(532,8227819882754733834302),(537,127558516514868),(541,15503909074),(546,140202833797267),(548,17114554583),(550,12752183348),(553,59485447805278895799877928466895962150),(569,2515281263158786803703400460992540),(572,1116992773884641333),(573,139653480636622),(586,572025880273813596),(592,572025877857493021),(599,1878069769794920477),(605,1697926886896500815),(614,175926021447697),(618,12349341748),(622,544992733207715857),(623,1139528367697477686),(636,1117010369560412188),(637,4575283464424686731308),(639,21104030009140724628161822016833372164),(640,15101280465),(641,118209849516192),(644,15385134050510213914643),(651,572025880273846376),(653,1445725307562344510),(655,1144031967324389497),(660,68010194889077214766309509),(662,129757942939812),(665,21475876895),(673,7181353014),(681,29059178527),(689,4686036001307006263349),(691,51509329287318229683920250671667920900),(698,93096291184408186740711444),(699,1013423728363823249),(703,572025877991514129),(705,17181909205),(720,139654017630414),(721,131407076245678),(725,1121517267924459677),(733,60150848751903525773131908),(735,69827377725495),(747,1044962122311270535),(751,1035945576267456614),(779,116009349562505),(781,1139528367697264668),(786,175926021431313),(789,1720444883556851799),(791,7637744768021773295752),(807,25502392427),(819,1787965337157812228),(820,9408979012007419895968),(822,1823994134176776196),(826,12655038443398636167190),(827,3514653),(833,3481873),(838,3318043),(839,247725469376684054),(840,169328750534676),(844,3383583),(847,3318049),(853,3449129),(855,3547433),(857,14352044320389790793794),(858,1783483730447679532),(860,1819512527466643500),(863,14942340130748496445506),(869,3547445),(872,1878069770264682532),(875,3547447),(878,176478595891208),(885,3547457),(888,8523409190179820552351),(890,3252569),(892,33550864654078496276004868),(894,3318097),(895,14610298737421724516418),(901,129757942939685),(902,2097401),(903,3514709),(904,17114800353),(908,563009333223464977),(909,14765695109),(911,69827377815607),(917,21475631121),(919,572023680109109265),(921,3514721),(926,3383655),(932,21475090449),(933,119861063303365),(936,1013431975707672717),(937,3481969),(940,1860053722890649650),(941,8121024544),(942,391843407708028959),(946,495455339551670342),(954,959367336615452819),(955,762603103169222970812622077958),(958,14130701413602044952646),(961,1117012568181407864),(964,9371959419221404950654),(981,1139534415213011092),(986,563000534513221652),(996,139104932864183),(997,14698602655),(1011,75566055071188231870718099),(1015,562996686222524445),(1020,1148541614467727558),(1022,123705862897680),(1026,1711537191580508205),(1028,169328347815956),(1031,1720497661725851751),(1048,14610298719827860504613),(1059,14899962071),(1070,1116972980930379896),(1092,88517128732700),(1097,911161349451803100959029608476),(1104,10921328276182515122184),(1111,175925551685661),(1112,123159665344633),(1113,123159664599125),(1119,113260906021007),(1120,3383607),(1121,3416445),(1123,131401304367238),(1124,1720444884832018494),(1132,3383679),(1134,3547198),(1135,15101255887),(1139,123707407458440),(1140,3416349),(1151,1391668913867513909),(1154,3416405),(1157,139104932864184),(1158,123709488251039),(1161,14899929223),(1166,3137857),(1178,4058752127207566000183),(1180,140202162569375),(1182,262470492037476332793191841836),(1184,968383332164452484),(1186,421967749342159458715783104809592705564676),(1190,1396163716931960851),(1192,140202162667679),(1195,127557107761288),(1196,3416373),(1197,16980582625),(1208,66527433310240),(1210,9003056067342384005256),(1212,123709488152735),(1220,1148554810553598177),(1221,12349341831),(1222,1711437685778554909),(1232,10738630801),(1235,136901613240372),(1236,1121512867863625782),(1238,3121473),(1243,468408448657391624),(1245,175930384064543),(1251,169328482099236),(1253,1139531116677685405),(1261,175928370454559),(1263,169328482099220),(1266,279252317310812180),(1278,29140413874208),(1279,572008833883742228),(1280,1720444882952634419),(1287,279253417023815712),(1288,37782953658532082238308398),(1290,1927609366165757972),(1296,1396146124611698719),(1298,14899929301),(1306,66527433039889),(1308,279253416017133590),(1310,8302025743298779676831),(1311,1720444884832018526),(1319,76473782561670216627486877),(1320,127008694296791),(1321,14430027923),(1325,7748194942240954539450896461873196),(1337,9445746393866908729503),(1339,12349341829),(1343,1035944471051493460),(1347,140202833797318),(1348,208915733127260),(1349,1711436586065502237),(1352,1333132017067810824),(1353,572017632124321824),(1354,572013783833624608),(1365,572025877991522335),(1366,1720444885033402430),(1367,1720444885033213983),(1369,14430126287),(1371,262474420603587145679784525828),(1374,16846086342),(1376,69822679785494),(1380,13208337187768711561271),(1383,139102651064477),(1385,3547168),(1386,1396163716932059143),(1392,208915598639163),(1396,9298163434072474353694),(1401,15973802199),(1402,21475074065),(1405,210015244632123),(1412,1148548762098712766),(1413,9335169515514481582200),(1417,163281168146468),(1419,9150598493085333971064),(1429,68726725247008),(1430,68725651120160),(1431,15503966423),(1436,140752589545631),(1437,463904850170871830),(1448,140202431144134),(1452,8302021209459294101648),(1454,66527433596957),(1457,15503909011),(1460,140204444491960),(1465,1657384043480358929),(1467,2039992),(1474,14430150854),(1476,2576128491667288936085707345477676),(1484,1148545463832297679),(1488,10671521937),(1490,123709487833223),(1501,1013431976714281105),(1502,10738704517),(1503,1116979029250982008),(1506,76776087821558519753834656),(1510,117112082899092),(1512,16040902799),(1516,671102871911456821),(1520,1387155418031472669),(1525,3375166),(1526,86441664369572614550798343),(1530,10738630791),(1532,9371954918371362455710),(1538,17114833145),(1542,15503909077),(1543,123709488226439),(1544,123709488275615),(1545,572023680109109277),(1555,175926021447709),(1563,127557308653639),(1565,76473782561670216291819677),(1566,123705862881296),(1569,1720444884831682607),(1571,14906680755346102788202),(1573,136349240860792),(1580,572025879065452597),(1584,69827377815614),(1588,487301963811353673864000347711182460829700),(1590,1720444885033345118),(1592,9150598491985956544632),(1594,1819524075560099884),(1596,9150598490336890331256),(1598,547232367410432300073654222983),(1606,9408956494009484279928),(1608,21475876911),(1614,69822679785492),(1616,9335169517714511872120),(1619,1720444883556876319),(1622,1396185710385881141),(1624,130870130980293950138646534),(1635,7674620241769743351944),(1639,9187298273665976377398),(1643,1387155418165714973),(1648,139101979517073),(1651,169328347856941),(1657,123709958094993),(1659,136905574121655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610718 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x10c03a81fb1065 0xc5443981f30266 0x4ec057844f01a6 0x16ac43941f381be) (w 0x5de2d5817683eb 0x5dc0ec844f0b55 0x8d20bbc44f03ea 0x113c43981d98652)) (q (w 0x113c0ec804283eb 0x76622781d88087 0x2dc57d88091279 0x23644ac83c909d6) (w 0xc2c37086e3008e 0x1edc2328455034e 0x764436884514fe 0x5dc0fa81330086))) (q (q (w 0xdc057844f03e6 0x5d2021c0df0276 0x254418d85c70dc2 0x56414b87e315d2) (w 0xff401b88ab061a 0x159467b40478ab2 0x30ec0f040b78ba6 0x16040e5852d0b8a)) (q (w 0xe545de8169064a 0x1f944e581ad0aca 0x2dc04e8843052e 0x11e22780470ba6) (w 0x18c0d483d10311 0x54c227830d0f9e 0x114422e840100ea 0x5fa023c06d008e)))) (q (q (q (w 0x4cc3e38075061a 0xff4230804702be 0x4ec057844f0086 0x454442404381be) (w 0x1d43348874808f 0xc3443488330376 0x113c01b80470b56 0x1c4443a40638086)) (q (w 0x3ac2638078813b 0x195c0e440af8cae 0x6ec62c8875016f 0xc3414a88691066) (w 0x113c031801d0b56 0x10c08b40638086 0x196414c831881bf 0x50a075c44f01be))) (q (q (w 0x4d2007c037001e 0x6ec26489790f96 0xb8c3e741338016 0x4ee630871f026b) (w 0x32740f483ff0389 0xb8c12b82e711ba 0x4cc09d87db1072 0x52c03680370bf2)) (q (w 0x7ac17341438376 0x22643f2884302b3 0x52c0a18133016e 0x18c01b844f0376) (w 0x37c02180eb003a 0x2de03a87b080c7 0x5c4d480750529 0x304441940df9216))))) (q (q (q (q (w 0x3184171830d0f9e 0x12fc3a540eb80ea 0x50e5128235098a 0x37c00e80eb10d6) (w 0x21d206fc007006e 0x1c05780df0286 0x335c16e88fe81bf 0x132409a89fe81d7)) (q (w 0x36c0758079093e 0x196414c87c9016e 0x3c444808680f3 0x318415282d105c6) (w 0x1e400e846d016e 0x72007c117089e 0xc3c2368c9d02d6 0x3e01b800f0f7a))) (q (q (w 0x28842e3890d0fc9 0x1b042c088c10c52 0x5a442181eb19ae 0x196414c87c902f6) (w 0x2264236801d0ba6 0x2bc01b800f0f8e 0x18c06f844f022e 0x21c2007c043089e)) (q (w 0x224c6534063802e 0xc0428640798ab2 0x27fa043c1bb0992 0x1f84171849f0802) (w 0x2b3c43880871152 0x131c22781af0cb6 0x2be00780431116 0x9c415680771061)))) (q (q (q (w 0x10e45f6895913fe 0x2b3c23988710bfe 0x52442d889b0c1e 0x165437181270706) (w 0x67454986990b26 0x133437088d91402 0x1f8417180af0f46 0x22a424f844f010e)) (q (w 0x3c021888b098e 0x1dc32d818280ef 0x10c44584c70376 0x211c63c4077801e) (w 0x1e45978894815f 0x1b8437388d90ea6 0x183c05787a3099a 0x216c31a82e30cb6))) (q (q (w 0x143404387e10292 0x222c0dd80770a1e 0x1de2278043001e 0x1dc454800b01f5) (w 0x1de021800f1116 0x1e6453846d00c5 0xb8c0cc849f0281 0x21c2043c4c90fc2)) (q (w 0x2be06980db0f56 0x1ae206fc1b505d9 0x1afc621827703aa 0x16d425c88d912b2) (w 0x50404c86e10dc6 0x1f841718c2713ca 0x24c42d889b01be 0x14341f087a28133)))))) (q (q (q (q (q (w 0x11ac04c81950346 0x2bc043806308b2 0x222c03b87c3089e 0x1f0c03c8043001e) (w 0x10c007888b00ee 0x22a4065807880c7 0x222c03b87c300c6 0x3e2278043001e)) (q (w 0x1e0a021c7cb02d1 0x5a2031c8df0126 0x87a03bc8df0126 0x2c16040798016) (w 0x32e00582bc815f 0x1bc206fc00b0589 0x2c17840eb8016 0x45e005861681f7))) (q (q (w 0x732093c00b0b75 0x2c0ab41358016 0x50e00583728283 0x8ba0a5c00b1281) (w 0x2c06241578016 0x3163f788a68017 0x8c20afc1d11129 0x185430c81450af6)) (q (w 0x1cfc3bf815b15c2 0x20fc66b84af0d96 0x64a0b5c55910b6 0x19440a88bd10246) (w 0x180c168867709b6 0x279445486c90fc2 0x31c66b824f018a 0x95c006887101b6)))) (q (q (q (w 0x31e0d3800f082e 0x2f82091c4d704f9 0x4d41e588710b6e 0x26343f082d1114e) (w 0x1cf4022858d0782 0x25442e3810c826b 0xc5a0bac4db05ee 0x2f8440485b703a2)) (q (w 0xa7c006887101b6 0x1e0c1c181750fc2 0x4d445484490246 0x23a44ac88c30e66) (w 0x1b8437186e90e7a 0x31c41f85590616 0x216c44d800f112a 0x31e44587c3034e))) (q (q (w 0x13dc20183c703ed 0xf94438849f01b6 0x24143998c0d165e 0xc2c37186e90876) (w 0x3c44581a7018e 0xcc42ba40c78f86 0xc2c37189590b02 0x17042e587a30346)) (q (w 0x3284211821701ee 0x24c0a78169010e 0x4d600b887101b6 0x6540cc820f0fc1) (w 0x21c409a865b018a 0x53c0b48635002e 0x33cc3d140c58126 0x237c0d180871942))))) (q (q (q (q (w 0x36c62c822b114e 0x1ad209ac01710e2 0x2b840ad84350dea 0x4d44548121114e) (w 0x226c007841703de 0x1b04460825709d2 0x21c466b86cb0efe 0x4d63e180c7002e)) (q (w 0xd144bc88af0fc1 0x25643718135112a 0x31c00b887119ae 0x12cc54a41358f86) (w 0x6d404c87e105c6 0x21c650850d032a 0x6d410940878706 0x28fc171849f0fc2))) (q (q (w 0x17e43b988d91192 0x21c453865b03fe 0x1f82043c0db0c6a 0x229c0ba87b50332) (w 0x225404388a90242 0x5c43880db001e 0x21e03b83db11be 0xd140628a871151)) (q (w 0x31c09a883f010e 0x3642b340878f86 0xb2a04cc25701aa 0x1e0c070814b03da) (w 0x272c08c8bbd1616 0x2172062c1ad072a 0x31e034811303e2 0x1f43da81a90f45)))) (q (q (q (w 0x46445380d3177e 0x140c3c180c7018a 0x6b41ca87cb177a 0x1d40a9883f0fc2) (w 0x21c00788a90cbe 0x128c508407d9116 0x2dcc14f825d09ee 0x3162ac819f07a2)) (q (w 0xa2c14b82c30fc1 0xb240b840c7810e 0x52c0c281470106 0x109c096810d0422) (w 0x20e301844902ea 0x127c27b8ad30e6d 0x20a086c3d10342 0x11243c18913177e))) (q (q (w 0x1e8a041c1231616 0x229c041810d02f2 0x5d43f08087001e 0x1f444580c7107e) (w 0x2b840624083912a 0x230c3a987330f46 0x1b8c37386e9019e 0x20c3da830b01a6)) (q (w 0x20fc0ba87e10342 0x216c007807d018e 0x1f64458895010e 0x18a041c65b14e5) (w 0x18e0dd84c90022 0x1b842668ce10f45 0x196c17183c100ee 0x1f840dd81831152))))))) (q (q (q (q (q (q (w 0x156403e808700c6 0x1f40dd800b112a 0x18e048800b810e 0x1f60058535027d) (w 0x1584192870b0da1 0xc2c59586e30af2 0x1e0c0d0807d114e 0x5cc49c8b510fc2)) (q (w 0xd14007888b00c6 0x131c0e7407d8016 0x1f4528850100c6 0xc3c64e400b8016) (w 0x21ac2df8897022a 0x18e01b8899002e 0x1f3a03ec1110611 0x2adc2294087861a))) (q (q (w 0x230c5708615028a 0x35c06e857b0e7a 0x25d2062c6e10dc6 0x172c1fb8117064a) (w 0x142063c951059e 0x28c19a831b12ae 0xc0a028c9df0d82 0xb740228c9d0142)) (q (w 0x20e44358063110a 0x3401b84171132 0x2c4c1164063861a 0xc942c0852d03a6) (w 0x1f941ca87cb02d2 0x2862b28075052e 0xc2c39581a700fd 0xcd429d87450dd6)))) (q (q (q (w 0x72c2e58515084a 0x1f3c1ca87cb02d2 0x2844218ccf02a6 0x19742ac8565061a) (w 0x20da03fc70d09d2 0x744ad888f00ea 0x1f9203fc30d00fe 0x28603a81590266)) (q (w 0x28442181330275 0x1974274801b061a 0x2ddc386807f0c1e 0x794173401b80c6) (w 0x35c06e88c315c2 0x276c1278b2d0dc6 0x21ac44b87db0342 0x2b22031c8911072))) (q (q (w 0x1cf4295804b0a2a 0x74c0eb80d71182 0x1ed459686e10af2 0x98c3958b2b13fa) (w 0x7ac12b85590f22 0x33a025c2970fba 0x12c038805101a6 0x1b414b87d50fc6)) (q (w 0x12e2ac80c7001a 0x1ed41858b2d0189 0x21c42081a11656 0x156402585431066) (w 0x2ddc0128711082e 0x17542b280c700c6 0xc34386801b0ca6 0xbe401b806d001a))))) (q (q (q (q (w 0x1c4432980c7004a 0x1c342b285d50036 0x2e007800b16ee 0x2c5a007c0450f9d) (w 0x6e289850f071a 0x9604285850741 0x17e454483cd0c25 0x153c1a488c6808b)) (q (w 0x14645cc88bf0a9a 0x146c181404b8ac2 0x312c08c40518bf2 0x6b4438877501e2) (w 0xc2c4d6826680c7 0x216215887080ff 0x21e005887f001a 0xaea050c46d0185))) (q (q (w 0x247455640a38906 0x10443840c38606 0x31e02082ba818b 0x6d4287810d8cb6) (w 0x446043888b0016 0x4563f080bd0189 0x22a4043888b0222 0x4463e1800b10fe)) (q (w 0x2c5c1ed810d0a25 0x21c445800b036a 0x21c4458111022a 0x1f0c005887f1152) (w 0x1854013877e821b 0x113c05188a70bf2 0x222c00587c3021a 0x9e3d188a9010e)))) (q (q (q (w 0xaa44c58bbf08f1 0x28e043888b0376 0x143c28983db162d 0xd432d8b3902de) (w 0x101a031c1bb00c6 0x43615d80e901e2 0x1f84086857f114d 0x9c0dd80a300c6)) (q (w 0x21c445800b10fe 0x31a013c7a31152 0x446043888b0016 0xcd42b080591129) (w 0x100c18f836306d6 0x36c2368a150e1e 0x229c020887107ce 0x226c42d87c30222))) (q (q (w 0xf84005887f1152 0x9c03880871116 0x2c08688a68223 0x21fc03180a2821b) (w 0x444043888b0016 0x12dc171805080c7 0x44408680630fc2 0x6fc005887f1152)) (q (w 0x9e043888b004e 0x68c028c7ef0189 0x222c0da8229114e 0x222a031c027010e) (w 0x14444540c5818e 0x1f8406288a7032e 0x1e8c005808700c6 0x1540b540638f86)))))) (q (q (q (q (q (w 0xdac1688561112a 0x284371831f0606 0x113c0208871095e 0xf843e184cf19e6) (w 0x6fc11488a700e2 0x21c013888b00c6 0x1f840cc80508143 0x6fc11488a70142)) (q (w 0x21c44587c300c6 0x12c02a4051804e 0x133c05182f70322 0x222c02881bb004e) (w 0x57c3bb4055810e 0x202401f81fd0b6e 0x216c0698bbf04e6 0x2564370873d1136))) (q (q (w 0x1d7441f87490dc6 0x1f8443f87a3033a 0x2c02881bb00aa 0x464031c0871116) (w 0xf5430487e71896 0x44013850d0a02 0x21c44580510376 0x1ec02f80aa8143)) (q (w 0x24f433f8667011a 0x3742bd86b30dfe 0x2cb457083a301ae 0x113c0b787b51656) (w 0x1b9c341819d0292 0x1d2437188c3028a 0x144070806280f7 0x9a42aa88a080c7)))) (q (q (q (w 0x464203852d00ba 0x6140f080630116 0xf6c0048325004a 0x1aac03d80a1191a) (w 0x1d243ae86e5107e 0x1e8c02a87e1033a 0x2c43f889b10b6 0x9c114804110e2)) (q (w 0x222c02881bb021a 0x25c0b34009810e 0x6ec0b78119177e 0x331a02ac07107c2) (w 0x32340408325004a 0xf8403880551776 0x222c02881bb0012 0x12004c027010e))) (q (q (w 0x3443a40258016 0x2c006815c804f 0x9a028c009006e 0x14444b402780ea) (w 0xd7c0138009006e 0x344194027804a 0x9e012835f004e 0x24602800d0739)) (q (w 0x22013c0270016 0x9e0138051861a 0x21ac41981d10381 0x2b8413785b1001a) (w 0x1cf446186d10c2a 0x15a437086e31182 0x2cb43f780d501b2 0x3343da8b2b0616))))) (q (q (q (q (w 0x940138467006e 0x14602881a70012 0x1ee4006842b0f6d 0x14600380510016) (w 0x104202ac4b51421 0x18e2df8c9d029a 0x63203dc6590b05 0x137c0ae80750506)) (q (w 0x7401b800b00f6 0x1d6004805109d2 0x1d402887c90011 0x14400484e9003a) (w 0x1060208050803b 0x224441c80631131 0x228c10d8cd680c7 0x1aa03acc5910ea))) (q (q (w 0x16401d84190f0a 0x36c23684af0b1a 0x1d441d88331086 0x9438880cd00c6) (w 0x1440208009006e 0x76004830d003a 0x26243e3830d016d 0x743de85d50aca)) (q (w 0x76004803700a2 0x1dfc36b8ad51289 0x118c1ad402584ce 0x283c03f82d305b2) (w 0x10427980248083 0xb44ef89c703ae 0x9612b81eb0436 0xf242c783371269)))) (q (q (q (w 0xc344198559004a 0x2401b886b10da 0x140368027001a 0x1c002842b0016) (w 0x31640d240258016 0x13fa016c03710d6 0x35c06e80c30216 0x327416e8ac108d2)) (q (w 0x224418688390b7e 0x2fc3be4041806e 0x96c5c48a5b03ae 0x9cc40482770b6e) (w 0x16342ac85f90076 0x14663082d705c2 0x1cfc0288b890725 0x1d9429d812b0af6))) (q (q (w 0x1ddc63a83390d1a 0x9cc40485b704b6 0xb84171858d0ab2 0xee01d8c6105ae) (w 0x31b43158055020d 0x1dcc3bd88d90ea6 0x193c200803a80a3 0xb8416b80511512)) (q (w 0x1b4016804118c2 0x40c2c78540805b 0x11a4133403b817e 0x1dfc0a2803b06da) (w 0x75c06b83410e8a 0x86c673827113be 0x1564421825703d6 0x6f444c830d1146)))))))) (q (q (q (q (q (q (q (w 0x14016809d0376 0x2401b800b00da 0x34013801d0292 0x32443bb4005804a) (w 0x1f5403387988013 0xcc421400b8f6e 0xcc43c401d906a 0xcc3f240259132)) (q (w 0x3f400540278fae 0x1e6c579879e8017 0x13ec0c085ae805b 0x225c02387bc8077) (w 0x11e001818c8083 0x16640f382e102c1 0xcc3dc40518ab6 0xc43a40558f8e))) (q (q (w 0x1cf41aa813c80b3 0x1d8c461864f0ec2 0x11ea031c0050aae 0x264139406791be) (w 0x95c365806d1826 0x1db436b82dd0092 0x21d2024c0050bd2 0xe54021406b8862)) (q (w 0x1d621888328087 0x1db203dc2251071 0xbbc002407f8aa6 0x22e21887d4810f) (w 0x1ef2046cc130009 0x20ca04bc7b1195a 0x6e404cc43102fa 0x142f382a9023e)))) (q (q (q (w 0x10c41b08832813b 0x1bac006809d012e 0x142f4876d0dae 0x2744ef801c813b) (w 0x17a43b686cb082e 0x179c154811d01a6 0x140198091000a 0x1ec2b1800e813b)) (q (w 0xcc0d680e902c6 0x2d8c3b686d7000a 0x1e52007c0e5010e 0x3c04b83610e56) (w 0x2d8c3b686d70dd6 0x17a43b686eb0132 0x1a418e8071000a 0x72007c09d00de))) (q (q (w 0x2d8c00788991522 0x1740378069063a 0x1db43578417013a 0x1c00280330bd2) (w 0x1c6c068814a801f 0x28942718bf9088e 0x144dd808a80f7 0x142f4876d0dd6)) (q (w 0x7c4142408b801a 0x2660d68bbd17ea 0x9d404ec75b0009 0x22050cba10132) (w 0x150c0368143007e 0x202402184170516 0x2d743db404381a6 0x2840218431000a))))) (q (q (q (q (w 0x1b2c375800f0116 0x3400285e90eda 0x2acc03d4043800e 0x1401983ef170a) (w 0x14019888f00d6 0x22e078806a80f7 0x25c43b682df1961 0x1b41fd803f0bd2)) (q (w 0x105c1458543000a 0x68403d806b01a6 0xcc4478417004e 0x2f340b4407b800a) (w 0x223c03583ef1566 0x1403d87cb0066 0x22a007c00f0086 0x272035c0050066))) (q (q (w 0x3c0358055034e 0xcc20b8043111e 0x1b4004400f800a 0x6ec04340099012) (w 0x179c32d4043801e 0xd9410c406b800a 0x294c5b1833500d6 0x12241428513093e)) (q (w 0x1a45de85010022 0x24c0a4803300ee 0x236439e81bb0232 0x3c00285e90ec2) (w 0xcc2f38bc48023 0x1d6a034c4c9000a 0x33c3d3806b833a 0x1420b80270066)))) (q (q (q (w 0x4602180990022 0x1b2c46c804d0011 0x17a43b687610dd6 0xfc0698417000a) (w 0x4407080ed063a 0x137403287a68087 0x179c154801d023e 0xc7400781bb0066)) (q (w 0x9c00880e101da 0x19600284170086 0x61a035c06b0009 0x179c03587a70cb6) (w 0x105c02180270066 0x303c0498013000a 0x384076831d001e 0x161c527407b8022))) (q (q (w 0x109405782530b82 0x13c02b8095157a 0x1e9c3c480810162 0x44c009807b00d6) (w 0x9c03282af0126 0x1401984170086 0xc740078c0f0376 0x2e9400880e101da)) (q (w 0x4407080ed063a 0x1fc2f44011801e 0x5c3ea4013800a 0x4c3d487e3095e) (w 0x17a43b18011001e 0xf043de4013800a 0xe2405280310446 0x17a43b0801711be)))))) (q (q (q (q (q (w 0x2684049827b000a 0xb8c2668c3d0f1e 0x17a4046876d0dd6 0x13343c78071000a) (w 0x1db4375808d05c6 0x3c00880050bd2 0xc651a8004802f 0x3d407b880f0fb5)) (q (w 0x237c03b83250486 0x9cc13b85b503a6 0x1ff43c889a101a6 0x4c00b87a90062) (w 0x1db43b086cb11b2 0x4400780050bd2 0x105c08780268027 0x105c0098055000a))) (q (q (w 0x83a009c011000a 0x24c034849b0cb6 0x4401985e71822 0x140078013036a) (w 0x42db8c68802f 0x202413988390176 0x12418e80090d22 0x29dc04b805301a6)) (q (w 0xaa407588e70236 0x6d4008806d0bce 0x3c0098979066a 0x1db436586d70dd6) (w 0x1d8446c804d0e7a 0x600284170bd2 0x4b40da81170231 0x22fa004c4c90846)))) (q (q (q (w 0xacc0c882a1077a 0x3d2021c12d025e 0x14a413d81670136 0xe2407f802b0086) (w 0x108c04985cf0012 0x5c0008c11025a 0x13240da89790022 0x46a000c00f0026)) (q (w 0x179c154801d17b2 0x3d432d4017800a 0x1e240b38a730136 0x3fc021802b0a52) (w 0x2404985cf0712 0x5c608812d0846 0x25e40da84c90002 0x105c2f380110026))) (q (q (w 0x157400780050066 0x7e428f4001800a 0x1db4006819b0006 0x2600280010bd2) (w 0x3e000800d10cd 0x4600280011166 0x38465381fd02b9 0x33cc0388119093e)) (q (w 0x6ec0028001008e 0x1cbc0d880138916 0x1d8446c80470012 0xff430d80050bd2) (w 0x44408011001e 0xb545ac8202802f 0x6ec094800103fa 0x82427d402b8916))))) (q (q (q (q (w 0x2bec2d683cf0152 0x177c028858d020e 0x1bac02380090056 0x236439e876d0d5e) (w 0x17a43b487530ec2 0xae05380050002 0x338409484c30405 0x122c0dd800119e6)) (q (w 0xb9401581b107fa 0x3c1fe861b002e 0x5e00880011102 0xec26183830405) (w 0x17a43b4875319e6 0x40d884e9000a 0x15dc37e809f0067 0xb940d882d118ea))) (q (q (w 0x96440483031922 0x2f8406d808d0062 0x1bac3658011002e 0xff402385e90eda) (w 0x21ec0028881001e 0x12ec508400f8002 0x324403f83ad05ae 0x1db43b086eb11b2)) (q (w 0x12542f4845708d2 0xc433851f016a 0x1b400884e9001a 0x183c000887b000a) (w 0x10bc003400f801e 0x2e2008c005001e 0x125464884bb05ae 0x1bac181806d0a2e)))) (q (q (q (w 0x5e00285e90eda 0x21d4015872f0fa9 0x10b400688730006 0xae0088005001e) (w 0xac0d880130015 0x1d8446c8009005e 0x3443980010bd2 0x44002800f085a)) (q (w 0x1ae437e80328017 0x15dc06980f51012 0xb9416882d71742 0x2340d88c910606) (w 0x1bac000800b0062 0x21d42f4876d0d96 0x34439886d0006 0x44002800f085a))) (q (q (w 0xa8402f83128003 0x1d6428482550cda 0x6ac35a83eb0386 0x1a7c16882d7008a) (w 0xc0c18584bb003e 0x5c6238063100a 0x2abc648801109d2 0x2403680010bf2)) (q (w 0x1db436586af0dd6 0x1d8446c87631186 0x21b400188750bd2 0x14007842d001a) (w 0x184000c0050aba 0x156c0f58214800b 0x21d4435800985ba 0x40ee400b8862))))))) (q (q (q (q (q (q (w 0xc048800a801f 0x13a400688b1001a 0xe2005c00d00ea 0x2d4407c40118ab2) (w 0x22540b98139068a 0x7ac2ac808e8027 0x225400bc58d0022 0x14f200fc6350122)) (q (w 0x16dc010853f0df2 0x1cf4355828f045a 0x1b9408281011182 0x276c59d89b70dc2) (w 0x15640f581a105b6 0x1b840d3830a8043 0x136c007831b0f86 0x4c2ac80210fc2))) (q (q (w 0x20fc066801f1152 0x10bc005c00b10fe 0x2e005800d010a 0x2c007c0010181) (w 0x861af81b28017 0x38a015c001050d 0x4079402f8002 0xce00082648063)) (q (w 0x98201cc001054d 0x40ed403b8002 0x11600081de8087 0x269a023c001058d) (w 0x406540498002 0x13e00080de809b 0xe02028c00101cd 0x41df40538002)))) (q (q (q (w 0x17e00083f880af 0x902030c0010835 0x421940638002 0x1a6000844c80cb) (w 0x2b200ac0010029 0x426a406b8002 0x1d600082a280db 0x3ba03bc001036d)) (q (w 0x400c407b8002 0x1fe00081568033 0x62a040c00105e9 0x402d40858002) (w 0x600080b280b7 0x1e9a043c00b000d 0x144067802709ba 0x63a013c02f082e))) (q (q (w 0x6d4036405181f6 0x2460980408117 0xb2046c00b0aba 0x5042d08625043a) (w 0x1db44bc83950dd6 0x242f480410fb6 0x105c31a800b05ba 0x234043806b0aba)) (q (w 0x21c4ad801e8013 0x18d4033800900d6 0xb740144009810e 0x7c0078894803f) (w 0x19c00485f90022 0xaea004c0870c6a 0xa52010c39d0042 0x21fa00bc00d002e))))) (q (q (q (q (w 0xf8461b4029846e 0x12dc11f8675083e 0xb616e81090afe 0x1f8459c8c710035) (w 0x3401c81bb005a 0x225427c85190ac2 0x128430786350cb6 0x17e4008802907ce)) (q (w 0x7c00b800d0042 0x1b200dc0870012 0xdc3de80770376 0x17e400884a10036) (w 0x3404380170042 0x21c2004c009003e 0x230c545401180b2 0x220a00bc6e30b6a))) (q (q (w 0x101a00dc87f0006 0x7e03d81bb004e 0x464013c02f0639 0x22bc3f281b50192) (w 0x2a4402e801f00aa 0x1db401286eb0d5e 0x15742f480670572 0x7e00680090006)) (q (w 0xcd416d828917d5 0x172c4a887f90fc2 0xf40e3833f0a62 0xc740188045065a) (w 0x48415c85591896 0x22a400984c7088a 0x1c0048039003e 0x34004801b0016)))) (q (q (q (w 0x6744d0823e8027 0x1f8408482db1676 0x6ec03d800d082e 0x4c402d80508037) (w 0x133c03d84070066 0x6e0dd801b003f 0x8fc02e86dd15e9 0xa60da8ba10232)) (q (w 0x55420180730641 0x23044748905129a 0x1c6437086e30af6 0x11b41f38af50346) (w 0x31f4679402d86be 0xfc016823f07c2 0x34c0178113063a 0x1b400684170052))) (q (q (w 0x18bc2d14029836a 0x3ec04482531612 0x17340158233048a 0xf40e387510a62) (w 0xc4022806f065a 0x1f8426781b50052 0x156400d84f905fa 0xd401c853503d6)) (q (w 0x323200dc00d082e 0x175c052836b0732 0x2e641f0807119e6 0x1e409b816c8053) (w 0x167402d831d009a 0x153c2a682550692 0x28e446081e30522 0x8fc266819d0dc2)))))) (q (q (q (q (q (w 0x1f8408482db0052 0x1584032800d082e 0x7c0dd807b0a32 0x15845cc81bb02de) (w 0x5c347401f8a32 0x5e1af8109115e 0x15e407d80430a55 0x8fc02587190322)) (q (w 0x158428c800d0072 0x175c0134029899e 0x6d401483e11742 0x13e423680170fc2) (w 0x14642b08065003e 0x22a41af801b112a 0x4c20b8011085a 0x340058009000e))) (q (q (w 0x223c001888a8013 0x2600780088027 0x6d451e81410105 0xf1c29987cf12f2) (w 0x163437587530b5a 0x17a441c876d0ed2 0xc00e855d00ce 0x105c006800f107e)) (q (w 0xe0058009106e 0x15fc3d8835d0f29 0x1245b48843017a 0x20fc4198021106a) (w 0x20dc00680030336 0x3e00487cf0016 0x66c41f80490115 0x2441b800d0006)))) (q (q (q (w 0x1f2001c00f0016 0xc00c806905a2 0x21ac00880098ab2 0xc340068003002a) (w 0x10c023400b8006 0xb44034400f809e 0x17a43b686eb0612 0xc00c855d002f)) (q (w 0x6c00488948037 0x1fa004c003002a 0xe403a8081001e 0x229c00488a90006) (w 0x49c213400f8036 0xc01d805700ea 0x1a404282d10852 0x1574001803900ea))) (q (q (w 0x156c00c80168037 0x5420b801b004a 0xb3200bc00f0006 0x2b840a28619048e) (w 0x1b8c39e88c31516 0x1f0c0f183070dc2 0x14c02f82d10442 0x117c03a806900fe)) (q (w 0x2c00c800d0026 0x3c00488a910b6 0x5400b88950ab2 0x22a400180010006) (w 0xc18680170012 0x5941af8a7e8003 0x6400a800d1556 0xc1458001000a))))) (q (q (q (w 0x49401183208013 0x5440aa8403040a 0x1b9447489050d56 0x2cac184857b0dc6) (w 0xb440f1803f08da 0xa6c14e831d0f86 0x2142ac80d300f6 0x2254031805700ea)) (q (w 0x10b4454835f07ce 0xec00680390022 0x40028019002a 0xc3400480030516) (w 0x400240098006 0x1f82002c0030516 0x10b4215800700c2 0x3400088b0800f))) (q (w 0x403a808a8003 0xc00688710faa 0x1c00140018012 0xc3400280010012) (w 0x6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610718 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4003,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z985 u84 84),(R u44 Z2130 44),(R u57 Z3118 57)⟩,⟨⟨Z288,Z4131,Z288,Z288⟩,Z1336,Z2366,Z3385⟩,⟨Z524,(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32),Z2471,Z3666⟩,⟨Z747,(R u101 (R Z1904 u69 69) 101),(R u114 Z2796 114),Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4041,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R (R Z2217 u108 108) u123 123),Z3198⟩,⟨⟨(R Z349 u69 69),Z4159,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1393 u75 75) u123 123),Z2385,Z3488⟩,⟨(R (R u76 Z617 76) u108 108),(R (R Z1735 u36 36) u50 50),(R u114 Z2574 114),Z3741⟩,⟨(R u32 Z787 32),Z1957,(R Z2853 u120 120),Z3913⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4063,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1156 85),(R u101 Z2310 101),Z3239⟩,⟨(R u1 Z417 1),Z1536,Z2411,Z3563⟩,⟨(R Z666 u69 69),(R u100 Z1797 100),(R Z2619 u59 59),Z3787⟩,⟨Z830,(R u101 Z1999 101),(R u121 Z2933 121),Z3956⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4100,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u121 Z1265 121),Z2342,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u76 Z486 76),(R u32 Z1562 32),Z2431,Z3614⟩,⟨Z705,(R (R u100 Z1865 100) u108 108),(R u114 (R u100 Z2676 100) 114),Z3858⟩,⟨(R Z930 u84 84),(R u100 Z2055 100),(R u121 (R u114 Z2980 114) 121),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u20 Z1015 20) u24 24) u28 28),Z2161,(R u121 Z3143 121)⟩,⟨⟨(R Z297 u69 69),Z4136,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1340,Z2370,Z3427⟩,⟨Z531,(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),Z2481,Z3694⟩,⟨Z754,(R u37 Z1912 37),(R Z2803 u120 120),Z3884⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4047,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1105 85),(R (R Z2222 u75 75) u123 123),Z3205⟩,⟨⟨Z371,Z4166,Z371,Z371⟩,(R (R Z1442 u84 84) u96 96),Z2389,Z3509⟩,⟨Z622,(R u114 (R u100 Z1752 100) 114),(R u114 Z2588 114),Z3755⟩,⟨(R u32 Z797 32),(R u37 Z1961 37),(R (R u56 (R Z2881 u24 24) 56) u64 64),Z3940⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4083,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1167 85),(R u101 Z2320 101),(R Z3258 u123 123)⟩,⟨(R u65 Z440 65),Z1546,Z2415,Z3569⟩,⟨Z671,(R u100 Z1801 100),Z2639,Z3817⟩,⟨(R u21 (R u1 Z849 1) 21),(R u56 Z2019 56),(R u121 Z2941 121),Z3961⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4115,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u121 Z1277 121),Z2346,Z3322⟩,⟨Z492,Z1572,Z2435,Z3618⟩,⟨Z718,(R (R u100 Z1869 100) u108 108),(R u37 (R u21 Z2710 21) 37),Z3862⟩,⟨(R u20 Z944 20),(R u57 Z2070 57),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),(R Z2167 u108 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4148,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1364 u28 28) u59 59),Z2374,Z3452⟩,⟨(R u76 Z603 76),(R u37 (R u1 Z1672 1) 37),(R Z2486 u108 108),Z3715⟩,⟨(R Z775 u75 75),(R u101 Z1934 101),(R u56 Z2813 56),Z3897⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4052,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1109 85),(R u44 Z2235 44),Z3209⟩,⟨Z401,(R u85 Z1481 85),Z2394,Z3517⟩,⟨Z645,(R u114 Z1757 114),(R u114 Z2592 114),Z3761⟩,⟨Z807,(R u101 Z1985 101),(R u57 Z2923 57),Z3945⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4089,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1171 85),Z2330,(R Z3263 u123 123)⟩,⟨(R Z455 u75 75),Z1553,Z2420,Z3575⟩,⟨(R Z694 u30 30),Z1817,(R Z2645 u123 123),Z3828⟩,⟨(R u85 (R u65 Z875 65) 85),(R u56 Z2031 56),(R (R u121 Z2945 121) u123 123),Z3967⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4121,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2351,Z3328⟩,⟨(R u76 Z498 76),Z1595,(R u44 Z2446 44),Z3635⟩,⟨Z722,(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101),Z3868⟩,⟨Z956,(R u121 Z2096 121),(R (R Z3101 u108 108) u123 123),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4036,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),(R u44 Z2175 44),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z334,Z4153,Z334,Z334⟩,(R Z1389 u123 123),Z2379,Z3460⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u101 (R u65 Z1698 65) 101),(R u121 (R u114 Z2516 114) 121),Z3724⟩,⟨(R u32 Z780 32),(R u101 Z1938 101),Z2824,Z3907⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4058,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1140 21),(R u37 Z2285 37),(R (R Z3232 u59 59) u64 64)⟩,⟨Z405,(R u85 Z1493 85),Z2402,Z3524⟩,⟨Z651,Z1785,Z2613,Z3769⟩,⟨(R u76 Z814 76),(R u101 Z1995 101),(R u57 Z2928 57),Z3951⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4094,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1242 57),Z2336,Z3302⟩,⟨Z476,(R u32 Z1558 32),Z2426,Z3589⟩,⟨Z700,(R u100 Z1850 100),(R u56 (R u20 Z2654 20) 56),Z3833⟩,⟨(R Z908 u50 50),Z2046,(R u121 Z2976 121),Z3972⟩⟩,⟨⟨⟨Z264,Z4126,Z264,Z264⟩,Z1317,Z2359,Z3339⟩,⟨Z502,Z1599,Z2464,Z3651⟩,⟨Z734,(R u101 Z1894 101),Z2753,Z3876⟩,⟨Z981,(R u121 Z2109 121),(R u57 Z3106 57),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4004,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R u20 Z1010 20) u24 24) u28 28),(R Z2142 u58 58),(R u121 Z3132 121)⟩,⟨⟨Z291,Z4132,Z291,Z291⟩,Z1337,Z2367,Z3395⟩,⟨Z528,(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),Z2475,Z3668⟩,⟨Z748,Z1905,(R u114 Z2797 114),Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4043,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1083 21),(R (R (R Z2219 u75 75) u108 108) u123 123),Z3199⟩,⟨⟨(R Z350 u69 69),Z4160,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u76 Z1423 76),Z2386,Z3491⟩,⟨Z618,(R u100 Z1749 100),(R u114 Z2579 114),Z3742⟩,⟨(R u32 Z791 32),Z1958,(R Z2855 u120 120),Z3915⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4064,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1157 85),(R u101 Z2311 101),Z3245⟩,⟨(R u1 Z421 1),Z1543,Z2412,Z3564⟩,⟨(R Z668 u69 69),(R u100 Z1798 100),(R Z2620 u59 59),Z3789⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2000 101),(R u121 Z2934 121),Z3958⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4101,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u121 Z1268 121),Z2343,Z3317⟩,⟨(R u76 Z488 76),(R u32 Z1563 32),Z2432,Z3615⟩,⟨Z707,(R (R u100 Z1866 100) u108 108),(R u100 Z2681 100),Z3859⟩,⟨Z936,(R Z2061 u120 120),(R u121 (R u114 Z2981 114) 121),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4011,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2164 u108 108),(R u121 Z3144 121)⟩,⟨⟨(R Z298 u69 69),Z4138,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1341,Z2371,Z3441⟩,⟨Z532,(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),(R Z2482 u108 108),Z3707⟩,⟨(R Z771 u75 75),(R u37 Z1913 37),Z2806,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),(R u44 Z2224 44),Z3206⟩,⟨⟨(R Z374 u24 24),Z4167,(R Z374 u24 24),(R Z374 u24 24)⟩,(R u21 Z1467 21),Z2390,Z3510⟩,⟨(R Z639 u5 5),(R u100 Z1753 100),(R u114 Z2589 114),Z3756⟩,⟨(R Z799 u12 12),(R u37 Z1970 37),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3941⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4084,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),(R u101 Z2322 101),(R Z3259 u123 123)⟩,⟨(R u65 Z441 65),(R Z1547 u96 96),Z2416,Z3570⟩,⟨Z678,Z1808,(R Z2641 u123 123),Z3823⟩,⟨(R u85 (R u65 Z862 65) 85),(R u56 Z2025 56),(R u121 Z2942 121),Z3962⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4117,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1282,Z2347,Z3323⟩,⟨Z495,Z1579,Z2437,Z3619⟩,⟨Z719,(R (R u100 Z1870 100) u108 108),(R u37 (R u21 Z2716 21) 37),Z3863⟩,⟨(R u20 Z945 20),(R u57 Z2076 57),Z3091,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4015,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1064 85),Z2168,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z331,Z4149,Z331,Z331⟩,(R (R Z1365 u28 28) u59 59),Z2375,Z3454⟩,⟨(R u76 Z605 76),(R u37 (R u1 Z1677 1) 37),(R Z2487 u108 108),Z3716⟩,⟨(R Z776 u75 75),(R u101 Z1935 101),(R u56 Z2814 56),Z3901⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4054,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1110 85),(R u44 (R (R Z2247 u12 12) u36 36) 44),Z3210⟩,⟨Z402,(R u85 Z1487 85),Z2398,Z3519⟩,⟨Z647,(R u114 Z1758 114),(R u114 Z2593 114),Z3762⟩,⟨(R u76 Z808 76),(R u101 Z1986 101),(R u57 Z2924 57),Z3947⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4090,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1230 u84 84) u96 96) u120 120),Z2332,Z3291⟩,⟨Z459,(R u32 Z1554 32),Z2421,Z3577⟩,⟨(R Z696 u30 30),(R u100 Z1845 100),(R Z2646 u123 123),Z3829⟩,⟨Z883,(R Z2033 u36 36),(R u121 Z2973 121),Z3968⟩⟩,⟨⟨⟨Z258,Z4122,Z258,Z258⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2353,Z3331⟩,⟨(R u76 Z499 76),Z1596,(R u44 Z2448 44),Z3644⟩,⟨Z723,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101),Z3873⟩,⟨Z962,(R u121 Z2100 121),(R (R Z3102 u108 108) u123 123),Z3992⟩⟩⟩,⟨⟨⟨⟨Z35,Z4037,Z35,Z35⟩,(R u85 Z1069 85),(R u44 Z2177 44),Z3187⟩,⟨⟨Z335,Z4156,Z335,Z335⟩,(R (R Z1390 u75 75) u123 123),Z2380,Z3467⟩,⟨(R (R u76 (R Z614 u75 75) 76) u108 108),(R u101 (R u65 Z1703 65) 101),(R u114 Z2568 114),Z3725⟩,⟨Z781,(R u101 Z1939 101),Z2849,Z3908⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4059,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),(R u37 Z2296 37),(R (R Z3233 u59 59) u64 64)⟩,⟨Z406,Z1496,Z2404,Z3525⟩,⟨Z656,(R Z1787 u36 36),(R Z2615 u59 59),Z3774⟩,⟨(R u76 Z816 76),(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3952⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4097,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u57 Z1245 57),Z2339,(R (R Z3312 u96 96) u120 120)⟩,⟨Z478,(R u32 Z1559 32),Z2427,Z3591⟩,⟨Z701,(R u100 Z1854 100),(R u20 Z2656 20),Z3835⟩,⟨(R u114 Z927 114),(R u100 Z2048 100),(R u121 (R u114 Z2977 114) 121),Z3974⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4127,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1325,Z2361,Z3341⟩,⟨Z503,(R Z1600 u96 96),Z2465,Z3661⟩,⟨Z735,(R u101 Z1895 101),(R u56 Z2767 56),Z3877⟩,⟨Z982,Z2112,(R u57 Z3111 57),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R u20 Z1011 20) u24 24) u28 28),Z2150,(R u121 Z3137 121)⟩,⟨⟨Z293,Z4134,Z293,Z293⟩,Z1338,Z2368,Z3408⟩,⟨Z529,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2476,Z3670⟩,⟨Z749,(R u37 Z1907 37),(R u114 Z2798 114),Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4044,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1102 u24 24) u30 30),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3200⟩,⟨⟨(R Z352 u69 69),Z4161,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u76 Z1430 76),Z2387,Z3501⟩,⟨Z619,(R u114 (R u100 Z1750 100) 114),(R u114 Z2583 114),Z3746⟩,⟨Z792,(R u37 Z1959 37),(R Z2856 u120 120),Z3916⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4081,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1158 85),(R u101 Z2313 101),Z3246⟩,⟨Z429,Z1544,Z2413,Z3566⟩,⟨(R Z669 u69 69),(R u100 Z1799 100),Z2630,Z3792⟩,⟨(R u21 (R u1 Z842 1) 21),Z2009,(R u121 Z2939 121),Z3959⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4102,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u121 Z1271 121),Z2344,Z3318⟩,⟨(R u76 Z489 76),Z1565,Z2433,Z3616⟩,⟨Z709,(R u100 Z1867 100),(R u114 (R u100 Z2687 100) 114),Z3860⟩,⟨(R u20 Z941 20),Z2064,(R u121 Z2982 121),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4012,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),(R Z2165 u108 108),Z3155⟩,⟨⟨Z308,Z4139,Z308,Z308⟩,Z1358,Z2372,Z3447⟩,⟨(R Z534 u12 12),Z1659,(R Z2483 u108 108),Z3708⟩,⟨(R Z772 u75 75),(R u101 Z1932 101),(R u56 Z2811 56),Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4049,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),(R u44 Z2226 44),Z3207⟩,⟨Z386,(R Z1470 u30 30),Z2391,Z3512⟩,⟨(R Z643 u5 5),(R u114 (R u100 Z1754 100) 114),(R u114 Z2590 114),Z3758⟩,⟨(R u76 Z804 76),(R u37 Z1972 37),(R (R u56 (R Z2884 u24 24) 56) u64 64),Z3942⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4085,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1169 85),Z2325,(R Z3260 u123 123)⟩,⟨(R u65 Z449 65),(R Z1548 u96 96),Z2417,Z3572⟩,⟨Z684,Z1809,(R Z2642 u123 123),Z3826⟩,⟨(R u85 (R u65 Z868 65) 85),Z2026,(R u121 Z2943 121),Z3964⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4118,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1288,Z2348,Z3325⟩,⟨(R u76 Z496 76),Z1591,Z2439,Z3620⟩,⟨Z720,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37),Z3864⟩,⟨(R u20 Z946 20),(R u57 Z2080 57),Z3096,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),(R Z2169 u108 108),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z332,Z4151,Z332,Z332⟩,(R (R Z1366 u28 28) u59 59),Z2376,Z3456⟩,⟨(R u76 Z608 76),(R u37 (R u1 Z1678 1) 37),Z2488,Z3719⟩,⟨Z777,(R u101 Z1936 101),(R u56 Z2815 56),Z3902⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),(R u44 (R (R Z2248 u12 12) u36 36) 44),Z3211⟩,⟨Z403,(R u85 Z1488 85),Z2399,Z3521⟩,⟨Z648,Z1765,Z2594,Z3763⟩,⟨(R u76 Z810 76),(R u101 Z1987 101),(R u57 Z2925 57),Z3948⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4092,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,Z2333,Z3293⟩,⟨Z465,(R u32 Z1556 32),Z2424,Z3578⟩,⟨(R Z697 u30 30),(R u100 Z1847 100),Z2647,Z3830⟩,⟨(R u20 Z894 20),(R u100 Z2042 100),(R u121 (R u114 Z2974 114) 121),Z3970⟩⟩,⟨⟨⟨Z261,Z4123,Z261,Z261⟩,(R (R Z1312 u28 28) u58 58),Z2356,Z3333⟩,⟨(R u76 Z500 76),Z1597,(R u44 Z2453 44),Z3645⟩,⟨Z724,(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101),Z3874⟩,⟨Z979,(R u121 Z2102 121),(R (R Z3103 u108 108) u123 123),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4039,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1073 85),(R u44 Z2179 44),Z3192⟩,⟨⟨Z344,Z4157,Z344,Z344⟩,(R (R Z1391 u75 75) u123 123),Z2381,Z3470⟩,⟨(R (R u76 (R Z615 u75 75) 76) u108 108),(R u101 (R u65 Z1704 65) 101),(R u114 Z2570 114),Z3727⟩,⟨(R u32 Z785 32),(R u101 Z1940 101),Z2850,Z3909⟩⟩,⟨⟨⟨Z87,Z4060,Z87,Z87⟩,(R u21 Z1145 21),Z2299,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u1 Z408 1),Z1532,Z2406,Z3531⟩,⟨Z657,(R Z1788 u36 36),(R Z2616 u59 59),Z3784⟩,⟨Z818,(R u101 Z1997 101),(R u121 Z2931 121),Z3954⟩⟩,⟨⟨⟨Z141,Z4098,Z141,Z141⟩,(R u57 Z1248 57),Z2340,(R (R Z3314 u96 96) u120 120)⟩,⟨Z479,(R u32 Z1560 32),Z2428,Z3610⟩,⟨Z702,(R u100 Z1856 100),(R u56 (R u20 Z2665 20) 56),Z3841⟩,⟨(R u114 Z928 114),(R u100 Z2050 100),(R u121 Z2978 121),Z3975⟩⟩,⟨⟨⟨Z284,Z4128,Z284,Z284⟩,Z1328,Z2362,Z3351⟩,⟨Z504,(R Z1601 u96 96),Z2469,Z3663⟩,⟨Z737,(R u101 Z1898 101),(R u56 Z2768 56),Z3878⟩,⟨(R Z983 u84 84),Z2117,(R u57 Z3112 57),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R u20 Z1014 20) u24 24) u28 28),Z2152,(R u121 Z3138 121)⟩,⟨⟨(R Z296 u69 69),Z4135,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1339,Z2369,Z3412⟩,⟨Z530,(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),Z2477,Z3689⟩,⟨Z753,(R u37 Z1908 37),Z2799,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4045,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3204⟩,⟨⟨Z353,Z4165,Z353,Z353⟩,(R u76 Z1436 76),Z2388,Z3508⟩,⟨Z621,(R u100 Z1751 100),(R u114 Z2586 114),Z3752⟩,⟨(R u32 Z793 32),(R u37 Z1960 37),(R (R u56 Z2880 56) u64 64),Z3917⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4082,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1166 85),(R u101 Z2317 101),Z3252⟩,⟨(R u65 Z437 65),Z1545,Z2414,Z3568⟩,⟨(R Z670 u69 69),(R u100 Z1800 100),Z2636,Z3816⟩,⟨(R u21 (R u1 Z847 1) 21),Z2011,(R u121 Z2940 121),Z3960⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4114,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u121 Z1274 121),Z2345,Z3321⟩,⟨Z491,Z1570,Z2434,Z3617⟩,⟨Z715,(R (R u100 Z1868 100) u108 108),Z2700,Z3861⟩,⟨(R u20 Z943 20),(R u57 Z2067 57),Z3052,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1061 85),(R Z2166 u108 108),Z3158⟩,⟨⟨Z320,Z4140,Z320,Z320⟩,(R (R Z1363 u28 28) u59 59),Z2373,Z3449⟩,⟨(R u76 Z602 76),(R u37 (R u1 Z1666 1) 37),(R Z2484 u108 108),Z3713⟩,⟨(R Z773 u75 75),(R u101 Z1933 101),(R u56 Z2812 56),Z3896⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4051,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),(R u44 Z2229 44),Z3208⟩,⟨Z400,(R u85 Z1475 85),Z2392,Z3515⟩,⟨(R Z644 u5 5),(R u114 Z1755 114),(R u114 Z2591 114),Z3759⟩,⟨Z805,(R u37 Z1974 37),(R (R u56 (R Z2885 u24 24) 56) u64 64),Z3944⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4086,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1170 85),Z2329,(R Z3262 u123 123)⟩,⟨(R u65 Z450 65),(R Z1550 u96 96),Z2418,Z3574⟩,⟨Z686,Z1811,(R Z2644 u123 123),Z3827⟩,⟨(R u85 (R u65 Z873 65) 85),(R u56 Z2027 56),(R u121 Z2944 121),Z3965⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4119,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1296,Z2349,Z3327⟩,⟨(R u76 Z497 76),Z1592,(R u44 Z2442 44),Z3632⟩,⟨Z721,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37),Z3866⟩,⟨Z954,(R u121 Z2093 121),(R (R Z3099 u108 108) u123 123),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),Z2170,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z333,Z4152,Z333,Z333⟩,Z1372,Z2378,Z3458⟩,⟨(R u76 (R Z612 u75 75) 76),(R u101 (R u65 Z1692 65) 101),(R Z2511 u50 50),Z3722⟩,⟨Z779,(R u101 Z1937 101),Z2823,Z3904⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1112 85),(R u37 Z2278 37),Z3231⟩,⟨Z404,(R u85 Z1490 85),Z2401,Z3522⟩,⟨Z650,Z1782,Z2610,Z3764⟩,⟨Z812,(R u101 Z1988 101),(R u57 Z2927 57),Z3950⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4093,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1239 57),Z2335,Z3296⟩,⟨Z469,(R u32 Z1557 32),Z2425,Z3579⟩,⟨Z698,(R u100 Z1848 100),(R u56 Z2652 56),Z3832⟩,⟨(R u20 Z897 20),(R u100 Z2044 100),(R u121 Z2975 121),Z3971⟩⟩,⟨⟨⟨Z262,Z4124,Z262,Z262⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2358,Z3337⟩,⟨(R u76 Z501 76),Z1598,(R Z2459 u64 64),Z3649⟩,⟨Z730,(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101),Z3875⟩,⟨Z980,(R u121 Z2106 121),Z3105,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4040,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),(R Z2196 u59 59),Z3197⟩,⟨⟨Z346,Z4158,Z346,Z346⟩,(R (R Z1392 u75 75) u123 123),Z2382,Z3473⟩,⟨(R (R u76 (R Z616 u75 75) 76) u108 108),Z1712,(R u114 Z2573 114),Z3735⟩,⟨Z786,(R u101 Z1941 101),Z2851,Z3911⟩⟩,⟨⟨⟨Z88,Z4062,Z88,Z88⟩,(R Z1154 u24 24),(R u101 Z2304 101),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z411 1),Z1533,Z2409,Z3540⟩,⟨(R Z665 u69 69),(R u100 Z1796 100),(R Z2618 u59 59),Z3786⟩,⟨(R u76 Z821 76),(R u101 Z1998 101),(R u121 Z2932 121),Z3955⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4099,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u57 Z1251 57),Z2341,(R (R Z3315 u96 96) u120 120)⟩,⟨(R Z481 u12 12),(R u32 Z1561 32),Z2429,Z3613⟩,⟨Z704,(R u100 Z1860 100),(R u114 Z2675 114),Z3854⟩,⟨(R u114 Z929 114),Z2052,(R u121 Z2979 121),Z3976⟩⟩,⟨⟨⟨Z287,Z4130,Z287,Z287⟩,Z1335,Z2365,Z3372⟩,⟨Z510,(R Z1603 u96 96),Z2470,Z3665⟩,⟨Z742,(R u101 Z1901 101),(R Z2778 u50 50),Z3879⟩,⟨(R Z984 u84 84),Z2124,(R u57 Z3117 57),Z4000⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
