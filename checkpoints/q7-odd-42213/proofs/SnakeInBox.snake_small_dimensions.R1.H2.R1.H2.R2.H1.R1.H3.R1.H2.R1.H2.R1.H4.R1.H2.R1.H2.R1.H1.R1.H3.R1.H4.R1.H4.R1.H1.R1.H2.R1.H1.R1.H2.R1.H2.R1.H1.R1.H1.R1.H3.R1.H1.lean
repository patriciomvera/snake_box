import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2755658 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 4228243471) (lf 51132995510293) (lf 8523833403)) (node (lf 96216999387271) (lf 9002857885867424759972) (lf 121510733455517) (lf 3244331)) (node (lf 180244) (lf 35738356244535) (lf 9003056068993060733092) (lf 123155772080156)) (node (lf 10847144907794660253702) (lf 181425459019852) (lf 62129856946225) (lf 10847144907794660253702))) (node (node (lf 11074084997) (lf 35737416622097) (lf 531476438915366934) (lf 572024230268092478)) (node (lf 1812111379) (lf 135801968320663) (lf 6376087639) (lf 3293509)) (node (lf 6936696433977169445004) (lf 96114251527134608856891438) (lf 9076843046387410583718) (lf 139650057355316)) (node (lf 22542605918217) (lf 13758931085) (lf 974899) (lf 22542605918217))) (node (node (lf 9597689991) (lf 106114751766697) (lf 15034163412) (lf 141303352131776)) (node (lf 5704425477) (lf 8254890043) (lf 53332622934096) (lf 3277149)) (node (lf 123156108116112) (lf 106115691421873) (lf 132507057823949) (lf 131954281152576)) (node (lf 483375) (lf 13893165199) (lf 2023603) (lf 483375))) (node (node (lf 92918464454791) (lf 12550840499) (lf 6510321755) (lf 3260687)) (node (lf 3691175955) (lf 4362575917) (lf 15504023779) (lf 3219847)) (node (lf 125906229469349) (lf 125908377182341) (lf 13503584177088541343790) (lf 126458199326806)) (node (lf 15906250925) (lf 132506252353681) (lf 8523800663) (lf 15906250925)))) (node (node (node (lf 9798992004) (lf 12819243183) (lf 50583239688212) (lf 139654822838458)) (node (lf 44533509398541) (lf 9002857885867424645268) (lf 121510330736797) (lf 3178801)) (node (lf 6107144219) (lf 4362592311) (lf 56631493189671) (lf 139648446742556)) (node (lf 127005338443943) (lf 14631420108) (lf 62129789599792) (lf 127005338443943))) (node (node (lf 11074183301) (lf 62125695672361) (lf 122610110881943) (lf 9445881521099734106334)) (node (lf 14161207443) (lf 9076626847213796245654) (lf 8523604055) (lf 3342663)) (node (lf 8117414157133615890572) (lf 140200686117047) (lf 132506789404841) (lf 117659958689846)) (node (lf 22542538801160) (lf 1695823) (lf 811091) (lf 22542538801160))) (node (node (lf 13355835527) (lf 106114751733905) (lf 6376087635) (lf 3227907)) (node (lf 83418980840616371454885892) (lf 16845889723) (lf 141302345490649) (lf 3178861)) (node (lf 55528357437477) (lf 9445602264933595545776) (lf 131957301805228) (lf 1835104)) (node (lf 1532079) (lf 62128917192783) (lf 1859795) (lf 1532079))) (node (node (lf 1155085) (lf 12550824083) (lf 53332555767885) (lf 3293461)) (node (lf 712727) (lf 4094009373) (lf 55531981545509) (lf 117657408552976)) (node (lf 125906229436549) (lf 56630687948871) (lf 132507192058031) (lf 131956428636256)) (node (lf 12684992653) (lf 5704933395) (lf 7986667575) (lf 12684992653)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 8117540287063797563540) (lf 8188166204)) (node (lf 6493974569610265067656) (lf 531458844581576742) (lf 6510338139) (lf 3178813)) (node (lf 102265051635858) (lf 8523358271) (lf 531481387455791142) (lf 131952670539816)) (node (lf 100617059360903) (lf 7315529805) (lf 132507192074417) (lf 100617059360903))) (node (node (lf 1105927) (lf 62125695639569) (lf 8191327264458147414166) (lf 9445881518900173848766)) (node (lf 1946329107) (lf 101717107974313) (lf 123710025162959) (lf 3260747)) (node (lf 51681207468054) (lf 1144019871287689390) (lf 1941613) (lf 131953610063926)) (node (lf 101716168319113) (lf 5436465167) (lf 2023669) (lf 101716168319113))) (node (node (lf 7305658333200028598407) (lf 8855234388183685070992) (lf 14967070931) (lf 3293443)) (node (lf 99516339626117) (lf 1548349) (lf 9445746397716005191888) (lf 3162479)) (node (lf 55528894341157) (lf 9445602263833815416992) (lf 62129856897103) (lf 2080894)) (node (lf 4094042157) (lf 62128917192721) (lf 16443547861) (lf 4094042157))) (node (node (lf 95118293082253) (lf 32988906012708) (lf 53332555702301) (lf 3227941)) (node (lf 47832446984211) (lf 103916399665309) (lf 55531914428452) (lf 131951059927056)) (node (lf 30239724216359) (lf 1468229558850871302) (lf 140203773452495) (lf 131956831289446)) (node (lf 1433647) (lf 14430150867) (lf 16577781975) (lf 1433647)))) (node (node (node (lf 4630814725) (lf 1450033) (lf 9003002018649834291348) (lf 69826438225983)) (node (lf 7674638256168252850312) (lf 105015777091751) (lf 69825498701903) (lf 3277119)) (node (lf 1286173) (lf 4228309039) (lf 128108608413863) (lf 1474612)) (node (lf 1035923583082487942) (lf 14027432133) (lf 9445818464106941382832) (lf 1035923583082487942))) (node (node (lf 1543626759) (lf 106114751783081) (lf 9076798001593970114710) (lf 141304358772929)) (node (lf 1946329093) (lf 105565532897448) (lf 140202699579599) (lf 3211601)) (node (lf 123705863938193) (lf 4362584124) (lf 7584194605) (lf 117660629778496)) (node (lf 8560118009301034123400) (lf 14027448519) (lf 2007219) (lf 8560118009301034123400))) (node (node (lf 1140924421) (lf 3557187603) (lf 16846119067) (lf 3227913)) (node (lf 810733704834072708) (lf 4094124061) (lf 9445746397715736690848) (lf 3309935)) (node (lf 10773348927599370608644) (lf 1459212463857246212) (lf 69826438291535) (lf 126458065109076)) (node (lf 7315365933) (lf 123709085573265) (lf 974951) (lf 7315365933))) (node (node (lf 918828891648401540) (lf 103916265447589) (lf 6241755165) (lf 3227943)) (node (lf 118209782145159) (lf 103915996946589) (lf 128108474179749) (lf 105563585773596)) (node (lf 56627600613383) (lf 117661570228358) (lf 1080995317645164718) (lf 56627600613383)) (node (lf 7449485359) (lf 14430134419) (lf 1040507) (lf 7449485359))))) (node (node (node (node (lf 1106053) (lf 7449600047) (lf 50583239802948) (lf 17114816731)) (node (lf 113809185431687) (lf 9002857885867424759956) (lf 123709890928845) (lf 3260715)) (node (lf 1476558856) (lf 4362592315) (lf 9003074083391570215076) (lf 125354795368476)) (node (lf 10847144912193109417990) (lf 1695949) (lf 62129722499121) (lf 10847144912193109417990))) (node (node (lf 13221568645) (lf 62126769446959) (lf 531472590289027094) (lf 572022031244836926)) (node (lf 10134659219) (lf 7010591510958326464662) (lf 8523604059) (lf 3342661)) (node (lf 8117288054694580748428) (lf 106115691405495) (lf 9076870067985174806694) (lf 105565330604086)) (node (lf 26940786663433) (lf 15906611405) (lf 1007715) (lf 26940786663433))) (node (node (lf 10134560903) (lf 132503030833321) (lf 6376104027) (lf 3162371)) (node (lf 5704687637) (lf 12819341499) (lf 6510329948) (lf 3318163)) (node (lf 123158188531868) (lf 141300197744829) (lf 132507057823917) (lf 139650862661696)) (node (lf 163831125229612) (lf 16040845519) (lf 2056419) (lf 163831125229612))) (node (node (lf 92918464454789) (lf 12148170899) (lf 53332555816989) (lf 3293455)) (node (lf 5838659603) (lf 4362575901) (lf 15436906723) (lf 92368640737296)) (node (lf 125905424130181) (lf 116561924366468) (lf 13503584176538181550126) (lf 139652339056726)) (node (lf 12684992677) (lf 1728595) (lf 8523800631) (lf 12684992677)))) (node (node (node (lf 1089541) (lf 11879702671) (lf 119311307530437) (lf 8255152189)) (node (lf 360297316978098184) (lf 1499191) (lf 1826911) (lf 3211569)) (node (lf 10404369013426366930962) (lf 69823350956087) (lf 61029808136231) (lf 1376296)) (node (lf 100616656707719) (lf 1679437) (lf 62129655382064) (lf 100616656707719))) (node (node (lf 13221666949) (lf 62126769446957) (lf 122609976631495) (lf 9445881521099734106302)) (node (lf 14161240211) (lf 9076653869361651826838) (lf 8523604047) (lf 3162443)) (node (lf 6375858199) (lf 140200686117039) (lf 132506789388457) (lf 123157516910646)) (node (lf 26391030841352) (lf 5436465223) (lf 811059) (lf 26391030841352))) (node (node (lf 11208417415) (lf 132504104607913) (lf 4501428942933745877018) (lf 3252619)) (node (lf 99516339626131) (lf 12550824091) (lf 123709890961617) (lf 3244397)) (node (lf 29139809902597) (lf 9445602264933595545760) (lf 130307430383788) (lf 1867876)) (node (lf 12483674284) (lf 53331750412305) (lf 1859763) (lf 12483674284))) (node (node (lf 9887797121271134789636) (lf 1482805) (lf 6510321749) (lf 3277083)) (node (lf 3691175943) (lf 95507501207548606221221916) (lf 59930162274341) (lf 123154966773776)) (node (lf 810742502202318980) (lf 56630151012359) (lf 140203907735759) (lf 139653010145376)) (node (lf 15906349229) (lf 6107619411) (lf 17114783975) (lf 15906349229)))) (node (node (node (lf 1409392645) (lf 16040583343) (lf 9003002018649834406036) (lf 8188035132)) (node (lf 7674566190327676371080) (lf 531458844581576726) (lf 53332690001999) (lf 3244349)) (node (lf 119857237680274) (lf 4228341815) (lf 531485236082032678) (lf 139649252048936)) (node (lf 127005875364007) (lf 6241755205) (lf 9445818464107210014928) (lf 127005875364007))) (node (node (lf 1543577607) (lf 62126769446929) (lf 9076798002144061571222) (lf 9408965512754617893054)) (node (lf 3556941843) (lf 106115288719529) (lf 140202833862871) (lf 3293515)) (node (lf 51681207468046) (lf 1581121) (lf 7584194661) (lf 139650191573046)) (node (lf 128105521160329) (lf 6375989319) (lf 2056437) (lf 128105521160329))) (node (node (lf 1122313) (lf 1466419) (lf 16846151899) (lf 3326211)) (node (lf 117108525670533) (lf 35738222026805) (lf 8302034753247350751392) (lf 3211631)) (node (lf 55528894275589) (lf 1613893) (lf 62129856897071) (lf 117661971955796)) (node (lf 7315267629) (lf 12396644407632502292496) (lf 16443547829) (lf 7315267629))) (node (node (lf 112710479126669) (lf 32988906012692) (lf 6510321693) (lf 3309861)) (node (lf 5838921751) (lf 106115557138605) (lf 59380406452260) (lf 92369446043676)) (node (lf 56628003282983) (lf 127008023109831) (lf 140203773452463) (lf 139653412798566)) (node (lf 3288719399) (lf 14698586323) (lf 16577781943) (lf 3288719399)))) (node (node (node (lf 2508919334607006007301) (lf 35737416622121) (lf 1761367) (lf 572024230805094494)) (node (lf 7674638256168252833928) (lf 101717107859607) (lf 6510338127) (lf 3350935)) (node (lf 51131384569877) (lf 69823216672815) (lf 131407143297191) (lf 123157382692916)) (node (lf 1035927981531652230) (lf 15906513101) (lf 9445818463007429755056) (lf 1035927981531652230))) (node (node (lf 2617434119) (lf 132503030849705) (lf 123709622509781) (lf 141303419248833)) (node (lf 3557007381) (lf 4228358203) (lf 1144036915530088654) (lf 3244369)) (node (lf 123708011454621) (lf 4362584112) (lf 7315693645) (lf 123158187999296)) (node (lf 8560118009301034107016) (lf 16040730831) (lf 2056439) (lf 8560118009301034107016))) (node (node (lf 2751537157) (lf 3959873587) (lf 9224371956933029675162) (lf 3260685)) (node (lf 954848892909928580) (lf 35738221977645) (lf 9445746396616225063072) (lf 3342703)) (node (lf 99517413531813) (lf 1459221259950268420) (lf 69826438291503) (lf 139652204838996)) (node (lf 3984766962290204639244) (lf 132505178595473) (lf 974935) (lf 3984766962290204639244))) (node (node (lf 918828892453707908) (lf 103916265447573) (lf 105180088500219139439820828) (lf 3309863)) (node (lf 100065692762246) (lf 864795044787617948) (lf 9003074085041039229124) (lf 1277980)) (node (lf 30239724199943) (lf 126457663250566) (lf 1144046262788145326) (lf 30239724199943)) (node (lf 4228243495) (lf 981902380739747986) (lf 1007707) (lf 4228243495))))) (node (node (node (node (lf 1204357) (lf 4058562945784431820814) (lf 50583239802900) (lf 17114816699)) (node (lf 113261375774854) (lf 9002839869819446395028) (lf 123709890928797) (lf 3309867)) (node (lf 180232) (lf 69823350956091) (lf 9003074085041038983332) (lf 126454307012636)) (node (lf 100617059377319) (lf 1794253) (lf 62129789829200) (lf 100617059377319))) (node (node (lf 11074117765) (lf 35737416605737) (lf 531476438915268630) (lf 140204578824415)) (node (lf 14161191059) (lf 9076653869361651925158) (lf 69825364418639) (lf 3211591)) (node (lf 8117414157133615939732) (lf 140200686117051) (lf 132506789404901) (lf 1490998)) (node (lf 26940786647049) (lf 15906480269) (lf 1007699) (lf 26940786647049))) (node (node (lf 11208302727) (lf 106114751766673) (lf 6241869907) (lf 3187075)) (node (lf 46732801187861) (lf 12685107355) (lf 6510329936) (lf 3228003)) (node (lf 1351717) (lf 141300197744801) (lf 132507057627309) (lf 1736788)) (node (lf 1433773) (lf 16040714383) (lf 2056403) (lf 1433773))) (node (node (lf 79174032212100) (lf 12550856883) (lf 6241869909) (lf 3178773)) (node (lf 188423) (lf 4094074925) (lf 1876069) (lf 100065222246416)) (node (lf 99517413499013) (lf 125358017388676) (lf 140203907735783) (lf 125359358771296)) (node (lf 11611185293) (lf 5839167571) (lf 7986798679) (lf 11611185293)))) (node (node (node (lf 1409359877) (lf 16040468655) (lf 117112149942421) (lf 7315628093)) (node (lf 88520417992841) (lf 34638307581975) (lf 53332690034775) (lf 3244337)) (node (lf 102814874558611) (lf 4362592303) (lf 531485236082262086) (lf 116559507521576)) (node (lf 127005875314855) (lf 5436448837) (lf 141303419363565) (lf 127005875314855))) (node (node (lf 13221798021) (lf 35737416572945) (lf 118211661586583) (lf 9445881521099733975230)) (node (lf 7748434236364146507923) (lf 9076653868811560468630) (lf 123710025195735) (lf 3195211)) (node (lf 34086605471758) (lf 140200551866551) (lf 131957033582820) (lf 125356540198966)) (node (lf 26391030824968) (lf 6376005711) (lf 679987) (lf 26391030824968))) (node (node (lf 13355901063) (lf 132504104607889) (lf 14832853203) (lf 3260675)) (node (lf 117108525670547) (lf 16845856923) (lf 123709890961569) (lf 3309933)) (node (lf 55528894308389) (lf 9445602264933595480224) (lf 1957999) (lf 1884262)) (node (lf 1417261) (lf 62128917192781) (lf 1728691) (lf 1417261))) (node (node (lf 86321394720901) (lf 29140480991253) (lf 53332555767837) (lf 3178789)) (node (lf 5838659591) (lf 106115557187765) (lf 59380406698052) (lf 125353990062096)) (node (lf 1026915284316102788) (lf 56630687883271) (lf 140203907735727) (lf 131956697071716)) (node (lf 15906218125) (lf 5839151123) (lf 17114783959) (lf 15906218125)))) (node (node (node (lf 2483200005) (lf 16040452239) (lf 9002984002601856041108) (lf 7248511036)) (node (lf 7674638247921714299016) (lf 531454995955236886) (lf 69825498701911) (lf 3326269)) (node (lf 119859250954395) (lf 69823216705591) (lf 131407277777095) (lf 100067638165556)) (node (lf 127005875298439) (lf 7315497029) (lf 9445818464107210014896) (lf 127005875298439))) (node (node (lf 2617319431) (lf 91882494582086001678942224) (lf 9076770979996205891734) (lf 141304358904033)) (node (lf 5704425491) (lf 106115288703145) (lf 140202833862863) (lf 3342667)) (node (lf 51681207435278) (lf 35738356260913) (lf 62129722662957) (lf 1572928)) (node (lf 6789194545579406164104) (lf 7449731143) (lf 2007267) (lf 6789194545579406164104))) (node (node (lf 1140924423) (lf 3691421747) (lf 14967070875) (lf 3350935)) (node (lf 117110136348821) (lf 4362575931) (lf 9445746397716005191840) (lf 3244399)) (node (lf 10773132750418941878276) (lf 55531042086981) (lf 69826572574799) (lf 123159530176596)) (node (lf 4094009381) (lf 12396716465226540220432) (lf 16443416757) (lf 4094009381))) (node (node (lf 112711552835717) (lf 29140413874196) (lf 6241820749) (lf 3326245)) (node (lf 47832446984199) (lf 106115557138589) (lf 130307766132933) (lf 98966515908636)) (node (lf 30239321546759) (lf 127007486173319) (lf 131407143362735) (lf 139654083887216)) (node (lf 4228259887) (lf 14295916691) (lf 16577650871) (lf 4228259887)))) (node (node (node (lf 9463472261) (lf 26941189333009) (lf 531476438915366982) (lf 572024230805094462)) (node (lf 1204243) (lf 100617327796375) (lf 8523620447) (lf 3178821)) (node (lf 86322065875085) (lf 8523341879) (lf 9076870068535266394310) (lf 125356405981236)) (node (lf 1384489) (lf 14832738501) (lf 1007735) (lf 1384489))) (node (node (lf 4764917767) (lf 106114751783057) (lf 14564376788) (lf 141304291786976)) (node (lf 5704491029) (lf 4094124083) (lf 1843297) (lf 3227987)) (node (lf 123708011454609) (lf 4362567728) (lf 7315693613) (lf 125357211287616)) (node (lf 385069) (lf 14966972615) (lf 2023651) (lf 385069))) (node (node (lf 2751602697) (lf 3691405331) (lf 1810525) (lf 3162383)) (node (lf 1237015) (lf 35738221977629) (lf 6913040483) (lf 3252619)) (node (lf 95119098552453) (lf 125908377247941) (lf 69826438094895) (lf 123159664394326)) (node (lf 11879686309) (lf 132506252353741) (lf 974903) (lf 11879686309))) (node (node (lf 5301739535) (lf 101716973625493) (lf 123709890978005) (lf 3162411)) (node (lf 117657878806662) (lf 851282596235411612) (lf 9003074085041039229092) (lf 116558702215196)) (node (lf 56628540137479) (lf 126458200121478) (lf 1144045712428351662) (lf 56628540137479)) (node (lf 3154436111) (lf 1744981) (lf 1007675) (lf 3154436111))))) (node (node (node (node (lf 1204359) (lf 11879702695) (lf 46734747664404) (lf 16846119099)) (node (lf 1187857) (lf 9002857884217955877012) (lf 123709890863261) (lf 3326251)) (node (lf 163848) (lf 35738356211759) (lf 1892455) (lf 131951865233436)) (node (lf 96218610196615) (lf 1794255) (lf 62129789829168) (lf 96218610196615))) (node (node (lf 13221601413) (lf 26941055115281) (lf 119311441748167) (lf 140204578824383)) (node (lf 10403111059) (lf 9076653869361651925142) (lf 6376054863) (lf 3227975)) (node (lf 8117414155484147122316) (lf 106115691372719) (lf 128108608659625) (lf 116560447045686)) (node (lf 26391030841380) (lf 8707854109071898083468) (lf 1007667) (lf 26391030841380))) (node (node (lf 13355786375) (lf 132504104607917) (lf 8255152219) (lf 3195139)) (node (lf 46732801122309) (lf 16845873339) (lf 6510313552) (lf 3342691)) (node (lf 29140078370853) (lf 7121298999747529801888) (lf 130307497500845) (lf 1753174)) (node (lf 1532077) (lf 1712209) (lf 2056371) (lf 1532077))) (node (node (lf 92368171745412) (lf 12282388627) (lf 6241869853) (lf 3277077)) (node (lf 450583) (lf 4094074909) (lf 59930162520101) (lf 1179664)) (node (lf 125906229502117) (lf 1630279) (lf 132507192058063) (lf 126458870415456)) (node (lf 15906218149) (lf 6107603027) (lf 7986798647) (lf 15906218149)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 9003002018649834406084) (lf 8188166236)) (node (lf 97317584773257) (lf 279253416822489110) (lf 69825498701915) (lf 3260721)) (node (lf 120407060603027) (lf 69823350956079) (lf 531485236082262054) (lf 117659019165736)) (node (lf 127004935774343) (lf 6241787981) (lf 132507192107217) (lf 127004935774343))) (node (node (lf 7231862348606289805445) (lf 62126769446953) (lf 9076798002144061571270) (lf 9445881521099197104318)) (node (lf 1220629) (lf 106115288719541) (lf 140202833862875) (lf 3244363)) (node (lf 51678791516174) (lf 140200551833775) (lf 128108541542568) (lf 126456051843126)) (node (lf 97318121824421) (lf 7449747535) (lf 549504032302579762) (lf 97318121824421))) (node (node (lf 13356032135) (lf 8855301943827497320616) (lf 16846135515) (lf 3285391)) (node (lf 117110136283283) (lf 9224227824150620029082) (lf 123709890896033) (lf 3342701)) (node (lf 55528088969221) (lf 9445602264933327044768) (lf 69826572574823) (lf 1966192)) (node (lf 3288703013) (lf 53331750395921) (lf 9224480056518695862450) (lf 3288703013))) (node (node (lf 95117487743109) (lf 33538661720085) (lf 6510321741) (lf 3195173)) (node (lf 5838921751) (lf 106115557187741) (lf 59380406698020) (lf 126453501706256)) (node (lf 1368103) (lf 1468220762757849094) (lf 132507191861423) (lf 139653278580836)) (node (lf 8707709976289488437388) (lf 12470404365078758055954) (lf 17114783927) (lf 8707709976289488437388)))) (node (node (node (lf 4630683653) (lf 8781505959783715618958) (lf 9003002017000365523092) (lf 2089087)) (node (lf 7674638256168252850316) (lf 531458844581478422) (lf 6510338135) (lf 3244351)) (node (lf 119859250946194) (lf 8523341883) (lf 131407277777063) (lf 105565196386356)) (node (lf 819750800968704134) (lf 7315628109) (lf 9445818464107209818288) (lf 819750800968704134))) (node (node (lf 4764803079) (lf 91882494649641645491191824) (lf 9076798002144061472918) (lf 141304358904001)) (node (lf 46732801122323) (lf 101717040857256) (lf 140202699612375) (lf 3178833)) (node (lf 106113677893777) (lf 35738289143856) (lf 7584194637) (lf 116561118134336)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 2007251) (lf 8560118009301034123428))) (node (node (lf 2751537159) (lf 3959857203) (lf 14698569883) (lf 3178761)) (node (lf 117110136283269) (lf 4094124085) (lf 9445746397716005126304) (lf 3285391)) (node (lf 10773348923201055662084) (lf 55531042021381) (lf 69826572574767) (lf 125358553464916)) (node (lf 7315234853) (lf 132506252353743) (lf 1040503) (lf 7315234853))) (node (node (lf 112711552966797) (lf 32988905898004) (lf 6241820701) (lf 3211559)) (node (lf 118209782145171) (lf 106115557073053) (lf 130307766132901) (lf 100066027552796)) (node (lf 56628540153895) (lf 127008023044231) (lf 140203773255855) (lf 56628540153895)) (node (lf 3288719375) (lf 14698602707) (lf 2056315) (lf 3288719375)))) (node (node (node (lf 10000343173) (lf 62125695688745) (lf 423386199232135190) (lf 572024230804963390)) (node (lf 1543675923) (lf 105015642742935) (lf 69825364451415) (lf 3227973)) (node (lf 103914386137229) (lf 8523341871) (lf 9076870068535266394278) (lf 126455917625396)) (node (lf 26940786663461) (lf 15906480325) (lf 974931) (lf 26940786663461))) (node (node (lf 4765048839) (lf 132504104607919) (lf 15034163414) (lf 141304291786944)) (node (lf 3556941829) (lf 4094124059) (lf 53332690051153) (lf 3178845)) (node (lf 105563922071696) (lf 106115691421881) (lf 13429734148748914294828) (lf 126456722931776)) (node (lf 483373) (lf 16040714439) (lf 2023635) (lf 483373))) (node (node (lf 9740061023700435124228) (lf 12282405043) (lf 53332555817045) (lf 3244303)) (node (lf 188435) (lf 4362575925) (lf 194620404039779) (lf 3187075)) (node (lf 99517145063557) (lf 125907840311429) (lf 13503521126143398363182) (lf 125358687682646)) (node (lf 12685025453) (lf 123709085556881) (lf 8523800679) (lf 12685025453))) (node (node (lf 9961593105863934074886) (lf 6936804533563976614036) (lf 123709890977949) (lf 3195179)) (node (lf 1476558856) (lf 1564735) (lf 8707908163813707907236) (lf 117658213859356)) (node (lf 10846928735012546469894) (lf 647245) (lf 1974385) (lf 10846928735012546469894)) (node (lf 7449468967) (lf 51132995624981) (lf 8523833435) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaaa3bbc3090671 0x402151c2a30b82 0x16e414442ab8186 0x59417c827f84fe) (w 0x97c153428981a2 0x1dee2fc861e8ef3 0x10823bec5e3063a 0x1694201477f87ca)) (q (w 0xcac0e547818c1e 0x169430f4325864a 0x167c20f47838b3e 0xe8403c441f884a) (w 0x109624b841e80f3 0x9543c2c0c304e5 0x17b425c842e8f0f 0x14442d582948f13))) (q (q (w 0x1e3624e877c8f17 0x14123c7c46f0985 0x147a27fc4ff0b6a 0x402282c5c10b96) (w 0x1714314479181de 0xb1408b47938b7e 0xa4a162c1230252 0x16b421047958b4e)) (q (w 0x16dc20847978b42 0x95414944118832 0x10123ccc0f30833 0x17e4309479b87ca) (w 0x17a407984228f3b 0x10c42df84368f3f 0x10de05d82728863 0x1ab2212c0e90849)))) (q (q (q (w 0x17d415347a18dc2 0x1e962fc861a8f47 0x186a3d3c25504e9 0x11b420447a98b4a) (w 0x1eb62fc861c8f57 0x19823d7c30b0c3d 0x175c30e464f8c9e 0x1ec612081ca8cc3)) (q (w 0x1ece007800d0f4d 0x7f610081fd0521 0xcea100c24b06a1 0x175c30f47b585fe) (w 0x1a1436186b28f6f 0xa0a3dcc1c30702 0xd223ddc0cf04c6 0xbfc15347bd8496))) (q (q (w 0x70c32a86868f7f 0x1f061f884128d0f 0xd2a3e1c5ef054d 0x16ac27847c58652) (w 0x7760ee81ca8f8f 0x72a3e4c1850545 0x137427847cb865a 0x17fe2ff861e8f9b)) (q (w 0x70a3e7c5ad080d 0x153c31146858d0a 0x1f4e125834e8fa3 0xcf23eac5f50551) (w 0x181c2e747d78466 0xe043d086d28c0f 0xcea3ecc55f0f43 0x1b7432447db8622))))) (q (q (q (q (w 0x1f7e00086810fbb 0x13ec28081e70a91 0x1f8622e841683cf 0xe0400087dd0d5d) (w 0x1f8e12a82708fbb 0x13ba3f2c6dd0d5d 0xb4430847e78b46 0x1fae12a82908fd3)) (q (w 0x13123f6c14d09e1 0x195432947ef893a 0x195613180ac8ca7 0x1fc620185a909d9) (w 0x69a3f9c2650b9d 0x9940e547f5829a 0x1fe62fc860e8fef 0x1fee39685330e61))) (q (q (w 0x16541dc85450711 0x7842c947fd8b32 0x17a43cc41e18b32 0x164c0f0854a8f33) (w 0x1ffe30281ca8b27 0x1842400c2df0679 0x3a408248038a72 0x201e10c833c900b)) (q (w 0x183a37ac0bd0de9 0x192400048098a62 0x81c1a446498c96 0x16b4202464b841e) (w 0x14cc3a7480b84ea 0x174082480d8e96 0x181e1fb8606901f 0x402408c2df0c25)))) (q (q (q (w 0xe54307481381ba 0x64c3fb82a6902b 0x205e05784088fef 0x1e9a40cc25f0501) (w 0xd5c3a5481b8186 0x1f7e3ef81c2903b 0x30c40fc5a704e5 0x207a410c81105be)) (q (w 0x70a408c81105be 0x16ac14846818d02 0x10142d2860e903f 0x1c2c0c687249047) (w 0x209e2d184ec904b 0x72a357c6af0701 0xbc40e5482985da 0x20b637c882b85f2))) (q (q (w 0x100c417c5a50c25 0x20ce05e86fa9063 0xa0a41ac02100cd 0x39c155483783c6) (w 0x1bd606186f49073 0x101a41dc3d10dcd 0x39c14b483d86a6 0x190c000483f8bc6)) (q (w 0xc7441f46438c8a 0x20fe23684048c8b 0x18aa420c46d0985 0x122c26148438652) (w 0x211e0758104908b 0xa3a424c0af0201 0x412147c2970b42 0x16b414a429780a6)))))) (q (q (q (q (q (w 0xd8428045a18846 0x7ac16382fa9097 0x213e299860e909b 0x184a428c0bf020d) (w 0x215613988538b4e 0x105a42bc3610821 0x216e1398859815e 0x21761fa82670b9d)) (q (w 0x9ca3d7c5e30f5d 0x1faa42fc2e7018a 0xfc421948618612 0xb3416585ce90c7) (w 0x14e417286108597 0x65c1968632859b 0xcf2432c1c90c0a 0xbcc4144867845a))) (q (q (w 0x21a60f182fa9053 0x1052435c3530821 0xb8c19e486d87e2 0x12a4188861e90df) (w 0x9d42d584ee90e3 0x16641cd859490e7 0xd2c11e882890eb 0x2f437b4877869e)) (q (w 0xd44122832490f3 0x153c30d487b8696 0x21fe23b840490fb 0x2206002800301f9) (w 0x72a441c0710251 0x77c12848858ae6 0x221e1a7834b041a 0x10ba444c2c305f5)))) (q (q (q (w 0xfe421a488b8962 0x18b2446c5f501ee 0x223e2fa83290966 0x72a448c05d0dcd) (w 0x143a449c2ef05ee 0x13c154489589ba 0x51413f4897809a 0x226e1df857a9133)) (q (w 0x156e2ac855b0f71 0x147a44ec5a90a21 0x12a43be489f89c2 0x228e11f834e9143) (w 0xd3c1a883271125 0xf5c25884d8914b 0x22a62998610914f 0x21a2455c53309e5))) (q (q (w 0x21a614282830586 0x72a456c207069d 0xd441918327048e 0x64c15248af8696) (w 0x227644e84229163 0x1dea459c3230395 0x22de25488b58bae 0x22e62f783290549)) (q (w 0x9fa431c43b10c5 0x223a45dc01f0042 0x175c3e8488f8c72 0x77610481dc8fa3) (w 0x1e9245ec0470a41 0x172c14048bf8a9e 0x172c14248c18b6a 0x194c00048c38b6a))))) (q (q (q (q (w 0xb4417f834a8ca7 0x231e11f8828918b 0x22b619388ad0549 0x210e2d985b11085) (w 0x20a2464c1950551 0xd441a788cb864e 0x233e1618330919b 0xa123e5c32f0f95)) (q (w 0xa92468c5d302d2 0x83c15448d38422 0x165a46ac25f0ef2 0x17cc45848d78a62) (w 0x23662f987789163 0x233e3bc88d5119d 0xa8a41bc8370509 0x226246dc16f05fe))) (q (q (w 0x8b4378489985a2 0xb1c2e748dd845e 0x2386012812891bf 0x21c2471c4dd0a21) (w 0xa0a438c5e10bf2 0x1dea467c25f119e 0x17bc3bc48e58952 0x1ffc31547798652)) (q (w 0x1d3c11886e691cf 0x1c00180da91d3 0x7140e482fc81b7 0x23ae270851c85fb) (w 0x18c4316856d0ffd 0x23be17186fa91db 0x1f961c087e50d3d 0x14cc29b88f186b6)))) (q (q (q (w 0x233446388ae91e7 0xbcc1238350915f 0x23362e18502918f 0x18be31785bb0c61) (w 0x18c601281e502d9 0x1de203cc02700f1 0x17444254779855e 0x1fde2f987f69097)) (q (w 0x247ac4730985 0x191c00046518ca2 0x632680008c8f 0x70a326c67d0385) (w 0x1a0c0e1467d8cfe 0x19fe35583808387 0xe02341c6ad0701 0x1acc1c046ab8d62))) (q (q (w 0xe0635a83808d5b 0x137a1f7c6bd07dd 0x1b1c26f46b18d8a 0x197636f865c89bf) (w 0x1932359c6df0da1 0x1b7c33f464d8dbe 0x19be370866e8cff 0x19f2323c6e10c8d)) (q (w 0x1b84341467d8dc2 0x196636e86588d07 0x19e2338c6dd0ce1 0x1b7434f46798dba) (w 0x1a9e36e86a68d3f 0x1ac21f7c6dd07dd 0x1b5c32d46b18dba 0x1a3e36b868e8cb7))))))) (q (q (q (q (q (q (w 0x70a000c6d70001 0x1b5c35541c38dae 0x198e36186628d57 0x1a82334c6c30cd1) (w 0x1b0c32846a18d86 0x1ab636186ac8ca3 0x1a5233ac69b0ce9 0x1fdc15146958d36)) (q (w 0x1ad60a688728d37 0x13ca35ec5310a05 0x1f1c13846c3829a 0x95c3ef46c5829a) (w 0x9cc0a586c784b2 0x3cc14946d184ee 0x17cc29046d78612 0xa0a36fc18d0dbb))) (q (q (w 0x171c302883705f6 0x1f1e12a82728dc3 0xce23fbc7cb0f85 0x128435648738622) (w 0x57c14248f7894e 0x1b862d986e091f3 0x23ee25a83d709a1 0x23f6118805d0359)) (q (w 0x22ca47fc14d04e1 0xd441a5823d048a 0x22a42d388fe9167 0x240e168833c9203) (w 0xd62014c0290501 0x168c30749058d3a 0xf9c3ee490789de 0xf34263490987d2)))) (q (q (q (w 0x24363e782729217 0x5ce0b981790fbd 0x243e122823d0395 0x130a488c0e10c91) (w 0x39c1494913893a 0x245e0738100922b 0xe02247c48f0bfd 0x222ffc3c9079a)) (q (w 0x2e408349198196 0x24760bb88949237 0x1f6a48fc4910985 0x8bc19e4921845e) (w 0x249605e84049247 0x1012493c0bd0201 0x974149492987ce 0x194a496c0e11257))) (q (q (w 0x30405a892f81ca 0x402498c107020a 0x194c499c0b501be 0x24c6498805b00ae) (w 0x17fc22fc45f123d 0xabc40c49319262 0x24de2d68292926b 0x199a234c4691215)) (q (w 0x39c08249398002 0x13bc0a783589277 0xc2419d493d89da 0x25060bb8510927f) (w 0x104a4a1c0d50825 0x2c4328494581ae 0x25261e484c6928f 0x187a4a5c2af054d))))) (q (q (q (q (w 0x180424e861f862e 0x3041ab801a929b 0x41200dc14f00b6 0x24424a7c05701ca) (w 0x254614a891181d6 0x13b23f0c0af0fc1 0x11ac26349538a66 0x255e2fc88a892ab)) (q (w 0x1934348c69105d5 0x17fa4adc2c112b3 0x131c2fd82c10d0e 0x18f24aec6150c1e) (w 0x18f61a883470652 0x257e299846b120d 0x1a424b0c49b0989 0xf342fd82c10cfe))) (q (q (w 0x162c30a860f0792 0x11ac4af85330292 0x16241db84c48583 0x131a348c5ff0702) (w 0x24f2498c46b1262 0x1f962d185fb0fca 0x60a4b1c9310e89 0x80c4ae496589ba)) (q (w 0xb040a485870676 0xb06235895f0a66 0x259e30a895b0c1d 0x25a61d0802706c9) (w 0x175406a8129082e 0x13743f7856292d7 0x1a0c34e86d3127a 0x13142c283b70cfe)))) (q (q (q (w 0x25b6299821f07fa 0xfc44b5813711d1 0x1f9445482d10df6 0xf2429983fd0afe) (w 0x1cd4230846f12da 0x14cc4ae845d08e6 0x23a6117821f0452 0x160e4ae8583098d)) (q (w 0x23a64b188e90e95 0x6b4279805b06b1 0x1a1c15d88b492bb 0xcec175496d8ac6) (w 0x5244b681c10406 0x1b4c49e84dd12ba 0x19fc34186950d3a 0x118423984bf0d22))) (q (q (w 0xf343f288a90c1e 0x14cc2c585870792 0x1a5612d85ae8d23 0x184a3f2c30d0675) (w 0x25b616c893d8bfa 0x1d2a4b7c5ed0c65 0x258c1fe88e90d22 0x17344b548e984d6)) (q (w 0x4dc0948631050e 0x1bfc2ea80d505ea 0x117423584730ea6 0x8a437487390b06) (w 0x674118822f043e 0x101405e82c08463 0x1a44235860f0b4a 0x23a43af85330462)))))) (q (q (q (q (q (w 0x7e430e423184d6 0x7e431142c183ea 0x117c33f458383ea 0x1f72318c3d50d6e) (w 0x2d422f869181ca 0x1ba605781068d6f 0xae235cc6830d71 0x23a613f828704be)) (q (w 0x15c082803b0351 0xf5635c83d492c7 0x1a224b8c55f0c35 0x13ca4b9c2370c9a) (w 0x12441ea4975802e 0xd6432986a292ef 0xa0a4bdc01712f3 0xa524bec25f055e))) (q (q (w 0x41a4bfc1050346 0x157c30e4981802e 0xd2417988ec9307 0x261631b82af0652) (w 0x1a424c3c5ab0a21 0x7cc14749898922 0x7d4148498b83ea 0x263e0e88614931b)) (q (w 0x264629d83550fe1 0x264426383ad0c61 0x264e16a893c8c63 0x41c082801b0d6d) (w 0x2644318805d0112 0x25da00dc4c7075a 0x183a044c4c7075a 0x18c629d838d104e)))) (q (q (q (w 0x322044c4c70112 0x259427846b79272 0x1a4433d814f0352 0x39c072897b0d5a) (w 0x41c082809f0922 0x18c4044805d043a 0x8c426383ad0036 0xf4288401b8986)) (q (w 0x7e40f98894807b 0x16c06081068113 0x24e626e84ee8d23 0x25961d983b70a19) (w 0xf24c0c05b1301 0x15942cc403d8076 0x265e26e84ec932b 0x25d2085c10b0265))) (q (q (w 0xec403f4975829e 0x8dc0df8321026a 0x4d634b865f0d1a 0x1a6411b81bf0641) (w 0x1fc32e864f0d12 0x284098812f0762 0x40402d81350c92 0xd2209ac94f020a)) (q (w 0xe5c27941bf8652 0x1b4c4c1464f8726 0x168c3dc8683060a 0x175c32784ef1272) (w 0x1a5e07286b68cbb 0x13b24ccc40112f5 0x159431744ed872e 0x9744cc84f09337))))) (q (q (q (q (w 0x258c4bf81010b56 0x2676073897f8c9e 0xf62ec84dd0079 0x4ca4cfc3f1082d) (w 0x1a041818339057e 0x238a099c94f0c92 0x37c09948e38bb2 0x12fc1e589709343)) (q (w 0x1a3c03582370116 0x199433386b30cb6 0x1adc0648039007a 0x53c0828107013e) (w 0x11bc23581cf034a 0x175c2fc82c108e6 0x126418b88b48073 0x60c33b86830cfa))) (q (q (w 0x25d427881d309ba 0x41c04f86b71302 0x17e416081a9020a 0x13ca035c9630bae) (w 0x1a7411b83590a7a 0xebc30d44bf8d12 0x184232dc499098a 0x260a333c53d03a2)) (q (w 0x4140358177051a 0x1b4c11b805d0352 0x196c33f86830d12 0x11bc235826b0072) (w 0x175c160847308c2 0x199201cc5f90cce 0x41c04f80c90cfe 0x1ae0d2814f020a)))) (q (q (q (w 0x1834182c3050671 0x196c035865d0f72 0x11bc235826b0072 0x175c160847308c2) (w 0x184201cc5f90cce 0x97c4a5406b904e 0x41c04f86968cbb 0x11ac239826b020a)) (q (w 0x1ada0d2c14f034a 0xec4262468f813e 0x194c1c0849b0266 0x1a5e01680088267) (w 0x118423780df0265 0xc0c33e413392c6 0x18340c183390cee 0x6a427884f309ba))) (q (q (w 0x258c099805b1302 0xb5418183388267 0x13141d8812e8d67 0x4be35987b90936) (w 0x40402d86b70142 0x11bc1358133020a 0x258c235847308c2 0x16ac18082908267)) (q (w 0x41c27886850346 0x86c34789790ca2 0xce2070c0e1044a 0x6a4279828d0c1a) (w 0x25fc070805b1302 0x8944b181330bba 0x11cc237826b0436 0x38600d81a508d6)))))))) (q (q (q (q (q (q (q (w 0x7040fa81f70215 0x19ac1c084bf0936 0x37c00086530c86 0x8dc33c868c8003) (w 0x7cc26e81d30306 0x26040d484f109e6 0x22a000c00100b6 0x19dc34183cb00fa)) (q (w 0x260427884dd0306 0x41c04f86b70026 0x402e821d0352 0x4d4262400184d6) (w 0x16c25f867f0936 0x4b2009c10500ba 0x28400981f503ee 0x414080805b0d6e))) (q (q (w 0x613589630002 0x4e29e87e70ccd 0x38400085dd1339 0x11842398039034a) (w 0x8c400d846b08de 0x2bc14340018e96 0xe602b88468037 0x263a03ec0150351)) (q (w 0x53c4d0408b83a6 0x4ac26283b112ba 0xaec3dc864d0d3a 0x1902070c33d0676) (w 0x42e31686330aca 0x38619d830d01c1 0x1adc050830d025d 0x414080805b00ae)))) (q (q (q (w 0xb8419d826b01c2 0x1184239860d067a 0x6b2070c33d08de 0x2252097c14f00b6) (w 0x11ac07041338bb2 0xec34740e18002 0xee0d58105020e 0xca43a8849d1169)) (q (w 0x17d432e413585fe 0x1b9c09b896a829f 0x1bec3a282f507e2 0x4bc01d873500ba) (w 0x4239845d04d6 0x105a01dc46b01c2 0x402070c3f101aa 0x1744bb412b8256))) (q (q (w 0x18c426183ad0462 0x26220d2c03b098e 0x4bc0828107013e 0x131c31884c3075a) (w 0x601d8001034a 0xe0201dc0e70529 0x17449d412f8922 0x6000874a834b)) (q (w 0x7061c683910f01 0x117c4a789330fb9 0x130c1d681c10d22 0x244a0fbc46b098e) (w 0x1b3429f423188e6 0x1b6c2af42378d5a 0xec623584c2851b 0x1d1a25fc5fb0c25))))) (q (q (q (q (w 0xb5418240018002 0x86c1128684860b 0x19ae187833a8ccf 0x1a362b481930a3d) (w 0x23b2347c5dd1239 0x17bc1948985048e 0x170c31948478c6e 0x188c2ce8620912b)) (q (w 0xa4c2d387ae8c43 0x18dc19288ec8c47 0x8fc19288e68f5f 0x25f2473c637048e) (w 0x24762ea82f501aa 0xd924a5c6a906dd 0x25762098415073a 0x253c49986910c91))) (q (q (w 0x10541ce838892c7 0x179c4a049718826 0x25d62b185869283 0x72a4bbc3cf098d) (w 0xa124bcc247047e 0xd9c21c497f8b8e 0x14cc3f8498181ba 0x35c00447f188d6)) (q (w 0x261617a827e9307 0x188a4c4c24d06a1 0xb8419e46238bc6 0x260e0678982931f) (w 0xa0a311c30b0c45 0x84c2bc40298052 0x26862278608933b 0x164a4d1c3f90011)))) (q (q (q (w 0x1cc09445938ad6 0x269e2b6862a934b 0x26a606a882b0505 0x1f924d5c3bb0af5) (w 0x2f443f42218442 0x6e168801a935b 0xc244c5c98b0675 0x26c6044833a935f)) (q (w 0x13124d9c39f06c9 0x1a84366496592ca 0xa52350c53f06b6 0x1a04328891102fa) (w 0xeac28649b58d0a 0x26c24b2c965075e 0x7404b49b1861a 0x614152401d8132))) (q (q (w 0x26de25b842e8133 0x26e61ab80c10811 0x18424dac5e71369 0xefc1bd49bb85be) (w 0x26fe1858338937b 0x161a45fc5df117d 0x17cc46449c18a66 0x270e299806a9193)) (q (w 0x27162f5856511cd 0x166a45ec0451179 0xf4426349c78a82 0x272e192834a9393) (w 0x1a741ad49cd918e 0x59c27e469d8c86 0x11ac3ce49cf8a86 0x274e2f0877a93a3)))))) (q (q (q (q (q (w 0x10d2469c21311a5 0x12c0cc49d587e2 0x2766061840493af 0x21f24edc5550c35) (w 0x243c1a8487d8bbe 0x234c3ff49dd826e 0x277e3e5862f0c5a 0x7723e0c43b0f81)) (q (w 0x23420eec8190646 0x3e44ea49e181a2 0x2466068891893ab 0x278e230848d0985) (w 0x2796170808b0679 0x1012330c5f90cc1 0x802224c4430892 0x17741494201856a))) (q (q (w 0xac20949e784aa 0x98c34b49e9881e 0x4024f5c27f0506 0x27ac20b49ed8176) (w 0x1eaa4f5c0d505ea 0x9542d747ab817a 0x27c62b6862e93df 0x18a24f9c3e109ad)) (q (w 0x18ba4fac5eb0aca 0x27e62b589f7896a 0x9fa4fdc5f10869 0xa4a4fec161056a) (w 0x9ca4ffc0e705fe 0x10d2500c0bb05ce 0x24521dec433077a 0xe7420a4a0384aa)))) (q (q (q (w 0x8b419d439d8826 0x178c18e8a02940b 0x282609d84d6940f 0x282e217804d0865) (w 0x18b2506c2df0f0d 0x1e524cec629133a 0x171450547958bba 0xb8c19c4a0f8b76)) (q (w 0x284e2a786609423 0xbd44fe4a15863a 0x1b5e2ee86d6942f 0x104a50cc05d020d) (w 0x7b42a44a1b87ea 0x12bc301845a83db 0x200e1708802943b 0x282a50fc1eb0a91))) (q (q (w 0x8bc2c44a2187ee 0x289616f82709447 0x14ba21bc255086d 0x15ac2cc452f833a) (w 0x28a61bd842e944f 0xaa2515c5f50559 0x94c1394a2d831a 0x97c2e98284945f)) (q (w 0x28ce33c81829463 0x108a087c10f0159 0x5845184a3581d2 0xb7c19c4a378562) (w 0xe0c1eb85929473 0x1e5c14a45938c6a 0x10cc1bb89a29477 0x48a4d1c5f10862))))) (q (q (q (q (w 0x15ea091c48700e6 0x984140420d841a 0x8e43d84a3d82c2 0x28fe2f982a48f63) (w 0x1fca520c5eb0a39 0x7fc0bf47f38be6 0x1b7a521c50d0a22 0x31c3294a4589c2)) (q (w 0x33c32a4a47816e 0x1b1c1394a4987ea 0x17b41fb89b68d8f 0x292e0748420936f) (w 0x140a526c3e50bb6 0x149c5224a4f8a8e 0x29460eb8614948b 0x294e10a83c50af1))) (q (q (w 0x29461728a5104e1 0x26252ac5c71159 0x35c47c4099864e 0x122c21048f98baa) (w 0x227e0c9889e94af 0x18ba3d4c7a90841 0xd8a52cc54d0916 0x171421c4a5b873e)) (q (w 0x174c1768a3c94bb 0xc944514a3d856a 0x228e4e688c71052 0xd223e9c3290fa5) (w 0x171420b49cd85a2 0x21ae057886a94bf 0xa5244fc5f3113d 0x17444b44a618bba)))) (q (q (q (w 0x25a620981290822 0x23ea0f6c3a503d9 0x175407043a58c6a 0x23ee2fa89d481c3) (w 0x48a4a2c5d51289 0x11d44c841238272 0x22be15788ae9323 0x228a4d4c5d51351)) (q (w 0x17544f548a38c6e 0x4e0e7801293ab 0x28ea4efc5ef13bd 0x17843d449eb8bd2) (w 0x42e2f5810a8f53 0x702318c38f0c61 0x5343d341c188ea 0x1fb626e87ec9477))) (q (q (w 0x9d24a3c0b9128d 0x15c0d44a6382a6 0x18d44f9417982f2 0x29960bb829493e7) (w 0x299e1f680e30845 0xd9240fc81f0a1d 0x29a61ce802d09f2 0x5fa535c0ef0205)) (q (w 0x38c210417f806a 0x17b41fb843894db 0xe04232840294df 0xa52538c6530d3a) (w 0x100a539c0f104ba 0x158a53ac475102a 0x73c0ac456383fe 0x27ae07789ea94ef))))))) (q (q (q (q (q (q (w 0x29e62eb85dd0e65 0x29ee2ed85dd0e51 0x29f629987e71151 0x29fe2f588850a45) (w 0x10e21e8c3d10e9d 0x135a540c5ed0966 0x276a243c3dd090e 0x22e24edc5a50b3e)) (q (w 0x1ee2541c2b3031a 0x13c427783950a6a 0x3a425487a889e3 0x3a425084208a6b) (w 0x2a163ca861c8f53 0x2a1e32986a906e1 0x41408080370182 0x3a41f2879f1266))) (q (q (w 0x1e1612b87849513 0xf661ef83d90711 0xf7e2da85c9082d 0x1726328867b0301) (w 0x4c604f80a10261 0x2a2e2af86490da9 0x195a093c117024d 0xd32546c05f0c86)) (q (w 0x16ac2874a8f826e 0x3dc2194a91852a 0x6da549c3f90bea 0x11ea54ac1b90042) (w 0x10c254bc67f0d7e 0x1612218c9a306f6 0x268e2aa861b075a 0x192254cc0e90201)))) (q (q (q (w 0xac440c4a9b81ca 0x124c24686ae953b 0x124e0fc855e891b 0x31623b80c510a9) (w 0x28b254fc7cb0c65 0xac447c4a2d8be6 0x17842548a4a91f3 0x11e02383789497)) (q (w 0xa42550c5250a3d 0x2a8e2ec825502ee 0xa3a552c891020d 0x40a553c17701ce) (w 0x15444a54aa98186 0x1ae635c83d29297 0xa9a555c5390f71 0x1e624ebc2a513ae))) (q (q (w 0x17ac3154aad8626 0x2ac607785a0955f 0x100a559c0f10841 0x3cc3114ab59212) (w 0xeb43ee4623892a 0x2ae624284d6956f 0x24de07789370f3d 0x55255dc0c31219)) (q (w 0x7642774abd802a 0x16e41524abf83aa 0x2b0e18886609583 0xab2562c2e10f71) (w 0x2272563c2ff01ba 0xcf207ac36d01ea 0x1194307489d83aa 0x13c1bd4ac98bf6))))) (q (q (q (q (w 0x2b362a987b89597 0xdea567c5f90c21 0xbfc55340498092 0x2b4e05989b495a3) (w 0x24443404ad5817e 0x2b6612b827095af 0x156624c85590c35 0x130a56dc05b10a1)) (q (w 0xb7c4394add88c2 0x556339815495bf 0x402364c64d0d91 0x258c3404ae19222) (w 0x2b964b186ae95c7 0x2b9e34081750c91 0x2ba62fd84430c1d 0x2bae07180ed0ca5))) (q (q (w 0x1ee2576c05b0c91 0xe5c2c24aef83a2 0xd42d04af1871e 0x19da2d0c0ef006e) (w 0xe3c2c246778cfa 0x6021c7c5370c1e 0xf9453a41818cee 0x215e06988568cef)) (q (w 0x143a579c3e10b2d 0x153c43e8af58b46 0x2be61d787b895ef 0x3d24bbc46f12ed) (w 0x67c13840f582fa 0x67e12a83370fd6 0x2bee11083cb0f71 0x192257ec1d90b15)))) (q (q (q (w 0xfc0d54aff818e 0xeb42c44b01806e 0x640d64b03876e 0x69c44e8158960b) (w 0x194c1b68422913b 0x14dc2c54b0795d6 0x13b42014b098382 0xed42b044ed86aa)) (q (w 0x111c2d748e391c6 0x10741da87a4888f 0x2c04211441d894a 0x2012580caeb0ca6) (w 0x119425f4b0b80ae 0xda43d48380897f 0x2c1c27680e90846 0x13b61f285db09ba))) (q (q (w 0x1842586c8710e25 0xdc4024b0f8a7a 0x1dfc21183b3150e 0xf942ed84ed01d2) (w 0x13b654c80b50182 0xd2a3bfc3b3150d 0xfc0d44b118c72 0x6a607680570846)) (q (w 0x1c04384863913bd 0xabc13f82f505e6 0x17f43084b1384be 0xecc02d88f0962b) (w 0xe4c07484230206 0x176c20284070892 0x112652684ed07ca 0x2c043298a770351)))))) (q (q (q (q (q (w 0xafc09646758cea 0x199c03f83030672 0x11d41c042bf8436 0x30405a8a778cea) (w 0x110c2ed83e504d6 0x3a452684230766 0x176c1f284ed0892 0xaec4f281729603)) (q (w 0xafc19e833b113a 0x19cc4b1865f00ba 0x108c02b8a870ca2 0x2d406083e50bb6) (w 0x2c0439a880504d6 0x108c1d9844909da 0x29341f285db01d2 0x1ea41358a76857f))) (q (q (w 0x2d406083e50bb6 0x4ec1948b108cbf 0x1d943b782f5055e 0x259a339c7030e5a) (w 0x22762c5821f0116 0x1bdc38488470e0d 0xbd44be872494ef 0x19cc2e9889d14ee)) (q (w 0x1582339c33304d6 0xc642d5850f113a 0x2a240bb8aa7052a 0xd6c1c683950ce6) (w 0x9ac33a86db0d46 0xf9420183330bb6 0x2bc24584a90cbe 0x2d421183b3017a)))) (q (q (q (w 0x125c2ed83e50182 0x293422480e9057e 0x9da15fc70b09da 0x17bc3b9435b8c1a) (w 0x1c62224c2a90be6 0xafc54c84ed8186 0xb6c0a88276857f 0x19ce1708b0e8cbf)) (q (w 0x2c1233aca330d01 0x236c3e846db8022 0x65429047d195ee 0xc8c19381ca913b) (w 0x1f2553c2a711b7 0x540d6407d801a 0xed42c24af7801a 0x8743404b018756))) (q (q (w 0x1806300861e843b 0x14942b284e11481 0x2c162f782ac8c3f 0x2c3e114821f0d01) (w 0x2c4623a84650d5d 0x2b6210ec2270439 0xc343404ad985ae 0x7f41024b178606)) (q (w 0x101c1c9869c83fb 0x52c3d34205880a 0x169c3074407818e 0x143e0b9850e8d3b) (w 0x17ac27085651541 0x17bc194862c9543 0x144e0bb85129633 0x24aa58dc1d70359))))) (q (q (q (q (w 0x8bc2c540f181e2 0x2c760bb83709257 0x1a5258fc19d057d 0x211c3b446958bfa) (w 0x22b44eb4b218e56 0x22b612f85ef0652 0x1cac38082f512f9 0x2c9631d88ae9647)) (q (w 0x1852593c219068d 0x14cc48388999132 0x1cec590876a9653 0x169c3084b218e36) (w 0xd5458383809657 0x26e42028403016a 0x2a0a583c5db07ca 0x5144c24a8384be))) (q (q (w 0x18e431b8768930b 0xbcc2d98934965b 0x97c4ef8b1902b6 0x2cc615a8731165f) (w 0x80617a813b0401 0x2496100892514ed 0xf945908b2d1662 0x2c1c3b34a7784d6)) (q (w 0x2cba541c72b1506 0x261437b4b21856a 0x1e6c05780bd120e 0x2a0c31c8b210ff6) (w 0xad42728a770afe 0x2c1c5444985857e 0x2f4416827e94ef 0x7140ad8405015e)))) (q (q (q (w 0xf943a0863513be 0x20b6391825f0562 0x185447b81d502a9 0x1e6c0608991120e) (w 0x261439d882d0a66 0xafc2458b1f14ee 0x1284253849704d6 0x1dd431d892482ab)) (q (w 0x514589477587ca 0x1e6c05780bd120e 0x29dc39987750a66 0x12840aa876b0e86) (w 0xafc2458497094e 0x1c5e4ec871682ab 0x224a390c9d90e41 0xd3c1a587758472))) (q (q (w 0x4ec15983290c72 0x30c37a87150e36 0x129c2508a770f36 0x55438b8721092e) (w 0xc920aac3e5057e 0xd3c1a886f585e6 0x90441489ca8e2b 0x1c1a38ac7150472)) (q (w 0x1db44fe80bd05ea 0x285c3804717815e 0x1c8605780bd0eca 0x161404581f912b5) (w 0xe3458486770c2a 0x5c05e88f111e6 0x22e13583e50806 0xa1417985c10f5d))))))))) (q (q (q (q (q (q (q (q (w 0x1c0c0b085d313fa 0x22c38b8201017a 0x122c25384a10c72 0xafc39080af056a) (w 0x27f417a87088117 0x22c057876f017a 0x1e6c24b82bf02aa 0xd4412083248117)) (q (w 0x22c27641558696 0x23b2045c7350f36 0xd3a100c5ef0f96 0x1ec2276c3250f62) (w 0x1c5e1a8834b0646 0x1852390c06d005d 0xdc211482d85be 0x2d457581050ca6))) (q (q (w 0x9c247bc5db07ca 0xac415f49258b4e 0x23de47b838092b7 0x100c00b8985894e) (w 0x12844ecc79b07ca 0x19dc2d386d693fb 0x1b5e04589fd0e4a 0x18d42a685850ed9)) (q (w 0x9fc0ad89df153e 0x18542fb85ef05a2 0xe5433b876f0eca 0x28dc4ec8355071a) (w 0x2bc24b848b057e 0x97c1f284030f36 0x161625086d712b6 0x261233bc0c30e35)))) (q (q (q (w 0x1e6c201801706aa 0x88402f471b87ca 0x190c40286810cae 0x291438f836d0c92) (w 0xb8451a80b506ce 0xe5441686150e3a 0x1b5c58f871b13b2 0x176c20180171326)) (q (w 0x1614045879b07ca 0x184a00bc4a1057e 0x1534317408b924a 0x2a6406088f6857f) (w 0x11d425380170886 0xbdc2764017802e 0x55631c815505de 0x72a177c0550209))) (q (q (w 0x27b21f2c23b0486 0x28741c444ed81d2 0x174c0b08a9c8b0b 0x1b5e1df86288c87) (w 0x27d2225c5fb0895 0x64102471b8c6a 0x5e00b8a4c840b 0x1b7e51685cb0dbd)) (q (w 0x28fa00bc4a9002d 0x5c526471d831a 0x2d40608652802f 0x1db60e7833c8e3f) (w 0x9c23cdc5570c39 0x124c19b482d83ae 0xf5c26b44938c3a 0x256e160833691ef))))) (q (q (q (q (w 0x1b7a4c2c5570b0d 0xb4413946df8a52 0x1c5c3ba88a493b3 0x27f644d851e8eeb) (w 0x20a250bc0bd0e01 0x6e204cc25f0132 0x15a428f4047808e 0x209e413884e943b)) (q (w 0x261251ac54d0a3d 0xac52d49858582 0x1872522c50109fa 0xda420f4a4d8b4e) (w 0x2a0e29b8aaa94ef 0x2a262c583af0b0d 0x1722555c2f9050d 0x4ec3ba4aeb806a))) (q (q (w 0x2c2623b8700960f 0x14141df83e5008d 0x63451686df04ca 0xc3e187895a808f) (w 0x24321f2c4a514ed 0x225c00440198032 0x11d423287b88a0b 0x256e364853e8dbf)) (q (w 0x136a516c649162d 0xacc5834a7787ba 0x55609d8154960f 0x2c4e1b683690fb9) (w 0x816486820504ed 0x1f42486c00f04ed 0x1f462f0842101ba 0x2c3a2c8c59111cd)))) (q (q (q (w 0x192c4eb48e78c92 0x844151464b854a 0x2c7e1328a3e93af 0x1482590c7b10371) (w 0x10c03249fd93fa 0x82c1274b2f952a 0x1312598c09b0126 0xf6400e4b338796)) (q (w 0xc345198b16803b 0x15445664a338612 0x2b360a382708aa3 0xfea22ac455022d) (w 0x1fcc16780ab08ae 0x12dc53740ab84ca 0x115e12f88f884cb 0x29ca47cc3931331))) (q (q (w 0x175c3d249998bd2 0x3c62f480f094df 0x772346c5f30d19 0xfac3d441dd8682) (w 0x1ea62f78a9e8683 0x1562289c5e70a25 0xad404c45598bbe 0x177e15987168133)) (q (w 0x1f4a38ac2b50e29 0xacc3ba47178c6e 0x1f4e2f489368eeb 0x22b207ac5e901e9) (w 0x17a42d048ad855e 0x11e29480468b43 0x29c249bc5d71509 0xabc0ee4a719212)))))) (q (q (q (q (q (w 0x1c5e159871683bb 0xab2062c2e70189 0x4122ddc5bb0b8e 0x2f43824a738b42) (w 0x8ac1118686950b 0x2cd61888620953f 0x60a59bc25904e9 0xb4c3334183806a)) (q (w 0x2cee0c981ca9673 0x72a335c21b0cd5 0x2b1c19c42098412 0x28be16e8a2f0202) (w 0x602563c25704e5 0x7ec2d081d50576 0x1e6414a8a6b0f8e 0x3bc2f482550f4e))) (q (q (w 0x2cf606680088303 0x1db616d876d04ed 0xe2259fc8710e75 0xfac2104b4186ba) (w 0xfb4559449f893e 0xc6c0b887ea9567 0x8bc11986e29687 0x148c1e280508467)) (q (w 0x8f41a7405186ea 0x13d627a841686eb 0x534362886b04ed 0xa36343828c8dc7) (w 0x21ae13b825912f5 0x9542ed81770075 0x299612a8a64968b 0xa925a3c56f042d)))) (q (q (q (w 0xb3a2dfc5bf0b9a 0x51449c4b498226 0x2d3642482869697 0x2d3e12582b50691) (w 0xa025a8c0ef101d 0x173a5a9c2b502b6 0xd4c3614b5587e6 0x2d5e25789f48d87)) (q (w 0x2ac25acc32b13ed 0x15dc5ac4ab182ee 0x36605180d88aef 0x165a2f2c5e51561) (w 0x22440d64ab18afa 0xacc0df48dd91ba 0x11c623884c6837f 0x69a5acc4dd12c9))) (q (q (w 0xada0c1c1ad0306 0x77c1274b5b8652 0x21f42d287d0849f 0x2d760ca8a3e8fa3) (w 0x240a0e1c1c30d31 0xf342384699845e 0x23fc43586c488e3 0x16c48d486b829a)) (q (w 0x186c101855e9207 0x17fa2afc5a50f06 0x118e26284c308c6 0x194a310c31f0c41) (w 0x28ba3c1c0bf0166 0x2434083491b8176 0x2c841918b1e921b 0x3b41b6841e945f))))) (q (q (q (q (w 0x29b61f68a6c86db 0x2c7e0b483610a05 0x146c2bcc3bf0af1 0x17142dd84390422) (w 0x2c862f7862d0c5e 0x1a3428e87fd0395 0x2abc2e186030c0a 0xca431b8565138a)) (q (w 0x2d7e44983488ffb 0x184a5b0c0d711a1 0x10ec2174b6388d6 0x159c4754b6587e2) (w 0x2d9e31d8a0891d7 0xd225b4c5b7085d 0x92c5af41af835e 0x5c45734b5f830a))) (q (q (w 0x2dae29889ba95cf 0x2cc05f8ae712a1 0x282c1bd495184aa 0xe0406f892e96db) (w 0x1f2615987c8925f 0x8162d682590409 0x1c2a5b7c04f0559 0x2b025b8c6e71432)) (q (w 0x12bc58c4ac18b62 0x2a5403281b896e7 0x2dd60618812952b 0x148a0b9c1730355) (w 0x1c2a59dc4e11676 0xc7c3cd4b779122 0x2dee1dc838896f3 0x2da2530c25514c1)))) (q (q (q (w 0xc07d4b698b62 0x15c41b98a4096fb 0x3e407b80089483 0x10de173843696ff) (w 0x2e06082800d0201 0x13e30f804f1541 0xe245a08483081d 0xb945664b838ba2)) (q (w 0x5a4461884a959b 0x2e1629886149187 0x101401980111211 0x242608081070812) (w 0x144601a80370a21 0x1f0201ec03d020a 0x2b23e0c5d501aa 0x2e1e1fc826701ee))) (q (q (w 0x41412d80350fbd 0x262c149828f1702 0x1c9a01ac5dd125a 0x1ce24c5c729002e) (w 0x224c1a54b89802e 0x2dac27f4b8b8276 0x9dc13981450b4e 0x12dc1c44b6b85be)) (q (w 0x8bc4e04b8d8972 0x104422e8614971f 0x2bfa5c8c35309d6 0xfa42024aff816e) (w 0x2e561bd8b649727 0xdea5cbc37b0871 0x20bc2024b998772 0x131c1d68908905f))))))) (q (q (q (q (q (q (w 0xd4c35e860e9737 0x11ac20284090b4a 0x2e7623588228d7b 0x10ca431c4b310c5) (w 0x2f441740fb81f6 0x2e8623b82d1173f 0x2e561c384ad1729 0x18ba3e0c4850f81)) (q (w 0xdec07d83bf0652 0x3ee31c84b30bda 0x2d605a80c10ca1 0x26415281af1539) (w 0x213a0d7c2b504be 0x2643214a9d8bf2 0x2e9629986b49747 0x215617380bb10a9))) (q (q (w 0xb6417489850f71 0x282a5d3c47908ce 0x12b45054ba98962 0x152c2e884f49757) (w 0x108a27ac5990b2e 0xe222a5c59d0b4a 0x13841b985cf08b2 0x14042928a1e8b3b)) (q (w 0x5a458f82af11d2 0x28dc12f88d106c2 0x213428148e989c2 0xfd4165484d84f2) (w 0x180c5aa4a379492 0x71419582fa96ab 0x15545374bad8586 0xba43084b039606)))) (q (q (q (w 0x18425d7c6871506 0x89e17482271636 0xabc3bc804b1171 0x2e9c4544b1b84be) (w 0x14cc2fc87f91346 0x3c43cc86b6974f 0x23fe42988fe81e3 0x23aa5d8c46f098d)) (q (w 0x29a420a48eb86e6 0x29a62a084fa882b 0x22a211ec23d1125 0x1a7c1ac48a98b4e) (w 0x2ece05985c88d3f 0x136423e848316f5 0x7ec4da44d989aa 0xe2220cc419052a))) (q (q (w 0x222a240c4890902 0x6e2445c5f106e6 0xddc0c784350086 0x29da21ac5f10a52) (w 0x74c19e49b58906 0x18ec5a74a7783b2 0x25ee058897a96f7 0x2ed605d82e704ed)) (q (w 0x2cc05f82d715cd 0xa543d387e3159a 0x14e430a47a784aa 0xbbc11a47e385d2) (w 0x19f4328868b01da 0xcf419c81f50d0a 0x1c861b0872081db 0x17541fa80cf0825))))) (q (q (q (q (w 0x2ee631a8994976f 0x131a5ddcb170675 0x166a0e0c46b0382 0xe225dec5410a56) (w 0x8540424bbf88fa 0x221e443862a842b 0x13c25e0c5550dbd 0x3644ae44f18292)) (q (w 0x2f0e1ee838892bb 0x135426d84ad07ae 0x2a0c23d860e89b7 0x1b0418f8317175e) (w 0x17e4355c3810d56 0x2f160bb86448d83 0x136c45389b5177d 0xddc47d44db8876))) (q (q (w 0x23ee449834c914f 0x25625e3c25b15cd 0x22ca18dc3150636 0x2b211ec8a5047a) (w 0x17c447540ad84d2 0x26dc510837a84d3 0x8561e2821486f7 0xf1630f804f06f1)) (q (w 0xa52459c5ef0f5d 0x23ae2d683e915ce 0x1e224dbc63713e9 0xc2c18d47898f26) (w 0xeec1dc87888637 0x288626e89528f13 0x10e259ac49d1669 0xa5214ec5cd053a)))) (q (q (q (w 0x9345474bc981d6 0x9a62928268951f 0x1eba55ac0c11569 0xddc4fd4bcb8bda) (w 0x99c07b82a893f7 0x18ec5794bcd8bea 0x34c59e4af3849a 0x2f3e2418388967b)) (q (w 0xcea279c1d509e5 0xc2c01a89bf03a2 0x2676301899c937f 0x2f462e88361133d) (w 0xd24cdc6371335 0x39c19c833b03a2 0xc3456240358612 0x2b16359833b067a))) (q (q (w 0x2f4e5a08541074d 0x2f3a5eac13909a5 0x84c2bd4bcf88fa 0x22401e87de97af) (w 0xd8a044c5d909ba 0x221d0c0270742 0x2f66051801f0086 0x17bc31985c70549)) (q (w 0xb0c0ef820897b7 0x1ece3d988508413 0xd62428c16f1469 0x39451643598022) (w 0x37c54d4a2d81be 0xc34181864c946b 0xa0c14d86548c9b 0x84c1564a9b84be)))))) (q (q (q (q (q (w 0x17cc0c9889f0427 0x1b741df837897bb 0x2f7e1fc800709c2 0x97c16182990505) (w 0x140452d84fc8533 0x138405588d904f2 0xfd42e280050ba6 0x147a054c0a907f2)) (q (w 0x294054829917be 0x2a62e984e10be6 0xefc055c0f706f1 0x1c36e851f055a) (w 0x97c05485cf0592 0x9e62e985f309c2 0x28c46c827d1489 0xb2413c8a9b019e))) (q (q (w 0x2a42e782cb058e 0x174c12f84e10be6 0xa1c0678a448153 0x72c0b384fd03d6) (w 0x174c12f84e10326 0x150c5eb42798152 0x72c13e862709fa 0x2f7415682a90b9e)) (q (w 0x174c12f80a3014a 0x147c36e83bf0152 0x2962f984e104f2 0x59c27e81eb050d) (w 0x2ac5ee41eb8ba6 0xefc05281eb0396 0x2a413c86dd0a3e 0x97c27085f3000e)))) (q (q (q (w 0x5a452288d0814b 0x65400440a98ba6 0x17cc05485050a42 0x2a6052825f09c2) (w 0xa1c0e583fb11bd 0xde45228543070e 0x174c001816909fa 0x1ce456187628007)) (q (w 0x9e600b875a8157 0x12a439b83b10e75 0x2ae055827910e2 0xec2054c2af0151) (w 0x2a405542998952 0xd7c0f585488153 0xc28084fd148a 0x227c0ca800902d2))) (q (q (w 0x13842f9851f0a3a 0xe05285d304be 0x79c27e816906c5 0x173c1fd83850a92) (w 0x97c27085f30ffe 0xc2b280a50ba6 0x59c52281ea8157 0x79e2e9825f09c2)) (q (w 0x13ec2c6858f09a1 0x1144226838506c6 0x2a416485cf07f6 0x13444d82ad087a) (w 0x13842f981950dba 0x153405285d304be 0x72c05280090006 0x1342161c1e70156))))) (q (q (q (q (w 0x173c1c48451089a 0xb1c2b3858d0b1e 0xa1c054843d0a92 0x140427e8a4506be) (w 0x72c05582c302d2 0x174c12f84e10be6 0x2a60f380030a9a 0x2f7436e804d06f1)) (q (w 0x138405481930aea 0x273a001c00304be 0x29a41c440a98ba6 0xb242e783f31682) (w 0x146c1bc804d055a 0x2a40e585d304be 0x17cc00184e10d1a 0x5a400440ab8ace))) (q (q (w 0x221fdc1950587 0x6541fd843d9096 0x294055852107f7 0x2ae2f9800309c2) (w 0x10f600481690879 0x29427083fb0a3d 0x14021fdc5f30006 0x173c0b381eb081a)) (q (w 0xab444d86270f96 0x65436e804d17ba 0x174c12f84e1087a 0xfec2f98003014a) (w 0x10f2001c3fb0156 0x2272055c4e1014a 0x15220f5c5f306ee 0xd7c27e83890ace)))) (q (q (q (w 0x174c27080090d2e 0xfec161850087f7 0x64c0f381cb0c0e 0x97c2f985210a3a) (w 0x7ac05580a50ba6 0x1522161c4e10006 0x181c0e58193143a 0x140427e835f0712)) (q (w 0x17cc0f3800902d2 0x2ac05285d304be 0xb0c1b984e103d6 0x1f2c30440038006) (w 0x2961c282c90a8e 0x1d3a055c27d170d 0x1f5a0f3c0030a4a 0x24d200dca190036))) (q (q (w 0x51400d873505ea 0x6e12f870b11fa 0x97c5e689e10a09 0xbe068802e84fb) (w 0x149c2e9801b0dcd 0x59c555401b8006 0x173c08686090f96 0xfe406586551456)) (q (w 0x97c27085f301ee 0x27443a142c38ba6 0x45c09183390e76 0x45e1c282ff0f96) (w 0xb14046808f042d 0x20ac17883a3022e 0xa1c28182d105f2 0x5a41af80d1005e)))))))) (q (q (q (q (q (q (q (w 0x6c03982c30012 0x13842f9827d055e 0x146428a85d304be 0x6e1c283770006) (w 0x5a41af884d1699 0x3dc21680090b9e 0xa9415682af01ba 0x174c12f84e10be6)) (q (w 0x6c1bb80030a32 0x2cc45b8402f83ce 0xa1a046c0af003e 0x13440a1808d1112) (w 0xfe421380090856 0x2943e585cf0c7e 0x7b42a383a30736 0x97c27085f309ee))) (q (q (w 0xc29285270ba6 0xbc0f3801b06ee 0x5a41af8502811b 0xcec39a408f8ba6) (w 0x2e1c13d81ef0432 0x2f343e582ff022a 0x1f2c0b385030742 0xfe42e782c90c12)) (q (w 0x17cc046808f0012 0x14642e9825f09c2 0x6c1c283770006 0x7ba00dc02f03ce) (w 0x20a40b3854700ea 0x236c0ee8bcd0a0a 0x174c12f82af064e 0x14642f9802f0036)))) (q (q (q (w 0x287c281401b8006 0x5a446880290056 0x13842f98bcd0a0a 0x146429285d304be) (w 0x248c39a402f8006 0xa1c16880758e16 0x13840b485030056 0xc29385d304be)) (q (w 0x6c01782af03ce 0x167405585028057 0xac004836307f2 0x174c12f84e10be6) (w 0xae00d802f06ee 0x17dc39a88ef0c21 0xfe4065808d8b9e 0xfdc046408f84be))) (q (q (w 0x23c004838901a2 0x14c427b8a1f050e 0x6c01782af0056 0x174c12f84e10be6) (w 0xdcc1bb80030a4a 0x3f4154401b8e8a 0x97c2f982af112e 0xbe00b87468057)) (q (w 0x28fa00dc7450036 0xabc01587bb1196 0x22dc389402b84be 0xbfc3e58337045e) (w 0x201c10b408d838a 0xab402683790782 0x1454293825f011a 0x79c00185190be6))))) (q (q (q (q (w 0x7a404a408d85a2 0xb1c19e81cb0466 0x23a4004806710ba 0xde41c183c10772) (w 0xa94156827b009a 0xb440f3825f09c2 0x17cc00d802b049e 0x23429385d30a32)) (q (w 0x1bca047c0030a4a 0xbfc19b822f1422 0xb44046882b011e 0x2360f380030a4e) (w 0xc293822f0e15 0x1ec598408f83ce 0x105c24284cd014b 0x59c41a843f11ba))) (q (q (w 0x1054474814509f2 0xf8c1c183b9050e 0x13421183791306 0xac1b3825f01ba) (w 0x23438585db0ba6 0x149c29285190036 0x1ed4156408d8006 0x146412f808d0157)) (q (w 0x1d1c04785f30006 0x14642e9802b0e6a 0xe22015c01b0006 0x2f4458f844f0746) (w 0x122408a408d8ba6 0x1164047c35d082e 0x3dc5248a370b3a 0x260c2e7808d0012)))) (q (q (q (w 0xac1bb837307e2 0x97c27085f30036 0xfc4047401b8ba6 0x12e4304402b88b2) (w 0x10e422c802b0712 0x6c07b8a49146e 0x138412f83f10b9e 0x287a015c5d30be6)) (q (w 0x5a458f82870746 0x2f5a046c5d317a2 0x148c51583c30c4a 0x17cc07c81950872) (w 0x23606b808c811f 0x23400480cf0055 0x17cc1f885cf011e 0x14942e9825f09c2))) (q (q (w 0x84a015c01b0006 0x17cc0e58b3b0326 0x1bc2046c01b04be 0x23e388874110ce) (w 0x59c14382f90229 0x292451b8459011a 0x174c42e80cf04be 0x23a07ec4e10be6)) (q (w 0x234c59d408f80ea 0x20dc1768829022b 0x97c2f982af12fa 0x72a08bc01b0ba6) (w 0x1eec41b82c7022a 0x2174067801b04be 0x48e27085f30ba6 0x2ae41e38a230e9d)))))) (q (q (q (q (q (w 0x114c5db843f0272 0xbec30489a10c7e 0x2c3438741dd858e 0x14d43a141dd83ba) (w 0x29fc0ee81ed8e72 0x6c14d85230a9a 0x3f40678117011e 0xc29285270056)) (q (w 0x17cc2e9885d058e 0x16120eec12309c2 0x26ac1dd8143099e 0x213404a809106ba) (w 0x71417c81df03d2 0x174c42e83f503ba 0x8540028067014e 0x17cc091829b0a46))) (q (q (w 0x23c003801b09c2 0x149c07e80cf022e 0x292048c0030a4a 0x133424184850996) (w 0x59c20a8417087e 0x23c048828709f2 0xac29285d304be 0x1c293806707ea)) (q (w 0x33c08b80050006 0x2465bb8104811f 0x1214265807b1662 0x105c21f84cd0906) (w 0xa1c27c8167082a 0x174c12f808f05a2 0x3741fa802b0a4a 0x1c29380fd00ce)))) (q (q (q (w 0x33c08b80050006 0xb4403a874e80cf 0x1d62e98145050e 0x69c02b82e11465) (w 0x8bc491833b035a 0x141c03a874f0e16 0xc292852704be 0x59c52740758e6a)) (q (w 0x45c03a407b8ba6 0xa9413d8b4880eb 0x7242bd86050f96 0x23e0ca825f0be6) (w 0x148c04788130119 0x35c06a8009032a 0x14942f98075015e 0xe0c033801b0006))) (q (q (w 0x13841ae807b070a 0x23e3e58bd680eb 0x236c41481671269 0x2d545eb40a58ba6) (w 0x19843a840a78712 0xbfc053857101fb 0x1d429285d304be 0x17cc0ca85230a9a)) (q (w 0x29e001801b09c2 0x15343a8831101f9 0x65400d84e10a46 0x148c2a681ed0be6) (w 0xabc015801b09c2 0x65412f80a7054a 0x2d541c4402b8be6 0x654291802b0ae2))))) (q (q (q (q (w 0x97c2e980750036 0x23a2015c5f309c2 0x1d4015800901ae 0x292015c0670ba6) (w 0x97c1578b5d11a6 0x13842f981950a46 0x235405240678036 0x1d615785f311b2)) (q (w 0xbb441482f30229 0x1d405180090052 0x17cc157811700ce 0x19e00d85d304be) (w 0x182203ac0f91191 0x110416584591502 0xfe44468b870b9e 0x148c04782ac8147))) (q (q (w 0x24029816f00a2 0x5a40b381ad034e 0x97c27085f3028a 0x14600d80030a4a) (w 0xa1c17882f90119 0x1462e9825f00a2 0x240b48699050d 0x21bc37d805101f2)) (q (w 0x1d1c11785d304be 0x3dc0514051802e 0x13842f9874700a2 0xac00d85d304be) (w 0x233a028c01703ce 0x23e12f88370fee 0x219431584b30c81 0x18145158517032a)))) (q (q (q (w 0x97c2f9808d0f96 0x19c00185250a4e 0x149c028870a811b 0x14601587450006) (w 0x28e23b82e3105d 0x34400481950155 0x17cc43786fb0196 0x20f2053c22f04be)) (q (w 0xe242e7807b07c6 0x99404685710c4e 0x153417f86610e26 0x24640ca8523055a) (w 0x5c38780a30de6 0x13842f980a70e1a 0xac00d85d304be 0x2bc001852703ce))) (q (q (w 0x144057881300a2 0x6e23b8b9e8007 0x19c39a402b8df2 0x224440240038006) (w 0x1d1442f86fa80a3 0x18cc264862a80cf 0xe443dc408d8b76 0xcf419c861503ea)) (q (w 0x1e82051c9e51326 0x1e743088493072e 0x184c22185f90bae 0x198445a83b70bf2) (w 0x2ae09c89f2814f 0xa3c5c0803f01e1 0xfe07787d30f22 0x2eea078c5ed10c5))))))) (q (q (q (q (q (q (w 0x2ad420440fd92c6 0xcdc0e98610822b 0x80c3d2411785c2 0x18e42bb412393a6) (w 0x6562ea87ba8287 0x2d4a0eec3270f91 0x17a455941e785e6 0x7b606b88c283d3)) (q (w 0x2eaa109c60316e5 0x12e43c4423387ee 0x29619380a4849f 0x1c82132c5ef0ff9) (w 0x2cc59b427b81a6 0xa6e2f38a9084fb 0x2d7a156c59f0abd 0x3ec1be42c38566))) (q (q (w 0x24c105808481f7 0xacc38e40858136 0xacc0db409391b6 0x180c5ab420b8496) (w 0x11fc5b342c58c6a 0xb442988ace8593 0x1ffc103851e8597 0x2822103c5eb0b86)) (q (w 0x11ec3fc42ed8c72 0xe042fc8a83175e 0x184a17dc67f0d7e 0xe9a19bc5fb0886) (w 0x13ba1afc0770a8a 0x3dc5cb4363839e 0xa92003c5f5000e 0x1cda1bec2af11b6)))) (q (q (q (w 0x4f44c4439b9712 0x1c2c41981071122 0x26340d343a38c76 0x13ac4888ae70d02) (w 0x102447585ad07d2 0x20cc39289b910fe 0xba43fc81190e16 0xad4157861305b2)) (q (w 0x1d321ddc5f90bae 0x15342ad85950a52 0x2dec12582ff0c3a 0x1fe431d85310746) (w 0xb641748ba70e9e 0xf9c2fc879d05a2 0x20cc204835510fe 0xe8e1dd81190bae))) (q (q (w 0xaf615e82bb0525 0xeee2f684b31415 0x40a1e1c0cd1435 0x29ba1f1c05b0182) (w 0x29ba1d9c3b3076a 0x14021fac3af075a 0x17440b1836107be 0xfde07c8a2a87bf)) (q (w 0x9ca0f4c1e90d6d 0xfee12a8293118a 0x1ffa206cb6d16d1 0x5dc3c544158ae6) (w 0x1ec40db44238bb2 0x14ac15a8161147a 0x221c52a8250884f 0xca41a7834b03be))))) (q (q (q (q (w 0x94631b899483bf 0x1924329848d08c5 0x16cc4bf434b8d6e 0x10b612f87d48857) (w 0x245221ec0e7137d 0x6345174443863a 0x113e112898e889b 0x2b3a228c5ff1761)) (q (w 0x2412229c53d157e 0x258c58b44598cfe 0x10762f0841c88c7 0x11ee1a68b5b10f5) (w 0x107a246c3531155 0x16dc206449381d2 0x13260bd828e881b 0x1922265c46b1225))) (q (q (w 0x18e410944cd80aa 0x72c3ff87f2899f 0x13e610d868089ef 0x7cc0fc8af50c1d) (w 0xc344d8833b0a7e 0x176435989e50f72 0x131a0f9c6ad0d9a 0x11cc17180a38146)) (q (w 0x14165c08b1289f7 0x11bc26083910c1d 0x3a453685048723 0x77a212c497084a) (w 0x55631c8155047a 0xe3c25184ab15c9 0x1ec44e641df917e 0x2c642fb86050c26)))) (q (q (q (w 0x296414d423d8652 0x66a282c9eb15a2 0x12145ea4045808a 0x145e1c3899c8a2b) (w 0x2be2024c3c10091 0x18043c784c503a2 0x21cc59a8583091e 0x2b4a1e0c3110676)) (q (w 0x12d447b45198626 0x151e41487188a37 0x24522afc3931029 0x2ea41c445678bba) (w 0x1f435b45778466 0x138429280a88af7 0xa6e0bb829a8153 0x91617982450699))) (q (q (w 0x160e2f586030c59 0x2baa163c2c70395 0x27ec00445858632 0x163e37087188b1b) (w 0x145a2cec25d178d 0x5345da4517896e 0x83c0cd459f8e16 0xca4132864a8337)) (q (w 0x16de16b893c84cb 0x16ee2ee814d0f4d 0x135609d848509a9 0x1a822e7c45d11fd) (w 0x1b0c20845e9872a 0x1062304c45d0c1a 0x2ada20cc2550bba 0xf9c008838d01d6)))))) (q (q (q (q (q (w 0x404263810707d2 0x2f441f87ab1082 0x1ffc167401188da 0x24ea167c1cb064a) (w 0x11cc429438d80a6 0x2a1a236ca0105ce 0x1e3c1d58037084a 0x2e0420f8a6d098a)) (q (w 0x125c07489e3020a 0x7045cd43ab8bb6 0x1096061846b0762 0x80230ec2af0e31) (w 0xb9c56746258966 0x189e061880a85cf 0x27e231fc2790ec5 0x1514558464b8652))) (q (q (w 0xc8c46d832712f2 0x5c3ac43238706 0x211c38c46558ec2 0x1a3644881048cff) (w 0xc5c34bc4530f71 0xf943ce88b508ce 0x17bc0f887510952 0x2d3c0d782d11052)) (q (w 0x97c2ea81e711b6 0x1d2c26e84ed0e32 0x3a4048824b177a 0x18ec09d813d0df6) (w 0x1a663a683dd0716 0x93423d80bf13b1 0x29b420f86e71626 0x1c2c40783410f2e)))) (q (q (q (w 0x122c25d871701d2 0x1a6445784d70e32 0x1d1c2ed863b0e9a 0xf741c2838b0706) (w 0x216435a447b8906 0x2abc29889b30b8a 0x1c2c3a588430b2e 0x1c5c1e28565138a)) (q (w 0x135c38c84bb0652 0xe141c1863b115e 0x2cba34cc48307ba 0x11c226c44d031a) (w 0x244159824b0a52 0x11ec34c813d01d2 0x11ec3a746998e8e 0x64c2a281ca88f7))) (q (q (w 0x2abc04685970c0a 0x22041948565138a 0xe141c1863b0976 0x26d426b85f307ba) (w 0x1a6424183dd0c76 0x11a046c47b0e9e 0x3a4023c0910566 0x11ec046813d1102)) (q (w 0x2363a3874f0d32 0x1d1c074813d008d 0x20a446d8b4e808f 0x1c6412f85d503ce) (w 0x1a5a0c9c1dd09da 0xf9418b847908ce 0x1d2c26e88b50f3a 0x7c43a884a9084e))))) (q (q (q (q (w 0xb4441485ef0542 0x79c46d8349035e 0xacc3a6825f0baa 0x27b438c41af8496) (w 0x18ec0488193035e 0x14a4226419381d2 0x24402382b30496 0x4f437d80e90326)) (q (w 0x236a023c7470276 0x6341a7820b03c6 0xacc12585290bbe 0xca447287508123) (w 0xa320c9c5db05fe 0x1e5c20f8acd0766 0x12a430085350246 0x141c3a885db01d2))) (q (q (w 0x22bc38c80910e16 0x1d3c02387470c76 0x84c4fc83888123 0x2bb40d541af8c76) (w 0x203c56689730d02 0x1bec2858b070e16 0x29b43cb836d083e 0x13b430085350246)) (q (w 0x18ec19980e90952 0x1d44048874d0e9e 0x1d1c2ed8193035e 0x23402388af0e32) (w 0x167a023c74f0c76 0x1d2c08881c70126 0x16e42e8871908b6 0x244f489450b66)))) (q (q (q (w 0xe245ca84ad1526 0x17d42bb86fb179e 0x5ca046c3f10876 0x89c4b682190162) (w 0x1fe4298859701fe 0x1d34373870b1122 0x14c417340918bf2 0x92c22b85970e32)) (q (w 0x117400587510122 0x37400480fb077e 0x222c5498b6509a2 0x2341eb84b1077a) (w 0xfc421d85f50aee 0x136c09d86fb027a 0x235c173408d8c76 0x26417e87190afa))) (q (q (w 0xacc1c183230692 0x63454a40918496 0x92c04884350a52 0x53a048c5f50566) (w 0x167c38c894516fe 0x1d4404888b505fe 0x13443a5848b0966 0xe141ee84831706)) (q (w 0x4f437d808d0706 0x10ec1f884db0276 0x11e3a7863b008e 0x1c62046c4770745) (w 0xf9c11b4091818a 0x53420284090abe 0x208c309880b03b2 0x192c3a840938bf2)))))))))) (q (q (q (q (q (w 0x12c426b845d0126 0x5c3a383a907ae 0x22bc38c80470e8a 0x6ba049c74f0c76) (w 0x18ec19484b3090e 0xf8455240ff8276 0x44624383890592 0x48e385813b0c76)) (q (w 0x93457982cb0699 0x122c537854d154a 0x1c2c09d863b0246 0x1dec24581108247) (w 0x1d442eb812305fe 0x1c64061809301fe 0x4ec58388af0e16 0x5c3a3874f0c76))) (q (q (w 0x1d12049c0470e8a 0x4f455240ff818a 0x1c2c07f8719164a 0x6fc046875081ff) (w 0x17d45d180990e96 0x92c04880170e8e 0x24c37d883301fe 0x11c3a2874f0c76)) (q (w 0x23648e8718808f 0x6b456c8a350439 0x1c2c448814d101e 0x1ef2048c74b0dce) (w 0x126c59940938566 0x2660828a350d5e 0x11bc09b86e71122 0x1c2c23986fb08c2)))) (q (q (q (w 0x4462e8899e81ff 0x1e4208843f0122 0xd34094824d048e 0x117405780bf01fe) (w 0x11cc37d846b0e8a 0x1e63a481350126 0x1c2c03c8a8f1549 0x11cc37d81350126)) (q (w 0x204c0ee40798e92 0x1bec4498aa50e16 0x6d2048c74908e6 0x10fc5bf8023005a) (w 0x2b042df8413082e 0x8fc15982c303ba 0x1c2c362874a8047 0x11842378098805b))) (q (q (w 0x1c2c44880bf0dce 0x4d404880af0046 0x224c235874508ba 0x1d2423986fb00f2) (w 0x6440418b468047 0xf0c1f980091682 0x20e1b085d10826 0x2461ed856f09e9)) (q (w 0x2060c88081042d 0x8da049c267021d 0x2b342fc8acf0ab2 0x15b4129874d0ea2) (w 0x6440408a2b0ad2 0x2445a080930012 0x20c21f840b16fe 0xb4272836106ba))))) (q (w 0x11bc22e813506a6 0xb44235874508c2 0x1e4449823f05ee 0x8c09b87750e16) (w 0x1d243a784730df6 0x2d808e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026920227353051177),(1,127008962437301),(3,69521425950599287018021011),(8,53332018651165),(9,6778396717),(11,712789),(12,3136216737647807332357),(13,5704744989),(14,68010120926460533521105029),(17,633898146159757122521067659317),(20,9002857885867424759941),(21,864776896066879548),(22,633884846831998173790279016501),(23,1753173),(26,532535),(28,3691323399),(29,64874877435942),(30,531481387657347079),(31,391859351230799900),(34,1035927981531652233),(35,123708011634800),(36,15436669071),(39,1148550411634647175),(40,9664389161),(51,116558701961266),(53,59380406452284),(58,8523364137141049639047),(60,633898146159757125272463974453),(61,8449626711987857039533),(62,22542538678277),(66,62871743399174749788635270),(68,31133566358615309953417220),(69,50581561843748),(70,959372835784204340),(71,609140250887782074883392061588),(81,3579082730948629372988),(82,1031430430359216309),(83,4685977453959947206716),(84,1085494519158710445),(85,77077913344508114605678737),(86,7748474768760792842387),(90,222656809050118),(98,5704687645),(108,810733704968315012),(109,116558702747783),(112,8117535783463230546077),(118,2271845296823081182909464154619908),(120,1148541614467752086),(122,56630687752199),(125,5172583969359294525661072386572422),(126,382841705675980841),(133,77078245412924138787963070),(136,8449599695888791928980),(138,3394583758416938303494),(139,67074571878445),(147,544759510679549845812714553484),(149,6375858196),(151,1837521980657090636),(152,51681207427091),(153,60480052568102),(154,106115691372641),(161,1148541613930717359),(167,7932969250889076744342),(170,5172623587974355446208614662144157),(188,56627600588807),(191,10846928735012546469897),(192,3763527634444456624148),(193,88859811120687052333850660),(202,959370087072440467),(205,1035932929870848134),(207,35665710034617308832768041),(210,3691323409),(212,4353823459645763911687),(224,6510256205),(225,175375997321260),(239,38387896287285699372818473),(240,9445818464106941382829),(244,1906761929699564263976769983397892),(245,8560329705974398378119),(246,8560320691626237665413),(249,33853723392869450035855425),(251,6510256169),(254,292187097019033137788999819302),(256,9445881516150320717996),(258,30226281707103378114510854),(259,77078282337941882249027756),(260,12819341489),(262,1144046262788145329),(266,16040190086),(272,4362461201),(280,8523620381),(281,9076811514592278274183),(283,33853944789827131569438764),(286,633902377326338797980714606684),(290,77378373754332165681971345),(295,9445881502405955821775),(296,77077913376038258994585776),(306,348491517859476150502009712082543596421288),(308,1085494519158989007),(316,139652204838999),(317,69218862224589580804358277),(318,3557064723),(319,846777897163456660),(324,828761848849604741),(326,33854018585804027250196524),(327,34088551759894),(331,1122326),(332,69825498636373),(333,495452587550908438),(334,74357129229051205103542439),(337,855785096552431766),(341,5704687638),(342,110621398472192531379150926),(350,531458295094239254),(351,1153061707239112815),(352,572024230804594735),(354,1148550411634614491),(355,138001394286764),(357,15906349183),(358,67077793030189),(359,77076142290419659933319322),(371,69826236555293),(374,77077323035185856701276317),(375,1476534279),(381,2576145823130181102813050780991534),(386,8523358267),(391,4686022498752313917487),(397,38385719337267581029810204),(402,140200686117036),(411,6376087612),(416,7919591511),(421,18777313049620447998804770585506267140),(428,1459212463857246217),(429,490943490231140372),(431,72845898136035275568423069),(433,486444291670286381),(442,77378373754333815083630737),(445,631423777459952433327488295118),(446,74356059173770395689255078),(448,224306412503116),(454,1122359),(455,67077793497165),(456,67076719624269),(461,117661972824128),(462,9002984002601856114836),(464,14228693133),(466,9408924968811891458255),(469,794711),(472,6510329941),(477,9408852906269715611783),(480,572022030372421697),(481,9003002018649833971859),(482,9408924972111030304974),(488,131947905556497),(490,4132476041012858945552),(492,123709689569425),(495,70126147137343278460076165),(497,46731995824133),(503,14647120165776485146642),(506,8523489359),(507,7932955736241568268423),(509,5192774759006482977148132640604180),(515,382836208453361669),(518,74357977846845786507894990),(520,990910679573102740),(522,1148555909729673388),(524,255033179546553311831286497284),(526,69824827506767),(527,51682885550102),(529,463909248217456662),(530,6510256181),(533,1130504673687797908),(534,7932928714644005372054),(536,67103352950438941372235908),(539,3691421725),(542,8523358263),(545,69826907660338),(547,4353873005292334759986),(548,55617340012335922936791142),(549,423388948615282714),(551,4362444841),(552,1837530776884428877),(553,69825767161901),(554,122608030015634),(556,3320792278522472734724),(559,6510305365),(561,382841706682613801),(564,62128917225549),(566,6509994013),(568,62128917159965),(576,121510330744989),(579,77380144799411770892746909),(582,108309479464996),(583,572022030372397118),(585,6308945990),(591,572022029969711126),(607,6107603004),(612,279253416621031431),(613,8523620437),(614,1787938948811661316),(615,1148541614736023735),(618,77379554490087315307241629),(620,77379554490087315307290784),(621,9445818456958974992544),(623,224307217989731),(630,5838905373),(632,2292162378722577750525911377485865),(633,486444289657118765),(635,631423173033954123608812273836),(636,14610114072242869862441),(637,436898647113211933),(639,1062977070777794724),(642,633902372935536255949309526038),(647,2393596711172995571834372174790660),(648,531481387455291399),(649,495452588557656105),(650,68010268680586249578455185),(651,77380661402831324217827543),(652,2089244186245757611359441625718788),(653,77380661380305079072579744),(663,128108541542441),(675,106115557081140),(677,67625804152854),(680,34156250045217882449068076),(684,572024229798355023),(685,38387490413869084560539692),(687,8187912261),(689,13503584176538181550119),(691,4161200178),(700,1080995317645107374),(701,207989644148403042586919583750),(705,9445881510652762874046),(706,252558810625198520023753236484),(710,69823436044574056038678660),(711,77078282130749906077515828),(712,9408947495606993559729),(713,9408924972660719100111),(718,2029371555881054167044),(720,47832446869511),(731,6174498869),(733,454893802491289622),(740,30829305680793252013326340),(743,995351047013048361),(754,463918595073040425),(756,4132561619850535206916),(767,1837530776884428881),(768,69826907979835),(771,74357940935341591244529842),(772,534854477731869918271751233577),(782,106115288719412),(783,1148550411634647238),(784,69826371108911),(785,572010484829003831),(786,77380661380305078736838828),(787,50583239565348),(791,1153061708313116862),(792,6778658893),(798,594278925824170941534547869856),(799,139652339761278),(801,1031427681043259561),(802,8523276326),(803,216055242866692),(804,218254266122244),(806,213859374194732),(807,55531578957860),(808,222652312633348),(809,224851335888900),(810,126458200227942),(812,3252489),(813,572024230804987983),(814,9076667383459068944534),(815,454899300049461268),(816,8523726910),(817,3318031),(819,1819489987478298665),(820,3318037),(821,69823350825001),(823,3219749),(824,3252517),(825,67076987822125),(826,30829748465705265861550086),(827,1008905279020638229),(828,3252519),(830,216057927548972),(831,9408924967160811806772),(832,217707194990636),(833,216060075294796),(834,222105241501740),(835,224854020571180),(838,9664012310),(839,495452590638030889),(840,5704589317),(842,531478637602889783),(843,314467298971399064510628577326),(845,8523251547150365327510),(846,7248511027),(847,1787975236655292420),(851,3252551),(853,2576168111189044360973953905819711),(854,222657145061452),(855,217709342736460),(856,218259904036963),(857,532539),(858,486444288650321940),(859,25389360799403214108672004),(860,3542180230654153293840),(862,73752924623181820881182740),(864,314470925675070935401983737919),(867,18135842856281024290144260),(868,200664764760108),(872,18135842856281025699545094),(875,77380661420849020725223623),(877,37936372719621),(879,3431477246563149266988),(881,66498890031566697129222185),(884,1220616),(890,1148524020670898357),(906,9445881489759290073248),(909,9408965510005369086174),(910,8523251547150365376681),(911,224855832305670),(950,35737685041172),(954,9445602261084029583517),(955,4362567735),(956,1148524020133961878),(957,69826907979838),(958,8523595831),(959,3763563672035219521540),(960,59379802611780),(961,224853684822022),(962,46733271195701),(963,46733271162933),(966,8523620407),(967,6510329933),(968,5838921748),(969,1153061708313116883),(970,67624126308374),(971,51682885394454),(972,47832917008437),(973,4686022498755535159343),(974,8523579452),(975,47834259308599),(977,7932955736791659724950),(978,69826908110942),(980,9408965508355497320620),(982,69826908110910),(983,9408947495606255362220),(985,3691421701),(987,69827176415294),(988,3320765255823988736044),(991,9076626847213796114495),(992,1013428127954018461),(993,9408695262688423854230),(994,77380661164111953577566368),(995,32989040254996),(997,140200551833772),(998,56631627382820),(999,46733808001044),(1000,55617339782623201728381015),(1003,62126769537041),(1004,33854018585810625662386222),(1005,8523358256),(1006,3320765255821304053764),(1007,2140029502323630850052),(1008,9002970490152766119957),(1009,62128581353501),(1010,4362469423),(1011,67627213692964),(1012,12684574828),(1013,531458844581601318),(1014,463926291520200745),(1015,8523620432),(1016,508962289740324932),(1018,454892702644117542),(1020,8523710556),(1021,1080989267109191734),(1024,4362510384),(1025,67077793128493),(1026,712712),(1028,15905800284),(1030,16107995245),(1031,2751643665),(1032,50581897388052),(1035,81919790981188),(1036,9002857885867559002276),(1037,46732935602212),(1038,125350030385157),(1039,4353927053983474966566),(1040,50583239663669),(1042,127004800630824),(1043,508966138299514948),(1046,490925348289396781),(1048,50583239688252),(1049,10469679125),(1051,9002839869819446468756),(1052,5704704053),(1053,79172421296209),(1058,14966071388),(1059,9408924967160811806901),(1060,1220630),(1061,8560320698775009263749),(1063,67077793423452),(1064,9076843046387409870887),(1066,6174449693),(1067,8449599696438547423365),(1069,604181237950603217833564741682),(1070,75566940623001156706558099),(1072,531460493849042982),(1075,35738154770449),(1076,604172774658092074357392375956),(1077,30528476340580330452099078),(1078,9002984003701568995476),(1079,4362469405),(1080,8523538497),(1081,8523358268),(1082,9445818464106941358256),(1083,77378373754333815486283921),(1084,819740899793092629),(1085,77380661164111953577377937),(1086,572024230469492830),(1088,14362534021),(1089,66497856833787026402869393),(1090,1148549312122667180),(1093,8523409190731657134287),(1095,9408965501208202059959),(1096,9664012297),(1097,106115557081245),(1098,9408947493957323702462),(1100,6789217052028778020901),(1104,8523538487),(1105,9408924951217289207968),(1106,77378373727311667630702749),(1107,8523368657785120546951),(1108,62129185456179),(1109,62129185521700),(1110,633902377621486702610177392800),(1112,8523251547150365376687),(1113,9408924967160811806892),(1114,8523595838),(1115,8523538494),(1116,9408708773487305965734),(1117,846777897163235461),(1118,9076843046387410083975),(1119,69826572509278),(1120,1022420481855627428),(1123,77380144655275690485457056),(1126,9261364533069014925476),(1128,8449437547608159715461),(1133,106115691372716),(1136,66497856797758229383905413),(1137,906210194052786850746367066150),(1139,34154294447124747430969348),(1142,77380661402831873436532908),(1143,10469515325),(1144,3689754181594427990020),(1145,4169455102501000355844),(1146,6510329885),(1148,418872699906048006),(1149,77378373754329416970010781),(1150,62125158727697),(1151,454914143926263849),(1152,508962287257034793),(1153,2751700997),(1155,59380406648868),(1156,414377900197380116),(1157,62128917282893),(1158,32988905766917),(1159,106115355779217),(1160,218256749289476),(1161,8523620444),(1162,64875347238962),(1163,450580),(1164,99516339626118),(1165,9076622334260735811613),(1166,959372835784401053),(1167,6510313563),(1168,69826572197929),(1169,62126769537065),(1170,67623992074276),(1171,5704491030),(1172,50583642480660),(1173,508966136890007593),(1174,64875347238931),(1175,405366852517289988),(1176,62128917225513),(1177,696339),(1179,572017629976780822),(1180,59380540940324),(1181,450568),(1183,4362526768),(1184,463924642386993193),(1185,73752592536779443454517405),(1186,8117540287063797440645),(1187,222653050953734),(1188,62128917282895),(1189,123314603064809023437594630),(1190,69826908004411),(1191,335879),(1192,982960056644340609500383092757),(1193,62129185767492),(1194,6510256208),(1195,69826572492860),(1196,19345063877848428137775132),(1197,33853944789819433645621292),(1198,4949472509238775234868747282079876),(1199,508962289740324900),(1200,6510215247),(1201,26642915369),(1202,531481387456012367),(1203,32644391618763516815966236),(1204,544758907139085345617897300116),(1205,564567156693471044646867304605),(1206,6174498845),(1207,9408965508355497582782),(1208,73752518749803148616515732),(1209,33852284393686771224117264),(1210,906210194089666827543604756526),(1211,6510190609),(1213,3099395315889982316550),(1216,9076798001593969074199),(1217,117110136283270),(1218,4686022498755535536175),(1219,531481385576587302),(1221,117661972742198),(1224,6778691661),(1227,59380540940356),(1228,47832447107091),(1229,9408924972110560370878),(1231,9003002018100078477460),(1233,4686022498755535536207),(1234,66498484090639526938181777),(1235,77380661420849022000152751),(1236,7859141737249454276765),(1238,5704925213),(1239,35737819275286),(1240,531481387657076783),(1243,9408965510005369061569),(1245,67077457584181),(1246,131407076188294),(1248,62129789771824),(1249,62129185521724),(1250,1148550411634352305),(1251,77380144830940816776732848),(1252,62128917282833),(1253,77380661164111953577476256),(1258,544758000333963606812479692934),(1259,8818399452329718177942),(1261,572019281391935567),(1262,77378373745327715944472721),(1263,77380661294714143680905388),(1264,8449437547608159789189),(1267,34088551882774),(1268,9003002018649834406021),(1269,51682885427238),(1270,3557007382),(1271,4501537032622733451317),(1272,9445881516150320775343),(1274,9445881521099398504670),(1275,9445881514501254799550),(1276,9445881516150522241214),(1278,628947897750361596845895303334),(1279,105011279749170),(1280,3557179421),(1281,64875347238965),(1282,35738288988177),(1283,8523276341),(1285,9076798002144061571207),(1286,46733606707253),(1287,1130525566757953671),(1289,69826572509246),(1290,69826572509239),(1291,1008892084881104917),(1292,2751627281),(1294,74357830281905344559308966),(1295,131957301805245),(1296,62129320009796),(1298,35737685082148),(1299,77380661380308926557970608),(1300,609136020754362200886062203014),(1301,7932955736241568268438),(1302,292768613348335620),(1304,8449437548707872800916),(1306,26642407428),(1308,4362584117),(1309,454893802491289620),(1311,8523251547150365376678),(1312,9408884439714182652111),(1313,727944410211952903635519995910),(1314,73753035317191154599231637),(1315,1842018980395655174),(1317,8523538514),(1318,572022031244574771),(1320,50581092057133),(1321,131957436235919),(1323,1004367593928802326),(1326,9261373532570748764310),(1327,9261364524271848161428),(1328,30240126844950),(1329,454892702778163205),(1330,4353895502397200211990),(1331,64877025083411),(1333,47832446959624),(1334,64877494984723),(1335,8523726942),(1336,30226281788180813576192004),(1337,47832446976007),(1338,67075914219597),(1339,7315398701),(1340,17047142519),(1341,14362787959),(1342,62129185456164),(1343,77077544414117043620905126),(1344,9408852905719624155286),(1345,4169455102501000265774),(1346,1035913683047981077),(1348,62129655373872),(1349,277332120254906584634660798468),(1350,1475820599486753849348),(1351,77380144655278989489971345),(1355,29017651170518961356374044),(1356,712724),(1358,69826572492892),(1359,1842034374364053553),(1360,1148550411634647206),(1361,463904850171043881),(1363,74356059178275094828253334),(1364,46732801130504),(1366,47832715681845),(1367,9445881521099197178046),(1373,46733808074805),(1374,10773132750418941878293),(1375,55531914371117),(1376,1103486374659940518),(1378,405366852517634096),(1379,32989308690452),(1380,7248502869),(1381,126457663250599),(1382,29140413947945),(1383,8523710524),(1386,255033179546553315131432206357),(1387,2140070035821533782020),(1388,3959857188),(1389,3557105669),(1390,6510329947),(1391,8523358261),(1392,218256749264900),(1393,382837857251065897),(1396,7248535643),(1399,27203708975711765798461486),(1400,62129789706317),(1403,26391030702085),(1405,240187571441019951737509085201),(1406,508950742452011053),(1407,1787975784867209222),(1408,62129655373895),(1409,69826572312624),(1410,9408695262138332397718),(1412,1008892084881170517),(1413,5838807047),(1415,1783487578738401321),(1416,217709544120398),(1417,31133160660864922755940356),(1418,7248248891),(1419,217707664891948),(1420,9445881521098123124919),(1421,1148524020133961863),(1422,98530332310453589293457414),(1424,633902377990552206066352316566),(1425,604182446138422438739300499484),(1427,7121298999747529670705),(1428,6789217052029113639004),(1429,7248248883),(1430,1157565304919687264),(1436,14905261979071758606377),(1438,117108525670534),(1439,1008911878170869847),(1440,1031444175731146949),(1441,4686004449718382747689),(1442,463918594066391081),(1445,90716957892709),(1447,77380144655278989490167977),(1448,47832447131665),(1452,531481387657338959),(1456,8449568153646822473861),(1457,67076719550524),(1458,9076811516241478590662),(1460,1103503968993730758),(1461,8560320682272401825812),(1463,74356280566225577106915463),(1464,11275468820),(1466,10134134837),(1468,572024230805119023),(1470,100065692762245),(1471,118209782145156),(1472,180229),(1473,69219305189674169868632270),(1474,15905554492),(1477,77379554359468630516023453),(1478,140202699579596),(1479,508967237810921513),(1480,65289853238753650522161189),(1481,50583239294995),(1482,74357424422003927749927046),(1484,126457864577158),(1486,59380138156052),(1488,12684271645),(1490,508962286787174420),(1491,572022031446220829),(1494,1148522921024938140),(1497,252555787978608090124245843972),(1499,990910679572979859),(1500,77077913376038260135559344),(1503,1013431426489106636),(1504,314470926228486768960565788716),(1505,1085491219885859022),(1506,69825901027369),(1508,531454995955236871),(1509,9408924967162288283820),(1510,968375087236694163),(1511,123709890928846),(1513,4888627757517009094939016997478540),(1516,10134659209),(1517,77077802650515278864507046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755658,get4 s2755658 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755658 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c0d6801312e5 0x1d2c0a6886b15b2 0x267c21f40818e16 0x174422e802d0822) (w 0x21c09b87750102 0x1bec44981f10046 0x11bc03c82d108e6 0x1d2423587450666)) (q (w 0x1f7a016c74f008e 0x95c0a581470062 0x9cc13b800904b2 0xb405780cd01a6) (w 0x8c09b87750e16 0x1e4168889303e2 0x11cc37d846b0e8a 0x8e02387490e9e))) (q (q (w 0x9cc29f82570d91 0x196c3dc402d959e 0x17e42eb802d05ae 0x12642ae8a6e805b) (w 0x2061ea87ee80f3 0x2b3c041c1d704ed 0x1e4357408785ca 0x9640a986c70c92)) (q (w 0x24ba048c27304ee 0x40432d86e700b2 0x2dc2049c137020e 0x20204cc24d0496) (w 0x286435a802d00f2 0x18341a382b30e16 0x24c043813505a2 0x11cc37d85d70bf2)))) (q (q (q (w 0x1d4404c846f08c2 0x11c3a480230c6e 0x1e411b40818e9e 0x1d32016c087005a) (w 0xacc03cc71d007a 0xb4048814d0e16 0x9cc13b82530b56 0x4d40438081159e)) (q (w 0x1d442eb846108de 0x1d243a780230c6e 0x1254156402d808e 0x9b42d783ef007a) (w 0x20605985d709ce 0x9c412985ab00f1 0x1e8a03cc5d70102 0x241e1843f16fe))) (q (q (w 0x14ac13883df04a6 0x8dc3a581d70ba2 0x1d1422e8acf00f2 0x2bc23986fb08d6) (w 0x1ab436c86af0566 0x196c1c086530062 0x1d442fc85d7026a 0x11bc23080230c6e)) (q (w 0x2fc3a780470e92 0xbba03cc02d0166 0xd1c09b86e701ca 0xe04329807905a2) (w 0x4d4159824b0cb6 0x11cc37d846108de 0x18dc3a885f90bae 0x11c3a4874f0046))))) (q (q (q (q (w 0x1e601680b3017e 0x196c1c0894f0ca5 0x2cc03c870b0bae 0x1d442fc802d017e) (w 0x11bc23080230c6e 0x8e02387490e9e 0x130c3a8848b1165 0x130a016c1c51226)) (q (w 0x194c1e583cf025e 0x2cc08280e5098e 0x2a3c3738b711122 0x1e638581350c6e) (w 0x224c3a88637151d 0x4d4016891316e2 0x1d4405f80788103 0xb448980811126))) (q (q (w 0x8c02387490e9e 0x18dc422823c805b 0x244c3a840798566 0x11b437d802d00f2) (w 0x11c3a4874f0046 0x18dc26587508047 0x1d1417a8749169e 0x16441a4402d923a)) (q (w 0x1d442f7863704ca 0xbd43a2802d0996 0xabc3a48135123a 0x2114423402d84be) (w 0x1e4118875080f3 0x1c6401686fb08e6 0x11c3a787490046 0xc5c18f87b88047)))) (q (q (q (w 0x11ac23986fc805b 0x20600b875480f3 0x24e43e6839506b1 0x24e16987848123) (w 0x160a04cc5a71375 0x2bc30440cd895e 0x3fe0a689070d6a 0x9ca087c2e10d0d)) (q (w 0x4ec0aa41238132 0x4d62e786e2825f 0x16320a9c3271161 0x438c415596fe) (w 0x5ce48c86fc8003 0x64623e888b12e1 0xa3a0c9c533104d 0x27da0d5c2930b3a))) (q (q (w 0x1bd443b41ad8ae2 0x2e4453e41af90f6 0x257a0dfc53300d6 0x77623585331132) (w 0x6aa0f1c7e71375 0xb8c37f41e787c6 0xf4437841f18e72 0x1a4438f8ae08417)) (q (w 0x1dfc21042138072 0xb944168610842f 0x1f1c4a88680843b 0x1032113c255159a) (w 0x8c62d98b690dae 0x1ac13984010c29 0x8f61a98b6a846f 0x8da11fc4850785)))))) (q (q (q (q (q (w 0x1c6211bc5331152 0x2d04207425985ea 0x59c179828084cb 0xa8617f8a0284db) (w 0x126c1ea84cd0d5d 0xec44aa845f1266 0x39c08281c11702 0xbd43c38718855b)) (q (w 0xa438c42af85a2 0xb0e4a386848053 0xf02164c5b314bd 0x1c6217ac5d7093a) (w 0x35438c42fd8f82 0xe1c25b837a81ab 0x98e13187188647 0x1622193c5b31199))) (q (q (w 0x1db21a3c5570582 0x73c49243598176 0xb6c53b833d1376 0xb6e17c8718839f) (w 0x1c620b2c1650e31 0xa0438c415b82b6 0xa1614287188503 0x1c62144c2890e31)) (q (w 0xbcc38c42838506 0xa1e143871885e7 0x1c6213fc27f0e31 0x32c38c40d181a2) (w 0x33e06787188197 0x1c6206bc0d70e31 0x174c38c42f98baa 0xad615a871886bb)))) (q (q (q (w 0x1c620afc15f0e31 0x97c38c42b18562 0x986130871884bf 0x1c62178c2f10e31) (w 0x59c38c416182c2 0x5a60b4871882cf 0x5aa15bc26b056d 0x206438c416b84d6)) (q (w 0xdee463871886db 0x1c621c2c7790e31 0x20dc38c43879176 0xe8e4348718872b) (w 0x1c621d4c8d10e31 0x197438c43b19182 0x53e0a787188767 0x1c62070c0e10e31))) (q (q (w 0x26a438c43bd92d6 0xf0e4c187188783 0x1c621e5c8a30e31 0x278438c43cf928a) (w 0xf7e4ea871887b7 0x1c621f2ca310e31 0x2ca438c43e79232 0xfce135867687df)) (q (w 0x1c62202c8ad0e31 0x1c5438c440b8c86 0x103e5918718881b 0x3620f6c1ed0e31) (w 0x2edc38c40d984d6 0x6560ca87188823 0x1c62135c26b12b9 0x29438c44279636))))) (q (q (q (q (w 0x23e0478718814b 0x1c6203dc07b0e31 0xc38c443596c2 0xdf61be87188007) (w 0x1c62216c42d0e31 0x91438c442b8856 0x5ce0b98718848b 0x1c62054c0a90e31)) (q (w 0x77438c41af835e 0x10fe4a1871883bb 0x298a136c26d0e31 0xb21abc3570f9e) (w 0x2c42016c4ab0946 0x2444081444d92c6 0x31c00c827688af 0xa545a18ad68033))) (q (q (w 0xe6427f445b84aa 0x116a1ccc5410b36 0x52c0a387eb062a 0xaec1608aee828f) (w 0x2b3c4d1858715d2 0x175c1c787a50cc2 0x12ac360414b8bf2 0x29f218ac38f0946)) (q (w 0x18c43dc445b85a2 0x2e3c4958203075e 0xd540c943af8a66 0x14cc56486df0f72) (w 0x98417882868327 0xfc42e8826485e3 0xb5408742658876 0x12bc23f80aa821f)))) (q (q (q (w 0xd5645087528157 0xa4614885ab1281 0x18ca0e9c1d306c5 0x18a21a2c629068a) (w 0xd8e2f68603096e 0x2fc324878f0d5d 0x11f6001800088f7 0xa1223fc60d0811)) (q (w 0x2de2241c5b10b82 0x179c14844958bae 0xafc289429182ee 0x2f22148c29105fe) (w 0x94c14242bf82ea 0x7fc10187ea895f 0x98453f44bb8bba 0x13465958272899b))) (q (q (w 0x2dba26bc0350e75 0x16f444a44e7809a 0x144e5c284fe89eb 0xa8a29ac637134d) (w 0x53a2aec0a50c3a 0xc5445f414f96fe 0x15a631a89f8862b 0x59616d8165050d)) (q (w 0x26922b6c167050d 0xeb447a456f8912 0x184c2fd84c709f6 0x8f455d44fb88e6) (w 0x279a11ec2df0186 0xd6c313457785fe 0x12ac1c0435b8186 0x16a4288457d8946))))))) (q (q (q (q (q (q (w 0x23c451a8403020a 0x1abc48480c10e3e 0x2562060c5d90702 0x3ac15e828f02f6) (w 0x124424d81f281d7 0x7ce40b828682f7 0xce43db810f0af9 0x1f6c33081f91322)) (q (w 0xd5a087c3110bf2 0x76427940c7818e 0xd5e2eb8ba683f3 0x2df2201c5e30885) (w 0xb7c11b4005800a 0x102e205870a846f 0x3b2221c46b0e4d 0x5f43ee40ed839e))) (q (q (w 0x6ee0dd870a82fb 0x53a248c25904fd 0x172c14144f3814a 0x44c16745118b6a) (w 0x5860b0870a8227 0xe9a105c83b0415 0x171c14145838a62 0x123420b458d8b66)) (q (w 0x125c3aa441788ba 0x16462538420891b 0x101631c840d0809 0xf144e283b90b31) (w 0x149431b861f0aca 0x29042e189b6881b 0x78a2cec3890972 0x91c0f741e3829a)))) (q (q (q (w 0x16be1db828c8b3f 0xce41ac81f50d8d 0x41c080833d0066 0x265a019c0bb05ba) (w 0x28aa1acc53b0abe 0x1ee229dc0dd02de 0xf241e6830308be 0x8ac11184c70672)) (q (w 0x16e63f68000879b 0x5ca2dfc33715b9 0x178c5a141738786 0xa762e0829c8b9f) (w 0x146a28bc5ed0a2d 0xbe421f451b8c6a 0xc8e2f68322887f 0x14d2136c35d04d9))) (q (q (w 0x97c1be45358656 0x1e1fc800686fb 0x8c22e9c6350c49 0xb7c09142318b62) (w 0xc3e2fc830e8247 0xf22d8c4e50b71 0x3fc09a403d89ba 0xe54163858c81ff)) (q (w 0x1c2a163c5c70b66 0x90c38542418482 0x5760ae870a8487 0x1c2a0adc15b0e15) (w 0x92438542398472 0x92e125870a8493 0x1c2a295c52b0e15 0x14a438545278a4e))))) (q (q (q (q (w 0xace159870a8a53 0x1c2a15ac2b50e15 0x18c385423b8476 0x186030870a80c7) (w 0x1c2a0afc15f0e15 0x6cc38542b18562 0x6160c2870a8367 0x1c2a0c3c1870e15)) (q (w 0x63c38541898312 0x6360c6870a831f 0x1c2a0b1c1630e15 0x62c38541b18362) (w 0x6de0db870a8317 0x1c2a0dac1b50e15 0x6740cb41b98372 0x6660ce8198832f))) (q (q (w 0x5aa0b6c19d02d9 0x67415c416b833a 0x6760ce82b68573 0x247a15bc0a50765) (w 0x58428045b988c2 0x92c0dc45d586ba 0x14860c685208373 0x9da04cc0991449)) (q (w 0x216a045c08b0fc2 0x1854308845d0b4e 0x22c0a285030a62 0x83c0cb408b8ba2) (w 0x177e29585d48b4f 0x2aea290c5f30a41 0x30c1ad84eb08fe 0x16ac30684ee86b7)))) (q (q (q (w 0x2d9223fc27504ee 0xfc42f684b301f6 0x16b40d440fb8876 0x28a0d4c27110d6) (w 0xcde26383ad066e 0x2fc081800f04e9 0x6c45e680088207 0xacc0dc40218042)) (q (w 0x6e617c82868363 0x2ec16e890d0065 0x148c0cb85288067 0x27d42b285c30a3a) (w 0x16cc06881648177 0x2e4c32841658b8e 0xad41a440b5816a 0x90c11d81ca832f))) (q (q (w 0x63415988b88477 0xc2c2f1829284eb 0xde4026869a8527 0x13629088db0566) (w 0x10604d8041012d 0x25e31784150c59 0xe9c0f2802502d5 0x35424840258a06)) (q (w 0x1e7c2848a6082d7 0xd5216ec5a901de 0x18e43a84379802e 0x10544508724882b) (w 0x540ab44158e8e 0xb5c12b8ad904e6 0x6da00ac66f0cfa 0x14cc07f425782c6)))))) (q (q (q (q (q (w 0x153c18a8a1281ff 0x3e415143158bf2 0x270c3b444918316 0xb7c09a44eb8eca) (w 0x2b608680ac826b 0x212a086c14508b5 0x116e29384e102c6 0x3620a7c329029d)) (q (w 0xb8c49140d993d2 0x14261b0886c8a07 0x147618e8a4d1229 0x2f34153820f0331) (w 0xf92107c26701ee 0x8e40e543e582c2 0x27040ff87f48bcf 0xb5c5634609843e))) (q (q (w 0x9c64c382708c1b 0x6da2d1c5a30c21 0x13ba309c2a50412 0x191a0a8c53d02a2) (w 0x15843698b810072 0xa3c1da820304ba 0x15fc211829b052a 0xdf21dac1770bb2)) (q (w 0xdf61798547030a 0xc92277c9ed0ded 0xacc248456182b6 0x93c2cc44918652) (w 0x56c140424f8ad6 0x2f2c11885c705e6 0x17b42b584b9068a 0x9fa2ccc2b50796)))) (q (q (q (w 0x65e15a81970ac2 0x62629481891439 0x166a2b0c177103d 0x150e29585430486) (w 0x17b425983bb1451 0x2ee40f082068c3f 0x7c03242078aca 0x6be09e81ae803f)) (q (w 0x72c2a382410691 0x18b431786050ae6 0x4f41224625856a 0x79e07381e6848b) (w 0x13640a182c70689 0x187c1dd83bf0786 0x17b41f8843b16ca 0xefc30f41438966))) (q (q (w 0xfc421d8b650c5e 0xe745df42c78966 0xe221a2c3c30826 0x121a066c1ad019a) (w 0x10dc382439d8276 0x3743c98a80886f 0x158414783670a9a 0x121e25981770522)) (q (w 0x19226cc13b11f5 0xf5c1c44065830e 0x14a4125825110ea 0x2a020c3c565058a) (w 0x17ac05d85230096 0x27d42e185650f26 0x15142cb40bb8966 0x2ec1b9838907ba))))) (q (q (q (q (w 0x139e2738a808177 0x1c9c43c8a190dc9 0x15860ad836c8a47 0xce2313c15f0509) (w 0x3e421646438f7e 0xcf2323c2b10316 0x1d3c16f846b079a 0x192e0178744879b)) (q (w 0x1d2439a83cd0e89 0x8c41688560879b 0x130c245833713be 0x1586158825f08d6) (w 0x196e5628a9f0701 0x1d2439a85610e89 0x190439283cd0882 0x74457e43cd8c96))) (q (q (w 0x15864b287b883a3 0xf3639a80350799 0x171450789bd085d 0x10be2f6862d0c5e) (w 0x7042bf817b0e99 0xab20bdc46b0986 0x5ec1e6464b8afe 0xf36222844682f7)) (q (w 0x1a2c3418b590029 0x73c2df81f5046a 0x176416f8a391002 0x74e0e9833c888b) (w 0x5ee39a817b0e89 0x1d22223c0350e55 0x70c190417b82f6 0x15441b5850c8387)))) (q (q (q (w 0x75c47985ab040a 0x48c139827708ea 0x30c04988211576 0x12fc3a782370032) (w 0x1cd43a685d905be 0xac41f383e483af 0x207404442058c8e 0x8ac181893300d6)) (q (w 0xce419e880d0e96 0x6c37d874f040a 0x1ac3bb872480d7 0x5c3a3873503ae) (w 0x2d2c13f406b8e9a 0x23bc1f3880d0e96 0x1c9432382b10816 0x1d3416880170e8e))) (q (q (w 0x75c39a806b006a 0xd6c2f4406b8e8a 0x30c55d80190246 0x1e1c39285d3039a) (w 0xb7c0bd806b0afe 0x7ba00cc0170e8e 0x180c1c4854500ee 0x15a4476862d02b6)) (q (w 0x75e2f684b30c6a 0xe641c483d7144d 0x7be31a852b02c2 0x75e17f82db03ad) (w 0x9fc14480cb0011 0xce40eb86fa840b 0x23ba0ebc2430036 0x56c0eb82d1040a)))))))) (q (q (q (q (q (q (q (w 0x1c942e986470562 0xd400c806b02f6 0x9fa00cc0170e8e 0x643a2406b82e6) (w 0x9044e540198e6a 0x5ee212874882e7 0x6ec1f382410225 0xe1c0c2852d04fe)) (q (w 0x22e420580f702be 0x97c1be8385029e 0x44e24882b30bda 0xc8c00c872502f6) (w 0xfcc48b41d78882 0x7740604205884a 0x4040e0845f015e 0x1d3c23580e71292))) (q (q (w 0x1d3410282b50e92 0x1c92060c01903ae 0x8c39241c1922e 0x64060857f055a) (w 0xacc09740c18e92 0x816120832483af 0x4ec12c817306a1 0x44a0b9c2b50c72)) (q (w 0x9042f341138a2e 0xa84316834d0c0a 0x4bc06286fa8457 0x4ec115412f8566) (w 0x9543c3806705a2 0x19e31c812f0e4a 0x5cc08988330381 0x17b43a685d900ce)))) (q (q (q (w 0x30425980190c72 0x66c00f81b480cf 0x6bc1a4819701b6 0x19fc0b982f302b6) (w 0x641258639056a 0x1bec4ff84d8803f 0x176439280c504aa 0x71400f874d008e)) (q (w 0x19c2bf824b1796 0x6406086390966 0x663a2802f0e8a 0x1a0200fc3c912c1) (w 0x39451a8a8d0442 0x39402f40679266 0x41c13b8101001e 0x5fc01b8270801f))) (q (q (w 0x28d4044810502ae 0x3c05980bf0ca2 0x1a1432c86710cf2 0x7d42ec8303162e) (w 0x20040e787d7001f 0x1922044c2df1472 0x256c09140c185de 0x55c04c40db8c1a)) (q (w 0x1acc58b895b0ce2 0x25dc06d80bf039e 0x7d400a868b046a 0xb7c0e7833d0672) (w 0x2661f489ee802b 0x137401e836f1485 0x9fc05789088227 0xeb44ef82d102b6))))) (q (q (q (q (w 0x130c263848b066e 0xac412f846b08d2 0x6e171801a8247 0x1a9c089412f8e02) (w 0x2bc5ce41138cf6 0x7ca0abc1dd0a66 0x13fc27e83530b96 0x5fe298817386ba)) (q (w 0x66e41883530a25 0x6d2051c46f0145 0x24ba0eec29f0412 0x7ce155801f08be) (w 0x8262ec85dd0e5d 0x5f20bfc2d102fd 0x3020bec03b003e 0x30600f86af146a))) (q (q (w 0x4ec1a782391715 0xf345788a968443 0x159c28c89168457 0x11bc485423784aa) (w 0x64293823c8487 0x41c0338100847b 0x24c3a580c70cbe 0x19e39a823d0186)) (q (w 0x170c1038a411785 0xb1431a84b313ea 0x6345ba82a28127 0x6439283290566) (w 0x1672033c83900ce 0x31e2b2863706c6 0x13042fb848b136d 0xf1c298846b0c1e)))) (q (q (q (w 0x14a43a482510b2a 0x81e12586370aca 0x8f613a85c7111d 0x1cea091c1230e69) (w 0x6c383412f825e 0xa2409781230e82 0x191c51f80090f96 0x97c158818d179a)) (q (w 0x190403380190e4a 0x14c41a987808247 0x5841ae84fd0a02 0x184c1b6412f89c2) (w 0x147c00485b502be 0xac40c68bcd0c8e 0x1594294872504be 0x19c00c85eb0246))) (q (q (w 0x4be293812e8247 0x2af417586710d25 0x18545ce85fd157e 0x1fc4299884f09d2) (w 0x44097873d12be 0x6423580350e82 0x48c26b812300ce 0x944325812284a3)) (q (w 0x48e017812309ae 0x9fa128c25f04e9 0x1404522839f143e 0x149c0b0835d09fa) (w 0x1d3a138c2b509c2 0xad4138874b02ae 0x55e00c80670246 0x15942948875018d)))))) (q (q (q (q (q (w 0x1d22063c24b0c6e 0x64091820702ae 0x1cd400d86fa8247 0x28fc00487cb0512) (w 0xac40c68bcd0c8e 0x64033872504be 0x55c01a873482af 0x2bc0e04157805e)) (q (w 0xc9412082f3032e 0x18e401784b30c4a 0x19c091815704a2 0x663a280190bd6) (w 0x2e0408280b30b09 0x245c50180e70076 0x6d2033c2550bba 0x29b435b4123852e))) (q (q (w 0xcbc4eb87a882af 0x2ce419c41c1838a 0x15e414e42078676 0x70415187c312de) (w 0x94611788008383 0x3741b38a5d0c59 0x2a8c532829105fe 0x1a440f942718bda)) (q (w 0x7020f9c01908d2 0x2dc5c941c18b8e 0x641288734816f 0xa264488aa884e7) (w 0x7609e890f0039 0x2dfc52982898512 0x1814590862f01ba 0x145c259888f0652)))) (q (q (q (w 0x64139817b0c72 0x218439a42738e4a 0x9c431c81770bb2 0x17640bd84b304e6) (w 0x1dc2139c74f0032 0xa5e139801904a2 0x294c407801d0ddd 0x18bc30280dd16fe)) (q (w 0x223c26783291642 0x12cc14b873f0c72 0x76139801902f6 0x10dc09d80e707f5) (w 0x674506873f0c72 0x30c00e82090e5e 0xbc0bd801904e6 0x5ee5448974803b))) (q (q (w 0x1a52139caff0d8d 0x291c1ff868109be 0x9ce2ee87c704e6 0x1a0435880990c91) (w 0x177413982d70c16 0x87c18c81fc8133 0x9542ee81710976 0x19242db868083fb)) (q (w 0x100445540b7816e 0x2dc04c8a3b029a 0x101c2ee82bf03fa 0x1d2204cc255159a) (w 0x2c5c10340b783e6 0x16c32486510eda 0x40408380df01ca 0x2de05b874e81bf))))) (q (q (q (q (w 0xa220f9c2510031 0x3745bf80f9042a 0xca43028b210c5e 0x1cd431c888f099e) (w 0x6405b84b30e4a 0x74283809903e6 0x76017874f0032 0x1aec47e8a8907a5)) (q (w 0x258c0e881d503b2 0x266491822f01fa 0x26205bc9310031 0x24fa04ccb8d0716) (w 0xb8407e41d1845e 0x756117892301fb 0x2bc4b785b3081d 0x66449381010422))) (q (q (w 0xe1419488b901ba 0x75439d861d084e 0xa6a0ecc72b04be 0x39c32984231296) (w 0x7ce34880391266 0x34606888e1050d 0x1d9c0ec841b03e5 0x76605b8019003a)) (q (w 0x4dc54482190c79 0x258c50b86eb0d5e 0x3742a38101101e 0x1cec30e838502a6) (w 0x2b244c8825f03aa 0xc3b285330032 0x7640a9c0b7003a 0xc4c18c868083fb)))) (q (q (q (w 0x14e40bd42078356 0x1b5410381bd0452 0x5ee348896301ce 0x17740ec85070c2e) (w 0x2dc00c81fd0e56 0x9641f38120837b 0x1c0422a813700da 0x203c49381c90dd6)) (q (w 0x22e410780dd0332 0x18742138385029e 0x1caa036c5ed04be 0x26439d806d03e6) (w 0x1152036c41b0ece 0x1b204cc26104c6 0x2dc00e81bd02a6 0x17740bd41218032))) (q (q (w 0x1b428381210e56 0x7430b80b7037a 0xb8458b406d8032 0xb6c2b640b78676) (w 0x75439a412186ba 0x101439241538032 0x5ee00e806d02a6 0x1f1204bc325012d)) (q (w 0x25c17987250c3a 0x17b40ea87350c72 0x1b40bd84b30032 0xec4522417b803a) (w 0x106c0f9874c8333 0x5ea0dec01902f6 0x181a0e4c01903a2 0x72439a41d184c2))))))) (q (q (q (q (q (q (w 0x6ac17f82448393 0x39c40783e30dce 0x72431c8097039a 0x5ec2ee84b30bda) (w 0x7403681bd0032 0x22444198106803b 0x1b40a9813b027a 0x763a7801d0032)) (q (w 0x1d72036c0b70679 0x7401740979262 0x2de02b8648803b 0x192432984510d5d) (w 0x41408080570166 0x24bc2dc801f15b6 0x90c56d801f0b72 0x7600e874482a7))) (q (q (w 0x5ee5808a970c1d 0x142c0deca830b0d 0x299c0d38183094e 0x19e4324815914da) (w 0xc345c083af0ce2 0x2c2c074834100da 0xb54170822f0676 0xcf2036c5db1246)) (q (w 0x6207ec01901fa 0x10220c1c74903ee 0xa520e4c6db15ee 0x6204fc25d013e) (w 0x258c36541d588c6 0xe2c2bf86110a7e 0x7ce1d0859e83b3 0x15143968723064e)))) (q (q (q (w 0x83e023873483fb 0x7ec0d3814503fa 0x76416882bb0386 0x180c1c485f70c2e) (w 0x12cc47685690c5a 0x1d1c17f86350bda 0x75400b801d0afe 0x1cd20e1c0190306)) (q (w 0xf74297859b048e 0x640e184e50a8a 0x15a431686030712 0x12cc476862f0aca) (w 0x1d1c17f86350bda 0x60c0ea8017003a 0x1b3c10986ca8387 0xe2c2bf86110a7e))) (q (q (w 0x9c40b3828083ab 0xa2c39f873d0572 0x1ec0b381f283b3 0xd240ce85450a5e) (w 0xb440ec82470b36 0x642ee828b03aa 0x17dc2e385c30b66 0x15141ee862f0aca)) (q (w 0x15a431686030712 0x1d1c25985ed11da 0x1ee00e8635002e 0x1cfc1ce8a85122d) (w 0x15942a680190d1e 0x18b430183890c5e 0x5c3a384b30bda 0x1ec00e85690c6a))))) (q (q (q (q (w 0x60c0e1830900f7 0x12cc476416785fe 0x1d1c0e1c6350bda 0x60c00b8167039a) (w 0x169a0b3c01d05fe 0xe22027caa1009e 0x18d42b4862d0c06 0x1bda0eac4b30bda)) (q (w 0x31439a839d008e 0x12cc31a81d50afe 0x2dfc27340c5803a 0x15a40b280070012) (w 0x171431785650386 0x18d4259862d0b8e 0x16a428741658bda 0x25b405e81c91726))) (q (q (w 0x59437c8477135a 0x734391873f0bb2 0x1594062854d0386 0x1d1c25986350c5e) (w 0x3f400c801d002e 0x91429140bd8306 0x31405e867f073a 0x18d40ea81c30032)) (q (w 0x5c07e87470966 0x1cd205ec01d0306 0xca439240c581fa 0x1ea05ec0bd018a) (w 0x5c3a381c3039a 0x7340f34165803a 0x177400c873f064a 0x271419580ba8387)))) (q (q (q (w 0x159416280c5064a 0x177424381650386 0x3f43a380bd0516 0x6400b81830c6a) (w 0x2b8a05ec167003a 0x6410d82250d66 0x115c34040c5817a 0x159416280ba81fb)) (q (w 0x1c9205dc1c50c6a 0x15fc0628165841e 0x1ea0b3c183003a 0x2f2c24381cd05fe) (w 0x12cc31a87350e9a 0x5c00e80c50e8e 0x59c2ee80190306 0xca405d8bca8033))) (q (q (w 0x18d425985650c5e 0x1d1c05e82190e6a 0x60c00b801d018a 0x2dc08240198032) (w 0x760598a2d162e 0x28b203dcaf71459 0x2de083810100b6 0x69c004816f07ed)) (q (w 0x3240ac8169013a 0xcf41688af7050e 0x2bc272825f06ba 0x256c2d18964813b) (w 0xdfc05140bb8f72 0x2dc04e83350176 0x176432686650cda 0xc0c20d800109ca)))))) (q (q (q (q (q (w 0x28d204ec30d0b72 0x28e083810100b6 0x284096849b00fd 0x1fe0648a350262) (w 0x1fc03e853b1701 0x2bc143814502f2 0x106c000835d0146 0x1a04331866904be)) (q (w 0x7656d801c80fb 0x113c17f809d016e 0xc0416f822680ff 0x643a2409d860e) (w 0x2860a681a88033 0x281450c807b101d 0xb7c0cf407b845a 0x10cc06e85768147))) (q (q (w 0x641f885ed085e 0x2ee01a8724816f 0x16e432d40bd8e6a 0x2243a640c58d66) (w 0xf0c1ca40898516 0xbe4158864713be 0x1d3c00c808904be 0x312044c0bd0c82)) (q (w 0x122c262878f0792 0x354214808e818b 0x1c1c17c82b1087e 0x3143b888f5088a) (w 0x131426183d108ba 0x17b4044848b0f1e 0x22605e801907e2 0x1d22062c3c3011d)))) (q (q (q (w 0x13ea044c7350112 0x12c21c40c985c6 0xac4313404b9596 0x50a096cb7f04be) (w 0xa40a741318c72 0x1bb20a1c25f06fa 0x14540698857037e 0x27b43eb86fb090a)) (q (w 0x37421d873505be 0x3c405e8b7f0e9e 0xfc430f8b650772 0x17b404480190876) (w 0xbe409680bc82b3 0x10ec1dd81590786 0x641f8808901e2 0x16e4121817c82b3))) (q (q (w 0x39c48b81030166 0x1d243a6872504aa 0x5a6285822a82cf 0x59e10481670e9d) (w 0x37405b84d509dd 0x59c078843b0c72 0xa9a05bc1590032 0x9ea0b3c5ed0382)) (q (w 0x2884373874b02c6 0x90c22c80c100a6 0x2cc2dc801f020a 0x1d3423681010df6) (w 0x641fe874f0e92 0x59c5bf800b01ba 0x2dc0ac83290566 0x12440b380f701f6))))) (q (q (q (q (w 0x6405b83290566 0xc944b740b782b2 0xad42f681428183 0x94c058817c8287) (w 0x5840b582850df6 0x2bc22c8a210e96 0x7c2dc82431702 0xbe41fe80e7122e)) (q (w 0x1d343928163856a 0x50c104874f0e92 0x2dc17c82b50262 0x1cea05bc01902b2) (w 0x141c0334131888e 0x220acc725016e 0x10e4582837704ce 0x59e0c685ed16fe))) (q (q (w 0x17dc22d880d1375 0x28e417f810b02ce 0x56400c80b707e2 0x574091410b8e6a) (w 0x15cc06e84f70482 0x2f6c1518ac10b96 0xca4159827502ce 0x2dc0c683f10216)) (q (w 0x6fa085c01902b2 0xb7c3a586fb01a6 0x116c0c6891b0e9e 0x3c45bf823d0e6a) (w 0x2dc0ac810b0876 0x1332069c5ed0032 0xa0c288818f06ee 0x35424083df02b6)))) (q (q (q (w 0xbe41f8816b04b2 0x15c4060410b856a 0x354085815b0b1a 0x2dc00c816b04b2) (w 0x1322060c0d3056a 0x2c43dc8a8d0632 0x2e044e487e312da 0x11c408085b9020a)) (q (w 0x1bec073801f08e6 0x2f439287490182 0x35c09640c18e9e 0x191c5e6842d0012) (w 0x48e17c818d0562 0x10ec1dd888b0689 0x48c06082f907e2 0x2de00c80b701a6))) (q (q (w 0x280c3d98319046d 0x82439280c18e9a 0x2dc2f687af039a 0x19c39240d3817a) (w 0x6d2033c0d30a0e 0x18a4030856b0096 0x50406b85c70012 0x6540cb816b0502)) (q (w 0xad4179815b06f6 0x2f412586370f5e 0x2dc17c83f10bda 0x2f2025c01900ce) (w 0x12e05b804b018e 0x158200ac4e50029 0x176435984dd12ee 0x543a6874b001e))))))))) (q (q (q (q (q (q (q (q (w 0xce40fa81cf0b7e 0x2dc2bf82df067a 0xd22007c04b0516 0x1ebc19482b305ee) (w 0x1cd437d824b0c6e 0x2dc2f6800f08da 0x1cd2007c7490096 0x147c27a82ff1472)) (q (w 0x159429480c7031a 0x12c05b85ed001e 0x5617c80c4801f 0x3dc00480d70c4d) (w 0x97c1588647002a 0x3c33f82f9002b 0x2dc2f680190096 0x14ac002826a801f))) (q (q (w 0x1214302823b049e 0x8c42b583a50c52 0x10ec07883f10c3e 0x24a002c6350bda) (w 0x18c04a404b8a52 0x150c09f826b00de 0xcb43e583290476 0x8c426d80f1000a)) (q (w 0x2e640248635058e 0x12142f68b650776 0xfc4025861f074a 0x9c04a40058876) (w 0x7bc12781b306ca 0x8ec2c7886d027e 0x142cc86050786 0x15ac1d28629090a)))) (q (q (q (w 0x8c40248b990706 0x136c025861f172a 0x18d421d83bb16ca 0xfc42f680b7001e) (w 0x1d3c0a980058032 0x1744284400f8e92 0x12604e80a2804f 0x1439287350bba)) (q (w 0x27740d286e68097 0x71c39286fb05ee 0x67402586370f5e 0x3c00285ed08da) (w 0x1d3403f83388097 0x89400e406187fa 0xb7c19e833901be 0x18e002801d8e6a))) (q (q (w 0x2a3c09388910dd1 0x1bec17b848900ee 0x15ac1c4800708da 0x71c4cd862f0c06) (w 0x18dc3d783291632 0x3c00285ed00c6 0x1e3a4804b0032 0xc4c0d185630379)) (q (w 0x24b404f84230632 0x1a94369865306de 0x4145c086830702 0x39c48b85b9003e) (w 0x185c01c82430bba 0x1c94002841b0e9e 0xed44c08290801f 0x18dc3d780a90e9a))))) (q (q (q (q (w 0x3c3928001017a 0xfc42f686170836 0x3e00380050032 0x12e30e8435029d) (w 0x8bc121801f1589 0x1f433340638b72 0x1fc168833b0436 0x1acc03d806300c2)) (q (w 0x1d3422780c907fa 0x4843e5841b08fa 0x97c06486fb01aa 0x64002841b0002) (w 0x184025873480c3 0x106c007825f0002 0x1d2400380050032 0x1bec31c84d4800f))) (q (q (w 0x9540248a010e6a 0x222c211874c801f 0xbe41e18413179e 0x1439285dd001e) (w 0x37421d83f10776 0x17b45b2836701e2 0x1d3a007c019000e 0x17443a589010e36)) (q (w 0x222c5e789e90b66 0x22a024c43b07e2 0x1d2c17f836109ea 0x187c1df81350672) (w 0x2d9400282df0092 0x3c407b80090bda 0x3c21d83f10776 0x27a2024c019000e)))) (q (q (q (w 0x3ec0d685b3179e 0x2431c888f0652 0xfc41dd80f101ee 0x140c3a7404b8876) (w 0x2f3c0c8852f0b26 0xf0c1e786fb004e 0x1cd402482f905fa 0x3c07b80090096)) (q (w 0x1c078843b0776 0x1600c83f1000a 0x11ea003cb410221 0x41c08280b301ca) (w 0x640918088801f 0x8d2024c0050966 0x193434386890bfe 0x2bec19e8339061a))) (q (q (w 0x16e416f86b3039e 0xe241c5848b098a 0x1cd400284b9096e 0x104042401d803a) (w 0x3c09b807300a6 0x92423685b90df6 0xe243a7820b003e 0xf1c00e84b9096e)) (q (w 0x106002848b098a 0x44a025c52b138d 0x54435686af0182 0x12c3a584dd12ca) (w 0x31c3a685b90bb2 0xf1c02086370496 0xe2c245841b098a 0x7425c84b70712)))))) (q (q (q (q (q (w 0x54c3a74041800a 0x14d4167404b8082 0x170c2e5811f023a 0x1c1af8025074e) (w 0x642e88b410a82 0x12e425b83890bda 0xf447c4007800a 0x2aba012c5d90b62)) (q (w 0xe7c2a282c9064a 0x1d342b289c50b2e 0x11fc13e8025015e 0x1bec003874b029a) (w 0xf1c025863708da 0x106c26184c508ba 0x12e425b83890916 0x10400e8019000a))) (q (q (w 0x1cd402480ba800f 0x42c37d401d800e 0x58c26184730e9a 0x740a187250bba) (w 0xbe425c848b0e9e 0x760028019000e 0x17b439a80150175 0x5600c800705f2)) (q (w 0x2bc37d8259032d 0x1c94261891708e6 0x5431b824b0046 0x1c245801d0afe) (w 0x23d437d4015800a 0x122c261845d01c2 0x106c00a80011682 0x12e400c84b7000e)))) (q (q (q (w 0x142598749000a 0x1e17a8734800b 0xbfc30c8b270b11 0x156c31087b8802b) (w 0x9629384fc803b 0x1cea020c0d90825 0x12c4132404988d6 0x83412b404b895a)) (q (w 0x2f3428f83730012 0x13840c6852103d6 0x2f02030c5270bea 0x90446d40638aae) (w 0xb943404067914a 0x8440da406f85ae 0x4ec033822080ef 0x6dc02281ba80cf))) (q (q (w 0x7142ba804c808b 0x17cc0c689fd0a3e 0x92026c4e10a4e 0x220a012c4e10ba2) (w 0x18ca03dc325067e 0x424225407d910a 0x9042a4407f8942 0x1852042c1bb09fa)) (q (w 0xe22044c90704de 0x7843e5408b97a6 0x186a049c5690ad6 0x18204ac5550932) (w 0x2b02026c04d0566 0x183407e40618686 0x27e0c282a4813b 0x2e2a051c5ef03ad))))) (q (q (q (q (w 0x1e640ce82ff06ea 0x25a205bc1390516 0x55459e89e900c2 0x10ec1f88485114e) (w 0x295a030cbcd0276 0x17dc2d2862d01e6 0x24a43dc40c18c72 0x15f4537855500c6)) (q (w 0x1cca062c60d0d0e 0x1d2063c729000a 0x6dc01081eb0b96 0x14a412582b30362) (w 0x80c3ec4021831a 0x29bc3bd846107ea 0x127448987ef0722 0x1ce203ac5f90bae))) (q (q (w 0x1daa069c743000a 0x2b5206cc75d000a 0x4ec26d40df84aa 0xb4c56340e18c76) (w 0xb9404184d081cb 0x3dc1338aa68107 0x24c02740f18bea 0xf1429283d7035a)) (q (w 0x84392404f8c6a 0x19ac57140218e6a 0x3ce00c863e8127 0x1ee207dc0050ea1) (w 0x125416682430b72 0x175c03a894d003e 0x3ec3a3401f8bf2 0x1c2400286fe80eb)))) (q (q (q (w 0x7e00f807481fb 0x7a084c0190eb5 0x1543c1401f8756 0x3c1c083d5010e) (w 0x16e423788bf003a 0x244c24e87ef129a 0x7c2fc85d90ab2 0x1e5c081401d80ea)) (q (w 0x761d5801c803f 0x863a380210e99 0x1cd43a280e10df5 0x1c9405186fa80ab) (w 0x1d22043c7350ea2 0x1843a240a382ca 0xb5c37d806300ce 0x2b3c173814b05ca))) (q (q (w 0x134159880d0ff2 0x1d3439a88250e4a 0x1d242bf86170e8e 0x1d1a026c01d140e) (w 0x281c010405580aa 0x21f2010c04d0e9e 0x284c1c782cd005a 0x592016c5f90a9e)) (q (w 0xb43a4804d940e 0x8603a801d0042 0x1a1432880370209 0xc7c249801f043a) (w 0x12a42d683ed062e 0x3a42fc8a4b116e 0x15fc2768086803f 0x29ca030c01f0e92))))))) (q (q (q (q (q (q (w 0x2ecc0c0406381d2 0x152c580816880cf 0x1064166853914a2 0xb7400b87910166) (w 0x40c18c806300ce 0x9543cc8aad0076 0x176c27680e900c2 0x169452b89f080c3)) (q (w 0x37c125821d09b2 0x1cd43a884150df6 0xbfc12a828b0836 0x1e443a485db0f32) (w 0x40c18c806300ce 0x9543cc8aad0076 0x7c030874f0146 0x842ed80e909da))) (q (q (w 0x2a0c4dd401d803a 0xdc20f854b094e 0x88c326865700be 0x3440081cf0672) (w 0x1acc54c80e90682 0xb7c2ed87d7100a 0xb7c35980ec801b 0x7400680b3017e)) (q (w 0x2b7c00e400d9532 0x10c2006c00d00ea 0x222c4f4804b0082 0x1d3422e85d1114e) (w 0xb439288550e96 0x4640268a0701fe 0x2b7c3a383f10876 0x5445f401d801a)))) (q (q (q (w 0x1d340ce82d11426 0xd1c2f885f50da2 0x2bc1e380311416 0x104c26982cd0012) (w 0x174442b804b047e 0x12143a780ff0e96 0x7437d80550276 0x10ec1f88adf0e6a)) (q (w 0x175c00683fd0e8e 0x8bc58140158bf2 0xc3c0a680db0dbe 0x11d404180e504ee) (w 0xb7c2eb80c31022 0x2740d08146803b 0x11d405a40218bae 0x1a14062805b00ae))) (q (q (w 0x206a016c495020e 0x20c20385cf0042 0xb405140218186 0x74041860d0042) (w 0x12f400a87450186 0x3a00ac5f9001a 0x118424e83d500ba 0x1fbc1fa891308de)) (q (w 0x3400a874902a6 0x12944ed841c801f 0x3e00f800e802b 0xe4c34f401d80ea) (w 0x22ac0378089017e 0x5343048533174a 0xe5c050401f9202 0x59416f81e311fe))))) (q (q (q (q (w 0x5c2ed80e90b76 0x22a010c00d003a 0x121428d838900e6 0x1bec1f081390156) (w 0xb7c43380330dce 0x13c3a68b4502ca 0x1d443a780210e96 0x5c084841b001a)) (q (w 0x5ea010c00f003a 0x16941c580730b06 0x124c21083891682 0xf64176848b096a) (w 0x121405b8725099e 0x1cd437d86e70c72 0x9442768341101e 0x1d4400f874b01d2))) (q (q (w 0x12f400b81090042 0x742ed800f001a 0x3e00c8278801b 0x7400683ab0e91) (w 0xa9c0c28330801b 0x99c1fc8bcd015a 0x340e8401d8bea 0x6242ef8b410396)) (q (w 0x17c427080a904d2 0x2200fc00d06ba 0x287c0428195117a 0x9422d85d5073e) (w 0xd742f884e10a4e 0x8600682b502c2 0x12142b7807b0199 0x10d40678008804b)))) (q (q (q (w 0x97c158864707ca 0x35c013402d801a 0x6ec09e8064804f 0x136c0f681b7008a) (w 0x7c295824b0c76 0x7e00682b502c2 0x4f406a82590049 0x960068639035e)) (q (w 0xc61f5846700fd 0x1d4019c78d0e91 0x98c0678284806f 0x10615a816a8077) (w 0x102022c38d0375 0xeac01b4041801a 0xa5405784ae806f 0x6dc029816f14d6))) (q (q (w 0xd74295824b0376 0xad407785dd02c2 0xdc3a4404b801a 0x2c42d0834a806f) (w 0x11c43c880b9020a 0xce2026c00d01de 0xbf4027c30b11de 0x156006874700ea)) (q (w 0x1543a3801f0e69 0x9a00fc28b0e9e 0x7c01b4027801a 0xa2c02580bc803f) (w 0xc2401f404b8e9e 0x7e025801e807f 0x1cd401083150e99 0x1d1c03a82fd009e)))))) (q (q (q (q (q (w 0x342bf84bd07fa 0xfe1fe803e8043 0x1da025c8a10041 0x151c5d6862b0472) (w 0x14c13f842b0906 0x1043c88105015e 0x1d4439a8639056a 0x12c027c00d01de)) (q (w 0xdc00f8021006a 0xea00fc00d02c2 0xbf43a34021801a 0xde00686fb0e92) (w 0x266453385911639 0x3bc353864907da 0x1d45e2874c8077 0x104411980088097))) (q (q (w 0x222c0138bcf1706 0x17c43c687490876 0x1d1c006804b07e2 0x1fe2025c075003e) (w 0x12a02ac53708f2 0x5dc282405d9142 0x1cd420686370e9a 0x3bc20d874f0ea2)) (q (w 0x1740258035003e 0xe45c081e880bf 0x3407784970202 0x12c026801f00c3) (w 0x15ea031c05f07fa 0xa3c0958065801a 0x5dc07a89eb1332 0x94346406781de)))) (q (q (q (w 0x1d2439a87510df6 0x3bc1fe80670e9a 0x2c4c23c869c804b 0xda41a089031506) (w 0x266414a855304b6 0x17740bb85e50536 0x304308406f81de 0x73429c82e9064a)) (q (w 0x1cd43a882070bd6 0x240c01d874d0e92 0x1bc07785dd0072 0x12c01a8063004a) (w 0x7e00f805f00ba 0x960068639035d 0x1d1a025c01f0e49 0xb41f280af1532))) (q (q (w 0xda016c00d0562 0x23408c8075000e 0x21ca003c04b001a 0x15fc051807511de) (w 0x9c279873480bb 0xc543b04027801a 0x1d3c0018503004e 0x172013c00d07fa)) (q (w 0x8c37d87350192 0x244c03a405d8afe 0x9a02fc6fb08e6 0x1d1c03a87490876) (w 0xb402e86fb00be 0x1e00f804b000e 0x2e040ab40278756 0x804074848b1532))))) (q (q (q (q (w 0x1d2443887510c6a 0x97c090811907fa 0x342ed8b0b01aa 0x174036874e80bb) (w 0x7c025802d004e 0x1cea00fc00d000e 0x7c39a40278756 0x7e006804b011a)) (q (w 0x86c54c86b30585 0x2c2c37d805d90de 0x1cd202fc02d089e 0x1aaa031c57f0046) (w 0x1542fc88b70062 0xeac37d83fd0063 0x17c031874f002a 0x156003804b003e))) (q (q (w 0x14200ac0150061 0x1d243a8861d004a 0x17c1d580550e6a 0x1c025802d003e) (w 0x5fc3fc4007801a 0x31a00fc00d0336 0x188c3ad402d85ea 0x1cca018c0170032)) (q (w 0x6401887270532 0x643c6875a8063 0xd4016404b800e 0x1aa016c0070062) (w 0x3403c847304b2 0xec405786bc8063 0xd740b082b504fe 0x192c0254051801a)))) (q (q (q (w 0x64265873280ab 0x15600380550e4e 0x4ba02dc05b020d 0x160408a86490db6) (w 0x198407586af0e7e 0xc6c496848f1426 0x17e429c8537012a 0x1d04008879d0ff2)) (q (w 0x6425e87430092 0x1c22024c00d000e 0x1e340088051055e 0xb402a804b0092) (w 0x7dc003801914f2 0x5ca008c7250096 0x9fa016c00d1012 0x96415a80498332))) (q (q (w 0x14ac0b0800706ba 0xd74024404b801a 0xa02024c00d000e 0x341424051801a) (w 0x17e006828280ab 0xa1a031c00d0c39 0x3413f406b801a 0x1ce00680d480df)) (q (w 0x35a03bc00d019d 0x3417c407b801a 0x20e006835c80ff 0x982042c00d04bd) (w 0x342a34087801a 0x22e00683848113 0xe8a04ac00d0729 0x341d4409d801a)))))))) (q (q (q (q (q (q (q (w 0x2ae006858e8143 0xef2056c00d0765 0x3400040b3801a 0x2d600683c08003) (w 0xa205bc00d0795 0x341ed4029801a 0x2fe00683e6817b 0x103a060c00d07dd)) (q (w 0x344ac40c3801a 0x32600682fc818b 0x652066c00d12cd 0x3421340cf801a) (w 0x29600680a481ab 0xa047c00d011d 0x340544003801a 0x236006808c8153))) (q (q (w 0x9b2065c00d0195 0x3412c40d7801a 0x37e00682f081b7 0x582070c00d0ab9) (w 0x3415a40e5801a 0x3b600682b681d7 0xac207ac00d02bd 0x340ad40ff801a)) (q (w 0x41e006840a8207 0x13ca085c00d07c9 0x340dc4111801a 0x45600686468227) (w 0x34208ec00d06f9 0x3403640d1801a 0x36006809880db 0x198416a82e10b5d)))) (q (q (q (w 0x1d2204cc0a7116a 0x1fa403540a78022 0x170427e8a450a62 0x1ae00380830b7a) (w 0x1cdc075824b0089 0x11629580e5000e 0x92c02482cb0b29 0x153439a863b01d6)) (q (w 0xc7429580e50cc2 0x12fc168802c823f 0xd408f402d88ca 0x2e8407e40a7814e) (w 0x34c075804b0092 0x106c01a8045014e 0x2a2a022c52b01ca 0x24b40ba81710956))) (q (q (w 0x19143be83e3126e 0x2f14024c0e7063a 0x29e5e280448097 0x12408fc0070e89) (w 0x1c00c8a79014e 0x1d1a022c0fb008a 0x1c00c863f06f2 0x156a022c74f008a)) (q (w 0xc4408b87ad0d66 0xb430b8a790bf2 0x39400f84750bf2 0x1c39387310a56) (w 0x37c0e5402d808a 0x13840548189148a 0x1bdc035802d0e5e 0x14ac2fc801f08ee))))) (q (q (q (q (w 0x1c393808301ca 0x24a00fc0450e62 0x17e418881170d66 0x1c0228727003e) (w 0x44022872b02ca 0x7e06d805e8023 0x11400880190e65 0x463a68a15000e)) (q (w 0x178c28e88510c89 0x4427085270be2 0x5d453a8a708023 0x24b425583e30b5a) (w 0x1df407389150c8a 0x1d142fc85e3063a 0x462728011000e 0x44017800706a9))) (q (q (w 0xb600c87628023 0x4ec110820506a1 0x1d2022c63901b6 0x1c079841b0022) (w 0x17e40ef40118022 0x4439240498a9e 0x40406e86428023 0x2bc08382d1010a)) (q (w 0x17d400880ff0216 0x2d8c584406b8022 0x22049c5f90f3a 0x42c04280bd0196) (w 0x3ca053c01101fe 0x41c168800710e6 0x1cda035c06b0022 0x45408e80a70056)))) (q (q (q (w 0x41c16880070bea 0x382015c06b0022 0x8e40c281b517b2 0x39400387370112) (w 0x4407f810b020e 0xac017406b80d6 0x13e419d402b80d6 0x113c23189630d66)) (q (w 0x3a017c11f0056 0x2124050400f800e 0x37407c800900d7 0x35c07885f5015a) (w 0x1cdc3a980a500c6 0xbc0088085000e 0x28601180108113 0x284052c4cb0e75))) (q (q (w 0x24c439d40a1805e 0x24a053c02f0056 0x44405e802905a2 0x28404b80a700c6) (w 0x4401580850106 0xbc10740838112 0x12439f40938022 0xbc01580110006)) (q (w 0x44406e806a8057 0x24c015806301da 0x4404287470bea 0x8a015c0890106) (w 0x1cdc24680630fa2 0x4400180070eb2 0x1260158017005e 0x195425487d1008d)))))) (q (q (q (q (q (w 0x106c00880630006 0x106c024839b000e 0xe01780070056 0x2405e892701f9) (w 0x3c407680dd01f2 0x34c2fa806301ae 0xbc0088085005a 0x3c00380030212)) (q (w 0x1e3439140038006 0x22003c13105ea 0x3e03f80cf0052 0x4603b807b0011) (w 0x1fc03d80f500a9 0x1dc07b808e8053 0x3fc08a80290012 0xae2fa807f010a))) (q (q (w 0xaa016c2f50e91 0x1cdc39d87390002 0x1e0018007005a 0xbd4001810f0ec9) (w 0x1e00380a5000e 0x3a016c0f500dd 0x2142fa8115023a 0x1ec016402f81d6)) (q (w 0x1e34392402d8012 0x3c4004402f805e 0x454075810301ea 0x11c0188912808f) (w 0x3ac3c68727022a 0x7a017c007005e 0xb200fc07f00e6 0xbc3a4402d819e)))) (q (q (q (w 0xbe3a480030002 0x244a018c4431225 0x2fc037404980f2 0x36c0188115008e) (w 0x1e341fe804901d6 0x1a5a018c007005e 0x245412d85ab1322 0x7fc3be84a30956)) (q (w 0x191418e80e7126e 0xc3b280498bae 0x8a035c031005e 0x1bc05f8701174e) (w 0x17d408a811d008e 0xc43b2806b0e56 0xc2eb800701d6 0x1ae00180008063))) (q (q (w 0x13c2025c5d70095 0x155425185ab04b6 0xf8c0d587950f36 0xc7428e877d122a) (w 0x1d9402585d701ce 0xc017803100d6 0x2a744d1844c8097 0x1d942fc80230a66)) (q (w 0x12c39580030bae 0x1c017803100d6 0xbe1d580078e8e 0x2cfa018c09502d9) (w 0xdc2025c007005e 0x38c1f68a670b22 0x19402d406b9616 0xe45c0803a80b7))))) (q (q (q (q (w 0x8c395403981de 0x8e025802f0066 0x7e42d582930189 0xaf417d855f12a6) (w 0xd5c1fe80ef093e 0x14cc4c289571346 0x1d9401180070bc2 0xce00185f9005e)) (q (w 0x1cc01980c30095 0x8c03f83570e02 0x204001802f0eca 0x1d2a003c02f000e) (w 0xd643dc40238006 0xedc2518099005f 0x1f6c33088b50582 0x175c33983050622))) (q (q (w 0xa32019c0230bf2 0x16ac12d8453005e 0x100c25584a303fe 0x8c28e877d0c8a) (w 0x1a017c5f90bae 0xbe017803302ca 0x24200ec01d0011 0x16c3244033828a)) (q (w 0x1a0433a86a900d6 0x2ca01dcb0b0d0e 0x7940b6404b8b9a 0x1fc09480d10226) (w 0x15202dc00300e6 0x7a018c0030062 0xc06d84850096 0x17e039805e80cb)))) (q (q (q (w 0xb8406481930e4d 0x268c37b855705aa 0x1fec1ab814b159e 0xbc2bf80070e5a) (w 0x175c21e80030bf2 0x1fe436f874480d7 0x22d433084ab0b02 0xc1418887db092a)) (q (w 0xac01785f91006 0x1d12015c06b0666 0x24840154037806e 0xd4394402b805e) (w 0x1fc02f406b8056 0xb840f881930ea6 0x268c2ab82d105aa 0xccc2eb814b159e))) (q (q (w 0x17e403580ff010a 0xac3af802f0a66 0xae01789210006 0x1c25e8357006d) (w 0x12401bc023005e 0x1bea024c7250046 0x1cd4023806f017e 0x2b3c168811501fe)) (q (w 0xda023c02f0a66 0x15541ab8047089a 0x8c29987f90296 0xae024802f0056) (w 0xde09d80eb00c9 0x1d1a023c04b00b5 0x126438802b8056 0xc01588a10e59))))))) (q (q (w 0x3142af81f88097 0x5c25e835705f6 0x17e44c289a3000e 0xbc01585e10a66) (w 0x3bc24f82bd00bf 0xbc2998acf0092 0x1bda032c02b0bc2 0x194391898b006e)) (w 0xbc003804b06ae 0xde024802b0836 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,125350835830825),(1,229),(2,2089175),(3,1835135),(6,14966743195),(7,959370087072415878),(8,14295408774),(9,6778396717),(10,4685981954262516269085),(11,712789),(12,2089172),(13,5704785949),(14,345762611688738459642599832934203163443240),(15,959372835851485341),(16,1098995419416133779),(17,100),(18,1148541612991119505),(19,123158187925568),(20,959367887646138408),(21,1040470),(22,959370087072055336),(23,1040496),(24,9002839868168165425193),(25,11954233310333933092873),(26,532535),(27,12214853672),(28,1787993929091047465),(29,19608181959034038013648004025789259804),(30,64878099079175),(31,959314553748250652),(32,959372834509135912),(34,9408852893623251083304),(35,68916889244796380622594089),(36,1040449),(37,12214853732),(38,4169401057656607006749),(39,557137399029415160270991843368),(40,1098981675520901284),(42,1098979476094877844),(45,66498779238554602097057833),(46,3210026226993248575494),(47,4685927907766909247546),(48,3579060209650413936668),(49,12953526455),(50,8523653175),(51,3800421138534928556060),(54,508954591011192873),(55,103366442385556),(57,14295474325),(58,1032278),(62,631424986976108392359537361068),(63,2007253),(66,1499315),(67,1532083),(69,140200686051478),(70,117110941868189),(72,11953954086056383250441),(78,73751559406505379969073300),(79,74355948497810652570968104),(81,61579094130742),(85,9408969986663806894228),(90,959367887646474397),(91,1148550409084141728),(93,1491009),(95,10537312390),(96,828743702880755804),(99,100064014549046),(102,3984911086274440691740),(105,105561572687936),(106,140200686051463),(108,123153758814294),(109,12953559197),(117,12953526312),(122,11074052136),(125,1761406),(126,85770363387932),(127,12416639016),(129,11611185192),(132,14228111444),(134,103914922713189),(138,118209782013992),(142,1107991623890296872),(153,60480052568102),(195,77380661380308377942892584),(197,100616522227752),(198,127005875298344),(233,454917442796748845),(238,472950223541218124266982146088),(259,119688009821171855262924804),(267,2393576899296073490015797368635396),(402,140200686117036),(416,7919591511),(427,69826572492829),(469,794711),(523,604179122219459158986373963812),(548,55617340012335922936791142),(551,4362444841),(629,8855464099247370567740),(720,47832446869511),(740,30829305680793252013326340),(768,69826907979835),(792,6778658893),(804,218254266122244),(807,55531578957860),(809,224851335888900),(830,216057927548972),(832,217707194990636),(835,224854020571180),(857,532539),(860,3542180230654153293840),(975,47834259308599),(997,140200551833772),(1010,4362469423),(1026,712712),(1031,2751643665),(1060,1220630),(1063,67077793423452),(1070,75566940623001156706558099),(1088,14362534021),(1109,62129185521700),(1137,906210194052786850746367066150),(1139,34154294447124747430969348),(1148,418872699906048006),(1155,59380406648868),(1177,696339),(1181,450568),(1195,69826572492860),(1213,3099395315889982316550),(1221,117661972742198),(1239,35737819275286),(1240,531481387657076783),(1311,8523251547150365376678),(1341,14362787959),(1348,62129655373872),(1356,712724),(1358,69826572492892),(1413,5838807047),(1415,1783487578738401321),(1418,7248248891),(1430,1157565304919687264),(1448,47832447131665),(1471,118209782145156),(1472,180229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755658 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x11a032c0650095 0xd5c37b80478276 0x117403287231316 0x12c4ab8a9d05a2) (w 0x106c0178007006e 0xde00180490056 0x1d5c04680150e05 0x5c01784bd0e7a)) (q (w 0xdc024802b000e 0x180402f40078006 0x1c4ab84a90682 0xac02485e1005e) (w 0x36c2428046800f 0x47401640158006 0x1c47181328057 0x1c01a80c6805b))) (q (q (w 0xde01a8732805f 0x11e00480ab10b9 0x3fc042832f013d 0x4402340498bde) (w 0x12e0038750808f 0x11e2f7807f008d 0xa9406e88490139 0x2d4023818b0552)) (q (w 0x12c2f78049008f 0x138c199807f0052 0x2ec07f80850a0e 0x2dfc00e405f8006) (w 0x7608a80bf01fe 0x1bc34082d103a5 0x7400580f50c92 0x3f405f89330d66)))) (q (q (q (w 0x45401e89b10036 0x1dbc26e80170ec6 0x176402f81090032 0x1c05d80ff0666) (w 0xa4023400b8006 0x17bc07f808500fe 0x1c01b40178092 0x7601f80188037)) (q (w 0xa542d682170f3d 0x2e0405885a10b92 0xde0808105135e 0x6a01ec3ab0e55) (w 0x3bc01b802f003a 0xbc0028a7b0016 0x6200dc7250036 0x1c2718773002e))) (q (q (w 0x10c008401d8006 0x40c028805503ba 0x12c00c87cb00fe 0x740c68449147e) (w 0x3fc042800b0666 0x772005c0070036 0x8402880090086 0x2607f808500fe)) (q (w 0x12c00283ab0e8d 0x51420b80c08037 0x7c02080730b9a 0x1cd200ec0eb00fe) (w 0x1a8c019401f8016 0x16840588653009e 0x1bec3738a9900b2 0x4f407481050e9a))))) (q (q (q (q (w 0x1d2c39281870276 0x3ac59680b70e92 0x1d1c00d874f003e 0x424005804b000a) (w 0x1d92010c003000e 0x3ac0258045003a 0x46c275401d8006 0x2bc05880c111f2)) (q (w 0x15fc08281010b42 0xc06c876501de 0x3ac3958701000e 0x6c010801f003a) (w 0x1d1a017c0070212 0x17ec4274033800a 0x193c2d0897a806f 0x41408089071156))) (q (q (w 0x3bc37d804f028a 0x2c01980230a66 0x740178725000e 0x8400d8109003e) (w 0x2c52005c0070096 0x119c01b401d85b2 0x1f2c0818008803f 0x17bc0c68a3f0552)) (q (w 0x2607f80850052 0x138c00b80d50055 0x2c07f85ef0012 0x1c001804b0212) (w 0x241fe80188013 0x1a40ed40098096 0x14f40a482e90026 0x6c3a4400b8136)))) (q (q (q (w 0x5e4d8802c8027 0x2400b81a10121 0x19f434386d30d46 0x86c3f240179362) (w 0x201435980170076 0x5e00485db089e 0x5c381401b8232 0x113c585805d0006)) (q (w 0x2a00bc01b0012 0x14c10383e1049a 0x24ec01c8b810dce 0x24077874b101e) (w 0x4f4373400b8006 0x1bec077880f0016 0x54002807514f6 0x12c39280bb0e6a))) (q (q (w 0x1c004874f0026 0x1d400b80a2800b 0x12f43a580050516 0x42400380030026) (w 0x440184005800e 0x18c04580d51102 0xc00080d88017 0x1b2000c0070012)) (q (w 0x1c0028075006a 0xeac3b540138012 0x9a00bc0070002 0x1d9200dc0010026) (w 0x8600180010756 0x22013c0610011 0x18c435c402996a2 0xae2998a890b16)))))) (q (q (q (q (w 0x21c006832500f9 0x4a402d80710b8e 0x87c066845d024a 0x4dc1a0802b0452) (w 0x1d9c2f580290dd6 0x1c04033807301b6 0x29ec0848013004e 0x8429980010836)) (q (w 0x2400280170036 0x203c004400d800e 0xe4587802a802f 0x5c299801d003e) (w 0x13400dc00901de 0x29ec0028021001a 0x401e80010836 0x1cf40468702801b))) (q (q (w 0x43402a40218006 0x354007c011001e 0x1fc031808d0e12 0x3a008c007010a) (w 0x1d9439d80d500c6 0x4c00283ab0ed6 0x34042810900fe 0x600380030002)) (q (w 0x1bea006c00700e9 0x4240098735002a 0x3e00480070002 0x8c007801b0e49) (w 0x176c0028001097a 0x2c3b1400d801a 0x42403f801301a6 0x2407d800d010a)))) (q (q (w 0x15c473400b800e 0x201401580b90162 0x3a400f8a99101e 0x260048533003a) (w 0x82007c0130e69 0x4600980050022 0x9407480170dd9 0x1c00180630ede)) (q (w 0x3c00280110012 0x3408484bd0016 0x61fe80070002 0x80190095) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h36 h44 h52 h53 h60 h62 h64 h76 h100 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755658 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1143 21),Z2135,(R u57 Z3118 57)⟩,⟨Z332,Z1336,Z2362,Z3521⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1554,Z2591,Z3952⟩,⟨(R Z959 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2863,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z64 65),Z1190,(R (R Z2193 u44 44) u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u1 Z411 1),Z1387,(R u15 Z2395 15),Z3639⟩,⟨Z718,Z1575,Z2644,Z4049⟩,⟨Z992,(R u101 Z1938 101),(R u57 Z2922 57),Z992⟩⟩,⟨⟨(R u65 Z115 65),Z1219,(R (R (R Z2275 u76 76) u100 100) u124 124),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u12 Z474 12),(R u21 Z1456 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746⟩,⟨(R (R Z825 u76 76) u79 79),Z1634,Z2791,Z4075⟩,⟨(R u21 Z1050 21),(R u101 Z1997 101),(R u121 Z2938 121),(R u21 Z1050 21)⟩⟩,⟨⟨Z173,(R u121 Z1268 121),(R u62 Z2332 62),Z3386⟩,⟨(R u12 Z515 12),(R u62 Z1515 62),(R u121 Z2516 121),Z3868⟩,⟨Z924,Z1758,(R Z2830 u53 53),Z4126⟩,⟨(R u85 Z1106 85),Z2057,(R u57 Z3011 57),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1157 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3155 u117 117) u126 126)⟩,⟨Z369,Z1340,Z2373,Z3545⟩,⟨(R u15 Z622 15),(R u15 Z1559 15),Z2610,Z3960⟩,⟨Z969,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z2884 u52 52) u64 64) u184 184),Z969⟩⟩,⟨⟨(R u65 Z69 65),Z1195,Z2203,Z3258⟩,⟨(R u65 Z447 65),Z1391,(R u15 Z2401 15),Z3651⟩,⟨Z723,Z1586,Z2680,Z4055⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1958,(R u57 Z2926 57),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),Z1225,(R u37 Z2287 37),Z3321⟩,⟨Z484,(R u85 Z1488 85),Z2467,Z3810⟩,⟨Z896,Z1654,(R (R Z2803 u117 117) u126 126),(R (R Z4105 u36 36) u100 100)⟩,⟨(R u85 Z1066 85),Z2019,(R u121 Z2942 121),(R u85 Z1066 85)⟩⟩,⟨⟨Z247,(R u121 Z1280 121),Z2340,Z3418⟩,⟨(R u15 (R u12 Z519 12) 15),(R u62 Z1520 62),Z2551,Z3908⟩,⟨Z929,Z1782,Z2839,Z4137⟩,⟨(R u85 Z1110 85),(R u57 Z2074 57),(R u57 Z3015 57),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1168 85),Z2165,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z400,(R (R Z1363 u28 28) u155 155),(R u15 Z2386 15),Z3598⟩,⟨(R (R Z665 u69 69) u79 79),(R u15 Z1563 15),(R (R Z2618 u52 52) u179 179),Z4030⟩,⟨Z979,(R u37 Z1908 37),Z2892,Z979⟩⟩,⟨⟨Z88,Z1201,Z2218,Z3262⟩,⟨(R u12 Z460 12),Z1422,Z2413,Z3666⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R Z1603 u79 79),Z2753,Z4061⟩,⟨Z1029,(R u37 Z1962 37),(R u121 Z2930 121),Z1029⟩⟩,⟨⟨Z139,Z1231,(R u101 Z2313 101),Z3325⟩,⟨Z502,Z1500,Z2482,Z3818⟩,⟨Z901,Z1658,Z2812,(R (R Z4113 u36 36) u100 100)⟩,⟨(R u21 Z1078 21),Z2031,(R u121 Z2980 121),(R u21 Z1078 21)⟩⟩,⟨⟨Z287,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2344,Z3491⟩,⟨Z528,Z1532,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3914⟩,⟨Z941,(R (R Z1788 u33 33) u36 36),Z2849,Z4150⟩,⟨Z1129,(R u121 Z2093 121),(R u121 Z3039 121),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1182,Z2169,Z3231⟩,⟨Z404,Z1372,Z2390,Z3610⟩,⟨Z671,(R u15 Z1570 15),Z2630,(R (R Z4038 u36 36) u100 100)⟩,⟨(R Z985 u81 81),(R u101 Z1932 101),Z2910,(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z99 1),Z1213,Z2222,Z3300⟩,⟨(R u12 Z470 12),(R (R Z1445 u76 76) u124 124),Z2425,Z3690⟩,⟨Z818,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R u62 Z2768 62),Z4069⟩,⟨Z1040,(R u101 Z1985 101),(R u121 Z2934 121),Z1040⟩⟩,⟨⟨(R u12 Z152 12),(R u57 Z1245 57),(R u101 Z2322 101),Z3353⟩,⟨(R Z506 u76 76),(R u62 Z1510 62),Z2486,Z3824⟩,⟨(R Z908 u17 17),(R (R Z1734 u33 33) u36 36),Z2823,Z4117⟩,⟨(R u21 Z1085 21),Z2046,(R u60 (R u57 Z3001 57) 60),(R u21 Z1085 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1325,(R u62 Z2349 62),Z3501⟩,⟨Z558,Z1543,Z2583,Z3946⟩,⟨Z946,(R (R Z1813 u97 97) u100 100),(R Z2855 u117 117),Z946⟩,⟨(R u21 Z1133 21),(R u121 Z2106 121),(R u62 (R u57 Z3106 57) 62),(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1144 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨Z333,Z1337,Z2366,Z3522⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u15 Z1556 15),Z2592,Z3953⟩,⟨(R Z962 u17 17),(R u101 Z1889 101),Z2875,(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z65 65),Z1191,(R (R Z2194 u44 44) u171 171),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u65 Z434 65),Z1388,(R u15 Z2398 15),Z3641⟩,⟨Z719,Z1580,Z2646,Z4050⟩,⟨Z995,(R u101 Z1939 101),(R u57 Z2923 57),Z995⟩⟩,⟨⟨(R u65 Z116 65),Z1221,(R u37 Z2278 37),Z3317⟩,⟨(R u12 Z475 12),(R u85 Z1475 85),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3756⟩,⟨(R (R Z826 u76 76) u79 79),Z1636,Z2792,Z4078⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1998 101),(R u121 Z2939 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z179,(R u121 Z1271 121),Z2333,Z3388⟩,⟨(R u12 Z516 12),(R u62 Z1516 62),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3900⟩,⟨Z925,(R (R Z1760 u97 97) u100 100),(R Z2832 u53 53),Z4132⟩,⟨(R u85 Z1107 85),Z2064,(R u57 Z3012 57),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1158 85),Z2145,(R u62 Z3168 62)⟩,⟨(R (R Z375 u16 16) u136 136),Z1341,Z2382,Z3546⟩,⟨(R Z643 u5 5),Z1560,Z2613,(R (R Z4022 u36 36) u100 100)⟩,⟨Z970,Z1905,(R (R (R Z2885 u52 52) u64 64) u184 184),Z970⟩⟩,⟨⟨(R u65 Z70 65),Z1197,Z2207,Z3259⟩,⟨(R u65 Z450 65),Z1392,(R u15 Z2402 15),Z3661⟩,⟨(R u15 Z743 15),Z1588,Z2686,Z4056⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1959 37),(R u57 Z2927 57),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),Z1226,(R Z2299 u173 173),Z3322⟩,⟨Z491,(R u85 Z1490 85),Z2472,Z3813⟩,⟨Z897,Z1655,(R (R Z2804 u117 117) u126 126),(R (R Z4106 u36 36) u100 100)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2020,(R u121 Z2943 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z272 u5 5),Z1288,(R u62 Z2341 62),Z3446⟩,⟨(R u12 Z520 12),Z1521,Z2560,Z3909⟩,⟨(R Z930 u81 81),Z1784,Z2840,Z4140⟩,⟨(R u85 Z1111 85),(R u57 Z2076 57),(R u121 Z3036 121),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1170 85),Z2166,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z401,(R (R Z1364 u28 28) u155 155),Z2387,Z3601⟩,⟨(R (R Z666 u69 69) u79 79),(R u15 Z1565 15),(R (R Z2619 u52 52) u179 179),Z4033⟩,⟨Z980,(R u37 Z1910 37),Z2906,Z980⟩⟩,⟨⟨(R u1 Z90 1),Z1202,Z2219,Z3263⟩,⟨(R u12 Z462 12),Z1425,Z2414,Z3668⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1606,(R u62 Z2764 62),Z4064⟩,⟨Z1035,(R u37 Z1969 37),(R u121 Z2931 121),Z1035⟩⟩,⟨⟨Z141,Z1235,(R u101 Z2316 101),Z3327⟩,⟨Z503,Z1501,Z2483,Z3820⟩,⟨Z903,Z1712,Z2813,Z4114⟩,⟨(R u21 Z1080 21),(R Z2033 u36 36),(R u121 Z2981 121),(R u21 Z1080 21)⟩⟩,⟨⟨Z288,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u62 Z2345 62),Z3495⟩,⟨(R u15 Z531 15),Z1537,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3943⟩,⟨Z943,Z1808,Z2850,Z4153⟩,⟨(R u21 Z1130 21),(R u121 Z2096 121),(R u121 Z3040 121),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1187,Z2170,(R (R Z3232 u64 64) u191 191)⟩,⟨Z405,Z1375,(R u15 Z2391 15),Z3613⟩,⟨Z690,Z1571,Z2639,Z4041⟩,⟨(R Z988 u81 81),(R u101 Z1934 101),Z2911,(R Z988 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),Z1215,Z2250,Z3310⟩,⟨(R u12 Z471 12),(R u21 Z1449 21),(R Z2434 u79 79),Z3691⟩,⟨Z819,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u62 Z2770 62),Z4070⟩,⟨Z1041,(R u101 Z1987 101),(R u121 Z2935 121),Z1041⟩⟩,⟨⟨(R u12 Z155 12),(R u57 Z1248 57),Z2325,Z3376⟩,⟨(R Z507 u76 76),Z1511,Z2487,Z3825⟩,⟨Z920,(R (R Z1735 u33 33) u36 36),Z2824,Z4123⟩,⟨(R Z1102 u150 150),Z2047,(R u60 (R u57 Z3002 57) 60),(R Z1102 u150 150)⟩⟩,⟨⟨(R Z298 u69 69),Z1326,Z2351,Z3505⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1550 u126 126),Z2588,(R (R Z3949 u36 36) u100 100)⟩,⟨Z953,(R (R Z1814 u97 97) u100 100),(R Z2856 u117 117),Z953⟩,⟨(R u21 Z1140 21),(R Z2112 u97 97),(R u62 (R u57 Z3111 57) 62),(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1154 u151 151),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1338,Z2368,Z3524⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1557,Z2593,Z3954⟩,⟨Z967,(R u101 Z1891 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z967⟩⟩,⟨⟨(R u65 Z67 65),Z1193,(R (R Z2195 u44 44) u171 171),Z3251⟩,⟨(R u65 Z441 65),Z1389,Z2399,Z3644⟩,⟨Z720,Z1583,Z2674,(R (R Z4053 u36 36) u100 100)⟩,⟨Z1001,(R u101 Z1941 101),(R u57 Z2924 57),Z1001⟩⟩,⟨⟨(R u65 Z117 65),Z1222,(R u37 Z2281 37),Z3318⟩,⟨Z478,(R u85 Z1481 85),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3769⟩,⟨Z883,Z1642,Z2795,(R (R Z4103 u36 36) u100 100)⟩,⟨(R u85 Z1060 85),(R u101 Z2000 101),(R u121 Z2940 121),(R u85 Z1060 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u121 Z1274 121),(R u62 Z2335 62),Z3412⟩,⟨(R u15 (R u12 Z517 12) 15),(R u62 Z1518 62),Z2541,Z3902⟩,⟨Z926,(R (R Z1761 u97 97) u100 100),Z2837,Z4133⟩,⟨(R u85 Z1108 85),(R u57 Z2067 57),(R u57 Z3013 57),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1159 85),Z2152,(R u62 Z3178 62)⟩,⟨Z384,Z1358,Z2383,Z3547⟩,⟨Z650,(R u15 Z1561 15),(R (R Z2615 u52 52) u179 179),Z4023⟩,⟨Z971,(R u37 Z1906 37),Z2887,Z971⟩⟩,⟨⟨(R u65 Z71 65),Z1199,Z2211,Z3260⟩,⟨Z455,Z1393,Z2409,Z3663⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1592,(R (R Z2694 u100 100) u124 124),Z4057⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R u57 Z2928 57),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z129 65),Z1228,(R u101 Z2307 101),Z3323⟩,⟨Z492,(R u85 Z1493 85),Z2474,Z3816⟩,⟨Z898,Z1656,Z2806,(R (R Z4107 u36 36) u100 100)⟩,⟨Z1076,Z2025,(R u121 Z2944 121),Z1076⟩⟩,⟨⟨Z284,Z1296,Z2342,Z3488⟩,⟨(R u12 Z521 12),Z1527,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3910⟩,⟨(R Z932 u81 81),Z1785,Z2841,Z4144⟩,⟨(R u85 Z1112 85),(R u57 Z2080 57),(R u121 Z3037 121),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1171 85),Z2167,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z402,(R (R Z1365 u28 28) u155 155),Z2388,Z3604⟩,⟨(R (R Z668 u69 69) u79 79),Z1566,Z2626,Z4034⟩,⟨Z982,(R u37 Z1911 37),Z2907,Z982⟩⟩,⟨⟨(R u1 Z91 1),Z1205,Z2220,Z3298⟩,⟨(R u12 Z463 12),Z1431,Z2416,Z3670⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z1608,Z2766,(R (R Z4067 u36 36) u100 100)⟩,⟨Z1036,(R u37 Z1970 37),(R u121 Z2932 121),Z1036⟩⟩,⟨⟨(R u12 Z146 12),(R u57 Z1239 57),(R u101 Z2317 101),Z3328⟩,⟨Z504,(R u62 Z1504 62),Z2484,Z3821⟩,⟨(R Z904 u17 17),Z1729,Z2814,Z4115⟩,⟨(R u21 Z1081 21),(R Z2034 u36 36),(R u121 Z2982 121),(R u21 Z1081 21)⟩⟩,⟨⟨Z292,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u62 Z2346 62),Z3496⟩,⟨Z532,Z1538,Z2579,Z3944⟩,⟨Z944,Z1810,Z2851,Z4164⟩,⟨(R u21 Z1131 21),(R u121 Z2100 121),(R u121 Z3041 121),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1188,(R (R Z2191 u44 44) u171 171),(R (R Z3233 u64 64) u191 191)⟩,⟨Z406,Z1381,(R u15 Z2392 15),Z3632⟩,⟨Z702,(R u15 Z1572 15),Z2641,Z4042⟩,⟨Z989,(R u101 Z1936 101),(R u57 Z2919 57),Z989⟩⟩,⟨⟨(R u1 Z103 1),Z1216,(R (R (R Z2273 u76 76) u100 100) u124 124),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u12 Z472 12),(R u21 Z1452 21),Z2435,Z3701⟩,⟨Z823,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u62 Z2771 62),Z4071⟩,⟨(R u21 Z1044 21),(R u101 Z1995 101),(R u121 Z2936 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R u12 Z158 12),(R u57 Z1251 57),Z2329,Z3382⟩,⟨Z512,Z1512,(R u57 Z2490 57),Z3854⟩,⟨Z921,Z1755,Z2826,Z4124⟩,⟨(R u85 Z1103 85),Z2051,(R u60 (R u57 Z3003 57) 60),(R u85 Z1103 85)⟩⟩,⟨⟨(R u15 Z309 15),Z1328,Z2356,Z3517⟩,⟨(R (R Z560 u76 76) u79 79),(R Z1551 u126 126),Z2589,Z3950⟩,⟨Z956,(R (R Z1815 u97 97) u100 100),(R Z2858 u117 117),Z956⟩,⟨(R u21 Z1141 21),Z2117,(R u62 (R u57 Z3112 57) 62),(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1156 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z353,Z1339,Z2370,Z3525⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1558,Z2594,Z3957⟩,⟨Z968,(R u101 Z1895 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z968⟩⟩,⟨⟨(R u65 Z68 65),Z1194,Z2198,Z3252⟩,⟨(R u65 Z443 65),Z1390,(R u15 Z2400 15),Z3645⟩,⟨Z722,Z1584,Z2677,Z4054⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1957,(R u57 Z2925 57),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),Z1223,(R u37 Z2284 37),Z3319⟩,⟨Z479,(R u85 Z1482 85),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3774⟩,⟨Z894,Z1653,Z2798,(R (R Z4104 u36 36) u100 100)⟩,⟨(R u85 Z1062 85),Z2011,(R u121 Z2941 121),(R u85 Z1062 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u121 Z1277 121),(R u62 Z2339 62),Z3417⟩,⟨(R u15 (R u12 Z518 12) 15),(R u62 Z1519 62),Z2548,(R (R Z3906 u36 36) u100 100)⟩,⟨Z927,Z1765,Z2838,Z4134⟩,⟨(R u85 Z1109 85),(R u57 Z2070 57),(R u57 Z3014 57),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1166 85),Z2164,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z396,(R (R Z1362 u28 28) u155 155),Z2385,Z3548⟩,⟨Z651,Z1562,(R (R Z2616 u52 52) u179 179),Z4024⟩,⟨Z972,(R u37 Z1907 37),Z2888,Z972⟩⟩,⟨⟨Z87,Z1200,Z2217,Z3261⟩,⟨Z459,Z1421,Z2411,Z3665⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1597,(R (R Z2697 u100 100) u124 124),Z4058⟩,⟨Z1016,(R u37 Z1961 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z1016⟩⟩,⟨⟨(R u65 Z130 65),Z1230,(R u101 Z2310 101),Z3324⟩,⟨Z495,Z1496,Z2476,Z3817⟩,⟨Z899,Z1657,Z2811,(R (R Z4110 u36 36) u100 100)⟩,⟨(R u21 Z1077 21),Z2026,(R u121 Z2945 121),(R u21 Z1077 21)⟩⟩,⟨⟨Z285,Z1305,(R u62 Z2343 62),Z3489⟩,⟨(R u12 Z522 12),Z1529,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3911⟩,⟨Z936,(R (R Z1787 u33 33) u36 36),Z2842,Z4147⟩,⟨Z1128,(R Z2086 u33 33),(R u121 Z3038 121),Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1180,Z2168,Z3211⟩,⟨Z403,(R (R Z1366 u28 28) u155 155),(R u15 Z2389 15),Z3609⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1569 15),Z2627,Z4035⟩,⟨(R Z983 u81 81),(R u37 Z1913 37),Z2909,(R Z983 u81 81)⟩⟩,⟨⟨(R u1 Z92 1),Z1206,Z2221,Z3299⟩,⟨Z469,(R (R Z1444 u76 76) u124 124),Z2420,Z3689⟩,⟨Z817,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u62 Z2767 62),Z4068⟩,⟨Z1037,(R u37 Z1972 37),(R u121 Z2933 121),Z1037⟩⟩,⟨⟨(R u12 Z149 12),(R u57 Z1242 57),(R u101 Z2320 101),Z3351⟩,⟨Z505,(R u62 Z1507 62),Z2485,Z3823⟩,⟨(R Z906 u17 17),Z1732,Z2815,Z4116⟩,⟨(R u21 Z1083 21),Z2045,(R u60 (R u57 Z3000 57) 60),(R u21 Z1083 21)⟩⟩,⟨⟨Z293,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u62 Z2348 62),Z3500⟩,⟨Z554,Z1540,Z2580,Z3945⟩,⟨Z945,Z1811,Z2852,Z945⟩,⟨(R u21 Z1132 21),(R u121 Z2102 121),Z3105,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1189,(R (R Z2192 u44 44) u171 171),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u1 Z408 1),Z1384,Z2394,Z3635⟩,⟨Z714,(R u15 Z1573 15),Z2642,Z4043⟩,⟨Z990,(R u101 Z1937 101),(R u57 Z2921 57),Z990⟩⟩,⟨⟨(R u1 Z104 1),Z1217,(R (R (R Z2274 u76 76) u100 100) u124 124),(R (R Z3312 u124 124) u126 126)⟩,⟨(R u12 Z473 12),(R u21 Z1455 21),Z2437,Z3742⟩,⟨(R (R Z824 u76 76) u79 79),Z1633,(R Z2776 u53 53),Z4072⟩,⟨(R u21 Z1046 21),(R u101 Z1996 101),(R u121 Z2937 121),(R u21 Z1046 21)⟩⟩,⟨⟨(R Z164 u36 36),(R u121 Z1265 121),Z2330,Z3385⟩,⟨(R u15 (R u12 Z513 12) 15),(R u62 Z1513 62),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3866⟩,⟨Z923,Z1757,(R Z2829 u53 53),Z4125⟩,⟨(R u85 Z1104 85),Z2052,(R u57 Z3010 57),(R u85 Z1104 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1335,Z2359,Z3519⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),Z1553,Z2590,Z3951⟩,⟨(R Z957 u17 17),(R u37 Z1873 37),Z2859,(R Z957 u17 17)⟩,⟨(R u21 Z1142 21),Z2124,(R u57 Z3117 57),(R u21 Z1142 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
