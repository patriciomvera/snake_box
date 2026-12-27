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
private def s2755655 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 139649252048936) (lf 286727) (lf 286727)) (lf 1053944579064430754) (lf 15638143185) (lf 69826438291535)) (node (lf 95118293082253) (lf 132503030800529) (lf 12396716465226540220432) (lf 16443547829)) (node (lf 5838659603) (lf 1531963) (lf 6241869853) (lf 3195139)) (node (lf 8412490009117514285188) (lf 1144019321196298414) (lf 55531914428452) (lf 3219847))) (node (node (node (lf 2483200005) (lf 126456051843126) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 1794243) (lf 9372026984762365821102)) (node (lf 360314359609671692) (lf 12282388627) (lf 712787) (lf 16577781975)) (node (lf 120409073885339) (lf 35738222026805) (lf 6510338139) (lf 3326245)) (node (lf 127005875314855) (lf 141300197695665) (lf 531485236082262054) (lf 10469269532))) (node (node (node (lf 1543577607) (lf 1925315) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 15906611405) (lf 9445818464107210014928)) (node (lf 14161207443) (lf 9002857885867424645268) (lf 6174572564) (lf 8188166236)) (node (lf 123156108116112) (lf 106115557138605) (lf 140202833862875) (lf 3309885)) (node (lf 26391030824968) (lf 1459221259950268420) (lf 132506789404841) (lf 12080021539))) (node (node (node (lf 1122313) (lf 131956697071716) (lf 1122313) (lf 1122313)) (lf 62126769446953) (lf 16040730831) (lf 2023669)) (node (lf 3556941829) (lf 135802505322663) (lf 15034163414) (lf 9445881521099734106334)) (node (lf 55528894341157) (lf 69823216705591) (lf 9445746397716005191888) (lf 3211601)) (node (lf 8560118009301034123400) (lf 14430036103) (lf 7584194605) (lf 1925155)))) (node (node (node (node (lf 1335429) (lf 117659824472116) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 1044949476048404616) (lf 13503584177088541343790)) (node (lf 918828892453707908) (lf 8855234388183685070992) (lf 132506252353743) (lf 974951)) (node (lf 47832446984199) (lf 8254890043) (lf 6510321693) (lf 3326211)) (node (lf 56628003282983) (lf 4362584112) (lf 128108474179749) (lf 92368640737296))) (node (node (node (lf 9463472261) (lf 13087801408) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 5436448837) (lf 62129856946225)) (node (lf 7674638247921714299016) (lf 33538661720085) (lf 5839151123) (lf 1040507)) (node (lf 6936696433977169445004) (lf 35738221977645) (lf 69825498701903) (lf 3309863)) (node (lf 127005875298439) (lf 9445602264933595545776) (lf 131407143297191) (lf 100066027552796))) (node (node (node (lf 4764917767) (lf 125358687682646) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 1695823) (lf 9445818464106941382832)) (node (lf 1946329107) (lf 279253416822489110) (lf 531476438915366934) (lf 2089087)) (node (lf 417827) (lf 851282596235411612) (lf 140202699612375) (lf 3227973)) (node (lf 101716705222823) (lf 125907840311429) (lf 15638241449) (lf 12885426211))) (node (node (node (lf 2751537157) (lf 139653412798566) (lf 2751537157) (lf 2751537157)) (lf 91882494582086001678942224) (lf 14966972559) (lf 2007219)) (node (lf 98966516703378) (lf 9076653869361651925142) (lf 8255168603) (lf 9445881518900173848766)) (node (lf 88255274414894044026257412) (lf 8523341879) (lf 9445746397715736690848) (lf 3342687)) (node (lf 385059) (lf 8486466157489704943750) (lf 13429734148748914294828) (lf 17046683683)))) (node (node (node (node (lf 1597575) (lf 15772057652) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 181425459019852) (lf 132507192058031)) (node (lf 95667176464518) (lf 3959857203) (lf 14027432081) (lf 8523800663)) (node (lf 117657878806662) (lf 12685107379) (lf 761885) (lf 3293449)) (node (lf 30239724199943) (lf 106115691389105) (lf 8707908163813707907236) (lf 13087408144))) (node (node (node (lf 10000375941) (lf 126456722931776) (lf 10000375941) (lf 10000375941)) (lf 7449468967) (lf 7315497029) (lf 62129789829168)) (node (lf 1204243) (lf 32988905898004) (lf 981902380672499858) (lf 8523833403)) (node (lf 6375530511) (lf 33538661785629) (lf 6376087639) (lf 3260715)) (node (lf 1384489) (lf 9445602263833815416992) (lf 8781695141208057757862) (lf 123155772080156))) (node (node (node (lf 11208302727) (lf 139652339056726) (lf 11208302727) (lf 11208302727)) (lf 62125695688745) (lf 6375989319) (lf 974899)) (node (lf 1946329093) (lf 531458844581478422) (lf 122609976533143) (lf 572024230805094494)) (node (lf 1466531) (lf 69823350956091) (lf 1843297) (lf 3227975)) (node (lf 128104984289445) (lf 56630151012359) (lf 1958123) (lf 14362001443))) (node (node (lf 11342520455) (lf 132504104607919) (lf 62128917192783) (lf 2023603)) (node (lf 3691175955) (lf 106115288719541) (lf 14832853147) (lf 141304358772929)) (node (lf 99517145063557) (lf 140200686117051) (lf 1594330349893869602) (lf 3178861)) (node (lf 1417379) (lf 13356277897) (lf 1080994218401956012) (lf 105564391079976)))) (node (node (node (node (lf 1089541) (lf 13087719478) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 1925325) (lf 140203773452463)) (node (lf 44533509398541) (lf 12282405043) (lf 15101206673) (lf 7986667575)) (node (lf 180232) (lf 12550824091) (lf 121510666272924) (lf 3178789)) (node (lf 88859811084653856798556166) (lf 141300197744817) (lf 1892455) (lf 126453501706256))) (node (node (node (lf 13221666949) (lf 14362894422) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 14832771277) (lf 132507192107217)) (node (lf 3025491222364862709779) (lf 9002857885867424759972) (lf 6241689621) (lf 1144052309766652090)) (node (lf 123705863938193) (lf 95507501207548606221221916) (lf 8523604055) (lf 3309873)) (node (lf 26940786647049) (lf 1859779) (lf 132506789404901) (lf 131951865233436))) (node (node (node (lf 11208417415) (lf 131956428636256) (lf 11208417415) (lf 11208417415)) (lf 62125695672361) (lf 7449731087) (lf 811091)) (node (lf 172037) (lf 105015777091735) (lf 9076770979996205891734) (lf 572022031244836926)) (node (lf 55528357437477) (lf 4362592303) (lf 6510329936) (lf 3244363)) (node (lf 6789194545579406164104) (lf 14430101703) (lf 7584194661) (lf 15301640227))) (node (node (lf 11342585993) (lf 106114751766673) (lf 53331750395921) (lf 1859795)) (node (lf 712727) (lf 105565532897460) (lf 1810525) (lf 141304291655872)) (node (lf 125906229502117) (lf 140200551866551) (lf 55531981545509) (lf 3285391)) (node (lf 1532079) (lf 14564253833) (lf 62129856897103) (lf 125355600674856))))) (node (node (node (node (node (lf 1161947396767268868) (lf 100067638165556) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1417261) (lf 15638143113) (lf 69826438291503)) (node (lf 112710479126669) (lf 132504104607889) (lf 15101206735) (lf 16443539636)) (node (lf 47832446984211) (lf 4228358203) (lf 6241869853) (lf 3227907)) (node (lf 8412526040113556504708) (lf 1581121) (lf 486444291670442020) (lf 85771570872336))) (node (node (node (lf 4630683653) (lf 15772074038) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 1925339) (lf 9372022478413690945710)) (node (lf 360314359609671688) (lf 12550824083) (lf 745555) (lf 16577781943)) (node (lf 119859250946194) (lf 4362575931) (lf 53332690001999) (lf 3162407)) (node (lf 127004935774343) (lf 141300197695649) (lf 531481387455791142) (lf 10940022812))) (node (node (node (lf 2617319431) (lf 16107724912) (lf 2617319431) (lf 2617319431)) (lf 11745419407) (lf 14832738445) (lf 9445818464107210014896)) (node (lf 14161240211) (lf 1499191) (lf 1761367) (lf 8188166204)) (node (lf 1335331) (lf 106115557138589) (lf 123710025162959) (lf 3277119)) (node (lf 97318121824421) (lf 15369609413) (lf 15638257833) (lf 12080930868))) (node (node (node (lf 1140924423) (lf 139653278580836) (lf 1140924423) (lf 1140924423)) (lf 62125695639569) (lf 16040714439) (lf 2056437)) (node (lf 99516339626131) (lf 135801968320663) (lf 1794139) (lf 9445881521099734106302)) (node (lf 55528894275589) (lf 8523341883) (lf 8302034753247350751392) (lf 3244369)) (node (lf 8560118009301034107016) (lf 15503777927) (lf 7315693645) (lf 1925283)))) (node (node (node (node (lf 1597573) (lf 123157382692916) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 1044953874094915720) (lf 13503584176538181550126)) (node (lf 1140973575) (lf 8855301943827497320592) (lf 123709085573265) (lf 974935)) (node (lf 118209782145171) (lf 4228341787) (lf 6510321741) (lf 3350935)) (node (lf 30239321546759) (lf 4362567728) (lf 130307497435301) (lf 98965710602256))) (node (node (node (lf 10000343173) (lf 117660629778496) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 6241787981) (lf 62129856716849)) (node (lf 7674638256168252850316) (lf 32988906012708) (lf 14698602707) (lf 1007707)) (node (lf 8117288054694580748428) (lf 4362575925) (lf 6510338127) (lf 3162411)) (node (lf 6715398561535624495238) (lf 9445602264933595545760) (lf 135805189808295) (lf 105563585773596))) (node (node (node (lf 4765048839) (lf 126458199326806) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 5436465223) (lf 9445818463007429755056)) (node (lf 3556941843) (lf 531458844581576742) (lf 531472590289027094) (lf 69827243663455)) (node (lf 811043) (lf 1564735) (lf 140202699579599) (lf 3293509)) (node (lf 97318121824393) (lf 1026932878448541828) (lf 16175145129) (lf 12886237248))) (node (node (node (lf 2751602697) (lf 16108052592) (lf 2751602697) (lf 2751602697)) (lf 106114751783081) (lf 16040714383) (lf 2056439)) (node (lf 98966516703364) (lf 9076626847213796245654) (lf 4501428942933745877018) (lf 9408965512754617893054)) (node (lf 99517413531813) (lf 8523341871) (lf 9445746396616225063072) (lf 3228003)) (node (lf 483375) (lf 14027382981) (lf 132507057823949) (lf 17046986878)))) (node (node (node (node (lf 1335443) (lf 131953475846196) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 1695949) (lf 140203907735759)) (node (lf 113261375783055) (lf 3557187603) (lf 132506252353741) (lf 8523800631)) (node (lf 1476558856) (lf 16845873339) (lf 6241755165) (lf 3326217)) (node (lf 56628540203047) (lf 106115691389089) (lf 9003056068993060733092) (lf 117657408552976))) (node (node (node (lf 11074117765) (lf 15772155968) (lf 11074117765) (lf 11074117765)) (lf 4228243471) (lf 7315628109) (lf 62129789599792)) (node (lf 1543675923) (lf 103916265447589) (lf 6241804357) (lf 17114816731)) (node (lf 6375858199) (lf 4094074925) (lf 8523604059) (lf 3309867)) (node (lf 26940786663461) (lf 1614019) (lf 9076843046387410583718) (lf 125354795368476))) (node (node (node (lf 13355786375) (lf 125359358771296) (lf 13355786375) (lf 13355786375)) (lf 35737416622097) (lf 7449731143) (lf 1007715)) (node (lf 3557007381) (lf 4353710854812276670486) (lf 9076798002144061571270) (lf 572024230805094462)) (node (lf 1859747) (lf 35738356211759) (lf 53332690051153) (lf 3342663)) (node (lf 101716168319113) (lf 56630687883271) (lf 1925347) (lf 14362632278))) (node (node (lf 92918464454789) (lf 106114751766697) (lf 53331750412305) (lf 2056419)) (node (lf 5838659603) (lf 101717107974313) (lf 16846151899) (lf 141303419248833)) (node (lf 125906229469349) (lf 106115691372719) (lf 15504023779) (lf 3309933)) (node (lf 1532077) (lf 14564335815) (lf 1067481769849749676) (lf 13087604776)))) (node (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 1695939) (lf 140203773255855)) (node (lf 44533509398537) (lf 12550840499) (lf 16174948497) (lf 17114783975)) (node (lf 163848) (lf 16845856923) (lf 1826911) (lf 3227941)) (node (lf 100617059377319) (lf 106115557105825) (lf 61029808365639) (lf 15771762704))) (node (node (node (lf 13221798021) (lf 15033983072) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 15906513101) (lf 141303419314353)) (node (lf 10134659219) (lf 9002857885867424759956) (lf 6174687300) (lf 8255283293)) (node (lf 123708011454621) (lf 106115557187765) (lf 8523604047) (lf 3178813)) (node (lf 26391030841380) (lf 1613893) (lf 15638257893) (lf 139648446742556))) (node (node (node (lf 13355901063) (lf 139653010145376) (lf 13355901063) (lf 13355901063)) (lf 35737416605713) (lf 4058707078566841466894) (lf 811059)) (node (lf 434197) (lf 101717107859607) (lf 9076798002144061472918) (lf 140204578824383)) (node (lf 29139809902597) (lf 69823350956079) (lf 6510313552) (lf 3293515)) (node (lf 8560118009301034123428) (lf 15503843527) (lf 62129722662989) (lf 15302156388))) (node (node (lf 756683911430455428) (lf 132504104607917) (lf 62127843418129) (lf 1859763)) (node (lf 3691175943) (lf 101717040857256) (lf 6510321755) (lf 141303352131776)) (node (lf 125906229436549) (lf 140200551833775) (lf 59930162274341) (lf 3342703)) (node (lf 1925295) (lf 15637995657) (lf 62129856897071) (lf 126455112319016))))) (node (node (node (node (node (lf 1106053) (lf 105565196386356) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 1044953874766020804) (lf 61029808201775)) (node (lf 95118293049477) (lf 7084346957107568115856) (lf 16174948559) (lf 2023543)) (node (lf 5838659591) (lf 4094124083) (lf 6510321741) (lf 3252619)) (node (lf 1368103) (lf 35738289143856) (lf 59380406452260) (lf 9663963152))) (node (node (node (lf 4630814725) (lf 131953610063926) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 1053962173398220994) (lf 1974385)) (node (lf 6493974569610265067656) (lf 1482805) (lf 679955) (lf 16577650871)) (node (lf 1286173) (lf 4094124085) (lf 69825498701911) (lf 3211559)) (node (lf 100617059360903) (lf 141300197630113) (lf 531485236082032678) (lf 92369446043676))) (node (node (node (lf 4764803079) (lf 17047249022) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 15906480269) (lf 8892402629997261095088)) (node (lf 7748434236364146507923) (lf 34638307680295) (lf 531476438915366982) (lf 8188035132)) (node (lf 303139) (lf 106115557073053) (lf 140202833862871) (lf 3350935)) (node (lf 101716168335525) (lf 13758931077) (lf 16175145189) (lf 12214255651))) (node (node (node (lf 2751537159) (lf 15772467302) (lf 2751537159) (lf 2751537159)) (lf 62126769446929) (lf 13893165199) (lf 2007267)) (node (lf 99516339626117) (lf 7010591510958326464662) (lf 6376104027) (lf 9445881521099733975230)) (node (lf 88253503491431971867082756) (lf 4228309039) (lf 9445746397716005191840) (lf 3293521)) (node (lf 385069) (lf 127008023109831) (lf 7315693613) (lf 16107044899)))) (node (node (node (node (lf 1204359) (lf 125356405981236) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 1044953874766020744) (lf 140203907735783)) (node (lf 9961593105863934074886) (lf 1466419) (lf 15101206733) (lf 974903)) (node (lf 118209782145159) (lf 8254906427) (lf 6510321693) (lf 3178761)) (node (lf 56628540153895) (lf 106115691421873) (lf 9003074085041039229124) (lf 100065222246416))) (node (node (node (lf 11074084997) (lf 123158187999296) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 7315529805) (lf 62129722499121)) (node (lf 7674638256168252850312) (lf 32988906012692) (lf 14430134419) (lf 1007675)) (node (lf 8117414157133615939732) (lf 4362575917) (lf 8523620447) (lf 3195179)) (node (lf 8486285992611741450374) (lf 9445602264933595480224) (lf 9076870068535266394310) (lf 13087506460))) (node (node (node (lf 9597689991) (lf 15772336214) (lf 9597689991) (lf 9597689991)) (lf 1450033) (lf 6376005711) (lf 1007735)) (node (lf 172051) (lf 531458844581576726) (lf 531476438915268630) (lf 69826975227999)) (node (lf 1351843) (lf 35738356244535) (lf 1008928926708973774) (lf 3342661)) (node (lf 128104984289447) (lf 1630279) (lf 1080992019110461608) (lf 1597475))) (node (node (node (lf 9740061023700435124228) (lf 17047576702) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 132503030849705) (lf 8781650092566125265038) (lf 2023651)) (node (lf 1237015) (lf 9076653869361651826838) (lf 14967087323) (lf 141304358904033)) (node (lf 95119098552453) (lf 96114251527134608856891438) (lf 1859683) (lf 3309923)) (node (lf 1342104577880981538) (lf 14564253893) (lf 132507057823917) (lf 98967321215016)))) (node (node (node (node (lf 1597587) (lf 139650057355316) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 1679555) (lf 140203907735727)) (node (lf 113261375774854) (lf 3959873587) (lf 123709085556881) (lf 7986798679)) (node (lf 180244) (lf 12819325083) (lf 123709890977949) (lf 3293453)) (node (lf 56628540137479) (lf 141300197744825) (lf 9003074083391570215076) (lf 123154966773776))) (node (node (node (lf 13221601413) (lf 131954281152576) (lf 13221601413) (lf 13221601413)) (lf 7449600047) (lf 7315496973) (lf 62129655382064)) (node (lf 3422740499) (lf 101716973625493) (lf 6241804309) (lf 17114816699)) (node (lf 34086605471758) (lf 4094074909) (lf 69825364418639) (lf 3326251)) (node (lf 22542605918217) (lf 1630403) (lf 9076870068535266164902) (lf 126454307012636))) (node (node (node (lf 10134610055) (lf 126458870415456) (lf 10134610055) (lf 10134610055)) (lf 62126769446959) (lf 5302181903) (lf 1007699)) (node (lf 237589) (lf 101717107957911) (lf 8191327264458147414166) (lf 572024230804963390)) (node (lf 1351717) (lf 4362592311) (lf 53332622934096) (lf 3162443)) (node (lf 101716705222793) (lf 1468220762757849094) (lf 2056427) (lf 15033172003))) (node (node (lf 9731907717) (lf 97318390276241) (lf 62127843434513) (lf 2056403)) (node (lf 188423) (lf 106115288719529) (lf 14967070875) (lf 141304291786976)) (node (lf 125905424130181) (lf 140200686117047) (lf 8634112179769926238370) (lf 3211631)) (node (lf 1925293) (lf 15638077639) (lf 1957999) (lf 117659019165736)))) (node (node (node (node (lf 2483101701) (lf 123157516910646) (lf 2483101701) (lf 2483101701)) (lf 15906218149) (lf 1794255) (lf 9372026984762366017742)) (node (lf 216182128902242312) (lf 12148170899) (lf 132506252353681) (lf 17114783959)) (node (lf 6107144219) (lf 9224227824150620029082) (lf 53332690034775) (lf 3260709)) (node (lf 127005338443943) (lf 141300197728433) (lf 61029808136231) (lf 131951059927056))) (node (node (node (lf 7231862348606289805445) (lf 15302418532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702671) (lf 14832738501) (lf 132506789224625)) (node (lf 14161191059) (lf 9002839869819446395028) (lf 6174687252) (lf 8255152189)) (node (lf 123708011454609) (lf 106115557187741) (lf 105785658228184424664186958) (lf 3244349)) (node (lf 22542538801160) (lf 6778626117) (lf 128108608659625) (lf 11274616867))) (node (node (node (lf 13356032135) (lf 126459138850916) (lf 13356032135) (lf 13356032135)) (lf 62126769446957) (lf 14027448519) (lf 679987)) (node (lf 1946329093) (lf 135802102669463) (lf 9076798001593970114710) (lf 140204310257855)) (node (lf 55528894308389) (lf 8523358271) (lf 123710025212065) (lf 3342667)) (node (lf 8560081976655523119240) (lf 13893165191) (lf 62129722662957) (lf 15435874339))) (node (node (lf 9887797121271134789636) (lf 106114751733905) (lf 62128917192721) (lf 1728691)) (node (lf 5838659591) (lf 105565532897448) (lf 6510321755) (lf 3162371)) (node (lf 6641602578041397330052) (lf 864796144299327662) (lf 59380406698052) (lf 3252619)) (node (lf 1532067) (lf 15638143173) (lf 69826572574799) (lf 15771959336))))) (node (node (node (node (node (lf 1204357) (lf 13087703092) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 972891882010476680) (lf 13503521126143398363182)) (node (lf 112710479093893) (lf 8855301943827497320616) (lf 14027448465) (lf 1040503)) (node (lf 5838921751) (lf 4094124059) (lf 794717) (lf 3293443)) (node (lf 30239724216359) (lf 4362584124) (lf 130307497681061) (lf 10939924496))) (node (node (node (lf 2508919334607006007301) (lf 139650191573046) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 3288719399) (lf 1679437) (lf 62129856946257)) (node (lf 7674566190327676371080) (lf 33538661834789) (lf 6107619411) (lf 2056315)) (node (lf 88521223397525) (lf 4094124061) (lf 6510338135) (lf 3227943)) (node (lf 127005875364007) (lf 7121298999747529801888) (lf 131407277777063) (lf 98966515908636))) (node (node (node (lf 2617434119) (lf 123159664394326) (lf 2617434119) (lf 2617434119)) (lf 12819226767) (lf 8707854109071898083468) (lf 9445818464107209818288)) (node (lf 1220629) (lf 34638307581975) (lf 423386199232135190) (lf 7248511036)) (node (lf 319523) (lf 103915996946589) (lf 140202833862863) (lf 3178821)) (node (lf 128104447402149) (lf 15369543813) (lf 132506789388457) (lf 12215148598))) (node (node (node (lf 1140924421) (lf 131956831289446) (lf 1140924421) (lf 1140924421)) (lf 91882494649641645491191848) (lf 16040845519) (lf 2007251)) (node (lf 85771907383428) (lf 9076653869361651925158) (lf 6376087635) (lf 9445881521099197104318)) (node (lf 88255274378863047984037892) (lf 69823216672815) (lf 9445746397716005126304) (lf 3318163)) (node (lf 483373) (lf 127008023044231) (lf 7315497005) (lf 16107462768)))) (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 1044953874766004360) (lf 132507192058063)) (node (lf 113811198713999) (lf 3691421747) (lf 16174948557) (lf 8523800679)) (node (lf 100065692762246) (lf 12819341499) (lf 761933) (lf 3211529)) (node (lf 56627600613383) (lf 141300197744829) (lf 9003074085041039229092) (lf 105562780467216))) (node (node (node (lf 13221568645) (lf 125357211287616) (lf 13221568645) (lf 13221568645)) (lf 3154436111) (lf 6241755205) (lf 62129789829200)) (node (lf 7674638256168252833928) (lf 29140413874196) (lf 14698569875) (lf 8523833435)) (node (lf 8117414157133615890572) (lf 4362575901) (lf 69825364451415) (lf 3244331)) (node (lf 8486322024707295297670) (lf 9445602264933327044768) (lf 9076870068535266394278) (lf 117658213859356))) (node (node (node (lf 10134560903) (lf 131955757547606) (lf 10134560903) (lf 10134560903)) (lf 35737416622121) (lf 7449747535) (lf 974931)) (node (lf 3556941843) (lf 531454995955236886) (lf 122610110881943) (lf 69826438225983)) (node (lf 1368227) (lf 4362592315) (lf 1144036915530088654) (lf 3211591)) (node (lf 101716705222821) (lf 56630687948871) (lf 1941739) (lf 1597603))) (node (node (node (lf 9731907719) (lf 139654083887216) (lf 9731907719) (lf 9731907719)) (lf 106114751783057) (lf 1712209) (lf 2023635)) (node (lf 188435) (lf 9076653868811560468630) (lf 16846135515) (lf 141304358904001)) (node (lf 125905692598437) (lf 106115691405495) (lf 6913040483) (lf 3342691)) (node (lf 1433773) (lf 15637995717) (lf 132507057627309) (lf 100066832859176)))) (node (node (node (node (lf 873787397950718084) (lf 105565330604086) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 1794253) (lf 140203773452495)) (node (lf 1187857) (lf 3691405331) (lf 16175079633) (lf 7986798647)) (node (lf 1476558856) (lf 16845889723) (lf 123709890863261) (lf 3244303)) (node (lf 88858040197222780681601030) (lf 106115691323553) (lf 9003074085041038983332) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 139650862661696) (lf 11074183301) (lf 11074183301)) (lf 4058562945784431820814) (lf 14027432133) (lf 132507192107241)) (node (lf 5570224147) (lf 6936804533563976614036) (lf 5570600981) (lf 16846119099)) (node (lf 106113677893777) (lf 4094009373) (lf 6376054863) (lf 3178801)) (node (lf 26940786663433) (lf 1728707) (lf 9076870067985174806694) (lf 15771861020))) (node (node (node (lf 11208351879) (lf 15772418144) (lf 11208351879) (lf 11208351879)) (lf 35737416605737) (lf 7449862223) (lf 1007667)) (node (lf 3556941829) (lf 105015777091751) (lf 9076798002144061571222) (lf 572024230268092478)) (node (lf 29140078370853) (lf 69823350956087) (lf 6510329948) (lf 3195211)) (node (lf 128105521225897) (lf 1468229558850871302) (lf 1941613) (lf 15033720928))) (node (node (lf 11342520453) (lf 132503030833321) (lf 62128917192781) (lf 2056371)) (node (lf 450583) (lf 106115288703145) (lf 14698569883) (lf 141304291786944)) (node (lf 99517413499013) (lf 140200686117039) (lf 1876069) (lf 3244399)) (node (lf 1433763) (lf 15638143175) (lf 69826572574823) (lf 123156577386536)))) (node (node (node (node (lf 4630585349) (lf 125356540198966) (lf 4630585349) (lf 4630585349)) (lf 15906349229) (lf 1925327) (lf 8855513644349823500462)) (node (lf 360297316978098184) (lf 12550856883) (lf 1728595) (lf 17114783927)) (node (lf 102814874558611) (lf 1548349) (lf 69825498701915) (lf 3309861)) (node (lf 100616656707719) (lf 106115288670369) (lf 531485236082262086) (lf 139647641436176))) (node (node (node (lf 1105927) (lf 15436636262) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 15906480325) (lf 141303419117745)) (node (lf 10403111059) (lf 9002857884217955877012) (lf 5503483924) (lf 7315628093)) (node (lf 105563922071696) (lf 103916399665309) (lf 123710025195735) (lf 3277117)) (node (lf 26391030841352) (lf 6778560517) (lf 16175145191) (lf 11275624488))) (node (node (node (lf 7305658333200028598407) (lf 15772450916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416572945) (lf 14966989007) (lf 549504032302579762)) (node (lf 3557007381) (lf 105015642742935) (lf 15101272279) (lf 140203773386943)) (node (lf 55528088969221) (lf 4228341815) (lf 123710025179297) (lf 3178833)) (node (lf 8560118005452542083208) (lf 15503909063) (lf 7584194637) (lf 15436374118))) (node (node (lf 86321394720901) (lf 132504104607913) (lf 12396644407632502292496) (lf 9224480056518695862450)) (node (lf 5838921751) (lf 105565532881064) (lf 761947) (lf 3187075)) (node (lf 8412526040113757855906) (lf 1144019871287689390) (lf 59380406698020) (lf 3187075)) (node (lf 1925307) (lf 14564237449) (lf 69826572574767) (lf 131952670539816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1312438c355070d 0xbb2439c3cf0a46 0x452172c2e50ce2 0x19a416042ed81b6) (w 0x5dc1a382b7856e 0xa6417442c181ca 0x3940b882b690eb 0x21e635486d490ef)) (q (w 0x132243dc69306d2 0x195425d487d8942 0xddc100487f8d82 0x195436a437186e2) (w 0x1bc42b548818c9e 0x133432784c69107 0x133634083ca898f 0xab2442c527098d))) (q (q (w 0x2226147888781b6 0x222e34e854b09a5 0x22362d1865b059d 0x155a447c52d10f5) (w 0x19942cb48918a16 0x19ec2d745918b22 0x17dc36945978ce2 0x19bc33a86e09127)) (q (w 0x225e32b82cc912b 0x2266328865d0991 0x41c44dc28f0599 0x227e25084bc913b) (w 0x1b12450c69d09ad 0x74c15d48a38d52 0x41c26541d3857e 0x229e25088a58d32)))) (q (q (q (w 0x135626a866f09b5 0xaea26dc54307b2 0xab216ec66105ba 0x3e444248a981a6) (w 0x22ae2b7859e910b 0x20ba456c7810ead 0x16ca457c7f10b92 0x22c61ef86a10342)) (q (w 0x20ac3f88831102e 0x22d61ef85b29167 0x1fc445985c31061 0x22de1ef84d89167) (w 0xaba45cc6a90da1 0x195436848bb851e 0x130245fc4c5117b 0x1aa436948c18a12))) (q (q (w 0x5cc42f82009187 0x1352462c14d02d6 0xd5c36a48c787c2 0x231e2a288c69193) (w 0xaea465c6870da5 0x9cc10048cd8ce2 0x7400d88ba919f 0x8cc11782ca91a3)) (q (w 0x8ce13f83b0845f 0x1b52469c34b0711 0x1d9c3ad48d58d0e 0x235e0f684110e66) (w 0xaea46cc19f05d5 0x116445f48db853a 0xf8400b445988aa 0x23761a582e8917f))))) (q (q (q (q (w 0x1cd60f6870b0e69 0xba246fc66709b1 0x220426248e18d3e 0x239625084be91c7) (w 0x5a473c3570711 0x1a8c2da48e98542 0x66c17248eb8342 0x23be1bc820091db)) (q (w 0x160245fc3b5117d 0x53c0ef48f18ade 0x1abc36a48f3829a 0x19bc33e82ea91eb) (w 0x23e634f82ea91ef 0x7b247dc65d097d 0x17dc36c47338e66 0x170c0d181e091fb))) (q (q (w 0x2406231862291ff 0xbaa481c6f30c91 0x68435183e311d2 0x15bc2fb859e91d3) (w 0x9cc0b581e2920b 0x242613f83ae920f 0xbaa440c8810991 0x5443e3890b8d4a)) (q (w 0x9fc0f0490d829e 0x1764363490f8b96 0x244e03f80a49223 0x245634983570595) (w 0x19fa48bc2650715 0xcd415549198d6e 0x104445687749237 0x6ea48ec607115b)))) (q (q (q (w 0xd741c4491f82aa 0x248e3be87029243 0x17c2492c0030e5e 0x249e2c68593043a) (w 0x17c410b821d03c5 0xc49187589253 0xa3c15549238822 0x24b63be87589257)) (q (w 0x78a497c6530afd 0xa3c165493180e6 0x24d60ae85809267 0x1c2249bc52d0ab1) (w 0xa7406247098e16 0x12ec32c857c8e17 0x24ee14f867e9273 0x6ea46dc0e311b5))) (q (q (w 0xa7c100493d82ba 0x128434884c4927f 0x250e35486c09283 0x20924a2c36f0755) (w 0x10924a3c81f0bb2 0x1924321845d0bde 0x85c3204949876a 0x1a6444e494b8c92)) (q (w 0x253635a8200913b 0x1b0a4a7c32b0715 0x3e408c49518bc2 0x2556076811892a7) (w 0x1e9a4abc47d0ab1 0x11bc2ad495981aa 0x163c2eb86c092b7 0x257e32a84bc92bb)))))) (q (q (q (q (q (w 0x1c0e38287030005 0x1c1612082390751 0x2586157865d0979 0x190c324843b0be5) (w 0x2596035811892c7 0x1b1248cc4ab1231 0x3b408a49678656 0x25ae21886c092d3)) (q (w 0x13024b6c24d0711 0xa6415c496f818e 0x25ce14c881092e3 0x1b4a4bac19d0401) (w 0x36c45d49778696 0x249649281ec92f3 0xcac06d86570559 0x1fc43f6896792ce))) (q (q (w 0x1cbe39781ec92f7 0x1baa4bec65b0595 0x1934360497f8696 0x12f432a86c09303) (w 0x2616329857c9307 0x8023acc7590821 0xcfc10049878676 0x20cc3d58989868e)) (q (w 0x263632a86c49317 0x18408d498f8976 0x264e47d82ae9323 0xaea4cac0d50f71) (w 0x36c15742198432 0x266607b82ec932f 0x12fa4acc0db12b1 0x3dc168499b8776)))) (q (q (q (w 0x195c36a499d8d26 0x1bfc37e8002933f 0x1bfe1b4899c8dfb 0x155a4cec5090979) (w 0xdd437149a18a12 0x250629289409347 0x25324d2c0ed098d 0x5244cb494d8baa)) (q (w 0x146c2ab49a7828a 0x26ae03587929353 0xc724d6c0fb0231 0x31c08a49af853e) (w 0xb424d9c0ed1363 0xb224dac69906aa 0x1ea2164c2d10ca2 0xa3c16742d18a12))) (q (q (w 0x26e60308118936f 0x132c4ddc65d059d 0x26fe2ec86c0937b 0x2aa4e0c0d70235) (w 0x195c36249c38102 0x1fc24e3c2ad138b 0x23224e4c8170342 0xd5449948c98d26)) (q (w 0xc6c18c867e9397 0x178419986c28633 0x6ac1bc86ea8637 0x27360a781f90d6a) (w 0x261a169c69905a5 0x30425849878682 0x164c21f858e939f 0x274e197838a93a3))))) (q (q (q (q (w 0x275629c835d0da9 0xcd44ebc5110d89 0xabc32d857e93b3 0x2776288889e93b7) (w 0x277e324843b0c85 0x19fa4f0c2430129 0x108c2e98841139e 0x3c08849cf8baa)) (q (w 0x9bc4c349e38026 0x1ea24f2c3af0756 0x17dc36849e781aa 0x27ae28884bc93d3) (w 0x101c20584970b99 0x1408849ed89be 0x186410049ef800e 0x8fc109828893e3))) (q (q (w 0x134a4f9c3af0756 0x14fc26949f58a86 0x12b426c49f78956 0x27ee352810b13f3) (w 0xdd44fec5450dc9 0xd1410049ff8d4a 0x15bc2d04a01867a 0x275e35489d69407)) (q (w 0xbaa502c13b0761 0xada503c05b00ba 0x14642b04a0982aa 0x283623186209417) (w 0x283e300860311ad 0x1582508c343074d 0x15cc2d74a1389f2 0x285e2fb8a02942b)))) (q (q (q (w 0x21ea50cc5f70b41 0x9c41d74a1b8a72 0xec41b98a00943b 0x28044a24a1f875e) (w 0x287c13d82710402 0x2886329859e928b 0x288e24485430ad1 0x289629f85150ac9)) (q (w 0x16da513c5d90d85 0xb9a514c5f5079a 0x169e1ba86e30b4e 0xeba515c5d90b09) (w 0x9e41d84a2d8472 0x27941bb8371130e 0x9ec1004a2f827a 0xeac1d8836f06e6))) (q (q (w 0x28ce0d382e69463 0x168a51ac5f50b3d 0xdbc1004a37879a 0x28ee34388789473) (w 0xdd41734a3d8a72 0xb415b4a3f8d3e 0x1bc44ff4a418056 0xb7c02c81aa93ff)) (q (w 0x1a1c47e4a438482 0x291606382b691fb 0x21f2523c0530b65 0x146c51d4a498d16) (w 0x29362fb88b89497 0x29221c0c381074d 0x19cc3714a4f8a72 0xae2528c69b0b6e))))))) (q (q (q (q (q (q (w 0x16ca529c6650cf6 0x294c2c74a558d36 0x199433d82bc94af 0x296e35085b694b3) (w 0x29762e284970c91 0x16ba384c7090005 0x14fc26a4a5f8d36 0x298e2a284d494c3)) (q (w 0x299618f834b0755 0xb9a533c271130d 0x268a516c373145a 0x28f2534c6630cc2) (w 0x6a41754a6b8696 0xebc1b9898694db 0xdec4774a6f8762 0x1a040bd82bc91df))) (q (q (w 0x29ce12282e694e3 0xa6443a824105d5 0x28ce3518a3294eb 0x103253bc6a310e9) (w 0xd2c51d4a7987c6 0x86415e4a7b8a36 0x29f62a288a08433 0x282253fc5f70c61)) (q (w 0x17d43754a09863e 0x97c3ce4a818696 0xcbc4514a8384c2 0x23bc43a4a858a22) (w 0x2a262b785a2950f 0x275634886a913a9 0x21d2543c69f150d 0x1b8a545c3750d3e)))) (q (q (q (w 0xf0c2c64a8d929a 0x7e41a44a8f8bd6 0x19dc3714a9183de 0x2a562b985ac9527) (w 0x2a5e3c782631069 0x253254cc32f0f51 0x2a6e37486e50c2a 0xf04208892d0e91)) (q (w 0x2a762ec85df125b 0x299e5378a671461 0x29be1a0827b0761 0x1b9e373866b0dd1) (w 0x602374c9eb0f71 0x278254fc0330436 0x53c521405780ae 0x290e0a68a9e93c3))) (q (q (w 0x188a35cc5d50d71 0x174430e46238ba2 0xfa61da83e88c3b 0x15d230fc5d10c3d) (w 0xedc25845758772 0xf2e1d983ca8963 0x136a266c3b30999 0x53c0d544db89be)) (q (w 0x6be0a781ae8357 0x18820d6c14f0359 0x173c2f846218ba2 0x17ce2e785f28be3) (w 0x5f20c0c14d0301 0x5340c1417d829a 0x5fe0a6817e8307 0x2a2a480c5d11201))))) (q (q (q (q (w 0x17445064a8b85e2 0xb7633882dc941b 0x6620cbc147032d 0x5140b24199828e) (w 0x59e0a2816682cb 0x231a0b4c14502d1 0x1c447f48c789be 0x241e17b890691ff)) (q (w 0x21ca4c5c7cb1315 0x41c4da46958d2a 0x25260fa894890e7 0x28ba494c5cf1251) (w 0xed447449b58de2 0x116629a845891d3 0xa2d3c69f0b4d 0x1c0400147078e0e))) (q (q (w 0x1c0639581ec8007 0x7b2395c72d03d9 0x1d5420841ed8e62 0x1cc63ab84108e5b) (w 0x10423aac75b0821 0x1dac2b844118eba 0x1d6e3b785708eaf 0x1c8a2b8c76d0ae1)) (q (w 0x1dfc38047238efe 0x1cb63bf872c8e03 0x1caa001c7810005 0x1e04398472b8f02) (w 0x1c6e3be871a8e63 0x1d22393c77d0e4d 0x1df43a847498efa 0x1d5e3be87568ea3)))) (q (q (q (w 0x7b238ec7790e39 0x1d9c38841ed8ef2 0x1c563b387148e23 0x1d923a5c7670e95) (w 0x1d9c383475d8ece 0x1d563b387548e0f 0x1c4a390c7450e41 0x210400b47138e8a)) (q (w 0x106e20d80168e8b 0x5a1dbc3b7002d 0x1f3400b43b38766 0xed61da80168ecb) (w 0x5a1dcc3b9002d 0x108400b4415882a 0x1d9e3f980168843 0x5a3b5c83d002d))) (q (q (w 0x211400b476d9052 0x1de642180168edf 0x5a3bec839002d 0x20fc00b477f9032) (w 0x1f3641d80168f03 0x5a3f9c807002d 0x1eb400b47918f22 0x5600a8424802f)) (q (w 0x10923d6c7cf0849 0x44212400b8016 0x10963f187ac8023 0x15d23a2c7e30e89) (w 0x50c3b2457582a6 0xee60a983b88ecb 0x15c23adc14b0eb5 0x52c3ab45718296)))))) (q (q (q (q (q (w 0x1d9e3df87668eaf 0x1db23b5c7db0ed5 0x1fac3b7476d8f96 0x1de63f387788edf) (w 0x1dfa3bec7d30ef9 0x1f7c3c0477f8f8e 0x1eb63eb87cc8f03 0x1e423e6c7c30fe5)) (q (w 0x1e8c00b47878f0e 0x1e463478a16802f 0x276a22cc69108b1 0x175c2ca47cf82ba) (w 0x1612403c6c70fe7 0xa44492481982ba 0xab40ad88298526 0xf1c20748398562))) (q (q (w 0xb3241dc5c5092e 0x16ca41ec355020e 0x21060d0883f8d46 0x23fc0ef82110305) (w 0xab2421c1a30b86 0xa7415e4845851e 0x23bc47048ff82e6 0x285e1ae838693b7)) (q (w 0x28be24b85cb0819 0x2a7e2e0860d0c85 0x2a8629b85310ea9 0x2a8e40985f7101d) (w 0x1e9a552c2650711 0xeda553c32b065e 0x16ba554c8f7033e 0x1ac0e04aab8342)))) (q (q (q (w 0x5741554aad84c6 0x9bc13c8a38955f 0xe2a51cc3b10756 0xdc15c4ab1863e) (w 0xadc521812e9567 0x15fc32986c0956b 0x12942518922956f 0x2aee23b855a9573)) (q (w 0x196415b81550b01 0x2af626084bb018e 0xab255fc51b09b9 0x63c4924ac191f6) (w 0x17d43184ac38312 0x5540c281ba958b 0x9e41378200958f 0x2b2e03080ae9593))) (q (q (w 0x155a566c0f10e05 0x3dc1664acf8a5a 0x2b4e07b811495a3 0x23d256ac3df0b6d) (w 0x11dc20848f58a3e 0x1abc3684ad788e2 0x2b6e0db82c895b3 0x18ac56b851f15b1)) (q (w 0x1b4c358873495b3 0x2b7647a862b15ae 0x280a56fc0d10235 0x14842ab4ae1831a) (w 0x2b9614a892495c7 0x2482565cacb0231 0x9841c54ae784c2 0x51c0a281ba95d3))))) (q (q (q (q (w 0x2bb606a84bc95d7 0x3dc577c0d50229 0x1302579c7bb15e3 0x128c25e4af58862) (w 0x33407d870895ef 0x2be608d811901b2 0x2bee07880cd0229 0x2be403480650e11)) (q (w 0x17f42084af995f6 0x2bf614b82cc95f7 0x3d43844aff81e2 0x46c08c80d9019a) (w 0x2c0e07781149603 0x2c1e3848b05819a 0x2c06580806900ca 0x2b5c571c4fb15c5))) (q (q (w 0x2c2e22b84109613 0x2c3627d851f0aad 0x1302580cb011611 0xbc44b84b0f804a) (w 0x2c4e32e82cc9623 0x2aea58ac6890b3d 0x2c1c56b4abb8a0a 0x3dc08c4b0795c6)) (q (w 0x2c661aa8388962f 0x222a58dc18d0b45 0x11c42ad4b1d87b2 0x4400a876c963f) (w 0x195c1654b218016 0x2c008876e9647 0x1d40574b2590da 0x13e425e4b2780fe)))) (q (q (q (w 0x2cae17882e89653 0x9a596c3630da9 0x57c03480d9077e 0x19407a8118804f) (w 0x2cc6259865e965f 0x5140a5857f0fb1 0x2b3607d8acc9667 0x2b74368830d0e69)) (q (w 0x14b42ac862b15b2 0xf7c3da4ad98d0e 0x2b6e56d811895bb 0x1dba59ac52d0da1) (w 0x17642be4b37821a 0x2cee283855a9673 0x24dc3168b3315b1 0x289a56cc25904a2))) (q (q (w 0x1cec19c4b3d8d52 0x2d061848701167f 0x1aac184873515ad 0x141c36386c10ab6) (w 0x207c3e283098bb2 0xe9c1ba86f49687 0x141c55b4b458762 0x18b43604b478bb2)) (q (w 0x1cbc28386ad0ab6 0x1a403280cd0e06 0x9641288119022a 0x156c0af8b069693) (w 0x218c07a8507168e 0x2d0c5a480ed1516 0x1f62583c25104b2 0x2c1c5a1c145168e)))))))) (q (q (q (q (q (q (q (w 0x2c242ad4ad995b2 0x2c262958558960f 0x141427d841115ae 0x2b645a18af9160e) (w 0x20bc3e4830895b3 0x984128825915b2 0x2b663968b3e8613 0x2c025a4c3750dd5)) (q (w 0xc24283855b15d6 0x1b1c5a086c08613 0x2d06316855a9603 0xe225a5c2950cbd) (w 0x1ab43624b4d86b2 0x1baa5a8c327169f 0x6242d04b538d3a 0x8ac3694b558bf6))) (q (q (w 0x8ac36c4b578452 0x17d43234b598452 0x1d7c571872c96b7 0x3d4491475f8902) (w 0x2d7e0668ae316bb 0xbf25b0c7310ec1 0x2d8e15b82bf0532 0x19408c80470379)) (q (w 0x2d9e5b0848096cb 0x8a41138b2316ad 0x1a841ef84d29647 0x2dae2908b6696d3) (w 0x2db614c82f10575 0x2dbe08c81b7059d 0xdd41d483411535 0x168a5b8c6ef05e2)))) (q (q (q (w 0x14845ae4b738cb6 0x8a411382c896bb 0x51c0a281bc96eb 0x2de610386c696ef) (w 0x2dee2f183bd1271 0x2dec2ad844d0ebd 0x2dfe1918b4e96fb 0x4645bb802716bd)) (q (w 0x2df403580990236 0x9e2ad844d16f6 0x2662f184291271 0x2d7e2ab8309004d) (w 0x280a5bbc0490b45 0x46a5bec22b044e 0x15fa5c0c06901b2 0xef455c4b838ade))) (q (q (w 0x167a5c2c4bd0982 0x2dda5c3c45108ae 0x8c2c04b77808e 0xd2c1654b8982be) (w 0x2e3630686489717 0xea25c7c56f0af9 0xb1c0de4b9186ea 0xd4435888d4858f)) (q (w 0x2e56219857c9727 0x16b25cbc60d0dcd 0x18342df8b9987be 0x1a242b78b769737) (w 0x2a263448a88973b 0x14a42ac844f0da1 0x2e8610386c2973f 0xd441c34ba38bca))))) (q (q (q (q (w 0x26164c286c2974b 0xeca595c2991655 0xd3c1c34ba78076 0x24bc5d14ba98646) (w 0x141c5af492f8bca 0x2e8e25a865e96bf 0x6f24d6c0651359 0x2dc25e4bab8042)) (q (w 0x5a45b24bad819a 0x1ccc39787070e36 0xa945d68b6596fe 0x2d925d7cb810fb2) (w 0xa945d78115019a 0x2e0412b824f0fb2 0x2ebe296886296cb 0x2c00a80110ed5))) (q (q (w 0x1a945b88bae9763 0x146c41787db103e 0x2de61048b78975f 0x104432e84290975) (w 0x2be407b8ae316de 0x156c2268baf0d1a 0x21843ec824d0aae 0xc245af850716ca)) (q (w 0x1bac30686fa95f3 0x1a40e04b5f8dca 0x1a245014b6582be 0x2ebe2968a3a96df) (w 0x6fa5d9c6a51655 0x18342da4bb5830a 0x5345d34bb78d3a 0x2ee60998114974f)))) (q (q (q (w 0x1e32590c8331641 0x21ba5ddc8250506 0x2daa5dec79f0506 0x155c226830900d6) (w 0x2dae283855b0132 0x46408d80b316b9 0x155c2268b6515d6 0x2d765b5855b0132)) (q (w 0x1b4a57cc50715f2 0x3dc1674b6b8d62 0x2f060358b16977f 0xed24bbc5f512ed) (w 0x10b443f4bc3802a 0x2c144914bc58852 0x2f145c08ae3165e 0x141c2ad8557089a))) (q (q (w 0x1dcc2f449238fb2 0x1dec3034bc78eaa 0x2f2e27c8ace9793 0x248a5e6c7510eb1) (w 0xcb4492492395f2 0x2f3e283855695f3 0x2e925e8c6ab0d89 0x95c3994ba58646)) (q (w 0xd6c1c44bd3849e 0x18440d385ae97ab 0x2d74013855697af 0x248c42483090a0e) (w 0xc263468ae0804f 0xdd45b8827b1535 0x1df25aec6ef0d3e 0x213400a800b0022)))))) (q (q (q (q (q (w 0x2f662838ace96e3 0x183426e86790b59 0x1baa5edc5bf07be 0x16b44f08bdd8ce6) (w 0x1a843068bb717b6 0x43426c4bb787be 0x12ea5edc6a507c2 0x193436b4bdf8946)) (q (w 0x195c46446d78db2 0xdc454d46d9859a 0xdc45464be18dde 0x2a36377827b04e2) (w 0x2d6a5dbc5bf176d 0x178c3604b5b8bae 0x2b8422985a297c7 0x2b860c686970ade))) (q (q (w 0x2f962df860d13bd 0x2f9e377860d151a 0x10325f4c75307a9 0x2fb62df8beb87be) (w 0x6b25f7c44d0aad 0x2e043814bf1821a 0x1d62597cb2f160a 0x2c925f9c5290a3e)) (q (w 0x2c6a592c86d002a 0x25541754b1b8d2e 0x2fde305863097eb 0x156a5fcc5d90c69) (w 0x9c41004bfb88f2 0x1b844364bfd84f6 0x53415c4bff8baa 0x17445ff4c0182a2)))) (q (q (q (w 0x300e33b82bc97ff 0x301607683cd09b9 0x301e26e86790b65 0x141c604c5d91271) (w 0x30361a182b69817 0x303e3d183431801 0x2f0e1ec83e11785 0x21ac00a80110ef1)) (q (w 0x304e56b855a9823 0x103a36cc6930db1 0x1aac3604c15878a 0x3066196838a982f) (w 0x6aa36cc3570db1 0x306e2d985ad048a 0x10122bac5d30ae9 0x1012017c40d005e))) (q (q (w 0xc7c3634c1d8796 0x2ace55982ba983f 0x187a610c18d0375 0x3b41644c238492) (w 0x12442034c2589aa 0x1ae2613c075078a 0x43426a4c2989de 0x12b41db4c2b87c2)) (q (w 0x30be1e58406985b 0x2f82618c6150dc5 0x26a61d483411352 0x30ce3fc82f3103d) (w 0x2d3261ac72102c9 0x3544f54b4d84a6 0xe2261cc4a3186f 0x5241674b7596ea))))) (q (q (q (q (w 0xe2261dc0f7028e 0x178c2be4c3d96fa 0x3dc1aa82cc987f 0x2e1e5c385589883) (w 0x1dca621c04b07a9 0x31162f483c10e96 0x156a61fc429187d 0x6541674bef97de)) (q (w 0x1cbc3838acd188f 0x112c2cf4c498e66 0x2e1e5c38c4b889e 0xb9a626c24d03c1) (w 0x30f2627c19b06f6 0xa40554c3d86b2 0x96c1c54c51815a 0xb9a62ac32d18a7))) (q (q (w 0x15242694c578336 0x316e106816498b3 0x2e6a62ec17103c5 0xd541644b9b8d3a) (w 0x3642604c5f81ee 0x1a5c6244c61877e 0x1bac2fa85a09893 0x1a2436286a70ca6)) (q (w 0x319619586c298c7 0x155a633c0bf0245 0xd5c1c34c698a4e 0x31b6241856898d7) (w 0x18c2526c68f1499 0x1a8c5364c6f8bb2 0x1a6c3068a8c94db 0x31c62eb8590951b)))) (q (q (q (w 0x192a523c051148d 0x3b443e4c738bd6 0x31de23e863498eb 0xeaa63cc47d0ab5) (w 0x2b5a63dca6f06e2 0x5942ad8ae30e42 0x149c5244c7d877e 0x32060838a4898ff)) (q (w 0x2682641c6810575 0x16240c04c858a5a 0x11bc20445898076 0x1bf43a383c0990f) (w 0x322e18f88a29913 0x32362f681790b1d 0x21e2647c5270ab1 0x9245394c918d22))) (q (q (w 0x324e071876694e7 0x12f264ac0590359 0x17f43684c9781b6 0x116622c845a9933) (w 0x253222dc68f13d1 0x23bc37386e514e6 0x326e296880093d3 0x6b264ec155156d)) (q (w 0x125c3254c9f8472 0x328e0728a709943 0xe2a649c0e51925 0x232a652c32d16f2) (w 0x64c57248cb8d52 0x2b9616482cd15fe 0x120c2b083a30ac5 0x125c2b443a38a86))))))) (q (q (q (q (q (q (w 0x139c25e4ca789be 0xd2c46144e789ca 0x36c25f48c38bea 0x8ce17b82329953) (w 0x452655c6a90cbd 0x3544604cad81a6 0x32be147865e9183 0x1582658c6150dcd)) (q (w 0x16b2659c49709be 0x1a6c30b83db87b6 0x1a6c30686e0996b 0x150c2418562996f) (w 0x32ee3508b989973 0x184c65ec5470dcd 0x23fe34088fe997f 0x22da660c6a109b1))) (q (q (w 0xbdc15b48b78d42 0x16ec60d4cc382e6 0xbdc2e581da998b 0xbc60e4cc784fe) (w 0x3dc1a582cc983b 0x34c19a82ac9993 0x333624585689997 0xda4667c28f15a1)) (q (w 0x4ec2b34cd18d26 0x134c02d84d699a7 0x335e195888899ab 0x308e3708c230dc9) (w 0x335244bc68d112d 0x2c6266cc66b0cea 0xcbc1c34cdb84ca 0x337e246856299bb)))) (q (q (q (w 0x232a670c545194d 0x33961b48ce38bee 0x4b2673c3431985 0x20f2096c13b0686) (w 0x31c472483d8d1a 0x33ae035811a99d3 0x8842f84ced81aa 0x33c61ab838499df)) (q (w 0x117e22f84610dcd 0x33ce35083df0b69 0x19224a8c32d12a1 0xa3c4544cf5890a) (w 0x33de0aa85909153 0x135a67cc34b070d 0x125c2074cfb8956 0x33fe0d081de99fb))) (q (q (w 0xe12680c8d30dd5 0x11bc2b34d038696 0x1a941774d058a36 0x34260d082ea9a0f) (w 0xe12685c28d0559 0xaf2686c34b049a 0x344614c8d0f8d02 0x5f2689c5450dc1)) (q (w 0x3e4265421b8436 0xbcc0b98d109a2b 0x170c03b81de9a2f 0x346e19583869a33) (w 0x1014017843f0795 0x347e44c82ce9a3b 0x135426b83e71859 0x20c0954c2d8d42))))) (q (q (q (q (w 0x8fc310412b8a2e 0x5cc14d82b8847f 0x233e13588ce9a43 0x132a691c6a305cd) (w 0xe41e54d258942 0x34a634d85ac9a4f 0x34ae21984e50821 0x16d249dc6a31275)) (q (w 0x235a696c60d0d36 0x5f2697c36106ce 0x8c40cb403b8076 0x2102698c59f0b46) (w 0x3843844d338ae6 0x141c4c74d35819e 0x120c24680109a6f 0x1a6444c82cc9a73))) (q (q (w 0x304269ec0ff1a77 0xab2608c86b0016 0x12ac62c48299052 0x3e42644c598d3a) (w 0x3506250868b1a7f 0x1cc0b6827503b9 0x34ce2de8d329a87 0x187a6a2c20d0d8d)) (q (w 0xaaa6a3c24b08d6 0x28b26a2c3331a8a 0xd744404a2d8cee 0x1d926a4c5390d0e) (w 0x315a6a5c2bb0176 0x1aac32f4c5786e6 0x1f642ec8b329a9b 0x28643ee4d4f8fca)))) (q (q (q (w 0x51c2e285bb0fca 0x28643f24d518296 0x35463438d509433 0x1f5403083bb13d9) (w 0x168c01381bd079a 0x172c2df87bd0fba 0x2ccc2c085d90fca 0x12843e88d510fb2)) (q (w 0x5140a481470cbe 0x354635486870296 0x26a246cc10d11b1 0x248c27049a98dde) (w 0x101c32386ed0faa 0x168c1dd85f5079a 0x16042eb86890b42 0x126c3ec8b330fba))) (q (q (w 0x1f943c285c50b7e 0x934130825f00c2 0x1f24491caeb037a 0x51c17982f10f7a) (w 0x35443f4814b028a 0x5140a389229aa7 0x98457549238296 0x354449187e89aab)) (q (w 0x17242e58d4e9247 0x1d92491c9230f7a 0x261c15c4d4f833e 0x1f840a1819b038e) (w 0x354c49187c9147e 0x355e14c8d510fd2 0x1e144da8b3b0fa9 0x2bac2d082630c56)))))) (q (q (q (q (q (w 0x16ec3f287dd0d12 0x1a046ab87bd0b8a 0x52c3f08143028e 0x1fa449187c91aa6) (w 0x2acc6a5462b9aa2 0x355e57787a09a97 0x1f2454580ed0686 0x35666a887e91246)) (q (w 0x28fc38285a70359 0x2d0e5a187e48b4f 0x356e37886ef0faa 0x35646a586630b4e) (w 0xa646a98a3f00b2 0x1fa449187c91516 0xea22d3c62b1aa2 0x66c0e689871ab6))) (q (q (w 0xdd451f862b0b4e 0x1fa46a989230f92 0xa643f081431aa2 0x18ae18f8a168b4f) (w 0x1f22491c06b0379 0xde41b787e9150a 0x135c26f87d486f3 0x28f428d852d0fa2)) (q (w 0x1f2454587e91476 0x2a163d0834b19ba 0xbcc43a80bd01c6 0x2acc3338a849aa3) (w 0x78c1bc82010426 0x5c4072802b0f42 0x21d40cf8d510eca 0x1f840a182eb14ea)))) (q (q (q (w 0xde617985a70532 0x2a160b8802b03bd 0xde6063896906f1 0x35243e4827f1431) (w 0x2a143b2804f03c2 0x51c07680bb05c6 0x1a1417985a70296 0x1a8c3ee869f0fd2)) (q (w 0xb8e1bc86a50fa2 0x125c3ea85250ab1 0x1f9413f864508de 0x16842eb85f50bee) (w 0x28660a581471666 0x1fa434285a702e6 0x1f7435287d10d3e 0x23b2542c3790d46))) (q (q (w 0x2a1415c898706e6 0xbcc14c87e10286 0xb8e17183790cc2 0xb8c542c9d50f91) (w 0x1a7c35287e90fa2 0x128465542e386f2 0x32ae0a5814906f3 0x50c6a4c9891aad)) (q (w 0x4426a8c0f90fc2 0xb9c18e819f017e 0x5ac54388ef0402 0x354415d82b70cc6) (w 0xbcc14c87e10286 0x1fa434f84c305c6 0x1fa434f8c4f13aa 0x2a1e179829913aa))))) (q (q (q (q (w 0x8ec3b2817103b5 0x66c53a82e70216 0x1a9417988d90b4e 0x352415b4c4f8532) (w 0x3b4085876502e2 0xbcc46c87e10286 0x1f4462782990d4a 0x1e826a4c2e3150e)) (q (w 0x354615b8cdd1312 0xb8c3f0814302e2 0x352443a834b189e 0x2a1c3e886a505e6) (w 0x8040b58d509aa7 0x1d9425680c5062a 0x352443a834b1aa6 0x1f4435288d9189e))) (q (q (w 0xa643f08143150e 0x353a18ac2e305e6 0xc7443a82e7017e 0x5c40b5820106de) (w 0xaec15b86610cc6 0xa643f08143130e 0xc543e482e305e6 0x1f7450c87e8950f)) (q (w 0x348c51f87d10d0a 0xdcc0cd8c4f05ce 0x345c18a87c9150e 0x169c14c82f305c6) (w 0xd0c4eb87a085c7 0xc7c34f87e9062b 0x2a1414c86610576 0x1a943e8869f0fd2)))) (q (q (q (w 0x10242c58a429433 0x1e1424d80a90c8a 0x97c03083cd0fca 0x2bac0de85a304c2) (w 0x1ef40a58145028e 0x162c18a87c88b17 0xc5618f82e30b4e 0xdec3f485391101)) (q (w 0x1322440c68b0696 0x290e34586eb0a36 0x1e143f2849b081d 0x18403582610776) (w 0x51408c8aeb0b02 0x125c3224a858296 0x175c2ec87e5150f 0x69c11c87dd1706))) (q (q (w 0x2a143e4837305ce 0x29cc2d3814509be 0x9c3ea87d901da 0x434085876514e2) (w 0xa6450c8a750fa2 0x2852542c2e30f7a 0x162c3e44a15834e 0x2bac12685a714e6)) (q (w 0x1ef4542868b1432 0x162e14c82bd05c6 0x1b1c4d486290fc9 0x50c4da87d50a1a) (w 0x1fa24d4c24d0fc2 0xd0c3d089a9062a 0xaec15e831f0b16 0x2bac126829914e6))))))))) (q (q (q (q (q (q (q (q (w 0x5140de806b0f0a 0xb8c3de814b0b42 0x2a1434581471432 0x290a18ac2430482) (w 0x198c65587e90942 0xa645398241062a 0x1a2c50c8a7501da 0x22041734315950a)) (q (w 0x69c18a87dc8b17 0x29d407682990b16 0x352a18aca851432 0x19943e487e90c56) (w 0x16bc1b9837b00b6 0x29cc53a82e70b6a 0x169c14c86a3034e 0x29d44d9831486f7))) (q (q (w 0x102424d87e48b17 0xeec1e685f70f0a 0x168c2d0806100d6 0x51c25081bd097e) (w 0x1f44344814b028a 0x162c34f86a50fd2 0xc54063837b0fba 0xc5617187bd0b4e)) (q (w 0x19143ec85d70afd 0x1e14308849b142a 0x934130825f0fca 0x1a8c0a5814515d6) (w 0xdea2c5c7dd06f7 0x1f2417187bd0b4e 0x1f221bdc31505e2 0xb8c3de82f11aaa)))) (q (q (q (w 0xf543a887768c57 0x168c2d084530c12 0x52c00081470d92 0x6315868903d2) (w 0x7a618a837b0fba 0x1034440c4df0df1 0x17d43c2849b0c92 0x93412f8061079a)) (q (w 0x2bac0de85a30b42 0x1a240a58145028e 0x18ac3f281e90f92 0xbc43e8837b0fba) (w 0x169c17187bd062a 0x197c35487e883d3 0x103427084a10dda 0x1f943c2849b0c92))) (q (q (w 0x97c03083cd0bea 0x168c2d0824d04c2 0x5240a38aeb037a 0x1a2c261814b028a) (w 0xb8c3de85a706f7 0xc5417887c903d2 0xc5417887c90b16 0x7a617187bd0b4e)) (q (w 0xc5630683790fd1 0x2d0a1bcc14b0292 0x1f546a586ef0d02 0xdd44da80590752) (w 0x2bac1268299147e 0x51c0de806b0f0a 0xbc417187bd028a 0x50c0f487e1130e))))) (q (q (q (q (w 0x1fa43458caa8b17 0x13222c5c58b0c57 0x27543f448bd917a 0x1f7424d86450c1a) (w 0x1f24130837b0fca 0x2bac12685a70b16 0x51c0de806b0f0a 0x26a617187bd028a)) (q (w 0x1f7424d83150c89 0x1f24130837b0fca 0x9342d3814b0292 0x6f4035878515d6) (w 0xb8c3de8145028e 0x2a2c31543158d16 0x1fa218ac9a9062a 0x1a2c2c58a8b1956))) (q (q (w 0x146c4e687e88b17 0x128432f84c50d52 0x16b42d783cd07c6 0x17b42b9820106f2) (w 0x1f943ee86a31666 0x162c3e4826106f6 0x52434583150bae 0x169c0a587e10286)) (q (w 0xb8c3de8aeb03d2 0xc562b98b9a8293 0x443a8bf105cd 0x1fa447783150fba) (w 0x1f840a186a90bda 0x1a9417181e90532 0x175c59981490fa2 0x2cac08687648003)))) (q (q (q (w 0x80433f836f095a 0x2c44559821d0b0e 0x9843e482f1130e 0x2ccc34080010fca) (w 0xa643f081430d4e 0xb8c3de8aeb03d2 0x175c0a487d10d4a 0x2cac0868d4a8003)) (q (w 0x87418ac20106de 0xbc435282991622 0x50c0f487e1130e 0xdee3408b3286f3) (w 0x10342b1853f1785 0x1f5426f81391076 0x13e419787a10a0e 0x2ccc2f586c10d86))) (q (q (w 0x1f2413087e50936 0x175c000837b06f2 0x2bac2d387e10286 0x6f4035878500c2) (w 0xb8c3de8145028e 0x2202000c1490fa2 0xde62b98bed1736 0xde43ee86890b41)) (q (w 0x126c32586450bea 0x51c3e482610fca 0xc521bcc24d0296 0xbc44c38b1102f2) (w 0x1f840a1868106f2 0xb8c3de85a70532 0x103a0a1c6a503d2 0x1f541dd849909be)))))) (q (q (q (q (q (w 0x50c3ec80270b02 0x1e140a487d10002 0x2bac0de806100d6 0x169c0a58145028e) (w 0xaf2000c2e30f7a 0x1a3461d41438cfa 0x295a000c0010f8a 0x2e620a2c1730b92)) (q (w 0x5ac0ed41478ae6 0x52e33a84dc8293 0xf3455f41e98dd6 0xc5628d845a85c7) (w 0xde635485250da1 0x227a1bdc061190d 0x3b426e45878a0e 0x1a0419d8d208b17))) (q (q (w 0xdc450e45a785ee 0x18ae63d8a6f130e 0x33d23b2c3751211 0x5b40f147858c26) (w 0x1ef614f82e68f43 0x600089a70f81 0x15623e0c6a31429 0x1f2628d87c588de)) (q (w 0x19ec2638a291179 0x1a8c17282e701da 0x141c4e347d18a4a 0x1f662a285648fab) (w 0xb3a3eec5731161 0x1a3449947e18d1a 0x1fa635386e48fcb 0x2c9a43ac5d70c81)))) (q (q (q (w 0x33ba440c1390932 0x10f469348b1888a 0x269e26f8cb89213 0x4aa46cc6a511b1) (w 0x16f43ee412b8272 0x26a62878b7a8fbb 0x5121d1c4df0745 0xbc453341458d02)) (q (w 0x210e00288429367 0x2f8a4dac69b17cd 0x1a4c59149cd8856 0x18ae377862a942b) (w 0x24ba50cc68b1a49 0x97460c492f840a 0x27a634f89e8943b 0x22f2514c6991a3d))) (q (q (w 0x1a6c5af48bd8d22 0x1f4634587d094af 0x3a6074800701d5 0x3ae2d8866d0b69) (w 0xde22d8c68f1209 0x1c442143798d22 0x210e20c89b48b6b 0x2f1204cc42b0131)) (q (w 0x2ec4fc49058a1e 0x27e60ae88ba936b 0x1a9426c890d1551 0x14142084a6793f6) (w 0x15bc49a4a6f89f6 0x2cc5bb8924926b 0xabc15582290606 0xa3c49982cf0376))))) (q (q (q (q (w 0x2496000818d0d2e 0x24940dd82070555 0xce2492c18d051e 0xaba06ec0e101ba) (w 0x1940de4a7582c6 0x46444a85831e 0x2bae0c682ce957f 0x2bea591c4970acd)) (q (w 0x129c25486d10e12 0xb2a57dc0010caa 0x1682599c303060a 0x8ac114897d92fa) (w 0x2d7e07f81169687 0x12f25bdc85f1761 0x10c0cb4b998cb2 0x2f1607984c89763))) (q (q (w 0x13725f1c5db0af9 0x12ea5f3c69d0956 0x1c2455f841109fe 0xa5c1674bf18002) (w 0x25ac25d4c3b8206 0x8c57c4c4f8a1e 0x425e84bb0d8a 0x31ee102816895f3)) (q (w 0x2142644c0ff1451 0x209a655c52d0a4e 0x3aa65cc6870d1a 0x1a3440d4cef8c32) (w 0x17642c14cf58d16 0x347e4d087ae8b07 0x1a6c2db85d113e1 0x2c00a878693e3)))) (q (q (q (w 0x1372690c79b0022 0x159a692c69d0a8a 0x3262693c4930a2e 0x28fa64cc6550c9e) (w 0x20626a4c2f50342 0x176455b87cf0972 0xcb4362481982ba 0x16402e84d49a97)) (q (w 0x13c02984d49a9f 0x10c42ee88d69aa3 0x354e00085810afe 0x355635083df13ed) (w 0x30be002806f185d 0x355e357852f0da1 0x22f607c85391179 0x356607c85310991))) (q (q (w 0xf5a6adc8970da5 0x3643848d5d8ea6 0x2c1408c8115008a 0x3e425088a50002) (w 0x14bc29a88d69abf 0xa444434d618002 0x1254245800a910f 0x283e0008a0e9ac7)) (q (w 0x2b0a41cc0011071 0x437e4ac38002 0xe00080028dfb 0x1c2255cc0011571) (w 0x438147098002 0x1c1e00087068e07 0x1cd2399c0010e65 0x439747358002))))))) (q (q (q (q (q (q (w 0x1c0600087008e5f 0x7b2395c0010e55 0x45c241ed8002 0x2c060008b00970b) (w 0x2f4a46bc00111ad 0x45974bd38002 0x2b360008acc965f 0x2b92624c0011891)) (q (w 0x46974ae58002 0x20a600088289a5f 0x267a000c0011a69 0x1804433499f8ca2) (w 0x16ec0a34d358bfa 0x35963838732828f 0x359e30387030eed 0x35a65b3825b11ad))) (q (q (w 0xbaa082c1050991 0x16f42d74d6b8b2e 0x1fd26b6c5730342 0x1c326b7c84902ba) (w 0x65a6b8c06d0dfa 0x1eb20cbc72f0e4e 0x215c00a800b0022 0x35d638484109ae7)) (q (w 0x2632502ca011409 0x35de28384c10552 0x16826bcc1370759 0x135a6bdc2cf0cb6) (w 0x35f625686a50216 0x76a6bfc15d055d 0x21a26c0c1e1005a 0x25d26c1c6870d12)))) (q (q (q (w 0x85c1d64975829e 0x8c44994d85843e 0x13fc69788d71196 0x361e19983250a1e) (w 0x17f4368844d0c5d 0x362e07c81149b13 0x25c26c6c0f50e05 0x8ac3034d8f85e6)) (q (w 0x276c0cd893e8c0f 0x37c4e3493f85ca 0x23bc37540df8a22 0x34263518d089b23) (w 0x34fe34885391a7d 0x21326c9c1a10b6d 0x170c6caccbb113e 0x25826cbc5d30ba2))) (q (q (w 0x365e6cb87fd02ba 0x41c147818505a5 0x151441185af109a 0x21b42e183750dba) (w 0x126424b8a3b0512 0x13e42b2856b0a36 0x7ec2e881f51b2e 0x36c1cc834b0ba6)) (q (w 0x2ca42b542d3872e 0xe5c06d83990932 0x174424b86408dbb 0x19842d74b298b9e) (w 0xeec2c8858d0386 0x1b745948289097e 0x36c65d884d0942 0x7ec2e881f50b76))))) (q (q (q (q (w 0x217c1cc85d30b9e 0x36c44f42d385a6 0x36660c285b68dbb 0x12f26b6c6a31ad9) (w 0x16ec6ca4d9b8a0e 0x36c2838d9710be 0x10642e882d31ae6 0xb4e2e98423083e)) (q (w 0xdd44368cab1921 0x208a6cac4c30696 0xd2c6ca8d97913a 0x1e6c141886a9b2b) (w 0x367e51e886c9b3b 0x16b40e183ed0b21 0x174c2e785d10b5e 0x70c1f680ea9b43))) (q (q (w 0x3684330858f0b1a 0x36862e985cf0ba2 0x5540ae859110bd 0x16b40c283ed0376) (w 0x174c2e785d10b5e 0x368c3518d969b47 0x174c2e88cbb109a 0x20644354d978696)) (q (w 0x365c2dd85bf16f6 0x108c20f84190ffa 0xdd42a785669b2f 0x369644f882309f2) (w 0x18d406d889d08de 0x21342ec8d9510ae 0x36844358cbb16f6 0x9346cb827f0b86)))) (q (q (q (w 0x108c20f84190ba2 0xb4c1cb834b0ba6 0x1a8c55542d38732 0x36562dc85ae9557) (w 0x17442d7805d0b59 0x281c2db4d978ba6 0x281e2e985d10352 0xf9c6d0c8a71099)) (q (w 0x237c15c4da7879a 0x6ec07f815516e2 0x7344f087fd0592 0x9346d385b7030a) (w 0x108c20f84190ba2 0x208c6cb834b0ba6 0xce436148df940e 0x12fc0ac89eb0af6))) (q (q (w 0x1a04063873d16f6 0x7415c82b70e06 0x197414a829702aa 0xb2c0dd81bf0cae) (w 0x9340c281cd0ffa 0x2044211841f0832 0x16da6d3c8230d1a 0x281c46f8da707ee)) (q (w 0x174c2e8803f1b2e 0x368246fc8110696 0x1d12503c3cd07be 0x2acc15d867f017a) (w 0x6aa6d3c5d30baa 0x174450385b7039a 0x281e16185d303f6 0x16b41e68cbb1b41)))))) (q (q (q (q (q (w 0x237c2e985d1140e 0xb4c1c8838d0706 0x368626f8b70940f 0x28ec296853910ae) (w 0x36a6211841f0832 0x146c29c84d716e1 0x36ae211841f0832 0x15a426983f50b5d)) (q (w 0x36ac42b8b7105be 0x28ec28d852d0a72 0x208c1ba886d1b52 0x237c6d38667140e) (w 0x107c20c85d10706 0xe441a585d30846 0x20441c68399072e 0x27ac3db48df85a6))) (q (q (w 0xf5a503c0c701c6 0x34f427387590ea2 0x232c50c8453189e 0x1aa4250859901fe) (w 0x12845038745007e 0x208c426886d018e 0x1a8434d8ab30576 0xd2c46f86610d46)) (q (w 0xb4c408838d0722 0xa343468cc891bf 0x204446f82991046 0x19c455942d385a6) (w 0x63416548df8cc2 0x36a60c681be940f 0x1a24503c28f140d 0x213444e8da49b57)))) (q (q (q (w 0xd2c211841f09be 0x141c63c4da581b6 0x36946d7cd731b5b 0x106420f84230802) (w 0x9f413f8d2110d6 0x107c2118399072e 0x329c4354da58832 0x14b42fb8b7110ae)) (q (w 0x21e44658a3d0a36 0xe641cb834b1b63 0x1a2420c841f0846 0x21b46d9c2d310ca) (w 0x1ff4503882306ea 0x2194344834b1b4a 0x3dc1644a0785a6 0x208c6dac18d1b4b))) (q (q (w 0xd2c6d9886d06ea 0x36726d9c2d310ca 0x36cc3fe4db780d6 0x224e35488929b67) (w 0x21b41ba8ad31045 0x21ac15b80c71126 0x20446d9827f03a2 0xe341c8834b140e)) (q (w 0x281e16988650d12 0x1ff40e889b1056d 0xd2c6678db51022 0x2194344838d0722) (w 0xdd441180f705a6 0x36ce2968d7283a3 0x21ac28d863d0ad2 0xe5c1a5889310f2))))) (q (q (q (q (w 0x106420f84230732 0x281c16988650d12 0x15fa0e8c1d110da 0x2b940aa88c50bc2) (w 0x464030806703be 0x9f413f8d2110d6 0x196c3fe8185032a 0x2b446da82c91022)) (q (w 0xdd441180f7199e 0xe441a581ff03f6 0x1a2420c841f0846 0x7460e882d310ca) (w 0xd2c0e88db110d9 0x107c2118399072e 0xb4c43286890832 0xb4e2998a0e83a3))) (q (q (w 0x35ca1ccc6d310f2 0x19042378b291676 0x108c20f85cf0ba2 0x208a31ec5c50832) (w 0x31c5b68a079842 0x55401d85070982 0x35cc2c6858f0776 0x18f4379863b073a)) (q (w 0x174c2e781f5049a 0x1064211841f0ffa 0x12fc06d88108c7b 0x36c64fd87449843) (w 0x35ca6dcc0db022d 0x1904594846f126e 0x107c20c85d10b8a 0x208a6ddc5cf0846)))) (q (q (q (w 0x36f60c2818d05ce 0x17543718dbb10d9 0xeec2604dbb8ba2 0x6ec0aa82a90b22) (w 0x21b428388a31b7a 0x1bbc31d83a11ae6 0x1a044088dbb0de6 0x93431e86610cd2)) (q (w 0x173c211841f0832 0x12ea31ec7fd03a2 0x1b126bbc5071aee 0x128c35584bd0552) (w 0x11dc2388d77125a 0x141c375851b0aaa 0x1cc237acd730dea 0x11fc067876109ce))) (q (q (w 0x1134022865917e2 0x16942d086d10bbe 0x17dc53f86a90c66 0x1bd42a886f110da) (w 0x107c20c85d10baa 0x56c344886b0846 0x36f440881bb037e 0x93433086690d02)) (q (w 0xa2404b87fd03a2 0x7ec0fa885f0c7a 0x17e45f446f58742 0x16842d1870917d3) (w 0x19425f8659094a 0x20426bbc68911ca 0x35dc06380db056e 0x16541dd886b0ffa)))))))) (q (q (q (q (q (q (q (w 0x6ec0df8155003a 0x35de3fe85d30b9e 0x23945b8810d1b61 0xfbc1fe83c701b6) (w 0x7d42c48b111022 0xeec211841f0832 0x1a94472884c87fb 0x2db414c80c71b7a)) (q (w 0xeec1fe858f0076 0xb942e985cf03ea 0x6143fe818d1046 0x21342fb88bc87fb) (w 0x36f451f86a510da 0x208c0fa817d0532 0x16260c287fd031a 0xb926d8cb6108fd))) (q (q (w 0x246c3db4dbb93de 0x319c6de8129051a 0xcc4088dbb0d4a 0x7fc2c4803702f6) (w 0x63441182e50846 0xff42ca81850ffa 0x21ac2e985cf036a 0x36e440840378ffa)) (q (w 0xdc0e081551622 0x63441182e501da 0x93437a8d77030a 0x1ff442f863d03a2) (w 0xde1d283a1073a 0x1a242fb86a91669 0x1b9c34e854c87fb 0xff443685898dc6)))) (q (q (q (w 0x108c20f85d10baa 0x320441143fd8aa2 0x1a7c28d86f5909a 0x213248dc6e70d3a) (w 0x21b4371869d0dba 0x1b141a186a91022 0x17442ea84f90a32 0xeac18f84230832)) (q (w 0x175448d86e28dbb 0x3414368491b8ba2 0x21b42fb86a90c66 0x215c09e86dd1236) (w 0x24b21fec68907fa 0x355c25d86dd8046 0x17dc34484a1113e 0x15a42b384f91b42))) (q (q (w 0x177c237851b089a 0x1aa453f86330da2 0x106448d886d0bee 0x21ac3448423083e) (w 0x169403283d498cf 0x235c3a88189037e 0xc0c238851f17e6 0x18cc36885df0bc2)) (q (w 0x224c53f88a306f2 0xde634485f70d52 0x11dc25d802317e1 0x227c0c68c3b0212) (w 0x29242aa84a10d2a 0x1a7c28d884d1046 0x21b437186e70d3a 0x319c6b9850706f2))))) (q (q (q (q (w 0x175412683fd073e 0x108c20f84190ba2 0x7ec0fa828903a2 0x1ff442f863d10d6) (w 0x235a01bc689006e 0x63464441098bc2 0x146c426882306f3 0x1b8c373869d0d3e)) (q (w 0x17542e881d10ffa 0x57415c881087fb 0x208c0c681bb02aa 0x18f633086710d3e) (w 0x18f437584c30a99 0x934211841f0de2 0x17440e887fd073a 0xff41d080370baa))) (q (q (w 0x2e0c0ae8811004e 0x1bbc43585d90aee 0x106420f86f11ae6 0x1ff401b83fd0846) (w 0x18f61b482c887fb 0x1a946de828d132d 0x2d940dd89251046 0x934013881102ba)) (q (w 0x1ff42b7857703a2 0x106420f842316e2 0xf342d84695806e 0x126443585cd081a) (w 0x184035879b0506 0xdc2bb87fd0b32 0x36f2492c3fd10da 0x208a524c6a50532)))) (q (q (q (w 0x5744088a491b52 0x2492524c1c1037e 0x215c524892589be 0x1ff40e8824d0d2a) (w 0x106420f842316e2 0xbc44084695806e 0x36a40e0882302ba 0xdc3fe824d124a)) (q (w 0x18cc1e68c86924b 0x21ac2e685f70b62 0x184035879b0506 0x57449a83bb0382) (w 0x24946b980271022 0x1ff42bb8599049a 0x108c5b883fd10da 0x1a5401b8419083e))) (q (q (w 0xb9c64a82e88d2b 0x292603581be924b 0x17646db4c67831a 0xdc1268b830382) (w 0x27743db4c818ffa 0xae415e8343018e 0x325417349dd82aa 0x2772643c2991656)) (q (w 0x237c0c049dd8532 0x19844ee8c809913 0x16640e881fb190e 0x1b3c16449dd8d2a) (w 0x6341bc80ff0612 0x21b43fe89dd1046 0x277601b869507fa 0xd0c45185110f6d)))))) (q (q (q (q (q (w 0x3b45274c95863e 0x9340dd818505ca 0x1a541fe886d03a2 0x20443fe803702ba) (w 0x20440ae8a0713ba 0x1ff401b824d13ba 0x1ff40ae8c808d2b 0x1e446ce49dd806e)) (q (w 0xbc44118c67031a 0x21b434a89dd1022 0x9343fe803707fa 0x36c6c384c0806f) (w 0x217c2c883bb1112 0x29fc31984750bb2 0xff634b85cf0bee 0x28a4263859d0c61))) (q (q (w 0x21345bd80ff0bb2 0x198434e851b0b1e 0xff443686e30dce 0x73c17b88231022) (w 0x93417a83a103ae 0x174c2e785d10baa 0x107c13e8d2103a2 0x9fc43584190846)) (q (w 0x1bc46d743fd806e 0x107c13e8d211236 0x9fc43584190846 0x213234ac1d1006e) (w 0x11f442b84df117a 0x14623c8c5f70c66 0x215c2b085690276 0x18cc28d846f08fa)))) (q (q (q (w 0x17dc211841908b6 0x1a5443687910d52 0x9f4690827f10d6 0xdc20c8423083e) (w 0x36c5dc4791849a 0x217c0a2881113bb 0x116c3698a7f0bb2 0x1aa42fb868f0b9e)) (q (w 0x1e441ce886d10d6 0xdc13f83fd0d2a 0x25cc6914037849a 0x6fc0e0818502ba) (w 0xff634d86e2828b 0x32ec4268a1b1045 0x21941fe886d0ba6 0x17542e881d1006e))) (q (q (w 0x146c25084c48d2b 0xa2424c813d0ad2 0x16bc2d681a1079a 0x7d459486950d46) (w 0x32ec426868b03f6 0xdc43285d10ba6 0x16b41e689408d2b 0x7441fe886d0d46)) (q (w 0x174c65d884d0baa 0x1e4601b88650ba2 0x131c0c283cd01d5 0x1e4441180ff1452) (w 0x213434a8d730a4a 0x107c21185d31976 0x21941fe886d0832 0x17542e881d1006e))))) (q (q (q (q (w 0x1a8c37f88228d2b 0x1e4607585ad030a 0x2caa4a0c86d0ba6 0x368c50c881101da) (w 0x1a8c2d781a10ffa 0x32ec42688a71046 0x7442e9824d079a 0x1e4401b88650ba2)) (q (w 0xff443685d30d2a 0x17440e8803710ca 0x61437f46958baa 0x25ce01388108f23) (w 0x250a503c7091ab9 0x286c4264a4f89f2 0xff443683df18cf 0x17440e8803710ca))) (q (q (w 0x16da640c8230baa 0x174c2e886a10f22 0x21941fe886d18ce 0x17542e881d1006e) (w 0x2b523c8cc811046 0x21942e985d10d42 0xc7c59e4ad5806e 0x2044178897118cf)) (q (w 0x32060dd893d02aa 0x1f4417888191021 0x21b41268c81030a 0x74401b886507fa) (w 0x26923e8c5d50ba2 0x1a8c2db82ef079a 0x204463a8b2a934b 0x19a44d28185127a)))) (q (q (q (w 0x1ff44358b7b0fa2 0x9342e185bf0b76 0x174c211841f0832 0x21b429286870d46) (w 0x74401b886507fa 0x20423e8c5d50ba2 0x2dec01389a5927a 0x6140e687fd0b76)) (q (w 0x9343e88b7115aa 0x2194211841f0832 0x319c1d547d1806e 0x2dec49e881105e2) (w 0x16fc2dd813d10d6 0x1ff40df806b0f36 0x10641268185039a 0xff44368423083e))) (q (q (w 0x17440e8803710ca 0x2b563e888570baa 0x3f457d85db149d 0x2d9428d84c7098a) (w 0x21345bd85690ad6 0xf7c2dd83f707ea 0xf34211841f0832 0x21ac144813d0d0e)) (q (w 0x215c0fd81f5049a 0x174c56a85b70fa2 0x21941fe886d0d46 0x17542e881d1006e) (w 0xdc43285bf0ffa 0x1a542e187910d2a 0x21321fac03710ca 0xf3407683df1432))))))) (q (q (q (q (q (q (w 0x174c2e885b705ca 0x1a8c1fa81d10742 0x2e12262c03710ca 0x39422787b70a22) (w 0x17643a286350c62 0xadc59580c70176 0x16ec5bd893d1022 0x6ec032801d02aa)) (q (w 0x7340d487fd037e 0x93435184c5030a 0x18ec43583a1073a 0xfd40e8803710ca) (w 0x131620c841f0846 0x176e27f85071b61 0x18d4318844f1306 0x2dec34ac5d91352))) (q (q (w 0x1e4620f84190846 0x1e423e8c185177d 0x57440882b7018e 0x10642118b7b02aa) (w 0x22944264a4f883e 0x2af41e683df096e 0x2ad446f84f90b6e 0x35415b87b70302)) (q (w 0x25e44088791018e 0x2dec52781bb030a 0x174c2e8824d0b76 0x21ac1d283a1073a) (w 0x107c211803710ca 0x1ff426288230832 0x7ec0fa8289012e 0x21942e183f50c76)))) (q (q (q (w 0x229c41143a5806e 0x16bc07586a3079a 0x174c1d28cbb109a 0x131601b88650ba2) (w 0x2dec0c082b91349 0x107c21181f5049a 0xfd41d0839d0832 0x143388661030a)) (q (w 0xdc43286a30356 0x1e463fe84c503f6 0x5f41dd8ce90575 0x143c8858f0b1a) (w 0x198433886a30356 0xe742e781fb03ea 0x32ec42683f50742 0x21942e885d3074a))) (q (q (w 0x163a3c8c4c5006e 0xa34334899702aa 0x2cac1748811114f 0x21342e78a1901da) (w 0x17442d683cd1976 0x31c34a49a58ba6 0x204414182b710d6 0x1ac0aa815d0f36)) (q (w 0x26945bd81450376 0x6143c88d970356 0x7ec12687fd098a 0x7441fa83a1073a) (w 0x108c01b8865074a 0x26f20a2c419083e 0x6841e6882301fe 0x1a2c2d785ad030a))))) (q (q (q (q (w 0x17442e98cbb109a 0x1a6c50d886c83a3 0x5140e886a31046 0x174c1d28cbb109a) (w 0xde01b88650ba2 0xee2c7803b0b19 0x6aa0a2c51b10f5 0x170c143439d80b2)) (q (w 0xdc0fd81f50b7e 0x1bb44ea886c874b 0x17442e7849d0c82 0xdc1428833050e) (w 0x21321fac1fb03ea 0xfd61fa84c587be 0x127432086ed1281 0xa1414385d10b9e))) (q (q (w 0xfd40fd81f5006e 0x1a5655c84ba87eb 0x213429281070db1 0x1a8c350886d1046) (w 0x174c2e885ad1a52 0xdc41983f510ae 0x250612689208f23 0x21b44d2c0371066)) (q (w 0x13141e68884949f 0xe941fa88570f22 0x13162268d7487eb 0x1e4601b896d1065) (w 0x7ec42f88c50b1d 0x2b562e985cf03fe 0x2aae2e985d11555 0x22924cfc99f0595)))) (q (q (q (w 0x1baa57dc0ff1626 0xd2c1ab886d0d36 0x20cc4b685d10baa 0x34044364b65806e) (w 0x9342e885d5134a 0x208c01b88330d46 0xd5c4714b6596ca 0x1caa471c69b10da)) (q (w 0x6646a987250416 0x17f42ff86530d5e 0x2e4c36b88c9008e 0xd5c4cf86d919e2) (w 0x146c0d88599049a 0x16f442f868d16ca 0xdc41985c110d6 0x93458c46d987ea))) (q (q (w 0x267a464c0371066 0x364a4cfc86d06ae 0x2dee2e985d10d46 0x3ac4f886d910d9) (w 0x7fc3f185d103ea 0xfd45bd88230ba6 0x34a4342899e8db3 0x1b640c281cd0b5a)) (q (w 0x174c2e88b7b1046 0x146c1fa80371066 0x16ac0e846d996ca 0x16ae1fa86d9074a) (w 0x1a642d588e30b5d 0xf7c555884d1046 0x146c36c83cd074a 0x174c2e883f516ca)))))) (q (q (q (q (q (w 0x239a1d2c0371066 0x73c15f43f5849a 0x3fc08a80c70576 0xd5441145ab863e) (w 0x21b43f1c69f0db3 0xe2401b8833134a 0x238e01b8833049a 0x2b024cfc4f90975)) (q (w 0x36c26049f181b6 0x18fc31a886a96cb 0x20ca31fc24d08de 0x19025bdc0370656) (w 0x2e4e2e785d112b6 0x17442ea85450dd5 0x9345bd838a98cf 0x1d125bdc0371066))) (q (q (w 0x4043844c7582e2 0x113c52181050822 0x19543558025085e 0x2e0c36386350c62) (w 0x21ac2ec8b39144e 0x1bac28d854d0dda 0x107c2e885d50dc6 0x2134471824d0846)) (q (w 0xe9443286890ade 0xdc419824d1a06 0xdc68688328203 0x320614c82e6820b) (w 0x414678882305e6 0x20cc126810110da 0x2dec40888e3006e 0x217c3408ad48203)))) (q (q (q (w 0xdc4ea8832820b 0xdf40838a4295ab 0x7ec2e885d51046 0x33a6436803703fe) (w 0x33a417988d305cd 0x93433484a115aa 0x2b5640880371066 0xbcc14c89cf05d5)) (q (w 0x33a60108164939f 0x208c2d5828d1079 0x21340808ad5139e 0x41447180371066) (w 0x15fa080cb7b1022 0x77a2d5c20b041e 0xbcc14c88d918ea 0xbcc14c82eb0216))) (q (q (w 0x204447188c91046 0x2fd2080c10116f6 0x2c6441149cf8532 0x40403081d5139e) (w 0x9344718b7b1022 0x344a080c0371066 0x7562e885d50d3a 0xb9a471c23511ad)) (q (w 0xa4c56146698cd2 0xd7446549cf8522 0x2fd61ae8a3a95ab 0x2dcc48a4c758a36) (w 0x1d4a48ac68f031a 0x20425b9c3d50e12 0x23942c780db099a 0x174c2e784190796))))) (q (q (q (w 0xcb446b48e58776 0xd2c07682ee99e3 0x20cc12688d29a07 0x1bb432048d3806e) (w 0x34162e785d1093a 0x2f3a686c20b0715 0x234c3758d138a36 0x175446488230d3e)) (q (w 0x21b468288570ba2 0x4041428287134a 0x40601b81fb03ea 0x17442ea88d30b11) (w 0x107e2a88423083e 0xb9c14c894f1021 0xd2c419824d0d3e 0x7ec14381d70f22))) (q (q (w 0x40420f863b03ea 0x1e4441986d9006e 0x1c6c397441f806e 0x13fc360442382ca) (w 0x1d8439885898d56 0x18d42148c4b08fe 0x21942b7824d0afa 0x217c36cc5d9074a)) (w 0xe9443286890b92 0x21ac1458287012e 0xdc0fd81f50c76 0x80c41f0202))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224853684822022),(1,216055242866692),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,1026920227353051177),(23,1044953874766020741),(27,15772164273),(29,604186074354943536044875022504),(43,13825794191),(76,6778658893),(110,95507501207548605684162565),(111,4026966045),(116,12080873621),(117,1071984270166769830),(128,1157565307738792102),(130,1058473467928977508),(132,34156176199688195385278510),(149,8301958157414907936913),(150,68010194790009567702106260),(161,9002961468658854166676),(162,14966317111),(163,1108016365720871127),(164,70124486754715918436475046),(165,9261373532570748764310),(178,10773132750418941878276),(179,10773348923201055662084),(180,10773348927599370608644),(190,810742502202318980),(191,1026919682631073957),(192,1026915284316102788),(193,1026919682631049348),(203,17531416839961858464342022),(204,10847144907794660253702),(213,819750800968704134),(214,1035923583082487942),(215,1035927981531652230),(232,1108014716520554665),(233,73751411787513494880026761),(234,1153061708111814871),(244,631423777755100336306609701014),(246,220455974060076),(268,9002839869819446468756),(269,810740302977540228),(279,531454995955310607),(281,77380144655277889508679840),(287,1144046262788145329),(347,846777897163456660),(352,828761848849604741),(355,2324537473809313357832),(356,34088551759894),(360,819740900598718518),(361,38387490413871833339609132),(366,9113538349759926034580),(369,9076766473643772076103),(370,855785096552431766),(374,434198),(388,495452590638030889),(394,1004372544080191591),(396,9076897086833086128283),(397,67077793030189),(440,9408893426020367302818),(444,463922444504588329),(445,1044943978355105801),(448,5152209941009064983914102859874464),(460,314473646569880349956882513964),(462,819750800968704151),(465,8302025743298712838329),(466,15772475569),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(485,125358017388676),(493,9076870068535266394319),(500,1035945575865442438),(506,97315302416439),(510,9445881521099197178046),(520,224306412503116),(522,923326993851793540),(525,932334193106534532),(528,986377388634980484),(529,17531343052985563626119172),(530,119860593524899),(556,38387453479846891496267846),(557,572024230469492830),(559,1153061706366836926),(600,119861130453138),(610,28715308994614063085436932),(611,51682885550102),(614,1103494072113733764),(618,999917878962077846),(621,123709488226454),(627,6376087572),(696,222108194734179),(698,15436906723),(705,508962289807294500),(707,6510272532),(708,884827),(709,9076798001593970114583),(712,1062977070777794724),(715,1071984270166614182),(723,1031430430090764457),(725,55531914371117),(728,572019281996062790),(730,8523422683936004055175),(749,418879300801495056),(760,131957301805228),(761,130307430383788),(771,13503521126143398363185),(782,1144046262788341966),(783,1080995317645164718),(784,1144046262788145326),(785,1144045712428351662),(789,631422266450121243997699850400),(798,69822679662614),(799,1157554310877683820),(820,9076901570639759335590),(842,3394552232119497703428),(860,139654822838458),(875,69826371108926),(876,71030922581248442410729488),(878,3689754181594427990037),(883,1153061708313116862),(884,1080949679992750100),(890,129206979051614),(894,213856219611140),(895,8523276326),(896,213858904293420),(897,218254266122244),(898,9445602263833815408807),(899,222652312633348),(900,224851335888900),(901,7748447747163028619411),(904,3318025),(905,3350793),(906,3318029),(909,3252517),(910,3285285),(912,3350821),(913,3186983),(915,3252519),(917,216057927548972),(918,213861052039244),(919,217707194990636),(920,216060075294796),(921,222105241501740),(922,224854020571180),(930,129202415255684),(932,3252549),(933,3318085),(936,3252551),(938,222657145061452),(939,218259904036963),(940,217709342736460),(941,224307217989731),(942,3318097),(943,4132507566210250539024),(946,633902378027315072781677568160),(947,756685010740740136),(949,1026900988382969956),(950,864771401797632064),(951,1143994578694602878),(956,1080944183911415920),(958,963850593599782998),(959,819735405523927094),(960,1035908187637710950),(962,9445881516150992003248),(963,657604719426961424),(976,70124486732196270763475077),(982,1008886589873487968),(990,9076653871010986516646),(992,8781695141208258961583),(994,14026547294),(996,14966988897),(998,810728206269186100),(999,486444288650321940),(1000,91817140215858),(1002,53330340913172),(1004,77380661308244735987212448),(1006,1040457422433869993),(1008,30239925518358),(1009,1148553710436622399),(1010,34088551882790),(1012,9445881518899099844731),(1017,9003042556542897651821),(1027,73752924623199417563578428),(1036,62129185398825),(1044,18135842856281024290144260),(1052,18135842856281025699545094),(1053,8892362091552226476165),(1054,47833118335026),(1055,8560329705973257527462),(1056,8560329705973257527465),(1057,9408924972109419520162),(1058,32989040254996),(1080,4362567735),(1081,47833118335014),(1082,9445818464106941382765),(1083,6936804533563372576901),(1084,69826907979838),(1085,8523595831),(1086,64877494984726),(1087,7248511044),(1088,1013406683718885509),(1089,77077323026176458423279776),(1090,6510272582),(1091,4027015221),(1092,4026982453),(1093,9408812373322977894598),(1094,4353895510643671613462),(1095,8523620407),(1096,6510329933),(1097,572022031446237246),(1098,1153061708313116883),(1099,67624126308374),(1100,51682885394454),(1101,531458844581601302),(1102,47832917008437),(1103,6174728212),(1104,9408839395470833500310),(1105,8523579452),(1106,47834259308599),(1107,8707908163813707767861),(1108,32989040255005),(1109,531485236082286662),(1110,201766424133708),(1111,1049444273005002792),(1112,16108069005),(1113,68311392817365298125914152),(1114,9076843046387410722982),(1115,1040450275608510614),(1116,69826908110942),(1117,30240126828564),(1118,8523726935),(1119,968383332164452484),(1120,6510116893),(1121,131404458352758),(1122,6863004042621361627236),(1123,1148541614467235975),(1125,8523726910),(1126,9113790554088039424148),(1127,8633945523490613698722),(1128,30240126607365),(1130,69827176415294),(1131,3320765255823988736044),(1132,7932928714643804070023),(1133,9002857885867424587923),(1134,9076626847213796114495),(1135,1112492474403037317),(1136,9408695262688423854230),(1137,33551012259561783922475052),(1138,8671014658069941485655),(1139,69823350890544),(1140,571988448998597585581366231172),(1141,8781695141206178586793),(1142,7010591510958125162646),(1143,9408893424920318804130),(1144,56631627382820),(1145,1044936279962443912),(1146,572022030372397118),(1147,950360688727212182),(1148,9408668240540568174742),(1149,4563820564),(1150,572019281996005438),(1151,8449437547607555735699),(1152,1144045712428294318),(1153,72846562326919316090921136),(1154,663629),(1155,8560158544446727987336),(1156,125359158239381),(1157,7932928714643804045462),(1158,968375085894385718),(1159,8892199939422498898056),(1160,62129185718332),(1161,53198639728292136364343429),(1162,4685936903971114770473),(1163,62126769537041),(1164,74357940935341591244529842),(1165,140754603040958),(1166,33854018585810625662386222),(1167,90712930852902),(1168,8523358256),(1169,22542538801169),(1170,609136019573626447386241253544),(1171,604187283354563639420124758212),(1172,72544293978515964895240328),(1173,32989040255012),(1174,3689754181594427990020),(1175,6778396717),(1176,70124486732194071404748933),(1177,531458844581601318),(1178,463926291520200745),(1179,8523620432),(1180,59380406648900),(1181,75566866777478066511241399),(1182,454892702644117542),(1183,5172593862300327173842513933123734),(1184,11879309377),(1185,8523710556),(1186,5192893616363044901254203937390749),(1187,1080989267109191734),(1188,633898146676441616215547707565),(1189,9445818464106941382829),(1190,1148555905367113890),(1191,4362510384),(1192,67077793128493),(1193,712712),(1194,1237000),(1195,62128917299217),(1196,12080873493),(1197,14026547292),(1198,73753035317191151377662044),(1199,8255143956),(1200,50581091942420),(1201,633898146676450631113330000044),(1202,2751643665),(1203,6174548021),(1204,1237012),(1205,67076383940677),(1206,11878801470),(1207,9999974468),(1208,9002857885867559002276),(1209,8670996588690615468073),(1210,8634116660276118233255),(1211,1076465322825826422),(1212,3691421732),(1213,864790095776677928),(1214,4353927053983474966566),(1215,9408965512754617892927),(1216,7986839644),(1217,7248510996),(1218,59380406452284),(1219,8633945525140149616802),(1220,8633927506343123763357),(1221,7084401004151520624668),(1222,6174695484),(1223,6174572604),(1224,1122324),(1225,37386952409108),(1226,131951865233429),(1227,3557179428),(1228,450613),(1229,13221117972),(1230,53331817111572),(1231,14831730756),(1232,6510329885),(1233,77380661420849021798850743),(1235,1013430876867518624),(1236,827469),(1237,963849490866184201),(1238,3691323399),(1239,9224227824150620070042),(1240,1220630),(1241,633898146528692003997742284960),(1242,9076770979995400183955),(1243,531454996156563478),(1244,1122326),(1245,531470389453570070),(1246,4353823453049633685526),(1247,67077793423452),(1248,3556835333),(1249,62870636653085369849487502),(1250,6174507059),(1251,50581561843732),(1252,8523260544995784310824),(1253,531460493849042982),(1254,67076987953229),(1255,31131795439656287464644612),(1256,9003056068993060806820),(1257,4362469405),(1258,8523538497),(1259,8523317277),(1260,8187715613),(1261,631420148985217471730276384918),(1262,6375858229),(1263,9445818464106941358256),(1264,105014636109975),(1265,14362632343),(1266,5192876272810894574414864539975825),(1267,100066027552789),(1268,5192928278685214803058177340702882),(1269,5503164436),(1270,569521335144996176270544142472),(1271,14362534021),(1272,4563894325),(1273,5192891141994123632034088530215056),(1274,74357239914028594649227462),(1275,9076811514592278274246),(1276,454893802491289620),(1277,972895730301067411),(1278,77380661420849020926615742),(1279,9408965501208202059959),(1280,8633945525139679756445),(1281,531485236082286630),(1282,5192876282482411811793592221188253),(1283,3763487110841554223108),(1284,828761847171096613),(1285,633893310382804295846452625564),(1286,1144046262788087982),(1287,38387490413869084560539692),(1288,58337681387915716360143005),(1289,9445746397715736690781),(1290,69822679752751),(1291,8523358268),(1292,5839044630),(1293,8523538487),(1294,7583834157),(1295,5192876272810673208979631618916509),(1296,554007632735428678),(1297,77380144799408473029337248),(1298,77379554476576516559077533),(1299,67077793423420),(1300,423386197419933718),(1301,62129185521700),(1302,633901169285962898889598427296),(1303,8892344072204706979976),(1304,5192893616363044919269153611989152),(1305,8523251547150365376687),(1306,1076425189040603206),(1307,896281203945783334),(1308,5192876272810820787439669213397137),(1309,8523595838),(1310,8523538494),(1311,9408708773487305965734),(1312,846777897163235461),(1313,631424986976139899957829845014),(1314,846777897163456533),(1315,9076843046387410083975),(1316,26391030841361),(1317,14966317118),(1318,69826572509278),(1319,17047576753),(1320,77380661366797577248817318),(1321,1022420481855627428),(1322,9408884439714182512806),(1323,77078245412924138787963070),(1324,1022418282630906004),(1325,8781690634858913120422),(1326,9445818464106740195504),(1327,9408911461862038323366),(1328,8302021240249378193558),(1329,9408852906269715513494),(1330,9445602261633180622909),(1331,4381532848454270822085732772905014),(1332,9445881518350417797303),(1333,12818833495),(1334,8523224525002509566087),(1335,224306882388046),(1336,8449437547608159715461),(1337,9076874545743393079471),(1338,454892702778163205),(1339,8523251547150365401238),(1340,8560329700476370092167),(1341,14966841471),(1342,9408852906269715611798),(1343,572019282331623472),(1344,9408965512753543241791),(1345,1080943079768596521),(1346,56627600588807),(1347,8892402629997261234352),(1348,56631627399206),(1349,1148524020133961878),(1350,77077913385045457242562722),(1351,9003096603039176081613),(1352,103915929854108),(1353,9445881518900173586611),(1354,9076870068535266418886),(1355,8855301925678172479529),(1356,819740898450972726),(1357,633902378211998707192077582498),(1358,4169455102501000355844),(1359,77380661380311127124476073),(1360,222657480679500),(1361,8855473082259450224692),(1362,62126769553425),(1363,98966516015165),(1364,522466313918402277334697787524),(1365,1058473471284535465),(1366,62125158727697),(1367,454896551270432809),(1368,12684107824),(1369,9002857885867424759941),(1370,4624934140076169162931527503552660),(1371,59380406648868),(1372,373841655125557252),(1373,7584096333),(1374,6936804533558808641604),(1375,3689691126247949647876),(1376,37387422310420),(1377,31131979875570177766735876),(1378,131399223705648),(1379,91820294275113),(1380,8633945523490613641361),(1381,7674638256168252833814),(1382,218256749289476),(1383,8523620444),(1384,64875347238962),(1385,450580),(1386,8523726913),(1387,1837530776884428881),(1388,1825610005946730888148992617971740),(1389,279253416755404822),(1390,968383331761438748),(1391,1946222597),(1392,463926292258414633),(1393,794715),(1394,292184981398848808887664033796),(1395,69826572197929),(1396,62126769537065),(1397,4353895502396998885398),(1398,6174687261),(1399,237590),(1400,450589),(1401,139648446742583),(1402,59929558360084),(1403,6174760980),(1404,302085177905042717499474460678),(1405,531472589483655223),(1406,531458844581347347),(1407,64875347238931),(1408,32644391618763516815966236),(1409,163859),(1410,19),(1411,224307956162652),(1412,6510215247),(1413,1837529677238583372),(1414,8523620443),(1415,50580018069509),(1416,9002880406064719110308),(1417,531470389923471382),(1418,60480052543558),(1419,450568),(1420,4362526768),(1421,463924642386993193),(1422,1148536666665402575),(1423,62128917282895),(1424,981897982156210240),(1425,9445818456959444811936),(1426,1144034165945630846),(1427,7674638256169058181253),(1428,1153054011530477793),(1429,9076667383459068944534),(1430,572024230804963387),(1431,3252265),(1432,4501537032623471763506),(1433,531458295094239270),(1434,572024230805094497),(1435,76774722469722402436710526),(1436,62129185767492),(1437,794704),(1438,69826572492860),(1439,117268165960611931365933084),(1440,508966687786893361),(1441,4353895502396931825702),(1442,594278925824170941534547869856),(1443,62129185759268),(1444,77078245480485829779923127),(1445,4501537032622733484087),(1446,4362461201),(1447,6174507067),(1448,6174498845),(1449,9408965508355497582782),(1450,4353940564784772931625),(1451,572024230804594735),(1452,572022030170726447),(1453,9445818447610508075117),(1454,77077913330981370322133154),(1455,47832446959624),(1456,185273749717068),(1457,73751559392992931148497044),(1458,6174572597),(1459,4132476041012858945552),(1460,1040453574210543826),(1461,572022031244574779),(1462,9002880406064719110292),(1463,60480052568102),(1464,981902380337037398),(1465,3173191300482848571396),(1466,292768064330915862),(1467,531481387455406087),(1468,6174416941),(1469,15772033077),(1470,531481387656945711),(1471,6174548027),(1472,335877),(1473,59380540940324),(1474,3726656676937343221764),(1475,531481387456012367),(1476,454917441185816581),(1477,860252403705200678),(1478,77380661380308928101482672),(1479,59380540940356),(1480,77380661164111953577566384),(1481,9445818462457673031772),(1482,454917444675936324),(1483,9445881516150925017278),(1484,6644531220),(1485,1148550411634622679),(1486,56631627014151),(1487,572024230804987983),(1488,67077457453101),(1489,4501537032623471607829),(1490,8523358267),(1491,108312969494662),(1492,532539),(1493,184668476852469765),(1494,6174203923),(1495,8523620414),(1496,10846928735012546469897),(1497,7932969250889076744342),(1498,91812442480648),(1499,9408924972110560551080),(1500,6375858196),(1501,7121262964898364047376),(1502,9371815281487770419216),(1503,64874877435942),(1504,3691323409),(1505,70730204196258027511496836),(1506,531476438915366931),(1507,33853944789827131569438764),(1508,15053047628335000698926),(1509,14832099425),(1510,179776191578188),(1511,794718),(1512,6174761020),(1513,1819489987478298665),(1514,69823350833199),(1515,74357830281905344559374511),(1516,1040481),(1517,972895731106373767),(1518,9408947493957323702462),(1519,6174761028),(1520,631423777865834847792350462114),(1521,508962289807368260),(1522,9445881516150924878000),(1523,9408839397120100843670),(1524,123314603064809023437594630),(1525,8560329700476840444040),(1526,8892371093803612373128),(1527,6510313551),(1528,30226171107716371318882308),(1529,1783495277937418316),(1530,8523595841),(1531,906210194089666827543604756526),(1532,62129185620016),(1533,53332488593425),(1534,8892384591956164354210),(1535,1153056760309465214),(1536,1098981675520925859),(1537,9261364504478491115668),(1538,9076798001593969074199),(1539,609136625549340423124380074134),(1540,62129185718340),(1541,62129185759300),(1542,7121271974300132548756),(1543,9002880403865561489436),(1544,1080983771162443888),(1545,1837530776884445274),(1546,8560262142083711697029),(1547,7248511067),(1548,4362469421),(1549,609136625549358428175966994566),(1550,8560316189677488537798),(1551,12684460124),(1552,129204696531012),(1553,633902378359595187678180262094),(1554,67103352950434537419497510),(1555,972890232742617221),(1556,139654822863034),(1557,999917878961954951),(1558,69823657410009289765077124),(1559,68916741648334591452389511),(1560,77380661420849022000152751),(1561,8412548563055132721192),(1562,15089670863666976956420),(1563,671773),(1564,745501),(1565,531472588476825619),(1566,531481387657076783),(1567,55531914534989),(1568,64875548565554),(1569,1468220762757849127),(1570,33853944789819434383802372),(1571,4353895502396998729735),(1572,255033179546539802133392408580),(1573,531481387455881295),(1574,8560118005452541853745),(1575,8187953229),(1576,7674638256168252850309),(1577,35738154803217),(1578,4362444817),(1579,74356059178275094828277929),(1580,1148538315999994054),(1581,10773389459995748507652),(1582,70124486754715918167769221),(1583,4362526758),(1584,6778748933),(1585,631423777164660349180062433318),(1586,67077457584181),(1587,9408947492307921985726),(1588,6510313559),(1589,69823350931511),(1590,9445746397715736682656),(1591,62129789771824),(1592,1044961020786016365),(1593,77380144830940816776732848),(1594,14966317121),(1595,508966138030718993),(1596,62128917282833),(1597,10773348927599706152964),(1598,2292162378420420042062853606539301),(1599,6510272534),(1600,9076653869361651949734),(1601,8449455563656138211476),(1602,8523620381),(1603,4990042273254063587134293620932776),(1604,611611295115500423226699612325),(1605,12684615772),(1606,73753367372096930460377261),(1607,6510272592),(1608,69825297309758),(1609,6678478045741919027240),(1610,1058452027989205119),(1611,6174687285),(1612,572019281391935567),(1613,1144006670839177256),(1614,90716957876316),(1615,1035925232349929606),(1616,9445818463007429894320),(1617,8449437547608159789189),(1618,6174548013),(1619,9445818456959444770976),(1620,5503483957),(1621,139652338819167),(1622,3557007382),(1623,4501537032622733451317),(1624,9445881516150320775343),(1625,9445818456959444811991),(1626,1148545463832297679),(1627,9445881521099398504670),(1628,17047142519),(1629,1071984270166999255),(1630,9445881514501254799550),(1631,9445881516150522241214),(1632,8523368657784919343254),(1633,8449478083853298245780),(1634,609136323244116548223835111558),(1635,8892199937773231456420),(1636,105011279749170),(1637,3557179421),(1638,77379554490087314904318097),(1639,64875347238965),(1640,8523276341),(1641,77379554490089513994952861),(1642,9076798002144061571207),(1643,4362526773),(1644,1130525566757953671),(1645,62126769496081),(1646,4362584093),(1647,8302034753247350726816),(1648,9445881516150522306720),(1649,69826572509246),(1650,69826572509239),(1651,8449478080004202143892),(1652,10773132750418941878293),(1653,2751627281),(1654,2751701009),(1655,9408884439712303276198),(1656,27203708975713965023117358),(1657,1071984270166909094),(1658,14362787959),(1659,1062977070777794597),(1660,12818325564),(1661,9076798003793396162710),(1662,8892375602351109079176),(1663,70126220762173494038659208),(1664,77078245480485829778874416),(1665,9076622340864583655447),(1666,9408924974310254977169),(1667,7932955736241568268438),(1668,8523224525002509721750),(1669,98410317651988),(1670,35737349496869),(1671,8449437547608159846548),(1672,8449437548707872800916),(1673,1826913),(1674,64877025181766),(1675,1031424932129874068),(1676,8523224517305122979973),(1677,4362584117),(1678,8744801651410700206278),(1679,963856088674582614),(1681,8523251547150365376678),(1682,9408852905719624155286),(1683,77380144799411770892746909),(1684,9408911461862038323398),(1685,1837528577726980174),(1686,9408924972660920205478),(1687,38386715538020300621275180),(1688,727944410211952903635519995910),(1689,1040457421293019305),(1690,1080990362929848399),(1691,6510116924),(1692,1053966022494265479),(1693,423386197889835030),(1694,51682885484599),(1695,8523538514),(1696,770135),(1697,8560068465856640852101),(1698,50581092057133),(1699,131957436235919),(1700,9408879915220948369577),(1701,67076383842349),(1702,531478638207057970),(1703,999917878961823879),(1704,999917878961578119),(1705,279804977871408416812245041188),(1706,1040455223679320279),(1708,64877293658194),(1709,4686004479955556556822),(1711,56080932126775),(1712,38386900045993434027507756),(1713,8634089656273022886021),(1714,2140029502323630850052),(1715,277332120254906584634660798468),(1716,2271852729299684337512623165022254),(1717,609138438975003848568770707606),(1718,1071983720276615337),(1719,8412679160296561352741),(1720,1475820599486753849348),(1721,1008926177124515936),(1722,3320765255821304053764),(1724,77378373754336014173970577),(1725,4353927053983005065238),(1726,999917878961954963),(1727,454892702778335252),(1728,8560118009301034123397),(1729,17047535735),(1730,9445800424966601416864),(1731,38387748623243522144133173),(1732,4686022498755535536207),(1733,712724),(1734,218254601764868),(1735,9002857885317668872356),(1736,5172633493308538258687149508755618),(1737,74357719596934552016576681),(1738,74357830308926942525276326),(1740,9076870067985174806567),(1741,6510231572),(1743,139653748023358),(1746,4161200166),(1747,609140252474220080170679025798),(1748,463901001410486280),(1749,463904850171043881),(1750,7584096273),(1752,3542180230654153293840),(1753,8265123243004034801759),(1754,56629010030633),(1756,3556950024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755655,get4 s2755655 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755655 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17541a587e30dc5 0xdc419896d0ba2 0xae2080c101083f 0x293a31dc6610ce2) (w 0x72c0d641018202 0xd7443c41cb80a2 0x1e464ea884c8ec3 0x107e14386ed083d)) (q (w 0x6b23f1c7350ef5 0xf345178285185e 0x10640fa85771512 0x72c0c28865006e) (w 0x125c0fd83a50202 0x19640828c208833 0xf3402e85a3035a 0x171467e840d0776))) (q (q (w 0x61424b841910be 0x1a240fd81010396 0x1642464c3a510ca 0x1352469c1cd0386) (w 0x284c25d495592aa 0x116c1dd851b0dee 0x194c32c846f11a6 0x280c2d0863310be)) (q (w 0x232443582870bee 0x9342e781fb03ea 0x21943448101030a 0x232601b86c9074a) (w 0x20441dd832b13e1 0x1e424d2c10511a6 0xdc41988c909be 0x12640e6840c9193)))) (q (q (q (w 0x7d420c828b050e 0xf340fd81cb006e 0x6141d288651512 0xf1c47244198202) (w 0x4042e781c311a6 0xa14682828691a7 0xdc0fd81f511a6 0x137c42688c910da)) (q (w 0x7342e28286850b 0x40401b81fb03ea 0x107a142c28511a7 0x4040fd81f5039a) (w 0x107e01b88c910da 0x1b62472c6ed1651 0x2394435828b012e 0x7d4142885f083e))) (q (q (w 0xe94432868903f6 0xdc42b88c910da 0xa1420c8856850b 0x23944d28286850b) (w 0x20cc2e781fb03ea 0x23244368101006e 0x234c142885f10ae 0xaaa142c28510be)) (q (w 0xf44496428b82aa 0x194c3558abf0b46 0x1b1c01180cf0862 0xcac4e38d370d8a) (w 0x21943448101030a 0xdc4198577074a 0x163a20cc2850a0e 0x41434087fd123e))))) (q (q (q (q (w 0x61412685d30b9e 0x2042082c5770202 0x41646981050832 0x18fc43585071725) (w 0x11bc142824d0c6a 0x107e2fd88d68833 0xeec204846f1675 0x15bc0fd81cb0b02)) (q (w 0x217c1428a89079a 0x6141d28865020a 0x102231fc101039a 0x72c1dd857b0832) (w 0x217c54483cd03f6 0x6141d28865020a 0x2af20e6c101039a 0x217c14281cd0a0e))) (q (q (w 0x2dec408863f020a 0x93455881010392 0x155a0e4c0371066 0x1dec53786090d9e) (w 0xe2411a83030e6a 0x6ec31281590716 0x7d40e487fd050e 0x280c229824d03f6)) (q (w 0x20cc1428a890d12 0x2194082885f006e 0xde0808185074a 0x1b0a080c50712cd) (w 0x14343db41058d52 0x73618188d68393 0x174437785bf0c85 0x190a142c0370b9e)))) (q (q (q (w 0xdc2e785d10b96 0x1a7c4d143a58dde 0x25ca20cc5d10baa 0x6f408c815d01fe) (w 0x126c42f879b00d6 0xd2c6da463f8b8a 0x190c31f86468db3 0x6342e785d1006e)) (q (w 0x106441183a50ffa 0xa1614288650dde 0x191c142849710ad 0xdc2e785d10dde) (w 0x11bc49b8856850b 0x1744323828510da 0x21ac41980370b9e 0x18fe06d811a874b))) (q (q (w 0x174432384970749 0xe9643580370b9e 0xdc322846f126d 0xa1443685cf0ba2) (w 0x21ac41986f310ae 0x234e1788c869193 0x23962c08c5b0af9 0xc7c1a181c91145)) (q (w 0x14a430086d08393 0x268e03489c0923f 0x5744cb82930e06 0x1d6427e8556934b) (w 0x2a142f189a517e6 0x1aa448f815d1706 0x20cc142886d0d0e 0x322431d491f90d6)))))) (q (q (q (q (q (w 0x208c1a582f1190e 0x9c29283791476 0x219448f88110392 0x172c2df885f0ffa) (w 0x1bcc42b88c90b8a 0x20cc142886d074a 0x72643581fb03ea 0x7d64088953004d)) (q (w 0x3592142c32b142d 0xe2457f8603125e 0x1a1c5d283571196 0x149638f8164874b) (w 0x1dc2464c4ff17bd 0x95c0e0491f8e02 0xd2c68d492f82b2 0x125c59d8856934b))) (q (q (w 0x172c3228a1388de 0x28be01b85cf0ba2 0x25ca0fac10103e9 0x155c362851d0656) (w 0x1ac5b386ab09fa 0x15bc04c8b8703ea 0x11bc32285c510be 0x173c2e886891676)) (q (w 0x323a0fac86b006e 0x2e6c322884d08de 0x1be40fa88650b7e 0x174c2e785d10aa2) (w 0x28bc3fe8383006e 0x2f4c0df41f590d6 0x2cc5c487071586 0x46408d892f173a)))) (q (q (q (w 0x2c9c3a246f98ade 0x1edc6be8c2b0272 0xd7451d8cdd0a36 0x1ac3cd803709be) (w 0x19403483a51046 0x21943fe8ba50df2 0xefc2c043a58f22 0xe9442b415f82be)) (q (w 0x21b42e285bf10be 0x215c24b86ed0c8a 0x173c2e88a2f03ea 0x7260e4886b006e) (w 0x173c2e88a130c8d 0x72643581c9006e 0x7d60e48ae70ff9 0x6ce5b781b31705))) (q (q (w 0x1b1427f836311ad 0x17f42ff83a58d52 0x1ac2ed46f98392 0x13fc46b820b0382) (w 0x143c0e645db8856 0x18a436086c309fe 0x1a1c51d86d10bfa 0x1a840a341cd8d52)) (q (w 0x1e4628786c0828f 0x1be451d479b8bbe 0x1be634386a90da2 0xc0c435cb2f0e5d) (w 0x17fc51d85e10df2 0x72434386a90da2 0x18d418185da8df3 0x176e0e486c10d86))))) (q (q (q (q (w 0x17f42ed85df0df1 0x1aa451d86d10bfe 0x1d622edc1c90d0e 0x36c19c46f9965e) (w 0x235c38084e70e76 0x176c29986f8925f 0x24bc06a84e692e7 0x17f4319492f91ae)) (q (w 0x1e6c4b94a13889a 0x72435485db1426 0xc0c49745db8ffa 0x177c465853b074a) (w 0x96412881cd0c52 0x143c37c43a58392 0xe946c486c109ca 0x94434386a9039a))) (q (q (w 0x158a0e6c1c904b2 0x7342ed43a58932 0x12f20e6c7fd03ea 0x1c0a0fac4bb0dba) (w 0x21f22edc72f0316 0x1a7c426882301fe 0x3e443e479b8d3a 0xd2c1c48832925f)) (q (w 0x319c509c6f112e7 0x24bc4268a2f83aa 0x1e6e0e6886d0f36 0x21344ff897318cd) (w 0x1a14346868b1046 0x73443685d50f36 0x75420c86f48f37 0x1e6c13088330de2)))) (q (q (q (w 0x7243fe81cd10da 0x1a461d8bf08deb 0x22946d4818d07a6 0x1a7c34d882310ca) (w 0x24be680879b8942 0x17442ea863308ae 0x177c2ec81cd10da 0x25ce28d81c90ffa)) (q (w 0x17544b9844d125d 0x17640e6886d0ba2 0x146c0e487fd0bbe 0x1e6c2288afa925f) (w 0x1064370834b1046 0x24bc41986f11236 0x73443685d10baa 0x1bd428d87fd0bbe))) (q (q (w 0x28ba3cdc1c90bb2 0x21b43cd884d0d3a 0x284c375479b839a 0x17543cd868517fe) (w 0x146c0e6886d0ba2 0x36d4432479b8dea 0x1b841a588230d36 0x20cc378891b0832)) (q (w 0x146c3cd891b84c2 0x1ff42e885d50dea 0x1bd60e481cd10da 0x1cbc52184a90e05) (w 0x2ea407c806900ca 0x17442ea835912a6 0xde4432479b8696 0x1e6c34f869b1046))))))) (q (q (q (q (q (q (w 0x24be34e8c668f37 0x1e6e1a5879b109a 0xd2c0c683fd10c9 0x17442ea8d3d1452) (w 0x634432497381fe 0x30643cd4a138592 0x215c3fe81cd10da 0x21344b988228f37)) (q (w 0x25ce37881d50832 0x215c4b9879b1065 0xe243fe81cd10da 0x21b442b89731066) (w 0x20cc13087fd039a 0x73443687fd12e6 0x1cba3cdc1c910ae 0xb3c381865712a2))) (q (q (w 0x63403480651876 0x21941a68da901fe 0x1a6c419884d1046 0x1bc4342869d0d3e) (w 0xd2c11a86e70dd6 0x73443685d10baa 0x1ff4318879b0a36 0xd360e488570dea)) (q (w 0x1bd635584e50d81 0x284a4b9c34d0711 0x2134411869b01fe 0x1bc40ea84190dc2) (w 0x17541a689731066 0x146c0e6886d0ba2 0x246c42b87fd0f36 0x175442b879b0a36)))) (q (q (q (w 0x21b43fe81c90ba2 0x1e6e5e7834d839a 0x246e411868d199d 0x25ce07980fd0e11) (w 0x1cca509c0690e05 0x168431a8235041a 0x1c2432d829515ae 0x6ec61d82cf0e0e)) (q (w 0x36a40c6806900ca 0x208c432851d01fe 0x1a7434f869b109a 0x17541a586eb0d0a) (w 0x1ff40e6886d0ba2 0x1e6c28d81c9069a 0x31c64180268a3b 0x3dc08a828d1022))) (q (q (w 0x208c3468ad1199e 0x2ffc1ba8395071e 0x149c426869d0dd6 0x146c28e83891066) (w 0x21b42e885d50f36 0x14761a687fd039a 0x1a1635683250d85 0x3dc56d4a2f91ae)) (q (w 0x1bac1a583751046 0x146c293884d0d3a 0x147413088330f36 0x1ff40e6886d069a) (w 0x7360e485d10baa 0x2aaa1a6c20711ad 0x1bc420c451d8b86 0x116c28e88648833))))) (q (q (q (q (w 0x21b435481c9039a 0x215c352834b18ce 0x35f228ecd41109a 0x21dc46c874509be) (w 0x20443db82f30532 0xe1c18f832b065e 0x21b42a289ff1066 0x215c0e685d51476)) (q (w 0x147628e8d41109a 0x13fc3cdc5e11a5d 0x1aa445186c30a1e 0x128c2ef84108ffb) (w 0xccc25e86c10e6a 0xbdc40880db1b0e 0xdc3fe831f074e 0x1a340e4834b039a))) (q (q (w 0x1ff61b083670d52 0x21b428e887b1045 0x213442b834b125e 0x170c0e84a439a82) (w 0x2314340859483a3 0x9741c24a4f90be 0x1bc41be4aab865a 0x21e443681d5125e)) (q (w 0x213442b81ff03f6 0x1474411868d1a82 0x18ba28ecbcf1486 0x9746b0842b0866) (w 0x1b3c1ad83510716 0x21b2521c51d0392 0x95446b4abd8a72 0x11402189bc95b7)))) (q (q (q (w 0x149c28e49bd81fe 0x2dee293884c9653 0xe9c378834b1b3d 0x12c3844b898762) (w 0x17641dd8a4e9727 0x7ec27286f517be 0x7342e985cf03fe 0x16122e7c1c90a3a)) (q (w 0x104425c872102ca 0x1aa429a89510d82 0x36428e81cd0362 0x2b6a2e9c1c90bb2) (w 0x14dc5d483891556 0x21b434f86eb0696 0x146c2e885d50ba6 0x217c4d485cf0a3a))) (q (q (w 0x20440e680c71a2e 0x4ec5c445d38392 0xbcc2e988330686 0x1edc40881cd006e) (w 0x2de439945d381aa 0x18d43568897046a 0x177c627850f0c5e 0x1c1c3818759120a)) (q (w 0x229408c8451137a 0x3642e9882301fe 0x1284345851d019a 0x362c0e488110b9e) (w 0x1c922e9c84d10ae 0x31c6c54a4f8e56 0x106620c8abc95b7 0x177c360842b0c5d)))))) (q (q (q (q (q (w 0x2af418d8d2e957b 0x1aa429a852f0d9e 0x1b3e44e81c90a3a 0x1baa521ca431145) (w 0xd2c521886d0d3e 0x17442ea832b070e 0x174c426851d0a36 0x290c20c88329487)) (q (w 0x106642688570a3a 0xbe4195828b03b1 0x18437386f11066 0x4641a5886d030a) (w 0x3fc44e86cf059e 0xa9420c8823051e 0x1744426868b0ba6 0x147428d81cd006e))) (q (q (w 0xd2c671428b90ae 0x7ec64a83808833 0x73417b803703fe 0x68443243818d92) (w 0xdfc1ae82e71126 0x7ec17982990d4a 0x1b240e481cd03fe 0x235a2e9c3830d0e)) (q (w 0xe2412a86290f22 0x17f40e489510b9e 0x174c41183550da6 0x1aa434381c9174a) (w 0x224c68488648ba7 0xe9c3a2834b0216 0x14443db813b10ee 0x1a0442f85d90d82)))) (q (q (q (w 0x1a9446c8c951b4e 0x1a1c0e480370532 0x1b3e0e682f70d52 0xe0409d8af10f6d) (w 0x20cc367882310ae 0xe0614588570ba6 0x113422b85d90c5d 0x1da4340853d10be)) (q (w 0xc7c12a87351b4e 0xe245558ba90b9e 0xbcc14c88d9070e 0x130c0e4851d039a) (w 0x20cc497834b0d3a 0x21b414581d50de2 0x1bc41be88570702 0xe0443681d5125e))) (q (q (w 0xa2c42b81ff03f6 0x1afc587816686fb 0x1c046c487190bb2 0x7340d883670ffa) (w 0xe0635486870392 0x17fc29eca4f0331 0x1b4c44982cd008e 0xccc19283811266)) (q (w 0x6c4444897901b6 0x72434386a9039a 0xa144084381851e 0xc7c68545cf86fa) (w 0xbd401b83a705d2 0x7444324037839a 0x1a9401b834b1126 0x454076828b039a))))) (q (q (q (q (w 0x20cc09d868701b6 0x7244ec87b70b9e 0x215c354837d1022 0xdc1c08822806f) (w 0x1edc2e788330276 0xdf4408885713b2 0x346c41940378d52 0x75449786f10696)) (q (w 0xdf4408803710da 0x147201bc8570516 0x75601b81d18a5a 0x2312145cb29006d) (w 0x31c15b8155168e 0xdd441180f7022a 0x1bac37d838f072a 0xa2c426869d0dc2))) (q (q (w 0x17442ea81d510da 0x73431281ff03f6 0xdc2a8851d0a36 0xd4439941c98392) (w 0x1a745bd41cd86b6 0xd2c0e8886d0dd6 0x147428d85d10baa 0x1a7c5a44037806e)) (q (w 0x21b448d85d10baa 0xdc68d883303aa 0x147428d81c91022 0x7262508c4e806f) (w 0x16420e8c37f1a0d 0x191a0eac3fb07e2 0x194c2d041fb893a 0xa2e22788d683ff)))) (q (q (q (w 0x31fa1a8c50b17f5 0x2aec46b435b820e 0x8b411a85a086fb 0xe3e10786348703) (w 0x1cca1cac0e10e05 0x6fa1f8c75502b2 0xf5c28ec0450096 0x115c22686328b9f)) (q (w 0x394071876a8ba3 0x175601281c08ba7 0x1b3e0dd8d0d02d1 0x25cc38483d30995) (w 0x24142ef86348e8b 0xef45ca84ba8ed3 0x102424b84e08f23 0x1c4c03644e18816))) (q (q (w 0x1c2428e84ca8e27 0x1944a9451d92e6 0x1ff627f8bd08f6f 0x132c1e78d590821) (w 0x15bc3a2879101f2 0x1b0a408c4a10d16 0x1144a948238bca 0x132c2288a071067)) (q (w 0x1a2c40880f910fa 0x362c06680d90942 0x3642288a069023 0xd4c572484d819a) (w 0x1ea454587aa90af 0x145c590485f8f76 0x1bc41d548658a2a 0x224e032811690db)))))))) (q (q (q (q (q (q (q (w 0x194265804b0379 0x1bc44f440fd81fa 0x1ec442f87bb13c6 0xbc415b83430682) (w 0x1b0a462c0370532 0x1a9c22d491b8d5a 0x1144034892c925f 0x10bc07c84cb022e)) (q (w 0x1a2c25e84bf09ce 0x27666a088110942 0x14743848c7b01f9 0xc1c09a451d8e42) (w 0x2f4c046834f070e 0x143c208408d849e 0x36406681358a3a 0x139434584a1054a))) (q (q (w 0x3e46a084cb08a2 0x1a2c250881113b2 0x82c10381c0860f 0x313c36386ad0672) (w 0x3f463d85ce9487 0x1cfc37e871d07a6 0x3f628e87530e76 0x6346d48c7b0379)) (q (w 0x173e3838a070e3e 0x128425d84311485 0x20d410386348e3b 0x1b1c2e286ad0672) (w 0x1e3c24c8409189e 0x3f438e806100d6 0x20b420884290862 0x147426583cd105e)))) (q (q (q (w 0x356425d83bb054a 0x138207ec4a10d16 0x329456144e18b8a 0xe2c1c486cf0606) (w 0x2cbc38b806b011a 0x19450387070e3e 0x364250868b0996 0x3f44a982a5019a)) (q (w 0x35440883070a4e 0x11444ec80cd01b2 0x128434580f90996 0xa9409a40fd9a82) (w 0x364250868b1ab2 0xdd44364135819a 0x218c1a182f10276 0xc1e3d9881f10a6))) (q (q (w 0x18d41288b791601 0x1ee44f18b5c8e3b 0xe0c3d4885f0f76 0x20944dc84e090bf) (w 0x1c7442f834316da 0xa9426183070d02 0xe0c34584cb079a 0xc1e25084bb0776)) (q (w 0x196c2d0871d0c11 0x6346da82cf06ca 0x10a421883071abe 0x14743bd874d0782) (w 0x12ec1c1868b054a 0x146c29c81350942 0x132c22880d5018e 0x1a2c25080d9019a))))) (q (q (q (q (w 0x276407c80fd0a4e 0x2afa07ec8111a82 0x1a6c6624135803e 0x14bc3fd88010ae6) (w 0x2afc496803f07a6 0xc1e22883cd0ff2 0x1b43ff82650c69 0x1c3c214843109c2)) (q (w 0x1840228003026a 0x1fe426183bb12a6 0x362c06680d91022 0x1a2c07c84cb079a) (w 0x1dee07e87f10942 0x114420888330e11 0x143c272868b0996 0x33406c877b0976))) (q (q (w 0x1a2c07c887d1b16 0x364183477b8942 0x21f425084cb019a 0xd0c5b6868b01f2) (w 0x20443fc8681018e 0x362c06a87a50ef6 0x1d146af430781fa 0xc1c25d84e50822)) (q (w 0x132c22880cd01b2 0x1a2c07c887d0942 0x1e941a18b6d0fde 0x1a046c580c701aa) (w 0x3f43bd88110ff2 0x1a6c4a18800860f 0x1fec2b985bb1836 0x20ce1e6803f07a6)))) (q (q (q (w 0x18d435682070671 0x13843ff81c90d8e 0x1c1c3a0811900c2 0x12e421484311066) (w 0x36415284c30776 0x128426583cd019a 0x2db41c1868b01f2 0x1fe434080c70686)) (q (w 0x3543d2877b1022 0x3f618380fd1b16 0xc1c07e850f0975 0x1afc15840fd8942) (w 0x1a8c34f8868860f 0x13fc208477b85d6 0x10443db87089023 0x4623dbc68b1ab2))) (q (q (w 0x1e442b7884d00ca 0x3e426584510f6e 0x1e4606684a10d16 0x14d435481c90821) (w 0x2b0c367452f8a5e 0xf5c0468ca50e3e 0x1ac28787170e0e 0x132c2088b2f00ca)) (q (w 0x14dc6ac89531752 0x36c28e875301f2 0x201434584a1019a 0x3f406d8d410f22) (w 0x313c208408d9b16 0x1a9c29b8d5907af 0x1bc41ba869f0dca 0x147428d852f102a)))))) (q (q (q (q (q (w 0x1a2c25080cd0f22 0x36c405808d1a82 0x1382297c0fd1b16 0xf4c40985cf00c2) (w 0x10a42188d5f0e3a 0x104428784bb0776 0x22941e684511ab2 0x2341c1852f1006)) (q (w 0x3343c8880d0a3a 0x130c6c580db01aa 0x350407e84a10d16 0x149c6a0408d9702) (w 0x362a046c08d09c3 0x3f404687ed01b6 0x3f61968822811b 0x14762df84970809))) (q (q (w 0x3042297c5bf0809 0xc8c48d45cf891a 0x16ec2b98a548d9f 0x175600f85d48e2f) (w 0x1c5e430871710cd 0x16ca38ec70914dd 0x53c10047918352 0xba4175836f06e6)) (q (w 0x6c5d547b7806e 0x6c01081c09047 0x20ce3408b6c8043 0x213622584530c5d) (w 0x21b60ab83290561 0x34a243ec6b11659 0x27662dc860d0ae6 0xbba2b8c5710cbd)))) (q (q (q (w 0x1f2c4774a438d3e 0x1cba527c03706ea 0x1d6252ac25904a2 0x290a537c50f09fe) (w 0xd643974ae5949e 0x8bc11b4b0f869e 0x12fc2178abe9653 0x56c45d4b2d897a)) (q (w 0xc3432f4b4981c2 0x195c360430d8596 0xce019821a96f7 0xb9a10dcac30b41) (w 0x6fa561c151029e 0xcc41584b8980c2 0x18346ca433182ae 0x1b925cac69b0ae6))) (q (q (w 0x24b25d5c69f06ea 0x6342d24bd181c2 0x1b2c2fb857097a7 0x1b2e2dc858c8ae3) (w 0x18d2081c10315f9 0x15cc3654afd84c2 0xdc601b83708d97 0x258a100c0370401)) (q (w 0xdc4c44963806e 0x249e01b89269313 0x28024c3c037130d 0xdc50f4a01806e) (w 0x26ce01b89b2943f 0x28c2477c03711dd 0xdc4f24a31806e 0x276e01b89da93cb))))) (q (q (q (q (w 0x28e2005c0370015 0xdc5644a39806e 0x4601b80109593 0x2f8200ac0370029) (w 0xdc5fe4be1806e 0x18ae01b862a97e7 0x2512546c0371519 0xdc5e14945806e)) (q (w 0x27a601b89e89787 0x34e2467c037119d 0xdc6b14bfb806e 0x281601b8a0497fb) (w 0x25d25ffc0371b21 0xdc49f4975806e 0xc3614a830c806f 0x2320b4c20d02d1))) (q (q (w 0x2e543ef493f8362 0x53c3ed87eb0fce 0x30860b481ba972b 0x21625a5c6ad1695) (w 0x2db2617c81d16ba 0x2db640e87b10686 0x1f3261dc6f31365 0x28243634c5b8016)) (q (w 0x319e2ec8ab71413 0x202c4168c2f10b5 0x1c0459f4c2f8fae 0x31fe32b86c298f7) (w 0x2c00a80110f01 0xef43a284109907 0x318425e84bb019a 0x35223a2c68b0942)))) (q (q (q (w 0x5546064c878532 0x1bc43778858981b 0xd043318b109913 0xa644f48bab02d6) (w 0x32562fa8648991f 0xbdc41287e7191d 0xd0c09d8232998b 0x8cc576885e8467)) (q (w 0x30bc6448cc510bf 0x30be15284a10986 0x2074643874510a9 0x2a2c4f18c8e998b) (w 0x30343d449e385ee 0x227c06380d5156e 0x331437889e3128e 0x15dc2618c2f0c4a))) (q (q (w 0x357a4f1c08d05ee 0x262c15b47458e8a 0x5ac25e80c701aa 0x20d437689e903de) (w 0xa6417987cb0942 0x82c292498b902e 0x26a455b86c71542 0x262c2ec889f01b2)) (q (w 0x24fc3a289e3105a 0x149c152808d0a36 0x217a4c5c5310a6e 0x1284261886f0de6) (w 0x2adc0aa88c490bf 0x176444f80c701aa 0x20dc3a2882710be 0x14dc298898b10b6))))))) (q (q (q (q (q (q (w 0x23428d84c30a4e 0x23160a78a3e90bf 0x20524c5cc971009 0x231450049e3992e) (w 0xeac372826b0cee 0x1a7c1ba86f1075e 0x200c405813b05ea 0x227c462c0db12b2)) (q (w 0x149c29b85310e8a 0x23442f898b13c6 0xdc23a2c51b0942 0x217e1d783b10682) (w 0x9cc4c383710755 0x1ee242fc85f04d6 0x218466180d50686 0x339c3d84aa1818e))) (q (q (w 0x303606380d510a6 0x2de411586ad18f5 0x1da40e486c70c5e 0x3544968a9d0852) (w 0xa9425084bb0046 0xd043388be08ed3 0x1a0466182bd181e 0x8cc06a87b302e6)) (q (w 0x14c437887691542 0x31c17b851b0a6e 0x1eea3b4c08d181a 0x218c06a8cc30686) (w 0x2343a28769018e 0x4223b4c89f0a4e 0x1b1c11286ad0862 0x2a8618f8a010d8a)))) (q (q (q (w 0x545bcc01118b5 0x349c28a8785181b 0x146c13f85c71646 0x18c2591c13b0de2) (w 0x9340eb81cf18e2 0xc7c3fe8aa083af 0xec413983709543 0x17d40eb4c2f8756)) (q (w 0x2afa0ebc6e7075a 0xb2444b804b0392 0x2a8461781d70696 0xeec2288b231026) (w 0x1bc409d84bb114a 0x3fc405880d0f86 0x231406c80cd01b6 0x1d1428d852712b2))) (q (q (w 0x12843b489e3011a 0x5bc2f6858e83af 0x75c44f47698b8e 0x53468787da83af) (w 0xeec40348c582a2 0x201e18f880693c7 0x19ec2eb8c1f057d 0xeec45785930b22)) (q (w 0x1fc40b980c70976 0x12844c58681127e 0x227c3a281d7105e 0x1a7c5278a9a83af) (w 0x2c00a87668e8b 0xdc446783ae9317 0xeac1b788ce949f 0x2bb43d54aa18762))))) (q (q (q (q (w 0x233633088cc95db 0xf2591cb771a61 0xcac3634c1f80fe 0x132a638c80318b7) (w 0x25cc08c8709008a 0x25ce34584a1019a 0x1042647c2f30119 0x330e29b897392e6)) (q (w 0x227c25084bb0046 0x2be442b8a06998b 0x132c6a58b7f137a 0x331242bc4a10d16) (w 0x2e4c2654a078a62 0xd5408388730206 0x195c41e41038822 0x215c08c44cb8392))) (q (q (w 0x3fc228810309d2 0x164a081c0cd114a 0x172418f82bf0cf6 0x1b1c3f781730d02) (w 0xef421884cb103e 0x31c0eb893f140e 0x128425d83bb113e 0x167c2de882089d3)) (q (w 0x207c22884570b22 0xaac0aa857b17a2 0x1b143fe86570ca6 0x200c638832b0bae) (w 0xeec25e893f0fde 0x1a2c0eb84e90976 0x1a2c081483d8942 0x128425e84bb0046)))) (q (q (q (w 0x31c2081c83d03ae 0x12ec08184310996 0x40e25081d709d2 0x1bb42fa862f10c1) (w 0xadc0b589e917fe 0x1b1c353869f063e 0x724462886310a6 0x33141de84290862)) (q (w 0x149c28d808d1a2e 0x128425d889f018e 0x7260818c8f0532 0x722265c32f0f49) (w 0x36c40541c98a62 0x8c1de8cc289d3 0x20f6250889f0976 0x1cbc3868b4d00d9))) (q (q (w 0xf4c38186fd12a6 0x3341e68d33101e 0x1b1c406832d1a2a 0x20f4662843118b6) (w 0x8c5bf8103127e 0x227c250868b0976 0x14c404681c903ae 0x40e06d8812811b)) (q (w 0x32820e4c5f50dcd 0x3644b941d78b96 0x14dc04684e51b16 0x217a046c08d0a1e) (w 0xd1452744a18de2 0xcf63788c2f067a 0x33438480630231 0xbd419e453181b2)))))) (q (q (q (q (q (w 0x9b413b82008a6f 0x20f62e581dd0e1b 0x1a7c17a8ac30a6d 0x5cc6c7453786ea) (w 0x15bc69848578d02 0xde477803690bf 0x2c00a8011002d 0x53c47c87c690e7)) (q (w 0x1aac275489f82a2 0x125c2e58648914b 0x23e60128b2c918b 0x262a046c08d1a81) (w 0xdbc100493f8022 0x25ce14c8d0892a7 0x262e1a982550711 0x2106684867b1081))) (q (q (w 0x8b40cc4a078b86 0x23629c808c949f 0x350257cc1a11a45 0x1bcc119408d811a) (w 0x172446781e28467 0x254a5c9c1730b4e 0x364384495386e6 0x8141c54bd1819a)) (q (w 0x31c62ff86d2985f 0xe12647c20d0555 0x2512661c6d30c0e 0x17fc31849458de6) (w 0x21062e08840998b 0x59a474c8e9140d 0x339e1568a078416 0x2a8450f826b1401)))) (q (q (q (w 0x34061dd84089543 0x22c62c888b10079 0x1ec2682c0d50f75 0x1ec2684c5110a0e) (w 0xf142034d0b81aa 0x83c63d4d0d891a 0x261a68ac2351a1f 0x29ac1734d1798ae)) (q (w 0x303e60787ca94d7 0x190a68bc2991a2d 0x10224bbc3a912ee 0x18442d74d1b87d2) (w 0x34be1dd898e9a43 0x2b2510c5f71441 0x4dc1d34d3980aa 0x355e2fa85ae9a83))) (q (q (w 0x10426aecb571989 0x8143184d5f97a2 0x358e32b86d29ac3 0xadc14d816b0401) (w 0x64c2d04d778576 0x177c0844d878bf6 0x1dfc07187a88213 0x145428b80149b23)) (q (w 0x365e0218d709b2b 0x18d4318844f1b61 0x18d422786309b3b 0x45c00f84be9b3f) (w 0x2a8609d8aa09b43 0x368e2f583c30b21 0x2de26d3c5110f61 0x2c8a5bcc5151b2a))))) (q (q (q (q (w 0xf1c2c84b23909a 0x2b026d7c5c902ea 0x19b42c94db7804a 0x16f467f4dbb8cc2) (w 0x143c27f88d699ff 0x36fe2bc84be9b7b 0x2c3a48fc91f0bd1 0x123c3254dc18e06)) (q (w 0x2a8617a8aa09b87 0x76a19ec13b0679 0x12f26e2c14d029e 0xf3c6ba4dc78d7a) (w 0x99463b43d387a6 0x35d61ae88fc98ef 0x23e656088f90561 0x24926e4c07903c5))) (q (q (w 0x20e26e5c2e70e0a 0xa4c4cb43318662 0x37361e584089073 0x373e1e3817b0b25) (w 0x348a6e8c0590b65 0x233c0f04dd3853e 0x18642d748f391e6 0x375e1498b2c9bab)) (q (w 0x281e4bc8a071111 0x1a6c10089751ba9 0x18343078b2492eb 0x35ae3518d6a964b) (w 0x163a1edc60f07b5 0x314201dc03b0422 0x18643e0421197fa 0x107e2fc841e97fb)))) (q (q (q (w 0x48a155c1570555 0x13dc25844f589ea 0xa7c49d831d0186 0x72e11c81ca8187) (w 0x2f9a27bc4df1aa9 0xbcc4b94be78a92 0x31462e28da292e7 0x14da6aac6871171)) (q (w 0x1a046e745378276 0x2f5e3518bd69b47 0x35621edc5bf07b5 0x1a7c5ff4d59894e) (w 0x301e3508c0697ff 0x345a5e9c69717a5 0xbdc5c94d1785ee 0x128617b84a09727))) (q (q (w 0x1d924a2c13b1289 0x1a5c6c347658dde 0x35de6008d769b0f 0x2bea533c2c314cd) (w 0x64c5a14afb8d32 0x26f634c89bc9687 0x15c26adc6871ab5 0x2ae45f845718d9a)) (q (w 0x2fc602281348d9b 0x37a3b2c2f50ec9 0x1a5c5a140df866a 0x19ac33b82ee9687) (w 0x1234241800a9b9f 0x182e3f1860a9bab 0x101a6ecc15b055d 0x3543d149099212))))))))) (q (q (q (q (q (q (q (q (w 0x377606a87a49bb7 0x1b5a6efc0d50f69 0x19ec1744de186ba 0x25244ba4de38cda) (w 0x183452f470d8e1a 0x297e0a781530fd6 0x379633d829f12e9 0x379e0d088ef1a46)) (q (w 0x30425efc3c117bd 0x7341c44de98a82 0x37ae3088648839b 0x37b60a8814f05d5) (w 0xbba6f7c7cf0f65 0x93c5ea4df1851a 0x37ce11d820097ab 0xbba2c0c01f0b01))) (q (q (w 0xa441564df5853e 0x82c181853c9bef 0x2d7c422822d137a 0xa3c45d889d059e) (w 0xac229ec0ff0d32 0x1532194c329185e 0x1e222a6c413082e 0x4234cc26104ca)) (q (w 0x15c244ec43708c2 0x1cd45e445718e0e 0x2abe1478aae937b 0x2baa5afc18d177d) (w 0x19f41734bc9851e 0x1e40f0466f8cde 0xea2617c19b0282 0xae26fcc27f05ee)))) (q (q (q (w 0x46a6fdc2f702d6 0x150465b4dfd81a6 0x1b9c28d83789bff 0x3806241856086f3) (w 0x1582701c61f0dcd 0x188c3234e05891a 0x2e4617a8b909c0f 0x6ca704c24f0711)) (q (w 0x348a705ca7f0bee 0x30043e14e0d8352 0x1d0e0f687429803 0x383e14680ed11c1) (w 0x33ba708c3a10159 0x1a456f4cef834e 0x1244243893e95bf 0x38561b586d69c27))) (q (q (w 0x385e03880770ef1 0x16064e081630b01 0x161270cc0250af9 0x16322c2c01d003e) (w 0x32b221bc43b086e 0xdbc6e94e1b81da 0x34c1984dd391e6 0x103c02984048663)) (q (w 0x2f162548bc480a7 0x37a21d2c1390749 0xdbc4d74de98a8e 0xbcc3518c80935f) (w 0x118c30f4c818342 0x137412285a91c3b 0x1b9437386751b9e 0x137c26945a98d3e))))) (q (q (q (q (w 0x25241004dcf8a8a 0x1acc35a8bd70b5a 0x183454683fd0ce6 0x373a4a4c3750dde) (w 0x2f5e35289ff0cea 0x387e1ef85c30b65 0x301e60386df01d5 0x45a710c5070d89)) (q (w 0x183c54a4e2381da 0x334e3798cd2952b 0x176a712c66709a5 0x175c63245db830e) (w 0x38a621885e89c4f 0x6aa715cacd059d 0x6ae2d785ad00ba 0x1c22716cad31035))) (q (q (w 0x38be20880ef01ea 0xbd44764e319382 0x197414988f89c67 0x38d6046880891f3) (w 0x2eaa334c6610cd1 0xf642694e378a82 0x38062a18e009c73 0x214271dc0db12d1)) (q (w 0x137c71c4e3d8d0e 0xbc1db4e398a86 0xf6471c8c2b1afa 0x150c35284df0906) (w 0x39061b58c709c7f 0x390e26f854318d9 0x320c1d98bc30a39 0x4400a800b1822)))) (q (q (q (w 0x2345b84c8389be 0x134c33c85b69c8b 0x19e42694e478d42 0xa3c34b8aea9c93) (w 0x1f8614787e095d7 0x3892666c5431999 0x1a746e74e258cc2 0x137c08788b69c97)) (q (w 0x393e4ac81149c9b 0x1642728c96909b5 0xf946944e538b92 0x42c1d94e558c2e) (w 0xcd44544e57821a 0x46400d81149153 0x32945bf872e8037 0x24e23480929cb3))) (q (q (w 0x2e1236fc6df0c41 0x318408a811b0082 0x397609e80ac9cb7 0x1b1a155c3330555) (w 0x82c46b4e5f8bae 0x398631a81bb0856 0x235c289826118f5 0x2ae2730ce6104b2)) (q (w 0x130425e8041003e 0x168a731c1150236 0x464732c043008a 0x9545b34b9d973a) (w 0x10c6b2425384a6 0xb2400d8119052a 0x1a3457f8b75059a 0x19c433e84d296eb)))))) (q (q (q (q (q (w 0xed41db84d29ccf 0x39ae046881a9cd3 0x2fca736c08d1055 0x24941d78e6f853e) (w 0x39ce0b681d89ce3 0x1642088c0bb0221 0xab40aa86571c4e 0x35da713c32b0562)) (q (w 0x16ca6bbc2f7130e 0xf7c73ac14f02a6 0x303273bc7d30d42 0x39e65db854b0a92) (w 0x371273dc5150849 0x1d443974dc584fe 0x21341028e7d87aa 0x1caa73fcb8314fe))) (q (q (w 0xf5455c874f061a 0x2e0c10481ba861b 0xa543954e8182b2 0x18245bb8775059e) (w 0xc36046868d061a 0xb2c02280b516e5 0x2d0c1c08da90592 0x296a05ac18d0d1a)) (q (w 0x39ea52dc153029e 0xf7c52d4b738a2e 0x337e28b8cde94b7 0x7a273dc45111ad) (w 0x7a634e846508d6 0x12f21cac0cf0729 0xc7c4c64465894a 0x31c6008e83897a)))) (q (q (q (w 0x3a1e4c684bc9d0b 0x5340a88e850579 0x5344e842bd8f86 0x7c42c785f102a6) (w 0x398a4e8c153029a 0xf52742c55b089a 0x310c2cf4bcd979a 0x23473b4c438b42)) (q (w 0x2340134e898b76 0x176428386c69d17 0x1dfc4c587009d1b 0xbdc17987190eda) (w 0x1b043df81650d5a 0x3645a380270416 0xc7c15b8507011a 0x31c0a687c31d1a))) (q (q (w 0x3c00980090aee 0x305a746c0db0bb2 0x278c4c74c1789fa 0x1a0415f831f0a0e) (w 0x3a343ed80db0f86 0x54c0a68151018e 0xeec3f986c093c7 0x141c25e84c10caa)) (q (w 0x1a040a9814d0fe7 0x1af41564e8d93c6 0x29542e84e8f8cae 0x11c43a487670aaa) (w 0x164449683c10b92 0x130425183bb004a 0xc940a68961097a 0x260c2ef85d7138e))))) (q (q (q (q (w 0x1f6c74687cd0a0e 0x3c009800913c6 0x3a4628389829d1b 0x1f3c3e18d8b004d) (w 0x3a342ec85770ece 0x3c009800913c6 0xb9420c87ea9b17 0x25cc1798781113e)) (q (w 0x3c00480130efe 0x26943e64419829e 0x1df43bf84191a0e 0x31dc6b880f301e2) (w 0x46c07680410b0a 0x17640a78151022a 0x4c00489e31d1a 0x3ce6c581b1001e))) (q (q (w 0x5841928d870e65 0x1e0445d88450ade 0xbd42e187cd0efe 0x1c440ec81dd05ee) (w 0x5343c3806d04fa 0x2474689e3029e 0x362c0d8800f0026 0x3ce03080f30f96)) (q (w 0x2c2a20cc9e31605 0x31e42ac862f09fa 0x1c24079847d06a2 0x176420c81150082) (w 0x278c08d89e31d1a 0x3cc2c2811a81e7 0x3ce4f18e8d0bb2 0x3a1a20cca170fd5)))) (q (q (q (w 0x144418f871181aa 0x4c0078017134b 0x373c31049e38012 0x38e40fb8a5b07be) (w 0x28fa581c6670cc2 0x1a343f5877f05e2 0x240a880130d0e 0xada585c14f001e)) (q (w 0x534004801301ce 0x31de569877e81cf 0x5c06a80e705e2 0x3c009800913c6) (w 0x278e2eb894281cf 0x2636288898d13d5 0x373e1978d8b81aa 0x2400b80e70eda))) (q (q (w 0x35c2073c00f0026 0x3d41328261003e 0x2c1408a838b0236 0x17644c286c70972) (w 0x24340876b1d1b 0x290a749c00f0026 0xe1c3bf80ed0696 0x53c0a88871022a)) (q (w 0x3a5600780130012 0x17c427c8d2f0b29 0x137c24c8cdf0ac6 0x151448b87870272) (w 0x3a4c74687db0832 0x54c0a681f10c4a 0x2407380f30fae 0x1faa20cc00f0026))))))) (q (q (q (q (q (q (w 0x13e44418563028a 0x2c44063877f1d0e 0x240a88013057e 0x34be26f814d001e) (w 0x289c44186a90fd5 0x1a0471c876b16e6 0x126469786610cce 0x3c009800909be)) (q (w 0x1f5c073813b0686 0x34be20c87cb01e6 0x1fac26f86f10fb1 0x289c36386a909f2) (w 0x1f6607987d70bb2 0x98c6d48e890fbd 0xbdc3bf876700d6 0x1f6c3408c011622))) (q (q (w 0x4ec69787870fb2 0x53420c87cb0686 0x39c15280f30fae 0x106600780130012) (w 0xafc0638b1118ed 0xc7c340814d02a2 0x3c00980090832 0x34be2e482fc8fb3)) (q (w 0x98408a8d030711 0x34bc6c786a50ece 0xafc06387d90eda 0x189434089d11802) (w 0xa940a7814d02a2 0xc7c00780130012 0x238c1c447d98832 0x98457e8c6f089e)))) (q (q (q (w 0x1db419683231352 0x242ec898309fe 0x3592471c00f0026 0x262c07d80f10b0a) (w 0xcb419181150236 0xbcc3bf49d18bb2 0x1db447187bf13a2 0x238e00780090026)) (q (w 0x196c5bd84b91671 0x1a346208b7b8bb2 0x24009876d0efe 0x12dc6a64c41801e) (w 0x2e3c2b7841f16f6 0x31bc58187810d12 0x3104179876704c2 0x189447180c7057e))) (q (q (w 0x3cc3eb814d02a2 0x1dac4d485d9063e 0x4c3b6832d0646 0x243225bc00f0012) (w 0xadc06389d112d2 0xc7c0a6876d096e 0x3c00980090ed6 0x238e4b48dec896f)) (q (w 0x4c007800918ed 0xadc31d80c711c6 0x3842471c31f029a 0x269c24c856b012a) (w 0x45c3c3806109be 0x260c27c80f712ca 0x176407987d703ee 0x243600780130012))))) (q (q (q (q (w 0xda43f586f113f9 0x198c4e8cad10696 0x31c5bd82bf0cc2 0xbc43b3877f121a) (w 0x2c2c09d88e305ee 0x1f5c0a68151096e 0x1dac18f80e701e6 0x1f6400780090026)) (q (w 0x1a8470f40e78832 0x12de04687d28833 0x20643b540e781ce 0x53c70f8e890ece) (w 0x1a7407387cd02a6 0x4c004808d0efa 0x387426e47d9801e 0x27441a586750dce))) (q (q (w 0x1a740fb810f15a2 0x3c00986f10a8a 0x1f5c312828f0586 0x1f343c0868901e6) (w 0x24046877d01ce 0x187a40cc00f0026 0x1dfc1ba86e71ca2 0x18943ec80db1032)) (q (w 0x1df4378854503ee 0x1f5c07387cd011a 0x4c004800f01e6 0x36c1958e948fb3) (w 0x39c3e687d90eda 0x1f6600780130012 0x1e046718bb91499 0x1f643f580db1d12)))) (q (q (q (w 0x4c00780e70f9a 0x12c73f48198012 0x338c2d88a0306d6 0x188452d87810bee) (w 0x176434281f7134e 0x1e8c09d89bf09f2 0x20643b58a27066a 0x1aa4046877d0d0e)) (q (w 0x1f3431287d90fd6 0x4c007800901ce 0x1db2079c0f30fae 0x1f343ec87eb050a) (w 0x4c00480f301ce 0x1a843c040e7801e 0xed472540f399c6 0xdf22d8c0e7076e))) (q (q (w 0x14ac1c48ba904aa 0x35cc5e78a1d0a42 0x108420a841b0b62 0x1cd4583437d81ce) (w 0x28741a783590f47 0x106c6b9837d0a0e 0x39c2d88421082a 0x97407b8b7486fb)) (q (w 0xdf43b783570712 0x1e042fa8d928fb3 0xed41dc88fd0dae 0xe24130876701ce) (w 0x14b426f8d729033 0x106c210851b1cd2 0xdf43b780e7082a 0x238e3ec877f0d4a)))))) (q (q (q (q (q (w 0x1dbc471835d1031 0x1f643bf86a506fa 0x1f661b4877e86fb 0x36438348198d4a) (w 0xd0c41948e3819a 0x20ce06a87cd10e6 0x16cc2d682450c41 0x29540328a1290e7)) (q (w 0x24f40de82930522 0x39820dec15d1afe 0x26fc5138d8909fe 0xd8c1b586a90bb2) (w 0x1f640d08767030a 0x206443985bb0ed6 0x39c1da841b0d92 0xa4634386250772))) (q (q (w 0x1dac14880db0379 0x1b2440c88730b76 0xee407383b50836 0x6843b381850c4a) (w 0x4dc04441bd8fb2 0x100420180ad0152 0x134c28d8d548113 0x2ab43c380890523)) (q (w 0x2c841db876702ba 0x17d420a842106fa 0x188412581ef047e 0x16ec3b581bd0b6e) (w 0x106c364881910e6 0x18941dc80e7076a 0xa4e07689b88113 0x22417a88ed03b2)))) (q (q (q (w 0x1054210837d1642 0xa940c1823f0696 0x18840f788730b76 0x20641da81bd0b6e) (w 0x39c20d86c90772 0x1d9a044c7d90c4a 0x1f3426180270b86 0x1b2443985bb0112)) (q (w 0x206431283b9076a 0xb9a11fc0e70836 0x35cc726829905e2 0x6f404487cd047e) (w 0x106c1be8b21076e 0xd2c07384150842 0x137c14840899032 0x206407383b7076a))) (q (q (w 0x6f604487810bee 0xa6433f852d125d 0x1e0440c83b70772 0x106c0de8d730112) (w 0x1f640738421082a 0xa4635489be847f 0x8fc340876b0a0e 0x106c21081bd1ae6)) (q (w 0x310a0dec0e7082a 0x355211fc7590ea2 0x6f43e685f713ba 0x134a044c0890f02) (w 0xed451d851b01e6 0x3ce04480e7076e 0x106c20a8db31475 0x137c07380890842))))) (q (q (q (q (w 0x345c42b408981e6 0x6f632a89be81e7 0x146c2a28bcf1ae5 0x39c20a84210836) (w 0x20ca200c0890ede 0x45408780c705da 0x108420d837d1642 0x100426e80ed082a)) (q (w 0x1a7407383b7076a 0x1dba200c0890ede 0x1d9a044c0890b62 0x1f3415b802705ee) (w 0x55415480c7063e 0x141c5a389830d8e 0x130c0448d730bb2 0x108420d837d1642))) (q (q (w 0x10043b580e7082a 0x10062ec87ce8113 0x105421080891c89 0x235a201c0e70836) (w 0x140c19383371aba 0x150c66a45038a26 0x16c629f8cd48a27 0x1acc35a870d1a51)) (q (w 0x32dc30685c10ce6 0x1244204470d8dda 0x17442fe8d548fb3 0x2a2c02c8a3e9033) (w 0x289a419c29905e2 0x1aa44a18d890a06 0x32ac4d045038bb2 0x23f6285855a91db)))) (q (q (q (w 0x2802486c3e51529 0x195c513426f84de 0x1edc14f8200925f 0x27760858b3693a3) (w 0x27d24fecdd11835 0x20fa4fac6a107ca 0x2fc0944a138ae6 0xcd41584a5b8176)) (q (w 0x13c40914a9581a6 0xc942ed4123825e 0xaac06580d71607 0xa3c16788bb1256) (w 0xcdc2f086c69617 0x155c2268480966f 0x14fc67d44818ab6 0xbdc13f81da96f7))) (q (q (w 0x14761ef851c9883 0x36bc207848d1251 0x1bb45c64929878e 0x34a6587838898ef) (w 0x34be28389050ab5 0x192a6a6c5ef1b85 0x1e2a6bfc5eb0b8e 0xf640054d8f80f2)) (q (w 0x122c6064bc39786 0x92c04a448b892a 0x27ce4f986e28497 0x8fa6c9c5fd1b79) (w 0x354a11fcabb170e 0x124c6064d5382b2 0x42c3e64db38912 0x14fc2454dc3821a)))))))) (q (q (q (q (q (q (q (w 0x3032245c5650ad6 0x14546668dd18a2e 0x1592245c1390916 0x2de65118d2716f2) (w 0x15942b5853f1b65 0x384429f8dd09c23 0x2de609d8a2316f2 0x22aa6e8c02f0f99)) (q (w 0x17647054e1d879a 0x29fa70fc8131c17 0x14ec08488d71742 0x29341b583630a66) (w 0x203c35488cb157a 0x1bfa5d0c8131546 0xe044654e61831a 0x10c43b88a0f0e02))) (q (q (w 0xcdc32c84a31c52 0x27ac36084c116a2 0x1e9c4ac85111d0e 0x2de23b8c68f0d52) (w 0x1894404877109be 0x9c431147718de6 0x15dc3b84b798c82 0x1dc6407808d1742)) (q (w 0x1144714c3631b79 0x232c6aa88ab044a 0x190c24485f50c46 0x1b0c2eb85e50c96) (w 0x1aa4364831f0d8a 0x33aa244c80f0d1e 0x4f409d878b12b2 0x39fe28d8ca69cd3)))) (q (q (q (w 0x39a41d6834b1476 0x1bcc40684890de6 0x1fb43b8808d1012 0x1ccc4718e228913) (w 0x6240c7815905de 0x1ac0df81c1030a 0x1f0c3528953053e 0x706180880f0fda)) (q (w 0x2a2430180451cf9 0xc245708da91d02 0xc040e08803031a 0xa0c13d8bf30f16) (w 0x20243e18489049a 0x203440787ed011a 0x1dc44068e1f0ee2 0x24c20e0c80f0fda))) (q (q (w 0x28041d6448984fa 0x24c614a85da8ee3 0x303430a8d4d1299 0x1acc5f987850c92) (w 0xea270fc7c30d6a 0x98c5244e239cde 0xd841b38c7a9493 0x2de65bc864a86c3)) (q (w 0x9be50f826f1471 0x1f0c5468be51cf1 0x28e605a830c943f 0x15145f2cbcf1015) (w 0x2344048e6f8a36 0x148437c4e79902a 0x39f65e78b3b089a 0x39f44058e69194d))))) (q (q (q (q (w 0x1acc3098c0d084e 0xdd473c8bab0dce 0x39f640a808d1012 0x141c5e7851b18c5) (w 0xebc18f8e691016 0xbec0c686d90752 0x205434e8e7d1006 0x203c0d8808d1012)) (q (w 0x9ec73c8be098c7 0x205434e87c318c6 0x205450f808d1012 0x287e04688090362) (w 0x4ce46581331aa9 0x37d2631c48f18e5 0x312639c6a506de 0x1a8448642a38546))) (q (q (w 0x1b2e2f586ca921b 0x256a125c46b0495 0x13dc606446b89f2 0x1a7c5f04e798906) (w 0x3a262ad880a9cfb 0x11bc04688091cf2 0xb3a746c43909f2 0x3a4e32e84a50bb6)) (q (w 0x21c274ac6ef196d 0x2a8c4654871954e 0xda44654aa786d2 0x167c5f8811a9d2f) (w 0x1b044df85df083e 0x130432a8659094a 0x25645a88b37097a 0x303427185150f4e)))) (q (q (q (w 0x204c235880b0906 0x203c344843909f2 0x125c74444399d1a 0x10e627c846f0872) (w 0xd82235c8951115 0x2b24052436186ae 0x118422e846a814b 0x222e59787ec88bb)) (q (w 0x3a1a5f8c56f1671 0x1444197812512b2 0x311e5bb8c469d13 0x200a6f0c52d1bc1) (w 0x340425d4e8d911e 0x3a6607d82ce9a03 0x3a6e3d389591339 0x196426983cd0b3d))) (q (q (w 0x9142d94e9d893e 0x1a841ef85730b76 0x200a30ec61d0c42 0x2c3411f4e9f86aa) (w 0xf1404384469d43 0x3a9643e8a0e9d47 0x35e2753c0ed1c9d 0x16e44864d798506)) (q (w 0x1b0468a8d54921b 0x1aa451d88a30606 0x15a421c85649a2b 0x1a5606c86949d53) (w 0x33025f0c69d17c1 0x42c1754cc187ce 0x7ea755c6a50542 0x20120fdc2830de6)))))) (q (q (q (q (q (w 0x1bc4754487190e2 0x16ac2114ead8a8a 0x14fc2a18c0c9d5f 0x31ac10383889d63) (w 0x200a635c35716ea 0x1acc6114eb381ee 0x2e5a75bcc0d1d6b 0x81c5ba4b978dde)) (q (w 0x3ae607b83870712 0xd646784ebb86aa 0x33c65d483890716 0x188275ec1390ac5) (w 0x11ec03e46218492 0x1c5404580a3013a 0xd3c58787330e06 0x359203ec26506b2))) (q (q (w 0x1a242b78b7d173a 0x1bac33b82e68117 0x84c6f9409d8d3e 0x12b40874715861e) (w 0x15142698a631acb 0xfec26c4df38d3a 0x234646889c09d7f 0x38f26abc1851aad)) (q (w 0x34c3d74e3d8d16 0x3d46e04ec19012 0x3bc6c64dc181de 0x1a8c1f187909b1b) (w 0x23bc31085ae9d87 0x1a8c06182bb05ae 0xb6c3854ec58532 0xbba16dc2990576)))) (q (q (q (w 0x1a8c0d387c10492 0x545478ec48e17 0x20fc1778463061e 0x1a0414c85730d46) (w 0x12b433a81f30026 0x1f0625780c1017a 0xa6418782d70575 0x17c41ed801485af)) (q (w 0xc3e2c9858f087e 0x1a8c0618a770566 0x19d40f986810ae6 0x30e25780c1095a) (w 0x30c16b87c10b5d 0x1a042b986a3017a 0x283454780148187 0x1adc41f85af08c6))) (q (q (w 0xa64061867f129a 0x4c34086a30ae6 0xc3a159c1f303f2 0xb6c05d8a77056a) (w 0xc4c35b83170566 0x7cc061867f0632 0x1a0414c85730d46 0x107465a86b88187)) (q (w 0x158468486c08567 0x1bdc43983ed07d6 0x5427784f30d66 0x2f433f86a70566) (w 0x17b415f8b1101c6 0x163c21f85d7043e 0x69c10081790b26 0x1a0414c85730d46))))) (q (q (q (q (w 0x1882159c0c30026 0xad436d858f0bda 0xbbc175867f0402 0xa6405d80bd0e16) (w 0x118c06180130d02 0x15cc15985af107e 0x87c15f42b58d46 0xb5e34081790b1e)) (q (w 0x32ac6aa84c710a1 0x20b44ea884685b7 0xfb42b082db10b6 0x105c279892707d6) (w 0x19fc37b86b91852 0xbc4076810b0182 0x2ff46908a730e16 0x17d415a82d70402))) (q (q (w 0xacc41f85af079a 0x15cc35180130186 0x1df2060c6810532 0x368c1da40c3811a) (w 0x16b40a781a90567 0x3042b986a30b5e 0x163c7618ba6856b 0x12c420b85f1124e)) (q (w 0x15cc351894d0cfe 0x183406086810532 0x3b0c1d942db856a 0x5e416b85930072) (w 0x30434082990ae6 0xc3e2b98ec285af 0xc3c3be88bd0edd 0xb6c15a85f50182)))) (q (q (q (w 0xb6e2b98da305ae 0x1c2c41f805b0565 0xa642b982db034e 0x340c50c42b38182) (w 0x1f4c73a83cd1196 0xacc0a780e7172a 0x16642bb82b50bea 0x3232159c2990d46)) (q (w 0x100c3bc42b58d02 0x1a8c1f3879085b7 0x2c30785f0861f 0xecc5d383c90b1e) (w 0x250a189c6810ae6 0x2c9464187ad0a0e 0x22420a841b0ef2 0x164c2c6817b0bae))) (q (q (w 0xb5c10089190626 0x16cc2d68e75034e 0x1a0414c86a30b32 0x15cc159830f0182) (w 0x1f9a044c2b307be 0x16ec04440c181ce 0xace046884e8113 0x254c4c381791621)) (q (w 0x37744c642d78d02 0xc5e34388c28627 0xb6a18ccd8b0f55 0x1fd21e4c0e301ca) (w 0x188417743db811a 0x2a0c54b43eb8b6e 0x1a8c2dd85b287db 0x118e16d81a90ae6))))))) (q (q (w 0x1ba2019c033088d 0x13fc45244af92b2 0x123c20744b18946 0x8a421688d689df) (w 0x2dfc1c583870d8e 0xc0c6874229994a 0x203459c881289e7 0x1b6e09e8ccc8c43)) (w 0x1b0c66184331159 0x139435486871146 0x28ec22b86a90d8a 0x4339196)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224853684822022),(1,216055242866692),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,180229),(16,26391030702085),(19,1026920227353051177),(23,1044953874766020741),(25,584374197137547174708000391333),(27,77075810226505036154028182),(29,604186074354943536044875063464),(41,1044953874766004359),(43,13825794191),(62,2292073236459950955861358535573508),(68,127008962437301),(69,31133566358615309953417220),(70,87),(73,122607224619151),(76,6778658893),(78,77077802650515278864507046),(82,477901076192234601914083410056),(90,2089330851418605121776286324563972),(96,1966243),(97,117657543164036),(110,95507501207548605684162565),(111,434205),(115,1335409),(116,12080873621),(117,1071984270166769830),(121,74357387384380798763606178),(126,67076987822125),(128,6510092341),(129,131953475846165),(130,8523710524),(132,4169455102501000265774),(136,117657878831238),(145,465521675725580317569332691084),(149,8301958157414907936913),(150,68010194790009567702106260),(153,8523726871),(154,3689691126247949672454),(161,9002961468658854166676),(162,14966317111),(163,130857387729111),(164,70124486754715918436475046),(165,9261373532570748764310),(175,55531914207237),(178,10773132750418941878276),(179,10773348923201055662084),(180,10773389486384832880644),(190,810742502202318980),(191,1026919682631073957),(192,1026915284316102788),(193,1026919682631049348),(203,17531416839961858464342022),(204,10847144907794660253702),(213,609138438975003871658447847592),(214,1035923583082487942),(215,1035927981531652230),(217,4058770141607484596265),(222,62129185718355),(224,574473699764948415595441807412),(228,1153061707239112815),(229,126455716831369),(230,1819524072808513580),(232,5152264411579719355755028811137174),(233,73751411787513494880026761),(234,1062975419496824969),(235,9445818463006959730857),(244,77077212323189069018480783),(246,220455974060076),(250,3689763195391155224652),(253,8892402629996791210129),(255,554007632735428646),(256,102266259734690),(264,68010120926460533521105029),(268,9002839869819446468756),(269,2393596711172995571834372174790660),(276,3394606278064476790844),(279,531454995955310607),(281,8892344059559182409885),(287,292188005484501479010679341142),(293,16040190086),(297,27203819665191654117482543),(311,633883637574137173534135525521),(322,8523358261),(325,33551012273072582468943916),(328,69826572492892),(329,1237129),(337,7748474768760792842387),(341,29140413947945),(345,16107880560),(346,8892375604550803300525),(347,846777897163456660),(350,1098979475087654964),(352,828761848849604741),(355,2324537473809313357832),(356,34088551759894),(360,819740900598718518),(361,38387490413871833339609132),(363,69218124476438118428688546),(365,131951194325124),(366,9113538349759926034580),(369,9076766473643772076103),(370,855785096552431766),(374,434198),(387,490943490231140372),(388,495452590638030889),(390,11510574386814464906961635403668438233048190074884),(391,8560329705974398378119),(393,756690503332069405),(394,1004372544080191591),(395,16040583295),(396,105563585773628),(397,67077793030189),(404,35737685041172),(408,2213848004916915970054),(414,77077322904561673680732317),(422,27203708975711765798461486),(424,6510190609),(429,6510272567),(432,38385719337267581029810204),(440,1148524020670759074),(444,633902377916621053003873837097),(445,1044943978355105801),(446,7932757550916841644097),(448,531481387455733807),(455,508950742452011053),(458,218256615055366),(460,314473646569880349956882513964),(462,819750800968704151),(465,8302025743298712838329),(466,8302034753247350333585),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(484,1080963426908545158),(485,125358017388676),(489,31133160660864922755940356),(491,1837535724216926286),(493,14362673192),(500,1035945575865442438),(501,345767763420894166528340899250384013672598),(502,1080969473349263401),(504,250091091644622525645348741157),(506,97315302416439),(510,9445881521099197178046),(512,508962286787174420),(513,80273342496881),(520,224306412503116),(522,923326993851793540),(524,1040455773166313638),(525,932334193106534532),(527,34156250045217882449068076),(528,986377388634980484),(529,17531343052985563626119172),(530,119860593524899),(537,4685977453959947206716),(539,9003056068993060839629),(540,121510062096436),(556,38387453479846891496267846),(557,572024230469492830),(558,77380661294731738014687439),(559,1153061706366836926),(561,72544072604072982896328836),(562,6174179347),(565,633902377916765230322947842246),(576,12396716474023572766736),(580,70124818809616195195641989),(581,633893310161429836368423559220),(592,77077322904560024413290656),(599,1080962877085319250),(600,6308978714),(603,1753251),(610,28715308994614063085436932),(611,51682885550102),(613,756690503667785768),(614,1103494072113733764),(618,999917878962077846),(621,123709488226454),(624,794711),(627,6376087572),(628,123157382692885),(631,8892375597402568556680),(633,32945590051500394952376348),(634,122608030015634),(635,127008694296791),(641,572022031446220829),(649,74357239914028594649227399),(654,8892371098751481864388),(658,14905203422929881440260),(663,8892371093803142529220),(664,224851604447249),(667,9408852893623184072861),(670,3763527634444456624148),(678,123160269340877),(696,21103786620223667493201326541576912900),(698,15436906723),(704,55531914305541),(705,508962289807294500),(706,59380405968901),(707,6510272532),(708,884827),(709,9076798001593970114583),(712,1062977070777794724),(715,1071984270166614182),(723,1031430430090764457),(724,633902377990552206066352316566),(725,55531914371117),(728,74357239927539943622721671),(730,8523422683936004055175),(743,8855450585157538005104),(744,62128782958640),(745,8412530535465772695652),(746,37936372719621),(749,17531453724441157293981700),(760,131957301805228),(761,130307430383788),(771,13503521126143398363185),(773,38085258954455229361668140),(782,9372026984762030350542),(783,1080995317645164718),(784,8855464075058248974388),(785,1144045712428351662),(789,77077913200372033191690400),(797,1112492474403037348),(798,69822679662614),(799,434184),(820,1103486374659940518),(823,950363987329343654),(834,7248240693),(842,3394552232119497826310),(844,756683909819277361),(860,139654822838458),(869,9003096602489420095684),(870,3689700137295495086084),(871,7248289851),(875,69826371108926),(876,105010273116201),(877,77379554463065167384551569),(878,3689754181594427990037),(879,8855513638300898812078),(883,1153061708313116862),(884,1080949679992750100),(890,7248535643),(892,49483258363945),(894,213856219611140),(895,8523276326),(896,213858904293420),(897,218254266122244),(898,9445602263833815408807),(899,222652312633348),(900,224851335888900),(902,77077913371531361771659426),(904,6174507037),(905,15089616805076205092868),(906,105016045478050),(907,77077876329391983673786468),(909,3252517),(910,3579087227947159961604),(912,3350821),(913,3186983),(915,3252519),(917,216057927548972),(918,213861052039244),(919,217707194990636),(920,216060075294796),(921,222105241501740),(922,224854020571180),(929,175375997321260),(930,633902378027445676620377243712),(932,3252549),(933,3318085),(936,3252551),(938,222657145061452),(939,218259904036963),(940,217709342736460),(941,224307217989731),(942,3318097),(943,4132507566210250539024),(944,69826907979841),(946,9408924951217222000800),(947,756685010740740136),(948,9003096601389706879145),(949,1026900988382969956),(950,864771401797632064),(951,1143994578694602878),(952,633883637795466583818462560413),(957,55617340012335922936791142),(958,963850593599782998),(959,819735405523927094),(960,1035908187637710950),(962,9445881516150992003248),(963,657604719426961424),(973,314470926154686278019762872375),(976,70124486732196270763475077),(977,4169401060403641172012),(982,1008886589873487968),(987,74356059178275094828253334),(990,9076653871010986516646),(994,14026547294),(996,14966988897),(998,810728206269186100),(999,486444288650321940),(1000,91817140215858),(1002,53330340913172),(1004,8560212596989648576648),(1006,1040457422433869993),(1008,30240126844950),(1009,201764276387884),(1010,34088551882790),(1012,9445881518899099844731),(1017,9003042556540749619220),(1022,745532),(1027,73752924623199419241889884),(1032,224306613829708),(1036,69826572312624),(1041,22542538678277),(1044,18135842856281024290144260),(1049,1148524020133961863),(1052,3557064723),(1053,8892362091552226476165),(1054,72844643581776435227148424),(1056,72846303919357355160314006),(1057,9408924972109419520162),(1058,32989040254996),(1062,62129655373895),(1067,1031427681043259561),(1071,727944410211966414434402107398),(1074,8302030241949530955840),(1077,31888924573737),(1078,292763115857453076),(1080,864790094971068468),(1081,628947897750361596845895565510),(1082,9445818464106941382765),(1083,6936804533563372576901),(1084,69826907979838),(1085,8523595831),(1086,69826907979835),(1087,7248511044),(1088,1013406683718885509),(1089,77077323026176458423279776),(1090,6510272582),(1091,4027015221),(1092,4026982453),(1093,218265139085364),(1094,4353895510643671613462),(1095,8523620407),(1096,6510329933),(1097,22541464928263),(1098,1153061708313116883),(1099,67624126308374),(1100,51682885394454),(1101,531458844581601302),(1102,1076480171736342663),(1103,1148519070989205558),(1104,9408839395470833500310),(1105,8523579452),(1107,8707908163813707767861),(1108,3691421725),(1109,531485236082286662),(1111,1049444273005002792),(1112,594281345004011761899538546821),(1113,68311392817365298125914152),(1114,9076843046387410722982),(1115,1040450275608510614),(1116,69826908110942),(1117,30240126828564),(1118,8523726935),(1119,968383332164452484),(1120,6510116893),(1122,9445818464106471358633),(1123,1148541614467235975),(1124,745540),(1125,8523726910),(1126,1112492474403037332),(1127,869296994543542434),(1128,3691421701),(1129,609136019684333933426464112808),(1130,69827176415294),(1131,3320765255823988736044),(1132,7932928714643804070023),(1133,9002857885867424587923),(1134,9076626847213796114495),(1135,1112492474403037317),(1136,9408695262688423854230),(1137,27179261958),(1138,88255311515560969450618884),(1139,69823350890544),(1140,69822255308815611368489092),(1141,8781695141206178586793),(1142,139652338819101),(1143,1148522920622260386),(1144,56631627382820),(1145,70124818818631641123307656),(1146,572022030372397118),(1147,950360688727212182),(1148,3689619059860033404934),(1149,4563820564),(1150,6510215245),(1151,8449437547607555735699),(1152,1144045712428294318),(1153,72846562326919316090921136),(1154,663629),(1155,8560158544446727987336),(1156,68916926151806324590157960),(1157,7932928714643804045462),(1158,1085494519158989007),(1159,8892199939422498898056),(1160,62129185718332),(1161,53198639728292136364343429),(1162,4685936903971114770473),(1163,62126769537041),(1164,74357940935341591244529842),(1165,7248248891),(1166,33854018585810625662386222),(1167,33853944789819433645621292),(1168,8523358256),(1169,22542538801169),(1170,609136019573626447386241253544),(1172,4868352778273934498844268976734341),(1173,32989040255012),(1174,3689754181594427990020),(1175,62129185456179),(1176,16624611785777595736539140),(1177,531458844581601318),(1178,463926291520200745),(1179,8523620432),(1180,59380406648900),(1181,75566866777478066511241399),(1182,454892702644117542),(1183,981897982156013608),(1184,11879309377),(1185,8523710556),(1186,72846082535910472508784797),(1187,1080989267109191734),(1188,631423777865825845540898136226),(1189,9445818464106941382829),(1190,1148555905367113890),(1191,4362510384),(1192,67077793128493),(1193,869299743725289634),(1194,999917878962077704),(1195,62128917299217),(1196,12080873493),(1197,14026547292),(1198,73753035317191151377662044),(1199,8255143956),(1200,50581091942420),(1201,77380144857964065150337196),(1202,2751643665),(1203,6174548021),(1204,1237012),(1205,67076383940677),(1206,11878801470),(1207,9999974468),(1208,9002857885867559002276),(1209,1040432131384615062),(1210,631419546256495266526410383522),(1211,348489191507637136154797062633595545272438),(1212,3691421732),(1213,864790095776677928),(1214,4353927053983474966566),(1215,9408965512754617892927),(1216,7986839644),(1217,7248510996),(1218,59380406452284),(1219,869298644079460514),(1220,851279847053607069),(1221,62126769496111),(1222,4026769428),(1223,6174572604),(1224,1122324),(1225,37386952409108),(1226,131951865233429),(1227,3557179428),(1228,450613),(1229,13221117972),(1230,53331817111572),(1231,14831730756),(1232,6510329885),(1233,3557105669),(1234,1548317),(1235,1013430876867518624),(1236,827469),(1237,963849490866184201),(1238,3691323399),(1239,9224241334949502181530),(1240,1220630),(1241,77380144655275140729553056),(1242,9076770979995400183955),(1243,531454996156563478),(1244,1122326),(1245,531470389453570070),(1246,33854018585804027250196524),(1247,67077793423452),(1248,3556835333),(1249,62870636653085369849487502),(1250,6174507059),(1251,50581561843732),(1252,8523260544995784310824),(1253,531460493849042982),(1254,67076987953229),(1255,31131795439656287464644612),(1256,609124836788429574634028155030),(1257,4362469405),(1258,8523538497),(1259,8523317277),(1260,1148550411634647238),(1261,77075810226508334890238102),(1262,9371914363979785339006),(1263,9445818464106941358256),(1264,105014636109975),(1265,15905841244),(1266,633883637795502616463772221585),(1267,100066027552789),(1268,633902377326298265033976938658),(1269,5503164436),(1270,569521335144996176270544142472),(1271,14362534021),(1272,4563894325),(1273,348491517940618170734860895817538190180496),(1274,8523409190731657134287),(1275,9076811514592278274246),(1276,454893802491289620),(1277,972895730301067411),(1278,609136625549358428175966994583),(1279,9408965501208202059959),(1280,869298643609600157),(1281,531485236082286630),(1282,633893309312739995191453434013),(1283,10773348929249242054660),(1284,6789217052028778020901),(1285,633893310382804295846452625564),(1287,38387490413869084560539692),(1288,58337681387915716360143005),(1289,8560329707622524969126),(1290,69822679752751),(1291,8523358268),(1292,5839044630),(1293,8523538487),(1294,7583834157),(1295,77380144655273487770222633),(1296,4686027002355162865734),(1297,77380144799408473029337248),(1298,77379554476576516559077533),(1299,67077793423420),(1300,423386197419933718),(1301,62129185521700),(1302,633901169285962898889598427296),(1303,32644317894850811370258476),(1304,633898145016036472505312231584),(1305,8523251547150365376687),(1306,1076425189040603206),(1307,896281203945783334),(1308,94294625376784096517991981456952964120904492722208772),(1309,8523595838),(1310,8523538494),(1311,9408708773487305965734),(1312,846777897163235461),(1313,9408695262138332397718),(1314,846777897163456533),(1315,9076843046387410083975),(1316,62125158744081),(1317,14966317118),(1318,69826572509278),(1319,10847144917140509089798),(1320,77380661366797577248817318),(1321,1022420481855627428),(1322,1783487578738401321),(1323,77078245412924138787963070),(1324,1022418282630906004),(1325,6936696433976968110220),(1326,9445818464106740195504),(1327,1085495069048594558),(1328,8302021240249378193558),(1329,9408852906269715513494),(1330,9445602261633180622909),(1331,534855084039827981211637301380),(1332,9445881518350417797303),(1333,74355727132375418844209239),(1334,8523224525002509566087),(1335,26575872078),(1336,8449437547608159715461),(1337,9076874545743393079471),(1338,454892702778163205),(1340,8560329700476370092167),(1341,14966841471),(1342,9408852906269715611798),(1343,572019282331623472),(1344,9408965512753543241791),(1345,1080943079768596521),(1346,56627600588807),(1347,8892402629997261234352),(1348,56631627399206),(1349,1148524020133961878),(1350,9408924972108614082722),(1352,103915929854108),(1353,9445881518900173586611),(1354,3557064733),(1356,819740898450972726),(1357,633902378211998707192077582498),(1358,4169455102501000355844),(1359,77380661380311127124476073),(1360,77379554359464781218594973),(1361,8855473082259450224692),(1362,62126769553425),(1363,8855473082259449765940),(1364,522466313918402277334697787524),(1365,62126769553453),(1366,62125158727697),(1367,454896551404675113),(1368,12684107824),(1369,9002857885867424759941),(1370,4624934140076169162931527503552660),(1371,59380406648868),(1372,373841655125557252),(1373,7584096333),(1374,67077793497165),(1375,3689691126247949647876),(1376,37387422310420),(1377,1107989974287311011),(1378,131399223705648),(1379,91820294275113),(1380,869296994543485073),(1381,7674638256168252833814),(1382,218256749289476),(1383,8523620444),(1384,64875347238962),(1385,450580),(1386,8523726913),(1387,1837530776884428881),(1388,1825610005946730888148992617971740),(1389,1220695),(1390,968383331761438748),(1391,2751700997),(1392,463926292258414633),(1393,794715),(1394,77075773310498890396647488),(1395,69826572197929),(1396,62126769537065),(1397,463901001746030614),(1398,864776896536789056),(1399,237590),(1400,450589),(1401,139648446742583),(1402,59929558360084),(1403,6174760980),(1404,8523251547150365376681),(1405,47833453936695),(1406,508966136890007593),(1407,64875347238931),(1408,32644391618763516815966236),(1409,151045309478389147428267900932),(1410,19),(1411,224307956162652),(1412,6510215247),(1413,4353679328514769453078),(1414,8523620443),(1415,217707664891948),(1417,531470389923471382),(1418,60480052543558),(1419,450568),(1420,4362526768),(1421,463924642386993193),(1422,1148536666665402575),(1423,62128917282895),(1424,981897982156210240),(1425,48851522449235982902421147737856999447),(1427,7674638256169058181253),(1428,292187097019033137788999819302),(1429,9076667383459068944534),(1430,3689718120907678990340),(1431,3252265),(1432,4501537032623471763506),(1433,531458295094239270),(1434,572024230805094497),(1435,62128581353501),(1436,62129185767492),(1437,794704),(1438,69826572492860),(1439,117268165960611931365933084),(1440,508966687786893361),(1441,56628540219439),(1442,594278925824170941534547869856),(1443,62129185759268),(1444,30240126869509),(1445,531478637602889783),(1446,4362461201),(1447,6174507067),(1448,6174498845),(1449,9408965508355497582782),(1450,4353940564784772931625),(1451,572024230804594735),(1452,572022030170726447),(1453,9445818447610508075117),(1454,77077913330981370322133154),(1455,531481384569946153),(1456,185273749717068),(1457,73751559392992931148497044),(1458,6174572597),(1459,4132476041012858945552),(1460,1040453574210543826),(1461,572022031244574779),(1462,604182446138422438739300499484),(1463,60480052568102),(1464,981902380337037398),(1465,1013431426018992285),(1466,292768064330891286),(1467,531481387455406087),(1468,5192925804921273141655915116216513),(1469,9076811514592278274198),(1470,531481387656945711),(1471,6174548027),(1472,335877),(1473,59380540940324),(1474,3726656676937343221764),(1475,531481387456012367),(1476,75319768064038),(1477,860252403705200678),(1478,77380661380308928101482672),(1479,59380540940356),(1480,77380661164111953510400169),(1481,8449478080004202184840),(1483,9408924972110560370878),(1484,6644531220),(1485,1148550411634622679),(1486,531481387657347079),(1487,572024230804987983),(1488,1080990366486749236),(1489,4501537032623471607829),(1490,8523358267),(1491,108312969494662),(1492,532539),(1493,9445881521098123124919),(1494,6174203923),(1495,8523620414),(1496,10846928735012546469897),(1497,7932969250889076744342),(1498,91812442480648),(1499,9408924972110560551080),(1500,6375858196),(1501,7121262964898364047376),(1502,9371815281487770419216),(1503,64874877435942),(1504,3691323409),(1505,981902929958592674),(1506,64877494984723),(1507,33853944789827131569438764),(1508,4353895502397200211990),(1509,14832099425),(1510,3320801285721727492102),(1511,794718),(1512,27447697414),(1513,495452588557656105),(1514,69823350825001),(1515,9408852905718818807991),(1516,1040481),(1517,972895731106373767),(1518,9408947493957323702462),(1519,11953940570310168903684),(1520,77077913330993465621053602),(1521,508962289807368260),(1522,123157382676532),(1523,1148538315932745878),(1524,123314603064809023437594630),(1525,8560329700476840444040),(1526,8892371093803612373128),(1527,6510313551),(1528,62129320009796),(1529,1085473625552068770),(1530,8523595841),(1531,906210194089666827543604756526),(1532,62129185620016),(1533,123709689569415),(1535,77078245444448234050519202),(1536,1098981675520778292),(1537,9261364504478491115668),(1538,9076798001593969074199),(1539,631419546256445733528854118550),(1540,62129185718340),(1541,62129185759300),(1542,981897982156111924),(1543,9002839869818438942748),(1544,1080983771162443888),(1545,1837530776884445274),(1546,8560262142083711697029),(1547,7248552027),(1548,4362469421),(1549,609136625549358428175966994566),(1550,8560316189677488537798),(1551,59243416400319521383055493),(1552,722989929860829607499663720452),(1553,633902378359595187678180262094),(1554,67103352950434537419497510),(1555,972890232742617221),(1556,139654822863034),(1557,999917878961954951),(1558,69823657410009289765077124),(1559,4706073680802127392052589865738396),(1560,77380661420849022000152751),(1561,8412548563055132721192),(1562,15089670863666976956420),(1563,671773),(1564,745501),(1565,72846082535909922618753184),(1566,531481387657076783),(1567,55531914534989),(1568,72846340790325854235574436),(1569,98531808225646263629693006),(1570,33853944789819434383802372),(1571,4353895526036834500615),(1572,255033179546539802133392408580),(1573,531481387455881295),(1574,8560118005452541853745),(1575,8187953229),(1576,132506520756388),(1577,35738154803217),(1578,4362444817),(1579,74356059178275094828277929),(1580,1148538315999994054),(1581,59379802447925),(1582,70124486754715918167769221),(1583,4362526758),(1584,6778748933),(1585,9445818460808205148336),(1586,67077457584181),(1587,6789217052029113639004),(1588,6510313559),(1589,69823350890518),(1590,9445746397715736682656),(1591,62129789771824),(1592,4686022498755535159343),(1593,7932969249239809179798),(1594,14966317121),(1595,77077913376038260135559344),(1596,62128917282833),(1597,19345063877848428137775132),(1598,2292162378420420042062853606539301),(1599,7248248883),(1600,1040435979809628329),(1601,557138912068617926374031491174),(1602,8523620381),(1603,9408879915220948394153),(1604,1157565304919687264),(1605,12684615772),(1607,490925348289396781),(1608,69825297309758),(1609,6678478045741919027240),(1610,9445818460806795624559),(1611,6174687285),(1612,572019281391935567),(1613,1144006670839177256),(1614,90716957876316),(1615,1035925232349929606),(1616,9445818463007429894320),(1617,8449437547608159789189),(1618,6174548013),(1619,9445818456959444770976),(1620,5503483957),(1622,3557007382),(1623,4501537032622733451317),(1624,9445881516150320775343),(1625,9445818456959444811991),(1626,1148545463832297679),(1627,9445881521099398504670),(1628,17047142519),(1629,1071984270166999255),(1630,9445881514501254799550),(1631,9445881516150522241214),(1632,8523368657784918950023),(1634,572019282331172911),(1635,8892199937773231456420),(1636,105011279749170),(1637,3557179421),(1638,77379554463065167384281233),(1639,64875347238965),(1640,8523276341),(1641,72846082666534654589804701),(1642,9076798002144061571207),(1643,4362526773),(1644,1130525566757953671),(1645,62126769496081),(1646,4362584093),(1647,8302034751047588905117),(1648,9445881516150522306720),(1649,69826572509246),(1650,69826572509239),(1651,722987208043732520057752944644),(1652,10773132750418941878293),(1653,2751627281),(1654,2751701009),(1655,9408884439712303341743),(1656,405366852517634096),(1657,1071984270166909094),(1658,14362787959),(1659,1062977070777794597),(1660,12818325564),(1661,9076798003793396162710),(1662,8892375602351109079176),(1663,69823915520293541906776200),(1664,8560226107784503722066),(1666,139648446742549),(1667,7932955736241568268438),(1669,123155772080149),(1670,8302007723402040770693),(1672,8449437548707872800916),(1673,1826913),(1674,4685896383669029208092),(1675,74356059200793093166407842),(1676,8523224517305122979973),(1677,574473699359187614263772512390),(1678,8744801651410700206278),(1679,963856088674582614),(1681,8523251547150365376678),(1682,9408852905719624155286),(1683,77380144799411770892746909),(1684,217707664769068),(1685,1837528577726980174),(1686,9408924972660920205478),(1687,794701),(1688,727944410211952903635519995910),(1689,1040457421293019305),(1690,1080990362929848399),(1691,6510116924),(1692,62870636594533626085965959),(1693,423386197889835030),(1694,51682885484599),(1695,8523538514),(1696,58337681405931764137042065),(1697,8560068465856640852101),(1698,50581092057133),(1699,131957436235919),(1700,9408879915220948369577),(1701,67076383842349),(1702,9445818460806594298029),(1703,999917878961823879),(1704,999917878961578119),(1705,2292162378722577750525911377485865),(1706,8523726942),(1707,9076843046387409870887),(1708,7919591511),(1709,572017629976780822),(1710,4686022498755535536175),(1711,405366852517273606),(1712,508967238280519717),(1713,572022031244574771),(1714,968389930576437382),(1715,277332120254906584634660798468),(1716,2271852729299684337512623165022254),(1717,71939646596753318401589398),(1718,1071983720276615337),(1719,8412679160296561352741),(1720,1475820599486753849348),(1721,1008926177124515936),(1722,572019281996005441),(1723,73751596254952032952402068),(1724,77380144655278989489971345),(1725,4353927053983005065238),(1726,999917878961954963),(1727,77380144817418472820965545),(1728,8560118009301034123397),(1729,17047535735),(1730,9445800424966601416864),(1731,508963389318815791),(1732,4686022498755535536207),(1733,491549),(1734,26642407428),(1735,810740850853576720),(1736,55012803184930330922893340),(1737,38387564236875824477093932),(1738,1013431426018943123),(1739,1475915176178910044164),(1740,9076870067985174806567),(1741,6510231572),(1742,34156139333228242800082960),(1743,62129655373872),(1744,45081453297669),(1745,1044961022799421573),(1746,4161200166),(1747,123155772080221),(1748,463901001410486280),(1749,463904850171043881),(1750,7584096273),(1751,129757741392005),(1752,3542180230654153293840),(1753,8892344073304956895284),(1754,56629010030633),(1755,270245117183557637),(1756,3556950024),(1757,1112516666678870180),(1758,418877650191630380),(1759,454917993693224980),(1760,292768613348335620),(1761,7932924209393097015348),(1762,8892375584756775329955),(1763,67625468534804),(1764,8560118009301034107025),(1765,42540285907390561996526975170991505576),(1766,70126110189806989656260740),(1767,532509),(1768,574469467897412983883866095668),(1769,574474000815771167788012716168),(1770,123709689569413),(1771,30226170995112636873490436),(1772,238718270792957957),(1773,10940022805),(1774,92369446043669),(1775,126454307012629),(1776,69826371133505),(1777,1022421581367271574),(1778,631419546256301607894142754978),(1779,631419546256306113692793381026),(1780,9408920465212465315952),(1781,77380144830941916288123055),(1782,1107986675685154966),(1783,68914527588602759904198676),(1784,9076653868810755031091),(1785,77077323008161509486805126),(1786,9076653871010919268502),(1787,32989308690452),(1788,77380144655278989490167977),(1789,73751596286481079238762665),(1790,3557007368),(1791,77380661420846272550281435),(1792,9445746396616225120463),(1793,633902377990588238712735776942),(1794,9445746397716005191885),(1795,5192925804921273132636621099106478),(1796,35738289037353),(1797,572019281996062761),(1798,8523251547150365376647),(1799,9408695262688422813719),(1800,5192893613643958075434050079948852),(1801,981899629007347752),(1802,69826371108911),(1803,1080956829100482672),(1804,486444291670188037),(1805,10133872669),(1806,896281204415586405),(1807,5192928283823850728881679311994932),(1808,8188076092),(1809,5192893603971444587754762314080418),(1810,1103503968993730758),(1811,8560320682272401825812),(1812,4685891872372753285164),(1813,14647246249521339219972),(1814,117659958689812),(1815,405366852517289988),(1816,3320765255823653003272),(1817,7121298996998146695318),(1818,14362771508),(1819,77380661420837475651690679),(1820,1108009217821393103),(1821,1237045),(1822,17047404663),(1823,8560302678328783331490),(1824,572024230805119023),(1825,1153045214095073440),(1826,119861130412236),(1827,71939609662750368669941926),(1828,9076820523440800456902),(1829,1148541614467727558),(1830,69823768085967384958091398),(1831,12080873494),(1832,123709488226324),(1833,1062975419295539364),(1834,9408884439714182652111),(1835,7932987261437885997188),(1836,217709476847662),(1837,55531511857172),(1838,68009752068149049088393352),(1839,15905554492),(1840,69825901027369),(1841,50582769991700),(1842,531481387455291399),(1843,999917878962077875),(1844,8301904126864232185897),(1845,14362787894),(1846,14362869824),(1847,1148540514955853876),(1848,2854830263308628770696336384751953213998252192),(1849,55617081735402543207481477),(1851,127558852304982),(1852,69823768085966836678950964),(1853,28715308972093318854197292),(1854,77077913330981370322059426),(1855,9445818456958974558303),(1856,463926289976598566),(1857,12684328980),(1858,436901396831895572),(1859,6174507028),(1860,12080128029),(1861,125356473065513),(1862,819754096751550516),(1863,67626206666772),(1864,7248551956),(1865,292178936622176783153389289476),(1866,9408965510005369061569),(1867,8523726903),(1868,531454995955236871),(1869,810733701343887412),(1870,609133602681357485810545123411),(1871,819754092590522420),(1872,314472437459624834633827098710),(1873,8707854109071897763973),(1874,314472437385806328193257930796),(1875,12080873623),(1876,77379554490087313092378676),(1877,968375087236694163),(1878,631417430082859082966994518068),(1879,2048766024654777453000669905854468),(1880,8302039254097393516596),(1881,100067638149143),(1882,633902378211994207992644591822),(1883,42540468488705282472966091765959786548),(1884,4362584119),(1885,532535),(1886,68010268698602297355378833),(1887,74357535061933774001586313),(1888,963869286773473301),(1889,1044962122311065735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755655 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2e33986b512e9 0x5ec15d829d0805 0x1efa3bcc2b70d02 0x226c6da87c3198e) (w 0x39c3f3814f029a 0xd2c5cd87df01ee 0x1a3407387e702a6 0x297a3c8c3750f8e)) (q (w 0x1f0607387e70b7e 0xdc61b88791096d 0x2dcc30983d908d5 0x125c2a284df0ac2) (w 0x39e07387e70dda 0xafc340808b0fb5 0x398c06380cd01b2 0x2f3c59d8d2f089a))) (q (q (w 0x39c3eb83890a0e 0x1f0c00b808d0efa 0xc8c195832f065a 0x240a88013063e) (w 0x1f043ef814d001e 0x1f2c1a58cf90d92 0x1a0440382be865f 0x31c06d84b90f86)) (q (w 0xeec0a9814d02a2 0x32dc11d894c82a7 0x293c167423b98ee 0xbd462b4791859a) (w 0x1bc42a28e028f83 0x1a943e083751a92 0x1f9e5978d288fb7 0x1f8a34ac6950981)))) (q (q (q (w 0x1b0a303c607142a 0x1f8e19683850412 0x201e64882351171 0x24a41fca5f0181) (w 0x37140604093848e 0x92612486de848f 0x37ea36fc3731c65 0x1acc71b48a58682)) (q (w 0x230e26f8e00915b 0x16c20f4c46903d1 0x171463144698956 0x147626f851c8b63) (w 0xb5a22ec54b08b9 0x1a7c4a442d786e6 0x25262468e78924f 0x320a235c54b08d5))) (q (q (w 0x1a5c6bd4975884a 0x285634b8c46941b 0x24a252fc64f1d39 0x94c6b4492980ee) (w 0x29c11e809484a7 0x278c0eb4a77815e 0x233c0a44a8f8a22 0x684640836f12a6)) (q (w 0x125c63b4149848e 0x254c17a8af8952f 0x9fc17a81da9623 0x17ac0198c50964b) (w 0x280409089ae8067 0xf0c36541218d6e 0x1bb43598dfe8d6f 0x26be28a8cd28d97))))) (q (q (q (q (w 0x1ef25cac8ef1535 0x1a7c5ca47bd91de 0x17b413b8ca0972b 0xdc419788ee97fb) (w 0x315e5468c76988f 0x19cc4a682390b5d 0x2c16d42398d36 0x320e103810498c7)) (q (w 0x243427b83c312e9 0x25d631285990a3a 0x139635584e50d89 0x2ffa102c2050afd) (w 0x32360f981f90c3e 0x3246178895305cd 0x32ae18283030599 0x1a842b985bb1169))) (q (q (w 0x1a742a28cd4916b 0x1a406c81169987 0x11442298d54998f 0x113c2268d5488a3) (w 0x33e60868d0699a7 0x32ac10785df15b1 0x169256cc6c50d82 0xab2681c22d046a)) (q (w 0x299614782cd14ca 0x3662684c6191299 0x10f460e4d0f8ce6 0x6344464d21880a) (w 0x337c5e1488d8d12 0x1e8603b87a09a53 0x1c126a4c17503c5 0xf0c3ec47059522)))) (q (q (q (w 0x27cc51682888fb3 0xdd41d783ab0426 0x27ce3778b8c8513 0x245648a83cd1849) (w 0x50a516c6631805 0xa6448541438cce 0x2e3629587589217 0x31aa601c1731b91)) (q (w 0xda45684c6b81ee 0x35ee0d08dd29ad3 0xdbc4a988cf1ce5 0x371612b8c189b33) (w 0x88611084450be5 0x283c63d811d0961 0x21f421385e50c06 0x3ac44a186c51aaa))) (q (q (w 0x384475484f90a36 0x1a241c186a91cd2 0x203c26f8a1f0de6 0x1bcc2e587ed0b7e) (w 0x16ac08244b19c6a 0x252c11d45e58bca 0x183436586e71b66 0x254211dc6ed0f86)) (q (w 0xfc42bf4dc98d52 0xe1432986ab046a 0x31bc227891b144e 0x176457e809904c2) (w 0x4e44b2878a870b 0x137c26a856301da 0x141c40585451292 0xfc671a83df09f2)))))) (q (q (q (q (q (w 0x17d40308bb51c8d 0x24e41dd8c6f080e 0x137c1ef82610bb2 0xfc471a85451292) (w 0x1b8248dce890f4e 0x31bc35385f51a26 0x246c40586fb137e 0x1a6c74487a707e2)) (q (w 0x9841c1880f0c4a 0x235c37a8bf49237 0x362457e8cc50132 0x1aa46e486870d9e) (w 0x9842ec891b102a 0x24e65978b0e9237 0x1a1c5978d890eb1 0x1e9c1f888150d52))) (q (q (w 0x18d21f8c5890a22 0x9443968c6f089e 0x35419c8c7b0e76 0x1b1c4c181590d5a) (w 0x16241f88ab7137e 0x246c40785d91352 0x17640d98c6e87e3 0x10a42c488d68367)) (q (w 0x176460b8ad68e77 0x1b9c2a28e349237 0x23f25dac3750de2 0x141c4df48fd8852) (w 0x1b643734bf58d5a 0x1bc45da85451006 0x305c5fa88d6998b 0x23f647e8bf58bb2)))) (q (q (q (w 0x200c40486d906f1 0x202c3788bb5198a 0x5642fa85f911fa 0x20545c18b550366) (w 0x17643448b8f1c16 0x2bf20acc3f10ade 0xe14191832d0e76 0x17ec2fc85d9171e)) (q (w 0x31bc0ac880507e2 0x5660ac880504c2 0x131a0d9cdbd0d29 0x29cc492437981f2) (w 0x3b424f84d6870b 0x1b6603b8c1487e3 0x346247ec52b11ad 0x13cc3624afd82da))) (q (q (w 0xbba279c6a91286 0xd8c39d4bb58b2e 0x1794369862f06d6 0x17d42ec86211b12) (w 0x23ac406856d0d52 0xf7c3ee85c30832 0x204c0d088090d0e 0x23aa310c815011a)) (q (w 0x210260ac5c107be 0x36043e6810d07ce 0x68417a827f1d56 0x17d456a43e78b82) (w 0x18841f38805182a 0xf9e40a808d1012 0x2cbc06a8a6f09e5 0xd7429d8bb906d6))))) (q (q (q (q (w 0x17d446587ed1aaa 0x20340a383e7102a 0x3742310c08d1012 0x137c4a489fb1856) (w 0x3742420cbd91016 0x305626f894913f6 0x17d407581a917ca 0x16fc420851b1172)) (q (w 0x1a1c1ef81591026 0xf9c3f686211012 0x23a21f3c815011a 0xdc310c1a115fa) (w 0x752420c3e70f86 0x5bc0ed8cff042e 0x68469985bd1bce 0xe240308c4c83ab))) (q (q (w 0x2be4402834b0232 0x2bf43e682a1147e 0x7542e185b51bce 0xf9c3e1884101da) (w 0x18c38141d58342 0x21060858e348b6b 0x38d457cc3df180d 0xa844208afd9486)) (q (w 0x21062e181a107ce 0x170c761867b15f9 0x38d257ec3e70342 0x6ca57ecafd021a) (w 0x18c11a847b089e 0x1b3c31886350776 0x31c01e83890232 0x17d45da41b3822a)))) (q (q (q (w 0x3b41c486310696 0x36bc40685d90366 0x93410a82171026 0x350c0ee883d0f16) (w 0x2bf43e6816d00ee 0x1f0c0f982031082 0x20142e181a10d46 0x20220d9c1d505ea)) (q (w 0xf7c28d8215898e 0x18646778bff079a 0x85223dc3e70f86 0x23ac28d84d1079a) (w 0x290c076870b17fe 0x23bc0d085c31bca 0x8561f387c30366 0x11c412e82550e75))) (q (q (w 0x202c318862f0afa 0x15b44068c150bb2 0x27bc20c87dd07be 0x8542fa860d1026) (w 0x201423d82010602 0x3b438581d505ea 0x6842e18de51486 0xf9c3e181b311de)) (q (w 0x183410a4419800a 0xf3450c447b87ce 0x379452180ed1a66 0x6cc47781a10b86) (w 0x772385c3e70f86 0x60c12682651b1e 0x20342ec84190c62 0x68410a85f50e16))))))) (q (q (q (q (q (q (w 0x75417a88050b86 0x85623d88130366 0x434085841906f9 0x11ec40982151012) (w 0x6cc4778de51486 0x6841f387c30b86 0x6ce0ea82f5100a 0x22b20eac5bf124d)) (q (w 0x253449d42158de2 0x39bc5db437d8402 0x102220cc1b307ce 0x31e43c5807512b6) (w 0x16ec60a880b078e 0x6cc3f68159101a 0x202c28383df000a 0x56440685bb182a))) (q (q (w 0x1fb41ef84191026 0x11ee71a80050366 0x1c2e36486ef143d 0x118a20cc4191c69) (w 0x39bc1ef84dd095a 0x10644098159101a 0x6cc3f683e70d46 0x6ce71a847b1b86)) (q (w 0x2f3a11dc5bf0475 0x2b8c5d48d2f11fa 0x280c5ce819687cf 0x19cc3b4880d0ade) (w 0x1b943f685f50cc6 0xd2c49c83590dce 0x1f0c5ca82030586 0x10660d9880f0d12)))) (q (q (q (w 0x31841df86bf171d 0x17b40eb44638116 0x1cee127872e88f7 0x203423d87ed165e) (w 0xe241c3824d08c6 0x203c5d48b050832 0x1bb45ca82030366 0x2a1a20cc6a50f86)) (q (w 0x250c3f685d70b8e 0x1cbc6de880d165e 0x2d5c2fa860108c6 0x81c35488cb1752) (w 0x24841268a17160a 0x1a2420c881506ba 0x283a20cc1b3101e 0x21f436b82070d5e))) (q (q (w 0x1a244908a170daa 0x3ac440a842706ba 0x203c20c851b0a8a 0x2d345b344198366) (w 0x2f3c1f38b3b0a56 0x141c6528d2f15c6 0x1064405862508c7 0x8ac0ff86c08833)) (q (w 0x30f41c485e9044e 0x2ea465288d706b2 0x7fe3aa87730d12 0xf9a1acc4191c69) (w 0x14ac6788ca504aa 0x141c5718bcf1576 0x25fa1f3c3591026 0x351c58e83890cea))))) (q (q (q (q (w 0x2c9c0538a77049a 0x4e424c807500fe 0x16d403e441989be 0x1e2c62a8aa5161e) (w 0x3a243d38b050832 0x6471a8e6f1026 0x137c6be8c2b0f9a 0x39bc1f3880b0d4a)) (q (w 0x1f60d983591c6a 0x1f440a8aa315a9 0x33c203ec1b306b2 0x8a42ad435984aa) (w 0x106629081fe87cf 0xe24113822b0b49 0xf4a23dc6891a06 0x10b436043d38036))) (q (q (w 0xf4a216c50b0aaa 0x149c44280f9178a 0x31a428584fd07a7 0x17a60d9880f0d12) (w 0x20523b4c7651029 0x155c409852d0e16 0x1da43f6477398f2 0x155c3b988130a5a)) (q (w 0x1f4402850718f2 0x8c54e86c68ed3 0x204c18f898f1d0e 0xbd413e8765168a) (w 0x141c3b4878b0aa2 0x14b440a85210a56 0x1d623b4c07d100a 0x14843b4888b1a5e)))) (q (q (q (w 0x8fa3b4cbcf0a56 0x24143608b670c4e 0x3a6c2ad86550cb2 0x14240d9880f0d12) (w 0x1da43c581370f4e 0x14ac03e88050bd2 0x1e9c28485570a42 0x1f4402878b026e)) (q (w 0x387c5d5423f8ed2 0x1fb440a85cb0dde 0x11bc28d852d1026 0x156c2ab8c790ee6) (w 0x1f4402823f0a0e 0x17a603b8d48847f 0x12c625885c51019 0x1b0418f85d712ed))) (q (q (w 0x2a843d385110d8a 0x1f0c0e082f504fe 0x1bcc0d9880f0d12 0x201411f880b0d52) (w 0x1f440284b100fa 0x192a0e0c23f1016 0x184c60685ef0962 0x15143a283750dce)) (q (w 0x20244ff86b517e6 0x22b46d987c3011a 0x201437981c1102a 0x70611f880b00fa) (w 0x1bc419e826f0511 0x1d1626f8eac84df 0x8fc4058e691c6a 0x1f440282f50fda)))))) (q (q (q (q (q (w 0x14cc29d86f88ed3 0x1e9e5268abd0ee7 0x1f3640a86a91546 0x203c17a87ed0ed2) (w 0x704409807d100a 0x3ab43e647698366 0x38d426f88131cd2 0x202c0d981c1101e)) (q (w 0x1f3603e8805047e 0x42446b8c830c61 0x14cc29d836306d6 0x1aa45518ce3157a) (w 0x6cc0e08813101e 0x210675385a8907b 0x20541ba86f1067a 0x1da43e1851b107a))) (q (q (w 0x8fc40581c11c6a 0x1f343f6807d100a 0xcf42a28840907b 0x293440a83750de2) (w 0x1f0c3e687ed107a 0x204c03e8805101e 0x6cc0e08e350ed2 0x1f6a03ec23f1016)) (q (w 0x27fc5eb867707b2 0x70603e8e8c8367 0x202c3f6870b102a 0x1d1c23d8700847f) (w 0x329455f83c10092 0x141c5bf80b31a5e 0x352c1864049900a 0x114c2cd8657189e)))) (q (q (q (w 0xb2444682cf06a6 0x12ec4118049141a 0x141c3468805097a 0x12603e8803031a) (w 0x19641678c050b45 0x28e2186c65d093e 0x2b84544856f1d02 0x12441183bd0612)) (q (w 0x63418684bd0976 0x130c3128bb7101e 0x1a34737869d0a0e 0x205403e87ed1006) (w 0x202c11f81c11c6a 0xd9418187a28093 0x200c36286c1041e 0x29520e0c50700fa))) (q (q (w 0x8c2e883c10e92 0x1ab425e84bb03ea 0x2d0211fc6550d56 0x2b8c54e433d8a0e) (w 0x1b04295833d0baa 0x204c2838159047e 0x22d4407433d8fda 0x1f44018185031a)) (q (w 0x197419e84ba8b37 0x1a3411f81c10596 0x166c283807d1006 0x1fb44098159101a) (w 0x1b0432a81f48383 0x1d2c5ef41f58b12 0x5a438c871f0e5a 0x18b40df81bb003a))))) (q (q (q (q (w 0x7042aa847103ea 0x2034283859b1a5e 0x38d43f6881302b2 0x1552024c80b0092) (w 0x3fc263844b0a0e 0x202c03e88030a46 0x1ca41e98a4e82b3 0x1954253842d0eaa)) (q (w 0x34f426384c90096 0x1240d8868d1452 0x200c40580ff02b2 0x3fe405852700fa) (w 0x203c32e83df1a01 0x4640218a0d059e 0x203436685c901f6 0x1e423785d90c4e))) (q (q (w 0x3640248c790f16 0x2cec2268e63019a 0x1a34697850717ca 0x2024405807d1006) (w 0x16ac61a40ff81fe 0x7d43298b471236 0x36407f86c10d8e 0x34bc59d844d1cc6)) (q (w 0x141c5f280490362 0x14c45b340499016 0x398c29080f70822 0x1246978b3b089a) (w 0x202c03e88030a0e 0x17044f9404997ca 0x63448a40ff84fe 0x392465d415986ae)))) (q (q (q (w 0x1a841ef85bf02d3 0x31d42fa8159101e 0x23440484df1196 0x2014024880306ae) (w 0x20220e0c7ed00fa 0x200c28d85451a7a 0x12411d804900fa 0x3a7a0e0c1c1102a)) (q (w 0x20140e081f580fa 0x200c0c68c5e8383 0x1fb40e0880f00fa 0xd2c75c41c1900a) (w 0x1f440187c31536 0x1a7402485450dda 0x1440d7423b900a 0x171c0b781db03c6))) (q (q (w 0x34842b0416f84ee 0xf3424b85cb09be 0x8ec0b7880d1156 0x1f417c88030d1a) (w 0x18542fa86ed0382 0x38d440780490a8a 0x7044b688c48477 0x8ec02486ed03ea)) (q (w 0x1b3c6de423b900a 0x1f8c30186011286 0x8fe35488cb0bae 0x201403e83f51005) (w 0x172c11f8644867b 0x704024833d092e 0x1f44018357101e 0x8fe402823b102a)))))))) (q (q (q (q (q (q (q (w 0xd5c11f85f51195 0x2014401823b102a 0x181c473423b80fa 0x13fc48e423f88ae) (w 0x8fc0f58b7f0a1e 0x232c3f1887908ae 0x200c34683570d52 0x166403e88050c4a)) (q (w 0x25b432441eb8476 0x1b2c3068db303ea 0x17040f588150dda 0x12440281c10476) (w 0x203470e8d208383 0x23142e58bfd0bea 0x1f4401868d09be 0x12404688090de6))) (q (q (w 0x203c21c81c104fe 0x15143e18be10e1a 0x1fb440a808d1012 0x1240e086f3143e) (w 0x23440485451966 0x1240e086f3102a 0x1bcc6598e3483d7 0x200c0a280490382)) (q (w 0x250a0fac1eb00fa 0x12c446585f510ea 0x1240e086f306d2 0x13e40f5807d1006) (w 0x200a0e0c1f50872 0x704409807d19b6 0x2aac5ba41eb8f16 0x38d20fac80506aa)))) (q (q (q (w 0x12211dc0491292 0x120c75b423f8932 0x336c40286f1091a 0x1f4401823f0f16) (w 0x1a7402485451026 0x20540e0823b1c6a 0x8fe20e8eb48477 0xcf602484df1c69)) (q (w 0x15a4245813d10e1 0x151403e8803067a 0x8ec02488151c6a 0x8ec37881f48477) (w 0x12440a807d1006 0x7ae0f581c11026 0x7ac402813b0e89 0x393c40a80491c6a))) (q (q (w 0x7ac03e8eb283d7 0x7d626f8d2883d7 0x134c6a78d6509a9 0x12403e84df1c8e) (w 0x200c0a286a10bea 0x12671a81eb00fa 0x200c0248e9703d5 0x1f44018aa700fa)) (q (w 0x2022024c1eb0382 0x1241ef81eb147a 0x7ac03e880306d2 0x1245d081ea8093) (w 0x10945e140498382 0x1564103828a80fb 0x2d6447a887d1122 0xd741c48a171bc2))))) (q (q (q (q (w 0x7ae6da884a8383 0x18342b985b90355 0x26ac6d441ab8d36 0x12211dc24d0506) (w 0x6ac0f5428b930e 0x315a0d5c81b0fea 0x1220f5c4970b7e 0x10bc4b5433d8b4e)) (q (w 0x124760884486af 0xc7c3e989871402 0x15042a38b7087a7 0x11a4289801087eb) (w 0x15cc2dc82b48873 0x112e0c68a0c856b 0x122e1a082790759 0x129e34d86b30dc9))) (q (q (w 0x1a841ef84df02d1 0x235c6388bc682d3 0x12c643c86d308ae 0x116a263ccc105b5) (w 0xa5c49844c99442 0x37a46368c108a27 0x173a291c5170a2a 0x390c2b2856b0a7e)) (q (w 0x14c62a4823e8a4f 0x166e2838c611709 0x1f522d3c333141d 0x36c2c345b981b6) (w 0x1ffc07b8aea8b0f 0x334443745cf90ce 0x64c5a182368ba3 0x8be1b3822f0c06)))) (q (q (q (w 0x218211bc8d11599 0x13041dd857b1ca6 0x22ec4c181550bae 0x148c29346078a0e) (w 0x1ee2291c4df0276 0x216464485231152 0x2d3a316c0db0c0e 0x18b4159470b864a)) (q (w 0x2c2a2e7c5cf0ba2 0x181a316c68d02ba 0x1c5c31687ff01b6 0x1a342cc82cf030a) (w 0x213c07b83df051e 0x1ee22c3c5cf0b0e 0x148c26f8a631c36 0x216464482b307be))) (q (q (w 0x148e2e885cf0b0e 0x3112218c4311889 0x260c26080250af6 0x152467d45879176) (w 0xda458945cf8d3a 0x136c43780ed0976 0x3045e18c111c96 0x3122e8c4ad0d1a)) (q (w 0x1454278899512d2 0x13e425685d1018b 0x12b414e80c489e3 0x6340e987fe818b) (w 0x3b428c863d0686 0x21bc20388670cc2 0x120c4fa8e3909b6 0x3145e18c111c96)))))) (q (q (q (q (q (w 0xa7406084f10776 0x2f441eb40c5895a 0x65429d81150cba 0xda437f887b059a) (w 0x21bc43386a901ee 0x304437884e309ee 0x1a3406289a70a4e 0x337c4ca86e8818b)) (q (w 0xb3436a865d0a36 0x1bc443783690d52 0x1ee20e9c0f70d1a 0x15ac28b83d795e2) (w 0xf5a0e9c48d03a6 0x3160e980c50792 0x3934433822f1891 0x12f432e849f094a))) (q (q (w 0x260c6c5820f064e 0xb6c00c868d0586 0x8be3dc8511132a 0x138e5128e431821) (w 0xd0c3ff82f711bd 0x21bc1e6822f111a 0x173c5bd8a6110ce 0x74c26d800b09ee)) (q (w 0x31416d810f01ee 0x124161808d109e 0x368438440c58a46 0x14cc627841117a2) (w 0xb3443d865d0a76 0x21bc1b486a915fe 0x1a340e984e30de2 0xacc01f83d701ee)))) (q (q (q (w 0xf7420240c5818a 0x31409d83d683a7 0x31426f82b2818b 0x8be270884e818b) (w 0x13121ebc0c510b2 0x128c00f842901f6 0x4542ad811b094a 0x3544ce88c11342)) (q (w 0x2fbc72d43dd8a12 0x10445828708898b 0xd44295806300ce 0x141c2ab811915c6) (w 0xf743dc406781ee 0x13c6033885889c7 0x141c240cd2f0901 0x21642788b2f0ec6))) (q (q (w 0x300a293c7ff018a 0x149c17b827d0b92 0x12406284f10f3a 0x14343dc45278a46) (w 0xc7c1a186570d8a 0xdc40c283a7177e 0xbdc346890703c2 0x1ee22e8c88f10de)) (q (w 0x2bfc064834b1422 0x219c2b78b9d1ae2 0x45400d85d10b86 0x46417b827d00f2) (w 0x149c43080270ffe 0x1a3407b84f10f3a 0x31442c85230092 0x35c21ebc3d70986))))) (q (q (q (q (w 0x344064856f173a 0x170c08c811510ce 0x27345b340c98362 0x14845df855b0cae) (w 0x61428685570a56 0x3dc43080c903c2 0x4dc03c87b91726 0x216434680c1012e)) (q (w 0x12417b83d7018a 0x13c43ce40c98a46 0x235a064c0c9018a 0x19c3ce40d195c6) (w 0x31442c80c904fa 0x4dc5e0879c80cf 0xf5c03387ff09c6 0x29c2033c0c510b2))) (q (q (w 0x43408582db1362 0xa641788bb301da 0xacc062c0c105ae 0x261c1cd8c2e8193) (w 0xaca1ebc2f10686 0x49c18e44e39d56 0xb940a0866b05ba 0x241c1cb827d1922)) (q (w 0x138c70b81e111e6 0x3041eb829905e2 0x21dc2448140824f 0x2ebc43742dd82e2) (w 0x42c5958a8b0696 0xb6c046884f0d4a 0xf5c093819f05ba 0x49e42c82f10182)))) (q (q (q (w 0x2a2c4d0852d10dd 0xadc1e480bb0f72 0xbc400684e3038e 0x148461f8b66838f) (w 0x268404b855b0a56 0x21dc3dc81410a1a 0x170c433856f05e2 0x1240648861024e)) (q (w 0xb76033882510b2 0xa6417888d90565 0x66c0ec431d8092 0x5c416e89870736) (w 0xbc40608e1705b6 0x19c4128049063a 0x1a9434f88ec85bb 0x71c1a18d170f72))) (q (q (w 0x124060812705ba 0x49e033882510b2 0x3240938e8b0ffd 0x216403388250092) (w 0xcd428689c4824f 0x36c67541c79996 0x1ee409b879d05bb 0x216409387ff038e)) (q (w 0x141475286d6863b 0x21bc29688f50aae 0x80c1a583750d12 0x23a43db82e910ce) (w 0x30400382a10216 0x1372003c6a505ea 0xf8402f82e50126 0x30416d8aa9033e))))))) (q (q (q (q (q (q (w 0x2e1c3ac405f8d4a 0x155c6c6856f0a0a 0x14b447a811510c2 0x21bc6c188670b92) (w 0xdd41cb86210f42 0xbd4060834b12a6 0x2b8c20840938032 0x15bc1de8709170e)) (q (w 0x21845c780ef01ea 0x88c2e485d7022a 0x2140b687a10d12 0x684467820110ce) (w 0x24c17482e5053e 0x1b7c500805f0032 0x36c35282f50182 0x38ec09b80071c2e))) (q (q (w 0x3d400e8d70800f 0x25846568b050236 0x1ee40a08509012e 0xc740d880db000e) (w 0x21640338825024e 0x3a12003c859045e 0x36c2838bcf1a5e 0x2d12042c85900bf)) (q (w 0x1ffc68b836f119e 0x213c01386a51766 0x23417888590182 0x18c2cd40938192) (w 0x26a459d852b16ce 0x1ee44ca89a10226 0x1ffc16d8d1710ee 0x9c352810d0216)))) (q (q (q (w 0x21840468ae3109e 0x209417880c10192 0x12404980ed00ce 0x19c4128007010a) (w 0xbc4024400790b2 0x1740288406810b 0x1a142c485a680bb 0x146c2eb88b9020a)) (q (w 0x4ec66f85171d46 0x123421380df0f72 0x145c441886f0d12 0x24e24684df0276) (w 0x1ee4257865d1995 0x219c06280490126 0xf7c2dd802e812f 0x25e26f848d012e))) (q (q (w 0x136c064c293080d 0x3046088bc30906 0x452089c3c709be 0x2dec07680c50206) (w 0x1a9426f80970226 0x29dc01a840e812f 0x1e7424c813d00ea 0x1426f80ed12ca)) (q (w 0x242a01ac0c11c7e 0x37f43dc40c585e2 0x61406280490126 0x103c1e680611512) (w 0x304424683c5080a 0x173471f803516f6 0x137c0d880c110ce 0xd604b88610d4a))))) (q (q (q (q (w 0x18459581030235 0xf1451d84070696 0x1354608851b091a 0x21bc35284df09b6) (w 0x127c4cf409397ae 0x30441dd8e39134e 0x4f403a8c27080e 0x3b44b2879d0932)) (q (w 0xd427b83df0126 0xb6a01ac6a509be 0x12f2049c10d0216 0x196c32c82ab1b7a) (w 0x40c45c85a31a6a 0x341c59581850092 0x28ec1a5836306d6 0xf344378d8310ce))) (q (q (w 0x27ec53e88b70a36 0x137c15084ad1afa 0x40c4cd40978d4a 0xd2c6838b2b00ba) (w 0x146c34386a90daa 0x30ac33e849f10de 0x25c16d8bdb118e 0x136c5bd8c11091a)) (q (w 0x137c35280350126 0xd6412808d109e 0xa846be8a7b05d1 0x21bc53383e105b6) (w 0x6cc26f86a50126 0x25e3ff82b305ea 0x233c0ec8155132d 0xa3414c829f0092)))) (q (q (q (w 0x2a240c28d9905ce 0x1dc17a80c1079a 0x40c25f41138d4a 0xeec01c87c11aee) (w 0x101c7338e25093e 0x304424185431c72 0x1dc06089f71a1a 0x24a201cc6a509be)) (q (w 0x44c01c41278b92 0x137c093886110ce 0x170c6bd403985ea 0xe4159411385ea) (w 0x1ffc04b80770226 0x19c0038825006a 0x1b643d085f2800f 0x9fc2e58ca10bd2))) (q (q (w 0xd624b86f305ea 0x274201cc5451729 0x1a945d982e50e0a 0xc44492406792a6) (w 0x372a04bca910692 0x26e468641279c46 0x14fc268800b0367 0x19c07684df0a86)) (q (w 0x8be3798009128a 0x25a188c4410be5 0x191c2df83850532 0x125c379839b1942) (w 0x16fc1ef802e863b 0x38fc31186488693 0x146446143d7892e 0x188c244c413083a)))))) (q (q (q (q (q (w 0xf642a1846c895f 0xfec4d8803c88db 0x2dec4fb80ed07de 0x88410e846d0016) (w 0xf5c25786470bde 0x254c1ba83730122 0x28c4093813d072e 0x251437986a5000a)) (q (w 0xd424b83490012 0x12bc323439789be 0x254c1b9838d043e 0x39c21c6c4970de6) (w 0x12ba1f7c2710736 0x125c323831d03de 0xc7637983af0d4a 0x87c188822f1965))) (q (q (w 0xfbc18e422f8de6 0x251435286f3071a 0x1b9c33b8384863b 0x1a941ba854513fe) (w 0x20ec0158d10870b 0x87c117809702f6 0x25143528127063a 0x125c1a483850012)) (q (w 0x25e37984df006a 0x2fcc1eb85c5072d 0x25c1b78373071a 0x243798945070a) (w 0x125c26f8349006a 0x2c2208646812f 0x136c5bd856b0c46 0xb641b983910726)))) (q (q (q (w 0x137c1a486a50de6 0x1a0c33f4127892e 0x12ac5bd82d5043f 0x4f4048846d0016) (w 0x11040f98d851852 0x137c35280050622 0xcd4082409185e2 0x3b426881b2845f)) (q (w 0x2c2f7820118e6 0x24465983a30a7e 0x49c37980090c6e 0xd400281ad012e) (w 0x137c1a485c50aea 0x4ec5114091892e 0x24432384af0c46 0xd2400486f307ae))) (q (q (w 0x2a048c49709be 0x2894511856b0a2e 0x255216ac6f30276 0x328401e806107f6) (w 0x1104221817f01d2 0x3a626f85b1078a 0x3a40058ea716f5 0xd435286f30aba)) (q (w 0x3a624b84df05aa 0x5fe1178def0f49 0x27b44348e1d10c5 0x111c2fa80291aaa) (w 0x32cc28d8d830c8e 0x137c1a485b1078a 0x34c3e74029892e 0xc463dd880110c6))))) (q (q (q (q (w 0x1ed43d982a91705 0xc44117810502fe 0xd242d880290bae 0x14fc005849709be) (w 0x12401a80e91966 0xb5454883ad03de 0xbc4048849709be 0xa604b81270de6)) (q (w 0x2c68680611b71 0x31cc29f80ed09a2 0xe7c5f98c9f0ad2 0xd400280090052) (w 0x25c17880490692 0x125c26f82d50912 0x3a9c53e40298de6 0xb5401489ff0cea))) (q (q (w 0x125c26f809705e2 0x1a2c344884a8053 0x24613d8d4c806b 0x25e04680df0f5d) (w 0x36c3fa87cf1091 0xcc074c5d7011a 0xbd404b85171d46 0xa9401483c5092e)) (q (w 0x1dc0898d1a8067 0xf1420980050b96 0xcc4a28096824f 0x1e4a019c0290012) (w 0x5fe3fa87af19da 0x2514154c13d011a 0xcc02482f11876 0xa424b81270012)))) (q (q (q (w 0x15a4276856a8067 0xaa609d82a8824f 0x35bc16ac0db12c1 0x7ec52e82208623) (w 0x1d405780ad0496 0x125c379813d0506 0x234428424b800a 0x1ac31f8048863b)) (q (w 0x1bcc15487f51366 0x1e842f485f2871b 0xbd413f85cb03ae 0xe343c943918de6) (w 0xe44004824b011a 0xa600380290066 0xce2eb83bb19ed 0x122125c08d0f5d))) (q (q (w 0x14444f1439181be 0xaa413f8a8e872f 0x1bcc12583911876 0x32821c8c31d096e) (w 0xc442eb83a38b8a 0xd142f943119286 0x17d41d681fb14ba 0x146c36a88b90696)) (q (w 0xa0c18884f90ace 0x38f424b838d0f26 0x124550831d0d52 0x1bcc1c8813b1366) (w 0x3912188c08d096e 0xc441ba88ad197e 0x68459243118de6 0x17cc0f7821d0c46))))))))) (q (q (q (q (q (q (q (q (w 0x9fc2e588c503ae 0xc4400343458de6 0xea454886228623 0x1f745fe89530072) (w 0x22b45e140f381e6 0x125c3798c1d068a 0xbd41238e3f09be 0x2a844628e3f01e6)) (q (w 0x1bcc17a827f048e 0xed420240f38d4a 0xd16086810b1cae 0x4400a83b30809) (w 0x38fc1a28b7b1786 0x1ea1c6c6a509be 0x27dc20684250db6 0x4521e2c00f09be))) (q (q (w 0x26bc1ebc0ed1bb6 0xf64212853f16f6 0x1bcc079838d078a 0x3ce35284df092e) (w 0x4f436d81270849 0xfbe5bd8424878b 0x27b44b283d901da 0x1efc1e2807b0f0e)) (q (w 0x137c3528013001e 0xa4c26c43c58796 0x137c1da83b713da 0x27ec5bd8bc28527) (w 0xfee35284df0216 0x43423484db0021 0xa4a221c6a509be 0xecc2e585c50b7e)))) (q (q (q (w 0x1a9424b838d07f6 0x16fc1e242938886 0xa4c07985c50b96 0x1c24b86f30622) (w 0x33ac3c340f38052 0x4c09d813d1bb6 0x18047314293801e 0x145c3f58ddb1aaa)) (q (w 0x15ac28d854509f2 0x137c2138293194e 0xa4e3df84970de6 0x91a188c5bf1ced) (w 0x1f7c14982f50b96 0x191a123c4c30622 0x10f421f856b073e 0xba40d2805d0c46))) (q (q (w 0x104c24b86f31a0e 0x19f408688c70d4a 0x381a02ec4df17b6 0x254c1b98bf30bde) (w 0x231c02e829386de 0x104c24b86f3021a 0xa4e209829280bb 0x16c435c8575043d)) (q (w 0x105c0d68c9f03f2 0x29f41498bb31a0e 0x1bcc24b84ad09be 0x17420a82a10216) (w 0xbd435282470b32 0x12b453e829305d2 0x17420a82a10216 0x137c24b86f30b32))))) (q (q (q (q (w 0x19a10fc2470d4a 0x172c5508091068a 0x137c24b86f305ea 0x191c1c2862286df) (w 0x9ec6a685ef0b7e 0x1bcc4a2806703de 0x1e62033c413092e 0x327c1218e5d1246)) (q (w 0xa4c6838185035a 0xa842568a7d1d7e 0x1743fd815d082a 0x1bcc2e285bf10ba) (w 0x12435284df092e 0x91c1b7806705e2 0x15ac09d8adc8527 0x175c22089fb045e))) (q (q (w 0x1744348b79082a 0x12426f8413092e 0x1bcc14980910072 0x91c1b7806705e2) (w 0xecc0288d0680bb 0x14745f689fb0cfa 0x254c02e83df116e 0x125c37982930122)) (q (w 0x1052028c24709be 0x144086805d8216 0x212a028c247043e 0x349c1c84067811a) (w 0x153c588821f8552 0x19c2df81eb0122 0x105c20986f30542 0x10f41548566845f)))) (q (q (q (w 0x7ac08984090a9e 0x104c24b86f30b7e 0x16c0278067082e 0x122033c22f082a) (w 0x25943c9411396ba 0x3972117c08d0fea 0xbd448742478506 0x1540278247045e)) (q (w 0x156076849700b2 0x1bcc55087650721 0x26cc04b8048848f 0x1bcc117813d0256) (w 0xc7c082831c8257 0x254c2af83a91cfa 0x75c04885d71a3a 0x9fc2e58d7f048e))) (q (q (w 0x2fc05d812b05ea 0x166402a841507d2 0x104c24b86f300ce 0x188a02ac4b701da) (w 0x1b7c4628091006e 0xbd413f85cb11d2 0x191a01bc4130de6 0xeb4500861501d2)) (q (w 0x2a2c02480970276 0x16c425b849706ea 0x153c10f40678de6 0x25e20b84130de6) (w 0x1fd442481851279 0xa7c07c8c511486 0x9ec5f9822f02fa 0xdd4033824d0506)))))) (q (q (q (q (q (w 0xdc04b8a8b0092 0x3cc0288055096e 0x235a014c0070052 0x48c09440378bca) (w 0x15610682b080a3 0x1372033c333020a 0xdac46b409787f2 0x1ec2079c36301d3)) (q (w 0x48e18f834313ae 0xd0c3d88d0b1319 0x342c08a412b863e 0x1e5414183a7026e) (w 0x31720bec7f712ca 0x5f410fc27f0b96 0x42c3d6812b1482 0x324402c808d108e))) (q (q (w 0x1f5c14c82f112a6 0x234423412b81da 0x211a123c10b02fb 0x1eb4086805914d6) (w 0x88a141c29905e2 0x1ec415b8031072e 0x91c14182c102ee 0xbc4095827b0682)) (q (w 0xbc456d88cc8063 0x48c095c6a5108e 0x5f2018c0490062 0xbc41a087b70d4a) (w 0x25c26b41238532 0x2344238a3b0a36 0x172c45289070cce 0xd2c14c82f10f6e)))) (q (q (q (w 0x26a437c40979656 0x232c51d84570a66 0xb5c42980970fee 0x1f5c0958b2b0696) (w 0x1c5ec80310246 0x327a018c0490052 0x25e1d48df9151a 0x153403a810b0f59)) (q (w 0x171411085f30152 0x50424d86490c8e 0x261c1cd86150486 0x28fc04b83430682) (w 0x18ac5ae8a8b1066 0x1f5c42d83751912 0x172091c29905e2 0x17cc054854d00ea))) (q (q (w 0x192432385c50442 0x2d7454581410936 0xd0c17886ef0c56 0x69419d8bf30682) (w 0x53c4c382450486 0x1cc42f3872a80bb 0x168c22986090eea 0x2d4432986ab0b42)) (q (w 0x360c28686c70d8a 0x28cc02e87bb10d2 0x53c4c38953044a 0x48c14c82f1030a) (w 0x1761a08343063e 0x14343528c6910a1 0x28fc3f587bb1922 0xbc41a1834100ba))))) (q (q (q (q (w 0x214202ec1230532 0xbc417386a509c2 0x9c40040a98532 0x27745208d990257) (w 0xb5c17884e110a2 0xc72054c7eb0152 0x4aa054c0a9018a 0x4ae26187eb05ae)) (q (w 0x199c54482e3179d 0x172c0a488a510d2 0x614095829905e2 0x218c17082df12a6) (w 0x2002095c7eb05ae 0x29043408027043e 0x4ac59589dd1566 0x2a404688510d4a))) (q (q (w 0x174091829905e2 0x25a054c0070052 0x1bbc4198a3f1586 0x174054869f06ea) (w 0xbc401480070062 0x502018c0490532 0x2f0c26e405d8936 0x2b3c26288628153)) (q (w 0xc84443412381b6 0x50632b8c648257 0x15aa0bbc541094d 0xcb439a41a5892a) (w 0x5060a082ac843f 0x28ca110c9890575 0x24c263422386e6 0x91e33c8ec28487)))) (q (q (q (w 0x90c20181a911ed 0xa0e01380488487 0x88606382211bb9 0xa4e28b85150015) (w 0x22da154c4531379 0x241446b42df868a 0x3ac44e840c85c3 0xc6c51742e38816)) (q (w 0xb3428982c88643 0xdbe30b8cbc8677 0x33c07083331605 0xe465238a78870b) (w 0x2d1a1cbc1551255 0xe6e28385d91412 0xba1cfc31f1a6d 0x219457643c59baa))) (q (q (w 0x331c19d43e989f2 0x13c02c82e2882f 0x9e01387f485c7 0x318a236c4cb0fe1) (w 0x9c423449b8022 0x365428a849a894f 0x5424d44af8a2e 0x69609c81a48937)) (q (w 0x6945128ccd0935 0x125475e41a58272 0x333443281a4892b 0x131e2c58118834b) (w 0x1312270c5fd0211 0x316424d44e38a12 0x21242c1884e89db 0x1426246849a89e3))))))) (q (q (q (q (q (q (w 0x14361998c8f0d85 0x1b8420984611415 0x65a289c23f1846 0x89e318804b044e) (w 0x261415684b90d8d 0x18d4215841e8a33 0x24bc28c442b8c62 0xa9c59845198bb2)) (q (w 0x209448b878c8a47 0x8fe34e823e8a4f 0x12ba2a6c3430091 0xd0415c445d88ba) (w 0x3774569417982f2 0x2d9c2da87588a9f 0x2cec5718b050a56 0x464697801b179e))) (q (q (w 0x2224024455d81ee 0x2efa2afc31f0686 0x35c456c80430cae 0x17c5828ae318f2) (w 0x1a3400d81190a0e 0x2f3c59d844d01ee 0x159e1ee855d0706 0x15d6545805f0091)) (q (w 0x15d4086810b0ecd 0x5545a387f88aeb 0x324c17882b70ef2 0xbc602480310686) (w 0x1fbc2ba800500be 0x2ecc0768aee8687 0x1e941ba81c70092 0x1221a1c7ef0686)))) (q (q (q (w 0x31a43fa45759566 0x20042b385070686 0x1236246893e8687 0x1fd22b3c54507b5) (w 0x15a42c1c08d09be 0x1fdc09d88010de2 0x1fdc40085670686 0x151c24645678686)) (q (w 0xd0c3fb88010a82 0xd0c2c187f6891b 0x151c22e85648a8f 0x159c246808d0fea) (w 0x4ec31288010de2 0x16a222ec3430fee 0x2b4c3f7837512d2 0x1fdc2a286250de2))) (q (q (w 0x1fd46ee88010686 0x1fd222ec45d011a 0x1fba246c08d19c2 0x123409d80290a9e) (w 0x2004378845d0ffe 0x1221a1c3430fee 0x286c3fa445d948a 0x189401487ef0686)) (q (w 0xda45258568891b 0x1234379849709be 0x189401487ef0686 0x123409d854e891b) (w 0x123631280290fde 0xd0c09b8c850f49 0x153e2df8cf28a8f 0xd0c2468bd90fed))))) (q (q (q (q (w 0xd0c67187fa891b 0x12b43b345658ffe 0x159e3df80930152 0x1d43c48c9b12ad) (w 0xd0c24687ff0d92 0xf1c60587f88b07 0x1fdc2c184090776 0x38fc23384610ace)) (q (w 0x16b41878413083a 0x1ffc36487bf10e6 0xf7c3528343091a 0x12e439088e48acf) (w 0x2c3408a82ed15ae 0x1fdc00c8acf126e 0x137426f80ed0126 0xd0c24687ff09a6))) (q (q (w 0x36c17845838d4a 0xbc43d2458b9bba 0x4542388e2e85e3 0x48c49b850509f6) (w 0xd0c24687ff0d92 0x162c27182f10247 0xf12282c0190ff2 0x1fdc26f85a789ee)) (q (w 0x159c2b983df0a0a 0x15b42c081228a0b 0x24c26c84df0fee 0x1fe424683df0d4a) (w 0x138c17886790ae6 0x136426f87f70b16 0x1a9424685050126 0x159c33c85730ff2)))) (q (q (q (w 0x119c124412387be 0x48c0d48cf901d6 0x15b42b987f90b06 0x12342b3867b0cf2) (w 0x36fc4cb412387be 0x92606d865b0cb2 0xbc62ee8d610afd 0x12343ff852d0991)) (q (w 0xd0c34383cd0ff6 0x119c1ef83da88cf 0x1a1c29681c088cf 0x132606d8e628383) (w 0x9a2114c4e50451 0x1cdc1a8850b1826 0x11ec39a870111ae 0x1fec5d4852b0a42))) (q (q (w 0x2b5c23e871284d3 0x138e2df8a9688f7 0x35445fd89090ac1 0x1b1a282c46907c2) (w 0xa7402445678bbe 0x2f405d8a7c853b 0x2f61a380488177 0x1220b5c16b0091)) (q (w 0xb0402442b98572 0xaee15d80488583 0x1221a0c3410091 0xadc02442bf857e) (w 0xd1e43b8048856f 0x122266c4cd0091 0x38c02440e581ca 0x1606340804881c7)))))) (q (q (q (q (q (w 0x12217bc2f70091 0xbcc024417182e2 0xa6614c804885e7 0x12214dc29b0091) (w 0x5cc024433f867e 0x5ee0bd804882e7 0xbea17fc2a505fd 0xa9417c42fb854a)) (q (w 0x60e152818285f3 0x25ea2c1c9710091 0x2624024458b854a 0x174654580488b6b) (w 0x1222eeca410091 0x29c402442198432 0x17a64f280488bcf 0x122303ca530091))) (q (q (w 0xa94548462194b2 0x18b647f80488c47 0x12231fcb2b0091 0x2d8c024466b9766) (w 0x1a0655a80488cff 0x122341cc330091 0x324c024462b8c56 0x4b609680488d0b)) (q (w 0x122345cca30091 0x234c02446ab9a22 0x18ee31d80488d73 0x1222e9c5d30091) (w 0xa9427446d998ce 0x1b6e68b804889d3 0x256236fcc870091 0x25cc02446e9854a)))) (q (q (q (w 0x40e15281028e03 0x122382c8570091 0x8cc02444a18942 0x1c3660780488467) (w 0x122389cb6d0091 0x236c02447179b22 0xee152803a8e5b 0x122152cda30091)) (q (w 0x320402447379bf2 0x1d1e62080488e8b 0x1223b2c8330091 0x52402442d785ae) (w 0xf261e480488293 0x1223b4c7790091 0x324402440898112 0x1e2e48580488ef3))) (q (q (w 0x1223ceca2d0091 0x122c02441438286 0x88611080488917 0x12204bc0970091) (w 0x31402442b5856a 0xe6e1cd8048818b 0x122013c0270091 0x5e402444a7894e)) (q (w 0xefc47d8a748093 0x7c00e899282f3 0x1e8606a8e2c803f 0x92a3d1c0fb1125) (w 0xa23e1c13b134a 0x5fc38288490bb2 0x144406a8983027a 0x4ec12580df0f42))))) (q (q (q (q (w 0x1b7c71e417f8f86 0x322c38246df806a 0x5262e181488f43 0x213c3d082911091) (w 0x15bc2fb8c428f43 0x16246ae83208f87 0xc8635485d91b12 0x3ce29d853301e5)) (q (w 0x12c23e6c5110495 0x26a419047d589ce 0x1f764cc881a8fb7 0x45c31684b909e1) (w 0xfc021877d0792 0x1c94361820b0332 0x1cc40848ad911ae 0xd1c4278ce30a66))) (q (q (w 0x313c125855f0466 0x196c32e8295186e 0xb34164823108ae 0x206c1c186d310f2) (w 0x1aa417b81b119ea 0x5fc3ee84a1063a 0xc7440d83690fa6 0x1f4c0bf87dd0942)) (q (w 0x206a084c81b01ee 0x2cbc537419986d2 0x14ec08487f50467 0xd1e67a819910f2) (w 0x115c08486f90fe9 0x21e429986a90da6 0x6dc04f44a199ea 0xb3416581310142)))) (q (q (q (w 0x241462784350cba 0x4243fa881b0942 0x17d40fd879310f2 0x175c42786a90da6) (w 0xda467a83471286 0x94163409f9036 0x12943838cc700d2 0x35461b84c10f46)) (q (w 0xc941c287d48143 0x21e410786a91266 0x12c461c8c7a8263 0x7ee10786a90706) (w 0x840598ab90ae1 0x175454e40b38bfa 0x62c05984c109ce 0x7ec65583051666))) (q (q (w 0x31c431485fd0262 0x177c0cc86d310f2 0x1b144a1809f0522 0x33d440d86a9068e) (w 0x206a04fc1090fea 0x3dc65540b381ee 0x27aa098ccf51036 0xcec63d865d01ba)) (q (w 0x1cfc059889b059a 0x206c1c1818703da 0x4c408487f519ea 0x1d0419c40dd841e) (w 0x12f406a80fb11c6 0x24cc16582c90cba 0x206c1c1820f01ba 0x225a06ec13119ea)))))))) (q (q (q (q (q (q (w 0x206c06e86c101ee 0x2a346cf884e81bb 0xdc438483ad0822 0x31ec1018207198e) (w 0x226c1668cab052e 0x6340c3884b0166 0x5fc3e983830316 0x4243fa8cf51036)) (q (w 0xc7c04f831d0de2 0x144435f850f09fe 0x37640d8da501ba 0xcec2f081eb109d) (w 0x1b0c0c6884b198e 0x37405988970592 0x1fd467a881b0fa6 0x2ce04f831d0212))) (q (q (w 0x376663835f1d25 0x2f4439a830b0171 0x37432f875b0e12 0x331c3618a270bc2) (w 0x1aec56283fc8173 0x2a3442780b90d4e 0x63411682c51096 0x9341a587d30316)) (q (w 0x3765138c208173 0x4c63788d79045d 0x6fc38c80650df9 0x1b0c098884f01ba) (w 0x2e41678657052e 0x15341d6824d198e 0x206c0bf85110496 0x1bc408487f519ea)))) (q (q (q (w 0x2cc1a5809f063a 0x238c2f087328173 0x212c1fe860d109e 0x12f40c5818d045a) (w 0x1a9c32a86ad059e 0x2e436286c70cae 0x4243fa8cf51036 0xd2c04f831d0de2)) (q (w 0x1d6c5d140b98166 0x63435680010d8a 0x2abc16785db0316 0x211407080cf0556) (w 0x33d440d80b9051e 0x32ba05cc1090fea 0x1d5c0ad8e931b8e 0xe1439789f91176))) (q (q (w 0x8e206ec18d0666 0x220c3718a5107ee 0x18c4101846f0bea 0x144435f8c7b0c6a) (w 0x934181838309f2 0x1f4c546884f0d36 0x2cc1a5831f075a 0x27c18e86f102fe)) (q (w 0x33422786cc8263 0x260c31a8631156e 0x1cca0ccc20f0416 0x4c40cc8c7b0142) (w 0x213c21380dd198e 0xdbc0bb8a8d16e2 0x62c0c6822d1096 0x206c3e98383030a))))) (q (q (q (q (w 0xc0c08487f519ea 0x2e418f83ad049a 0x1bc40bf80b30696 0x2cfa050c09f063a) (w 0x6ec032820b0dfa 0xa5c6638c37037e 0x284167865d051e 0xc7c18183ad049a)) (q (w 0x206c0bf83830172 0x1bc408487f519ea 0x2cc1a5809f063a 0x212a04fc81b01ee) (w 0xac2050ca8d0476 0x2702059c0e11b6e 0x24b205cc0e1003e 0x9343188635089e))) (q (q (w 0xc7c27f86bf075a 0xab462784bd097e 0x1004328864d0c9e 0x3bc36640dd81b6) (w 0xfd421380f501df 0x13fc5b041098dce 0x4c603584c908fe 0x4c40df804701dd)) (q (w 0x18c431985df0aa2 0xdd437881090bea 0x20c1e18446808f 0x11bc23a879301df) (w 0x42631886330bae 0x19cc2eb85bb0075 0x29a437186351096 0x4242fa844f0bf2)))) (q (q (q (w 0x11c2248b71095e 0x1bc44568375049a 0x100442486250d3e 0x92c29b87f501b6) (w 0x212a01dc09f01be 0x20a45218b77034e 0xab4112828d0cb6 0xec1d6831f1402)) (q (w 0x3b40bf87d301ba 0xdd437880db0172 0x37c12585370fea 0xee04f8029013e) (w 0x29ba023c029013d 0x128c54e40dd9b1a 0x3744a184c1097a 0x17f409940dd81b6))) (q (q (w 0x2e406e4109808e 0xec18e8109008e 0x2142f482888077 0x36e2023c69f06ea) (w 0x23e40ab80650076 0x2e606d82ad0562 0x13fc28786bf1b39 0x2afc32a835681bb)) (q (w 0x42625e84c1094a 0x29540dc88390e05 0x194035810901ba 0xccc01d8db9198e) (w 0x154420080b9064a 0xec08a40b981b6 0x1fd429b831d00ce 0x92c04f80db0172)))))) (q (q (w 0x177c09a403b81be 0x250c260811b0082 0x3545778503175a 0x1dcc68a40678a22) (w 0x1e844a187f50bbe 0x2b1a05cc6250706 0xb9415c87f5049a 0xb5c2c08705074e)) (q (w 0x37604282990fa6 0x1c0453683c90d01 0x29bc3a887c31096 0x37442485d91b12) (w 0x92c2a680b909f2 0x21414c862500ce 0x38f418e86a902fe 0x19e04f803b0ba2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,224853684822022),(1,216055242866692),(3,16107708528),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,180229),(15,29138400387077),(16,26391030702085),(19,8412679160297299820596),(20,123708011634800),(23,1044953874766020741),(24,106115153920052),(25,1044961014946766885),(26,15436791927),(27,314467298971399064510628577326),(28,633902378027459205012183679138),(29,8301998709600011599925),(35,5192928280497533616811998910349364),(36,73752924474574033730773044),(40,56826376431345253139759244),(41,1044953874766004359),(42,490925348289355796),(43,13825794191),(46,1085490669525672092),(47,794677),(51,8301998709602494849110),(62,981902930092851399),(66,106115288719412),(68,127008962437172),(69,31133566358615309953417220),(70,87),(72,9445818460806594437293),(73,1080982120351064196),(75,348491517757945247546074372038327826169908),(76,6778658893),(78,77077802650515278864507046),(79,1013427576856035414),(80,5172611200714764101220363447754793),(82,477901076192234601914083410056),(84,609133602755144512689226924182),(89,4026966021),(90,2089330851418605121776286324563972),(92,4340913555349663856832171005607964),(93,9408852906269715112083),(94,103915459944500),(96,1966243),(97,117657543164036),(98,7932969247039644942388),(100,972891882010476695),(104,3579019672855922458668),(111,434205),(113,86321663205428),(114,86321663090740),(115,1148541614467342493),(116,38386715538020300621299756),(117,1071984270166769830),(119,71335072956955161271705745),(121,572009384579162156),(126,67076987822125),(127,9408924972109620846761),(128,6510092341),(129,131948911960085),(130,8523710524),(136,117657878831238),(137,77077913330981370321977396),(144,66195809909387146512580765),(145,70126220901790580984840232),(147,9445746396066469249184),(149,4362559541),(150,68010194789996373361197108),(153,8523726871),(160,486424497910882324),(161,950360687451996212),(162,14966317111),(163,130857387729111),(164,8523265057949247414324),(165,9261373532570748764310),(169,125905020690453),(172,549710667369639997507639894057),(175,55531914207237),(178,10773132750418941878276),(179,10773348923201055662084),(180,8781695141207990845655),(181,95119098552372),(183,596756620619618681836570779817),(184,92919806599220),(185,125905424130100),(188,55528894136325),(189,125905155432500),(190,15034138720),(191,1013427576855863382),(192,1026915284316102788),(193,1026915284114505781),(203,17531416839961858464342022),(210,42540164200560491939468617744349536320),(213,5172611205249010710550919363870782),(214,1035923583082487942),(215,1035927981531652230),(217,8302007723402040746006),(222,62129185718355),(224,8523620417),(227,6509994013),(228,1153061707239112815),(229,126455716831369),(230,1819524072808513580),(232,5152264411579719355755028811137174),(233,8560262142083846406279),(234,9408924972108614131874),(235,9445818463006959730857),(244,9408807865323961368719),(245,9408924972110761697442),(250,557140121105158535093331165341),(255,33853723392869450035855425),(256,102266259734690),(258,486444291670286381),(264,68010120926460533521105029),(266,1148541614736023735),(268,9002839868169843277876),(269,2393596711172995571834372174790660),(271,1842007985816551470),(272,4949363559029083799866742719971349),(273,8523265057949247488175),(275,2292184664664898370058439830601767),(276,3505295749705988841532),(279,117659019640854),(281,6241763369),(283,218256749535255),(284,631425288912419899384035377314),(287,77380661375804228358594775),(289,39881525645021003246296769028114382961),(291,1044962121304432775),(292,6778806325),(293,14362574876),(297,277325772619590373231521382449),(308,4665370186013040407596707535487016),(311,42374132432685919815340971312419176605),(321,1026874047126208553),(322,8523358261),(325,869298643609600052),(328,69826572492892),(329,1013431426018943109),(332,12282388532),(333,12550823988),(334,12013690932),(337,7748474768760792842387),(338,1044961022799028276),(340,33854018585800178959499308),(341,29140413947945),(345,16107880560),(346,1085494519158644788),(347,846777896022474804),(348,9002857885867223318580),(349,9002857885867223187508),(350,1098979475087654964),(351,9002857882567748780084),(352,828757449729155124),(356,34088551759894),(360,819740900598718518),(361,38387490413871833339609132),(362,6174449700),(363,8449478085502699847732),(365,131951194325124),(366,3557105681),(367,4706091021635264689054719474417796),(368,3320778767722382475308),(369,70126220915314025257164935),(370,855785096552431766),(374,434198),(376,508967237811191853),(377,101717107875892),(379,106115288604724),(380,105565532897333),(381,101717040758837),(383,105565532782645),(387,490943490231140372),(388,495452590638030889),(390,609133602644027140251121541158),(391,8560329705974398378119),(392,132506654629974),(393,756690503332069405),(394,1004372544080191591),(395,16040583295),(396,105563585773628),(397,67077793030189),(398,17047404670),(400,4686004481607441416245),(404,35737685041172),(407,140200619008163),(408,2213848004916915970054),(413,35665599322618872151064580),(414,1031430430090666036),(415,103916399468596),(416,106115557072948),(417,106114147401768),(418,574469468155712438562414846084),(420,8892371093803612373125),(422,27203708975711765798461486),(424,6510190609),(427,8187912261),(428,4169369527510876299311),(429,6510272567),(432,38385719337267581029810204),(440,140200686117036),(444,6308945990),(445,1044943978355105801),(446,5172618633494152180603390147264674),(448,531481387455733807),(454,574472188238806583024339402884),(455,508950742452011053),(456,74357498236005668710121607),(458,218256615055366),(459,90713736273973),(460,314473646569880349956882513964),(461,6789068413999151587380),(462,819750800968704151),(463,12684369988),(465,9445818463007228567728),(466,8302034753247350333585),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(482,8560302679978654875781),(484,1080950232232017972),(485,125358017388676),(489,7896075762191297069111),(491,10940022935),(493,14362673192),(494,6510010397),(499,3579082730948629372988),(500,8302030241949530341440),(501,345767763420894166528340899250384013672598),(502,1080969473349263401),(503,609134509375722245167246499990),(504,9076798002144060530711),(506,9408852910117939150934),(509,8302003219251651166355),(512,508962286787174420),(513,80273342496881),(520,224306412503116),(522,923326993851793540),(523,4353710854811874041878),(524,277329702218876501125675712577),(525,932334193106534532),(527,34156250045217882449068076),(528,986377388634980484),(529,17531343052985563626119172),(530,119860593524899),(533,279807093676073700546348187692),(534,67076719624269),(536,4132561619850535206916),(537,4685977453959947206716),(539,9003056068993060839629),(540,74357239914028594649202823),(545,1013428127350055047),(549,495452587550908438),(552,8523472967),(556,38387453479846891496267846),(557,572024230469492830),(558,846777896021688341),(559,1153061706366836926),(561,7516987457),(562,6174179347),(563,896322439993892904),(564,9076811514592278274183),(565,77380661366789332052598982),(566,864783497901350952),(573,279803768650400343713061584900),(576,1513271053957955600),(580,1153045214095073436),(581,77378373754327766762922036),(582,132504104534056),(586,68010268698602297154052241),(589,131956026753228),(595,8412724221587105693748),(599,1080987620459790493),(603,1753251),(610,55531847516180),(611,9076798001593970114568),(613,756690503667785768),(614,1103494072113332276),(618,999917878962077846),(621,123709488226454),(624,38387564236884622717698094),(625,1148550411634614448),(626,6376087612),(628,123151745196053),(630,77077876410483721310404806),(631,8892375597402568556680),(633,38386789261939053112442908),(634,122608030015634),(635,127008694296791),(641,572022031446220829),(642,5192905993951229788410657916493959),(644,1080987620258488526),(646,67073766473773),(649,42540468498610616544949476626693554332),(652,62129185456181),(654,1085494518890553540),(657,302093036513292129785702948901),(658,14905203422929881440260),(659,8855256889681965973558),(663,8892371093803142529220),(664,77380661402831324217827543),(670,3763527634444456624148),(675,7121199905709702783016),(678,106115556941876),(679,1085498367583903910),(686,7516987447),(687,106115556941879),(690,8855473089409026867240),(691,62128581615676),(698,9002857885867223064628),(704,16443547700),(705,9002857885867558862900),(706,59380405968901),(707,33853317492422991256322068),(708,884827),(709,864783493606318120),(712,1062977070777794724),(715,1071984270166614182),(717,454916893913022470),(723,70126220946839223789994117),(724,633902377990552206066352316566),(725,55531914371117),(728,1153054011127603376),(730,851275997957562420),(732,6510051381),(743,1148538315999994006),(744,1148524020133707828),(745,8412422444675662381108),(746,37936372719621),(750,846777894210412596),(754,69825767161901),(755,8449437545956878884916),(760,131957301805228),(761,130307430383788),(771,1022420481855488052),(773,38085258954455229361668140),(782,9372026984762030350542),(783,1080995317645164718),(784,1022418281489924148),(785,103915594154037),(789,77077913200372031916605492),(797,1112492474402897972),(798,69822679662614),(799,9076667383459068690484),(820,1103486374659940518),(821,7932969250889076490292),(823,950363987329343654),(831,73751559392985784054349876),(832,4624934140076169104380334099824692),(833,8412548518521824772136),(834,6198813155830515793960),(837,8449437545957482864692),(842,414374051772399622),(844,756683909819277361),(853,8449437548706731819060),(859,1099010815733571789),(860,609136019684333933425994301492),(869,1148550411634614491),(870,3689700137295495086084),(871,7248289851),(875,69826371108926),(876,6789068413999151546420),(877,74356059200793092361044020),(878,3689754181594427990037),(879,7896075758892426911796),(883,1153061708313116862),(884,10469416981),(890,7248535643),(892,49483258363945),(894,213856219611140),(895,8523276326),(897,218254266122244),(898,1031427681043161140),(899,222652312633348),(900,224851335888900),(901,6174498869),(902,9002839859916190416924),(904,6174507037),(905,604182446138273791361476362268),(906,105016045478050),(907,55011622525754514354896924),(909,3252517),(910,3579087227947159961604),(912,3350821),(913,3186983),(915,3252519),(917,216057927548972),(918,9002857885865813893172),(919,217707194990636),(920,216060075294796),(921,222105241501740),(922,224854020571180),(923,77380144655278989490069556),(925,14610114072242869862441),(929,175375997321260),(930,1040435979809529908),(931,72846340790319256964464692),(932,3252549),(933,3318085),(936,3252551),(938,222657145061452),(939,218259904036963),(940,217709342736460),(941,224307217989731),(942,3318097),(943,4132507566210250539024),(944,69826907979841),(946,1148524020133584948),(947,756685010740740136),(948,69217939977452939333476404),(949,1026900988382969956),(950,864771401797632064),(951,1143994578694602878),(952,633883637795466583818462560413),(953,69825364328489),(956,609124836751513567388557918260),(957,55617340012335922936791142),(958,963850593599782998),(959,819735405523927094),(960,1035908187637710950),(962,9445881516150992003248),(963,657604719426961424),(965,7932928714642998607924),(968,727944410174865749708068012038),(973,314470926154686278019762872375),(974,1130504672546816052),(979,4686022496006555099177),(982,1008886589873487968),(987,74356059178275094828253334),(990,631423775873361286408464285858),(992,9076667379610442653865),(993,807175293362781268495500492878),(994,14026547294),(996,14966988897),(998,14362574941),(999,486444288650321940),(1000,91817140215858),(1004,8560320687229130383496),(1005,572022031446220853),(1008,30240126844950),(1009,67074571878445),(1010,34088551882790),(1011,35737349488681),(1012,9445881518899099844731),(1017,9003042556540749619220),(1022,745532),(1027,572022030171037743),(1032,224306613829708),(1036,69826572312624),(1044,18135842856281024290144260),(1053,8892362091552226476165),(1055,127558852305022),(1057,9408924972109419520162),(1058,32989040254996),(1062,62129655373895),(1071,727944410211966414434402107398),(1074,8302030241949530955840),(1077,31888924573737),(1078,292763115857453076),(1081,628947897750361596845895565510),(1084,69826907979838),(1085,8523595831),(1086,69826907979835),(1087,7248511044),(1088,1013406683718885509),(1091,4027015221),(1092,4026982453),(1094,463909248217456662),(1095,8523620407),(1096,6510329933),(1098,1153061708313116883),(1099,67624126308374),(1100,51682885394454),(1101,531458844581601302),(1103,1148519070989205558),(1104,9408839395470833500310),(1105,8523579452),(1107,8707908163813707767861),(1108,3691421725),(1109,531485236082286662),(1111,1049444273005002792),(1112,594281345004011761899538546821),(1113,68311392817365298125914152),(1114,127008962699430),(1115,1040450275608510614),(1116,69826908110942),(1117,30240126828564),(1118,8523726935),(1119,968383332164452484),(1120,6510116893),(1121,1153045214430683343),(1124,745540),(1125,8523726910),(1130,69827176415294),(1131,3320765255823988736044),(1134,9076626847213796114495),(1136,9408695262688423854230),(1137,27179261958),(1138,88255311515560969450618884),(1143,1148522920622260386),(1144,56631627382820),(1146,572022030372397118),(1148,3689619059860033404934),(1152,1144045712428294318),(1153,72846562326919316090921136),(1154,663629),(1158,1085494519158989007),(1160,62129185718332),(1161,53198639728292136364343429),(1163,62126769537041),(1164,74357940935341591244529842),(1165,1837530777152921681),(1166,33854018585810625662386222),(1167,33853944789819433645621292),(1168,8523358256),(1173,32989040255012),(1174,3689754181594427990020),(1177,531458844581601318),(1178,463926291520200745),(1179,8523620432),(1180,35738356121641),(1182,454892702644117542),(1183,981897982156013608),(1184,11879309377),(1185,8523710556),(1187,1080989267109191734),(1189,9445818464106941382829),(1190,1148555905367113890),(1191,4362510384),(1192,67077793128493),(1193,869299743725289634),(1195,62128917299217),(1198,73753035317191151377662044),(1199,8255143956),(1201,77380144857964065150337196),(1202,2751643665),(1203,6174548021),(1204,1237012),(1207,9999974468),(1210,1085494519159070935),(1212,3691421732),(1214,4353927053983474966566),(1216,7986839644),(1217,7248510996),(1221,62126769496111),(1222,4026769428),(1223,6174572604),(1224,1122324),(1225,37386952409108),(1227,3557179428),(1228,450613),(1233,3557105669),(1236,827469),(1238,3691323399),(1240,1220630),(1242,9076770979995400183955),(1243,531454996156563478),(1245,531470389453570070),(1246,33854018585804027250196524),(1247,67077793423452),(1249,62870636653085369849487502),(1251,50581561843732),(1252,8523260544995784310824),(1253,531460493849042982),(1255,31131795439656287464644612),(1256,609124836788429574634028155030),(1257,4362469405),(1258,8523538497),(1260,1148550411634647238),(1261,77075810226508334890238102),(1262,9371914363979785339006),(1263,9445818464106941358256),(1264,105014636109975),(1267,100066027552789),(1268,633902377326298265033976938658),(1269,5503164436),(1272,4563894325),(1273,77077913376038258994585776),(1276,454893802491289620),(1277,972895730301067411),(1278,609136625549358428175966994583),(1279,9408965501208202059959),(1280,869298643609600157),(1281,531485236082286630),(1282,633893309312739995191453434013),(1283,10773348929249242054660),(1286,495452587550883862),(1287,38387490413869084560539692),(1289,8560329707622524969126),(1290,463924641380319239),(1291,8523358268),(1293,8523538487),(1294,7583834157),(1298,77379554476576516559077533),(1301,62129185521700),(1306,1076425189040603206),(1307,896281203945783334),(1309,8523595838),(1310,8523538494),(1311,9408708773487305965734),(1313,9408695262138332397718),(1316,62125158744081),(1317,14966317118),(1318,69826572509278),(1322,1783487578738401321),(1323,77078245412924138787963070),(1325,6936696433976968110220),(1326,9445818464106740195504),(1327,74357129233564145680179283),(1329,9408852906269715513494),(1330,5192774759006482977148132640604180),(1335,26575872078),(1337,9076874545743393079471),(1339,62871743399174749788635270),(1342,9408852906269715611798),(1343,572019282331623472),(1344,9408965512753543241791),(1345,1080943079768596521),(1346,56627600588807),(1348,56631627399206),(1350,9408924972108614082722),(1353,9445881518900173586611),(1354,3557064733),(1356,819740898450972726),(1357,633902378211998707192077582498),(1359,77380661380311127124476073),(1362,62126769553425),(1366,62125158727697),(1368,12684107824),(1371,59380406648868),(1372,373841655125557252),(1373,7584096333),(1374,67077793497165),(1376,37387422310420),(1377,1107989974287311011),(1380,869296994543485073),(1381,7674638256168252833814),(1383,8523620444),(1384,64875347238962),(1385,450580),(1391,2751700997),(1392,463926292258414633),(1393,794715),(1394,77075773310498890396647488),(1395,69826572197929),(1396,62126769537065),(1397,463901001746030614),(1399,237590),(1401,139648446742583),(1402,59929558360084),(1403,6174760980),(1404,77077581330132535361192086),(1405,47833453936695),(1407,64875347238931),(1408,32644391618763516815966236),(1410,19),(1411,224307956162652),(1412,6510215247),(1414,8523620443),(1415,217707664891948),(1418,60480052543558),(1419,450568),(1420,4362526768),(1421,463924642386993193),(1422,1148536666665402575),(1423,62128917282895),(1424,981897982156210240),(1425,48851522449235982902421147737856999447),(1427,7674638256169058181253),(1428,292187097019033137788999819302),(1430,3689718120907678990340),(1431,3252265),(1432,4501537032623471763506),(1434,572024230805094497),(1435,62128581353501),(1436,62129185767492),(1437,794704),(1438,69826572492860),(1442,594278925824170941534547869856),(1443,62129185759268),(1444,30240126869509),(1445,531478637602889783),(1446,4362461201),(1448,6174498845),(1449,9408965508355497582782),(1450,4353940564784772931625),(1451,572024230804594735),(1453,9445818447610508075117),(1455,531481384569946153),(1458,6174572597),(1459,4132476041012858945552),(1460,1040453574210543826),(1461,572022031244574779),(1463,60480052568102),(1465,1013431426018992285),(1466,292768064330891286),(1468,5192925804921273141655915116216513),(1469,9076811514592278274198),(1470,531481387656945711),(1471,6174548027),(1472,335877),(1473,59380540940324),(1475,531481387456012367),(1476,75319768064038),(1477,860252403705200678),(1478,1783478785128742988),(1479,59380540940356),(1480,77380661164111953510400169),(1482,77380661380303427321823394),(1483,9408924972110560370878),(1484,6644531220),(1485,1148550411634622679),(1486,531481387657347079),(1487,572024230804987983),(1490,8523358267),(1491,108312969494662),(1492,532539),(1496,10846928735012546469897),(1499,9408924972110560551080),(1500,6375858196),(1501,7121262964898364047376),(1502,9371815281487770419216),(1503,64874877435942),(1505,981902929958592674),(1507,33853944789827131569438764),(1508,4353895502397200211990),(1509,14832099425),(1510,3320801285721727492102),(1511,794718),(1512,27447697414),(1513,495452588557656105),(1514,69823350825001),(1515,9408852905718818807991),(1516,1040481),(1518,9408947493957323702462),(1520,77077913330993465621053602),(1521,508962289807368260),(1523,1148538315932745878),(1524,123314603064809023437594630),(1525,8560329700476840444040),(1526,8892371093803612373128),(1528,62129320009796),(1529,1085473625552068770),(1530,34155881083308213423947820),(1531,906210194089666827543604756526),(1532,62129185620016),(1535,77078245444448234050519202),(1536,1098981675520778292),(1540,62129185718340),(1541,62129185759300),(1548,4362469421),(1549,609136625549358428175966994566),(1551,59243416400319521383055493),(1553,633902378359595187678180262094),(1554,67103352950434537419497510),(1555,972890232742617221),(1557,999917878961954951),(1558,69823657410009289765077124),(1560,77380661420849022000152751),(1563,671773),(1566,531481387657076783),(1569,98531808225646263629693006),(1571,140200551833772),(1572,255033179546539802133392408580),(1573,531481387455881295),(1575,8187953229),(1576,132506520756388),(1577,35738154803217),(1578,4362444817),(1581,59379802447925),(1583,4362526758),(1584,6778748933),(1588,6510313559),(1589,8523358263),(1592,4686022498755535159343),(1594,14966317121),(1595,77077913376038260135559344),(1596,62128917282833),(1597,19345063877848428137775132),(1598,2292162378420420042062853606539301),(1599,7248248883),(1604,1157565304919687264),(1606,5172633491494854327308035040927906),(1610,9445818460806795624559),(1611,6174687285),(1612,572019281391935567),(1613,1144006670839177256),(1614,90716957876316),(1616,9445818463007429894320),(1618,6174548013),(1619,9445818456959444770976),(1620,5503483957),(1621,531458295094239254),(1622,3557007382),(1623,4501537032622733451317),(1624,9445881516150320775343),(1625,9445818456959444811991),(1626,1148545463832297679),(1627,9445881521099398504670),(1628,17047142519),(1631,9445881516150522241214),(1633,9408852906269715611783),(1635,2751643653),(1636,105011279749170),(1637,3557179421),(1639,64875347238965),(1640,8523276341),(1641,8523489359),(1642,9076798002144061571207),(1643,4362526773),(1644,1130525566757953671),(1646,4362584093),(1649,69826572509246),(1650,69826572509239),(1651,722987208043732520057752944644),(1652,10773132750418941878293),(1653,2751627281),(1654,2751701009),(1656,405366852517634096),(1658,14362787959),(1662,8892375602351109079176),(1666,139648446742549),(1667,7932955736241568268438),(1668,9408970012505484394658),(1669,123155772080149),(1670,8302007723402040770693),(1671,9261373541367915528231),(1679,963856088674582614),(1680,8560316192426804510918),(1681,8523251547150365376678),(1682,9408852905719624155286),(1683,77380144799411770892746909),(1684,4564091872093495685050651462860957),(1685,1837528577726980174),(1686,9408924972660920205478),(1687,794701),(1688,727944410211952903635519995910),(1691,6510116924),(1692,62870636594533626085965959),(1693,423386197889835030),(1695,8523538514),(1696,58337681405931764137042065),(1698,50581092057133),(1699,131957436235919),(1704,999917878961578119),(1705,2292162378722577750525911377485865),(1706,8523726942),(1707,9076843046387409870887),(1708,7919591511),(1709,572017629976780822),(1711,405366852517273606),(1713,572022031244574771),(1714,968389930576437382),(1715,277332120254906584634660798468),(1716,69826907660338),(1717,71939646596753318401589398),(1718,1071983720276615337),(1720,1475820599486753849348),(1721,1008926177124515936),(1722,572019281996005441),(1724,77380144655278989489971345),(1726,999917878961954963),(1729,17047535735),(1731,508963389318815791),(1732,4686022498755535536207),(1733,491549),(1734,26642407428),(1737,38387564236875824477093932),(1739,1475915176178910044164),(1741,6510231572),(1743,62129655373872),(1747,123155772080221),(1749,463904850171043881),(1750,7584096273),(1752,3542180230654153293840),(1754,56629010030633),(1756,3556950024),(1757,1112516666678870180),(1758,418877650191630380),(1760,292768613348335620),(1762,4362444841),(1766,70126110189806989656260740),(1767,532509),(1771,30226170995112636873490436),(1772,238718270792957957),(1773,10940022805),(1774,92369446043669),(1775,126454307012629),(1777,1022421581367271574),(1781,77380144830941916288123055),(1782,1107986675685154966),(1784,9076653868810755031091),(1785,77077323008161509486805126),(1786,9076653871010919268502),(1787,32989308690452),(1794,9445746397716005191885),(1796,35738289037353),(1798,8523251547150365376647),(1799,9408695262688422813719),(1801,981899629007347752),(1802,69826371108911),(1804,486444291670188037),(1808,8188076092),(1810,1103503968993730758),(1811,8560320682272401825812),(1812,4685891872372753285164),(1813,14647246249521339219972),(1814,117659958689812),(1815,405366852517289988),(1816,3320765255823653003272),(1820,1108009217821393103),(1821,1237045),(1822,17047404663),(1823,8560302678328783331490),(1824,572024230805119023),(1825,1153045214095073440),(1826,119861130412236),(1827,71939609662750368669941926),(1829,1148541614467727558),(1832,123709488226324),(1834,9408884439714182652111),(1836,217709476847662),(1837,55531511857172),(1839,15905554492),(1840,69825901027369),(1841,50582769991700),(1842,531481387455291399),(1843,999917878962077875),(1845,14362787894),(1846,14362869824),(1853,28715308972093318854197292),(1855,9445818456958974558303),(1856,463926289976598566),(1857,12684328980),(1859,6174507028),(1863,67626206666772),(1864,7248551956),(1866,9408965510005369061569),(1868,531454995955236871),(1872,314472437459624834633827098710),(1877,968375087236694163),(1879,2048766024654777453000669905854468),(1885,532535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755655 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c2a687cd0d8d 0x3834088868081bb 0x34e2084c2990e8a 0xf2424c8279009e) (w 0x5240768681045e 0x1f0c425810912a6 0x362427c8a6f0ea2 0x18943e986a90522)) (q (w 0x176406e8577010a 0x19c0768aef0496 0x3760bf809f0076 0x37418e869f04dd) (w 0x18943e98aef0496 0x5fc04f803b010a 0x11a06ec06701da 0x37471e86df0de2))) (q (q (w 0x5fc04f86250076 0x178439a40478fa6 0x29fc5268d2b0312 0x20640dd83010172) (w 0x9340aa8ac9063a 0xae43fa822f0de2 0x153438283ab074e 0x16044258aef0496)) (q (w 0x11c42482d70112 0xa64042806701da 0x27c0bf87d30076 0x168201dc09f0052) (w 0x35c6ec40478cb2 0xc0c5ab834c80cf 0x4146c486310dea 0x1a1c55e88b91196)))) (q (q (q (w 0x554515409f8d52 0x37624185088173 0x1a0415b84f91939 0x235c1de8bf08213) (w 0x3022098c2350c16 0x16246de88d7077a 0x29cc30f41358bb2 0x5de26f8bea8293)) (q (w 0x329c06e84f7047d 0x164a0bfc5450ad2 0xc8c10f41898c42 0x391c4f086ea8333) (w 0x135465a86170b86 0x1a8426986790cea 0x176404f41a787be 0x2dec03e84d88377))) (q (q (w 0x137c71c8439021e 0x7b6354839880fb 0x75e379827f03ad 0x2a0fdc0071069) (w 0xb46288dbb16f6 0x87e26f883b078e 0x8be165865b1635 0x29f41e68a351129)) (q (w 0x1bb426f854514c6 0x81610482048477 0x30245a880250845 0x1b82104c5d9156e) (w 0x8fe34e86b30a92 0x9be51d82d31195 0x19c433e829d00f9 0xa2627c83a480fb))))) (q (q (q (q (w 0x35c38188910eb1 0x34341f68b88858b 0x27ec0d483b7184e 0x1a945bd8b2109b2) (w 0x136c0c287f10f96 0x16ec1768282858f 0x24c49b846f005e 0x692165c0ed0986)) (q (w 0x1eac3c781390dee 0xb2c4168aef12ca 0x69636487f101da 0x11bc24b89371059) (w 0x42c3b681a50692 0x22414141a5821a 0xb4e35f84c08597 0x36c08d806102ed))) (q (q (w 0x14fc59084930b82 0x1d1440b43018a86 0x292c185c34b06d2 0xc062a288370602) (w 0x20ba1a3c61d028d 0xc2c40b83211ada 0x355451d85f506d2 0x109c18088350d0e)) (q (w 0x20dc2a1853f1642 0x20da180c51b0a8a 0x91c3b6430b90f6 0x137c1a489fb05be) (w 0x124c3e583df0b7e 0x14fc590830b102e 0x91e2a285430a36 0xb1c33e867907d5)))) (q (q (q (w 0xf7c26f81a5116e 0x205c12388370d42 0x15142a183010616 0x6c445942478a36) (w 0x134c26a8679034a 0x166426183df09be 0x69616182470d42 0x2c8407681b30125)) (q (w 0x137c27b81a714c6 0x69441b824707be 0xf342ce8c24834b 0xb1e3438e408367) (w 0xc064c18af50b0d 0x8be0c68697045d 0x8bc1a581c917a5 0xc2e0c58e988393))) (q (q (w 0xf0c2f585c50b19 0x9fc3778b908693 0x141c01d8846869b 0x1bbc13883a886df) (w 0x8c411a8932870b 0x5ac1b843998d1a 0xbdc14587470752 0x28a1f5c27f0dde)) (q (w 0x99c6218c4b08aa 0x1c1c38487390ea6 0x1c43c9877d0162 0x774030807700f2) (w 0x25e40aa816102c6 0x64c0ca85cb07d6 0x15bc5b788ab030a 0x6c440d8cf50fa6)))))) (q (q (q (q (q (w 0x18542fa882b04fe 0x28e427860d1096 0x1ebc09d855d108d 0x33241e983ad1996) (w 0xa3c67a884f0dde 0x5bc10040b19036 0x212405882f7067a 0x1f4c30686150146)) (q (w 0x28e427882b04fe 0x1cdc28d854d1a3d 0x2c637783710dce 0xd0415b80c71c59) (w 0xec42380b102d6 0x1922058c84f05ee 0x1b9c28d85cb0f8a 0x211c058828f1992))) (q (q (w 0x1bbc13f80a30076 0x206c67a884f1056 0x4dc31183d28147 0x206c17d83af0752) (w 0x15442e284a68163 0x32c27e82c482c7 0x2c43c98ceb08e6 0x15642ab81630fea)) (q (w 0x26b437786e70a36 0x9a058c81b0fea 0xdc466485ed051e 0x206c3238cf50162) (w 0x2b2a013c6ef0c92 0x11144b28793027a 0x1fd437383f501ee 0x211c377881b0c8e)))) (q (q (q (w 0x38642bf4027804e 0x196c07b833b1092 0xdc466482030bda 0x206c67a80270696) (w 0x1bbc32385d70fea 0x211c24983f4804f 0x129a058c6e70f92 0x1e4c24e8ccf0356)) (q (w 0xd2c1bb80f712ca 0x206c67a86ef0162 0x1f4c05040b18fea 0x9a050c7f51036) (w 0x2832013c0a10162 0x1834425818d01ee 0x28c3fa80270bea 0x9e427882b1036))) (q (q (w 0x35e4050c1c70f5d 0x280405040a38dde 0x28c3c940a18fa6 0x183435c80a105ba) (w 0x28e3fa869f06ea 0x13f40358e3112c9 0x15642ab879308e6 0x71c3d78d79085a)) (q (w 0xdd437786b90142 0x1a9c0ea87f50d3e 0x28c37386e30a36 0x1a7c1ba86ef0fa6) (w 0x2f3c42340a3908e 0xa40518cb10a36 0x20ac1ba884f0dde 0x2a4c3e040a3804e))))) (q (q (q (q (w 0xd3436d80a10c2a 0xdd434f88470146 0x1bbc3e980270052 0xab2013c84f1056) (w 0x12140e940a198fe 0x123c02940a38022 0x3aec41640538146 0x2c63368bdc8147)) (q (w 0x30c20b1ce5f0b21 0x23bc371416f8dde 0x6ae049866a8327 0x71e0da89cf055d) (w 0x20020e9c6ed197d 0xd743f841d58382 0x12e025819684cf 0x1ffa0cbc68f0ec1))) (q (q (w 0x65c3f88a4d091a 0x151426f8e04832f 0x1e94236831285bb 0xcf62a28cb28627) (w 0xcf429888c3127d 0xb7634e859905ba 0x1d9c342817b0cfd 0x1fbc6be8c2b067b)) (q (w 0x245c4a7831f1d76 0x1fc424a87890d32 0xc4c2a284df069b 0x1fdc16e86ed0ffe) (w 0x65c4008343179e 0xebe75d87ee875b 0x4e42a284df0ac5 0xc4c3f889170f12)))) (q (q (q (w 0x126416e86ed0ffe 0x1ffc3f889170f12 0xcf216ec2dd0dda 0xebc26f84431afa) (w 0x1fc416e831f0656 0xeb416ec3130a8a 0x1fdc0cb88010686 0x38ec53e433d979e)) (q (w 0xcf42c0866709be 0x65c4008bcf0fee 0x394097419787b6 0xf0c1fd412f80fe) (w 0xe4420287671836 0x137c4ba80dd078a 0x16ec2b987bf09ee 0x1fda19ec3df0d42))) (q (q (w 0x1fec1ed833d179e 0x2af43cd4197832e 0x147c29489430fde 0x48c3ff86a91196) (w 0x48e283848d0686 0x19f424f82211b35 0x2244fe82fd09ba 0x141c091858b0b02)) (q (w 0xcf42fa82450fee 0x16ec0a388b507be 0x15cc0cb851b0f7e 0xc1c16a41238d42) (w 0xda43f7422181b6 0x180c1b588ca860f 0x2d3462a8dbc875b 0x12343f88ba50a76))))))) (q (q (q (q (q (q (w 0x1fdc28d83a50f12 0xf4e28887a50a0e 0x38a21f5c53b032d 0x338c2f083eb058e) (w 0xf4c3ff85f7013e 0x65c28387f709be 0xf4e35481230ff6 0xfae299853b0821)) (q (w 0x338c181836b0e6a 0x1b1410785f7157a 0x19121fbc9430d52 0x232c24b85f51282) (w 0x1fc4296835d0fee 0xfdc3ff85c5091a 0x65c1e989430bae 0x310a1e9c1230ff6))) (q (q (w 0x1b4c39586530e9e 0x2f0a1fbc68f16d6 0xb4205840f086e 0x12ac33c86670b26) (w 0x2a041c443fd878e 0x11bc70986990c66 0xd34189440b8ffe 0xf645e18c230df6)) (q (w 0x1efc1fe85c50ffe 0xd0c33a84ab0cce 0x48c1e988010d3a 0x13521a6c1970a36) (w 0x1714205834d0192 0x146c3df83c707fa 0x1fc4400869d032e 0xf4c25586750686)))) (q (q (q (w 0x6c12d8d708193 0x2c141c48b750232 0x13543f780ed06aa 0xedc01f83e11856) (w 0x146c3df84ad0192 0xf4c1a187f1032e 0x1fc46be83ae8193 0xb7413487f684b7)) (q (w 0x21c3c4838b18a6 0x19fc01e8c1f063e 0x36c030858102f6 0x45408c87a5018e) (w 0x1fc4400819715de 0x48c3fd83d30686 0xf1c26983cd01da 0xd0c450825b0ece))) (q (q (w 0x65c28d80c919aa 0xf61e988010d3a 0xf426f8b3b0fed 0x3261298cf0810f) (w 0x12ec08c86591cc9 0x3645e8892d1b1a 0x1a2420887591cc6 0x21c2a9890504a7)) (q (w 0x1fdc0cb85770a42 0x48c3fd803d09be 0x137c29587f6810f 0xf6c0438197007a) (w 0x12b408584dc807b 0x186c5ff40878d4a 0x228c36288010d4e 0x19fc18f85b5017a))))) (q (q (q (q (w 0x1efc6be876702f6 0xf427c858b0b02 0xb240c88c7a8247 0x7fa0c8c0fb1956) (w 0x1b720cbc5210a56 0x96e25d84bd0852 0x9a626084291cc5 0x317c58c809b1b2d)) (q (w 0x9a406680d9162e 0xf427c8557089a 0xf427c855b0fde 0x113419582288137) (w 0xf427c855b0aae 0x15dc29082528453 0x1fec226803d09f2 0x25bc15f42dd8112))) (q (q (w 0x8a469782dc869b 0xf427c85570ab6 0x2f2c01e409b8136 0x26e04d87f10686) (w 0x17dc32a831514bd 0xa4c28b838c8453 0xbf44518e3f08da 0x1efc2e2848d092e)) (q (w 0x26c3fb803d09f2 0x99a16ec08d0fea 0x17dc4658307010a 0x1fd419e87fb0ffe) (w 0xb7404d87f7011a 0x12bc342812284cf 0x30ac01e85c50626 0x137c2a2834305fa)))) (q (q (q (w 0x2343fa82671002 0x260a091c09b0fee 0x164414985d71bba 0xf1c0bd81231c7e) (w 0xbf46158d7d0ece 0x99c40083430a8a 0x137c01e84f90f7e 0x26c3fb808d0fea)) (q (w 0x1e9426587108247 0x145c28a893e84cf 0xa4e04d87f7007a 0xb7601e84f904cd) (w 0x1a2c22183fb0ecd 0x1fdc01e87bf0a2e 0xa6404687f50136 0xd0c1148030860f))) (q (q (w 0x377416e84bd0fe2 0xf427c86a5060e 0xcf43fd812309be 0x26c3fb808d0fea) (w 0x116c5dc86d28247 0x12341a187ff0bee 0x1fec34484bd0caa 0x1fdc04687f5067a)) (q (w 0x8a601e84f90136 0x377411482670fe1 0x13ca114c03d09f2 0x12341a1856506ce) (w 0x8a40928ebb0fe2 0xf427c81230fde 0x1fdc04687f5067a 0x136c07682ed0136)))))) (q (q (q (q (q (w 0x1fd404d87f70526 0x31f201ec229011a 0x302c5a38a1d18b6 0x1d7a04dc5d90a0e) (w 0x1a242ad80991896 0xf43fc87fb0ade 0x48c1a881968247 0x2f3c28d8bb70ff6)) (q (w 0x70440086250a0e 0xfaa091c48d0fe2 0x26a41c388d50332 0x1aa449088cb0456) (w 0xf43fc812586ba 0x666400848d0fe2 0x8a65e1861308d5 0x158428b8515127e))) (q (q (w 0x125c0cc85450dda 0x1efc09187f709be 0x69c2e68d208247 0x145c28a84af1786) (w 0x137c091803d0f7e 0x4c431841998a8a 0xe2462a85891b3e 0x1e2434c85d91752)) (q (w 0xf43fc8199074a 0xd0c3f881230ffe 0x4c62a284df0d92 0x11bc24c869917f1) (w 0x1ffc01e87f90262 0x1b241a187f10246 0x18bc22b87308263 0x1b423d870f0ab2)))) (q (q (q (w 0x1314020858509f6 0x66655d81150236 0x1fc4098809b0fed 0xf43fc86c90686) (w 0x75404dc1230ffe 0x1a3c2fb8ea08263 0x1ac407441d58ade 0x156436886d708e2)) (q (w 0xbc455d8b0d0d0e 0x2004296803d0ff2 0x3a609187ff0136 0x662115c09b1935) (w 0x1564313857d0972 0x3a411589570aae 0x48c3ff803d0ff2 0x6ac71587ee81d3))) (q (q (w 0x151c0cc812f01b2 0x1e2427c86270696 0x255c2ab85590daa 0x1d64124854d0cb6) (w 0x2c343438653173e 0x17d42db81851576 0x3a42b684670d42 0x4c43f881d50ff6)) (q (w 0x48c3ff809b1002 0x326c01e87f90986 0x3a43298b350136 0x3a604d88010d0e) (w 0xf43fc84f90521 0x6ac0728108825f 0x28ec3f7834b010a 0x3742b1851b10f6))))) (q (q (q (q (w 0xc7c2fb87fb09ee 0x26a459e8321013e 0x4ec343812f0bb2 0x48c3ff803d0ff2) (w 0x1fdc26f809b1002 0x17f404f410981d2 0x1fe42ec81cd0eaa 0xe9434c87ff007a)) (q (w 0x25442c4850f18ea 0x3a43fb84df0522 0x1fe42ec81090fe2 0x1aa409187ff007a) (w 0x1ffc097809b1002 0x26e04d88010246 0x1492070c0e102f1 0xf6a074c0d911c6))) (q (q (w 0x1234189809b8136 0x1fe426589108213 0x4243ff809b007a 0x48e04d87a50a22) (w 0xd0c097c6870a05 0x4243ff81230fe2 0xf43fc809b0f4a 0x26e046803a807b)) (q (w 0xafa084c6931ad1 0x1162091c151029a 0x4c666986010a6a 0x13520b4c5bf02d1) (w 0x137c1d241799a52 0x736382803c8333 0x3c607880fb0df9 0x26dc6dc80430f21)))) (q (q (q (w 0x281c38c872301e2 0xf7c72540f18d1a 0x78e0f1803c83ab 0xaea115c2d70355) (w 0xf2133c6650cf6 0x9c41d8417382e6 0x19dc15d42938de6 0x77c01e42dd8cc6)) (q (w 0x39543398e9483bf 0x10ec6b983078a96 0x2a3454f80ff0b82 0x1834377823f0fae) (w 0x13741ce85b681ff 0x22541bb83750ce6 0x152c1f28b971d2a 0xc4e377869b0c1a))) (q (q (w 0x8fc18988431ae5 0x1f5c377860d01fe 0x3a5468782c881ff 0x34ec57d851b079a) (w 0x41c1a5869b0c1a 0xdd440e80ff108e 0x27cc22f8d7281ff 0x1acc3eb8a8d13be)) (q (w 0x183434d80ff0dc6 0x26f207fc5bf0dde 0x296c028410788ae 0x1460f980bd0102) (w 0x7ce2f18357171d 0x21bc4318bf110d1 0x2b0c197837e8627 0x152c24d431583ee)))))))) (q (q (q (q (q (q (q (w 0xd3c06843218a92 0x156c1c3847108ee 0x1092068c25d04aa 0x1faa197c53f0a86) (w 0x13044a18ddb01ce 0x1dbc0ac87ca867b 0x13e465986ed0de6 0xb6c26f832f067a)) (q (w 0x5661e183b30776 0x19842c0830d1951 0x17141e1858f065e 0x2852186c6970776) (w 0x2d45e68735052a 0x2b84544815f0822 0x1dac4d4856f1d02 0xeec1dc88c9061a))) (q (q (w 0xc443c0818d174e 0xf41d984c305b6 0x10fc0ac85f2816b 0x1e040f880b50bae) (w 0xecc26182db0622 0x11443b740b5807a 0x6d407384111512 0x45408c8ddb17a2)) (q (w 0x15bc3448b9d1352 0x130c16d83110f02 0x341c11d837e82b3 0x15bc478815901da) (w 0x7f40fb814f02a2 0x232405a87c70d12 0xb6c1888781007a 0x5661dd83b30986)))) (q (q (q (w 0x6d626f84db07dd 0x66420683d916e5 0x46400b878700c2 0x6d40768aef12ca) (w 0x1dac1e185c5065e 0x1a9424b84df02b2 0xb6c01e80b50f8e 0x4943b741598766)) (q (w 0x6620f8c5450333 0x1f2c0f88cb30dda 0x10fc21e876b03ae 0x6661d982db0796) (w 0x2d449a80310f8d 0x100c0cc803d02b2 0xb6c18887810776 0x2d63b583b30986))) (q (q (w 0x1a7407383d70369 0x19044808e2482b3 0x13e44a185d70b1e 0x13342c741998ac2) (w 0x6d64a189670bae 0x1e1c1ae8c5503d9 0x143c00b83a5174a 0x1f2c0da84f90a22)) (q (w 0x5643b781990de6 0xf0c2e2832f0d12 0x137c24b8781016a 0x2e9c1dc82db0622) (w 0x30c26183b303ee 0x56649a8282816b 0x2e1c5ce80e90b35 0x3a610686890ade))))) (q (q (q (q (w 0x3a406d85070981 0x1e044788b8f02b2 0xecc1dd82db0622 0x23405a87ad0ed6) (w 0x56618882da81d3 0x66626080db0b01 0x141c69b831f0699 0x5460a8850716ca)) (q (w 0x2e9c1dd85070332 0xecc07480b50f5a 0x3a62e5803c816b 0x3720ccc3110181) (w 0x15141fa40dd892e 0x4860fe8120836b 0x1220ebc69d0a61 0x152c0d340498b02))) (q (q (w 0x5fe26f817e834f 0x5ba0f6c3770709 0x1a44403416f86ee 0xc4614c8778861b) (w 0xe219ecded13a1 0x1a7c0c940398dda 0x6262c081888327 0x323218ac1fd0629)) (q (w 0x171410f434383fa 0xd3e2ff84e0843f 0x90a0a0c32b0281 0x137c28242438126) (w 0x4c61e7813086a3 0x7a04bc14f012d 0x15bc5ce401f81b2 0xb0c44f89da86cf)))) (q (q (q (w 0x9cc01e43858532 0x9d613a803c84e7 0xf213bc2770079 0x5ac01e416d82da) (w 0x9ae135803c82d7 0xf213ec27d0079 0x171c01e427f84fe 0xe762de803c871b)) (q (w 0xf21d7c5c90079 0x170c01e43b38b82 0xbd617a803c8797 0xf217bc2f70079) (w 0x70c01e42818502 0x9b6136803c8387 0xf203cc0790079 0x1c401e407380e6))) (q (q (w 0x5c60b8803c80e3 0xf2179c2f30079 0x67401e419b8336 0x68e0d1803c833b) (w 0xf20d0c1a10079 0x1dc01e417582ea 0x73e0e7803c80ef 0xf20e2c1c50079)) (q (w 0x76c01e419f833e 0x7660ec803c83b7 0xf20f0c1e10079 0x6c40d6403d83ba) (w 0x6060d88180835b 0xa1a0eec1b105f9 0x6c403d42878362 0xbf60d882fe80f7)))))) (q (q (q (q (q (w 0x18fa0d8c1b105f5 0x171416d42d785ae 0x137c06e840485f7 0x16040b9859285ff) (w 0x2f3c0cb876c879f 0x1e0402f80311a5e 0x141c3b7877f13b2 0xbfc6b98bd90aba)) (q (w 0xed416d80b50806 0xbec20d8421082a 0xbee0d085b2832f 0xf4e1da83b7098d) (w 0x3ec5868d5f0b35 0x1a9408c876f0efe 0x2f3c28d83d30d3a 0x1e43c3847308f2))) (q (q (w 0x156c237840900c2 0xbfc6b981970ed6 0x3a420a841b0842 0x141c05a83b505b6) (w 0x2d407482ff1ae6 0x108420a83b505b6 0xe341e740fb8836 0xbee35182fa87a7)) (q (w 0xf5e0ae82211705 0x1dfc02f80290f59 0x2d7a1edc76d0806 0x1a241ed83e5851e) (w 0xbf418a43ef8656 0x1dfc1ed86a50706 0x65c1f782ad051e 0xbf606d83d70ed6)))) (q (q (q (w 0x36c0ae82210f9d 0x1dac0ac819687af 0x130c17e878107ae 0x1db43798cb282b3) (w 0x1eb419784f91c4e 0x36c2eb89830a0e 0x65c0a685910bd6 0xb6c0ac838d016a)) (q (w 0x1e045cd876e85fb 0xee416d86890d0e 0x20fc1da85ac865f 0x1dbc1dc82db0c1a) (w 0x15ec16989f087b7 0x412169c0db0442 0x1dbc35489430a46 0x3a443d680fb01ce))) (q (q (w 0x15fc06f857d002e 0x36c124832f05a6 0x56617e876b02b2 0xbf616d83b307b5) (w 0x564061432f8d36 0x7f407381d087b7 0xa641da814f03ee 0x39e201802907b6)) (q (w 0x13542e281f10ed5 0x35400b80e705fe 0x4640768b7b0236 0x100c26f80290eda) (w 0x1dfc35280b505b6 0x2dcc1d240e7962e 0x1db40f889d3002e 0x2c6c0db877f0052))))) (q (q (q (q (w 0x1dac3c3856f0b46 0x1a2407485c500d6 0x103c1e683b507b2 0x125c26f84070f02) (w 0x2d416d84030a3a 0xf9a073c0e700c2 0x6de2ad844d09ca 0x100c018831501f5)) (q (w 0x3a0a0e8c6a507b6 0xaf40cb41f1818e 0x130c0e882830b02 0x39c3d683db0a0e) (w 0x175c0a98e9083a3 0x65c0a681510b2a 0x74417982830b02 0x130c1ed83b9016a))) (q (q (w 0x3a420a8c0e70f5a 0x48c2ca80c70bae 0x16040cb854d029a 0xee405a828303ba) (w 0xf7400b84c307b6 0x39c3d681510efe 0x30f43818e58802f 0x1a8417e412386ce)) (q (w 0x334091878118d6 0x1dac3b68c61098a 0xb6c00b83d305ee 0xf6c28383b9016a) (w 0x1eb40a8877f0d1a 0x334091401781ce 0x1e0413f876d098a 0x6640a6814f03b6)))) (q (q (q (w 0xa0c63080fb01d2 0x141c26182db0ed6 0x5443bf868d07b6 0x2d600b80e70f5a) (w 0x1c3418f81b70aad 0x2d42c081971802 0x5443bf83dd002e 0xf6c07387ad0a0e)) (q (w 0x2d6197876e802f 0xaba00bc0170185 0x7606b8117003a 0xf02061c65d1bad) (w 0x53625f8117885e 0x311c16c816d03bd 0x254a0a7c07715f2 0xbd40ef8d2302da))) (q (q (w 0x2f605e82be82a3 0x54e47184650e0d 0x1b20b6c2f70751 0xc208870f08f2) (w 0x10e06c804317a2 0x1b613b826d0401 0x5d60ba83c71161 0x65e0d082f5147d)) (q (w 0x136057804d0155 0x6663738d090dc9 0x11841c8802f002d 0x51c2dd85730c3a) (w 0xa8a017c3df0d42 0x1b3c09a411f823e 0x2e2c5a941d18bb2 0x2f4c58d85f50cb6))))))) (q (q (q (q (q (q (w 0xf20fbc18d0d2e 0x68c07541fd849a 0xa040f140eb87c6 0x6ae1ba81aa8347) (w 0x9b61b48d6315a1 0x60c100829f02a1 0x7840ef827304d6 0x13ba0a8c3cb0342)) (q (w 0x6b20c1c3c30b8a 0x42c75582e90482 0x66c10042418542 0x276c477829f05ca) (w 0xa7e13b81e28503 0x22ea151c1730d55 0x37da011c0250046 0x6846b542bd864a))) (q (q (w 0x1ef216cc3b30c1a 0x1c540ed42fd8d3e 0x1cc0d142ff85ce 0x22e41c08e7a80e7) (w 0x15bc50786d31156 0x37c20d1c6a90d1e 0x114c6de431581da 0x55c2d185a1044a)) (q (w 0x1ec417a81851402 0x196c28888e105de 0xab44e382b1051a 0xc7c3eb80db110e) (w 0x1a7407f885506ea 0x3fc42a86891c76 0x2b4a0abc6250062 0x55c40e854d1a16)))) (q (q (q (w 0x31240b08852865f 0x277c575835f071a 0x152c6b980f7199e 0x5bc30a8cb10d66) (w 0x2804112827106ee 0x24ac06580d70f62 0xcbc422828f1152 0x1f5c18f8157103a)) (q (w 0x1a7407f88550d12 0xccc1cb803c81af 0x32c0308c4901d2 0x8b4569811906be) (w 0x1f8400e827f030a 0xa3c344889b15d6 0xf607f885501ee 0x5ac0abc45d15a5))) (q (q (w 0x9fc17b816d06e2 0x6c4d6800282c3 0x8d414b86090eea 0x112c16782c908a6) (w 0x6343448625111a 0x215401e816101ee 0x25c173403d81fe 0xdd404282990eca)) (q (w 0xcf402c81ac812f 0x9fc5f9827b05fa 0x1661ba83a903da 0x25943d88d790f29) (w 0x13a408d4161995a 0x35e43ca816f80d6 0x1ec419a8330846b 0x8940b080f5046a))))) (q (q (q (q (w 0x332a0b0c0ff035a 0x1ec2112ccad062a 0xbd40b08225046a 0x3fc34e809700b2) (w 0xbd20b0c3750fae 0x1a7404b805902de 0x30a0b7c7d701fe 0x34c6658a9502ba)) (q (w 0x5bc3ca40d39346 0xfc06987b11af2 0x25c02c82f502c2 0x35c01e881d06ea) (w 0x34e07f87d70d3a 0xd04145819b0621 0x16617a805881af 0x5862e783f317cd))) (q (q (w 0x37320b7c16b06e1 0x2f9c5f0804f0bda 0x1445f80110a92 0x1631c8637001a) (w 0x36074860d01d5 0x6cc075c18d12f9 0x5a20d9c369045e 0x192a112c5430c1e)) (q (w 0x8be1c685ed04ee 0x183463b894b0471 0x8e617b8048846b 0x105a138c13d0915) (w 0x441ed427b81ee 0x349a167c00b002a 0x1acc16743158276 0x1a742a281d30dca)))) (q (q (q (w 0xcbe45487b4859f 0x17d407688951a49 0x72407582c9079a 0x1dc2075c545031a) (w 0x2c00b43318276 0x191a005c0150022 0xf6a008c4930bde 0x560098009001e)) (q (w 0x49c2b584410015 0x52219ac4df1c86 0x27fc37383df0cee 0x15141ba8bd705ea) (w 0xe4c0ed41498d3a 0x87400282cf035e 0x7ac2a28be10122 0x18543c28ca1002a))) (q (q (w 0x3a424b827f0c92 0x279c675878c800b 0x1b941c982188123 0x330c66c86670cfa) (w 0x137c34e854506a2 0x8740f141eb82fe 0x23741c34217842e 0x67c086878a843b)) (q (w 0x3441c5419f85e6 0xe3a068c32b0a0e 0xf044644207840e 0xeec1cf42cf81b2) (w 0xe340b98189056e 0xcf6312855c8313 0x33406c81230861 0xe2a1a8c8c90b12)))))) (q (q (q (q (q (w 0xcc2604205840a 0x141c06d82d51d22 0x7340f881888067 0x1ec20c4c50705e6) (w 0xbfc4c6819b0b6a 0x5cc0e680c7063e 0xbcc3eb838d0546 0x1d0c1b641f18532)) (q (w 0xdde2c4842a86db 0x67c17983c90545 0xe3e28b800a8703 0xe463d48a991319) (w 0x4c004800f01cd 0x9cc1b883aa81cf 0xe5e2748ad28727 0x4ec2a683930761))) (q (q (w 0x1fa21c9c2f70de2 0xc7c1a086c506e2 0xea62fa8b52873f 0xc061478d450601) (w 0x1cca1d5c4711611 0x7c3838d71169a 0x2c1408d832901ea 0x40c1d8c12b05da)) (q (w 0x7c6c643b581a2 0xeac55d811b0eb2 0xee606d82ed15c6 0x35c21dac3b5106a) (w 0x7c0208dc1154a 0x46c08a8329160a 0xed4416885909d2 0xec606d83b08653)))) (q (q (q (w 0x260c01982d3105d 0x3a41d880db0a0e 0xb4c1068430876b 0x50405989f10562) (w 0xed441684e90656 0xc02106c3290c4a 0x8dc08a43018a0e 0x12f424f8e38846f)) (q (w 0x2cb2194c4f910ca 0x64001872510be 0x205c6158d7d01f6 0x127c5698689002a) (w 0x3b45318a7d079a 0x46c08a8b0500c6 0x1eac19483a50f1e 0x137c2a2869d01be))) (q (q (w 0x8341d8883101b6 0xaf448f8140841b 0xf062528cae876b 0x8341d8c3b11cd9) (w 0xf1e1e38c1e841b 0x1b40e781c305f9 0x150472285b118a2 0x8bc6238b9503a6)) (q (w 0x34c20e1c4970dda 0x73e2b7836707aa 0x5d415f829d01f5 0xebc0b98581007e) (w 0x364091881f0d9a 0xc7c03c80c7019a 0x11340db878d04d2 0x2cec5e78abb18f2))))) (q (q (q (q (w 0x1894060881d0a0e 0xadc0638e6282eb 0x8be4f4831f02d6 0x156c28d81b7089a) (w 0x3042838abb0aae 0xbf617982990c4a 0x45420887291645 0xefc25c87090e0e)) (q (w 0xd9c59c86d90b12 0x214c2ec89a90ade 0x67c31283810792 0x373c3d843d385e6) (w 0x5d417e8b0507a6 0x5d6312820d0df6 0x215441086fb05f9 0x1894106817505fb))) (q (q (w 0x5d434482fc82eb 0x10620bac20d0c4a 0x156c2ab844d120a 0xf4e42c82fd8a0e) (w 0x3294134835103fd 0x156c5e7844d120a 0xd4640e81ff8a0e 0x3b46de82030709)) (q (w 0x48a1eac1151cb6 0xf5406c8bd11022 0xf561b38c3d1352 0x3b41c2816b053d) (w 0xbcc08d811500c2 0x1c7c25c88e4853f 0x364091c8e30246 0x2c142b78367053e)))) (q (q (q (w 0xd4417e81f110a6 0x1a7410683d301d2 0x113406441f182ea 0x7c423188548193) (w 0x2b8c06441f182ea 0x156c6278ba9179e 0x193c34488550a0e 0x3260ba81f10c9a)) (q (w 0x22bc5a38c6102c9 0x80c0b5827503c6 0x2c1c28d872113d2 0x31e43c78079179e) (w 0x1f2c31286fb0a0e 0x59641682f30532 0x1d643948751039d 0x20bc482852b0eaa))) (q (q (w 0x20d40c48b3b179e 0x205c3448ae302ca 0x8340648831105a 0x59675d80c9811a) (w 0x2ce40128d871d5d 0xef45f140258ade 0x2aec571825282eb 0x6262838831163e)) (q (w 0x26fc36386ad0049 0x141c0c48b470bb2 0x20b42ae882d1062 0x9610680c902ca) (w 0x11c428d822f036d 0x1bec2838b3b179e 0x83414c82f31576 0x23473688470fa6))))))))) (q (q (q (q (q (q (q (q (w 0x3a42064c625004a 0xe6c2ec8165818e 0x6de75d8e6a8313 0x7fc0128e6d0192) (w 0xd4736884b108e 0x7d2012c08d004a 0xe9409c840d0a2a 0x137c073849900f2)) (q (w 0x38fc30f80b08193 0x39c2a283af054a 0x1a7417982e70336 0x1c540f140b18532) (w 0x39c1d781cd0162 0x2c60b8807705e6 0x73e27f86bf0855 0x16246cf82e10c69))) (q (q (w 0xeec33d834c83e3 0x7d62c085910b1e 0x175c31885fb03e1 0xc8c13281cf03ea) (w 0x149c3c6831f065a 0xebc31283810192 0x279c1c841f182e6 0x35f4058801683ff)) (q (w 0x2c626f8545033e 0x2c441081f103fd 0x16d20f8c6250a8a 0x1e7415b8bff14e6) (w 0x8be14c83c90582 0x94e29382890d8d 0x107c2cf82270b41 0x16243678253065a)))) (q (q (q (w 0x251c34489a90ade 0x1894410881f03fe 0x1c94426885e844f 0x2c145d4800307aa) (w 0x1ecc34485d906ce 0x640b8822f0f6a 0x67c1798d7d01f6 0x1a740f88dcf044e)) (q (w 0x189426f80e70a8a 0x7c62eb81f48007 0x8340128ebb0005 0x30dc28881bc8007) (w 0x20bc0b8822f0f56 0xbcc6be80b101f6 0x151434e8817033e 0x2c631284df01ce))) (q (q (w 0x2834319818503f9 0x1d620fac5f908ea 0x7f653787fd0ace 0xc7c213807d057d) (w 0x1c0c0fa81fd0d9a 0x464063806100c6 0x3dc5698b050036 0x15dc16180c90f1e)) (q (w 0x18e2c08173075e 0x2d4459b8357083d 0x130432a84a314be 0x1f606a8c370a22) (w 0x2c020fac4b915a5 0x361c0fa86c70416 0x17642b78bf11706 0x1f43d58063105e))))) (q (q (q (q (w 0x83400188310162 0x9426f85450d3a 0x3ec0b8822e8007 0x1a740cf82f31afa) (w 0x18c75d882480c7 0x151441a8dcf0f72 0x2a031c4df01ce 0x39c28b85150452)) (q (w 0x15143768cb309be 0x5ac03980fa8163 0xe41798d7d027e 0x1ce0738545033e) (w 0x135a073c1ff102d 0x1eac24f80d512d2 0x1cc0738ebb07d2 0x32cc0bf80b10912))) (q (q (w 0xc03180e90dda 0x83434e854509be 0x66c2da4003804a 0xebc0b981cd05fe) (w 0x1cca031c2f30532 0xf5438385f905e2 0x1b3c61e83670ade 0x2c145f883bf0bb2)) (q (w 0x1a7c17980631092 0x85c2f84063811a 0xf3c2c783c307fe 0x1ce2c08173075e) (w 0x373c1258063036d 0x15bc0914063896e 0x21241b380cd01b2 0x23425b81c3053e)))) (q (q (q (w 0x18c42781b701d2 0xc01a8e6d1096 0xe106808d004a 0x4c004800f002d) (w 0x263c1dd81628013 0x2534047849a801f 0xca009c0c10d66 0xe5c40e4025875e)) (q (w 0x37c3d84025804a 0xeac5718e2e806b 0x3840ba806385da 0x266440e881f0492) (w 0x960018007004a 0x144c33a896914f9 0x137c0bf813b0dd2 0x23401d869d0a8a))) (q (q (w 0x9600180250de2 0x1a047c27d1a81 0x85c45340cd8772 0x18414082e91bc6) (w 0x1a7c08a811b01da 0xdd406080cd09d2 0xc01283af05ea 0x3845c3871c819b)) (q (w 0x2c1407a856f098a 0x23c3cb40d9822a 0x3a4463c831f05a6 0xbd41ba85070b72) (w 0x3a3c59840e181b6 0x2e0c4c18519054e 0x1a242b785d91672 0x38442a84e910a6)))))) (q (q (q (q (q (w 0x37c4df87b281c3 0x1ba428384bd0caa 0x1c06680e1006a 0x52201ac0250006) (w 0xd43788bd707b2 0xd2012c0250006 0x9600180250136 0xf0c45f8b1d09d9)) (q (w 0xf3c15280730cfa 0x1534303872d0572 0x5cc1d782f70182 0x1e40f140358b02) (w 0xf743c140cd84fa 0x2082070cc790f1a 0x382073c6890d1a 0xc7c0f840e18a0e))) (q (q (w 0x14446c5898301f7 0x33407087b11a16 0x1c1d78173006a 0xd6001802505ee) (w 0xe6c32a80c71b35 0x141c4a3881f0d82 0x5ac1b8808e81c3 0x31c1cd82b70f2e)) (q (w 0x141c63c80e115a6 0x1eca047c2f70a9a 0x23c07083dd0312 0xc01282f7000e) (w 0xbdc2a68156811f 0x144459b82088247 0x15fc0aa81230f62 0x214c2b785d91b0e)))) (q (q (q (w 0xd40478855103a 0xd60018025000e 0x2b8c55d892d1181 0x366a091c7b30756) (w 0x31c2838123037a 0x8242fd8a028247 0x1a242888d8b066e 0x48c42a88530f62)) (q (w 0x5c40c282b701ca 0x6ac17381cd0032 0xd41ba829901ae 0x9417b80070182) (w 0xb7201ac69d0006 0x13e408780bb073e 0x33640a4856114fa 0x144c24480dd0cea))) (q (q (w 0xe4c2a284df03ae 0xbdc34e80350de2 0x1e4a01ac003004a 0xebc066808d1b5a) (w 0x5f401282f702e6 0x26c0018007006a 0x5f205dc003006a 0xd405d809b011e)) (q (w 0x82c363408f8006 0xdbc2ec8b4717ea 0x6145b785fb0bf2 0x1a7c1ba829905ce) (w 0x21242b78175011e 0x5f405d808d1096 0x9417b80350136 0x452012c003000e))))) (q (q (q (q (w 0x207a01ac2ad1c1e 0x39c06d803301b2 0x6ba047c81d1042 0x2ee0f181db00e2) (w 0x30613f80e903da 0xf406d86250601 0x222418f86ef0d92 0xc01280e9011e)) (q (w 0xc7c06d8034807b 0x1a7c1ba82f500b2 0xc01286ef007a 0x140bf4015802a) (w 0x189400a809b0052 0x1600180250dde 0x9fc0b6816f0181 0x189401882f70dde))) (q (q (w 0x192452e805c802b 0x18ac145861512c6 0x541a0854d0dde 0x14074827f05ee) (w 0xe0048003004a 0x1641280d11039 0x1f941a982370e5d 0x5544c881df030a)) (q (w 0x1444488bb0416 0xbe406d83cb0256 0x1a6c57c82ee800b 0xbec33d80db12d2) (w 0xf7c1e580050342 0x20d41dc882c800b 0x161d88003000a 0xf1425682e3076d)))) (q (q (q (w 0x13dc1ef81d514c6 0x141d8801589be 0x1600180090796 0xcac08088891039) (w 0x14306854f0342 0x36c18040258006 0x153c012882d1392 0xc002860d0c4a)) (q (w 0x124c00540258762 0x32dc33982351caa 0xd636586ed0a8a 0x64c0da82770021) (w 0x6842d786730dc2 0x1bb41d9860d0d36 0x4466b881a8023 0xecc0128035011a))) (q (q (w 0x39b40048003000a 0x141d98025006a 0xbea002c0030012 0x22d2008c1970cf6) (w 0xcc4a340258fa2 0xf7c00880db1d22 0xce00180050796 0x13042ec802301e1)) (q (w 0xa3c28380db1d22 0x1c2cc80330047 0x92019c003000a 0x4440e828f0d1a) (w 0x32ba012c3cb07be 0x260c59c8e8f0966 0x9442985d90492 0xcc40e84e90d1a))))))) (q (q (q (q (q (q (w 0xf2c1ef80070022 0x782012c0050006 0x2d41be807704e6 0xa842cb83e30c32) (w 0x44334866f0cf6 0xdd417a81a1032e 0x2436483cb1cd6 0x4601280050006)) (q (w 0x8e1ad8023109d 0x8c274853d108d 0xc2cc80250022 0x8fc183800a8023) (w 0x3a52011c60d0dde 0x1b042aa86a70a36 0x190c23785d70a0e 0x18341d980ff13e6))) (q (q (w 0x44012c27f0dde 0x27fa008c0050006 0x5fa019c1970cee 0x1bc406f87a90276) (w 0x4404d8033006b 0x52002c003000a 0x266400240118796 0xce6e787b8800b)) (q (w 0x164c2eb83bb10fd 0x15cc0b985810b1e 0x74437a8358807b 0x156c2388477179e) (w 0x287401e8947103e 0x209440b881d0a0e 0x348c0a780b480b3 0xbcc0d08eab033e)))) (q (q (q (w 0x1b241e580590532 0x160a02cc0050006 0x2d4332817105fe 0x684755819f0b5e) (w 0x1c5a02ec29905e6 0x1c5a047c2bb0aea 0x23c0e282bf01ca 0xd2c66e87a90b6a)) (q (w 0x19ec5e7851b14ae 0x2e6c0ce86730cca 0x205c40e800d0a9e 0x16430683b300ba) (w 0xc34d80090d92 0x1dc05a400d800a 0xe7401e405980e2 0x1d2448d82ce807b))) (q (q (w 0x396439a826911ae 0x262c6978ca508e2 0x1762838b7f1676 0x33a419c871b0e79) (w 0x1b1c74886ad0b56 0x302c2ec89bf0af2 0xf7401e882f168e 0xc2838ebb106a)) (q (w 0x34051800d000a 0x23c19e800c811f 0x442006c00d0146 0xbfc0ef82b700e2) (w 0xbac69188ef02d6 0x1a6c14c82f30342 0x174159408f8796 0x240478e6b1cda))))) (q (q (q (q (w 0x5f400680050006 0x44410c405d801a 0x16bc477805b0cca 0x68416c8d231a5a) (w 0x24735829905e6 0xecc30680050d36 0xcf402e800d0006 0x36006817d00ba)) (q (w 0x13b202dc299032d 0x164c0398cb5087e 0x15cc0b985810b1e 0x26ea02ec3df0796) (w 0x45408c825b0086 0x3dc5828b1f0ab6 0x384346818915c6 0xbdc003850700ba))) (q (q (w 0xc002800d00b6 0xecc4ef80228087 0x8e13f86ef0c1a 0x31c25c80b9056d) (w 0x14443d8854d15a6 0x31c4c1407385ee 0x214c2ec80730db2 0x10c42c881d00ba)) (q (w 0x3402d82f70046 0x162011c003000a 0x17c411c8217053a 0x16042c78593087e) (w 0xf2c17b857302e6 0x10c63488488087 0x1b2400385070312 0xc002800d05ee)))) (q (q (q (w 0x94011817d0046 0x44006c003001a 0x23a011c0090006 0x6dc00280030012) (w 0x26a002c0231cda 0x2400680050022 0x2c3c70440038006 0x4ac597886d0e5e)) (q (w 0xc0688103000b 0x4643687e6801b 0x3442c826109d2 0x9844a7400d8006) (w 0xf340a586e48047 0x2f240e4834b01da 0x18a012c69d1b56 0x2b2021cabb1702))) (q (q (w 0x173c0b08be707f2 0x24c03a891280b7 0x1bac5648d4700b6 0xdd434e86b30686) (w 0xe8404e405b826e 0x29c0578d4700ae 0xfe46be405d86ea 0x1d40378159010e)) (q (w 0x17408685a880c7 0x2c041849114ee 0x16e09b837500b6 0x19f404083a10f6d) (w 0x7a405480a7015a 0x4dc1ba869d0b52 0x176243841d0826 0x9e46a3801317fd)))))) (q (q (q (q (q (w 0x24c03f8b27014e 0x16c209848700ba 0x2b22009c13700c6 0x29c05780571bea) (w 0x15c0e580aa80b7 0x1bc0ac82a11486 0xdd434e805b00ea 0x13442678c2680b7)) (q (w 0xa02dc05b0126 0xf340fb405d8086 0x1a7426b84d50cea 0x1ce067846480df) (w 0x2c041849100b5 0x4dc009854b0a92 0x20b40048ceb0f2a 0x5f406f87b109d2))) (q (q (w 0x3602f8003001a 0x1a2400683e51039 0x36001805f10aa 0x1e3c26f83290749) (w 0x36c06f87ab19d6 0x151434e80230027 0x84202dc00d0006 0x325a041c13d1592)) (q (w 0x37452f856109f2 0xdd437385f509be 0x1bc40eb85450d3a 0x16c01a805b001a) (w 0x272c0094035801a 0x94378818d0d12 0x342a2869d006a 0x1682009c0030d12)))) (q (q (q (w 0x196c4e783b50c0a 0xab428782d3178e 0x259c0a080b30ffa 0x40c344886d0656) (w 0x4e001801303f6 0x4c001802310cd 0x25940418798804b 0x1ad407680931a8e)) (q (w 0x8541ba85a90dce 0x9441886f113fe 0xc00685450012 0x3dc53240258026) (w 0x20c4378832f0276 0x39c41081b119ae 0xc00980db004a 0x8c4154013801a))) (q (q (w 0x23442780258136 0x360018013001a 0x20a2009cd9f17ed 0x1d6c5a54035872a) (w 0xd400084b50e5e 0x1c0a000c68d108a 0x1af439787570782 0x63468001064a)) (q (w 0xe6412883651651 0xd6147868d030e 0x1cc381870b0e5d 0x57425c8a2a80b7) (w 0xd402d800113f2 0xaac5a4868d0616 0x4840524001851e 0x1f640ac849b00fe))))) (q (q (q (q (w 0xd609b8063010e 0x1e52008c2610021 0x6a402b80351492 0x16ec30b8619030a) (w 0x241ef8147116a 0x6fc1bd8632806b 0x15c5978a5480af 0x16ec1e185f5030a)) (q (w 0x2c1ef8147116a 0x20b401a854b0a92 0xaf440e800d0022 0x100442980df0f62) (w 0x266402e800309d2 0x40c00281fa8023 0x460088003000b 0xd640f85bb0029))) (q (q (w 0xd2011c0230005 0xc00480db0802 0x27fc33a81d4806b 0x440068035034a) (w 0x342cc80010046 0x574218400d8006 0x21b405982b11582 0x12008c32b0282)) (q (w 0x211a002c003001a 0x94002808d00be 0xacc0028003011a 0xd2c1d44005800a) (w 0x360c682c90896 0x1d8c5568d9f08fd 0x2cbc103820b041e 0x8e57482610fce)))) (q (q (q (w 0x2aec1d58ae30df1 0x8a01ac003004b 0x2c62011c321084e 0xcb43f3405784c2) (w 0x18e1308ae900bb 0x31c5a986630e25 0x6b45778115048a 0x17441ba8a3f01da)) (q (w 0x18c41680850eca 0x112a039c81d0532 0x3dc384888d17d2 0x20e5c089ad160a) (w 0x1442a80730986 0x2d12039c0350006 0x1d6409b8d9f049a 0x25945978d0b0f2a))) (q (q (w 0x88c076828b022a 0x18c41680850ba2 0x16244d482990012 0x22442985d90006) (w 0x1cc043c035000a 0xd7c1b2872e811f 0x1784009409d8676 0x1ddc04e81e504b2)) (q (w 0x4e5c08b2f01ee 0x1a3403985990d92 0xd4001808f103a 0x15341e4812880e7) (w 0x1ec427a813700fe 0x259457781f90f2a 0x28fc12080ed035a 0x2143b285d10356)))))))) (q (q (q (q (q (w 0x2072047c69d0532 0x8c416808f0106 0x21c011c4c310aa 0xc01a800500e6) (w 0x20743468012810f 0x1cc0118599010e 0xc00286c9006a 0x8e11e82868027)) (q (w 0x341e686751c95 0x1bc0768545111a 0xcb4587400d8a8a 0x137c00940358712) (w 0x15142e7817880df 0x220401180a680e7 0x1264028807500fe 0x24c1e489650f1e))) (q (q (w 0x3b403188171856 0x1bc0bf86f100e6 0x151400180050012 0x69440b40238026) (w 0x1be1b8819880a3 0x18c3d5807d1061 0x137c0bf86f100e7 0x4c2a280030d3a)) (q (w 0x2ac415f40238046 0x13c1db802d0056 0x158c130843d080e 0x12b406e800b00a2) (w 0x1bc47338a631c4a 0xf7c0ea84f7034e 0x2401184df02fe 0x4c2a28003000a)))) (q (q (q (w 0x130c04188308047 0x8c0bf86f11d76 0x1da203ec0030026 0xa6c48c407f8792) (w 0xac01681428107 0x10f4203804f05b6 0x37400581dd0ac6 0x69c37884d5095a)) (q (w 0x5fc1ef81d509ee 0x8c161807d09be 0x4c2a280050006 0x2b9433380bc8047) (w 0x5541e4818514fa 0xa6461581bf01da 0x205c0358965155a 0x4e41f680630f1e))) (q (q (w 0x1403984df0a8a 0x137c01185450d3a 0x772016c0030026 0x18415d8d0d0126) (w 0x3b408a8119018e 0x399c712800b063e 0x13dc0d38ae909aa 0x14016805107be)) (q (w 0xc00984df0a8a 0x3402b8830805b 0xb4001801309be 0x8646868180809f) (w 0x46406380610286 0x16ec00580ed022a 0x69c26a8e671c4a 0xf7c00a81d509ee))))) (q (q (q (q (w 0xb416181dd009e 0x151400180050012 0x15d2016c01309be 0x6ac4f486630682) (w 0x37cc2dd81ea809f 0x27a40f781ac80e7 0x19dc66c8085147e 0x1a7400485130122)) (q (w 0x1bc426f85450006 0x1bc5eb807280fb 0x151434e83df002a 0x377a00ac6f109be) (w 0x5403e8ad3001a 0x137c016813b027a 0xc00480130046 0x1d41e34013800a))) (q (q (w 0xf4c41a401582f6 0x2094165801310ce 0x4c42c84c3000a 0x4c41a8ebb0006) (w 0xe2a011c013000e 0x2204541402d806a 0x35f416d802d049a 0x151459784df1856)) (q (w 0x4c01180030066 0x27fc042804e805b 0xa6401688351912 0x154400980050012) (w 0x32002c0230a8a 0x3aec41a400d89be 0x4c00288250047 0x1fa002c013000e)))) (q (q (q (w 0x9442340078a9a 0xc04680050027 0x26c031882a805b 0x140168003011a) (w 0xe2a002c0050566 0x2e32016c00300ba 0x2cbc5e78d2f15c6 0x211a027c003006b)) (q (w 0x20b4377808d01a6 0x14364802d009e 0x175401084c080bb 0x1b2437780d28043) (w 0x1be49c800280c7 0x19cc3318349103d 0xa41a4882e80e7 0x2c339866300e6))) (w 0x15140e986e50d66 0x9c1a586ed0d3a 0x1bc04680050c4a 0x7380ba))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,508962836677304361),(1,2089000),(2,2089200),(3,594280436981427430575810945076),(4,163),(5,14631420108),(6,9408852905712442335273),(7,1044961018637942844),(8,504438895950503956),(9,1008923971859169321),(10,8449315932274064138292),(11,9798992004),(13,180229),(14,29140413759493),(15,3556843525),(16,50580756439045),(17,131954281152567),(18,7584096297),(19,1148535560240545856),(20,123708011634800),(22,17113292848),(23,76775645023141755679858834),(24,106115153920052),(25,131951865233473),(26,794665),(27,314467298971399064510628577326),(28,77077913344504263832076450),(29,123709421002838),(30,1040457414178406440),(33,62128916963369),(35,531485236082139174),(36,8449478081654073696308),(37,21460573363691889757585447),(38,7674638256168252833927),(39,2089057),(40,72544072586067930838990902),(41,8892375598502818381959),(42,490925348289355796),(43,62126769496105),(44,1040411787466358824),(45,3394439625634528411652),(46,17114595376),(47,794677),(49,9408924968261799911520),(51,29140413915141),(54,1085469776657268776),(55,140192095133740),(56,9195020328),(57,9408289872192848920620),(59,9195003944),(60,9731907624),(61,648593671881523241),(65,74357940935341591244529716),(66,106115288719412),(68,127008962437172),(69,31133566358615309953417220),(70,87),(72,819740903752515625),(73,1080982120351064196),(75,633902378211998691249024852020),(76,6778658893),(78,119688009821171855262924804),(79,69826572566636),(80,59377654865940),(88,1148550411231879325),(89,4026966021),(93,574473698252265859756737200168),(97,3689587533561049694212),(98,7932969247039644942388),(100,70125999572398986744700968),(102,8560158546095391252520),(107,74356059200793091890380840),(110,15101280465),(111,434205),(113,86321663205428),(114,86321663090740),(116,16175145000),(117,5192928275964873157226666106740777),(119,71335072956955161271705745),(121,572009384579162156),(125,70126146885084519554588724),(126,67076987822125),(130,8523710524),(131,33854018585813373099032620),(132,8523276338),(137,77077913330981370321977396),(139,1459221261091119108),(143,7748474770410060284051),(146,8523653185),(147,9445746396066469249184),(150,68010194789996373361197108),(151,69826572492829),(152,69825901289551),(153,8523726871),(154,4169419067105569259564),(162,14966317111),(163,130857387729111),(166,11953940570859320279044),(168,4685801177438910023809953220173864),(169,222657278689284),(175,55531914207237),(178,10000105569),(179,10773348923201055662084),(180,8892402627248012378327),(181,95118829191208),(184,90718635196456),(185,125905154768936),(187,8560329705424642769032),(190,15034138720),(191,1153061707440644256),(193,1085493418774864008),(200,2393482808296526593231277273612295),(205,100617059360808),(207,968374534258720808),(208,127005875298344),(209,38387195256956705952972844),(217,549710667369640005756527239209),(221,69826572566629),(224,8523620417),(227,255031667983396377978766172164),(230,1031427681042202664),(231,34155954852260762695893036),(233,1148550411231813822),(236,6789194543930004275240),(237,8560118009300832780328),(241,8560118009300698333224),(249,67077122334797),(253,16107044928),(256,102266259734690),(258,454917442796748845),(260,279804977649876333548764725277),(267,8744801627218558124072),(269,2393596711172995571834372174790660),(270,74355727132375417769959484),(271,72846230253995294234689669),(272,7315300388),(273,8523265057949247488175),(274,1085494518890553551),(277,594280437793124716511207915572),(281,6241763369),(285,631422266118178911166804058210),(289,4868350298464477935338960794452081),(291,8523409194579947683904),(307,1022420481855356980),(309,106114751782952),(310,69826908110903),(311,4685936907269448351788),(312,77379554359468629777588276),(313,106114751766568),(317,531458844581527593),(319,132504104607784),(321,1026874047126208553),(322,8523358261),(325,869298643609600052),(328,69826572492892),(329,72846082535912671599255712),(332,12282388532),(333,12550823988),(337,8449437548705657290792),(340,33854018585800178959499308),(345,16107880560),(346,1085494519158644788),(347,846777896022474804),(348,9002857885867223318580),(350,3959857172),(351,9002857882567748780084),(354,240188780698889960293157453830),(355,69827176570927),(360,819740900598718518),(362,6174449700),(363,74357387384380797488382004),(367,4706091021635264689054719474417796),(370,855785096552431766),(377,101717106917416),(378,106115288719400),(379,106115287646248),(388,495452590638030889),(390,69825297309743),(391,8560329705974398378119),(392,74356059173765447081541684),(393,9372026979814160187460),(394,77380144799411770893017245),(395,16040583295),(396,105563585773628),(397,67077793030189),(398,17047404670),(408,633893309312767016789217656989),(410,9445800442560465469600),(413,35665599322618872151064580),(414,16174030903),(415,103916399468596),(418,574469468155712438562414846084),(419,9372026980363983839438),(420,1099010815599329485),(423,4685981962510329921594),(432,38385719337267581029810204),(435,64878099079175),(438,38083524784860919811653676),(439,117660696944726),(440,140200686117036),(443,34156139364755088251158572),(444,6308945990),(454,132506789388328),(455,1013431426824650909),(461,6789068413999151587380),(462,128108608659496),(465,9445818463007228567728),(470,8523669551),(471,15638241320),(484,1080950232232017972),(485,15638257704),(491,6778429481),(494,6510010397),(500,8302030241949530341440),(501,224308895670348),(504,9076798002144060530711),(507,314470019238942623763918077996),(527,34156250045217882449068076),(536,4132561619850535206916),(537,4685977453959947206716),(549,495452587550908438),(552,8523472967),(557,572024230469492830),(562,6174179347),(564,9076811514592278274183),(576,1513271053957955600),(580,1153045214095073436),(589,131956026753228),(621,123709488226454),(625,1148550411634614448),(633,38386789261939053112442908),(635,127008694296791),(641,572022031446220829),(646,67073766473773),(663,8892371093803142529220),(678,106115556941876),(686,7516987447),(687,106115556941879),(698,9002857885867223064628),(704,16443547700),(708,884827),(723,70126220946839223789994117),(730,851275997957562420),(745,8412422444675662381108),(746,37936372719621),(750,846777894210412596),(754,69825767161901),(755,8449437545956878884916),(771,1022420481855488052),(797,1112492474402897972),(798,69822679662614),(833,8412548518521824772136),(837,8449437545957482864692),(842,414374051772399622),(859,1099010815733571789),(870,3689700137295495086084),(876,6789068413999151546420),(883,1153061708313116862),(894,213856219611140),(895,8523276326),(897,218254266122244),(899,222652312633348),(909,3252517),(915,3252519),(918,9002857885865813893172),(919,217707194990636),(921,222105241501740),(922,224854020571180),(925,14610114072242869862441),(933,3318085),(940,217709342736460),(942,3318097),(953,69825364328489),(957,55617340012335922936791142),(979,4686022496006555099177),(987,74356059178275094828253334),(1005,572022031446220853),(1009,67074571878445),(1017,9003042556540749619220),(1022,745532),(1077,31888924573737),(1081,628947897750361596845895565510),(1084,69826907979838),(1085,8523595831),(1086,69826907979835),(1095,8523620407),(1099,67624126308374),(1100,51682885394454),(1105,8523579452),(1114,127008962699430),(1115,1040450275608510614),(1118,8523726935),(1124,745540),(1125,8523726910),(1131,3320765255823988736044),(1146,572022030372397118),(1148,3689619059860033404934),(1153,72846562326919316090921136),(1158,1085494519158989007),(1166,33854018585810625662386222),(1168,8523358256),(1174,3689754181594427990020),(1179,8523620432),(1180,35738356121641),(1182,454892702644117542),(1185,8523710556),(1187,1080989267109191734),(1193,869299743725289634),(1198,73753035317191151377662044),(1199,8255143956),(1202,2751643665),(1210,1085494519159070935),(1216,7986839644),(1217,7248510996),(1225,37386952409108),(1227,3557179428),(1228,450613),(1236,827469),(1240,1220630),(1242,9076770979995400183955),(1246,33854018585804027250196524),(1249,62870636653085369849487502),(1251,50581561843732),(1258,8523538497),(1262,9371914363979785339006),(1269,5503164436),(1276,454893802491289620),(1277,972895730301067411),(1282,633893309312739995191453434013),(1286,495452587550883862),(1287,38387490413869084560539692),(1289,8560329707622524969126),(1291,8523358268),(1293,8523538487),(1298,77379554476576516559077533),(1307,896281203945783334),(1309,8523595838),(1310,8523538494),(1326,9445818464106740195504),(1335,26575872078),(1346,56627600588807),(1348,56631627399206),(1357,633902378211998707192077582498),(1372,373841655125557252),(1373,7584096333),(1374,67077793497165),(1376,37387422310420),(1383,8523620444),(1384,64875347238962),(1385,450580),(1391,2751700997),(1393,794715),(1395,69826572197929),(1397,463901001746030614),(1399,237590),(1401,139648446742583),(1403,6174760980),(1407,64875347238931),(1408,32644391618763516815966236),(1410,19),(1418,60480052543558),(1427,7674638256169058181253),(1431,3252265),(1448,6174498845),(1450,4353940564784772931625),(1451,572024230804594735),(1453,9445818447610508075117),(1459,4132476041012858945552),(1460,1040453574210543826),(1461,572022031244574779),(1463,60480052568102),(1468,5192925804921273141655915116216513),(1469,9076811514592278274198),(1470,531481387656945711),(1471,6174548027),(1472,335877),(1473,59380540940324),(1484,6644531220),(1490,8523358267),(1491,108312969494662),(1492,532539),(1496,10846928735012546469897),(1501,7121262964898364047376),(1502,9371815281487770419216),(1503,64874877435942),(1514,69823350825001),(1516,1040481),(1526,8892371093803612373128),(1548,4362469421),(1558,69823657410009289765077124),(1563,671773),(1566,531481387657076783),(1573,531481387455881295),(1575,8187953229),(1578,4362444817),(1589,8523358263),(1592,4686022498755535159343),(1597,19345063877848428137775132),(1610,9445818460806795624559),(1612,572019281391935567),(1625,9445818456959444811991),(1628,17047142519),(1635,2751643653),(1640,8523276341),(1641,8523489359),(1646,4362584093),(1649,69826572509246),(1650,69826572509239),(1651,722987208043732520057752944644),(1654,2751701009),(1662,8892375602351109079176),(1666,139648446742549),(1670,8302007723402040770693),(1681,8523251547150365376678),(1695,8523538514),(1704,999917878961578119),(1705,2292162378722577750525911377485865),(1706,8523726942),(1707,9076843046387409870887),(1708,7919591511),(1709,572017629976780822),(1714,968389930576437382),(1715,277332120254906584634660798468),(1722,572019281996005441),(1726,999917878961954963),(1729,17047535735),(1732,4686022498755535536207),(1733,491549),(1734,26642407428),(1737,38387564236875824477093932),(1743,62129655373872),(1747,123155772080221),(1752,3542180230654153293840),(1754,56629010030633),(1756,3556950024),(1758,418877650191630380),(1760,292768613348335620),(1762,4362444841),(1767,532509),(1775,126454307012629),(1781,77380144830941916288123055),(1802,69826371108911),(1808,8188076092),(1820,1108009217821393103),(1823,8560302678328783331490),(1825,1153045214095073440),(1832,123709488226324),(1840,69825901027369),(1845,14362787894),(1846,14362869824),(1855,9445818456958974558303),(1859,6174507028),(1877,968375087236694163),(1885,532535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755655 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x20c203ac4f91965 0x24f45b78821012e 0xc7c181836d045a 0x1b2403980750d8a) (w 0x1b9435385f50006 0x1a742a286e70c1a 0x1894013834b0dda 0x174037808d000a)) (q (w 0x341a4885c80df 0x183433986630006 0x1b94359800b0dce 0x9c2a2869d03a6) (w 0x14376808d0c4a 0x1d66ef8ad280e7 0xc1848831062a 0x2c373860d0bea))) (q (q (w 0x151434e86e50d66 0x1bb40468625004e 0x1ce039800503a6 0xd2c02e806f06aa) (w 0x1a742a28a9a80df 0x3064013407d8dda 0x1bc101807d0c4a 0x141a5805d011a)) (q (w 0x18c416406f8012 0x1acc005404f809e 0x1a7437681d30dca 0x2c43d540638a8a) (w 0xc5401487a880ff 0x18c31280df00fe 0x1fe00285450dda 0x8423286590435)))) (q (q (q (w 0x144461b8b5101aa 0x20c434480b10f56 0x17d4004807d0406 0x151437686e70c1a) (w 0x140468625004e 0x8602e802d0006 0x44c18a82710121 0x1f4001807f0042)) (q (w 0x151437680630012 0x234312802d004e 0x172010c00500ba 0x1431280270162) (w 0x8ea031c02d011a 0x30dc577865901da 0x20c434480630f56 0x2340028625004e))) (q (q (w 0xfc2031c05d005a 0x1ea461b8aef09be 0x1a7403183750162 0x189401380210a8a) (w 0x174016808d000a 0x18e30681688043 0xb401385450042 0x17404680050c4a)) (q (w 0xdc4101827a8043 0x18c34680031062 0xc34680eb00e6 0x9c2a2806f0042) (w 0x1bb40468625005a 0x1202010c00500ba 0x141c5bf87330eba 0x95c5d4886a805b))))) (q (q (q (q (w 0x1760108003049e 0xb2027c005009e 0x211c12f824f04ae 0xc046804f004e) (w 0xb601080050c4a 0x242027c5ed0745 0x2c40bf8063827a 0x9c00186ed102e)) (q (w 0x234002862500ba 0x1294045406f805a 0xfa44178b511702 0x13c3d5848909f2) (w 0x80c41880b11966 0x2403780390052 0x15143768021049a 0x14312805d004e))) (q (q (w 0xe6001802d011a 0xe4058800d00e9 0x189402e80270006 0xe016808d000a) (w 0x14010824d09c5 0xb12001c003005a 0x46c08c80cb01ea 0x861ef852e801b)) (q (w 0xb65078e1511ad 0x364a01cc5071059 0xccc397404f8bfe 0x19c218405d864a) (w 0x12f426086c10cba 0x1be06d895f01b6 0x137c26d8b7b0015 0x1d6004820080e7)))) (q (q (q (w 0xa2a03ec0090b69 0x24616407f8012 0x22e0048a04810f 0x38fa047c00912a5) (w 0x2418840918012 0x26e0048344812f 0xb5a051c00905bd 0x2411540a58012)) (q (w 0x2a60048330814f 0x1b2055c00902a1 0x2406b406d8012 0x78c5d38cfc8013) (w 0x2b6074801700ee 0x2aa057c3df0b4d 0x2a202cc2f500b2 0x3ba054c6f31bd6))) (q (q (w 0x13404a40b18bd6 0x5a026c0811386 0x1b4203bc07700e2 0x20c2040c5fd0a52) (w 0x12c2d0405180a2 0x2bdc46b404b8b3e 0xfac6aa85fd009e 0x2142027c2bd0e6a)) (q (w 0xc4134027804e 0x2d60018868812b 0x2a205cc53f0015 0x2a63798649062e) (w 0x216a05ec003106d 0x15405040c18006 0xc3c00b40558666 0x42c15087b68143)))))) (q (q (q (q (q (w 0xd8c5b540cb8d4a 0x1667558058819f 0x134c20684ad00ed 0x137c27b80dd048e) (w 0x3461ef83cb0d42 0xf2c27b80dd02ed 0x35e001886281a7 0x1da06cc00310dd)) (q (w 0xba055c0ab1d56 0x2f5443540e193f6 0x3ae001831c81cf 0x36c0618ce7132d) (w 0x54c05b814c8187 0x1c6438f86fd0e96 0x7c02080db0186 0x10606d81150236))) (q (q (w 0x16205bc0030f75 0x16617a81a1116a 0x72061c00310a1 0x1a1c3ed401d9132) (w 0x3c601d882a81df 0x284c05540f5908e 0xf2c1ef81a105ea 0x21544168847103a)) (q (w 0x3be07780408157 0x20aa07fc27f1205 0x1ea2068c83101a2 0x9fc41080df0152) (w 0x3a424b80d10052 0x3bc0fd8cd10156 0x3cc22d40a980be 0x17dc6718abd0636)))) (q (q (q (w 0x2e0c08b40ab8d52 0x55411082d51326 0x36c030801f03c6 0xaf439a874d0236) (w 0x207417a80db00aa 0xeb4074827f19a2 0x3be05581fb105a 0x1ea4325813b0669)) (q (w 0x3a4014827f0de6 0x2a240b340f3892e 0x10341dd83cd1326 0x18400f8bb119fa) (w 0x46c06d849701d2 0xaf4397871b0e4e 0x15407a83ad09be 0x7ec0778cd101b6))) (q (q (w 0x7e02f80a90156 0x266404a80590075 0xee05e805f0182 0xddc20f8b7d0095) (w 0x17644d489830b12 0xaf402086890ade 0x1064cc80db00aa 0x10401489990129)) (q (w 0x2f4060803b016a 0x46200fc05f003e 0x14343998707008a 0xd8c1b58379003a) (w 0x28f429c865d0952 0x7607c86a91a7e 0xe1a00fc08d003d 0x45402a80b31b82))))) (q (q (q (q (w 0x7e00f80db0656 0x169201dc3df01c1 0x16c6de84510c02 0x2fb441883ad038e) (w 0x46c030806900ca 0xaf402a868709be 0xe3a020c49701b6 0x394409d856b024e)) (q (w 0x10401486f30f52 0x36c26f81fb092e 0x143c0a9404199a2 0x1ccc027806900ca) (w 0xaf402082c70236 0x37c07880db00aa 0x106354801f050a 0x14b45b3806b0019))) (q (q (w 0x334c567850b09fa 0x2152006c043126e 0x10e2fa8a0f028e 0x143c02187731aa9) (w 0x14ec64c404389fe 0x177c0ad84a3125a 0xb5425e84c100de 0xaf442980431286)) (q (w 0x211c06d83d700aa 0x74020801f001a 0x35c4ba80b4801b 0x25407b89f915d6) (w 0x4405e80270052 0x3400f80db01b2 0x23e41e88b148023 0x143c496841f0cb6)))) (q (q (q (w 0x2cc56087fd055a 0x7615e8055138e 0x1940dc81cf00b5 0x15402e8d8d1b72) (w 0xf5c05a801d057a 0x3406d82af00ce 0x2e62013c01f0022 0x1061288b55039e)) (q (w 0x36f420f8c4b0c5d 0x12f4627822109fe 0x195c32d865d054e 0x360c00e8041004e) (w 0xaf402a83d7016a 0x44006800301b6 0x404a401d803e 0x35c00e85990076))) (q (q (w 0xc18e83d709be 0x3400f80110c4a 0x402f80c08003 0x2e2000c08d001a) (w 0x1e406481830a86 0x38e2006c4df01d2 0x1a841a3802f095a 0x8c448e401189be)) (q (w 0xba40cd837e803b 0xa842568eab023e 0x4041401f8d4a 0x9ac03a402780ea) (w 0xee303858e805f 0x400780fb1285 0x1060e08094801f 0x160410982170075))))))) (q (q (q (q (q (q (w 0xee000817303c6 0x1adc30880270015 0x3aec0204027828e 0x181c06387f28083) (w 0x16040b982f7056e 0x177400b40438002 0x116000854d0e5a 0xcf40018bd9104d)) (q (w 0x1c0c2ea803c8097 0x1d6441886290d2a 0x23d467188cb0322 0x177c040836115fe) (w 0x228c4a186a90bc2 0x20dc01c883507ba 0xe600080030aa2 0xf74021855f0f75))) (q (q (w 0x1040258039111e 0xd601a80031972 0xa6c0f1803b005d 0x153400382b900e2) (w 0xbdc1d781730b02 0xb442ad40078002 0x3343c6847d000e 0x20940b983af05ee)) (q (w 0xd402088170096 0x12c41280250002 0x181c4ae402f806a 0x78c0388044806b) (w 0x5cc2c0827f05ee 0xd201cc001071a 0xd618f80010b02 0x21200ac0010029)))) (q (q (q (w 0x415f403b8002 0x10600082b6807b 0xa62021c0010b01 0x419f40458002) (w 0x13e000807c8097 0x177202ac00100fd 0x42f340598002 0x176000828280b7)) (q (w 0x15d202fc0010d05 0x409640658002 0x1a6000868a80cf 0x174a035c0010c75) (w 0x436c406f8002 0x1d60008c7a80e3 0x22203cc0011601 0x404b407d8002))) (q (q (w 0x20600084f280ff 0xad2018c0010061 0x406240838002 0x226000839a810b) (w 0x12204bc00101c5 0x42a640498002 0x2ae00083c88153 0x822059c00101c9)) (q (w 0x40b940b98002 0x32600082f6818b 0x99a052c0010149 0x40b840cd8002) (w 0x36e00082f281b3 0x73206fc00102d5 0x415140e18002 0x29e00080a681c7))))) (q (q (q (q (w 0x22072c001033d 0x5140d940018002 0xcb408340098d2e 0x10cc51d88cb0646) (w 0xf60aa803c81df 0x144401ac0350d89 0x32401c87b101eb 0x20b473080c5071a)) (q (w 0xc42d86a91d76 0x9a07cc02f10b2 0x243404185730086 0x216407c88550d42) (w 0x286c4234027805e 0xbc001885b004e 0x143c62a826e804f 0x3e605980168107))) (q (q (w 0x3fc05d824503b5 0x1b3205dc0c904fe 0x2b4432e8c4f0036 0x2bfc354857701ee) (w 0x65437f401b817a 0x2f446586010036 0x2ec05e883106d2 0xe340628975092e)) (q (w 0x1bfa00dc0031972 0x1b544658457003a 0x6a00ec3690d52 0x2200dc0271d76) (w 0x4ec73f40fb89be 0x1bcc57787b510f6 0x25d407d883101ee 0x17d45de8a5c81f7)))) (q (q (q (w 0x63407b8a0d12ca 0x3ec05e80b50de6 0x6c75d802712ea 0x14ec6b3401b8006) (w 0x356c57f818b030e 0xda437f887b198e 0x3c207dce6101ee 0x9c75d801b011a)) (q (w 0x7ec1c180230037 0x2ea4041401b8036 0x34410878d06ba 0x3c28887a912ea) (w 0x2074412838d018a 0x39a006c01b005e 0x1aa41ae87e31752 0x2ea006c00d0047))) (q (q (w 0x14444ae8573092e 0xe3401c87a90d52 0x3440b8043018a 0x6c017881d104a) (w 0x390c19a8b78804f 0x18a01cc4970de6 0x25d42e280390276 0x1b240068027102e)) (q (w 0x6c017881d104a 0x6c04a801b1cd6 0x63445a8854801b 0x3a00dc6ff030a) (w 0x31ac41680071b4e 0x314006802f0c4a 0x6e017801b075e 0x5f2013c047186d)))))) (q (q (q (q (q (w 0x3200dc02f0036 0x1444007403999ca 0xe441880070f6a 0x314006862518d6) (w 0x355c37f400f875e 0xe74350869304da 0x13aa007c00f0ae6 0x14cc28084a3023a)) (q (w 0x331c36640398d5e 0x62c32e8297189e 0x14ec07b863d059a 0x15dc023c36910f6) (w 0x3e00786930d52 0x11e3548693008d 0x1ccc53785e10d81 0x3c2031c7070e06))) (q (q (w 0x3c00d808d18d6 0x177c0f38078801f 0x1c0c366806314de 0x27ac32a80348037) (w 0x1c68280b70a22 0xebc75d88370192 0x3c00686250006 0x1442d4035818a)) (q (w 0x2a14055803c80c7 0x2dc00d80a9007e 0xa3432b82970bf2 0x112c5778cc706ca) (w 0x3dc6da8bbf106e 0x1894021857700ae 0x3c0018cb9001a 0x4405a8035031a)))) (q (q (q (w 0x189400780630006 0x3c075802f001a 0x97412a83f6801f 0x35d4490835d0a76) (w 0x1aa407a401b8bee 0x189406480070f52 0xebc062800f001a 0x1c00d8816800f)) (q (w 0x3431280111042 0x207426180950006 0x252003c00f005e 0x1aa43d3401b801e) (w 0x4441080358bee 0x34312801b0d92 0xbc007881d000e 0x872003c00f1cd6))) (q (q (w 0xc7c022811501da 0x36c07180c701c2 0x3600386a5000e 0x1aa44518e211b4d) (w 0xe340278032801f 0x18417281e30336 0x9341c3811b0696 0x31408a838b01da)) (q (w 0x38c06380e1063e 0x5a008c00701b6 0x38c0228069012e 0x76a00dc00701b6) (w 0xbe13f80550336 0x394000801b0631 0x1c070831f0d4a 0xba019c0110037))))) (q (q (q (q (w 0xcc736402f81b6 0x314070838d005e 0xcc1598011000e 0xc7c50b80ea8023) (w 0x36006800701c2 0xdbc451401b8036 0xbe046882b10a2 0x1600886250009)) (q (w 0x1c070831f005d 0x16002801b001a 0x2cbc5d4873b0711 0x14006cdc51272) (w 0x6e4d8805a8023 0x20b2017c031000d 0x44017803397b2 0x14012882c807b))) (q (q (w 0xc7c00740258022 0xec053806900ca 0xf43128013004a 0x1c00280450086) (w 0x2c4029807a801f 0x2dec28b83c30306 0x171426f849700e6 0x87c00386a5000a)) (q (w 0x4e00385c50122 0x259405980150f1d 0x1c00980ed0136 0x137c2e280050022) (w 0xcdc2184013892e 0x2b7c28889830982 0x4c3d580d51b16 0x442bb802f106a)))) (q (q (q (w 0xd44184013800a 0x44002800700fa 0x29c076801a800b 0x1894002803b014a) (w 0x11407886a50026 0x23400780070022 0x3e57780b6800b 0x3b4086801700d2)) (q (w 0xec02480cb014a 0x11406180bd0d4a 0x2340028011000e 0x140928852800b) (w 0x762003c0330382 0x46064827301be 0x2ac00b80d90081 0x36406580168027))) (q (q (w 0x5607280c901be 0xda00dc09701f1 0x2b4414a865b1352 0x8c443d85330a76) (w 0x1bfc1b480f71ab6 0x1442980258d0e 0x140c018402f97b2 0x54020801b0f62)) (q (w 0x207435280e50002 0x3245ec8853005e 0xbe0028687000e 0x3ea019c00500b9) (w 0xa546a940378d0e 0x31c42fe85330cb6 0x2b44663833b112e 0x3dc1b4826d10f6)))))))) (q (q (q (q (q (q (w 0xcc42980370d0e 0x8ca01bc005005e 0x1764148803d9b12 0x1a1c42986a90062) (w 0xcc01b881d000a 0x2b3a017c007005e 0xbc003884706de 0x32546ad4007811a)) (q (w 0x3dc1b4827f01d2 0x3aec41786f30012 0x212443084df092e 0x72004c005000e) (w 0x2c1dd84271192 0x125c27b8021044a 0x2442e869309be 0x144308849000e))) (q (q (w 0x146c6be80ac8013 0xd744908879049a 0x39400384df0d0e 0x14424881f00be) (w 0x1400488610046 0x2c014882e8017 0x140038009103e 0x22005c9d50013)) (q (w 0xa440f40099436 0x1c005882f0012 0x7cc46b4009800a 0x115c29980ef0017) (w 0x24844658a3b16ae 0x1a1c07e8ba506ba 0x3fa00ec0090d52 0x102010c49701d2)))) (q (q (q (w 0x5c03680d90096 0x7a011c01b015a 0x8e00d80230216 0x28c4fd86790141) (w 0x137c2df80af07be 0x2c4de402f892e 0x8c432d82950bca 0x1bfc084853b0a66)) (q (w 0x1a1c004826d10f6 0x1b24011400b8d52 0x1c26f80e501b6 0xe45a881a28047) (w 0x8c3d580338a22 0x1c068856f0bca 0x7440b80091352 0x180411940238016))) (q (q (w 0x26a427f81a3019e 0xde343856f0bca 0x2ae4269818f146d 0x197c300851b093e) (w 0x1d418288cb1476 0xeb401b86c50102 0x57c2f289a90d52 0x205c35286870ade)) (q (w 0x1794019800709be 0x1c01788310ade 0x7401188171352 0x4ca011c0090016) (w 0x3cc0108aef0bea 0x86011800b000e 0x4ec05482930115 0xbe13f80c90de6))))) (q (q (q (q (w 0x390c2b58a25071d 0x4ca019c4df0276 0x2bbc4a18bbb16b6 0xcc3d4851119da) (w 0x1c37984970052 0x8600580230042 0xa4010801d1055 0x1c010800b1036)) (q (w 0x2c00e81fa8017 0x21c6a88d648017 0x7c00b401d96d2 0x356443e802c802f) (w 0x179400586910a72 0x1aa42b781f30262 0xaa200fc00b0012 0x22f41bc887d061a))) (q (q (w 0x8600586910a72 0x34fc01086590bc9 0x26004800b003e 0x17fc191832d0269) (w 0x251c04f81051b12 0x1aa40048625103e 0x2e3438c6b000a 0x35f400981350f65)) (q (w 0x17fc18f8323065a 0x285c66e851b0a76 0x243128a3b1196 0x141ae80e501b6) (w 0x2b9c005800709be 0x494424400b8012 0x126a005c0050016 0x1643338d0d1c72)))) (q (q (q (w 0xf7c4fd824300ca 0x189400384df09ee 0x7e35280450012 0x242fb826d103d) (w 0x17dc0dd80050d0e 0x9440b40218012 0x8e002800b105e 0x34c05781450039)) (q (w 0x207c00384df0796 0x14010885d000a 0x150c0668872805b 0x2bc03b801d136a) (w 0x1a841e583df01a6 0x137c00486250d92 0x94410401d800e 0x41418f80c9003a))) (q (q (w 0x84011802d0bb2 0x11c40f401d8012 0xf2010c005003a 0x1a1c14886a90bb2) (w 0x7600e80210012 0x2bbc4a1834f0265 0x1ecc288803916a2 0x400a804100de)) (q (w 0x2401d86a501ca 0x15400f4021800a 0x8401a885d0446 0x24005882f0076) (w 0x86002801d008a 0x243128051000d 0x6c00f87b48047 0x36c01180150082)))))) (q (q (q (q (q (w 0x41418f82c301ca 0x4bc11980090bb2 0x250c04f85fd0bee 0x2400580210bb2) (w 0x3c40034009803a 0x24a003c0090016 0x1fc04280110056 0x23400340098d4a)) (q (w 0x1c75d8094800f 0x36c4ee80168017 0x4600380e50036 0x104397831f0409) (w 0x4400c80d90e06 0x2dc00d8b051752 0x3941b38c3d1b9e 0x218c2b7808d10a2))) (q (q (w 0x36c1c186890006 0x4600280070016 0x10200bc0070169 0xe1c06c80c7063e) (w 0x36c42889dd022a 0xd2c046800701da 0x1140d0877b1a46 0x2c008801701b6)) (q (w 0x209a005c003000e 0x222008c0070aba 0x218c00885d902ca 0x1c00588370192) (w 0xbc5794011800a 0x5e003800b106e 0x101c035846901b9 0xc4c5c183bb02aa)))) (q (q (q (w 0x4c06983e1016a 0x21bc2ec80c900ee 0x20dc05484df10c6 0x4e00380050016) (w 0x2e0c05f88b710d1 0x10427c815500ce 0x4c256809700e2 0x21bc2ec80c90152)) (q (w 0x137c005883710c6 0x260a009c005000e 0x1c3dd8d050a22 0x21bc2ec80130033) (w 0x4442d80eb002e 0x140038863104e 0x2d420f80268023 0x1eec5718337064e))) (q (q (w 0x3a1c4c081850342 0x2400d8abb0bb2 0x40208507018e 0x30c35280e5002a) (w 0x3244318625011a 0x1c00588370022 0x2c41b8031000a 0x2e2009c0070022)) (q (w 0xcdc05a8b6f0bf6 0x2474381850342 0x5402080c70c4a 0x144406486a50002) (w 0x6c3dd8029000e 0x39400a80010082 0x4c42d80eb0d4a 0x20dc43180c90022))))) (q (q (q (w 0xc00280070016 0x1402e80c08003 0x36c2004c0070002 0x17646cf86350132) (w 0x3600680008017 0x460018007106e 0x4e003800501ad 0x125c01980f7001d)) (q (w 0x23406180090de6 0x272007c011000e 0x331c0058259165e 0x1a342c480f712ca) (w 0x23402e80130bb2 0x34000800f03f6 0x367c3ac400d800a 0x3e0008263165e))) (q (q (w 0xdcc4ee84db0099 0x9341d38b27011e 0x3c3cf800b0932 0x642c4813b0152) (w 0x26a401d80310bb2 0x1c046882700ba 0x1400680010022 0x4c04680c30012)) (w 0x3000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h36 h42 h44 h52 h53 h60 h62 h64 h76 h100 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755655 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4033,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1861 100),Z2823⟩,⟨Z287,Z1227,(R Z2034 u36 36),(R u121 Z2981 121)⟩,⟨(R u15 Z525 15),Z1447,(R u42 Z2336 42),Z3319⟩,⟨Z932,(R Z1605 u79 79),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4058,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),(R u101 Z1898 101),Z2856⟩,⟨(R (R Z377 u16 16) u136 136),(R u121 Z1277 121),(R u57 (R u42 Z2067 42) 57),(R u121 Z3039 121)⟩,⟨Z654,Z1501,(R u15 Z2386 15),Z3496⟩,⟨Z971,Z1650,(R (R Z2616 u52 52) u179 179),Z3941⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4094,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),(R u101 Z1939 101),Z2906⟩,⟨(R u65 Z447 65),Z1340,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z825 u76 76) u79 79),Z1537,Z2411,Z3603⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R Z1735 u33 33) u36 36),Z2680,Z3983⟩⟩,⟨⟨⟨Z141,Z4144,Z141,Z141⟩,Z1200,(R u101 Z1987 101),(R u121 Z2930 121)⟩,⟨(R u42 Z479 42),Z1385,(R (R (R Z2272 u76 76) u106 106) u124 124),Z3258⟩,⟨Z901,Z1566,Z2482,Z3690⟩,⟨Z1040,(R u100 Z1800 100),(R u62 Z2768 62),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1080 21),(R u100 Z1867 100),(R Z2830 u53 53)⟩,⟨(R Z298 u69 69),Z1231,Z2045,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z532,(R u21 Z1456 21),(R u42 Z2342 42),Z3327⟩,⟨Z943,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2583,Z3900⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4066,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R u37 Z1906 37),Z2863⟩,⟨Z402,Z1305,(R u57 Z2080 57),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z718,Z1511,Z2390,Z3505⟩,⟨Z982,Z1654,Z2639,Z3945⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4125,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),Z1958,Z2910⟩,⟨(R u12 Z460 12),(R (R Z1362 u28 28) u155 155),(R (R Z2193 u44 44) u171 171),Z3211⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1551 u126 126),Z2420,Z3635⟩,⟨Z1020,Z1757,(R u100 Z2689 100),Z3987⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4153,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1205,(R u101 Z1999 101),(R u121 Z2934 121)⟩,⟨(R (R Z508 u76 76) u106 106),Z1390,(R u37 Z2290 37),Z3262⟩,⟨Z908,(R u15 Z1572 15),Z2486,Z3757⟩,⟨(R u21 Z1049 21),Z1817,(R Z2776 u53 53),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4045,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2839⟩,⟨(R (R Z347 u69 69) u79 79),(R u57 Z1242 57),(R u100 Z2050 100),(R u57 Z3011 57)⟩,⟨(R (R Z560 u76 76) u79 79),(R u85 Z1478 85),(R u62 (R u42 Z2348 42) 62),Z3357⟩,⟨Z953,Z1637,Z2590,Z3905⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4072,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1142 21),(R u37 Z1911 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z406,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2112 u106 106),(R u57 Z3118 57)⟩,⟨(R u15 Z742 15),Z1517,(R u15 Z2395 15),Z3522⟩,⟨Z989,Z1658,Z2643,Z3952⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4132,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1189,(R u37 Z1969 37),(R u57 Z2922 57)⟩,⟨(R u12 Z470 12),(R (R Z1366 u28 28) u155 155),Z2214,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1557,Z2435,Z3645⟩,⟨Z1028,Z1784,(R u101 (R u85 Z2742 85) 101),Z3997⟩⟩,⟨⟨(R u100 Z177 100),Z1217,Z2019,(R u121 Z2938 121)⟩,⟨(R u12 Z515 12),Z1421,(R u101 Z2311 101),Z3300⟩,⟨Z923,Z1583,(R (R Z2511 u33 33) u53 53),Z3810⟩,⟨(R u85 Z1061 85),(R u100 Z1848 100),(R Z2803 u126 126),Z4019⟩⟩⟩,⟨⟨⟨⟨Z35,Z4052,Z35,Z35⟩,(R u85 Z1107 85),(R u101 Z1892 101),Z2850⟩,⟨Z369,(R u121 Z1265 121),(R u100 Z2055 100),(R u57 Z3015 57)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u85 Z1490 85),(R (R Z2380 u106 106) u126 126),Z3488⟩,⟨Z959,Z1641,Z2594,Z3911⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),(R u101 Z1933 101),Z2888⟩,⟨(R Z429 u137 137),Z1336,(R u42 Z2135 42),(R Z3155 u126 126)⟩,⟨Z818,Z1521,(R u15 Z2401 15),Z3550⟩,⟨Z1001,(R u101 (R u65 Z1704 65) 101),Z2674,Z3957⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4137,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1195,(R u37 Z1974 37),(R u57 Z2926 57)⟩,⟨(R u42 (R u12 Z474 12) 42),Z1373,Z2220,(R (R Z3236 u64 64) u191 191)⟩,⟨Z896,(R u15 Z1561 15),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3665⟩,⟨Z1036,(R u100 Z1796 100),(R u62 Z2764 62),Z4001⟩⟩,⟨⟨(R u100 Z186 100),Z1222,Z2026,(R u121 Z2942 121)⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R Z1443 u76 76) u124 124),Z2329,(R (R Z3313 u124 124) u126 126)⟩,⟨Z927,Z1592,Z2551,Z3823⟩,⟨(R u85 Z1066 85),(R u100 Z1853 100),Z2812,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4034,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1076,(R u100 Z1864 100),Z2824⟩,⟨Z288,Z1228,(R u100 Z2042 100),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨Z528,(R u21 Z1449 21),(R u62 Z2339 62),Z3321⟩,⟨Z934,Z1606,(R (R Z2566 u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4060,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,(R u101 Z1901 101),Z2858⟩,⟨(R (R Z378 u16 16) u136 136),(R u121 Z1280 121),(R u57 (R u42 Z2070 42) 57),(R u121 Z3040 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R u62 Z1504 62),Z2387,Z3498⟩,⟨Z972,Z1651,(R (R Z2618 u52 52) u179 179),Z3942⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4096,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1167 85),(R u101 Z1940 101),Z2907⟩,⟨(R u65 Z450 65),Z1341,Z2170,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z830,Z1538,Z2413,Z3610⟩,⟨Z1016,(R u100 Z1750 100),(R u100 Z2683 100),Z3984⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4147,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1201,(R u101 Z1996 101),(R u121 Z2931 121)⟩,⟨Z491,Z1387,Z2276,Z3259⟩,⟨Z903,(R u15 Z1569 15),Z2483,Z3691⟩,⟨Z1041,(R u100 Z1801 100),(R u62 Z2770 62),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4041,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1081 21),(R u100 Z1868 100),(R Z2832 u53 53)⟩,⟨(R u15 Z305 15),Z1232,Z2046,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z554,(R u21 Z1461 21),(R u62 Z2343 62),Z3328⟩,⟨Z944,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2586,Z3901⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4069,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R u37 Z1907 37),Z2869⟩,⟨Z403,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2102 121),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z719,(R u62 Z1513 62),(R u15 Z2391 15),Z3517⟩,⟨Z983,Z1655,Z2640,Z3946⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),(R u37 Z1959 37),Z2911⟩,⟨(R u12 Z462 12),(R (R Z1363 u28 28) u155 155),(R (R Z2194 u44 44) u171 171),Z3225⟩,⟨(R u21 (R u1 Z849 1) 21),Z1553,Z2425,Z3639⟩,⟨Z1021,(R Z1763 u106 106),(R u100 Z2692 100),Z3988⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4155,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1213,(R u101 Z2000 101),(R u121 Z2935 121)⟩,⟨(R (R Z511 u76 76) u106 106),Z1391,(R Z2299 u173 173),Z3263⟩,⟨Z920,(R u15 Z1573 15),Z2487,Z3769⟩,⟨(R u21 Z1050 21),(R u100 Z1845 100),Z2791,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4046,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1104 85),(R u101 Z1889 101),Z2840⟩,⟨(R (R Z350 u69 69) u79 79),(R u57 Z1245 57),Z2051,(R u57 Z3012 57)⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R u85 Z1482 85),(R u62 Z2349 62),Z3359⟩,⟨Z954,Z1638,Z2591,Z3908⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4074,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1143 21),(R u37 Z1913 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z408 1),Z1325,(R u42 Z2122 42),(R u121 Z3143 121)⟩,⟨(R u15 Z743 15),(R u62 Z1518 62),(R u15 Z2398 15),Z3524⟩,⟨Z990,(R u101 (R u65 Z1692 65) 101),Z2644,Z3953⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4133,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1190,(R u37 Z1970 37),(R u57 Z2923 57)⟩,⟨(R u12 Z471 12),(R Z1367 u155 155),Z2217,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1558,Z2437,Z3651⟩,⟨Z1029,Z1785,(R u101 (R u85 Z2745 85) 101),Z3998⟩⟩,⟨⟨Z179,Z1219,Z2020,(R u121 Z2939 121)⟩,⟨(R u12 Z516 12),Z1422,(R u101 Z2316 101),Z3310⟩,⟨Z924,Z1584,(R u121 Z2516 121),Z3816⟩,⟨(R u85 Z1062 85),(R u100 Z1849 100),(R Z2804 u126 126),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4055,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),(R u101 Z1894 101),Z2852⟩,⟨Z372,(R u121 Z1268 121),(R u100 Z2056 100),(R u121 Z3036 121)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u85 Z1493 85),Z2382,Z3491⟩,⟨Z967,Z1646,Z2606,Z3913⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4086,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R u101 Z1934 101),Z2903⟩,⟨(R u65 Z434 65),Z1337,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u62 Z3166 62)⟩,⟨Z819,Z1527,(R u15 Z2402 15),Z3598⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1712,(R u100 Z2676 100),Z3960⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1196,(R Z1983 u167 167),(R u57 Z2927 57)⟩,⟨(R u42 (R u12 Z475 12) 42),Z1375,Z2221,Z3252⟩,⟨Z897,Z1562,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3668⟩,⟨Z1037,(R u100 Z1797 100),Z2765,Z4002⟩⟩,⟨⟨(R Z188 u76 76),Z1223,Z2027,(R u121 Z2943 121)⟩,⟨(R u12 Z520 12),(R (R Z1444 u76 76) u124 124),(R u42 Z2330 42),(R (R Z3316 u124 124) u126 126)⟩,⟨Z929,Z1597,Z2560,Z3825⟩,⟨(R u85 Z1068 85),(R u100 Z1854 100),Z2813,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4035,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),(R u100 Z1865 100),Z2825⟩,⟨Z290,Z1229,(R u100 Z2043 100),Z2999⟩,⟨(R u15 Z530 15),(R u21 Z1452 21),(R u42 Z2340 42),Z3322⟩,⟨Z936,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3898⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4061,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,(R u101 (R Z1904 u69 69) 101),Z2859⟩,⟨Z400,Z1288,(R u57 (R u42 Z2074 42) 57),(R u121 Z3041 121)⟩,⟨Z671,(R u62 Z1507 62),Z2388,Z3500⟩,⟨Z979,Z1652,(R (R Z2619 u52 52) u179 179),Z3943⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4102,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),(R u101 Z1941 101),Z2908⟩,⟨Z455,Z1352,(R (R Z2191 u44 44) u171 171),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1540,Z2414,Z3613⟩,⟨Z1017,(R u100 Z1751 100),(R u100 Z2685 100),Z3985⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4149,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1202,(R u101 Z1997 101),(R u121 Z2932 121)⟩,⟨Z502,Z1388,(R u37 Z2278 37),Z3260⟩,⟨Z904,(R u15 Z1570 15),Z2484,Z3694⟩,⟨(R u21 Z1044 21),Z1808,(R u62 Z2771 62),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),(R u100 Z1869 100),Z2837⟩,⟨(R Z323 u5 5),Z1235,(R u100 Z2048 100),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z558,(R u21 Z1462 21),(R u62 Z2345 62),Z3351⟩,⟨Z945,Z1634,Z2588,Z3902⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4070,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),(R u37 Z1908 37),Z2875⟩,⟨Z404,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2106 121),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z720,(R u62 Z1515 62),(R u15 Z2392 15),Z3519⟩,⟨Z985,Z1656,Z2641,Z3948⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4128,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1182,(R u37 Z1960 37),(R u57 Z2919 57)⟩,⟨(R u42 (R u12 Z463 12) 42),(R (R Z1364 u28 28) u155 155),(R (R Z2195 u44 44) u171 171),Z3228⟩,⟨(R u85 (R u65 Z862 65) 85),Z1554,(R Z2430 u79 79),Z3641⟩,⟨Z1022,Z1765,(R Z2695 u124 124),Z3990⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4161,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1215,Z2009,(R u121 Z2936 121)⟩,⟨Z512,Z1392,(R u101 Z2304 101),Z3298⟩,⟨Z921,Z1575,Z2488,Z3773⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u100 Z1846 100),Z2792,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4049,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1105 85),(R u101 Z1890 101),Z2841⟩,⟨(R (R Z352 u69 69) u79 79),(R u57 Z1248 57),Z2052,(R u57 Z3013 57)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u85 Z1487 85),Z2359,Z3378⟩,⟨Z956,Z1639,Z2592,Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4075,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1144 21),(R u37 Z1915 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z420 1),Z1328,(R u42 Z2124 42),(R u121 Z3144 121)⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R u62 Z1519 62),Z2399,Z3525⟩,⟨Z992,(R u101 (R u65 Z1698 65) 101),Z2645,Z3954⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4134,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1191,(R u37 Z1971 37),(R u57 Z2924 57)⟩,⟨(R u42 (R u12 Z472 12) 42),Z1370,Z2218,(R (R Z3234 u64 64) u191 191)⟩,⟨Z883,(R u15 Z1559 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3661⟩,⟨Z1032,(R (R Z1787 u33 33) u36 36),(R u101 (R u85 Z2746 85) 101),Z3999⟩⟩,⟨⟨(R u100 Z180 100),Z1220,Z2021,(R u121 Z2940 121)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1425,(R u101 Z2317 101),(R (R Z3311 u124 124) u126 126)⟩,⟨Z925,Z1586,Z2537,Z3820⟩,⟨(R u85 Z1064 85),(R u100 Z1850 100),Z2806,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4056,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1109 85),(R u101 Z1895 101),Z2853⟩,⟨(R (R Z374 u16 16) u136 136),(R u121 Z1271 121),Z2057,(R u121 Z3037 121)⟩,⟨(R u15 Z622 15),Z1496,Z2383,Z3493⟩,⟨Z969,Z1647,Z2613,Z3914⟩⟩,⟨⟨⟨Z87,Z4088,Z87,Z87⟩,(R u85 Z1158 85),(R u101 Z1936 101),Z2904⟩,⟨(R u65 Z441 65),Z1338,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u62 Z3168 62)⟩,⟨Z823,Z1529,Z2403,Z3601⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u42 Z1729 42),Z2677,Z3981⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4141,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1197,(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨(R u42 Z477 42),Z1377,Z2222,Z3256⟩,⟨Z898,(R u15 Z1563 15),Z2465,Z3670⟩,⟨Z1038,(R u100 Z1798 100),Z2766,Z4003⟩⟩,⟨⟨(R Z272 u5 5),Z1225,Z2031,(R u121 Z2944 121)⟩,⟨(R u12 Z521 12),(R (R Z1445 u76 76) u124 124),(R u62 Z2332 62),Z3317⟩,⟨Z930,(R Z1600 u79 79),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3854⟩,⟨(R u85 Z1069 85),(R u100 Z1858 100),Z2814,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4037,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1078 21),(R u100 Z1866 100),(R Z2829 u53 53)⟩,⟨Z291,Z1230,(R u100 Z2044 100),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u15 Z531 15),(R u21 Z1455 21),(R u62 (R u42 Z2341 42) 62),Z3325⟩,⟨Z941,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2574,Z3899⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4064,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1130 21),Z1905,Z2862⟩,⟨Z401,Z1293,(R u57 Z2076 57),Z3105⟩,⟨Z698,(R u62 Z1510 62),(R u15 Z2389 15),Z3501⟩,⟨Z980,Z1653,Z2627,Z3944⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4124,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1169 85),Z1957,Z2909⟩,⟨Z459,Z1358,(R (R Z2192 u44 44) u171 171),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1543,Z2416,Z3632⟩,⟨Z1019,(R u100 Z1754 100),Z2686,Z3986⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4150,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1204,(R u101 Z1998 101),(R u121 Z2933 121)⟩,⟨(R (R Z507 u76 76) u106 106),Z1389,(R u37 Z2287 37),Z3261⟩,⟨Z906,Z1571,Z2485,Z3756⟩,⟨(R u21 Z1046 21),Z1811,(R u62 Z2773 62),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1085 21),(R u100 Z1870 100),Z2838⟩,⟨Z336,(R u57 Z1239 57),(R u100 Z2049 100),(R u57 Z3010 57)⟩,⟨(R (R Z559 u76 76) u79 79),(R u85 Z1475 85),(R u62 (R u42 Z2346 42) 62),Z3352⟩,⟨Z946,Z1636,Z2589,Z3903⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4071,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1141 21),(R u37 Z1910 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z405,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨Z723,(R u62 Z1516 62),Z2394,Z3521⟩,⟨Z988,Z1657,Z2642,Z3951⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4129,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1187,(R u37 Z1961 37),(R u57 Z2921 57)⟩,⟨(R u42 Z469 42),(R (R Z1365 u28 28) u155 155),Z2203,Z3231⟩,⟨(R u85 (R u65 Z868 65) 85),(R u15 Z1556 15),(R Z2434 u79 79),Z3644⟩,⟨Z1026,Z1782,(R u101 (R u85 Z2736 85) 101),Z3992⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4164,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1216,Z2011,(R u121 Z2937 121)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1393,(R u101 Z2310 101),Z3299⟩,⟨Z922,Z1580,(R u57 Z2490 57),Z3774⟩,⟨(R u85 Z1060 85),(R u100 Z1847 100),Z2795,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4050,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1106 85),(R u101 Z1891 101),Z2849⟩,⟨Z353,(R u57 Z1251 57),(R u100 Z2054 100),(R u57 Z3014 57)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u85 Z1488 85),Z2370,Z3385⟩,⟨Z957,Z1640,Z2593,Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4078,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1154 u151 151),(R u101 Z1932 101),Z2886⟩,⟨(R u1 Z421 1),Z1335,(R u42 Z2126 42),(R u121 Z3150 121)⟩,⟨Z817,(R u62 Z1520 62),(R u15 Z2400 15),Z3545⟩,⟨Z995,(R u101 (R u65 Z1703 65) 101),Z2646,Z3956⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4136,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1193,(R u37 Z1972 37),(R u57 Z2925 57)⟩,⟨(R u12 Z473 12),Z1372,Z2219,(R (R Z3235 u64 64) u191 191)⟩,⟨Z894,Z1560,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3663⟩,⟨Z1033,(R (R Z1788 u33 33) u36 36),Z2753,Z4000⟩⟩,⟨⟨(R u100 Z183 100),Z1221,Z2025,(R u121 Z2941 121)⟩,⟨(R u15 (R u12 Z518 12) 15),Z1431,(R u101 Z2320 101),(R (R Z3312 u124 124) u126 126)⟩,⟨Z926,Z1588,Z2541,Z3821⟩,⟨(R u85 Z1065 85),(R u100 Z1852 100),Z2811,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4057,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1111 85),(R u101 Z1896 101),Z2855⟩,⟨(R (R Z375 u16 16) u136 136),(R u121 Z1274 121),Z2064,(R u121 Z3038 121)⟩,⟨Z650,Z1500,Z2385,Z3495⟩,⟨Z970,Z1649,(R (R Z2615 u52 52) u179 179),Z3917⟩⟩,⟨⟨⟨Z88,Z4090,Z88,Z88⟩,(R u85 Z1159 85),(R u101 Z1937 101),Z2905⟩,⟨(R u65 Z443 65),Z1339,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u62 Z3178 62)⟩,⟨(R (R Z824 u76 76) u79 79),Z1532,Z2409,Z3602⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u42 Z1732 42),(R u100 Z2679 100),Z3982⟩⟩,⟨⟨⟨Z139,Z4143,Z139,Z139⟩,Z1199,(R u101 Z1986 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u42 Z478 42),Z1384,(R u100 Z2254 100),Z3257⟩,⟨Z899,(R u15 Z1565 15),Z2468,Z3689⟩,⟨Z1039,(R u100 Z1799 100),(R u62 Z2767 62),Z4004⟩⟩,⟨⟨Z284,Z1226,(R Z2033 u36 36),(R u121 Z2945 121)⟩,⟨(R u12 Z522 12),(R (R Z1446 u76 76) u124 124),(R u62 (R u42 Z2335 42) 62),Z3318⟩,⟨Z931,(R Z1603 u79 79),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3866⟩,⟨(R u85 Z1073 85),(R u100 Z1859 100),Z2815,Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
