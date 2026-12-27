import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067638165556) (lf 57349) (lf 57349)) (lf 15906218125) (lf 7449862223) (lf 69826438291503)) (node (lf 1207006484530044932) (lf 522450545680990244) (lf 52232641372183) (lf 16577781975)) (node (lf 14429905047) (lf 864796144299327662) (lf 8523604055) (lf 3227907)) (node (lf 56628540153895) (lf 127008023060679) (lf 495453140528414790) (lf 3293515))) (node (node (node (lf 10000343173) (lf 126456051843126) (lf 10000343173) (lf 10000343173)) (lf 12819226767) (lf 5436465225) (lf 59380607877168)) (node (lf 44532435656713) (lf 30239925518358) (lf 8255152219) (lf 2072701)) (node (lf 14631256219) (lf 141300197728433) (lf 53332555735073) (lf 3277077)) (node (lf 819750800968704134) (lf 468418346611163204) (lf 7047274597) (lf 3195245))) (node (node (node (lf 4764917767) (lf 138551887888456) (lf 4764917767) (lf 4764917767)) (lf 35737416572945) (lf 123709085524113) (lf 2007219)) (node (lf 10403094675) (lf 16845873339) (lf 53332555767885) (lf 9445872513900345131228)) (node (lf 15101075617) (lf 46734412128261) (lf 1153045214564843680) (lf 3309863)) (node (lf 128104447385737) (lf 745551) (lf 860201) (lf 105562780467216))) (node (node (node (lf 40134926016521) (lf 139653010145376) (lf 40134926016521) (lf 40134926016521)) (lf 3557187603) (lf 51132995625029) (lf 958517)) (node (lf 14295408773) (lf 139101174472891) (lf 1135028616763703500) (lf 9445881521099734106302)) (node (lf 125905692598437) (lf 1026937276964839556) (lf 4280131069392286416932) (lf 3326269)) (node (lf 3288703013) (lf 14832771277) (lf 8389500973) (lf 1835104)))) (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (lf 3288719375) (lf 14966989007) (lf 131407143362735)) (node (lf 112161729937549) (lf 103915996881045) (lf 51682885550102) (lf 8523849851)) (node (lf 10805764245) (lf 35738221944865) (lf 123710025162959) (lf 3326211)) (node (lf 10846928735012546469894) (lf 118211393151111) (lf 131407277777095) (lf 3342673))) (node (node (node (lf 11074117765) (lf 116561118134336) (lf 11074117765) (lf 11074117765)) (lf 1450033) (lf 6510223437) (lf 958515)) (node (lf 114910844690577) (lf 1107989974220161190) (lf 8255135771) (lf 68727329366109)) (node (lf 6375612439) (lf 1153027620231151792) (lf 53332488618016) (lf 3326235)) (node (lf 26940786663461) (lf 468418346611146760) (lf 7047274569) (lf 3309935))) (node (node (node (lf 11208302727) (lf 125358553464916) (lf 11208302727) (lf 11208302727)) (lf 106114751783081) (lf 5839167571) (lf 2023603)) (node (lf 12013723795) (lf 1548349) (lf 12839366271999406669900) (lf 9335178535360133824700)) (node (lf 29140078370853) (lf 11953940565911115702276) (lf 194620404039779) (lf 3244331)) (node (lf 1044928033423917192) (lf 1794255) (lf 128108608659625) (lf 123154966773776))) (node (node (node (lf 11342520455) (lf 138553901154406) (lf 11342520455) (lf 11342520455)) (lf 11289668611578937106450) (lf 522468140014780436) (lf 7852564565)) (node (lf 1237015) (lf 139101174472877) (lf 6510338139) (lf 9408965512754617893054)) (node (lf 99517413499013) (lf 43435608825863) (lf 130307497435301) (lf 3260741)) (node (lf 7315234853) (lf 15906480325) (lf 13429788191944442740780) (lf 2080894)))) (node (node (node (node (lf 1089541) (lf 138550545711156) (lf 1089541) (lf 1089541)) (lf 495422350444249102) (lf 16040714439) (lf 139654017433774)) (node (lf 96216999387271) (lf 1098981675319574676) (lf 1108007568553951430) (lf 8523833403)) (node (lf 87970997764232) (lf 35738154827808) (lf 140202699579599) (lf 3227913)) (node (lf 96218610196615) (lf 963883583378350214) (lf 9076870068535266394310) (lf 3342685))) (node (node (node (lf 13221798021) (lf 126456722931776) (lf 13221798021) (lf 13221798021)) (lf 35737416622097) (lf 6510223377) (lf 811091)) (node (lf 7674638256168252850312) (lf 9076653868811560468630) (lf 14967070931) (lf 563017031415988284)) (node (lf 1318945) (lf 1153027620096835744) (lf 141302345474257) (lf 3195173)) (node (lf 468400752277372964) (lf 128106595131529) (lf 57731273269289) (lf 3219847))) (node (node (node (lf 13355835527) (lf 123159664394326) (lf 13355835527) (lf 13355835527)) (lf 97318390276241) (lf 5839151123) (lf 1859795)) (node (lf 46732801122323) (lf 35738221977645) (lf 139103322218715) (lf 69827176546398)) (node (lf 55528088969221) (lf 117111478853765) (lf 59930162520133) (lf 3227955)) (node (lf 483373) (lf 6241787981) (lf 128108541542568) (lf 139647641436176))) (node (node (lf 92918464454789) (lf 12550856883) (lf 1098999269653364932) (lf 16980549845)) (node (lf 3691175943) (lf 1135011022429913260) (lf 69825498701903) (lf 141304224555201)) (node (lf 810742502202318980) (lf 56630687948871) (lf 9003056068993060733092) (lf 3211591)) (node (lf 12685025453) (lf 15906480269) (lf 138554371571884) (lf 109962437656616)))) (node (node (node (node (lf 2483200005) (lf 116560447045686) (lf 2483200005) (lf 2483200005)) (lf 16040468655) (lf 16040714383) (lf 60480388137040)) (node (lf 26939175854089) (lf 1499191) (lf 1108007568553853078) (lf 16980599003)) (node (lf 10738630792) (lf 106115691323553) (lf 1843297) (lf 3293455)) (node (lf 127004935774343) (lf 44535120453701) (lf 9076870068535266164902) (lf 3228003))) (node (node (node (lf 2617319431) (lf 117661166649416) (lf 2617319431) (lf 2617319431)) (lf 26941055115281) (lf 123709085573265) (lf 2023669)) (node (lf 1812111379) (lf 8254873627) (lf 1810525) (lf 141304224653533)) (node (lf 53330676293649) (lf 55531042054213) (lf 1153045214564942032) (lf 3326245)) (node (lf 92919941079177) (lf 1044949476249747592) (lf 7047258185) (lf 1179664))) (node (node (node (lf 7305658333200028598407) (lf 139652339056726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 864788446912544912) (lf 14698602707) (lf 2007157)) (node (lf 12147925139) (lf 11658630518499585720364) (lf 139103322218701) (lf 141304358887647)) (node (lf 10773348923201055662084) (lf 125907840311429) (lf 59930162274341) (lf 3195197)) (node (lf 1532077) (lf 5167947789) (lf 8389501029) (lf 1572928))) (node (node (lf 11342585993) (lf 33538661834773) (lf 9003002017000365523092) (lf 16443416757)) (node (lf 12282159251) (lf 140200686117047) (lf 6376087639) (lf 141304157438144)) (node (lf 30239724216359) (lf 12027736550504854511622) (lf 57731273252903) (lf 3162443)) (node (lf 11611185293) (lf 7449747535) (lf 7449927727) (lf 125355600674856))))) (node (node (node (node (node (lf 155653) (lf 105565196386356) (lf 155653) (lf 155653)) (lf 8707709976289488437388) (lf 7449731087) (lf 13503584176538181550126)) (node (lf 95117487743109) (lf 522450545680990228) (lf 51682885648454) (lf 16577781943)) (node (lf 118209782145171) (lf 1144019871287689390) (lf 8523604047) (lf 3252619)) (node (lf 56627600613383) (lf 118210990497927) (lf 495453140528414758) (lf 3342667))) (node (node (node (lf 11074084997) (lf 138550679928886) (lf 11074084997) (lf 11074084997)) (lf 16040583343) (lf 6510223439) (lf 1007733)) (node (lf 44533509529617) (lf 3691298838) (lf 6241869851) (lf 68727732019293)) (node (lf 2214813719) (lf 141300197728417) (lf 53332622934096) (lf 3293461)) (node (lf 1035923583082487942) (lf 3837283095438648967176) (lf 57731273498697) (lf 3309933))) (node (node (node (lf 4765048839) (lf 139651399532616) (lf 4765048839) (lf 4765048839)) (lf 4362477609) (lf 941365585509941392) (lf 2056439)) (node (lf 12013707411) (lf 12819325083) (lf 68725987057749) (lf 9445872513900345131196)) (node (lf 123708011454609) (lf 55531042021381) (lf 1153045214430625952) (lf 3326247)) (node (lf 792726454291169416) (lf 181425459019852) (lf 7047028777) (lf 109960827043856))) (node (node (node (lf 9740061023700435124228) (lf 126459138850916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3959873587) (lf 51132995624981) (lf 8389566565)) (node (lf 14295670933) (lf 139100906021045) (lf 1826911) (lf 9445881521099733975230)) (node (lf 99517145063557) (lf 1630279) (lf 4280131071041755185188) (lf 3350935)) (node (lf 4094042157) (lf 15906513101) (lf 7315497005) (lf 1867876)))) (node (node (node (node (lf 1204357) (lf 123157382692916) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 16040730831) (lf 140203773255855)) (node (lf 112161729912964) (lf 134702859460773) (lf 122609976631495) (lf 8389615707)) (node (lf 10805764233) (lf 4362567728) (lf 140202833862871) (lf 3350935)) (node (lf 10847144907794660253702) (lf 127007486173319) (lf 128108608413863) (lf 3178845))) (node (node (node (lf 13221601413) (lf 117660629778496) (lf 13221601413) (lf 13221601413)) (lf 35737416622121) (lf 6510223433) (lf 1007715)) (node (lf 6493974569610265067656) (lf 1107989974220161174) (lf 14967087323) (lf 68726792364093)) (node (lf 6375612431) (lf 1153027620231151776) (lf 123710025212065) (lf 3244321)) (node (lf 22542605918217) (lf 114912455614661) (lf 7047274537) (lf 3342703))) (node (node (node (lf 13355786375) (lf 126458065109076) (lf 13355786375) (lf 13355786375)) (lf 97318524493969) (lf 6107603027) (lf 2056419)) (node (lf 14161207443) (lf 35738222026805) (lf 12839492374438441861196) (lf 9445872510601273245884)) (node (lf 55528357437477) (lf 117111747322053) (lf 15504023779) (lf 3260715)) (node (lf 1044931881915957384) (lf 14631420108) (lf 128108608430249) (lf 125353990062096))) (node (node (node (lf 13490004103) (lf 139653412798566) (lf 13490004103) (lf 13490004103)) (lf 12282405043) (lf 522464291522641940) (lf 7852564533)) (node (lf 3691175955) (lf 139100905971885) (lf 53332690001999) (lf 141304359002337)) (node (lf 125906229502117) (lf 56630687899719) (lf 9003074085041039229124) (lf 3293509)) (node (lf 7315365933) (lf 13758931085) (lf 139104127590605) (lf 98967321215016)))) (node (node (node (node (lf 1409359877) (lf 139650057355316) (lf 1409359877) (lf 1409359877)) (lf 11879702695) (lf 13893165199) (lf 7449976913)) (node (lf 113809185431687) (lf 1098977826827436180) (lf 999917328870719638) (lf 8255135803)) (node (lf 10738647188) (lf 106115691421873) (lf 1008928926708973774) (lf 3326217)) (node (lf 127005338443943) (lf 1035941177416278150) (lf 9076870068535266394278) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 138551351017536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4362477615) (lf 101553310987325458780586000) (lf 811059)) (node (lf 7674638256168252833928) (lf 4094124083) (lf 16846151899) (lf 563017030879117372)) (node (lf 4362346513) (lf 1613893) (lf 123709890896033) (lf 3227941)) (node (lf 468396903785332744) (lf 1044949476249747652) (lf 860261) (lf 3277179))) (node (node (node (lf 11208417415) (lf 125358687682646) (lf 11208417415) (lf 11208417415)) (lf 106114751766673) (lf 14430150867) (lf 1859763)) (node (lf 46732801122309) (lf 68723839311925) (lf 139103053766869) (lf 8523825262)) (node (lf 55528894341157) (lf 125907571875973) (lf 59930162520101) (lf 3309875)) (node (lf 483375) (lf 7315529805) (lf 128108541313192) (lf 1376296))) (node (node (lf 11342520453) (lf 12282388627) (lf 990909030104334484) (lf 16980549813)) (node (lf 5838659591) (lf 106115691405495) (lf 6510338127) (lf 141304291885280)) (node (lf 1026915284316102788) (lf 56630687883271) (lf 9003074083391570215076) (lf 3227975)) (node (lf 11879686285) (lf 1695823) (lf 1957999) (lf 116559507521576)))) (node (node (node (node (lf 4630683653) (lf 117659958689846) (lf 4630683653) (lf 4630683653)) (lf 12819226791) (lf 8781650092566125265038) (lf 60480388137008)) (node (lf 44531361898505) (lf 30239992635415) (lf 9076798001593970114710) (lf 16980598971)) (node (lf 1270064576834265106) (lf 141300197744817) (lf 53332690051153) (lf 3326223)) (node (lf 127005875364007) (lf 40136939708425) (lf 9076870067985174806694) (lf 3309923))) (node (node (node (lf 4764803079) (lf 123158724870216) (lf 4764803079) (lf 4764803079)) (lf 3288703017) (lf 123709085556937) (lf 2056437)) (node (lf 3422724115) (lf 549472143847866394) (lf 53332555817045) (lf 141304224653501)) (node (lf 1297089473536073744) (lf 46734143692805) (lf 1013431976714698912) (lf 3162407)) (node (lf 128104447402149) (lf 1044949476249731208) (lf 7047258153) (lf 92368640737296))) (node (node (node (lf 1122313) (lf 125359358771296) (lf 1122313) (lf 1122313)) (lf 1466419) (lf 14430134419) (lf 1024117)) (node (lf 14295408787) (lf 11658900736126696767532) (lf 139103053717709) (lf 141304358756543)) (node (lf 10773348927599370608644) (lf 125908377182341) (lf 4280131071041755430980) (lf 3244349)) (node (lf 1532079) (lf 7315628109) (lf 7315693645) (lf 1638472))) (node (node (lf 13490069641) (lf 29140480991253) (lf 1098999269653250196) (lf 17114783975)) (node (lf 14429642899) (lf 140200686117039) (lf 8523604059) (lf 3162371)) (node (lf 25841275035655) (lf 118211393167559) (lf 61029808365639) (lf 3195211)) (node (lf 15906218149) (lf 6375989319) (lf 8523735119) (lf 126455112319016))))) (node (node (node (node (node (lf 155655) (lf 109963242962996) (lf 155655) (lf 155655)) (lf 1433647) (lf 4058707078566841466894) (lf 140203773452495)) (node (lf 112709673787525) (lf 522446697188851732) (lf 51682885648406) (lf 16577650871)) (node (lf 118209782145159) (lf 1144019321196298414) (lf 123710025195735) (lf 3260675)) (node (lf 56628540203047) (lf 127007083520135) (lf 468430992672604198) (lf 3178833))) (node (node (node (lf 13221568645) (lf 139650191573046) (lf 13221568645) (lf 13221568645)) (lf 16040452239) (lf 53331750395977) (lf 958563)) (node (lf 2951695233922430500872) (lf 105015642742935) (lf 6376087635) (lf 68727732019261)) (node (lf 6375612443) (lf 141300197630113) (lf 53332622934048) (lf 3326229)) (node (lf 1035927981531652230) (lf 468414498119122952) (lf 57731273498665) (lf 3342701))) (node (node (node (lf 2582715319200744800263) (lf 117661971955796) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 3288670225) (lf 1008921229322190992) (lf 2023651)) (node (lf 14161191059) (lf 16845889723) (lf 68725987057741) (lf 9445872513900345000124)) (node (lf 123158188531856) (lf 11953868503918762827780) (lf 1859683) (lf 3162411)) (node (lf 1044931881915957412) (lf 1695949) (lf 7047028777) (lf 116557896908816))) (node (node (node (lf 9740205138888510980100) (lf 138553766936676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3691405331) (lf 51132995510293) (lf 8389566549)) (node (lf 117110136283269) (lf 106115557138605) (lf 53332690034775) (lf 9445881521099197104318)) (node (lf 125906229469349) (lf 47834058006599) (lf 130307766132933) (lf 3178821)) (node (lf 7315267629) (lf 14027432077) (lf 68726792429645) (lf 1884262)))) (node (node (node (node (lf 1204359) (lf 125356405981236) (lf 1204359) (lf 1204359)) (lf 3154436111) (lf 14027448463) (lf 139654017630414)) (node (lf 3154255887) (lf 846776247694688404) (lf 118211661586583) (lf 8389615675)) (node (lf 10805747849) (lf 4362567712) (lf 140202833862863) (lf 3178761)) (node (lf 10847144912193109417990) (lf 127008023044231) (lf 127008828350631) (lf 3244381))) (node (node (node (lf 11074183301) (lf 123158187999296) (lf 11074183301) (lf 11074183301)) (lf 26941189333009) (lf 53331750363153) (lf 1007699)) (node (lf 7674566190327676371080) (lf 1107986125593821334) (lf 16846135515) (lf 563017031416119388)) (node (lf 17593931055118) (lf 9445602264933595480224) (lf 123710025113761) (lf 3326241)) (node (lf 26940786663433) (lf 128106595147973) (lf 7047274569) (lf 3252619))) (node (node (node (lf 10134610055) (lf 138552693194836) (lf 10134610055) (lf 10134610055)) (lf 106114751783057) (lf 5704933395) (lf 2056403)) (node (lf 7748434236364146507923) (lf 68723839311931) (lf 12839492372788973043788) (lf 2089087)) (node (lf 29139809902597) (lf 125907840344261) (lf 15436906723) (lf 3309867)) (node (lf 1044931881915941000) (lf 1679437) (lf 128108474212521) (lf 126453501706256))) (node (node (node (lf 110512261111943) (lf 139654889193596) (lf 110512261111943) (lf 110512261111943)) (lf 12550840499) (lf 522468140014665748) (lf 7852433461)) (node (lf 5838659603) (lf 864795044787683500) (lf 69825498701911) (lf 141304359002305)) (node (lf 125905692565637) (lf 47833655336967) (lf 9003074085041039229092) (lf 3342661)) (node (lf 3984766962290204639244) (lf 15906611405) (lf 139104127590573) (lf 100066832859176)))) (node (node (node (node (lf 2483101701) (lf 105565330604086) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 16040845519) (lf 7449976881)) (node (lf 113811198713999) (lf 9002857884217955877012) (lf 1108007568553951382) (lf 13946306041455445753914)) (node (lf 10067542152) (lf 106115691421857) (lf 1144037465621479630) (lf 3244301)) (node (lf 100616656707719) (lf 1035945575865442438) (lf 8781695141208057757862) (lf 3162467))) (node (node (node (lf 1105927) (lf 139650862661696) (lf 1105927) (lf 1105927)) (lf 3288719377) (lf 123709085573321) (lf 679987)) (node (lf 1204243) (lf 4094124059) (lf 16846119067) (lf 4612235521360850026556)) (node (lf 6509830161) (lf 46734412161093) (lf 141302345474209) (lf 3260709)) (node (lf 468400752277372936) (lf 936859236700815496) (lf 7047258185) (lf 3309947))) (node (node (node (lf 13355901063) (lf 126458199326806) (lf 13355901063) (lf 13355901063)) (lf 106114751733905) (lf 14698586323) (lf 1728691)) (node (lf 1243022085866012676) (lf 68723839311917) (lf 123709890928845) (lf 8523825246)) (node (lf 55528894275589) (lf 125908377247941) (lf 55531981545509) (lf 3326259)) (node (lf 163831125229612) (lf 6241755205) (lf 128108407095464) (lf 1474612))) (node (node (lf 13490004101) (lf 1482805) (lf 1098999269653364884) (lf 16443547861)) (node (lf 5838921751) (lf 140200686117051) (lf 8523620447) (lf 141304291885248)) (node (lf 1026919682631049348) (lf 12027664488512367419398) (lf 9003074085041038983332) (lf 3293511)) (node (lf 15906250925) (lf 5436465223) (lf 8523735143) (lf 117659019165736)))) (node (node (node (node (lf 4630814725) (lf 123157516910646) (lf 4630814725) (lf 4630814725)) (lf 11745419407) (lf 1712209) (lf 495455339618631728)) (node (lf 44533509398543) (lf 3691397158) (lf 1794139) (lf 17114816731)) (node (lf 12483518610) (lf 141300197744801) (lf 53332690051105) (lf 3178773)) (node (lf 127005338427527) (lf 44535120453641) (lf 1908841) (lf 3342691))) (node (node (node (lf 4764852231) (lf 125357748158536) (lf 4764852231) (lf 4764852231)) (lf 4362477613) (lf 114912724066449) (lf 2007267)) (node (lf 3422740499) (lf 12819341499) (lf 68725987057755) (lf 141304224522429)) (node (lf 12953329809) (lf 55530236715013) (lf 1153045214564941984) (lf 3211559)) (node (lf 128104447402121) (lf 647245) (lf 57731139051561) (lf 98965710602256))) (node (node (node (lf 40134925950983) (lf 126458870415456) (lf 40134925950983) (lf 40134925950983)) (lf 3691421747) (lf 14698569875) (lf 958565)) (node (lf 117110136283283) (lf 11658900734477227950124) (lf 1008927827197329612) (lf 140204578824383)) (node (lf 99517413531813) (lf 954875284611965060) (lf 4280131071041755430948) (lf 3277117)) (node (lf 12483674284) (lf 6241755149) (lf 7315693613) (lf 1736788))) (node (node (lf 13490266249) (lf 33538661720085) (lf 1761367) (lf 17114783959)) (node (lf 12282159239) (lf 140200551866551) (lf 69825364418639) (lf 3187075)) (node (lf 56628003282983) (lf 127007486189767) (lf 56631493189671) (lf 3244363)) (node (lf 12684992653) (lf 7449731143) (lf 8523735087) (lf 138549740404776))))) (node (node (node (node (node (lf 141838207991812) (lf 116560312827956) (lf 141838207991812) (lf 141838207991812)) (lf 3288719399) (lf 14027448519) (lf 140203773452463)) (node (lf 112711552868493) (lf 522450545680875540) (lf 47834259308566) (lf 2056315)) (node (lf 963870385950048390) (lf 1581121) (lf 140202833862875) (lf 3293443)) (node (lf 56628540137479) (lf 127008023109831) (lf 495453140528185382) (lf 3211601))) (node (node (node (lf 10000375941) (lf 109964048269376) (lf 10000375941) (lf 10000375941)) (lf 8781505959783715618958) (lf 5436448841) (lf 958547)) (node (lf 2951695242168969052172) (lf 855784546461073558) (lf 8255168603) (lf 68727731888189)) (node (lf 2214780943) (lf 869299194305052832) (lf 53332622835744) (lf 3244315)) (node (lf 1384489) (lf 468418346611163144) (lf 860263) (lf 3285391))) (node (node (node (lf 10134560903) (lf 123159530176596) (lf 10134560903) (lf 10134560903)) (lf 4362477585) (lf 1728595) (lf 2023635)) (node (lf 10403111059) (lf 9224227824150620029082) (lf 68725718556749) (lf 9445872513899808129212)) (node (lf 1351717) (lf 11953940561512800755716) (lf 6913040483) (lf 3195179)) (node (lf 8560081976655523119240) (lf 1794253) (lf 128108608659657) (lf 117657408552976))) (node (node (node (lf 9731907719) (lf 139653278580836) (lf 9731907719) (lf 9731907719)) (lf 3959840787) (lf 522468140014780484) (lf 8389566517)) (node (lf 954862087049461892) (lf 139101174472885) (lf 69825498701915) (lf 9445881518900173848766)) (node (lf 125905424130181) (lf 56630151028807) (lf 128108474179749) (lf 3227973)) (node (lf 4094009381) (lf 14832738501) (lf 68726792429613) (lf 2064508)))) (node (node (node (node (lf 9798992004) (lf 126455917625396) (lf 9798992004) (lf 9798992004)) (lf 7449468967) (lf 14966972615) (lf 131407076245678)) (node (lf 9961593105863934074886) (lf 1098981675319574692) (lf 122609976533143) (lf 8523833435)) (node (lf 87970997764232) (lf 4362469408) (lf 140202699612375) (lf 3211529)) (node (lf 100617059377319) (lf 1035945575865450695) (lf 131407143297191) (lf 3277149))) (node (node (node (lf 13221666949) (lf 125357211287616) (lf 13221666949) (lf 13221666949)) (lf 3288719401) (lf 5436416017) (lf 1007667)) (node (lf 7674638256168252850316) (lf 1107989974220062870) (lf 14832853147) (lf 563017031416119356)) (node (lf 51679194202126) (lf 1153027620231053472) (lf 141302345490593) (lf 3178789)) (node (lf 26940786647049) (lf 114912455614601) (lf 7047274537) (lf 3187075))) (node (node (node (lf 11208351879) (lf 139652204838996) (lf 11208351879) (lf 11208351879)) (lf 106114751766697) (lf 6107619411) (lf 2056371)) (node (lf 1220629) (lf 68723570860085) (lf 123709890978005) (lf 69827243663455)) (node (lf 55528894308389) (lf 125908377215173) (lf 1876069) (lf 3326251)) (node (lf 385069) (lf 5436448837) (lf 128108541542600) (lf 138548129792016))) (node (node (lf 9731907717) (lf 12148170899) (lf 121510330671253) (lf 16980549861)) (node (lf 47832446984211) (lf 1135012671898730668) (lf 6510338135) (lf 141304358772929)) (node (lf 125906229436549) (lf 56629748359175) (lf 8707908163813707907236) (lf 3162439)) (node (lf 11879686309) (lf 14832738445) (lf 130307430383788) (lf 105564391079976)))) (node (node (node (node (lf 4630585349) (lf 109963377180726) (lf 4630585349) (lf 4630585349)) (lf 11879702671) (lf 14966972559) (lf 7315529777)) (node (lf 113261375774854) (lf 1098981675319459988) (lf 1108003719927611542) (lf 17114833147)) (node (lf 10738647176) (lf 141300197744829) (lf 1144036915530088654) (lf 3244303)) (node (lf 127005875314855) (lf 1646665) (lf 9076843046387410583718) (lf 3195235))) (node (node (node (lf 1543577607) (lf 116561655005256) (lf 1543577607) (lf 1543577607)) (lf 35737416605737) (lf 114912858284177) (lf 549502932790951986)) (node (lf 1543675923) (lf 8254890043) (lf 9224371956933029675162) (lf 563013732344234044)) (node (lf 6510092321) (lf 55530505183301) (lf 141302345375905) (lf 3309861)) (node (lf 468400752277356552) (lf 1044945627757707400) (lf 7047258153) (lf 3342715))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 797232803100295312) (lf 14295916691) (lf 9224480056518695862450)) (node (lf 1243039678052057092) (lf 68723570810925) (lf 139103322218709) (lf 8523726942)) (node (lf 10773132750418941878276) (lf 117111747289221) (lf 59930430971973) (lf 3178813)) (node (lf 1433773) (lf 7315497029) (lf 1941613) (lf 1490998))) (node (node (lf 110512261111941) (lf 33538661834789) (lf 1098995421161226388) (lf 16443547829)) (node (lf 47832446984199) (lf 106115691372719) (lf 69825364451415) (lf 141304291655872)) (node (lf 1368103) (lf 12027736546106405347334) (lf 1892455) (lf 3342663)) (node (lf 12684992677) (lf 6376005711) (lf 7449927759) (lf 123156577386536)))) (node (node (node (node (lf 9463472261) (lf 125356540198966) (lf 9463472261) (lf 9463472261)) (lf 16040452263) (lf 53331750412361) (lf 60480119504944)) (node (lf 26940249612297) (lf 3691397142) (lf 6376104027) (lf 17114816699)) (node (lf 14631002258) (lf 106115557105825) (lf 53332689952801) (lf 3227925)) (node (lf 127005875298439) (lf 44535120437257) (lf 7047274597) (lf 3178861))) (node (node (node (lf 2617434119) (lf 126457259802696) (lf 2617434119) (lf 2617434119)) (lf 3288702993) (lf 123709085556881) (lf 2007251)) (node (lf 10134659219) (lf 12685107355) (lf 68725718605909) (lf 139104127525053)) (node (lf 15100813457) (lf 55531042086981) (lf 9445746397716005126304) (lf 3227943)) (node (lf 97318121808009) (lf 745549) (lf 860233) (lf 100065222246416))) (node (node (node (lf 40134925950981) (lf 138553498501216) (lf 40134925950981) (lf 40134925950981)) (lf 3959857203) (lf 1744981) (lf 958549)) (node (lf 12147925125) (lf 106115557187765) (lf 1135030266232520908) (lf 9445881521099734106334)) (node (lf 95119098552453) (lf 1026932878649892996) (lf 4280113054993776934948) (lf 3309885)) (node (lf 1417261) (lf 14027432133) (lf 8389501005) (lf 1753174))) (node (node (lf 7379454313395251101828) (lf 270245118056103956) (lf 52232641470487) (lf 17114783927)) (node (lf 14429642887) (lf 140200551833775) (lf 6376054863) (lf 3195139)) (node (lf 30239321546759) (lf 113812943986823) (lf 61029808136231) (lf 3260747)) (node (lf 15906349229) (lf 5302181903) (lf 69826438291535) (lf 139649252048936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x120a437c36b0905 0x2082438c37109d6 0x192415748738b4e 0x190414b42a7854e) (w 0x9ac155428d851a 0x21d634486d4855f 0x119a43bc4490909 0x77243cc6ad0c5a)) (q (w 0x1b5217ac2f505f6 0x1bbc2a1487b8c5a 0x1b2c31d86c690fb 0x19f428884908d8f) (w 0x161431982a08d97 0x22061b5848890ff 0x15d2441c4f510e9 0xa722b7c56f0c7a))) (q (q (w 0x1d240ac81d502f2 0x1c0437e87030e5e 0x164a2bac0070df6 0x1b4a442c6490ca6) (w 0x193436f48878bea 0x30408e48898c8e 0x2236317829e9117 0x18d4242488f8daa)) (q (w 0x11ec31f84729123 0x1b04326847488e7 0x97414f447b8ce2 0x1b0244ac0f51127) (w 0x11a244bc6710d2e 0x19f424a48998892 0x227634486b09137 0x227e22480f5090d)))) (q (q (q (w 0x124e24986470931 0x11da24cc50906f6 0x1b02450c0e506a2 0x151c2c048a38c86) (w 0x1a5c37686c4914b 0x22a60718474914f 0x229a455c6970d89 0x14f2456c2e70ce6)) (q (w 0xbac36248af8dde 0x187a458c6eb0d2e 0xe0c02c48b38b4e 0x22de318855e916b) (w 0x165a45cc5cd0ad5 0xe0424b48bb8702 0x22fe34486d0917b 0x1b42460c25d0509))) (q (q (w 0x231624188c38c5a 0x11c2236c65f08d9 0x1a2436948c78696 0x232e34b86c29193) (w 0x124a454c6791151 0x233e28588cd8706 0x216a455c6eb1155 0x38c3ee48d18b42)) (q (w 0x192414848d38faa 0x235e12781dc91ab 0x230246cc2f5109d 0x5400988c18cc2) (w 0x2376106829c91b7 0x9fa46fc34b08e5 0x201213fc2870c52 0x157a143c83701c6))))) (q (q (q (q (w 0x19c440348e18c56 0x204c071884e91c7 0x238e33988e291cb 0x1e02473c6870da9) (w 0x7541e1874d0f26 0xffc20188c491d3 0x23ae1c1800e8807 0x19cc476c2e70d89)) (q (w 0x754385874e91df 0x23c622984748e9f 0xa9a479c67f0555 0x112423548f5832a) (w 0x57417a832891ef 0x9cc15548f985ce 0x23f6319855e91f7 0xee247fc69b03b9))) (q (q (w 0x772480c3b707be 0x9cc007490383de 0xbf617e81dc920b 0x241e40581411005) (w 0x242642381411051 0x1b12485c5470abd 0x175c363452f8a5e 0x23de32f88f6921b)) (q (w 0x1b52466c5051199 0x1954156490f8d1e 0x1a6425b49118c8e 0x245633f82ac9227) (w 0x75248bc63508d5 0x17d436b474d8e9a 0x172c0cc81ca9233 0x24760f782589237)))) (q (q (q (w 0xe1448fc9050559 0x2472490c1970d06 0xa9c0e581c905fe 0x248e32086c0923b) (w 0x151c492c5f50b01 0x93c0ae81cc924f 0x24ae43d84849253 0x77402982490395)) (q (w 0x24a4064826d020e 0x24b634282ac9253 0x24be07e80f9001d 0x176435b4931904a) (w 0x24d625686569267 0xc4249bc07b0221 0x1ec08b49398262 0x24f612383109277))) (q (q (w 0xc3a49fc34f0ae1 0x1a5c36f4941826e 0x25163d687009287 0x17c24a3c0070e92) (w 0x25262b5857103f6 0x17c40fa81fb0399 0xb8c17581dc9297 0x1c4a2877c929b)) (q (w 0x97414049458786 0x25463d6877c929f 0x120a4a9c62b0ab9 0x17ac2b5495589da) (w 0x25662f5856c92af 0x1c224adc25d0539 0x18c42ad47098e16 0x195a4aec4670e17)))))) (q (q (q (q (q (w 0x53c0d8495f84e2 0x7724b1c5b712c3 0x1124241496584e2 0x25a634486ac92cf) (w 0x157a4b5c1470509 0x209a4b6c14f0b7a 0x207a4b7c82f0672 0x10ac29449718bb2)) (q (w 0x25d634f81dc92e7 0x1aba4bbc2d30621 0x10c429349798bc2 0x25f619c846692f7) (w 0x1c063818701000d 0x2032381c6650d61 0x1c0a4bfc8050672 0xce440b470385a6))) (q (q (w 0xf5c3564981903e 0x66c4b282aa9307 0x261e135828e930b 0xe9a4c4c19303b9) (w 0x7524c5c42b0b86 0x5ac4c34947928e 0x263e3178282931b 0x1c0e332870305a6)) (q (w 0x7524c8c42b0741 0x18cc14e47498e92 0x11a431686ac9327 0x265e315855a932b) (w 0x7723bec77d0785 0x18b4358499985be 0xe824cec4671337 0x258a4cfc3390b6a)))) (q (q (q (w 0x245c14249638486 0x7dc14849a18cda 0x10ac21887c29347 0x269e2f6856c934b) (w 0x1b524d4c33308d5 0x130423349ab8c5e 0x1bf437d8006935b 0x1bf627689668df7)) (q (w 0x1b824b3c4e30a49 0x97415049af8d2e 0x26ce1ad85709363 0x1ab24dac635090d) (w 0x1ac24dbc6630bb2 0xd6c23949b98c5e 0x20540cb87ee9377 0x26fe03780ac937b))) (q (q (w 0x1ab24e0c4530929 0xb5c35749c38972 0x1f408c49c58bc2 0x272612387be938f) (w 0xbba4ccc2e51331 0xccc23949cb83ee 0x273e2298476939b 0x1b524e8c1310619)) (q (w 0x18cc2ae49d38a02 0x25a4ebc28513ab 0x18c42c0421d843a 0x26624edc48713b3) (w 0x2776197832b049a 0xcac198825305e9 0x193c0f7828e93bf 0x1b424f0c1f50d86))))) (q (q (q (q (w 0x76418149e38bea 0x181c0ee49e583ae 0x8640f8825693cf 0x12424f4c32f0656) (w 0x17d430f49eb8a12 0x1164282849093db 0x40c22d849693df 0x7bc14649f18d0a)) (q (w 0x142c37149f38662 0x11aa4fac68505f2 0x20bc4b789f78cd2 0x27ee2a3858293f3) (w 0x7641368173051d 0x15402b82ac93fb 0x28060a3828c93ff 0x1842501c4e10a71))) (q (q (w 0x18044744a058822 0x18c42c246018bfe 0x28262a58592940f 0x45a505c21b0345) (w 0x27fc5054a0d8092 0x40424b82ad0556 0x46401182929417 0x140443a4a0f81be)) (q (w 0x284e31585809423 0x136450ac43b0a85 0x84c07e81a2942f 0x1aba50cc2a90556) (w 0xd8c2cd4a1b8bb2 0x158a50fc5f3143b 0x14044364a218bb2 0x162c1564a2390ae)))) (q (q (q (w 0x840894a25892e 0x12e42394a27822e 0xa4415e89ca9453 0x10bc1d449cb8526) (w 0xcba516c0611457 0x193c1484a2f8426 0x11ac25c80cf0d8a 0x66c1544a3188ce)) (q (w 0x151c1b585849467 0x28de32d889c946b 0x1612503ca07090d 0xbcc0ee4a3986c6) (w 0x19fc17c82a89477 0x28fe199855e947b 0x290601080230519 0x2802521c5f30b21))) (q (q (w 0x1bbc4fa4a45819e 0x17142d7883e93eb 0xa9402981a0948f 0xdac2434a498436) (w 0x240e10a89029497 0x240a526c04b0b2d 0xcc4148829704da 0x293e0718476852f)) (q (w 0x174a528c5f5117d 0x140443b4a538b36 0x18f4329828e94ab 0x18f4329829294af) (w 0x296e10c832e94b3 0x297633c8453149d 0x150a52fc2190dc1 0x1c240034a6187c6))))))) (q (q (q (q (q (q (w 0x298e28584928e13 0x1882532c0610751 0x28bc1544a67885e 0x67c1564a6985ee) (w 0xc0e15e830294d7 0xbba17ec2ff05f9 0x5bc1494a6d83b6 0x87c1544a6f8cee)) (q (w 0x1a5c17f86e114e3 0x86c1564a738cfe 0x27b253ac26b055e 0x1a0c51949ed885e) (w 0x29de34182ae9467 0xc0a53cc3630905 0xee253dc2af14ea 0x268c1494a7d870a))) (q (q (w 0x29fe285889a9347 0x2a060058009020d 0x2802541c5f50c35 0x84c1534a018592) (w 0x2a1e17e82ae950b 0xa42544c5470b09 0x2a1a53dc26b14f6 0x19fc1574a878cfe)) (q (w 0x29cc4a64a8b85f2 0xd3c0b94a8d84d6 0x2a461498477151f 0x2aa549c2450f89) (w 0x11d254ac049009e 0x138c29e4a9789ae 0xba417081dc9533 0x290e1b18a429537)))) (q (q (q (w 0xbc60eb81db05e1 0x2a7654d8219135d 0x2a1617b8a85065d 0x11da54fc5f30b35) (w 0x15943604aa1804a 0x121c1b183b48acb 0xf0c4a887669547 0x17642ef8951868e)) (q (w 0x1b043258572954b 0xb9c14b832a954f 0x1b9432186e6852f 0x210419c88648dcb) (w 0x9ac13781068dcf 0xa40fc81729553 0x13e027821c9557 0x246a10ec6731161))) (q (q (w 0x19bc4ac48b180da 0x24fe33a893e9237 0x26ca4acc66f134d 0x19e452749a78cea) (w 0x28d62d18a349367 0xa8a4b6c66b12d9 0x19bc5534a4f81ea 0x278617589e0954f)) (q (w 0x100a4c2c6831309 0xc8454e440389fa 0x27b62d489ec953b 0x1a518c6731461) (w 0x1bfc00347078e0e 0x1e38280068dff 0x752382c74503a9 0x1d2c0ea47458e8e))))) (q (q (q (q (w 0x1d1e3a8826883ab 0x9a23a5c75304d1 0x1de41e142698eaa 0x1d4e3bd83c28ea3) (w 0xf0a3aac77f0785 0x1e0c1e147798f02 0x1dee3cc85488787 0x15223bfc79d0a91)) (q (w 0x1e6c2a447818f2e 0x15263ca85488f07 0x1a523cac7b30d29 0x1ed434a47978f6e) (w 0x1cee3d7873a8d2b 0x1c123b7c7af0edd 0x1ebc3a847058f5e 0x15263d785488ea3))) (q (q (w 0x1d62398c7b10e61 0x1ec43d047598f62 0x1bfe3d886fe8f33 0x1d4a3a2c7b10e89) (w 0x1ec43c047538f62 0x1c463d687108f03 0x1cca38fc7ad0e3d 0x1eb439f47338f5a)) (q (w 0x1d9e3d687668e7f 0x1d1a3b9c7ad0ee5 0x1eb43bd47478f5a 0x1cd63d387348ef7) (w 0x1a3b4c7a70ed1 0x1e9c0ea40078f4e 0x1d563d3875483ab 0x1c8a38cc7930e31)))) (q (q (q (w 0x1e4c3b547238f26 0x1dd63c987748ed7 0x1de2383c7930e0d 0x1d8c38d47798f26) (w 0x1ce63b187388e37 0x1d0a394c7630e51 0x1d8c38947438ec6 0x1c963b187248e27)) (q (w 0x1cb23b0c7630ec1 0x1d8c134472d8ec6 0x1d8e33989e084d3 0x28b23c9c985054d) (w 0xc4c54e479b8b86 0x1e763428a0a8627 0xa123d0c26b1251 0x53c4eb47a78c66))) (q (q (w 0x1adc2eb85728f5b 0x11dc25c86510f5f 0x158a3d8c67508e6 0x23f414047b3829e) (w 0xd4400747b5829e 0x11d423984570f6f 0x1f9a47ec67109ae 0x16ec41e492985a6)) (q (w 0x97c4a349858b8a 0xa0c0a689d784c2 0x8c0b949e184fe 0x1ed2505c2931346) (w 0x199c50d47b58cd6 0x2a7607a829e945b 0x165a50dc6631435 0x2abe0cb8aad8d06)))))) (q (q (q (q (q (w 0x2ac6283850d0795 0x17bc559c1ff0d89 0x11cc1f4864d156b 0x135c23d867108ea) (w 0x2ade10a825888f7 0x22c40e481ef02e9 0xa4255cc1990b96 0x193c34f89a305de)) (q (w 0x2aee12e82828d3f 0x23ca55ec2fd11e5 0x19744244abf81fa 0xdac4074ac18cbe) (w 0x88c1804ac3900a 0x2b1634b89430dc6 0x1224228836d0e01 0x13e43bc4ac7890a))) (q (q (w 0x17d44074ac989fe 0x219c19c88429597 0x2b3e123830e959b 0xa4a568c0fd001d) (w 0x19cc1358ad382c6 0x2b5e2d9880c95ab 0x207a56cc5b310cd 0x16fc41e4adb8b66)) (q (w 0x16e441b4add8b66 0x16cc4324adf9092 0x1a7e31d869e95c3 0x1f52571c5b31091) (w 0x6540074ae585a6 0x2ad43604ae79222 0x196c32e8864956b 0x22a422b800e95d3)))) (q (q (q (w 0x1974330880c95d7 0x11c41f48ab495db 0x19c444b869715df 0x16fc5334af189ae) (w 0x53c335828094cf 0xc4c17d832e95e7 0x94c51d43139536 0x28ee198832b049a)) (q (w 0x93457ac2f7065d 0x11e257bca3b1536 0xc4c1954af98666 0x28b43178af28627) (w 0x41454a82ac945b 0x8840554a958d0a 0xb41474afb842a 0x27f64fe826d15fb))) (q (q (w 0xcac3b1821503ba 0x1ab257fc2970662 0x2c06331855d0c56 0x2c0e226844b1289) (w 0x14a2582c42b0751 0x51c2af4b078852 0x119c0678631051a 0x17ba584c66908da)) (q (w 0x2c361f68b0b83f6 0xa0a587c4e30935 0x7d447f4b11922e 0x251a47fc6c70d8a) (w 0x1b8a4a3c17d0306 0x19cc57f4b138d2e 0x7ec0b94aff85ce 0x193c1478291005a))))) (q (q (q (q (w 0xa4258ac6c70d8a 0x7724fec26d13fa 0x149258bc253049a 0x139c4874b1989ea) (w 0x108c21483c289cf 0x2c762ed86189637 0x27ea58fc64d092d 0x13a42924b218302)) (q (w 0x2c9612183109647 0x1e8e3bc87a30bd1 0xa7a593c44b08d1 0x12ec5914b2984ca) (w 0x119a596cb1b1657 0x6340d84b2f8976 0x2c4a599c5551663 0x12e44864b358cfa))) (q (q (w 0x2ce61f685ee966f 0x1d7259dc05b036d 0x1d7616e81d583aa 0x5ca583c4c1160d) (w 0xc41af4b3d83de 0x161259fc3e9052a 0x13d436b4b418302 0x2d161f686c49687)) (q (w 0x231a5a3c37b0d95 0x18bc14e4b4989b6 0x2d360bf82a09697 0x11a25a7c6ed1625) (w 0x175c30c4b518972 0x1a4427a86d496a7 0x2d5e2fa861896ab 0x286a5acc5d90ab5)))) (q (q (q (w 0x1d5c16c4b5b8d12 0x2c025aec2b70e0a 0x14a25afc5d90986 0x13cc2934b2d965a) (w 0x1ab25b1cb1b16c3 0x18da5aec6b716ba 0x1a343584b6584c6 0x228633c88a096cf)) (q (w 0x2da62fc817d0b05 0x1b5a5b5c20b0da5 0x1bb44654b6d8416 0x81c5a58b6a96df) (w 0x2dce00d856296e3 0x2dd634083810921 0x6c1a287090ed9 0x2dde1358290868b))) (q (q (w 0x16125bcc21f1299 0x81c1514b7b8c66 0x2dfe159863696fb 0x1ada5c0c5470c6d) (w 0xcfc4ae4b8383c6 0xb345b345e58bca 0x2e1e0208584970b 0x2e26105820713f5)) (q (w 0x19745c5c5470ab9 0xfec2008580971b 0x2e4617387e6971f 0x2e4e33982e716ed) (w 0x156a5c3c03f170d 0x46c0974b958a8e 0x2dce0a88b72972f 0x2e66339894d0529)))))))) (q (q (q (q (q (q (q (w 0x2e6e33982e7130d 0x2e761ea83db0ac5 0xb9c14a864f0d89 0x1a4436a4b9f8ce6) (w 0x2e8e1ed855a9743 0x16425d2c6791099 0x175c3604ba78702 0x149c1fc86d09753)) (q (w 0x154c31b4bab89e2 0x265c35745538d46 0x2eb6018800e932f 0x2e5a5d7c2cd0619) (w 0x640d94b978412 0x2e0e0f28b829763 0x22f25d9c6f90dc5 0x19cc5d24bb588a6))) (q (q (w 0x2ede34282ae974b 0x1b4a5dcc147036d 0xf9c26f4bbb8d22 0x5dc1584bbd88ee) (w 0xf3c1e98878977f 0x1ba4152849a9783 0x2f1634586b09787 0x2f1e11582370e99)) (q (w 0x9bc06e89a31521 0x6ca548c8a10cf2 0x112c2334bc982ee 0x2f360c081b29797) (w 0x169459083fd0b09 0x2dd2590c1810a8e 0xd8c2494b7588a6 0x2f461c083b8979f)))) (q (q (q (w 0x11d423b83e706bd 0x2f5600580dd17a7 0x11d423b83e70795 0x28e651c849a97af) (w 0x1b5a597c44b165d 0x12e42924bd98be6 0x2f7620886e897b7 0xa4a5efc42d0f89)) (q (w 0x19442cb4be18c9e 0x130c4114be38936 0x2c24164899c97cb 0x2f9e1bd83ca9613) (w 0x22825f4c0dd001d 0x1a2c3564beb88a6 0x2fbe16a831097db 0x2fc64808361076d))) (q (q (w 0x165c2c8821f0341 0xee448084448343 0xee401283b297e7 0x2fde1b083b297eb) (w 0xa425fcc0dd08ed 0x88c3074afd95fa 0x2ff659a894317f7 0xa8a5ffc0470769)) (q (w 0x3a600c49301d2 0x102c3084c0388b6 0xe841fd8526980b 0x8c41874c07883e) (w 0x30265c4830e8463 0x2d82605c3e906bd 0x2e3c2934c0d883e 0xdd60218374971f))))) (q (q (q (q (w 0xa820c2c1850539 0xfd42c04c0f830e 0x2e3e5c78c1187f2 0xaa2584c6631611) (w 0x143c2484c13831e 0x305e0f48156982b 0xe4a60cc2d30d5d 0x16262c48c1b8822)) (q (w 0x22a60ec4ef0a49 0x7e05780b1003e 0x150260fc62d10dd 0x13404b4c21886a) (w 0xfbc0454c23882e 0x2b405881f3004e 0x3096035800e83e7 0x309e089811701b2))) (q (q (w 0x30a603a80df0231 0x1bbc17a82e513e5 0xa5e339829693e7 0x19fc4d74c2b8de2) (w 0x30be27186d4985b 0x11ca295c52b0a5d 0x3403f452f89ae 0xc4a618c11701ce)) (q (w 0x2c22189c2f90cfe 0x1a0c5354b098672 0x30ce2ec899694d7 0x17644cbc663132d) (w 0x44a61bc339186b 0xce41d24c398202 0x142402583929877 0x293261ec495092e)))) (q (q (q (w 0x2a7c36b4a4d8092 0xab40248114987f 0x19ac1698c329883 0x310e08084949867) (w 0x1212622c5b30ff1 0x1bb41894c4781d2 0x312637689ae8627 0x462625c42b0a4d)) (q (w 0x244424b4c4d80de 0x10c43104c4f8202 0x314e207839298a3 0x31562fb83670b01) (w 0x21da62bc4ef10ed 0x16b43fd4c5981ea 0x11c08c4c5b8fe2 0xc8c1464c5d8226))) (q (q (w 0x317e01280310232 0x15c2547c351151d 0x3a443b4c6194b2 0x1bec3b2834698c7) (w 0x319e4d1817298cb 0x33c44c4c698526 0xff41bb4c6b8cbe 0x2a0e2d38a8298db)) (q (w 0xff42fe869111d1 0x31be24186d70daa 0x148a638c4f51895 0x19e41484c7389de) (w 0x31de2618a3698eb 0x149a63cc42b0a45 0x25f263dc13709de 0x16e4584497d8cd2)))))) (q (q (q (q (q (w 0x31f6037810e9613 0x125a538c22314e1 0x14c0d14c7f88a6 0x320e2fd86d09903) (w 0x17ec1b284030809 0x2d663318b588807 0x25d2642c33308e1 0xbf437286e314e2)) (q (w 0x32261a78470990f 0x268a0a1c14315ed 0x41463f4af7819e 0x151c2cf855c9917) (w 0x127c2528468991b 0x11c40178474894b 0x32462a58392991f 0xa34148826f1759))) (q (q (w 0x18da64ac4791927 0x4d44bd4c9784ba 0x326e2df83a09933 0x164264ec0e91125) (w 0x327e33d860506fa 0x2d92650c1650519 0x1a045d34ca3856e 0x329e1a983b4994b)) (q (w 0x5c2654c681092d 0x1f408a4cab83f6 0x22f634088bc995b 0x11da657c56908f1) (w 0x2fd45fb4cb1869e 0x1a5c17486c297ef 0x2a5a659c5ed0cde 0x10e42a04cb58ce2)))) (q (q (q (w 0x12542078496996f 0x32ee0a081129973 0x11da65ec079021d 0x11d265fc47507ce) (w 0xe1c3654bbd977a 0x330e09b85249983 0x11ca662c241061d 0x15424a4cc789aa)) (q (w 0xfa42f74cc98922 0xe261c484929997 0x2fee36f8bfb0dc5 0xa0a666c4ed10e9) (w 0x1ec2667c25d0cce 0xa041418147019e 0x334603481ca8f63 0x2d22658c6751961))) (q (q (w 0x334e2298b498ce2 0xeda66ac2bf0239 0x19343624cd7870a 0x190c3268cc899b3) (w 0x298653086c699b7 0x337637881410a79 0xed266fc133159d 0x2322670c43b069a)) (q (w 0xd3c2394ce38bea 0x332673c0e319cb 0x3ec06c826f08b6 0x126446683ca99d3) (w 0x71410d832e919b 0xe2607f838899d7 0x33844664ced8a12 0x338603580ff0706))))) (q (q (q (q (w 0x32c2677c2010be1 0x152c2b84cf188ae 0x244e282891299e7 0xcc2476c6f111d9) (w 0x1a7425b4cf584aa 0x102c3724cf78a0e 0x19343604cf98812 0x19c41ef83e308e2)) (q (w 0x33f603a83b499f7 0x25e267fc1410a81 0x10bc30f497985aa 0x7fc2f84d01848e) (w 0x341622c8cc89a07 0x187a683c1ef12b1 0xb4c1404d098486 0x343622d88bc9a17))) (q (q (w 0x15ba505c07d1415 0x10241da4d0f828e 0x344607f849300d6 0x12ac689c3930921) (w 0x345665f84df0792 0xa8268bc4c308cd 0x4dc1864d1981d2 0x23c607188f09a37)) (q (w 0x15aa68ec4590929 0x18fc32885711956 0x347e0cb81c89957 0x45a678c0db19e1) (w 0x348e07e8d2180d6 0x1882620c0fd1881 0xc42692c6c90bae 0x5dc2c24d278272)))) (q (q (q (w 0x34ae17c82a69a53 0x34b626b867108e1 0x34be26b86eb112d 0xa4a698c1970559) (w 0x452699c0e30cf2 0x1b1a69ac025005e 0x12c6274d37857a 0x145269cc6850092)) (q (w 0x1a144e04d3b878e 0x34fe271853a9a7b 0x350613586770525 0x19dc0b280d90525) (w 0x351603e81169a87 0x632505ca0b0229 0x5946a04d478e7e 0x352e44882a09a93))) (q (q (w 0x353606c80df001d 0x124c24a838d1805 0x8643084c038d02 0x594136828e9a9f) (w 0x235e12488d69aa3 0x121a6a9c6830551 0x11bc1b04d558892 0x19ec2c84d57805e)) (q (w 0xf6c24f83c29ab3 0x2ed63408bb49ab7 0x5c24afc68312bd 0x152c5574d5d8062) (w 0x16a62d48c549abf 0x315606880d30e11 0x244a4cec4c31339 0xf2a489c4d108b2))))))) (q (q (q (q (q (q (w 0x30b26b0c4350876 0x224414f4c2d85fa 0x7fc15e81dc9123 0x70a6b1c6c50d82) (w 0xa0a6b2c02d0042 0x116460a49d793ae 0x4d42934c158cfa 0x37c4d14d67885a)) (q (w 0x35ae08084929ad3 0x231a6afc5c91abd 0x7a435b48c789aa 0x89420c860e9adb) (w 0xb5c6b682809adf 0xa8402184869adb 0xfd41bb4d7181ee 0x35d62778c4a9ae7))) (q (q (w 0x29ba6bbc5011255 0x7c40e14d7981be 0x304e17b8c129af7 0x2b4a57bcaf708d1) (w 0x35aa569c67901ca 0xb241864d7d8a16 0x2b5606f8ad49aff 0x12126c0c5d91601)) (q (w 0x12126c1c6e909c6 0x66c5044d858a02 0x226632f88989413 0x45a461c8c30909) (w 0x135c4784d879a72 0x19541494d898ce6 0x363607a82a09b17 0x363e26c85ef0d85)))) (q (q (q (w 0x1b226c8c16b12b1 0xc4425c85d70592 0x10c409c85290c42 0x152c5d34139848e) (w 0x364e0ae81c4974f 0x36562f984e30dc9 0x31e26cbc3e906b9 0x115c5484d998986)) (q (w 0x19dc16f8d509523 0x36761cc85229b37 0x3f46cfc069021d 0x368e03981189b43) (w 0x165a6d2c4b91839 0x44a6d3c199070a 0x9c41544da981d2 0x36b61b18d5e9b57))) (q (q (w 0x2732486c2c91219 0x4f419749cd819e 0x36c603e81109b5f 0x19c426b8cd9152d) (w 0x33662048542952f 0x13326d9c68f0c6d 0x18b44aa4db587a2 0x28225d5cbab07ea)) (q (w 0x10742934a098d06 0x19fc17c8c489b6f 0x122450f88c29b73 0xa9c15480e90ca6) (w 0x17ba461c4ed0d06 0xd8c1db4dbb83ea 0x2a262d08a889b7b 0x343259bc2c9166d))))) (q (q (q (q (w 0x13645304d0d81f6 0x36fe2298cb494c3 0x312a6e0c0cf1181 0xfc46774dc389c6) (w 0x355e1f38d5699df 0x23c2659c6ed1965 0x16844fd48f18cf2 0x371e33a8c889b8b)) (q (w 0x322a67dc3e119f5 0x19cc4764c8b8d0a 0x354633b8d5091db 0x1eca493c59f124d) (w 0x1a5c34f47b38cd6 0x2e362d08b8c8d3f 0x313a5eac67917a9 0x4cc1184c4f8d0a))) (q (q (w 0x23e637688f88463 0x2bc255cc0091571 0x19b45884af18dd6 0x2576334895c9623) (w 0x266a2f2c6650bc9 0x19f45fe4dc98c4e 0x2c563398b1497fb 0x325262fc02f18bd)) (q (w 0x9246754c958cf2 0x50e378814299d7 0x1eb25acc5b316b1 0x1a0c51247ad8cd6) (w 0x2f063328bc0944b 0x2f0a2a9c6a90aa5 0x8f45f746a98d0a 0x100e27e84029787)))) (q (q (q (w 0x2eca643c67f190d 0x19142cc4bb38cf6 0x9bc6a145958b2a 0x2f5622b8bd48b33) (w 0x2aea55cc06d1571 0x131c2f24abb8cc2 0x2f062638bc09a87 0x2fc2201c4210805)) (q (w 0x218a6e5c3b7005e 0x23026e6c5af0b76 0x5745cd4dcf829e 0x12ec26083c29ba3) (w 0x53c335855e9ba7 0x332c23c4dd58a8e 0x332e363864d03f6 0x3752523ca4718b5))) (q (q (w 0x2cdc3d94c5b8b42 0x375e2dc87b512fa 0x256a6ecc6610505 0x2e240d84ddb8302) (w 0x37760aa82849713 0xa826efc6eb1285 0xfa43634de18302 0x11ac62a8dd29bc7)) (q (w 0xa726f2c66d12fa 0x264c2c14de78566 0xc42b3835e9327 0x38c33c89b3197e) (w 0x37a6034800e8acf 0x151c6f5c36b0b01 0xe842238af89bdb 0x19fc32b4def8906)))))) (q (q (q (q (q (w 0x18942344df18d2e 0x18943d34df38c62 0x1a40ca81c88c4b 0x37d607d800e8f4f) (w 0x240734df781fe 0x12e42944df9801a 0x37f62ed855a9bf7 0x189e3188627066e)) (q (w 0x11d45f4c0e517d1 0xf0c25f84669bff 0x380e3848c651c03 0x381607782650541) (w 0x260e263898308cd 0x352703c20f0c05 0x56a704c6fb0e3a 0x37c6264e0b83c2))) (q (q (w 0x3ec06c8112989b 0x19e46338d329c1b 0x50408c4c6781c6 0x26640c98d149c1f) (w 0x45418f8a810386 0x2433c8119191e 0xb9c135864900e6 0x22840718163051a)) (q (w 0x1f92450cad30caa 0x87c0e14d15946a 0x33be67780329c23 0x384e27a84ef10b1) (w 0x149270ac5d91919 0x3d46bb4e179c26 0x386e0c881c29c33 0x2f524a9c9531435)))) (q (q (q (w 0x271c0078e1d8b32 0x288270fc0e318ba 0xccc42f865b0b66 0x11dc42d814705ce) (w 0x115c2cc8d330522 0x3886071867904de 0x59442e8e1510b5 0x70c32d8607028e)) (q (w 0xc5418f885f044e 0x158270ac2e71332 0x217442f85470bb2 0x235c19988b111f2) (w 0x51c32e84770ace 0x216c32a826d0f42 0x38546508291051a 0x14c0268e1f0cf2))) (q (q (w 0x38c034811501fe 0x15864508e21001e 0xccc458890b10b9 0x11dc2b388d70b3a) (w 0x9b43d081470cba 0xa44146885b0caa 0x45407f86791942 0x388400780e300d2)) (q (w 0x284442f45679142 0x1584430856705ce 0x1a408a80ff10a2 0x2284710800f01c6) (w 0x2284668800e8ac3 0xc7c0df81188acf 0x159c03e8bd499a3 0x38c66881650396))))) (q (q (q (q (w 0x33461ca8bf28acf 0x1a446b8e1b03b9 0xb9416f826f001e 0x38c33c828d0526) (w 0x64c6684e159142 0x3ec5de83c903ba 0xb7c007845717aa 0x594450867905ce)) (q (w 0x46409e81bb02ba 0x38540dc811500a6 0x29745544cd181c6 0x14c66882911926) (w 0x38c33c81b9022a 0x307442b41b99c2a 0x360460e885299a3 0x1e842ce8cd199a2))) (q (q (w 0x22a425c81470ac2 0x3fc62e813102ca 0x19540078069022a 0x3854450829104de) (w 0x385a3d0c67901c6 0x17bc07f87a116de 0x31740348131022a 0x32fc454800f0972)) (q (w 0x19e4148865504de 0x5942b088a101c6 0x384a3d0ce1502ba 0x193432384e30dc6) (w 0x385c24287de9c2f 0x334425c88a9088e 0xb9c0a3856101fe 0xc54098859d02ca)))) (q (q (q (w 0x45407481190646 0x6e43d085670382 0x334270bc0e31c2a 0x2bac00784b901f6) (w 0x46408a81311c2e 0xb9c2b3859d0382 0x51c0b281b90f42 0x38c45085611c2a)) (q (w 0x158609a87b88373 0x159e33d89e70b35 0x38223d0ccd90a79 0x187a450c0ef01ee) (w 0x320a668c207041e 0x141c1e54c838c5a 0x187c0f287a299b3 0x15c2494e158c32))) (q (q (w 0x12c2494e1780a6 0x17744744e1b808e 0x387e2af855d07ae 0x27be340838113dd) (w 0x388634784f70da1 0xdda711c88d0da5 0x2d4429d4e258eee 0x13f44744b518cbe)) (q (w 0x10e41e54e2789ee 0x17b43604e29887e 0x149c1e885249c57 0x38be20f88e89c5b) (w 0x38c603481950395 0x38ce38387410315 0x36d471ac7550f1d 0x38de25585149b6b))))))))) (q (q (q (q (q (q (q (q (w 0x16125d3c5c7174d 0x23c0974e3986de 0x38f621588389c77 0x152c0cb85c90b25) (w 0x214c0a787f49c7f 0x390e03c81c29c83 0x1c32722cc550785 0x1c1c39b4e478df6)) (q (w 0x1c9c5cb4e4982b2 0x2e5e38387010e9a 0x6263a4873f0311 0x187a725c4fd0dad) (w 0x13b436b4e4d8856 0x45a3cac6370f2a 0x18cc2c14e4f80d2 0x1252728c1810542))) (q (q (w 0x394e22d86850206 0xa126f1c3e71bc5 0x8c0e24e55829e 0x193c4914e578396) (w 0x39660a085429247 0x194c32485cb0b25 0x39764c485949cb7 0x3fc70b8e1b1169)) (q (w 0x191c08082aa916b 0x40469e4e5f8caa 0x1d443c584c89a7b 0xa0c00c8e488993) (w 0x20c0554e618502 0x1862731c06f162e 0x39962fd86d107ee 0x399e27e83650905)))) (q (q (q (w 0xdac1b68c550efd 0x75c0ed82ec9cd3 0x39b605b8e089cd7 0x39be27584e50ef9) (w 0xa9c55e818f12c9 0x39ce17e86e89ce3 0x251273ac2010111 0x1a0c6984e77866a)) (q (w 0xd4407084729a63 0x192c32982c69cf3 0x21dc0678da89cf7 0x39f60bb85929b53) (w 0x11a273fc6831c7d 0x12c1c84e818986 0x3a160a781b69d07 0xdda743c6551365))) (q (q (w 0x28d2744c77d0ee6 0x4041564a358302 0x3a360c081b49d17 0x3a3e08b80bf0231) (w 0x126a748c1350a51 0x2f3c2c34e938c7e 0x3a562f088e8979f 0x32061548c810555)) (q (w 0x1d474bc0e11c1d 0x31462ec8c509d33 0x95a74dc0e10231 0x1c247124e9d8b96) (w 0x15b46ae856a9c4b 0x363612e8d8c9abb 0x121274fc4e310e9 0x19ec6244ea181de))))) (q (q (q (q (w 0x3a9603081b49d47 0x2832753c13d022d 0x36c08a4a0d80a6 0x40408b4ea981f6) (w 0x3ab607a84889d57 0x3a757c0f5111d 0x319a060c02f0182 0x26ac14e4c6784d6)) (q (w 0x3ace2298d2c9d63 0x135c3388453191d 0x3ade48884949d6b 0x11e275cc1371895) (w 0x9f42364a3f947e 0x3af607687089d77 0x9ac1544ebf8786 0x3b0e24082a29d83))) (q (q (w 0x1572762c25b1539 0xa9a763c1e703d6 0xb443a74ec98202 0x19041544ecb8596) (w 0x97c13089469d9b 0x6045bd829c9d9f 0x3b4619c8dd496f7 0x192769c14d036d)) (q (w 0x3dc5034e479c8e 0x1ccc3a44a0786e6 0x1a2c25f86ac9dab 0x3b662718eb09daf) (w 0x3ac276dc9470361 0x3b0e0c08b7b1d86 0x1eaa76ec1330621 0x15c1c947ab8e9e)))) (q (q (q (w 0x3b862fc88e89dbf 0x1764771c14f1919 0x1a243574ee58cce 0x10ac27685229dcf) (w 0x17742ed88e89dd3 0x3bb603381169dd7 0xe4a514c3331451 0xb40b84eef80a2)) (q (w 0x3bce25e85229de3 0x156a584c4c31611 0xa0260bc55f182e 0x12fc5e54ef584be) (w 0x8dc0db4bcb8672 0xd0c2af4ef78296 0xdcc5444ef982a2 0x642af41838306))) (q (q (w 0xcdc5d185289df7 0x320c2414337884a 0x184c4644c8387ea 0x3bfe13286369dfb) (w 0x1c02780c4410a75 0x3c163a48f0382fe 0x352a783c2430615 0x127c3564d4b8302)) (q (w 0xb3c3574f098d16 0x17f43a44f0b8d1a 0x151c19c8b589e1b 0x3c4611e830a9e1f) (w 0x79430c4f1385aa 0xccc47b4f158c3e 0x3c6612f82ba9e2f 0x1c2278dc4c10a51)))))) (q (q (q (q (q (w 0x1d1439e4f1d8086 0x3c861e886209e3f 0x1862791c3d10c31 0x3c7c0c54f258bb2) (w 0x17d450988869e3f 0x260e22489829427 0x19c0884f278cb6 0x3cae01284729e53)) (q (w 0xc32796c3fd0785 0xb4c7834f2f8252 0x3cce12189409e63 0x23a279ac62b0b05) (w 0x5fc7044f3787f2 0x3cee07a88909e73 0x3d462b4f3d89de 0x6c412d8bbe98af))) (q (q (w 0x38408a4bbf8502 0x256c0d482809e7f 0x3d0e12e830b1e83 0x25b27a2c1470385) (w 0x3d1e0a783390c4a 0x18827a4c41d0769 0xce445b4f4b83d6 0x3d36337856c916f)) (q (w 0x187a7a7c0d30e01 0x10c0da4f5187fa 0x187a7a9c3770076 0x39b27aac40107ee) (w 0x21dc2418f578082 0x5440db4f598892 0x17f45994f5b8026 0x2f43478e210c6e)))) (q (q (q (w 0x1ddc37f87530e86 0x2cce0208f530ee2 0x1ddc7a98d731ea1 0x21dc24180410e12) (w 0x21dc0778f518892 0x3d7e3758b129ebb 0xc2a7b0ce4b12a1 0x119a3a5c74b0566)) (q (w 0x38025d1c33f1746 0x18da700c76d068e 0x52c3004f638942 0x132a300c9fb0362) (w 0x132a3aac7550f1e 0x12fc5e24f658782 0x12ec3be4bc58cbe 0x120c716852507ea))) (q (q (w 0xdda7b3c4490a4e 0x2f2e3bb83c31796 0x3da60c08e051289 0x1f627b5c2e70fb1) (w 0x3db63f487d71516 0x6cc0db82070319 0x3dc61fd87509edf 0x2c527b9c0430365)) (q (w 0x1b4258ac2e70de2 0x1aba7bac6c90d0e 0x73c0c64f778d1a 0x3dbc705815b036a) (w 0x3dee3a18f6e9ef3 0x3df62bf83fd0786 0x18da7bfc2290659 0x1cdc7bc4f818d2a))))) (q (q (q (q (w 0x3e0e37f87070e7a 0x3e1641188ad1049 0x3e1e0d98e0b0369 0x18841178b8316b9) (w 0x5c1cd8c6496bb 0x3e2e4f18e249f13 0xab4341867f10d5 0x7560ea82da9f1b)) (q (w 0x15fc36b4f8f83c6 0x3e4e2bf8f6e9f23 0xf0a7cac37111d1 0x13dc27e86891306) (w 0x1cf42c08f6e9f2f 0x81c47487450802 0x3e4a7ccc1b3036e 0x6cc1e18e150e86))) (q (q (w 0x1b5c2508f2c9f27 0x73c16d4f2d8daa 0x3e7625089d29f37 0x1d54725c3fd1c95) (w 0x2f45c083769f3f 0xf0c3be87090ee6 0x10445f868907fa 0xf547ce8f9f1f43)) (q (w 0xd0c43b848308d2 0x197c224846b0672 0x1c1c121874a9f3b 0x1d2e2a38637017a) (w 0x73c7cfc2dd0615 0x9040d8818d03a6 0x1c4c2aa8f6f00ca 0x1ddc31b87590e86)))) (q (q (q (w 0x38941bb80bd0ee2 0x120c3a5c0410e96 0x6c40a58f9e9f47 0x60431b8263178e) (w 0x1c1c712875f0a8e 0x1043ec8fa301de 0xf0425084bf0906 0xd0c43b84490cbe)) (q (w 0xf5475f4f9f8672 0x11ac1a1804108d2 0x2a1a7d1c65f0892 0x20cc40a8835043a) (w 0x21dc25c80e91a12 0x3e8c1fe83f518b2 0x197c234846b1f3e 0x112424188771f3a))) (q (q (w 0x3e9e06c800e9f4b 0x35a44d18fa9833e 0x21841358a871f1a 0x316440e4d6990ba) (w 0x217c3398d691f57 0x3a47d183711f4a 0x3e747cf848310ee 0x112432f846908d6)) (q (w 0xfd41fe8d089ad3 0x35a44018ebf1f3b 0x21dc241804107aa 0x11a42358f9f0686) (w 0x3afa6b4c4490cbe 0x3c927d1c04106e2 0x3e8c74483f507fa 0x11a41ea8f9f1ad2))))))) (q (q (q (q (q (q (w 0xd0c43b84830082 0x197c224846b0672 0x1b9c6148c269ad3 0x3ea2613c141162a) (w 0x2ddc34182ad15fa 0xf046374f2584d6 0x3bc7ae8e250476 0x246442e8f25103a)) (q (w 0x19cc17388ad10c2 0x1040748c2710be 0x153c43b84490906 0x2cca613c3390686) (w 0x187c1fe85f51eba 0x112424188770cbe 0x204a599c3390686 0x1ef41228b3319b2))) (q (q (w 0x150c3d0841d0882 0x241c3788cdd142e 0x309c405897f1022 0x3db2599c3070a9e) (w 0x309e3ea830718b2 0x35a459984bf1f42 0x12e4241887701d2 0xce41a1846907aa)) (q (w 0x2cce32f844908d6 0x38841bb857b0c6d 0x132c6b4c3c10942 0x1d943b3876f0f1a) (w 0xf546328347017a 0x3de23b7c4830082 0x1d443be872f0e7e 0x6c42bf818c8f1b)))) (q (q (q (w 0x3d7612181b69e4b 0x3de27cfc0ed18c9 0x1ce43a1870901de 0xd941cd836b0786) (w 0x18dc14d8f869f43 0x1cbc3a18f789f47 0x1dba7d2c5490efe 0xf544e984a11f42)) (q (w 0x21dc32f84830082 0x3e44418476f8892 0x5dc13582ad0d06 0x3ea65ec85949f43) (w 0x20540c088310b8e 0x200c41788271f42 0x1124241836301d2 0x35a47ca4fa182ee))) (q (q (w 0x1cf43a48747031a 0x31b436b47458e8a 0x2f1c3ba87451d86 0x81c7d08ba1046e) (w 0x5c00e81b70366 0x197c3b780030676 0x1124241804107aa 0x3e7a3a2c87510ee)) (q (w 0x1e323a3c04107aa 0x2f47d286370942 0x12847d1476f9f06 0x1dfa3c6c77f0e6e) (w 0x31b60d9857d1ef6 0xddc31b87750f05 0x200a6b4c3c10942 0xb347bb4f7b9eda))))) (q (q (q (q (w 0x5c00e8f5c9f07 0xe6c1b5876e9ebb 0x3dec7ae874706ca 0xf5407484490cbe) (w 0x740d947478082 0x3e241b5818118ca 0xcec1b289449f2b 0x1d1462c87469f43)) (q (w 0x120c32f846908d6 0x1d1659988770892 0x18dc39c857d1f0d 0xd1c05e84a10eda) (w 0x1041ea8c6512a2 0x3e8e12284328e8f 0x1d443c281b71f26 0x740d9857f1c42))) (q (q (w 0x1041ea865f0e8e 0x120c1b8836b10ee 0x15ec71047478892 0x254405e84a10c6e) (w 0xdc43a380171f12 0x1041ea865f06d6 0x1d1e43b84490906 0x1db439d87391ef1)) (q (w 0x186239dc3470eca 0xff47c9c23b0bd2 0x1e643ba83771ae6 0x6dc7b7873d0e82) (w 0x1dba39dc73b003a 0x197c39d833b06ca 0x1cee02083d50892 0x1cec3ccc0ed1f11)))) (q (q (q (w 0x120c02083d50e8e 0x3a2239dc8770892 0xa6c6b487479c96 0x3e24632801d0366) (w 0xf5402080ef1f2a 0x1c24383878c8537 0x3e24224833b1f42 0xf5402080ef1f2a)) (q (w 0x197c39d829b0f1b 0xa6e43b84490906 0x2184436864311d9 0x3e141358a8b055a) (w 0x204c69588008e77 0x3b437d473b8e76 0x6cc00e8e0b0e5e 0x5dc3cc8041036a))) (q (q (w 0xf5425c80e90e76 0x1bc4198473b8082 0x316439d479985ce 0x21dc22484830536) (w 0x1f541838f6c8537 0x3a443a8c268e77 0x11ac3a2829b10ee 0x2ccc224865f08d2)) (q (w 0x1d163848f2c8537 0x2e841158e4b11d1 0xdc40be88e89667 0x351e6a38748984f) (w 0x2ccc0da8c270e8d 0x1043ec8ba11dee 0x12ec43b84490906 0x2cce11b8b329ad3)))))) (q (q (q (q (q (w 0x1c4c7638d2700c9 0xdc43008dd3184e 0x1d1c25d865f0a8e 0x1043ec8ba11666) (w 0x12ec43b84490906 0xce41a183d51ad2 0x1d1e1fa8c7a8c03 0x1d2c34a82b70615)) (q (w 0x1f6412187470ef2 0x1d2e15b86368d2b 0xf5432f8c590d29 0x12ec43b84490906) (w 0x180419c83430986 0xe6c3c6876e8c03 0x1124437833b06ca 0x250234ac04107aa))) (q (q (w 0x120c1ea84bb1666 0x2d4a3b7c7d90892 0x3a2436483f507fa 0x19dc0778f950d2e) (w 0x20cc7bd8f6b106a 0x1040748803105e 0xf547ae89508f1b 0x1e343a38b338976)) (q (w 0x197c30086950ede 0x112424183d50972 0x180626184bb10ee 0x392c0208ebd1ba5) (w 0x1d1e43b84490906 0x1fa23b7c2f90555 0x2d4e3f3878d915a 0x12e41a187470faa)))) (q (q (q (w 0x3e7a3a3c6010986 0x3a22693c4830082 0x6cc36b83fd0afe 0x1046938017003a) (w 0x12e45a94d278906 0x1a5469387d50986 0x21dc32f86010e8e 0x12ec1ea84490906)) (q (w 0x197c234846b0536 0x2d4c3ec429b8892 0x1a560cf85968c03 0x7723a3c8e70d89) (w 0xaac5a9c2f305ee 0xff47c9861e9a4f 0x2ec60098bb09ad3 0x382e0098019036d))) (q (q (w 0x3af67ac8e4b8486 0x1d2439f8f911edd 0x382c0d9822b046e 0x39b402080130032) (w 0xa6c75e87d89def 0x4c00c8bc89e5b 0x20541358f59122a 0x316441a887701d2)) (q (w 0x3dee13589149793 0x194c36b8a9f10b9 0x28c414886f10c92 0xb9c5c987d70302) (w 0x120c1b1865f0ce6 0x22fa518c1770892 0x1f9c26384bf1efa 0x4c00c81b30082))))) (q (q (q (q (w 0x120c13a829b1eb2 0x28c462c88770892 0x3d6400980190366 0x3cb414d8465019e) (w 0xff430c4a3184ea 0x32ec42f4a9f87ea 0x20740a08c2a9e5b 0x8b43a44f7d9726)) (q (w 0x3e4e0a087989f23 0x119c241801b1ead 0xa6c224865f10ee 0x28c651882751eaf) (w 0x3e7e0a482d104fd 0x747d2c9ab0509 0x6c410787489f5b 0xc2c36b827d05a2))) (q (q (w 0x3443808707178e 0x3eb43a24faf81a6 0x1d1632f846b07aa 0x31645d080411ded) (w 0x120c518829b1006 0x9fa77bc8770892 0xf0a7d6c14903c6 0x1b5c36a83fd0d1e)) (q (w 0x11a423583d51f63 0x120c02087090cbe 0x1d527d9c8770892 0x1b5436b868f07fa) (w 0x21dc0768fb29f6b 0x1cfc4f18f6e9f6f 0x97c0f182070e92 0x9fc0db81b30c5e)))) (q (q (q (w 0x53400b88c1050a 0x10432f846b1f6e 0x3ede43b84490906 0x1d247dcc5fd0dad) (w 0x1ed40f582da9f77 0x26ac1404fbd8ac6 0x3c927dfc75b05b6 0x3c8a792c1cf0476)) (q (w 0x3c9471084cb07b6 0x2e847d74f239f7e 0x112424180410fb2 0x36ca792cfb710ee) (w 0xce419a8fa11cd2 0x6da6d9c0d10892 0x3c9477b4fbf8c2e 0xa6c4838da89def))) (q (q (w 0x28c677b83071462 0xf0a6d4c141021d 0x6cc1b8857f1c42 0xcfc6d4805b1ede) (w 0x1ecc59b87b49e4b 0x197c0a78f2508ce 0x389259bc6f10892 0xef41e783d716ae)) (q (w 0x34c32f8db3068e 0x2d5e62a876d01a2 0x1c040a48ba11f75 0x120c02080d101a6) (w 0x3dba6d9c8770892 0x3e2a792c39b06d6 0x18bc7928347077a 0x1cf459b876d16ae)))))))) (q (q (q (q (q (q (q (w 0x315406880d30dfe 0x11242418041019e 0x3c8a59bc87701d2 0x36cc59b84671742) (w 0x1c0418386a10cbe 0x1bfc39e8c550f22 0x1124241804101a6 0x2cde7db80d110ee)) (q (w 0x15d25abc3391bad 0x2cda2bac25d0292 0x2cde5188ef718b2 0xd0c14282611f65) (w 0x197c224846b029e 0x15d60a785749b67 0x120a59bcb370fc1 0x11a423583d51f6a))) (q (q (w 0x375e43a865f0892 0x1d1277bc8751065 0x3bda3a2c28504c2 0x3c8e0208ba11f5e) (w 0x33c79188751e59 0x112424180e91bae 0x28c659b8a3110ee 0x1d24613873f1edd)) (q (w 0x8ec3a74b378366 0x130436a8fb10d22 0x6c705846716da 0x1124241829b1eb2) (w 0x2542791ca310cbe 0x1b5a796c87110de 0xe6c5b681b5041e 0x130425d8e8911d2)))) (q (q (q (w 0xd947b04f8b9742 0x5247968f8b07fa 0x21dc2418041029a 0x36cc26084bb08d6) (w 0x1d1432f844908d2 0x197c241804108d2 0x3ec23a2c8770892 0xf3c7d84db38982)) (q (w 0x31546d984670a46 0x197c24180410e8a 0x28c479188770892 0x6d4107861c8e8b) (w 0x2f1c185461d845e 0x18dc12f82771463 0xdac7d087830942 0x5340a7870718ca))) (q (q (w 0x3c8e02083d50892 0x8c47928e47036d 0x1c1c3a4873d178e 0x3d8602087010dfe) (w 0x1c641e084a31c75 0x2f1c1208309166e 0x5c0d981b7040e 0xa1413f825f1ec2)) (q (w 0x1041ea8f9f1e46 0xf0633f876e8483 0x17a412f861d0e91 0x1e0c25084bf0c6e) (w 0x1e941b58fa10732 0x1c043838f8918ca 0x5340a781490e12 0xb6a30ec3d50892))))) (q (q (q (q (w 0x31943d68ec70d56 0x1bfc3ad873d1e4a 0x11a423583d50e02 0x21dc22484830082) (w 0xa1412f863304fe 0x12fc16d47198cbe 0x81c3828b370eae 0x5c0d981b71f5a)) (q (w 0xa1413f825f0e32 0x11ac1ea82410c3a 0x120c020865f08d2 0xd1a30ec8770892) (w 0x1e3c3a8876906ca 0x1c661ea84cb0f16 0xd941b587790f05 0x1d941b885488eaf))) (q (q (w 0x18dc3ab834712a2 0x1c661ea87190d4e 0xd943ab87791f01 0x1e3e3c186368edf) (w 0xa6c43b80ed0c39 0x6d476e8e468c3b 0xaec76ec707178e 0x18dc73487830afa)) (q (w 0x1c1c22484a10946 0x9ec0a780d301a2 0x251c76e4f2384fa 0xb2c25087969dbb) (w 0x21827c0c2810c6e 0x1d2265dc8351976 0x17a27c5c23b045e 0x12fc3be4faf87b6)))) (q (q (q (w 0x8e47c84fb3898e 0x2f1c0f68edc8473 0x3b76383825f04f2 0x20527c8c13b1c75) (w 0x1f626d4c81d1b52 0x197c5df8fb785f2 0x2efe33f887701d2 0x8e41038e470365)) (q (w 0x3bd27ddc7010e92 0x2e040c64ef5859e 0x3dba5c0c1d3056e 0xbf41534fc19c8e) (w 0x2f265e488029f87 0x2a361358a8d0521 0xc2c1e881af0751 0x1e4413e8f230996))) (q (q (w 0x28c2791c46518aa 0x3e047e2c25f04f2 0x39a462a84491e46 0x3d961de8f649e47) (w 0x4cc31b82790621 0x6dc0d88e470afa 0x2f1c1658f189f03 0x1c1c25084a31f02)) (q (w 0xb2c5e38eda9f03 0xf6c76e828105a2 0x1c1c7c084cb07ba 0x3c1a76dcf651c4a) (w 0x3c8c76d8f8184fa 0x1e44383865f0892 0x2dc02080d318aa 0x131c7ce83c29e47)))))) (q (q (q (q (q (w 0x315479182d3178a 0x33444b14f238082 0xb2c76d8749073a 0x1ed47b782d305a2) (w 0x1194791814f1baa 0x1e44380865f0892 0x34c37f873d18aa 0x28c276dc0b70082)) (q (w 0x9f431b8fa10d26 0x39a419a8f2504f6 0x1bfc39e87070892 0xb2c7b04a3181a6) (w 0x3b741408f2385a2 0xf5c1ec8e251f02 0x34c5188c65077a 0xa02518c041016e))) (q (q (w 0x28c40a78f231f8a 0x197c2248edb08ce 0x2dc02080d30e0e 0xea40308f909463) (w 0xae426581d307a2 0x3b6e3c884a10f2e 0x4ba76ec20d025d 0x3c8e76e81b10412)) (q (w 0x128c08d4e3b9c76 0x3dbc030813b1c76 0x3b6c31b825f04f6 0xd941b58e691f66) (w 0x1c5c62a84490906 0x1cf4380872b0e4e 0x3b6e23280d30dfe 0x8e4104813b025d)))) (q (q (q (w 0x186c7d186188413 0x17a425086370af6 0x1047b28e250996 0x391c04682109ec3) (w 0x15ec104808d836a 0x251c3a4811b0c6e 0x1c0439587270f2e 0x49c0524f818082)) (q (w 0x9147c840a58276 0x3e760e986370572 0x18847ce857b0c31 0xf6c1e8857b9f02) (w 0x52413d8f61077e 0x1cac38b87a50f12 0x1e447b28e250e02 0x6c23c4c0b70082))) (q (q (w 0x187a7b0c9471f76 0x26c30f4f818142 0x391c2bf8f81025e 0x38ea04dc1b70362) (w 0x26c71dc2390276 0x1c04395871704be 0x264097409b9c4a 0x391c0d88099813e)) (q (w 0x27e31b8c6d0afa 0x132c25084a30136 0x7b204dcf651c4a 0x9e408d8f611c76) (w 0x1cac393871704be 0x15f40d841ed8e02 0xb6c3cb81e30c6e 0xadc15a809e98db))))) (q (q (q (q (w 0x7b41408c6d013f 0x26c1df83dd07b6 0x1e447b28e250f12 0x10405b87010eb6) (w 0x2960528edc8137 0x1c04395808d0356 0x8e409d8b96811b 0x1a3408d8749011a)) (q (w 0x52413d80810c6e 0x1c0439587270e2a 0x8e47a8408d816e 0x1cf47b78e470e02) (w 0x112424180410dfe 0x1e0c0468ef510ee 0x3ecc1fa83fd06e2 0x3b6c04d84c7097e))) (q (q (w 0x34c383870118aa 0x120c5188041016e 0x23643b84490cbe 0x1d2410480a50369) (w 0x20431b84a90d26 0x3c947d0814904f6 0xe6c1cc8e69066a 0x1c0439587150892)) (q (w 0x10406986ff0e7a 0x1adc2bd4081816e 0x1c5c0a4827b04fa 0x10471287010e56) (w 0xb5c636409b816e 0x27c380875b1ec2 0x389404d81ed0502 0xefc1e783d707b2)))) (q (q (q (w 0x119c0408c65077a 0x1040698c55011a 0x197c2418a31016e 0x3e42040c8770892) (w 0x3ef403084a303a6 0x3ecc7b78b9d0996 0xd941b5833912fa 0x1d6c39587170892)) (q (w 0x1aac7b2408d829e 0x1ecc6ea87b51c4a 0x31543c880d308ca 0x2efc7cd818c8137) (w 0x391c6d482390362 0x53c3ad8f6f00b6 0x23406780e91976 0x1e4437f873d1462))) (q (q (w 0x204069870118aa 0x2dc24180410e8a 0x197c224861d10ee 0x2efc02d8da8813f) (w 0x3d840f581e5036e 0x3a465d814f171a 0x1cf4518808d019e 0x1c0462a87910dfe)) (q (w 0x1043a2808101a6 0x187443b80b70906 0x18da052c65f0892 0x15445df82790d4a) (w 0x391c5808da90472 0x2947b7809f00b6 0x33c0748cbb029e 0x28c4046809b08ce))))))) (q (q (q (q (q (q (w 0x31543c886ff0e7a 0x1d1404080d30e02 0x21dc05b84830082 0x26e32f84490c3a) (w 0x25840d980991c8d 0x97c1408b81056a 0x2040a7808d0136 0x1bfc3c8873d1462)) (q (w 0x1d140698c550e02 0x120c020861d016e 0x20643b84490cbe 0x2360408ebd0c39) (w 0x18743a2873b1791 0x234040887701d2 0x3e843c18f628103 0x11a4235814f07aa))) (q (q (w 0x197c224825d1182 0x6ac1d4408d86d6 0x11ac1ea8c648133 0xadc3cb409b88d2) (w 0x534460409f8942 0x23404d40a581a6 0x1c1c224865f1b9e 0x5e44ad408d814a)) (q (w 0x7b61eb86b683cb 0x218440588ad10bd 0xad631786ac8413 0x119a040cc590101) (w 0x1d2c14143bf9b3a 0x1d5c7d082610ede 0x374c62a846b0892 0xd9422484bb0982)))) (q (q (q (w 0x10432f83bf07bb 0x128e22488770906 0x197c25184c3077d 0x1e521dfc4490906) (w 0x1d943b482cb0a92 0x21c41fe83470506 0x904599800304c2 0x21dc22484830cbe)) (q (w 0x90623284c10976 0x90402080ef0119 0xefc224848310ee 0x3e24769408d88ca) (w 0x3cb43c1424198ca 0x1d8416d82b70c6e 0xa143b6876b0292 0xc13083470506))) (q (q (w 0x97c1038b368007 0x2947d682850366 0x31947c48241029a 0x197c232808d0006) (w 0x21dc22484830082 0xe26084bb077e 0x46c0d88f230319 0x4ba046c25f04f6)) (q (w 0x23431b87970572 0x9ec0e98794811b 0x391c0da81b7031a 0x1c9c003808d026a) (w 0x2dc37f873d0e02 0xff41ff878301ea 0x10405b870710e2 0x8e47e040078906))))) (q (q (q (q (w 0x1cf4380825f04f6 0x3ebc30c408d8dfe 0x23431b879703a2 0x2dc38387830f4a) (w 0x18dc04f8f40811b 0x1c3c1808d04ba 0x374c43883f507fa 0x2dc0698c550e0e)) (q (w 0x197c25d800308d6 0x21dc22484830082 0xf3c2914003877e 0x119c05b80d318ca) (w 0x10432f800308d2 0xefc43b84490906 0x3802001c7450102 0x34c62a83f5079e))) (q (q (w 0x130c23484670a46 0x120c02083bf0006 0x1d14224865f10ee 0x3af414d40038102) (w 0x32cc7e140078006 0x1e344098801101a 0x5dc07a87d90fce 0x3a400980190366)) (q (w 0xc14d88771eb2 0x20426184b9000e 0xc7ab40078e8a 0x3db43ea4003800e) (w 0x25846b98cd0800f 0x3d843a68fbb0eee 0x98412f87090e0e 0x9fc1a1833903d6)))) (q (q (q (w 0x53c23587ad050a 0x3d47b7408d8cbe 0xd9430f82451c8e 0x374c6ea83f507fa) (w 0x1bfc39e8c5508ca 0x10404680d301a2 0x53c224848310ee 0x391c7df8b8c825f)) (q (w 0x25f429184311ae6 0x344069814f025e 0xc0468c550eee 0x112424180410102) (w 0x3d4003408190ee 0x1d147ac8f5b0486 0x3a4040829b0006 0x2e64419400390ee))) (q (q (w 0xe9c1a340079006 0xcd41b68fa08103 0x121c0798c54811b 0x112419a808d0786) (w 0x13fc27c812f81a2 0x90634c83ca8473 0x3cc243803b1ee5 0x13e41e18c550537)) (q (w 0xcfc15bc44909fe 0x188428d87548573 0x12947cf83d50f46 0x3d5432f846908d6) (w 0xf5c31043bf8486 0x2544251c3cf07ff 0x13e40698f550472 0x1d541ed8f208953)))))) (q (q (q (q (q (w 0x13e425484670af7 0x15ea30ecf550892 0xf0a2bdcf55093e 0x1e8a1ffcb1b07fe) (w 0xc4428f862107ae 0x315414d814904fa 0xefc1218f5507fe 0xa6a1ffc4e50892)) (q (w 0x147462a831104fa 0x197c1ff84671ba6 0x11241df82431eaa 0x197c12183bf0c3a) (w 0x2d3a1dfc0030892 0x20bc1ffc67f05f2 0x3cc243461d903e 0xf5427f87548d27))) (q (q (w 0x1c5637888608d4b 0x11a423584a50d49 0x19fc7db8b128d4b 0x1c5e27187e90fae) (w 0x1c9e37686eb1059 0x1c5639387151069 0xc27787e70e2e 0xefe0018501077e)) (q (w 0x356c38bc2610e11 0x11ac3d682850686 0x112427f814f08d2 0xa6c32f82b90e57) (w 0x132a15cc449029e 0x119c5ce849f1cde 0x315438087910572 0xa6c39580d301a2)))) (q (q (q (w 0x112432f83bf029e 0x60471242b98006 0x13fc11c84870542 0x34412e844901ea) (w 0xae644a82b8877f 0xf0a1dfc3bf08cd 0x98438484cb89fe 0x161c0d583a68e8b)) (q (w 0x1d2e3b6877f068e 0x1c6424384ff1d7d 0x131c26187450506 0x112423584a508d2) (w 0x8bc0da47458cbe 0x2544474805d02f6 0xd1c3b38f8a8eaf 0xdc01f83a7036a))) (q (q (w 0x1d5c1fd83f7090e 0x1d6e14d814904be 0x161c1a3876b0f05 0x100401b803f074e) (w 0x1d5c31b848707ee 0xa0c16786a70e32 0x1d1414d81490eb6 0x129423484c70986)) (q (w 0x1d1632f844908d6 0xb5c1038b371f31 0x6cc0db863304be 0x53400b828504fe) (w 0x129426387450002 0x112432f846908d6 0x1ad41eb82b68e8b 0x9ec13c862f08ca))))) (q (q (q (q (w 0x1ad626382b684f3 0x197c13d827908ce 0x1b8a13cc7450892 0x1ada13dc67f05f2) (w 0x4a4053475784fa 0x6c40328487041a 0x3d847dd8f6f06ee 0xa0416782d70e9a)) (q (w 0x1bec38687070eae 0xf5c1ec86ff0e7a 0x8e41a383bd079e 0x34c62a876d0eee) (w 0x197c224827901a2 0x2542053c74508ca 0x3e2a106c0d30472 0x1d9c2a486370d1a))) (q (q (w 0x6d42c383470eca 0x121c01b803f074e 0x8341fd83f70802 0x2f140f6844901a6) (w 0x1194053829b04fa 0x1d1432f844904f2 0x132a053c0030572 0x4ec09641ed98aa)) (q (w 0x1a34474811b045a 0xf40da877b0c6e 0x121c01d804306e6 0xf0c396872901e6) (w 0x130c32f84491f66 0x3c1c27f84c7093e 0x1ad40a4827d03da 0x29c233849f098e)))) (q (q (q (w 0x197c3a280d104f2 0xf622482b90006 0x350c14d82b70e55 0x112432f803d029e) (w 0x1d2a01ec2b90006 0x3bc1fb84010e12 0x1c6431b84871d7e 0xa0c26184c70d4e)) (q (w 0x11a423588c1094a 0x9746b8865f014a 0x6042c340a78892 0x9e627f8fb2845b) (w 0x29c06882b78e02 0x294224825d1ae2 0xae400180a7077e 0x9746b8865f014a))) (q (q (w 0x1d32053c03d0892 0xb3c16b870703ca 0x53c460828101a2 0x9740528d71014e) (w 0x112432f82b9007a 0x292c1cd8f78807b 0x1c2405e80a7890e 0x13bc3aa42b9868e)) (q (w 0x11a423583d5094a 0xe6e27f84490cbe 0x17d43c743bd8006 0xdb434943bf8d9e) (w 0x132e000895107b3 0x3e1c1a3876b0e6d 0x121c01b803f074e 0xd1e00083fb07ee)))))))))) (q (q (q (q (q (w 0x1747c3803f090d 0x1de44a8873706da 0x15ea1a3c001068e 0x24bc54345498486) (w 0x19dc1358a6f1346 0x2044432882310da 0x13fc1a389448af7 0x1d04053469389f2)) (q (w 0xd1c4a880b70e6e 0x13fc00d86931592 0x90c25180a789f2 0x11242a484670947) (w 0x1a5c13d45498cbe 0x1ad640988011006 0x3df440a8a8d1069 0x152438a86b50ce6))) (q (q (w 0x152606784e30af6 0x15222bdc64b0ad5 0xef401e80030a02 0x200c37686b4877b) (w 0x13bc1de45499026 0x3e8474443bd8006 0x2a74243818104ca 0x112407a84ff149e)) (q (w 0xf542528a4f02fe 0x112432f846908d6 0x112432f86a48d6b 0x19ec3038dde8d4b) (w 0x3bc59446cf929a 0x22ac36788308e57 0x6ca367c673115a 0x3814384801d002e)))) (q (q (q (w 0x90c7058e088367 0x6c0468e248e8b 0x1d5e00983a88e97 0x293c395817f0e89) (w 0x1d6e45687d88e8b 0x1d9635287450faa 0x218441a8141052d 0x1cac34942978e2a)) (q (w 0x27cc19547698036 0x914746476d8282 0x171c02d87c11062 0x15041d983b5027e) (w 0x20bc1e58827086a 0x1dbc173876c8edf 0x1dbe14b871509a2 0xbd41488649169d))) (q (q (w 0x216c4168cb305ce 0xcd43b747898ce6 0xd8c3b2876909b2 0x121c3ea82970f12) (w 0x14043a2844901ea 0xccc27186a5019e 0x119c25c875a8ecb 0x1d143ea82970eca)) (q (w 0x140435280cf0cbe 0x2e443b647658892 0x288c3a288330dde 0x11f43b2881110be) (w 0x5c2352c6a5019e 0x90c31047458bda 0xf435283bc8ecb 0xa5c409476f8006))))) (q (q (q (w 0x1e261e88756852f 0x1e367028bb101a9 0x73c5c181e71661 0x1ddc3ac874305b2) (w 0x39b424383770ee2 0x1d660f4815a839f 0x1dde0d384ef0005 0x121c01f80371f0d)) (q (w 0x1cdc39180d48f1f 0x121c01d80431f0e 0x1ada3c8c00501e6 0x1e0431b868d039e) (w 0x1d2c1bb80bb0ee2 0xf5c3c88e6d090e 0x13fc27c80a7066a 0x197c22484650036))) (w 0x69c01e83bd0006 0x1cd41fd878e814f 0x35438e87210ea2 0xe7c0050002))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6198574434810541547561),(3,475422778704764485921533329460),(15,62871669684270893737582734),(30,6198574430962116370473),(39,13825794191),(64,6571758233337409888185670548127748),(70,27204041057644087159070738),(76,31435023117832311015792677),(77,2353007127724150102341988797956100),(79,15053110685878018875453),(82,382836208453361669),(83,17282032998597783948042683660558999573),(96,108312298430598),(151,222855504344242881104756252693),(156,76473782561597640269111313),(161,1139534413736370321),(193,463926292795170823),(194,56628540227631),(196,17531416839961858464342022),(208,609136625549358428175966994566),(217,1012666387416795292665098059782),(220,1008923427472842921),(231,141574081916109480100317377952774445244423),(234,4575080794195117850668),(242,30240126918697),(246,235235811505279897966051762182),(249,66800826099900788803485832),(260,67707963335075671623598132),(262,16617276999079299664230745996400173077),(270,9408979012007419617453),(278,4058752127206894788649),(280,4362461201),(284,28715198332162373493104661),(288,139105066926284),(308,15089697890763104739346),(316,14610384308564430348373),(317,9445881521098123124919),(319,32988905898004),(323,900801844728102964),(326,103366241058964),(331,76776124264632270153318452),(333,3837314625581896466439),(339,104465886920854),(343,1107989974220185750),(346,563013732344234035),(347,309513725241047173775690350596),(348,20540663212429773680033456587482737742946788521147885705805828),(376,138551150149807),(378,140200686117036),(382,140200551833772),(385,1144019871287713966),(393,1148557006153900192),(411,287233524912201913119432843296),(418,25390246441303524251942918),(419,141574081916109480100317377962121032441863),(442,12027664488512367419431),(452,122060220784775),(461,558498586435428372),(478,415985333737669000999305920553),(479,1000293939417504606236000796722),(480,1148524020133937302),(481,224306412503116),(492,47834259333127),(494,1405115746837256463424751765915858420573315078),(511,1148557008100139191),(513,69824827482185),(566,50583239688212),(569,120960574849172),(573,9445872501804441968788),(585,122060220711062),(588,1013428127551529110),(593,141574081916102050948444726268426482688021),(594,522469789684899860),(596,2109618215502829132305667354656789),(612,3542193746401240399948),(613,247615211898120191017216417799),(627,8523620443),(661,76473782561664169179316385),(663,1139534415078654100),(676,76472749255711228795732020),(681,37782953708079925550268453),(688,9664471073),(690,633901773896676369315980345541),(691,77077544414117043620905126),(695,1062977070777794724),(698,143617669242663352779558404100),(701,9261364533069216522436),(708,1076488417469587590),(714,1071984270166769830),(716,125906229469331),(724,56631426146377),(754,4612154448320146350157),(768,990891432280555584),(782,77078356079876674463203382),(786,54429382639636),(787,468429892154400841),(841,141574081916102050948702998698756675878916),(842,74357498236005667501957255),(847,1148555906575147156),(850,20605143552882001385753139933828513833),(852,5172633490890096238072543470608551),(858,3505273233905331544084),(867,1153060608667254972),(869,1148536116574019782),(871,631425892895669318738854592576),(882,1153061708313116862),(883,9298185943824139460677),(893,213856219611140),(894,572010484829167686),(895,216055242866692),(896,218254266122244),(897,4612100396326712680468),(898,213858904293420),(899,222652312633348),(900,224851335888900),(901,4280131071041755308100),(904,3252489),(905,3350793),(906,1157564200911634496),(907,1842001388075270148),(908,1293579350414166953962091323382578757912379396),(909,3350799),(911,3252501),(913,3318037),(914,3350805),(915,1157565308946088000),(916,3350811),(917,5838921747),(918,3350817),(920,3219749),(921,3252517),(924,3350821),(925,869277199910748212),(927,3252519),(929,3350823),(930,76473302878739515617616004),(931,77380587606836832189276254),(932,217707194990636),(934,222105241501740),(935,224854020571180),(936,213861052039244),(937,216060075294796),(938,4575224926977527496780),(939,3837283095438514364421),(940,10773389486384832880644),(941,1148557007965823040),(942,4575067281746565644332),(944,3350845),(945,1153060604975915181),(946,486445939729899561),(947,3252549),(948,141574081916102050948702998700406681706517),(949,3318085),(950,77380661308229890700910740),(951,415985333737669005947242717225),(953,3252551),(954,3318087),(955,468427693399646249),(956,222657145061452),(957,218259904036963),(958,217709342736460),(959,224307217989731),(961,222108194734179),(964,31435502751195376564477957),(966,683374336966821087497880387605),(969,1040435979809554582),(972,9335065917328211706016),(973,40136738152465),(974,8486470663287281696936),(976,1153045214430617760),(977,37480722248671019093557292),(979,1044935730206638215),(981,201764276387884),(982,3984965149811403989012),(983,4949474988140540958171541778694204),(984,567040920524285335530618921010),(985,3984965149812410720297),(986,3837377668281373466665),(987,959377234770149510),(1079,463922444504809545),(1080,463924093772251215),(1081,126456051867702),(1082,8523849822),(1083,51682885672982),(1084,4612208495363965493316),(1085,8523595859),(1086,9408852908468268966048),(1087,3837386676579804168214),(1088,463922444504735766),(1089,8523849825),(1090,1071984270166614182),(1091,8523825255),(1092,1153061708313116883),(1093,12483518613),(1094,8254840854),(1095,69825297047574),(1096,51682885427222),(1097,3691421718),(1098,5838921781),(1099,9445881522748330311893),(1100,50583374045204),(1101,1148539965200285846),(1102,572025879938170940),(1103,47834460635191),(1104,3209981195393813356548),(1105,9445872512251077689564),(1106,495453140528439366),(1107,9408979022452780179644),(1108,120960574963893),(1109,9408979022453115945148),(1110,1148557007965921461),(1111,9408852909568585900192),(1112,1040442026653720711),(1113,60480052396080),(1114,999917328266281095),(1115,35062686146501874832449572),(1116,73753182891143743537709225),(1117,74357498236005668642955430),(1118,1040449725517078678),(1119,69827377872990),(1120,30240126828564),(1121,69822476669742844266422359),(1122,572017632124526662),(1123,9003024534998502449353),(1124,8523849838),(1125,9445881522748867313852),(1126,8302003219252859027591),(1127,9408852905719019782279),(1128,1026943867390058592),(1129,9999908916),(1130,1112523260997050516),(1131,106115355779241),(1132,7822288786995836600404),(1133,30240126607365),(1134,30239925592079),(1135,990909029768831124),(1136,4538421516870707871780),(1137,139104663273524),(1138,1143996227424780340),(1139,16845365342),(1140,3320765255823988736044),(1141,968384434159108228),(1142,9335178524913699397813),(1143,9445872513898734166197),(1144,120960709206197),(1145,1148522370866495638),(1146,855784545856962695),(1147,47834460618772),(1148,77078355922228152618000549),(1149,1107989974219931795),(1150,9335065928324669931654),(1151,77380587606836832189685934),(1152,1044947826982305928),(1153,105015844151461),(1154,100617327526020),(1155,810736450055700532),(1156,954851638131720256),(1157,4280113056093489889316),(1158,1153060607592603709),(1159,8523595867),(1160,116010759012502),(1161,1139534415481462938),(1162,1148518522240155798),(1163,522464290582978580),(1164,8523669598),(1165,9335097462319832735908),(1166,5172588911144595985586886911590536),(1167,9076622334266440728708),(1168,69822882570179408582328452),(1169,1153060608667254963),(1170,572014334193713222),(1171,69825901404230),(1172,138542827675701),(1173,69825297309718),(1174,968374537145335958),(1175,12282159236),(1176,1143997327339405366),(1177,563013731874471996),(1178,74357940935342691024781490),(1179,905311496099233937),(1180,88515048603696),(1181,110511657238673),(1182,35738154696721),(1183,8560320698775009566884),(1184,6510092336),(1185,9445881522749001547998),(1186,3320765255821304053764),(1187,31131979875570177766735876),(1188,76171329691790631067287748),(1189,9298226493818341236872),(1190,139100905971886),(1191,522450545815232548),(1192,30226466255621554296102916),(1193,37783211994028203464687652),(1194,572010484829143110),(1195,76473561146694288360972484),(1196,9335097462319832473764),(1197,3691421734),(1198,3984965149814021595204),(1199,75566866777478066511241399),(1200,3837377660034230853670),(1201,454899300049428518),(1202,100617327853740),(1203,122602056810528),(1204,572025879938302044),(1205,743157713747722260),(1206,3726683695789549985833),(1207,8412616123095850721344),(1208,1026920778988101686),(1209,53332488560672),(1210,140204578291884),(1211,562985691106377760),(1212,563017031415767085),(1213,53332622442513),(1214,454914145604223049),(1215,8412616116498780954676),(1216,8412616117598292582454),(1217,4612235521359440683085),(1218,125357748199465),(1219,1098981675453816996),(1220,1040433780048076967),(1221,436889300727308296),(1222,9003042535651304448173),(1223,554006529867948052),(1224,468427692459999300),(1225,495453140528062502),(1226,4612208495363965493268),(1227,4612172464368527114300),(1228,106115557138606),(1229,563013731270418492),(1230,4612208489316181639228),(1231,454910296977907782),(1232,382843355278901268),(1233,1098977826827509908),(1234,109960827248721),(1235,8560320698775009263749),(1236,887272903971323924),(1237,8523595827),(1238,4280081520999218651204),(1239,9445881522749001547966),(1240,30240126844950),(1241,117112082825397),(1242,47833453846550),(1243,68727664844892),(1244,563013731270230067),(1245,1031445275242299525),(1246,8523260544995784310824),(1247,7674566190327676371077),(1248,1108007568553975958),(1249,995364245313847404),(1250,563017031415668781),(1251,110512261300372),(1252,819734301381148721),(1253,76171329511625752231428244),(1254,120960573808661),(1255,1098996520874180756),(1256,10805059644),(1257,8523825239),(1258,4280131071041755045924),(1259,287220224957064504800886964228),(1260,495453140528291910),(1261,4058752127208035762198),(1262,9445602264933125587089),(1263,9445881489759759761553),(1264,287220224957064504802296365062),(1265,69827176489054),(1266,139650863194285),(1267,1148549312122667180),(1268,77380070868302693309612176),(1269,9076811512392852299974),(1270,572013782424223761),(1271,1040455223679312073),(1272,118210789040275),(1273,77077322904565522776719508),(1274,9408965501208202059959),(1275,454910297112084500),(1276,68916151280401209981665300),(1277,495453140528439334),(1278,9003038032051945513128),(1279,1107994922022486151),(1280,99515734925349),(1281,633901470742785174533928779980),(1282,139654017376430),(1283,3837386685925653004295),(1284,8781695141208258961583),(1285,73752887617113034063003796),(1286,11208491143),(1287,1098977826827403397),(1288,8523849815),(1289,69825968529478),(1290,9445746396615486808224),(1291,9445872500153832251552),(1292,74357424264358147099336872),(1293,68727664844860),(1294,9076870067985174544455),(1295,9076838540034976899143),(1296,4612208493165546078244),(1298,70428452356703584127434902),(1299,10738647173),(1300,117107921231941),(1301,468414497984487432),(1302,563005482785480745),(1303,9445602264932722991264),(1305,1040435979809603759),(1306,3800484190580187258921),(1307,69827377725500),(1308,4990022472863264745527480802885670),(1309,9445602263833748177041),(1310,1148524020133937318),(1311,40545916528978668292919869428718125092),(1312,103366240837765),(1313,9076843046387409870919),(1314,103366240018453),(1315,126457260343401),(1316,105014636109975),(1317,463918595878494230),(1318,9076843046387410083975),(1319,5838921766),(1320,69827377815646),(1321,609138439011874827515152629926),(1322,69824827531286),(1323,124807187701924),(1324,124806717800596),(1325,9445809432165856174240),(1326,118211795779765),(1327,77380661420849018577494191),(1328,9445872500153832145056),(1329,1148541614467629206),(1330,3837283095438514528273),(1331,59378527240209),(1332,77380329122715877623849120),(1333,1040432131183132807),(1334,1135012671898640556),(1336,1108016912255041711),(1337,9445881522744773197999),(1338,1107986125795221654),(1339,1040435979809628310),(1340,109407715909714),(1341,628947897897755379059177734292),(1342,8560329696077853819015),(1343,1148541614467727510),(1344,117659959222405),(1345,69826236964912),(1346,9445602261084432236694),(1347,1148518522441531542),(1348,56631627399206),(1349,1148524020133961878),(1350,77380661434358717478248596),(1351,7859218307238809895077),(1352,959377233696587923),(1353,954842291477291049),(1354,532369531816794499237045960839),(1355,9445872500154369015956),(1356,1153045214430232671),(1357,139101174472878),(1358,5838921778),(1359,59380607868999),(1360,9002970490149545255045),(1361,62871559093858647918919702),(1362,37782953658532082641051652),(1363,77380587570812985120686244),(1364,963869838073323654),(1365,125355601207437),(1366,8560329705973257527462),(1367,8560329705973257527465),(1368,140202833862860),(1369,77380587633871627382128813),(1370,77380587633871626778149068),(1371,864796143695265936),(1372,8523422693281852891271),(1373,32989040254996),(1374,1148518522240204950),(1375,1148522370866495623),(1376,15302557813),(1377,8486403092793753395252),(1378,633902378470275642222282490038),(1379,14647138180724011745284),(1380,222657480679500),(1381,1035926878865449012),(1382,9371972920119111884869),(1383,4362338321),(1384,100615448576132),(1385,959366238378991749),(1386,1139511323186765957),(1387,125356406022196),(1388,139653278580841),(1389,125356540239926),(1390,15302459497),(1391,1026937276695650388),(1392,138553766936681),(1393,125358553505876),(1394,98964435640381),(1395,7785350250756039655556),(1396,16913301621),(1397,990909028157669508),(1398,15302295669),(1399,5192923331761572835450359744471250),(1400,9408979013657022865618),(1401,454896551270432809),(1402,9445602261084499468448),(1403,604169449632423212874912669778),(1404,9003002017000365129797),(1405,7047444454062500708488),(1406,1098981675319574661),(1407,77380587534764394274947232),(1408,4612172464368527310884),(1409,3136320334185749331972),(1410,468427692459982856),(1411,53332018831392),(1412,6678284360168126455881),(1413,130307430383781),(1414,130307430523045),(1415,9076766473646993752159),(1416,382843355748802580),(1417,9445881522749001416894),(1418,76472970819353782246613160),(1419,106115355779217),(1420,69825498677280),(1421,224306882363473),(1422,495453140394049613),(1423,1130538760830238870),(1424,463926292258414633),(1425,53332488708128),(1426,35738154770464),(1427,522468140417458196),(1428,3691167763),(1429,53332421550112),(1430,1837521980455821344),(1431,522470889196527684),(1434,9445881522747390746814),(1436,130307430523052),(1437,617050326775963684),(1438,1026918033095172228),(1439,4949494795785780156669271110729876),(1440,3837386691973973729321),(1441,8523726945),(1442,77380587633871627382005948),(1443,1148536116574019785),(1444,1139527817807634633),(1445,8254840870),(1446,247725470047715335),(1448,68010268644528307246350356),(1449,106115691372716),(1450,8523620411),(1451,633901768398830479986183807017),(1452,68726255534148),(1453,69827377799228),(1454,2535588435190407477954652789964841),(1455,4612154448320481894436),(1456,53331683303456),(1457,1837521980321554464),(1458,4501528025423478743095),(1459,563013731270230075),(1460,468430992672415785),(1461,69827176046639),(1462,69825296998447),(1463,9408979022453853921468),(1464,69822679752751),(1465,35062833733974056664997893),(1466,1040453574143418569),(1467,1098981675453816980),(1468,1139542110049312935),(1469,468430990793433129),(1470,30239858483222),(1471,4501528025423478759483),(1472,48851481854698355088701521834906279942),(1474,563013731270271035),(1475,468430992672219143),(1476,31435871794148946349441060),(1477,4280131071041889673252),(1478,59380540940324),(1479,3837386691975785865248),(1481,1139516820879220884),(1482,4280131071041889673284),(1485,1139516820879220900),(1486,4280113054993441464356),(1487,77380587498735597255950484),(1488,8523595835),(1489,35062686146509021792321613),(1490,134702322122836),(1491,9076870067985376272585),(1492,9445872513900345000045),(1493,4685909891720273322016),(1494,108312969494662),(1495,68723839295520),(1496,468396903785209861),(1497,631425591586592153365460287678),(1498,1040449725718405270),(1499,968378385771700374),(1500,743151116342337544),(1501,8523726907),(1502,76171329655755785862004884),(1504,68725181653069),(1505,68723839180832),(1506,68725584339004),(1507,1819489987478298665),(1509,67793163373464086426130702044970409990),(1510,3837386668332527419400),(1511,67103315764164038528655398),(1512,8560329699926614810760),(1513,73752887671172173986431108),(1514,1026937826452086931),(1515,9002993009801110864020),(1516,16040058974),(1517,121502545199136),(1518,77078245480477032680317118),(1519,7822068058931142991945),(1520,1130537659036631188),(1521,609136625549340423124380074134),(1522,9297978721614351212598),(1523,981902929958609095),(1524,117110136283270),(1525,968391031363379333),(1526,563013732344234075),(1527,562985690770808864),(1528,70126110207819738898301060),(1529,70125962606845551457730696),(1530,1044949476249747589),(1531,70126110207823587592184006),(1532,9002970490152766840979),(1533,77380661420849021262217422),(1534,77380661434351023514378446),(1535,7674750867053080666247),(1536,999917328064241702),(1537,1040453574142902404),(1538,139654017458350),(1539,3837359659931050475552),(1540,3837386693622905561120),(1541,1067478469435760772),(1542,53331616145440),(1543,463901001544548359),(1544,468430992672694351),(1545,9076667379610442653865),(1546,140202431144134),(1547,5922750837791199965689772211765252),(1548,4612235521360849805365),(1549,1076486768202145926),(1550,53332488675360),(1551,553999385324347465),(1552,9445746397715132653728),(1553,122607224676495),(1554,110510717608068),(1555,2089311044680134223620899460161575),(1556,110513066606725),(1557,9335065917328211574932),(1558,9445881522748464226476),(1559,14966317178),(1560,4300366066397728991312269945208964),(1561,4612154448318535573557),(1562,563007134804508732),(1563,4612154448319676489788),(1564,118209782218900),(1565,3837377677628094857224),(1566,609136020865038158979241525385),(1567,74357461319984126635270238),(1568,1107986125593673863),(1569,1108007568553951415),(1570,125355600715816),(1571,83019436843090),(1572,9408979023553499766974),(1573,53332622778400),(1574,99516540919941),(1575,118210789040294),(1576,4612154448320481591313),(1577,1035950523265114246),(1578,1842018980395655174),(1579,53332153114679),(1580,51682885673015),(1581,463926291520200745),(1582,10738630791),(1583,1157533419083047045),(1584,73753035317174659844440212),(1585,83019436843093),(1587,8412674664949647474820),(1588,73752887527039391577047172),(1589,81919790997589),(1591,38386863166022134415327276),(1592,69825498521632),(1593,53332488675408),(1594,959370086871089300),(1595,572025878663045180),(1596,53332622934089),(1597,53332153073729),(1598,720658413684662405),(1599,1108003720128938134),(1600,74357424264358147099312296),(1601,572008835561693263),(1602,1098999269653364805),(1603,9445881505702342967468),(1604,9003042553245503996105),(1605,968391031162069127),(1606,522476937315917860),(1607,1098999269653364869),(1608,8449631216137508806790),(1609,9002898420463094104198),(1610,66498779337639292866560134),(1611,4501528025423478710325),(1612,6510329873),(1613,43985364631620),(1614,10133889077),(1615,9408884439714182586569),(1616,1031427680908943508),(1617,4280086022948169146423),(1618,8781695141208057897161),(1619,8449545644995674964101),(1620,1040449725517054102),(1621,70126147096801536703266948),(1622,110512261218452),(1623,604186376475677435718452682900),(1624,1031441426750709908),(1625,1148557008569901229),(1626,1139534415078768788),(1627,9445746397715132317841),(1628,1108003719927685270),(1630,761196308023378065),(1631,1098995421161300116),(1632,1148544913002610895),(1633,53332622934081),(1634,35736879628305),(1635,1013427027905642644),(1636,1108007568553951367),(1637,42540427936266684414502681602747048084),(1638,69827377766487),(1639,562982942461566996),(1640,57179973738535),(1641,1139528917520589001),(1642,12684845202),(1643,8560329692229227577479),(1644,1148541615004565708),(1645,138003609215111),(1646,1139534415682830529),(1647,532497),(1648,1031448024156020871),(1649,8523849831),(1650,1031445275242733716),(1651,1031445275242733749),(1652,118209647952019),(1653,77379812613877415105822880),(1654,123709488226439),(1655,76171071275208273185276037),(1656,125908377215123),(1657,9003056070092773687460),(1658,9445602263832808652945),(1659,9408852908469007302810),(1660,1153061706366836926),(1661,1153060607123661005),(1662,936859236700815493),(1663,1153045214564843713),(1664,495453138514878481),(1665,138554371571901),(1666,1108007568822427783),(1667,9335097462319832506541),(1668,495453138984640553),(1669,4612208471721847963684),(1670,127008023060627),(1671,1062977070777794597),(1672,7933032307332180639879),(1673,609136020754357694537387278470),(1674,1035883445471485990),(1675,4612208489316181753924),(1676,83016819294246),(1677,6510092348),(1678,1108007568822427798),(1679,8560329682331811217544),(1680,110511657238663),(1681,110513200824455),(1682,626473226745130336671731679280),(1683,9076667379610442629270),(1684,752158319288533062),(1685,1148524020133838998),(1686,1139534415078768836),(1687,1148557009039925461),(1688,1040432131183288470),(1689,117110136520868),(1690,13221675141),(1691,9445872506202152755387),(1692,118209782030471),(1693,1144037465621381325),(1694,122060220833975),(1695,1013430876397371487),(1696,1031424932129833108),(1697,563007134804648013),(1698,110512261300374),(1699,30829748465705265861550086),(1700,1031424932129874068),(1701,3800452665381587591190),(1702,12147925126),(1703,139654017433777),(1704,1031427681311695017),(1705,1040435979809603750),(1706,47834460635158),(1707,125359158239381),(1708,9408911461862038323398),(1709,1837528577726980174),(1710,604186074354943536044875022504),(1711,1040457421293019305),(1712,123709689569481),(1713,77380587633871626241040558),(1714,792726454291046533),(1715,53332622778385),(1716,7383104136294711827751480903393321),(1717,122060220711095),(1718,4612208486565254938669),(1719,16040902799),(1720,391858251249369095),(1722,53332153016352),(1723,8523538454),(1724,125906229543045),(1725,6973648475517619568776),(1726,1148541614467629239),(1727,12684107808),(1728,563007134804705316),(1729,631424986976139899957829845014),(1730,69824827506710),(1731,968374535937245319),(1732,1139534415213011125),(1733,1098994319703179412),(1734,47832447229990),(1735,5192923331761572794916313897599148),(1736,9335097462319832539309),(1737,8560104498502420471974),(1738,1153061705090981983),(1739,1067469673342738564),(1740,563003286044188745),(1741,1031430430090764457),(1743,761196308023378055),(1744,824251651279978631),(1745,92919471177861),(1746,121502545141792),(1747,74357498236005667703169159),(1749,1107989974488637606),(1750,1040457420286271559),(1751,1153027620231053457),(1752,905316444572663956),(1753,123315119510587745189404743),(1754,37480131907821365780660300),(1755,114905475432480),(1756,1148557009173881015),(1757,130307430383793),(1758,1044945627622998087),(1759,1139534415213011092),(1760,81917307691044),(1761,122602056654880),(1762,60480052568102),(1763,1031445275242807497),(1764,68725651431484),(1765,70126110207819738898407560),(1766,126459138875433),(1767,454893802491289620),(1768,9334921796642577686697),(1769,1837521980522930254),(1771,4685905391969339351060),(1772,32988906012692),(1773,56628540252201),(1774,4280099517803394138117),(1775,9408979023553500029150),(1776,463901001544704022),(1777,1153060606586691772),(1778,2048763556029139360751868812107782),(1779,33539064520742),(1780,92918531563652),(1781,4058752127208774099017),(1782,4058752127208975425609),(1783,40545916528959928319303275651009159238),(1784,77078356151936474907336882),(1785,54432000286740),(1786,118207634522244),(1787,14429642884),(1788,116560313360519),(1789,121502545084448),(1790,4280113054993777008708),(1791,9003002017000365400198),(1793,170160459294859547969547302448268228739076),(1794,47832447107091),(1795,13503584176538181550119),(1796,234198726703366148),(1797,468400752277233669),(1798,118209648001171),(1799,123708011348104),(1800,8818336396986193051784),(1801,139652338819167),(1802,307042379040186887255003611212),(1803,122060220457095),(1804,8523538487),(1805,122060220211335),(1806,959376683940782227),(1807,2353017036080758040749745209983012),(1808,69826371084375),(1809,69826370789398),(1810,30830486416546749686530052),(1811,38386900045993434027507756),(1812,123709689569425),(1813,77380587633871626845257901),(1814,53332622811168),(1815,240187571441019956135555612716),(1816,1044935730676441223),(1817,30829305680793252013326340),(1818,191870819483724),(1819,1144037465621504206),(1820,3837386691974174916615),(1822,963880277930328145),(1823,9076870067985376010409),(1824,8412679160296561352741),(1825,792726454291169425),(1826,27203967239144242988359686),(1828,30224768984008543076139012),(1829,468410098126069765),(1830,495453140125556784),(1831,92919471194247),(1832,4058752127205888040982),(1833,122060220588179),(1834,4280099517803394310164),(1835,1044931881915957381),(1836,1153045214430625985),(1837,8781690621112601616550),(1838,71939646596761015184359593),(1839,118211661512887),(1840,2353007120167293719528285115924486),(1841,58337533764411983830040709),(1842,572024230133956687),(1843,572004986935435337),(1845,105565801316527),(1846,234199826416320516),(1848,9408695262137929769110),(1849,77078245480485829779841196),(1850,130305819279501),(1851,222854899623056136557652131844),(1852,120960574890117),(1853,1022421581635739802),(1854,9076870068535266394151),(1855,1071983720276615337),(1856,4612208489316181753876),(1857,963883583378350217),(1858,3837377660034230853640),(1859,117111143178419),(1860,30830929165428868883472390),(1861,1108003718115508390),(1862,3837386668332997222408),(1863,10738622600),(1864,53332488618001),(1865,9076901588234025877654),(1866,37782953658532082909397038),(1867,1013427027099844741),(1868,1013427027637182597),(1869,117108726890629),(1870,70428452293635046798360720),(1871,14966317181),(1872,423386199232012307),(1873,9408979019154983493822),(1874,3837251556495415623697),(1875,106112939597960),(1876,118211795378312),(1877,118209782218888),(1878,51682885550135),(1879,69825297309751),(1880,69825297047590),(1881,1139534415213011140),(1882,1139534415213011077),(1883,9076798001592157913238),(1884,53332622778433),(1885,3394583752918373408805),(1888,1107989974220185766),(1889,4685941425714160394281),(1890,12013199415),(1891,4280113054993776877613),(1892,118210252169382),(1893,1842007985816510510),(1894,1108020211259728038),(1895,31131795439656287464644612),(1896,31435871794169839217975337),(1898,161082346160172),(1899,563013732344225877),(1900,122604069773350),(1902,423364206113587226),(1903,1035941177416278183),(1904,33551491928951996283306028),(1905,4280131070491999248425),(1906,563006585048571945),(1907,572025879938302012),(1908,572010485164728393),(1909,4021845121114304888878),(1910,87970997739655),(1911,1035941177416278159),(1912,810742502202318997),(1913,563003286044237904),(1914,563013729055580196),(1915,1135012667737227328),(1916,35062686146509021791985669),(1917,35062686146509020650971141),(1918,69827377864785),(1919,4501528025423478710291),(1920,8302034753246343725201),(1921,14646962515047495122948),(1922,143617668984422448746939432964),(1923,4362567721),(1924,563013732344258651),(1925,563013732343963701),(1926,1783495278876639276),(1927,563006585048834121),(1928,4362567725),(1929,8389140525),(1930,60480119504941),(1931,108307734503444),(1932,549472143847890970),(1933,436895898468458528),(1934,1842011282874712068),(1935,30829748429675369062522886),(1939,563017029469773901),(1940,720658413684662407),(1941,990909025943101573),(1943,52231164887063),(1944,68723839246377),(1945,6510092329),(1946,554003234286264358),(1947,33551012273072582468943916),(1948,16624648665753843553943556),(1949,6308945975),(1950,6510272567),(1951,117108055801989),(1953,4279937392065435312169),(1954,792726454290939941),(1955,3726625148993387438100),(1956,905332389907071057),(1957,468418345805676589),(1958,9335115478367811158180),(1959,14647097629632178044934),(1961,807168341448865030987638505513),(1966,468412298760101893),(1967,9408979023552627589310),(1970,1567320846489067599),(1971,14610258207224705490976),(1972,2089311044680208033113542966165508),(1973,139100905971776),(1975,727940178934492589958258294790),(1976,1751952487889862727),(1978,626471413061253009550160543838),(1979,563013732343971899),(1980,400220582430492951235215441899464352120836),(1981,1148518522441482390),(1982,9334921795540850835510),(1983,9445602264933595349041),(1985,563013732344012859),(1986,66498041341771702936240182),(1989,217707195015209),(1990,6752310062980900307046),(1991,4575080794195117875246),(1993,1139534413736353968),(1994,141574580478012516496840492885108947304454),(1995,123315119636700629517918293),(1999,292763115857453076),(2001,831924723608170158330560782377),(2002,4685995463959604658196),(2003,99515802632324),(2004,8560329690577946796126),(2005,8264961052936927633493),(2008,1837538473264382023),(2009,1783494178157273166),(2010,38387969997692003781541959),(2012,8523595823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1864301822f0c41 0x3a24351839d0e43 0x3de405d84870c6e 0x1de43d48e091cda) (w 0x4c00c8f6e8e6b 0x1ccc39f877b0e6a 0x73c28084ff1f66 0x29c233849f098e)) (q (w 0xf432f8449077a 0x2662053c1a70006 0x5043b6832f0432 0x1da239ac6e50dde) (w 0x29c0d38003007a 0xf3c5ae474b8892 0x1ddc352874b07ae 0xf405384650006))) (q (q (w 0x2d921e7c65f034e 0x8ec705474b8d1a 0x1da439580d48ed3 0x1e340bc874b0e9a) (w 0x3ecc564871f0ef6 0xf427f86a5098e 0x29c1e784670eee 0x69c001865f0892)) (q (w 0x292c05b80d4814f 0x6c1e189510e4a 0xbe45348c80879f 0x1f82352c26b0cfe) (w 0x27cc39a47698282 0x1f8437787690e6b 0x28623c0c7d90fd2 0xbe413d832f0c9e)))) (q (q (q (w 0x241c40986ef0cfe 0x1e0440588011006 0xc271803d0a02 0x29c2bb80cf034e) (w 0x2ec4704478f8eee 0x1e3c0c08e05140e 0x29e05381a7007a 0x1f5a3c7c4c31131)) (q (w 0x1cec06f80d915a2 0x138c01e87d50f02 0x1e3c3ec81a70006 0x3e54744473b814e) (w 0xc2248347011a 0x121c39581a7007a 0x129423580f509fe 0x11a426381a70006))) (q (q (w 0x29c224865f0e76 0x29c0d380030736 0x29e0d380030a02 0xa1cdc0f31cd9) (w 0x29c233803d0946 0x128e32f8449034e 0x35e44e58abf001d 0x1f8c3f4826b0cee)) (q (w 0x15f43c1473b8fae 0x2f1c0ad86370362 0x3c1c16682d50d4e 0xfec7d987790e66) (w 0x382473680bb090e 0x29c01e865f0892 0x131c0d38003093e 0x131c0e78e4b02b7))))) (q (q (q (q (w 0xc22484a3093e 0x73e05381a7007a 0x6c527872b1e71 0x197c22484a388ce) (w 0x15f60e781a7007a 0x56c399c17f149d 0x29c725857d039e 0xae438c848682b7)) (q (w 0x1cdc3a080ed0ece 0x2b24349877d0786 0xf4783834709fe 0x1e3c00184a508d6) (w 0x197c0ad8469098e 0x73e0d380a70892 0x197c0ad8f5d08d5 0x1ad40e78449014e))) (q (q (w 0x29e0d3800302b6 0x112432f84a308d1 0x29c1de815b807a 0x381c70a41cf834e) (w 0xae63bc87a90302 0x1e3423583470365 0x13046e987250572 0x13b427281cf0a36)) (q (w 0x29c1de876f09d6 0xf4001865f0892 0xdc24340a7834e 0x280435b41b3836a) (w 0xb620e7c5d91602 0x2e2447442b99d8e 0x309c5c44347984e 0xfec1a38e88877b)))) (q (q (q (w 0x179c14d8e6d090e 0x1ac435b868d0ab2 0x69c01e8003178a 0x119c1a1897d1a86) (w 0xd1e053865f0892 0x151c31b868d0571 0x35400280bb1d12 0xe6c38f8761090e)) (q (w 0x38221cdc77d0786 0x154414d86370176 0x128e2538f090ab2 0xd1c25184ff0735) (w 0x350c0d38003007a 0x1124233834312fa 0xe6e44c80a70cbe 0xe6c2328c35014d))) (q (q (w 0x4ec047812c894b 0x274051812c811f 0x23c5328061036a 0x1cb416c81d31702) (w 0x3a2438d87430ec2 0x2e424383fb1796 0x127c2248005016e 0x151c31984c70006)) (q (w 0x1aac2b1814b0ab6 0xf41cd84c308ca 0x23e053865f034e 0x35438e84ff0ea1) (w 0x12943558b73011e 0x131c001849f0cbe 0xe6c0d3803d014e 0x6c410788c8811f)))))) (q (q (q (q (q (w 0x188204ec68916d6 0x3dba051c1b5073a 0x4c00c8ef90a8e 0x1d32096c0d50002) (w 0x179c31b8267077a 0x4ee2a3855d0d46 0x74e0be85f913f5 0x23a43468b7f1eed)) (q (w 0x4ec0a5855903a6 0x3b42438e890a8e 0x13fc002849f0ef2 0x11ac19c84c70006) (w 0x69c1cd8449011e 0x1c820e9c0a70cbe 0x15642438f531f46 0x1e140c1829b01e6))) (q (q (w 0x1d443b987010f52 0xd0c224877d0ef2 0x74c27f80a70672 0x11ac2638003093e) (w 0xe6c2618449011e 0x4ea0e9c65f034e 0xae424386af0ab2 0x151c31b8267017a)) (q (w 0x19412281b084cf 0x155404e8f6f031a 0x3a2424380bd0c6e 0x1de4344800504ce) (w 0x1abc1598268813b 0xa6c2aa85590c6e 0x1c4c3b0809d0e12 0x13f43448f970e86)))) (q (q (q (w 0x11ac1a1833903a6 0xe6c24f84c7011e 0xf4001865f0892 0x6d2047c0a7034e) (w 0x1c445e3823100ca 0x309c3be877911d2 0x121c1fd80659d12 0x6ca04ec005016e)) (q (w 0x1c145e383fb02f6 0x382438e87230ea2 0xb54251809d01aa 0x119c5c283470686) (w 0x197c224889912fa 0x29c6a1803d0006 0x3e0c032409d834e 0x3a2409d814b0ab2))) (q (q (w 0x127c3bc80ed090e 0x197c22484ff000a 0x2740d38d430006 0x29c19c8343011e) (w 0x3d4c7c18bc680cb 0x60c14d84870ab2 0x1de43b9870101e6 0xce403284ff0efa)) (q (w 0x350c32f84490686 0x23c04e849f014e 0x156a032c1a70006 0x2f62a3813b0aa6) (w 0x1aac18582bb178d 0xfec3bc85630d46 0x6ac051413b893e 0x6d4703861a8147))))) (q (q (q (q (w 0x265c1668bc70146 0x2f4744813b0aa6 0x121c1fd87790f52 0x1405b80bb0172) (w 0x1cfc09640a3893e 0x11ac05182790e3e 0xf432f844900ca 0x23c04e80a71a86)) (q (w 0xc28081a70006 0x13e47444065834e 0x147028181011f 0x29c032897d1a86) (w 0x69c00183fb0892 0x38240bf82a2813b 0xd0c4508487013a 0x197c224846908ce))) (q (q (w 0x29c03281a7007a 0x28e3958064813b 0x28c0d382b70005 0x1ccc0538343013a) (w 0x2a7403240b980ca 0x29c05c855f0c66 0x3dc438e40bb8cbe 0x6445080d5090e)) (q (w 0x28c05c846b0176 0x197c224809d093e 0x350c0d3803d0006 0x2a72032c0a700ca) (w 0x3df42a4409d8c66 0x13bc28087d90fce 0x197c2248469019e 0x69c00184e3007a)))) (q (q (q (w 0xfec04740a380ca 0x3bc70284870302 0x1df2002c449000a 0x23e19f84ff09f2) (w 0x1404787330e01 0x25f4233833f0686 0x28c05384490cbe 0x20b2002c1a70006)) (q (w 0x1524408408f8412 0x1425c84e30c02 0x69c001803d00ca 0x28e0d380030a02) (w 0x138c58a88af10d9 0x50405380030a9e 0x1425c8777011e 0x2e60d3803d00ca))) (q (q (w 0x138c05c8cdd1021 0x12e43bb808f0006 0x69c01e8065000a 0x2e8c77c8f688173) (w 0x11242a38b210306 0x20d205dc0a70cbe 0x2e440188330d9e 0x194271803d011e)) (q (w 0x28c05d87770972 0x69c0018005093e 0x160d380030a02 0x17ba051c0650fcd) (w 0x87429c86c10876 0x2e633986eb0d2e 0xa447398a711299 0x9ac33f86971346))))))) (q (q (q (q (q (q (w 0x2ee339881d10c2 0x1f5c13589a3190d 0x33c00184e30dd6 0x69c224865f08d2) (w 0x138c05d87e90ce6 0x11a406787770006 0x28c32f8449034e 0x35620e8d08817b)) (q (w 0x69c01e80bd0fa9 0x2f60d380030a02 0x151c2ad80b91301 0x175c562867b1042) (w 0x1a5c45586c105c6 0x138c32f88250dd6 0x19cc25c83070a9e 0x1bac10e8c86825b))) (q (q (w 0x1f8409687e904d6 0x12e400280a70146 0xc2718777017a 0x35429c40a3834e) (w 0x1bac33f8ddf0be6 0x202c40888011026 0x194271803d0146 0x2f425c8777000a)) (q (w 0xc28081a70006 0x2745d14005834e 0x29c32f84490eaa 0x127c002877700ca) (w 0x56a01ec1a70006 0xf2002c005034e 0x69c001800509fe 0x1612e8d708007)))) (q (q (q (w 0x271c01ec97d1085 0xc3ff8449019e 0x197c0e740659132 0x50439a409d819e) (w 0x27442f80a38dde 0xb9417a409d819e 0x2f61978331014f 0x266406ac2f50655)) (q (w 0x2f605e8249049e 0x1f4a04ec09d1131 0x13bc3b4412d8006 0x1adc13e897e8277) (w 0x271c2ec8b0112ba 0x22642a7865f019e 0x25f4420413b8276 0x50423480cf138e))) (q (q (w 0x197c224813b10be 0x13bc271809d025a 0x21840a08064813b 0x1963ec84ef013a) (w 0x266204ec67718c1 0x93c17a413b831e 0x1eba0adc32b0662 0x296416484670666)) (q (w 0x217c0b286771942 0x197c22484ef10b6 0x28e27180cf0146 0x1bbc17c88951039) (w 0x1adc164815b064e 0x4bc2548aa50452 0x34c32f844908ce 0x119a0bdc4f909fe))))) (q (q (q (q (w 0x5ec4e38841025e 0x197c22484ff09f2 0x28c27787690faa 0x28e09680cf00ca) (w 0x328452c82c90f5d 0x204a097c1650cee 0x271c421812f0472 0xccc27788610282)) (q (w 0x28c436886708ce 0x19432f8449019e 0x1963ec8899025a 0xa4447c826d11ad) (w 0x28e33982e7051a 0xcba0bdc2e111ad 0xba417082f511ae 0x1da40adc6ed02b6))) (q (q (w 0x6360a0815a8307 0x19427781830259 0x366c34d8d8e80cb 0x9243b188d711fe) (w 0x60e33982e70f32 0xcc419582f311ad 0x2a6c46b8af48367 0x1fa20e9c1b305c2)) (q (w 0x59c0e4406580ca 0x99e3398a8c8413 0x9a6324826d1589 0x2352032c0650fb1) (w 0xb4c35b42798c72 0xae64008823056f 0x4be411812f103d 0x21040b285cd0139)))) (q (q (q (w 0x18bc140409d90ca 0x1fb40e7812e85b3 0xccc44c80cf0006 0xd1e32f844908ce) (w 0xa8a1cdc0790f85 0x121c3958e090086 0x9d41a3839d9142 0x197c22484670036)) (q (w 0x3c7424343479132 0xf0c07a8a4f0e56 0x208c1dec4ff09f2 0x1124233801b068e) (w 0x2a721a3c8990cbe 0x128e32f89830c5e 0xccc067812f013a 0x11242338335067e))) (q (q (w 0x128c3f6409d8cbe 0xc1a3809d0ffa 0x1724679409d9132 0x16042e48820825f) (w 0x207c1fd84010ade 0xa040a38559041a 0x1ac45e2862f0c56 0x200415c82d30bae)) (q (w 0xccc23480030fda 0x1124032809d08ce 0x156473043478cbe 0xadc1698d6d0502) (w 0x11a4068800504ba 0xe7432f844908ce 0x119c00d8003068e 0x19432f844908d2)))))) (q (q (q (q (q (w 0xf5c25182b8868f 0x19404e8467068e 0x1d3215cc65f0892 0x20421a3c2cb05a2) (w 0x27415c8823112a 0x226406781ce813b 0x2d439d42b98cbe 0x13fc3be84cb0e02)) (q (w 0x33c14c83070572 0x197c22484670036 0x2d604e80651132 0xb2414886770fc5) (w 0x2d419f83d70d6e 0x11242338899019e 0x13e404e826b0cbe 0xae616c86b0816b))) (q (q (w 0xb6632f8ae51265 0x1fec2e383a70fe1 0x121c2c0856f006e 0xfec1fb8401028e) (w 0x18bc315820d0502 0xf5c3588bc503da 0x1fe415b82d30bae 0x2d416c83330fd6)) (q (w 0x226432f844908ce 0x203a1cec00300ca 0x2dc1e784871b5a 0x11243be84cb0e02) (w 0x1ada1e7c80d0036 0x13e41e783d715ca 0x119c05a82d909fe 0x19444c865f0892)))) (q (q (q (w 0x20204ec09d073a 0x121c39b80370ed6 0xa041fd83f702b2 0x7b4317820d1ada) (w 0xb4c1eb86b1178a 0x2d416c809d056e 0x112444c84670036 0x1f9c03280030cbe)) (q (w 0x11241de87ec806f 0x3a455140818006 0x271c05c81150a66 0x2ec412898100fa) (w 0xef404ec3330892 0xdc2718449019e 0xcfc1a1808109de 0x112423388990a9e))) (q (q (w 0x9a414940818cbe 0x31ac05ac1650ce6 0x1fb440e881f0dd6 0x2e61838003104a) (w 0x2d452c86bb0ae5 0x83633981651942 0xa4a16cc3070fc6 0xb6443381651d8a)) (q (w 0x33c33984e3025a 0x2e423484670666 0x197c22484ef0102 0x20601b806509c6) (w 0x1fdc3758af7190d 0xc32f84490ffe 0x99a05cc26b0ce6 0x31ac14c80bb0dd6))))) (q (q (q (q (w 0x119c5058acc8177 0x9ac32f84491a92 0x2b5405d893118d6 0x20414c84ef0172) (w 0x1f5401b84e30ce6 0x20656787b8806f 0x1f6a05cc131027e 0x8e405c87d3138e)) (q (w 0x33c23380370fc2 0x197c22484ef1132 0x186a01bc0650006 0x1d32032c30b0d56) (w 0x2b24186823105aa 0x1f8205dc133098e 0x2ebc05d423989de 0x50409f87d90f72))) (q (q (w 0x2df403242678262 0xc1b58e070316 0x10c01b8fb30e7e 0x1bbc05e40659aaa) (w 0x19478087da85b3 0x2a7413180bb0f72 0x99c16c87d9149e 0x1ea43eb80f5025a)) (q (w 0x12e427184c71592 0x19611c84ff006e 0x70c1e5821519f1 0x2ee67b819107c6) (w 0xa24445800f0a72 0x99e06c80df021a 0x207c04e81471215 0x1fb432f80b50526)))) (q (q (q (w 0x19ec41082690006 0x19cc45582e3158a 0x1bac27180370972 0x14fc03480ba813b) (w 0xa24133800f023a 0x191c04e80d901be 0x1b04171894d158a 0x1a5c33986eb1156)) (q (w 0xc3f688231f0a 0x13bc01b84b909c6 0x1f6204ec0650472 0x4c40a0813f0102) (w 0x2d63ad87e68103 0xd74420820d1079 0x2e8c00889c70752 0x18cc70480cf0026))) (q (q (w 0x1cac23584870086 0x2d41838a4f153a 0x1d541e683d107aa 0x12e432f844908be) (w 0x1bac29e40b581ea 0x4b404080b48177 0x13fc11c8065013a 0x13bc01b849f09c6)) (q (w 0x2060748d5480cb 0x57404ecd7b0519 0x2454154810b05fa 0x45205ac67f04d6) (w 0x1f6c374807d054a 0x2a244fd836b0be6 0x2d40bb81970fca 0x19fc6a4869f0fc6)))))))) (q (q (q (q (q (q (q (w 0x8360ca8914816b 0x36406f8109001e 0x2d61358141016a 0x3c0ae80730139) (w 0x245415480f905fa 0x345204ec67f04d6 0x1f6c04e8177032e 0x35244e38da10fc6)) (q (w 0x3c07e820c813b 0x2d404e80d901be 0x19413584e3025a 0x2b0a032c7d50472) (w 0xc3204ec3631abe 0x3f447a40b585a6 0x9a60a087d884cf 0x25d2144cd45104d))) (q (q (w 0x9ec19782f1049e 0x1f6437782f90366 0x138c03282750d42 0x9a400187d70fa6) (w 0x2ec3f341b38472 0x138c13481b30177 0x6ce11c80370972 0x1c5a1cec1330169)) (q (w 0x7b423582830676 0xf0c32f844907b2 0x3c043f843bd89fe 0x357c41e43cf8f76) (w 0xd8c1b9883f1866 0x7b44e380f3090e 0xf3c22480cf08ca 0xe7426382d3077a)))) (q (q (q (w 0xc27184b9093e 0x1ee42208b5083db 0x7b41de839d0fb6 0x138c22484c705a6) (w 0x2ec3eb80b9093e 0x12e427181b30172 0xde11c8065006e 0x2ee40a815b1045)) (q (w 0xde0328895006d 0x19633b8165130d 0xf7201bc0370fd1 0x1b7a0d9c65f0672) (w 0xe5420781ed8822 0xdce09881128473 0xef644c80cf0a4a 0x2c4c4d784150a25))) (q (q (w 0xf6617e8e70879f 0xef643b80e90779 0x4f429384310f71 0x1f9c0ad84018262) (w 0x130c3ec80030fa6 0x18da251c037077a 0x27e3848555013e 0xf741b281b31bc9)) (q (w 0x6ce261865f0892 0xa141418ddd013d 0x5744c3409f88d6 0x1f54543867305d6) (w 0x3a43f387d30fae 0x130c43b800301ea 0xbae01b84a31986 0x46c76e85f90b05))))) (q (q (q (q (w 0x9fc12f82d111d2 0x11ac00e82850c4a 0x1c04744872918aa 0x3b47b383f51636) (w 0x120c020813718f6 0x12ec43b84490cbe 0x1040d98cc30982 0xbac224848310ee)) (q (w 0x46e01b84a31986 0x34c43ed836b0fc9 0x1f4c65687d704d6 0x9ac10641b38006) (w 0x36406f87d7001e 0x3a400187d30366 0x1f2c2cc800e8367 0x836034807900e6))) (q (q (w 0x112424180f50365 0x20720d9c7d510ee 0x13641e542eb81ea 0x6ce01b81b287bb) (w 0x216a251cad11045 0xed2252c85d1abe 0x155438c44a7888a 0x7435384bf0c6e)) (q (w 0xa0c234846b0906 0x156404d44a99182 0x98400e808d0d5e 0xa0c13f846b0c5e) (w 0x26e5e2865f0892 0x21a2265c11b0fc1 0x1f9228dc6e71abe 0x3ecc4be87e31abe)))) (q (q (q (w 0xdac1b2836d0e02 0x1f6c241844906c6 0x11243eb87d3138e 0x34406780370006) (w 0x132c0d9826901a6 0x34c21b6c03718b2 0xc4c3ec453384e6 0x316413487d70fce)) (q (w 0xdb6265803706da 0x1bbc17c824f065d 0x318c1ec87d90a93 0xc13487d70fa6) (w 0x12a22a8c4cb006e 0x197c224855104ba 0xdb40d9811b006e 0x1ff40a083128953))) (q (q (w 0x250a2a8c7ef0fda 0x172c21a852d0c1e 0x197c4d483b7076a 0x1f41ec81d70cfe) (w 0x26f42e5891c8a5b 0x32b46fc852d0472 0x112423e845f00fa 0x205433f813f0006)) (q (w 0x38aa11cc6970282 0x11a44fc84b90cde 0x318c1ec82390a5b 0x205441986970e4e) (w 0x154432f84490282 0xe5c29642398006 0x20cc14486970e4e 0x21dc07483d90a92)))))) (q (q (q (q (q (w 0x11242a882390176 0x392205dc0030cbe 0x11ac00e81e7013e 0x3bc460828308d2) (w 0x2ec12e800510ee 0x197c224836d0952 0x9d408d80370006 0x119a05dc4cb0366)) (q (w 0x11241b2808d1f66 0x4cc18642398cbe 0xdb609f87b88513 0xdb46d88cbd0f85) (w 0x33c07482890fa6 0x34406987010472 0xc1698bc50136 0xd1c144409b8082))) (q (q (w 0x34c43f242318462 0x1f6c007836b04e6 0x1f5c6d0810f00e6 0xc3e980b91b62) (w 0x120c07a80cf01d2 0x2ec01b88770892 0x35143ed42398996 0x146c41144a981d2)) (q (w 0x358c33788628a37 0x19fc1558a731a62 0x18dc12d87d70d2e 0x1bac07687070f06) (w 0xcec3aa84a10a36 0xe5c1b583650672 0x1041b180e90952 0x11ac23483d50972)))) (q (q (q (w 0x26c05c812d0892 0x132c01b88770906 0x2ec22482390236 0x392208dc65f0366) (w 0xa0c04f801d05a2 0x46c12e80ef1182 0x26c11c846908d6 0x2ec43b84830082)) (q (w 0x197c22481b30996 0xef201bc0370006 0xdc3f4409b8986 0x27e2fc861e806f) (w 0xc3a05dc26b1a61 0x194c557411b8466 0xda0d9c5cb1a62 0x1bc40c142398a02))) (q (q (w 0x1f9c5c987d68307 0x128607a8a54877b 0x732254c875006d 0x5946cd85cd11ae) (w 0x146e137800e8997 0x1da404d8c590779 0x37445a982668137 0x1004007885f1f56)) (q (w 0x26c06c80df0952 0x26e11c812d0282 0x36406f8e4f001d 0x100643b80e90226) (w 0x12a60c880690385 0x8e4096809b0801 0x39da04dc7d50fb2 0x109c3ab44018676))))) (q (q (q (q (w 0x1dd41a0837708d6 0x1cf43a087530dfe 0xff42bf820f0316 0x3bc36b8eb10d1e) (w 0x120c02080030daa 0xdc43b865f0892 0x62e2fe86d281df 0xd060cc85c90391)) (q (w 0xda296ccad1079 0x1e247da45499422 0x1a3c20084671cda 0x1524241804113a6) (w 0x11247338877016e 0x154611c80370cbe 0x10b44e988e10419 0x45409880190a4e))) (q (q (w 0x330c0898e6d08ca 0x120c02080e90aa2 0x1124096823910ee 0x83601b865f0136) (w 0x149a2a8ca111f69 0xf541cc855106e6 0x120c106889908d6 0x21dc074865f0892)) (q (w 0x375a106c0370472 0xe6463d8037019e 0x120c10680cf08d6 0x197c04d84490472) (w 0x352465688168137 0x6c77d420d8a5a 0x8345d183c30e12 0x18ac34786d707fa)))) (q (q (q (w 0x104074812d13a6 0x26c32f84490906 0xdc11c8877016e 0x3b43848fb086e7) (w 0x104074820d0686 0x11ac1ea84490906 0x197c22483731132 0x4b401b823910ee)) (q (w 0x2464744420d8136 0x274c34786d707fa 0x21dc22484830082 0x226423583d5006e) (w 0x8e404d820d019e 0x8e4077865f0892 0x357c5028e3e8137 0x18ac36a40ef8d06))) (q (q (w 0x39b440680190abe 0x20043f58397013a 0x11ac24180410136 0x8e443b865f0892) (w 0x2012106c003006e 0xc3f5820d195a 0x21dc23580cf01d2 0x26c11c865f0892)) (q (w 0x27604e897e841b 0xd8c0d98919101d 0x120c04e887701d2 0xc3f588010892) (w 0xdc04d8239041a 0xe6a04dc0371c32 0xdb41e8810f0752 0x32b41188fb100c6))))))) (q (q (q (q (q (q (w 0xea42fa8376813b 0x16c36b8fb107a2 0x3d9404e8269021e 0x1c2438787710f16) (w 0x10437f86fb0e0e 0x120c06780d101a6 0x112443b80e908d6 0x26c01b80030cbe)) (q (w 0xe28c85490472 0x1043848db30fc1 0x11ac24180d101a6 0xdc32f844910ee) (w 0xe00182390136 0x120c28c83d51f69 0x152411c80370892 0x5d40e2409d8006))) (q (q (w 0x24840d9420d9cae 0x12ec076808c8463 0xc19c836b094a 0x11242418363013a) (w 0x1f92001c23910ee 0x24641b187db0366 0x21dc07484830006 0x1f5c11c80370892)) (q (w 0x119c19a8fb08007 0x11a4241804118aa 0x32b43ed84490cbe 0x8e401b887701d2) (w 0x112432f8469019e 0xe096809b0006 0x26a01bc3d10741 0x164a001c003112a)))) (q (q (q (w 0xbfc6b14041940a 0x26e677856e811b 0x396c15382231409 0x2760cb81b31a62) (w 0x9ac4d18d2714f5 0x6ce6098998825b 0x6ca11cc5450b2d 0x5844ac41b384d6)) (q (w 0xdde2778cc286e7 0x60a1cdc95903b9 0x295c1cd43d18282 0x734109894d1aa2) (w 0x1f42e6839b8392 0x1cc6f444a582ca 0x15c46cb856c8a5b 0xb8c1738ac48a93))) (q (q (w 0x15461498649051a 0xf1c1f185170a71 0x154e55a86c1078a 0x38921cdc1650735) (w 0xbc6cb45558086 0x772017c5710ada 0x5740ee455b840a 0x15f6148828d04da)) (q (w 0x3a522f3c6651d01 0x199423346018bbe 0x18de3158e1e8c4b 0x186a349ccd11c65) (w 0x377a1fcc62107f2 0x1372351c6050cf6 0x295c01746af8956 0xdfc1e546b59942))))) (q (q (q (q (w 0xf7626883dc8d9f 0xedc1dd84070729 0x1bfe2f985948dcf 0xe42382c36b124d) (w 0xd4c2b747118c0a 0x2c42389c5cd02ce 0xfec2aa4717803a 0x112424388770542)) (q (w 0x15564ff800e890f 0x23a238cc2130349 0x36aa25fc4c7097e 0x2b4218dc8d70636) (w 0xab238dc1171d1e 0x54c474471f81f2 0x1bfe1b186fe82a7 0x39fc0778223054d))) (q (q (w 0x279c4424723832e 0x1c3a392cd5304e2 0x15ec360470f8e62 0x15ee33785eb069a) (w 0x1d52394c1e703a9 0x5342ba472d884e 0x1cc610a88fe8aeb 0xbd2216c42d14c9)) (q (w 0x1cd637187339966 0x2c4a39bc0611315 0x1cee34b86e1082a 0x3dbc0db873f1f15) (w 0x9fc48687ac8e7b 0x1d0e10f860e8e83 0x5c23a8c66d192d 0x341c5a941f783ee)))) (q (q (q (w 0x28223aac32b0662 0xba454d8b5314b6 0x18da3aac54b0eaa 0x1b5c36a85fd0bf6) (w 0x1d142b846379742 0x15c23a2c66f0ad6 0x165a3abc35302de 0x1704622475b80a6)) (q (w 0x1dbe2e087f08ed7 0xc3bac5c10fa5 0x1e061388d528eef 0x1fea3c2c8d70395) (w 0x181c75147898b82 0x1e362d987e28f17 0x164a3c8c5b310b5 0x26240e247958c0e))) (q (q (w 0x366c0b2837311ae 0x59c09747978a96 0x169c001412f86a6 0x1ebe10c8a088f33) (w 0x1652020c0410b2d 0xbd43c5480d86fa 0x8323c5ca9b05d2 0x169c431420d831e)) (q (w 0x1ad60b286b49023 0x19ec0ee89890f29 0x22161a689568f2b 0x1bfa2d2c5a51715) (w 0x183c4d746ff82ee 0x235638383469133 0x2386360864b1ab9 0x2ad247ac3d30f45)))))) (q (q (q (q (q (w 0x1cec44c48f987c6 0x23fe15e82ec9133 0x262a47cc8f90d81 0x8cc1a3490780ba) (w 0x24562fb8ee0921b 0x6d248ec1490501 0xfc473a492180ba 0x24ce3408ba687e3)) (q (w 0x189a4abc26b1af1 0x196c4b446278b6a 0x1d5e33b875692bb 0x3a324b4c66b1bb9) (w 0x19fc73949838b5e 0x26a62de8ed09313 0x3ada4f3c68117c5 0x199c4e249f98d0a))) (q (q (w 0x28163318a20938b 0xada503c6671831 0x13d464c42b78cce 0x2676332899c9417) (w 0x37fa50cc6671ad9 0x1bbc3b64a218cf2 0x1e5e2e487968edb 0x1ac235ac6770d69)) (q (w 0x19a42af4a238cb6 0x29563348ba29463 0x73a52dc3f71905 0x2c0c70141cf8cba) (w 0x29ce2d18dec94df 0x3b8a546c13d1cc5 0x16cc0e74aa38cd6 0x29be3328a6e839f)))) (q (q (q (w 0x2a624fbc33913ed 0x101c2c84aa58262 0x251602f8944955f 0x140448c4abf884e) (w 0x1a6426885529587 0x1b0c6dd83308aa7 0x2b3603583b89593 0x170c1d08abf0749)) (q (w 0x2b3e5a288ca957f 0x180a568c5ab0361 0x100423546038f56 0x4646ab83b48f57) (w 0xec41a9871a95cb 0x1b0c32589590ae6 0xbcc5a989030bda 0xec633783310656))) (q (q (w 0x1b5a4acc50d1841 0x1a3c4744a439486 0x19cc17189fc95eb 0x226415e830093fb) (w 0x50457f4af79cd6 0x2c560ef87489623 0x2c8611e82330e9d 0x1fea2bec94d0af9)) (q (w 0x2cc66e687f90b42 0x2cce3fb85af10b9 0x1dba59bc5c10fed 0x1bfc36b476f8b7e) (w 0x13b44aa86ff9d62 0x2d3e34389d2968b 0xd8c2cb8177149d 0x3d4001859d1aaa))))) (q (q (q (q (w 0x194c1554b518cf6 0x2043c946458c8a 0x28242cb822306c6 0xc2ce86830336) (w 0x290c24140818a96 0xe140074a098a02 0x3a41b18d549487 0x219c2d0886a96bb)) (q (w 0x2346468885c96cb 0x13b44aa83631f51 0x2dce25c837696d7 0x20422bec6730af9) (w 0x2d741db48118b66 0x5d40168031195a 0x167468f81cb03de 0x20440cb8add00fa))) (q (q (w 0x24ba5aec7770006 0x1ddc5ae80bb15aa 0x2b5a05dc0031022 0xc05d8adb112a) (w 0x35541998dbc95ab 0x3d4001859d11ee 0x2b7403e80bb15b6 0x1e5205dc7770006)) (q (w 0xbf46a9865304e2 0x227c56d4795832e 0x397472d83631aa6 0x7240e589030432) (w 0x15f40eb81db0326 0x1f405d80cf15aa 0xc2ce8add1022 0x88c07740bb8eee)))) (q (q (q (w 0x227e2d387e48433 0x169c40748f78006 0x2043ca80ee95ab 0x152c1b980030b3a) (w 0x1ddc05d80030b3a 0x2b5444a88728103 0xc040889e81df 0x21ce44a87d68103)) (q (w 0x2d444094ad58102 0x152c56a88010942 0xc07780810176 0x14b41cd40818102) (w 0x1ddc001859d0b32 0x20fa040c0810176 0x16fc25280bb8b4e 0x12860a7874081df))) (q (q (w 0x1b02252c6991569 0xb4297452d8d32 0x171c1a7893f0e8a 0x136c1e547418a96) (w 0xbe439d493f89a6 0x2b5e3c588a695ab 0x9fa5a8c02d08e5 0x2acc44b41af835e)) (q (w 0x772559c6710d2e 0x184c7ba4b5d8336 0x53c7d24b7d8bae 0xc34486830e96ff) (w 0x2e060a68f6e921b 0x1d063ed87410fc5 0x19c42f583550ae5 0xcac39883309707))))))))) (q (q (q (q (q (q (q (q (w 0x2e2610a81dc8e63 0x2e2e2a58167134d 0x2dae276887b16d5 0x389a5c8c4d70fb9) (w 0x62c2af855d07ae 0x18bc31982771356 0x86610c8e7e84ef 0x9fc142825f04ed)) (q (w 0x1954577892284ef 0xc2469242858c9e 0x97c14143098592 0x19ae3358e5487af) (w 0x2d16276887b1689 0xf7c2038e290885 0x2e5e2df86189727 0x39fc1b185f31189))) (q (q (w 0xd541e548c59abe 0x2dae0cb8b6a9733 0xf1c2894ba38b96 0xafc1764513878a) (w 0xac01280ac85db 0x2ec62278484974f 0x1c7406b44f789ee 0x178c78640d78df6)) (q (w 0x3e2c21386210c3e 0x3cc56345e38efa 0x1144750471d8e02 0x1a405c8116977f) (w 0x10743b24bc781fa 0x2f2636085430bae 0x1b5443d868f18dd 0xc262df8309084e)))) (q (q (q (w 0x1404473830b061e 0x2f1c3e982431f3e 0x120a5e3c7e9001e 0x135c5e34bcb943e) (w 0x38406d80cf0ce2 0x3e7c0a78276978f 0x2743e987410eea 0x3c3ed80fd0cc2)) (q (w 0x3843f08bc70fd2 0x35da04ec0cf01b6 0x65c156827781d2 0x105c29d47418d06) (w 0xac71483cb137e 0x11d422a847306ae 0x3c4978f28978f 0x1e6c3dc836d178e))) (q (q (w 0x19543f487410fa6 0x11cc199847508ae 0x1eea3a0c4d70ce2 0x14ca3ddc243048e) (w 0xb44184453381f2 0x274c187830b0d0e 0x1d043f043098a02 0x10641e54741813a)) (q (w 0xd2c0cf859b00b2 0x1f6c007806b070a 0x115c328852f0d06 0x1f6a5e3ccb508aa) (w 0x2f1e26b8bc71cf2 0x3c73c8d771085 0x135c5e380e901fa 0x2743a08cb508ae))))) (q (q (q (q (w 0x2a6c398409d8fc2 0x1f6407e86f1150a 0x36c0708269001e 0x1d0604e867109ae) (w 0x3a5e3c6831881 0x19545e38be39a6a 0x2f1e2978cb508ae 0x138c66e85011069)) (q (w 0x2f1c07484851827 0x135c3a08cb5088e 0x2f2c36b4741813a 0x194c2808bc790f6) (w 0x3a5e5c683055a 0x30ce06d8c1981c2 0x30d60da82450f91 0x30d2622c2451d49))) (q (q (w 0x44c08a813d00b6 0x67c3fb8b371866 0x9dc5e58177032e 0x2743a08861105a) (w 0x9de04088d2813b 0x14bc65a845717c5 0x9dc65a86551882 0x9de04e880b0d06)) (q (w 0x24bc64784471b09 0x202c26b827701d2 0x276338809d1026 0x1f5a13bc9e5156d) (w 0x225441247419c32 0x2aa3a0c09d0e82 0x1bc43984bcb8122 0x205470c883497c7)))) (q (q (q (w 0x38644004c358282 0x27604e87411026 0x1d061ef840b0795 0x3166460872b0ae9) (w 0x316407bc0f71699 0x1c1c1df4b4d84ba 0xa7c395817f08fe 0x2d346f38bbb1742)) (q (w 0x19844608dcf029a 0x2d3c36243bf84ba 0x11fe098830d0592 0x53c4eac9d515e5) (w 0x2d3e0678af8969b 0x316633884a10f6a 0x53c3da89cd04fd 0x1e4e5a9879298c3))) (q (q (w 0x1f72631c35f1a59 0x1cc0074c658102 0x319604e8c6498d7 0xcbc198821b1535) (w 0x320606d847498db 0x2ad256ac67f15a9 0xbe428983cf09a6 0x1a5c338867f07fe)) (q (w 0x9fc13083448a27 0x134c22a8470868b 0x9746f04c838ce2 0x191c32a82a8990f) (w 0x3d46a54c9788ee 0x2d3e5a787b29977 0x28fe2238631147d 0x32f60eb81d90609)))))) (q (q (q (q (q (w 0xc02661c4310f95 0x11ca677c1d703b2 0x19c444b8ab507d2 0x2a8c42e4cf38d2e) (w 0x2a8e40587f710b6 0x11e2683c3330f65 0x1fb268ac5731de2 0x38c1484d25912a)) (q (w 0x14bc0188d329a87 0x352e071826b18ce 0x5460a8833d0abd 0x193445445bd8b7a) (w 0x1954569835e9aa3 0x135c45480e30a5e 0x19c46478c6295a7 0x175c5514c6389ae))) (q (q (w 0x19c456b8897115a 0x3122551c861105a 0x33c2f984790c8e 0x207412e8283114a) (w 0x20ec2e7836b041a 0x22b442d865d0f22 0xb2417a8ad710ba 0x19c44538a9b0492)) (q (w 0xf3c3238b48841b 0xfa417a8aa3041a 0x23c44b8ab3078e 0x19c423e86a1156a) (w 0x83641688610d2e 0x33c2fb8af9157d 0x3dc55d822d1c0a 0x8b61b5825d0302)))) (q (q (q (w 0x17cc43786311bd5 0x20741ff8c2d09c6 0xb2456b885d045a 0x8b6338882d114e) (w 0x8b441d834f1905 0x115424e882d1966 0x23c44b85eb0796 0x1fdc43086a1127e)) (q (w 0x8b60c08d8c811f 0x8b440582e71a85 0x19ec42e86490ce2 0x2b5440e87f70e76) (w 0x21843998b37011e 0x30cc23a408f905a 0x115464185690952 0x17ac54d83cb0492))) (q (q (w 0x19c449f8897114e 0x23e047882d10c2 0x182c3728417044d 0x276a113ca9b063e) (w 0x20ec1b58ead1b2a 0x235c163811f19e2 0xa840bb82270652 0xf2434b815b01ea)) (q (w 0x1cec33d885d0c92 0x2b5440e825d0e66 0x21f2113c861105a 0x19c434b88f90282) (w 0x38c67942c789ae 0x336466e44a989ae 0x1fde69785eb09ae 0x115467b88a905d9))))) (q (q (q (q (w 0xbb633884d71156 0x150c2a98cfb0795 0x21f626b86710282 0x2a8e00780671795) (w 0x135c55fc1410f41 0x222445488fe95f3 0x143429c840b19f2 0x6741c5859a966f)) (q (w 0x16fc05d438b8c12 0x66412c81c28177 0x4fc735817515ee 0x36c0868647001e) (w 0x33cc578854301c2 0x1a5c47c8ab31156 0x23fc47984d70ce2 0xa1467985430212))) (q (q (w 0x23e455988ab0952 0x43626b86710d2e 0x21f2142c64708f1 0x110a304c4d7157e) (w 0x1934631487d8286 0x135c33888f919f6 0x1a642b28c8295ef 0x39ac44c45658ce2)) (q (w 0x19c44558ab311fe 0x143435148ff89ae 0x2f2e2f583ca8d47 0x318e06b8f8f1c15) (w 0x13b40f28ba1177e 0x1f42659c25d01ee 0x115c6124cd9827a 0x2752679c4750222)))) (q (q (q (w 0x1b1444b82c90bae 0x275634b814f0ce2 0x319a679ce7919e5 0x6a46e24c679cf2) (w 0x15d267bc65d0b4a 0x2efc14080f71742 0x7f400f457584ba 0x33c1424d57815e)) (q (w 0x1ec09e871a850b 0x207c41e87cb1cf2 0x15d4625897b105e 0x1dac27682c9169a) (w 0xb245a687e29abb 0x1dac2eb87d30faa 0x31644094d6d95da 0xe426b8c8670ffe))) (q (q (w 0x17542c98591033a 0x2a6c3fd819d9692 0x11f43f783cb13c6 0x149c3098d5c9ae7) (w 0x2d244024d5d89da 0x2bb46ae83cb1896 0x13b436885f31ae6 0x1a1c34c82c91ae2)) (q (w 0x1b04321864b0c9a 0x1dac6b688970ce2 0x20bc5348a9a9af3 0xb242ba8c59103e) (w 0x2b2c0ce8a9a94d3 0x4c453488030796 0x1b442f98d731af2 0x1a1c34c8d7109da))))))) (q (q (q (q (q (q (w 0x248c321864b0c9a 0x2bb46b688970d82 0x1dac164867108fa 0x2a0c2fa8cf6833b) (w 0x6767b5819c9247 0x2c5c04a813d003d 0x10c41748a9b0f7a 0x35742938803083a)) (q (w 0x13b436887d315da 0x1a5c164864d1ae2 0xf1455a86870d36 0x1f5234dc76b0ce2) (w 0x1f4c34d813114d2 0xb245768d7109da 0x193c32686430ed6 0x19c41e28ab50d2e))) (q (q (w 0x7a0cec19d1ed6 0x1b9234dcb17012a 0xba454d82f50c16 0x158458b801e94d3) (w 0xb840988a69082e 0x29a61e587e905d2 0x2a6a4d5c9ab15e5 0x1a6e17482e10d36)) (q (w 0x33de20e84310f7a 0x33dc4d5869b1985 0x10743ec8a690796 0x13bc29285230262) (w 0x136c3e98f6b0592 0x6760ce84b909a6 0x26ae3388b4f0941 0x193c4d58d431025)))) (q (q (q (w 0x1b1443385d70c9a 0x26ae33888a70d8e 0x4c433886971591 0x12e427785250fd2) (w 0x1dac3e989ab09b6 0x13b436a49ab8fb2 0x26ac33886c50d0e 0x10a46374a69833a)) (q (w 0x1a1c36185ef03be 0x13b436a84e710f6 0x12e426d84ed0a46 0x6744d5867114d2) (w 0x111c53c83b4833b 0x6724d5cb4900f6 0x29a60ce81371afe 0x29e634b8b730d89))) (q (q (w 0x1d1e29284b90e8d 0x12e436286970fd1 0x4dc27786710a4a 0x13b433887469593) (w 0x29a409b8ac90e8f 0x53406b419d833a 0x97455d828101ee 0x1cea534c661177e)) (q (w 0x29a2564c67f05fa 0x1f5c3ea82c90102 0x36d424e83cb1592 0x38b429280810d42) (w 0x17ac55985270846 0x339c4134a69912e 0x1fa46258a6905ce 0x2b267b587d494d3))))) (q (q (q (q (w 0x6743e984ef14d1 0x2efc06b4a699b4a 0xa0407b814d09de 0xb24040825d1576) (w 0xc4c3eb40f78cc2 0x2b2407b87d90262 0x3de3e98a690fd2 0x18843f2851f1975)) (q (w 0xcb439d82290cf6 0x24fc56a87330fae 0x1a5c36288cb0bae 0x17043ec81310ce2) (w 0x12e40ce87d3183a 0x3dc33886970d8a 0x1a6c1e540f78fd2 0x12741a789ab027a))) (q (q (w 0x1a843dc8db50fb6 0x107471685250102 0x25ec62585271756 0x9346d7432d89da) (w 0x1a6e0cd88c28a3f 0x15843eb8b530a3d 0x15d428fca9b05d2 0x232e16484ed0cc2)) (q (w 0x2b22534c6871751 0x3dc19687d31196 0x1b3c007432d833a 0x26ac73c8c83076a) (w 0x232e1a7807b19e2 0x1f624d5c7c1104e 0x111c623432d865a 0x2d3e60f89e29593)))) (q (q (q (w 0xefa5b9ce871a85 0x13b42e085751966 0x1d1c07b43bf8cc2 0x67c6a94575865a) (w 0x4c451d8560977f 0x28ec75787d69477 0xe2c1e54a3b89da 0xcb451d80f6988f)) (q (w 0xed207bc7d90aea 0x1074465432d8d9e 0x149429387f10972 0xc443dd84ef1896) (w 0x2c9416480f7033a 0x3dc09b82c901ee 0x19c453c87fe833b 0x1b3e121830e8aeb))) (q (q (w 0x67407b8f330ae9 0x15d409b87468aeb 0x2a0a07bc0f7033a 0x34520cec9e314d2) (w 0x192c32685d3069e 0x2a0c2eb86c111c2 0x2ea22bac6710aee 0x19c462c8b4d0c9a)) (q (w 0x5f47108e1e8e8f 0x39420bec5f50a8e 0x3dc3f048e18bea 0xc5c34d8a9a81ef) (w 0x2b1c076871c8d37 0x133671a84cc8e3b 0x28ee23a8ac919e5 0x53c57983450f69)))))) (q (q (q (q (q (w 0x2dfc4e687b2868b 0x149429384b916fa 0x1cf24e6c65d0ce2 0x1f6c05b80d700be) (w 0x28fc51d84850536 0x19c40408b7f019e 0xdf4572473d829e 0x10c43ed87b900f6)) (q (w 0x24fc2918ee9083a 0x4c45d0873d0972 0x24643f2869b139a 0x20435083bf0fae) (w 0xdf637687e90cba 0x1f544698e190779 0x1a8437687e906fa 0x146407b87d90102))) (q (q (w 0x1fa21bec76b0fa6 0x13bc1be43bd8dda 0xdc4452437d8fc6 0x2eac29343bf8bee) (w 0x90c290830e8e7b 0x1f4c1be8c7b06ee 0x339c73c874486fb 0x232c3e84745869e)) (q (w 0x10c44d586ed1086 0x232e20e84b91896 0xecc4d5c5c70fc9 0x312c4f187db069e) (w 0x113c347848306c6 0x1074465873d1b6a 0x20435085250a4e 0x13bc28c80f706fa)))) (q (q (q (w 0xecc2778e2c8767 0x15ac35c87448767 0x1dbc3c4834f0a96 0x174a35cc59d0ce2) (w 0x51c2b9856f0a96 0x18840db83330bae 0xe5c122806114ca 0x2e8438e85e28e7b)) (q (w 0x13341ea8b0500be 0x20421585230806 0x1f4c3f484e70d42 0x384c28c80f70dda) (w 0x146407b847d0dda 0x32141d247458fb2 0x232e437836b088e 0x12143dc80e91275))) (q (q (w 0x278a4e6cc89088e 0xd8c3f289550c5a 0x10dc1dd83b50b8e 0x27343dc893f00f6) (w 0x32aa4aac34f0ce2 0x39e46448ce71356 0x148c30f84b90bea 0xd3c4aa8431048a)) (q (w 0x1f4c09886710fb6 0x3dc37687e90766 0x13b41be87450a32 0x146407b86ed0fd2) (w 0x169c35c43b38fb2 0xdf41d9851901ee 0xece61283b481ef 0x3224223848306c6))))) (q (q (q (q (w 0x149c25c841d1cf2 0x13bc678834f0a4a 0x13bc62587da8d73 0x4dc1be86710d72) (w 0x56c3f440f781ee 0xa141e7437d8262 0xb241e383e91576 0xbd444b88a7156a)) (q (w 0x19c423e86971566 0xdf429284b90fd2 0x1ef2142c0f70a32 0x204c0ad8431027a) (w 0x6e41be8527050a 0xa161de80f70a32 0xa121dec5f51c41 0x4f40ad42859d5e))) (q (q (w 0x33621e7c8250f7e 0x10c41e781d30a26 0x24c475343cf8a32 0x10c403e8e790fa2) (w 0x312c1e786ed1086 0x11f429385250972 0xdf607b837d01ee 0xcc419782211535)) (q (w 0x95403c813d0162 0x2e8c48c87cc879f 0x144e4bd87bf0f86 0x149c20e8c4b079e) (w 0x147c67a85608d73 0xdf407b86b90262 0x134007451f850a 0x205c73c8e8f022e)))) (q (q (q (w 0x1f6c5d187e48d73 0x2c435c87459232 0x144c12a8079027a 0x149420e84b91896) (w 0x390c2b045138a4e 0xc6c3648b5303f6 0x1a0c34d88c311ce 0x12e43eb87e5032e)) (q (w 0x1f5a18dcee9169e 0x147c289831b0e8a 0xa141be80f70ce2 0xc6e06d800e850b) (w 0xccc1288f450abd 0x99c238883505fa 0x2b9c48c8547032a 0x8c406d8831001e))) (q (q (w 0x10c449787c1022a 0x205432e807d1cf2 0x1f6a118c82f104e 0x113c24280e9195a) (w 0x2e543f2437d899a 0x1f8c13a86611572 0xc3c199861711a6 0x1f6c07e8ae708e2)) (q (w 0x38406d800f0fae 0x38b4293842306fa 0x312c11885250972 0x149c29284b91e76) (w 0x3dc33880810d42 0x4dc3ec4231850a 0x8c6118828506fb 0x1fa45a788c50fc9)))))))) (q (q (q (q (q (q (w 0x8c43eb87d90626 0x3dc79d8c4b0262 0xeea142cc4b026e 0x144e1a7807d0b9a) (w 0xf2a28fc7db083a 0x10f46418437886e 0x1f6c3dc834f0a26 0x3dc28f85268abf)) (q (w 0x157a28fc2850462 0x8c4142851f026a 0x5c1a4423181ee 0x8c200bc3a70742) (w 0x1944442423189de 0x1de41a3830c850b 0x147e77586208693 0x8c22afc5cd0735))) (q (q (w 0x2f6c56b469b8b4e 0x33ec67c84448d73 0x204405d85130e66 0x1ae40ad813d0dda) (w 0x8c407b85190ce2 0x3abc43546b989de 0x36dc28947459042 0xeda442cad91086)) (q (w 0x1f4678834f1486 0x2b6c40b88a79716 0x16fc44287451d5e 0x1ae4118859d01ee) (w 0x16fc42148858d36 0x1ae470988849187 0x229c41346b988fa 0x16742d985bf105e)))) (q (q (q (w 0x1a6c35c8831110b 0xd2235cc23101ee 0xf2c27584e5079a 0xedc64184070a4e) (w 0x144c1a7811b083a 0x203c40880bb00fa 0x1ae4118859d01ee 0x3c22b8c808693)) (q (w 0x1f473c83b9070a 0x205a462c59d15ba 0x144c79e88e78b7e 0x149420e84b9118a) (w 0x8c407b86710a4e 0xd2634d834909de 0x64c0e5824b0289 0x38c03e89c70afa))) (q (q (w 0x14644088add0d37 0xc1c118859d01ee 0x23140778230918b 0x37a41cd40ef81ee) (w 0x3bc5c5859d0b32 0x8c42ce80f7118a 0x2d22077c3490d72 0xedc20383cb050a)) (q (w 0x19c403e85131906 0x204405d8285869e 0x8c42ce80f70693 0x13b47578ada8737) (w 0x1ae40ad8ad88d73 0x3bc09880f7110a 0x1f6a35cc2310736 0x1ae445388c58b7e))))) (q (q (q (q (w 0x8c42ce80f70736 0xd262ce83488d73 0x3be07781370d71 0x1f43c282f30f01) (w 0x2b740cb859d110a 0x1e062d9882e8d73 0xe6c07786b901ed 0x2dac56c46b98462)) (q (w 0x347c007815f0f2a 0x14cc34d807d1572 0x3bc2ce80f70a32 0xc1c1188add0736) (w 0xbf410c469b8d72 0xdcc453839104ce 0x39fc6af854b0822 0x1674077839b0d36))) (q (q (w 0x3be23e80f70462 0x3de4e98501183d 0x1ffa118c0ef0fc1 0x1bc43fc82c70e0a) (w 0x1ffc2718b4e84cf 0x50455f87f70a7a 0x1fbc13386f109ae 0x99e11887fb0fe2)) (q (w 0x11f4163c2c70c11 0x1c144ea883486e7 0x135c1b9882f1006 0xb1c413439b95da) (w 0xe6e3b7847d0736 0x11f41cd82c71061 0x34b2133c2670462 0xe844378333088e)))) (q (q (q (w 0x150c29e841d09c6 0xe6e1b584d70282 0x14b2304caf90fed 0x33ec30c83cb0bae) (w 0x50455f8543083a 0x19c41cd88430bea 0xe6e30484d70ede 0xbb659b82ed0795)) (q (w 0x34bc4558ab30bd6 0x2d3a296c4d70ce2 0x14b441a869b9826 0xe6c41386b989ae) (w 0x110c0a187448737 0x14f42a184e319f6 0x182426b8141157e 0x8c4133839b1062))) (q (q (w 0x20c407b882684cf 0x3bc13386f10e2a 0x354447642678462 0xe6e133823109ae) (w 0x20542f9821d1859 0x1c1451a8a73106a 0x87435c882e843b 0xe6c3f78831104e)) (q (w 0x876133823109ae 0x17d46f5862b0da5 0x1c54418882704cf 0x1dbc077821d0de2) (w 0x30b4692421d8462 0x29cc3ff85f31566 0x1fc43f587f90e0a 0xdb21cdc23109ae)))))) (q (q (q (q (w 0x14e427188cb00c2 0x135c3388af70a86 0xb2c0be88428d73 0x53c3a389d5077e) (w 0x1ae4402883d12c6 0x1dbc1cd8aed09ae 0x11ea1cdc21d0462 0x8c41cd86b981c6)) (q (w 0x2d3c23f8a988737 0x135c338852d0ffe 0xb2449c447f860e 0x90c34b88ab1792) (w 0x2f2467d82408e8b 0x135c33887a10a86 0x1d1e0ef88f48483 0x15d45418d091c42))) (q (q (w 0x1d143f485f50806 0x135c33886a10486 0x1d1a3c2c47f0a9e 0x2a0c6848e2109fa) (w 0x210c2fa819d0aea 0x1e143f882430e8a 0x135c3b786710d42 0xe6c10e82310a9e)) (q (w 0xb2449c8240833b 0x90612180e3152e 0x24e43d0447f88fe 0x14bc22a82c91732) (w 0x135c07188a9152e 0x67423f87f10486 0x874118876f0736 0x1fe449387fe833b)))) (q (q (q (w 0x3b3c067866a8737 0x169419985dd0a5e 0x151c0a78c5b02a2 0x3dc433881312c6) (w 0x8741b5839b15da 0x8c43b7819d0dd6 0x5f42fa8bba82a3 0x90c4b0814f077e)) (q (w 0x1fc4402883d1086 0x8743b78aed02a2 0x546118819d0dd6 0x219c51a8d4b1049) (w 0x1bac1b5839b02a2 0x207a0bec231033a 0x5f476187051a96 0x1bac3b7836b0736))) (w 0x5460a88231033a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,391858251249393671),(3,475422778704764485921533329460),(11,802216581217963559589350285382),(15,62871669684270893737582734),(23,604184865318429938479321612437),(27,3837341644433029382212),(30,76774168810667520975085650),(32,76775866388575340004229286),(39,13825794191),(50,1031427681043259561),(64,16979255381),(70,633902378470293668717298966711),(71,42540427881791277503382455920311853120),(76,31435023117832311015792677),(77,623991905946860888497117528197),(78,76776124638478873618284631),(79,468430991464464431),(81,9408978994412616229012),(82,382836208453361669),(83,1148524020670898357),(90,68723839246368),(92,15100813377),(93,15436677225),(94,9445881489759290073248),(96,108312298430598),(106,9445881489759759859872),(107,378313914779222020),(119,139102515896407),(123,69825901289545),(134,633902378470194579079666598057),(141,4362461216),(150,76775866442592144233513108),(151,9003051565391755419781),(156,76473782561597640269111313),(157,7121294493398921978023),(161,1139534413736370321),(168,5132019151058574824006662763503689),(169,250091091644622525645818544165),(173,1148557006153785504),(189,1139516821281841321),(193,9335065917328211648672),(194,56628540227631),(196,17531416839961858464342022),(197,8523825199),(198,1148557008301465769),(206,633901773158666976633113337943),(208,609136625549358428175966994566),(215,2213848006566183337993),(217,9076667382909313130665),(220,1008923427472842921),(231,815232904803950684),(233,9445872482560169549984),(234,4575080794195117850668),(242,30240126918697),(246,77380661420849020725223623),(249,66800826099900788803485832),(251,851279296895164548),(260,8560320667435773526149),(262,42540427879315397683097637599838920768),(268,9371986446865275478185),(270,76473044552275884761604160),(275,23386847553297931619213775604549339723786801905717),(278,463918594066391081),(280,139103255044183),(284,9076843046385531273315),(288,633901772974199525446362079273),(307,572014334193623113),(308,15100813376),(315,1144019871287615632),(316,135802303979668),(317,9445881521098123124919),(319,32988905898004),(322,9335097462318960287913),(323,900801844728102964),(324,4362567697),(326,103366241058964),(331,76776124264632270153318452),(333,3837314625581896466439),(339,104465886920854),(343,1107989974220185750),(346,563013732344234035),(347,563009333223759925),(348,4612208486565724725284),(355,77380587534781988675952833),(364,9408852893623049855136),(373,1008906378532282391),(374,42540468506031909182162445783988150444),(376,138551150149807),(378,140200686117036),(382,140200551833772),(385,1144019871287713966),(388,5132053810958649826485436301090864),(393,1148557006153900192),(397,117107988676740),(406,65894131933376791251583111),(411,287233524912201913119432843296),(416,8523427179288220205191),(418,2109620688057955812204622354128902),(419,1819489987679658030),(420,1139537163857502313),(438,15100813328),(441,77380587534781988608680023),(442,12027664488512367419431),(443,53332488675393),(446,12885696545),(452,122060220784775),(453,9076838540037728886919),(462,68723839246353),(472,633901773121719441443217924256),(473,7674750867053080625284),(478,69825901322327),(479,468430992874070095),(480,1148524020133937302),(481,224306412503116),(487,9445872490807177846929),(488,1139534413736353961),(491,522450546083667988),(492,1148518521837527190),(494,139103322218702),(504,15905980557),(508,59380607868976),(511,1148557008100139191),(512,27203967239142594794635270),(513,69824827482185),(534,3837359656632179826705),(539,981899631423725713),(566,50583239688212),(569,120960574849172),(573,9445872501804441968788),(579,2069021206831636285093404989341700),(585,122060220711062),(588,1013428127551529110),(592,633901772789241148365995319316),(593,9297839136966555172918),(594,77380587606841232384024780),(595,554659404806737431020709216392),(596,77380661434349924204060853),(607,37782363340203724858834988),(612,3542193746401240399948),(613,8449514115399096279176),(614,4575211414528975290444),(627,8523620443),(635,69825095983126),(649,1031441426616492201),(653,99517815898244),(655,257522056869078630688434290734),(661,76473782561664169179316385),(662,77380661434350473959874752),(663,1139534415078654100),(665,127005875314835),(676,604184865318429938479321612420),(680,5192928284428424274103145426354324),(681,633902076238811734666483818710),(682,9076694401208206639236),(685,12483657775),(687,9335083936124767641736),(688,9664471073),(690,77380587557302186238763221),(691,77077544414117043620905126),(695,1062977070777794724),(701,77380587552798586611278025),(702,1139510223205376148),(708,1076488417469587590),(714,1071984270166769830),(716,125906229469331),(724,56631426146377),(734,4280099542543949438981),(753,980486898346122076380306292777),(754,4612154448320146350157),(755,563003285440184340),(768,4612176960270029504558),(769,38085258954455229361668140),(772,77380661434350473959874753),(782,77078356079876674463203382),(786,563000536661114948),(787,55530907869257),(795,38387674885819469805600804),(802,124807321936022),(841,257522358731418487443280674820),(842,74357498236005667501957255),(845,5152358504997597182830807427391552),(847,1148555906575147156),(849,1148557008704381135),(850,633902377621486702610177392800),(852,5172633490890096238072543470608551),(855,1008928926910283980),(858,70126147101307335890870441),(860,9445872501804441968821),(867,1153060608667254972),(869,1148536116574019782),(871,4362412064),(882,1153061708313116862),(883,70126184003803232857030790),(893,213856219611140),(894,572010484829167686),(895,8560329651540451713079),(896,218254266122244),(897,4612100396326712680468),(899,222652312633348),(900,224851335888900),(901,4280131071041755308100),(903,2400521),(904,77077839584549018143350918),(905,1062975419631083653),(906,1157564200911634496),(907,3136216737647807332357),(908,1035927981732978822),(909,100616052473988),(910,1787980734951661572),(911,1107986125593821331),(912,906210193905181372408134221865),(913,9371986446864738492566),(914,77077581330118790929023142),(915,1157565308946088000),(916,4575080794195117850661),(917,5838921747),(918,37480242601799905454964809),(920,77380587606836832525320352),(921,1148557008569901247),(922,633902378470293669817414828225),(923,436889300727308305),(924,3350821),(925,9445881522749001294014),(926,604183956373012938784044818449),(927,3252519),(928,131406270963909),(929,131407076245671),(930,5192928284428424287634829861199913),(932,217707194990636),(933,4612208489865736052791),(934,222105241501740),(935,224854020571180),(936,4501446953483360460853),(937,216060075294796),(938,633901773232535033665841193120),(939,8560320698774204096645),(940,10773389486384832880644),(941,74357498236005667501695111),(942,4575067281746565644332),(944,3350845),(945,1153060604975915181),(946,486445939729899561),(947,3252549),(948,12953329760),(949,15302197353),(950,9408852893623519715476),(951,13423149161),(953,3252551),(954,1376361),(955,11275001941),(956,222657145061452),(957,218259904036963),(958,217709342736460),(959,224307217989731),(960,125357211328576),(961,222108194734179),(964,126455112343654),(965,1148557008704118973),(966,1867881),(967,563003285574426644),(968,125359358812256),(969,1040437629076996246),(970,9408884439711296618665),(971,9335092958717990576297),(972,6912925781),(973,40136738152465),(974,8486470663287281696936),(976,1153045214430617760),(977,37480722248671019093557292),(979,1044935730206638215),(981,2352982368923364421787225772146694),(982,3984965149811403989012),(983,8560329707621518287023),(984,567040920524285335530618921010),(985,3984965149812410720297),(986,3837377668281373466665),(987,959377234770149510),(989,92368640942129),(1030,8781695141206782714022),(1032,15436906601),(1079,463922444504809545),(1080,463924093772251215),(1081,12214526005),(1082,8523849822),(1083,51682885672982),(1084,4612208495363965493316),(1085,8523595859),(1086,626465669667422618487474364599),(1087,3837386676579804168214),(1088,463922444504735766),(1089,8523849825),(1091,8523825255),(1092,1153061708313116883),(1093,12483518613),(1094,8254840854),(1095,69825297047574),(1096,51682885427222),(1097,3691421718),(1098,5838921781),(1099,9445881522748330311893),(1100,77380661434359820144066734),(1101,1148539965200285846),(1102,572025879938170940),(1103,1884265),(1104,3209981195393813356548),(1105,9445872512251077689564),(1106,495453140528439366),(1108,120960574963893),(1109,9408979022453115945148),(1110,1148557007965921461),(1111,9408852909568585900192),(1112,1040442026653720711),(1113,60480052396080),(1114,999917328266281095),(1115,35062686146501874832449572),(1116,73753182891143743537709225),(1117,74357498236005668642955430),(1118,1040449725517078678),(1119,69827377872990),(1120,30240126828564),(1121,139651399532649),(1122,1638505),(1123,9003024534998502449353),(1124,8523849838),(1125,4949452701287430431932864573022216),(1126,8302003219252859027591),(1127,9408852905719019782279),(1128,1035953273654026336),(1129,9999908916),(1130,19647295310230786880356356),(1131,106115355779241),(1132,7822288786995836600404),(1133,30240126607365),(1134,30239925592079),(1135,990909029768831124),(1136,4685941425712012795926),(1137,139104663273524),(1138,1143996227424780340),(1139,109963377451062),(1140,3320765255823988736044),(1141,968384434159108228),(1142,9335178524913699397813),(1143,9445872513898734166197),(1144,120960709206197),(1145,1148522370866495638),(1147,15435751509),(1148,77380587633871626778149073),(1149,1107989974219931795),(1150,9335065928324669931654),(1151,5192928284428498097131878931234996),(1152,1044947826982305928),(1153,105015844151461),(1154,100617327526020),(1155,436889300727308295),(1156,954851638131720256),(1157,4280113056093489889316),(1158,222105711321120),(1159,8523595867),(1160,116010759012502),(1161,1139534415481462938),(1162,4095641104608263618604),(1163,522464290582978580),(1164,8523669598),(1165,9335097462319832735908),(1166,4279914870218672152617),(1167,9076622334266440728708),(1168,3837251556495415623687),(1169,572016533216993321),(1170,572014334193713222),(1171,69825901404230),(1172,138542827675701),(1173,69825297309718),(1174,968374537145335958),(1175,12282159236),(1177,1071983720276877513),(1178,74357940935342691024781490),(1179,905311496099233937),(1181,110511657238673),(1182,35738154696721),(1183,139103053717710),(1184,6510092336),(1185,9445881522749001547998),(1186,222852783929084819268595425286),(1187,31131979875570177766735876),(1188,76171329691790631067287748),(1189,9298226493818341236872),(1190,139100905971886),(1191,522450545815232548),(1192,30226466255621554296102916),(1193,37783211994028203464687652),(1195,125906363785349),(1196,9445881507353221210272),(1197,3691421734),(1198,69827377856604),(1199,75566866777478066511241399),(1200,3837377660034230853670),(1202,100617327853740),(1203,122602056810528),(1204,454892702778163205),(1205,743157713747722260),(1206,3726683695789549985833),(1207,8412616123095850721344),(1208,1026920778988101686),(1209,53332488560672),(1210,140204578291884),(1211,562985691106377760),(1212,563017031415767085),(1214,454914145604223049),(1215,8412616116498780954676),(1216,8412616117598292582454),(1217,463901001410486280),(1218,125357748199465),(1219,1098981675453816996),(1220,9408965508355497320620),(1221,436889300727308296),(1222,9003042535651304448173),(1223,554006529867948052),(1224,468427692459999300),(1225,495453140528062502),(1226,4612208495363965493268),(1227,4612172464368527114300),(1228,106115557138606),(1229,563013731270418492),(1230,563003285440069692),(1231,454910296977907782),(1232,382843355278901268),(1233,1098977826827509908),(1234,109960827248721),(1235,8560320698775009263749),(1236,3800484189480675614761),(1238,4280081520999218651204),(1239,9445881522749001547966),(1240,30240126844950),(1241,117112082825397),(1242,47833453846550),(1243,68727664844892),(1244,563013731270230067),(1245,1031445275242299525),(1246,8523260544995784310824),(1247,7674566190327676371077),(1248,1108007568553975958),(1249,995364245313847404),(1250,68727664451629),(1251,110512261300372),(1252,819734301381148721),(1253,76171329511625752231428244),(1255,1098996520874180756),(1256,10805059644),(1258,42540468506030397766196606320041697321),(1259,287220224957064504800886964228),(1260,495453140528291910),(1261,4058752127208035762198),(1262,9445602264933125587089),(1263,9445881489759759761553),(1264,287220224957064504802296365062),(1266,139650863194285),(1267,70126220933327874010955926),(1268,77380070868302693309612176),(1269,9076811512392852299974),(1270,572013782424223761),(1271,1040455223679312073),(1272,118210789040275),(1273,77077322904565522776719508),(1274,9408965501208202059959),(1275,454910297112125460),(1276,999917327058518166),(1277,495453140528439334),(1278,1139536062601142440),(1279,1107994922022486151),(1280,99515734925349),(1281,633901470742785174533928779980),(1282,563007134804508708),(1283,563017030878896181),(1284,74357498236005662736441426),(1285,8523620369),(1286,11208491143),(1287,1098977826827403397),(1288,8523849815),(1289,69825968529478),(1290,9445746396615486808224),(1291,9445872500153832251552),(1292,563000534513369133),(1293,68727664844860),(1294,9076870067985174544455),(1295,9076838540034976899143),(1296,990909030104211590),(1297,68727664771132),(1298,70428452356703584127434902),(1299,10738647173),(1300,117107921231941),(1301,468414497984487432),(1302,563005482785480745),(1303,9445602264932722991264),(1304,3837377684775725727780),(1305,1040435979809603759),(1307,69827377725500),(1308,4990022472863264745527480802885670),(1310,1148524020133937318),(1312,103366240837765),(1314,103366240018453),(1315,126457260343401),(1316,105014636109975),(1317,463918595878494230),(1318,9076843046387410083975),(1319,5838921766),(1320,69827377815646),(1321,609138439011874827515152629926),(1322,3837377684775725842509),(1323,124807187701924),(1324,124806717800596),(1325,69824827498575),(1326,118211795779765),(1327,77380661420849018577494191),(1328,9445872500153832145056),(1329,1148541614467629206),(1331,59378527240209),(1333,1040432131183132807),(1334,1135012671898640556),(1335,2535548814156867580247910194921476),(1336,1108016912255041711),(1338,1107986125795221654),(1339,1040435979809628310),(1341,628947897897755379059177734292),(1342,8560329696077853819015),(1343,1148541614467727510),(1344,117659959222405),(1345,69826236964912),(1346,9445602261084432236694),(1347,1148518522441531542),(1348,56631627399206),(1349,1148524020133961878),(1350,7121280977100065587333),(1351,7859218307238809895077),(1352,959377233696587923),(1353,954842291477291049),(1354,532369531816794499237045960839),(1357,139101174472878),(1358,5838921778),(1359,59380607868999),(1360,9002970490149545255045),(1361,53199193144125696490176644),(1362,1153045214429700129),(1363,77380587570812985120686244),(1364,963869838073323654),(1365,125355601207437),(1366,8560329705973257527462),(1367,74357719601440902302277839),(1368,140202833862860),(1371,864796143695265936),(1373,32989040254996),(1374,1148518522240204950),(1375,1153045214430617793),(1376,15302557813),(1377,8523669591),(1378,633902378470275642222282490038),(1381,1035926878865449012),(1382,1044949476249747591),(1383,77380661434362020106969276),(1384,463897152650002468),(1385,626466576952114665015452541097),(1386,9445881522746383933623),(1387,9408979022453518598337),(1388,139653278580841),(1389,125356540239926),(1390,15302459497),(1391,1026937276695650388),(1392,138553766936681),(1393,125358553505876),(1394,68916926115773679280586888),(1396,16913301621),(1397,990909028157669508),(1398,15302295669),(1399,5192923331761572835450359744471250),(1400,9408979013657022865618),(1401,454896551270432809),(1402,38387933023129165116063788),(1403,77380587534781988608811208),(1404,9445872500154369171649),(1405,7047444454062500708488),(1406,1098981675319574661),(1407,77380587534764394274947232),(1408,4612172464368527310884),(1409,3136320334185749331972),(1410,468427692459982856),(1411,53332018831392),(1412,6678284360168126455881),(1413,130307430383781),(1414,130307430523045),(1415,9076766473646993752159),(1416,77380587534781987266404520),(1417,9445881522749001416894),(1418,217714912608302),(1419,106115355779217),(1420,69825498677280),(1421,224306882363473),(1422,495453140394049613),(1423,1130538760830238870),(1424,224854490431537),(1425,53332488708128),(1426,35738154770464),(1427,522468140417458196),(1428,3691167763),(1429,53332421550112),(1430,1837521980455821344),(1431,522470889196527684),(1432,126459139391593),(1433,1035951070872674400),(1434,9445881522747390746814),(1436,130307430523052),(1437,617050326775963684),(1438,1026918033095172228),(1439,4949494795785780156669271110729876),(1440,3837386691973973729321),(1441,8523726945),(1442,8560329651540653170743),(1443,1148536116574019785),(1445,8254840870),(1447,572013783833829449),(1448,990909029164556421),(1449,106115691372716),(1450,8523620411),(1451,633901768398830479986183807017),(1452,68726255534148),(1453,69827377799228),(1454,1040433780786299047),(1455,4612154448320481894436),(1456,53331683303456),(1457,1837521980321554464),(1458,1144040764491153513),(1459,563013731270230075),(1460,468430992672415785),(1462,69825296998447),(1463,9408979022453853921468),(1464,69822679752751),(1465,1098995420221636789),(1466,1040453574143418569),(1467,1098981675453816980),(1468,1139542110049312935),(1469,468430990793433129),(1472,5963285945831363350983996258435077),(1473,9335083949870810767524),(1474,563013731270271035),(1475,468430992672219143),(1476,105015844151468),(1478,59380540940324),(1479,3837386691975785865248),(1480,139103322218580),(1481,8302016732800453501125),(1482,4280131071041889673284),(1483,60480387940425),(1484,1031444175731146949),(1485,1139516820879220900),(1486,4280113054993441464356),(1487,77380587498735597255950484),(1488,8523595835),(1490,134702322122836),(1491,7674732831760427630725),(1494,108312969494662),(1495,68723839295520),(1496,51683154124822),(1497,631425591586592153365460287678),(1498,1040449725718405270),(1499,968378385771700374),(1500,743151116342337544),(1501,8523726907),(1502,76171329655755785862004884),(1503,1040435979809603719),(1504,68725181653069),(1505,68723839180832),(1506,68725584339004),(1507,74357461319966531831709783),(1509,1139541013222342862),(1510,3837386668332527419400),(1511,67103315764164038528655398),(1512,8560329699926614810760),(1513,73752887671172173986431108),(1514,1026937826452086931),(1515,9002993009801110864020),(1516,16040058974),(1518,77078245480477032680317118),(1519,7822068058931142991945),(1520,1130537659036631188),(1521,76473561115164140952322208),(1522,9297978721614351212598),(1523,981902929958609095),(1524,117110136283270),(1525,968391031363379333),(1526,563013732344234075),(1527,562985690770808864),(1528,70126110207819738898301060),(1529,70125962606845551457730696),(1530,1044949476249747589),(1531,70126110207823587592184006),(1532,9002970490152766840979),(1533,77380661420849021262217422),(1534,77380661434351023514378446),(1535,7674750867053080666247),(1536,999917328064241702),(1537,1040453574142902404),(1538,139654017458350),(1539,3837359659931050475552),(1540,3837386693622905561120),(1541,1067478469435760772),(1542,53331616145440),(1543,463901001544548359),(1544,468430992672694351),(1546,140202431144134),(1547,5922750837791199965689772211765252),(1548,117107988775046),(1549,1076486768202145926),(1550,53332488675360),(1552,9445746397715132653728),(1553,122607224676495),(1554,110510717608068),(1555,2089311044680134223620899460161575),(1556,110513066606725),(1557,9335065917328211574932),(1559,14966317178),(1560,4300366066397728991312269945208964),(1561,14295408774),(1562,9371959399426973950016),(1563,4612154448319676489788),(1564,118209782218900),(1565,3837377677628094857224),(1566,609136020865038158979241525385),(1567,74357461319984126635270238),(1568,1107986125593673863),(1569,1108007568553951415),(1570,468414496172720145),(1571,74357461319995124302078087),(1572,9408979023553499766974),(1573,53332622778400),(1574,99516540919941),(1575,118210789040294),(1576,4612154448320481591313),(1577,1035950523265114246),(1578,1842018980395655174),(1579,53332153114679),(1581,463926291520200745),(1582,10738630791),(1583,1157533419083047045),(1584,66498778860209895488528425),(1585,168797335660611563254209177688466352390150),(1586,9372085527155850346583),(1587,68916889244803528991875240),(1588,73752887527039391577047172),(1589,92918531563654),(1590,9445872482559699771552),(1592,69825498521632),(1593,53332488675408),(1594,959370086871089300),(1595,572025878663045180),(1596,53332622934089),(1598,720658413684662405),(1599,1108003720128938134),(1601,139102919499972),(1603,463901001746030614),(1605,968391031162069127),(1606,522476937315917860),(1607,1098999269653364869),(1608,8449631216137508806790),(1609,9002898420463094104198),(1610,66498779337639292866560134),(1611,73752334192277772777603220),(1612,6510329873),(1613,43985364631620),(1614,10133889077),(1615,9408884439714182586569),(1616,1031427680908943508),(1617,4280086022948169146423),(1618,8781695141208057897161),(1619,8449545644995674964101),(1620,1040449725517054102),(1621,70126147096801536703266948),(1622,110512261218452),(1623,604186376475677435718452682900),(1624,1031441426750709908),(1626,1139534415078768788),(1627,9445746397715132317841),(1628,1108003719927685270),(1630,139650796011693),(1631,1098995421161300116),(1632,1148544913002610895),(1633,1026899886589354065),(1634,35736879628305),(1635,1013427027905642644),(1636,1108007568553951367),(1637,42540427936266684414502681602747048084),(1638,69827377766487),(1639,562982942461566996),(1640,57179973738535),(1641,1139528917520589001),(1642,12684845202),(1643,8560329692229227577479),(1645,138003609215111),(1646,1139534415682830529),(1647,532497),(1648,1031448024156020871),(1649,8523849831),(1650,1031445275242733716),(1651,1031445275242733749),(1652,118209647952019),(1653,77379812613877415105822880),(1654,123709488226439),(1655,105565935550637),(1656,125908377215123),(1660,1153061706366836926),(1661,1153060607123661005),(1662,936859236700815493),(1663,1153045214564843713),(1664,495453138514878481),(1665,138554371571901),(1666,1108007568822427783),(1667,7268503610982702424105),(1668,495453138984640553),(1669,4612208471721847963684),(1670,127008023060627),(1671,1062977070777794597),(1672,7933032307332180639879),(1673,609136020754357694537387278470),(1675,4612208489316181753924),(1676,83016819294246),(1677,6510092348),(1678,1108007568822427798),(1680,110511657238663),(1681,110513200824455),(1683,9076667379610442629270),(1684,752158319288533062),(1685,1148524020133838998),(1686,1139534415078768836),(1687,1148557009039925461),(1688,1040432131183288470),(1689,117110136520868),(1690,13221675141),(1691,9445872506202152755387),(1692,118209782030471),(1693,1144037465621381325),(1694,122060220833975),(1695,1013430876397371487),(1696,1031424932129833108),(1697,1098995419684708530),(1698,110512261300374),(1699,30829748465705265861550086),(1700,1031424932129874068),(1701,76472970819349933284827304),(1702,12147925126),(1703,139654017433777),(1705,1040435979809603750),(1706,47834460635158),(1707,62871669742819887916654734),(1708,9408911461862038323398),(1709,1837528577726980174),(1712,123709689569481),(1713,77380587633871626241040558),(1714,792726454291046533),(1715,53332622778385),(1716,7383104136294711827751480903393321),(1717,122060220711095),(1719,16040902799),(1722,53332153016352),(1723,8523538454),(1726,1148541614467629239),(1727,12684107808),(1728,563007134804705316),(1729,631424986976139899957829845014),(1731,968374535937245319),(1732,1139534415213011125),(1733,1098994319703179412),(1736,9335097462319832539309),(1737,8560104498502420471974),(1740,563003286044188745),(1741,1031430430090764457),(1743,761196308023378055),(1745,92919471177861),(1747,74357498236005667703169159),(1749,1107989974488637606),(1756,1148557009173881015),(1759,1139534415213011092),(1760,81917307691044),(1761,122602056654880),(1763,1031445275242807497),(1764,68725651431484),(1765,70126110207819738898407560),(1767,454893802491289620),(1769,1837521980522930254),(1772,32988906012692),(1773,56628540252201),(1775,9408979023553500029150),(1777,1153060606586691772),(1779,33539064520742),(1781,4058752127208774099017),(1783,40545916528959928319303275651009159238),(1784,77078356151936474907336882),(1785,54432000286740),(1786,118207634522244),(1787,14429642884),(1788,116560313360519),(1789,121502545084448),(1790,4280113054993777008708),(1798,118209648001171),(1799,123708011348104),(1800,8818336396986193051784),(1802,307042379040186887255003611212),(1803,122060220457095),(1804,8523538487),(1805,122060220211335),(1806,959376683940782227),(1808,69826371084375),(1809,69826370789398),(1810,30830486416546749686530052),(1812,123709689569425),(1814,53332622811168),(1815,240187571441019956135555612716),(1816,1044935730676441223),(1817,30829305680793252013326340),(1819,1144037465621504206),(1820,3837386691974174916615),(1822,963880277930328145),(1824,8412679160296561352741),(1826,27203967239144242988359686),(1830,495453140125556784),(1831,92919471194247),(1833,122060220588179),(1836,1153045214430625985),(1839,118211661512887),(1840,2353007120167293719528285115924486),(1842,572024230133956687),(1852,120960574890117),(1853,1022421581635739802),(1854,9076870068535266394151),(1856,4612208489316181753876),(1857,963883583378350217),(1858,3837377660034230853640),(1861,1108003718115508390),(1863,10738622600),(1864,53332488618001),(1865,9076901588234025877654),(1867,1013427027099844741),(1868,1013427027637182597),(1869,117108726890629),(1870,70428452293635046798360720),(1871,14966317181),(1876,118211795378312),(1877,118209782218888),(1880,69825297047590),(1881,1139534415213011140),(1882,1139534415213011077),(1884,53332622778433),(1885,3394583752918373408805),(1888,1107989974220185766),(1889,4685941425714160394281),(1891,4280113054993776877613),(1892,118210252169382),(1893,1842007985816510510),(1894,1108020211259728038),(1898,161082346160172),(1899,563013732344225877),(1900,122604069773350),(1903,1035941177416278183),(1906,563006585048571945),(1907,572025879938302012),(1909,4021845121114304888878),(1910,87970997739655),(1911,1035941177416278159),(1913,563003286044237904),(1914,563013729055580196),(1915,1135012667737227328),(1918,69827377864785),(1919,4501528025423478710291),(1921,14646962515047495122948),(1922,143617668984422448746939432964),(1923,4362567721),(1925,563013732343963701),(1927,563006585048834121),(1928,4362567725),(1929,8389140525),(1930,60480119504941),(1931,108307734503444),(1932,549472143847890970),(1933,436895898468458528),(1935,30829748429675369062522886),(1939,563017029469773901),(1941,990909025943101573),(1943,52231164887063),(1944,68723839246377),(1945,6510092329),(1946,554003234286264358),(1947,33551012273072582468943916),(1950,6510272567),(1951,117108055801989),(1953,4279937392065435312169),(1955,3726625148993387438100),(1956,905332389907071057),(1957,468418345805676589),(1958,9335115478367811158180),(1959,14647097629632178044934),(1967,9408979023552627589310),(1981,1148518522441482390),(1983,9445602264933595349041),(1990,6752310062980900307046),(1993,1139534413736353968),(1999,292763115857453076),(2003,99515802632324),(2004,8560329690577946796126),(2009,1783494178157273166),(2012,8523595823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f67108bbb184d 0x17742ed89270b06 0xe6e2a385f51246 0x5443f8883d1086) (w 0x8c40ce86eb0ede 0x11fe13387fe82a3 0x107409f8d3f10dd 0x37ac68487d10c62)) (q (w 0x194469644fd9a02 0xe842eb83330ad6 0x25122bac6710eca 0x18c42278451170e) (w 0x138c43788811196 0x10bc3e8813f0a76 0x17dc2ba841d084e 0xdac26b867109fa))) (q (q (w 0x114609f853a889f 0x113a27ec0e11955 0x1bac3b7847f01ee 0xc4405081b681ef) (w 0x1e1c0f581e90866 0xf4c52d87530f46 0x90c7108a831a12 0x3dc3f888430bea)) (q (w 0x67437581510a9e 0x174c3b780ef0d42 0x203a050c21d0462 0x21ac37589d50482) (w 0x19c418440f789ae 0x197407b824309ae 0x1b2207bc83f10c6 0x195418582c9167e)))) (q (q (q (w 0x38c454852f0c9a 0x135c33880f7101e 0x87405087fb0486 0x1d1207bc76f0462) (w 0x54626b86710dd6 0x135c3388309101d 0x20fc0a8886b0486 0x2843b7821d0ff6)) (q (w 0x22c05641518462 0x24c033813f0872 0x2e643cd8aeb0f9a 0xccc1aa835b1b22) (w 0x22a4297865108aa 0x135c2e9815101c6 0x8c4050883f0ff6 0x191c47f409381ee))) (q (q (w 0x2863758af10952 0x20ba07bc6f1058d 0x200a0a8c47d058e 0x54425083730d72) (w 0x135c2d3847b019e 0x249c0be89fa82a3 0x20ba0bec5dd0bb6 0x54437887150736)) (q (w 0x2b320a8c5a701de 0x249c00783631ac2 0x39e447280db0aa6 0x135c338808108fa) (w 0x19c4250874508f6 0x1f8c26b847b019e 0x8c40a885d10b4e 0xeea0cec0930fa6))))) (q (q (q (q (w 0xccc02d8c831ac2 0x7ae0a78c5b036e 0x204c565817d1505 0xb24185417d8486) (w 0xccc5ca85d70d92 0x38c454852f0c9a 0x5f412184d70ce2 0x169c049865d03d6)) (q (w 0x1f4c12182310dd6 0x1f4c0a8819d0fc6 0x14b20a8c5d10462 0x7dc364417d8c12) (w 0xdfc1e585eb1706 0x3c0358d61076a 0x320c3388e7919ce 0x115c328864d069e))) (q (q (w 0x8c40a884d71b8e 0x832049c7e50126 0x1c520a8c0ef1586 0x3bc0a8819d9586) (w 0x7ae449881c82a3 0x218456a82eb15aa 0x24fc0dc880b1586 0x20b40a8819d01de)) (q (w 0x20d20a8c09301de 0x28423e80f71586 0x5460a8847d01ee 0x54418380a10fd1) (w 0x23a050cac30462 0x23e0778715044e 0x5045f1817b065d 0x23c26b817d106a)))) (q (q (q (w 0x23e07787150ce2 0x546416873310c1 0x320c67585690d81 0x145c54d86990aca) (w 0x50455f8cdd17c6 0x54426b817d106a 0x19c423e8715011e 0x1734142408f81de)) (q (w 0x22ac37582ec82a3 0x17b42f584d70ce2 0xc1c3f4817b9a5e 0x8c404980a1011e) (w 0x23e56180930692 0x1c540be88e5052d 0x209a0cec0ef0102 0x1b3434d880507a2))) (q (q (w 0x8c426b808f033a 0x67604980a102a2 0x204c65a81651b15 0x22a20fbc67111ca) (w 0x201414381651b16 0xc1c0bd81f704ce 0x19c40408151033a 0x8c426b8349011e)) (q (w 0x432047c0930142 0x23c3f240938dd6 0xc2c763875c811f 0x293c319826302f2) (w 0x2752050c65d153a 0x20bc401809d0e4e 0x3bc23e80f70fde 0x2bb4118808f09ae)))))) (q (q (q (q (q (w 0x4fc3dd8310821b 0xb2447c85430262 0x27434b86eb1156 0x23c26b80ef0ce2) (w 0x272086c10d0462 0x3bc23e80f70126 0x3de0868231011e 0x369a086c0930461)) (q (w 0x54632886470b96 0x3bc35c8e190e29 0x19344768d4b102a 0x8c407b84d71152) (w 0x219c12180a0833b 0x67413a86a10ffe 0x8c407b86b90dd6 0xb244e8853a8143))) (q (q (w 0xf2c14a8b93081e 0x241ab80310342 0x194432a864701c6 0x7de2ea88a908aa) (w 0x14ec27186ff0905 0xf7c164830d0262 0x7dc605835f0d92 0x352c04786710142)) (q (w 0x111c32680e30a5e 0x8c407b84d71152 0x2092050c5d5033a 0x175437580a11412) (w 0x191c6a5808f0d72 0x135c4548651088e 0xa52050c23101ee 0x25320cec6c91616)))) (q (q (q (w 0xd2c0ce88fd188e 0x194422a80a1033b 0x14bc323864d0caa 0x23c33880e31152) (w 0x28611880f709ae 0xb9c5cf8ccb11d9 0x7de26b86710de2 0x195432884550339)) (q (w 0x32d429786470c9a 0x30d20cec4d70ce2 0x3c0498c5d1882 0x7dc323865506ae) (w 0x22a45698bd50a5e 0x3dc11884d701c6 0x353c45840938142 0x16541dc8af1086a))) (q (q (w 0xe140cc806d02a2 0x67406e80e5001e 0x8c404780930b96 0x1fa2049c0a101ee) (w 0x24c18380a1021a 0x166c2808bd88127 0x64c034811500aa 0x191c3288357001e)) (q (w 0x2b4c5ea852f0afa 0x8c404784d71152 0x38c04980a101ee 0x1a0c760409381ee) (w 0x54447e410d832e 0x28404980e3196a 0x1e34118808f01ee 0x28605b80d68127))))) (q (q (q (q (w 0x193c32a8caf0d91 0xb9c3388d43051a 0x1b242b48294816f 0x274393817c81ef) (w 0x546049808f01de 0x253400385690d91 0xd6c00783cb0716 0x195422b845506aa)) (q (w 0x2dc29786470c9a 0x19c435080e31152 0x54413a84d70a96 0x1e04780930462) (w 0x27205bc35b0ae5 0x24c04780ef02f6 0x3c1c5894c813b 0x11541ad8b9901ee))) (q (q (w 0x191c326865508ae 0x19c407188a90a5e 0x2da077c4d70a96 0x3bc04e40b782de) (w 0x24c0478007060e 0x243c31b40078462 0x24e08088bc811f 0x193404ec50b0921)) (q (w 0x28c2077c68513ea 0x3b7c15340f78672 0x5ee03a8f3e82a3 0x1b5a0bec4530921) (w 0x30f20cec9f909c6 0x18fc24841f788b6 0x8760bc8f04841b 0x35a113c5d7140d)))) (q (q (q (w 0x11c206bc7011f66 0x3932118c47309fa 0x18c424142418b86 0x186a133cc1107ee) (w 0x28ba143c5d90b6e 0x1bac5fe42978436 0xbae0638cd4858f 0x8040fd888b0065)) (q (w 0xeac1d7800f03b2 0x19bc2488cc90bde 0xbac36286c70c72 0xf2422142eb818e) (w 0x371c47c42ed878e 0x1154268869905da 0x222c08a42ed8ce2 0x18e41d786c5057e))) (q (q (w 0x244c17584950926 0x14e434c83c708b2 0x2043ef42bf89a2 0xe4a15fc2bf05d7) (w 0x4fc22143099992 0x14f429c83c70792 0xafe15f834989a2 0xdce41480071055)) (q (w 0xd2422082ed0fb9 0xafe15f84d10a72 0x21f2176c5bf106d 0xafa1a4c3c70792) (w 0xe6e378838b8a0a 0xeae40380811011 0x9ea1d7c6391d99 0x171c3aa427b8a0e))))))) (q (q (q (q (q (q (w 0x17d4775885510a6 0x187c31085fd0bf6 0x138c20e83491742 0x134424e853d0a86) (w 0x91434c827b10b2 0x1f1c37881d30fea 0x1fd42e0839b0286 0x5041cd86f103a6)) (q (w 0xe6e48c884a8693 0x204003884f18ca 0x14641a482bf09c6 0x1a6413d84d111de) (w 0x2d4c19543498de2 0xf465cd82e702d6 0x2e521e9c37b0921 0x14241e943f78672))) (q (q (w 0xd8c2f98a5287a7 0x152c5ae859a8867 0x113e2848c208883 0x2a6c54281010fbd) (w 0x2040a086f10762 0x2cec57243b19722 0x91423dc541081e 0x20243e384351c82)) (q (w 0xf2a23fc7f50796 0x11fa24ec141089e 0x11ea23fca170102 0x21245498435029e) (w 0x50c23f83cb0fe6 0xd2450b849d0756 0x1bc41d88aff09ae 0x17043f943ab8282)))) (q (q (q (w 0x11ee2e087f48763 0xeac1d88081093a 0x5043788a170692 0x50437881d309ae) (w 0xec63d083ca8757 0xd243788a170756 0x40428b43ab8282 0x110c5308a9b150a)) (q (w 0x1bc429e87a10a86 0xeac0a083130692 0x19bc39e43498286 0x184515833910a6) (w 0x11ec3e38839085e 0x50c1d580810fea 0x11ee0a086f103a6 0x1bc40e983d11621))) (q (q (w 0x27b442543d18282 0x1fcc54987c518ca 0x11fe040884f106e 0xf4423f847b1089) (w 0x135c37881d30286 0x50418983ab0692 0x289c618447b8a32 0xf4423d81010226)) (q (w 0xd2426b81d30286 0x50e37881410756 0x12440e9c6510b35 0x19f46ef43498d02) (w 0xf4620383ca8757 0x1efc2fa82451165 0x224c41288210fda 0x1fac470880e88f7))))) (q (q (q (q (w 0x291c23d88011026 0x124c074841d0286 0x504378854107a2 0x183a23dc4d909a2) (w 0x2cd41d582fb0816 0x1bc42a0847b0de2 0x14241ee42fb8282 0x1efa17dc2fb08f7)) (q (w 0xa8c40b87ed188a 0xd240d081770b3a 0x102c32880e901fe 0xe1c2a084910926) (w 0xbec34083dd0a12 0xbee0a081430de2 0x3a144248bb9154d 0xf7c0308a930b86))) (q (q (w 0x1fcc3e2880707c6 0x1e8472c88370796 0x1bc40a0853d0a0a 0xf7c55387e288ff) (w 0x1f4c1e58af307c6 0x9743368281028e 0x298422143df8592 0x396437887a107be)) (q (w 0x1bc40a0853d0a0a 0xf7e0a187d708fe 0x1b542fd81e915e9 0x299c36b81b71742) (w 0x18454d8205048a 0x1ef42e283cd14c2 0x204c3f588050796 0x138c282850b07be)))) (q (q (q (w 0x50417d853d0f42 0xf2c21f82fb8de2 0x14f428287a11cb2 0xf2a1efc6f10282) (w 0x117c1ef449d887e 0xbec21c83dc87bf 0x1502250c3df08be 0x1bc41ef84a108f6)) (q (w 0x32dc17d43df8282 0x1bc426b83dd0a12 0x33ec22142fb8282 0x1e84282849d08fe) (w 0xf7c17d8e590a7a 0x32da17dc1410de2 0x134412b83cb0a12 0xcac5308731042a))) (q (q (w 0x19cc7c982e70ec6 0x95e378814105f6 0x2bec21f8d650115 0xba454d83cf18da) (w 0x1e4198832f0232 0xba60a086f104aa 0x110c72c84d10795 0xbee378825705d2)) (q (w 0xe8a1e7c6391145 0xf7e40b88191302 0x201c1d1c97f0745 0x17241ef8abb100a) (w 0x50c32585930b3a 0xcc416482970306 0x1bc4124832f0446 0x201223dc41d0282)))))) (q (q (q (q (q (w 0x5040c188e30746 0x16741ef8abb0cde 0x1b0431e866f0b26 0x125c61e836308f6) (w 0x3a3c22d805b079e 0x33ec1f180e701f6 0xbec26c8e59083a 0xa5c0c18143019e)) (q (w 0xcbc11183310592 0x50412b86f10492 0xbec6fb811285f7 0x35946d142fb8282) (w 0x1bc4124829705f6 0x298217dc2570282 0xf2c0a086f11536 0xbee378838b05f6))) (q (q (w 0x1b0c236866f1301 0x205c3df8a670bae 0x224c40c432f9126 0xcbe24980e9065e) (w 0x1ef2106c6390419 0x50c197880514ce 0x135c25c82e90306 0x95c19882290f42)) (q (w 0x101c10686c30bae 0xbec28481410a82 0x235c06782c50de2 0x3c198832b1b46) (w 0x3ec07f82571536 0x1bc42a084070926 0x60e17d85090282 0xb412482970385)))) (q (q (q (w 0x3c0c180731b46 0x101c24980ff01f6 0x95c17d85090a82 0xf2a0c1c6f10282) (w 0x60c227838b142e 0x2720c1c6f10282 0x1984403409d8cfa 0x190c58f42578cbe)) (q (w 0xad631482b4852f 0xba635986230d6d 0x124c24b84b10a29 0x13c42fd86d685f7) (w 0x18141c38d58865f 0x17842ec8e608747 0x209c625882c879f 0x19f42858f5e87bf))) (q (q (w 0x1b2434b86f6889f 0x1354238447b8d8e 0x247223fc3cb1732 0x30bc24a449d85ae) (w 0x1286321864d0d0e 0x116c13981030199 0x192432a8490819b 0x206c04088188953)) (q (w 0x13f6001882a8963 0x10bc39e437386e6 0x1d3c3d285e88a2b 0x14b62148b1c8a2f) (w 0x9d416488d30521 0x154e1698d1a8a5f 0x1596346868b0c01 0x15ba2b4c9150c31))))) (q (q (q (q (w 0xa0c0a3862f044e 0x31aa113c2d304fe 0x14cc0cb81c90f4e 0x20400388468aeb) (w 0x169632d8d0a8afb 0x14442dbc50f0795 0x17be169830a8bd3 0x132201bc3d5006d)) (q (w 0x142c1d544c987b6 0x11cc25c82e88757 0x34f462984968c13 0x188e22986850202) (w 0x156619985590c11 0x31da163c50b058d 0x3447a7460985a6 0x18de22684688c53))) (q (q (w 0x2942321c4d51429 0x3724234464b8a02 0x1a6e27985228cd7 0x1ace377850b0a81) (w 0x1ade19a85df10f1 0x162637485890935 0x160235cc5f51685 0x2fb21bac58306ea)) (q (w 0x196c4ca46ff897a 0x142c4e047058986 0x19ae32f866a8e4f 0x2cb2398c5df0d59) (w 0x131c35b47458e9e 0x1ade33a8476898f 0x165c2c8821f0c21 0x1d5634489b68e8f)))) (q (q (q (w 0x1dbe19589030661 0x288a3c2c67908e1 0x17523c3cdd90c5e 0x1e6e2cd8591032e) (w 0x33223d0c4e50a45 0x141466447a38a12 0x1eee0a088ae8f4b 0x11da15fc6eb057d)) (q (w 0x34c0ac47bd81c2 0xb2c12f82810506 0x1f1e0718c7482b3 0x1fae0378067001d) (w 0x21b23f6c9b915e5 0x1fde04087f18986 0x1fe633488b708cd 0x1fee21284c50a51))) (q (q (w 0x2aa400c03116a1 0x2b42401c0b3081a 0x18bc50d48058486 0x169612e85a4900f) (w 0x11fa404c9651a4d 0x19d422985090a0a 0x12ac2078b9888ff 0x1a042298c03092e)) (q (w 0x104420a84929017 0x1d6e3ad81a0901f 0x204e340838713d5 0x135443cc4cf0795) (w 0x19e45fc487d9002 0xe1c6fb8496910b 0x228e2a58aac9117 0x442442c4571109)))))))) (q (q (q (q (q (q (q (w 0x6ae02d81ab1a32 0x3472396c4210e59 0xd443de48a78a0a 0xeec21d894a8f7b) (w 0x3a389c3530e26 0x3312455c02d0186 0x3ec24b48af8266 0xf141e484de9163)) (q (w 0x22de20484449167 0x117c25c88d308e9 0xd561aa8cc69197 0x12fa470c9e90dc1) (w 0xf841dd48e38bf6 0x414081800e91eb 0x23f6030898291f3 0x177454181e11919))) (q (q (w 0x98c10e48ff8cba 0x244e67c8540921f 0x8ee2e1823b0c41 0x195a48ec5610a49) (w 0x2fc06184950966 0x202c06486568187 0x30c23a8477095a 0x152c340867508a6)) (q (w 0x34141c940c38016 0x19d41af44ad982a 0x12ce3428c4286bf 0x1b2a405c41d18e5) (w 0x222620584071112 0x2d6200bc767002d 0xd7c23a47678a8e 0x2e1c607435f88e6)))) (q (q (q (w 0x24c600d8950924f 0x24e633e87330e75 0x1cd6376867d0e69 0x160249cc6ed1271) (w 0x87c2cb494586c6 0x1a041c0854b0b8e 0x124a306c60d0c22 0x2eb41db494b8702)) (q (w 0x255603a8c2492a3 0x34ea4b1c2630575 0xcd44d64965878a 0x25fe1fe83a092f7) (w 0x148a4c0c3790749 0x22a4cac4f1083e 0x4d46ba49ab83fa 0x26e61c68ca8935b))) (q (q (w 0x1a1413981030559 0x82603b8208939b 0x3caa4e9c0e11541 0x13a447449d581c2) (w 0x27a622f88d293c7 0x4524a2c9450925 0x12524f5c45f11a6 0x13541e549ed8d02)) (q (w 0x11c406084b693f7 0x28260f1830e8183 0x2fea50ac65b1dcd 0x88c4a14a2f8d3a) (w 0x28c634b86e31ac6 0x1b4a51ac221012d 0x184251dc5f51e6a 0x16d468046118446))))) (q (q (q (q (w 0x3640b58d40947f 0xfac1ae4a43950e 0x1c2c4fb43eb8056 0x2fc2385c3390bb2) (w 0x294603e83810b96 0x19fc374864f0551 0x34341c0895094a7 0x99e1fa826692a3)) (q (w 0x296e15e81f11711 0x2f7237fc6630dfd 0x1a521c8c391081e 0x24d21c2c683070a) (w 0x7fc4c3445d88ba 0x19dc2a5816b0ada 0x152c0b585490b8e 0xaf45bb45498cee))) (q (q (w 0x24d40658a76926b 0x29da49ac677018a 0xb041628b77017e 0x152c34189350cae) (w 0x1522160c67704d6 0x15b40ff829501ba 0x152c0cd81dd02d6 0xb04005867704d6)) (q (w 0x195c36e86108017 0x9ac05f80c50562 0x164c55684110cee 0x316341854b0016) (w 0x5ac2b681ff0529 0x29c40ee419b8cee 0x2c2c980c50336 0x9ac2a586830582)))) (q (q (q (w 0x67c4ff8aac8017 0x3c135854b0d06 0x1a52005c9570016 0x15ca062c683071a) (w 0x66e33b816f06b2 0x9ac4ab871f0aa9 0x2e341800b0b16 0x2664160ca710881)) (q (w 0x1a0c5bb89a305be 0xb16005867704d6 0x2632220c4db0d91 0x152633b8b531332) (w 0x9ac34ac0fd14d5 0x1b744ab800e8dbb 0x2efc53885488dbb 0x1a0c0cf859b04d6))) (q (q (w 0x152238fc00b0a96 0x24d63418a7714ea 0xb7c4cc82e50581 0x24d405f800f15fa) (w 0x9ac34182c50e3e 0x29ea005c00b0cee 0x19dc34180f91486 0x29ea005c6dd0016)) (q (w 0xb0613589a3157a 0x2e00580d90db9 0x1f22162c9290fb1 0x185436946dd8266) (w 0xb4c3448a070616 0x240e13889028e3f 0x1f469882a70396 0x24d60cb85cb0aea)))))) (q (q (q (q (q (w 0xa424c6ce19109d 0xa3433b816f0a36 0x1c9e33e87268a37 0x149429384bd1c5d) (w 0x151450e49ff9c5a 0x1e262d38788943b 0xafa521c6ed15a9 0x76454642bf8a0e)) (q (w 0x2de33b80b694cb 0x9ea359c1410d65 0x199c785427b8d3a 0x116622c87a494d3) (w 0x1ada3d2c45b1161 0x144444446b788a6 0x110633884409113 0x3b5a2a4c2f70a91))) (q (q (w 0x339c63348b18cca 0x29de33c8b7294e7 0xfda53cc5b91875 0x199c24e43f78cd2) (w 0x29ee07e8d86893b 0x1fe215cc6670571 0x19cc2a847f98672 0x8c633a82308aa3)) (q (w 0x1fb23cdc6830f35 0x1dc38947ed8cc6 0x56633681588e27 0xf3a2f1c5c30bc5) (w 0x69c28a43cf8cce 0x170e2e1873c8a2b 0x2cc0568217012d 0x21a42d08864815b)))) (q (q (q (w 0x2d4c46b8d92842f 0x4360cb810d05e6 0x3c02a8f17076d 0xbce06780030b3a) (w 0x46417987130f19 0x20403e81171d1e 0xbce0a080030b3a 0x1dd2389c5c10ff9)) (q (w 0x21a2179c00305e6 0x3246a9473d8b4e 0x65c10c8385001e 0x89a064c54b0e46) (w 0x197c001859d1e2e 0xae42eb8d0e8433 0xb4c1998465056e 0xade06789c6844f))) (q (q (w 0x16643ab8341001d 0x1f42ce87d502ca 0x1ddc00183418a96 0xadc10c459991ee) (w 0xbcc2cc87e70fb2 0xc3c687770102 0xdb4494893c8433 0x1f6444f878d0682)) (q (w 0xbcc00182190262 0x11a210cc7770102 0x36aa15bc4671262 0x16fc42042f385fa) (w 0x86446280028683 0x20450883408433 0x166600188c30006 0xb5c50a81e9129d))))) (q (q (q (q (w 0x75c53641e98cb6 0x1a2c24f86b08e47 0x1d5e04088488d17 0x20aa3bac4251e35) (w 0x148a3bbc8290432 0x3a309c8bf0c26 0xacc14f48f781fe 0x152c2e388ba8567)) (q (w 0x37c14648bb8d02 0x19f42858cc89263 0x121e2bc848694db 0x15e604080071095) (w 0x14ee21c85090a75 0x1cc2541c57910a9 0x1c3f943d587aa 0x22242a047318ffa))) (q (q (w 0xc26184820c8ffb 0x21fa35bc35b0d6d 0x2a362d78a858302 0x2a5e22a84cf1b8d) (w 0x5946cd88d70389 0x2a66330894e91af 0x208c0cb82090191 0x1cf41a08713168a)) (q (w 0x167410c885f15c2 0xf62064c86d0006 0x128c3d38e3103de 0x1cf2104c299001e) (w 0x85a1a0c59d0aea 0x57c0b082090a66 0x1cf2104c59d0682 0x8262ce82090f2a)))) (q (q (q (w 0x208c10c8c5710bd 0x1c4c00180c90412 0x312c42040c98006 0x274c32a8a0e8413) (w 0x115426788a8842f 0x2dec1b18c008683 0x274c0118d8a87b3 0x1552071c67901c6)) (q (w 0x128e13580df01b2 0x2f82299c13712e5 0x18fc6c545758c76 0x124c1b18a128e27) (w 0x1134200473d89c6 0x1e5623684690896 0x24b23d3c0ff1a41 0x3834007492d84d6))) (q (q (w 0x29fa4b9cc290f4e 0xee24e9c0fb08b6 0x16845ca4aa186fe 0xf6c5814aa78cba) (w 0x2ab619c846d13ee 0x3a4211bc23717dd 0x4f449d4ab38862 0x2ad654f84829277)) (q (w 0x2c6a55cc3331409 0xa7a37fc5d90dfe 0xd5c23949b5936a 0xc2631f830886af) (w 0x2b0e30789750dd1 0x257a13dc6ef04f5 0x1ba24afc1dd12ea 0x161a2c7c49b0b1e))))))) (q (q (q (q (q (q (w 0x82e18782070416 0x12ca4bac4c31565 0x2b2617c8ac79cbe 0x258a565c4c30a65) (w 0x178411d46918d22 0x258e316897a8477 0x25ee21184eb0a45 0xf623d5c0eb0f55)) (q (w 0x28ba1ecc1810b5e 0x104c7774a2f8792 0x2c41f2808a959b 0x22e0eb824d15f6) (w 0x38b429381e31e6d 0x2d0c5b684e71742 0xf9609b830f061a 0x22e41db83e307a1))) (q (q (w 0x25641e543d18b9a 0x1f5245cca17057e 0xb9c3ea49599332 0x11643d183ca9333) (w 0x1e8e34e86e288b3 0x191c1604ad18cf6 0x1c3ab4ad38c7e 0x204449a876a8eaf)) (q (w 0xe8450f861e926b 0x2b564dc800e943f 0x114c65a8eb50635 0x1ece2ec87b295c3) (w 0x26e21abc4d506ad 0x1a7c3ea49b981fe 0x19e408582168d3f 0x243e132890e842f)))) (q (q (q (w 0x31a2572c26b1a65 0x3244264ae79f4e 0x143c5174aed90ae 0x8465b8821095e3) (w 0x1a36167868d1445 0x288e24d84471d01 0x11ca579c4b90fd9 0x2bd625c86ab1a0e)) (q (w 0xece68683810765 0x2bfe33e850f1a39 0x273a46fc4d511bd 0x32b2585c6791926) (w 0xa32588c0d901f6 0xb9c5b788ad161a 0x2c6e03e84ca961b 0x1e7209dc13b11ad))) (q (q (w 0x3c1398d0d08b6 0x4043d38d45144e 0x1dac08688108f3b 0x1e24001410d8b3a) (w 0x15c02483b48f4f 0xdec284841a91af 0x216410c884e8837 0x1f7c10c87dc963b)) (q (w 0x12402382a6963f 0x215410c884a8093 0x257427a8612965b 0x4ec03246138986) (w 0x5a60b489308277 0x3a59bc4c30fb9 0x15f44284b3b8042 0x1d5e3ab88528afb))))) (q (q (q (q (w 0x281a1acc3590795 0x141c5684b3f8c5e 0x1eb40678af48a0f 0x3a3d6c14f1602) (w 0x37c06c892f14d6 0xb543a74a6b84d6 0x2c0659f828295eb 0x3182175c2eb0fb9)) (q (w 0xbdc5194af395e6 0x2b5647c8ad4967f 0x2b54007819f1221 0x176433189529693) (w 0x2d365e088e892a7 0x1e3e040878f0191 0x2f5a5a8c4e51761 0x2d762678b599026))) (q (q (w 0xee25b5cc5f0fa9 0x16561db85950e82 0x256c074817713cd 0x3ec24a47419126) (w 0xa7c48782a293cf 0x135c57b8542921f 0x2dc647b8c0295ef 0x300a585cb0b0fa9)) (q (w 0x27725b8cb7101f6 0x254a053c9df014e 0x15662ec89970ab2 0xba24efca4d14f9) (w 0x130c2ec8b5f1402 0x29f66b08bf49403 0x165602380530b29 0x2dce5e9865518d1)))) (q (q (q (w 0x1d6e1c3875b101d 0x2df641480811055 0x1c2c50282c91489 0x16d419c8669186e) (w 0x181428889428b6b 0x243c31985bc8e17 0x139477945bd853e 0x243c2f082b489cb)) (q (w 0x17ec30042b5853e 0x2dfe1658f1e948b 0x5dc78f82050081 0xb4c66742058aee) (w 0x8340f68308970f 0x102c50141ed8c76 0x28bc5fd86df078a 0xa0c23282e88613))) (q (q (w 0x17644038667132e 0x265e2ec882e900f 0x280e1e58d611541 0x2012550c4491a2d) (w 0x19f451748058302 0x19c40608474945f 0x11c2060c69909a6 0xf1c2524b899732)) (q (w 0x10444a143c789a6 0x129633e85110d96 0x1012269c3e11cf1 0x4a4449440586ce) (w 0x155c15b4b8b8a52 0xade2248f270d5a 0xadc31784870541 0x1e3c3958d550036)))))) (q (q (q (q (q (w 0x196c26180031542 0x121e13983c0856f 0x11da2abcafd0fa9 0x1f52395c63b0c9a) (w 0xdec68840a7814e 0x17f45b6861e95fb 0xf9627a83e496db 0x8c2398c0030e61)) (q (w 0x138c48c4231869e 0x2e4e25f87949723 0x12b61e4850f0959 0x1492137c26f0fa9) (w 0x3841ab4b95897a 0x17ac1ee86ae86af 0x2dbc33d873b1626 0x213c39988ad0dda))) (q (q (w 0x95c56082e71c32 0x95e00180070cb2 0x312c12081311efd 0x26bc58985f309c6) (w 0xb9e33d878b0dda 0x77c42480f50b79 0x25b22dec2f50e66 0x186442486310732)) (q (w 0x17ac3ea84850912 0x1b1c47680f50bae 0x15f428383dd0796 0x2c4c17385f309c6) (w 0x19ec2de89af0e76 0x11f4376878b0d2e 0x263412b8003000e 0x213a12bc003000e)))) (q (q (q (w 0x11f42be8e19031a 0x26b43e2418d800e 0x634003815b027a 0xc35082570e62) (w 0x6360018007131a 0x1ad212bce191031 0x1bbc44442e78b92 0x3fc5da43998d66)) (q (w 0x5760ae87d4890b 0x1f52147c28f0fa9 0xabc3ea42938526 0xa4614887d4855f) (w 0x1f5216fc2df0fa9 0xa543ea42e585ca 0xa3614687d4852b 0x1f52073c27501cd))) (q (q (w 0x3743ea40d981b2 0x37e06f87d481bb 0x1f52072c0e50fa9 0x19e43ea44898ce6) (w 0x16f633b87d48a0f 0x1f520b1c1630fa9 0x9b43ea426b84d6 0xb8e17187d484db)) (q (w 0x1f520b2c1650fa9 0x5bc3ea416b82d6 0x5c613a817082df 0x1f520bac27502e9) (w 0x22a43ea428b8516 0x19664c387d48bd7 0x1f52339ca8b0fa9 0x26cc3ea46779482))))) (q (q (q (q (w 0x1b1e52e87d48cf3 0x1f5239dc7630fa9 0x272c3ea47639346 0x23b64a687d49153) (w 0x1f524a6ca870fa9 0x27743ea496d941e 0x263652b87d4930f 0xbc24d1ca590fa9)) (q (w 0x2bac3ea42f184ea 0x26be55487d4935b 0x1f524d9cba50fa9 0x2ddc3ea49cb976e) (w 0x283e5ea87d493bb 0x1f52520ca910fa9 0x2de43ea48ad915a 0x27ce4f987d494af))) (q (q (w 0x1f5252ccc290fa9 0x32543ea4a5d99ce 0x2a2e65087d4950f 0x1f52548cc930fa9) (w 0x33a43ea48ef91de 0x2b066c487d49553 0x1f52575cd4d0fa9 0x2fac3ea4b139a66)) (q (w 0x2de66a487d496ef 0x1f52478c8f10fa9 0x6e43ea4a219442 0x2e6e70687d48373) (w 0x1f525cfcc4d0fa9 0x2fa43ea4ba39c3a 0x2ea613a8df8974b 0x1f5253aca750fa9)))) (q (q (q (w 0x2c243ea495792ae 0x2eae7c987d49613 0x1f523b6c76d0fa9 0x73c3ea4bb19ef6) (w 0x4b609687d4839f 0x1f52352c6a50fa9 0x132c3ea41b38366 0x19603287d48997)) (q (w 0x1f5216cc2d90fa9 0x30ac3ea40bd817a 0x9e613c87d4976b 0x1f52051c0a30fa9) (w 0x1e5c3ea45518aa2 0x1ad635a87d48f2f 0x1f524fec9fd0fa9 0x9d463247c78f8e))) (q (q (w 0x29ce53987d4976f 0x1f522afc55f0fa9 0x2dc3ea4a7794ee 0x14be29787d4816f) (w 0x1f523c2c7850fa9 0x15243ea4885910a 0xb0616087d48a93 0x1f520cdc19b0fa9)) (q (w 0x2c3ea451b8a36 0xd061a087d48017 0x1f52496c92d0fa9 0x1c4c3ea45758aea) (w 0x24c649887d48e27 0x1f52251c4a30fa9 0x2b943ea40e381c6 0x29ae53587d495cb))))))))) (q (q (q (q (q (q (q (q (w 0x1f524b9c9730fa9 0x4343ea413b8276 0x2b4e56987d4821b 0x1f520b4c1690fa9) (w 0x2b9c3ea4217842e 0x2c4658887d495cf 0x1f5258dcb1b0fa9 0x28043ea4b0d961a)) (q (w 0x2dce5b987d49403 0x8c22dac5b50fa9 0xb9c3ea423184ea 0xd0c48b896884eb) (w 0x170412281b685cf 0x1f565d48c5c8687 0x16cc0478a5502a5 0x1b54315887b0cbe))) (q (q (w 0x54e36b85fd0bf6 0x245e2a385f506e9 0x1c5e069871704fd 0x18f40bb84330add) (w 0x51c2eb861f074e 0x10bc28a81b50666 0x184515834314ce 0x69c2df8397048a)) (q (w 0x14565c8853c8867 0x143417c86ef1225 0x1bc453083b08c3f 0x12fc2f288e88763) (w 0x183a25fc5d91162 0x12bc09045e594e2 0x35844f78a2e895f 0x2e22489c50b0a82)))) (q (q (q (w 0x28be22989698cea 0xeca52ac2cd15e9 0x1ba21d9c38119fa 0x18142e583491492) (w 0x19443268493193e 0xd261c086810922 0x87610e89210e0d 0x17642f08ed50eb1)) (q (w 0x24860a08a588eb3 0x26ea524c453168d 0x199c58049bb81c2 0xe0c5ff8c7e94c3) (w 0x2bd473c831a95eb 0xd2c46f88c70c72 0x245a21dc4530876 0x2a9c2ed87530ee2))) (q (q (w 0x21b22edc50309f6 0x3fc46648c78ece 0x10ec73c80db001e 0x11643db8472919b) (w 0x114c46684750c72 0x31c25b44598876 0x11641e585051a3a 0x11d431c863b07a6)) (q (w 0x31e229843b119a 0x21a4435875510c5 0x11662ed89188877 0x12622edc8c710cd) (w 0x135426783cb01f6 0x386c59d47b7818e 0xd3c65888c7876a 0x11bc46348cd88a6))))) (q (q (q (q (w 0x1164464886488df 0xe5c23e88110bb6 0x11dc19988cd1492 0x17cc21d8453041a) (w 0xd44007804d0836 0x834466846f08ee 0x292424c85091026 0x114c1e58d6117ce)) (q (w 0x135426784d70972 0x2f9a026c7b7018e 0x2112063c4d109b2 0x3a3c073441b9c32) (w 0x1e5c484807d138e 0x170433787f3025e 0xc1c425851915c6 0x308c0f9412f85da))) (q (q (w 0x45c5018e9d0a82 0x134410a8d6100d6 0x2f8c195873b15d6 0x12244cc8bab176a) (w 0x14641838909142e 0x63441b88950de2 0x4be4258845025e 0x24c20c6c257109d)) (q (w 0x147a12bca5102c6 0x17ec2fe8ba109ce 0x95c3f98a930dae 0x1f14218884915c6) (w 0x24cc3ad874684af 0x95c58d85c70a96 0x1b3414c83810d02 0x242427a813d1332)))) (q (q (q (w 0x3864422830712e6 0x25cc48484f50736 0x95e1838e19108a 0xbb636f831d0dd1) (w 0xb941f8819b0111 0xa3401989a3027a 0x5bc52c807506a6 0x32604080c88113)) (q (w 0xa4a0cdc60d1265 0x2b4a195c20d0952 0x30021cdc4b30202 0x2e7a1f8c3630afe) (w 0x1924149443b827e 0x142c3fe44598c72 0x48e091829e88df 0x12a60bf80f10541))) (q (q (w 0x142c35983e10f75 0x136607f811089a3 0x130c28fcb1f10a1 0x24bc33945db88be) (w 0x93409e83268c93 0x1d1e25c8aa4849b 0x1c0c16982271339 0x83c4ad42278986)) (q (w 0x15d422c88e08e07 0x1e5e71e85288eb7 0xa4235fc6bf0be1 0x2a0408a47b784de) (w 0x15cc10080328f77 0x26243dd416d82da 0x1cc41698a368403 0x1cc63fa87ef0ffe)))))) (q (q (q (q (q (w 0xa0443486331249 0x17c42b981470572 0xae63308675000e 0xae615c8f071055) (w 0xae43ef80070589 0x12e439887e90972 0x33941e283630b3a 0x19d4328816d0402)) (q (w 0xdfc2078c33001e 0xed41dd85c70822 0x33c44aa8513069e 0x22ca100c64d08a6) (w 0x8043ef8e99000e 0x30cc0078ce508a6 0x33c44aa83b506fe 0x1afc14a4201869e))) (q (q (w 0x5b4100816f016e 0xdfc619800f19ca 0x194432a8675078a 0xd3c6788955076a) (w 0xe5402a89ea816f 0xeec2e38453016e 0x33c44aa834f076a 0x1f9411687d28403)) (q (w 0x191c15687d70fbe 0x15410084530caa 0x171c05b839511ae 0xd3c28983bb076a) (w 0x2de678895508a6 0x3584100c3e109bd 0x275a116c455016e 0x5240a6863316d2)))) (q (q (q (w 0x27a0a4c27f0506 0x1e84300409f845e 0xf3421b42b98d56 0x139412288e90f72) (w 0x21c404f82b90c42 0x52416782d70fbe 0x1f4c330841d088e 0xd43f387e10fca)) (q (w 0x3c067859d0b8e 0x8b473c8ce50462 0x115405b8d6108a6 0x19d41e8422d99e2) (w 0x255422a8651069e 0x1f7a118c0b719e2 0x8b422983d1800e 0x1c100422d8462))) (q (q (w 0x35841168a5d0fbe 0x2de22a8453016e 0xf8422283d11165 0x27c15c8620845b) (w 0x1ee44bd8431048a 0x1e1c16787e50fa6 0x24fc3ef87e10fce 0x12e411683b506fe)) (q (w 0x13546b0832c845b 0x1ac6e3834f152e 0x2dc3de8cf1001e 0x4c460e42318cea) (w 0xed402881f28573 0x1f7c3f082b91016 0x1ac25c80cf045a 0x7ce2e38cd680a3))))) (q (q (q (q (w 0xed449f84ab0401 0x3fc1c18afd0926 0x1e24028422d80d6 0x2a40e54051845a) (w 0x15402b8445022e 0x144c1db88b307c2 0x19e402885cd050a 0x8c403581f31962)) (q (w 0x19d43de8cf1001e 0x1461a780b71b8e 0xf2a05bc5610a51 0x9bc32b41f388aa) (w 0x8c632d86ac845b 0x17dc1b889d90905 0x1b6c046428589d6 0x144523408d8d2e))) (q (q (w 0xec384432d9662 0xd3e38186d28077 0x6221b8cd610a71 0x7844a741898086) (w 0xdfe2158b9683c3 0x1362218c4210c31 0x113477f443780ce 0x120e504830c88ab)) (q (w 0x135627d85030785 0xfe4ad803f1125 0x136633686290f29 0x1cb2289c36314f1) (w 0x34c17346478856 0x1ab675d87f885cf 0x400a837914f1 0x1d4c39c8771182e)))) (q (q (q (w 0x3dc22586690786 0xfd453c43798c62 0x13ac15b43f58752 0x3243c788a110ee) (w 0x1bac15f8370856f 0x10fc22842bf8a16 0x10fe22f8b1e86e3 0x114637881411171)) (q (w 0x14455f83c70795 0x213c26b8671078f 0x50442c8a170102 0x114637884510306) (w 0x50450b84d7078d 0x145409743c78de2 0x10fc22881410de2 0x2e442a044d7878e))) (q (q (w 0x4bc26b83dd086a 0x50422886f1078e 0x2254422412f887e 0x10fc09786711366) (w 0x2be2097c1830d42 0x60c58f43c78de2 0xec21e3c3c7086b 0x1bc433886c50d32)) (q (w 0xf1c1ee84350282 0x32d406d8aa28763 0x110c4d581f3162e 0x2bdc2a189bb19f6) (w 0xec41708a9b086a 0x1bc41e3814107ba 0x1ad456f412f825e 0x20dc2e287d30b3a))))))) (q (q (q (q (q (q (w 0xb862058aae83e7 0x7721d8c1630519 0x7e1e2801f012a 0xbaa04ac21d0e99) (w 0xc3a10ec7df000e 0x24bc56943c78262 0x2b944f485eb1002 0x1b0c59c86c4886b)) (q (w 0x135e66680c888a3 0x69c2e186390865 0x150e16988068a2b 0x2632032c0650fa5) (w 0x30344f145c38592 0x251c71c466993fe 0x97c130814d0292 0x16c4141827f0c66))) (q (q (w 0x9862d183f68293 0xea41d080130075 0xee4d285288027 0x1f9a1fbcbe51031) (w 0x20442c45a3966e 0x1c442cb45b1909e 0x2acc3dc46998b26 0x189431682308d6b)) (q (w 0x2761c0809c8c4b 0x368a35fc6070601 0x21d442746c38282 0xf2426e46c5909a) (w 0x50c40d46f1878a 0x8a41874711825e 0xb7c2578aa88e5b 0x23c42838a91001e)))) (q (q (q (w 0x137a257c9e90d8e 0x31fc25582791332 0x4540a0804b1c36 0xf9c4f480ff18ba) (w 0x2c3226fc8f10d8e 0x7343e947318912 0x1d4e2da885a839b 0x142c37789f30dc5)) (q (w 0x28542f0890e8ee3 0x1f4c00887d70fd2 0x11643b886770592 0x1f9c07480230aea) (w 0x2ed461c81130232 0x37c3f086c30282 0x2e6c00745e18fbe 0x12244cc82908d87))) (q (q (w 0x1f7c2f086c28ee3 0x1b0e33e87a28bc3 0x23ba2f0c7690bc1 0x124c14b89650d5e) (w 0xd8457e84a68f0f 0x1ac1c180090abe 0x22b41f68b6e86c3 0xa42253c4891332)) (q (w 0x1f4a2afc63d0ca6 0x18f602d8069179a 0x1fa20b2c1650fa5 0x138c28587a190ea) (w 0x60c3f381171c36 0x178407f87e10282 0x38c25745e18fbe 0x18fc32a82908f47))))) (q (q (q (q (w 0x1fbe44187e88f77 0xd8c07d845b161d 0x10ac4c5800f0a46 0x19f402d806700de) (w 0x1fcc4d280b68fe7 0x23c42d147f38fb6 0x1fbc35087f30972 0x259c24a47f38fa6)) (q (w 0x4c4085800f08b6 0x1d433e8b3712e6 0x1fbc3f9806b0f46 0xa4a085c5e10fbe) (w 0x2fc23d1c0d904de 0x27a42518a6b0ba2 0x272c08a854901be 0x1fbe3ef86850202))) (q (q (w 0x5a23f9c9670925 0x2eb41da416985ca 0x1fd607f80fb0656 0x1f145498c511091) (w 0x280466185288ffb 0x219a3fec7d30ffa 0x4f43fe47ff946e 0x2cdc5988a590262)) (q (w 0x1f7c06f8b770112 0x3fc07d800f0bc2 0x25444d148018fbe 0x6861c086810342) (w 0x4f40d0859d0ff9 0x22452c8b370262 0x200400780df16ee 0x42c3f780fb01fe)))) (q (q (q (w 0x1fca044c7df0bc2 0x36459b81a191d6 0x4542b080df13d2 0x17843ef80891276) (w 0x36643ed40898216 0x178404488d309c6 0x1a142518a228fdf 0x1f5c07f80cf0cb6)) (q (w 0x1fce57585e10fbe 0xd8c1c68b41107d 0x1ff6421867d0936 0x1ff46cc84f30f29) (w 0x18c4223803501fe 0x1f7c309800f08d2 0x1fcc2e085e10cb6 0x2cdc06c80df019e))) (q (q (w 0x1fbc46985e113d2 0x4b2223c0890fa6 0x272c17c85551d26 0x137c40c826b0d0a) (w 0x13ce006800901fe 0x272c17c8883109d 0x20923cac8190202 0x11642ba86e31632)) (q (w 0x34f40188b6b062a 0x1b1c2798b0b095e 0x2ef446584ab0262 0x141c47884530232) (w 0x13ce35085190f2a 0x12ac361889d0fd1 0x4641648315177a 0x2c2c25788cb16d6)))))) (q (q (q (q (q (w 0x23c4363845309be 0x196c35085190a0e 0x4f45ef8528895f 0x4415a46e38262) (w 0x3a407d80ff001e 0x20dc2d186e3021e 0x1a843e984f3095e 0x4c409e803a856b)) (q (w 0xad42618119095f 0x1f7c0858089088e 0xc743c340898bc2 0x277425181011396) (w 0x42e34284891332 0x1f6c19c842d0f71 0xad62f087d30fc6 0x1f4c3ed85150f71))) (q (q (w 0xad62f089a5056a 0x1fa218ec42b0fb5 0xc74291844789ea 0x1dc2279c5e1063b) (w 0x24c228ac0d904de 0x17ec3d5416f82de 0x13d45a1887b111e 0x12ec3eb87db0fd2)) (q (w 0xd42f0865f09e6 0x5bc0078437019e 0x2243f385151332 0xd615a813d0fbe) (w 0x3fc01a85491395 0x26643ef816f001e 0xd604487e70a2a 0x155c5558a9515cd)))) (q (q (q (w 0x22a0b7c26b0cb2 0x2403383050122 0x2bec0ee408b827a 0x19dc0b489310052) (w 0xc9c0b7808b001e 0x1f7c01a89fd162e 0x4f428a89990912 0xa604487e7056a)) (q (w 0x1f7c01484df0fb9 0x2a4436387dc806b 0x12243ef803515d6 0xa404487e71332) (w 0x27a426f8b0a806b 0x22c0f980348117 0x1f7c04487e71332 0x42c12b8818806b))) (q (q (w 0x2664045884f0a32 0x17843ef803512e6 0x1ee201ac0890fce 0x25cc3f4813d1416) (w 0x2442e080288123 0x1f7c3e985e1006a 0xbd40b48b708053 0xf2c3578af1166a)) (q (w 0x1bb445684a70de2 0x266404580290cfa 0x14643ef80890fce 0x1abc68e40298bc2) (w 0x129c08486f10796 0x6e4051815b115a 0x368c00740358cfa 0xe4a044c0fb01fe))))) (q (q (q (q (w 0x1ba424d86070c16 0x138c48e408b8cfa 0x22c25a81208123 0xb7c4ac83170122) (w 0x25cc0078aa908b6 0x6fc17a83268117 0x1e4045828d02ba 0x224087806900e6)) (q (w 0x2f401a87e7166e 0x393a044c5190372 0x37c06c800f01fe 0x4c401d40898112) (w 0x22e08481a08077 0xc540ae8169051a 0xec588813105ea 0x1f9c59b8089027a))) (q (q (w 0x24628c81b9006a 0x2c4409880df0115 0xc7c70886e08117 0xec42ba89590646) (w 0x32b407f800f02c6 0x2c4403e80910116 0x2cdc044813d0076 0x14640dc80350fce)) (q (w 0x178401487df0cfa 0x219c01e884e806b 0x367a01dca371b92 0x26641d8800f01fe) (w 0x9d43f1403d8a2a 0x246443d87e513ee 0x26643ee87e909ea 0x25cc01e80cf0fb6)))) (q (q (q (w 0xf628c81b90b46 0x4c43ed8c710fd1 0xec447b8cac8113 0xd844b284928123) (w 0x37c084800f11d6 0x4f404480910147 0x168c4cc8515007a 0x28a01ec5190372)) (q (w 0x6e44b98091027a 0x146418e85151332 0xf405b4089807a 0x28e12a89a504aa) (w 0x1fa205bc4af0661 0x2dc164810b946e 0x1464379803d0146 0x1ffa051c0890fce))) (q (q (w 0x22c04882c9039e 0x2c444b9807d0996 0xf404487e70146 0x17843ef8029006a) (w 0xd606c87b68053 0x125a01ec10114e9 0x306c374408991d6 0x2dc466d8bfa8117)) (q (w 0x3bb2048c67d0712 0x1eec24b40a3827a 0x2de07f81150096 0xa420adcaa10191) (w 0x73a0b4c63b0c9e 0x5be42388490b46 0x5be0b7878d0005 0x1f9c3e3876d0052)))))))) (q (q (q (q (q (q (q (w 0x68614885bd0ee2 0xbd40ee8a5f0651 0x12e455c8478837f 0x360212bc1cf03e7) (w 0x1dac3f1816f03e6 0x1a840a3816b02ba 0x20ec5478a7683e7 0xc1a1884700c2)) (q (w 0xa40a381a70b82 0x6e4545816e84eb 0xad6014876d0d42 0x1a8442385a31239) (w 0x14464c87c2860b 0x95c2b087e31896 0xc162e08003060a 0xc1413ac2750f91))) (q (q (w 0xbd40ee824d028e 0x1db4320865503e6 0xa340d0826d0052 0x138c18ac2b50fa6) (w 0xa40f982f50dd2 0xa343b6816904f2 0xc5e0d086550c82 0xc7658687331891)) (q (w 0x190418e83170fcd 0x1e1218bc2790342 0xc762b5894907da 0x16c31e83430f99) (w 0x207455987be8647 0x217455987cc8653 0x16407482a10302 0x12dc25c83290646)))) (q (q (q (w 0x174c1c7831d1732 0x1e243e9847d00a2 0xa86277884680b3 0x51c004805902e5) (w 0x1f8c25c81ce80b3 0xa8402c851b150e 0x47415a87a7062a 0x182c37686d90fce)) (q (w 0x934303821f044a 0x157c13c81dd037e 0xa4146876d02d2 0x9b432a864104b6) (w 0xc5c0d0826f04d6 0x1cc40f987e680b3 0xa402c811d82d6 0x1954320828d0eda))) (q (q (w 0x47417a40598342 0x684320865500b2 0x16614680290eda 0x32401480070fb9) (w 0x1f8a08ec0290fce 0x1f1c3b5865504ae 0x51c0b785070372 0xa408e86a1051a)) (q (w 0x9d4276830482d3 0x9b43b7813d0fd2 0x5ac14887d30caa 0x1bcc0b485bd1516) (w 0x51c014811d0d42 0x2c7208ec059051a 0xa40b4c47d1422 0x5cc65e832682d7))))) (q (q (q (q (w 0xa4407c85bd167a 0x44c01189af001e 0xa423e8c5d0232 0x4740a08059051a) (w 0x1643e3816a82df 0x1660a08bb50fce 0x9bc00780691c1d 0x4740b783b100b2)) (q (w 0x464011800e80b3 0x135c433402398ba 0x168c292411d90b6 0x2364377875a82d7) (w 0x6dc0a38a11163a 0x11f410c85c11526 0xb94014816f8fa6 0x1ec02d89990fce))) (q (q (w 0x1640078a410232 0x5044e38c5d1242 0x2e6421c8d568343 0xa2c0b98477197e) (w 0x5ce21d83411626 0x5cc10c818d0051 0x29c58b89870442 0x41c4d780cb12b2)) (q (w 0xb7c172802908fa 0x5040898c5d00b2 0x20dc030816e814f 0x26643f382e50f8a) (w 0x1f4c0d0814100b2 0x317403f40cb8052 0x38e0a08e0f01c6 0x38c01482190195)))) (q (q (q (w 0x29e0d080a70197 0xf2a065c1a10195 0x26b41aa8531003e 0xd04037806716e6) (w 0x8640c685071c1e 0x29c37783210196 0x16416f82e50052 0x5a200fc1a10282)) (q (w 0xa423e81071746 0x317408989990fce 0x1640d0801f0282 0x7e0a0801f05b2) (w 0x1f82053c5c10005 0x3cf43eb401f803e 0x234200fc029003e 0xc2ce8b330276))) (q (q (w 0xa44238959167e 0x32e00f826b00b2 0x28dc427867f0365 0xa45bc810d0006) (w 0x1644cc87e70592 0x29c3ee40e3803e 0x32c59b80e30fa6 0x1644cc87e70052)) (q (w 0x3a45388d828197 0x1fa434386730cfe 0x9ac51b8dc90d62 0x5c3be40e38cb6) (w 0x254c142842b06d6 0x12f453987e50fb6 0xb2407184b9098a 0x51c1728b5308be)))))) (q (q (q (q (q (w 0x26643f3802915ca 0x256459f81b9065a 0x7c13580590196 0x19246718860802f) (w 0xb244a9885b12ae 0x6e41968ae5028e 0x32c4ac8b3f10ba 0x1f9c00b801f04d6)) (q (w 0x1a9200bc0591332 0x383a05ec6ef017a 0x3e407e800f042e 0x1f9a065c017003e) (w 0xa402c89990c96 0x504065811281c7 0x38c42740cb802e 0x2cfc05e80cb1096))) (q (q (w 0x5c0a0821912b2 0xa402c801f04d6 0x33c3c787e0802f 0x7e0148219002e) (w 0x1a52014c0690fa5 0x7c469405984d6 0x103404b4017802e 0x75c1298a650166)) (q (w 0xc9a00fc06f027a 0x103451a809705e2 0x1b02034c0ab0166 0x14440b409795de) (w 0x359c3dc40bd903e 0x7243e940cb8fb6 0x4c44d2852681c7 0x28c44d8769088e)))) (q (q (q (w 0x32a083c0ff022e 0x41c27180ff0146 0x3fc3b481168147 0x24643f240a38146) (w 0x19f424984e30fd2 0x3fc75488eb18fe 0x3c051c9b90146 0x343400740cb9d52)) (q (w 0x118c35687b4820f 0x4365ab83391e8e 0x253209dc9010795 0x3045f341698202) (w 0x3061c1845319a6 0xfc00cc0190141 0x4dc3f040a19126 0x5ce09b86dc82df))) (q (q (w 0x4cc007806f0f71 0x44c62e811901f2 0x24b458f41338262 0x27a457580fd141a) (w 0x4ce0b781310266 0x5be3ef8007163d 0x14fc25c8efd12b9 0x2b3a0c6c131083a)) (q (w 0x1c25841a18d2e 0x2d8c47441b39036 0x6e609b82d11d96 0x374c474873902b1) (w 0x9820dfc4bb0982 0x5c3ec41c9955a 0x8862cf83be83e7 0x3bd2112c67d15e1))))) (q (q (q (q (w 0x19ec385424d8cce 0x9d633e84ac84af 0x1cd213cc5110691 0x16ac5b442858d2e) (w 0xa8649a8adc8517 0x27a15ac0170735 0x2400f409f8b56 0xb66169852e803f)) (q (w 0xb9a16fc5071195 0x18e40f642e58cda 0xb9e2fe8a4483db 0x10d2178c2d314c1) (w 0x19ec34c4305802e 0xc5e17a86c2862b 0x56218ec665098d 0x19ec2c7415983a2))) (q (q (w 0xc8647c8b4883a3 0x25a191c5b907e9 0x1eb457940978ce2 0x93e12787d2864f) (w 0x1f4a128c2510fa5 0x5743e9415f82be 0x92612487d282bb 0x1f4a12ac2550fa5)) (q (w 0x17343e943298b92 0xd0e2e587d2865b 0x1f4a125c24b0fa5 0x1f43e9407980f2) (w 0x1ce03987d280fb 0x1f4a038c0710fa5 0x58c3e9406d80da 0x6f60de87d282c7)))) (q (q (q (w 0x1f4a0c7c18f0fa5 0x64c3e941918322 0x6660cc87d28327 0x1f4a0cbc1970fa5) (w 0x59c3e9416182c2 0x1de03b87d282cf 0x1f4a0e0c1c10fa5 0x6543e941bb8376)) (q (w 0x7160e287d2832b 0x1f4a0e1c1c30fa5 0x71c3e941cb8396 0x68e0d381a2838f) (w 0x17520b8c1a702e1 0x69c2e94349834e 0xe260d385d086c3 0x2c8a03fc1a700fd))) (q (q (w 0x5942b841a7897a 0x65c2cb438f8b7a 0xec603e83b68737 0x3a1dbc67f0fd1) (w 0xfb640a83bf832a 0xe6a1fac26b0f8d 0x18d414d439b8d06 0x18da14dc281068a)) (q (w 0x273400743458cbe 0x1f4071440d80e6 0x354c0af8b52886b 0x1a14745443781c6) (w 0x94403880b28873 0x193c0e840718106 0x2ce72f8d2b0782 0x7460c78215054d))))))) (q (q (q (q (q (q (w 0x26e0b383530135 0x1cc01481bd123d 0x8560cb8a3c837b 0x2162218c5f70861) (w 0x1fa2223c857142a 0x38643ef44778dde 0x44a23bc7d708ee 0x1cc74b447981b6)) (q (w 0x11e607c8478894f 0x12b638d8049001d 0x3a41568653178d 0x12be34181971256) (w 0x12d638d8029001d 0x6d225bc501095d 0xb446a3870700be 0x3c1c07680f3068e))) (q (q (w 0x14046bb8fb90486 0x3b41b98ef681db 0x16fc23e85011742 0x402f8b8081db) (w 0x2c52079c73f0e3a 0x13dc07487930bfa 0x2e8407985e31c42 0x12dc07682990a02)) (q (w 0x21cc2df84030532 0x1c508884081db 0x3b43668599106e 0x1c41b40ed8fca) (w 0x17d445f8b4f1082 0x3b607685010f32 0x70a1b9c1670389 0x1764193440382be)))) (q (q (q (w 0x138c3158944896f 0x246436984c781d2 0x28a265c5f51126 0x41415344df8052) (w 0x32e40a844f3832a 0x546342845318fe 0x45a27bc2d11e21 0x34c719450180f2)) (q (w 0x277c5fa800e8a2b 0x171c2a5860d0816 0x146e1c086811266 0x7ae074810103d5) (w 0x14be2dd82d315e5 0x68a298c5bb096d 0x9cc4e688f305fe 0x1f4035800f1a1a))) (q (q (w 0x1ae080811500ea 0x26c217fcc9d0225 0x305409d453f81d2 0x65c21c413b84f2) (w 0x3a4542881c84f3 0x1b2c65c84b306c6 0x217413a83cb0a22 0x214433e884708a6)) (q (w 0x5422a4c83b0b7e 0x68c15441518202 0xfd462088a90e46 0x27a400b867f04d6) (w 0x263c4f442a98a0e 0x157e2ac8a1b019e 0x2222c7c0731e7d 0xa3c06f81090caa))))) (q (q (q (q (w 0x34aa044c035051a 0x15622ccc0fd032a 0x269a2cfcabb019e 0x16ae194854b02ce) (w 0xbb419287430385 0x45408b8bfb005a 0x12341bd88eb0916 0xb622d864d0cfa)) (q (w 0x2f3a192c2010769 0x24640ce84e302ee 0x34e4051419d8bea 0x137a051c4530012) (w 0x10da245c00908a6 0x9240ba81dd04e2 0x65c0e580e3049e 0x93c0ba44378686))) (q (q (w 0x24420bac1cb01c6 0x24e0808093032e 0x146a246c73d1231 0xd6c36344df9a1a) (w 0x172607588d48b73 0xf660c08ed907b1 0x3b7a2e5ce9b0e35 0x58c146440f881e)) (q (w 0x12c63f45cd81be 0x65c2064047808e 0x1746283812c8097 0x283c13781650525) (w 0x86c0d145d38a0e 0x9cc08189cd0556 0x73438c80e28347 0xab448181ca8437)))) (q (q (q (w 0x63c0ee45d5854e 0x2af417e8271054e 0x1786218877c84e3 0x2582306c05101d9) (w 0x83e1178287041e 0x61200fc083003d 0x20e42e801704ba 0x3c12780730805)) (q (w 0x194c32a827312be 0x8542cc81970c82 0x7400d88c0850f 0xf5e16783d6803b) (w 0x100e11d86030c31 0x159c2c983430721 0x76c303864f0ca6 0x8542cc819703ae))) (q (q (w 0x76e17c867b050e 0x3a10ac0f9090d 0xa403981c10f46 0xa1e33f82f28383) (w 0xbce5258f2f10dd 0xe460cb83291145 0x1872243c5d501c5 0x13ca303c8631bb6)) (q (w 0x376c41144f385f2 0x18d600b80a30c3b 0x3c4f8840f1ca5 0x10360148073081a) (w 0x3c0bb853f0b1d 0x225a207cea90386 0xa1449f850f1796 0xaf4228453f9272)))))) (q (q (q (q (w 0x264a15ec30119de 0x329c00744518302 0x18de22d88b512aa 0x206215ac4a30569) (w 0x18e6414812f0286 0xf2c56283e31a6d 0x60c259838b0a72 0xf74518863f089e)) (q (w 0x95e285867d04ae 0xe646be86370579 0x129444482230d2e 0x8341d583dd0832) (w 0x113c15f80c70a16 0x2dec1f88450818f 0x142c5368d12841b 0x13441e542238cfa))) (q (q (w 0x7c18b42bf844a 0x13445b883cb0886 0xc5e28583990d66 0xf2a15fc399057d) (w 0x85430f84ad06ae 0x9ee13d82f90282 0x21e2198c1410661 0xd5e5d28475197e)) (q (w 0x13441cc82750795 0xe6630e88688717 0x50423c84a70969 0x14f42678d6087c7) (w 0xfc63218ab10a82 0x1b941c0864f0bc9 0x142c17c80ef13ea 0x1de448644198cfa)))) (w 0x4dc60687751656 0x887 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,6980034645),(2,391858251249393671),(3,16980287575),(5,127008962437172),(9,123616502338691271628070930),(11,1581108),(12,378322711207911430),(14,37936842579973),(15,106114483101829),(17,90720447922322),(20,9195020328),(22,5172583966336795468651365707874344),(23,604184865318429938479321612437),(26,134153036259380),(27,468425493705203782),(29,76775202215699644704063548),(30,1108003718115483700),(31,3691421703),(32,76775866388575340004229286),(35,1108003720128438407),(36,104465886683271),(37,8523364136588206456872),(38,123709488275657),(39,13825794191),(40,15369674953),(44,127005875036212),(50,1031427681042202664),(52,5111645118174024777867010040184885),(53,1148536115969843348),(54,110510113611816),(56,7674624745369370665000),(57,9195003944),(59,110510113595432),(60,9731907624),(62,13490004008),(63,7379346223155702169641),(64,16979255381),(65,8486511186332239716399),(68,609140251736408866215335043124),(69,5172633493308243056726681073467526),(70,77078356151934826311049399),(71,4685995469460384497700),(72,9445881505704490098820),(73,1040449724912951336),(74,17281444704722641977908873823422398468),(75,77380587633862830148198610),(76,31435023117832311015792677),(77,623991905946883397698356027432),(78,9408879932815282159817),(79,56630217924649),(80,378332608825958421),(81,968391030826524807),(82,382836208453361669),(83,5839167529),(86,62871743399174749788635270),(89,631419243692949433795942473878),(90,68723839246368),(91,9076766461549010280500),(92,15100813377),(93,15436677225),(94,959366782899519542),(96,9335052418626105188551),(97,8523427206779434082451),(98,8560329705974398378119),(99,9445881522747592073417),(100,8322211925),(101,7933059333877411152004),(102,968374535534575763),(106,9445881489759759859872),(107,37782363308647188701167620),(108,10000425012),(110,117107988783156),(111,10000310324),(113,1044926384022028328),(114,117107988668468),(115,954845044417790005),(118,109959686316085),(119,9408852905718818807991),(121,8052374135008961297316442509058089),(123,3837377684775725768740),(131,1040449724912550020),(133,139646366089276),(134,633901768509583003671746486313),(141,4362461216),(142,9371972933311506604117),(145,30239925477403),(150,76775866442592142153121844),(151,139103321989175),(153,100609676443681),(156,76473782561597640269111313),(157,77077581330132536032542856),(161,139103321989303),(164,287233221647558180357093531668),(168,8486470664937690087607),(169,38387121438455214327152693),(172,88255274563524378078126120),(173,522470888928092228),(174,95118829191208),(175,95118829854760),(176,125905692565544),(177,90718635196456),(178,125905154768936),(179,125905155432488),(180,1148536114761793588),(181,1135023660840239136),(182,604183958513249633632395526277),(183,16980386006),(184,774709854475821097),(185,123154966519841),(186,574473094121325366181831811112),(189,117111478468741),(190,1108007568553976006),(193,139103322169537),(194,56628540227631),(196,21460573363691889757585447),(197,8523825199),(198,77379554490038381133307937),(199,100617059360808),(200,96218475716648),(201,127005338427432),(202,100616522227752),(203,127005875298344),(204,127004801294376),(205,9371986446866886279369),(206,7932924192898811756647),(208,9445881522748867059900),(209,74357424376948135702872105),(211,68725987041312),(213,48362493268556455063363593),(215,2213848006566183337993),(217,139102583701558),(220,240187571256502969205489311790),(221,128104313167912),(222,9076847523593658114088),(223,16617317571325542482061091752693301288),(224,1099006411377377320),(225,792724804889280552),(226,1044931881714614312),(227,8560081975006121230376),(228,255046176606031419450956234756),(229,1044931881714384936),(230,1044931881580167208),(231,666601471106318388),(232,824256050333138984),(233,9076870067984168173734),(234,4575080794195117850668),(237,9408879926766491590696),(240,4279914871318385139757),(242,30240126918697),(244,572025875844210733),(245,1008924524165201973),(246,77380661398322226495414472),(249,524340),(251,609136020865038153478327918729),(256,1135030266232520913),(258,42207978913407579308308911862795526150),(260,9298059801251319365664),(261,3837386676580475330592),(262,8191322699828442882089),(263,4612154448317528793129),(264,4685968420920961056782),(266,140200686051475),(267,959349742952816692),(268,15100207189),(269,70126183859667699789512744),(270,2072790),(272,56631627538511),(273,77077507516134644034158792),(274,1153061707776221399),(275,70126146709437536547643445),(278,75566940623001156504936500),(280,68727664902236),(283,562985690569449504),(284,9076843046385531273315),(285,562993938785738793),(288,495449290224042025),(292,106114751782952),(293,97318524297256),(294,68723436593188),(295,106114751766568),(296,97318390079528),(298,106114751537192),(299,9445881522747994808535),(304,486445391383535689),(307,468430991934496847),(308,15100813376),(309,12282388532),(310,12550823988),(311,12013690932),(312,1148518521837371432),(314,1148544363515273416),(315,1144019871287615632),(316,1040449723704950824),(317,1148541614333370551),(319,32988905898004),(322,9408979014206577369281),(323,1148520721599004838),(324,4362567697),(325,56631425884201),(326,103365100077108),(327,1098981675118133300),(328,1098981675118002228),(329,1098976176620339252),(330,9002857882567748780084),(331,138003139313814),(333,157908300263999447879254377625207519387684),(336,125356607717481),(339,104465886920854),(340,77078319195390784066453545),(343,1107989974219931700),(345,33539064520726),(346,9076798001593231794228),(347,240187571662421416866759475204),(348,88517196349527),(350,5192923331761572794898169942425774),(351,9445881510103208353985),(352,74357940782199408342237236),(354,138551350501429),(355,9408979014756534509774),(364,9002812817429047550013),(367,117112081981492),(368,9076843046387410673871),(369,139100906020916),(370,55531041890309),(371,4686036005705858367546),(372,68726725247036),(373,16980295892),(374,77078245480485829779923105),(376,563009331411722260),(377,3800421137436625084476),(378,140200686117036),(381,76775866352537745550262422),(382,140200551833772),(383,87970862784565),(385,1144019871287713966),(386,120960574742580),(388,5192928284126414288241154936520916),(393,1148557006153900192),(394,631419546256495281921452195974),(395,77380661335269082463273153),(397,117107988676740),(398,68725181620297),(400,1040449723704688772),(401,3726625152293264719880),(402,623989487800172853595538489480),(403,64379912066943372080095273),(404,128108608659496),(405,8191322751509583790132),(406,128108474212392),(407,8523620431),(408,1153045212618522800),(411,287233524912201913119432843296),(416,123709756710964),(417,128108608430120),(418,50583239294995),(419,1819489987679658030),(420,128108407095337),(423,572024226576769071),(426,1031448024021835924),(427,73752776990707732131659828),(428,1031444175261311109),(431,66498779337648090234650756),(432,128108541313065),(438,15100813328),(440,1013431976714674321),(441,8560320671284064198696),(442,807170154911494033511581073480),(443,53332488675393),(444,1159777602312544090738322113390610054725926952),(446,12885696545),(447,60480388079689),(450,8560329705973458854023),(452,128108541542441),(453,9408875429215654707393),(455,8560320698773867495464),(456,1040457421293019176),(460,9298194941127789289513),(461,8560329705973257527336),(462,68723839246353),(465,9408884439714182652111),(469,1148557009174143191),(471,134702926586022),(472,1044945627757707304),(473,1040449725382860996),(475,16577388670),(478,69825901322327),(479,824250550828695592),(480,1148524020133937302),(481,224306412503116),(483,10805059632),(487,309517955263777574485663825926),(488,16980295893),(489,9076811512392852299977),(490,563017031415865413),(491,563013729055580180),(492,968343745785684009),(494,139103322218702),(495,8265042170506778247200),(497,1013427027100229672),(498,8523620417),(501,116561655931021),(502,58034601211620937035071528),(504,9445881507353623863456),(506,117110606323764),(507,9298113876332685008950),(508,59380607868976),(511,1148557008100139191),(512,27203967239142594794635270),(513,171523084306344884449166919560154700955689),(514,33249260492063837212188686),(518,8486470657789723222056),(519,4361245480440631920808846766284840),(524,633902377437118353710610129079),(525,963886877013344311),(534,3837359656632179826705),(536,486445941273518153),(537,1108011407313805329),(538,1044945625609961512),(539,571997214338024133840117080104),(540,118209782366374),(541,123704789999668),(543,15101247573),(544,9335178530960543686844),(545,436895897998598197),(547,9372081014205542219836),(551,1148557008301646014),(552,495453140528062505),(554,4501528025423680036883),(556,135800693096500),(558,74357940935342691024519315),(566,50583239688212),(567,9445881507353758130336),(569,120960574849172),(571,1157548813655220406),(572,117110270591123),(573,76473561164705937688625340),(575,1031448024693006549),(577,4362444832),(578,1040449725718405255),(579,74357498019799896817729576),(580,16980549684),(581,968391030826131496),(582,968356391780417639),(585,122060220711062),(588,1013428127551529110),(590,562979093835259945),(592,138003138920575),(593,1107994922022248500),(595,1013427027099820072),(596,30239925542919),(599,8523219990610918957096),(600,1139528367697477686),(602,824246702537998376),(603,7858875982535073374249),(607,309516445619280200825825509420),(611,64984301198781591218544663),(612,4021822604766240997454),(613,7932671966029300555829),(614,4575211414528975290444),(617,959381633353982085),(618,224308895670348),(619,69825498636373),(620,119989282180510362326441990),(623,1144041314314805449),(626,563003285842878544),(627,8523620443),(633,9408807857626910089256),(635,4362510381),(638,963875880353570880),(640,87970997739560),(643,16443416628),(649,896271856888782856),(650,2069016245399113288403397306892294),(651,37480722248663321169739820),(653,9371986446866886238354),(655,117661972037718),(661,76473782561664169179316385),(662,495453140394188877),(663,7858875980883390013481),(664,959335446885081129),(665,53332488560705),(669,8302025743298712567953),(671,77380661434350473288786113),(673,4612154448319676424245),(676,5172583969056620303807017759965225),(680,633902378470167533839113682996),(681,68725986828341),(682,9076694401208206639236),(683,1098981675117879348),(684,7858979576871576707132),(685,12483657775),(687,7858875989132344860732),(688,9664471073),(690,563017580701925422),(691,77077544414117043620905126),(692,267426484357386766872950030380),(695,1062977070777794724),(698,137999716352052),(700,139103656788055),(701,77380587552798586611278025),(702,139103255052384),(708,347129557624275221013604289479664110583942),(711,117108055777320),(714,70126220915305778919956615),(716,1148524020133584936),(719,64379912048927321551724597),(721,138552692973661),(722,562985691240636452),(724,56631426146377),(725,1040457422299242536),(728,1144053407936053374),(730,563005484463366196),(731,1148540514956067020),(732,1031442526463107124),(734,16443547700),(737,124805576106036),(740,160950643255229123010412724228),(741,117110270591112),(742,103363018915880),(744,76775866302980553704636468),(745,7859213776699468972072),(746,609136623778200762978118205480),(749,963839045975851093),(752,119687641106999201694842953),(753,119688342020209862838272041),(755,563003285440184340),(756,140202699579596),(757,120960574963764),(759,68723839246384),(768,4612176960270029504558),(769,38085258954455229361668140),(771,5172640916112701703518534288973865),(772,4686035998007666155573),(774,1031441421179740213),(776,139654017433791),(777,69827377766485),(785,8486470664937690030214),(786,563009333223923780),(787,55530907869257),(788,1787975784867209222),(794,623986767421818189221007777833),(796,1139534415010627648),(802,124807321936022),(803,558497487125094473),(812,1098981675453677620),(820,309514329076704617347842146336),(821,563000536660934676),(828,117112082825268),(837,563013731471810620),(838,68725651234869),(840,571990141984759834),(841,257522358731418487443280674820),(845,53332488618063),(847,1148555906574876724),(849,1148557008704381135),(852,5172633490890096238072543470608551),(858,9664471132),(859,1031442526463230085),(860,8523669601),(863,77077839584536922911359158),(866,1144052858045055060),(867,118211795779636),(871,4362412064),(883,70126184003803232857030790),(893,213856219611140),(894,572010484829167686),(895,1837537374222688337),(896,218254266122244),(897,61026586763311),(898,563009333559468052),(899,222652312633348),(900,224851335888900),(903,2400521),(904,1139534415145738326),(905,116009483796532),(906,1157564200911634496),(907,46733271146501),(910,1787980734951661572),(911,69827377504309),(912,906210193905181372408134221865),(913,138551351550127),(914,77077581330118790929023142),(915,1148541614467752086),(916,4575080794195117850661),(917,138003005079700),(918,11878801440),(921,1148557008569901247),(923,436889300727308305),(925,1153060604707446836),(928,70126220933327874010046517),(929,131407076245671),(930,29319845709402177295188000),(931,1153045206041075745),(932,217707194990636),(933,4612208489865736052791),(934,222105241501740),(935,224854020571180),(936,4501446953483360460853),(937,68917036422381620521672756),(938,69827377799260),(939,139103523487844),(940,37782953514402599168942084),(942,4575067281746565644332),(944,3350845),(945,1098976177224319028),(946,486445939729899561),(947,68726389776452),(953,3252551),(954,436895898267099168),(955,1013427578131185728),(956,222657145061452),(957,218259904036963),(958,217709342736460),(959,224307217989731),(960,125357211328576),(961,222108194734179),(962,990909030104334388),(965,1148557008704118973),(966,1867881),(967,53332153114644),(968,125359358812256),(969,1040437629076996246),(971,7896107236805650858016),(972,6912925781),(973,71939609689777462985670839),(974,118210990366880),(976,17046675550),(977,134151425646644),(978,135254360244371),(983,8560329707621518287023),(984,567040920524285335530618921010),(985,4612154448318535475241),(990,1098995421161267333),(995,117110606282804),(1002,116558971068469),(1013,9799082121),(1014,4612140932571314167849),(1016,9372080965826292457557),(1018,4503227309099122650508594013863988),(1019,9371513496330056687701),(1020,3837377681477190885412),(1021,563003284903239712),(1025,7637744768020833730696),(1026,463906499438387236),(1028,9076667379610174193814),(1030,8781695141206782714022),(1031,131406069620886),(1032,15436906601),(1033,1040455223410835663),(1082,8523849822),(1085,8523595859),(1086,1013427027972497541),(1087,3837386676579804168214),(1088,463922444504735766),(1089,8523849825),(1090,117111142899764),(1091,8523825255),(1093,9076838533990616522884),(1094,8254840854),(1095,69825297047574),(1096,51682885427222),(1097,3691421718),(1098,5838921781),(1100,77380661434359820144066734),(1103,1884265),(1104,3209981195393813356548),(1105,8560329707622524969126),(1106,495453140528439366),(1107,1108009218089869462),(1109,98417364869254),(1111,4362412049),(1112,68726725238869),(1113,138553499295951),(1115,1008928926104912016),(1117,1040457422434017446),(1118,1040449725517078678),(1119,69827377872990),(1120,30240126828564),(1121,139651399532649),(1122,1638505),(1124,8523849838),(1127,9408852905719019782279),(1130,19647295310230786880356356),(1133,30240126607365),(1134,30239925592079),(1137,314474553005945612848089907244),(1138,1143996227424780340),(1139,109963377451062),(1140,3320765255823988736044),(1141,968384434159108228),(1142,139100905914420),(1144,120960709206068),(1145,1148522370866495638),(1146,8560284658432313163912),(1147,118207634620548),(1148,118209782145156),(1149,1107989974219931795),(1150,3800358072196757004305),(1151,69825901404205),(1152,1044947826982305928),(1154,100617327526020),(1155,436889300727308295),(1157,4280113056093489889316),(1159,247722171512832004),(1160,116010759012502),(1161,9445881507353758081184),(1162,4095641104608263618604),(1164,8523669598),(1165,9335097462319832735908),(1169,572016533216993321),(1171,3837386691972967055367),(1172,138542827675701),(1174,968374536339898420),(1175,12282159236),(1179,905311496099233937),(1181,110513871831185),(1182,35738154696721),(1183,139103053717710),(1184,6510092336),(1185,9445881522749001547998),(1188,76171329691790631067287748),(1189,1040453574143320214),(1190,1148518521837371444),(1195,125906363392052),(1197,3691421734),(1198,69827377856604),(1201,4538421513021343506505),(1202,139653010940109),(1204,8449599697538059485390),(1205,743157713747722260),(1206,1098976176351780916),(1207,8412616123095850721344),(1208,1026920778988101686),(1209,118210990178356),(1210,68725986992145),(1211,562985691106377760),(1212,563017031415767085),(1214,454914145604223049),(1215,4095645602710534299716),(1216,6612323053149397508778612607746054),(1217,463901001410486280),(1218,125357748199465),(1221,436889300727308296),(1222,124807187562548),(1224,468427692459999300),(1226,572010485164662857),(1227,1026926276546240576),(1229,563013731270418492),(1231,454910296977907782),(1232,382843355278901268),(1234,109960827248721),(1236,3800484189480675614761),(1241,134698496589876),(1242,47833453879318),(1243,68727664844892),(1244,127008023134343),(1246,8523260544995784310824),(1247,7674566190327676371077),(1248,1108007568553975958),(1249,995364245313847404),(1250,68727664451629),(1252,819734301381148721),(1254,118209782268051),(1255,1098996520874180756),(1256,10805059644),(1257,140202833797267),(1258,120960574365829),(1259,287220224957064504800886964228),(1261,4058752127208035762198),(1264,287220224957064504802296365062),(1266,139650863194285),(1267,1108007568553951379),(1268,14295408692),(1270,1040453574143393942),(1271,1040455223679312073),(1272,118210789040275),(1276,999917327058518166),(1277,1013431426824708302),(1282,563007134804508708),(1283,563017030878896181),(1286,11208491143),(1288,8523849815),(1289,69825968529478),(1292,563000534513369133),(1294,9076870067981147463751),(1295,4990044759106894365655393764933680),(1296,990909030103826484),(1298,70428452356703584127434902),(1299,10738647173),(1300,117107921231941),(1301,468414497984487432),(1302,563005482785480745),(1303,8449599697538193727694),(1304,77380661434359821083853020),(1305,1040435979809603759),(1307,69827377725500),(1308,4990022472863264745527480802885670),(1309,69825968529446),(1311,495451489247436817),(1313,1148557007093506231),(1316,1148536116775346377),(1317,463918595878494230),(1318,9076843046387410083975),(1319,5838921766),(1321,9408911456361728368806),(1322,1842040971433844782),(1323,1139542110049198132),(1325,12819341489),(1329,1148541614467629206),(1330,869289845570257029),(1331,59378527240209),(1332,68726724976693),(1334,1148541614467727495),(1335,2535548814156867580247910194921476),(1338,1107986125392363572),(1340,454910296508121096),(1341,118209782218887),(1342,8560302679977648242821),(1343,1148541614467727510),(1345,139103657705574),(1348,56631627399206),(1350,463909248217456662),(1356,32989040255012),(1358,5838921778),(1359,59380607868999),(1363,59380540940356),(1364,118207835955252),(1369,6510313489),(1370,3984965145965395329103),(1371,864796143695265936),(1373,32989040254996),(1376,1139534415213010996),(1377,631423777459952426178917548204),(1379,122060220645559),(1380,1148539965200146615),(1381,563003285440110657),(1382,126457260597391),(1384,9445881510652762874046),(1386,8523364151434700537988),(1387,9408979022453518598337),(1388,139653278580841),(1389,125356540239926),(1390,15302459497),(1392,1139534415213011078),(1393,125358553505876),(1396,16913301621),(1398,138552828133500),(1407,140202431144086),(1409,3136320334185749331972),(1410,468427692459982856),(1411,53332018831392),(1412,4612140935321771122740),(1413,7933059321779763331124),(1417,117109935079476),(1423,15101247700),(1424,224854490431537),(1426,35738154770464),(1427,522468140417458196),(1428,3691167763),(1429,53332421550112),(1430,1035951623716372582),(1431,522470889196527684),(1435,116556621946973),(1441,8523726945),(1442,8560329651540653170743),(1445,8254840870),(1446,309512213788597724866498904108),(1448,53332421566486),(1450,8523620411),(1452,604184562939365055085472792724),(1453,69827377799228),(1454,604184562939378565884354904212),(1455,4612154448320481894436),(1456,53331683303456),(1458,1144040764491153513),(1459,563013731270230075),(1462,572014333589585967),(1464,127008492937348),(1466,1040453574143418569),(1467,968391031362986036),(1469,468430990793433129),(1470,1139528367697559616),(1471,2068966730215651793863039443591174),(1473,9335083949870810767524),(1474,563013731270271035),(1475,562985691240636436),(1477,3579096242847157248053),(1478,59380540940324),(1479,3837386691975785865248),(1480,14966317159),(1481,20771540404126717533374164031489867782),(1482,563003286044237856),(1484,1031444175731146949),(1485,118208238608436),(1486,4280113054993441464356),(1488,8523595835),(1490,117107988676660),(1491,7674732831760427630725),(1492,116558232870965),(1494,108312969494662),(1495,68723839295520),(1496,1148518521434718260),(1497,631425591586592153365460287678),(1499,9372085527150213128245),(1501,8523726907),(1502,76171329655755785862004884),(1505,68723839180832),(1506,68725584339004),(1512,8560329699926614810760),(1528,70126110207819738898301060),(1529,70125962606845551457730696),(1531,70126110207823587592184006),(1534,77380661434351023514378446),(1538,139654017458350),(1539,3837359659931050475552),(1540,3837386693622905561120),(1541,1067478469435760772),(1542,53331616145440),(1548,117107988775046),(1561,14295408774),(1566,609136020865038158979241525385),(1567,74357461319984126635270238),(1573,53332622778400),(1575,118210789040294),(1578,1842018980395655174),(1579,53332153114679),(1585,168797335660611563254209177688466352390150),(1592,69825498521632),(1596,53332622934089),(1598,720658413684662405),(1603,463901001746030614),(1605,968391031162069127),(1607,1098999269653364869),(1608,8449631216137508806790),(1611,73752334192277772777603220),(1612,6510329873),(1613,43985364631620),(1614,10133889077),(1617,4280086022948169146423),(1618,8781695141208057897161),(1628,1108003719927685270),(1631,1098995421161300116),(1632,1148544913002610895),(1636,1108007568553951367),(1638,69827377766487),(1640,57179973738535),(1641,1139528917520589001),(1647,532497),(1648,1031448024156020871),(1649,8523849831),(1654,123709488226439),(1663,1153045214564843713),(1665,138554371571901),(1666,1108007568822427783),(1667,7268503610982702424105),(1670,127008023060627),(1677,6510092348),(1681,110513200824455),(1683,9076667379610442629270),(1684,752158319288533062),(1685,1148524020133838998),(1690,13221675141),(1694,122060220833975),(1703,139654017433777),(1705,1040435979809603750),(1709,1837528577726980174),(1712,123709689569481),(1715,53332622778385),(1716,7383104136294711827751480903393321),(1717,122060220711095),(1719,16040902799),(1722,53332153016352),(1726,1148541614467629239),(1727,12684107808),(1740,563003286044188745),(1756,1148557009173881015),(1759,1139534415213011092),(1760,81917307691044),(1761,122602056654880),(1765,70126110207819738898407560),(1767,454893802491289620),(1769,1837521980522930254),(1773,56628540252201),(1775,9408979023553500029150),(1777,1153060606586691772),(1779,33539064520742),(1781,4058752127208774099017),(1783,40545916528959928319303275651009159238),(1784,77078356151936474907336882),(1785,54432000286740),(1786,118207634522244),(1787,14429642884),(1789,121502545084448),(1790,4280113054993777008708),(1799,123708011348104),(1802,307042379040186887255003611212),(1803,122060220457095),(1804,8523538487),(1809,69826370789398),(1810,30830486416546749686530052),(1812,123709689569425),(1814,53332622811168),(1817,30829305680793252013326340),(1819,1144037465621504206),(1826,27203967239144242988359686),(1833,122060220588179),(1839,118211661512887),(1840,2353007120167293719528285115924486),(1842,572024230133956687),(1852,120960574890117),(1853,1022421581635739802),(1854,9076870068535266394151),(1857,963883583378350217),(1863,10738622600),(1871,14966317181),(1876,118211795378312),(1877,118209782218888),(1880,69825297047590),(1881,1139534415213011140),(1884,53332622778433),(1889,4685941425714160394281),(1891,4280113054993776877613),(1892,118210252169382),(1893,1842007985816510510),(1903,1035941177416278183),(1906,563006585048571945),(1909,4021845121114304888878),(1921,14646962515047495122948),(1923,4362567721),(1927,563006585048834121),(1929,8389140525),(1930,60480119504941),(1932,549472143847890970),(1935,30829748429675369062522886),(1944,68723839246377),(1945,6510092329),(1953,4279937392065435312169),(1955,3726625148993387438100),(1956,905332389907071057),(1957,468418345805676589),(1958,9335115478367811158180),(1990,6752310062980900307046),(1999,292763115857453076),(2004,8560329690577946796126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a425c8d7f0d91 0x12b64d28173094b 0x2b3422d85110d51 0x2c4007804f1ade) (w 0x1c60ca825100e2 0x1c420e81370949 0x1a5c25682510386 0x110c40c407184e2)) (q (w 0x2c640e8815102e 0x5843f080710fb1 0x40413881bd0bda 0x173c337867d0162) (w 0x29d447640718df2 0x1c43eb810100ca 0x1c637c867d0b9e 0x10e436d81771471))) (q (q (w 0x194c32885450c8a 0x15b2058c1010cfa 0x6f633785ed02c2 0x1296139845b1be1) (w 0x12ce0148073001d 0x7ee0fa81fb0399 0x1a5c25284b3095a 0x2122256c10104e2)) (q (w 0x2a2410583f3037e 0x10e41b18edf02ee 0x12b431f86410936 0x5cc294852709c6) (w 0x9c40de81df0cfa 0x5ce4d280bb0202 0x356c0aa8c550391 0x2acc4858c0706de)))) (q (q (q (w 0x267c13081351932 0x209c41787c112de 0x6f44d281731052 0x198405d810104e2) (w 0x200c02780aa826b 0x9440e681cb03f2 0x4d43f040ab80f2 0x1c408082710156)) (q (w 0x1f5c37c80bb0162 0x20fc221884a80e3 0x1c6038885d1062 0x5141288d7f0405) (w 0x58437c85ed0262 0x1f641f5810104e2 0x19bc2f681610ae6 0x40413886f90b9e))) (q (q (w 0xefa055c0bb0162 0x37ea09ac5d502be 0x7c412886c9134a 0x1a5c2528135039a) (w 0x4d613881fb0cfa 0x2a2441e84431091 0x5dc36d849b06c6 0x18fc32084390556)) (q (w 0x9c40de867d026a 0x2ec05887d90202 0x4c405587e10df2 0x1f5c03887e5081a) (w 0x1962038c6f905d6 0x29d44a688ed02ba 0x2ae244867d0202 0x2c607c80d90581))))) (q (q (q (q (w 0x4d6135896d0969 0xb045d880df077d 0xa4a0a2c67f0162 0x424007815582c6) (w 0x2c409a814501fa 0x12243eb826b0cfe 0x1c637c8071026b 0x4160ca81051259)) (q (w 0x2c1c1198b2b0371 0x5ce186830f0596 0x1f843ec81370fba 0x6fe27e8828837b) (w 0x14ca09ac1bd0269 0x4d440a881707ee 0x17340f881cc8393 0x484554800f00e6))) (q (q (w 0x7640ae85bd0b9e 0x4040b48105028a 0x5140e4881c828b 0x1c60de8071044a) (w 0x5a640c80031035 0x72600184c30f2d 0x72441b8d751089 0x6fc0b481330fc2)) (q (w 0x6f409a87e700e2 0x2c841e140718176 0x6e616581b8826b 0xc340c28b071656) (w 0x4dc12e8443107e 0x13342bf8036837b 0x3b2c6ad84e90c32 0x346c6068c4b0a52)))) (q (q (q (w 0x9740c2895b026e 0x6f441b884b0856 0x4a0e4c6a10176 0x2c12009c0d108ca) (w 0x7e63848401002a 0x230414f80f101d6 0x2cac6068dd30026 0x7ee215825d0a52)) (q (w 0x3d2a101c5f70809 0x7e46e941e383c6 0x4c4d041f98976 0x80c6e9840103f2) (w 0x4a407585230976 0x7ec449803f024e 0x20c441381278856 0x2ec03881c91052))) (q (q (w 0x6f42a9884c8393 0x10ac5c58d98837b 0x20a441381f98986 0x1c40e481bd1066) (w 0x112c32383a8837b 0x2304236846b002a 0x72633080d3003a 0x98419c86170751)) (q (w 0xd1c03181590616 0x1c1c386872f0e92 0x13dc07586fb0e02 0x256c66f81871126) (w 0x56612e81c9030a 0xb4c2a180eb1cc1 0x5640c3889309ee 0x217441d882d12b6)))))) (q (q (q (q (q (w 0x97433081bd108e 0x173a0dec0710176 0x7ee0e181cb02ca 0x7ec0bb8de705b9) (w 0xd43af800f0052 0x8a416487790b9a 0x1dd45958c0d0906 0x122409b89411a36)) (q (w 0x15d436f42038fce 0x80e56582028417 0x379c3198b8f11d1 0xc340fd8177053a) (w 0x2cac08d8229047a 0x2ec09b8941160e 0x20fc66f87c300f2 0x13143ae42038406))) (q (q (w 0x7ec0bb8de711d2 0x91c24f87c500f2 0x14a4114823d0466 0x250468d8c0d1896) (w 0x80c41b842b026e 0x1f843ec8071037a 0x6f620f869a80e3 0x1f5a0fdcb8b0a45)) (q (w 0xb1c1d5880f0202 0x8ce494830c8407 0x208c08081170262 0x80c11ec9d30966) (w 0xaf2123c071163e 0x113c1d581ed0c16 0x142c3758697058e 0x2ec0ac824684c3)))) (q (q (q (w 0x45a0acc7e50fb2 0xb4c3eb810113a2 0x442123c9d30966 0x33c05a8131193a) (w 0x274c2598247170e 0x1f640ac8071163e 0x10c43558df282b3 0x5643ed42bd8b52)) (q (w 0x594084832a82b3 0x9842378411101e 0x51437582c70756 0x98628582750fce) (w 0x98416ec21d15d9 0xf2a130c15900e2 0xdb43dc83710a76 0x1c4c11142eb99be))) (q (q (w 0x138433583c5019e 0x1f8c0b282eb0972 0xcae28582750d42 0xa40488535022d) (w 0x1734175800f01fe 0x9d4787832b0592 0x5643f2850b13a6 0x8643ef807104c2)) (q (w 0x1f743ed87d900e2 0x281c30a8dea80e3 0xbcc31686310bde 0x5661ee8a308123) (w 0x3b2206ac24f01a9 0x36e417c860f043e 0x1f5c175ca4304c3 0x359c271858885e7))))) (q (q (q (q (w 0x193c0e6801f0f9e 0x9c4479815f049e 0x40472f800f0966 0x208c17c84f3042a) (w 0x1c433e82f310be 0x2104175881685e7 0xbce03882f305d7 0x5c05d81270fc1)) (q (w 0x1f9403882f30fb6 0x2864167874e824f 0x18cc31585f90d62 0xe9c01c85850b0e) (w 0x1df41e184d906de 0x366418e81bd09d2 0x197c40e84c30856 0x1f844ba87b88073))) (q (q (w 0x4040078271003e 0x5c01c84f3042a 0xe605d87db0fca 0xdbc078818710fd) (w 0x18a41e785e0830f 0x9745e28abb01a2 0x18a415e8b9285e7 0xb5c16780830e92)) (q (w 0x197c18e81f905e6 0xe405d8017030e 0x20c0fc885c8107 0x5c09380390fb6) (w 0x1bbc15f403980e2 0x1c41c580388107 0x236c58240398fba 0x1aac2b4401d803a)))) (q (q (q (w 0x1f7a038c4bd098a 0xe405d81278006 0xaf62d6883a8073 0x5ca01cc0390fb9) (w 0xe403e8eab0262 0xbce3eb87d90fc2 0x2cac58381b90619 0x9743f28185026e)) (q (w 0x6163f082f30fb2 0x31a0dcc42316c1 0x91c11e40c78dd6 0x24a455d423d818e) (w 0x31c3f34247818e 0x2d409882fe85e7 0x8f412380cf05e6 0x1f743ec8039030a))) (q (q (w 0x5ce09b8172830b 0x21a211ec00310a2 0x169c42e8a83044e 0x61411e859d1022) (w 0x91e2268750847b 0x8f60c28b1f0479 0x8f441885a7037d 0x24bc1384185830a)) (q (w 0x6160c287dc847b 0x224071821311d9 0x12241968165039a 0x2ac3eb421380fa) (w 0x86c0b1800e8157 0xfb2179c0ff01f6 0x1ac21c80df01b2 0x2e32035c81504d6))))))) (q (q (q (q (q (q (w 0x51c2a383750c2a 0x1df404487e30ee6 0xc3459581b90592 0x122400183971282) (w 0x84c4b98131160e 0x1f9433e87e112e6 0x2260c280390fce 0x4c408d8bc30e89)) (q (w 0x197c2618b8512e6 0x61401c80890fc2 0x84e19f8dfc8113 0x22609380890fb1) (w 0xe2093c0cf0e09 0xad46be432b818e 0xad6285867d0fae 0x22401c80b912e5))) (q (q (w 0x2d34310433f830a 0x3a1a3c8b107f2 0x274c06f8109119e 0x7f412c81c286e3) (w 0xeb43918033034a 0x3c3fa81630b9a 0xc2407f82f30a6e 0x4fc1b8869f022a)) (q (w 0x19f403e89d312e6 0x61419580390a16 0x61419f806b0532 0x22458f80390112) (w 0x130c4cd85e680d7 0x1f7444f806a8113 0xa9452d81c280d7 0x38c02b821a830b)))) (q (q (q (w 0x92410f81ca80af 0x1a5c39988990dc2 0x279c47541a58dda 0xeec1dc8353005a) (w 0x14a4292841d09c6 0xcb433e81a50b46 0xb6035803900fa 0x9540348027001d)) (q (w 0x15843ea81191d1e 0x6943f0802d0262 0x1ac196807d0cfa 0x1f943cc87df0072) (w 0x1c04075829e805b 0xb942a3877d124e 0x9743f18b2b0372 0x327408b4069960e))) (q (q (w 0xe403e80690262 0xb440887d70fc2 0xafc58f402d8fca 0xb6035802d0dde) (w 0x1a642e879910a1 0x6240b082870ab5 0x160c2c0856f02ee 0xf5411889150bae)) (q (w 0xccc31686310896 0x11b42f382cf05ae 0x197c26182990112 0x36e40b587e08113) (w 0x63c09884e30c1e 0x4043ce8ac71972 0x19fc01c8e5f1d92 0x5ae016806b05f2))))) (q (q (q (q (w 0x1bbc077837b0831 0xb4035803902d6 0x26c067808881df 0x16640d2800f15da) (w 0xb433f807d042a 0xc42a806b00d2 0x22601c832d01de 0xba4316827d08d1)) (q (w 0x176c4db85d916be 0x214c16e80030cbe 0x3bc03480030112 0x3c1a986e680d3) (w 0x204403e82150b32 0xe403580690b3a 0x3bc58f80ef005a 0x21a44528864805b))) (q (q (w 0x1ac01680168073 0x5cc3ec402d8fba 0xfc2418b7e80d3 0x4dc4a08d1b040e) (w 0x1a43f0406b92b6 0x209c2df81be80d3 0x40402584868113 0xca42a580c5032e)) (q (w 0x3be0b987e08137 0xc545268055090d 0x19ec2a583291146 0xd642b8416b832e) (w 0x5ce53f8aff0c7e 0x1f5a0d2c6eb04ad 0x5cc0fec0e91126 0xe8c2858b7102ce)))) (q (q (q (w 0x1a4016854b0652 0x1f8c2a187e682e7 0xb40b98add034a 0x1a20b9c7d900d2) (w 0x27e20b9c173163e 0x65c034850b0202 0xb2103c02d02e6 0x5bc576421f82d6)) (q (w 0x16fc10f88530a86 0x5cc10387771072 0x41a0b7c0690432 0xe041a183b106a6) (w 0x4ea0b9c8bb0332 0x4ee1c0834300fa 0x1c92103c02d02de 0x10d40e581ef05fa))) (q (q (w 0x87e0cb834300fa 0x20ac10f8c571029 0x5bc10380ef105a 0x16540074207805a) (w 0x2745318a7d08b6 0x2c7c04ec9ef0702 0xb40b78343040e 0xbe40cb8ec882df)) (q (w 0x81e0b7802d0fae 0x3ac00e842b0d25 0x15dc4ad803f1126 0x7601682070b7e) (w 0x2b5c0d0850f09b9 0x1bb43c5866f050a 0x1f8400e87da840f 0x1f7a00ec02d0276)))))) (q (q (q (q (q (w 0x76c3eb42318192 0x95600e816f005a 0x9543f08c570fbd 0x4ec18b401d803a) (w 0xd0c04e42558dde 0x7412a8b1e813b 0xa3200ec02d02de 0x5942b6802f0d76)) (q (w 0x1f9a0b7c4890a96 0x207a055c01d0156 0x95640e88171612 0xa3212bc26b04f1) (w 0x15c401783e91a06 0xca40b285bd0ada 0x95c12a82598a96 0x2ac00e802d0d42))) (q (q (w 0x175c19986248157 0x5942de856d0ae2 0x4ec05542558a96 0x16dc2a840ab805a) (w 0x5bc1d1802f1236 0x12242a5832902ca 0x159c171847a82df 0x267c2b183630bae)) (q (w 0x12ec3ed86470672 0x1f6a13cc4890972 0x5740dd82790ff2 0x2b7432f87e3028e) (w 0x2ac14c87e702de 0x6ee016813b003a 0x9e62158339143d 0x23b40ee826d051d)))) (q (q (q (w 0x1f0c128824b04fb 0x12240e1822904f2 0x3c47685cc8497 0x1e8c12581990326) (w 0x1a5c33d81390376 0x1f8c24481c115ba 0x2ac14c87e702de 0x4e6016813b003a)) (q (w 0x1f6c651833906f1 0x6e4186848311d2 0x84c09b811b1656 0x15dc3f181390a8a) (w 0x5bc56e865f08fa 0x1f9c05582990276 0x4e63ec802d003a 0x28fc0ab870f00c5))) (q (q (w 0x2a7c1b483fd0bba 0xc8c2108015133e 0x4e43f040638672 0x173401a800e8273) (w 0x16442cb819914ae 0x170c18640358912 0x151407b8137028e 0x10ac4cf8363006a)) (q (w 0x1f6c016801d0cf6 0x4ec0b78add0fc6 0x1f64016801d0532 0x2ac3f381390fc2) (w 0x189c0318378806b 0x18e19c897d0ff2 0x1f6a09cc32904a9 0x4e409d87e31612))))) (q (q (q (q (w 0xd4261801d005a 0x143c1808ad082af 0x17c41e581d703b2 0x15b41c783a307d2) (w 0x152c19481650b7a 0x1be414c801d005a 0x1d4c05580350d42 0x55c01a801d1076)) (q (w 0x8c401ac02d0276 0x20e403188528157 0x22409c8add0006 0x5a2031c4c30aee) (w 0xada0abc13915b6 0x1e3c00d88a116a2 0x6e32f885302b6 0x130c2ec8127039d))) (q (q (w 0xe5c26181390036 0x130c031821f02ae 0xd400e802d0156 0x6e00e80170fc2) (w 0x1bac24486a302b1 0x1f9c01ac50b0cf6 0x18e016801d0036 0xb400e82570fad)) (q (w 0x96c0bb829c8157 0xd740128295038e 0xfa42f881f503fe 0x16f42b68571005e) (w 0xb42a5832902ca 0x49e186882e804b 0x49c2da830d104d 0x173408c82c90262)))) (q (q (q (w 0x142c5b880df00e6 0x18c0558025013a 0x74016809d006a 0x5c00d8b1f0036) (w 0x287200dc7dd003a 0x14b401b83370be6 0x65c76481da803b 0x2842d2402585f2)) (q (w 0x742664037970e 0x36e43a18d2a803b 0x2761b7890680c7 0xbac142810d0c0d) (w 0x1a400d86a10dda 0x28600d80ef0b82 0x1f5c08080630fb1 0x18e07780a10a22))) (q (q (w 0xf141bd840b17ed 0xa145fe89430712 0x286376867d0036 0x28428882610fad) (w 0x18e07780630fb2 0x18c050cddb0fc9 0x18e00d80810fbe 0x6f427484d90ef9)) (q (w 0x130c6cc831d013a 0x33c4b5802e8103 0x96c320813d021e 0xf043e786450fd6) (w 0x10cc17c8101042a 0x26a404088651046 0x1f6c33e801b0cbe 0x1a400d806306c2)))))))) (q (q (q (q (q (q (q (w 0x1a456487d680c7 0x40449d87b88103 0x2042718c990fae 0x1f7a031c06300d2) (w 0x18c00d8069814e 0x28400d40638fca 0xd8c5bd406380c6 0x3441a240818926)) (q (w 0x18e03187e08143 0x2ae03182030fcd 0x6c0558f310fb1 0x202041c0630106) (w 0x142c0418c8701d2 0x1f9400d85af00c6 0x20458f80628103 0x1bac23782c680c7))) (q (q (w 0x15941678f188103 0x10c0da822f0c02 0x1364390805d1316 0x4943bc877d0f52) (w 0x366418e81bd09d2 0x10e2e0842b0a52 0x3bc3eb83ff0fb1 0x1ee409e83128107)) (q (w 0x2ae2718c990fb2 0x1e2c1e086410341 0x2ac3668715105a 0x144428783cb01de) (w 0x1f5c08080630106 0x2ae17c80b28107 0x10a041c0830fcd 0x40405540438986)))) (q (q (q (w 0x209c021882c8157 0x1b344a58f310156 0x275a021c1010aee 0xda41d340ab8c52) (w 0x3a059c42100ba 0x67c02789a514ca 0x85469587930f3a 0x148c29281310fb2)) (q (w 0x3bc3f081010986 0x20c02184e30a22 0x10e00d80630fae 0x2aec14084650131) (w 0x1f8a041c25d0cbe 0x1f6410386ed021a 0x1704077801b00c6 0x32744a540998036))) (q (q (w 0x10c03180990fb6 0x1bfc53740998fce 0x7ec38484230852 0x29412e84a903f2) (w 0x264086c4c30142 0x1d2a04cc01b0086 0x315423187490efe 0x49e32f8abb0156)) (q (w 0x1d243bd82470e01 0x49e09382cf0d4e 0x284380868d0e91 0x53c2328a0482af) (w 0x7940ab81271b9e 0x170424e80a50952 0x2643f0412784ba 0x328c23083a08133))))) (q (q (q (q (w 0x8e20abc7831ad2 0x267c1a480f706c6 0x1df40ab854f029e 0x1bec38087070f3e) (w 0x78c0ea82b301d6 0x7ec0bb80830976 0x197c1cb842b12b6 0x170425480a50aee)) (q (w 0x1ee2041c1e504ba 0x1bb46f183b3087a 0x1f643f3878b0fb6 0x18c33d8c990106) (w 0x138c07780430036 0x144428783cb079a 0x6c021810d0132 0x17247a140438fc2))) (q (q (w 0x12a44ad81791126 0x244c18b408384ba 0x1f9a04cc6ef0282 0x2643ec801b1e62) (w 0x1f7c0218063034a 0x6a021c01b014e 0x10c0f987e11e66 0x543ac834680c7)) (q (w 0x114440289830bf2 0xb342e08f130486 0x1afc36f40999e0e 0x3be327826d1766) (w 0x3de02182b500c5 0x209a040c0350101 0x22bc122883111fa 0x299c2198996821b)))) (q (q (q (w 0x243a0abc8af104e 0x2643f241599e26 0x3a463e40998fb2 0x4466f81590f72) (w 0x55e122815682b3 0x2dc406f81590fb1 0x26628580170132 0x17040acc20d0fc9)) (q (w 0x20404c87e682b7 0x3dc03180430036 0x17cc22887cc8103 0xd41d580c7021a) (w 0x170407b8043002e 0x18c040813f0036 0x2e40ab87c0806b 0x35843fa4099827e))) (q (q (w 0xe044f7894b00ea 0x56c5b880df0132 0x19f404080350fce 0x10c00b850b0036) (w 0xba01ac0f700c6 0xd4034402f931a 0x19a200dc7dd0036 0x180430d40358ff6)) (q (w 0x6041fd84f90c06 0x26d4448826302f2 0x3d454e8a4f1e26 0xaba021c2430b82) (w 0xbe441940638202 0xb3c5b340699046 0x29432f80828103 0xd611580348133)))))) (q (q (q (q (q (w 0xd205cc14f0535 0x4dc4a08baf046e 0x1af405b8b0a806b 0x37d205bc8f113d2) (w 0x31e24a8cc9191e 0x312c29484e30972 0x205440b81370856 0x1be43388453103a)) (q (w 0x5f4664808a81eb 0x1102045c4530cfa 0x33c1f48abb0592 0x19c426d8cbf08e2) (w 0x43664e849481ef 0x114c33e80f70bd2 0x2dc0abc6970036 0x6c33e86f901ea))) (q (q (w 0x138c0f680c6816f 0x19f42948c4b0972 0x4dc215801b08a6 0x207440a8817018f) (w 0x19f408640f5816e 0x224a086c01b08a6 0x61c5c385a50032 0x117c063885d10be)) (q (w 0x31e0ab80bb0036 0x117c06380371081 0x2dc3ec81570036 0x2eb410540c781ea) (w 0xf2c0be8cc90822 0x27a41f385d30bd2 0x2dc06386c711e2 0x6c229867d04ea)))) (q (q (q (w 0x17a4060817c816f 0x157a063c67d19a6 0x205405e882305a6 0x5a675488ea81eb) (w 0xfbc1008033076a 0x2a64067814708e6 0xd2c363807d1576 0xd2c36380f5058a)) (q (w 0x1be457482250796 0x29240288811018e 0xce00d80b7072e 0x23ac007806d0769) (w 0x2ddc3c288850402 0x1b61e5834b08a6 0x173c49481611705 0x121c098830d0ca6))) (q (q (w 0x65413881170aaa 0x340048c8b008e 0x6c3118101028a 0x34f413a85e90cfa) (w 0x6a006c0330036 0xf7a05bc0331a7a 0x40402381170262 0x138c33e801b0c46)) (q (w 0x36019800d016e 0x1f40bd8169092d 0xcc00684530202 0x208a006c67d0036) (w 0x1adc40f40339126 0x157c4e98c33001e 0xb4c449845314da 0x198400d872701d2))))) (q (q (q (q (w 0x377c39380e90066 0x19f400d817d0822 0x2052023c01b1a7a 0x2ec02386231126) (w 0x88c39380e914da 0x3a023c01b08a6 0x1d9c3f1835b13a6 0x27a428389cf0666)) (q (w 0x1f9400d845314da 0x9ac0aa40b78fce 0x11c05b40f591f2 0x88c0be84111bbe) (w 0x6c229867d001a 0x5f42458392808f 0x2de023867d0036 0xccc08c872b05d9))) (q (q (w 0x30cc07d89910966 0x122c24a83630822 0x19f440e881702fa 0x18ec5de414588a6) (w 0x4340a2408b8116 0x2ec023801b016e 0x6c69e80470716 0x92417a8ac2816f)) (q (w 0x2dc00b4145849e 0x4f435a4047808e 0x38473c80230972 0x6c007807d081e) (w 0x13400687d701f6 0x332452481450036 0x2704026800d08a6 0x1f84023801b0cfa)))) (q (q (q (w 0x34f4023801b009a 0x153411640238036 0x1b402888eb0d3a 0x1244011850716ee) (w 0x11c0268a49018e 0x8e00d84530cfa 0x1dc19681670399 0x330449f8c8e808f)) (q (w 0x1b6338845316e2 0x125203bc5531029 0x6c33e845303fa 0x51606782f0816f) (w 0x55600d8d3d016d 0x2dc407781631625 0x8c03686f90cfa 0x55400b801b02aa))) (q (q (w 0x3c07280f481df 0x65c08289cd125a 0x204c1ab40f58a0e 0x3bc283845314da) (w 0x6c011815501ea 0x1f842a987d88047 0x11745de40ef8fce 0x23ac5d28a2104de)) (q (w 0x2ddc66484910a9a 0x55c3eb40f580a2 0x114c24a80e90066 0x1da019c67d0036) (w 0x22a0aac033021a 0x125407d800f01c2 0x19f42298cc904ea 0x205c39b87be8117))))))) (q (q (q (q (q (q (w 0x22c17a889314ca 0x3c074836302aa 0x114c664849501f6 0x6c0be8acd0046) (w 0x152401986a10cfa 0x117c23e8393078a 0x19f4664817d0046 0x218a045c01b08a6)) (q (w 0x186425b897116f6 0xbd437485f30072 0x10741f08445003e 0xe24077863b0776) (w 0x39e43de835100ea 0x22c52480c700a2 0xd8c07d800f0b82 0x19f40be84951992))) (q (q (w 0x7e011801b08a6 0x10ac4c88a2903f5 0xe62e088411046 0x1704045c4b7103d) (w 0xd8c0368039021a 0x38435b867d02fa 0x7c5ba802316e2 0x14c442f40398036)) (q (w 0x38435b803910b6 0x8c00d806d16e2 0x7e00d8d3d003e 0xe63f1852f0fb1) (w 0x1b1c1b183331321 0x171433e801b02fa 0x209a036c01f0046 0x5c011806d1e66)))) (q (q (q (w 0x3043f3406d803e 0x114c33e806d0922 0x2ca4384406d8036 0x1b407481a70786) (w 0x3ec664800f0022 0x109420f8453092a 0xccc1d2805d0742 0x5f41b1801f0d8e)) (q (w 0x8c2e2867d0036 0x4c41c380ac80bb 0xd402e88310f82 0x10b410b802b083a) (w 0x3ec00783a1151a 0x33241b1833301d2 0x19f40be86c7092a 0x1b400f801b08a6))) (q (q (w 0x5c3eb80230b8a 0x8dc487402b803e 0x3a407d800f0022 0x209c24a8cc9026e) (w 0x6c229867d002e 0x7c01588170046 0x2dd407a402b80da 0xd628384530cfa)) (q (w 0x1a8401a8d3d0055 0x1f8400f801b00da 0x38435b808a803f 0x114c53689d3001e) (w 0x1c9c07480331126 0x8c2e2801b003e 0x4fc5d3800e8057 0x1f5c54687cd13a6))))) (q (q (q (q (w 0x1c9c07483a500c2 0x273c19984070826 0x32fc1e5881306c6 0x2e942838475099e) (w 0x19f40be8a6d0056 0x7c2e2801b08a6 0x2d740ac402b8046 0x261405b85070bd6)) (q (w 0x274c00780e10d6e 0x205c2298a6d0046 0x6c00f804d0056 0x25a00fc01b1a7a) (w 0x3ae440a40238a7e 0x7c28584e3103a 0x6c34b80f68057 0x20cc09b82328067))) (q (q (w 0x114c015803310be 0x143c1e5850b0036 0x8a015c01f0a22 0x114c34b84db0dda) (w 0x3aa460c81188047 0x1f3c03c813d0067 0x8c42f848b1ace 0x142c271801b0056)) (q (w 0x7c288850f0796 0x5440cb82a68057 0x136c04680358202 0x143c1e5801b0ce2) (w 0x1761cb801f0a22 0x142c42f84e31d71 0x186015805d003e 0x17403080690069)))) (q (q (q (w 0xe5c00d802b0532 0xf2c26d88f08057 0x6c00f85110a1e 0x2072015c02b0fce) (w 0x117c01b405d80ee 0x7c285802b00ba 0xca015c7d90036 0xce098856100f2)) (q (w 0x7c271801b1896 0x142c00d848b0fc2 0x2b52015c02b003e 0x4040cb858f139a) (w 0x142c00d8453001a 0xbe401a4037803e 0xac1cb801b006e 0x23e447d800e8057))) (q (q (w 0x114c4f48cbe806b 0xf2c01580378a0e 0x6c00f85110a1e 0xdf46e1801e8057) (w 0x1861be8c4a80bb 0x143c1e580230fcd 0x17400f801b0a22 0x1f8c25c896880bb)) (q (w 0x114c21584b70a46 0x17428785110036 0x7c271802b0b8a 0x8ec03881488057) (w 0xda02ec3d70856 0x144428783cb0056 0x142c3f0801b003e 0x323c18d402b803e)))))) (q (q (q (q (q (w 0x26e44208671197e 0x1f62036c4530276 0x149425c806d016a 0x142c271801b001a) (w 0x7c288850f0796 0x123c192400d8056 0x32c036c17b1cf2 0x8c420834b00fa)) (q (w 0xf2c285801b08a6 0xac00f85110a1e 0x1de01587da80e3 0x1f4754806d001d) (w 0x6c24580770696 0x144428783cb0a16 0x3403886a1003e 0x20cc4948b24801b))) (q (q (w 0x143c1e587db19a6 0x6c015801f0a22 0x6c03b80510072 0xecc269800e8073) (w 0xd2c22989b91a1a 0x1c616987d880db 0xd201cc0390019 0x208c034810102f6)) (q (w 0x1b443486351bb6 0x2104183800d0cfa 0xf2c01c80230056 0x6c00f85110a1e) (w 0x14429887e28047 0x34011801b00ee 0x444042831a801b 0xed41c1848f015a)))) (q (q (q (w 0xd2c2b0807b087a 0x143c1e5801b00ee 0x34098801f0a22 0x143c1e5801b006e) (w 0x1f82006c01f0a22 0x36006801f0a16 0x8e638801f8fd2 0x194c24d84150b35)) (q (w 0x4040cb84391222 0x1f6a015c3870d02 0x40408740238046 0x23043948aba806b) (w 0x1a609b80228073 0x2aec46081e705b5 0x1b5a036c7610026 0x145401c40778e06))) (q (q (w 0x17fc758803f01d6 0x2e845a1888f0e06 0x1b65d0806d1ba6 0xe4273803f1c89) (w 0x22e21280858c26 0x7a046c1610399 0x2d540a9409789ea 0x24643f2809b0fc6)) (q (w 0x11a205bc6850976 0x1e401a80cf10f6 0x2dc33081310ac2 0x8c00f80970fae) (w 0x147459b806c806b 0x7c03487db0a42 0x22a011c023006a 0x1dc29187db083e))))) (q (q (q (q (w 0x7c01180971742 0x8e3ee803500d2 0x1a1405d809b15b9 0x230a01ac02311ce) (w 0x39f47584069801a 0x152c27a8b430be6 0x167405d8add0d02 0x8e01a802300d2)) (q (w 0xf0c233801308d5 0xf341b3805f1606 0xd7459783a10752 0x15b42b580310666) (w 0xcd45dd85168027 0x15142c181ad0752 0xdfc78a85d70026 0x2742fa809f0482))) (q (q (w 0x19bc215854f0cc2 0x184c3f340138d42 0x1fa41b087e50026 0x4e00680230fb6) (w 0x1f943ed89a90fc5 0x2aa009c0230026 0x1d2438b8dd30166 0x148c5b681d50e9e)) (q (w 0xd621584f516aa 0xd2034c3e50fb1 0x4043c981df060e 0x184c3eb866100d2) (w 0x3401180130fd2 0x107c4bf40138fb6 0x2d5401c808508ca 0x79426084c31686)))) (q (q (q (w 0x2d5404581fa806b 0xfc46a406d932a 0x2160f286611e86 0x343f480990069) (w 0x1b201ac0230026 0x294050808503ca 0x4c00680350fd2 0x15b2009c7db0046)) (q (w 0x4fc28040358652 0x20b4261883280db 0x1fc442740859052 0x14142848a2e8117) (w 0x3c6a78372812f 0x3144e68593070e 0x1a142a581970736 0x17f447140998652))) (q (q (w 0x122c253831a813b 0x23746688210813f 0xb3c16b8748814b 0x126445383ca8157) (w 0x2de06d84b28167 0x15ea060c0e10d6d 0xeca062c34d11ea 0x252c17d8d350812)) (q (w 0xe0434081010642 0xcb406240c79a1a 0x236196808c818b 0xe3408a88ab0385) (w 0x1c02065c4b304ee 0x23a206dc0f101d6 0x3863368081063a 0x25e28489fb012d))))))))) (q (q (q (q (q (q (q (q (w 0x3be00780ff1971 0x2412078c0971a79 0xbdc1248a33008e 0xd0c2a583850082) (w 0xd2023c683032e 0x164a01ac54b0cea 0x3d62a581970652 0x203207bc6ef07e1)) (q (w 0x3e425940fb8c0a 0x2b420989be821b 0x4fc03c85ca821f 0x97438180a48277) (w 0x12f47328778814b 0x1d542ec874d098a 0x1b420a4c689059e 0x3d20a8c5fb09e2))) (q (q (w 0x4c42740f58d06 0x556541886882a7 0x20aa0abc3d10fcd 0x49415d41598e22) (w 0x1a24167825f1742 0x58631c884c824b 0x59e2c081890b05 0x20920acc15910ad)) (q (w 0x207a0a1c12f0286 0x17640a38821006a 0xb4c178827f0bae 0x4a403b4035902a) (w 0x48c186411b8236 0x46c78f82cb0d22 0xa7414f84f7007e 0x2c9c474411b84ba)))) (q (q (q (w 0x135445f85fb013a 0x48e33083d70e9e 0x51e42e802310a9 0x5a640d800d1049) (w 0x5be435800d10a9 0x5ee436800d10ad 0x198453484c90101 0x20d4006882a8103)) (q (w 0x2144006886082fb 0x1a2c28180808303 0x20633082cf1742 0xc2a0c3c1b31045) (w 0x626168866103c2 0x1a1408182731a4d 0x256c01f8e328343 0x5660ac8850834b))) (q (q (w 0x21820d3c161108d 0x5ec0ac800d0286 0x5ee6b08bd08287 0x3442941ad93de) (w 0x152c7a641b390ce 0x138c7d441b58652 0x6e64ad874102ee 0x6ee41c80c9106d)) (q (w 0x5820dec01b0b61 0x15f40ac8219000e 0x50e0a1817c8383 0x71e41c800d1085) (w 0x1fa40eac00d0fbd 0x77e00d884e83af 0x78627582670a4d 0x1704516820f0291))))) (q (q (q (q (w 0x2e20a4c689138a 0x53c33087ed173a 0x5142ac40b98b76 0xf4a0a2c2d30bb2) (w 0x1a040cd851b08b6 0x7b633087b08337 0x7d62d5847f16e1 0x8142c985f31775)) (q (w 0x6244ad803f02ee 0x214c03e81ac8313 0x16cc2ce8add0f22 0x20e40288b1e835b) (w 0x7e60d685bf0fc2 0x6b40fc81731189 0x60c40a41ad8fca 0xd0c0bd41f99046))) (q (q (w 0x12c755417b80fa 0x32c153404b94f6 0x27340368439189e 0x32e00681970202) (w 0x1f5a0bdc9ef02f5 0x1f7c3f283070196 0x504025411b8236 0x32e3eb804b8196)) (q (w 0x224c008c01101b5 0x138c5ad8b710156 0xd3c00687a10fc6 0x2b82055c0cb0d12) (w 0x13520fdc4531372 0x1c2403b80a5084e 0xfc44980eb034a 0x20cc0fd81610392)))) (q (q (q (w 0x12c0fc817b104e 0x1e94289816080ef 0x44c02d84b3013e 0x219444980e9022e) (w 0x1dc0c181411082 0x46c0d680ab03f2 0x1f7c025817b0d02 0x2d6a03bc1d70fca)) (q (w 0x1dc3f0409f85a6 0xe340af800e80ef 0x12cc127879b0386 0x27343c986530c22) (w 0x24c01584391d92 0xae00681970202 0xca400681890195 0x382052c54b0d02))) (q (q (w 0xfc06880d301ae 0xc7409184fb0a06 0xd3c3ed87a10fba 0x1f5c006868903d2) (w 0x2943ec403f8096 0x1f9a025c0770fbe 0xfc02580a58306 0x1f7c03b817303ea)) (q (w 0xfe3f081d70fca 0x1c7c025cbb715d9 0x1de366803f08fa 0x1dc055ca11034d) (w 0x4ec66f87ce80ef 0x1f84003871f1046 0x32e01f8e19007e 0x34656d83e30f01)))))) (q (q (q (q (q (w 0xd4406bc3af192d 0x7bc4978109156e 0x10d42e584870396 0x1a0c0cb83e30276) (w 0x5d2070c34300fa 0x129c7078c330332 0x1f41a180e1102a 0x32c44a87e101da)) (q (w 0x27c02540cb807e 0x2ac01f86cd08fa 0x1f8410c80cb1092 0x21f4497404b807e) (w 0x2b7415080fb086a 0x51204fc1970b3a 0x11f40c3881f15b6 0x27e04f8ad88157))) (q (q (w 0xb4c0a282890f95 0x11f409d809f02ae 0x2aa04fc21903be 0x12c0ef809f112a) (w 0x27e01f87e10432 0x13fc64d833d0e39 0x18643a4860306ca 0x299c11a823f14d2)) (q (w 0x1f0441385d9085e 0x4ec070882f1066 0x27c00380d107c6 0x1f84025821903be) (w 0x3da065c7d7007e 0x2b6456e87810282 0x20cc038859e81a3 0x3541984071905e)))) (q (q (q (w 0xbfa06ac6ef0282 0x3541648abb019e 0x3443f480710282 0x77c003809f0196) (w 0xfc3f082190096 0x3a0c3d781ca8097 0x3d41c880410822 0x152c1948683032e)) (q (w 0xfc306804a8083 0x1060b5804080e3 0x4c409f89c90621 0x1e451587be813f) (w 0xccc04f811900b6 0xd406783551292 0x61c05e88e705a6 0x1c2a583290a9e))) (q (q (w 0x1f8402083070cea 0xfc23e804b00a2 0x45a01ac03f112a 0x165a04fc113016e) (w 0x1fa202ac19900aa 0x15661980550cf6 0x19ec28682e119fd 0x230c51587d0816f)) (q (w 0x133c1e580b71086 0x1e4199845708ea 0x383c4a4805b0966 0x27c23b805506aa) (w 0xd402082690fb2 0x1c028867500e2 0xca401f87e108fa 0x213a01ac04b0a96))))) (q (q (q (q (w 0x86401a801b00ee 0x24f201ac03f0fc2 0xe743e6404b8262 0x11f459681550276) (w 0x15601f80350fc2 0xd402a88951041 0x28ac3e64055807e 0x7b402d80790666)) (q (w 0x167c06788631c1e 0x2ec164883f1576 0x284443580d501ee 0x5041f1882104ba) (w 0x2cb40aa80551062 0xfc23e87e1006a 0x72c098872c806b 0x1f440d81970b96))) (q (q (w 0xd4408340558686 0xd0c1c084850762 0x7202ac05500e3 0x3034293852909d2) (w 0x6cc3308553026e 0x117c21581970d06 0xf940b481c715ba 0x26c020401d80aa)) (q (w 0x1441f281690d06 0x762bb8035003a 0x4dc27785530411 0x740038577006a) (w 0x144055801c8083 0x24a418840558082 0x172c0e581310452 0x740038055032e)))) (q (q (q (w 0x76020834300fa 0x15dc020c06b0069 0x64141401d803a 0x27b200cc6610502) (w 0x22540eb405588a6 0x209c277806080d7 0x1862bb8035003a 0x1843eb81db0fd1)) (q (w 0x35a030c47d00d6 0x3f408482fd175a 0x172c24381ef01f2 0x205433d81cb01c6) (w 0xd0c03e8835137a 0x1dc21b87d680ef 0x1ac030805100fa 0x2640154061803a))) (q (q (w 0x5a40be802510b2 0x9600e806b00c2 0xae2bb88830069 0x743ec4061804a) (w 0x122c0198c70803b 0x15dc01a81570fb6 0x7600e8061004a 0x18400e807102ad)) (q (w 0x89c4be811c803b 0x22c41a88430892 0x6c28c8ccd109e 0x1c7c41540258d42) (w 0x6c01288590067 0x9600e8577006a 0xea030c3e50b61 0x1c7c16983290116))))))) (q (q (q (q (q (q (w 0xd400d86a1004a 0x9600e80890aee 0x224012806115d9 0x742bb80350036) (w 0xc1138ad8804b 0x6c427883510b2 0x140698e248077 0x112437e878f0142)) (q (w 0x54441480851056 0x1a8401d86890e3e 0x1045be40058a32 0xe5c1a1800515da) (w 0x742bb8035004a 0x6c0208834800b 0x6e2012c577003a 0x8c1a180250702))) (q (q (w 0x742bb8035000a 0x213c62b8858800b 0x742bb80350036 0x9600e82dd0056) (w 0x32941e4811f1cf5 0xc7c6028bf303ba 0x7340c98319049e 0x464018813d01c6)) (q (w 0x372c5fb83b117e2 0xd0c68683811202 0x94011817300fa 0x15dc01a8519000a) (w 0x2062002c01d0036 0x1425788150c12 0x15dc01a84ed003a 0xae1f28b7c804b)))) (q (q (q (w 0x20d442c87f706ed 0x15dc01a801b109e 0x945764031803a 0x2bb40198031003a) (w 0xc40158031003a 0x9600e8577006a 0x1f4015c047086d 0x216441280031186)) (q (w 0x1400e801b109e 0xce0768031804a 0x1f400e801b0055 0x20643098aec8057) (w 0xd4019802b0962 0x94002801d0aee 0x1f5a012c7df0062 0x1401280230126))) (q (q (w 0x162bb8035003a 0x27a00ec8950fbd 0xd2012c5cb021a 0x4d2015c2d31a36) (w 0x38b45ca897703c2 0x169c2778137175e 0x242018c7d90056 0x12c3e1403385a6)) (q (w 0xcc40b813b004a 0xc43f080bb05a6 0x7400287d90056 0x2aa015c0070fce) (w 0x1f640158051003a 0x9409880b48057 0x1c3f3802b0fb2 0xc600e87d68057))))) (q (q (q (q (w 0x294a019c0050fc9 0x138c31885f31a52 0xdac4408a4b13b6 0xcc17c80e90fb6) (w 0x173c1ad816c8067 0x1904127815f039a 0xcc1e082710c8a 0xbe461984b3001e)) (q (w 0x1fa40028599042a 0x1405d802b0062 0x14a41ca8f488063 0xd4473c84b91166) (w 0x142cc8215001e 0x4c41f187e100fa 0x1f5c00387e9004a 0x1f7c015801d0062))) (q (q (w 0x13b448c401d9422 0x1c00e87e6804b 0x1204509401d8fbe 0x1e64435402b9232) (w 0x1400e802d109e 0xc2019ca110063 0xcc5768b7d07ca 0x2c7c2be4035803a)) (q (w 0x740198aed006a 0x32401281a6806b 0xd4183803302aa 0x96002801d0062) (w 0x135409289790e9d 0xb4c3448661061a 0x1f8430988588063 0x74422802d163e)))) (q (q (q (w 0x2162019c005004a 0x74016802507ca 0x74012851f000a 0xb435c8858806b) (w 0xcc0ac800510aa 0x7600e8025006a 0x28dc1ed803110e9 0x9634482d3140e)) (q (w 0x143f284cb0039 0xb4002889e805b 0x1f82016c01d003e 0xb43eb4031814a) (w 0xfc080819c805b 0x7423e802d00d2 0x140fb84b28067 0x7401681010d0a))) (q (q (w 0x11f401981d6806b 0x1a43f04033803a 0xeec1a688108077 0x1403e80b31ac2) (w 0x1a1408088a70b3a 0xec05d801d005a 0x11f40eb8033000a 0x6743f24033803a)) (q (w 0x74016803f8202 0x122c3114041800a 0x3aac03e8034808f 0xcc016801d0282) (w 0x3402087e8806b 0x93c0464041803a 0x121c408818f1012 0x404342800500fa)))))) (q (q (q (q (q (w 0x1674019801d005a 0x8c15e404b8082 0x140258047028e 0xcc016801d08fa) (w 0xc2a002c0350082 0x7a00ec0050456 0x744f040238076 0xb60028f9f0cc2)) (q (w 0x4a46b583630089 0x1b540d484e30256 0xb413f830d0616 0x1433082830c5e) (w 0x7401287e6805b 0x3704089401d9252 0x22bc041836d029a 0x7f400286610fae))) (q (q (w 0x16342c5891a804b 0x76415887e302e2 0x4841618a790796 0x3341b18509187a) (w 0x27c4729827308b6 0x1bc03387db001e 0x44449b87dd00b6 0x1a1445380051b7e)) (q (w 0x12343f240338202 0x2ea40568027020e 0x229c714804d0932 0x3c46058440806b) (w 0x33b45d483cb1d66 0x40434288a70012 0x142464886568013 0x27c4729827308b6)))) (q (q (q (w 0x105c6b540418d0a 0x9c4df80ad021e 0x1f8c337804101ce 0x2461987dd1e8e) (w 0x38a425080350fb6 0x33c0808685114e 0x22bc1b687b90066 0x5c448d4009800a)) (q (w 0x3d1c1e589e50fc6 0x14241558a250b1a 0x9cc22d89cd0fba 0x30cc4f88e530346) (w 0x1ec033800f0fb6 0x229c00680050042 0x8606781010d0a 0xb2418581af0059))) (q (q (w 0xcc06780210012 0x14457836d0f72 0x75c0118025003a 0x12004c7d908fa) (w 0x2072004c0090b82 0x76002885d1bb6 0x12010cddb02d1 0x1ae401040239bb6)) (q (w 0x743f2800508fa 0x5dc0e988bc803b 0x223c4ad85f301d2 0xe0434084f51686) (w 0x252c271808e804b 0x9442d81eb029e 0x34002866109be 0x11f40eb801d0fae))))) (q (q (q (q (w 0x9626587e4803b 0xe640128ce31041 0x2400e8183000a 0x94010886a804b) (w 0x86002800d08fa 0x22f42718651187d 0x224c0bb80e91296 0x841c0868112b6)) (q (w 0x207c4b88d06804b 0x940fc84df0766 0x140068009060e 0x7401089ef1ac2) (w 0x6cc19987b2804b 0x940a184df0766 0x146401089ef1ac2 0x3423e8005003a))) (q (q (w 0xfc00ec009060e 0x240a0879c8043 0x11f401081d6804b 0x3400e8025018e) (w 0x1f9200ec0050b82 0x1f9a010c7d70046 0x15471b84750ce2 0x30cc340800d1972)) (q (w 0x327401084531372 0x220c00f40238a32 0xc4004401f8046 0x3a7c02a4023803e) (w 0x9664e80230042 0x25c013c5310365 0x11f40028055114e 0x304013402d8d02)))) (q (q (q (w 0x940c0802d1bee 0x8423e80050046 0x318c00c401f803e 0x2d5401c889301d6) (w 0x79412e84a91106 0xc1c0a98013000a 0x7c006801d0012 0x8e00480310033)) (q (w 0x224c5b880110bc5 0x138c28184fb0102 0x7442788370d8a 0x8c3508021000a) (w 0x46006801f0032 0x440108577024d 0x463eb8023000a 0x30cc1af89d50229))) (q (q (w 0x28c65c89651c6e 0x40434284531a7a 0x6400987dc8033 0x74004800d0a32) (w 0x2ba009c7e10022 0x94c02783cb010e 0x68c0d089cd070e 0x1fc0078e2913e2)) (q (w 0x229c513811714f6 0x7400280130282 0x4408086850012 0x55c004c0050b82) (w 0x4e00487de8023 0x3cc3be4019912a 0x13146f7836b06ca 0x1f5a00ecc790972)))))))) (q (q (q (q (q (w 0x3cc400240198032 0x13bc00e40118022 0x1427280190532 0x13ac55a401d8026) (w 0x9342ae84030c62 0x5242ec820f1dca 0x4c0028661029e 0x1d4007401f8856)) (q (w 0x8623c85cb1a46 0x2e419386ab0572 0x643ed80510fc6 0x4c3f080050006) (w 0x4a011c00902ae 0x67c6954025999a 0x30cc02e80fd0fca 0x13bc00e8c79019e))) (q (q (w 0x4c00286610032 0x943f4842b0fb2 0x1f840ab80230cea 0x1f8a00ec0110012) (w 0x55c011801d003e 0x1fa2004c0090fc2 0x1f64010827b01da 0x64008800904d2)) (q (w 0xc3ee40098026 0x142e080090026 0x261ec87e4800b 0x116407740118fae) (w 0x1444f481650ba6 0x4e00285b908a6 0x75a00cc6811115 0x64009847d0022)))) (q (q (q (w 0x16e43f388f1127e 0x1742008c00508a6 0x44342801d8202 0x55c00289e9001a) (w 0x3c2558d048023 0x16e422c87a30796 0x16f44f4801311e2 0x1401b800502ca)) (q (w 0x14c08a40138fbe 0x7c400780290386 0x19e413682ef06b6 0xa3438982930f46) (w 0x4435085bd13d2 0x4a00fc00502ca 0x138c0ad40139c32 0x645cc402190ea))) (q (q (w 0x114c4dc800f0186 0x6600285b90d8e 0x4c3ef80110042 0x1400b40139c32) (w 0x1400b801e8043 0x25e41458094803f 0x18bc319826304ca 0x260c00a83c70356)) (q (w 0x90c32d85c5100a 0x56002801702fa 0x540b780190fbd 0x4402889e9038e) (w 0x10c0084015800a 0x1f64009801f002a 0x72009c005002e 0x56002868513d2))))) (q (q (q (q (w 0x42a009c0130fad 0xb2418282a90972 0x2c00286a107ea 0x1400f80110026) (w 0x38c52d80488023 0x86a009c195038a 0x22da00cc00f00e6 0xee4249801d8152)) (q (w 0x6402b81cd01fe 0xcb403e8973018a 0x5942de87a302e6 0x64413e401f800a) (w 0xa40e680e30e76 0x64c4764023800a 0x6403985cd01c6 0x143d18023001e))) (q (q (w 0x221c4b18e148047 0x1f94215832f0bea 0x1f7432f84e70fb6 0xca43f480110a9e) (w 0x1f9c00f80230b3a 0x1bdc3ef81650b7a 0x7e0028519060e 0x385c1dc89010039)) (q (w 0x640e680e300ae 0x5cc196807d12e6 0x140b285bd0f46 0x1a2444387e4803b) (w 0x7c35082590fd2 0x14643ef801d0022 0x3ccc008801b000a 0x1400b817c803b)))) (q (q (q (w 0x9600281f2803f 0x2d142bc401d803a 0x3243ee40279d86 0x21aa016cccd0022) (w 0x1fdc3f387990272 0x11f401681bd109e 0xb600280110036 0x2e8421581e30eb9)) (q (w 0x5e42e381bb0616 0x90c2bc8eb1004e 0x333457689190b82 0x14276847d0022) (w 0xc60538818804f 0xc401380a7109d 0x4400d801d005a 0x20a426b8834804f))) (w 0x14008801b002e 0xbc027003a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,6980034645),(2,53),(3,16980287575),(4,1035946120318476329),(5,127008962437172),(6,2089175),(8,1876181),(9,8560140531147125874728),(10,139652406878391),(11,15369420897),(12,70126183859667700460601384),(13,2089172),(15,8456421440),(16,193),(17,77380587606843428856692776),(18,64),(20,9195020328),(21,572014334193623063),(23,4949482416688061493138746183426100),(29,15033958527),(30,1108003718115483700),(33,4649142504361346654249),(44,127005875036212),(49,1108003718585311284),(50,1031427681042202664),(54,123705125642280),(57,9195003944),(71,4685995469460384497700),(78,38388006958733595318370348),(88,9076897068139576188980),(93,15436677225),(100,8322211925),(108,10000425012),(109,218256749289476),(110,117107988783156),(111,10000310324),(114,117107988668468),(130,968374534258720808),(150,76775866442592142153121844),(151,139103321989175),(153,100609676443681),(170,126458199507046),(174,95118829191208),(177,90718635196456),(178,125905154768936),(179,2231322579063310783884993268908072),(194,57733181580107307199561768),(195,117659959001142),(197,8523825199),(198,77379554490038381133307937),(199,100617059360808),(203,127005875298344),(205,9371986446867557441737),(217,125352782102614),(218,9335115477818054836264),(223,963886881375584320),(224,1139528361791193152),(225,792724804889280552),(231,666601471106318388),(232,824256050333138984),(234,2089046),(235,1032278),(239,14228111444),(241,57179973853229),(268,15100207189),(270,2072790),(272,56631627538511),(286,1148518521837223976),(299,1040449723703918632),(300,76170850062924568141922344),(309,12282388532),(326,103365100077108),(328,1098981675118002228),(329,1098976176620339252),(331,138003139313814),(336,125356607717481),(345,33539064520726),(352,74357940782199408342237236),(364,9002812817429047550013),(367,117112081981492),(371,4686036005705858367546),(385,1144019871287713966),(398,68725181620297),(404,128108608659496),(406,128108474212392),(416,123709756710964),(438,15100813328),(475,16577388670),(478,69825901322327),(506,117110606323764),(525,963886877013344311),(541,123704789999668),(543,15101247573),(547,9372081014205542219836),(554,4501528025423680036883),(580,16980549684),(593,1107994922022248500),(607,309516445619280200825825509420),(611,64984301198781591218544663),(618,224308895670348),(643,16443416628),(661,76473782561664169179316385),(682,9076694401208206639236),(683,1098981675117879348),(684,7858979576871576707132),(687,7858875989132344860732),(734,16443547700),(742,103363018915880),(803,558497487125094473),(871,4362412064),(931,1153045206041075745),(939,139103523487844),(942,4575067281746565644332),(945,1098976177224319028),(946,486445939729899561),(953,3252551),(957,218259904036963),(958,217709342736460),(960,125357211328576),(966,1867881),(977,134151425646644),(995,117110606282804),(1082,8523849822),(1094,8254840854),(1124,8523849838),(1138,1143996227424780340),(1142,139100905914420),(1147,118207634620548),(1151,69825901404205),(1169,572016533216993321),(1174,968374536339898420),(1175,12282159236),(1195,125906363392052),(1198,69827377856604),(1216,6612323053149397508778612607746054),(1241,134698496589876),(1249,995364245313847404),(1255,1098996520874180756),(1268,14295408692),(1286,11208491143),(1288,8523849815),(1307,69827377725500),(1309,69825968529446),(1322,1842040971433844782),(1358,5838921778),(1363,59380540940356),(1364,118207835955252),(1376,1139534415213010996),(1393,125358553505876),(1396,16913301621),(1409,3136320334185749331972),(1445,8254840870),(1452,604184562939365055085472792724),(1458,1144040764491153513),(1464,127008492937348),(1480,14966317159),(1485,118208238608436),(1488,8523595835),(1501,8523726907),(1540,3837386693622905561120),(1647,532497),(1648,1031448024156020871),(1649,8523849831),(1705,1040435979809603750),(1717,122060220711095),(1727,12684107808),(1804,8523538487),(1809,69826370789398),(1891,4280113054993776877613),(1909,4021845121114304888878),(1921,14646962515047495122948),(1923,4362567721),(1945,6510092329),(1990,6752310062980900307046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x442de802f0519 0x14149401d800a 0xb60028290804f 0x362017c0050519) (w 0x1406e4031800a 0xd600280de8067 0x122201bc00501c9 0x142834039800a)) (q (w 0x10600285bc807f 0x1d8a022c00504d5 0x144764047800a 0x12e00289b28093) (w 0x155a026c0050eb9 0x14554404f800a 0x14e0028b9a80a3 0x73a02ac00512ad))) (q (q (w 0x140964057800a 0x17600288e480b7 0xb7a030c0050f8d 0x141604067800a) (w 0x1ae00289e880d3 0x24b2005c0050015 0x14251406f800a 0x1d60028ac080e3)) (q (w 0x10ea03bc0050681 0x140b24079800a 0x166002805880f7 0x4ca03ec00502c5) (w 0x140ae407f800a 0xf6002803c8103 0x192041c0050f45 0x141fa4065800a)))) (q (q (q (w 0x21e00285cc810b 0x412044c0050161 0x1412c408b800a 0x2460028256811b) (w 0x62002c00500c5 0x104041832d19c2 0x1aec00e401980f6 0x1ec0da83290046)) (q (w 0x44046401d8082 0x1a3c24f86d48047 0x23600b87e080c7 0x24e5d081290565) (w 0x23200ec19b0039 0x131c71140198032 0x2ec2fa86d70da6 0x7400cc7e50032))) (q (q (w 0x7604687e70d9a 0x1a8400c819b0045 0x6604686cd003a 0x66c3ed40098012) (w 0x191a00ec08d0d9a 0xe7c581846700c6 0x17ec02681e3084e 0x1b5a011c65f0bfa)) (q (w 0x1f72031ce230252 0x6dc0bf805f0046 0x17f402681e70362 0x3c1c187809300c6) (w 0x642e082430022 0x62a00ec009003a 0x3c0a011c1791696 0x36c44682a308aa))))) (q (q (q (q (w 0x1f62031c65f0ef6 0x7404687e7025e 0x1d942ef84d4803b 0x3c1c1878a55031a) (w 0x1bd443a85fd09c6 0x23436685c11192 0x6412183070d42 0xb9c4e14095803a)) (q (w 0x21d427184fb0a7a 0x209a04bc6891192 0x240cd80950042 0x20a204cc08d0d9a) (w 0x25604a80110042 0x402f833b1301 0x13ec3be877300c6 0x25418e88750a06))) (q (q (w 0x170400485770132 0x7400c847d0a9e 0x10fc008841a8003 0x2162000c001011a) (w 0x86443040098036 0x40eb40198036 0x40ef80170032 0x3a000c7d70022)) (q (w 0x1ec02080550106 0x404580178002 0x167400980168033 0x4032807b0006) (w 0x70a009c0190fbe 0x5c497802903a2 0x40c7807b00aa 0x5e00080650092)))) (q (q (q (w 0x2c4258ce303bd 0x4400b884d0002 0x1fc18740138026 0x5e00982430002) (w 0x11402a85551ad5 0x20c45c880010d0a 0x2c02080210112 0x1f7c0008685002e)) (q (w 0x20c42d781be8033 0x2c008847d0042 0x600b80130002 0x640008017003d) (w 0x1f401340018002 0x1a2005c03f006e 0x2c00780330206 0x1a1401f80450116))) (q (q (w 0x212c12180908023 0x1fc5718a3b061e 0x11408082ad02ee 0x212009c0010d0a) (w 0x77200bc07f1afe 0x14401782c30102 0x66043800f0062 0x16a00ec0210075)) (q (w 0x1c419401f8202 0x43ab8864804f 0x1ac03b8b588053 0x62017c03f08a6) (w 0x1a14002803d0606 0x1f9a002c0210116 0x6623e85190382 0x1d410e4031803a)))))) (q (q (q (q (q (w 0xde00087e28067 0x23c3198129053d 0x24c026814b1d8e 0x197418780231e0e) (w 0x1f5c2e080370486 0x1e447b806c8047 0x337c1b687b900a6 0x1f9c011801d043a)) (q (w 0xc3c09880968047 0x1d1c186403b8486 0x10600e8875146e 0xb240438b710fc9) (w 0x21d416684e30076 0x1a846718ae90082 0x1a8437a8001003a 0x8c3ef86cd060e))) (q (q (w 0xa5c2958a0c8047 0xd4038800f1ad6 0x7c044806f0092 0x1b343428101007a) (w 0xc1c3ef8039003a 0x12fc3f1401f8046 0xb3416a85fd0bf6 0x4c15080411192)) (q (w 0x436680150202 0xb3416a809c8027 0x2114223895d1192 0x1b3442980170bb2) (w 0x400f87e70046 0x7c37a87e70026 0x4e18386cd0046 0x302447f8bbb02cd)))) (q (q (q (w 0x9200ac5f50a8e 0x1f40c240138026 0x4c0158e22803f 0x11f401485f50b66) (w 0x3bac49140238026 0x5411083bd1776 0x17d401485b31812 0x11f4011818700fe)) (q (w 0x4c00e80190026 0x8e70c8012802b 0x13c05f8059001d 0x1fc18682c9005a) (w 0x12c0cb8019055a 0x1a0c022801d0432 0x540aa8023030e 0x1b3a007c01308fa))) (q (q (w 0x11f4011818700fe 0x4a007c00f0026 0x4c508800f0062 0x1c009c1d7001f) (w 0x3240eb40158fce 0x56007801503be 0x2a7412d82d90abd 0x6601f80030cc6)) (q (w 0xc0ef80150b42 0x3c01b85a10026 0x8f442c40158fae 0x44035800b008e) (w 0x460078045007e 0x4400d80050011 0x1a2002c00f060e 0x2c035892f076e))))) (q (q (q (q (w 0x260078045007e 0x77c00d8b650005 0x15dc18380050012 0xe0078001002a) (w 0x62002c00f0fd1 0x1c3f387e30f1a 0x4c3eb80010036 0x2400d4007800a)) (q (w 0x21a004c00f10d6 0x354c4978073003e 0x11400481971f1a 0x1c1838003001e) (w 0xc01088348007 0x19540304007801e 0x15c2ac80670592 0x4417878100d6))) (q (q (w 0x77c001882b004e 0x840078007001a 0xc22f801a8007 0x1f847998003800e) (w 0x3c00081b2800f 0x2601987e68003 0xbc1998aa710d5 0xfc02e8859139e)) (q (w 0x754007800103be 0x77c00480010bb2 0x22000c00f000e 0x1f5c00780030086) (w 0x3c0ef80070002 0x400b81de8003 0x622f8025001e 0x801b0009)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h31 h44 h56 h59 h60 h64 h76 h78 h92 h108 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4034,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1112 85),(R u37 Z1972 37),Z2824⟩,⟨(R (R Z272 u5 5) u14 14),(R (R Z1310 u28 28) u154 154),Z2188,(R u121 Z3039 121)⟩,⟨(R u76 Z548 76),(R Z1600 u79 79),(R u15 Z2401 15),Z3321⟩,⟨Z945,Z1799,(R (R Z2615 u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4058,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1169 85),(R u56 Z2017 56),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z371,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3158⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1647,Z2450,Z3417⟩,⟨(R Z983 u81 81),(R (R Z1839 u44 44) u164 164),(R u60 Z2649 60),Z3811⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4112,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1199,Z2055,(R u121 Z2934 121)⟩,⟨(R u65 Z437 65),(R u85 Z1482 85),Z2340,Z3205⟩,⟨(R u76 Z822 76),Z1730,(R Z2486 u108 108),Z3505⟩,⟨Z1031,(R u37 Z1879 37),(R u60 (R u56 Z2665 56) 60),Z3903⟩⟩,⟨⟨⟨Z160,Z4140,Z160,Z160⟩,(R u57 Z1245 57),Z2122,(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u76 Z500 76),Z1530,(R Z2380 u78 78),Z3259⟩,⟨Z922,(R Z1763 u97 97),(R Z2566 u178 178),Z3604⟩,⟨(R u21 Z1077 21),(R u101 Z1933 101),(R u56 Z2768 56),(R (R Z3952 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1132 21),(R u101 Z1986 101),Z2851⟩,⟨(R (R Z297 u69 69) u78 78),Z1331,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨(R u76 Z592 76),Z1620,Z2413,Z3327⟩,⟨(R Z957 u17 17),Z1809,Z2626,Z3696⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4068,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1182,(R u56 Z2025 56),(R u57 Z2918 57)⟩,⟨Z399,(R Z1389 u92 92),(R u37 Z2296 37),Z3175⟩,⟨(R u15 Z731 15),(R Z1654 u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3449⟩,⟨Z990,(R (R Z1844 u44 44) u164 164),(R u56 Z2653 56),Z3824⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1213,(R u57 Z2067 57),(R u121 Z2938 121)⟩,⟨(R u65 Z446 65),Z1500,(R Z2351 u14 14),Z3209⟩,⟨Z894,(R Z1737 u33 33),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3521⟩,⟨(R Z1039 u92 92),(R u101 Z1895 101),Z2677,Z3909⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4152,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1256 u17 17),(R (R Z2140 u44 44) u170 170),(R u57 Z2954 57)⟩,⟨Z512,Z1541,(R u15 Z2386 15),Z3263⟩,⟨Z926,Z1772,Z2586,Z3637⟩,⟨(R u21 Z1083 21),(R u101 Z1937 101),(R Z2778 u53 53),(R (R Z3960 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4048,Z35,Z35⟩,(R (R Z1154 u31 31) u151 151),(R u101 Z1996 101),(R (R Z2856 u117 117) u120 120)⟩,⟨Z332,(R Z1337 u92 92),(R Z2217 u108 108),(R u57 Z3118 57)⟩,⟨(R (R u76 Z613 76) u108 108),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2425,Z3353⟩,⟨Z968,(R Z1813 u97 97),Z2641,Z3749⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4072,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1190,(R u56 Z2031 56),(R u57 Z2926 57)⟩,⟨Z404,Z1393,(R u101 Z2313 101),(R (R Z3181 u64 64) u190 190)⟩,⟨Z777,(R Z1658 u92 92),Z2475,Z3489⟩,⟨(R (R Z1011 u28 28) u148 148),Z1860,Z2657,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4124,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1220,(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨Z469,Z1511,Z2358,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z899,Z1753,Z2547,Z3557⟩,⟨(R u21 Z1046 21),(R u37 Z1907 37),(R (R Z2695 u120 120) u124 124),Z3917⟩⟩,⟨⟨Z179,(R u121 Z1274 121),(R Z2164 u108 108),(R u121 Z2978 121)⟩,⟨(R u15 Z529 15),(R Z1551 u78 78),Z2390,Z3306⟩,⟨(R Z930 u81 81),Z1782,Z2591,Z3644⟩,⟨(R u85 Z1104 85),(R u101 Z1941 101),(R (R Z2803 u117 117) u120 120),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4054,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨Z359,Z1341,(R Z2221 u108 108),(R u121 Z3137 121)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1640,Z2435,Z3388⟩,⟨Z972,Z1819,Z2645,Z3769⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4104,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1194,Z2046,(R u121 Z2930 121)⟩,⟨(R u1 Z411 1),(R u21 Z1467 21),Z2329,Z3198⟩,⟨Z797,Z1726,(R Z2482 u108 108),Z3496⟩,⟨Z1018,(R Z1869 u108 108),(R u60 Z2661 60),(R (R Z3896 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,Z4132,Z139,Z139⟩,(R Z1232 u120 120),(R u121 Z2102 121),Z2946⟩,⟨(R u76 Z488 76),(R Z1521 u14 14),Z2369,Z3245⟩,⟨(R Z906 u17 17),Z1757,Z2560,Z3599⟩,⟨(R u85 Z1062 85),(R u37 Z1912 37),(R u56 Z2764 56),(R (R Z3946 u14 14) u78 78)⟩⟩,⟨⟨(R u76 Z184 76),Z1294,Z2168,(R u121 Z2982 121)⟩,⟨(R u76 Z541 76),Z1586,(R u15 Z2395 15),(R (R Z3316 u120 120) u124 124)⟩,⟨Z941,(R Z1791 u33 33),Z2604,Z3661⟩,⟨(R u85 Z1108 85),(R u37 Z1961 37),(R u56 Z2813 56),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4035,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1128,(R u37 Z1974 37),(R Z2832 u53 53)⟩,⟨Z285,(R (R Z1311 u28 28) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3040 121)⟩,⟨Z554,(R Z1603 u79 79),(R u15 Z2402 15),Z3322⟩,⟨Z946,Z1800,(R (R Z2616 u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4063,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1170 85),(R u56 Z2019 56),(R u57 Z2915 57)⟩,⟨Z373,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u37 Z2285 37),Z3166⟩,⟨(R u15 Z725 15),Z1648,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3418⟩,⟨(R Z985 u81 81),(R Z1841 u164 164),Z2650,Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4113,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1200 56),(R Z2060 u120 120),(R u121 Z2935 121)⟩,⟨(R u65 Z440 65),(R u85 Z1487 85),Z2341,Z3206⟩,⟨Z823,Z1732,(R Z2487 u108 108),Z3506⟩,⟨(R Z1036 u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2666 56),Z3906⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4141,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u57 Z1248 57),Z2124,(R u57 Z2951 57)⟩,⟨(R u76 Z501 76),Z1533,Z2382,Z3260⟩,⟨Z923,Z1765,(R Z2567 u178 178),Z3613⟩,⟨(R u21 Z1078 21),(R u101 Z1934 101),(R u56 Z2769 56),(R (R Z3953 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4041,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1133 21),(R u101 Z1987 101),Z2852⟩,⟨(R (R Z298 u69 69) u78 78),Z1332,Z2207,(R u57 Z3111 57)⟩,⟨(R u76 Z596 76),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2414,Z3328⟩,⟨(R Z959 u17 17),Z1810,Z2630,Z3742⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4069,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1187,(R u56 Z2028 56),(R u57 Z2923 57)⟩,⟨Z400,(R Z1390 u92 92),(R u101 Z2304 101),Z3178⟩,⟨(R u15 Z733 15),(R Z1655 u92 92),Z2465,Z3471⟩,⟨Z992,Z1845,(R u56 Z2654 56),Z3825⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4117,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1214,(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨(R u65 Z447 65),Z1501,(R Z2353 u14 14),Z3210⟩,⟨Z896,Z1749,(R u121 Z2516 121),Z3522⟩,⟨(R Z1040 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2683,Z3910⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4153,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u121 Z1265 121),(R (R Z2141 u44 44) u170 170),(R u57 Z2955 57)⟩,⟨(R u15 Z524 15),Z1544,Z2387,Z3293⟩,⟨Z927,Z1773,Z2588,Z3639⟩,⟨(R u21 Z1085 21),(R u101 Z1938 101),Z2796,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4049,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1156 85),(R u101 Z1997 101),(R u56 Z2862 56)⟩,⟨Z333,(R Z1338 u92 92),(R Z2218 u108 108),(R u57 Z3124 57)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1634,(R Z2430 u79 79),Z3359⟩,⟨Z969,(R Z1814 u97 97),Z2642,Z3756⟩⟩,⟨⟨⟨Z87,Z4077,Z87,Z87⟩,(R u56 Z1191 56),Z2033,(R u57 Z2927 57)⟩,⟨Z405,(R u21 Z1452 21),(R u101 Z2316 101),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u15 Z785 15),Z1712,Z2476,Z3491⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1865 u108 108),(R u60 (R u56 Z2658 56) 60),Z3870⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4125,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1222,(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨Z479,Z1513,Z2361,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z901,Z1754,Z2548,Z3560⟩,⟨(R u21 Z1050 21),(R u37 Z1908 37),(R (R Z2698 u120 120) u124 124),(R (R Z3943 u14 14) u78 78)⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1277 121),(R Z2165 u108 108),(R u121 Z2979 121)⟩,⟨(R u15 Z530 15),Z1580,(R u15 Z2391 15),(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z932 u81 81),Z1785,Z2592,Z3645⟩,⟨(R u85 Z1105 85),Z1958,Z2806,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4055,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1166 85),Z2009,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z360,Z1355,Z2222,(R u121 Z3138 121)⟩,⟨(R (R Z643 u5 5) u14 14),Z1641,Z2437,Z3390⟩,⟨Z980,Z1822,Z2646,Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4105,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u56 Z1195 56),Z2048,(R u121 Z2931 121)⟩,⟨(R u1 Z414 1),(R (R Z1470 u31 31) u157 157),Z2330,Z3199⟩,⟨(R (R Z803 u12 12) u14 14),Z1727,(R Z2483 u108 108),Z3498⟩,⟨Z1019,(R Z1870 u108 108),(R u60 Z2662 60),Z3900⟩⟩,⟨⟨⟨Z141,Z4133,Z141,Z141⟩,Z1235,(R u121 Z2106 121),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R u76 Z489 76),(R Z1524 u14 14),Z2372,Z3247⟩,⟨(R Z908 u17 17),Z1758,(R Z2562 u178 178),Z3601⟩,⟨(R u85 Z1066 85),(R u37 Z1913 37),(R u56 Z2765 56),(R (R Z3949 u14 14) u78 78)⟩⟩,⟨⟨(R u76 Z185 76),Z1296,(R Z2169 u108 108),(R u121 Z3036 121)⟩,⟨(R u76 Z542 76),Z1588,(R u15 Z2398 15),Z3317⟩,⟨Z942,Z1796,Z2606,Z3663⟩,⟨(R u85 Z1109 85),(R u37 Z1969 37),(R u56 Z2814 56),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4038,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1129,(R Z1983 u167 167),Z2849⟩,⟨Z286,(R (R Z1312 u28 28) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨Z558,(R Z1605 u79 79),Z2409,Z3323⟩,⟨Z954,Z1801,(R (R Z2618 u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4064,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1171 85),Z2022,(R u57 Z2916 57)⟩,⟨(R Z376 u136 136),Z1384,(R u37 Z2287 37),Z3167⟩,⟨(R u15 Z728 15),Z1652,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3420⟩,⟨(R Z988 u81 81),(R (R Z1842 u44 44) u164 164),Z2651,Z3817⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4114,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u56 Z1201 56),(R Z2061 u120 120),(R u121 Z2936 121)⟩,⟨(R u65 Z441 65),(R u85 Z1488 85),Z2343,Z3207⟩,⟨(R (R Z827 u78 78) u79 79),(R Z1734 u33 33),Z2488,Z3517⟩,⟨(R Z1037 u92 92),(R u101 Z1889 101),(R u60 Z2667 60),Z3907⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4146,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u57 Z1251 57),Z2135,(R u57 Z2952 57)⟩,⟨Z505,Z1537,Z2383,Z3261⟩,⟨Z924,Z1770,Z2579,Z3632⟩,⟨(R u21 Z1080 21),(R u101 Z1935 101),Z2770,(R (R Z3954 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1141 21),(R u101 Z1988 101),(R (R Z2853 u117 117) u120 120)⟩,⟨(R u15 Z308 15),(R Z1335 u92 92),Z2211,(R u57 Z3112 57)⟩,⟨(R u76 Z602 76),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2416,Z3351⟩,⟨(R Z962 u17 17),Z1811,Z2636,Z3745⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4070,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1188,Z2029,(R u57 Z2924 57)⟩,⟨Z401,(R Z1391 u92 92),(R u101 Z2310 101),(R (R Z3179 u64 64) u190 190)⟩,⟨(R (R (R u15 Z745 15) u31 31) u143 143),Z1656,Z2470,Z3475⟩,⟨Z995,Z1847,(R u60 Z2655 60),Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4122,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1216,(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨Z455,Z1504,(R Z2354 u14 14),Z3211⟩,⟨Z897,Z1750,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3524⟩,⟨(R Z1041 u92 92),Z1905,Z2689,Z3911⟩⟩,⟨⟨⟨Z177,Z4167,Z177,Z177⟩,(R u121 Z1268 121),(R (R Z2143 u44 44) u170 170),(R u57 Z2956 57)⟩,⟨(R u15 Z525 15),(R Z1547 u78 78),Z2388,Z3294⟩,⟨Z928,Z1774,Z2589,Z3641⟩,⟨(R Z1102 u150 150),(R u101 Z1939 101),Z2797,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4050,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R u56 Z2863 56)⟩,⟨Z336,Z1339,(R Z2219 u108 108),(R Z3129 u53 53)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1635,(R Z2432 u79 79),Z3375⟩,⟨Z970,(R Z1817 u97 97),Z2643,Z3765⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,(R u56 Z1192 56),Z2042,(R u57 Z2928 57)⟩,⟨Z406,(R u21 Z1455 21),(R u101 Z2322 101),(R Z3183 u190 190)⟩,⟨(R u15 Z786 15),Z1723,Z2477,Z3493⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1866 u108 108),(R u56 Z2659 56),Z3871⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4126,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1225,(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨(R (R Z480 u12 12) u14 14),Z1515,Z2366,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z903,Z1755,Z2551,Z3561⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1910 37),(R (R Z2699 u120 120) u124 124),(R (R Z3944 u14 14) u78 78)⟩⟩,⟨⟨(R u76 Z182 76),Z1288,(R Z2166 u108 108),(R u121 Z2980 121)⟩,⟨(R u15 Z531 15),Z1583,(R u15 Z2392 15),(R (R Z3312 u120 120) u124 124)⟩,⟨(R Z934 u81 81),(R Z1787 u33 33),Z2593,Z3649⟩,⟨(R u85 Z1106 85),(R u37 Z1959 37),(R u56 Z2811 56),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1167 85),Z2011,(R (R u56 Z2882 56) u184 184)⟩,⟨Z363,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2276,(R u121 Z3143 121)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1642,Z2439,Z3412⟩,⟨Z981,Z1825,Z2647,Z3774⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4106,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u56 Z1197 56),Z2050,(R u121 Z2932 121)⟩,⟨(R u1 Z420 1),(R u85 Z1475 85),Z2332,Z3200⟩,⟨(R u76 Z820 76),Z1728,(R Z2484 u108 108),Z3500⟩,⟨Z1025,(R u37 Z1873 37),Z2663,Z3901⟩⟩,⟨⟨⟨Z151,Z4134,Z151,Z151⟩,(R u57 Z1239 57),(R u121 Z2109 121),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z495,(R Z1525 u14 14),(R Z2377 u78 78),Z3252⟩,⟨Z920,(R Z1760 u97 97),(R Z2563 u178 178),Z3602⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1914 37),(R u56 Z2766 56),(R (R Z3950 u14 14) u78 78)⟩⟩,⟨⟨(R u76 Z187 76),Z1305,Z2170,(R u121 Z3037 121)⟩,⟨(R u76 Z546 76),Z1592,Z2399,Z3318⟩,⟨Z943,Z1797,Z2610,Z3665⟩,⟨(R u85 Z1110 85),(R u37 Z1970 37),(R u56 Z2815 56),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4039,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1130 21),(R u101 Z1985 101),Z2850⟩,⟨Z289,(R (R Z1314 u28 28) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3105⟩,⟨(R Z564 u79 79),Z1606,Z2411,Z3325⟩,⟨Z956,Z1808,(R (R Z2619 u59 59) u179 179),Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4067,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1180,(R u56 Z2023 56),(R u57 Z2917 57)⟩,⟨(R Z377 u136 136),(R Z1388 u92 92),(R u37 Z2290 37),Z3168⟩,⟨(R u15 Z729 15),(R Z1653 u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3445⟩,⟨Z989,(R (R Z1843 u44 44) u164 164),(R u60 (R u56 Z2652 56) 60),Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4115,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 Z1202 56),Z2064,(R u121 Z2937 121)⟩,⟨(R u65 Z443 65),Z1496,Z2346,Z3208⟩,⟨Z883,(R Z1735 u33 33),(R u57 Z2490 57),Z3519⟩,⟨Z1038,(R u101 Z1891 101),Z2676,Z3908⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4147,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u57 Z1254 57),(R (R Z2138 u44 44) u170 170),(R u57 Z2953 57)⟩,⟨(R Z510 u78 78),Z1539,Z2385,Z3262⟩,⟨Z925,Z1771,Z2583,Z3635⟩,⟨(R u21 Z1081 21),(R u101 Z1936 101),Z2771,(R (R Z3959 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4043,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1142 21),(R u101 Z1995 101),(R (R Z2855 u117 117) u120 120)⟩,⟨(R Z323 u5 5),(R Z1336 u92 92),Z2214,(R u57 Z3117 57)⟩,⟨(R (R u76 Z612 76) u92 92),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2420,Z3352⟩,⟨Z967,(R Z1812 u97 97),Z2639,Z3746⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u56 Z1189 56),(R u56 Z2030 56),(R u57 Z2925 57)⟩,⟨Z403,(R Z1392 u92 92),(R u101 Z2311 101),(R (R Z3180 u64 64) u190 190)⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),(R Z1657 u92 92),Z2471,Z3488⟩,⟨Z1001,Z1851,(R u60 Z2656 60),Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4123,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1219,(R u57 Z2076 57),(R u121 Z2941 121)⟩,⟨Z459,Z1507,Z2356,Z3225⟩,⟨Z898,Z1752,Z2541,Z3525⟩,⟨(R u21 Z1044 21),(R u37 Z1906 37),(R (R Z2694 u120 120) u124 124),Z3916⟩⟩,⟨⟨(R u76 Z178 76),(R u121 Z1271 121),Z2161,(R u121 Z2977 121)⟩,⟨Z528,(R Z1550 u78 78),(R u15 Z2389 15),Z3300⟩,⟨Z929,Z1775,Z2590,Z3642⟩,⟨(R u85 Z1103 85),(R u101 Z1940 101),(R (R Z2802 u117 117) u120 120),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4053,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1158 85),(R u101 Z1999 101),(R u56 Z2875 56)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1340 u92 92),(R Z2220 u108 108),(R u121 Z3132 121)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1636,(R Z2434 u79 79),Z3385⟩,⟨Z971,Z1818,Z2644,Z3767⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4103,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1193,Z2044,(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨(R u1 Z408 1),(R u21 Z1456 21),Z2325,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u15 Z787 15),Z1724,Z2481,Z3495⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z1868 u108 108),(R u56 Z2660 56),Z3872⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4131,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1231 u120 120),(R u121 Z2100 121),(R u121 Z2945 121)⟩,⟨(R (R Z481 u12 12) u14 14),Z1518,Z2367,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨(R Z904 u17 17),Z1756,Z2553,Z3598⟩,⟨(R u85 Z1060 85),(R u37 Z1911 37),Z2753,(R (R Z3945 u14 14) u78 78)⟩⟩,⟨⟨Z183,Z1293,(R Z2167 u108 108),(R u121 Z2981 121)⟩,⟨Z532,Z1584,Z2394,(R (R Z3315 u120 120) u124 124)⟩,⟨Z936,(R Z1788 u33 33),Z2594,Z3651⟩,⟨(R u85 Z1107 85),(R u37 Z1960 37),(R u56 Z2812 56),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4057,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1168 85),Z2016,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z370,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1646,Z2444,Z3415⟩,⟨Z982,Z1831,(R u56 Z2648 56),Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4107,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1198 56),Z2052,(R u121 Z2933 121)⟩,⟨(R u65 Z434 65),(R u85 Z1481 85),Z2335,Z3204⟩,⟨(R u76 Z821 76),Z1729,Z2485,Z3501⟩,⟨Z1027,(R u37 Z1875 37),(R u60 (R u56 Z2664 56) 60),Z3902⟩⟩,⟨⟨⟨Z157,Z4139,Z157,Z157⟩,(R u57 Z1242 57),Z2117,(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u76 Z499 76),Z1527,(R Z2379 u78 78),Z3258⟩,⟨Z921,(R Z1761 u97 97),(R Z2565 u178 178),Z3603⟩,⟨Z1076,(R u101 Z1932 101),(R u56 Z2767 56),(R (R Z3951 u14 14) u78 78)⟩⟩,⟨⟨Z190,(R (R Z1309 u28 28) u154 154),Z2183,(R u121 Z3038 121)⟩,⟨(R u76 Z547 76),Z1597,(R u15 Z2400 15),Z3319⟩,⟨Z944,Z1798,Z2613,Z3666⟩,⟨(R u85 Z1111 85),(R u37 Z1971 37),Z2823,Z4033⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
