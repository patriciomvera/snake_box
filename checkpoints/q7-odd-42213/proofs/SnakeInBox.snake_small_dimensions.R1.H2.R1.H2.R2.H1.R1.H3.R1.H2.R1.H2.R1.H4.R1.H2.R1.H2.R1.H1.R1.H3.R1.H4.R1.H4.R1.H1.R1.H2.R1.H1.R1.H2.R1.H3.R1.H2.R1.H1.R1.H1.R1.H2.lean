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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653278580836) (lf 57349) (lf 57349)) (lf 16040452239) (lf 5436416017) (lf 2023651)) (node (lf 112709673787525) (lf 100617327796375) (lf 14832853147) (lf 9445872513900345131196)) (node (lf 10738647188) (lf 141300197728417) (lf 1153045214564843680) (lf 3326269)) (node (lf 127005875364007) (lf 468418346611146760) (lf 7047028777) (lf 1884262))) (node (node (lf 10000343173) (lf 4362477609) (lf 5704933395) (lf 8389566517)) (node (lf 7674638256168252850312) (lf 12550824091) (lf 123709890978005) (lf 141304359002305)) (node (lf 53330676293649) (lf 11953868503918762827780) (lf 4280131069392286416932) (lf 3260747)) (node (lf 97318121808009) (lf 1679437) (lf 68726792429645) (lf 109963242962996))) (node (node (lf 10134560903) (lf 3557187603) (lf 522468140014665748) (lf 2056315)) (node (lf 46732801122309) (lf 139100906021045) (lf 69825498701903) (lf 3293449)) (node (lf 10773348923201055662084) (lf 47834058006599) (lf 495453140528414790) (lf 3309933)) (node (lf 1417261) (lf 15906611405) (lf 13503584176538181550126) (lf 109964048269376))) (node (node (lf 9740205138888510980100) (lf 270245118056103956) (lf 122609976533143) (lf 68727732019261)) (node (lf 5838659591) (lf 1040449) (lf 1144037465621479630) (lf 3227943)) (node (lf 25841275035655) (lf 118210990497927) (lf 57731273498665) (lf 116557896908816)) (node (lf 15906349229) (lf 14027448463) (lf 958563) (lf 123159530176596)))) (node (node (node (lf 1106053) (lf 26941189333009) (lf 114912858284177) (lf 2056403)) (node (lf 96216999387271) (lf 1107986125593821334) (lf 16846119067) (lf 9445872510601273245884)) (node (lf 12483518610) (lf 140750441906336) (lf 194620404039779) (lf 3227973)) (node (lf 1035923583082487942) (lf 936859236700815496) (lf 128108474212521) (lf 100066832859176))) (node (node (lf 13221601413) (lf 106114751783081) (lf 14698586323) (lf 16980549861)) (node (lf 3422724115) (lf 35738222026805) (lf 139103322218709) (lf 141304291655872)) (node (lf 123708011454609) (lf 125907840344261) (lf 9003074085041039229124) (lf 3211601)) (node (lf 1044931881915957412) (lf 6241755205) (lf 139104127590573) (lf 126455917625396))) (node (node (lf 11208351879) (lf 11289668611578937106450) (lf 1098999269653364884) (lf 8523833435)) (node (lf 14295408787) (lf 139100905971885) (lf 6376087639) (lf 3227925)) (node (lf 125905692598437) (lf 47833655336967) (lf 131407277777095) (lf 3342703)) (node (lf 4094009381) (lf 5436465223) (lf 140203773255855) (lf 125357211287616))) (node (node (lf 110512261111943) (lf 522450545680875540) (lf 1108003719927611542) (lf 563017031416119388)) (node (lf 14429642899) (lf 450607) (lf 53332690051105) (lf 3195179)) (node (lf 56627600613383) (lf 127008023044231) (lf 7047274569) (lf 126453501706256)) (node (lf 3288719399) (lf 16040845519) (lf 1007699) (lf 139652204838996)))) (node (node (node (lf 1089541) (lf 3288719377) (lf 123709085556881) (lf 1728691)) (node (lf 26940249612297) (lf 499771) (lf 68725987057755) (lf 141304358887647)) (node (lf 6375612439) (lf 1613893) (lf 59930162520133) (lf 3162439)) (node (lf 26940786663433) (lf 647245) (lf 128108407095464) (lf 117659019165736))) (node (node (lf 7231862348606289805445) (lf 97318390276241) (lf 14698569875) (lf 16443547829)) (node (lf 12013707411) (lf 68723839311925) (lf 1135030266232520908) (lf 3195139)) (node (lf 55528357437477) (lf 125908377247941) (lf 9003074083391570215076) (lf 3342685)) (node (lf 1044931881915941000) (lf 6241755149) (lf 1957999) (lf 109963377180726))) (node (node (lf 13356032135) (lf 12550856883) (lf 1761367) (lf 17114833147)) (node (lf 14295670933) (lf 4362559543) (lf 123710025195735) (lf 3178789)) (node (lf 125906229502117) (lf 56630687883271) (lf 8781695141208057757862) (lf 3309947)) (node (lf 11879686309) (lf 7449731143) (lf 7449747505) (lf 116561655005256))) (node (node (lf 13490004101) (lf 1098977826827436180) (lf 6376104027) (lf 4612235521360850026556)) (node (lf 118209782145171) (lf 11732696719620588355630) (lf 53332622934048) (lf 3326251)) (node (lf 10847144907794660253702) (lf 1035945575865442438) (lf 7047258185) (lf 1474612)) (node (lf 3154436111) (lf 53331750412361) (lf 679987) (lf 138552827412566)))) (node (node (node (lf 2483200005) (lf 35737416605713) (lf 1008921229322190992) (lf 958549)) (node (lf 6493974569610265067656) (lf 483355) (lf 68725987057741) (lf 1153061709118554334)) (node (lf 1318945) (lf 46734143692805) (lf 59930162274341) (lf 3342663)) (node (lf 468400752277356552) (lf 1695949) (lf 7315693613) (lf 138549740404776))) (node (node (lf 4764803079) (lf 864788446912544912) (lf 51132995510293) (lf 17114783927)) (node (lf 14161240211) (lf 11658900736126696767532) (lf 6510338139) (lf 3326211)) (node (lf 29140078338053) (lf 954875284611965060) (lf 57731273252903) (lf 3228003)) (node (lf 1433773) (lf 14027432077) (lf 8523735119) (lf 125356540198966))) (node (node (lf 40134925950983) (lf 1482805) (lf 47834259308566) (lf 17114816699)) (node (lf 3691175955) (lf 532535) (lf 140202833862863) (lf 3309861)) (node (lf 1026915284316102788) (lf 118211393167559) (lf 1908841) (lf 98965710602256)) (node (lf 12684992677) (lf 4058707078566841466894) (lf 495455339618631728) (lf 126457259802696))) (node (node (lf 13490266249) (lf 3691405335) (lf 8255168603) (lf 141304224653501)) (node (lf 10805764233) (lf 4362477601) (lf 141302345474257) (lf 3178813)) (node (lf 127005338443943) (lf 44535120453641) (lf 57731139051561) (lf 1736788)) (node (lf 11879702671) (lf 5436448841) (lf 2007267) (lf 138553498501216))))) (node (node (node (node (node (lf 155653) (lf 138553901154406) (lf 155653) (lf 155653)) (lf 1071953480082833550) (lf 6510223377) (lf 2023635)) (node (lf 112161729937549) (lf 100617260679318) (lf 14967070931) (lf 9445872513900345000124)) (node (lf 10067542152) (lf 141300197630113) (lf 1153045214430625952) (lf 3244351)) (node (lf 127005338427527) (lf 114912455614661) (lf 128108608659657) (lf 2064508))) (node (node (lf 11074084997) (lf 3288670225) (lf 6107619411) (lf 7852564565)) (node (lf 7674638256168252833928) (lf 16845856923) (lf 139103322218715) (lf 141304358772929)) (node (lf 12953329809) (lf 11953940561512800755716) (lf 4280131071041755185188) (lf 3293515)) (node (lf 128104984289445) (lf 5436448837) (lf 68726792429613) (lf 116560312827956))) (node (node (lf 11208302727) (lf 3959873587) (lf 121510330671253) (lf 8523849851)) (node (lf 1243022085866012676) (lf 106115557138605) (lf 6510338127) (lf 3326217)) (node (lf 10773348927599370608644) (lf 56630151028807) (lf 495453140528414758) (lf 3342701)) (node (lf 3288703013) (lf 14832738445) (lf 140203773452495) (lf 116561118134336))) (node (node (lf 9731907719) (lf 522450545680990244) (lf 1108007568553951430) (lf 68727731888189)) (node (lf 5838921751) (lf 483383) (lf 1144036915530088654) (lf 3309863)) (node (lf 56628003282983) (lf 127007083520135) (lf 860263) (lf 117657408552976)) (node (lf 15906218125) (lf 14966972615) (lf 958547) (lf 125358553464916)))) (node (node (node (lf 1204357) (lf 3288719401) (lf 123709085573265) (lf 2056371)) (node (lf 113811198713999) (lf 135252212498582) (lf 9224371956933029675162) (lf 2089087)) (node (lf 14631002258) (lf 1153027620096835744) (lf 15504023779) (lf 3260741)) (node (lf 1384489) (lf 1044945627757707400) (lf 128108541542600) (lf 105564391079976))) (node (node (lf 11074183301) (lf 97318524493969) (lf 14295916691) (lf 16980549845)) (node (lf 3422740499) (lf 68723839311931) (lf 139103322218701) (lf 141304157438144)) (node (lf 123158188531856) (lf 125908377215173) (lf 9003074085041039229092) (lf 3342673)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 130307497500845) (lf 138550545711156))) (node (node (lf 13355835527) (lf 12282405043) (lf 1098995421161226388) (lf 8523833403)) (node (lf 117110136283283) (lf 864795044787683500) (lf 69825364418639) (lf 3277077)) (node (lf 99517145063557) (lf 56629748359175) (lf 131407143297191) (lf 3252619)) (node (lf 7315234853) (lf 6376005711) (lf 131407076245678) (lf 126456722931776))) (node (node (lf 9731907717) (lf 846776247694688404) (lf 1108007568553853078) (lf 563017031416119356)) (node (lf 12282159239) (lf 8523276335) (lf 53332689952801) (lf 3244331)) (node (lf 56628540203047) (lf 1035945575865450695) (lf 7047274537) (lf 138548129792016)) (node (lf 401455) (lf 14966972559) (lf 1007667) (lf 123159664394326)))) (node (node (node (lf 1409359877) (lf 35737416605737) (lf 123709085524113) (lf 9224480056518695862450)) (node (lf 44532435656713) (lf 4094124083) (lf 68725718605909) (lf 9445881521099734106334)) (node (lf 778273) (lf 46734412161093) (lf 59930162520101) (lf 3211591)) (node (lf 468400752277372964) (lf 745549) (lf 1941613) (lf 123156577386536))) (node (node (lf 1105927) (lf 106114751766673) (lf 981902380739747986) (lf 16443416757)) (node (lf 10403111059) (lf 68723839311917) (lf 1826911) (lf 3227907)) (node (lf 29139809902597) (lf 117111747289221) (lf 9003074085041038983332) (lf 3318163)) (node (lf 385069) (lf 14027432133) (lf 8523735143) (lf 116560447045686))) (node (node (lf 7305658333200028598407) (lf 12282388627) (lf 47834326425623) (lf 16980599003)) (node (lf 117110136283269) (lf 532539) (lf 140202833862875) (lf 3195173)) (node (lf 125905692565637) (lf 12027664488512367419398) (lf 9076843046387410583718) (lf 3342715)) (node (lf 12685025453) (lf 5302181903) (lf 7315529777) (lf 117661166649416))) (node (node (lf 110512261111941) (lf 9002857884217955877012) (lf 6241869907) (lf 563013732344234044)) (node (lf 118209782145159) (lf 1581121) (lf 53332622835744) (lf 3178801)) (node (lf 10847144912193109417990) (lf 1646665) (lf 7047258153) (lf 1490998)) (node (lf 7449468967) (lf 5436465225) (lf 549502932790951986) (lf 139652339056726)))) (node (node (node (lf 4630683653) (lf 4362477613) (lf 1728595) (lf 958517)) (node (lf 7674566190327676371080) (lf 1007675) (lf 68725718556749) (lf 1153061708850118878)) (node (lf 4362346513) (lf 55530236715013) (lf 4280131071041755430980) (lf 3162443)) (node (lf 92919941079177) (lf 1794253) (lf 8389501005) (lf 139649252048936))) (node (node (lf 2617434119) (lf 1466419) (lf 522468140014780484) (lf 16577781975)) (node (lf 7748434236364146507923) (lf 11658900734477227950124) (lf 53332690001999) (lf 3350935)) (node (lf 55528894341157) (lf 1026932878649892996) (lf 61029808365639) (lf 3309923)) (node (lf 1532077) (lf 14832738501) (lf 8523735087) (lf 126456051843126))) (node (node (lf 40134925950981) (lf 33538661834773) (lf 51682885550102) (lf 16846119099)) (node (lf 5838659603) (lf 8523358263) (lf 140202699612375) (lf 3326245)) (node (lf 1026919682631049348) (lf 127007486189767) (lf 7047274597) (lf 100065222246416)) (node (lf 11611185293) (lf 14027448519) (lf 60480119504944) (lf 138551887888456))) (node (node (lf 7379454313395251101828) (lf 30239992635415) (lf 4501428942933745877018) (lf 141304224522429)) (node (lf 10805747849) (lf 35738154827808) (lf 1153045214564942032) (lf 3195197)) (node (lf 100616656707719) (lf 468418346611163204) (lf 860233) (lf 1753174)) (node (lf 16040468655) (lf 6510223437) (lf 2007251) (lf 139653010145376))))) (node (node (node (node (node (lf 155655) (lf 139653412798566) (lf 155655) (lf 155655)) (lf 1450033) (lf 101553310987325458780586000) (lf 2023603)) (node (lf 112161729912964) (lf 135252212596902) (lf 16846151899) (lf 9445872513899808129212)) (node (lf 10738647176) (lf 106115489988768) (lf 1859683) (lf 3350935)) (node (lf 127005875298439) (lf 114912455614601) (lf 128108608659625) (lf 2080894))) (node (node (lf 13221568645) (lf 4362477585) (lf 5839151123) (lf 7852564533)) (node (lf 1204243) (lf 1126003273486450842) (lf 139103053766869) (lf 141304224555201)) (node (lf 15100813457) (lf 11953940565911115702276) (lf 128108474179749) (lf 3342667)) (node (lf 128104447385737) (lf 6241787981) (lf 13429788191944442740780) (lf 123157382692916))) (node (node (lf 13355786375) (lf 3691405331) (lf 1098999269653364932) (lf 8389615707)) (node (lf 1243039678052057092) (lf 139101174472885) (lf 8523620447) (lf 3244301)) (node (lf 99517413531813) (lf 43435608825863) (lf 468430992672604198) (lf 3285391)) (node (lf 4094042157) (lf 15906480269) (lf 140203773452463) (lf 117660629778496))) (node (node (lf 11342520455) (lf 522450545680990228) (lf 999917328870719638) (lf 68727329366109)) (node (lf 47832446984199) (lf 8523309111) (lf 1843297) (lf 3326247)) (node (lf 30239321546759) (lf 127008023109831) (lf 7047274569) (lf 123154966773776)) (node (lf 8707709976289488437388) (lf 16040714439) (lf 958515) (lf 126458065109076)))) (node (node (node (lf 1204359) (lf 35737416622097) (lf 123709085556937) (lf 1859795)) (node (lf 113261375783055) (lf 1107986125593821334) (lf 1810525) (lf 8523833439)) (node (lf 14631256219) (lf 140750441808032) (lf 15436906723) (lf 3293509)) (node (lf 26940786663461) (lf 1044949476249747592) (lf 128108541542568) (lf 109962437656616))) (node (node (lf 13221666949) (lf 106114751783057) (lf 14698602707) (lf 16980549813)) (node (lf 10134659219) (lf 68723570860085) (lf 139103053717709) (lf 3162371)) (node (lf 1351717) (lf 117111478853765) (lf 8707908163813707907236) (lf 3178845)) (node (lf 1044928033423917192) (lf 5167947789) (lf 130307430383788) (lf 139650057355316))) (node (node (lf 11208417415) (lf 12550840499) (lf 9003002017000365523092) (lf 8255135803)) (node (lf 12147925125) (lf 1135012671898730668) (lf 6376054863) (lf 3293461)) (node (lf 125906229469349) (lf 56630687948871) (lf 9076870068535266394310) (lf 3187075)) (node (lf 7315365933) (lf 7449747535) (lf 139654017433774) (lf 138551351017536))) (node (node (lf 92918464454789) (lf 1098981675319574692) (lf 9076798001593970114710) (lf 563017031415988284)) (node (lf 14429642887) (lf 1040439) (lf 53332555735073) (lf 3260715)) (node (lf 56628540137479) (lf 963883583378350214) (lf 57731273269289) (lf 139647641436176)) (node (lf 7449485359) (lf 16040714383) (lf 811091) (lf 125358687682646)))) (node (node (node (lf 2483101701) (lf 26941055115281) (lf 1008921229322191048) (lf 1024117)) (node (lf 2951695242168969052172) (lf 8254890043) (lf 53332555767885) (lf 1153061709118619886)) (node (lf 221207) (lf 55530505183301) (lf 55531981545509) (lf 3227975)) (node (lf 468396903785332744) (lf 745551) (lf 8389501029) (lf 125355600674856))) (node (node (lf 1543577607) (lf 106114751733905) (lf 1744981) (lf 17114783975)) (node (lf 12013723795) (lf 68723570810925) (lf 53332690034775) (lf 3252619)) (node (lf 55528894308389) (lf 125907840311429) (lf 1892455) (lf 3162467)) (node (lf 483373) (lf 14832771277) (lf 7449927759) (lf 117659958689846))) (node (node (lf 1122313) (lf 12550824083) (lf 51682885648454) (lf 16980598971)) (node (lf 954862087049461892) (lf 8523358267) (lf 123710025162959) (lf 3227941)) (node (lf 125906229436549) (lf 12027736546106405347334) (lf 9076870068535266164902) (lf 1179664)) (node (lf 11879686285) (lf 7449862223) (lf 60480388137040) (lf 123158724870216))) (node (node (lf 11342585993) (lf 1098981675319459988) (lf 8255152219) (lf 139105067180221)) (node (lf 963870385950048390) (lf 4362575921) (lf 53332488618016) (lf 3309875)) (node (lf 100617059377319) (lf 44535120453701) (lf 7047258185) (lf 1572928)) (node (lf 909359) (lf 6510223439) (lf 2023669) (lf 125359358771296)))) (node (node (node (lf 4630814725) (lf 3288702993) (lf 5839167571) (lf 8389566565)) (node (lf 7674638247921714299016) (lf 12685107379) (lf 12839492374438441861196) (lf 1148555360443678942)) (node (lf 6509830161) (lf 55531042086981) (lf 4280131071041755430948) (lf 3195211)) (node (lf 128104447402149) (lf 1794255) (lf 8389500973) (lf 100067638165556))) (node (node (lf 4764917767) (lf 3691421747) (lf 522468140014780436) (lf 16577781943)) (node (lf 1220629) (lf 106115557187765) (lf 69825498701911) (lf 3178761)) (node (lf 55528894275589) (lf 1026937276964839556) (lf 56631493189671) (lf 3342691)) (node (lf 1532079) (lf 15906480325) (lf 69826438291535) (lf 138550679928886))) (node (node (lf 40134926016521) (lf 29140480991253) (lf 122609976631495) (lf 2072701)) (node (lf 47832446984211) (lf 532527) (lf 140202699579599) (lf 3162407)) (node (lf 1368103) (lf 113812943986823) (lf 7047274597) (lf 105562780467216)) (node (lf 15906218149) (lf 14966989007) (lf 59380607877168) (lf 139651399532616))) (node (node (lf 1207006484530044932) (lf 3691307031) (lf 14967087323) (lf 139104127525053)) (node (lf 87970997764232) (lf 106115557105825) (lf 1013431976714698912) (lf 3244349)) (node (lf 127005875314855) (lf 468414498119122952) (lf 860201) (lf 1835104)) (node (lf 11745419407) (lf 6510223433) (lf 2007219) (lf 126459138850916))))) (node (node (node (node (node (lf 141838207991812) (lf 139654889193596) (lf 141838207991812) (lf 141838207991812)) (lf 35737416622121) (lf 123709085573321) (lf 2056419)) (node (lf 3154255887) (lf 135252212596886) (lf 14698569883) (lf 9335178535360133824700)) (node (lf 10738630792) (lf 140750441906352) (lf 6913040483) (lf 3178821)) (node (lf 819750800968704134) (lf 1044949476249747652) (lf 128108608430249) (lf 98967321215016))) (node (node (lf 10000375941) (lf 91880723694654925561987088) (lf 14430150867) (lf 7852433461)) (node (lf 1543675923) (lf 1548349) (lf 123709890928845) (lf 141304291885280)) (node (lf 15101075617) (lf 117111747322053) (lf 130307497435301) (lf 3178833)) (node (lf 792726454291169416) (lf 7315529805) (lf 139104127590605) (lf 125356405981236))) (node (node (lf 10134610055) (lf 3959840787) (lf 990909030104334484) (lf 8389615675)) (node (lf 12147925139) (lf 139101174472877) (lf 69825364451415) (lf 3178773)) (node (lf 95119098552453) (lf 56630687899719) (lf 495453140528185382) (lf 3309935)) (node (lf 7315267629) (lf 1695823) (lf 131407143362735) (lf 123158187999296))) (node (node (lf 13490004103) (lf 522446697188851732) (lf 1108007568553951382) (lf 68726792364093)) (node (lf 12282159251) (lf 1040443) (lf 53332690051153) (lf 3162411)) (node (lf 56628540153895) (lf 127007486173319) (lf 7047274537) (lf 125353990062096)) (node (lf 1433647) (lf 13893165199) (lf 1007715) (lf 138552693194836)))) (node (node (node (lf 9798992004) (lf 4362477615) (lf 114912724066449) (lf 1859763)) (node (lf 113261375774854) (lf 1531963) (lf 53332555817045) (lf 69827176546398)) (node (lf 270359) (lf 1153027620096835744) (lf 1876069) (lf 3342661)) (node (lf 22542605918217) (lf 1044949476249731208) (lf 128108541313192) (lf 116559507521576))) (node (node (lf 13221798021) (lf 106114751766697) (lf 14430134419) (lf 16443547861)) (node (lf 10403094675) (lf 35738221977645) (lf 1008927827197329612) (lf 3187075)) (node (lf 29140078370853) (lf 125907571875973) (lf 9003056068993060733092) (lf 3277149)) (node (lf 1044931881915957384) (lf 7315628109) (lf 138554371571884) (lf 105565330604086))) (node (node (lf 13355901063) (lf 12148170899) (lf 1098999269653250196) (lf 13946306041455445753914)) (node (lf 14295408773) (lf 1135011022429913260) (lf 8523604055) (lf 3326229)) (node (lf 125905424130181) (lf 56630151012359) (lf 9076870068535266394278) (lf 3219847)) (node (lf 3984766962290204639244) (lf 6375989319) (lf 7449976913) (lf 139650862661696))) (node (node (lf 11342520453) (lf 1098981675319574676) (lf 1794139) (lf 563017030879117372)) (node (lf 14429905047) (lf 1040431) (lf 53332622934096) (lf 3309867)) (node (lf 10846928735012546469894) (lf 1035941177416278150) (lf 860261) (lf 1376296)) (node (lf 385063) (lf 1712209) (lf 811059) (lf 126458199326806)))) (node (node (node (lf 4630585349) (lf 3288703017) (lf 941365585509941392) (lf 958565)) (node (lf 114910844690577) (lf 483379) (lf 68725987057749) (lf 1153061709118619870)) (node (lf 778263) (lf 55531042054213) (lf 59930430971973) (lf 3293511)) (node (lf 468400752277372936) (lf 181425459019852) (lf 7315693645) (lf 126455112319016))) (node (node (lf 2617319431) (lf 797232803100295312) (lf 51132995624981) (lf 17114783959)) (node (lf 12013756563) (lf 11658630518499585720364) (lf 69825498701915) (lf 3293443)) (node (lf 55528088969221) (lf 125908377182341) (lf 61029942616135) (lf 3195235)) (node (lf 163831125229612) (lf 15906513101) (lf 7449927727) (lf 123157516910646))) (node (node (lf 40133315338247) (lf 837769598330101906) (lf 51682885648406) (lf 17114816731)) (node (lf 1237015) (lf 4362526767) (lf 140202833862871) (lf 3260709)) (node (lf 810742502202318980) (lf 12027736550504854511622) (lf 9076870067985174806694) (lf 92368640737296)) (node (lf 15906250925) (lf 7449731087) (lf 60480388137008) (lf 125357748158536))) (node (node (lf 13490069641) (lf 1499191) (lf 6376087635) (lf 141304224653533)) (node (lf 10805764245) (lf 4362575905) (lf 123710025113761) (lf 3326259)) (node (lf 96218610196615) (lf 40136939708425) (lf 7047258153) (lf 1638472)) (node (lf 11879702695) (lf 53331750395977) (lf 2056437) (lf 126458870415456)))) (node (node (node (lf 9463472261) (lf 35737416572945) (lf 6107603027) (lf 8389566549)) (node (lf 7674638256168252850316) (lf 12685107355) (lf 12839492372788973043788) (lf 141304359002337)) (node (lf 6510092321) (lf 55531042021381) (lf 4280113054993776934948) (lf 3244363)) (node (lf 128104447402121) (lf 14631420108) (lf 7315497005) (lf 105565196386356))) (node (node (lf 4765048839) (lf 3959857203) (lf 522464291522641940) (lf 16577650871)) (node (lf 46732801122323) (lf 139101174472891) (lf 6510338135) (lf 3211529)) (node (lf 10773132750418941878276) (lf 1630279) (lf 61029808136231) (lf 3195245)) (node (lf 12483674284) (lf 13758931085) (lf 69826438291503) (lf 139650191573046))) (node (node (lf 9740061023700435124228) (lf 33538661720085) (lf 118211661586583) (lf 68727732019293)) (node (lf 3691175943) (lf 8523358255) (lf 1008928926708973774) (lf 3211559)) (node (lf 30239724216359) (lf 127008023060679) (lf 57731273498697) (lf 109960827043856)) (node (lf 12684992653) (lf 16040730831) (lf 1007733) (lf 117661971955796))) (node (node (lf 95117487743109) (lf 30239925518358) (lf 16846135515) (lf 9445872513900345131228)) (node (lf 87970997764232) (lf 141300197728433) (lf 1153045214564941984) (lf 3277117)) (node (lf 127004935774343) (lf 468418346611163144) (lf 7047028777) (lf 1867876)) (node (lf 16040452263) (lf 53331750363153) (lf 2056439) (lf 138553766936676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1152404c34708a9 0x1eea405c34d0976 0x1814145480d8ac6 0x17f413a42838506) (w 0x92c143426b84d6 0xa2e20e845684eb 0x203e33485e90875 0x1a12408c6a30a05)) (q (w 0x118a342c6890bee 0x9fa344c63709ba 0x116a409c5450bde 0x17e42994815868e) (w 0xbac0db452d8a5a 0x1acc35a85338dd6 0x183c2a74817800e 0x182434948198c0a))) (q (q (w 0x2bc084481b8c06 0x207e2f88456903b 0x111e22785fb088d 0x18ac33f86090891) (w 0x18ac328867e889f 0x208e20e843c9043 0x19b2412c63708cd 0x180c23548278c86)) (q (w 0x13541ac846588ca 0x20a6196844a88d7 0x141c2a0482b81a6 0x19443508682905b) (w 0x20c60688448905f 0x20ba419c6510d05 0x13fa41ac2c50c5a 0xb2434148378d46)))) (q (q (q (w 0x176a41cc69f0ca2 0xd84029483b8ac6 0x20fe2f6851e907b 0x1e2c3e085890f91) (w 0x210e2c485289083 0x11a2422c35f0aa5 0x190c347484786be 0x212e11e82669093)) (q (w 0x1154426c5e90d1d 0x110630c8440909f 0x1a02428c3270889 0x18cc41848538ca2) (w 0x21561b084649063 0x1fd2419c69f1065 0x3443bc48578aba 0x181413748598ee2))) (q (q (w 0x217611781be90b7 0x4c425c61b1095 0xc9c223485f802a 0x9a42f2826090c3) (w 0x1f4406887a084c3 0x1eb406887e884d3 0x1bbc39987228bcb 0x213a431c1b7072e)) (q (w 0x3a1e9c3d307ae 0xb1434143d786c2 0x1bc2433c62d10cb 0x1122378c1b70d76) (w 0x18e41434869884e 0x21b60bd828290d7 0xc1a437c41d087d 0x94c1434871858a))))) (q (q (q (q (w 0x21d62f7851e90e7 0xe3243bc655037d 0x3a43cc38b0766 0x49c3cf487b84a6) (w 0x141c28f487d8f4a 0x22062c9868490ff 0x2152437c61910dd 0x1844144485589a2)) (q (w 0x194c24548838c06 0x221e31c8288910b 0x6da444c5f1087d 0x5fc0d746ef8dde) (w 0x21ec144488b8b0e 0x22362fe867e90f7 0x141c447c5b30a81 0x8bc0a281b09123))) (q (q (w 0x13411481ae9127 0x2d412680f5037e 0x18fc14448939126 0x225e073800e912b) (w 0x226e3df889981d6 0xbea44ec5950ce5 0x154083489f8232 0x228e03b81049143)) (q (w 0x184a452c22505f5 0x1944349465b8cb6 0x22a63a586b2914f 0x16ba455c0070dd6) (w 0x22b6294852f03ba 0x16bc0eb81dd0361 0xb0416481be915f 0x1c454871e9163)))) (q (q (q (w 0x8f413148a9872e 0x22d63a5871e9167 0x115245bc5e70a39 0x1b40d848b9897a) (w 0x22ee2d3852880db 0x146a35cc6bb0d71 0x184a35dc43b0bda 0x4d40c948bd84a2)) (q (w 0x6fa460c573117f 0x190c33448c384a2 0x231e3298612918b 0x1f02464c12d04cd) (w 0x1ee2465c7c9062e 0xff427a48cd8b2a 0x234632c81be919f 0x19aa469c2b105f5))) (q (q (w 0x100c27948d58b3a 0x236618b843a91af 0x1ace35a86b3000d 0x1e9a35ac61f0cd9) (w 0x1ad246dc7a1062e 0xc5c3d846b58562 0xeac33448dd8f72 0x2386461828691bf)) (q (w 0x92c13648e38302 0x239e0bc81be91cb 0x23a61fe857f06fd 0x992455c8ab036d) (w 0x1ad415888eb8bd6 0xff41bd46b58c3e 0x1bae37581b691db 0x23be21e85e90cd1)))))) (q (q (q (q (q (w 0xe5a478c5e70a35 0xaf40df471f8e3e 0x23d62f4866c91e7 0x15c41bd48f78876) (w 0x16ac29548f9862e 0x230611088c08b57 0x95a47dc1d904dd 0x100c3af40b7816e)) (q (w 0x16a4295425787fa 0x23fe188843e91fb 0x1a480c4950875 0x116a356c6af0d5a) (w 0x12cc27846af81ae 0x241632886949207 0x1122483c23d04fd 0x14ba484c0bd091a))) (q (q (w 0x1654334490b866e 0x17ac336490d8c3a 0x244611d8286921f 0x1e2a489c337088d) (w 0x119a48ac7af02fa 0xa843094917884e 0xad433542a38546 0x1e408349198b3a)) (q (w 0x2476112875a9237 0x111a479c2c311e5 0x109c225491f8622 0x248e2f7851c9243) (w 0x7f4047492584ce 0x249e2f6854083fb 0x8b4479492988b2 0x9b2495c30d0612)))) (q (q (q (w 0x75c340860b03a2 0x24be2d9868e925b 0x8da498c5c5037d 0xc3418481fb03a6) (w 0x24ce26a8462846f 0x118a49ac5b30bb5 0x11a249bc42d09a2 0x24e631f80f1085e)) (q (w 0x24ee31f84d70d2d 0x232c49ec623087d 0x141c2a1493f8f92 0x9340ac826c9283) (w 0x14414449438376 0x4b41354945809e 0x25261f285cc928f 0x16f62de85bf10c5))) (q (q (w 0x153a2dfc5ed0a89 0x10c082494b8a16 0x253e0778286929b 0x334083802304e1) (w 0x254e2f3854092a3 0x12ac4aac40d0a05 0x7dc075818892af 0x19aa4acc285050e)) (q (w 0xcfc2ab495b8b2a 0x148a4afc5b112bb 0x133c40349618b2a 0x8408049638fe2) (w 0x12342234965820a 0x25a6200838092cf 0xa124b5c1f70619 0xd1c2a2496d8302))))) (q (q (q (q (w 0x1854413496f8a0e 0x25ce2df845892e3 0x147a4bac6390509 0x1a8c49d49778622) (w 0x16042b587d89277 0x185430c87e692f3 0x25f61a3845892f7 0x21224bfc0d10895)) (q (w 0x155c2c749818b66 0x2616084848a9307 0x1a524c3c4cf0515 0x262631a85570c0e) (w 0x262e2fc860f04d9 0x26224c6c6350aa5 0x183c13849898b8a 0x7ec186498f8bf2))) (q (q (w 0x18cc213897e9323 0x26560fd86949327 0x1a4cbc3b70a05 0x135c23246b98d72) (w 0x266e02e83809333 0x17724cec2a70611 0x25ac142499f8802 0x268e0de82cc9343)) (q (w 0x2696318815504e1 0x1a544d3c1ff0509 0x24d24d4c6390ca2 0x18f44b649358802) (w 0x26ae31e827492db 0x9c24d6c33f08a9 0x135c41248fb91f6 0x2c00480f4935f)))) (q (q (q (w 0x26ce0ae82829363 0x251a4dac5b30bad 0x16c434e4947854e 0x26e60fb8282936f) (w 0x9d24ddc5070a89 0x26a445849bd8c72 0xcac0ac49a98496 0x2706138844b137f)) (q (w 0x11224e1c2230ec1 0xafc0df49c58952 0x6f416749c7858e 0x7ec48249c98372) (w 0x26e418649cb938e 0x2736012844a9373 0x1c224e7c2230eb9 0x22d61918397116a))) (q (q (w 0x14c24e8c5950b36 0xc224e9c67f0c0e 0x17fc34d49d5858a 0xc5c3ff46998d32) (w 0x93c07a469b8fb6 0x1240fe49d78496 0x2de15080b68093 0x222a0fec62d1071)) (q (w 0x18a447e42a180d2 0x222e317890a9073 0x25ba47ec63312fd 0x18a44e9490b8abe) (w 0xb26164892c92df 0xf4a471c63d11c5 0xbfc4e543d38996 0x24d62b28934925b))))))) (q (q (q (q (q (q (w 0x1a35bc6b7000d 0x1b9c0db40078d62 0x1b9e37481b68d63 0x9220dbc6ed036d) (w 0x1bdc12446e98dea 0x1bb638d83968493 0xe5a37ac71d072d 0x1c8c1cb46f78e42)) (q (w 0xe5e39283968e37 0x142238ec7390a11 0x1cdc28447218e7a 0x1c9639d85088e47) (w 0x193a284c7350a11 0x1d4432747358ea6 0x1b763a686dc8c9f 0x1ac2388c74d0e21))) (q (q (w 0x1d3437646b18e9a 0x14263a685088ddb 0x1bea369c74f0da5 0x1d3c39f46fb8e9e) (w 0x1e3a780068e6f 0x1bd2373c74f0dcd 0x1d3c39146f58e9e 0x1b263a586c88e47)) (q (w 0x1b8236ac74b0da9 0x1d2c38446e18e96 0x1c563a587148e13 0x1b5a38ec74b0e39) (w 0x1d1438546d78e8a 0x6de3a281b68e17 0x1b0237bc7450ded 0x1ccc36646c18e66)))) (q (q (q (w 0x1c36399870c8d9b 0x1ada38bc7330e2d 0x1ccc38d46b78e66 0x1b6e38286da8e37) (w 0x1b0a372c7050dc9 0x1c1436746c38e0a 0x1c0638287008d9f 0xb22124c7050491)) (q (w 0x238c14142c98c5a 0x1cce31f894e8e0b 0x99a39cc24b1125 0x4d4492473b8bde) (w 0x19cc2c985308e7b 0x112c246860d0e7f 0x148a3a2c62f088e 0x21d4131474b826a))) (q (q (w 0xcb4007474d826a 0x1124223842b0e9f 0x1e0a3a8c62b0952 0x8fc45547538562) (w 0x18943a648758482 0x224e310895a8e9b 0x154a471c61d12b5 0x256e0be89258c7a)) (q (w 0x25fe26984d9073d 0x272e2d989b31281 0x16b40f0c1e10d05 0x111c1de860913a7) (w 0x12a4227862b0892 0x6b40e8815a889f 0x27660bf85870542 0x196447d82cd04dd))))) (q (q (q (q (w 0x8f413249db8c16 0x534127827093bb 0x2786075886a93bf 0x147c0e383ab10c5) (w 0x194434b49e38a3a 0x10941a486b293cb 0x1c6a4f3c45708b6 0x1ea24f4c4cd0992)) (q (w 0xb643df49eb8b66 0x3ac00749ed85c2 0x27c60a5827093df 0x20024f9c62d0496) (w 0x15bc3dc49f58ade 0x15bc2bd87d693ef 0x27ee2b787fe93f3 0x1dc24edc5f713b5))) (q (q (w 0x274c33f49fd8562 0x185430b87fe93a7 0x20c4215800e93ff 0x280e16c87b09403) (w 0x281630b861b0f4d 0x281e22283bd13a5 0x12a431588210ca2 0x267e2bd899e9413)) (q (w 0x282e09a862504c5 0xc32496c92d0619 0xc244e38a0d845a 0x2846188844c941f) (w 0x282a496c92d0611 0x9b2449c8930bd6 0x250c1268a138056 0x285638383209287)))) (q (q (q (w 0x187428e85e70cd1 0x108420f88a8942f 0x286e1fe83809433 0x147a50ec3fb09e9) (w 0x7742d64a1f825a 0x11b2511c3c11443 0x22241324a258966 0x1a0c0eb8876944f)) (q (w 0x5a445548778d0a 0x7740ac4a2982c6 0x182c136826f0056 0x9ba515c6850d06) (w 0x6fa4a1c24d1286 0x150a516c233045a 0x28be28385b302ce 0x28c61fa83fb072d))) (q (q (w 0x2502519c5970ba9 0x12e42784a3582ce 0x28e611082fa946f 0x169251dc7470b81) (w 0x28da3a0c71b0e82 0x123c21d4a3d891e 0x29060b98192947f 0x18dc4f24a438a2a)) (q (w 0x291e2468880948b 0xaec0dbc1b70dfd 0x287624a8a1c8577 0x1512524c1d102b1) (w 0xf043414a4b82ce 0x293e1ac8688949b 0x9fa528c4ad10a1 0x1a844f24a5382ca)))))) (q (q (q (q (q (w 0x295e246843c94ab 0x175252cc5930ba9 0x165428d4a5b8b66 0x297e32188e294bb) (w 0xa5435886f9056d 0x165424b8a1694c3 0x299626184f294c7 0x29843344a679462)) (q (w 0x90c2f94a618ce6 0x29ae323866c94d3 0x20aa536c6370d39 0x58c2a1482b8c66) (w 0x1a844294a6f8b6e 0x29ce00d852294e3 0x29d631d835f08c5 0x6c19086b90e1d))) (q (q (w 0x29de125826e8643 0x17ca53cc2930be5 0x7143394a7b8a0e 0x168418e86ba94fb) (w 0x29ae1558a6a8b43 0x151253fc8f10cd1 0x7a44a04a81807a 0x141c28e41ed83da)) (q (w 0x1502542c6171507 0x1e0a543c3cf07aa 0xb1453b4a89858a 0xec5404a8b8c5a) (w 0x2a36283851a9503 0x9ca539c13714e5 0x148a547c62d1162 0x1a0a548c3a9075e)))) (q (q (q (w 0x18b416282730c16 0x2a561d7851a9527 0x19fa54bc35f0a99 0x168c2914a998b26) (w 0x13cc1e6868e9537 0x144c2f944c18982 0x23c433545138cbe 0x2a761f8837e91e3)) (q (w 0x65254fc02f001d 0x71c53e4aa18032 0x2a8e355869694fb 0x9d2552c427108d) (w 0x4b40cc4aa78c7e 0x112c1dd84b09553 0x2ab60ae828c9557 0x19b2557c7150e3d))) (q (q (w 0x84c3774ab18c8a 0x181c34e4ab3840e 0x32c47d89c0956b 0x27064158633049e) (w 0x18fc1b080f308d1 0x2ae620f843a956f 0x151255dc1670329 0x141c2b08a3507a2)) (q (w 0x109c53a4abd82ce 0x2afe19f846494eb 0x112422583bb0675 0x2b0e00580cb1583) (w 0x13c251fc41f147d 0xf9434e4ac5891a 0x2b263058270958f 0x17ca565c4970f79))))) (q (q (q (q (w 0x165435d4acd84f2 0xe7a567c623092e 0x32c0074ad186b2 0x2b56213882a95a7) (w 0xe2a56bc6450cd1 0x61a56cc879067a 0x61e2a9854d03fe 0x2b6e1c688790831)) (q (w 0x2b761c68025070d 0x112a56fc33d070d 0x284c1374ae18196 0x2b8e02083889427) (w 0x1732572c42f001d 0xf3c2794ae787be 0x2992574c3f106f6 0x2a1c2794aeb87e2))) (q (q (w 0x2bb60b6827e950f 0xf361e683c90a81 0x5d41424a87950e 0x2bc626d846295df) (w 0x19aa579c1cb027d 0xf941b74af58562 0x13c257cc54915ef 0x7c0424afb897e)) (q (w 0x202200fc09f0142 0x35c141409f8bd2 0x2bfe203850095fb 0x75401383c30109) (w 0x3a0eac09b0142 0x4140638b0180ce 0x3340834b038202 0x1a944ea4b0580e2)))) (q (q (q (w 0x2c2631c8904960f 0x1ea585c4a9088d 0x2c3608280d5001a 0x23c2496c6391259) (w 0x18744784b0f8b2a 0x402588c59511e3 0xc5c1be4b1381de 0x1354022836e962b)) (q (w 0x40a58bc46708d2 0x2c3a58cc2890086 0x119a587c6250562 0x15bc3ca4b1b81de) (w 0x2c7e06b8456963b 0x2412496c6a11259 0xff42794b218d42 0x3bc44184689647))) (q (q (w 0x2c9e20185dc964b 0x2ca62da83430a81 0xa2a595c4bf0515 0x15a43cb4b2d81c6) (w 0x1040834b2f8f1a 0xc041354b318202 0x2cce012802f020e 0xa2a4dfc32d137d)) (q (w 0x1c1c1914b3581ae 0x23ec0ac4b378d5a 0x26d259dc2711673 0x131459149b58ac6) (w 0x2cfe25f84ee967b 0x20225a0c63304dd 0x35c141815d0b7e 0x16fe1a38569102a)))))))) (q (q (q (q (q (q (q (w 0x13ba5a1c49712e1 0x12fc2794b4587fa 0x23625a4c11f168f 0x109c23448d98c46) (w 0x2d3602681889697 0xf625a7c5b90d1d 0xf4e2dc834107a6 0x11121ecc61d14b9)) (q (w 0x109c2224a5d8622 0x1a5c4d388d096a3 0xcac2224b538d32 0x4a60948a0e96ab) (w 0x1472507c0f31695 0x13c25abc5070ab6 0xbea5acc491096a 0x10f25adc2b314fa))) (q (q (w 0x184a23bc47108ee 0xac44494b5d8a16 0x1114016844896bf 0x9bc1278a9e96c3) (w 0x2d962268b6384d6 0x235a5b3c23d0be5 0x15ec1bd4b69823a 0x170c1ad854c96d7)) (q (w 0x5341354b6d8c6a 0x2a5e31d8a9696df 0x11a24efc63113bd 0x7740ab4b718c76) (w 0x2dd603c810296e7 0x1132423c63b108d 0xcac2254b778a4e 0x2b7e56e8ade96f3)))) (q (q (q (w 0x14025bdc62b1389 0xf8c2344b7d8816 0x49c0804b7f88ce 0x2e0e03a80fc9703) (w 0x2e1622483bb0895 0x1a22555caab0891 0x47c2784b8786ca 0x2e2e25384469713)) (q (w 0x2e36231804f08cd 0x11a25c7c3bd0b59 0x18841324b91809a 0x2f43a24b93847a) (w 0x1d161318265025a 0x9ba5cac065035d 0x23f422386110cf6 0x18bc5bc4b9781a2))) (q (q (w 0x29463158a5096f3 0xa7c0844b99884e 0x2e761b1838a9737 0xd8c285817f1319) (w 0x2e7e3048682931b 0x13fa4cbc9970d09 0x111a5d0c6a5024e 0x2e960688ba38656)) (q (w 0x31c127842f0175 0x21541cf40bb81d2 0x78c2d7485588d6 0x2ea62158b78974f) (w 0x22125d5c50b0a5d 0x1a944324bad89a2 0x134c32b848a90cb 0xf741ef8698975f))))) (q (q (q (q (w 0x1114304867e9763 0x2ece31583b3076e 0x14025dac0710711 0xacc46a4bb7824e) (w 0x89420085da91ab 0x2eee2168b8c9773 0x211a5dec2210bb5 0x4b42964bbf885e)) (q (w 0x19c1ee83889783 0x118a5e1c0ed08ca 0xe7423e8bc586de 0x10ea5e3cb850962) (w 0x3444344bc9892e 0x2f2e216846690d3 0x18342978b730a51 0x5f40d64b738bf6))) (q (q (w 0x2ea60648ba8979b 0x3ac5e7c0670209 0x2c660758b1897a3 0x15125e9c12105f5) (w 0x18ac2224bd582ba 0x1a7c4104bd78952 0x5f41444bd98952 0x344319827097b7)) (q (w 0x40a50fca1f17bb 0x2c925efc025005a 0x2c9631f8043008a 0x245a5f0c39b09c1) (w 0x12cc27e4be38c7e 0x92c318827097cb 0x534063827097cf 0x1e40824be98c62)))) (q (q (q (w 0x2fb6370817297d7 0x9fa5f7c14d17cd 0x3340074bf1903e 0xda45724bf3818e) (w 0x2b9631d846508ce 0x9b22e6c1fb0b99 0x2172136c14d049a 0x18f4142485d8452)) (q (w 0x2fde20e845897eb 0x2fe601684430679 0xdb25fdc6350a99 0x2ff62a785510c76) (w 0x2ffe1d78471072d 0x22f2552c63b1549 0xbac43148bd8c7a 0xbc0ab4c0185ca))) (q (q (w 0x3016285895a9807 0x1ae22b2c5651651 0x23da594c0bf0182 0x10b45d648f7892e) (w 0x10341cf4bad8946 0x21d41324c07880e 0x18dc2168af090eb 0x302615a866c95e3)) (q (w 0x302e1ff811d09e5 0x3012606c0ef08c9 0x129c4284c058b0a 0x394529814090a3) (w 0x1bbc37586b70daa 0x30460e58672981f 0x304e10083ed0b95 0x304615a8c1104c5)))))) (q (q (q (q (q (w 0x39413f803f08b1 0x305e1e48354982b 0x269260cc4bf1645 0x34c4f84c1b819a) (w 0x135c60649f18c66 0x27ce06689f2981b 0x115a60ec595142d 0x252a60fc69d0966)) (q (w 0x1864411494b8302 0x213642684569047 0x21a2610cb250209 0x9c2611c62d0952) (w 0x38c13f4c258c22 0x12ac2d68680984f 0x164c15386869853 0x13d42ee82fb091a))) (q (q (w 0x30ae11284030242 0x30b62d884b30d31 0x11b2617c3bd0671 0x30ce34e8c318c12) (w 0x2d1261ac1270619 0x10ac4e04c37892e 0x18c415e826c9383 0x30ee1ba84ee9873)) (q (w 0x30f62a783e506d9 0x3ac61fc06501f9 0x310e03781069883 0x2bea61ecc3d12b5) (w 0xd8c2a94c45891a 0x35c0804c4782fe 0x312e12882849893 0x2202626c33f1809)))) (q (q (q (w 0x1c2c37f4881854e 0x247a37fc2b90646 0x48c1864c4f817a 0x314e03c80fe98a3) (w 0x18ac2548b9f1389 0x2e7e1ee8502938b 0x17ca62ac11f1831 0xe9424f4c578c92)) (q (w 0xf242f488b898b3 0x18f44a544c18982 0x316e1f784f29297 0x213262ec6391641) (w 0x35c307845b12be 0x317e31e8283050a 0x75c2d64c61897a 0x26ee2ae89ba98c7))) (q (q (w 0x2efa523c2a7148d 0x12ac4cb4bbf81d2 0x31962598b22932f 0x2fe25d3c3c5174d) (w 0x18cc4344bf98776 0x319e2ae894090d3 0x2eca634c62f16a9 0x18fc5074bb3876a)) (q (w 0x21963168864941f 0x28ba136c63104d9 0x156c4484a2f8ace 0x1d2e312874a8ab7) (w 0x2a12448c65113b5 0x18cc56149db8aba 0x21c63508870950b 0x28224ecc00913b1))))) (q (q (q (q (w 0x189c5134a098d3e 0x1aee31186ba944f 0x23d22d0c61f0b41 0x18b45154ac38bc6) (w 0x2cce0168b329457 0x2e5a5b2c63316c9 0x1a940944b978c66 0xf662b783d88253)) (q (w 0x144a39ec6250e79 0x18fc34e45138cca 0xf4e26583d28ccb 0x2a8a5a9c63916a5) (w 0x18042aa4aa38c6a 0x93c5f445518aa2 0x28d62b08a348aab 0x2762542c42b1509))) (q (q (w 0x186c4ee49d980d2 0x168624d85a093bb 0x2b621e9c3f307a5 0x1ff25f4c38b005a) (w 0x212a635c56b0aee 0x12541cb4c6d826a 0x189428f4c6f891e 0x1132638c507026a)) (q (w 0x1a1430481dd171e 0x25e64bc8b2e971f 0x992597c55d18e1 0x2a044554c738c36) (w 0x98c0f58291014e 0x8f413f819304ce 0x7141314c7582ce 0x59c11e8c750326)))) (q (q (q (w 0x7b60f6819298eb 0x8f463a801304cd 0x1c842f94c75832a 0x37413c86b918ef) (w 0x115422b8349068e 0x31e609e826684f3 0x9fa63dc69f114d 0xef43424c7d82ce)) (q (w 0x10fc5948c6e98ff 0xcea640c62711b2 0x23f45c2802f0a4a 0x3a292c0d10c66) (w 0xd1c2a04c8380ca 0x1fdc51a8792990b 0x141c6424a358f6e 0xdec20d8a10990f))) (q (q (w 0x18e43094c8988aa 0x178439d4c8b8ca2 0x1940bd81ac8bc3 0x3236074800e8e77) (w 0x36006800901a9 0x146a647c48d09e9 0x17b42f183150b2e 0x2b4e0698ad28bc7)) (q (w 0x324631b842d08d9 0x324e1cb84930875 0x9fa64ac6b9166e 0x10ea122c0dd048a) (w 0x170246fc49b11be 0x1b1c0614c9783e6 0x70c0a14c998d5a 0x3a406381009937))))))) (q (q (q (q (q (q (w 0x18cc59c8bdc993b 0x49c0834b3981a2 0x23cc0bc8bc6993f 0x40c17e89b1034e) (w 0x24319810716c2 0xb14125860500de 0x20ac068814b04d6 0x1e02415c9f10c22)) (q (w 0x7fc0d34bc79216 0x2e9e5d380309943 0x328e26284bf0fe5 0x13c2652c59516ad) (w 0x5dc0d34ca79946 0x22de45b88e29953 0x3c655c5551509 0x32b60688b311236))) (q (q (w 0x1fe430a856f12c1 0x1fd409682c50622 0x15545ee826f0896 0x344319824f0856) (w 0x1fdc65287f4995f 0x18542e2812d029a 0xbf43fc8203034e 0x1482652c2c511e6)) (q (w 0x1fdc3fc85070b2a 0x217418882a110e2 0x4b430b844b0a4a 0x1fd4308824d0e72) (w 0x32945b7826f04d6 0x1340238cad0c66 0x344032810301da 0x11e4158caf001e)))) (q (q (q (w 0x1edc02382ed0ff5 0x344032810301d6 0x11e4158caf001e 0x14864158b95001d) (w 0x149617e81a1020d 0x6bc29080791509 0x14860688525029a 0x6fa292c37115b5)) (q (w 0x3c032885d1952 0x9c416182bd049e 0x20ac068863304d6 0x6fc0bc8524972b) (w 0x2a140748aab073a 0xb1415e800f0856 0x5140a6882b0c66 0x1340838123033a))) (q (q (w 0x3445ca819b0206 0x2d8c4c989d6833b 0x40c026819d04de 0x2e5406886330336) (w 0x67657d87f08337 0x67460e8afb0fd9 0x11c39c8559033b 0x534418848d025a)) (q (w 0x40c0768b310232 0x93c308800f00ca 0x3445ca882b04de 0x29c465345258c66) (w 0x40c2d680ed0a4a 0x123459880650232 0x93c5c28831001e 0x344319826f0c22))))) (q (q (q (q (w 0x5140a680471056 0x1a5c6514525972a 0x1ce630486030966 0x106c39c84570ef5) (w 0x3b40ce848d1062 0x534162812d008e 0x41c18081190ab2 0x14840d2810301ae)) (q (w 0x3445ca819b0a4a 0x1234074819c8e73 0x46439c8a01001e 0x15640d281070206) (w 0x66c29282c50a42 0x11c5ca812d029a 0x1d52023c0d11056 0x24c42ab419b823a))) (q (q (w 0x2e7c27f419d8c6a 0x3740728c98834b 0x7a40f985da8a43 0x1ce62f48b4e8a4b) (w 0x1d02415c4d3073d 0x2d3e2ea85db038e 0x2e56020804508c9 0x14741d5859910c5)) (q (w 0xd7c49b4b9f8a3e 0x131c34749378c76 0x1c641aa4ca58c92 0x186452b84fc994f) (w 0x131c265886294af 0x32b62d4867e9953 0x32be27983a509e1 0x6ba658c3f110c5)))) (q (q (q (w 0x5c2659c06502f6 0x1eea65ac6b70dc6 0x1cba65bc7b90aba 0x316662c8cb98dee) (w 0x151265dc47d09c1 0x38422b4cbd8696 0x33061fe87d2997f 0x142c0be85850a9d)) (q (w 0x331635686bc9987 0x331e0a086b70db1 0x332637586e102dd 0x412665c3fd0bb5) (w 0x17bc2a14ccd80ca 0x119a667c16704fe 0x3346217863f01e2 0x99a63fc3bb18fd))) (q (q (w 0x8c0d44cd3826a 0x182c4464cd5835e 0x335e0938502911b 0x253e3088603129d) (w 0x331a5f1c0ef17c5 0x336613182650032 0x1ac516807f0131 0x1a3c1e585d499b7)) (q (w 0xd0422a4cdd8b72 0x2ca43904cdf8996 0xb2a670c3470692 0x3262671c1b9037a) (w 0x12d438f4ce5814e 0x5d44614ce78976 0x20a461c28310d6 0xc4c4544ce983c6)))))) (q (q (q (q (q (w 0x2f6e31e8bda99d7 0x33b619680cf088d 0x33be303860f0549 0x312614580bd1891) (w 0x10f2678c63d1985 0x1141b64cf3892e 0x33de09a819899eb 0x23f267cc5850a55)) (q (w 0x1c541aa4cfb8c22 0x59c4854cfd8e3e 0x3406077828899ff 0x41a681c167032d) (w 0x13d2682c105015a 0x2afc2a34d07823a 0x34262ce8862957f 0x2d361428b4d050d))) (q (q (w 0x1c4685c0cf193d 0x2c9e2ca8b269a1b 0x329a687c0cf020d 0xcfc3574ca78d72) (w 0x300c29446af851a 0x8f46134c038a56 0x344606e8456984f 0x65a689c6351641)) (q (w 0x48c0824d1580ba 0x2536026894c9a2f 0x346607480c90205 0x116a68dc0ef0209) (w 0x2bc0074d1d81c6 0x92c59c40af805a 0x18ac2138b609673 0x220c2334d1f8952)))) (q (q (q (w 0x348e08f8b229a43 0x1ae24bbc9770899 0x349e1cb8d2581b6 0x1472694c24b0509) (w 0xa0a695c1c9039a 0xabc3784d2d81de 0x17f41424d2f8552 0x8fc1208a289a63)) (q (w 0x34d618b8c709a67 0x18269bc1330331 0x3944b94cc5998a 0x1b54375497386a2) (w 0x34ee51481929a73 0x2e4269ec11b05f5 0x1bc43a44b9180a2 0x3506028836e9a7f))) (q (q (w 0x2d5a6a1c5b710c5 0x18842ca8b57826a 0x351e321866a9a8b 0x13ba6a4c5fd10d5) (w 0x218a6a5c3fd097a 0x4126a6c5990b2e 0xc444b34d4f80c6 0x3546015815692cf)) (q (w 0x16fa6a9c49109dd 0x2bcc28d45bf897a 0x8fc1314af38a3e 0xc5c2498ab89aab) (w 0x355e29f81949573 0x356609882130331 0x356e09b831f0a3d 0x5a60b483511375))))) (q (q (q (q (w 0xfdc18a8a9509e9 0xf2439c8454862b 0x357e20984fc9abb 0x358637581650d65) (w 0x19a26b1c16717e1 0x19aa6b2c64508e2 0x1baa6b3c647055a 0xc5c1ec4d698b76)) (q (w 0x71c2ea4d6b8a0e 0xc444374d6d8bb6 0x35be1d785d490df 0x1b7a6b8c20f10c5) (w 0xe942ee4d738dce 0x35de1d285d49aeb 0x5c26bcc59b0cd2 0x35e44314d739ae6))) (q (q (w 0xb7c16a86ee9af7 0x35fe20e88de9afb 0x942234d818c2a 0x361618b874c9b07) (w 0x16cc49785e70a85 0x2cae0718b2a9b0f 0x25ca6c4c0e317e1 0x8ec5564d8b82da)) (q (w 0x40a556c2630326 0xfbc1c44d8d819e 0x36460e685dc9b1f 0x31d609a850718e9) (w 0x1aca41fc317107d 0xf442ed4d938182 0xe401f81969b2b 0xf2c2ed4d9786aa)))) (q (q (q (w 0xf46724d9987aa 0x107414584551b37 0x17cc2dd8a429b3b 0x1b940558649194a) (w 0x1c4c38c80070dea 0x3652521c03d1b2e 0x1ae438c8d97182e 0x10741458455007a)) (q (w 0x367e14580dd1b2b 0x35f26d0c69f13c9 0x1ba26d1c3230e1a 0x2a5421d4297852e) (w 0xc8c64946e9863a 0x4c42de4a958e1e 0x21222dec9410326 0x1cbc24e4c9387a2))) (q (q (w 0xe5424e46f78dee 0x369e60b84549b4b 0x2ac630c84931561 0x13c41e4848f0e3d) (w 0x10742798455195e 0xe5c55c83549b53 0xc7421d4ab98e32 0x59c12288a89b57)) (q (w 0x36be16287749b5b 0x36c63c289bd0ee5 0x6540cc81e902e5 0x36d61e786ec9b67) (w 0x28aa6dbc03f0329 0x1a3a515c2c50d4a 0x19aa6dcc6870c82 0x6cc0b94dbb8c8e))))))))) (q (q (q (q (q (q (q (q (w 0x36cc64d8143032e 0x36fe3728db29b7b 0x370629f83d1072e 0x17ca6e1c2d31565) (w 0x1b646de4dc58c9e 0x371e00386b70dbe 0x37263de88350f7d 0x372e0ca8c9b032d)) (q (w 0x17741058a7d14c1 0x5c1bb8b3694c3 0x373e4978ca69b9b 0x7140dbc1b70571) (w 0x374e29f8db29ba3 0x375642483d110c5 0x132c3218d7f072d 0x15046d94dd7898e))) (q (q (w 0x218c37383d50dbe 0x1b9e0ca819903d2 0xe5c5a786e51ba5 0x1adc6be4dd3832a) (w 0x21240fa8dd49bb3 0x376e0d982b89bab 0x64a6eec2e10ee9 0x2acc0b98ddf8262)) (q (w 0x378616a86e31afa 0x1c540558a7b06a9 0xf441cb871f0d72 0x29ee01e88490c86) (w 0x17cc05586b7052d 0x7bc0b942978a0e 0x18410f8de38326 0x1b9436185151b66)))) (q (q (q (w 0xd5405587190be6 0x87e01e8297194e 0x141c566429788aa 0x1dd414b80dd194e) (w 0xe5423a8455007a 0xc7c145841d0c32 0xea46934297862e 0x10fc18f803d087a)) (q (w 0x1f3a1cac619083a 0x35c5de87af137a 0xf441e48b2d0516 0x10f421f8297072a) (w 0x11541458ddd0c32 0x31c0074395883a 0x2cb43db4de5830a 0xf241e88bbc9bcf))) (q (q (w 0xe543cf8d271bd3 0xa2c22a803d0752 0x10f421f8297063e 0x2c0a14bc41d0c32) (w 0x49c515869b160a 0x272c2d98a34872b 0x284c6f2469b8a6a 0x92c53b863d0512)) (q (w 0x85c17286ee9427 0x3746cf86b703d6 0x1a6c3fb8a130f6e 0x18b416288350ff6) (w 0xf406b83950ff2 0x143c145841d08aa 0x290a1cac317063e 0x176c1e885b31b3e))))) (q (q (q (q (w 0x107422a828b0c32 0x1eb234dc317063e 0x1d64111869b1056 0x140c0d283ef0826) (w 0x21f43528ba112ae 0xe543d288db0f56 0x36c21cac2f30a1e 0x29ec34dc771165a)) (q (w 0x35c14b83950926 0xea424684550516 0x10fc18b831f087a 0x36f214bc619083a) (w 0x1bb438f86d10dc2 0x64c29f8172872b 0x28d611081989427 0x36f2521c0db166d))) (q (q (w 0x22d41bb834704f2 0xe5c37286db0c86 0x17cc13d8dca84f3 0x1b443728dbc84f7) (w 0x290a53bc5090e42 0xe5253dc03d0752 0x2ac53b85f308ea 0x11d413d43959b8e)) (q (w 0x1c8213dc7210db2 0x29de0ca853d1b7e 0x36ea581cdb10f3d 0x7451a4d9f8556) (w 0xd1c1ca4a35802e 0x28d453d834106ee 0x35c20e86191606 0x65253dc03d0752)))) (q (q (q (w 0xd1c0b38b37003a 0xd044544dbf9b9a 0x2cb453d4dc78632 0x186421e843f1bba) (w 0xa5c145841d08aa 0x1b6c29e8dca94f7 0x2ac23a870f0be6 0xea459b88b50646)) (q (w 0x88c2024de5807a 0x1c9c0cc8dd31bd7 0x65429f8ca50dda 0xea430c8de5003a) (w 0xd341a3828b007a 0x32926e9c41d08aa 0x2ac23a85f30a76 0x374c00b8dcd116a))) (q (q (w 0xea430c8347069a 0xa2c20e8455007a 0x1b7436d8dbc9ba7 0x1b7619187070e1e) (w 0xf4410b85a50ba9 0x1cdc38b8355182e 0x6646d986df0dc6 0xe5236ec6dd003a)) (q (w 0x186436e83190682 0x1b7601e83a9083a 0x1b7439bc0db1b99 0x115401e83a91ba6) (w 0x65236ec28b083a 0x2cdc00e8dd384fa 0x379601e80dd1b9a 0x1adc13d4ded8752)))))) (q (q (q (q (q (w 0x107418c8dc70d72 0xf406e8dbf1b9a 0x1b746f6827b8752 0xa2c20e84550c32) (w 0x201c2ff88648dbb 0x92c4de82890ff6 0xa0c3ce4dc99b92 0x1ab26e4cdc91bdb)) (q (w 0x7464d86d101b6 0x1cdc01e8197032a 0x123406b8dc902ba 0xc3a39bc03d0752) (w 0x1cda64dc2c50d4a 0x107422a86dd165a 0x355c1aa46dd8516 0x9e438a8319003a))) (q (q (w 0x186442483d10e3e 0xa2c20e8455007a 0x1cde6d8877084f3 0xea406b82790d35) (w 0x9e636e84930516 0x3741e888490e6d 0x5c1bb8dcd116a 0x29ec36e849304f2)) (q (w 0x10f421f83a901ae 0x107422a803d0c32 0x13ca13cc2970516 0x81c43183c905f2) (w 0x58c431420785aa 0x2fb43754297869a 0x81c0cb829705be 0xbe63ba82d51ab2)))) (q (q (q (w 0x9f437781310329 0x37435b82eb05ca 0x107422a803d05f2 0x81a17cc48f0516) (w 0x2f4c03042078426 0x31bc14b86c31a56 0x1864283834d0b7a 0x1b046f045bd891e)) (q (w 0x13cc09082df00c2 0x81c2de8cfd0792 0x115401e877505aa 0xbe4247828b083a) (w 0x9f46ef86ea8243 0x13cc04882eb05ca 0x1ae43598c6f0792 0xbe409080dd198a))) (q (q (w 0xa2c20e8455007a 0x24618b831f0752 0x193a090c3c91691 0x48438d821f0536) (w 0xa542f942078eea 0x18645968206843f 0xa2c20e84550752 0xc5c18f8497091e)) (q (w 0x9ec1ca40918122 0x202418c834106ee 0x81e01e83a9083a 0x1a1c1e483d114b1) (w 0x3746df865119fa 0x2c0c6d787cf0c62 0x35c3cf87c90f9a 0x28d445a427b807a))))) (q (q (q (q (w 0x48417cc48f0752 0x2441038ddd04f6 0x11541d4848d0c32 0x125c247828b083a) (w 0xf46928c6e8123 0x1dcc4d587808243 0x115406b81211016 0x8146ef4121883a)) (q (w 0xbac13e83050dd6 0xf24279811905ca 0x37435c86b318de 0x115401e8a890242) (w 0xa2c3b88497083a 0x9ee41a87848243 0x4843b883958f06 0x24424b848d063e))) (q (q (w 0x115401e8a428123 0x16f614187728243 0x5c00e819502ba 0x11546f280d70242) (w 0xa2c30c8091040e 0x9e41d4841d08aa 0x107430c843d087e 0x4864d98d868123)) (q (w 0x154a103c3950ee9 0x4c5504279830a 0x4c00c8198872b 0x367434dc2210c9f) (w 0x1b7604887750d83 0x26ae545827d0ee5 0x126c2498dc11091 0x640ca803d0f06)))) (q (q (q (w 0x9640488d9d0026 0x2cb4145841d08aa 0x4c00c81951356 0xa2c04880bd1b3a) (w 0x175236ec2590dba 0x1fe24d5c3c907a2 0xc4c1cb4a439702 0x29ee0938b0694b3)) (q (w 0x1baa550ca8b0f6e 0x6c6cd42098412 0x1864145843b08aa 0x964581c091083a) (w 0xabc13046dd8dba 0xbd40cc4b07825e 0x5c00e826117a7 0x186421f8b071bb2))) (q (q (w 0x4bc0e2826097db 0x355e0f586ea9a4b 0x34ac6e64d599a4a 0x99c13081990bde) (w 0x356417786eb025e 0x10f421f83a905ce 0x115401e86b30c32 0x65a6acc28b083a)) (q (w 0xc8c1bb834702e6 0x35f4375870d0dc2 0x366e16a82f505be 0x36c614580db1ab1) (w 0x212c09782e5102d 0xa2c22a803d01ba 0x24bc6d94dc1883a 0x7140f486eb0dc2))))))) (q (q (q (q (q (q (w 0x6640ca85eb047e 0x5c425826704c2 0x186421f8db10266 0xa2c20e8455007a) (w 0x376617786ea9b93 0x148c3a681cd0571 0x6cc10b8a129bbf 0x12741d78d769427)) (q (w 0x284e6ec8a13194a 0xc4c6e38ce118ad 0x315e05f841d062e 0x31222e9c5d30331) (w 0xbcc36e809110fa 0x4cc6e046dd9bba 0x49c07e4c499096 0x14fc65283969aef))) (q (q (w 0x1546d98195069a 0x1d326e0c31d1aee 0x370421d874b148e 0x1a9420e8619026a) (w 0xeac52d8ca6948f 0x315c19183910746 0x1c3c05f80c10c32 0xb9c6ec4a5b9652)) (q (w 0x2fc06086b3025e 0xa2c20e8455007a 0xddc1a38db29b83 0xc8c1c88dce9bb3) (w 0x1c3c52d85eb1bb2 0x30400386df148e 0xf405e8b29017e 0xa2c06b841d08aa)))) (q (q (q (w 0x10ec1738a12948f 0x197430c8dc1148e 0x1b7c59487310d66 0x115401e80c1000e) (w 0x372405f828b083a 0x205e09788169427 0x1b746ee8b2d1425 0x99c1208d589427)) (q (w 0x107421f8135063e 0x284c3be4a478c32 0xf46cd87cc9427 0x10fc1d4828b08aa) (w 0x1864132841d087a 0x124c1568dd494b7 0x3564120826514b6 0x11540998135025e))) (q (q (w 0x186421e843f0752 0xad46ea4a5b883a 0x8fc5f687cd0926 0x296c13382610482) (w 0xea41458455007a 0x107430c843d087e 0x14fc42482b894b7 0x1ac437086f91b66)) (q (w 0x8fc0f48d250dd6 0x99c13081950332 0x115401e8133002e 0x107430c843f0516) (w 0x296c1798db11b37 0x1c7c249847a94b7 0x212446f811507a2 0xb843e688df8c86))))) (q (q (q (q (w 0x30405f86b30c32 0x237c5214db1807a 0x30405f86b31b62 0x35c30c8a5b017a) (w 0xa2c20e8455007a 0x14ce15a853291bf 0x284c36e8b2d11bd 0xa5c3708db28dbb)) (q (w 0x13ca46fc1950dd6 0x237a509c3c9021e 0x7ac24a82e7042e 0x64327843b147e) (w 0xf46ce80130036 0xa2c20e861908aa 0x4c00c8dd29487 0xa2c0488a431b3a))) (q (q (w 0x202445a4a438dba 0x35f415c4a5b9016 0x123c637871b0e02 0x36c61488497092a) (w 0x36c41a08da30dfd 0x356412082650522 0x10fc22a8133025e 0x10f424b8a47092a)) (q (w 0x356237fc619083a 0x99c1208bed1b36 0x186422a803d0dfe 0x31ba37fc28b083a) (w 0x43c2784a139426 0xf437f8b291426 0x1bfe145841d08aa 0x9f415c81c50325)))) (q (q (q (w 0x205c131853305b6 0x30435986fd05ca 0x1bfc11e80dd1892 0x186422a803d1486) (w 0x14ce36e828b083a 0x82c0cb81f30bb1 0x1b7616e86ea8bb3 0x1c9423a85f3047e)) (q (w 0x1adc59b83471b8e 0x107409981350d66 0x1b7237fc03d0752 0x291e01e8a438d66) (w 0x8fc523801717a5 0x2c1c37f826704c2 0x8fc2ec86ea8dff 0x11d424985f30b4a))) (q (q (w 0xd1c6e383750e4a 0x1adc6e68b370e86 0x4d409786b90d66 0x17661d4841d0266) (w 0x1cf469586670571 0x1bf436f8dd9166e 0x10fc1d486b3000e 0x107422a803d087a)) (q (w 0x8fc2f782610516 0xae25e9c61904ce 0x1ac446f86f90926 0x6540cc8d2503d2) (w 0x98411f8bd3002e 0xea437f85d904ce 0xf430c843d087e 0x1766145841d08aa)))))) (q (q (q (q (q (w 0x1bb438583410645 0xea424e872d0e5e 0xd1c38d87248e17 0xd34284472f8682) (w 0x1cbc19188b50e0e 0xea438586630be6 0x1cbc38d8dc497a7 0x36c2ec4bed8682)) (q (w 0x1cd22ecc0910516 0x98c2f982a908ea 0x1f3c5c087fa9893 0x85c10586ea9703) (w 0x366e1d785a49ab3 0x368e24d84930e3d 0x290a104c2150411 0x8fc12d8ab3039e))) (q (q (w 0x35dc3d741cf8d6e 0x186455642158f6e 0x290e31c828b01ae 0x8240f48cc50329) (w 0x3552556c6b30dd6 0x33146d94d55855a 0x1b7616986dc9aef 0x26a612589a904dd)) (q (w 0x5ca6d8c12f0db9 0x8fc559819305ba 0x10746d88c491b83 0x312667083471652) (w 0xbea6d2c3911b49 0x14f408d85f304b6 0x37160cc8193198a 0x11d46e282130db9)))) (q (q (q (w 0x2acc69d42138d66 0x73c13182af0552 0x84c24e83b1075e 0x84e6d28ca70d6e) (w 0x186420e8c491b62 0x2ca439886b70d66 0xf406080070dbe 0x37a41cb4c49814e)) (q (w 0x31241588ab10936 0x2302624c03d1652 0x84c37583790a4a 0x36cc15882af0552) (w 0x312409a8c710e9a 0x1acc30c841d0872 0x1c36f8b290e62 0x84e053803d0182))) (q (q (w 0x1b7c3598db11bb1 0x36c2624c0c1000e 0x291a69dc0a70d66 0x98c523c2af0552) (w 0xeac1d68d3b039e 0x29c0608c49166e 0x2acc6e241cf807a 0x98c2f5823f1b82)) (q (w 0x73c09a88d9148e 0x186420e82130876 0x30400386df0d6e 0x1cd20e7c0a7007a) (w 0x291e23a82138536 0x7bc624c1eb0325 0x9746d8c2f11a77 0x368c52385f3047e))))) (q (q (q (q (w 0x107422a834119c2 0x30435987031652 0x175c6f585d49b83 0x169423a85f30a76) (w 0xf46d28ca7093a 0x21c08780949b8b 0x7ac043c197198a 0xf43598a290dd6)) (q (w 0xa6e14d85f29b93 0x372414d853b0ba9 0xec41d783a50537 0x1cac097825d1b8a) (w 0x1cc46d28ca70e86 0x64a1d8c0a7007a 0xbc229dca29155a 0x1c0c11f853b0366))) (q (q (w 0x822178cca70d66 0x14f466281930522 0xbc413185f314ee 0x329c359849d08ea) (w 0x8fc6d842f19b4a 0x64a381c6b30e06 0x1cd40e285f30a7a 0x98c148872b8572)) (q (w 0xec417883930e06 0x1bf43988da5194e 0xbc601e80a70d66 0x1bac0f581ef010d) (w 0x97403e85f30c8e 0x29c35986c5025e 0x1acc1048d9480fb 0x1c36f8db3198a)))) (q (q (q (w 0xa2c20e8455007a 0xd34392807d1aaa 0xbc424d8da30792 0x1adc3598b291b82) (w 0x73c01e80a70182 0xa2c20e861908aa 0x7ac0f7819680fb 0x9742f9864d0dd6)) (q (w 0xc4c6ec8dc7025e 0x1acc20e837719c2 0xf406080070dbe 0x97414d4087814e) (w 0x29c01e8ca7025e 0x14ec15a872a8537 0x98c14886b30dfa 0xeb4653829b0e06))) (q (q (w 0xe441c983a30756 0x1f421d8087166e 0x29c01e80c11652 0x107430c8455039e) (w 0xa446ef407d8516 0xc5c46c8d851b46 0x4d437e841d0682 0x329c3338da4810f)) (q (w 0x10e43a58c710e9a 0xa6e59487310182 0x64c5218ddb02e5 0x15466282150412) (w 0x2e0409a86fd1b66 0x73c04380bd01ae 0x30435980070dbe 0x115401e853300fa)))))))) (q (q (q (q (q (q (q (w 0x10742ec828b014e 0x15410a42f18c32 0x7340e381991486 0x2e0409a89db0a76) (w 0x73c04380bd01ae 0x14cc03e80c10d66 0xa2c0538455007a 0xe4e30c841d0bb2)) (q (w 0x290c12d86610be5 0x285c10a82090a22 0x36cc1788055198a 0x35c5c081350726) (w 0x21c14d843b017a 0x1acc00386df039e 0xf4299807d0182 0x176414580a708aa))) (q (q (w 0x98a043c619083a 0x4d4043823f0522 0x18642ec853300fa 0xe5c372817280fb) (w 0x1cda043c341068e 0x1f414580d70a66 0x73e0c7838080fb 0x10f421f83a9166d)) (q (w 0x11d414a8734842b 0x304099884a8537 0xe4e0f5819685e3 0xe5c3268c0f02be) (w 0x291c21d83770626 0xd0411e841d025e 0x7141bb81988763 0xa5414d82b90876)))) (q (q (q (w 0x8f420e83b104c6 0x191452c843a8763 0x33842f983b11b46 0xd0437e841d047a) (w 0x11d61d586728763 0x1fec3d288350ff1 0x1f6596807c8bb3 0x992326cc3b0875)) (q (w 0x371c1208bed043e 0x10fc10fc41d0e5e 0x123c24a8c6f1652 0x1934330c341083a) (w 0xa2c22a803d0c32 0x125c32646c5883a 0x107422a86190d8a 0x99417b84f28c9b))) (q (q (w 0x1bfc17c82410792 0xa2c20e84550c32 0x34da17cc64d0872 0x1c92362cb371b9a) (w 0xae414a85f314b6 0x1c3c386812f0e02 0x904191826504ce 0x7a446f40038006)) (q (w 0x34941338195047e 0x3734362813305e2 0x10e417c8003166e 0x107422a803d0c32) (w 0x1254247864d0516 0xa5612e8de28007 0xa54109c2130be5 0x38c05380070dbe))))) (q (q (q (q (w 0x29c35b880b0e4a 0x35da14ac455007a 0x1acc11f825d0412 0x1752104c0070dbe) (w 0x17cc39a81b51b36 0x1adc39287430412 0x8f410941b5814e 0xf4414a8725036a)) (q (w 0x1adc637880b0792 0x10fc05380c11652 0xf430c848f0006 0x1934145841d08aa) (w 0x2cdc1d184ee8007 0x10f421d80a70182 0x115401e86190006 0x1f4326828b083a))) (q (q (w 0xe8c54a40038a66 0x13bc0608b290792 0xc24b843d0876 0xa2c22a803d0c9a) (w 0x1f4299841d0c32 0xc36080908007 0x1e0c13d8dec836b 0x6540ae80e30eea)) (q (w 0x367406b80130032 0x6d400180910516 0x14cc03e8497091a 0x2440018b028123) (w 0x22fc60b85248007 0x14ec3778aad0e32 0x90411f86b90d6e 0x98418f8317039a)))) (q (q (q (w 0x4d421f873d04ce 0x38c6d940918c32 0xd042ed8223198a 0x31bc63883c907a2) (w 0x1c36f8b290872 0xf404880c1017e 0x4d420e84550516 0x33142e989da836b)) (q (w 0x23642778403182e 0x2fc0608135036a 0xc0488b290e32 0x107422a803d00fa) (w 0x38c39b40038516 0xa2c06b80030a66 0x1e7c54787cc8007 0x2461a4821e80fb))) (q (q (w 0x371a0dac37f0645 0x2ca2104c3130692 0x8241cb845901c2 0x84e05f841d0626) (w 0xe7a10fc4cd0992 0xe46db427b8ca6 0x2ca414ac0e108b2 0x107426684c9072e)) (q (w 0x1bda292c31d05f3 0xea43a085dd09ce 0x10f421f8477160e 0x14ce1108d990c32) (w 0xe8c2e9c3ab0bb9 0x366410f88b50c9b 0x35d2360c4c90182 0x10ec362c6f7075e)))))) (q (q (q (q (q (w 0x366420e84c90d82 0x366423886c48dfb 0x28c42e983968d8b 0x17741d587408ba7) (w 0x4bc12f82fb09d6 0x36642e98b29052a 0x12d420e85330442 0xbec12f82948ba7)) (q (w 0x10ec63784e91652 0x8846cc86190ba6 0x14cc37e841d0a66 0xc20e86190442) (w 0x14ce31c8a5489d3 0x1bda2e9c0e108b1 0x1fea37ec3a9099a 0x11dc37e46ff8d4a))) (q (q (w 0x279237ec43d087e 0x1e143b987038c72 0x1a7c3e3472b8966 0x1bfc3e747378d42) (w 0x1e0c39586ff8e6e 0x133c2748003097e 0x90435c44e98006 0x99c18f8bff0e57)) (q (w 0x4d421e843f0e7a 0x1494521c41d099a 0x107409a82950c32 0x11c4673849c8a4b) (w 0x1cc4292843b1522 0x30405f8b290d66 0x13a409a82951486 0x13a6001841d0c32)))) (q (q (q (w 0x1cb422c80dd0d59 0x14961d4849d0e16 0x1acc04880dd08b1 0x12ec25e8ce7116a) (w 0x10fc23b83a90a4a 0x305430c82f1087a 0x329a048c41d047a 0x116413f852582ce)) (q (w 0x107407184cd043e 0x1492385c0bf047a 0x38c22c827f0762 0x1acc594823d083a) (w 0x1a3463b43b1817e 0xec2292c27f02ce 0x1c2c21d8da5099e 0x2ca4398861905b2))) (q (q (w 0x305417880030122 0x12fc274841d047a 0x11c424e40918006 0x1c2c21d43b19522) (w 0x4d420e83b1093b 0x36aa1d8cb290e62 0xec425d8ce718de 0x212c05f8b290d66)) (q (w 0xbc460a8091026a 0x107430c84e9047a 0x13341cb40918006 0x13a612086b90763) (w 0xc8c2a3818f06fd 0x349a346c70f0e42 0x9945e98459099a 0x10f424d849709d2))))) (q (q (q (q (w 0x186420e843f08ee 0x1640b0839289d3 0x35621c9c8b510c6 0xdfc0cb83230e12) (w 0xf2c22c80350076 0x4bc11f8393079e 0x1c34392470b852a 0xec1bf85470646)) (q (w 0x11641e583d5006a 0x198c5e983930be6 0x4bc3858265055a 0x126c24b84e9052a) (w 0x107421f8477087a 0x237c37343938c32 0x17bc11f82b503d2 0x99c13081950332))) (q (q (w 0xe4c0008133002e 0x10f421f84770936 0xbe20f4c41d0c32 0x17ac21c86710756) (w 0xbe212dc25d04b6 0x96c21d83938936 0x7a420e861904ba 0x97631c869684b7)) (q (w 0x252274c25f0ce5 0x18422c81f10222 0x2ab46d983550326 0xab415a86ef0a76) (w 0x1af435b84e904c6 0xeb400386df0d5a 0xc8c1c883a30756 0x2ca43878719043e)))) (q (q (q (w 0x107412d80bf0182 0x2560f484390c32 0x446060821f1169 0x14242f986471ab1) (w 0x151c19187070e12 0xd401d837f032e 0xf3c1e583d508b2 0x11d420e80c10222)) (q (w 0x25414a825f1562 0x186420e825b0872 0x256001809103d2 0xbea0f8cb290761) (w 0x218a1c8c2210226 0x1c742f9864703d6 0xe401f8351032e 0x10746d180e108b2))) (q (q (w 0x133424d84710c32 0x126c1c9812f03e2 0x96c04a843b08e2 0x244001861903d2) (w 0xbe45214095883a 0x25409a85a1052a 0x244001841d0c32 0xf5435c868c812b)) (q (w 0x116469380dd0796 0x126c3318bd30be6 0x212c23b8265092e 0x1864178843d087e) (w 0x7a620e823d182a 0x368a12dc1670a8d 0xe4e35982f9899a 0x8f460a81e9017e))))))) (q (q (q (q (q (q (w 0x7a424e82f1083a 0x186417880910006 0x25420e823d182a 0x57c0f588be83d3) (w 0xab415a86b70dde 0x4d44258263017e 0x8f41788c1503d2 0x107430c8091012a)) (q (w 0x25f41bb8dbc8123 0x1ae4055809588b2 0x12fc37b41e98646 0x10f421f83a908ee) (w 0xdde266841d0c32 0xd242e943ad8006 0x11d600088b50763 0x372c191870d0db1))) (q (q (w 0x116401a803b06fe 0xc8e00083cf0796 0x1646e5803b08b1 0x1c6c45a86d90692) (w 0x1b12191c0010646 0x22644de449d8442 0x1ef4403824b134a 0x22a2274c7ab0ffe)) (q (w 0x142626484cd0646 0x29c36c86e30129 0x14244f48323116a 0x25626484cd0036) (w 0x10ec29dc2210c9a 0x127630c841d093a 0x174e3d687030f39 0x2a843d789a90f9d)))) (q (q (q (w 0x127437f85d30c5a 0x133c05e84b309d2 0xeb61d680910006 0x1eb43cf86a10ba5) (w 0xc25f83ac893b 0x107430c86fc875b 0x18d42e28c7a89d3 0x20d441987cb1162)) (q (w 0x5c0ca45d38c5a 0x65612286b9003a 0x193600d8209194d 0x1dc4338c8350ee9) (w 0x49c4ea468d85b2 0x1bfc3fd87cf0d8b 0x2a41718bec8dcf 0x13342678509116a))) (q (q (w 0x6c07184590992 0x1c0e09383088dfb 0x1d743e582231a05 0xe24092858300aa) (w 0x1f042038501070e 0x128c36287c9073e 0x181452a46c58dfe 0x18b43e382c504de)) (q (w 0x12ac18986c48e17 0x1c2c19f868d0dfa 0x38c22c87710dce 0x133c16c8619083a) (w 0xc4425984e9017a 0x10ec246867089d3 0xb643b886e709d2 0x13a620e84cf0c32))))) (q (q (q (q (w 0x1f343518a890e05 0x1eac3fc896305b2 0x55a274c45109d2 0x8842ee46718b52) (w 0x24427483ac8d1b 0x1b9c3d646c58006 0x9141ca80c28dcf 0x1c2e0e48a408dfb)) (q (w 0x1b9415b81b314fa 0xd5438987190df6 0xa37dcce508b2 0x372a387c18b097e) (w 0x1cb622c803b006a 0x372c36c86cd0185 0x38422c8039007e 0x1bec3394731800a))) (q (q (w 0x1c4c39185f30c8e 0x116432683550152 0xc4c1d5873119ca 0x6c26684c9012a) (w 0xc30c841d0872 0x2560c58091075a 0x1bb436b83cf0e59 0x406186c70d96)) (q (w 0x82c2ee464d800a 0xde4365c5d50b82 0x11642f98cfd0cbe 0x32646728dbd0152) (w 0x36ca36bc71b0e8e 0x1c7436b80130032 0x13346d186d50dc2 0x11c424d864d099e)))) (q (q (q (w 0x10741d680950876 0x62c00180910c32 0x1b5e10b85da812b 0x1c0c18681fb11e5) (w 0x1bee34c86a3024e 0x57c17186d70ddd 0x1d1c1228375192e 0x6c4f48509116a)) (q (w 0x24426484cd099e 0x38c22c818b0006 0x29821bac41d012a 0x13a41ba83ab0746) (w 0x25421c80030e1e 0xdd630c818b0122 0x197c37782170bad 0x1b5e05485f305c6))) (q (q (w 0x193a391c64714d1 0x1b5c061472d842e 0x57c39186ef0e5a 0x1c743a386fd192e) (w 0x126c6d189e90d92 0x24426784cd09d2 0x2541ba843b0e1e 0x62c0018619083a)) (q (w 0x25f405380c2812b 0x6c1cb88b50d9e 0x18e44d08b4c86eb 0x49c3be44e98496) (w 0x1bee35186fa8daf 0x1cb63ba87850efa 0x974186860b12b1 0x21f43d686a30c72)))))) (q (q (q (q (q (w 0x1cb43d2879d0f3e 0xc2598091099e 0x1c3c04a85350316 0x25cc1ca8c988e63) (w 0x2443988167048a 0x208a04ac0950316 0x1cb43b84731892e 0x62c00184b30122)) (q (w 0x33f2396c0950e62 0x107419182091b7e 0x237e0c580910006 0x62c001872d06ed) (w 0x62c00184cf012a 0xdde0708ce4812b 0x1cb61d183ab0d19 0x10ec048853b0005))) (q (q (w 0x186420e818b012a 0x306c4f0800e8a77 0x1dcc3bf87850496 0x64c29e872492b3) (w 0x198c55981430be6 0x1b541c882ab0566 0x11641e78da30e36 0x107464c8ce50152)) (q (w 0x11c404a80910c32 0x1a6c24d818b0006 0x14ec238849b0c9a 0x62c0488003083a) (w 0xb6404a4143812a 0x2f4c22c41438286 0x1b8c06d870903d2 0x142438f83970db2)))) (q (q (q (w 0xe4419184cd13d2 0xc23b843f0122 0x50c21e849b0e62 0x62c04a841d0c32) (w 0x50c51a843e83d3 0x7a420e80950c32 0x7a616b86ee8287 0x50e04a82d90285)) (q (w 0x22d446f80a917d9 0x14841688459097a 0x186421e843b0036 0xc25a84bb083a) (w 0x50c1d680910d8a 0x10ec39680950316 0x25604a8619083a 0x1d1c0b38c97169d))) (q (q (w 0xc8c0ca43918e36 0x1b3c1c886fd087e 0x254273849518de 0x1b1425d84bd096a) (w 0x186420e8143075a 0x2560c580910006 0x50e0cb803508b1 0x165450b89470ce5)) (q (w 0xc8e69582b6832b 0xe4614b81ed10c5 0x33f20f6c29703d9 0x339422c83cf0722) (w 0x191c28c85a3052a 0xc558866d0ce6 0x23642d0818b0122 0x186420e843b063e))))) (q (q (q (q (w 0x191c1914391812a 0x2a467e85070be6 0x1c0422c80c3000a 0x1c7c1cb83770d92) (w 0x17cc0548c9886ef 0x359428c8511052a 0x13341bb43ad88f2 0xc0488391075a)) (q (w 0xc7c46c85a10316 0x25430c841d0876 0x2c4404a43779046 0xada23bc3770872) (w 0xf3c55c87010522 0x107400280a708b2 0x146c283849b0006 0x10e433385230262))) (q (q (w 0x18640c5809106ee 0x133437642b7812a 0x29cc15b80c30d8e 0x11c430c84770cce) (w 0x24404a849b0006 0x177215bc3770316 0x36ca1bcc19706f2 0x4c00c8d5b0a0e)) (q (w 0x1bba23bc0c30002 0x168c2f9824703da 0x7b6283851d0cbe 0x11e60b185b71281) (w 0x218c3238a791b75 0x7b4098851908f2 0x36c22c8cfd0a0e 0x133400284710e36)))) (q (q (q (w 0x10fc18b849b0006 0x62c1bb841d056e 0x1b2a23cc0950c32 0x146422c8d971bd6) (w 0x1c9c0b4829501c2 0x1bb438a86b30e8e 0xc7c20e871f0e36 0x11e42668095062e)) (q (w 0x10fc24d800308e2 0xddc24b841d056e 0x7b223cc6190316 0xc8c22c866b0a32) (w 0x141c2f982470156 0x1841118192848f 0x145469d8db302e6 0x33f422c80ab0be6))) (q (q (w 0x1c6c3218005048e 0x19ac14982488157 0xa5428a85190be6 0x1b0c38080ab0d72) (w 0x132c3218dd70dca 0x10fc18f831708f2 0xddc238849b056e 0x2440018619083a)) (w 0x55c0950316 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6198574434810541547561),(3,216055242866692),(6,116560313360519),(15,62871669684270893737582734),(35,1008923427472842921),(36,13825794191),(54,8560081976655388745861),(62,475422778704764485921533329460),(67,1825632288867770111421064421892102),(72,6198574430962116370473),(74,468429342667087913),(79,553999385324347465),(85,37782769177584394417127465),(87,108312298430598),(91,100067639189659),(93,118209647952019),(136,16617276999079299664230745996400173077),(144,6752183940747769995358),(148,139103321989265),(161,257517825333517021816880939015),(180,463926292795170823),(195,609136625549358428175966994566),(202,54709354136821520258605148),(205,9664471073),(206,77077544414117043620905126),(210,1153045214430617760),(218,6571758233337409888185670548127748),(219,4575080794195117850668),(231,31435023117832311015792677),(234,66800826099900788803485832),(240,77380587633871627382128813),(244,1819489987478347820),(246,2476606340741112222506342142444648531029021669916038955027),(248,235235811505279897966051762182),(254,9408979012007419617453),(259,990891432280555584),(260,27204041057644087159070738),(265,222855504344242881104756252693),(266,2353007127724150102341988797956100),(271,28715198332162373493104661),(283,9445809432164379656336),(290,47832447107091),(299,109960827248721),(301,4058752127206894788649),(302,1153061709118423223),(304,32988905898004),(308,900801844728102964),(309,103366241058964),(310,1031427681311695017),(314,135252212621462),(316,74357498236005667501957255),(317,139105066926284),(321,12282282134),(325,51682885672982),(330,3837314625581896466439),(331,2089311044680134223620899460161575),(333,15053110685878018875453),(336,1040442026653720711),(337,9076897086833086128283),(349,4575067281746565644332),(356,1153060604975915181),(376,382836208453361669),(380,14610384308564430348373),(394,287233524912201913119432843296),(400,25390246441303524251942918),(442,17115838909546661264241328938004414485),(444,32644834381164127986196518),(456,309516445287247818546733195285),(457,309513725241047173775690350596),(458,468396903785209861),(459,224306412503116),(470,11419275126443441894219925922135804860038706798596),(472,47834259333127),(486,468430992672694351),(489,69824827482185),(491,968384434159108228),(492,68726255534148),(544,50583239688212),(547,120960574849172),(551,9445872501804441968788),(562,122060220711062),(565,1013428127551529110),(570,247615211898120191017216417799),(571,400217924217895248710821982943286472646674),(590,76472749255711228795732020),(608,4685909891720273322016),(628,633902377621486702610177392800),(649,37782953708079925550268453),(656,3209981195393813356548),(658,67793203938282689045187290295360102422),(662,1062977070777794724),(665,1148557008100139191),(680,1071984270166769830),(682,125906229469331),(685,69825901404230),(690,56631426146377),(720,563007134804648013),(725,73753035317191154129543332),(734,11141300278),(735,6752080344761731047497),(742,139654017433777),(745,631425892895669318738854592576),(748,67707963335075671623598132),(752,54429382639636),(753,468429892154400841),(754,1143996227424780340),(807,468400752277233669),(813,74357940935341590908985522),(816,1405115746837256463424751765915858420573315078),(818,9408965508355497582775),(824,76473302878739515617616004),(834,1153060608667254972),(836,1148536116574019782),(838,486445939729899561),(844,140754603065566),(854,213856219611140),(855,74356280534697630130487383),(856,213858904293420),(857,218254266122244),(858,4612100396326712680468),(859,222652312633348),(860,224851335888900),(861,3984965149814021595204),(864,2109618215502829132305667354656789),(868,3252501),(870,3318037),(873,3219749),(874,3252517),(875,12953329760),(877,3350821),(878,26575642668),(880,3252519),(882,3350823),(883,9372085469425852481588),(884,35062686146509021792321613),(885,217707194990636),(886,213861052039244),(887,222105241501740),(888,224854020571180),(890,216060075294796),(891,4575224926977527496780),(893,1148541614937350325),(895,1157564200911634496),(897,140752589430972),(898,127005875339414),(900,3252549),(901,48851238468252644228370257188305051654),(902,3318085),(903,468427693399646249),(904,3187015),(906,3252551),(907,3318087),(909,222657145061452),(910,218259904036963),(911,217709342736460),(912,224307217989731),(913,4612208489865736052791),(917,1842001388075270148),(919,30226798351064124178899015),(920,563003285574426644),(921,14429905074),(922,15053110685878018850874),(923,1157565308946088000),(924,69825297277007),(925,1044935730206638215),(926,3984965149811403989012),(927,4949474988140540958171541778694204),(928,37480722248671019093557292),(930,567040920524285335530618921010),(933,3984965149812410720297),(934,3837377668281373466665),(935,959377234770149510),(936,9335065928324669931654),(937,138542827675701),(1028,463922444504809545),(1029,463924093772251215),(1030,126456051867702),(1031,4612208495363965493316),(1032,9408852908468268966048),(1033,3837386676579804168214),(1034,463922444504735766),(1035,2576009637333004807194080471728132),(1036,1071984270166614182),(1037,1153061708313116883),(1038,12483518613),(1039,51682885394454),(1040,9445881522748330311893),(1041,50583374045204),(1042,1148539965200285846),(1043,572025879938170940),(1044,9002970490153102114949),(1045,1148541615004565708),(1046,495453140528439366),(1047,9408979022452780179644),(1048,120960574963893),(1049,9408979022453115945148),(1050,1148557007965921461),(1051,9408852909568585900192),(1052,9335097462319832473764),(1053,60480052396080),(1054,64987179143083960426365063),(1055,35062686146501874832449572),(1056,8597047484457519939624),(1057,73753182891143743537709225),(1058,74357498236005668642955430),(1059,1040449725517078678),(1060,69827377872990),(1061,30240126828564),(1062,572017632124526614),(1063,572017632124526662),(1064,9003024534998502449353),(1065,9445881522748867313852),(1066,8302003219252859027591),(1067,1026943867390058592),(1068,9999908916),(1069,1112523260997050516),(1070,106115355779241),(1071,30240126607365),(1072,990909029768831124),(1073,3320765255823988736044),(1074,9335178524913699397813),(1075,9445872513898734166197),(1076,120960709206197),(1077,140200014921878),(1078,100616656568455),(1079,108307734503444),(1080,1148557006153883824),(1081,135252212367507),(1082,287220224957064504800886964228),(1083,77380587606836832189685934),(1084,1044947826982305928),(1085,9076622334266440728708),(1086,810736450055700532),(1087,4280113056093489889316),(1088,1153060607592603709),(1089,116010759012502),(1090,9335052421375286984858),(1091,1148518522240155798),(1092,522464290582978580),(1093,8560320698775009263749),(1094,1153060608667254963),(1095,572014334193713222),(1096,1148555906575147156),(1097,563005482785480745),(1098,968374537145335958),(1099,100615448477828),(1100,12282159236),(1101,1143997327339405366),(1102,563013731874471996),(1103,88515048603696),(1104,10738630665),(1105,110511657238673),(1106,35738154696721),(1107,9445881522749001547998),(1108,3320765255821304053764),(1109,2140029502323630850052),(1110,76171329691790631067287748),(1111,9298226493818341236872),(1112,139100905971886),(1113,522450545815232548),(1114,30226466255621554296102916),(1115,37783211994028203464687652),(1116,572010484829143110),(1117,76473561146694288360972484),(1118,75566866777478066511241399),(1119,3837377660034230853670),(1120,454899300049428518),(1121,1148518521837527190),(1122,572025879938302044),(1123,76473634987712128990462130),(1124,743157713747722260),(1125,8412616123095850721344),(1126,1026920778988101686),(1127,53332488560672),(1128,140204578291884),(1129,562985691106377760),(1130,563017031415767085),(1131,53332622442513),(1132,454914145604223049),(1133,8412616116498780954676),(1134,8412616117598292582454),(1136,1107986125325435030),(1137,68727664844860),(1138,1098981675453816996),(1139,1040433780048076967),(1140,436889300727308296),(1141,554006529867948052),(1142,468427692459999300),(1143,4612208495363965493268),(1144,4612172464368527114300),(1145,106115557138606),(1146,563013731270418492),(1147,4612208489316181639228),(1148,454910296977907782),(1149,1098977826827509908),(1150,117112082825397),(1151,887272903971323924),(1152,4280081520999218651204),(1153,122602056810528),(1154,1153061709319946478),(1155,30240126844950),(1156,1098995421160382485),(1157,463926292795432998),(1158,68727664844892),(1159,563013731270230067),(1160,135252212367411),(1161,1031445275242299525),(1162,8523260544995784310824),(1163,1108007568553975958),(1164,563017031415668781),(1165,110512261300372),(1166,819734301381148721),(1167,120960574455877),(1168,1098996520874180756),(1169,4280131071041755045924),(1170,8560329705973257527462),(1171,495453140528291910),(1172,4058752127208035762198),(1173,1153027619626942609),(1174,1148557006153900192),(1175,69827176489054),(1176,1148549312122667180),(1177,9076811512392852299974),(1178,572013782424223761),(1179,1040455223679312073),(1180,118210789040275),(1181,9408965501208202059959),(1182,454910297112084500),(1183,68916151280401209981665300),(1184,495453140528439334),(1185,9003038032051945513128),(1186,1107994922022486151),(1187,99515734925349),(1188,139654017376430),(1189,8781695141208258961583),(1190,11208491143),(1191,14430134455),(1192,1098977826827403397),(1193,554003234286264390),(1194,9445746396615486808224),(1195,9445872500153832251552),(1196,815231805359423542),(1197,8560329705973257527465),(1198,9076870067985174544455),(1199,9076838540034976899143),(1200,4612208493165546078244),(1202,10738647173),(1203,117107921231941),(1204,468414497984487432),(1205,1153027619224346784),(1206,127005875388591),(1207,77380587570812985120686244),(1208,69827377725500),(1210,140200014921894),(1211,40545916528978668292919869428718125092),(1212,126457260343401),(1213,16913170549),(1214,463918595878494230),(1215,140202833862860),(1216,69827377815646),(1217,609138439011874827515152629926),(1218,75566055071195379099189394),(1219,69824827531286),(1220,9445881510651151900838),(1221,124807187701924),(1222,77077581330140232613699719),(1223,124806717800596),(1224,1153052909199810720),(1225,118211795779765),(1226,9445881521099733606575),(1227,9445872500153832145056),(1228,1148541614467629206),(1229,3837283095438514528273),(1230,140750441676861),(1231,59378527240209),(1232,77380329122715877623849120),(1233,1135012671898640556),(1235,1108016912255041711),(1237,59380607868999),(1238,109407715909714),(1239,1148541614467727510),(1240,117659959222405),(1241,12282150951),(1242,69826236964912),(1243,1148555360443547759),(1244,9445602261084432236694),(1245,56631627399206),(1246,140200014946454),(1247,7859218307238809895077),(1248,959377233696587923),(1249,954842291477291049),(1250,9445872500154369015956),(1251,139101174472878),(1252,138551150149807),(1253,6752183940747769995365),(1254,9002970490149545255045),(1255,864770297587703849),(1256,37782953658532082641051652),(1257,77380587633871626778149068),(1258,1153060605781254304),(1259,963869838073323654),(1260,8523422693281852891271),(1261,59380540940324),(1262,32989040254996),(1263,1031423831812767891),(1265,19275915559573569869821912760382242852),(1266,1153061709319946462),(1267,14647138180724011745284),(1269,1035926878865449012),(1270,17047142465),(1271,100615448576132),(1272,959366238378991749),(1273,1139511323186765957),(1274,139653278580841),(1275,125356540239926),(1276,15302459497),(1277,138553766936681),(1278,98964435640381),(1279,16913301621),(1280,990909028157669508),(1281,109963377180737),(1282,15302295669),(1283,5192923331761572835450359744471250),(1284,9408979013657022865618),(1285,454896551270432809),(1286,1153027619224289425),(1287,968391031162069127),(1288,9003002017000365129797),(1289,123314012692431973441396759),(1290,14315051745353585434628),(1291,4612172464368527310884),(1292,3136320334185749331972),(1293,468427692459982856),(1294,53332018831392),(1295,527417167196472924055941169220),(1296,130307430383781),(1297,130307430523045),(1298,9076766473646993752159),(1299,382843355748802580),(1300,31131979875570177766735876),(1301,76472970819353782246613160),(1302,106115355779217),(1303,572013784303329321),(1304,224306882363473),(1305,495453140394049613),(1307,53332488708128),(1308,35738154770464),(1309,14905536726140107472942),(1310,53332421550112),(1311,522470889196527684),(1314,1153061709319749847),(1316,1026918033095172228),(1317,3837386691973973729321),(1318,77380587633871627382005948),(1319,1148536116574019785),(1320,1139527817807634633),(1321,247725470047715335),(1322,1148557009710989505),(1323,68010268644528307246350356),(1326,1098999269653364805),(1327,69827377799228),(1329,4612154448320481894436),(1330,53331683303456),(1331,1837521980321554464),(1333,563013731270271035),(1334,1148555359906676951),(1335,468430992672415785),(1336,9408979022453853921468),(1338,1040453574143418569),(1341,139103321989301),(1343,37783211994028203464949828),(1344,468430992672219143),(1345,4280131071041889673252),(1346,1026937826452086931),(1347,3837386691975785865248),(1349,1139516820879220884),(1350,4280131071041889673284),(1352,4280113054993441464356),(1353,77380587498735597255950484),(1355,8781695141208057897161),(1356,9445872513900345000045),(1357,37783211976012153473048612),(1358,3837359659931050491912),(1359,108312969494662),(1360,9334921795540850835510),(1361,77078319285472674971369664),(1362,1040449725718405270),(1363,118209782390934),(1364,743151116342337544),(1365,76171329655755785862004884),(1367,179776191578188),(1368,68725584339004),(1369,1819489987478298665),(1370,1148553160883462366),(1371,968389382095954055),(1373,3837386668332527419400),(1374,463926292258414633),(1375,67103315764164038528655398),(1376,73752887671172173986431108),(1377,68725651431484),(1378,121502545199136),(1379,9408965512753544028359),(1380,1130537659036631188),(1381,9297978721614351212598),(1382,4501528025423478710295),(1383,4612154448320481894468),(1384,981902929958609095),(1385,117110136283270),(1386,968391031363379333),(1387,563013732344234075),(1388,70126110207819738898301060),(1389,70125962606845551457730696),(1390,1044949476249747589),(1391,70126110207823587592184006),(1392,9002970490152766840979),(1393,7674750867053080666247),(1394,1040453574142902404),(1395,139654017458350),(1396,3837359659931050475552),(1397,53331616145440),(1398,463901001544548359),(1399,1107986125593895081),(1400,140202431144134),(1401,5922750837791199965689772211765252),(1402,4612235521360849805365),(1403,1076486768202145926),(1404,1076488417469587590),(1405,53332488675360),(1406,12282282007),(1407,9445746397715132653728),(1408,110510717608068),(1410,110513066606725),(1412,1153061709319880887),(1413,1139534415078654100),(1414,4300366066397728991312269945208964),(1415,4612154448318535573557),(1417,118209782218900),(1418,3837377677628094857224),(1419,609136020865038158979241525385),(1420,1107986125593673863),(1421,1108007568553951415),(1422,125355600715816),(1423,83019436843090),(1424,1148557009711120577),(1425,53332622778400),(1426,118209782030471),(1427,4612154448320481591313),(1428,1842018980395655174),(1429,53332153114679),(1430,51682885673015),(1431,463926291520200745),(1432,10738630791),(1433,1157533419083047045),(1434,83019436843093),(1436,8412674664949647474820),(1437,73752887527039391577047172),(1438,69825498521632),(1439,53332488675408),(1440,959370086871089300),(1441,572025878663045180),(1442,53332622934089),(1443,53332153073696),(1444,53332153073729),(1445,1108003720128938134),(1447,307042379040186887255003611212),(1448,1098999269787607236),(1449,9445881505702342967468),(1450,9003042553245503996105),(1451,4280131070491999248425),(1452,563003285842878496),(1453,4612208486566060204064),(1454,75566940623003906559590578),(1455,563005483121025065),(1456,1098999269653364869),(1457,9002898420463094104198),(1458,66498779337639292866560134),(1459,4501528025423478710325),(1460,6510329873),(1461,43985364631620),(1462,9408884439714182586569),(1463,1031427680908943508),(1464,1040449725517054102),(1465,70126147096801536703266948),(1466,110512261218452),(1467,604186376475677435718452682900),(1468,1031441426750709908),(1469,1139534415078768788),(1470,9445746397715132317841),(1471,1108003719927685270),(1473,761196308023378065),(1474,1098995421161300116),(1475,1148544913002610895),(1476,53332622934081),(1477,1013427027905642644),(1478,1108007568553951367),(1479,42540427936266684414502681602747048084),(1480,1108003719927357575),(1481,562982942461566996),(1482,122060220211335),(1483,1157564206750924981),(1484,1139528917520589001),(1485,12684845202),(1486,8560329692229227577479),(1487,2353017036080758040749745209983012),(1488,1139534415682830529),(1489,1031445275242733716),(1490,1031445275242733749),(1491,76171071275208273185276037),(1492,125908377215123),(1493,9003056070092773687460),(1494,1139534415481462938),(1495,9408852908469007302810),(1496,140754602827983),(1497,1153060607123661005),(1498,936859236700815493),(1499,1153045214564843713),(1500,495453138514878481),(1501,1108007568822427783),(1502,495453138984640553),(1503,127008023060627),(1504,1062977070777794597),(1505,7933032307332180639879),(1506,609136020754357694537387278470),(1507,1035883445471485990),(1508,4612208489316181753924),(1509,1108007568822427798),(1510,8560329682331811217544),(1511,110511657238663),(1512,110513200824455),(1513,1293579350414166953962091323382578757912379396),(1514,752158319288533062),(1515,1139534415078768836),(1516,1148557009039925461),(1517,1040432131183288470),(1518,117110136520868),(1519,13221675141),(1520,1144037465621381325),(1521,122060220833975),(1522,1013430876397371487),(1523,1031424932129833108),(1524,70126110207819738898407560),(1525,110512261300374),(1527,1031424932129874068),(1528,423386197419933718),(1529,12147925126),(1530,127005875388582),(1531,47834460635158),(1532,125359158239381),(1533,9408911461862038323398),(1534,589329584920792348176835461254),(1535,1837528577726980174),(1536,4685878361574743662636),(1537,604186074354943536044875022504),(1538,1040457421293019305),(1539,123709689569481),(1540,4612235521359775965229),(1541,53332622778385),(1542,1148541614467629239),(1543,16617114660564635238629881849370001412),(1544,4612208486565254938669),(1545,16040902799),(1546,391858251249369095),(1547,12027736547755672788998),(1548,53332153016352),(1549,125906229543045),(1550,563007134804705316),(1551,77078245480485820719317014),(1552,968374535937245319),(1553,1139534415213011125),(1554,1098994319703179412),(1555,47832447229990),(1556,5192923331761572794916313897599148),(1557,76473782561597640269111313),(1558,140754602025055),(1559,1067469673342738564),(1560,9261373532570748764310),(1561,77078097870495646521802902),(1562,140752589430960),(1563,563003286044188745),(1564,1031430430090764457),(1566,40878466961410820634091620507504132230),(1567,761196308023378055),(1568,824251651279978631),(1569,92919471177861),(1570,121502545141792),(1571,74357498236005667703169159),(1572,468400202521559076),(1573,135252481073318),(1574,1040457420286271559),(1575,120960573808661),(1576,140750441808017),(1577,905316444572663956),(1578,53332153016385),(1579,172882717966555728109441203710819926450182),(1580,37480131907821365780660300),(1581,114905475432480),(1582,1148557009173881015),(1583,8523220012053610348631),(1584,8523220012053610373207),(1585,130307430383793),(1586,122602056654880),(1587,60480052568102),(1588,1031445275242807497),(1589,126459138875433),(1590,454893802491289620),(1591,1837521980522930254),(1593,32988906012692),(1594,287233524986002377121798103078),(1596,4280099517803394138117),(1597,9408979023553500029150),(1598,463901001544704022),(1599,1153060606586691772),(1600,2048763556029139360751868812107782),(1601,92918531563652),(1602,4058752127208774099017),(1603,4058752127208975425609),(1604,40545916528959928319303275651009159238),(1605,77078356151936474907336882),(1606,118207634522244),(1607,121502545084448),(1608,9408839397120100843670),(1609,572025878461669447),(1610,170160459294859547969547302448268228739076),(1611,13503584176538181550119),(1612,234198726703366148),(1613,9335065917328211706016),(1614,118209648001171),(1615,123708011348104),(1616,8818336396986193051784),(1617,139652338819167),(1618,69826371084375),(1619,30830486416546749686530052),(1620,38386900045993434027507756),(1621,959376683940782227),(1622,77380587633871626845257901),(1623,53332622811168),(1624,240187571441019956135555612716),(1625,1044935730676441223),(1626,30829305680793252013326340),(1627,1035953270835454006),(1628,191870819483724),(1629,1144037465621504206),(1630,3837386691974174916615),(1631,51682885648391),(1632,963880277930328145),(1633,9076870067985376010409),(1634,2656412220204165152772),(1635,30224768984008543076139012),(1636,17531416839961858464342022),(1637,495453140125556784),(1638,92919471194247),(1639,4058752127205888040982),(1640,122060220588179),(1641,4280099517803394310164),(1642,1044931881915957381),(1643,1153045214430625985),(1644,2353007120167293719528285115924486),(1645,58337533764411983830040709),(1646,572024230133956687),(1647,572004986935435337),(1649,105565801316527),(1651,1783478785128718412),(1652,130305819279501),(1653,222854899623056136557652131844),(1654,120960574890117),(1655,124807187751066),(1656,1071983720276615337),(1657,4612208489316181753876),(1658,963883583378350217),(1659,3837377660034230853640),(1660,73753182900152593737392292),(1661,117111143178419),(1662,30830929165428868883472390),(1663,3800484190580187258921),(1664,1108003718115508390),(1666,10738622600),(1667,53332488618001),(1668,37782953658532082909397038),(1669,1013427027099844741),(1670,1013427027637182597),(1671,117108726890629),(1672,423386199232012307),(1673,1148557009174192321),(1674,3837251556495415623697),(1675,106112939597960),(1676,118211795378312),(1677,118209782218888),(1678,51682885550135),(1679,1139534415213011077),(1680,9076798001592157913238),(1681,53332622778433),(1684,135252212621478),(1685,4280113054993776877613),(1686,14429905062),(1687,1842007985816510510),(1688,135256373387430),(1689,31131795439656287464644612),(1690,31435871794169839217975337),(1692,161082346160172),(1694,35738154827793),(1695,201764276387884),(1696,1035941177416278183),(1697,33551491928951996283306028),(1698,563006585048571945),(1699,572025879938302012),(1700,140204175712406),(1701,572010485164728393),(1702,4021845121114304888878),(1703,87970997739655),(1704,810742502202318997),(1705,563003286044237904),(1706,563013729055580196),(1707,217707195015212),(1708,217707195015209),(1709,35062686146509021791985669),(1710,572008835561693263),(1711,8302034753246343725201),(1712,143617668984422448746939432964),(1713,3800452665381587591190),(1715,563013732343963701),(1716,1783495278876639276),(1717,563006585048834121),(1718,60480119504941),(1719,495453139857178701),(1720,27203708975713964821717036),(1721,30829748429675369062522886),(1724,4612235521360984342605),(1725,20771662175346294429489467143334772780),(1726,222109872169004),(1727,4612235521359440683085),(1728,563017029469773901),(1729,990909025943101573),(1731,572014334193680422),(1732,51682885427238),(1733,468430991934283783),(1734,117108055801989),(1735,905332389907071057),(1736,468418345805676589),(1737,14647097629632178044934),(1739,807168341448865030987638505513),(1740,57180980633648),(1743,563013732344012859),(1744,1148557009711014110),(1745,1783494178157273166),(1747,807167736690847856388574085126),(1748,14610258207224705490976),(1750,2089311044680208033113542966165508),(1751,139100905971776),(1753,727940178934492589958258294790),(1754,1751952487889862727),(1756,626471413061253009550160543838),(1761,222105711288361),(1768,4575080794195117875246),(1774,1572991),(1779,8264961052936927633493)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c0b9c2dd10c5 0x50a123c0a708b2 0x1ac455983cf02c2 0x326436386cd0dda) (w 0xacc1d682470186 0x10ec5358391063e 0xc30c841d1046 0x62c04a85a10122)) (q (w 0x14646cf81728287 0x116467e81ed0262 0x14238871b01b6 0xc30c841d099a) (w 0x2ac0a1818b0b42 0x2aca0b0c095062e 0x116428c8d971b3e 0x1acc0708169052a))) (q (q (w 0x133438f871b0e2a 0x107418f831702c2 0x11c404a85a10c32 0x62c00180ab0286) (w 0x7b4289851a82c3 0x7bc04341738a0e 0x33f438d8dc30326 0xde2043c471079e)) (q (w 0x325c2eb418f831e 0xaac559818f032e 0x33f4043851311e2 0xf3c38d874702e6) (w 0x1405380a908b2 0x1b8423b408788e2 0x10fc04382f90d92 0x24430c841d02c2)))) (q (q (q (w 0x2ac0a180950b42 0xc267818b0006 0x132467e40878316 0x1412281670153) (w 0x25404388d90b42 0x62c00183cf083a 0x4c46ab81968157 0x59414a80390486)) (q (w 0x30c64c86c9182a 0xc7c29084590156 0x186420e843d0876 0x254043818b0122) (w 0x50e17188628157 0xc5c0a181311535 0x57c0b383cf19fa 0x1406e824508b2))) (q (q (w 0x21c2d08619083a 0x62c0018471012a 0x107414a839282c3 0x2ac0b0818b0006) (w 0xa0b9c095063e 0x2ac0b0818b0726 0x50a0c7c095063e 0x39422c83cf05d2)) (q (w 0x10740b98131031e 0x11c404a80870b42 0x5ce0c580030156 0x25404385a10285) (w 0x32641ca815f099a 0x24429182950b46 0x5840c5800308e2 0x10740b9843f0156))))) (q (q (q (q (w 0x63e30c8095010e 0x30c22c8db50d8d 0x10fc0c780190a42 0x2ac238816102e6) (w 0x2440018619083a 0x25404385a10316 0x1e0c550849c810f 0x2f425f84cf0eea)) (q (w 0x24430c841d087a 0x21c0c580030966 0x59c1e780a88157 0x1406e824508b2) (w 0x132438f40a9883a 0x50a061c31d099a 0xf3c6cb81eb0992 0xa540b484590262))) (q (q (w 0x30c38a86b301ca 0x10ec18e831f0152 0x25420e861911b2 0x2a60c580030156) (w 0x1eaa055c5d90f8d 0x12342598207093a 0xc04880870152 0x62c00184cf0316)) (q (w 0x28ac41b88068187 0x254001850f0966 0x123438780ab024e 0x62c04880870152) (w 0x5845d087aa82c3 0x1c3c05580030966 0x24404380a9091a 0x356c6d641618316)))) (q (q (q (w 0x141c55e81690dd2 0x5ce04a8619083a 0x1e7c3e685d30f9d 0x12cc04880ab02c2) (w 0x5cc387848d010e 0xc05484710186 0x62c00184cf0316 0x30e04387828153)) (q (w 0x13ec33f840d0b59 0x18b434f865103fa 0x1a744d388b082c3 0x92c31c865104de) (w 0x5ce31687b70ff6 0x1dcc12588fb16a5 0x2f400184b30d3e 0x62c20e8619087a))) (q (q (w 0x12cc0b987850c5a 0x10f405e870f0006 0x30c30c841d0316 0x63e1f78bbc82e7) (w 0x62c04881730ee1 0x5ce0c58003099e 0x141c28d816111b9 0x164c4f286350f76)) (q (w 0x1efc34f86510cfe 0x123428784b30c32 0x7f45a941618c5a 0x5843c2824b0d3e) (w 0x123404a80c30efa 0xc259870f02e6 0x63c27d40958316 0x1a7c31c8c7b0b62)))))) (q (q (q (q (q (w 0x1e943d5879d0f5a 0x21c2598091012a 0x5cc246870f0152 0xc267818b0006) (w 0xb6405440038316 0x8f460a40038006 0x1f72048cb29010f 0x107405e891b11b2)) (q (w 0x25641180030f36 0x2a605e86190329 0x2a605486fb0ff1 0xc3411488f30611) (w 0x2a605488228187 0x1b5a0b0c0030edd 0x97c46d4173897e 0x165450b86bb0ce6))) (q (q (w 0x143c30c80bd1236 0x1f6a0b9c1731046 0x10f405e891b11b2 0x10740b987f9024e) (w 0x12cc05481610c32 0x49c04a40a9897e 0x1dd425f80a90ff6 0x2a60ba88f2812b)) (q (w 0x1cfa02bc05706fd 0x263c153843b0622 0x1fe40a6863116de 0x186420e84bf0fea) (w 0x5ce25980bd0df6 0x81433982a70609 0x10ec10986c113a2 0x13340608619083a)))) (q (q (q (w 0x84c21d418f8992 0x13240c7891b0fb6 0x1dc430c841d099a 0x2540b984bf0dae) (w 0x1cfa0b9c161017a 0x18c45b7898f054e 0x87c3d6418f829a 0x49c48d87dd031e)) (q (w 0x10ec18884bf0ff6 0x2f40b988071002 0x58404a8619083a 0x217204ac7751046) (w 0xb141378871049a 0x217418641738c5a 0x7f618481ed857e 0x58436b82078d42))) (q (q (w 0x30a204ac095097e 0x217443b8c390caa 0xb1464d82290592 0x2543c242138c5a) (w 0x87e0a781ac812b 0x216a04ac0950ee9 0x107404842438bea 0x91e15886728123)) (q (w 0x1ee2124c79d0f7a 0x98a0c7c7bd031e 0x6540c742938bd6 0x208c05e80030f12) (w 0x186420e843b0622 0x1ef20c7c09505b2 0x2540c782ab85b2 0xace16c8788831f))))) (q (q (q (q (w 0x1eea15bc5851755 0xf5429685410b0a 0x146408887b9079e 0x17ac2f38263025a) (w 0xac42c9866d1562 0xc3c4879d0492 0x63c21d8311087a 0xb6430c841d012a)) (q (w 0xb6412442c9812a 0x63c21d82c90756 0x63e30c841d012a 0x1bba124c53d02e1) (w 0xaaa164c2a9055e 0x6520c7c095031e 0xbe630c8823017a 0x11d435980a512b1))) (q (q (w 0x9dc17c84cd0e3e 0x186420e843b0036 0x1dfa17cc18f1046 0x19cc153826f0c62) (w 0x2f417c831d0756 0x186420e843b1046 0xbe6264818f0496 0x227218ec2930cd9)) (q (w 0x1e32191c61913fa 0xd43cb858306fe 0x4b422c85410a5a 0x98c1e783cb07aa) (w 0x7c42f585e70222 0x164c1d5866d1562 0x1e1c3ca82470562 0x10ec17c83230622)))) (q (q (q (w 0x2544118619083a 0x31343d443778006 0x1acc053837508b2 0x6c20e871f08ea) (w 0x27f433943758f4e 0x133426483750756 0x107421d82f90646 0xddc04a88230c32)) (q (w 0x1c340da418f831e 0x50422c86d9006a 0x304413183cf0796 0x2ac40f885eb0222) (w 0x91c15883ab0cda 0x6c17c8323031e 0x186420e88230876 0xd63c180950006))) (q (q (w 0x2563b982d90129 0x1df2088c5b10d31 0x12cc31c84bf1b42 0xd63c28095006a) (w 0x1dd204ac4bf0ef9 0x6d6093818f85b2 0xbe6318814d056d 0x63c191c6a30185)) (q (w 0x2543b98161036a 0xdd634f84fe836b 0x34a21bbc0d717ed 0x26dc4a043798c72) (w 0xde40ae817d0f02 0x18e45f788910efe 0xe4e0bd88868723 0x31c06680f7001e))))))) (q (q (q (q (q (q (w 0xe4612581270722 0xde40ae817d178d 0x2fbc48d877f0eee 0x3c075839286f3) (w 0xe441bc80c7019a 0x6d412584b302c2 0x218a0dac771012a 0xbec106821905a6)) (q (w 0xad40a1420d8562 0xe5c04889dd05d2 0xe46075886c86f3 0x1f021c9c1270ee9) (w 0x8bc46843ab97d6 0xc2412e830d1392 0x96432e87750d46 0x1dcc3b784b3036a))) (q (q (w 0xeb604a83930006 0xeb41bac3750f05 0xd424684b30726 0x126c10643ad812a) (w 0x8346d08782841b 0x1dcc3aa84cd0c72 0x11c42598119024a 0x83608d820c88eb)) (q (w 0x10fc13283190e55 0x186420e83b103e2 0x1e321d8c4cd072e 0x1f5a23bc7571abe) (w 0xd443ec8b0f180a 0x246c0708459067e 0x107405e843903e2 0x126c15883b108ee)))) (q (q (q (w 0x123423884cd041a 0x295a0f8c0030966 0x8343bb87550826 0xac426681f10762) (w 0x11c4259841d0936 0x11d41ba877308ea 0xd424684b3075a 0x1ef20f8c095036a)) (q (w 0xde2106c7af040e 0xd424d8471099a 0x17ca1bac1b503e2 0x1c39a86df0492) (w 0x10fc06080bf0122 0x116417482e30752 0x133407186f704fe 0xd4238800306ea))) (q (q (w 0x1074043809509ca 0x6d430c81f1047a 0x18c40a688e4800f 0x1e0038784806b) (w 0x24630c83170cc1 0xf8c04ac3e50d25 0x46408041b586e2 0x7c641180bd09e2)) (q (w 0x279448283e909bd 0xa2c06b81f08493 0x13cc201875483e3 0x81c1bac1190246) (w 0x1dd4001876f0f06 0xde600381f1092e 0x1ae428a829b0be5 0xd040488c808537))))) (q (q (q (q (w 0x125c30c841d0cc2 0x99463c829a8123 0x1dc214dc43f04ce 0x35c3b983ad937a) (w 0xec6003828b01c6 0x218c0f785b70a85 0x1784130823f055e 0x2ca421f801d04ce)) (q (w 0xf2451886b319fa 0x47c5a480db1b52 0x107430c8455007a 0x2e2424a848f0516) (w 0x1154145803d0122 0xde45c483b1083a 0x38c3db4091800e 0x11d6255839e86f3))) (q (q (w 0x1fd223bc9ef0f79 0xe2223cc7f7180a 0x14545e9449d8832 0x7433184930be6) (w 0x99421e843f08aa 0x146410a45099096 0x90400e82090cd6 0x994130843f0bd6)) (q (w 0x8565588619083a 0x1acc11d801d04cd 0x1df2289c6dd10d6 0x30143c045158122) (w 0x1acc6d188d90efe 0xcfc1a383410692 0x246c3bb8455083a 0xc20e87730ede)))) (q (q (q (w 0x30405f80bd000e 0x2cb428a83b10726 0x94c5ed451b800e 0x1e0c49687748a47) (w 0x146c59683930ee6 0xc3228dc515000e 0x1dd429dc6a3045e 0x1dcc3b78b351186)) (q (w 0x145400380030726 0x14f411e85088a7b 0x2440038619083a 0x24b2284c51b0762) (w 0x1e2c3c48799024e 0x13dc2e588a68a7b 0xe2c1c48587080e 0x6e431c861911fe))) (q (q (w 0xa0a27bc0791186 0x3427b81b5122a 0x1074228843516ea 0x49c3d786390006) (w 0x18a465641b58ca2 0x13de21e893f091a 0x1cdc59a88c3036a 0x49c3d787cd0ca2)) (q (w 0xc29e8619083a 0x1cdc1b984f6836b 0x14ec3e683ab0ca2 0x83414580d71186) (w 0x186420e853d036a 0xa6c66341b58006 0x10f421f801d0392 0xa2c06e884b04ca)))))) (q (q (q (q (q (w 0x14240da823d010e 0xc30c841d0a36 0xec412c8091000e 0x368c21d40878a2a) (w 0x186420e83410412 0xbec10c86dc8123 0x4943aa41b58236 0x314c5c1875e841b)) (q (w 0x35c0da876f041a 0x3043598091017a 0xac45588215017e 0x1b72048c03d0006) (w 0x1dbc3b988c30382 0x30435980d70006 0x115407180bf007a 0x21c003828b083a))) (q (q (w 0x70428941b58762 0x35c3b980db1186 0x1dbc30c841d087e 0x1f6a10ac03d0006) (w 0x2fac3bb421997d6 0xa2c10a845489ef 0x21c20e81b5000e 0xabc66342158762)) (q (w 0x212c132829b003a 0x10fc10a823d01ba 0xf404881b5087a 0x1454043828b08aa) (w 0xc30c841d0762 0x125c0f84007800e 0x1e0038784810f 0x24618489b9138d)))) (q (q (q (w 0x2f6a0dac5b70bb5 0x183c4ad41f18496 0x5c210ac58717b6 0xec6122829b83de) (w 0x84a284c4cf000d 0x2a2c3b942138d4a 0x38c4c345138f06 0x146e39785f28a2b)) (q (w 0x30e42c4885d0361 0x93c007453b829a 0x21c59685128a7b 0xe446f340878dae) (w 0x31c0668375001e 0x14240b08127010e 0x334666800e810f 0xa2c06b8101018e))) (q (q (w 0x5dc03281a686eb 0x584043837482ef 0x21e3b887750a12 0xbea1bac31919d5) (w 0x16140d645a18386 0xb8400345d382fe 0x124c28d4087810e 0x146e30c841d0c86)) (q (w 0x18f460289491985 0x17860be82828bb3 0x146a2f9c1cb04c5 0x146e18b82090482) (w 0x2fc06086b31b45 0x13da326c43f0876 0x26041aa44f78dae 0x124c6d1851b0e2a))))) (q (q (q (q (w 0xf4432686431afe 0x186422a803d1092 0x3044554493883a 0x10f46048291017e) (w 0xf40fa849312e2 0x190c14584551092 0x21c0038619083a 0x5f43c044938a12)) (q (w 0xd1c27b87c08a37 0xb8427282830a36 0x10fc22a80bd16ea 0x186420e828b01ae) (w 0xeaa27bc509000e 0x1df2326c2190122 0x30401e86b91426 0xa2c21f8455017e))) (q (q (w 0x14240438619083a 0xa0a27bc77309ee 0x146e06b83470a36 0x86432686a50755) (w 0x1f2c4e588408433 0x1f0403c82150716 0xb8428d8219024e 0xa2c06b8455067e)) (q (w 0x14240038003083a 0xe27b83110926 0x86666a815b0351 0x11e424780db0411) (w 0xc27b8317068e 0xa2c20e8455067e 0x8543c040038a12 0xc090833f0eee)))) (q (q (q (w 0x107414580d708aa 0xe3b98509000e 0xdd42f5811508f5 0x2fc21d8cdf18ae) (w 0x186421e8455007a 0x35c5ba8777083a 0x2f428480070516 0xc20e8619087a)) (q (w 0xdea001c161010e 0xbb40034087874a 0x25242a740038006 0x4565d3852c800f) (w 0x5861258aef11e5 0x2e22104c1491071 0x16cc4a94215897e 0xeae41c81be874b))) (q (q (w 0xeaa109c1270425 0x7dc458826d1316 0x16240fbc1ad0362 0x13ea136c14d00f2) (w 0xe641cd83b709c6 0x15321d5c9d30cfe 0x5340fb44798b9a 0x124e01f8ca683ef)) (q (w 0x14bc295802d185d 0x13de0f381be805b 0x9ac1268145037d 0x187c679450984de) (w 0x16dc0b585428a37 0x19362cd8d0882d7 0x2f7a32fc61f0875 0x18d463d46619362)))))))) (q (q (q (q (q (q (q (w 0x11f425746938b86 0x1aee1ae839e8d37 0xdc223ac4a308e9 0x1b061c5838f07b6) (w 0x156a361c5b10aa1 0x170c1b646c5868e 0x53c197852c8d93 0x7451346cb8b12)) (q (w 0x17d4300852e8d9b 0x1b660a7832f0d9f 0xa2c13f83cf0925 0x3a249c41d08b2) (w 0x57413f46e9928a 0x1bee6d384ee8def 0x1bf60828d0513dd 0x339a380c13b10c5))) (q (q (w 0x5b4455470d8dc2 0x1b0e19f86c28e1f 0x2fd412889311031 0x1c9e2c4898c8e4b) (w 0x99413382af0281 0x1cae69c814084cf 0x7a235fc6d30d7d 0x162436c41e985a2)) (q (w 0x1b4e0e481b685a3 0x48236cc133102d 0x266a396c45701ae 0x17bc2a043ff87fe) (w 0x1a541f489e48e5f 0x1b846ac43e98ca2 0x1cf239acdb30332 0x172a39fc2611102)))) (q (q (q (w 0x189c5b3474783fe 0x1eae163815a8f4f 0x252a0abc1d902ad 0x76618489c71322) (w 0x18a429486710a5d 0xcbc0aa852e8ce3 0x1bec5948718902f 0x1bee30c841d087a)) (q (w 0xc2c2fa85f908f1 0x13cc32081190d06 0xf1c1e883c90d1e 0x123424a848f19fa) (w 0xa2c19f803d0df6 0x1a2c20e84bd1172 0x1bee2be8b1c88f3 0x1dba38cc57d0f19))) (q (q (w 0x20e600188238afa 0x11e2420c25117e9 0x53c44c44798ab2 0x1edc3fa85e1179a) (w 0xc2409385150ade 0x1f5242dc55900f2 0x20e423c885b0e06 0x21740d744798006)) (q (w 0x216c03c877690b7 0x11e416382bf11ce 0x11e600185591072 0x1e02436c57d0f2d) (w 0x15f43cd447988f2 0xfa423e839e90e3 0x20bc42983c113ca 0x1bec31488710c6a))))) (q (q (q (q (w 0x271c2e28d129103 0x220644088711123 0x1fd244ec56f0efd 0x11f412448ab8ade) (w 0x18a431a882f13ca 0x1144272878511b7 0x237e38187fa91bb 0x237c103812711b5)) (q (w 0x236e228889d11ba 0x18d446ec5c50a9d 0x56c03c850b0fba 0x239c66a81a9035e) (w 0xb1c15f89c710ba 0x9642ac888111b6 0x11e600184790f02 0x82442e88e70351))) (q (q (w 0x22742858c39029a 0x20e423c85590ee2 0x1c1223cc7810006 0x15ec23c488181ce) (w 0x53c15b44798006 0x220400748db865e 0x236c28a87730722 0x156428582090c52)) (q (w 0x2cb2440c89d0eee 0x1e1246fc4511946 0x216a440c6a11102 0x220423c48e591ce) (w 0x15ec3c080031072 0x1e447244798006 0x23962b180029103 0x7ec4a5447988f2)))) (q (q (q (w 0x1e003855291ff 0x862498c35b0aa1 0x158c3fe421982ea 0x25262b78002927f) (w 0x14543d788990bc1 0x1e2c2b187cb11b6 0x18a43e080030afa 0x252623c89490f92)) (q (w 0x18d40df88e711b9 0x22ee19488ba91bb 0x9543098431073e 0x3c1048b6d11ba) (w 0x1c9c31a850b11b6 0x158c3e487cb0c52 0x25243e786510ade 0x15f43c5857b0f82))) (q (q (w 0x11e623c80030ab2 0x24124a4c5611505 0x181c601494b8b96 0x1b6413149538cfe) (w 0x258e1d3874092b3 0x274a4b9c23f10c5 0xfa44a54987876e 0x261e4c3867e9297)) (q (w 0x350a4c5c05911d1 0x4bc131498d8b6a 0x2e424384329323 0xf161e28ce88173) (w 0x306a219c4db1921 0x15c42f144878496 0x231630a88c48bc7 0x31e240bc631102d)))))) (q (q (q (q (q (w 0x18e434e49a58c4a 0x15e62bc8d349353 0x24624dec63f1a41 0x18744b049198c42) (w 0x272e3108af492c3 0x2202123c621048d 0x13145b448818b0e 0x23de30f88f693a3)) (q (w 0x1c0a4f0c6211821 0x185433647038d46 0x27be311851e93d3 0x3572002c0050761) (w 0x185c0ca43b18796 0x27f650c8c94832b 0x336a509c55f190d 0x18945ab4a278246))) (q (q (w 0x6562b781949457 0x24f24fec61f13f9 0xf6c2a6493d862e 0x22a602d88a8946b) (w 0x128c1d54a4187f2 0x318c18743ab8ca6 0x182c1464a438d02 0x19c1c64a478bfe)) (q (w 0x29660e685d694af 0x15fc1bd8a4106f9 0x293652688529483 0xe2252dcd3f0b81) (w 0x2bfa530c10717f2 0x8bc2d64a6989b2 0x18b4160894294e7 0x250e671894a8583)))) (q (q (q (w 0x1bc253bc1c10dd5 0x142253cc21b041e 0x15743cb45099162 0x1fda53ecc6b0f2a) (w 0x1e4a541c7930ad6 0x15ec38c4a898afa 0x2a2e2be87888e33 0x2a3e300860f050d)) (q (w 0x154c19f83770e09 0xc2ac863d0302 0xd8c00743778a16 0x35c19f8bf6952b) (w 0x20042ae88049537 0x215e42b87f69543 0x35c2a9860f0519 0x18f445c8457067e))) (q (q (w 0x123410a428d897a 0x14de29b8454955b 0x24fa284c62d0a11 0x2a6c1c5493f8ade) (w 0x56c015802f16ea 0x15645e681af03a2 0x24fc0be89f900f2 0x226254dc8390006)) (q (w 0x20e454d81f113e6 0x27da0f8c003127e 0x11e400181f105b2 0x183c12888dc83e3) (w 0x1e024f9c17d17ea 0x2ace0018a9b8ac6 0x15641bb89f30bb1 0x156428582090006))))) (q (q (q (q (w 0x2a6c41c81f10006 0xb643b941f18006 0x7c623c81f106ef 0x9b423cc5630fb1) (w 0x4d439f426d8af6 0x305c23984548e7f 0x274a55cc7170e36 0x194c33f4abd8ca6)) (q (w 0x1294256839e95df 0x2c0e448882e95eb 0x222c583c02b088d 0x8b443b4b0f866e) (w 0x78441048778616 0x9920f0c62b0ca2 0x173c6dc49119222 0x7d43584b118b26))) (q (q (w 0xa4415c8db90df2 0x1cf413085930b32 0x36ca15cc65d026a 0xcc429846f98266) (w 0x177258ec62b0b4e 0x56a596c1cb0386 0x2cd60d48cd503ba 0x2cde0be863d1879)) (q (w 0x222a5a6c21b1af9 0x1aba5a9c50b029e 0x1a3c2d885511032 0x18f425e828d0bd2) (w 0x1abe2548778851b 0xb2240ccb4d05f5 0x6ce6be88190366 0x12f40d983f51571)))) (q (q (q (w 0x2d3611f82648367 0x16c42ab860f17e9 0x18f422d884d067e 0xabc2d0826096af) (w 0x18963128cd28b43 0x39413f803f08b5 0x2e066b78b4e96cf 0x213a5c1c57b0ba9)) (q (w 0x3014678833f0b62 0x2e26198839e909f 0x161c146c17d0519 0x4d40978c0e974f) (w 0xe6c26f4bab847a 0xa7c16544df8732 0xa4012809a8597 0x15e2008056978f))) (q (q (w 0x131c5e9c42308ad 0x1ab436380c4898f 0x176c2cf8d68818b 0x1c7c6ac83f90bba) (w 0x1acc07089e68d8f 0x31400c826281c3 0x2fae2128d1097b7 0x115c22c84bb06a9)) (q (w 0x1af421280a70e22 0x66401b8061198a 0x30ac110864f0326 0x164c1f7868c80c3) (w 0x1e120c9c67f0a06 0x8943ab46bd85c2 0x39c29147118442 0x1d5e4e383088a47))))))) (q (q (q (q (q (q (w 0x1dd407586a50121 0x3240678393001e 0x18f458c40918d7a 0x2fb45ef800e97db) (w 0x2c2c5bd842b0c22 0x2e8426787ce97db 0x300e22b8bf98966 0x2dec20d8bed01ae)) (q (w 0x24635e84a90122 0x3245f6c0cf001d 0x65c11187649813 0x30461118d14981f) (w 0x40c0918055181d 0x1e4c5448c090202 0xa0c0ae817d030a 0x108c4f386c6981f))) (q (q (w 0x20a43ea4c1588ae 0x1ce43c98a89182a 0x2d5c22b817d0836 0x3c26782e70022) (w 0x35c07580e71812 0x2443fd87c7181e 0x1dca048c62b0d7a 0x2444f646bd85da)) (q (w 0x20a617687ce8e73 0xc22044c0890131 0xa9c3ba8b578d4a 0x1eba607c77313ba) (w 0x305e09388299052 0x2f439c8091181e 0x303c60b8100981f 0x1e72607c0910e72)))) (q (q (q (w 0x303c60dc7ad05da 0xf7c1cf4c0f8122 0x2d5c4144c298766 0x186c40f8265054e) (w 0x12a405e80f717f2 0x106c601482981ae 0x24439c882916f6 0x1ce660780d70952)) (q (w 0x31a44e38a0d082d 0x194c21483ab0d06 0x140c0d28bb3073e 0xb6c3cf887d0d4a) (w 0x12a439c87ad0f3a 0x1ce6048862b08a2 0x2fac29281ef0de1 0x1b6421280dd048a))) (q (q (w 0x72411e861b18da 0x294a292c84b13ba 0x8f429286d981ca 0xbb43db452585ca) (w 0x24604887390ff6 0x4d439cc9231415 0x21f605e8a109053 0x248e315873f0e9a)) (q (w 0x4d43a68c4f04c1 0x294e19d8bd6941b 0x3a601c1f10ef1 0x2446014c0f80de) (w 0x30be06484489807 0x274a61dc63907d1 0x14cc26f8249094a 0x137e328862b0c72))))) (q (q (q (q (w 0xc8613082410641 0x18ac25284290889 0x2d9c1748d72987b 0x314e11e8c7c989b) (w 0x112c30186110509 0x318e0718d6298af 0x25da43ec87d0e95 0x1d9a4bbc41b0bda)) (q (w 0x1eac3404c6b8806 0x1a0659a81a919aa 0x20844e983bd088d 0x1fda3d5c6510c56) (w 0x1e943c987f51456 0x2cd6188874a9457 0x1132638c6090889 0x9ba63bc5311aa2))) (q (q (w 0xbc5ee4c7981a2 0x3441258b391616 0x4dc18d851e98fb 0x147e3048830826f) (w 0x2c2c30889f10675 0x27c6254883101a2 0x12a43158b6114a5 0x20d42c98a2a94a7)) (q (w 0x1f1c3158b031042 0x180c5904a2b8ff6 0x20b405e85b1089a 0x8643db823d04ca) (w 0x22ac3ea858b068e 0x1fdc41a87f50c2e 0x271c11482a71606 0x294210cc62b105e)))) (q (q (q (w 0x28ac10c82490c06 0x20840f0839b077a 0x114432e89d30156 0x1f1c3fd86510c56) (w 0x29c453983068433 0x16d45088a409157 0x277412d8245017a 0xd1c11e81670db2)) (q (w 0x20242f68c849423 0x14cc58484b30b62 0x2c0c3fb8a110f6e 0x18ac3e3882f054e) (w 0x1f541958c3c9423 0xe7c214846f1422 0x2bd405588210b4e 0x2ae3c987fb0cba))) (q (q (w 0x31e2508c167184d 0x18ac50887a5058a 0xfa431a87f70c0a 0x2ac61d87b70f26) (w 0x2ae3e387fb1512 0x149c0bb8c090891 0xe7c1148429187a 0x208441785a7138e)) (q (w 0x1f1c3fd862b15ea 0xfac10140ab8156 0x271c17e85c90d32 0x1e4e61689288407) (w 0x2ea43ea83471a3a 0xc1c42e82a50216 0x38c13f815d0406 0x18141ce8651040e)))))) (q (q (q (q (q (w 0x8f41f486350fee 0x1fec3e38c3b0f6e 0x204609388109457 0x12a43158651130e) (w 0x12a406887aa94e7 0x12a44158ba09513 0xb2a415cbd90b4e 0x20cc2148baf1062)) (q (w 0xe7a165c62b0952 0x49c28183ab1766 0x2225d0c4a90c56 0x692044c00f00c6) (w 0x309e2548baf824e 0x320626c8bb109f5 0x171c0c183670aad 0x11e62bd847886cf))) (q (q (w 0x250c0bf8239034d 0x3c0928ce302b6 0x33c06480fb0c06 0x20cc3d58a090a06) (w 0x18ac328898703c2 0x113211cca890952 0x2ebc5d045c78c06 0x4a420b47ab8952)) (q (w 0x2ecc3048a529743 0x294e254862b130e 0x12a431589431065 0x1a4e26c86929287) (w 0x31d2643c5a7073d 0x37443274c7582ce 0xa445f58c91818a 0x8f436c84bd05d6)))) (q (q (q (w 0x325e091876c992b 0x112407f842b1601 0xa9c2c987389933 0x4d431586831042) (w 0x33b464c47398ca2 0x2ce66768b389933 0x185c4a4818d18cd 0x276c543870098cf)) (q (w 0xb944ac47018a0e 0x256611e86d917d6 0x1bf22e3c0bd0b8d 0x1d9c67680770246) (w 0x235c3e487b90fae 0xa9c41489591646 0x1dfa543c6fb097a 0x1dbc3b882a71052))) (q (q (w 0x326e50286fb0b26 0x20043cd89230f59 0x15340c1836c994f 0x60e52885910a9e) (w 0xe7c49789c70f2e 0x2a1a656c4510f16 0x2a1e25e84f30b9e 0xe7c5918a510f41)) (q (w 0x16c46568a05150e 0xa9c65384bd0d1e 0x181c30486410ca6 0x2084315867f0bfe) (w 0x271a661c6fb1936 0x248c3dc87c91342 0x271a4d0c2a712b2 0x1e7c1cf89eb0306))))) (q (q (q (q (w 0x32b466181191342 0x329c25e868f0b62 0x181c30486410ca6 0x208433f888d0bfe) (w 0x18ac2288a051936 0x111a0c1c6fb054e 0x16cc633488d81a2 0x36bc0c14c67936a)) (q (w 0x22c091801e8307 0xb1c4e38759145a 0x13cc3cf83ef0806 0x1a3c3b78a05150e) (w 0xa9c3048ca7097a 0x274c32086550ca2 0x1a3e37d862b0732 0x1a3c08c89a10ee1))) (q (q (w 0x281465384bd0ede 0x18242ff86fb054e 0xe644e986510c16 0x60e0c18daf0c56) (w 0x1a3e516808b003d 0x207e505810f103d 0xb1c15f868f138d 0xfbc2018759058f)) (q (w 0x207c1638c6a8d1f 0xfbc3ba839f0d1e 0x12fc27884ef0232 0x12b43b78daf054e) (w 0x60e0c1848d094a 0x1cfa347c12310ed 0x1eb243bc62b10fa 0x1824305887718f2)))) (q (q (q (w 0x1a1434188010b26 0x290a43ec62b105e 0x1e1408c862b0ca2 0x12b424684bf09e2) (w 0x1dd437d876f10fa 0x235c347876690fb 0x1a3c3ac49a1897a 0x164c4d0887711ae)) (q (w 0x12f437d86090d0a 0xc2243bc62b0d06 0x31e443b89a18232 0x1dbc31586830c16) (w 0x13c243bc18310fa 0x21dc24684bd1342 0x60e3ba818310fa 0x1dc20d89ad0711))) (q (q (w 0x274c1de887794a2 0x1c4432888210f1a 0xbec315879b1646 0x1e2243ec4f307de) (w 0xe8431c871b03d2 0x12ec25a89d30d2e 0x21f410d86510966 0xbec31582210f36)) (q (w 0x60c08f8183054e 0x1c6a43ec183155a 0xbec40c85d1194a 0x12f42798caf0982) (w 0xa9c43e811f0ba3 0x2ab434148198306 0x19443c2487d8ca2 0x18ac278848d0d06))))))))) (q (q (q (q (q (q (q (q (w 0x1c2a4d6c11f097e 0x6cc55c82bb0dc6 0x108c45c8457007a 0xbd4591892f18b2) (w 0x1304341864105b6 0x13c42798caf091a 0x7c432e85d105be 0x12f416a876f0c56)) (q (w 0x206408f86fb135a 0x4cc06241838306 0x8f44ee82630db2 0xa9c0f8861b17d6) (w 0xe7c61d87730ee2 0x7c432e8c5908de 0x13cc1fa8caf09e2 0x1f020d9c8210b4e))) (q (q (w 0x2c8c0d982c5174a 0x36bc3b841b38f0a 0x1dbc25f81b28ba3 0x3120d9cc450306) (w 0x4cc25f870b97d6 0x8f44ee82630db2 0x206630d82a703e2 0x1dd408c892d0ee5)) (q (w 0x6cc3c285d11032 0x13ac63141b38ede 0x81431a85dd0f02 0x30ec3b9830b07d2) (w 0x1a0c429859315ea 0x1dd408c862b0ca2 0x12343b78afb0afa 0x6cc31586510d06)))) (q (q (q (w 0xcac63886828367 0x2c8c27887dd091a 0x1e12275c62b097e 0xb1c1cf41b38366) (w 0x11bc19588770246 0x19743aa8c590eee 0xfbc65784f103e2 0x235c59184f30982)) (q (w 0x8b462842c7897a 0x6060c08c608ba3 0x17464e385d10335 0xb1a40cc6411531) (w 0xb1e0c181b30ba2 0x30f41c486bb001d 0x1dc5d4887719da 0x21de3e085d18656))) (q (q (w 0x26b649785e90e59 0x1dd243bc8770eb9 0x106c58f42c7858e 0x27e04f892e9487) (w 0x1492543ccfb18f1 0x12f42be8959192a 0x1a3c3af45258c36 0x18ac341860916aa)) (q (w 0x2c8c27888d7091a 0xb1c0d984bd0306 0x1a3e0c28bf48367 0x268246bc367073d) (w 0x6ce3ba81b3058e 0x1742163c6bb0711 0x13cc3c6848d07de 0x1c4425f8b2309e2))))) (q (q (q (q (w 0xa9c0d9818305f6 0x1aee15381b31472 0x1aea4acc15d1b0d 0x1e6a35dc1b3023e) (w 0x13c243ec62b10fa 0x164c24685d7185a 0x13ac32888530d06 0x21f408f82210c56)) (q (w 0x13ae35d81b30306 0x1a0c2858b6d15e9 0x158c38c865110da 0x18ac275855910e2) (w 0x6cc17086bb0306 0x24bc40c89b48307 0x163c1958c768367 0x19fc4a986070c12))) (q (q (w 0x18ac29a89b50b26 0x20a43048a9889d7 0x2e7a35dc62b1246 0x16cc2838163194a) (w 0x20662d98cce82c7 0x21320c1c1830ef9 0x16cc2ad872d08a6 0x6060c089c68e5b)) (q (w 0x7a617d821b03d1 0x36e4f380db01c1 0x3262070ccb9093d 0x1d3224fc4491486) (w 0xc8609a8a0b0642 0x2c4415c8c4f0e95 0x18ac27884f3091a 0x31402d87348e97)))) (q (q (q (w 0x115c14a8777014e 0xae405e8977093e 0xae609a862b03e2 0x1d5403b835b14c1) (w 0x352c1f784030eee 0xae42468af509de 0x1d2c08c881f0522 0x1dcc39687810302)) (q (w 0x185c0f8865d0a4a 0x144a0c0c6a10f0a 0x6043b8885905da 0x7c432e86a10f0a) (w 0x1dbc27281830eea 0x1a843c241818df6 0x1dfc25f81808573 0x16d41a6882c8303))) (q (q (w 0x127e26084f286b7 0x4d439e853f00c1 0x15dc11085d71182 0x276c55c8a3a80c3) (w 0x7d403082bb0262 0x1a1c01e85930bae 0xa9c148845508ae 0x13b462c8a390846)) (q (w 0x15dc0f8865d091a 0x18ac10a83fd0442 0x1aa45a486510d16 0x604272818305e6) (w 0x6045a483fb0ede 0x1841fa8b4880c3 0x26dc2eb40618302 0x1dfc25f80608263)))))) (q (q (q (q (q (w 0x2e94676867080c3 0x17443b641818656 0x100c43b86a10fba 0x13061f7848d1646) (w 0xe1c276c5830f01 0x2c8c49787770656 0x108c3248455067e 0xfbc260849f18b2)) (q (w 0x7c432e84f109e6 0x12fc272818300c2 0x127c25f8cae893f 0x14a433b8180893f) (w 0x1c64436832b0a16 0x30520c0c5590c56 0xdec02d845305ce 0x108c07083a91436))) (q (q (w 0x142c2c744c187fa 0x164c09685310a5a 0x266c2ee81990622 0x144e1b9822300ba) (w 0xf4c260810f08ad 0x19741fe84ef0f0a 0x1a843b7849f03e2 0x1a8465184e50306)) (q (w 0x1dd4272818308a2 0x106c52e837c8983 0x228a292c809068e 0x106c22b875501ae) (w 0x17a449745d196aa 0x160c19f87811172 0x1dc204838f0712 0x18ac2e8875515ea)))) (q (q (q (w 0x13b45b945d18656 0x16cc6768b55174a 0x88c27785db091a 0x1ddc19585d10806) (w 0x127c3b781190c56 0x13940c186a10f0a 0x1e1425e80610982 0x1dd427281830d42)) (q (w 0x60c2b18180893f 0x606030849f09ca 0xcfc0c1cb010711 0x33b45aa841b08aa) (w 0x13c4279848d07de 0x127e25f8ba90656 0x127c25f8b230eed 0x60408f80610c56))) (q (q (w 0x464103878480c3 0x27742e382488303 0x274c153839b077a 0x11443288821105e) (w 0x13c424687850c56 0x92603084e50302 0x81c20181230eb1 0x60427982490f5a)) (q (w 0xae403084e5008e 0x48c103424985da 0x325a15cc7bf0eb6 0x100c15c81fd09be) (w 0x226c68b42b989ca 0x100c03c8ced0eda 0x2c8c15c86a10fba 0x114427984f1091a))))) (q (q (q (q (w 0x606030818100c2 0x1cb43bb8ba70f01 0x1e040be8c608573 0x1dfa24fc09f0ee6) (w 0x18424f87730572 0x27720c0c2490302 0x324007424997b6 0x20c4380879e8573)) (q (w 0x106c2118cfd1a9a 0x116c01f82e905c6 0x32bc0718bf108ae 0x13cc1fa84f1091a) (w 0xb6459181810f92 0x3241c8800e893f 0x40a260c8990206 0x2dd43bb44df9132))) (q (q (w 0x384211845701ae 0x3c1c8877289db 0xfd427680cf0192 0x2c8c2788caf09e6) (w 0x1840f8865d093e 0x13b608f8774893f 0x13ba0c0c49f0302 0x1d242e083fd1702)) (q (w 0xd1c1a081710dca 0x116c01f81ef0846 0xbb40718bf108ae 0x184287818b0cba) (w 0x213c3c041718302 0x1dd44968785013e 0x2c8c08c81810ee6 0x2c8c08f806102e2)))) (q (q (q (w 0x1e42c4838e82e3 0x1ddc1f7849f8656 0x1026204839e8b83 0xcac24f840f187a) (w 0x13ca2e3c7770eaa 0x5c40c080610b82 0x170408e85c68b83 0x5c6030818102e2)) (q (w 0xdfc1bd80170649 0x60606b86f6802f 0x5c22e0c6070aad 0x183445d4171897e) (w 0x1c6c16481e88b8f 0x8f430d824883d3 0xb2638b86e28493 0x5c22e8c58903ed))) (q (q (w 0x2b1458146078ac6 0x2ecc5d884188ce3 0x1a8449f8479093e 0x18ac33882070246) (w 0x12fc0b8806109ca 0x19de17688048ce3 0x316c24f46e38f76 0xe2a37bc9f50fba)) (q (w 0x1e45d4832b152a 0x27dc3d8870196a6 0x15ec37b86e305da 0x19c40b8855900c2) (w 0x15ec3ee46e38c0e 0x19c465186e28def 0x1c043e0467188a2 0x15642b7857b0f92))))))) (q (q (q (q (q (q (w 0x181c33887cb0dc7 0x7a2338c17100c2 0xe7c25d84b50742 0xe2c61e83db09e6) (w 0x127c19582d707de 0x1ea449f847900f2 0x5c42ac80610f76 0x10ac61741e98ce2)) (q (w 0x33b41c68363001e 0x1c5e2ac89f900f2 0x1ec2396c2d90ce1 0x127c39687358af6) (w 0x13c41f7848d0e2e 0x5c4030862b09e6 0xedc1d985288e2f 0x7a425f87168e5b))) (q (q (w 0x8ac09541e98c0e 0x246c2848179035e 0x27e4115c0d100f2 0x156403084e5127e) (w 0x5c2284c2f302e2 0x9b6030850904da 0x15642aa8c8303ed 0x184284826d16a6)) (q (w 0x7a433881710ab2 0xe7c2e38a5083d3 0x127c61e838b07b6 0x9b6195862b00f2) (w 0x184284c93f08f2 0x27da2e3c1710ab2 0x81c4fa460785da 0x46403086e30c0e)))) (q (q (q (w 0x181e0b885c703d2 0x1c04338c57b0eed 0x156403085c70c0e 0x1564284460782e2) (w 0x7a408f86068a13 0x1f2c2b487c083d3 0x1c5e420885a8c0f 0x5f42ac86e300f2)) (q (w 0x15bc3e446e393f2 0x7a437180608e93 0x27d2371c1710b8e 0x3c0a389f3051a) (w 0x8ac03c89d9179a 0x156403084e50a46 0x5c44fc85c703d2 0xdb2115c6e305e6))) (q (q (w 0x30141f287010722 0x7a42e3822b19e2 0x114403081710ab2 0x2e5c47d89be80c3) (w 0x92c31580d117ba 0x7a6267809e82e3 0x1e6a115c0610ef9 0x1a943ca8a730d8a)) (q (w 0x1e6c259809e851b 0x49c5d7882b09fe 0x1e2c14686a50952 0xa3611587970f1a) (w 0x11441c8ca730f55 0x1b1439c87ce8b8f 0x12a42e387c90f3e 0xe443e046e3940a))))) (q (q (q (q (w 0x1b8e38c84510dc6 0x114437183910f95 0x2f5a146c28d0456 0xdec40483110836) (w 0x140c27f83ef0966 0x1b8e1a384a9024e 0x2bba380cc271055 0x2ecc2ea839f0b26)) (q (w 0x49c5d7850307de 0x18ac37187dd0b66 0x1d2e38084a90e32 0xb2e64082cb073d) (w 0x12a45ec81e10b4e 0x1d365fc809e83c3 0x1d6625481e10f9e 0x2e823a5c74b0f82))) (q (q (w 0x49c5d785031766 0xa343a587cb0952 0x7a43e0428d8456 0xa3435286ff0f96) (w 0x2192146c22b00c2 0xa3411584a90a3e 0x1ebc2d88b08851b 0x1b1467f8a130f9e)) (q (w 0x147c3ac87c88a3f 0xa343c587cb0f82 0x35c4d9428d8456 0x96c3d789290a8e) (w 0x1f2c3e085b3068e 0xa3435286ff0f16 0xa36115871900c2 0x1e6c2d88b090565)))) (q (q (q (w 0x1e343ca86c51426 0x17410642b3851a 0x140c27d84b30a4a 0x147e254862b14a6) (w 0xd6c15481630fb9 0x230409a86bb0e72 0x12a428f87a10fae 0x8ac38c82b3140a)) (q (w 0x34422742b3851a 0xace11582b30a3f 0xbcc0f082e10f35 0x64c153889e8d77) (w 0x1d2e11086511066 0x140c0c98bb304f5 0x64e254862b034a 0x329413dc1c112c5))) (q (q (w 0xf4c27589b5177a 0x8843a587850b66 0x143c254862b0cba 0x132c13d47598d76) (w 0x13ac4da8bbd194a 0x1d2c3ee85b30366 0x19743ac878d0442 0x143c25487190c56)) (q (w 0x6ce159828d0456 0x2714153889f0325 0x6cc35d822101a2 0xa3411587190566) (w 0x1e542ad879a8327 0x34cc05e86248367 0x252418885991616 0x141c09a8b2f026e)))))) (q (q (q (q (q (w 0xb8440087ad1182 0xa341a381b3140a 0x8ac38c81930d3e 0xd6c16a8162826f) (w 0x1f7411088bf026a 0x4dc3c687a10fae 0x1a7c1468719140a 0x1efa09bc22b0326)) (q (w 0x4dc4008cff18fa 0x64c34f83470366 0x31f43dc41638456 0xa340b182db0d8a) (w 0xa5a09bc1370456 0x150c652816385aa 0x319c2cc85970ab6 0x1f5c3ee85070b66))) (q (q (w 0xa3438c81370f1a 0x4de11581930d3e 0x26d42ed83a70de9 0x33240b7821b0dbe) (w 0xec16a82df05b6 0x16cc4948547194a 0x6ce1a3879b07a6 0xfbc0928be51011)) (q (w 0x32145de876d0bda 0x18345eb427b9772 0xdec2c983110a52 0x22a2159c62b0d1a) (w 0x17b421184251502 0x12cc40488150a4a 0x10043b6812509fa 0x16d415983ef07f2)))) (q (q (q (w 0xd1c254862b04f6 0xace0678b7284f7 0x1c640d982e104f5 0x24c0cc41b38d3e) (w 0x7340e5840505f6 0xec437a87410e52 0x32944da8bbd074e 0x1e343ee85b30442)) (q (w 0x1a7c09b850f0366 0x1c64030865d0326 0x24e146822b0b1e 0x12a4315869f0e95) (w 0x4dc1708804826f 0x24c38c828d0f2e 0x180c4a140938456 0x4de34f8a091512))) (q (q (w 0x1f220c9c6a50721 0x1e7a0d9c4510722 0x6cc39f85c70a3e 0x12a42b1844f017a) (w 0xa44190879e8367 0x32943d7829718fa 0x5a42ad8a2f1282 0x16cc63385990b2e)) (q (w 0x6cc35286ff0f92 0x158c1b9806103e2 0xcfc6038a5682d3 0x3241d5855b001e) (w 0x7c42288ced0bca 0x1d2c22784a90c56 0x113c05e862b0e7e 0x16342b1877f0952))))) (q (q (q (q (w 0x24c3b7822b02d2 0x30f4603838e8367 0x2cbc0cc831100aa 0x165c0b1427b826a) (w 0x156c4a08ca50b32 0x8843d689eb136a 0x1a7c0b889ec82c7 0x158c049827b02c6)) (q (w 0x1dbc110822b0d3e 0x1dbc0b481b30efe 0x58e2c680930456 0x5a61c78045070d) (w 0x1a1a0b8c70103c1 0xe7c2d38b1d02ae 0x19c603838906ba 0x18ac6768ba5001e))) (q (q (w 0x1834304832b187a 0x58c2548c690856 0x24e3c080930456 0x8bc17e85ad10a5) (w 0x194410384ad0d02 0x57437f87fb0432 0x162c3ea890b0d8a 0x1fd43e380930c56)) (q (w 0x13043db415780c2 0x18410c816385da 0x6cc0b186fe8367 0x58e03c8ced00c2) (w 0x9fc0ae82031155 0x6ce61d87b7047a 0x7bc664813b173d 0x250465282e706a2)))) (q (q (q (w 0x185c2d982ed0ab6 0xde40d941e18a0e 0x7843fd82071876 0x18ac1e387f50316) (w 0x2bd425680470f4a 0x78437f41b380c2 0x58c57a83c70366 0x1f1c02387a502ae)) (q (w 0x62c03088570fea 0xd6c0f041578126 0x64c3e787c90316 0xc4450f416388a2) (w 0x1e7c418888d0c22 0x4dc30b850702c6 0x24c22881930f92 0x55e49f81570952))) (q (q (w 0x55c17981370f09 0x4de0ab82e10456 0x18437f8a2b0155 0x49c0f68b568157) (w 0x1bfc05581710f9e 0x162413640ab80c2 0x12a434f82ca82af 0x58e5ec85a90b4e)) (q (w 0x4dc05582f30f0a 0x24c284822b0126 0x1840f487d48157 0x2ac09b809302ae) (w 0x78617680aa8367 0x26b20f4c6a50dc5 0x1a2c0f487af17f2 0x133c4d641e98952)))))))) (q (q (q (q (q (q (w 0x4dc0ab81e90f62 0x6cc05581e10126 0x6cc17080aa8367 0x1bd42cf89b48157) (w 0x5bc66486df0436 0xf4c49485470076 0xb542d98ca5068e 0x5c4373403b85be)) (q (w 0x1f020d9c0610dfe 0x1a2c3a687a10426 0x12a428480ab0366 0x24c09b81570456) (w 0x2dec0a68c248367 0x78631585e50f5a 0x9a40a68c251061 0xb6c01d41e98f42))) (q (q (w 0xbcc0b181e103d2 0x18ac0f881570366 0x12a428480ab0316 0xee04981370456) (w 0x86c15785f31369 0x2ae34f82388127 0xaea01dc03b0f01 0x1441b641379a56)) (q (w 0x1ce20abc54d0a9e 0x1f243cf80910e6e 0x18422881930f16 0x2814115803b0952) (w 0x49438882fa8367 0xa9c4c385030232 0x244328869f1066 0xec25480610c56)))) (q (q (q (w 0x2420d9c1b30456 0x18422881930156 0x64e0d9822b0076 0x311a0d9c0ab0455) (w 0x78630686030b0e 0x18428f82ed0dfd 0x18244328c7d0f5e 0x8ac0c984a91062)) (q (w 0x1efa0f6c2d903d3 0x147c34f81ed05c2 0x7a4115819318fa 0x1a1c510827283d3) (w 0x1d4446b88b083db 0x21920f6c32703da 0x1a941628a93171e 0x7b2101c4a90c56))) (q (q (w 0x1824308860d0852 0x18ac5bd8b0b0c06 0x2c6460b41ed8952 0xccc00780ab1662) (w 0x2c2c10186030c22 0x34441889f1150a 0x7a40c9822b0952 0x101c2e682a08157)) (q (w 0x7842a8838d1412 0x3c1b1817f00d2 0x161c0f680cb01a6 0x64c115803b0156) (w 0x6cc3c240ab83d2 0x32e05582f303d2 0x2ae06582e10155 0x32e0be863d1a51))))) (q (q (q (q (w 0x312055c89d0155 0x2ddc34340a7814e 0x31e4135860b0c22 0x9ca0c9c2c50c56) (w 0x5c20d9c6870a4e 0xec03080910e6e 0x149c34341718156 0xe7c1b388b100fa)) (q (w 0x10a41988337001e 0x180c30486110856 0x34441881931616 0x12a4285862b0cba) (w 0x2ac115817104b2 0xcdc298407d8076 0x1840b1809082e3 0x22c2030c0ab0076))) (q (q (w 0x2e240d9800f06ce 0x18442158429066e 0x20c458586030c12 0x12a4285862b01a2) (w 0x58e0aa81708123 0x1f4179809100c1 0xee11580ab0076 0x1bca030c1fb0355)) (q (w 0xf942e5407d8d62 0x291c23681ff0a96 0x18e434b86990c12 0x15c418b8ace8123) (w 0x5c607788468157 0x18240c9c4d708c5 0x27ba0d9c63f1276 0x350414141e1862e)))) (q (q (q (w 0x7b60388d8c83d3 0x118a101c49713d1 0x10bc58b4213884e 0x8ae2fd84628433) (w 0x358211cc64d0cd5 0x164c4e5426982be 0x1acc6d180c484f7 0x111c1598444851b)) (q (w 0xa8600c872a852f 0x1152159c57f1995 0xaee1e683cb0bda 0xb2e2ca85730bad) (w 0xc21a8c0b31735 0x6ec0f181dd103a 0x16b41c18385001e 0x17d43148463171a))) (q (q (w 0x2cc1a886830d0a 0xe6c1ce841686a3 0xd6c634898686b7 0x18ac21484a30ca6) (w 0xa7c40e810286b7 0x11942fa83850d06 0x10b45d6835108ce 0x128c27d86530736)) (q (w 0xd460f8877a853f 0x2e341b7429f853e 0xe74092841686cf 0x128c27f84fb0736) (w 0x1de214fc29f06f3 0x13ec1bc841306b6 0x2e8214fc29f0946 0xa7a1adc39b073a)))))) (q (q (q (q (q (w 0xe0e352837989a2 0x9721c2c5f51a61 0x160c0ec425d89a6 0x16cc6a687ef0fda) (w 0x176c2ee85bb0b72 0x140c1f7835b05ce 0x9743f984a308de 0x7f43c882230ca6)) (q (w 0xe0c09487630d4a 0x1a940fe87910afa 0x1f920ecc1270706 0xec3f48c03135a) (w 0x7f43c7857d03e2 0x7c401d829f0966 0x219c272812703b2 0x1a94329825d0946))) (q (q (w 0xd6e1ac846283b3 0xd6a1c1c3171519 0x16c44c1435b89aa 0x135457f4387867e) (w 0x26e4077877a8723 0x49c3528309138e 0x1e421d5c6af03e2 0x6941cf43b18afa)) (q (w 0x1a944ab83ab079b 0x138a1d5c12703b2 0x265c4e389b901de 0x13fc0d28503082e) (w 0x49c49681d90d4a 0x144a0ecc1290756 0x25a418b87ed0c52 0x1d8c3e9840100ba)))) (q (q (q (w 0xeac0f887910762 0x49c35281fd0252 0x300c49a87e48763 0x1f443c789c30ec2) (w 0x1f7a202c1f10fd2 0x4a453d84050762 0x76425486a503fa 0x1394093892d0756)) (q (w 0x4044b28b0c8763 0x4a453d83b101de 0xeac0ec84a903fa 0x155a094c6a5024e) (w 0x76631d84630c1a 0x19da0fec3db073d 0xbb43cd43ab98a6 0x88c41d43ab8756))) (q (q (w 0x1eec3c4875b0b66 0x1ea21d5c3ab0f7e 0x1e743d687871032 0xfbc09489790756) (w 0x14040fe846501ae 0x12ac25181270d4a 0xeac3528a448757 0xec626a84748757)) (q (w 0x30443ad43ab8756 0x1eb2202c7b10f12 0x1564202890705da 0x3b40ec818702ba) (w 0x11941ef860d01ae 0xd94349850108c6 0xeac31d847509aa 0x76609381290d4a))))) (q (q (w 0x33dc3f18aa912dd 0xecc02e89c30afe 0x1e3c3b087a3076e 0x69466b87d1073e) (w 0x1a9409384ff09a2 0xecc4b7877e8757 0x1dbc1cf8a0b076e 0x8f43138263025a)) (q (w 0x265c20b43b3854e 0x335c35281a50766 0x1a9409384ff09a2 0x306c09487730756) (w 0x4a40ec84ff09ae 0x10440ecc6a5024e 0x13440d28cd7073e 0xece352812709fe)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,10847144930335655264275),(3,76775866388575340004229286),(6,116560313360519),(11,802216581217963559589350285382),(15,62871669684270893737582734),(22,604184865318429938479321612437),(26,1031427681043259561),(29,16980287575),(35,1008923427472842921),(36,13825794191),(43,468414498118705159),(48,72241877799447149084442760),(54,8560081976655388745861),(62,167679415926828),(67,3837341644433029382212),(68,53199193144125696490176644),(72,9445881505704490492054),(73,38387674881296076217139245),(74,77380661420849020725223623),(79,572013783833829449),(83,378315014492176388),(84,7121294493398921978023),(85,563005485268770889),(87,108312298430598),(91,100067639189659),(92,117661972979867),(93,118209647952019),(97,1153027619627016352),(98,378313914779222020),(101,127005875413161),(109,1787980734951661572),(112,4575211414528975290444),(136,140754602934383),(138,623991905946860888497117528197),(144,6752183940747769995358),(148,139103321989303),(152,77078245480477026035761200),(155,2515306024377719334462786107768878),(161,3320765255823787409452),(171,609138438975003871660595593416),(176,9076667382909313130665),(177,73753182891143744342892677),(180,1044949476249731207),(181,468430992672481327),(184,1040449725517078711),(185,9408978994412616229012),(187,792729753027379335),(192,91819354808370),(193,7674750867053080625284),(195,609136625549358428175966994566),(199,1572919),(201,9408947486809692717254),(202,815232904803950684),(205,9664471073),(206,77077544414117043620905126),(210,1153045214430617760),(217,9408852905718818807991),(218,468430991464464431),(219,4575080794195117850668),(231,31435023117832311015792677),(234,66800826099900788803485832),(236,5132006767729136162981970598756496),(240,3837377684775725768740),(244,8486430125394151006358),(246,117111478468741),(248,16979255381),(251,9335097462316812542088),(254,119860794851527),(257,563017030140862524),(259,1148557006153785504),(260,9335097462319832473769),(262,15100813328),(265,1108007568553976006),(266,53332488675393),(268,609136020865038153478327918729),(271,8560320667435773526149),(277,1108020213407473862),(283,9445809432164379656336),(284,309521886338893306866669404206),(289,135802303979668),(290,47832447107091),(291,563009333223759925),(292,3099323250600973582342),(299,109960827248721),(301,4058752127206894788649),(302,9445881521098324664503),(304,32988905898004),(307,5922750836580945777829956307550212),(308,17531453724441157293981700),(309,103366241058964),(310,9335097462318960287913),(314,135252212621462),(316,74357498236005667501957255),(317,1067421839351357493),(321,12282282134),(325,51682885672982),(326,37782363308647188701167620),(329,554006529867948068),(330,3837314625581896466439),(331,604184865318402917431044898984),(333,1324114368224616454),(335,1153060607929073883),(336,30225285519868054475153429),(337,9076897086833086128283),(341,138550679928897),(345,495449290224042025),(347,9003051565391419875492),(348,117107988676740),(349,3837386685927398170694),(352,1139536062601142440),(355,65894131933376791251583111),(356,2679079),(357,563010433339228201),(360,1112515015532159109),(376,382836208453361669),(380,1040457421158785193),(394,287233524912201913119432843296),(398,4612208486565724725284),(400,2109620688057955812204622354128902),(401,9408852893623049855136),(424,16980295765),(429,9076811512392852299977),(435,609136020754357694537387278535),(442,27203967239142594794635270),(443,1491009),(444,1153060607929049303),(449,35062833733975160203681865),(450,16443170982),(451,609136927596228781012104896583),(456,9445746393866841956512),(457,15100813376),(458,468396903785209861),(459,224306412503116),(466,572024779621326918),(469,344403144324033666884568735579647205572692),(470,140200014692404),(472,1139534415749947607),(473,5132006769240404172011744016105640),(482,15905980557),(486,9445746396616359248032),(489,69824827482185),(491,968384434159108228),(492,68726255534148),(500,1153061709319946447),(511,3837359656632179826705),(516,981899631423725713),(537,1148538315932745878),(544,50583239688212),(547,120960574849172),(562,122060220711062),(565,1013428127551529110),(570,139103322218702),(571,9297839136966555172918),(572,15436677225),(579,125906363785349),(585,2069021206831636285093404989341700),(590,554659404806737431020709216392),(591,1031441426616492201),(611,69825095983126),(623,100615247167620),(628,633902377621486702610177392800),(630,12885696545),(635,12483657775),(649,604183956373012938784044818449),(650,69824827531319),(653,563003285440184340),(656,3209981195393813356548),(657,127005875314835),(662,1062977070777794724),(665,1148557008100139191),(667,4095650118955552137298),(669,8449514115399096279176),(670,99517815898244),(680,1071984270166769830),(682,125906229469331),(690,56631426146377),(700,3800484189480675614761),(720,292763115857379348),(725,73753035317191154129543332),(734,11141300278),(735,6752080344761731047497),(736,9261373541367915528358),(742,139654017433777),(744,9335083936124767641736),(745,8523427179288220205191),(748,9371986446864738533545),(752,127005875314838),(753,55530907869257),(761,4280135550448905371693),(771,1035937878343753792),(786,454892702778335252),(806,4612176960270029504558),(807,468400752277233669),(813,74357940935341590908985522),(815,563000536661114948),(816,117660966109317),(818,9408965508355497582775),(824,1638505),(836,1148536116574019782),(839,127005875388551),(844,140754603065566),(845,1008928926910283980),(854,213856219611140),(856,213858904293420),(857,218254266122244),(858,4612100396326712680468),(859,222652312633348),(860,224851335888900),(862,1491071),(863,2400521),(864,70126184003803232857030790),(865,1044962118283944007),(867,980486898346122076380306292777),(868,77077839584549018143350918),(869,1062975419631083653),(870,3136216737647807332357),(871,1112516666678870180),(873,4575080794195117850661),(874,3252517),(875,12953329760),(876,391843407506776071),(877,3350821),(878,26575642668),(880,3252519),(882,3350823),(884,9076694401208206639236),(885,217707194990636),(886,213861052039244),(887,222105241501740),(888,224854020571180),(890,216060075294796),(891,139651399532649),(892,5963285945831363350983996258435077),(893,15302197353),(894,100616052473988),(895,1157564200911634496),(897,140202833617084),(898,127005875339414),(900,3252549),(901,28412966872745217745797124),(902,1328615222764298316),(903,255033179546521786635035754500),(906,3252551),(907,70126220802705890685010056),(908,13423149161),(909,222657145061452),(910,218259904036963),(911,217709342736460),(912,224307217989731),(913,4612208489865736052791),(914,9408884439711296618662),(915,9408879935013365555335),(918,9003056068993060839629),(919,495453140528185395),(920,563003285574426644),(921,14429905074),(922,109963377451062),(925,1044935730206638215),(926,3984965149811403989012),(928,37480722248671019093557292),(930,567040920524285335530618921010),(931,131407076245671),(932,125357211328576),(935,959377234770149510),(937,138542827675701),(939,1153060605781196960),(969,633902372972501823684086382614),(979,4501446953483360460853),(1028,463922444504809545),(1029,463924093772251215),(1030,126456051867702),(1031,4612208495363965493316),(1032,1148541614803255489),(1033,3837386676579804168214),(1034,463922444504735766),(1035,8560320698774204096645),(1037,1153061708313116883),(1040,9445881522748330311893),(1041,1376361),(1042,1148539965200285846),(1043,572025879938170940),(1046,495453140528439366),(1048,120960574963893),(1050,1148557007965921461),(1051,9408852909568585900192),(1052,11275001941),(1053,60480052396080),(1054,64987179143083960426365063),(1055,35062686146501874832449572),(1056,127006143864998),(1057,73753182891143743537709225),(1058,74357498236005668642955430),(1060,69827377872990),(1061,30240126828564),(1064,9003024534998502449353),(1065,9445881522748867313852),(1066,8302003219252859027591),(1067,1035953273654026336),(1068,9999908916),(1070,106115355779241),(1071,30240126607365),(1072,990909029768831124),(1073,3320765255823988736044),(1076,120960709206197),(1077,140200014921878),(1078,126455112343654),(1079,108307734503444),(1081,135252212367507),(1082,287220224957064504800886964228),(1084,1044947826982305928),(1085,9076622334266440728708),(1087,4280113056093489889316),(1088,8523301091694270054569),(1089,116010759012502),(1090,9335052421375286984858),(1091,1148518522240155798),(1092,522464290582978580),(1093,8560320698775009263749),(1095,572014334193713222),(1096,1148557008704118973),(1097,563005482785480745),(1098,968374537145335958),(1099,100615448477828),(1100,12282159236),(1102,1867881),(1104,10738630665),(1105,110511657238673),(1106,35738154696721),(1107,9445881522749001547998),(1110,76171329691790631067287748),(1111,9298226493818341236872),(1112,139100905971886),(1113,522450545815232548),(1114,30226466255621554296102916),(1115,37783211994028203464687652),(1117,76473561146694288360972489),(1118,75566866777478066511241399),(1119,3837377660034230853670),(1121,1148518521837527190),(1122,69827377856604),(1123,76473634987712128990462130),(1124,743157713747722260),(1125,8412616123095850721344),(1126,1026920778988101686),(1127,53332488560672),(1128,140204578291884),(1129,562985691106377760),(1130,563017031415767085),(1132,454914145604223049),(1133,9003051565391755419781),(1134,77077581330138582339649705),(1135,1143967637505220663),(1136,1107986125325435030),(1137,68727664844860),(1138,6912925781),(1139,1040433780048076967),(1140,436889300727308296),(1141,554006529867948052),(1142,468427692459999300),(1143,4612208495363965493268),(1144,4612172464368527114300),(1145,106115557138606),(1146,563013731270418492),(1147,563003285440069692),(1148,454910296977907782),(1149,1098977826827509908),(1150,117112082825397),(1151,8560329707621518287023),(1152,4280081520999218651204),(1153,122602056810528),(1154,1153061709319946478),(1155,30240126844950),(1156,1098995421160382485),(1158,68727664844892),(1159,563013731270230067),(1160,74355690090234391747272724),(1161,1031445275242299525),(1162,8523260544995784310824),(1163,1108007568553975958),(1164,68727664451629),(1165,110512261300372),(1166,819734301381148721),(1167,120960574455877),(1168,1098996520874180756),(1170,8560329705973257527462),(1171,495453140528291910),(1172,4058752127208035762198),(1173,1153027619626942609),(1174,1148557006153900192),(1175,69827176489054),(1176,8781695141206782714022),(1177,9076811512392852299974),(1179,1040455223679312073),(1180,118210789040275),(1181,9408965501208202059959),(1182,454910297112125460),(1183,15436906601),(1184,495453140528439334),(1186,1107994922022486151),(1187,99515734925349),(1189,9445881522749001482414),(1190,11208491143),(1191,14430134455),(1192,1098977826827403397),(1194,9445746396615486808224),(1195,9445872500153832251552),(1196,752170963739402334),(1197,8560329705973257527465),(1198,9076870067985174544455),(1199,9076838540034976899143),(1200,563007134804508708),(1202,10738647173),(1203,117107921231941),(1204,468414497984487432),(1205,1153027619224346784),(1206,127005875388591),(1208,69827377725500),(1209,27203708975707367282163756),(1210,140200014921894),(1212,126457260343401),(1213,16913170549),(1214,463918595878494230),(1215,140202833862860),(1216,69827377815646),(1218,75566055071195379099189394),(1220,9445881510651151900838),(1221,436889300727308295),(1222,4095641104608263618604),(1223,124806717800596),(1224,4279914870218672152617),(1225,118211795779765),(1226,9445881521099733606575),(1227,9445872500153832145056),(1228,1148541614467629206),(1230,140750441676861),(1231,59378527240209),(1233,1135012671898640556),(1234,454892702778163205),(1235,1108016912255041711),(1236,1148555359906676919),(1237,59380607868999),(1238,6752080345311889571927),(1239,1148541614467727510),(1240,117659959222405),(1242,69826236964912),(1245,56631627399206),(1246,999917327058518166),(1247,7859218307238809895077),(1248,959377233696587923),(1249,954842291477291049),(1251,139101174472878),(1252,138551150149807),(1253,563017030878896181),(1254,9002970490149545255045),(1255,864770297587703849),(1256,8523620369),(1258,1153060605781254304),(1259,963869838073323654),(1262,32989040254996),(1263,1031423831812767891),(1264,563000534513369133),(1265,19275915559573569869821912760382242852),(1266,1153061709319946462),(1267,14647138180724011745284),(1268,68727664771132),(1270,17047142465),(1273,9408884439711296618665),(1274,139653278580841),(1275,125356540239926),(1276,15302459497),(1277,138553766936681),(1278,2535548814156867580247910194921476),(1279,16913301621),(1280,990909028157669508),(1281,109963377180737),(1283,5192923331761572835450359744471250),(1285,454896551270432809),(1286,66498778860209895488528425),(1287,968391031162069127),(1288,463918594066391081),(1290,14315051745353585434628),(1291,4612172464368527310884),(1292,3136320334185749331972),(1293,468427692459982856),(1294,53332018831392),(1297,130307430523045),(1298,9076766473646993752159),(1299,7121280977100065587333),(1300,31131979875570177766735876),(1302,106115355779217),(1304,224306882363473),(1305,495453140394049613),(1306,74357719601440902302277839),(1307,53332488708128),(1308,35738154770464),(1310,53332421550112),(1311,522470889196527684),(1312,222852783818390858872406556678),(1314,1153061709319749847),(1316,1026918033095172228),(1317,3837386691973973729321),(1318,77380661434362020106969276),(1319,1148536116574019785),(1321,77380587534781988608811208),(1322,1148557009710989505),(1324,495453137709432877),(1325,38085258954455229361668140),(1327,69827377799228),(1329,4612154448320481894436),(1330,53331683303456),(1331,1837521980321554464),(1332,9445881507353221210272),(1333,563013731270271035),(1334,1148555359906676951),(1335,468430992672415785),(1336,9408979022453853921468),(1338,1040453574143418569),(1339,217714912608302),(1340,224854490431537),(1342,126459139391593),(1343,37783211994028203464949828),(1344,468430992672219143),(1345,1035951070872674400),(1347,1098995420221636789),(1349,100066833276982),(1351,15235211414),(1352,4280113054993441464356),(1355,8781695141208057897161),(1357,1884265),(1358,3837359659931050491912),(1359,108312969494662),(1360,1144040764491153513),(1361,77078319285472674971369664),(1362,1040449725718405270),(1363,118209782390934),(1365,76171329655755785862004884),(1367,179776191578188),(1368,68725584339004),(1369,15435751509),(1370,1148553160883462366),(1371,968389382095954055),(1373,3837386668332527419400),(1374,77380587606841232384024780),(1375,67103315764164038528655398),(1376,73752887671172173986431108),(1377,68725651431484),(1379,9408965512753544028359),(1380,1130537659036631188),(1381,9297978721614351212598),(1382,4501528025423478710295),(1384,981902929958609095),(1385,117110136283270),(1386,968391031363379333),(1387,563013732344234075),(1388,70126110207819738898301060),(1389,70125962606845551457730696),(1390,1044949476249747589),(1391,70126110207823587592184006),(1392,9002970490152766840979),(1393,7674750867053080666247),(1394,1040453574142902404),(1395,139654017458350),(1396,3837359659931050475552),(1397,53331616145440),(1398,463901001544548359),(1400,140202431144134),(1401,5922750837791199965689772211765252),(1402,139103053717710),(1403,1076486768202145926),(1404,1076488417469587590),(1405,53332488675360),(1406,12282282007),(1408,110510717608068),(1410,110513066606725),(1411,990909029164556421),(1415,8560320698775479427205),(1417,118209782218900),(1418,3837377677628094857224),(1420,1107986125593673863),(1421,1108007568553951415),(1424,1148557009711120577),(1425,53332622778400),(1426,118209782030471),(1427,4612154448320481591313),(1428,1842018980395655174),(1429,53332153114679),(1430,57179973722149),(1432,10738630791),(1433,1157533419083047045),(1434,7268503610982702424105),(1435,574474002033391393988452622470),(1436,68916889244803528991875240),(1437,73752887527039391577047172),(1438,69825498521632),(1439,53332488675408),(1440,959370086871089300),(1441,572025878663045180),(1442,53332622934089),(1443,53332153073696),(1444,53332153073729),(1445,1108003720128938134),(1446,522450546083667988),(1447,307042379040186887255003611212),(1448,1098999269787607236),(1449,8560329707623531487365),(1452,563003285842878496),(1453,4612208486566060204064),(1454,75566940623003906559590578),(1455,563005483121025065),(1456,1098999269653364869),(1457,9002898420463094104198),(1458,66498779337639292866560134),(1459,423386197420032007),(1460,6510329873),(1461,43985364631620),(1462,9408884439714182586569),(1463,1031427680908943508),(1464,1040449725517054102),(1466,110512261218452),(1468,1031441426750709908),(1469,1139534415078768788),(1470,9445746397715132317841),(1471,1108003719927685270),(1473,60480387940425),(1474,1098995421161300116),(1475,1148544913002610895),(1476,1031444175731146949),(1477,1013427027905642644),(1478,1108007568553951367),(1480,1108003719927357575),(1481,562982942461566996),(1482,122060220211335),(1484,1139528917520589001),(1486,8560329692229227577479),(1489,1031445275242733716),(1490,1031445275242733749),(1492,125908377215123),(1493,1764713253186938012756388855562244),(1495,1153045214430617793),(1496,140754602827983),(1497,1153060607123661005),(1498,936859236700815493),(1499,1153045214564843713),(1500,495453138514878481),(1501,1108007568822427783),(1502,495453138984640553),(1503,127008023060627),(1504,1062977070777794597),(1505,7933032307332180639879),(1506,609136020754357694537387278470),(1507,7674732831760427630725),(1508,4612208489316181753924),(1509,1108007568822427798),(1511,110511657238663),(1512,110513200824455),(1513,51683154124822),(1514,752158319288533062),(1518,117110136520868),(1519,13221675141),(1520,1144037465621381325),(1521,122060220833975),(1523,1031424932129833108),(1524,70126110207819738898407560),(1525,51682885427219),(1526,117107988775046),(1527,1031424932129874068),(1528,423386197419933718),(1529,12147925126),(1530,127005875388582),(1531,47834460635158),(1533,9408911461862038323398),(1534,589329584920792348176835461254),(1535,1837528577726980174),(1536,4685878361574743662636),(1537,9372085527155850346583),(1539,123709689569481),(1540,14295408774),(1541,53332622778385),(1542,1148541614467629239),(1543,92918531563654),(1545,16040902799),(1548,53332153016352),(1550,563007134804705316),(1551,77078245480485820719317014),(1552,968374535937245319),(1553,1139534415213011125),(1554,1098994319703179412),(1555,9445872500154369171649),(1556,131406270963909),(1557,76473782561597640269111313),(1560,9261373532570748764310),(1561,77078097870495646521802902),(1562,140752589430960),(1563,563003286044188745),(1564,1031430430090764457),(1565,1153061709319626935),(1567,761196308023378055),(1568,824251651279978631),(1569,92919471177861),(1572,468400202521559076),(1573,135252481073318),(1574,2069038538596132681390505773563943),(1577,463901001746030614),(1578,53332153016385),(1579,9002970482455312908436),(1582,1148557009173881015),(1583,8523220012053610348631),(1585,463922444504588329),(1586,122602056654880),(1588,1031445275242807497),(1589,1026899886589354065),(1590,454893802491289620),(1591,1837521980522930254),(1593,32988906012692),(1594,35062686155517868301000745),(1597,9408979023553500029150),(1599,1153060606586691772),(1602,4058752127208774099017),(1603,1139541013222342862),(1604,40545916528959928319303275651009159238),(1605,77078356151936474907336882),(1606,118207634522244),(1607,121502545084448),(1608,168797335660611563254209177688466352390150),(1609,572025878461669447),(1614,118209648001171),(1615,123708011348104),(1616,8818336396986193051784),(1617,139652338819167),(1618,69826371084375),(1620,38386900045993434027507756),(1621,959376683940782227),(1623,53332622811168),(1624,240187571441019956135555612716),(1625,1044935730676441223),(1626,30829305680793252013326340),(1627,1035953270835454006),(1629,1144037465621504206),(1630,3837386691974174916615),(1631,51682885648391),(1632,963880277930328145),(1636,17531416839961858464342022),(1637,495453140125556784),(1638,92919471194247),(1639,4058752127205888040982),(1640,122060220588179),(1643,1153045214430625985),(1644,2353007120167293719528285115924486),(1646,572024230133956687),(1654,120960574890117),(1655,124807187751066),(1657,4612208489316181753876),(1658,963883583378350217),(1660,73753182900152593737392292),(1664,1108003718115508390),(1666,10738622600),(1667,53332488618001),(1669,1013427027099844741),(1670,1013427027637182597),(1671,117108726890629),(1673,1148557009174192321),(1676,118211795378312),(1677,118209782218888),(1678,51682885550135),(1679,1139534415213011077),(1681,53332622778433),(1686,14429905062),(1687,1842007985816510510),(1694,35738154827793),(1696,1035941177416278183),(1698,563006585048571945),(1699,572025879938302012),(1700,140204175712406),(1703,87970997739655),(1705,563003286044237904),(1706,563013729055580196),(1715,563013732343963701),(1717,563006585048834121),(1718,60480119504941),(1720,27203708975713964821717036),(1721,30829748429675369062522886),(1724,4612235521360984342605),(1725,20771662175346294429489467143334772780),(1728,563017029469773901),(1729,990909025943101573),(1731,572014334193680422),(1732,51682885427238),(1733,468430991934283783),(1734,117108055801989),(1735,905332389907071057),(1736,468418345805676589),(1737,14647097629632178044934),(1740,57180980633648),(1744,1148557009711014110),(1774,1572991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeca202c411073d 0x102c23a43b3886a 0x101e1d9843503b2 0xecc20383b10a01) (w 0x7621d8c1270d4a 0x12a423a84d516fa 0x105a0ecc1270d4a 0x134420283ab1766)) (q (w 0x76466b84ff034a 0x275409386a50762 0xc320ecc6a5024e 0x49c0ec86a50452) (w 0x1a944e389968757 0xde41d5839f024e 0x17d411543ab8d4a 0x49c35287568457))) (q (q (w 0x8a44b581a68763 0xec40378c430056 0x119407680e9001e 0xeac26a850107b6) (w 0x766352812703b2 0xe441bc8957073d 0x766352812703b2 0x19ca0c9c6370325)) (q (w 0x13821bcc66f0bbe 0xe4623284690906 0xeae2e1836517f5 0xec62ce859519b1) (w 0xece42486c308a9 0x3682046c3eb0119 0x2642202c63709ae 0x2b3422b4407856a)))) (q (q (q (w 0x193437584730e3a 0x24bc17285b903ea 0x167432186151092 0x132c2388c008817) (w 0x102e2ce83af0816 0x10463da81f10f65 0x144a209c0030f89 0x1d0c2d2444f8802)) (q (w 0xfec519446f8de2 0x128e4c685d488e7 0x4b42f5827b0a59 0x9ee158826104ca) (w 0x5f40d6873b181d 0x136c1cf44ab8a46 0xea404344c189ba 0x111c2468378810f))) (q (q (w 0x2d0a265c3110a32 0xfb461944e18562 0x364a1f6c63707ce 0x108421e44e3817e) (w 0x13bc08984f489d7 0x13f61ed836e89f7 0x2602284c4a712a9 0x2bf4494451f899e)) (q (w 0x130c27745258b66 0x1a8c26b85008a4f 0x155e31f8d008a9b 0x203a03ec07d044d) (w 0x11b2113c3130b36 0xd4a2adc69d15f2 0x124456b4353955e 0x125c30a88ee8ae7))))) (q (q (q (q (w 0x167e26b89168b2f 0x89a2d2c59b0cd1 0x18bc22542278936 0x16b6321890c8937) (w 0x27a22e3c6330889 0x13ba2efcc730bd6 0x13545c645e5896a 0x19de2688b8c8cdf)) (q (w 0x1162340c127106d 0x1a7c14f44598bd2 0x1a16067844a853f 0x98c13280c10281) (w 0x2d02346c2a9047e 0x18c007469381a2 0x243c50546af80d6 0x143868bea8d77))) (q (q (w 0x7c424b8806800b 0x188c41f843a8d87 0x1b7e1a0871a8d8b 0xfde1fb849909e9) (w 0x262371c02f160d 0x238a373c0a307c2 0xf8c5c446f38bd6 0x109c572846908fa)) (q (w 0xd9449947018c76 0x12841cf470d8c76 0x1ca637184a70e23 0xbea395c63315c1) (w 0x24920e6c1cd038e 0x5f438b47378a16 0x1cae215872a8e2f 0xc92134c2ad04d1)))) (q (q (q (w 0xcb434243a38746 0xe3c20688ae8d0b 0x11a2365c32f0d96 0xe74258473981d2) (w 0x2164224473f8732 0x2e2a3a1c435091a 0x8dc34a474b8662 0x3cc078800e846f)) (q (w 0x151c0ae85248e9b 0x1b611a806c8a4b 0xa8a3a8c369141d 0x2ec428040b98172) (w 0x15fc10b85dc8547 0x1d5e0cd84f0842f 0x2c423384850c25 0x2d430940b1815a))) (q (q (w 0x1124225847f0e02 0x18ec31784270162 0xdba005c00b0a16 0xcea058caf11776) (w 0x18fc58d433b8c5e 0x12161f78b3e88ff 0xf7c1ed881b0d11 0x1d6638480168e03)) (q (w 0x11221ecc50707b1 0x2bb219dc4470676 0x6c45a47639502 0xfa631b83e88f0f) (w 0x1e2635086370d2d 0x11b21f4c6a107d1 0x1192140c6110502 0x2a7c1c5478d86be)))))) (q (q (q (q (q (w 0x1e5e0388b008f2b 0x24023cec39917c1 0xe41ab479f8626 0x2123d0c37b0702) (w 0xda45b8408583be 0x94c078828883bf 0x1cc10f40f18c7e 0x1e8e06789cc843f)) (q (w 0x218a3d2c0cf1b05 0x10d442c47a98972 0x10d442c81028f57 0x1114057848a8f5b) (w 0x203e30a8d46815f 0x2ee240cc6570d2d 0x161410445718ae2 0xefc19c481b8a16))) (q (q (w 0x10400740298052 0xa12056c0ad0042 0xefe31c869d0c16 0x1e565df835f0f29) (w 0x15ca15dc3c90575 0xf8c56345738c3a 0xd8c13c436d86da 0x10c432d42798c7a)) (q (w 0x10c621688c686c7 0x18c40aa83350a61 0x207625686868cb7 0x3a347c24b0d1d) (w 0x9d2347c68f090e 0x1a3e347863d01ce 0x1dd240fc221139d 0x46c3b248298ea6)))) (q (q (q (w 0x18bc5c485289057 0x20ce15888f0905f 0x19cc0f583a710c5 0x19ce5ad8a6b05f6) (w 0xa6e1aa82c90535 0x18c40aa853d04dd 0x18bc5ae42c984d6 0x167e31b859e8a7b)) (q (w 0x13c427984911961 0x14144ae4837995e 0x211e0fa8848907f 0x30ea426c56310d9) (w 0x16145a9484f8d42 0xa7e269829e90b7 0x22ea432c1bb144d 0x18c40b148678c52))) (q (q (w 0x1536093854c82c7 0x359a12ec65704b9 0xfac1f6486d8c42 0xfb6216867687d7) (w 0x126a33bc42f0e71 0x1374380449b884e 0x1ce6315881c8e03 0x2a1a40ecba51671)) (q (w 0x15d458a48718c66 0xe0e311838290ef 0x3082203c621080d 0xfc14d487d81d6) (w 0xc76310831c8537 0xa5a362c3170d89 0x187435d42978c5e 0x15862b08c748d77))))) (q (q (q (q (w 0x1a32039c0730d95 0x15fc363468d8c4e 0xec631083b08d8f 0x144a227c18b089d) (w 0x7e404745138afe 0x1ffa04dc0a30136 0xe2a0fcc8030aba 0x1564007804f10de)) (q (w 0x22722bfc0bd0006 0x3414083857f00e6 0x15640f88079020a 0x1e62039c1270006) (w 0x1cc411457f8afa 0x158c40140738006 0x3c05a8bf48d97 0x142c2f0817d04f2))) (q (q (w 0x1564437827a816b 0x2f0213cc6190006 0x10e4123831d0b26 0x246a13dc2b10622) (w 0x174c0074823817a 0x1dc40a68555102e 0x155628580790ab2 0x174e55988390006)) (q (w 0x1e0c3ba882304f1 0x20e40f880730ba6 0x229213cc003113a 0x22742aa820d0ea6) (w 0x9e408c87751536 0x20e40f880730006 0x10ec3c3843c80e7 0x145628a87bc84f3)))) (q (q (q (w 0x1f6a29bc5371091 0x19c400145558af6 0xbb439a407380e6 0x156438c8451166e) (w 0xc23c89f90a16 0x5fc26783b28ba7 0x11e42aa86f70ba6 0x156420e81f10e32)) (q (w 0x72c45943b38006 0x72e30a82b5101e 0x19b22e9c1b91345 0x1f12338c64508e2) (w 0x13ba3c3c7c300e6 0x3a2e7c8490b9e 0x160c422481781da 0x9aa411c63b0a16))) (q (q (w 0x135c5c64845819a 0x14e4249486f8c6e 0x7c401d87e48927 0xf3c649488d8fde) (w 0xea61d485a4879f 0x1696201811d168d 0x1e3e3cc803b0f1d 0x1e660f781f50a8d)) (q (w 0x226e11e899d04c9 0x126a1b3c3670455 0x59c409449b866e 0x1284634489f8ad6) (w 0x21740d448a98852 0x22ca0d4c14d1872 0x1c5c28a48ab8c36 0x1e436588070ab2))))))) (q (q (q (q (q (q (w 0x1456001857f0aaa 0x1ef40be821f0169 0x15fc28a87cd05b6 0x15644fd86cb0aaa) (w 0x230a05ac8070006 0x11dc39d8cb303a2 0x1210fc277001e 0x2fdc29c829b0f3e)) (q (w 0xc20e80dd048a 0x156425586ca800b 0x87c29181f8848b 0x156412281470292) (w 0x7e44f986ca83f3 0x2cac3fc41f98ab2 0x2d40fc87bd00e6 0x2d6001857f0006))) (q (q (w 0x25420fccb230fb5 0x20c210fc7a30c22 0x3092122c4290942 0x18cc06887a30046) (w 0x33406386e881a3 0x47c467429b8496 0x14562fb8ac888ef 0xdd2291c5fb1849)) (q (w 0x110421e841f0842 0x15560768bce8a73 0x3a2bfc24b1129 0x1b2e5828555193a) (w 0x1ba6074842f135d 0x110449e83af1431 0x100c68343af862e 0x1cee09188a28e2f)))) (q (q (q (w 0x11523d1c6ed1429 0xc444b048a39356 0x16542b98a30915f 0x191c24b890c916b) (w 0x16542b988630f46 0x1e8e1a08a9c8ae7 0xd9a45cc333088d 0x234434e43678bf6)) (q (w 0x1a8c12e48bb8b96 0x6fc46888bc84bb 0x11b42a5869c9183 0x4de28381368a97) (w 0x19a2339c67309e9 0x230e24c84ef074e 0x11fa463c4970e2d 0x167410b48cf929e))) (q (q (w 0xfd425d84ee842f 0x3f402a87a28b3b 0x1e8e1a0845b01ae 0x17542ed81c700f9) (w 0xe2c1db81fc80fb 0x31220e3c5891086 0x29a41cf415f82be 0x1a020fec957053e)) (q (w 0x23cc3b8429f89a6 0x210e162877089a7 0xfb61f6866f073d 0x9d2337c6351031) (w 0x178437d48d18c06 0x257c2ed45e1927e 0x77c00748d786f6 0xe961d2892e91df))))) (q (q (q (q (w 0x109c5bd8d1f0571 0x22e625388b891e7 0x87a0efc0ed03bd 0x2f7210fc63301f2) (w 0x2d43f349018496 0x136c40c490b8fe2 0x186c4618c00921f 0x27a20e5c6430396)) (q (w 0x33ca491c2ad0c8e 0x1b4a492c46d0836 0x1b4e13f829103de 0x111a499c48d0d75) (w 0x24d62468667166a 0x60a2e0c5c10d39 0x1c3a0c1cbbf06be 0x7be11e827f03de))) (q (q (w 0x1c3e31b84db1795 0x2482430c4a710c1 0x2dd249ec63316c6 0x9aa4a1c0c701d2) (w 0xb1453888351446 0x252603c853a858b 0x1cca054c0a90351 0x15544b2800f04a6)) (q (w 0x32c49f41a981de 0x213400140cb8df6 0x14402183888aab 0x1fcc03987e88e67) (w 0x1dec039877892a7 0x10c020828292ab 0x1fbc03987e48087 0x231426285ce92bb)))) (q (q (q (w 0x2a401a45cf892e 0x257e24b87788153 0x84007496389e2 0xd8e1b1839e8043) (w 0x225220ac3df0829 0xcd41cf489588be 0x25be2f589ca92d7 0x285c39e80bd1269)) (q (w 0xee420a473d826a 0x10564b782648773 0x24d63bf8b5f0ee9 0x28321a8c3510ef1) (w 0x1d3447749339266 0x3c0c2888291df 0x187445b48ef91de 0x1cc405a48b78b2a))) (q (q (w 0x12d45e9473183e2 0x165430e8a7e92df 0x25de59987708c3b 0x396072834908b5) (w 0xe2c2a88c290719 0x6fc030854e8aa3 0x3a4233406191ce 0x12a452985029307)) (q (w 0x264640b8ae4930f 0x9a249ec93d0ee1 0x3a45724269856a 0x132c45b49919322) (w 0xde2265c59511e2 0x125c2ca8a63128e 0x266e6038adc928f 0x106020804d0aa1)))))) (q (q (q (q (q (w 0x154656086111675 0x26763e181f10f89 0x26863bf8b270ea9 0x193225ac4b51aa5) (w 0x9541b149a38b72 0xad42f9866a84ab 0x2541b343638c42 0xde204ac5f70456)) (q (w 0x188447882650872 0x2f221b3c5950de6 0x18dc40c45f3883a 0x18ac05784488cd7) (w 0x1112057c653094a 0xe6c55e46f39712 0x20661028cca8737 0x229a1cdc4a50735))) (q (q (w 0x18dc26e868907ca 0x1a261da8cec894b 0x3604334851704f1 0x124c13f4279883a) (w 0x2fdc00d82790bd6 0xc2f98731000a 0x21aa002c615092e 0x1824225427984a6)) (q (w 0x24ac3b844938bee 0x229e1ac8bc28a2f 0x23c62dd81eb0bb5 0xa5a3c7c0030f1d) (w 0x136c05842978656 0x93c3b840b1873a 0x16844b98264849f 0x13c22d0c2fb03d6)))) (q (q (q (w 0x33c45c492b8922 0x25ce17687b29173 0xa4a4d6c5631359 0x73417d89cb0386) (w 0xe020e1c2af0c36 0x1c020e6c3a907f2 0x2a92149c54d0d46 0x5143b843f981da)) (q (w 0x9c61388770828b 0x1dc213ac2750ee1 0xaf43b8426f84de 0xb0e1618770857b) (w 0x1dc2139c2730ee1 0x96406a426b84d6 0x31e063877081ab 0x1dc2066c0cd0ee1))) (q (q (w 0x18b43b840d381a6 0x18ce31987708c5b 0x1dc2318c6310ee1 0x92c3b8414b8296) (w 0xb3e12c82ce8497 0x1dc2126c24d0ee1 0x5443b8414d829a 0x5560aa877082a3)) (q (w 0x1dc20adc25902b5 0x96405b47019062 0x20c647e8770816f 0x1dc247ec9930ee1) (w 0x22c43b848fb91f6 0x25464a887709163 0x27224c7c98f0ee1 0x28043b8499384b2))))) (q (q (q (q (w 0x26ce4eb8770935f 0x1dc24dbc9df0ee1 0x27043b849b9954e 0x20d641a87709383) (w 0x1dc24e2cb050ee1 0x2d943b849c9974a 0x273e5b78770939b 0x1dc24e9cb630ee1)) (q (w 0x308c3b840bb8176 0x275e5f9877093ab 0x1dc24eccbdd0ee1 0x2fbc3b849db95aa) (w 0x27a65f3877093bf 0x1dc2434c8690ee1 0x32743b84047808e 0x27be655877093d7))) (q (q (w 0x324f8cad30ee1 0x121c3b8400d84b2 0x6560ca8770890f 0x1dc2274c4e90ee1) (w 0x14ec3b8416182c2 0xbe617c87708a77 0x1dc201ac0350ee1 0x30c3b843238646)) (q (w 0x90e12187708187 0x1dc20b9c1730ee1 0xb043b841f783ee 0x1a4e34987708583) (w 0x1dc24f9c2591805 0x17443b8481d903a 0x21c643887708ba3 0x1dc20b1c1630ee1)))) (q (q (q (w 0x1cac3b845c78b8e 0x196e32d87708e57 0x1dc2164c2c90ee1 0x9143b8468f8d1e) (w 0x15fe2bf8770848b 0x1dc228ac5150ee1 0x21143b845238a46 0xa6e14d8770908b)) (q (w 0x1dc2068c0d10ee1 0x1b2c3b849019202 0x2a605487708d97 0x1dc2065c0cb0ee1) (w 0x87c3b848d191a2 0x250e4a18770843f 0x1dc24a4c9490ee1 0x251c3b842c5858a))) (q (q (w 0x15462a88770928f 0x269212cc259052d 0x66214bc31f1112 0x2cc218fc57d0446) (w 0xba4377400d801a 0x98235bc6b705c6 0x14b2366c0c10d9a 0xdfc2fc815d070e)) (q (w 0xc4409685930bb6 0x267c200844f032e 0x88c02e8969063e 0x65e0c5857b06e6) (w 0xa8e26c86a30545 0xe1e35289970799 0x4321e6c9a70b95 0x18bc379444f8902)))))))) (q (q (q (q (q (q (q (w 0x1bce4c7852e8903 0x60e1af8bb50305 0x118c30485c30d39 0x27123b8c35f0c76) (w 0x109c5274889824e 0x244e0678912932f 0x2d2a20ac6210829 0xae24d2c36115c6)) (q (w 0x21442fa89a519da 0x109c206832710c2 0x21461ec8806881b 0x32400780ed10a9) (w 0x111a42ac40d19da 0x11242fa83ed0e9e 0xfb6206842710aa 0x13445e580b30915))) (q (q (w 0x17dc1ad83ed073e 0x103442a84490bea 0x16b43fe40b3884e 0x20021f6c803100a) (w 0xf643de440d90a2 0x3a423544d18f72 0x2cc25384a1073e 0xe245ca802088d7)) (q (w 0x109c1958b790043 0x8622180208e9f 0x265c26882ed0819 0x8ac22583110e9e) (w 0x1d3c01083ed084e 0x1354386835b0c7e 0xe7c6038ad1132e 0x1284254848d084e)))) (q (q (q (w 0x8623580b3094e 0x2ce285863119f1 0x20a115c9730fd1 0x48c16183c50cb6) (w 0xcbc1358031131e 0x20e0aa89c500e2 0x234205ac1f10169 0x9c21adc47f01de)) (q (w 0x18721e2c5f50c0a 0x44412d43ed8ae6 0x59406f827e8223 0x15341da868082cb) (w 0x25543f5440d89ae 0xeb2221c435092e 0x48c182444b9132 0x9ec47b422d845a))) (q (q (w 0x9ee24b86b50562 0x15f410581f50bb5 0x14541e2823688d7 0x134666084f4846f) (w 0x16ba00bc9ab002d 0x26c408144d58cfa 0x14c40f180308a9b 0x26a42a6415382a6)) (q (w 0x1e3c158897083c7 0x15363c8878b0f36 0x98c40185ef111d 0x16bc298812d063a) (w 0x15ce30d862f0076 0xb7c1d3809308dd 0x2ef416a85ef136a 0x16cc2a0822112e2))))) (q (q (q (q (w 0x143c2b987ef0f8a 0xec41440938c36 0x1e1424680930ef6 0xcfc2ac848d0a9a) (w 0x54c0f18ba30732 0x3024007862f0c1a 0x160c1f2835d07c6 0x127c1958389071e)) (q (w 0x18242138ba90f2e 0x343401d873e8127 0x2e8c21380930ef6 0xe241ae8c09001e) (w 0x24e1958ba90f2e 0x5540b184d504e5 0x3c5d181530126 0x18bc1cc835d1812))) (q (q (w 0x1e5c1c4860d0c22 0x1eb2049c32b1752 0x109c0498371009e 0xcac1c4838f0b06) (w 0x1dba0b1cba90f2e 0x1dcc3bd87811422 0x109c30886030512 0xdc4399804f02c6)) (q (w 0xe3c1c485830126 0x1e5c213832b093e 0xed425840939752 0x78e1db85ae82c7) (w 0x10a40498c0702c5 0x17bc537887484e7 0x984132812f0266 0x6d610581b48513)))) (q (q (q (w 0xe9e33385e50c99 0x218c3aa83a10811 0xe9c2ee84b50446 0xad43bd880b036a) (w 0xfbc20d8289055a 0x1df43c0876f0c36 0x15642c180330f06 0x2e8c12c800f017a)) (q (w 0x301c213827319da 0x9665d484290126 0x1834195862f038d 0x24c5d487970852) (w 0x9ce01d877a838f 0x71e0e38259084e 0x27243bd803b02c5 0x109c0498c07038e))) (q (q (w 0x9cc39f40938852 0x17720e3c3b50832 0x100c11181b5074e 0x1e043b787550b3a) (w 0x1df43c185df055a 0xe241ae8af50ef6 0xb1a0e3c48d038e 0xcac45484a7180e)) (q (w 0x2ea4007806718d2 0x88e31780930d0a 0x75212cc11915f5 0x96424283890096) (w 0x2f40e3877b0efa 0x2e72025c067091a 0x11f40b141c78b06 0x229c232838915ea)))))) (q (q (q (q (q (w 0x75603380ed06c2 0x12e0ea884d0095 0x10640828097035d 0x1cfc1da804f00a2) (w 0x1624136849f0716 0x71c5bc88310096 0x2ea4007822300ce 0x24c634862f0d0a)) (q (w 0x66c27a404b8656 0x24e214839e80a3 0x2ad204bc24f0c25 0x185433441c78c02) (w 0xd34493845483ab 0x25e2111c4bb0b6a 0x1ae2136ca7d0096 0xfc66440398072))) (q (q (w 0xcae1588d3c858f 0x17521aec3fd1705 0x83c6cc43a787e6 0x1ac437683f109de) (w 0x1e7c2ac81410da2 0x1914323827b063a 0x187c28782030bd2 0xed635a80c10562)) (q (w 0x80c1da85eb13c1 0x138c29c42038562 0x146418e43b58c4e 0x125c158824711ee) (w 0xa5e0608296848f 0x400a835710ed 0x1bd436d871315e6 0x78420f8623072e)))) (q (q (q (w 0xf2443b41e18bda 0x12ec00243578702 0x2d439885210516 0x1a9409381fc800b) (w 0x2ebc1cd839e83fb 0x1fa4254862b0096 0x49c3f9895703e2 0xbb435281fd03b2)) (q (w 0xa2e3528c2683fb 0xa2c0ecc1d912a9 0x1a0c32983868517 0x76409386a50c56) (w 0x2221c3c28b08ea 0x24c5168b7b0192 0x244c5d98417010a 0x271c0ec89870a06))) (q (q (w 0x49c23a8387057e 0x2160fe86a50516 0x9aa044c3df1469 0x22c0df40938296) (w 0xd4200fc399003e 0x2342045c77b0076 0x240438086e31132 0x144c2fa819683b3)) (q (w 0xb7c65441fd8316 0x16cc4c08d7905aa 0xd9a145c64311aa 0x242433642d58562) (w 0xd601a876e85bf 0x5041a7872f04c5 0x30636a80c109c6 0x29ac2ef82a10639))))) (q (q (q (q (w 0x2bac3d441418562 0x28a465e42a1906e 0x8fc12081330512 0x15b413282610bde) (w 0x9062af8382847f 0xe041bd80130071 0x14ac19a85ae8027 0x53c2c2850b056e)) (q (w 0xa2612b84f48073 0xc0c341848d0dae 0x241c06b80fd0232 0x6b40d8806d02ba) (w 0x197a18ec655057e 0x23143f487f3083a 0xcd631d86351216 0x5021a7cacb0f65))) (q (q (w 0x8f431089e105ae 0xb5e4af87828283 0x16140fb436790b6 0x53c31482b7004a) (w 0x216c31d835083ef 0xe1e16d87848707 0x27942e1848312d5 0xe1c3ba439b920a)) (q (w 0x184c1cd85d90ee6 0x1840de82bf053a 0x82433c86750706 0x9428585850a56) (w 0x53c1b38629056e 0x1614016831c853b 0x9442d850b11b6 0x18a40fb814f056e)))) (q (q (q (w 0xeac1a842bf86ce 0xa943088884863b 0x1a0c05c81570d22 0x2dc44240b98caa) (w 0x2e4218842d09b6 0xafc354831d12d6 0x216c46d84e504ee 0x18432a868303ee)) (q (w 0x9428585850412 0x1234314814f056e 0x225205cc367053a 0x5f445e8b3704a2) (w 0x55e2c2850b12b6 0x18432a80b90ee6 0x236c2c282090012 0x18a415b80250a16))) (q (q (w 0x6b205cc367029e 0x104435482bf11ce 0x18ec31e86350d06 0x9414e80b90bfe) (w 0xd9c3148209056e 0x216c2c2850b091a 0x267205cc4e5029e 0x6fc0d5822905b2)) (q (w 0x142c104841111ce 0x9431e863b10b6 0x6ae0a785850d9e 0xc4405c885b0669) (w 0x17d429585930d9e 0x6ac0a7850b0b0a 0x6b40c081028357 0x7dc208823d0303))))))) (q (q (q (q (q (q (w 0x940d581bb0072 0x18f416886cf005a 0x161428585f50c76 0x154a01cc14f10b6) (w 0x6020d5c54f0d92 0xadc012885b005a 0x1614285814f11b6 0x55c3b9823d0c52)) (q (w 0xadc01280610caa 0x142c314820911b6 0xe40a780090b0a 0x53c2c284aa804b) (w 0x1c5c3aa40398ee6 0x53c2c2806d00c3 0x9ec3ba806d8172 0x943c141578b0a))) (q (q (w 0x5043e1415782ae 0xe40ab87e700da 0x216c287818b004a 0xa9c42240258172) (w 0x7dc05c87e706f2 0x53c059859310b6 0x17a40ea4039804a 0x2e43c1806d8cbe)) (q (w 0x2cc2c9831103ee 0xe401282f9029e 0x1ecc03987b4804b 0xd7c0c940398f6e) (w 0xe641ce84ae8167 0x21409487b48173 0xaf422780ba8283 0x21a431989d3001e)))) (q (q (q (w 0x12c20abc7ab11fa 0x2d2c23e82431086 0x40c0938045172a 0xeec3d580ed1662) (w 0xb120c0c86911fa 0x6c43b741938c5a 0x135c35186968363 0x826176878483ef)) (q (w 0xf140fb829d8ee6 0x2c4c08380230a2a 0x1dec066877d024e 0xa964f5800e83ef) (w 0xade316884304dd 0x1b5c3bd81f70549 0xcf4453849c83ef 0x19c1b080090ba2))) (q (q (w 0x20d41e08a70854b 0x9ba15fc62d1086 0x1dba162c5f90c1e 0xb4602a80651576) (w 0xa7217cc14d0edd 0x41443e8b9509ae 0x7dc076877d024e 0x3440ab41f78ef6)) (q (w 0x17ec308826e863b 0x3a42178a24866b 0x23a400784ef067e 0x154031806b07fa) (w 0x95c028433d8c6e 0xb5a19ec777067a 0x197419e848d10d2 0x119a19ec76f0412))))) (q (q (q (q (w 0x3e4007842f1206 0x18dc4af86cb0232 0xcf4033831d00e2 0x3e60fb877b0412) (w 0xc76063824f04e1 0x1dcc19ec0ef1371 0x1dea07cc77b01f2 0x240c2324367867a)) (q (w 0x270c59387e28707 0x31ac27a43878ec2 0xe1e3b78387128e 0xe1a1ccc9711001) (w 0x29f44e281190246 0x3344ed808312be 0x3a400781f70ef6 0x263a1cdc77b01da))) (q (q (w 0xd7c31d81870f2a 0x61c2ac8386830f 0x27144af81190246 0x3c06689db0106) (w 0xd9c07480ed0736 0x20e3bd81f701f2 0x257c0c3c3d70705 0x66c06687ab018e)) (q (w 0x1dec041873b0206 0x1dda041c0f903ee 0x20c42c84b3186e 0xa6c492436783ee) (w 0x3b405e86150c7e 0x275c0fb877b0ee6 0xda452587d88537 0x1f7431b846d067e)))) (q (q (q (w 0x30dc261853886d3 0x106c01980ed06d2 0x173c007843d0bda 0x15f40fb86150ef6) (w 0x31c06680bd0536 0x21640fb87ab12be 0xce041876f06ce 0x11f433588270f09)) (q (w 0x1d0c4bb82a71556 0x109c0c0893d02ae 0x1394319886911fa 0x13ea0abc6150cba) (w 0xd9e16b829b87fa 0x55e32e81570fa2 0xda608c81230511 0xcc0ab8497020e))) (q (q (w 0x7dc3bd80f90106 0xc5c1ff87548067 0x7dc3b7877f0eee 0x1ddc0fe87548107) (w 0x7dc12b80830ede 0x1d5402e831e8107 0x55e1fe877681f3 0x13bc0fec4c50f09)) (q (w 0x93c15b415782ae 0x5544224383818e 0x3b44dc829c82ab 0x1dec0aa8387801e) (w 0xcc3c183831086 0xb04516830482ab 0x20c091884302aa 0x24f2041c0330f06)))))) (q (q (q (q (q (w 0x25ca0aac7ab0302 0x210c0aa87e9067a 0x60601987830ef6 0x1e1409189d10ea9) (w 0x15f404142c18d96 0x1dbc0fb81810582 0x243c1cf40838ef6 0x1a8441a82bf0172)) (q (w 0x210c0aa80830c6e 0x13943bd80330f06 0x1a6c5e5403383ee 0xafc07b80b9073e) (w 0x11c0b98207106a 0x310c00740838c6e 0xdba05cc0e901da 0x1a7423685c50b92))) (q (q (w 0x12cc3ab41558c6e 0x554244810c82e7 0x10bc15e84d302e6 0x2ee365800f0176) (w 0x2ec13581a10609 0x3f4032806f00ea 0x20c3c1895f0172 0x333205cc4e5008e)) (q (w 0x334063800f01da 0x46414440b98172 0x33407b81868177 0x1a52063c9430232) (w 0x134c18082fd1942 0x3c0a580930a2a 0x1e40638b7501da 0x2e409180bb1286)))) (q (q (q (w 0x11c041878312be 0xcc3bd863709ca 0x3b461f408383ee 0xe0c4218093001e) (w 0x2e406683868173 0x139402382d70706 0x1ddc59e87848173 0x205c5ba40bb8232)) (q (w 0x1e74232410d8126 0x3dc00783d7054a 0x2ec08680cd819a 0x210c1c180b90246) (w 0x2e6272804705ae 0x1b2c08681230199 0x55c1c18843008e 0x14205dc0b909ca))) (q (q (w 0x8d412b82350172 0x3361b4830e80a3 0xa9c0aac9710f09 0x1a9c05c8051019a) (w 0x14605d878309ca 0x43415381950731 0x1b2c03c853b018e 0x2ec3c180511286)) (q (w 0x1dec01980830172 0x3bc13a403383ee 0x20e57b869c80a3 0x11a205cc1231a9d) (w 0x3b40818045066a 0x2ee2f980b4808b 0x9ba063c22902ed 0x652066c5f70c16))))) (q (q (q (q (w 0x4363f087e305ae 0x436086889d0005 0x1e0c34987030066 0x55e1378631056e) (w 0x5ce0df8995060d 0x60624688af0899 0x60460e4187832a 0x51437d877f021a)) (q (w 0x51632e812d02a2 0x1743ea89bf10e1 0x15f4001831f0fc2 0x606019812d0316) (w 0x197402389cf0219 0x1d5a0d0c0330e06 0x7de32e87e105ae 0x2c8c0258b690ebd))) (q (q (w 0x7dc0c3819b0efe 0x1d92103c57d0006 0x4b410381818302 0x18440a281bf045a) (w 0x93401987030bfa 0x6843b7826b02ae 0x90c34e84b30513 0x90c5908783019a)) (q (w 0x22b41e085c6854b 0xc7c3b442b78a52 0x1d6a15fc05505a2 0x1da2160c7b70e2e) (w 0x9fc0b387f70e2e 0xb0415f805301ae 0xadc5c4848b091a 0x1144025858f06d6)))) (q (q (q (w 0x1f82029c84d0ede 0x14c0ac42b7897e 0x652029c12d0012 0xb244e6877f091a) (w 0x155414482b700a6 0x1a443c181090342 0x7fc10085c90d42 0x6fc0b9822d0b8a)) (q (w 0x1c0c06682c50486 0x17f411d803304d6 0x93c125824d0c22 0x1e0a029c2a502ae) (w 0x14c0a88193028a 0x17f413587030066 0x1de2029c1570c22 0x1e0c05a80330076))) (q (q (w 0x61c3bf40cd8066 0x11c34986fb0c22 0x9ac096810d0c66 0x42601980cd0cba) (w 0x1e140c084bd040d 0x1dbc30883090246 0x18c44e7815104de 0x33432e86a70212)) (q (w 0x14c135812d0066 0x4261768038819b 0x516272845112a6 0x225c14341518066) (w 0xc120abc24b1882 0x26cc13786311492 0x2cc408381010046 0x49c135803308a2))))))))) (q (q (q (q (q (q (q (q (w 0x1a4c0a84159819a 0x19464f405380a6 0x55c029824f001e 0x33409381590126) (w 0x8c00740538486 0x13c2011cb31020e 0x1a8c11b409385ae 0x66409682ed12a6)) (q (w 0x1cc01c857d1386 0x3363b784e508a2 0x41c03b80550066 0x2cc4444800f1382) (w 0x145a0a8c1271236 0x1740664157824e 0x54409387610fa2 0x1ea066c0330ede))) (q (q (w 0x49c64f80d11662 0xcc03980cc80f7 0x5440ab807b80f6 0x1ee0a8807a819b) (w 0x1d2c27c801f073d 0x1ac0318551135e 0x8ac3198c9f048a 0x1a8c17f807b00e6)) (q (w 0xaf41618033019a 0x7e0a8812700a6 0x114407a89ef0289 0x49c59881010066) (w 0x7c1918151003e 0x5dc007401f824e 0x5344db86f30cc2 0xc2ac89f90c62)))) (q (q (q (w 0xbf4269803308a2 0xa031c0530186 0x18e01980630e32 0x2524440893f0005) (w 0x1ee15e82c30066 0x20e2066c57d0005 0x14c031803300f6 0x1f8415b896280c7)) (q (w 0x1ee42187830066 0x2622068c5a50ea9 0x116c3fb815d067e 0x1edc0718c6317e2) (w 0x38c66740d181a2 0x171425f87b70fee 0x34425986990b62 0x11c3b784d30afa))) (q (q (w 0xc3408c812300f6 0xcc00f805300c6 0x1d94450831e80f7 0x1ddc02589a081a3) (w 0x1e0c2be80d101f2 0x814029801f1086 0xbf411b812d0ede 0x1ec15e885d145a)) (q (w 0x1a6425981f700a6 0x134c03d8a2d03f6 0x210c3c182bd00c6 0x203a031c01f00a6) (w 0x21241728d531346 0x1d543b984bd0806 0x1e0c15380330f0a 0x1ee26981e71086))))) (q (q (q (q (w 0x203c2ca840b0cd9 0x1fec3db86430c2a 0x1e0c153803300f6 0x14c00f80631086) (w 0x18c091851680c7 0x12c265877e80c7 0x34600f877c80f7 0x5344db817701e9)) (q (w 0x11440238101021a 0x7c42187830066 0x18c269830105fe 0x17a411c401f80a6) (w 0x1e8c22b896f05c6 0x1ec25f80e30eee 0x3342be87790ee6 0xa9c00f876f0c2a))) (q (q (w 0x34418088430f06 0x18c26981e70066 0x2a442b401f80a6 0x25b400185591506) (w 0x14c01987e109a6 0x582031c01f0496 0xc4b887e90c72 0xa9c01989df0196)) (q (w 0x7c02988430f06 0x1dbc066877880f7 0xcc031895f00f6 0x18e02988430f06) (w 0x18e406b89a7183d 0x19b43c28641075a 0x185412589711586 0xd1c3ac871e80f7)))) (q (q (q (w 0x1ddc45b822307fa 0x1264248881d0f02 0x10d4153807b091a 0x1e0c0198901025a) (w 0x25b4023826d1086 0x92c029806309a6 0x16cc292407b803e 0x1f541a3844b0ff6)) (q (w 0x22dc3fa84870096 0xcc480812d054e 0x25b43fb804704da 0x7c125806309a6) (w 0x14c421878300f6 0x1a8c06184e8808f 0x3c10f8c9e80c7 0x11c00f80e701d6))) (q (q (w 0x210c28f878280f7 0x402054c03300a6 0x1ee023812700f6 0x1ec3f280a90fd1) (w 0x1cc269896d00c6 0x7c1258047024e 0xa00fc03300a6 0x1cc43be40478ad6)) (q (w 0xcc039801f017a 0x14e032876e8067 0x7e00f803310b1 0x219405183e1011d) (w 0x1ac09181b90466 0x23c4c983048067 0x18e04c80a307c2 0x2e4a032ca070cfd)))))) (q (q (q (q (q (w 0x1ec203dc62105be 0x1f72047c7b90096 0x2f8c55b84b31646 0x1ec2051c7bf0ff6) (w 0xa0c1eb87b71646 0x20945c88b4b0966 0x2a600780ed0c6e 0x3c0768b910b79)) (q (w 0x302c3d840c39a32 0x18942f5892e8197 0x6e40ad80c70ede 0x256441e40c7803e) (w 0x40c05e80c7011a 0x32dc1b9808f0f76 0x32c1eb84650096 0x1edc05c875b098a))) (q (q (w 0x3c0768105024e 0x28c061863f1a32 0x41408c81270152 0x77c68c800f01da) (w 0x1d52046cd19001e 0x1dba051c7771816 0x95c27940a9835a 0x209436b81fd0232)) (q (w 0x30e07681050172 0x12cc07680b90145 0x1b5c08240a38186 0x822051c0a301da) (w 0x34641eb8b4b0c6e 0x23604680a301da 0x3a051cd19001e 0x114c52040b9977e)))) (q (q (q (w 0x1c1c48383f30746 0x2eac356826908d6 0x8f436c8133026a 0x30e1568423084a) (w 0x6c0e686df06f9 0x57c06286ef00b6 0x92415680c31096 0x186c2f484250846)) (q (w 0x8f420386d90b02 0x31643c839e8187 0x2b42063c0ef0759 0xd842138b99015e) (w 0x29e00c80a6815f 0x20aa065c11f0ef9 0x1ac3aa40d1823e 0x41c073811b001e))) (q (q (w 0x1ae08c81011662 0x3ac4a6857f12a9 0x46403587ab13ae 0xec4aa406b8196) (w 0x95400740cb8ef6 0x1c9c4338b6d11ba 0x18d4314850b1036 0x156440689f71516)) (q (w 0x3d63288a4c81db 0x1ec40c181370f75 0x10143db865d1646 0x185c4fb83b7077a) (w 0x4c207cc5a70f72 0x169c4fb80f90966 0x194416982dd0b26 0x27b431b82f505ee))))) (q (q (q (q (w 0x1cd401280ec81f3 0x9640689f71516 0x1a7443185b114b1 0xfec27884b30972) (w 0x18dc076c4f507ea 0x436012848d0ca2 0x46e3da803b0821 0x1a1c34f87b7021a)) (q (w 0x436153865110a6 0x175c2d884c10d39 0x46c31b865101f2 0x27b416c82f5004a) (w 0x299c43140f98b26 0x4c608f82af1a5e 0x4c431680f90219 0xbd40768495091e))) (q (q (w 0x18dc32882d305ba 0x10143db8025023e 0x964f682d90236 0xfec1698a3d10c5) (w 0x83c08f84f507ea 0x1b6c34640ed8436 0x123c24a8c6f10c6 0x436338892a81f3)) (q (w 0x1dd209bc3af0481 0x18141404145803e 0x54631b890e829b 0x2c20abc6211aa9) (w 0x13743b840b18c6e 0x57e328878882b3 0xca0b0c5670369 0x18cc3a140338012)))) (q (q (q (w 0x5de313829682e7 0x105204ac5f50129 0x18d40d541818562 0x64e30f8226830f) (w 0x23ba0ccc6350a95 0x15d41ab41a18e9a 0x19631580648357 0x24ca0d6c1331755)) (q (w 0x8bc3b741b58e7a 0x79e118876e839b 0x1dba0a3c1470edd 0x8d43b741f78452) (w 0x7f62c2876e83f7 0x1dba100c5890edd 0x68c3b742078b0e 0x1d603a876e8347))) (q (q (w 0x1dba03cc0790edd 0x1a43b7406f80de 0x52e0a5876e80d3 0x1dba0cfc19f0edd) (w 0x5e43b7417582ea 0x5fe0bf876e82f3 0x1dba0bec17d0edd 0x53c3b741498292)) (q (w 0x5ee0bd876e829f 0x1dba0d3c1a70edd 0x62c0c441af835e 0x8260c585908313) (w 0x1632107c18b0b1d 0x124451b418b8316 0x87e03c838a8437 0x3a113c6390f09))))))) (q (q (q (q (q (q (w 0x3ec0d8422982f6 0x8ae125869281f7 0xa52116c62f0a61 0x8be13183210be2) (w 0x3a118c61909d5 0x6ba078c06f01e2 0x1e4054423380f2 0x21ac3058198846b)) (q (w 0xa0a0ccc94f0506 0xcbc08a423782ea 0x67c43d4115829e 0x25d20cfc06f00a6) (w 0x15ec3e9423982fa 0x2c3c396800f02d2 0xcc4222860d0856 0x18bc5a885590c5e))) (q (q (w 0xe9a0b4c4a70662 0x1a8c3c242438b6a 0x402122c77305da 0x1bc68542498192) (w 0x9260738248849f 0x95637e8043001d 0x95400880db0eed 0x92426782e70dd6)) (q (w 0x5f462f4011824e 0x1bf4029800e84d3 0x9be267826884db 0x36c000805b0df1) (w 0x16ec53b40018dc2 0x329426380d70e0a 0x133c17380010d8e 0x15ec1e9826f04ee)))) (q (q (q (w 0x443ea426f8d7a 0x1ec430d871b1186 0x16e417087c105da 0xb9c42386ef1092) (w 0x1f6c3218919099e 0x1a2c1d987d10076 0x32fc1aa84548023 0x16e438a80110846)) (q (w 0xb9c42488470dd6 0x1f6c32184cf1232 0x1a2c1d987d10076 0x1f42008c78104de) (w 0x212404f87db0076 0x4426788e50b66 0x27e0a381a68023 0x232137c5950369))) (q (q (w 0x3cc141428180a6 0x2dfc0f4428982f6 0x7a631f84271696 0xa562bb82b11265) (w 0x3a14bc57704dd 0x40c038806704f2 0x35c483406781de 0x56457880c4854b)) (q (w 0x56607781e8818b 0x2c642e981890509 0x7c31c824b0456 0x16c453641e98f56) (w 0x23ac3d5428584b6 0xabe26588e3017a 0xa0a15bc06f1b19 0xafe07582bd82f6))))) (q (q (q (q (w 0xb064ee80bd0995 0x7f4285814f1115 0xc0c3a381a6829f 0x41434b802b0d3a) (w 0xd641eb845d0206 0x10bc304863708be 0xb160b183888587 0xa0c259815d157d)) (q (w 0x232164c5b30242 0x2362138009164a 0x2600484270501 0x7340fb8841037d) (w 0xa06103817d035e 0x6bc05481cd02b5 0x5c40be888282b7 0x343c37e417181de))) (q (q (w 0xb7e1f18d4085a3 0x6fa17ac17d01e1 0x21ac128828302ea 0x90e121871e84a3) (w 0x4217bc2f913d1 0x7cc45f42ff8096 0xca0f9c20b0596 0x1bc04f403380fe)) (q (w 0x94c460800f039a 0x5f42fe860f0c22 0x212a03fc239057e 0x6b200ec01d0036) (w 0x27e4258b93055a 0x1752105c2ad1699 0xdb2165c21714b6 0x183c0ce854f040e)))) (q (q (q (w 0x6e40de85c50c16 0x1fc11c82bf02fa 0x21c0ea407f8c6a 0x9e20a1c1430b36) (w 0x18e4625419d81ce 0x25f408b8808837b 0x5f40fe87368473 0x168c09d851c84f3)) (q (w 0xe5442543018c42 0x10ca099c6b70266 0x1ef2186c36f01d2 0x185c00f808d0ac2) (w 0x195c1868984861f 0xc361ce842d09b6 0x3c49c82df19a1 0x3c6029806f01e2))) (q (q (w 0x3c0ae82a5056d 0x2082152cd19034e 0x57c57a84db190e 0x4a43d942b787d2) (w 0x2f12042c7c3010a 0x4a631b84d710de 0x17140df81490b55 0x1a642fb8659073e)) (q (w 0xb7e28586970cde 0xa4c206866b073d 0x22e41cf431f89ae 0x49c0ce82a304aa) (w 0x2e14388425584ba 0xe7a12ec9f10892 0xa4e20682930162 0x49c124824f04d9)))))) (q (q (q (q (q (w 0x13fc2508c068547 0xc86284897f0a02 0x1a641af860b0799 0x18dc26b81b31276) (w 0x2841dc80988647 0x16c4609883b040a 0x1a1c15389108663 0xcd630d84f5091a)) (q (w 0x19921abc25701a2 0x2840248c1309ba 0x47c19a40a183ce 0x79c0d380a107de) (w 0x944328863706ae 0x2c8c259869c8143 0x1d41988335823e 0x1ec41fe8c2b0eb6))) (q (q (w 0x18dc23c87b70f5e 0xcc635586290ca2 0x2f43be80a10ee9 0x67c07e85a90292) (w 0x18dc19880ef04a2 0x286355858b0c52 0x18dc05080510ee5 0x2860778a8e80a3)) (q (w 0x18a42d481490a55 0x94c2178c8a833f 0x14c037800e84a7 0x75c0ee81b08663) (w 0x3f405e835703af 0x194431b82530662 0x1f8a0eec0ef04a2 0x26ec3cc83c701f2)))) (q (q (q (w 0x155c19f8d4102ba 0x7742fd85fd08da 0x34427a84f30966 0x9440cf81c10c6e) (w 0x34612b847901de 0x2ffc09e8b29026d 0x1c5c43f8ae90696 0x23e4120811d16d2)) (q (w 0x1f043e4875d1196 0x67c12b80d10f86 0x186c23c80ef04a2 0x1b9c024809881a3) (w 0x79c0d881af03b6 0x3443be409980ea 0x14407782510132 0x1463b986ab0142))) (q (q (w 0x1e84288851913c5 0x176c5a782dd05a6 0x1bd42d887130baa 0x11c424a84c3066a) (w 0xff408f84f51646 0x1fdc3e587d90fca 0x194432e847900a2 0x114431b861b0d56)) (q (w 0x53427e809c80a3 0x25ac43584dd07d6 0x5ec33d800f061a 0x4ac0f381a703ca) (w 0x1aac2d480f10376 0xa407782510292 0x16a40a482530a62 0x944355858b0c52))))) (q (q (q (q (w 0x8a2014c0a101de 0x323a04cc283028e 0x74c0f3868704ae 0x194412980990362) (w 0xa1a04cc25103ae 0x3bc31b80990bfa 0xa43be86ab0142 0x1dcc02880f10232)) (q (w 0x9d2014c6ab06a2 0x2544136405181ce 0x52c13840998496 0xeb407580f7001e) (w 0x92c31c80510132 0x1aac014862d0ee6 0x5ec079857e8053 0x2c8c2598a4480a3))) (q (q (w 0xa43d787b1023e 0x18dc0dc894a8133 0xa404c80ef04a2 0x1ee204cc3510efa) (w 0x1ef41a780ab0406 0x2763d787b10f66 0x24659184b30121 0xac424b80ed05f5)) (q (w 0x47c04887db0157 0xfdc6b8409181de 0x2bac17d810d05a6 0x1f443f382b1023e) (w 0x9440e0861b0122 0xa404e877501de 0x17bc13340298132 0x1bac2b280c10daa)))) (q (q (q (w 0x2ac4169898d10c6 0x94436681c10326 0x3bc1588d6b05ba 0x1f543e387b70ff2) (w 0x11e401487e10fee 0x1fb2014c0990c36 0x125c12387d30406 0x31543ef40918006)) (q (w 0x24623c80910fa2 0x242a04ec4130f85 0x1df423c809d0122 0x11da014c0990052) (w 0x2643d787b1069e 0x24601480c70f6e 0x3063d980030f69 0x346001849709a1))) (q (q (w 0x3443e88c190fbd 0x274060806b0efa 0xa404c87830122 0x29e41cb402988f2) (w 0x2fc21c80128123 0xdd400a8a1a8027 0x1b4c06f80d90d72 0x31bc00989dd1096)) (q (w 0x8f427a8a3d15d6 0x16d41cb409987fa 0x123c24a80131ada 0x43c17184fb03de) (w 0x277405f86cd07fa 0x3b60e28d9081a3 0x3b417182e9036d 0x3461fe809901a2)))))))) (q (q (q (q (q (q (q (w 0xa2078c4970535 0x149a014c77505b2 0x184443540f387e2 0x135c3de847f01de) (w 0xb640148955080a 0xf1c2d040f98eea 0x4146a080bd0232 0x3bc23f88830206)) (q (w 0x2ac43b98193181a 0x1ba419884d70562 0xa44aa82d90c32 0x3e63bb877501f2) (w 0xdda045c08b1215 0x1cc3bd80f9018e 0xa1a014c7750052 0x3e6077847f0c22))) (q (q (w 0x1932014c0290ef1 0x17b421189cb0aca 0x1e6411c82d30bd2 0x135c07c410d868e) (w 0x7fc69640f98c6e 0x4764278c5d0b96 0x12cc2ad412b8ee6 0x6c4019876b1816)) (q (w 0x21ac0a381cd0c16 0x253c007833104a2 0x1ef4144819d01de 0xa431b812b0ff2) (w 0x1f6c08e87b0826f 0x1df208ec029026e 0x7c23c82f301a2 0x1e04014811d0eee)))) (q (q (q (w 0x278415686f0823b 0x17bc2f385b70cda 0xdfc01b85450a8e 0x1c7c1cb83b50696) (w 0x30dc0c980f30972 0x18643db849707fa 0x1df44638754806f 0x3bc00782510066)) (q (w 0x7c01b8289033a 0xce23c87770f02 0xd2c06f816d1025 0x138c1d88242806f) (w 0x8f455889dd017e 0x16d41da86ea81bf 0x267c2ed866703ea 0x8140fd87650802))) (q (q (w 0x64c06f82ad056a 0x3c406f82a7060a 0x1b5c00f80370326 0xce019847901e2) (w 0x1ddc01980f10fed 0xc7a019c029023a 0xa4c01940378d46 0x286a014c7790052)) (q (w 0x128a00ec01d10be 0xce24884990cce 0x11e406fc0030ef5 0x15a43ea40298052) (w 0xa60148778823b 0x16d44c682a90b41 0x8040ae877f1282 0x79c51e80fb034e))))) (q (q (q (q (w 0x30ac06a87550056 0x186c0508d4904a6 0x9440e08067017a 0x1e0c3288a1d01de) (w 0x1e468d81190156 0x1dd43be80290f02 0x19dc007402b8ee6 0x14b4194832f15a2)) (q (w 0x75c49f86370292 0x3bc15e82510e1e 0x1e40158559101a 0x2992015c18f0052) (w 0x24417d40a187ea 0x28416e82d30262 0x1dca055ca3d143a 0x1dd401582d901f2))) (q (q (w 0x47c055402b8ef2 0x35600187eb0157 0x1fdc446827b1005 0x3542ac893f0ac6) (w 0x10843d340d58056 0xac4aa80d481f3 0x1f2c2b1809c81ab 0x942015c02b01aa)) (q (w 0xac3bc40d59132 0x3ee06387728057 0x1dcc02889d700cd 0x1dd416c802b0052) (w 0x2f42cb402b81be 0x135c1ad877280a3 0x125c47a851a80cf 0x1de454d802a81bf)))) (q (q (q (w 0x7dc0ff81ae8057 0x1a84328894b0d2a 0xb0c4c183d68263 0x12cc1c7838d065e) (w 0xb5c27a84f107de 0x1e410086370262 0x3a09bc02b0052 0x34140fd8063004e)) (q (w 0x4640cd800d020e 0x4c43be8137001b 0xac10080790c6e 0x1e04472877b0052) (w 0x212c06c86d2804f 0x1d8c59486b313ba 0x5dc28383970e3e 0x8f43bf8a3d0142))) (q (q (w 0x2f444d4063943a 0x1a840318119020e 0x4de30c82f30cba 0x5dc283816b07d9) (w 0x13d44f083f50efe 0x3411e8a1d00c6 0xbcc1b9813705ae 0x1df4015802900f2)) (q (w 0x1e04013893f0ee6 0x1a8c18f8954801b 0x36015800d004f 0x18e3fb88e50fd5) (w 0xb1c0a481bd09ed 0x150c2a0852d02ba 0xea40ea898d0b26 0xc442f485ed083e)))))) (q (q (q (q (q (w 0x110428d82ad056a 0x186424b827701be 0x3174049877c81bf 0x5d408c84b30b96) (w 0x3bc0d488cf16fe 0x18e4014894f1a5a 0xc8a049c00d0056 0x24c35181b306b2)) (q (w 0x24e006802b0052 0x242c08a80bd01bd 0x67415f8131001e 0x18c006863900f2) (w 0x24c00187ef0056 0x10f206fc0290402 0x298c1bc85e904be 0x1864221890d0b2a))) (q (q (w 0x37c3f6808b0006 0x18e04980630006 0xafc007832f0d81 0x156449f8079033a) (w 0x24c006802900c6 0x1ffa006c09312aa 0x7a014c803105a 0x363bc802b001a)) (q (w 0xae3be80ab0ee9 0x18e3e0857b0139 0x1df2045c17d1a59 0x13c14140938156) (w 0x142c0fe8737030e 0xddc3ba40ab82fa 0x135c07789bc81bf 0x3406f817d0056)))) (q (q (q (w 0x4c6055800c822b 0x1fb416a80cb1215 0x1e1c3e9857b0262 0xac03980df022a) (w 0x87c19780b88197 0x208c0bf835f040e 0x81c03c80c48263 0x74439240c586be)) (q (w 0x81c03c8235035e 0x2cac3d7413782fa 0x24c3e387c5026e 0x45600680cb022a) (w 0x266c2178041001d 0x24dc1af80b31332 0x32c103811512aa 0x16c440c4041801a))) (q (q (w 0x1a844488d13060e 0x9fc08780988167 0x15ec0594099847a 0x1ddc006804106ce) (w 0x2ce00680c50efa 0x1dca065c0b50ef5 0x2cc020800d00fe 0x1df4595877a822b)) (q (w 0x10401380b3022a 0x1b2020c0fb004f 0x14ac29785930622 0x1b628582f90c62) (w 0x1063ba82d90081 0x15c409f86bf00bd 0x26ac1a283d10b32 0x6ac1f9801511f2))))) (q (q (q (q (w 0x1b142f181e1062e 0x1b200ac31711b2 0x104065405f83fa 0x1f4c00a87ec80db) (w 0x18c02f89f90006 0x30200ac4970a6a 0x12031c05f13ee 0x1cc400d852112de)) (q (w 0x1630c87ed0176 0x125c2ca80510329 0xdcc24b805f000a 0x125c00a813700c6) (w 0x104013800d00da 0x16013801f0efa 0x255200aca030f81 0x9c00f80050082))) (q (q (w 0x16c441f40058ef2 0x6e2398087062a 0x9e0be8d2d00fd 0xba40728beb1969) (w 0x15a020c4bf1b12 0x7402040518692 0x6c07040418af6 0xcfc61886968037)) (q (w 0x18dc629811101ae 0x17e1a5898a80af 0x18e049812b0ee9 0x43c0508a3d06a5) (w 0xe8412d803d01a2 0x1374590839f0b62 0x18dc32e8c5300ae 0x1dec35081510afa)))) (q (q (q (w 0x18c015878103e2 0x1404981f10ef6 0x12e41da871e807b 0x30dc0c9805f01e6) (w 0x23240164057892e 0x17f409180fd017a 0x1dac54786af0476 0x65c077819d10d6)) (q (w 0x15e402b87ff0f7a 0x1ddc31b80050c32 0xac002803d041e 0xf64678772805b) (w 0x1dcc077873b0ea9 0xac01e84b316d2 0x3343bd402b805a 0x1e040158005005b))) (q (q (w 0x2ca4097884a8057 0x28f42788c6f10c6 0x43c08b80a1143a 0x59462982e305d2) (w 0xac0028781047a 0x182419f82848057 0xf631b846708ca 0x1df202bc0bf0461)) (q (w 0x7fc0c4402b8056 0x18444a2869d110e 0x303423f80ef0c12 0xac26b86370ee6) (w 0x35c01e4063800a 0xac26b806318a6 0xf63c080050ad6 0xae01e89550055))))))) (q (q (q (q (q (w 0x24c3b985330ee9 0x1d54091892c807b 0x18e2598b690eea 0x224443585fd01e9) (w 0x18c34586ff0f8e 0x137426d839f0126 0x1dcc077802b007a 0x3bc0cc403d8f06)) (q (w 0x1b6271887480c7 0xfcc02c834506fd 0x95c432800e80b3 0x1c140d481850092) (w 0x4643ba819d0506 0x3bc24b84ef09e2 0x12cc26e80930efa 0xac3b9803d00c6))) (q (q (w 0x98c21c81ce807b 0x12611e861913ba 0xac31a8a550ee9 0x27f2043c7830126) (w 0x1ae41fa83fb116a 0x8f40b280f109f6 0x28624b805705e2 0x21e002803d010e)) (q (w 0x10dc37587210e45 0x18644ee806d1652 0x1c7407c86b28167 0x2cc15686630dd6) (w 0x1acc49186ea8167 0x10e44b0405780ae 0x15c0598c6d026a 0x101c178816505d2)))) (q (q (q (w 0x1df202bc23d0afa 0xa440db4087810e 0x26427d804901da 0x126174857d07fa) (w 0x31fc0c1840f0ea9 0x1e0c44887770d42 0xac5b480490eea 0x12cc049803d000a)) (q (w 0x21c26e84db073e 0x1df4002803d0142 0x135c0318772807b 0x14d4002878300ae) (w 0x1dec01e802b080a 0x28e2015c005019a 0x14063811f004a 0x5143be802b0f06))) (q (q (w 0xac0a240258056 0x28f416e864c807b 0xf2c34b86410cd2 0x18dc27884f50966) (w 0x47c24b861914d6 0x9432e82f30d56 0x182c5514025807a 0xb8c17486ea807b)) (q (w 0x96012877c8093 0x182432b870d073d 0xac033802480af 0x18e00f818e804b) (w 0x1401680250056 0xfdc15040058ef2 0x59c06c8132804b 0xae11e816518a6))))) (q (q (q (q (w 0xd5427d86671355 0x30c38a8a311156 0x115c37586f1035a 0x25bc6298d1d17d6) (w 0x38c25f82e905c6 0x8f420386d90afa 0x19e327809e805b 0xc2c0c682a71155)) (q (w 0x21e10280e3120e 0x132452d864d0bad 0x26611e84068127 0xbec0e181eb0049) (w 0xac4012c11f05a6 0x2ce09a822e8143 0x1eac33d80451279 0x2d84646404590d2))) (q (q (w 0x123405dc467171a 0xff459184f50966 0x1edc3d787b1023e 0x2fe355862b084e) (w 0x18dc1098b8d0105 0xa9c39c4083884e 0x111405e83bd13ba 0x30e31584ad170a)) (q (w 0x109c06184c10105 0x114063c651000a 0x1431b86ab017e 0x12cc04a80ba808b) (w 0x18dc27a8b23091a 0x47c1fe8005084e 0x1143db87af0f62 0x2bc1094045831e)))) (w 0x25631b8b990982 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8052374135008961297316442509058089),(1,6980034645),(2,2089172),(3,76775866388575340004229286),(4,968391030826131496),(5,8523427206779434082451),(6,140203169316904),(8,109959686316085),(9,1012666387638228292889693560853),(10,109964049170504),(11,6571768138067387896639742546640969),(13,184100156506121500072422143548663819764431496680120352),(14,3837359656631307509765),(15,1581108),(16,123709488275657),(17,90720447922322),(18,4612122907727779823669),(19,1148544911525994536),(20,76170813164884436544454726),(21,3837386668333332791337),(22,37782510923166812123602985),(25,2535558723118049104396336234971180),(26,1031427681042202664),(27,140202833797313),(28,963886880704430134),(29,16980287575),(30,77078319199900433626169523),(32,30831187460376647055089704),(33,12282044551),(34,77077507511631043735584950),(35,56630687997993),(36,26575560748),(37,15369674953),(40,468422194901426183),(41,9195020328),(43,9408970008107035582668),(44,468417796855111687),(47,463924092832391175),(48,9664471132),(49,450612),(50,77380587633862830148198610),(51,20771297020156281809093014701459259397),(52,110510113611816),(53,100609676443681),(54,8052403840430714881346622436982788),(55,9195003944),(57,15100207189),(58,9731907624),(60,13490004008),(61,604179122219355581139994992693),(62,272378243665860954894954201104),(63,9408879926766491590696),(65,77078245408419439179374792),(66,1139534415010627648),(67,633883636688261053600795861033),(68,9076843046387410673871),(69,127008022913064),(70,968391030826524807),(71,959366782899519542),(72,3320765255824458596401),(73,171523084225210292159041166426449969004588),(74,1148557007630541001),(75,75566940623001156504936500),(76,562980193548214313),(77,62871743399174749788635270),(78,963886881375584320),(79,309511305987302251089151295506),(80,563003284634738741),(81,7933059333877411152004),(83,378322711207911430),(84,1044926384022028328),(85,77077544427636639535652904),(86,10134659209),(87,9335052418626105188551),(88,1148544363515273416),(89,19275915559570245102448044143702089769),(90,8322211925),(91,100067571884085),(92,1040449724912550020),(96,963886880704495670),(97,76473782422044333184573493),(98,1148544913002537000),(99,77078356088880032138059829),(102,5839167529),(105,117107988668468),(106,1148518521837223976),(109,1787980734951661572),(111,1573046),(132,963886880704684128),(134,37782769249643088570753077),(141,139102583701558),(142,1008916274741043296),(144,6752183940747769995358),(148,77077507516134644034158792),(152,1040457422434017320),(160,1139534415145738326),(161,20771662145629687898235009975072440364),(162,524340),(163,95118829854760),(164,125905692565544),(165,90718635196456),(167,1040457422299242536),(168,140754602909911),(169,604183958513249633632395526277),(170,139646366089276),(171,68723436593188),(172,1035946126091026615),(173,574473094121325366181831811112),(175,1148557008100319425),(176,56630217924649),(177,1135030266232520913),(178,30239925542919),(180,8449622212786879537238),(181,468430992672481327),(184,1040449724912951336),(185,117112081981492),(186,100617059360808),(188,127005338427432),(189,100616522227752),(190,127005875298344),(191,127004801294376),(192,563009331411722260),(193,1040449725382860996),(197,128108541542441),(199,1572919),(202,666601471106318388),(205,9664471073),(206,17114259603),(208,1040449723704688772),(209,128104984256552),(210,1153045214430617760),(211,792724804889280552),(212,118210990366880),(214,215419098289421144135301373970),(215,1044931881714384936),(216,1044931881580167208),(218,64379912066943372080095273),(219,4575080794195117850668),(225,562985691106353184),(227,140203706310878),(229,314474552489441285133971152949),(230,106114751766568),(236,120960574742580),(239,127008023134343),(241,138554371612844),(244,77078319195390784066453545),(246,117111478468741),(247,255033179546553311831286497284),(249,4612154448317528793129),(251,106114751782952),(252,9298059801251319365664),(254,128108608659496),(256,128108474212392),(259,128108608430120),(260,128108407095337),(261,563013729055580180),(262,15100813328),(263,128108541313065),(265,1108007568553976006),(266,53332488675393),(267,562993938785738793),(268,609136020865038153478327918729),(269,68725987041312),(271,1044945627757707304),(273,468430992605634639),(275,16577388670),(277,117110606323764),(278,8707894651364685938852),(281,1044945626281066536),(282,1044945625609961512),(283,100617059221544),(287,287233221647558180357093531668),(290,141302345244854),(292,117110270591123),(293,12282388532),(294,12550823988),(295,1013427027099820072),(296,1148518521837371432),(298,1148541614333370551),(299,109960827248721),(300,88517196349527),(302,73752776990707732131659828),(304,32988905898004),(308,8523219990610918957096),(309,103365100077108),(311,7858875982535073374249),(312,1098976176620339252),(313,16980295893),(314,135252212367412),(316,1040457421293019176),(320,8523301091694068432936),(321,12282282134),(322,5172633486054134205238603736866857),(324,118209782013992),(325,38388006981257641977372737),(326,37782363308647188701167620),(329,9408875429215654707393),(330,7858875980883390013481),(331,959335446885081129),(334,2080950),(335,1148541614803345601),(337,1013427027100229672),(338,4361245480440631920808846766284840),(341,138550679928897),(343,7858875989132344860732),(345,495449290224042025),(347,77380661434350473288786113),(348,117107988676740),(349,468430991934496847),(351,12282028072),(352,64379912048927321551724597),(354,623989487800172853595538489480),(356,7932924192898811756647),(357,171523084306344884449166919560154700955689),(359,1135011022429847605),(360,117110270591112),(367,5192928282312361408478013262774312),(378,8523364136588206456872),(379,1031424929914322984),(380,125905154768936),(383,1031441421179740213),(384,4612154448320548741165),(391,5111699598719534606098495716499497),(398,134151425646644),(400,9445881507353623863456),(405,562985691106377745),(408,9799016488),(413,66498779337648090234650756),(414,14429904948),(430,60480388079689),(433,563017027187785773),(443,1491009),(450,16443170982),(456,76775866352537745550262422),(457,15100813376),(458,468396903785209861),(459,224306412503116),(466,572014334193680454),(469,9408884439714182652111),(479,1148548761762848934),(487,69827377619015),(491,968384434159108228),(492,68726389776452),(508,1040449725718405255),(514,140204712927447),(515,562979093835259945),(520,1139528367697477686),(547,120960574849172),(556,67625804152854),(567,37480722248663321169739820),(572,15436677225),(576,8449599697538059485390),(579,125906363392052),(585,138003005079700),(589,1031442526463230085),(594,9445881522746920943823),(602,563003285842878544),(613,7858979576871576707132),(617,106115557081140),(623,100615247167620),(624,4686035998007666155573),(630,12885696545),(637,6510313552),(655,69827377815639),(657,116009483796532),(667,38388006931717495716503634),(670,75566940564456010818404530),(688,4280108551391263760425),(690,56631426146377),(700,3800484189480675614761),(719,1148541614467752086),(720,2352982366807522817978800435101716),(726,69827377799260),(735,6752080344761731047497),(736,77078097870500594793889958),(739,990909030104334388),(742,139654017433777),(743,69827377766485),(752,125356607717481),(771,1035937878343753792),(792,16443547700),(793,16443416628),(823,1153061707843354843),(825,2535588431865418743148354831089696),(834,1098995421161267333),(836,959381633353982085),(839,127008962437172),(841,117110606282804),(857,218254266122244),(861,4612140932571314167849),(862,1491071),(865,9371513496330056687701),(870,46733271146501),(876,391843407506776071),(878,26575642668),(881,120960574595205),(882,3350823),(884,140202833797267),(885,217707194990636),(887,222105241501740),(888,224854020571180),(891,139651399532649),(897,140202833617084),(898,127005875339414),(900,3252549),(901,28412966872745217745797124),(902,1040455223410835663),(909,222657145061452),(911,217709342736460),(916,1013427027972497541),(917,117111142899764),(922,109963377451062),(927,138553499295951),(928,37480722248671019093557292),(930,567040920524285335530618921010),(932,125357211328576),(933,1031448024021835924),(934,118209782145156),(936,1040449725718257799),(937,138542827675701),(963,1013427578131185728),(966,1040453574143320214),(969,633902372972501823684086382614),(972,57181517430831),(974,139653010940109),(978,120960574365829),(981,14295408692),(1028,463922444504809545),(1032,1148541614803255489),(1034,463922444504735766),(1039,105562780344361),(1044,138551350501429),(1047,71335183677961896652873934),(1048,117112082825268),(1049,37782916828106974120386613),(1061,30240126828564),(1073,3320765255823988736044),(1076,120960709206068),(1077,140200014921878),(1078,68726724976693),(1079,1148541614467727495),(1081,135252212367507),(1084,1044947826982305928),(1086,118209782218887),(1090,9335052421375286984858),(1094,139103657705574),(1097,563005482785480745),(1100,12282159236),(1101,77378373619188434813231124),(1103,463909248217456662),(1105,3984965145965395329103),(1106,35738154696721),(1109,32989040255012),(1110,76171329691790631067287748),(1112,139100905914420),(1113,522450545815232548),(1116,123709353992325),(1117,77078097834466848898662572),(1121,4612235521360111845453),(1126,1026920778988101686),(1129,562985691106377760),(1131,4990044759106894365655393764933680),(1135,1143967637505220663),(1136,1107986125325435030),(1138,6912925781),(1140,436889300727308296),(1142,468427692459999300),(1144,69825968341039),(1145,1139534415213011078),(1149,1098976177224319028),(1150,118211795779636),(1151,8560329707621518287023),(1155,30240126844950),(1157,138552828133500),(1162,8523260544995784310824),(1163,1108007568553975958),(1164,68727664451629),(1166,819734301381148721),(1167,120960574455877),(1168,1098996520874180756),(1172,4058752127208035762198),(1173,563003286044237856),(1175,69827176489054),(1176,8781695141206782714022),(1178,1026926276545781801),(1183,15436906601),(1193,1144038014773264510),(1194,15101247700),(1198,1035951623716372582),(1202,10738647173),(1203,117107921231941),(1204,468414497984487432),(1207,53332421566486),(1213,16913170549),(1214,463918595878494230),(1224,127008492937348),(1227,1148536116775346377),(1230,1139528367697559616),(1231,59378527240209),(1238,824228557710147671),(1258,1139534415213010996),(1260,117109935079476),(1261,968391031362986036),(1262,32989040254996),(1264,563000534513369133),(1267,14647138180724011745284),(1270,17047142465),(1272,117107988676660),(1273,9372085527150213128245),(1274,139653278580841),(1275,125356540239926),(1276,15302459497),(1279,16913301621),(1292,3136320334185749331972),(1304,224306882363473),(1308,35738154770464),(1311,522470889196527684),(1325,38085258954455229361668140),(1327,69827377799228),(1334,1148555359906676951),(1338,1040453574143418569),(1351,15235211414),(1352,4280113054993441464356),(1355,8781695141208057897161),(1359,108312969494662),(1360,1144040764491153513),(1361,77078319285472674971369664),(1365,76171329655755785862004884),(1388,70126110207819738898301060),(1389,70125962606845551457730696),(1391,70126110207823587592184006),(1395,139654017458350),(1397,53331616145440),(1402,139103053717710),(1425,53332622778400),(1429,53332153114679),(1430,57179973722149),(1442,53332622934089),(1444,53332153073729),(1452,563003285842878496),(1456,1098999269653364869),(1459,423386197420032007),(1460,6510329873),(1461,43985364631620),(1471,1108003719927685270),(1474,1098995421161300116),(1475,1148544913002610895),(1476,1031444175731146949),(1478,1108007568553951367),(1484,1139528917520589001),(1499,1153045214564843713),(1503,127008023060627),(1507,7674732831760427630725),(1512,110513200824455),(1514,752158319288533062),(1519,13221675141),(1521,122060220833975),(1524,70126110207819738898407560),(1525,51682885427219),(1526,117107988775046),(1530,127005875388582),(1534,589329584920792348176835461254),(1540,14295408774),(1541,53332622778385),(1562,140752589430960),(1574,2069038538596132681390505773563943),(1577,463901001746030614),(1579,9002970482455312908436),(1586,122602056654880),(1591,1837521980522930254),(1597,9408979023553500029150),(1602,4058752127208774099017),(1604,40545916528959928319303275651009159238),(1608,168797335660611563254209177688466352390150),(1615,123708011348104),(1617,139652338819167),(1623,53332622811168),(1629,1144037465621504206),(1646,572024230133956687),(1654,120960574890117),(1655,124807187751066),(1658,963883583378350217),(1676,118211795378312),(1677,118209782218888),(1678,51682885550135),(1681,53332622778433),(1694,35738154827793),(1698,563006585048571945),(1718,60480119504941),(1721,30829748429675369062522886),(1725,20771662175346294429489467143334772780),(1731,572014334193680422),(1732,51682885427238),(1733,468430991934283783),(1735,905332389907071057),(1774,1572991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x23c3de82b1055d 0x34641eb40bb8f5e 0x58c0188389017f 0x2f409684470786) (w 0x23f403c89dd1156 0x23f405d8829064e 0x27fc0a8839f064e 0x12c49f80950d56)) (q (w 0x140228373132e 0x3c03483888063 0x171c395816307ae 0xe7c193842713b6) (w 0xc40ac8004808b 0x7b405f846880d3 0x1a421380ef00f2 0xc631b80050062))) (q (q (w 0x3024007849b0f71 0x109c43782af0dd2 0x17dc320807a80d3 0x109c158806914da) (w 0x1431b821307ca 0xf9463d82ab0c36 0x2f8c31b80050426 0xf643e44069800a)) (q (w 0x29b42498311066e 0x1f343748c09001e 0x21bc23c80690f96 0x109c09483e518f6) (w 0x1a631b80050426 0x1dfc19b86e9001d 0x18cc490831107b2 0x14213886f0f56)))) (q (q (q (w 0x31ec03487830f02 0xc4094821307ca 0x1ee00284270c6e 0x2ee109800906dd) (w 0x1a8425240bf8c6e 0x247a065c4270f7a 0xcfc60488ed0e7e 0x1fe43ed82130012)) (q (w 0x18dc05f80cb018e 0x2fe23c807b000a 0x1ec31b80bb0009 0x20c2fb8aaa8177) (w 0x109c0048c090107 0x197405d839d000a 0x1ec149807b017e 0x22ea05dc00517c6))) (q (q (w 0x7a05fc1cd03ee 0x18203dc07b0176 0x33b4011848d0246 0x3c03c82a5019e) (w 0xc43b980e9000a 0x265c05f80050042 0x840188427171a 0x1ec0028637122e)) (q (w 0x1ec00280210efa 0x25a011c00517c6 0x12c1eb86570a1a 0x8c31989db008a) (w 0x844cb809508c6 0x14213863700f6 0x2e1c57a8b608047 0x11631584271322))))) (q (q (q (q (w 0x1eba030c0050046 0x124c551407b8142 0x5400288ed0622 0x1fd415882c0812f) (w 0x25c3e387b70ff2 0x264419f80cf029e 0x8c53a86370426 0x20ba030c061000a)) (q (w 0x2dc442839f0b4e 0x142c3288af50a7a 0x25c35582de812f 0x15644fc850b0756) (w 0x29d4213863700c2 0xe7a030c0050046 0xa9419983030cde 0x13d424686e3088e))) (q (q (w 0x77c53a82570ee6 0x48c08c8427170e 0x2644067806f020e 0x1843be80050046) (w 0x241c0ae85c080c3 0x170c1b2846d01ae 0x1be00284270c6e 0x1ebc46688330f71)) (q (w 0x152405440978f7a 0x25c483815d0d3a 0xe7c25084470622 0x33c0a7872900ae) (w 0x23cc4c883311172 0x84c43780370dd2 0x8c213870d0c6e 0x14030859f01ae)))) (q (q (q (w 0xe7c005800e80af 0x15c4fc8169029e 0x1144030886f0e1a 0x140118a75084e) (w 0x15e05e81808017 0x2e0028be30015 0x264401e814b13b1 0x140058023008a)) (q (w 0x97201ec00b003e 0x18cc213886f0e1a 0x14011800b007a 0x8e15587cc8017) (w 0x2ff201ec07b0f61 0x35c483815d038e 0x109c31b81df08ce 0x186037800514ea))) (q (q (w 0x1be01180c70ee5 0x57c0658c531005 0x2c23380d700de 0x18dc5c6821306de) (w 0x20a037c005084e 0x119c074800f019e 0x18dc2138b8d0162 0x1be037865d000a)) (q (w 0x9bc46682850ff9 0x1a742d880290baa 0x62c2fb838f07de 0x12c342832d00e2) (w 0x3c2be806f012a 0x119c5c6833f01d2 0x1421386370426 0x259c27d40298016)))))) (q (q (q (q (q (w 0x15f43ed83fd11da 0x15f413787b880df 0xacc0c888e880f7 0x1842d882970fae) (w 0x114037807b120e 0x119c06b8213067e 0x126c1048637084e 0x29d40058991019e)) (q (w 0x1fe2030c0050052 0x126c03087f5052e 0x140228991019e 0x145f180290016) (w 0x1dfc14a87748053 0xcfc18888ec808b 0x18dc002821311fa 0x54014800b0b02))) (q (q (w 0xa400f800517c6 0x118c0578782802b 0x142138637002a 0xe7c32b8aa2802b) (w 0x197416c87cb06ca 0x227c3d58633170a 0x109c233801501ae 0x14109833f0052)) (q (w 0x7c3b9800b0c6e 0xb643e040158052 0x2f8c00a4029803e 0x8a00ac77d000a) (w 0x8e00a8405006e 0x4941c9881f11a5 0x12843d281070232 0x33c034870d073e)))) (q (q (q (w 0x2c374800f1172 0x54213886f0042 0x5401b8023000a 0x4945e3800e8047) (w 0x1dcc44f87690dd2 0x167c06b837d00ba 0x248418883db07ce 0x2e141cf870d067e)) (q (w 0x27c431984490942 0x18dc109886f0046 0x542c08005084e 0x8c014400b8016) (w 0x54010800b0f62 0x2e0028be3000a 0x1eba00ac2b700c9 0x135c25987b71a46))) (q (q (w 0x194406140218016 0xb643e64023800a 0x109c01080230053 0x137426d839f000a) (w 0x1a8400a40218016 0x562138651095a 0x8e68c8bed020d 0x302c3b580750246)) (q (w 0x8400a87f90012 0xe7c26b84b3000a 0x8600584dd09b6 0x3bc0ac817d0505) (w 0x8401bc373000a 0xe7c25688688043 0x1400584dd09b6 0x1eda010c0210f06))))) (q (q (q (q (w 0xdcc01082d9007a 0x863ba800b09ae 0x4640cd80750045 0x2c25980051646) (w 0x135c00280090efa 0x8601b80210016 0x8e3a68873001d 0x18cc21387ab1709)) (q (w 0x136c1cf8021006f 0x86002800b09ba 0xf62768c650015 0x1e0a02ec4ed1645) (w 0x137426d839f002a 0xf601e800b000a 0x13bc3bf848d0901 0x1421383fd04de))) (q (q (w 0x160401e84db09ba 0x8600584b30042 0xff410b8033047d 0x8401b40338416) (w 0x2c26e84db073e 0x2c26b877d000a 0x2e145b082b88043 0x3140ef87db0c56)) (q (w 0x1bc4518403d884e 0x86c16981c305ba 0x123401e877500c3 0x1401884f109e6) (w 0x136c1cf84d70966 0xc6010800b09ba 0x7b467684610589 0xc9c03c80a3007b)))) (q (q (q (w 0x1421380150fb6 0x137426d839f09ae 0x1dda032c0210016 0xf400740698042) (w 0x1a419380791a32 0xe7c26b80050012 0x197400584dd09b6 0x28e2018c03100ca)) (q (w 0x1ddc5cc87cd0ea6 0x2c26e84db073e 0x12c02280050042 0x3a01ec00500d2) (w 0x77c5df81830d12 0x1dd2022c327084e 0xf401840658562 0x3bc0f68022807b))) (q (q (w 0x200c18785610f7a 0xc430d8637008a 0x843ed804b0ffe 0x136c1cf803d002a) (w 0x56002800b09ba 0x1a402582970efd 0x560188015000a 0x26c07f80810571)) (q (w 0x103c1c4836108c2 0x1a4193819b00ee 0x137426d839f000a 0xdc00a81190016) (w 0x137426d839f000a 0x135c3be40158016 0x1e14005c0150016 0x8617087c0802b))))))) (q (q (q (q (q (q (w 0x52018c1490361 0x22c3c04037898a 0xdc3b980ef0242 0xbb400a4037802a) (w 0x11e201bc037002b 0xf601b87350116 0xdc176800b0ded 0x4c21f4037807a)) (q (w 0x16c50c83970876 0xdec1c083a10686 0xbc1888339147e 0x11ea009c52b0a52) (w 0x192c14c84b7091e 0xc6423787411432 0x150c0c883810626 0x164c00985050aca))) (q (q (w 0x584159835d1ada 0x143c30d805f0b66 0x4e32e862907fa 0x1e0400985cf0f05) (w 0xdc3bb8785041e 0x15e43bf40138016 0xdc00987810eee 0x31bc02c806c8027)) (q (w 0x6dc37886eb0d9a 0x131417384ef11e2 0x1c140e082f307fa 0x1dcc30d8ddd01de) (w 0xdc00987850b9e 0x4e00a87770016 0x1baa01ec1fd0a55 0xcc2022c2ad056a)))) (q (q (q (w 0xf740c140598192 0x6843c6839117be 0x2efc1af863b01de 0xc6100803080b7) (w 0xf2028c0511ae5 0x153a01ec50b0c5e 0x17e285817d03fa 0x183411681a3105d)) (q (w 0xc82034c62f088a 0x2e24034406d8d46 0x204414f81a503c6 0x24c2034c1cd024e) (w 0x39c198406f8b86 0x49403a82d080ef 0x1f74025880080f7 0x124466e871a8103))) (q (q (w 0x16b42ca86ef0932 0x17a041c643055a 0x2234401405f8c7a 0x25e1398782812b) (w 0x26e1a387931029 0x1f9a051c1410f89 0x28c3f84085810a 0x1eec01e87b88147)) (q (w 0x9842c98595025a 0xf63d782b10302 0x2be08980010db9 0x2c63fb80370fdd) (w 0x2de3da800b0f7d 0x2ee402800b0fdd 0x2fe3e7800b0f89 0x212a061c11b0f79))))) (q (q (q (q (w 0x2022062c9dd0392 0x17a41468c8507aa 0x27841b181390bce 0x362c06288ab01ba) (w 0x31615a8569047a 0x8f4062845906c5 0x28c3f540c5868e 0x21604287e08147)) (q (w 0x31e400800b0fd9 0x3263f182790f65 0x32e3e9800b0fb9 0x33e3c2800b0ef5) (w 0x13ca068c0050fd1 0x20a06cc4bb0576 0x24642be889303e6 0x17ac48c40838c86))) (q (q (w 0x2a4405940dd880e 0x15dc09a861b0d76 0x38620e85368167 0xac42ca80570995) (w 0x12fc6268d8880af 0x17a46bd40e5847a 0x186c3a240e98a7e 0x3c6005829c81db)) (q (w 0x3ce3c0877b0116 0x242a07ac2b114bd 0xa8c3a440f993e6 0xe1462b40fb93ee) (w 0x226407b832d01fb 0x1e40be82d10506 0x30240bf815a81ff 0x3fc3d7824f193e)))) (q (q (q (w 0x1df40088079040e 0x43e07982e105da 0x1a2c22880f501f1 0x1e414040f581e6) (w 0x1e1c084801101f3 0x114408787e301ea 0x3d6079877d00e6 0x1bc11a87291131)) (q (w 0x5f42ac89f90bc2 0x1ee44fb8056821f 0x27d2088c4510186 0x89469e410f821e) (w 0x25c15880570ece 0x344228807b021e 0xb64088410f80e6 0x1cc07a80d1021e))) (q (q (w 0x36a087c0f30efa 0xd042668b6b0636 0x21b42ea86eb14b6 0x10044cf8211043a) (w 0x1f343ae87c10b2a 0xa8c03d80ff0f92 0x344087803b01f6 0x3cc3be80f500e6)) (q (w 0x49c03640db8ee6 0x27d44fc874901f7 0x1f3403282c081ff 0x3cc01d80658f92) (w 0x14207dc77d01f6 0x1f6c48382e305d2 0x4ec26580d70ed6 0x327c08080750efe)))))) (q (q (q (q (q (w 0xa9c4ee88b3017a 0x3ec03281270e06 0x43c06d80ff0f0a 0x186c07a80d10076) (w 0x146079877d00e6 0xf9467a88ff035d 0x5f402f8279000e 0x1e28581fd0c7a)) (q (w 0x19607982ff00a1 0xbea003c0ab000d 0x2ae08c8125123a 0x15403a89690eb5) (w 0x3d6112832a81b7 0xc4405580db020d 0xf405e874b115a 0x30c04787350562))) (q (q (w 0xec28581fd0a1e 0x1df400382f30c5e 0x3cc22880510096 0x164082403d85b2) (w 0x13c2a940598202 0x18d43c2404f82fe 0x2eda027cc09009e 0x22631a84d90112)) (q (w 0x1f7437b89690ed9 0x1124250839f0112 0xcc403a83110856 0x1d2c64f88ad00aa) (w 0x1dd402c8245009e 0x19401e80070726 0x114401d804b0c5e 0x142c0fe80f30efa)))) (q (q (q (w 0x1734119403d80a2 0x5f402f83e5000e 0x7f428780390192 0x143f482ed000a) (w 0x1cc2288051007a 0x229201cc0f30efa 0xbb43dd403d8232 0x1ec07a8768809f)) (q (w 0x1df4228895d012a 0x1eea028c0f30072 0x14601c805105b2 0x1d418889690ed1) (w 0x1ff464f80ed00aa 0x1f644ee82c1017a 0x1c0c0368479054e 0x1eec11e82ed100a))) (q (q (w 0x1443e581270546 0x1df401c895d012a 0x15a01cc0f308a2 0x14617080c70ade) (w 0xfe410f832d0171 0x33b202ac20706be 0xa0c037889915ea 0x1fc4170817d0fe6)) (q (w 0x81c02880550f6a 0x3bc17a810280a3 0x13d425c801a80ab 0x28408f8aeb09e6) (w 0x5f431e80c70c36 0x15200dc43507fa 0x6a02bc7511812 0xb8405b80cb13f2))))) (q (q (q (q (w 0x22c003401b80a2 0x6c02582e1016e 0x182003c5350072 0x12fc5a481f9023e) (w 0xec29a8039023e 0x444003401b800e 0xbea028c01b0096 0x6bc08c82050ea6)) (q (w 0xec028817d05a2 0x6c1038079000e 0x29c132400785b2 0xe200dc61b04c6) (w 0x2d9c38540418082 0x8f413282630032 0xe425f80518c36 0xad4072803880bf))) (q (q (w 0x1e0c21a805f055a 0x14d4067805f8076 0x1f0425f805c80c3 0x17629a8039000e) (w 0x1743b9807f0f09 0x3f202ec45100c2 0x39c07580f7153e 0x1ebc05482d10506)) (q (w 0x1961038079122a 0x194037c2810ee5 0x1c030805d00f2 0x9c04587f280bb) (w 0x18402e80b7017e 0x1761768027800e 0x9c25e82690f5d 0x1c02e85350072)))) (q (q (q (w 0x9e008802680c3 0x174013807900dd 0x15c3d7402780c2 0x9c3bd40578f8a) (w 0x302402a877280c3 0x17402b80610012 0x1f12003c007004e 0xb643e7400985c2)) (q (w 0x9e1768007000a 0x143f48b2b0fe5 0xbb400385350072 0xe740858cee80ab) (w 0x2b9c56d81bf152e 0x6c40bc81cd05fa 0x41c01781230152 0x2fa456f821f15b2))) (q (q (w 0x81c5df835f10f2 0x15401b813100f2 0x14d401c84e5004e 0x1eca013c007000a) (w 0x9c13487af09c2 0x14d401c84bd000e 0x156170899c805f 0x1f3c3f986c30429)) (q (w 0x14d401c80050fd2 0xbc4854057800e 0x15c0048057000e 0x26003805700aa) (w 0x1efc00180f90ded 0x1c00287e90fe6 0x44017c009004e 0x1ecc2e7890a80ab)))))))) (q (q (q (q (q (q (q (w 0xe402a80f90822 0x2401380070a6a 0x1dca003c77b005e 0x9c003803702e2) (w 0x1f2a003c5350072 0x1f02004c00705b2 0xb6425f80e3102a 0x11640a140098012)) (q (w 0x31407184cd0992 0xd1c68e83470f32 0x1c16c86070f82 0x2401d80290072) (w 0x1c02087d88013 0xa625f8d1c804f 0xba4074402f868e 0xa422b8d8912de))) (q (q (w 0x186c17184bf01c6 0x9c00384790446 0x22cc2738b2c8083 0x1044f082b500a2) (w 0x10d4003861b08f2 0xbc3ed4041847a 0x9e01d80270082 0x12343ee80690fad)) (q (w 0x7bc4f080c50276 0x22cc14780a50032 0x73415382cf0662 0x2f461a8309193e) (w 0xec11e861b1136 0x66093805901ae 0x1f6a017c00708f1 0xbc00c88070136)))) (q (q (q (w 0x49c02c80d7048a 0x2401380390efa 0x263bd82770076 0xd341cb85e91185) (w 0xa4378845712de 0xc0417184bf01c6 0x1dfc2ae850702d6 0x1b43c240198c36)) (q (w 0x63c004877d024e 0x9c00c8782804f 0x24025803b00be 0x1dc02c40098ef6) (w 0x943ec401985a2 0x9615880070072 0x24ac46980d90121 0x12fc08f82d3195e))) (q (q (w 0x9e3ba80250ac6 0x1ec00c803d0ebd 0x11e4158810d0f62 0x1dd401280270efa) (w 0xec3c18009000e 0x12c0048110804f 0x137a014c775004e 0x126467685a1017a)) (q (w 0xac430d8673091a 0x12ec1fa84f2805f 0x46403c8b59005e 0x894106402f8032) (w 0x6408c82b105f6 0x9c3ba802f0efa 0x9e01d87830052 0x1e02014c0090ee5))))) (q (q (q (q (w 0x2f541df403d800e 0x24a425985ed0b62 0x1ddc1a3881512fa 0x54a01ec03d01ae) (w 0x51c0d8858b066e 0x94454785fd039a 0xcc4007803d10d6 0x1c15f819d1812)) (q (w 0x11e401380290f0a 0xdc46c74029800e 0x33b4246873f09ea 0xafc0ce800f065a) (w 0xa8c3be8079000e 0xec3c280190232 0x9c00480290ee6 0x147c01c40098ef6))) (q (q (w 0xa635e8008804f 0x9600380250f95 0x62010c5bf0041 0x843be82e10726) (w 0x660148009004a 0x24013802f0ee9 0x26b200cc0290032 0x26b43c04021897a)) (q (w 0x64151877d097a 0x1e0c0148009000e 0x1df2004c77b0076 0x1fa44a987bf11be) (w 0x660038009001a 0x9600c8007009d 0xbb43d980e10181 0x6400484bd004a)))) (q (q (q (w 0x9600c80090212 0x6401282ed0185 0x1fa447288048033 0x960038009001a) (w 0x272013c5cf0fc9 0xb8425e87c301c2 0x940048007004e 0x1df417087868053)) (q (w 0xa601280090052 0x242c4ce82e10049 0xe2014c0090052 0x940048007004e) (w 0x6426789ac804f 0x212013c027004a 0x9c04a80b50042 0x64012802905e6))) (q (q (w 0x1fca00cc0070012 0x344aa877d0b9e 0x1c00c80090fbe 0x6417087f28043) (w 0x960038009001a 0x34013c2ed0fe5 0xa60048019000e 0xfc0b786e51461)) (q (w 0x361c177807d0c92 0x16cc5b4892f074a 0x343f98ca305ce 0x9405180070fde) (w 0x8401480090032 0x1c00c87ef0ac6 0x363b980150013 0x3407980ef0591)))))) (q (q (q (q (q (w 0xcc200ac00908a2 0x3bc31f80070432 0x33a00cc009001a 0x560048451002a) (w 0x862288ddd019d 0xb243c040258012 0x1e400c402981de 0x3400481271a36)) (q (w 0x7340184019804a 0xa0c49f817511c2 0x3bc31f800700f2 0x540128009001a) (w 0x2c401b811c801b 0x242288007001a 0x3c2003c019002a 0x49c0d440098052))) (q (q (w 0x24067400d8042 0x3c4006805b08a2 0x26003857d0016 0x302419d87a50205) (w 0x2345bf879d1976 0x3bc31f842717c6 0x340098778801b 0x24010800b09ca)) (q (w 0x8a004c77d01e2 0x24093896510fa 0x3c4077863f0042 0x25c004c0070afa) (w 0x22ac648884a801b 0x12f41728beb035a 0x1c175823d0db2 0x218c38480168027)))) (q (q (q (w 0x5615680450cce 0x634384832511ad 0x6c483804902ba 0x126424880151166) (w 0xba41fe801d09f6 0x1fb4025850b0fa6 0x18d411e8165086a 0x1fcc04c802b0176)) (q (w 0x24003861b05da 0x5414b8006802b 0x116c1e781ca802b 0x1acc1ca827d12de) (w 0xb945f586eb013e 0x1b6404c82eb097a 0x1a00bc007047a 0x5621a8015005a))) (q (q (w 0x279a00cc0090ef5 0x1bac0718beb00ce 0x1c04c82e905c6 0x20403687768037) (w 0x1334049401d824e 0x7412280870036 0x38c17182e918a6 0xbb400c81270132)) (q (w 0x543be800704de 0x1c7a00ac00d01be 0x32241a383410002 0x65a2848d0932) (w 0x9a00ac0150ee5 0x2400a80c1000a 0x5c16d80128037 0x1df400d80cd0fd2))))) (q (q (q (q (w 0x540608005000e 0x2400a89550012 0x9dc08680ae8027 0xac451c80dd0026) (w 0x12c3bb8019000e 0x1c179800d126a 0x9dc25f8000801b 0x6400384b50026)) (q (w 0x17b425d88a28003 0x35140ab851d0596 0x4d4041859503e6 0xff400c80070c36) (w 0x2f44038800e802b 0x96400bc24905a2 0x1dfc05981b50cce 0xc00987770096))) (q (q (w 0x25c00c877d000e 0x614141401b8012 0x302401980eb0f02 0x12fc0008b45017a) (w 0x64003861b0026 0x25c00d862f07fa 0x1dfa000c0090efa 0x25c00d8001002a)) (q (w 0x1e12000c0090efa 0x1dd400b82550022 0x4c00680010726 0xc3bc40018032) (w 0x1c2be80010032 0x33c16d87728003 0x13b427a400788a2 0x123400387c107fa)))) (q (q (q (w 0x1e000801f10d2 0x1f1c3db82db0ff5 0x2754025801f000e 0xcf4000800b0f06) (w 0x40a003c0970002 0x3c02981a7009a 0x934166833703a6 0x148c138831d1062)) (q (w 0x197431887ab04d6 0x2600082f9000e 0x22006c001003d 0x18a004c001003e) (w 0x419e40118002 0x4600887728027 0x7640f4848d02a9 0x432e822b054e))) (q (q (w 0x2400380110d1e 0x10c05440078002 0x144f6400982f6 0x40a24011800e) (w 0x9c2008c011002b 0x406940178002 0x6e00086328033 0x92a00ec0010c61)) (q (w 0x4269401f8002 0x9600088fa8043 0x121a013c0011161 0x40ca40298002) (w 0xb600082748057 0x5ca017c0010d25 0x43d540318002 0xde000868e8067))))))) (q (q (q (q (w 0x52a01cc00105f1 0x4035403d8002 0x106000831c807f 0xbda01ac0010069) (w 0x411540438002 0x11600287f28003 0x740148041001d 0xa24007c0110072)) (q (w 0x24007401d8022 0x4401c80030ab2 0x8da004c01d0ef6 0x9c00880291132) (w 0xa2a007c011006a 0x1f7c068856312f6 0x4401b87e5003a 0x24003800f0fce))) (q (q (w 0x69c0568282801f 0x1f0c01081f702ea 0x10c01a8039000e 0x26004800f0022) (w 0x2012007c0130021 0x240088037008e 0xb84002800701a2 0x76007877b000e)) (q (w 0x272007c00f0ef5 0x114400687cb0ad6 0x240088037000e 0x5a003c00f003a) (w 0x2600d8019007a 0x18fc00f82890046 0x460068ddc801f 0x2fd200bc03b0f99)))) (q (q (q (w 0x3543f9401982fa 0x3c0198009004a 0x3e008801f0036 0x4400780130089) (w 0x2264113802c801f 0x26008801f0012 0x3440028aa10005 0xddc29a800f0012)) (q (w 0x1e12001c011000e 0x24002400f8022 0x7c00c8011100a 0x1f3a001c3770006) (w 0x260088003001a 0xc41538611005d 0x1d24019802b0996 0x1f1400b80070f92))) (q (q (w 0x2400580d10006 0x12001c00d0022 0xe0048003086a 0x88417d82a70001) (w 0xddc0688003007e 0x621a80150022 0x8005001d 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u95 := (R u31 Z1553 31)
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
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4147,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1171 85),(R u56 Z2030 56),(R u121 Z2936 121)⟩,⟨Z286,Z1381,(R u101 Z2311 101),Z3206⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1648,(R Z2486 u108 108),Z3604⟩,⟨Z980,(R (R Z1844 u44 44) u164 164),(R u60 Z2667 60),(R (R Z3954 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z63 65),(R u56 Z1200 56),(R u57 Z2074 57),(R u57 Z2953 57)⟩,⟨Z404,(R u85 Z1490 85),Z2356,Z3294⟩,⟨Z797,(R Z1734 u33 33),(R Z2566 u178 178),Z3666⟩,⟨Z1027,Z1905,Z2770,Z4038⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1245 57),(R (R Z2143 u44 44) u170 170),Z3105⟩,⟨Z479,Z1533,Z2390,Z3357⟩,⟨(R Z906 u17 17),Z1770,(R (R Z2615 u59 59) u179 179),Z3816⟩,⟨Z1076,(R u101 Z1939 101),(R Z2832 u53 53),Z4067⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z1309 u28 28) u154 154),Z2214,Z3167⟩,⟨(R u15 Z530 15),(R u31 (R u15 Z1563 15) 31),(R Z2432 u79 79),Z3501⟩,⟨Z942,Z1800,Z2651,Z3907⟩,⟨(R u85 Z1111 85),(R u101 Z1988 101),(R u57 Z2916 57),Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1188,Z2044,(R u121 Z2940 121)⟩,⟨Z332,(R Z1391 u92 92),(R u101 Z2322 101),Z3210⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R (R Z1655 u92 92) u95 95),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3635⟩,⟨(R Z985 u81 81),(R Z1866 u108 108),Z2689,Z4018⟩⟩,⟨⟨(R u65 Z68 65),Z1213,(R u121 Z2096 121),(R u121 Z2977 121)⟩,⟨(R u1 Z414 1),Z1501,Z2367,(R (R Z3315 u120 120) u124 124)⟩,⟨Z823,Z1750,Z2588,Z3690⟩,⟨(R Z1037 u92 92),(R u37 Z1910 37),Z2797,Z4043⟩⟩,⟨⟨(R u65 Z126 65),(R Z1256 u17 17),(R Z2166 u108 108),(R u57 Z3117 57)⟩,⟨(R u76 Z489 76),Z1544,(R u15 Z2395 15),Z3415⟩,⟨Z922,Z1774,Z2626,Z3825⟩,⟨(R u21 Z1081 21),(R u37 Z1959 37),Z2852,Z4071⟩⟩,⟨⟨Z177,(R (R Z1314 u28 28) u154 154),(R Z2220 u108 108),(R (R Z3179 u64 64) u190 190)⟩,⟨(R u76 Z542 76),(R u31 (R u15 Z1570 15) 31),Z2439,Z3519⟩,⟨Z946,Z1811,(R u60 Z2655 60),Z3911⟩,⟨(R u21 Z1130 21),(R u101 Z1998 101),(R u57 Z2924 57),Z4123⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z1192 56),Z2052,(R u121 Z2944 121)⟩,⟨Z370,(R u31 (R u21 Z1449 21) 31),Z2332,Z3245⟩,⟨(R u15 Z731 15),Z1712,Z2547,Z3642⟩,⟨Z995,(R u37 Z1873 37),(R (R Z2699 u120 120) u124 124),Z4024⟩⟩,⟨⟨Z87,Z1220,(R u121 Z2109 121),(R u121 Z2981 121)⟩,⟨(R u65 Z440 65),Z1513,(R Z2379 u78 78),Z3319⟩,⟨Z896,Z1755,Z2592,Z3749⟩,⟨(R Z1041 u92 92),(R u37 Z1914 37),Z2806,Z4053⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1274 121),Z2170,(R u121 Z3132 121)⟩,⟨(R u76 Z501 76),(R u31 Z1554 31),Z2409,Z3488⟩,⟨Z927,Z1785,Z2643,Z3871⟩,⟨(R u85 Z1103 85),(R u37 Z1970 37),(R u56 Z2869 56),Z4103⟩⟩,⟨⟨(R u76 Z182 76),(R Z1338 u92 92),(R u37 Z2278 37),(R Z3183 u190 190)⟩,⟨Z554,(R u31 Z1575 31),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3525⟩,⟨(R Z959 u17 17),(R Z1817 u97 97),(R u56 Z2659 56),(R (R Z3944 u14 14) u78 78)⟩,⟨(R u21 Z1141 21),Z2016,(R u57 Z2928 57),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1196,(R Z2061 u120 120),(R u60 (R u57 Z2949 57) 60)⟩,⟨Z400,(R u31 (R u21 Z1461 21) 31),Z2343,(R Z3261 u95 95)⟩,⟨Z777,Z1727,Z2560,Z3651⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1889 101),(R u56 Z2766 56),Z4032⟩⟩,⟨⟨(R u1 Z92 1),(R Z1232 u120 120),Z2135,(R u121 Z3038 121)⟩,⟨(R u65 Z450 65),(R Z1524 u14 14),(R u15 Z2386 15),Z3327⟩,⟨Z900,(R Z1760 u97 97),Z2604,Z3769⟩,⟨(R u85 Z1060 85),(R u101 Z1935 101),(R u56 Z2814 56),Z4057⟩⟩,⟨⟨Z151,Z1288,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨(R u15 Z524 15),(R u31 (R u15 Z1559 15) 31),Z2416,Z3495⟩,⟨(R Z932 u81 81),Z1796,Z2647,Z3901⟩,⟨(R u85 Z1107 85),(R Z1983 u167 167),(R (R u56 Z2882 56) u184 184),Z4107⟩⟩,⟨⟨(R u76 Z187 76),(R u31 Z1353 31),(R u37 Z2290 37),Z3199⟩,⟨(R u76 Z596 76),(R u31 Z1614 31),Z2475,Z3598⟩,⟨Z969,Z1825,Z2663,(R (R Z3950 u14 14) u78 78)⟩,⟨(R u85 Z1158 85),(R u56 Z2023 56),(R u121 Z2932 121),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4152,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1180 u95 95),(R u56 Z2031 56),(R u121 Z2937 121)⟩,⟨(R (R Z297 u69 69) u78 78),(R (R Z1388 u92 92) u95 95),(R u101 Z2313 101),Z3207⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1652,(R Z2487 u108 108),Z3609⟩,⟨Z981,Z1845,Z2676,(R (R Z3959 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z64 65),(R u56 Z1201 56),(R u57 Z2076 57),(R u57 Z2954 57)⟩,⟨Z405,(R u85 Z1493 85),Z2358,Z3300⟩,⟨(R u76 Z820 76),(R Z1735 u33 33),(R Z2567 u178 178),Z3668⟩,⟨Z1028,(R u37 Z1906 37),Z2771,Z4039⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1248 57),Z2161,(R u57 Z3106 57)⟩,⟨(R (R Z480 u12 12) u14 14),Z1537,(R u15 Z2391 15),Z3359⟩,⟨(R Z908 u17 17),Z1771,(R (R Z2616 u59 59) u179 179),Z3817⟩,⟨(R u21 Z1077 21),(R u101 Z1940 101),Z2849,Z4068⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1310 u28 28) u154 154),(R Z2217 u108 108),Z3168⟩,⟨(R u15 Z531 15),(R u31 (R u15 Z1565 15) 31),(R Z2434 u79 79),Z3505⟩,⟨Z943,Z1801,(R u60 (R u56 Z2652 56) 60),Z3908⟩,⟨(R u85 Z1112 85),(R u101 Z1995 101),(R u57 Z2917 57),Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u56 Z1189 56),Z2046,(R u121 Z2941 121)⟩,⟨Z336,(R (R Z1392 u92 92) u95 95),Z2325,Z3211⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R Z1656 u95 95),(R u121 Z2516 121),Z3637⟩,⟨Z989,(R Z1868 u108 108),(R (R Z2694 u120 120) u124 124),Z4019⟩⟩,⟨⟨(R u65 Z69 65),Z1214,(R u121 Z2100 121),(R u121 Z2978 121)⟩,⟨(R u1 Z420 1),Z1504,Z2369,(R (R Z3316 u120 120) u124 124)⟩,⟨(R (R Z827 u78 78) u79 79),Z1752,Z2589,Z3696⟩,⟨Z1038,(R u37 Z1911 37),Z2798,Z4048⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1265 121),(R Z2167 u108 108),(R u57 Z3118 57)⟩,⟨Z495,(R Z1547 u78 78),Z2399,Z3417⟩,⟨Z923,Z1775,Z2639,Z3854⟩,⟨(R u21 Z1083 21),(R u37 Z1960 37),(R (R Z2855 u117 117) u120 120),Z4072⟩⟩,⟨⟨(R u76 Z178 76),(R Z1335 u92 92),(R Z2221 u108 108),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u76 Z546 76),(R u31 Z1571 31),Z2444,Z3521⟩,⟨Z954,(R Z1812 u97 97),(R u60 Z2656 60),Z3916⟩,⟨(R u31 (R u21 Z1131 21) 31),(R u101 Z1999 101),(R u57 Z2925 57),Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1193,Z2055,(R u121 Z2945 121)⟩,⟨Z371,(R u21 Z1452 21),Z2335,Z3258⟩,⟨(R u31 (R u15 Z734 15) 31),Z1723,Z2548,Z3644⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1875 37),Z2753,Z4025⟩⟩,⟨⟨Z88,Z1222,(R Z2112 u97 97),(R u121 Z2982 121)⟩,⟨(R u65 Z443 65),Z1515,Z2382,Z3321⟩,⟨Z897,Z1756,Z2593,Z3756⟩,⟨(R u21 Z1044 21),(R u101 Z1932 101),(R u56 Z2811 56),Z4054⟩⟩,⟨⟨Z139,(R u121 Z1277 121),Z2185,(R u121 Z3137 121)⟩,⟨Z505,(R u31 (R u15 Z1556 15) 31),Z2411,Z3489⟩,⟨Z928,(R Z1787 u33 33),Z2644,Z3872⟩,⟨(R u85 Z1104 85),(R u37 Z1971 37),(R u56 Z2875 56),Z4104⟩⟩,⟨⟨Z183,Z1339,(R u37 Z2281 37),(R (R Z3184 u64 64) u190 190)⟩,⟨Z558,Z1606,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545⟩,⟨(R Z962 u17 17),Z1818,(R u56 Z2660 56),(R (R Z3945 u14 14) u78 78)⟩,⟨(R u21 Z1142 21),(R u56 Z2017 56),(R (R (R u57 Z2929 57) u59 59) u185 185),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z1197 56),Z2064,(R u60 (R u57 Z2950 57) 60)⟩,⟨Z401,(R u31 (R u21 Z1462 21) 31),Z2346,(R Z3262 u95 95)⟩,⟨(R u15 Z785 15),Z1728,(R Z2562 u178 178),Z3661⟩,⟨Z1018,(R u101 Z1891 101),(R u56 Z2767 56),Z4033⟩⟩,⟨⟨(R u1 Z102 1),Z1235,(R (R Z2138 u44 44) u170 170),(R u121 Z3039 121)⟩,⟨Z455,(R Z1525 u14 14),Z2387,Z3328⟩,⟨Z901,(R Z1761 u97 97),Z2606,Z3773⟩,⟨(R u85 Z1062 85),(R u101 Z1936 101),(R u56 Z2815 56),Z4058⟩⟩,⟨⟨Z157,Z1294,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨(R u15 Z525 15),(R u31 Z1560 31),Z2420,Z3496⟩,⟨(R Z934 u81 81),Z1797,(R u56 Z2648 56),Z3902⟩,⟨(R u85 Z1108 85),(R u101 Z1985 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4112⟩⟩,⟨⟨Z190,Z1355,(R Z2299 u173 173),Z3200⟩,⟨(R u76 Z602 76),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2482 u108 108),Z3599⟩,⟨Z970,(R (R Z1839 u44 44) u164 164),(R u60 (R u56 Z2664 56) 60),(R (R Z3951 u14 14) u78 78)⟩,⟨(R u85 Z1159 85),(R u56 Z2025 56),(R u121 Z2933 121),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4153,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,Z2033,(R u121 Z2938 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R (R Z1389 u92 92) u95 95),(R u101 Z2316 101),Z3208⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R (R Z1653 u92 92) u95 95),Z2488,Z3613⟩,⟨Z982,Z1851,Z2677,(R (R Z3960 u14 14) u78 78)⟩⟩,⟨⟨(R u65 Z65 65),(R u56 Z1202 56),(R u57 Z2080 57),(R u57 Z2955 57)⟩,⟨Z406,(R Z1496 u95 95),Z2361,Z3306⟩,⟨(R u76 Z821 76),(R Z1737 u33 33),Z2583,Z3670⟩,⟨Z1031,(R u37 Z1907 37),(R Z2778 u53 53),Z4041⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1251 57),(R Z2164 u108 108),(R u57 Z3111 57)⟩,⟨(R (R Z481 u12 12) u14 14),Z1539,(R u15 Z2392 15),Z3375⟩,⟨Z920,Z1772,(R (R Z2618 u59 59) u179 179),Z3823⟩,⟨(R u21 Z1078 21),(R u101 Z1941 101),Z2850,Z4069⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1311 u28 28) u154 154),(R Z2218 u108 108),Z3175⟩,⟨Z532,(R u31 Z1566 31),Z2435,Z3506⟩,⟨Z944,Z1808,(R u56 Z2653 56),Z3909⟩,⟨Z1128,(R u101 Z1996 101),(R u57 Z2918 57),Z4117⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1190,Z2048,(R u121 Z2942 121)⟩,⟨(R (R Z350 u69 69) u79 79),(R Z1393 u95 95),Z2329,(R u31 Z3227 31)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R (R Z1657 u92 92) u95 95),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3639⟩,⟨Z990,(R Z1869 u108 108),(R (R Z2695 u120 120) u124 124),Z4022⟩⟩,⟨⟨(R u65 Z70 65),Z1216,(R u121 Z2102 121),(R u121 Z2979 121)⟩,⟨(R u65 Z434 65),Z1507,Z2372,Z3317⟩,⟨Z883,Z1753,Z2590,Z3742⟩,⟨(R Z1039 u92 92),(R u37 Z1912 37),(R (R Z2802 u117 117) u120 120),Z4049⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),Z2168,(R u57 Z3124 57)⟩,⟨(R u76 Z499 76),(R Z1550 u78 78),(R u15 Z2400 15),Z3418⟩,⟨Z924,Z1782,Z2641,Z3866⟩,⟨(R u21 Z1085 21),(R u37 Z1961 37),(R (R Z2856 u117 117) u120 120),Z4077⟩⟩,⟨⟨Z179,(R Z1336 u92 92),Z2222,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u76 Z547 76),(R u31 (R u15 Z1572 15) 31),Z2450,Z3522⟩,⟨Z956,(R Z1813 u97 97),Z2657,Z3917⟩,⟨(R u21 Z1133 21),(R u101 Z2000 101),(R u57 Z2926 57),Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1194,(R Z2058 u120 120),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R Z377 u136 136),(R u21 Z1456 21),Z2340,(R Z3259 u95 95)⟩,⟨(R u31 (R u15 Z736 15) 31),Z1724,Z2551,Z3645⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1879 37),(R u56 Z2764 56),Z4026⟩⟩,⟨⟨(R u1 Z90 1),Z1225,Z2117,(R u121 Z3036 121)⟩,⟨(R u65 Z446 65),Z1518,Z2383,Z3322⟩,⟨Z898,Z1757,Z2594,Z3765⟩,⟨(R u21 Z1046 21),(R u101 Z1933 101),(R u56 Z2812 56),Z4055⟩⟩,⟨⟨Z141,(R u121 Z1280 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨(R Z510 u78 78),(R u31 Z1557 31),Z2413,Z3491⟩,⟨Z929,(R Z1788 u33 33),Z2645,(R (R Z3896 u14 14) u78 78)⟩,⟨(R u85 Z1105 85),(R u37 Z1972 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4105⟩⟩,⟨⟨(R u76 Z184 76),(R Z1340 u92 92),(R u37 Z2284 37),Z3193⟩,⟨(R Z564 u79 79),(R u31 Z1608 31),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3560⟩,⟨Z967,Z1819,(R u60 Z2661 60),(R (R Z3946 u14 14) u78 78)⟩,⟨(R u31 (R u21 Z1144 21) 31),(R u56 Z2019 56),(R u121 Z2930 121),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z1198 56),(R u57 Z2067 57),(R u57 Z2951 57)⟩,⟨Z402,(R u85 Z1478 85),(R Z2353 u14 14),(R Z3263 u95 95)⟩,⟨(R u15 Z786 15),Z1729,(R Z2563 u178 178),Z3663⟩,⟨Z1019,(R u101 Z1895 101),(R u56 Z2768 56),Z4034⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1239 57),(R (R Z2140 u44 44) u170 170),(R u121 Z3040 121)⟩,⟨Z459,Z1527,Z2388,Z3351⟩,⟨Z903,(R Z1763 u97 97),Z2610,Z3774⟩,⟨(R u85 Z1066 85),(R u101 Z1937 101),Z2823,Z4063⟩⟩,⟨⟨Z160,Z1296,Z2207,Z3158⟩,⟨Z528,(R u31 (R u15 Z1561 15) 31),Z2425,Z3498⟩,⟨Z936,Z1798,(R u60 Z2649 60),Z3903⟩,⟨(R u85 Z1109 85),(R u101 Z1986 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4113⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u31 Z1358 31),(R u101 Z2304 101),Z3204⟩,⟨(R (R u76 Z612 76) u92 92),Z1646,(R Z2483 u108 108),Z3601⟩,⟨Z971,(R (R Z1842 u44 44) u164 164),(R u60 (R u56 Z2665 56) 60),(R (R Z3952 u14 14) u78 78)⟩,⟨(R u85 Z1167 85),(R u56 Z2028 56),(R u121 Z2934 121),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4167,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1187,Z2042,(R u121 Z2939 121)⟩,⟨(R u15 Z308 15),(R (R Z1390 u92 92) u95 95),(R u101 Z2320 101),Z3209⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R (R Z1654 u92 92) u95 95),(R u57 Z2490 57),Z3632⟩,⟨(R Z983 u81 81),(R Z1865 u108 108),Z2683,Z4017⟩⟩,⟨⟨(R u65 Z66 65),Z1203,(R u121 Z2093 121),(R u57 Z2956 57)⟩,⟨(R u1 Z408 1),Z1500,Z2366,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u76 Z822 76),Z1749,Z2586,Z3689⟩,⟨(R Z1036 u92 92),(R u37 Z1908 37),Z2796,Z4042⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1254 57),(R Z2165 u108 108),(R u57 Z3112 57)⟩,⟨(R u76 Z488 76),Z1541,Z2394,Z3412⟩,⟨Z921,Z1773,(R (R Z2619 u59 59) u179 179),Z3824⟩,⟨(R u21 Z1080 21),Z1958,Z2851,Z4070⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z1312 u28 28) u154 154),(R Z2219 u108 108),Z3178⟩,⟨(R u76 Z541 76),(R u31 (R u15 Z1569 15) 31),Z2437,Z3517⟩,⟨Z945,Z1810,(R u56 Z2654 56),Z3910⟩,⟨Z1129,(R u101 Z1997 101),(R u57 Z2923 57),Z4122⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u56 Z1191 56),Z2050,(R u121 Z2943 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1447,Z2330,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u31 (R u15 Z730 15) 31),(R Z1658 u92 92),Z2541,Z3641⟩,⟨Z992,(R Z1870 u108 108),(R (R Z2698 u120 120) u124 124),Z4023⟩⟩,⟨⟨(R u65 Z71 65),Z1219,(R u121 Z2106 121),(R u121 Z2980 121)⟩,⟨(R u65 Z437 65),Z1511,(R Z2377 u78 78),Z3318⟩,⟨Z894,Z1754,Z2591,Z3746⟩,⟨(R Z1040 u92 92),(R u37 Z1913 37),(R (R Z2803 u117 117) u120 120),Z4050⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),(R Z2169 u108 108),(R Z3129 u53 53)⟩,⟨(R u76 Z500 76),(R Z1551 u78 78),(R u15 Z2401 15),Z3420⟩,⟨Z925,Z1784,Z2642,Z3868⟩,⟨(R Z1102 u150 150),(R u37 Z1969 37),(R u56 Z2862 56),Z4078⟩⟩,⟨⟨(R u76 Z181 76),(R Z1337 u92 92),Z2276,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u76 Z548 76),(R u31 (R u15 Z1573 15) 31),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩,⟨(R Z957 u17 17),(R Z1814 u97 97),(R u60 (R u56 Z2658 56) 60),(R (R Z3943 u14 14) u78 78)⟩,⟨(R u31 (R u21 Z1140 21) 31),Z2011,(R u57 Z2927 57),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z1195 56),(R Z2060 u120 120),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z399,(R u31 (R u21 Z1458 21) 31),Z2341,(R Z3260 u95 95)⟩,⟨(R u31 (R u15 Z743 15) 31),Z1726,Z2553,Z3649⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2765 56),Z4027⟩⟩,⟨⟨(R u1 Z91 1),(R Z1231 u120 120),Z2124,(R u121 Z3037 121)⟩,⟨(R u65 Z449 65),(R Z1521 u14 14),Z2385,Z3325⟩,⟨Z899,Z1758,Z2600,Z3767⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1934 101),(R u56 Z2813 56),Z4056⟩⟩,⟨⟨Z148,(R Z1282 u81 81),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨Z512,(R u31 Z1558 31),Z2414,Z3493⟩,⟨(R Z930 u81 81),(R Z1791 u33 33),Z2646,Z3900⟩,⟨(R u85 Z1106 85),(R u37 Z1974 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4106⟩⟩,⟨⟨(R u76 Z185 76),Z1341,(R u37 Z2287 37),Z3198⟩,⟨(R u76 Z592 76),(R u31 Z1609 31),Z2470,Z3561⟩,⟨Z968,Z1822,(R u60 Z2662 60),(R (R Z3949 u14 14) u78 78)⟩,⟨(R u85 Z1156 85),Z2022,(R u121 Z2931 121),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1199,(R u57 Z2070 57),(R u57 Z2952 57)⟩,⟨Z403,(R u85 Z1481 85),(R Z2354 u14 14),Z3293⟩,⟨(R u15 Z787 15),Z1732,(R Z2565 u178 178),Z3665⟩,⟨Z1025,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u56 Z2769 56),Z4035⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1242 57),(R (R Z2141 u44 44) u170 170),(R u121 Z3041 121)⟩,⟨Z469,Z1530,(R u15 Z2389 15),Z3352⟩,⟨(R Z904 u17 17),Z1765,Z2613,Z3811⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1938 101),Z2824,Z4064⟩⟩,⟨⟨(R Z162 u12 12),Z1305,Z2211,Z3166⟩,⟨(R u15 Z529 15),(R u31 Z1562 31),(R Z2430 u79 79),Z3500⟩,⟨Z941,Z1799,Z2650,Z3906⟩,⟨(R u85 Z1110 85),(R u101 Z1987 101),(R u57 Z2915 57),Z4114⟩⟩,⟨⟨Z285,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3205⟩,⟨(R (R u76 Z613 76) u108 108),Z1647,(R Z2484 u108 108),Z3602⟩,⟨Z972,(R (R Z1843 u44 44) u164 164),(R u56 Z2666 56),(R (R Z3953 u14 14) u78 78)⟩,⟨(R u85 Z1168 85),Z2029,(R u121 Z2935 121),Z4146⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
