import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751783081) (lf 16711885013) (lf 3293511)) (node (lf 13892722831) (lf 4362575917) (lf 9445746397716005191840) (lf 136352864600136)) (node (lf 972865490509791368) (lf 47833655336967) (lf 17114718415) (lf 972865490509791368)) (node (lf 127005338443943) (lf 16040845519) (lf 9445881521099734106334) (lf 127005338443943))) (node (node (lf 11074084997) (lf 3959857203) (lf 1810525) (lf 3285391)) (node (lf 10403094675) (lf 12953575611) (lf 56631493189671) (lf 2080894)) (node (lf 270233571573268492) (lf 1646665) (lf 1007667) (lf 270233571573268492)) (node (lf 792726454291169416) (lf 15101206673) (lf 3162371) (lf 792726454291169416))) (node (node (lf 11208302727) (lf 103366241173652) (lf 69825498701911) (lf 139647641436176)) (node (lf 117110136283283) (lf 35738356260913) (lf 66527500755017) (lf 117110136283283)) (node (lf 1843361) (lf 745549) (lf 17114800375) (lf 1843361)) (node (lf 4094009381) (lf 50583239802948) (lf 3277079) (lf 4094009381))) (node (node (lf 13490004103) (lf 1107989974220062870) (lf 14967070935) (lf 117659958689846)) (node (lf 1761431) (lf 46734143692805) (lf 15638012073) (lf 1761431)) (node (lf 11342749829) (lf 15906480325) (lf 2056315) (lf 11342749829)) (node (lf 7449468967) (lf 8191327264458147414166) (lf 3326247) (lf 7449468967)))) (node (node (node (lf 1106053) (lf 11879702673) (lf 9150593986187843240136) (lf 3244363)) (node (lf 2951695242168969052172) (lf 105565801365676) (lf 1859683) (lf 1736788)) (node (lf 118757994430600) (lf 12027736550504854511622) (lf 1144045712428351662) (lf 118757994430600)) (node (lf 127005875364007) (lf 53331750412305) (lf 9445881518900173848766) (lf 127005875364007))) (node (node (lf 11074183301) (lf 11289668611578937106450) (lf 53332555767885) (lf 3162491)) (node (lf 14161207443) (lf 140200686117047) (lf 468430992672604198) (lf 14161207443)) (node (lf 14966513807) (lf 468418346611163204) (lf 67076786634802) (lf 14966513807)) (node (lf 1044931881915957384) (lf 5704933395) (lf 3227907) (lf 1044931881915957384))) (node (node (lf 11208417415) (lf 1499191) (lf 12913288357932669026382) (lf 126455112319016)) (node (lf 117110136283269) (lf 35738289045536) (lf 1908967) (lf 117110136283269)) (node (lf 15100813457) (lf 1794253) (lf 17114783975) (lf 15100813457)) (node (lf 11879686285) (lf 990910679573217476) (lf 3277083) (lf 11879686285))) (node (node (lf 13490004101) (lf 8254873627) (lf 9371954918371161194702) (lf 139650191573046)) (node (lf 12282159251) (lf 112713432342661) (lf 1941709) (lf 12282159251)) (node (lf 810742502202318980) (lf 8707854109071898083468) (lf 1702429936633724986) (lf 810742502202318980)) (node (lf 12819226791) (lf 9076798001593970114710) (lf 3309867) (lf 12819226791)))) (node (node (node (lf 1089541) (lf 106114751766673) (lf 8255168603) (lf 3211601)) (node (lf 7674638256168252850316) (lf 69823350956091) (lf 129757943185604) (lf 1753174)) (node (lf 119859250946194) (lf 118210990497927) (lf 15906513073) (lf 119859250946194)) (node (lf 1035927981531652230) (lf 12396644407632502292496) (lf 141304358969537) (lf 1035927981531652230))) (node (node (lf 1105927) (lf 12550856883) (lf 123709890978005) (lf 3309947)) (node (lf 5704425491) (lf 12819325111) (lf 131407143297191) (lf 5704425491)) (node (lf 1318945) (lf 110514274869385) (lf 2023603) (lf 1318945)) (node (lf 163831125229612) (lf 14698586323) (lf 3318163) (lf 163831125229612))) (node (node (lf 40133315338247) (lf 34088551858214) (lf 15101321435) (lf 109963242962996)) (node (lf 47832446984199) (lf 869299194305052832) (lf 15638257865) (lf 47832446984199)) (node (lf 29139809902597) (lf 5436448837) (lf 16577781943) (lf 29139809902597)) (node (lf 15906218149) (lf 990910679573102740) (lf 3195173) (lf 15906218149))) (node (node (lf 7379454313395251101828) (lf 12819325083) (lf 53332689952801) (lf 123158187999296)) (node (lf 14429642887) (lf 14295867589) (lf 1957999) (lf 14429642887)) (node (lf 30239321546759) (lf 6375989319) (lf 139654822838458) (lf 30239321546759)) (node (lf 16040452239) (lf 123709622509769) (lf 3350935) (lf 16040452239)))) (node (node (node (lf 2483200005) (lf 11879653521) (lf 14832853203) (lf 3228003)) (node (lf 1543675923) (lf 69823216705591) (lf 129757942939812) (lf 139653010145376)) (node (lf 6241624097) (lf 127008023044231) (lf 1153052362061512880) (lf 6241624097)) (node (lf 468400752277372964) (lf 123709085556937) (lf 17249018081) (lf 468400752277372964))) (node (node (lf 2617434119) (lf 32988906012692) (lf 1826911) (lf 109960827043856)) (node (lf 5704687637) (lf 140200551833775) (lf 9076843046387410583718) (lf 5704687637)) (node (lf 53330676293649) (lf 8560262138234951729288) (lf 1859795) (lf 53330676293649)) (node (lf 1417261) (lf 14698569875) (lf 3211529) (lf 1417261))) (node (node (lf 9740061023700435124228) (lf 855784546461073558) (lf 140202833862863) (lf 139650057355316)) (node (lf 12282159251) (lf 1153027620231053472) (lf 1908937) (lf 12282159251)) (node (lf 95119098552453) (lf 14027432133) (lf 140754200477928) (lf 95119098552453)) (node (lf 3288719399) (lf 51682885648406) (lf 3162407) (lf 3288719399))) (node (node (lf 112161729912964) (lf 4362575931) (lf 53332622835744) (lf 116561655005256)) (node (lf 14563942551) (lf 1630279) (lf 1648386740299874350) (lf 14563942551)) (node (lf 56628540137479) (lf 14027448519) (lf 69827176546366) (lf 56628540137479)) (node (lf 26941189333009) (lf 123709622493385) (lf 3342661) (lf 26941189333009))))) (node (node (node (node (lf 155653) (lf 11879702697) (lf 15101272265) (lf 3342663)) (node (lf 13892706439) (lf 4094074925) (lf 9445746397716005126304) (lf 1638472)) (node (lf 118757994446996) (lf 56630687948871) (lf 17114718383) (lf 118757994446996)) (node (lf 100616656707719) (lf 16040714383) (lf 9445881521099734106302) (lf 100616656707719))) (node (node (lf 13221568645) (lf 3557187603) (lf 53332555817045) (lf 3309935)) (node (lf 12013707411) (lf 140200686117051) (lf 61029808136231) (lf 12013707411)) (node (lf 414364153214615564) (lf 44535120453701) (lf 811091) (lf 414364153214615564)) (node (lf 1044931881915957412) (lf 1728595) (lf 3187075) (lf 1044931881915957412))) (node (node (lf 13355786375) (lf 99517749035156) (lf 69825498701903) (lf 98967321215016)) (node (lf 12147925125) (lf 292768064666468384) (lf 66527500754985) (lf 12147925125)) (node (lf 12953329809) (lf 745551) (lf 16712130791) (lf 12953329809)) (node (lf 3020201997) (lf 50583239802900) (lf 3293463) (lf 3020201997))) (node (node (lf 9731907717) (lf 9076653868811560468630) (lf 14967038159) (lf 123157516910646)) (node (lf 12282159239) (lf 1459208065542299652) (lf 16712016073) (lf 12282159239)) (node (lf 12148121765) (lf 15906611405) (lf 8523833435) (lf 12148121765)) (node (lf 7449600047) (lf 9076798002144061571222) (lf 3162411) (lf 7449600047)))) (node (node (node (lf 1204357) (lf 106114751766697) (lf 6376104027) (lf 3260747)) (node (lf 2951695242168969035784) (lf 103916332548268) (lf 23757373539) (lf 139652204838996)) (node (lf 1269787) (lf 118211393167559) (lf 16040960177) (lf 1269787)) (node (lf 127005875298439) (lf 53331750395977) (lf 9408965512754617893054) (lf 127005875298439))) (node (node (lf 13221666949) (lf 12282405043) (lf 6510321749) (lf 3187075)) (node (lf 7748434236364146507923) (lf 12953575599) (lf 495453140528185382) (lf 7748434236364146507923)) (node (lf 999887088542466190) (lf 468414498119122952) (lf 2056439) (lf 999887088542466190)) (node (lf 1044931881915941000) (lf 6107619411) (lf 3252619) (lf 1044931881915941000))) (node (node (lf 13355901063) (lf 34638307680279) (lf 12913288357382577635406) (lf 1376296)) (node (lf 954862087049461892) (lf 35738154827808) (lf 16712016103) (lf 954862087049461892)) (node (lf 15101075617) (lf 1794255) (lf 17114783959) (lf 15101075617)) (node (lf 15906250925) (lf 990910679573217428) (lf 3211553) (lf 15906250925))) (node (node (lf 11342585993) (lf 12819341499) (lf 1843297) (lf 109964048269376)) (node (lf 14429642899) (lf 14295834821) (lf 1941677) (lf 14429642899)) (node (lf 1368103) (lf 5436465223) (lf 17114816731) (lf 1368103)) (node (lf 11745419407) (lf 123709622509781) (lf 3326251) (lf 11745419407)))) (node (node (node (lf 1409359877) (lf 12953460909) (lf 8255135771) (lf 3211615)) (node (lf 7674638256168252850312) (lf 35738356211759) (lf 129757943185572) (lf 139652339056726)) (node (lf 6241624091) (lf 127007083520135) (lf 1153052362330144976) (lf 6241624091)) (node (lf 1384489) (lf 123709085573321) (lf 17249067233) (lf 1384489))) (node (node (lf 1543577607) (lf 12282388627) (lf 123709890928845) (lf 3342715)) (node (lf 46732801122323) (lf 140200551866551) (lf 9076870068535266394310) (lf 46732801122323)) (node (lf 4362346513) (lf 8560262142083443769540) (lf 2056419) (lf 4362346513)) (node (lf 1433773) (lf 14295916691) (lf 3326211) (lf 1433773))) (node (node (lf 40134925950983) (lf 34088551858198) (lf 123710025162959) (lf 123157382692916)) (node (lf 1252030384766599174) (lf 1153027620231151792) (lf 15638257833) (lf 1252030384766599174)) (node (lf 1315075283132653572) (lf 6241787981) (lf 16577650871) (lf 1315075283132653572)) (node (lf 12684992653) (lf 1761367) (lf 3227941) (lf 12684992653))) (node (node (lf 1155085) (lf 16845889723) (lf 53332622934096) (lf 126456722931776)) (node (lf 14429905047) (lf 13758931077) (lf 69826438291535) (lf 14429905047)) (node (lf 56628540153895) (lf 7449731143) (lf 2089087) (lf 56628540153895)) (node (lf 8781505959783715618958) (lf 15101272279) (lf 3178821) (lf 8781505959783715618958)))) (node (node (node (lf 4630683653) (lf 12953460881) (lf 16846135515) (lf 3309923)) (node (lf 3422740499) (lf 69823216672815) (lf 1892455) (lf 1884262)) (node (lf 6241296397) (lf 963883583378350214) (lf 1153051262549885104) (lf 6241296397)) (node (lf 468396903785332744) (lf 14027432137) (lf 17249018049) (lf 468396903785332744))) (node (node (lf 4764917767) (lf 29140413874196) (lf 53332690034775) (lf 116557896908816)) (node (lf 46732801122309) (lf 17114325175) (lf 9076870068535266164902) (lf 46732801122309)) (node (lf 1297089473536073744) (lf 8560262142083443769480) (lf 1859763) (lf 1297089473536073744)) (node (lf 3288703013) (lf 981902380739747986) (lf 3326217) (lf 3288703013))) (node (node (lf 9740205138888510980100) (lf 1107989974220161190) (lf 15101321423) (lf 105565330604086)) (node (lf 14429642899) (lf 1153027620096835744) (lf 1908905) (lf 14429642899)) (node (lf 11611218085) (lf 14832771277) (lf 140754200477912) (lf 11611218085)) (node (lf 4228259887) (lf 47834259308566) (lf 3211559) (lf 4228259887))) (node (node (lf 1216014783430647814) (lf 4094124085) (lf 53332488618016) (lf 117661166649416)) (node (lf 14563860617) (lf 47834058006599) (lf 17114718439) (lf 14563860617)) (node (lf 10847144907794660253702) (lf 14966972615) (lf 69827176415294) (lf 10847144907794660253702)) (node (lf 35737416605737) (lf 136904298930389) (lf 3162439) (lf 35737416605737))))) (node (node (node (node (lf 155655) (lf 106114751783057) (lf 16711950553) (lf 3162443)) (node (lf 927837190414786694) (lf 106115557187765) (lf 9445746397715736690848) (lf 139651399532616)) (node (lf 118757323341960) (lf 56630687883271) (lf 140203773452495) (lf 118757323341960)) (node (lf 127005875314855) (lf 1712209) (lf 9445881521099733975230) (lf 127005875314855))) (node (node (lf 10000375941) (lf 3959873587) (lf 6510321755) (lf 3342703)) (node (lf 14161191059) (lf 106115691372719) (lf 495453140528414790) (lf 14161191059)) (node (lf 414364152811913228) (lf 57729259987013) (lf 811059) (lf 414364152811913228)) (node (lf 8560081976655523119240) (lf 5839167571) (lf 3195139) (lf 8560081976655523119240))) (node (node (lf 11208351879) (lf 846776247694688404) (lf 69825364451415) (lf 105564391079976)) (node (lf 14295408773) (lf 35738289143856) (lf 57731273269289) (lf 14295408773)) (node (lf 15101075617) (lf 181425459019852) (lf 16712130775) (lf 15101075617)) (node (lf 11879686309) (lf 46734747664404) (lf 3326231) (lf 11879686309))) (node (node (lf 92918464454789) (lf 4228358203) (lf 17114587351) (lf 126456051843126)) (node (lf 14429642887) (lf 1459212463857246212) (lf 16712016041) (lf 14429642887)) (node (lf 11611185285) (lf 14832738445) (lf 8523833403) (lf 11611185285)) (node (lf 11879702695) (lf 9076770979996205891734) (lf 3195179) (lf 11879702695)))) (node (node (node (lf 1204359) (lf 97318390276241) (lf 8255152219) (lf 3293515)) (node (lf 6493974569610265067656) (lf 1564735) (lf 1892579) (lf 123159664394326)) (node (lf 1270064576834265106) (lf 127007486189767) (lf 17248936169) (lf 1270064576834265106)) (node (lf 819750800968704134) (lf 53331750395921) (lf 17249067257) (lf 819750800968704134))) (node (node (lf 13221798021) (lf 12550840499) (lf 6510321741) (lf 3219847)) (node (lf 1220629) (lf 140200686117039) (lf 128108608413863) (lf 1220629)) (node (lf 999903581619568790) (lf 468418346611163144) (lf 2023651) (lf 999903581619568790)) (node (lf 385069) (lf 5839151123) (lf 3260675) (lf 385069))) (node (node (lf 13356032135) (lf 30239992635415) (lf 123710025195735) (lf 139649252048936)) (node (lf 1237015) (lf 141300197744829) (lf 15638257865) (lf 1237015)) (node (lf 1351717) (lf 14631420108) (lf 17114783927) (lf 1351717)) (node (lf 12684992677) (lf 972894631594852500) (lf 3244321) (lf 12684992677))) (node (node (lf 13490069641) (lf 12685107355) (lf 53332690051153) (lf 116561118134336)) (node (lf 118209782145171) (lf 117111478853765) (lf 15906480301) (lf 118209782145171)) (node (lf 30239724216359) (lf 6376005711) (lf 17114816699) (lf 30239724216359)) (node (lf 16040452263) (lf 119311441764553) (lf 3227955) (lf 16040452263)))) (node (node (node (lf 4630585349) (lf 106114751733905) (lf 4501428942933745877018) (lf 3318163)) (node (lf 7674638256168252833928) (lf 69823350956087) (lf 127558517031076) (lf 126458870415456)) (node (lf 4093911061) (lf 127008023109831) (lf 1153052362330144944) (lf 4093911061)) (node (lf 26940786663461) (lf 14027448521) (lf 17249067201) (lf 26940786663461))) (node (node (lf 2617319431) (lf 1482805) (lf 123160135155916) (lf 100065222246416)) (node (lf 3556941829) (lf 17114325179) (lf 9076870068535266394278) (lf 3556941829)) (node (lf 6509830161) (lf 7969930299079227113608) (lf 2056403) (lf 6509830161)) (node (lf 1532079) (lf 14698602707) (lf 3350935) (lf 1532079))) (node (node (lf 22541129293829) (lf 30239925518358) (lf 140202833862871) (lf 126455917625396)) (node (lf 1252047976952643590) (lf 1153027620231151776) (lf 128108608430249) (lf 1252047976952643590)) (node (lf 1315079681447600132) (lf 6241755205) (lf 2039929) (lf 1315079681447600132)) (node (lf 15906349229) (lf 52232641372183) (lf 3309861) (lf 15906349229))) (node (node (lf 95117487743109) (lf 1548349) (lf 436900847076114464) (lf 1572928)) (node (lf 118209782145159) (lf 14295801989) (lf 69826438291503) (lf 118209782145159)) (node (lf 56627600613383) (lf 5302181903) (lf 69827243532351) (lf 56627600613383)) (node (lf 1450033) (lf 14564384969) (lf 3227973) (lf 1450033)))) (node (node (node (lf 4630814725) (lf 1466419) (lf 14832853147) (lf 3342691)) (node (lf 3025491222364862709779) (lf 11732417495893935570990) (lf 57731273252903) (lf 139653412798566)) (node (lf 6241624085) (lf 1035941177416278150) (lf 1007715) (lf 6241624085)) (node (lf 468400752277372936) (lf 15101206733) (lf 17248821441) (lf 468400752277372936))) (node (node (lf 4765048839) (lf 32988905898004) (lf 69825498701915) (lf 126453501706256)) (node (lf 12147925139) (lf 17114325167) (lf 9076870067985174806694) (lf 12147925139)) (node (lf 1319057) (lf 8560262142083443753096) (lf 1728691) (lf 1319057)) (node (lf 4094042157) (lf 1744981) (lf 3244303) (lf 4094042157))) (node (node (lf 9731907719) (lf 1107989974220161174) (lf 17114603743) (lf 109963377180726)) (node (lf 1237127) (lf 1613893) (lf 16712016073) (lf 1237127)) (node (lf 99517145063557) (lf 15906513101) (lf 136905708339416) (lf 99517145063557)) (node (lf 7449485359) (lf 51682885550102) (lf 3227943) (lf 7449485359))) (node (node (lf 9731956871) (lf 35738221977645) (lf 9445746397716005191888) (lf 123158724870216)) (node (lf 14563942549) (lf 56630151028807) (lf 16040911055) (lf 14563942549)) (node (lf 10847144912193109417990) (lf 16040714439) (lf 69826371108926) (lf 10847144912193109417990)) (node (lf 26941055115281) (lf 15101272277) (lf 3211591) (lf 26941055115281))))) (node (node (node (node (lf 141838207991812) (lf 12953460911) (lf 16711885001) (lf 3195211)) (node (lf 2951695233922430500872) (lf 106115557138605) (lf 9445746396616225063072) (lf 136353669906516)) (node (lf 118757994446984) (lf 12027736546106405347334) (lf 140203773452463) (lf 118757994446984)) (node (lf 127004935774343) (lf 53331750412361) (lf 9445881521099197104318) (lf 127004935774343))) (node (node (lf 11074117765) (lf 3691405331) (lf 6241869909) (lf 3252619)) (node (lf 12013723795) (lf 12953575607) (lf 495453140528414758) (lf 12013723795)) (node (lf 14966841505) (lf 40136939708425) (lf 679987) (lf 14966841505)) (node (lf 1044928033423917192) (lf 6107603027) (lf 3219847) (lf 1044928033423917192))) (node (node (lf 13355835527) (lf 103366241058964) (lf 69825364418639) (lf 109962437656616)) (node (lf 14295670933) (lf 35738289143840) (lf 66527500509225) (lf 14295670933)) (node (lf 12953329809) (lf 1695949) (lf 16712130743) (lf 12953329809)) (node (lf 12685025453) (lf 50583239688212) (lf 3244315) (lf 12685025453))) (node (node (lf 11342520453) (lf 8254890043) (lf 17114587343) (lf 1490998)) (node (lf 14429905047) (lf 13758963909) (lf 15638012073) (lf 14429905047)) (node (lf 12148056197) (lf 15906480269) (lf 8255135803) (lf 12148056197)) (node (lf 12819243183) (lf 9076798002144061472918) (lf 3244331) (lf 12819243183)))) (node (node (node (lf 9798992004) (lf 11879686313) (lf 6376087635) (lf 3342667)) (node (lf 7674566190327676371080) (lf 35738356244535) (lf 15637979301) (lf 126458199326806)) (node (lf 12550627475) (lf 127008023060679) (lf 17248919729) (lf 12550627475)) (node (lf 1035923583082487942) (lf 53331750363153) (lf 141304358969569) (lf 1035923583082487942))) (node (node (lf 7231862348606289805445) (lf 12148170899) (lf 6241820749) (lf 3277179)) (node (lf 3556941843) (lf 17114341567) (lf 127008828350631) (lf 3556941843)) (node (lf 999903581619536014) (lf 468418346611146760) (lf 2023635) (lf 999903581619536014)) (node (lf 483373) (lf 14430150867) (lf 3293443) (lf 483373))) (node (node (lf 1122313) (lf 34638307581975) (lf 140202833862875) (lf 105565196386356)) (node (lf 47832446984211) (lf 141300197728417) (lf 15638257833) (lf 47832446984211)) (node (lf 29140078370853) (lf 1679437) (lf 16577781975) (lf 29140078370853)) (node (lf 11611185293) (lf 990909030104334484) (lf 3178789) (lf 11611185293))) (node (node (lf 13490266249) (lf 16845873339) (lf 53332690051105) (lf 117660629778496)) (node (lf 12282159239) (lf 13490495621) (lf 15906480301) (lf 12282159239)) (node (lf 56628003282983) (lf 7449747535) (lf 16846119099) (lf 56628003282983)) (node (lf 16040583343) (lf 14564384981) (lf 3211583) (lf 16040583343)))) (node (node (node (lf 4630618117) (lf 12953460905) (lf 14967087323) (lf 3162467)) (node (lf 1204243) (lf 69823350956079) (lf 129757540286628) (lf 1835104)) (node (lf 6241394709) (lf 118211393151111) (lf 1071986469257216176) (lf 6241394709)) (node (lf 57727112241189) (lf 15101206735) (lf 141304358772929) (lf 57727112241189))) (node (node (lf 4764803079) (lf 32988906012708) (lf 121510666338508) (lf 105562780467216)) (node (lf 5704425477) (lf 12819292335) (lf 8781695141208057757862) (lf 5704425477)) (node (lf 6510092321) (lf 8560226109437932765320) (lf 2056371) (lf 6510092321)) (node (lf 12483674284) (lf 14430134419) (lf 3178761) (lf 12483674284))) (node (node (lf 40134926016521) (lf 34088551759894) (lf 15101321431) (lf 1474612)) (node (lf 1237139) (lf 9445602264933595480224) (lf 2040041) (lf 1237139)) (node (lf 99517413531813) (lf 5167947789) (lf 1153058410315186392) (lf 99517413531813)) (node (lf 15906218125) (lf 51682885648454) (lf 3326245) (lf 15906218125))) (node (node (lf 112161729937549) (lf 35738222026805) (lf 53332622934048) (lf 139650862661696)) (node (lf 10805764233) (lf 954875284611965060) (lf 1648378493358686254) (lf 10805764233)) (node (lf 56628540203047) (lf 7449862223) (lf 69827176546398) (lf 56628540203047)) (node (lf 35737416622121) (lf 16711885015) (lf 3293509) (lf 35737416622121)))) (node (node (node (lf 10000343173) (lf 3691421747) (lf 16846151899) (lf 3211631)) (node (lf 10134659219) (lf 106115691405495) (lf 61029808365639) (lf 2031736)) (node (lf 6241624077) (lf 1035945575865442438) (lf 1007699) (lf 6241624077)) (node (lf 468400752277356552) (lf 15101206729) (lf 1157564758855778496) (lf 468400752277356552))) (node (node (lf 10134560903) (lf 103366241173668) (lf 53332690001999) (lf 1179664)) (node (lf 14295408787) (lf 1581121) (lf 1908841) (lf 14295408787)) (node (lf 1581217) (lf 647245) (lf 1126035161941164210) (lf 1581217)) (node (lf 3288702989) (lf 51132995510293) (lf 3211543) (lf 3288702989))) (node (node (lf 11342520455) (lf 1107986125593821334) (lf 140202699612375) (lf 116560447045686)) (node (lf 1499287) (lf 46734412161093) (lf 16712016041) (lf 1499287)) (node (lf 12148088997) (lf 14832738501) (lf 140754200363224) (lf 12148088997)) (node (lf 4228243495) (lf 9076798002144061571270) (lf 3309863) (lf 4228243495))) (node (node (lf 11745239183) (lf 4362575925) (lf 8302034753247350751392) (lf 126457259802696)) (node (lf 87970997764232) (lf 56630687899719) (lf 16040911023) (lf 87970997764232)) (node (lf 100617059377319) (lf 13893165199) (lf 141304358887647) (lf 100617059377319)) (node (lf 35737416572945) (lf 14564368585) (lf 3227975) (lf 35737416572945))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x982351c2ff07ad 0x97212cc2590a62 0xe941ec42618456 0xa8c15681b68d4b) (w 0xab628f857a8547 0x1a9e254852504a9 0x942354c2ff07b9 0x54c0d8829b02da)) (q (w 0x168c2d585cf0bce 0x1aae00385a10b52 0x12d20f8c1f10109 0x94a356c5310a76) (w 0x87c12946af8a42 0x1ace1d283c28d63 0x38435ac54b07c5 0x2f4061800e8d6f))) (q (q (w 0x1aee06e800e8d73 0x14bc1f346bd81ae 0x51433a43e187c2 0x41a360c6970d7f) (w 0xaac0db46c38282 0x4fc08342a18542 0x100420386788557 0x1a041ff86868d8b)) (q (w 0xe941eb46818d8a 0x1a842c886748d0f 0x1b1631686068b23 0x6da363c1410201) (w 0xfd434646c9857a 0x100c33d46cb8cfa 0x19c2365c6cb07e6 0x1b3608381410556)))) (q (q (q (w 0x1b3e2a682bb04b9 0x191632284e10cd5 0x432368c4e10921 0x972134c41304d2) (w 0xc3c1f244138aa6 0x1b5622b83e28da7 0x19c236bc51f0aed 0x1a6236cc66b0806)) (q (w 0xf9a36dc6850806 0xf9e2a584650622 0x15ea36ec31107c1 0x115436e46df852a) (w 0x1b8e2df80d28dc3 0x902372c4e30abd 0x82c0db46e78a62 0x1bae1cf84868dd3))) (q (q (w 0x1572376c21f0475 0x16c42e146ef8a8e 0x17a430a860c8b63 0x9022e1c1b1068a) (w 0x972378c0c1045e 0xabc16c46f3851a 0x16d42f546f5827e 0xebc1e545eb8362)) (q (w 0x1be62a6825c8def 0xa9c37dc18304b1 0x1ade23286b68dfb 0xcea37fc22b0481) (w 0x1712380c33906b2 0x7140db45c58b6a 0x1c16119800e8e07 0x6da383c17f04b1))))) (q (q (q (q (w 0xe941e242b38566 0x1c2e22b83e08e13 0x97a386c5630af5 0x3fa387c52f0a7a) (w 0x153412f4711827e 0x17a62f481b08e27 0x1544189870504bd 0xd7c1a64705830a)) (q (w 0x1214243837b082e 0x1c5e10781aa8e2b 0xf6238cc21705b1 0x154c12f471b855a) (w 0x139c10b81a88e3b 0x1c8601484948e3f 0x402391c2eb0799 0x4c4165472580da))) (q (q (w 0x1ca614a82508e4f 0x1252395c21f046d 0x15bc29f472d85d6 0x1cc629382388e5f) (w 0x187a399c44107ad 0x1b7a39ac3450d8a 0x1cde22087290a42 0x94239cc27f0595)) (q (w 0x189c2d4473b843e 0x66a39ec0070bce 0x169c371473f803a 0x9422d3c0070b4a) (w 0x8ac1214741851a 0x1d161d287328e87 0x2aa2d9c5b50b65 0x143c0d540ab845e)))) (q (q (q (w 0x6da287c15f0926 0x90c12082b1039a 0xb8a2dac22b04c2 0x18143a3c5a30be6) (w 0x8c40db4749868a 0x1d3614a873a8e97 0x10ac3a7c0b90785 0x1d4e1c7847a8ea3)) (q (w 0x72e28c81cb0a25 0x952289c56d036d 0x16a40034755843e 0x149c1e145a98b56) (w 0x7a40f282d28b57 0x16ae2d5823a85a7 0x9723abc3b50e5d 0x1d6e0c487598e96))) (q (q (w 0x3a3aec22b047d 0x6040db475f845e 0x1cf639e81b08ec3 0x91c12081670ebd) (w 0x1d8e1b082f68ebf 0x143c24984950046 0x87c11c476582be 0x179e2f381b08ecf)) (q (w 0x6da304c6090689 0x16343504769850a 0x1db60e682408ed7 0xf02290c5210af5) (w 0x1684003476f8852 0x10ac23d45a38b46 0x1dce21583c28ee3 0x168600387470b41)))))) (q (q (q (q (q (w 0x11da3a3c42b0d65 0x3341ee47758856 0xa762f7829c8eef 0xf6a2c8c7450b21) (w 0xbd424a45ef874a 0x1dee15d858a8ef3 0x1dda3bec21d0471 0x87412e477785f2)) (q (w 0x1e0617a83ce8eff 0x4ba3c1c2eb0679 0x8cc29f4785819a 0xad42c547878766) (w 0x1e2e200855c8f13 0x1a223c6c4ad0a86 0xa243af45918b22 0x1ae40c681b3036a))) (q (q (w 0xbe42c88765057e 0x164625784ad009a 0x98429f80d90775 0x7340db826b04de) (w 0x8ac0c487430482 0x195c35c86910b22 0xfdc203831b0696 0x12b402685430aba)) (q (w 0x150c2ac878d095e 0x2e43a341cd895a 0x12be1fb855c8777 0x24c048806300f1) (w 0xeec3c5868880f3 0x150c25681cd0d22 0x7362a184ad095e 0x4aa256c4070abd)))) (q (q (q (w 0xebc1f144af8142 0x1d7e0ff82ca8b23 0x112c1a286c50c25 0x15b62b687888897) (w 0x422362c1eb0109 0x7240db476580de 0x1e2609c847a8393 0x90a3b4c2870ed1)) (q (w 0x6d4144478d82ce 0x10142ae478f8366 0x1e4e1bc847e8f23 0x1d523cac3af0799) (w 0x37c12e479782d6 0xf6c29184a48f33 0xb5410287688f37 0x141c0db479d85b2))) (q (q (w 0x3b41db83e48f3f 0x11542c247a18aa6 0x15623d1c5530552 0x1e9e2a187a58996) (w 0x12d23d4c5230951 0x5cc25547ab891a 0x42401082428f5b 0x81c16c47af8186)) (q (w 0x1ece1cb84848f63 0x12123dac4570909 0xf323dbc39708a6 0xbe425e47b9891e) (w 0x41c00f81028f77 0x150c265855c8f7b 0xa840f282d88f7f 0xa823e0c2870ed2))))) (q (q (q (q (w 0x1f0e16a82db0422 0xa84102807f03e5 0x1f0c14387690f82 0xa9410981b683e7) (w 0x1f0616a82db053e 0x91a3e2c7a907b5 0x1e8a00fc01f0042 0x130c33f47a38b2e)) (q (w 0x79c381467f898e 0x1c0e06383cc83cf 0x1c0a3e3c53b0485 0x16cc00347c9875e) (w 0x1f2e22a83e08b67 0x1234264854f0971 0x1f3e02b832e8f9b 0x1da23e8c2070ed1))) (q (q (w 0x1f4e16d82d9054a 0x157a3eac2ff07b5 0x1fc09747d789ae 0xace15c82b28fb3) (w 0x8ac13081e904bd 0x1f6e2a882608573 0x1ad23b6c76d0485 0x30c3c646b588aa)) (q (w 0x9640f5812e8fbb 0x79412c47df856e 0x1f8e15982608fc3 0x1f8a15cc2b90b69) (w 0xbfc19545b58a9a 0x1f9628985828fc7 0x1f9e1cf84d10675 0x1fa60a282a105b1)))) (q (q (q (w 0xa2a3f5c4d70ab1 0x12ca3f6c1b3036a 0x1f8416c47ef891a 0x8c1e647e1854a) (w 0x1fce15382588fe3 0x1f9a3fac0df0205 0x140c28947e78626 0x1b3a3fbc5890b0a)) (q (w 0x1fda3fcc22b01be 0x152427d856d0d92 0x1f4c3e887c08adb 0xa1c10982da8fa3) (w 0x1f4e2998496850f 0x144c0db82b50b09 0x161c29585888ff7 0x7c61c181f08b0f))) (q (q (w 0x1f221c1c0450d89 0xfc4370458987de 0x1b8607786fc8d8b 0x1e621f3c0f107cd) (w 0x15443ad46fd8a8e 0x1e660a187c28eb7 0x1a0f9c14303e5 0x169400345af8b5e)) (q (w 0x1e2d680068b4b 0x6c22d6c5e30361 0x17b411441b18bca 0x178e30283448453) (w 0xd122f2c6070689 0x18341a245ed8c16 0xd1630783448c0b 0x122a303c6190915))))))) (q (q (q (q (q (q (w 0x186c245460b8c3a 0x122e30b848a8c1b 0x15a2307c62f0ad1 0x18c42b446178c66) (w 0x15a631485688c33 0x17ea2ecc62b0bb1 0x18ac2d645fb8c56 0x178e31585e28b5b)) (q (w 0x15a2245c62b0915 0x18b42e845698c56 0x169631685a48ba3 0x17920d8c62d0361) (w 0x189c2e945e58c5a 0x177631385dc8ba7 0x17fa2fac6270be9 0x189c11445ff8c4e))) (q (q (w 0x181e31386068453 0x17b2003c621000d 0x18542fb45ed8c42 0x180630a86008bef) (w 0x18122d7c6150b5d 0x17c42eb46058c2a 0x17862f885e08baf 0x9622ddc5f10b75)) (q (w 0x137c28745f18eb6 0x185603087e68a1f 0x54411182210e79 0x1e0a30dc23d0472) (w 0x18861cf861d89b2 0x13641cf82ef0679 0x18a62a884b88c4f 0x13ac144462b830a)))) (q (q (q (w 0x90c249862d845a 0x136c0af87c7048e 0x1db414482408c5f 0x18ce11782428c63) (w 0xacc37c473d82be 0xe7c273833a8eb7 0x134c27d85148f07 0x1f0e0ae82428a2b)) (q (w 0x1f2622c839708f9 0x12d427581810a25 0x152427d85150b06 0x6da28ac4db091a) (w 0xb42108c211040a 0x10f43864583851a 0x1ff611382528fcf 0x11da3ffc4230781))) (q (q (w 0x200e2118801887a 0xd32400c4251001 0x952402c46308c2 0x3c436e480782e2) (w 0x202623183e08dbb 0x3ae07580f1001d 0x942405c5250951 0x13ec28c480d83b6)) (q (w 0x20462b2857a901f 0x165435048138522 0xc3c25948158cea 0x3a40bc4fb09a2) (w 0x640cd402d805a 0x206e27d858a9033 0x15e240ec28d0af5 0xd7c21a481f8aca))))) (q (q (q (q (w 0x189427b4821879a 0x7dc0fd85e89047 0x209e14b82c8904b 0x20a627f81890969) (w 0x1c8a415c5330b15 0x5ac0cd482d8182 0x20c61d383c0905f 0x84c10382a30fc9)) (q (w 0x53441747e58b2a 0x1344187833a905f 0xe541cd834c9067 0x20de1a58434906b) (w 0x181241cc2bd0fed 0x182241dc443087a 0x1ffa41ec443087a 0x13c42be47ff874e))) (q (q (w 0x21061be858a907f 0x7cc3ce81ef0ed1 0x6da0f9c1430f32 0x12e2103c213040e) (w 0xf823ccc3e90a72 0x7b40c6479d861e 0x3a0f6c4b90966 0x1fc0484843876e)) (q (w 0x16342ab42098412 0x6440d245578a82 0xa4c0bb8250834b 0xdbc1b584a482ef) (w 0x211e22f83de908b 0x11e240bc54b102d 0x4dc3ba4849871e 0x116c1c984849097)))) (q (q (q (w 0x213e030800e909b 0x30c0844851817a 0x13ec3f2485380d2 0x10c18e47e58a92) (w 0xf8c1f2845310ab 0xfcc07086d490af 0x216607383e28dab 0x1c3e073870f07c9)) (q (w 0xc7242dc4dd0ab9 0xf9442ec3e306f6 0x374083485f876e 0x218e02e813d10c3) (w 0xb52432c0d7001d 0x1922433c2870546 0x422323c6470982 0x1252324c103007e))) (q (q (w 0x7c42c548698f8e 0x7ac2a8818e83e3 0x21ae1b9830683d7 0x4ba436c52d0929) (w 0x14dc0f84085810a 0x1ea63d486a283e3 0xa34066825902d6 0x58c249486f8d52)) (q (w 0x73425a487189d6 0x123424941cd8966 0x21d62c687ea90e7 0xf92064c0c90f19) (w 0xbac1e84877875e 0x132c24681cc90f3 0xebc1e441cd8a86 0x50c10882d08997)))))) (q (q (q (q (q (w 0x150e07a88768423 0xf0a43dc39f0909 0x14fa207c40b081e 0x5cc12a487d891a) (w 0x220610f852890ff 0x220e2be84f10399 0x120a442c4411095 0x152440d48878742)) (q (w 0xc3618684b29037 0x91a444c5490a0a 0x13ec2c0488b82be 0xfbc35b488d8a92) (w 0x114c3c9488f875e 0x140422c858688a7 0x1e4e13f82388a03 0x224e10f88918172))) (q (q (w 0x5a244ac54f07c9 0x85c37a489783a2 0x4fc08148998b2a 0x227603781049137) (w 0x161a369c54f0da5 0xdec1f2489f88ba 0x52c08148a187c6 0x1c9609e87249147)) (q (w 0x229609e806b01fd 0xf32453c295058d 0xf2a454c3cb06be 0x12c1f148219042) (w 0xc5c1f048ab87be 0x5cc39b40f181e2 0x1b9620386e4862f 0x11ca39bc3110e01)))) (q (q (q (w 0xc4c19c48ad870a 0x100c22b86dc915f 0x22c606e80fe8dbb 0x11f243cc0c710f1) (w 0x1a4313447d88aa 0x22ce05681008c4f 0x125245ac3b30e45 0x116c23f48b7891a)) (q (w 0x22ee17583329173 0x94a45ec14b0909 0x22aa45fc21f052a 0xedc36948ab876a) (w 0x230e05687669183 0xc2c1ca84d91175 0x231609b82c69177 0x1bda43cc3ff10f1))) (q (q (w 0x132a37bc0c707de 0x11841f144cb85d6 0xa3413148c7876a 0x232e1da83e29193) (w 0x124239ec0bd0e79 0x225e29c8495112e 0x22d2466c39f0679 0x18408348b5817e)) (q (w 0x12a2468c0e3119f 0x15343bd48d382d6 0x235615482588ef7 0x90a46bc18504bd) (w 0x50408148d9818e 0x8c015810491b7 0x104021870e91bb 0x151c3c5470f8aa6))))) (q (q (q (q (w 0x16462a985908f17 0x151e203854710b5 0x216e201806f020d 0x1d0a46fc1cf02d1) (w 0x123440b474382be 0xf8c18c8842902f 0x8fa470c54f07c2 0x1ba211fc15f045a)) (q (w 0x154412d42018402 0x238e2a484b28dd3 0x239627d85490975 0x239e14c829b0b85) (w 0x16ca474c48d0c55 0x12ba475c0b30176 0x9c408844af813e 0xe4c1cc834c8223))) (q (q (w 0xe0c06f825884e3 0x152c1da88468707 0x446088812a908f 0x87c111801d0b4d) (w 0x23b61df8239047a 0x54a474c4cf11d1 0x16bc2e980d1100e 0xf6a477c5e90bce)) (q (w 0x23c60688255007a 0x1c6e14a84410e35 0x1c0a371c5e50dc5 0x1eaa247c8d9091e) (w 0xc3c3e647038312 0x1b5e36b83d891e7 0x1efa47ac53d0485 0x16342ac48f787ee)))) (q (q (q (w 0x14d41f444e589ca 0x3843de88e091f3 0x1d8c24a48fb8282 0xecc41648fd8926) (w 0x8fe142823e905b 0x1ec247fc32308e5 0x219c14387690546 0x13e639a84f88547)) (q (w 0x1ec625a837d0635 0x219e071805f01fd 0x6aa3d8c7b10c55 0x100c375490182c2) (w 0x1d9620187648dd7 0x40c07f806f0811 0x2416200855e9207 0x1c0a483c5630a51))) (q (q (w 0xe1423c47038aa2 0x16362c687a49213 0x1b4a3d2c0db1181 0xfb426548c187ea) (w 0x22d61ff88b48997 0x1e922c6c5490b19 0xfe431047a587ea 0x185620186148c43)) (q (w 0x150a3e4c5930f91 0x100c31345438aa6 0xfb61f688ba8c4f 0x20da151c5950545) (w 0x14b425d4837868e 0x150443a44b7896e 0x108c21483448977 0x191e33f864690eb)))))))) (q (q (q (q (q (q (q (w 0x221a45dc60b0a51 0x14c424748878b26 0x123e200855b0a5e 0xf0a297c2ff0949) (w 0x1fe4350455b8a46 0x69a485c6570cce 0x32a486c05f0306 0x1122487c00d0012)) (q (w 0x952488c5e50c26 0xcb2489c0cf044e 0x245617d868706da 0x40a48bc1bb02a9) (w 0x42248cc0db017a 0x1de248dc3fd0296 0x31c0ae87c709b6 0x247439e86ba923b))) (q (q (w 0x3c02f87108d77 0x1aec48e80c70e7a 0x2476283858a8d77 0x1e7e2a4879f0979) (w 0x247e2a5845507d1 0x94c128803901a9 0xfc02183e081ab 0x158c22285769243)) (q (w 0x1abe35785789247 0x170a301c603060d 0x1572492c445088e 0x133c25a49278a8a) (w 0x18fa494c48d030a 0x145a495c683071e 0x71428b492d8a12 0x168c2db41c583a2)))) (q (q (q (w 0x54c2d785d48b6f 0x24c6223857c925f 0x2092499c5b30689 0x24d616382cb051e) (w 0xedc2a980ed07c5 0x24e61ad8334926f 0x24ee07289210201 0xf822c8c0e70b21)) (q (w 0x24ba49ec8e1063a 0x24fe11b82390032 0x250622382fb07ad 0x250e21f843b0c11) (w 0x1d2a0eec1dd09ed 0x1d2e12c875b02fe 0xd8e1b1835d08fd 0x24ca03bc1d700ed))) (q (q (w 0x154446b41d785be 0x3141ff83d091af 0x334081494585da 0x24a62a88928928f) (w 0x12d24a4c0430635 0x17fc183494b8992 0x181c304494d8c12 0x2546073825e929f)) (q (w 0x6724a9c17304a1 0x87c4a9495582e6 0x255e09a847a92a7 0x246a4acc1730ea9) (w 0x7411e491b818a 0x16cc301495b8e92 0x1dde3bb82628c07 0xf624aec5750a51))))) (q (q (q (q (w 0x35c081495f819e 0x258605f810281af 0x41a4b1c4370901 0x1484128496581ce) (w 0x25a61ea825692cf 0x9624b5c0e101fd 0x9f42f5496d81ce 0xab4351427784ee)) (q (w 0x5cc40587288bd7 0xebc2a986d48e53 0x1ea617f87a89017 0x1f122dbc5b700b5) (w 0x1ea23e2c30501a2 0x334459496f82e6 0x22ce1d286a50786 0x21561f288550201))) (q (q (w 0x259a4b8c0b30b4d 0x5cc14a872912d2 0x25ce026831c92d3 0x14be35185230a5d) (w 0xc724bac44108e5 0x13cc2bb4977808e 0x12c18d49798886 0x25f615382d892f7)) (q (w 0x17a24bfc42908f5 0xb1a14bc2970522 0x1cd40ee49818266 0x260e1b983448e6b) (w 0x1ce24c2c5970de9 0x1474253498783fe 0x262e02b832c9313 0x129a0bcc1790f89)))) (q (q (q (w 0x6aa253c1df03c6 0x65411b498d89b6 0x17020cac2c50e76 0x22722e0c0d5000e) (w 0x149c3a8489d87ea 0x11c095498f9122 0x4ae05d85a8808f 0xc1c01b803d0339)) (q (w 0xb2c14082969323 0xb2408a82c49327 0xb8c2058830822b 0x14a2418c5f9068a) (w 0x11744434995881a 0x111c0ee881e932f 0x26662f381dd852e 0x19d42a882a704c1))) (q (q (w 0x5f24cdc69b0cce 0x26760cd819f03b2 0x1c4a4cfc03d0335 0x1c4e33386a10456) (w 0x5540ce81ad02f9 0x199a4d0c99d122e 0xd4423d47f38fe6 0x269630c85289347)) (q (w 0x16bc2ed85d51341 0xb7c30149a78b4a 0x95c0b883451353 0xdc4222829512d2) (w 0x66a4d5c3a507b6 0x26b60b98955122e 0x26be2d786030baa 0x26c60cd89170339)))))) (q (q (q (q (q (w 0x26ce00a83270b41 0xa5435784a304ad 0x169430186130892 0x264c16449b586e2) (w 0x26de40988251327 0x170a4dcc4a30af9 0xd442d049bb8606 0x15f42068982937b)) (q (w 0x260e2d782970af6 0x50442988d1001d 0x26fe04b80cf0cb6 0x2706268839f0665) (w 0x270e2c981410dd5 0x248c183849f0a51 0x16a4e2c343081a 0xc0c4db89a10266))) (q (q (w 0x175c2dd89c50e92 0x17e42fb85d90bf6 0x1684171809b0be6 0x16e1eb803b06aa) (w 0x18242e785dd1341 0x33c4d045bb8bc6 0xd142eb85e10b66 0xbec19382ff136f)) (q (w 0x19ac36c89be938f 0x9344d849bf8b42 0x109c4db49c98a52 0x26fc17d832705fe) (w 0x26de01d83550c9e 0x182c2e785e11341 0xbfc294848b8916 0x169c02d809b064e)))) (q (q (q (w 0x1b7e1eb803b0dbe 0xd542d080cf00b5 0x10344e383d70076 0xf5c01d83550dbe) (w 0x16c4db867080b7 0x16e1d283d70d4a 0xa342a889b90ce5 0x5ac115825904be)) (q (w 0x20fe41f84b68dbf 0x93c0b98673099a 0x193c33586df0cb6 0xe941eb82f9019a) (w 0x27144dd464f82d6 0x176c2f3822902fa 0x21ac2be417d8362 0x18040be829512d2))) (q (q (w 0x193c40981fb104a 0x740cf819b03b2 0x16c00182e1002a 0xe941eb803b06aa) (w 0x33c485405b8d4a 0x5f61aa803b0b42 0x122c294840d0b75 0x2722114c9a70136)) (q (w 0x122e30585d5081a 0x33c2d985af068a 0xbec19382ff0452 0xec1aa83a502fa) (w 0x16c62d880d282fb 0x1b8c181899d0bbe 0x18322ddc03b084e 0x103418385290c02))))) (q (q (q (q (w 0x1b6c4e043438686 0x1a0a36fc69d0d0a 0x239236fc6df1386 0x19f434c8695099a) (w 0x5ac2dd81730dbe 0xb8400a801d0336 0x1084352817d0006 0xf5c17c835505ba)) (q (w 0x66202dc05b074a 0x1cfc2d0417d82aa 0x16ee4d982ff02e6 0x1b7e17082fb1265) (w 0xe941e1805b0789 0x175c25089b080b7 0x26c20685f90a52 0xd542d0874905c6))) (q (q (w 0x1f8433346e38076 0x52c2ce82db0ed2 0x67c0fa86570d2e 0x334371873f803a) (w 0xf5c18182ff0d4a 0x127c49146e3874a 0x1d2404d840d0a52 0xc0c37180151366)) (q (w 0xf5c01d835505fe 0x268204dc6a5074a 0x17cc2fc85d90bae 0x8a224fc73f05c6) (w 0xe9424f82e105f6 0x8a601d8355019a 0xaaa24fc2bf1335 0x127c32986510806)))) (q (q (q (w 0x26c114804f064e 0x1a941d283d7019a 0x25341b989308137 0x66c127824d0686) (w 0x16ec4d985a1003a 0x8a61aa803b019e 0x1b7c2d985af0915 0x16ec4d983a505c2)) (q (w 0xd0e1aa803b019e 0xe941eb809b0452 0x2614350409b8d4a 0x67c0fa86970453) (w 0xd0c4d985a1003a 0xd5404d890b019e 0x1a941d283d70076 0xe941e183c500b6))) (q (q (w 0x26e2d9898280b7 0xd0e181816f0b85 0x972133c2670a51 0x10ac02d448b8552) (w 0x12e202dc3a50786 0x207412e449f8316 0x6da295c52b0ac2 0x9742ddc29f054a)) (q (w 0x109c21789328bb3 0x4c40c46e3816e 0x1f8605b85a68e7f 0x20660098019033d) (w 0xa542be83730dc5 0xe941eb803b0132 0x16c4412481d8d4a 0xec04c88190b63))))))) (q (q (q (q (q (q (w 0x19d4409881d0b4e 0xf5c01d805b0132 0x1f8240ec6a5074a 0xe941eb803b0132) (w 0x5044cb47e18d4a 0x182a435c6970c7e 0x186429486e30606 0xe94161828f0496)) (q (w 0x16cc213811d022e 0xec04c80b70b5e 0x7fc43586a08497 0x207433a87e10496) (w 0xf5c352842100b6 0x100c341424b874a 0x1b8c08182fb0587 0xf5c01d86970296))) (q (q (w 0x1a9412580cd0132 0x8d402d80ad074a 0x207601d85a68c33 0x1b6445948e587ae) (w 0xf5c1e0804f064e 0x158c36f48b3874a 0x93430582df0a52 0x245c0cd81730c9e)) (q (w 0x16bc2ea85b30782 0x1a941d283d70076 0x193e33881411166 0x16cc2fc86df05c5) (w 0x18641e0801b0132 0x1a941d283d70076 0x26a2491c23500b6 0x93c3868923067e)))) (q (q (q (w 0x22cc327819d12aa 0xec47286710282 0x18641e0801b07ae 0x8d402d86a50132) (w 0x209408a464f874a 0xd12409c813052a 0x204c32748b385be 0x6c04c85af11ca)) (q (w 0xf5c01d86190782 0x8d402d86a5074a 0x1a941d288e48c9f 0x7e60fc85e69027) (w 0x26c436f824f0e19 0xec2d785d505be 0x239635283a507ae 0x3fc201804f0d06))) (q (q (w 0x1a94066814b0206 0x204c34b83a50782 0x2641e0801b0c9e 0x16c05683a50d4a) (w 0x8f230cc619046a 0x1482327c14f04fa 0x8ec11e819f0582 0x25c2160c015003a)) (q (w 0xb0404d49238176 0x26e1e2864f06aa 0xb060a781bd0479 0xdcc498c5630689) (w 0x1c324a6c57d0af6 0x168435586df0532 0x87c06786ed029e 0xd5435283d70076))))) (q (q (q (q (w 0x1c361d283c3078a 0xcca4b8c01b134d 0x260e201839f09b2 0xe941eb832711c9) (w 0x1bb40a8870c91cb 0xc9c17f899c8e1b 0xec05d85a6930b 0x22604485b6932f)) (q (w 0xa64408499b833e 0x87c0a786aa934f 0x186630c86568d57 0x204c11188910ce9) (w 0x26c33a49a982a2 0xec4d4823b0446 0xe941e186a507ae 0xc9c16181068137))) (q (q (w 0x7d40b5819d009e 0x1b0415382d104b2 0x8e413a82bf0cce 0xf5c35280cd0446) (w 0x26e04d83a5078a 0x17744ce84270685 0x7660ec82c10bce 0x8ec0cd819f0442)) (q (w 0xf5c01d8151002a 0xf0c1e283550d4a 0x26c34b42c1874a 0xec49182c11026) (w 0x26e35283a507ae 0x186404d80b90e19 0x11cc47289bc8137 0xf5c01d842b0782)))) (q (q (q (w 0x1f843528099074a 0x15f41b987348583 0x1ffc12781730852 0x6440c819b0782) (w 0x1f8416080130036 0xe941eb86a500b6 0x9942bd42c18136 0x1d4416042658aca)) (q (w 0x238a04dc09b074a 0xb0626484fb091a 0x169a1a1c9850b41 0x1c3601d861982a2) (w 0x207400a85b1033d 0xec386823b0442 0x122e2a6848a8b63 0x87435086670cea))) (q (q (w 0x1b7c306840d0a52 0x5442d785a105fe 0xd0a206c355074a 0xf141aa85a50bb6) (w 0xe941eb803b0786 0x7640cf43438d4a 0x8841a180150336 0x3342d8840d0476)) (q (w 0xec1e183c506aa 0x76635283a507ae 0xd0e17d82ff129d 0xbec1a186051349) (w 0x15a43068528881b 0x1d242f985f70606 0x109c13d840d05c6 0x76400182230472)))))) (q (q (q (q (q (w 0xf5c1e183c506aa 0x76604d805b074a 0x40a2b4c54d04c5 0x7f40fc45b18806) (w 0xbfc193897083f3 0x1c3604c89968bb7 0xf5a044c0890339 0x1b8c1e0470d8e1a)) (q (w 0x204e13c82c68e6b 0x76240cc0990b4d 0x18344ca41d98fc2 0xf0c1e283550dbe) (w 0x207617f83a5043e 0xf0c1e283550b41 0x2ec0a886ec91cb 0xe9440e88e49247))) (q (q (w 0xf024a7c9230b5e 0x2e44a748b39166 0x1cd24a7c0cf01a2 0x3fa39ac19f064e) (w 0x16841a880890262 0x1b8c0b9804f0782 0x33430189af00f6 0x16f405683a507ae)) (q (w 0x1a9406880cf0b52 0x4ec134812292e3 0x93c12682c50a52 0xc9c19189b1010e) (w 0x6b403d86e30782 0x1cd40aa81c10386 0x16a42e685c70b7a 0x1b7a03dc5af0baa)))) (q (q (q (w 0x93429488250ace 0xf0419382df1362 0x1ec2ea82bf0496 0xbec2d782ff0c1a) (w 0x3441eb894f00b6 0xe940ec86a5019e 0x6fc09d8122810f 0x159c2f381f9037a)) (q (w 0x5b4126852904d2 0xc9c16f86df1362 0x1ec04386e30782 0x16c17d82ff0c1a) (w 0x171c1d283d7129e 0x16bc2ea85a90b9a 0x76435280d1019e 0x5cc0d6817c80f7))) (q (q (w 0xcfc1ab860312e2 0x17541d283d70b42 0x1a9406880cf0b5e 0x14a40d78616810f) (w 0x266c306824d02aa 0xdac1ba83030112 0x46c21381170dc6 0xe941eb80870782)) (q (w 0x33c2d785d50b66 0x1682043c6a501a2 0x92c4d783c1067e 0x33c15f81ff0b6e) (w 0x16c03d808701a2 0x1a941d283d7129e 0x19d2044c09b03b2 0x7d404486970452))))) (q (q (q (q (w 0x253c02d807b010e 0x26c35283a507ae 0x253c02d80b703b2 0xe940ec86a507ae) (w 0x1034133823880f7 0xe941a186df0446 0x2261dd807a810f 0x206204dc42b00f5)) (q (w 0x16da08dc03b0036 0xd444d78475026a 0x46c47f85a1067e 0xf041eb801b0076) (w 0x1ec1d286a50132 0x16e04d808900b6 0x18fc34183851315 0x164c44386eb0906))) (q (q (w 0xf5434b814100f7 0x2092044c4210872 0xc04043409b8442 0xbe434b89830d06) (w 0xd54207808907b6 0xe941e282dd0786 0x15a4022818e810f 0x161c29b850309f6)) (q (w 0x21a044c54d0b0a 0x21e35083a50ea2 0x46e16f83010dbd 0x4ba091c40310f5) (w 0x22606f82bb0112 0x21e02d80b9010d 0x66a0aac037133d 0x5541ed80390066)))) (q (q (q (w 0x224404d82c482ab 0xd54302829704fe 0x2e41e183c50c9e 0x16c2238445074a) (w 0x4fc0444087810e 0x10e435086750cce 0xe0c0974089902a 0xa9c06f83a1072e)) (q (w 0x1a5c360859d0906 0xf0c21086750cce 0xe9404484410172 0x21e02d80870872) (w 0x8f2044c02711bd 0x27204dc14f0506 0x12ac306409d819e 0xd140b6852906ee))) (q (q (w 0x1aac477860f103a 0x1c2d788e50b66 0x248c13d8113013a 0x87c11c840f11e2) (w 0xe941e183c506aa 0xf6a003c6ed029e 0x15d445d417d819e 0x16c05c8006831f)) (q (w 0x13ec4a54007810e 0x1612043c549091a 0xcaa0d6c54d0552 0x26820d7c30100a6) (w 0x6fe1ed87d5064e 0x7660ff81331325 0x20942518297103d 0x67c0cd83db03f6))))))))) (q (q (q (q (q (q (q (q (w 0x7400a80d3133a 0x722001c5df0006 0x4bc04982b1056e 0x3c02e807d011e) (w 0x8ac06f83a10fba 0x199c34b863f0282 0xc2d980970cae 0x17941a285bf03b2)) (q (w 0x10e448584470c0a 0xd5402d840f000e 0xe1d283c3078a 0x26c417185f70ba9) (w 0xf6c0198039065a 0x24e000837106da 0x14c4d8803907b5 0x18143a485d50602))) (q (q (w 0x7aa029c0010126 0x4bc3f98261008a 0x19d436082a701be 0xc21c86570cce) (w 0x103c1e1835500a6 0xe9402d8007078a 0x116220890a8007 0xe003805b0006)) (q (w 0x364069c0e3001d 0x1e343b685b50393 0x195c33386a10456 0x17542ef81be83b3) (w 0x176c1ed41bf8132 0x7ae00d83a50b4e 0x7aa0fcc0ad03b1 0xb7c0298605037e)))) (q (q (q (w 0x16c20dfc3a50036 0x1b8a0f5c0df0282 0x1f8c34d42298162 0xae43418551037e) (w 0x3fc081804f0806 0x199c34b80df0282 0x7e422284470cae 0xc003805b015a)) (q (w 0xe003805b008a 0x1ff2022c4c90921 0x77441241bf819e 0x7400a819f03f6) (w 0x18141a286230b66 0x6fa0eec44700a6 0xf6a0fcc22712ba 0x540cd8307049a))) (q (q (w 0x14a42d9801d05c2 0x111c1d2860d03f2 0x7400a819a844f 0x1ea125c9130b66) (w 0x10e4350891106e2 0x48203dc6970282 0x67c0de81fd0276 0x249400e8015002e)) (q (w 0x159413481dd0b66 0x5cc306822703f2 0x17f42e4824b02da 0x17942f683450b96) (w 0x14c03d84470c0a 0xf14207842106aa 0x26c200bc3a50786 0x4ee0b88037806e))))) (q (q (q (q (w 0x3440b8803707b5 0xc1a01bc5d10b4a 0x4ec12585fb02e6 0x20c417185d70be6) (w 0x1d042c3413b8682 0x1eb425484f10a4a 0x5c42d9419f82e6 0xa540df89ab04ae)) (q (w 0x7dc0fd8998837b 0x3442d485af022a 0x6c01b861f037a 0x25a414a81bf074a) (w 0x47408b82c6822b 0xe9414a81150782 0x5ac0434115802e 0x168c2e789b1023b))) (q (q (w 0x112409d8301064e 0x1a841d280370c26 0x6f408e8912837b 0x4ec4da411d8d42) (w 0x5cc18287d51226 0xe941ea811d0d36 0x5342648494823b 0x89412688250332)) (q (w 0x1a6c305848d0a52 0x4ec2c9819e8277 0x16bc30984490822 0x26406880370b66) (w 0x10e41d2811d07b6 0xb7408a86a10d2e 0x1c00180170036 0x15842c0403780b6)))) (q (q (q (w 0x15242c984fb0276 0x26434d85b30b5e 0xddc04983db0f5a 0x6c01b833f06e2) (w 0x5c21c83a505ba 0xc08a86a10d2e 0x1a0a01bc05b000e 0x21ac2c986eb0f9e)) (q (w 0x1084205807b06a6 0x1a840a080370782 0xc1d281150d2e 0x11201bc05b000e) (w 0x6bc1144045891a 0x4dc4d183448127 0xa8a08ac01b0b66 0x19d4350811d827e))) (q (q (w 0x16c22080070cae 0xcc4d8413b8326 0x245c4c883db0072 0x64c001415582aa) (w 0xb542838768837b 0x7762cb82af0b0e 0x18242d9860703f1 0x11142238053068a)) (q (w 0x1a5c36081dd0d42 0xe9432b86750d36 0x64c02d8439000e 0x6f600d81bd0276) (w 0x214c32488650205 0x1a5c36086830806 0x1c0de82df0cae 0x6f609d80ad0326)))))) (q (q (q (q (q (w 0x2dc114809302a9 0xd1430485d70bfe 0xe941e0840b000e 0xf04217819300b6) (w 0x1ea049c3a5037a 0x4ec049833f088e 0x6f41e0840b0842 0x1f5203dc05b074a)) (q (w 0x1f543414093819a 0x42407f8403019a 0x168c2e789b1009e 0x5cc489873f0f8a) (w 0x4ec00186970d82 0x1c1d280ad00f6 0x205416a407b8326 0xc3b980168277))) (q (q (w 0x64c003805b074a 0x14c08a400380f6 0xf0c1e083510162 0xe9409b842b08f6) (w 0x16c21d843f000e 0xe0018193006e 0x5ac0b980870d35 0x1a0a00bc6a1000f)) (q (w 0xde333869703d6 0x23ac029c21f11e1 0x85c14387e880b7 0x139c466407b8b3a) (w 0x136c434411580de 0x1d0c334415582be 0x56c2758492837b 0x2e432141dd89b6)))) (q (q (q (w 0xe9432683c3023a 0x126208ec8990006 0x7ae26d815b09d6 0x1d2a08ec11d0d41) (w 0x14dc2c241f98576 0x153406f82bb0d9e 0xbdc03381aa83fb 0x22940f8812e844b)) (q (w 0x219c06f82bb0d9e 0x47433a41f18a9a 0xb5414f8200823b 0x191419c422785b6) (w 0x20c088812e8497 0xe9402d408381ba 0x13c48a868280b7 0x3340a080ff0eca))) (q (q (w 0x192c1d2837107b6 0x18b424b41118006 0x57c44587c70486 0x47415f80030c96) (w 0xe941e082dd015a 0x133c45b411d8d66 0x24fc0dd82c4849b 0x12840bd4261846e)) (q (w 0x9a605c865684cf 0xa1e1d2811d0786 0xa7e201806f0f05 0x1b0a162c30107b5) (w 0x100c08a430380de 0x152415e891c822b 0xb1606882c4857b 0x1d72182c42b050d))))) (q (q (q (q (w 0x1d94341432782be 0x126219fc64b0d2e 0x136c24181ab0a22 0x3c02f815f0b26) (w 0x2f400184390c96 0x2b41e282dd0186 0x1a5c0a083a50222 0x102c210842f1222)) (q (w 0x932088c305050e 0xc325424d82be 0xd0e06686ce8683 0xd5e03784030209) (w 0x1bea088c1110cad 0x83c0db437181c6 0x1b8400743758406 0x1a5a1bbc64b0cea))) (q (q (w 0x173c0a94383860a 0x1fb410585128777 0xaa411381ad05b2 0x2b43be42278b2e) (w 0x7c606f81f10d9e 0x19d2206c1410705 0xc3258667044e 0x4441c182350872)) (q (w 0x7c43334227881a 0x1034113827f0682 0x14a20f8c1110872 0x274497422784ce) (w 0xf1400e81130506 0x87c05c86ed0472 0xe9408881f100a6 0x6da04ec2870006)))) (q (q (q (w 0x1a72088c2b70562 0xc0c342411391d2 0x1a820f8c6990db6 0x4c4481409d813a) (w 0x1acc056847704cf 0x11ac2aa83d3077a 0x1682143c6a5019a 0x26400d83510646)) (q (w 0xec35984730782 0x10ac35283a507ae 0xac63a186528133 0x17c033873d001d) (w 0xc0e20186c2856f 0x1f1c34d84cf0929 0xb74341815f05fe 0x104608e8656881b))) (q (q (w 0x11261cf84e70a31 0x3a069c0d30ccd 0x30c33387130306 0x1a9406681d9017a) (w 0x8a223ac09d0682 0x103419f83c505f6 0x33432583a506ae 0x1b0a288c1410006)) (q (w 0x109c02f86df0586 0x30c1e2800f06aa 0xe9428880ad017a 0xf5c00180cd0c96) (w 0x11d435280cf01a2 0x27418283a50d2e 0x2392161c6570822 0x1a6a182c01d0236))))))) (q (q (q (q (q (q (w 0x8cc46b441191d2 0x144605c82c288eb 0x165c154820b05b1 0x1a9406681f90cea) (w 0xc32586bf0cce 0x740e0892e8417 0x33c3768239078a 0x82c10f80530d4a)) (q (w 0x27400183a50a22 0x8f2105c3830586 0x9fc2138223060a 0xf141e1803b1122) (w 0x216c3414305874a 0x1a9418283d68707 0x82c1d28511013a 0xbfc089420b8586))) (q (q (w 0x2640f8411385f2 0x1a9406680030c9a 0x47204cc20b013a 0xf5c04c82fb0452) (w 0x2741d286a501a2 0x82c32680ad037a 0x93434e411d8006 0xf5c16e809905fe)) (q (w 0x193404e83a5078a 0x47608e80030416 0x135446b853b0c55 0x1bb40a68494837b) (w 0x1a7433484cf091a 0xb7404c82ff0226 0x19641eb8511078a 0x274105864d023a)))) (q (q (q (w 0x5ea04cc003074a 0x244c0df809d83be 0x176407483768227 0x55c0ae86670456) (w 0xdda08ec2470dce 0x8ac3f980e90f86 0x4743b4866702fe 0x55e050812c823b)) (q (w 0x9542ba829b044d 0x16cc459415d84a6 0x2c416281df8452 0x2b408e833f016e) (w 0x111c2228003074a 0x7c604c8441027e 0xb84206817d0b65 0x10bc1a283c5058a))) (q (q (w 0x1a5c19f87650d66 0x111400183a5023a 0x264220813f088e 0x8040d5411d83e2) (w 0x7c60af823f09c2 0x17c06e86cd0812 0x15541e983bd001e 0x30c05e80990882)) (q (w 0x4fc03d411d823a 0x22c208ec341023a 0x2c40ef420180be 0x47433a41df816e) (w 0x10ac143411d8cae 0x82c03d86968417 0x19d41a0811d027e 0x100c468407b8cae))))) (q (q (q (q (w 0x5ec2f08822823b 0x128c0f0803d02f7 0xe941ed86af04ae 0xf14009832a8417) (w 0xb840eb401385c2 0x128c0f0817a83af 0xa542be896706e6 0xe941eb803b0006)) (q (w 0x82a0bdc0990d4a 0x26414a84470006 0x82e033800e83c3 0xcc195422781fe) (w 0x8a401b830107b6 0x111c22083a5077e 0x5541a042298132 0xe9411483c105ba))) (q (q (w 0x3fc049866482ab 0x3c24a8067099e 0x8040af873d0f8e 0xe943a186630282) (w 0x5541e2803705ba 0xd0404c8441074a 0x6840e38110806f 0xc9c02f83710306)) (q (w 0x2f4061800f02be 0x61c26781a68127 0x24e049866682ab 0x8a634b81410705) (w 0x24c01b425781be 0x77c1e240378682 0xa540df83a503ae 0x77e068807b0132)))) (q (q (q (w 0x4c4100c201044d 0x1cf44458275058e 0x78414a8341019a 0x89e04c803700f6) (w 0x69c34a848911a5 0x57c2708155092a 0x3c02f86830606 0x2f406183c505ba)) (q (w 0xf540ef8227015a 0x111c01b81e1019a 0x1ec1d28441088a 0x1f8401bc3410132) (w 0x77e158866282ab 0x169c04b81410401 0x77e01d81df019a 0x77c235826708f1))) (q (q (w 0x5541e282e10646 0xf5c2aa83d3077a 0xdc35280cd074a 0x24e1a080930682) (w 0x198c0a0885b0cb9 0x221435280cd04ae 0x1ec01b83410126 0x182c48340938132)) (q (w 0xdc0bd809282ab 0xf1201bc65700f6 0x24e1d2807b8172 0x134c315417b806e) (w 0x1a6c0efc8d70a76 0xcb20f0c2f905fe 0x48401981330722 0x46c08681c307b6)))))) (q (q (q (q (q (w 0x88c110815303ae 0xe9413f8891047a 0xefc22080370006 0x17b42e485e50c22) (w 0x11141aa83450bae 0x46e1708099088e 0x212090c59d0ce9 0x13c07f890f0222)) (q (w 0xe141cb83a1065a 0x1f7c0f581210906 0x37c0f0814101be 0xbe417f8410810b) (w 0x46c21c80848387 0xb7401b8235077a 0x256a042c17b0842 0x21411441e184fe))) (q (q (w 0x21604c844101be 0xdc100c0b90d65 0x55c0654085810a 0x226c09f82a700ce) (w 0x46c20486710d9a 0x15541e983bd0642 0x37c21c8037046a 0xb8a08dc0990882)) (q (w 0x4b4050800f0022 0x17cc0f08671054e 0x37c481890f0bc6 0x8d41de83d30aaa) (w 0x7843384011806e 0xd5408d8011027e 0x111421c8037077e 0x80404c8441088e)))) (q (q (q (w 0x199c0bd8037010a 0xf12008c0030c96 0xdc1d286a50e1a 0x9fc47640858022) (w 0x2861d283d70076 0x19ac36c806f0495 0x2840e183830296 0x1a9406683d705f2)) (q (w 0x4401b8003074a 0x216235808505ba 0x6f2050c1b10539 0x17c007411b8e0a) (w 0xe943a88696825b 0x199c042803702af 0x4438686a4810b 0xdc04283a50786))) (q (q (w 0x63a008c0030c96 0xbfc0ae82530bc2 0x21610f83a507aa 0x75c1a283530651) (w 0xf6c00980cf0b66 0xe940298003010a 0x111c22280370022 0x128418340138132)) (q (w 0x177c2ba86010a52 0xf540ae825504a6 0x744994085888e 0x2e41e2823b06aa) (w 0x4c04283db019e 0x87c0018445088e 0xdc04c83a500a6 0x16cc0aa40038022))))) (q (q (q (q (w 0x2532009c2e103ae 0x16cc2d485e70536 0x8ec132801d0382 0x1ec1df835511da) (w 0xc34386a5019e 0x2641d28053043e 0xe943a78011006e 0x37c46d4003806e)) (q (w 0xde06f82b88023 0x14e1cc82e90669 0x6a203dc7730d2d 0x13fc25a40859292) (w 0x55609c87528133 0x1b0a0aec0030d3d 0x4b20bdc05f01ba 0x166c144412d80ce))) (q (q (w 0x14c411681d50ab2 0x222c3e382430926 0x124a0c7c15f09be 0x14b428741b18ec6) (w 0x137c20287910abe 0x4b40c780ad00f6 0x1ee0ae83a50e7a 0x1254249802b0ec5)) (q (w 0x14b4298824302bb 0x1ee03d8656831f 0x1fea023c04b008d 0x63c2ac41bd9072) (w 0x12620c7c4df02be 0x13920e1c4e905ce 0xdd404241e18a82 0x77c11886ad06fa)))) (q (q (q (w 0x12da042c18511ae 0x7940c841df89e2 0x160a100c1ab034e 0x4fc4be422384ea) (w 0x8a61ce8486844f 0x250a121c39b0a35 0xbe40ef424b8bba 0x95e0a886aa83bf)) (q (w 0x1252132c38f0f9d 0x12e2133c2ef02ce 0x2e43b342878092 0xa7604f85f08513) (w 0xd32158c4fd0699 0x13f418642c388a2 0x77e0b581de85c7 0x6da15ac2b50d91))) (q (q (w 0x132443942fb9052 0xc0e09b82ca8603 0x41a182c1110be1 0xa544a9430d81be) (w 0xc9e12b82368647 0x1c0a19fc2210b85 0x1c8408043418a0e 0x8e21a9c06905de)) (q (w 0xd9c03b43718a42 0xd9e1f7859080ef 0x20a20e1c4d90385 0x134417143738aa2) (w 0xdd6261895485c7 0x23ea1bbc54f0f31 0x34041438388ae 0xe4629b852a8107)))))))) (q (q (q (q (q (q (q (w 0x212002c0050225 0xfcc1c1408589a6 0x20e1a580828227 0x25ea1c1c4411105) (w 0x24a4474808506fa 0xdf609b88a6810b 0x21221ccc13d0205 0x77c2be43bf8272)) (q (w 0x77e220873312ce 0x9721c9c3931171 0x15f21e2c52d0a76 0x14ec2788263051a) (w 0xbe406684b9096e 0x11042a8873307b2 0xf6e037871687ab 0xb1c11c828d0efd))) (q (q (w 0x10360fb88268813 0x1cb2040c081025d 0x1ec2208c48d099a 0x1dda213c1850aa2) (w 0xa3427884b70d5a 0xf5428f82ad0aee 0x17a21eac5510882 0x1052217c2790502)) (q (w 0xa0c2f444158ac6 0x14ec374444784f6 0xbe4278828d097a 0xf641ee86d7055a) (w 0x1eec1eb44878aa2 0x12262be82ad09e2 0x9f411e81bb0595 0x110415681de847b)))) (q (q (q (w 0x95401e83dc83bf 0xa541c143dd81a2 0xbc6178834c8707 0x53e10f814f11dd) (w 0x1cea250c3ad12bd 0x11d2251c29b02da 0x314007447581b2 0x1f404744b7817e)) (q (w 0x23e068880680fb 0x111c05780b50b5d 0x139626b8556888f 0x1c7a247c48f0abd) (w 0x148c1eb44ff80de 0x143e13f865a8a0f 0x2232247c401091d 0x31c1204511889e))) (q (q (w 0x1a8c12782ac8a33 0x24d2292c7a90d52 0x10b423d442f885e 0x7dc16445298716) (w 0x204a164c42f0526 0xa6419342918522 0xa6610f808f0942 0x8dc047881104ad)) (q (w 0x95e10f84a10532 0x1e604881d300f1 0x246157813f05ad 0xb6214cc3ff0791) (w 0xbac14c42d7828e 0xc9e0c586e88533 0xda1e7c0c7079d 0x17407f4037818e))))) (q (q (q (q (w 0xa040fd82ca885f 0x15dc0f184f683f7 0x10ec212847683c7 0x8f40fb861a884b) (w 0x45c3b341f78e72 0x5417241178232 0x250a08cc32d0652 0x5f223bc1190bea)) (q (w 0x1642dc85a5075a 0x5e4194832d002a 0x640a9401585fe 0x5f6056840880b3) (w 0x8e2204c6010bbd 0x1304335433f867e 0x130434244f78ce6 0x1304328452b8d3a))) (q (q (w 0x186411b45598caa 0x158613a87268abf 0x12aa2b2c0c5112d 0x7b2127c79b049e) (w 0x2302255c5310a76 0x25cc12c456781ce 0x129626184a48ad3 0x249a2bac3b710ad)) (q (w 0x13f43f7458189ae 0x164639883c28b07 0xd1c1cd85090389 0x10c423f41c58366) (w 0x15941e445a388a2 0x1884341456587a2 0x141a2d3c6970d12 0xc72283c84506da)))) (q (q (q (w 0x6322d7c3e508c6 0x16c625a84b3009a 0x98a099c133130d 0x113c0d645b5809a) (w 0x22e08f808a835b 0x12f208fc28302a5 0xde41a641538a72 0x113e0a587b486f3)) (q (w 0x1416282831511c5 0xf441e684190869 0x104e153841287a3 0x136160804d010d) (w 0x24b220cc53d1151 0x82a1acc34706b2 0x11d40c281a7121a 0x11d61fb85808417))) (q (q (w 0xd9a2c0c0ad0d8d 0xebc2a980e70b5e 0x2ec2e045af87de 0x4aa05dc21f0166) (w 0xea41e1412b8166 0x4d442440b38166 0x16e62cd86e48b6f 0x1faa2dec31d07d1)) (q (w 0xd6c24045c78b36 0x173621884808b97 0x173e1f980e10e15 0x20e22d81410105) (w 0x3a2e8c0c50799 0x91a2ecc06300ba 0x4e43af45db8f72 0x1412584a08273)))))) (q (q (q (q (q (w 0x14f42ed855c8497 0x181228cc5190dce 0xc542c145db887e 0x177627484908b07) (w 0xf9420b837b05e1 0xf962a783af11c2 0x153c259838107bd 0xa1e14381ec8703)) (q (w 0x18a2114c4330451 0x16643eb43df891a 0x113622688ca8bbf 0x68a2f1c46105e1) (w 0xbb42e841a3842e 0x101620285de8ba3 0x203a2efc27f1185 0x20ec2f445e58b26))) (q (q (w 0x13b412145e7881a 0x17a6278889e8487 0xa3412e853d0da9 0xc7c49c45f381ce) (w 0x17ee26b89048bef 0x178a2a1c3190a85 0x15142e345e388c6 0xf8c20f853e8a8b)) (q (w 0x14fa051c09f0146 0xf3420d83e5014e 0x153c1d780a30796 0x153c2c140a3891a) (w 0xf2e2748044814f 0x2c05143cd85e2 0x211c455831c8147 0x3cc2a983e887cb)))) (q (q (q (w 0x107e2a988588837 0x160e160804d0635 0x11221ac35b0869 0x1fc03c404589d6) (w 0xaaa03cc2050286 0x1a4427414381c2 0x171e16f876e840b 0x15ea053c4c9014d)) (q (w 0x17403e41e383c6 0x110c1c3847280fb 0x17f618c88948af7 0x154c11980ed04bd) (w 0x31606287f08c03 0x8a2301c13508f1 0x4fc48146078b3a 0x162c29b825a8c1b))) (q (q (w 0xdac283425b8a9a 0xf7c417849886d7 0x141e1c982c287bf 0x162e18d837b1081) (w 0x183e2a88313093d 0x58c24981d50eb9 0x1cba308c4cd091a 0xdcc1a681b70772)) (q (w 0x17c21dcc55105c6 0x29405486ff04d6 0x17c611585510a7e 0x9bc139829d0dfd) (w 0x98a14ec1b70be2 0x15c40f7853f0152 0x6d40c483410e06 0x15441dc8349053a))))) (q (q (q (q (w 0x183c133800f0456 0x6d630884cd091a 0x12340b1861111f9 0x1c0c0f78262853b) (w 0x1bfa0f7c5510312 0x2a43ed434184d6 0x1f6a052c0a50682 0x9bc13986ff013e)) (q (w 0x12342a880a50a7e 0x30414e40a58456 0x58c24981d5048a 0x8ac2468189036e) (w 0x97a005c0a50016 0x1544005822b013e 0x124c0ea82448017 0x3a40f7409f82c6))) (q (q (w 0x294005809f036e 0x1e32005c22b091a 0x2960b3826702ba 0xa7400785bb064d) (w 0x123411580a50016 0x3c07783048153 0x8ac24680a5053a 0x183c00740a58016)) (q (w 0x27c24a802b02ba 0x2c115848d02c6 0xbc42ee834c813f 0x98c139853f0762) (w 0x8ac258831b0096 0x12341b98871036e 0x30627e8551014a 0x3a074c779001d)))) (q (q (q (w 0x62c07480ef82ce 0x2c06084b902c7 0x3062a880a5091a 0x2c24681630969) (w 0x302052c551014a 0x1622052c0a5036a 0x29400580e9005a 0xc6424f402d891a)) (q (w 0xbcc15840c18aa2 0x3bc24a40e9801e 0x27c0db875701d2 0x154425c84b30312) (w 0x304016800b0456 0xbea074c48d014a 0x1254179834d0eae 0x154404f800f02ce))) (q (q (w 0x304016800b0456 0x2940748315091a 0x59c17984968017 0x2e264800a805b) (w 0x27e0fc815b1219 0x79a044c08906d1 0xbac02240a58462 0x3a60a085a2808b)) (q (w 0x272077c39b0679 0x11a204ec3070812 0x170a0b1c3470692 0x18ba0c4c2910a52) (w 0x134c246815f02ba 0x6d606e842e82bb 0x6b20eac2a50e0d 0x3cc20941ad8ad6))))))) (q (q (q (q (q (q (w 0x7be18a838083cf 0xd6201ec03d0139 0x228442a409d86c2 0x1a0c260869a848b) (w 0x1974260866484c7 0x8fc3b081a284df 0x68e246887102be 0x17bc05680cd06ad)) (q (w 0x45417c82dd0e12 0x2240e1423f853e 0x52c091408989d2 0x141c23f41238b3a) (w 0xb74049865684e7 0x100c0a082728523 0x9a41e184210112 0x8fc1cf83a50522))) (q (q (w 0x100c0a080d68113 0x35e30a800f017a 0x35a11fc2e70795 0xc25f848d04ce) (w 0x15ac28840898112 0x105c37540d78b26 0x1c22091c14b0246 0xc7c16e804b0b02)) (q (w 0x100c037829f022a 0x130c34d411587a6 0xc08a864b04d3 0x1fda139c34b0112) (w 0xd1c21b42918566 0x100c08a81410726 0x130c3258273077a 0x22600180890d36)))) (q (q (q (w 0x12d208ac54d0521 0x1524299851303ca 0x9ce1ce834c83cb 0x13ec06b81cb072e) (w 0x892148c593097e 0x7ac0ad851b073a 0xa44323820f09d6 0x4520f5c593097e)) (q (w 0x2240f5859308ba 0x15b2112c3bd0006 0xad42c342918b26 0xef40f5845d0b26) (w 0xad214ec0030112 0xc04483bd03d6 0xa9605c86ec853f 0xac60a6815f0ab2))) (q (q (w 0xa44112826f0c8e 0x22422e83bd03d6 0x240d242fb8006 0x124c17b80230a16) (w 0x1fdc29682fb10da 0x8942c984bf053e 0x7ac22e82910c8e 0x140c0448003077a)) (q (w 0x5042414023853a 0x11740118593073a 0xd7c1588498834b 0x9bc01184e9034a) (w 0x89422e82910c8e 0xc25f83bd03d6 0x57c0d840238112 0x199a0d2c48d049a))))) (q (q (q (q (w 0x1c22042c3d3010a 0x178402d80050026 0x161d28941043e 0xd14009c2df0125) (w 0x1430588810ac6 0x64c01883a51282 0x21424d80890d06 0x195c01186a10112)) (q (w 0xc25f83bd034a 0x192a02dc0090112 0x16c042c683098e 0x78a02dc0030112) (w 0x24e3128345088a 0x24a0aec1a302b9 0x195c00280131262 0x131c24d83bd02ba))) (q (q (w 0xb1401186a11282 0xf4c04284270cce 0x16c00184bf091a 0x98c0448683074a) (w 0x25fa002c0030112 0x3b42de40138716 0x662011c553001a 0x172c3da405b901a)) (q (w 0x7740db408988ae 0x97411883c50e0e 0x1a842c781568127 0x15ac11f834c82bb) (w 0x1234444881b0333 0x12fc26180850d36 0xaec0ae869f0006 0x1a840fe864b0d42)))) (q (q (q (w 0x1a24002869082bb 0x17320d1c3fd07e6 0x248449e41a588a2 0x77607086908363) (w 0x1e720f1c7151199 0x50408441eb87ea 0x59c32b42258346 0x71c0e9808c849b)) (q (w 0x162c40d879f0252 0x21fc0b5828d0d36 0x14dc116825504a6 0xffc46c8531043a) (w 0xc38d86890d42 0x3fc06680e10d22 0x4e431f813d0212 0x9343e3824704ea))) (q (q (w 0x30c11a80090c96 0x18fc13a8138811b 0x192c0468063003e 0x1014002869e803f) (w 0x2344428696811b 0x195a0e3c6a10253 0x6ac0f8814d054a 0x130c325821700de)) (q (w 0xc25f869b04c6 0xa1432b41d38d3e 0xb6413a820704ae 0x1d4432b420785aa) (w 0x1c64103864a845b 0x12fc0ef828d027e 0x1a5c34f84410006 0x74e33381d3011a)))))) (q (q (q (q (q (w 0x8b2103c217044d 0x130c34d80a98152 0x19d40e982070c96 0x12fc1d283bd038e) (w 0x1a5c34f86a10006 0xef405441d3811a 0x167c34b84bf074a 0x130c34d808d03a6)) (q (w 0x2a634f80030c96 0xf044ba80b71379 0x128401d842b0ee6 0x2a433387450d4a) (w 0xc1d2864b098e 0x1a5c34f86a10882 0x2b43b9403b811a 0x1a94066860d0153))) (q (q (w 0x11041d283bd07a6 0x74c2cf803b0d42 0x1a5a01dc08d0d2e 0x74e056808d0e8e) (w 0x92400780d3013d 0xf42e3824a813f 0x244c0df85ef093a 0xf600183a5019e)) (q (w 0x19d4046884b0d2d 0x81e1a88748819f 0xf043c480b703ae 0x229431f842b0ee6) (w 0x74c1d280cd01a2 0x1a7c0c9803d0876 0x33c0468697087e 0xc94103403d8cea)))) (q (q (q (w 0x1dcc1e08789016e 0xe94452863f0856 0x10fc21d81d30006 0x1a5c01e85ef019e) (w 0x33e34f8675011a 0x19c0b082c10401 0xbe406786bd01ba 0x12fc124803d0bde)) (q (w 0xf634f803b0006 0x153406f82bb0125 0x82c1ed82628127 0x199a067c15b097e) (w 0xf601d803d0126 0x4b404f82171201 0x12fc06781f901b2 0x6443f682d28127))) (q (q (w 0x13fc0f885950092 0x126049826300de 0x85c2ca82af0a29 0xc01d803d0092) (w 0x74c01e860d0d3e 0xf604683bd07a6 0x66415e877b0b61 0x222417c83d70872)) (q (w 0x152427d848d0582 0x192c04284c30d36 0xc25f803b007a 0x73201dc3a50d3e) (w 0xec046869709f6 0x1a0c2038556807b 0xec01e869b098a 0x1e9a01ec4bf0c96))))) (q (q (q (q (w 0x1a0a024c03b0b36 0x12434d84c50b72 0x19d2024c64b0076 0xf43508049110a) (w 0x1a5a01ec08d0d2e 0x12601d808d0706 0x55a049c4070f7d 0x33e32b809f811a)) (q (w 0x1a842cd80490ce9 0x1a6c01d858d0f4e 0xaac42881028093 0x4a433a40d1827e) (w 0x150413386a101a2 0x101c26e855d0a5a 0x33e06680cf0076 0xf406787a90d05))) (q (q (w 0x1a94325804902e6 0x1a8425d803a807b 0x23434b803d0882 0x8ac15386fc807b) (w 0x199c04f803b0cae 0x1260948675007a 0xec01e85470ccd 0x199c21c815c819f)) (q (w 0x1f52068c6a3007a 0xf433383a50686 0x2e00586568253 0x1e9c0e6857f02b9) (w 0x199c04686970d42 0x236024803b007a 0x4a411580d10cad 0x199c02486a1074a)))) (q (q (w 0x23434d4049807a 0x12434d800b0092 0x1a0a005c03d0cce 0x1a5a005c00b019e) (w 0x12b40c7403d8856 0xec32b83bd0b36 0x2c04f807b097e 0x1ee06c80d28093)) (q (w 0xec00581e1038d 0x18ba005c0490cea 0x12600586890d76 0x1db4136878f036d) (w 0xecc11780ab0de2 0x27e0d188a2811b 0x12340178077092d 0x17c2f502ce)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,123703179010133),(3,140191423864871),(5,712789),(8,123709555138708),(9,436895898267099168),(10,257522661221307970811783872528),(11,69272923873319),(15,448185074013110390281587925047),(17,569519521387309359252769267859),(22,1062973770632175749),(23,69823325210953141187575941),(27,135254225903797),(29,16643711061),(30,15033147477),(34,127007888842925),(35,999908529421893767),(36,99517144924247),(38,17114652807),(41,68010047270111171421732997),(44,1315075283132653589),(45,31434100677034289236590628),(60,7674764375102714142865),(61,100615448461366),(62,936836693155217543),(64,8191286718314249896081),(65,15101190279),(66,109962438058089),(67,17114652838),(68,9445746394417134674080),(69,28110477059837889536466952),(70,7859177766044593979539),(71,391843407506776071),(72,1153061705292939440),(73,16711999689),(76,9076843046387410395302),(77,29140078370836),(78,76775349870719781284741294),(79,1013416029097984121),(80,2361467000100808409132),(81,8523382169133892935827),(82,860288146155643045),(83,15503909071),(84,81920126525522),(85,7748447747163028619411),(89,50583239565331),(93,25995041347460474903633926),(96,8560329705974398378119),(98,972894631594369157),(100,117110136520837),(105,83022926872630),(106,10256777048639016419346),(107,140203236532443),(116,1013430327178862800),(117,14429642884),(119,8560262140434176311432),(120,999917878962151559),(136,12819292332),(137,15503990999),(138,1153061707239055532),(139,51130982113313),(140,97926828689898649003040838),(141,8523301086195570884740),(142,1013420429359186055),(143,10773173287763390537732),(144,17248821312),(145,1153045214363459777),(149,1787975784867209222),(150,11342594185),(153,35737685008401),(156,436884902009708561),(157,7121298999745918779456),(161,118761685786760),(167,1764713253186938012756388855562244),(169,9076870067984168173734),(170,436899746289295377),(177,1144037465621446861),(187,463906499438460975),(188,468430991934283783),(189,123709555024007),(190,609121813219348758730610483232),(196,2576106207235092469817796477681696),(202,19647332235249081842548777),(207,633902377325937933076073472041),(209,15101272185),(210,9445746396066469290144),(214,9445881507354026451127),(215,3837314620635906121735),(216,549710667369995835210221035652),(218,87970863521927),(222,1153061708849987756),(223,47832917008403),(225,13758963876),(226,76775349870719781553152165),(228,12282159236),(229,1153052362061512877),(234,869295345141883030),(235,27203967239142594794635270),(236,81372316614708),(238,1237078),(239,70126220505421030774784055),(241,5192871330723103328600019894009992),(242,77078282337941882249027756),(243,118210453495986),(245,1040453574143320214),(246,609136625549358428175966994566),(247,70126220951342823417462991),(249,140750441848977),(251,19647258416739891621822470),(252,1148518521837527190),(253,35737148137504),(254,140754602934455),(258,13490077833),(259,3320778767723322187780),(260,936844940499099788),(264,869299194305134737),(273,869291495843684413),(274,123704991350905),(276,9445746394417000456352),(286,292763115857379348),(287,15503827145),(289,9445777913566272553133),(290,4990042280206309504225031604060308),(295,33249297426088228964261943),(300,104465886920854),(301,9408911456361728368806),(304,160950945671151469604966121478),(305,126457259958377),(306,3837359656632179826705),(308,126451958226985),(312,123709689569481),(313,123709689569486),(315,1842007985816510510),(323,609136625549358428175966994583),(324,46733271162933),(331,1819524072808636460),(332,120960574963913),(336,12953575596),(337,140200686035104),(341,118760209039496),(342,69825297276990),(345,140200551833772),(346,17114325164),(347,12148088969),(348,1107986125795016852),(352,17114652870),(353,123710025089228),(356,1819489987276906528),(363,1153027620231053457),(369,1108012517094449353),(376,119861063303365),(384,15839584420),(385,53330676514864),(386,127005875339414),(390,118759538032776),(395,38387195238940657437827113),(401,4685936901221664596009),(415,222852783929026279072388710420),(418,224306412503116),(425,70126036438857840019554437),(433,8744770122914773704864),(435,122060220833975),(437,468430991934496847),(440,4685896367176086364180),(441,1044962122311065775),(442,4464575966839121977352),(443,70126220933327874010955926),(444,119860794851527),(446,572010483352567863),(456,1130504121851306078),(460,118757323341969),(477,1747420847360221188),(479,436900845800923153),(485,15503827140),(486,1040451374985887949),(487,990909030104334517),(488,8265114239653071323284),(490,70126220757660545743331415),(494,423386197420032007),(495,4787223140462794512703267577077768),(496,999917878962077846),(498,5172623584951930333818784113606856),(499,1148536666665328775),(502,118211795869897),(514,2040033),(518,571992889958408224),(519,52232909922324),(520,127007888842916),(522,4685896383670841393178),(524,972894631259168916),(525,999917328870719671),(527,999917878962176183),(530,53332421566496),(538,123160135155921),(547,274748717414916102),(548,9445804946159153053865),(549,4649007398023202455628),(550,9076811514592278274198),(551,9445746394417134698689),(553,68010194893611054185111712),(570,2040023),(571,2109610787862593415526467190202438),(574,77380661308244735987212496),(579,69822218338743175975985174),(580,609136323133165828765366542398),(581,1148524020133937302),(583,140754200207541),(592,51682885427219),(593,571987392802971689),(594,4464607518428148318249),(595,468430992672546863),(597,70126220825223339737153670),(599,999887088206897294),(603,14295408774),(605,2089209),(613,120960709206217),(626,17114800344),(635,8486403099393105141824),(636,4649079455616703496238),(640,1153061707440578750),(642,9408884439714182652111),(647,864791188107345973),(649,140204578291884),(652,9187451443337475039380),(656,69825297104947),(658,38387232159454252388393015),(660,53331481927712),(661,9371981927318366920809),(663,4058752127208505663561),(673,8523368657785120546951),(674,16711868609),(685,54432000286740),(687,148569127168390504817866457094),(688,103914653884464),(690,70125815077935554990866600),(691,1040449725517078711),(692,69520835587228885514117270),(698,4990042282926429514364092131991689),(701,572010485164662857),(705,1148544912935469256),(707,1153061708313116862),(708,118211795779765),(712,414377898989232148),(720,2804229396311381688324),(722,216055242866692),(723,74773233827912),(724,218254266122244),(725,414377898519330836),(726,213858904293420),(727,8486470664937690030214),(729,224851335888900),(730,74356280566225577106915463),(731,53332622778385),(736,25994192765705135744663556),(737,3320765255823988736044),(738,3350807),(743,15101255878),(744,972894631594893445),(745,3252517),(747,3350821),(748,9799082121),(749,14942299601101434576972),(751,81917978796085),(753,122609976647877),(754,9408884439714115485872),(755,2576106208746175921327142663954464),(756,1153061707440439407),(757,4685936917166730846270),(758,220458121805900),(761,1108009217821171775),(762,3252549),(763,38219787826193520468763713548881821830),(765,17181909205),(766,8523368657784918950023),(767,3252551),(768,118209782268051),(769,53332622835729),(770,222657145061452),(771,8302007727800557510816),(772,217709342736460),(782,972894631460675720),(787,15101141125),(792,864793395184681108),(793,99516809379987),(804,118757994430599),(831,1035937873579024425),(832,119305065365576),(849,463922444504809545),(851,3837386676579804168214),(852,463922444504735766),(856,34088551882774),(858,9408852906269715611798),(859,140202229817554),(860,12147925126),(862,1237124),(865,123709554868360),(866,9408852905719019782279),(869,119303454769224),(870,972859992011702336),(871,140200014921878),(872,1062973770363863209),(873,8523368657784919367830),(878,123709488177287),(885,1153045214430568608),(886,30240126828564),(887,136904768684215),(888,117110606307475),(889,1107986125593690175),(890,140754602696880),(891,120960709206197),(892,1148522370866495638),(896,8560262140434176327816),(903,972895729294057607),(904,106112939622536),(910,968374537145335958),(913,972894631594893460),(914,972888030498160785),(916,38387232159441056772317225),(917,32989040255012),(921,572010484829143110),(923,70125667499474967975755911),(925,34088551882790),(926,12148088979),(934,571992890495377446),(936,53332018872373),(938,30240126844950),(940,9076653868811292082326),(941,1148518522240204950),(947,32989040254996),(948,106115557138606),(949,17249017982),(950,99517749108884),(952,53332018855968),(953,53332018872340),(954,53332622876704),(956,1044959372659425413),(957,1148555359906676919),(960,990909030103941253),(961,8302007721203017785480),(962,999903581619470359),(963,9224480046622218576019),(965,136904768659639),(969,35737685082132),(970,972895731307806868),(971,91812912341014),(973,4058752127208035762198),(976,972895730301067411),(977,9408965501208202059959),(978,127008023060627),(980,3837386689776091471910),(981,1108016365787996326),(983,972877037261029509),(985,9445746397715736682656),(987,9445746394417134690464),(990,118757994446981),(991,16711999704),(992,1153027620096893088),(996,1148541614803321039),(997,9408852906269715513494),(998,127008023036070),(1000,1153027619761332384),(1001,138004548583588),(1002,463918595878494230),(1004,8191210148874247389329),(1010,140203236270257),(1011,69825498669118),(1018,118759538032788),(1020,17114259637),(1023,53332421550148),(1024,69825498669088),(1025,572010485097603104),(1026,14967038156),(1028,972895730905170070),(1029,123709488275639),(1034,17248010304),(1035,140203236450505),(1037,1148555359436914878),(1040,8265123248502197600404),(1045,9408947493957323702462),(1046,972894630990749843),(1049,8523368657784785150088),(1050,14631444681),(1051,15034196175),(1053,1824027674583752780),(1054,1783495277937418316),(1055,70126220825214540153864254),(1057,118211661054084),(1061,53332622876737),(1062,9445746394416597770400),(1063,110510717608068),(1065,972888032578633861),(1070,4990042280206309504225034221305990),(1071,609136020532996760151555989638),(1072,118757994332295),(1073,14496702599),(1079,453117490250211826354417614911),(1082,1837521980522930254),(1083,9076770979996407218326),(1084,120960574890165),(1086,1126035162276708530),(1087,463901001544704022),(1094,1153061709118496990),(1095,17114521813),(1097,46733606707253),(1101,118760209039508),(1102,968384432145875092),(1104,9076770979996205965462),(1106,92918800089233),(1108,972894631594926228),(1110,114905475432540),(1111,70126220906298579530875015),(1114,14295834771),(1118,9445746397715736690881),(1119,571992890495377430),(1120,1040449725517078678),(1122,53330676531260),(1123,1108005919353659542),(1124,9076622340864584368191),(1125,9076798003793396162710),(1126,8560302678878136598664),(1127,972888031169265799),(1129,752158319288533062),(1130,1148524020133838998),(1134,118760477474949),(1136,8523395679932774531204),(1139,38386715538020300621275180),(1143,1764713253186827332293595865694212),(1145,127008023060646),(1146,116010624778388),(1147,16711999703),(1148,9261373532570748764310),(1154,140754200363221),(1156,114905475432480),(1157,8456159284),(1159,116560313360519),(1164,972895729160028307),(1165,1013427027099844741),(1167,9408852905719624155286),(1168,999917878961578119),(1173,109960827248721),(1179,999917878961954963),(1181,8191327264454791561351),(1183,18135842874295424141901830),(1185,1783478785128718412),(1186,120960574890117),(1187,118757994430487),(1192,1108003718115508390),(1193,463904850171043881),(1195,53332488618001),(1196,463901001746030614),(1200,972894628239032467),(1201,633893310382804295846721061024),(1202,972895729294246024),(1203,572008833883758630),(1205,118208238616712),(1206,118210252169382),(1207,31435871762645741338026025),(1209,1035941177416278183),(1211,1035941177416278159),(1212,572024229798355023),(1216,35738289143825),(1219,292763115588943889),(1220,554003234286264358),(1222,96768365985928),(1223,53332018733109),(1235,69825297080375),(1238,722988418814249066653357768708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e422082a30d41 0x1de31f892b026a 0xa8403f8163025d 0xf4c1c282a300f2) (w 0x10841e740798ed2 0x1fe197847305ba 0x1fc21c82a10fb1 0x1bc43b6876900f2)) (q (w 0x17400783b3045e 0x3fc027807700c6 0xffc3418085027e 0x1a2404f86971136) (w 0x1462031c0490016 0x10042478103059e 0x2c34480630d3e 0x1de268831e80c7))) (q (q (w 0x1af4062853d0f5d 0x1a2403fc10900f3 0x33e09f80630016 0x9540b5850d0979) (w 0xc6c255802f03e6 0x2c34483d3106e 0x1a6c29d85310012 0x199c325821d10fe)) (q (w 0x1a2429e87810456 0x1a2406480cd0016 0x18c07d80490016 0x199a017c0cf0346) (w 0xbc35e407b80f6 0x1924007402f80c6 0x18e1ff882d10a6 0xbc34f859b091d)))) (q (q (q (w 0x2c344813f00c6 0x18e03f8102805f 0x7fc09c808b08f5 0x3c02e863f1256) (w 0x12404681370c96 0x1bb203fc675009e 0xa1a045c72b088e 0x153c23083e90836)) (q (w 0xa4391408d876a 0xc4c1a6800f0762 0x81419e8339072a 0xbac20883ff116a) (w 0xa60058689047e 0x21432584c30d36 0xec443e40c9897e 0x6dc1a682310ade))) (q (q (w 0x12342a8837305c6 0xcda022c23f008a 0x2341a682e70736 0xc3c067c1ed0082) (w 0x12342a780a711e6 0x1a6c0648691097e 0x346042864b0986 0xb9c1cd83f50665)) (q (w 0xd341da856681f7 0xc3c05380d101f6 0x130c34d80c90d22 0x21632584bf010a) (w 0xf7a046c48d0119 0xe6c2748337009e 0x1a44046834d05ce 0x11417186890076))))) (q (q (q (q (w 0x2142aa864b0aa2 0x153c067403b891a 0xec24688f3014e 0xa601486908077) (w 0xc3c014403b8076 0x1e408140298076 0xff40638141044a 0xee34b84050d3e)) (q (w 0x2312022c0c700c5 0x20b41024063851a 0x1daa03cc0c7020a 0x23649584790882) (w 0x24c41b85f707a1 0x123c046894505da 0x4f4098803b08d6 0x1a4435e80f701ba))) (q (q (w 0x23602280c701c2 0x23434f8085003d 0x37c34886670092 0xec06386bd01c2) (w 0x236022813f0cea 0x31c062802111e9 0x102c21685da8043 0x1fa049c47b08f2)) (q (w 0x31c08280790042 0x234022813f0076 0x1e446e81b08043 0x20dc2c4808d020a) (w 0x11ac1d78821082e 0x1a4437b80c70076 0x4f449540218042 0xb2407f8093008b)))) (q (q (q (w 0x21400f86bd00fe 0x31c02481370c96 0xafc1f7869107fe 0x84200869f0076) (w 0x12401786748093 0x841f78691018e 0xbc01b8666805f 0x110443785ea806f)) (q (w 0x1a6c131804985fe 0x1a0c35080370aa2 0x199c1f7869107fe 0x100434f803b005e) (w 0x15cc0ec40218042 0x31c01782350042 0x1adc1f388428043 0x2c34883f5003e))) (q (q (w 0xbe34180210d12 0x3841d180a90209 0xbc03780378d6e 0x2c348868307ea) (w 0x1a42017c0210d12 0x84344800b006e 0xfd4017808500de 0x1a2400586910d06)) (q (w 0x7d44c6402f8042 0xde39e812d02be 0x14a423d836d0895 0xe9c21581371096) (w 0x84344800b0152 0x91c2b080fe8077 0x1cf40af812d006e 0x1a24005869101c2)))))) (q (q (q (q (q (w 0x18c201bc03b0042 0x8bc1db80ab021e 0x1fe09e81b480f3 0x7fc02b80170339) (w 0x1e4007807f0c7e 0xdc042801f0c96 0x199c33a8573005e 0x2c34880e10ff2)) (q (w 0xbc01d80210d12 0x19d42b987f90cce 0x1a2400581dc802f 0x38444e401f8042) (w 0x84344800b0d22 0xcec21588ac805f 0x1bc3c184e70d2e 0x3c18883e10872))) (q (q (w 0x30c07583f5017a 0x84344800b0d22 0x18cc096402f805e 0x2c34880e1020a) (w 0x25aa01bc0210d12 0x1a240058691056e 0x24ac3b8403b8042 0x1a240178131114a)) (q (w 0xec07c803b0042 0x1a4401b83f30d2e 0x57c01086890016 0x4c4022847a806f) (w 0x84344842b005e 0xec0bd86968077 0x30c05e800f01fa 0xa8c00b403b806e)))) (q (q (q (w 0x1a7c1f98697002f 0x3ac01d810707ee 0xdc05e812d0186 0x84344800b0d22) (w 0xe9c1d481d6808b 0x2a41e3857b00af 0x1a5c21580450d42 0xc401d810707e6)) (q (w 0x2f4075812d001e 0x1a0c01b80ad0186 0x1a240058691005e 0x15c1e1402f8042) (w 0x24ac4ab4037878e 0x3fc2ec803b8c7e 0x1a842bd8037015a 0x1a440728031001a))) (q (q (w 0x8434486830016 0x41c22b8920808b 0x394022869707e6 0x84344800b0d22) (w 0x3941fa88ce808b 0x41c1f9803c80af 0x84344800b0d22 0xbf43e6869a807b)) (q (w 0x1fe115871c80f3 0x175c2ff89ad0611 0xb8403c88750c12 0x10a44958265065a) (w 0x1a0c00586910846 0x173c34b40798c7e 0x10403f866700f2 0xf402785d90086))))) (q (q (q (q (w 0x192c11a8057008a 0xc4006802f010a 0x1a24005869101ca 0x1ca434d400d8042) (w 0x153c1878152808b 0x5cc278869b0da6 0x15e4b3857d02d6 0xf8417c830f0089)) (q (w 0xfd400f80570872 0x192c042800b0d22 0xa540108689005e 0xd34274802c808b) (w 0xc541f188cb0a72 0x1ca434d854f11c2 0x2c34883e105f2 0x1a2401780850c96))) (q (q (w 0x13243d540578042 0x2c348854f09e2 0x15f40b581730d36 0x15c21c807992ce) (w 0x84344802f0c96 0x62202bc6a1052a 0x4dc221840d03f6 0xfcc34b87e71096)) (q (w 0x192c005869100ae 0xa540108689005e 0x38435080450d06 0x84344800b0d22) (w 0x1da416687d8808b 0x17640f9822f0482 0x40c07f83f50076 0x2c348842b01c2)))) (q (q (q (w 0x84344800d0d72 0x38404f40578872 0x2c34880570d2e 0x84344800d0d72) (w 0x1a2202bc0450cea 0x1a5c010807f8856 0x66c0dd819c811b 0x49405b85a902e2)) (q (w 0x4340db820900e6 0x17b42e185c90372 0xe9c20a40738c12 0x84413a80730216) (w 0x25c1db80ab021e 0xe14495838b0bb2 0xa6c046857b08e6 0x13c3418079051a))) (q (q (w 0x40c07f869707ea 0x15c4d380e1013e 0x2c34880450cea 0x1a8404280210d12) (w 0xbc325800d0d72 0x39c2a982b8808b 0x3435c80450cce 0x84344800b0d22)) (q (w 0x5e34b8017001b 0xfcc06d83b70d69 0x1b1435c8100808b 0x5c022820507e6) (w 0x1a240058691001a 0x40a02bc01f0042 0x7c22a80f10d72 0x1a44006801707e6))))))) (q (q (q (q (q (q (w 0x1ce01086890016 0x24ec2ec802d00e1 0x15c022802f0202 0xd341b186b50a72) (w 0x152c00f844d00e6 0x1a441f9800d08aa 0x5c01086890016 0xf0c021803c805b)) (q (w 0x1f2c01680ad0d72 0x3400f86b50746 0x1a24005869107e6 0x180a006c0170042) (w 0x248431f892b0872 0x41c35c805d040a 0x246420286970206 0x1a44006869f07ee))) (q (q (w 0x38401086890016 0x84344800b0d22 0x2c23a8690801b 0x5e34f80210d12) (w 0x15401980b10b41 0xbe420787ff0d4e 0x242c225817306ea 0x10e42f3869b07c2)) (q (w 0xe243ba84d90052 0xa0419083f5071a 0xb2c01d847b04f2 0x1a5c31f842b03fe) (w 0x8d40a080e1027a 0x4c4325800b0d22 0x2140108689001a 0x4fc00b802f0cea)))) (q (q (q (w 0x171406a400d801a 0xe9c1d4834511ce 0xe8c06240178a4e 0x861c38478803f) (w 0x11da014c5970359 0xa4c2d6402d88da 0xce0b588f2805f 0x25da01dc3f1089d)) (q (w 0xdbc473403d86fe 0x1d9c15685770506 0xf1c28f83a706a2 0x10ac23980b90ea2) (w 0x15e0b6805a80ab 0x17f202dc4590f65 0x184430405d81ca 0x1a44005868880e3))) (q (q (w 0x1e622a811480e7 0xee2ce839f0075 0x14a042c2130485 0x100c03488cd00ee) (w 0xec17483470012 0x121442682c28013 0x100c1cf859d028a 0x10dc37540098012)) (q (w 0xee2ce81450246 0xfe020803f04b1 0x1ec08e84b70205 0xec1fc8249027e) (w 0x5a40e1403b8012 0x14e2ce84d9010a 0x112404281f90a11 0x85c273811b03aa))))) (q (q (q (q (w 0x14a03bc3470b3a 0x167403b81450fa2 0x1a0c004803b0392 0xc1410982d08013) (w 0x195a01dc2a701be 0xfdc039400d801a 0xd32029c6ef0f16 0xe7c0f1407785e6)) (q (w 0x21601c80ba80f7 0xa5445f874d0476 0xef4039408d843e 0x94c04282508127) (w 0x5ac1bb4085843e 0x25e45f874d019a 0x202204fc21f0329 0x100434440a981c2))) (q (q (w 0x2ae47b80930f7e 0x170a03ec13d00f9 0x51404440b18fce 0x2ee16f88e6816f) (w 0x17ea017c28f005d 0x11c18f40bd8b36 0x30e070889a808f 0x2a618583f50151)) (q (w 0x3161ff82eb0ac9 0x82063c4650379 0x117c1f240c9887e 0x8f419f40cf8696) (w 0x34616382cb03b6 0xa2a065c2350195 0x8d40b440db846a 0x3ae43c865681bb)))) (q (q (q (w 0x312078c235121d 0xfcc06740c5846a 0xe7c26c833a819f 0x10cc1f6834c81ef) (w 0xeea07cc4cb0862 0xffc30e402f805e 0x10d207dc8b5040a 0xec407d80fd84e2)) (q (w 0x42c26c80c48217 0xce41ae8378818b 0xffc17584e10da2 0x22d410283b10a72) (w 0x3aa062c0c501f6 0xec407d80c501fa 0x3ae26688ae818b 0x11a07dc84f0679))) (q (q (w 0xc442d3847b0262 0x3ac19c8417083a 0xef41908061069a 0xa641ad83850842) (w 0x174426c80fb072a 0xbac1ff80c5116a 0xffc06285d1001e 0x12c2da4047916a)) (q (w 0x316296882a8097 0x1e52075c5930a01 0xbe4027832b05ba 0x6fc13040fb8202) (w 0x40605c859081fb 0x154c1db80ed07d1 0x1cec01c86b081db 0x2e413f85908073)))))) (q (q (q (q (q (w 0x43609580368217 0x202087c2971189 0x6ac3254081827a 0x46e3e6867e822b) (w 0x1c208ec3f50285 0x17c3254071827e 0x2c2a2869080bf 0x49602386828247)) (q (w 0x1a22094c4c512dd 0x192a05ec0bd0246 0x69c325412389be 0x4b63d2800e8257) (w 0x5160428039006d 0x23220a9c59308f9 0x139c32541578aa6 0x57e1a383cc82bb))) (q (q (w 0xea011c3b70045 0x164c03c403b827e 0x33e2a580ce80f3 0x53a063c54b018d) (w 0x834325414f82a2 0x58e107864a82a3 0x192a0acc1590c95 0x85c3254167842a)) (q (w 0x5b626d864a82d3 0x192a0b8c4cf0c95 0x864325417389aa 0x626101864a82f7) (w 0x192a035c06b0c95 0x19c325406f80de 0x196032864a80cf 0x192a0bfc17f0c95)))) (q (q (q (w 0x61c32541818302 0x6160c2864a830f 0x192a0adc15b0c95 0x60c325416182c2) (w 0x63e0d0864a8307 0x6320c8c1a90c95 0x64c06e418d8326 0x125424881d101bb)) (q (w 0xfd403783388327 0x13d42538578832b 0x66e023866c8333 0x7a40c6419d8cd6) (w 0x19c300800e831b 0x68e2a989508343 0x1d40a880650129 0x2ac05e867280cb))) (q (q (w 0x58c0c481b680eb 0x73c01380dc82a3 0x1972013c49706d2 0x62633086650d52) (w 0x25820d3c0671235 0xfc00741a981b2 0x14ec244403f861a 0x33412c825f051a)) (q (w 0x6ae2a88185090e 0x9620d6c05f0285 0x15a20d8c18301ea 0x154c1d788771142) (w 0x6e60358106836b 0x6d2019c0330d29 0x60c46a41b581ce 0x217443b40e381c6))))) (q (q (q (q (w 0x12340b087788307 0x50c338416182e2 0xf8401e812e837b 0x3760e280dc825f) (w 0x68c0c8823102a1 0xb9c26c80ee82a3 0x68e1bd897281df 0x6820c1c3af0305)) (q (w 0x2940c841bf830a 0x6da052c25904be 0xacc118825902fe 0xe407e41c58eb6) (w 0x3f6149821f013e 0x6460c281710321 0x1bb20e3c2330915 0x1bd200dc01d0036))) (q (q (w 0x71a00ec59502d2 0x29409540d981b2 0x4ae0b68114814b 0xbfc0cf84390251) (w 0x7260238262838f 0x68e3d081a3126d 0x2620e6c0470d09 0xdd204cc1710302)) (q (w 0x1f24139418183fe 0x33e1f980cf02a6 0x11431386dd001d 0x17940e581e4808b) (w 0xbcc3e9415389f6 0xb6a0b2c4ef02ca 0xff445e41cb8296 0x3d4025891e839f)))) (q (q (q (w 0x14dc03c8165001e 0x11543d180230a6a 0xaa4075834d0a9a 0x10c41a640238052) (w 0x73c1148481072e 0xd32014c3fd0296 0xfac04481a50f6e 0x69422d834c80f3)) (q (w 0x56c27583008113 0x17c033800e81d7 0x7f207ac23300bf 0x564095416588ca) (w 0x6c4119805f001e 0x39c0e281630df2 0x4ae33380730576 0x4ac0acc8930019))) (q (q (w 0x93a095c6750d12 0x4aa0e7c28d0bd2 0x263c34b401d803a 0x74609b84248257) (w 0x3da08ec06f0239 0x1bc201814b00f6 0x6fc052407b82ba 0x1234060818501ce)) (q (w 0xbbc09640c182e2 0x61c1878173032a 0x141413940f791e6 0x1154446853302a6) (w 0x21a06bc0d70b26 0x23e42c24153830a 0x67c14680cd05f2 0x5ce2a5895312b2)))))))) (q (q (q (q (q (q (q (w 0x15e10f80570115 0xb5a0c3c7bd007d 0x131c34141958552 0x1a6a0dfc01d033f) (w 0x7426181bf102e 0x20540b28666837f 0x19d4109809082cb 0x20541448275018e)) (q (w 0x24600586910ae6 0x19d400483210045 0x11542c384fb0cce 0x5cc00640098b26) (w 0x15cc0b240238d36 0x199c1548674818f 0x21c026818c82cb 0x1a440b28008809b))) (q (q (w 0x21e26480d68013 0x32049c1bf0125 0x1a42063c0c70256 0x24e04980c70006) (w 0x24400640c782b2 0x42a048c0c70126 0x11404880cf0842 0x244043800d0122)) (q (w 0x14004404580e6 0x8a002c0450122 0x24400284550b26 0x160488087003a) (w 0x12fc26180d70d35 0x1cc00e8091000a 0x2644780058d12 0x106a00ec3ef0369)))) (q (q (q (w 0x2642894023863a 0x11627d881b018a 0x19fa043c8a90699 0x263c345409182be) (w 0x10ac34540938cee 0x614153896c8133 0xcb417c80ec818b 0x6c2063c04f00be)) (q (w 0x180402f40cf854e 0x3b607380fe81af 0x11ea095c0090d41 0x47c2c8415980fe) (w 0x43400080b90b56 0x20f42ea815908da 0x10f422180130c0a 0x1a0c34487750256))) (q (q (w 0x4e06086728003 0x1692063c0c701d9 0x2142df83c70036 0x2cc10f803901aa) (w 0x4e2a98012810b 0xa9c31e80810639 0xd42548013018a 0x106c17c832d00a2)) (q (w 0x156c1e180370746 0x3cc06380ad01e2 0x199c22184390262 0x4ac09b846f08e2) (w 0x20401140138002 0xa9c06786390746 0x4d43a880e1018a 0x10e433380130cd6))))) (q (q (q (q (w 0x1bca009c001026e 0xf0c06582ad0466 0x3b404a80ad004a 0x8e2a980e700d6) (w 0x24aa012c63702f6 0x5fc00781b700ca 0x33c4b682330462 0xe1401282a703ce)) (q (w 0x4c403f8473071e 0x4ac09b80130cce 0x59c01140258002 0x9433581350c72) (w 0x199c03f8473070a 0x4dc09581310026 0x59c16840138002 0x2143208275051a))) (q (q (w 0x26404981350512 0x8e098800907a6 0x9600081170025 0xf1c1d382830175) (w 0x2e43a88289028a 0x5e16f8016806b 0x1a0c22183d30069 0x40098023004a)) (q (w 0x4009802300aa 0x30427b40018d12 0x35c0c840138aa6 0x4c0b48263030a) (w 0x6000898f0cce 0xa240b4813f0445 0x224c03f8675010a 0x6344800107a6)))) (q (q (q (w 0x4e10e81570a41 0x13cc17e851d0949 0x66434d402392f2 0x9d413d803b0b86) (w 0x156c28f83a705be 0x26c3a883c70b22 0x199c2bd86750172 0x4350807f131e)) (q (w 0xf1a012c6830012 0x2e404d8751002e 0xf4c03f86a10af6 0x1a0c00080250012) (w 0x960888758802f 0x1a7a01ac1490371 0x231c1a6403788ea 0x14605f805e8077))) (q (q (w 0x15607082ab0186 0xdf2032c06f0285 0x231c4b1407f84fe 0xfcc22b80e1016e) (w 0x2d42e040818296 0xbda042c21f015e 0x45424c8067013a 0x58c28b406782b6)) (q (w 0x5fc012850909da 0x3840ae806f02a2 0x372012c5530152 0x136407781c300d2) (w 0x20d410288328127 0x153c1fa80e1118e 0xa3409740958f4a 0x13ac033409d88ae)))))) (q (q (q (q (q (w 0x652033c1b302c6 0x13143d440b38436 0x97c07a80a4816f 0x2962a88171030a) (w 0x5d429383ad0abd 0x58c28681148177 0x14dc0e281fd0ef6 0x37c2a682bb04ba)) (q (w 0x30625b8108817f 0x50400880510619 0x167403d40c587fa 0x364154803e80f7) (w 0x8dc223823a807f 0x33e05e8676818f 0x35634f80ab0d35 0x67206bc0bd0cd9))) (q (q (w 0x12dc00840dd817a 0x3b62cd86748023 0x69404487b30699 0x1992077c3fb0452) (w 0x48c48240f380fe 0x3b434f40f58d3e 0x3b634f80d701ea 0x1dac029807f0ccd)) (q (w 0x3b407a869f0246 0x4a432d40538d12 0x2f420084d70dde 0x1a7c067844100ea) (w 0x1a7c06b80370d22 0x2ec399407580a6 0x2ac28780b70312 0xbfc15f83210d3e)))) (q (q (q (w 0xdc3488441062e 0x218c25b87f48157 0x1004055863f027a 0x1a4422083bf0d3e) (w 0x1d402980d5006e 0x1a7c25d86a10d12 0x2ae06e869e80eb 0x1a4403a83170399)) (q (w 0x2ac06a8053006e 0x138c3c5405380ea 0x1a7c02986830cce 0x1a0434f84e500ea) (w 0x3ba029c68900ea 0x1a5c34f85990282 0x1a44005868900a6 0x5c345400b806e))) (q (q (w 0x2434740378016 0x5c34940538d3a 0x2c002868b0d32 0x19840048668800b) (w 0x1a84004869080eb 0x2de0c283d48157 0x2c05dc0170d11 0x19dc004866e817b)) (q (w 0x1a340048698819f 0x20ec010860481ab 0x1bb2010c5291002 0x8206bc7670382) (w 0x8613f810f026e 0x16639580590ecd 0x376110827b0471 0x25c0b58439107d))))) (q (q (q (q (w 0x19e204bc2950e9a 0x1a2a076c00b002e 0x24342869901f2 0x5bc4c4857681df) (w 0x2434240f589ea 0x2143c940f98cf6 0xe614a8039043e 0x2602042c5530be5)) (q (w 0xd431e808504fe 0x199201ac3f301ce 0x2c02980350072 0x9ac03380da806b) (w 0x1ec16c81cb00f2 0x5b40b4859d0296 0x1a4400480350ce6 0x1a5c34881130016))) (q (q (w 0x14e1fe80e8806b 0x167430380890051 0x54c35040678296 0x40c028810680f3) (w 0x50403dc6bd00a3 0x1cc34b816107fa 0xd634d803507a6 0x29203dc1a700f5)) (q (w 0x21a042c66101be 0x17400784b70146 0x2141f783af03de 0x2160b0848d02e2) (w 0x199a03cc0790ccd 0xd40b88079016e 0x18a03cc0850936 0x18e06f825904fe)))) (q (q (q (w 0x3ac1bd82b50089 0x1a842a482c10b06 0x11600580ab07a6 0x1e424d807f0069) (w 0x452022c047008a 0x1e5a03cc06b02ce 0x59c07f818f019a 0x1f9437a406b80d6)) (q (w 0x11433a86a1102a 0x53414d808a810b 0x87c1ee807903be 0x5c424d80350882) (w 0xd422085b70c7e 0x1c406040798936 0x1e434183ff00de 0x2140228675027e))) (q (q (w 0x1c40d5866680e3 0x21424d80350882 0x1561f7805480e3 0x1a42022c0450ce9) (w 0x116038804500aa 0x3dc000407180e6 0x11424d803500e2 0x2a401d40458016)) (q (w 0x16201dc3f501c2 0x9dc39582cb0376 0xe2c4a183450ba6 0x10fc10f817708e2) (w 0xd5401640598876 0x16400a832902aa 0xe2c27c402d85fe 0xefc1d5801506d6))))))) (q (q (q (q (q (q (w 0x5dc01686a30a5e 0x98c34d86750d06 0x2c10f83bd008a 0x87c4a38252802b) (w 0xb42c981ce805b 0x1a0c2ef82ff0282 0x11413186750d42 0x1a5c1fe80350016)) (q (w 0x11434d4015802a 0xafc13a813a806b 0x8e4057893e80b3 0x4fc0bc821f00b2) (w 0x462038c6a1055e 0x18fc2fc81350a52 0x2bc03585b31256 0x164395814d0032))) (q (q (w 0xabc03880d7015a 0x1a0c0bc82ff027e 0x11401a82630d42 0xd600a800b077a) (w 0x52c02cc3fd00f5 0x5600a80350d2e 0x1cac00c802f1189 0x6610f827f0472)) (q (w 0x9f439581bb0605 0x5434840198032 0x16c1a64015808e 0xff40a081a50452) (w 0x10e405f402f8b26 0x8cc0ad87a900be 0x18c36781c502d6 0x1a5a01ac6a101be)))) (q (q (q (w 0x1a0c01a805b818a 0x98c34d86670cea 0x11c0058015008a 0x13c4469825a806b) (w 0x1f543cd84390a46 0x1c42031c2ff0d52 0x18c25b805f019a 0x1a0c071816501b2)) (q (w 0x98c34d86670d42 0xafc0058015008a 0x563488047006a 0x1a5c1fe81410059) (w 0x177c14a85eb0882 0x1a6c33386750d06 0x1492016c015008a 0x16434b40358882))) (q (q (w 0x199c341813f006a 0x11401682630d36 0xb6023800b002a 0xb400a804900b5) (w 0x2c02281c90d36 0x560398691024a 0x33a016c4c10091 0x541e980750032)) (q (w 0x50407d40198016 0x35407785cf01c2 0x1d9c05683bd0032 0x1d41f780cf04fe) (w 0x66005801507a6 0x5401ac3d30071 0x64024c6750cce 0x1d444980ce8033))))) (q (q (q (q (w 0x2c00480490d16 0x6600a83d30032 0x14ac02388930d15 0x640248075019e) (w 0x5400483d3008a 0x47400a40198016 0x12402a80008093 0x1560058019002a)) (q (w 0x1b0c01e84af00bd 0x173c06180e108ae 0x4fc00a80450d2e 0xfcc34b403d8092) (w 0x15400a803d0093 0xe6c01240198032 0x2c00480450076 0x9600a80190aa6))) (q (q (w 0x10e420f83a30ee5 0x49c1b3403d8eea 0x41f78051003a 0x64073800b008a) (w 0x15d402f401d802a 0x640738553008a 0x4c40be4051802a 0x39c2a98965020a)) (q (w 0x17a02ac0150032 0x9fc02a870f10be 0x39c2a980450ce2 0x9400e80150032) (w 0x1b3413f805480b3 0x64073805900a2 0x124012801d002a 0x7600a8025003a)))) (q (q (q (w 0x9600e80650029 0x9400081ad0b5d 0x6400a80450016 0xafc0de4025803a) (w 0x682024c01d002a 0x124387805f0346 0x64022802500ca 0x142012c01d002a)) (q (w 0x540a5896500de 0x66012801d0032 0xfcc1fa80010d2d 0x2c00a801907de) (w 0x197c03f866c8003 0x196c00d8206802b 0x200c23d83c70886 0x542158775131e))) (q (q (w 0x41c0988321008e 0x1e4a00cc105015a 0x6403a80cf043e 0x2c08280ad07a6) (w 0x4e431a401981c2 0x19d4000807f04fe 0x190200dc01900da 0x1a7403a80cf0302)) (q (w 0x18400787a50036 0x64027806d00d2 0x2c000800907a6 0x1d341918032801f) (w 0x3c33180d50ce2 0x3e005800107a6 0x6609b81fb0041 0x19d400080350cba)))))) (q (q (q (q (q (w 0x3841cc400f801e 0x1d9c09c80ad0c82 0x3c03a80cf04fe 0x2c000800907a6) (w 0xa5413f809e801f 0x198c06a86710037 0x76005800107a6 0xfd400b8015006d)) (q (w 0x2400e800f07de 0x49c025400f8016 0x21dc1b382450832 0x2284463834d0306) (w 0x562a980e7075e 0x4c00a80ad0f25 0xebc450887712e6 0xd9c21c855301ce))) (q (q (w 0x231c0434013808e 0x22840098543096e 0x3c2a980e7075e 0x761de819a8027) (w 0x26c06e80a10161 0x201400a834f015a 0x92433980f50046 0xd9c21c800b0002)) (q (w 0x4c00e866b001e 0x12dc45488048027 0xebc1b380130a86 0x261c31d4013801e) (w 0x1c9409b898f0002 0x24c000401581ce 0xec0058009003b 0x2422010c00f0aa6)))) (q (q (q (w 0x32c0158335026e 0x7ac1028439002a 0x39c01087a5061e 0xf200ac013001e) (w 0x1c9431b81350172 0x2304049402181ce 0x8405687730746 0x2400a866d0076)) (q (w 0x400780e70aa6 0x200ac0130016 0x5c076866d0032 0x2c0098015002f) (w 0x26408040138d2e 0x2642c840158d16 0x228404340198d16 0x39c2a983af0043))) (q (q (w 0x2434c827f002a 0x2c1e980cf118e 0x3c2a980e70026 0x12dc01881f6801f) (w 0x6413f80ad0002 0x3c056813704fe 0xf4c00980cf0d32 0x12007c00b0012)) (q (w 0xf4c1f783f5002e 0x1634b800b001e 0xfcc229827308fd 0x2007c4570b9e) (w 0xe433340138266 0x42c344401587a6 0x202c226800f0842 0x3841f980150aa6))))) (q (q (q (q (w 0xf4c05580050282 0x46a002c6750016 0x2c02180610082 0xc6404b400f8002) (w 0xfd433f80f90cba 0x426384bf07a6 0x11c33f40158016 0x400583af0bfa)) (q (w 0x5408280f101ca 0x2a00ac0e5001e 0x1a7200bc00104d2 0x2c004869501e6) (w 0x8e034812c8033 0x19f407c807f0cb9 0xc3c380803a804b 0x130c25f80190a9e))) (q (q (w 0x62015c0010016 0x2c261802b0046 0xf4c01280150002 0x560058001098e) (w 0x1400a8113002d 0x2340cb874c802b 0xfd407c865d0cf2 0x131c1e9801507de)) (q (w 0x560058001000a 0x3e25f800f0e6d 0x74011830f0e01 0x2c004803b001e) (w 0x19e2007c553097e 0x42638017931e 0x1dc1e540198016 0x6433e845711c2)))) (q (q (q (w 0x29c463834d0122 0x14263800f0cfe 0x39c2a9800b0002 0x5c365400f802a) (w 0xf4c00783ef07ea 0x2c0008005098e 0x19ac04a8672801f 0x1426384c3001e)) (q (w 0x50a002c0010016 0xd4c1f081930662 0xec1a6852d08c2 0x24000809309b2) (w 0x4fc07083f50016 0x2604a80a9000a 0x12dc239807d1255 0x1e54210836506b6))) (q (q (w 0x178c34b834d0792 0x10e422b846308c2 0x1a6c4a9828d025e 0x4fc07080090002) (w 0x254a007c3af000a 0x2f434d8697013a 0x4fc07080090002 0x1a5a007c00f000a)) (q (w 0xfbc1f98009017a 0x3e333800f002b 0x12dc07088c70041 0x153c1f783af00ba) (w 0x2405d8017801e 0x167404040198016 0x64007854f0d2e 0x61a007c005002e))))))))) (q (q (q (q (w 0x4fc0f38233002a 0x3c00282a701ce 0x2c0008009033e 0xdfc3c28754800b) (w 0xb04003804d08ce 0x1433380010b06 0x2bc05a88ee800f 0x7ec02b80fd051e)) (q (w 0x9fc09b88c50f26 0x19d410f8691011e 0x2600080050cce 0x1a82007c01b0001) (w 0x2434b800f005e 0x31a004c6670cea 0x11044d384a1029e 0x4251821f011e))) (q (q (w 0x1a6a007c0050d22 0x440a81c7000e 0x1a8400286910cce 0x4fc15f8047024a) (w 0x1e3338009001e 0x1c34b83fd00cd 0x1e00280730012 0x6ba004c0050d21)) (q (w 0x2d405785b305ca 0xd1430480d10bea 0x9fc09b85290192 0x1a5c000800303a2) (w 0x3e092800b0012 0x20540fe40158cea 0x2421c84410d42 0x5e003800f0d2e)))) (q (q (q (w 0xe4407f87870bb1 0xf540c584b701be 0x1a6c2a884c9091a 0x18fc0a38007005a) (w 0x1a5c09280170b6e 0x6600a800b0012 0x6435088150165 0x1a5c00b85b70c7e)) (q (w 0x1c00a800f024a 0xf2429c8026801f 0xd34178843309d2 0x4200ac3fd0002) (w 0x14c00380150106 0x4c31f83a107fa 0xa341b84011801e 0x1c0818187015a))) (q (q (w 0x34c00f83d88027 0xfc3504015819a 0x52c0d487bd0026 0x5400783fd000e) (w 0x6a43e0843904ea 0x4840a58029061a 0x1c12480110cea 0x1a24004800f07fa)) (q (w 0xe00580090006 0x2c00184c70249 0x1403940018002 0xd0002) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h62 h64 h76 h78 h79 h92 h114 h120 h122 h126 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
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
  have u14 := (R (R (R Z3959 u62 62) u78 78) u126 126)
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1213,(R u76 Z2265 76),Z3649⟩,⟨(R u79 Z335 79),(R u14 Z1514 14),Z2484,Z4111⟩,⟨(R u76 Z613 76),Z1774,(R u120 Z2840 120),(R u76 Z613 76)⟩,⟨Z969,(R u101 Z1998 101),Z3258,Z969⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1242 57),Z2329,Z3823⟩,⟨(R u65 Z437 65),(R u79 Z1582 79),Z2610,(R (R Z4167 u62 62) u126 126)⟩,⟨(R (R u14 Z692 14) u142 142),Z1818,(R u57 Z2925 57),(R (R u14 Z692 14) u142 142)⟩,⟨(R Z1036 u92 92),(R u120 Z2057 120),Z3317,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1337 u92 92) u122 122),Z2388,Z3917⟩,⟨Z495,Z1608,Z2655,Z495⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 Z1875 37),(R u121 Z3026 121),(R u79 (R u76 Z810 76) 79)⟩,⟨(R u21 Z1081 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3427,(R u21 Z1081 21)⟩⟩,⟨⟨(R u76 Z176 76),(R Z1392 u92 92),(R u79 Z2421 79),Z4055⟩,⟨(R u79 (R u76 Z545 76) 79),Z1727,(R u114 Z2689 114),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u114 Z925 114),(R u101 Z1937 101),Z3105,(R u114 Z925 114)⟩,⟨(R u21 Z1142 21),Z2218,Z3506,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u120 Z1218 120),Z2270,Z3665⟩,⟨(R Z377 u136 136),(R (R Z1550 u78 78) u126 126),Z2488,(R (R Z4122 u62 62) u126 126)⟩,⟨(R (R u76 Z617 76) u92 92),(R Z1791 u33 33),(R Z2858 u117 117),(R (R u76 Z617 76) u92 92)⟩,⟨Z980,Z2020,Z3262,Z980⟩⟩,⟨⟨(R u65 Z69 65),(R Z1256 u17 17),Z2340,Z3865⟩,⟨(R u65 Z447 65),Z1586,(R (R Z2618 u59 59) u179 179),(R u65 Z447 65)⟩,⟨(R u79 Z768 79),(R (R Z1839 u44 44) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z768 79)⟩,⟨(R Z1040 u92 92),(R u57 Z2074 57),Z3321,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z128 65),Z1341,(R Z2406 u15 15),Z4027⟩,⟨Z505,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 (R u114 Z2674 114) 120),Z505⟩,⟨(R u76 Z821 76),(R u101 Z1891 101),(R u121 Z3036 121),(R u76 Z821 76)⟩,⟨(R u85 Z1105 85),(R Z2164 u122 122),Z3446,(R u85 Z1105 85)⟩⟩,⟨⟨(R u76 Z182 76),(R u21 Z1467 21),Z2429,Z4064⟩,⟨(R u79 Z550 79),Z1751,(R u120 (R u114 Z2791 114) 120),(R u79 Z550 79)⟩,⟨(R Z930 u81 81),Z1957,(R (R Z3129 u53 53) u62 62),(R Z930 u81 81)⟩,⟨(R u85 Z1166 85),Z2222,Z3524,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨Z35,Z1222,(R u37 Z2290 37),Z3690⟩,⟨Z403,Z1557,(R (R u114 Z2588 114) u122 122),(R (R Z4131 u62 62) u126 126)⟩,⟨(R (R Z669 u69 69) u78 78),Z1800,(R u120 Z2901 120),(R (R Z669 u69 69) u78 78)⟩,⟨(R Z988 u81 81),(R Z2035 u56 56),Z3297,(R Z988 u81 81)⟩⟩,⟨⟨Z88,(R u121 Z1274 121),Z2356,Z3871⟩,⟨(R u14 Z466 14),(R u79 Z1591 79),Z2639,(R u14 Z466 14)⟩,⟨Z777,Z1848,(R u121 Z2938 121),Z777⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2096 121),Z3326,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z148,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z4038⟩,⟨Z532,(R Z1653 u92 92),(R u120 Z2679 120),Z532⟩,⟨Z897,(R u37 Z1906 37),(R u121 Z3040 121),Z897⟩,⟨(R u85 Z1109 85),(R Z2169 u122 122),Z3489,(R u85 Z1109 85)⟩⟩,⟨⟨Z190,(R u85 Z1487 85),Z2444,Z4070⟩,⟨(R u79 Z556 79),(R u114 Z1755 114),Z2806,(R u79 Z556 79)⟩,⟨Z944,(R u37 Z1969 37),(R (R Z3155 u117 117) u126 126),Z944⟩,⟨(R u85 Z1171 85),Z2254,Z3613,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1227 120),(R u101 Z2307 101),Z3769⟩,⟨(R u1 Z408 1),Z1566,(R (R u114 Z2593 114) u122 122),Z4140⟩,⟨(R u14 Z687 14),Z1811,(R u120 Z2910 120),(R u14 Z687 14)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2048,(R u120 Z3307 120),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2382,Z3906⟩,⟨(R u14 Z478 14),Z1597,Z2644,(R u14 Z478 14)⟩,⟨Z797,Z1868,(R u121 Z2942 121),Z797⟩,⟨Z1076,(R u121 Z2109 121),Z3352,Z1076⟩⟩,⟨⟨(R Z162 u12 12),(R Z1388 u92 92),Z2416,Z4049⟩,⟨(R u76 Z541 76),(R Z1657 u92 92),(R u120 (R u114 Z2685 114) 120),(R u76 Z541 76)⟩,⟨Z921,(R u101 Z1932 101),(R (R Z3100 u92 92) u122 122),Z921⟩,⟨(R u21 Z1130 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3498,(R u21 Z1130 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u14 Z1503 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4103⟩,⟨(R u76 Z598 76),Z1765,(R (R Z2830 u53 53) u56 56),(R u76 Z598 76)⟩,⟨Z956,(R u101 Z1985 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z956⟩,⟨Z1188,Z2260,Z3641,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z1215 120),(R u76 Z2267 76),Z3651⟩,⟨(R u79 Z344 79),(R u14 Z1517 14),Z2485,(R (R Z4112 u62 62) u126 126)⟩,⟨(R (R u76 Z614 76) u92 92),Z1782,(R u120 Z2841 120),(R (R u76 Z614 76) u92 92)⟩,⟨Z970,(R u101 Z2000 101),Z3259,Z970⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1245 57),Z2330,Z3824⟩,⟨(R u65 Z440 65),Z1583,Z2613,(R u65 Z440 65)⟩,⟨(R (R u14 Z695 14) u142 142),Z1819,(R u57 Z2926 57),(R (R u14 Z695 14) u142 142)⟩,⟨(R Z1037 u92 92),Z2064,Z3318,(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1338 u92 92) u122 122),Z2390,Z4017⟩,⟨(R u76 Z499 76),(R (R Z1627 u28 28) u160 160),Z2656,(R u76 Z499 76)⟩,⟨(R u79 Z811 79),(R u37 Z1879 37),(R u121 Z3027 121),(R u79 Z811 79)⟩,⟨(R u21 Z1082 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3428,(R u21 Z1082 21)⟩⟩,⟨⟨(R u76 Z178 76),Z1393,(R u79 Z2426 79),Z4056⟩,⟨(R u76 Z546 76),(R (R Z1735 u33 33) u50 50),(R u120 Z2690 120),(R u76 Z546 76)⟩,⟨(R u114 Z927 114),(R u101 Z1939 101),(R u57 Z3117 57),(R u114 Z927 114)⟩,⟨(R u21 Z1144 21),Z2219,Z3517,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1219,(R u37 Z2278 37),Z3666⟩,⟨(R Z379 u136 136),(R (R Z1551 u78 78) u126 126),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4123⟩,⟨Z618,Z1796,(R u120 Z2889 120),Z618⟩,⟨Z982,Z2022,Z3263,Z982⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1265 121),(R u14 Z2342 14),Z3866⟩,⟨Z455,(R u79 Z1587 79),(R (R Z2619 u59 59) u179 179),Z455⟩,⟨(R u79 Z772 79),(R (R Z1842 u44 44) u164 164),(R u121 Z2935 121),(R u79 Z772 79)⟩,⟨(R Z1041 u92 92),(R u57 Z2076 57),Z3322,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z129 65),Z1353,(R Z2408 u15 15),(R (R Z4032 u62 62) u126 126)⟩,⟨(R Z510 u78 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u114 Z2675 114),(R Z510 u78 78)⟩,⟨(R u76 Z822 76),(R u101 Z1895 101),(R u121 Z3037 121),(R u76 Z822 76)⟩,⟨(R u85 Z1106 85),(R Z2166 u122 122),Z3470,(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u85 Z1475 85),Z2435,Z4067⟩,⟨(R u79 Z551 79),(R u114 Z1752 114),(R u120 (R u114 Z2792 114) 120),(R u79 Z551 79)⟩,⟨Z936,(R u37 Z1959 37),(R u121 Z3143 121),Z936⟩,⟨(R u85 Z1167 85),Z2250,Z3525,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1223 120),(R u37 Z2296 37),Z3752⟩,⟨Z404,Z1558,(R (R u114 Z2589 114) u122 122),Z4132⟩,⟨(R u14 Z681 14),Z1801,(R u120 Z2906 120),(R u14 Z681 14)⟩,⟨Z989,Z2042,(R u120 Z3298 120),Z989⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1277 121),Z2366,Z3872⟩,⟨Z469,Z1592,Z2641,Z469⟩,⟨(R u14 Z791 14),Z1865,(R u121 Z2939 121),(R u14 Z791 14)⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),Z3327,(R u85 Z1060 85)⟩⟩,⟨⟨Z151,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2413,Z4041⟩,⟨(R (R Z533 u12 12) u15 15),(R Z1654 u92 92),(R u120 Z2680 120),(R (R Z533 u12 12) u15 15)⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1907 37),(R u121 Z3041 121),(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1110 85),Z2170,Z3491,(R u85 Z1110 85)⟩⟩,⟨⟨Z247,(R u85 Z1488 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4072⟩,⟨(R u79 Z557 79),(R u114 Z1757 114),Z2823,(R u79 Z557 79)⟩,⟨Z945,(R u37 Z1970 37),Z3211,Z945⟩,⟨Z1180,(R u76 Z2256 76),Z3632,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z1228 120),(R u101 Z2310 101),Z3773⟩,⟨(R u1 Z420 1),Z1571,Z2594,(R (R Z4152 u62 62) u126 126)⟩,⟨(R u14 Z689 14),(R Z1813 u97 97),(R u120 Z2911 120),(R u14 Z689 14)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u120 Z2049 120),(R u120 Z3308 120),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3907⟩,⟨Z479,(R u79 Z1598 79),Z2645,Z479⟩,⟨(R (R Z802 u12 12) u15 15),Z1869,(R u121 Z2943 121),(R (R Z802 u12 12) u15 15)⟩,⟨(R u21 Z1077 21),(R Z2112 u97 97),Z3359,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z163 u12 12),(R Z1389 u92 92),(R u79 Z2417 79),Z4050⟩,⟨(R u76 Z542 76),(R Z1658 u92 92),(R u120 (R u114 Z2686 114) 120),(R u76 Z542 76)⟩,⟨(R u114 Z922 114),(R u101 Z1933 101),(R (R Z3101 u92 92) u122 122),(R u114 Z922 114)⟩,⟨(R u21 Z1131 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3500,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u14 Z1506 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4104⟩,⟨(R u76 Z600 76),Z1770,(R u120 Z2837 120),(R u76 Z600 76)⟩,⟨(R Z959 u17 17),(R u101 Z1995 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z959 u17 17)⟩,⟨Z1193,Z2261,Z3642,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1216,(R u76 Z2268 76),Z3661⟩,⟨(R Z349 u69 69),Z1527,Z2486,Z4113⟩,⟨(R (R u76 Z615 76) u92 92),Z1785,Z2849,(R (R u76 Z615 76) u92 92)⟩,⟨Z971,Z2011,Z3260,Z971⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1248 57),(R u14 Z2333 14),Z3825⟩,⟨(R u65 Z441 65),Z1584,(R (R Z2615 u59 59) u179 179),(R u65 Z441 65)⟩,⟨(R (R u14 Z696 14) u142 142),Z1821,(R u57 Z2927 57),(R (R u14 Z696 14) u142 142)⟩,⟨Z1038,(R u57 Z2067 57),Z3319,Z1038⟩⟩,⟨⟨(R u65 Z126 65),(R Z1339 u122 122),Z2394,Z4019⟩,⟨(R u76 Z500 76),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2657,(R u76 Z500 76)⟩,⟨(R u79 Z813 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3028 121),(R u79 Z813 79)⟩,⟨(R u85 Z1103 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3430,(R u85 Z1103 85)⟩⟩,⟨⟨Z179,(R u21 Z1449 21),(R u79 Z2427 79),Z4058⟩,⟨(R u76 Z547 76),(R (R Z1737 u33 33) u50 50),(R u120 Z2691 120),(R u76 Z547 76)⟩,⟨(R u114 Z928 114),(R u101 Z1940 101),(R u57 Z3118 57),(R u114 Z928 114)⟩,⟨(R u85 Z1156 85),Z2220,Z3519,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1220,(R u37 Z2284 37),Z3668⟩,⟨Z400,Z1553,(R u121 (R u114 Z2516 114) 121),Z4124⟩,⟨(R (R Z644 u5 5) u15 15),Z1797,(R u120 Z2890 120),(R (R Z644 u5 5) u15 15)⟩,⟨(R Z983 u81 81),Z2026,(R u120 Z3295 120),(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),(R u14 Z2344 14),Z3868⟩,⟨Z459,Z1588,Z2630,Z459⟩,⟨(R u79 Z773 79),(R (R Z1843 u44 44) u164 164),(R u121 Z2936 121),(R u79 Z773 79)⟩,⟨(R u21 Z1044 21),(R u57 Z2080 57),Z3323,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1355,Z2409,Z4033⟩,⟨Z512,Z1636,(R u114 Z2676 114),Z512⟩,⟨Z883,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3038 121),Z883⟩,⟨(R u85 Z1107 85),(R Z2167 u122 122),Z3471,(R u85 Z1107 85)⟩⟩,⟨⟨(R u76 Z185 76),(R u85 Z1481 85),Z2437,Z4068⟩,⟨Z554,Z1753,(R u120 Z2795 120),Z554⟩,⟨Z941,(R u37 Z1960 37),(R u121 Z3144 121),Z941⟩,⟨(R u85 Z1168 85),Z2251,Z3557,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1225,(R Z2299 u173 173),Z3756⟩,⟨Z405,Z1560,(R (R u114 Z2591 114) u122 122),Z4134⟩,⟨(R u14 Z683 14),Z1808,(R u120 Z2907 120),(R u14 Z683 14)⟩,⟨Z990,(R u120 Z2043 120),(R u120 Z3299 120),Z990⟩⟩,⟨⟨(R u1 Z91 1),Z1288,(R (R Z2379 u78 78) u126 126),Z3902⟩,⟨(R u14 Z476 14),(R u79 Z1595 79),Z2642,(R u14 Z476 14)⟩,⟨(R u14 Z792 14),Z1866,(R u121 Z2940 121),(R u14 Z792 14)⟩,⟨(R u85 Z1066 85),(R u121 Z2102 121),Z3328,(R u85 Z1066 85)⟩⟩,⟨⟨Z153,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2414,Z4043⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1655 u92 92),Z2683,(R (R Z534 u12 12) u15 15)⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1910 37),Z3052,(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1111 85),Z2188,Z3495,(R u85 Z1111 85)⟩⟩,⟨⟨Z285,Z1500,(R (R Z2457 u44 44) u176 176),(R (R Z4077 u62 62) u126 126)⟩,⟨Z558,(R u114 Z1758 114),Z2824,Z558⟩,⟨Z946,(R u37 Z1971 37),Z3227,Z946⟩,⟨Z1182,(R u76 Z2258 76),Z3635,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1235,(R u101 Z2311 101),Z3774⟩,⟨(R Z429 u137 137),(R Z1574 u15 15),Z2604,Z4153⟩,⟨(R u14 Z690 14),(R Z1814 u97 97),(R u57 Z2923 57),(R u14 Z690 14)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 Z2051 120),(R u120 Z3310 120),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2385,Z3911⟩,⟨(R u76 Z488 76),(R u79 Z1599 79),Z2646,(R u76 Z488 76)⟩,⟨(R u79 (R u76 Z808 76) 79),Z1870,(R u121 Z2944 121),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u21 Z1078 21),Z2117,Z3385,(R u21 Z1078 21)⟩⟩,⟨⟨(R u76 Z172 76),(R Z1390 u92 92),(R u79 Z2418 79),Z4053⟩,⟨(R u79 (R u76 Z543 76) 79),Z1712,(R u114 Z2687 114),(R u79 (R u76 Z543 76) 79)⟩,⟨Z923,(R u101 Z1934 101),(R (R Z3102 u92 92) u122 122),Z923⟩,⟨(R u21 Z1133 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3501,(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1511,Z2482,Z4105⟩,⟨(R u76 Z604 76),Z1771,(R u120 Z2838 120),(R u76 Z604 76)⟩,⟨(R Z962 u17 17),(R u101 Z1996 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z962 u17 17)⟩,⟨Z1194,(R u76 Z2262 76),Z3644,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u120 Z1217 120),(R u76 Z2269 76),Z3663⟩,⟨(R Z376 u136 136),Z1537,Z2487,Z4121⟩,⟨(R (R u76 Z616 76) u92 92),(R Z1788 u33 33),Z2850,(R (R u76 Z616 76) u92 92)⟩,⟨Z972,Z2016,Z3261,Z972⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1251 57),(R u14 Z2336 14),Z3854⟩,⟨(R u65 Z446 65),(R u79 Z1585 79),(R (R Z2616 u59 59) u179 179),(R u65 Z446 65)⟩,⟨(R u79 Z760 79),Z1822,(R u57 Z2928 57),(R u79 Z760 79)⟩,⟨(R Z1039 u92 92),(R u57 Z2070 57),Z3320,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1340 u92 92) u122 122),Z2399,Z4022⟩,⟨(R u76 Z501 76),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2667,(R u76 Z501 76)⟩,⟨(R u76 Z820 76),(R u101 Z1889 101),(R u121 Z3029 121),(R u76 Z820 76)⟩,⟨(R u85 Z1104 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3445,(R u85 Z1104 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u21 Z1456 21),(R u79 Z2428 79),(R (R Z4063 u62 62) u126 126)⟩,⟨(R u76 Z548 76),(R u114 Z1750 114),(R u120 Z2692 120),(R u76 Z548 76)⟩,⟨(R u114 Z929 114),(R u101 Z1941 101),(R u57 Z3124 57),(R u114 Z929 114)⟩,⟨(R u85 Z1157 85),Z2221,Z3521,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u120 Z1221 120),(R u37 Z2287 37),Z3670⟩,⟨Z401,Z1554,(R u114 Z2583 114),Z4126⟩,⟨(R u79 Z656 79),Z1799,(R u120 Z2900 120),(R u79 Z656 79)⟩,⟨(R Z985 u81 81),Z2029,Z3296,(R Z985 u81 81)⟩⟩,⟨⟨Z87,(R u121 Z1271 121),(R u14 Z2347 14),Z3870⟩,⟨(R u14 Z465 14),(R u79 Z1589 79),Z2636,(R u14 Z465 14)⟩,⟨(R u79 Z775 79),(R (R Z1844 u44 44) u164 164),(R u121 Z2937 121),(R u79 Z775 79)⟩,⟨(R u21 Z1046 21),(R u121 Z2093 121),Z3325,(R u21 Z1046 21)⟩⟩,⟨⟨Z141,Z1358,Z2411,Z4035⟩,⟨Z528,Z1648,(R u114 Z2677 114),Z528⟩,⟨Z894,Z1905,(R u121 Z3039 121),Z894⟩,⟨(R u85 Z1108 85),(R Z2168 u122 122),Z3488,(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z187 76),(R u85 Z1482 85),Z2439,Z4069⟩,⟨(R u79 Z555 79),(R u114 Z1754 114),(R u114 Z2798 114),(R u79 Z555 79)⟩,⟨Z943,(R u37 Z1961 37),(R u121 Z3150 121),Z943⟩,⟨(R u85 Z1170 85),(R u76 Z2253 76),Z3608,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u120 Z1226 120),(R u101 Z2304 101),Z3765⟩,⟨Z406,Z1562,(R (R u114 Z2592 114) u122 122),(R (R Z4139 u62 62) u126 126)⟩,⟨(R u14 Z684 14),Z1809,(R u120 Z2908 120),(R u14 Z684 14)⟩,⟨Z993,(R u120 Z2045 120),Z3300,Z993⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2380 u78 78) u126 126),Z3903⟩,⟨(R u14 Z477 14),(R u79 Z1596 79),Z2643,(R u14 Z477 14)⟩,⟨(R u14 Z793 14),Z1867,(R u121 Z2941 121),(R u14 Z793 14)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2106 121),Z3351,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z160,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2415 79),(R (R Z4048 u62 62) u126 126)⟩,⟨(R u79 (R u76 Z539 76) 79),Z1656,(R u120 (R u114 Z2684 114) 120),(R u79 (R u76 Z539 76) 79)⟩,⟨Z920,(R u37 Z1912 37),(R Z3099 u122 122),Z920⟩,⟨(R u85 Z1112 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3496,(R u85 Z1112 85)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z1501,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4078⟩,⟨(R u76 Z596 76),(R Z1760 u97 97),(R (R Z2829 u53 53) u56 56),(R u76 Z596 76)⟩,⟨Z954,(R u37 Z1972 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z954⟩,⟨Z1187,(R u76 Z2259 76),Z3639,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1239 57),(R u101 Z2316 101),Z3820⟩,⟨(R u65 Z434 65),Z1580,Z2606,(R (R Z4165 u62 62) u126 126)⟩,⟨(R u14 Z691 14),(R Z1817 u97 97),(R u57 Z2924 57),(R u14 Z691 14)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u120 Z2054 120),(R Z3313 u126 126),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1336 u92 92) u122 122),Z2387,(R (R Z3916 u62 62) u126 126)⟩,⟨(R u76 Z489 76),Z1606,Z2647,(R u76 Z489 76)⟩,⟨(R u79 (R u76 Z809 76) 79),(R u37 Z1873 37),(R (R u121 Z2945 121) u122 122),(R u79 (R u76 Z809 76) 79)⟩,⟨(R u21 Z1079 21),Z2135,Z3424,(R u21 Z1079 21)⟩⟩,⟨⟨(R u76 Z175 76),(R Z1391 u92 92),Z2420,Z4054⟩,⟨(R u79 (R u76 Z544 76) 79),Z1723,(R u114 Z2688 114),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u114 Z924 114),(R u101 Z1936 101),(R (R Z3104 u92 92) u122 122),(R u114 Z924 114)⟩,⟨(R u21 Z1140 21),Z2217,Z3505,(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u14 Z1512 14),Z2483,Z4107⟩,⟨(R (R u76 Z612 76) u92 92),Z1773,(R u120 Z2839 120),(R (R u76 Z612 76) u92 92)⟩,⟨Z967,(R u101 Z1997 101),Z3245,Z967⟩,⟨Z1199,(R u76 Z2264 76),Z3645,Z1199⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
