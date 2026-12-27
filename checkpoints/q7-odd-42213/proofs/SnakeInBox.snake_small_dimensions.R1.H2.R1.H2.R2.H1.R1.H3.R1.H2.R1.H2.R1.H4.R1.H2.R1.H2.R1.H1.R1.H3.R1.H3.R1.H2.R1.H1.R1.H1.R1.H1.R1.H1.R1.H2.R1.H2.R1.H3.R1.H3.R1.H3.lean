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
private def s2505895 : Store4 := (node (node (node (node (node (lf 57349) (lf 17114587351) (lf 57349) (lf 57349)) (node (lf 1581217) (lf 3195139) (lf 1581217) (lf 1581217)) (node (lf 104465886920854) (lf 139650862661696) (lf 104465886920854) (lf 104465886920854)) (lf 5436448837)) (node (node (lf 4765048839) (lf 56631493189671) (lf 4765048839) (lf 4765048839)) (node (lf 10847144907794660253702) (lf 3326245) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 69823216672815) (lf 123709085573321)) (node (node (lf 927837190414786694) (lf 1941709) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12483674284) (lf 3342667) (lf 12483674284) (lf 12483674284)) (lf 1153027620231053472) (lf 47834259308566)) (node (node (lf 14429905047) (lf 8523833403) (lf 14429905047) (lf 14429905047)) (node (lf 35737416605737) (lf 1179664) (lf 35737416605737) (lf 35737416605737)) (lf 127008023060679) (lf 794717))) (node (node (node (lf 1106053) (lf 53332689952801) (lf 1106053) (lf 1106053)) (node (lf 3020234789) (lf 3260675) (lf 3020234789) (lf 3020234789)) (node (lf 4228358203) (lf 1638472) (lf 4228358203) (lf 4228358203)) (lf 14832771277)) (node (node (lf 13355835527) (lf 127558852591782) (lf 13355835527) (lf 13355835527)) (node (lf 127005875314855) (lf 3244331) (lf 127005875314855) (lf 127005875314855)) (lf 12819325111) (lf 15101206729)) (node (node (lf 10000416900) (lf 17114718439) (lf 10000416900) (lf 10000416900)) (node (lf 11879686309) (lf 3309923) (lf 11879686309) (lf 11879686309)) (lf 1459208065542299652) (lf 122060220711062)) (node (node (lf 118757994446984) (lf 69827176546398) (lf 118757994446984) (lf 118757994446984)) (node (lf 12953460905) (lf 126455112319016) (lf 12953460905) (lf 12953460905)) (lf 1646665) (lf 69825498701911))) (node (node (node (lf 4630585349) (lf 8302034753247350751392) (lf 4630585349) (lf 4630585349)) (node (lf 94569275629700) (lf 3350935) (lf 94569275629700) (lf 94569275629700)) (node (lf 4362575917) (lf 126458870415456) (lf 4362575917) (lf 4362575917)) (lf 7449862223)) (node (node (lf 40133315338247) (lf 7047028777) (lf 40133315338247) (lf 40133315338247)) (node (lf 26940786663461) (lf 3293509) (lf 26940786663461) (lf 26940786663461)) (lf 17114325167) (lf 679955)) (node (node (lf 1252030384766599174) (lf 1153052362061512880) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 3288719399) (lf 3252619) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 123159866687688)) (node (node (lf 999887088542466190) (lf 140754603065566) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 3691405331) (lf 123157516910646) (lf 3691405331) (lf 3691405331)) (lf 8560262142083443769540) (lf 140202833862875))) (node (node (node (lf 1543577607) (lf 9445746396616225063072) (lf 1543577607) (lf 1543577607)) (node (lf 30239321546759) (lf 3277083) (lf 30239321546759) (lf 30239321546759)) (node (lf 69823350956091) (lf 2080894) (lf 69823350956091) (lf 69823350956091)) (lf 1712209)) (node (node (lf 11342520453) (lf 1908937) (lf 11342520453) (lf 11342520453)) (node (lf 1044931881915957384) (lf 3195211) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 35738289143840) (lf 1761367)) (node (node (lf 1761431) (lf 811091) (lf 1761431) (lf 1761431)) (node (lf 11879702695) (lf 3277179) (lf 11879702695) (lf 11879702695)) (lf 56630687948871) (lf 1810525)) (node (node (lf 4362346513) (lf 17249067201) (lf 4362346513) (lf 4362346513)) (node (lf 491556) (lf 117660629778496) (lf 491556) (lf 491556)) (lf 647245) (lf 15101321423)))) (node (node (node (node (lf 155653) (lf 1843297) (lf 155653) (lf 155653)) (node (lf 1843361) (lf 3219847) (lf 1843361) (lf 1843361)) (node (lf 12752183462) (lf 117661166649416) (lf 12752183462) (lf 12752183462)) (lf 6241787981)) (node (node (lf 11208302727) (lf 468430992672604198) (lf 11208302727) (lf 11208302727)) (node (lf 10847144912193109417990) (lf 3227943) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 12953575607) (lf 15101206735)) (node (node (lf 369322658980085779) (lf 1941677) (lf 369322658980085779) (lf 369322658980085779)) (node (lf 4094042157) (lf 3211601) (lf 4094042157) (lf 4094042157)) (lf 1613893) (lf 999917878962077846)) (node (node (lf 118209782145159) (lf 1702429936633724986) (lf 118209782145159) (lf 118209782145159)) (node (lf 11879686313) (lf 139647641436176) (lf 11879686313) (lf 11879686313)) (lf 118210990497927) (lf 14832845004))) (node (node (node (lf 1204359) (lf 53332622934096) (lf 1204359) (lf 1204359)) (node (lf 2751766533) (lf 3293443) (lf 2751766533) (lf 2751766533)) (node (lf 8254890043) (lf 123159664394326) (lf 8254890043) (lf 8254890043)) (lf 8707854109071898083468)) (node (node (lf 13355901063) (lf 1908841) (lf 13355901063) (lf 13355901063)) (node (lf 127004935774343) (lf 3309867) (lf 127004935774343) (lf 127004935774343)) (lf 17114325179) (lf 15101206673)) (node (node (lf 1237015) (lf 1144045712428351662) (lf 1237015) (lf 1237015)) (node (lf 15906250925) (lf 3342691) (lf 15906250925) (lf 15906250925)) (lf 13758963909) (lf 15101272279)) (node (node (lf 1270064576834265106) (lf 69827176546366) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 450611) (lf 1376296) (lf 450611) (lf 450611)) (lf 40136939708425) (lf 69825498701903))) (node (node (node (lf 4630814725) (lf 9445746397716005191840) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 3211543) (lf 1368103) (lf 1368103)) (node (lf 532541) (lf 1835104) (lf 532541) (lf 532541)) (lf 14966972615)) (node (node (lf 40134926016521) (lf 1908967) (lf 40134926016521) (lf 40134926016521)) (node (lf 468396903785332744) (lf 3211591) (lf 468396903785332744) (lf 468396903785332744)) (lf 1581121) (lf 753746)) (node (node (lf 1252047976952643590) (lf 1153051262549885104) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4228243495) (lf 3162491) (lf 4228243495) (lf 4228243495)) (lf 47834058006599) (lf 6376104027)) (node (node (lf 999903581619568790) (lf 140754603065534) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4026941476) (lf 1490998) (lf 4026941476) (lf 4026941476)) (lf 8560262138234951729288) (lf 15101321435))) (node (node (node (lf 2617319431) (lf 23757373539) (lf 2617319431) (lf 2617319431)) (node (lf 56628540153895) (lf 3178789) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956087) (lf 53331750412361)) (node (node (lf 13490004101) (lf 1908905) (lf 13490004101) (lf 13490004101)) (node (lf 1044931881915941000) (lf 3244363) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 869299194305052832) (lf 52232641372183)) (node (node (lf 12282159239) (lf 679987) (lf 12282159239) (lf 12282159239)) (node (lf 11745419407) (lf 3309947) (lf 11745419407) (lf 11745419407)) (lf 12027664488512367419398) (lf 6510321755)) (node (node (lf 6509830161) (lf 17248821441) (lf 6509830161) (lf 6509830161)) (node (lf 34088551858214) (lf 123158187999296) (lf 34088551858214) (lf 34088551858214)) (lf 181425459019852) (lf 17114603743)))) (node (node (node (node (lf 155655) (lf 53332690051153) (lf 155655) (lf 155655)) (node (lf 15101075617) (lf 3227907) (lf 15101075617) (lf 15101075617)) (node (lf 12752183446) (lf 123158724870216) (lf 12752183446) (lf 12752183446)) (lf 6241755205)) (node (node (lf 13355786375) (lf 495453140528185382) (lf 13355786375) (lf 13355786375)) (node (lf 100617059377319) (lf 3309863) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117047) (lf 14027432137)) (node (node (lf 10134659219) (lf 15906480301) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 3318163) (lf 4094009381) (lf 4094009381)) (lf 5167980613) (lf 122060287959190)) (node (node (lf 87970997764232) (lf 2089087) (lf 87970997764232) (lf 87970997764232)) (node (lf 12953460909) (lf 105564391079976) (lf 12953460909) (lf 12953460909)) (lf 963883583378350214) (lf 1826911))) (node (node (node (lf 9798992004) (lf 53332622934048) (lf 9798992004) (lf 9798992004)) (node (lf 1315075283132653572) (lf 3318163) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1548349) (lf 1753174) (lf 1548349) (lf 1548349)) (lf 7449747535)) (node (node (lf 13356032135) (lf 7047274569) (lf 13356032135) (lf 13356032135)) (node (lf 1035923583082487942) (lf 3350935) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12819292335) (lf 712787)) (node (node (lf 47832446984211) (lf 1153052362330144976) (lf 47832446984211) (lf 47832446984211)) (node (lf 11611185293) (lf 3285391) (lf 11611185293) (lf 11611185293)) (lf 13490495621) (lf 14564384969)) (node (node (lf 6241624091) (lf 69827176415294) (lf 6241624091) (lf 6241624091)) (node (lf 483379) (lf 105565330604086) (lf 483379) (lf 483379)) (lf 468418346611163204) (lf 69825364451415))) (node (node (node (lf 11074117765) (lf 9445746397716005126304) (lf 11074117765) (lf 11074117765)) (node (lf 30239724216359) (lf 3293463) (lf 30239724216359) (lf 30239724216359)) (node (lf 499757) (lf 139653010145376) (lf 499757) (lf 499757)) (lf 16040714439)) (node (node (lf 11342520455) (lf 15638257833) (lf 11342520455) (lf 11342520455)) (node (lf 468400752277372936) (lf 3293511) (lf 468400752277372936) (lf 468400752277372936)) (lf 35738356260913) (lf 671812)) (node (node (lf 14429642899) (lf 1007699) (lf 14429642899) (lf 14429642899)) (node (lf 7449468967) (lf 3187075) (lf 7449468967) (lf 7449468967)) (lf 56630687899719) (lf 8255152219)) (node (node (lf 999903581619536014) (lf 140754602934462) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 491570) (lf 139650191573046) (lf 491570) (lf 491570)) (lf 8560262142083443769480) (lf 123710025162959))) (node (node (node (lf 2617434119) (lf 129757942939812) (lf 2617434119) (lf 2617434119)) (node (lf 56627600613383) (lf 3227941) (lf 56627600613383) (lf 56627600613383)) (lf 69823350956079) (lf 53331750395977)) (node (node (lf 13490266249) (lf 15638012073) (lf 13490266249) (lf 13490266249)) (node (lf 163831125229612) (lf 3260747) (lf 163831125229612) (lf 163831125229612)) (lf 1153027620231151776) (lf 51682885648454)) (node (node (lf 14429905047) (lf 67076786634802) (lf 14429905047) (lf 14429905047)) (node (lf 1450033) (lf 109960827043856) (lf 1450033) (lf 1450033)) (lf 12027736546106405347334) (lf 761947)) (node (node (lf 6510092321) (lf 3162371) (lf 6510092321) (lf 6510092321)) (node (lf 34088551858198) (lf 126456722931776) (lf 34088551858198) (lf 34088551858198)) (lf 1695949) (lf 14967070935)))) (node (node (node (node (lf 141838207991812) (lf 53332690051105) (lf 141838207991812) (lf 141838207991812)) (node (lf 15101075617) (lf 3252619) (lf 15101075617) (lf 15101075617)) (node (lf 12282282134) (lf 126457259802696) (lf 12282282134) (lf 12282282134)) (lf 14027432133)) (node (node (lf 11208351879) (lf 130857454854310) (lf 11208351879) (lf 11208351879)) (node (lf 100616656707719) (lf 3326247) (lf 100616656707719) (lf 100616656707719)) (lf 17114341567) (lf 15101206733)) (node (node (lf 10403094675) (lf 1648378493358686254) (lf 10403094675) (lf 10403094675)) (node (lf 3020201997) (lf 3228003) (lf 3020201997) (lf 3020201997)) (lf 4899512325) (lf 118761685827734)) (node (node (lf 118757994446996) (lf 69827243532351) (lf 118757994446996) (lf 118757994446996)) (node (lf 106114751733905) (lf 109962437656616) (lf 106114751733905) (lf 106114751733905)) (lf 1035941177416278150) (lf 69825498701915))) (node (node (node (lf 1089541) (lf 53332488618016) (lf 1089541) (lf 1089541)) (node (lf 11611218085) (lf 3326211) (lf 11611218085) (lf 11611218085)) (node (lf 499771) (lf 139652339056726) (lf 499771) (lf 499771)) (lf 7449731143)) (node (node (lf 1122313) (lf 7047274537) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 3178821) (lf 1384489) (lf 1384489)) (lf 17114325175) (lf 745555)) (node (node (lf 47832446984199) (lf 1071986469257216176) (lf 47832446984199) (lf 47832446984199)) (node (lf 15906218149) (lf 3342703) (lf 15906218149) (lf 15906218149)) (lf 112163609419908) (lf 15101272265)) (node (node (lf 32987496529932) (lf 69826371108926) (lf 32987496529932) (lf 32987496529932)) (node (lf 417811) (lf 117659958689846) (lf 417811) (lf 417811)) (lf 468418346611163144) (lf 69825364418639))) (node (node (node (lf 1105927) (lf 9445746397715736690848) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 3326231) (lf 56628003282983) (lf 56628003282983)) (node (lf 1564735) (lf 1884262) (lf 1564735) (lf 1564735)) (lf 13893165199)) (node (node (lf 13490004103) (lf 128108608430249) (lf 13490004103) (lf 13490004103)) (node (lf 468400752277356552) (lf 3162443) (lf 468400752277356552) (lf 468400752277356552)) (lf 35738289143856) (lf 753732)) (node (node (lf 1499287) (lf 1007667) (lf 1499287) (lf 1499287)) (node (lf 7449600047) (lf 3219847) (lf 7449600047) (lf 7449600047)) (lf 47833655336967) (lf 6376087635)) (node (node (lf 1318945) (lf 17249067233) (lf 1318945) (lf 1318945)) (node (lf 409636) (lf 109964048269376) (lf 409636) (lf 409636)) (lf 8560262142083443753096) (lf 15101321431))) (node (node (node (lf 4764917767) (lf 1892455) (lf 4764917767) (lf 4764917767)) (node (lf 56628540137479) (lf 3309861) (lf 56628540137479) (lf 56628540137479)) (lf 69823216705591) (lf 12396644407632502292496)) (node (node (lf 13892722831) (lf 15638012073) (lf 13892722831) (lf 13892722831)) (node (lf 1433773) (lf 3293515) (lf 1433773) (lf 1433773)) (lf 9445602264933595480224) (lf 51682885648406)) (node (node (lf 118209782145171) (lf 8523833435) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737416622121) (lf 126453501706256) (lf 35737416622121) (lf 35737416622121)) (lf 118211393167559) (lf 6510321741)) (node (node (lf 1319057) (lf 3187075) (lf 1319057) (lf 1319057)) (node (lf 30239925518358) (lf 1572928) (lf 30239925518358) (lf 30239925518358)) (lf 14631420108) (lf 14967038159)))))
set_option maxRecDepth 65536 in
private def p2505895 : Prog := (q (q (q (q (q (q (q (q (w 0x9b20dfc1ad037d 0x25407d431b84aa 0xaa404680bd0242 0xa1413f82870536) (w 0x3f214dc00704fa 0x6b40d9431d81d6 0xc4c04282fe863f 0xc8e04180688643)) (q (w 0x6f2192c08100d1 0x4c40604327835a 0xc140e6830a8653 0x72c0e783028617) (w 0xc9417d43038616 0x412185c0690106 0x8f417b432b825e 0x5840e3423d85ca))) (q (q (w 0xcb60fb81c485cb 0xcbe17b81cf05f5 0x862198c29300a1 0x3ac07b42198352) (w 0xa3614682948667 0x5ec15582c5057d 0x45c0824295817a 0x5cc0c38174866b)) (q (w 0x61e148829682eb 0x70a14bc1ad0369 0x97c136433783ee 0xaae15580bc8673) (w 0x50219dc0a9020d 0x96c07a433d81d2 0xd0607580fa867f 0x1c15482d10509)))) (q (q (q (w 0xa0414183308687 0xa441474283800e 0x9fc1578148851f 0xa460bd82b704ff) (w 0x6ca198c11b0681 0x32c126434583c2 0xa1400340cb84a2 0x96c0d9424d850e)) (q (w 0xd0c05e425181ee 0xa1e07580f4850b 0x5ea05ec2a90179 0x95c13642a98576) (w 0x1c13f827c84af 0x9fe0f0831e84fb 0x1c215dc1e10419 0x36c0204071808e))) (q (q (w 0xd1e02f81c68687 0x2b210bc1f7042d 0x40c08280d900b6 0x8c4117830680b7) (w 0x3661478006815b 0x1d2081c2330451 0x36e096810101b6 0x8ce060812b04e9)) (q (w 0x1a013c0270685 0xa04003428b8516 0x1e14480068503 0x5ea144c2b702f5) (w 0xaf40bd428f8572 0xae615f817a856f 0x86a0bdc2c102f5 0xb2c10d42bd858e))))) (q (q (q (q (w 0x86e164821a857f 0x98a160c2d904c5 0xb4c13142c785b6 0xa2616a828884c7) (w 0xa02131c2d504c5 0xb5c147428185ae 0xa76168829c851f 0xaf2151c2d10545)) (q (w 0xb3400342bd85a2 0xade16682b6800f 0xad2158c2c50561 0xb1414542b5858a) (w 0xae616282b88517 0xa9a150c2ad0541 0x2a411442a7855a 0x9ce12482728453))) (q (q (w 0x27604b809d0509 0x3f2142c1170275 0x79c10642ad81e2 0x26407f41db83b6) (w 0x70e0ff81c28133 0x7fe00e801f0445 0x83617f82790631 0x37e06f80e10555)) (q (w 0x3fa070c13104e9 0x940b3409f813e 0x4c60e281c703ea 0x7d60e580590659) (w 0x59a162c05d038d 0x71e0e381c50326 0xb26173822d05d1 0x6ca020c04100e9)))) (q (q (q (w 0x9720e9c1d303ae 0x6ac10a41d781d6 0x9c612482708597 0x3ac166c11301e9) (w 0xb4e040806685a3 0x5d216ac29d0119 0x7e4108416382c6 0x7f60fe81c483f3)) (q (w 0xb1216bc1a902ed 0xf403442c5804a 0x33404842d9839e 0x47c0908294819b) (w 0x116022807085b7 0x9e01380570201 0x3ac07780130505 0x8a2038c0f501f2))) (q (q (w 0x26404642e7846a 0x2f4145829d009e 0x840e040998556 0x40a010c04f01fe) (w 0x6540b2429d82c2 0x862114c229044e 0xf40e84219839e 0x972033c06700ca)) (q (w 0x15417242e984be 0xb960e682e480ab 0xb2202ac1cd00a9 0xafc12e42c9815a) (w 0xb2e13b82ca860f 0x122196c2590365 0x3fa004c00b0012 0x14a005c04d01e2)))))) (q (q (q (q (q (w 0x14e07e80fb003a 0x3c60548235044d 0x32606780c9049d 0x33e046828b053d) (w 0x712113c0d902f5 0x54c0de41c580be 0x514113434383de 0xaa615e82a88693)) (q (w 0x3ea15ec05d020d 0x3e204dc0eb0136 0x84a07dc2910026 0x17403441e383c6) (w 0xd3602e81008697 0x59a016c02d02cd 0xac0b240298052 0x5960ef820e8057))) (q (q (w 0x46608e81190555 0x5ba08ec18f02f5 0xb5405e40338066 0xd0405880f283bf) (w 0x96c1a240b1826e 0x75412e40f3859a 0x2dc06880a28557 0xb1c12e40a38166)) (q (w 0x9bc0ea811c858f 0x476145811904da 0x89a028c28d00a1 0x4720eac14702a6) (w 0x25c14a411d81b2 0x42c12e409782b2 0xa3609281048217 0xc22028c05101bd)))) (q (q (q (w 0x7c1414295839e 0x6fc0d681bd05ab 0x22408880f8869f 0x2dc09a82568223) (w 0x4400980f701f2 0x6d40888185023a 0x22406180f8823b 0x4d612f817a8187)) (q (w 0x63e137826d031e 0xa6c0ea811f0671 0x134199808904fa 0x6fc0de801f01d6) (w 0x6b40d981b5030a 0x6a411c8170823f 0x22c08f4171839e 0x22414d411f8666))) (q (q (w 0xb3417f425781d6 0x9be045834f01de 0x3dc077811d05fd 0x6fc0de801f04de) (w 0x1a208ec1ad0366 0x2d4017816b052a 0x4ec08080dd0126 0x4cc17983210246)) (q (w 0x12c07780f5021a 0x6b40da81bd037e 0x77404b40b5823a 0x30c05e82a30146) (w 0x2cc05b80ed01a2 0x7c045801101ee 0x6d40c281bf037a 0xc4a04bc1ad0366))))) (q (q (q (q (w 0x47c04b834f016a 0x984084826c812f 0x25e13f80968147 0x2ce00f808b0505) (w 0xb540088051016d 0x7c05980f701da 0xbcc14682fe8023 0x6d402580110632)) (q (w 0x460df81ad037a 0x1460a981550551 0x54c02882b9058d 0x98c10d825c8167) (w 0xa4415782b102b2 0x77408780b30292 0x4400180ef01ea 0x6f40d981b5030a))) (q (q (w 0xaaa001c097035a 0x6d40c281d50436 0x5540d680eb0366 0x6d40c2827c8023) (w 0x22c19940978366 0x6b40088096816b 0x13c02680b50516 0x6b400181bf037a)) (q (w 0x2cc08580f48007 0x6b402881d501de 0xc240cc803280a3 0xb2c10c821505c2) (w 0x6ec189808304ee 0x37a019c1d903ca 0x55c02840b381da 0x54418981710612)))) (q (q (q (w 0x6140e980330382 0x6b40da81430366 0xce18c81ad068a 0x1460a2815703a9) (w 0xa05bc12f04e9 0x2cc09b40338066 0xae408c8113059a 0x6cc0da8111030a)) (q (w 0xc0f781ed035a 0x2dc17940338066 0x2ce10681e50632 0x6ac0d1802700e9) (w 0x9ec10a812300ae 0xbfc17983130642 0x2cc0f481b303b2 0xc01981e5035a))) (q (q (w 0x5600a80cc804f 0xce044811501f1 0x86a021c04d0085 0x25412e8191044a) (w 0x264160801102f6 0xa2c04b80d904ae 0x43c0368043000e 0x3d40e98021016a)) (q (w 0x6cc0da818501d6 0x1e1998089035a 0xa008c267060d 0xab2001c027000e) (w 0x3ac0104007809a 0xf411f82d68043 0x23c121821c804f 0x15c19540898476))))))) (q (q (q (q (q (q (w 0x53c01c80ba812b 0x26611e8172812f 0x702059c2210141 0x73c01340b582ae) (w 0x13e02780b4804f 0xbca05ac27f0625 0x2cc12e4095812a 0x45402180ce8167)) (q (w 0x3d40da801300da 0x25401080eb0666 0x10e18f8003035a 0x1b609681290181) (w 0xc22021c0430631 0x34c05040b785b2 0x1ca003c00b000e 0x484059400b808e))) (q (q (w 0x28607e80ff04ce 0xd22059c1470369 0x20c05b40bb828e 0xafc17440c18626) (w 0x55419d83168187 0x1e40cf816e819b 0x31c0e0806f0032 0x23405d805100d6)) (q (w 0xb3407c80ef01da 0x7a400181ad0226 0xadc14c828f0586 0x7b40c2817b0542) (w 0x660a3804303de 0x102028c27b05fd 0xbc032800900da 0x6640d181ab02de)))) (q (q (q (w 0x36c0448051042a 0x15c066808300ae 0x55417383168083 0x794020405182a2) (w 0xa5c0ec81430032 0x1ae08980fa8083 0x7a402b80410181 0x122020c31f0086)) (q (w 0x20409180390016 0x74417d830b05a6 0x7940dc81690032 0x2e02181e900ae) (w 0x11c006800f0291 0x1ac17d812300e6 0x19c0048289055e 0xbea007c1b900ae))) (q (q (w 0x2c007808100d6 0x7bc0f681e5030a 0x10418f804303d2 0xc17582f3052e) (w 0x7c08980708017 0x262007c1ad037a 0x21c17b832f007a 0x5440078051016e)) (q (w 0x6b40df804b037a 0xa5c0a1800b0006 0xbac17980b50406 0xa9c008400b8006) (w 0x6ec0aa80a101fa 0x5b2007c0eb035a 0x36405d817b0306 0x3c0e080b3009a))))) (q (q (q (q (w 0x2c0d680210006 0x3e02181ef03da 0xad412e822102b9 0x3fc07e82a504ce) (w 0x460f781bb0142 0x3dc0c28013044d 0x440e0804d036a 0xc0f681ef001e)) (q (w 0x10c0d6802101d6 0x36406140038016 0x63a007c1470176 0x36412680bd0242) (w 0x3dc0518013018a 0x1340da818500e2 0x3ac0018327037e 0x2c02181ad0042))) (q (q (w 0x9aa001c1ad0366 0x384119400b81aa 0x9040a5821c8023 0x7e08682848033) (w 0xca2010c1f302fd 0x1b408240418256 0x11e08d809a8087 0x1a00cc2390031)) (q (w 0x6540154005800a 0x1e07882e70676 0x4e2015c1a103f1 0xfc03a4049866a) (w 0x12e0548228807f 0x4fa026c1f104e1 0x91a028c1270102 0xbda033c26901ae)))) (q (q (q (w 0xb92035c2fd045a 0x9e4139406d80ba 0xcfc0d9406f824a 0x69412580c880e3) (w 0x232039c0bf02fa 0x6c40d94075822a 0x2360c4821280f3 0x2660e58059066d)) (q (w 0x27a04dc0610391 0x164192409f83fe 0x19e033826c8143 0x28e0f5819b0415) (w 0x82059c05f020d 0x540c540218056 0xae0d28176802b 0x2de184822d062d))) (q (q (w 0x9c05ec143052d 0x90400a8018804f 0x20c0108210802b 0x6cc0ec8015039e) (w 0x9c0d481ad017a 0x8613b804c802b 0x32c0d181a702fd 0x9dc11582490042)) (q (w 0x94c0d380968043 0x38c1218089011e 0x9dc11580210592 0x9d400180150082) (w 0xbca010c1fb04ee 0xa5a003c1b9000e 0x3ac1538005001e 0xa5a002c1ad0686)))))) (q (q (q (q (q (w 0x97c0bd800f828a 0xd0c00282bf03ae 0xc240578017035a 0x54003821f002a) (w 0xbaa003c0210632 0x1c00bc3090462 0x19a003c003002a 0x4d4167817b03da)) (q (w 0x8c410f8005001e 0x13c01083190686 0x6e400b804b05e6 0x6b400380030456) (w 0x5405b80150612 0x6740b240038006 0x7dc0468216800b 0xe00180b4800f))) (q (q (w 0x2ea007c1810521 0x6dc0d981af0362 0xb6c0c38052802b 0x96c0d781b102f6) (w 0x8613c833c802f 0xa2013c0930539 0x63416d4029832e 0xa1c18d8269022a)) (q (w 0x6dc12a81af0302 0x1060f0820b068a 0xc32025c05b0281 0x39409d404d8006) (w 0x13e09180570086 0x70a02bc0eb0161 0x214003405b80b2 0x19e0a282da800f)))) (q (q (q (w 0x16a041c05905a5 0x4202dc15f039a 0x43414340118402 0xc3c0938279027a) (w 0x12a042c08104ca 0x8404282ef00de 0xbe413c8081024e 0x12e02f81c88043)) (q (w 0x761a0801d0639 0x2e090800b0681 0x2b201fc07f007d 0x734050405f8206) (w 0xd601a82ea80df 0x5203fc0550019 0x8fc1754085803a 0x13e040804e8113))) (q (q (w 0xbaa046c0e305d5 0x3a4175408f81ce 0x25e11a82ea8127 0xbaa056c23705d5) (w 0xe4175403d807a 0x29605282ea8073 0xbaa055c0ab05d5 0x29c17540a98152)) (q (w 0x2c605c82ea814f 0x5ca048c0af0121 0x32057c1cd007a 0x40205ac0390166) (w 0xc42031c0a700c6 0x28417d4027804e 0x1ce0398090814f 0xae0a582390055))))) (q (q (q (q (w 0x2c2016c1930059 0xcca048c0a9012e 0x5e40ad40138026 0x27413e82b30446) (w 0x6dc03c828104b2 0x43c128808b068a 0x22e1178071022a 0xb61a3802d0389)) (q (w 0xd601a80390019 0x1ba01cc2d10129 0x2a415e406f807a 0x2bc0a6807e812f) (w 0xa740558161015a 0xbfc0728050813b 0x834143810d0022 0xe4001802104ca))) (q (q (w 0x59c04d4011812a 0xe607983008043 0x14605481230699 0xd40b781510095) (w 0x48c031402f805e 0x18e05980348097 0xc62032c05d00c9 0x78410740958022)) (q (w 0x94403a80708157 0x2ac10280150002 0x7ac00282b9053e 0xc2415d809503ce) (w 0x1604b82fc8003 0xa02017c02f00c9 0x14c14981b70026 0x7603c80eb003a)))) (q (q (q (w 0x48c16f803f02cd 0x6c111800500a2 0x26c0a8816f0062 0xbc004832d002a) (w 0x7ac0f2807700c2 0x1f4103820905e6 0x82002c001012a 0x48c02582dd007e)) (q (w 0xbdc03d805900a2 0x1f40f282f3000a 0xcd418d40058002 0xbcc0f0805d0366) (w 0x4ea002c095000a 0xb8c0868117011e 0xe403d8287003a 0x1dc00881b903c2))) (q (q (w 0x6bc08a80668013 0xd141438085036e 0x5e0a28016802b 0x78418481eb0029) (w 0x10400080050012 0x600080050012 0x242002c09700d5 0x24c05b80a900c6)) (q (w 0x407982f3000a 0x24c040801e8003 0x78417f801d050e 0x600081b905a2) (w 0xbfc038810d009d 0x160f080f305e6 0xcc1a28017036d 0x6e40f083190146)))))))) (q (q (q (q (q (w 0xc2400080050022 0x260fe817e800b 0x2c08a810f03bd 0x2e075828701ee) (w 0x78a00ac03d0141 0x7dc02c800703fa 0x93a003c0870396 0x10c1258245011a)) (q (w 0x16404482bd014a 0xec039401780b6 0x6611c802b0032 0xc0200dc01105e9) (w 0x4418a401d8022 0xc4c0fa830c803f 0x2001c0030043 0xe001804d013a))) (q (q (w 0x73402c805b0011 0x954009800a8013 0xc040f08345036e 0x8407982ed0022) (w 0x72005c04d0372 0x13200dc01b05a2 0x134000801d80de 0x11401a40218016)) (q (w 0x1640fb83230052 0xc18980990106 0x7600e8081009a 0x74014c1cb0625) (w 0x2e0058021009a 0xc00481a5002d 0x5e026800b0022 0x4c200ec0010099)))) (q (q (q (w 0x134005805d0006 0xd2c03b80488043 0xae026800b00ba 0x44c01582c5038d) (w 0x2c02e800305f6 0xbe00b801d009a 0x8418581130055 0x134005805d005e)) (q (w 0x740148017003a 0x13200bc04d002e 0x1340008017002a 0x13409980a6803b) (w 0xb405a4029802e 0x5401482c5006a 0x1340058003003a 0xf40104003802e))) (q (q (w 0x2c02680870696 0xc4a001c003002e 0xc0e581cd0002 0x4c0074001809a) (w 0x83c0db81eb05da 0x78415d80f303b6 0x6c034807702d2 0x27c045400380b2)) (q (w 0xbf4176825b04b2 0x6e4079834503c2 0x3402a81690002 0xe001803b006e) (w 0xbec1988047004d 0x400182f1003e 0x44c02b4003800a 0xbc400f82fb0236))))) (q (q (q (w 0x734002400b8002 0xe0058003001b 0x44005c0190001 0xc036800f8012) (w 0xc4c0068313000a 0x8c02f400383ea 0x360008025006e 0x58a009c03b00fd)) (q (w 0x5d2006c22b001a 0x34005801302c2 0x2611580110012 0x2407981f50609) (w 0x2600080030462 0x6e400480f30605 0x2600080030462 0xbf4005c05905c9))) (q (w 0x8c4117800905ee 0x3a000c0010006 0xe002800b039a 0xc189827b000d) (w 0x4d0002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2505895 : (runProg 5 (evenMask 217) (s2505895,get4 s2505895 0) p2505895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h62 h64 h76 h78 h79 h92 h114 h120 h122 h188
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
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
  have u26 := (R (R (R Z4048 u62 62) u90 90) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u42 := (R (R (R Z4122 u62 62) u106 106) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u60 := (R (R (R Z4165 u62 62) u124 124) u126 126)
  have u10 := (R u42 (R u26 (R u14 Z478 14) 26) 42)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2505895 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u79 Z2427 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z809 76) 79),Z3319,(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,⟨(R (R Z1388 u89 89) u92 92),Z4078,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u37 Z1906 37)⟩,⟨⟨(R u1 Z104 1),Z2610,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z959 u17 17),Z3496,(R Z959 u17 17),(R Z959 u17 17)⟩,Z1571,Z2042⟩,⟨⟨(R Z349 u69 69),(R u120 (R u114 Z2791 114) 120),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3670,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,(R Z1657 u92 92),(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u79 Z557 79),(R u57 Z3118 57),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1193,(R (R Z3916 u62 62) u126 126),Z1193,Z1193⟩,Z1799,(R u42 (R u14 Z2342 14) 42)⟩⟩,⟨⟨⟨(R u65 Z19 65),Z2444,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z894 26),Z3323,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u21 Z1449 21),(R (R Z4112 u62 62) u126 126),(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u101 Z1933 101)⟩,⟨⟨(R u65 Z127 65),(R (R Z2644 u113 113) u123 123),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z971,Z3521,Z971,Z971⟩,(R u79 Z1591 79),(R u120 Z2054 120)⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R u120 Z2837 120),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨(R u85 Z1103 85),Z3773,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R (R Z1735 u33 33) u50 50),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u120 Z1226 120),Z4027,(R u120 Z1226 120),(R u120 Z1226 120)⟩,Z1818,Z2388⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2483,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z930 u81 81) u90 90),Z3328,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u26 Z1511 26),Z4134,(R u26 Z1511 26),(R u26 Z1511 26)⟩,(R u37 Z1972 37)⟩,⟨⟨Z148,(R u60 Z2667 60),Z148,Z148⟩,⟨Z990,Z3639,Z990,Z990⟩,(R u79 Z1599 79),(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u120 Z2910 120),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u21 Z1130 21),Z3854,(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z1765,(R (R Z2270 u106 106) u124 124)⟩,⟨⟨(R u79 Z772 79),(R (R Z3258 u123 123) u125 125),(R u79 Z772 79),(R u79 Z772 79)⟩,⟨(R u57 Z1251 57),Z4056,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z1865,Z2411⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2487,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z944,Z3446,Z944,Z944⟩,⟨Z1557,(R (R Z4167 u62 62) u126 126),Z1557,Z1557⟩,Z2011⟩,⟨⟨(R u76 Z181 76),(R u120 (R u114 Z2685 114) 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1040 u92 92),Z3663,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2170⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R u57 Z2926 57),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u85 Z1156 85),Z3870,(R u85 Z1156 85),(R u85 Z1156 85)⟩,Z1782,Z2329⟩,⟨⟨(R u14 Z791 14),(R u120 Z3299 120),(R u14 Z791 14),(R u14 Z791 14)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),Z4069,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154)⟩,(R u37 Z1873 37),(R u79 Z2417 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z2435,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z810 76) 79),Z3320,(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z4104,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,(R u37 Z1907 37)⟩,⟨⟨(R u65 Z117 65),(R (R Z2618 u59 59) u179 179),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z962 u17 17),Z3501,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u79 Z1585 79),(R u120 Z2045 120)⟩,⟨⟨(R (R Z429 u10 10) u137 137),(R u120 (R u114 Z2792 114) 120),(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,⟨(R u21 Z1078 21),Z3690,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1712,(R Z2218 u105 105)⟩,⟨⟨Z558,(R (R Z3129 u53 53) u62 62),Z558,Z558⟩,⟨(R u120 Z1221 120),Z3917,(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z1800,(R (R (R Z2380 u78 78) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z897 26),Z3325,(R u26 Z897 26),(R u26 Z897 26)⟩,⟨(R u21 Z1456 21),Z4124,(R u21 Z1456 21),(R u21 Z1456 21)⟩,Z1957⟩,⟨⟨(R u65 Z129 65),Z2647,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z972,Z3524,Z972,Z972⟩,(R u79 Z1595 79),(R u120 Z2057 120)⟩,⟨⟨Z512,(R Z2858 u117 117),Z512,Z512⟩,⟨(R u85 Z1106 85),Z3774,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u114 Z1750 114),(R u76 Z2256 76)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z4032 u62 62) u126 126),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z1822,Z2390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2484,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,Z3424,Z936,Z936⟩,⟨(R u26 (R u14 Z1512 14) 26),(R (R Z4139 u62 62) u126 126),(R u26 (R u14 Z1512 14) 26),(R u26 (R u14 Z1512 14) 26)⟩,(R u101 Z1995 101)⟩,⟨⟨Z160,(R u120 (R u114 Z2674 114) 120),Z160,Z160⟩,⟨(R (R Z1013 u28 28) u148 148),Z3644,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,Z1606,(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R u120 Z2911 120),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u21 Z1140 21),Z3865,(R u21 Z1140 21),(R u21 Z1140 21)⟩,Z1770,(R u37 Z2278 37)⟩,⟨⟨(R u79 Z773 79),(R (R Z3259 u123 123) u125 125),(R u79 Z773 79),(R u79 Z773 79)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R Z4063 u62 62) u126 126),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154)⟩,Z1868,(R u79 Z2412 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z945,Z3488,Z945,Z945⟩,Z1560,Z2016⟩,⟨⟨(R u76 Z182 76),(R u120 (R u114 Z2686 114) 120),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1041 u92 92),Z3665,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R Z1653 u92 92),Z2188⟩,⟨⟨(R u76 Z546 76),(R u57 Z2928 57),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u85 Z1167 85),Z3871,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R Z1787 u33 33),(R u42 Z2330 42)⟩,⟨⟨(R u14 Z792 14),(R u120 Z3310 120),(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z4070,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u79 Z2418 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2437,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z813 79),Z3321,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z4105,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,(R u37 Z1910 37)⟩,⟨⟨(R u65 Z118 65),(R (R Z2619 u59 59) u179 179),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z967,Z3505,Z967,Z967⟩,Z1586,(R u120 Z2049 120)⟩,⟨⟨(R u65 Z434 65),(R u120 Z2795 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1081 21),Z3756,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u42 Z1723 42),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z3211,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R u120 Z1223 120),Z4019,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z1813 u97 97),Z2382⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R Z906 u17 17) u50 50),Z3326,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1500,(R (R Z4131 u62 62) u126 126),Z1500,Z1500⟩,(R u37 Z1961 37)⟩,⟨⟨(R u65 Z130 65),(R u60 Z2655 60),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z985 u81 81),Z3613,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u79 Z1596 79),(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨Z528,(R u120 Z2906 120),Z528,Z528⟩,⟨(R u85 Z1108 85),Z3823,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u114 Z1754 114),(R u76 Z2258 76)⟩,⟨⟨(R u14 Z681 14),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4050,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R (R Z1839 u44 44) u164 164),Z2394⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2485,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,Z3428,Z941,Z941⟩,⟨(R u26 (R u14 Z1517 14) 26),Z4140,(R u26 (R u14 Z1517 14) 26),(R u26 (R u14 Z1517 14) 26)⟩,(R u101 Z1996 101)⟩,⟨⟨(R u76 Z175 76),(R u114 Z2677 114),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1014 u28 28) u148 148),Z3649,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,Z1608,(R (R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u76 Z542 76),(R u57 Z2924 57),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u21 Z1142 21),Z3866,(R u21 Z1142 21),(R u21 Z1142 21)⟩,Z1773,(R u37 Z2284 37)⟩,⟨⟨(R u79 Z775 79),(R (R Z3260 u123 123) u125 125),(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z4064,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154)⟩,Z1869,Z2413⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u114 (R Z2590 u113 113) 114),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z946,Z3491,Z946,Z946⟩,Z1562,Z2022⟩,⟨⟨(R u76 Z187 76),(R u114 Z2689 114),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3666,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,(R Z1655 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u76 Z548 76),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1182,Z3906,Z1182,Z1182⟩,(R Z1788 u33 33),(R u42 (R u14 Z2336 14) 42)⟩,⟨⟨(R u14 Z793 14),Z3317,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z4072,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,(R u101 Z1889 101),(R u79 Z2421 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2439,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u76 Z822 76),Z3322,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z4107,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,(R u101 Z1932 101)⟩,⟨⟨(R u65 Z126 65),(R (R Z2642 u113 113) u123 123),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z970,Z3506,Z970,Z970⟩,(R u79 Z1589 79),(R u120 Z2051 120)⟩,⟨⟨(R u65 Z437 65),(R (R Z2829 u53 53) u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1082 21),Z3769,(R u21 Z1082 21),(R u21 Z1082 21)⟩,(R u42 Z1727 42),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z3227,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1225,Z4022,Z1225,Z1225⟩,(R Z1814 u97 97),Z2385⟩⟩,⟨⟨⟨Z35,(R (R (R Z2461 u44 44) u64 64) u176 176),Z35,Z35⟩,⟨(R u114 Z922 114),Z3327,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u26 (R u14 Z1506 14) 26),Z4132,(R u26 (R u14 Z1506 14) 26),(R u26 (R u14 Z1506 14) 26)⟩,(R u37 Z1970 37)⟩,⟨⟨Z141,(R u60 Z2656 60),Z141,Z141⟩,⟨Z989,Z3632,Z989,Z989⟩,(R u79 Z1598 79),(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨Z532,(R u120 Z2908 120),Z532,Z532⟩,⟨(R u85 Z1109 85),Z3825,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R (R Z1760 u97 97) u106 106),(R u76 Z2267 76)⟩,⟨⟨(R (R u14 (R Z692 u10 10) 14) u142 142),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R u14 (R Z692 u10 10) 14) u142 142),(R (R u14 (R Z692 u10 10) 14) u142 142)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z4055,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R (R Z1843 u44 44) u164 164),Z2399⟩⟩,⟨⟨⟨Z88,Z2486,Z88,Z88⟩,⟨Z943,Z3430,Z943,Z943⟩,⟨Z1553,(R (R Z4152 u62 62) u126 126),Z1553,Z1553⟩,(R u101 Z1997 101)⟩,⟨⟨(R u76 Z176 76),Z2683,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1015 u28 28) u148 148),Z3661,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R u57 Z2925 57),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u21 Z1144 21),Z3868,(R u21 Z1144 21),(R u21 Z1144 21)⟩,Z1774,(R u37 Z2287 37)⟩,⟨⟨Z777,(R u120 Z3298 120),Z777,Z777⟩,⟨(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),Z4067,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154)⟩,Z1870,(R u79 Z2415 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2594,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z956,Z3495,Z956,Z956⟩,Z1566,(R Z2035 u56 56)⟩,⟨⟨(R u79 Z335 79),(R u120 Z2692 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u85 Z1060 85),Z3668,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1656,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨Z554,(R u57 Z3117 57),Z554,Z554⟩,⟨Z1187,Z3911,Z1187,Z1187⟩,Z1796,(R u42 Z2340 42)⟩,⟨⟨(R u79 (R u76 Z808 76) 79),Z3318,(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z4077 u62 62) u126 126),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u79 Z2426 79)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2505895 ok2505895)
