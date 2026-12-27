import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2539748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (lf 1335331) (lf 9445602264933595480224) (lf 1071983720075411622)) (node (node (lf 84122371432581) (lf 12885426211) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915941000) (lf 7315628109) (lf 17114833147)) (node (node (lf 29139004497941) (lf 12885884992) (lf 29139004497941) (lf 29139004497941)) (lf 91880723694654925561987088) (lf 120960776175764) (lf 3457297)) (node (lf 12550643867) (lf 33538661785629) (lf 12913288357932669026382) (lf 3227975))) (node (node (node (lf 4630585349) (lf 9664225296) (lf 4630585349) (lf 4630585349)) (lf 11611218085) (lf 1630279) (lf 909419)) (node (node (lf 112711552868493) (lf 983075) (lf 112711552868493) (lf 112711552868493)) (lf 4094009381) (lf 6375989319) (lf 141304224653501)) (node (node (lf 99516339626117) (lf 17046683715) (lf 99516339626117) (lf 99516339626117)) (lf 12282388627) (lf 14564384921) (lf 3227941)) (node (lf 10478164998020038557708) (lf 103915996946589) (lf 17114587351) (lf 3359063))) (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 88859811084653856798556166) (lf 1035945575395639430) (lf 7449927759)) (node (node (lf 13892706439) (lf 11275272232) (lf 13892706439) (lf 13892706439)) (lf 3288719399) (lf 1712209) (lf 141304358887647)) (node (node (lf 118207768879251) (lf 15772467302) (lf 118207768879251) (lf 118207768879251)) (lf 170428463505430) (lf 53332555816989) (lf 3326251)) (node (lf 14966595735) (lf 12953575611) (lf 8302034753247350751392) (lf 3473761))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26940786663433) (lf 1695949) (lf 1657385143260479568)) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (lf 12819226767) (lf 123159329734800) (lf 3187075)) (node (lf 13745439023113) (lf 12819325083) (lf 15101304989) (lf 3277117)) (node (lf 12953329817) (lf 1581121) (lf 129757942939812) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 1368227) (lf 565315) (lf 7047274537)) (node (node (lf 756683911430455428) (lf 1335363) (lf 756683911430455428) (lf 756683911430455428)) (lf 1532077) (lf 14027432077) (lf 17114816699)) (node (node (lf 86321931657363) (lf 14362894422) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 188022797295638) (lf 3277079)) (node (lf 12550627475) (lf 106115557187765) (lf 15101321435) (lf 3408201))) (node (node (node (lf 4630814725) (lf 126453501706256) (lf 4630814725) (lf 4630814725)) (lf 12148121765) (lf 5839052807) (lf 2056427)) (node (node (lf 918828891648401540) (lf 17046683683) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686309) (lf 100949364644900102929432590) (lf 1153060609606910140)) (node (node (lf 6641530511650192507012) (lf 14362173526) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661720085) (lf 1794139) (lf 3309863)) (node (lf 121508719730843) (lf 7084401006900703232156) (lf 53332690051153) (lf 3178845))) (node (node (node (lf 2617434119) (lf 126454038577176) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 5436383241) (lf 69826438291535)) (node (node (lf 1187857) (lf 105565196386356) (lf 1187857) (lf 1187857)) (lf 3154436111) (lf 6510223437) (lf 1153061709118423230)) (node (node (lf 100615582834823) (lf 983147) (lf 100615582834823) (lf 100615582834823)) (lf 104465887019174) (lf 68725987057693) (lf 3211569)) (node (lf 14966513807) (lf 140200686117047) (lf 9445746396616225063072) (lf 3359079))) (node (node (node (lf 1677795335) (lf 126454307012636) (lf 1677795335) (lf 1677795335)) (lf 10920940892388331929608) (lf 1695939) (lf 1657384043480219696)) (node (node (lf 12013707411) (lf 126456051843126) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 14698602707) (lf 3260675)) (node (lf 153933305790472) (lf 9224227824150620029082) (lf 14832738461) (lf 3375425)) (node (lf 15101075617) (lf 175926223028272) (lf 1612349146718330918) (lf 3506545)))) (node (node (node (node (lf 1597575) (lf 83572547584016) (lf 1597575) (lf 1597575)) (lf 29140078370853) (lf 1728707) (lf 991337)) (node (node (lf 1155085) (lf 15033172003) (lf 1155085) (lf 1155085)) (lf 1925295) (lf 15906611405) (lf 8389501021)) (node (node (lf 10537312403) (lf 15436636262) (lf 10537312403) (lf 10537312403)) (lf 864788446912544936) (lf 119311441649815) (lf 3473689)) (node (lf 1286173) (lf 139100906021045) (lf 140202833862863) (lf 3539273))) (node (node (node (lf 13221568645) (lf 139647641436176) (lf 13221568645) (lf 13221568645)) (lf 30239724216359) (lf 98531217821735768159698950) (lf 13429788191944845393964)) (node (node (lf 1216014783430647814) (lf 105564391079976) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12684992677) (lf 14027448463) (lf 2089087)) (node (node (lf 30238247673863) (lf 139652339056726) (lf 30238247673863) (lf 30238247673863)) (lf 103366241173668) (lf 14832853147) (lf 3457321)) (node (lf 6936696433977169445004) (lf 69823350956091) (lf 193520556818512) (lf 3342685))) (node (node (node (lf 10134560903) (lf 138548666662936) (lf 10134560903) (lf 10134560903)) (lf 100617059360903) (lf 1477237857751449608) (lf 140203773452495)) (node (node (lf 97316511015049) (lf 123157382692916) (lf 97316511015049) (lf 97316511015049)) (lf 91277957943850287122137102) (lf 6510223377) (lf 141304359002305)) (node (node (lf 14429642899) (lf 17046683755) (lf 14429642899) (lf 14429642899)) (lf 855784546461073558) (lf 12839492374438441746460) (lf 3473717)) (node (lf 999903581619568782) (lf 12819325111) (lf 15906709701) (lf 3539303))) (node (node (node (lf 2751537157) (lf 138548935098396) (lf 2751537157) (lf 2751537157)) (lf 128104984289447) (lf 1925339) (lf 1859795)) (node (node (lf 12013756563) (lf 138550679928886) (lf 12013756563) (lf 12013756563)) (lf 35737416605737) (lf 14832836805) (lf 3449251)) (node (lf 7969714099905612644488) (lf 68723839311931) (lf 1826911) (lf 3506497)) (node (lf 106113677893777) (lf 141300197744829) (lf 131407277777063) (lf 3424633)))) (node (node (node (node (lf 1089541) (lf 92368640737296) (lf 1089541) (lf 1089541)) (lf 10773132748219717271556) (lf 1459208065340948484) (lf 15638257833)) (node (node (lf 95117487743109) (lf 876579) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 1695823) (lf 141304224768221)) (node (node (lf 10537345173) (lf 983107) (lf 10537345173) (lf 10537345173)) (lf 12282405043) (lf 972895731106496662) (lf 3391773)) (node (lf 10478020865789331144716) (lf 139101174472885) (lf 14967070935) (lf 3260747))) (node (node (node (lf 11074183301) (lf 92369177608216) (lf 11074183301) (lf 11074183301)) (lf 56627600613383) (lf 127008023044231) (lf 139104127393965)) (node (node (lf 11745239183) (lf 123156577386536) (lf 11745239183) (lf 11745239183)) (lf 15906349229) (lf 16040845519) (lf 210015244501054)) (node (node (lf 47832446984199) (lf 15033368672) (lf 47832446984199) (lf 47832446984199)) (lf 103366241058964) (lf 16846119067) (lf 3195179)) (node (lf 8117414157133615890572) (lf 69823216705591) (lf 141302345490641) (lf 3318163))) (node (node (node (lf 13355835527) (lf 92369446043676) (lf 13355835527) (lf 13355835527)) (lf 6715398561535624495238) (lf 745549) (lf 1076488969238724782)) (node (node (lf 7674638256168252850316) (lf 12080578612) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040468655) (lf 123709085556881) (lf 141304291885248)) (node (node (lf 14429905047) (lf 139654889193596) (lf 14429905047) (lf 14429905047)) (lf 1414164371881811994) (lf 14832853149) (lf 3473719)) (node (lf 10805813393) (lf 140200551833775) (lf 129757943185604) (lf 3260783))) (node (node (node (lf 2751668233) (lf 12080021539) (lf 2751668233) (lf 2751668233)) (lf 1044931881915957412) (lf 6241787981) (lf 1024121)) (node (node (lf 15944596496403) (lf 123158187999296) (lf 15944596496403) (lf 15944596496403)) (lf 35737416572945) (lf 120960776290500) (lf 3383707)) (node (lf 972865490711117960) (lf 68723839311925) (lf 69825498701911) (lf 3227973)) (node (lf 123705863905425) (lf 141300197728417) (lf 1071984270166999238) (lf 3539321))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 303139) (lf 1153027620231053472) (lf 1908841)) (node (node (lf 92918464454789) (lf 12886237248) (lf 92918464454789) (lf 92918464454789)) (lf 385069) (lf 14027432133) (lf 16980599003)) (node (node (lf 29138736029701) (lf 138551351017536) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783081) (lf 1761367) (lf 3522833)) (node (lf 14698127515) (lf 68723570745373) (lf 12913288357382577635406) (lf 3293511))) (node (node (node (lf 2483134469) (lf 13087408144) (lf 2483134469) (lf 2483134469)) (lf 99517145063557) (lf 5839118407) (lf 1941739)) (node (node (lf 95118293049477) (lf 1335416) (lf 95118293049477) (lf 95118293049477)) (lf 7315234853) (lf 7449731143) (lf 141304224522429)) (node (node (lf 10537312389) (lf 17047249022) (lf 10537312389) (lf 10537312389)) (lf 12550824083) (lf 123709622509721) (lf 3309861)) (node (lf 88521223397525) (lf 139100905971885) (lf 17114587343) (lf 3424599))) (node (node (node (lf 1543577607) (lf 13087473688) (lf 1543577607) (lf 1543577607)) (lf 88859811120685952352403462) (lf 5436399685) (lf 7449927727)) (node (node (lf 113811198697607) (lf 138549740404776) (lf 113811198697607) (lf 113811198697607)) (lf 4228259887) (lf 6510223439) (lf 140204578824383)) (node (node (lf 10268893319) (lf 15436021862) (lf 10268893319) (lf 10268893319)) (lf 170427993604118) (lf 68725718605853) (lf 3391789)) (node (lf 10403111055) (lf 140200686117051) (lf 9445746397716005191840) (lf 3490145))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (lf 10920688686960707141640) (lf 1679555) (lf 1657385143260479536)) (node (node (lf 1812127763) (lf 13087719478) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 1761491) (lf 3195139)) (node (lf 1261021641035644936) (lf 16845889723) (lf 139103322218701) (lf 3277119)) (node (lf 15100813465) (lf 35738356260913) (lf 1892455) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (lf 1466531) (lf 581699) (lf 8121032807)) (node (node (lf 756688309476966532) (lf 1597603) (lf 756688309476966532) (lf 756688309476966532)) (lf 1925293) (lf 14832738501) (lf 16846119099)) (node (node (lf 99516071190675) (lf 15033172035) (lf 99516071190675) (lf 99516071190675)) (lf 97318390276241) (lf 188022327394326) (lf 3375385)) (node (lf 14698111123) (lf 106115557187741) (lf 123710025162959) (lf 3424585))) (node (node (node (lf 9463472261) (lf 15771762704) (lf 9463472261) (lf 9463472261)) (lf 12148056197) (lf 6912794631) (lf 1941613)) (node (node (lf 918828892453732493) (lf 17046986878) (lf 918828892453732493) (lf 918828892453732493)) (lf 12685025453) (lf 14027448519) (lf 1153060609606779068)) (node (node (lf 1237015) (lf 15772336214) (lf 1237015) (lf 1237015)) (lf 1387141674136010772) (lf 6376104027) (lf 3326247)) (node (lf 103914654638229) (lf 9298023808194401632412) (lf 1585320401457348688) (lf 3244381))) (node (node (node (lf 4764917767) (lf 10201423896) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 1477237857751449668) (lf 69826438291503)) (node (node (lf 44533509398537) (lf 12080144436) (lf 44533509398537) (lf 44533509398537)) (lf 7449468967) (lf 663629) (lf 1153061708313116862)) (node (node (lf 118207768879239) (lf 1925240) (lf 118207768879239) (lf 118207768879239)) (lf 104465887019158) (lf 12839492374438441861196) (lf 3244337)) (node (lf 855771900466610318) (lf 12953575599) (lf 1892579) (lf 3424615))) (node (node (node (lf 2751537159) (lf 10469859356) (lf 2751537159) (lf 2751537159)) (lf 10920940892388331913224) (lf 1794255) (lf 2056419)) (node (node (lf 14161191059) (lf 12214689846) (lf 14161191059) (lf 14161191059)) (lf 35737416622121) (lf 14430134419) (lf 3293443)) (node (lf 153933305774088) (lf 1548349) (lf 16980353181) (lf 3408193)) (node (lf 88521223381137) (lf 175926223011888) (lf 1612345848116068390) (lf 3539313)))) (node (node (node (node (lf 1335443) (lf 85771570872336) (lf 1335443) (lf 1335443)) (lf 29139809902597) (lf 1859779) (lf 8121032745)) (node (node (lf 15944059559941) (lf 15033720928) (lf 15944059559941) (lf 15944059559941)) (lf 1532067) (lf 14832738445) (lf 68726792364093)) (node (node (lf 12147925139) (lf 1925187) (lf 12147925139) (lf 12147925139)) (lf 797232803100295312) (lf 122609976533143) (lf 3490073)) (node (lf 51129237020685) (lf 139100906021021) (lf 15101321423) (lf 3162443))) (node (node (node (lf 10000375941) (lf 85772107743256) (lf 10000375941) (lf 10000375941)) (lf 56628003282983) (lf 127008023109831) (lf 16980484301)) (node (node (lf 9731956871) (lf 11274838056) (lf 9731956871) (lf 9731956871)) (lf 11611185293) (lf 14966972615) (lf 69826438225983)) (node (node (lf 47830433718279) (lf 126458870415456) (lf 47830433718279) (lf 47830433718279)) (lf 103366241173652) (lf 16846151899) (lf 3506473)) (node (lf 8117288054694580748428) (lf 35738356211759) (lf 193520556802128) (lf 3211615))) (node (node (node (lf 11208302727) (lf 139648178307096) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 1477237857751433224) (lf 140203773452463)) (node (node (lf 6493974569610265067656) (lf 126455917625396) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 663569) (lf 141304358772929)) (node (node (lf 118209782145171) (lf 17047576702) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 15101305051) (lf 3506485)) (node (lf 999903581619536014) (lf 140200551866551) (lf 15906709669) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 139648446742556) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289445) (lf 1053962173398220994) (lf 1859763)) (node (node (lf 14161240211) (lf 139650191573046) (lf 14161240211) (lf 14161240211)) (lf 3288703017) (lf 14832836757) (lf 3482023)) (node (lf 972865490711134356) (lf 33539064504349) (lf 53332690034775) (lf 3522881)) (node (lf 123705863938193) (lf 141300197744817) (lf 128108608413863) (lf 3449251)))) (node (node (node (node (lf 872488965) (lf 98965710602256) (lf 872488965) (lf 872488965)) (lf 10773132750418740527108) (lf 1679557) (lf 15638249640)) (node (node (lf 112709673787525) (lf 1925155) (lf 112709673787525) (lf 112709673787525)) (lf 3288703013) (lf 5436465223) (lf 141304224768189)) (node (node (lf 99516071190661) (lf 1597560) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 999917878962077846) (lf 3490077)) (node (lf 10478164980977407000588) (lf 106115557073053) (lf 17114587355) (lf 3293515))) (node (node (node (lf 13221666949) (lf 98966247473176) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 1035945575865442498) (lf 1135037413930401964)) (node (node (lf 13892722831) (lf 126455112319016) (lf 13892722831) (lf 13892722831)) (lf 15906218125) (lf 14966972559) (lf 1720444884026638398)) (node (node (lf 10256777044238822162438) (lf 138553498501216) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1499191) (lf 9224371956933029675162) (lf 3244331)) (node (lf 10805797015) (lf 69823216672815) (lf 141302345441489) (lf 3375457))) (node (node (node (lf 11208417415) (lf 98966515908636) (lf 11208417415) (lf 11208417415)) (lf 8486285992611741450374) (lf 876621) (lf 1144045712696787118)) (node (node (lf 7674638256168252850312) (lf 138550545711156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226791) (lf 123159329751244) (lf 141304291655872)) (node (lf 118209782145159) (lf 12819341499) (lf 139103053766813) (lf 3506487)) (node (lf 12953329821) (lf 17114325175) (lf 129757943185572) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 12080930868) (lf 84122371432583) (lf 84122371432583)) (lf 8560081976655523119240) (lf 7315529805) (lf 991285)) (node (node (lf 29138736029715) (lf 126456722931776) (lf 29138736029715) (lf 29138736029715)) (lf 4362477609) (lf 120960776290452) (lf 3178765)) (node (lf 1269787) (lf 35738221912093) (lf 69825498701903) (lf 3293509)) (node (lf 123708011454617) (lf 869299194305052832) (lf 1071984270166999206) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (lf 319523) (lf 1153027620096835744) (lf 8121032807)) (node (node (lf 92919001325701) (lf 548899) (lf 92919001325701) (lf 92919001325701)) (lf 10994736881380318609442) (lf 14832771277) (lf 16980598971)) (node (node (lf 29139004465157) (lf 139650862661696) (lf 29139004465157) (lf 29139004465157)) (lf 97318524493969) (lf 52232641372183) (lf 3227925)) (node (lf 120407060603027) (lf 95509714830349899919622172) (lf 123710025195735) (lf 3342663))) (node (node (node (lf 2483200005) (lf 117657408552976) (lf 2483200005) (lf 2483200005)) (lf 12148088997) (lf 6912860231) (lf 1958123)) (node (node (lf 112711552835717) (lf 16912449571) (lf 112711552835717) (lf 112711552835717)) (lf 7315365933) (lf 5302181903) (lf 139104127525053)) (node (node (lf 12147990677) (lf 123159664394326) (lf 12147990677) (lf 12147990677)) (lf 6863008549520194945170) (lf 15101272217) (lf 3211559)) (node (lf 103914386186389) (lf 139100905971869) (lf 9371954918371161194702) (lf 3473751))) (node (node (node (lf 2617319431) (lf 117657945423896) (lf 2617319431) (lf 2617319431)) (lf 100617059377319) (lf 4765294601) (lf 8523735119)) (node (node (lf 13892968591) (lf 139649252048936) (lf 13892968591) (lf 13892968591)) (lf 7449485359) (lf 663631) (lf 1153061709118554334)) (node (node (lf 12282175639) (lf 138553901154406) (lf 12282175639) (lf 12282175639)) (lf 1396149973036613654) (lf 68725987057741) (lf 3457327)) (node (lf 12819062935) (lf 106115691372719) (lf 9445746397716005126304) (lf 3514795))) (node (node (node (lf 1140924423) (lf 117658213859356) (lf 1140924423) (lf 1140924423)) (lf 10920940892388331929636) (lf 1794253) (lf 1657385143260282928)) (node (node (lf 10134659219) (lf 117659958689846) (lf 10134659219) (lf 10134659219)) (lf 16040452239) (lf 1794259) (lf 3227907)) (node (lf 153933305790484) (lf 12550824091) (lf 139103322218653) (lf 3326271)) (node (lf 12953329809) (lf 1441187619047702576) (lf 61029808136231) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 1859747) (lf 1614019) (lf 66527500754985)) (node (node (lf 756688309946753158) (lf 14362001443) (lf 756688309946753158) (lf 756688309946753158)) (lf 1433763) (lf 15906480325) (lf 9372081034554964132026)) (node (node (lf 10268876947) (lf 15033983072) (lf 10268876947) (lf 10268876947)) (lf 106114751766673) (lf 1540282755446259734) (lf 3408153)) (node (lf 14698373275) (lf 139101174472891) (lf 140202833862871) (lf 3457353))) (node (node (node (lf 10000343173) (lf 9664659472) (lf 10000343173) (lf 10000343173)) (lf 6641602578041397330052) (lf 56630687948871) (lf 8389501005)) (node (node (lf 918828892453707908) (lf 98967321215016) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686285) (lf 14966989007) (lf 1139548160517701820)) (node (node (lf 30238247673875) (lf 14362280022) (lf 30238247673875) (lf 30238247673875)) (lf 103915996995749) (lf 14967087323) (lf 3375401)) (node (lf 103914654638221) (lf 1564735) (lf 193520556818524) (lf 3277149))) (node (node (node (lf 4765048839) (lf 15771828248) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 1477224662940811272) (lf 69826438094895)) (node (node (lf 10035389090457605750792) (lf 13087703092) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 4228243471) (lf 6510223437) (lf 1148555359906676926)) (node (node (lf 118209782161559) (lf 16912449643) (lf 118209782161559) (lf 118209782161559)) (lf 100617260679318) (lf 12839492374438441861148) (lf 3375413)) (node (lf 999887088542466190) (lf 140200686117039) (lf 15638225061) (lf 3457383))) (node (node (node (lf 22541666164741) (lf 15771861020) (lf 22541666164741) (lf 22541666164741)) (lf 97318121824421) (lf 1925327) (lf 2056403)) (node (node (lf 12013723795) (lf 15772074038) (lf 12013723795) (lf 12013723795)) (lf 3288719401) (lf 14564352197) (lf 3326211)) (node (lf 119307280507017) (lf 35738222026805) (lf 139103053652125) (lf 3440961)) (node (lf 106113677893785) (lf 106115691421873) (lf 13208364209916567142438) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 9663963152) (lf 1597587) (lf 1597587)) (lf 29140078338053) (lf 1613893) (lf 860201)) (node (node (lf 9887797121270329483268) (lf 15435874339) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1925307) (lf 15906480269) (lf 1711436585126035516)) (node (node (lf 86321931657349) (lf 1597547) (lf 86321931657349) (lf 86321931657349)) (lf 864788446912512144) (lf 999917878962176198) (lf 3522841)) (node (lf 51131384569877) (lf 106115557138605) (lf 17114603743) (lf 3195211))) (node (node (node (lf 11074117765) (lf 10200834072) (lf 11074117765) (lf 11074117765)) (lf 30239321546759) (lf 118211393151111) (lf 16980484269)) (node (node (lf 96216999387271) (lf 13087604776) (lf 96216999387271) (lf 96216999387271)) (lf 15906218149) (lf 16040714439) (lf 210015244632158)) (node (node (lf 47832447000599) (lf 15033262176) (lf 47832447000599) (lf 47832447000599)) (lf 99517749035156) (lf 14967070875) (lf 3522857)) (node (lf 8117414157133615939732) (lf 69823350956087) (lf 123710025179345) (lf 3244383))) (node (node (node (lf 13355786375) (lf 10469269532) (lf 13355786375) (lf 13355786375)) (lf 127005338427527) (lf 647245) (lf 131407143362735)) (node (node (lf 7674566190327676371080) (lf 12080472116) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 6510223377) (lf 141304224555201)) (node (node (lf 12282159239) (lf 16912449656) (lf 12282159239) (lf 12282159239)) (lf 4228358203) (lf 139103322218715) (lf 3522869)) (node (lf 999903581216882830) (lf 17114325179) (lf 15637979301) (lf 3342701))) (node (node (node (lf 1677860873) (lf 11274616867) (lf 1677860873) (lf 1677860873)) (lf 128104447385737) (lf 1679437) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605713) (lf 14564237461) (lf 3514795)) (node (lf 972861642219094152) (lf 35738221977645) (lf 69825498701915) (lf 3547567)) (node (lf 123708011454621) (lf 141300197744801) (lf 131407143526599) (lf 3473785)))) (node (node (node (node (lf 1409359877) (lf 100065222246416) (lf 1409359877) (lf 1409359877)) (lf 99517413531813) (lf 13758931077) (lf 1925227)) (node (node (lf 95118293082253) (lf 1335403) (lf 95118293082253) (lf 95118293082253)) (lf 4094042157) (lf 6376005711) (lf 139105067180221)) (node (node (lf 10268876933) (lf 16912449603) (lf 10268876933) (lf 10268876933)) (lf 12148170899) (lf 999917328870719638) (lf 3522845)) (node (lf 10478164998020038606868) (lf 139101174472877) (lf 140202699579599) (lf 3342667))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (lf 56628540137479) (lf 963883583311200390) (lf 1957999)) (node (node (lf 113811198713999) (lf 11275165736) (lf 113811198713999) (lf 113811198713999)) (lf 8707709976289488437388) (lf 16040714383) (lf 141304358985951)) (node (node (lf 10268893331) (lf 139653010145376) (lf 10268893331) (lf 10268893331)) (lf 34638307581975) (lf 1810525) (lf 3260715)) (node (lf 10805797007) (lf 11732696719070832541742) (lf 123709622460577) (lf 3408225))) (node (node (node (lf 13355901063) (lf 100066027552796) (lf 13355901063) (lf 13355901063)) (lf 8486322024707295297670) (lf 745551) (lf 7449747505)) (node (node (lf 7674638256168252833928) (lf 139650057355316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745419407) (lf 114912791199888) (lf 141304157438144)) (node (lf 7896026202252887867526) (lf 12685107355) (lf 15101305037) (lf 3522871)) (node (lf 15100813469) (lf 17114325167) (lf 127558517031076) (lf 3309935))) (node (node (node (lf 92918464454791) (lf 12214255651) (lf 92918464454791) (lf 92918464454791)) (lf 1044928033423917192) (lf 6241755205) (lf 1024053)) (node (node (lf 29139004465171) (lf 12885778496) (lf 29139004465171) (lf 29139004465171)) (lf 3288670225) (lf 118761350267028) (lf 3293453)) (node (lf 1270064576834265106) (lf 68723839311917) (lf 69825364451415) (lf 3342661)) (node (lf 123708011454609) (lf 1153027620231151792) (lf 1044962122311188646) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 1351843) (lf 1597507) (lf 860263)) (node (node (lf 92919001391241) (lf 1597475) (lf 92919001391241) (lf 92919001391241)) (lf 1433773) (lf 15906513101) (lf 17114816731)) (node (node (lf 10182836931262867980292) (lf 14362001475) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 106114751783057) (lf 188022797295686) (lf 3277077)) (node (lf 120409073885339) (lf 95509714816837451367415836) (lf 140202833862875) (lf 3375433))) (node (node (node (lf 4630683653) (lf 123154966773776) (lf 4630683653) (lf 4630683653)) (lf 11342749829) (lf 6912925767) (lf 1925347)) (node (node (lf 774704907479523460) (lf 16912769148) (lf 774704907479523460) (lf 774704907479523460)) (lf 90673421238059478307602444) (lf 7449862223) (lf 1153060609606910172)) (node (node (lf 12147925125) (lf 126458199326806) (lf 12147925125) (lf 12147925125)) (lf 1482805) (lf 123159866687640) (lf 3227943)) (node (lf 121506572230797) (lf 139100905906333) (lf 1843297) (lf 3490135))) (node (node (node (lf 4764803079) (lf 123155503644696) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 5436399625) (lf 8523735087)) (node (node (lf 927837190414786694) (lf 100067638165556) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228243495) (lf 6510223439) (lf 1153061709118554302)) (node (node (lf 14429659287) (lf 139653412798566) (lf 14429659287) (lf 14429659287)) (lf 105015642742935) (lf 53332555702301) (lf 3178801)) (node (lf 14966546583) (lf 12953575607) (lf 9445746397715736690848) (lf 3539297))) (node (node (node (lf 22541666164743) (lf 123155772080156) (lf 22541666164743) (lf 22541666164743)) (lf 10920940888539839889416) (lf 1925325) (lf 1657385142991847472)) (node (node (lf 10403094675) (lf 123157516910646) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715618958) (lf 1728659) (lf 3252619)) (node (lf 1261021641035644936) (lf 16845856923) (lf 16980353229) (lf 3350935)) (node (lf 15100813457) (lf 175926223028284) (lf 1612349146718330950) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (lf 1351717) (lf 1630403) (lf 7047274537)) (node (node (lf 756688309946753156) (lf 14362632278) (lf 756688309946753156) (lf 756688309946753156)) (lf 1532079) (lf 13758931085) (lf 2072701)) (node (node (lf 99516339626131) (lf 15435874371) (lf 99516339626131) (lf 99516339626131)) (lf 106114751733905) (lf 122610110881991) (lf 3424537)) (node (lf 981886983818403986) (lf 103916399665309) (lf 15101321431) (lf 3490121))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 56630687883271) (lf 8389500973)) (node (node (lf 1171471) (lf 100066832859176) (lf 1171471) (lf 1171471)) (lf 15906250925) (lf 16040730831) (lf 1153060608667254972)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 103915996995733) (lf 16846135515) (lf 3424553)) (node (lf 121508719763613) (lf 35738356244535) (lf 1585320401457348688) (lf 3293533))) (node (node (node (lf 9597689991) (lf 10201530392) (lf 9597689991) (lf 9597689991)) (lf 127004935774343) (lf 1477237857080344584) (lf 110621361574202983892762670)) (node (node (lf 10035389090457605734408) (lf 117659824472116) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 7449600047) (lf 794705) (lf 141304359002337)) (node (node (lf 12282159251) (lf 16913358972) (lf 12282159251) (lf 12282159251)) (lf 104465886920854) (lf 12839492372788972978204) (lf 3391797)) (node (lf 999903581619568790) (lf 17114341567) (lf 15235326117) (lf 3506535))) (node (node (node (lf 1677795333) (lf 10469965852) (lf 1677795333) (lf 1677795333)) (lf 92919941079177) (lf 1794243) (lf 2056371)) (node (node (lf 14161207443) (lf 12214796342) (lf 14161207443) (lf 14161207443)) (lf 4362477615) (lf 14161584277) (lf 3350935)) (node (lf 720660063086346376) (lf 35738222026781) (lf 9298167940976811278492) (lf 3473729)) (node (lf 123705863938201) (lf 106115691421857) (lf 131407277777095) (lf 3375481)))) (node (node (node (node (lf 873787397950718084) (lf 10939924496) (lf 873787397950718084) (lf 873787397950718084)) (lf 10773096719422698307588) (lf 5167947781) (lf 8121032745)) (node (node (lf 86321394720901) (lf 15436374118) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064430754) (lf 8707854109071898083468) (lf 141304224768237)) (node (node (lf 99516339658901) (lf 1925315) (lf 99516339658901) (lf 99516339658901)) (lf 864788446778294416) (lf 999917878962176150) (lf 3293467)) (node (lf 51131384569869) (lf 106115557138589) (lf 140202699612375) (lf 3244363))) (node (node (node (lf 13221601413) (lf 10939990040) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 127007486173319) (lf 15906480301)) (node (node (lf 113809185431687) (lf 117659019165736) (lf 113809185431687) (lf 113809185431687)) (lf 12684992653) (lf 13893165199) (lf 210015244632126)) (node (node (lf 47832446984211) (lf 15772418144) (lf 47832446984211) (lf 47832446984211)) (lf 846776247694688404) (lf 14698569883) (lf 3162411)) (node (lf 8117414157133615939724) (lf 69823350956079) (lf 141302345490649) (lf 3277151))) (node (node (node (lf 11208351879) (lf 10940022812) (lf 11208351879) (lf 11208351879)) (lf 127005875298439) (lf 630851) (lf 140203773255855)) (node (node (lf 7674638247921714299016) (lf 15772057652) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702671) (lf 123709085573265) (lf 141304291885280)) (node (node (lf 14429642887) (lf 17046683768) (lf 14429642887) (lf 14429642887)) (lf 4228341787) (lf 16980353243) (lf 3359031)) (node (lf 10805813401) (lf 12819292335) (lf 15906414757) (lf 3211631))) (node (node (node (lf 2751602697) (lf 11275624488) (lf 2751602697) (lf 2751602697)) (lf 792726454291169416) (lf 5436448837) (lf 137454121795762)) (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (lf 4362477613) (lf 14832672917) (lf 3547567)) (node (lf 972865490711134344) (lf 35738221977629) (lf 53332690001999) (lf 3178821)) (node (lf 106113677861009) (lf 106115557105825) (lf 131407143297191) (lf 3506553)))) (node (node (node (node (lf 2483101701) (lf 105562780467216) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 1613957) (lf 893035)) (node (node (lf 112710479126669) (lf 1925283) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 7449747535) (lf 141304224653533)) (node (node (lf 12147957909) (lf 16913031292) (lf 12147957909) (lf 12147957909)) (lf 12550856883) (lf 15101272279) (lf 3178789)) (node (lf 10478164998020038606860) (lf 139101174472861) (lf 14967038159) (lf 3359055))) (node (node (node (lf 7231862348606289805445) (lf 105563317338136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88858040197222780681601030) (lf 1035941177349128326) (lf 8523735143)) (node (node (lf 11745222791) (lf 15771959336) (lf 11745222791) (lf 11745222791)) (lf 1433647) (lf 8781650092566125265038) (lf 141304358985919)) (node (node (lf 100615582834835) (lf 15435915366) (lf 100615582834835) (lf 100615582834835)) (lf 170428463505446) (lf 68725987057755) (lf 3309867)) (node (lf 12819112087) (lf 106115691405495) (lf 9445746397716005191888) (lf 3440993))) (node (node (node (lf 13356032135) (lf 105563585773596) (lf 13356032135) (lf 13356032135)) (lf 1384489) (lf 12175328519692063703106) (lf 7315529777)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 123159329751184) (lf 3162371)) (node (lf 1253401) (lf 16845873339) (lf 16980386013) (lf 3391803)) (node (lf 10805780625) (lf 9371810785588751548590) (lf 129757540286628) (lf 3375473))) (node (node (node (lf 92919001325703) (lf 12215148598) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915957384) (lf 7315497029) (lf 25233924200)) (node (node (lf 15944596496389) (lf 15772155968) (lf 15944596496389) (lf 15944596496389)) (lf 4362477585) (lf 120960373522580) (lf 3293455)) (node (lf 10537361555) (lf 68723839311901) (lf 69825364418639) (lf 3211591)) (node (lf 8265006124671490523280) (lf 1153027620231151776) (lf 1071984270166769830) (lf 3375485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ba4adc4270a0d 0xdac1bb86ad0ad6 0x1c3c3f987be92bb 0x258618c834a92bf) (w 0x258e09082230671 0xf0e1e183cd052d 0x164c0e9805d097d 0x14324b2c2d505b2)) (q (w 0x5a438586f90f42 0x25a624780a892cf 0x14524b5c3970665 0x20243d0496d8b3a) (w 0x17aa4b8c78712df 0x1bce3d286f30f9a 0x1c2c4b9c8090ead 0x200c40049758682))) (q (q (w 0xeec118833e9003 0x1cec10b828512ef 0x1b9437086e70e3e 0x17ea4bcc0030dbe) (w 0x4d40b2497b8ce6 0x25fe31f86b692fb 0x19d42778225066d 0x260e33686c49303)) (q (w 0x14244c2c96f0e15 0x262603a8169130f 0x1e8c378880b0d71 0x164c2c484728de3) (w 0x263633684fa9317 0x1a04353498f8d4e 0x264e0a385169323 0x5a4cac809100d)))) (q (q (q (w 0x63a4cbc13d0286 0x240a4ccc321063e 0x5da4cdc93b03d2 0xf2c14b499d83c6) (w 0x7840bb499f8782 0x1c6640187189343 0x268e34086d10d55 0x24024d2c11f09f5)) (q (w 0x1daa4d3c93903d2 0x1ff43ca49a99006 0x26b61e781ca9357 0x268a4d7c6810d55) (w 0x214442989b18732 0x20243dd49b3907e 0x26de2d88807136b 0x1b3c34083a30d55))) (q (q (w 0x26ee2d085169373 0x26f646788dd09c6 0x24024dfc6050ccd 0x27064aa89570da2) (w 0xd2a4e1c3db069d 0x26d43d049c587b6 0x17f24e3c507136b 0x1f143e149c9849a)) (q (w 0x16c44e6c7711397 0x26a64d4874e939f 0x20324d6c1e11359 0x1a0435449d18dea) (w 0x27561da86b893a7 0x26ba4ebc8090ed1 0x25cc3b449af8d9e 0x276e1f4833f13b3))))) (q (q (q (q (w 0x216a4eec1d70395 0xc2414b49df823e 0xb34164833e93c3 0x278e0eb81cc8593) (w 0x279629e862b0d59 0x1f244f3c8090fbd 0x27ae08f88c693d3 0x1aa24f6c11f11b1)) (q (w 0x1bd438d49ef8cde 0x27c608f88dc8e37 0x16c24f9c2250661 0x1ee43cd49f58f76) (w 0x27de142845f0e7e 0x27e6089831d0665 0xce2252c4a50a0d 0xe6435549fb843a))) (q (q (w 0x7841e7840293fb 0xa14377874093ff 0x280627184fa8e83 0xf1c501c24b069d) (w 0x8741e183fc940b 0xe943554a078732 0x282e34282969413 0x264a506c3ad07d1)) (q (w 0x4644ef49938b42 0x283e2b584fa93bf 0xfa2508c3190665 0xa5a509c5b1139a) (w 0x200c3a74a158552 0x228c48d8016942f 0x28660bf80169237 0xa5a50dc245069d)))) (q (q (q (w 0x275c40343d387a6 0x23440fd88c893af 0x81c104827c943b 0x1fc63f987f0943f) (w 0x20243e44a218eda 0x288e33a834c8f93 0xa12512c6830a75 0x157c4d7473f8e7e)) (q (w 0x78c2ca85c6944f 0x201e4f388069453 0x25fa4f3c5651411 0x1e842844a2b93ae) (w 0x28b63dd87a18df2 0x24244cb4a2f8b62 0x21fa4cbc147111e 0x28c6104820b069a))) (q (q (w 0xf9a519c579145d 0x18ac2ed4a3593b2 0x28e620f84fc946f 0x13e24edc3b513b5) (w 0xed419f4a3b8836 0xed451a833e947b 0x1cbc3f9876c946b 0x12cc29a85a4947f)) (q (w 0x19da520c1d30396 0x159c51d4a438d16 0x117c4d587d6948b 0x292610785da948f) (w 0x1e8a525c37f07d5 0x293640587a38fe6 0x1fcc3c54a4f8a0e 0x1144529c7bf14a3)))))) (q (q (q (q (q (w 0x1b1252bc5b114ab 0x1fb43724a598d02 0x27d252dc0030e76 0x1ddc20c49f5899e) (w 0x297622f87930dc2 0x17642ee82b50c75 0x1a8427a833894bf 0x298611285db0bba)) (q (w 0x13fa531c3a3052d 0xcd419c86750d46 0x1cbe3f9872e94cb 0xe445314a678fc6) (w 0x29a6014826694c7 0x1be637c87570685 0x141a535c3190669 0x156c29d4a6d8af2))) (q (q (w 0x18cc2ed4a6f8306 0x29ce114833094e3 0xe4e1c983a7052d 0xf7a53ac2250bb5) (w 0x29de0e981cd06c2 0x3d2376c6ef0dd9 0xac414b46ef863a 0x258419a833307a2)) (q (w 0xc7c33b4a798632 0x1a2e274868b14f7 0x1ae253ec7c50f4d 0x2a061a58a7f875a) (w 0x16c2541c31f052d 0x27341f34a85899e 0x271e4e385ac950f 0xd0a544c4cf0b65)))) (q (q (q (w 0x1bd63d386f50eb6 0x2182545c689052d 0x1e3a546c82103b2 0x2a463998a8f8f8a) (w 0x133c549c26908a2 0x28d254ac2fb0c2a 0x1bdc38a4a9786fe 0x267a54cc16b0e2b)) (q (w 0x76c20284030736 0x2a7609581689537 0xa54fc4d50b61 0xff2372c6e70dca) (w 0x73a373c2db05a6 0x1cc0b44aa18302 0x290e2748a429547 0xd2a552c12b02c9))) (q (q (w 0x2a9e10482531506 0x1cd2554c3190661 0x1bdc3ae47358dee 0xa5a555c33f0ebb) (w 0x18542284aad8492 0x2ac603c8aaf899e 0xa123aac6f70ea9 0x8a45544a5b94b6)) (q (w 0x2ad652985b29567 0xa1255bc4cf0895 0xeb4366473b8e76 0x2aee03c844e9573) (w 0xa5a3cbc79708bd 0xe3c14b4abd8712 0x1f9c3f24abf8742 0x19a4560c7c10fcb))))) (q (q (q (q (w 0x60c29d4ac38b66 0x2b1e343859b158b 0x1d3e3a788030e19 0x1dcc33486f70fd5) (w 0x2b2615883328def 0x1c443c6c7e70f19 0x3c607883249597 0x6e2566cacb02d5)) (q (w 0x18d43564acf812e 0x2b4e3b683e895a3 0x2b5603c80751031 0x2b5e03c8acd155d) (w 0x2b660b5895f0b65 0xa56dc6350bb5 0x73a36fc6e10dbe 0x1bd428546e182fe))) (q (q (w 0x1cc63f3873095bb 0x26142854adf8e22 0x1ad2570c13512fa 0x14323d3c7a713a2) (w 0x18a454549d18256 0x2b8e09881689517 0x11ca572c1e507f5 0x1fcc3874ae78306)) (q (w 0x594574c76d0e1f 0x592576c3e915d7 0x1a043634aef81ee 0x2bce15c83a895e3) (w 0x13ea57ac06f02d5 0x145a57bc0f70a7a 0x19742d84af989c6 0x2bf620f85dc95f7)))) (q (q (q (w 0x5a257fc07902d1 0x2c0e1f58b0195d2 0x1b32582c12b0a15 0x15c428b4b0787b6) (w 0x2c2e0bf81b49613 0x176a21ec40f0879 0x25c50c4b0d84da 0x13d427881b9036a)) (q (w 0x14344da85b09433 0x2c3e5658168936b 0x1402588c41f09fd 0x4ac0e94b13883e) (w 0x22dc2bc88c4962b 0x139c1908676962f 0x2c6e0bf80f49633 0x139c1908b1d8222))) (q (q (w 0x2c861ea86cc963f 0x2c8e46f824d1161 0x16ca54cca990f8d 0x133c4da49cd939a) (w 0x2c9e04080d4964b 0x136a594c12b02dd 0x2cae06d80d30912 0x1d5e3ab88090e59)) (q (w 0x6d2596c4e7141d 0xd9433b4b2f8306 0x26ac3d9436786ce 0x2c824d5c58308be) (w 0x1dc41f54b218d12 0x1f0e2d987c30f8a 0x2af2598c2f907d5 0xac41d54abd872a))))))) (q (q (q (q (q (q (w 0x2cd611583349667 0x2b9a59bc073104d 0x262c0e981cf096e 0x12342ed4ae7881e) (w 0x10542804b398bba 0x2cf625585c09677 0x9a259fc62b0cc5 0x2bac1f54a6794ce)) (q (w 0x2d0627184fc95d7 0x9a45a1cadf02d5 0x9a25a2c0790c2a 0x2d2630a8b4780f2) (w 0x100c1ff83071579 0x101418683c29697 0xaa41984b4d87fe 0x2d3e15786a90cde))) (q (q (w 0x7425a8c4d308a1 0x2e406d4b53818a 0x2d5e31f86b496ab 0x202a5acc8070ccd) (w 0x2740dc4b5b8fe6 0x2d7e329829696bb 0xffc16c82ab0625 0x162c28a4b618806)) (q (w 0x13a42c2851496c7 0x2d9e0a9891a96cb 0x2da620282a90671 0x2dae1cc894f1579) (w 0xa5a5b6c7c50f9d 0x177a1cdc38b0736 0x134c40d4b6f882a 0x1e3e5b6878e96e3)))) (q (q (q (w 0x58e2288acb02c5 0x2b2e02e805f0699 0x6e25b6c4b50cb5 0x172c2fd42b38566) (w 0x2dd63f987e296e7 0xcd25bbc05302ed 0x2de608d8179005e 0x1f2a5bdc63d0bd9)) (q (w 0x235c4c54b5b96b6 0x1f9c3e6498b919a 0x28c60a68a308f9b 0x18025bec5d509f9) (w 0xb40b94b7f8842 0xd6c5994b8182ee 0xce2599c3350666 0x2dd43c54b83822e))) (q (q (w 0x134c22986690f17 0xb4c2014b7580ee 0xe5455e899f170b 0x1014186899e970f) (w 0x2e41734b8987fe 0x2af45c3899f060e 0xd225c3cb89072a 0x25bc3f74b8b84a6)) (q (w 0xa5a5c7c509171b 0x6041b44b91877e 0x2e561e483489727 0xce25cbc51f15f1) (w 0x6d25ccc02d005e 0x18ac2ef4b9b8302 0x188c354894e973b 0xb5450a4b9f8c52))))) (q (q (q (q (w 0x2e8602a85fc942b 0xccc19c831b1429 0x47c27e4ba3880a 0x2e9e3398330974b) (w 0x114a5d4c41508a5 0x19cc19a4bab89a6 0x2ebe2718ba4975b 0x17225d8c2d90d8d)) (q (w 0x12540564bb3890e 0x1bb63768002976b 0xd225dbc07708a5 0x20c25c2c3c5170a) (w 0x109c2f64bb985fa 0x2ef605c81d29777 0xeaa1e9c3d907a5 0xb7c1a44bbf851e))) (q (q (w 0x1a041ec86c71783 0x258416d834c87b3 0x275c35d4bc38632 0x199c3c5845093af) (w 0xcd25e2c4d30c7e 0x163428b4ac99592 0x8bc1d6834e978f 0x2f2e31f86629793)) (q (w 0x2cd25e6c63d0d99 0x1dd43b94bcf8236 0xd3c16e81d28ee7 0xb4c1a74bd187ae) (w 0x2f561e9896097a7 0xc425ebc0350371 0x2f0c53c4bd98552 0xad615a86ae94f3)))) (q (q (q (w 0x25825edc2fd1021 0xf645314bdd8792 0xbf44174bdf8632 0x7a44cf840297c3) (w 0x2f9602d834897c7 0x20423e5c7f30f95 0xcec51847f389a6 0x2f9e2af84fa9463)) (q (w 0x2fa61ce838d052d 0x17e25f5c6011285 0x2f4c2014bed8b96 0xc427e4bd3878a) (w 0x2fc61e3834e97df 0xcd25f9ca2107d1 0x14044c786750bae 0x47c292855f134a))) (q (q (w 0x2fde3b983e897eb 0x2fe618c81451389 0x1a9c5fdc66b0bbd 0xa5c1ea86c897fb) (w 0x188c3544bff9516 0xffc1998ba30cde 0xdc4b44ba38732 0xc96105832492d3)) (q (w 0x1962346c6290d19 0x103c21d46598c4a 0x10fe207843e8877 0x97212cc20904b1) (w 0x82412d425d8412 0x1106207844084b7 0x18ea32dc6250cb5 0x81c116463b8c46)))))) (q (q (q (q (q (w 0x3c61b280f0845b 0x28521b2c521175d 0x18945b64a15840e 0x25ae08b896a96db) (w 0x8fa318c61f0c61 0x814121423f840a 0x90610282408487 0x10c220cc4090831)) (q (w 0x188432744318816 0x85e10182168c9f 0x86210dc2030435 0x55450242198406) (w 0x2d3e1d18b4e940b 0x2e22573c1dd15cd 0x15fc2524b8983ca 0x2dd617e8b74894b))) (q (q (w 0x25925c3c1e5170d 0x81c50342d785ae 0x281e2068a1892cb 0x25e250cc6071789) (w 0x1bac00149798406 0x1b8e37180028dd7 0xa12001c6e90005 0x1ce414246e98e6e)) (q (w 0xa1639e82848e6f 0xb42153c743054d 0x1d7c1ac42d18e8a 0x1ce63c9845e86b3) (w 0x117a39ec79508bd 0x1e6c22f47438f32 0x117e3ce845e8e8b 0x12a6404879f0951)))) (q (q (q (w 0xd62153c803054d 0x1f9c38043599006 0xb463f382d08e03 0x1c72389c7c50e25) (w 0x1dd4381471d8eea 0x1ba63fd86e88e07 0x1b8a39cc7fb0e71 0x1ff439b46e38ffa)) (q (w 0x1cf63fe873c8e6f 0x1c82382c7ed0e09 0x1fb439347218fda 0x1d7e3f687788e4f) (w 0x1f623bac7ed0f01 0x1f6c00147798fb6 0xa163ed82848007 0x1bf23a1c7db0e85))) (q (q (w 0x1ee437f46fd8f72 0x1c5e3dc87168dff 0x1e0a3bdc7b90ef5 0x1ee43d747818f72) (w 0x1bae3dc86ea8f07 0x1d923a2c7b90e89 0x1d9c39547658ece 0x1d9e48b80168e57)) (q (w 0x5a234c469002d 0x103400b44118822 0x1e4e4438016881b 0x5a3cac915002d) (w 0x103c00b4407880e 0x104e2098016881f 0x5a231c463002d 0x22d400b446f88de))))) (q (q (q (q (w 0x1e6e47a80168f33 0x5a3cec91f002d 0x242400b479f9246 0x1ee647180168f5f) (w 0x5a3e2c911002d 0x243400b47d99086 0x1f9e46680168fb7 0x5a3f6c823002d)) (q (w 0x54239401790c6 0x1fee4458472802b 0x11ca005c00b08e5 0x227c3fd40118022) (w 0x1d9e44f876688e7 0x1e4a078c20b01e1 0x22743ca47938402 0x101e44484068f2b))) (q (q (w 0x1e62209c20d0825 0x220c3cd479990ee 0x1e76453879c8f37 0x1eba3cfc8ab0f3d) (w 0x21fc3dc47af911e 0x1f1644b87c48f73 0x1f6a3ecc8370fb1 0x21ec3f347db9126)) (q (w 0x1fb640b87ec8fcf 0xd3a00bc857002d 0x18545ba47fb954e 0x200e0ec8a068ffb) (w 0x2c00880151235 0x4fc48d48099296 0x1d741a048178292 0x16440084823901e)))) (q (q (q (w 0xae435548438b0e 0x2b241d5833290c7 0xcd2443c66f0d12 0xd2a445c225063a) (w 0x28841f348b587a6 0x238e21388d2919b 0xcd247ac63f11a5 0x243618c89098446)) (q (w 0x2694488c4e70819 0x18ac4ae49158a02 0xc1c1868b90922f 0x100a48fc40507fe) (w 0x2fa41838923878a 0x18f435b491f923e 0x34a503c66b0c02 0xcc2553c2d505c2))) (q (q (w 0x133c2294b758072 0x2ad655a84529723 0x282a5d7c5710a39 0x282e35786ab055e) (w 0x296e119823914b5 0x198a5e2c6810d91 0xc1c14b4c018c7a 0x4b4372430d861a)) (q (w 0x30161d683fa9807 0x117a603c5750d71 0x1ab2604c4c7099a 0x3fc0b54c0b8cde) (w 0x16cc4f28668981b 0x303e18d8b9293cb 0x30460b4833d04d1 0x304e33386b30b61)))))))) (q (q (q (q (q (q (q (w 0x198a60ac2fb07d5 0x99260bc61f0c42 0x29ba60cc2050406 0x29be341859909d2) (w 0x306e275815101e9 0x3076087817f063a 0x228c4a5830d1059 0x1cd438a8c10983f)) (q (w 0x1f1c3f58c129823 0x4ec00187089827 0x1d143e986308277 0x308609683408e13) (w 0x564611c3c70695 0x1fd2613c319184b 0x15d42d64c298e62 0x30b62d08bc49857))) (q (q (w 0x30be1e383cf11e5 0x1aaa618c5971011 0xa143b04c338d0a 0x2cc0e94387870e) (w 0x16841e78bc4986b 0x1c1a61cc6d1186f 0x150461540038006 0x123e24780ac8e0f)) (q (w 0x30ae40f81d910bd 0x13ea61dc2370bd5 0x1aaa61ec56b024a 0x155c4044c3f8922) (w 0x1a044e986ab0922 0x167c2cc88089883 0x311607c86ea9887 0x2c00880150f35)))) (q (q (q (w 0x312604b80dc988f 0x1e7a625c2350685 0x31364a9800b0022 0x1982627c6d11789) (w 0x18fc2f34c518c56 0x2cc04e80d298a7 0x187c310866098ab 0x3166253866098af)) (q (w 0x1ae2601c1311805 0xeb42004c5b932a 0x5440ab891a98bb 0x2d9e0ad8b6698bf) (w 0x318616182c50d6d 0x5aa631c6d113a5 0xf6c5e24c6581ee 0x189416f8a6298cf))) (q (q (w 0x54c3ce4c698412 0xc0834c6b82b6 0x31b602585ea8007 0x31be25084a70bcd) (w 0x31c61cc839710e1 0x31b2639c3991421 0x1c543fc4c6d8092 0x31de2d0895898eb)) (q (w 0xcda63cc07904cd 0x130c3cb4c7b94c6 0x31fe1cc8aa898fb 0x1b943d680f90a9d) (w 0x1aaa640c7970e86 0xe64641c3370cde 0x321e1d886b8990b 0x5a463acc750cfd))))) (q (q (q (q (w 0x322e27184fe9913 0x1ad2646c07908a1 0x323e2bd85b1093e 0xa648c3b107cd) (w 0xf42064c9381c2 0x325e03c816a992b 0x2b8a64cc4d108a5 0x1b743644ae380ce)) (q (w 0x327620a8c8a9937 0x19fa64fc1270f39 0x9aa650c7310fea 0x32960b58ca395be) (w 0x2daa653ca8f0fed 0x32725b5c399114e 0x95c1a84ca981ee 0x138c09284fe9957))) (q (q (w 0x32561038c94995b 0xfac510ca210cfd 0x32c60ac8350995f 0x311a659c05f0a39) (w 0x15ec35c4c4791fe 0x13f4245856e996b 0x32e61178350996f 0x324265dc95f02d1)) (q (w 0xbc439f4c9186e2 0xe9419c4cbd85d6 0x443d74cbf824a 0x330649580150016) (w 0x16c4661ca5308a5 0x1d8e3b183bc998b 0xecc1f48a3f04d1 0x331e33586cc947f)))) (q (q (q (w 0xf9a664cb670a2d 0x138c28e4ccb8ee6 0x295652a85b2999b 0x322a667c22f04cd) (w 0x1f1c20a871518ca 0x33462d88cc518cb 0xf9a669cc8713ed 0x5aa66ac70f0eda)) (q (w 0x275c1f44cd795d2 0x15b42ad880893af 0x336634286ac8ab7 0x336e62f8c430a35) (w 0x114a66ec9730681 0x333a66fc7110f1a 0x8dc1334ce1841e 0x339623a880899c7))) (q (q (w 0x113a673c63d0d69 0xe944364ce9882a 0x15ec2ba874499d7 0x15ec2ba879699db) (w 0x160e295858299df 0x31364a980151899 0x9a456fcadf02d1 0x1dcc60883e899e3)) (q (w 0x33ce17d85b10f8e 0x136a67ac4b50d99 0xb8c55e4cf78956 0x7945c48b871696) (w 0x33e62a485ac970f 0x33ee10582070661 0x10c267ec66f0669 0x108428e477f8efe)))))) (q (q (q (q (q (w 0x16c2680c12b19ff 0x34160b58d0392be 0x16aa683c4390a31 0x49c00b4cc39986) (w 0xe5c19c4017824a 0x342e66e87689a13 0x5a686c113081d 0xed466e40178226)) (q (w 0x17e416f82589a1f 0x1c3c5694d118bfa 0x344e35e867695a7 0x19625bacb750665) (w 0x2f1452c8d1585c6 0x28ae51583e89a2f 0x104268cc52f0d19 0x27c0dc4d1b89d6))) (q (q (w 0x347e1ee86c69a3b 0x298a5c5c3d71715 0x2cc0694d219786 0x13de27b83369a47) (w 0x16c264cc0751931 0x3496261844b0942 0x1b32693c06902d1 0x31bc2d84d298b42)) (q (w 0x34ae031827a98df 0x34b61d9823b067d 0x1bac601823d0685 0x179a697c73f0e76) (w 0x126e637849f0936 0x127e06d802b01b1 0x1452637c2450691 0x12d421f4d318b2e)))) (q (q (q (w 0x144c21e4d338bde 0x16aa289c05d0966 0x272c3fb4d35899e 0x34e609c82409a6f) (w 0x36406d802b0159 0x34ee095834e8057 0xe545b44d3d845e 0x141a5b4c6d30786)) (q (w 0x157c2804d3f8ae2 0x350e3f286609a83 0x178250cc4271431 0x14c5d04d458c56) (w 0xd3402981749743 0x28b651685ac9a8f 0x2bc26a4cd370b61 0x2040bc4d4b8da2))) (q (q (w 0x353e4b7895a9a9b 0x35460a68a230a31 0x5da6a9c4d50cd1 0x355603d81df0286) (w 0x355e32084250bcd 0x35663338ac10b65 0x5e26a1cd430f81 0x2cd26adc17300a2)) (q (w 0x139427f4d5d8632 0x27a64f485ec9abf 0xce26b0c67b1159 0x175c27f4d638452) (w 0x19bc33a86ad1acb 0x5ba6b4c3331acf 0x2f026b5c1150102 0x5543cc4bc185c6))))) (q (q (q (q (w 0x49c59a4d6d829e 0x14626b8c3191adf 0x44c3cc4d7389c6 0x2f944b04d75824e) (w 0x2d6c2f44be58632 0x17c425c865896b7 0xf246a58bc507b2 0x16c12d45f1972a)) (q (w 0x35de117834e972b 0xe2e1c5830d1535 0x2a6e1cf856b1345 0xd24072805b0f31) (w 0xabc1fe4d798696 0x108c25284a89af7 0x1982252c96f0c8a 0xe2c5c444a9900e))) (q (q (w 0x201e1ca8a728717 0x29ce0f2830d07f5 0x28026bec0751431 0x1d45d54d7f8a3e) (w 0x360e4b7850a9b03 0x1aba6c2c78708a1 0x15c42844d878abe 0x247e0fe891e9b13)) (q (w 0xd326c5c15b1ae5 0x71c0d94d8d82aa 0x81419f41c78382 0x364609a850a9b1f) (w 0x13ea6c9c5cb0ced 0x325201dc4f90076 0x365619c8333063a 0x365e092839709fe)))) (q (q (q (w 0x36662bc83b50de1 0x74a6cdc1e30b85 0x367e3658d9d85ca 0x24724d2c5251349) (w 0x19ec4654da18cf2 0x102c3088ab69b47 0x36963fb8a8f0812 0x36946d3c6110cfd)) (q (w 0x2e365c6867e9b4b 0x36ae3088da99b22 0x74a6d6c6810d99 0x89419c4daf818a) (w 0x138c29089929b63 0x36966d2890a9327 0x142a59ec58b1679 0x329c2274db38816))) (q (q (w 0x36de2c886ca9b6b 0x10242058617089d 0x36ee1cf86ae9b73 0x1aaa6dec1e102e5) (w 0x329c33f4dbf873e 0x36e603c86171b72 0x34426d7c5931b5d 0x16543654d118866)) (q (w 0x370e2b586ac9b83 0x37163f7896f1b21 0xe743544dc7920e 0x279a6e4c6350d02) (w 0x1fbc6d34dcb8d02 0x36ae2058daa9b9b 0x241c2c7851f0a2d 0x107c6a04dcf9b56))))))) (q (q (q (q (q (q (w 0x374e31986ac9ba3 0x5926eac77307d5 0x7841ff4985930a 0x145c25985189baf) (w 0x376e0fd81729bb3 0x5ba4c2c9850a15 0x13f26eec1df010e 0x13ea6efc4fb0916)) (q (w 0x10cc4b64cb7996e 0x378e68583e69bc3 0x17126f2c2f907d1 0xed44bf4de783ea) (w 0x37ae2ae85009bd3 0x37b63e78a7d1b21 0x37be28a805d0a2d 0x37c60ab84350a35))) (q (q (w 0x14626f9c1570a39 0x18f42ff4df580b6 0x13042b885be9bef 0x37ee03a81689bf3) (w 0x34563628d150d91 0x27526fec23715b9 0x2bc0e94dff8af2 0x10d428e4e01875a)) (q (w 0x381608c8a0e9c07 0xfea703c4e30a42 0x19b43554e09933e 0x383629e85ac9c17) (w 0x1aba707c7ef0cfd 0x7ec2e14bb39766 0xe5c0da4e118daa 0x16542e24e1383ea)))) (q (q (q (w 0x147c6d589069c2b 0x14944204dab91c2 0x78c4204dab9b56 0x18ea70bc40b1b22) (w 0x172c2ee4e198576 0x38762c28a249c37 0x2f9c2718dc70cfd 0x23843088dab0816)) (q (w 0x1b544fe4dc79b42 0x4ac03181709c3f 0x2a3c70b8db3089e 0x19fc3f787f712de) (w 0x102c5f384e3120e 0x21046d086110812 0x36866d588e11b8e 0x138c0b2812b1b9d))) (q (q (w 0x1c544b78d91120e 0x210433f87f90fde 0x3dc308840b023e 0xf92470c8e11b42) (w 0x1a1c29d4da1876a 0x12bc3654dab8b0e 0x23846d14db3895a 0x368e6f7840e91c3)) (q (w 0x13e46e3c66d0d4d 0xd026e7c483090e 0x388609a8e17876a 0x37ba711c2b90c75) (w 0x29443b64e2589d2 0x238647089189c4f 0x1992714c2fb0ccd 0xed435b4e2b8fca))))) (q (q (q (q (w 0x38be4db86ba9c5b 0x19fa718c12b0681 0x23846d24e338c06 0x15c42d848e19232) (w 0x38d61bb8cae9b4b 0x145271bc4b50d89 0x2b4414b4e39887e 0x14845004e3b94c6)) (q (w 0x13a428b4a01823e 0x38fe1bb83e69c7b 0x37526a3c1491a8d 0x34841994dd585f6) (w 0x24744658319023e 0x244c44486790cf6 0x3572690c91911c2 0x19ec4658d5d823a))) (q (q (w 0x52409f840711c2 0x348648c88e11a42 0x39062b884c10b89 0x13e2721c3c9069d) (w 0x1b3c4c84e458abe 0xd32724c55f1c8f 0x47c19a4e4b849a 0x14c02a8d509c9b)) (q (w 0x2fde1d68bf69aa3 0x2c126bdcd7b13a5 0x42c19a4b0592de 0x16343624e4f844a) (w 0x394e39382429ca3 0xd3272ac3db06a1 0x6241b44e578632 0x34846dc88409cb3)))) (q (q (q (w 0x396e1128a6a9b73 0x303a72ec4f50bb9 0x10e468d4c0f87aa 0x196a68dc51b0a2e) (w 0xc6c1984e5f85b2 0xc0c4f04e61844a 0x1204295845e93c3 0xee41dd89f69cc7)) (q (w 0xf601e822c9ccb 0x179c2f582cb047d 0x39a62e589c89ccf 0x33626abc6071aad) (w 0x1f6266cc2970726 0x21340058011002a 0x139c08986ee9cd7 0x15542748e1c9cdb))) (q (q (w 0xf5c1e88e3a9c3b 0xd861b0818e9c77 0xd02737c3d315e1 0x39ce4b98e71826a) (w 0xae473ac35b052d 0x9da73bc6ab0d4e 0x34c273cc039005a 0xd840e64d3189d2)) (q (w 0x39ee31b85de86c3 0x85a734c6191cd1 0x1bac39081391896 0x1962625c73f0e76) (w 0x142273ec2e5097a 0x21c43a4e7f8af2 0x3a0617f82fb102a 0x292a741c1e302e5)))))) (q (q (q (q (q (w 0x78c0bc4e8585fe 0x3a260aa87929d0f 0x295266accd502c9 0xf146374e8b899e) (w 0x3a3e31f85e89d1b 0x19e44504e91912a 0x80c1028c789d27 0x21d430c8e908407)) (q (w 0x1cd430182050406 0x31e63f787c90ff2 0x31fa484c1271211 0x3a4c4528e91844a) (w 0x9dc03e88149d2b 0x32bc12382e905fe 0x44c1b58a630f26 0x24241128e5b0662))) (q (q (w 0x228418c889b0402 0x220474988a50c06 0x51453c4e959d2a 0x3a5e44d8201023e) (w 0x1b442f84e99906a 0x1cd460c82fb1102 0x180c18c867f0ff2 0x3a5443a8e93114a)) (q (w 0x31e433f45f19142 0x228474c85f11152 0xbf460c45f18c06 0x42c08d87929d2b) (w 0x3a6e48487929d33 0xc641a6824b0226 0x88c016827c9d3b 0x3942f883471d12)))) (q (q (q (w 0xd2402d8e9a805b 0xc6474e80e5005a 0x94c5b9402d9cb6 0x17c663a8164868f) (w 0x21d2101cca10405 0x2dce450802d0c2e 0x2252744c5790d69 0x80c41a4e9b8bd2)) (q (w 0xb443a88a11d2e 0xbec60c402d96e6 0x157c5004b738c26 0xeb42c68bc49d2f) (w 0x81451e8d8f1152 0x1d643e685e89d3b 0x3a8633a83349d3f 0x3732751ce6113c1))) (q (q (w 0x22a451e8dcd92e6 0x2fd436a86cf1102 0xb443e82051142 0x3a964b98e0e97eb) (w 0x22a43088205147a 0x1b5436788a11102 0x2232753c02d10fa 0x81474e8343026a)) (q (w 0x2fd441a8ea71b9a 0x21d274ec02d10fa 0x27f4337820313e6 0x2fd441a8ea70abe) (w 0x80e74e88810732 0xa5c4f0824904f1 0x21d444a82251cc2 0x80431a86130c0a))))) (q (q (q (q (w 0x27ce30183991136 0x80e45086110405 0x2b6a37ac6f50a11 0xeb46164bf58452) (w 0x47c6d84c2d9b1e 0x3a9e6d388a09d3b 0xff2754c6111141 0x2dcc17488810732)) (q (w 0x363c1d687351832 0x228475387f90eba 0x3aae754802d10fa 0x20541238e991bb9) (w 0xba474082ff04ee 0x8041b58a63195e 0x8141a1812b1136 0x3aac43a82251d52))) (q (q (w 0x228475387f90eba 0x21d474e802d10fa 0x3a8c1fe4e819d56 0x21d474088810732) (w 0x1d746c783ad1d56 0x226c1008ea70ff2 0x363a740c02d10fa 0x1aa41d689f31d4a)) (q (w 0xcc44f0866f07fa 0x226c10082251cc2 0xe64450802d10fa 0x3a6617483fc93e7) (w 0x1cd46c78c19075a 0x369c30987f90eba 0x21f41cc89f310ea 0x22324f9c8a1005a)))) (q (q (q (w 0xd0c4548135185a 0x22046e68205147a 0x21f4740883513e6 0x1ab24f9c8a1005a) (w 0x14f43158c2d86d6 0x13542d98669195e 0x17d428e4dcd85fe 0x1f3474745f58cee)) (q (w 0x2b923e6ca3d0eb2 0x3a5460c881505d2 0x79454f881495cb 0x22345308b089833) (w 0xfec09a8c791832 0x47c4f08675106a 0x36c47308331174e 0x4ac5728875044a))) (q (q (w 0x272c6c78343075a 0x1fe43fb875d0e6a 0x1b4445088a90cfe 0x226c10082050732) (w 0x80c448802d10fa 0x17c13b4a6193e6 0x223403185a10a3a 0x19d409a816b0f26)) (q (w 0x20d407b81270226 0x8940ef83390662 0x2dcc40a812b10ea 0x272c3f28dcd0686) (w 0x1a043ae87150e6a 0x1b6c3fc87f70fea 0xb443e82050cfe 0x22044f982031122))))))))) (q (q (q (q (q (q (q (q (w 0x2d6a572c8a114c2 0x363a584c97f0c7e 0xb443e83e913b2 0x133c4f249d985d2) (w 0x1fdc3fa89cb0fca 0x22a434088a10cfe 0xb443e89d9076a 0x298444082031122)) (q (w 0x1b6a4eccae505d2 0x74a4f9c9f30406 0x4d4059888d0b42 0x49c08988350f26) (w 0x20541128339023e 0x37341d6812b10ea 0x1f946c7834316e6 0x1fd43ae87351396))) (q (q (w 0x228433f87f90fee 0x8144ec89f30d02 0x80c448802d10fa 0x3a6a3c9ca611102) (w 0x20d6102863d0ca6 0x141429585471355 0x126c32e85b10b66 0x92444a85e90bd6)) (q (w 0xeb405c883505ce 0x21d440a83e70686 0x1dcc3ae87c91396 0x1fdc17482fb05fe) (w 0x19fc65787f90fde 0x221410286b11142 0x28d4454465d9132 0x298c1d288550cba)))) (q (q (q (w 0x2984440879306d6 0x21f444d8201040a 0x3aa41018891005a 0x18f42b886ca805b) (w 0x80e26786668403 0x816366866d0a39 0x19760958421175d 0x22923c9c5490b65)) (q (w 0x16ca016c02d1d26 0x784704481589a2 0x21561c48e60906b 0x21d62fd84b50879) (w 0x19b427f487d9392 0x22166cc8e7e9103 0xc145aa488d826a 0x157c7058be69123))) (q (q (w 0x12b42e448958a4a 0x226e18f8b929133 0x352a450c67b1141 0x4ac28448a58792) (w 0x276603182669153 0x2f9a2b1c5631765 0x21e24f9c4e30a3e 0x2102016c02d1142)) (q (w 0x125470c48419a42 0x22863688dc890f3 0x398a51ac4851b9d 0x1a044434a618c3e) (w 0x25963688964910f 0x1c2248ac11f1229 0x1b5448f47098c3e 0x12962bf84a4923f))))) (q (q (q (q (w 0x2360468005011d 0x23e18a8287062d 0xc56270846109bd 0x129218bc31d1c9d) (w 0x3fc62244a5898a 0x19b46b244df805a 0x138635586af1906 0x2b9609283a50ad6)) (q (w 0x1aba5b9c6cf14b1 0x44c4454b93891a 0x109c097850a9767 0x261e4c381649833) (w 0x17a2622c355067d 0x109c2f34c79858a 0x359609a81669a43 0x14226c7c6810ced))) (q (q (w 0x1ecc2c04dc9825e 0x109c28545818e7a 0x373e6c187ba8f67 0x63a686c1271a19) (w 0x38260e981d503ae 0x193a705c1370685 0xa6c10d4e198596 0x86e38f821a9c9f)) (q (w 0x5ca6a6c11b1a99 0x5e2731c1410216 0xfa740c52503f6 0xe6420f85df10f2) (w 0x2141118339175a 0x15bc27f4e93823e 0x3a56231846f081a 0x2dac74dc6791295)))) (q (q (q (w 0x9dc18189e11d47 0x82c33a8e9500b6 0x5b418b8225066a 0xe241cc8e93023e) (w 0x3a8c55e4ea7872e 0xfdc13b8247157b 0x19d474a807f02de 0xc5c11283350416)) (q (w 0xe5c1cc8e93023e 0x194c3664ea39d4e 0x3aa62a4886e9d4f 0x3a8e08f8ea31b61) (w 0x278414b824704ed 0x32dc74a847100fe 0xcd41058675063a 0xe641c48397044a))) (q (q (w 0x3a4c08f8e9d072a 0x19e44974e939d46 0x2d7e3128b5e9d2b 0x543f64e9d8c02) (w 0x3a8e41580110016 0x1ab244cc8990b85 0xb2c3334eab8aca 0x147c7224ead8582)) (q (w 0x199c14f87089d5f 0x26dc5ab4eb18cc2 0x2d4e1ee8b52936f 0x342e1da8d0b07c9) (w 0x6d417082b71ce9 0xb860e789e30366 0x278e02880550a35 0x1c2c781511a35)))))) (q (q (q (q (q (w 0x2d6435d4e758026 0x3ace2be86b496b3 0x27da75ac1e70399 0x3ade016857d0afe) (w 0x3ae626c84d70015 0x1a9a75dc6cf18cd 0x19c427f4ebd8c6a 0x16c423c85ac9d7f)) (q (w 0x296e0168a5a9d83 0x1b8a36fc02d0dbd 0xb437646e3805a 0x1b9601686e48ddb) (w 0x1cfa375c02d0dd5 0xb43a0473f805a 0x1cee016873a8e83 0x1cda374c02d0dd1))) (q (q (w 0xb41424737805a 0x4ee016813a850b 0x27da669c02d19a5 0xb465e49f7805a) (w 0xe1e0168386997b 0xa640c02d1901 0xb46494003805a 0x300e0168c029927)) (q (w 0x3992697c02d1a5d 0xb46254e65805a 0x213c290892c805b 0x1bac39482409897) (w 0x1d0e3a187ac9d87 0x27da3d6c6eb0e7d 0x18642fd42f585ea 0x20ba762c5cb049a)))) (q (q (q (w 0x332c4074ec789a2 0x3b262678b589997 0x1f6a765c5790d75 0x24dc00a800b0022) (w 0xfac1d78cbc9d9b 0x12e47354cbd87ce 0x1b446a58bc50a5a 0xe6463189b10922)) (q (w 0x1f8c3f8867e9d9f 0x1fbc3e485e89da3 0xf0a2f4c67f046e 0x20dc4268ecf1142) (w 0x13ac0a985169d9f 0x2e4e2458b929da7 0x3b5613f802f04f1 0x6e276bc66f0d4d))) (q (q (w 0x2ab276cc2bb0572 0x14dc0c74aad8412 0x53457c40f381e6 0xae415784008a6f) (w 0xa1c14783a89db7 0x3b7e21c85fc9dbb 0x15cc3cb4ee1849e 0x9145414ee38aee)) (q (w 0x1b32541c34f116a 0xaec0554ee587a6 0x3b9e09384fe8157 0x1802774c22f16fd) (w 0x19ec4a54eeb849a 0x188c31486a89ddb 0x32347748b489ddf 0x2e7a778c6270c4a))))) (q (q (q (q (w 0x252c1f683f30cf2 0xfce02a843c87db 0x253a5cfc6190bb5 0x17c2fc4ef38cf2) (w 0x2b2c3004ef58bf6 0x189c31282571def 0x19dc07587669df3 0x189c3148b750666)) (q (w 0x37ce21c8df29df7 0x253a77ecaab0ff1 0x19ec46b4eff9d36 0x4fc0a487669e03) (w 0x2dbe1078b6e9e07 0x253c46b83990d51 0x188c31486790cf6 0x8dc1a488ec9e0b))) (q (q (w 0x178c30d4f07845e 0x188c132820f0bb6 0x3c2645f86090c4e 0x176c01e83191e0d) (w 0x189c311828b0c36 0x22fc11b88ed0bc6 0x3c1c30d85d89e0f 0x3c242f186270c46)) (q (w 0x252a783c3ed05d2 0x1cc43fa8f098cfe 0x3c1e45f86091e0e 0x1a9a785c62f13ed) (w 0x3c3631486230abe 0x9a2787c25b0691 0x2e541a54f11846e 0xc647874b958692)))) (q (q (q (w 0x2dac7774f0f97ca 0x3bba789c291129e 0xa444a78b6b0da2 0x253c3688f049ddf) (w 0x26fa78ac94b1d36 0x1b5476684d51da2 0x3a8c17486051e0a 0x119c238846d061e)) (q (w 0x3c1c78a89530c7e 0x112a768c94b129e 0x138c33b4f07884e 0x3c5618c86270c52) (w 0x17fa74dce9b1da1 0xc3c4154ed18842 0x323422888bf00ea 0x2ea278bc94b0c22))) (q (q (w 0x10844e84ba980f2 0x3c5a4e8c60106a2 0x119c1878ea309a6 0x113a78cc47108da) (w 0x188c03c826b16de 0x3c6445f86030c4e 0x189417486010842 0x2a3c3fc87350c4e)) (q (w 0x252c301867f0fee 0x119c23684711cd6 0x22fa5b7ce9b1282 0x2dbc11782711692) (w 0x19fc3fc873505d2 0x11c4735894b0c06 0x17e25b7c46708da 0x3a8c2698f170842))))))) (q (q (q (q (q (q (w 0x2dbc3138625061e 0x184433f87f7151e 0x39ac4a58e9b1282 0x3a8e233846d08e2) (w 0x22fc03c8a4904d5 0x19fc3fc87351d46 0x189c31182e90c22 0x11b42388e6b1296)) (q (w 0x252a233cb6f08ce 0xf42ec4b6f9b4e 0x18444a5403d8bb6 0x3c5e08a816e9d47) (w 0x142278cc41f007d 0x2f3c7814f1b826e 0x3bb446b831912c2 0x141a5e7c3ed08ce))) (q (q (w 0x46c3b34f1d8842 0x1647044f1f8216 0x63a790c00d00ba 0x5bc791c1170216) (w 0x73c0e980c701a2 0x11c423682950522 0x34623381e107da 0x143c5c08e63081d)) (q (w 0x78444f814701a2 0x346236843d08ce 0x34444fceed11ad 0x141c2b88f2081a3) (w 0xa545b787ef12de 0x108423383ed08e2 0x250406884391256 0x1dc41540d19d36)))) (q (q (q (w 0x14c0b7826903ee 0x96430188bf00b6 0x18042fc822f04e2 0xba431382910c4a) (w 0x2f3c0688e9b1282 0x119c77688d7023e 0x3465b787f90e6a 0x2c1a12cc05b16ed)) (q (w 0xfb631286290ae2 0xfa4233cc5b0ed1 0x2dde5f9867e96df 0xa44145c28b0621) (w 0x2ddc4a54b8181a2 0x398e30c8b80979f 0x29d6313862314e9 0x2e0474dc67b11ae))) (q (q (w 0x398e7318b819296 0xeb41da86cd12a5 0x3aba790c6250c52 0x138c01d4eaf89c6) (w 0x18947754f258abe 0x25fc4a04eeb8c4e 0x23fc1da89951cc6 0x5141a74f2781a2)) (q (w 0x3cae2138d829e53 0x254a796ce631282 0x88c3b34d299a52 0xed46944f2f827a) (w 0x34a63128629075a 0x394631286291ca1 0x3cc61b683750e81 0xd424d4c9a907c9))))) (q (q (q (q (w 0x1b1a799c3ad0256 0x2f3a79ac6250c52 0x2e0430188ff05d2 0x1fc47844bcf81a2) (w 0x180c26785b10f7e 0x189431486cd0ae2 0x3c265c08bcf075a 0x3bfa79bc5950d99)) (q (w 0x3ce678489370d9e 0x18a479dc3ad0d8d 0x2e342834f3d8c4a 0x189431486c50ae2) (w 0x2504728892b084e 0x1fe433f4b8d9cc6 0x2e043018b8c9cc7 0x252c78489371e72))) (q (q (w 0x19fc79387ee971b 0x2e344a98b810c06 0x1e41354f099296 0x19ec78a88d69e4f) (w 0x252c7848f3991da 0x3cfe1d68d3a9e13 0xed47968d3b11d9 0x19fc3f78bcf075a)) (q (w 0x34447f894b0c06 0x3c244958b8d12a6 0x17c6fa4b819702 0x188c1388b0c971b) (w 0x10fa138cb810c4e 0x190c4fb4b0d80be 0x2f3e19483ea9703 0xa4413880d10515)))) (q (q (q (w 0x9c64e58a8481a3 0x15e431f8e89101a 0x34ee08f83328517 0x1ca26fac7c91a41) (w 0x22fa784ce670dd6 0x83c1954a7594ea 0x133c2bc85aa9e5b 0x335e66b83ea9e83)) (q (w 0xf927a1ca4f16ad 0x1f2c6904f4586d6 0x3d0e2138f428f97 0x304a7a3ca991511) (w 0x133c1f58a2b0ee6 0x3d2e02c843e9e93 0x1cea7a6c06f1805 0x192435a4f4f9806))) (q (q (w 0x9c64946498af6 0x1bb43be84189ea3 0x163c28f85c09ea7 0xc840a78b1c9eab) (w 0x11f42d94b1d89ce 0x3a6a7abc4c908a6 0xec435b4f598c06 0x18a41d28eaa9eb7)) (q (w 0x157c3564f5d8c46 0xdac31186291ebf 0x1fe43b9893707d6 0xbec4a586130cfe) (w 0x3d864a58ef3117e 0x252c782c6d51e09 0x5ac03686ea9ec7 0x3d9e03c84529ecb)))))) (q (q (q (q (q (w 0x3d8447f8f631de5 0x25027b0c9371296 0x1cd4333863f1de2 0x1f943fb8a8f0ff2) (w 0x184c426867f0fea 0x227a778c4cf1296 0x16cc29e86ad16d6 0x3bc417d865f11fe)) (q (w 0x272c31182910c52 0x184c7b0867f0fee 0x3bc64a7894b117e 0x10543008ce10bbd) (w 0x1e46468f670842 0x1894330863f1282 0x1fe439a86270c46 0x1fd43f287f7151e))) (q (q (w 0x252c309884d0cfe 0x22fc7b08ef1099e 0x3922670c94b0cf2 0xf6c79b4ef18c46) (w 0x18a4284813511da 0x14f46164f378c4a 0x188c31485ad07d6 0x1fdc4e587f90ee6)) (q (w 0x3d8445f86130cfe 0x352c47f4c2d9296 0x33844a98625185a 0x30b64a58ef3075a) (w 0x33844a98eef113d 0x4bc09986ec913f 0x23fc33c889e9ec3 0x1dcc7b1c3e9113f)))) (q (q (q (w 0x22fc309867f0ff2 0x2ae2616c94b185a 0x33844a986250c52 0x1dcc7b18c2d0ae2) (w 0x22fc309867f0ff2 0xbec44f4ab99296 0x227e4a588bf1572 0x141c4a084211dd5)) (q (w 0x3b144a04ab996ae 0x33863678f3c985b 0x3ce2775cf0511fd 0x3a6a782c94b1a52) (w 0x2d5c6164e9b9c66 0x3a6c3f789950c4a 0xed4476894b113e 0x2ae2616cce112a6))) (q (q (w 0x39cc476899512de 0x213444f8e9b0fde 0x3cdc4a94ab99296 0x1fbc4b78c2d1572) (w 0x252c426889f1d36 0x2ae64a7894b1dd6 0x1fba616c6cf1ca1 0x252c44f8e9b18b6)) (q (w 0x3bac61689531e0a 0x24dc4a58ab91256 0x2ae64a58679129e 0x30b61be82f707c9) (w 0x3386333829f0cc1 0x227a5c7cb8f0cfd 0x2d5a728c94b1eb2 0x1fda74dc7ef132a))))) (q (q (q (q (w 0x3bae33f827184e2 0x2ae64a58ab91ca2 0x189431486cf0d89 0x11e424086609ca3) (w 0xec41f582f71d6e 0x244c30e86b3076e 0x1fd43f287f90ee6 0xf9c55c894b0cfe)) (q (w 0x252c33f87f90ee6 0x2ae42b88e5112a6 0x157c31186ad06d6 0x3c3436a88ff0c52) (w 0x5f2782c937129e 0x3dc0ce816501c6 0x235c7ae886d1cb6 0xbdc39f87171dda))) (q (q (w 0x18741db83b107d6 0x1c7438a8773113e 0x252c426867f0ff2 0x15c472889530afa) (w 0x188c356836b1572 0x1b5447f86290abe 0x23fc78283e71e1a 0x3c3435686d506d6)) (q (w 0x253c31186290abe 0x19fc3fc8773126e 0x388447f486d9296 0x3c3436786d512a6) (w 0x1fe43ae886d11da 0x253c426894b0cfe 0xbbc39f486d926e 0x235c1978676913f)))) (q (q (q (w 0x138c35684fb0cf6 0x21b4495855f0a3e 0x252c31386230c52 0x254a436c937129e) (w 0xd0a1f6c57907da 0x2a22728c135008a 0x2134489861d1902 0x7455c85730aee)) (q (w 0x151c67586ac9ddb 0x18a426685b30a7a 0x39447764f058c46 0x23b409a816502d2) (w 0x1c543ae8ab907da 0x1fdc4e58f050ff2 0x21b4426894b0cfe 0x14f454443ed929e))) (q (q (w 0xdac55cc6ad109b 0x188c3148d2907ce 0x23fc5b58ab89a53 0x24ac78a88ed1a52) (w 0x188c148862907da 0x1fdc4e587f90ee6 0x21b44a7894b0cfe 0x252c308894b1e02)) (q (w 0x112a1f6c94b0cf2 0x1054436c49d0942 0xedc1d8873e9573 0x3bb63e48e0e9a53) (w 0xfb41d6814512c1 0x3bec17d8f449e1b 0xc641268ef9117e 0x109c31f85ec9df3)))))))) (q (q (q (q (q (q (q (w 0xd341178ef91282 0x1dcc1f681450632 0x19fc3f787c90ff2 0x1d9a77ccf0d1296) (w 0x13ac0f18b7904b2 0x148c0a68677069a 0x18a447f8ef91256 0x96618c83ed0c4e)) (q (w 0x189e4a786d51e25 0x18a41f2836b1ebd 0x14944ce47678c46 0x20ac71883ed010e) (w 0x1d9c17d82ff117e 0x23fc4a787730eba 0x398c4a547678c4e 0x96447683b50ece))) (q (q (w 0x31a12cc62711fe 0xa446ee816f00fe 0x73c79183ed08da 0xf7c1f6847114ee) (w 0xfb2063c291052a 0x19e412c4291823e 0xc40bc42599296 0x1b542b28dba852b)) (q (w 0x189e0918b1287bf 0x252c49b82591e01 0xfb44848f0284b3 0x3bc477947678632) (w 0x252c12c8953126e 0x24de01b81b884b3 0x29d24a7ca2107c9 0x964301894b0c2e)))) (q (q (q (w 0x275212cc94b1e02 0x38c63f78a75932a 0x38c44768f0d16dd 0x252c4a9867f05f6) (w 0x1ab429e8f409c63 0x38c447f8eff0732 0x272c2bc86230c52 0x9644a9867f0fee)) (q (w 0x1fba718c8bf1296 0x2504731c67f1a9e 0x38c43b383191c96 0x252c12c89530af2) (w 0x2dbc17a882a8ecf 0x29b40ef84a31d82 0x1aec60380c70596 0x343c1da812b1dfa))) (q (q (w 0xf84643876711da 0x16941f689130c3a 0x140c238846d0b4e 0x1fbc4ca896f0af2) (w 0x254c33f87f71396 0x31e718894b04b2 0x38c40638e9311fd 0x3c0412c85a707da)) (q (w 0x2fe478040c79296 0xb2e063894b07da 0x3c8217ac0851e2d 0x1ab429e85ad0ae2) (w 0x188c3148caf06d6 0x23b433f87f71396 0xbec12c894b0596 0x1fe43b982fb07d2))))) (q (q (q (q (w 0x31a236c94b0cfe 0x1b7417d8a0d1e6a 0x19fc3fc87730b4e 0x11c612c894b11fe) (w 0x27dc356854119d5 0x16c42d684c70a7a 0x244c311861d0c52 0x27da251c2591e0a)) (q (w 0x128c3b3c5770ae6 0xf9c16182f7075e 0x1dcc489861d195e 0x1fdc4e58f050ff2) (w 0x252c16588ed0cfe 0x3cbc19c42cb84b2 0x36c0598f1f1bba 0x1ab429e85b30982))) (q (q (w 0x77c04382cb06d6 0x11b46e688bf1056 0xfb406886230c52 0x1f943fb89cb11ae) (w 0x9644a5867f0fea 0x18a479d83e681a3 0x1fe43b980c70c4a 0xb2e4a588ff0cfe)) (q (w 0x22fc165836b1b61 0x34423886dd0522 0x96447f88d70b4e 0x34433c8eee81a3) (w 0x31e063894b11ae 0x31a068c1390dc9 0x19fa063c94b0cf6 0x38345004291919a)))) (q (q (q (w 0x1fdc4e5825907da 0x31c495894b0cfe 0x19a212cc94b1e02 0x15428e42cb854a) (w 0x138c290851688db 0x15c4063892b07da 0x24ac1f6814704b2 0x992063cea3018e)) (q (w 0x127433342599972 0x165475d43ed894e 0x25146e5894688e3 0x241224ec93310d2) (w 0x128e47c88df08e2 0x99c13582c10485 0x188e039826a8c3b 0x9a2312c3cf189d))) (q (q (w 0xd12314c2671c9e 0x19a2415c6b70bca 0x11c446e48bf85fe 0x233646388db11a2) (w 0xe161c282850ec1 0x10123b0cbf911cd 0x305a46bc3990daa 0x394c39d48ed85f6)) (q (w 0x2144767885291ff 0x95c2fe49139076 0xf1410482969257 0x31c1a5834d077e) (w 0x74012826a9283 0x252e3918628804b 0x254e10883750655 0x1ae25b7c3c707fd)))))) (q (q (q (q (q (w 0x18d42ef4bf98772 0x32e60598060990f 0x33ae41d8c731079 0xf4a687c3550d71) (w 0x372e06383c91106 0x109c22f872b0485 0xb340584ddd8846 0x23444d8893a859b)) (q (w 0x1b4c70a4e0d927a 0x220c63d89029c2b 0x313263dc0c71192 0x11fc3344e318d06) (w 0x313a729cc0908be 0x1b5449e4ea38792 0x82c10483489d77 0x1b4436788f89d9f))) (q (q (w 0x3bbc75d89049ddf 0x1b4458388de9d77 0x319c46f4ef18d02 0x8441c0832a9de7) (w 0x3bee1e486c89df3 0x3bfe214806b089d 0x2342780c2370bd9 0x24ec47388f918fe)) (q (w 0x3c1604a81989e07 0x211a786c36b13c9 0x1a0477d47618ec2 0x1b4446e88c71192) (w 0x2dca789c8dd1192 0x7ec5d14f158ca6 0x214c455893d120a 0x2da41ff4f179d76)))) (q (q (q (w 0x19a25b4c0c703f6 0x3c5c46e4f1f85f6 0xf0e06383c29e2f 0x267a14bc0c7052d) (w 0x31c4b2499f818e 0x1fee06387fa92cb 0xe4a53cc0c714f1 0x31c55f4393818e)) (q (w 0x297e0638a5e957f 0x2b9a1cdc0c70735 0x31c50a4ae7818e 0xf4e06383d2942b) (w 0x2f8a5c4c0c71711 0x31c5f44be3818e 0x298e0638a6297d3 0x2f7a5ffc0c717fd))) (q (q (w 0x31c5ea4bdf818e 0x2d2e0638b4a97ab 0x2a45ac0c71169 0x31c5a6400b818e) (w 0x282e0638a0a969b 0x42186c0c70619 0x31c00a4011818e 0x210e0638842802b)) (q (w 0x29ca5c3c0c7170d 0x31c1c54a73818e 0x247e063891e8717 0x39da71dc0c71c75) (w 0x31c7374e77818e 0x278606389e09cdf 0x3ae266cc0c719b1 0x31c1704eb9818e))))) (q (q (q (q (w 0x20d6063883485c3 0x2ab2772c0c71dc9 0x31c5414aad818e 0x19a4162864e818f) (w 0x189446e4a838cc2 0xbb43344f219192 0x1e72791c6610c9e 0x35dc1334f2f827a)) (q (w 0x23443b0893c9aef 0x3cd617483fa8ec3 0xd3a79bc00b0fcd 0x28444734f3982aa) (w 0x3cf61d9873e9e77 0x23e22c0ce650b01 0x543dc4e0d9c1a 0x543ce4f458016))) (q (q (w 0x5400887c49eb3 0x19ac3624f5d8016 0x7940ed88129ebf 0xe541e14c2b9856) (w 0x540088f369ec7 0x101418483c29e6f 0x81c19a4f6987fe 0x27841fd4f6b8416)) (q (w 0xc6c4f04f6d933e 0x33ec19c833312ca 0xe344f049658732 0x21ec0f089ff1ed2) (w 0x543cc4f698da2 0x11fc3304f6f8016 0xffc1df89e09ee3 0x27844914f73880a)))) (q (q (q (w 0x248e7b9838d17d2 0x1b227b9c3dd052d 0xd840e94f759b96 0x274a1b0c1430182) (w 0x6ec1b44f778c6a 0x31e0638297063e 0xfa0ddcc6d1ccd 0x186470d4369812e)) (q (w 0x2c0088f5898db 0xdb41ba873e9c37 0x399e214850a86db 0x2f127acc3a51b61) (w 0x74a7bcca6307ba 0xf746cf4f7b9cfa 0x3df61ee86ca9b3f 0x2ffa753c3dd1d4d))) (q (q (w 0x4e47334d9f9b3e 0x75c0ef88129ccf 0x3e061128aa89eff 0x31b27c1c3710521) (w 0xf4c6374f85844a 0xe4c18280d298df 0x25c0d981b90386 0x3e2605c80d29f0f)) (q (w 0x280a5b8cb7108a5 0x60414b41498292 0x6e40da809d1407 0x11ac7044f8b8726) (w 0x85a704ce7d0cb2 0x11c4457471f8e3e 0xf4414b4f8d9186 0xf5c5314f8f87ae))))))) (q (q (q (q (q (q (w 0x3e4e489883e9f23 0xff41818309018d 0x396c47840c78792 0x166c2d18c469f2b) (w 0x91c05f80609f2f 0x3e6e15886ae9f33 0xb827cec633188d 0x130422942e182fe)) (q (w 0x166c2d18ecc9f3f 0x3e8e03f8f989f43 0x193c70c83b3067d 0x135c26c8e1a9f4b) (w 0x3dbe0088f6e9f4f 0xa5a7a2c0111e89 0x190c33343bf877e 0x392e18c8e4a9f53))) (q (q (w 0x2e6e1c98b9b052d 0x21427d5c2c70481 0x3db2675c83f19d6 0x3eb60da8f6d8302) (w 0xfec249830f0151 0x3db44cf8fad0362 0x239c639893a9edb 0x81c63f88a69f5b)) (q (w 0x5540a7879a9f5f 0x9141eb834f1f63 0x220c4868a1114c6 0x3ce61258f389f67) (w 0x1e6c07280e7039d 0x2dd410e8f8f1e72 0x39e18c88831552 0x248a7dac06304ed)))) (q (q (q (w 0xb827dbc6d503d2 0x3e440a442e1827a 0x46c3cd888301ce 0xc244cf40e78216) (w 0x375e6eb84051f23 0xe741c689e117c5 0x375e36a8dd71f73 0x1e721dfc3c5077d)) (q (w 0x3eee03f8085062e 0x3ef6123807f04ed 0x3efe0a781550fb5 0x3ce450d814f0fb1) (w 0x28445648a631f1e 0xc6441b8851121a 0x3f0632386b6921b 0x113a170c01305c1))) (q (q (w 0x25bc214850b0086 0x3f0e3fb8a8f0fde 0x3f16554821d1f1d 0x9f27e3c3d71435) (w 0x3f127e4c24f0c32 0x286c5314fc594c6 0x39a45b68ec49f97 0x375e6eb88de9f9b)) (q (w 0x3f3e7c78aa1052d 0x375e0f1887f1bad 0x36727e8c6470cc5 0x27242fd8b6d07ae) (w 0x3f4e23c844a9b3b 0x246a7eac1451d05 0x17f27ebc155029e 0x2db42fd487590ea))))) (q (q (q (q (w 0x3f6e56086669fb3 0x2f527eec1330dd5 0x3a3455e4fdf902e 0xccc5318b329d1b) (w 0x3a3618c8e8c9667 0x2b6a7f0ce7d03a1 0x50c48d4fe38442 0x27ec7b64fe5827a)) (q (w 0x20224b1c39712c6 0x303a4fdc4d709b2 0x3642607c2971516 0x164c40446f38de6) (w 0x3f9e2cd88089edb 0x14227f4c59b031d 0x1f462a4d999b32 0x12942118d8498ab))) (q (q (w 0x3fb63d989429fd7 0xa5a5c1c3a51705 0x2b6c14b4fef8c6a 0xb4c5318e61174e) (w 0xce2730c27d0502 0x109c5704f799ef2 0x1fc0a1899c95c3 0x21403f879c9fe3)) (q (w 0xae4246863a9fe7 0x45c55f83389feb 0x3de67b58f789fef 0x17ea7fcc7730fd5) (w 0x39827fdc6b70c7a 0x25fa730c225143e 0xa5a526c7b3149a 0xccc19c831b043a)))) (q (q (q (w 0x31527ffcabf1ffb 0x39440b44c558616 0x131c21689b4a003 0x18b4785442d8aee) (w 0x1ee4087885c9e17 0x1d45288baaa007 0xba46be50058fc6 0x40267fc83e8a00f)) (q (w 0x5a2805c1831011 0x1d417f8ad395a6 0x403e17783e8a01b 0x168c808c6570d99) (w 0x404e33a8ac71012 0x114266fccdf02d1 0x3cac38550158f1a 0x40667d78882a02f))) (q (q (w 0x202280dc65116e5 0x1644404501d8ca2 0x168c7f3501f8b0e 0x5a403a881a9fcf) (w 0xbbc7e8502183e6 0x408e03481669fa3 0x3cba600cc010bf5 0x10546a24f2f8286)) (q (w 0x74c73e86cc9a8b 0x1f2e3e5880aa04b 0x103a405cb21052d 0x75c17a4acb9596) (w 0x409e117834285eb 0x1e72814cd4f0f75 0x3612815c14f02aa 0x246a6c2c4271b06)))))) (q (q (q (q (q (w 0xf54550502d8642 0x1d417f8cd69543 0x40c61eb8350a05f 0x6ca09fc13f0699) (w 0x10846fb41b38306 0x3f34171834e9bef 0xbfc1f450339d8a 0x40de3c58660a06b)) (q (w 0x40e61858305052d 0x40ee26a89cf2069 0x270436a85791271 0x34a281ec68f1202) (w 0xecc3d6503f8dd6 0x10f430047ad875e 0x3cf61d78f3ca083 0x410e32983dd15e1))) (q (q (w 0x6e2822c65114b1 0xc0c505504786d6 0x412e00f832aa093 0x15c42bc8c6712ad) (w 0x413e1508384a09b 0x31e4918681018d 0x1e6a828c4d108a1 0x385a829c13d0286)) (q (w 0xbfc50c50558eba 0x166c2d18f44a0af 0x198456085b09e8b 0x10147c883fe9583) (w 0x282a7c8c1e91f72 0x16421e4fb985aa 0x2eae03b8baaa0b3 0x2aba82dc8a10785)))) (q (q (q (w 0x12e45e2505d80ee 0x418634086c720bf 0x235c1ff8b4f133d 0x2d3e3f2820291af) (w 0xefa651cca302cd 0x1b9c5ca50638452 0x3ddc5ff4b958692 0x2ffe5e283dd14c6)) (q (w 0xa5a7bbc2df0cb1 0x7845b75065817e 0x419e32389f696df 0x9fa834cbe90801) (w 0x231250fca1f13c2 0x194c6a5506b8c26 0x17ea6a5d05b17d2 0x184c456506d8ca6))) (q (q (w 0x27845568278a0df 0x172c42a82251fc6 0x41ce30988baa0e3 0x41d60f0814517a5) (w 0x17f283bc28b1271 0xefc1a44fd99fb2 0x72c2c48998a0f3 0x18cc4e9507b83a6)) (q (w 0x3a7e74f8342a0fb 0x3b3a824d0490801 0x1d3c195507f878e 0xa5c556906c8e9f) (w 0x2ab432a85faa0db 0x1a0c3428c47052e 0x226c14b50819106 0x420e7f38c669137))))) (q (q (q (q (w 0x3dca6fbc22f1bed 0x15944d743d587aa 0x42167c781d29ee7 0x2bc2843c6531cdd) (w 0x3e3c3fd4af18cb2 0x8c4375836ca113 0x42363428feea117 0x1ab431a8f8f1135)) (q (w 0x18cc2b686a69137 0x1a9c335803ca11f 0x424623d8708807b 0x3412849c06702d1) (w 0x4234357509580f2 0x2bc2846c3930d56 0xd6c1d44af1a0c2 0x40c61299030a12f))) (q (q (w 0x2b6a66bc07919ad 0x199a7cdc6351f36 0xbbc1b650998d66 0x2a465488b90a137) (w 0x423284ec01d004a 0x194c1a3509f8aca 0x2e063208b80a143 0xf6c0a28f7b160d)) (q (w 0x428e4e783ea9ef7 0xcaa08ac115159d 0x1ac13449a99352 0x429621b85fc959f) (w 0x31405f82e52081 0x123e01b848ea083 0x2422055c4950155 0x148429b50a78632)))) (q (q (q (w 0x3c9628f8f248a6f 0x23b25a9c5a316a5 0x18145e548ed8c26 0x3c463068f10a153) (w 0x3ffa607cabf181d 0x18545d54fff9ed6 0x3ff667d8ffc9757 0x2da2855cf6b14f1)) (q (w 0x375c4574b698da6 0x3ece6398fb29baf 0x3c2a1b0c00d06c1 0x18648384f0b8c3e) (w 0x2e063108b80a0e3 0x31e2820c2dd2081 0x19bc5404c798476 0x2cce7b58b329503))) (q (q (w 0x31a7f5c4c51fd5 0x19ac84040c78da2 0x37762148ddca103 0x394a809c66f2025) (w 0x39c7d94e538812 0x3e1e0048f8681cf 0x49419c856b1ad1 0x76462a50ad874a)) (q (w 0xd86235836098ab 0x258a084c10905c1 0x1b547c842e183b6 0x37762058ddc92c7) (w 0x226a7c8c3dd2025 0x305c729489b8726 0x394e0ec8f86982f 0x39da7a4c6071e91)))))))))) (q (q (q (q (q (q (q (w 0xd027c3cbc51e2a 0x42be4b99013875a 0x1c2a858c0791ac9 0x25d44be50b38df2) (w 0x42d61048a6292eb 0x293285bd0910ccd 0xa5a526c3b5026a 0x226c33586851fc6)) (q (w 0x42ee03a816aa173 0xd426cec24d1b39 0x16247b650bd8cde 0x73c062900a9edb) (w 0x3aac3198f6d03a6 0x42e412283d7217a 0xddc437856503ba 0x2302755c8a306d6))) (q (q (w 0xa943314c97992e 0x3e3c5de8fcea017 0x38a42658eb69f9f 0xec41db86b30542) (w 0x1f943b883e907d6 0x18543888713194a 0x230464b82fb00f2 0x274a85cc9191292)) (q (w 0x30fe3409083187e 0x26bc4dc908714c5 0x42fe3048264a10f 0x73a860cf2b1285) (w 0x1cc56950c38306 0x2a46548826a95a7 0x228c6078fe71ef9 0x13544e69034a18b)))) (q (q (q (w 0x168c1ee9010939b 0x35745648fdea023 0x5c27efc8a30632 0x109c37950358102) (w 0x432630a90c7846e 0x1712865c4d70b89 0x1d62866c1dd1eda 0xbbc3a050cf8fca)) (q (w 0x298c7fe50d185ee 0x435630988b8a1a7 0x1aea86bc61310ed 0x15e45368efd1bee) (w 0xed43f7899512de 0x4366339834a9bef 0x18f41a883ad0d75 0x4ac2fe85ff0ce6))) (q (q (w 0x265453685090842 0x436286dc57912de 0x5543cf50d9828a 0x298c6198296a1bb) (w 0x437e33586aa9867 0x3f32870c31f20d9 0x4bc4c350e385c6 0x2c6e2738b1aa1cb)) (q (w 0x21ba873c1330a11 0x3dce1b583771ee6 0x3772121c0450485 0x3d5c84a8ead0a56) (w 0x2b5c2678b451512 0x1f943e382fb0c2a 0x5ac38887150f1a 0x22a26eec94900f2))))) (q (q (q (q (w 0xeb44ab834f2172 0x1dc41f583e91ee6 0x1c2c389822f12de 0x3ab617d8c97168a) (w 0x13fc5cd86751715 0x42247eb841f0246 0x3ab449c4f739146 0x3dba6eec8ef1bba)) (q (w 0x2302756c5570ace 0x377642788d91bba 0x2cb27edcfdb0b61 0xf248304b2d8222) (w 0x15c42bc8f20a12b 0x257e4af81649e43 0x36ea85cc5791a09 0x352c4d14dbb8ad6))) (q (q (w 0x1e42678d04a1d3 0x43b61df87faa1d7 0x413442790eb1181 0x230481e90eaa1df) (w 0x213c6ee88ef21de 0x10041838a0aa1df 0x83c3158bfca1e3 0x2eac6528669082a)) (q (w 0x185403c82fd09a6 0x240448f893897fb 0x1e345fe882d1146 0x240436a87110fca) (w 0x230464b89390abe 0x377442788ef21de 0x2a062bc8a80992f 0x5aa54cc0791531)))) (q (q (q (w 0x1e430b8ddd98ea 0x43ce33d88c6a1df 0x218e34088631321 0x43d664b90ef1ac1) (w 0x1b3287bc67b1191 0x38fc46e50f98ca2 0x38fe1d683db120a 0x43ee10582090699)) (q (w 0x19fa87ec67b11b9 0x11f420c50ff8c2e 0x440e2058a6ca203 0x20ea882c253052d) (w 0x325c87a91078cf6 0xf9c84d83e8992f 0x358287acd292137 0x43ec8445109a1fe))) (q (q (w 0x25c09181b8a113 0x36266c485c0a1f7 0x36a885c0bb03a5 0x443605d81d3095a) (w 0x443e319841b0bbd 0x444601d812909f5 0x444e34184e51632 0x1aac50582532179)) (q (w 0x19ec46851158802 0x445410490bca22f 0x410483d51158d56 0xe7c5f490310ce6) (w 0x140c09583c7222a 0x445643d86d50abe 0x3ee61ff8fb90809 0x38fe4ab8e3f21f1)))))) (q (q (q (q (q (w 0x3f9c3668ac72039 0x255a80ec6390db6 0xa143b151199cfe 0x141c3d38956850b) (w 0x3b14210863d187e 0x20223b1d04d1cd2 0x1b6a61fc5570ace 0x4ac7c7835121c2)) (q (w 0x10844c288a3049a 0x172c30c8e691fc6 0x9ea870cc970ec6 0x12d41f990831cbe) (w 0x18647348ec5221e 0x83c12685030b96 0xb5414b50838656 0x1a842e58b9e85ab))) (q (q (w 0xdac195820f2106 0x22425cfcc9721c2 0xae414b83a903b2 0x20b41a8831f1dae) (w 0xfac1f380cb075a 0x14f4260876306d6 0x16b42d880630256 0x228c480816b02ca)) (q (w 0x38fa065c24d209a 0x16b443785710af2 0x14f42b58699187e 0x202429391128ec7) (w 0x444271fd01d0c72 0x38fc35683a70a4e 0xc7c19082970ca2 0x3a9c36686730cea)))) (q (q (q (w 0x255c34083db1caa 0x1d8c54285710af2 0x32c45181650256 0x285c38989cb0ed6) (w 0x9342818b9f0ea6 0x23bc46c8939192e 0x27248188b6c8197 0x1aac86f866f0bf6)) (q (w 0x3db46ce4763849a 0xcac10785cb221e 0x40fa5cfc4710256 0xfac1f3806f05ee) (w 0x285c389876b02d6 0x172c6ce4e3f8ea6 0x2e7a80ec1e708e2 0x4bc48c89491c7e))) (q (q (w 0x79c23889570266 0xdac5cfd02f105a 0x2364480855f0ec6 0x38fe30c84710256) (w 0x20b480e8571130d 0x157c3b1836b205e 0x93443e501d88e2 0x40fe0aa85cb10fb)) (q (w 0x38fc4808503203a 0x3aac46c4e3f8c32 0x23640958b9f1d57 0x3aae81f8eaa973f) (w 0x15c41a886731b39 0x93466a8987075a 0x40bc41681e70d9e 0x140c5cf8eab207e))))) (q (q (q (q (w 0x2e7e76e8fcc930f 0x1c424c3c9871201 0x1d42698cd5a02a 0x18644c34eaba176) (w 0x325c06588ef1c7e 0xc464a82768197 0x278473c852709fa 0x53c7eb8675063e)) (q (w 0x28141e38bf10692 0x28ca4c3c8a3049a 0x140c4c34bf1899e 0x27245e08b6c930f) (w 0x1aac86f866f0bf6 0x1448164c95849a 0x287c50d83491daa 0xe345f483ef07ee))) (q (q (w 0x157c874824d192a 0x186445186d51246 0x325c06588ef130e 0xfbe86d87ba8197) (w 0x287e0b28f3307cd 0xfac0b582e91a55 0x38fe17b8d28992b 0xfbe2bc83ef1509)) (q (w 0x159c73cc6331321 0x319c2d1859b1e6e 0x19ec46883ef11ba 0x3f8c83643ef849a) (w 0x394a76ac673063e 0x89c57e4e538106 0x53c3f38f338b96 0x3b5472a501582aa)))) (q (q (q (w 0x1b6c33d887b202a 0x325c06583ef049a 0x39568718ec487df 0x72c24681a509fd) (w 0x3b5c4e482e515ce 0x40c4339867512f6 0x7741d383931f1e 0xa5a573c55f049a)) (q (w 0x287c64a831f0562 0x1d8c1b58ae71dba 0x11c42af887b049a 0x1d8c2dc8d9c8ec7) (w 0x206c3b981e71122 0xfcc6d390bb0ff2 0x172c23890151f9a 0x16e67628e69096a))) (q (q (w 0x1d8e38987f71b4d 0x43dc33d85030b72 0xfbe1f78c970196 0xdbc1bd889f07d1) (w 0x1dcc1a88a1f075a 0x16e638a81650256 0x22461b7837b0e7d 0x227e1f38e3f07d5)) (q (w 0x38fe1b983810e7d 0xfbe64b861907dd 0x352e83f8d4b018d 0x108431e87a714d9) (w 0x23743d3ce691d8a 0xf8433d88d11e42 0xfbc83f8d4b12c6 0x3d121f7c0cb192e))))))) (q (q (q (w 0x30bc8748c4f0ace 0x16547c34c9791e6 0xdb26a5c6810d9e 0x3b1687a889f0506) (w 0x21fc64b4ed58dd6 0x32c1f790f2992f 0xfbe0aa90308197 0x141a7a2c07d1971)) (q (w 0x1aec7c3c63d16fe 0x213c06591069f9b 0x157c6a540cb8196 0x1d8e3b1897ca02b) (w 0x4443f3501d8196 0x2c2e0888b0aa05b 0x240281fc97d0195 0x40fc38589731c2e))) (q (q (w 0x40fe80e80cb026a 0x255a826c1350f41 0x157c83fc8a31a96 0xf8c7968278a107) (w 0x245c33243e385d2 0x18f430c83e307d6 0x133c2d885710d9a 0x285c49c89570d02)) (q (w 0x1dc438887e50e1a 0xeb438a87c70e26 0x25cc1a1822f1ce2 0x40fc841897d0e16) (w 0xf8e0658135203a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,99515802632220),(18,10920940892388331790341),(21,515044718053547161499015979150),(22,421967749017640905964235219188644524998660),(29,120960776290437),(30,633901773380113484906470146216),(70,92369178460297),(71,105564995911824),(85,130302598054029),(99,77078355922232001378459810),(101,76473081297118850762326036),(104,119989097627488584571437060),(115,5131999333136506991178339893583936),(120,100067639189659),(121,116010960257179),(132,8191345248616529993875),(138,66497856775238581711151237),(157,25994340335139282386731012),(159,824256599484997779),(164,855784545856987271),(177,31435023104297871358459912),(217,8117553768722064375948),(221,886453928013460628651850924055),(227,8228238735114278961292),(256,1153061705090981983),(257,1657385142991986736),(258,77077802650529023699435670),(267,1315075283132653572),(268,1315079681179164676),(269,1747425245675167748),(278,810742502202318980),(287,10846928735012546469894),(288,10847144907794660253702),(289,10847144912193109417993),(300,6004063715210746853849495322828836),(301,1035923583082487942),(302,1035927981531652230),(312,25300836446),(322,38085074311363111413989420),(325,69825901371479),(328,544992733879058492),(330,7969880736940317376645),(331,102266259734690),(339,126034501461787381667758092),(345,66497856833789775383339156),(346,9445872497403912102053),(356,170427993677839),(357,13577272056596035665965),(358,1216014784571498502),(360,128452426897000134244352014),(362,860289795288826018),(363,68009752131199995640807559),(368,7121258456904046452884),(378,761194658957279365),(390,869296994543485073),(394,15034097808),(395,99517144965267),(402,837769598330101906),(419,1071984270166646959),(428,1878035133500973082),(432,8191286701821307068551),(434,118210654806169),(435,124258908332187),(436,59243416400319521383055493),(438,14905446628856040955950),(450,307041168638452088749129302044),(451,307041168527758110209454997532),(453,1153027618351849617),(457,1139514621251829917),(461,869298643609600157),(479,869299743725289634),(481,1148524020670759074),(489,1148522920622260386),(490,140200551743650),(492,9445881522744773197999),(495,1139540463197888669),(497,344404140677036367868752739212046557716500),(502,1657381843852976176),(503,1040432131183337607),(505,117661570228361),(515,80273342496835),(518,887298196832829572),(519,896305396087570564),(520,950348591616016516),(521,124804368744580),(524,178125984538628),(534,463924093772226582),(536,12027736550504854511622),(541,126458200178887),(542,117661570228358),(543,126457663250566),(544,126458200121478),(559,15053020595190753755202),(561,923326993851793540),(563,176480139853886),(564,932334193106534532),(566,8191322758105713942663),(567,986377388634980484),(568,140204712927415),(569,119860593524899),(583,108313439338637),(589,13209454081026391023695),(590,633894820027031418338370387996),(591,7674638256168252850309),(593,9334917261701163778102),(594,227057674674255),(596,1724939137671037008),(623,14942159953224739758086),(624,9445872497403912167572),(635,8154348193072454975652),(649,14966907031),(667,122060220588185),(685,1139532215585316984),(689,77380587521266241387331744),(704,17614218290707897049534109230584750124),(705,12913288357382778961998),(732,71952659818478304597988313206693765140),(756,4464607518978239553577),(760,544992731194376212),(762,619042261483807790925434208406),(782,6004321182859828938078344638955526),(785,89464347790445215033270289),(786,140204712902849),(787,120960775856261),(788,732948758678933967724783665156),(792,1639378441399271468),(797,138554371571884),(804,1720444883556900943),(807,13503584176538181550126),(812,131407076245678),(813,139654017433774),(814,968389374981496855),(837,1017933926738911415),(838,1144052860663316666),(879,1751936540138848260),(880,8191210140627708854419),(881,1769950938648330244),(882,1787965337157812228),(883,1153027620096827559),(884,1751958533056086060),(885,1823994134176776196),(886,1842008532686258180),(887,7748447747163028619411),(888,188574767759422),(889,31435871731111196889497625),(890,423386197419933718),(891,1445714860993806384),(892,227052842434582),(894,3318029),(895,3318031),(896,3481873),(897,3547409),(898,3252501),(899,1585336894333083677),(900,37480722203628425615786028),(903,3449113),(905,3514649),(906,3547417),(907,3318043),(908,3416349),(909,3514653),(910,3547421),(911,1747420847360221188),(912,3252517),(915,3252519),(917,3350823),(919,3449129),(920,3481897),(922,3547433),(923,1769972931565568044),(924,14352044320389790793794),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(928,1842030525603495980),(929,12876304794493026664514),(930,14942340130748496445506),(935,1265544484197007380),(938,3547445),(939,2548009),(942,3547447),(943,3252549),(944,8264708851355110244376),(945,544983387358830612),(946,3350847),(947,2150175607069896720337866884235308),(953,3547457),(954,3252551),(956,3285359),(957,3318085),(959,14462706768234515324934),(960,3318087),(961,3318109),(965,3023177),(966,3481929),(967,2941257),(969,1585335794821365789),(970,80273342496875),(971,14610298737421724516418),(972,756685010740740136),(973,864771401797632064),(974,1134987379439861884),(975,1143994578694602878),(976,227055460081686),(977,3449175),(979,69822218352253975059480663),(982,2150098845719631841347876782391300),(983,963850593599782998),(985,188023401275414),(988,819735405523927094),(993,3579082725450198777904),(994,1035908187637710950),(996,3383655),(997,1724939137402593367),(998,4685941425712683999270),(1004,684627416702812184),(1005,1008886589873487968),(1010,3481969),(1011,810728206269186100),(1014,657604719426961424),(1016,3449209),(1017,83572548050968),(1021,1040435979809554582),(1022,59378191638545),(1024,3416445),(1025,65591494578024475215929478),(1027,106115020243117),(1028,119860593524856),(1029,9408911456360654536866),(1034,193520556802065),(1035,824242854582845560),(1041,210560637919254),(1045,945879886450987568304639893526),(1050,7121289985950399873177),(1056,548888),(1057,1148541615004549255),(1062,23624130657),(1066,106115422920873),(1073,1153061709319733421),(1078,1477237858758156356),(1082,8560329705974331129990),(1084,16913375373),(1086,70126220951341721758015622),(1088,138003474841748),(1090,4685909891719199383574),(1091,9408969986663605567636),(1093,99517144924307),(1094,4685909891719199383577),(1096,14905446628856040898589),(1098,9445872500152691007636),(1100,9445746396616225054880),(1101,76473782453554685089693853),(1103,14906410433264178700348),(1104,140204712665261),(1106,1148557009173881015),(1108,188026622558295),(1114,9408663734191759048854),(1119,13577290084189959888913),(1126,6641395388264651079732),(1131,633901772974109457307273543840),(1136,1491011),(1137,1035926876180766772),(1142,1657391190507003945),(1146,1035926878865449012),(1151,262474118076966323544475885574),(1156,99517749076101),(1158,55315034729915877442945048),(1160,950367834143244420),(1161,7121127828872801714200),(1162,66498889887485050399801476),(1165,80273342496888),(1167,9335065917328345809041),(1169,77380587377132908953485472),(1173,8560329705973257527431),(1179,66498188942734347585355909),(1184,869295345343234198),(1189,1000345016090395721732169203716),(1191,4464580475937247166512),(1193,11363487112520941248532),(1197,188023401332823),(1198,76473782525577637195653173),(1199,194065480204308),(1200,104465887043734),(1201,1139534413736255650),(1202,9408978994412616229012),(1203,3468379737509561810952),(1204,108313439240333),(1205,869294245831483545),(1206,9408812373322977894598),(1207,3383639),(1208,2810185),(1209,3383607),(1210,3210012722240606617620),(1211,1396185707164590121),(1212,421971238626495623837783320726126714732548),(1213,1071984270166614182),(1214,1261055728110739476),(1215,210015244574782),(1216,950367835888459945),(1217,1153061708313116883),(1218,391851652166107156),(1219,571996005117011570339808739415),(1220,423386195406536721),(1221,1013432525396541492),(1222,138003475005588),(1223,9445872506202152960148),(1224,1153061709319864540),(1225,17114521753),(1226,3383679),(1227,84122774044758),(1228,981885336094474395),(1229,1134995625105686592),(1230,1013428673683046536),(1231,106115691282594),(1232,972883632652992648),(1233,1148557007965921468),(1234,1013430876531761305),(1235,88518739886144),(1236,19647332235247981995261972),(1237,311992929939422362203222278210),(1238,9408708756992618053774),(1239,1148557008301686972),(1240,1148557007965921461),(1241,66497598484775708381413400),(1242,3579091736498750930966),(1243,572013784035213392),(1244,9408979012007419617453),(1245,1148536666665402518),(1246,7969804170247281492020),(1247,13577348634285194215472),(1248,1157494381789249600),(1249,140200014823574),(1250,140200014921878),(1251,436900847076171846),(1252,8560329705973257527465),(1253,3514721),(1254,436899745752399889),(1255,176478126587984),(1256,56829324605287432133439569433671221335),(1257,1153061709319864508),(1258,1720444882952658999),(1259,4685968442362645954608),(1260,10921089541962360733732),(1261,571992890495336486),(1262,7010469897823791005838),(1263,84122639171612),(1264,869296994543542434),(1265,999917878961578119),(1266,7464798320405253933122178593194032),(1267,9445872513899069612189),(1268,13614192579538177277990),(1269,819739254820618292),(1270,84122639728692),(1271,1153060608666992819),(1272,1143998427991883828),(1273,139103322169492),(1274,27649646686),(1275,262470492037476332793191841836),(1276,12617949331),(1277,1013429776952729720),(1278,9445872513898734166197),(1279,1153061705292841113),(1280,120960708944025),(1281,783720904035377307),(1282,106115154387079),(1283,115461677079162465094197310),(1284,9445872513898734067869),(1285,77380587498732848208527522),(1286,175934678769712),(1287,1139529467074683028),(1288,103366375415956),(1289,3579091732649453535280),(1290,105015844151461),(1291,3416373),(1292,4685936913315822444552),(1293,855784546259771542),(1294,6641553030194527731764),(1295,6491064374905458384509865562415124),(1296,21542936680),(1297,116010759012502),(1298,9335052421375286984858),(1299,140204712927420),(1300,9445881507353825247385),(1301,572013781887467568),(1302,436900847076171798),(1303,436900846740570134),(1304,118209782243481),(1305,572010484829126678),(1306,1153060607324987597),(1307,127558516768877),(1308,118761349873797),(1309,120960776290509),(1310,1396185707835744294),(1311,257511175245285881634546302984),(1312,628941247698974383220416757902),(1313,1017933926738911410),(1314,139102718148813),(1315,13540387581146570522690),(1316,129757943185445),(1317,1441220604597764125),(1318,4685936913316963606553),(1319,210562785665094),(1320,3449161),(1321,2892105),(1322,3837359667078345834504),(1323,3837359668177857462280),(1324,1153061709319880926),(1325,2150190453584585897409895756611588),(1326,32039854985043497856811012),(1327,1135034664614461636),(1328,15053034108739421585474),(1329,1139514621721690274),(1330,9482765972356721836180),(1331,13614165527149926465544),(1332,89464347885020807342129157),(1333,100617461989524),(1334,1540300898059345990),(1335,139102919516317),(1336,1139538264241840292),(1337,7121298999747663904913),(1338,1860056471401144375),(1339,628940642424331266672850813070),(1340,824258248483979412),(1341,1126024165750956215),(1342,3514711),(1343,210019539738718),(1344,115461676862963292083855447),(1345,911234490275600573411254468686),(1346,23623114846),(1347,194068164886588),(1348,23623114844),(1349,1148555905367113890),(1350,88515182559248),(1351,3514697),(1352,31435650284601823887392776),(1353,31435023104310517017395208),(1354,3578983638010448625672),(1355,4686035980413466624029),(1356,194066553970708),(1357,140204712665245),(1358,153941761531912),(1359,193520556818449),(1360,9408839379524223475862),(1361,1261030437330010129),(1362,153941761531924),(1363,7047444454062500708488),(1364,103366375415972),(1365,238048428613670),(1366,1040433780048076967),(1367,1477234008789426184),(1368,1477234008789426201),(1369,103366375415981),(1370,3837359667078345818120),(1371,1477237858892300356),(1372,1477288986652958799),(1373,12101532525202183102489),(1374,869298644079460514),(1375,851279847053607069),(1376,4058770142156972343376),(1377,3984965147614998298672),(1378,9224371956933029675165),(1379,1148538865957093533),(1380,99517749108884),(1381,7342628397935618048132),(1382,180871340654600),(1383,10920940892388331929607),(1384,1139548159443697837),(1385,19647332181198187853430801),(1386,92368640614409),(1387,436887649513578516),(1388,3579082725447514095624),(1389,1139538264241578148),(1390,391851654179504150),(1391,163279154626568),(1392,463918594066161684),(1393,1261038134985170951),(1394,140754468380829),(1395,348491185268498708905364611785582410178710),(1396,2629913),(1397,2398346971949840908308),(1398,2398355979149095649300),(1399,153941627314198),(1400,9445881522747927412910),(1401,8744621485983115149468),(1402,153933305774085),(1403,118761349423125),(1404,122060287959190),(1405,1585328098240086065),(1406,127558516768901),(1407,153934379556886),(1408,176473294159880),(1409,2398346971949840908296),(1410,227059285286982),(1411,1148555359906676919),(1412,572014334193418278),(1413,990895282853224595),(1414,126457663250599),(1415,180871340670984),(1416,120960373129349),(1417,120960775782533),(1418,999903581619470359),(1419,9371909852130196578344),(1420,137454121574547),(1421,801727055402270867),(1422,12282208403),(1423,100615851262099),(1424,140203706269883),(1425,8523260544995784310824),(1426,436900846740488214),(1427,62870046267194771252543621),(1428,720660062952030231),(1429,67707446749699107198189704),(1430,139102717714579),(1431,8117553784115428565140),(1432,1441187618913329169),(1433,58035486812987758201766036),(1434,99517748904069),(1435,8264789916147530276873),(1436,127558517104804),(1437,120960775782469),(1438,68010194893611054185111712),(1439,1657454962383061040),(1440,118761685811348),(1441,163279154610184),(1442,216195324652494868),(1443,10920940892388331929625),(1444,1333091880732508185),(1445,77378373754332164943773841),(1446,77380661164111952100982929),(1447,1914090321752105008),(1448,1477237857079926792),(1449,1148531716178313370),(1450,7674638264415596716168),(1451,210015244574814),(1452,38387453524886736060530736),(1453,1724939137402593318),(1454,66497856833787026402869393),(1455,9408915964908889538722),(1456,77380070868302693309612176),(1457,8302007728900404797638),(1458,1013430327178879174),(1459,968374535333118072),(1460,631417429234187251788138356884),(1461,869298644079460476),(1462,139654017376430),(1463,1153027620096893081),(1464,99138558684841653274312712),(1465,1148557009174143198),(1466,103366241173637),(1467,544992733879058480),(1468,7969808689242353901701),(1469,13208945174268497936422),(1470,1049457474527338644),(1471,1071983720075149383),(1472,33551491928950896100589612),(1473,1139510222534189209),(1474,9445602261084633686176),(1475,1153027619626958993),(1476,1153027620096721041),(1477,127005875388591),(1478,972895731106242695),(1479,544992735825420310),(1480,1477237858892283912),(1481,1153060606586691772),(1482,633894820470041541673359917224),(1483,123709958054038),(1484,103366240837765),(1485,626464157218722869561577939092),(1486,124257968619629),(1487,628943362507456929735030153372),(1488,1044962122310688903),(1489,77380587377131808972079252),(1490,972892981387763865),(1491,124807187701924),(1492,12101951378660031537177),(1493,180324470693905),(1494,124806717800596),(1495,968389381894357087),(1496,9445881521095975510191),(1497,12148088979),(1498,1067447680156934276),(1499,12101532530699741241361),(1500,1143993478645424169),(1501,13208364209916567281702),(1502,8191210148874247389329),(1503,9298023808193663434908),(1504,131403921899695),(1505,100617462079638),(1506,1153061709319749822),(1507,9408852906269715611798),(1508,100615380787239),(1509,13577375654783514107952),(1510,1148555358832672879),(1511,11806208970290171781141),(1512,999899734335553686),(1513,9445602261084432236694),(1514,9408663735841026490518),(1515,66497856797758229383905413),(1516,864788446912512165),(1517,684626311486185496),(1518,1148524020133961878),(1519,77380661434328480908484770),(1520,1134986279256465449),(1521,9445746381770133438626),(1522,104465887043719),(1523,1139534415280095380),(1524,1139516821281816738),(1525,8781668101464324505702),(1526,130857454854342),(1527,972892978166177925),(1528,69825498636310),(1529,207262304419888),(1530,1139538264241643693),(1531,238057085739056),(1532,1720444882952609847),(1533,138004548583588),(1534,7464738900190173424124946200821777),(1535,9445881522747390468258),(1536,911193995134991197654200680496),(1537,14647012062339038109700),(1538,869298093987987519),(1539,1720444883154198590),(1540,15053020599039849799746),(1541,1139540462862303411),(1542,1261023840260128773),(1543,9408654724793481052317),(1544,1072087508416986776079123554312),(1545,130568674459802366024081456),(1546,175926223011881),(1547,1010270297069634516180458315824),(1548,1540287703248216083),(1549,968371786755506323),(1550,118209647976595),(1551,869296994543140880),(1552,1396149973036507155),(1553,106115154460822),(1554,118210453495986),(1555,118210453495989),(1556,3088681),(1557,88514981232656),(1558,1441220604597878829),(1559,106115690905654),(1560,9408843898520101027960),(1561,77380587498728999716487330),(1562,8191210140627239051399),(1563,1153061709319692481),(1564,140204712845505),(1565,13208337187766832390185),(1566,1139529467074879645),(1567,139103053660280),(1568,9445881522746316783736),(1569,122609976574072),(1570,1396149423549374502),(1571,981897982156210240),(1572,62870636594536924620849285),(1573,119305065381912),(1574,1144034165945630846),(1575,1148557008100139198),(1576,1657454962383061072),(1577,1612358492567167046),(1578,779215654804922503),(1579,202317321011280),(1580,13577290084190966644815),(1581,227057674731582),(1582,9445602263833278414911),(1583,118207634505848),(1584,210015244132399),(1585,1148557009039663292),(1586,13024392226159095652360),(1587,1153061709319749815),(1588,1139542110049312935),(1589,9298127387684947132540),(1590,127006747730084),(1591,77075773310500540066898082),(1592,869298644079050780),(1593,1139516820879220884),(1594,18858582120),(1595,1135029716073300092),(1596,13208337187765825708079),(1597,475422778704764485921533329460),(1598,119687567288490562035482690),(1599,1139516820879220900),(1600,168797668150216573936684183442075429158916),(1601,77380587498732848476881044),(1602,77380587498735597255950484),(1603,1139534963693428900),(1604,544992731194376200),(1605,120960709066900),(1606,12101532530699875459097),(1607,1720568580225638479),(1608,1441221708136063035),(1609,19949194611138482535448580),(1610,53174799480540918853223811826013380628),(1611,9335092938926042628150),(1612,12101532540045589946385),(1613,77078319285468826546208958),(1614,120960708673605),(1615,9297974246605583335548),(1616,19932323944),(1617,257506036793989630105254789128),(1618,31433842382078812268691464),(1619,3088713),(1620,120960708026389),(1621,8523251546600273789063),(1622,990910128676315293),(1623,544992733879042096),(1624,968378385771675814),(1625,8191322758106854899847),(1626,1720444883154100286),(1627,76170591758970140002320532),(1628,7305658333200229924999),(1629,194065480204296),(1630,122113314174702019414515753),(1631,139100368961693),(1632,981902380337037398),(1633,31435650401719606072344584),(1634,3837359668177857445896),(1635,1148548762098712766),(1636,67103352950441142610067576),(1637,210560839303228),(1638,122060220711062),(1639,10921224649951181832200),(1640,544758600885731275451612209160),(1641,519972560299795235629690440237428496515116),(1642,1265568675265036296),(1643,2398346971950914674708),(1644,76473265944715673285705885),(1645,7969961825925885624440),(1646,227053312335894),(1647,3837283092686849622024),(1648,1657385142991847469),(1649,89464348038150891455676424),(1650,119860592836685),(1651,210022760964190),(1652,1477288986652753928),(1653,45944641940083268456448024),(1654,122408425186410819356295234),(1655,119688342092277903713206338),(1656,31433842382079911780335624),(1657,2109610787560103620623638798213128),(1658,9408965499558397796542),(1659,123159329734855),(1660,1585335794821480477),(1661,12617949347),(1662,138000857333908),(1663,999917328870326343),(1664,999917328869679127),(1665,154487894032464),(1666,3579091732646768836616),(1667,8523368657784918950023),(1668,869294244891959444),(1669,4685765761687045406742),(1670,896315842521899142),(1671,1720444882952626235),(1672,574474002033395901436303573126),(1673,9482774996051469942962),(1674,9445881521098660233422),(1675,9445881522747927675086),(1676,1144052860663341242),(1677,69823657410009289765077124),(1678,66498484090639526938181777),(1679,1153061709118554287),(1680,1612349146718330967),(1681,6493974569610130817159),(1682,12987985065750416711748),(1683,153933305790471),(1684,14905541226988472623148),(1685,8560081976655523119113),(1686,1396172513696210991),(1687,421967749342159459622661945971799740268548),(1688,1148538315999994054),(1689,131407277514886),(1690,193520556818524),(1691,3088737),(1692,727939573918184966781059522583),(1693,103366241173657),(1694,104465885880343),(1695,188031454339142),(1696,1139534415279980692),(1697,1589831148849922128),(1698,127554355568709),(1699,7969817696441138839687),(1700,207264452165712),(1701,9408979015306290364578),(1702,7969808679346279424133),(1703,227056064118871),(1704,7969961814377993674887),(1705,13577290084191100600337),(1706,118757524643975),(1707,24025817167),(1708,4058752123909836505136),(1709,972865490711117959),(1710,100617461899397),(1711,120960977502356),(1712,98967321780264),(1713,103366241132692),(1714,10330568524683177787400),(1715,9335043396581161476244),(1716,9335043396581295693972),(1717,5903665252851260727429),(1718,824251100920053800),(1719,12148162693),(1720,12282404997),(1721,118761685827734),(1722,815243901531111464),(1723,732917933985560745725237952520),(1724,57430728741758966143418408),(1725,77380661434330680401559725),(1726,4685936913315822510097),(1727,123709823836308),(1728,1477237856945774609),(1729,227054990180374),(1730,3837386685927330594824),(1731,1153060608667295932),(1732,846818997066093715233740349462),(1733,972895730301067399),(1734,100617260679303),(1735,1148557008368713906),(1736,1540278906014588953),(1737,137454457340082),(1738,887312492832915590),(1739,8117513254468970586246),(1740,38386973864500974041096214),(1741,9445746397716005191833),(1742,5152306513329557715096040509800598),(1743,77380661294707545201705110),(1744,11806488200064943972400),(1745,549710667370013849059780083844),(1746,193529012559952),(1747,3080313),(1748,4464580488032411901977),(1749,9408852908469007302810),(1750,1148557009174118590),(1751,8301967182757513920662),(1752,103366241099924),(1753,1153061706366836926),(1754,1697914238821498888),(1755,9445881514501254799550),(1756,8120721449),(1757,1153060608667033757),(1758,972883632652992660),(1759,9445872513898734166173),(1760,1153061708313141438),(1761,1139548160517439645),(1762,1697904892972556313),(1763,1153060608667254995),(1764,1540282755445891091),(1765,1148522920622260288),(1766,7464798320405253631381003559247889),(1767,194069641347094),(1768,1139534415279587461),(1769,1139548159443837116),(1770,238048629981225),(1771,76472859945197713714757672),(1772,972895731106570390),(1773,8302007716801951219860),(1774,544992731194359816),(1775,118761350340756),(1776,9408879927867479834831),(1777,292768064666525718),(1778,1441187619047546897),(1779,77379554490089513994952861),(1780,1720444883556638775),(1781,1013428677173084308),(1782,1616840099679887385),(1783,999917878962176135),(1784,999917878962151559),(1785,1040453574143393927),(1786,1860047126223708247),(1787,933476915841682148304714473527),(1788,9445746396616224137297),(1789,153933305790481),(1790,3800421130838347161622),(1791,14093884482798926438455),(1792,999887088273317903),(1793,8191322758109539254407),(1794,1139529467074683033),(1795,139102650605721),(1796,4848065414793214095374973951721618),(1797,1396163716931960851),(1798,67707963033333395198836788),(1799,27649843304),(1800,76472860125378542650794137),(1801,68010194790009567702106260),(1802,9408852908468268966048),(1803,1396185707835744278),(1804,13503584176538181550119),(1805,1135026966690889852),(1806,1139534415481462938),(1807,9335178524913699397813),(1808,11437553330685716389913),(1809,138554371571901),(1810,999919528296767623),(1811,2695489),(1812,13577299091389214629929),(1813,1914090322020401200),(1814,1720444884026400823),(1815,4685968444013859700798),(1816,9372085538152712339582),(1817,25234841721),(1818,4464580475936643088413),(1819,9445881521098123239623),(1820,69521425955105635693084806),(1821,76473782453559083740340386),(1822,999919528296767638),(1823,14905446626656480772125),(1824,9445746396612466040913),(1825,1148524020133838998),(1826,1139534415280095428),(1827,1148557009039925468),(1828,140204713017569),(1829,1040432131384615062),(1830,99517749035161),(1831,1315079681783144452),(1832,11437373169105750794247),(1833,626464157034187868781952508037),(1834,1144041311764406441),(1835,100617462005910),(1836,9224227824150620029075),(1837,100617462030484),(1838,1044959372927860885),(1839,139654017433777),(1840,1139538261221646472),(1841,544992736429457495),(1842,2576128490155799620174094440783916),(1843,188022327271431),(1844,127006882062505),(1845,981897982155882520),(1846,99516138307731),(1847,77380661434355418943291554),(1848,1396163717401862169),(1849,1860034479021023257),(1850,1040455223477985427),(1851,77380587633858430155210914),(1852,1153061709319733453),(1853,1017926228882333860),(1854,16040902799),(1855,1540300898059345942),(1856,1013416029299310728),(1857,1013428673683046548),(1858,1441220604597608465),(1859,1013428673683030152),(1860,1720444884026662999),(1861,468427693735067656),(1862,7121294493398921978018),(1863,1612358492567167014),(1864,1139516820879220905),(1865,1008912431551160473),(1866,138552827387990),(1867,1139534415212748953),(1868,1153027620231151665),(1869,207266465505374),(1870,631419243840446821342454792354),(1871,4058752127205888016406),(1872,116010624778388),(1873,1148557008100139191),(1874,20871848040),(1875,1148555359436914863),(1876,702630269400391773),(1877,468412845831389201),(1878,1139532215585407016),(1879,139103322169540),(1880,7464233776522854857858349510787138),(1881,1720444884026613847),(1882,8302034716959037333646),(1883,2576128491667288936085707345477676),(1884,1013429776952729733),(1885,1157564200911634496),(1886,1153060609606779053),(1887,124809335308436),(1888,193520556818509),(1889,252559716987521837668862312452),(1890,14906410433264178700341),(1891,1134986279256858705),(1892,38387453524888386267496496),(1893,14093884489946423287870),(1894,1008926177124515936),(1895,12752183459),(1896,1071984270166507591),(1897,999917878961954963),(1898,6490685541977482505021461624832004),(1899,1153060608667254963),(1900,8744747577974843482260),(1901,9445800424966601416864),(1902,864795044384989340),(1903,8560329705974398238855),(1904,8560329705974398263431),(1905,119687567288493311217205314),(1906,77078245444448234050519202),(1907,990907379897245829),(1908,1071983720074371111),(1909,66527433597022),(1910,24093073512),(1911,1157565308946088000),(1912,77682892889259078853328950),(1913,77380661434346623453364278),(1914,1071984270166999175),(1915,71939609680746622754275463),(1916,11363433064927097757716),(1917,9445881521098123124919),(1918,207262103035942),(1919,12101532534548031938567),(1920,108202919607636518030991401),(1921,67705896988974545163960372),(1922,47193029724323313617874886896212115460),(1923,12101532543345400348740),(1924,59485062437010571816014483202435497988),(1925,37782953658532082238308398),(1926,7464798320405253554815960462368816),(1927,8486358058453056209064),(1928,89464975227449398050234376),(1929,76472749255711228795732020),(1930,9408979015306290380975),(1931,628950009975867557095984758808),(1932,738671712145571973),(1933,1540282755446136851),(1934,188029843783767),(1935,13577290084189959888937),(1936,76471199355393227235000372),(1937,7464832944337719897384996607475753),(1938,139103322169477),(1939,10920940892388331913241),(1940,104465886920857),(1941,227056064061462),(1943,1134991228871409788),(1944,15089914069593136472110),(1945,127558852354181),(1946,869299194304921649),(1947,981897982156111924),(1948,104465886945415),(1949,8264988121267559989302),(1950,14905446628856175190060),(1951,100616454529047),(1952,1585336894333091927),(1953,69825901346903),(1954,7305671852795540676743),(1955,436899743067701256),(1956,4685936918814521786416),(1957,126457663250575),(1958,14647012062339038109705),(1959,2150098843603716468584700197396484),(1960,20856405592772658254225414),(1961,2804215883863232135172),(1962,1013430876867526816),(1963,12987985065750416695304),(1964,1139510222869733524),(1965,1720444884026400827),(1966,1035947774888738918),(1967,1153061708313157854),(1968,15089828501747556081668),(1969,9408708777335999340706),(1970,1002816059063685925770140729350),(1971,12101532530699741241369),(1972,77078355922227602392293428),(1973,12148039828),(1974,123710025072760),(1975,981897982156013608),(1976,13577299091389214728261),(1977,626467483461876809666546344056),(1978,77380661420835823968157760),(1979,131407076245671),(1980,77380661434346622715986068),(1981,77078245408419437031456921),(1982,1153061708313116847),(1983,88520953921552),(1984,103366375415977),(1985,4612231011161266962491),(1986,127006747828393),(1987,103371680990717630950916183),(1988,6494042131851214160008),(1989,626464157218677832465591206033),(1990,9408852879875328360488),(1991,105015642783906),(1992,77077138486657784109834360),(1993,5608377720134768689176),(1994,9297974257600833749046),(1995,1148540514217754688),(1996,7305698876042572267655),(1997,9445872504003532390573),(1998,9335119974269313351744),(1999,1477295583722504200),(2000,1148541065248735328),(2001,7305698876042773708935),(2002,906265805156997957200971833399),(2003,9298172442926566744188),(2004,13577272069241694453807),(2005,10847144917140509089798),(2006,67706967156864590407270454),(2007,869295345544487036),(2008,864791743903596608),(2009,9334876759545986842688),(2010,792726454291169289),(2011,9335065917328345866402),(2012,77380587498735597725696160),(2013,9297974257601169399932),(2014,6494042136800291659911),(2015,1008906931979452512),(2016,210015244238895),(2017,1697914239962349575),(2018,76471605571119701638324386),(2019,100617059377302),(2020,1040424433662099591),(2021,626455090828527632095919751318),(2022,7748727289405614060789395989651518),(2023,549700692145365843807141281937),(2024,13577375654783513796655),(2025,12101532537847171039300),(2026,1013428675696337044),(2027,100615448461432),(2028,9371990951566763212966),(2029,4058752123909970722864),(2030,122406949266701350246432772),(2031,9408663735839751307384),(2032,8818579617206003564698),(2033,1139538264241578153),(2034,84122774044792),(2035,140202699489400),(2036,9408843882573826580626),(2037,572014333119815688),(2038,1540357524451680278),(2039,1139541010336301218),(2040,1013428674756812935),(2041,9297920205609078169724),(2042,138554371514557),(2043,6678505071188846551193),(2044,3023169),(2045,115460976102903057294024766),(2046,846776247426293908),(2047,815247201408360596),(2048,93702081588658444217532423),(2049,55012803184930330922893340),(2050,1661885441667964945),(2051,6530719415876544831505),(2052,202864257908784),(2053,13577299091387939422253),(2054,292768062317445137),(2055,175926223028271),(2056,140204511453359),(2057,170437120548886),(2058,1148557008704381090),(2059,154488296628246),(2060,824258248550875200),(2061,9408979015306290381007),(2062,626467481985997644138887192596),(2063,1148541615004549240),(2064,693314430718719309225184665622),(2065,1261021641035644935),(2066,77078245408419437501218966),(2067,170435509936150),(2068,194070715285591),(2069,1135007721545826428),(2070,6641535013599545688116),(2071,292766962805800977),(2072,1040432131183337622),(2073,9371986421575031505046),(2074,65287897906426778783719557),(2075,1481744757793030224),(2076,837766848812695697),(2077,436900845264027665),(2078,9482765930569507987520),(2079,5132021616057103316931361982586900),(2080,1040455773099253903),(2081,1153061709319823535),(2082,9445881522747994783951),(2083,8117288054694178029629),(2084,5192923322692747408753946417971360),(2085,11363464594521126412293),(2086,1860038328989442073),(2087,307041168638452088749129244700),(2088,12101532540045724098568),(2089,864775251229179968),(2090,1950128462002315286),(2091,4685936913316963295240),(2092,117661570228367),(2093,1148557006153965730),(2094,1477234008789426193),(2095,9445881522748531531966),(2096,1153061709319626942),(2097,7121303500598176686242),(2098,837764099563708551),(2099,2576140874392338483305826174320684),(2100,633901771793504319193440600224),(2101,1144006672785547369),(2102,631419546256495266526410383522),(2103,810740300024455220),(2104,9335092938925975871650),(2105,1035920281392980070),(2106,1153027619761283225),(2107,1008876143573262423),(2108,7121267469051774681250),(2109,557130448407167381872800088206),(2110,1153061709319610556),(2111,9335092956520778809464),(2112,5132071145749814730407088525484096),(2113,1139537714418270328),(2114,67102135271651103980306574),(2115,5192928284427944672288918715408546),(2116,127005875339414),(2117,144290691023950803611259243151416832868356),(2118,9445872497402972487837),(2119,1153060609606656157),(2120,37480722203630075017445420),(2121,1261030437330010119),(2122,9445881522746383933623),(2123,7084410015749225414812),(2124,111225861345967199717154864),(2125,14906410421716555120693),(2126,31435650284601823887269893),(2127,9445872500151751557277),(2128,1148545463831945391),(2129,3579091732649453518896),(2130,8560329705973861367943),(2131,100617462030469),(2132,13577375661930608123952),(2133,100617461874836),(2134,16980025501),(2135,227061969379350),(2136,10330568524684251570196),(2137,154485075001366),(2138,1139514621721690279),(2139,61147003097276738669403987538306531372),(2140,38386973832971925674164232),(2141,153933305774097),(2142,1130507972356915350),(2143,10920936388788704559140),(2144,1860113097994985494),(2145,8191340761509778399382),(2146,633902377916684146285315596408),(2147,3837386685925653028889),(2148,463918594066292761),(2149,77379554490089513927573649),(2150,77379554481075717401714808),(2151,3023159),(2152,1842030526073356337),(2153,9334867748498441519252),(2154,1008898683628757088),(2155,92369916469353),(2156,124807321936025),(2157,1022608598670481767612419940439),(2158,9371770231199187894398),(2159,1153060608063275196),(2162,423386195406520339),(2163,1540282755445891079),(2164,9408979015305954599074),(2165,436900843653111828),(2166,8523265057398753345686),(2167,66523205148692),(2168,5192923322692747408753945948192913),(2172,9408965504507206820030),(2173,8117414157133615865989),(2174,139650057355385),(2175,25233924137),(2176,178127125389316),(2177,1540300898059345987),(2178,8523233532201361793186),(2179,98966248038424),(2180,206720266993785),(2181,8191286718314249896081),(2182,62568921720526574835605640),(2183,139103389196452),(2186,42041521160447763117987426536090140695),(2187,123157382897760),(2188,12618716926699893350422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539748,get4 s2539748 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539748 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd4195829b07d5 0x1b242b88a848537 0x25cc3e38e71075a 0x1a040b2870b0e2a) (w 0xf8c4e088f9120a 0x4d4347903f2106 0x41321f1c0cb203a 0x228c4b149178af2)) (q (w 0x25f448b870a950b 0x25d2542ca851272 0x43a461f9061075a 0x228c54289c112ae) (w 0x4d434783e307c2 0x407446c80cb203a 0x1d6c38990b087c7 0x385c83f49759182))) (q (q (w 0x2a1609a89750abe 0x12842b98c1708a5 0x2b5c8758615099e 0xecc3a082fb00f2) (w 0x1f944a98e71075e 0x1c4450b89730f1a 0x24e40b2870d0e16 0x25244608901150a)) (q (w 0xf8c80e80cb026a 0x1e343f28bfc92a7 0x307c03981670e22 0x269c7dc8403071a) (w 0x4d44ba8e71075a 0x1b542d388c107c2 0x30fa4bac8a30abe 0x27044ab90e920c2)))) (q (q (q (w 0x25bc73883ad1cfe 0x4d4347870b12e6 0x24e485888a307c2 0xf8c80e88c112ea) (w 0x39fa065c9530196 0x32c46c43e392de 0x133c78f40cba03a 0x20ec33d884e92a7)) (q (w 0x28f2065c0cb12eb 0x3fea51ece171a72 0x4421e4a858cd6 0x2e7e5cf885c97fb) (w 0x18647998fd715cd 0x3672573c8ef1146 0x172c734887d00ba 0x18443304c178c32))) (q (q (w 0x2e7c33d8ae69a73 0x12d45fe4ae78d56 0x2ab420d85fd0bf6 0x19b4342868309fe) (w 0x2b9c5cfc6190b96 0x1ac42e586191f36 0x77460b4ae78abe 0x19bc67389d097fb)) (q (w 0x25bc4ca8a7f0cd6 0x29fe78e8e6893a3 0x32c07b810115cd 0x157c5cf4ae78a06) (w 0x367633d886e99cf 0x2b9c738c67b1271 0x3c760808d9c95cf 0x427c0ee82871ee5))))) (q (q (q (q (w 0x3c7433d88ef1146 0x1032796c0cb0abe 0x106c2398011002a 0x3efc5114f73883e) (w 0x2d1c5078627045e 0x3e6e17d856b0a4e 0x3ec08180671da9 0x3dc86a8f9a80cf)) (q (w 0x40443388b91272 0x23e488487f90e6a 0x2b9c79688e71272 0x23ba573c0cb0a06) (w 0x2b9c2bc867b0f4e 0x436c104889a8f4f 0x19b433a85d11716 0x15ac5078501131e))) (q (q (w 0x4ac1d390889dab 0x27464e887a10d56 0x169c28185271da9 0x3b147ee81689dab) (w 0x40c3b4870b00ce 0x24044608ed501f6 0x19ec47789491232 0x1e9c08080f71b3a)) (q (w 0x27223d3cae70196 0x114420a84211d7e 0x105475f49c988a6 0x104214887d089e) (w 0x2724265845f0dda 0x102c28349c98a06 0x16247b9850095cf 0x21f421b85b71dab)))) (q (q (q (w 0x172c30c8e69182e 0x157c358850303ba 0x39a607b810110de 0x3cb6034842912cd) (w 0x32c33d8e6911dd 0x39a63d386b10db6 0x30412b815500c1 0x3dcc206808d086e)) (q (w 0x2c2c27f80a3013a 0x2e6c33686830372 0x1032051c89b0726 0xc840aa84ff083e) (w 0x28c5c58bd10cea 0x164c76a40a383ba 0x3dc060c0a30b6e 0x40443788a30abe))) (q (q (w 0x1b6c734867b11de 0x1e9e06587a70d62 0xf7c355863519cd 0x226e0fa8fb887bf) (w 0x3b644b483bf21e1 0x149a673c39f0372 0x13fc5078ce703ea 0x15ac6dd86ab0cda)) (q (w 0x23bc451886f073e 0x40407b85030cf6 0x3312673c7a70196 0x133c30a85271676) (w 0x32c07b850302c2 0x261c46089390ad6 0x2e442938b3a998b 0x1e1c59dc0790c2a)))))) (q (q (q (q (q (w 0x261c4608cc50f42 0x21bc81e89390ad6 0x339c36a867b11de 0x140c08087a707c2) (w 0x305a3d3c0cb01ee 0x1ac403a881b03ce 0x261c30c89c8930f 0x3dc28185710afa)) (q (w 0x3fc07c88cb11aa 0x25bc2528a7f151e 0x369c30887ef0fee 0x272642d89878abe) (w 0xfa45a3812b1791 0x1dcc38a873502d2 0x41bc17d87f900f2 0x32c4e488ad2212))) (q (q (w 0x1e9c46488d9118e 0x2ff42b88a7e9393 0x140c6d387ef12de 0x8bc5a34a7f8d62) (w 0x1fbc2b8873513a2 0x41bc05182fb0ff2 0x3dc53f88ad2212 0x2324463887b0196)) (q (w 0x27243d3855f11b2 0x9c61388da68147 0x234446c89c98af2 0x424a051c7a70146) (w 0x34a426f89d18266 0x1c541f583e906f6 0x442417d87f90ee6 0x232c46a8987115a)))) (q (q (q (w 0x261c53f885a930f 0x157c4c3885b0182 0x1ac406580f70db6 0x236446488c710f6) (w 0x3cb2051c0a30f4e 0x3edc46840c18266 0x261e1f0887b1e42 0x234253fc87b1f6d)) (q (w 0x261e4c38a7f04e2 0x1e40f4911502d1 0x3c841384a7f915a 0x1fe438a8a7f11a2) (w 0x236446389872212 0x28e3d380a307c2 0x15ac34184e51589 0x19547688d908f4f))) (q (q (w 0x2e406c809f1012 0x18647f18b9b060a 0x7742b588a30b96 0x29f42b887a713f6) (w 0x20b44378e170eb6 0x24e41da8135201a 0x24e40ee8f8b0492 0x4d41da900d105a)) (q (w 0x1424451886f0ad6 0x4d470b875b14fa 0x385c3ad8a7d1cfe 0x261e09a867b1202) (w 0x19c13182352115 0x342c39887690652 0x385c17d875912e6 0x19ec4a489011182))))) (q (q (q (q (w 0x238409a80f7130e 0x3ec08181010676 0x98e09a8e7e80cf 0x369c194ce730fdd) (w 0x23644648759876a 0x19e05180cb00ce 0xf7a016c2110059 0xf7e2b5839f0daa)) (q (w 0x4d435886f12231 0x1140b449878af2 0x261c1dd86f51d86 0x238409a89170e16) (w 0xf7c49c85790676 0x1162f1850304be 0xf7e1cf86d51135 0x20b41fd83071f15))) (q (q (w 0x261c1d68aa303b6 0xf7c49c839f026a 0x1e8438588a30ad6 0x23041ef89390af2) (w 0x228c437856b008a 0x19c09a80f70cf6 0x3ec08181010146 0xeb473940458196)) (q (w 0x369c3f781e92092 0xf7e2af86d510f6 0x34e43158b9f0d4d 0x15c435985c50982) (w 0xe74194855f0a06 0x1f9482681e907be 0x1b546d387ef0fea 0x245c3f7432981ee)))) (q (q (q (w 0xca619488d11b4e 0x1c541efcaff1159 0x236419491090ff2 0x28c09a8067008a) (w 0x2f3c13540458196 0x1c4c398877100cf 0x1e430a81690e22 0x245c4fa40a385f6)) (q (w 0x1bd61f187ba8653 0x226e439847110cd 0x245e2b5867b20fd 0x21724c3c4e51ee5) (w 0x2384016489b9136 0x19ec4ab402d8676 0x367448b8e7093eb 0x245e0658101008a))) (q (q (w 0x27d253fc2cf167d 0x298454149f5808a 0x3f0c37186ed0fae 0x149c2bb8501082a) (w 0x18442678a8904e2 0x1fdc4e585a70a06 0x3f5a541c7f50fca 0x19ec1ed834b0c4e)) (q (w 0x140c2938a0f0cea 0x3c742b580f70b4e 0x2a8e065891713ea 0xc1405c83dd05cd) (w 0x7647c586530492 0x1b343288f72958b 0x40344c483ad0ae2 0x28c56288c09313))))))) (q (q (q (q (q (q (w 0x240409a8989105a 0x2a8c33d88a311de 0x149c507850109ca 0x1a042d380f70a06) (w 0x245c78e8a9b0ad6 0x19a051c9f50196 0x5a2033c7730e6a 0x2a0c6d349179a06)) (q (w 0x27d631e8b069313 0x232c07b85e31311 0x234406580ff01f2 0x21ec02288dd202a) (w 0x2a224c4c0a311b2 0x14f4541cda71a6e 0x405446889891547 0x236443d804511ba))) (q (q (w 0x159c79b49898146 0x22b4562881a967f 0x272c3f28b3b1b9a 0x369c3fb87f5151e) (w 0x405446886810c22 0x2a6c464856b10f6 0x140c4c4885b11b2 0x11446e80cb01ee)) (q (w 0x155c59f40458146 0x26261ae83a88197 0xde01b803101a9 0x1c2259dc419089d) (w 0x371c27f4b3f8546 0x14225e4c483090e 0x1c9c51e4bcf8afa 0x7647c54a3d8e76)))) (q (q (q (w 0x16c43838c7c97fb 0x1144ba4c179d82 0x1854013909c808b 0x31f617d8e3492eb) (w 0x428a662c54713ed 0x3c7a673c4cf05f6 0x1a9c2e4862b0982 0x19ec40b90329a07)) (q (w 0x355426e4d91849a 0x15c40f183610b82 0x246c292855f0232 0x1ad2734c11d021a) (w 0x83c8878e691f0e 0x265450b85cb0656 0xfac3b4876b12de 0x246c460825705f6))) (q (q (w 0xddc6c8867b12ae 0x367407b810d023a 0x36460228e710232 0x367617d82ff1031) (w 0x3f5271ac1f91c6a 0xc7c5794e698a4a 0x42f41a886ab0d4e 0x1147348e7095e7)) (q (w 0x2fa47dc4d919b22 0x3dca5e9c6d517a6 0x281e3418a07086e 0x228c48081fb17a5) (w 0x205a5e9c55f0cf6 0x364408e8bd30cf6 0x376c4804bd3808a 0xa52768c5250cf6))))) (q (q (q (q (w 0x19ec480881703f6 0x14945e98d411da2 0x9a214acd91008a 0xa547384bd380ee) (w 0x18c03d8b70852b 0x288c7228415133a 0x18446d387f7151e 0x1f9c12b852511b2)) (q (w 0x288e022810d023a 0x2f9c273841f0fcd 0x351c02285251a82 0x14945118be70cea) (w 0x51414a88d1008a 0x39541a44295808a 0x2dc608e8dd09447 0x26726a3c0b301a9))) (q (q (w 0x13742e0499d80fe 0x15c42e5910f06c2 0x78c6aa899513aa 0xf944d48769041e) (w 0xddc4ce88c105f6 0x23bc48d886f076a 0x47408c867b12ae 0x14942af80f7021a)) (q (w 0x11429282951d06 0x26a605a80d2933b 0x3db26c8c6d51f71 0x1b5470885c9146a) (w 0x157c33d890103f6 0x26764ce80450a4a 0x44226e8c8991ee5 0x355403f8d9d17e6)))) (q (q (q (w 0x4743f3852502ee 0x231c1da8045021a 0x1140f188dd11b2 0x172451a898a82ef) (w 0x232450e86d51c22 0x114292855f02ee 0x14947418295133a 0x19ec48d4177808a)) (q (w 0xa56086811d0286 0x350433d841f1235 0x149414a8be709ce 0x5dc0228143008a) (w 0x50c5b887e6852b 0x5dc14a8525027a 0x39c44684177808a 0x1034722417782ee))) (q (q (w 0x5414ac4730822 0x40c414b498b8016 0x28762db81d2933b 0x41ec35690411fdd) (w 0x172c1a890bd063e 0x19bc342899c96e3 0x267635786ab0c6a 0x39562ab84e509f1)) (q (w 0x39e2738d05b20c1 0x39e62d18fe7187e 0x283a10bc023042d 0x418c1fe4e8381ee) (w 0x13de27b85de9da3 0x2e8a76ac0751059 0x19da5d1c1e1023e 0x82c106847309ca)))))) (q (q (q (q (q (w 0x104409484fe9e3b 0x11cc00a800b0022 0x39da796c6331ee6 0x5aa73bc68107ba) (w 0x1d3c0b54cd599aa 0x36fe2b58dbe8e9f 0x3b32587cb0f08a1 0x36da7c3c5570ace)) (q (w 0xe641984f8b879a 0x1e6a7cdc2070416 0x3f0e7c78fb99e72 0x38327eac441097d) (w 0x41843478f870cf6 0x23e449e889320b6 0x161c421898a9c1b 0x18cc2af85251c22))) (q (q (w 0x8dc37948439c92 0x3c4c87488d311c6 0x19ec7c9887b115a 0x161c1f086b10d1e) (w 0x39244218f2d0c22 0x262e2af89b11536 0x36ac4d28e051311 0x14942af89af09ca)) (q (w 0x26a603d89a89313 0x7ec44c4dab88de 0x195c7c54e058a4a 0x2fa433d887a9f17) (w 0x157c4d789b11f16 0x260c4d290969fbb 0x16fc0f784af1b66 0x260e2c885251132)))) (q (q (q (w 0x195412a84370c01 0x3fbe1cc90fc9b67 0x1ac4347867b1225 0x18f46f685e69ff7) (w 0xf0c46988e30d96 0x218c33d887b21d2 0x19ec7894ded9362 0x26c435883e11bda)) (q (w 0x3cb42c38ffb0c22 0x392454d89b11086 0x19bc19848438abe 0x37b61cc89fd044a) (w 0x1032789c0e50251 0x123c08683071352 0x36fc27d803b17d2 0x139472a86ab1d7a))) (q (q (w 0x28d426e88090d06 0x14940fd8e050b92 0x39124d4c8a30abe 0x361c35585d10cda) (w 0x16447ce4e558abe 0x371c7224ebd9c92 0x371e2af8f731e5a 0x447cec4730821)) (q (w 0x2cb4313866d211e 0x157c7b98dc71c8a 0x185430388ba9b8f 0x16462c8901a9ff7) (w 0x259e4b38e41161d 0x32f2720c05903a5 0x151c2d9501b9122 0xfa2819c4c9203b))))) (q (q (q (q (w 0x406c1d9903d85d6 0x137c8728f64a037 0x40f61db903c9ecb 0xaa81fc3991ac1) (w 0x36a824c0d9056e 0x15c47be504d85d2 0xf0c32b86caa0c7 0x3df2837c39d17d2)) (q (w 0x20427bec6571f2e 0xebc457507b953e 0xbdc2668c6713ee 0xb0c45988bd118a) (w 0x420e1678662a0ff 0x22c2844c70913ee 0x3fbc482503fa07e 0xc340f290489fdf))) (q (q (w 0x3c042828e9ea117 0x424e33d8f20a11f 0x23ec31e8237211d 0x3bcc14b904320c6) (w 0x424c1cc83911106 0x19fc3f787c910c6 0x9c47f785710c26 0x41bc79b4ef3a07e)) (q (w 0x298a7f7c39910f6 0x220c4648c471efa 0x16b42b8867b1fde 0x184c33f87f71396) (w 0xe3405d908a9efb 0x24144558c4d1062 0x16cc26084d51efa 0x184c33f87f71396)))) (q (q (q (w 0x14f42b585570ace 0x4122626d03f1de6 0x41847564ef389b6 0x22c4462905b1346) (w 0x3a643314f7d90ee 0x3a661e786cb0c7a 0x3a6429e85711a69 0x1a0435589d30c56)) (q (w 0x1fdc3fa89cb0fca 0x31347be86130cfe 0x23247cb8bfe9d33 0x18cc33d8e991106) (w 0x20c25ffcc4d13a6 0x43c25dccbb91aa6 0x18d44cf8bb903ca 0x354e45586af0c56))) (q (q (w 0x14f440a8b891061 0x1fd44e587e51aa6 0x3df4455867f0fee 0x31345ff890520d6) (w 0x95c1a44b899392 0x313673b86c897ff 0x3bca6a9c2371d3d 0x36744c881df0c66)) (q (w 0xb6432b8caf1d5a 0x22ec36586051cfa 0x9c42b8904307ba 0x19ec4568ae514c6) (w 0x231443b836b1712 0x143402684de9d33 0x1c544b786f912fa 0xbdc79e87f90fde)))))))) (q (q (q (q (q (q (q (w 0x4d465782910cfe 0x1be616d85fa809b 0x41cc2e586530d8e 0x22ba779c6030c0a) (w 0x2164779804d17be 0xdac6b08ae514c6 0x1a0445e88771166 0x272c80e404d9072)) (q (w 0x41fc1d787f713ee 0x32bc148867f05ee 0x298c42c82bf1de6 0x319c4578d6115ca) (w 0x1342b885770ae6 0x22f446286811d32 0xdac5c488b310ee 0xbec3098cae809b))) (q (q (w 0x319c4e4804c98cf 0x1aaa026c36b1712 0x272c4628681109a 0x16b2426c67f0fee) (w 0x18ac29e86630402 0x80634089d30d56 0x15dc2b984cd2111 0x3a6629e85ad0b66)) (q (w 0xdec46e89f109c2 0xd54476868f18fa 0x210417d83ad0402 0x18ac4a94ef382be) (w 0x21cc2b586af12a7 0xbec1d682011de6 0x25f416782849de7 0x138431580f70cc6)))) (q (q (q (w 0xdec46e8e990d5e 0x23b438a868f18fa 0x3bcc429892106aa 0xfa41d6820118ce) (w 0x1f9417d87f90ee6 0x19fc3fb89cb0fea 0x21cc57290fc98fb 0xfa41d6820118fa)) (q (w 0x1fdc4e587f90ee6 0x19fc3fa87e505f6 0x18440268b89109a 0x35d46d98f6e809b) (w 0x1aac2708c330d06 0x132100c5cb10ee 0x47c27f404d9392 0x219c5729116909b))) (q (q (w 0x18ac30d803c9393 0x445a01ec5e32152 0x32ba5c4c04d0732 0x23e417d836b21aa) (w 0x2e2602688b91712 0x198c31e85a314b1 0x19fc17d87f50fca 0x18ac86a88b91c1a)) (q (w 0x1a043558f8713a6 0x31f60268b89127a 0x2cde0f28b3702d1 0x24cc3fa87e52151) (w 0x3b343ed8db30cfe 0x1a0c08981271866 0x138431586350c66 0x224c35786ab21be))))) (q (q (q (q (w 0x2e8e4498ba29c1b 0x14326a9c63f1aa5 0x172c09a83431dd2 0x3a643598e729d33) (w 0x1d7431586630c7a 0x1f943f7896f0ff2 0x354c499867f0fea 0xc1c4134e99826a)) (q (w 0x267c14b80730802 0x13dc107822904d6 0x3a64354866f0d0a 0x2cdc6a989330b96) (w 0x1cd438a8893026a 0x2e8c423867f0ff2 0x34f40b240739c1a 0x8a407b8265077e))) (q (q (w 0x239c7818fad041e 0x1c54449868f00e6 0x211c33f87f90e6a 0x1ce47c88d11746) (w 0x4d459b90130801 0x19fc3fc87150eba 0x3c0a59bcba3108e 0xba459b88e71da2)) (q (w 0x1a3c33d88d100e6 0x2e2486a88b91126 0x1ce02688f918fa 0x29e608f814514f1) (w 0x2cde1da82fb16ed 0x3d925bbc11f1e75 0x198c44886b321ce 0x1f941f4903d07d6)))) (q (q (q (w 0x1fd43b9871512de 0x211c33f87f90fde 0x242c3158b3716ee 0x2fca59bc2fb126a) (w 0x9625d1c67f076a 0x1fe47c78fbf0e6a 0x8ac5d188e70cfe 0x19bc27b820f0452)) (q (w 0x383459b86a90cd6 0x4354449867b11a2 0x1cc17d8c7d1712 0x1344e4804d1172) (w 0xf9c17b8f3c809b 0xbbc4f2407387d6 0x1d14039836b1122 0x40cc2bb857304b3))) (q (q (w 0x22f445984cf04e2 0x224453f86ac89ef 0x1aa665783e906d6 0x3fc0b5801b0331) (w 0x279200dc71d0e2a 0x1aa41b58745099a 0x6c04a49c9995e 0x153a04ac357033e)) (q (w 0x1ec0b7419f8e86 0x1b60368c0c8e87 0xfaa53fc995191d 0x2722178c37b05e2) (w 0x1fe43b9853d0a82 0x1fd43f287f71396 0x2c5c13849c98cfe 0x13445885030da2)))))) (q (q (q (q (q (w 0x15e46a74b378b4e 0x112c03884189713 0x1c22557c4cf155e 0x109c791864f0506) (w 0x1cf43bb87d7155e 0x133c75886210e72 0x1f943fb8a8f1b72 0x15cc557c67f0fea)) (q (w 0x1a3c77585790aee 0xe7c5394ba3966e 0x21cc4558bb9185e 0xd4c7058ef1120a) (w 0x3c8c3eb87370dc6 0x3bfc0388261084e 0x116c22a8f570896 0x11f4819857108ae))) (q (q (w 0x18f433482f305da 0x13342d984810cc2 0x1f945d18ec10af2 0x1fd43ae8a8f1396) (w 0x13433f87f90fee 0x2cdc30b8b370b4e 0x17842e5861a84c3 0x1054315820f0bbe)) (q (w 0x1dc5db866904d6 0x19ec469445785fa 0x2c1c27b88ae88b7 0x1a3c2678eb10c7a) (w 0x272c3fc877304c2 0x19fc3fa87e50fee 0x2abc340815f1082 0x1fdc4e590330d1e)))) (q (q (q (w 0x15dc2bc85710cfe 0x13436d82710ae6 0x13de13083e10b4e 0x2cde2b985410b59) (w 0x1d045d1c7092105 0x131c1f4837b06de 0x1dcc17d8c671812 0x16c43fa87e50ff2)) (q (w 0x19fc3fb89cb1d82 0xdec5d18890976f 0x2ff475388ba9747 0x216440c84270232) (w 0x11f478f844b10ee 0x2ee629e86810902 0x2ee40cf86211d61 0x210434784cf0b66))) (q (q (w 0x15c42bb857302be 0x1b6c3408dcd04e2 0x9841f085a7009a 0x1f943fb89cb151e) (w 0x13de27b867f0fea 0x5a428680471901 0xd5c00d8f6102ca 0xbdc44889f70522)) (q (w 0x30243a286a905de 0x1dcc34788bd1072 0x1fd43f287f90e2a 0x25bc5739033166e) (w 0x131c2d6853d0fde 0x19fc3fb89cb0b62 0x1aa44768bb68d53 0x1fbc4b7868f15ce))))) (q (q (q (q (w 0x272c59b87f50fca 0x22ba354c67f0fee 0xbbc583889100e6 0x16cc75889c90c7a) (w 0x1f943fc87730d1e 0x22f43a286810fea 0x1fdc4e590331166 0x25414849c98cfe)) (q (w 0xbbc17b889113ee 0x1bec3a287f90e3a 0x1fdc4e590330e72 0x2e8c1f440958cfe) (w 0x27242d48095195e 0x22cc45e88390e8a 0x40cc3fc87730d1e 0x1fdc4e586811b9a))) (q (q (w 0x15c433f87f50fca 0x1a043548577155e 0x2cdc81986db0d62 0xf842d3804d0d1e) (w 0x19fc3fb89cb04c2 0x3a9c5cd409589ee 0x59445d809d01ee 0xba4282842701a6)) (q (w 0x11f403186690896 0x67c0598f570902 0x189c54184cf0f32 0x20640ec8527165a) (w 0x2164340856b1b9a 0x21dc45e8839162e 0x169c281868f1166 0x2a3c3fc871504c2)))) (q (q (q (w 0x1fd43f287f71396 0x15c404a84f70cfe 0x13de13885730aee 0x99433182371c31) (w 0xa943b287dd077a 0x30243a282830542 0xa0e26683552112 0x370c09586351f9d)) (q (w 0x21844108a8d0a16 0xa0c20588e11112 0xdac34089e51b9a 0x23b463386db07d2) (w 0x15dc2b984f705f6 0x25413885710af2 0xf842d3804d0d1e 0x1fe439a877304c2))) (q (q (w 0x1fdc4e587ef12de 0x25633f87f50fca 0x252130c5471901 0x150460440958c22) (w 0x403a141c5b10b5a 0x1d1403988910766 0x21c30c8e60877b 0x13de409885b10d2)) (q (w 0x189e1fd83ad18b5 0x2372068c13701a1 0x1ca354ce931ed2 0x40cc12c46fb9122) (w 0x39dc3654259899e 0x112c01084188ecb 0x34dc33f402188a2 0x10ec8298fa29043))))))) (q (q (q (q (q (q (w 0x3a9c808841f081a 0x1a047bc90d314ca 0x2414112811f062e 0x238a430c8c91106) (w 0x3d6443d881b158a 0x11f4225842709ee 0x1a3c12c89df033e 0x14f4340815f1082)) (q (w 0x2a3c6e68c570b66 0x1fdc4e587f50fca 0x218433f87f90ee6 0x15e433d85a70d52) (w 0x15dc2b985030ae2 0x13de340809504e2 0xcd4439866f04b1 0x23744f882251706))) (q (q (w 0x1f9426784f712a2 0x1fdc3fa87731396 0x1aa4430867f0ff2 0x2542d385030cf6) (w 0x15e42b8815f1082 0x96613885730aee 0x13de010875f1dc5 0x1ee2354c44b08fa)) (q (w 0x1b3420f82d91f7a 0x434c7bc83dd14ca 0x231c4f58225062e 0x3822430c68110fe) (w 0x286c1268b19063e 0x2c1c79490d90696 0x19ec43083db028a 0x9c42b880950d02)))) (q (q (q (w 0x27c472d486184b2 0x2184479867b11ba 0x9c42bc809504b2 0x1d141b6807284b3) (w 0x272681983bc90c3 0x67a4efc1350f65 0x14324f5c6610902 0x2352532c5b1088e)) (q (w 0x2992546c8fd12ca 0x3e437290331dc6 0x2b1440f4aaf803a 0x14f444188fb10be) (w 0x111c79085b312ca 0x3c6c2858c1900ea 0x39445468aaf0006 0x5940b480f7003a))) (q (q (w 0x259609a833b11c2 0x15ac61e89810a01 0x2b162938a8d824a 0x1c544b789cb12c9) (w 0x1fe43f787f70eba 0x1a3c33d8f930cfe 0x25963588259012a 0xcec4708b371391)) (q (w 0x2b161d28ac49707 0x9c42bb8b831066 0x169c281884b1076 0x272c3fc8773012a) (w 0x9644b2867f0fee 0x25bc53249658cf6 0x19fc3fb89cb0fde 0x2e0e2678c5694cb))))) (q (q (q (q (w 0x272c3f7896f155e 0x2e8e3fa87e50fee 0x25bc285804511c5 0x27ac2d948e38fde) (w 0x1fd43f287f71396 0x21ac5e684cf13d7 0x30841d688e3158a 0x15dc2b98ba30006)) (q (w 0x394400e8a650ae2 0x259409a816502d2 0x2542d385030d1e 0x1c543ae868111c2) (w 0x96419d867f0ff2 0xc3c313486b8cf6 0x20ec1cc907b03ca 0x1fbc3fb89cb0cf6))) (q (q (w 0x15e441f80950cfe 0x189e12c886b10a6 0x2abc43982e121f9 0x15e44a888ab120a) (w 0x5a407b8e510a12 0x1c544b789cb02ca 0x1fe43f787f70eba 0x25431381350cfe)) (q (w 0xb86435833b11c2 0x179442486191bed 0xed477e86bb0a0e 0x21ac04a88530af2) (w 0x19fc3f7899512de 0x2b92313c25905c2 0x21cc33d88dd0db6 0x5a44a88e51155e)))) (q (q (q (w 0x189c09a816504c6 0x1d7438a896f1396 0x19fc3fc87ef0fee 0x238443582e107c2) (w 0x298a170c5a70676 0x189e18c83a318de 0x25441b886b9f02 0x238e1708259107a)) (q (w 0x288a4b2c1130fb1 0x3d0c4248a23849a 0x20ec18c88e310a6 0x96441e80950cf6) (w 0x96488348e385c2 0x243479c896494cb 0x214c1ed8a65214e 0x25434788e30af2))) (q (q (w 0x238e1708259107a 0x9640228e6308b5 0x179c3408bcc921b 0x102c470892107b6) (w 0x27ac8198eb09243 0x1fdc4e585730aee 0x133c33f87f50fca 0xf6c34086cd0c7a)) (q (w 0x19ec46388dd11aa 0x19fc3f787c91242 0x15e42b882e10d1e 0x964022845b121a) (w 0x286c85a834e921b 0x25961b58291075a 0x30bc5e24a659f02 0x44c7dc4aaf8da2)))))) (q (q (q (q (q (w 0x237c8538fb307b6 0x44c3cf4aaf955e 0x24148538fb3140a 0x28162b88aaf11e6) (w 0x133c21386a91505 0x23ac33f87f7151e 0x3b3a354c2e11cc6 0xdac3138291075a)) (q (w 0x87455288b4955f 0x28445548cfb01ee 0x1aa4557c319155e 0x281433f87f90e2a) (w 0xb844868e630af2 0x4372354c8e3012a 0x3e3c79c4ac5829e 0x429c5628a649747))) (q (q (w 0x15e450286a911e6 0x243417080951cc6 0x440c2b889208d53 0x1fbc4b787c915ce) (w 0x291a354c6a90cfe 0x198442e864f2066 0xbbc356862b151a 0x2a0c29389e50a7a)) (q (w 0x2542d38503099e 0x15cc2bb88eb04b2 0x1a042b88ea714c6 0x272c486887f11e6) (w 0x19fc3fa87e50fee 0x1aa44748c9711be 0x9661708eeb0af2 0x24862b5812517f9)))) (q (q (q (w 0x2c8c10e8dcb0691 0x189c0638aa911f6 0x1a3c80c831904be 0x1aa474888fa818f) (w 0x31c5118095121a 0xc6404a86a905c2 0x1c5455740c7921a 0x1aaa313c67f0ff2)) (q (w 0x392c4b289471502 0x189c36d8b8f0256 0x26544e585ad0a7a 0xf8433f87ef0fee) (w 0x1aa447185a7018e 0x31e04a890d04b2 0x189c4a38ac51c95 0x429c0638579140a))) (q (q (w 0x238c170809504b2 0x1fba063c6a9121a 0x243c33f8e4b160a 0x1aa4063840b11c2) (w 0x2563088095121a 0xe4418d89810ced 0x234a063c68120da 0xed414842598c16)) (q (w 0x102e2138aba85c3 0x43ba313c095222d 0x7a445846a981ee 0x24367768f0091c7) (w 0x2ddc07b90ef108d 0x189c1cc890d1f5a 0x1a3c75d88f90c7e 0x25421388b9009a))))) (q (q (q (q (w 0x1d842138c3a921b 0x19fc3f787c9012a 0x1a7c2f04761864e 0x9ac20a820f0a02) (w 0x1e4354840b0a4e 0x2a3c313876102be 0x1ac43fc87f70e6a 0xf8417d86db0cfe)) (q (w 0x24cc02688b9121a 0x186c30880950a06 0x243631f8d208ec3 0x3f744c54965918a) (w 0x262e31f8df49303 0x43f4502c67f0fde 0x311a511c6111302 0x218c31989831312))) (q (q (w 0x291e2af8e49135e 0x24147a185711b35 0x29962af8525148e 0x20fc8638a050945) (w 0x184404a8a2314ca 0x128e6b0876108b6 0x1b5475d8a0511f5 0x184404a84a31447)) (q (w 0xeb40e844a38ec2 0x30c35b857111c6 0x35d4619863f1e86 0x157c43b88c51ede) (w 0xeb40fe840091c7 0x42a435b82e917b6 0x238c35489b30c7e 0x18cc31a8113031e)))) (q (q (q (w 0x26c4572868f09c2 0x361c31586830d0a 0x1f943f789950732 0x19b44d2867f0fea) (w 0x1d84251855f1c3e 0xefc4b046a98c22 0x42c40b388e90256 0x1e4270863501ee)) (q (w 0x1aa445d88971092 0x269433f87f90e2a 0xe6470f8d870cda 0x128c3b0855f0c22) (w 0x3dd42c38ebc8d53 0x238e2af86811372 0x15c44d9c1e70b89 0x207c47189051e86))) (q (q (w 0x323446f84c109a6 0x2a3c532883f218e 0x23ec213867f0fee 0x157c30886a91162) (w 0x25451184a30ec2 0x3dba251c7610c22 0x218c31989831312 0x1aa62af8e49135e)) (q (w 0x26bc431c36b07d5 0x38c2511c2fb11c7 0x22642e48d03146a 0x38d44394a658abe) (w 0x149446e8a6503de 0x3acc14c909094cb 0x129401e90a91c52 0xbec5118a650c7e))))))))) (q (q (q (q (q (q (q (q (w 0x1fe43b9855f0d1e 0x1fd43f287ef132a 0x21046b091070cfe 0x37147c6403d8c22) (w 0x1fbc3e489650d1e 0x84c7a94a23884e 0x2d2413588cd0472 0x323423b82fb140a)) (q (w 0x36e486380790816 0x1a3c2138c191446 0x25bc3fc8735012a 0x19fc3fb8a8f0fde) (w 0x18443b084a3007a 0x4ac75a8d9c807b 0x3dcc85480c30ae2 0x10344ad87b3031e))) (q (q (w 0xe44531862b083e 0x350427384e5118a 0x26943548895131e 0x21dc41c811f0a4a) (w 0x25bc57283e10abe 0x47c43188948187 0x1aa617d87f90ee6 0xf9431e83ad1b81)) (q (w 0x26bc315836b0cc6 0x157c35488531c92 0x1fd43f287f90ee6 0xa941f546a985f6) (w 0x38a4759847b0e12 0x11ee31f84a52152 0x210406182fb0d52 0x26543fc87730d1e)))) (q (q (q (w 0x19fc3fa87e50fde 0x22567b0877c8187 0x263e03681690832 0x42a41358eb3167d) (w 0x226c17d84c50c7e 0x102c6468477131e 0x288c6dc90c700f2 0x265454787e50186)) (q (w 0x1fdc3fa87150e6a 0x109c33f87f90fde 0xf457280950d1e 0xf625187610c22) (w 0x3912061c7c912c9 0x18ac20a85d90ce2 0x3d4a4b2cf1f0896 0x9ac26582390052))) (q (q (w 0x102c511cc8d1692 0x29962138c1900f2 0x20c42b881f90b81 0x259426084d312b6) (w 0xbec53288530a4a 0x1fe439a84270abe 0x1fdc54787ef12de 0x36e433f87f50fca)) (q (w 0x259417d847a92cb 0x26543f280c31b72 0x1fe43f787f50ee6 0x1b3c308868f0cfe) (w 0x128c3b0861b007a 0xbec2af88e2807b 0x11ee01e845a8187 0x135c06d82d70621))))) (q (q (q (q (w 0x20a405b807b03f2 0x2fd47b98bab122a 0x19c42728415083e 0x11ec08f89a51a82) (w 0x157c30d88490a4a 0x225c45d84a307c2 0xf433f87f7151e 0x3d9a05bc6110ec2)) (q (w 0x22a20fccf1f1a8a 0xec41db834f1d6e 0x388447483e9075a 0x24fc48788d30422) (w 0x2242188c8bb05f6 0x40f477f847b89be 0x21a44c790ef07d6 0x7e42658311197e))) (q (q (w 0x2d24135822f041e 0x30c4a380b700f2 0x1cd44b78a8f0fca 0x1fd43b9875d0e2a) (w 0x19fc3fc87ef0fee 0x22ec487893f05f6 0x186c3b084a3007a 0x1394563403d8c22)) (q (w 0x3a6c6fc8666816f 0x30e31f87f50fca 0x26040fcca47107d 0x30e061867e8623) (w 0x21ea251c9f110a5 0x49c3ec47619f36 0xed44158dc49153 0x26543fc875d026a)))) (q (q (q (w 0x44c869482b8fde 0x3ce47df87db1436 0x3f12471c893214e 0x238e44988e307ae) (w 0x11c643f84711155 0x25960b284df0df5 0x26062138c191e11 0x7e4421cfdd1085)) (q (w 0x26247b98d4083f3 0x26bc36785251306 0x27c672486350abe 0x43408e80110529) (w 0x14944f889831312 0x18cc2af89af0d9e 0x17b214ace490c6a 0x18fc3e48d83067a))) (q (q (w 0xb647de4983884e 0x166c20f86cd0fb6 0x40447c38ecd09fe 0x243449e498987ba) (w 0x19fc3f787c91312 0xcd4869866f0cea 0x89408f8bad221e 0x224c42388d1062e)) (q (w 0x25401e860b0cf6 0x7e42518f169313 0x383a0fcc0951d76 0x19ec4c481f91306) (w 0x1f2c35b49838c16 0x26240fc863f1306 0x23223e5c60b0cf6 0x38440f18dd701ce)))))) (q (q (q (q (q (w 0x7e47a187cb0ae2 0x14942af867b04be 0x3a82073c03d1312 0x128c46e8be7044a) (w 0x26546f441f98a4a 0x7e24c1c7ef0f97 0x39c1f08295140a 0xf44c4860b0cf6)) (q (w 0x7e636a8dec81cf 0x198426089b30fe5 0xf742ca86cb0c7a 0x30cc6d387f50fca) (w 0x392436789b90c56 0x20ec41b855f10a6 0x19fc3f7898b0fe7 0x182c33d898901ce))) (q (q (w 0x35941178fb481cf 0x1fe421387150de6 0x27846d880f70cfe 0x89442a83991e06) (w 0x1a3c47c867b11a2 0x36a24c4c0951126 0x224c43588e7084e 0x21ae04a867b11a2)) (q (w 0x20ac471c8e311cd 0x19ec468886b127a 0x182c04a89890cfe 0x7e47db88c69057) (w 0xe8c7e1486b8ec2 0x396c8538f810226 0x21ac44188c911be 0x20ac2af84271b52)))) (q (q (q (w 0x184401e80e70cf6 0x26264b789de90d7 0x1ca437184df15e9 0xb1c1f449b38e4a) (w 0x1dcc4d9823f05de 0x42b444d423f8e2a 0xeb42388fca9137 0x11c67c0836b07ce)) (q (w 0x1b3c2ca8b7b0ec9 0x238443f88f3047e 0x4ac099889b08e2 0x30644c488cd1e56) (w 0x97c04a868f084e 0x1fe43b9882b0abe 0x19fc3f787c912de 0x19fc3f7867b1316))) (q (q (w 0x1844073886b007a 0x269433a8e4c81cf 0x212433d88d3044a 0x39c499855f007a) (w 0x2e8c3e2423f812a 0x434c5548113043a 0x23a48538fc714c6 0x11c644b812b026a)) (q (w 0x24cc2af81f908b5 0x116e01e809501ce 0x4d43b2d00112c9 0x2f7c53188e9057e) (w 0x26bc33d88d3093a 0x243c34789470d9e 0x24cc2af8897127e 0x1c543ae8773012a))))) (q (q (q (q (w 0x116c47d867f0ff2 0x259224ec23f01ce 0x396c47483b51f82 0x5940b480f700d2) (w 0x21a2415c93f121e 0x234c238882b215a 0x1c544ca849d0cf6 0x19fc3fc87ef0ee6)) (q (w 0xf411f845b11f6 0x1f6a01ec61101ce 0xc641e3803917fe 0x23e44738f031f5a) (w 0x23e47d68113064e 0x8fe17e862281cf 0x180425e84b903a1 0xd040c7822f075a))) (q (q (w 0x19cc18e831b0686 0xec41b7829088b7 0x12761da8e7288e3 0x40c2311cdb31cd5) (w 0xad4619482b9ada 0x21ae80a88c4856b 0x32f244dcd4b10e5 0x3e407f8ae30dd6)) (q (w 0x21ac476889b02ca 0xbec793489b8abe 0xce4462820f119b 0x157c44d836b135e) (w 0x1fe439a87150ee6 0x42b433f87f50fca 0x1b3c354489b9ed6 0x1b3c84346a990a6)))) (q (q (q (w 0x23b643b88af118a 0xad2487c36b1829 0x2bd437542b594c6 0x1aa441c493f89be) (w 0x43bc43b886a8d53 0x1aa633f803d0d52 0x24fc18c82570b71 0x5944be812f115e)) (q (w 0x22f46ba88590082 0x16e609280f70e2a 0x21fa435cf9b1105 0x21f6007820d10fa) (w 0x4d44a8876510e5 0x24fa3b2c33b11c2 0x251e0b28891025e 0x23ac4d7c93f0e7d))) (q (q (w 0xdec1778e4b11c2 0xfa40958133025e 0x1dcc0b284710522 0x11c633f87f90e2a) (w 0xe6469d8d670671 0x277e2eb83369373 0x19b433a89f18d5a 0x26e429384fb0a02)) (q (w 0x36cc3ed4a058732 0xc6c114822b052e 0x172c69d8339063a 0x4d457f4a479126) (w 0x28147c38a47108e 0x3eb46d387f90e2a 0x22e401e85030d1e 0x25431388f90732))))))) (q (q (q (q (q (q (w 0x1c5485880e6940b 0x47c4238da70ff2 0xf43478a0501ee 0x39e04a86271172) (w 0x19fc3fc877310c5 0x25445c861701ce 0x3e84753880a90c7 0x18cc31a86630c7a)) (q (w 0x1a0443186ad0c56 0x224c01e86db05f6 0x1fd43f283e1009a 0x22e430b80e70cfe) (w 0x2834366480b812a 0x1b6c17d86511f42 0x202c2b38f870d32 0x1dcc1f0804d007a))) (q (q (w 0x185c073867f0ff2 0x445a026c0951172 0x224c01e88f920e2 0x1fc3ed40e7812a) (w 0x238a34cc3171cc2 0x1fbc063893d093a 0x184434c88470cfe 0x3f8c07386271f0a)) (q (w 0x224c02686191e66 0x13601e85cb012a 0x5dc0af8eef0621 0x39e01e8095008a) (w 0x298c63d85d70d59 0x107c3cd8c471b66 0x139c27288830836 0x26e46a0866d0cea)))) (q (q (q (w 0x1a3c292811f134a 0xc46193855f0b96 0x175e3fc871502d1 0x1e4313c1351911) (w 0x20fc3edc6170d33 0x13841cc880b9162 0x13407383110abe 0x35a419c4863807a)) (q (w 0x218c36a880a91c7 0xf402680e70622 0x185c63a90b09017 0x1f62431c8b1107e) (w 0x1c5485886238c46 0xa5c33f82010ff2 0x1a0c30886330c6a 0xe6470f86af0d0a))) (q (q (w 0x44c09388630daa 0x157c2e5880b01ee 0xf402680e70622 0x3dc38a90b08403) (w 0x19fc36a8c850ff2 0x435c43b88371106 0xc442af8201040e 0x80601e804d01ce)) (q (w 0x1fe438a8a9d2061 0x185c03c83190cfe 0xe6453188b111be 0xc44675855f09c2) (w 0xc9c100868f007a 0x177a270c04d01ce 0x2e2c531480b883e 0x1e6a431c319007a))))) (q (q (q (q (w 0x3ec45b849b982aa 0x140c0c88f8f03ce 0x2c2c4dc9030940b 0x281442f81f31242) (w 0x8fc133881f045e 0xcdc10782290456 0x19fc3fc873510c6 0x237c30880790632)) (q (w 0x33ac27086d51162 0xc44193855f0d1e 0x80401e804d01ce 0x35e41e282b489c3) (w 0x22c4457831918fe 0xa5c8778622856b 0x1a1434186330c6a 0x172c1cc8e1f0d5e))) (q (q (w 0x40c4531899c8c47 0x1e418c81670256 0x1c54311883f11be 0xad430b867f0ff2) (w 0x1a5c2ef42b581ee 0x188e1d68e3b140e 0x1a5e18c82571b19 0xad436a88df0f36)) (q (w 0x157c2708113024e 0xf402680e70622 0x406443f42b58402 0x39c3478201056a) (w 0xa540bb40e7809a 0x80601e8095008a 0x3dac2068db314c5 0x139420f8f7313e2)))) (q (q (q (w 0x3504336867509ce 0x172c292811f134a 0xb8444d42958abe 0x4d419d88e10c22) (w 0x80401e82951072 0xad602680e707c2 0x1fcc188c2fb1b41 0x4d4188889a89c3)) (q (w 0x1fe43b982b509c2 0x238419386110cfe 0x80401e82950676 0xdac02680e707c2) (w 0xf84100855f11c6 0x259a15ac04d01ce 0x79c09980690852 0x227c50f8d9d09be))) (q (q (w 0x22bc18c825307d6 0x22cc41c885911da 0x1fe438a8773117a 0x37543fc43118cfe) (w 0xf8410082950622 0x1342af86110cfe 0xdac15a80e7007a 0xf841008a63074a)) (q (w 0x202a188c04d01ce 0xc6441544e18456 0xfbc3ec47f3915e 0x138448787f287df) (w 0x184433f87f90ee6 0x172c53183110d42 0x13407383e10402 0x1042188c2b5007a)))))) (q (q (q (q (q (w 0x29ec6b68b191956 0xc6414b868507a2 0xf42e588af0fe6 0x1b8c06f83ee87a3) (w 0x178c15f82430e4a 0x174c6004243907a 0xa5c34286ad0c56 0x1c4035822f0486)) (q (w 0xbec18c826b04ca 0x157c01e85cb107a 0x1f943fc8735041e 0xf446dc867f0fea) (w 0xf8410082290456 0x90e17d826a80d7 0x1cd41e888cd00d5 0x8a4115867f0ff2))) (q (q (w 0xc4419c8611041e 0xf841008295056a 0x99601e804d01ce 0x19fc3fc85b91071) (w 0xbec1f442b58c22 0xed43fc8773056a 0x238430886a90cfe 0x3dc01e82950676)) (q (w 0x39c1f0820104ca 0x2f0477b42b5809a 0x43bc41e87d904a6 0xe8c1978a6307a2) (w 0x44c07b803d0b96 0xc461f08201024e 0x5544ce862306a1 0x1ac3ec831904ae)))) (q (q (q (w 0x49c08985cb107a 0x1fbc4ca80f70d52 0xad418886110cfe 0xf84100829504ca) (w 0x1342af80e7007a 0x1fe445985b880d7 0x1ac87786110cfe 0xf84100826501ee)) (q (w 0x1ae01e804d01ce 0x18743918e4f07d5 0xcdc4d9893f06d6 0x3dc07c8133026a) (w 0x1cd4877806d02d2 0x215c3fc87730e2a 0x20dc65f867f00f2 0x81c44490d710ee))) (q (q (w 0xc9c2f1806b0416 0x39c1f08201052a 0x210a035c03d009a 0x2540bb82010da2) (w 0x429204ac04d007a 0x13942088f73049e 0x172c5f38d4109ce 0x47c7b586191e66)) (q (w 0x18c7cf40e78a4a 0x79c05c827f01b2 0x123c6fd881f060a 0xe441d28a63155a) (w 0xb6413d4201882a 0x2ab414b8ba112f6 0xc7418d879b04cb 0x1c54547820084ff))))) (q (q (q (q (w 0x4d46d387f90fee 0x3f8c72d89f111be 0x7e47c285cb0c32 0x13bc33b420190d6) (w 0x420441f827f0402 0x3f8c799886b0c22 0x443c2af81f91f0a 0x39c30c85cb044a)) (q (w 0xf4026806b012a 0x1844170885283f3 0x1c543b2420186d6 0x369c3fc87730eba) (w 0xafc1d282010eb2 0x137c0998d268403 0x1dcc38a8c95113e 0x23ac4798da70ff2))) (q (q (w 0x2ab4100883d10ba 0xdac1c883a514c6 0x8942e586191fc6 0x994206420191c2) (w 0x27c2132c31d0636 0x140c72d8b9f0402 0x31c0fc80e70abe 0x8947c28265009a)) (q (w 0x18647998fe3012a 0x80601e85cb00d6 0x9942ed869d0ced 0x18647f182251f0a) (w 0xdbc51e427f8b96 0x1f947e8829106f6 0xed43fc87f50eba 0x184425188330cfe)))) (q (q (q (w 0x1d8c193825f1096 0x325214ac0f70bc6 0xedc3b98715128e 0x18446d384710ff2) (w 0x20f442e88eb11e6 0x9fc7c088e1052a 0x13bc2068041049e 0x80407b8113024a)) (q (w 0x3e147f18f33018e 0x172c11285db0c56 0x1ac04a80e70c32 0x31e0fc803d009a) (w 0x22ac34085911e39 0x184433f87ef093a 0x7e4063883710fa 0x89488786190a06))) (q (q (w 0x1ac04a80e70b96 0x260201ec03d009a 0x1d1a026c96f0f92 0x1dc41de406b8dd2) (w 0x31e1d889f6812b 0x228c1da8a7911dd 0x12d432c40e792ae 0x42f428e82df0bee)) (q (w 0x7e636486cb0cda 0x2352100c67b11a9 0x56c3ca867b1ae2 0x9fe49488eb02a6) (w 0x8a433b83a3174d 0x1a04271831917aa 0x19e433d894d11aa 0x23ac13f8951113a)))))))) (q (q (q (q (w 0x5aa13fc9491252 0x145214ac71500ce 0xff215ac4e30a3e 0x3dcc757431184da) (w 0xe467b984f8865f 0x5641a543b189c6 0x265431086b7075a 0x2524308867f0fde)) (q (w 0x9fc10083191252 0x1702100c94911d6 0x80a13fc5890aa6 0x11ac26e43d18c2a) (w 0x3fe433243ef88ca 0x79c1f785be88e3 0x23da24ec5550b86 0x340422844a3807a))) (q (q (w 0x1c5454781690b23 0x233a2dcc7f90fee 0xf428f861d8cf6 0x12742aa86831412) (w 0x1aa601e861c8c47 0x1a4122896511c9 0x18f445b816905ce 0x198478f812b05d2)) (q (w 0x1c543f281d307d6 0x1fe43fa83ad0ee6 0xfbc05c8da70522 0x1aac1b585c50982) (w 0x24a448386a70c56 0x1a0c2aa8611057e 0x1d1e17f83ea87df 0x209433f87f90ee6)))) (q (q (q (w 0x298c1b583ef03ce 0x155430886ab111e 0xf443288450d06 0x1a0c3548e1f0946) (w 0x127428f86230aaa 0x19da1f7c49d0a4a 0xd42311c20b041a 0xc34834405f80be)) (q (w 0x5640e984dd0172 0x1194235818d078e 0x155436a85c51c3a 0x13a434186230b0a) (w 0x161c77d46a983d2 0x233c33d892c8eb3 0x1a0c354855513fa 0xba450c46a98daa))) (q (q (w 0xefc48f8403105a 0x228c4a1895700f2 0x2c546c247638daa 0x7a43ac87628ecb) (w 0x57c02286ab073a 0x1b54341855513fa 0x248c46045558d52 0x1554341c6d51146)) (w 0x26a4427455583d2 0xf42aa87598daa 0xefc1ff45558d52 0x1aa663f83990452))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,99515802632220),(13,15975150599754777567237),(16,12102523335812707876934),(18,10920940892388331790341),(21,515044718053547161499015979150),(22,421967749017621098016838501415330152333316),(27,7674732831760427630725),(29,120960776290437),(30,16979533911),(34,1139537711398584407),(38,68623504908037006376961518916325130244),(47,7342659925882862485639),(51,1072087508490764745174706987016),(53,1373656164356964396),(54,1261030437598470149),(57,14906410421716555104311),(70,92369178460297),(71,105564995911824),(74,8681133780854952417782217212092445),(81,76473081297118850762317849),(85,130302598054029),(91,140202498285725),(96,51682885181447),(97,5192853998051395693922328179957808),(99,21103644591356310488466182758950354988),(101,1139532215585505332),(104,14647106643980540108804),(115,9371761225097699401791),(120,100067639189659),(121,116010960257179),(132,8191345248616529993875),(138,66497856775238581711151237),(157,25994340335139282386731012),(159,824256599484997779),(164,855784545856987271),(177,31435023104297871358459912),(187,9372085527155850346583),(207,307041169708493860410606764060),(217,8117553768722064375948),(221,886453928013460628651850924055),(227,8228238735114278961292),(252,77380661294731186580938902),(256,7181353014),(257,1657385142991986736),(258,77077802650529023699435670),(267,1315075283132653581),(268,1315079681179164676),(269,1747425245675167748),(278,810742502202318980),(287,10920940888539705581585),(288,10847144907794660253702),(289,10920940901734180749320),(300,1035926878462746676),(301,1035923583082487942),(302,1035927981531652230),(304,1382790498151249048521751127997607798269591556),(305,12618144956902162227225),(306,315820422545321557051095735418349363150980),(312,8120967262),(319,1013430327178821792),(321,123323420585954960468361245),(322,38085074311363111413989420),(325,69825901371479),(328,544992733879058492),(330,1072087508490764745174707019784),(331,102266259734690),(333,11807303351597028188180),(339,126034501461787381667758092),(345,66497856833789775383339156),(346,123709958054086),(356,170427993677839),(357,13577272056596035665965),(358,1216014784571498502),(360,128452426897000134244352014),(362,860289795288826018),(363,68009752131199995640807559),(368,4686017987456105152567),(376,1441187617906696221),(378,761194658957279365),(390,869296994543485073),(392,77378373754336013704290469),(394,15034097808),(395,99517144965267),(402,837769598330101906),(404,4685909895568966475801),(407,1139534415414354126),(419,1071984270166646959),(428,1878035133500973082),(432,8191286701821307068551),(434,118210654806169),(435,124258908332187),(436,59243416400319521383055493),(438,14905446628856040955950),(450,307041168638452088749129302044),(451,307041168527758110209454997532),(453,1153027618351849617),(456,990911779286171854),(457,1139514621251829917),(461,869298643609600157),(472,990911779286212814),(478,6490633543660572011995914073202717),(479,869299743725289634),(481,1148524020670759074),(488,1657385142521823273),(489,1148522920622260386),(490,140200551743650),(492,9445881522744773197999),(495,10330987421572742193174),(497,1860056471602651158),(502,1657381843852976176),(503,9445872500154973249657),(505,117661570228361),(515,80273342496835),(517,99135754595085518851350553),(518,887298196832829572),(519,896305396087570564),(520,950348591616016516),(521,124804368744580),(524,178125984538628),(534,463924093772226582),(536,12027736550504854511622),(541,126458200178887),(542,117661570228358),(543,126457663250566),(544,126458200121478),(555,911223011752477435471507824657),(557,421988520862419844761249509009698899550230),(559,15053020595190753755202),(561,923326993851793540),(563,176480139853886),(564,932334193106534532),(566,8191322758105713942663),(567,986377388634980484),(568,1445715960773869616),(569,119860593524899),(573,2150098845719558013830939430526982),(583,108313439338637),(589,13209454081026391023695),(590,9445872500154973249752),(591,7674638256168252850309),(593,1139528366354800704),(594,227057674674255),(596,1724939137671037008),(623,14942159953224739758086),(624,129757540163717),(635,54500498020120385993879010974596907074),(649,14966907031),(667,122060220588185),(682,1139534415481282743),(685,1139532215585316984),(689,77380587521266241387331744),(704,17614218290707897049534109230584750124),(705,12913288357382778961998),(712,812155769087243837049850224648),(732,933473892937211103989964414984),(747,207259619737608),(756,4464607518978239553577),(760,544992731194376212),(762,619042261483807790925434208406),(782,117659824758870),(785,16778936483),(786,140204712902849),(787,4464580488031405023240),(788,732948758678933967724783665156),(792,1639378441399271468),(797,138554371571884),(804,1720444883556900943),(807,13503584176538181550126),(812,131407076245678),(813,139654017433774),(814,968389374981496855),(833,76472859994753808733241384),(837,1017933926738911415),(838,1144052860663316666),(843,127005875413127),(844,4464580488031405154329),(852,77380587377132909758791840),(879,1751936540138848260),(880,8191210140627708854419),(881,1769950938648330244),(882,1787965337157812228),(883,1153027620096827559),(884,1751958533056086060),(885,1823994134176776196),(886,1842008532686258180),(887,7748447747163028619411),(888,188574767759422),(889,31435871731111196889497625),(890,1589840493960421398),(891,1445714860993806384),(892,8781695141208057700527),(893,122113314174702019078897693),(894,3318029),(895,3318031),(896,3481873),(897,3547409),(898,3252501),(899,1585336894333083677),(900,37480722203628425615786028),(903,3449113),(905,3514649),(906,3547417),(907,3318043),(908,3416349),(909,3514653),(910,3547421),(911,1747420847360221188),(912,3252517),(915,3252519),(917,3350823),(919,3449129),(920,3481897),(922,3547433),(923,1769972931565568044),(924,14352044320389790793794),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(928,1842030525603495980),(929,5903647236803349586055),(930,14942340130748496445506),(931,175926223011857),(935,2213847999418284015624),(938,3547445),(939,2548009),(940,1139534413735854104),(942,3547447),(943,3252549),(944,139101174259764),(946,4503165397587871406953843888095240),(947,2150175607069896720337866884235308),(953,3547457),(954,3252551),(956,3285359),(957,3318085),(959,14462706768234515324934),(960,3318087),(961,3318109),(965,3023177),(966,3481929),(967,2941257),(969,1585335794821365789),(970,80273342496875),(971,14610298737421724516418),(972,756685010740740136),(973,864771401797632064),(974,1134987379439861884),(975,1143994578694602878),(976,227055460081686),(977,3449175),(979,139103120875677),(982,2150098845719631841347876782391300),(983,963850593599782998),(985,188023401275414),(988,819735405523927094),(993,3579082725450198777904),(994,1035908187637710950),(996,3383655),(997,1860056472005124151),(998,4685941425712683999270),(1004,684627416702812184),(1005,544983387358961689),(1010,3481969),(1011,810728206269186100),(1014,657604719426961424),(1016,3449209),(1021,1040435979809554582),(1022,59378191638545),(1024,3416445),(1025,65591494578024475215929478),(1027,106115020243117),(1028,119860593524856),(1034,193520556802065),(1035,824242854582845560),(1040,23690420328),(1041,210560637919254),(1050,7121289985950399873177),(1056,548888),(1062,990907379897245849),(1066,106115422920873),(1072,53171269989667405922270528087676854318),(1078,1477237858758156356),(1082,8560329705974331129990),(1084,16913375373),(1088,138003474841748),(1090,4685909891719199383574),(1091,9408969986663605567636),(1093,99517144924307),(1094,4685909891719199383577),(1096,14905446628856040898589),(1098,11990775497364351410180),(1100,9445746396616225054880),(1103,14906410433264178700348),(1104,140204712665261),(1106,1148557009173881015),(1108,6678405983749633261592),(1114,9408663734191759048854),(1119,13577290084189959888913),(1131,633901772974109457307273543840),(1136,1491011),(1146,1035926878865449012),(1151,262474118076966323544475885574),(1156,99517749076101),(1158,1612358492567167063),(1160,950367834143244420),(1161,7121127828872801714200),(1162,66498889887485050399801476),(1163,3579091732646768853000),(1165,80273342496888),(1167,9335065917328345809041),(1169,77380587377132908953485472),(1173,8560329705973257527431),(1179,66498188942734347585355909),(1183,122414069709916001290829830),(1184,869295345343234198),(1189,1000345016090395721732169203716),(1191,4464580475937247166512),(1193,13577871048543031533609),(1197,188023401332823),(1198,76473782525577637195653173),(1199,194065480204308),(1200,104465887043734),(1201,1139534413736255650),(1202,435607954788752551008007783661828038639622),(1204,108313439240333),(1205,869294245831483545),(1206,9408812373322977894598),(1207,3383639),(1208,2810185),(1209,3383607),(1210,436875554885640197),(1211,1396185707164590121),(1212,421971238626495623837783320726126714732548),(1213,1071984270166614182),(1214,1261055728110739476),(1215,210015244574782),(1217,1697926885419786295),(1218,391851652166107156),(1219,14161658053),(1220,1860043276791767065),(1221,1860056472072544343),(1222,138003475005588),(1223,5679290113561439895493306386423816),(1224,1153061709319864540),(1225,17114521753),(1226,3383679),(1227,84122774044758),(1228,981885336094474395),(1229,1134995625105686592),(1231,106115691282594),(1232,972883632652992648),(1233,1148557007965921468),(1234,1013430876531761305),(1235,88518739886144),(1237,311992929939422362203222278210),(1238,9408708756992618053774),(1239,46525129951315658936051423037645537286),(1240,1148557007965921461),(1241,89168609670513698986409990),(1242,3579091736498750930966),(1243,572013784035213392),(1245,1148536666665402518),(1246,7969804170247281492020),(1247,13577348634285194215472),(1248,1157494381789249600),(1249,140200014823574),(1250,140200014921878),(1251,436900847076171846),(1252,58492522448082075042694697135748079645),(1253,3514721),(1254,436899745752399889),(1255,176478126587984),(1256,1261055727171215367),(1257,1153061709319864508),(1258,1720444882952658999),(1259,4685968442362645954608),(1260,10921089541962360733732),(1261,571992890495336486),(1262,7010469897823791005838),(1263,8744644003431160627348),(1264,869296994543542434),(1265,999917878961578119),(1266,7464798320405253933122178593194032),(1267,9445872513899069612189),(1268,13614192579538177277990),(1269,513166414582037400224461547967627422875676),(1270,84122639728692),(1271,1153060608666992819),(1273,139103322169492),(1274,1148555358832615535),(1275,262470492037476332793191841836),(1276,12617949331),(1277,1013429776952729720),(1279,1153061705292841113),(1280,120960708944025),(1281,783720904035377307),(1285,77380587498732848208527522),(1287,1139529467074683028),(1288,103366375415956),(1289,3579091732649453535280),(1290,105015844151461),(1291,3416373),(1293,855784546259771542),(1294,77681785922458677255782542),(1296,21542936680),(1297,3657725124163509793078142807580692743651999752),(1298,9335052421375286984858),(1299,140204712927420),(1300,9445881507353825247385),(1301,572013781887467568),(1302,436900847076171798),(1303,436900846740570134),(1304,118209782243481),(1305,572010484829126678),(1306,1153060607324987597),(1307,127558516768877),(1308,118761349873797),(1309,120960776290509),(1311,257511175245285881634546302984),(1312,628941247698974383220416757902),(1313,1017933926738911410),(1314,139102718148813),(1316,129757943185445),(1317,1441220604597764125),(1318,4685936913316963606553),(1319,210562785665094),(1320,3449161),(1321,2892105),(1322,3837359667078345834504),(1323,3837359668177857462280),(1324,1153061709319880926),(1325,2150190453584585897409895756611588),(1326,32039854985043497856811012),(1327,1135034664614461636),(1328,15053034108739421585474),(1329,1139514621721690274),(1331,13614165527149926465544),(1332,89464347885020807342129157),(1333,100617461989524),(1334,1540300898059345990),(1335,139102919516317),(1336,1139538264241840292),(1337,7121298999747663904913),(1338,1860056471401144375),(1339,628940642424331266672850813070),(1340,100617461973145),(1341,1126024165750956215),(1342,3514711),(1343,1860180168674123855),(1345,8120967260),(1346,115461677083684206663426110),(1347,194068164886588),(1348,23623114844),(1349,1148555905367113890),(1351,3514697),(1352,31435650284601823887392776),(1353,31435023104310517017395208),(1354,3578983638010448625672),(1355,4686035980413466624029),(1356,194066553970708),(1357,140204712665245),(1358,153941761531912),(1359,193520556818449),(1360,9408839379524223475862),(1361,14832050273),(1362,153941761531924),(1363,7047444454062500708488),(1364,103366375415972),(1365,238048428613670),(1366,1040433780048076967),(1368,1477234008789426201),(1369,103366375415981),(1370,3837359667078345818120),(1371,1477237858892300356),(1372,1477288986652958799),(1374,869298644079460514),(1375,851279847053607069),(1376,4058770142156972343376),(1377,3984965147614998298672),(1380,99517749108884),(1381,7342628397935618048132),(1382,180871340654600),(1383,10920940892388331929607),(1384,1139548159443697837),(1385,19647332181198187853430801),(1386,92368640614409),(1387,436887649513578516),(1388,3579082725447514095624),(1389,1139538264241578148),(1390,391851654179504150),(1391,163279154626568),(1392,463918594066161684),(1393,1261038134985170951),(1394,140754468380829),(1396,2629913),(1397,2398346971949840908308),(1398,2398355979149095649300),(1399,153941627314198),(1400,9445881522747927412910),(1401,42540427859498684541034913448173207702),(1403,118761349423125),(1404,122060287959190),(1405,1585328098240086065),(1406,127558516768901),(1407,153934379556886),(1408,176473294159880),(1409,2398346971949840908296),(1410,227059285286982),(1411,1148555359906676919),(1412,572014334193418278),(1413,990895282853224595),(1414,126457663250599),(1415,3837283093786361249800),(1416,120960373129349),(1417,120960775782533),(1419,9371909852130196578344),(1420,137454121574547),(1421,801727055402270867),(1422,12282208403),(1423,100615851262099),(1424,140203706269883),(1426,436900846740488214),(1427,62870046267194771252543621),(1428,720660062952030231),(1429,67707446749699107198189704),(1430,139102717714579),(1431,8117553784115428565140),(1432,1441187618913329169),(1433,58035486812987758201766036),(1434,99517748904069),(1435,1585320401255981085),(1436,127558517104804),(1437,99143871166975503501426692),(1438,68010194893611054185111712),(1440,118761685811348),(1441,163279154610184),(1442,216195324652494868),(1443,10920940892388331929625),(1444,1333091880732508185),(1445,77378373754332164943773841),(1446,77380661164111952100982929),(1447,1914090321752105008),(1448,1477237857079926792),(1449,1148531716178313370),(1450,7674638264415596716168),(1451,210015244574814),(1452,38387453524886736060530736),(1453,1724939137402593318),(1454,66497856833787026402869393),(1455,9408915964908889538722),(1456,77380070868302693309612176),(1457,8302007728900404797638),(1458,1013430327178879174),(1459,968374535333118072),(1460,631417429234187251788138356884),(1461,869298644079460476),(1462,139654017376430),(1463,1153027620096893081),(1465,1148557009174143198),(1466,103366241173637),(1468,7969808689242353901701),(1470,1049457474527338644),(1471,1071983720075149383),(1472,33551491928950896100589612),(1473,202317321011297),(1474,9445602261084633686176),(1475,1153027619626958993),(1476,1860056472005386327),(1478,972895731106242695),(1480,1477237858892283912),(1481,1153060606586691772),(1482,633894820470041541673359917224),(1483,123709958054038),(1484,103366240837765),(1485,626464157218722869561577939092),(1486,124257968619629),(1488,1044962122310688903),(1490,972892981387763865),(1491,124807187701924),(1492,12101951378660031537177),(1493,180324470693905),(1494,124806717800596),(1495,968389381894357087),(1496,9445881521095975510191),(1497,12148088979),(1498,1067447680156934276),(1501,13208364209916567281702),(1502,8191210148874247389329),(1503,9298023808193663434908),(1504,131403921899695),(1505,100617462079638),(1506,1153061709319749822),(1507,9408852906269715611798),(1508,9445872497405321650324),(1509,13577375654783514107952),(1510,1148555358832672879),(1511,1540300897656692758),(1512,999899734335553686),(1513,10920940892388331929617),(1515,66497856797758229383905413),(1516,864788446912512165),(1518,1148524020133961878),(1519,77380661434328480908484770),(1520,1134986279256465449),(1521,9445746381770133438626),(1522,104465887043719),(1523,1139534415280095380),(1524,1139516821281816738),(1525,8781668101464324505702),(1526,130857454854342),(1527,972892978166177925),(1528,69825498636310),(1530,1139538264241643693),(1531,238057085739056),(1532,1720444882952609847),(1533,138004548583588),(1534,76472675441733133644497041),(1537,14647012062339038109700),(1538,869298093987987519),(1539,1720444883154198590),(1540,15053020599039849799746),(1541,1139540462862303411),(1543,9408654724793481052317),(1544,1072087508416986776079123554312),(1545,130568674459802366024081456),(1546,175926223011881),(1547,980554901272097694702830632989),(1548,1540287703248216083),(1549,968371786755506323),(1550,118209647976595),(1551,869296994543140880),(1552,1396149973036507155),(1553,106115154460822),(1554,118210453495986),(1555,118210453495989),(1556,3088681),(1557,88514981232656),(1558,1441220604597878829),(1560,9408843898520101027960),(1562,8191210140627239051399),(1563,1153061709319692481),(1564,140204712845505),(1565,13208337187766832390185),(1566,1139529467074879645),(1567,139103053660280),(1568,9445881522746316783736),(1569,122609976574072),(1570,1396149423549374502),(1571,981897982156210240),(1572,62870636594536924620849285),(1573,119305065381912),(1574,77380661434362018630697122),(1575,1148557008100139198),(1576,1657454962383061072),(1577,1612358492567167046),(1578,779215654804922503),(1580,13577290084190966644815),(1582,9445602263833278414911),(1583,118207634505848),(1584,210015244132399),(1585,1148557009039663292),(1586,13024392226159095652360),(1587,66524816048169),(1588,1139542110049312935),(1589,9298127387684947132540),(1590,127006747730084),(1592,869298644079050780),(1593,1139516820879220884),(1595,1135029716073300092),(1596,13208337187765825708079),(1599,1139516820879220900),(1600,168797668150216573936684183442075429158916),(1601,77380587498732848476881044),(1603,1139534963693428900),(1604,544992731194376200),(1605,120960709066900),(1606,12101532530699875459097),(1608,1441221708136063035),(1609,19949194611138482535448580),(1612,12101532540045589946385),(1613,77078319285468826546208958),(1614,120960708673605),(1615,9297974246605583335548),(1616,19932323944),(1617,257506036793989630105254789128),(1618,31433842382078812268691464),(1619,3088713),(1620,120960708026389),(1622,990910128676315293),(1623,544992733879042096),(1624,968378385771675814),(1625,8191322758106854899847),(1626,1720444883154100286),(1627,76170591758970140002320532),(1628,7305658333200229924999),(1629,194065480204296),(1632,981902380337037398),(1633,31435650401719606072344584),(1634,17614238568165740544017971682778382365),(1635,1148548762098712766),(1636,67103352950441142610067576),(1637,210560839303228),(1638,122060220711062),(1639,10921224649951181832200),(1640,544758600885731275451612209160),(1641,519972560299795235629690440237428496515116),(1642,3837283093786361233416),(1643,2398346971950914674708),(1644,76473265944715673285705885),(1645,7969961825925885624440),(1646,227053312335894),(1647,3837283092686849622024),(1648,1657385142991847469),(1649,89464348038150891455676424),(1650,119860592836685),(1651,436900845264011305),(1652,1477288986652753928),(1653,45944641940083268456448024),(1654,122408425186410819356295234),(1655,119688342092277903713206338),(1656,31433842382079911780335624),(1657,2109610787560103620623638798213128),(1658,9408965499558397796542),(1659,123159329734855),(1660,1585335794821480477),(1661,12617949347),(1662,138000857333908),(1663,999917328870326343),(1664,999917328869679127),(1666,3579091732646768836616),(1667,8523368657784918950023),(1668,869294244891959444),(1669,4685765761687045406742),(1670,896315842521899142),(1671,1720444882952626235),(1672,574474002033395901436303573126),(1673,9482774996051469942962),(1674,9445881521098660233422),(1675,9445881522747927675086),(1676,1144052860663341242),(1677,69823657410009289765077124),(1678,66498484090639526938181777),(1679,1153061709118554287),(1680,1612349146718330967),(1681,6493974569610130817159),(1682,12987985065750416711748),(1683,153933305790471),(1684,14905541226988472623148),(1685,8560081976655523119113),(1686,1396172513696210991),(1687,421967749342159459622661945971799740268548),(1688,1148538315999994054),(1689,131407277514886),(1690,193520556818524),(1692,1657391190708682832),(1693,103366241173657),(1695,188031454339142),(1696,1139534415279980692),(1697,1589831148849922128),(1699,7674566190327542120583),(1700,207264452165712),(1702,7969808679346279424133),(1703,227056064118871),(1704,7969961814377993674887),(1705,4685941425712012795926),(1706,118757524643975),(1707,24025817167),(1708,4058752123909836505136),(1709,972865490711117959),(1710,100617461899397),(1711,120960977502356),(1713,103366241132692),(1717,5903665252851260727429),(1719,12148162693),(1720,12282404997),(1721,118761685827734),(1723,732917933985560745725237952520),(1725,77380661434330680401559725),(1726,4685936913315822510097),(1727,123709823836308),(1728,1477237856945774609),(1729,227054990180374),(1730,3837386685927330594824),(1732,846818997066093715233740349462),(1733,972895730301067399),(1735,1148557008368713906),(1736,76472860116356498109776032),(1737,137454457340082),(1738,887312492832915590),(1739,8117513254468970586246),(1740,38386973864500974041096214),(1743,77380661294707545201705110),(1745,549710667370013849059780083844),(1746,193529012559952),(1747,3080313),(1748,4464580488032411901977),(1749,36391186522030295863961056291794813060),(1750,1148557009174118590),(1751,8301967182757513920662),(1752,103366241099924),(1753,1040455772629491847),(1754,1697914238821498888),(1755,9445881514501254799550),(1756,8120721449),(1757,1153060608667033757),(1758,972883632652992660),(1759,1153060609606557853),(1761,1139548160517439645),(1763,633901772974222062692798464152),(1764,1540282755445891091),(1766,7464798320405253631381003559247889),(1767,194069641347094),(1768,77379554481081215765487776),(1769,1139548159443837116),(1770,238048629981225),(1772,972895731106570390),(1773,8302007716801951219860),(1774,544992731194359816),(1775,118761350340756),(1776,9408879927867479834831),(1777,292768064666525718),(1778,1441187619047546897),(1779,77379554490089513994952861),(1781,1013428677173084308),(1783,999917878962176135),(1784,999917878962151559),(1785,1040453574143393927),(1789,153933305790481),(1790,3800421130838347161622),(1791,14093884482798926438455),(1792,999887088273317903),(1793,8191322758109539254407),(1794,9445746396615620960409),(1795,139102650605721),(1796,4848065414793214095374973951721618),(1801,68010194790009567702106260),(1802,9408852908468268966048),(1803,1396185707835744278),(1804,13503584176538181550119),(1805,1135026966690889852),(1809,138554371571901),(1810,999919528296767623),(1811,2695489),(1812,13577299091389214629929),(1813,1914090322020401200),(1814,1720444884026400823),(1815,4685968444013859700798),(1817,25234841721),(1819,9445881521098123239623),(1820,69521425955105635693084806),(1822,999919528296767638),(1823,14905446626656480772125),(1824,8191250689517230932103),(1825,1148524020133838998),(1827,1148557009039925468),(1828,140204713017569),(1830,99517749035161),(1833,626464157034187868781952508037),(1834,9445872504553221062844),(1835,100617462005910),(1836,9224227824150620029075),(1837,100617462030484),(1838,1044959372927860885),(1839,139654017433777),(1842,2576128490155799620174094440783916),(1843,188022327271431),(1844,123707340300436),(1846,99516138307731),(1847,77380661434355418943291554),(1848,9445881522746383933602),(1850,1040455223477985427),(1852,1153061709319757944),(1853,1017926228882333860),(1854,16040902799),(1855,1540300898059345942),(1856,1013416029299310728),(1857,1139529467074682901),(1858,1441220604597608465),(1859,1013428673683030152),(1860,1720444884026662999),(1861,468427693735067656),(1862,7121294493398921978018),(1863,1612358492567167014),(1864,1139516820879220905),(1865,1008912431551160473),(1866,138552827387990),(1867,1139534415212748953),(1870,631419243840446821342454792354),(1871,4058752127205888016406),(1872,116010624778388),(1873,1148557008100139191),(1874,20871848040),(1875,1148555359436914863),(1876,702630269400391773),(1877,468412845831389201),(1878,1139532215585407016),(1879,139103322169540),(1880,7464233776522854857858349510787138),(1883,2576128491667288936085707345477676),(1884,1013429776952729733),(1885,1157564200911634496),(1887,124809335308436),(1888,193520556818509),(1889,252559716987521837668862312452),(1890,14906410433264178700341),(1891,1134986279256858705),(1892,38387453524888386267496496),(1893,14093884489946423287870),(1894,1008926177124515936),(1897,999917878961954963),(1898,79172890468361),(1899,1153060608667254963),(1900,8744747577974843482260),(1901,9445800424966601416864),(1902,864795044384989340),(1903,8560329705974398238855),(1904,8560329705974398263431),(1905,119687567288493311217205314),(1906,77078245444448234050519202),(1907,990907379897245829),(1908,1071983720074371111),(1910,24093073512),(1914,1071984270166999175),(1916,11363433064927097757716),(1922,47193029724323313617874886896212115460),(1923,12101532543345400348740),(1925,37782953658532082238308398),(1926,7464798320405253554815960462368816),(1927,8486358058453056209064),(1928,89464975227449398050234376),(1929,6641530511650326749316),(1930,9408979015306290380975),(1932,738671712145571973),(1933,1540282755446136851),(1938,139103322169477),(1939,10920940892388331913241),(1942,626469296850763876290306211992),(1943,1134991228871409788),(1944,15089914069593136472110),(1945,127558852354181),(1946,869299194304921649),(1947,981897982156111924),(1950,14905446628856175190060),(1951,100616454529047),(1952,1585336894333091927),(1953,69825901346903),(1954,7305671852795540676743),(1955,436899743067701256),(1956,4685936918814521786416),(1957,126457663250575),(1958,14647012062339038109705),(1959,2150098843603716468584700197396484),(1960,20856405592772658254225414),(1962,1013430876867526816),(1963,12987985065750416695304),(1965,1720444884026400827),(1966,1035947774888738918),(1967,1153061708313157854),(1968,15089828501747556081668),(1969,9408708777335999340706),(1971,12101532530699741241369),(1974,123710025072760),(1975,981897982156013608),(1976,13577299091389214728261),(1977,14631420101),(1979,131407076245671),(1981,77078245408419437031456921),(1983,88520953921552),(1984,103366375415977),(1985,4612231011161266962491),(1988,6494042131851214160008),(1989,9445881507353221144751),(1991,105015642783906),(1992,77077138486657784109834360),(1993,5608377720134768689176),(1994,9297974257600833749046),(1996,7305698876042572267655),(1998,65894242622850078675615876),(2002,906265805156997957200971833399),(2003,9298172442926566744188),(2004,13577272069241694453807),(2005,10847144917140509089798),(2006,67706967156864590407270454),(2007,869295345544487036),(2013,9297974257601169399932),(2014,6494042136800291659911),(2016,210015244238895),(2020,1040424433662099591),(2022,7748727289405614060789395989651518),(2023,549700692145365843807141281937),(2025,12101532537847171039300),(2026,589328980125787105439928926342),(2027,100615448461432),(2028,9371990951566763212966),(2029,4058752123909970722864),(2031,9408663735839751307384),(2032,8818579617206003564698),(2034,84122774044792),(2035,140202699489400),(2036,9408843882573826580626),(2037,572014333119815688),(2038,1540357524451680278),(2040,1013428674756812935),(2041,9297920205609078169724),(2042,138554371514557),(2043,6678505071188846551193),(2044,3023169),(2045,15436415081),(2046,846776247426293908),(2047,815247201408360596),(2049,55012803184930330922893340),(2050,1661885441667964945),(2051,6530719415876544831505),(2052,202864257908784),(2053,13577299091387939422253),(2054,292768062317445137),(2056,140204511453359),(2057,170437120548886),(2059,154488296628246),(2061,122113314174702019078856733),(2063,1148541615004549240),(2064,693314430718719309225184665622),(2065,1261021641035644935),(2066,77078245408419437501218966),(2067,170435509936150),(2068,194070715285591),(2069,1135007721545826428),(2070,6641535013599545688116),(2071,292766962805800977),(2073,193520556679197),(2074,65287897906426778783719557),(2075,1481744757793030224),(2076,837766848812695697),(2077,436900845264027665),(2078,1441221704109383721),(2080,1040455773099253903),(2082,9445881522747994783951),(2083,8117288054694178029629),(2084,515044718533180521813973803150),(2085,11363464594521126412293),(2086,7674566190327676338225),(2087,307041168638452088749129244700),(2088,12101532540045724098568),(2090,1950128462002315286),(2091,4685936913316963295240),(2092,117661570228367),(2093,1148557006153965730),(2094,1477234008789426193),(2095,9445881522748531531966),(2096,1153061709319626942),(2098,837764099563708551),(2099,2576140874392338483305826174320684),(2106,1153027619761283225),(2107,1008876143573262423),(2108,7121267469051774681250),(2110,1153061709319610556),(2114,67102135271651103980306574),(2118,9445872497402972487837),(2122,9445881522746383933623),(2124,111225861345967199717154864),(2125,14906410421716555120693),(2128,1148545463831945391),(2129,3579091732649453518896),(2131,100617462030469),(2133,100617461874836),(2134,16980025501),(2135,227061969379350),(2136,10330568524684251570196),(2137,154485075001366),(2139,61147003097276738669403987538306531372),(2140,38386973832971925674164232),(2141,153933305774097),(2142,1130507972356915350),(2143,10920936388788704559140),(2144,1860113097994985494),(2145,8191340761509778399382),(2146,633902377916684146285315596408),(2148,463918594066292761),(2149,77379554490089513927573649),(2150,77379554481075717401714808),(2151,3023159),(2152,1842030526073356337),(2162,423386195406520339),(2164,9408979015305954599074),(2165,436900843653111828),(2166,8523265057398753345686),(2167,66523205148692),(2168,5192923322692747408753945948192913),(2172,9408965504507206820030),(2173,8117414157133615865989),(2175,25233924137),(2176,178127125389316),(2178,8523233532201361793186),(2181,8191286718314249896081),(2182,62568921720526574835605640),(2183,139103389196452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539748 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171426084b10ec9 0x255c7a180790ae2 0x42543ac8ffb1286 0x1a9c1ce8f2d077e) (w 0x157c6df86830d56 0x15543548045007a 0x2fa2341c6d51246 0x1aae36a866f170a)) (q (w 0x43c420090071059 0x213c4a18957077e 0x157c35586af0c6a 0x1aa40228681007a) (w 0x228a200c6830daa 0x7a42004683807a 0x1b9c1a444018d06 0x8a41df83fd0626))) (q (q (w 0x31fc18c83990daa 0x1a0e3478faf123e 0x147c792812917cd 0x226423946a989c6) (w 0x157c1cf81f51726 0x223c28f8eaf0d52 0x371a355c6d50026 0x147c7928cc90b16)) (q (w 0x368a373c92d09c6 0x371c2c582b51da6 0x1d8e271851f1e4a 0x15543b1861d0dcd) (w 0x155434186ab0daa 0x3a4430e46838802 0x3a4437386ab0ec6 0x1a0c20085550daa)))) (q (q (q (w 0x180410491048803 0x65c06745558b96 0x1876518888e832f 0x13742b1907517d1) (w 0x7ec36a88990b92 0x18722b1c401123e 0x14943ac8563007a 0x10062af840102be)) (q (w 0x10fa2b1c6710c01 0x3aba30ec4ab0022 0x4400a8473081a 0x1f9a239c4d91d72) (w 0x161424e46838cf6 0x1aae03c8cba893b 0x3c1a05bc559016d 0x12bc2fc46e78c0e))) (q (q (w 0x120e24184db19ee 0x17e2220c5110881 0x10323acc6510866 0x5923b1c15b02a6) (w 0x1bca3b2c169003a 0x378a217c23d085e 0x19f44aa47f3876a 0x1ab434086da9017)) (q (w 0x7f406d46af8d5e 0x1a141c68e589057 0xa2414783129087 0x3dcc2ae84f88627) (w 0x8ac5d68afc90af 0x21ae68684fa90c7 0x35fa43ec53f08bd 0xb0419f487f824a))))) (q (q (q (q (w 0x103c20885149137 0x238e33c879c919b 0xfba475c4d308ad 0x1f5431843ef8b12) (w 0x119c1f347d58e82 0x18244f483d088cf 0x243e2138b2491db 0x59248fc2a907f9)) (q (w 0x3ff2490c101202e 0x165c79b4923957a 0xf446749478b3a 0x260603c8c8892cf) (w 0x18024cec63f0f89 0x39324d4c20d0412 0x188a4dcc2070416 0x34ac43b462389c6))) (q (q (w 0x80c714845105d2 0x2a3c1048207099e 0x27a63fa87e50fee 0x834104800f10e9) (w 0x27c623e8fd290eb 0xf44fec679114d 0x1a043114a05911e 0x28261bf8290940f)) (q (w 0x283610682070bb5 0x82c33d8e4d10f5 0x15b46e94a19840e 0x12dc25e82048adb) (w 0x2864451420583a6 0x10ac2f64837906e 0x109c56e4a19847a 0x133c3c94a1f846e)))) (q (q (q (w 0x28f621f851c9463 0x26544bf8f3f1b05 0x18962b88624948f 0x196424c86791d61) (w 0x198443b84810c32 0x14ac3fa87e51c52 0xa3454182711b4e 0x133c301863d1112)) (q (w 0x40241014a659146 0x8341038b9c9503 0x1b2c6d686dc951b 0x18f435988ab155f) (w 0x26aa55dc3ad0ae2 0x27a2562c89d1112 0x126425086590c32 0x22ac34086cd158a))) (q (q (w 0x9c42958571051a 0x12047148877075a 0x19fc3fa87e50cc2 0xf454184cf0c22) (w 0x22246768d28851b 0x299450649e9913a 0x22ac14686dd0d96 0xbdc315848113d2)) (q (w 0xeb455d82030cc2 0x9c42b884cf0b4e 0x19fc3fa87e51506 0x2448d861107c2) (w 0x27da146c00f0026 0x151434989e998b2 0xa4444e88891f06 0xbdc3fa87e50a56)))))) (q (q (q (q (q (w 0x1fe43b983e905de 0x3d340b54a0d8cfe 0x2aa407b900302ca 0xdb4448887b066e) (w 0x2410587450f2e 0x22744448207001e 0x2a321b6c36b106e 0x129c4368661082a)) (q (w 0x26744554837899e 0x1084503863d1352 0xdb42a389f113d6 0x229c01e87af106e) (w 0x1f941f482ef141a 0x14ac3b98715151e 0x2a0c3fc87f70fea 0x1844148867f04e2))) (q (q (w 0x222400780090026 0xdb645184cf113a 0x4c1da8cb10f71 0x82400780090416) (w 0xa341b64837875a 0x2433c891a851b 0xc021b6c00f0026 0xdb4453406b80d6)) (q (w 0x220c33d876086db 0xa36451836d051a 0x177a444c3b90d6d 0x1584280489d8922) (w 0x26a62c68b96933b 0x22aa4f5c6871a29 0x147c2af8a070186 0xf43d7828d1126)))) (q (q (q (w 0x4c004891b0c0a 0x135c2df40c3801e 0x3abc24e8f730b1e 0xbfc3f6851f0abe) (w 0x1ebc14688930186 0x4c007891b007a 0x38cc54240c38012 0x1da43b689950fe2)) (q (w 0x188c455883707ce 0xf43d78209140e 0x3c00980091236 0x3dcc21985fc8fe3) (w 0x147c757849d1caa 0x30c44b87f106d6 0xa34449820d0412 0x2448d803d0f5e))) (q (q (w 0x220a061c00f0026 0x30e19380c30ec2 0x2401e86230f5d 0x33ec34d800f0026) (w 0x4c007891b0186 0x170a061c36d0012 0x158443f42098aa6 0x246c0618682841b)) (q (w 0x260098009001e 0x1f12061c1591f9d 0x18f431f822f0c02 0x5643dc86b7068a) (w 0x103c209851d0256 0xad2146c0090822 0xdb6004840f0b1a 0x17c4138812b175d))))) (q (q (q (q (w 0x103c2068c8b01ee 0x9c2311c0090822 0x1044207851d0ae2 0x14f4311469b8012) (w 0x1f6448d8a830c22 0x103c2d0851d028e 0x11a41b68ecd0822 0x188e004846f08c6)) (q (w 0x3b323f8cda71235 0x15c42c786bb15f6 0xfa41a0812b0a3a 0x1dcc3ae89951396) (w 0x1fc43fc87ef0fee 0x11a4207846f076a 0x1e7c004841108c6 0x56428e47f18c46))) (q (q (w 0x163c34d8ecc906f 0x103c23781590a3a 0x24208846308d2 0x1a6e3f887b91236) (w 0x14623f8c503132d 0x1fc40048411081e 0x15ec53047f18a42 0x300a43fca9f102a)) (q (w 0x8dc03c8f6714d2 0x1d2443f83011aa6 0xa7c39d87370e82 0x1cd426782030cc2) (w 0x1fdc4e58a8f0ff2 0x18fc6d387f50fca 0x3b342c782b48e6f 0x103c20387950e6e)))) (q (q (q (w 0x118c23784690d36 0xee43f887d90012 0x175c6d347378776 0x175e48d87f10fb2) (w 0x99c179802912f1 0xcf4098812d1692 0x101c3ca83b90bae 0x2e443fc87350eba)) (q (w 0x369c3fb8a8f00f2 0x175e48d87f10fb2 0x246c09589610d05 0xeb42eb81690f72) (w 0x369c3fc871500f2 0x175e48d87f10fb2 0x1d2607b851f09f9 0x59c095858f0a39))) (q (q (w 0x1c542eb8ecd0e92 0x1e6403c8da70ff2 0x103430186191236 0x11bc2348411081e) (w 0x1fc43ec800908c6 0x17e416f865a8baf 0x2af419947498bfa 0x175c3a4487f8632)) (q (w 0x24234840f0826 0x309c3dc45d78d62 0x11a434d8c470e6e 0x1824004846308de) (w 0x20242eb87c50f32 0x24231846f08d2 0x246c36a88e29107 0x11bc234869b188e))))))) (q (q (q (q (q (q (w 0x2aa244bc00908c6 0xc6474683490622 0xc4439b87b88623 0x220c48d8605112e) (w 0x11bc234869b188e 0x1f141d6800908c6 0xa7c73247378bae 0x26fc29584810af6)) (q (w 0x1f9440a8a9f0cc2 0x19fc3fb87f51396 0x220e26a863f0c0a 0x1ee45c387ed1012) (w 0x311c20387950622 0x175c3e283ad0d36 0x118c23487371d9a 0x304a188c00908de))) (q (q (w 0x1e426782fd1822 0x1a6c6238b870fda 0x1cdc76687f10fb2 0x24237846308d2) (w 0x1f1418887990c12 0xe6434647d98bae 0x3c3c5ca8677051e 0xc443ec87b90632)) (q (w 0x1a6c62384110826 0x24231846f08d2 0xc462eb83ad0d62 0x11a434d8c27188d) (w 0x1f66004846f08c6 0x1fb41cc868514e5 0x101c3ca88830dae 0xeb4358869b188e)))) (q (q (q (w 0x1cdc76685d70f8a 0x24237846308d2 0x20243ec87b90622 0x11a420884130cee) (w 0x1a16004846f08c6 0x220c1cc8a730fd9 0x1a1418d891b0dae 0x1e5418887d90f72)) (q (w 0x1ac434d8c47080e 0x3b342eb87c5075a 0x11bc23184690e6e 0x11a440486830012) (w 0xc46004846308de 0x1012203c8230d71 0x13e22ebc3ff142a 0x180c75246838a3e))) (q (q (w 0x18fc3e285f9051a 0x1ae435b85710c7a 0x246c188840f0826 0x1d243e2428d8012) (w 0x103c20986030c0a 0x246c358800908d2 0x1fbc4ca828c8623 0xa36188891b0cfe)) (q (w 0x1e7a188c7790f6d 0x6c2146c28d0c46 0x2f042aa4413813a 0x177c15882b28aab) (w 0x14944ce42b39db2 0x246c01e88e28c0b 0x11a4231828d1982 0xd82237c00908de))))) (q (q (q (q (w 0x37ba311c59303c6 0x16146f746858b16 0x19dc29c80148d37 0x5aa29cc5cb0866) (w 0xeaa39bc1691ea2 0xf361ad8287079a 0x21423a4c24b04ed 0x1ec3d747798cf2)) (q (w 0x2143d747958102 0x200434a47b780fe 0x24fc37d47b98ed6 0x1323f6c12d0fb3) (w 0x1d12026c06f00d2 0x2b7c13547f18aee 0x13242a285b29107 0x22ae03c8916912f))) (q (q (w 0x12c606e84b101a5 0x4047a341f183e2 0xbec85f48e380f2 0x25e62cc8e3c922f) (w 0x267617d86151501 0x26fe2bb84c31369 0x1a411e90b302d1 0x5440ab879e847b)) (q (w 0x28364cf8f348f3f 0x171c2a9855d0c39 0x12cc7b9461d8b86 0x138c68d85190a5a) (w 0x29a603c8ce294cb 0x3d2542ccff089d 0x1240b44a8d8cde 0x1b5c1c54abb80d2)))) (q (q (q (w 0x2b1603c85b88717 0x15640054ac78ae2 0x10cc5b14add8ad2 0x110c6d285b895bf) (w 0x11163fb89cb088a 0x1a52573c5531abd 0x3c9a1c1c3830c5e 0x75c0844af58c2e)) (q (w 0xe5c36b83fe8213 0x2c5623b841895f7 0x3dca591c5851c79 0x156427d4b258b32) (w 0xda620f8368967f 0x13ea302c1190c09 0x388a5b1c4e70226 0x3a42074b718732))) (q (q (w 0xc44884b778072 0x18146ad817909f6 0x1782018c1ef0ac2 0x1816056848f092a) (w 0x15ba488c1410a31 0x37aa2b7c46108d6 0x11ac4f54b7b8836 0x1ee63dc8a4a93d7)) (q (w 0x1f9a5b0cb610d8d 0x18025c2c14b0282 0x3b0c6224b8b9ebe 0x2e4e0028128971f) (w 0x2e560658b2509f1 0x183c47a84cf1c51 0x2aec39b4b9d91a6 0x20ec03c8f67168e)))))) (q (q (q (q (q (w 0xbec26786151196 0x1fac39a8715115a 0x31425cfc7e314a2 0x2e7c5ce4ba38fd2) (w 0x35f25cec8c9115a 0x5645cb4b9f85fe 0x2ede33c88da975f 0x183c558878f0bd9)) (q (w 0x2a6654c8a888f1f 0x2ee6133833d0d71 0x1ada592c59f1649 0x60c79b4b5b96b6) (w 0x1854179866897ab 0x259e4b38bb697b7 0x19da5f9c1810361 0x39407485170a66))) (q (q (w 0x2994076867681d3 0x3a427d84fd0a5e 0x16ca074c5cb09c6 0x2a3429d40ed92be) (w 0x13c47b985990316 0x3a24afc4e309ea 0xa3c1924007800e 0x18046c586770cb6)) (q (w 0x37bc21c8533128e 0x3a623284e3171a 0x20ec63690ef1159 0x13f407b811d0072) (w 0x1c07487e7083e 0x1e2e584e310f6 0x4a421c8b850a31 0x43bc41d40e98fce)))) (q (q (q (w 0xe445680e9021a 0x12442ec85df0c32 0x377c27c80f70ad2 0x138c0038f371ee6) (w 0x167c28a40078b96 0x1e27180070866 0x2a3c55884451721 0x22b403c8da70fee)) (q (w 0x148441d861109c6 0x3a6003851f11a2 0x92425c85a10cb5 0x172c28785fd0bf2) (w 0x290c79b41298c32 0x2ab4010832308ea 0x18f436f85fb0eee 0x114469c806f00d2))) (q (q (w 0x1fdc3fa8a8f0fca 0x37c26786111196 0x18ac63682210842 0x1474219895f0bb2) (w 0x2344094815109c6 0x1f9c290883b0a3e 0x172c0038ee11e66 0x184433f80e90c32)) (q (w 0x3a60958ccc800f 0x4a66988e25087d 0x1b92192c1510fcd 0x1466037844580d2) (w 0x20842d945338b72 0x138c29085148cb7 0x180c5f682588a2b 0x157c32d88d084b3))))) (q (q (q (q (w 0x130425784ab04b2 0x1b32065c0cb0a7a 0x32c5db42599fc2 0x13542d740cb91b2) (w 0x16642cf8f368b5f 0x79405c9048928f 0x1b44738495f860e 0x299603d8d469487)) (q (w 0x112c22980470861 0x30e0ec80c2951b 0x2b2556c0831891 0x32c2e14ab1856e) (w 0x54c1a64b8d8b8e 0x2f9c5db4bed8642 0x2fbe08e8bee97ff 0x28e2600c00711a5))) (q (q (w 0x4742908a3989c6 0x1ac44de4b85970a 0x26f65c285210a06 0x148433c8b9511b5) (w 0x23d42f34b9589c6 0x3bb400388d30c22 0x14845ca851b0842 0x26f446e8611170a)) (q (w 0x2e1429084e31bb2 0x48c81648f591b2 0x2e1600388d8937b 0x306a192c1570649) (w 0x133c32d41898312 0x234455188d8972b 0x138c5ff84e309f6 0x159c5db4aa391b2)))) (q (q (q (w 0x138c51d4bff91b2 0x345c94a3b97fe 0x2ffe60187969727 0x20ec2f8812b15f1) (w 0x2a8c46c80f70c22 0x251e51d894711ea 0x73251dc12b172d 0x2cc62a8f991406)) (q (w 0x74a501c1d902ae 0x23241cd80b90796 0x322c401836b05c2 0x251c46c861110f6) (w 0x7642718837118e 0x20ec552839b937a 0x19fc3fc871511ea 0x21ec50188d90c22))) (q (q (w 0x280c29e865a9407 0x114c0318c991036 0x3d9c456844b0842 0x234433f87f7151e) (w 0x20ec46c86110a3e 0x2ffa551c94711ea 0x1c1c2f890331a4a 0x20dc4638aa310b6)) (q (w 0x114c225806f0842 0x2a3c27188d51196 0x184433f87f71396 0x234446c88f51076) (w 0x1062551c9470a3e 0x16c4677806f0ebe 0x2354465903302d6 0x1fdc4e587f90e2a)))))))) (q (q (q (q (q (q (q (w 0x23d441d86110cfe 0x251c28f88d111b2 0x87c01f4aa59546 0x315404e89bd0fce) (w 0x21ec0618159163e 0x6ce2ac81b2963f 0x35406584ab1405 0x18c0d98f370176)) (q (w 0x20ec03a881b03b2 0x32e552885b11ea 0x69c3f384351405 0x18c05d81cd02fe) (w 0x206c04b832503b2 0x69e47a883b00ea 0x69c79b85591915 0x216c55184150196))) (q (q (w 0x2f540e640cb954a 0x280c0ab80b3086a 0x76406584f3137a 0x20ec03180751036) (w 0x2a9442d894711ea 0x32c2c881668197 0x2a3c3fc871509c6 0x20ec308867f0fee)) (q (w 0x59a065c8d911ea 0x22b403c8c8d1a02 0x23d441d84e30196 0x1fdc54787f90e2a) (w 0x133c46c86110cfe 0x32e4a3851f11a2 0x1c1c0b484450f2d 0x130c556885b01f2)))) (q (q (q (w 0x235446584c10992 0x14cc67741a78032 0x272c07c90330b62 0x7c479b44458fee) (w 0x111442d80970366 0x232c18781e5034e 0x1c5407b84e311aa 0x19fc3fb89cb0ff2)) (q (w 0x32c19280830256 0x236428f88d10c22 0x69e47a883b128e 0x1fe20d9c29d07d1) (w 0xf7a0f8c67f20aa 0x23246fd881b034e 0x144441b88c703e2 0x23d441d84e30256))) (q (q (w 0x184433f87f90e2a 0x2f520d3c94711b2 0xc960e981cf0176 0x13c404e90470521) (w 0xf1c58f80c31192 0xc941d68c21118e 0x2bfc456875d10f6 0x232c001885b00c6)) (q (w 0x206c3b2816900d2 0x1c5407b81a71bf6 0x2364308867f0ff2 0x32c47a883b128e) (w 0x37ec40d885b03b2 0x184433f87f90e2a 0xf7e47a883b11b2 0x1b94222ccef182d))))) (q (q (q (q (w 0x1a41ef80f92066 0x2354465876502d2 0x1fe438a88f51076 0x32c33f87f71396) (w 0x2364308851f11a2 0x2c5422743df928e 0x1b94025853388a2 0x23544658cef0ebe)) (q (w 0xf7c0b08f5701c2 0x2a3c4e588f51076 0x2344065867f0fee 0x251c46c86110a3e) (w 0x12c6748c8a8b23 0x16b460b853d0dca 0x234430888d51196 0x16444a388d90a3e))) (q (q (w 0x58407080f701fe 0x272c47a883b07be 0x32c33f87f7151e 0x1cda2c8c8d90c22) (w 0x134464c84510096 0xeb460387968fcf 0x1c140ec83250986 0x4025810708a2)) (q (w 0x3840b088d51196 0x1cdc542400190b6 0x16443f3881b0002 0x69c1ef81611eae) (w 0x1c544ca8a8f1396 0x19fc3fc87ef0fee 0x20ec27188cb0196 0x147c468861111ea)))) (q (q (q (w 0x322a000c94711b2 0x216c2b480f70836 0x12c59d40cb8002 0x1d7c372806902d2) (w 0x32c07c80ff088a 0x1fdc38a8a8f1396 0x2354465867f0ff2 0x234430888f51076)) (q (w 0x11d44a388d90a3e 0x377441d40cb8002 0x41e46c861111ea 0x23544658cef0a32) (w 0x147c46888f51076 0x69e0008475128e 0x305c46c86111041 0x235446581a70a32))) (q (q (w 0x251c28f88d1020e 0x69e06588f51076 0x106c21f8b931915 0x118446c88f5000e) (w 0x64446c8bb70ace 0x17c409688c7106e 0x23d441d84e3034e 0x32c00088d90c22)) (q (w 0xc3481c8b9c834f 0x76406981cd0302 0x2e1421f805900aa 0x234447a887b0a22) (w 0x27c23089470a3e 0xc9600081a710b6 0x74c1d6897f11a5 0xf7e0ec81570166)))))) (q (q (q (q (q (w 0x18c03c8a031159 0xf7c1cd812b1912 0x20ec33f87ef132a 0x32c46c861111ea) (w 0x40d3885b0ad2 0x646c8007064a 0x14f45478c9d1931 0x3dc33f865b0fee)) (q (w 0x206c03a84d1020e 0x184447a883b0002 0x251c46c851f11a2 0x26545ab8c008003) (w 0x42b8867f0fde 0x3cb2000c8d90c22 0xf0c5e290610b2e 0x268c36886a7073a))) (q (q (w 0x21ec2a488db0d02 0x14f400088dd11ea 0x1d458740cb90b6 0x206c26084211076) (w 0x2e3409585bf03fa 0x2f1c2c686d3056a 0x237447a84e30a3e 0x41e46c86110002)) (q (w 0x125a0d3c41f1915 0x2a6c5db4325862a 0x236408388d10196 0x32e29e800111ba) (w 0x23442b8827111b1 0x41e00088dd0b1a 0x67a1cdc6811899 0xf4c25388c71392)))) (q (q (q (w 0x1ab431586390cc2 0x232c1d6829106d6 0x11d429e887b11aa 0x272c3fc87730d02) (w 0x19fc3fa87e50fee 0x236c138852b099e 0x14ac4d543df91b2 0x17dc5bb827a8a23)) (q (w 0x2e4c32c8d330bea 0x6940e745919dba 0x4ac28e859103b2 0x105464580f70be2) (w 0xba4357851110da 0x18f433086670c56 0x1e445683df0d9a 0x9c42dc881b00c6))) (q (q (w 0x232c2d384cf1b9a 0x138c281887b11aa 0x118408388c90a7a 0x446e868108ea) (w 0x1f943fb89cb151e 0x236c065867f0fea 0x236430888f51076 0x236c1cd86cf11a2)) (q (w 0x14f400088dd10f6 0x76406941a5820e 0x1a2481c80071cfa 0x18c43d86c90d96) (w 0x206c04f8079115a 0x41c26785b900ea 0x237430884e30cfe 0x216c47a883b0002))))) (q (q (q (q (w 0x27a2003c1a50a92 0x3e0c616869305de 0x1c1d6829107d2 0x1dcc3f284cf04e2) (w 0x14fc33f87f90fea 0x235446588d10dba 0x23240d2868f08ea 0x1e06588d90c22)) (q (w 0xec27d80e506d9 0x138c28f8bc71bde 0x446e8007034b 0xa32003c53d020e) (w 0x2dc46e428d834e 0x55c701436d8002 0x144608384e307bf 0x17c400180df0519))) (q (q (w 0x1bc0c888cb0256 0x369c26785b900d2 0x14444de861109c6 0x1c1b68f3711a2) (w 0x20ec29e810711b2 0x1a3c36e428d91ea 0x12d44f886c5033e 0x14ac146851d0842)) (q (w 0x235446588d104e2 0x184400088dd09c6 0x369c3fb8a8f0322 0x126408388d90196) (w 0xa36003836d1e6e 0xad459e812b2041 0x3cdc146851f178e 0x446e84e306da)))) (q (q (q (w 0x369c3fc8715000e 0x41c46c88f51076 0x1a045db428d8a7a 0x236400088dd051a) (w 0xdb628189aa851b 0xadc06b81bd01b9 0x18ac0c686af0752 0x136c33082e90a76)) (q (w 0x126425383ed1e6e 0x16e440d806306da 0x1f9426782711b9a 0x1fdc3fa86811396) (w 0x15042a3867f11b6 0x235446588d10a92 0x184400088dd09c6 0x1c29e810711b2))) (q (q (w 0x23d441d828d10b6 0x692003c0cb1192 0x446e81070a7a 0xed46f24007800e) (w 0x41e28786cc8197 0xfa20c6cc4b09f5 0x51c4d041a5876a 0xd6c15582d4837b)) (q (w 0x21140808864851b 0x10f42598cf485ab 0x107404d849686db 0x154422c854c8a23) (w 0xd1c171835088b3 0xd6c50842e384a6 0xd1c0778960868f 0x3944b040eb81d6))))))) (q (q (q (q (q (q (w 0x19dc1af83631422 0x3ae18c85cb01d6 0xae4077c113066d 0x94c14b82290bb6) (w 0x3ac00983190b96 0xc64072834c84a7 0xae419b434784a6 0xa5a29dc2290bb6)) (q (w 0x17ec1a3853b1782 0x172c00980eb04a6 0x2bf420640eb8632 0x103c11582538bba) (w 0x172c2fd85f904ae 0x11ba1a3c87501d6 0x1772129c2530456 0x19dc114853b09de))) (q (q (w 0xd445b686c307a6 0x95c2fe805d05c6 0x3ac18c85cb04a6 0x94a12bc34710ea) (w 0x43fa075c5cb01d6 0xb8e03c86171b6a 0x24aa075c00901d5 0x172c12b80eb0872)) (q (w 0x18cc1e9868c81d7 0x95e23283630c6e 0xd221a3c6791205 0xd8e07585f30632) (w 0x3052206c2fb19ad 0xd2229dc0791602 0x2b2a2a6c319078e 0x4fe18c8d5d027e)))) (q (q (q (w 0xd4402e814f081d 0xc6411582291f1e 0xc641eb8348829f 0x113a2a8c0eb0be6) (w 0x230403c83e51c4e 0x21621f2c94f109e 0xbec46088c31412 0xae42ef841507ca)) (q (w 0xeb41ad82970452 0x154455f8a6306c6 0x186430185cb06d6 0x242f9813f0842) (w 0x19e4461413f81d6 0x242f9814e86b7 0x4fe09f8aa901d6 0x4fc48084a3068d))) (q (q (w 0x4fe07585f30a9a 0x138429784910015 0x53c2ef4363834e 0xd4429c841b04ae) (w 0xd8c20781531cda 0x10cc2718d0d0cee 0x172c2f9813f0872 0x3ae07580090632)) (q (w 0xcda09fc4911c45 0xa5a0a7c2290746 0x27e4564835f0aaa 0x44c07580090632) (w 0x3a72075c5cb1632 0x159c35642578d12 0xf961148e7a86c7 0x103e1df8abd1565))))) (q (q (q (q (w 0x3ac34b8d7108dd 0x14be1148c8681d7 0x230229ccf730bb1 0x3dba2a6c6110c2a) (w 0x22a22a8c5530aba 0x47448d45558226 0x1b5446b4591821a 0x5aa2f9c1e90732)) (q (w 0x11942d245f58202 0x7841fd45a588c2 0x1b44e886e48bef 0x1a360a187428c73) (w 0x8ac199831d08dd 0x281c4fe46938672 0xd0a34bc3c3140a 0xe6a361c3411f56))) (q (q (w 0x157440447058d9e 0x1b4484a47378aa6 0x1f9e3698f8a8e87 0x2eba220c05d0881) (w 0xc8c0c4481b8b1e 0x20861e28a1a8313 0x4522aac11f0aa9 0x12145e4411583d6)) (q (w 0x20ee0938862890b 0x1a6a1e0c3c11085 0x13ac488469b89d2 0xf161e2840e9087) (w 0x11ca102c5a30409 0x187c3ea440f89ae 0xda6091836888e7 0x2432205c60f0815)))) (q (q (q (w 0x19ac12b461f8c0e 0x1f560048d9e84af 0x262a42dc1d91f9d 0x1a042b648638c0e) (w 0x21d621189be8adb 0x3612454c60f14d1 0xbe456948ad8c0e 0x226e1dd889a918f)) (q (w 0x9923dcc37f0f71 0x4c411e420b8416 0x13603c804c847b 0x263a132c46b08b5) (w 0x97c47544098812 0x115e30a845688b7 0xf4a464c60b1289 0xb4c2fd48cb8012))) (q (q (w 0x379a46ac66b1516 0x2c23748d78da6 0x23d630b88c291d7 0x3b92486c287177d) (w 0xa26144828f0cb2 0x244600681531479 0x38b2495c58d1bdd 0xcc24a3c3b51996)) (q (w 0x19bc12b8abd123e 0x1b2c36485ef0ca6 0x17be239866084af 0x370a48fc5190e75) (w 0xc1c1fd494f8726 0x13fc34b829712d2 0x19d418d81b90452 0xe5c4b581ed0672)))))) (q (q (q (q (q (w 0x1aac544498b824a 0x263e01e88c28d57 0x26862b98577033d 0x692104c5890411) (w 0x8dc3e6458985fe 0x2d243ab83448f9b 0x1d5e40d88f0868b 0x9e24d1c6091795)) (q (w 0x26f6112885513c2 0x26fe33d822511b5 0x236a4e8c5251d0d 0xadc06949e98456) (w 0x326c74e81c90556 0x8bc1d6894506da 0xc6c1a18341143e 0x39fc4ac8e4d0cde))) (q (q (w 0x5bc0958147125e 0xdac598882f03be 0x229c4f48bad0672 0x1dcc1f085a71186) (w 0x1fbc4b787f90eba 0xade08d8327000a 0x2e64417836b1661 0x1dcc46182b70102)) (q (w 0x1f1c53f42b78ff2 0x303a1b6c70b0e2a 0x60c12c49e98552 0x18f476441838d0e) (w 0x151c3b983bc84b3 0x15dc2b987f913fb 0x133c138867f0cb6 0x2ecc7f989d09407)))) (q (q (q (w 0x240c5018f94940b 0x1844502893b1d26 0x21c44aa891d129a 0xd7448682969407) (w 0xc7437789f91592 0x14946ed435d89ce 0xfc05585de921b 0x2ae20f822b0b96)) (q (w 0x1fe2502cd490cfd 0x2bc6d380cd0e06 0x25641e781d317c2 0x20bc50285710af2) (w 0x18c47a88c31d8e 0x124e24980d8815f 0x2132502c4cf1275 0x114c2d584150a7a))) (q (q (w 0x19fc3fb8a8f1396 0x15c44cf8bbc940f 0x2b245b58a05140e 0x1e74273831d13f2) (w 0x18c057808100f6 0x24ec47a81e102de 0x255450188a7121a 0x2fbc33a8b78815f)) (q (w 0x5e60bc890d9e5e 0x1b5a502c1e1015e 0x18045398b6b0ca6 0xd0c1a0822f075a) (w 0x2e1c33f87f90eba 0x229c2b7843d0156 0x19cc00288f50a06 0x230c50f89450636))))) (q (q (q (q (w 0x19d4588831911e2 0x5b45018d6f0256 0x3cbc5028525015e 0x5ca055c955015e) (w 0x65c32d40af82f2 0x1dcc38182f91662 0x1ec3fc882f1d8e 0x230c47a879d0cfe)) (q (w 0x229c4388a0306ba 0x26820b6c90300c6 0x3b1c2d8865b1eae 0x272c547891d129a) (w 0x5e647a867f0fee 0x1e74273817f0ddd 0x644031817900f6 0x2aa20b6cfbb02da))) (q (q (w 0x154c4d2417996d6 0x24340b9419789ca 0x149408f81e313a2 0x47c057435d9276) (w 0x33437f82cc815f 0x1dcc3818de52036 0x26d42d884290f8e 0xb3603b887505f2)) (q (w 0x38a46ac89fd0fd5 0x221c36686150c7a 0xb342bc857312b2 0x24744a68ec710ea) (w 0x20bc48182f910e2 0x70409581df06ba 0x230c0a288f1037e 0x47c0a3892f1406)))) (q (q (q (w 0x6fe05781e103ae 0x240c87f82b702d9 0x75c50188c303c2 0x6fc08f8175015e) (w 0xbc75041c186ba 0x2552017c11f17de 0x151c3f841c18382 0x272c32d85b10a56)) (q (w 0x27da166c67f0fee 0x29e447846ef966e 0x32da0e0c8a70382 0x70449784e312f2) (w 0x47c05781d7037e 0x1bba057c35d0b4e 0xdbc16682eb0986 0xbc480d903307d2))) (q (q (w 0x272c3fc877307ce 0x27da0dfd0ff0fee 0xbc42d684c30a82 0x5ba0e0d01b059a) (w 0x75c79782eb82da 0x47c46190ff056e 0xd741f08521125e 0xbaa377c0af12aa)) (q (w 0x25541ae811f05ea 0x75c0578521125e 0x107433a884c85d7 0x3cbc17542f59212) (w 0xf842b486ef05ea 0x704178876685eb 0xecc1d787731396 0x43fc0df87f90fee))))))))) (q (q (q (q (q (q (q (q (w 0x21c450188c311ea 0x24744a6847505ea 0xd74290892f023e 0x3b1a0dfc0af12aa) (w 0x406c0b782cd03be 0xadc797877302da 0x230c47a90ff0ff2 0x24744a688711406)) (q (w 0xf84290892f023e 0x5b6057895506ba 0x19bc05b90111c35 0x3cbc73f890912b2) (w 0xd744b782eb0256 0x2bc1f08521125e 0x47c3778fff037e 0x20ec10541bf82da))) (q (q (w 0x23242e58c6d066a 0x1fbc33f89bf0c06 0x1bbc7ff8287037e 0x5b64aa811f02da) (w 0xf3c80889e90bed 0x262c2b485591c36 0xce44b5866f114e 0x148449780ab072e)) (q (w 0x25540b68903023e 0x2dfc4a241bf815e 0x353c117863d14da 0x15e41d6833f1d96) (w 0x26540df895915f6 0x1fe43f7875d12de 0x25ac0f6867321fe 0x240c74980ab1186)))) (q (q (q (w 0xd742d3811f02da 0x2bc290892f12aa 0x23c44538a788157 0x77c34640ab8156) (w 0x1e74028874882db 0x4b42f841bf9042 0x32d44e441c189be 0x1dcc4ca89cb180e)) (q (w 0x19fc3fc87ef0fee 0xbec761420b876a 0xade098833b11c2 0x1e7421c85630a39) (w 0x15c431e82b70032 0x31145fc8f5b045e 0x30844388387183a 0x25144a6829d076a))) (q (q (w 0x19ec10588db0256 0x23844a6892f03e2 0x1d7444d82e10676 0x98c3fc8773034a) (w 0x19fc3f7896f132a 0xcec470820a856f 0x30244f8865a8417 0x1cac39e87810862)) (q (w 0x32d412087250e52 0x1fdc5478387188a 0x2654603896f04c6 0x4c433d829d0fde) (w 0x226c19d88e103e2 0xed43ae8773034a 0x82c170867f0ff2 0x20a2166c6790bc6))))) (q (q (q (q (w 0x3d7417f84351e8a 0x1c943e2873d08ea 0x8bc76182410032 0xe1c5378c45196a) (w 0x22ec60e8679056e 0x98c49388d310d2 0x1fbc4ca8c0712de 0x4c433d812b053a)) (q (w 0x226c19d88e103e2 0x1d746108773034a 0xb8433f87f9076a 0x32b20f8c2cd0416) (w 0xe746bd420b8ad6 0xade281896684c7 0x378a166c23716b5 0x1dcc06542e186e2))) (q (q (w 0x1dcc64840cb901e 0x16cc6ea87c685d7 0x1f0a17ac37f0a92 0x37fa1aec37f0a92) (w 0xed41f340cb8196 0x130c2118a568863 0x158e2b989c6886b 0x324a026c04d0f75)) (q (w 0x185c64645f792ea 0x19b469f86cc8ddf 0xa5c5458a7a8e4b 0x1d264b388d88e57) (w 0x1d223b3c4c30b61 0x16a422540018002 0x233c0038a828e93 0x236415b88d111b2)))) (q (q (q (w 0xade2af8704800f 0xb1616082c50bd9 0x21ec2c682b7176d 0x2364003800111ba) (w 0x1ba2000c8d912ce 0x18bc5ed40078766 0xaee15d8bb4856f 0x1aa374c1312045)) (q (w 0x1ae3308667053e 0xd8214fc4b71e95 0x34c24484db095a 0xd86059807b01b6) (w 0x1c1618e810b0665 0x2a9c06d84890159 0x313a3e1c287060e 0x2af400047c5a0b6))) (q (q (w 0x20864408dbe8fe3 0xb321ccc3990001 0x44c0df4829876a 0x278472d90a702f2) (w 0x327a0bcc8a710aa 0x229c55e892313f2 0x5e46d488f0837f 0x23240558851137e)) (q (w 0x5e601e8945084e 0x229c0bc86191379 0x9240df4855807a 0x5e401e8855049e) (w 0x6fe650826682f3 0x3f6a42ac113193d 0x35bc815487b8c7e 0x2f92443c3191786)))))) (q (q (q (q (q (w 0x221c43f8855078a 0x214243fc8f1114e 0x3dc443c0ab21de 0x267c55e8d62919f) (w 0x233c45383cb8796 0x4b469748d19186 0xce409f8ee691a7 0x1e74115841f09c2)) (q (w 0x21543398675063a 0x22a246ccd6f027f 0x2e5449d48db9942 0x8bc2fd8b7d0a3e) (w 0x346432981bf0b96 0xccc5b583891b26 0x1e429e8335041e 0x24ba0dfc0ab10a2))) (q (q (w 0x236c4a281bf0c4e 0x23643ce84e700f2 0xcd410780ab10a2 0x230c43f88f5027e) (w 0x34447b941bf90aa 0x4d4736892f0316 0x236c4a28c890256 0x139c27f85d50b9e)) (q (w 0x214419d8d6f0f3a 0x4fc19a820f0156 0x2154461887f11ea 0x2ac4288079037e) (w 0x1a14008413f9186 0x163c6f741bf8d36 0x189e271813f0a3e 0x2a3c4e58f570889)))) (q (q (q (w 0x18a2342c67f0fee 0x25143c882370e6a 0x147421084390a66 0x1c8c3be868518ee) (w 0x3fc26f8c030dda 0x24744a68327110e 0x24ec03c84e30082 0x2ac428812d0256)) (q (w 0x1b5c21c8e9c8c53 0x236c14b82d3128a 0x83c11483ff07f6 0xce40ed86730636) (w 0x18a463888710666 0x2ac42888cf114e 0x214446186271302 0x234443f88f50156))) (q (q (w 0x1a64461413f827e 0x24bc055885111ea 0x1b2209fc87f027e 0xee41ac46278d0e) (w 0x1c546018afe86b3 0x43fc87787f901fe 0x2e5a314c0790d0a 0x397419c46858b1e)) (q (w 0xd7c14b4699974e 0x135c16b80da86bf 0x1b262ac8b2e85af 0x30c23beca871511) (w 0x3ac000479d8b3a 0x21fe683846e81d7 0x3c94443c10d08dd 0x341a453c4e317ce))))) (q (q (q (q (w 0xec3cd48cf8296 0x4f4237479b96c6 0x23662cb89ea91a3 0x446091811108dd) (w 0xb4246dc5791459 0xb24325823b18c2 0x15842e142c98776 0x165c71e42d183ea)) (q (w 0x192e6ca8b408b87 0x72a46ec67b0001 0x11ba25dc1cf0976 0xd3a0a9c15b02a6) (w 0x4fa47ac05300a2 0x214209fc92f02f2 0x19e449d41798156 0x243601e89269213))) (q (q (w 0x74a491c03d1249 0x293c35a496780ba 0x11c623883ea9317 0x430a395d0a10e55) (w 0x161c313459b8b36 0x43ec585846e8b0f 0x26866768ec48c4f 0x341a4dacdc90c71)) (q (w 0x12a474449bd82ae 0xdf61be8740937f 0x147243fc15310fd 0x27a621989d18b3e) (w 0x3ba131c3c904c5 0x49468440ef863a 0xdfc29d49fd8002 0xb861d782e08a77)))) (q (q (q (w 0x280e2a4837f0ef9 0x428a468c8d102e5 0x10a42864a0585fe 0x89434c44298272) (w 0x1b8c3bf46998002 0x1dfe0f281d28dc7 0x36da503c14b08dd 0x12ac5c54a098ca2)) (q (w 0x281c68d4a118ca2 0x192e3258000940f 0x281e50381411a35 0x286e5a68f631695) (w 0x299251ec4e5167d 0xccc0004a4f83be 0x35546a688d08667 0x95474e48d183be))) (q (q (w 0x2e41ee81d094cb 0x303c55f841294d3 0x43e087817f14d2 0x2992209c00b1f39) (w 0x3c55f83a1071e 0x19d427789de801f 0x13be17d8d0a871f 0x36c06a82ad0159)) (q (w 0x5400888ea815b 0x3563228e2e802b 0x2962156ccef0f2e 0x2592475c6510b3a) (w 0x23843b5870d1a4e 0x4c412049df8676 0x299685680008483 0x28b2008c0110825))))))) (q (q (q (q (q (q (w 0x24fa209c5730a82 0x52516c8910262 0x43a4536c5570ace 0x103c2af85c894e7) (w 0x11fc20c440f83fa 0x1e343f28bab0cd2 0x29e617e84d30c2a 0x345253dc0f71d7d)) (q (w 0x18b47324a7f9c6e 0x245e11b8916950b 0x4142003c3af000d 0x2551c81915aa) (w 0x12d452c4397872e 0x23024b6c59d12da 0x51c6de4a598cf2 0x2a9e33c898e954b))) (q (q (w 0x2ace4608aad916e 0x2acc52c8c391185 0x54437048c5918a 0x1b860ed83cf0b42) (w 0x252cc123034d 0x168c8854ab396ea 0x2b2e33684fc957b 0x3fc6408c031a4d)) (q (w 0x37747a685f095a7 0x10840104ad395a6 0x2b4c457883715ab 0x196c67785490ebe) (w 0x184445e88b32066 0x2a3c3fc8715099e 0x23046d387f71396 0x138c2ba857b0ae2)))) (q (q (q (w 0x22be46286b1162e 0x2242569d0ad11b9 0xb161f383e9058a 0x127e06d849f0115) (w 0x1f242108c531175 0x2304462867f0fde 0x21641cf862695f7 0x2c464e58a889603)) (q (w 0x16c258acb951181 0x133c0f28b01115e 0x230c4c788b70872 0x2a3c57d8aa31396) (w 0x2304210867f0fee 0xe2a457cb150a7a 0x2a8c35885a710ee 0x19fc3fb8a8f0842))) (q (q (w 0x216434788c1118a 0xe2e58a88af0a92 0x22be87d8b0b0f31 0x127c05c839306b5) (w 0x76443b85b10982 0x32b446e449f85d2 0x127c2d4844b082a 0x764457836b195e)) (q (w 0x14f455189cb02be 0x19fc3fb8a8f0842 0x10e4460838b1162 0x22be68688dc893f) (w 0x1bb406f81a70f31 0x3494037806908be 0x22bc6458415089e 0x272c43b88bd1166))))) (q (q (q (q (w 0x2a3c21089f10a7a 0x10e4460867f0fee 0x127e24f88590a82 0x140420a87490a0d) (w 0x216433d8001024a 0x22dc293898f0a92 0x57c2d3853d093e 0x1fdc54787ef12de)) (q (w 0x127e21088c10cfe 0x2a0a283cadd034d 0xb1224fc8c1093e 0x40cc3a289ab0d66) (w 0xb148568858858b 0x179c24d8001131e 0x108445e88b30cf6 0x1fbc3e487f90ee6))) (q (q (w 0x22c433f87f71396 0x2b4c46142c59186 0x16cc29582c48e93 0x272c24f88bb0892) (w 0xb161c5867f0fee 0x108416284cf08a1 0x2adc33f87f7151e 0x108433f87f7151e)) (q (w 0xd6a162c67904e2 0x834000435b97ce 0x4960928000841b 0x1d9a1c5c53f0ac5) (w 0x106c28044498aee 0x45c000449f8ad2 0x1e664b08000822f 0x68e0ea81a303a5)))) (q (q (q (w 0x4a243bc1df2069 0x2094c46b0b2e 0x3184333431d863a 0x42641f448af8c8e) (w 0x1fd43f287f90ee6 0x22ee01e894c9163 0x2316213860b1b51 0x246ec1010535)) (q (w 0x87400043a18742 0x25864b58000843b 0x2198c3310001 0xe240004335866a) (w 0xe561ca80008713 0x208fc11f0001 0xce40004337866e 0x48609080008673))) (q (q (w 0x2085c10b0001 0x46c00041138226 0x49e09380008237 0x2111c2230001) (w 0xc9c1d443198632 0xcb619680008753 0x218dc31b0001 0x8a40004225844a)) (q (w 0x8ae11580008453 0x2116c3270459 0xe8c00043a5874a 0x25ae55480008747) (w 0x24c7d0ab0001 0x29ac0004aa3957e 0x3c619380f094d7 0x2554cbdd0001)))))) (q (q (q (q (q (w 0xd940004abf974a 0x2b26564800086cb 0x2531ca630001 0x2cd40004ad397be) (w 0x2bee5a5800095bb 0x2580cba70001 0x30f40004b15975a 0x2c6660e8000962f)) (q (w 0x248ac9150001 0x31cc000488b9116 0x2cbe63f8000963f 0x259accad0001) (w 0x320c00049b19362 0x2cee6348000966f 0x200bc0170001 0x36c400049e793ce))) (q (q (w 0x2cfe7098000967b 0x24d2c9a50001 0x3a5c0004b4b9b2e 0x2d8e7268000969b) (w 0x25b5ce6d0001 0xc5c0004a019402 0x2db67498000862f 0x2572cae50001)) (q (w 0x34340004b759766 0x2de6773800096ef 0x3b725becd5d0001 0x2da40004b7f864e) (w 0x2e1672b800096d3 0x25c3cfad0001 0x2ccc0004b8b981e 0x2e367c080009667)))) (q (q (q (w 0x25cbcff70001 0x3f7c0004b9997ea 0x2e968628000973b 0x28a5d3cd3b0001) (w 0xc9c57940a3864e 0x5de193817695e7 0x25d5c3271b8d 0x1384000426584ca)) (q (w 0x39e073800089c3 0x241dc83b0001 0x26e4000486b90d6 0x11619380449373) (w 0x1aa25d6c3271e25 0x213400046a9864e 0x2dc65b88000909b 0x24fcc9f90001))) (q (q (w 0x17cc00043c5878a 0x94e12980008be7 0x21f2c3e50001 0x1554000414f829e) (w 0xc9e1938b928aab 0x2349c6930001 0x14bc0004b939ade 0x65e0cb80008a5f)) (q (w 0x212bc2570001 0x2bc00040ab8156 0x2ebe67e8000815f 0x2105c20b0001) (w 0xbc0004bb39d42 0x5e60bc8000805f 0x23cdc79b0001 0xf2c000413f827e))))) (q (q (q (q (w 0x3be07780008797 0x242ac8550001 0x286c00047058e0a 0x234646880009437) (w 0x2087c10f0001 0xe3c000400f801e 0x64038000871f 0x9a61348ee908a1)) (q (w 0x52403c0750be9 0x2e422acc5590ad2 0x25dc7a74acd959a 0x84419f83b90686) (w 0xbbc4ed4bb58426 0x105c56649db8476 0x34bc4fb810300de 0x25cc4ca8c211112))) (q (q (w 0x38bc2ba857b0c0e 0x298220bc63f099e 0xf9c54486611e62 0x105c3b487bb0fbe) (w 0x2a0471782f70af6 0xed431f860713b6 0x30544604417899e 0x298631e8ee493b7)) (q (w 0x19de344831b0ced 0x1a265518b5d1715 0x2024059817f08c5 0x60c55e81d3039e) (w 0x60e00483db1fae 0x1fc21d8c51f0761 0x2c542ed446392be 0x1a4455a495f8cfa)))) (q (q (q (w 0x1a4626780770ffa 0x1054348816d1059 0x388c27085df1236 0x1a3c19a8339063a) (w 0x172c30185251272 0x1a4630c88c10cfa 0x1d7c067809314f1 0x1f1c3e087970e06)) (q (w 0x3a2c2d9862d0846 0x20b417e80771586 0x3f945b5891b02da 0x14f42ac853110de) (w 0x1a4411585d51abe 0x24644a486191182 0x24e4267815f1896 0x202430185290a4a))) (q (q (w 0x25c437340938cfa 0x177c2b8841512b6 0x2c5436e8e2313d6 0x8945b68b3d12ae) (w 0x24c4a1861b0516 0x57c625867d0d1e 0x20242928939099e 0x1a64711895e8127)) (q (w 0x14c633e868f044a 0x20b409581df02dd 0x114482e87b300c6 0x30ec3e78a8f14fa) (w 0x11462138607099e 0x8942988b151671 0x2e7447745318cfa 0x19f4145845112ae)))))))) (q (q (q (q (q (q (q (w 0x2a8c754869488a3 0x255c3f086531002 0x3bd431e89bf0cc2 0x139c5d3841106d6) (w 0x18ac24884ff0cea 0x106c41d88a30bb2 0x142c0448b288d23 0xfe45a5896f0056)) (q (w 0x112c3658aaf0f0e 0x108416d82dd0966 0x17e477a85fb1ee6 0x364c329868711aa) (w 0x257c114832d052e 0x105441d88a31c46 0x15343488a5f0906 0x19f433b868f099e))) (q (q (w 0x230422889430b96 0x8a45af44839272 0x120c34983391dea 0x297c27884ed0cee) (w 0x19f434788a30d22 0x250c2e5854d099e 0x149449c88c108a2 0x2402241c15f1896)) (q (w 0xbd63f8886f05ea 0x246c21b8db3001e 0x175419a8339063a 0x12ce2e588a3083e) (w 0x1fc436e8b330d8d 0x10dc6d9800f1516 0x6a45a944ed8ca2 0x19dc2b78297035e)))) (q (q (q (w 0x13b448d84e709fe 0x13842ef8229065a 0x172c34788a31c46 0x8a418d82968353) (w 0x1a4c19c83331b66 0x228c04984b30352 0x250c2e584cf0cfa 0x312c292893908a2)) (q (w 0x23c173409382be 0x1640b683d5135a 0x9540c78e9d00ba 0x13fc14b85590ca6) (w 0xccc4fc86750636 0x19f42e588a30d26 0xcb444e84fe811f 0x95a0d4c41b0cea))) (q (q (w 0xeac1e6857107f2 0xa3c29e8559138e 0xf341fb82e6835f 0xc9212bc28f0756) (w 0x6bc12b81ad03d6 0xfcc02e805902de 0x194c12a8e9d0842 0xbd202cc461051e)) (q (w 0x74a0d6c8a31546 0x3f940f089ff0d7a 0x13fc6c985590756 0x139c16982db05ba) (w 0x16421e891b0c02 0x6b45c9828f0ca6 0x23c0d483350ba6 0x1184232841b07ca))))) (q (q (q (q (w 0x228c30c88c10126 0x57c62585210d1e 0x172c2928939099e 0x14c424140598cfa) (w 0x1494018405980b2 0x3946f788cc8063 0x16342718f2517ce 0xdf2047c51f1352)) (q (w 0x38041f4409386e2 0x194455740e5819a 0x33741d68fed035b 0x30fc2d1896f07c2) (w 0x255c26785b30f76 0x6be49c853d11b6 0x26d212ac11d1625 0x1da43b6896f0e1e))) (q (q (w 0x1c1c7608cd284af 0x1c541b689950f8e 0xb6e81e82f10e16 0x250a17ac0f921c9) (w 0xb3c331860901d6 0x23bc35687410c56 0xfa41b5837706de 0x305414184c7077a)) (q (w 0x3b0429e854105f6 0x1a0417885ad0b62 0x1f1c4ab8cf912aa 0x1c4438a82db0fca) (w 0x24644a482570c72 0xfd4366425785ea 0x182c33f42cf8d8a 0x24ec3ab892e85b7)))) (q (q (q (w 0x100440d84a2864b 0x1b5424e8dd086db 0x147c757855f03d2 0xdb61b688e511be) (w 0x239c0ac867b0f31 0xdb6192836d124a 0x240c281867b027d 0xedc1dd836d007a)) (q (w 0x2c8c7b9436d875a 0x138c28f8eaf1bb2 0x161442b8c4686fb 0xede271851f15be) (w 0xf362ae8553188d 0x37bc1e6867b0f35 0x138c28f8adf076e 0x5344c743b79202))) (q (q (w 0x98e3688262829b 0x378a1e6ca65125d 0x1edc74043f386ee 0xfd608f831716da) (w 0x12ce18381f707f5 0x9ac39887f51b4d 0xbf403b8613098f 0x13b608f8339041e)) (q (w 0x12cc3e186790799 0x20940fb8795016a 0x1ebc14b892d09da 0x27e411582290636) (w 0x47c44783390666 0x7de47b83f5116e 0x24bc1e6c6791259 0x7de47b81f70732)))))) (q (q (q (q (q (w 0x2a021fac0070e3d 0x18fc71444ed85fe 0x40f417880c68a63 0x2ebc5b040c787ce) (w 0x16b618d8e9c8adf 0x2c6a2e9c41f16f1 0x1dc2634639863a 0x5b4412861705f2)) (q (w 0x27e4107822b0f5e 0x24b40fb811f0672 0x5bc0318242898f 0x1cd4598882503be) (w 0x185c87f87f90ee6 0x47c107822b132e 0x131c1b5892d03ee 0x1a46657892c8487))) (q (q (w 0x1ebc0b6882505f2 0x3a5234cc92d0c2e 0x107c2708b790d4a 0x2ecc19a831d0d32) (w 0x131c1b58243162a 0x90e0fb811f125a 0x2de415c86a50c75 0x6a45d9841f09c2)) (q (w 0x131e1128b15066a 0x24bc1748fbd14c5 0x249c30586790d22 0x1edc26387af1f92) (w 0x89459e831706d6 0x24b44478243116e 0x18a20fbc1f7023e 0xbb47d442438c2e)))) (q (q (q (w 0x131e2a08cc4862f 0x42314c55f1245 0x2422008c4e709ca 0x17402f46919246) (w 0x1a6633c894480bf 0x1b1a352c1130669 0xbb471f46bd8786 0xc1c05c84928d8f)) (q (w 0xc1e0f287f108c6 0x1e62249c3c5069d 0x18cc405471f82a6 0x664011832a8e83) (w 0x2ba3abc719142e 0x147c33d8679169a 0x13040f385c0815f 0x10546c0844b1032))) (q (q (w 0x4ac28d842109f2 0x147c271858f15de 0x2a3c3fc87150aa2 0x20e4308867f0fee) (w 0x138c2a884fb015e 0x147c1ad45518a3e 0x28ec0b2435b89c6 0x15442c5835b01ee)) (q (w 0x184433f87f90e2a 0x2be55680af1072 0xcda023c0470dd9 0x15a468e435b8452) (w 0x19fc6538c988aa3 0x1d2633c87488ddb 0x3dc6408ab909fd 0x4ac037806902ca))))) (q (q (q (q (w 0x1c545478ccd0b72 0x14f42a385410ae2 0x9c416287f90fee 0x18442678da71506) (w 0x22dc27188b3117a 0x1d2442c8679154e 0x3ab2057c0af1172 0x230c2718a011bb2)) (q (w 0x20e40a385210cf2 0x19ec55388b7015e 0xb162678e2e815f 0x2892057c0af1181) (w 0x19820c3c4e9030e 0x265445744e9898a 0x1d263fa87e50fde 0x19220d9c1b30521))) (q (q (w 0x185c5674795932a 0x1ece5d6851a8f5f 0x21ba3dbc67b134d 0xb5608082d5007a) (w 0xf842d387b71131 0x58a3dbc6d50abe 0x13044fd86071daa 0x250c2138f6d0b8a)) (q (w 0x118449681350146 0x1b542af8e0508d6 0x58e0f487b70a3e 0x58a2e2c5932195) (w 0x17144b441638cf6 0x36ec1cf8ed90372 0x58c07b82d51042 0x38143db851f03d2)))) (q (q (q (w 0x1eca0b1c6d50abe 0xb442df84fb0956 0x162c79284e30a3e 0x58c427803d108a) (w 0x58e36a855f1c0a 0xb468648963015d 0xb5628f849d1755 0x11442782d11285)) (q (w 0xb54004867b125a 0x3642168c1630daa 0xb442af81fb0012 0x2f9c0868daa85ab) (w 0x2ac400a8011061a 0x172412a8a3509ba 0xe341cf8be90a4a 0xb440fd855f05aa))) (q (q (w 0x58e36a81630012 0x58e0b187610be5 0xcca168c6330029 0xafc53b42d58732) (w 0x18cc80f839a871b 0x16fe2af86cf1c92 0x250a2f9ca750ed1 0x27542bc817710c6)) (q (w 0xed41f38769132a 0x464437837712ae 0x228c2df476193da 0x6842d4844c8f67) (w 0x3440148023003e 0x256c19590331dc6 0x1c6450b8a511396 0x1dac3b6877112de))))))) (q (w 0xddc6f183e70ed2 0x854068401f884e 0x256c2b98ee313ee 0xcac81984490a16) (w 0x1dc44b78a171396 0x109c1bb87690ed6 0x8e00f83af0766 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,106114818875444),(1,19949194611137382822494212),(3,14352044306644888641580),(4,163),(5,119860593524869),(7,631419243840446822990715346996),(8,14161658060),(10,14631420108),(11,81922609283100),(13,15975150599754777567237),(15,144296839352532792371056536982067301556244),(16,12102523335812707876934),(17,436940173486757513062604228425966527160340),(18,10920940892388331790341),(21,515044718053547161499015979150),(22,421967749017621098016838501415330152333316),(23,972861641346555956),(24,1013398987137556628),(27,7674732831760427630725),(29,120960776290437),(30,16979533911),(34,1139537709519003701),(35,15089756444153048276996),(38,874017103607209583076580728841),(44,77077544373559905412423800),(47,896320791733747847),(51,1072087508490764745174706987016),(53,61146719133637255188899671666298519568),(54,1261030437598470149),(57,14906410421716555104311),(70,92369178460297),(71,1148557008301645986),(73,15089999660526313381934),(74,8681133780854952417782217212092445),(81,9335092916379678318617),(85,138548733771828),(86,515044717463179285298995593348),(87,1376296),(91,17114554525),(96,51682885181447),(97,67103315912816914985099409),(99,435582533303392589543607963695422059651101),(101,38386973832963681350393873),(104,14647106643980540108804),(106,4685909895568496910398),(114,53174637196502568180384569106167373832),(115,9371635106162500165684),(116,122060220710935),(117,15503646772),(118,3579082725447514112020),(119,103365100068916),(120,100067571884085),(121,116010960257179),(131,77078245444445487419154622),(132,999920074092650643),(133,84122639949876),(135,631416521395998294261552521268),(136,10537312390),(137,10000425012),(138,8117414155484079988869),(139,86321931657268),(141,84122639835188),(143,10268876852),(144,86321663090740),(146,10537312308),(147,10000310324),(148,1148544363515281623),(157,25994340335139282386731012),(159,9298122889581065871412),(164,855784545856987271),(166,968374535467466804),(167,1139508573870653492),(169,118209782145156),(177,139103321989175),(182,84122572824711),(187,9372085527150213128245),(188,138546787024920),(193,5172583968451382450638161341087864),(195,76472749435906351315771549),(196,118210050556051),(198,8117513229725864738840),(203,123709756219444),(207,307041169708493860410606764060),(209,8191210138977971642510),(210,1441221704109449264),(211,120960708673669),(212,8338851663156190806068),(214,77077544405123039915147454),(215,626465367878302198700765011990),(217,11806461199907992092717),(221,886453928013460628651850924055),(222,972895729965277320),(223,8302007728900404772999),(224,8214675502402940111637174663929862),(227,8228238735114278961292),(248,21103948867122305497852509274935459865),(251,117658012532788),(252,77380661294731186580938902),(256,7181353014),(257,1657385142991986736),(258,9408807865323961450646),(260,1153045214363582624),(261,1139528916379344948),(262,123709487816756),(267,1315075283132653581),(268,1315079681179164676),(269,1747425245675167748),(270,95119098552372),(273,92919806599220),(274,11342749748),(276,11611185204),(277,11074052148),(278,774711505958502453),(286,56628540022791),(287,10920940888539705581585),(288,727939572737552810368399777815),(289,2576165633193382391273614012031001),(297,8560307152787258523700),(298,120960775823493),(299,8052413747579061154962553893527577),(300,72238003663396509284024368),(301,1035923583082487942),(302,1035927981531652230),(304,1382790498151249048521751127997607798269591556),(305,1148557006153900205),(306,51512270585850958307763853447292944406),(308,54504352009753514187822073206347735048),(312,8120967262),(319,1013430327178821792),(321,123323420585954960468361245),(322,38085074311363111413989420),(324,631424986385772040807891001506),(325,69825901371479),(326,105016045478050),(328,544992733879058492),(330,1072087508490764745174707019784),(331,102266259734690),(333,11807303351597028188180),(335,15436669071),(339,126034501461787381667758092),(342,8032148671856153267978860698812478),(345,68312426258419626032734356),(346,123709958054086),(347,1657393387718156329),(349,130302598029444),(354,572017632325910590),(356,128462463042712374295846959),(357,13577272056596035665965),(358,38387453524891682654838825),(359,9408965508355497402529),(360,139104127500494),(362,1139516820543406132),(363,557135586046667262227242877063),(365,25233924199),(368,562985691509088278),(369,544974042382540825),(373,1950128466028929083),(376,1441187617906696221),(378,423386195674996755),(387,547232368628052524074869596212),(390,869296994543485073),(392,3006815),(393,102816216842384),(394,15034097808),(395,13577272069241694445609),(396,12282388532),(397,12550823988),(398,12013690932),(402,1134975282261442614),(403,702645114753835061),(404,4685909895568966475801),(406,103915862663220),(407,1139534415414354126),(408,103366039732276),(409,103366039601204),(410,97867541938228),(411,846774597487591476),(412,103365100077108),(418,18740379562070184911118358),(419,138551350992960),(428,15385156547615750807578),(429,846774598091571252),(430,4612122911576070422557),(431,1130507421997170850),(432,67706339872994892100804743),(433,1139548160517578940),(434,118210654576692),(435,124258908332187),(436,738676660283441285),(438,4686031507602916499503),(446,139103322169494),(449,1711436584051908637),(450,307041168638452088749129302044),(451,307041168527758110209454997532),(452,106115557187636),(453,563003285842878534),(454,628940642424331258975598264367),(455,1067469123385524276),(456,990911779286171854),(457,1139514621251829917),(458,106115557072948),(459,106115556941876),(460,139101174472756),(461,9445881522747390787746),(464,103915459944500),(465,139100905906228),(466,139100905775156),(468,7084401006900166230069),(472,1013430877068910798),(475,1040455223410688064),(478,6490633543660572011995914073202717),(479,869299743725289634),(480,1139516821147631763),(481,1148524020670759074),(482,869299743725207604),(485,869299742315806772),(486,14362320982),(488,1657385142521823273),(489,1148522920622260386),(490,140200551743650),(492,9445881522744773197999),(495,999917328870793351),(497,1860056471602651158),(498,1017926228882333748),(502,1657381843852976176),(503,1153060607929049209),(505,2398355982999265452054),(506,262462935697606831461552660484),(512,139103321989303),(515,572008833883758614),(516,693272718940605442248134565896),(517,12101528030948404568089),(518,292766963879583764),(519,633901772974222062693402550417),(520,950348591616016516),(521,436899197472710678),(523,2576128494085509465159893655134233),(524,178125984538628),(532,1540282755446136839),(534,463924093772226582),(535,3837386685925652897799),(536,1441221704109490231),(538,3837359668178327298056),(541,126458200178887),(542,117661570228358),(543,126457663250566),(544,126458401448087),(546,980554901272097694701622673437),(548,193520556761167),(552,378854386888878612412627607593),(555,111233277801816091586273297),(556,1567320846489067548),(557,13578280981662708080657),(559,15053020595190753755202),(561,515044718680813022298317660212),(563,572008834085142588),(564,932334193106534532),(566,8191322758105713942663),(567,9798992004),(568,4058770128960685047856),(569,4575283464424686731308),(573,2150098845719558013830939430526982),(577,631419545739725205540602617976),(578,1153060606855192724),(583,108313439338637),(585,7121267462454033694772),(589,13209454081026391023695),(590,9445872500154771898583),(591,118761014403220),(593,1139528366354800704),(594,227057674674255),(596,1724939137671037008),(600,7637744768020833730696),(601,7121298999746925633681),(605,932349587209011350),(611,2150175606465101724096830399414301),(623,14942159953224739758086),(624,129757539770420),(628,1657385143260479567),(630,4058752123908024418321),(631,4685765761687045349398),(635,54500498020120385993879010974596907074),(643,968387180119621765),(648,8707854109071897665669),(649,14966907031),(650,122060220711065),(652,1787965337627672585),(663,1139534963693428788),(664,111225861345971597763682345),(665,12102523335812036231172),(667,122060220588185),(668,1062977070576648398),(669,4611978774945101717526),(678,1376361),(680,7564011834922329342097),(682,81922609283096),(684,14832746653),(685,1139532215585316984),(689,436899747497435206),(694,1148557006959247517),(695,42540468357468524448313100551071072308),(704,17614218290707897049534109230584750124),(705,12913288357382778961998),(707,1153061707440677054),(708,1441221704109449233),(712,84122639843448),(717,9408825870374608806038),(722,1144037465621446861),(726,5172586445540940328912192267370548),(727,1585320401457348625),(732,933473892937211103989964414984),(735,1148557008301211768),(737,1148538315999994006),(738,9445746396615620690065),(745,120960373006388),(747,9445602263833949544608),(756,4464607518978239553577),(759,7464233776522854812820152871403564),(760,544992731194376212),(761,1445725305683058743),(762,1261037034668236808),(763,1967557155357204428403404875931654),(770,8560063959507563290756),(782,77379738971042150021128352),(783,196821105041495),(785,1013423726082072711),(786,140204712665183),(787,8117414157133615865990),(788,1139532216121892960),(792,1639378441399271468),(796,707147614802567220),(797,138554371571884),(804,1720444883556900943),(805,7969961817126437175348),(807,13503584176538181550126),(812,131407076245678),(813,544992736026787920),(814,968389374981496855),(827,1148542163887808564),(833,1013430876867543236),(834,15101255830),(836,5172559195142712144406017662394420),(837,1017933926738911415),(838,720660062952104071),(840,123159664599136),(841,103364026220596),(843,1148524020670759033),(844,138553901129830),(845,1013430327178879111),(850,97867541930036),(852,76472860093818156591759413),(853,436899744141484054),(855,9335115473969160388796),(862,77380661420844620732268706),(865,93702598165046503502168070),(867,122105418765569890686672925),(868,986391683225854100),(879,1751936540138848260),(880,1148536115432759443),(881,252565762797351157964002607108),(882,1787965337157812228),(883,1477237308465479748),(884,1261038133911388167),(885,1823994134176776196),(886,4464580493529835577361),(887,12101609091893540757529),(888,188574767759422),(889,31435871731111196889497625),(890,1589840493960421398),(891,1445714860993806384),(892,8781695141208057700527),(893,122113314174702019078897693),(894,3318029),(895,3318031),(896,3481873),(897,3547409),(898,103364361871412),(899,1585336894333083677),(900,37480722203628425615786028),(903,3449113),(905,3514649),(906,3547417),(907,3318043),(908,3416349),(909,3514653),(910,3547421),(911,968378385771298868),(912,3252517),(914,103372566488501108851007558),(915,3252519),(917,631419546256495279721288138914),(919,3449129),(920,3481897),(922,3547433),(923,123709890871416),(924,14352044320389790793794),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(928,130305886191669),(929,1148557007093506231),(930,14942340130748496445506),(931,175926223011857),(932,1697926885487018031),(935,2213847999418284015624),(938,3547445),(939,126032730542820661523546117),(940,9408884439714182652111),(942,3547447),(943,3252549),(944,628950010160438593820192940087),(945,7932987261437885997188),(946,153933305790469),(947,193520556818511),(953,3547457),(954,3252551),(956,138548666638360),(957,3318085),(958,436899745752399932),(959,8191223667918795579534),(960,3318087),(961,3318109),(965,3023177),(966,3481929),(967,33249260505569135985737753),(969,1585335794821365789),(970,1860056472005386319),(971,14610298737421724516418),(972,104465886789684),(973,66498890018105930992320564),(974,1148540514956050552),(975,1144032512986611838),(976,227055460081686),(977,3449175),(979,139103120875677),(982,2150098845719631841347876782391300),(983,10921017453581997228039),(985,140204712927352),(988,4612172457769041264669),(994,1148557008100139170),(996,3383655),(997,1860056472005124151),(998,4685941425712683999273),(1002,9445881505701604622486),(1004,435607954788752551008007783661828038606854),(1005,544983387358961689),(1010,3481969),(1011,1148541613930717359),(1014,435607954788752551008007783661828038647814),(1016,869298643609600052),(1017,571992890830938134),(1021,1040435979809554582),(1022,59378191638545),(1024,3416445),(1025,65591494578024475215929478),(1027,1261037034668236817),(1028,119860593524856),(1029,16912416821),(1034,193520556802065),(1035,824242854582845560),(1037,15101255863),(1041,210560637919254),(1044,38387453524891682856165417),(1045,68009752068149049088393352),(1050,7121289985950399873177),(1051,999917328870719671),(1056,548888),(1057,972895730300821651),(1062,990907379897016372),(1066,1134989028707237940),(1067,8302016736649415344333),(1069,67102135271651103778979985),(1072,53171269989667405922270528087676854318),(1073,227057674805335),(1077,66498890018109781162639412),(1078,1477237858758156356),(1082,53332153065494),(1083,7969682573058819367045),(1084,16913375373),(1085,38387232159455902125654064),(1086,1010196854899879905402200621122),(1087,69823436044574058253271172),(1088,138003474841748),(1089,31433842382078812268707848),(1090,4685909891719199383574),(1091,84122639843460),(1092,1720444884026351671),(1093,92918665863220),(1094,4685909891719199383577),(1096,14905446628856040898589),(1098,11990775497364351410180),(1099,193522435891277),(1100,9445746396616225054880),(1101,1396185707164606511),(1103,14906410433264178700348),(1104,140204712665261),(1106,1148557009173881015),(1107,9335065929974876938374),(1108,10920936392636995239961),(1109,3579091732647842619414),(1110,463918595743858696),(1112,113945944440100115360260144),(1114,9408663734191759048854),(1117,68177841971287),(1119,13577290084189959888913),(1122,544992185599582233),(1123,2398355975300804952081),(1124,1135033558257049705),(1125,140200551833772),(1127,8523368657784918974599),(1128,972861642084851764),(1129,421967749342159459622661945971799740309508),(1131,77077323035185856701276317),(1132,1153061707776221399),(1134,96725429056282854917644313),(1136,1491011),(1137,3579082710605180936217),(1141,9445881522747994726607),(1142,33249260505569136455524390),(1146,104465886683271),(1151,262474118076966323544475885574),(1156,138553498476640),(1158,1139537163924217958),(1159,463924094242054166),(1160,69521425950599287018021011),(1161,7121127828872801714200),(1162,66498889801911708402352180),(1163,10920936398135492943908),(1165,80273342496888),(1167,262463237744553761984097697801),(1168,3800421121490753363990),(1173,9408852906269715611783),(1179,66498188942734347585355909),(1183,122414069709916001290829830),(1184,869295345343234198),(1187,572017630178148407),(1189,1000345016090395721732169203716),(1191,9335178530957926088861),(1193,13577871048543031533609),(1198,76473782525577637195653173),(1200,869292595154722868),(1202,435607954788752551008007783661828038639622),(1203,8191250689517230866567),(1204,108313439240333),(1205,103366375276596),(1206,77380661434343326463181007),(1207,3383639),(1209,3383607),(1210,436875554885640197),(1211,1396185707164590121),(1212,120411020517526),(1213,1071984270166614182),(1214,1261055728110739476),(1215,210015244574782),(1216,544992732268142614),(1217,1697926885419786295),(1218,391851652166107156),(1219,14161658053),(1220,1860043276791767065),(1221,572017632124526662),(1222,138003475005588),(1223,100615381483572),(1224,1153061709319864540),(1225,17114521753),(1226,3383679),(1228,981885336094474395),(1229,1134995625105686592),(1230,495449289687285801),(1231,106115691282594),(1232,6490685541978626338274668043575349),(1233,13577375654783446548521),(1234,1013430876531531828),(1235,88518739886144),(1236,140202833797270),(1237,311992929939422362203222278210),(1238,9408708756992618053774),(1239,46525129951315658936051423037645537286),(1240,1148557007965921332),(1241,89168609670513698986409990),(1243,572013784035213392),(1244,10939998260),(1245,1148536666665402518),(1246,1040450275608510599),(1248,1157494381789249600),(1249,140200014823574),(1250,140200014921878),(1252,58492522448082075042694697135748079645),(1253,3514721),(1254,436899745752399889),(1255,176478126587984),(1256,968389382498730134),(1257,1153061709319864508),(1259,4685968442362645954608),(1260,10921089541962360733732),(1261,1441244247788888124),(1262,7010469897823791005838),(1263,1029998151617980629241661956118),(1264,869296994543542434),(1265,999917878961578119),(1266,7464798320405253933122178593194032),(1267,9445872513899069415476),(1268,1040449725517127830),(1270,84122639728692),(1271,1153060608666992819),(1272,1477237858623922246),(1273,139103322169492),(1274,1148555358832615535),(1275,262470492037476332793191841836),(1276,12617670708),(1277,1013429776952729720),(1278,106113879220276),(1279,1153061705292841113),(1280,120960708714548),(1281,563003284097843229),(1282,3579091732649453518865),(1283,69823657410009289765101700),(1284,9445881510652964102334),(1285,77380587498732848208527522),(1286,7121289983750705512497),(1287,1139529467074683028),(1288,77380661335267432793235622),(1289,3579091732649453535280),(1290,105015844151461),(1291,3416373),(1292,13208364209916567019527),(1293,77380661164097658315481140),(1294,77681785922458677255782542),(1295,463918594066292758),(1296,21542936680),(1297,3657725124163509793078142807580692743651999752),(1298,9335052421375286984858),(1299,140204712927420),(1300,9445881507353825247385),(1301,572013781887467568),(1302,381133864561195213698560981336115002925074),(1303,436900846740570134),(1304,193522435891229),(1305,572010484829126678),(1306,1153060607324987597),(1307,127558516768877),(1308,118761685418117),(1310,120411020042388),(1311,257511175245285881634546302984),(1312,628941247698974383220416757902),(1313,1148557007093506210),(1314,139102718148813),(1315,124828343131208804029096006),(1316,129757943185445),(1317,1441220604597764125),(1318,4685936913316963606553),(1319,936832844864520327),(1320,3449161),(1321,2892105),(1322,3837359667078345834504),(1323,3837359668177857462280),(1324,120960708747397),(1325,2150190453584585897409895756611588),(1326,32039854985043497856811012),(1327,1135034664614461636),(1328,77078245372369198797570159),(1329,1139514621251829812),(1330,16979828788),(1331,13614165527149926465544),(1332,9408839372927153684625),(1333,100616321007668),(1334,16980353230),(1335,139102919516317),(1336,1139538264241840292),(1337,9408979015305015074978),(1341,124809335308309),(1343,9445881521098660233415),(1344,4058752123908024418352),(1345,8120967260),(1346,21104030004188964360348868416266231852),(1347,194068164886588),(1348,23623114844),(1350,812187197062890234389511913540),(1351,3514697),(1352,31435650284601823887392776),(1353,31435023104310517017395208),(1354,3578983638010448625672),(1355,4686035980413466624029),(1356,436899744141484052),(1357,140204712665245),(1358,153941761531912),(1359,193520556818449),(1360,9408839379524223475862),(1361,851275997957562420),(1362,972895729965277332),(1364,1148524020133707828),(1365,238048428613670),(1367,9408911457463387553982),(1369,103366039478324),(1370,3837359667078345818120),(1371,1477237858892300356),(1372,1477288986652958799),(1373,153934245339143),(1374,9408771827179080302737),(1375,972892981387534388),(1376,4058770142156972343376),(1377,3984965147614998298672),(1378,933473892937211103989964546073),(1379,933471777132081951143509696537),(1380,97868145918004),(1381,138003206406292),(1384,1139548159443697837),(1385,77380661434328480908329012),(1386,12102523388041120841804),(1387,436887649513578516),(1388,3579082725447514095624),(1389,1139538264241578148),(1390,97866468073524),(1391,8523409190731657134287),(1392,463918594066161684),(1393,1261038134985170951),(1394,140754468184116),(1395,123709756571796),(1396,2629913),(1397,2398346971949840908308),(1398,2398355979149095649300),(1400,9445881522747927412910),(1401,42540427859498684541034905750920675381),(1402,10921017453581997211673),(1403,118761349423125),(1404,122060287959190),(1405,77378373754321719448969268),(1406,127558516768901),(1407,153934379556886),(1408,124807187562548),(1409,2398346971949840908296),(1410,227059285286982),(1411,1148555359906676919),(1412,572014334193418278),(1413,990895282853224595),(1414,126457663250599),(1415,3837283093786361249800),(1416,28790497372),(1418,124805576818740),(1419,1139529467074682932),(1420,118208037281844),(1422,12282208403),(1423,1139516820878950452),(1424,140203706269883),(1426,14967038149),(1427,62870046267194771252543621),(1429,67707446749699107198189704),(1430,139102717714579),(1431,1139516820879081524),(1432,1441187618913329169),(1434,990910128676118580),(1435,77380587498732847335899188),(1437,1139542110049198132),(1439,68010194789996373361197108),(1440,118761685811348),(1441,163279154610184),(1442,216195324652494868),(1443,10920940892388331929625),(1444,1333091880732508185),(1445,8117513254467359785012),(1446,1139534415212519476),(1447,1914090321752105008),(1448,1477237857079926792),(1449,1148531716178313370),(1450,7674638264415596716168),(1451,210015244574814),(1452,38387453524886736060530736),(1453,4685968447862754230310),(1457,97867541979188),(1458,1013430327178879174),(1459,968374535333118072),(1460,631417429234187241342173872180),(1462,1008912430745722932),(1463,1153027620096893081),(1464,1067465274826399796),(1465,1148557009174143198),(1466,11342602292),(1467,896305396288897076),(1468,990907379896852532),(1469,123709555318932),(1470,100615582687284),(1471,864795044049289269),(1472,33551491928950896100589612),(1473,202317321011297),(1474,100616455241780),(1475,67706967008232606685118516),(1476,1860056472005386327),(1477,9408623198495906701364),(1478,103366375317556),(1479,421967083977700032731452289480930111832068),(1480,1477237858892283912),(1481,11946467380),(1482,66527433597020),(1483,6420205617060791918644),(1484,1139538264241578036),(1485,626464157218722869561577939092),(1486,9408663720446252744756),(1487,4685936913316963360785),(1488,1044962122310688903),(1489,1927670940025290832),(1490,633902377916684141336506335284),(1491,103366039642164),(1492,12101951378660031537177),(1494,5756068781163868618805),(1495,137999716352052),(1496,9445881521095975510191),(1497,116009483796532),(1498,51510160965148391471071185977613787161),(1500,63476640706440619343634452076992585736),(1501,13208364209916567281702),(1506,1153061709319749822),(1510,1148555358832672879),(1511,1540300897656692758),(1512,999899734335553686),(1513,10920940892388331929617),(1515,66497856797758229383905413),(1516,864788446912512165),(1521,9445746381770133438626),(1523,1139534415280095380),(1524,1139516821281816738),(1525,8781668101464324505702),(1526,118209782268051),(1528,69825498636310),(1529,6936818032816577216652),(1531,238057085739056),(1532,1720444882952609847),(1533,138004548583588),(1534,76472675441733133644497041),(1537,14647012062339038109700),(1538,869298093987987519),(1539,1720444883154198590),(1541,1139540462862303411),(1546,175926223011881),(1547,980554901272097694702830632989),(1548,1540287703248216083),(1551,869296994543140880),(1552,1396149973036507155),(1553,106115154460822),(1554,118210453495986),(1556,3088681),(1557,88514981232656),(1562,8191210140627239051399),(1563,1153061709319692481),(1564,140204712845505),(1567,139103053660280),(1568,9445881522746316783736),(1569,122609976574072),(1570,1396149423549374502),(1573,119305065381912),(1582,9445602263833278414911),(1583,118207634505848),(1585,1148557009039663292),(1586,13024392226159095652360),(1587,66524816048169),(1589,9298127387684947132540),(1596,13208337187765825708079),(1600,168797668150216573936684183442075429158916),(1605,120960709066900),(1606,12101532530699875459097),(1608,1441221708136063035),(1614,120960708673605),(1617,257506036793989630105254789128),(1618,31433842382078812268691464),(1620,120960708026389),(1625,8191322758106854899847),(1626,1720444883154100286),(1628,7305658333200229924999),(1633,31435650401719606072344584),(1635,1148548762098712766),(1636,67103352950441142610067576),(1638,122060220711062),(1639,10921224649951181832200),(1640,544758600885731275451612209160),(1642,3837283093786361233416),(1644,76473265944715673285705885),(1645,7969961825925885624440),(1647,3837283092686849622024),(1648,1657385142991847469),(1650,119860592836685),(1651,436900845264011305),(1653,45944641940083268456448024),(1654,122408425186410819356295234),(1655,119688342092277903713206338),(1656,31433842382079911780335624),(1657,2109610787560103620623638798213128),(1659,123159329734855),(1660,1585335794821480477),(1663,999917328870326343),(1666,3579091732646768836616),(1671,1720444882952626235),(1673,9482774996051469942962),(1674,9445881521098660233422),(1675,9445881522747927675086),(1677,69823657410009289765077124),(1679,1153061709118554287),(1680,1612349146718330967),(1681,6493974569610130817159),(1682,12987985065750416711748),(1684,14905541226988472623148),(1686,1396172513696210991),(1690,193520556818524),(1696,1139534415279980692),(1697,1589831148849922128),(1699,7674566190327542120583),(1703,227056064118871),(1704,7969961814377993674887),(1707,24025817167),(1708,4058752123909836505136),(1709,972865490711117959),(1717,5903665252851260727429),(1721,118761685827734),(1723,732917933985560745725237952520),(1728,1477237856945774609),(1729,227054990180374),(1732,846818997066093715233740349462),(1735,1148557008368713906),(1737,137454457340082),(1740,38386973864500974041096214),(1747,3080313),(1751,8301967182757513920662),(1753,1040455772629491847),(1756,8120721449),(1761,1139548160517439645),(1767,194069641347094),(1772,972895731106570390),(1775,118761350340756),(1776,9408879927867479834831),(1777,292768064666525718),(1778,1441187619047546897),(1783,999917878962176135),(1784,999917878962151559),(1785,1040453574143393927),(1789,153933305790481),(1790,3800421130838347161622),(1791,14093884482798926438455),(1795,139102650605721),(1796,4848065414793214095374973951721618),(1802,9408852908468268966048),(1803,1396185707835744278),(1804,13503584176538181550119),(1809,138554371571901),(1810,999919528296767623),(1811,2695489),(1812,13577299091389214629929),(1813,1914090322020401200),(1814,1720444884026400823),(1815,4685968444013859700798),(1820,69521425955105635693084806),(1823,14905446626656480772125),(1824,8191250689517230932103),(1825,1148524020133838998),(1827,1148557009039925468),(1833,626464157034187868781952508037),(1839,139654017433777),(1842,2576128490155799620174094440783916),(1843,188022327271431),(1844,123707340300436),(1847,77380661434355418943291554),(1850,1040455223477985427),(1852,1153061709319757944),(1854,16040902799),(1856,1013416029299310728),(1857,1139529467074682901),(1858,1441220604597608465),(1861,468427693735067656),(1863,1612358492567167014),(1870,631419243840446821342454792354),(1871,4058752127205888016406),(1873,1148557008100139191),(1875,1148555359436914863),(1877,468412845831389201),(1879,139103322169540),(1880,7464233776522854857858349510787138),(1883,2576128491667288936085707345477676),(1885,1157564200911634496),(1887,124809335308436),(1890,14906410433264178700341),(1894,1008926177124515936),(1898,79172890468361),(1899,1153060608667254963),(1900,8744747577974843482260),(1901,9445800424966601416864),(1903,8560329705974398238855),(1905,119687567288493311217205314),(1914,1071984270166999175),(1916,11363433064927097757716),(1922,47193029724323313617874886896212115460),(1925,37782953658532082238308398),(1926,7464798320405253554815960462368816),(1928,89464975227449398050234376),(1930,9408979015306290380975),(1932,738671712145571973),(1933,1540282755446136851),(1938,139103322169477),(1939,10920940892388331913241),(1944,15089914069593136472110),(1950,14905446628856175190060),(1951,100616454529047),(1952,1585336894333091927),(1953,69825901346903),(1955,436899743067701256),(1956,4685936918814521786416),(1962,1013430876867526816),(1963,12987985065750416695304),(1965,1720444884026400827),(1968,15089828501747556081668),(1971,12101532530699741241369),(1974,123710025072760),(1976,13577299091389214728261),(1977,14631420101),(1979,131407076245671),(1981,77078245408419437031456921),(1983,88520953921552),(1988,6494042131851214160008),(1991,105015642783906),(1992,77077138486657784109834360),(1993,5608377720134768689176),(2002,906265805156997957200971833399),(2003,9298172442926566744188),(2005,10847144917140509089798),(2016,210015244238895),(2022,7748727289405614060789395989651518),(2026,589328980125787105439928926342),(2027,100615448461432),(2028,9371990951566763212966),(2029,4058752123909970722864),(2034,84122774044792),(2035,140202699489400),(2036,9408843882573826580626),(2037,572014333119815688),(2040,1013428674756812935),(2042,138554371514557),(2044,3023169),(2050,1661885441667964945),(2053,13577299091387939422253),(2054,292768062317445137),(2056,140204511453359),(2057,170437120548886),(2059,154488296628246),(2061,122113314174702019078856733),(2063,1148541615004549240),(2066,77078245408419437501218966),(2067,170435509936150),(2068,194070715285591),(2069,1135007721545826428),(2071,292766962805800977),(2073,193520556679197),(2075,1481744757793030224),(2076,837766848812695697),(2077,436900845264027665),(2078,1441221704109383721),(2080,1040455773099253903),(2082,9445881522747994783951),(2085,11363464594521126412293),(2086,7674566190327676338225),(2087,307041168638452088749129244700),(2091,4685936913316963295240),(2092,117661570228367),(2093,1148557006153965730),(2095,9445881522748531531966),(2096,1153061709319626942),(2098,837764099563708551),(2099,2576140874392338483305826174320684),(2107,1008876143573262423),(2108,7121267469051774681250),(2110,1153061709319610556),(2114,67102135271651103980306574),(2118,9445872497402972487837),(2125,14906410421716555120693),(2128,1148545463831945391),(2135,227061969379350),(2136,10330568524684251570196),(2139,61147003097276738669403987538306531372),(2140,38386973832971925674164232),(2141,153933305774097),(2142,1130507972356915350),(2144,1860113097994985494),(2148,463918594066292761),(2150,77379554481075717401714808),(2151,3023159),(2152,1842030526073356337),(2164,9408979015305954599074),(2165,436900843653111828),(2166,8523265057398753345686),(2167,66523205148692),(2172,9408965504507206820030),(2175,25233924137),(2176,178127125389316),(2181,8191286718314249896081),(2182,62568921720526574835605640),(2183,139103389196452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539748 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142c19e86070bd5 0x7c3e4896f084e 0x158a10ac9191292 0x40cc22489f70a82) (w 0x8543a687bb0536 0x7c1d983af0046 0x7e4a48919084e 0x11244e485730b61)) (q (w 0x8e26787690f76 0x20b410ac1df06c1 0x18c21b0c2e905fe 0x1f747d284710546) (w 0x16cc2a087450fa6 0x272c19590330892 0xfac3b58771142e 0x133c011897306c2))) (q (q (w 0x252448c868f003e 0x43448d837701ee 0x46443789ed023a 0x1d843d989390d62) (w 0x52417d80ae803f 0xa8e1f383eb075a 0x2b405085a52109 0x1ec0ef80b3149e)) (q (w 0x2a7c2d8882d0982 0x228c28189570af2 0x80a03dc939102e 0x2c1c0a4863d0a9a) (w 0x16c42b8836107b6 0x272c03d8681099e 0x4643b787710fca 0x7c477810d1236)))) (q (q (q (w 0x246c1518939023a 0x4644378377021a 0x47400f88ef13da 0x276c7fc8e28803f) (w 0x17042608ff1015e 0x18fc303857103c6 0x255c0bb89431e86 0xddc08e810d1236)) (q (w 0x169c4f6811910de 0x16fc00f85250abe 0x104200fc8a3003e 0x157c45182551ab6) (w 0x7c2928be709ce 0x19b4753894280f7 0x221427f8a1f12ae 0x394c0e3841f015e))) (q (q (w 0x228c2b58bfd012e 0x23bc7f2812b003e 0x77c03d8939028a 0x119426d80368293) (w 0x3cc0c784ff08d6 0x22144ab4037851e 0x23bc0958a69038f 0x2faa101c1df028a)) (q (w 0x34c48782d905a6 0x3f9c20e809b1d7e 0x15c42898d9912ae 0x4ac00f80370406) (w 0x2040a288ef027a 0x77c03d89391fca 0x4ac0d780b90292 0x77c03d814511de))))) (q (q (q (q (w 0x77c03d81ae806f 0x123c00884fe827b 0x430204dc0990136 0x8c1d685a3035a) (w 0x2ecc44283f312ae 0x123c01a809b09fe 0xf844a489190132 0x5144778fe50256)) (q (w 0x71a04dc86f1272 0x228c5ec90391642 0x24e478c81af87c2 0x2c9c06984ad095e) (w 0x71e04081df0176 0x2c9c0e181c91449 0x13fc20e800b09b6 0x17f432c400b83be))) (q (q (w 0x2f640d7827304da 0xf447d541af87c2 0xbdc1a18e670fca 0x178c4b9896f0ede) (w 0x196401183bd1e7a 0xea459083f30c7a 0xd8c36d8a630562 0x6bc06e8487090a)) (q (w 0x107401f83e11146 0x246423a87450e52 0x21d443784131292 0x15c451740239272) (w 0x19b433880110046 0x26c0e3843d0016 0x52401b813d099e 0x77c040807b1272)))) (q (q (q (w 0x50c7f2812b003e 0x2e0a288ef0a06 0x7e73783d320bd 0x2bc041807d1235) (w 0x8e17482fb01a6 0x24b201bc1230a0d 0x213a005c1470016 0x2e34057407b8cf2)) (q (w 0x11a04dc36b0103 0x76229844b003a 0x24b44ab8f431285 0x2de433a8b92808f) (w 0x2d0c45440d3883a 0x300c222413d80f2 0x5ac0b2903300de 0x2ba0a4c7131396))) (q (q (w 0x100447241af844a 0x2d3c38841c382c6 0x2b5c5a2816b0bca 0x71e17d860900f2) (w 0x251a0e4c4a90d6d 0x134c45f42038c7e 0x9b60ef910a844b 0xa3e08f85211549)) (q (w 0x52c0ba80551ae5 0x7da151c521023e 0xa04057428f851e 0xac633c89388503) (w 0x46e08d822b0671 0x2ba1b0c6790155 0xe5c19c43639116 0xfce1e2871e8753)))))) (q (q (q (q (q (w 0xe644d8849118c5 0x11161cc83608823 0xcd2224c6730665 0xea2085c10b063a) (w 0xf143cc43a9822e 0xa8e151864a8897 0x2852235c07f08dd 0x258420283ff0636)) (q (w 0x246a1d4c1ed0752 0x30d20a0c1410296 0x1562202c91b1fca 0x353c27f89431b66) (w 0x16ac66187bb082a 0x25a442644718c2a 0x1dc238853d0372 0x1b5c26a86cd0ae2))) (q (q (w 0xfec2598c1f05b2 0x228c14b828f1272 0x1b5c1e181ed022e 0x1c1448d868f0752) (w 0x19bc22488a30236 0x2bea08bc3330cea 0x7842d3882d0dae 0xea61cc88a3133e)) (q (w 0x1cd452887e508ad 0x13543e387bf0f82 0x169c5b680af0b5e 0x15244ab828f0af2) (w 0xe644aa839710de 0x246a1d4c3950752 0x1a4a22bc68d13f2 0xea40f089ed0d1a)))) (q (q (q (w 0xa5c169860088e3 0x8a431e8421106a 0xa2c7ed8a571286 0x2bc30a82fd00ee) (w 0xb545b6831b09aa 0x169c22483391146 0x20b414789570af2 0x1b5c2eb42d388e2)) (q (w 0xce40f08ba70636 0xb4e49c82d30b4e 0xf2c1ff803d0dad 0xce4103828f03c2) (w 0x3fa40e942d385a6 0x13c08b8705135a 0x115c0b783130d26 0xaa45b680af1fca))) (q (q (w 0xffc36880ab07f6 0xce40f082d3079e 0x19bc199404f8236 0x81c5b4804e822f) (w 0x2ec41fe404f8672 0xd82154c3c3052e 0x81c08b82a90da2 0x13c199831b0672)) (q (w 0x356a027c3390452 0xa5c0a180bf143a 0x46c11483cb08de 0xc6c2eb831d040e) (w 0xb4c0f083390666 0x1494468404f809e 0xbc6ad80888237 0x46c0fd8e810a4a))))) (q (q (q (q (w 0x2dd4017846a8237 0xbe08d8e810a4a 0x250a08dc445009d 0x3f946a7817300b2) (w 0x15242d787bb0456 0x46c49c886f105a 0xe640558397051e 0xc341fb856f005e)) (q (w 0x1b2c2b8838913c2 0xf0c3f889ff05b2 0x16602783951372 0xe6405586790751) (w 0xbc1cc80ab0562 0x24e202cc04f00b2 0xbc5b641438752 0x7ee2e78b1482e7))) (q (q (w 0x7ec55f85cd0905 0x2ac0b98671162a 0x13c01781430732 0x3cc68941fb8236) (w 0x81e82081cb03a6 0x3f9410384511285 0x2bc196850315ba 0x176c753861a840f)) (q (w 0x2d8c0d48b711fce 0xa3c0fd8207175e 0xe640558389072e 0x1fc40b983f907e2) (w 0x13c01781431372 0x24e2027c11b00b2 0xbe017804f0236 0xba027c07f015d)))) (q (q (q (w 0x8dc549402f823e 0x1fe42b880880b3 0x2ba018c1190061 0x1664766411b84fa) (w 0xb144ab41438b3e 0x6a61b68fc082e7 0x7ee1f58ae915fd 0x81e30386111285)) (q (w 0x35da13ec4330029 0x29ac564820f1f1e 0x19e40bc428f8632 0xac601e88648553) (w 0x2392162c0eb1265 0x167400a42d3807a 0x2fec35642d58b2e 0x7ae0f58d6a8627))) (q (q (w 0x244a0f4c1e91c29 0x57c051432d805e 0xc8e19183c08147 0x50a1b0c59f1be1) (w 0x79c2e241438b1e 0xea618c907886db 0x229a1e0c4eb1221 0x12b450843c38a4a)) (q (w 0xfc60048a068797 0x94a18bc609062d 0xa4c14442538012 0xa4e0ec86268513) (w 0xb5a1fbc5770869 0x127420740bd817a 0x4e009810e85af 0x1d5a087c397060d))))))) (q (q (q (q (q (q (w 0xe5c2314307820a 0xff6306882887f3 0x1a22207c4d51409 0x84c016443583b2) (w 0x111630a8a90805b 0x19bc564835f022d 0xc2618480ae86bf 0x2ba185c30b015d)) (q (w 0x874057421f843e 0xc0e18180ae843b 0x2ba187c30f015d 0xc1405744518c32) (w 0x9ce13980ae860b 0x2ba043c087015d 0x20c0574085810a 0x1f603e80ae8107))) (q (q (w 0x2ba111c223015d 0x91c0574245848a 0x92612480ae848f 0x2ba127c24f015d) (w 0x884057424d849a 0x89e11380ae8443 0x2ba13ac275015d 0x92c057426f84de)) (q (w 0x9e613c80ae8497 0x2ba13bc277015d 0x97c12d40af84f6 0x8b612f822c84b7) (w 0x186a046c25f0119 0x97c044427b84be 0x22e12f808a8113 0x177212fc5a11999)))) (q (q (q (w 0x9342fe4457835e 0x6ee4d981ba88c7 0x264185808301b9 0xf743298aae88d7) (w 0x24e44a986ae88e3 0x12c3d6448387c2 0x13fa1a1c343067e 0x156c271841d0246)) (q (w 0x138c341448588c2 0x10f402e87fa8923 0x6ba21ec463077e 0x177430a86331016) (w 0x106c30185cb0bb2 0x1af2231c2070c22 0x187c69089570c7a 0x1a9c405449d9146))) (q (q (w 0x1b5440544a98cd6 0x20b476a8b50895f 0x14e425784a88967 0x12542ae846508c2) (w 0x12542ae84a889ab 0x9cc1108be28953 0x106c45184a90bbe 0x9ce25784d5092a)) (q (w 0x106c26c8741092d 0xd3c47744958aba 0x17b40958135045e 0x250c213863f115a) (w 0x255c58287d48953 0x125c2dd85b50952 0x169c4d3899f0e82 0xf844a184271146))))) (q (q (q (q (w 0x255a257c7c909a6 0x16ec2da8d150c3e 0x18dc110849717f6 0x12cc3c387c9095e) (w 0x20b44a1842708c2 0x1f441544af9daa 0xc0c053846f016a 0x2e4c3f883970226)) (q (w 0x19cc5808b150002 0x125c13981af0bbe 0x29e451841b0aba 0x2fec33980010939) (w 0x1e1c0d787c90bbe 0x27ec24484b3095e 0x118c23280a70b76 0x250c2138525109e))) (q (q (w 0x157420d8491125a 0x7a42548956814f 0x134c3c387c9133e 0x228c4168ed50966) (w 0x13fa0f4c943084e 0x1f423784e70226 0xc3c24a80dd0106 0x21e431b81e903fa)) (q (w 0x118c05384870c66 0x157420d8491125a 0x96a053c525109e 0x2f440e984930166) (w 0x2bec5c985b71fae 0x432447788a30632 0x7f44a18525109e 0x10044aa867d03d3)))) (q (q (q (w 0x432447788a3077e 0x24b44a18525109e 0x1d041d442738922 0x1e4439a8b49045e) (w 0x9cc41684b305fa 0x109c45184630c6e 0x213c05390c911de 0x124449689430a4a)) (q (w 0x8fa139c55d0836 0x1e442f08735041e 0x122641684b304f6 0x213c053842708c6) (w 0x124449689430a4a 0x1256139855d0836 0x7a224ec27b0bc1 0x2841df849d045a))) (q (q (w 0x125426c8511092e 0x29c86488ef04e6 0x106c248892d1146 0x250c292884f0aba) (w 0x14e453d8ca4814f 0x1194230827b05f6 0x118c10780790836 0x149442780a71202)) (q (w 0x7a620d849d0aba 0x294438784090815 0x8b603c8a4b0eda 0x1e8c3978c191445) (w 0x9ce2058079084e 0x2c1c0c181231101 0x268c31e89570b2a 0x60e0f989430cc6)))))) (q (q (q (q (q (w 0x60a0f9ca5104e5 0x8b443781f30fc6 0x18ac319895505f6 0x2464231847503d2) (w 0x432447780a71202 0x24b44a18525109e 0x60e2ae841b0922 0x109c244862b0449)) (q (w 0x20b4480892d1286 0x20b417c81f30fc6 0x213c48c84630306 0x124449689430a4a) (w 0x29c480855d0836 0xbbc1ab89ae8307 0xfac1f3813305ee 0x21bc60c81650332))) (q (q (w 0x25bc389871b0ed6 0x1d343a98a17013e 0x2524755832b105a 0x244213884f1232) (w 0x12cc71387468267 0x21bc04f8199905a 0x6bc1bc81330202 0x4ce213884f041e)) (q (w 0x30640b2897d0375 0x1db44b787c90e1e 0x23ba0ddc4270ed2 0x19cc09581350696) (w 0x6ec1f383ad130a 0x2464089846f0082 0x19f41bf80f7084e 0x3aac416809f10de)))) (q (q (q (w 0x177c75f80f70066 0x149442784630266 0x24044968943084e 0x157420d84910306) (w 0x392019c955014e 0x1e4409587730e06 0x3b5425982ff161e 0x16f42da89fb105a)) (q (w 0x1c640cd40e58982 0x73c0bd816b0e1a 0x79c4378f8f01fe 0x415c416809f0142) (w 0x4ac0978f610a32 0x1e5c2b880911146 0x25242bf857d08be 0x213c7a184751232))) (q (q (w 0x227c762809a8123 0x152c0488d830ed2 0x23bc3a287390f52 0x29347a1857f0afa) (w 0xcc3478e4712ae 0x25242d38475092e 0x240407281831232 0x213c4a18427014e)) (q (w 0x106c248892d0a4a 0xce23284630aba 0x2467a18c911d6d 0xd4c1d5867d0101) (w 0x2444c488ef050a 0x292c1f382f705de 0x252440287ff0ee6 0x2404437837f1232))))) (q (q (q (q (w 0x204477409192aa 0xd4c1d7867d0756 0x8204dc9551202 0x13143bd86610f16) (w 0x26c4fb873f1702 0x292c1f382f705de 0x21bc1bf89191292 0x13a204dc9551202)) (q (w 0x3fc29940a18c82 0x1e5c3af851902d6 0x1c3c3f28c190142 0x1db43b7896f14a2) (w 0x24644a4809b0ed2 0x1a542a1886f084e 0x2404437837f0122 0x2ecc27f409192aa))) (q (q (w 0x24433e81af024a 0x12444968525109e 0x18ac319863712aa 0x250c23184750066) (w 0x29c2ae841b0306 0x24612583488067 0x114429c874108ad 0x11942e584610137)) (q (w 0x202a053c41b0066 0x21ba051c84f0146 0xce44aa81250a76 0x2c0c107836b221e) (w 0x3ac47781351106 0x29c03c82fb0146 0x106c248892d08c6 0x172c292884f0aba)))) (q (q (q (w 0xc3460240a78066 0x220a072c31b0682 0x394198820f141a 0x5a438589731146) (w 0x3ada072c1fd026a 0x3a7431e89571112 0x142c28484210c02 0x220c13382f3045e)) (q (w 0x24644518949041e 0x1cc4385899512de 0x4ce09a81690e22 0x36405a80d30115) (w 0x4cc2ef887901ba 0xe243f8830d057e 0xf94451847501ca 0x24040fe81630b96))) (q (q (w 0x116c41684d9014e 0x1e3423187310fca 0x23bc09a81690e22 0x1244496803301d6) (w 0x213c03c855d0836 0x1494051408b8a4a 0x157420d8491125a 0x118404d808b0066)) (q (w 0xcc2e584650836 0xeb43398fcc8067 0x1e84095834f069a 0x22e4ca896f049a) (w 0x6f204dc5530029 0x88466c40a7809e 0x20f2069c63314e2 0xedc47d40d98802)))))))) (q (q (q (q (q (q (q (w 0x1db43978bd281cb 0xba413b41339d0a 0x66e20f83648307 0x11442e5822715f9) (w 0x7a61e4871e8377 0x6f2116c03b1759 0xa7c0e941bd9aa2 0x91414b42678a36)) (q (w 0x22d41e9831f069e 0xc84125846e84e7 0x11ba142c9c51386 0x74c0bf818120ca) (w 0x42dc4d1434d839e 0x29aa1a9c63f0c1e 0x140c3484379835e 0x42c23743899272))) (q (q (w 0x9d6027808504ea 0x2741dbc07d1a45 0x2c7442d846f0616 0x290c76643bf83b2) (w 0xea21e4c8930822 0xe561ca87f1048a 0x2ba1d4c43f1999 0xb444c843d380aa)) (q (w 0x290c3e28a6d0b2e 0xf964758a7285a3 0x10262c6892b1c71 0xb3a208c1fd1435) (w 0x2ddc30e87e706be 0xad4204892b096a 0xb3e2c684e30a3e 0x2ddc27d8ddf0135)))) (q (q (q (w 0x28242c380148137 0x118e5c98c6a86bf 0x88404e830b0579 0x18d411085da8913) (w 0x13c042846e8443 0x125610e896a8923 0x9da24bc2230669 0x426a24ec24b00fa)) (q (w 0x56c5c244a98dd6 0xe8c24a415b8496 0x12be1c48924892b 0x7e2262cad30101) (w 0x7e62d083db02b2 0x117a262c0090989 0xa7416544d5a1a2 0x13a60d782768597))) (q (q (w 0xcec4708c210951 0x338424084728953 0xecc366863d0cc2 0x13ae2b883ad075e) (w 0x816102859b0029 0xcda283c29b11a5 0x8bc5dd450b8cea 0xc241818b8a8a23)) (q (w 0x144e1e781db07f6 0x9da06cc0d910a1 0xf5419f830b045e 0x2bc22a1c009075a) (w 0x18d424443d987b2 0x2acc1228a628913 0x22d446581530692 0x279a1a4c319092a))))) (q (q (q (q (w 0x41f400a44958d02 0x243688a4311b2 0x144a2a6c3990a97 0x8bc0c14513872e) (w 0xaf424384da8307 0x37604e80dd0962 0x2f3433042bd8616 0x154e3298ef4890f)) (q (w 0x93c03e81571971 0x1064546455b8872 0x193c18885828ac7 0xc141734311894e) (w 0x194c12483dd0172 0x1cec601896485cf 0x8e611c87ae8adf 0x161e4528f771c85))) (q (q (w 0x18ac31a8a610cc1 0x2e042f7458d8d02 0xd4416f825a8b2f 0x96a02fc05f0d9a) (w 0x18cc723425b85ba 0x3aec46c83c885bb 0xcda16fc6b111f2 0xd6a090c12117ae)) (q (w 0x288460a435b8742 0x1b3c24a43a186d6 0x1b14337835a8793 0x42f402b825a892b) (w 0x96e0a281d31ef6 0x86a162c60d0589 0x1a8c1514007800e 0x19ec2908a01023e)))) (q (q (q (w 0x25b4154421b8dba 0xd94500848b002a 0x4a40af84e30cf6 0x592094c21b0a42) (w 0xa4a10dcd2d0a0e 0x138c808839307be 0x26aa151c56b0d02 0x18f433084811aae)) (q (w 0x14ac267861111c2 0xf541d18ad08917 0x1f243f2848b0d9a 0x1fbc3fa853d0ae2) (w 0x23a46d38a8304e2 0x140c35888e70402 0x141e33d86810012 0xe1c4f885e51889))) (q (q (w 0x28433089c9033e 0xdac17786af0c56 0x13ac14881b307d2 0x9c432d853d0a56) (w 0x1d743b986810d1e 0x1fdc4e58a8f0ff2 0x133c33f87f50fca 0x2dc1518f728143)) (q (w 0x28442443878416 0x1c9c60186c289d7 0x1b3431e8ce10e76 0x166e1d683af0766) (w 0x1bac1778b8f0e7d 0x308414883e90366 0x16e4034806f0b36 0x1a0427184cf0142)))))) (q (q (q (q (q (w 0x1f943fc875d0ee6 0x522cdc67f0fea 0x2dc6e1848d0cae 0x82c09283a5086a) (w 0x16962b586810012 0x10842238a9d1999 0x23842cd84ea888f 0x2e0c36e85070cf6)) (q (w 0x4a433f87f50fca 0x219a2d5c5a10c22 0x18f42d28ce10ade 0xeb41d783b30d9a) (w 0x16be2d089350d02 0x1bec1c3c38710cd 0x30841f486eb05de 0x1a403788270b5e))) (q (q (w 0x2427185b900ea 0x1fe438a875d0ee6 0x168449a87f50fca 0x219c19e89648b5f) (w 0x18f42d28a190bda 0x1a041d683b30d9a 0xe1a2d2c5a1126a 0xd0417781310fb2)) (q (w 0x209c2d28c2107d2 0x242d784d3088e 0x16843f787c90e2a 0x1fe43b9875d126a) (w 0x24cc42383878cfe 0x184409488e10b56 0x111e36e85070cf6 0x27943a58c790601)))) (q (q (q (w 0x308453182990a32 0x1b341d683dd07aa 0x15c42dc80750916 0x140c35882711512) (w 0x1a04470800909c6 0x23f436e85070cf6 0x1d7447c84cf11f6 0x272c3f787c90ff2)) (q (w 0x19fc3fa87e50fee 0x18440948447107e 0x238433d80a08603 0x19fc3fa87e51706) (w 0x4a441e88490c22 0x1f4041846e8143 0x4a405087788107 0x105469289aa8143))) (q (q (w 0x152442e867b166a 0x1ac428388f1112e 0x272c54788e10a06 0x1fd43f28b830fee) (w 0x9c4541852b0a7a 0x82223c6110cfe 0x3cf44d5877b084a 0x18f43308ce10902)) (q (w 0x14ac35883ad0d96 0x11542a7448b8ae2 0x1cec37d858306e2 0x1bac17787ab0f6a) (w 0xa441f481b30a32 0x9c429586b11842 0x1d743b9806f00d2 0x1a620d9c67f0ff2))))) (q (q (q (q (w 0x19ec2cd81b30916 0x9c42b885b9088e 0x138c2818a83099e 0x1fdc547830111c2) (w 0x19fc3fa87e51706 0x2422050c0a10c22 0x24cc470867b070e 0x1844094884711ce)) (q (w 0x87415e40a18142 0x241ee83d51546 0x14f41cd83468253 0x241388a890ae2) (w 0x1fdc4e588f90602 0x28630880a10cfe 0x67c0a98cff13e1 0x80427181910246))) (q (q (w 0xd22091c5030676 0x28436e80090cf6 0xeda050c0a103f2 0xdc00a846f013e) (w 0x2c3402d851c8367 0xc060ec81b2857b 0x21421a4c15108dd 0x12d45b9867d1326)) (q (w 0x147c2718409056a 0x54c18c849686e3 0x2dcc1b882a8870f 0x147c20482b5096a) (w 0x345a1b8c4e30142 0x2452144098da2 0x2c3402a84e8888f 0x144274448b887e)))) (q (q (q (w 0x125e245851d057a 0xdc433d86790659 0x1b4c16743718d62 0x2acc0f442cf8012) (w 0x11ba0f4c319072a 0x2ddc5a08151083e 0x147c49582b50cf6 0x2427180a11352)) (q (w 0x141e52c846e8143 0x160e14f8967087d 0x1b322cdc22706d1 0x2e412e45a58d2e) (w 0x79424b8b2b09d2 0x26ac4178499061e 0x14ac2a3806300ea 0x19fc138865b0b72))) (q (q (w 0x24ec4a68871099e 0x184427186b10a06 0x23842a682cf06e2 0x24050867b0a26) (w 0x2ddc64e8ab684bb 0x9721b8c0090842 0x240f4425d8cf2 0x286050867b04ba)) (q (w 0xfc46f08a6d0075 0x14e20f4c4e30a42 0x289412ec0150c66 0x1a045368d9301e2) (w 0x1b441f240f18b96 0x14841f843e58012 0x10e4190846e87e3 0x9340a9851d06a2))))))) (q (q (q (q (q (q (w 0x19841778310892f 0x2a2413884cf0cd2 0x3bc10e82968623 0x62600481130312) (w 0x624274c1bb08dd 0x138c2388df314c6 0x626004867b0142 0x54420a8b7908dd)) (q (w 0xdc44d5851d10da 0xc4429e852b0902 0x1ac42818a8904e2 0x272c547867b0bc6) (w 0x2e0c2718df30fee 0x28433f87f50fca 0xdc63f689648623 0xd1c47083111211))) (q (q (w 0x10e42d641898312 0x8741998449049e 0xe5c09285591696 0xc4600484e313fa) (w 0x87408b86510b49 0x27f41cb81250622 0x26aa10ec67b0142 0x151c5478c8b1572)) (q (w 0x196c3fb852b0a7a 0x21c442a867f04e2 0x23843588503129a 0xf9433d8679099e) (w 0x138c0508df3043a 0x2840c483e51212 0x11bc09383868313 0x9340ad8bed170a)))) (q (q (q (w 0xad456f809a843b 0x24271851f1256 0xc461278ede8137 0x1a1c6c9831d08de) (w 0x172c3ac85dd1ee6 0x62430181bb035e 0x28433d821d0136 0x340c7409b89c6)) (q (w 0xa7c220843f03aa 0x6260e0893e8143 0x263c19a822318d5 0x7060ad831910aa) (w 0x2b1210ec4470811 0x138c41e8223899e 0x108420a8ab68667 0x2a3c30b851506ca))) (q (q (w 0xd1e04d90ff0fee 0xd1c19984eb1f25 0x238433d86b102f2 0x1fd43f286171706) (w 0x88a199c09b21fe 0xd1e87f861709c6 0x319a199c3330136 0x133c17d89e506d6)) (q (w 0x5e434081e91f26 0x272c30b867b0d62 0x43fc3fa87e50fee 0x138c19982230136) (w 0x7a604d90ff0c2e 0x319c4e587e51e19 0x133c17d87f70fea 0x3e4c3408333a1fe))))) (q (q (q (q (w 0x5e630b86b102f2 0x138c0bc822321fd 0x7a404d86170a6e 0xd1c19641798cf6) (w 0x19ec0bc809b0d62 0x62480d41798cf2 0x2d1c532823510ce 0x242c49a88f905f6)) (q (w 0x1fe439a87150ee6 0x7a642388e71b4e 0x7a41f083e505bd 0x19ec04d86171326) (w 0x7a60bc890902f2 0x940708abb0275 0xbec8778169168e 0xcec4858ea311f2))) (q (q (w 0x19fc3fc87350e2a 0x211c4848079058a 0x26c33d81e90a6e 0xaa20bcc1790a06) (w 0x27cc5a0841505c6 0x24ac04d867b16ee 0xad4210851f09c6 0x23a04dc00902f2)) (q (w 0x474237408f8012 0x7a67b98c8a82f3 0x47c6ef422381ee 0x23fa154c4e30a42) (w 0xd5415082c714b6 0x2d1c57a83e9004a 0x43bc30b82fb182a 0x26e2d0809a804b)))) (q (q (q (w 0xa863108e2d0401 0xf4215ac4cf0a61 0x352162c64705da 0x38bc83380d58af6) (w 0x2741ea834c858f 0x165a16fc009012e 0x1d5414d432d99c2 0xb04555429b8ee6)) (q (w 0x193435d89d7101e 0x126a160c3b50af6 0x20221a3c7c70fa2 0x16845378ea701a6) (w 0x242e587590d02 0xa5c345801486cb 0x1d6411090a101a6 0x521c3c0090b96))) (q (q (w 0x1b6c3ce8759030e 0x88484680d3052e 0x2a1a069c0090b96 0xb043d885b11e62) (w 0x67c2a7857b0986 0x13446684187876a 0x1eea160c82d1daa 0x130c2bd85b10f2a)) (q (w 0x20b4174830087cb 0x7a2180c4ed1502 0x3418083ad0346 0x317c66683a9053e) (w 0x168405b8015090a 0x3624c89430c82 0x11c400a8633129d 0xf8400685a1016e)))))) (q (q (q (q (q (w 0x2424c86810b4e 0x180c1b28206801b 0x1a3c29e819f001a 0x3648c89490322) (w 0x68e2e5875901e1 0x4014112430188a2 0x2dc00a82a3105a 0x243ce8e07109e)) (q (w 0x180c0d18206844b 0x1e74271833b044a 0x69c3b18ccc8347 0x27c409184211916) (w 0x48e00484550a7a 0x1fa41f3858d12b9 0x48c3c88a8f0ee6 0x1e7434089190d1e))) (q (q (w 0x121a112c00908ea 0x89454783ad0fd2 0x1a0448c868f0246 0x23bc23a879d0902) (w 0x11d423e84810346 0x48e4ab84cf001a 0x48c3018387040d 0x11f424081a311de)) (q (w 0x255c29e800d08ea 0xedc50a8542801b 0xea48128aa100fa 0xdc00a8c5f013e) (w 0x23bc2d082a303b2 0x2caa01bc0090d02 0x6ac18280b500fa 0x7a4357894f0222)))) (q (q (q (w 0x169c1f084610c66 0x5205ac0090d02 0xb0405a879d0546 0x2d60048e07109e) (w 0xb9c6f9811117f9 0x48e00484e30b42 0xc84300850f10fd 0x54c36083510ce6)) (q (w 0x255a0d1c24d092e 0x1d6412e40b5816a 0x2d430182070b96 0x255c00685290a56) (w 0x1dcc762400d8a7a 0x153c1a38783016b 0x29444f841ab833e 0x198441b87e30842))) (q (q (w 0x6ac23a84811886 0x250c20b863f11de 0x138c48c89490322 0x6ec62f41ab899e) (w 0x29bc00a84330a3a 0x1a3c0c384751886 0x138c48c89490322 0x9f441b4187801a)) (q (w 0x15ec2ad82c0844b 0x11d4242819f08de 0x25240c8868f0a7a 0x976703884f1232) (w 0x2c7412e8c430449 0x6ac0c388ef14de 0x381c42784e30d1e 0x156c0884187801a))))) (q (q (q (q (w 0x1e0454684151916 0x250c3b98a511d8a 0xb044db87c70f7e 0x61c22e85750b62) (w 0x252429e8503099e 0x360068e07109e 0x7a40c2850f1449 0x10e4088846f09f6)) (q (w 0x34c12485fd0866 0x180c10381bb0b96 0xf8429e84e3001a 0xebc10d400d8b4e) (w 0x10c40a4877081a7 0x61e20d8c42830b 0xf9a0d5cdd91ee5 0x1d7438a875501a6))) (q (q (w 0x34143e3806f0ee6 0x34e08083770b62 0x3a7c04182270305 0x4ac0a88c5f15d6) (w 0xcaa0c1c10106ee 0xa6c00d83e707ea 0x5ec3c887730eaa 0x7a420a8a25156e)) (q (w 0x60c1d483271916 0x26ac25084a70932 0x24644a4894301a6 0xddc080902f105a) (w 0x312c43784cf0b42 0x23bc27189570a06 0x255c2d083010a42 0x33dc06b401b89c6)))) (q (q (q (w 0x1435784650576 0x2dfc18280a10106 0x196414483c10752 0x12d41ed8159053e) (w 0x68a050c681160e 0x20dc1ed80a10376 0x20b42d0839b0036 0x140c6258101205e)) (q (w 0x21bc1bb85a707c2 0x6e004895709c6 0xec0a085c30355 0x26ea050c4e309f2) (w 0xec27d80a1175a 0x6e27189570036 0x24fc37e80e31e09 0x1c7414d8ec502ca))) (q (q (w 0x1a403787730e2a 0x40bc2d88d050f8e 0x28626783770202 0x1db42108a510041) (w 0x33bc4d088370ebe 0x133c47780a10ae2 0x140c6258101030a 0x138c1bb89191292)) (q (w 0x14dc10188ee81a7 0x233c4a1818706ee 0x60e271810d08de 0x6142b88cc911dd) (w 0xddc48c89490142 0x3dc0c1884f0143 0x34c01d84fb09f2 0x6e271886f0036))))))))) (q (q (q (q (q (q (q (q (w 0x16843ac872b01e1 0x34e00485cb09c6 0x317c7c7824d15e5 0x255c36d818511de) (w 0x6ec2e5822101a6 0x140c6258101040e 0x24644a485a707c2 0x24301886f06ee)) (q (w 0x434467846e81a7 0x16844ab40f189c6 0x213c5d68d1b0142 0x13ec07b820701e2) (w 0x138c00d80d30076 0x14f443785470a82 0x251a006c009001a 0x17cc218401b86ee))) (q (q (w 0x34e08c818c8143 0x176a006c00d1015 0x19c3e3418388a2 0x133c03c90eb0b62) (w 0x43aa0c3c61505f6 0xb040ec855101ee 0x310c673836b0c2a 0x14f4006857110de)) (q (w 0x3d9c14a87908347 0xbec2678c8b082a 0x37cc30a80790222 0x3429e89430346) (w 0x2ea20d1c86f09c6 0x3dc0338c8b0f22 0x61c2d482fb038e 0x3430780790a7a)))) (q (q (q (w 0xbec267887a80cf 0x19c0d141878c1e 0x4041bb840c80cf 0x1c22033c00d00ce) (w 0x3be43348e290c82 0x1dac3b78a170fca 0xddc17d84cf182a 0x381c43789190c1e)) (q (w 0x151c2a0894312aa 0xec43780f701e2 0x138c7038c4b031a 0x2554006853d0a06) (w 0x36033884f0cfa 0x120a033c5a108e1 0x16c41b587c10fca 0x133c30a85a719ce))) (q (q (w 0xe4c56882968347 0x2434084711542 0x86e1d384888357 0x20c237803901b9) (w 0x2ff40db83b702fe 0xc2c1d3828703b2 0x11ba01cc009013a 0x138c7928b2d137a)) (q (w 0x6de00689390a3e 0x54e792815306f9 0x1f2c1da87692135 0x6dc4a1815311de) (w 0x23c22c89570f06 0x24e40c889490d1e 0x13ea047c80b001a 0x18fc00d41b7845a))))) (q (q (q (q (w 0x206c73a88ef1286 0x24e4047886f0d52 0x24e428f880b001a 0x6dc4d4401b801a) (w 0x6c4ab84e30a3e 0x23c00689390a7a 0x16142c5832e8037 0x23bc1018942836f)) (q (w 0x138c1e18537119e 0x21bc0db852306ee 0x3449c801b011e 0x9540a0408f9016) (w 0x148c04789571352 0x14f400689390036 0x6e1828f88801b 0x23e31f83ad0599))) (q (q (w 0x11ba0dbc63f0391 0x2c940f481c987be 0x1e343e38f568407 0x15ec3888715033e) (w 0x1e4875816b0aea 0x1a3c48c89490c2a 0x2c2c10142258322 0x322c0d381db14de)) (q (w 0x138c29e822501ee 0x24e40068901073e 0x1e3456a4203909e 0x33bc38888370ebe) (w 0x133c875816b0ae2 0x24644a480790c2a 0x33b4363422589c6 0x1e48758ca50e9e)))) (q (q (q (w 0x40411242278202 0x158a112c84f10de 0x1d7c3ba82370f1a 0x33bc1098bb50e22) (w 0x89c0b5875b0af6 0x1854267814921d6 0x40448c894900f2 0x21bc2a3822511de)) (q (w 0x213c49c85030406 0xf7c672819e8407 0x25242b885750af6 0x250a112c4e31232) (w 0x34144db8ed50ab6 0x44340d94227899e 0xc3c041822d933e 0x2453781db0436))) (q (q (w 0x322c5928df28437 0x341416080f7040e 0x133c271853d044a 0x141c0ab821b1daa) (w 0x14f40ed8a6f1616 0x24041cf81910d1e 0x8b210dc939001a 0x29bc18780830072)) (q (w 0x240ed839f1616 0x11bc49b8c8a844b 0xa420c422d8222 0xcfc120834084bb) (w 0x3ac4394863f0d66 0x3ac2120c57b19da 0x9062bd82410c8e 0x1e5c1dd864500d5)))))) (q (q (q (q (q (w 0x1c540b28c03055a 0x2fe43e3806f00ea 0x133c12085b11a0a 0xcac12e844c8483) (w 0xafc3888e3f0f1a 0xc8c28c829702d6 0x1d7c237842101be 0x33b46778df30a3a)) (q (w 0x2408084e30ae2 0x2e4191829684fb 0x156c8868b2b08de 0x18c76a81e5061e) (w 0x8844cf827d1a0a 0x81c0dd85cb18be 0x20343a982410c06 0x24040a4875b0fd2))) (q (q (w 0x40434789191292 0x9060048939099e 0x91414b8be915a1 0x30941a7866f063e) (w 0x9f600483c702b2 0x151c13e824111dd 0x24e410d886f0a82 0x80c29e800d1202)) (q (w 0x27041684203909e 0x2404101821b92ae 0x202c004868f001a 0x138c6f984e88407) (w 0x11bc7208ccc8483 0xf3c37081db18be 0x100447742898b42 0x162c1d8429582c6)))) (q (q (q (w 0x1e3413442a38b0a 0xab638882698e62 0xb0648082951015 0x80e10182cd801a) (w 0x63401d80a7110d 0x57c28184e31896 0x80c00689010a7a 0x255c0478582814f)) (q (w 0x7841b08b2519b6 0x23bc10389431872 0x140c0af8c4b037a 0x434078846f0836) (w 0x312c0c6803b09f2 0x57c29e850309c6 0x255400689010406 0x5046ec400d814e))) (q (q (w 0x21bc27180d28077 0x140c49c800d0a92 0xb34101815f0a7a 0x1c5476a85f4801b) (w 0x79441688150f8e 0x23e427886f001a 0x443414b80b91655 0x884237899f0646)) (q (w 0xc3c22885cb0376 0x4ac2ad80a78012 0x5ac0b2882d00c6 0x2a243e38715100e) (w 0x21bc0478101001a 0x23e4058939109e 0x1c54444880700d5 0x1fa440687cf18f2))))) (q (q (q (q (w 0x2a240a48d590f8e 0x3431f84cf01a7 0x86c08089191292 0x1a3c4a183e1040e) (w 0x9f447740f18012 0x24e4427886f01e2 0x34a047c80b011e 0x34e26781010c7e)) (q (w 0x34a078c59d0439 0x3c44ab89191292 0x81c4a183e1001a 0x266414f81d481a7) (w 0xf1c612859f0a3a 0x29b406988ef02b2 0x213c43784e30aae 0x2742069c08f1272))) (q (q (w 0x3426780ed0256 0x29b421984e30202 0x213c437893901a6 0x2ad2047c80b011e) (w 0x20b476a881518ca 0x2c2c1168157044a 0x3410381db099e 0x34e49c856b073e)) (q (w 0x15c42cf8223044d 0x29bc585822d1be6 0x15ac271839f03b6 0x24e40698a9b12ae) (w 0x3c60a8851c81a7 0x202c42780d3011d 0x3b542688ad8811f 0x1c543ec40d3905a)))) (q (q (q (w 0xecc098812d0ee6 0x2a243be80ed0f8e 0x341bb8101099e 0x63642789191292) (w 0x1bc3758f3d2135 0xa6c0b586e9025a 0x1c543b984cf01da 0x12a2096ca890f8e)) (q (w 0x6f61da8e170262 0x113419e83750685 0x3b544e68dfb0e8e 0x1d743b984cf105a) (w 0x1efc52887c70e2a 0x4b407d81031512 0x7564a489191202 0x15ac5378123006d))) (q (q (w 0x15ac64e81d4806f 0x255c07b833b006e 0x1dcc3ae8103037a 0x24040968a890f8e) (w 0x344a489191272 0x213c0c6886f1016 0xde49c808f1202 0xb0c1ab80e3123d)) (q (w 0x6741f580ed02d6 0xddc08083e711ba 0xc141c98a0a81c7 0xe4061859f0366) (w 0x240ec856b14de 0x1b6c37580df1016 0x24644a486b11d8a 0x24e454487c70ee6))))))) (q (q (q (q (q (q (w 0x1b72061c00d1202 0x7e410283bf090a 0x241ed85a103b2 0x1bc06189570247) (w 0x3b40b5812b0086 0x1c74071886f01a6 0x1f1c3b987150eaa 0x24e448084cf1512)) (q (w 0x10e00689491232 0x3a2c58e84e9040d 0x10403481690096 0x48c6fd882c8083) (w 0x246428181590276 0x1bac762895711de 0x10c08180fb0082 0x1c74071886f11de))) (q (q (w 0x1f1c3b987150eaa 0x24e448084cf1512 0xdc00689491232 0x21ba01bc84f011e) (w 0x24e4427800d11c6 0x32a455a4041806e 0x185426780791532 0x24e4427800d0ad6)) (q (w 0x36020880b006e 0x267a01bc009052d 0x241c940418012 0x12e0048aa28087) (w 0x1fc2047c0091005 0x245f440c38012 0x38e0048a6281a7 0x11a207dc0090619)))) (q (q (q (w 0x245bb41038012 0x4b60048f8e8247 0x2e5a09dc0091715 0x245cd41598012) (w 0x676004905a831b 0x2ff20d9c00921d1 0x2487641bd8012 0x80e004886a83ab)) (q (w 0xf52102c0090789 0x24146421b8012 0x88e004894e843b 0x43a112c0091229) (w 0x24018410f8012 0x89e00484348063 0xfe2116c0090925 0x24225427d8012))) (q (q (w 0x7e004801e851b 0xd32147c009051d 0x2421e42978012 0xb0e00483f28537) (w 0xe52166c0090821 0x2413942d18012 0x3c945d6837c8013 0x9ce405800d13e6)) (q (w 0x27cc1518def0221 0x342b284e30a3e 0xf42006c80b04e6 0x185431f823714ce) (w 0x25e453683908223 0xb12139c4e31bb2 0x9da173c977219e 0x312c57c4301861e))))) (q (q (q (q (w 0x340a3850302be 0x312c2718a451886 0x202c281800d02be 0x5b40f5891a801b) (w 0x10c5f98036828f 0x87c06e416d8036 0x6c0b680430616 0x1f9422d401b812e)) (q (w 0x25e31e82688087 0x37640a8d590f82 0xbec30a84cf00ee 0x9a6444873e83d7) (w 0x299a186c88900d5 0x8ce18b82ed0466 0x5218bc6350435 0x52c6ec43278aba))) (q (q (w 0xddc21841038206 0xcbe05189428297 0x18fc3e48511148d 0x195414d433f884e) (w 0x9347ec85fb050e 0x250a143c5cb08a2 0x24b4022829520ee 0x40dc4f8429b801a)) (q (w 0x20221a1c48108f2 0x240203fc07f0066 0xa6e4ab89550536 0x252430f80b50fa1) (w 0x1d1414d800d125a 0x1144a18f430afe 0x255c006892d12aa 0x1b9a05ac9191292)))) (q (q (q (w 0x1f2454787df1ee2 0x2d42f384cb0f9e 0x250c10384270c7e 0x24b44ab8955008a) (w 0x15f47a140b5801a 0x25540228943016a 0x116006892d12ae 0x4d41dd82310689)) (q (w 0x97422940b585da 0x1f8c39a8a5104d6 0x112135c6670fd6 0xcc5bd40458cfa) (w 0x34197892c8537 0x34051892c85db 0x1c9474181648147 0x1e1c31e871512de))) (q (q (w 0x67c4f883430f22 0x373c544432f826a 0x15ac01c821b065e 0x2c3c2b9886f1daa) (w 0x243c50f84271242 0x252448c8527099e 0x250c21685a7008a 0x24b442788ef026a)) (q (w 0x28c0068955040e 0x172c0c140a38cfa 0x3b8c81482828307 0x335403785191ec2) (w 0x4044908547025e 0xd0a037c427099e 0x15dc583819f0c7a 0x16c2080c5710ae6)))))) (q (q (q (q (q (w 0x1bc080812fa052 0x178c10389491232 0x344968427099e 0x2952037c9550d02) (w 0x24640378a89009a 0x133c2f182070676 0x19f4006892d084e 0x11442780a305da)) (q (w 0x1343d98938809b 0xfaa022c80b008a 0xb0449c404d8dee 0x28e1eb8dae80df) (w 0x344968a3312ad 0x34c1ff4101899e 0x27fc0f083cf0606 0x67483042838da2))) (q (q (w 0x243c4a181b3187e 0x240408086d10c4a 0x406006892d12aa 0x93c01b832308dd) (w 0x172c2ff8adb0492 0x5ba0d9c4510376 0x6cc2ff8fe504de 0x6ce0f084510376)) (q (w 0x17fc086824f08dd 0x6ce0dd84510366 0x9be52084b720b1 0x372080c67d0201) (w 0x1854267807705fa 0x109c6fe88ee81bb 0x34496894304b6 0x4640b7425b808a)))) (q (q (q (w 0xa0e14189548583 0xffc201830301a5 0x72c29a853885db 0x1a84172865503a6) (w 0x74a069c5cb01a6 0xfec72f84bd0972 0x9bc0d982ed01a6 0x172c22882210082)) (q (w 0x16440b740d383c2 0x250a0d9c087042a 0xa0c4ab828b01a6 0x169c0958955125a) (w 0x5ba110c00d008a 0x884480426f8922 0x1ff2110c67d0202 0xc4c3bb862b2202))) (q (q (w 0x6401a841f0dbe 0x18cc31a80a8806b 0x12041ac847285cb 0x2e443fe82990f12) (w 0x370c440841512d2 0x20b403b803505ca 0x185409c81371232 0x5ec0dc822105ce)) (q (w 0x4040f08119036a 0x24041cf8045125a 0x5ee4aa800d0ad6 0x1b444508e790fa9) (w 0xc8e0c58f7285db 0x1d444ca87311771 0x84c082832b0e9a 0x15043cb80d100e2))))) (q (q (q (q (w 0x262a068c5790a8e 0x51a109c6450846 0xe7c08c817b1616 0x4040f089550256) (w 0x5ee29e80451202 0x15e430a821301a1 0x252448c817b10de 0x884006892d0202)) (q (w 0x5bc19e89d881a3 0xb419580f70d72 0x1cd43aa899517f2 0x34d43e387bb0eba) (w 0x25242bc82e701a2 0x4dc11086150256 0x34496810103c2 0x255a068c0451202))) (q (q (w 0x1140f080d105da 0x2554080812b1202 0x18d46058c2281a3 0xa2c4a181d5073a) (w 0x4ac006892d12ae 0xd2c4cc84ba82f7 0x15ac109c1e1078e 0x4ac0bd8c3f0aae)) (q (w 0x7542c34221808a 0x23bc11082630e86 0x4ac480895501a2 0x295a068c67d0202) (w 0xe12080c4270c1e 0x1bc43f283b90596 0x1eea0eac5090f4a 0x15042d88745094a)))) (q (q (q (w 0x133c2bc8e3f0a8e 0x45401a882c8443 0x220201ac53d1232 0xbf46e18445082a) (w 0x98e41682e500ee 0x11408c80350371 0xd629e80d106d6 0xb437580711771)) (q (w 0x1f945fc82cb0e7e 0x1f043ae8735132a 0x15e47a087c70f76 0x4dc1738615099e) (w 0xeec163402d8272 0xe0411085470a82 0x886267857906e6 0x4645858fe504dd))) (q (q (w 0x21bc0f681bb008a 0x252448c853d0442 0x3441b58901008a 0x34496828b1286) (w 0xf8c49641ed92ae 0x4ac069426f801a 0xa2c4a187bb04de 0x3d0402285a71202)) (q (w 0x34496895703da 0xa1c4a140d39016 0x23bc49689570516 0x34e006890101a6) (w 0x1854267857903a9 0x24644a4822105ce 0x3449680d101a6 0x96430041d592ae)))))))) (q (q (q (q (q (w 0x172c131904f06aa 0x22402a805305fa 0x51c0b78035105a 0x75409581370272) (w 0x21bc08c8b0b0372 0x252448c853d0442 0x7842bc80d106d6 0xb9c30a80451202)) (q (w 0x24b4145894301a6 0xd64aa8957001a 0xd47a0802d0de9 0x24b406889491232) (w 0x19f40698957001a 0x14f40bd8bf0805b 0x255c01688ef1202 0xd6006892d12aa))) (q (q (w 0x5ec61f85570425 0xe140c887a10256 0x1f9468782c50596 0x3d043dd87c1132a) (w 0x1144a48955006a 0x133c2bc80d11202 0x3449680d30c2a 0xd601688ef12ae)) (q (w 0xd434786d716dd 0x3441b58901008a 0xb601688ef0b4e 0x4114176812b04b5) (w 0x1140f083cf1fce 0x310483e80450506 0x3441b586b11382 0x19f4016890112aa)))) (q (q (q (w 0x42408a8404805b 0x14e4e7814a806b 0x12b465c810908dd 0x92406d8b2b0956) (w 0x77c043801b060a 0x1be200dc1bd0172 0x27743398ed70ba2 0x139c0bf80f509fe)) (q (w 0x18545ac81470c7a 0x6f405c801b05f6 0x14c437856b0232 0x40ec4a1812b105a) (w 0x11414584cf110a 0x25544ab83b50af2 0xf8436d800d125a 0x6e33e85a7005a))) (q (q (w 0x16c43dd8ce70115 0x14e267857906ee 0x3dfc04381450581 0x22c3dd8a9f105a) (w 0x24b414589430af2 0x15ac0d1408b90de 0x255449689570af2 0x14c437808b0cfa)) (q (w 0xb4022828b1286 0x24b400d88ef12ae 0x4340bc401b801a 0x1dc268810080a7) (w 0x34619184fe8117 0x1992069c56b0379 0x3e9422885cb146e 0x1f5c12e86e71286))))) (q (q (q (q (w 0x83c771873d0ebe 0x1f944e5832b2066 0x1dc44b98a1714a2 0x1da43b5876d0ede) (w 0x252448c82ff07d6 0x23bc1bb801b0d62 0x24b42bb8573005a 0x1b9207ac4d1001a)) (q (w 0x64c77180cf00ca 0x1c044e588152066 0x3f4082876f0ee2 0x246417f80f507d6) (w 0xddc006892d1292 0x86a032c4d1005a 0x2cc10a81d30616 0x6ec4a140cf83be))) (q (q (w 0x3f60ef902481eb 0x12c401f841d09b5 0xc2c2358099043e 0x26410d80fc8133) (w 0x21c0ef80f50bc6 0x2c06780530d02 0x6442b88065105a 0x11401685a70036)) (q (w 0x73c61f80d08133 0x34627381df04da 0x1054082904b0899 0x14f477184ff0dca) (w 0x29444e585b32066 0x1dac3b68771142e 0x378c1f381390a0a 0x37c27380d1075a)))) (q (q (w 0x33c02980991236 0x6c4a48919099e 0x15c41bb81910b4e 0x19441680450016) (w 0x34496802d11de 0x15040d040539016 0x1c84195821702fa 0x1bac39d8105060e)) (q (w 0x1c5c1d983af05ee 0xf9c1f58f1b0852 0x1d5438e896f00e6 0x1f1c3de87bb0ee6) (w 0x14c1bb84cf0b62 0xb447789491232 0x29c00d125a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,106114818875444),(1,19949194611137382822494212),(3,262462935697606835859867607044),(4,1148518521837371432),(5,9334741635062880469057),(6,14429388853),(7,631419243840446822990715346996),(8,14161658060),(9,77077212075463598836686900),(10,14631420108),(11,81922609283100),(13,139646030585909),(14,1012734087889932557149410598930),(15,9445881522746383851692),(16,12102523335812707876934),(17,396184943713932991429320646705),(18,435610613549079300400271903877674871963654),(21,515044718053547161499015979150),(22,65977207750709),(23,12953264180),(24,15100780697),(25,123709622427768),(26,4503239683058869529566108301009016),(27,12483674284),(28,76472823222857353493880872),(29,65289927305011402011345016),(30,16979533911),(32,12953575596),(33,15681209806065596964881),(34,10201530421),(35,1144040763551580254),(37,103915527053364),(38,3984965138267337359408),(39,84121834545192),(41,6715155328115432292381),(44,257522660963008507887502041096),(47,42374213537564627163338301114913308713),(51,9408879932265526198447),(53,61146719133637255188899671666298519568),(54,1261030437598470149),(55,65977140641845),(57,14906410421716555104311),(61,10201571352),(62,79723788034088),(63,1013429777020338296),(64,103366374359080),(65,80274080735272),(66,84121834528808),(67,84122371432488),(68,648593671881523241),(69,3800466180030907883537),(70,83572548509737),(71,8006774240481167679622),(72,855784546460819496),(73,15089999660526313381934),(74,8681133780854952417782217212092445),(75,8620596078158514229693842016509960),(77,17114521721),(80,572008834085126199),(81,8301967178909223223446),(83,42041521157971882190731322363783200808),(85,138548733771828),(86,515044717463179285298995593348),(87,8560081975006121230376),(90,4685864838129531559961),(91,17114554525),(94,68009715093587312283549831),(96,51682885181447),(97,106115557081140),(99,435582533303392589543607963695422059651101),(101,38386973832963681350393873),(105,1139506373773656209),(106,572010484359356478),(108,8301904111468586385432),(110,8523413628902086877201),(113,139100905914420),(114,1013428126544085056),(115,9371635106162500165684),(116,122060220710935),(117,15503646772),(118,3579082725447514112020),(119,103365100068916),(120,999917328870719635),(121,116010960257179),(125,106115355779217),(128,31133418946813199999377416),(129,65289927305011402011459716),(131,77078245444445487419154622),(132,999920074092650643),(133,90170222338100),(135,8154397735417671721012),(136,38387195238923064110817288),(137,10000425012),(139,138001326964788),(141,1044926384022028328),(143,10268876852),(144,66497856856305024539598900),(145,109411407282228),(146,10537312308),(147,10000310324),(148,5172569103800887360316699251736616),(150,12819292332),(151,463924094242054224),(153,309516444290947973990217654289),(157,1148513574035103796),(158,3800276999706077503508),(159,9298122889581065871412),(160,968358042658701432),(161,122609976574048),(163,47455983799182067995123832),(164,8701468188776658283868981884559380),(166,968374535467466804),(167,1139508573870653492),(169,139103322169527),(172,783716505653289012),(173,968374534258720808),(177,139103321989175),(182,5131875529460212516910000501751848),(185,9371486481879386538046),(187,9372085527150213128245),(193,129757875568680),(194,21103644608683843855147266000799604756),(195,4685936918816467984425),(196,8215069172474769598030258324578310),(198,76472675441738631404036244),(203,123709756219444),(204,43525757193117189097881625),(205,118207768731700),(206,140204712665279),(207,307041169708493860410606764060),(209,76472675198503015410049065),(210,1441221704109449264),(211,120960708673669),(212,14093884497644615368751),(213,42374274387269923508515481147107680406),(214,77077544405123039915147454),(215,11073388584),(217,4543695554474591486690329239683112),(219,4685959440663499636798),(221,15503237160),(223,8302007728900404772999),(224,9298127387683134537768),(225,1139534415145738326),(227,3800466164084902141972),(228,8191322758109539221636),(244,990911779219030164),(245,69823804447965897308839953),(248,21103948867122305497852509274935459865),(249,1042376948950021300462459101209),(251,117658012532788),(252,140754602877111),(253,2398346971950914674710),(256,7181353014),(257,8117540285413791416372),(258,106115691372596),(259,1884265),(260,1153045214363582624),(261,1139528916379344948),(262,123709487816756),(268,1315079681179164676),(269,17114325164),(270,12819341489),(271,95118829854760),(273,1139548160517324957),(274,8117540254073347932212),(275,77077138351537698848776244),(276,11611185204),(277,11074052148),(278,869295344537747508),(281,3837386682076825460744),(284,10921017483819036778503),(286,56628540022791),(287,10920940888539705581585),(288,1040453574142869544),(289,2576165633193382391273614012031001),(290,100617059360808),(291,96218475716648),(292,127005338427432),(293,100616522227752),(294,127005875298344),(295,127004801294376),(297,1044959368162885684),(298,120960775823493),(299,8052413747579061154962553893527577),(303,140202162569366),(304,1382790498151249048521751127997607798269591556),(306,51512270585850958307763853447292944406),(307,69521425955105634350530710),(308,1000371008844328908163721314348),(309,802218394754248917523376709640),(312,8120967262),(313,139102718189718),(314,1049422835011190824),(315,792724804889280552),(316,1044931881714614312),(317,15638249513),(318,7674764375102713897012),(319,1013430327178821792),(320,1044931881580167208),(322,1148518520360828968),(324,9408807857625165234296),(325,69825901371479),(326,106115154231348),(327,732915817147882304060835307528),(328,544992733879058492),(329,990895282651799686),(330,139103321989240),(331,67102393526067036201074820),(333,123708816654456),(335,15436669071),(336,1720444883825246273),(337,123710025203927),(339,126034501461787381667758092),(340,118211258556468),(342,5699946427908623709624526084317192),(344,1139528363938881564),(345,68312426258419626032734356),(346,111225861345971598904533033),(347,1657393387718156329),(349,130302598029444),(350,69521425950599287017889927),(353,968380035038740532),(356,128462463042712374295846959),(358,9445881507352281227316),(359,9408875429215654649908),(360,869298644212678696),(361,1139528365683712054),(362,140202699579596),(363,77380587521266242058461329),(365,25233924199),(366,1148557008301686989),(367,77077212075463599038013581),(368,562985691509088278),(369,544974042382540825),(370,1139541007517458564),(373,1950128466028929083),(376,1441187617906696221),(378,423386195674996755),(384,7121190900159715803176),(385,106114751782952),(386,97318524297256),(388,106114751766568),(390,4259943249667182402068204795170458936535220240),(391,106114751537192),(392,8560329705974397984808),(393,9335115471768526487716),(394,15034097808),(395,140204713025727),(396,12282388532),(397,12550823988),(398,12013690932),(402,1134975282261442614),(403,123709890969806),(404,4685909895568966475801),(406,500916249372878663477133166220098841034798),(408,103366039732276),(409,76473782007654886102540329),(410,97867541938228),(411,846774597487591476),(412,103365100077108),(415,15237834833441866965079),(418,18740379562070184911118358),(420,118207634522244),(425,61147063979166056819113601275800158249),(429,801735851965055028),(430,4612122911576070422557),(431,9445881510652964077758),(432,118761685901447),(433,81373725884456),(435,124258908332187),(436,738676660283441285),(438,1153045214430617745),(440,53174799168548895386719700154031742982),(444,100615246479400),(449,1711436584051908637),(452,15033172055),(453,563003285842878534),(454,628940642424331258975598264367),(455,1067469123385524276),(459,106115556941876),(460,139101174472756),(464,851246857006358569),(465,139100905906228),(466,139100905775156),(468,8486502191234995634310),(478,6490633543660572011995914073202717),(484,1148557008301170740),(485,9445881510651890360486),(486,14362320982),(488,1657385142521823273),(489,70125040134514633423773736),(492,77380661434351021366632626),(495,999917328870793351),(498,69825901371471),(502,1657381843852976176),(503,1153060607929049209),(504,1040453574142926980),(507,468427693399597064),(510,38387859380282902230523945),(512,139103321989303),(515,572008833883758614),(517,12101528030948404568089),(518,292766963879583764),(519,436900845264011281),(521,436899197472710678),(532,1540282755446136839),(535,3837386685925652897799),(541,126458200178887),(552,15638257704),(555,1044959371517657128),(557,13578280981662708080657),(559,15053020595190753755202),(561,76170259559929931591811124),(563,572008834085142588),(566,8191322758105713942663),(567,9798992004),(568,9408879932265995960495),(569,4575283464424686731308),(573,2150098845719558013830939430526982),(581,8486430124842850615336),(583,108313439338637),(586,633902377916765206679555047476),(590,6752301054681798467624),(591,118761014403220),(593,1139528366354800704),(599,15034138720),(601,12101712696677484773401),(610,9445881522744772165672),(611,2150175606465101724096830399414301),(618,262470492037476332793661702193),(623,14942159953224739758086),(624,129757539770420),(631,4685765761687045349398),(635,54500498020120385993879010974596907074),(645,950362886475251764),(652,1787965337627672585),(663,1139534963693428788),(665,12102523335812036231172),(669,4611978774945101717526),(677,9408979014755863240892),(680,7564011834922329342097),(681,9408884439714182324359),(682,81922609283096),(684,14832746653),(694,1148557006959247517),(695,29233154995236543675256887625649121121766786252804),(704,17614218290707897049534109230584750124),(705,8486502186286723874976),(708,1441221704109449233),(717,707144865218076712),(732,933473892937211103989964414984),(745,120960373006388),(756,4464607518978239553577),(760,544992731194376212),(763,1967557155357204428403404875931654),(770,8560063959507563290756),(785,1013423726082072711),(788,1139532216121892960),(796,707147614802567220),(797,138554371571884),(804,1720444883556900943),(807,13503584176538181550126),(812,131407076245678),(814,968389374981496855),(827,1148542163887808564),(834,15101255830),(841,103364026220596),(845,1013430327178879111),(850,97867541930036),(853,436899744141484054),(855,9335115473969160388796),(868,986391683225854100),(881,252565762797351157964002607108),(883,1477237308465479748),(884,1261038133911388167),(885,1823994134176776196),(886,4464580493529835577361),(887,12101609091893540757529),(889,31435871731111196889497625),(893,122113314174702019078897693),(895,3318031),(896,3481873),(899,1585336894333083677),(900,37480722203628425615786028),(905,3514649),(906,3547417),(919,3449129),(920,3481897),(922,3547433),(923,123709890871416),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(930,14942340130748496445506),(931,175926223011857),(932,1697926885487018031),(942,3547447),(943,3252549),(946,153933305790469),(947,193520556818511),(953,3547457),(957,3318085),(958,436899745752399932),(959,8191223667918795579534),(966,3481929),(967,33249260505569135985737753),(969,1585335794821365789),(971,14610298737421724516418),(973,66498890018105930992320564),(974,1148540514956050552),(975,1144032512986611838),(976,227055460081686),(979,139103120875677),(988,4612172457769041264669),(996,3383655),(998,4685941425712683999273),(1002,9445881505701604622486),(1005,544983387358961689),(1010,3481969),(1017,571992890830938134),(1022,59378191638545),(1024,3416445),(1028,119860593524856),(1029,16912416821),(1035,824242854582845560),(1037,15101255863),(1041,210560637919254),(1056,548888),(1057,972895730300821651),(1062,990907379897016372),(1066,1134989028707237940),(1072,53171269989667405922270528087676854318),(1073,227057674805335),(1082,53332153065494),(1083,7969682573058819367045),(1084,16913375373),(1086,1010196854899879905402200621122),(1088,138003474841748),(1089,31433842382078812268707848),(1092,1720444884026351671),(1094,4685909891719199383577),(1096,14905446628856040898589),(1098,11990775497364351410180),(1099,193522435891277),(1100,9445746396616225054880),(1101,1396185707164606511),(1103,14906410433264178700348),(1104,140204712665261),(1108,10920936392636995239961),(1109,3579091732647842619414),(1112,113945944440100115360260144),(1117,68177841971287),(1122,544992185599582233),(1123,2398355975300804952081),(1124,1135033558257049705),(1125,140200551833772),(1127,8523368657784918974599),(1128,972861642084851764),(1131,77077323035185856701276317),(1132,1153061707776221399),(1136,1491011),(1142,33249260505569136455524390),(1146,104465886683271),(1158,1139537163924217958),(1159,463924094242054166),(1163,10920936398135492943908),(1165,80273342496888),(1183,122414069709916001290829830),(1184,869295345343234198),(1187,572017630178148407),(1189,1000345016090395721732169203716),(1198,76473782525577637195653173),(1202,435607954788752551008007783661828038639622),(1207,3383639),(1209,3383607),(1210,436875554885640197),(1213,1071984270166614182),(1214,1261055728110739476),(1215,210015244574782),(1216,544992732268142614),(1217,1697926885419786295),(1219,14161658053),(1222,138003475005588),(1226,3383679),(1229,1134995625105686592),(1230,495449289687285801),(1233,13577375654783446548521),(1234,1013430876531531828),(1235,88518739886144),(1236,140202833797270),(1240,1148557007965921332),(1243,572013784035213392),(1246,1040450275608510599),(1248,1157494381789249600),(1249,140200014823574),(1250,140200014921878),(1252,58492522448082075042694697135748079645),(1253,3514721),(1257,1153061709319864508),(1263,1029998151617980629241661956118),(1265,999917878961578119),(1268,1040449725517127830),(1271,1153060608666992819),(1273,139103322169492),(1274,1148555358832615535),(1276,12617670708),(1277,1013429776952729720),(1278,106113879220276),(1280,120960708714548),(1281,563003284097843229),(1287,1139529467074683028),(1289,3579091732649453535280),(1292,13208364209916567019527),(1298,9335052421375286984858),(1299,140204712927420),(1300,9445881507353825247385),(1301,572013781887467568),(1302,381133864561195213698560981336115002925074),(1304,193522435891229),(1306,1153060607324987597),(1308,118761685418117),(1310,120411020042388),(1311,257511175245285881634546302984),(1316,129757943185445),(1317,1441220604597764125),(1318,4685936913316963606553),(1320,3449161),(1321,2892105),(1322,3837359667078345834504),(1326,32039854985043497856811012),(1327,1135034664614461636),(1330,16979828788),(1333,100616321007668),(1334,16980353230),(1335,139102919516317),(1343,9445881521098660233415),(1345,8120967260),(1346,21104030004188964360348868416266231852),(1348,23623114844),(1350,812187197062890234389511913540),(1351,3514697),(1354,3578983638010448625672),(1355,4686035980413466624029),(1359,193520556818449),(1364,1148524020133707828),(1367,9408911457463387553982),(1370,3837359667078345818120),(1371,1477237858892300356),(1374,9408771827179080302737),(1375,972892981387534388),(1376,4058770142156972343376),(1377,3984965147614998298672),(1379,933471777132081951143509696537),(1381,138003206406292),(1384,1139548159443697837),(1387,436887649513578516),(1388,3579082725447514095624),(1389,1139538264241578148),(1391,8523409190731657134287),(1392,463918594066161684),(1393,1261038134985170951),(1394,140754468184116),(1395,123709756571796),(1398,2398355979149095649300),(1402,10921017453581997211673),(1403,118761349423125),(1406,127558516768901),(1408,124807187562548),(1409,2398346971949840908296),(1411,1148555359906676919),(1412,572014334193418278),(1413,990895282853224595),(1415,3837283093786361249800),(1416,28790497372),(1418,124805576818740),(1419,1139529467074682932),(1420,118208037281844),(1422,12282208403),(1423,1139516820878950452),(1424,140203706269883),(1426,14967038149),(1427,62870046267194771252543621),(1431,1139516820879081524),(1432,1441187618913329169),(1434,990910128676118580),(1435,77380587498732847335899188),(1437,1139542110049198132),(1439,68010194789996373361197108),(1442,216195324652494868),(1446,1139534415212519476),(1449,1148531716178313370),(1450,7674638264415596716168),(1451,210015244574814),(1453,4685968447862754230310),(1457,97867541979188),(1458,1013430327178879174),(1459,968374535333118072),(1469,123709555318932),(1470,100615582687284),(1473,202317321011297),(1475,67706967008232606685118516),(1476,1860056472005386327),(1480,1477237858892283912),(1481,11946467380),(1482,66527433597020),(1484,1139538264241578036),(1486,9408663720446252744756),(1487,4685936913316963360785),(1488,1044962122310688903),(1489,1927670940025290832),(1490,633902377916684141336506335284),(1495,137999716352052),(1497,116009483796532),(1506,1153061709319749822),(1511,1540300897656692758),(1512,999899734335553686),(1523,1139534415280095380),(1531,238057085739056),(1539,1720444883154198590),(1541,1139540462862303411),(1546,175926223011881),(1547,980554901272097694702830632989),(1552,1396149973036507155),(1556,3088681),(1557,88514981232656),(1563,1153061709319692481),(1567,139103053660280),(1568,9445881522746316783736),(1569,122609976574072),(1573,119305065381912),(1582,9445602263833278414911),(1583,118207634505848),(1587,66524816048169),(1600,168797668150216573936684183442075429158916),(1605,120960709066900),(1606,12101532530699875459097),(1617,257506036793989630105254789128),(1625,8191322758106854899847),(1626,1720444883154100286),(1635,1148548762098712766),(1639,10921224649951181832200),(1647,3837283092686849622024),(1648,1657385142991847469),(1651,436900845264011305),(1653,45944641940083268456448024),(1654,122408425186410819356295234),(1656,31433842382079911780335624),(1657,2109610787560103620623638798213128),(1659,123159329734855),(1660,1585335794821480477),(1663,999917328870326343),(1679,1153061709118554287),(1684,14905541226988472623148),(1696,1139534415279980692),(1697,1589831148849922128),(1699,7674566190327542120583),(1703,227056064118871),(1708,4058752123909836505136),(1721,118761685827734),(1728,1477237856945774609),(1729,227054990180374),(1732,846818997066093715233740349462),(1735,1148557008368713906),(1737,137454457340082),(1747,3080313),(1751,8301967182757513920662),(1753,1040455772629491847),(1756,8120721449),(1761,1139548160517439645),(1778,1441187619047546897),(1783,999917878962176135),(1785,1040453574143393927),(1789,153933305790481),(1791,14093884482798926438455),(1796,4848065414793214095374973951721618),(1804,13503584176538181550119),(1809,138554371571901),(1810,999919528296767623),(1812,13577299091389214629929),(1813,1914090322020401200),(1814,1720444884026400823),(1815,4685968444013859700798),(1842,2576128490155799620174094440783916),(1844,123707340300436),(1850,1040455223477985427),(1854,16040902799),(1858,1441220604597608465),(1861,468427693735067656),(1863,1612358492567167014),(1875,1148555359436914863),(1879,139103322169540),(1880,7464233776522854857858349510787138),(1898,79172890468361),(1900,8744747577974843482260),(1901,9445800424966601416864),(1914,1071984270166999175),(1925,37782953658532082238308398),(1928,89464975227449398050234376),(1930,9408979015306290380975),(1933,1540282755446136851),(1938,139103322169477),(1939,10920940892388331913241),(1950,14905446628856175190060),(1951,100616454529047),(1953,69825901346903),(1955,436899743067701256),(1956,4685936918814521786416),(1962,1013430876867526816),(1965,1720444884026400827),(1968,15089828501747556081668),(1971,12101532530699741241369),(1974,123710025072760),(1977,14631420101),(1981,77078245408419437031456921),(1992,77077138486657784109834360),(2002,906265805156997957200971833399),(2003,9298172442926566744188),(2026,589328980125787105439928926342),(2027,100615448461432),(2034,84122774044792),(2035,140202699489400),(2037,572014333119815688),(2042,138554371514557),(2053,13577299091387939422253),(2054,292768062317445137),(2056,140204511453359),(2057,170437120548886),(2059,154488296628246),(2063,1148541615004549240),(2066,77078245408419437501218966),(2067,170435509936150),(2069,1135007721545826428),(2071,292766962805800977),(2073,193520556679197),(2077,436900845264027665),(2078,1441221704109383721),(2082,9445881522747994783951),(2086,7674566190327676338225),(2096,1153061709319626942),(2110,1153061709319610556),(2135,227061969379350),(2136,10330568524684251570196),(2140,38386973832971925674164232),(2141,153933305774097),(2148,463918594066292761),(2150,77379554481075717401714808),(2165,436900843653111828),(2167,66523205148692),(2172,9408965504507206820030),(2175,25233924137),(2181,8191286718314249896081),(2183,139103389196452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2539748 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5c10889171f49 0xf44819873d0e12 0x25cc39787e51396 0x1dbc3b8835d009a) (w 0xbec30a87690eda 0x15dc1bb84cf182a 0x1ac44a489190ae6 0x3449688ef0036)) (q (w 0x14c673802d00a6 0x2c1a029c02d06ee 0xc8418f866f1c12 0x91412683db0696) (w 0xfa032c1451386 0x3f9c052811d083a 0x24042821f00ca 0x27d2004c145050a))) (q (q (w 0x1f944aa83d10d02 0x305417d876f06ba 0xddc0298009099e 0xfe01680450036) (w 0x2401f857119cd 0xddc00d804500a6 0x2c55e403f805a 0xbfc23a882d1012)) (q (w 0x246403983eb0e8a 0x250a029c1d71292 0x11f440486e7035a 0x272c2d9819f08ea) (w 0x24643b6877114a2 0x15c426785a71292 0x3f52032c5770ae6 0x140dd80c50cae)))) (q (q (q (w 0xb944048315031a 0x6e42b680351db2 0x194029836b12ba 0x15cc0eb85a707c2) (w 0x1e9c2b5868f0aee 0x1a04496802d0ae2 0x21bc00681190036 0x88a002c045007e)) (q (w 0x1410d83dd1db2 0x6c2b586810232 0x11401f886f03ae 0x5b2002c8ef1016) (w 0x2c01c811905be 0xd604381d70ad6 0x6e4375801905c9 0xdac1ba895d1e7a))) (q (q (w 0x2464416840f2076 0x3c6c01681d71292 0x1a042b5892d0852 0x21bc00681190036) (w 0x5b200cc045007e 0xd401c8fe7013e 0x15ac08c8019010e 0x23bc0eb801b0b4e)) (q (w 0x11401f886f005a 0x1eec4b7880b000a 0x2400284cf0b62 0x1ff2002c01b008a) (w 0x18ac4308ac308fa 0x2cc46f2895d0766 0xbec26789491232 0x15cc00d86810c2a))))) (q (q (q (q (w 0x21bc2b581a30aee 0x24b40168005007e 0x1cbc0214009801a 0x243b6876f14a2) (w 0x51a004c0050c2a 0x424004882d0016 0x4642b581a30ae2 0x23bc022803f10de)) (q (w 0x3dea004c02d000a 0x15c40eb81450356 0x68c340856b0b4e 0xf84022856b0012) (w 0x1401f886f0036 0x1bc002c80b005a 0x28d44fd84dc8013 0x202c2af85c91132))) (q (q (w 0x24e429281e30412 0x3ac200cc045000a 0x1304373866108fe 0x15fc3c387df0b82) (w 0x18fc43185710afa 0x5dc4a18047040e 0x6436c868f0abe 0x24b40f189190a4a)) (q (w 0x24e4022800d07c2 0x260048957000a 0x2400c86cf1015 0x162002c0051272) (w 0x18ea004c60f084e 0x3614085db0612 0x4ba00cd06114d9 0x554237401b899e)))) (q (q (q (w 0x132452a402d850a 0x54405340358a8a 0x37cc615881300c6 0x2c943768b910482) (w 0x11442e585dd082a 0x138c42f88690c22 0xcec47081488073 0x1633d8004807f)) (q (w 0x1ad2021c29d2015 0x16e2022c6450af6 0x9c2023ca9f0ae2 0x133c87f8617158e) (w 0x1662b88df280a7 0x76546801d0f09 0xc9a032c90d1289 0x2072037cf5504fe))) (q (q (w 0x147c36a840105ae 0x39d42c7824080e7 0x1cc20a8d80810b 0x58c47e40739d5e) (w 0x8044a8894d1c5a 0x70c47b40878c42 0x4ac2108d728133 0x3dc20a816705c6)) (q (w 0x1e428f89f31d5e 0x1bbc2108b64813f 0x6a2052c4c11f4e 0x14ca053c7ef132a) (w 0x26449740cf8856 0x58c20088f28133 0x3d644a853281a3 0x198433184c12099)))))) (q (q (q (q (q (w 0x3d60b080f481fb 0x2142082cdf308dd 0x11a06cc0d902c6 0x26c479404789a2) (w 0x147c042410991ca 0x256404d892e810b 0x241404d88f6821b 0x272c03a8046822b)) (q (w 0x26c49e40478fee 0x14640674075924a 0x1cfc39d877b0dd6 0xb6c3fb8a8f0c16) (w 0x24a404d8950819f 0x47616988f08233 0x1c1c67687670e89 0x6fc237412fa066))) (q (q (w 0x26604c8924826f 0x26404d80d11279 0x167c88540d1821a 0x51645d82008273) (w 0x3dcc0d38b250391 0x22ec494414b89c6 0x5b61828b5482c3 0x262043c0871269)) (q (w 0x34408a4177807a 0x21cc04d886481a3 0x5ee2a2887c82f3 0x5f66a0898717cd) (w 0x64636485510029 0x148408f83630205 0x40e002819b09c6 0x233c219884308dd)))) (q (q (q (w 0x68629e8b94833f 0x6a600286171402 0xff20d5c63f0bd1 0x239c49e89330c7e) (w 0x2d3401781a911f2 0x2804536819f0206 0x1484271819b0156 0x47c0a680050136)) (q (w 0x66c536803b000a 0x2ac29084e31402 0xe946e1403b800a 0xe941c7419f800a) (w 0x7da0d4c005033e 0x1401d80ab007a 0x1144124897a835b 0xed471789430c7a))) (q (q (w 0x6f626785790516 0xb642ed827504ed 0x2f1436686a11676 0xe8c0d7821b1fce) (w 0x6f44ab800501c6 0x26920dec00501c6 0x23bc0de89390abe 0xce458a8baf221e)) (q (w 0x6bc5358bb3066a 0xa3a0dec005023e 0x353c0b7872d00c6 0x183c5be881703be) (w 0x3ac4a1808b105a 0x284a045c0050af2 0x6f417d84cf01ce 0x39e00285790d62))))) (q (q (q (q (w 0x6e40058fe705bd 0x47c2b583a50aa2 0x131a005c00503be 0x134561837b06de) (w 0x74c2708fe4809b 0x38c10d80b9198e 0x68c2b886af0746 0x140ef802f0b4e)) (q (w 0xbc400389168387 0x1f1c3b9873507d2 0x18ac0e1853d0b66 0x20b4005886f009a) (w 0x1dc31e86410c86 0x8dc00488ed00e2 0x25240af8841084e 0x6f426782fb0c2a))) (q (q (w 0x39c4ab8b9d11de 0x42003c005023e 0xdc55786770ca2 0x1abc56886330436) (w 0x68c2b8847101c6 0x142e586810b4e 0x1f1c5fb8aae8017 0x29b42d98fe70ca2)) (q (w 0x250c005853d0ace 0x255c17d84cf000e 0x39c2d381bd005e 0x188a003c005125a) (w 0x263412a82250352 0x157c0be8d4117ce 0x47c00384af0a4a 0xec0d68901000a)))) (q (q (q (w 0x1e002802f0156 0xee1da897f03e1 0xbec01d81c111e1 0x9c43f788b1132a) (w 0x434308867f099e 0x1c428894d125e 0x2e243f7404d800a 0x3ac281806505b6)) (q (w 0x1c428888d023a 0x1c6002804d0a06 0xc644e28b932055 0x132055c11d000a) (w 0x39e0038851118a 0x2a0c2f8838f15ed 0x123429386111c46 0x172c228818308ae))) (q (q (w 0x169c0d780e700ca 0x214402681350a06 0x21443ed8005000e 0x2564055804d000e) (w 0x136026850300e2 0x226c1a08c211459 0x1dcc3ae8715034a 0xed433f82910ff2)) (q (w 0x21c4308832500e3 0x2144497810d041a 0x24ec003894d123a 0x2ba026c005009a) (w 0x94c055c24f1742 0x18ec71182af01de 0x11440c18457091a 0x6bc46280650b96))))))) (q (q (q (q (q (q (w 0x134281800710a2 0x184c4c040e7800a 0x2144026813501ce 0x92c79f40e7800e) (w 0x3dc42a83e70be2 0x1dcc040837906d6 0x3ac464867f0ff2 0x13428180e7023a)) (q (w 0x5f6002800710a2 0x109c0b4802701e9 0x1c5403c840b21de 0x19fc3fb8a8f0ff2) (w 0x3ac03288c902fa 0x13428180e7023a 0x1448e800710a2 0x40cc3a4832c809b))) (q (q (w 0x1fdc4e584cf0e0e 0x39e31f87f50fca 0x55c08788550d25 0x134c1338f55105e) (w 0xa6467080410982 0x3d6002858f0a3e 0x29c07a81890e7d 0x2224073893b1336)) (q (w 0x21442f1863f1432 0x21c4086894d123a 0x1f243fc87150c22 0x1fd43f287ef132a) (w 0x24bc0d789fd1b4e 0x14003804d1206 0x27e45d0846e81cf 0x115c2468e23001a)))) (q (q (q (w 0x172c22881830376 0x20207ac005035e 0x251407388f105a2 0x14026890301ea) (w 0x43e30981aa81cf 0x1ba029c4e300a5 0x147c56f80a503fa 0x116c41780531276)) (q (w 0x2a3c3f2810f128a 0x1fe43fb87f50e6a 0x240c42886130cfe 0x24bc271810d009a) (w 0xa32037c0e7000e 0x1bc478831908c6 0x140268903125e 0x40441ad813a80df))) (q (q (w 0x140c09f40a58cea 0x14026890300de 0x2b944e48832809b 0x211c36d8cb5180e) (w 0x20fc1da884b1082 0xf4422809b10a6 0xa8c6f7406f800a 0x27cc2af851f0aaa)) (q (w 0xf442284e300de 0x1fbc4ca87f90ee6 0x146d387f71396 0x3384097873e80df) (w 0x265431f87491112 0x1f943fb89cb0fde 0xc42073c4cf0fea 0x20cc073884908a2))))) (q (q (q (q (w 0xce45328b010aaa 0x1bc06c8399108e 0x21040d786111b4e 0x211404d88531096) (w 0x14003804d007a 0x56c2aa8378821b 0x1c422810d107a 0x436002804d007a)) (q (w 0xc74077869d1b25 0x17745928241027f 0xa8401d417d8306 0xf433f87ef132a) (w 0x1b6c57288668077 0x260c43441a3800a 0x83428f8017137a 0x1c401d81a313e6))) (q (q (w 0x19fc3f789950542 0x238404d84e3007a 0x5e00283e10676 0x94a01dc005027d) (w 0x1dec37d413f8622 0xfb425082ef0042 0x5e4010d033077a 0x9c436d852b15ca)) (q (w 0x23842d38a83099e 0x2a3c3fc87730676 0x1fd43f287f71396 0xf408c83e10cfe) (w 0x79c1c641a9800a 0x624418829f0df6 0x5e437490bb0a36 0x2142c780f70f3e)))) (q (q (q (w 0x27cc792820d0a3e 0x5c08c81a9127a 0x238404d803d07c2 0x1fe438a87730676) (w 0x43402686110cfe 0x297400e4017800a 0x9c407f80f90af6 0x40cc01f80e70e0e)) (q (w 0x1b6c2678ae510be 0x2a3c19d88e1007a 0x169c33f87f71396 0x133c186401d800a) (w 0xfc01c863f0592 0x299419c804701ee 0x169c5c1801d0732 0x1d7404d84e3035e))) (q (q (w 0x2a3c3f789950ff2 0x19fc3fa87e50fee 0xda00ec0050c22 0x13d4245852f0606) (w 0x55c6f783df0a3a 0x2c0488784e30286 0x49c23783310636 0x6bc1cc80ef0672)) (q (w 0x2e8408d4039800a 0xe4042c451049e 0x2c0419c812708de 0x6bc47c839901de) (w 0x13047aa4039800a 0x207c05381e700d6 0x105431f8d811112 0x157c0b18eaf01ca)))))) (q (q (q (q (q (w 0xf400e80870072 0x2a3c3f789950136 0x19fc3fa87e50fee 0x5c086804d0c22) (w 0x4ac6598276803b 0x17c418780830ae2 0x49c418846f04e2 0x3bc19c804701ee)) (q (w 0x7408a80d10732 0xf4308867f002e 0x138c08681af009a 0x11ba00bc0050136) (w 0x56c1bc8b930226 0x227a00ec0050632 0x2174177812f1122 0x1b6c2d88ae51162))) (q (q (w 0x1dcc47085a7099e 0xf843fb89cb0ff2 0x106c09b4039800a 0x3c9428f8eaf0226) (w 0x138c01c88e713e6 0x369c01e81090136 0x33dc28e4039800a 0x20c09580ad0ae2)) (q (w 0x11bc0f280b304e2 0x3dc093881d0be2 0x2c0419c910f008e 0xe6447380ef14ca) (w 0x2a3c01c88df00e6 0x743088da70fee 0x1342718017028a 0x5e002810d035e)))) (q (q (q (w 0x4941d2850b162d 0x844324047800a 0x149c2d8852b008e 0x241c2d384cf1506) (w 0x1fe43b98611007a 0x1f943fb89cb151e 0x36a010cda70fea 0x20c2dd8305017e)) (q (w 0x7745858293008e 0x4941d28ae501a6 0x1c42c482b1104a 0x1fe43b98611120e) (w 0x1ae002803d1b4e 0x1d1c00a836d1049 0x1b3c16e836b07de 0x18a40358931144e))) (q (q (w 0x1dcc0d78021124a 0x1401e8da70ff2 0x24c429e89b08043 0x219407b803f1512) (w 0x5dc1cc8a650672 0x1fdc4e580210946 0x13401e80071b4e 0x5c0b0810d035e)) (q (w 0x3cfc2f84021800a 0x3dc122860b0522 0x194251836b01c6 0x3ac597808106f2) (w 0x43400b8021023a 0x5e002804d035e 0x15ac092814b0415 0x8600280ef14de))))) (q (q (q (q (w 0x138c20f8b250209 0x4e46f9834880d7 0x35c0ff40a78b3e 0x13d45928dee81a3) (w 0x44c093846f09c6 0x13cc1b040d3800a 0x44c093846f14da 0x10c23940d7800a)) (q (w 0x40f463389a3099a 0x1dcc17d8f5b1c52 0x1f943f789950ff2 0x10e31f867f0fea) (w 0x3a3a06dc1270585 0x26c4298849046e 0x185c33f87ef0f92 0x1ac59280f081cf))) (q (q (w 0x138c20a8ab70842 0x16641b3818e81e3 0x55c6f981058396 0x15540f280410166) (w 0x14bc0d08c8b0226 0x39c2e580f10416 0x138c037845b1022 0x1fdc54787f90e6a)) (q (w 0x185c33f87f50fca 0x36c67540e7800a 0x3ac42482b5107e 0x1fd43f280e7107a) (w 0x5c30b804d0cfe 0x14003809b10a6 0x54c037883c81cf 0x1c073884701b2)))) (q (q (q (w 0x299442e406f809a 0x99419b40d9800a 0x29c09c822b0256 0x142718c8b14da) (w 0x39e0598104814f 0x14e00b805300dd 0x185c0388a6510cd 0x1c5404f80051b72)) (q (w 0x1fbc4ca80870ff2 0xf404d86170cfe 0x4160028a6481e3 0x2cc7b3865f01f9) (w 0x105431f8f1103ce 0x207c151879b13c6 0x157c28f8eaf01ca 0x1e427188f908b6))) (q (q (w 0x1fdc54787f90e6a 0x185c33f87f50fca 0x54467f40e5800a 0x1054592806b05c6) (w 0x39c6f940fd89c6 0x49c0b3846f0256 0x1427180f70226 0x322c2198a6c81cf)) (q (w 0x14bc02080e7014e 0x43c49985cb01fa 0xe6422d882703ca 0x3c408280e502c6) (w 0x1c543ae8079009a 0x1fdc54787f90e6a 0x1bc33f87f50fca 0x1402980170c2e)))))))) (q (q (q (q (q (q (q (w 0x68c0a980d8814f 0x33c1b78c1481b3 0x40f4036893301c2 0x3ac0a990ef02d2) (w 0x36e403c803905e2 0x19fc3fc87150ee6 0x23e201cc0050c2e 0x36401c88df02a6)) (q (w 0x36c5c340398136 0xe4039800511ce 0x21c3fb8a8f014e 0x19fc3f7899500a6) (w 0x26c00b861700de 0x1d201cc04d007a 0x1c540298039013e 0x185c037867f0ff2))) (q (q (w 0xe600b804d007a 0x2d5c02b85710efd 0x20940b2812b045a 0x3dc089823f08de) (w 0x2c7c102820f0456 0x19402184a3165e 0x1fe439a871501d6 0x184c33f87ef132a)) (q (w 0xf401c8845002e 0x10e0028007009a 0x21942b581250a01 0x1e45c88243082a) (w 0x584021811d0a4e 0x1fdc54785a7120e 0x211400b86130cfe 0x1c026803d0072)))) (q (q (q (w 0x1b42b74043800a 0x21941aa837b0766 0x29946338ae307d2 0x1dcc48384a305f6) (w 0x184c33f87f90e2a 0x14e002803d108a 0x1b444d8819d0031 0x1c00b816100a6)) (q (w 0x13401e80431262 0xcca00cc0050072 0xf449886810c26 0x81436883d880a7) (w 0x3ac18c80530946 0x10c4988019023a 0xe4026803d002e 0x5840384019800a))) (q (q (w 0x29944328613120e 0x211400c8099002e 0x1c026803d0072 0xe845134043800a) (w 0x184c04c80431262 0x13401e8019124a 0x2bd2021c0170072 0xcdc107867f1852)) (q (w 0x143098125074a 0x1cd411c802480a7 0x43bc3fc80f90ee6 0x184c17d89070cfe) (w 0xc64032805310ca 0xbec021811d01d6 0x21140b080190132 0xf400380170072))))) (q (q (q (q (w 0x11b200bc005009a 0x2b0413b857100a2 0xdc3158303048e 0xc6c3378ad11816) (w 0x140d783990662 0x9600b89548033 0xe600b8007109d 0x3fc2a381311901)) (q (w 0xdac0c2877d0fe6 0x10e0938a38807b 0x136002827318be 0x14f43158d431511) (w 0x133c19b8b3713de 0x2e8c1894053800a 0x3dc06980d70292 0x15d401e84cf00a6))) (q (q (w 0x250c103863f02e6 0x133c1da80d51292 0x1ac436d8ae510de 0xe447789010b4e) (w 0x940d7801d11c2 0x5f201ec005002e 0x138c01e85cb08a2 0xf60028025035e)) (q (w 0x8600281af0041 0x14e5e2831713a5 0xaf416c83d304bd 0x1b342e88c5f1236) (w 0x86c64581a72022 0x138c31a869f006e 0x15e0028681035e 0x15c2ef84f10d5d)))) (q (q (q (w 0x443c16a804d00a6 0x169c19b86730636 0x14e00281af01de 0x160c32c82d901a1) (w 0x41c14f805519ee 0x97c31982bb0436 0x317c1ef831315a2 0x168402680d301ae)) (q (w 0x8402981271236 0x6bc271800701de 0xf44ab86810b4e 0x860028017004a) (w 0x40941d4805501a1 0x123c62f84db04be 0x7a464581a708ca 0x1b3473e8017000e))) (q (q (w 0x20b2026c5a10436 0x40bc48d827700fa 0x13407b8113024e 0x1b3461f8b3b05b2) (w 0x38c2d0821b2022 0x841b583a50746 0x240401c85a7035e 0x5c01e89570d02)) (q (w 0x246a010c005004a 0x2b6c01d80370aa6 0x11440c181bb0cee 0xf44ab80210b96) (w 0x6bc01284e3002e 0x35c00c4021800a 0x81c2a589570c7e 0x246c26784e31286)))))) (q (q (q (q (q (w 0xe640778339024e 0x246c0428005035e 0x3bc5808339024e 0x9400b80210732) (w 0x6fa00cc005035e 0x3abc089891b0836 0x24e44f98f250a3e 0x138c00b80190043)) (q (w 0x31a00cc005004a 0x1fac2a381950ee6 0xad42bd85751ab2 0xbec0e381870c7e) (w 0x1dba01dc4cf0c2a 0xed40d2899d012e 0x172c07588ef007b 0x2b94437803b1286))) (q (q (w 0x24644a486b10db6 0x240417d85a700f2 0xee00284cf0c2a 0x33cc54a865d19e1) (w 0x185417d8079046e 0x14f4588404d899e 0x173c79384ff0e66 0x14e30a82fb041e)) (q (w 0x15c4095805f0a39 0xcdc1b58ce703f6 0x363c0a788cb00a6 0x3dc02688ef0632) (w 0xbec2718943038e 0x220a029c0050d02 0x1a4c107843901d2 0x131a02bc0050672)))) (q (q (q (w 0xdbc1bd84a10462 0x103456b8b4515b2 0x133c03c8cf305f6 0x19c071405f8c2a) (w 0x15c402f80f700ae 0x14c07588ef19e6 0xec4ab810510de 0x169c17d8615099e)) (q (w 0x240448c8949004a 0xe400c801700f2 0x138c00b8021000a 0x9a2010c005004a) (w 0x4f439684df132a 0x310c28e40399152 0x19cc129910f02ae 0x3ac201dc00509c6))) (q (q (w 0xfc2ba85470fd2 0xcdc07b90eb1e8e 0xe410780ef0076 0x1e3c21084250856) (w 0xe64088823705e6 0x18fc13d89191292 0x1e430a84cf0466 0x24e44a1810510de)) (q (w 0x84003884f052a 0x1400b80250032 0x2cbc11582c28073 0xe4477403b800a) (w 0x5c01280210076 0x82c58c806a8073 0x7940e8403b800a 0x3740c780c5105a))))) (q (q (q (q (w 0x155c5368041006e 0xc6c27f852f0a7a 0x443c19b806b1886 0x24e41cc84e301de) (w 0xfe00285cb052a 0x1aa020cc3f03d1 0x322c2cc8a250316 0x317c4f48c3f0082)) (q (w 0x14271803f0456 0x43ac02c891a807f 0xfc07b8113024e 0xa5449c84e30076) (w 0x1c4278039000a 0x5c01280210032 0x270461b89568033 0xf8401280170032))) (q (q (w 0xca447740198042 0x15e4145894301d6 0x3f5c5e84021800a 0x2040f38b9301c6) (w 0x20b42b888ef0632 0x250c5cf8f43149a 0x20c05e4025800a 0x2c2c0478191031a)) (q (w 0x79c2af83a5008e 0x16ec6a34039800a 0xe3c041891b17ce 0x157c0d780ef166e) (w 0x1fca01dc00503ce 0xe4302803b06d6 0x23bc0dd81af0306 0x11445cc845701d6)))) (q (q (q (w 0x8a01cc0050b96 0x2bb4302891b0166 0xe407b81250226 0x11445cc81bb035e) (w 0x403441681e70b96 0x1407588ef076a 0x9407588ef026a 0x1c42780211272)) (q (w 0x5c4aa8019125a 0x294c3734021800a 0x13f429e84151512 0x38a011c4cf09f6) (w 0xcdc88788092022 0x8c33a867109ca 0x252011c0050d02 0x25f407687130a8e))) (q (q (w 0xb44774025826a 0x3dc0898127004a 0x6c2bb85730046 0x11c43789191292) (w 0x6e00284cf035e 0x38c01b831b066d 0x947f380f708e2 0x2e6409a88750826)) (q (w 0x3ac228910f11de 0x133c00d89430b96 0x169c293804710de 0x1c42789191292) (w 0x6bc4aa8019125a 0x5c480802112ae 0x1c2c4b2401b800a 0x109c2178d830ed2))))))) (q (q (q (q (q (q (w 0x3c5409a8943040e 0x21bc80f82bf11de 0xf2416e80e3098a 0x24e42af8a270d9e) (w 0x252401089570036 0x24b4003884f1232 0x5c48089550032 0x34a4233401b800a)) (q (w 0x40f40b5893f08f6 0x1f1c3b9871505e2 0x30412b82f5182e 0x1e448c89490af2) (w 0x3042fb88aa8043 0x24642bc80212172 0x1426782fb00f2 0x67c1c785008043))) (q (q (w 0x15ac09283a5141e 0x1241304023800a 0x3a2c587857301fe 0x109c08081c7152a) (w 0x1e430a83f7099e 0x14f409a86aa804b 0x250c075800b11de 0x1a04011886f004a)) (q (w 0x169c293802112ae 0x1c42789191292 0x24044aa8019125a 0x2e002801b002e) (w 0x198c1a982a51829 0x18fc2be876d0fc6 0x3ac4a18f4303e6 0x1e47f582fb1232)))) (q (q (q (w 0x2c0a010c0050c2a 0x21bc11a8aed08f6 0xed405a8a65068a 0x252401088ef026a) (w 0x255400c892d1232 0xbec003884f00f2 0x1400b89010036 0x1db40f989428043)) (q (w 0x38c80f8c151e2a 0x255c51382dd06d6 0x157c17d86150042 0x240400d800b1272) (w 0x24b4003884f1232 0x1400b89550032 0x16c42bc89568017 0x1c5429e87c71362))) (q (q (w 0x133c09a897d01da 0x20419c88ef01ee 0xa5449c8399035e 0x3ac477401b800a) (w 0xa2c4558943026a 0x8600284cf0af2 0x411447790c91285 0x31044508fe7003e)) (q (w 0x844e0895720fa 0xe6414a89390036 0x2554496800b07c2 0x6400b8007109e) (w 0x14b47124007800a 0x66c085801508de 0x2e08185211402 0x5e00281f71089))))) (q (q (q (q (w 0xaa400281af0015 0x5c03d800b800a 0x15e40504017800e 0x6e33c89008033) (w 0x47c19c836b0032 0x1ec00281af000e 0x5d200cc017000e 0x11bc027827700b6)) (q (w 0xc6c1d5841f0556 0xcd4018810b157e 0x47c29283391766 0x140d780070d1e) (w 0x64257807b003f 0x5e00b8503000e 0x5c00cc02f00f5 0x1a00bc005000e))) (q (q (w 0x310c1f840238cf2 0x8c30a87cd1286 0xf3400282a90336 0x1c00d8007002e) (w 0xb60028638804b 0xc6002822b06d1 0x1408f802d028d 0x4ac4e58cf910de)) (q (w 0x32c203880d105a 0x15e41da8dff0cf2 0x6e003801b000e 0x18ac0b884e10111) (w 0xbe43f987b90256 0x1c1bf811f0192 0x158444c402d800a 0x20b201cc52503de)))) (q (q (q (w 0x171c29e89fb005a 0x78c7b686231132 0x250c2e5803910de 0x8c36c86150f9a) (w 0x5400386b10d1e 0x149408f8b7b032e 0x6e002801b0712 0x9400d80231201)) (q (w 0x5e003807b002e 0x6e00283970321 0x140038019002d 0x60c7fa85dc802f) (w 0x6bc003868f08a2 0x15644264019800a 0x2dc0ac90111ee6 0x1408f8baf1766))) (q (q (w 0x3f940ef81b2804b 0xae417f84e1105a 0x21bc1d5835d0556 0x24044ab84cf004a) (w 0xce4257831b0046 0x2c00f8b63162a 0x5c003868f035e 0x2e002802f023e)) (q (w 0x12c44086531a3d 0x2dc0c88f730ab2 0x24c0bd401f800a 0x3cc18e8d92804b) (w 0x2af40e6846f0d7e 0x2c8405d811f10ee 0x145a016c0050ca2 0xaa40cd879d0282)))))) (q (q (q (q (q (w 0x144968c4b09c6 0x1dc17c80088073 0x3f940b7403b89a2 0x2441680630062) (w 0x21bc0eb811f0076 0x140c25784cf06ba 0xbc48082fb000e 0x28fc3274009800a)) (q (w 0x1d7c3ee826b1c32 0x151429f87970e8a 0x238403b81eb07ee 0x133c17d86150676) (w 0x194424a8ba48063 0x20b400f84610b46 0x244a185cb0062 0x133c1ae886f03ae))) (q (q (w 0x1a3c25786dd05f6 0x24044a4811f000e 0x142818957005e 0x26944c680a48013) (w 0x14292811f0ac2 0xbec30a8132803f 0xec468882c8077 0xbc4808007046e)) (q (w 0x202400f886f0a4a 0x140cb811f0536 0x386437f87dc807f 0x1f940668e290162) (w 0x1dbc11a82310e02 0x3a1426980770076 0x2c9a01dc2fb0c2a 0xb47f284e110f2)))) (q (q (q (w 0x20b44fd80bb1452 0xfc4a185cb0076 0x126400f886f0c46 0xa6c0f18f6d1012) (w 0xe40048525032e 0x2c011890112ae 0x1c347811f005e 0x5b2004c005002e)) (q (w 0x158400982270106 0x140f38595024a 0x57402e800e8017 0x2e475381d3022e) (w 0x1584009822707ba 0x140f38595024a 0x1436982cc801f 0x1c004807a8027))) (q (q (w 0x5e18e86a48013 0x10a00fc00513f9 0xbac26a402d800a 0x25fc3168575101e) (w 0x250c0db8a2b136e 0x133c06a8949040e 0x172c228813e805f 0x280c4378b19005e)) (q (w 0x1c19d88e1076a 0xbe00280231272 0xdac3ea81d90331 0x29fc337833706b6) (w 0x4ac2d0825f0842 0xf8436e8009035e 0xbc4ab80070d1e 0x140118207024a))))) (q (q (q (q (w 0x2cc09481d28073 0x246c2d081d918be 0x3b54001859b01be 0x5943b2806300d2) (w 0x255c19d88e102d2 0x244378039005e 0x52a001c0050046 0x2a2429e8b351632)) (q (w 0x236400187150f8e 0x1a3c1f086dd1272 0x4940178957000e 0xe002802310de) (w 0x6422b80ef00d5 0x140d785cb08a2 0x1c5411e8370805f 0x1e4c1d987c70ee6))) (q (q (w 0xbc4a180031406 0x244a4833b11c2 0x8c49c84cf000e 0x19842ba8a848007) (w 0x18fc4db864912fe 0x12ca017c33b11c2 0x97c210829f0efe 0x81c09583cf0b42)) (q (w 0xc3c81382768073 0xe40b480631daa 0x1f941c1802f12ae 0x1c54400899514a2) (w 0x1eec3df87c10eba 0x15243c987c70f7a 0x3d443782071286 0x133c0018901003e)))) (q (q (q (w 0x24003868f1272 0x140118949035e 0x17e439b82028007 0x172c2288adf1dea) (w 0x251c31e863f1286 0x1c1bf851f09c6 0x7e002820d10de 0xbe4ab8c5f1351)) (q (w 0xc28f802d003e 0x1a1200fc023125a 0x317c13340398256 0x169c1d689a70b1e) (w 0xec411897e8077 0x250c16789570072 0xb400f890101ea 0x1a3c49680030a3e))) (q (q (w 0xe0028023000e 0x1e1c3dd889709ed 0x250c213890f1b06 0x252419d88e1040e) (w 0x2ac48d401f899e 0x123431d80ef055e 0x60c0dd801908ae 0x1a3c00f85cb08a2)) (q (w 0xc09a81af000e 0x1401189390012 0x5e0028016803f 0x20b476a84d319bd) (w 0x3e442ef8227082a 0x6e419b88790ce6 0x1409280070d1e 0x6644fd800a8073))))))))) (q (q (q (q (q (q (q (w 0x2dc0ee803906d6 0x21bc09285610536 0x255c00f8135035e 0xc0048427149a) (w 0x140118943040e 0x18bc0c982a68017 0x1cfc10c82f70706 0x2b8407f84df0e46)) (q (w 0x2c1bf89df1002 0x10bc21386f30476 0xcec47082071286 0x1c01182e11292) (w 0x140048003026a 0xbfc31e8e2a8017 0x20b42ff871109a6 0x18c041805502d2))) (q (q (w 0xabc129824f015e 0x18ac246863b01de 0x11440c1801908ae 0x1c347800b0b96) (w 0xc0048135035e 0xc02005c0050046 0x1e1c0b484b300c6 0x1bcc1178d830e16)) (q (w 0x4d41038943084e 0x12345d0800c8033 0x11440c1845704a6 0x5c003868f0b96) (w 0x240400c8005035e 0x6bc01180030016 0xda001c0050012 0x10dc04e84bf0caa)))) (q (q (q (w 0x164c26b80bb0302 0x6c59f82930372 0x7f409283970ac2 0x1e401e400b800a) (w 0x3617d84cf0c2a 0x255c02b80670095 0x1344a185cb001a 0xf8417d8cf30ae2)) (q (w 0x2409284e300f2 0x24e426780030c2a 0x14011886f041a 0x76c62e8b5a801b) (w 0x44431f86d705d2 0x185403c868f0d62 0x660028237072e 0x8ac57e8673066d))) (q (q (w 0x9ec00c89570512 0x49400180070bc6 0xe5c004820d1272 0x8c437800d1202) (w 0x71476d4019800a 0x138443c863b0362 0x15642b489e918be 0x76c58c806b166a)) (q (w 0x138c34786b10dae 0xe5c1068007024a 0x172c437800d1202 0x1401180191286) (w 0x156433790f88037 0x168411581a7066e 0x6c4ab83cf0512 0x24041cb80191286))))) (q (q (q (q (w 0x8c4378125001a 0x1cd44a5400d800a 0x1f1c215802709be 0x2a247458ad9156a) (w 0x238411b860f099e 0x2400180790676 0x1400680070a92 0x2b8c02286e28033)) (q (w 0x3e407f8715132a 0x3a2c7a387c70f76 0xcec47086151512 0x1524004800300f2) (w 0x24b400c800d000e 0x4ac12f40198046 0x1f1c210871502d2 0x255c30a8a891d16))) (q (q (w 0x1e400385490032 0x24b400680090006 0x8dc54b40198046 0x6c01d8b088037) (w 0x183c11b85e30a3e 0x340018007005e 0x6449c851f005a 0x2d92006c023125a)) (q (w 0x1fc27d869b0246 0x344a18adf0e6e 0x138c00c89390a3e 0x360028023125a) (w 0xc00680210011 0x89c41640198046 0x1aac01884710a7a 0x169c09a894907c2)))) (q (q (q (w 0x14864894312ae 0x2d4c0bf82528037 0xcdc09d85d51b66 0x1b343378acb06b6) (w 0x24041cb81db079e 0x255c3288fe70036 0x127c51e80150032 0x57c00385a70a4e)) (q (w 0x43244a185cb0a06 0x8c0018009001a 0x1b2200cc005024a 0x20b427789fb06d6) (w 0xed436c88c7219a 0x49409a868f0d62 0x140ee83e10ac2 0x37ec32882ac8037))) (q (q (w 0x2dc416801509a6 0xbec00d8957001e 0x140c03c815f0676 0x18548648943026a) (w 0xd045e78e64801f 0x1e1c316875d12de 0x10547b387fd0f22 0x2a426982990566)) (q (w 0x23847f5800b105a 0x4d403c89490676 0x6e443c84e10c2a 0x24040fa8561072e) (w 0x24e4092829b001e 0x172c003868f0032 0x2400690c91286 0x2e00280230006)))))) (q (q (q (q (q (w 0xeb417e822f0689 0xd7c41684dd0796 0x407c369801311ae 0x3c480800b12ae) (w 0x6449c85610536 0x172c09a8007024a 0x2400690c91286 0x2e00280230006)) (q (w 0xcec47085810681 0x18ec5248882801f 0x2f3c007829905e6 0x132c4b9896f0f42) (w 0x4d40b48cdf0e16 0x105430a80791fd6 0x252434785cb14be 0x24e414d90c91286))) (q (q (w 0xc00680070042 0xaa009c0230012 0x3ec0598e650532 0x3bc18d891b0682) (w 0x238420f85d5066e 0x269c7f589490676 0x25bc5e789730026 0x130413e84cb0e16)) (q (w 0x4d429d890100f2 0x18543f2845b105a 0xa6c38887310f1a 0x21bc00380211272) (w 0x24001800d0016 0xaa009c0050046 0x83c114888305d2 0x5405d8265066e)))) (q (q (q (w 0x108413e801315ce 0x250c66f844f0982 0x14ec4d389012192 0x21bc01089390536) (w 0x20b438589730016 0x185400387e508b6 0x5a438887310f1a 0x3409a800300f2)) (q (w 0x4e00280230012 0x18f435b8a850cc1 0x2c3c15b8421097e 0x265430a833b11c2) (w 0x5a438887e50e16 0xbcc651401980f2 0x143407f8029001e 0x64265844314ba))) (q (q (w 0x2b9c4fd80150176 0x116c4168013082a 0x1cc43c687e5179e 0x1c2c388897312de) (w 0x252419d88e102d2 0x3db430a8feb026a 0x8449c80790536 0x34005886f000e)) (q (w 0x3e01180090006 0xcc2ae84d91b11 0x198435985088027 0x23841a083b91e16) (w 0x1e47f580b50676 0x5609a8bcf0c2a 0x2b4028901303a5 0x4c7b680150982))))) (q (q (q (q (w 0x1f9422d882d0166 0x25cc4b787310f1a 0x42c448d870b0e22 0x3c07b8113024e) (w 0x18540108939134e 0x21bc00180070a76 0x2400681350016 0xd7a007c0050046)) (q (w 0x1b4c0fe90af0026 0x116c4168a311272 0x1cc43c687e50f8e 0x1c2c388871512de) (w 0x43244a1807902d2 0x1c29d89010c2a 0x4d4005886f0006 0x3c4ab8009001a))) (q (q (w 0x47c0a640038046 0xbec5254009800a 0x46c10e88f48017 0x182006c24b04f2) (w 0x2fc21d8191011a 0x60401b80a304a2 0x7742b08125036a 0x9da007c00502aa)) (q (w 0x81406188f50606 0x141258081035e 0x255c04583788027 0x47c5ce8009125a) (w 0x14011800311de 0x5473484ae802b 0xc477811f0012 0x260028023109e)))) (q (q (q (w 0x664048821d0939 0x3400986031202 0x24b41b5891b084e 0x7404080171726) (w 0x3ac4a18319035e 0x24011800311de 0x946ac400d800a 0x133c31f8f4907ca)) (q (w 0x4c0fc89568027 0xbec26786dd0466 0x2524003868f07c2 0x3430780791232) (w 0x206c49c80eb1286 0x2400188ef125a 0x2d9a009c0050046 0x240400089411726))) (q (q (w 0x23bc18c892d0026 0x600280030046 0x133c4ba8f61161d 0xd422f82fb038e) (w 0x2524003838b07ee 0x3430780791232 0x250c00084270012 0xc01188ef01d6)) (q (w 0x48448d4013800a 0x2c742b08319001e 0x174a007c00503ba 0x15846d782970022) (w 0x14092829b03ba 0x4ac80b81688023 0x3db4007804b0022 0x4941ad829b025a))))))) (q (q (q (w 0x57c07589430632 0x4281800d00f2 0x24e400188ef0012 0x21bc00280230026) (w 0xbec0f9876d0016 0x343078919000e 0xc47780eb1286 0x1400480230002)) (q (w 0xa4667822c800f 0x32347eb847714ba 0x15f439687870816 0x25247a18feb067e) (w 0x3430780791232 0x250c00084270012 0x1c4808b9301d6 0xc01188ef0632))) (q (w 0x3f5c5544001800a 0x24045c9800112ae 0xc4778319000e 0x50046) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h16 h28 h36 h44 h56 h58 h59 h64 h79 h92 h100 h106 h114 h120 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2539748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,Z830,Z1656,(R Z2646 u123 123)⟩,⟨⟨Z178,Z3987,Z178,Z178⟩,(R Z1041 u92 92),(R u37 Z1913 37),(R u121 Z3132 121)⟩,⟨⟨Z471,(R Z4076 u124 124),Z471,Z471⟩,Z1203,(R (R u106 Z2169 106) u122 122),Z3395⟩,⟨(R u79 Z647 79),Z1517,(R Z2406 u15 15),Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3904,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 Z922 114),Z1765,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z289,(R Z4011 u124 124),Z289,Z289⟩,(R u21 Z1081 21),(R u37 Z1969 37),Z3199⟩,⟨⟨Z502,Z4101,Z502,Z502⟩,(R u121 Z1277 121),(R u106 Z2253 106),Z3491⟩,⟨(R Z697 u16 16),Z1543,(R u79 Z2427 79),Z3716⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,Z959,(R Z1815 u100 100),(R u56 Z2812 56)⟩,⟨⟨(R u79 Z344 79),(R Z4031 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1130 21),Z2011,Z3245⟩,⟨⟨Z542,Z4149,Z542,Z542⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2333,Z3525⟩,⟨(R u79 Z757 79),(R u79 Z1582 79),Z2483,Z3761⟩⟩,⟨⟨⟨Z139,Z3947,Z139,Z139⟩,Z995,(R u101 Z1889 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4051,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1169 85),(R (R Z2063 u100 100) u120 120),Z3318⟩,⟨Z567,(R u85 Z1487 85),(R u106 Z2368 106),Z3602⟩,⟨(R u79 Z809 79),Z1606,(R (R u114 Z2593 114) u122 122),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1666 1) 37),(R u56 Z2654 56)⟩,⟨⟨(R Z190 u100 100),Z3991,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1062 85),(R u101 Z1935 101),(R u121 Z3144 121)⟩,⟨⟨Z486,Z4084,Z486,Z486⟩,Z1219,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3427⟩,⟨(R u79 Z656 79),Z1527,(R u79 Z2412 79),Z3653⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3911,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u114 Z927 114),(R u36 Z1774 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z296 u69 69),Z4015,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1103 85),Z1983,(R Z3206 u122 122)⟩,⟨⟨Z506,Z4127,Z506,Z506⟩,Z1305,Z2276,Z3505⟩,⟨Z707,Z1547,Z2437,Z3742⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3933,(R u1 Z102 1),(R u1 Z102 1)⟩,Z969,(R u36 Z1831 36),Z2823⟩,⟨⟨Z353,Z4035,Z353,Z353⟩,(R u21 Z1141 21),(R u36 Z2022 36),(R Z3260 u123 123)⟩,⟨⟨Z546,(R Z4156 u124 124),Z546,Z546⟩,(R (R Z1389 u92 92) u123 123),Z2345,Z3546⟩,⟨(R u79 Z768 79),Z1586,Z2487,Z3784⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3954,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1014 u28 28),(R u101 Z1894 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4058,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1182,(R u121 Z2102 121),Z3323⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1496,(R u106 Z2373 106),Z3614⟩,⟨(R u79 Z813 79),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z2616 u49 49) u59 59),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3895,(R u65 Z27 65),(R u65 Z27 65)⟩,Z894,(R u101 (R u65 Z1703 65) 101),(R u56 (R u36 Z2664 36) 56)⟩,⟨⟨Z247,Z3999,Z247,Z247⟩,(R u85 Z1068 85),(R u101 Z1939 101),(R u58 Z3175 58)⟩,⟨⟨(R u106 Z492 106),Z4090,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1230 u120 120),Z2205,Z3436⟩,⟨Z671,Z1533,Z2416,Z3660⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3917,(R u65 Z65 65),(R u65 Z65 65)⟩,Z941,Z1791,(R Z2778 u50 50)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4019,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1107 85),(R u101 Z1988 101),Z3211⟩,⟨⟨Z520,Z4132,Z520,Z520⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2311 101),Z3512⟩,⟨Z718,Z1557,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3749⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3938,(R u65 Z116 65),(R u65 Z116 65)⟩,Z979,(R (R u36 Z1843 36) u44 44),Z2849⟩,⟨⟨Z385,Z4041,Z385,Z385⟩,Z1154,(R u36 Z2029 36),Z3294⟩,⟨⟨(R u79 Z551 79),Z4160,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1393 u123 123),(R Z2355 u42 42),Z3568⟩,⟨(R u79 Z774 79),(R u79 Z1591 79),(R u114 Z2579 114),Z3792⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3959,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1022,(R u101 Z1901 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z449 65),Z4063,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1193,(R u106 Z2154 106),Z3333⟩,⟨Z613,Z1504,Z2382,Z3618⟩,⟨Z817,Z1636,Z2627,Z3860⟩⟩⟩,⟨⟨⟨⟨Z35,Z3900,Z35,Z35⟩,(R Z907 u50 50),(R (R Z1737 u42 42) u50 50),(R u114 Z2677 114)⟩,⟨⟨Z285,Z4005,Z285,Z285⟩,Z1076,Z1958,Z3187⟩,⟨⟨(R u106 Z498 106),(R Z4097 u124 124),(R u106 Z498 106),(R u106 Z498 106)⟩,(R u121 Z1265 121),(R Z2220 u123 123),Z3452⟩,⟨(R Z692 u16 16),Z1539,(R u79 Z2421 79),Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3922,(R u65 Z69 65),(R u65 Z69 65)⟩,Z946,Z1811,Z2799⟩,⟨⟨(R u79 Z334 79),Z4025,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1111 85),(R u101 Z1998 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z532,(R Z4138 u124 124),Z532,Z532⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2322 101),Z3519⟩,⟨Z723,Z1566,Z2469,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3943,(R u65 Z127 65),(R u65 Z127 65)⟩,Z983,(R u37 Z1875 37),(R Z2855 u120 120)⟩,⟨⟨Z403,(R Z4047 u124 124),Z403,Z403⟩,(R u85 Z1159 85),Z2052,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u79 Z557 79),Z4167,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1470 u25 25) u61 61),(R u106 Z2362 106),Z3577⟩,⟨(R u79 Z805 79),Z1597,(R (R u114 Z2588 114) u122 122),Z3822⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3983,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1037 u92 92),(R u37 Z1907 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z460,Z4070,Z460,Z460⟩,Z1199,(R (R u106 Z2164 106) u122 122),Z3341⟩,⟨(R Z617 u92 92),Z1513,Z2388,Z3635⟩,⟨Z821,Z1648,(R Z2641 u123 123),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z836 1) 21),(R Z1657 u92 92),Z2647⟩,⟨⟨Z179,Z3988,Z179,Z179⟩,(R u21 Z1044 21),(R u101 Z1932 101),(R u121 Z3137 121)⟩,⟨⟨Z473,Z4077,Z473,Z473⟩,Z1213,Z2170,Z3399⟩,⟨(R u79 Z648 79),Z1520,(R Z2408 u15 15),Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3905,(R u1 Z41 1),(R u1 Z41 1)⟩,Z923,(R u36 Z1770 36),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z290,(R Z4012 u124 124),Z290,Z290⟩,(R u21 Z1083 21),(R u37 Z1970 37),Z3200⟩,⟨⟨(R u106 Z503 106),Z4102,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u121 Z1280 121),Z2256,Z3495⟩,⟨Z698,Z1544,(R u79 Z2428 79),Z3719⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3927,(R u1 Z90 1),(R u1 Z90 1)⟩,Z962,(R u36 Z1819 36),(R u56 Z2813 56)⟩,⟨⟨Z345,Z4032,Z345,Z345⟩,(R u21 Z1131 21),(R u36 Z2016 36),Z3252⟩,⟨⟨(R u79 Z543 79),(R Z4151 u124 124),(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2339,Z3528⟩,⟨(R u79 Z761 79),Z1583,Z2484,Z3762⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,(R Z1010 u28 28),(R u101 Z1890 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4052,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1170 85),(R u121 (R u106 Z2093 106) 121),Z3319⟩,⟨(R (R Z587 u16 16) u44 44),(R u85 Z1488 85),Z2369,Z3610⟩,⟨(R u79 Z810 79),Z1608,Z2594,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1672 1) 37),(R u36 Z2655 36)⟩,⟨⟨(R Z191 u100 100),Z3992,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1064 85),(R u101 Z1936 101),(R u121 Z3150 121)⟩,⟨⟨Z488,Z4085,Z488,Z488⟩,Z1220,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3432⟩,⟨(R u79 Z657 79),Z1529,Z2413,Z3654⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3913,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u114 Z929 114),(R u36 Z1775 36),Z2753⟩,⟨⟨(R Z297 u69 69),Z4016,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1104 85),(R u101 Z1985 101),(R Z3207 u122 122)⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,(R (R Z1309 u25 25) u28 28),(R u37 Z2278 37),Z3506⟩,⟨Z709,Z1550,(R (R Z2456 u44 44) u64 64),Z3745⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3934,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,(R (R u36 Z1839 36) u44 44),Z2824⟩,⟨⟨Z372,Z4036,Z372,Z372⟩,(R u21 Z1142 21),(R u56 (R u36 Z2023 36) 56),(R Z3262 u123 123)⟩,⟨⟨Z547,(R Z4157 u124 124),Z547,Z547⟩,(R (R Z1390 u92 92) u123 123),(R Z2350 u42 42),Z3547⟩,⟨(R u79 Z771 79),(R u79 Z1587 79),(R u121 (R u114 Z2516 114) 121),Z3787⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3955,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1015 u28 28),(R u101 Z1895 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z441 65),Z4059,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1187,(R u121 Z2106 121),Z3325⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1500,(R u106 Z2374 106),Z3615⟩,⟨Z814,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z2618 u49 49) u59 59),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3896,(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,(R u101 (R u65 Z1704 65) 101),(R u56 Z2665 56)⟩,⟨⟨Z258,Z4000,Z258,Z258⟩,(R u85 Z1069 85),(R u101 Z1940 101),Z3178⟩,⟨⟨(R u106 Z495 106),Z4092,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1231 u120 120),Z2214,Z3437⟩,⟨Z689,Z1536,(R u79 Z2417 79),Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3918,(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,Z1808,(R u114 Z2796 114)⟩,⟨⟨(R u79 Z331 79),Z4020,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1108 85),(R u101 Z1995 101),Z3231⟩,⟨⟨Z521,Z4134,Z521,Z521⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2316 101),Z3514⟩,⟨Z719,Z1558,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3752⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3939,(R u65 Z117 65),(R u65 Z117 65)⟩,Z980,(R (R u36 Z1844 36) u44 44),Z2850⟩,⟨⟨Z400,Z4043,Z400,Z400⟩,(R u85 Z1156 85),(R u56 (R u36 Z2030 36) 56),Z3300⟩,⟨⟨Z554,Z4161,Z554,Z554⟩,Z1447,(R u106 Z2356 106),Z3569⟩,⟨(R u79 Z775 79),Z1592,(R u114 Z2580 114),Z3816⟩⟩,⟨⟨⟨Z158,Z3960,Z158,Z158⟩,Z1028,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z450 65),Z4064,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u56 Z1195 56),(R u106 Z2156 106),Z3335⟩,⟨(R Z614 u92 92),Z1506,Z2383,Z3619⟩,⟨Z818,Z1641,Z2630,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3901,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z908 u50 50),(R u114 (R u106 Z1755 106) 114),(R (R (R Z2698 u100 100) u120 120) u124 124)⟩,⟨⟨Z286,Z4006,Z286,Z286⟩,(R u21 Z1077 21),(R u37 Z1959 37),Z3188⟩,⟨⟨Z499,(R Z4098 u124 124),Z499,Z499⟩,(R u121 Z1268 121),(R Z2221 u123 123),Z3456⟩,⟨(R Z693 u16 16),Z1540,(R u79 Z2424 79),Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3923,(R u65 Z70 65),(R u65 Z70 65)⟩,Z954,(R Z1812 u100 100),(R Z2803 u120 120)⟩,⟨⟨(R u79 Z335 79),Z4027,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1112 85),(R u101 Z1999 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z538 u15 15),Z4139,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1341,Z2325,Z3521⟩,⟨(R u79 Z751 79),Z1571,Z2478,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,Z985,(R u37 Z1876 37),(R Z2856 u120 120)⟩,⟨⟨Z404,Z4048,Z404,Z404⟩,(R u85 Z1166 85),(R (R Z2058 u100 100) u120 120),(R (R Z3315 u120 120) u124 124)⟩,⟨Z558,(R u85 Z1475 85),Z2365,Z3578⟩,⟨(R u79 Z806 79),(R u79 Z1598 79),(R (R u114 Z2589 114) u122 122),Z3823⟩⟩,⟨⟨⟨Z172,Z3984,Z172,Z172⟩,Z1038,(R u37 Z1908 37),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z462,Z4072,Z462,Z462⟩,(R u56 Z1200 56),(R (R u106 Z2166 106) u122 122),Z3372⟩,⟨Z618,Z1514,Z2390,Z3639⟩,⟨Z822,(R Z1653 u92 92),(R Z2642 u123 123),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z842 1) 21),(R Z1658 u92 92),(R u56 Z2652 56)⟩,⟨⟨Z181,Z3989,Z181,Z181⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R u121 Z3138 121)⟩,⟨⟨Z476,Z4078,Z476,Z476⟩,Z1214,Z2188,Z3415⟩,⟨Z651,Z1524,Z2409,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3908,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u114 Z924 114),(R u36 Z1771 36),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z292,Z4013,Z292,Z292⟩,(R u21 Z1085 21),(R u37 Z1971 37),Z3204⟩,⟨⟨(R u106 Z504 106),Z4124,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1282,(R u106 Z2262 106),Z3500⟩,⟨Z703,Z1545,Z2429,Z3721⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3930,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,(R u36 Z1822 36),(R u56 Z2814 56)⟩,⟨⟨(R u79 Z346 79),Z4033,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1133 21),(R u56 (R u36 Z2017 36) 56),(R Z3258 u123 123)⟩,⟨⟨(R u79 Z544 79),Z4152,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1366 u28 28) u59 59),Z2343,Z3540⟩,⟨(R u79 Z762 79),Z1584,Z2485,Z3763⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3951,(R u36 Z148 36),(R u36 Z148 36)⟩,(R Z1011 u28 28),(R u101 Z1891 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4055,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1171 85),(R u121 (R u106 Z2096 106) 121),Z3321⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u85 Z1490 85),Z2371,Z3612⟩,⟨(R u79 Z811 79),(R (R Z1628 u28 28) u64 64),Z2613,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),Z2656⟩,⟨⟨(R Z192 u100 100),Z3997,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1065 85),(R u101 Z1937 101),Z3155⟩,⟨⟨(R u106 Z489 106),Z4086,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1222,(R (R Z2195 u44 44) u59 59),Z3433⟩,⟨(R u79 Z660 79),Z1530,Z2414,Z3656⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3915 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,Z930,Z1782,(R u56 Z2767 56)⟩,⟨⟨(R Z298 u69 69),Z4017,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1105 85),(R u101 Z1986 101),(R Z3209 u122 122)⟩,⟨⟨Z515,(R Z4130 u124 124),Z515,Z515⟩,Z1319,(R u101 Z2304 101),Z3508⟩,⟨Z711,Z1553,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3746⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3935,(R u1 Z104 1),(R u1 Z104 1)⟩,Z971,(R (R u36 Z1840 36) u44 44),Z2826⟩,⟨⟨(R Z378 u16 16),Z4037,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u21 Z1143 21),(R u56 Z2025 56),(R Z3263 u123 123)⟩,⟨⟨Z548,Z4158,Z548,Z548⟩,(R (R Z1391 u92 92) u123 123),(R Z2352 u42 42),Z3563⟩,⟨(R u79 Z772 79),Z1588,(R u114 Z2571 114),Z3789⟩⟩,⟨⟨⟨Z155,Z3956,Z155,Z155⟩,Z1016,(R u101 Z1896 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z446 65),Z4060,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u56 Z1189 56),(R u106 Z2145 106),Z3327⟩,⟨Z600,Z1501,Z2375,Z3616⟩,⟨Z815,Z1634,(R Z2619 u59 59),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,Z900,Z1712,(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨(R Z270 u5 5),Z4003,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1073 85),(R u101 Z1941 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z496,Z4093,Z496,Z496⟩,(R Z1233 u120 120),(R Z2217 u123 123),Z3439⟩,⟨Z690,Z1537,(R u79 Z2418 79),Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3920,(R u65 Z67 65),(R u65 Z67 65)⟩,Z944,Z1809,(R u114 Z2797 114)⟩,⟨⟨Z332,Z4021,Z332,Z332⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2317 101),Z3515⟩,⟨Z720,Z1560,Z2466,Z3753⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3941,(R u65 Z118 65),(R u65 Z118 65)⟩,Z981,(R u37 Z1873 37),Z2851⟩,⟨⟨Z401,Z4044,Z401,Z401⟩,(R u85 Z1157 85),(R u56 Z2031 56),Z3306⟩,⟨⟨(R u79 Z555 79),(R Z4165 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u21 Z1449 21),Z2358,Z3570⟩,⟨(R u79 Z776 79),(R u79 Z1595 79),(R u114 Z2583 114),Z3817⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3981,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1031,Z1905,(R u121 Z2944 121)⟩,⟨⟨Z455,Z4066,Z455,Z455⟩,Z1196,(R u106 Z2158 106),Z3337⟩,⟨(R Z615 u92 92),Z1511,Z2385,Z3620⟩,⟨Z819,Z1642,Z2632,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3902,(R u1 Z37 1),(R u1 Z37 1)⟩,Z920,(R u106 Z1756 106),Z2700⟩,⟨⟨Z287,Z4007,Z287,Z287⟩,(R u21 Z1078 21),(R u37 Z1960 37),Z3193⟩,⟨⟨(R u106 Z500 106),Z4099,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u121 Z1271 121),(R Z2222 u123 123),Z3458⟩,⟨(R Z694 u16 16),Z1541,Z2425,Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3924,(R u65 Z71 65),(R u65 Z71 65)⟩,Z956,(R Z1813 u100 100),Z2806⟩,⟨⟨Z336,Z4028,Z336,Z336⟩,Z1128,(R u101 Z2000 101),Z3240⟩,⟨⟨(R u79 Z539 79),Z4140,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1358,Z2329,Z3522⟩,⟨(R u79 Z752 79),(R Z1579 u15 15),Z2479,Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3945,(R u65 Z129 65),(R u65 Z129 65)⟩,Z988,(R u37 Z1879 37),(R u56 Z2869 56)⟩,⟨⟨Z405,Z4049,Z405,Z405⟩,(R u85 Z1167 85),(R (R Z2060 u100 100) u120 120),(R (R Z3316 u120 120) u124 124)⟩,⟨Z562,(R u85 Z1481 85),(R u106 Z2366 106),Z3579⟩,⟨(R u79 Z807 79),(R u79 Z1599 79),(R (R u114 Z2591 114) u122 122),Z3824⟩⟩,⟨⟨⟨Z173,Z3985,Z173,Z173⟩,(R Z1039 u92 92),(R u37 Z1910 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z465,Z4073,Z465,Z465⟩,(R u56 Z1201 56),(R (R u106 Z2167 106) u122 122),Z3378⟩,⟨(R (R Z644 u5 5) u15 15),Z1515,Z2394,Z3641⟩,⟨Z823,(R Z1654 u92 92),(R Z2644 u123 123),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z862 65) 85),Z1659,(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨Z184,Z3990,Z184,Z184⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R u121 Z3143 121)⟩,⟨⟨(R Z484 u42 42),Z4083,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1216,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3417⟩,⟨Z654,Z1525,Z2411,Z3652⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3909,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u114 Z925 114),(R u36 Z1773 36),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z294 u69 69),Z4014,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1102,(R u37 Z1972 37),(R Z3205 u122 122)⟩,⟨⟨(R u106 Z505 106),Z4126,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1288,(R (R Z2274 u100 100) u124 124),Z3501⟩,⟨Z706,Z1546,Z2435,Z3722⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3931,(R u1 Z92 1),(R u1 Z92 1)⟩,Z968,(R u36 Z1825 36),(R u56 Z2815 56)⟩,⟨⟨(R Z349 u69 69),Z4034,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1140 21),(R u56 Z2019 56),(R Z3259 u123 123)⟩,⟨⟨(R u79 Z545 79),Z4153,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1384,Z2344,Z3545⟩,⟨(R u79 Z763 79),(R u79 Z1585 79),Z2486,Z3764⟩⟩,⟨⟨⟨Z149,Z3952,Z149,Z149⟩,(R Z1013 u28 28),(R u101 Z1892 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4056,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1180,(R u121 (R u106 Z2100 106) 121),Z3322⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1493 85),(R u106 Z2372 106),Z3613⟩,⟨(R u79 Z812 79),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z2615 u49 49) u59 59),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,Z883,(R u101 (R u65 Z1698 65) 101),(R u36 Z2657 36)⟩,⟨⟨(R Z193 u100 100),Z3998,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1066 85),(R u101 Z1938 101),Z3158⟩,⟨⟨Z491,Z4089,Z491,Z491⟩,Z1225,Z2201,Z3434⟩,⟨(R Z669 u69 69),Z1532,(R u79 Z2415 79),Z3658⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,Z1785,(R u56 Z2768 56)⟩,⟨⟨Z300,Z4018,Z300,Z300⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R Z3210 u122 122)⟩,⟨⟨Z516,Z4131,Z516,Z516⟩,Z1320,(R u101 Z2310 101),Z3510⟩,⟨Z713,Z1554,(R (R Z2459 u16 16) u64 64),Z3747⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3937 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,Z972,(R (R u36 Z1842 36) u44 44),Z2832⟩,⟨⟨(R Z379 u16 16),Z4040,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u21 Z1144 21),(R u56 (R u36 Z2028 36) 56),Z3293⟩,⟨⟨(R u79 Z550 79),Z4159,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1392 u92 92) u123 123),(R Z2354 u42 42),Z3564⟩,⟨(R u79 Z773 79),(R u79 Z1589 79),(R u114 Z2577 114),Z3791⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z3958 u124 124),(R u36 Z156 36),(R u36 Z156 36)⟩,Z1018,(R u101 Z1898 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z447 65),(R Z4062 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u56 Z1191 56),(R u106 Z2152 106),Z3328⟩,⟨(R Z612 u92 92),Z1503,Z2379,Z3617⟩,⟨Z816,Z1635,Z2626,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3899,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z906 u50 50),(R u36 Z1725 36),(R u36 Z2667 36)⟩,⟨⟨Z284,Z4004,Z284,Z284⟩,(R u85 (R Z1075 u69 69) 85),Z1957,Z3186⟩,⟨⟨Z497,Z4094,Z497,Z497⟩,(R Z1234 u120 120),(R Z2219 u123 123),Z3447⟩,⟨Z691,Z1538,Z2420,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3921,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,Z1810,(R u114 Z2798 114)⟩,⟨⟨Z333,Z4024,Z333,Z333⟩,(R u85 Z1110 85),(R u101 Z1997 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z528,Z4136,Z528,Z528⟩,(R Z1339 u122 122),(R u101 Z2320 101),Z3517⟩,⟨Z721,Z1562,Z2467,Z3754⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3942,(R u65 Z126 65),(R u65 Z126 65)⟩,Z982,(R u37 Z1874 37),Z2852⟩,⟨⟨Z402,Z4045,Z402,Z402⟩,(R u85 Z1158 85),Z2046,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R u79 Z556 79),(R Z4166 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u21 Z1461 21),(R u106 Z2361 106),Z3572⟩,⟨(R u79 Z804 79),(R u79 Z1596 79),(R u114 Z2586 114),Z3820⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3982,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1036 u92 92),(R u37 Z1906 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z459,Z4069,Z459,Z459⟩,(R u56 Z1197 56),(R u106 Z2161 106),Z3339⟩,⟨(R Z616 u92 92),Z1512,Z2387,Z3632⟩,⟨Z820,Z1646,Z2639,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3903,(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,(R u114 (R u106 Z1758 106) 114),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z288,Z4008,Z288,Z288⟩,(R u21 Z1080 21),(R u37 Z1961 37),Z3198⟩,⟨⟨(R u106 Z501 106),Z4100,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u121 Z1274 121),(R u106 Z2250 106),Z3488⟩,⟨(R Z695 u16 16),Z1542,(R u79 Z2426 79),Z3680⟩⟩,⟨⟨⟨Z87,Z3925,Z87,Z87⟩,Z957,(R Z1814 u100 100),(R u56 Z2811 56)⟩,⟨⟨(R u79 Z343 79),Z4029,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1129,Z2009,Z3241⟩,⟨⟨Z541,Z4148,Z541,Z541⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2332,Z3524⟩,⟨(R u79 Z756 79),Z1580,Z2482,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3946,(R u65 Z130 65),(R u65 Z130 65)⟩,Z989,(R u37 (R Z1888 u5 5) 37),(R u56 Z2875 56)⟩,⟨⟨Z406,Z4050,Z406,Z406⟩,(R u85 Z1168 85),(R (R Z2062 u100 100) u120 120),Z3317⟩,⟨Z565,(R u85 Z1482 85),(R u106 Z2367 106),Z3591⟩,⟨(R u79 Z808 79),Z1601,(R (R u114 Z2592 114) u122 122),Z3826⟩⟩,⟨⟨⟨Z175,Z3986,Z175,Z175⟩,(R Z1040 u92 92),(R u37 Z1911 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z470,Z4074,Z470,Z470⟩,(R u56 Z1202 56),(R (R u106 Z2168 106) u122 122),Z3388⟩,⟨(R u79 Z645 79),Z1516,Z2399,Z3644⟩,⟨Z829,(R Z1655 u92 92),(R Z2645 u123 123),Z3873⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
