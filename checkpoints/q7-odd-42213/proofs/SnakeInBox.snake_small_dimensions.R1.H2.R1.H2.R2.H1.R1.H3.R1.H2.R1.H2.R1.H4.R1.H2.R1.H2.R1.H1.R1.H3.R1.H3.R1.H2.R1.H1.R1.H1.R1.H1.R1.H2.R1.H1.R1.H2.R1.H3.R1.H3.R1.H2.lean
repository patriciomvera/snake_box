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
private def s2544196 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 139650057355316) (lf 155655) (lf 155655)) (lf 88858040197222780681601030) (lf 5436448837) (lf 1711436585126035516)) (node (lf 684626317392527492) (lf 16040452263) (lf 120960776290500) (lf 3424537)) (node (lf 10537312389) (lf 12819325083) (lf 69825498701903) (lf 3277149)) (node (lf 8117414157133615939732) (lf 1441187619047702576) (lf 860201) (lf 10201423896))) (node (node (node (lf 2483134469) (lf 12885778496) (lf 2483134469) (lf 2483134469)) (lf 1384489) (lf 15906611405) (lf 210015244501054)) (node (lf 13892722831) (lf 91880723694654925561987088) (lf 972895731106496662) (lf 3424553)) (node (lf 10268893319) (lf 68723570745373) (lf 17114587351) (lf 3342701)) (node (lf 10805813401) (lf 1597507) (lf 13429788191944845393964) (lf 138548935098396))) (node (node (node (lf 2617368583) (lf 123159664394326) (lf 2617368583) (lf 2617368583)) (lf 1417379) (lf 16040714439) (lf 17249050849)) (node (lf 1204243) (lf 12550824083) (lf 14832853203) (lf 3473719)) (node (lf 1261021641035644936) (lf 139100905906333) (lf 9445746397716005191840) (lf 3441023)) (node (lf 8265006124671490523280) (lf 6912860231) (lf 131407143362735) (lf 15033720928))) (node (node (node (lf 2751537159) (lf 16913358972) (lf 2751537159) (lf 2751537159)) (lf 15906218149) (lf 123709085556881) (lf 3514795)) (node (lf 29139004465157) (lf 1396149973036613654) (lf 139103053766813) (lf 3457353)) (node (lf 10537361555) (lf 106115691372719) (lf 1612349146718330918) (lf 126453501706256)) (node (lf 99517145063557) (lf 1477237857080344584) (lf 137454121795762) (lf 123156577386536)))) (node (node (node (node (lf 1335429) (lf 117659958689846) (lf 1335429) (lf 1335429)) (lf 96218610196615) (lf 6241755205) (lf 141304224653533)) (node (lf 9887797121270329483268) (lf 8781505959783715618958) (lf 120960776175764) (lf 3293467)) (node (lf 1237015) (lf 9224227824150620029082) (lf 123710025195735) (lf 3408225)) (node (lf 12819112091) (lf 175926223028272) (lf 1908905) (lf 10469269532))) (node (node (node (lf 9463472261) (lf 14362001475) (lf 9463472261) (lf 9463472261)) (lf 10920940892388331929608) (lf 5436465223) (lf 141304358985919)) (node (lf 10035389090457605750792) (lf 106114751766697) (lf 1777879) (lf 3195179)) (node (lf 118207768879239) (lf 103916399665309) (lf 53332690051153) (lf 3441009)) (node (lf 10805780625) (lf 1630403) (lf 1135037413930401964) (lf 12080021539))) (node (node (node (lf 10134560903) (lf 138552827412566) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 1712209) (lf 3162371)) (node (lf 14161191059) (lf 1387141674136010772) (lf 9224371956933029675162) (lf 3375425)) (node (lf 153933305790472) (lf 9298010295745849426076) (lf 15906709701) (lf 83572547584016)) (node (lf 1351843) (lf 56630687948871) (lf 7315529777) (lf 1335403))) (node (node (lf 22541666230281) (lf 1433647) (lf 123159329734800) (lf 3293453)) (node (lf 99516071190675) (lf 1396149973036613654) (lf 123709890863261) (lf 3195211)) (node (lf 14698111123) (lf 140200686117039) (lf 128108608413863) (lf 85772107743256)) (node (lf 11611185285) (lf 745549) (lf 2097384) (lf 138549740404776)))) (node (node (node (node (lf 1597575) (lf 15772074038) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 100344827939109294114897932) (lf 1153060609606910140)) (node (lf 112710479126669) (lf 4362477615) (lf 188022797295638) (lf 3227941)) (node (lf 47830433718279) (lf 68723839311931) (lf 140202833862863) (lf 3514795)) (node (lf 14966841505) (lf 141300197728433) (lf 1941739) (lf 100066027552796))) (node (node (node (lf 11074117765) (lf 15435874371) (lf 11074117765) (lf 11074117765)) (lf 1044931881915957412) (lf 5302181903) (lf 1153061709118554302)) (node (lf 114909770817679) (lf 864788446912544936) (lf 14564384921) (lf 3244337)) (node (lf 118209782145171) (lf 106115557138589) (lf 193520556818512) (lf 3539313)) (node (lf 15100813457) (lf 5167947781) (lf 7449927727) (lf 12885426211))) (node (node (node (lf 13355835527) (lf 15772418144) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 6510223437) (lf 3252619)) (node (lf 7748434236364146507923) (lf 103915996881045) (lf 68725987057741) (lf 3506497)) (node (lf 119307280490633) (lf 35738356211759) (lf 129757943185604) (lf 92368640737296)) (node (lf 1351717) (lf 127008023044231) (lf 1657385142991847472) (lf 17046683683))) (node (node (lf 79790579942186610048679940) (lf 4228243495) (lf 14698602707) (lf 3490065)) (node (lf 12147925139) (lf 104465886920854) (lf 16980353181) (lf 3342667)) (node (lf 10478164998020038606868) (lf 17114325179) (lf 1071984270166999206) (lf 98966247473176)) (node (lf 30239724216359) (lf 1794253) (lf 17114833147) (lf 12080144436)))) (node (node (node (node (lf 1089541) (lf 13087801408) (lf 1089541) (lf 1089541)) (lf 8486322024707362447522) (lf 14027432077) (lf 2089087)) (node (lf 1216014783430647814) (lf 35737416572945) (lf 119311441748119) (lf 3309863)) (node (lf 10256632912558071889926) (lf 35738221912093) (lf 14967070935) (lf 3457383)) (node (lf 999903581619568790) (lf 1153027620231151776) (lf 1941613) (lf 117658213859356))) (node (node (node (lf 13221798021) (lf 16912449603) (lf 13221798021) (lf 13221798021)) (lf 1044931881915941000) (lf 14966989007) (lf 17249067261)) (node (lf 7674638247921714299016) (lf 12550840499) (lf 15101272217) (lf 3506485)) (node (lf 118209782145159) (lf 139101174472861) (lf 141302345474257) (lf 3391869)) (node (lf 106113677893777) (lf 13758931077) (lf 69826438291503) (lf 1597603))) (node (node (node (lf 7305658333200028598407) (lf 15772467302) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 6510223377) (lf 3350935)) (node (lf 29139004465171) (lf 846776247694688404) (lf 15101305051) (lf 3227973)) (node (lf 972861642219094152) (lf 69823216672815) (lf 129757942939812) (lf 9664225296)) (node (lf 10773132750418740527108) (lf 4765294601) (lf 2056371) (lf 105564391079976))) (node (node (lf 84122371432581) (lf 12819243183) (lf 14161584277) (lf 3277077)) (node (lf 99516071190661) (lf 12819341499) (lf 53332690034775) (lf 3424599)) (node (lf 121506572230797) (lf 17114325167) (lf 1908841) (lf 13087473688)) (node (lf 56627600613383) (lf 1794243) (lf 17114816699) (lf 126455917625396))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105565330604086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 6241787981) (lf 141304224768237)) (node (lf 756683911430455428) (lf 12819226767) (lf 120960776290452) (lf 3473689)) (node (lf 12147990677) (lf 16845889723) (lf 69825364451415) (lf 3211615)) (node (lf 8117414157133615939724) (lf 1441187619047702576) (lf 1908967) (lf 15771828248))) (node (node (node (lf 2483200005) (lf 15772155968) (lf 2483200005) (lf 2483200005)) (lf 10920688686960707141640) (lf 14832738445) (lf 1720444884026638398)) (node (lf 11745222791) (lf 106114751783081) (lf 999917878962077846) (lf 3457321)) (node (lf 12282175639) (lf 106115557187765) (lf 17114587343) (lf 3211631)) (node (lf 10805813393) (lf 565315) (lf 16980484301) (lf 139648446742556))) (node (node (node (lf 4764852231) (lf 126458199326806) (lf 4764852231) (lf 4764852231)) (lf 1532077) (lf 13893165199) (lf 17249050817)) (node (lf 1543675923) (lf 6863008549520194945170) (lf 16846135515) (lf 3506487)) (node (lf 1261021641035644936) (lf 7084401006900703232156) (lf 9445746397715736690848) (lf 3473791)) (node (lf 1335331) (lf 6912925767) (lf 140203773255855) (lf 15435874339))) (node (node (node (lf 22541666164741) (lf 17046683755) (lf 22541666164741) (lf 22541666164741)) (lf 12684992653) (lf 123159329751244) (lf 3547567)) (node (lf 10182728842672787832836) (lf 170428463505446) (lf 15101305037) (lf 3490121)) (node (lf 12550643867) (lf 12953575607) (lf 1612345848116068390) (lf 15771762704)) (node (lf 12148088997) (lf 1477237857751449608) (lf 1024053) (lf 126455112319016)))) (node (node (node (node (lf 1597573) (lf 123157516910646) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 7315497029) (lf 141304224653501)) (node (lf 86321394720901) (lf 1450033) (lf 1761367) (lf 3391773)) (node (lf 30238247673875) (lf 1548349) (lf 140202833862875) (lf 3440993)) (node (lf 10805764239) (lf 175926223011888) (lf 1925227) (lf 10940022812))) (node (node (node (lf 10000343173) (lf 14362894422) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331913224) (lf 6376005711) (lf 141304358887615)) (node (lf 10035389090457605734408) (lf 97318390276241) (lf 14564384921) (lf 3244331)) (node (lf 118209782161559) (lf 139100906021045) (lf 1585320401457348688) (lf 3457393)) (node (lf 12953329817) (lf 1728707) (lf 1957999) (lf 12080930868))) (node (node (node (lf 11208302727) (lf 139652339056726) (lf 11208302727) (lf 11208302727)) (lf 1532067) (lf 6510223439) (lf 3187075)) (node (lf 12013723795) (lf 103915996995749) (lf 1810525) (lf 3408193)) (node (lf 153933305774088) (lf 1564735) (lf 15906709669) (lf 85771570872336)) (node (lf 1368227) (lf 56630687883271) (lf 1657385143260479568) (lf 1925283))) (node (node (lf 1677860873) (lf 3288719399) (lf 1761491) (lf 3211535)) (node (lf 10268876947) (lf 104465887019174) (lf 139103322218653) (lf 3244363)) (node (lf 981886983818403986) (lf 17114341567) (lf 127008828350631) (lf 10200834072)) (node (lf 12148056197) (lf 12175328519692063703106) (lf 2097368) (lf 139649252048936)))) (node (node (node (node (lf 1335443) (lf 138550679928886) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 14027432133) (lf 1153060609606779068)) (node (lf 112711552966797) (lf 35737416605737) (lf 188022327394326) (lf 3309861)) (node (lf 47832447000599) (lf 35738221977645) (lf 15101321423) (lf 3539297)) (node (lf 10403111055) (lf 141300197728417) (lf 1958123) (lf 105563585773596))) (node (node (node (lf 13221601413) (lf 15436636262) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 7449862223) (lf 1153061709118423230)) (node (lf 114909770817673) (lf 797232803100295312) (lf 1843417) (lf 3375413)) (node (lf 12282159239) (lf 139101174472885) (lf 193520556802128) (lf 3252619)) (node (lf 15101075617) (lf 1459208065340948484) (lf 8523735119) (lf 12886237248))) (node (node (node (lf 11208417415) (lf 138553498501216) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 663629) (lf 3260675)) (node (lf 1220629) (lf 103366241173668) (lf 53332555702301) (lf 3522881)) (node (lf 720660063086346376) (lf 69823350956087) (lf 129757943185572) (lf 98965710602256)) (node (lf 29140078370853) (lf 963883583311200390) (lf 1657384043480219696) (lf 17046986878))) (node (node (lf 84122371432583) (lf 7449468967) (lf 14430134419) (lf 3522833)) (node (lf 86321931657349) (lf 855784546461073558) (lf 139103053652125) (lf 3457357)) (node (lf 10478164998020038557708) (lf 12819292335) (lf 1044962122311188646) (lf 100065759117336)) (node (lf 56628003282983) (lf 1695939) (lf 16980599003) (lf 13087703092)))) (node (node (node (node (lf 1409359877) (lf 117660629778496) (lf 1409359877) (lf 1409359877)) (lf 8486285992611741450374) (lf 14832738501) (lf 69826438225983)) (node (lf 9731956871) (lf 4362477609) (lf 119311441649815) (lf 3326247)) (node (lf 10268893331) (lf 68723839311917) (lf 17114587355) (lf 3506535)) (node (lf 999903581619568782) (lf 9445602264933595480224) (lf 8389501005) (lf 123155772080156))) (node (node (node (lf 7231862348606289805445) (lf 16913031292) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 16040730831) (lf 141304359002305)) (node (lf 7674638256168252850316) (lf 12148170899) (lf 1794139) (lf 3522869)) (node (lf 7896026202252887867526) (lf 103915996946589) (lf 141302345474209) (lf 3416479)) (node (lf 123705863938193) (lf 1613957) (lf 110621361574202983892762670) (lf 14362001443))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 663569) (lf 3416479)) (node (lf 15944596496389) (lf 103366241058964) (lf 139103322218715) (lf 3342661)) (node (lf 972865490711134344) (lf 106115691405495) (lf 1892455) (lf 13087408144)) (node (lf 99517413531813) (lf 7046995977) (lf 1859795) (lf 11274838056))) (node (node (lf 92918464454789) (lf 16040468655) (lf 14832836805) (lf 3211543)) (node (lf 10268876933) (lf 12685107379) (lf 69825498701915) (lf 3473751)) (node (lf 103914654638229) (lf 9371810785588751548590) (lf 860263) (lf 117657945423896)) (node (lf 30239724199943) (lf 1925339) (lf 9372081034554964132026) (lf 12080472116))))) (node (node (node (node (node (lf 1106053) (lf 12214362166) (lf 1106053) (lf 1106053)) (lf 88859811120685952352403462) (lf 7315529805) (lf 141304224768221)) (node (lf 756688309476966532) (lf 16040583343) (lf 118761350267028) (lf 3490073)) (node (lf 12147925125) (lf 12550824091) (lf 69825364418639) (lf 3318163)) (node (lf 8117414155484147122316) (lf 175926223028284) (lf 15638257833) (lf 138548666662936))) (node (node (node (lf 4630683653) (lf 138551351017536) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929636) (lf 15906480269) (lf 1720444884026638398)) (node (lf 13892706439) (lf 97318524493969) (lf 999917328870719638) (lf 3506473)) (node (lf 14429659287) (lf 106115557187741) (lf 9371954918371161194702) (lf 3285391)) (node (lf 12953329821) (lf 581699) (lf 16980484269) (lf 11274616867))) (node (node (node (lf 2617434119) (lf 14362173526) (lf 2617434119) (lf 2617434119)) (lf 1433763) (lf 16040845519) (lf 17248821441)) (node (lf 1812127763) (lf 1482805) (lf 14832853147) (lf 3522871)) (node (lf 153933305790484) (lf 9298023808194401697964) (lf 9445746396616225063072) (lf 3506559)) (node (lf 303139) (lf 5839052807) (lf 1076488969238724782) (lf 15436374118))) (node (node (node (lf 1677795333) (lf 17047576702) (lf 1677795333) (lf 1677795333)) (lf 15906349229) (lf 114912791199888) (lf 3383707)) (node (lf 10182836931262867980292) (lf 170428463505430) (lf 16980386013) (lf 3539273)) (node (lf 14698127515) (lf 140200686117047) (lf 13208364209916567142438) (lf 138548129792016)) (node (lf 11342749829) (lf 1477237857751433224) (lf 17248887001) (lf 11275165736)))) (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 7315628109) (lf 141304224522429)) (node (lf 95117487743109) (lf 35737416622121) (lf 52232641372183) (lf 3522845)) (node (lf 47830433718291) (lf 35738222026805) (lf 123710025162959) (lf 3473761)) (node (lf 12819112087) (lf 106115691421873) (lf 893035) (lf 92369446043676))) (node (node (node (lf 11074084997) (lf 15033172035) (lf 11074084997) (lf 11074084997)) (lf 128104447402121) (lf 7449747535) (lf 140204578824383)) (node (lf 97316511015053) (lf 106114751766673) (lf 15101272279) (lf 3309867)) (node (lf 12282159251) (lf 139100906021021) (lf 193520556818524) (lf 3482023)) (node (lf 15100813465) (lf 1859779) (lf 8523735143) (lf 12214255651))) (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 1925307) (lf 663631) (lf 3195139)) (node (lf 14161207443) (lf 103915996995733) (lf 68725987057755) (lf 3440961)) (node (lf 88520954929289) (lf 35738356244535) (lf 15637979301) (lf 9663963152)) (node (lf 1466531) (lf 127008023109831) (lf 1657385143260479536) (lf 16912449571))) (node (node (lf 2751602697) (lf 4228259887) (lf 1794259) (lf 3293455)) (node (lf 99516339626131) (lf 104465887019158) (lf 16980353229) (lf 3260747)) (node (lf 1286173) (lf 12819325111) (lf 131407143297191) (lf 10939990040)) (node (lf 6641602578041397330052) (lf 1695949) (lf 1900760) (lf 100067638165556)))) (node (node (node (node (lf 1597587) (lf 139650191573046) (lf 1597587) (lf 1597587)) (lf 127005875298439) (lf 14832771277) (lf 1139548160517701820)) (node (lf 918828891648401540) (lf 3288703017) (lf 1540282755446259734) (lf 3211559)) (node (lf 47832446984211) (lf 35738221977629) (lf 17114603743) (lf 3359079)) (node (lf 855771900466610318) (lf 869299194305052832) (lf 1925347) (lf 10469531676))) (node (node (node (lf 11074183301) (lf 1925187) (lf 11074183301) (lf 11074183301)) (lf 1044928033423917192) (lf 100949364644900102929432590) (lf 1153061708313116862)) (node (lf 6493974569610265067656) (lf 864788446912544912) (lf 15101272217) (lf 3391797)) (node (lf 14429642887) (lf 106115557073053) (lf 141302345490593) (lf 3449251)) (node (lf 88521223381137) (lf 1679557) (lf 8523735087) (lf 1597475))) (node (node (node (lf 13355901063) (lf 139653010145376) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 6510223437) (lf 3293443)) (node (lf 15944596496403) (lf 103366241173652) (lf 68725987057693) (lf 3547567)) (node (lf 7969714099905612644488) (lf 69823350956079) (lf 127558517031076) (lf 100065222246416)) (node (lf 29139809902597) (lf 1035941177349128326) (lf 2056419) (lf 98967321215016))) (node (node (lf 92918464454791) (lf 4228243471) (lf 14564352197) (lf 3178773)) (node (lf 99516339658901) (lf 4228358203) (lf 9298167940976811278492) (lf 3359055)) (node (lf 88521223397525) (lf 140200551833775) (lf 1071984270166769830) (lf 105563317338136)) (node (lf 30239321546759) (lf 1794255) (lf 16980598971) (lf 117659824472116)))) (node (node (node (node (lf 2483101701) (lf 123158187999296) (lf 2483101701) (lf 2483101701)) (lf 8486322021408760414342) (lf 15906480325) (lf 210015244632158)) (node (lf 113809185431687) (lf 3288670225) (lf 999917878962176198) (lf 3375401)) (node (lf 100615582834835) (lf 68723839311901) (lf 140202699579599) (lf 3539303)) (node (lf 999903581619536014) (lf 1153027620231053472) (lf 8389500973) (lf 126454307012636))) (node (node (node (lf 1105927) (lf 17046683715) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 14027448463) (lf 17249067233)) (node (lf 7674638256168252850312) (lf 12550856883) (lf 6376104027) (lf 3359031)) (node (lf 1253401) (lf 139100905971885) (lf 9445746397716005191888) (lf 3359103)) (node (lf 106113677861009) (lf 1630279) (lf 140203773452495) (lf 14362632278))) (node (node (node (lf 22541666164743) (lf 139653412798566) (lf 22541666164743) (lf 22541666164743)) (lf 12684992677) (lf 6510223377) (lf 3449251)) (node (lf 29139004497941) (lf 1499191) (lf 16980353243) (lf 3375433)) (node (lf 972865490711117960) (lf 12953575611) (lf 61029808136231) (lf 117657408552976)) (node (lf 95119098552453) (lf 1477237857751449668) (lf 1859763) (lf 13087604776))) (node (node (lf 92919001325701) (lf 12819226791) (lf 14832836757) (lf 3375385)) (node (lf 12147957909) (lf 12685107355) (lf 53332690001999) (lf 3490135)) (node (lf 6936696433977169445004) (lf 1581121) (lf 7047274537) (lf 123155503644696)) (node (lf 56628540203047) (lf 1053962173398220994) (lf 2072701) (lf 15772057652))))) (node (node (node (node (node (lf 1204357) (lf 13087719478) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 5436448781) (lf 139105067049149)) (node (lf 9887652997286160605188) (lf 16040452239) (lf 120960373522580) (lf 3522841)) (node (lf 6641530511650192507012) (lf 16845856923) (lf 12913153249393756520526) (lf 3375457)) (node (lf 8117414157133615890572) (lf 1441187619047702576) (lf 15638257833) (lf 139648178307096))) (node (node (node (lf 4630814725) (lf 139650862661696) (lf 4630814725) (lf 4630814725)) (lf 10920940888539839889416) (lf 1695823) (lf 141304358985967)) (node (lf 13892968591) (lf 106114751783057) (lf 15101272279) (lf 3522857)) (node (lf 100615582834823) (lf 139101174472891) (lf 1843297) (lf 3375473)) (node (lf 15100813469) (lf 1614019) (lf 15906480301) (lf 11275624488))) (node (node (node (lf 4765048839) (lf 15772336214) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 16040714383) (lf 1157564759124213952)) (node (lf 10134659219) (lf 33538661720085) (lf 14967070875) (lf 3350935)) (node (lf 1261021641035644936) (lf 9298023808194401632412) (lf 1892579) (lf 3539327)) (node (lf 319523) (lf 6912794631) (lf 1144045712696787118) (lf 1925155))) (node (node (node (lf 2751537157) (lf 139654889193596) (lf 2751537157) (lf 2751537157)) (lf 15906218125) (lf 123159329751184) (lf 3211529)) (node (lf 86321931657363) (lf 170427993604118) (lf 15101304989) (lf 3162443)) (node (lf 12550627475) (lf 12953575599) (lf 131407277777095) (lf 139647641436176)) (node (lf 12148121765) (lf 647245) (lf 17181769944) (lf 15771959336)))) (node (node (node (node (lf 1335431) (lf 12214689846) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 7315496973) (lf 1153060609606910172)) (node (lf 95118293082253) (lf 3288719401) (lf 188022797295686) (lf 3178789)) (node (lf 30238247673863) (lf 35738222026781) (lf 15101321431) (lf 3490145)) (node (lf 14966595735) (lf 141300197744829) (lf 909419) (lf 98966515908636))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 6375989319) (lf 1153061709118554334)) (node (lf 114908697059465) (lf 106114751733905) (lf 123709622509721) (lf 3326251)) (node (lf 14429642899) (lf 106115557138605) (lf 1585320401457348688) (lf 3506545)) (node (lf 12953329809) (lf 1613893) (lf 7449927759) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 15033262176) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430754) (lf 6510223439) (lf 3227907)) (node (lf 12013756563) (lf 99517816152213) (lf 53332555816989) (lf 3473729)) (node (lf 119307280507017) (lf 69823350956091) (lf 15906414757) (lf 10939924496)) (node (lf 1859747) (lf 118211393151111) (lf 1657385143260282928) (lf 16912769148))) (node (node (lf 2751668233) (lf 7449485359) (lf 1728659) (lf 3457297)) (node (lf 10537312403) (lf 100617260679318) (lf 14832738461) (lf 3293515)) (node (lf 10478020865789331144716) (lf 140200551866551) (lf 1071984270166999238) (lf 92369177608216)) (node (lf 1368103) (lf 1679555) (lf 17181769944) (lf 105565196386356)))) (node (node (node (node (lf 873787397950718084) (lf 12885450816) (lf 873787397950718084) (lf 873787397950718084)) (lf 6715398561535624495238) (lf 15906513101) (lf 1153060608667254972)) (node (lf 918828892453707908) (lf 4362477613) (lf 119311441748167) (lf 3227943)) (node (lf 47832446984199) (lf 68723839311925) (lf 140202699612375) (lf 3424615)) (node (lf 999887088542466190) (lf 1153027620231151792) (lf 2056427) (lf 13087506460))) (node (node (node (lf 13221666949) (lf 1925315) (lf 13221666949) (lf 13221666949)) (lf 1044931881915957384) (lf 14027448519) (lf 1148555359906676926)) (node (lf 7674566190327676371080) (lf 12282405043) (lf 1777817) (lf 3473717)) (node (lf 14429905047) (lf 139101174472877) (lf 123709890961617) (lf 3219847)) (node (lf 123705863938201) (lf 13758931077) (lf 69826438291535) (lf 1335363))) (node (node (node (lf 13356032135) (lf 15435915366) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 794705) (lf 3326211)) (node (lf 29138736029715) (lf 99517749035156) (lf 12839492372788972978204) (lf 3178821)) (node (lf 972865490711134356) (lf 69823216705591) (lf 129757540286628) (lf 105562780467216)) (node (lf 10773096719422698307588) (lf 5436399685) (lf 2056403) (lf 100066832859176))) (node (node (lf 92919001325703) (lf 11879702695) (lf 14564352149) (lf 3227925)) (node (lf 10537345173) (lf 4228341787) (lf 1826911) (lf 3359063)) (node (lf 121506840682651) (lf 17114325175) (lf 1071983720075411622) (lf 10201096216)) (node (lf 56628540153895) (lf 1925327) (lf 17114816731) (lf 123157382692916)))) (node (node (node (node (lf 4630585349) (lf 126456722931776) (lf 4630585349) (lf 4630585349)) (lf 8486322024707295297670) (lf 13758931085) (lf 210015244632126)) (node (lf 11745239183) (lf 4362477585) (lf 999917878962176150) (lf 3408169)) (node (lf 118207768879251) (lf 68723570810909) (lf 14967038159) (lf 3309933)) (node (lf 999903581216882830) (lf 1153027620096835744) (lf 7315497005) (lf 15771861020))) (node (node (node (lf 2617319431) (lf 17047249022) (lf 2617319431) (lf 2617319431)) (lf 1433773) (lf 14966972615) (lf 17249067201)) (node (lf 7674638256168252833928) (lf 12282388627) (lf 14967087323) (lf 3424567)) (node (lf 13745439023113) (lf 139100905971869) (lf 8302034753247350751392) (lf 3383707)) (node (lf 123708011454617) (lf 5839118407) (lf 140203773452463) (lf 15033172003))) (node (node (node (lf 1677795335) (lf 16912449643) (lf 1677795335) (lf 1677795335)) (lf 11611185293) (lf 123709085573265) (lf 3482023)) (node (lf 29138736029701) (lf 34638307581975) (lf 14832853149) (lf 3424585)) (node (lf 1270064576834265106) (lf 140200686117051) (lf 1612349146718330950) (lf 123154966773776)) (node (lf 11611218085) (lf 1477224662940811272) (lf 1728691) (lf 117659019165736))) (node (node (lf 92919001391241) (lf 11745419407) (lf 14564237461) (lf 3408153)) (node (lf 99516339626117) (lf 16845873339) (lf 69825498701911) (lf 3539287)) (node (lf 8117288054694580748428) (lf 35738356260913) (lf 7047274537) (lf 126454038577176)) (node (lf 56628540137479) (lf 1679437) (lf 68726792364093) (lf 138550545711156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c2a434c3c3091d 0xbb2435c6810e6a 0x78416d486d856e 0xda4127486f81fe) (w 0x1bdc24a435f86be 0x21c60a4867d0cca 0x1272439c41f0129 0x1cfc37b48758a3a)) (q (w 0x158a43cc6dd10ef 0x197e37d865f0e32 0x19f443dc73f0d79 0x21fe0a282e510fb) (w 0xb8a440c73b0e71 0x8f4441c35903e2 0x194434786ab03ae 0xc324864f0c96))) (q (q (w 0x221e2ee8570910b 0x187a444c1130289 0x21dc33e488b8b5a 0x1882447c491111b) (w 0x224637c865d0e82 0x120c01b80ef002d 0x175c24148938902 0x183a44bc60f112b)) (q (w 0x49424f48998be2 0x227639f873c9137 0x227e08d8121002d 0x2262450c8910921) (w 0x1ffc40088a38c72 0x190c320881c914b 0x214c3228824914f 0x6b40ad48a9914e)))) (q (q (q (w 0xd741b3824e9157 0xd9e0d5815a86bb 0x184a345c73b0d15 0x120a456c5f10c76) (w 0x1cec36548af81fa 0x18fc31c88249163 0x219c32188269167 0x1cdc37448b59166)) (q (w 0x22e62f88612916f 0x1c1a45dc3331159 0x22fe39e88bd8e7e 0x18e42f348c18a62) (w 0x11ac290849e9187 0xddc17848c59002 0x23261bb82ec918f 0x123c465c8bd0ded))) (q (q (w 0x233e1078572919b 0x1b44468c7110e1d 0xe1c46ac53111a7 0x209c464880291af) (w 0x236e287849e91b3 0x232246ec5f10c21 0xd4c31048df856e 0x238e39f86c891c3)) (q (w 0x1b2208cc67b0231 0xe24171867b90f6 0x239e0ed824e91cb 0x93a474c0fd0f1d) (w 0x6840cb48eb8552 0x23be07e87d491db 0x1c54478c73f0e4d 0x23d607e87fe91e7))))) (q (q (q (q (w 0x8e247bc0fd1001 0x1c1c29848f983c6 0x1ab438286ee91f7 0xb5247ec23d07d6) (w 0x240607888ff8576 0x123a481c0f1002d 0x196435744318862 0x11ac24146af847a)) (q (w 0x241e2fa824e920b 0x226a484c34b0711 0x3dc474489b8a42 0x242e278848291d3) (w 0x243626f84ef07f9 0xe22487c2b705a9 0x1ad2488c53111a6 0x81c17849138e76))) (q (q (w 0xdbe1b7824e922b 0x17a2471c8e30e79 0x177c25049178c72 0x7240e582349233) (w 0x247639f87149237 0x132248fc5df05dd 0x1ab411e49218be6 0x23c6478873c8d5b)) (q (w 0x672491c211046d 0x238c445492586ee 0x199437b8490924f 0x14c4495c7071253) (w 0x24be07a815c925b 0x4943de882b113d 0x73417787ae913f 0x47400b49318396)))) (q (q (q (w 0x13fc4964933824e 0x20fc4998814925b 0x24d633d83849267 0x240a449c90d1125) (w 0x190c40d4903820a 0x243618f83151092 0xb8249bc3bb0909 0x105c2a842e18cf6)) (q (w 0x1e1249cc4630826 0xd4c472493b8bc6 0x24f61da848091cb 0xb8a49fc35305c5) (w 0x1ce24a0c353126a 0x1cec34f47399162 0x1cd4366469f8d6a 0x10742d4473b8d42))) (q (q (w 0x10fc26385249163 0x120a0cac19d032a 0x1dc2263c5e10c0a 0x18dc3c349438bc6) (w 0xb8c247834b09fe 0x224a4a2c6bd0dee 0x72c1d483d308d6 0xebc1ee489380ae)) (q (w 0x198437e848e928f 0xd4c27f82e30d86 0x252e18e838a9293 0x1d044a6c7350df1) (w 0x17b24a8c48f129f 0x1bdc24749538ad2 0x1cd436f49558cca 0xf8c4acc70b12af)))))) (q (q (q (q (q (w 0x18ba4aec53112b7 0x1cd435f495f8be2 0x1d224b0c7410d7f 0x255447d496380da) (w 0x259e22b88fa92cb 0x1b9c32586d70765 0x9842d446e787d6 0x8e24b4c5510aaa)) (q (w 0x25ae2d4825b04c2 0x33c0b385fb0bc1 0x1884084834b033e 0x199437b873d092a) (w 0x11d41dd801712ce 0x72c3ba864312d2 0x17a41fa83ed0f06 0xea41e98443087e))) (q (q (w 0x15a41de80570ad6 0x12a43bd84ff0c32 0x11fc16d416792a6 0x78c2a985550c16) (w 0x25b619e824e8e7b 0xef410789490ee5 0x1cd4350496f83de 0x8944b8c7290d43)) (q (w 0x15542cc81d10ba6 0xcac4b649738aa2 0x15a40f789728657 0x25b63b7829b0ad6) (w 0xebc1ee89550db9 0x25bc3b7858112da 0x13fc1de845702ce 0x59e4a984a90ef6)))) (q (q (q (w 0xbb24aac8d10a61 0x25b615f85e10c52 0xb5a45ec8bd0d79 0x1af417348e791ce) (w 0xeec4b4496f8cca 0x25b6096896c92e7 0x25ac2a981e31285 0xf7c2c0805b0ede)) (q (w 0xebc3c286dd07ba 0x25124b5c78312d2 0x1e0c0ef824f0bf2 0x99416d8942928b) (w 0x82c4a285530b52 0x1e0c3c281ef0396 0x250e22b896b0cca 0x19840e886a50449))) (q (q (w 0xf742d486e30aa6 0x85c2c0829b047e 0x25b43b989430ede 0xebc23f8475002e) (w 0xef41d4896912e6 0x15a402b81ef0396 0x115c3c1856b0ada 0x251615b82d69287)) (q (w 0x18e431f89430ee9 0x10fc2f481670f0e 0x12a43bd83d307da 0x15a402b83a912a6) (w 0x250e27f848e82cf 0x13860b284e10991 0xb4a4b5c2b9049d 0xd04127496d83ce))))) (q (q (q (q (w 0x78c2a9432d865a 0x25d645f86208683 0x6740cb830106f5 0x195e32c865692ef) (w 0x8e42aa825b1161 0x93a32cc1e30aa6 0xb5c16a836d04ba 0x5a458c2b710da)) (q (w 0xaf42f0497981da 0x25f638886fc92f7 0x93a47fc0ed11fd 0x7442aa497f857a) (w 0x260e2b485e89303 0xe124c2c4570a61 0x2626296898791a6 0x14ca466c8cd0a59))) (q (q (w 0x232c296498b88ae 0x263e25485e6931b 0x1b0c33086fd0925 0x68c05e499185d2) (w 0x198436182e69327 0x265624a86fd8dfa 0x25724cbc5f9049d 0x266622b806f0b02)) (q (w 0x44c4ca499b877a 0x266e27f899a932b 0x25924cec4ff1329 0xa2c1c5496588ae) (w 0x268638886e2933f 0x8a41f189a38d4a 0xa6c2c08457134b 0x26a64ca8802934f)))) (q (q (q (w 0x1a1a4d5c31d1281 0x26b60a586878cc6 0xe7c1ce833506b9 0x4240a449af834a) (w 0x26ce22e85309363 0x193e328864f0005 0x194613e8277072d 0xbb24dac1630331)) (q (w 0x26de0e5821312fe 0x1a9a4dcc2b705a5 0x198c36246a78cc6 0x26ee15d80168d8b) (w 0x93a437c2d510de 0x16041f149bd8416 0x270603789bf88ae 0x26ea35dc6630d75))) (q (q (w 0x270e16d82d503d6 0x14ca4e2c1e71371 0x269c3f749c792b2 0x115c1ee49c980de) (w 0x1aae355823c9397 0xfaa4e6c06f07c1 0xc8c12746eb8dd6 0xcec194824e939f)) (q (w 0x26ea437c86f0653 0x26ee16d82d503c2 0x165c2ec82ff11cd 0x1cae396872a91cf) (w 0x14cc2e989d18e1a 0x115c4e389be93a7 0x146c0b284c8938f 0x1bc4d344c98bee))))))) (q (q (q (q (q (q (w 0x174c331873093ab 0xd416a46638da6 0x216016808493af 0x75a4ecc25d05a9) (w 0xc324864b0d1e 0x277632185e893b7 0x277e33286bd127d 0x1a0c370c72d0dc1)) (q (w 0x33e06782c293c3 0x1c1a4f1c9e10295 0xb9a4f2c53113be 0x27543eb49e78212) (w 0x1b341c449e99006 0x1bc035875093d7 0x1bc4f189be93db 0x52c435853293df))) (q (q (w 0x27ce2d2855293e3 0x522442c1d51109 0xa43ec2e910fa 0x124a324c64b0c92) (w 0x1bf6089864b8dfa 0x26e416a803512f1 0x1a8a4bcc2b70652 0x27d634186a38e5a)) (q (w 0x44c444888d0925 0x265e2cb899693ef 0x25e60e5821312f1 0x21be0e5886f042d) (w 0x1a024fcc11305cd 0x27f636689fb8e6a 0x34c0a249ff828a 0x16c4d84a018212)))) (q (q (q (w 0x13fc4c689429363 0x28162f886309407 0x26a640d84ff1351 0x37c503c0650295) (w 0xd5c14a88849413 0x8a4113810b021e 0x1af435282e705c6 0x1b7437186650cc2)) (q (w 0x212c0378581137e 0x21143ef88090fea 0x250a442c8290f76 0x14c438386650dee) (w 0x28361de89429417 0x68c4bb89b10179 0x19943cc875d0cfa 0x1af4486828b053e))) (q (q (w 0xb8c4a088e50416 0x110c21b8353110a 0x206c1e987f51012 0x15c0f783bd0752) (w 0x120a442c4ff09ee 0x51429980d30996 0xff2486c67d0e0e 0x13744a0c2c3049a)) (q (w 0x131c241841b0196 0x25042f044c7890a 0x120430284ed09ba 0x131c0638017006e) (w 0xf34254846b093e 0x15ac02b81cb0752 0x18e43218885098f 0x11ac24f460589ee))))) (q (q (q (q (w 0x206c4ea87de910b 0x83c4a984a91283 0x7bc1de84ff0c0a 0x115c50546058c86) (w 0x61a4d8c3bd12ef 0x2502507c08f0346 0x7bc1de84a91362 0x59c4c186050c86)) (q (w 0x26c62b485ed041e 0x20444118949108d 0xef44bb88089423 0x25dc22b89e492ef) (w 0x26c44a984a91352 0x59c0f783bd0c0a 0x276a302c9830c86 0x74085810f052e))) (q (q (w 0xb240a2814b0716 0x198435a86810da2 0x1c2c387865b0cba 0x115c4ea85310e12) (w 0x1e8c00ec0dd062a 0x212c1e684a91126 0x1f440f783bd132a 0x212a32dc865107a)) (q (w 0x196c27b84c70dfa 0x20040f783bd102a 0x17f430288b50c72 0x1faa263c1671306) (w 0x131c107865b93aa 0x7bc1de8605116a 0x260c31c85fd02ce 0x82c19589ba898f)))) (q (q (q (w 0x219432d86058396 0x17f40f783bd116a 0x72c02b89030c72 0x13741fe465b8752) (w 0x11ac24284830836 0x19861d483d30952 0x19841e6899b1281 0x240c32181ef077a)) (q (w 0x196c1d481cb00ae 0x8840b38983098e 0x1a044ea88228d03 0x190c0b381ef077a) (w 0x13fc50546819306 0x198422b83cd1282 0x240c0f783bd0fce 0x19861d481cb00ae))) (q (q (w 0x18142f684a91421 0x196c3408661041e 0x260c32184c71206 0x7bc0e583bd0752) (w 0x131e0b3856900ae 0xaec243802f002d 0x96416b82390bbe 0x181648189bb03b6)) (q (w 0x17840f0846f002d 0x18144b5890305ae 0xfd41fb886f09ea 0x239c25483d307da) (w 0x83c10589bb0bda 0x15c481856b0ad2 0x1faa302c3a90396 0xbfc17c86371406)))))) (q (q (q (q (q (w 0x1e3412e84d5049e 0xadc4bc894505aa 0x72c1de83a9042e 0x196e3f3856d00ae) (w 0x178423781eb002d 0x1d42340c3a90cc3 0x19f40a4806b1326 0x124c08986f70cca)) (q (w 0x1a042fd863f068e 0x240c1de82d7010a 0x1f5c08987e70752 0x1f641c9819c8d6b) (w 0x1be432e874111c2 0x4ec3f584ff092a 0x1ad42ec82bb0c6e 0x10dc22183f5077a))) (q (q (w 0x44c1d483d3087e 0x14b232ec7df0fae 0x132c4c646b58e0e 0xe427f8487092a) (w 0xaec31b80170fd6 0xb5416d85d90bbe 0x84c3eb81130cba 0x8fc123827d04ee)) (q (w 0x1f7c1e9843f0cb6 0x15a41de85ed0952 0x240c0b3856b0ada 0x260c1d481cb00ae) (w 0x131c29386050fd2 0x19761dd85548cb7 0x240c16b82bb002e 0xb2c34046f98752)))) (q (q (q (w 0x15c2b4856b0df2 0x1bdc24946818396 0x1be603781488def 0x44c37b86650cfa) (w 0x1a042fd863f1282 0x15a40f783bd0bd2 0x149c263860502ce 0xf4c1fa82470cb6)) (q (w 0x1a0602b82490752 0x27a431f899b1029 0x1a044c18809077a 0x131c302816703de) (w 0x196e109865b0a4e 0x196c340c4a90bd9 0x240c4e1465b8ad2 0x15c1d4865b0396))) (q (q (w 0x21be4fe81488cb7 0xbfc33048e78716 0x12a41e983f7049e 0x25142f682d504ba) (w 0x181432d8217056e 0x72c29383a91206 0x131c2b5856900ae 0x7bc1de89d48cb7)) (q (w 0x240e1bb86368cc3 0x204a4a0c4f7093d 0x15a4340496b8bc6 0x21244ce881292ef) (w 0x26360b0818092f3 0x15c4c9c3a907a5 0x25dc2f18978932b 0x131c0b381ef077a))))) (q (q (q (q (w 0x25e604780ba92ef 0x224e4ca84a91125 0x25024cac4c712d5 0x1c1c48685310212) (w 0x279c24f490d88d6 0x7433284f70d7a 0x224c22b87a1121a 0xef41e684a908d6)) (q (w 0x1f34430816703de 0x212200ec4c71072 0xef42f1801d0dfa 0x2654263816703de) (w 0x19962f18824803b 0x22d200ec4c7003a 0x741be86fd8bc6 0x232c298401d92ee))) (q (q (w 0x243627f8893892a 0x26624a0c9e10291 0x12a4424897789fe 0x178c45a87e90bda) (w 0x131c0b38569077a 0x121a4cac01d041e 0xeec24449998776 0x59c33089949337)) (q (w 0x131c00e820f0fd2 0x13fc3f546618bc6 0xafc2f0499d8fbe 0x58406849a988de) (w 0x1f524ddc0ef1363 0x7bc1be86611392 0x198632d8167077a 0x1f5431f89771001)))) (q (q (q (w 0x19844ca87f50fde 0xf3432d8167077a 0x200422b890c8cc3 0x1fd43f681130c7e) (w 0x25de1b88636921b 0x2dc0478997049e 0x14cc26a878f0346 0x16c035875308ae)) (q (w 0x1fbc4a481491002 0x1cfc33e8707121a 0x1ffc3f681130dee 0x83c105801d0fea) (w 0xef40e581ef0cc2 0x196c26381670ada 0x110c21b843f07ee 0x762b485e9079a))) (q (q (w 0x34c0b3c9ad0e25 0xea434083d2898f 0x7602b8569003a 0x15a42b6c4b70bd9) (w 0x224a00ec01d0cb7 0x12c42f6466188ae 0x243639f869c8def 0x11bc48546bd8d7a)) (q (w 0xc1c18285e0932b 0xfac45b8702860f 0x22de17e83448e07 0xe1a4bbc5f912ed) (w 0x1b441c54387853e 0x14cc387c70f0e22 0x270e14c838a935b 0xd1a4e4c32f139d)))))))) (q (q (q (q (q (q (q (w 0x7ac16b49cf84ba 0x276e25b85e693ab 0xe224f2c5e30fed 0x178c43342e185c2) (w 0x21544f4c64113cf 0x282e20e85529407 0x268c1f04a118aaa 0x215425989529427)) (q (w 0x25c41144953803a 0x15ac2b48968942b 0xebc1f6863910a2 0x1a9438886e307c2) (w 0x207414d806f0452 0x196c3be85810c7e 0x18f400e81ef077a 0x254a50bc98312a6))) (q (q (w 0x27fc1c54a1986ee 0x18e42f1885293ff 0x744c189530c7a 0x17b424d83d29437) (w 0x286450d87f710da 0x18f42b480570752 0x285c00e898312a6 0x21421280b887a7)) (q (w 0x285e4b485550aa2 0x1d7a50cc46b0909 0xebc224845b142e 0x1c4437183e107c6) (w 0x1bc2c082290d4a 0x21442b58569077a 0x9dc32d877d0536 0x20741e9821704fe)))) (q (q (q (w 0x8840f786390c7e 0x254c31e80570396 0x18121e9c01d1306 0x18f41e987e10c72) (w 0x279400e898312a6 0x254c31e863910a6 0xbb21e9c01d1306 0x27d40a5456b8246)) (q (w 0x181603785810452 0x160432dc06f0451 0x27244e2824e92a7 0xe6415389c89307) (w 0x12b42f549e5873a 0x286e04f80bc942f 0x174250ec5ad0c39 0x1d0250fc61d11e2))) (q (q (w 0x253c3124a218e6a 0x288e25985ea8c4b 0x28962c185470ae5 0xaca513c5bf049d) (w 0xe741cc827b04b2 0x28a63228a168567 0x26e2515c50d0939 0x1c6a4ebc2b713ae)) (q (w 0x160c2f44a2d8e22 0x93a518c645145f 0x1b8a19ac325066a 0x42446c46e3945a) (w 0xf8c4f0814291b3 0xd6c1b089828287 0x15c177498385d6 0x11042e349e180aa))))) (q (q (q (q (w 0x1734479855e945b 0x28d62a385709467 0x86a51bc7350e51 0x177c48f82ed04fa) (w 0xd6428188fc9473 0x10ac202859d06ae 0x17442e6861f0c3a 0x1cfc39a87270e82)) (q (w 0x7dc2b287150e2e 0x1c9c2e84a3b8b5a 0x28fe025815a947b 0x3e40ae802d05ad) (w 0x290e2a682d69483 0x1c62510ca210e2d 0x4ac49847198e5a 0x1c564868714948b))) (q (q (w 0x55a486c54d0909 0x17b2523c15b0056 0xbe44e74a498b06 0x1b7a4e7c2d705aa) (w 0xf942e986df946e 0xe7251bc06d08b6 0x27241ae8a4b84ee 0xab41ae4a4d865e)) (q (w 0xa22527c399073e 0x29341ae82a7013e 0x2936527832f1392 0x29460f783bd0ae5) (w 0xc22529c35b049d 0xd94175430982c6 0x2216253888494ab 0x121252bc04d0ae5)))) (q (q (q (w 0x17741694a5981fa 0x29762ee82d694b7 0xa52fc27b0c61 0x292c17546578cae) (w 0xa743b34a4b86c2 0x298e1e1856494c3 0x2f2532c09f0339 0xdd41b74a678136)) (q (w 0x29a6123834686df 0xbaa535c5ab0c61 0xdd43188a6d8502 0x9f417743758be2) (w 0x188a537c2b710da 0x1b7c1f14a7191c6 0x29ce22d85ad0ba2 0xbc24ecc9d905ad))) (q (q (w 0x173253ac1ef0696 0x14d40ad4a778b5a 0x29e607c89d48a6b 0x1b4a53dc53b02b9) (w 0xd2c17546d38daa 0xbc413f819c94fb 0x9dc1784a7f86e6 0x95e12b82b09503)) (q (w 0x1d22458ca6f1161 0xdd41954a83853a 0x19142f54a85856e 0x2a2602982ea950f) (w 0x1d2238bc7350e2d 0x1394241473588b6 0xcdc193824e9517 0x2a3413d8a04951b)))))) (q (q (q (q (q (w 0x2a462ec8630951f 0x2a061b08a810739 0x1d5a549c02f0909 0x48c0ab4a95853a) (w 0x2a662a4860e952f 0x2a6e42d831d0f39 0x232254ec6d30711 0x2a8615b8a9f8246)) (q (w 0x265c12783710c65 0x21ce01988729547 0x86210ec1cb0439 0x73416142198396) (w 0x17ee2cb85fa8587 0xf522e2c5930b89 0x72c10b43d58752 0x87e0e5821e842f))) (q (q (w 0x171a10dc1cb0435 0x16442d445c78b26 0x7b60e481ec8b53 0x28b2067c305019d) (w 0x16342d043058b26 0x8060e382008b43 0x80a102c1c70409 0xe8c1d94203838e)) (q (w 0x16ee2c785ba8767 0x7620ebc1c503ad 0x1f4c49941d9838a 0x236608988d89267) (w 0x10c2516c1af149d 0xa7451b44318a0a 0xe461c88a8e946f 0x29ca526c1af1499)))) (q (q (q (w 0x15f451d4a4f8af6 0x195632a80029477 0xa326c64d0005 0x1aa411e40038ca6) (w 0x194e37483ea847b 0xfaa354c6ed07d5 0x1bc41f546e98dde 0x1046379841087d7)) (q (w 0x10d639f86f50869 0x1042337c72d0cdd 0x1c4433844118e5a 0x1a1638886848ce3) (w 0x19ca346c6d50d19 0x1cdc32646738daa 0x8f639b823c8c9b 0x19da329c7370ca5))) (q (q (w 0x1ccc34846778e66 0x1a5e39986968d23 0xa36ac7330db1 0x1c9435440038e4a) (w 0x19a638286688d53 0x1a22336c7050cd9 0x1c1432a46898e0a 0x1b6638286e88cab)) (q (w 0x5a34dc6c70d35 0xfcc00b46c7906e 0xeae1d5801687e7 0x5a1d3c3a7002d) (w 0xe8400b46e98f6a 0xea61d480168743 0x5a1d6c3ad002d 0xfe400b43ef87de))))) (q (q (q (q (w 0x1bb63ee801687f3 0x5a377c819002d 0x20fc00b46f19076 0x1bd641580168de7) (w 0x5a382c807002d 0x1de400b47119066 0x1cb641780168e4b 0x5a399c7f3002d)) (q (w 0x1e5c00b47378eb6 0x5600a83fc802f 0xff239fc7b907f9 0x441fe400b8016) (w 0xff63e5873e8023 0x33a363c7cb0d8d 0x70c37440cf839a 0xe863db83a08dd3))) (q (q (w 0x1bb21d6c1cf0759 0x1ecc37746ed8f4e 0x1bc63e786f08ddf 0x1bd2379c7d30de5) (w 0x1ebc38246f58f7a 0x1c463e287108e0b 0x1cb2392c76d0e49 0x1eac399472d8f82)) (q (w 0x1cde3a787368e67 0xbc200bc78b002d 0x160451b473f936e 0xe361c683908e9f) (w 0x1e821c8c5890cb1 0xe9a32cc315062e 0xb923adc127023a 0x1e5e3a387798d8a)))) (q (q (q (w 0xb523dac2650c25 0x17642fc89d9068e 0x78c15d82d68f73 0x1f761b782ec8f97) (w 0x1fe23f9c3c30ff1 0x78416b48078b5a 0xc5c18e878e9033 0x20be23783a69057)) (q (w 0x174a419c489115e 0x1a422e822b12e2 0x13c430b4837853a 0xe341b4839c9077) (w 0xab4529438d951a 0x20fe1cf8399054e 0x187a1c6c38d0731 0x42425049b78b56))) (q (q (w 0x294e22b83e4946f 0x241a539c4f70949 0x241e30b861304b6 0x18ca547c4a90bd5) (w 0x16ac2e64aa58be2 0xab4153824e954f 0x2aa6085864e855b 0xfaa555c4fb0c41)) (q (w 0x1852227c44f08aa 0x175c2504aad8bb2 0x2ac606d814a955f 0x8a2184c2b90611) (w 0x14c216fc14905be 0xe2a30dc5d10c36 0x163c2e64ab38536 0x7141124ab58b1a))))))) (q (q (q (q (q (q (w 0x11c42704ab7838e 0x1cc2270c5f30a32 0x4bc0684ab98d0e 0x3b40b082bb08e6) (w 0x1a9c34382de81db 0x1c4c398861a85bf 0x1d540dc87908c37 0x1b6438f85a09577)) (q (w 0x2af608582e48e3f 0x4dc55fc36305d9 0x13ec2964ac1856e 0xd8c1b588149587) (w 0x2b1e13d8256958b 0x2b0a001c0030cf1 0x68c3c94679899e 0x7dc2b14ac38eae))) (q (q (w 0x2b2e08184829593 0x1952566c4210c25 0x543774acf81aa 0xb9a568c00b0022) (w 0x443794ad383ea 0x2a9256ac8650016 0x16642e54ad78c76 0x2b6e04780b495b3)) (q (w 0x172a56ec4550a65 0x2aa256fc58d0b1e 0x17242994aa9821e 0x9b4137861e8b93) (w 0x2b8631d88dc84df 0x89a571c3771549 0x392572c1c7038a 0x10cc2af40038006)))) (q (q (q (w 0x1bc113442f885e 0x2ba622586ea95cf 0x193c38080d509ad 0x184a26bc6eb0d52) (w 0x1872354c2d90bb2 0x1bc1f147018b1e 0x2bb6061800295d7 0x89a577c039074d)) (q (w 0x4143784af18046 0x1a0c351822895e7 0x52c4fa822a95eb 0x2bbe0e48aee95ef) (w 0x2b4257cc13705e5 0x14043104ad19046 0x121420d84f495f7 0x2bfe435814895fb))) (q (q (w 0x2c0614682930d59 0x5400580110de9 0x25641f24b03908e 0x8a2583c531160b) (w 0xe12584c3890e76 0x256c2994b0b8da6 0x2c360f7822692b7 0x2c3e4fd86cd0709)) (q (w 0xe22588c9fd0295 0x21ec1724a7194e2 0x1a0c37083e49627 0x2c5e1b58634962b) (w 0x2c661988103121d 0x187258dc1f7044d 0xef42514b1d8b56 0x2c864fa8226963f))))) (q (q (q (q (w 0x1c72591c3af07c1 0x13ec36c4b258d8a 0x13ec3754b278a02 0x5456a4b298a02) (w 0x12a42414ad590ca 0xef451b4b2b88d6 0x2cb631c88dc946f 0x8a4597c9f50291)) (q (w 0x1b4c16f83889663 0xa6c29887131667 0x2cde21b8462966b 0x29344f282851391) (w 0x14b24f2c1af145a 0x18bc4324a4d89aa 0x7241694b398b2e 0x164c59c4b3b839a))) (q (q (w 0x2cf62ec82d69673 0x52c59fc86b0a61 0x2c16582852a9683 0x2d0e0818105002d) (w 0x2cea5a2c33105b5 0x1b223c5c78b0662 0x3c45a14b479626 0x2c4e1a98b129687)) (q (w 0x15cc2b78281042d 0x27ae4fd89ea842f 0x2c4c5a4c6c90711 0x3c42424b1386a6) (w 0x2d360fb8b089697 0x2cb25a7c2850b89 0x249c1c44acd959a 0x22fe45f861c924f)))) (q (q (q (w 0x2440c34b518a5a 0x40c19482d496a7 0x2d5e32385ea96ab 0x89a5acc09b0169) (w 0x10ec2e34b5b8d7a 0x10be217853096bb 0x2d7e1a881fd05c5 0x195455481ff05cd)) (q (w 0x157a5b0c6ad0d56 0x10a6217842d0852 0x10b61d283a307b9 0xa605e80290175) (w 0x15c2217c5170939 0x18645b1c56f07a6 0x159c22083d496cb 0x18a418185fa8acf))) (q (q (w 0x2d9e25885ea8c53 0xbc25b4c4570a55 0x19042f54b6b8212 0x2dbe31e85ea96db) (w 0x2dc608d81210dd9 0x12225b9c4b916d9 0xd941c64b7589ca 0x2dde39585ca871b)) (q (w 0x293a5bcc72b0ba1 0x1341ea4a4f8786 0x12bc09288da96f7 0x236e0258a56895f) (w 0x296252bc4b916dd 0x18fc2f54a439486 0xbbc025815896fb 0x24ae495852c96ff)))))) (q (q (q (q (q (w 0xbc25c0c3c31199 0x128424f80570322 0x18ec1c6419188d6 0x2e0e31d8a04871b) (w 0x17aa5c2c07902b9 0x21dc4344b878c86 0x4ac48f84a09713 0x2e3622e85d29717)) (q (w 0x128424f843f07a9 0x56a5c8c473171f 0x2e4e03981a90242 0x2e562d783c10abd) (w 0x14ca5cbc5ad0c45 0x24aa5ccc5d113a2 0x1240ae4b9b8996 0x2e7e1c98b9d82ae))) (q (q (w 0xe40ae839305b5 0xadc4ea4ba1805e 0x2e9647985649747 0x18545d3c54f090d) (w 0x2ea616a85d90bbe 0x762b7801d0ae1 0x189643485ad0c49 0x2eae2c185470aa1)) (q (w 0x29b25d6c3af0b32 0x4cc3764a6d850a 0x4144ea4baf825a 0x2ece23584a09763) (w 0x2ed608280f10dd9 0x21b25dbc2151449 0x1582544c2b71512 0x2a143094bb99442)))) (q (q (q (w 0x86a5ddc5f10c72 0x7bc1784bbd80a6 0xc9415689ae977f 0xce427888ac864b) (w 0x31c02986ec9783 0x725e1c2ed05d6 0x2a3a5e2c5830a8e 0x10c421a4bc78c86)) (q (w 0x10c643b85b3077e 0x172a21ac59916ed 0x16b450e88f191e2 0xc961928a2c96ef) (w 0xe6431a827b0669 0x2f264d781a506d6 0xe524b6c32f12d9 0x18ca5e5c1af055a))) (q (q (w 0x1ac5274bcd8c7e 0x2f4643b8492979f 0x86a5bccb790d05 0x1b741f14bd384ee) (w 0x2f5e272861697ab 0x12425ecca210c3d 0xcec4e24bdb89ee 0x2f7e09c8bb297bb)) (q (w 0x2f860f7813305dd 0x2f8e26684f91255 0x124a5f2c1c705c5 0x151c2f04be78226) (w 0x120401b848297d3 0xb5415d8aee97d7 0x3740a24bed85b6 0x13fc1a9889097df))))) (q (q (q (q (w 0x2fc62f187f09123 0x188c5f9c5ab1789 0x18943a2883117eb 0xe945f34bf792fa) (w 0x1de63bc86fe97f3 0x2fee14b83130715 0x226a5fec1e305b5 0xe8244dc46b0956)) (q (w 0x5aa5ffc0150016 0x7b217ec2fd0662 0xce430b4c0184c2 0x30160d581569807) (w 0x184a564c3a51591 0x1852603c63b0672 0xcdc3084c0989e2 0x157a605c5a50be2))) (q (q (w 0xe2a5ecc5ad17b2 0x15e42f44c0d8da6 0x30462c485ee981f 0x1282609c1ab0731) (w 0x127a60ac49f087e 0x16243ed4c178952 0x306e31c8aa49833 0x106e241841b0909)) (q (w 0x57257ecafd0905 0x18fc2f44c1d8342 0x308628e8c16983f 0xe12564c57f1591) (w 0x308e18b8b47968e 0x179a612c2990711 0x12e42f54c278c7a 0x2f661d28bd89853)))) (q (q (q (w 0x30a2615ca491061 0x160c2f34c2d8c8a 0x30c62bc85ec985f 0x20e2619c5831061) (w 0x6c42a14c358bc6 0x127402a849e986f 0xe8c1d289ca9873 0x4d41e784a29877)) (q (w 0x30fe2568b6c987b 0x310623584a91871 0x1502621c5a703d9 0x17545b24c45834e) (w 0x31262c485e8988f 0x2dd4625c5490bcd 0x1ac0a44c4d912e 0x18bc5a78632989f))) (q (q (w 0x2f666188bd8969f 0x192a4a4c1f71291 0x13fc4704c5183ee 0x31562c4856c98a7) (w 0xb5262bc4ff1439 0x296424485df0c1a 0x242e07b890a98b3 0x2ffa62dc46f0905)) (q (w 0x16a25ffc8350022 0x151c2aa4c5d84ce 0x31862eb860e98bf 0x105e20984170902) (w 0x13a627481a70a7d 0x30da631c35305c9 0x116c2e84c378a2a 0x9942d44c65853e))))))))) (q (q (q (q (q (q (q (q (w 0xd4c5ec8c2a98cf 0x18f4322883d102e 0x30e25ecc8050bd6 0x3ac1d04c6988e2) (w 0x31b62c385ec98d7 0x1c6e38d89a10859 0x1b324d0c57b0abe 0x12cc5ec4c6f92ae)) (q (w 0x1f6c5648c3297b3 0x20c438d8ac89867 0x115c2bc88050b06 0x17a460c8bd9105a) (w 0x2b2614d85d08e37 0x315c30e8bf31061 0xe94247897d0e8a 0x30665ec882d09fe))) (q (q (w 0x13fc1d28bf7091d 0x15ec43c842c891f 0x30ca43cc45710d2 0x10b436e891d0b12) (w 0x15b43bb442d8af2 0x20b422b842d17f2 0x2fc25fbc80517b2 0x20c43ed85470722)) (q (w 0xf7c2bd858100b6 0x2fdc37d86e107ba 0x20f431c883908ae 0xe8c41a83a51832) (w 0x1c6e38d8bd9105a 0x20a4402842d0d01 0x2f6441684570e36 0x1c6e48e8562885b)))) (q (q (q (w 0x20161d285ad1341 0x188a4d0c3530c3d 0x15e43404bd99182 0x2fe607d8c6a97ef) (w 0x2f1260cc0f71655 0x13dc29849b7936e 0x315e1ea849c9867 0x241607e84ab1209)) (q (w 0x127a635c1ef0451 0xafc1774c7188e2 0x1554600855098e7 0x83c11a4c018bb6) (w 0x20f427f887898eb 0x31de5b98639105a 0x28e25bfc12716fd 0x12142ef8b7f0246))) (q (q (w 0x303263cc42d0f6e 0x6440ad4c7b8536 0x6460938bdf009a 0x6444148c771869) (w 0x3ec07e83a10fe2 0x10b42f58c7901d6 0x17b42c48a491062 0x247c0258a388323)) (q (w 0x3ec5d14c3582b2 0x31e6091842c9747 0x20d43db836f0e7d 0x9842aa4c7d885a) (w 0x31e42c18bab18fa 0xd2c2474c7d8a8e 0x20b441482610e7e 0x12c42c18bab0aaa))))) (q (q (q (q (w 0x31e40c888350972 0x31f441e8547085a 0x231c0f78562891f 0x13fc36e883d123a) (w 0x20a42bd88791876 0x20c425c84b1105a 0xe940c88c79091e 0x18e42f54191885a)) (q (w 0x21e625b85ea891f 0x2fe261dc4571009 0x177c1764c7980ae 0x31fe272848098fb) (w 0xb5a640c20f05dd 0xdc0ac4c8381fa 0x1345c54037805e 0xeec3ad4b8b8096))) (q (q (w 0x5dc0d68afc8eb7 0x55c24180d1098a 0xe845fc82bf08de 0x3460c883bb085a) (w 0x1b9414d834b1539 0x12c1f087db05e2 0xe940ac805b00ee 0x2fc20bbc42d0746)) (q (w 0x17f4068817701fa 0x15e42b640d1896e 0x20b2068c0d102ef 0x20c4322883d1876) (w 0x205c524887916fa 0x20a2068c4b701a2 0x13745ff4a9d893e 0x1284241841b087e)))) (q (q (q (w 0x20e4255846b093e 0x31dc4144bf181a2 0x15c10a84a11062 0xdc15f83a110f2) (w 0x20e421685df0322 0x2a725fcc4b701a2 0x117446b84f709fe 0xd2c5c98759053e)) (q (w 0x1e5418a8bf905e2 0xafc48587f10742 0x64401b85df056e 0x123c41e8b73105a) (w 0x10b425b8b87102e 0x30aa01bc0d11072 0x250c37d87190ac6 0xe860f784b7074a))) (q (q (w 0x11ac2508c7917e1 0x2dcc41683a11052 0x20e425b848f107a 0xdc17740d181a2) (w 0x1d6c0bb842d01a2 0xde0c8842d0f6e 0x3460f180e905ad 0x25120bbc5ab1409)) (q (w 0x11fc2aa419183c6 0x1bee18b83848743 0x171a184c3710611 0xa8c475475984f6) (w 0x103425e83ea8eb7 0x23ae25985e68f2b 0x80254ec03903d9 0x8062af856304e6)))))) (q (q (q (q (q (w 0xb5a5f8c547119d 0x2e525fcc2b70206 0x543924b958af6 0x2ffe3c1800b0022) (w 0x2812615c30102d5 0x44c1724c3b86de 0x93a63cc87b18ef 0x183c1328c8585f2)) (q (w 0x11c42174c878c26 0x11c66158196885f 0x75a5f8c58517e1 0x1954348811715a6) (w 0x1712569c6ad0d56 0x1242615c287088e 0x1c5455b4c8989fe 0x1f0c1e1829b0ac6))) (q (q (w 0x322e0e385790b06 0x323625887bb0bd2 0x88a647c2230f49 0x1d343d286a3053a) (w 0xb9c03c807d0d82 0x5743d686e900b6 0x6ac091811b0242 0x301408481c5038e)) (q (w 0x178c3d44c05896e 0x1eb443687a89923 0xe2449f83150696 0x71c36986c50716) (w 0x324c38989849927 0x13fc0ab81a10f12 0x1d3403f87a49927 0x324c64ac29f0536)))) (q (q (q (w 0x324e3d880d302b2 0x88c58486a70c35 0x1ba264bc1c5038e 0x161c03b807d1722) (w 0x326464b87a49933 0x15e40d4874d08ba 0x325402d81570bda 0x1eea64bc0d302b2)) (q (w 0x1ec425b8c971926 0x1e92649c0d3180a 0x1a846474c978b12 0xc741c586cd0b12) (w 0x1e22647c1c5038e 0x16c3e68c8f0342 0x34c0ab85ed192a 0x1f43e586e8991f))) (q (q (w 0x12dc6474c9980ee 0x18e40698c050f62 0x562647cc930fa2 0x323e0698c8f096e) (w 0x12e4649c1ad02ad 0x323e0698c8f0f7e 0x222a64dc6c90705 0x88a64ec6c50e8e)) (q (w 0x1f436087a50d46 0x46c3d686e905ce 0x4240e281c70246 0x1ec464a804900b6) (w 0xa7c4a54223980a 0x6843a68789192b 0x1f3425b815d0352 0x1ec464487d10c72))))) (q (q (q (q (w 0x1b24361897d180a 0x30160e382e710f6 0x327e25c81ad02b9 0x1eb43dd8c050f7e) (w 0x88c0848123024a 0x1e92111c0d3191e 0x31c37441918322 0x81c19589d705aa)) (q (w 0x70c4368a8905d6 0x1ba2602c2b70f8e 0xadc093811d14f2 0x32862d687c294f3) (w 0x328e0f3836d049d 0x70c1b9832b05a6 0x27fa652c2b70f8e 0xc2c19987b10536))) (q (q (w 0x34c06386e913ae 0x30143d281091512 0x32944368a790ed6 0x301609686e894f3) (w 0xadc5448a7913aa 0x1ba253ccca510da 0x3fe063813301fe 0x34c0848b0f0289)) (q (w 0x1f3407f8789063a 0x3fe544834b14f2 0x3fc587c1050dd1 0x1c542b040ff818e) (w 0x2922653c953194b 0x160c3e14ca98966 0x33417f897a9957 0x151c10986e9049e)))) (q (q (q (w 0x1f0c54482eb03d6 0x89c1c2857f0696 0x1a0c34286a30da2 0x70c0e3806f0292) (w 0xc2c4ec81c50f8e 0x3fc4a282b705aa 0x3fe07f81910212 0x30120c8c9f515c9)) (q (w 0x27d64a2805303d6 0x2c3a602c45712b5 0x260c02989f5018e 0x1ec415b87c70386) (w 0x3c44e740ff81fe 0x1f1c4e4886d0652 0x3fc53c81c314de 0x162411c4983856e))) (q (q (w 0x260c374802b13eb 0xca44e782ef041a 0x96453c89c9056e 0x21b417c824f04ba) (w 0x1f1c07f8a6f0386 0xf0c38d86c89307 0x1a043dd83850afe 0x6440a5471b838e)) (q (w 0x1f0c38d857900de 0x3c408286e9042a 0x273c06989830f4a 0xc2c4e483290f62) (w 0x29bc53c87c70386 0x21b41a582b705de 0x70c651419181fe 0xadc0c882d30f8e))))))) (q (q (q (q (q (q (w 0x3fe07f886d14de 0x6460e383c30ac5 0x260e48e871b9956 0x29e607f8aa10ed5) (w 0x1d0c30f834b0ad5 0x71c2d685610e32 0x2c3e25b8a589543 0x1dac15b85791541)) (q (w 0x29e43e887c301fe 0x29e607f876b0ada 0x160c07f856d0ed5 0x16b42b040ff94f2) (w 0x320c2a68a5894f3 0x7140e38ae69543 0x206608288189947 0x28d2655c29d156d))) (q (q (w 0x13fc30e4a358426 0x32be034814a995b 0x2ada35ec6bd127d 0x1c642b04cb18536) (w 0x177c16b4cb38d82 0xb9c08987ba996b 0x303e3208c0e996f 0x32da65cc6410bd1)) (q (w 0x89c34e887b142e 0x1eb40e281c700de 0x19045b9876b01fe 0x285e65c8c97181e) (w 0xb9c36086a315cd 0x1e940e281c70226 0x1eb42f485791892 0x6ac1cf4ae781fe)))) (q (q (q (w 0x1ec2607c28b0666 0x1a8c55b8c0f0536 0x15e462487a50d82 0x303e573876b0bd2) (w 0x304a646cc8d0bd5 0xd2c64687b10666 0x31243d28c0f17ca 0x2b9c3b580ff0f5a)) (q (w 0xd2c50287d095cf 0x15845f285ab0b5a 0x1f0c43d891d181f 0x1bc57285830d3a) (w 0x1eb40e38b670ed6 0x15e462487a501fe 0x2b9e57387bb0bd2 0x2ff2609c91d0321))) (q (q (w 0x1c6453c4c8d81fa 0x71c65bc93f0d82 0x32f63218ae69977 0x1f0c3628747136d) (w 0x1f441a98cbb127e 0x3fc3d681c70c72 0x1ec45738a170f7e 0x16b45dc49b7997a)) (q (w 0x44c3b54cbb9116 0x2fdc3dd84b71912 0x15e450b87bf0bda 0x71c49f86c312fa) (w 0x1f444db80ff0f5a 0x2b9c65e87b10c72 0x25c64b885d0936f 0x285e2d584f70c69))))) (q (q (q (q (w 0x24fc1a989610c3d 0x2b9e07f87ad038e 0x1cc465ec4570ba1 0x32fe14d8ab70d4e) (w 0x1a02660c5890bd9 0x32fc3d28cc38b12 0x175c24f4cc597ee 0x148431a86370bca)) (q (w 0x2f94173834b0212 0xa6c55b869d10f6 0x16ac3408cc30f4a 0x3fc3d681c7198a) (w 0x12b45b74be597ee 0x330c5f287be9987 0x149c4db8b5697cb 0x33165f2837d0952))) (q (q (w 0x12b42f685831941 0x1f445738cc50f7e 0x18fc5474ae797ca 0x328657387b117cb) (w 0x29ce08483bd14e5 0x1bc2d68ca515c9 0x16242c187a50f86 0x2872572c579038e)) (q (w 0x1ba43a18c4109ee 0x15845d082bb0e32 0x16b407e8a591542 0x160c57287c30ed6) (w 0x32843e881c708d6 0x12a42f585ed0af2 0x17a2374cae70f62 0x27943a64aa18c8a)))) (q (q (q (w 0x64438e86a71956 0x16242c187a50f86 0x15e432287c70386 0x64637487bb1542) (w 0x12e45b7893f0fa1 0x1ec407f87ad038e 0x27e43b541918322 0x1eb40e381910387)) (q (w 0x64637487bb01fe 0x17a23a6c5790e35 0x12cc2f64aa18c7a 0x64436087190e9a) (w 0x1c6a0c8c6e90f76 0x1c6e2bc86c10e32 0x1dac08484b706cd 0x1eb40e382e70226))) (q (q (w 0x1d3637487bb01fe 0x89c4c1c9830d39 0x71c38d874d00b6 0x15e437487bb038a) (w 0x1c6c64587b08e37 0x1c6e64b86e90f76 0xe423a6c1c713f1 0x524069805b14ba)) (q (w 0x1d343618685028a 0x44c0f189b70f8e 0x3fc3d686e90f76 0x28745f987c28e9b) (w 0x1d343b549f98c3a 0x29e2572c71b0ada 0x15b40e14a79838e 0x1eb40e387470d8a)))))) (q (q (q (q (q (w 0x1c6c37487bb01fe 0x307c65f87b081ff 0x1e9438d8cad0fa2 0x6443df80ff15ca) (w 0x1a7207fc6e90f76 0x307c3d88cb11826 0x1e9438d85ad0fa2 0x3fc37487bb15ca)) (q (w 0x70c5e287c28387 0x6443df80ff0b56 0x1dac0a88c9881ff 0x1d342a385ed0722) (w 0x16042bd87a50f86 0x1c6c07f89b70f8e 0x54626a853281ff 0x32420c8c4590a65))) (q (q (w 0x11044c941c381fe 0x307a38dc5710dd3 0x32e43e6474d8b12 0x13fc4fc47c78386) (w 0x1f342f486390fa2 0x22743e387bf0386 0x13fc22b85310e0e 0x1f342f486390fa2)) (q (w 0x1f1e3e387bf0386 0x32224dbc89d13f1 0x27e608988919122 0xa6c55b89b70d39) (w 0x16243e349b78f4a 0x1ec427f89b715cb 0x1efc2478b870fa2 0x70c3e68b73096e)))) (q (q (q (w 0x328a3dfc7c70af2 0x15e457287a51306 0x1efe3df876b0f8e 0x15123e3c2a51435) (w 0xd945c145458872 0x70e0e187cc9307 0x29e24dbc61b0711 0x1f0c3e88ca30e2a)) (q (w 0x178c3e68583091e 0x1eec25486810af2 0x1c5607f87a90f7e 0x16243df86810f75) (w 0x2a3a38ac7150f4a 0x1efc3dd812b191e 0x1eb23e6c7150ed6 0x1f343e18223181e))) (q (q (w 0x247435b85830592 0x2adc34e86a310f6 0x2e1c3d8829b062a 0x242c3c485890f4a) (w 0x3fc3d481c5038e 0x1efc3dd84a908d6 0x70c2bc87150ed6 0x3fe38a876b0ada)) (q (w 0x317201bc0370eed 0x11ac60b41c3884a 0x71e31d8c0a838b 0x105a111c46b1841) (w 0x16343ca4417882a 0x1dae2f887b88e2b 0x2b323bbc00d1721 0x3f441947898be2))))) (q (q (q (q (w 0x1c7e2c6871e8f2b 0x119a218c5050861 0x342233c46907da 0x18e43c440d18576) (w 0x10c6226843088d3 0x141607f80db159d 0x185c35485d7174d 0x40c19f84f10c26)) (q (w 0x1e2603789628d53 0x2f9a3d2c0f10f95 0x43424947a9911a 0x5123d8c3c30f5b) (w 0xf0c2af47b9911e 0x1efe08981468f77 0x12423e1c5f10bc1 0x83411a47cb821a))) (q (q (w 0x47c37947cd80ee 0xf0c24947d18252 0x67c0d0816a9067 0x454173416b833a) (w 0x9ce13985ba911b 0x2e12447c25303b1 0x6fc0ae496381f2 0x70c01d4a1b896a)) (q (w 0x297419983bb0aae 0x3f403e81e105b6 0xe9c27a848694f3 0x15d255bc3ef07f2) (w 0x189c2f04acd8b7e 0x2b962df8636959f 0x1d6c1278209045d 0x2bf455b83fb00ee)))) (q (q (q (w 0xb5c0e685df0576 0xccc191833103c6 0x29e407e8c8d065e 0x164c513432f896e) (w 0x15142a04a278aee 0x29e631c895e8a8b 0x172c2e882550e3d 0x23064608a1c956f)) (q (w 0x60414182631909 0x98e0cc88ed02fe 0x121a141c5030c39 0x100c29648ed8bb6) (w 0x3fc51d44038a62 0x192607f86489477 0x195a326c0ff0c99 0x3fc327465781fe))) (q (q (w 0x195607f86548c9f 0x1aba356c0ff0d59 0x3fc35546af81fe 0x8f607f823c8d57) (w 0x2c0247ec0ff11f9 0x3fc26b4ae781fe 0xe07f800289af 0x2aa2576c0ff15d9)) (q (w 0x3fc5b04aa981fe 0x3fe07f8ad29603 0x2b4e25484b70ef5 0x2d8632a86990405) (w 0x15c25c2c88705dd 0x2e462a3820f0b0a 0x1d1a5d0c4590ec9 0x443964b0b9616)))))))) (q (q (q (q (q (q (q (w 0x2e9e42880150016 0x2b9a605c65707d5 0x2b9e1c2838b069a 0x2a9425f844517fd) (w 0x22ec210863b1706 0x158245dc33315c2 0x71c1af4ae1923a 0x22ee3b687831176)) (q (w 0x303e11b802d0461 0x99e1338265030d 0x15624dec1cb1379 0x193408c41e983d2) (w 0x8fc12383428233 0x13f427c86ea9827 0xbb4103897e982f 0x7bc2bb497f85e2))) (q (q (w 0x31764d1822a9843 0x2962642c04d1325 0x2e7416a8bed0bbe 0xdac4324c8b81fa) (w 0x323e0fb82e2991b 0x315e620846b18ad 0x23f258fcb1f0ac9 0x288c4284c918b3a)) (q (w 0x326631f8630992f 0xbb2650c21b05d5 0x32825dec2eb177a 0xf72650ca89056e) (w 0x44c4b74ca38786 0x32ae0348228994b 0x32c62a98a9d0aa1 0x5aa65fc1150921)))) (q (q (q (w 0x3316006805500a2 0x34029804f02d5 0x28fe0298a3e82d7 0xd02663c1131625) (w 0x2faa1a0c5950b22 0x127a664c4e508d6 0x48c178491f923e 0x33361e18bd09997)) (q (w 0x1aba667c13705e1 0xd1a668c30d0626 0x334e16982d701ea 0x211a584c06f1611) (w 0x7dc49f4cd58d02 0xc4418d88fc99af 0x16542c8855299b3 0xf2c08b849299b7))) (q (q (w 0x337e037822a99bb 0x2f7a5b5c34b16d5 0x338610d821900ae 0xe2a02bc05707a9) (w 0x12a467042c7858e 0x21ec14d8c9a99c3 0x24d649a8c769937 0x18ba671c5e30ff9)) (q (w 0x33962c985970a2a 0x1d14673c8d11309 0x33a627f85ad195a 0x7442c863f10ca) (w 0x191442885950b26 0xb52675ccd50bd2 0x24743dd4ced81fa 0x33c622b88c099df))))) (q (q (q (q (w 0x164c00e8ce910b1 0x214431c88650b2a 0x335666a85e90c82 0xf0c0378c5d15d5) (w 0x1e0c340884708ae 0x33ac411829b0ada 0x336c3f381d10afa 0x164c5b288590682)) (q (w 0x17a431e88510b2a 0xd0666a886119c6 0x80610086550d31 0x33ac2f484b30c8d) (w 0xd062f6834119aa 0x165c4328c8d1931 0x30643cf4c5d8b26 0x317260cc4cb09aa))) (q (q (w 0xd042c1885919d2 0x3174254884698bb 0x21a262ecc970bd6 0x13fc6568741129a) (w 0x159451b82e6991b 0xd8c6674c9783ee 0x1b1438b8c971022 0x13dc50e87470e82)) (q (w 0x9242358ce118ae 0x17942c487e707ee 0x21442d68c8d108e 0x317431f88650c8a) (w 0xd042bc858310b2 0x115c27f852a98bb 0x23ce47987ba999f 0x120424280f709e9)))) (q (q (q (w 0xd042c487e699ab 0x27841bd8cc48fcf 0x127c25185df07aa 0x93412484f7024a) (w 0x8aa126c3fb07ee 0x1c4c2ab86a703a2 0x16445838531075e 0x157465e43fb8b2a)) (q (w 0x1b3c4ab872b15d6 0xd2c58483890d9a 0x21641fd84f70c6e 0x15e42c985970b06) (w 0x1bc22b829b0682 0x331662e88230fce 0x1a8c35386cf136d 0xf9436f8cbc936f))) (q (q (w 0x155c42c83af0b5a 0x26dc11581d10b06 0x16440378cc510ca 0xa6c1a085790b2a) (w 0x115c62e88230fce 0x13dc18588d6936f 0x281453c88dd0696 0xa6c2c885930c72)) (q (w 0x115c62e88230fce 0x17940da892e998b 0x18c43b187fd0f3e 0x16c0368317063a) (w 0x24441fd838b0696 0xd042bc85930b2e 0x26dc3c187e70536 0x1c4c3698cc510c2)))))) (q (q (q (q (q (w 0x317441184570a62 0x3dc4a3848887f7 0x1354423879f0786 0x234429984cb1832) (w 0x15e436686d112ae 0x17941a583890682 0xfec27b8b390c6e 0x164c2cb8cc510c2)) (q (w 0x317441187e70536 0x18644db878308ae 0xfee1a0858310b2 0x12c4397824d12a9) (w 0x33a42d68847197a 0xa6c1a0857910b2 0x115c62e88230fce 0xfec43289b70f06))) (q (q (w 0x1c9a126c3410b06 0x238c50e43fb9712 0x1ff443083170716 0xd4c4088ca116da) (w 0x21942d68a710696 0x208c14d824916de 0x884126885118ba 0xe2a2c9c8590fce)) (q (w 0x18f467245979622 0x44c3cb88e08f3f 0x4dc48f47fd86a6 0xf841e188470a1e) (w 0x7444088557075e 0x254c11581ef03ee 0x1d1c3a086a712ae 0x164603785950b22)))) (q (q (q (w 0xd042c18ca119c5 0x204412487e70442 0x1644445834b06a6 0xa6c2bc8b6d10c2) (w 0x208c3cf88650fce 0x2164126885118ba 0x28722c8c3410b06 0x12cc2c8459592a2)) (q (w 0x21422c8c24d10a2 0x16523cfc24d0f3e 0x31cc36345958786 0x293c3b18b930436) (w 0x48c4558a4700b6 0xf0c51d8811035a 0x88441a858b0492 0x160c2c9424990b2))) (q (q (w 0x16443c184b90682 0x315a2c5c24d10a2 0x160c1fb858b09ee 0x16443c184b90682) (w 0x211a1fbc24d10a2 0x2db443083f70492 0x1f9c62e88230536 0x21442c887830972)) (q (w 0x160c3cf8865049a 0xd4c5a642498682 0xd0639d822a849b 0x323a1fbc1671315) (w 0x238c1c1458b993a 0x1441ea45919116 0x164e55486aa80a3 0x16de28085b70c39))))) (q (q (q (q (w 0xeca363c02515d9 0x26ea36dc6570db6 0x1cee23782bf025a 0xe0a3b1c06f07c9) (w 0x133422747838536 0x195a3cfc52d0a62 0x1aaa3f3c10d0222 0xa5c1c148118b6a)) (q (w 0x227450e48238636 0x44c01f82e6906b 0x2146265898a908f 0x21661aa834f0d59) (w 0x266a430c02f02b9 0x7bc2b248658202 0x2382471c2f11157 0x45c32748e1913a))) (q (q (w 0x10cc21585d09223 0x8ac13582048857 0x1a4115426b844e 0x24be1b58ad68867) (w 0x8a2102c23b0409 0x223c11449478536 0x22ec3c34951844e 0x301a45dc7710f0a)) (q (w 0x8542b949558be2 0xd840e5824e936f 0x92417682ef06b6 0x2bc600d8af09377) (w 0x2c4600d80230455 0x2ce60e983130591 0x1aaa02cc09b00b1 0x223a147c295051e)))) (q (q (q (w 0x9d404c46938d26 0xfac20585d28133 0xd9456b488f889e 0x7340e582ea95af) (w 0x124e08a8492969b 0x15925b6c3650c65 0x2240b74c0783ee 0x306608a82e48113)) (q (w 0x174a62ec5a503d9 0x9241af4c9d8536 0x93e124824e86bf 0x25ca1aec24906b9) (w 0x92439f49738492 0x22c612488b08e7f 0xe424d7c249135d 0x92419643918492))) (q (q (w 0xca61248328865b 0x27224b4c24912d1 0x92419a49c98492 0xdbe124836e866b) (w 0x2a32516c2491459 0x9241954a8d8492 0x2a8e1248aa28657 0x1f72542c2491509)) (q (w 0x92400547dd8492 0x20fe124883e8017 0xab2483c249120d 0x92400842ad8492) (w 0x5612480148023 0x27925aac24916a9 0x9245dd49e58492 0xe36124838c9777))))))) (q (q (q (q (q (q (w 0xc925e5c2491795 0x9245e443258492 0x321e1248c869793 0x1d6a61dc2491875) (w 0x924131475b8492 0x25fe124897e84c7 0x2002124c2491379 0x462497c7ef125e)) (q (w 0x1bc208cc0370186 0x292c5de49bd8236 0x336e0848832998b 0xbc2670c00b0e65) (w 0xd443564ce38266 0x295652a870499cb 0x1d2a675c0150de1 0x2b0e56181af034a))) (q (q (w 0x33ce0d281b30f35 0x338600a801119c1 0x33d60e681c905ad 0x295267bc10902ad) (w 0x734004800f0396 0x1d6c1ca4a558026 0x543764cf986ba 0xde41274cfb8016)) (q (w 0x294238819c99fb 0x169446e40a58242 0x2376045803a88e3 0x33aa62fc58518bd) (w 0x1ab2675c00b0022 0x1e3267fc30d0626 0x30ac0ce4d01863a 0x2b961bc8ae49857)))) (q (q (q (w 0x1d2e0d081a90e95 0x26e2681c1a10f19 0x78c62f4d0583c6 0xcb415280b498bf) (w 0x22c0bf81870326 0x341e04f80b48327 0x93a52aca550719 0x6040478d0982c6)) (q (w 0x93a685c32d030e 0x1dd2686c37306da 0x4400b48bb9176 0x185a00bc00b002a) (w 0x5841314d0f84ba 0x236456282ec84c7 0xafc64048d98212 0x2b942ea8a269a23))) (q (q (w 0xb8a513c24f0492 0x9ce2dd827306a2 0x93a2ddc01119f5 0x9c4101435b86b6) (w 0x33ee4468c1915cb 0x60467cc16319f1 0x344e06387328303 0xe5421182af0129)) (q (w 0x33e41ae818102fa 0x5f60d9880a812b 0x98a0c0c20d19c5 0xd841ad42638236) (w 0x4b4099872c86b7 0x98e00982628847 0x2e4248ac3731229 0x93a671cbf1060a))))) (q (q (q (q (w 0x238a67ccd0d136a 0x16d42e648e38696 0x324e0918c929a2b 0x161c38dc71b0ae5) (w 0x346618285709a2f 0x2e6268dc9d10ba1 0x2dcc3784d1d88ba 0x159268fc127023a)) (q (w 0xcac4e74d219442 0x1e2c3d94d2385aa 0x22e631c88b88f17 0xc12692cc85046d) (w 0x161c44388cf050a 0x349e17785dd05e2 0x222a694c5870bd1 0x2fcc3fc4d2b8e86))) (q (q (w 0x27ca5f9ca1d0c3a 0x265c1844d2d83be 0x197c5f34309849e 0x10c41df8bd48cbf) (w 0x34c62d2824e9a5f 0x1c12465c8cb1065 0x16fc5b24d338236 0x1dc3784d358b0e)) (q (w 0x10742d44d3780fa 0x34ee2aa8d398aa6 0x34f607a832905b5 0x222a69fc6d30e61) (w 0x262a4a7c833129e 0x76c12748cb9196 0x350616a82db0572 0xf432a4d438652)))) (q (q (q (w 0x211c0a4472d8e5a 0x207c31f885c9a8b 0x35261de8be69a8f 0x1cca648c59b1921) (w 0x236c68b4d4b8236 0x353e69f83889a9b 0x31226a8c36b1799 0x27ac0a44d538c82)) (q (w 0x3556035829f13d7 0x262a6abc2910711 0x170c31b48bd917a 0x2c5658a81488b87) (w 0x19f26acc6e107c5 0xae41274ccd999a 0x357627b8d509ab7 0x306c1a587791065))) (q (q (w 0x34561488d148ef3 0x345a4dec1211379 0x1542a38d5f841e 0x34344bf4d6197e2) (w 0x34ce0908d3292ff 0x358e090811b0de5 0x3204178862b110d 0x27841d4462b841e)) (q (w 0x18ae2c3862a93c3 0x8e411a8277043d 0x359e0f782e69acb 0x1bc26b4cb890e0d) (w 0x31d26b5c12d0266 0x2f445ea4d6d8b0a 0x2eb42e54bd58786 0x35be58e8bc4975b)))))) (q (q (q (q (q (w 0x165a4dac3711369 0x31126b8c06b053e 0x1a5c60b4c458a2a 0xf2c1e48c0a9ae7) (w 0x302e2ea8d2c8793 0x93a6bac29f0711 0x35d26bbc2ab054a 0xe2a6bac45d11aa)) (q (w 0xf2c3254d79852e 0x264c2bb4d7b83fe 0x33961a68ce49afb 0x35fe2df83791409) (w 0x2f126c0c45907c5 0xcb43094d83860a 0x361e2c489169b0b 0x27462e589d10a61))) (q (q (w 0x35ea58ecb1d0039 0x9e44834d7b822e 0x71e0e3835e9b13 0x2a926c5c06d137d) (w 0x36362f88631088a 0x1fe26c7c583122d 0x1ba410b4d9199d2 0x364e3958cbc8dd3)) (q (w 0x32ba6cacce9103d 0x28926cbc9b310d6 0xab26ccc3bd03de 0x6bc41f839d064e) (w 0x190c517483f86c6 0xbac3288bbc9b37 0x367e25f8ce09b3b 0x2a8a6b7c4ff1add)))) (q (q (q (w 0x2a941bc832b08e2 0x368614085c488e3 0x93a453c8a70bd1 0x31742aa4da38146) (w 0x14c2b94c5d8aa2 0x246c3ad82369b4b 0x2a342df8b828eb7 0x16fc2b84da7838e)) (q (w 0x36ae3a38a1c9b53 0x22826d6cd190ae5 0xb9a450c11309fe 0x4243dc4daf9966) (w 0x5f6089817c9b63 0x67a6d9c3631699 0x9246d44db58212 0x245c3c34da9849e))) (q (q (w 0x8946868bbe9b6f 0x33f61b88cfc977f 0x15d24a4c3c31291 0xef449f85ab03de) (w 0x21dc44e89430c46 0x2c762ea8b1c9b73 0x56a6ddc5c51409 0x195467f4dbd8246)) (q (w 0x34c62fa8d309b7f 0x13ce2d184f30c1d 0x1dfa6e0c51b0b75 0x370e2d585ad178a) (w 0x371630785d51961 0x25866478961172d 0x2d22202c4050e3d 0x33fc0f8893f10f6))))) (q (q (q (q (w 0x371e1a9829b0caa 0x36342348d9f0c25 0xe2c1a5830b1836 0x5226cfc5f10712) (w 0x34c430b4dc980ba 0x36ea698c32d0c26 0x1bc2cb4dbb9b1a 0x169468789f28b2f)) (q (w 0x2ad447988569a1f 0x289442e48f38b1e 0x18141de83c303de 0x28f26e5c29b13de) (w 0x16ce22684310b66 0x33fa51ec3af18b9 0x268c5294dcd8522 0x28ba4d1c01b1622))) (q (q (w 0x16fc51a4b118c82 0x48c61589029b9f 0x23541c5490386ee 0x28c1438d7c9857) (w 0x129c66440a7814e 0x34ce0918d329993 0xc2262bc4a918ad 0xb7452a43098652)) (q (w 0x350e67a8d4294ab 0x22c26a0cb3b1a81 0x340524d7d99ea 0x32462c68c90814b) (w 0x29a1d2c3a50791 0xb7446c40a784fe 0x236667a8d228793 0x34ba000c00119f5)))) (q (q (q (w 0x69404a4cf5889a 0x223e1d1888e812b 0x23fa0c9c0090325 0x13c45d448ff867e) (w 0x2ea619f810305b6 0x29267dc6411445 0x39c13140a587ea 0xf2630c83c884c7)) (q (w 0x64a447cab5111d 0x1bc3df41938346 0xdd41bb8bbc8f7f 0x19f21bac2b70c72) (w 0x6d40ae4ab592de 0x34be674877e9a47 0x1f8a202c4050ba1 0x44c4a74dd199d2))) (q (q (w 0x1ac0a5494f86a6 0x37562ec82f29ba7 0x33e2043c0870821 0x158a208cd0d14ca) (w 0x7dc1718563964a 0x2c962be822494cb 0x662021c0430131 0x1a44f5416582ca)) (q (w 0x33e60fb89a693d7 0x170a238c63908e1 0x2d922e1c52306f2 0x375e2a385830b7a) (w 0x376656a85c116c5 0x376e0fb83c30cbd 0x336c0ab4ddd8b02 0x25861a9896099b7)))))))))) (q (q (q (q (q (q (w 0x24fa2dac5b514e1 0x1b222b1c1f70ac6 0x35126efc38918f2 0x1b346a2c87b13f6) (w 0x15e448b4de18d92 0x37962ee82ec9bc7 0x16ac179834b0c45 0x4242b985750bba)) (q (w 0x22744a18491077a 0x1bca4a1c4ff10ee 0x17543094de78266 0x177415e8da89bd3) (w 0x37ae107836f05d6 0x352a671c28519c5 0x16d43564d4b8242 0x4343dc45b590b2))) (q (q (w 0xc3418985b49bdb 0x26c623789b09bdf 0x22626f7cdcd1bdd 0x32e43f04df18b32) (w 0x2c8e1de8b229be7 0x7443708a250aaa 0x181457b868303de 0x1bc2c185470296)) (q (w 0x25ea6fac29b0b02 0x22fc2984df788da 0x22fe24587eb133a 0x37e626e84ed0b75) (w 0x168c1278df70b75 0x18e46fc860f1a1e 0x22fc2f88dcf1bae 0x37cc00e85ab08ae)))) (q (q (q (w 0x37d43d387d70b06 0x306c3c348bf8a8e 0x14c41a584f709fe 0x1cbc36988d10712) (w 0x115c2d585d10e62 0x1df45e2829b0b02 0x22fc3b785831972 0x22fe68d85308e5f)) (q (w 0x36324cac0ef1329 0x13fc4974d1b86ca 0x21ac0a2492f89ee 0x13dc56b899c9beb) (w 0x1ac41f875095af 0x122c56b87a71682 0x190c67d87e108ae 0x2d0256bc7d70fb2))) (q (q (w 0x115c51788b509fe 0x229c56b85fd00de 0x300a453c72f0b06 0x369c4564ad789e2) (w 0x369e6cd87749807 0x2d02397c72f114e 0x1222453c06f08ae 0xeec32e8df7806a)) (q (w 0xe6c15389069bf7 0x59e0378166920f 0x1ed62f887b51131 0x22660e681cb05dd) (w 0xe226fec213049d 0x21646e6c3851b9a 0x22c08081869bff 0x380e050819c9c03))))) (q (q (q (q (w 0xe7e1cc8d89073d 0x349e107862b1a4d 0x161c6af8055119d 0x122c6b08d269abf) (w 0x93a6c4c72f1a52 0x37bc6bc427984f2 0x19436986551bfe 0x115c2988b410e26)) (q (w 0x37b4407842d0222 0x13fc3dc881509fe 0x200c6948639102a 0x1cbc6c487ed1016) (w 0x36263208d289af3 0x116c6accd590d05 0x35e26e9cdd300d6 0x34a26bcc72f1b12))) (q (q (w 0x115c4964ded8c86 0x1cbc6f68d789bdf 0x381614b88589af3 0x19720c9c07b0325) (w 0x233a703c54703ca 0x31d2704c3ad0752 0x4b47048d0d03ba 0x338c5c84e0b8266)) (q (w 0xc3c18c86ac9723 0xe14702838a99c7 0x381411d8cfe9c0b 0x383632a8dff9bfe) (w 0x1df43c381091bdd 0x34a46c489171a4e 0x1cbc6bc87730b0e 0x35e607787328e5f)))) (q (q (q (w 0x24a24c6c0ef1319 0x322440e49298226 0x19f443d887718c6 0x1cbc0898d891112) (w 0x21545ed8c1a9c1f 0xf1420483de97b7 0x1a5c22882030a66 0x13e427e86ab11fa)) (q (w 0xb24129838a87bf 0xf7c24842538626 0x1aac34b8203108e 0x80e08982dd085a) (w 0x306c1efc4f71309 0x156c129820310c6 0xd341a5811305ce 0x44c5ed8c7706a2))) (q (q (w 0x1c4c708cc770696 0x21ec43b86e10da2 0x1a0c34286871226 0x884444867f0cfa) (w 0x384e3978e0f1b12 0x31dc1a583df0c65 0x19f4343887b0e26 0x207441385f1028a)) (q (w 0x383c6c48e13116a 0x362639781130bfa 0x24a2023c04717cd 0x34240cd492989fe) (w 0x342621d84390512 0x24a433e4e0f88c6 0x37b46c44e139112 0x3856089887e9b13)))))) (q (q (q (w 0x38541a583df1549 0x24a438988010c72 0x1fdc0a2867d0d0e 0x44c6c485871972) (w 0xd2c5ed43df8e5e 0x21ec43b8c7718c6 0x1f843df81130cfa 0x160c48b8dca954b)) (q (w 0x21dc33f89131c22 0x1a1436886830dc2 0x21ec63186870e26 0x2a9408981450cfa) (w 0x2a961ef872f1622 0x1b841738d991381 0x1efc33e868310f6 0x2a943ec881d0226))) (w 0x2a961ef872f1622 0x149c3df85831be5 0x17b7 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,19949194611137382822494212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,981897982155915292),(14,1071984270166999137),(20,7674638256168252850309),(27,548888),(33,1216014785108762639),(35,12617964789824101752839),(40,126457663250575),(43,126457663250599),(44,7305658333200229924999),(66,756695457309204614),(67,578524555094182224912445523076310490021892),(68,47193029724323313617874886896212115460),(74,477901681024119832446363664516),(76,1216014784571498502),(82,8191286701821307068551),(83,1040455773099253903),(103,100067639189659),(104,99517144965267),(118,118209647976595),(127,421967749017640905964235219188644524998660),(140,1992356458997481521156),(161,31435023104297871358459912),(168,1585335794821365789),(178,8191340761509778399382),(179,194066553970708),(181,67103426624814251550908551),(187,1153061709319487599),(190,58337386136381010359820311),(192,104465886945415),(200,193520556802065),(201,626464157034187868781952508037),(202,628941247698974383220416757902),(225,16913375373),(226,14899929238),(227,1148557006153965730),(235,1315075283132653572),(236,1315079681447600132),(244,1062977068563013765),(246,810742502202318980),(256,59485062437010571816014483202435497988),(257,2158009666286115028079097021052377227924898747236563083289),(258,10847144912193042309126),(267,70126220951332925597876358),(268,1035927981531660455),(269,1035923583082487942),(270,1035927981128999046),(271,1035927981531652230),(273,140202162643094),(286,1769972931565568044),(292,1040433780048076967),(294,314468205850118613582657953800),(295,102266259734690),(297,11807303351597028188180),(299,864788446912512165),(305,8191345248616529993875),(307,8744747577974843482260),(309,6004321182859828938078344638955526),(311,210015244132399),(313,906265805156997957200971833399),(316,860289795288826018),(321,1720444884026613847),(327,1783483730447704105),(342,869296994543485073),(345,77380070868302693309612176),(353,837769598330101906),(355,11806208970290171781141),(367,1072087508416986776079123554312),(368,2398355982998929981462),(382,8043649714781443809426),(386,139654017376430),(387,124258908332187),(388,9408654724793481052317),(402,1153027618351849617),(404,851279847053607069),(405,1139514621721690274),(406,1139514621251829917),(407,1008912431551160473),(410,869298643609600157),(416,11843278096073809494024),(429,869299743725289634),(430,106115691282594),(431,1148524020670759074),(435,972883632652992648),(439,1148522920622260386),(442,9408979014753715658920),(451,1441187619047702545),(454,9408978994412750389408),(456,1135031363059392648),(463,77380587498735597725696160),(464,1044959372927860885),(466,262474421489161483201370275844),(467,887298196832829572),(468,896305396087570564),(469,950348591616016516),(470,124804368744580),(473,178125984538628),(484,77075773310452154306338839),(489,127006949040254),(490,126457663250566),(495,626467481986074222374982721556),(501,15053020595190753755202),(503,923326993851793540),(505,932334193106534532),(507,436899743067701256),(508,986377388634980484),(509,202866808307799),(510,119860593524899),(513,193520556818509),(514,61147003097276738669403987538306531372),(520,549700692145365843807141281937),(523,1153060607324987597),(525,118761350340756),(529,1008906931979452512),(532,13209454081026391023695),(533,1657381843852976176),(534,1491011),(535,1148538315999994054),(536,227057674674255),(537,89464347790445215033270289),(538,1914160141143179344),(551,15053020599039849799746),(563,15034097808),(564,140204712763580),(568,1148557008100040866),(583,17114833112),(585,1540278906014588947),(599,123709488251033),(611,194073801728008),(612,1148538865957093533),(619,168797668150216573936684183442075429158916),(624,139102919516317),(628,8302034751047790600349),(633,1153060609606656157),(642,14942159953224739758086),(666,77681785949494568201404552),(674,9445746396616225054880),(689,38387232159441056772317225),(691,131407277514886),(693,104465887019161),(694,1900697),(709,572013781686083625),(712,4685936901222134415408),(713,2150098843603716468584700197396484),(714,69825901346903),(715,2398346971950914674708),(720,1639378441399271468),(724,138554371571884),(729,572014333119815728),(730,1000293939048493144324207673388),(731,1720444883556900943),(733,981897982156013608),(737,140204511453359),(738,131407076245678),(739,139654017433774),(740,1585326998728441905),(765,1144052860663316666),(770,216195324652494868),(781,130568674459802366024081456),(786,572013783833829438),(788,1157563659545428159),(789,9482774998797564321942),(804,1751936540138848260),(805,391851654179504150),(806,1769950938648330244),(807,1787965337157812228),(808,1153027620096827559),(809,14499618272979467206722),(810,1823994134176776196),(811,1842008532686258180),(812,1134992872366907445),(813,10920940892388331929625),(814,127558516768901),(815,31435871731111196889497625),(816,436900846740488214),(817,1445714860993806384),(818,138551350526005),(820,3318029),(822,3318031),(823,3481873),(824,3514641),(825,3547409),(827,3252501),(828,1585336894333083677),(829,2629943),(832,1900759),(834,3514649),(835,3547417),(836,3318043),(837,3416349),(838,3547421),(840,3252517),(841,1819482840048640004),(843,3252519),(845,3350823),(847,2531625),(848,3449129),(849,3481897),(851,3547433),(852,140754468380829),(853,1783483730447679532),(854,1819512527466643500),(855,1842030525603495980),(858,226505905651804),(861,3547445),(862,1337638912679927846),(863,3449143),(866,3547447),(867,20856405592772658254225414),(873,3547457),(874,3252549),(876,14942340130748496445506),(877,2804215883863232135172),(879,3023177),(880,3481929),(881,2941257),(883,32039854985043497856811012),(884,591805464999363113123472277638),(885,14610298737421724516418),(886,756685010740740136),(887,864771401797632064),(888,1134987379439861884),(889,1143994578694602878),(890,963850593599782998),(891,15571017881),(892,153934379556886),(893,1441220604597878837),(894,141295700410421),(896,210015244607582),(897,12950091770787864870978),(898,819735405523927094),(903,194068164870192),(904,1035908187637710950),(906,15053034108739421585474),(907,3449191),(908,3481959),(909,8560329705974331129990),(911,37480722203628425615786028),(914,684627416702812184),(917,3481969),(918,1002799137054100239357063610372),(919,76473081297118850762326036),(921,810728206269186100),(922,83572548050968),(923,657604719426961424),(924,3121473),(925,12282208403),(926,77682819007700594435989673),(927,1040435979809554582),(933,88520953921552),(934,17114341545),(935,59378191638545),(940,139654017433777),(941,8560158547195238596744),(945,12101532530699741241369),(949,9408969986663605567636),(955,1035946675980648595),(956,77078356052789654884638742),(961,1441187619047702569),(964,83572547723273),(965,99516741582876),(970,66498889887485050399801476),(971,210560637919254),(975,123323420671528301392281666),(978,12148088979),(980,1265559328744988697),(982,1540278906014343187),(984,1540287703248216083),(986,1153061709319733421),(988,423386195406536724),(989,1612349146718330967),(991,10330568524684251570196),(993,1148557008368713906),(995,7674633757517434462344),(997,1540282755445891091),(998,8560113501852780404871),(1000,9371914347487110922366),(1006,9408663734191759048854),(1011,15089828501747556081668),(1017,1035926876180766772),(1022,4685896380920317272089),(1026,69825901232195),(1027,1035926878865449012),(1032,14610393324560650289196),(1036,99517749076101),(1041,1441220604597878829),(1045,810733703222796349),(1047,950367834143244420),(1049,188023401275414),(1050,227057674805342),(1051,32644834489234025563234321),(1053,1153060608666992797),(1055,9445872482560169492625),(1059,11437373169105750794247),(1064,23624130657),(1068,14905541226988472623148),(1072,7969880736940317376645),(1074,120960775856261),(1076,188023401332823),(1077,2892057),(1078,104465887043734),(1079,176473294159880),(1080,3468379737509561810952),(1081,108313439240333),(1082,9408812373322977894598),(1083,3383639),(1084,2097305),(1085,3383607),(1086,2287643984011888607240),(1087,279253415144636436),(1088,3416445),(1089,1396185707164590121),(1090,123709958054038),(1091,1071984270166614182),(1092,1261055728110739476),(1093,210015244574782),(1094,1396163716931960851),(1095,1010270297069634516180458315824),(1096,4685909891719199383574),(1097,3579091736498750930966),(1098,138003475005588),(1099,9445872506202152960148),(1100,12282257558),(1101,17114521753),(1102,3383679),(1103,84122774044758),(1104,4685909891718998056985),(1105,140204713017564),(1106,8707854093673433104436),(1107,436900843653111828),(1108,141295566454848),(1109,13208620918393929523270),(1110,1148557007965921468),(1111,990910679371653273),(1112,824258248483979412),(1113,141304357945408),(1114,141295700901952),(1115,9298023808193998979227),(1116,140204712886460),(1117,5608377720134768689176),(1118,20871651420),(1119,4058752123909970722864),(1120,572013784035213392),(1121,140204712984792),(1122,7969961812728524816436),(1123,140200014823574),(1124,140200014921878),(1125,463924094107836438),(1126,436900847076171846),(1127,8560329705973257527465),(1128,3514721),(1129,2892097),(1130,176478126587984),(1131,29319919473864323361112112),(1132,58035486812987758201766036),(1133,1044962122310688903),(1134,59243416400319521383055493),(1135,140200014946454),(1136,1860056471401144375),(1137,886420382019098321365909422143),(1138,571992890495336486),(1139,2398346971949840908296),(1140,84122639171612),(1141,17181769953),(1142,124809335308436),(1143,756688860037414952),(1144,1724939137671037008),(1145,1035886745147334704),(1146,1134991228737126452),(1147,1143998427991883828),(1148,1044934631164813448),(1149,226505905651792),(1150,262470492037476332793191841836),(1151,139100368904339),(1152,12617949331),(1153,77078245408419437031456921),(1154,120960708944025),(1155,5192923322692747408753945948192913),(1156,175934678769712),(1157,1139529467074683033),(1158,1049457474527338644),(1159,103366375415956),(1160,119989097627488584571437060),(1161,3416373),(1162,100617059377302),(1163,17114833128),(1164,972895730301034646),(1165,127554691555464),(1166,3383655),(1167,8191327264456335212694),(1168,9335052421375286984858),(1169,8560329678483520290951),(1170,9408839377325200162958),(1171,572013781887467568),(1172,15237582615368918556697),(1173,436900847076171798),(1174,572010484829126678),(1175,76471199355393227235000372),(1176,10939973686),(1177,9371635123209427206198),(1178,3210026236890128506905),(1179,118761349873797),(1180,1044959373397991630),(1181,138548666081304),(1182,120960776290509),(1183,1396185707835744294),(1184,180871340670984),(1185,1022608598670481767612419940439),(1186,100617461989524),(1187,10920940901734180765704),(1188,38387195238940657437827113),(1189,1441220604597764125),(1190,3449175),(1191,4685936913316963606553),(1192,732948758678933967724783665156),(1193,1333091880732508185),(1194,1148557007965921437),(1195,3449161),(1196,2892105),(1197,3837359667078345834504),(1198,3837359668177857462280),(1199,1153061709319880926),(1200,4685936917165254303785),(1201,7969808679346279424133),(1202,53332622893126),(1203,27649646686),(1204,1135034664614461636),(1205,138550679355445),(1206,106115020243117),(1207,227052842434582),(1208,1337629569448542256),(1209,1135034664614461573),(1210,194072325898302),(1211,140203706269883),(1212,62870636653085369849487502),(1213,1126024165750956215),(1214,3514711),(1215,824253301151514774),(1216,127558517030949),(1217,1148557009173881015),(1218,23623114846),(1219,194068164886588),(1220,3579091739246523301948),(1221,23623114844),(1222,990895282853224595),(1223,17181769943),(1224,3210048754887929675798),(1225,117661570228358),(1226,139102717714579),(1227,1148555905367113890),(1228,120960373129349),(1229,120960775782533),(1230,9371909852130196578344),(1231,175933739245628),(1232,1720444884026400823),(1233,31435650284601823887269893),(1234,31435023104310517017395208),(1235,3578983638010448625672),(1236,137454121574547),(1237,4686035980413466624029),(1238,3579082725450198777904),(1239,1153027619291414685),(1240,801727055402270867),(1241,193520556818449),(1242,9408839379524223475862),(1243,8560329705973257527431),(1244,103366375415972),(1245,869295345343234198),(1246,1134991228871409788),(1247,1477234008789426184),(1248,1477234008789426201),(1249,1441187618913329169),(1250,103366375415981),(1251,436899746087772168),(1252,869298644079460514),(1253,1477237858892300356),(1254,12101532525202183102489),(1255,76169411045732989051043988),(1256,4058770142156972343376),(1257,3984965147614998298672),(1258,99517748904069),(1259,103366375415941),(1260,99517749108884),(1261,17181769881),(1262,16980443329),(1263,1860056469454905382),(1264,7342628397935618048132),(1265,180871340654600),(1266,1153027619626958993),(1267,139654889193525),(1268,1157564757311471669),(1269,19647332181198187853430801),(1270,92368640614409),(1271,436887649513578516),(1272,3579082725447514095624),(1273,1139538264241578148),(1274,96768365985928),(1275,391851654179397652),(1276,4685909891719199383577),(1277,3449113),(1278,2629913),(1279,2398346971949840908308),(1280,153941762547737),(1281,1157564750667448373),(1282,1153061709319880894),(1283,153933305774085),(1284,153935184863237),(1285,1044959372122824868),(1286,1540340482491293783),(1287,8117414164280441471121),(1288,127558517104804),(1289,1337626268631859208),(1290,13614165527149926465544),(1291,1153061705090981983),(1292,118761685811348),(1293,1013416029299310728),(1294,210015244574814),(1295,4685968447862150398000),(1296,3137895),(1297,2097377),(1298,15503769766),(1299,631419243692872868752778404002),(1300,15101255873),(1301,8302007728900404797638),(1302,1153027620096721041),(1303,2097383),(1304,15503990977),(1305,4058770142157374799920),(1306,1071984270166646959),(1307,972895731105456151),(1308,69521019978091384634785926),(1309,21104029996760417319555382555177254953),(1310,76473118397787979639717957),(1311,972869339471618183),(1312,7969808689242353901701),(1313,70427898931847431449682068),(1314,968374536138596406),(1315,972865490711134341),(1316,1892568),(1317,9445602261084633686176),(1318,1585335794821480477),(1319,4685936913315822444552),(1320,1044962122310148135),(1321,1477237858892283912),(1322,1148557006153900192),(1323,17114603673),(1324,972892981387763865),(1325,124807187701924),(1326,124806717800596),(1327,9445881521095975510191),(1328,1143993478645424169),(1329,13208364209916567281702),(1330,3837386676580274069545),(1331,7674638256168252801159),(1332,9298023808193663434908),(1333,1153061709118161007),(1334,131403921899695),(1335,100617462079638),(1336,4685968442362645954608),(1337,968389374981496855),(1338,100615380787239),(1339,13577375654783514107952),(1340,140204713033950),(1341,77681785940487368946647176),(1342,100617260679231),(1343,999899734335553686),(1344,9445602261084432236694),(1345,684626311486185496),(1346,77380661434328480908484770),(1347,15101264065),(1348,104465887043719),(1349,1139534415280095380),(1350,1139516821281816738),(1351,2097367),(1352,1153061708312854707),(1353,972892978166177925),(1354,864770297587703849),(1355,972878135564640404),(1356,9445872513899606802629),(1357,9298194926832661831741),(1358,887308094182588581),(1359,140200014921881),(1360,17114661089),(1361,9445881505701738938530),(1362,5132021616057103316909369468330004),(1363,1657456061760471088),(1364,14647012062339038109700),(1365,1720444883154198590),(1366,1139540462862303411),(1367,1130522268155822230),(1368,1261023840260128773),(1369,175926223011881),(1370,154485075001366),(1371,7464233776522854857858349510787138),(1372,3023129),(1373,7121262956098378498064),(1374,1396149973036507155),(1375,106115154460822),(1376,118210453495989),(1377,88514981232656),(1378,106115690905654),(1379,1076465875937460389),(1380,13577299091389214629929),(1381,990910679371653277),(1382,9408884439712303276198),(1383,9482775003198496850098),(1384,981897982156210240),(1385,14563328024),(1386,1144034165945630846),(1387,1153060608667033757),(1388,1657454962383061072),(1389,53199119357155448965939336),(1390,193520556802125),(1391,202317321011280),(1392,1860047126223708198),(1393,1153061709319749815),(1394,10847144917140509089798),(1395,122113314174702019414515753),(1396,119687567288490562035482690),(1397,12101532530699875459097),(1398,19949194611138482535448580),(1399,108312969494662),(1400,10920940888539839766533),(1401,9297974246605583335548),(1402,10367538570177045381128),(1403,31433842382078812268691464),(1404,968378385771675814),(1405,1720444883154100286),(1406,76170591758970140002320532),(1407,194065480204296),(1408,421967749342159459622661945971799740268548),(1409,981902380337037398),(1410,31435650401719606072344584),(1411,3837359668177857445896),(1412,31434469665959508711882777),(1413,210560839303228),(1414,10921224649951181832200),(1415,115461875736729),(1416,16980435169),(1417,571992890495336470),(1418,3837283092686849622024),(1419,1153061708313116865),(1420,106115154485405),(1421,89464348038150891455676424),(1422,115461677083684204045934686),(1423,7261652348774667755357265938145318),(1424,10367538566328553340936),(1425,1477290092405784584),(1426,10920936388788704559140),(1427,122408425186410819356295234),(1428,119688342092277903713206338),(1429,14765711508),(1430,140204713017532),(1431,163279154626568),(1432,31433842382079911780335624),(1433,1072087508490773752373961760776),(1434,2109610787560103620623638798213128),(1435,123159329734855),(1436,11363487112520941248532),(1437,12617949347),(1438,138000857333908),(1439,154487894032464),(1440,3579091732646768836616),(1441,99515802632220),(1442,869294244891959444),(1443,292768064666525718),(1444,226503757905968),(1445,972892981387763859),(1446,12752183459),(1447,9445881521098660233422),(1448,572017632325910620),(1449,66498484090639526938181777),(1450,815249400767201437),(1451,1144052858851360960),(1452,6493974569610130817159),(1453,11474343210751126437896),(1454,139654017458350),(1455,1396172513696210991),(1456,252559716987521837668862312452),(1457,1071984270166999166),(1458,1148548762434330850),(1459,17181630617),(1460,193520556818524),(1461,100616454529047),(1462,9445881521098123124919),(1463,17114603736),(1464,756688860172288040),(1465,16980385945),(1466,1139534415279980692),(1467,4685959440663499751504),(1468,1265571975410614320),(1469,126457663250569),(1470,17114529985),(1471,7969817696441138839687),(1472,463924094242095191),(1473,1148557009173881022),(1474,8781695141205171814550),(1475,16980312257),(1476,227056064118871),(1477,7969961814377993674887),(1478,13577290084191100600337),(1479,8486475169637499846790),(1480,1144041311764406441),(1481,118757524643975),(1482,24025817167),(1483,1720444883556876350),(1484,4058752123909836505136),(1485,995348850271772694),(1486,972865490711117959),(1487,77681453772978409201369223),(1488,1134986279256858705),(1489,100617461899397),(1490,13614192579538177277990),(1491,1008926177124515936),(1492,16980025501),(1493,15839584452),(1494,13577844030244272078917),(1495,824251100920053800),(1496,12148162693),(1497,118761685827734),(1498,815243901531111464),(1499,127006882062471),(1500,1724939137402593318),(1501,9408979009256157520034),(1502,8486358058452854882472),(1503,6004046380725060558775057798996004),(1504,140204712665245),(1505,57430728741758966143418408),(1506,15973802081),(1507,16980304065),(1508,9445881505703013925021),(1509,7121298999747663904913),(1510,1148555358832697534),(1511,4685936913315822510097),(1512,227054990180374),(1513,1035925232349929606),(1514,3837386685927330594824),(1515,1153060608667295932),(1516,4685968444013859700798),(1517,5679701156506113995354903299694612),(1518,100617462063261),(1519,972895730301067399),(1520,100617260425255),(1521,563003285842878486),(1522,17114521793),(1523,1540278906014588953),(1524,137454457340082),(1525,120960776290437),(1526,887312492832915590),(1527,1261037034668236822),(1528,127006882062505),(1529,14094123190072522817588),(1530,14094352873653518712894),(1531,1761385),(1532,100617461989533),(1533,175926222954541),(1534,103366241099924),(1535,981897982155882520),(1536,8560239617486827618436),(1537,9408979015305954599074),(1538,468427693735067656),(1539,108202919607636518030991401),(1540,1139548160517439645),(1541,1139548710004695209),(1542,238048629981232),(1543,1044931881915957381),(1544,17181638825),(1545,864795044384989340),(1546,972895731106570390),(1547,119687567288493311217205314),(1548,1396163717401862163),(1549,140204712902846),(1550,972863841443676296),(1551,17114661057),(1552,1071983720075411495),(1553,4611978786491718869014),(1554,1441187619047546897),(1555,140203303641304),(1556,17181712537),(1557,3579091732649453518896),(1558,15101075609),(1559,17181761752),(1560,1769577),(1561,193529012559952),(1562,4665489062714444731483098988069012),(1563,9445881507353825247377),(1564,999917878962176135),(1565,77380661434355418943291554),(1566,999917878962151559),(1567,16980386007),(1568,14899929223),(1569,8744680027829260558468),(1570,9445881507354093748381),(1571,1148555909662572775),(1572,2097321),(1573,140753394925765),(1574,9445872500154839007380),(1575,153933305790481),(1576,3800421130838347161622),(1577,14093884482798926438455),(1578,1384601),(1579,126458737123534),(1580,77682818935626505307496596),(1581,120960775782547),(1582,76473118397796776538341508),(1583,127006747828393),(1584,1153060608667254995),(1585,1396185707835744278),(1586,1657385142991724561),(1587,138554371571901),(1588,999919528296767623),(1589,10921224649951651635208),(1590,15503917225),(1591,2695489),(1592,999919528296767638),(1593,100616455241875),(1594,8560329682331811217544),(1595,1396163717401862169),(1596,1860034479021023257),(1597,238048629981225),(1598,116011228913814),(1599,1139534415280095428),(1600,1040432131183288470),(1601,99517749035161),(1602,117661570228361),(1603,77380587633858430155210914),(1604,1540300898059345942),(1605,972880885753053337),(1606,572017632728588375),(1607,1396172513494884393),(1608,37782953658532082238308398),(1609,1013428675696337044),(1610,1441220604597608465),(1611,59489240893207201812493318768545947689),(1612,1148555359906439358),(1613,1400655222401368105),(1614,13577290084189959888937),(1615,123705326993544),(1616,8486358058453056209064),(1617,12101532543345400348740),(1618,1860034478551121945),(1619,33249297426066786541158425),(1620,1892577),(1621,89464347790445215167488017),(1622,1720444884026662999),(1623,1261030437329993745),(1624,8707908162161353261224),(1625,1400679964231917606),(1626,116010624778388),(1627,4685941425712683999270),(1628,16980443361),(1629,572014334193418278),(1630,1657385142991986736),(1631,1540282755446136851),(1632,1769641),(1633,17114603735),(1634,633894820470041538924245221536),(1635,4685864843627626627097),(1636,139103322169477),(1637,104465886920857),(1638,154488296628246),(1639,1585336894333091927),(1640,15089914069593136472110),(1641,623979815102177205570130706585),(1642,623989487689483386902231416985),(1643,11437553339481809412137),(1644,2535563670948496279326200072478766),(1645,103371127291150699915436119),(1646,1540287703248461831),(1647,10920940892388331913241),(1648,981897982156111924),(1649,14905446628856040898589),(1650,14905446628856175190060),(1651,28790497374),(1652,69825901371479),(1653,1135026966690889852),(1654,103366241173657),(1655,1860047126223708247),(1656,69825901371486),(1657,106113677393948),(1658,572014333119815688),(1659,972865490711117847),(1660,31133418838714712636858376),(1661,2072801),(1662,140200551743650),(1663,14905446628856040955950),(1664,6198808639032118452264),(1665,756693258352263196),(1666,103366375415977),(1667,6494042131851214160008),(1668,34730280319139297086324912641604296846),(1669,626464157218677832465591206033),(1670,105015642783906),(1671,9445872504003532390573),(1672,1040432130579153043),(1673,6641507992001781465140),(1674,13577375654783513796655),(1675,8523413693228685508742),(1676,76775349875234925918404774),(1677,9445881522746383933623),(1678,4058752123909836242961),(1679,8301859076023881072764),(1680,14130701413602044723238),(1681,7969700589106596290696),(1682,70125593671962976278880422),(1683,1157552110109532310),(1684,17181761705),(1685,233104988758078),(1686,1139538264241578153),(1687,8486186890875252695064),(1688,9445872497402972487837),(1689,84122774044726),(1690,1148544913740521641),(1691,9297920205609078169724),(1692,9298203972521199763620),(1693,1135034664614199460),(1694,6678505071188846551193),(1695,3023169),(1696,846776247426293908),(1697,815247201408360596),(1698,127254679916888010556358663),(1699,1157551556527964224),(1700,1540340479806595097),(1701,810732055700734004),(1702,70126220951341720818466953),(1703,202864257908784),(1704,140204511576257),(1705,16980385961),(1706,292768062317445137),(1707,175926223028271),(1708,1265568675265036296),(1709,815249950523097250),(1710,140204511338591),(1711,8523413693229625057431),(1712,1040449173949063319),(1713,1143998428126150782),(1714,70126183859670450447646854),(1715,170435509936150),(1716,194070715285591),(1717,1135007721545826428),(1718,1040432130579267720),(1719,1720502059772158039),(1720,292766962805800977),(1721,89162190343223924555874370),(1722,436900845264027665),(1723,837766848812695697),(1724,6641535013599545688116),(1725,56630687752199),(1726,100617461874836),(1727,1153061709319823535),(1728,12101532540045724098568),(1729,1144041312301203553),(1730,77380587633858429014261917),(1731,17114833065),(1733,1477234008789426193),(1734,1153061709319626942),(1735,17114833127),(1736,8486312991664819068980),(1737,1914090321752105008),(1738,8486367034860347514944),(1739,3579091711206292094993),(1740,15502729255),(1741,16980435137),(1742,633894820470041541673359917224),(1743,792359005804077699460625760304),(1744,131407076245671),(1745,837764099563708551),(1746,8560329705973257265287),(1747,1139537709518815256),(1748,631419546256495266526410383522),(1749,237503035269214),(1750,9371990951566763212966),(1751,4058752127205888016406),(1752,680095226618126356),(1753,12953510051),(1754,999903581216817175),(1755,1139538259275137048),(1756,562197982444318001863881122544606683578423),(1757,9445881522747927412910),(1758,972878135564640392),(1759,2150098845719558045365482201071620),(1760,9408843893572164190248),(1761,684616969798557720),(1762,633901773380113484906470146216),(1763,172881056005580874058975753119666848972804),(1764,1261030437330010119),(1766,14906410421716555120693),(1767,1148545463831945391),(1768,8486258948469290623016),(1769,468412845831389201),(1770,1130507972356915350),(1771,17114652879),(1772,628943666177924523570945712254),(1773,3837386685925653028889),(1774,463918594066292761),(1775,3210026236889792905241),(1776,11843201538727361036295),(1777,17114833001),(1778,124807321936022),(1779,9371770231199187894398),(1780,1153060608063275196),(1781,77077581330114941900103842),(1782,139103724642473),(1783,69825498636310),(1784,1153061709319733357),(1786,194065480204308),(1787,990910678431998085),(1788,1139532215585407016),(1789,1044959373129613445),(1790,8523233532201361793186),(1791,14906410433264178700341),(1792,8117414157133615865989),(1793,8191286718314249896081),(1794,14906410433264178700348),(1795,127558852354181),(1796,574474000446768720772995268740),(1797,574474000741979680196495859848),(1798,6490685541977482505021461624832004),(1799,304927730980632773749314961899664167903374),(1801,4685909891718528049172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544196,get4 s2544196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28926c4c4b3185d 0x7bc6a4c8771a92 0x44c33e887b05ce 0xf7c3978bdb0e5e) (w 0x514435898a97b7 0x384c3f58c030996 0x300e08987a70fc2 0x16041f080051479)) (q (w 0x15c41de84411326 0x7bc2a38583144a 0x21ec37082e7147b 0x1efc037867d0d06) (w 0xf7c089848b1806 0x2a965ed8aa50e5e 0x367a5edc8771911 0x200434286390da2))) (q (q (w 0x1fbc14d8cc7028a 0xf7c55287d50226 0x190c6c44c038e5e 0x25bc6cc8494998f) (w 0x21dc66387f7125e 0x300c1be87bf0cfa 0x44c1ef8aa50faa 0x1a5c00043df8e5e)) (q (w 0x2fd23dfc6ab0caa 0x2892497c35309fe 0x7bc3a0894d141a 0x24bc3a386c5127e) (w 0xf7c588877d0eea 0x35bc3be472f8e5e 0x3712497c3df1622 0x172c26585991a1e)))) (q (q (q (w 0x16ac22b8581199e 0x23442a38583178a 0x24bc3a187450e56 0x1cbc6f686430ede) (w 0x1cbe1ef8b110efa 0x36da497c4f11b09 0xf7e1ef872f0b06 0xff40088015074d)) (q (w 0x250a397c3bb076a 0x4447064943841e 0xbc2506c0d701be 0xf144384aa580aa) (w 0x42453a4bf580be 0x1a9c0a483890cb6 0x372253ac6d30d0e 0x4445fa4c038222))) (q (q (w 0x3fe0e980fe97eb 0x250e3c889430f35 0x23b4175802f1c15 0x108c0998d170bba) (w 0x1f042f48d27041e 0x161c65c848b1016 0x17a2644c8771912 0x1b42663c5871a4e)) (q (w 0x283427f8ccf99ce 0x10b440788031016 0x34c6448109198e 0x32262c38cb91bda) (w 0x32e44058d61198d 0x13fc4c24ce78b0e 0x122c644870719ce 0x13fc35a4c8987be))))) (q (q (q (q (w 0x132c278879b1286 0xf7c06e8cb91912 0xb1c11546b58b0e 0x1a1435186d1058f) (w 0x1bc2c081490d06 0x28f44a949438536 0x255c3508a3d8fc2 0x122c09f8a0d0d9a)) (q (w 0xa6c427882d07be 0x20743f089430fc2 0x322635a83df1622 0x1f6c3ec8ccf1419) (w 0x1b4c5064ccf89fe 0x2c1c29883a30e26 0x160409f84ff08ae 0xe8e27f889d0e02))) (q (q (w 0x23b413585831301 0x2c1c38983af0d4e 0x115c2c086950a62 0x205c3c9864d09e2) (w 0x34c2ad8ccf0746 0x1c0406b80df01ba 0x4fc08884ff113a 0x13fc4b343a397b6)) (q (w 0x322435a83df0746 0x263439643a39b36 0x213c1858cff1c02 0x342c13489350346) (w 0x34c6aa875f0346 0xb7421680d701be 0x3743cd84f10f82 0x44c6f6881d06a6)))) (q (q (q (w 0x1a8c3708a3c8d6b 0x1bc631829b0d82 0x241c43947018fc2 0x33cc0c3826706ba) (w 0x121c3cd83390f82 0xce456b86130bae 0x122c380881d1152 0x13c408980d30bfa)) (q (w 0xe8c35a80dd0f36 0x259a35acb1107be 0x1ad427f87019252 0x16043b143a38746) (w 0x2bb43ea80250d6b 0x37bc0848111198e 0x115c298870b12ae 0x2c443fb84ff0fe2))) (q (q (w 0xc6418785b48e5b 0x254a187ce050536 0xbc43a981ef053a 0x1fbc3218363107e) (w 0x331c28287d5061e 0x1a9c5ed81090222 0x14c438987070da6 0x1eac3f887fb08ae)) (q (w 0x2c443fb872d09fe 0x2c446f787f6861f 0xf7c18787ed0226 0x11b4397430f8746) (w 0xb7421680fe8747 0xe40178c7481ff 0x357c09986f311da 0x16d62c38cc7025a)))))) (q (q (q (q (q (w 0xb1e36986a7058d 0x1c4c4e0848d0a61 0xa6c4a182c70dca 0xb1e2c0806f08ae) (w 0xce4396c1a5073d 0x1fac16388b5104e 0x21542fe848b0b6a 0x3743d184f11622)) (q (w 0xc3c1ef80d30fa6 0x2441a58e0e8b6b 0x82c67f80b5126a 0x8fc13482a50f8e) (w 0x1d9c0d18d0b013e 0x16c02f806b0caa 0x1f1e41e88630fa6 0xd341a88bfb0405))) (q (q (w 0x1b443898c7705ce 0x1a1c43d88770dc2 0x52433e86830d0a 0x44c431855b0f8e) (w 0x37b441388550442 0x34c2101c4f11622 0x17cc21285831bb2 0x2b5c3098de9030e)) (q (w 0x22d44138339034a 0xb1c27887d30bfa 0x35c06f82030fd6 0x1e8c0698b1110aa) (w 0x16d440a83df01ba 0x2cfc0a44203861e 0x16f42918a788b6b 0x80e6c782028f8f)))) (q (q (q (w 0x3382439c4ed19c1 0x1ed4551851b0b46 0x20043d585fd114a 0x21ce26e8872920f) (w 0x18e43e38d7f120e 0xc3e101830f1002 0xdc324867501c5 0x17442cf881081c7)) (q (w 0x1bac14784530ba6 0x19d60d18d0a851f 0x100c298867915d1 0x331c084892c8807) (w 0x1f1e588877d08ae 0x18424a8045134d 0x4642484061878a 0x160401289a28233))) (q (q (w 0x21dc0308118804b 0x18614d802509fe 0x1843938dc31591 0x1dbc6d3858108ae) (w 0xb74588877d0f8e 0x18618783df0f0e 0xd4c27f887b1b71 0x161c6f6877511f6)) (q (w 0x1df422b878709fe 0x235a08cc7731622 0x9408b80c31b8e 0xdc14d83531122) (w 0x2c723e3c45709fe 0x13c419c86130b06 0xd5c14748118c86 0x1cac6e182830c46))))) (q (q (q (q (w 0xdc32785310e1a 0x160422b84ff0f02 0x7d44b7428f81c2 0x20443b4828f022e) (w 0x21dc44e8431197e 0x1df43e3877509fe 0x1dbc47d87811622 0x115c3c384ff0232)) (q (w 0x1843b98b110efa 0x186187877107be 0x46622b829b1855 0x1d42030cd8f00c1) (w 0x34420fac29b053e 0x1b4114428f823a 0x104c21d8010861f 0x8ac34f82c887bf))) (q (q (w 0x56c0ab805b01a6 0x1a7e2c1856c8863 0x1f1e26e846d0901 0x75a408c123118d) (w 0x3743dc41d78042 0x235e2ef82ea8f73 0x1782483c4b7170d 0x31243ea492d88da)) (q (w 0x259e2a484889287 0xdc61b883770585 0x441d58107090d 0x1cbc1fe80150016) (w 0x63c463496f8b46 0xe361b58c1b071a 0x26062f88379190d 0xf0c4d1cd590295)))) (q (q (q (w 0x25064a083e2941b 0x156251ecd670ae5 0x13b456a4ad788f6 0x73419982d295ab) (w 0x7dc32f42d38392 0x2c1e2eb8c7e95d3 0x2c4625984e51899 0x1f1e2f98a990f8d)) (q (w 0x2f5c3098549160d 0x318463f454989ca 0x25be272872f12de 0x13cc00883fd0755) (w 0x31fc4ca88650bae 0xff6272872f12de 0x152625985491971 0x25be2c0857b0fc5))) (q (q (w 0x2b9a54cc57b103d 0x134c2994ae799c6 0xa341c44b0788a2 0x2b9e5738351051b) (w 0x2c763d18ae30f21 0x25d2146c3550519 0x1eaa4bac52d0696 0x26043194b3b9676)) (q (w 0x2f5e07e84869303 0x2f6e07e81231161 0xe2c1c2829719c9 0x18e0318ab097f7) (w 0xc6618c82930715 0x1f0a558c2b91795 0x134c26b4bcb856e 0x14b4267844e89af))))))) (q (q (q (q (q (q (w 0xd446ab4c4d8a62 0x1b645fd8ce318c3 0x244608a891098eb 0xeca643cce317f5) (w 0x32261f183dd003e 0x102464486d5182d 0x124c326440987ba 0x28f2038c0710cce)) (q (w 0x1c2246c3bd091a 0x33741ee83e3003e 0x15d200fc0370786 0x1c62318b370876) (w 0x124e36c8cff17f5 0x2fba2bacb0718e9 0x115c56f46678226 0x2b7e0968de6947b))) (q (q (w 0x27325f7c0610efd 0x16b43dd49cd8786 0x333e27b88688f77 0x1b6a66ec5ad19dd) (w 0x8ac22981f9004e 0x132236dcaeb12a6 0xb4c3d544c988da 0x5142828c8685a7)) (q (w 0xf0c3d88200990f 0x339e1d28bd08403 0x8ec14884051a29 0x19342828a068477) (w 0x10ca677c6950d32 0x281c32a4433853a 0x4440868a078a0a 0x153e2a782d899e7)))) (q (q (q (w 0x27fa119c27b0465 0x24741004cff8516 0xb1c4f7420190ee 0x343e08489409a17) (w 0x1f5a688c34f11f9 0x57268ac7eb06a6 0x17a23a5c05b0e96 0x24da315c5870c56)) (q (w 0x2cb2693c46b0952 0x17a454289b90a96 0x2a1663e849e8a97 0x247c1a584f70c45) (w 0x1cbc240491f85e2 0x1282698c46b18fb 0x28ca6abc4a9026e 0x1fa2519c29b0afa))) (q (q (w 0x160465e4d598bc6 0x359e28a8bc89ac3 0x11961f883f508c9 0x14f269fcd3f0b9d) (w 0x136c2a081b108ca 0xdee142837a88cb 0x136e0e681cf0bc1 0xbaa6b7c29d0c09)) (q (w 0x72c6fe46518ca2 0x5726bfc5470aee 0x1bc57f4d858106 0x132626f84c895ff) (w 0x512651c57b1945 0x197a00dc1490036 0x2d1a1e5c1ff0796 0x6c32b4d8986a6))))) (q (q (q (q (w 0x1b3443d89fb157a 0x130427a4d998d92 0x1202260c489090a 0x106a6cdc72f09c6) (w 0x297432e4d9f8bbe 0x13341f54da783d6 0xea41d5849c9b6f 0x1abc39085a09b73)) (q (w 0xc7447482d48b43 0x1552390c2c50616 0xa145c24dc38b06 0x1cfe11f82130e7e) (w 0x35826e2c3170705 0x19825d2c57d174a 0xcd41cc46618786 0x4240698d7c9b8f))) (q (q (w 0x38226e4c1490296 0x83c11a87cd00fa 0x33340a2428f851e 0x3502666c0dd0f9b) (w 0x73c2b94dcb9392 0x145c6704dd98396 0x9046694de78a3a 0x334e12581c9039a)) (q (w 0x8c46b2807f0569 0x72c0e4800f0482 0x178c3e7407f848a 0x1fe2c4807e856b) (w 0x123c66982b50e65 0x3c00480130962 0x17f42c18d3a9acb 0x34ee0e781c90482)))) (q (q (q (w 0x240098a450e09 0x334c3d54a45801e 0x1b02669c5fd0bc6 0x323c14d85ad1b26) (w 0x162452486ed0e22 0xd4c00780090026 0x30fc2f687c10af2 0x291652287d30962)) (q (w 0x9140e58d831449 0x334c52287ce9b07 0x2400986ef1aca 0x34cc44c4a45801e) (w 0x3c00480130e0a 0x7240e68c8299a7 0xb742ad807e9acb 0x162c3764de999a6))) (q (q (w 0x1bbc66983531bd2 0x162e0098009001e 0x37143e78ccf14f1 0x1b241e185650b56) (w 0x1b0c43d871912fa 0x29143de8c8f0d82 0x3594399858b0de6 0x1bbc14d857d03ee)) (q (w 0x25f600780090026 0xad4522c6391b75 0x156c122897d0696 0x3594399858b0de6) (w 0x3c00480130eda 0x25f403f87a692fb 0x1fe3b6855b05ba 0x1c124bec29b0dd9)))))) (q (q (q (q (q (w 0x162c379807f153e 0x4c004800f039a 0x230c68c407f8eda 0x1f3c25b8583144a) (w 0x72c03f87c51a76 0x1fe3b68245039e 0x1c6a2c5c46b09b5 0x1c6e0e781cb001e)) (q (w 0x141a2c5c5f10b15 0x320c3d545078e06 0x2a7e2358b8e8e07 0x4c37a889f0956) (w 0x156c3b6800f0012 0x334e2c487a6999f 0x33ec3e98ce90f81 0x178c3e784b7091e))) (q (q (w 0x192a667cccf0eda 0x542325c1f70786 0x2dac5e84d1988ae 0x1c0a5b5c89d1116) (w 0x1db40e481cd199e 0x15e46038cd28e07 0xc2c18b8b3a999f 0x73c0e48a109a77)) (q (w 0x2b2459987309423 0x115c669806f0536 0x16ac2bc837d00fe 0x2e545108afa9667) (w 0x2e561a98d2a95f7 0x103425e84931675 0xe144c585310616 0x1d1c3a286d311a2)))) (q (q (q (w 0x2e5439585cb1116 0x16b41a987c90f6e 0x32f2206c57b08ae 0x2bec20644939a9e) (w 0xd4c2d684930522 0x28442d4440d8af6 0x162453c84bd8aa6 0x1f260e781c90482)) (q (w 0x250402d85891235 0xdf403f89310212 0x270463783889237 0x2c9c42c49318536) (w 0x25f64be84929423 0x103438281371131 0x103600780090026 0x44c38d87790e21))) (q (q (w 0x29e457187051666 0x122c27f87d30c72 0x1fc00780090026 0x1f4a3bcc4f706fa) (w 0x4c3bc86f50b16 0x1c44206800f0012 0x4c00487790dea 0x24c4376440d801e)) (q (w 0x15c42bb8587077a 0x72c00780090026 0x22661be807f039e 0x4c2bc858712f9) (w 0x136a498c00f0012 0x125e2f888c3092e 0x16ac4988dd9060a 0x1de437a840d1132))))) (q (q (q (q (w 0x91400780090026 0x376424b87d2881b 0x16ac49886230e36 0x162c37a44979132) (w 0x1c445cb87d310d2 0x1c1c43b889d092e 0x24009840d0a62 0xe12206c457001e)) (q (w 0x1f3c38986d31a76 0x2d0c16b4497881a 0x1de60e4800f039a 0xf0c685891b0f4d) (w 0x21ec2bd845718ee 0xdf403f86fb0d92 0x2caa434c40d0f9e 0x21a437a81c51402))) (q (q (w 0x132c37d86cd13f6 0x262c22b853109ee 0x1f3c1be807f092e 0x3c0098009081a) (w 0x1bec3bc87aa8df7 0x1f3c24b898b09aa 0x2b3c182440d881a 0x1c6c6ec898f08d6)) (q (w 0x1f1444c85ab1262 0x9140e781cd081a 0x74567898e881b 0xc1423581cf039a) (w 0x9140e7801d1bb2 0xd4c57c8704892f 0x3c00481cd0026 0x12f237dc34b0396)))) (q (q (q (w 0x1f4c2908c1b0b06 0x73c0e482410df6 0x1de620687c50696 0x1de4434c5830e35) (w 0x27dc38247798f8a 0x1eac16b8b4d01a6 0x3c00481cd0026 0xf0c1be807f0392)) (q (w 0x1f4c52287cf0bc6 0x156c206834b19d2 0x1e9a0e6c2450ef2 0x11044a0806f0f92) (w 0x315c24e8109077a 0x12a42358521171e 0x15ec1be807f08ae 0x73437a86fb0fa6))) (q (q (w 0x103400780130012 0x155a0e6c7790ab6 0x36cc382440d95b2 0x1ecc00780090026) (w 0x375c4c946fb839a 0x72c0078d83144a 0x1de433087108ef3 0x122c00780090026)) (q (w 0x72412084bc8f93 0x122c3bc44bd839e 0x44c38187c50ef3 0x1c0a3e4c6fb0f92) (w 0x1c443768a5300de 0x15e42c18589075e 0x18042cc84bd0aae 0x1c24385888112ae)))))))) (q (q (q (q (q (q (q (w 0x1f3c18584d50a56 0x1eac169878b1676 0x72400780090026 0x7343d98457039e) (w 0x41c3038b2a8393 0x2400982410692 0xce415a42418496 0xb1423584db0482)) (q (w 0x6bc39b4241827a 0x18fc145829d0736 0x7dc3e9834b12a6 0x1c443768a1d191e) (w 0x4c25e85830b12 0x2912169c00f0012 0x20d464787d30696 0x27041de8a250e22))) (q (q (w 0x72c00780090026 0x31243d34349848a 0x90416986430692 0x1b14353889d12ae) (w 0x14ac38987070e16 0x1bec0e687b308ae 0x4c00487c90dea 0x1c42120c1c9001e)) (q (w 0x1f4c6c1859916ee 0x4c32188ad0c2e 0xb4a1a4c00f0012 0x1b7436286a7113a) (w 0x12041d78a530dca 0x1bb4254846b00de 0x115c1a484bd0b12 0x1bd437d81cd0f66)))) (q (q (q (w 0x3c00980090f92 0xad40e442d38996 0xce40838b2a856b 0x1ecc26582d3056a) (w 0x243e486f5039a 0x724162800f0026 0x1f120e4c241027a 0x1db438184b11492)) (q (w 0x15ec24b87c48483 0x1bd412081c90af2 0x3c00980090f92 0x12742b38b168393) (w 0x11ac007863f0952 0x3c00480130dea 0x72427b81cd0f66 0x376c3814241897a))) (q (q (w 0x160c2c487110dda 0x3c00480130482 0x90625e85790df6 0x315c26d83f50bf5) (w 0x360c15ac46b0496 0x9043e984ff0dea 0x13dc00780090026 0x1b8c4e042418392)) (q (w 0x16241de86ed199e 0x12a4321898f093a 0x360c38887030b5a 0x1f4c27f86f508d6) (w 0x1ecc00780090026 0x72427b86fb039a 0xdac52241c98482 0x9142c587bd0ef2))))) (q (q (q (q (w 0xd261ab861e85a7 0x1ecc12082d30391 0xa6c57b41c9839a 0x9062738488839b) (w 0x92c15a85090bf5 0x288a125c46b09b6 0x7243e082b58c8a 0x15c4613830485a7)) (q (w 0x12b41cdc583144a 0x1f0412281cf0396 0x2d3a0e5c8690392 0x3742cb41cf8bee) (w 0x125e31e8a22848b 0x28ca26dc1c90f82 0x16cc2b3c5031922 0xf0c2ca834f06aa))) (q (q (w 0x1f4c3de85ad0b22 0xa6c69d84db0496 0x12f42bc85890dda 0x7243e087b70f9e) (w 0x72c38882d30dde 0x33ec00780090026 0x51a004c1c90f82 0x15dc388400f807e)) (q (w 0x12ac5ff41c983de 0x2fec18d8ce48397 0xb4e31c8a8e8497 0x36e225ec639131d) (w 0x2429084db8952 0x162e2c38e088aef 0x355a303c4a90941 0x1bee00483ab0752)))) (q (q (q (w 0x277c5cb85ab0391 0x241d483ad14e2 0xd4c1c486c9113a 0x129408486f88393) (w 0x1b344fd81c909ee 0xeac1d4829b0712 0x15dc37983530012 0xb920e4c6fb0e0a)) (q (w 0x13dc26d47038d7e 0x15ba3bcc0090edb 0x2e5c2d587110b0e 0x241d483ad0c46) (w 0x1c0e08487028c47 0x12842568985174d 0x1d043a288d10e06 0x72437687790c46))) (q (q (w 0xfe437d870506a6 0xeac1f783f30752 0x7262bb86f30012 0x129627b81370949) (w 0xfcc1f781c90395 0x12820e5c00907f2 0x2ffc1d583a9024a 0xfe41f983ef0392)) (q (w 0x227a0e4c1cb0012 0xea425041cb8916 0x12ac0e580090756 0x15bc14085c68397) (w 0x12a424245778ae6 0xadc4e482d48c47 0x1de62c185768e07 0x241f983a9075a)))))) (q (q (q (q (q (w 0x28a4568478b8c32 0xfbc1fc83f30392 0xb7c30d47b38012 0x1cdc0378457053a) (w 0x1c940e48ad113ca 0xfcc3d98ba70396 0x15f400483f907de 0x1e2c3888c490dda)) (q (w 0x91c19985fa8397 0xadc6508d9d0bc2 0xeb462481cb0e0a 0xfcc0e48ad10756) (w 0x186400483ef07f2 0x2b420e5c78b0696 0xfbc1f981c91582 0x25a216fc00907f2))) (q (q (w 0x325c37647378bca 0x1d0436287170b12 0x13dc2bc8a1d0e8e 0xeac1d4849d0bda) (w 0x1e2c38885ad0012 0xe9c1d686430e6e 0xfbc1f981c915a2 0x1c140e5800907f2)) (q (w 0x190c4b441cb85be 0x1bb416fcc490b12 0xe9c1d682de8e6f 0xfe41f981c915a2) (w 0x36aa16fc00907de 0x42430347b38d8a 0x13dc3d9460785ce 0x1bb40fb860709b6)))) (q (q (q (w 0xeac1d4870505be 0xb7e004878b0e22 0x8fc22b81ed0819 0x1c9c09b82f10436) (w 0x28a45d383a7075a 0xfbc1f981c915a2 0x15f4110800907f2 0x16b41a588350e22)) (q (w 0xb7c0e5878b0e22 0x2b441d383ad0e6e 0xfe41f783f30392 0xea416f84a50012) (w 0x18820e5c0090756 0x128408482df8f2e 0x1c140e583ab0752 0x1c420e5c0090df6))) (q (q (w 0x12a40e5440d8ef2 0xe9c1d689688397 0x155a252c00907de 0x1db40e544db8b52) (w 0x317c37641cb8012 0x72c5f286f28aaf 0xfe41f981c915a2 0x85a0e4c00907de)) (q (w 0x2d0c24341cb8b06 0x1c42303c4cb09aa 0xe9c2bd85810aae 0x22f417345578012) (w 0x1bc45d381130c0e 0x15b448b8aa10e4a 0x161c2bb870503de 0xe9c1d6858b1a2e))))) (q (q (q (q (w 0x72458183ab0752 0x241fc83ef07e6 0x12962c484a48b17 0x2d3a37dc58912d1) (w 0x19842f8863909ee 0x33ec5d38ce90de6 0x162c3888113094a 0xe9c1d58b0f0e4a)) (q (w 0xfbc1f981c91606 0xe42252c00907f2 0x181c22b895b00b6 0x33a437987c30de2) (w 0x162c38883c3075a 0x2c0c1d383ab0aae 0xfe41f783f30392 0x129438282b70012))) (q (q (w 0x12962598cc08723 0xfbc1f98391174e 0x2ef21c8c00907f2 0x178431485fb048e) (w 0x1c1415b85eb16de 0x1bb41d6855b1bb6 0x162c52487108b17 0xe442ab84b318fe)) (q (w 0xe9c1d58b0f0e4a 0xfbc1f981c91606 0x72a2c5c00907f2 0x241c883a9075a) (w 0x91c5368d7e8397 0x5c5a18b5513b2 0x131c2434017856e 0x17f430384f51316)))) (q (q (q (w 0x2f2c3bc44c782da 0x18a426386f08c53 0xea41d681cb002e 0x1c941c886ed00de) (w 0x2e9c1d383ab161e 0xfe41f783f30b16 0x181c4c540178012 0x1b841ba870d0de2)) (q (w 0x2ba41f186f30e0a 0x5c38883c319d2 0x1bc2c58ba708ae 0xeac1d38b0f0e4a) (w 0xfbc1f981c91606 0x1bb42ab800907f2 0x7b426d40178722 0xeb42fe86fa8397))) (q (q (w 0xdd600483ef074e 0xe4603085870ad9 0x2e9c6748d870de5 0x5c1c8871119f6) (w 0xfbc1f981c91606 0xdd4378800907f2 0x31fc2f186f086eb 0x241d583a70966)) (q (w 0x10321c8c0170e66 0xea41d686f319d2 0xe445d381c91606 0x241fc83ef07e6) (w 0x131e25b8cd4881b 0xd94175863f1521 0x2ba4685870515a2 0x86c1e184c70e4a))))))) (q (q (q (q (q (q (w 0x160c11f87110b8a 0xeb42fe89690396 0x2e9c2c083ab074e 0x10340e48b030722) (w 0x5c39983750dda 0x241fc83f307de 0x1bbc68587248397 0xa04161838d10f2)) (q (w 0xdc45228a05048e 0x17842c187110786 0x1bc42f8863918ba 0xe445d3840d0396) (w 0x5c39983750dda 0x2c0c1d583a7075a 0xfe41f783f30392 0x12d412040178012))) (q (q (w 0x144c0d680a48393 0x72e2848c38814b 0x9060a486c70295 0x321a1b8c5f71259) (w 0x7621bac6d30d0e 0x19543478699040a 0x8c089810d0c92 0x8ac0a58149008a)) (q (w 0xa6c2c0806f0cb6 0x76607d84848047 0x3a607480f90de9 0x47608e81270de9) (w 0x49e03c80730de9 0x81603b807d0de9 0x2aca1c6c63d1889 0xb6a1c8c6010e72)))) (q (q (q (w 0x35cc65f43ad921a 0x305c24843ef8002 0xfe6071864f0226 0x10362448c4b112d) (w 0x21e42b6854d18b1 0xeb42f64491896e 0x131e25b8ced0bbe 0x2e741c9853b0c8d)) (q (w 0x136e25b846f0de6 0x2c3c289c54d0bd9 0x124425b81eb09b6 0x1222248c4c710f2) (w 0x12dc24884c78a26 0x802248c80111ee 0x25fa100c06500be 0x1e8a26dc7d315be))) (q (q (w 0x1d4491455789aa 0x181e0f188008b17 0x209c45a83310aad 0x1b4418585331566) (w 0x52434387130d0a 0x212c03784570226 0x28bc25984a910aa 0x1bca2abc7eb1492)) (q (w 0x236417f8a891352 0x29b43818b55049e 0x9740f58547178a 0x205416887d30596) (w 0xd022abc7870aae 0x209c2c08ab30536 0x28bc2ab88550c8a 0x1e1c037830b03a2))))) (q (q (q (q (w 0x1a8466f43418fd6 0x2acc14d85578d9a 0x17ac32288270afa 0x1fac3c381d10966) (w 0x28c175813a8c53 0x14940cd819904fe 0xcc417e84c107da 0x191c4e4838f0726)) (q (w 0x11ac237846d0c1a 0x144c3e984850912 0xc2c16882cb0c52 0x22c46d38ade8147) (w 0x15fc1e18ae9102a 0x28c25485e51096 0x21743c387eb0fa6 0x2b7a051c2d10682))) (q (q (w 0x2ba440a88b113aa 0x1f4c42e857f0786 0xd040518a8f1096 0x1fac3c382d10596) (w 0x2a240f38d0c8147 0x20544eb89010de6 0x1f4c2bf83c315d2 0xb2e3f584a91096)) (q (w 0x85440a8b211111 0x2b7c17742d183de 0x22246a4867c85fb 0x1bc16882fd102a) (w 0xb3c37985810fd6 0x74406980f1020a 0xb3e254884b0fd6 0x1a1c243871310a1)))) (q (q (q (w 0x44c58a8149075e 0xb542ef82b7102a 0x8aa168c45700de 0x160416842fd965e) (w 0x12a442584b310aa 0xd06268853285a3 0xb3c168438f88a2 0x1e1c165885d0fd6)) (q (w 0xb3e03785b48597 0x1fac6ee8a4910b9 0x310427b88a685a3 0x7ac1d686f301a6) (w 0x2404425868108d6 0x734562882688a3 0x2a242bc87eb00de 0x17b416a86f301a6))) (q (q (w 0xb4440a82b713ae 0x1fac3c381d108a2 0x181c05189010596 0xbf2168c8010922) (w 0x11462bc811300de 0x2a241a585570711 0x209c3f589d70de6 0x1b3c55944c18af2)) (q (w 0x8ac3d186a3063a 0x11ac1d6806f0206 0x130440a84511096 0x240467d88670536) (w 0x7442bc88270fd6 0xb4442a85ed056a 0x1e1c30380a30596 0x17aa051c8010922)))))) (q (q (q (q (q (w 0x2ef2165c4b313d2 0x7b42c1823f158a 0x2d6c17342d185ba 0x124603089e688a3) (w 0x27c2260cddd10ba 0x219c27887a301ba 0x115c03784cb0bc6 0xb2c42a87870fd6)) (q (w 0x73437e85e68a4b 0x2cac24080d30a9a 0x160403781d108d6 0x155c260884a8aaf) (w 0x1e1c3f58525058a 0x73416888268983 0x120406980350bbe 0x1bc0e8854d0912))) (q (q (w 0x732168c7eb0b02 0xb442f641cd858e 0x130440a8787058a 0xe46fb42c78a4a) (w 0x21741e189ee85a3 0x11fc0f682611756 0x215416280d3006a 0x1e1c254884b0596)) (q (w 0x16040e644c18fd6 0x212c165885500de 0x1e1c0e888270952 0x10f405a41cd8fd6) (w 0x3741fb4557817e 0x25a21fbc78700de 0x25ca2dac5830a8e 0x2ef456f8a4b0bca)))) (q (q (q (w 0x205456281a5157e 0x177c2da885d1bba 0x1e1c3f5848711da 0x61a2dac4a91096) (w 0x2a7412e825f034a 0xa9c19a425f8b6a 0x1d9c0dc8e01017e 0xb40188599106e)) (q (w 0x1f4c60085511272 0x1fac2c0885503a2 0x2b140d28cc48063 0x160c42e8ddd102a) (w 0x23b42ef80310bca 0x97c1f683b5090e 0x12a442587870fd6 0x6e626a83f68063))) (q (q (w 0x219c0dc80310f45 0xb2c42a87eb058a 0xc629281cd0982 0x20fc35384330ecd) (w 0xf0c40a89bf0dca 0x18442e85811bba 0x1bc0e680310c86 0x215416384a91096)) (q (w 0x7443e987870596 0x279a018c7eb058a 0x9cc56441b9920e 0x20543b381f708ba) (w 0x193439181230352 0x89411580d9007e 0x244c350872b0592 0x1b2c36686cf10f6))))) (q (q (q (q (w 0xc542138ab30d92 0x13c427687a30016 0x209c41e829b0c8e 0x21e42bc80190a4e) (w 0x5740ac846d0ada 0xb401c82d1090a 0xfe25b81d101f6 0x20542b68c351219)) (q (w 0x358c0ac805b19f2 0x292442e87d30786 0x1fac0dc8827007e 0x2aca06cc84b096e) (w 0xc5416489130d96 0x1fac06980f70f46 0x6e40e880d9104e 0x191c25f8ad481b3))) (q (q (w 0x7142a6843f0902 0x1f4423586810942 0x1fac01f80d9096e 0x12dc2f581b90a4e) (w 0x219c41d87a2807f 0x276a06cc317062a 0x219c30885d7121a 0x74416480d30bc6)) (q (w 0x98412e80d9096e 0x6e441382c503da 0x73614d8b2481b3 0x7dc06c86b70d46) (w 0x1fac0e88c2f10ba 0x3660dc8827096e 0x124a112c51918e1 0x36212fc29b0b02)))) (q (q (q (w 0x12dc32084e505a2 0x3664f3803f10aa 0x3ec0168a7b05a1 0x24cc0d68430854f) (w 0x15e418b829b054e 0x2dcc43c856d10ce 0x209c25b87eb03a2 0x36401f88550372)) (q (w 0xfe62a80318062 0x36627e844b1125 0x17c0ff8ab50291 0x7f41a889908373) (w 0x1bf462441ff8226 0x280c62442c78062 0xb4623586228597 0xfde09781350de5))) (q (q (w 0x11ac01c80350c45 0x11542cf85ce806b 0xb9c5f383f90aba 0x1b3c43d88770e56) (w 0x33945fd82970d92 0x18442e8d7b0caa 0x35c06e80df10ce 0x20f443182c90bc6)) (q (w 0xe63c38935058a 0x35c423865517f5 0x1b2c0a281490036 0x1ae4489887b0d0a) (w 0x218c08980390d66 0x212a01cc787107a 0xb2c0e880390d02 0x20542c4803f058e))))))))) (q (q (q (q (q (q (q (q (w 0xc40f281df09b6 0x147c39740398146 0xfdc0e284e10902 0xb2e27884a908d6) (w 0x7fc06b80df1b7d 0x44c1e181b90f9a 0xb2c425806110ba 0xc5c18a88670f46)) (q (w 0x77c26d88150072 0x20f443182c703ca 0xfc3c38031058a 0x111424e40318146) (w 0x111425140398ade 0x1bc58d403f8882 0x17c02281488147 0x7fe6d282168373))) (q (q (w 0x2d2a163c3cd1455 0x167430042cb88de 0x68413143218642 0x5fc45b818684c7) (w 0xece20083b282ff 0x370a1fbc50918e1 0x146439743f98a8e 0x10ce037895c8863)) (q (w 0x120a21fc0f70f45 0xeec46e445589be 0x72607b81c88983 0x2d8a26dc4b702ad) (w 0x2dbc42944e18a8e 0x33ec4334525891e 0x167625b852510aa 0x21822cfca4910b5)))) (q (q (q (w 0x16d65f584850a76 0x173e3a087170f75 0x12e40e28b8b0a69 0x1b2466e885a8a6b) (w 0xa6c1b983890736 0x1dc2ee834b0fd2 0x28fc0ad82ef05e2 0x22a42f685790b3a)) (q (w 0x347c29a88490a4e 0x3ac37884b90bd6 0xe6e0d68cfb01f6 0x21ec5248c8f10b5) (w 0xa641c0c3810d92 0x17aa29ac3530cb2 0x1d9429a85e79152 0x1bc469b80730fd2))) (q (q (w 0x291c07588f501ee 0x12e40d6815b02ae 0x181e293859d19f6 0x184629384b90bcd) (w 0x1b1463181090c0d 0x216c2d6861f0e8e 0x16741a984b918da 0x181e67d86110a4e)) (q (w 0x1fa429a8b930ec9 0x3dc37886110c0e 0x12e407580fb11ea 0x14d6293859d19f6) (w 0x20ba1c0c29b0701 0x2e740ae8483005e 0x6de0db84e70392 0x6dc3f486590701))))) (q (q (q (q (w 0x12e429a835318aa 0x33ec3e785270b3a 0x204c1cd8c928393 0x72667d84b90392) (w 0x2e741d380cb1485 0x120c52c853b02ae 0x153429d84888197 0x11bc1d58c83173a)) (q (w 0x16d2065c0cb0bbe 0x15b406582a7196a 0x7243ff88f510f2 0x179c67d87cf0972) (w 0xe42065c4b90a4e 0xfd427a41c99056 0x105467042a787da 0x12521c0c4bf0872))) (q (q (w 0x44c43b8ca514a2 0xe6e1a985908723 0x1f520e7c3f5039d 0x1b1466b83ab9982) (w 0x12e41a9888b0e8e 0x19143f7863d1002 0x173c44545359852 0x14ec1a58cca8a77)) (q (w 0xd3c648453b83de 0x222c141844d06aa 0x1c9c3a18ac90b9a 0x14ec2b2891d0e32) (w 0x16b42ad87f10fe6 0x177c25742838536 0x249c095834b05da 0x1f5414d82830fea)))) (q (q (q (w 0x1fb42f685790b12 0x18f440084b90a6a 0x19043ff86450fde 0x29243fc42839852) (w 0xa0e25c8283089b 0x1cca159c2b30c61 0x1fba257c129023e 0x30ba29ac4b716fa)) (q (w 0x21e229dc061096e 0x16d63ff859d8c72 0x115c4c584090cc1 0x1c1c2c488eb0fee) (w 0x37745e887d50dba 0x1fec3f887f30af6 0x16d43b881130ff2 0x10263ff86390a76))) (q (q (w 0x1fd2169c2d30ffd 0x3632169c2d30812 0x102631c887306ee 0x306c6c6851b19c1) (w 0x22943da85a306de 0x1eac16987ed0812 0xb4e3ff86390c32 0xbca204c89d1115)) (q (w 0x157c0f783bd1232 0x1ecc173453b8ac2 0x1fe434f80608abf 0x1ffc169880119d2) (w 0x17c1ba87128ac3 0x25044c5878f0522 0x1fb426584f11626 0xef41d4813717d6)))))) (q (q (q (q (q (w 0x71424e8109025e 0x1eac5ec84f71872 0x20043ff87fb0fe2 0x1fd423584a905a6) (w 0x1dc22dac4570ac2 0x200440385b518aa 0x1fbc2bd855b05a6 0x15843fa84a9170e)) (q (w 0x6045c745b58ffe 0xd2c1a987ed026e 0x11ac5c387ef0b6a 0xb4c40087ff0952) (w 0xb4e2ad85610fea 0xb4c3fc84a918d9 0x2e12169c5610fea 0x16d624d873f060a))) (q (q (w 0x25022e7c4a90fe9 0x71424e8109077a 0x2572303c46b0952 0x181c27b82cf146e) (w 0x1bc2c084570c0f 0x1f54308c4a908d6 0xb4e2b087f505a6 0x12be25780fb1a4d)) (q (w 0x15843fa82d30ee2 0x21cc21884808c47 0x11ac31181c5182a 0x1ffc16987710962) (w 0x902169c5610fea 0x1bc3b1865b0372 0x115c2c087f10ee2 0x1a9c34387d50536)))) (q (q (q (w 0x158639489570e62 0xb4c3fb8cfb0ffd 0x33841e78a3885a7 0xfdc1e7c49f0946) (w 0x252c3c7813709d2 0x1fb43a384490da6 0x1eac4b08a1d143e 0x15f440384ad05a6)) (q (w 0x188e3ea829b0ff2 0x4dc27484bb079d 0x1fb42cd84490a0e 0x335c2e685d10856) (w 0x1fc43d587430e56 0x122c16985270ff6 0x1fe42be8807095a 0xf3e31187d50536))) (q (q (w 0x177c221805705e5 0x4dc24f84a3033a 0x69c1a583530fda 0x1d1c36283ce80af) (w 0x1fe425680571116 0x247409b853a80af 0x164436487ed0696 0x1e3c415894b0736)) (q (w 0x201c25682d300ae 0x1f5414d87f90afa 0xe6e09b888480af 0xf3e383889d17e5) (w 0x1592215c4570a62 0x128e2bf89c10dc6 0xf2608983c90fd9 0x18fc1b581a50731))))) (q (q (q (q (w 0x141e27b8bc889d3 0x14ee3d5863f1acd 0x14d43b883c9059d 0xacc3ea845d0bb2) (w 0x2f243a982a309ee 0x1fdc0d28325135e 0x13a419a83690a76 0x1fd431f837d0f56)) (q (w 0xda622e8b3e8567 0x262a159cbe50565 0x2bac4a1416782ce 0x1c2c4ab84570fe6) (w 0x17a42bc8a2f1316 0x1fdc26a87710fea 0x12cc5f2863f05a6 0xdf429a82b30f1e))) (q (q (w 0xf2614e8caa8567 0x10c2159c2b316f9 0x1ccc62084318a3e 0x2cac2408beb01de) (w 0x132c26a878f08d6 0x2ee430f44e985a6 0x36bc08481c48a6b 0xf3c5b4453b89ee)) (q (w 0x13a627481f70a76 0x20042748c8d0fe9 0x20042ad88070566 0x2a12274c44d0566) (w 0x14ee27b8363026e 0x1fe44038d211439 0x17b425083bd0ad2 0x2afc17885df03de)))) (q (q (q (w 0x200429d813706c6 0x13a627487ed0566 0x13a43fa8a491b21 0x1132274c2b31002) (w 0x11361d584e90afa 0x1fd4215c4ff0855 0xacc400844d0952 0xacc15a87f68567)) (q (w 0x11366cd8ce08567 0x1132274cdf50a65 0x2fac689453b8a12 0x13641fb81cb0906) (w 0x129c23582c7089a 0x10bc63483d48397 0x19402f864e858f 0x5a40b084f487ab))) (q (q (w 0x1cc3998d4b032e 0xe0405780790166 0x17f42338079882a 0x11ac0ec40af85a6) (w 0x2b6c51340b38776 0x14e42f541699aee 0x14ca0ecc7f70a6e 0x132c26f882b130e)) (q (w 0x10be2bf8aea87ef 0xacc3f7844907ed 0x130c319834b05a6 0x20aa1fbc38103b2) (w 0x4dc3f68d8909be 0xe042548c710212 0x1fbc16983f71002 0x13fc5cd444d8566))))))) (q (q (q (q (q (q (w 0x2c426f81c08987 0x130c0848199033e 0x1c1c44e86210696 0x11343fa84ff0a5e) (w 0xe042658449027a 0x131415981d90a4e 0xf3a058c3f71002 0x49463843cf89fe)) (q (w 0x14cc1e787f50962 0xfdc40080b10ee2 0x7641c084cb0892 0xf3e43c87708163) (w 0xfde254846b0939 0x1bc60182410ec5 0x15fc5e287f88483 0x255c62487d50482))) (q (q (w 0x14cc389870b0d0e 0x5b41e783f70fea 0x338427a843b086e 0x132c22487f10162) (w 0x149c2fe84150702 0x1f52058c2d303b2 0x1a4c13543cf8b02 0x252c677850500c6)) (q (w 0x1fc42ad83cf0482 0x1f54037814b1806 0x1fe43f9842e80c7 0x1be40a580c300c6) (w 0x1a1c36987d500de 0x1c2c4ab87130d4e 0x8044ad40638a66 0x15ec061c5330e0e)))) (q (q (q (w 0x8843f887f90fe6 0xacc3f781d900c6 0x90622484cb05a6 0x18c120820f00e1) (w 0x132c3f68527082a 0x1fbc16981d90892 0x18e05885e50566 0x10f415381a31249)) (q (w 0x105423184670c8e 0x17f41c086f90212 0x1c4c34380b10a4e 0x76422484cb0a66) (w 0x30a038c2b305a6 0x31b42bc87f90fe6 0x18c03887d50bda 0x76426584490fe2))) (q (q (w 0x348c23340638fda 0xa9c07b84b7015e 0xb4c2fe81d90a4e 0x118a031c0630ee2) (w 0x1c60ec8527082a 0x1ec43fc406380c6 0xc0d1897702d2 0x6c02d805f0faa)) (q (w 0x44c0a486f9028a 0x2be0b687ab0fe2 0x42434f88330ff1 0x12dc07b807902aa) (w 0x21dc0578771036a 0x14cc38987070d0e 0x132c224864708ce 0x18c05882b30702))))) (q (q (q (q (w 0xa9c21e84370876 0x17f40ec852700e2 0x2cdc1fb406385a6 0x7642938071882a) (w 0x18e03187f50702 0x1e61fa850918ad 0x2ada057c45d0a5d 0x18c2a040b18a02)) (q (w 0x4c417740638a86 0x3ec5494155857e 0x766286853a82d3 0x24da120c4e710c9) (w 0x12bc462426b88d6 0x191c54743818956 0x186415982830bfa 0x191a1c0c2d30702))) (q (q (w 0x17f454782b30396 0x26820e5c61905a6 0x15a1e7c3530f2e 0xacc32387ef1982) (w 0x186416985fd151e 0x11ac32381d90396 0xb4c2fe82b30c32 0x4046bc41cb951e)) (q (w 0x71406383a883b3 0x100a20ac3f71882 0xecc1f0442f9652 0x26c05d43b387c6) (w 0x72e25481ca8177 0x132c6f384a91279 0x10de0e5880108d6 0x2caa226c5f11301)))) (q (q (q (w 0x11ac2548beb082a 0x1eac265843708cf 0x6ee0dd853e886f 0xf7224ec3d50dd5) (w 0x34c16883af17ee 0x1c2c3438957028a 0x1dc44c584570e26 0x1fdc08484370702)) (q (w 0xfdc0e283bd1986 0x30921c0c1cb1002 0x6d404b43dd86a6 0x171a04bc0b9017a) (w 0x16146964437850a 0x4941b344af8a8e 0xbe412c827886cf 0x1282261c22f04f3))) (q (q (w 0x3082262cc1516f6 0xa6c56482290b56 0x1dec06e879889eb 0x28d414282f28a6f) (w 0xbe448745398426 0xbe4066886c85f3 0x31c43640c98192 0x178417f8303121e)) (q (w 0x32615b85470192 0x154c13280f105b1 0x151c109824f03ce 0x3360648013056e) (w 0x33415b80c705dd 0x154c13282d8818f 0x29b412742d983ce 0x3342b880c705b2)))))) (q (q (q (q (q (w 0xadc2a380130192 0x155432e83a68027 0x8541d481eb018f 0x4c2a385710ade) (w 0x7ac00b40c98e36 0x11e42aa40c7818e 0xdbc2f081e705b2 0x14e417983050c5a)) (q (w 0x31c10a857300aa 0x1c6c00982b70a8e 0x4c06340c98192 0x26da009c0090a8e) (w 0x32400980c787a2 0xa6c2cb40138a8e 0x3364378ab28193 0x160c00942d980de))) (q (q (w 0x17ec1fa85c68027 0xbe64a387de85e7 0xbfe1ad89c91389 0xc0e2de83710021) (w 0x15421b8c29b1529 0x14e62d383a98e5e 0xfe229dc5e31091 0x151c39783a91886)) (q (w 0x107c5d545438b06 0x1b7c6b0441f884a 0x10963c48a83137e 0x1dbc2128ac70171) (w 0x138c2dd44258b56 0x3740a544d989b2 0x17542fc8da88aa3 0x13862c184e08acb)))) (q (q (q (w 0x7ac16a82bb002d 0x3c174456985b6 0x19dc554864f01ca 0xb9457282e6801f) (w 0xba60b1819a81cb 0x381a2e8c63b1a35 0x4ac08e45d58b0a 0x4ae287839a823b)) (q (w 0x2c420ecc10303b1 0x19042a4439b8c82 0x17ee0828da68a93 0x1f1a17fc36105fd) (w 0x18e42a5462189ba 0x16362c685a08a97 0xe2260c1010981 0x15fc4e64039879a))) (q (q (w 0x16862bd87ba879b 0x1042038c43900e1 0x15ec66e44118346 0x3661df80d88873) (w 0x2f52051c57f0145 0xa644f546238af6 0x10f621e8d088c53 0x5fa100c06f0401)) (q (w 0xdba133c1c304ce 0x2c00b462d8012 0x18ee11f8a688017 0xb92326c5e310b5) (w 0x377442642e585ea 0x139c259838c8c9f 0xd4c58589a0871b 0x1a4e0778c5a8cef))))) (q (q (q (q (w 0x155234cc3d50d55 0x1ae60f283bb11da 0x592363caff1315 0x12943f441658342) (w 0x31e433e81488d97 0x10862108baa8dc7 0x32c3c28ddd0b3d 0xd4c371459f8d96)) (q (w 0x12e43c2806f0226 0x216a2cfc6cb0b3e 0x1b2c6ee86e3945e 0x1bee2cf88670c7a) (w 0x18f437d8c290f09 0x32da2cfc59f10ce 0x32ea37dc57d03ee 0x12b4524885b03ee))) (q (q (w 0x219c365858106a6 0x167e2cf88491986 0x1e146ee8a291091 0x1b2c2cf88250196) (w 0x149c2cf88a90dc6 0x167c09588128b3f 0x10e434e89528dc7 0x35ac37ec2ef03de)) (q (w 0x2ec442d86e31092 0x2dbc15b801310ce 0x179c14d80cb0f0a 0x149c2cf88130966) (w 0xa6c37e46e38d96 0xc34205858c8dfb 0xe0c1e685cd0476 0x10e436486dd0e4e)))) (q (q (q (w 0x26c128819d0696 0xafc15e86f1049e 0x140c0d88a7f0dfa 0x16b42ca876509ee) (w 0x219c42d8a4f19ea 0x1f3c41c8b6f1492 0x179c14d858100de 0x1ffc36585270966)) (q (w 0x35ac06587850dc6 0x91211dc59f1026 0x8ec12087a10cb2 0x149c25985e70536) (w 0x1e1437187ff0d96 0x4ac42440cb8196 0x32e2cf88130196 0x123211dc57d14ed))) (q (q (w 0x15aa120c5850a8e 0x16d46424245857e 0x17b4467875b0882 0x307c2ee82bd110e) (w 0x1540ca430d841e 0x110405382851326 0x264c10b40a7860a 0x258c4de815a832b)) (q (w 0x16c03687650352 0x4243254217934e 0x17dc28d86328707 0x1236674885a8817) (w 0x7e4088805d1661 0x22bc2658b9880bb 0x18dc2ef829f0b56 0x6a40c688190eca)))))))) (q (q (q (q (q (q (w 0x42433084f7137a 0x219c0ac815d0ed6 0x115c2bd8ce91a6e 0x31b4412885b0f4a) (w 0x32c25b8853065e 0x134c3698c7483f3 0x5a42ef8a408a37 0x5742e6c9bd0ad7)) (q (w 0x17340ab45e782ae 0x12d407e81ad193e 0x3f42f345cd90a6 0x2a433680988bcf) (w 0x1b4c3398c2515ce 0x224c29883c50e26 0x26603680d90532 0x2b245cc851b0e61))) (q (q (w 0x1dac31b85810b56 0x26427f84f910ce 0x20e442f8ba101b2 0x1d9441282990f42) (w 0x63c08481a90b9a 0x1fa40918813031a 0x3f4092884903f2 0x2662f381ab0342)) (q (w 0x3f40b4802d1969 0x7dc1e1821682d3 0x20942e68a4910b6 0x3f40fc87e90356) (w 0x204a0c6c5e70342 0x6363e7818d17b6 0x11ac0fcc22515f9 0x68404c818d1092)))) (q (q (q (w 0x173429380fd0bce 0x113c1a04099896e 0x1e7c27e84f907d6 0x1e3c26a81c8831b) (w 0x32740b685608393 0x72622b82210392 0x7245cc85ff0199 0x18f42d587f708ae)) (q (w 0x160414d8a2f09c2 0x1fbc169813d0c32 0x1fe2066c06f0566 0x13fc3fb8ddd1952) (w 0xacc3f788010ffa 0x37743fc80cd0fda 0x14d2066c7ed0226 0xc445a341c983ee))) (q (q (w 0x23446cc818c842f 0xb8436881fb0683 0x7ee08982910712 0xb8608983410da1) (w 0x1a1c60c801b001d 0xc740c687130d8a 0x208c1c286ab0d5e 0x1fb40fd8113042e)) (q (w 0x1fc416982b30fde 0x3514170400f8ff6 0x1fec00786c90d9a 0x1fb408982d30fe2) (w 0xd060898de0801f 0x1b3435089fb0045 0x1f5414d8389124e 0xacc3f787f11982))))) (q (q (q (q (w 0x2dbc40043eb8966 0xfe21f5c4b307d6 0x7bc0e88a251646 0x255c350822919be) (w 0xfac3b8444f80de 0x159c2ca43eb8506 0xa6c3f883c30b66 0xb4c25287d50afa)) (q (w 0xacc3f7834f06aa 0xd3e3fc880707d6 0x255c24283af0799 0x252c2cb86cd01a6) (w 0x175c0d3878f1056 0x18f428a863300c6 0xd2c3fc834f1002 0xacc3f7829b07d6))) (q (q (w 0x1f54141877105a6 0x18e65484b3094a 0x18c3fa84ad1821 0x200428780568507) (w 0x1fbc1418c2f1986 0x18c3fa84ad0566 0x72e0e5880080af 0x18c3fa80570c7a)) (q (w 0x1d1c36983dc80af 0xe0429081ca80c7 0x15c4e387f68397 0x1a9c011428380de) (w 0xf5c29987130d0e 0x1fd43f882830786 0x1fdc0e582b30fde 0x27bc3fb402380ae)))) (q (q (q (w 0xf5c27a428380ae 0x15e414183bd0fe6 0x1cac35184810bb6 0x1224069814b0d06) (w 0x1bc1d780230996 0xacc3f781cb0fea 0x12243c781011802 0x8c26584d50902)) (q (w 0x1fdc1698221075e 0xdfc4e9402380ae 0x22040a4860107b6 0x262c38987090d0e) (w 0x8c1d5428388ae 0x1b942ff8c0c8047 0xa6c2c08763193a 0x135466087d50ac2))) (q (q (w 0xacc3f7813d05a6 0x15c3fb84570046 0x1ad463687d4869f 0x1c2c4ab8ca30ff2) (w 0x72c3fa834f1316 0x15c3fb84570046 0x1b6418d80868047 0x220412586010cd2)) (q (w 0x1c2438686d306ea 0x324422b898b0e26 0x6c6278351069a 0xa043c14900be) (w 0x21c26884d507de 0x5140a4801b00be 0x1fec4a689fb0d7e 0x44c5f180d90fe2)))))) (q (q (q (q (w 0x1fbc02b87f705a6 0x134436c40878566 0x1b34385824b1316 0x1e3c4748d228497) (w 0x14cc63d8712869f 0xb4c1a7831d09aa 0x15c3fb845700b6 0x1b43a982b30fde)) (q (w 0xd3e01187710756 0xdd618e84d51359 0x336a031c06318a5 0xf8c36e88770342) (w 0x1e3c1a784570af6 0x1fcc3fc80570fee 0x23a40e587f51492 0x256a011c0230ee2))) (q (q (w 0x8c26a834f1862 0x1fcc02b87f705a6 0x15c3fb84571492 0xe12011c1cb0fea) (w 0x12dc011434f86a6 0x1fb46af862a8703 0x1eb400143ab9002 0xa0c1ec805f09aa)) (q (w 0x21c0a2801b0292 0x92c648894d13f6 0x3645f1834d06a2 0xb7408980cd001e) (w 0x1fdc16987f10ff6 0x21e15987ef00ae 0x16ac564844f0e51 0x160414d8457178a)))) (q (q (w 0x21c1d587d5019b 0xacc3f787f70c32 0x15c3fa855b0ee2 0x15c21587f6810f) (w 0x1fd404382839002 0x126c5f840878396 0xefc4ae41cb8c56 0x151c04343ab8896)) (w 0x13e446640878702 0x8061008706877f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,19949194611137382822494212),(4,163),(5,981897982155833478),(7,55012766057229159659634713),(8,119860593524871),(9,15503646901),(10,119860593524883),(11,9798992004),(13,153933305790469),(14,1071984270166999137),(15,56831149707677812535844767440579002384),(17,14496989236),(18,436875554885640197),(20,7674638256168252850309),(24,17047003262),(26,14429757573),(27,548888),(28,70126220951342823417462991),(31,1076479072627450006),(33,1216014785108762639),(35,12617964789824101752839),(40,126457663250575),(43,15100969012),(44,7305658333200229924999),(46,31435871731099101321961479),(48,1139537711398584407),(49,38386973832963681350393873),(56,1008927826995978447),(60,126458938482903),(63,12886237208),(66,756695457309204614),(67,15503622196),(68,47193029724323313617874886896212115460),(74,477901681024119832446363664516),(75,4219246330294658315468693994274948),(76,138550613057660),(81,10920936392636995239961),(82,1013423726082072711),(83,628945781798108852471207616672),(87,1585320401457348625),(88,500916748117345672854670092528687912681538),(89,118761685459077),(93,7674638256168252833927),(97,141574580417177670411156385259221000978457),(99,8560329705974398378119),(100,292766963879583764),(101,16913277052),(102,1040384844598943769),(103,100067639189659),(104,99517144965267),(108,53332153065494),(113,1033125766064871882756),(114,93702598165046503502168070),(116,7896021699202881994838),(118,118209647976595),(127,421967749017621098016838501415330152333316),(140,436900845264011305),(142,824242854582845526),(147,7895895594564756512854),(149,15101255863),(161,31435023104297871358459912),(168,1585335794821365789),(170,118209782268051),(178,8191340761509577040022),(179,436899744141484052),(180,972877035583119493),(181,67103426624814251550908551),(187,1153061709319487599),(190,58337386136381010359820311),(191,5111711971772587458231506138464396),(192,104465886945415),(198,123323420671528301392224322),(200,193520556802065),(201,626464157034187868781952508037),(202,574474002033391397286920388742),(219,8302007699759789449364),(220,153934245339143),(221,68010268698602297355378833),(225,16913375373),(226,14899929238),(227,1148557006153965730),(228,38387453524891682654838825),(229,9408879928417235427497),(230,10920936398134553395236),(231,1153061707776245979),(235,1315075283132653581),(236,86321663098932),(244,1062977068563013765),(246,810742502202318980),(250,92368640942129),(252,623989487615691907004544237716),(253,20771337609743961784390301034488389657),(255,70126220951332925597876375),(256,874017103607209583076580728841),(257,76473081297118850762317849),(258,7895967656007152246870),(267,4611978786491987320854),(268,1035927981531660455),(269,1035923583082487942),(270,1035927981128999046),(271,1035927981531652230),(273,140202162643094),(274,120411020517526),(281,72241877799447149084442760),(285,13577375654783446548521),(286,1769972931565568044),(288,93700274177056384519561271),(290,104465886814355),(292,1040433780048076967),(293,69787005342381147886644387434130300983),(294,314468205850118613582657953800),(295,102266259734690),(297,11807303351597028188180),(299,864788446912512165),(303,495449289687285801),(305,999920074092650643),(307,623993416772076007855203000468),(309,118761685418117),(311,210015244132399),(313,906265805156997957200971833399),(316,105016045478050),(321,139650057035828),(326,1441221704109383721),(327,70126220757662197494333593),(339,1135030266232430748),(342,869296994543485073),(345,12953485364),(346,1843393),(353,837769598330101906),(355,77077507502626044578029774),(357,118760410620051),(359,3579091732647842619414),(360,14430011540),(361,12080611380),(364,292766963879583766),(367,572008833883758614),(368,53337808894542813848725265225680625670),(370,1396149423549374486),(372,8191210155471317213326),(377,9372081034555299414190),(380,732925186986868935812146577416),(382,31433842382078812268707848),(383,869299743725363362),(385,77077839584555615481380999),(386,139654017376430),(387,124258908332187),(388,9408654724793481052317),(390,8560329687830309003433),(391,10920940892388331929617),(396,1441187617906696221),(400,1711436584051908637),(402,1153027618351849617),(404,851279847053607069),(405,1139514621721690274),(406,1139514621251829917),(407,1008912431551160473),(410,869298643609600157),(416,1445703312832929799),(420,1720444884026351671),(423,1441221704109490231),(429,869299743725289634),(430,106115691282594),(431,1148524020670759074),(435,972895729965277320),(436,154487894032401),(439,1148522920622260386),(440,105562780344361),(442,4612122911576070422557),(445,9372022455321329352886),(448,12080848948),(449,680100174420697129),(451,1441187619047702545),(454,17114603677),(455,193522435891277),(456,1022608598670675382811293573145),(461,16980385940),(463,77380587498735597725696160),(464,1044959372927860885),(465,14161658053),(466,262474421489161483201370275844),(467,887298196832829572),(468,1062977070576648398),(469,3837359668178327298056),(470,8597155631329501946004),(473,12102523335812036231172),(479,436899747497435206),(484,10920940888539839799313),(485,3837386685925652897799),(486,12101528030948404568089),(487,572017630178107414),(489,127006949040254),(490,1787965337627672585),(495,1076480171736342663),(503,465557787682868470582723969438175038078995),(505,932334193106534532),(507,14899929286),(508,15503753380),(509,202866808307799),(510,633901772974222062692798464152),(513,980554901272097694702830632989),(514,61147003097276738669403987538306531372),(516,227057674805310),(517,140754602909886),(518,1153060607593480340),(520,67102135271651103778979985),(522,999917325649092740),(523,1153060607324987597),(525,118761350340756),(527,15503827085),(528,127008425746628),(529,1008906931979452512),(530,2665222198058567438432671676404197296056090648),(532,13209454081026391023695),(534,1491011),(535,980554901272097694701622673437),(536,14967038149),(537,31435650401713008331268121),(538,1914160141143179344),(539,139654017433791),(540,227057674805335),(542,4239536171769933726358021562695837),(543,1143998427991883804),(550,9445881522747390787746),(552,31434100636496944452255752),(554,986407079744086164),(562,9445872500154973249752),(563,122060556394658),(564,140204712763580),(568,1148557008100040866),(582,9298194910891219886167),(583,17114833112),(584,76775312752022510673518645),(585,4058752123908024418352),(587,2089185),(590,262470492037476332790977019913),(593,33249260505569135985737753),(599,139103724478633),(606,140204712984791),(608,738676660283441285),(609,57733181517058012800630920),(610,8486475169637499846793),(611,120960775921812),(612,17114554525),(619,1382790498151249048521751127997607798269591556),(620,1013431426019033128),(621,87971199107220),(624,15973802110),(628,3579082725447514112020),(633,1153060609606656157),(642,14942159953224739758086),(643,9445881489758014906463),(649,14497128613),(658,140202229071968),(666,4685968447862754230310),(667,7895909108658213396501),(668,8560307183577611215021),(669,138552827101237),(673,69823509791015207464927364),(674,9445746396616225054880),(676,16980385980),(677,1148557005482795170),(679,8744644003431160627348),(680,1261037034668236808),(683,7637744768020833730696),(687,4685936917164583075862),(689,38387232159441056772317225),(690,77078282310919730769502370),(692,103366240927878),(693,7969808679346279358597),(694,1900697),(698,58492522448082075042694697135748079645),(699,9371990951566763475142),(709,8560329678483520364679),(710,4575283464424686731308),(712,4685936901222134415408),(713,2150098843603716468584700197396484),(714,69825901346903),(718,17114833049),(719,138553565610039),(720,196821105041495),(724,138554371571884),(729,572014333119815728),(730,628943666177883989524696457382),(731,1720444883556900943),(733,981897982156013608),(737,140204511453359),(738,131407076245678),(739,139654017433774),(740,1585326998728441905),(743,119309091913780),(744,1148557007093506231),(746,15503532165),(765,15570739333),(770,216195324652494868),(771,4381532852078096414519323231723528),(776,118204009881625),(781,130568674459802366024081456),(784,1153060608465920216),(785,463918595743858696),(786,572013783833829438),(788,2398355975300804952081),(790,140200551833772),(797,1135012671898640540),(804,1751936540138848260),(805,463918594066292758),(806,138553900974133),(807,69521499201579596099428377),(808,77378373754336014643904687),(809,14499618272979467206722),(810,1823994134176776196),(811,1842008532686258180),(813,10920940892388331929625),(814,127558516768901),(815,31435871731111196889497625),(816,463924094242054166),(817,1445714860993806384),(818,138551350526005),(819,10330568524685056909337),(820,3318029),(823,3481873),(824,3514641),(825,3547409),(826,76472675441733133644497041),(827,572017630178148407),(828,1585336894333083677),(829,2629943),(832,1900759),(834,3514649),(835,3547417),(836,3318043),(837,3416349),(838,3547421),(840,3252517),(841,120960775856275),(843,3252519),(844,262463237744553761984097697801),(845,3350823),(847,1892505),(848,3449129),(849,3481897),(851,3547433),(852,140754468380829),(853,1783483730447679532),(854,1819512527466643500),(855,1842030525603495980),(858,1477224662806372377),(860,1044956071171620997),(861,3547445),(862,1337638912679927846),(866,3547447),(867,436899744141484054),(873,3547457),(874,3252549),(876,14942340130748496445506),(877,3657725124163509793078142807580692743651999752),(879,3023177),(880,3481929),(883,32039854985043497856811012),(884,591805464999363113123472277638),(885,14610298737421724516418),(886,756685010740740136),(887,864771401797632064),(889,1143994578694602878),(890,963850593599782998),(891,15571017881),(892,153934379556886),(893,572013781887410217),(896,4685909895568966475801),(897,7121267470701176307860),(903,194068164870192),(906,15053034108739421585474),(907,3449191),(909,127558852722851),(911,37480722203628425615786028),(912,6678523079537558298685),(917,3481969),(918,77380587498735597725696157),(919,14631420101),(921,810728206269186100),(922,83572548050968),(925,12282208403),(926,77682819007700594435989673),(933,7969682571951253618697),(934,17114341545),(935,59378191638545),(940,139654017433777),(949,9408969986663605567636),(955,1035946675980648595),(961,1441187619047702569),(964,83572547723273),(970,66498889887485050399801476),(978,12148088979),(980,1265559328744988697),(982,1540278906014343187),(984,1540287703248216083),(986,1153061709319733421),(988,3468379728163981434902),(991,36997716954740925359774937684648262051865944965124),(997,1540282755445891091),(998,463918592052871188),(1006,9408663734191759048854),(1011,15089828501747556081668),(1017,1035926876180766772),(1022,4685896380920317272089),(1026,69825901232195),(1032,140200014823577),(1041,1441220604597878829),(1049,188023401275414),(1050,227057674805342),(1051,32644834489234025563234321),(1055,9445872482560169492625),(1059,11437373169105750794247),(1064,23624130657),(1068,14905541226988472623148),(1077,2892057),(1078,104465887043734),(1080,3468379737509561810952),(1082,9408812373322977894598),(1083,3383639),(1084,2097305),(1085,3383607),(1086,2287643984011888607240),(1087,279253415144636436),(1088,3416445),(1089,1396185707164590121),(1090,123709958054038),(1092,1261055728110739476),(1093,210015244574782),(1094,1396163716931960851),(1095,1010270297069634516180458315824),(1096,4685909891719199383574),(1098,138003475005588),(1101,17114521753),(1102,3383679),(1103,84122774044758),(1104,4685909891718998056985),(1105,140204713017564),(1108,141295566454848),(1109,13208620918393929523270),(1110,1148557007965921468),(1111,990910679371653273),(1113,141304357945408),(1114,141295700901952),(1116,140204712886460),(1117,5608377720134768689176),(1119,4058752123909970722864),(1120,572013784035213392),(1121,140204712984792),(1123,140200014823574),(1124,140200014921878),(1125,463924094107836438),(1128,3514721),(1129,2892097),(1130,176478126587984),(1131,116011228913830),(1133,1044962122310688903),(1135,140200014946454),(1136,1860056471401144375),(1137,886420382019098321365909422143),(1138,571992890495336486),(1139,2398346971949840908296),(1142,124809335308436),(1143,756688860037414952),(1144,1724939137671037008),(1145,1035886745147334704),(1148,1044934631164813448),(1149,226505905651792),(1150,262470492037476332793191841836),(1151,139100368904339),(1153,77078245408419437031456921),(1154,120960708944025),(1155,16980123801),(1156,175934678769712),(1157,1139529467074683033),(1158,1049457474527338644),(1159,103366375415956),(1160,14647106643980540108804),(1161,3416373),(1162,100617059377302),(1163,17114833128),(1166,3383655),(1167,945851479941213921694813511790),(1168,9335052421375286984858),(1171,572013781887467568),(1172,15237582615368918556697),(1173,436900847076171798),(1175,9445872513895646904477),(1178,3210026236890128506905),(1180,1044959373397991630),(1181,138548666081304),(1183,1396185707835744294),(1184,3837283093786361249800),(1186,100617461989524),(1188,38387195238940657437827113),(1189,1441220604597764125),(1190,3449175),(1191,4685936913316963606553),(1192,732948758678933967724783665156),(1193,1333091880732508185),(1194,1148557007965921437),(1195,3449161),(1196,2892105),(1197,3837359667078345834504),(1198,3837359668177857462280),(1199,1153061709319880926),(1201,7969808679346279424133),(1202,53332622893126),(1203,1067481219557163156),(1205,138550679355445),(1206,106115020243117),(1207,15436415081),(1208,1337629569448542256),(1209,1135034664614461573),(1210,860257354326458460),(1211,140203706269883),(1212,62870636653085369849487502),(1213,1126024165750956215),(1215,824253301151514774),(1217,1148557009173881015),(1218,23623114846),(1220,3579091739246523301948),(1221,23623114844),(1222,990895282853224595),(1223,17181769943),(1225,117661570228358),(1226,139102717714579),(1227,1148555905367113890),(1228,120960373129349),(1229,120960775782533),(1230,9371909852130196578344),(1231,175933739245628),(1232,1720444884026400823),(1233,3837283093786361233416),(1234,31435023104310517017395208),(1235,3578983638010448625672),(1236,137454121574547),(1237,4686035980413466624029),(1239,1153027619291414685),(1240,801727055402270867),(1241,193520556818449),(1242,9408839379524223475862),(1244,103366375415972),(1245,869295345343234198),(1247,1477234008789426184),(1248,1477234008789426201),(1249,1441187618913329169),(1252,869298644079460514),(1253,1477237858892300356),(1255,76169411045732989051043988),(1256,4058770142156972343376),(1259,103366375415941),(1260,99517749108884),(1262,16980443329),(1264,7342628397935618048132),(1265,180871340654600),(1266,1153027619626958993),(1267,139654889193525),(1270,92368640614409),(1271,436887649513578516),(1272,3579082725447514095624),(1273,1139538264241578148),(1274,96768365985928),(1276,4685909891719199383577),(1277,3449113),(1278,2629913),(1279,2398346971949840908308),(1282,1153061709319880894),(1283,122414069709916001290829830),(1284,153935184863237),(1285,1044959372122824868),(1286,31435871731116692434223112),(1287,8117414164280441471121),(1288,2576128492272046993798201755557932),(1289,1337626268631859208),(1290,13614165527149926465544),(1291,1153061705090981983),(1292,118761685811348),(1293,1013416029299310728),(1294,210015244574814),(1295,4685968447862150398000),(1296,3137895),(1298,15503769766),(1300,15101255873),(1302,1153027620096721041),(1303,2097383),(1304,15503990977),(1309,21104029996760417319555382555177254953),(1310,202317321011297),(1311,972869339471618183),(1314,1148557008636985518),(1315,972865490711134341),(1316,1892568),(1318,1585335794821480477),(1319,4685936913315822444552),(1321,1477237858892283912),(1322,1148557006153900192),(1323,17114603673),(1325,124807187701924),(1326,124806717800596),(1327,9445881521095975510191),(1328,1143993478645424169),(1329,13208364209916567281702),(1330,3837386676580274069545),(1331,7674638256168252801159),(1333,1153061709118161007),(1335,100617462079638),(1337,968389374981496855),(1338,1072111386214602215045780938760),(1340,140204713033950),(1342,100617260679231),(1343,999899734335553686),(1344,9445602261084432236694),(1345,684626311486185496),(1347,15101264065),(1348,104465887043719),(1349,1139534415280095380),(1350,1139516821281816738),(1351,2097367),(1355,972878135564640404),(1356,126456722956352),(1357,9298194926832661831741),(1359,1035946675980648582),(1361,9445881505701738938530),(1362,896320791733649543),(1363,1657456061760471088),(1364,14647012062339038109700),(1365,1720444883154198590),(1366,1139540462862303411),(1367,1130522268155822230),(1368,58337681405930115070967953),(1369,175926223011881),(1370,154485075001366),(1372,3023129),(1373,7121262956098378498064),(1374,1396149973036507155),(1377,88514981232656),(1378,106115690905654),(1380,13577299091389214629929),(1381,990910679371653277),(1382,9408884439712303276198),(1383,9482775003198496850098),(1384,981897982156210240),(1385,14563328024),(1387,1062977070241095844),(1389,53199119357155448965939336),(1390,193520556802125),(1392,1860047126223708198),(1393,1153061709319749815),(1397,12101532530699875459097),(1398,19949194611138482535448580),(1399,108312969494662),(1400,10920940888539839766533),(1401,9297974246605583335548),(1402,10367538570177045381128),(1406,76170591758970140002320532),(1407,194066553970710),(1408,421967749342159459622661945971799740268548),(1409,981902380337037398),(1410,31435650401719606072344584),(1411,193520556679197),(1412,31434469665959508711882777),(1413,210560839303228),(1414,10921224649951181832200),(1415,115461875736729),(1418,3837283092686849622024),(1420,106115154485405),(1422,77380587507722451853688860),(1423,7261652348774667755357265938145318),(1427,122408425186410819356295234),(1428,119688342092277903713206338),(1429,14765711508),(1430,140204713017532),(1432,31433842382079911780335624),(1434,2109610787560103620623638798213128),(1435,123159329734855),(1436,11363487112520941248532),(1438,138000857333908),(1440,3579091732646768836616),(1442,869294244891959444),(1443,292768064666525718),(1444,226503757905968),(1447,9445881521098660233422),(1448,572017632325910620),(1449,66498484090639526938181777),(1451,1144052858851360960),(1452,6493974569610130817159),(1454,139654017458350),(1455,1396172513696210991),(1456,252559716987521837668862312452),(1458,1148548762434330850),(1459,17181630617),(1461,124828343131208804029096006),(1462,9445881521098123124919),(1463,17114603736),(1464,756688860172288040),(1466,1139534415279980692),(1468,1265571975410614320),(1470,17114529985),(1471,7969817696441138839687),(1472,463924094242095191),(1473,1148557009173881022),(1475,16980312257),(1476,227056064118871),(1478,13577290084191100600337),(1479,8486475169637499846790),(1480,1144041311764406441),(1481,118757524643975),(1484,4058752123909836505136),(1486,972865490711117959),(1487,77681453772978409201369223),(1489,100617461899397),(1490,33249260505569136455524390),(1491,1008926177124515936),(1492,16980025501),(1493,15839584452),(1494,13577844030244272078917),(1495,824251100920053800),(1496,12148162693),(1497,118761685827734),(1498,815243901531111464),(1499,127006882062471),(1501,9408979009256157520034),(1502,8486358058452854882472),(1503,6004046380725060558775057798996004),(1504,140204712665245),(1505,57430728741758966143418408),(1506,15973802081),(1507,16980304065),(1510,1148555358832697534),(1511,4685936913315822510097),(1512,227054990180374),(1513,1035925232349929606),(1515,990907379897245849),(1516,4685968444013859700798),(1517,100617461973145),(1518,100617462063261),(1519,972895730301067399),(1520,100617260425255),(1521,563003285842878486),(1522,17114521793),(1524,137454457340082),(1525,120960776290437),(1526,887312492832915590),(1527,9334863232799689334808),(1528,127006882062505),(1530,51682885181447),(1532,100617461989533),(1533,14906410421716555104311),(1534,103366241099924),(1535,981897982155882520),(1538,468427693735067656),(1539,108202919607636518030991401),(1540,1139548160517439645),(1541,1139548710004695209),(1543,1044931881915957381),(1545,864795044384989340),(1546,972895731106570390),(1547,119687567288493311217205314),(1549,140204712902846),(1550,972863841443676296),(1551,17114661057),(1553,4611978786491718869014),(1554,1441187619047546897),(1555,140203303641304),(1556,17181712537),(1557,3579091732649453518896),(1558,15101075609),(1559,17181761752),(1561,193529012559952),(1563,9445881507353825247377),(1564,999917878962176135),(1565,77380661434355418943291554),(1566,999917878962151559),(1567,16980386007),(1568,14899929223),(1571,1148555909662572775),(1572,2097321),(1574,123323420585954960468361245),(1575,153933305790481),(1576,3800421130838347161622),(1577,14093884482798926438455),(1578,1384601),(1579,126458737123534),(1583,127006747828393),(1584,175926222970927),(1586,1657385142991724561),(1587,138554371571901),(1589,10921224649951651635208),(1590,15503917225),(1591,2695489),(1593,100616455241875),(1595,1396163717401862169),(1597,238048629981225),(1598,990911779286171854),(1600,1040432131183288470),(1601,99517749035161),(1602,117661570228361),(1603,435607954788752551008007783661828038639622),(1604,12102523335812707876934),(1605,972880885753053337),(1607,1396172513494884393),(1608,37782953658532082238308398),(1609,1013428675696337044),(1610,1441220604597608465),(1612,1148555359906439358),(1613,1400655222401368105),(1615,123705326993544),(1619,33249297426066786541158425),(1620,1892577),(1622,1720444884026662999),(1623,1261030437329993745),(1624,8707908162161353261224),(1625,1400679964231917606),(1626,116010624778388),(1627,4685941425712683999270),(1628,16980443361),(1630,1657385142991986736),(1631,1540282755446136851),(1632,1769641),(1635,127005875314838),(1636,139103322169477),(1638,3800421121490753363990),(1640,15089914069593136472110),(1644,2535563670948496279326200072478766),(1649,14905446628856040898589),(1650,14905446628856175190060),(1651,8376897640729629046573412863066116),(1652,69825901371479),(1653,1135026966690889852),(1654,103366241173657),(1655,89168609670513698986409990),(1656,69825901371486),(1657,122414069804511934699216919),(1658,572014333119815688),(1659,972865490711117847),(1661,2072801),(1662,140200551743650),(1663,6530440169055987089428),(1664,6198808639032118452264),(1665,756693258352263196),(1666,103366375415977),(1667,6494042131851214160008),(1669,29319661174411294549549081),(1670,105015642783906),(1671,5571385128606694055944),(1672,21103644591356310488466182758950354988),(1674,9371765736939972976680),(1675,8523413693228685508742),(1676,193522435891229),(1678,4058752123909836242961),(1682,70125593671962976278880422),(1684,17181761705),(1687,8486186890875252695064),(1688,990911779286212814),(1689,84122774044726),(1690,1148544913740521641),(1692,9298203972521199763620),(1694,6678505071188846551193),(1695,1445715960773869616),(1696,846776247426293908),(1697,815247201408360596),(1699,1157551556527964224),(1702,70126220951341720818466953),(1704,140204511576257),(1705,16980385961),(1706,292768062317445137),(1708,138549739823144),(1709,815249950523097250),(1710,140204511338591),(1711,8523413693229625057431),(1712,1657385142521823273),(1716,194070715285591),(1717,1135007721545826428),(1718,1040432130579267720),(1719,184668477121003537),(1720,292766962805800977),(1722,436900845264027665),(1726,100617461874836),(1728,12101532540045724098568),(1730,534840877759355328885328756868),(1732,571992890830938134),(1733,1477234008789426193),(1734,1153061709319626942),(1735,17114833127),(1737,1914090321752105008),(1738,8486367034860347514944),(1739,3579091711206292094993),(1742,633894820470041541673359917224),(1743,118761014583444),(1744,131407076245671),(1745,837764099563708551),(1750,9371990951566763212966),(1752,680095226618126356),(1754,999903581216817175),(1755,1010196854899879905402200621122),(1756,67103352950414751847989380),(1757,9445881522747927412910),(1758,972878135564640392),(1760,9408843893572164190248),(1763,77378373754328316653076637),(1764,1261108513124589576),(1765,7121258459653295325332),(1766,14906410421716555120693),(1767,1148545463831945391),(1768,8486258948469290623016),(1769,468412845831389201),(1770,1130507972356915350),(1771,17114652879),(1774,463918594066292761),(1775,3210026236889792905241),(1777,17114833001),(1778,124807321936022),(1781,77077581330114941900103842),(1782,139103724642473),(1784,1153061709319733357),(1788,1139532215585407016),(1789,1044959373129613445),(1791,14906410433264178700341),(1792,8117414157133615865989),(1793,8191286718314249896081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544196 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cec0ec86b90e65 0x60426584d50f1e 0x1fc43ea80c30b12 0x15c3fb845705a6) (w 0x2bb2061c7ed0af6 0x25041ba805d004a 0x115c037829b13de 0xddc061405d8af6)) (q (w 0x15c3fb805d0fda 0x1fc416982b30fde 0xa2c1ba80028187 0x27ec11b87b1028a) (w 0x92c02d8065129a 0x197c007894103de 0x30c16e81130796 0x13f42bd84570ff6))) (q (q (w 0x1f542c4896509f2 0x1fbc02b87f700ba 0x1dc43f882d30566 0x1fe41c087f30506) (w 0x3e01185cf010e 0x8e2c281df051d 0x96c040802f03d1 0x8c1188d6d0556)) (q (w 0x161402a8deb03be 0x25ea011c20f17e2 0x14c202ac24f132e 0x6c1d240578896) (w 0x302c30a405d892a 0x195c41983ee8103 0x12c10f40879222 0x60627381ba8187)))) (q (q (q (w 0x1aaa014c28b0051 0x2af41ea813f05ca 0x14622180508377 0x3a0ecc9c9001d) (w 0x178c00741e98666 0x142c2888b02843f 0x7261a981c88507 0x35aa147c0f115e5)) (q (w 0xace15b8a6f1762 0x1c0c14782ff1511 0xace40987cf0566 0xf92169c50f1109) (w 0x115c36e8727175a 0x28bc2d588b51252 0x167c429837d178a 0x1bc6ee885b0b02))) (q (q (w 0xacc04c87850fd2 0x13dc084855e85cb 0x128c1de83f70942 0x160c42d85ad03ee) (w 0x2f9434084a910ce 0x214c172884908d6 0x1fa43c282b30b3e 0xe8416d42b38132)) (q (w 0x8c5c842e594b6 0x8e10782eb1902 0x5360a7814d0ad5 0xe720a7c2b71905) (w 0x5a156c2ad035e 0x2ac416a43338236 0x5a1c0c1030662 0x1f7a077c10101de))))) (q (q (q (q (w 0x178c06543a1931e 0xf2e5f68a18874b 0xf5e10d8bd31a0d 0x126025804905e1) (w 0x87a1eccb19001d 0xfe21edc81303c6 0x3a1eeca4908fe 0xf6c1ee43e592d6)) (q (w 0xf6c25b806087b7 0x202452483dd03c6 0xf7631f85c687b7 0x160c2a38d3907f1) (w 0x25e21f7c1ed07d7 0x8fc5ae85c7088e 0x1c1c44e8cac8857 0x245c40a84ff0a62))) (q (q (w 0x202422b801d0b56 0x151c2c18a490952 0x113e06688028887 0x110c252c4b31015) (w 0x129452444439492 0x345c1408334894b 0xabc2c5842b012a 0x29343aa8abb0f22)) (q (w 0x13fc3a288d11366 0x18fc40a83db195a 0x110c40987af1892 0x151c252801d0b56) (w 0x12a440485d50b06 0x110c32340959492 0x25604a84a50a4e 0xf92157cd3f0715)))) (q (q (q (w 0x9941f543e58886 0xf940f18d410aa6 0x151c1ed80951a6a 0x292425484430b06) (w 0x292204ac5830bd2 0x307c22742658952 0x2543eb84a50b06 0xf6e52484b70ee6)) (q (w 0x115c2c08bad14a5 0x160c2a3801d0b56 0x255c215c72b07cb 0x32b4221c7410e86) (w 0x202403783db102a 0x292425b84a90ee6 0x151c252801d0b56 0x25604a87d70b06))) (q (q (w 0x85610a8aa5176d 0x1f7a1edc013043d 0x151c063844f819a 0xeec21044a58b06) (w 0x160c2a38dfb12e6 0x12941de8d0a8843 0x1fa4009800f176e 0x26a42108016894b)) (q (w 0x150c5ff44218a8e 0x143e2b6878489eb 0x143a288cd5f198d 0x5228dc58307b6) (w 0xbcc2fb8dd70a86 0x90c11f85471352 0x1292179c01307de 0x146c17980170bc6)))))) (q (q (q (q (q (w 0x74009800f0a22 0x32c2252c5830a8e 0x12a4252451b8b52 0x126417644a59492) (w 0x373c02a836f0bbe 0x1fa224cc5830a8e 0x10942afc5e3019a 0x171c2bb8287077a)) (q (w 0xdf400e84b10932 0x24e420f8a490012 0x151c2c1852707da 0x7940168bab0b4e) (w 0x3c25283b907f2 0xc5c15742878026 0x7d42af850f0e6a 0x7942cc801d0b56))) (q (q (w 0x12dc009800f07f2 0x151c2c183b91756 0x2322212ca49094a 0x109405f80b90316) (w 0x84c02a82570bbe 0xa1c4c985730aee 0xfe42d381e5005a 0x107c1dc89391756)) (q (w 0x149c2c1854707da 0x1294002800906fa 0x2e621d846280ab 0x160c2a3805512e5) (w 0x72c2da4055894a 0x83c6608bf10a22 0x113c0c5c5830a8e 0x26a46fd80168397)))) (q (q (q (w 0x8fc65886030c12 0x31c23580390b8e 0x4c0c584a9131e 0x1dea107c5470b06) (w 0x4c02a80610396 0x72c25e820e8397 0x160c2a3801d0ada 0x2fa202ac09500aa)) (q (w 0x31c57782bf08e6 0x20920e5c5830a8e 0x4c09e8061043e 0x17dc29c8ad0841f) (w 0x1b842154257932e 0x83c2b68774850f 0x1b7c4e0420f8b06 0xef422b85810b96))) (q (q (w 0x170465885770b32 0x16ac2a3823f0b7e 0x230c21043b98fb2 0xe41dc85c704ae) (w 0x1dd4254846b1982 0x83c40d80c70dee 0x151c00e80950026 0x15600480550b06)) (q (w 0x2edc4b982f307e5 0x151c1ee830507da 0x18fc32180090b06 0x8544c940c7945e) (w 0x84c2e08285144a 0x7452484a9018e 0x15404a85830a8e 0x160c1868022803b))))) (q (q (q (q (w 0x25402a801d0012 0x28bc1ed88a8803b 0xd40f6402386fa 0x4c5d583f904c2) (w 0x1604509895280ab 0x20743be829b00de 0xef452484ad0fc2 0x151c2b8856f03de)) (q (w 0xebc01185830dee 0x189c182402380aa 0x32c40e5823f155e 0x4c2c185470aa6) (w 0x8945d340c7985e 0x15dc11f83048397 0x72c3208c270a36 0x30bc01f80c7083a))) (q (q (w 0x15409b80230952 0x7400985830a8e 0x32c4294023812a 0x25400e83db007f) (w 0x184259884080ab 0x8c52480550ada 0x25400e80130b06 0x762f1803e8027)) (q (w 0x4e04a818b0025 0x8e12c825d0461 0x5a02ac20b1599 0x34a204ace01131a) (w 0x2c9c6ff40c78c7e 0x72e14f82ae8317 0x20520f6c4190171 0x83e27b84ff1aa2)))) (q (q (q (w 0x1aba109c8f11959 0x166459642158636 0xbce0378606855f 0xa6c17e430d88ae) (w 0x6943b443b980de 0x1bca1edc53309aa 0x33442a441991b6 0xa1c341441d8f0e)) (q (w 0x109623f8a488843 0x10ae16280610c8d 0x922017c02f0831 0xbc11a823904b2) (w 0xb5c16d82b90576 0xc4215800f14ba 0x3a20cc5870ada 0x10642f4442b8922))) (q (q (w 0x2cac42587eb0b0e 0x279c0074419884a 0xac404b8766889f 0x16642e084470e9e) (w 0x1cbc01786e907be 0x19742a983b513e6 0x11b4227858309c2 0x12dc24185db08de)) (q (w 0xc400982dd0856 0x1094595884b075e 0x120a017c4190442 0x107404bc4b7196a) (w 0xc42128419005e 0x2c52017cca9104e 0x12dc3c3806f0226 0x28c442a84571492))))))) (q (q (q (q (q (q (w 0x4c01783af0b02 0xbc6f689e68563 0x82c151823087bf 0x11fc1ef800f1b96) (w 0xac43f5858718da 0xac601780310fa6 0xf721efc4a9185d 0x13841f58039047e)) (q (w 0x11ac01885470b06 0x212c1ef86430952 0x2922017c02f0562 0x1202017c02f08f6) (w 0x2d1201cc46b0952 0xfe2158c00f0206 0xb62017c031005e 0x297469a43dd863a))) (q (q (w 0xb921efc1031a86 0x154c1fc83b518ce 0xa9469243eb8a8e 0x159410580550b86) (w 0xf7c08181db1a86 0x18da02ac5870012 0xbec0c14419988e 0x93c23b81630bc2)) (q (w 0x107c277826104ce 0x2b441d483f918be 0x375c69a82570e5e 0x13242c380090a8e) (w 0x1eb45b04183805e 0x90400d82710372 0x21dc1c88c7705ce 0x1c4c38386c50d0e)))) (q (q (q (w 0x88416e842d0ab6 0x60a0dcc5470226 0x14cc26a87931586 0xb1410188250372) (w 0x115c09e85870026 0x17c67780e48307 0x5140dcc14901aa 0x14cc38986c50d0e)) (q (w 0x154412879309aa 0x115c0c1800f122e 0x88416e842d0ab6 0xbc00981130b0e) (w 0x95a02ac7570916 0x151c6eb86331a6a 0x240098c770696 0x151c68b41838b0e))) (q (q (w 0xb9c07281ef007a 0x44c24582210ab6 0x78c1ef42418026 0x63434d824084af) (w 0x14c427b81831166 0x19f4343887b0e26 0x10b402a8c4f08b2 0xbc009811305ba)) (q (w 0x72a02acc6d1042 0x5fc0d1876508ae 0x16642d381c309de 0x375c1d485ab19d6) (w 0x161c264854709c2 0x1542f187a101a6 0xb1410180dd005e 0x1040544183827a))))) (q (q (q (q (w 0x195443d866f05ce 0x313c672867d0d06 0xb74216806b1aaa 0xf404a404188ae) (w 0x10b467286550346 0x1d9201ec85f05ba 0xf642f803d0082 0x1062de85230831)) (q (w 0x10467584ef0079 0x44c6ef834b0992 0x4f416282030026 0x1d940d18b52807b) (w 0x104675829f09de 0x6240c241c38992 0x24e2778093030e 0x1d940d180a115b5))) (q (q (w 0x33f40498ceb053e 0xa2c00484c90386 0x1b0c342814900b6 0xc4c01e837f18ee) (w 0x44c2c381830616 0x1e8406f80d701a6 0x4c01780550bc6 0x4f4162820301ba)) (q (w 0x1a5402380e4807b 0x8842ad885f047a 0x21dc09e82c50406 0x31dc1a6835105ce) (w 0x44c0a2867d10f6 0x1b4412985e30026 0x51433f86851226 0x1540098113007a)))) (q (q (q (w 0x11e0f183ea807b 0x7ea02acc6d0b0e 0x10b40c686af06a2 0x177469a40e585ba) (w 0x60e0818d4305aa 0x1b4430082550715 0xc6c33f86851102 0x23441a680e4830b)) (q (w 0x10b4368834105c2 0xd3410b418985ba 0x7ec0dd83848387 0x5240c482dd085a) (w 0x39438986c50d0e 0x33920c4c1130386 0x211c0c483510f7e 0x1b1434381490036))) (q (q (w 0xb7421680e50e26 0x1520c4c1130386 0x1560078587122e 0x34d431d85dd05a9) (w 0x2fea0ddc587122e 0xf402a41cb8616 0xf601780c7005e 0x30aa02ac33302ad)) (q (w 0xf1424a40c7853e 0x78c17241fb822e 0x154c3058c66842f 0x317c0f18217076a) (w 0x31b469485870a8e 0x3c030893a842f 0x161c340877b042e 0x2fa2030c5870ada)))))) (q (q (q (q (q (w 0x15c210bc5f50582 0x8ce124824f0466 0x8f634f8ca90ef9 0x299a120c3cb001d) (w 0x23441da83db0172 0x1d141458a831756 0x84c6568a1f0b32 0x16ac3ba852709fe)) (q (w 0x122c5e286e911b6 0x160c2a3801305ba 0x1a7c3b7858108ae 0x150a05cc23d00c2) (w 0xba109c30307e2 0x1a7c3ba80b9183e 0x160c4ee87850b06 0x1dea05cc69f0eea))) (q (q (w 0x1a7c2c180b90d02 0x1da426484f48173 0x65422b800506ea 0xb1451786470b7a) (w 0xb742fe837d0a4e 0x1dbc05c829b0026 0x2f142c1854700c2 0x13245ff4255847a)) (q (w 0xc240f385530b4e 0x314c01785bd0b7e 0xdd43938769113a 0x1fc22b8581197a) (w 0xa6c3bd801306fa 0x151c030876f0172 0x8f45e285ab0b06 0x115203fc255001e)))) (q (q (q (w 0x1a7c03f425588da 0xa6c22b837480ff 0x16fc6ad8ace84c3 0x9c650583f884cf) (w 0x152160c2d5001d 0x1560d48b9312c6 0x1e1203fc26500fd 0x1fe03f869f1b1e)) (q (w 0x1dbc5e285ab04bd 0xbc1a98061047a 0x1a7c05c801300fe 0x1fe31c844c80c3) (w 0x2fea05ccd010fd1 0x266a11ecab30fca 0x6243f44265820a 0x153a0c4c7e50fbe))) (q (q (w 0x1f6216ac5df08f2 0xc743cc40b98172 0x4400542e19036 0x4627b83f68017) (w 0x9c200ac0150015 0xb92138c5830a8e 0xbf447381d10616 0x160c03785810536)) (q (w 0x12a442081130fc2 0x12cc40e800f0026 0x1cf2181c0611492 0x161c2f483138a8e) (w 0xc0e524800f0606 0x2ad40a4805b11f1 0x44c0078a2503de 0x161c00984a91082))))) (q (q (q (q (w 0xd0652484b300c2 0xc2c18e81830f35 0x17a412b86468307 0x292425983030b0e) (w 0xf4c1a04257801e 0x2d94133802304b2 0x35040f18a5d196a 0x18643e082570376)) (q (w 0xc0c2c385e90c8e 0x8e0078a490966 0x5c3af8cff0b15 0x34c08280f11ae2) (w 0x17a432381830046 0x44c40e800f0b0e 0x292425984a91082 0xc0c01f801300c2))) (q (q (w 0xcec1338b648047 0x17a416d8a5d196a 0x8c16c87e08307 0x4c25488410226) (w 0x2924259881d00c2 0xb6c0e882fc8377 0x1e6c08181bb0616 0x1bc2c0829b07ba)) (q (w 0x207400780230fc2 0x12cc25488410226 0xfc00980611492 0x7bc22840238606) (w 0x95e14e82fc8377 0x160c4ee81d107d5 0x966524800f0046 0x29e2b980a70ae1)))) (q (q (q (w 0x1bc089848b0376 0x1d7c0d785470b02 0x1bc2c0825904ae 0x160c60f80610226) (w 0x1f820ddc0130046 0x3c52481bb008e 0x6ee011858313ba 0x11e00780471491)) (q (w 0x29240dd84a91081 0x29a011c0231462 0x1cc40d786a7161a 0x324441b85cb0eba) (w 0x18741ac850109f6 0x115c2c0861f0692 0xacc1f581d10886 0x190c2d5802f0952))) (q (q (w 0x160c5178bc5183e 0x10b4110806f0a8e 0x2924030801305ba 0x29e00780230a4e) (w 0x29240ddc4a90fbd 0x37b402340a7814e 0x29e05382578b0e 0x9663c683810ea1)) (q (w 0x293412c806f07c9 0x1c1c393834b189e 0x24a416f867d0dba 0x277401782b309fe) (w 0x44c0078009183e 0x18412b8023014e 0x305a053c5830026 0x14c40c684d1010e)))))))) (q (q (q (q (q (q (q (w 0x21ec16e842d0a66 0x1b6411e408790ee 0x1bc21086f8831b 0x8c05387d9047b) (w 0x95e00980610226 0x10b4072824b1045 0x1a1436889fb05ba 0x1f92072c6870e26)) (q (w 0x1cac0728a3d0b02 0x1c3c04340e58d06 0x1f9402f831b052e 0x1be40a4801b0312) (w 0x122c22b80e5028a 0x44c0e18be301b2 0x4c5d4855b04ae 0x21e007802300c2))) (q (q (w 0x1fa441285810771 0xbc0c181d1010e 0x4c08980a71252 0x2ea42f2871b0206) (w 0x184245800f145e 0x632043c0231492 0x2c0c483ff0636 0xbc06080410992)) (q (w 0x17c5f189f90006 0x6c3ec87e50fd2 0x19f40a286f90292 0x3645d480870d92) (w 0x10b42ad8a2f0bca 0x5b4053800f05ba 0x18424580130226 0x191a001c0231492)))) (q (q (q (w 0x161c2f4803d0c32 0x149c0308ba9014e 0xe001800f0046 0x206a005cba9001d) (w 0x3340538a490952 0x6ec00dc0610046 0x182001c0031492 0x23fc00b402f819a)) (q (w 0x8dc642864707a2 0x17042df8c0f0ae6 0x40c6a1820b04f6 0x8c2938547178a) (w 0x161c00785e9014e 0x8a001c0030083 0x24c00a4087978a 0x40c0048cfd0992))) (q (q (w 0x2400782850652 0x24e04380030b7a 0x2c00d86470741 0x68c4f6887d0226) (w 0x11140ff81ef032e 0xc146d68301088e 0x151c049837b086e 0x8c2938087050a)) (q (w 0x18402080030696 0x160c00982dd014e 0x184089823c8007 0x15d2005c0230026) (w 0x1f943ec82dd085a 0x1a1c38986850da2 0x41ea81490037 0xb74216855b10f6))))) (q (q (q (q (w 0x4c03081130046 0x1a5c001878d014e 0x52406a83d48003 0x1bac000867d1112) (w 0x18408982dd085a 0xc3c687e50026 0x13e4267892a8003 0x1a1c0dc88888083)) (q (w 0x458387130d8a 0x2c3c680d90082 0xb74216855b0226 0x8c03080030026) (w 0x206c01787de8003 0x12a405380230002 0xc4c32340019492 0x29c01185271492))) (q (q (w 0x42c3800f0bd2 0x245c2c380468007 0x600085870006 0xe27b834b1835) (w 0x11a430984bf0029 0x36d2005c5f10c72 0x8e17182e70696 0x228c22685a30505)) (q (w 0x28ba023c6410f7a 0x21e23d8bab0c12 0x24e23685f317d1 0x1d642bb82811a49) (w 0x11bc10b40a78b8e 0x2894127821107e6 0x79405384410b82 0x206c06687df095e)))) (q (q (q (w 0x1ef451786430c72 0x21045e285830a8e 0x416282030966 0x1f7a053c061027a) (w 0x1b0410886e10d6a 0xc1c10b8023074e 0x1704512824f03de 0x4c2228441088e)) (q (w 0x210422b8bc50f7a 0x416282030966 0x27cc32e8061027a 0x11d41d785470b06) (w 0x184a011c0a707f2 0x206c1618643064e 0x1f7c0ca802f001a 0xb14101801305ba))) (q (q (w 0x151c030813d0002 0x2c2e3402f8b06 0x8ca066c24705f6 0xbc06682491a9a) (w 0x17cc04980cf1242 0x27cc23a80231606 0x21c053827107f2 0x160c2598841178a)) (q (w 0x4c16e87bd0a8e 0x4f400082c50406 0x52011c4a900c2 0x2922017c4dd09da) (w 0x178c00040238046 0x4011801c810f 0x8c04388488127 0x1fa42c082f2814f)))))) (q (q (q (q (q (w 0x12a4030845718da 0x29c011808708d6 0x110410940938126 0xb0c11f8a251b5a) (w 0x8c00283ef0486 0x1ba40068001058a 0x151c049848b0b06 0x23ea000c01305ba)) (q (w 0x4c01e892909fe 0x1b0201ec09300c2 0x40f782e7050e 0x4c089822100de) (w 0xfc5e2809300c2 0x1fa2000c023010e 0xfc22b8001007a 0x1192000c023010e))) (q (q (w 0x4bc24f40138c82 0xd4c611402388e6 0x4bc09a86ee807b 0x21e0fb81cc80c3) (w 0xbaa049c5e311dd 0x3434042808b07ae 0x35f44ec8133175e 0xadc00087a7128a)) (q (w 0x16543f540858346 0x1f5a053c4f70a2a 0x1f640848137079e 0x43f185ad0c86) (w 0x3363f486390fd6 0x17f4066849b0bd5 0x1d444f68d80819b 0x396198800e819f)))) (q (q (q (w 0x8720c1cbeb0dd9 0x136463e405380a6 0x428581ce8313 0x1f8c67481ba831b) (w 0x65615a87e10002 0x16ac0178df113a1 0x2f343188d8d09ee 0x18fc3d385f1038e)) (q (w 0x44b781950fd6 0x65e15a87e108ae 0xa820dcc59b1911 0x6e42e585d30b62) (w 0xf5432486b10dae 0x255c39583210f62 0x19402f888110ee 0x1c1c385870d00d6))) (q (q (w 0x13542998c050e12 0x33a0dcc3c308ae 0x18fc3d38957064a 0x1e341e181950fd6) (w 0x1f7c0cb87e90372 0x25bc25b876f0952 0x43f182b50fc2 0x1d42067c7db06fa)) (q (w 0x18fc3d389b3064a 0x6e43c681950fd6 0x12dc3b784a90fbe 0x1c2c3ed837d0fc6) (w 0xad43f081970fd2 0x141c000896f019e 0x65c3f481b90f1a 0x12a44b7876f0fbe))))) (q (q (q (q (w 0xdf43d387db096e 0xad43f080010fc6 0x33e0ca87eb0c7e 0x322c007419596fa) (w 0x1f8c67487de832f 0xa9c62b41b98002 0x2d4427b899d08ce 0x17f43d3878d09aa)) (q (w 0x43f185ad0fc2 0xa44f641bb8fd6 0x256c3b780171732 0x694092812f08ae) (w 0x30e41de805112de 0x1c40e283f708d6 0x2d442dd84f7133a 0x1f8426584ef09be))) (q (q (w 0x1fac00087e30b5a 0xad406781950376 0xad40dc87e08053 0x13dc67840518fd6) (w 0x1f8c3d3805108ce 0xa43f087eb0002 0x2e1a014c2b5032a 0xa601487e9019e)) (q (w 0x146017872f0071 0x147443a844112bd 0x23bc444876e80e3 0x148c6e040cf81a6) (w 0x6ee2918e02832b 0x70e03280df028d 0x1bb20e6c8d11315 0x40c00741cf8776)))) (q (q (q (w 0x17f405c831703ff 0x148468a42038fb2 0x1f641c2834b1512 0x734368420b8052) (w 0x10543c684d50416 0x3c0828103176a 0x11ac20d82030bc6 0xa43f487a70952)) (q (w 0x42446f899c839b 0x22240a28a4d0fae 0x1b3436889fb11a2 0x13f4526420b8fbe) (w 0x1a1c0c288fd0e26 0x44c1a680cf0082 0xd2c1368a890fae 0x135410583850716))) (q (q (w 0x40c5da876f0f1a 0x1f6c069820311de 0x1f7c01487d90fca 0x35f43eb4041801e) (w 0x1720c2c1090226 0x1c1c34388770f96 0x2f8c3f289850e26 0x3c1ff8041030a)) (q (w 0x1763ef80010fc6 0x84600083c30fc5 0x2fec31d890f0fad 0xe141a586370b8a) (w 0x43f280b90ed6 0x1f5a109c0290fb2 0x68c04281870396 0x15ec4a089ed0122))))))) (q (q (q (q (q (q (w 0x43f187e508ae 0x13bc01487d9027a 0x13f436c83ed0426 0x6145f187e50fb6) (w 0x17427b899d0422 0x3c3f483ff0082 0x7d202ec1cd0fbe 0x367c390838b00aa)) (q (w 0x1f6402e876f096e 0x734020800f0052 0x2ba02ec7e907fe 0x17143a8897709ee) (w 0x1f5c62987eb00aa 0x273c31d8347177a 0x153424484cb09de 0x33b464189d90bda))) (q (q (w 0x43b784b71b3e 0x1f7c1f680290fb2 0xffc0e68041001e 0x2344364889d0fd2) (w 0x1272057c05d0da2 0x2f8c0a480d90f62 0x21dc4fd80af030a 0x10402e86c90d9a)) (q (w 0x1fa43f287db001e 0x1f8c0e687df07fe 0xed4244405d8002 0x178c02e40af89de) (w 0x3d4007405d8fd2 0x24e04987e881eb 0x71460a85190b75 0xf4007418788d6)))) (q (q (q (w 0x4d409b8bb50fae 0xa43ec81870212 0x31045da821e807b 0x17401e87eb0a42) (w 0x21b4007403d8fd2 0x1f5c00d80ce830f 0x6e1c2834b10da 0x3c020820b07ce)) (q (w 0xa410187df0fb2 0x34c264878d0976 0x5d40ce40cf8bc6 0x82c00d4175833e) (w 0x10408183e90f1a 0x16ec21385e3001e 0x80c3ef87d9019e 0x10200dc02901a6))) (q (q (w 0x178c0b98533080e 0xa4069820309aa 0x1a1c389867f0d16 0x178c00781030f1a) (w 0x21b42688974819f 0x26742f1800f0082 0x44c00d87d70fd6 0x1f7c06781450212)) (q (w 0x12a401e401b81a6 0x1fa4049876f0036 0x145c163401b80ba 0x147c2dd403d87ea) (w 0x4bc0e74041897e 0x17402081c51882 0x10600d8b2b05a2 0x25a049c2bb001d))))) (q (q (q (q (w 0x25e00784b7098e 0x120c24485131969 0x2144f640cf801e 0x26743fe88710fae) (w 0xf0c01487d90fd6 0x1dbc3ef80010fc6 0x10f45d78052810b 0x2d405e808b011e)) (q (w 0xe2c1a5828b0376 0x1ec437f86d3070a 0x1e9c3ed805b07aa 0xa43ec80010fc6) (w 0x25bc4a040538142 0x1f8c1e18053016b 0x27b405a40538002 0x1f7c00087e30786))) (q (q (w 0x68c02940b58082 0x16ec3308529016a 0x36437580850992 0x3c04b876f030a) (w 0x1f8c3f287db0bc6 0x1043ef805d0002 0x134426684cb0036 0x14e3f484d50f1a)) (q (w 0xc242948a0f0169 0x36447e82690cc2 0x25c3b78185010a 0xc5c18d8311001e) (w 0x1f943ed80530616 0x1f6400087e30f4e 0x6c02087df0052 0x1e3426884cd0996)))) (q (q (q (w 0x2dc2029c7e909aa 0x3c0ae815702d2 0x5b468184b70bc6 0x446587e280bb) (w 0x1dbc6ac800f030a 0x6c3f4805300ba 0xdd202ec0410fbe 0x1d440fa808588ba)) (q (w 0xa43ec84b700aa 0x17243004097801e 0x19fc34388810e26 0x339a05ac9ff028a) (w 0x1c1c44086010b36 0x36c06a898b0e12 0x1dbc0c28be3016a 0x2e46ac800f012e))) (q (q (w 0x1f7c029805d0f1a 0x1fa43f2801b0082 0xa43ec80010fc6 0x14e4eb800e8037) (w 0x3a02ec0dd04a5 0xb5c007409783b6 0x356191800e816b 0x3a07ec0fd001d)) (q (w 0xb14083410385b6 0x3c6078800e820f 0x3a07cc0f9001d 0x7840074105820a) (w 0x67e15b800e830b 0x3a0ddc2c50685 0xae400741cb859a 0x73e0f1800e839b)))))) (q (q (q (q (q (w 0x3a0edc1e7001d 0xb141a241e183d6 0x79e19f800e83c7 0x3a0f5c33d001d) (w 0x26e4007420b915e 0x84e6be800e8423 0x3a10bc945001d 0xcac007421d939e)) (q (w 0x8ce537800e843f 0x3a11eca5b001d 0x3b4007424394ba 0x9263ca800e81db) (w 0x3a125c9e5001d 0x2eec00742579512 0x99e5ee800e84b3 0x3a134cbfd001d))) (q (q (w 0x3440074271920a 0x9ee5fc800e81a3 0x3a141c32f001d 0x1aa4007428592c6) (w 0xa863d2800e850f 0x304a153cba3001d 0x341400742b3858a 0xae669e800e856f)) (q (w 0x3a15dc471001d 0xb145f742c399da 0xb3616283fc858f 0x3a168cdc9001d) (w 0x152c00742d78bf6 0x5fe162817e85b3 0x3a162c3ad001d 0x2c3c00742db97ae)))) (q (q (q (w 0xb2e165800e85e7 0x3a17dc2ff001d 0x15a400742ff97b6 0xc0e5d8800e8603) (w 0x3a04cc099001d 0x32d40074305967a 0x5a60b4800e860f 0x3a0a7c14f001d)) (q (w 0xb9400740e981d2 0x5360a6800e85cb 0x3a147c28f001d 0xb54007405580aa) (w 0x996132800e85ab 0x3a184cacb001d 0x2a046e3400f92da 0x4cc09686f48627))) (q (q (w 0xc6e03585508267 0xc8626f84ef0029 0x164a191c9e314a5 0x18ca192c2e71106) (w 0x17c40e38d8d0016 0xca632187bd1096 0x16ac2d68b831095 0xe741458ca68657)) (q (w 0x190c00088430afa 0xb8c1ab8324865f 0x16b465981d503a6 0x14dc6b7875c864b) (w 0x7dc09e81a5035e 0x14ea198c0011086 0x2114192433b8c86 0x210c2be81f71052))))) (q (q (q (q (w 0x16ac19743258002 0x21242f881c71932 0xcc4192884b0bc6 0x442181f70f7a) (w 0xd2c195832e838f 0xcc434e887b05c6 0x442181f70146 0x3122051c53b038e)) (q (w 0x71e05187df0676 0x7f60fe829111c9 0x37c03283b10645 0x2af41a48b0111fa) (w 0x14042bd887b113a 0x16b422b8bd909f6 0x172c66887148523 0x1c1c39383851316))) (q (q (w 0xa5c28082910d92 0x15ec0fe849317b2 0x7f622b83530b5a 0x2102148ca3f0de9) (w 0x129c6984323985a 0xcae1218554864b 0x8520dbc4b5036d 0x318464342158622)) (q (w 0x1b4c343814900be 0x526089898b0e26 0xe2418a834b030d 0x266a188c29b1566) (w 0xa64126432f81f6 0xcee56981568663 0x34414182051435 0xb142b640d181fa)))) (q (q (q (w 0x177c07e813d15a6 0x227a102c0fd0582 0x4f40de833b050a 0xe4c5ce8d84837b) (w 0xbcc43c81bd0776 0x34407e813d15a6 0x2b4c5cf887881a3 0xc0c37a80fd027a)) (q (w 0x81406885df08de 0x12e464940d19036 0x24fc5b7884a837b 0x7dc114869d10f6) (w 0x12e414c81bd1012 0x1f7c02d80011086 0x6f4191881a837b 0x49c3ef875d0afe))) (q (q (w 0x210c420802b00fa 0x327a003c0070002 0x1e293800701f6 0x84a0dec5270645) (w 0x206c18b82e101ea 0xafc0d68290840b 0x16441a582ed05e2 0x724404811d040a)) (q (w 0x212c2be829b0b5a 0x30a4320863d1092 0x210c3ef81bd1036 0x330400384b90002) (w 0xa7c24940078972 0x4641858b2c837b 0x29e461d84f70b4a 0xa6404242058c72))))))))) (q (q (q (q (q (q (q (q (w 0x68404287988523 0x1f7c0d4875d0532 0x21040d5881b18aa 0x20444254085800e) (w 0x7bc0fb85ad1012 0x1a8439582f91592 0xc544e186cd0d9e 0x6843cc81ab1036)) (q (w 0x1b400088430afe 0x1d7422c8c550fbe 0xb8600388410352 0x16b440482d91095) (w 0x1cac17c8ac903ee 0x1ef436686cf0d42 0xbce3ef80011086 0x7440fb82111011))) (q (q (w 0x8ae3ef822b05f2 0x174c20782750b19 0x19c439880ab0152 0xc2c11586a50d4e) (w 0x30941c5831905ea 0xa64000884305e6 0x116417088490fbe 0x4421857f00da)) (q (w 0x31543ef80071082 0x6843cc81ab1036 0x21604281a90eba 0xd2c3538c6b05e1) (w 0x2b240de81230e62 0x1b400088430b5a 0x210422c8c550fbe 0x5ac37a40ab800e)))) (q (q (q (w 0x13dc0a980f302ca 0x287415e81270f32 0xbb412282f10622 0x1c9c1a586d3113a) (w 0x2b2424981230e62 0x2ac3ae84570b5a 0x1c42080011086 0xa6c62a80850fbe)) (q (w 0x2812055cc550fbe 0x2912079c63906ee 0x48c1bb88c70502 0x2ac42580f30002) (w 0x358457087268157 0x210c0fb80071082 0xa6c05588090002 0x174a079cc550fbe))) (q (q (w 0x1e0c22b830b055e 0x1b0443d872b0d92 0x16ac502834b191e 0x4421829b01e6) (w 0x31543ef80071082 0x212c31c80ab1012 0x2ac40481f7196e 0x31543ef80011086)) (q (w 0x4421857f0a76 0x3442055cc550fbe 0x3ce1c2828d0632 0xb9c185867b1385) (w 0x291c180875d0212 0x21400280f9050a 0x210c3ef81f70156 0x1d7207ccc550002))))) (q (q (q (q (w 0x3d403987990522 0x227c0ad815701d2 0x214003884101f2 0x315440487df0156) (w 0xa9c003c13d15a6 0x3f410940738156 0x2ac0038073023a 0x65c30680ce800f)) (q (w 0x2124569887901fa 0x21409e80ab000e 0x1ce14e8d1c800f 0x2162f1800701a1) (w 0x206c04289071091 0x24c4d84007800e 0x2ae07880b4810b 0x11742e98ab9195d))) (q (q (w 0x2bd40a040b5853a 0xb22068c11303ee 0x1a2c489816f0042 0x11a40dd82588043) (w 0x65411f824709da 0xddc3d38c1b148a 0x2eba074c0010052 0x622078c1870606)) (q (w 0x60a07ac50d0a12 0x147c09a812f1bf2 0x12a423583f70942 0x147c6fc8c7c81f3) (w 0x476254846b0a32 0x3e408e80cd093d 0x142066c4a908d6 0x2dbc3f5405180e2)))) (q (q (q (w 0x1043f084a900e3 0x4ac3eb40f9819a 0x42407c87d91b12 0x2e4254846b093e) (w 0x1f843d3846709ce 0x3d406680290082 0x1043f084a908d6 0x1c5c2d04041819a)) (q (w 0x1f643eb89a10e82 0x16b402087df0052 0x222a066c0010fc6 0x9945e1834b1616) (w 0x1f6400087e3019e 0x3c207ac19f0052 0x1d1c36983850696 0x3c60cf80290fb2))) (q (q (w 0x2ef45d7863b00a5 0x3c430f834b030e 0xa40cf80f509ce 0x1f8c2d685fd0966) (w 0x14e06685e30002 0x2e418b84e7019d 0xa43ec80530406 0x12cc03885fd0966)) (q (w 0x10ec53c87ea80a7 0x1dbc3a885bb179e 0x6b40d8841703ea 0x139400985410a7a) (w 0x1f8c02980cb0c82 0x1f7c01487d90002 0x6a009c4b30082 0x14e00987e1091e)))))) (q (q (q (q (q (w 0x1dbc0a48ae30fad 0x11342658053096e 0x1f6c3d387e50c72 0x1043ef80290fb2) (w 0x14e00987e10036 0x10402981b90fd5 0x3742029c0130fc2 0x13c403f87eb0002)) (q (w 0x1e9c00d80530f1a 0x4c3f080410fbe 0x3a427981948027 0x16543f585f10c72) (w 0x4c27b80010fc6 0x1892029c0410fbe 0xa43ec87eb1a2a 0x1043ef801309ee))) (q (q (w 0x167402980010fc6 0x29c33087e08053 0x1f5c014876f0226 0x1f7c00087e300a6) (w 0xa600984f70082 0x1f7c00085950fc5 0x1fac00984f70082 0x6c3f080130a2a)) (q (w 0x76c10840138052 0x6e119821f049e 0x16da014c00100f1 0x116c3114041913a) (w 0x1c647086c880a7 0x17c46dd82b30c25 0x29e26182ea80f3 0x192205cc2b70025)))) (q (q (q (w 0x3672066c10b021e 0x40f482fb0c86 0x1bec42140cf833e 0x312400940e98002) (w 0x194554842e81e3 0x23440a58145160e 0x73c00940f58d0a 0xce4278872c81f3)) (q (w 0x10a085c6430f7a 0x2a430f89c10cd6 0x19cc44e89570ca6 0x1ca427d850109a6) (w 0x23045cc87310e4e 0x1a414e845d171a 0x1d72021c5ad0afa 0x212c2cc8043145a))) (q (q (w 0x20a442288ad0c2e 0x190c00088430f7a 0x32ba021c0070ef6 0x1d7414e845d16f2) (w 0x212c2d6835d055a 0x1c3bd87bd0be2 0x190c00088430afa 0x2d4156875c80d3)) (q (w 0x1ef40e3880906b6 0x190c00088430afa 0x183c2cc80070ef6 0x7a4193853700d2) (w 0x1c4208043066e 0x42c3cc86430026 0x1c051877a8087 0x92c039875c80d3))))) (q (q (q (q (w 0x1a40f483290b5a 0x210c009857d0f7a 0x132c42086430002 0x59a034ccfb0086) (w 0x4c3de80cf0a6e 0x1c3bd810b1082 0x202467d80430996 0x132c03f404380d2)) (q (w 0x16ac45f8b9909ee 0x15f43de820508ae 0x4c14d80011086 0x186a034c0431036) (w 0x115c037825f14ea 0x1a442585ad0536 0x4c00088430afa 0x10c40d80070ef6))) (q (q (w 0x15746c9868280d3 0x1bc4f786050296 0x2102039c29b0afa 0x212a034c06919f6) (w 0x206c00980e9008e 0x139403488090086 0x2c240018b34808f 0x1c3bd845700de)) (q (w 0x3a4425829b0afa 0x4c000884303ee 0x11c42080691012 0x6ea001c0431036) (w 0x91c005801509e6 0x363460d840b047e 0x18e42f88001148a 0x10e62480028017)))) (q (q (q (w 0x4b400b40478c72 0xa034c257030e 0x11fc66040a384d2 0x16240e7823d0aaa) (w 0x154a051c0030146 0x1a2054c2430b12 0x16b433b40b59a1a 0x28c18580011086)) (q (w 0x212c02186431036 0xac05340cf808e 0x33c4048207016a 0x87c0e780a90396) (w 0x10c051860b03d6 0x62a015c0030f7a 0x28e3688713160e 0x19f43428687106a))) (q (q (w 0x3744bf8109028a 0x1a1434380a2814f 0x27d402d8b410296 0x35c43ae80a70556) (w 0x1ef4414884508ae 0x37418580011086 0x29c12e80070ef6 0x210c3de8829108a)) (q (w 0x28e003877b0002 0x16b405186771011 0x28e18580011086 0x210c414884503f9) (w 0xac023884b0002 0x2c52053c0070ef6 0x64c1d7875d00d6 0x115c2788101090e))))))) (q (q (q (q (q (q (w 0x235c08481330af6 0x20241038373122a 0x28c3cc832d014e 0x1dec00088430f7a) (w 0x11c4258003000e 0x2c1c05840a38056 0x1cac38985310cf2 0x20a42fe86830d0e)) (q (w 0x1e64023884b0b5a 0x15ec051881b0672 0x29e22b80011086 0xc6c3ae835d0559) (w 0xc9c19b8643014e 0xce43cc802b0f7a 0x1c3bd80a31036 0x29e6a988408147))) (q (q (w 0x10a051c0030146 0x169404040438c86 0x1a0c21a85588103 0x4cc0a283bb03ca) (w 0x1dec3de897f0212 0x1ae2054c589000e 0x4cc069853709e2 0x15ec3de897f0152)) (q (w 0x20a40fe880908ae 0x10c40d802b108a 0x4421884b0b5a 0x1624003877b008e) (w 0x2b5c040402b8006 0x330401585a503be 0x29c00180a30b12 0x1345d940038006)))) (q (q (q (w 0x12ac07e812902b2 0x10e11c80128057 0x61a023c2fb030d 0xac120404d86b6) (w 0x20603b80168057 0xe5a051c5d90581 0x29e1af824f14be 0x177c2b684b70589)) (q (w 0x330400940a98586 0x57401680168163 0xa74527402d973a 0x2d642a884d0ebe) (w 0x20a067c4b500a9 0x286c25a8169173a 0x202067c0cf037e 0x286c25a82a102d2))) (q (q (w 0x5a40414081819e 0x12dc02a8b9d02ba 0x2a643c80a90726 0x20605480810505) (w 0x20203bc0770025 0x1d34009408181fa 0x33e0fb89a48153 0x15f450e8a21180d)) (q (w 0x178c040410b8b5a 0x408f8776821f 0x28a4405411d8962 0x4942628366823f) (w 0x49623584b10002 0x2df443380010919 0xfc0928007096e 0x49e6748866824b))))) (q (q (q (q (w 0x492095cce91019 0x6da087c10f120e 0x1624009412581ee 0x52611a80128283) (w 0x54e1c589fd0df1 0x520b2cd0d030d 0x41a0b3c5170a3a 0x5ae242848109e2)) (q (w 0x351a0b7c5211b71 0x18f40c641838002 0x62e28f8c3c8313 0x1dda099c1370265) (w 0x68c04a418d8002 0x64e27e83aa812b 0x31a010c0e10041 0x75407f40c788ba))) (q (q (w 0x656154801281ff 0x4a0cbc2ab0025 0x25c00941ab83ba 0x6c61518012812f) (w 0x4a0dbc2a50025 0x1ec009407d80fa 0x1d603a801280f7 0x4a0c2c1850025)) (q (w 0x81c00941b9845a 0x6f610480128377 0x4a0dfc1df0025 0x83400941c783ca) (w 0x73e11880128397 0x4a0eac22f0025 0x88410c4013846e 0x77e110821a83bb)))) (q (q (q (w 0xb0a041c2210105 0x1ec05f41e5833e 0x215a03dc08d032e 0x43c40f41eb8002) (w 0x5a0fac0010efe 0x1f403b81b918e6 0x1a843d886da8373 0xf3403783c3129a)) (q (w 0x48419941fd92ae 0x2e9c2778c7c8243 0x401e82230407 0x1474101420588d6) (w 0x40420a420388d6 0x4bc1dd816e840f 0x80c61c82071432 0x11ac000803d0f82))) (q (q (w 0x504340416f840a 0x13c44b388a28407 0x81607b803f1186 0x20a07fc34d01fd) (w 0x1545ce815d02d2 0x5a041c0f70342 0x5a62ef846f16fe 0x22345af80ff010d)) (q (w 0x1adc43d86a305c6 0x323a07fc1f70d66 0xc54005834b1936 0x81e40e8001109a) (w 0xc3a028c46b00a1 0x82664a86cd0d42 0x3f40fb80550ebe 0x836040881d0536)))))) (q (q (q (q (q (w 0x87431d81df05d5 0x202c0cf81e516fe 0x15e431c8525041a 0x42b685eb109a) (w 0x79607e80810f36 0x13dc25083bd0215 0x42e2358c41026a 0x2c7a008c3bd0021)) (q (w 0x287448f84f703de 0x4d62d6891d113a 0x3f40a781691219 0x1834105414f8bda) (w 0x27845ef80168417 0x41401a8216841b 0x4d41a58b48806b 0x17b42bc8137030e))) (q (q (w 0xbb413e81de826b 0x55615f813102aa 0x2c20a7c2a7029d 0x6ec1274219896e) (w 0xdbc15e82f10437 0x72c00b421d8fba 0x88646488c7057e 0x5840b18da3002d)) (q (w 0x7920b0c199033a 0x20e25b82190106 0x58e25b85e30a49 0x214c10282070f35) (w 0x20c2f184b7021e 0x58c0a740838432 0x20e041880b096e 0x1d7a0b1c7c105fd)))) (q (q (q (w 0x5640d4805b0662 0x12dc07e838302ae 0x43c40e81631016 0x442682190afe) (w 0x158a0b1c08310aa 0x442683c30afe 0x74c1498bbe8333 0x178c0b141e584a2)) (q (w 0x15fc202823a840b 0x238c20442078b5a 0x81a111c5ad123a 0x88c34e872703ca) (w 0x16542d985030246 0x66440582050536 0xf0c041885502c6 0x213440e82190afe))) (q (q (w 0x1f044168001021e 0x66607c821682c7 0x61404b842302c9 0x8cc10f41658f82) (w 0x1f040b284230422 0x6140828216830b 0x1b246ff416582ca 0x11f43da41858446)) (q (w 0x21542928639043a 0x4440868655030a 0x4043cd8ccd0212 0x1df442787c1105a) (w 0xf0c2bd85fd02c6 0x640b28001109a 0x156430488ec8033 0x50432e83bb0bd2))))) (q (q (q (q (w 0x19d200cc019038e 0x71e27881a314fe 0x1e6c6668cf30309 0x1c9c632875f038e) (w 0x13dc21182230cfa 0x1f0441685ad0b2a 0x15ec0b1877d109e 0x50448b41c78786)) (q (w 0x1d603a8b5883cb 0x5c102c197011e 0x8460d1873b0822 0x6140608111140d) (w 0x8443cd8107199a 0x108c3af82230cfa 0x71c27b80d31ba6 0x640f288550b2a))) (q (q (w 0x20b42bd83c302ca 0x58c3be884f0f82 0x73a00cc001109a 0x187a060c2eb04f2) (w 0x10a083c3550b72 0x6f4025824f012e 0x216c6ee88128097 0x12e02581ce812f)) (q (w 0x5962d281bf0aa5 0x1de03b807d002d 0x373203ec1b902b5 0x58c42041858696) (w 0x24404e8014837b 0x52048c0bb017a 0x298a04ec46108be 0x6f43be40bb83de)))) (q (q (q (w 0x57408d8076817b 0x23c0cb80be837f 0x9fc0ef40bf8346 0x4fc3478950838f) (w 0x71a066caf1019a 0x6744818dd5009e 0x2043b9404f8246 0xddc40940819006)) (q (w 0x3f4306802a827f 0x25e2015c4ab04e2 0x28421d8cfd032e 0x245a786330c5e) (w 0x4be0978016833b 0x106a07dc0fb002d 0x71e23584ab01fa 0xbc412882bd0435))) (q (q (w 0x33f40b041df85da 0x586004808b011e 0x79636986bb04a5 0x86e389871d0851) (w 0x140429880410e0d 0x16644e840418896 0xd3c07a86d08447 0x19a4062808881eb)) (q (w 0x7946ff8145140e 0x19436986870d1a 0x14c45a0871300be 0x115c18a80dd1ae2) (w 0xc54038834e8113 0xd2c0ef885880e3 0xaf417641df8012 0x7960048d0d049e)))))))) (q (q (q (q (q (q (w 0x8ae3ce80f70efd 0xe2116c43f0f0d 0xe600484670862 0x9dc0ee422f8996) (w 0x4006815483bb 0x33f404f8174801b 0x68c4da817f049e 0x6ec0f2409f8012)) (q (w 0x5566f282f102ca 0x19420b2c1b71a0d 0x17d42d2824f06c2 0x190c30986170bb2) (w 0x25543c841758012 0x368431841e5902a 0x8c617682f10bb2 0x8ce284850d0649))) (q (q (w 0x1a6211acc3f0749 0x52c13682f7018a 0x1740b8838b09d2 0x31618a80dd070a) (w 0xe142968b071421 0x244c368871300ba 0xc5433f86850d0e 0x2ca44688adc80bb)) (q (w 0xe144c48aa90da2 0x93a0b8c353168e 0x241ae42378012 0x8ee00489ae8473) (w 0xcd20ecc00903b1 0x24516423d8012 0x9060048a8c847f 0x2a8a10fc009043d)))) (q (q (q (w 0x241f942458012 0x93e0048c3a848f 0xae2129c0091a19 0x2441f42598012) (w 0x9a600482ba84cb 0x24ba136c0090821 0x2433a42718012 0x9de004839e84eb)) (q (w 0x105213fc00905b1 0x2417d42818012 0xa160048cfc8507 0x92213cc00904f1) (w 0x2412542498012 0x49600481248497 0x6a03fc00900fd 0x24189401b8012))) (q (q (w 0x136004804c851b 0xab2023c009008d 0x2405342918012 0x8460048210814f) (w 0x12a106c0090419 0x24060404b8012 0x26004821c8183 0x16b40fb8a151ac1)) (q (w 0xbc63e421d8b02 0x8962358c15044a 0x872149c2390731 0x1da14ec06d053a) (w 0x39e0ad815701ce 0xa4a0adc64301e1 0x65611d81a5032a 0x31635d868d0189))))) (q (q (q (q (w 0x7ce0f9826f0451 0x16ac36989091409 0x8a62998b990e26 0x1c4c4e080110a55) (w 0x115c34186870dc2 0x62e0c582468023 0x14601e863900a1 0x13dc4e089590a55)) (q (w 0x115c5d981c5077a 0x13dc620812e84df 0x9ac24283af160a 0x9bc084814701a6) (w 0x11ac22b806f0022 0x4dc11240118b02 0x2e1c3ba86fb0ee6 0x1e1a0a3c0010efe))) (q (q (w 0x44000814700a2 0x8bc10180111276 0x10c40b540118952 0x7140c68a9f000a) (w 0x207437d880b026e 0x44268855170e 0x8cc140400588d6 0x145458cc909ca)) (q (w 0x138c00a400588d6 0x7209bc50d0466 0x80c00884a9000a 0x1460008050800b) (w 0x442548005003a 0x91c0948c14800b 0x191c01c80b3005e 0x43c258846b151e)))) (q (q (q (w 0x460028235023a 0x193201cc315069d 0x226c00840b38002 0x30c0214005800a) (w 0x2ec5b54011839e 0x10e1e185ad123a 0xa6c56481fd0e51 0x305c6b48c4c8177)) (q (w 0x268c03283d50fce 0x37466684d3021a 0x14c2061c3c308ae 0x198c1c541299ad2) (w 0x5ae1b48c4e828f 0x19f20c6c10905f9 0x35a420141c59712 0x13fc0e2814b07aa))) (q (q (w 0x716666810d01ba 0x8ec0ca81b10479 0xe740d88240832b 0x15fc4ae42258732) (w 0x235401c422f8786 0x8ce27f80708073 0x118a075c0eb01f5 0x6ac2ab803b076e)) (q (w 0xee0cb807b011a 0x75c0af84cf02e5 0x38401086910592 0xd3414b86550d56) (w 0x32fc0fd868906a2 0x21dc5fd83850716 0x1c1c36986bb0d1a 0x115c29887130e12)))))) (q (q (q (q (w 0x21c1394021862a 0x194c38f872303a6 0x1cac4688d61160e 0xdd40a3887b0d42) (w 0x1b2436686cf0da2 0x115c559829b0b02 0x13e427e807b862a 0x23627b8118810f)) (q (w 0x33e2bf83c3019d 0x4424812710b5 0x3ee00285e301c3 0x14e0be806b00a5) (w 0x3ec05e884d1082 0x49e0e08001000a 0x20320afc1c102b6 0x5ce00081f50226))) (q (q (w 0x40fa86671019 0x1e7467487a282fb 0x2f4029884c8357 0x1a1c674817c80a7) (w 0x74e27f85310e26 0x298440a80dd01a1 0x1e240e9878710ba 0x115c0d5815f0b02)) (q (w 0x14093800300a6 0x14e0e0837d0002 0x1d843b38ce90ebd 0x8bc3bf40d18eba) (w 0x14c438986870aa2 0x217406e8a0c824f 0x1e2409384ff0f0e 0x6ac2f4857902b6)))) (q (q (q (w 0x400280030c86 0x22aa093c0fb08ae 0x42436e82f1123a 0xf0c2bd862307c6) (w 0x2104035845b0b5a 0x49c05e8855109a 0x3440e0805306c6 0x6bc029c0050002)) (q (w 0x203c0e2880c824f 0x1c627f842d00e2 0x365403882330ee5 0x56e0898ccc80e3) (w 0x1c43c3885d102a 0x253c40540718356 0x215440e884d02bf 0x140018071017a))) (q (q (w 0x3ec00e40718002 0x77a093c12700e2 0x134c02e8989140e 0x20c442b81190112) (w 0x42467483150002 0x13fc3dc8111021a 0x46ca805d9a5e 0x1b4c34380c48113)) (q (w 0x30e06185330e26 0x209c22b80c58af6 0x1e1c42e883d10c6 0x40d581af0112) (w 0x14001812700a6 0x113 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,16980295766),(2,1761333),(3,14362550358),(4,1148518521837371432),(5,1148557006086848565),(6,118209782112297),(7,106114818875444),(8,70126183859674299409661992),(9,1044931881714384936),(10,14631420108),(11,9798992004),(12,76472823056181831385227304),(13,1139512972588269620),(14,16912220213),(15,56831149707677812535844767440579002384),(16,17614238570640713485497658243241279517),(17,122060287959187),(18,436875554885640197),(20,15101288663),(21,1157564206884790324),(22,7969736621752241520786),(23,16980353230),(24,17047003262),(26,118209781997620),(27,548888),(28,314466089897960454147268845597),(29,554649429545173411922241953832),(30,1148544363515281623),(31,16912449632),(32,69825901371471),(33,15237834833441866965079),(35,106115154231348),(36,104465886683271),(37,70124560519167615516966952),(38,869295344940400692),(39,631418941461381934648392884265),(40,140204712853719),(41,76775054412039286588309557),(42,972861642084851764),(43,193520556818511),(44,7305658333200229924999),(46,4665407340838129701936108713451549),(48,968379483135443008),(49,38386973832963681350393873),(52,104465886642228),(56,628950012780069941160417886261),(57,3800466164084902141972),(58,6493974569610130808872),(59,84122438541352),(60,5192928284427907756267380466221109),(61,171519927166713720058628922628739583778845),(62,70427898810238694960840744),(63,140204712902876),(64,819690320177823768),(65,140202766180448),(66,707147614802567220),(67,171519927166726102179104870564404218109981),(68,628950012779930315278049353781),(70,1004356047580135465),(72,539804727765020336780639010951),(73,12013690932),(74,990895282651799686),(75,76170812957718852141391897),(76,138548733771828),(78,123709689569425),(79,347129889444464141245380699551218879529013),(81,138001326964788),(82,1013423726082072711),(83,77380661420819881385214124),(84,17114341416),(85,97867541930036),(87,118761014403220),(88,1769512),(89,16912269365),(90,628943061456390936976918126600),(92,103366374359080),(93,2231322579062905054601161805733913),(94,123159664394264),(95,7674624743720103247912),(96,70124671231164953828556840),(97,144297005627751488255650353426041848176665),(98,17614360272525976147745826737196605465),(99,436900845264011281),(100,292766963879583764),(101,16913277052),(102,49183545378065376905500901325257498645),(103,31133049948863736691630088),(104,9371981940518412222480),(106,106115557187636),(108,53332153065494),(112,1144052858179518561),(113,1033125766064871882756),(114,106115556941876),(115,7969714102104837242920),(116,7895778467983726665769),(117,10268876934),(118,118208037281844),(119,10537312390),(120,2097192),(121,435582533303392589543607963695422059651101),(122,21103644608683843855147266000799604756),(124,11073388584),(125,139654888955957),(126,10268876852),(127,765078984613005925650356674601),(129,103365100077108),(130,10000310324),(131,1720444883556638767),(133,65289926967197446137372713),(135,1581209),(140,436900845264011305),(142,14429659283),(143,968380034971336758),(144,10268893316),(146,15100780697),(147,76775054506617627810660405),(148,463924094242054224),(149,8486321998864073809974),(151,118207634522244),(153,100615448461398),(154,534855083486168909834145398832),(155,123710025187543),(159,1148556456263385142),(160,1908776),(161,31435023104297871358459912),(163,3984965138267337359408),(164,1044926384022028328),(166,689133765310586932),(167,118759537975348),(168,1585335794821365789),(169,2398346971950914674710),(170,9335097440876469862440),(173,3800421122591875637273),(175,554652148410579747048499191833),(176,77077212075463599038013581),(177,123155570753623),(178,6457081081462711713832),(179,140202699579596),(180,7969943799979484283012),(181,436900842579345425),(183,9408848402670087807072),(184,21103644608691701909890769986515050500),(185,819711213113442327),(186,1139531664957341879),(187,1153061709319487599),(190,84631522447281867549220893),(191,5111711971772292256281481385705525),(192,8302034751047790207121),(193,141295700721728),(194,14906410468448550789173),(195,104465886789684),(196,17114603739),(197,972895730904744068),(198,45640786829414907450171400),(200,193520556802065),(201,468427693399597064),(202,140750441652264),(203,97318390079528),(204,100615246479400),(206,5192928283521213400546013439205416),(207,12282388532),(213,9371981903127164674076),(216,106114751782952),(219,97318524297256),(220,8597006981203166830632),(221,100617059360808),(222,123159664861280),(223,7969714099905679753256),(225,1261037034399776773),(227,118211258556468),(228,38387453524891682856165417),(229,100616522227752),(230,12550823988),(231,1044931881714614312),(234,792724804889280552),(236,106115557081140),(237,11611185204),(238,1035927981732978729),(240,11074052148),(241,9298023808194401632309),(242,76472675527312519599669276),(243,139100905775156),(244,139101174472756),(245,876646),(246,131406673617037),(249,945875655210623438293335089160),(250,6845628440),(252,623989487615691907004544237716),(254,1042376948950021300462459101209),(255,10537312308),(256,874017103607209583076580728841),(257,1761320),(258,6383294111765278810152),(259,61147063979166056819113601275800158249),(260,309516444290947973990217654289),(261,77682818935634202425761844),(262,7969961814379671470212),(263,75564984988835240177492022),(264,67102135204090511493201960),(265,100615381483572),(266,15089999660526313381934),(267,100616321007668),(268,1253416),(269,1945612220541706319),(270,38387195238923064110817288),(271,139100905914420),(272,1148518520360828968),(273,8744252144078453194832),(274,9445872482560639238184),(276,5192928284423258622763068528533552),(277,1035909834756816920),(278,1143996227424321560),(279,31133418946813199999377416),(280,77380661330755035797577878),(283,12483674284),(284,12953575596),(287,140750441906321),(289,124805576818740),(290,1153061707238981804),(292,8117540254073347932212),(293,140750441553972),(294,314468205850118613582657953800),(295,9445881522748464226476),(297,12819292332),(298,120411020042388),(299,104465886666804),(300,783716505653289012),(303,495449289687285801),(304,563003284097671197),(305,999920074092650643),(306,1153060605781270673),(307,100616925061172),(308,140204712902708),(309,118761685418117),(310,8191178622027387027601),(312,1153060609606402205),(314,9335043388883103547537),(315,9445872497404247769248),(316,12819341489),(317,100616321081396),(319,140204712583220),(320,122060220309636),(321,106115691372596),(322,17114325164),(323,140754468184116),(326,77378373754333264321159318),(327,1134989028707237940),(328,1153027620231135377),(334,4685936918813850542097),(344,106113879220276),(346,1843393),(352,103366039601204),(355,9334737104521325355032),(357,118760410341428),(358,633901772974222062692798234677),(359,3579091732647842619414),(360,1261108504467546120),(361,15101255830),(362,1067469123385524276),(363,15570346036),(365,990907379897016372),(367,572008833883758614),(370,1044954423179378740),(372,8191210155471317213326),(385,11946467380),(386,137999716352052),(387,116009483796532),(388,990910679371456564),(390,65289927304954773403672601),(400,14832746653),(405,1044942876696543284),(407,120960775823493),(423,1441221704109490231),(440,105562780344361),(442,4612122911576070422557),(451,1441187619047702545),(454,17114603677),(455,193522435891277),(461,16980385940),(465,14161658053),(473,12102523335812036231172),(479,436899747497435206),(484,10920940888539839799313),(486,12101528030948404568089),(492,106115154288692),(494,4611978774945101717526),(509,202866808307799),(518,1153060607593480340),(529,1008906931979452512),(534,1491011),(537,31435650401713008331268121),(540,227057674805335),(583,17114833112),(587,2089185),(593,33249260505569135985737753),(608,738676660283441285),(612,17114554525),(619,1382790498151249048521751127997607798269591556),(621,87971199107220),(642,14942159953224739758086),(666,4685968447862754230310),(669,138552827101237),(674,9445746396616225054880),(676,16980385980),(683,7637744768020833730696),(694,1900697),(714,69825901346903),(718,17114833049),(729,572014333119815728),(737,140204511453359),(744,1148557007093506231),(770,216195324652494868),(776,118204009881625),(784,1153060608465920216),(785,463918595743858696),(788,2398355975300804952081),(790,140200551833772),(797,1135012671898640540),(805,463918594066292758),(806,138553900974133),(807,69521499201579596099428377),(810,1823994134176776196),(811,1842008532686258180),(813,10920940892388331929625),(815,31435871731111196889497625),(816,463924094242054166),(818,138551350526005),(819,10330568524685056909337),(828,1585336894333083677),(834,3514649),(835,3547417),(841,120960775856275),(849,3481897),(851,3547433),(854,1819512527466643500),(855,1842030525603495980),(862,1337638912679927846),(867,436899744141484054),(873,3547457),(874,3252549),(876,14942340130748496445506),(880,3481929),(883,32039854985043497856811012),(885,14610298737421724516418),(892,153934379556886),(893,572013781887410217),(896,4685909895568966475801),(917,3481969),(919,14631420101),(933,7969682571951253618697),(964,83572547723273),(980,1265559328744988697),(984,1540287703248216083),(986,1153061709319733421),(997,1540282755445891091),(998,463918592052871188),(1011,15089828501747556081668),(1022,4685896380920317272089),(1026,69825901232195),(1064,23624130657),(1077,2892057),(1083,3383639),(1084,2097305),(1086,2287643984011888607240),(1087,279253415144636436),(1095,1010270297069634516180458315824),(1096,4685909891719199383574),(1098,138003475005588),(1102,3383679),(1104,4685909891718998056985),(1105,140204713017564),(1108,141295566454848),(1113,141304357945408),(1114,141295700901952),(1116,140204712886460),(1117,5608377720134768689176),(1124,140200014921878),(1128,3514721),(1129,2892097),(1145,1035886745147334704),(1157,1139529467074683033),(1158,1049457474527338644),(1160,14647106643980540108804),(1163,17114833128),(1166,3383655),(1171,572013781887467568),(1178,3210026236890128506905),(1181,138548666081304),(1184,3837283093786361249800),(1188,38387195238940657437827113),(1189,1441220604597764125),(1191,4685936913316963606553),(1193,1333091880732508185),(1195,3449161),(1197,3837359667078345834504),(1205,138550679355445),(1208,1337629569448542256),(1217,1148557009173881015),(1221,23623114844),(1226,139102717714579),(1228,120960373129349),(1231,175933739245628),(1233,3837283093786361233416),(1235,3578983638010448625672),(1237,4686035980413466624029),(1245,869295345343234198),(1247,1477234008789426184),(1248,1477234008789426201),(1253,1477237858892300356),(1256,4058770142156972343376),(1272,3579082725447514095624),(1282,1153061709319880894),(1284,153935184863237),(1291,1153061705090981983),(1300,15101255873),(1309,21104029996760417319555382555177254953),(1322,1148557006153900192),(1323,17114603673),(1329,13208364209916567281702),(1330,3837386676580274069545),(1333,1153061709118161007),(1337,968389374981496855),(1340,140204713033950),(1342,100617260679231),(1347,15101264065),(1349,1139534415280095380),(1355,972878135564640404),(1356,126456722956352),(1357,9298194926832661831741),(1363,1657456061760471088),(1365,1720444883154198590),(1366,1139540462862303411),(1369,175926223011881),(1378,106115690905654),(1385,14563328024),(1397,12101532530699875459097),(1398,19949194611138482535448580),(1406,76170591758970140002320532),(1407,194066553970710),(1411,193520556679197),(1422,77380587507722451853688860),(1427,122408425186410819356295234),(1432,31433842382079911780335624),(1434,2109610787560103620623638798213128),(1435,123159329734855),(1436,11363487112520941248532),(1451,1144052858851360960),(1459,17181630617),(1462,9445881521098123124919),(1466,1139534415279980692),(1470,17114529985),(1472,463924094242095191),(1476,227056064118871),(1479,8486475169637499846790),(1484,4058752123909836505136),(1490,33249260505569136455524390),(1504,140204712665245),(1507,16980304065),(1510,1148555358832697534),(1512,227054990180374),(1520,100617260425255),(1530,51682885181447),(1538,468427693735067656),(1540,1139548160517439645),(1547,119687567288493311217205314),(1550,972863841443676296),(1561,193529012559952),(1563,9445881507353825247377),(1567,16980386007),(1568,14899929223),(1576,3800421130838347161622),(1577,14093884482798926438455),(1587,138554371571901),(1591,2695489),(1597,238048629981225),(1628,16980443361),(1644,2535563670948496279326200072478766),(1649,14905446628856040898589),(1650,14905446628856175190060),(1652,69825901371479),(1658,572014333119815688),(1659,972865490711117847),(1661,2072801),(1669,29319661174411294549549081),(1671,5571385128606694055944),(1676,193522435891229),(1687,8486186890875252695064),(1689,84122774044726),(1710,140204511338591),(1717,1135007721545826428),(1722,436900845264027665),(1733,1477234008789426193),(1734,1153061709319626942),(1738,8486367034860347514944),(1739,3579091711206292094993),(1752,680095226618126356),(1755,1010196854899879905402200621122),(1758,972878135564640392),(1766,14906410421716555120693),(1774,463918594066292761),(1777,17114833001),(1791,14906410433264178700341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2544196 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x32618a80c90031 0x3740d7810d903a 0xc04480bd0f36 0x14e0938053000a) (w 0x14e029801d01f6 0x34202ec00100b9 0xc5427f81a9018e 0x40d5810f1b2a)) (q (w 0x14c002800702c6 0x13f403d80b08113 0x344063807b89f2 0x218c09e80370352) (w 0x4002800702c6 0x31e0878827062a 0x1b4426588d10321 0x9e41c3825b155a))) (q (q (w 0xbc40ea834b04a6 0x56407581cb05de 0x2aca075c1230372 0x3ac03689bf18de) (w 0xc5442e83c301a2 0x20542b6810f104e 0x6ac01884b7018e 0x224000800702c6)) (q (w 0x14c0d48053000a 0x14c003816301f6 0x365c0684053800a 0x190c1b18265044a) (w 0x199c406805d103e 0x14c406e87130d0e 0x46748457058e 0x14c002800309fe)))) (q (q (q (w 0x400280030356 0x21fc1a5822480bb 0x20543218ddd0226 0x1e1c06e805300e2) (w 0x402e885d0356 0x268a038c0050006 0xd8c13282250f12 0x30c41340898c86)) (q (w 0x115c2bd80710112 0x20f443180dd0786 0x6ac02e878710ba 0x1400180530002) (w 0x1c63d4866680bb 0x224132845b01a1 0x43400080050c86 0x15ec06e80711016))) (q (q (w 0x442680bd0786 0x1743cd80050006 0x7407d805d80a6 0x46403e405d80ba) (w 0xe4406856d0246 0x13fc0008ce908ae 0x365418a8005000e 0x1c0878001096e)) (q (w 0xdc03d4039800a 0x43c4138863027a 0x464010407b896e 0x218c09e803700f6) (w 0x860878827062a 0x48c3698ab300f9 0x36f402d83e30dca 0xc5401088150ada))))) (q (q (q (q (w 0xf0c22b857b096e 0x43c01c885d104e 0x1400380010356 0xe66ca88268043) (w 0x174003802102c5 0x2f32010c00500a6 0x1a1c1a587131866 0x5cc0be80dd10fe)) (q (w 0x14e1be85f1058e 0x14c09485f11ab9 0x83c094405388ae 0x17c40008053101a) (w 0xd2c005405388ae 0xb1c06e811310fe 0x255c00f405d80a6 0x1c2c14d829f10ee))) (q (q (w 0x14cc5cc87750e0e 0x1fc2d584cb00e2 0x15ec1e1845714f2 0x7c27b8128803f) (w 0x7e029845700ba 0x1dcc40680c51005 0x115c029801f101e 0x14001842d0002)) (q (w 0x15e411188a2803f 0x13dc2f4802f0b56 0x18e45b685d11306 0x363401740538be2) (w 0x18e4000837700f2 0x8400f845700a6 0x29540c78230803f 0x45b683650ba2)))) (q (q (q (w 0x1e2029c5f10c72 0x1fa017c523005e 0x2f4427b870710a2 0xba02ec3c30cc2) (w 0x1e440298b1d06ee 0x18e430c805d0226 0xc000879d0ed2 0x7e010801f000a)) (q (w 0x7e00f859d0041 0xbe000815b1099 0x174427b8db10461 0xc0008b6d06ca) (w 0x1405e85f10c72 0x1e606e80c880a7 0x202c03c80531039 0x2f43cd80dd005e))) (q (q (w 0x840028003003e 0xbe002853a803f 0x19341e180711275 0x43c33240538002) (w 0x464479808680e3 0x1c418a82190536 0x402980b30af6 0xbc21680210c32)) (q (w 0x14e00f896b003e 0x374054806f1345 0x1e622b83c30af6 0x115c41c885f0185) (w 0x1e433285e30af6 0x54203cc0b31276 0x1ee26a895b0402 0x7c01780790041)))))) (q (q (q (q (q (w 0x15b463d814080f3 0xc7c26a85330e26 0x4f4000885b03ea 0x6a43b2407d88ae) (w 0x4fc4ab804f1b16 0x46455984f70d9a 0xc541e180010432 0xbc010807d00e2)) (q (w 0x14c16e8079003e 0x178c3d040218bc6 0x72010c01f0042 0x208200ec021003e) (w 0x1e1a00fc781021e 0x2092010c827021e 0xfa017c785021e 0x178c00e852719f6))) (q (q (w 0x13e04e8c36803b 0x2122029c0070ef5 0x190c0ca40038006 0x1c6000885b103e) (w 0x13c403cc1a504ed 0x33a401f88a90672 0x22d40ca407d8006 0x207203ec07100fa)) (q (w 0xc000807d0072 0x172c1428a6a80fb 0xf0c22b8bd10e4e 0x2440140878be2) (w 0x21e04381090226 0x166404388790ee9 0x2a6427888a30f6a 0x22cc054881d104a)))) (q (q (q (w 0x74000807100fa 0x1e2038c0050006 0x216c19c84f10c86 0x79203cc01d0002) (w 0x5d46ee880b19d2 0x1f60b6833909e2 0x22d40d28d0f0519 0x25c6ee806f158a)) (q (w 0xfc67484570786 0x14001801d00fa 0x1e400080710b02 0x33a45e0802080fb) (w 0x1e403e80bd005e 0xbe0028003003a 0xf0c5758b890db9 0x3dc25b840c80f3))) (q (q (w 0x1fc27b80790eea 0xe422b88b509e2 0x20746ca881f104a 0x740008581005e) (w 0xbe03880050006 0x37fc3e58a090ca9 0x1c1c369868710ee 0x13fc5fa85310e26)) (q (w 0x378c4e8407188ae 0xe141a58a050b56 0x166429887130da6 0x1fc451830b09ee) (w 0x1c442e86391172 0x442b883108ae 0x1de03b8c1c80f3 0x1dfc11584b7132a))))) (q (q (q (q (w 0x213442d84f100f2 0x57a03cc16d0002 0x6603c8ce90032 0x6dc13a80d30f99) (w 0x3440ea811309e2 0x7bc018805b00d6 0x44c32f805d1282 0x15ec1e180190002)) (q (w 0x14001802f00f2 0x274203ec457003a 0x13dc2cc837902ee 0x18e403f88a304e2) (w 0x115c03e88150be2 0x6427880790af6 0xbc0028003003a 0x72c077827480fb))) (q (q (w 0x1ac0a480d10376 0x612043c4f100b6 0x1b9432a81550da6 0x37c06b81090222) (w 0x21c4d1894107c6 0x20f443180310282 0xf0c03e80190002 0xc01780790af6)) (q (w 0x21e22b801d000a 0x1ed402e81090011 0x13c403c80870c72 0xbc0028003003a) (w 0xa14005400980fa 0x2442a86390f6a 0xbc1be84f10032 0x260028003003a)))) (q (q (q (w 0x59431a81ed0121 0x9141428095036e 0x660d184c903c6 0x540778413090d) (w 0x2fc0cb855700ea 0x175c2fc8019011e 0x660d184c9033a 0x59404881ed0511)) (q (w 0xa141748237036e 0x68c102809b0346 0xcc01d809e80bb 0x1a4c00b813b0912) (w 0xba2019c0ef0346 0x9740bf81e3015a 0x17941a581490026 0x2541858033126a))) (q (q (w 0x68c00c805d01de 0x16c03584c90eca 0x19844a081ef09ee 0x440981130cbe) (w 0x15ec1e1837d027a 0x1e4674886708ae 0x740028003005e 0x842009c009007e)) (q (w 0xec0bf40199ad6 0x68c00c81010116 0x13dc02d806b0eca 0xf0c1be86611282) (w 0xc01780790af6 0xfc22b801d000a 0x266200cc0130012 0x88446481010bbe))))))) (q (q (q (q (q (q (w 0x219c00980190212 0xc017807919d2 0x2401f801d000a 0x66c0bc85568027) (w 0x2840d1834b0516 0x195c6e6888f0a46 0x1d943d889cb0caa 0x1b4c43b89570e56)) (q (w 0x16c02f806500d6 0x1c4c383870b0e1a 0x262c60283bf084e 0x219c00984cb0642) (w 0xfc1e1857b19d2 0x1e4004883910be 0xbc0028003003a 0x12dc13180768013))) (q (q (w 0x5b403f8787045a 0x4a2009c4f709e2 0x1e4674801308ae 0x2405e801d0006) (w 0x39a009c02f000a 0x3dc25b81a1037e 0x7400480130f0a 0x1fc185808c8013)) (q (w 0x20c4038885d1172 0x4e278800110ae 0x4c00cc3c31a15 0x240028003003a) (w 0x6442d4013805e 0x1400180010026 0xeca009c02f0012 0x1b7437581c30daa)))) (q (q (q (w 0x2f4428184530cfa 0x15f42ca85b30c46 0x2a9a00cc06f0786 0x2f442cc824f0e4e) (w 0x215431c88a30f6a 0xf0c6ee880b0032 0x21342be884f105a 0x14001829b0002)) (q (w 0x81a00cc03f09e2 0x9b412884390e4e 0x16cc05a84f70a06 0x20b414d86190b2a) (w 0xce037884d0afa 0xcc42a83770015 0x202c01f800106fa 0x4c00c81090226))) (q (q (w 0x240028003003a 0x68454b400b805e 0x4448880d0027 0x4240d084da8033) (w 0x18e442e80190067 0x1dfc11584b7081a 0x1405e816d0002 0x5a200cc01d09e2)) (q (w 0x205425b890b065e 0x13c40b68787045a 0x166439385d28077 0x314401d88a317a2) (w 0xa6c1e18ce908ae 0x299202ec57d09e2 0x38c32a8b3919ca 0x33c08a80ff00ce))))) (q (q (q (q (w 0x15f401b829b022e 0x174a01bc4570786 0x228c27b859907f6 0x17401b803b00fe) (w 0x15f4674845711e6 0x5b400084f10032 0x2414d8003003a 0xbc002800b017a)) (q (w 0x314400988128033 0x216c1e184b701ee 0x1e1407b80330002 0x74004800b0032) (w 0xb32002c0050006 0x1524310817b0a8a 0x32e4259864109d6 0x14065839b01ee))) (q (q (w 0x234c2974005803a 0x2e15a881a8013 0x4e00082b5103d 0x14fc22488050175) (w 0x662d6859509ee 0x2132002c5e30009 0x7600080138026 0xc9c19b82390521)) (q (w 0x15c36c402f847e 0xce5838679164e 0xde09882bf1375 0x24745318a171711) (w 0x15e2688db68077 0x1765ba83a31515 0xce0198ce301e5 0x264002802b16cd)))) (q (q (q (w 0x79c604402b800a 0x79c16a405f800a 0x1d8202fc00500be 0xd4c4a48d7500aa) (w 0x53a032c00509fe 0x4ac035c005096e 0x3f400084b700ca 0x40a032c0050432)) (q (w 0x123c01883070416 0x3f403284b70bd6 0x292018c005000e 0x2254197824900be) (w 0x139402e8b751516 0x3f401881bd096a 0x33a445a4031800a 0xe6c2f581f502c6))) (q (q (w 0xac0038031096e 0x1409e80fd0132 0x23241818d6a800f 0x1be2015c005033e) (w 0x11ac1864031819a 0x15fc01f80070f0a 0x12a4058800110b6 0x36006820c80bb)) (q (w 0x9aa01ac19f006a 0x16b412f405f820a 0x4d43b9406586a6 0xa6c000877f00ca) (w 0x30fc3be4065800a 0x1dd4028878700ca 0x174245800715a6 0x2c1c01940658406)))))) (q (q (q (q (q (w 0x1c4c10d81f30cf2 0x1a1c44e86a30da2 0x15fc33e86830d0a 0x269c5398b308067) (w 0xa6c03781f7166a 0x202a038c4570b02 0x1bc14d824d006a 0x30fc42a881d109a)) (q (w 0x12a402885810c22 0x80c02e80650002 0xd602e8bc7000a 0x13e406d804509ad) (w 0x1cc4d38c051282 0x64c22b83c3045e 0xa3a022c06f0b02 0x2e40cc80c10396))) (q (q (w 0x140a080f9033e 0x7bc02d814880a3 0x19632f894100bb 0x216c22b857b0786) (w 0x50407c803f0002 0x14440980050226 0x1c3c280350006 0xd430c80e080a3)) (q (w 0xac04b403f807e 0x1c3c280350006 0x219a015c0510002 0x1e1a015c02b007e) (w 0x33ec48b80bd19d2 0xfe000877f0282 0xc028c0011a5d 0xac67d80bd000e)))) (q (q (q (w 0x1ed41424075806a 0x8a42d584cb0c62 0xa6c1e18457174a 0x9fc3b981f70afa) (w 0x1e1c45d86390be2 0x1dfc01f80bd00ea 0xd40018001000e 0x1e002802b19f6)) (q (w 0x1a410f827d0181 0x50407c819f0172 0x1c04406403f800a 0x17ba03ac4ff19d2) (w 0x207445481e905ca 0x1d4426880b129e 0x3e40a082d7007e 0xd400180070002))) (q (q (w 0x1de002802b19f6 0xe40688643005d 0x16040898b3502d6 0xbe22b806f0002) (w 0x2034298886b05a1 0x13fc6748457005e 0x1403786190002 0x61c1b6801a805f)) (q (w 0x202c0cf83030846 0x1dc017884d1bba 0xd400180070002 0x6e002802b19f6) (w 0x5042bd845700c9 0xf0c0898ddd01f2 0xfc40a402f800a 0x140a082d7122e))))) (q (q (q (q (w 0x1b9434382d0807f 0x1403788151382 0x10cc107880280cb 0x203c3c88457008a) (w 0x17c413f8287085a 0xfc2c080650c72 0x1c00d83c3005e 0x1401a80030056)) (q (w 0x202c6ee80f0805f 0xbc42a863904fe 0xac003801b19f6 0xbe00280350006) (w 0x3c416784f704d1 0x9fc22b880d0226 0xbc42e884d0c72 0xac67d80070036))) (q (q (w 0x1401a80010006 0x1e00280848007 0x6e00281e10981 0x170c397832105b5) (w 0xc1418384c904b2 0x602015c00501fa 0xa64067402f813a 0x16201ac45900da)) (q (w 0x1604104403f966e 0x24c05540458536 0x17e002805e80b3 0x2aac1c2838f19b1) (w 0x22743688713020e 0x10433e86850d0e 0x19606d81708083 0x33202cc00500b1)))) (q (q (q (w 0x10443e814b0d7a 0xb7421681f70afe 0x106002835300de 0x252a036c1f71355) (w 0x9e402440778536 0x1260e581cf0292 0xdc1818139002d 0x1e643c9800f009a)) (q (w 0x3102007c005033e 0x4740e3801702ce 0x3b400b4037800a 0x7fc05781671882) (w 0x2aca026c00500be 0xc7426a84f70012 0x17f457e87690502 0x4bc5c7400988d6))) (q (q (w 0x1e623580010216 0xdc3ba407d83ea 0x1f4010407f96fa 0x80c02f808100fe) (w 0x134004407d800a 0xf401b877d08ae 0x400185fd16ae 0x1f41be820300be)) (q (w 0x310401180168013 0x24011c029026e 0x26569805300be 0xc24076818b0641) (w 0x722014c00508d6 0xde2bf80410b1e 0x2a6c07a84d500c9 0xdc0f580290f3a)))))))) (q (q (q (q (q (q (q (w 0xa43cd40378bfa 0xde01b884d00da 0x52c08480d303f1 0xa43c880330df2) (w 0x203c406880b00de 0x10b400085fd006e 0x12a402f820308d6 0x12a402f80230006)) (q (w 0xce23580708053 0xf457e80d30c09 0xcc42a816f0536 0x11ac00085fd03ee) (w 0xc3442640338952 0x202a01ec581006f 0x11ac01e8033061a 0x8c00085810952))) (q (q (w 0x12a4101805f0052 0xf1c57640238006 0x269c1ba8b31004a 0x1bc014c45700e6) (w 0x210c2be829b0006 0x1e62019c0050002 0x1a8c3678077071a 0x212c01988410cb6)) (q (w 0x7dc074829b0afa 0x202421680030162 0x400480231086 0xed463385528067) (w 0xc2fe832b0486 0xa2c008403d800a 0x1e64020c63b06ea 0xb9422b803d03fe)))) (q (q (q (w 0xc2fe80f90282 0x12cc420837d0002 0x1400480230066 0x15fc14d8028809b) (w 0x210402681f700de 0x202442180330966 0x10b400080030046 0x12a011c0050012)) (q (w 0xa606a81d90362 0xb5c00b85ed05ca 0x80c0a080591036 0x1e2019c00501f2) (w 0x11ac01b84a900be 0xde25480010b02 0x12e514806105a5 0xde254805f006e))) (q (q (w 0x13642a8b7d1039 0x12e254805f0095 0xdc02586110099 0x12a401180330012) (w 0x200c186811e806f 0x11ac2548581006e 0xde01180330012 0x15c3cc850513e1)) (q (w 0xe5435686af01ca 0xf1c1458295035e 0x128c10e875d0782 0x1bc4228457053a) (w 0x14d41ac83570696 0x140fb857d0b5a 0x116c4b883c88097 0x92c1ce875d0516))))) (q (q (q (q (w 0x12c42086450366 0x212c2d685350696 0x15f40fb800316fa 0x13600280011086) (w 0xb0405181cd014d 0x7fc15880e503b6 0xc202fc0050c7e 0x27c438986870d4e)) (q (w 0x17c3cc84d51a32 0x210422b804b1096 0x15f402684b300de 0x2024421881b03ee) (w 0x240118033006e 0x1421680010006 0x7fc02087688013 0x17f405e803d08ae))) (q (q (w 0x2424580010006 0x50407c82e50432 0x141be80b10966 0x44368899e8047) (w 0x7fc0a2863b0d0a 0x17f4089803d01a6 0xc2c00480010006 0x2c407c82e50046)) (q (w 0x46002814106fa 0x15ec22b807b0f21 0x202c1e1803d03fe 0x12cc0118011101a) (w 0x3e40a080b105ca 0x4004842d0006 0x33dc16f4011800a 0x25243bf8761036a)))) (q (q (q (w 0x18c1a9800103fe 0xd3a011c00509fe 0x1b4c01189491536 0x42fe8c530e8e) (w 0x1dfc4a480bc8047 0x1bec00840318916 0x5740a681208067 0x3f40b181ad02ae)) (q (w 0xc019877f0046 0x1400880090002 0x12dc25980308047 0x4400480010046) (w 0x7fc12a802e8047 0x18a427b879d0ec2 0x377442687fd07ba 0xc45081130002))) (q (q (w 0x193a017c00506a6 0x8c450802f0966 0x44004800106a6 0x7dc3a589a68047) (w 0xfa017c0350786 0x5842ab80b703ba 0x2840d185230002 0x16c00d80170063)) (q (w 0x1e1c3a489a7000e 0x2bc12a802f002a 0x149c0fb816d03fe 0x192c08480350786) (w 0x1400480110046 0x56402d89a6805f 0x141e181f701fa 0xcc13087688067)))))) (q (q (q (q (q (w 0xc3258109005e 0x1d9a017c0110012 0x4943d1804500aa 0x7dc00180fd14ae) (w 0x13c3a44033800a 0x6241c68769008a 0x2f401987870c7a 0x122c00181f7005e)) (q (w 0xbe01180110012 0xac0ab811b0059 0x115c1ba879d0342 0x3f414d8a570106) (w 0xc017877f10ba 0x1401180110002 0xffc0188014805b 0x5c02b8b81182e))) (q (q (w 0x195c0ff84c9000e 0x16bc3b4801b1222 0x2e941ba805b00ce 0x45414d8457134e) (w 0x192c3a48109022e 0x2f41e181f7006a 0x12cc3c0877f0f0e 0x10b4001802d096e)) (q (w 0x4400080090916 0x3774003c0050046 0x51a00ac0090022 0x7c42948057042a) (w 0x3645988b350bfe 0x1bc363845702a6 0x1c089842d0b02 0x4414d81eb0012)))) (q (q (q (w 0x1e7200dc003002a 0x6c42683dd071a 0x217400480070226 0x400a80110046) (w 0x6840ab40078006 0x34cc0f0802a802b 0x191c1ba8791002a 0xc2fe852708ae)) (q (w 0x12dc2f580fd06fa 0x44003829b0ee6 0x5346994015800a 0x2f40d6815702ba) (w 0x1dcc07e84b7002a 0x1400380090916 0x25043f38056802b 0x115c0c9895b004a))) (q (q (w 0xa6c03783c300e6 0x2421680030afa 0x4406880f0022 0x205200dc007002a) (w 0x139c1c681a70032 0x7f436680770f22 0x15f400d880b0966 0x1c40680150536)) (q (w 0x10b400080030022 0x9c1f040078012 0x1b7434e8067044e 0x2a467480208023) (w 0x560fa82190eea 0x5641b8805b019d 0x2df43ba80fd00aa 0x64200cc00503ea))))) (q (q (q (q (w 0xec26a87490e0e 0x18fc1b587690496 0x6425b877500be 0x33a4010864b0212) (w 0x540fb857d08ae 0x1c004800303ea 0x1740a14015800a 0xf0c2bd84570cbe)) (q (w 0x34c00480150226 0x50405882e5007a 0x60a00cc00501f2 0x4078801900ea) (w 0x660048015000e 0x640048ddd0029 0x44c27f82ce8037 0x2bfc68c402388ae))) (q (q (w 0x217402f879d004b 0x6400d881f0046 0x400180150226 0xdc200ac0070012) (w 0x295c0108a3b00aa 0x7c001877501fa 0x1425981f50786 0x2f425980b1150e)) (q (w 0x207200cc48b085a 0xb5c25980170052 0x504058805905ca 0x6200dc00501f2) (w 0x5400d80091bba 0x400a8013000e 0x1c3468c4013800e 0x17c4e087910dc2)))) (q (q (q (w 0xf0c67488150152 0x440680090006 0x1c00988030102 0xad44054009800a) (w 0x1c00988030012 0x1640248016800f 0x67c18180f90172 0x340584009800a)) (q (w 0x67c1818ad300a6 0x5040044013800a 0x5612b80168013 0x99c486862d08de) (w 0x67c181827b03fe 0x3200cc0050bda 0x1e6200dc005033e 0x191c00c801b04c2))) (q (q (w 0x149c00185fd0bd6 0x1c0cf83030012 0x63200cc00506fa 0x85c00fc21303a2) (w 0x210c14d807301a6 0x42c080190952 0x1c009800900de 0x4cc0234019800a)) (q (w 0xc0c004801b1036 0x1400c8007033e 0x3c08480248037 0x12a440d83d9008e) (w 0xc00980190036 0x3e00280070012 0x2324009c12d0029 0x56002819f06ee))))))) (q (q (q (q (w 0x67c18180510f0e 0x14003806b001e 0x9ec0ff801e8033 0x540d5401b800a) (w 0xa6c22b83750036 0xc0c001801900de 0x40048581033e 0xe0028007001e)) (q (w 0x6600080150071 0x641418013008d 0x67c181800f0006 0x61a001c005000e) (w 0x212c493834b0266 0x3e00280011086 0x140cf84a90019 0x2c14d800e801b))) (q (q (w 0x340018841092e 0x1c0cf83030012 0xd2c034400b800a 0x43bf8787124e) (w 0x7bc53e4001800a 0x1a8c36889530712 0x1bc16886830d0a 0x67c181829b0002)) (q (w 0x14003800900d6 0x1c0cf8303002a 0xad43ba4001800a 0x2f84008400f817a) (w 0x100416586e7002e 0x1b741e68aeb075e 0x165467a80430a06 0x209c1e1806f0966)))) (q (q (w 0x160440e88171042 0x4007800b003a 0x67c1818009001a 0x14003806b0006) (w 0xad421180468003 0xc0cf83030002 0xc0c00a8005000e 0x28007033e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have good : Claims4 f s2544196 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R u1 Z9 1),(R u1 Z9 1)⟩,Z957,(R u37 Z1906 37),(R (R Z3182 u61 61) u64 64)⟩,⟨(R Z189 u100 100),(R u85 Z1168 85),(R (R u106 Z2164 106) u122 122),Z3434⟩,⟨(R u106 Z503 106),(R u85 Z1487 85),Z2390,Z3746⟩,⟨Z720,(R (R Z1627 u16 16) u28 28),(R u56 (R u36 Z2666 36) 56),Z3934⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4073,(R u1 Z41 1),(R u1 Z41 1)⟩,Z989,(R u101 Z1939 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u79 Z335 79),Z1203,(R Z2220 u123 123),Z3510⟩,⟨(R u79 Z543 79),Z1520,(R u79 Z2427 79),Z3817⟩,⟨(R u79 Z804 79),Z1659,(R Z2778 u50 50),Z3959⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4124,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1061 85),(R u101 Z1996 101),(R u124 Z3302 124)⟩,⟨Z406,(R u121 Z1280 121),(R u101 Z2307 101),Z3577⟩,⟨(R (R Z586 u16 16) u28 28),Z1546,Z2484,Z3883⟩,⟨Z829,(R u36 Z1771 36),Z2851,Z4000⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4159,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1109 85),Z2052,Z3337⟩,⟨Z476,(R (R Z1362 u25 25) u28 28),Z2365,Z3656⟩,⟨(R u79 Z645 79),Z1584,(R (R Z2616 u49 49) u59 59),Z3911⟩,⟨Z923,(R (R u36 Z1842 36) u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4055,(R u65 Z22 65),(R u65 Z22 65)⟩,Z968,(R u37 Z1910 37),Z3198⟩,⟨(R Z270 u5 5),Z1180,(R (R u106 Z2169 106) u122 122),Z3447⟩,⟨Z512,Z1496,Z2409,Z3759⟩,⟨(R u79 Z753 79),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u124 (R u114 Z2688 114) 124),Z3941⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4083,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1014 u28 28),(R u37 Z1959 37),Z3241⟩,⟨(R Z378 u16 16),Z1219,(R u124 (R u106 Z2252 106) 124),Z3519⟩,⟨Z547,Z1532,Z2437,Z3828⟩,⟨(R u79 Z808 79),(R u101 (R u65 Z1698 65) 101),(R Z2803 u120 120),Z3983⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4131,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),Z2011,Z3317⟩,⟨(R u65 Z441 65),(R (R Z1309 u25 25) u28 28),Z2325,Z3614⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1551,(R u114 Z2579 114),Z3895⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,(R u56 Z2875 56),Z4007⟩⟩,⟨⟨Z158,Z1129,(R (R Z2063 u100 100) u120 120),Z3378⟩,⟨Z488,(R (R Z1366 u28 28) u59 59),Z2370,Z3663⟩,⟨(R u79 Z657 79),Z1588,Z2630,Z3918⟩,⟨(R u114 Z928 114),(R u37 Z1875 37),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4060,(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,Z1931,(R Z3206 u122 122)⟩,⟨Z288,(R u56 Z1191 56),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3491⟩,⟨Z521,Z1504,Z2416,Z3763⟩,⟨(R u79 Z760 79),Z1647,(R u101 (R u85 Z2736 85) 101),Z3945⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4089,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1037 u92 92),(R u37 Z1971 37),(R Z3259 u123 123)⟩,⟨Z388,(R Z1230 u120 120),(R u124 Z2259 124),Z3547⟩,⟨Z554,Z1538,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3832⟩,⟨(R u79 Z812 79),(R u36 Z1725 36),(R u56 Z2813 56),Z3987⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4136,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,(R u36 Z2022 36),Z3322⟩,⟨Z455,Z1331,Z2343,Z3618⟩,⟨Z606,Z1558,(R (R u114 Z2588 114) u122 122),Z3900⟩,⟨Z883,Z1811,(R (R u56 Z2884 56) u64 64),Z4015⟩⟩,⟨⟨Z162,(R u21 Z1140 21),(R u121 Z2102 121),Z3397⟩,⟨(R u106 Z495 106),(R (R Z1392 u92 92) u123 123),(R u106 Z2374 106),Z3670⟩,⟨(R Z694 u16 16),(R u79 Z1595 79),(R Z2642 u123 123),Z3923⟩,⟨Z941,(R u101 Z1891 101),(R u121 Z3132 121),Z4036⟩⟩⟩,⟨⟨⟨⟨Z35,Z4066,Z35,Z35⟩,Z984,(R u101 Z1935 101),Z3211⟩,⟨(R (R Z326 u5 5) u15 15),Z1199,Z2200,Z3505⟩,⟨(R Z533 u15 15),Z1514,(R u79 Z2421 79),Z3789⟩,⟨(R u79 Z773 79),(R Z1655 u92 92),Z2753,Z3951⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4099,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1041 u92 92),(R u101 Z1986 101),(R u124 Z3291 124)⟩,⟨Z402,(R u121 Z1268 121),(R u124 Z2268 124),Z3569⟩,⟨Z558,Z1542,Z2475,Z3874⟩,⟨Z817,(R u114 Z1757 114),Z2824,Z3992⟩⟩,⟨⟨⟨Z139,Z4149,Z139,Z139⟩,(R u85 Z1104 85),(R u36 Z2029 36),Z3328⟩,⟨Z465,(R Z1339 u122 122),(R u106 Z2356 106),Z3635⟩,⟨(R Z615 u92 92),Z1571,(R (R u114 Z2593 114) u122 122),Z3904⟩,⟨(R Z908 u50 50),(R u36 Z1822 36),(R u121 Z2941 121),Z4019⟩⟩,⟨⟨Z178,(R u85 Z1157 85),(R u106 Z2152 106),Z3417⟩,⟨Z499,(R u85 Z1475 85),Z2383,Z3719⟩,⟨Z706,(R u79 Z1599 79),Z2647,Z3927⟩,⟨Z946,(R u101 Z1898 101),(R u121 Z3144 121),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4050,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z959,(R u37 Z1907 37),Z3186⟩,⟨(R Z190 u100 100),(R u85 Z1169 85),(R (R u106 Z2166 106) u122 122),Z3436⟩,⟨(R u106 Z504 106),(R u85 Z1488 85),Z2394,Z3752⟩,⟨Z721,(R (R Z1628 u28 28) u64 64),(R u124 (R u114 Z2675 114) 124),Z3935⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4074,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1010 u28 28),(R u101 Z1940 101),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u79 Z343 79),Z1213,(R Z2221 u123 123),Z3512⟩,⟨(R u79 Z544 79),Z1527,(R u79 Z2428 79),Z3820⟩,⟨(R u79 Z805 79),(R u37 (R u1 Z1666 1) 37),(R u114 Z2796 114),Z3960⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4126,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1062 85),(R u101 Z1997 101),(R u124 Z3303 124)⟩,⟨(R u1 Z408 1),Z1282,(R u101 Z2310 101),Z3578⟩,⟨(R (R Z587 u16 16) u44 44),Z1547,Z2486,Z3884⟩,⟨Z830,(R u36 Z1773 36),Z2852,Z4003⟩⟩,⟨⟨⟨Z155,Z4160,Z155,Z155⟩,(R u85 Z1110 85),(R (R Z2058 u100 100) u120 120),Z3339⟩,⟨(R Z481 u42 42),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u106 Z2366 106),Z3658⟩,⟨(R u79 Z647 79),(R u79 Z1585 79),(R (R Z2618 u49 49) u59 59),Z3913⟩,⟨(R u114 Z924 114),(R (R u36 Z1843 36) u44 44),(R u58 (R u57 Z2953 57) 58),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4056,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,(R u37 Z1911 37),Z3199⟩,⟨Z284,Z1182,Z2170,Z3452⟩,⟨Z515,Z1500,Z2411,Z3760⟩,⟨(R u79 Z755 79),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2700,Z3942⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4084,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1015 u28 28),(R u37 Z1960 37),Z3246⟩,⟨(R Z379 u16 16),Z1220,(R u106 Z2253 106),Z3521⟩,⟨Z548,Z1533,(R (R Z2456 u44 44) u64 64),Z3829⟩,⟨(R u79 Z809 79),(R u101 (R u65 Z1703 65) 101),Z2806,Z3984⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4132,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1069 85),(R u36 Z2016 36),Z3318⟩,⟨(R u65 Z446 65),Z1319,Z2329,Z3615⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1553,(R u114 Z2580 114),Z3896⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,(R (R u56 Z2880 56) u64 64),Z4008⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1130 21),(R u121 (R u106 Z2093 106) 121),Z3384⟩,⟨(R u106 Z489 106),(R (R Z1389 u92 92) u123 123),Z2371,Z3665⟩,⟨(R Z669 u69 69),(R u79 Z1589 79),Z2636,Z3920⟩,⟨(R u114 Z929 114),(R u37 (R Z1888 u5 5) 37),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,Z980,(R u101 Z1932 101),(R Z3207 u122 122)⟩,⟨Z293,Z1193,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3495⟩,⟨Z522,Z1511,(R u79 Z2417 79),Z3764⟩,⟨(R u79 Z761 79),Z1648,(R u101 (R u85 Z2742 85) 101),Z3946⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4090,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1038,(R u37 Z1972 37),(R Z3260 u123 123)⟩,⟨Z397,(R Z1231 u120 120),(R u124 (R u106 Z2261 106) 124),Z3563⟩,⟨(R u79 Z555 79),Z1539,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3854⟩,⟨(R u79 Z813 79),(R (R Z1737 u42 42) u50 50),(R u56 Z2814 56),Z3988⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4139,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),(R u56 (R u36 Z2023 36) 56),Z3323⟩,⟨Z459,(R (R Z1336 u92 92) u122 122),Z2344,Z3619⟩,⟨(R Z612 u92 92),Z1560,(R (R u114 Z2589 114) u122 122),Z3901⟩,⟨Z894,(R Z1813 u100 100),(R (R u56 Z2885 56) u64 64),Z4016⟩⟩,⟨⟨Z172,(R u21 Z1142 21),(R u121 Z2106 121),Z3399⟩,⟨Z496,(R Z1393 u123 123),Z2375,Z3675⟩,⟨(R Z697 u16 16),(R u79 Z1596 79),(R Z2644 u123 123),Z3924⟩,⟨Z943,(R u101 Z1894 101),(R u121 Z3137 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4069,(R u1 Z37 1),(R u1 Z37 1)⟩,Z985,(R u101 Z1936 101),Z3231⟩,⟨(R u79 Z331 79),(R u56 Z1200 56),Z2205,Z3506⟩,⟨(R u79 Z539 79),Z1515,(R u79 Z2424 79),Z3791⟩,⟨(R u79 Z774 79),Z1656,(R u56 Z2767 56),Z3952⟩⟩,⟨⟨⟨Z87,Z4100,Z87,Z87⟩,(R u21 Z1044 21),(R u101 Z1987 101),Z3294⟩,⟨Z403,(R u121 Z1271 121),Z2276,Z3570⟩,⟨Z562,Z1543,Z2477,Z3875⟩,⟨Z818,(R u114 (R u106 Z1758 106) 114),Z2832,Z3997⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,(R u85 Z1106 85),(R u56 (R u36 Z2030 36) 56),Z3331⟩,⟨Z470,(R (R Z1340 u92 92) u122 122),Z2358,Z3641⟩,⟨(R Z616 u92 92),Z1580,Z2594,Z3905⟩,⟨Z920,(R u36 Z1834 36),(R u121 Z2942 121),Z4020⟩⟩,⟨⟨Z179,(R u85 Z1159 85),(R u106 Z2154 106),Z3424⟩,⟨(R u106 Z500 106),(R u85 Z1478 85),Z2385,Z3721⟩,⟨Z709,Z1601,(R u56 (R u36 Z2653 36) 56),Z3930⟩,⟨Z953,(R u101 Z1901 101),Z3155,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4051,(R u65 Z19 65),(R u65 Z19 65)⟩,Z962,(R u37 Z1908 37),Z3187⟩,⟨(R Z191 u100 100),(R u85 Z1170 85),(R (R u106 Z2167 106) u122 122),Z3437⟩,⟨(R u106 Z505 106),(R u85 Z1490 85),Z2399,Z3756⟩,⟨Z722,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u114 Z2677 114),Z3938⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4077,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1011 u28 28),(R u101 Z1941 101),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u79 Z344 79),Z1214,(R Z2222 u123 123),Z3514⟩,⟨(R u79 Z545 79),Z1529,Z2429,Z3823⟩,⟨(R u79 Z806 79),(R u37 (R u1 Z1672 1) 37),(R u114 Z2797 114),Z3981⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4127,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1065 85),(R u101 Z1998 101),(R u124 Z3309 124)⟩,⟨(R u1 Z417 1),Z1288,(R u101 Z2311 101),Z3579⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1548,Z2487,Z3885⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1774 36),(R Z2855 u120 120),Z4004⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4161,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1111 85),(R (R Z2060 u100 100) u120 120),Z3341⟩,⟨(R Z484 u42 42),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u106 Z2367 106),Z3660⟩,⟨(R u79 Z648 79),Z1586,(R Z2619 u59 59),Z3916⟩,⟨(R u114 Z925 114),(R (R u36 Z1844 36) u44 44),(R u124 Z3095 124),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u37 Z1913 37),Z3200⟩,⟨Z285,Z1187,Z2188,Z3458⟩,⟨Z516,Z1501,Z2413,Z3761⟩,⟨(R u79 Z756 79),Z1634,(R u37 (R u21 Z2710 21) 37),Z3943⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4085,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1025,(R u37 Z1961 37),Z3252⟩,⟨Z382,Z1222,(R u124 Z2255 124),Z3524⟩,⟨(R u79 Z550 79),Z1536,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3830⟩,⟨(R u79 Z810 79),(R u101 (R u65 Z1704 65) 101),(R u56 Z2811 56),Z3985⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4134,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1073 85),(R u56 (R u36 Z2017 36) 56),Z3319⟩,⟨(R u65 Z447 65),Z1320,Z2332,Z3616⟩,⟨Z596,Z1554,(R u114 Z2583 114),Z3898⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,(R (R u56 Z2881 56) u64 64),Z4013⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1131 21),(R u121 (R u106 Z2096 106) 121),Z3388⟩,⟨Z491,(R (R Z1390 u92 92) u123 123),(R u106 Z2372 106),Z3666⟩,⟨Z671,(R u79 Z1591 79),Z2639,Z3921⟩,⟨Z930,(R u101 Z1889 101),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,(R u101 Z1933 101),(R Z3209 u122 122)⟩,⟨(R Z296 u69 69),(R u56 Z1195 56),(R (R Z2195 u44 44) u59 59),Z3500⟩,⟨Z528,Z1512,(R u79 Z2418 79),Z3784⟩,⟨(R u79 Z771 79),(R Z1653 u92 92),(R u101 (R u85 Z2745 85) 101),Z3947⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4092,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1039 u92 92),Z1983,(R Z3262 u123 123)⟩,⟨Z400,(R Z1232 u120 120),(R u106 Z2262 106),Z3564⟩,⟨(R u79 Z556 79),Z1540,Z2471,Z3861⟩,⟨Z814,(R u114 (R u106 Z1755 106) 114),(R u56 Z2815 56),Z3990⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R u56 Z2025 56),Z3325⟩,⟨Z460,(R (R Z1337 u92 92) u122 122),Z2345,Z3620⟩,⟨Z613,Z1562,(R (R u114 Z2591 114) u122 122),Z3902⟩,⟨Z897,(R Z1814 u100 100),(R u121 Z2939 121),Z4017⟩⟩,⟨⟨Z173,(R u21 Z1143 21),(R u106 Z2145 106),Z3412⟩,⟨Z497,(R u21 Z1449 21),Z2379,Z3680⟩,⟨Z698,Z1597,(R Z2645 u123 123),Z3925⟩,⟨Z944,(R u101 Z1895 101),(R u121 Z3138 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4070,(R u1 Z38 1),(R u1 Z38 1)⟩,Z986,(R u101 Z1937 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z333,(R u56 Z1201 56),(R Z2217 u123 123),Z3508⟩,⟨Z541,Z1516,Z2425,Z3792⟩,⟨(R u79 Z775 79),(R Z1657 u92 92),(R u56 Z2768 56),Z3954⟩⟩,⟨⟨⟨Z88,Z4101,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),(R u124 Z3296 124)⟩,⟨Z404,(R u121 Z1274 121),(R u37 Z2278 37),Z3572⟩,⟨Z565,Z1544,Z2482,Z3880⟩,⟨Z820,Z1765,Z2849,Z3998⟩⟩,⟨⟨⟨Z149,Z4153,Z149,Z149⟩,(R u85 Z1107 85),(R u56 Z2031 56),Z3333⟩,⟨Z471,Z1341,(R u106 Z2361 106),Z3652⟩,⟨(R Z617 u92 92),(R u79 Z1582 79),Z2613,Z3908⟩,⟨Z921,(R (R u36 Z1839 36) u44 44),(R u121 Z2943 121),Z4021⟩⟩,⟨⟨Z181,(R u85 Z1166 85),(R u106 Z2156 106),Z3432⟩,⟨(R u106 Z501 106),(R u85 Z1481 85),Z2387,Z3722⟩,⟨Z718,Z1606,(R u56 Z2654 56),Z3931⟩,⟨Z954,(R u101 (R Z1904 u69 69) 101),Z3158,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R u65 Z21 65),(R u65 Z21 65)⟩,Z967,(R u37 Z1909 37),Z3194⟩,⟨(R Z268 u5 5),(R u85 Z1171 85),(R (R u106 Z2168 106) u122 122),Z3439⟩,⟨Z506,(R u85 Z1493 85),(R Z2404 u15 15),Z3758⟩,⟨Z723,(R (R Z1630 u16 16) u64 64),(R u124 Z2682 124),Z3939⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4078,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1013 u28 28),Z1958,Z3239⟩,⟨(R u79 Z346 79),Z1216,(R u106 Z2250 106),Z3515⟩,⟨Z546,Z1530,Z2435,Z3826⟩,⟨(R u79 Z807 79),(R u101 (R u65 Z1692 65) 101),(R u114 Z2798 114),Z3982⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u101 Z2000 101),(R Z3314 u120 120)⟩,⟨(R u65 Z434 65),Z1305,(R u101 Z2317 101),Z3613⟩,⟨(R (R Z589 u28 28) u44 44),Z1550,(R u121 (R u114 Z2516 114) 121),Z3886⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1775 36),(R Z2856 u120 120),Z4006⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4167,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1112 85),(R (R Z2062 u100 100) u120 120),Z3352⟩,⟨Z486,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u106 Z2368 106),Z3661⟩,⟨(R u79 Z656 79),(R u79 Z1587 79),Z2626,Z3917⟩,⟨(R u114 Z927 114),(R u37 Z1873 37),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,Z971,(R u37 Z1915 37),(R Z3205 u122 122)⟩,⟨Z287,(R u56 Z1189 56),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3488⟩,⟨Z520,Z1503,(R u79 Z2415 79),Z3762⟩,⟨(R u79 Z757 79),Z1636,(R u37 (R u21 Z2716 21) 37),Z3944⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4086,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1036 u92 92),(R u37 Z1969 37),(R Z3258 u123 123)⟩,⟨Z386,Z1225,Z2256,Z3525⟩,⟨(R u79 Z551 79),Z1537,(R (R Z2459 u16 16) u64 64),Z3831⟩,⟨(R u79 Z811 79),Z1712,(R u56 Z2812 56),Z3986⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4135,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u56 Z2019 56),Z3321⟩,⟨(R u65 Z449 65),Z1322,Z2333,Z3617⟩,⟨Z600,Z1557,(R u114 Z2586 114),Z3899⟩,⟨(R u85 (R u65 Z875 65) 85),Z1809,(R (R u56 Z2883 56) u64 64),Z4014⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1133 21),(R u121 (R u106 Z2100 106) 121),Z3395⟩,⟨(R u106 Z492 106),(R (R Z1391 u92 92) u123 123),(R u106 Z2373 106),Z3668⟩,⟨(R Z692 u16 16),Z1592,(R Z2641 u123 123),Z3922⟩,⟨Z936,(R u101 Z1890 101),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4065,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z983,(R u101 Z1934 101),(R Z3210 u122 122)⟩,⟨(R Z298 u69 69),(R u56 Z1197 56),Z2198,Z3501⟩,⟨Z532,Z1513,Z2420,Z3787⟩,⟨(R u79 Z772 79),(R Z1654 u92 92),(R u101 (R u85 Z2746 85) 101),Z3948⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4094,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1040 u92 92),(R u101 Z1985 101),(R Z3263 u123 123)⟩,⟨Z401,(R u121 Z1265 121),(R u124 (R u106 Z2265 106) 124),Z3568⟩,⟨(R u79 Z557 79),Z1541,Z2472,Z3868⟩,⟨Z816,(R u106 Z1756 106),Z2823,Z3991⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),(R u56 (R u36 Z2028 36) 56),Z3327⟩,⟨Z462,(R (R Z1338 u92 92) u122 122),(R Z2354 u42 42),Z3632⟩,⟨(R Z614 u92 92),Z1566,(R (R u114 Z2592 114) u122 122),Z3903⟩,⟨(R Z906 u50 50),(R u36 Z1819 36),(R u121 Z2940 121),Z4018⟩⟩,⟨⟨Z175,(R u85 Z1156 85),(R u106 Z2147 106),Z3415⟩,⟨(R u106 Z498 106),(R u21 Z1461 21),Z2382,Z3716⟩,⟨Z701,(R u79 Z1598 79),(R Z2646 u123 123),Z3926⟩,⟨Z945,(R u101 Z1896 101),(R u121 Z3143 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4072,(R u1 Z39 1),(R u1 Z39 1)⟩,Z988,(R u101 Z1938 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u79 Z334 79),(R u56 Z1202 56),(R Z2219 u123 123),Z3509⟩,⟨Z542,Z1519,(R u79 Z2426 79),Z3816⟩,⟨(R u79 Z776 79),(R Z1658 u92 92),(R u56 Z2769 56),Z3956⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4102,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1060 85),(R u101 Z1995 101),(R u124 Z3297 124)⟩,⟨Z405,(R u121 Z1277 121),(R u101 Z2304 101),Z3575⟩,⟨Z567,Z1545,Z2483,Z3881⟩,⟨Z822,(R u36 Z1770 36),Z2850,Z3999⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4158,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1108 85),Z2046,Z3335⟩,⟨Z473,Z1358,(R u106 Z2362 106),Z3654⟩,⟨(R (R Z644 u5 5) u15 15),Z1583,(R (R Z2615 u49 49) u59 59),Z3909⟩,⟨(R u114 Z922 114),(R (R u36 Z1840 36) u44 44),(R u121 Z2944 121),Z4024⟩⟩,⟨⟨Z184,(R u85 Z1167 85),(R u106 Z2158 106),Z3433⟩,⟨Z502,(R u85 Z1482 85),Z2388,Z3724⟩,⟨Z719,Z1608,(R u36 Z2657 36),Z3933⟩,⟨Z956,Z1905,Z3178,Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
