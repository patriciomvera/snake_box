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
private def s2539748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650191573046) (lf 57349) (lf 57349)) (lf 100616656707719) (lf 14832738445) (lf 141304359002305)) (node (lf 756688309946753158) (lf 12819243183) (lf 1558297154291458074) (lf 3359031)) (node (lf 12147957909) (lf 12685107355) (lf 141302345474257) (lf 3252619)) (node (lf 103914386186389) (lf 141300197728433) (lf 8523735143) (lf 10469965852))) (node (node (node (lf 2483101701) (lf 15436636262) (lf 2483101701) (lf 2483101701)) (lf 97318121824421) (lf 8781650092566125265038) (lf 3449251)) (node (lf 113809185431687) (lf 4362477609) (lf 139103322218715) (lf 3375433)) (node (lf 100615582834835) (lf 106115557187741) (lf 129757943185572) (lf 3506559)) (node (lf 122056126677134) (lf 1679557) (lf 2056419) (lf 15033172003))) (node (node (node (lf 2617319431) (lf 15033262176) (lf 2617319431) (lf 2617319431)) (lf 1925293) (lf 14698602707) (lf 3490073)) (node (lf 1204243) (lf 12148170899) (lf 1826911) (lf 3424599)) (node (lf 1253401) (lf 9298023808194401632412) (lf 1044962122311188646) (lf 9664659472)) (node (lf 1335331) (lf 1477237857751449668) (lf 16846119099) (lf 11274838056))) (node (node (node (lf 1677795333) (lf 16912449656) (lf 1677795333) (lf 1677795333)) (lf 15906250925) (lf 188022797295638) (lf 3457321)) (node (lf 15944596496389) (lf 1499191) (lf 15101321423) (lf 3424615)) (node (lf 12550643867) (lf 140200686117039) (lf 893035) (lf 15771828248)) (node (lf 12148088997) (lf 1053962173398220994) (lf 1153060608667254972) (lf 126455917625396)))) (node (node (node (node (lf 1106053) (lf 123158187999296) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 5302181903) (lf 141304291885248)) (node (lf 112709673787525) (lf 11745419407) (lf 14967070875) (lf 3391803)) (node (lf 12147925125) (lf 12550824091) (lf 1153045214564942040) (lf 3473785)) (node (lf 846763051944411276) (lf 1153027620231151792) (lf 110621361574202983892762670) (lf 11275624488))) (node (node (node (lf 9463472261) (lf 983107) (lf 9463472261) (lf 9463472261)) (lf 128104984289417) (lf 6510223437) (lf 3383707)) (node (lf 11745222791) (lf 106114751783081) (lf 139103053766813) (lf 3490121)) (node (lf 14429659287) (lf 139100906021021) (lf 1892455) (lf 9663963152)) (node (lf 1946361873) (lf 1630279) (lf 1859763) (lf 1925155))) (node (node (node (lf 11208302727) (lf 139653010145376) (lf 11208302727) (lf 11208302727)) (lf 1925307) (lf 14832836805) (lf 3522845)) (node (lf 10134659219) (lf 6863008549520194945170) (lf 69825498701911) (lf 3440987)) (node (lf 1261021641035644936) (lf 69823350956087) (lf 8121032807) (lf 10200834072)) (node (lf 1368227) (lf 745549) (lf 1711436585126035516) (lf 126455112319016))) (node (node (lf 2751602697) (lf 12684992653) (lf 119311441649815) (lf 3195179)) (node (lf 10182836931262867980292) (lf 170427993604118) (lf 17114587355) (lf 3195245)) (node (lf 14698373275) (lf 17114325179) (lf 1925347) (lf 10469269532)) (node (lf 6641602578041397330052) (lf 6241755205) (lf 210015244632126) (lf 138550545711156)))) (node (node (node (node (lf 1204359) (lf 12885884992) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 16040730831) (lf 3187075)) (node (lf 95118293049477) (lf 16040452239) (lf 1810525) (lf 3375425)) (node (lf 47830433718291) (lf 35738222026805) (lf 1892579) (lf 3219847)) (node (lf 990895282651824268) (lf 565315) (lf 140203773255855) (lf 12215148598))) (node (node (node (lf 10000375941) (lf 17047249022) (lf 10000375941) (lf 10000375941)) (lf 1044928033423917192) (lf 6510223377) (lf 3391763)) (node (lf 927837190414786694) (lf 97318390276241) (lf 139103322218701) (lf 3244363)) (node (lf 12282159251) (lf 106115557073053) (lf 1612345848116068390) (lf 100065222246416)) (node (lf 6509797393) (lf 56630687883271) (lf 991285) (lf 1335416))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 120960776290500) (lf 3178789)) (node (lf 10403111059) (lf 103915996995749) (lf 12913288357932669026382) (lf 3318163)) (node (lf 118757524684948) (lf 11732696719070832541742) (lf 66527500754985) (lf 100065759117336)) (node (lf 29140078370853) (lf 1679555) (lf 141304224653533) (lf 138549740404776))) (node (node (lf 92918464454791) (lf 1433647) (lf 999917878962077846) (lf 3326251)) (node (lf 99516339626131) (lf 104465887019158) (lf 17114587343) (lf 3285391)) (node (lf 4093878299) (lf 17114325167) (lf 8389500973) (lf 100066027552796)) (node (lf 56628540153895) (lf 14027432133) (lf 141304358756543) (lf 13087719478)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (lf 10920940892388331929636) (lf 13893165199) (lf 3260675)) (node (lf 918828892453707908) (lf 4362477615) (lf 12839492374438441861196) (lf 3547567)) (node (lf 47832446984211) (lf 35738221912093) (lf 15906709669) (lf 3506557)) (node (lf 12819062927) (lf 1728707) (lf 1657385143260479568) (lf 1335363))) (node (node (node (lf 13221666949) (lf 15772336214) (lf 13221666949) (lf 13221666949)) (lf 483373) (lf 114912791199888) (lf 3277079)) (node (lf 936828446616682632) (lf 797232803100295312) (lf 14832738461) (lf 3490125)) (node (lf 14429642887) (lf 139100905971885) (lf 128108608413863) (lf 117657408552976)) (node (lf 6510092313) (lf 127008023044231) (lf 16980599003) (lf 17046986878))) (node (node (node (lf 1122313) (lf 16912449643) (lf 1122313) (lf 1122313)) (lf 7315234829) (lf 120960776175764) (lf 3309863)) (node (lf 7748434236364146507923) (lf 103366241173652) (lf 123710025162959) (lf 3490145)) (node (lf 1269787) (lf 106115691372719) (lf 860201) (lf 117657945423896)) (node (lf 99517413531813) (lf 1794255) (lf 1153060609606910172) (lf 12080144436))) (node (node (lf 92919001325701) (lf 4228243471) (lf 123709622509721) (lf 3375413)) (node (lf 99516339658901) (lf 1531963) (lf 1585320401457348688) (lf 3441009)) (node (lf 6241361941) (lf 1441187619047702576) (lf 16980484269) (lf 117658213859356)) (node (lf 88859811120685952352403462) (lf 14832738501) (lf 1153061709118423230) (lf 12214689846))))) (node (node (node (node (node (lf 155653) (lf 12885450816) (lf 155653) (lf 155653)) (lf 127005875314855) (lf 15906480269) (lf 141304358772929)) (node (lf 756688309946753156) (lf 11879702671) (lf 14967087323) (lf 3473719)) (node (lf 99516339626117) (lf 16845873339) (lf 141302345441489) (lf 3375481)) (node (lf 121506572230797) (lf 106115624304816) (lf 8523735119) (lf 138548935098396))) (node (node (node (lf 4630585349) (lf 1925187) (lf 4630585349) (lf 4630585349)) (lf 92919941079177) (lf 1712209) (lf 3482023)) (node (lf 11745239183) (lf 3288670225) (lf 123709890977949) (lf 3408201)) (node (lf 118207768879251) (lf 139101174472891) (lf 127558517031076) (lf 3539327)) (node (lf 122058542629014) (lf 13758931077) (lf 2056403) (lf 15033720928))) (node (node (node (lf 4765048839) (lf 15772418144) (lf 4765048839) (lf 4765048839)) (lf 1433763) (lf 14430134419) (lf 3522841)) (node (lf 1543675923) (lf 12550856883) (lf 53332690034775) (lf 3473751)) (node (lf 1677910037) (lf 1564735) (lf 1071984270166769830) (lf 138548129792016)) (node (lf 303139) (lf 1477237857080344584) (lf 9372081034554964132026) (lf 13087604776))) (node (node (node (lf 2751537157) (lf 17046683768) (lf 2751537157) (lf 2751537157)) (lf 12684992677) (lf 188022327394326) (lf 3506473)) (node (lf 29139004497941) (lf 34638307581975) (lf 17114603743) (lf 3457383)) (node (lf 14698127515) (lf 17114341567) (lf 909419) (lf 10201530392)) (node (lf 11342749829) (lf 1679437) (lf 2089087) (lf 12080472116)))) (node (node (node (node (lf 1204357) (lf 126456722931776) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 100949364644900102929432590) (lf 141304291655872)) (node (lf 95118293082253) (lf 16040452263) (lf 14698569883) (lf 3277117)) (node (lf 6641530511650192507012) (lf 16845856923) (lf 1153045214564942032) (lf 3506553)) (node (lf 990878240020267148) (lf 140750441922736) (lf 140203773452495) (lf 12080021539))) (node (node (node (lf 10000343173) (lf 1597560) (lf 10000343173) (lf 10000343173)) (lf 792726454291169416) (lf 794705) (lf 3211529)) (node (lf 13892706439) (lf 97318524493969) (lf 15101305037) (lf 3539273)) (node (lf 100615582834823) (lf 106115557138605) (lf 61029808136231) (lf 10939924496)) (node (lf 4362313753) (lf 5839118407) (lf 1728691) (lf 1335403))) (node (node (node (lf 13355786375) (lf 15435915366) (lf 13355786375) (lf 13355786375)) (lf 1053944579064430754) (lf 14832836757) (lf 3178785)) (node (lf 10403094675) (lf 1482805) (lf 69825498701903) (lf 3277149)) (node (lf 119307280507017) (lf 69823350956079) (lf 860263) (lf 10939990040)) (node (lf 1466531) (lf 745551) (lf 141304224768237) (lf 11275165736))) (node (node (lf 2751668233) (lf 15906349229) (lf 999917878962176198) (lf 3244331)) (node (lf 86321931657363) (lf 1396149973036613654) (lf 140202699579599) (lf 3309933)) (node (lf 981886983818403986) (lf 12819292335) (lf 2056427) (lf 10940022812)) (node (lf 1368103) (lf 7315497029) (lf 210015244501054) (lf 139650057355316)))) (node (node (node (node (lf 1335431) (lf 138551351017536) (lf 1335431) (lf 1335431)) (lf 26940786663433) (lf 14027448463) (lf 3195139)) (node (lf 774704907479523460) (lf 8781505959783715618958) (lf 53332555816989) (lf 3408193)) (node (lf 30238247673863) (lf 35738222026781) (lf 15638225061) (lf 3375485)) (node (lf 10403111055) (lf 581699) (lf 1076488969238724782) (lf 12885426211))) (node (node (node (lf 11074117765) (lf 123159664394326) (lf 11074117765) (lf 11074117765)) (lf 1044931881915957384) (lf 123709085573265) (lf 3277077)) (node (lf 82209907429028706310520840) (lf 106114751766673) (lf 123709890863261) (lf 3260747)) (node (lf 14429642899) (lf 139101174472877) (lf 13208364209916567142438) (lf 105562780467216)) (node (lf 6510092317) (lf 127008023109831) (lf 1024053) (lf 16912449571))) (node (node (node (lf 13355901063) (lf 139653412798566) (lf 13355901063) (lf 13355901063)) (lf 4094009381) (lf 120960776290452) (lf 3227941)) (node (lf 12013723795) (lf 103915996995733) (lf 123710025195735) (lf 3375457)) (node (lf 972861642219094152) (lf 106115691405495) (lf 7047274537) (lf 105563317338136)) (node (lf 24741763391493) (lf 1794253) (lf 141304224653501) (lf 139649252048936))) (node (node (lf 92919001325703) (lf 4228259887) (lf 999917328870719638) (lf 3457327)) (node (lf 10537312403) (lf 100617260679318) (lf 9371954918371161194702) (lf 3342703)) (node (lf 6241361947) (lf 1581121) (lf 7315497005) (lf 105563585773596)) (node (lf 56627600613383) (lf 14832771277) (lf 140204578824383) (lf 117659958689846)))) (node (node (node (node (lf 873787397950718084) (lf 15033172035) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940888539839889416) (lf 16040845519) (lf 3293443)) (node (lf 1216014783430647814) (lf 3288703017) (lf 12839492372788972978204) (lf 3178821)) (node (lf 47832446984199) (lf 68723839311901) (lf 15637979301) (lf 3359103)) (node (lf 14966841499) (lf 1859779) (lf 1657385143260479536) (lf 1597603))) (node (node (node (lf 13221798021) (lf 14362280022) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 1761491) (lf 3326231)) (node (lf 936845489248256140) (lf 864788446912544912) (lf 16980353181) (lf 3359055)) (node (lf 14429905047) (lf 139100905971869) (lf 131407143297191) (lf 123154966773776)) (node (lf 6510092305) (lf 1035945575865442498) (lf 16980598971) (lf 98967321215016))) (node (node (node (lf 1677795335) (lf 16913358972) (lf 1677795335) (lf 1677795335)) (lf 11879686309) (lf 1761367) (lf 3375401)) (node (lf 1220629) (lf 99517749035156) (lf 140202833862871) (lf 3514795)) (node (lf 1270046982634954770) (lf 12953575607) (lf 8121032745) (lf 123155503644696)) (node (lf 95119098552453) (lf 1925327) (lf 1153060609606910140) (lf 13087703092))) (node (node (lf 92919001391241) (lf 7449600047) (lf 15101272217) (lf 3391797)) (node (lf 10537345173) (lf 4228358203) (lf 123710025179345) (lf 3457393)) (node (lf 6241624093) (lf 106115691421873) (lf 15906480301) (lf 123155772080156)) (node (lf 100617059377319) (lf 15906480325) (lf 1153061708313116862) (lf 15772074038))))) (node (node (node (node (node (lf 548869) (lf 13087801408) (lf 548869) (lf 548869)) (lf 127004935774343) (lf 8707854109071898083468) (lf 141304224555201)) (node (lf 1155085) (lf 16040468655) (lf 16846135515) (lf 3506487)) (node (lf 10537312389) (lf 12819325083) (lf 9445746397716005191888) (lf 3424633)) (node (lf 121508719730843) (lf 1153027620231151792) (lf 8523735087) (lf 139648446742556))) (node (node (node (lf 2483200005) (lf 1597547) (lf 2483200005) (lf 2483200005)) (lf 128104984289447) (lf 663631) (lf 3514795)) (node (lf 13892722831) (lf 4362477585) (lf 16980353243) (lf 3424585)) (node (lf 10268893319) (lf 103916399665309) (lf 129757540286628) (lf 83572547584016)) (node (lf 122058542629006) (lf 13758931077) (lf 2056371) (lf 15435874339))) (node (node (node (lf 9597689991) (lf 15033368672) (lf 9597689991) (lf 9597689991)) (lf 1532079) (lf 14564352197) (lf 3277083)) (node (lf 1812127763) (lf 12282388627) (lf 69825498701915) (lf 3490135)) (node (lf 1677910025) (lf 35738356244535) (lf 1071983720075411622) (lf 139647641436176)) (node (lf 319523) (lf 1477237857751449608) (lf 2072701) (lf 117659019165736))) (node (node (node (lf 22541666230281) (lf 139654889193596) (lf 22541666230281) (lf 22541666230281)) (lf 11611185293) (lf 1540282755446259734) (lf 3522857)) (node (lf 29138736029701) (lf 170428463505446) (lf 140202699612375) (lf 3506535)) (node (lf 12550627475) (lf 12819325111) (lf 1941739) (lf 138548666662936)) (node (lf 12148121765) (lf 5436448837) (lf 69826438225983) (lf 15772057652)))) (node (node (node (node (lf 1335429) (lf 12885778496) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 14027448519) (lf 141304157438144)) (node (lf 112710479126669) (lf 12819226767) (lf 16846119067) (lf 3326271)) (node (lf 1237015) (lf 9224227824150620029082) (lf 1153045214564909264) (lf 3539321)) (node (lf 990895282651873428) (lf 140750441906352) (lf 140203773452463) (lf 12080930868))) (node (node (node (lf 11074084997) (lf 16912449603) (lf 11074084997) (lf 11074084997)) (lf 1044931881915957412) (lf 6510223377) (lf 3211535)) (node (lf 113811198697607) (lf 106114751783057) (lf 16980386013) (lf 3162443)) (node (lf 118207768879239) (lf 106115557138589) (lf 1612349146718330950) (lf 92368640737296)) (node (lf 6509797401) (lf 6912925767) (lf 137454121795762) (lf 1925283))) (node (node (node (lf 11208351879) (lf 15772467302) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 14564237461) (lf 3211553)) (node (lf 12013707411) (lf 33538661720085) (lf 69825364451415) (lf 3293533)) (node (lf 84122707067016) (lf 69823216705591) (lf 7047274537) (lf 92369177608216)) (node (lf 1859747) (lf 12175328519692063703106) (lf 141304224768221) (lf 15771959336))) (node (node (lf 79790579942186610048679940) (lf 15906218125) (lf 999917878962176150) (lf 3260715)) (node (lf 99516071190675) (lf 105015642742935) (lf 14967038159) (lf 3342701)) (node (lf 1286173) (lf 140200551833775) (lf 1941613) (lf 92369446043676)) (node (lf 30239724216359) (lf 7315628109) (lf 1720444884026638398) (lf 105565330604086)))) (node (node (node (node (lf 1597575) (lf 139650862661696) (lf 1597575) (lf 1597575)) (lf 26940786647049) (lf 14966972615) (lf 3227907)) (node (lf 918828891648401540) (lf 1450033) (lf 53332555702301) (lf 3440961)) (node (lf 47830433718279) (lf 35738221977645) (lf 15235326117) (lf 3391869)) (node (lf 12819062935) (lf 1614019) (lf 1144045712696787118) (lf 12886237248))) (node (node (node (lf 13221601413) (lf 126458199326806) (lf 13221601413) (lf 13221601413)) (lf 1044931881915941000) (lf 123709085556881) (lf 3162391)) (node (lf 97316511015049) (lf 106114751733905) (lf 139103322218653) (lf 3293515)) (node (lf 118209782145171) (lf 139101174472861) (lf 131407277777095) (lf 9664225296)) (node (lf 4362280977) (lf 118211393151111) (lf 25233924200) (lf 16912769148))) (node (node (node (lf 13356032135) (lf 983147) (lf 13356032135) (lf 13356032135)) (lf 7315234853) (lf 118761350267028) (lf 3211559)) (node (lf 14161207443) (lf 103915996881045) (lf 140202833862875) (lf 3440993)) (node (lf 118757524684936) (lf 12953575611) (lf 991337) (lf 10201096216)) (node (lf 29139809902597) (lf 1925325) (lf 141304224522429) (lf 100067638165556))) (node (node (lf 84122371432581) (lf 7449485359) (lf 15101272279) (lf 3178801)) (node (lf 12147925139) (lf 104465886920854) (lf 1843297) (lf 3375473)) (node (lf 1946329101) (lf 4362592317) (lf 13429788191944845393964) (lf 10469531676)) (node (lf 56628540203047) (lf 15906513101) (lf 1153061709118554334) (lf 123157516910646)))) (node (node (node (node (lf 1089541) (lf 15033983072) (lf 1089541) (lf 1089541)) (lf 10920940892388331929608) (lf 14966972559) (lf 3326211)) (node (lf 9731956871) (lf 4362477613) (lf 12839492374438441746460) (lf 3195205)) (node (lf 10256632912558071889926) (lf 95509714830349899919622172) (lf 15906414757) (lf 3383707)) (node (lf 14966513807) (lf 1613893) (lf 1657385142991847472) (lf 14362001443))) (node (node (node (lf 7231862348606289805445) (lf 138552827412566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 1794259) (lf 3375385)) (node (lf 936845489248256136) (lf 12282405043) (lf 139103053652125) (lf 3359063)) (node (lf 118209782145159) (lf 139100905906333) (lf 1071984270166999238) (lf 126453501706256)) (node (lf 1297071878934036496) (lf 963883583311200390) (lf 17114816731) (lf 100066832859176))) (node (node (node (lf 2751537159) (lf 17046683755) (lf 2751537159) (lf 2751537159)) (lf 12685025453) (lf 52232641372183) (lf 3408169)) (node (lf 15944596496403) (lf 846776247694688404) (lf 15101321431) (lf 3539297)) (node (lf 1270064576834273307) (lf 140200686117047) (lf 15638257833) (lf 126454038577176)) (node (lf 11611218085) (lf 1794243) (lf 1153060609606779068) (lf 117659824472116))) (node (node (lf 756683911430455428) (lf 91277957943850287122137102) (lf 123159866687640) (lf 3473717)) (node (lf 99516071190661) (lf 1414164371881811994) (lf 141302345490649) (lf 3482023)) (node (lf 85837127663780156267462668) (lf 141300197744829) (lf 1135037413930401964) (lf 126454307012636)) (node (lf 96218610196615) (lf 13758931085) (lf 1148555359906676926) (lf 12214796342))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117660629778496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 1695823) (lf 141304291885280)) (node (lf 86321394720901) (lf 12819226791) (lf 16846151899) (lf 3522871)) (node (lf 12147990677) (lf 16845889723) (lf 1013431976714764496) (lf 3449251)) (node (lf 121506572181645) (lf 140750441922748) (lf 69826438291503) (lf 11274616867))) (node (node (node (lf 4630814725) (lf 1925315) (lf 4630814725) (lf 4630814725)) (lf 128104984289445) (lf 663629) (lf 3547567)) (node (lf 113811198713999) (lf 91880723694654925561987088) (lf 14832853149) (lf 3457353)) (node (lf 12282175639) (lf 139100906021045) (lf 129757942939812) (lf 85771570872336)) (node (lf 122058542596238) (lf 1613957) (lf 1859795) (lf 15436374118))) (node (node (node (lf 10134560903) (lf 138553498501216) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 14161584277) (lf 3293467)) (node (lf 1234000593027235859) (lf 12550824083) (lf 53332690001999) (lf 3539287)) (node (lf 1677893641) (lf 69823350956091) (lf 1908841) (lf 85772107743256)) (node (lf 1351843) (lf 1477237857751433224) (lf 8389500989) (lf 123156577386536))) (node (node (lf 1677860873) (lf 15906218149) (lf 122610110881991) (lf 3162411)) (node (lf 29139004465157) (lf 170428463505430) (lf 14967070935) (lf 3178861)) (node (lf 14698111123) (lf 140200551866551) (lf 1958123) (lf 139648178307096)) (node (lf 12148056197) (lf 7315529805) (lf 210015244632158) (lf 12080578612)))) (node (node (node (node (lf 1597573) (lf 15772155968) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 14966989007) (lf 3162371)) (node (lf 112711552868493) (lf 16040583343) (lf 9224371956933029675162) (lf 3350935)) (node (lf 30238247673875) (lf 1548349) (lf 1153045214430691536) (lf 3187075)) (node (lf 990895282651873420) (lf 1597507) (lf 131407143362735) (lf 12214255651))) (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 663569) (lf 3490065)) (node (lf 13892968591) (lf 106114751766697) (lf 15101304989) (lf 3195211)) (node (lf 118209782161559) (lf 139101174472885) (lf 1612349146718330918) (lf 98965710602256)) (node (lf 4362313745) (lf 5839052807) (lf 1024121) (lf 983075))) (node (node (node (lf 13355835527) (lf 15436021862) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 14832672917) (lf 3326241)) (node (lf 14161191059) (lf 1387141674136010772) (lf 69825364418639) (lf 3211615)) (node (lf 972861642219094152) (lf 69823216672815) (lf 8121032807) (lf 98966247473176)) (node (lf 1351717) (lf 1695949) (lf 139105067180221) (lf 11275272232))) (node (node (lf 84122371432583) (lf 8707709976289488437388) (lf 972895731106496662) (lf 3309867)) (node (lf 10268876947) (lf 104465887019174) (lf 17114587351) (lf 3211631)) (node (lf 1946378261) (lf 17114325175) (lf 8389501005) (lf 98966515908636)) (node (lf 30239321546759) (lf 100344827939109294114897932) (lf 141304358985951) (lf 12214362166)))) (node (node (node (node (lf 1335443) (lf 14362001475) (lf 1335443) (lf 1335443)) (lf 10920688686960707141640) (lf 16040714439) (lf 3252619)) (node (lf 918828892453732493) (lf 3288719401) (lf 68725987057693) (lf 3522881)) (node (lf 47832447000599) (lf 35738221977629) (lf 15906709701) (lf 3416479)) (node (lf 14966546583) (lf 1630403) (lf 7315529777) (lf 1597475))) (node (node (node (lf 11074183301) (lf 14362173526) (lf 11074183301) (lf 11074183301)) (lf 385069) (lf 123159329751244) (lf 3211543)) (node (lf 792713258540826760) (lf 864788446912544936) (lf 16980353229) (lf 3342667)) (node (lf 12282159239) (lf 103915996946589) (lf 131407277777063) (lf 13087408144)) (node (lf 6509764625) (lf 127007486173319) (lf 17114833147) (lf 17046683683))) (node (node (node (lf 7305658333200028598407) (lf 1925240) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315365933) (lf 120960373522580) (lf 3227943)) (node (lf 14161240211) (lf 103366241173668) (lf 15101321435) (lf 3473761)) (node (lf 118757524668552) (lf 140200686117051) (lf 8121032745) (lf 13087473688)) (node (lf 10773096719422698307588) (lf 1695939) (lf 139104127525053) (lf 105565196386356))) (node (node (lf 92918464454789) (lf 3154436111) (lf 14564384921) (lf 3211569)) (node (lf 86321931657349) (lf 855784546461073558) (lf 6510338129) (lf 3408241)) (node (lf 4093878293) (lf 4362575921) (lf 16980484301) (lf 13087506460)) (node (lf 88859811084653856798556166) (lf 14027432077) (lf 1153061709118554302) (lf 126456051843126)))) (node (node (node (node (lf 1409359877) (lf 15435874371) (lf 1409359877) (lf 1409359877)) (lf 10920940892388331913224) (lf 16040714383) (lf 3350935)) (node (lf 96216999387271) (lf 35737416572945) (lf 15101305051) (lf 3342661)) (node (lf 10268893331) (lf 106115557187765) (lf 129757943185604) (lf 3441023)) (node (lf 104463940632718) (lf 1459208065340948484) (lf 1657384043480219696) (lf 14362632278))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 1728659) (lf 3473689)) (node (lf 936845489248239752) (lf 12550840499) (lf 9298167940976811278492) (lf 3408215)) (node (lf 7896026202252887867526) (lf 7084401006900703232156) (lf 1071984270166999206) (lf 15771762704)) (node (lf 1297089471120080912) (lf 1035941177349128326) (lf 17114816699) (lf 105564391079976))) (node (node (node (lf 22541666164741) (lf 17047576702) (lf 22541666164741) (lf 22541666164741)) (lf 11879686285) (lf 188022797295686) (lf 3424553)) (node (lf 29138736029715) (lf 103366241058964) (lf 140202833862863) (lf 3359079)) (node (lf 10537361555) (lf 12953575599) (lf 15638249640) (lf 10201423896)) (node (lf 99517145063557) (lf 1925339) (lf 1139548160517701820) (lf 123157382692916))) (node (node (lf 756688309476966532) (lf 11879702695) (lf 6241869851) (lf 3522869)) (node (lf 10268876933) (lf 12819341499) (lf 141302345490641) (lf 3506545)) (node (lf 86322065875085) (lf 141300197744817) (lf 1957999) (lf 15771861020)) (node (lf 127005338443943) (lf 15906611405) (lf 141304359002337) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbc2433c3ad08bd 0xd841254869857a 0x14c210435786ae 0xa0414284e1034e) (w 0x21b61fe809490d7 0x11aa437c32d05b1 0x1c7435e487189d6 0x188c371853090e7)) (q (w 0x1c7434046238d86 0x21de173863d10eb 0xb9238ac7170e29 0x8ec43cc34f03da) (w 0x185c328866b03ae 0x1c30786150c22 0x21ee2d4853e8ca3 0xb7243ec5810bd1))) (q (q (w 0x21fe2d5844703c2 0x1b04310871f0bd5 0x138426b83e08c43 0x220e2d184529103) (w 0x16dc2ec48858bb2 0x2226094846c910f 0x6a445c71d0e35 0x1182446c11f024a)) (q (w 0x1c5437b488f8c42 0xb14161816a9123 0xd541af824a9127 0x16dc30085dc912b) (w 0x22660808452912f 0x1aba349c7170d25 0x26c1e6862d0e22 0x67a000c0050002)))) (q (q (q (w 0x16dc2ee400586c6 0x18b619788968137 0x226e3a987650ece 0x17fc2db83390bb9) (w 0x10ec277846c913b 0x167244fc7dd0fd6 0x180440848a18a92 0xbd2451c86110c6)) (q (w 0xdbc17848a586de 0x22a61018540914f 0x19ea36cc6db0db1 0x189439046938d26) (w 0x22ae2db85da8e43 0x26a456c3490bd5 0x18dc08e409b8bfe 0x22be080876e8c6f))) (q (q (w 0xb92458c2af0495 0x1eea13bc27904ee 0x1c7437a42798202 0x22d608087e69167) (w 0xb5a45bc1010fd5 0x1b4435a48b983c2 0x22ee11d83cd0cde 0x22f607a82c105b1)) (q (w 0x1772204c40908bd 0xd8c1c548bf865e 0x8ec30f86709183 0x230e21d84528ce3) (w 0xd6c462c20105e9 0x23262dd824a918f 0x22ba444c4ef1111 0x12ec22948af81f6))))) (q (q (q (q (w 0x233615e82d89197 0x92a31dc61f0c75 0x1c5c33d48cf84b6 0x1ec4415801a8cf7) (w 0x23460af801a9057 0x41c469c33b05b1 0x235e0fd82f491ab 0x8c21b3c3670495)) (q (w 0x1c1246cc1c70392 0x236e34a87058e0e 0xbca36fc71d0dbd 0x16e424748dd8b56) (w 0x19be337823a91bf 0x118238dc8b30e35 0x2232459c6290d7a 0x2236094879f1032))) (q (q (w 0x7240e582f30f21 0x234e15e88d291c3 0x1142471c3a708a9 0xd2417248e58742) (w 0x23a624484f291cf 0x23ae0d3819f082a 0x23922e0c5c10b59 0x1b1422f48ed896e)) (q (w 0x132417286850c4a 0x73c29048ef8692 0x1b0638386c091e3 0x23d622f88f38e3e) (w 0x1af631486bd08bd 0x1b5447bc7070d49 0x23e62db85f48dab 0xe7a47dc10d034d)))) (q (q (q (w 0xf3435686110d36 0x148c133857c91fb 0xce412548ff8a3e 0x16ac2ea84569203) (w 0x197a481c2db05be 0x241637c865f8e0e 0x86a480c3271201 0x16942fe4907804e)) (q (w 0x18a434082e89213 0x242e15e82da8c53 0x123a486c4c908bd 0xb5a487c1630952) (w 0xcf4125491183ca 0x78429043298652 0x187630f861c9227 0x92a30fc2c101b1))) (q (q (w 0xb6c16c836504c6 0x16b248ac2bd10d2 0x1b6c36249178586 0x246e1a185ea9233) (w 0xb0c125491d85e2 0x189434282e8923f 0x16fc12546258d8a 0x1aa636d86a89243)) (q (w 0x8741e289238cc6 0x190e3138642924b 0xe341c583311129 0x185c30a8006924f) (w 0xa1c13f83848c2b 0x24a60b081a28c2f 0xbc22e0c4410b81 0x247e0e48207123e)))))) (q (q (q (q (q (w 0x1992495c2bd05ad 0x189c34346658c4e 0x92a496c2e50d0f 0x15641e2492f83fe) (w 0x24ce03589318856 0x19fa49ac161031d 0xad41c146278c4e 0x24de0f2892a8cff)) (q (w 0x8ea49cc42b0781 0xd0c2fe466b8cd6 0x24f603583c29277 0x92a358c6b10799) (w 0xc94125493f863e 0x1bf437d4941866e 0x250e0b1848e8df7 0xb624a2c5bd09d2))) (q (q (w 0x1bf4353494784c6 0x252604381908d4f 0x2fa4a5c5790bbd 0x19c396494d886e) (w 0x15e4290494f80d6 0x254e0d6877292a3 0x183c00349558372 0x57c0d1460f8c22)) (q (w 0x255e1ad83828c23 0x1982312c62508c5 0x256631f86618dfa 0x1b1636287210bcd) (w 0x2482390c10d08c9 0x58c1f049218ad6 0x25762db85f692b7 0x11b24afc34305d5)))) (q (q (q (w 0x6b43b649618876 0x25961d3852292c7 0x17f24b3c10d08c5 0x57c0c6496986de) (w 0xef61cb83bc92d7 0x22c05d496d80aa 0x25c6110852092df 0x6440c6808711a1)) (q (w 0x115a468c44d0892 0xe9c22c4973874e 0x1f1426487d292eb 0x10fc16285ac92ef) (w 0x25ee0af80d892f3 0x10fc162897d81e6 0x26061b485fc92ff 0x10da4c1c1b90fad))) (q (q (w 0x261605b80bd011a 0x5324c3c0750171 0xfdc21b4989821a 0x196a4c5c0bd016e) (w 0x232a340c6810e3a 0x58c0c6498d887e 0x26460af819e931f 0x16b24c9c0cb0341)) (q (w 0x532184c30b0612 0x21c4c3430b80b2 0x26062df8980930f 0x69c0d2811f02d5) (w 0x24fe195893e932b 0xb6a4cbc2630681 0x10644ad499983ce 0xe5c44081a70346))))) (q (q (q (q (w 0x266e1ce845892b7 0x1152482c9050439 0x1ac10e499d8876 0x24fa4d0c559133f) (w 0x268e1c58387055a 0xe1c1c682b306ad 0x169412d82d6934b 0xf124d3c2610bb6)) (q (w 0x2bc0d249a9885e 0x26b605180bc9357 0x16724d7c5810bcd 0x1c1c38f49b18e36) (w 0x26d604581909367 0x11aa4dbc58d0495 0x134c23549b989b2 0x4d441549bb8882))) (q (q (w 0xe3412d82de937b 0xcbc42d893e937f 0xc84198824a9383 0x271627185f89387) (w 0x1cba4e3c39d0a49 0x1c4434e49c9885e 0x14c02a82f28d3b 0x273620b85949397)) (q (w 0x14fa4e7c2650321 0x1c1c37c49d18a22 0x275637a859c93a7 0xb6a4ebc04902a9) (w 0x276607e8157005a 0x22024d9c9b30dc1 0x1b8a440c7db0fca 0x4bc47046e38dfa)))) (q (q (q (w 0x276e1d4854491c3 0x27760aa802b02a1 0xb6c16c82ff132d 0x1a964e986a4932f) (w 0x1a421783c70b3e 0x277e13f838a93a7 0x2786195893f112a 0xe1c1c682b31129)) (q (w 0xab4051829293c7 0xcac49f89e1112a 0x81c17749e193c6 0x279e439870293cb) (w 0xc324f4c3530495 0x23cc23049eb82c2 0x27be1ae82ee93db 0xb7a4f8c47512c1))) (q (q (w 0x6324f9c02b005a 0x176c42d49f582c2 0x233a4fbc56b0aca 0x12c2a048cf8502) (w 0xb7c15f88ce93f3 0x11524fdc38d05b2 0xe044d649fd8202 0x28062d482d693ff)) (q (w 0xf1a501c39d078d 0x16a416d4a05885e 0x282621d89fc940f 0x143a505c2850bed) (w 0x18740034a0d87ea 0x283e03483c68c3b 0x277e1ac89df05dd 0x14ca508c20b05e5))))))) (q (q (q (q (q (q (w 0x79c16f4a13875a 0x285e05181a6942b 0xbba1b3c36d06cd 0xdb42fb8a198516) (w 0xa1c179436d8b6e 0xf1250dc2bd10d2 0x10bc2c0859d0d4a 0x251e4a382da8d4b)) (q (w 0x266250ec5810b35 0x1a6434b4a1f81fa 0xbd414481a68d2f 0x9fc17a4a2186d6) (w 0x28961b388689447 0x178248aca1b1229 0xd744344a2784ce 0xaf41b689009453))) (q (q (w 0x12402680b69457 0x28be44a838a945b 0x1b82518c05105dd 0xb8447046e18e0e) (w 0x238625684528e0f 0x28ce19983230495 0x28d6519828512b9 0x288e1ac8a230715)) (q (w 0xbd251bc02f08a9 0x49c0a84a3986b6 0x16ac28e82da9477 0x12b444c8459110a) (w 0x229a442c10108f6 0x149251ec2bd024e 0xda42fc4a3f8b42 0x176a520c9210496)))) (q (q (q (w 0xb644fd85a50aca 0x21b24fdc32f070e 0x72c164486d806a 0x170e2b585c28593) (w 0xeea2c9c5670b25 0xe5c1df43bb872e 0x8360e4820c877f 0x1652107c1c9041d)) (q (w 0x15942be45958ace 0x7a60e381e88afb 0x233a504c4771411 0x159c4e648cf838e) (w 0x21be07c886e939b 0x7e22bac5610ae9 0x7140fb41f9838a 0xe7e1c8839e83ef))) (q (q (w 0x75a2c4c5630b11 0x4dc46341d78386 0x269e19c89a6918f 0x274a204c4cf0811) (w 0xe0451a49d38546 0xa0e141886a8703 0x1a92435c39511a1 0x70c32846a58a96)) (q (w 0x186e30d80068ca3 0x1a309c613000d 0x18c406340078c32 0x1866333823a818f) (w 0x8ea318c6690475 0x19cc13e423b8cda 0xbf634482fc84fb 0xf32333c6ad0799))))) (q (q (q (q (w 0x1acc1e646698d5e 0x19ce35a83cc8cdb 0xfba1e6c6b70799 0x1aec20543ef8d72) (w 0x120636484808817 0x31a205c71d0815 0x1c5c17e40c78e2e 0x9f637e827c85fb)) (q (w 0x1902317c6db0c5d 0x1b6c1f746418db6 0x192634c864887df 0x186231ac70f0c69) (w 0x1c3c33346198e1e 0x1a2638886e88ccf 0x18c2309c7110c25 0x1c4433446318e22))) (q (q (w 0x194e38086528cd3 0x1a32bc7010cad 0x1bc411d40078de2 0x19b6378866c8477) (w 0x1b32323c6d10c8d 0x1b4430d46998da2 0x19ce36886728c37 0x193a346c68f0d19)) (q (w 0x209c00d464f8d1e 0xf5e1eb801a8d1f 0x6a1ccc3990035 0x1e5c00d4395872a) (w 0x1abe412801a8d5b 0x6a1c7c38f0035 0xe6c00d4397872e 0xf461e8801a8737)))) (q (q (q (w 0x6a1eec3dd0035 0x201400d46b38f86 0x1ade417801a8d6b 0x6a35cc8310035) (w 0x1fc400d46bb9032 0x1b36410801a8d93 0x6a368c7570035 0x1f6c00d46db903a)) (q (w 0x1bc639b801a8dd3 0xf8200dc7770035 0x1e6c1f040198032 0x3e00783e08dfb) (w 0x1bf200ac01507c1 0x1eb434743e18f5a 0x1ab60e086ac8d1f 0xe3a357c7ab0d5d))) (q (q (w 0x7341cd438f8f32 0x1ace3c486b28737 0x1ada35ac7950d69 0x1ee435c46b78f6a) (w 0x1aee3cf86ba8d73 0x1b32364c7910d91 0x1d2c36846cd8f4e 0x1b6e3d186da8da3)) (q (w 0x1bc2374c78d0dd1 0x1dac00d46f18e56 0x1bf648f82f48037 0xe02380c55913a5) (w 0x64415438186f6 0x1c3e42b800f002a 0x1c4609581211055 0x1c8c38bc68705cd)))))) (q (q (q (q (q (w 0x135426f80148e3b 0x1cde13585dc8e57 0x1d5e0f082c105b5 0x1f823bbc3ad0fc1) (w 0x77c16d47978b02 0xe523e1c2bd0f37 0x116444c87db887e 0xe041b0838a8fe3)) (q (w 0xacc4f443819466 0x20161c68387055a 0xab440cc3590715 0xe1a40ec8051466) (w 0x15fc2f443818702 0x2da410c5a10a8a 0xb5a412c281051a 0x10ac1e34827806e))) (q (q (w 0x177413088c8905f 0x16dc2fc48318bc2 0x23462bf859a9193 0x247e15982ad0495) (w 0x17aa4e9c10f0c29 0x16942ef49e9898a 0x290e15f89ea946b 0x29162b085630b35)) (q (w 0x291e0e281c30431 0x16e42738441121d 0x110c09980d8921f 0x3c40af82c11493) (w 0x215c48f87409497 0x50c1734a4d8f62 0x19cc3758574949f 0x294608782e68dd7)))) (q (q (q (w 0x4ec529c35b05e1 0x13bc4644a55857a 0xd6c1b1880094af 0x296e272870e94b3) (w 0x2ea52ec5bb0bb9 0xd8c4644a5f814a 0x18ca530c60109de 0xff404c4007800e)) (q (w 0x18ce0f8853087fb 0x298e25d810708a5 0x17741ff84a50e1d 0x1c3a532c5b71156) (w 0x1ad2533c4ed09ce 0x29a600780150032 0x1ae2535c1ef05d1 0x29b642f800f002a))) (q (q (w 0x2da537c6011191 0x1662538c09d0116 0x274a539c5610ac6 0x222c2f549d38226) (w 0x29de1a1838894eb 0x29e609981391055 0x17a24dec13d1379 0x22aa139c27304ea)) (q (w 0xdbc46442758c02 0x4f409a86b694f7 0x1e00380e894fb 0x1e0a074c4ef1029) (w 0x233253fc32f065a 0x190c3864a81865e 0x2a16035821a9507 0x24aa543c90105b9))))) (q (q (q (q (w 0x16942ee4a89865e 0x2a361978a8b85ba 0x16d2547c5630bcd 0x10ec22b4a839506) (w 0x2a4e03583c49523 0xf1a54ac03b0729 0x18342fc4a97885a 0x2a6e08486b69533)) (q (w 0x2a7633087090b69 0x1c2a4acc959043d 0x1ed44e04a9f8d52 0x82c17b49c1865e) (w 0x10ec08384569543 0x2a560e38a949547 0x29a246dc8db0b69 0xfe425f4a69901e))) (q (q (w 0x12ec3a14aa588aa 0x7ac17b4aa78e4e 0x41c19d82de9553 0x3c00a86ba9557) (w 0xf1a556c8390032 0x26f423646d58daa 0x2ac621d8472955f 0x177a559c1eb0435)) (q (w 0x21d41734ab58b76 0xcb408388cc956f 0x2aee0f8821a9573 0x1ac255ec57f0bcd) (w 0x29b2262c4cb098a 0x17f2265c85f0032 0x103421b4a6d882e 0x268c147893e957f)))) (q (q (q (w 0x217a4f0c9e313c2 0xb5a560c56b0bea 0x2b02561c1cb038e 0x169416d4ac18ace) (w 0x2b1e1d48472958b 0xee42374ac9821a 0x1b5636a84f89597 0x2b3608381090035)) (q (w 0xcb416f4acf8272 0x2ade55b869095a3 0x2b32569c0f5072d 0x17bc2d64acd81ea) (w 0x209e41382d88bdf 0xe6256ac28f0b25 0x2340c84ad78886 0x2b6e05180ba95b3))) (q (q (w 0x279256ec3710bed 0x286c4804adf86d6 0x2b8e04e80b695c3 0x1652227c44f05b9) (w 0x19c54b4ae58822 0x2b9e08382dc952f 0x1ad2574c4ef0bf9 0x2ea575c07100ee)) (q (w 0xbba576c0bd0052 0x13942354aef83f6 0x2bce21584f895e3 0x26257ac11b03ed) (w 0xa605d80bd0052 0x26257bc10d05e9 0x97c0188401030e 0x26fa018c0b9017a)))))))) (q (q (q (q (q (q (q (w 0x61e30183570656 0xe024dfc4ad08b1 0xeb4352438186ba 0x2be62b685268d4b) (w 0x54a4fcc04913f1 0x114257dc2f30092 0x18041c04afd8a2e 0x2bfe300895c8703)) (q (w 0x219a580c07502ad 0x130427c4b0390e6 0x1bc0928154960b 0x5440238156960f) (w 0x2c2e01781569613 0x115a586c2bd1331 0x16c43dd4b0f887a 0x2c4e0f282de9623))) (q (q (w 0x115a58ac57f1301 0x16ac2ef8b178a3a 0x2c6e16c8b198b4a 0x2c7607b80750299) (w 0x2da58fc5110a3d 0x2862590c0a304fe 0x4dc3594a19851e 0x4244cc4b238262)) (q (w 0x11ba593c2bd164b 0x3d43594b298876 0x28c44344b2b8212 0x26cc2974a31857a) (w 0x14dc20d85929367 0xd7457f88c906da 0x247c493436d93de 0x12ec44b43218642)))) (q (q (q (w 0x1443594537866a 0x249e17882ef0192 0xe12596c11708c1 0x10242054b2f84c2) (w 0x102643985830756 0x278a205c71b0b31 0x40c4cc43218642 0x2cc619589108e37)) (q (w 0x1a92599c91f0705 0x11d44614b3580ce 0x2ce60338a04966f 0xf1259dc87308c5) (w 0x12b42f04b3d8d42 0xbd402681a6967f 0x2d0e26084609683 0x2ca25a2c337126d))) (q (q (w 0x4dc1794b47827a 0x65e0cb818a9693 0x118a5a5c1c505c9 0x21d43814b4d822e) (w 0x2d4628885ac969f 0x2d4e228803908a5 0xb7c16c82c11529 0x41c196845716ab)) (q (w 0x13241a4862096af 0x2d6e14881a696b3 0x11ec44c4b5d8bf6 0x2d7e2d7882c9133) (w 0x24e25b0c5b10fb1 0x1aa41c883930aaa 0x15542da4b638e16 0x16d25b1cb6316cb))))) (q (q (q (q (w 0x2d9e5a689e793ce 0x16dc2fe4b698aaa 0x2db60f082de96d7 0x222621d84771111) (w 0x118a5b7cb631035 0x2a7c1e14b718726 0x2dd626f85fa96e7 0xe441c9855b0785)) (q (w 0x99e13381e896ef 0x17725bcc3350bc1 0x2a7c2da4b7b866a 0x2dde035855b16ee) (w 0x177a5bec4e30bf5 0x21cc5a64b7f8976 0x2e0e40b8b818e06 0x15e42db83330bb5))) (q (q (w 0x2e1e3818b64970b 0x26fa5b4c39316d1 0x10542374b89874e 0x1ec0a64b8b88da) (w 0x114c1fc8454971b 0x2a965528452971f 0x21f25c8c3b310e1 0x12ac22c4b938692)) (q (w 0x1b9448c8b4c972b 0x11ac029846c972f 0x2e6e09c84729733 0x150a5cec05108dd) (w 0x2b542fc4b9f8afe 0x7c44774ad58bea 0x2e860f8862491df 0x232a5d1c3b508e5)))) (q (q (q (w 0x10ec23b8ba581f6 0x2ea644a8382974f 0x16d25d5c5a30bb9 0x168c5cc4bad8e06) (w 0x283650685e0975f 0x6325d8c6050a11 0x138c2854bb3865a 0x11d45b48816976b)) (q (w 0x11ec3aa4b698fde 0x10fc1cc4b6996d2 0x2ee6136857c976f 0x237a5ddc5110a45) (w 0x2e0c2da48df89a6 0x2da41c988e10876 0x1fbe5af87ef0aaa 0x53a5c1c605117d))) (q (q (w 0x2dc41e1810d00b2 0x1c0c38588730d52 0x238421d88170b6a 0x2d7c2aa83910726) (w 0x1fbe5b487ef0eaa 0xcbc30282b50719 0x19c39a81ab1006 0x1f0438586a90786)) (q (w 0x16bc4168b770b6a 0x40408387550eea 0x1fbc2aa83910726 0x1cd61a483788723) (w 0x1dd626a85bd091d 0x1f0620784110bf5 0xe5a1c8c39116c1 0x168c2ec47ef9732)))))) (q (q (q (q (q (w 0xfc41fa8451102f 0x2d861a482e696bf 0x10bc2ce4b69822e 0x9ac2be4b71854a) (w 0x2efe2208b98977b 0x20a234ac8f70d29 0xa842ce43918722 0x2f0e36f85309783)) (q (w 0xb9a5e2c3490bd1 0xe445b74bc7821a 0xefc23543919052 0x24044a5824a96df) (w 0x40423b88c29297 0x2f26220846c9187 0x169c29182670a3d 0x2bee0958afa84cf))) (q (q (w 0xaf40808ae105b1 0x16bc2d8882d0fb2 0x20a41c888230f32 0x208e07f8b0c8f33) (w 0xe3c1c885b10fb2 0xe443cc812b0242 0x15b42cf47999052 0xd7417a4ae18bbe)) (q (w 0x2f2e2568450961b 0x2f3625685ff110d 0x2a025e7c10105b5 0x2cbc4554bd18202) (w 0x259e439896697a7 0x2f560f080ed05b5 0xbca5ebc4db0be9 0x5941864bd9857a)))) (q (q (q (w 0x1e645bb8754861b 0x2f6e0f0890a96ef 0x2b5a521c3691485 0x2b5e238846d0772) (w 0xb5a5eec2850b29 0x22c25efc1e1057e 0xd3c45d48b18552 0xec0f44be1869a)) (q (w 0x2f8e19d87728077 0xf125f2c5111151 0xca455a4be7828a 0x643684ab58496) (w 0x2fa63b0800f002a 0x2fae21f80f50c3d 0x237a4c9c0c91325 0x252a46fc4a10882))) (q (q (w 0x5aa4a5c36b06ca 0x45c1734305860a 0x92a5f7c87517db 0x17641358bf185fe) (w 0xac1154bf38bba 0x11045784bf5806e 0x53e092814e95e3 0x1492182c3050341)) (q (w 0x15745f24bf78af6 0x46c53581d697cb 0x19bc335861b0ca6 0xa4420f859283af) (w 0x2fe626484608ca7 0x2bba5fdc1370d59 0x16042974bfd86b2 0x1eba600c7a517ff))))) (q (q (q (q (w 0x7145424c038b5e 0x157460041c38386 0x151c0e281c30f0e 0x1c0c36f870d0cca) (w 0x1e6e084879a950b 0x291a600c9471449 0x2a22602c2a1153a 0x300c3d98c0783c2)) (q (w 0x1da60d987689813 0x300c3d982bd11aa 0x245246acc090f26 0x1ea40e08101024e) (w 0xdb2605c7491813 0x291c15087930c02 0xaf42da870d0cca 0x1e1c60187b30a8e))) (q (q (w 0x16d21b6c7af11aa 0x302c1b687b7150a 0x2cfa1b6c5470f5e 0xcbc3028a890a32) (w 0xdb43d08c030f66 0x151c60287ae91ab 0x1eba46ac8d50f26 0x28aa602c5470b6a)) (q (w 0x2a1416b87b70bfe 0xaf43d481c103c2 0xdb43d08c030f66 0xdb646a8787180a) (w 0xbca515c0fd0f85 0x3b435682010256 0xdb43a48a2b057a 0x1e1c5ed88d50f0e)))) (q (q (q (w 0x1e6c356436d91aa 0xbcc10080f511ab 0xac1184a2b857a 0xdb41768bfb03be) (w 0x14446a402b8192 0x28ac064802b05de 0x2742015cbdb057a 0x2a740e142ed840e)) (q (w 0xac2ad87868387 0x13242f3436d8f5e 0x30240e1874891ab 0xdb401587870f5e) (w 0x155c1508a468057 0x274625688c286db 0x1edc1a184db1191 0x28ae0e288e71696))) (q (q (w 0x2a1634186e30a5d 0x22c25fdc5ab05b5 0x21d45c34c0597be 0x1e4c3db88e7170f) (w 0x1ebc44286050bfe 0x2216015878f038a 0x239c604c8751759 0x1e4c3db8555038a)) (q (w 0x1e3c30285ff0f5e 0x45c3ce4c0b8056 0x2e1c0e28a2b05d2 0x1e3c44287491816) (w 0x22e43c34a2b8056 0x12b445f85a50386 0xcbc44287491816 0x8b20e1ca2b0f26))))))) (q (q (q (q (q (q (w 0x2f7c12588b103fe 0x15243c387a503c2 0x1ea40e085790aae 0x70a3d2c547065e) (w 0x25420e1c7af0aaa 0xd0c52b488583ca 0x4045b648b99696 0x295e5b287ae9457)) (q (w 0xe12605c5550f5d 0xdb414a8793065e 0x2d2c1a18665148e 0x1ebc52b870d0d0e) (w 0x3036605802b0f1e 0x1e843b4c33b0ed1 0x30343c38a2b0386 0xcbc6028384981f))) (q (q (w 0x30343c38c0f0f26 0x1c343438b4b0686 0x1e3c3d481c114ae 0x30245a54a578056) (w 0xe142ed83430f4a 0x2f7c16b88b10b4a 0x1e3c3d481c103c2 0x1e9619787af0056)) (q (w 0xd0c602c2950709 0x19945a58a47181b 0x2d942ab870d0d0e 0x1e3c19787a50f0e) (w 0x1e723d2c7af0056 0xba43db81171172 0x1e4c5c381c511ce 0x1e3c52b87490f4a)))) (q (q (q (w 0x2ffa3d2c7af0056 0x1b8e47386830dc6 0x1ede52382950705 0x1e1c5ef88b10705) (w 0x19945a583430f6e 0x1ebc2da870d0d0e 0x1e3c3d481c1065e 0x16044d941c18056)) (q (w 0x70c30547a990fa 0x13bc0d347a58f4a 0x1ab408b809d0f3a 0x40408480f50e92) (w 0x1e1c39481e105be 0xdb40dd8343021a 0x1a1c3328b4b05d2 0x1e943d785b50e1a))) (q (q (w 0x1e84015878f038a 0x1da40e087930386 0x70c3d081c10f26 0x10ac2ce402b9816) (w 0xac60187b28383 0x70e18f8bde8057 0x71629f84170779 0x22a21b6c57f0b31)) (q (w 0x168c22b46ad838a 0x1d265ac8bf88e53 0xaac4d64769822e 0x12b45d588e08f0f) (w 0x103c287478f88f6 0x1e7616189ea8f27 0x2bfa3d0c5b10f5d 0x43423047a586ba))))) (q (q (q (q (w 0x1ece26482f50f5f 0x14f23dbc0590435 0x283245cc3b30b1e 0x11d447044b18962) (w 0x1e843c54a0d8876 0x1e643aa402b8056 0x1e2e2018bb88eab 0x2d7a3ccc6011709)) (q (w 0x32456747a187e6 0x1fc608087f0948f 0x2072375c5610dd5 0x133c204481d8c0a) (w 0x20400480828813 0x20e1608bd48103 0x2c5a204c4250811 0x17742f08a8b0b46))) (q (q (w 0x41c19d84bb14af 0x2b3e2ff88f89517 0x1d5a58bc3fb0bc1 0x4442314b4b81ea) (w 0xeb42964b59875a 0x1af635e870296bf 0x11825c2c1170291 0x2d3c1734b878222)) (q (w 0x19a436784d0969f 0x1b3e1d6846289a3 0xba2569c10915a5 0x3f45804bab8232) (w 0x48c07681509603 0x2f5623d81569773 0xe9c292878b0079 0x77c16f8a07065e)))) (q (q (q (w 0x115a0efc10100f2 0xf441ee8395097e 0x302e2d788569807 0xaa44588c0f9382) (w 0x16ac60180510456 0x20c0f082db0396 0xcbc0ef81010296 0x532608c32d063e)) (q (w 0x72c2d58c0300e6 0x40404181e105b6 0x3044196832f03be 0x304e2c685fc9823) (w 0x2db224bc4970f01 0x8aa608c1011822 0x1cc458824b03fa 0xb045528c0307be))) (q (q (w 0x78416d81cb0b56 0xcac197831f065a 0x30440ef81011456 0x28ae2d7883c83bf) (w 0x15144dbc567136d 0x3c00c86f0954b 0x1422601c73f002a 0x12d42ef47938f26)) (q (w 0x305623a8bca9823 0x1baa4e2c3631389 0x305e2cc859d04a2 0xde24d5c3711355) (w 0x2fc255bc349156e 0x62c0c6828d04d2 0x11c2146c1a30342 0x17b25f8c0470096)))))) (q (q (q (q (q (w 0x13342f349b19362 0x133426788ba9833 0x10cc0074c1b8056 0x17fc53d4c1d886a) (w 0x30862bc85d8983f 0x184a307c02b0c1d 0xac30e46138056 0x185601586148c3b)) (q (w 0x19ba30dc02b0c35 0xac338466f8056 0x19ae015866a8ce3 0x18c230cc02b0c31) (w 0xac11d46318056 0x22ee01588ba8477 0x274a003c02b000d 0xac5f049d38056))) (q (q (w 0xae01581d697c3 0x75e3b184771075 0x308e30d865903ed 0x14fa612c66d0d95) (w 0x309e28882030aba 0x17b2614c42b1361 0x5436d4c2b8992 0x30b64218019001e)) (q (w 0x2fa2617c61d0799 0x2bfc46484830836 0x9d431683ff0c02 0x1c142da4c31865e) (w 0x1b7c2974c338df2 0x30d62da81f10e06 0x1d84618879906ad 0x4d42364c318e96)))) (q (q (q (w 0xfe458b4c378886 0x30e62d285d8962f 0x30ee136826b0321 0x5aa497c1c9125d) (w 0x2cba06bc0d70916 0xeac22f448b84d6 0x18de3098636965f 0x30f611e8245067d)) (q (w 0x81461fc3b90a81 0x25e13680969883 0x276a136c10908ad 0x8342a24c4383d6) (w 0x311e2d88856988b 0x31262b2856b0bb5 0x27da625c1eb0a89 0x215c1bd837f0b5e))) (q (q (w 0xdfe02583bc86f7 0x14f24fbc5af10b5 0x1512626c53f00aa 0x159c1058c4f9396) (w 0x33c3474c518ad2 0x15ac41382d90b5a 0x3e43b04c538ad2 0x2e6e1dc8b9a98ab)) (q (w 0x216a496c92d0e19 0x16c43f24c579816 0x484095868e98b3 0x271e0e789c698b7) (w 0x216c3f2832f0bb5 0x15942b585af0b62 0x7c417787fa98bb 0x14a42af4c5f83d6))))) (q (q (q (q (w 0x159410c81cf0a42 0x31863e6854d0ad2 0x148401d82bd18bd 0x15a42b282410abe) (w 0x1f340f887fb0a52 0x317c2af851e98bf 0x318429485690aca 0x215a62fc37b052a)) (q (w 0x317c33087090b6a 0x22ea62fc7cd0a9a 0x7c410e45718ae2 0x216c4e08c4898c3) (w 0x18046244c63848e 0x3196123885b1382 0x302c42d860118b9 0x30cc4504c6790ae))) (q (q (w 0x31743028c2d0862 0xad460182950a92 0x16041ea83df07b6 0x216c62f8c6710be) (w 0xeb41e04c5f90ae 0x15ac21d85ac98cf 0x317a634c2bd0ad2 0xea42a14c0b9816)) (q (w 0x19c15a873e98bf 0x155454983c50f9a 0xea43904c6b90ae 0x31aa390c54505ee) (w 0xf5415a8c03085e 0xf0a636c3df07b6 0x1594035821f138e 0x31b43e685470ad2)))) (q (q (q (w 0x159c14a85450752 0x1aa438686650ad2 0x215c2a385b50e16 0xf541ed83df17d2) (w 0x1f324e3cc0b109a 0x271c0f582251342 0x16d43868665052a 0xf7c5f488570a8e)) (q (w 0x14f24e3c3d507b6 0x300c2178c6b0752 0x271c2b48567056a 0x15542da870b0d52) (w 0x2fa442b8c0b109a 0x300e1ea83db07be 0x1f3403588f1043d 0x16d438686651806))) (q (q (w 0x15a42b282950aaa 0xf6c1ef8be910ae 0x215a478c9c707aa 0xec28f49c796ca) (w 0x155442b403b8a42 0x31ae07b814c9807 0x316a636c11908c1 0x1f9415e8869143e)) (q (w 0x287e1bd88f1188e 0x1a3a62dc3a908bd 0x69a637c0ed01fa 0x31ce0298c71809e) (w 0x53407c80ed02d5 0x68c0d380b1016a 0xf7c1ed8249048e 0xe5a058c8f106f6))))))))) (q (q (q (q (q (q (q (q (w 0x2c423389dd1772 0xef447887ad0252 0x311c3f240b187b6 0x130463940b18162) (w 0x271c381887308be 0xee441c83a906f6 0x2c6605884d0162 0x83402880490299)) (q (w 0x159c2a2853d044a 0x302c4268569048e 0x1f940808a1f0162 0x275a058c8f1188e) (w 0x32c1cb40b580a2 0x90415b40398072 0xdee05882470493 0x159448943df8aba))) (q (q (w 0x16c43f287ad8ad2 0xf7c1bdc85706f6 0x23c662a877e87bf 0x2d4a489c43b1829) (w 0x21324e3c4ad0876 0x275e44583df10fa 0x2776058880f0692 0x2cea50fc12705e9)) (q (w 0x2ee61ef884d075a 0xd0c1a48ae910bd 0x2f5a574c5670ad6 0xde25ebc5670ad6) (w 0x7c447346938d26 0x118a605c70d0d0e 0x17da1d8c3b10236 0x23c260ac5670ad6)))) (q (q (q (w 0x171c42d48f18366 0xc3c2158c490b3e 0x1bec60a834306f2 0x16d438687090d2e) (w 0x151c058880f052a 0x2e322e3c85706f6 0x682623c0eb023e 0x5340bf819f0be2)) (q (w 0x5fe04e81250172 0x62c0c485d50c19 0x21c07b8b8d0326 0x311c0bf868f130e) (w 0x6cc3b0877f086e 0x203c1ed83d50372 0xaec15b822909ea 0xdec2e38241048e))) (q (q (w 0x17fc62b417f8162 0x117a114c17f1086 0x15ac2fa84c113ce 0x2f5c41c83ad0ace) (w 0x16d2120c3df109a 0x151c12042bb8e1a 0x5fc421822906f6 0x2774381417f90ae)) (q (w 0x217c1bd85470b6a 0x87a114c85702fe 0x31a43f2424180d6 0x8a43fd83df8b62) (w 0xd0c57b422990ae 0x16d44eb87028acf 0x217c42b837b0a8e 0x302c2da45c782fe))))) (q (q (q (q (w 0x2ee457b87fa8be3 0x1c0c2e383430692 0x203c42b85470b6a 0x20e40bf885f0162) (w 0x2e720bfc37b0452 0x8944b8422980aa 0xdee5e18702844b 0x5fc2b485650449)) (q (w 0x15602a83be82ff 0x922112c1b911e1 0x2c6123817f0162 0x11920bfc9ed11a9) (w 0x10ac1d6854b17ce 0x171e08082d88493 0x1f32478c6df16bd 0x132427c47ad8f5a))) (q (q (w 0x23d44d749718856 0x2776187837893af 0x275a4f3c6e116bd 0x13c1df49d7875a) (w 0x2bde01b81e893db 0x1a7e30e869f073d 0x2e7626e84750a0d 0x10fc162813112f9)) (q (w 0x304419d8c5892fb 0x2ee642b85650ad6 0x1dfa5e1c3470bd1 0x1d8442181ab1772) (w 0x2f5e25685de9773 0x2ee642b8bb913ed 0x2f9e42b860518b9 0x27da608c06b078d)))) (q (q (q (w 0x215c5dc880f17ce 0x7bc30a4bb99086 0xcd45bf4be78cd6 0x6e40d6880f0efe) (w 0x1d845dc85650ad6 0x1d8642b85af10b6 0x18725dcc5651799 0x15d208ac111022a)) (q (w 0x16143354c4987ce 0x1674128859898ab 0x31a644589ae98bb 0x19ba639c3af0c29) (w 0x2eb263ac34b068e 0x49c4344c778dbe 0x277263cc7610686 0x31443e68c530542))) (q (q (w 0x14ca4eec2bd0406 0x277442683ad0b02 0x49c15e82f303d6 0x1b7c38686970ec2) (w 0x31e442b85b50e06 0x276405a868e909b 0x4bc2d682f30886 0x203c426883908f2)) (q (w 0xaf43b085690ad6 0x216c3028c62816b 0xde41878bd688f3 0x5522b4c5650ad6) (w 0x2f1c3b0807b08f6 0xa8415287cd0e7e 0x216c34b86870ad2 0x215a2b4c479101e)))))) (q (q (q (q (q (w 0x1fec1a485690576 0x2d623c880f016a 0x2d215dc1010ec1 0x2de205ac8570b5e) (w 0x25d223cc605096a 0x1bc0a74569820a 0x210c05a8c58829f 0x2ee44fb40b590ae)) (q (w 0x215c05a885f1086 0x210e01a8190816b 0x1eb2426c8db06f1 0x2d42a388570ab6) (w 0x22b205ac85718b2 0x27da3d6c7031116 0x6cc112877f11a6 0x217c2da87ad0ff6))) (q (q (w 0x1d823d6c857016a 0x25c2469cc5717a2 0xcbc2ef89dd8922 0x15ac3d6880f18ae) (w 0x1c2c36c84c90aca 0x215c05a885f0b6a 0x16d458187028f5b 0x215c3d68c5890bf)) (q (w 0x27de03c8c6a8f5b 0x6cc3bf833b16fd 0x1f9405a85650ad6 0x15ae60a87ac8acb) (w 0x66c0c6849115e5 0x1dfc56084c1016a 0xd0c1bc830f0636 0x13d430682a10ad6)))) (q (q (q (w 0x1c3434b87ad0bc6 0xaec2da870b0db2 0x2d442b880f10b6 0x1a3c043894c8637) (w 0x311c03d8b8d024a 0x6cc0dd877f0e7e 0x13d405883db07aa 0xf563e68761016a)) (q (w 0x1f942b2831b0576 0x16bc63242bb901e 0x1eb442b87e50576 0xc6e08d86148577) (w 0xaee42b85b10575 0xde4150822507a9 0x215c2da870d0d2e 0xf7c41c40b5816a))) (q (q (w 0x2d2112c8570576 0x1fec15d883915d2 0x215c62c880f044a 0x1d8423b8150816b) (w 0x91c6078382844b 0xd0c42b8c590162 0x234c05a40b1816a 0x1d840808224816b)) (q (w 0x1c5a112c2bb1072 0x16d4112870d021a 0x2d442b87fb0162 0x1a3a058c85718b2) (w 0x4b40918c6f142a 0xaec41c8761044a 0x167a058c0b1061e 0x2c462c40b584ae))))) (q (q (q (q (w 0x862058cc0310ae 0x138c60f42259552 0xaee1978be2848f 0x1e143b88a290ee5) (w 0x1fb4123881487ab 0x19410f43db9012 0x15961b18a6e87bf 0xbaa2b5c161033d)) (q (w 0x167a347c5e90a56 0x91c3f54717854a 0x1cfe3ea87e90fbe 0xc7618e823b0d15) (w 0x3002345ca3d0fe9 0xf543f680f9057a 0x2c43eb8795102a 0xcbc302838c87ab))) (q (q (w 0x1dfe1508a448ec3 0x1d3c3b28c310ecd 0x219451487fe8f5b 0x1f9610585408f9b) (w 0x92a3fdc91b070d 0xbcc1a983590392 0x87a407c0b105e2 0x15a00fc01f004a)) (q (w 0xb3a012c09d00de 0x87a41cc1d1062a 0xd6c1c3485784a2 0x234e1a685ea90b7) (w 0x15a4a6c5790a49 0x2a043a84a15813a 0xbec2f54aa98e9e 0x1dc419a87ec9583)))) (q (q (q (w 0xd743ca836695d3 0xa5c3354bb98162 0xfb42ba4bd18536 0x1f7c316884697af) (w 0x180c5da4be39092 0x1fac54088009803 0x1e5454388129807 0xb7a543c0b10fae)) (q (w 0x300c4324c0f9382 0x30562dc84ca9807 0x212260fc35d14dd 0x7241774c318c0a) (w 0x17fc4044c478396 0x30c440a4c518c02 0x25a43f64c3198a2 0x118a629c5b70c02))) (q (q (w 0xd742fc4c578232 0x318e0f8853298b3 0x1fd44048a890fbd 0x1a2c3ad4c65908e) (w 0x1f5c2db8c588d17 0x2052635c7eb0faa 0x31aa637c753147a 0x31ae3f587d70c02)) (q (w 0xb9a63cc58d159d 0x8c10d4c7b8232 0x31f65d5861d004e 0x30c43dc89fb1029) (w 0x2c40c3838698ff 0x3206150859e830f 0xd5a63fcc7f0fd5 0x2c412543578162))))))) (q (q (q (q (q (q (w 0x225605888948497 0x245237ec0b10df9 0x2c419449158162 0x250605889408653) (w 0x24fa47fc0b111fd 0x2c44e1493f8162 0x256e058895a9387 0xd9a467c0b1119d)) (q (w 0x2c44f143678162 0x28be0588a2e93c7 0x2402519c0b11465 0x2c452049018162) (w 0x28960588a249483 0x3a4d1c0b11345 0x2c4402400f8162 0x269605889a4900b))) (q (q (w 0x247a418c0b11061 0x2c400a491f8162 0x660588018802b 0x2782395c0b10e55) (w 0x2c41c049e18162 0x2cce0588b328703 0x2072190c0b10641 0x2c44a5481d8162)) (q (w 0x2fce0588bf29297 0x2ad2458c0b11161 0x2c460e4ab58162 0xa36058828c983b) (w 0x24ba5d4c0b11751 0x15943f540b18162 0x30c31b45658fae 0xa5c2cf46378eaa)))) (q (q (q (w 0x2702497c5990b12 0xd8c2fd83870b1a 0x47c35b4c838c06 0x31be63787ec990b) (w 0x2122643c10d0d9d 0x1ba2345c7df0d16 0x4dc17a4c89801e 0x1dc451e87849917)) (q (w 0x323e46687f4991b 0x1b22648c2e30431 0x2f8426849ef93de 0x2f8e5f1880889a3) (w 0x17d2649c0190d6d 0xcac1ab4c958b42 0x6400a8c88992f 0xe3415783569913))) (q (q (w 0x71c16d4c99870e 0x7244f74c9b8396 0x5c0e5800d0026 0x2254458838293df) (w 0x326419188b0993b 0x3266300878d1182 0x327e00780190d65 0x8d2650c3eb0b31)) (q (w 0x22c2651cba903ba 0x32961c6838706a6 0xc8c51988b11031 0xdc41254819994a) (w 0x2ee65dc85f8994b 0x2ac182c305034d 0x15e44554ca7824a 0x32ae043803c9953))))) (q (q (q (q (w 0x324a5ddc55d1775 0x19ba649c00f002a 0x2db2656c311062a 0xdc44644caf8676) (w 0x194c0d34cb19202 0x2d761b88b5c9967 0x304a65ac3710bf5 0x343644c1386e2)) (q (w 0x2443644cb7802e 0x6340b0815f0496 0x290265bccb70322 0x7844954b5d96ba) (w 0x32ee0f08bba9973 0x2da577c36715dd 0x6440c983290556 0x2da65ec0870316))) (q (q (w 0x80c3294cbf8146 0x27264e483c69983 0x32da462c12b1189 0xe0265bc7910652) (w 0x58412549ef93de 0x6440c6808b1987 0x33042fe4cc58652 0x49c1b788a5034e)) (q (w 0x91c3de48a58b6e 0xd941254cc18fa2 0xdac4804cc786d6 0x332e3d687529993) (w 0x29a23e6c7cd0fd1 0x15a666c4e909e2 0x177a667c1fd0152 0x5400d4cd19876)))) (q (q (q (w 0x1782669c00f0032 0x15dc5344cd584c6 0xa360af828c99af 0x1d1c07881030da1) (w 0x336e21183c699b3 0x337627484f11859 0x324a66fc073199d 0x327a670c433086a)) (q (w 0xd4c1254c9f802a 0xca44fa824a86a7 0x1d4c554876493eb 0x6340b08c9c9553) (w 0x1ba264ec383055e 0x2a044234ce38192 0x2a243da4ce58fea 0x4c435a4ce7838e))) (q (q (w 0xdac17a8ce9826e 0x1f0c466890103f6 0x8046454ceb8f2a 0x32406581a29917) (w 0x7646638c8b0d6a 0xaf43ca892b104e 0x209e02c822a8197 0x532676c6051031)) (q (w 0xa32677c073024a 0x3324462428d823e 0x3f435a87950196 0xabc44a40cb81da) (w 0x28ba462c387071a 0x231419983231162 0xd641a948c58c0a 0x7f4039822a86a7)))))) (q (q (q (q (q (w 0x4c409b86da83fb 0x235c09886d09993 0x251c4808cc71916 0x1d2c3b287c3119a) (w 0x16142f447c3857a 0xa3600b828c99e3 0x331a50fccc7143d 0x33ce480892b03b2)) (q (w 0x33d65f289cd184d 0x32de0ff8205196d 0x92a67bc8c50fd9 0x33da494ccc71252) (w 0x16142cd4cf78f22 0x331c1948cd099f3 0x16842d482f706d6 0x27341b58b5a99a3))) (q (q (w 0x167a5adc8a90a7e 0x4c44154cfb84aa 0x7142a04cfd826e 0x33fe3888a24838b) (w 0x2ff615e8bfd127d 0x2542680c6530349 0x4944154d0383ba 0x10d43874d05823e)) (q (w 0x24845214d078866 0x188c5a64a438496 0x3426270870e8c47 0x5aa685c4e90e1d) (w 0x6dc3a04d0d89d2 0x29c60388a709a1f 0x344620483ab1679 0x92a689c5790495)))) (q (q (q (w 0x15b451a4d1592a2 0x280468a4d1785ae 0x8d413f890117be 0x32c416f4bdf8462) (w 0x345608f86c89963 0x346603c80730d6d 0x346e13583fb0af9 0x347607c894105bd)) (q (w 0x2f7a658cc9b1961 0x21f246cc1e111b2 0x308a479c6cf11e6 0x2f7e2f480610b0a) (w 0xb7c15f81d90495 0x347e4a08c2385b2 0x15c2538c2b114e1 0x12cc00c45718ade))) (q (q (w 0xa5459a4d218946 0x1dbc19a87d69a47 0x349e2c885fc9a4b 0x2b3a694cce70f29) (w 0x137c3874d2b8b16 0x13c46854d2d89aa 0x33e614c8cf89a17 0x3212468c8d10a7d)) (q (w 0xe7457c4c85824a 0x34be0da874095f3 0x34c60d386530bf9 0x34524f3c9e70e3d) (w 0x26041254d15824a 0x272e4e583969a67 0x34d609881370d6d 0x327664e81950319))))) (q (q (q (q (w 0x2cf61d68b3b1679 0x275a69bc78b0321 0xdac17b4d398992 0x1c3c2de89c49a77) (w 0x142428683f30f82 0xbca4e2c36309c6 0x58c0c541218242 0x2e7e1d48b9e9a7b)) (q (w 0x287c0ee82b10455 0x29405e4a1f80f6 0x181426488449a7f 0x35062e288111146) (w 0x15124abc2b512ad 0xdc44ae4d43877a 0x162c47c495d8b1a 0x351e15488309a8b))) (q (q (w 0x32f2129c2530639 0x1ec3c88d1501ee 0x47c09286b49a2b 0x352e3438b609a93) (w 0x20c2152c2a50d49 0x13c1de4d4d8502 0x28160348a04809f 0x17e46a7c79906ad)) (q (w 0x17dc20d88c89aa3 0x269c44a4d538b6e 0x1bf23b0c761070e 0xc8c48f49a78666) (w 0x20161ad88050716 0xd4a4acc9590291 0x32a45204d5583ca 0x290646483711202)))) (q (q (q (w 0x21a2654c28b0b25 0x28cc1c44d57821a 0x28cc2c68afe9ab3 0x163429f4aff9a9e) (w 0x35762ab87ba9ab7 0x340c45880b10459 0x357e28881c303c2 0x21126b0c1271445)) (q (w 0x13244474d639a72 0x35961a982ee911f 0x69c0cf84d71125 0x223e08b888e9acf) (w 0xba26b4c5771155 0x351c1c44a85950a 0x311e1ad8c469a8f 0x356e12580b11ab5))) (q (q (w 0x92c058858f0a7d 0x1e542dc85bb14d2 0x1e763ce824a9ad7 0x14826b6c1ab0ef5) (w 0x177a6b7c03b04b6 0x2e7a254c5b90952 0xda46524b9f83d6 0x23be1d688ee86d3)) (q (w 0x32b2652ccc70df9 0x344a6b8c1ed0c36 0x337453d4d738b76 0x15e4663879c94f7) (w 0x12f42ec479d8bbe 0x168401d44bd8aee 0xf9c375403b8bb2 0x17744ae83289aeb)))))))) (q (q (q (q (q (q (q (w 0x17746b985e09aef 0x81c69d4d738652 0x14f410583bc9a77 0x25426bcc5950a7e) (w 0x275266ac57919aa 0x275621284090b06 0x35ca491c923105d 0x32cc4b44d7b896a)) (q (w 0x2522659c36f024e 0x1a4c16740f781ee 0x25261db85408d27 0x2bc05482911a85) (w 0xff601a83fc9a87 0x1e6a04bc403012d 0x11d44e34d7d857a 0x26ae27889aa938f))) (q (q (w 0x28723bfc5570efd 0x15446304d7f8a92 0x290e4a08a4298c3 0x347a4f7c2e113dd) (w 0x15645024d1f9936 0x308e5618c22940b 0x245253dc24714f5 0x180c0c34d819936)) (q (w 0x33de67b87bc830f 0x329a675ca8119d5 0x15842b84ca78022 0x271630189c48ae3) (w 0x350a6afc55d1abd 0x169448e4d438512 0x34462128d10923b 0x35aa6c1c6011031)))) (q (q (q (w 0x80c65b4d6b8b42 0x32e0658cea996f 0x2c6a65ec00d1979 0xcec08382df0976) (w 0x329e1ec8ca699d7 0x320a075c0eb0519 0x49c68a428d89c6 0x1e76194879c9907)) (q (w 0x2fca668c1cd19a1 0xb9a464c8c918f2 0x1ac5c24c798686 0x3616206853c9a2b) (w 0x361e08b88771a29 0x23ca6c4cd750b39 0x2d6a479c349022e 0x169417b4b5b8406))) (q (q (w 0x342626b8d089b17 0x24a66638a171251 0x2a126c6c20b0731 0x363e0f885810a9a) (w 0x36460d981b90e8d 0x32d2491c923043d 0x364e3d88a431a16 0x349e27883711a4d)) (q (w 0xaf4411894719fd 0xeb43114cff8f62 0x365e2ac8d9583e2 0x17ea6cccd090a15) (w 0x29d432d4d9b8502 0x367e37d86829b3b 0xa6614e82990ce1 0x1f1a14ec9011845))))) (q (q (q (q (w 0x155c3c44da18aae 0x24b45cf85ec9b47 0x222c43984c9121a 0x92a5cfc3490e06) (w 0x177252ec90114ba 0xa3c67a4da58b42 0x25ee21f897a9b4f 0x7e26d4ccf11835)) (q (w 0x109c6d440418082 0xdd46ce845d078a 0x20e416781490622 0x19ec44586410d52) (w 0x87c32e865b0cc6 0x7e62ac82a100d6 0x115c4fa85ab15bd 0x329467e83a7020a))) (q (q (w 0x10cc28343758f62 0xe842268d090e1e 0x22c25485250322 0x73c1ba8579067a) (w 0x1e04123886303f2 0x12b40da81ab0e82 0x215428881b9108a 0x327a0fcc7fd1052)) (q (w 0x1f3a32ec4a5096e 0x6e43ef41f983f2 0x1d8c0fc87e68cf7 0x20e6079898c83f3) (w 0x15924c6c35d1aa5 0x1cea2b2c4c10992 0x20163d181a9100a 0x35e45728d6f14bd)))) (q (q (q (w 0x144411e85790116 0x2de625d8b7894bf 0x1bf26b7caff112d 0x16ec5264d9d86a6) (w 0x12ec19a85dd0712 0x6dc0d6878106b6 0xdc22c4da98ec6 0x14fa6d5c3a712ca)) (q (w 0x20ac37e820b14be 0x144425d8dab19fa 0x16ac57e4a5f9072 0x82c6c582f70bbe) (w 0x297c2b48cfd1056 0x12ec19a847d1072 0x1d040d6878106b6 0x13d46d48601036e))) (q (q (w 0x7e4408876308b6 0xab44184a5f8ffa 0x20744224afd8712 0x1c3a6d4c7b11022) (w 0x16e46cc8545081a 0x17742bb8207050a 0xcd423c8d730712 0x36a43a081a90f02)) (q (w 0x181425687b106b6 0x1ff42888811108a 0x7e60fc876314be 0x221a52fc5b10fa9) (w 0x1f5a39bc5b70e6e 0x16c43b74da98b62 0x36b603581489b57 0x1e726d7c58b0bf9)))))) (q (q (q (q (q (w 0x7241794db18b4a 0x16c43f54db38396 0x36de0dc8da89b6b 0xe7a6dcc55b0b69) (w 0x7246c64dbb87d2 0x114408285ab05ee 0x11f4417839d08b2 0x51425d897f0ab6)) (q (w 0x1aa427a845b021a 0x36dc1ad8db90e16 0x1594230414583f2 0x190c0a28dac9b1b) (w 0x5160fc8db90e1a 0x7e40a281ad1b55 0x7e452f81f91622 0x82c6d882f2828b))) (q (q (w 0x36c6103824a9b57 0x5146dbc5b10e9d 0x16c40fc414583f2 0x36fe6dc8b109b7b) (w 0x6440828dab0dd1 0x8f44bf833d0116 0x12b4652872f0ede 0x1f5c3ef81b50356)) (q (w 0x5140868db31b7a 0x37066d98ca49b7b 0x370e04381050321 0x36b25a1cb430a0d) (w 0x36fc38686431b7a 0x36ac3594dbd83f2 0xcf40458191020a 0x1e24652897f047a)))) (q (q (q (w 0x307405c4ca5895a 0x62c60ec1630326 0x524043810500b2 0x1db4652810d1646) (w 0x6d40d584ad0e5a 0x5146de87bf0f8e 0x7e46df870d0c86 0x69a652c1f914be)) (q (w 0x36f62708dab814a 0x2940d3840f0179 0x15dc1d085249b8b 0x20c41038d8a9b8f) (w 0x1f7a418c3890bba 0x7e40a28dc98b62 0x20c40e48d8a828b 0x350c6b348318bba))) (q (q (w 0xcd45198d3b0b52 0x116c086835b1062 0x20c63c68605095a 0x190c58885b11b5a) (w 0x7e40a28dbf0e1a 0x35341c64145994a 0x51452f4ca5870e 0x5160fc8db703f2)) (q (w 0x1c3a0fccbf910c5 0x20426a6c4a5096e 0xa041254dcb8372 0x37366e588448503) (w 0x14fc4548d3b1399 0x80c2ee8da50b4a 0x91c2888b5a9b9f 0x2341558ada9ba3))))) (q (q (q (q (w 0x10d40d587810652 0x6d43a08dd11a12 0x374625687b11b9e 0x2b96572840d0a89) (w 0x1ab26e8c2471ba1 0x4dc28886ad8406 0x204422d8dd11ba7 0x33443564dd18aba)) (q (w 0x37561018009020a 0x13fc2d487871af1 0x331c49482f71b7a 0x37544158a7100e2) (w 0x12b43d8820312fe 0x6ac3c0497f8bfe 0x6d43a0845b12fe 0x33d24bfc45b1ba6))) (q (q (w 0x25fc4084c3d987a 0x32f60828cbc92ff 0x1ff46e8855d12fd 0x8aa4bfc1451b9a) (w 0x11f422a802f152a 0x16ac16188b117ea 0x28e4177813119fa 0x1ec410188c706b6)) (q (w 0x1ec46764a9588b6 0x5144bf87fd152a 0x129425b8cd292ff 0x35e62bb888697eb) (w 0x36f66d485b10cf5 0x374628881e312c9 0x374e09b81310dd2 0x32f26decdbd12fd)))) (q (q (q (w 0x4dc09886b515d6 0x32f66d38c2695d7 0x67c1fd818108ad 0x30e4454829112b6) (w 0x34ec2d485ab10f6 0x80c19e8329198e 0x6ac3b74181895a 0x1e346e781811153)) (q (w 0x2d6a4adc247095a 0x1cbc3c3895b09fe 0x374c67a837f036a 0x2f9420b8511048e) (w 0x1c2c5b2437f984e 0x16c422d837e89ff 0x36f40a2897f1b52 0x256e0438c1c86ff))) (q (q (w 0x307618983190cdd 0xdfa67ac4cd0901 0x360a1bfc1450aba 0x1b144864d83988e) (w 0x2f9461383a90afe 0x16c43ef85650fd6 0x311c6c188c506e6 0x5164bf814506fe)) (q (w 0x16dc2ff84e31191 0x12740ad848086ff 0x191c34c86731836 0x33e42cf8cad084e) (w 0xc441bb85df0ada 0x56e2e2830f062a 0x5164bf814514bd 0x2b82188c1371a75))))))) (q (q (q (q (q (q (w 0x36da18ac30f06ee 0x5160a28763028a 0xbac63d8bdf1709 0x1a1c321888b075e) (w 0x2d9438687031702 0xd2408b82e10722 0x14a42d887d706ef 0x12b41bf44818422)) (q (w 0x1e340dc87df093b 0x12042d887d70fd6 0x2409f4481828a 0x220404c81a70016) (w 0x28c3c380b7086a 0x2bf419a83331466 0x12b430282b50f1a 0x15946c687de8acb))) (q (q (w 0x19c3978bef0686 0x190c4398b8500b2 0xb8422d870d0e06 0x16c42408373022e) (w 0x1ba2240cb65028a 0x34543dd456581e6 0x36fc38686430b62 0x25aa240c1450902)) (q (w 0x3cc415464781e6 0x150c0ff820513ea 0xea42888d031ba2 0x12b42f484630afe) (w 0x1c8c2ae87810f62 0xd2434286871232 0x45c2408b610356 0x1a662408811028a)))) (q (q (q (w 0x22ca362c1b91089 0x1a646e64723822e 0xdfc43146998902 0x232625687878f62) (w 0x25ae24086990d8a 0x25544bfc4bb1aed 0x202440a85b70f2a 0x1a64464896b1146)) (q (w 0x1c8a34cc4810b8a 0x1ec446248c98992 0xa4c66181a492d7 0x23421b8411081e) (w 0x225452fc0b7017a 0x20ac1028a71013a 0x12ec6e18647056a 0x6dc3c08741066a))) (q (q (w 0x45c0a48059035a 0x2b864b588450f62 0x211457088c90c79 0x6b4422496b92d6) (w 0x35bc3c084ad15c3 0x1ec44b588630a6e 0x1a660a284810d32 0x1f3c34286411a29)) (q (w 0x12b45b0878692d7 0x2044362811712d6 0x1b1634c8481028a 0xc8c3c081a91499) (w 0xd0c652838b066a 0x12b4302896b17da 0x354c6a6496b8f62 0x2fe445188631ade))))) (q (q (q (q (w 0x21d44398bed0686 0xdcc08b85c50c7a 0x25ac4228d150f62 0x51434c84810f9e) (w 0x21cc5fc41458d8a 0x1a662158c808903 0x46c174804308c9 0x1d3c2d887628d8b)) (q (w 0x239a0a2c14512d7 0x1512473cb6115ea 0x541de4af58b1e 0x309e61e877097bf) (w 0x15746e88cfd0301 0x2d6a0c0c7fd0f62 0x14445f286ad00a6 0x15542cc4b5b8aba))) (q (q (w 0x309c2d88180987b 0x105c5ef41818bba 0x2c41d085410a7e 0x168c2dd85b908ae) (w 0x6045efc55d0a22 0x178c288855d19aa 0x2af43904181895a 0x222c48d85a10b4a)) (q (w 0x316c5f2472190e6 0x36c07181809237 0x1e020c0c45b028a 0x16c44224abd8b62) (w 0x2af20c0c181184f 0x8f41ba4c4781c6 0x16c43fe87b11af6 0xdd60a284ad188e)))) (q (q (q (w 0xf8400a80190729 0x237262dc3a70742 0x232c2b481eb1992 0xa8425d847d133e) (w 0x1f1c42280db1b42 0x1c3433280e30ef6 0x1fd442288091b7e 0x51422d818106ea)) (q (w 0xdd62d88dca8303 0xcf46e041818302 0x1c8445985dd021a 0x335623e8452995b) (w 0x108c281899b078d 0xe4e1c9845e9aef 0x35ee26b8c5b08b1 0x2d6c35683b709fa))) (q (q (w 0x116c288855d17ca 0x1ff406d84ad0bc6 0x178c30581450b62 0x4dc02b4d838302) (w 0x2041db80ab0416 0x2440458c5b072a 0x16e40c8864708ae 0x1e7419489f50b46)) (q (w 0x115c1d3839480af 0x28842d582c5026e 0x35ea02bc05715be 0x20602b84fd09c2) (w 0x1e043d884ad01b6 0x360c2d887fd01c6 0x5140c085e30c16 0x21b41a98afc8157)))))) (q (q (q (q (q (w 0x115c19a81911876 0x2de40c0c5dd0b46 0x1ec43c083350976 0x38c06d85b10ffa) (w 0x28e2162c0ab028a 0x1a6c1cf479d993a 0x50e0a181449473 0x1564417847d1335)) (q (w 0x22cc350899b80d6 0x12ec54a87cf0286 0x1ff43c08d41108a 0xdcc16286050b62) (w 0x36c22d80e30156 0x22a43eb40ab828a 0x130448d41438156 0x2d94381887316b6))) (q (q (w 0x267a162c5e308b6 0x13043328cad03d6 0x15c150870d0e06 0xb143dd8dbf1aba) (w 0x1f543c6814501b6 0x2ac25687e70fae 0x2ac3eb867b0286 0x1dbc162808080af)) (q (w 0x36c30584ad0356 0x1f543c685e3028a 0x15c05587e70fae 0x1f7c3c68cec80af) (w 0x10f46444081835a 0xe74219843508ae 0x108c0d48c110e5e 0x12b430284c10a16)))) (q (q (q (w 0x50c41884608287 0x6b43ef41438f76 0x21cc3548143058b 0x36fc6ae87030e16) (w 0x1f540a280db0102 0x20605580570fce 0x1e3406d82030f39 0x11e20a1c4bb066a)) (q (w 0x12ec19a86050302 0x11e610387208303 0x1aa40c0899b0fbd 0x50c3dd8dbf0e16) (w 0x116c040876f0976 0x1f543c6814501b6 0x15e02b80ab0fce 0x12ec2dc843d1285))) (q (q (w 0x163c62f8b4c8103 0x28c05d808d0e1e 0x157468189f50556 0x341c25d87b10a22) (w 0x1a1448c84c10102 0x6d43a0878116c2 0x33140ff8845022e 0x1e0425d81b50e82)) (q (w 0x1a1448c84610f62 0x24645fc811716c2 0x16c44088b610d0a 0x7bc6b840ab822e) (w 0x19841668147042e 0x2d841508683156e 0x16c442a88110f9e 0xe4408b80db0156))))) (q (q (q (q (w 0x37c07280e305c2 0x37e5f787028157 0x1a072c34916ca 0x3943eb400783de) (w 0x15c0a280ab0fce 0xae0e8802a8157 0x45c2f1862103f1 0x181465241438992)) (q (w 0x33120fcc3350303 0x6dc3a08383055a 0x211419a81430686 0x1e043d884bb03f2) (w 0x15c05580db0b62 0x2fba0a1c14501c6 0x2d943818d470686 0x19ee25686050f1a))) (q (q (w 0x30f42b68bdf0bb1 0x13042f2850b0846 0xccc06f84ad08b6 0x1c2437d87230cf6) (w 0x36c3028b650e06 0x2d94464870281bf 0x1cba06fc0df0fbe 0xc8c517891f0352)) (q (w 0x7e43b78ca50666 0x7e63c68605095a 0x21cc1b981171b19 0x19ec0fc87de8cf7) (w 0x1f9c06f8dbf0e06 0x51402b80ab0286 0x2ae2ac8c1080af 0x1b4a06fc35f15f9)))) (q (q (q (w 0x91c3bd41438902 0x16c43c341f98f0a 0x7e43b8467b8976 0xb841c8802a83f3) (w 0x1a0e2d888628057 0x15c55e867b184d 0x25fa071c14501c6 0x15c341467b8b6e)) (q (w 0x28c1b882928d07 0x33142c681ff0556 0x311c29b83748527 0x38e341814501c6) (w 0x15c3f5849d0589 0x3222162c0e30f1a 0xa4c3974375896e 0x1aa44cd81bb0f76))) (q (q (w 0x12743ef8b650e16 0x14dc3eb84bb0f1a 0x116c162876f0fce 0x15c3f5814501b6) (w 0x12941ba405781c6 0xb16180833e828b 0x1182180c2550dd5 0x195c473433f899a)) (q (w 0x15cc62a43758cd6 0x2f44213859f0b3a 0x15c4b545738d62 0x195e1a6857280af) (w 0x3202341c4bb0525 0x1764287856d0846 0x6bc58387408d0b 0x3fc077882b08f6)))))))))) (q (q (q (q (q (q (w 0x309c07d8abd0b62 0x11ec51d472180ae 0x35cc1b58d8a8f0f 0x106c279479d8bba) (w 0x67c0d3854502c6 0xca46638d4311d6 0x1e76668879d067a 0x1c8402b8787184d)) (q (w 0x288c5198ca48e43 0xedc62d47878c0a 0x2042410c5b91042 0x12b42d887b10f0e) (w 0x1e1c2d887108f0f 0x1c8602b872101fe 0x1c423c3c47b02a1 0x26fc3c385b11616))) (q (q (w 0x1c8602b847b0e42 0x20c615180690439 0x2722390c721184d 0xe740aa805900de) (w 0x1c2c35488dd1796 0x11ec3f3855516ca 0x3bc07f86e90416 0xe9c37448a980ae)) (q (w 0x11ec4df88e1087e 0x23842d58afb00ae 0x1f7c02b847b1152 0x1c8602b81270e42) (w 0x2e22454ccbd05dd 0x27405c48c981fe 0x556039815491bb 0x371c65384390a0d)))) (q (q (q (w 0x222c45684c10a22 0x1a4c34881cf160e 0x5543e782a106f2 0x20ac3c08349062e) (w 0x3ec2d888630ffa 0x12b406d80ef01fe 0x11ec390815108f6 0x27c05b415580ae)) (q (w 0x143c3d08d088d23 0x16c440886051762 0x55402b847b095a 0x1a4e3c98c5a82ab) (w 0x11ec58381af0e5d 0x3bc07f86e9115e 0x1e84440472180ae 0x1f5c3028bb10a1e))) (q (q (w 0x15c23d84ad0e42 0x15c23d815102aa 0x4942d8882a82ab 0x20aa390c0ef01fe) (w 0x10fc4df85b1074e 0x15c23d872111c2 0x1c860aa8057024a 0x47c09288c90dd1)) (q (w 0x15c0aa872108f6 0x1c8608d8a6a82ab 0x5560aa8c270fbd 0xf841cc83951795) (w 0x232600780191103 0x69a473cd3b0495 0x350c689491b89fa 0x362c1618d670bbe))))) (q (q (q (q (w 0x239a4b5c51105ee 0x17742bc85a50b76 0x10f422848e78bc2 0x353c6a9497f894a) (w 0x342c6a68d78933f 0x23a40d349c989e2 0x23a60518dc5033e 0x1492511cd550709)) (q (w 0x19c3a0444f889e 0x29ae08089fa9477 0x7341f0843d0b59 0x42c22b4a958396) (w 0x6400780150732 0x2af62bb8c5b07c2 0x2bee2db837117e5 0x115a585c4bb16f5))) (q (q (w 0x30b257bc52515ee 0x2dd25adc4a5096e 0xcbc16b436186c2 0x1ad25b0c1c70396) (w 0x303a5bcccc71916 0x16c45f14b7b8202 0x353c6a985c516b6 0x2e2640488490f46)) (q (w 0x2ec426a872b1191 0x2f342bb84ad08f6 0x1ddc0f886228e57 0x1eec6358d6f0fc2) (w 0x17142d88ccb0f1a 0x155426a83730bc6 0x14dc5e6872b157a 0xb12464c4ad0c5a)))) (q (q (q (w 0x10f43ba8899174a 0xb1623d84ad0136 0xf74348c06f0d21 0x2e9623d87928eeb) (w 0x1e321b0c59106c1 0x18b41b08a330b62 0x15121b0c4ad0136 0x2f462c78209076e)) (q (w 0x1eb25f1c32f1b69 0x2fce2f185c50b62 0x17ec2bf8b970a59 0x35bc1ab87e10eee) (w 0x18b439b85b10f1a 0x2e5c2d88c6a972f 0x155431685e306e6 0x1cac55e84d517e6))) (q (q (w 0x12b45e685370c5a 0x7842d282d68e57 0x42a5cbc32f117e 0x1a441ca4bf38192) (w 0x28cc1fe80ef055a 0x3084585845316a6 0x16e421e897f0bba 0x143c3d084390e1e)) (q (w 0x1ec4256847b174a 0x25fe25d877a8d23 0x303e5e684df19ad 0x316c55e88171795) (w 0xf841cc4817895a 0x168c25e80151843 0x205c5e588390ad2 0x1f2225ec4ad18b6)))))) (q (q (q (q (w 0x52240bc5590a96 0x137c6954c2781b6 0x1df40d6875c89bf 0x1d2c0d6876a988f) (w 0x317e1978b1098ab 0x32b605d82690051 0xa265ec2950179 0x17ea053c91f014e)) (q (w 0xccc51983570b22 0xc8c0538a3299af 0x333465a40a78666 0x6c43924d138b22) (w 0x6dc5534d2b8e8e 0x1efa6a0cd2b035a 0x2f8c40a4c5f98be 0x349615d8d2497c7))) (q (q (w 0x300e40a88b71805 0xcbc3c68cd71911 0x29a4689890099af 0x10da689c7950fae) (w 0x247c05180290f82 0x1e343978d4f1466 0x15dc39b8323065e 0x10ac1b647c1910e)) (q (w 0x1e546668afb0bf6 0x34940b681b10f82 0x221c2b685770b62 0x155c2da87090df6) (w 0x13c4644436d97c6 0x16c4689832f19ae 0x26523e0c4b7094a 0x28c053835f081e)))) (q (q (q (w 0x6b40d887670e8a 0x1e1426583231466 0x12dc3e088150f72 0x317c1b684bb094a) (w 0x225c6a9865c814f 0x1e243df87d31a9e 0x15fc602859a86db 0x2bca265c3630bf6)) (q (w 0x15b426584910982 0x1bec2db85dd1156 0x16d438587090db2 0xdb6053836d0aae) (w 0x1e543eb8ccd1481 0x22ac2bb85b106da 0x278c3a2436d814e 0x1ee45358767036e))) (w 0xdb440a85b10fd6 0xa7814e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32039854985043496312889349),(2,1148524018187550862),(3,1338775222962880103470760982626308),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,10920940892388331790341),(18,7305658334849832984711),(20,62871669684270893469147278),(21,421967749017621098016838501415330152333316),(24,8154397711225463095432),(28,7342691439533838475398),(29,633901773380113484906470146216),(32,10847144912193109417993),(39,117661570228367),(42,126457663250599),(43,1139537711398584407),(64,139103120875677),(65,99517144965267),(75,130302598054029),(77,1148557008301686972),(83,633901772937103345080282652736),(85,1477224662806372377),(88,1040433780048076967),(90,13577272056596035665965),(99,1878015339741216787),(101,626464762345765013571574636608),(107,116010960257179),(111,633901772789642016569775374481),(113,76473081297118850762317849),(114,4686017978110256275481),(116,1004420927289540672),(117,999920074092650643),(123,8117414155484079988869),(138,15089828501747556081668),(144,824256599484997779),(161,1589840493960421398),(162,1139532215585505332),(167,972861642084851847),(170,9372085527155850346583),(173,172796459857308192477362131881788295147830325937184410144163987474),(191,4685968444013859758102),(192,9335065932172424085666),(195,77077322904563873509294228),(203,8228238735114278961292),(224,1657385142991986736),(225,106115422920873),(226,8560329705974331129990),(235,119305065381912),(239,1008912431551160473),(244,810742502202318980),(251,10847144907794660253702),(252,9334755132114578358300),(254,6494042136800291659911),(262,819750800968704134),(263,1035923583082487942),(274,6004063715210746853849495322828836),(276,972895731106242695),(285,1806001728584532012),(288,10920940892388331913241),(291,140204712927415),(292,103375259105087242145292313),(293,102266259734690),(297,307041168638452088749129244700),(307,8560239617486827618436),(310,990907379897245829),(313,210015244132399),(314,1148557009039663292),(315,170427993677839),(316,756688860037414952),(318,128452426897000134244352014),(320,860289795288826018),(321,8301971695703124467847),(326,9408879932813805527164),(329,5172640916414637771860323081552017),(332,1842030526073356337),(334,9334867748498441519252),(338,4685936913316963295240),(349,1139514621720789020),(354,77078356066364232488550553),(356,837769598330101906),(374,1071984270166646959),(382,1878035133500973082),(384,37480722203628425615786021),(386,8191336239217782177934),(388,124258908332187),(389,84122707066889),(390,9224227824150620029075),(392,1040432131183337607),(394,911200342696493393573826797629),(397,119989097627488584571437060),(398,307041168638452088749129302044),(400,1153027618351849617),(404,1139514621251829917),(415,1540300897656692758),(425,869299743725289634),(427,1148524020670759074),(432,77380661434348273728495737),(435,1148522920622260386),(436,140200551743650),(442,421971238626584764285693058253747426525224),(443,2576165631984087632273910951780372),(445,1697914241036107814),(447,9408979015306290364578),(448,1148557006153900194),(455,80273342496835),(456,1491011),(457,188022797295683),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(461,124804368744580),(463,178125984538628),(472,1540287703248461831),(477,126458200178887),(478,117661570228358),(479,126457663250566),(486,15053020595190753755202),(488,923326993851793540),(490,475415222032776995981106774044),(491,932334193106534532),(493,9334917261701163778102),(494,986377388634980484),(495,89464347790445215033270289),(496,119860593524899),(503,129661279064764051601522700),(510,108313439338637),(516,227057674674255),(517,1724939137671037008),(551,71334962280983321915048100),(572,1022614341068124942048802095191),(576,1860056471602651158),(581,1153051809688305837),(587,702630269400391773),(590,1148557008704381090),(596,1139540462795194525),(600,9445872500154570481852),(606,633901772974222062692798464152),(610,119688342092277903713206338),(616,17614218290707897049534109230584750124),(623,1148557008704381135),(639,3506297),(667,140204712665245),(690,6641535013599545688116),(691,100616454529047),(692,120960775856261),(693,855786744074911886),(696,37782953658532082238308398),(697,65804250032556289873488973753290801193),(698,1639378441399271468),(702,138554371571884),(708,13503584176538181550126),(713,131407076245678),(714,139654017433774),(736,1017933926738911410),(737,1144052860663316666),(739,103366241173657),(759,9482774996051469942962),(760,38387859353261304466300969),(775,1751936540138848260),(776,999903581418209427),(777,1769950938648330244),(778,1787965337157812228),(779,1153027620096827559),(780,1751958533056086060),(781,1823994134176776196),(782,1842008532686258180),(783,7748447747163028619411),(784,188574767759422),(785,31435871731111196889497625),(786,391851654179504150),(787,3547445),(788,227052842434582),(790,1148557007965921461),(791,3514641),(792,1769972931565568044),(793,13208337187766832390185),(794,3186967),(795,1992356458997481521156),(797,3350807),(800,3514649),(801,3547417),(803,120958896808083),(804,3547421),(807,3350817),(808,421971238626495623837783320726126714732548),(809,16040902799),(811,539068416266701126643621672986958579032105),(814,1139532215585407016),(815,3449129),(816,3481897),(818,3547433),(819,14352044320389790793794),(820,14499618272979467206722),(821,1783483730447679532),(822,14794766178158820032578),(823,1819512527466643500),(824,1842030525603495980),(825,14942340130748496445506),(829,9445881522747994292381),(831,869299194304995473),(832,2548009),(833,631425893116791524955671134353),(834,61149680729437891025357732533156454441),(835,3547447),(836,3219821),(837,8264708851355110244376),(838,3350847),(839,945879886450987568304639893526),(840,9445872500153026551928),(841,9445746396616359346373),(842,2695489),(843,3547457),(844,13577290084191100739625),(846,3219781),(847,2804215883863232135172),(850,4685936913315822444552),(851,3481929),(852,3514697),(854,70126220951341721758015622),(855,80273342496875),(856,14610298737421724516418),(857,756685010740740136),(858,864771401797632064),(859,1134987379439861884),(860,1143994578694602878),(861,963850593599782998),(862,207264250781766),(864,3449175),(866,12618969113984703586311),(868,819735405523927094),(870,1035908187637710950),(871,188023401275414),(872,684627416702812184),(874,31435650401719606072344584),(876,3514721),(877,1008886589873487968),(879,3383655),(880,3449191),(881,4685941425712683999270),(884,810728206269186100),(885,37480722203628425615786028),(888,657604719426961424),(893,3481969),(894,1040435979809554582),(896,59378191638545),(898,3449209),(899,118209782243481),(903,119860593524856),(904,824242854582845560),(906,3416445),(907,13577290084189959888913),(909,99517748977797),(910,210560637919254),(912,1396163716931985415),(913,1860038328989442073),(916,138003474841748),(917,633902378470181057834081263703),(922,11806488200064943972400),(923,1153061709319733421),(927,6641395388264651079732),(932,4685909891719199383574),(938,548888),(939,99517144924307),(944,77380587521253595862704290),(948,4685909891719199383577),(954,4442283510990026319052137879928964),(955,1035926876180766772),(959,1657391190507003945),(963,123705327009940),(965,16913375373),(967,9445872500152691007636),(969,1153045214430691535),(971,1035926878865449012),(972,140204712665261),(973,99517749076101),(974,23386858736338801406570456349989702491608773214356),(976,1153060607324987597),(978,1148557009173881015),(980,572014334193418278),(982,7121127828872801714200),(983,188026622558295),(985,103370168164048803864518743),(987,10921089541962360733732),(993,55315034729915877442945048),(998,76169447754543311553478708),(1005,950367834143244420),(1010,8560329705973257527431),(1015,549710667370013849059780083844),(1016,66498889887485050399801476),(1021,14094465499934193868894),(1026,633901772937215966405370028057),(1031,869295345343234198),(1035,15436415081),(1036,9445872482560169549986),(1038,9335065917328345809041),(1040,7748506942123434968247378591604798),(1041,100617461899397),(1042,860283745827127432),(1043,792726454291169289),(1045,80273342496888),(1047,1477237858892283912),(1048,1333122667058085905),(1052,139102717714579),(1057,8117454704923425013893),(1062,4464580475937247166512),(1067,89464532510089730620424200),(1069,140750441906359),(1071,544992736429457495),(1075,188023401332823),(1076,104465887043734),(1077,65591494578024475215929478),(1078,108313439240333),(1079,869294245831483545),(1080,9408812373322977894598),(1081,3383639),(1082,3383607),(1083,154485544902678),(1084,1396185707164590121),(1085,1071984270166614182),(1086,210015244574782),(1087,950367835888459945),(1088,5132006768635978128673174952394884),(1089,138003475005588),(1090,1139538264241643693),(1091,1153061709319864540),(1092,17114521753),(1093,3383679),(1094,84122774044758),(1095,4685909891718998056985),(1096,3121521),(1097,981885336094474395),(1098,106115691282594),(1100,1013430876531761305),(1101,66497598484775708381413400),(1102,9408979012007419617453),(1103,7969804170247281492020),(1104,13577348634285194215472),(1105,1157494381789249600),(1106,9408979010355669049497),(1107,140200014921878),(1108,9371986421575635509414),(1109,1153061709319864508),(1110,1720444882952658999),(1111,84122639171612),(1112,869296994543542434),(1113,227055460081686),(1114,84122639728692),(1115,1143998427991883828),(1116,8560329705974398574767),(1117,262470492037476332793191841836),(1118,12617949331),(1119,9445872513898734166197),(1120,140754602696880),(1121,120960708944025),(1122,1139534413736255650),(1123,106115154387079),(1124,631425892895597246300537430103),(1125,1139529467074683028),(1126,103366375415956),(1127,105015844151461),(1128,911193995134991197654200680496),(1129,1720444882952609847),(1130,1720444884026662999),(1131,855784546259771542),(1132,1139538261221646472),(1133,21542936680),(1134,936828446482432135),(1135,1139534415481462938),(1136,1139534415280095380),(1137,118761349873797),(1138,120960776290509),(1139,633901773195591983381861384342),(1140,5152286701149666042906178862850184),(1141,76775054650753708889129102),(1142,139102718148813),(1143,38387195238940657437827113),(1144,1860047126223708247),(1145,4685936913316963606553),(1146,210562785665094),(1147,3449161),(1148,1153061709319880926),(1149,122058542530583),(1150,32039854985043497856811012),(1151,1135034664614461636),(1152,1139514621721690274),(1153,9482765972356721836180),(1154,13614165527149926465544),(1155,89464347885020807342129157),(1156,1148548761762906291),(1157,100617461989524),(1158,1540300898059345990),(1159,139102919516317),(1160,103366241173677),(1161,139103322169540),(1162,824258248483979412),(1163,1126024165750956215),(1164,3514711),(1165,9482639883112631419022),(1166,14094442976435948740702),(1167,869296994543485073),(1168,1148555905367113890),(1169,31435650284601823887392776),(1170,31435023104310517017395208),(1171,57430728741758966143418408),(1172,67102135271651103778979985),(1173,103366375415972),(1174,207262103035942),(1175,7464832944337719897384996607475753),(1176,1477234008789426184),(1177,1477234008789426201),(1178,990895284665163916),(1179,103366375415981),(1180,1477237858892300356),(1181,1148555359906676799),(1182,12101532525202183102489),(1183,869298644079460514),(1184,851279847053607069),(1185,9224371956933029675165),(1186,1148538865957093533),(1187,99517749108884),(1188,8560329705973861367943),(1189,76473782453559083740340386),(1190,1139534963693428900),(1191,92368640614409),(1192,1139538264241578148),(1193,864776896872185881),(1194,105563586043929),(1195,869298094457823377),(1196,257506036793989630105254789128),(1197,68007870329103000978653317),(1198,1153061709319823535),(1199,1396220891536605206),(1200,122060287959190),(1201,756690505815097369),(1202,127558516768901),(1203,227059285286982),(1204,1148555359906676919),(1205,2821358725910158816003838539914600909563461782),(1206,117661570228391),(1207,7674638263315883761806),(1208,1585336894333091927),(1209,120960373129349),(1210,120960775782533),(1211,9371909852130196578344),(1212,137454121574547),(1213,801727055402270867),(1214,12282208403),(1215,1139533865858891804),(1216,140203706269883),(1217,864790091011620889),(1218,67707446749697457930748040),(1219,7674552683927042113669),(1220,84122572750871),(1221,8265069183311872639112),(1222,9445881522746383933623),(1223,990912327162503316),(1224,855770250930708622),(1225,122055791108238),(1227,76169411045732989051043988),(1228,99517748904069),(1229,6653185013634163719314519257063449),(1230,118761685811348),(1231,9445881522746383933602),(1232,1333091880732508185),(1233,9445602264933125603473),(1234,9445881489759759777937),(1235,76473081355686543485231254),(1236,1477237857079926792),(1237,140201625510042),(1238,936845491261546632),(1239,210015244574814),(1240,38387453524886736060530736),(1241,1724939137402593318),(1242,8117414164280441471121),(1243,9408915964908889538722),(1244,8302007728900404797638),(1245,1013430327178879174),(1246,968374535333118072),(1247,1139534415279980692),(1248,869298644079460476),(1249,869298643609600157),(1250,1148541614534697080),(1251,139103322169477),(1252,1153061709319757944),(1253,7342628397935618048132),(1254,139654017376430),(1255,8117414164280978415764),(1256,1139534415212748953),(1257,14647012062339038109700),(1258,572014333119815728),(1259,69825901346903),(1260,972877037260972165),(1261,1071983720075149383),(1262,1585388573392904279),(1263,1153027619761307823),(1264,1153027619626958993),(1265,1153027620096721041),(1266,1040435979809603759),(1267,1724939137402593367),(1268,1720444883154198590),(1269,9224227824150620029085),(1270,126457663250575),(1271,140204712665271),(1272,123709958054038),(1273,103366240837765),(1274,76472675441738631538253972),(1275,761194658957279365),(1276,1044962122310688903),(1277,9445872482560035274900),(1278,972892981387763865),(1279,77681158625073231324913800),(1280,124807187701924),(1281,1477288986652835848),(1282,180324470693905),(1283,124806717800596),(1284,118210654806169),(1285,9445881521095975510191),(1286,139103322169492),(1287,12101532530699741241361),(1288,1040432131183132807),(1289,13208364209916567281702),(1290,7305658333200229924999),(1291,999903582626168977),(1292,131403921899695),(1293,100617462079638),(1294,13577375654783514107952),(1295,6752269530585059500177),(1296,122058073038998),(1297,633883637721711136570246209698),(1298,9408663735841026490518),(1299,9445872497403912102053),(1300,1148524020133961878),(1301,138552827387990),(1302,792725353370058887),(1303,1153027619291496610),(1304,104465887043719),(1305,1139516821281816738),(1306,1139540462862303411),(1307,972892978166177925),(1308,213310356627460),(1309,79172890468361),(1310,140200014946457),(1311,138004548583588),(1313,9408654724793481052317),(1314,202317321011248),(1315,968373435821629468),(1316,968371786755506323),(1317,118209647976595),(1318,869296994543140880),(1319,1396149973036507157),(1320,1396149973036507155),(1321,106115154460822),(1322,118210453495989),(1323,9445872497403912167572),(1324,106115690905654),(1325,9408843898520101027960),(1326,77380587498728999716487330),(1327,37222237975609222022433135417197969544),(1328,140204712845505),(1329,1139529467074879645),(1330,9445881522746316783736),(1331,122609976574072),(1332,981897982156210240),(1333,9445872482560035274905),(1334,9408965499558397796542),(1335,1148557008100139198),(1336,779215654804922503),(1337,202317321011280),(1338,227057674731582),(1339,1153027620096835647),(1340,118207634505848),(1341,9445881522746182525024),(1342,9298127387684947132540),(1343,869298644079050780),(1344,1139516820879220884),(1345,18858582120),(1346,4058752127205888016406),(1347,475422778704764485921533329460),(1348,1139516820879220900),(1349,140754468380829),(1350,77380587498735597255950484),(1351,210015244607582),(1352,120960709066900),(1353,12101532530699875459097),(1354,137452779569315),(1355,12101532540045589946385),(1356,77078319285468826546208958),(1357,9297974246605583335548),(1358,19932323944),(1359,3088713),(1360,8523251546600273789063),(1361,990910128676315293),(1362,631419243840446821342454792354),(1363,995374690807808016),(1364,45944641940083268456448024),(1365,139100368961693),(1366,981902380337037398),(1367,67103352950441142610067576),(1368,122060220711062),(1369,10921224649951181832200),(1370,76473265944715673285705885),(1371,4685765761687045406742),(1372,106115154485405),(1373,89464348038150891455676424),(1374,626469296850763876290306211992),(1375,123159329734855),(1376,1720444882952626235),(1377,12617949347),(1378,138000857333908),(1379,999917328870326343),(1380,999917328869679127),(1381,8523368657784918950023),(1382,99515802632220),(1383,1148557009174143198),(1384,869294244891959444),(1385,896315842521899142),(1386,9445881521098660233422),(1387,69823657410009289765077124),(1388,8117490733720443977873),(1389,936845491261546636),(1390,1153061709118554287),(1391,127005875388591),(1392,123153355612185),(1393,792713258406576263),(1394,76775312959219435050483878),(1395,846776247694688413),(1396,9334903781686459678748),(1397,5131994381376349795607447094829120),(1398,936845489248256133),(1399,77075773310500540066898082),(1400,1148538315999994054),(1401,193520556818524),(1402,8523413689382341042342),(1403,584376010969020972418928574632),(1404,127554355568709),(1405,9445881522747256332450),(1406,633901772789642017670159417489),(1407,9408979015304142626978),(1408,972877035583185029),(1409,227056064118871),(1410,1585389670891225168),(1411,118757524643975),(1412,118757524668551),(1413,1153060609606557853),(1414,1148524020133838998),(1415,120960977502356),(1416,98967321780264),(1417,103366241132692),(1418,140202632241263),(1419,1153060606586691772),(1420,9335043396581161476244),(1421,9335043396581295693972),(1422,707149264204210309),(1423,129757943226564),(1424,788221753742688392),(1425,824251100920053800),(1426,12148162693),(1427,12282404997),(1428,118761685827734),(1429,815243901531111464),(1430,1540282755446136857),(1431,188022797295695),(1432,106115020243117),(1433,7121298999747663904913),(1434,4685936913315822510097),(1435,123709823836308),(1436,1477237856945774609),(1437,227054990180374),(1438,3837386685927330594824),(1439,1153060608667295932),(1440,999903583163039879),(1441,103371459602794642972270614),(1442,100617462063261),(1443,972895730301067399),(1444,100617260679303),(1445,12148088979),(1446,1540278906014588953),(1447,207262103035926),(1448,137454457340082),(1449,120960776290437),(1450,887312492832915590),(1451,8117513254468970586246),(1452,1540287703248216083),(1453,1139533865859792992),(1454,9445881505701604638870),(1455,1612349146718330967),(1456,139101174407331),(1457,8120967235),(1458,3080313),(1459,4464580488032411901977),(1460,11437553330685716389913),(1461,1148557009174118590),(1462,103366241099924),(1463,69521425955105635693084806),(1464,1657385142991724561),(1465,1697914238821498888),(1466,9445881514501254799550),(1467,8120721449),(1468,475424289788274553609358704704),(1469,7121258459652959707260),(1470,1153061708313141438),(1471,1139548160517439645),(1472,1697904892972556313),(1473,9335178524913699397813),(1474,10330568524683177787400),(1475,1540282755445891091),(1476,77380587516713158098812992),(1477,972895731106570390),(1478,761192459732680849),(1479,118761350340756),(1480,9408879927867479834831),(1481,1720444883556638775),(1482,1013428677173084308),(1483,9445872497404247711913),(1484,999917878962176135),(1485,1040453574143393927),(1486,123709823836368),(1487,933476915841682148304714473527),(1488,3800421130838347161622),(1489,8191322758109539254407),(1490,1153045214430617753),(1491,139102650605721),(1492,869298093988085922),(1493,1396163716931960851),(1494,27649843304),(1495,1130525566757953671),(1496,9335065933273747882177),(1497,8117436686676624883860),(1498,1153061707440685264),(1499,116009349464196),(1500,77380661420835823968157760),(1501,127006747730084),(1502,138554371571901),(1503,999919528296767623),(1504,13577299091389214629929),(1505,1720444884026400827),(1506,1720444884026400823),(1507,170434436251703),(1508,999919528296767638),(1509,1139534415280095428),(1510,140204713017569),(1511,99517749035161),(1512,1040455772629491847),(1513,77380661434330680401559725),(1514,123705326993544),(1515,1639378441399410732),(1516,100617462005910),(1517,100617462030484),(1518,139654017433777),(1519,626473528496969908710792306836),(1520,2576128490155799620174094440783916),(1522,127006882062505),(1523,17613609726801645310645872814238875652),(1524,981897982155882520),(1525,99516138307731),(1526,1396163717401862169),(1527,1860034479021023257),(1528,999917878961578119),(1529,6641530511650326749316),(1530,1139532215585308700),(1531,1017926228882333860),(1532,1540300898059345942),(1533,116010624778388),(1534,7121294493398921978018),(1535,1612358492567167014),(1536,1148541614803255489),(1537,76772434816737234781650996),(1539,1139516820879220905),(1540,20871848040),(1541,13909417045358889328681),(1542,1153027620095909937),(1543,77078356066366433256800320),(1544,12101532530699741241369),(1545,1148555359436914863),(1546,9372085538152712339582),(1547,7464233776522854857858349510787138),(1548,1720444884026613847),(1549,2576128491667288936085707345477676),(1550,14905446628856040898589),(1551,1148557008100139191),(1552,65894242622850078675615876),(1553,846776247426293908),(1554,12876304794493026664514),(1555,1261089810957910024),(1556,38387453524888386267496496),(1557,14093884489946423287870),(1558,1008926177124515936),(1559,262470492037476332790507159556),(1560,1157564200911634496),(1561,24764162152),(1562,4464607518978239553577),(1563,999917878961954963),(1564,1153060608667254963),(1565,1067474069576982676),(1566,1657391190708682832),(1567,8560329705974398238855),(1568,8560329705974398263431),(1569,1071983720074371111),(1570,589329282504743889796995547270),(1571,1035913686403563617),(1572,1639378441399312428),(1573,1071983720075411495),(1574,1071984270166999175),(1575,71939609680746622754275463),(1576,1157565308946088000),(1577,77682892889259078853328950),(1578,89620667891809),(1579,1540278906014588947),(1580,9445881521098123124919),(1581,14631420101),(1582,1657385142991847469),(1583,9334903773993703571496),(1584,89464975227449398050234376),(1585,108202919607636518030991401),(1586,67705896988974545163960372),(1587,12101532543345400348740),(1588,227057674805342),(1589,76472749255711228795732020),(1590,1540282755446136851),(1591,7084364945110549839896),(1592,999908531435126919),(1593,14647106646730057334788),(1594,14905541226988472623148),(1595,24093073512),(1596,170437120548886),(1597,1396163717401862163),(1598,556753465871342752221904209435695251767302),(1599,76776124264632270153318452),(1600,13577290084189959888937),(1601,626464157034187869881665462326),(1602,1134991228871409788),(1603,188026622632023),(1604,981897982156111924),(1605,104465886945415),(1606,6678424000345823166492),(1607,8264988121267559989302),(1608,732891937652792580756763607063),(1609,1135026966690889852),(1610,1153061708313157854),(1611,9408708777335999340706),(1612,9408978994412549120052),(1613,12148039828),(1614,544751954893100695936090431636),(1615,981897982156013608),(1616,13577299091389214728261),(1617,70124818827634442331504776),(1618,9445872497404247769250),(1619,999912927199961223),(1620,131407076245671),(1621,59243416400319521383055493),(1622,62871669742819887648219278),(1623,1139510222869733524),(1624,77380661434346622715986068),(1625,9408965503957450809497),(1626,1153061708313116847),(1627,626467483461813756522782687286),(1628,103366375415977),(1629,127006747828393),(1630,936828446616649777),(1631,792729751416569992),(1632,9408852879875328360488),(1633,783720904035377307),(1634,76472675441733133644497041),(1635,105015642783906),(1636,1008906931979452512),(1637,5608377720134768689176),(1638,1148540514217754688),(1639,7305698876042572267655),(1640,626466274536057191738635370644),(1641,981897982155915292),(1642,8265132254601738911892),(1644,6678405983748827086872),(1645,1477295583722504200),(1646,1148541065248735328),(1647,7305698876042773708935),(1648,9298172442926566744188),(1649,6641507992001781465140),(1650,67706967156864590407270454),(1651,869295345544487036),(1652,864791743903596608),(1653,16980025501),(1654,9335065917328345866402),(1655,92919001415815),(1656,210015244238895),(1657,76471605571119701638324386),(1658,15495837029652341907482),(1659,9335065911273045016616),(1660,13577375654783513796655),(1661,13577272056595163226149),(1662,100615448461432),(1663,9408663735839751307384),(1664,1076486769678467226),(1665,1139538264241578153),(1666,84122774044792),(1667,1013429776952729720),(1668,123710025072760),(1669,140202699489400),(1670,9408843882573826580626),(1671,79172891058201),(1672,572014333119815688),(1674,10330568524684251570196),(1675,9335043396581295685741),(1676,9297920205609078169724),(1677,138554371514557),(1678,6678505071188846551193),(1679,815247201408360596),(1680,1013431426018943123),(1681,6530719415876544831505),(1682,1139514613868953628),(1683,140204511453359),(1684,824258248550875200),(1685,702645114417979416),(1686,1148541615004549240),(1687,79172890796057),(1688,9408965503957450866838),(1689,9408911456360654536866),(1690,1135007721545826428),(1691,9298226487220197630100),(1692,69825901371479),(1693,1040432131183337622),(1694,990912325082054796),(1695,936862533758886024),(1696,8154163525694040014945),(1697,1040455773099253903),(1698,9445881522747994783951),(1700,864775251229179968),(1701,1950128462002315286),(1702,139103053660280),(1703,1148557006153965730),(1704,77380661434362018630475938),(1707,104465887043607),(1708,77380587377136757714043042),(1709,631419546256495266526410383522),(1711,9335092938925975871650),(1712,1153027619761283225),(1713,1008876143573262423),(1714,7121267469051774681250),(1716,1153061709319610556),(1717,5132071145749814730407088525484096),(1718,1008892084880941081),(1719,9408979015305954599074),(1721,9445872497402972487837),(1722,37480722203630075017445420),(1723,812166347557145440254518165512),(1726,100617462030469),(1727,13577375661930608123952),(1728,100617461874836),(1730,8781695141208057848015),(1731,3210012722241680384020),(1732,61147003097276738669403987538306531372),(1733,1130507972356915350),(1735,572013781216206870),(1736,85772108308545),(1737,633902377916684146285315596408),(1738,3837386685925653028889),(1739,463918594066292761),(1740,9445746396615688159352),(1741,9445881514501053227183),(1742,8523265057398753345686),(1743,3023159),(1744,1008898683628757088),(1745,92369916469353),(1746,1153060608063275196),(1749,999912929481638033),(1750,1261030437330010132),(1751,9408965504507206820030),(1752,8523233532201361793186),(1753,12282257558),(1754,139650057355385),(1755,98966248038424),(1756,25233924137),(1757,178127125389316),(1761,990895282651799685),(1762,7637807827212045525128),(1763,139103389196452),(1764,123157382897760),(1765,105561170124825),(1766,123158188195865),(1768,127558852354181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539748,get4 s2539748 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539748 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2a1b6c2070f65 0x28cc39782ad06be 0x16c4692878d0362 0x81c3ce44cb865e) (w 0xf1c6258c7c8f3b 0x202c30a851100c6 0xea41d683af0afe 0x1af460b86b1079a)) (q (w 0x13e424a84930812 0x1994343880d1006 0x1c2c36c86a90e1a 0x132463687090df6) (w 0x202a3d9c70310e6 0x1af415e83ad15be 0x240421587b30fda 0x16d42d88d250fae))) (q (q (w 0x155c3ca84c90b8a 0x132e0538c5f0996 0x35ca3e0c20b05dd 0x27ea06fc4bb01be) (w 0x9e63c487bb04f2 0x16d4381888b0ff5 0x13242d882790aae 0x1db406f872c84f3)) (q (w 0x1e243a681ad036e 0x6dc57e873c81bf 0x17ac3ae87a70686 0x31a462347fb935e) (w 0x222c02b87fb0976 0x2f4400a48038992 0x4242bf8545072e 0x33542f3861701ea)))) (q (q (q (w 0x15dc2d185b914ba 0x17746d287fb0af2 0x222c264845b0bc2 0x1c0c4018a8b18aa) (w 0x9e406f85570b6a 0x35023fdc0a70996 0x2a2c62a87fb13c6 0x155c2da87031006)) (q (w 0x29c2e2827901be 0x2b0c3c640df8996 0x1dcc21587b284f3 0x1fb42d887d71516) (w 0x26bc125880b08f2 0x17842ee85790b76 0x222c3ca84c90b8a 0x27742ab85b50e06))) (q (q (w 0x155c2da870b0db2 0x29c26580df0f7e 0x37e57d85f8814f 0x11e648085911969) (w 0x14fa265c1f11509 0x2a2c5884591850e 0x2c0c3f047b38eda 0x1fac3c6876f0cf6)) (q (w 0x155c2da87030b62 0x2bdc1d386b88cf7 0x69c2d085a3024a 0x35cc07585d90146) (w 0x1e143a284bb067a 0x15fc2b685fb0f72 0x130427b8bc10b3e 0x1bec0dd81b30cf6))))) (q (q (q (q (w 0x1a5c1bc83430e12 0xa842ab85b50e1a 0x19ee0dc8db7061e 0x1854335842b19f5) (w 0xec410c8bab0042 0xd143be81f118c2 0x92c646827112ba 0xc9c3c287470ed6)) (q (w 0x6cc33d8a8b0672 0x199434381b90eaa 0x1a5c1bc870310e6 0x1bec522830f0e1a) (w 0x155c15085b50e12 0x7043ce87968043 0x22bc19484bb024e 0x16c43c6876f0faa))) (q (q (w 0x178c38486fb08b6 0x1c3434b80210e6a 0x1ecc15085570b6a 0xd16053830f0366) (w 0x49c69d8c690ef9 0x1dac3b88901057a 0x132438183451516 0x1c3434b80210e6a)) (q (w 0x1ecc15085570b6a 0xd16053830f0366 0x2a2c02b89af0eb9 0x8426483450e8e) (w 0x155c2da87031116 0x29c0dc81b30f66 0xadc1428d9a8043 0x12ec0d9876c868b)))) (q (q (q (w 0x19ee3e985b70bba 0x1a662f0856d0d31 0xd1464084230051 0x22ac278856d0af2) (w 0x2fd45538785014a 0xdcc2e284bb096e 0x19ec0d981bb0d32 0x29c2da87090df6)) (q (w 0x1eca1a2c5550042 0x2f4464f467b8366 0x295c52e85b91656 0x1e7628887890bba) (w 0x16d438486fb0d31 0x1c2c36c89dd0aae 0xd1433d85570b6a 0x115a010c0a70042))) (q (q (w 0x7c41bd40a78202 0x257441f85b5075a 0x29ec3fa8dc91202 0x15dc6d087c70f46) (w 0xd160108849110e 0xdee3bd8a8b1b91 0x2d6c27884791b91 0x843d18849068a)) (q (w 0x15b42af803a868b 0x372201dc5291afe 0x372223cc021065e 0x49c50d467b8042) (w 0x1cd43fa81ab0eb6 0x1e8c33d890111b6 0xa841a2830f1b42 0x843e384791012)))))) (q (q (q (q (q (w 0x23e21a2c02106f6 0x1bec2cd857f09e2 0x2e242da82a10e12 0x22ac2b68da10f8e) (w 0x21242db85dd16b6 0x35fa23cc021068a 0x16d441f87090df6 0x297461686db17a2)) (q (w 0x15dc2dc80f50212 0x369452b856d0af2 0x19ee3d185e10bba 0x132a34cc7a314d5) (w 0x310c23244cb8b02 0x1ece288811705d2 0x15fc3d985e517dd 0x1c34343856d0b36))) (q (q (w 0x1c2437d870310e6 0x45c265883f0b6a 0xe24156873a8f67 0x87c44a824b00ca) (w 0x16ec22781cf03ca 0x14443d985db0b4a 0x1e8c08b84cb107e 0x1d6c2da870d0cca)) (q (w 0x1fd2032c67b0d32 0x1a643ad8065100a 0xe22032c8090fbe 0x1c34343811718f2) (w 0x1a6634c875b0b6a 0x1a643fa8a2318c9 0x16c43ef8065052a 0x36843e387a30b8a)))) (q (q (q (w 0x844048479068a 0x2452032c02106f6 0x22ea34cc101024e 0xc4c0b88cf5084e) (w 0x1a5c1bc81718632 0x210440d870d0e0a 0x33e464085b5080e 0x15b41a48c330542)) (q (w 0x1ece0808c8e880f 0x1ecc3fdc1ab0eb5 0x47c0d34407880e 0xf5c39d8825015e) (w 0x2f440d780590982 0x222c41f821f115a 0x1c343818c0b0cca 0x1ece3fd85b50f46))) (q (q (w 0x331c66486650449 0x1ecc3fa85b50e1a 0x7940f3824b0132 0x16942dd844f039e) (w 0x2d6c20385db0b42 0x1f7c33d8491096e 0x36843d1816d0b62 0x1941508479068a)) (q (w 0x841bd80210f8e 0x28cc439836c8043 0x309424d406586fa 0xbc41618b32844b) (w 0x1f54032c35b00ca 0x2cca161c72f0fc2 0x1bc0a64345847e 0x1a1c362861c86db))))) (q (q (q (q (w 0x21cc63683930e1a 0x125427c437b8e06 0x15c40543938852 0x10a6547885c880f) (w 0x1db42d88ceb0f75 0xf04031839e88f3 0x1baa24dc42b1262 0xeb44978589046e)) (q (w 0x19a434d86ef0936 0x10ac60b85630cce 0x1bec38586a916ee 0x2cca11bc5b50e12) (w 0x1eec19785c7057e 0x16d42d8892d0686 0x6c439687bf0f12 0x176c03287bc8bb7))) (q (q (w 0x11841d7810d03ee 0x1cb42c2865908be 0x124c0d88c170ce6 0x1bec43985c50726) (w 0x1e240a087550e12 0x10ac38184090f96 0x16d438586d912e2 0x25dc3e989d70f92)) (q (w 0x13d401087bf0c02 0x1bf2032c47908b6 0x8da0fbc35b068a 0x21cc1c98493165e) (w 0x1b6421584f90e06 0x36d21a2c5b50e16 0x17141a2878519d6 0x31f41718a7488f3)))) (q (q (q (w 0x1a1c1bd8063105e 0x1aa42048461079a 0x21cc38686650e16 0xb0a1bdc5b50e06) (w 0x16c40a681010f1a 0xc1cf882f00b2 0x1184086837b023a 0x1a6c31c849b075e)) (q (w 0x6c424986670cda 0x1d5435488730726 0x222c30084290282 0x1c2c36c842b09f2) (w 0x275c2da87030812 0x18c14d821c8587 0x6f210ec6130c62 0xd3410e864d1062))) (q (q (w 0x8763aa8c6d05c6 0x16c441788af0615 0x18d408e8003073e 0x6f4326864b0d3a) (w 0x157a001c10d0282 0x73c29285270a22 0x167c10f839d0ada 0x176e1518069141e)) (q (w 0x1c34332821d1259 0x53231ac70310e6 0x18c456082cf115e 0x18d40de86370c9a) (w 0x854109805900c6 0x167c41785850536 0x8941f683e90b32 0xebc3aa870d0c4e))))))) (q (q (q (q (q (q (w 0x1024230810d08be 0x10a436c842b09f2 0x1c2437d81410c02 0x1714445870b0d52) (w 0x8562da870310e6 0x306413d821d0005 0x176c10a83c913d2 0xb0c22f8461075e)) (q (w 0x1994214842b08f2 0x1c0c44588730e1a 0x1c2437d870b0d52 0x180403281410b6a) (w 0x2cca001c4f50042 0x171c15f82e70686 0x1a1c2d887eb065e 0x8563dc85b50e1a))) (q (q (w 0x296409389a703ed 0x1b3c42982151002 0x1ee42da870310e6 0x1bcc298892e83ef) (w 0x300a10ac75518fa 0x167c10982150b62 0x24c41e0805d07d6 0x199434381f708ba)) (q (w 0x131c26182370e1a 0x1bec0a085c50992 0x1b7c38586a90e12 0x176c3a285b50e06) (w 0x180400184c909ee 0x1c3433284f50042 0x1c2437d870b0d52 0xf42001c0650b6a)))) (q (q (q (w 0x2a94666801d0412 0x8f41228c130c26 0x31b40de8cc50c9a 0x1ccc2db87950eaa) (w 0x16c41ea41bd8ee6 0xe7422b843f037a 0xebc1d486a9105e 0x10ac27c84910d7a)) (q (w 0x219c405870b0db2 0x1dcc07d8461021a 0x17140a085e3068a 0xc2c2da870310e6) (w 0x1184405810d0a22 0xd143b980fb10ce 0x10ac30585db0bc6 0x199427a80210b8a))) (q (q (w 0x1aa438188730e1a 0x16d438486fb0e16 0x8520dec00300ca 0x1fb402e83eb03e2) (w 0xeb465989310782 0x7de40a81410a52 0x151462981eb18f9 0x1664497857f0de6)) (q (w 0x2c54125421d87d6 0x304c2b685790b32 0x162c62242c38b6e 0x177c2528a69194e) (w 0xb842d887d71202 0x16dc609816d0f2a 0x9a4125430b902a 0x12940b480bf0bbe))))) (q (q (q (q (w 0x16745348437052a 0xdbc2bf858b0346 0xc2c3f68c53024e 0xebc10e882f00b2) (w 0x176c39983e30752 0x202c1618c130a22 0x16dc0a0875503ee 0x19426384c3046e)) (q (w 0x1c0c36f870b0d52 0x205438686870cca 0x13d401085c50992 0x1e540de84c109ee) (w 0x16d438486fb0006 0x84c10a8c528617 0x87428f859f0a6a 0xf0402e839d07d6))) (q (q (w 0x1444161830b1262 0x199434381f71016 0x16dc26087950e1a 0x130c11b8003102a) (w 0x842e284c9098e 0x1940de84f709ea 0x1c2437d81410eaa 0x1c0c36f870b0d52)) (q (w 0x321c40541f78b6a 0xdc40578c13034e 0x3ec0408cc514d2 0x1ccc0fb87730976) (w 0x8dc2db83e30bb6 0x131c26184f7102a 0x1e540de84c10992 0x19942e280650006)))) (q (q (q (w 0x1aa438188730e1a 0x16d438486fb0e16 0x2ae459687bc8007 0x9243b687c900ae) (w 0x116c3a68977035a 0x1c2c354870310e6 0x11841ad8d5680cb 0x126c1d7837b0ea2)) (q (w 0x124c3a786670d36 0x25c420483930b62 0x6b43af87670992 0x1b64354870310e6) (w 0x2065b185b50e16 0x266c429810700ad 0x116c3b387850492 0x1aa4381887309ea))) (q (q (w 0x1b6421584f90922 0x145c5bf40af8e16 0x15fc2d184590a7a 0x15c2f38a63020e) (w 0x1d1c3ae83350a22 0x15a40838266837b 0x1dc20fbc77d0abe 0x7dc02b810710d2)) (q (w 0x114411289e90686 0x266c08b839d07d2 0xea408681bd1822 0x10244eb845f08c2) (w 0x10a427c8491015e 0x1c0c44588730b8a 0x10ac38586d90d52 0x11f4010860100ca)))))) (q (q (q (q (q (w 0x266a057c4f508b6 0x24cc25d845d184e 0x13243b3878500d6 0x2d8c0328081015e) (w 0x1c3432180210c02 0xc2da870b0d52 0x101a032c4f508b6 0x24cc4cd83ad020e)) (q (w 0x1efc3a989550976 0x13d422d800300ca 0xe2da870b0d52 0xa032c5b10fc1) (w 0x304c4fa40038aaa 0x115c03a8bb68103 0x82413f8c5b130a 0x304c5528d2709d2))) (q (q (w 0xea41d687c90a22 0x28c30585b70d7a 0x3ec662823d048a 0x1e243b6872d0976) (w 0x16d41b984f50042 0x2be00181bb0366 0xd420decb2f0449 0x2f5c11c82551922)) (q (w 0x1bbc37986890d1a 0x9ec23088670b12 0xc540de83790796 0x13e4640849107da) (w 0x6cc2e2842b0382 0x16dc15081b90eaa 0x2bc3bf860b0bc6 0x1a5c1b984f50042)))) (q (q (q (w 0x1c0c439870d0cca 0x1c2437d870b0db2 0x1d72057c0030b6a 0x10f45f4886717a2) (w 0x116422983a10b4e 0x15a4368874b198a 0x36da0dec8390976 0x116c23e81bd020e)) (q (w 0x16d4381887309ea 0x6cc3a381bb0e4a 0x2be00180af0372 0x15142fe81eb12bd) (w 0x11741d6877d0a22 0x25a41e087710752 0x320411b857f07d6 0x1c34343876d1782))) (q (q (w 0x1c2437d870b0d52 0x131c26484c10b6a 0x321c3e441bd8986 0x28c1b88c13034e) (w 0x16dc3c4872d198a 0x24ea0fbc0fb0976 0x2f0418a83790afe 0x6f425d81f70542)) (q (w 0x21cc38686970b8a 0x130438486fb0e06 0x2bc27b860b0b6e 0xdcc2da81b30376) (w 0x6f627a80210006 0x15b45bf833b1b6d 0x1d1c3b385b71902 0x132427b81bd0e9a))))) (q (q (q (q (w 0x1bec0dc81b3015e 0x155400185b50e12 0x35240808b8c8007 0x2e32057c7d70e66) (w 0x6f63b88727024e 0x28ca0fbcc831719 0x1574651823303fe 0x1ec3f589d70fc2)) (q (w 0x1e343978c99056a 0xc27a81df0b62 0x16ac13642138362 0x2bc24883a70f36) (w 0x10ac2d884f90fae 0xc0d981b10426 0x2be2da870b0db2 0x327432389f70dd1))) (q (q (w 0x1f5c3b78cef0976 0x22bc6928b6d04f2 0x84e00180af0b62 0x1df403d855d11b1) (w 0x1faa10ac7270ede 0x1ddc149855d173e 0x854657878d0e5e 0x13e424886bd075a)) (q (w 0x6ec2d888af0856 0x1b6400180af0426 0x1cf210ec5b50e16 0x7dc398422583ee) (w 0x3bc100801a83ef 0x1c9c0de8a1f01fe 0x23a211bc7710ed6 0x320c2a182ab051e)))) (q (q (q (w 0x32dc341807b198a 0x1e443fb87310aba 0x2f94112423981f6 0x1af41d483ad0472) (w 0x13e4248823701f6 0x2bc10981bb0856 0xc27a845b043a 0x2be2da870b0db2)) (q (w 0x84e1c1834314e9 0xc6a10ecceb0ee5 0x32643f542258232 0x8c1cf423783be) (w 0x337a11cc3c50782 0xe9c1ca83bb1a92 0xa744818c131a4e 0x40404185b71962))) (q (q (w 0x1f5c3ca881503c2 0x9566378c6a8493 0x1b43158c570c25 0xec41e083c50046) (w 0x1f82011c755075a 0x32bc3c6872f0526 0x1aa401182150976 0x16d4381870b10e6)) (q (w 0x9240d981bb115e 0x13d422d85b1046e 0x13040a080030422 0x8e05784f70992) (w 0x205467581b30f09 0x8c2d882370fd6 0x2bc264800309ea 0x7dc45287ea8047)))))))) (q (q (q (q (q (q (q (w 0x22bc0de84bb19d6 0x8dc12a81b30376 0xc27a80230b62 0x2bc26484c10282) (w 0x1b608b86ce8047 0x14dc1c482b50e4d 0x1162057c3630c02 0x41c25d8a6310fe)) (q (w 0x1dcc3eb81bd88fa 0x6b40db8d25015e 0x116c2e285b11996 0x178c011800309ea) (w 0x1d1c19d81bc815f 0x7de2158a72837b 0x6e40d981bd0e9d 0x13d422d80af0b62))) (q (q (w 0x84a057c0230006 0xcbc6758d2b056a 0x16d438185b10e9e 0x1d9c26487530006) (w 0x1c0a0dec023015e 0x84e0de85b50e46 0x29c404e81eb14bd 0x1ae4174834300e2)) (q (w 0x191c15a8dc317da 0x1e143a283350976 0x84c26487b9102a 0x6dc2da870d0d0e) (w 0x13d40de8117035a 0x2e7a0dec0af0006 0x117c295875d0aba 0x13241a4892d0bda)))) (q (q (q (w 0x21cc05780030ece 0x6f42da87031116 0x2be0de81b90046 0xaf419c8aef1201) (w 0xc3a581bd9972 0x84e05780230ea2 0x22a210ac0f50da1 0x1d9c4eb875d0406)) (q (w 0x16c43a782bd0426 0x2bc01187510006 0x8de0118db68427 0x35f43e18c8b0429) (w 0x13243b3836f046e 0x1d4400185c50426 0xe02109c0af0046 0x331210ac7730ed6))) (q (q (w 0x2ea211bc4bb020e 0x191c15a86c914e2 0x2ba439884bb1b86 0xc3c887ed0ee2) (w 0x6dc0d681b9015e 0x296433f42498426 0x2bac69842558e8a 0x307c1b784bb0e66)) (q (w 0x95210ac5b7042a 0x8543c28815066a 0x255a10ac4c10992 0x311c405873d066a) (w 0xc02b821510be 0x6b40dc80af0046 0x8e1248213036e 0x23344aa88c71599))))) (q (q (q (q (w 0x92401182bb19d6 0xc10981b9035a 0x21fc2d640038aaa 0x16dc6ad8327057e) (w 0x2be1d6893c8047 0x35b2109c0031b91 0x186c60e4215820e 0x95663b8c628493)) (q (w 0x3d46648b410db5 0x1fd4672835b0212 0x1604260821304aa 0x1714618880913ae) (w 0xc1d687c70042 0x1a2c1d6863284ab 0x16d438186df0006 0x174429342678596))) (q (q (w 0x87c1ce81cf08b2 0x1ac10a80af08fa 0x1aa410982670282 0x178c386870b0cca) (w 0xdcc150860b0b6a 0x20fc01087c704aa 0x157c2aa800308b6 0x99e2c08b5e84ab)) (q (w 0xd8446442798fa6 0xa4e2c088f084f7 0x36d4161c5b50e06 0x29a2185c55504f6) (w 0x1cdc2bb8ba5058a 0x142218ac4ad179a 0xc5440a89d70982 0xf6a18dc4ad08f6)))) (q (q (q (w 0xc6c3a98d950586 0x1942aa80030616 0x202a185cb1104aa 0xd163028c310586) (w 0x9542aa80030616 0x13041a181a48617 0x16044eb80ad0bd2 0x1f4c64f8b2b14ba)) (q (w 0x17a21a8c4ad0f12 0x226c2c08d7f181a 0x148c0e38ca486f7 0xcbc6d280af073a) (w 0x3d40b5835106f6 0x171452b85770af2 0x16ec3168a8b0abe 0xcbc59f856d0b72))) (q (q (w 0x1c2c35487031116 0x22642da87090df6 0xc2c2568b830b46 0x21a21a8c55504aa) (w 0x5243fb810d06a6 0x295c2bc80db1a2a 0x1f243d3875d00d6 0x16d4386864306a2)) (q (w 0x2e0c59f85a31132 0x9542568555065e 0x135460743518616 0x12b42db889d1772) (w 0x275c260850a86f7 0x1fb4211837b102a 0xc6c3a98d951526 0xeb42da870b0d52)))))) (q (q (q (q (q (w 0x15541a887bf1016 0xd141858255095a 0xc2e12a85550006 0x305218dc5b70d09) (w 0x1e4c28786850f42 0xd4623d8345895a 0x2f0460c824d1ae9 0x1604204803b1afe)) (q (w 0x11ec150831b06a2 0x1c0c44584ad0b8a 0x36dc2da87090df6 0xee2aa87551622) (w 0x9e42e28b811981 0xd461d687030dbe 0x1cfc0f981d50d3d 0xa8416189a1043e))) (q (q (w 0x1ac0578a9307ca 0x2d641a88b771b2a 0x199400185c5075a 0x1aa438188730e1a) (w 0xc2c01d85b50e16 0x68201dc55504aa 0x316c05684c1021a 0xe5443386cf02d6)) (q (w 0x10f41938901074e 0x22643c789bf087e 0x1e243a6810108f6 0x2b64398a8b095a) (w 0x12b423d831b0689 0x2df218dc7090df6 0x166c1bc857f0686 0x2f3404d856d061e)))) (q (q (q (w 0x1a5c256831b0ece 0xa8438486fb0e1a 0xc6e211850a8137 0x16044eb8bc10982) (w 0x1c0c25680ad0136 0x2b62da87090df6 0x35fc10f8c190601 0x7e415084250b02)) (q (w 0x2bc54983e50356 0xd445bb8d9500d6 0x222c35486fb015a 0x1c0c38587090cca) (w 0x17141d685b50e1a 0x155401d8a8b0006 0x9e201dc30b04aa 0x169c5e540ad8dbe))) (q (q (w 0xf042b6839d0a3e 0x9c34f42799902 0x268410f842703e6 0x1ac05783019526) (w 0x141a1a2c3ad16b2 0x9e421188670982 0xa841a2876708f6 0x1c3433283ad095a)) (q (w 0x1c2c354870310e6 0x2ddc2da87090df6 0x3140be81be84f3 0x96408e84990186) (w 0x18ec32786cb04ae 0x7cc1e6866d0dd6 0x14cc60c8bc107ce 0x35fc1a28b711676))))) (q (q (q (q (w 0x302c15084090b02 0x2b43bf8b7704f2 0x1b7c44586a90df6 0x1c24332864910e6) (w 0x16d438687030e16 0x155400185c5075a 0x9542af803b0bfe 0x108c5da403b8616)) (q (w 0x2f342ff856d1902 0xec03240ad895a 0x2f414182b68187 0x1cf4050806f0866) (w 0x221462d8a050fe2 0x169c21e839d074e 0x30c0808899137e 0x12b42af875d08f6))) (q (q (w 0x1e9c3e4830b06e6 0xec2da870b0d52 0x3042050c55504aa 0x1eba061cc8115f2) (w 0xd1c1a582f51836 0x133448e40c58686 0x44408a815b079a 0xc5c1668149021a)) (q (w 0x2da43fb80c506f2 0x207c3f081d503a2 0x1ac15089d51096 0x6ac3be40c58f92) (w 0x30c21380c51556 0x268410f81eb039e 0x2b442980a100d6 0x21cc44586a90df6)))) (q (q (q (w 0x1a5c34386430cca 0x1c0c38587090e0a 0x1f2415085b50e1a 0x954256830b0076) (w 0xee00185550abe 0x1d4a050c43d1289 0x30e13d80ad862a 0x1e32062c8b70ecd)) (q (w 0x424368411196c2 0xd243478b80822b 0x222c3868687022e 0x3d414e411d8e06) (w 0x322c66486db11ae 0x33ca0adc7a31afa 0x56e3d1815b06d6 0x2b40bec3610e55))) (q (q (w 0x6fe1d386da815b 0x2e941628c5b137d 0x15e425685ff08f6 0x5444041f3979a) (w 0x2e9416280ef01fe 0x12b42ff847b03e6 0x7ce5e685790aee 0x1b7c59d82e30a65)) (q (w 0x7f212ac3ad0b02 0xe9c2fe86db050a 0x2d6c616845709d2 0x21220fec3711a4e) (w 0x1c0c36f81fd04ce 0xa742d285ab0b6a 0x4045038dc705b6 0x1d6c3ef808303c2))))))) (q (q (q (q (q (q (w 0xec2a785b10f46 0x31463f41fd8006 0x2b60018c31015a 0x7f405682551759) (w 0x17a212ac54f0b62 0x2b42c0825513ce 0x9562a785b103fa 0x2ec467b80cb0fad)) (q (w 0x2b44eb82550982 0x11ec25685b10422 0x2fea056c03b03fa 0x3143f588e103c2) (w 0x222c5c940cb88f6 0xb0c06542558e06 0x16c4056837303e6 0x2b601d81fd0a9e))) (q (q (w 0x1662065c605172d 0x138c2fd857f0636 0x2d9438486fb06e2 0x17fc44e856d14ba) (w 0x1d2c2568767179a 0x1c0c14982578e9e 0x16c40fe80ad0b6a 0x7ac41340ad8a9e)) (q (w 0xeb43218623170a 0x2db406d85b50e1a 0x70c1978c651162 0x20242d887df03c2) (w 0x7f600187a30b8a 0x6f43fa83ad16cd 0xc2d887df0f46 0x56e0ad87f4837b)))) (q (q (q (w 0x1f7c0de8849023a 0xc0fe85b50b62 0x33b43ea411d8a9e 0x2de20dec1110196) (w 0x35f465c80f50672 0x1e543eb87ed17b6 0x12b41d68b67037a 0xec05685b1023a)) (q (w 0x21cc036411d8aaa 0x6ac67581f880db 0xc2e2806d0e7e 0x16c414985b50e06) (w 0x2b408e85b50e06 0x16ac5e7406d8aaa 0x16c43f081e11132 0x20fc256803b0eba))) (q (q (w 0x192056c00300da 0x1b441f84ad0196 0x1df201dc03b0006 0x16c43f081ab19d6) (w 0x1b4056803b1016 0xdc3e086da8077 0x319467282bd06b6 0x3d416588090fea)) (q (w 0xf7a032c80919ca 0x106c0d2406d8546 0x7ac1a18545083e 0xafc17482e702d6) (w 0x14fa056c5a90582 0x2fba08ec53d12da 0x2f445f441bd8692 0x9665918d3a83fb))))) (q (q (q (q (w 0x297213cc2bd15bd 0x12743e9427b944e 0x6ac1bf87848507 0xa84120429d895a) (w 0x326c675829c856f 0x1d9c2ff809a853b 0x7e60d581f88137 0x1d3213dc90104f5)) (q (w 0x1e24141409b8136 0xa0c68a81f88507 0x190c01d80030136 0x1db204dc5b50e1a) (w 0xa0e08381f98356 0x1e42161cb610f29 0xb1600981cd0d5a 0x1cd42cf817b02e1))) (q (q (w 0x33e438686970e0a 0x1e120b8c7090df6 0x2c6416f42cd8356 0xb72185c32f0b8e) (w 0xc5e2ef83158a3a 0x114c22c85a30b56 0xc6e197830b08fa 0x79c1258bd10db5)) (q (w 0xb7c16082bf03ca 0xd163d185110b8e 0x7bc30a8657149d 0x14409f43479342) (w 0x6940d3854501a2 0xa42078abf0822 0xe52068c0a5112a 0xd416080ad076e)))) (q (q (q (w 0x794137844f0a4a 0xd1a068c51101a2 0x3740b7829519ea 0x6a439d80d101c2) (w 0x210440d845b02da 0x345408b84910f46 0x17444bf83450eb6 0xc6c25284b716b6)) (q (w 0x190c33284090df6 0x1c0c38487050d0e 0x33945408b650e1a 0x156c01d845b0b8a) (w 0x20241978c310f8e 0x34600180210426 0x1c343218d1500c9 0x36c080875b16ca))) (q (q (w 0x1f1c01d85c501a2 0x922032c0030426 0x67a068c1ed00c6 0x10fc06b8399024a) (w 0x316c6e3845703ce 0x304c6a184e9185a 0xc9c48083711a4e 0x84c3d1851108b6)) (q (w 0x92601d85b70006 0x15fc66e8c131a65 0x15b42bb85790b36 0xa842db82490bbe) (w 0x843d1803b0c16 0x16d438486fb06e6 0xc3e3855b00ca 0x3374040424982da)))))) (q (q (q (q (q (w 0x16dc5bf85770af2 0x9243bd833b0c16 0x84c03283730f46 0x206001803b0042) (w 0x1cd410c80d1043d 0xb040df40d18ab6 0x7942278525194e 0x337469389810496)) (q (w 0x17542e6860b0b16 0x12ec25b8b5b0ba2 0x1e8c01d85110102 0x1941b982130042) (w 0x33ac6b640218006 0x84001875b0103 0x1d6a010c0650426 0x1940108101042a))) (q (q (w 0x3722010c0030426 0x1e8c01d88091abe 0x1cc36d40658006 0x56a0dfc08311b2) (w 0x1c0c0118849037a 0x15540df875b0b6a 0x340c03282131976 0x1e8c010855d1ba2)) (q (w 0x8601d85110006 0x5540a08c510185 0x19601d800300ae 0x2404543851d0bbd) (w 0xe9c35a8a6917a2 0x10fc21e87950742 0xc2c4df85a30b56 0x171423d81011132)))) (q (q (q (w 0x30e16584ad0a22 0x3044534839d161d 0x142c21184350866 0x6a439984610982) (w 0x1c0c38588730d52 0x1d4c2ad81170b6a 0x12b452b832f0f7e 0xec01080650186)) (q (w 0xa144ed83c282b7 0x1494014839d04fe 0x1ac20dfc5111b8e 0x7bc014861507c6) (w 0x73c10f821b052a 0x174c48080a3037e 0x6fe17083910672 0x6fc0f7cb1b05bd))) (q (q (w 0x5e40b7873319ea 0x6a46bb80dd01c2 0x190c33286a91a2a 0x3444386870b0e0a) (w 0x1d4c2aa806b0b6a 0x181461887bf101a 0x12b4001816d02b6 0xec01080650186)) (q (w 0x295c302821c82b7 0x194256815b0576 0x2a0c68a415b8042 0x6fe3df87530ab6) (w 0x190c68a81fd0da1 0x92c2da879d0e1a 0x16e42aa85770af2 0xcbc5c185e10b76))))) (q (q (q (q (w 0x3d408481bf0c0a 0x12b4288815b01b6 0xec01080650186 0x36c3218d1482b7) (w 0x16d43028a8d0e1a 0x368c3c4874b0f2a 0x30c256815b038e 0x56e01d802100ca)) (q (w 0x35c23084c10349 0x1ad40dfc3a708ae 0xdac0868131026e 0x1c0c4398d431a76) (w 0x1fb42ad82bd0b6a 0xcbc19389010f7e 0x144422d8a8b14ae 0x1940ad803b095a))) (q (q (w 0xe9c29241fd8042 0xec56f89008427 0x4dc35a4215857a 0x331c674896a843b) (w 0x34ea124c45b02da 0x1dcc11b8647043a 0x86c39981eb0492 0x73c0f281e700da)) (q (w 0x1c34332821505ba 0x155403582bd0b6a 0x7f430287bf0fda 0xb2c25685c51552) (w 0xec01080650186 0xd6413d41fd82b6 0x1ef415e8a89124e 0xcbc0c042158f7e)))) (q (q (q (w 0x34ec48088e6843b 0x1ac15e8149021a 0x190c10e87530fda 0x8542ad85b50e1a) (w 0x172c292421581b6 0x8761a1894b1042 0x8de15e820b1691 0x85430287ed0d6a)) (q (w 0x12b40fe80f50212 0xec01080650186 0x34a43c840c382b6 0x1942e2815b0186) (w 0x7cc0aa40658042 0x30e01d800300ae 0x326c1ca8bd11201 0x10f41d38c5b062e))) (q (q (w 0x26fc2d185ab087e 0x144423d81011132 0x7e43a6415b895a 0xec0ad8ceb03e7) (w 0x8403283730186 0x7f6150873483f3 0x7f414e421584ae 0x1c3434b81f9042a)) (q (w 0x56c16585550b6a 0x1941b980c30076 0x12b40f7830f0042 0x8403283730186) (w 0x4dc0df86d083df 0x350c69d810d0262 0xa8415e83790686 0x1a5c288845b0ea2))))))))) (q (q (q (q (q (q (q (q (w 0x7cc38188730e1a 0x16d41b980c302b6 0xec01084ad0aaa 0x6ac3b841bf80ca) (w 0xdcc061833b03f3 0x7bc01d81bf04f2 0x240419d8327061e 0x8403283730186)) (q (w 0x7f60f38212837f 0x84e3de82bd04b1 0xe62124c3110da1 0x245c59189791542) (w 0xaf412585bb06ca 0xec28887bd0426 0x184c06082488427 0x14a413880410caa))) (q (q (w 0x146446840418ea2 0x92c2dd85df0ada 0x18c02e81eb0082 0xa8415e821f0432) (w 0x12b401d85110ea2 0x1bec3868665039e 0x84c5bb85b50e12 0xdcc06181e503ce)) (q (w 0x176150821e8083 0x199410982b70081 0x7940f385b50e1a 0x6fc16f8555039e) (w 0xdcc061815b03de 0x6fe01d802100ca 0x1a5c3218d150429 0x7cc2ad85b50e1a)))) (q (q (q (w 0xec0ad82cb061e 0x30c0df810701b6 0x7be010806506e6 0x5c2109c2830e99) (w 0x102406881cf1a2e 0x1b443a3803f0542 0x31ec1098d150efe 0x1a1c32186650df6)) (q (w 0x1c3438187090d2e 0x155404d85b50692 0x12b4170839103de 0x3d406d803b02b6) (w 0x30c0df81070212 0x346010806506e6 0x1b441038a19189d 0x9e43b841718ea2))) (q (q (w 0xb4c48081710356 0x42407a803b0a22 0x5c61b980c3020e 0x4dc473821d05ed) (w 0x10436882bd0416 0x42407a85110ea2 0x222c08380db0136 0x5c42aa85b50e06)) (q (w 0x30c0ad81bf01a2 0x12b4032803b06e6 0x82c5ec40418042 0x6ac0868acd0ee2) (w 0x104141806b0292 0x15542da870d0c86 0x6fc06d810701a2 0x8403283730186))))) (q (q (q (q (w 0x6ac3b540418076 0x1040e3874b1556 0x1941b980c302b6 0x5f2020c03b0042) (w 0xc0aa80c30c02 0x2522001c0210076 0x10f41cc8c5b040a 0x144447089bf087e)) (q (w 0x40464d855d1ba2 0x16466d406588f6 0x28c11980bb0137 0xff40d487330556) (w 0xcec15d89010162 0x8ba061c39d064e 0x92c4fc887b050a 0xafc35a80d18162))) (q (q (w 0x1aa4061415b8582 0x340c18b8b650e16 0x32c65d85110aba 0x111c2d640c38586) (w 0x35ac3a9815b0186 0x340c6e882c30aaa 0x371c25680cb1976 0x1942ae851103c2)) (q (w 0xec01080410006 0x8cc04d80288187 0xde439282950146 0x1c2c34b86a9035e) (w 0x1d1c2da83490e1a 0xcec18785550ece 0x26c07282cc8137 0x2c419d8cbb073a)))) (q (q (q (w 0x14442ae8d03064e 0x32e0fc87508137 0x26e19d89010136 0xb0415f80d10729) (w 0x2f7c04d831681a3 0x371c256845b17b6 0x8401180c300ca 0xc0f08cbb01a2)) (q (w 0x1042ae8dd11a06 0x16b204dc03b0a22 0x32ec06885210b9e 0x14442ae8d0303c2) (w 0x1c94038822e81cb 0x1a5c1bc81af052a 0xdd20adc5b50e1a 0x33e40ad83190626))) (q (q (w 0x1c3438486870df6 0x3143a385b50692 0xb2c108875f0aaa 0xddc16640c583c2) (w 0x15741088529018a 0x32e4065820501b6 0x41c223839501ca 0x3744011809b01ea)) (q (w 0x14842b68cbb1a06 0x1942ae851103c2 0xec01080410006 0x137c54a40238186) (w 0x1c0c0de87b90b6e 0x1d2c16285550b6a 0x157422d80c30046 0x19428881e11b8e)))))) (q (q (q (q (q (w 0xec01080410006 0x8630c86748007 0xa2c29d84170b25 0x17ec2d18d8b08e6) (w 0x16bc42c40238bf2 0x1062d887e28077 0x1abc2d88b270fc5 0x20dc3fc8135027a)) (q (w 0x16b419c8a0080cb 0x10ec15e8a2503ca 0x16c442c87e30b6e 0x19442e87ab0b5e) (w 0x19642a88370ff2 0x26e21d847508d5 0x30e09788690081 0x3162b1854f0a5d))) (q (q (w 0x32e17982bd0081 0x31609780c503d6 0x32c1018db90f95 0x1c1437080c51096) (w 0x30c1a185e90e3e 0x21543fc812f0ac6 0xee01d88548187 0x1aba062c2210709)) (q (w 0x27c409e8135138e 0xee01d87f9106e 0x32e21d8c5b08a1 0xee41b84dd0075) (w 0x20dc52a81b91019 0xec020875f1082 0x1fe441b80650186 0x7b45f3403b90aa)))) (q (q (q (w 0x1962d987d08083 0x30e26b849f0a0d 0x1422072c5590381 0xc403415b8942) (w 0x5f656483c482e3 0x16b20dec5b10fb9 0x35620dfc1cb039a 0x69c21c80a3123e)) (q (w 0xf640b4835b0276 0x181428588df07a6 0x16e40df84d30942 0x135462c41698882) (w 0x1f742d8883a83df 0x16e40b484a1117e 0xa5435241698c0a 0xd4c40e838b0e82))) (q (q (w 0x1ec4427886300d6 0x23ec59e41f98c0a 0xccc0f781f88407 0x22fc0a080570bba) (w 0x5a430285b90942 0x1ec440c87ce83df 0x7be0f781f98c0a 0x84e30286910ec5)) (q (w 0x5a60b4800303de 0xcbc0f28353070d 0x104c10141ef9512 0x1ac260850b0846) (w 0x205c427886313ae 0x2af41a9898d0426 0x7e42ee85d90666 0x15c00184ad1616))))) (q (q (q (q (w 0x181440c816903de 0x16944ef8a3283f3 0x348c3a042038c0a 0x218c1a98afd0712) (w 0x17842bc8763109e 0x16dc00184ad0406 0x7e430281ef00ae 0x7bc00187b083df)) (q (w 0xae430b82ee83df 0x18140f28353070a 0x207454482bd065e 0x23820fcc5c519ce) (w 0x10ec23a89c70216 0x2c5c3c983e08407 0x244c10184ad066a 0x181400b879f08ea))) (q (q (w 0x2abc26c84bc8407 0x20ec21d8475138e 0x26c61b87ee842b 0x11d44e384bd09b2) (w 0x6f410a42198876 0x80c30281690432 0x7e60f7816903f2 0x80c10c8c070379)) (q (w 0x5a43028c07042a 0x36c20b4c1f903de 0x6f628885450392 0x28ca0f7c7070f3d) (w 0x143c21c84b11ac2 0x5a440e86050f26 0x7e400181ee83f3 0x5a40a0847b0426)))) (q (q (q (w 0x541df4169895a 0xe5448941ef881a 0x80e2d886e883f3 0x2820adc4d302b5) (w 0x152c63340a1894e 0x2afc208853c8427 0x218210ac3f1086e 0xc8c18642198b66)) (q (w 0x91415c421d8b76 0x12ac2284221847e 0x281c4b2423398b6 0x41c59b424983ce) (w 0x9662d786b684af 0x15d213cc42f0bb5 0x308a13dc6710dda 0x13946444283927e))) (q (q (w 0xc3ee429d89d6 0x16c45bd878c856f 0x90e12181c70b5e 0xaee0e381cb179d) (w 0x7120dfc43b037d 0x7160e681c90026 0xc0e4c5af0f69 0x16dc0df41cd8f3e)) (q (w 0x16c45e7878c837f 0x1d2c3d881c70396 0x7c41d686248587 0xb362b88598858b) (w 0x2cea169c40d077d 0xc2e445887d0ace 0xc362fd8b6b0c19 0x20aa188c1b90585))))))) (q (q (q (q (q (q (w 0x90c3ca43138b5e 0x280c54842438622 0x2b9a0a3c0db028e 0x31542d8878d065a) (w 0x1e540e381cb0486 0x8415342438622 0x90e12187b08043 0x17a2188c1c90f61)) (q (w 0xffc2924317869a 0xc6e25784588633 0x2b52193c4db13e1 0x10cc28243398b7a) (w 0x244c0ad8c5b09ba 0x6ac1614345895a 0x4c00b800d0036 0xd1c0888794868f))) (q (q (w 0x1422188c3110596 0x12bc12b4347893e 0xc4412187a304af 0x5c006882b039a) (w 0xd6c17b42438026 0x90c10143118276 0x5c00680131056 0x7ac2a286cc801b)) (q (w 0x17a4175857f0b02 0x11cc086813b0d92 0x341cc83970736 0x7e600681f88487) (w 0x7e60fc83130d6d 0xe641cb847708dd 0x6e45f4888d001a 0xf5c1ee81f9185a)))) (q (q (q (w 0x7e622d800d07a2 0x30e42f08d3b0651 0xd4609d84728627 0x11ba1b0c45b1119) (w 0xd840068399072e 0x241c4e9436188ee 0x132c0f8806b1822 0x18c433b81b7054e)) (q (w 0x7042cc82510cd6 0x1aa438686650856 0x2d9438486fb0e16 0x137404d41c18b02) (w 0xe3c35781c1185a 0xf741eb81f9072e 0xd84368800d07a2 0x9620e0c34f069a))) (q (q (w 0x6b466981470976 0xf441eb83dd0292 0x10ac3868643001a 0x1b445b2870b0d52) (w 0x19421bac82b06c2 0x268410d829b004e 0xdd41718113021e 0x1a1c1c786af069a)) (q (w 0x1ac417870d0cca 0x1b445b2870b0d52 0x80a087c82b06c2 0x1b24415810d10d2) (w 0x124458284728227 0x44c0a481470276 0xe5c215810f0d92 0x1ac1a1800d0732))))) (q (q (q (q (w 0x1b64354870d0c86 0xd843688b650e16 0x11d422a410f9056 0x1374239411381b6) (w 0x30b40898149021a 0x2d943868643021e 0x157441586b300d6 0xe641cb83950a8e)) (q (w 0x341e883dd07ae 0x1652087c3610da2 0x44e2a0853d0516 0xa2e15e893f05b1) (w 0xe5c1cd810f0225 0x43e2f1800d07ae 0x29a40e08a550d91 0xf441ee83d703f2))) (q (q (w 0x1b34359854d001a 0xf741eb870f021e 0x9621bac00d07a2 0x7e4534882b0c0a) (w 0x341e883dd07ae 0xbbc062892a86ef 0x1b22062c2bd17fa 0x15241bb80c50382)) (q (w 0x7e453483751056 0x341e883dd07ae 0x31608786cd0686 0x29a44f081b70de1) (w 0x30b41b086d103f2 0xf741e883d7018a 0x16ec599410f801a 0x6dc30386f1065e)))) (q (q (q (w 0xd0c2f181f914d2 0x31461683610da2 0x341ee83d107ae 0xe641cd85ad021e) (w 0x2ccc37841c1801a 0xafc30381b7065e 0x7e4534810f0382 0xd8436883430bc6)) (q (w 0xf441eb80c5185a 0x1c3c101800d07ba 0x341e883dd07ae 0x43e38e85ea818b) (w 0x7061c388cf0719 0x3022101c47508a1 0x1b3429e82430a8e 0x17a4260857f0b02))) (q (q (w 0x3141cb839b0bd6 0x1b32062c00d1056 0xe6c2a385490226 0x178c00683d7072e) (w 0x222c06242439056 0x90c41585b50e06 0x29a45308258818b 0xf441ee83d703f2)) (q (w 0x31435c800d1056 0x7e60458188818b 0x273a0deca190379 0x90e61d852504c6) (w 0x962131c47b0635 0x314556882b0006 0x341ee83d707a2 0x96626c8b98818b)))))) (q (q (q (q (q (w 0x6218dc4d31731 0x14441d985ad091a 0xdd6100822a86c3 0xc1bbc5af0ec9) (w 0xdfe07f845486f7 0xe0603a806f0d75 0xe3e03980790d75 0xe4e05f8413016d)) (q (w 0x16521cdc4e71791 0x12ac0f743b1847a 0x7be284850d093e 0x11bc241841518b5) (w 0x2aea1ddc43b15ae 0x169406c43c980d6 0x12e4253800e8797 0xf6e1d989b887ab))) (q (q (w 0xff21eec49f161d 0x181c1c343df84ca 0x134c5e443e1865a 0xfa62738c5a87cf) (w 0x32aa1f8c4a708a5 0x3ec13143fd874e 0x10fc07a845284c7 0x10261978bbc880f)) (q (w 0x55c229802f0fb5 0xbe25782631612 0xf9a131cb090731 0x11d42298b5317e6) (w 0x11ba209c441093e 0xf6425f44258246 0xfcc6444429879e 0x2e521f9c483081e)))) (q (q (q (w 0x10cc644444f8742 0xf6419c445d886a 0x4b409186e88673 0x11e664a854488bf) (w 0x1dba246c88b10f9 0xfa42284499835a 0x4ec4f8449b828a 0x12862d787e8893b)) (q (w 0x17aa258c1ad0e9d 0xfa210dc21b05c6 0x26cc2f443e989da 0x130e0b18c88897f) (w 0x1282263c5af0fcd 0x5840c444cb856e 0x13a61198c8889bf 0x33423684870b59))) (q (q (w 0x34c2d640cd8192 0x114c22a84850776 0x336288843b019a 0x139c0b383cb091d) (w 0x10ec226844918b6 0x114c5a98ce281a7 0x13a424f83e70636 0x3320b3c43b07b6)) (q (w 0x91416440cd8016 0x15145a385ad0b2a 0x2e641dc8487053a 0x8a61e9843b0452) (w 0x3fc122c4b10edd 0xe9c5a98455094e 0x1e3406682290dd2 0x59c3ef85110876))))) (q (q (q (q (w 0xee422f846e819b 0x12c2085c6e90216 0x149401b810b01de 0x114425c83ff0ede) (w 0x3346448c5b171e 0x59c3ef85110876 0xecc276846a819b 0x1282066c43b019a)) (q (w 0x4340a481470976 0x1dbc38686430856 0x1c2c354806b035a 0x1f7c2aa8b650f76) (w 0x42e23b874f08ea 0xfd42a283b115ed 0x59e28880bb145a 0xa545ee8c4b1341))) (q (q (w 0x414374809d02ce 0x1244046845701e6 0x13b427784f91912 0x42c23984c109ce) (w 0xea41ce81ad0ede 0x176c499882f0e5e 0x199435486d90df6 0x2d94386870b0e12)) (q (w 0x155421d87bb00d6 0x10ac23b874f0a22 0x42e06684750fbe 0x7fc20d84ef0b29) (w 0x144423385410a7a 0x170464441678aba 0x2c411c82c707c6 0x15fc307853f0d36)))) (q (q (q (w 0xf1461e806100b6 0x1c2c38486a90df6 0x30421585550fb2 0x15b45dd81dd0752) (w 0x11cc1d980d30a3e 0x1f7c0b381330876 0x1ba423b874f08ea 0x14440668c411ba2)) (q (w 0x15542da810b0aba 0x2bc45df83be80b7 0x30609986e88163 0x33621d847708d5) (w 0x117c1d3843b06fd 0x103415b83f308e2 0x1f7c0d6874f08ee 0xadc25d84ad0ede))) (q (q (w 0x34042fe40d3828a 0x1f9c06984a08217 0x139c2768c8881a7 0xab40518cac82cf) (w 0x8e63008d508453 0x26214ec601133d 0x238425042b784d2 0xdfe07f8a368593)) (q (w 0x238a1d8c05b0fc1 0x3fc23b83bb8876 0x178c44f43cb88be 0xfce1e5847708b6) (w 0x11dc2d7849b0fd1 0x1e5c296445f8876 0x31dc02d87e10aaa 0x11dc22f84710752)))))))) (q (q (q (q (w 0xfcc3f585550796 0xf2c23b843b1716 0x4142b243cb8fce 0x30609c80c087e7) (w 0x12620b2c1651491 0xf2c3a787e90976 0x114c3ef87e70b5e 0x1f9c21d82c90876)) (q (w 0x1f9c25b84a08593 0x117c21d88e488bf 0x3224253894288bf 0x4e42388baf076a) (w 0xb2421d83f302ce 0xe4247416788be 0x59c122403988a2 0x136464441678796))) (q (q (w 0xc45ce424589a6 0x164397845d014a 0xf2c3a781490352 0x16d4386864301b6) (w 0x264c18240318aaa 0xc408684710832 0xb24644816d0fce 0x117c0b387df048a)) (q (w 0x1f7c1e5816d0826 0x2e641f9403182ce 0x1f7c12280310ede 0x10ec164845f02ce) (w 0x333c66181a08063 0x59e09c809d14e2 0x270c051835f034d 0x2a4443581b90fae)))) (q (q (w 0x1f7c1e5874f0f1a 0x9161f9803108ea 0x62c15a8193016d 0x3040dc80870fae) (w 0x1f7c1e5874f048a 0x59c1f9803108ea 0xad469f41678f1a 0x34c25389831912)) (q (w 0x16454b872f02ce 0x1eec1e083a9078e 0x16d438586a91822 0x1f9c2aa84750fbe) (w 0x126401883cb0e9e 0x11d43ef83cb0e9e 0x2458062 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,32039854985043496312889349),(1,16979533911),(2,1148524018187550862),(3,1338775222962880103470760982626308),(6,163),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,10920940892388331790341),(16,262462633281657466569179332624),(17,77380661294731186580938902),(18,7305658334849832984711),(20,62871669684270893469147278),(21,421967749017621098016838501415330152333316),(23,8302007699759789449364),(24,118761685680180),(28,41542878107970445643208614003030007942),(29,7181353014),(32,2150098843603716459575852614696964),(39,117661570228367),(42,126457663250599),(43,1139537711398584407),(45,1040449723503157300),(46,10920940901734180749320),(50,138549739823144),(54,10920940888539705581585),(64,9335061407125809405977),(65,99517144965267),(75,130302598054029),(77,123709958054086),(80,17114554525),(83,990907379897245849),(85,1477224662806372377),(86,51512270613088359956207215455016247318),(87,99135754595085518851350553),(88,77077507502626044578029774),(90,13577272056596035665965),(96,968372886065676340),(97,123709756735696),(98,9798992004),(99,1878015339741216787),(101,990911779286212814),(102,122060220711065),(104,315820422545321557051095735418349363150980),(105,121510062096436),(107,116010960257179),(111,77380661434362018630697122),(113,76473081297118850762317849),(114,1657385142521823273),(116,1004420927289540672),(117,999920074092650643),(123,8117414155484079988869),(133,9408965503957450866842),(135,572008833883758614),(136,139101174259764),(137,9371990951566763475142),(138,6678405983749633261592),(142,8781695141208057888974),(144,824256599484997779),(161,1589840493960421398),(162,1139532215585505332),(163,99140034744123124386832405),(167,972861642084851847),(170,9372085527155850346583),(173,9445872500154771898583),(178,968376736168444051),(179,36890539545518284202947417862692732980),(180,139103321989303),(184,1139528366354800704),(190,812155769087243837049850224648),(191,4685968444013859758102),(192,9335065932172424085666),(195,77077322904563873509294228),(203,8228238735114278961292),(222,69822771831168171773386924),(223,140204712845475),(224,1153027620096917669),(225,106115422920873),(226,127558852722851),(228,16912769145),(230,14362632313),(235,119305065381912),(239,1008912431551160473),(244,810742502202318980),(247,9445768917363543703751),(249,756690509506289704),(251,202317321011297),(252,6936754980772325261457),(254,129757540163717),(257,1013430876867543236),(262,819750800968704134),(263,1035923583082487942),(265,1477237308465479748),(266,8560329705975002570949),(268,16912416821),(269,63476640706440619343634452076992585736),(270,9334921800491271078035),(272,102816216842384),(274,14647106643980540108804),(276,62871669760841434258440337),(281,8302016736649415344333),(283,127005875413127),(284,9408979025751449280674),(285,1806001728584532012),(288,10920940892388331913241),(289,8338919220998489481364),(290,67103316007396899702734900),(291,140204712927415),(292,127555496738949),(293,102266259734690),(297,307041168638452088749129244700),(298,1697926885419786295),(299,123709488013469),(300,8302007728900404797575),(305,65289779514856343071768708),(307,1612358492567167063),(310,990907379897245829),(313,210015244132399),(314,1148557009039663292),(315,170427993677839),(316,111233277801816093196886033),(317,37480722275684918933962796),(318,128452426897000134244352014),(320,860289795288826018),(321,7121258459653295325332),(325,7121267470701176307860),(326,9408879932813805527164),(329,1860056472072544343),(332,1842030526073356337),(334,1148557007093506210),(338,4685936913316963295240),(347,918838238302544004),(349,12148039833),(353,1335320),(354,463918594066292758),(358,61147023379684830647246023138948366382),(361,126457864577158),(374,1071984270166646959),(382,1878035133500973082),(384,3657725124163509793078142807580692743651999752),(388,124258908332187),(389,124828343131208804029096006),(390,9408911457463387553982),(392,968380035039117478),(393,5192923327529852774867304614961302),(394,8744644003431160627348),(395,1720444884026351671),(396,1017935025579524260),(397,8302021240249378291847),(398,307041168638452088749129302044),(400,1153027618351849617),(403,140202833797270),(404,1139514621251829917),(412,1153061707776245979),(415,1540300897656692758),(418,9445872500154570563729),(419,1153045214564933848),(424,999917328870719671),(425,869299743725289634),(427,1148524020670759074),(432,571993285661201328016884719763),(435,1148522920622260386),(436,140200551743650),(438,689133216293068935),(442,6752301057431852613767),(443,138548666638360),(445,83571004596248),(447,972892978501722245),(448,7895895594564756512854),(455,7895967656007152246870),(456,1491011),(457,932341889620869256),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(461,120411020517526),(463,178125984538628),(472,968372884052164660),(477,118761685418117),(478,117661570228358),(479,126457663250566),(484,89464348038150891455676441),(485,118209580834868),(486,15053020595190753755202),(488,923326993851793540),(490,121509860581509),(491,932334193106534532),(493,8523409190731657134287),(494,123709756571796),(495,108312969576589),(496,76776087713454534363095197),(499,1013430327178879126),(500,14967038149),(503,129661279064764051601522700),(504,986407079744086164),(505,810734254589788212),(510,6051239202691822452869),(515,120960776052883),(516,1067465274826399925),(517,1724939137671037008),(530,7969961829224420679827),(532,1135030266232430748),(551,123709555318932),(572,77380661366797578859495590),(576,1860056471602651158),(581,1153051809688305837),(582,227057674805310),(587,702630269400391773),(590,123709958054071),(592,138550545686580),(596,1139540462795194525),(600,810731502320386077),(606,633901772974222062692798464152),(607,4685968447862754230310),(609,7600977391658902708276),(610,119688342092277903713206338),(611,12080619572),(613,117659824758836),(616,17614218290707897049534109230584750124),(623,846779544820154508),(639,3506297),(667,140204712665245),(693,855786744074911886),(696,37782953658532082238308398),(697,65804250032556289873488973753290801193),(702,138554371571884),(712,8781695141208057700527),(714,139654017433774),(737,1144052860663316666),(739,103366241173657),(759,9482774996051469942962),(760,38387859353261304466300969),(775,1751936540138848260),(776,999903581418209427),(778,1787965337157812228),(780,1751958533056086060),(781,1823994134176776196),(782,1842008532686258180),(783,7748447747163028619411),(784,188574767759422),(785,31435871731111196889497625),(787,3547445),(788,227052842434582),(790,1148557007965921461),(791,3514641),(792,1769972931565568044),(793,13208337187766832390185),(800,3514649),(801,3547417),(803,120958896808083),(809,16040902799),(814,1139532215585407016),(815,3449129),(816,3481897),(818,3547433),(819,14352044320389790793794),(823,1819512527466643500),(825,14942340130748496445506),(832,2548009),(835,3547447),(841,9445746396616359346373),(842,2695489),(843,3547457),(844,100617461973145),(851,3481929),(852,3514697),(856,14610298737421724516418),(858,864771401797632064),(859,1134987379439861884),(861,963850593599782998),(864,3449175),(871,188023401275414),(872,684627416702812184),(874,31435650401719606072344584),(876,3514721),(877,1008886589873487968),(879,3383655),(881,4685941425712683999270),(884,810728206269186100),(888,657604719426961424),(893,3481969),(896,59378191638545),(903,119860593524856),(904,824242854582845560),(906,3416445),(907,13577290084189959888913),(909,99517748977797),(910,210560637919254),(912,1396163716931985415),(916,138003474841748),(922,11806488200064943972400),(932,4685909891719199383574),(939,99517144924307),(944,77380587521253595862704290),(948,4685909891719199383577),(954,4442283510990026319052137879928964),(963,123705327009940),(965,16913375373),(969,1153045214430691535),(972,140204712665261),(973,99517749076101),(976,1153060607324987597),(978,1148557009173881015),(980,572014334193418278),(982,7121127828872801714200),(987,10921089541962360733732),(998,76169447754543311553478708),(1010,8560329705973257527431),(1031,869295345343234198),(1041,100617461899397),(1042,860283745827127432),(1045,80273342496888),(1047,1477237858892283912),(1052,139102717714579),(1057,8117454704923425013893),(1062,4464580475937247166512),(1067,89464532510089730620424200),(1069,140750441906359),(1075,188023401332823),(1076,104465887043734),(1078,108313439240333),(1079,869294245831483545),(1080,9408812373322977894598),(1081,3383639),(1082,3383607),(1083,154485544902678),(1084,1396185707164590121),(1086,210015244574782),(1089,138003475005588),(1092,17114521753),(1093,3383679),(1094,84122774044758),(1095,4685909891718998056985),(1096,3121521),(1097,981885336094474395),(1098,106115691282594),(1100,1013430876531761305),(1104,13577348634285194215472),(1105,1157494381789249600),(1107,140200014921878),(1112,869296994543542434),(1113,227055460081686),(1114,84122639728692),(1116,8560329705974398574767),(1117,262470492037476332793191841836),(1118,12617949331),(1120,140754602696880),(1121,120960708944025),(1122,1139534413736255650),(1125,1139529467074683028),(1126,103366375415956),(1127,105015844151461),(1129,1720444882952609847),(1130,1720444884026662999),(1131,855784546259771542),(1134,936828446482432135),(1136,1139534415280095380),(1141,76775054650753708889129102),(1142,139102718148813),(1143,38387195238940657437827113),(1145,4685936913316963606553),(1146,210562785665094),(1147,3449161),(1148,1153061709319880926),(1150,32039854985043497856811012),(1151,1135034664614461636),(1152,1139514621721690274),(1154,13614165527149926465544),(1156,1148548761762906291),(1157,100617461989524),(1158,1540300898059345990),(1159,139102919516317),(1160,103366241173677),(1161,139103322169540),(1164,3514711),(1165,9482639883112631419022),(1167,869296994543485073),(1168,1148555905367113890),(1169,31435650284601823887392776),(1170,31435023104310517017395208),(1172,67102135271651103778979985),(1173,103366375415972),(1176,1477234008789426184),(1177,1477234008789426201),(1178,990895284665163916),(1179,103366375415981),(1180,1477237858892300356),(1183,869298644079460514),(1184,851279847053607069),(1187,99517749108884),(1190,1139534963693428900),(1191,92368640614409),(1192,1139538264241578148),(1193,864776896872185881),(1194,105563586043929),(1196,257506036793989630105254789128),(1197,68007870329103000978653317),(1200,122060287959190),(1201,756690505815097369),(1202,127558516768901),(1203,227059285286982),(1204,1148555359906676919),(1207,7674638263315883761806),(1208,1585336894333091927),(1209,120960373129349),(1210,120960775782533),(1212,137454121574547),(1213,801727055402270867),(1214,12282208403),(1219,7674552683927042113669),(1220,84122572750871),(1221,8265069183311872639112),(1222,9445881522746383933623),(1223,990912327162503316),(1224,855770250930708622),(1227,76169411045732989051043988),(1228,99517748904069),(1230,118761685811348),(1231,9445881522746383933602),(1232,1333091880732508185),(1233,9445602264933125603473),(1234,9445881489759759777937),(1236,1477237857079926792),(1237,140201625510042),(1238,936845491261546632),(1239,210015244574814),(1240,38387453524886736060530736),(1242,8117414164280441471121),(1243,9408915964908889538722),(1245,1013430327178879174),(1246,968374535333118072),(1248,869298644079460476),(1249,869298643609600157),(1250,1148541614534697080),(1251,139103322169477),(1252,1153061709319757944),(1253,7342628397935618048132),(1254,139654017376430),(1256,1139534415212748953),(1257,14647012062339038109700),(1259,69825901346903),(1260,972877037260972165),(1261,1071983720075149383),(1264,1153027619626958993),(1266,1040435979809603759),(1269,9224227824150620029085),(1270,126457663250575),(1271,140204712665271),(1272,123709958054038),(1273,103366240837765),(1274,76472675441738631538253972),(1275,761194658957279365),(1276,1044962122310688903),(1278,972892981387763865),(1279,77681158625073231324913800),(1280,124807187701924),(1283,124806717800596),(1284,118210654806169),(1285,9445881521095975510191),(1286,139103322169492),(1288,1040432131183132807),(1289,13208364209916567281702),(1290,7305658333200229924999),(1291,999903582626168977),(1292,131403921899695),(1293,100617462079638),(1294,13577375654783514107952),(1296,122058073038998),(1300,1148524020133961878),(1301,138552827387990),(1302,792725353370058887),(1303,1153027619291496610),(1304,104465887043719),(1305,1139516821281816738),(1306,1139540462862303411),(1308,213310356627460),(1309,79172890468361),(1310,140200014946457),(1311,138004548583588),(1313,9408654724793481052317),(1315,968373435821629468),(1317,118209647976595),(1318,869296994543140880),(1320,1396149973036507155),(1321,106115154460822),(1325,9408843898520101027960),(1329,1139529467074879645),(1330,9445881522746316783736),(1331,122609976574072),(1332,981897982156210240),(1334,9408965499558397796542),(1335,1148557008100139198),(1339,1153027620096835647),(1340,118207634505848),(1342,9298127387684947132540),(1343,869298644079050780),(1349,140754468380829),(1352,120960709066900),(1353,12101532530699875459097),(1355,12101532540045589946385),(1356,77078319285468826546208958),(1357,9297974246605583335548),(1358,19932323944),(1359,3088713),(1361,990910128676315293),(1362,631419243840446821342454792354),(1364,45944641940083268456448024),(1368,122060220711062),(1369,10921224649951181832200),(1370,76473265944715673285705885),(1371,4685765761687045406742),(1374,626469296850763876290306211992),(1376,1720444882952626235),(1378,138000857333908),(1379,999917328870326343),(1380,999917328869679127),(1381,8523368657784918950023),(1382,99515802632220),(1383,1148557009174143198),(1384,869294244891959444),(1385,896315842521899142),(1386,9445881521098660233422),(1387,69823657410009289765077124),(1388,8117490733720443977873),(1389,936845491261546636),(1390,1153061709118554287),(1392,123153355612185),(1393,792713258406576263),(1394,76775312959219435050483878),(1398,936845489248256133),(1401,193520556818524),(1402,8523413689382341042342),(1407,9408979015304142626978),(1408,972877035583185029),(1409,227056064118871),(1411,118757524643975),(1412,118757524668551),(1414,1148524020133838998),(1417,103366241132692),(1422,707149264204210309),(1423,129757943226564),(1424,788221753742688392),(1426,12148162693),(1427,12282404997),(1428,118761685827734),(1432,106115020243117),(1433,7121298999747663904913),(1434,4685936913315822510097),(1436,1477237856945774609),(1438,3837386685927330594824),(1441,103371459602794642972270614),(1442,100617462063261),(1445,12148088979),(1446,1540278906014588953),(1447,207262103035926),(1448,137454457340082),(1449,120960776290437),(1450,887312492832915590),(1451,8117513254468970586246),(1452,1540287703248216083),(1454,9445881505701604638870),(1455,1612349146718330967),(1458,3080313),(1459,4464580488032411901977),(1462,103366241099924),(1463,69521425955105635693084806),(1465,1697914238821498888),(1466,9445881514501254799550),(1471,1139548160517439645),(1472,1697904892972556313),(1474,10330568524683177787400),(1475,1540282755445891091),(1477,972895731106570390),(1478,761192459732680849),(1479,118761350340756),(1480,9408879927867479834831),(1484,999917878962176135),(1485,1040453574143393927),(1486,123709823836368),(1488,3800421130838347161622),(1489,8191322758109539254407),(1490,1153045214430617753),(1491,139102650605721),(1497,8117436686676624883860),(1501,127006747730084),(1502,138554371571901),(1503,999919528296767623),(1504,13577299091389214629929),(1505,1720444884026400827),(1506,1720444884026400823),(1507,170434436251703),(1510,140204713017569),(1511,99517749035161),(1512,1040455772629491847),(1513,77380661434330680401559725),(1514,123705326993544),(1516,100617462005910),(1517,100617462030484),(1518,139654017433777),(1520,2576128490155799620174094440783916),(1525,99516138307731),(1528,999917878961578119),(1529,6641530511650326749316),(1531,1017926228882333860),(1532,1540300898059345942),(1533,116010624778388),(1535,1612358492567167014),(1536,1148541614803255489),(1544,12101532530699741241369),(1545,1148555359436914863),(1547,7464233776522854857858349510787138),(1552,65894242622850078675615876),(1556,38387453524888386267496496),(1557,14093884489946423287870),(1558,1008926177124515936),(1559,262470492037476332790507159556),(1560,1157564200911634496),(1562,4464607518978239553577),(1564,1153060608667254963),(1565,1067474069576982676),(1566,1657391190708682832),(1567,8560329705974398238855),(1572,1639378441399312428),(1574,1071984270166999175),(1581,14631420101),(1582,1657385142991847469),(1584,89464975227449398050234376),(1588,227057674805342),(1590,1540282755446136851),(1592,999908531435126919),(1593,14647106646730057334788),(1594,14905541226988472623148),(1596,170437120548886),(1602,1134991228871409788),(1604,981897982156111924),(1609,1135026966690889852),(1611,9408708777335999340706),(1615,981897982156013608),(1616,13577299091389214728261),(1620,131407076245671),(1621,59243416400319521383055493),(1625,9408965503957450809497),(1628,103366375415977),(1630,936828446616649777),(1631,792729751416569992),(1634,76472675441733133644497041),(1635,105015642783906),(1636,1008906931979452512),(1637,5608377720134768689176),(1640,626466274536057191738635370644),(1644,6678405983748827086872),(1648,9298172442926566744188),(1650,67706967156864590407270454),(1653,16980025501),(1656,210015244238895),(1658,15495837029652341907482),(1662,100615448461432),(1663,9408663735839751307384),(1666,84122774044792),(1667,1013429776952729720),(1668,123710025072760),(1669,140202699489400),(1670,9408843882573826580626),(1671,79172891058201),(1672,572014333119815688),(1674,10330568524684251570196),(1676,9297920205609078169724),(1677,138554371514557),(1678,6678505071188846551193),(1679,815247201408360596),(1680,1013431426018943123),(1682,1139514613868953628),(1683,140204511453359),(1686,1148541615004549240),(1687,79172890796057),(1688,9408965503957450866838),(1690,1135007721545826428),(1691,9298226487220197630100),(1692,69825901371479),(1694,990912325082054796),(1697,1040455773099253903),(1698,9445881522747994783951),(1701,1950128462002315286),(1702,139103053660280),(1703,1148557006153965730),(1713,1008876143573262423),(1714,7121267469051774681250),(1716,1153061709319610556),(1718,1008892084880941081),(1719,9408979015305954599074),(1726,100617462030469),(1727,13577375661930608123952),(1728,100617461874836),(1730,8781695141208057848015),(1731,3210012722241680384020),(1732,61147003097276738669403987538306531372),(1733,1130507972356915350),(1735,572013781216206870),(1736,85772108308545),(1737,633902377916684146285315596408),(1739,463918594066292761),(1740,9445746396615688159352),(1742,8523265057398753345686),(1743,3023159),(1749,999912929481638033),(1750,1261030437330010132),(1751,9408965504507206820030),(1753,12282257558),(1756,25233924137),(1757,178127125389316),(1761,990895282651799685),(1762,7637807827212045525128),(1763,139103389196452),(1765,105561170124825),(1766,123158188195865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539748 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11d43ef83cb0961 0x129c69e42c98062 0x34c2068166860b 0xc1464480a50172) (w 0x1d3c033872f00b2 0x104e164876f0796 0x60c37483b502cd 0x16405281a102be)) (q (w 0x19c39780870182 0x2a420c1c3cb0e9e 0x104c0c18c89094e 0xb243b78245073a) (w 0xed426181a08307 0xfcc0b38139013a 0x19c39781830896 0xc41e5874f00b2))) (q (q (w 0x522033c2c90ede 0x190c21d806702fa 0x16d438586a90e1a 0x1f9c1e5874f0aaa) (w 0x2a4c564814880cf 0x10ec03387bb00d6 0x1c3432183cb0e9e 0x15542da870b0d52)) (q (w 0x11d43ef842b0fce 0xe4c64440678062 0x6b43b78087060a 0x30403b80db056a) (w 0xc423a87df00ce 0x1c320b3c3cb0e9e 0x1a0bec5b51a96 0x181a003c2eb14a2)))) (q (q (q (w 0x6940b08b33066a 0x322405280070686 0x1dbc04383050642 0x1cbc0b387bb035a) (w 0x740be87d7036e 0x11a41a880c10faa 0x10ec3c687d9021a 0x36c2f183cb0e9e)) (q (w 0x19c2da870d0d0e 0x1f9c2aa84750fbe 0x29426140078062 0x2ea060c1a70346) (w 0x6240c8819901a6 0x225448f808b0662 0x1f5c3b780c106aa 0x1cbc3c681b9035a))) (q (q (w 0x36c1e5874f036e 0xc423a87df00ce 0xcd42504007800e 0x2340dc81910fae) (w 0xd0c43e87e080cf 0x30609c809d034e 0x222c06083f300cd 0xf2c3a785b50e06)) (q (w 0x1f9c23a87df0aaa 0xb243b784b90062 0x1e3f3805b000e 0x1d3c00381b70e5d) (w 0xc423a87df0796 0xc604e80ba800f 0xab448f89c31269 0x222c4d783b080b7))))) (q (q (q (q (w 0x1c26085b50e06 0x2a42003c7e70aaa 0x2d3c2da4067874e 0x34e2db80de8183) (w 0x165206fc1391745 0x9741404167851e 0xd542b5417d85fe 0x253c0a44183923e)) (q (w 0xef420a8a6c8333 0xe8c04484048343 0xbb414782f68113 0xbfc4664245840e) (w 0xa0406a88688503 0x32443440cf819e 0x16b41818307119a 0x33e15e8511019e))) (q (q (w 0x9ac06ac0f505b9 0x81c12581e50a42 0x33c00b82bd0a22 0xaf406482f28503) (w 0x9ac16e40c98502 0x92a164c1e50a42 0x14fc06482c91432 0x144400b80cf0502)) (q (w 0x25941ca40c9857a 0xe5c0f380cf8a46 0x144429f853d0416 0x312140c1c50192) (w 0x148a067c0cf03ce 0x16b40f282c9088e 0xbdc4e685f306ce 0x82c2a08053048a)))) (q (q (q (w 0x32415e8511019e 0x33a0e2c281038a 0x36e2064c5110192 0x82e035855b16e6) (w 0x1f92064c00d0191 0x14440e280c90772 0x15dc1b385c28193 0x7161e983070af6)) (q (w 0xbba122c5af1025 0xa060648539057a 0xb260f383a50a49 0xbb615e835b05dd) (w 0xaf441181211395 0x14c09883968243 0x79c0f28cc705ee 0xdac1774305857a))) (q (q (w 0xc1e0648539057a 0x1ac1bc86950785 0xc8642687630f9e 0xe7419082a103e5) (w 0x92c0f2826b0a4a 0x2504140834305fe 0x151c288830f060e 0x14e409083a90aba)) (q (w 0xc12090c0c9001a 0x24ac064800d0a72 0x5c412241218242 0x14e417681211022) (w 0xffc00741218192 0x7ce03381fd090a 0xe840e283050a49 0x4d45f582f706c2)))))) (q (q (q (q (q (w 0x2b4c2d681f3072e 0x4841dc83b30876 0x3415e85110a72 0xffc5de40c98192) (w 0xc0c0de824a8243 0x3415e88bd128e 0x14444bc80f50192 0x6f60f28bf68193)) (q (w 0x7161a9893f126d 0x312095c12b1421 0x3260648237164e 0x147a0f9c1e51299) (w 0x15643e7423798b6 0x12ac64f42818aaa 0x3d408a42ed893e 0xcbc3028760822b))) (q (q (w 0xbfe092836c85ef 0x79c16c82c10189 0x6fc0e4430385be 0x34a0dfc357039a) (w 0x12ac38741c98bfe 0x5840d241cd893e 0xc1e300898c860b 0xfca190c4dd0939)) (q (w 0xb1c0b24351820e 0xd861ac88d682cb 0x92208ac1010229 0xd5410e42498212) (w 0xc6e220831a843b 0x7121b3c4430849 0x158413d41c586b2 0xdb608283fc84f7)))) (q (q (q (w 0x99a057c553015d 0x345ae42678a96 0xa4e2a5829286f3 0x2cf21cac5530791) (w 0x72c06843978a96 0x72e2ac857281a3 0x9e2056c3d90159 0x153c42842798422)) (q (w 0x248413f853e874b 0x180c28543b18b42 0xf2600780c4876b 0x1f421f9c16302be) (w 0x4403f43fd8ab6 0xbec173400b8016 0x1fe045818e8023 0x141a209c4db1731))) (q (q (w 0x2dfa212c43309b2 0xab41c144418652 0x6fc125886d0887 0xafc0c881e508ae) (w 0xcb443782df0b56 0xc3e8444b820e 0xd1e26b834688bb 0x1ea222fc1f10dc5)) (q (w 0x1a04175446783e2 0xc843ff44699342 0x11be0d5878288d7 0x8b2242c54d1439) (w 0x8b60f081c31162 0x121e2d881e10fd1 0x2da247c1e70fd1 0x2a940ce825d04d2))))) (q (q (q (q (w 0xd0c42881a11532 0xba417382c503d6 0x21945e785a5057e 0x434094883d17f2) (w 0xb7c0dd8743029a 0x1f443da848f140e 0x1c34343837309ea 0xb2c004870310e6)) (q (w 0x6ec3a1419d81fa 0x6760ce80750343 0x42a134c25b1485 0x30a2085c5bd02c6) (w 0x6cc409448f8afe 0x2f5224cc84703be 0x1e0c24c8b4b1a32 0xf404b85248933))) (q (q (w 0xf61d381e70a22 0x2ea04bc1b10e85 0x10ac42344018802 0xe7424880a68937) (w 0x1aa436c83c709f2 0x285a1e3c5b50e16 0x126c1e384c1112a 0xb0445e89471382)) (q (w 0x1d403786b7087e 0xff40a68059012e 0x1e0c3da8787108e 0x276203ac8610932) (w 0x321404bc37f0b56 0x1d40abc15706ff 0x27042c68606878f 0x7ac1a185451666)))) (q (q (q (w 0x1c3434382e905ce 0xef401e89e10b6a 0xff422d87b50852 0x214415f85a90012) (w 0xaf43ff87d1058a 0x2c9408685ab12e6 0x11ec03a814b0932 0x218403a8c85078e)) (q (w 0x1d60ab8150807b 0x204c0abc1b30f05 0x10fc0af861e85d3 0x204c0d0806f0d6e) (w 0x2704495406f85d2 0x10f424f88988343 0x2f541bf815085d3 0xdfe423847b0202))) (q (q (w 0x53203ac10100e9 0x674642806f80de 0xdcc08087d11b72 0x1ba0cec86106fe) (w 0x1be1bf810113ee 0x1e6c1d185ab014d 0xe8c642806e8747 0x55c1b984b9033a)) (q (w 0x55c1bf43a386fe 0x2846938c9282af 0x2fe43cd88650b4a 0x21cc037810d190a) (w 0xdcc23b883d06fe 0x67468f83a300ea 0x342037c1570202 0x14445dd82db0492))))))) (q (q (q (q (q (q (w 0x16d42438547074a 0x347c11e806f0e06 0x21840808157033a 0x349c134838280df) (w 0x12e42538c9306c6 0x21bc2d287b50896 0x20f401e832d05be 0x1bc409810108ee)) (q (w 0x2142068c07510c2 0x7ac2bf890d13b6 0xd0c1728c2b1606 0x34443283e10992) (w 0x1c0c34388731116 0x21bc2d48db90e1a 0x204c0ef803d0fa2 0xdfc27a810100de))) (q (q (w 0x1d423b883d10c2 0x1ffc3da8698807b 0x11c1ba403d807a 0x6f2037c3610d6e) (w 0x12ec55140d18742 0x6761998bd282af 0x13940a28abd0bb1 0xf2c3c68239133e)) (q (w 0x1fac30085b70a6e 0x51626387e9000e 0x12fa11cc45b0995 0x156c549426983e2) (w 0xd861e584ca85cb 0x1e00384cb0fcd 0x6e43a783610fcd 0x12b40e443618fbe)))) (q (q (q (w 0x1fac3c684db0942 0x132c3f38361000e 0x8e43f340078fce 0x7240a287dc8393) (w 0x82003c0070fae 0x862cc859d04a2 0x24fa0a2c41913d9 0x3b416c41c993fe)) (q (w 0xfdc04c42398582 0x8f41568825017a 0xd866a78a6e84a3 0x1a1bac93f000d) (w 0xd24134432f865e 0x68407a806e84d3 0x70c4588bdb1afa 0x22f454d406f8f6a))) (q (q (w 0x6863da893f0506 0x121c0378b670ffd 0xeb41d2803d0eca 0x8b2037c00310a2) (w 0xc3da806f0aba 0x8140ff81a08387 0x1be03780030386 0x34d20d0c0f51535)) (q (w 0x70e15e8a1b164a 0xa2c0d081c51461 0x70e3ff87b50386 0x11d4116c1ad108d) (w 0x41c3c1803d0eca 0xa0c6c3883c8507 0xa0e06d803d0eca 0xd7c44a893f1221))))) (q (q (q (q (w 0x21dc6d6428b8f6a 0xe6c068801486ff 0xdfc0868b8b112a 0x1d943da80db0506) (w 0x2c4a068c343007a 0xa0e1af8895127e 0x346068837f8f6a 0x34441e81170181)) (q (w 0x3061a1803d0eca 0x16ac06081a106fd 0xff43e8828b0b52 0x48413640c18386) (w 0x79c1d381fd05be 0x16a42d582c10d6e 0x48659280d18342 0x722145ca9d0729))) (q (q (w 0x211c3a189a30a02 0x1d943da81ad0352 0x1adc0058a7f007a 0x34416c803d0242) (w 0x32fa090c1a10182 0x1ed40d48743123e 0x10fc22b800b07be 0xf43b28b250d6e)) (q (w 0xb6c196831f14fe 0x68406882d91382 0x96400a400b8242 0x13745cc40d18636) (w 0x48621d800b08ea 0x41c0e4c1ad0f05 0x96601e8765108e 0x8b601e822d0ec9)))) (q (q (q (w 0x214430383b91549 0xe0c145824b04fe 0xafc0e781e5070e 0x29fc16c82df0b52) (w 0x1d9412c87b5045a 0xff43e88121007a 0x48600580c10386 0x133412cc6150395)) (q (w 0x11841a680dd01c2 0x21cc37d82e71a2a 0x1c0c38486870c86 0x21942da8d110e1a) (w 0x45c4168859051a 0x1d946cb885100d6 0xff43e8822d007a 0x48441e800b007e))) (q (q (w 0x1994036400b8386 0x16d448f870d0e86 0xf43b287b50706 0xb6416f82bf039e) (w 0x2c53f8783020e 0x2e1fe87d10182 0x17e2060c4111211 0xd3417e41218b7a)) (q (w 0x8b626e89f08387 0xc12145c4a7131d 0xa3648f82b3112a 0x1a159c4eb14b5) (w 0x4b456540c98192 0x101c5a986b485fb 0x47e08f80c4860b 0x31219cc4e50671)))))) (q (q (q (q (q (w 0x1312079c10501e6 0x9cc13e437f93a6 0xd3c13b858703ea 0x9de257850883eb) (w 0x1a13ecb551339 0x10740cf439b8b62 0x4d406243a38346 0x11c17a4135827a)) (q (w 0x1bc00543a58092 0xf43b2400b907a 0xf1e2d7884680df 0x20ca1e5c0031069) (w 0x14c0d343df8006 0xff647a85e687c3 0x482203c411086d 0x191c062412189aa))) (q (q (w 0xfdc203441d9b86 0x10a609c8aca880f 0x2792205c40b11a9 0x13b4239435986b2) (w 0x672243c3b30897 0x25040c8419d86ba 0x35616080d486bb 0x1266003810715a1)) (q (w 0x2f1208fc11f02a1 0x4b4062449d9116 0x12c62c58b748943 0x11e62c5840d08f1) (w 0x1a250c4a115ad 0x48c56b427d84fa 0x325c4d144a18942 0x10f41f844c3934a)))) (q (q (q (w 0xb6616c800687e3 0x47e5838b01023d 0x692262c2091549 0x7e2263c0a306e2) (w 0x57c2638a431282 0x22c52141f981e2 0x3082265c4c70312 0xc94262400f801e)) (q (w 0x4e0098941066e 0xc562d584470629 0x262192c2a1156d 0x26605e80b904be) (w 0x128c05cc0150791 0x2e212fc4b31a42 0x21c21c40198032 0x2600483f30316))) (q (q (w 0x2e62c584eb11f1 0x1a040c081000d 0x54007418b99d6 0x129425b8018801f) (w 0x1ad21e4cd6f002b 0x114a1f9c1330272 0xe62dc84a50072 0x27aa223c32d000d)) (q (w 0xcb619682bf06aa 0x13ac438841711f1 0x128e094815086ab 0x1f1422ec5af08b9) (w 0x13bc09986108967 0x41403344b786c6 0x234516841c898b 0x13c46d544d58972))))) (q (q (q (q (w 0x13a62d1845489af 0xb4a1cdcceb0735 0x22c4b780b70096 0xf5403342d3828a) (w 0xe6e1cd87d087ab 0x1a24ec49d0e05 0x41c003425784ae 0x12e41d0845889d7)) (q (w 0x3e607c800689ef 0x2c2280c869000d 0x1a058c3d909ca 0x41c1ae42c18582) (w 0x1614139859c820f 0xeb42a78b6684e7 0xcde19b800686bb 0x1a0ecc1d9000d))) (q (q (w 0xb5c00344e590de 0xb6e16d800685af 0x1a18fc31f000d 0x404003432b8656) (w 0xb7616e80068203 0x1a16fc2df000d 0x3c400341038206 0x3b6076800681e3)) (q (w 0x1a07ac0f5000d 0x42400340fd81fa 0xaf615e80068213 0x1a168c2d1000d) (w 0x78400342bf857e 0x7960f2800683c3 0x7a20f3c1e7000d 0xb5400341e98596)))) (q (q (q (w 0xcee19d800685ab 0x1a284c92b000d 0x2504003450b9b02 0x14be48580068a57) (w 0x1a298ca29000d 0x28f4003453593e6 0x14ee4fe80068a73 0x1a2a0ca09000d)) (q (w 0x265c0034549928e 0x153e48080068a9b 0x1a2b0ca1b000d 0x268c00345659332) (w 0x15a650080068acf 0x1a2b5ca07000d 0x292c003457394c6 0x161e3ab80068aeb))) (q (q (w 0x1a2c4caa3000d 0x29fc00345938c5a 0x167e56680068b3b 0x1a2dcca47000d) (w 0x2db400345bb968a 0x170e5d980068b83 0x1a2e5c899000d 0x2d5c00345cd8e36)) (q (w 0x17464e880068b9f 0x1a2edcbcf000d 0x20c00345dd9186 0x77e0ef80068107) (w 0x1a2f0ca8b000d 0x2b4c00345e79696 0x9b613680068bd3 0x1a0c3c187000d)))))))) (q (q (q (q (q (q (q (w 0x339400345ed97b2 0x184666c80068be7 0x1a309ca43000d 0x347400346179972) (w 0x189667f80068c3f 0x1a315cd93000d 0xb2c07145c78b8e 0x556165815481c7)) (q (w 0x1a25ec2cb0979 0x7f400340ad815a 0x926124800683fb 0x15a15dc2bb000d) (w 0xb2c5f940578596 0x29e05380068597 0x1a204c409000d 0x714003462d917a))) (q (q (w 0xbde17b8006838b 0x1a164c2c9000d 0x6f400340cf819e 0x45608a8006837b) (w 0x1a181c303000d 0x7cc0034635964a 0xba6174800683e7 0x1a01ec03d000d)) (q (w 0x2b14003407580ea 0x55e0ab80068c6f 0x1a31ccbfb000d 0x1bc0034097812e) (w 0xc16182800680df 0x1a005c00b000d 0x35400342838506 0x6860d0800681ab)))) (q (q (q (w 0x1a11cc239000d 0x47c00344c38986 0x7e60fc8006823f 0x1a265c4cb000d) (w 0xc5400340138026 0x18ee5988006862b 0x1a196c32d000d 0x12e400c4007820e)) (q (w 0xafc2d64107894e 0x26d430944a78b7e 0x57c1e845ad8a56 0x69c0d1870f013a) (w 0xdbc67e810b09ae 0x11d4065410b801a 0x68e11483748197 0x8a62d9856b0a41))) (q (q (w 0x26221e8c1b10e81 0x24641e286cf00b2 0x10ac31986e50d52 0x1ff21e2c3ad0a96) (w 0x34e41e288630c4a 0x125c2e443c58b66 0x1bdc2c687150a56 0x15fc205859910c6)) (q (w 0x171c1cc830f189a 0xffc22b85ab087e 0x9243d8851f0ada 0x1f44c4440b8742) (w 0x173c439802908c6 0x10541e0830d0d42 0x316c1d482870512 0xec429e8c4d0a7e))))) (q (q (q (q (w 0x92c5a8858d0b7a 0x2ef411481e505a2 0x8541ce82490f62 0x10ac140840b11fe) (w 0x14442d984a70b8a 0x21143e783c5109e 0x31340f289b6842b 0x129c10a830305be)) (q (w 0x102c47f8449088a 0x10ac2d985c50f62 0xf1442785110502 0x75c23d88450f9e) (w 0xc6422b42158282 0x8a61d085ab05a2 0x14aa017c47b005d 0x25d2124c4cb098e))) (q (q (w 0x11ac41e428181fe 0xc840b84319908e 0x56c349417182d2 0x11d448984ad0c0a) (w 0x5c60b887f30fda 0x1fd409d85b10a01 0x5c618c81711066 0x204c22d85b10015)) (q (w 0xd2c1a781710006 0xf9c62d41718686 0x10ec23a89131716 0x134c1198a688633) (w 0xd2e21d847507b6 0xec6255849f14d1 0x2e641d885b10609 0x10ec23a83db0696)))) (q (q (q (w 0x4bc285434b9022 0x676300819c825f 0x20f21d8c1d110ad 0xe3c5ea43e78316) (w 0x102e080808303be 0x87c330870916c9 0xa8c0348557088b 0x112608082df039e)) (q (w 0x110c12885af07cd 0x112439c8381013e 0xafc35d824b1076 0xb6431681e703ca) (w 0x1f14080879f05be 0x20ea128c8070816 0xcbc41e83818b5e 0x2f02128c80704a2))) (q (q (w 0xafc55243e78b02 0x1126160897a8817 0x156c14f80690889 0x79c35d82ff0e72) (w 0x40416f862d039e 0x172222c83b04a2 0x1c34332814d00b2 0x79c446855b1b72)) (q (w 0x20ec1288101039e 0x11ec0dd883280bb 0xbfc39c815108c7 0x28aa0a8c88d0d76) (w 0xe9c0fe826d0bae 0x18e416d82c102a2 0x20ec222805d0ad6 0x15f202ec2510202)))))) (q (q (q (q (q (w 0x7f4136826b0bae 0xb6c1148639074e 0x1ce20a8c1e10ad6 0x22345c6815308c6) (w 0x1704041838f02a2 0x944080805d0f8a 0x20e14285fc80bb 0x3a0a8c4ad07bd)) (q (w 0xf1a007c43f087a 0x3d416d425187be 0x9b61ab85f684d7 0x68c15680a30801) (w 0x71417a42ad86ea 0xf7e5c3861c871f 0x862200c1350a01 0x174403a443d8aee))) (q (q (w 0x1d623a85b10b5e 0x2e642f4803900c9 0x2e7421a80190136 0x11d421d87890332) (w 0xe626e80db05da 0xe741e084230a0d 0x43423883a908a2 0x11d421d84dd0072)) (q (w 0x1aa4386864305da 0x1d342aa85b50e16 0x10ec176845300ea 0x1094396403988ea) (w 0x244c256839d1672 0x1aa401c85af0fa2 0x1d342aa85b50e16 0xe6259847500ea)))) (q (q (q (w 0x2b62032c1e505b9 0x2a7c54b40758972 0xcd46e141998b6a 0x16bc1cd42ed8976) (w 0xe601c87c712c6 0x10ec2ee8b8b0cb9 0x4a423b85af0fa2 0x11743e280390e9a)) (q (w 0x142201cc7cf0b62 0x10ac61e439b83ca 0x1c0c44582728783 0xb72139c7090df6) (w 0xb2c238442583ce 0x18142568792888b 0x341c51d839688a3 0x38c4278d990846))) (q (q (w 0xf3c2d8883b022e 0x18142568ba507b2 0x11121ecc45108ea 0x9dc2828453081a) (w 0x13644e3843b08ea 0xf643b180030eb2 0x9de30284ad174a 0xf666cb88c50071)) (q (w 0x56e23a815b0979 0x15c3b183d9109d 0x56c00685b11076 0x6020adc2770c0a) (w 0x1dd20c0c4ad001a 0x3c48f88e101de 0x1e8421c82b70032 0x28cc23d850f0502))))) (q (q (q (q (w 0x12b40c08323066a 0x181413b800d02b6 0x3c08882f6801f 0x4462088d84801f) (w 0x2f342bb8d2d01a5 0x2c1a069c4ad0bfe 0x6bc422874108f6 0x1ec4069415b8366)) (q (w 0x1e040ad882a81a7 0x3fe07f80fb01de 0x12b43d8828104c5 0x3fc23d88e1087e) (w 0x53c140882a82b7 0x20aa0a7c4bb1072 0x67c0af8181963a 0x1ec466280a306e2))) (q (q (w 0x103c4c342638976 0x58c0af84f31056 0x15120b1c19f034e 0x1ff4477884f0a22) (w 0x58c143836b051e 0x3314051826310c6 0xbfc22d84bb0f62 0x6cc3c081bb0e82)) (q (w 0xe407f815b108a 0x261c075882a82c7 0x98e1de840d082a 0xbfc1318b8d02c5) (w 0x12ec3d88cc50146 0x1e040dd874108b6 0x3fc0ad88450366 0x218c2d1808282c7)))) (q (q (q (w 0x115c0cb80b7104a 0x1ff41d380870e92 0x4340938d050296 0x3314051814f02c6) (w 0x6ec3c087410976 0x1ec40ad88450366 0x1c4415408381fe 0xf5207fc03900ee)) (q (w 0x20c41d414b820a 0x1d8a0a7c1290107 0x185c01c415b8b5e 0x218c4eb884e82c7) (w 0x78401c41979076 0x3c0b487f283c3 0x9de0d6877884c7 0x128a140c42f0e2d))) (q (q (w 0x2ca2143c10108ee 0x40409681530096 0xa1c02e428f88ee 0x8d611a8038850f) (w 0xb7a15bc5af1089 0xf207ec0fd03ce 0x161c01c42f78b5e 0xf5622382de8647)) (q (w 0x9d21ecc1c50801 0x9d6197859307fe 0xb621ffc32f05ed 0xb0416d44018b52) (w 0x3e41ea40ed81da 0x10560e2850087ab 0x31213ec28f04f9 0xafc467428f80e6))))))) (q (q (q (q (q (q (w 0xf54272838d070e 0x48c096882a871b 0x213c5e881068247 0x1b4c1ce8b0308ae) (w 0xf562ac84f90daa 0x12440c8886d014d 0x17f4260806907aa 0x293414286070862)) (q (w 0xa1c42283830886 0xd5c07c87b10496 0x20ac2e2838d0c0e 0x10043d880fd0472) (w 0x3e616c85ab0b4a 0x13d43a086070acd 0xa1619787b1112a 0x111c1c6c1b10f01))) (q (q (w 0x20aa142c32b050a 0xc0a1eac2ff0c5a 0x10c614288b505fe 0x10c43a0818b0719) (w 0xafc30381c08863 0x10c427a82df0b8e 0xc3034431908a 0x71c1438283070e)) (q (w 0x69a218c43105be 0x3e411c80051a1a 0x5341108303008a 0x77c01c8d0507aa) (w 0x180401e838304b6 0xb7c2188363070e 0x169416c400581fa 0x71c0c38004808b)))) (q (q (q (w 0x282c1c2400585be 0xbda07cc3570496 0x71c02280f90c02 0x1416c82bf05be) (w 0x2c22002c2df03ca 0x92c09280a91236 0x3f40f28283018a 0xafc0e082c1038e)) (q (w 0x1421882df05b2 0x151c58f884e800b 0x3e610b821f03e2 0x1f207ec47b023d) (w 0x2f5423d80971612 0x25c14740fd81fa 0x3f45ea847b0bce 0x3f61ff8004812f))) (q (q (w 0x3f442283d10f01 0xc7c48f8097088e 0x49600282bb1182 0xcbc01e85af0509) (w 0x7062d78780830f 0xcbc01e8187056d 0x4960028125012e 0x77a0c3c2851089)) (q (w 0x14542b541c7812e 0x14ec289821483bf 0x71c2d3856b03be 0x25c0c3832f007a) (w 0x17ba0efc0fd000a 0x350c0cf81a701ae 0x35c1e2884e81af 0xb4422d85651a0a))))) (q (q (q (q (w 0x304c2af40d78072 0x8a42048d0b0a42 0x77c06b86370bb6 0xf418f8447050e) (w 0xdd40e3837d065e 0x1404b81870576 0x2112002c0fd024a 0x1604b800501fa)) (q (w 0x12039c0730071 0x1c642e440058202 0x35e0f88924812f 0xba07ec2330e1d) (w 0x8c401c402f81f6 0x13b42738c2c824b 0x5c60b88cf0830f 0x71e2a58555109d))) (q (q (w 0x4dc09885cd0da1 0x14e46c882bd114e 0x91c0ad806e83bf 0x77e29c81df0eb6) (w 0x173210ac36f0a01 0x85e3bd8cc9057a 0x4dc09885cd0189 0x1e0a10fc215057a)) (q (w 0x85c10f82470382 0x77c0dc81ab042a 0x36446b6875a8383 0x404093850a83bf) (w 0x85e2b286d0842b 0x1d6210fc5af00dd 0x16ec663422186f6 0x14d44ad81888453)))) (q (q (q (w 0x8a42804231810e 0x1cea119cdb30453 0x1d6a11cc7250372 0x28b2123c1b50376) (w 0x22c36d8509119e 0xd9408180f10a56 0x142c1798561198e 0x3c615e87a30a02)) (q (w 0x3c40dc82c30451 0x3c610a82470472 0x14ac0168b2105dd 0xb6416d8087198e) (w 0x1844368802d8a92 0x8a60b682bd0586 0x1e8c66481030059 0x4dc09882290372))) (q (q (w 0xaf4123823901e2 0x97c004402d842a 0x40c5768433086a 0x4dc13f80c50146) (w 0xaf41b582ef0262 0x31408182308013 0x3409881370a56 0x85a004c02d0012)) (q (w 0xaf409b81310c22 0x1bc2016c16d042a 0x6d409b81310b9a 0x8cc15e8009005a) (w 0x1e040d587628013 0x2d942468702805b 0xd0c0d587850efa 0x4dc15e8a110382)))))) (q (q (q (q (q (w 0xc8411040f18012 0x85400481df01e2 0x140410a8009005a 0x167c2b240f1826e) (w 0xaf428081310036 0x6e00481ab01e2 0xe6a081c0030ef1 0x167c2a641318a9e)) (q (w 0x6ac00d83210206 0x240ef8373057a 0x1ba00dc0f1042a 0x140466385af0262) (w 0xb0c110813b0ac2 0x2401682150036 0xc3f94009842a 0x3c651f85de8037))) (q (q (w 0x38a098c0050f59 0xb1c10e40e38282 0x61e26e81868383 0x359210bc2470471) (w 0x103c23c421d857a 0x8a600684a08443 0x7e2067c00d019d 0x111c1564017802e)) (q (w 0x68e22381a283f3 0xaa118c55104d1 0x1564491402b83aa 0x8e615780388467) (w 0xe2123c2b10071 0x76401c41db83b6 0x96e154803883b3 0xe212fc2b50071)))) (q (q (q (w 0xaac01c42698aba 0x89e113803884ff 0xe203dc07b0071 0x1dc01c407980f2) (w 0x1c6038803880ef 0xe20fdc1fb0071 0x81401c41ff83fe 0x7760ee8038840b)) (q (w 0xe20f1c1e30071 0x80401c42238446 0x8ae11580388403 0x83201cc22f0071) (w 0x844107420d8422 0x7a610881e8841f 0x157a117c2110571 0x84403e42838422))) (q (q (w 0x8460f0852280fb 0x18540e18cf50395 0x3840bb816f01ba 0x126a0e5c2e10722) (w 0x51e0a3828584ae 0x10ec2c4844b020d 0x3044172839d0752 0x20f408687830aae)) (q (w 0x52468a883d050a 0x1e0c03586410d52 0x1634186428589fe 0x10ec101428786e2) (w 0x15dc10c81e08407 0x144428f85230ab2 0x71c2aa83a10a8e 0x218c2bf826c851f))))) (q (q (q (q (w 0x9b63d8826716be 0xaa62d085d90431 0x26a2155c6050431 0xaa2156c7411476) (w 0xf4c1e782370556 0xaa2157c4030956 0x28ba154c4030956 0xaa4292822703ba)) (q (w 0xabc20183a10f62 0x10f420242278556 0xaa625583a1086a 0x45c0f582f50ff9) (w 0x16041cb8533021a 0xde2155c84f075a 0x13ec155886312ce 0x225421e84050a06))) (q (q (w 0x10bc42783ad0f62 0x99c43142af8dbe 0x28fc28184fb15aa 0xabc2bd81dd080a) (w 0xf3c15686a10dbe 0x28ec3a0884f075a 0x27c03880bc855f 0x3d412d8093018a)) (q (w 0x18ec31a8375088e 0x14942d485690ad6 0x12ac202822703c2 0x9b204fc7b10742) (w 0x149451f85a90c76 0xabc35081e10dbe 0x140c68383f7055a 0x1d8c14783d3013e)))) (q (q (q (w 0x20ec42783ad08f6 0x27e25583a10406 0x225460082ab10c5 0xab421786a10dbe) (w 0xeb43d887411476 0x3d422b4227909e 0x1dc03880c5087e 0x89c12f82a9017e)) (q (w 0xfd42bb878b0af6 0x80c41d828f013e 0x11ec3b184ab0742 0xe3c04e820e813f) (w 0x13f467e8a21034e 0x1ec415e85670c6a 0x11ec3b18d970ffa 0x16c0184227909e))) (q (q (w 0x21842d9822680b7 0x1ff43d8835302d2 0x213c23d87631b2e 0x872136c2031076) (w 0x19944d081eb087a 0x1d0415682a30d56 0x1ec4147857b04da 0x27c6cb87fd075a)) (q (w 0x20ec427847b0ec6 0x9b625583a10406 0x149c33281cf00d9 0x1d0415682830d56) (w 0x27c1d6828f0553 0x20ec427847b0ec6 0x9b425583a10406 0xabe14185268557))))))))) (q (q (q (q (q (q (q (q (w 0xd4c15781e9044d 0x10d40448405011e 0x365c3fe826d0556 0x80c41d87b1013e) (w 0x11ec3b184ab0742 0x2340164089909e 0x12ac1d08405011f 0x10d423d80891022)) (q (w 0x197c5ac8300813f 0x2bc03583ad0d82 0x42c082872883d3 0x15fc43184e312d2) (w 0x416427859b090a 0x412085c8f703d1 0x6ac3c0810b0df2 0xa3c04f856d0542))) (q (q (w 0x1ff404488111052 0x213c23d87631b2e 0x12ac1d082031076 0xaa42b68280813f) (w 0x204441d884f075a 0xa7c08586f90e82 0x20a4147809f0e82 0x20ec427847b0ec6)) (q (w 0x204425583a10406 0x23c3a0409f8112 0x204423d8763036a 0x341c697408f8112) (w 0x4140478404820b 0x11ec3b180891022 0x23e1e984ab0742 0x24a20f4c63908ad)))) (q (q (q (w 0x89e3fe84c1021a 0x1b3a136c4eb0321 0x1ec45a68867044e 0x9fc56d4227875a) (w 0x6d43a085b3000e 0x15dc3c58861005a 0x1ec41e98105011e 0x27c408847b0ec6)) (q (w 0xbba003c0890956 0x10f410840898402 0x23e1e78269046e 0x11ec3b180e30431) (w 0x12ac1d082031076 0xe84047409f800e 0x312047c51107a6 0xf7a02dc97d00b6))) (q (q (w 0x22ec1e684c103a6 0x344419f81a703da 0x11c4d0824105f2 0x225414a8a4d10c6) (w 0xc404e8c0111ba 0x6a443986610e82 0x18f431f803f1022 0x3454062802d0f02)) (q (w 0x215406d80f509d6 0x45c03588290f62 0x1d02071c1090ec6 0x2042082c1a911ba) (w 0x64422388dd1a5e 0x3144fc81050f02 0x7a421f81e70a32 0x15dc3c580e308ae))))) (q (q (q (q (w 0x1d8c047883b07c6 0x14440de828f08f6 0x1c04f80c90ffa 0x38e25583a10406) (w 0x344433380011471 0xcfc0598b3904e2 0x18bc354824b10c6 0x198c1968c0110e6)) (q (w 0x10bc03688110cb6 0x1ca43a081b50546 0x21541f184eb011a 0x23c03588290f62) (w 0x1ff408b81bd051e 0x11ec3b1809f0192 0x14940e782031076 0x101404280070a22))) (q (q (w 0x61d084ab01c6 0x11c2a28bdd0179 0xea426081a700a2 0x27408b8b4d08c2) (w 0x2160bc81ca80db 0x1b0432186fb1a2a 0x1b436386bf0d86 0xfe21f8399007e)) (q (w 0x18fc14a86610481 0x36c16a8d150706 0x218c688803f08ae 0x24c4088c01112a) (w 0xf3c000802d0f02 0x1ac41d87b110aa 0x11ec3b1828f011e 0x80c06487fd037a)))) (q (q (q (w 0x12ac202809f0592 0x14440718525039e 0x9b2000c3a1000e 0x6a44088781088e) (w 0x341c1fb8741036a 0xf4c3b1809f0002 0x62000c47b0956 0x5a43a84007893e)) (q (w 0x1b61a5880a807f 0x2592047c3a70a81 0x24e134851103c6 0x27e2388145034d) (w 0x16042a98d890909 0x38e0f0852e8167 0x416422845b04a1 0x30b20a2c07115c5))) (q (q (w 0x6f63d18275053a 0xcac1ba81fb0439 0x2e605c83c88397 0x74e26d841316dd) (w 0x136c23a81ef0135 0x114c5c7800683d3 0x48400c40078bd2 0x18d453e41218962)) (q (w 0x2f420380b683df 0x15fc32988a1052a 0x22c123826e816f 0x77429041fb83ba) (w 0x1e406241dd8af2 0x1c4115407980e6 0x4f42f642038402 0x414419421d8402)))))) (q (q (q (q (q (w 0xdbc09d802284a3 0xa641e6402389de 0x2d612780b484db 0xfca127c1e10455) (w 0x34c405b827180ee 0x1d4213ac80b0bfa 0xb72140c1b90012 0x7ac509428f8b56)) (q (w 0x8e412d86128533 0x1d92154c3630706 0x15e40fd403f807e 0xce46b4801883f7) (w 0xcbc0068601053a 0xaa622382a8853b 0xe4c13783f5086d 0x331205fc08b017e))) (q (q (w 0x2c32137c3510976 0x83a155c7a51952 0xce40de420f8512 0x6f62f188091862) (w 0x1092032c33700c9 0xaf409e81350b3e 0x17d42d28064827b 0x362c026820e8513)) (q (w 0x13609381a71966 0x7e02f801f1709 0x9f202fc3710b59 0x11dc2ee81010baa) (w 0x87a107c60d0b62 0x17741fc801906aa 0x50421d85b10a82 0x2c610784770162)))) (q (q (q (w 0x349c19480df0839 0x316c25d85b70876 0x77c107c1570142 0x9f600681bb0e4a) (w 0x13bc0ef820f042d 0x18342d880b1001a 0x12ec02f8274841f 0x2554074873309d6)) (q (w 0x16d438486fb036e 0x83c40487530856 0x178c30685b70b62 0x17e2aa80b1001a) (w 0x17c2d885e11b21 0x91c4b7420f8162 0x17d4052841106d2 0x9d60068ad50bf2))) (q (q (w 0x1c603880770189 0x6e4058820f06ed 0x83e5e38ab080ef 0x85c13a85b7078d) (w 0x2c403b84ef03be 0x9c40d3407780be 0x202c2fd8653016e 0x83a05bc8090856)) (q (w 0xd0c1b4824705a6 0x25540748733016e 0x1c2434386fb036e 0x1fb43a985b50e1a) (w 0x155402f80771012 0x1de058800d0bc6 0x8e03b805f0045 0x64062808d0289))))) (q (q (q (q (w 0x4cc062405f8296 0x16cc444876480ef 0x74c04d8417159e 0x2b3c10f84750876) (w 0x11d40e9809b082e 0x93a058c43b0046 0x1561df80550096 0x16c405bc5af0261)) (q (w 0x7a2058c5e30162 0xe9c06240e98c06 0x16c42f4899d0266 0xc9c23a84130136) (w 0x8e006843b0046 0x211a0a5c1bf0bf9 0xa7407480b10392 0x3401185b10552))) (q (q (w 0x545a940238b5e 0x10ec23b82291722 0x3430080b88163 0x6fe23b82288173) (w 0xa1c5cd826f03bd 0x1d6c3a981bb0e4a 0x16c4011843b0162 0x2c62d8821f001a)) (q (w 0x2c42d885e3016d 0x3540ec824a8163 0x2de00680f502ca 0x2dc0b2c0930189) (w 0x10ec1438b9b0a9e 0x2de00685b10046 0x91405881b9078d 0xee420540b7816e)))) (q (q (q (w 0x76416c8401040a 0x111c27581070b9e 0x74e006843b0932 0x764022858b0295) (w 0x126422384eb03a6 0x7220a5c5b10046 0x8c0a580b90b5e 0x2dc05c80b1078e)) (q (w 0xf6c00340b18046 0x10ec23a84130136 0x81461f4007801a 0x16c400380b0816f) (w 0xe7449c40078046 0x156c06685410752 0x1c6dc870b0d52 0x8c13e8cca8047))) (q (q (w 0x8e2d885e300de 0x6e44aa818b1025 0x77a011c5b10046 0x304576406f8316) (w 0x64c0f3891f05ba 0x924062810702c2 0x16e409c8133028e 0x11cc3c1859d050a)) (q (w 0x9e41d48743035a 0x1ac2ad843b1262 0x1c2c354870d0cca 0xd8c6dc87090df6) (w 0x1c2f1813106c2 0x2c62d88023001a 0x1f3415e86350269 0x8c1b080b10ffe))))))) (q (q (q (q (q (q (w 0x16bc00685b10bc6 0x1be03788088047 0x1bc1b980b90379 0xf1c01185b11112) (w 0x82c10f40238046 0x17a4506899d073a 0x10ec20980070b62 0x8c04d83a908ea)) (q (w 0x4045c74007801a 0x1a011c43b08ee 0x10ac1f3400789de 0x26e006831280df) (w 0x2c62c2829701c9 0x148205cc1b30f01 0xcf40fd40c184d2 0x31401b80be819b))) (q (q (w 0x63c0a2815f00e2 0x91c19e823d198a 0xc6201bc00d0116 0x32fa098c9c7026a) (w 0x37c062413584fe 0x51e0d68780828b 0xd7c1c4414b8ec6 0x22546e2805e831f)) (q (w 0x243c12f8071006e 0xde00683350c8e 0x3cc06288431521 0x64e570878080bf) (w 0x4ec5338dab0e1d 0x59209dc90f06b6 0x1fa0b2c43b1736 0x31c4558407f8662)))) (q (q (q (w 0xd8c25b8a79018a 0x72626281bd89de 0x74e00781690ff9 0x32e26984d90195) (w 0x76640881d30431 0x2ad42d088b90031 0x7a600685df0952 0x262a0fdc1231715)) (q (w 0x7046e2824b0146 0x24c0ee80c5112a 0x3412f82690a22 0x52e0a58844841f) (w 0x17c09c80371a1d 0x211425d83350c8e 0x17e0998472806f 0x8643b180370295))) (q (q (w 0xdc6e68762806f 0x2e6c233884e806f 0xd0c44a807f0336 0x28d203fc00d0706) (w 0x234188805b07ea 0x1fc3fe813b09aa 0x107453c809d0306 0x12ec0db874105da)) (q (w 0x10ec4228763066a 0x86400680370ab2 0xe0a01bc14b10c6 0x2940d2828d030a) (w 0xd8c27781c9020e 0x1d8c01b81b70e82 0x2044006814b108a 0xde3b188450372))))) (q (q (q (q (w 0x225202dc00d0495 0x34194407f801a 0x4ee006852a811b 0x28ca0a5c00d06e9) (w 0x3448f4183801a 0x66e00683d6830b 0xd4a0e4c00d0bd1 0x346634217801a)) (q (w 0x8a60068612843f 0x2bfa11ec00d0c3d 0x344fa4245801a 0x92e00689288493) (w 0x3672127c00d1989 0x340e2426f801a 0x5f6006817c838b 0xa32138c00d0881))) (q (q (w 0x340fc4275801a 0xbe006802e83f3 0xe3a13ec00d0b59 0x340d14285801a) (w 0xa1e00684148347 0x130a146c00d07b1 0x340e5429d801a 0x271c1658318801b)) (q (w 0x72e10c8037141a 0x28340658b9901e5 0xdc25a843b08ea 0x39201bc2190396) (w 0x15642c081f1120a 0x21e46cf80b081cb 0x5040eb89608397 0x299c01b812908b6)))) (q (q (q (w 0x5040eb843b11da 0xde10c845b006e 0x16a094c2ff0301 0x60609a808d09be) (w 0x23412381db017d 0x21e04381350302 0x62046c3170041 0x4b45c540bf8956)) (q (w 0xf841de412d8336 0x44c0b385950522 0xc2a088c111023a 0xeb42c086df0532) (w 0x74c6b1884e8227 0x47601b883b00ae 0x3f607e80010e1d 0x218c430811d1021))) (q (q (w 0x2464113802c823b 0x99c63a86e5049a 0xdc41d885510fa 0x78c65541358ec6) (w 0x4dc67e80f3074e 0x92a079c97d00e2 0x1d02066c0f3019a 0x2f0c1368b35026a)) (q (w 0x133c339811d0b02 0x15c427876313ae 0x218c01b883b10c2 0xb2079c82910aa) (w 0x1c7c47b82ad019a 0x1ff426083ad01e6 0x275c08e81c711e6 0x218402b884f0ec6)))))) (q (q (q (q (q (w 0x33643180371076 0xec412589670cb5 0x2cc242802d049a 0xa9408587410df2) (w 0xeb4414806b0542 0x23cc3fe84cf0982 0x213c3b189d7038e 0xdc41d886100ae)) (q (w 0x2ce431811d019a 0x1aa437a8ca10425 0x14b421386e50dbe 0x71c1d685810166) (w 0x218c4308057109e 0x275a059c0371076 0x15c42780b3099a 0xdc41d886310c2))) (q (q (w 0xd3c0f6846880af 0x15a059c297022e 0x74c0c940578b66 0x204402b88610a6e) (w 0x409040cd8ec6 0x42e000844e81e7 0x1d8c0dc85b30199 0x30628880c0819b)) (q (w 0x15c06680d31089 0x76442240578432 0x96c0c18386819b 0x34e30088c106c6) (w 0x81402d81c10189 0x14442a1895103fe 0x53208ec2690126 0x4742a18d050446)))) (q (q (q (w 0x218a08ec2690126 0x31209ac4c901a6 0x4742a180ef040a 0x5fa077c09304d2) (w 0x218409a80ef0afe 0x20ec69c884f00ae 0x11fc0ae411d806e 0x191430d80c702e6)) (q (w 0x13a063c23b0cde 0x474027c8eb0832 0x144468281dd00fe 0x213c27a82690126) (w 0x218406988631a72 0x204401b883b00ae 0x31b44698040823b 0x106439888b0c52))) (q (q (w 0x1afc310834d018d 0x104369897117f2 0x72c26481d103aa 0xb3c45986788083) (w 0x31e26483af0082 0x189c3908041059d 0x31c23286c70d0e 0x82401240418992)) (q (w 0x3dc20e824f1a0a 0x12440bc8781066a 0x1bd413c89710e82 0x156432d86a10da6) (w 0xea4240802581b6 0x104162884f00ae 0x215401b883b10c2 0xbb43c040c79052))))) (q (q (q (q (w 0x13c3a081791a0a 0x941a1827912e2 0x199435386fb0da6 0x1b1c36188730c42) (w 0x156402b80c708ca 0x13242f182c5109e 0x20ec43084f50082 0x964148855006e)) (q (w 0x228c1b18245070d 0xb14427802510c6 0xdc41d88611022 0x9c41c64025823a) (w 0x16941c18261149a 0x81c178823f0666 0xbd469c884f04de 0x27bc093835b10c6))) (q (q (w 0x15c41d80250ffa 0x16cc01b88611022 0xeb45d087fc804b 0xdc41d884f009a) (w 0x34c430404180ae 0xe2c12d8182809b 0x122411b40c7870e 0xa442c781a7033e)) (q (w 0x34e28881830ba6 0x2f7420f841b034d 0x3bc06380d30706 0x9a40ee807f009e) (w 0x34e442780c78a22 0x218441d804d10c6 0xdc02b84f5021a 0x1e603c814c81a7)))) (q (q (q (w 0x16cc01280d31021 0x15b46dd870081a7 0xe9c30780f10d36 0x25200ec01d0066) (w 0x9ea019c5770af2 0x93435183ed0386 0xe74436882f0e02 0x740198b7f0e52)) (q (w 0x464414874100d2 0x34c0e585590236 0x3ec0c681590322 0xcd402b883b004a) (w 0x218401b84bb1022 0x12441ce86d481df 0xde2078c45308aa 0x47630087991392))) (q (q (w 0x19f444586610435 0x75407382cf0cf2 0x124c358822500c6 0xff2073c4c9092a) (w 0x4a209ac5830756 0xcd407d80ef0c8e 0x20440128861021a 0x39a077c49100ae)) (q (w 0x1e042648559026a 0x9442a882901de 0x39e06980371076 0x17ac0a682e30f6d) (w 0x234c01582cf01b6 0x1a1c33286271116 0x39c57986dd0da6 0x43442a84c90396)))))))) (q (q (q (q (q (q (q (w 0x9408c80d30ab2 0x34e02b80371076 0x2044069811d10c5 0x34e4308025021a) (w 0xccc2bc8a3514a5 0x218c69c884f04de 0x39e08680371076 0xd6c17888930745)) (q (w 0x353425284bb01df 0xaaa09ac10d01ce 0x4d40ce830704de 0x204443080d30ffa) (w 0x962d98025021a 0x1bec1a680b50639 0x34e23086c30c42 0x20a407b801d0e81))) (q (q (w 0xe74394401d8922 0x1a41518b7f0466 0x642019c7410066 0xc3c02b80fb003a) (w 0x86a00ec491004a 0x19bc015861b00c6 0x222c37d88d3016a 0x1b4c36b86870cca)) (q (w 0x10ac26489710dba 0x46c08c81cb0ab2 0x191c68280788057 0x1e04049805701f6) (w 0x94187849102f6 0xdc41d8d39109e 0x120441d406390c6 0x4340634079806e)))) (q (q (q (w 0x34e442786d300f2 0x25c402b84f51022 0xdc41d886300c6 0x132406940638432) (w 0x5ec0e585590856 0x20ec012806310aa 0x151203cc863006e 0xcc12982fb091e)) (q (w 0x12c02482a30a22 0x53400e874100fa 0x43408c811b0252 0x3ec323819100f2) (w 0x2154248817b0f02 0x15c2648025061e 0x213c03181cb0ab2 0x218c01b883b1a72))) (q (q (w 0xac0a1401d90c2 0x2154414801d12e2 0x218c01b883b004a 0x4aa00ec5b300c6) (w 0x244045807d146a 0x644137814d1876 0x16ac1ac822e8057 0xd410b84570706)) (q (w 0xac38880f70122 0x5ec3c080fb0322 0xc3c40880570922 0x743fe8063004a) (w 0x21844318d39109e 0x3ba015c0371076 0x4340738d4d094a 0x2d418e816d1166))))) (q (q (q (q (w 0x222c37d8ac10162 0xac4b886d30dae 0x94408885510c2 0x18c2ac842b0992) (w 0x1ff443180371076 0x181c42d402b803a 0xc3c408802b0b8a 0x743fe84f5004a)) (q (w 0x4740868040803b 0x1341b18d0b1a8a 0x178c4518a651ad2 0x20444308025061e) (w 0x31200ec5b3003a 0x10342078a1501d6 0x9fc0ff80bd1316 0x93c051807b010e))) (q (q (w 0x30e428b8590804b 0x36422b819f0b52 0x4a42bf843f02be 0x9415085591362) (w 0x12ec07d824f0146 0x4343a081b30f02 0x10ac3a481bb109e 0xd2426480571a72)) (q (w 0xdc41d886110c6 0x13d400e83730c16 0x2bd427940258b66 0x92c668819f0912) (w 0x1d0402782070146 0x30ec0dd821f0492 0xdcc30584bb0136 0x218c0938d39109e)))) (q (q (q (w 0x218407d84f51076 0x15c0d987810b66 0xdc01287fd003a 0xae25d824e804b) (w 0x2642019c1b30039 0xac09483710146 0x940dd8741029e 0xcc3c080fb003a)) (q (w 0x33400ec21900ae 0x1e846838438804b 0x864256850f0f26 0x74422847b068e) (w 0xfac60b403380ae 0x141c21182130b32 0x133426786a10dea 0x71c2c082930982))) (q (q (w 0x12b40aa884f032e 0x11ec01986090b8a 0xdc1b9883b1052 0x218c00e884500ae) (w 0x17fc10c4025804a 0x7442280250066 0x154c1d680d6803b 0x148411c857c804b)) (q (w 0x4cc1074033846a 0x5945cd872700b2 0xe741f48199105e 0x155413485110a46) (w 0xd621d87730efa 0x20ba00ec5b10039 0x214201bc061004e 0x40c3c140418796)))))) (q (q (q (q (q (w 0x2e7406180be8093 0x5a41a287308097 0x2ce2026c4750c0a 0x136489804d073a) (w 0x21645e2800f1019 0xee2b1803b10ba 0x2ca2027c263100d 0x524105810d0752)) (q (w 0x283448980db073a 0x26ea02bc06b08ea 0x108c67082e50752 0x1c0c445817080c3) (w 0x13e027883c80c7 0x1e600781691001 0x23f43588c730785 0x166c2118cbc80f7))) (q (q (w 0x2e6c062407d8b32 0xfc0078764810f 0x2194003883c807f 0x205400388068123) (w 0x20cc00388488137 0x6e00d87fe8163 0x20ca05ac0d10189 0x1e4424404f809e)) (q (w 0x1e6048804f000e 0x51205fc4ed1b55 0x10ec62d806707d2 0x31e13f89ac8187) (w 0x13a01dc03b1081 0x1e404d40cd8006 0x1e14003877880f3 0xa2c03a80188137)))) (q (q (q (w 0x1dc42f8877c80eb 0xf45d381b30ab6 0xc8c09640d3803a 0x23c21d84770202) (w 0xd9c06240d7803a 0x26a06cc2fd0766 0x2e9c22d80d30366 0x30d2069c01d007a)) (q (w 0x205440580e78b02 0x156c00380d30fda 0x8c2069c01d000a 0x1fd4424883f0b02) (w 0x174400280d31012 0x177400a80d901ae 0x11dc21d808f007a 0x404097801d000e))) (q (q (w 0x23c00a81fb003a 0xf423b843b0bba 0xcec5bf40d3803a 0xc02e40d9803a) (w 0x3ae00e80d3007a 0x34c07580831021 0xf600e8005007a 0x20e01e81b90ec9)) (q (w 0x1d9441e825708dd 0x740418847007a 0x8144fc803881a7 0x2ef413080d5019e) (w 0x30410883fb0afa 0xd74020851104d2 0x116c01e876503c2 0x96201cc01d01a6))))) (q (q (q (q (w 0xbac2c180110086 0x1cd419f8b8114a2 0x1a5c08b8349093a 0x1bec38188730d0e) (w 0xa84332801f0e12 0x155c2da870d0c86 0x124609813a8023 0x36c0d5863705be)) (q (w 0x1041208d15039e 0x44432835d09c6 0x16d438686430cca 0x20b401c82a10aae) (w 0x116c041884710b2 0x7401e876501a6 0x44004801a8023 0x4600e80d308b6))) (q (q (w 0x4e40fc81a10605 0x10bc04f8b9d0e86 0x93462e807f0846 0x6e00e84dd08ea) (w 0xa9c0108c491afd 0x186433b86e70352 0x211c031801b0c62 0x14a42c08317035a)) (q (w 0x1e0c04888590eca 0x1bec381888b0aaa 0x78424c8b650e12 0xf40088813107a) (w 0x27e4062401b803a 0xfec5de80330c5a 0x9a406080930422 0x7e00e81e10a22)))) (q (q (q (w 0x6c3ff800d02c5 0x44409801f10a2 0x13ac03a400d803a 0x6dc3c1859d0e86) (w 0x39a00dc01d035a 0x83457240398aae 0x9d4062818f15da 0x13b405285751736)) (q (w 0x6c30387830b3a 0x1c21d84f5035a 0x12a00dc01d05c2 0x211c23a83db00c2) (w 0x144413c87430036 0x1aa437d803910a2 0x1c3438587090cca 0x204c3b285570b6a))) (q (q (w 0x20f421d80910022 0xa1a006c00d007a 0x343ff82bd03de 0x740088813107a) (w 0x349c0328228801b 0x116c005401b8b56 0x740088813001a 0x182c2f081de8017)) (q (w 0xc3ac80070ea6 0x32c5cc400d803a 0x28342568475022a 0xc3ac843b001a) (w 0x6c4010400d803a 0x222c2c08273062e 0x10ac38486fb0e06 0x1d7413480b68023))))))) (q (q (q (w 0x15a408a87470022 0xcbc3ad82df0316 0x2d940068373007e 0x1d9c3af81e10aaa) (w 0x2c0018759000e 0x38a008c01d007a 0x443a8821d022a 0x2c001803d0eb2)) (q (w 0x17843bd4011803a 0x1df2020c01d0c16 0x11d42cf842904aa 0x6e40208a0d04ae) (w 0x1c21d85b50356 0x26a020c01d06e6 0x6e442482570356 0x155400380030082))) (w 0x10600e80110016 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123709622427768),(1,16979533911),(2,12953264180),(3,17114521721),(4,12281454644),(5,16912449657),(6,1139516269042540568),(7,139103321989175),(8,68177841422360),(9,631419243840446822990715346996),(10,16980353230),(11,9408839363030676545588),(12,14631420108),(13,77078245322842796029280308),(14,53),(15,138553968828456),(16,61146719133637255188899671666298519568),(17,118211258556468),(18,31133049948863736691630088),(20,62871669684270893469147278),(21,1139506373773656209),(22,85772108496961),(23,15100780697),(24,936845489248239751),(25,623991905836216468795871526952),(26,29963604914479851037251975081213834185324408045593),(27,12101532540043509571589),(28,572023680042197033),(29,14094456454796351897686),(30,1253500),(31,1013416029232005144),(32,7932658464573717143592),(34,138001326964788),(38,812165138631303298828160385049),(39,963838496421363776),(42,8486430124842850615336),(43,84634142438953461041405977),(45,12483674284),(46,117658012532788),(47,999917328870719635),(49,13909417056907519852591),(50,801735851965055028),(51,120960708673669),(54,1013428126544085056),(55,111225861345971598904533033),(56,80274080735272),(57,84121834545192),(58,927844887868637329),(59,118207634522244),(60,4649138019455497584704),(61,446468079780808868483123163937564595912708),(62,111226525599913181103095912),(63,12953575596),(64,9335061360394484744217),(66,38369068186226842989977083943627576629134343970822),(67,8523395679382683140228),(68,855784546460819496),(70,4259943249667182402068204795170458936535220240),(71,118207768731700),(75,1927609367239819324),(76,62871669594184056575164548),(77,702630819223224348),(79,8486502191785355755670),(80,17114554525),(83,990907379897016372),(85,1477224662806372377),(86,6288118967999384559050998965239830),(87,12101528030948404568089),(88,1008875593884500054),(89,4685864838129531559961),(90,68010047315152115900498052),(92,85769960824897),(95,968387732090044561),(96,129757875568680),(97,8117549295361691123858),(98,9798992004),(99,936844939492393000),(100,15503646772),(101,123710025203927),(102,9335016339795132284992),(103,1044959368162885684),(104,8302007728900404772999),(106,103365100068916),(107,118211392774184),(108,139105000063133),(111,999917328870793351),(113,100615246479400),(114,38387195238923064110817288),(116,1148544363917926593),(118,90170222338100),(120,534853571037518720299990384648),(121,77380661335269082597408888),(122,10000425012),(124,6004177609621229772397029156487176),(126,1013429777020338296),(127,657605269384003624),(128,10268876852),(129,1139528363938881564),(130,15033172055),(131,14832746653),(132,10000310324),(133,123708816654456),(135,572008833883758614),(136,76775349875234927462236369),(137,15237834833441866965079),(138,81922609283096),(143,972861642084851764),(144,9445881510652964077758),(145,968358042658701432),(146,1044926384022028328),(148,47455983799182067995123832),(152,139103322169527),(157,103915527053364),(158,7932946729040500654108),(163,85769960824857),(165,106115557081140),(168,1139532216121892960),(171,1139528916379344948),(173,10201571352),(177,103366374359080),(190,12819341489),(194,106115355779217),(195,122609976574048),(197,16979828788),(209,7674764375102713897012),(222,9408807857625165234296),(223,1040453574142926980),(226,106115691372596),(227,1884265),(228,109411407282228),(230,123709890871416),(233,139103321989240),(235,119305065381912),(240,11073388584),(242,11611185204),(243,11074052148),(244,42041622589838428086837920735593595037),(249,1139534963693428788),(250,128462463042712374295846959),(251,202317321011297),(254,129757539770420),(256,100616522227752),(257,6752301054681798467624),(258,127004801294376),(261,544974042382540825),(264,1044959371517657128),(266,12282175540),(270,968374534258720808),(272,9445881510651890360486),(276,1148513574035103796),(277,792724804889280552),(278,15101255830),(286,783716505653289012),(288,10920940892388331913241),(289,8338919220998489481364),(296,15034138720),(299,123709487816756),(301,106114751782952),(303,106114751537192),(308,15638257704),(309,97867541930036),(315,963856088674517017),(316,13578280981662708080657),(318,77077138351537698848776244),(319,97318524297256),(320,684600474036781108),(321,15638249513),(322,869295344537747508),(323,106115154231348),(324,633902377916765206679555047476),(325,120409140994196),(326,968380035038740532),(327,950362886475251764),(334,1153061705292587060),(345,1148540514956050552),(350,12282388532),(351,12550823988),(352,12013690932),(358,61147023379684830647246023138948366382),(363,103366039732276),(365,97867541938228),(366,846774597487591476),(367,103365100077108),(372,123709756219444),(386,66498890018105930992320564),(388,124258908332187),(394,1067469123385524276),(395,1720444884026351671),(397,1013430327178879111),(402,4685765761687045349398),(403,140202833797270),(406,1126006022265348148),(407,139101174472756),(413,139100905775156),(415,1540300897656692758),(438,738676660283441285),(447,21103644608692608973194863281422131204),(448,14362320982),(456,1491011),(458,10920936392636995239961),(463,178125984538628),(466,104465886683271),(474,9408852909568586023105),(477,118761685418117),(480,1657391190708682849),(493,8523409190731657134287),(494,123709756571796),(500,14967038149),(503,129661279064764051601522700),(504,120411020042388),(526,990895282651799686),(547,106115556941876),(548,707147614802567220),(551,123709555318932),(559,4685941425712683999273),(564,18740379562070184911118358),(579,1040449725517127830),(581,1153051809688305837),(588,106113879220276),(607,4685968447862754230310),(616,17614218290707897049534109230584750124),(628,138003206406292),(629,10537312308),(635,118761014403220),(664,1148524020133707828),(669,972892981387534388),(692,124807187562548),(696,37782953658532082238308398),(697,1139529467074682932),(698,118208037281844),(702,138554371571884),(708,990910128676118580),(719,81922609283100),(732,968356943012200476),(737,8117436673482283974708),(741,1013430876531531828),(750,120960708714548),(752,140754468184116),(761,67706967008232606685118516),(775,1751936540138848260),(785,31435871731111196889497625),(789,633902377916684141336506335284),(794,11946467380),(795,137999716352052),(796,116009483796532),(797,106114818875444),(801,3547417),(803,120958896808083),(816,3481897),(818,3547433),(835,3547447),(851,3481929),(852,3514697),(864,3449175),(876,3514721),(879,3383655),(893,3481969),(896,59378191638545),(903,119860593524856),(910,210560637919254),(912,1396163716931985415),(916,138003474841748),(948,4685909891719199383577),(965,16913375373),(969,1153045214430691535),(980,572014334193418278),(1031,869295345343234198),(1045,80273342496888),(1047,1477237858892283912),(1081,3383639),(1082,3383607),(1086,210015244574782),(1089,138003475005588),(1093,3383679),(1095,4685909891718998056985),(1096,3121521),(1113,227055460081686),(1125,1139529467074683028),(1145,4685936913316963606553),(1147,3449161),(1150,32039854985043497856811012),(1151,1135034664614461636),(1159,139102919516317),(1161,139103322169540),(1177,1477234008789426201),(1180,1477237858892300356),(1193,864776896872185881),(1194,105563586043929),(1196,257506036793989630105254789128),(1202,127558516768901),(1237,140201625510042),(1245,1013430327178879174),(1246,968374535333118072),(1250,1148541614534697080),(1251,139103322169477),(1259,69825901346903),(1276,1044962122310688903),(1286,139103322169492),(1318,869296994543140880),(1331,122609976574072),(1339,1153027620096835647),(1340,118207634505848),(1352,120960709066900),(1353,12101532530699875459097),(1364,45944641940083268456448024),(1369,10921224649951181832200),(1379,999917328870326343),(1390,1153061709118554287),(1401,193520556818524),(1436,1477237856945774609),(1441,103371459602794642972270614),(1458,3080313),(1484,999917878962176135),(1485,1040453574143393927),(1486,123709823836368),(1502,138554371571901),(1503,999919528296767623),(1512,1040455772629491847),(1520,2576128490155799620174094440783916),(1528,999917878961578119),(1535,1612358492567167014),(1544,12101532530699741241369),(1545,1148555359436914863),(1559,262470492037476332790507159556),(1581,14631420101),(1584,89464975227449398050234376),(1588,227057674805342),(1596,170437120548886),(1658,15495837029652341907482),(1662,100615448461432),(1666,84122774044792),(1667,1013429776952729720),(1668,123710025072760),(1669,140202699489400),(1672,572014333119815688),(1674,10330568524684251570196),(1677,138554371514557),(1682,1139514613868953628),(1683,140204511453359),(1686,1148541615004549240),(1687,79172890796057),(1691,9298226487220197630100),(1735,572013781216206870),(1739,463918594066292761),(1740,9445746396615688159352),(1751,9408965504507206820030),(1763,139103389196452),(1765,105561170124825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539748 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x10e30585e112a9 0x16040fa842b0119 0x62c0db81ad006a 0x1a1c0f084f503ee) (w 0x1aa4381888b0e1a 0x16d438486fb0e16 0x16a01ac01d0aaa 0x113402a81f304b6)) (q (w 0x4e45cc80df08e6 0x15a46e3843b030e 0x42406282d7057e 0x78419780d505be) (w 0x27e40924049803a 0x3140248269040a 0x3542b482df0212 0x740f08809065e))) (q (q (w 0x842118b9c8093 0x160459c831700c6 0x3c489806d073a 0xd401d8049095a) (w 0x1c0c44580070006 0x1c2437d870b0d52 0x4400585550b6a 0x6b404d40218082)) (q (w 0x8403c818b006b 0x4400580030082 0x3d40624021803a 0xaf410e80e30c6a) (w 0x74140403b803a 0x3d41d080b48083 0x28344e384751226 0x7421d80410fea)))) (q (q (q (w 0x62c0d687708083 0x1043f6804d0fea 0x15545b2870b0d52 0x2c01e80210076) (w 0x15ca010c01d0022 0x74275833b051e 0x9fc05480bc8077 0x107401d80710a06)) (q (w 0xcec2f0802b0c8e 0x6d4081873909d6 0x54400e80030356 0xc0f081b91066) (w 0x62c13b402b803a 0x2c001802b019a 0x4600e80210022 0x12ec27580c302ad))) (q (q (w 0x8600e80d5121e 0xe446c7837f18d1 0xfa4043402b85c2 0x1da01dc43b074e) (w 0x12627680bf1736 0x2ffa025c1090519 0x1c3b3875d03e2 0x156c2da87030dbe)) (q (w 0xec1f4805e80ab 0x10ec1ce89390752 0x186184816a80bf 0x1fc05281a50266) (w 0x2bcc1d984c108e6 0x10ec24884a5002a 0x18e2da870b0db2 0x1860cf84e700c1))))) (q (q (q (q (w 0x1fc04e81391736 0x18c54880f5022a 0x144402f815703e6 0x3413c872500aa) (w 0x1aa438686650876 0x16d438486fb0e16 0x2aa202ac01d0ab6 0x1d7403787530096)) (q (w 0x1bec02a87510192 0x156c00585b50e12 0xf400387670022 0xfc0064055803a) (w 0x2c01e80550eb6 0x740c58952801b 0xf041f5802a807f 0xe542c0882f006e))) (q (q (w 0x1aa4332870300d6 0x1bec0fb870d0e16 0xae2ad85b50e12 0xde417839d02ad) (w 0x7a202ac01d0efa 0xe8428d82650a3a 0x13ac0ab81910042 0xb72010c01d0976)) (q (w 0x2fc0f3810d015a 0x10ec54880150092 0x2740304049803a 0x16e42cf847300bf) (w 0x7cc03f804901ea 0x24cc41783a9073a 0x14440db80210e4e 0xfc692802b00aa)))) (q (q (q (w 0x1ac21d81ad0372 0x1c2c354870d0d0e 0x8600e855b0b6a 0x7427a80070085) (w 0xae00e8036800f 0x743b8813d050d 0x1c197802b035a 0x1c2c354806b0042)) (q (w 0x1e00e855b0b6a 0x20bc1ce81570069 0x1ac0058003000e 0x342da870b0d52) (w 0x1e00e80110ab6 0x190c02b801d0101 0x862ad85b50e1a 0x1f2015c01d0315))) (q (q (w 0x318404e8c110b2e 0xc145f8839d0b02 0x244c03687330196 0x202413c84ad08ea) (w 0x1c34332806b0876 0x1c2437d870b0d52 0xd600e855b0b6a 0xec1058133158d)) (q (w 0xde21d839d07d2 0x314086805f1735 0x36c07a81090292 0x5201fc01d0876) (w 0xfc0248a910766 0x144401b81f300fe 0x9e439d8039107e 0xac01a800f065e)))))) (q (q (q (q (q (w 0x1a1c035800b0042 0x1aa438686650c86 0x16d438486fb0e16 0x1c008855b001a) (w 0x24020400f803a 0x4c44044015803a 0x17ca00ac0150fda 0x13400e87f50096)) (q (w 0x1aa401e800f002a 0x342da80070e16 0x3e00580110ab6 0x1c00780570161) (w 0x342da870d0c86 0x4400580030ab6 0x12ec2758458800f 0x20bc0d6839d0ef2))) (q (q (w 0x1aa427a847d00d6 0x442ab85b50e16 0x2c00180070eb2 0x1de2006c01d007a) (w 0xf43ac818b0356 0x2c001800d009e 0x2184001c01d000e 0x2e08483ba800f)) (q (w 0x3d441583a101a1 0x28344e384751226 0xf43b1400d908a 0xc6e5400f8006) (w 0x10ec001800d001e 0x30a006c01d000e 0x13ac0ab8575121e 0x21140d687810976)))) (q (q (q (w 0x3401e876303a6 0x1e00e8003000e 0x232c06c831508b1 0x7425d84eb0676) (w 0x21840c5802c801b 0x740018811007a 0x13ac441800c801f 0x11f40a3801d0976)) (q (w 0x218400781d3108a 0x1c001803d0ec6 0x3142418bbe8007 0x177404780ed0032) (w 0x1d62003c0d708ee 0x1a006c01d00ba 0x74011801d03c2 0xc006815b000f))) (q (q (w 0x53407f8740801b 0x16bc087810d0376 0x2042007c4c90692 0x3b400780118b5e) (w 0x740f080030202 0x3e006800302b6 0x1cc115805102a5 0xd041d3825d018a)) (q (w 0xbc076853b057e 0x11ec16f863905b6 0x78400185c50202 0x9440ad8015803a) (w 0x3422d8003001e 0x3e002815a801b 0x3600e8003001a 0x6fa010c5af0005))))) (q (q (q (q (w 0x156422f884f14ce 0x74011808f0042 0x44001800d0702 0x74224400d8006) (w 0x740f3836c8057 0x4040158128805f 0x4340d98781003a 0x16bc0dd810f0e82)) (q (w 0x4400184c90692 0x12bc3c940118006 0x6bc3a0402b88f6 0x1e04684850d1a0e) (w 0x171401086090056 0xba400c80030bc6 0x41423d8101089e 0x2042008c01d0022))) (q (q (w 0x56c00680110042 0x111c03a400d8006 0x3c0064011803a 0x148a006c01d0006) (w 0x171413480c11a36 0x3e00e81e10006 0x349c62d8107014d 0x18dc31c80a1047a)) (q (w 0x218c05c801d0202 0x5412880211022 0x1400681e1000e 0x163456e4007803a) (w 0x316c083813b0e52 0x5600e80a100ea 0x23c159812308d9 0x20ec0eb843b0046)))) (q (q (q (w 0xa7c0124023803a 0x2592015c42d00d2 0x53201ac01d03ce 0x1d0402c802f1a0a) (w 0x1e04080802b004a 0x116c128842b0366 0x7400288110542 0x162c144862a804b)) (q (w 0x1d0400a83cf09e2 0x1e04012884f0376 0x1714128860d0366 0x1440881010006) (w 0x5600e845b10c6 0x12bc2e588830035 0x6e00e847b0202 0x20440d7811f0e81))) (q (q (w 0x6c3c0847b000a 0xba4080810b0e1e 0x218c0118015003a 0x1600680070042) (w 0x5c13e8071018d 0x7427184eb095e 0x4fc0298012800f 0x28c60981a7008a)) (q (w 0x12bc00b827d06e2 0x3600e84e309d6 0x4e00e86030539 0x16001800502b5) (w 0x126200ac2c104d5 0x740054017803a 0x3040078d368017 0x78400185c50a22))))))) (q (q (q (q (q (q (w 0x12007c01d09d6 0x8400dc8450372 0x204400b81468047 0x78400288450046) (w 0x12011c01d0042 0x7412b87810356 0x218c53c8326804b 0x20ec01280228057)) (q (w 0x43411640258042 0x137453c809e805f 0x1c7443e40378686 0x3a4431802f006e) (w 0x94408801f109e 0x20ec01184750016 0x7e01080030b8a 0x1a00ac01d0029))) (q (q (w 0x23cc43180a11a0e 0x1d04257800f109e 0x7c0a081b5005a 0x1e01180050042) (w 0x33c1fd89f90065 0x144413480c10422 0x78400a80030b8a 0x3fc115400f803a)) (q (w 0x188c3a081eb04be 0x71c42783ad0352 0x5c00a8781001e 0x8400f80071022) (w 0x1e00e800503c2 0x22c210858f00b5 0x10cc0528161076e 0x170c20e819109c2)))) (q (q (q (w 0x13ac22384af0022 0x95c00d400f803a 0x4600e80210f02 0x181c14a8a77097d) (w 0x17142f180e50b02 0x7c4223855900d6 0x16a416e4017803a 0x218c0de81e712ca)) (q (w 0xc2948283002e 0x95c42284eb000e 0x444088447000a 0x5e00e80210f02) (w 0x15f40c481950915 0x121c53c81fd0f16 0xec2c481070972 0x17142f186070aea))) (q (q (w 0x95c00184eb0876 0x1e040088811088e 0x8400b884f0a22 0x16946d7401b803a) (w 0x79c03382dd020e 0x218c1b181bd09de 0x111c00b884f0036 0x1e0427580111022)) (q (w 0x12008c01d0042 0x8441d8011035a 0x11d401b87a88023 0xac2a981f10a52) (w 0x211423a800b000e 0x2e010883b0022 0x114c18d81c91375 0x213c1ed81cd01fa))))) (q (q (q (q (w 0x4442284750016 0x74010883b0876 0xe241968a4c8017 0x3c41a184470b46) (w 0x223c3038811036e 0x17142f187690992 0x13d423e84eb00d6 0x10ac2ac814108b6)) (q (w 0x1c00580050006 0x33a008c01d0042 0x146c5e889ab02be 0x13a403282dd0452) (w 0x111c1b185fd0b4a 0x162c68581b91022 0xfc400c801110c6 0x50427a847d09ee))) (q (q (w 0x365c427851108b6 0x8400380050016 0xa2a008c01d09d6 0x1d041928d07061e) (w 0x178c30481b51b32 0x12bc27581170b8a 0x34ba00bc01d06e6 0xb8400b8863001a)) (q (w 0x365c427845b0282 0xb9c19f8be0801b 0x1a842b7868710e6 0xe7460887010d56) (w 0x254217824d0486 0xe44688800f0e82 0x45c035885505c2 0x6443c581fd0ab2)))) (q (q (q (w 0x3440884af088e 0x4442284eb0216 0x213c28880030b8a 0x1c002800b1b2e) (w 0x11a2007c01d0042 0x8841a182a303d6 0xed409087410872 0x218c69686030026)) (q (w 0x42c0068811001e 0x13ac0088845095e 0x213c28881170006 0x1c002800b1b2e) (w 0xb9a006c01d0042 0x3e170839109a2 0x15bc21383ef012d 0x1c8419f8c2e8023))) (q (q (w 0xb841c8887510e6 0x9042cb8c108027 0x1c4c32d86a10b92 0x5e40bb80110026) (w 0x45c06e80e102ea 0x462ac806b1a22 0xcfc6088427001d 0x21d443988b30d4e)) (q (w 0x256431e863f0536 0x344408b80111a2a 0xc2007c55900d6 0x354130882b0222) (w 0x14843c58bbd0afa 0x6a43a0800f039e 0x171401a88ff073a 0x213c288845b10aa)))))) (q (q (q (q (q (w 0x42c68485e31b2e 0x1e0400181ad108a 0x14003800b001a 0xa2007c01d0042) (w 0x61404e8be1049a 0x35415f882b05ce 0xe441d3851b05ba 0x3c688885505c2)) (q (w 0x18f4439833f10ea 0x1ac21181a3084e 0x1d0408b81ab1022 0x1a9c2ac86fb04f2) (w 0x2114085863f0cc2 0x2c0068781035a 0x740108005000e 0x4e14a80288023))) (q (q (w 0x1bfc39080850291 0x1aa447b86870c86 0x344408b86ab0d46 0x166200bc55900d6) (w 0xe7c2b785c91122 0x5e40bb860f0d36 0xb3200dc0dd01c2 0x222c37d833f062e)) (q (w 0x345431e863f10e6 0x294210857f0036 0xebc1ee8d070032 0x2ac549839d0752) (w 0x2cc08b82e10722 0x34242ac806b1a22 0x33d200dc1a90e82 0x5e403d833f0d82)))) (q (q (q (w 0x7e06e80e102de 0x79428c801301f1 0x2ea009c01d039e 0x14943c5857d04c2) (w 0xf7400c80a50026 0x345431f80110cc2 0x6c2118427003e 0x3c0d48741002e)) (q (w 0xb841c885c50216 0x365c427851110aa 0x6b442285591a22 0x1e04003800300d6) (w 0x840058117001a 0x10d45a1400f800a 0x1182000c0010956 0xd342b885990bca))) (q (q (w 0x2cc170839105ce 0xcfc2ac806b1a22 0x31e40d34011822e 0x442118099008e) (w 0x1d0404e80011a12 0x198435386fb04f2 0x18f431f887510e6 0x3d40848d151056)) (q (w 0x6b4422800f01b6 0x1e0400380030ab2 0x140058117001a 0x3ca000c01d0042) (w 0x211430189c506c6 0x20440008863035a 0x213c00687810356 0x1c010800b1b2e))))) (q (q (q (w 0x96c1154001800a 0x7840e2814b074a 0xe00e820102c6 0x1d8c00082150ff9) (w 0x80a002c01d0042 0x2044697808902fa 0x5431a882b0006 0x1ff415e81e102c6)) (q (w 0x7400280210002 0x400487fc8007 0x26f2003c01d0042 0x204431d880f0c6a) (w 0x1ff415e883b000e 0x2600e80010042 0x23f40138ab30509 0x2bc5498cfd07ca))) (q (q (w 0x44c266865b0d42 0x20a442a89d71a22 0x14001855300d6 0x3244278009075a) (w 0xaf400388110c6a 0x7400080210ffa 0x218c67e85308007 0x1c40886350006)) (w 0x8400087fd057a 0x3a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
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
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2539748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4064,(R u1 Z3 1),(R u1 Z3 1)⟩,Z970,(R u101 Z1940 101),Z3294⟩,⟨(R Z192 u100 100),(R u85 Z1157 85),(R (R Z2299 u41 41) u61 61),Z3572⟩,⟨(R u106 Z501 106),(R u85 Z1481 85),Z2475,Z3854⟩,⟨Z703,Z1647,(R u56 Z2811 56),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4090,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1016,Z2009,Z3333⟩,⟨Z333,(R u56 Z1200 56),Z2358,Z3652⟩,⟨Z541,Z1529,(R (R u114 Z2589 114) u122 122),Z3885⟩,⟨(R (R u79 Z772 79) u80 80),(R u114 (R u106 Z1755 106) 114),(R u121 Z2939 121),Z3999⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4135,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1064 85),(R u121 Z2102 121),Z3437⟩,⟨Z406,(R u121 Z1271 121),Z2382,Z3719⟩,⟨Z565,Z1550,(R Z2644 u123 123),(R Z3915 u124 124)⟩,⟨Z830,(R (R u36 Z1839 36) u44 44),(R u121 Z3150 121),Z4020⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4165 u124 124),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1106 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3512⟩,⟨Z470,Z1341,(R u79 Z2417 79),Z3787⟩,⟨(R u79 Z647 79),Z1588,(R u37 (R u21 Z2710 21) 37),Z3935⟩,⟨(R u114 Z924 114),(R u101 (R Z1904 u69 69) 101),(R Z3210 u122 122),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R u37 Z1971 37),(R (R Z3312 u120 120) u124 124)⟩,⟨Z286,(R u85 Z1167 85),(R u101 Z2317 101),Z3591⟩,⟨(R u106 Z505 106),(R u85 Z1490 85),(R Z2484 u80 80),Z3862⟩,⟨(R Z718 u80 80),(R Z1656 u80 80),Z2832,Z3982⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4097 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1034,(R u56 Z2025 56),Z3341⟩,⟨(R u79 Z343 79),Z1213,Z2365,Z3658⟩,⟨(R u79 Z545 79),Z1536,Z2594,Z3898⟩,⟨(R u16 Z788 16),Z1765,(R u121 Z2943 121),Z4006⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4140,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1073 85),(R u106 Z2154 106),Z3458⟩,⟨(R u65 Z434 65),Z1282,Z2388,Z3737⟩,⟨(R (R Z589 u28 28) u44 44),Z1560,(R u56 Z2652 56),Z3920⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1875 37),(R (R Z3182 u61 61) u64 64),Z4027⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1110 85),Z2205,Z3519⟩,⟨(R Z484 u42 42),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u79 Z2424 79),Z3811⟩,⟨(R u79 Z660 79),(R u79 Z1595 79),(R u101 (R u85 Z2745 85) 101),Z3941⟩,⟨Z930,(R u37 Z1910 37),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4076 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R u101 Z1987 101),Z3318⟩,⟨Z290,(R u85 Z1171 85),Z2329,Z3614⟩,⟨Z516,Z1501,(R u121 (R u114 Z2516 114) 121),Z3868⟩,⟨(R Z723 u80 80),(R u37 (R u1 Z1666 1) 37),Z2852,Z3986⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4102,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1039 u92 92),(R u56 Z2031 56),Z3403⟩,⟨(R Z349 u69 69),Z1220,Z2369,Z3665⟩,⟨(R u79 Z550 79),Z1540,(R (R Z2618 u49 49) u59 59),Z3902⟩,⟨(R u16 Z792 16),Z1785,(R u58 (R u57 Z2950 57) 58),(R Z4012 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1080 21),(R (R u106 Z2164 106) u122 122),Z3488⟩,⟨(R u65 Z443 65),Z1319,(R Z2406 u15 15),Z3756⟩,⟨(R (R Z614 u80 80) u92 92),(R Z1579 u15 15),Z2656,Z3924⟩,⟨Z894,(R u101 Z1890 101),Z3198,Z4032⟩⟩,⟨⟨Z173,Z1129,(R Z2221 u123 123),Z3525⟩,⟨Z491,(R (R Z1390 u92 92) u123 123),(R u79 Z2428 79),Z3823⟩,⟨(R u16 Z674 16),(R u79 Z1599 79),(R u56 Z2768 56),Z3945⟩,⟨Z945,(R u101 Z1932 101),Z3247,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1011 u28 28),(R u101 Z1997 101),Z3323⟩,⟨(R Z298 u69 69),(R u56 Z1191 56),(R Z2350 u42 42),Z3620⟩,⟨Z528,Z1514,(R u114 Z2580 114),Z3878⟩,⟨(R u79 Z764 79),(R u101 (R u65 Z1703 65) 101),(R (R u56 Z2880 56) u64 64),Z3991⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4128,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1046 21),(R (R Z2060 u100 100) u120 120),Z3427⟩,⟨(R Z401 u80 80),(R Z1231 u120 120),(R u106 Z2373 106),Z3677⟩,⟨(R u79 Z556 79),Z1544,Z2630,Z3908⟩,⟨(R u16 Z796 16),Z1811,(R u121 Z3137 121),Z4016⟩⟩,⟨⟨⟨Z141,Z4158,Z141,Z141⟩,(R u21 Z1086 21),(R (R u106 Z2169 106) u122 122),Z3505⟩,⟨Z455,(R (R Z1337 u92 92) u122 122),Z2413,Z3762⟩,⟨Z618,Z1584,(R u56 (R u36 Z2666 36) 56),Z3930⟩,⟨Z920,(R u101 Z1895 101),(R Z3205 u122 122),Z4036⟩⟩,⟨⟨Z181,(R u21 Z1143 21),Z2256,Z3563⟩,⟨Z497,Z1447,(R (R Z2456 u44 44) u64 64),Z3828⟩,⟨(R u16 Z684 16),(R (R Z1628 u28 28) u64 64),(R u114 Z2797 114),Z3951⟩,⟨Z962,(R u101 Z1936 101),(R Z3260 u123 123),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4065,(R u1 Z5 1),(R u1 Z5 1)⟩,Z971,(R u101 Z1941 101),Z3300⟩,⟨(R Z193 u100 100),(R u85 Z1158 85),(R u101 Z2304 101),Z3577⟩,⟨Z502,(R u85 Z1482 85),Z2478,Z3858⟩,⟨Z706,(R (R Z1653 u80 80) u92 92),(R u56 Z2814 56),Z3959⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,Z2011,Z3335⟩,⟨(R u79 Z334 79),(R u56 Z1201 56),Z2359,Z3653⟩,⟨Z542,Z1530,(R (R u114 Z2591 114) u122 122),Z3886⟩,⟨(R (R u79 Z773 79) u80 80),(R u106 Z1756 106),(R u121 Z2940 121),Z4000⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4136,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1065 85),(R u121 Z2106 121),Z3439⟩,⟨(R u1 Z408 1),(R u121 Z1274 121),Z2383,Z3721⟩,⟨(R u16 Z566 16),Z1553,(R Z2645 u123 123),Z3916⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u36 Z1842 36) u44 44),Z3155,Z4021⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4166 u124 124),(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1107 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3514⟩,⟨Z471,Z1358,(R u79 Z2418 79),Z3789⟩,⟨(R u79 Z648 79),(R u79 Z1589 79),(R u37 (R u21 Z2716 21) 37),(R Z3937 u124 124)⟩,⟨(R u114 Z925 114),Z1905,Z3211,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4072,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,Z1983,(R (R Z3315 u120 120) u124 124)⟩,⟨Z287,(R u85 Z1168 85),(R u101 Z2320 101),Z3602⟩,⟨Z506,(R u85 Z1493 85),(R Z2485 u80 80),Z3863⟩,⟨(R Z719 u80 80),(R (R Z1657 u80 80) u92 92),Z2849,Z3983⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4098 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1036 u92 92),(R u56 (R u36 Z2028 36) 56),Z3352⟩,⟨(R u79 Z344 79),Z1214,(R u106 Z2366 106),Z3660⟩,⟨Z546,Z1537,Z2613,Z3899⟩,⟨(R u16 Z789 16),(R u36 Z1770 36),(R u121 Z2944 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u106 Z2156 106),Z3469⟩,⟨(R u65 Z437 65),Z1288,Z2390,Z3746⟩,⟨Z600,Z1562,(R u56 (R u36 Z2653 36) 56),Z3921⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1879 37),Z3186,Z4028⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1111 85),(R Z2217 u123 123),Z3521⟩,⟨Z486,(R (R Z1366 u28 28) u59 59),Z2425,Z3816⟩,⟨(R Z669 u69 69),(R u79 Z1596 79),(R u101 (R u85 Z2746 85) 101),Z3942⟩,⟨Z936,(R u37 Z1911 37),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4077,(R u65 Z26 65),(R u65 Z26 65)⟩,Z995,(R u101 Z1988 101),Z3319⟩,⟨(R Z294 u69 69),Z1180,Z2333,Z3615⟩,⟨Z520,Z1503,(R u114 Z2571 114),Z3873⟩,⟨(R u79 Z761 79),(R u37 (R u1 Z1672 1) 37),(R Z2855 u120 120),Z3987⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4124,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1040 u92 92),Z2046,Z3417⟩,⟨Z376,Z1222,Z2370,Z3666⟩,⟨(R u79 Z551 79),Z1541,(R Z2619 u59 59),Z3903⟩,⟨(R u16 Z793 16),Z1808,(R u58 (R u57 Z2953 57) 58),Z4013⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4153,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1081 21),(R (R u106 Z2166 106) u122 122),Z3491⟩,⟨(R u65 Z446 65),Z1320,Z2409,Z3758⟩,⟨(R Z615 u92 92),Z1580,(R u36 Z2657 36),Z3925⟩,⟨Z895,(R u101 Z1891 101),Z3199,Z4033⟩⟩,⟨⟨Z175,(R u21 Z1131 21),(R Z2222 u123 123),Z3540⟩,⟨(R u106 Z492 106),(R (R Z1391 u92 92) u123 123),Z2429,Z3825⟩,⟨(R u16 Z675 16),Z1606,(R u56 Z2769 56),Z3946⟩,⟨Z946,(R u101 Z1933 101),Z3252,Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4085,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1013 u28 28),(R u101 Z1998 101),Z3325⟩,⟨(R (R Z326 u5 5) u15 15),(R u56 Z1195 56),(R Z2354 u42 42),Z3632⟩,⟨Z532,Z1516,(R u114 Z2583 114),Z3880⟩,⟨(R u79 Z766 79),(R u101 (R u65 Z1704 65) 101),(R (R u56 Z2881 56) u64 64),Z3992⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4130 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u121 (R u106 Z2093 106) 121),Z3430⟩,⟨(R Z403 u80 80),(R Z1232 u120 120),(R u106 Z2374 106),Z3680⟩,⟨(R u79 Z557 79),Z1545,Z2639,Z3909⟩,⟨(R u16 Z797 16),(R Z1812 u100 100),(R u121 Z3138 121),Z4017⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4159,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1103 85),Z2170,Z3508⟩,⟨Z459,(R (R Z1338 u92 92) u122 122),Z2414,Z3763⟩,⟨(R (R Z639 u5 5) u15 15),(R u79 Z1585 79),(R u36 Z2667 36),Z3931⟩,⟨Z921,(R u101 Z1896 101),(R Z3206 u122 122),Z4037⟩⟩,⟨⟨Z184,(R u21 Z1144 21),(R u106 Z2262 106),Z3564⟩,⟨(R u106 Z498 106),(R u21 Z1449 21),Z2466,Z3829⟩,⟨(R u16 Z687 16),Z1634,(R u114 Z2798 114),Z3952⟩,⟨Z967,(R u101 Z1937 101),(R Z3262 u123 123),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4066,(R u1 Z7 1),(R u1 Z7 1)⟩,Z972,Z1957,Z3306⟩,⟨Z247,(R u85 Z1159 85),(R u101 Z2310 101),Z3578⟩,⟨(R u106 Z503 106),(R u85 Z1487 85),Z2482,Z3860⟩,⟨Z707,(R Z1654 u92 92),(R u56 Z2815 56),Z3960⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4093,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1022,(R u56 (R u36 Z2017 36) 56),Z3337⟩,⟨(R u79 Z335 79),(R u56 Z1202 56),(R u106 Z2361 106),Z3654⟩,⟨(R u79 Z543 79),Z1532,(R (R u114 Z2592 114) u122 122),Z3895⟩,⟨(R (R u79 Z774 79) u80 80),(R u114 Z1757 114),(R u121 Z2941 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4138 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1066 85),(R u106 Z2145 106),Z3446⟩,⟨(R u1 Z417 1),(R u121 Z1277 121),Z2385,Z3722⟩,⟨(R u16 Z570 16),Z1554,(R Z2646 u123 123),Z3917⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u36 Z1843 36) u44 44),Z3158,Z4024⟩⟩,⟨⟨⟨Z158,Z4167,Z158,Z158⟩,(R u85 Z1108 85),(R (R Z2195 u44 44) u59 59),Z3515⟩,⟨Z473,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2420,Z3791⟩,⟨(R u79 Z656 79),(R u79 Z1591 79),(R u101 (R u85 Z2736 85) 101),Z3938⟩,⟨(R u114 Z927 114),(R u37 Z1906 37),Z3231,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4073,(R u65 Z22 65),(R u65 Z22 65)⟩,Z983,(R u101 Z1985 101),(R (R Z3316 u120 120) u124 124)⟩,⟨Z288,(R u85 Z1169 85),(R u101 Z2322 101),Z3612⟩,⟨Z512,Z1496,(R Z2486 u80 80),Z3864⟩,⟨(R Z720 u80 80),(R (R Z1658 u80 80) u92 92),Z2850,Z3984⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1037 u92 92),(R u36 Z2029 36),Z3384⟩,⟨Z345,Z1216,(R u106 Z2367 106),Z3661⟩,⟨Z547,Z1538,(R (R Z2615 u49 49) u59 59),Z3900⟩,⟨(R u16 Z790 16),(R u36 Z1773 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4008⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4149,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R u106 Z2158 106),Z3470⟩,⟨(R u65 Z440 65),Z1305,Z2394,Z3747⟩,⟨(R (R Z612 u80 80) u92 92),Z1566,(R u56 Z2654 56),Z3922⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),Z3187,Z4029⟩⟩,⟨⟨Z162,(R u85 Z1112 85),(R Z2219 u123 123),Z3522⟩,⟨Z488,Z1384,(R u79 Z2426 79),Z3817⟩,⟨Z671,Z1597,Z2753,Z3943⟩,⟨Z941,(R u37 Z1913 37),(R (R Z3236 u59 59) u64 64),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4078,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1001,(R u101 Z1995 101),Z3321⟩,⟨(R Z296 u69 69),Z1182,Z2344,Z3616⟩,⟨Z521,Z1511,(R u114 Z2577 114),Z3874⟩,⟨(R u79 Z762 79),(R u101 (R u65 Z1692 65) 101),(R Z2856 u120 120),Z3988⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4126,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1041 u92 92),Z2052,Z3422⟩,⟨Z385,Z1225,Z2371,Z3668⟩,⟨Z554,Z1542,Z2626,Z3904⟩,⟨(R u16 Z794 16),Z1809,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4014⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4156 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1083 21),(R (R u106 Z2167 106) u122 122),Z3500⟩,⟨(R u65 Z447 65),Z1331,Z2411,Z3760⟩,⟨(R (R Z616 u80 80) u92 92),(R u79 Z1582 79),(R u56 (R u36 Z2664 36) 56),Z3926⟩,⟨Z897,(R u101 Z1892 101),Z3200,Z4034⟩⟩,⟨⟨Z178,(R u21 Z1133 21),(R u106 Z2250 106),Z3545⟩,⟨(R u106 Z495 106),(R (R Z1392 u92 92) u123 123),Z2435,Z3826⟩,⟨(R u16 Z682 16),(R u16 Z1609 16),(R Z2778 u50 50),Z3947⟩,⟨Z954,(R u101 Z1934 101),(R Z3258 u123 123),Z4056⟩⟩⟩,⟨⟨⟨⟨Z35,Z4086,Z35,Z35⟩,(R Z1014 u28 28),(R u101 Z1999 101),Z3327⟩,⟨(R u79 Z331 79),(R u56 Z1197 56),(R Z2355 u42 42),Z3633⟩,⟨(R Z533 u15 15),Z1524,(R u114 Z2586 114),Z3881⟩,⟨(R u79 Z768 79),Z1712,(R (R u56 Z2884 56) u64 64),Z3997⟩⟩,⟨⟨⟨Z87,Z4131,Z87,Z87⟩,(R u85 Z1060 85),(R u121 (R u106 Z2096 106) 121),Z3432⟩,⟨(R Z404 u80 80),(R u121 Z1265 121),Z2375,Z3716⟩,⟨Z558,Z1546,(R Z2641 u123 123),Z3911⟩,⟨(R u16 (R Z798 u15 15) 16),(R Z1813 u100 100),(R u121 Z3143 121),Z4018⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4160,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1104 85),Z2188,Z3509⟩,⟨Z460,(R Z1339 u122 122),(R u79 Z2415 79),Z3764⟩,⟨(R (R Z642 u5 5) u15 15),Z1586,(R u114 Z2677 114),Z3933⟩,⟨(R u114 Z922 114),(R u101 Z1898 101),(R Z3207 u122 122),Z4040⟩⟩,⟨⟨(R Z190 u100 100),Z1154,(R (R Z2274 u100 100) u124 124),Z3568⟩,⟨Z499,(R (R Z1470 u25 25) u61 61),Z2467,Z3830⟩,⟨Z696,Z1636,(R Z2803 u120 120),Z3954⟩,⟨Z968,(R u101 Z1938 101),(R Z3263 u123 123),(R Z4062 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4069,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,Z1958,(R (R Z3311 u120 120) u124 124)⟩,⟨Z284,(R u85 Z1166 85),(R u101 Z2316 101),Z3579⟩,⟨(R u106 Z504 106),(R u85 Z1488 85),(R Z2483 u80 80),Z3861⟩,⟨Z715,(R (R Z1655 u80 80) u92 92),Z2824,Z3981⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4094,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1028,(R u56 (R u36 Z2023 36) 56),Z3339⟩,⟨Z336,Z1203,(R u106 Z2362 106),Z3656⟩,⟨(R u79 Z544 79),Z1533,(R (R u114 Z2593 114) u122 122),Z3896⟩,⟨(R (R u79 Z775 79) u80 80),(R u114 (R u106 Z1758 106) 114),(R u121 Z2942 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4139,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),(R u106 Z2152 106),Z3447⟩,⟨(R (R Z429 u25 25) u41 41),(R u121 Z1280 121),Z2387,Z3724⟩,⟨(R u16 Z576 16),Z1557,Z2647,Z3918⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u36 Z1844 36) u44 44),(R u58 Z3176 58),Z4025⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1109 85),Z2201,Z3517⟩,⟨Z476,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u79 Z2421 79),Z3810⟩,⟨(R u79 Z657 79),Z1592,(R u101 (R u85 Z2742 85) 101),Z3939⟩,⟨(R u114 Z929 114),(R u37 Z1908 37),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4047 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4074,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R u101 Z1986 101),Z3317⟩,⟨Z289,(R u85 Z1170 85),Z2325,Z3613⟩,⟨Z515,Z1500,(R Z2487 u80 80),Z3866⟩,⟨(R Z721 u80 80),Z1659,Z2851,Z3985⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1038,(R u56 (R u36 Z2030 36) 56),Z3397⟩,⟨(R u79 Z346 79),Z1219,(R u106 Z2368 106),Z3663⟩,⟨Z548,Z1539,(R (R Z2616 u49 49) u59 59),Z3901⟩,⟨(R u16 Z791 16),(R u36 Z1774 36),(R u58 (R u57 Z2947 57) 58),(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4151 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1078 21),(R u106 Z2161 106),Z3475⟩,⟨(R u65 Z441 65),(R (R Z1309 u25 25) u28 28),Z2399,Z3752⟩,⟨(R Z613 u80 80),Z1571,(R u36 Z2655 36),Z3923⟩,⟨Z883,(R u101 Z1889 101),Z3193,(R Z4031 u124 124)⟩⟩,⟨⟨Z172,Z1128,(R Z2220 u123 123),Z3524⟩,⟨(R u106 Z489 106),(R (R Z1389 u92 92) u123 123),(R u79 Z2427 79),Z3820⟩,⟨(R u16 Z672 16),(R u79 Z1598 79),(R u56 Z2767 56),Z3944⟩,⟨Z944,Z1931,Z3240,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1010 u28 28),(R u101 Z1996 101),Z3322⟩,⟨(R Z297 u69 69),(R u56 Z1189 56),Z2345,Z3619⟩,⟨Z522,Z1512,(R u114 Z2579 114),Z3875⟩,⟨(R u79 Z763 79),(R u101 (R u65 Z1698 65) 101),(R u56 Z2875 56),Z3990⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4127,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1044 21),(R (R Z2058 u100 100) u120 120),Z3424⟩,⟨(R Z400 u80 80),(R Z1230 u120 120),(R u106 Z2372 106),Z3670⟩,⟨(R u79 Z555 79),Z1543,Z2627,Z3905⟩,⟨(R u16 Z795 16),Z1810,(R u121 Z3132 121),Z4015⟩⟩,⟨⟨⟨Z139,(R Z4157 u124 124),Z139,Z139⟩,(R u21 Z1085 21),(R (R u106 Z2168 106) u122 122),Z3501⟩,⟨(R u65 Z450 65),(R (R Z1336 u92 92) u122 122),(R u79 Z2412 79),Z3761⟩,⟨(R (R Z617 u80 80) u92 92),Z1583,(R u56 Z2665 56),Z3927⟩,⟨(R Z906 u50 50),(R u101 Z1894 101),Z3204,Z4035⟩⟩,⟨⟨Z179,(R u21 Z1141 21),(R u106 Z2253 106),Z3546⟩,⟨Z496,(R Z1393 u123 123),(R u16 Z2444 16),Z3827⟩,⟨(R u16 Z683 16),(R u16 Z1620 16),(R u114 Z2796 114),Z3948⟩,⟨Z959,(R u101 Z1935 101),(R Z3259 u123 123),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4089,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1015 u28 28),(R u101 Z2000 101),Z3328⟩,⟨Z332,Z1199,(R u106 Z2356 106),Z3641⟩,⟨(R u79 Z539 79),Z1527,(R (R u114 Z2588 114) u122 122),Z3883⟩,⟨(R (R u79 Z771 79) u80 80),(R (R Z1737 u42 42) u50 50),(R (R u56 Z2885 56) u64 64),Z3998⟩⟩,⟨⟨⟨Z88,Z4134,Z88,Z88⟩,(R u85 Z1062 85),(R u121 (R u106 Z2100 106) 121),Z3436⟩,⟨(R Z405 u80 80),(R u121 Z1268 121),Z2379,Z3718⟩,⟨Z562,Z1547,(R Z2642 u123 123),Z3913⟩,⟨(R u16 (R Z799 u15 15) 16),(R Z1814 u100 100),(R u121 Z3144 121),Z4019⟩⟩,⟨⟨⟨Z155,Z4161,Z155,Z155⟩,(R u85 Z1105 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3510⟩,⟨Z462,(R (R Z1340 u92 92) u122 122),Z2416,Z3784⟩,⟨(R u79 Z645 79),(R u79 Z1587 79),(R (R (R Z2698 u100 100) u120 120) u124 124),Z3934⟩,⟨Z923,(R u101 Z1901 101),(R Z3209 u122 122),Z4041⟩⟩,⟨⟨(R Z191 u100 100),(R u85 Z1156 85),(R u37 Z2285 37),Z3570⟩,⟨(R u106 Z500 106),(R u85 Z1475 85),Z2469,Z3831⟩,⟨Z702,Z1641,Z2806,Z3956⟩,⟨Z969,(R u101 Z1939 101),Z3293,Z4063⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
