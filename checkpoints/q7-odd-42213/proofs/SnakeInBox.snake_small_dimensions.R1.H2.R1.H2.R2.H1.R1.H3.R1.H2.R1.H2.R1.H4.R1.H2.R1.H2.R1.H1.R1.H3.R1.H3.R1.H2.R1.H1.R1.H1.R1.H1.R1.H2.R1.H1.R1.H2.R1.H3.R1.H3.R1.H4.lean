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
private def s2544196 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819226791) (lf 139103053652125) (lf 98965710602256)) (node (lf 13892706439) (lf 106115557187765) (lf 1908967) (lf 98967321215016)) (node (lf 1677910037) (lf 1859779) (lf 1153060609606910172) (lf 138553901154406)) (node (lf 11342749829) (lf 6510223377) (lf 3359031) (lf 11342749829))) (node (node (lf 9463472261) (lf 97318524493969) (lf 15101321423) (lf 105563317338136)) (node (lf 7748434236364146507923) (lf 7084401006900703232156) (lf 16980484301) (lf 123157382692916)) (node (lf 981886983818403986) (lf 1477224662940811272) (lf 1153061709118554302) (lf 981886983818403986)) (node (lf 127005875314855) (lf 120960776290452) (lf 3162443) (lf 127005875314855))) (node (node (lf 13355835527) (lf 1387141674136010772) (lf 1153045214564909264) (lf 10469531676)) (node (lf 10268876933) (lf 12953575607) (lf 7449747505) (lf 13087801408)) (node (lf 104463940632718) (lf 5436448837) (lf 3227907) (lf 104463940632718)) (node (lf 792726454291169416) (lf 999917328870719638) (lf 3473761) (lf 792726454291169416))) (node (node (lf 84122371432581) (lf 855784546461073558) (lf 1612345848116068390) (lf 12886237248)) (node (lf 118207768879251) (lf 106115691421873) (lf 2097368) (lf 16912449603)) (node (lf 1335331) (lf 100949364644900102929432590) (lf 3522841) (lf 1335331)) (node (lf 1925307) (lf 68725987057755) (lf 3252619) (lf 1925307)))) (node (node (node (lf 1597573) (lf 16040583343) (lf 69825498701915) (lf 117657408552976)) (node (lf 936828446616682632) (lf 139100906021045) (lf 1925227) (lf 13087604776)) (node (lf 119307280507017) (lf 13758931077) (lf 1153060608667254972) (lf 139654889193596)) (node (lf 6641602578041397330052) (lf 114912791199888) (lf 3522871) (lf 6641602578041397330052))) (node (node (lf 11074117765) (lf 106114751766673) (lf 17114587355) (lf 123155503644696)) (node (lf 29138736029701) (lf 1564735) (lf 1957999) (lf 138550545711156)) (node (lf 121506572230797) (lf 12175328519692063703106) (lf 17249067261) (lf 121506572230797)) (node (lf 127005875298439) (lf 1761367) (lf 3342667) (lf 127005875298439))) (node (node (lf 7305658333200028598407) (lf 103366241173652) (lf 15906709701) (lf 126454307012636)) (node (lf 12147990677) (lf 17114341567) (lf 1657384043480219696) (lf 12885778496)) (node (lf 122058542596238) (lf 14027432133) (lf 3350935) (lf 122058542596238)) (node (lf 1044931881915957384) (lf 15101272279) (lf 3359079) (lf 1044931881915957384))) (node (node (lf 684626317392527492) (lf 16845873339) (lf 127008828350631) (lf 14362001443)) (node (lf 100615582834823) (lf 106115624304816) (lf 16980599003) (lf 123159664394326)) (node (lf 1368227) (lf 14027448463) (lf 3375401) (lf 1368227)) (node (lf 12685025453) (lf 123709890977949) (lf 3416479) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 3288719401) (lf 69825364451415) (lf 138548129792016)) (node (lf 936845489248239752) (lf 139101174472885) (lf 1958123) (lf 15771959336)) (node (lf 118757524684936) (lf 6912925767) (lf 210015244501054) (lf 118757524684936)) (node (lf 56628540153895) (lf 14698602707) (lf 3178821) (lf 56628540153895))) (node (node (lf 13221798021) (lf 12282405043) (lf 17114587343) (lf 138548666662936)) (node (lf 99516071190675) (lf 69823350956087) (lf 8523735087) (lf 13087719478)) (node (lf 990895282651873420) (lf 1925325) (lf 17249067201) (lf 990895282651873420)) (node (lf 8486322024707295297670) (lf 188022327394326) (lf 3473751) (lf 8486322024707295297670))) (node (node (lf 2751537157) (lf 1499191) (lf 129757943185604) (lf 139648446742556)) (node (lf 47830433718291) (lf 12819292335) (lf 1859795) (lf 14362001475)) (node (lf 6509797401) (lf 15906480325) (lf 3547567) (lf 6509797401)) (node (lf 1433773) (lf 15101272217) (lf 3539303) (lf 1433773))) (node (node (lf 95118293082253) (lf 16845856923) (lf 1044962122311188646) (lf 15435874339)) (node (lf 14429642899) (lf 140750441922736) (lf 9372081034554964132026) (lf 139652339056726)) (node (lf 29140078370853) (lf 16040845519) (lf 3506473) (lf 29140078370853)) (node (lf 15906218149) (lf 15101305037) (lf 3473791) (lf 15906218149)))) (node (node (node (lf 1409359877) (lf 35737416572945) (lf 140202833862875) (lf 10939990040)) (node (lf 10403111059) (lf 103915996946589) (lf 8389501005) (lf 105565196386356)) (node (lf 14698127515) (lf 127008023044231) (lf 141304358985919) (lf 14698127515)) (node (lf 100617059377319) (lf 14161584277) (lf 3424585) (lf 100617059377319))) (node (node (lf 10134560903) (lf 12282388627) (lf 123709890961617) (lf 92369446043676)) (node (lf 12147925139) (lf 106115691405495) (lf 140203773255855) (lf 15772074038)) (node (lf 14966546583) (lf 1794243) (lf 1157564759124213952) (lf 14966546583)) (node (lf 10920940888539839889416) (lf 999917878962176198) (lf 3318163) (lf 10920940888539839889416))) (node (node (lf 2751668233) (lf 104465887019174) (lf 129757942939812) (lf 12080930868)) (node (lf 47832446984199) (lf 9371810785588751548590) (lf 1024053) (lf 15435874371)) (node (lf 4362280977) (lf 15906480269) (lf 3375385) (lf 4362280977)) (node (lf 1433763) (lf 14967087323) (lf 3441009) (lf 1433763))) (node (node (lf 9731956871) (lf 35738221977645) (lf 860263) (lf 16912449571)) (node (lf 14429905047) (lf 581699) (lf 139105067049149) (lf 138553498501216)) (node (lf 95119098552453) (lf 663629) (lf 3326251) (lf 95119098552453)) (node (lf 1433647) (lf 139103322218653) (lf 85771570872336) (lf 1433647))))) (node (node (node (node (lf 1106053) (lf 11745419407) (lf 9298167940976811278492) (lf 100065222246416)) (node (lf 13892968591) (lf 106115557187741) (lf 15638257833) (lf 100066832859176)) (node (lf 1677910025) (lf 1613893) (lf 1153060609606910140) (lf 139653412798566)) (node (lf 12148121765) (lf 123709085573265) (lf 3424567) (lf 12148121765))) (node (node (lf 10000343173) (lf 106114751783057) (lf 17114603743) (lf 10201096216)) (node (lf 1220629) (lf 9298023808194401697964) (lf 16980484269) (lf 126455917625396)) (node (lf 1286173) (lf 1477237857080344584) (lf 1153061709118423230) (lf 1286173)) (node (lf 127004935774343) (lf 118761350267028) (lf 3195211) (lf 127004935774343))) (node (node (lf 11208417415) (lf 103915996995749) (lf 1153045214430691536) (lf 13087506460)) (node (lf 12147957909) (lf 140200686117047) (lf 1657385143260479568) (lf 117660629778496)) (node (lf 122056126677134) (lf 7315529805) (lf 3252619) (lf 122056126677134)) (node (lf 1044931881915957412) (lf 15101272279) (lf 3490145) (lf 1044931881915957412))) (node (node (lf 92918464454789) (lf 12819341499) (lf 13208364209916567142438) (lf 1597475)) (node (lf 10268893319) (lf 141300197744829) (lf 1900760) (lf 16913031292)) (node (lf 303139) (lf 14027448519) (lf 3178789) (lf 303139)) (node (lf 1053944579064430754) (lf 68725987057741) (lf 3449251) (lf 1053944579064430754)))) (node (node (node (lf 1204359) (lf 16040452239) (lf 53332690001999) (lf 123154966773776)) (node (lf 7674638247921714299016) (lf 139100906021021) (lf 893035) (lf 117659019165736)) (node (lf 119307280490633) (lf 1613957) (lf 2089087) (lf 119307280490633)) (node (lf 1368103) (lf 1761491) (lf 3375425) (lf 1368103))) (node (node (lf 13221601413) (lf 106114751733905) (lf 140202699579599) (lf 126454038577176)) (node (lf 29139004465157) (lf 35738356244535) (lf 8523735143) (lf 139650057355316)) (node (lf 846763051944411276) (lf 1695949) (lf 141304359002337) (lf 846763051944411276)) (node (lf 6715398561535624495238) (lf 52232641372183) (lf 3359055) (lf 6715398561535624495238))) (node (node (lf 1122313) (lf 99517749035156) (lf 15906709669) (lf 10469859356)) (node (lf 12147925125) (lf 12819325111) (lf 2056419) (lf 15772155968)) (node (lf 999903581216882830) (lf 14832771277) (lf 3449251) (lf 999903581216882830)) (node (lf 1044931881915941000) (lf 123709622509721) (lf 3424615) (lf 1044931881915941000))) (node (node (lf 756683911430455428) (lf 12819325083) (lf 131407143297191) (lf 14362632278)) (node (lf 118207768879239) (lf 1153027620231151792) (lf 16980598971) (lf 126458199326806)) (node (lf 1466531) (lf 14966972615) (lf 3408169) (lf 1466531)) (node (lf 15906250925) (lf 16980353243) (lf 3359103) (lf 15906250925)))) (node (node (node (lf 1597587) (lf 4362477615) (lf 69825364418639) (lf 139647641436176)) (node (lf 1543675923) (lf 106115557073053) (lf 1925347) (lf 138549740404776)) (node (lf 118757524668552) (lf 5839052807) (lf 1720444884026638398) (lf 118757524668552)) (node (lf 56627600613383) (lf 14430134419) (lf 3227973) (lf 56627600613383))) (node (node (lf 7231862348606289805445) (lf 12550840499) (lf 9371954918371161194702) (lf 139648178307096)) (node (lf 10268876947) (lf 69823350956079) (lf 140203773452495) (lf 117659958689846)) (node (lf 8117414155484147122316) (lf 1695939) (lf 17249050849) (lf 8117414155484147122316)) (node (lf 1384489) (lf 1540282755446259734) (lf 3490135) (lf 1384489))) (node (node (lf 22541666230281) (lf 170428463505446) (lf 129757943185572) (lf 11274616867)) (node (lf 47830433718279) (lf 140200551833775) (lf 1859763) (lf 14362894422)) (node (lf 4362313745) (lf 13758931085) (lf 3383707) (lf 4362313745)) (node (lf 1417379) (lf 1777817) (lf 3309933) (lf 1417379))) (node (node (lf 112710479126669) (lf 9224227824150620029082) (lf 1071984270166769830) (lf 15436374118)) (node (lf 118209782145171) (lf 140750441906352) (lf 2072701) (lf 126458870415456)) (node (lf 29139809902597) (lf 16040714383) (lf 3522857) (lf 29139809902597)) (node (lf 12684992653) (lf 16980386013) (lf 3506559) (lf 12684992653)))) (node (node (node (lf 2483200005) (lf 4362477609) (lf 15101321435) (lf 92369177608216)) (node (lf 12013723795) (lf 139100905971885) (lf 8389500973) (lf 12080144436)) (node (lf 102814874558611) (lf 963883583311200390) (lf 141304358887615) (lf 102814874558611)) (node (lf 96218610196615) (lf 14832836805) (lf 3457353) (lf 96218610196615))) (node (node (lf 11208302727) (lf 12550824083) (lf 141302345474257) (lf 98966515908636)) (node (lf 99516339658901) (lf 12953575611) (lf 1076488969238724782) (lf 138550679928886)) (node (lf 14966546575) (lf 1925339) (lf 3162371) (lf 14966546575)) (node (lf 10920940892388331929608) (lf 999917878962176150) (lf 3375457) (lf 10920940892388331929608))) (node (node (lf 84122371432583) (lf 104465887019158) (lf 1892455) (lf 12214255651)) (node (lf 10256632912558071889926) (lf 1581121) (lf 17248887001) (lf 15436636262)) (node (lf 6509764625) (lf 6376005711) (lf 3408153) (lf 6509764625)) (node (lf 1532079) (lf 14967070875) (lf 3457393) (lf 1532079))) (node (node (lf 11745239183) (lf 35738221977629) (lf 7047274537) (lf 16912769148)) (node (lf 118209782145159) (lf 1614019) (lf 141304224653533) (lf 139653010145376)) (node (lf 11611218085) (lf 794705) (lf 3375413) (lf 11611218085)) (node (lf 11879702695) (lf 16980353229) (lf 9663963152) (lf 11879702695))))) (node (node (node (node (lf 1204357) (lf 16040452263) (lf 1826911) (lf 105562780467216)) (node (lf 114908697059465) (lf 139101174472891) (lf 15638257833) (lf 105564391079976)) (node (lf 1677893641) (lf 1459208065340948484) (lf 1153060609606779068) (lf 16913358972)) (node (lf 11611185285) (lf 123709085556881) (lf 3473719) (lf 11611185285))) (node (node (lf 11074084997) (lf 106114751766697) (lf 140202699612375) (lf 13087473688)) (node (lf 29138736029715) (lf 9298023808194401632412) (lf 15906480301) (lf 12080472116)) (node (lf 6241361941) (lf 1477237857751449608) (lf 1153061708313116862) (lf 6241361941)) (node (lf 127005875364007) (lf 120960373522580) (lf 3244363) (lf 127005875364007))) (node (node (lf 13355901063) (lf 103915996881045) (lf 1892579) (lf 117658213859356)) (node (lf 99516339626117) (lf 12953575599) (lf 1657385143260479536) (lf 123158187999296)) (node (lf 122058542629014) (lf 6241755205) (lf 3293443) (lf 122058542629014)) (node (lf 8560081976655523119240) (lf 1777879) (lf 3514795) (lf 8560081976655523119240))) (node (node (lf 92919001325701) (lf 12685107379) (lf 131407277777095) (lf 1335363)) (node (lf 12282175639) (lf 141300197744817) (lf 17181769944) (lf 17046683715)) (node (lf 319523) (lf 14966989007) (lf 3227941) (lf 319523)) (node (lf 1417261) (lf 68725987057693) (lf 3219847) (lf 1417261)))) (node (node (node (lf 1335431) (lf 8781505959783715618958) (lf 69825498701911) (lf 126453501706256)) (node (lf 936845489248256140) (lf 106115557138605) (lf 909419) (lf 123156577386536)) (node (lf 118757524684948) (lf 1630279) (lf 210015244632158) (lf 118757524684948)) (node (lf 30239724216359) (lf 1794259) (lf 3522881) (lf 30239724216359))) (node (node (lf 11074183301) (lf 864788446912544936) (lf 14967038159) (lf 10201423896)) (node (lf 10182728842672787832836) (lf 69823350956091) (lf 7449927759) (lf 105565330604086)) (node (lf 990878240020267148) (lf 1679555) (lf 141304359002305) (lf 990878240020267148)) (node (lf 8486322024707362447522) (lf 188022797295686) (lf 3359063) (lf 8486322024707362447522))) (node (node (lf 2751537159) (lf 846776247694688404) (lf 15637979301) (lf 15771861020)) (node (lf 6641530511650192507012) (lf 140200551866551) (lf 2056403) (lf 138551351017536)) (node (lf 1946361873) (lf 15906513101) (lf 3482023) (lf 1946361873)) (node (lf 385069) (lf 14564384921) (lf 3457383) (lf 385069))) (node (node (lf 756688309476966532) (lf 16845889723) (lf 1071984270166999238) (lf 15033172003)) (node (lf 118209782161559) (lf 140750441922748) (lf 17114816731) (lf 15772336214)) (node (lf 1859747) (lf 16040714439) (lf 3424553) (lf 1859747)) (node (lf 12684992677) (lf 14832853149) (lf 3383707) (lf 12684992677)))) (node (node (node (lf 873787397950718084) (lf 35737416605737) (lf 12913153249393756520526) (lf 85772107743256)) (node (lf 10134659219) (lf 139101174472877) (lf 2056427) (lf 139649252048936)) (node (lf 10537361555) (lf 127008023109831) (lf 1720444884026638398) (lf 10537361555)) (node (lf 56628540203047) (lf 14564352197) (lf 3342661) (lf 56628540203047))) (node (node (lf 1105927) (lf 12148170899) (lf 1843297) (lf 10469269532)) (node (lf 99516339626131) (lf 69823216705591) (lf 140203773452463) (lf 123157516910646)) (node (lf 990895282651824268) (lf 1794255) (lf 17249050817) (lf 990895282651824268)) (node (lf 10920688686960707141640) (lf 1540282755446259734) (lf 3539287) (lf 10920688686960707141640))) (node (node (lf 1677860873) (lf 170428463505430) (lf 127558517031076) (lf 11275624488)) (node (lf 47832447000599) (lf 17114325175) (lf 1728691) (lf 15033172035)) (node (lf 6509797393) (lf 15906611405) (lf 3178773) (lf 6509797393)) (node (lf 1532077) (lf 15101272217) (lf 3342701) (lf 1532077))) (node (node (lf 112711552966797) (lf 1548349) (lf 1071983720075411622) (lf 1925155)) (node (lf 12282159239) (lf 1597507) (lf 1711436585126035516) (lf 15033262176)) (node (lf 10773096719422698307588) (lf 1712209) (lf 3244331) (lf 10773096719422698307588)) (node (lf 15906349229) (lf 15101304989) (lf 3539327) (lf 15906349229)))) (node (node (node (lf 4630683653) (lf 3288670225) (lf 123710025162959) (lf 98966247473176)) (node (lf 14161207443) (lf 139100905971869) (lf 7315497005) (lf 13087703092)) (node (lf 12550627475) (lf 1035941177349128326) (lf 140204578824383) (lf 12550627475)) (node (lf 127005338443943) (lf 14564237461) (lf 3490121) (lf 127005338443943))) (node (node (lf 13355786375) (lf 6863008549520194945170) (lf 1013431976714764496) (lf 100066027552796)) (node (lf 10537345173) (lf 140200686117051) (lf 1144045712696787118) (lf 139650191573046)) (node (lf 14966841499) (lf 1053962173398220994) (lf 3187075) (lf 14966841499)) (node (lf 10920940892388331913224) (lf 972895731106496662) (lf 3408225) (lf 10920940892388331913224))) (node (node (lf 92918464454791) (lf 100617260679318) (lf 1612349146718330950) (lf 12215148598)) (node (lf 10268893331) (lf 4362592317) (lf 17181769944) (lf 1925187)) (node (lf 6510092313) (lf 5302181903) (lf 3473689) (lf 6510092313)) (node (lf 1925295) (lf 9224371956933029675162) (lf 3482023) (lf 1925295))) (node (node (lf 13892722831) (lf 68723839311925) (lf 7047274537) (lf 17046683683)) (node (lf 7896026202252887867526) (lf 1630403) (lf 141304224653501) (lf 15435915366)) (node (lf 99517145063557) (lf 6510223377) (lf 3391797) (lf 99517145063557)) (node (lf 12819243183) (lf 14832738461) (lf 10939924496) (lf 12819243183))))) (node (node (node (node (lf 1335429) (lf 12819226767) (lf 53332690034775) (lf 13087408144)) (node (lf 792713258540826760) (lf 103916399665309) (lf 1908905) (lf 11274838056)) (node (lf 1261021641035644936) (lf 1679557) (lf 1139548160517701820) (lf 17047576702)) (node (lf 12148056197) (lf 123159329751244) (lf 3506487) (lf 12148056197))) (node (node (lf 13221568645) (lf 97318390276241) (lf 14967070935) (lf 117657945423896)) (node (lf 29139004497941) (lf 9298010295745849426076) (lf 1135037413930401964) (lf 15772057652)) (node (lf 103914386186389) (lf 1477237857751433224) (lf 1148555359906676926) (lf 103914386186389)) (node (lf 127005338427527) (lf 120960776175764) (lf 3293515) (lf 127005338427527))) (node (node (lf 13356032135) (lf 103366241173668) (lf 15235326117) (lf 123155772080156)) (node (lf 10537312389) (lf 140200686117039) (lf 1657385142991847472) (lf 126456722931776)) (node (lf 122058542629006) (lf 7315497029) (lf 3326211) (lf 122058542629006)) (node (lf 1044928033423917192) (lf 14564384921) (lf 3539297) (lf 1044928033423917192))) (node (node (lf 92919001391241) (lf 12685107355) (lf 128108608413863) (lf 1597603)) (node (lf 14429659287) (lf 141300197728433) (lf 17114833147) (lf 17047249022)) (node (lf 1351843) (lf 16040730831) (lf 3309863) (lf 1351843)) (node (lf 11879686309) (lf 15101305051) (lf 3391869) (lf 11879686309)))) (node (node (node (lf 1597575) (lf 1450033) (lf 69825498701903) (lf 15771762704)) (node (lf 936845489248256136) (lf 106115557138589) (lf 1941739) (lf 126455112319016)) (node (lf 972861642219094152) (lf 5839118407) (lf 210015244632126) (lf 972861642219094152)) (node (lf 30239321546759) (lf 1728659) (lf 3547567) (lf 30239321546759))) (node (node (lf 13221666949) (lf 864788446912544912) (lf 17114587351) (lf 15771828248)) (node (lf 86321931657363) (lf 35738356211759) (lf 8523735119) (lf 12214362166)) (node (lf 990895282651873428) (lf 1794253) (lf 17249067233) (lf 990895282651873428)) (node (lf 8486285992611741450374) (lf 188022797295638) (lf 3424599) (lf 8486285992611741450374))) (node (node (lf 1677795333) (lf 103366241058964) (lf 15906414757) (lf 138548935098396)) (node (lf 1237015) (lf 17114325179) (lf 2056371) (lf 139650862661696)) (node (lf 4362313753) (lf 14832738501) (lf 3514795) (lf 4362313753)) (node (lf 10994736881380318609442) (lf 1843417) (lf 3506535) (lf 10994736881380318609442))) (node (node (lf 86321394720901) (lf 12550824091) (lf 1071984270166999206) (lf 15033720928)) (node (lf 12282159251) (lf 1153027620231151792) (lf 17114816699) (lf 138552827412566)) (node (lf 1351717) (lf 13893165199) (lf 3457321) (lf 1351717)) (node (lf 11611185293) (lf 139103053766813) (lf 3441023) (lf 11611185293)))) (node (node (node (lf 1089541) (lf 3288703017) (lf 123710025195735) (lf 10200834072)) (node (lf 14161191059) (lf 139101174472861) (lf 1941613) (lf 100067638165556)) (node (lf 12550643867) (lf 118211393151111) (lf 141304358985967) (lf 12550643867)) (node (lf 88859811084653856798556166) (lf 14564352149) (lf 3375433) (lf 88859811084653856798556166))) (node (node (lf 2617434119) (lf 12550856883) (lf 1585320401457348688) (lf 10940022812)) (node (lf 10537312403) (lf 69823216672815) (lf 131407143362735) (lf 126456051843126)) (node (lf 10403111055) (lf 1925327) (lf 17248821441) (lf 10403111055)) (node (lf 10920940892388331929636) (lf 119311441649815) (lf 3211615) (lf 10920940892388331929636))) (node (node (lf 2751602697) (lf 170427993604118) (lf 129757540286628) (lf 12080021539)) (node (lf 47832446984211) (lf 17114325167) (lf 137454121795762) (lf 15033983072)) (node (lf 6510092317) (lf 14832738445) (lf 3211543) (lf 6510092317)) (node (lf 1925293) (lf 1794139) (lf 3375473) (lf 1925293))) (node (node (lf 918828891648401540) (lf 35738222026805) (lf 1908841) (lf 1925283)) (node (lf 14429642887) (lf 565315) (lf 141304224768237) (lf 15772418144)) (node (lf 99517413531813) (lf 663631) (lf 3309867) (lf 99517413531813)) (node (lf 15906218125) (lf 123709890863261) (lf 83572547584016) (lf 15906218125)))) (node (node (node (lf 4630814725) (lf 106114751783081) (lf 15101321431) (lf 100065759117336)) (node (lf 12013756563) (lf 139100905906333) (lf 13429788191944845393964) (lf 117659824472116)) (node (lf 14698111123) (lf 1477237857751449668) (lf 1153061709118554334) (lf 14698111123)) (node (lf 100616656707719) (lf 120960776290500) (lf 3539273) (lf 100616656707719))) (node (node (lf 11208351879) (lf 1482805) (lf 1153045214564942040) (lf 105563585773596)) (node (lf 99516071190661) (lf 106115691372719) (lf 7449944113) (lf 12885450816)) (node (lf 12819030159) (lf 1679437) (lf 3195139) (lf 12819030159)) (node (lf 97318121824421) (lf 999917878962077846) (lf 3440993) (lf 97318121824421))) (node (node (lf 92919001325703) (lf 104465886920854) (lf 1612349146718330918) (lf 12885426211)) (node (lf 100615582834835) (lf 1441187619047702576) (lf 2097384) (lf 1925315)) (node (lf 6510092305) (lf 7449862223) (lf 3490073) (lf 6510092305)) (node (lf 1532067) (lf 1810525) (lf 3539313) (lf 1532067))) (node (node (lf 11745222791) (lf 68723839311901) (lf 860201) (lf 17046986878)) (node (lf 1253401) (lf 1728707) (lf 141304224522429) (lf 15772467302)) (node (lf 12148088997) (lf 663569) (lf 3473717) (lf 12148088997)) (node (lf 16040468655) (lf 16980353181) (lf 92368640737296) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x96a385c3110759 0x5f4127470d8462 0xb1c0f1470f818a 0xd4c03b42bd857a) (w 0x1c4e21583b88e23 0x165c38ac5ed0b59 0x15342e684608e2f 0x6441d9854d8b62)) (q (w 0x160238cc31108fa 0x17a42f3471b8bda 0xadc0c682528bcf 0x158c2ba8175039e) (w 0x14ec2a0853d0a86 0x134c237418d8002 0x1c76255850e8ac7 0x16bc2a585ef0a21))) (q (q (w 0x108420d833c8a97 0x1c8626683a08e3f 0x139c28047238a02 0x1c9e07383ba8e4b) (w 0x52394c5ed0bd5 0xeba395c0dd01c6 0x14a4392472d8a96 0x1cc635486ab0e5f)) (q (w 0x1cce29a85330d89 0x1ccc37c85370d99 0xaec16281e28e6b 0x139c29685048577) (w 0x1ce606183a08e6f 0x1cee29885290d99 0x1cec38485350d9d 0x168e2f285a28e7b)))) (q (q (q (w 0x1cda39fc4e70a09 0x17b42dd47418522 0x1d1629484dc8e87 0x1aac1c5842f0775) (w 0x17342ee85b08e8f 0x1d2e16a825e8e93 0x16b23a6c2d504b5 0x68423847438e86)) (q (w 0x170e2e285c28e9f 0x14423a8c4e70a05 0x17b42c547538562 0x36e2ab80da8eab) (w 0x18ea2abc17703c5 0x8940f147578186 0x1d6e2c082528eb3 0x175a3aec0c30d01))) (q (q (w 0x1d862e4875f8bda 0x1aaa3b1c0c30d51 0x16e42d347658186 0x1d9e0e783290aee) (w 0x2e43b4c2350491 0x1db605c80148ed7 0x15e21aec35d0759 0xe822bcc1cf0a92)) (q (w 0x13ac0f1476f8716 0x1c9e21787268ee3 0xe823abc0bd0ead 0x8c4124477387fe) (w 0x1dde0f381e28eeb 0x78a3bcc5e90af9 0x1d542f542cd859a 0x1dee29484de8eab))))) (q (q (q (q (w 0x1df60b38169038d 0x9723bfc5ed0b91 0x13a41ee478189aa 0x15de2bb81ce8f07) (w 0x17aa3c2c4230881 0x68c0e4475f8ebe 0x154c2d683ae8f0f 0x19ac369872a8f13)) (q (w 0x97432e472b81ce 0x523c5c16902d6 0x1b9c35e80e901be 0x1db6065876c8f1b) (w 0x11423c7c30b0745 0x1e461c38349069a 0x1d6a3c9c4d90c61 0xac4129475b8aa6))) (q (q (w 0x15f42f4856a8f2b 0x17a61a884a68afb 0x5041b583db0865 0x136430e43db8292) (w 0x103429386328867 0x16b412983ad0552 0x16cc1d647978b02 0x103412985870a9e)) (q (w 0x23c2fb47998562 0x16be2f185ae8f37 0x1e7e1d6879d8bde 0xeb23d0c46709c5) (w 0x16623d1c5530b5a 0x1e9e2df87a58bc6 0x160a3d4c4e70a3d 0x1e6a2c1c5ef0bc6)))) (q (q (q (w 0x165c192804b00ae 0x1eae06781488f37 0x1e6c2a985ad0766 0x7ec0ce861b08fe) (w 0x1eb61bd840d0402 0x8a43d7c0570bed 0x1e6e2cb879b064a 0x96c11b81e30f46)) (q (w 0x1ec6206862f061a 0xc7c253830308a1 0xdec31785970f36 0xaa43d8479b88fe) (w 0x17ac1d98511019e 0x6ac3cd85530b5a 0x5a418681b308fe 0x1e6e1bd840d008e))) (q (q (w 0x168429e85910609 0x7c425345a18652 0x72a3d8c45108aa 0x1ece25381eb03e2) (w 0x1c44141811b0265 0x6fc0bd808f03c6 0xc8402587b308a6 0x10dc1ef83e50c2a)) (q (w 0xdec0b485970b76 0x18bc3d883030c62 0x47427884d68237 0x33c154814b013e) (w 0x16b42f583b30a22 0xc2c00a811b0aa6 0x186c3d8839d072a 0x188429a87ad0f36)))))) (q (q (q (q (q (w 0xcd4195862f02d2 0xdbc1b1836b09be 0x11c23482fd0636 0x10342858467061a) (w 0x46e3d083c50c4e 0x187a08ec29b03c5 0x62c18681a10f32 0x6fe2f1856c8267)) (q (w 0x13240db829b8bb2 0x114422a849702de 0x476144811c8adb 0x11a4233818b0ad9) (w 0x165a144c61b0436 0xa24181831f0f46 0x46c099861b08fe 0x189c206830d06f6))) (q (q (w 0x96a08dc7a1078a 0x4ce11c84d70a32 0x95a144c5570495 0x1ec22abc5530b02) (w 0x3bc099456d8616 0x114c0bf84328267 0x11fc025861b0f66 0x18c42cb831f0642)) (q (w 0x17ae31787b10606 0x5ec0f184ef0f2d 0x93c21947978c5e 0x1e5c22984a703ea) (w 0x18c40c58169033a 0xdec2f585530c5e 0x5bc2b881b68867 0x129c2ce84530a9e)))) (q (q (q (w 0x11fc10d81d1063e 0x187c219861b0356 0xe741ca80150266 0xbf43d8856d0606) (w 0x11c0c58169061a 0x18bc234846b08ce 0x8c4125413386f6 0x14c409986208867)) (q (w 0x137c08d86330a52 0x189c18d832b06d6 0x11c17e87a1078a 0x10341d6411b88ce) (w 0x11ae03181ca8267 0x114a2f5c23303c5 0x60c12347978942 0xa2c14f81e28f37))) (q (q (w 0xa7e0bf84528517 0x5240a1826b05b1 0x151e2a485468f47 0x72c22a81eb0bd1) (w 0x78a2a4c17f08a6 0x92c12482cb03da 0x135a2f4c2310e1a 0x170c21b47ad846e)) (q (w 0x17142d947b38be6 0x26604c80fc8f6b 0x78a07ec0b50ed1 0x5bc22a4769846e) (w 0x1ee623384de8f6f 0x95a3ddc3c509b9 0x153e2d9854f0b0e 0x13bc0f145b38766))))) (q (q (q (q (w 0x16ce06a85b28f7b 0x17142ce47bf881a 0xc943e1c5710f83 0x11fc1bd87c58376) (w 0x16cc35647c78436 0x15862a885608b67 0xbcc17882930575 0x150c2a080008f93)) (q (w 0x8040fd82ea8a83 0x1f2e08b81448a87 0x5a40d2876904b5 0x1f3611882468ed3) (w 0x16222b9c5510ae5 0x8d400a45518aa2 0x1c3e124870f0b13 0xc923e7c19d03c5))) (q (q (w 0x1643e8c37b08fe 0x1f5611582e88fa7 0x93c12481870b11 0x1f660c187cc8faf) (w 0x1f6e02c87c70d31 0x73a3eec37b063d 0x16419141cf8aea 0x16962d283288aeb)) (q (w 0x78a3efc28103c5 0x1c3c143c299050e 0x9240be85888e1f 0xa1c31f4589849e) (w 0x9a414447e18d96 0x176a144c495099e 0x4641ee45db8bba 0x1f1a1eec4ed0852)))) (q (q (q (w 0x15cc0dc47e380b2 0x16423f87d10b3e 0xb412447e58d0a 0x1b6012806c8fcf) (w 0x137a3f4c1ed0491 0x17742cd47eb8a6a 0x8f23f7c55d0fdb 0x128c229409f813e)) (q (w 0x5740a8863e8fe3 0x14f429d80008fe7 0x14f62a783b08a77 0x1ef22b7c5dd0add) (w 0x1c3c0d547bd892a 0x35412b470f82d2 0x1fde27385208feb 0x16ce361840d0b65))) (q (q (w 0xeea3fcc30d0265 0x13dc3d647fb8716 0x1fc4229839503c6 0x14d43f2816f0f6e) (w 0xf1418d833702ba 0x62c0b4830d05fa 0x1ee42348467008e 0x138c0d281a10236)) (q (w 0x5742d947ad88ce 0xc343d687a1078a 0x1ee429a811b0316 0x16cc0ae873c8b67) (w 0x16ce08d87b909e6 0x523d6c15d0d09 0x135411a83a5004e 0x5dc0f4824b0396))))))) (q (q (q (q (q (q (w 0x523dbc76d0b12 0x92c26b817d071e 0x100c3db85eb0eda 0xcac19a83370e1e) (w 0x138c14483c50636 0x119c0d0819d0b12 0x5a4023876d08d2 0x54431c428985fa)) (q (w 0xe3c0c380148b13 0x1c3e17e85eb89ae 0x543dbc30b08a9 0xbf43b6824b046a) (w 0x1ff4121870e8ffb 0x5a4023846708d2 0x14c40ae87e48487 0x1ff40b7824309e2))) (q (q (w 0x62c0b4830d09be 0xa2408d846908ce 0xcd40ed84350b66 0x11c0ee82fd0636) (w 0x1c3e1e284e28487 0x1f5a121c4670486 0xbf412181690eda 0x9a42f54243808e)) (q (w 0xf1418d833703c6 0x10cc271824903da 0xa2412181ab0462 0x5a421a82fd0eda) (w 0x16cc2348467008e 0x62c18687e28487 0x1db626c86ba8bd7 0x1aea3ebc4670e1d)))) (q (q (q (w 0x4ba3dfc6ef0f7e 0xbf418d47e3822a 0x1f5c26c87be8fcb 0x16cc08d818b061a) (w 0x1f5e038808c8f7f 0x1b323fec15d0235 0x16cc3fe87ff89b2 0x200626c873c8ffb)) (q (w 0x1efe3df87fd05b6 0xecc06782c10291 0x1f4c2cb85530b5a 0xc6c206836f06d6) (w 0x1a4c27183c50dde 0xbf426c873d0d9a 0x46c2338047061a 0x154e3df81a10b66))) (q (q (w 0x154a2d6c30b074d 0x684349811b0bd6 0x16ce26c85b30f7e 0x17ae345840d0d29) (w 0x1ff61c7823909ad 0x2dc401c1150141 0x201e1c78239100b 0xb6c2d987db0d01)) (q (w 0x90c08d830d0316 0xecc15487aa8b67 0x17742f785b10a22 0x1f4c2cc859b0bc6) (w 0x1a0429886ab081a 0x16cc2a9869f0d32 0xdac121811b061a 0x5222a9c31506de))))) (q (q (q (q (w 0x152c15481470132 0x14c4355840d0766 0x26634f869701aa 0x2642cdc15d0d31) (w 0xc342a981a10f7e 0xdac121811b008e 0x119c26f831506de 0xbf4387831a8133)) (q (w 0x26602384670132 0x119c08dc3d309c5 0x138a04cc0990487 0x17b42b44553879a) (w 0x1dca2c0c5810b67 0x9bc26b47ab871e 0x1d0c21b427184e2 0xca42d185b68e87))) (q (q (w 0x99e13382a28b47 0xa92151c28d0fbd 0x61c12545b783da 0x1f6e1e984dc8f7f) (w 0x1c223efc4d90d41 0x202e299880989b2 0xd44229480d8df6 0xc8a408c455101f)) (q (w 0xf3c3d048138f86 0x6ea3d0c0990df6 0x119c3d848158536 0xcac29486f708d2) (w 0x17142ce83230606 0x86c02c81bb0ae2 0x18a423f85310d8a 0x2640c5830d0486)))) (q (q (q (w 0x205e3dc87a10a5e 0x1be240cc2d50f41 0x1e84297852909b2 0xc6a40dc0990f72) (w 0x1a8438684e3076e 0x11c17e88191036 0x1ee43d0852f08ce 0x22a18dc8170132)) (q (w 0x1154228806d06b2 0xe2c1d148178f62 0xdfc40b860a9033 0xc8c192830306ea) (w 0x6ec2b885c50b3a 0x119c186805908fe 0x18a410d86f708d2 0x6ac10181fb0486))) (q (q (w 0x14a429886c50636 0x11c0b481b30316 0x2643dc87a10a5e 0x1a3429482888487) (w 0x1ee43d0852f0486 0x14a437c87df0132 0x2643dc87a10a5e 0xa26072825a8487)) (q (w 0xc6e23f80590375 0x11a615187d903c5 0xbc417682230545 0x1ee61e484e08f43) (w 0x131a3efc4ab0a19 0x206e28688178ebe 0x145240ec5e30bdd 0xf3c27045158f3a)))))) (q (q (q (q (q (w 0x12042228470903f 0x208e29b87b89043 0x1f32412c41d0771 0x173a3f3c2310fce) (w 0x120426f48278b8a 0x78a415c5371053 0xec2416c2830526 0x209c2ce47498e92)) (q (w 0xae415f84688b3b 0x11c12e446984b2 0xdb425e4827808a 0x7be0f78134905f) (w 0x20c6262876108b9 0x1762419c44508dd 0x8040d748358bc6 0x20de26a878104b6))) (q (q (w 0xad415b84110ecd 0x14341ad83430936 0x17bc26384c50a1e 0x172c2f685e30bae) (w 0x12ac0c884630b92 0x20ee2eb84c69073 0x92a41ec03b0221 0x20fe05f8113004a)) (q (w 0xbc417982bf1059 0x210e226824a9083 0x1c7a40ec81d0b95 0x173238fc69d0d4e) (w 0x3b43c545cd8bba 0x16ce2d985c88bbb 0x4322e4c44d0745 0x138a3c5c1110046)))) (q (q (q (w 0x98c2db48458902 0x16622dbc24b0492 0xc9c2648599906a 0xbc241ac05706fe) (w 0xa8c15d884783f6 0x8a415d4849851a 0x832425c2ed05e6 0x212415d822300f6)) (q (w 0x836425828d0546 0x78a424c1a504b1 0x45c139484d8572 0x213e161825884e7) (w 0x93a3fdc3c30ff5 0x1dda428c023004a 0xf4238477783fa 0x215606183a290a7))) (q (q (w 0x92a42bc4d3048d 0x7fc290485989a6 0x151e2a3800090b7 0x211e15f884704b1) (w 0x118a42ec1a904b9 0x1ec0a4485f8622 0x218e03c808e90c3 0xa92166c2d30599)) (q (w 0x12a4290486583b6 0x21a6102825890cf 0xb4e27382d30a42 0x8c4386820104b9) (w 0x131c2cc832490d7 0x92a436c37f0956 0x12ac26247e98fd2 0x16362c7858c90df))))) (q (q (q (q (w 0xb4412f82030291 0x21c60f3822c8b1f 0x17da2f4c86b0bd1 0xb4c08e4873843a) (w 0x14dc27042d38462 0xec01f808690eb 0x21de0218258807f 0x172a43cc44d074d)) (q (w 0xfcc1d045cb8bc6 0xa5414281e28bc7 0x21ec0ff87f690f7 0x21fe267852090fb) (w 0x1812440c0270745 0x3940864883843a 0x221e2248500910b 0x8c4444c0e50e99))) (q (q (w 0x78c16785229117 0xac388488d8f7a 0x6b60b481ac8057 0x13c211ec16b0479) (w 0x124425d44f1892a 0xc7617e831c8977 0x6c20d5c1690355 0x5a40d741b182d2)) (q (w 0x12f624884bc835f 0x622253c48f094d 0x9bc04f418982ce 0x9be0b38776813f) (w 0x127a388c491105d 0x5940cb449f8916 0xc1617b8304832f 0x1e320bac16302e9)))) (q (q (q (w 0x19843f047778cfe 0xd76209835c8f1b 0x21f23f0c21d1069 0x11e443642e785ce) (w 0x20d623d8838905f 0x20c6c1630319 0x14fc00045458a8a 0x14fe2d383288003)) (q (w 0xd82194c5a90651 0x157a1b0c5ed0b56 0x1794000455f8b8a 0x15962f085648003) (w 0x15122c9c5e10b25 0x16e429f45458b72 0x169e36f80148a7f 0x52199c3330029))) (q (q (w 0xbec00a42ff85fe 0x16a6331801485f7 0x5217ac2f50029 0xc0400a42fd85fa) (w 0xcb619680148603 0x5219cc3390029 0x1b0400a45ab8d12 0x171637180148b73)) (q (w 0x522f0c6e70029 0x1ac400a45e58da6 0x198e36d80148bdb 0x52312c6250029) (w 0x1a7400a46898dae 0x181e30380148d3b 0xcf200ac6430029 0x199c19e40138026)))))))) (q (q (q (q (q (q (q (w 0x26004833c8c87 0x190a007c00f0679 0x19dc2d3433d8cee 0x27e0b5809e8b4f) (w 0xbd22d4c1610b51 0x5b418042f58cca 0x16ae32a85aa8603 0x17122dcc6610b71)) (q (w 0x19fc2f045c58cf6 0x179633585e48bc3 0x198a2f6c65d0bd9 0x186431246438ce6) (w 0x198e33786888c4b 0x181a333c6590d39 0x18dc00a45fd8bfa 0x181e3b4825e802b))) (q (q (w 0xb9a344c47f0fc1 0x121c2a442e185c2 0x9ec13e864e85cf 0x3a406f82fa8a93) (w 0x17d42a882548d3b 0x1b060fa85048d63 0x1b4e0bf82350495 0x16aa36bc2cd04b5)) (q (w 0x1a8a36dc0b30182 0x12ac35146df8622 0x1b9e0be824a8dc7 0x1da613e827f0c75) (w 0x1ce43f0c38f05f5 0xa6c2644839874e 0x8740298381037a 0x21f61ff850890db)))) (q (q (q (w 0x21ec17082c705e1 0x88c114884c858f 0xbb2170c2f305da 0x12a428742c7858e) (w 0x223e06783bc909b 0xc9a448c02d048d 0x7ac3b8489386f6 0x13823b8c5090a0a)) (q (w 0x139c2914895878a 0x226625484c4912f 0x226e114822303c5 0x9ca44ec4cd0779) (w 0x1234262489f8466 0x58c0db48a18916 0x3c405048a382ca 0x2d408a82350726))) (q (q (w 0x14fc2e9849e8143 0x174e160825a8a7f 0x1af2452c23101f2 0x21c2453c2c10592) (w 0x1f4046487183fe 0x22ae0c884609153 0xffc456c0c90741 0x22c61aa8504915f)) (q (w 0x2400780130b71 0x22d60c782569167 0x1c1c004800f0bc1 0x22e624b84c2916f) (w 0x1d4245dc7290a21 0xb5444b48bd8a5a 0x5940b181b8917f 0xa44147864e9183))))) (q (q (q (q (w 0x231602c81b89187 0x1412463c2910f99 0xc92464c24d099e 0xc417d48cb80b2) (w 0x233e06585c4919b 0x22ca466c1671199 0xd3c20148b38d96 0x4a404648d18746)) (q (w 0x2400785e48253 0xc9a469c6ed0026 0x62c0dc48d58f4e 0x236638d825491af) (w 0x1dd246dc2c90a49 0x143246ec28f0192 0xc0c19148df8952 0x238e2a885d091c3))) (q (q (w 0x22da3adc75b0ad1 0xe8245bc7070026 0x223a472c38b078a 0x14a43a8488f861a) (w 0xd8e1b183868ea3 0x8343d082090545 0x147c383420d9096 0x59c12347a1892a)) (q (w 0x12443d048e782d6 0x23a6267824a8f43 0x5246ac8d5086d 0x93a475c0c90196) (w 0xa3c47348ed851e 0x23642c546378c6e 0x23ae05c88ea91b3 0x11c423682050355)))) (q (q (q (w 0x23be05c83a28357 0x12ea448c8910491 0x22c43a848f18412 0x23ce1c982fe9163) (w 0x212247ac07b0119 0xa1c124484985a2 0x14e427048f78192 0x23ee03c808691f3)) (q (w 0x12f22c0c5810371 0x65412948fd86ce 0xbdc18f4195855e 0x8404648ff85f2) (w 0x10941dc4021811e 0x11b4121846e9203 0xc72481c50b0487 0x13c2232c46506da))) (q (q (w 0x138228cc51904da 0xdec21b4905879a 0x2426067825e920f 0x1382485c53309c1) (w 0x38c2d5490d8a5e 0xf54485490f81ba 0x244e1f983a69223 0x20ba163c2c3058d)) (q (w 0xf418e482f8622 0x214e01d8852922b 0x215248bc3d51219 0x14c427048439086) (w 0x97401d810e9233 0xb1e29682c69237 0x44a48ec52d0fed 0x14d4270491f80c2)))))) (q (q (q (q (q (w 0x248e38a870a9243 0x249607687810779 0xef41dd836b0639 0x16aa494c393124f) (w 0x44c06e80e300c2 0x38c088492b821a 0x12ac289492d80b6 0x43401c8112925f)) (q (w 0x24ce01381129263 0x118a49ac2310f7d 0x113c1d249378ec2 0x133c26a85071273) (w 0x264237493b8492 0x12ac28a493d88da 0x111422845158e16 0xc0c24b893f8902))) (q (q (w 0x1ec0fd80869283 0x251618688209287 0x1efa434c20910d1 0xe2c1de49478196) (w 0x252e0d488209293 0x21de11888770e19 0x14124a6c81d08bd 0x253e273852905a6)) (q (w 0x97a4a8c043035d 0x226c3e449538316 0xffc39b49558506 0x111449e4957852e) (w 0x14d444a49598902 0x344069854692b7 0xd82069c329075e 0x1c54257830f06ba)))) (q (q (q (w 0xd863af84c286bb 0x212a3afc4ab0fbe 0x7fc416495592aa 0x1f2416482ed0a4a) (w 0x257e06287be92bb 0xba23cdc28d0f35 0x14c429149619136 0x259638a83b092c7)) (q (w 0x143a4b3c5970649 0x10141d74969903a 0xa6614c87d892d7 0x9724b6c0fb1291) (w 0x94a4b7c18b01ea 0x3541d8497182ca 0x25d622284d692e7 0xbe1cf802f0741))) (q (q (w 0x93c12482351199 0x1034158854a92ef 0x25ee26c869a92f3 0x144c4bec4a912b1) (w 0x14542f986d912ff 0xbe44b949818f6a 0x26160bf824e9307 0x261e099840d0a95)) (q (w 0x26261c583c70e4d 0x262e009800905e9 0x14224c6c1f10311 0xbe4455498f852e) (w 0x14b414b85049157 0x264e1ff85069323 0x128c27382950a05 0x12ac4b4845c932b))))) (q (q (q (q (w 0x265e23b84de92d3 0xef24ccc48709c9 0xeea4cdc3bb06d6 0x121c343499d878a) (w 0x26862948896933f 0xd3e1d0834f0745 0x137a468c8d10741 0x11f445549a38a62)) (q (w 0x269629b84e49157 0x13824d3c52f09b9 0xbe44b449a987aa 0x26ae42286d892d3) (w 0x13724d6c5371351 0x3541da49af8902 0x26c623b84e2876b 0x1b824d9c4810db1))) (q (q (w 0x1141dd49b589b2 0xbe43ee49b78772 0xc5c1df47dd85ee 0xf2448549b981ee) (w 0xe2c1e289b69377 0x26fe2528188937b 0x137a4e0c4cb1205 0x112426e49c3890e)) (q (w 0x271e3918913138b 0x23c628f88f10a45 0x1e624b4c9b112d1 0x64429e47998322) (w 0x272620687529363 0x1f7a4e5c4870235 0x2f43b949cd881a 0x273e1c783a08ee7)))) (q (q (q (w 0x262e36e800f1315 0x11524e8c1f7094d 0x108421e49d3888a 0x275e266850093ab) (w 0x9524ecc3f70879 0x7d425349db8562 0xac44b489aa93bb 0x14bc29b86e50d7e)) (q (w 0x26da4b4c6af09c2 0x2cc17a49df8722 0x278e24284e293c3 0x173e2e787c111fd) (w 0x25a24f2c47908ba 0x22ac4d94969879e 0x173c45549b38d0e 0x11dc35784810db2))) (q (q (w 0x267c4b486d506f6 0x86c26345cf89be 0x14344be86d89157 0xeb43da85f3139a) (w 0x25a436a840d05f2 0xbe44c083ac933f 0x1c5c47f4981881a 0x1c5e1bd870b08f2)) (q (w 0x165c3bf84871365 0x188a47fc47711fe 0xdec47f89830236 0x260e35789690daa) (w 0x1a1c22282e712f5 0x11e423f804b0db2 0x16c43f6831f0642 0x14a4370837b1306))))))) (q (q (q (q (q (q (w 0x1b7417c899f0dca 0x173c4b486d505ee 0x1abc47f870e85ef 0x1b541bd82f70da2) (w 0x12ac4f242f792d2 0xac428745cf85f2 0x1abe23b870e8d0f 0x256247fc0c113c1)) (q (w 0xc741dc484d909a 0x30c1e3876e92d3 0x260e1c883ba8edf 0x11424cfc23904b9) (w 0x26362688455131a 0x1c5a4d9c1a1038d 0x14a436a86e5081a 0x3a448d49cd9222))) (q (q (w 0x246c07288369237 0xbdc33283a309aa 0x25b401e811093c3 0x27344da49e581d2) (w 0xbd434d89e50da2 0x278405980c10186 0x211436c82f709c2 0x20da17ac4e3090e)) (q (w 0x26d608787810076 0xbda49ac0c11269 0xb3430349cd81ca 0x278617b86dd0cca) (w 0x24fc4f081f108a9 0x278622289cd0902 0x7c430382a91301 0x24fc22a86d50da2)))) (q (q (q (w 0x1b741ea83cd0902 0x111417b89cd05ea 0x11824c0c9e10dca 0x1b943bf874b0316) (w 0x1c5c3ee840d0b2e 0xf3436a86d108f2 0x27344c086d907aa 0xbd617b82f905ea)) (q (w 0x138236cc52909c1 0x11c47f471787a6 0x23fe26a825a8fbb 0x9724c0c3f3073d) (w 0x30c12549cd8342 0xec01e892493c3 0x1a76185869c924b 0xf4c08680c312f5))) (q (q (w 0x279610782de92f7 0xd3c1b583eb1315 0xe2c1dd83bd0742 0x262e4bd86e1078e) (w 0x13543b981570c81 0x248435f89110daa 0x19064bd86e107a6 0x16c42e684611355)) (q (w 0x62c1e982f90266 0xef43ee898a85f3 0x1b5417c86d10716 0xf4c36c86e51222) (w 0x97217cc97b0dc2 0xbe617b82f90c82 0x1a7417c84770235 0xbd617a82f70cca))))) (q (q (q (q (w 0xbe60bf80b10495 0x11522d8c17f0865 0xb3c44f4641873a 0xfdc039812c8d3b) (w 0x1b960ff84bc8da3 0x1d9a3acc21f0eb1 0x13723eec2b5056e 0xc40c4489f879e)) (q (w 0x262e222874e92f7 0x92a081c1030649 0x18924d5c2310192 0x18bc004800f0026) (w 0x486135812093cf 0x9524f4c2cd0fed 0x27b638d89eb81aa 0x7d44f7c26303c5))) (q (q (w 0x24024f8c5050a02 0x4840a149018722 0x262e241898a8243 0x159406c88b502e9) (w 0x5d62bb81cf0a8a 0x159610583730975 0x228a45ac40d075d 0xc4410d84610b66)) (q (w 0x59423b84810ce2 0x27ce1e6866909be 0x1c9c496878b11e5 0x6d2393c3cd01ce) (w 0x17ec329856f043a 0x95c03080650b0a 0x44c32d85a90096 0x59407280dd01c6)))) (q (q (q (w 0xf4c08680cf02c6 0x23ce26c8656836b 0x16a24fac4870ca5 0x27de02f80650da6) (w 0x1c724fcc58b05bd 0x44a4fdc5510bea 0x28c0da49fd87aa 0x27fe2558670836b)) (q (w 0x28060c182cb03c5 0x280e31a814f0cbd 0x16a2502c0ef0b51 0x53c31a80f5018a) (w 0x32c2d44a07812a 0x282e2d9845e9413 0x194c23d821b0636 0x19f40b284ab0b62))) (q (q (w 0xf3c42245b18a5e 0x16c62d88671141b 0x19c4188874908c1 0x1ee423b86690902) (w 0x16c60b285b109be 0x19b23a4c4810ce1 0x281c2d88a0f82ba 0x61c50245b1819e)) (q (w 0x2822219c4330086 0x11a40218433012a 0x197c118867502c2 0xa1c50144338b62) (w 0x21ac33a81610546 0x58450044698866 0x8c423482470cea 0x10ce219870d10d6)))))) (q (q (q (q (q (w 0x11a60b2831108c1 0x1d263bf85b18e92 0x2806219888b0c2d 0x17c428782a90511) (w 0x594255845f0b9a 0x280e1e988548513 0x185c11884770511 0x280433e86710866)) (q (w 0xa2621986170236 0x10cc500c11b0c2d 0x117a144c2890902 0x113442a44338956) (w 0x5944624a0593c2 0x32c3734a0782c6 0x282610e88a28dcf 0x1432419c1a51065))) (q (q (w 0x173422f4a11881a 0x13541254a138b0a 0x95c06a8668942b 0x265e2998996942f) (w 0x285a50cc53309bd 0x6e42b4871b0f72 0x196c0b1816500b2 0x14cc48886170512)) (q (w 0x1ee650c89f5132e 0xeba4cbc55104ad 0x15bc462454f8a9e 0x59406a82570b0a) (w 0x11dc4e1865302c6 0x2316144865b09be 0x285e107829105e5 0x228c50b821b0cbd)))) (q (q (q (w 0x270c32985850ade 0x138250bc4df08ee 0xa4417649f393e6 0x25c415489f30cbe) (w 0x196c4e18653142e 0x231646286170512 0x12ac15487f70cf9 0x1dfc22f89710952)) (q (w 0x12042b486710e36 0x241430b80591182 0x194c144865b02ca 0x19a426f84771386) (w 0x30c4c248c5918a 0x27ce10782ea930b 0x1e542c285cd0865 0x286e29a88c4942f))) (q (q (w 0x21362a885f51099 0x253250ec5cb08bd 0x59450fc71d0956 0x196c42689709443) (w 0x19c43dc866d0512 0x196c33e82b11442 0x2314294865f0512 0x35430b484d9436)) (q (w 0x1abc33483d3116a 0x11dc3dc866d09c6 0x5943ca85870f6a 0x19f442682890cb6) (w 0x231450d865f0a52 0xa6e14d84c68f73 0x143a426c3cd1089 0x5943ca82b10b06))))) (q (q (q (q (w 0x131a462c2890cb6 0x15cc2ef8a1b86f6 0x138a510c21b1146 0x121c3874a23890e) (w 0x1abc5108653144b 0x136c26683ba9443 0x33c21785250a4e 0x1c6c4b882570552)) (q (w 0x194c10d88a30ad2 0x2884254870f144a 0x1abc144865b02ca 0x1abe1e4890c8a4b) (w 0x149635785250cd9 0xf1421a87b911f1 0x27fa4b8c52505b6 0x19b41e484e30902))) (q (q (w 0x149433e88c512e2 0x231629888948a4b 0x2302292c5250cbe 0x19c402c84ab1416) (w 0x59424384810ca6 0x10143ef48c188ee 0x17342d485f1137a 0x281422f8933046a)) (q (w 0x185c25580c310aa 0xe2c24088c10ce2 0x11dc292867d02ca 0x137a292c3c509c6) (w 0x8342fd45a98a6e 0x11a42e885731412 0x121c24086530ce2 0x11dc29b867502c2)))) (q (q (q (w 0x58629286690b52 0xf5448687950cf9 0x197c144865b02ca 0x1fd430b416182c2) (w 0xa2432d816502c2 0x16c20b0c5250cd2 0xf3c27145a988ee 0x5842c285cd0b52)) (q (w 0x16c20b0c5250cd2 0x16a623b85850b9a 0x185c06783d30221 0x196c0b2825701aa) (w 0x16c629286690512 0x6e42e8c7490ad1 0x5942d485b10096 0x11dc292866902c6))) (q (q (w 0x58450745a993ea 0x17ee4be86708b63 0x17342fa84690a1a 0x11a620685850aa2) (w 0x17ee28687df0bf5 0x14c433e846904ad 0x584336816509be 0x196c292866901aa)) (q (w 0x185c2d8865f0512 0x10ca234c5a90236 0x265c2fa443382ca 0xf4c30b80d50bf6) (w 0xa2432d816509c6 0x1494334840d0b52 0x27da0b0c1610cda 0x138c17386170216))))))))) (q (q (q (q (q (q (q (q (w 0x194c33885b1088a 0x1ee433a847f08f2 0x19f44d1865f08d2 0x23cc085c5a902c2) (w 0x5961b687e482c3 0x121c4d1428988de 0x58450c867885cf 0x5843f5867888d3)) (q (w 0x14940ae865e8a4b 0x17ea234c4690cda 0x25e445a45258e52 0x228c29285688b53) (w 0x2802292c6530436 0x16c6243846988d2 0x19f432f840d0a4a 0xf4c33686d91242))) (q (q (w 0x11dc0b086791222 0x1744503452588d2 0x11a423b85b10ca6 0x110a234c5250c2e) (w 0x8dc139444386ca 0x1496181893e84e7 0x10ca0b0c1610cf1 0x19c433e8a070b66)) (q (w 0x136433c84810db2 0x19a41e2870f08ee 0x10ce085865708d2 0x10ce21985b10ca5) (w 0x15bc2bf81b50481 0x197c10d827b1146 0x18d424386531242 0x42c32b81630ee6)))) (q (q (q (w 0x11a433483c50716 0x58423b84330c2e 0x42e21986170236 0x27420b0c2f50c45) (w 0xe2c4ce416386b2 0xbd62968994836b 0x22c2219c00b1251 0x30c41c446989ce)) (q (w 0x14fe245853e8b63 0xbe21aec41306b9 0x14a423442f9846a 0xd761bb835c8827) (w 0x142446484cd1271 0x32414e83ff0a0a 0x16ce02c87ae88d3 0xec22e8c0b90da5))) (q (q (w 0x70a068c31101a2 0xc4422e45fb890e 0x185e06a810688bb 0x188e02f819f038d) (w 0x18d607580e10bc1 0x95a1d8c3110761 0x2fc48f465381ae 0x115c0b180328caf)) (q (w 0x93c42c82910616 0x5f6061806502fa 0xce417d84030749 0x12d4239465b865a) (w 0x19a628b84d68cbf 0x1d640f1819b0381 0x234432d833b00be 0x92c0b584d5046a))))) (q (q (q (q (w 0xa44140828f02fe 0x5f40618985051a 0x4c2fe417d87a6 0x706307800f0012) (w 0x1ea2146c443087d 0x236416f44438a52 0x7cc4f7465b8562 0x50c096812f040e)) (q (w 0x205c28941f3828a 0x19b6208850c840f 0x19c61c283830011 0xe92295c52b117d) (w 0x42c41a467589a2 0x14ee085853a8cf3 0x151a000c10b0001 0x42c2a045478216))) (q (q (w 0x151608585448a83 0x15e22bbc10b0aed 0x42c0e745798216 0x19f60858766839f) (w 0x1f72069c10b01a5 0x42c0ba46d38216 0xf141e986268217 0x15142b3819682eb)) (q (w 0x159e2b1825c832f 0x11140d0848308dd 0x2400786628e93 0x279a3b3c6f70026) (w 0x279a1f7c40107de 0x247444b83d906e2 0x22f43a083550a5a 0x1dfc22f452d8522)))) (q (q (q (w 0x14b417a82bc88bf 0x70a17ac6190c5e 0x4d2296c1c9004a 0x1f3a0fbc1f703ea) (w 0x61422c474182d2 0x600080da830b 0x36e20584070b49 0x6f2203c2e51051)) (q (w 0xf43f2440b8f86 0x25dc26a88548f5f 0x1ee606189310492 0x1244237804708d9) (w 0x44431747cf8926 0x1fd616487068fbb 0x44a40bc311130e 0x169a41ac111012a))) (q (q (w 0x138241cc0df01d2 0x64412948a385ca 0x1d9c40b86ec9163 0xcdc19883d5079a) (w 0x1bfc40bc2a90676 0x270a451c8a3080e 0x1d6c18d48bd85ca 0x1ae23adc2a90322)) (q (w 0x22f4348875b0582 0x101c37f88a313ce 0xcec19b8331041e 0x20e411e84d6880f) (w 0x44406180c10732 0x136c3178113106a 0x12c22984570636 0x12540db81bb02de)))))) (q (q (q (q (q (w 0x11ec249848f03c2 0x3e446941e18d22 0xdec255881b081a 0x14dc29887670e0e) (w 0xcec19b8331041e 0x1ae412f869108f6 0x83c0f0818b0322 0x286a3adc691080e)) (q (w 0x14c43b387070956 0x1d6c2b985df0a6e 0xcec19b8331041e 0x25a23adc69108f6) (w 0x206a41ac9bd0716 0x2254376840d06f6 0x126c33e4839841e 0x1a4423d88388cfb))) (q (q (w 0x1bda41cc4ab0eb6 0x1d6c41c88a3903e 0x20e429087069073 0x101c24884950eb6) (w 0x20e629885208eb7 0x96a45ec1af04b1 0x22f2460c25912a2 0x20e245ec8770462)) (q (w 0x101e2038491092a 0xc0c3768311063d 0x123c24384510e1e 0x131c2ec87a50926) (w 0x83c255847906fe 0xcec19b822b0382 0x101c383875b0662 0x70424086fe8383)))) (q (q (q (w 0x14dc1e484e48677 0x1f3c49e87e50dee 0xcdc248833b08da 0x7060e086ff0926) (w 0x114219dc0530375 0xeba203c45312f6 0x10c41e475b81ae 0x124c247829e8f9f)) (q (w 0xfcc1c5802e853f 0x1e063c083ba907b 0x18ba464c0e504bd 0x1b2c08d88d982ba) (w 0x247607c825e91e7 0xf3c37b83d311b1 0x236627181c10d96 0x91c12580bb0549))) (q (q (w 0x247e38786ec854b 0x114a494c1910f29 0x169a49cc493091e 0x121c1164951815e) (w 0x23640e081dd03ae 0x75e0ae87dc8383 0x24223eec0590379 0x11c4b648d98552)) (q (w 0xc72484c1af035a 0xf144844047808e 0x1c6c10d89f89213 0x1a9e26c86a692d3) (w 0x124424a84230a3d 0x25c608d862e8a3f 0xc4423c81030765 0x17bc2d787a506f6))))) (q (q (q (q (w 0x1c1c20684ab1422 0x24f437f89710a62 0x14dc37b84930922 0x1172081c91f09be) (w 0x40c479491f8efe 0x23ce26f85330dee 0xc4402c840b1195 0x18bc38786ed06f6)) (q (w 0x40c365821b0236 0x24e4348816f08f6 0x124448186ff053e 0x137c29786f70926) (w 0xa7e47987050d4e 0x40c26f83cf0a71 0x40e271829f11e6 0x125438387f51071))) (q (q (w 0x1f4c317429f8922 0x17bc17887a5102e 0xc4414f84ab1422 0x1bfc24386910382) (w 0xa7e08184e10902 0x138414f83c50dd9 0x16bc385429f9146 0x102e2068a110bde)) (q (w 0x644231888f04ad 0x1ae4160891c8feb 0x17bc2a885cb0fea 0x20d420287df0bea) (w 0xcdc0ee838b1212 0x1bb426d84870d22 0x14dc37b84ab0816 0x1bfc14f85310e0e)))) (q (q (q (w 0xa7e08184770902 0xdec40bc40d086d 0x1d863b0845c9073 0xe7c1d180bd0805) (w 0x40c2438690911f 0x228e05e810c8d23 0x23ce14f815d0d95 0x33c02583d303ad)) (q (w 0xc440c887190f8e 0x1bfc33b87270dda 0x23cc31781030902 0x1b2c0af860f0d22) (w 0x1f3c0d741d7853e 0x394290874b09b6 0x774248849505aa 0x1c6634881b30206))) (q (q (w 0x23c26d813f0221 0x101402587a10a4e 0x124424a81d70f8e 0x10d419883870382) (w 0x1bb4188850b066e 0x19dc0af860f0e4e 0x1b2c38c86b90322 0x1a44479862f053e)) (q (w 0x4fe08184810dfe 0x24b4086878b12a1 0x23cc31783cd01ce 0x55c326815f0c1e) (w 0x175a0e0c29f0d96 0x12ac50d81d79246 0x40c23b84810dfe 0xa7c36586910436))))))) (q (q (q (q (q (q (w 0x1c1c0e086ed081a 0x14bc28f413f827e 0x35435887528383 0x3e43c043318562) (w 0xc8c18886ed083e 0x5bc35c84570606 0xc6c0de818b0322 0x17d42f785730f4a)) (q (w 0x123e02c8493091e 0x40c24088bd0d4d 0x1ae40ee86910366 0x123c38e82a90562) (w 0x86c23b890b0e0a 0x1b2c0e087070d22 0x1bfc09f86f7053e 0x1f7a247c1030902))) (q (q (w 0xf3c24744918f3e 0x1bda247c13f0dee 0x12420e0c13f0382 0x267c2d344918622) (w 0x20bc307892d035e 0x394088878b0096 0x77418886790d72 0x1bfc0d986dd0912)) (q (w 0x6cc0c881e083bb 0x1e2c49285a683c3 0x1ae407684330222 0x1f7c2fa857303c2) (w 0x1a4414f86cb0436 0x138408184810dfe 0x1bdc247862f07aa 0x7860e08707027e)))) (q (q (q (w 0xcdc0f084051069 0x18bc1ea81030902 0x78609f86f7091e 0x1c140f081dd0dd9) (w 0xa7c365821b1216 0x123c31783d50d22 0x704383813f0dee 0x22c2081c1030902)) (q (w 0x1d5416f413f93f6 0x10341da41c18e3a 0x151c2ca830483bb 0x8e4077880483c3) (w 0x164193429f871e 0xed610d82de866f 0x1f7a244c4b1039d 0x31c2d6448f8e52))) (q (q (w 0x97c0c584628927 0x147e06c8540892b 0xd6e1af835b098d 0x6f21afc4230a55) (w 0xbd4319405380a6 0x264217ac61d0c62 0x6a4238452b89ce 0xafc0b481e28b2b)) (q (w 0x40c12d825d0572 0x6400d81bc8b4f 0x5c413c82408037 0x6360b8818c8c1f) (w 0x73a024c0790091 0x9620e7c2170422 0x118a108c16b02d2 0x128c0c4462f8322))))) (q (q (q (q (w 0xaf608182bc8c9b 0xaea0f1c10303c5 0x40c2b642bb8206 0x181e08186068adb) (w 0x1f222f4c1030bd1 0x40c14546778206 0xa1e08182868517 0xa8a348c1030f61)) (q (w 0x40c41642a38206 0x1ae608188408d4f 0xb32137c10304dd 0x40c42542cd8206) (w 0x1b76081887a8d97 0x223208ec1030239 0x40c16946ed8206 0x1b5e08186d685a7))) (q (q (w 0xb82004c1030011 0x40c3b842e18206 0x1bfe081889a8def 0x4a007c103001d) (w 0x40c47b40138206 0x836081820c8e0b 0xb1a383c103129d 0x40c4b042c78206)) (q (w 0x1c9e08189548e33 0x27c23a5c10312b9 0x40c4f447538206 0x1d6608187588eab) (w 0x7ca338c1030ce1 0x40c3a041f38206 0x58404980008207 0x1d0606e85c48003)))) (q (q (q (w 0xec23b8c8471181 0x24333479f819e 0xabe15785768f43 0x17123d8c84f0bd9) (w 0xa3c32847c98026 0x4c00787a0900b 0x5ac0b3824a8f43 0x340b487b0905b)) (q (w 0x1ec6008816b000e 0x210615d875905d1 0x212e00480130b55 0x522427c2d703c5) (w 0x20607180810242 0x274a019c06f0065 0x3c3e441218906 0x9e42bb47c98012))) (q (q (w 0x5fc3e6427984ee 0x4860bf81208aef 0x78a3d8c7b1058d 0x4d40978071022e) (w 0xb2c0f1487b8516 0xbd4310488d85a2 0x4c007801485eb 0x7b4284489b8012)) (q (w 0x7ce08a81f2917b 0x185405a80c50c49 0x10a4218876691e7 0x242611c89cc91ef) (w 0x78a425c00f1095 0x45c42042b98572 0x199a485c12f1083 0x8ac03b491d812a)))))) (q (q (q (q (q (w 0x242c09582e906ae 0x7ca03bc8410576 0xafc15c41f381ba 0x3bc07a86628573) (w 0x7ce00881f286af 0x21064c587110e91 0x1f2e44687cb03c5 0x131224ac2a90929)) (q (w 0xa2423844b18962 0x11ba485c4850513 0x3bc00a49398e22 0x37c48885c4929f) (w 0x2074231495181d2 0x18de31b866092ab 0x72239fc5290e7d 0x824388495d8f5e))) (q (q (w 0x97c24285630e9e 0x137a4b0c25d09a6 0x25f43514971890a 0x1fc24bcc7df0a1a) (w 0x1ef434e497d82f6 0x15344b9469d83c6 0xd7418789668a9b 0x261e25181e2930b)) (q (w 0x240a4c8c0dd0bd9 0x129a4cac485096a 0x11544cbc45306a2 0x2ec143824e933b) (w 0x67411081c2933f 0xec43ce871c93a3 0x8cc0bb81e28763 0xa1c3cec249049e)))) (q (q (q (w 0x198c01a854493a7 0x1b1c298870293d3 0x27c6186897293df 0x199a33ec4990cf9) (w 0x214c48549f581ba 0xfa41fb801293ef 0x258e164896293f3 0x12c225cc4b90a4d)) (q (w 0x38c3a044b18426 0x27ee0d0890a8e83 0x27fe4c58045088a 0x17824c8c0e31321) (w 0x158a500c0e301ba 0x6844e6825f0a36 0x209e41382fc8a37 0x6c228dc4850a35))) (q (q (w 0x6c60e581c703f6 0x281607780f50b89 0x259a503c4831365 0x1c2a4b3c31112ca) (w 0x130a3a1c37b0e86 0x103424849419282 0x282e46f89589413 0x11d2507c423087d)) (q (w 0xaac1574a218fca 0x12d416b87f6855f 0x289e3888958944b 0x1dea514c28b0a09) (w 0x10c43764a2b890e 0x141428183ef0946 0xfbe30c84e70516 0x632376c8df1279))))) (q (q (q (q (w 0x7f437b418d82e6 0x28b641486f291bf 0x11b40c5830d0a79 0xdcc3d14a2f88de) (w 0x2082518c4b706e2 0x824519c20b07b6 0x225a51ac4bd040a 0x1486273852106e2)) (q (w 0x1a8a44bc4810ef5 0x28c451a4a379412 0x28e60b281aa946b 0x12f43f282051041) (w 0x28f62ed8a1a9477 0x208251fca090d8d 0x1bfa520c30d0316 0xb0417082f1050a))) (q (q (w 0x291629a88289487 0x1f2a505c40d1415 0x6945194a4786e2 0x28cc52384bc9467) (w 0x1ccc26f4a33911a 0x292603f81e2948f 0x1936228864d08a9 0x722525c04308e1)) (q (w 0x11ba3acc77d0eb2 0x17d43ef477d896a 0x293e49c8470949b 0x222528c40d0e59) (w 0x3545284a5380fa 0x284e509825694a3 0x842396c0d50e59 0x33c0a542118582)))) (q (q (q (w 0x78c081877c8297 0x9ce13981e28efb 0x254a52ac77b0c65 0x191a4a9c1b7111a) (w 0x79c2294a57829e 0xb3c4274a59880e 0x1e661888798909f 0x1fda376c4cb0dd9)) (q (w 0x1c45294a5b8976 0x294e47e81e3097a 0x261a52ec88d0c0d 0x23dc45f498789d6) (w 0x128c4468272917f 0x100428042738a0e 0x10a442544018942 0x12ac4ac862a8a0f))) (q (q (w 0x132c20348f78952 0x160c49745018a02 0x28d44ac45839162 0xd0e1a1853e925f) (w 0x14fe2828a250515 0xa2c28289870a11 0x28d62908a5a930f 0x11bc23681a90fc9)) (q (w 0x22f43f84a5b897a 0x1d8437e48bd8946 0x20ea246c48d1142 0x1bf61bb835d095e) (w 0x224a3b0c3030c99 0x6400d87c38f86 0x6e29988288033 0x288241dc4b51065)))))))) (q (q (q (q (q (q (q (w 0x1fe041807f0416 0x20f2041c2310dcd 0x3944c846e78786 0x20d61e28834907b) (w 0x1ec234ec2870d39 0x20b44e947b184a2 0x1e76473879c9143 0x17a21afc35f117d)) (q (w 0x2c040482d905a 0x22fe2598a308103 0x1fa33ec48b0cf9 0xddc4c2407f8406) (w 0x3f614e80fc8407 0x32412783ff1275 0x14cc40f493b853a 0x20619a8080930b))) (q (q (w 0x9ca0f9c0af03e5 0x16430b42738516 0x26461ab8a5c8c2f 0x131a4e9ca090c55) (w 0x282434743438686 0xac406a83b09443 0x223443087ca8763 0x118647184608f97)) (q (w 0x6da430c19104a6 0x57430a41b788f6 0x6443e348e382ae 0x1f0e3e181bc9463) (w 0x12e621882d70971 0x111424084b31205 0x644188854c94bb 0x432530c47f14bf)))) (q (q (q (w 0xac42c1479f8f3e 0x64423087948b07 0x22ee45d856888c3 0x96a531c4b70fc9) (w 0xaa42894a6589a6 0x11cc26984a904c2 0xebc18680cf08e2 0x103438a87290266)) (q (w 0x11ce07a85e08267 0x96426982370ef9 0x2102533c1a1059a 0x38c4fa48418412) (w 0x200e1c7880293eb 0x104a534ca190d19 0x191c512835f0516 0x14fa145c5290cde))) (q (q (w 0x23821afc4e70a52 0x1fc451948e1861a 0x33c0c5816f08de 0x15ac083831b037a) (w 0x16424084450ab6 0x128c292455b88fe 0x10141d587cb0646 0x1f0408380cf1176)) (q (w 0x1640de85710abe 0x1fc43db89908757 0xb741d5852582de 0x182c3378481088a) (w 0x1bec0a7864702b2 0xb74292824085bb 0x19bc323855b0ef2 0x11fc24084450d6a))))) (q (q (q (q (w 0xa2c1d4821b029e 0x5740a78a190d6a 0xfec425428b8902 0x57453442dd87d6) (w 0x1a82145c28b0902 0x120450c83ab82ba 0x744519428b8516 0xebc37680cf04e6)) (q (w 0x18641d48633081a 0x120450c862912b2 0x14a41f7452587fe 0x55c30a85251076) (w 0x131c2eb87150e52 0x86c23f837b0952 0x120450c862912b2 0xa2e145861b0c3e))) (q (q (w 0x22a21f7c0b70f55 0x1c452d88fd14b2 0x149622281d10946 0x3d413984b71475) (w 0x14942038a3309ee 0x56c30287f307fe 0x198435688290e76 0x111450c84f30752)) (q (w 0x1fac2408a4712b2 0x263a139c28b0902 0x2914310452587fe 0x9ce14582730ab7) (w 0xe9a145c2b90c0d 0xc2c3db855f805a 0xbbc11186f68ad7 0x139c360872485df)))) (q (q (q (w 0x5ac0b4825c8ae3 0x1bde0d281e28d83 0x1c9603780c70269 0x46409b86710111) (w 0xbb446f82f2826f 0x68428d896085e7 0x27ec022874e8ce3 0x27fc3384779890a)) (q (w 0x9cc3d5c9710752 0x7f60fe81e28f83 0x1ad441dc15d0d59 0x14cc4b847c18f82) (w 0x1f0613987c11153 0x1f0445dc53512e1 0x6043db47c184e6 0xbf43a748df888a))) (q (q (w 0x5e44d949618602 0x3d40778961111a 0x1d264208748931f 0x4da420c14f0c75) (w 0x18c312413780de 0x263c07a80ef0bee 0x1884269825902be 0x22ec33886290ef2)) (q (w 0x68424289711152 0x9cc3e0861f0c32 0x2dc33340638752 0x1f0605b87e284e7) (w 0x143c2548445145d 0xac42a885f5090a 0x1e223f1c0d513b6 0x1041ed478981aa)))))) (q (q (q (q (q (w 0x2084154890b008a 0x153c2a5818b088a 0x1f8c362840d075e 0x22a406a850b0752) (w 0xffc1af404180c6 0x574323866f0df6 0xd7e02088a9029e 0x153e37d896b1341)) (q (w 0x19843f983ff0a7d 0x1cf436286cf09ce 0x13cc02088a906be 0xd7e20687888083) (w 0x22ec020453f8ab2 0x276c154854e8083 0x156438d871513d6 0x574346861701aa))) (q (q (w 0x153e02080630036 0x1fb412b8a410fa5 0x185c2ac855d0e36 0x153c34286c501aa) (w 0x153e02080630036 0x10d430b848114d1 0x1c544f888208f13 0x156438d82570316)) (q (w 0x18c3c4806301aa 0xaa439647898082 0x18e414b83ff05de 0x41c02a81510bfe) (w 0x14fc206865501aa 0x255c2c440558a6a 0x15634680550d2a 0x11fc19180030ec1)))) (q (q (q (w 0x11bc186836d0fca 0x62c22284811042 0x1c6c3f682570a7f 0x185c02c85590aba) (w 0x10406a83a900aa 0x1063c4854f00c6 0x25fa02ac7151169 0x20822a7c2b1081a)) (q (w 0x62c2f785af0ff2 0x153c2fa85510f2a 0x10400d86290c42 0x282c314406380c6) (w 0x14022a7c0410036 0x130c1ef8497117a 0x12a41bd847f1072 0x170c222848112b2))) (q (q (w 0x153c2f885f30bb6 0x18c45d85350c36 0x18e020801b0c52 0x2952280c3ff1451) (w 0x10602080630902 0xcf4007801305f5 0x4ca031c30b060e 0xc0c33a41338342)) (q (w 0x1626022825e8a9f 0x158c07a8a6308e1 0x694424858f09a6 0xd142c883048e5b) (w 0x40402043458a76 0x1d8642086988b23 0x137a085c1710215 0x27fc338c4850ce2))))) (q (q (q (q (w 0x1e262428a190d6a 0xea43c487ab1075 0x1cb443d47899176 0x19bc1d481590c16) (w 0x6c053864707fe 0xebc24084050146 0x14fc18d472d8e2a 0x165c082853f8d1a)) (q (w 0x86c2c8872d0ad2 0x6c35a86c50d1a 0x16463c480410752 0xd12080c10100a9) (w 0x1f4c44988390626 0x16ec2cb805908fe 0x2a40ae86bf0d0a 0x1e240208101014a))) (q (q (w 0xc92080ca450b22 0x12fc2874345928a 0xd14260850e897f 0x1f044f44345897e) (w 0x1bd413a82790e4a 0x196c082834484f3 0x21ec0fc819d04f2 0x2a405181590c16)) (q (w 0x19bc12882f7014a 0x1fb4053864707fe 0x276c2a885f50b0a 0x35445d86c50562) (w 0x15bc3f6853e84f3 0x1644ed821b0b0a 0xbbc01543458d1a 0x19bc09a81f70576)))) (q (q (q (w 0x13341d28647052e 0x1cd414b85250a0a 0x13cc1d483450d8a 0x191c1ff80d50146) (w 0x1040808279014e 0x25140ee402b8036 0x242c2a7832084f3 0x95c0cb80350626)) (q (w 0x67413c85b50aa2 0x1984302887b03f2 0xf7c08287f302ba 0x28c1d4837b1072) (w 0x22ec12882f701aa 0xd7c2dd815b0b2e 0x294054845b0366 0x6340e781bc806b))) (q (q (w 0x16d42a58551056a 0x1f4c18983af0a82 0x165c02c847f031b 0x1b2402a86850ad2) (w 0x94417b80a50152 0xd406a85a9081a 0x15a42cb818c80ab 0x103412882f701aa)) (q (w 0x192c1af805908fe 0x19544c3418d8c72 0x2564031847f096e 0xd7c2cb81051126) (w 0x133427483a50606 0x6341ff82970a0a 0x29405480a70146 0xac02a8535006a))))))) (q (q (q (q (q (q (w 0xcda015c1010082 0xa5c179403588fe 0x21ec16282ee80ab 0x1a643008535052e) (w 0x18ec1ff815d02b6 0x28c00d86a10cb2 0x10400d86a102a2 0x18a015c02b014b)) (q (w 0xbdc0854101871a 0x212443d410584a2 0x1cf402a86ce8217 0x6c37d84f302ba) (w 0x19fc053865107fe 0x1bea015c02b0082 0x225c015405582ba 0xfac1fd87a08057))) (q (q (w 0x29601580a4814f 0x58429d85550159 0x131c24e8488815b 0x16940e783790992) (w 0x18541ef810a831b 0x57c0ab88390bee 0x18843bc85bb09a6 0x121445d86710266)) (q (w 0x6c31486190752 0xecc01b87c68217 0xeba01bc313009a 0x7400c40018002) (w 0xdc000401988fe 0x86c00c840d0e2a 0x175c47b88aa8003 0x156c23f837b0002)))) (q (q (q (w 0x6c314810b0c36 0x10431982510146 0x33c4974001814a 0xea445d86210b52) (w 0x187c00d86290c66 0x24c0ab80ac803b 0x86c2d4801901b2 0x141424086ec8033)) (q (w 0xde29a83ff052e 0x19b428982b50319 0x20e42e085db11ee 0x10343168161024a) (w 0x2ac0b0854108fe 0x3640c78556809b 0x1d6c01b8615009a 0x103438a872906ba))) (q (q (w 0x6c31480190c42 0x125c47b84c2806f 0x20e409286150a4a 0x14d401b85bb0bae) (w 0x186c23f80190c42 0x18a41bd8633003a 0x104000861f0036 0x644b80a50c3a)) (q (w 0x22200cc0df1211 0xd9c007401b80f2 0x15f4120401d8692 0x43402580a3037a) (w 0x120408d40378222 0x1361c683a08083 0xfac049c38d073d 0x2ae1e98920814b))))) (q (q (q (q (w 0xe9a085c38d09ad 0xb5411e41258892 0x3341d24133859e 0x4c004800f05fe) (w 0x6362508063067a 0x63e27382d70ea5 0x25620cbc3fb116d 0xa4412341cf896a)) (q (w 0x15320fcc16702d6 0xfcc4e342478322 0x221c0524279879e 0x275c4c040a589d2) (w 0xb161f98063031a 0x1004007833d05fd 0x26041f78493099a 0xb161f98063058a))) (q (q (w 0x18aa167c4790d8d 0x17da16bc64902a2 0x239c32c42ef82aa 0x63e0c785228627) (w 0xe92190c1570c71 0x3942f443378186 0x8cc38c433d8186 0x5e00b8666868b)) (q (w 0x11ca1a4c0d70a3d 0xc442ba435d81de 0x1126255845c8767 0x247a22ec4050e15) (w 0x7c0f044738956 0xc6c0de83790326 0xe341ee41939196 0x7860fc8658837b)))) (q (q (q (w 0x12c20fcc0cb0c49 0x7360e682130686 0x18e2029c21d00a5 0x113c1264213829e) (w 0x113e49d8a5687bb 0x17e20e2c1ff0389 0x1a0a244c15702be 0x44a24ec6950562)) (q (w 0x146c26f44b18096 0xf143c744bf890a 0x112c3a844c18716 0xb4e26f82d30f9a) (w 0x41a225c8ff0775 0x18c1cf4513819e 0xef228fc38b0a37 0x20c2292c3c501f2))) (q (q (w 0x1a4a29dc21b08f6 0x11fc50d453f89b2 0x152e211874a8a83 0x135a16cc20905b1) (w 0x9622a7c16b02da 0x5a437b45438a86 0x44a23ac44508ea 0xfb40de455580d6)) (q (w 0x18c1f8839e837b 0x156e26a834e8aaf 0x15d60c388590f6d 0xee2194c3e10651) (w 0x127a2bec2fd05fe 0x115224fc5790baa 0x8242b345798902 0x16460e881a50c0e)))))) (q (q (q (q (q (w 0x15022dac27d05bd 0x7022e0c47b126e 0x1944b045d58436 0x640d081c70c46) (w 0x5a40b684708033 0x5ac0e982a48bd3 0x8ba152c1df02ce 0x74c0e181b100ce)) (q (w 0x7640b48167001a 0x8be26c867a8363 0x199a0d8c4870361 0xf3436c82a5045e) (w 0x181e00680070022 0x74c27984811339 0x17b2311c16d02ce 0x3400380110bba))) (q (q (w 0x136415286588bbb 0x28f42c242a589e6 0x190c458821b0956 0x4424388450b56) (w 0x11dc158800d000e 0xf344dd84e30cde 0x20822eec5dd0cfe 0x192e0ec8169144e)) (q (w 0x181c15285dd0cf5 0x3400380110b72 0x17b441e86c0854b 0x177600680070022) (w 0x181e0b3816b13c1 0x1774128845b0361 0x196c09f85aa8cb7 0x342dc85dd0562)))) (q (q (q (w 0x110a09fc011000e 0x12a42da867b08ba 0x1ed42c5831108c6 0x16142c3871b0b9a) (w 0x1784152866b1162 0x6443038667027e 0x442dc821b08f6 0x28d2152c00d000e)) (q (w 0xaa411784438a52 0x178422d81d9054a 0x18643038667027e 0xa9600680070022) (w 0x94415281b10ca9 0x17b20d8c61908b6 0x4fc2f081b11112 0x44003800d02d6))) (q (q (w 0x1d1449c413f8c32 0x19ec1e984811042 0x5a409f86730c46 0x4fe30c81d902da) (w 0xa220d8c38b0a9d 0xa260b68169001a 0x10520d8c4e70361 0x278432c42a58b46)) (q (w 0x11761c58926882b 0x442f2872b078e 0x116c30c800d000e 0x16d624386548b47) (w 0x261433f8a090cdd 0x136433d83d30db2 0x14f22d1c5a30c32 0x259229ec1910622))))) (q (q (q (q (w 0x1776394871d11b2 0x59c0b585a30829 0x18bc2da44158c32 0x9f418945a388ee) (w 0x59c40845b584ea 0x181e22984a702da 0x188e16d815d027d 0x5ac49e86690f75)) (q (w 0x17a4388838b02da 0x5ae0ec816d127a 0x115a2f4c4810511 0x8442f6465b9172) (w 0x198400680070022 0x29743f242118c46 0x5a4006864b1042 0x195411585fa8cd3))) (q (q (w 0xc440ad82470bfa 0x19a43218479082a 0x59c00680070022 0x844311866102d2) (w 0x74c30345fb8752 0x19a2303c16d02ce 0x16420a46698752 0xc0c32185ab1126)) (q (w 0x115c23b8481090e 0x1e9427a84970c0e 0x10dc2de85bf0bce 0xc4c33d827507ca) (w 0x4432c81e10c6e 0x5b40b3800d000e 0x59e311866106f6 0xa9c06684f911c9)))) (q (q (q (w 0x77c003801103a6 0x74c14b822e83a7 0x3fc11f838b0a9e 0xc6c29889f283a7) (w 0x22c40c8867f0552 0x121c32185ab0fbe 0x1c00886070902 0xaa422141e1801a)) (q (w 0x190c24788b10cfe 0x443e9830d1042 0x7640b4800d000e 0xa9c4e18654854f) (w 0x1e940e981e10a6a 0x16fc2a885730e52 0xdec21b85c70b76 0x179410886230cc2))) (q (q (w 0x3400880070bf6 0x1d7c32141d382ce 0x142433f864b092e 0x1c00885350e6e) (w 0x1ca40f042a7801a 0x167c2cb85510ae6 0x1641cf83031126 0x121c2d583c50716)) (q (w 0x19841bd82a70c0e 0x17ec2f282110c46 0xf7c0068011000e 0x8be117816683c3) (w 0x8bc14b80cd11c9 0x188c33083df03c2 0x4400385fb0bca 0x3fc0b3823f001a)))))))))) (q (q (q (q (w 0x2114339416783a6 0x74e30c8415079a 0x11dc23c816b0ce5 0x17ec2f281d302ce) (w 0x59e0068011000e 0xf141dc846511b5 0x17941c5800d0a62 0x198400680070022)) (q (w 0x181c0b384050c46 0x16ac52f841482d7 0x5ac24084870c86 0x84400680070022) (w 0x13c20b5c60708ee 0x77c41a854f066a 0x179432581d38716 0x440b5867f081a))) (q (q (w 0x59c202800d000e 0x168c2ce87d282d7 0xee4243830d0b56 0x12ac1e285350f76) (w 0xe2c3258643082a 0x4433f840d0bca 0x188c330800d000e 0x5ac0b384050422)) (q (w 0x19a4164844282cf 0x6c60ec81b10cd6 0x59a0f0c2b50a1d 0x188c330816b0362) (w 0x5ae1fa83a682cf 0x77c0e9841709e1 0x207a0d8c38b0a9e 0x59c33781d38a6e)))) (q (q (w 0x11bc4d3871083bf 0x5a41e484811042 0x59c33781d902da 0x13b447841698bd2) (w 0x766297881e82db 0x14ea108c1670cde 0x1bf4117c4110cfa 0xc4424882ad0566)) (q (w 0x19fc33584ab0382 0x86c2da82110362 0x181c23b84870b56 0x59c33786650cf6) (w 0x5a432181df0b72 0x261400680070022 0x3c1670cde 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139537711398584407),(3,163),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,810728206268530693),(12,70126220757662197494333593),(13,936828446482432135),(14,1076480171736342663),(16,936845489248256133),(21,76473081297118850762317849),(23,120960776290437),(25,59243416400319521383055493),(26,1477224662806372377),(27,4381379329379337566497768969936932),(31,792725353370058887),(32,1892505),(35,126457663250599),(36,7305658333200229924999),(38,120960977666196),(41,10920940888539705581585),(42,1144037459110666265),(49,14631420101),(54,756695457309204614),(59,477901681024119832446363664516),(63,1040455773099253903),(64,999912927199961223),(65,100617462030469),(73,120960977666244),(76,127006949040225),(79,100067639189659),(80,118209647976595),(82,9445872504552885543128),(83,1139532215585505332),(85,16980123801),(86,1033125766064871882756),(104,1540287703248216083),(105,56826646987983072070380302455355416580),(109,119687567288493311217205314),(126,139100368904339),(128,14161658053),(129,1040433780048076967),(130,421967749017621098016838501415330152333316),(133,137454121869490),(141,1900697),(142,1139514621721690274),(144,127006747828393),(146,1067481219557163156),(148,66800826171962781559038094),(153,1148522920420991122),(155,68007870329103000978653317),(159,12886237208),(165,999903581216817175),(176,548888),(177,16913375373),(178,131406002446470),(181,1013428676568785044),(182,9445881510103007060174),(186,14563328024),(190,1008912431551160473),(194,1062977068563013765),(196,810742502202318980),(198,626469296850763876290306211992),(199,77380661434362018630697122),(201,3657725124163509793078142807580692743651999752),(202,1396172513696210991),(203,9372085521660843245694),(213,70126220951332925597876358),(214,1035927981531660455),(215,1035923583082487942),(218,14899929238),(219,10920936388788704559140),(222,17114554525),(223,3449129),(224,4685936901222134415408),(226,72241877799447149084442760),(230,61147063979168172955860810734529683503),(231,140203236122721),(233,1843393),(235,202866808307799),(236,2089185),(238,103367843486942513972305945),(240,1720444884026351671),(241,102266259734690),(247,8117414164280978415764),(249,999920074092650643),(251,1067474069576982676),(252,6678405983749633261592),(254,860289795288826018),(257,572014333119815688),(259,38387453524886736060530736),(262,1153027619626958993),(265,756690503667613721),(279,11602063192630307259891086548206671148715201642537),(286,837769598330101906),(289,1071984270166999166),(291,31435871731111196889522201),(307,9298023808193998979227),(311,105015844151461),(312,124258908332187),(313,6641535013599545688116),(316,140754468741268),(323,851279847053607069),(324,127558852722851),(325,8523265057398753345686),(326,1153045214430691535),(332,100617462063261),(333,1337629569448542256),(335,12282208403),(337,869298644079460514),(338,262472306053458114634320543810),(343,14905446628856175190060),(348,869299743725289634),(349,106115691282594),(350,1148524020670759074),(354,633901772974222062692798464152),(355,1148557006153900194),(358,1148522920622260386),(359,126456722956352),(361,9445881522744773222562),(363,1035913686403563617),(364,9372022455321329352886),(366,1139532215585407016),(368,9445602263833748193425),(371,17114341545),(375,684626314707312664),(377,9445872497404247769250),(378,5608377720134768689176),(379,1491011),(380,99517144965267),(381,887298196832829572),(382,896305396087570564),(383,950348591616016516),(384,124804368744580),(386,178125984538628),(397,1333091880732508185),(398,126457663250566),(400,756690505815302184),(404,1010196854899879905402200621122),(406,923326993851793540),(408,4685896380920317272089),(409,932334193106534532),(411,990907379897245849),(412,986377388634980484),(413,89464347790445215167488017),(414,100617461973145),(417,61147003097276738669403987538306531372),(418,58337681405930115070967953),(420,14647106643980540108804),(423,118761350340756),(427,1008906931979452512),(429,1657381843852976176),(430,1144014920800567422),(431,15237582615368918556697),(432,1724939137671037008),(433,123159329734855),(469,1008905276939993113),(472,4685936913316963606553),(473,99135754595085518851350553),(474,1441187619047702569),(493,76775054650753708889129102),(494,8744644003431160627348),(503,139102717714579),(512,1153060609606656157),(515,8707908162161353261224),(517,572017632728588375),(521,140204712763580),(537,1035946675980648595),(545,1148557008636985518),(548,1612358492567167063),(549,8191327264456805114006),(551,9335061407125809405977),(558,1035946675980648582),(559,1860047126223708198),(560,38387232159441056772317225),(564,140754468380829),(565,8560081976655388745861),(569,1860056472072544343),(570,8781690619463804051628),(580,85771571437633),(582,1035886745147334704),(583,227057674805342),(584,69825901346903),(585,120960775856261),(586,886420382019098321365909422143),(590,9371765736939972976680),(591,37480722275684918933962796),(595,138554371571884),(600,118757524668425),(604,140204511453359),(605,131407076245678),(606,139654017433774),(607,1148544910854791318),(608,14429618309),(632,1144052860663316666),(640,9445872513895646904477),(643,9408843893572164190248),(649,1261090910469521416),(650,572013783833829438),(652,1157563659545428159),(653,990911779286171854),(655,990911779286212814),(656,1153061709319626942),(658,118211594469559),(661,1148557007965921437),(662,1044931881915957381),(670,463918594066292758),(671,138549739823144),(672,1657385142521823273),(673,77378373754336014643904687),(674,1823994134176776196),(675,1842008532686258180),(676,1134992872366907445),(677,9445881507352281366685),(678,31435871731111196889497625),(680,3547447),(681,15571017881),(682,65288193054330858356392068),(683,8302016736649415344333),(685,118761014583444),(687,990910678431998085),(688,3547417),(689,1071984270166614182),(690,16040902799),(691,8781695141205171814550),(693,1044959373129613445),(694,1135034664614461573),(695,3481897),(696,1153061709319733421),(697,3547433),(698,127555496738949),(699,103366375415977),(700,127008761217188),(702,67103352950414751847989380),(704,11474343210751126437896),(705,4685936917165254303785),(708,896320791733649543),(710,3547457),(711,122058073038998),(712,1044962119425319062),(713,3252549),(714,8560329705973257527431),(716,3023177),(717,864790091011620889),(718,2941257),(720,32039854985043497856811012),(722,14610298737421724516418),(723,869295345343234198),(724,4685909891719199383574),(725,756685010740740136),(726,120960775782533),(727,3449175),(728,66498889887485050399801476),(729,83572547723273),(731,76169411045732989051043988),(732,864771401797632064),(736,33249260505569136455524390),(737,3514721),(738,1134987379439861884),(740,1049457474527338644),(741,3449191),(742,3481959),(743,69825901232195),(744,12148088979),(745,106115154460822),(746,4685936901222134415401),(749,3481969),(750,124828343131208804029096006),(752,1143994578694602878),(753,1139534415280095380),(754,963850593599782998),(757,9371909852130196578344),(758,819735405523927094),(766,657604719426961424),(775,11363487112520941248532),(779,10330568524684251570196),(786,684627416702812184),(791,108202919607636518030991401),(794,9371914347487110922366),(800,1044959372927860885),(801,1035908187637710950),(806,76473118397796776538341508),(809,1396163716931960851),(811,972877035583185029),(813,111229514215662895091220560),(815,9408884439712303276198),(817,1008886589873487968),(819,810728206269186100),(822,1720444884026613847),(824,127005875314838),(826,124809335308436),(827,1153027619291414685),(828,21104029996760417319555382555177254953),(830,37782953658532082238308398),(835,1720444884026400823),(836,59378191638545),(840,1135034664614461636),(846,9408654724793481052317),(851,869298643609600157),(855,17114603735),(856,210560637919254),(860,9445602261084499361949),(864,12282257558),(869,1153027620096721041),(872,8301958157414907936913),(873,2576128490155799620174094440783916),(875,9408663734191759048854),(876,17114833112),(877,756688860038086696),(878,1139516821281816738),(879,1035926876180766772),(881,1035926878865449012),(882,139654017433777),(883,139103322169477),(894,572014333119815728),(895,869296994543485073),(898,815249400767201437),(899,9408979009256157520034),(902,104465887043734),(903,1900759),(904,139654017376430),(905,9408812373322977894598),(906,3383639),(907,2097305),(908,7121298999747663904913),(909,3383607),(910,210015244574782),(911,1013432525396541492),(912,138003475005588),(913,9445872506202152960148),(914,990895282651799685),(915,1153027618351849617),(916,3383679),(917,84122774044758),(919,140204713017564),(920,8707854093673433104436),(921,141304223498304),(922,141295566454848),(924,990910679371653273),(925,141304357945408),(926,141295700901952),(927,140204712886460),(928,1134991228871409788),(929,463924094242095191),(930,140204712984792),(931,7969961812728524816436),(932,1144041311764406441),(934,140200014921878),(935,8560329705973257527465),(936,140204713017532),(938,77380661434355418943291554),(939,84122639171612),(940,8560158547195238596744),(942,756688860037414952),(944,864790094971043865),(945,1134991228737126452),(946,1143998427991883828),(947,1008926177124515936),(948,810733703222796349),(949,12617949331),(950,138550679355445),(951,120960708944025),(952,77379738826909367544463528),(953,1139529467074683033),(954,103366375415956),(955,9371635123209427206198),(956,8523413693229625057431),(957,17114833128),(958,631419546256495266526410383522),(959,3383655),(960,8191327264456335212694),(961,9335052421375286984858),(962,1153061707440652496),(963,8560329678483520290951),(965,118757524684933),(966,7084401004151520624668),(967,118761349873797),(968,1044959373397991630),(969,138548666081304),(970,1396185707835744294),(971,1139538264241840292),(972,38387195238940657437827113),(973,106115020243117),(974,846776247426293908),(975,12618545808059417813079),(976,981897982156111924),(977,76774980764688875326193806),(978,3449161),(979,2892105),(980,1153061709319880926),(982,864783493941755929),(983,117661570228361),(984,140204712665271),(985,1724931989905834064),(986,3514711),(987,127558516768901),(988,118759873749145),(989,17181769943),(990,1148555905367113890),(991,99517748904069),(992,120958896808083),(993,31435650284601823887392776),(994,31435023104310517017395208),(995,3578983638010448625672),(996,1135026966690889852),(997,67102135271651103778979985),(998,103366375415972),(999,118758464233607),(1000,1477234008789426184),(1001,1477234008789426201),(1002,869299194304995473),(1003,7674638263315883761806),(1004,103366375415981),(1005,17181769881),(1006,10920940892388331913241),(1007,210015244574814),(1008,950367834143244420),(1010,117661570228358),(1011,103366375415941),(1012,99517749108884),(1013,16980443329),(1014,3481929),(1015,2695449),(1016,1139538264241578148),(1017,105563586043929),(1018,59489240893207201812493318768545947689),(1019,1153061709319880894),(1021,123709958054038),(1022,137454121574547),(1023,138551350526005),(1024,141295700410421),(1025,801727055402270867),(1026,9371815288088531288092),(1027,100615851262099),(1028,139654889193525),(1029,1157564757311471669),(1030,1157564750667448373),(1031,1044959372122824868),(1033,1337626268631859208),(1034,13614165527149926465544),(1035,12987079838376689066064),(1036,118761685811348),(1037,4685968447862150398000),(1038,3137895),(1039,2097377),(1040,15503769766),(1041,15101255873),(1042,8302007728900404797638),(1043,7342628397935618048132),(1044,2097383),(1045,15503990977),(1046,100617461874836),(1047,4685936913315822444552),(1049,1071984270166646959),(1050,126458737123534),(1051,69521019978091384634785926),(1052,1585336894333091927),(1054,84122774044726),(1055,972877037260972165),(1056,810733699196157977),(1057,70427898931847431449682068),(1058,1892568),(1059,1153027619761307823),(1061,981897982156013608),(1062,15503909017),(1063,140200551743650),(1064,103366240837765),(1065,1044962122310688903),(1066,972892981387763865),(1067,124807187701924),(1068,124806717800596),(1069,9445881521095975510191),(1070,1040432131183132807),(1071,13208364209916567281702),(1072,3837386676580274069545),(1073,936845489248206983),(1074,9298023808193663434908),(1075,1153061709118161007),(1076,131403921899695),(1077,100617462079638),(1078,32644834489234025563234321),(1079,13577375654783514107952),(1080,1076465875937460389),(1081,684626311486185496),(1082,15101264065),(1083,104465887043719),(1084,1049459673953247380),(1086,1153060608666992797),(1087,1153061708312854707),(1088,972892978166177925),(1089,864770297587703849),(1090,118759537975444),(1093,140200014946457),(1094,105015642783906),(1095,623989487689483386902231416985),(1096,103366241173637),(1097,1477237858892283912),(1098,2097367),(1099,17114833127),(1100,1657456061760471088),(1101,981897982155915292),(1102,1130522268155822230),(1103,17181769953),(1104,815247201408360596),(1105,118757793144982),(1106,118210453495989),(1107,106115690905654),(1109,13577299091389214629929),(1110,990910679371653277),(1111,1139529467074879645),(1112,1396172513494884393),(1113,981897982156210240),(1115,1144034165945630846),(1117,139103724642473),(1119,8818584112559428124822),(1120,8486358058452854882472),(1121,869298644079050780),(1122,17114521793),(1123,1139516820879220900),(1124,104465886920857),(1125,12101532530699875459097),(1126,108312969494662),(1127,9297974246605583335548),(1128,76170591758970140002320532),(1129,981902380337037398),(1130,31435650401719606072344584),(1131,10921224649951181832200),(1134,106115154485405),(1135,127558852354181),(1136,1477290092405784584),(1137,85772108308545),(1138,14765711508),(1140,138000857333908),(1141,99515802632220),(1142,869294244891959444),(1143,972892981387763859),(1145,6678405983748827086872),(1146,936845491261546636),(1148,1144052858851360960),(1149,792713258406576263),(1150,139654017458350),(1152,1148538315999994054),(1153,1148548762434330850),(1154,17181630617),(1155,193520556818524),(1157,8523413693228685508742),(1158,17114603736),(1159,756688860172288040),(1160,16980385945),(1161,1139534415279980692),(1162,126457663250569),(1163,17114603673),(1164,17114529985),(1165,7969817696441138839687),(1166,6641507992001781465140),(1168,16980312257),(1169,227056064118871),(1170,7969961814377993674887),(1171,8486475169637499846790),(1172,11437553339481809412137),(1173,7969750128702497366056),(1174,118757524643975),(1176,118757524668551),(1177,972885831676231813),(1178,100617461899397),(1181,16980025501),(1182,1071984270166999137),(1183,15839584452),(1184,13577844030244272078917),(1185,788221753742688392),(1187,12148162693),(1188,118761685827734),(1189,127006882062471),(1190,1724939137402593318),(1191,6752210975541687255068),(1192,8301859076023881072764),(1193,6004046380725060558775057798996004),(1194,14130701413602044723238),(1195,140204712665245),(1196,15973802081),(1197,16980304065),(1198,70125593671962976278880422),(1199,99517748977797),(1201,140204511576257),(1202,227054990180374),(1203,3837386685927330594824),(1204,1400655222401368105),(1206,972895730301067399),(1207,100617260425255),(1208,17181761705),(1209,1540278906014588953),(1210,137454457340082),(1211,887312492832915590),(1212,14094123190072522817588),(1213,887308094182588581),(1214,1139538264241578153),(1216,1139534415280095428),(1217,999919528296767638),(1218,2072801),(1220,17114521753),(1221,127006882062505),(1222,8560239617486827618436),(1225,1139548160517439645),(1226,1148544913740521641),(1227,9298203972521199763620),(1228,17181638825),(1229,972895731106570390),(1231,6678505071188846551193),(1232,140204712902846),(1233,17114661057),(1234,127558450086081),(1235,140203303641304),(1236,17181712537),(1237,100617461989533),(1238,15101075609),(1239,17181761752),(1240,3800421130838347161622),(1242,4665489062714444731483098988069012),(1243,999917878962176135),(1244,999917878962151559),(1245,16980386007),(1246,14899929223),(1247,8744680027829260558468),(1248,1148555909662572775),(1249,2097321),(1250,140753394925765),(1252,14093884482798926438455),(1253,1384601),(1254,1040432131183288470),(1255,120960775782547),(1256,8560329677933764706449),(1257,8486186890875252695064),(1258,1013430876934635727),(1260,8302034751047790600349),(1262,138554371571901),(1263,999919528296767623),(1264,99517749035161),(1265,15503917225),(1266,1441249191900201020),(1267,981897982155882520),(1270,1860034479021023257),(1271,1157551556527964224),(1274,810732055700734004),(1275,70126220951341720818466953),(1276,1013431426018943123),(1278,123705326993544),(1280,1143998428126150782),(1281,115461875736729),(1282,1135007721545826428),(1283,1040432130579267720),(1284,69825901371479),(1286,1892577),(1287,1153061707440685272),(1288,1720444884026662999),(1289,4058752127205888016406),(1290,116010624778388),(1291,4685941425712683999270),(1292,16980443361),(1293,1657385142991986736),(1294,1896075923242672166),(1295,572014334193418278),(1296,8486258948469290623016),(1297,1769641),(1301,17114833065),(1302,140752521576544),(1304,31133418838714712636858376),(1307,8486312991664819068980),(1308,591805464999363113123472277638),(1311,8486367034860347514944),(1313,9445872482560169492625),(1314,16980435137),(1316,837764099563708551),(1317,8560329705973257265287),(1318,237503035269214),(1319,9371990951566763212966),(1320,4685909891718998056985),(1321,628945780137667664568038596744),(1323,1008892084880941081),(1326,17114652879),(1327,3837386685925653028889),(1328,463918594066292761),(1330,124807321936022),(1331,77077581330114941900103842)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544196,get4 s2544196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfc17e83c90771 0xef20b3c41f000e 0x1c17f82fd078e 0x1d9c0ae89e70e56) (w 0xcb4199833902ce 0x22520b4c3a9000e 0x14a43dd41b18a52 0x8461e2857c83bf)) (q (w 0x1492153c3c50779 0xb2600382ff05fa 0xf02189c4050421 0x1caa1e0c40501f2) (w 0xbf41de44158752 0xf1c20a800705fe 0x11b410284bc882b 0xf141d1446588e2))) (q (q (w 0x8c4151824889eb 0x1496240846489f3 0x1c19982fd0602 0x56c2fe453b8a16) (w 0x18940b488b3041a 0xccc0b38767082a 0x59e0038339065a 0xccc0b488a51165)) (q (w 0x10560038339065a 0x16aa2a7c4db0d21 0x15442e584870fea 0x11dc3ef85f50bde) (w 0xbf41dc84e3080a 0x190c255800705fe 0xc0429a854f0a76 0xccc0b488b305f6)))) (q (q (q (w 0x59c0038339065a 0x1a420b3c4150bda 0x10564e184870a6a 0xc0420a454f8b56) (w 0xccc0b488b305f6 0x1056003832d0672 0xa9a2bec5511499 0x15f2153c257019e)) (q (w 0x6441538211080a 0xbf42f684150b56 0x1c29d864305fe 0xdec0c4865a8423) (w 0x3e412f81af03a2 0x1d9c17d83010bae 0xccc0b488b31046 0x6cc0038339065a))) (q (q (w 0xaa4247864308f6 0x59c29d86430956 0xbec180854f0422 0xcb419981691166) (w 0x8441e080070672 0x59e00382ff05fa 0x33c108c6b10a21 0x59c17f82fd077a)) (q (w 0x59e00382c90bda 0x59a153c5250c85 0xc043484167878a 0xb26003832d05f6) (w 0x59a1e0c4a708ad 0x16aa0b3c0070626 0x23142f043138242 0xccc0b488b302ce))))) (q (q (q (q (w 0x5a6003832d0672 0x190a20ac4810355 0xbec23c847f0626 0x121c1644313800e) (w 0x115e24386908593 0x24ec3b381510029 0x280c31282c9130a 0xcb419982fb05fe)) (q (w 0x226a00ac0070672 0x5740a888b311ba 0x123e1e78a228593 0x146427881db1181) (w 0x8c4270890d09ae 0xc0422d8a5f0bda 0x211432145198b56 0xc4c1e789810a32))) (q (q (w 0xbfc5018625002a 0xccc0b488d305f6 0x14660038339065a 0x5417e83010829) (w 0x21a423a4415800e 0x23ac38287e903b6 0x10540a882311136 0xbfc501862505fa)) (q (w 0xccc28c876705f6 0x10560038339065a 0xc4412382c90bd9 0x14643b384150c86) (w 0xbfc17d8a030c4a 0xcb4199816911a6 0x16ac18980070672 0x6241e04015802a)))) (q (q (q (w 0x7be0f681ee8593 0xbec18084f308ad 0x46a189c007065a 0x17821e0c001090a) (w 0x26143b38a091456 0x234c00a83c10c86 0xce4196833302d2 0xc4e18985c5000e)) (q (w 0xf3c4c084d90b89 0x199c00382ff05f6 0x282415343c1802a 0x234c17e83010bc2) (w 0xccc1e0876702d2 0xa9e0038339065a 0x21fa20ac3d3111d 0x22cc16182590a62))) (q (q (w 0x1894123815d0bda 0x12ec0d78311082a 0xb2424081d10c86 0xbec18084f30d22) (w 0xf043b3847f05fe 0x16ac153816911a6 0xccc19680150626 0x18920b4c0070672)) (q (w 0xb1c38b85b902ba 0x4cc22181db047a 0x14a432684d70902 0xa9c0b485c509ce) (w 0x5418983c10ece 0xccc17f82fb0602 0x560038339065a 0x202099c3d102d5)))))) (q (q (q (q (q (w 0x10744db40818842 0xa9e20b89b682d3 0xe8a085c4ed0215 0x2fc2f242c38182) (w 0x3a42f240b18162 0x16c2f240bf81be 0x1942f240df80c2 0x14bc50740e980be)) (q (w 0xb262e4824e858f 0xc061c18385116d 0xc4e1d389c50e45 0xcb626a82c909c5) (w 0xf4c1c789310bc1 0xf0622684e28673 0xf4c0c383391406 0x1e1a19cc6ab0eca))) (q (q (w 0x5fc355441580ba 0x11340b5865088af 0xf3c36784e3029e 0x2014367416b8a6e) (w 0x207a23ac15d02a2 0x18cc23a86fb02d6 0x60c446416b848a 0x1f9c3b585e110ee)) (q (w 0x11f418882470d7a 0x1a541e286f10cfe 0x294c429806c848b 0x8cc49e87190412) (w 0x32412484db09a6 0x1b3c32886130d96 0x19fc0ae815102b6 0x91438183cf0df6)))) (q (q (q (w 0xcb4124406d8c66 0x18cc0a886510192 0xce422b816b00da 0x32443c42458d56) (w 0x1b3c0a7865107ea 0xc044ea424783a6 0xe9c097811900c6 0x194430983f50192)) (q (w 0x1b3a097c14f02b2 0x1bec123812f134a 0x115c0b5806d048a 0x1b635583390c66) (w 0x4be1e7880b09c1 0x12040e888a71181 0x95a0b5c2510312 0x440442458b02))) (q (q (w 0xc065308703048f 0xffc196c1510ca1 0x1bec31984d90e12 0x200426e4339825e) (w 0xe2c1cf844d02ba 0x115c18086f088af 0x4bc37d8339047e 0x1b3a180c6330d2a)) (q (w 0xb426a815d02d6 0x138c22683a7073e 0x18cc09786fb047e 0x5ae19c83010d7a) (w 0x1142180c0310abd 0x229c1758a6509b6 0x115c0ae86ce88af 0x1c0c53086bd06ba))))) (q (q (q (q (w 0x79c0f881ed127e 0x8fc016839d0312 0xf14378812f0df6 0x1520f3c6950c66) (w 0x15631986cf025e 0xda60488369010d 0x1a4222bc1510c65 0x15b223ac481088a)) (q (w 0x23041ae884709b6 0x298435e88a70ba6 0x19d426a84750e06 0x1bc43198695074a) (w 0x7bc4bd435d878a 0x88c35341ef86ba 0x184c39280910447 0x94014849710da))) (q (q (w 0x19fc4c684510f22 0x1a5423f86fb02de 0x1af445387708123 0x136c240870314c2) (w 0xe9433a84d50122 0x1a540f7832b060e 0x19441e286f10c66 0x4bc37d823f08ae)) (q (w 0x24619c805503ce 0x290c2b980530c25 0xc4435e87d10b3e 0x4381847f14c2) (w 0x16402a80910a6a 0x1bec0b583c50de2 0x5bc33f8633025e 0x2022029c695047e)))) (q (q (q (w 0x9408940558156 0x4be1e980918182 0x1af408d89b50b91 0x2804087804b1462) (w 0x2114381867f0622 0x1a5402a86cf025e 0x65a0b5c6f107a6 0xdac1cf853907b2)) (q (w 0x1c3c1de81b5089a 0x65e1e986350716 0x86c328827b006d 0x11dc0b58a01017a) (w 0x4bc0cb83d302de 0x15421a86950d9e 0x4be1e984e10236 0x9ec384887d0ca1))) (q (q (w 0x17243ed416b84fa 0x13643848503099a 0xf4c0b782410146 0x6240f881ed02d6) (w 0x5ae02a86cf047e 0x15bc0cbc21b036d 0x1c0c0c8816b0afe 0xf4c34a816f135e)) (q (w 0x260a0b5c0550d9e 0xc040b541b7884e 0x1bec1e9853307e6 0xda0b5c809025e) (w 0x9f410d80910eee 0x244408d870908ee 0x1b3c1e9869502de 0x5ac09786fb00aa))))))) (q (q (q (q (q (q (w 0x14e4e5803780a6 0xaec03d86a70fa9 0x940148179010e 0x20044e140298456) (w 0x5744064055806e 0x4be1c584f4810f 0xe2c018802d09e9 0x270c0438054805b)) (q (w 0x1b40298633006e 0x11b41b883b88063 0xdb41b883be806f 0x15652581aa80a7) (w 0x23ba036c3151049 0x99c09a4087871e 0xd04182416b825a 0x79e20b898282f3))) (q (q (w 0x18a0f6c4450af1 0x2f432841ef884e 0x99e1f683a08483 0x4ca019c30b0065) (w 0xf4c0864133817a 0x90e22282428603 0xc1636c890d0df1 0xc1437d89850e11)) (q (w 0x2114380433987a6 0xdae49983a286bb 0x11d62f785cb0891 0x44402d81530c21) (w 0x2f421a87350c9e 0x17141ea84e112a2 0x12ee4c280c10166 0x1c6c42288b10e01)))) (q (q (q (w 0x54c32744cd8b16 0x13d639a84e089bb 0x1842281c43507aa 0x171428184dd125a) (w 0xf5405980c1017a 0x133416f44dd930a 0x9c3f044cd8436 0x4cc49881130742)) (q (w 0x1524266413387ea 0xac44e581330d26 0x10d419c83d509ba 0x221219cc9850cf6) (w 0xf5419c86bb0976 0x26c4214339930a 0x2154086893105f6 0xe3c49882fe8137))) (q (q (w 0x28541b5409b8136 0x1d8c08d809b0122 0x19ec1ea83390d52 0xf5421a84f5130a) (w 0xcac19a84028123 0xd941a587a08137 0xe0c3d042ff87b2 0xcd40b64339870a)) (q (w 0xdae511868082db 0x1c742fa85511252 0x14bc35583d50562 0x12ee4d485370d32) (w 0x232223ac4750e39 0x11d60c584750552 0xddc15982ad0cf9 0x22ac262871d0cda))))) (q (q (q (q (w 0x1dfc2e685d70be2 0x1a6c36f847508c6 0xdde10d84ab08b6 0x1e2c088892502cd) (w 0xddc34f80ed0866 0x138c23b84870d02 0xf5422d84bb0d2e 0x14dc34c852f0d56)) (q (w 0x59e4d485330d52 0x59c1bbc8450d45 0x384333416787aa 0x246434c447581d6) (w 0xf4c4d7447787a6 0x14a438b44bb8002 0xeaa26ec6a9099b 0x29843408487113e))) (q (q (w 0x12ec26e861d0d46 0x1aa226ec6a90a52 0x298434041b18362 0x137423b89c30c3a) (w 0x6c434f84bb0d46 0x14820d8c6a90a52 0x12ee29480a705aa 0x268429084290f41)) (q (w 0x1cc42b884a1059a 0x19640d886970976 0x6c635485290a16 0x95a25dc7290e39) (w 0x10400044dd8afa 0x6c43558a090d46 0x272c30e45038d52 0xf14490869902ba)))) (q (q (q (w 0x146635485030d3e 0xedc2c887110acd 0x14ee41086a28a4b 0x13022a4c1510c75) (w 0x187423ac4750182 0x1306281869f0a92 0x266c05381ef073d 0xf341c584c1036a)) (q (w 0x1a7c35485490c3a 0xdec45540a78a06 0x1306351847d0dc6 0x21342a4c15d0c39) (w 0x1a622a7c5030d3e 0x153e354854f148a 0x1a5c2f781911439 0xbb415482c10a1e))) (q (q (w 0x11f40d886ab0dc6 0x29c14b854f0d46 0x146434086a90a6a 0x62c3c08696814f) (w 0xefc18684630c5e 0x1ca407387df080a 0x15242eb83cd0efe 0x29c34c86e30982)) (q (w 0x6c435585030d3e 0x1a042a786a308fa 0x261435440a78a32 0x20da053c0a70d42) (w 0xeec1df87a1062e 0x3e44ec81e70363 0x1a5c1ba814f0c76 0x187432c85831036)))))) (q (q (q (q (q (w 0x11ec37183c902ce 0xc5e340821b0d46 0x3e44ec83d70361 0x1a5c24c8375054a) (w 0x24a426284c706b6 0x1a6c32c85f10bb6 0xea405384350d4a 0x1a8c23d86e30792)) (q (w 0x6c618b86810436 0x13541b7804704c1 0x3e41dd83bf0292 0x11e15482b10d2e) (w 0x1c742fa85510361 0x210435183c9008e 0x1fea023c1670c3a 0x8ac23541b181f2))) (q (q (w 0x2824387869e854b 0x16ec3948978862f 0x242a1b7c83906b7 0x1a9c08189d1088e) (w 0x1f041d282930506 0x105400a838f016e 0x18ec0ad86010456 0x18741b783df07ca)) (q (w 0x1a8c387811b0d3e 0xa0e0538659062e 0x11f43e9859d08c5 0x1964298854a862f) (w 0x11dc0ad861c874b 0xe9435087270c02 0xe9629882db0cb2 0xf3c35081510c39)))) (q (q (q (w 0xb6c23b83a50c76 0xcee10e833a874b 0x7ba1d2c3a51231 0x199c4de81ef885a) (w 0x23941cf802f016e 0xf7c1f2863b0716 0x253428743bf814e 0x284c06781b487af)) (q (w 0xd6c4834447880a 0xefc0c8844706b7 0xefc205869e877f 0x116c37183a50d56) (w 0xefe1bb83a50d56 0x101416080f90895 0x1b8c4aa87de8817 0xef418684670d46))) (q (q (w 0x97c26a818b09c6 0x102c07c82c10ba6 0xefc34b83a50d56 0x1a7c4228a36877f) (w 0xefe1d286ab077e 0xdac1df847b06ed 0xdde08c814686d7 0x85e23f82170991)) (q (w 0x1a0414180290549 0x136c1af85d7042e 0x1b4c31d86010e4e 0xdbc1f183e502b6) (w 0xf4c34f861d081a 0xdac32c86a5078a 0x29c15b869b0cfa 0xdec1d286ab056a))))) (q (q (q (q (w 0xf84204835a8053 0xc3c0ee4283814e 0xf141e9869f0c3a 0x103c28685ef0b5e) (w 0xa0c01441dd895e 0xe94355836b03ba 0x1a7c528861c8053 0xa41b583c507a6)) (q (w 0x5a014c3a50d56 0x97c40380d30352 0xebc1d680cf061e 0x16bc16086a50d36) (w 0xf8435185ef0c76 0x282428883e307ca 0x29c34f840d06de 0xe9435580290d2e))) (q (q (w 0x34e1e2836a802f 0x34c00b83d30c39 0x3d40b2401786d6 0x26412c825f0ac6) (w 0x15b419584648133 0x3d40778667088a 0x5c154809909e6 0x282435180290d2e)) (q (w 0xf9431d872709b6 0xf4c30e815b0c02 0x10341b7836b0cb2 0xe9435580d30d3e) (w 0xa4c38c4099814e 0x26412d828b046e 0x18ec30e815b0c02 0x28241f286a307a6)))) (q (q (q (w 0x34c34f840d06de 0x29c1d286ab0cb2 0xaa4014869706d6 0x88c1704017802e) (w 0x74c35040298d72 0x155c3d04017802e 0x2472069c4170133 0x79c15383a1005e)) (q (w 0xe2c036809907ce 0x277c18e406d8786 0x45420140999202 0x199c4fa8143023e) (w 0xbfc042806100b6 0xe2c16140618696 0x10ec27040858616 0xee208fc6a10872))) (q (q (w 0xe1a0b2c3c50716 0x77608f84350696 0xf4c05e80610225 0x57c0ae86010c3a) (w 0x5c34c81dd0136 0x47c21a80a709e6 0xd2c1b1816480c3 0xcd420b8834823f)) (q (w 0x79e23986aa83bb 0x88e1978335070d 0x1c7c21f852f03cd 0x1a7c36f831f0b2e) (w 0x116c197837503ba 0x1841e780930606 0x1da2049c22308f2 0x10fa0f3c2750e4a)))))))) (q (q (q (q (q (q (q (w 0x972030c44100c2 0x2202111c23901e6 0x107406942838182 0xa2e1fa849281a7) (w 0x1d1a149c38b0f1d 0x2252152c3c708ea 0x5c0b384f30a72 0xa9605382a50a16)) (q (w 0x225400b806d0a71 0x1b628580a709e6 0xad615886b10d0d 0x14e434c8a23008d) (w 0x29c2798895002e 0x14e4069806d0a16 0x13cc00b850b0716 0x9ca036c895014e))) (q (q (w 0x25417e40d3818e 0x9ce0b289bd036a 0x5e619281790645 0x63a036c3c500d9) (w 0x9cc472418f89ce 0xb061c583c5005e 0x5c34c86af0755 0x1b435582a50c3a)) (q (w 0xb0e0ba83a0854b 0x25f2170c2090979 0x44217fc4450906 0x7a40fe430f81ce) (w 0x24541de41fd84c6 0x824130431d9336 0x1dd218fc1a51066 0x274386426384c6)))) (q (q (q (w 0x1c3204bc09704c6 0x9a41368775012a 0x8c4222809709ae 0x7d405c824c812f) (w 0x6940f1818308a6 0x25c0088231088a 0x8c404a825c813b 0x7d41264095813a)) (q (w 0x78a126c18308a6 0x11bc04a824d10d2 0x11140088097013a 0x1edc17d40118462) (w 0xbf40c3809588aa 0x1114237846d0352 0x5204bc2890022 0x115204ac095030e))) (q (q (w 0x135c0c1824d0732 0x984388851d059a 0x6a42388045063e 0x441188445012a) (w 0x25204bc0970512 0x4600384450022 0x4404ac3190b29 0x50a008c445012e)) (q (w 0x4204bc1190836 0xcd425e40118902 0xa8c3ec409d89e2 0x42c007424d8572) (w 0x86c441410b8966 0x98e031845084c3 0x13643774269894a 0x98c4df81ec84db))))) (q (q (q (q (w 0xa26240844500c6 0xbf61ac8353127d 0x21cc3e885990a81 0x21c4045431f8b66) (w 0x22e254861b063e 0xc7e1f383f11095 0x1df20fcc0b903f1 0x90a1a5c4cb09de)) (q (w 0x45c0a342438902 0xd6e24188de86a7 0x6c205fc0ed017d 0x32406940ed883e) (w 0x6c606181f881a7 0x15d20fcc53304f1 0xe4415342798196 0x93615f824c854f))) (q (q (w 0xb4a052c3eb0149 0x122c24f42d38a52 0xce063803286d7 0xeca01bc315006d) (w 0x11e4224431588fa 0x47e1b2811e86df 0x259a1b2c47908e5 0x7dc0b5439188f2)) (q (w 0x2400a416b82c6 0x46608c81150013 0x1bca0fbc1d110c9 0xf3c16343a594c2) (w 0x2dc4e742c787ea 0x21142c18700816f 0xeb63f781068757 0xeac1d7c48f0d25)))) (q (q (q (w 0xf542118709080a 0x9d44f2808c8757 0x1b441fb81350276 0x1844327838500e6) (w 0x28c0ac814f0f92 0x156430b841b0842 0xeac31889ed0b16 0xebc21187090562)) (q (w 0xd561aa893e8277 0x2443188a6106b9 0x69c3d1435d875e 0x6ac02a882100f2) (w 0x25cc0ac830d0c22 0x111416d82510f6a 0x161c12a41a78902 0x354158850b034e))) (q (q (w 0xf543188a610e02 0x4ec1d781b306ba 0x69e41487008277 0x1c2429783af14c2) (w 0x26a431842558276 0x4ec384852f04aa 0x11ec0c88a168277 0x1c040c88a1e84ab)) (q (w 0x11fc15883c9108a 0x1bbc3578709075e 0x208c377413b8276 0x1b34048863114c2) (w 0x1cd40d383af0276 0x1aea09dc4350276 0xc6a0d3c13b01da 0x9740c583650ad2)))))) (q (q (q (q (q (w 0x69c3778a0506bb 0x4438489470e02 0x244318890d0462 0x1aec1e784f50436) (w 0x69e1d784350276 0xdaa1aec21b06b9 0x13140e68277068e 0x165c2eb82df062a)) (q (w 0x52415483650b16 0x17140f1807903ca 0x163c1ae8239046e 0x124430884050822) (w 0x1c0441782030956 0x1b8448688450e12 0x86c23f80590cf6 0xebc21a83cf09ea))) (q (q (w 0x24431881a70d52 0x69e09d86bb140a 0x69c145814f0c9d 0x18c421a83cf09ea) (w 0x3b437740918122 0x24609d86bb0122 0x1842076c47b10dd 0x14943d741a782b6)) (q (w 0x138c3a7875906da 0x268c26982370ac6 0x1141ed41cd8342 0xdb403f82090fca) (w 0x1f940d5407f8e22 0x9de067853c8357 0xa2e27684290a45 0x20fa1a3ca090e01)))) (q (q (q (w 0x1d04141c28309aa 0xf4c061810d0226 0x4e40d4825e86bb 0x79c0988667027a) (w 0x6441eb413984ea 0x79e00b859a827b 0x24c02280430a75 0xfd421e8339012e)) (q (w 0xce2021c079079e 0x10c21e80d3009a 0xcc2021c3f5079e 0xb1c3558043080a) (w 0x5640a786010c76 0x1a6434b81e70d42 0xc241d3404d802e 0xb7a049c0d30cce))) (q (q (w 0x83c24886a30272 0x16340498079011a 0xe1403985110bea 0x1a64163871f0d56) (w 0x101402680a7002e 0x1361e783f5016e 0x1a6402681590c01 0x5c3b0404d802e)) (q (w 0x564021860080f3 0x5c34c8079009a 0x208447081ec8087 0x6ec3ee818b02de) (w 0x13602c87a5037e 0x10e0b380430c39 0xc4437e822f0921 0x1a0423d821b0d36))))) (q (q (q (q (w 0xab415980a7091e 0x1b8c02180170d32 0x108c03040438d46 0xf3c02186ab0a5e) (w 0xf244cc4043941a 0x11a030c0430d3e 0x26bc35786ab083e 0xf2400b869900c2)) (q (w 0x1aaa023c0430d3e 0x1a7c023852f00da 0x79c35040438086 0x1d5c08940478086) (w 0x10c350804b02ae 0x11c30e80170d32 0x165c38a879e80c3 0x1841bd8479064a))) (q (q (w 0x1b7c35180430d42 0x1d5c152869f108a 0x1a62030c0470c3a 0x1a84030801702ae) (w 0x176200bc3d30086 0x256425488ab009a 0x10e23f821b06f6 0x262a023c0470c39)) (q (w 0x11a026c4bf076e 0x5ec00c4017802e 0x9c0c240198906 0x281c11381eb00d2) (w 0x299c0bd80190386 0x6844c58483008a 0x11624d82168033 0x5a023c3f50879)))) (q (q (q (w 0xa4400b40618546 0x1b626c801680d3 0x233a03cc2b10279 0x251c502408d8172) (w 0x21da049c23110d6 0x24c27c808d049a 0x3a046c6bb0cf6 0x1fea049c2a702d2)) (q (w 0x25041934097883e 0xd7c1bd85970bae 0x256441484a90e7a 0x11fc09d86f905b6) (w 0x1a4c02c8a610e02 0x29e046835d0c62 0xef420280cf09b9 0x64418b830d02ca))) (q (q (w 0x1c2424087010956 0xe2c462870f078a 0x4ec37c80a70dde 0xd743498631011a) (w 0x215c320824e811b 0x8a415d8352814f 0x643a440b78dfe 0x660d08259139a)) (q (w 0x2782069c1090505 0x37400a41098462 0xa3c1a282488273 0x1364048413b8192) (w 0x59e4bb8818827b 0xe601d803904bd 0x1b20b4c8dd002d 0x7b20bdc6bb02fe))))))) (q (q (q (q (q (q (w 0x5a0c2c845073a 0x5ec0c241e78eda 0x5ec1e9800082f7 0x1acc422818502fe) (w 0x61629884bc82f7 0x1204222899703d9 0x1f5a10bc18903d7 0x74447e84bd06e6)) (q (w 0xf4c0ae861e8453 0x1fac356422f908a 0x1ab2117c481045e 0xf3c35a42918086) (w 0x8be422822f0547 0x1a9a151c2a31089 0x8a403b890b040a 0x180c31e822b082a))) (q (q (w 0x14c40bd815b02a2 0xa8c49e865d1386 0x187c1ad8481088a 0x1de42283c507a6) (w 0xa8c21a822f0a71 0x8bc0f3407780ee 0x114c0fa81ea83cf 0x26540f3817f0f3a)) (q (w 0x1204222817b00ee 0x137c42283c5045e 0xf1442240778902 0x12044d1829082f7) (w 0x187c03b86830546 0x224a0f3c84507a6 0x12a41bd847f1282 0x7d62408445127a)))) (q (q (q (w 0x17c43d282298bb6 0x1af4508822b8bde 0x187c359805903ce 0x12a442283d3078a) (w 0x120422282a3127a 0x252a03bc0770d06 0x1b20d4c1a90b12 0x10c34541e78022)) (q (w 0x15b41858354845f 0x5424084450ad6 0x279a148c4450ffa 0x46c31842a38512) (w 0xa9e3bc8670854b 0xa9624081e70549 0x13b452e82890025 0x74422287fd013a))) (q (q (w 0x276008821703aa 0x101a152c15d0549 0xd9c1c342ad894e 0xa9c02685248567) (w 0x11140d08a231316 0x686117804d8902 0x13ec3fe856b0029 0x12f40e8840709ee)) (q (w 0x1eec04a838b006e 0x1204008804d078a 0x684313422f888a 0x68600882a50002) (w 0x46c0d081df045d 0xa942408445127a 0xe4c4ba41a180ee 0x111404a88cd0472))))) (q (q (q (q (w 0x1b436641df8902 0x1b600880ff0002 0x1ef427682691165 0x8a63f68228845f) (w 0x1204036811b0c41 0x130c2cc87d280db 0x125c186837b08fe 0x12d425b840708ca)) (q (w 0x1a14254844503a2 0x8bc3a2829084d3 0x288c01b8269097a 0x154c31083c50716) (w 0x4403686c3012a 0x1204222893d00ee 0xcca036c0070342 0xcac4a5856d013a))) (q (q (w 0x120422281850e22 0x20a42988535000e 0x20840d487e4812b 0x2540d284b70412) (w 0x111449e8845078a 0x25603680770902 0x1c24081cd0031 0x6603b806d012a)) (q (w 0xb6c41481e70e69 0x7c4016818880db 0xb6008893f03da 0x16423f88130635) (w 0x1a3436286290436 0x62c18688450792 0x154c222846f08da 0xb4181806d0902)))) (q (q (q (w 0x227428b871080db 0x114c20381df03a2 0x26bc0088481088a 0x2760db8766812b) (w 0xab423281d10e21 0xd4404e8533134e 0xf144d78053012a 0x111401680f900da)) (q (w 0x1dc00c80110902 0x14e04886f8805b 0x1b603b801903ce 0x46c00083cf0dd1) (w 0x1204016884500da 0x4603b80190022 0x4200cc4d900a5 0x197a008c077009a))) (q (q (w 0x1f0400a402d833a 0x14c44b8404d8e4a 0x1de1b08a1080db 0x178204ac4970ea1) (w 0x10c37d409d90a6 0xe7442241898c66 0x8fc00085388343 0x9e013809c834b)) (q (w 0x71c0e581e90205 0x93c1198235004e 0x69400b88590496 0x276242811b0062) (w 0x137a0d2c247002d 0x1bc434a8485013a 0x5a04ec1a111ca 0x23c30941a99012)))))) (q (q (q (q (q (w 0x12dc1b98689045a 0x9c51c801d092e 0x90c22987f100c6 0xe3c1c681a90902) (w 0x6941e983a109a2 0xc0c018801104a2 0x6cc0d088e50de2 0x28541d0401d813a)) (q (w 0x27400e818907a6 0x283436780310342 0x194447681a4803b 0xf4c1ce863302a2) (w 0xc441586fb108a 0xf144d74027803a 0xdc0e88184811f 0x1114240824303d6))) (q (q (w 0x14d41e2838b0062 0x7401386f1011e 0x741cd8844803b 0xe2c1e2839e803b) (w 0x5c06488ec804f 0xc400e81ec806f 0x228442c8994803b 0x2774053408f8192)) (q (w 0x111422981ed060e 0x12e4110895c813b 0x22841a5819d005a 0x1c04780c902ee) (w 0x2704293402d890a 0x135c1328130830b 0x5ac0f18397022e 0x48417e83fd03e2)))) (q (q (q (w 0x18c459826303da 0x111452e8995045e 0x740de8485000e 0x56c302802d0002) (w 0x3fc1d4801d0fe6 0x23e0bf808e805b 0x612016c02d13c5 0x4d2098c4b30862)) (q (w 0xb203ac3fd00ea 0x5fc04e402d82ba 0x74036802c82d7 0x1b609c810c805b) (w 0x27720c2c17f014d 0x614183845309fa 0x1214222812102fe 0x1e4a090c9e312e2))) (q (q (w 0x189c09080170002 0x121408d84850e1e 0x13ac11d89748003 0x78c0e2846e8237) (w 0x283431441218206 0x59c00b41858082 0xc1c159886282cf 0x125c1078873127e)) (q (w 0x10d420680771036 0x256451c88530952 0x111400882510752 0x186c23f837b0902) (w 0x1de0c280010082 0x42e085832f0511 0x188403b89a30039 0x189a03bc4810082))))) (q (q (q (q (w 0x10424080770e1e 0x18540de82a280ef 0x12cc0d5800302ae 0x10d411f88290a72) (w 0x4412884f305b6 0x1204222800100ee 0x279a0c4c18512b2 0x60c22984a5037a)) (q (w 0x7425984b50d3a 0x175c30a87291392 0x4fc23f8a1b02ae 0x86c313801105b6) (w 0x1114000861b00ee 0x6144ac84a90902 0x99a0c4c189002e 0x1040c441a1871a))) (q (q (w 0x69640781ec8313 0x441288a391205 0x71612480168353 0x1b6496865700d9) (w 0x18c20c4c17b0311 0x7360c48041112e 0x11fc3e1804b0115 0x5bc105830d0606)) (q (w 0x12f4232893f0f22 0xcac250879705fa 0x120422282db086a 0x18c410d818512b2) (w 0x430d80770312 0xdb402a88be8117 0x238c20283768313 0x86c1bd847f040e)))) (q (q (q (w 0xcd425e82e10416 0x1dc00e861b0562 0x256425480110002 0x6244f341df830a) (w 0x12044ac808b03be 0xb6c0c28251088a 0x1dc00881cd0002 0x14a40c740018082)) (q (w 0x13541cc83dc8083 0x1b0c13f864480ef 0x2600780088117 0x22007c40502c9) (w 0x6161fb89f907d2 0xe22004c0130011 0xc08c812d00de 0x120422281a48027))) (q (q (w 0x1b1422780168233 0x4b60008845079e 0xf3c362814f0001 0x23c29c4189908a) (w 0xf3c096848509be 0x191a047c017108a 0x21141e7808f0312 0x214c0b1801a811f)) (q (w 0x29743c882630352 0x191c24081bd088a 0x23c0ac860b029e 0x1b14000812d078a) (w 0x28b200dc845079e 0x4b422d801b0a72 0x91200dc845079e 0x5bc04e408f8316))))))))) (q (q (q (q (q (q (q (q (w 0x5c00d84810fd6 0x1fc237412d908a 0xea4047807f88e2 0x111423f805901aa) (w 0x12044d18001025a 0x1a32047c0110036 0x5c422808f02d6 0x23e00d84810fd6)) (q (w 0x4b600b816b1089 0x211404783c50dd1 0x1fa00dc01b1056 0x130c2ef857311ae) (w 0xadc20784090cfa 0x11fc28781e10a1a 0x2740b7822b06f6 0x12a400e83c5011a))) (q (q (w 0x20a44ac89a30a6a 0x6cc02c84450902 0x4008825105ee 0x5c00d8435108a) (w 0x23e1e2868a811b 0x4b2046c08d108a 0x23404ec4851176 0x18e409d85fe811b)) (q (w 0x4b402c81f4825b 0x175c154815b02a2 0x10341af82110b2e 0x5c00389a3003a) (w 0x27400d808d01aa 0x23624080110002 0x1cc09a81cf0f19 0x4c40de88b307fa)))) (q (q (q (w 0x5c06481230036 0xf8c1f086d280e7 0x16ec2eb8839008a 0x10341af82030422) (w 0x94417b8073003a 0x1814364801101aa 0x11fc1bd805902b6 0x400d815d0d0a)) (q (w 0x24ec3668481011a 0x400d815d002e 0x142c29c401d811a 0x23424284df005a) (w 0x6c21a80011276 0x5a00ec01d002e 0xf1436140459276 0x6c021808d108a))) (q (q (w 0x74422808f0002 0x1ce0218000803b 0x14e418c80fd0029 0x14b423881c90f5e) (w 0x6740ff84b7096a 0x11144ac80c91142 0x137c046801b086a 0x7404ec485002e)) (q (w 0x3f64ac801a803b 0x213c0de80750011 0x82414380c9000e 0x742598007002e) (w 0x1540a1407581fa 0x1c44135837306e2 0x111403a82d905c2 0x27400e80fd0412))))) (q (q (q (q (w 0x12040088251011a 0x6c000808d0fe6 0x14141ec80088037 0x7627385290826) (w 0x94c12b82a90295 0x24fc27d882880ab 0x13a44ba40758736 0x8144ae408d871a)) (q (w 0x27625e86e508ca 0x68c199838f0235 0xdb425b882103c6 0x1a2c17f8181013a) (w 0x14d429486c30086 0x1204222866b1052 0xac1e786e912b2 0x407f801b047e))) (q (q (w 0x1fb401a868a8087 0x15417d85850346 0x78c0c582710236 0xdb41b984b71042) (w 0x2564335801106e2 0xac1e786e906f6 0x407f801b047e 0x111424087f10f6e)) (q (w 0x10c0f683950606 0x14d41428504806b 0x1cc00586c3047a 0x44128868b0356) (w 0x3fc00d823f0056 0x15624084450002 0x76c132801d0979 0x40c4fb812080e7)))) (q (q (q (w 0x27c3c1805500e6 0xd446984e9011a 0x4640f687f1072a 0x1ba44ac80750086) (w 0x19ac2228481079e 0x8fc015801104a2 0xf1400080ff0036 0xfac1fd80088057)) (q (w 0xae0158844806b 0x9b2021c4d90035 0x15600d802b02f6 0x2084527836d0215) (w 0x85c0ea823d03a2 0x6c11f802b0006 0xea42408a390016 0x44128844500aa))) (q (q (w 0x95c11485848037 0x6cc02c801b0316 0x154000801101aa 0xac021805312b2) (w 0x68c353804c8037 0x193c30883df096e 0x56c40b809d00fe 0xd7c36685bb02a2)) (q (w 0x1a4c016850b0b52 0x111424089590036 0x244003801101aa 0xdec00080550752) (w 0x6015804300a6 0x461c980f10775 0x6e07880f70b71 0x1d72015c191032d)))))) (q (q (q (q (q (w 0x124434a402d89b2 0x1a0a021c4050846 0x1a1406780f9056a 0x434784ab0a6a) (w 0x13634985290d2a 0x13cc02683b709c1 0x1561478016809b 0x146a017c02f0b55)) (q (w 0x10640b64073863e 0x1ecc3ef40758002 0x1a3c504808e80ff 0x2360e9868d0002) (w 0x19540ad87270bfd 0x18e404686950a62 0x1a341e9861b02a2 0x23e48c808d83a6))) (q (q (w 0x2760a380b70251 0x212a04fc08d09c1 0xff41f687d700fa 0x186c3dc8016816f) (w 0x228a07ec15109b2 0x1fc30d85eb01ce 0x4347838102b6 0x1a5404681d30d1a)) (q (w 0x205c345407f811e 0x17fc05b8375023e 0xff41f6884b00fe 0x17cc2e180fd0c72) (w 0xb8c15d82e50e3a 0x434786550552 0x1a540e9868d011a 0x27e04f83df011e)))) (q (q (q (w 0x1a3c05bca090d15 0x27207ec6950002 0x1f407e811f085a 0xfb403f884b0bfe) (w 0x74c346865507fa 0x1fe04f83df011e 0x17fc49686db1255 0x18e40a881550c36)) (q (w 0x2340e9868d00fe 0x1a2c0f782c080ff 0x434786551412 0x1a34047869500fe) (w 0x9c05b409d83a6 0x1a34000868f013a 0x1fc047869503a6 0x1a4c046892080ff))) (q (q (w 0x18c013407f80fe 0xdb43d4408d806a 0x141a047c42b0e26 0x224400b409d8862) (w 0x13c0548106813f 0x2a618585aa809f 0xc7c049899b01c2 0xea416183a3069e)) (q (w 0xb41c583cb01fe 0x2de06480168127 0x1a143ae80c911c5 0x1eb2064c01700fe) (w 0xff419040fd80fe 0x2784271844d074e 0x3f430d83d30ab6 0x32400b807f0d0a))))) (q (q (q (q (w 0xff418383a68193 0x1a4c26c80c88207 0x2ee05d80168193 0x186a016c02d0d25) (w 0x5a016c02d01fa 0x109404c40fd8e1a 0x10b44254099866a 0x3c4054410b87b2)) (q (w 0x32408581b5137a 0x2a601688e5025e 0x2852064c235002d 0x5c1d083a70782) (w 0x43432b890e8217 0xb41e9853f002e 0x57430d815f0bfe 0x5a016c07f0d0a))) (q (q (w 0x92c00b411982ee 0x47e14080168237 0x5a061c0c3002d 0x8fc0664121849e) (w 0x3160628016819b 0x5a05ac0b5002d 0x32c00b40b98172 0x4a611880168197)) (q (w 0x5a096c23f0541 0x5fc00b412f8466 0x4d60c180168263 0x5a09dc187002d) (w 0x1ce400b4143853a 0x52e3e68016828f 0x5a0aac82d002d 0x214400b4163850e)))) (q (q (q (w 0x5b6445801682d7 0x5a0b7c7e9002d 0x47400b41778b6e 0x5ee4358016823b) (w 0x5a0bfc7bf002d 0x22bc00b418390b2 0x2860508016830f 0x5a0c4c5b1002d)) (q (w 0x230c00b418f918e 0x6761068016832f 0x5a0d1c877002d 0xa6400b41a58e0e) (w 0x6ae4af80168353 0x5a0e4c76f002d 0x26ac00b41cd85f2 0x5f60be8016839f))) (q (q (w 0x5a0eac657002d 0x174400b41df88d2 0x20e041801683c3 0x5a0f3c935002d) (w 0x15dc00b41e991e6 0x7b64cf801683d7 0xb120c6c23f0319 0x9e400b41f1847e)) (q (w 0x7fe169801683eb 0x5a102c2c9002d 0x280c00b4207866e 0x21e04380168413) (w 0x5a105c24d002d 0x6c400b420d867a 0x8464a380168363 0x5a10bc35d002d))))))) (q (q (q (q (q (q (w 0x285400b422991d2 0x8b614180168457 0x5a084c109002d 0x29c00b40b18162) (w 0x34e0698016814f 0x5a036c06d002d 0x22b400b407780ee 0x5e3cd8016845f)) (q (w 0x8c607a80ef0bc9 0x8ce1f683fd0011 0x1ba211ac7cf0bc9 0xf0c28f423b935a) (w 0x8fe0c18454847b 0x16b2099c3d10265 0x5d408642438182 0x44405780de848b))) (q (q (w 0x3a44fe4247821a 0x3a606181cd02fa 0x3fc12281d50e55 0xc2c4988554839b) (w 0x3fc0ba8209039a 0x24c2074c0e90186 0x179406180ff02ea 0x3a426a838f0422)) (q (w 0xf5444240e98d86 0x1e5448686f0839b 0x6440dd85690e36 0xf5410c81cd0d66) (w 0x1a2c02580010dd6 0x6ec11d86c28377 0x37c345860908fa 0x1bac374802300ca)))) (q (q (q (w 0x27f2002c0050002 0x1621a80050182 0x552011c4350475 0x1b0c13e808b0176) (w 0x97c11c82348117 0x22c0e082a904b6 0x12ac03c86b3017e 0x1bbc378847b0436)) (q (w 0x1b0c4d485330a5e 0x4375868b0046 0xf54511800507aa 0x3940ba8246800b) (w 0x55c0af86450c12 0x8e00286e901fe 0x1ba42a0845f0bad 0x43758191000a))) (q (q (w 0x1a2c10d80230d66 0x25426440799396 0x162c1da837b04ea 0x22c42c2871b0bb6) (w 0x1e425487f70552 0x1ba400086eb0436 0x1acc4e5868b000a 0x285c37885290046)) (q (w 0x1bac01186b30322 0x9b44e5868b0002 0x1a2c00086eb08fa 0x57c30440239396) (w 0x14374802303aa 0x2ec02d848880f3 0x1cac088810d0162 0x8c00286e900f2))))) (q (q (q (q (w 0x3a4002c0ff02ea 0x2ac377402389b2 0x1600286c30046 0x18c2011c0c91005) (w 0x2e408d405b834e 0x104c09681a480f3 0x2740e881db07f6 0xb5432a89a10886)) (q (w 0x1ca045c00100fe 0xba039c41d082e 0x10b407b80f105ba 0xf141c58165077a) (w 0x10b416e851a805f 0x2561e2838b084e 0xbc04a804d0775 0x232017c3c50716))) (q (q (w 0x243434a404d811e 0x18e40a78684811b 0x1a3432a82c107ea 0x23e017807f0152) (w 0x1a4c04780930c35 0x1cc01780a90d1a 0x2a434683c50716 0x172c1b7402f805e)) (q (w 0x1a1434186870bde 0x12ac017868b00fe 0x84a039c0010d1e 0x1fc342810b016e) (w 0x23c1fa8212811f 0x1a1432a820d0c36 0x1cc26c83cf00fe 0x10fa039c3cf011a)))) (q (q (q (w 0x1cc048853307e6 0x55c3424073879e 0x236039868d00fe 0x10434a80011441) (w 0xb4046863907fe 0x1a34017868b0caa 0x100404e407380e6 0x1a5427385290116)) (q (w 0x1014000868f0922 0x22e017868b00e6 0x1a1434a849d0a29 0x1a2c039840500fe) (w 0x22c000868f005e 0x574346408b899a 0x1a3c045861b0086 0x1a2c03f86850002))) (q (q (w 0x1a3a021c073005e 0xbc34580010922 0x108c34a8073080a 0x10c016868d00e6) (w 0xbe09a814a805b 0x10e0bd811d03c6 0xb2039c00103b9 0x954375407f83d6)) (q (w 0x270c016408b8002 0x23e098802c811b 0x19ac14b83ff05e5 0x54431340938a6a) (w 0x24c32286e9000a 0x5743134093930a 0x24e04986c3000a 0x24e04989850dd1)))))) (q (q (q (q (q (w 0x7400484010259 0x268414581d103b6 0x139c00084430a42 0x3bc00a401d8a52) (w 0x191204ac1a301fa 0xf44a4409d82a2 0xf1c06180eb021e 0x2a60e5802c807b)) (q (w 0x3f2058c20b01f9 0xf40b340b98572 0x2ee02f8014807b 0xbaa05fc4cf0389) (w 0x37e15e81e310b6 0x52074ca230059 0x42e4988113004a 0x1bcc305821d105d))) (q (q (w 0xf44036412d8df6 0x8b4498806a8263 0x4c609889fd07a2 0xf440f0822d0175) (w 0x1aa05dc13113fa 0x1b44988113045a 0x2ec0be413187a6 0x17c01640bb8262)) (q (w 0x2ee06180ba80bf 0x1f12098c2e70059 0x207431741658322 0x59e255847b0fbe) (w 0x10ca0bec4d90175 0x3861e6800101c2 0xc3a0d2c8230d69 0xf3400080e7063a)))) (q (q (q (w 0x41a340e78716 0x141e989190e12 0x1c22073c05301ce 0x282435b41a79412) (w 0x5f405580e68377 0x39e05e81328157 0xb2099c4870059 0x6ac312417d838e)) (q (w 0x4a43a680f501de 0x23020e0c16d11c6 0x71e094809f03ee 0x5b40e081d90c51) (w 0x70616a80fc82db 0x191c1ab81290355 0x5740a781c103b2 0x295c314416d82da))) (q (q (w 0x3940aa41c191c6 0x5fc31241cb8186 0x6a60d4888c82ff 0x1bc0b581370255) (w 0x4de0d480fc8257 0x574305416b8d82 0x57c31441a98bee 0x9bc01f41cd82b2)) (q (w 0x58c03886630296 0x223416580c5016a 0x3f40aa825d02f6 0x4da01fc1290cde) (w 0xb6c01f815d027e 0xfe0e581cd0352 0x58c012894304b1 0x71408d806f111a))))) (q (q (q (q (w 0x7a4312802582de 0x2d60918129027e 0x19bc1ab80c50049 0x3d407780b502ba) (w 0x4a40e681a9007e 0x4a012c1cb05b6 0x841c18385030a 0x7ec00a807b018a)) (q (w 0xb4412c80ef01ea 0x31409540138252 0x3bc07a8163002a 0x4e0128013000e) (w 0x3d407781e902fd 0x8609181cb0252 0x3d407781ab0bf9 0x4a4009802102b2))) (q (q (w 0x9fc2ea401382d6 0x8631986150c56 0x19242ea8275005d 0x244010814f0ca2) (w 0x9740cf8985005a 0x7040b682a9111a 0x3d4094885d001a 0x3d407e81cb0026)) (q (w 0x860d88154801b 0x6c44c28177038d 0x189404180010252 0x70416d802101de) (w 0x860e58013001a 0x71c13a82a90ba9 0x192416d8129013e 0x5ec0d74025805a)))) (q (q (q (w 0x92017c12904ba 0x4017894f0002 0x53c3288985091e 0x4c0e0800d0042) (w 0x22006c1cb02da 0x332009c4250856 0x861d1839f07fe 0x1d2012c00113dd)) (q (w 0x10b44dc402f8a5e 0x1d607c8230807f 0x10ca03dc1cd0351 0x441a40838002) (w 0x2d60b98104813f 0xb2062c2250059 0x46401640cd844e 0x41610f802c81eb))) (q (q (w 0xb208cc2210059 0x194016406780ce 0x17602e802c80cb 0xb208dc1990059) (w 0x604016412b8336 0x4fe0cf802c826f 0x6b2016c1c30059 0x6cc0d7414b8366)) (q (w 0x1ae0d9806a82ab 0x431580ab0d8d 0x6fc068819282c7 0xc5402c83110b5e) (w 0x46447a40d18f4a 0x38e07181388233 0x1c3a09cc0c704e5 0x494397416b8266)))))))) (q (q (q (q (q (q (q (w 0x2f4029874507fe 0x2d615580b4824b 0x24c4089822d00d5 0x52035c0bd00da) (w 0x5b626a838f1236 0x194c0ca80b50055 0x15fc38d856f04a6 0x22c2015c1910af6)) (q (w 0x9ec00e82a912d2 0x2d636280010de6 0x182a026c38b0099 0x1b14061806d02a6) (w 0x59a0b7c6470176 0x3dc20283bd061a 0x3a07bc38b137a 0x5b42e4400f861a))) (q (q (w 0x42627180c30212 0x520a3c4ff028d 0x5520b3c82712da 0x3cc111825b0402) (w 0x79c08441558472 0x5ce1e980e88213 0x8dc12f811b03c5 0x5208dc6d7059a)) (q (w 0x52408a81171492 0x1ac0b74115828a 0xc12035c3d302e6 0x191a08bc3d309b2) (w 0x2ac37c8125016a 0x5cc03584d907a6 0xf4c08b810880d7 0x832035c06b0d6a)))) (q (q (q (w 0x9dc08640b58cde 0x2d435a83d30186 0x2d600086f302e6 0x1bcc188847d08c1) (w 0x8544a941098002 0x2d208bc1e502e2 0xd0c076412589b2 0x12ea076c4ab08fa)) (q (w 0x516255877f092a 0x15a42eb811701d9 0x1bf420880e5028a 0x1ad4092821b0922) (w 0x1ac37d80b50212 0x1b140b9847d0622 0x1b5400080ab0de6 0x31c0e040b58cde))) (q (q (w 0x13ec33a40c7816a 0x1edc18584df08b2 0x31e06381370266 0x23ea072c1330ef5) (w 0x54066807100ba 0x182c0e0829f0f96 0x1244202815906ae 0x19bc06380e50df6)) (q (w 0x437980b50c52 0x9640fe802c80bb 0x78c07a80a8818f 0x1aea01dc12b0076) (w 0xb2054c70114c2 0x19400a403b8076 0x2d4374405f80be 0xe141c1800880cb))))) (q (q (q (q (w 0x3960c5885e819b 0x17a07ac0650c51 0x187a084c11301ba 0xf205dc6ad0176) (w 0xf1c0e480c309fe 0x45e0ef88e2807b 0x52078c0f10029 0x30c1a740c18182)) (q (w 0x452092c38b078e 0x1c0378071109e 0x192405e862a80df 0x456120863280e3) (w 0x1c16081ef004d 0x52a095c3df004f 0x2c0aa413783f6 0xafc2a1400b8002))) (q (q (w 0x133c27584a303c6 0x1c29a85050a12 0x1af4295863c828b 0x105c20e823c8293) (w 0x4f64dd813c8297 0x19da0aac0070575 0x1c030416f800e 0x5c600386a680c3)) (q (w 0x1b720bbc0070d95 0x1c08e417b800e 0x5fe0038332823b 0x1d520c0c0070e31) (w 0x1c0f64185800e 0x6560038a428327 0x14020ccc0070f95 0x1c179419b800e)))) (q (q (q (w 0x6a600381fe833f 0x9ca014c0070051 0x1c10541ab800e 0x6be003884e835b) (w 0x6220d8c00703f9 0x1c0ce4189800e 0x39e00380e6833b 0x10a020c0070081)) (q (w 0x1c05c4043800e 0x2c600380b08173 0x4e206fc00701bd 0x1c0b34139800e) (w 0xee003803a82cf 0x46a063c007018d 0x20542a04007800e 0x46e23f84ab0322))) (q (q (w 0x266c0db80350a35 0x55417641b38716 0x434057805e836f 0x3140db40af8222) (w 0xa4c31240c582de 0x10bc00889bd0272 0x3c21b41118382 0x15843f685c70fa6)) (q (w 0x5fa007c37b0aba 0x14a4026403f807e 0x1e9c21b404d8132 0x6d418684050fa6) (w 0x3c204cc37b1292 0xc0c46a8405137a 0x41c05182930746 0x1640078099019e)))))) (q (q (q (q (q (w 0x262083c38b06f6 0x3e02c800f0a26 0x6ca04cc47f020d 0x188412a861f01f2) (w 0x41e000862b1242 0x4083804d0c65 0x5ac04c87930132 0x8204cc3c50256)) (q (w 0x20c22e800303de 0x95435a80f9036a 0x1bcc37d89210d8a 0x6aa001c38b0002) (w 0x178c37383f30296 0x22001c38b0006 0x8620e814b07e2 0x2641e280030031))) (q (q (w 0x4026400382d6 0x2641e280030032 0x5fc075899a8007 0x14e40138085006a) (w 0x2ac1e6838b112a 0x2624001813d01c2 0x3942ee40038006 0x13618884ab0efe)) (q (w 0x86c45580d10bb1 0x31408281708107 0x4140bd408582de 0x30204cc2ed05e2) (w 0x2ce49681130166 0x30623e831102c9 0x437781a70e01 0x34600184d9018b)))) (q (q (q (w 0x3963248a090ca1 0xb5a075c3b10d69 0x400180931412 0x24c00080e508ae) (w 0xa540aa40f98006 0x1ad204cc09902ee 0x182c04c8a61032a 0x53c0a686c50e66)) (q (w 0x3e407a86f30c8e 0x3e600080030126 0x34607c801901a2 0x55c07cca3f0d9d) (w 0xc00280e50156 0x34400280b50002 0x63439740d18006 0x258c2148431006a))) (q (q (w 0x139c0a881570c42 0x1ec431e403581a2 0x56c2fc809914c2 0xd430a86490fe6) (w 0x34429480930002 0x133406840358006 0x2643054035806a 0x29840a786c5029a)) (q (w 0x26600086f30a52 0x1ad40a787b10d89 0xd407a86470132 0xd606880030126) (w 0x19e03383d30165 0x26601a81510f25 0x26405581570ffd 0x13643274099806a))))) (q (q (q (q (w 0x6204cc0350132 0x184a00cc099006a 0x1b2201ac63300ce 0x18ca033c62d0156) (w 0x1b3204cc6cf0156 0x14a059c6310156 0x136400c8435130a 0x34606687848033)) (q (w 0x1bba083c0050c4d 0x14d404240938126 0x4ae00087010d8e 0x1cd414b83ff033d) (w 0x4e60498a0900a6 0x4ac09c873d0109 0x21407c86c4810b 0x219a042c0930002))) (q (q (w 0x25942eb84c3035e 0x4e6273831106f6 0x33c06a80070d59 0x1c5c31040078272) (w 0x1cbc2b88497000e 0x1b1436682cf07fe 0x4ac042873b0262 0xc04980190002)) (q (w 0xffc29a819e800f 0x640008701052e 0x1ad45048148810b 0xa5c1ff814514c2) (w 0xa402d412b8246 0x14c50480a90e7a 0xc04980190256 0x2140558001000e)))) (q (q (q (w 0x28244ab80988053 0x21401480f50166 0xa600180930032 0xc4446589230b2d) (w 0x2f41e9831280b7 0x104202805b0c42 0x3e41bd873d07fe 0x1b1451f86c70d9a)) (q (w 0x64000847f0052 0x1e00380030126 0xfbc014c05f0225 0x574315807107a6) (w 0x48c00086f30e02 0x282402e80ea80b7 0x574003405d80b6 0x15c40d7801c80bf))) (q (q (w 0x17402f86fb0a52 0x6400382db07fe 0x14a02ec0030126 0x1c02e808582ba) (w 0xf4c0f9802880bb 0x48c0208633022a 0x6bc3fb402987fe 0x125c2eb84c30952)) (q (w 0x14a439789650ae2 0x28241bd815f006a 0x2ae1ff831108f2 0x50403d81270601) (w 0xd341ac85650232 0x10c40d780090fee 0x1cbc39f8001037a 0x14a40cd83ff0ae2))))))) (w 0x57c014803509ce 0x16c50480ab019e 0x17407a80190126 0x14c0070006))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,231),(1,1761333),(2,14362550358),(3,123153624334389),(4,14631420108),(5,118209782112297),(6,12281454644),(7,65289926796041414682812436),(8,122060287959187),(9,140202699579596),(10,9798992004),(11,106114818875444),(12,1278005),(13,968379483135443008),(14,1148557006086848565),(16,123710025187543),(17,707147614802567220),(18,141295700721728),(19,1802455),(20,1139533859348979752),(21,765078984613005925650356674601),(22,1044931881714614312),(23,17114603739),(24,17047003262),(25,738676660283441285),(27,106113879220276),(28,104465886683271),(29,70124560519167615516966952),(30,1157564206884790324),(31,972895730904744068),(32,140204712902876),(33,1139512972588269620),(34,16979828788),(35,1013431976446263453),(36,7305658333200229924999),(38,15237834833441866965079),(39,1261037034399776773),(41,16912449632),(42,106115556941876),(46,1008874489809010713),(47,1008874492761907225),(48,106115557081140),(49,14631420101),(50,123159664861280),(51,7181172760),(52,139101174472756),(53,140202766180448),(54,972861642084851764),(55,9408839363030877872269),(56,1035909834756816920),(57,15101288663),(58,100615448461398),(59,1067469123385524276),(60,97867541930036),(63,103366374359080),(64,1013423726082072711),(65,2231322579062905054601161805733913),(66,138546787131417),(67,118760410341428),(69,7895778467983726665769),(70,2097192),(71,11073388584),(72,16913277052),(73,14362312790),(74,104465886642228),(75,15101255830),(76,139646432968728),(77,1135030266232430748),(78,963856088674517017),(79,14899929294),(80,118208037281844),(82,1153060608465920216),(83,1044954423179378740),(84,76170812957718852141391897),(86,1033125766064871882756),(87,972863841443692584),(88,106115154231348),(90,123155570753623),(91,10537312308),(92,869295344940400692),(93,819690320177823768),(95,138001326964788),(96,31133049948863736691630088),(97,10268876852),(98,1144052858179518561),(99,70124671231164953828556840),(100,12013690932),(101,10000310324),(102,123709689569425),(104,9445881507353959530641),(105,689133765310586932),(109,119687567288493311217205314),(111,77380661420819881385214124),(112,14429659283),(113,10268893316),(114,9371981903127164674076),(115,15100780697),(116,1769512),(118,61147063979166056819113601275800158249),(120,118207634522244),(122,123159664394264),(123,65289926967197446137372713),(124,9371981922918373974080),(126,104465886789684),(128,14161658053),(129,118761014403220),(130,106114751782952),(131,14362001432),(132,972861642286202920),(133,972868239490187410),(136,77077286114673358979735576),(138,1143996227424321560),(139,9445872460014408966196),(141,38387195238923064110817288),(142,139100905914420),(143,106115557187636),(144,103365100077108),(146,118211258556468),(148,12282388532),(150,628943061456390936976918126600),(151,12550823988),(152,17114341416),(153,1908776),(154,11611185204),(155,1035927981732978729),(157,11074052148),(159,100616522227752),(161,139100905775156),(163,77682818935634202425761844),(176,548888),(177,6845628440),(179,7969961814379671470212),(180,106115154288692),(181,1761320),(182,7969943799979484283012),(185,1253416),(186,14563328024),(188,12102523335812036231172),(190,1044926384022028328),(192,869299194305134737),(193,124805576818740),(194,9445881522748464226476),(195,1139529467074682932),(196,8117540254073347932212),(199,1139516820879081524),(201,783716505653289012),(203,869298640253255708),(204,8191178622027387027601),(206,140750441553972),(208,120411020042388),(209,104465886666804),(210,968380034971336758),(211,9372080964727183515735),(212,140204712583220),(214,106115691372596),(216,12819341489),(221,8486321998864073809974),(222,17114554525),(224,123155772538945),(226,103366039601204),(229,12282175540),(231,100616321081396),(233,1843393),(235,202866808307799),(239,140754468184116),(248,633901772974222062692798234677),(250,15570346036),(252,16980385940),(257,572014333119815688),(258,8597155631329501675572),(259,990907379897016372),(264,11946467380),(267,138548733771828),(276,137999716352052),(277,116009483796532),(279,990910679371456564),(281,14832746653),(287,1044942876696543284),(289,120960775823493),(298,572013781887410217),(304,105562780344361),(326,1153045214430691535),(329,118761685418117),(333,1337629569448542256),(343,14905446628856175190060),(355,17114603677),(363,1035913686403563617),(375,684626314707312664),(378,5608377720134768689176),(379,1491011),(384,10268885140),(393,1153060607593480340),(394,12101528030948404568089),(404,1010196854899879905402200621122),(406,1144000075715584025),(408,4685896380920317272089),(413,10920940888539839799313),(420,14647106643980540108804),(427,1008906931979452512),(433,123159329734855),(434,227057674805335),(436,932341889620869256),(456,463918595743858696),(466,69521499201579596099428377),(470,1481698022776799240),(472,4685936913316963606553),(491,4685968447862754230310),(582,1035886745147334704),(584,69825901346903),(600,118757524668425),(604,140204511453359),(670,463918594066292758),(674,1823994134176776196),(675,1842008532686258180),(678,31435871731111196889497625),(696,1153061709319733421),(713,3252549),(720,32039854985043497856811012),(722,14610298737421724516418),(723,869295345343234198),(724,4685909891719199383574),(736,33249260505569136455524390),(743,69825901232195),(753,1139534415280095380),(775,11363487112520941248532),(828,21104029996760417319555382555177254953),(876,17114833112),(894,572014333119815728),(903,1900759),(912,138003475005588),(919,140204713017564),(922,141295566454848),(926,141295700901952),(929,463924094242095191),(934,140200014921878),(953,1139529467074683033),(957,17114833128),(972,38387195238940657437827113),(995,3578983638010448625672),(1017,105563586043929),(1041,15101255873),(1054,84122774044726),(1072,3837386676580274069545),(1082,15101264065),(1090,118759537975444),(1100,1657456061760471088),(1125,12101532530699875459097),(1128,76170591758970140002320532),(1137,85772108308545),(1148,1144052858851360960),(1154,17181630617),(1161,1139534415279980692),(1163,17114603673),(1164,17114529985),(1171,8486475169637499846790),(1197,16980304065),(1202,227054990180374),(1207,100617260425255),(1218,2072801),(1225,1139548160517439645),(1240,3800421130838347161622),(1245,16980386007),(1246,14899929223),(1257,8486186890875252695064),(1262,138554371571901),(1282,1135007721545826428),(1284,69825901371479),(1292,16980443361),(1320,4685909891718998056985),(1328,463918594066292761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2544196 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2f41e98109015d 0x6402e80290c62 0x13c2c981788053 0xde42ac85970b4a) (w 0x1bf41c889650822 0x164188847b0922 0x6142eb8898806b 0x1cbc2b88965092e)) (q (w 0x1ad401a86fb0a52 0x1bd436a831114c2 0x86c00086f308f6 0x14c1ff80030126) (w 0xd942eb80ec806b 0x1014208819903ca 0x142c24886fd025a 0x1bcc23d86d50436))) (q (q (w 0xb5400e404f80b2 0x416d804f0df6 0x33c06a86b500a6 0x24c00c805f006a) (w 0x7600380290006 0x42d488850d6d 0x13e0678300806b 0xc4c2948703006a)) (q (w 0x4315807107a6 0xffc00180f50246 0x90c0b640358032 0x45435e83d30ee6) (w 0x16e1ff81230c66 0x259424b85d70991 0xdec4d8805b0e5e 0xffc10d83111412)))) (q (q (q (w 0xabc430405d88f6 0x14405685450c1e 0x36406080d70056 0xc4423d81610436) (w 0x75c264402b86f6 0x1043978405092e 0x123402e802b00b6 0xd423d8a0906f6)) (q (w 0x64091800107fe 0x3d4014821b0126 0x1e0038003003a 0x2f44d888850d75) (w 0x4380831107a6 0x1c31880bd009e 0x24c00c8029003a 0xa340f840038006))) (q (q (w 0xf3c29983f9014a 0x2440fc80bd1432 0x1b0a001c0190006 0x74c363400783a6) (w 0x173c04140198002 0x1244202843d06ea 0xeb4192401d8956 0xe26c80028053)) (q (w 0x400cc0190de5 0x3cc11c85a68057 0x1061f18328806b 0x13e48981010bc5) (w 0x85c001803d1209 0x50c4c9403d8006 0x50c03b405b8006 0x183202dc00300b6))))) (q (q (q (q (w 0xc3cc815f00da 0x17e00181ca80bb 0x41e9805d0376 0x17600181730186) (w 0xc411581470241 0x1741e984e10db2 0x17600180050186 0x90c0c4805b0101)) (q (w 0x13c48985e30e42 0x17403283d107e6 0x1cf2027c0030186 0x13840b180b51412) (w 0x1402783d303f2 0x3fc0618217007a 0x84450240058006 0xf600181290e9a))) (q (q (w 0x32027c1510c79 0x574366405b8006 0x17602980050c62 0x193c0cb80b70409) (w 0x18c41c5870f02a2 0xc1e28053000a 0x2e005816680cb 0xa4a02ec06500b9)) (q (w 0x26ec31440658196 0x5d4310818711c6 0x1741c583a9000a 0x61c3f940718006) (w 0x1de00183c50716 0x1dc4dd81c10d89 0x1403883c5030e 0x256c001805d0716)))) (q (q (q (w 0x12c0be405d80ba 0x4c40d340718316 0x17404980850d9a 0x1c0402980050c62) (w 0x142c06240778002 0x2a2029c05300ba 0x18c402e8093007a 0xf603b8001000a)) (q (w 0xf601e80530e11 0x14049800113a5 0x17401e898501ea 0xbd4294811680a7) (w 0x1407a80530c66 0xc01e898500ba 0x47410080c680a7 0x23c094807f012a))) (q (q (w 0x39203bc0030266 0x139203dc50b02a2 0x1b1439a8069014e 0x1ec37986b50762) (w 0x4cc02281f500ee 0x24c0298001011e 0xc01e898500ba 0x282402282d680d3)) (q (w 0x10a03bc0030002 0x8441ab80fd0596 0x1bcc53086b50252 0x4002806900ee) (w 0x261402e809300a6 0xcb2021c003007a 0x298409980450ef6 0x73c3f940458006)))))) (q (q (q (q (q (w 0xc01886bd031e 0x6a40ef804e8063 0x10c02280310a52 0x174049803d00a6) (w 0x298404640318006 0x1bec29481a90d6a 0x14c02189850062 0xc02e8093007a)) (q (w 0x14a40ef82d68063 0x10c01887030de6 0x14000803d130a 0xc01140058006) (w 0xc09d80328047 0x18c11982068063 0x8ac0de81930972 0xce00180c30452))) (q (q (w 0x30201ec0cd008d 0x10e1be80570432 0x1e2022c3630091 0xc03240478192) (w 0x11e00180468093 0xb40be81b10071 0x3ec00a402d827e 0x5c05c80350422)) (q (w 0xc09486450c7e 0x5400989bc802f 0x4e00180e1024a 0x407b80f1124d) (w 0xe60b180358716 0x14e48c80130c41 0x2ec02980390131 0xe6001816b0092)))) (q (q (q (w 0x13cc47c80130221 0xe416d8049000a 0x26f400880148027 0x4c008c0730042) (w 0x4e0ba81070092 0x8bc050803f0465 0x191c010c0030716 0xf14024815d029e)) (q (w 0x461e280490022 0x1ba40a782c70c89 0x3a404586f102ba 0xe600980110d66) (w 0x60c18389dd08a5 0xc00284f3047e 0xf3c0ae86e8807f 0x4600980110072))) (q (q (w 0x47c03081050075 0x5427180a70073 0x4cc02386c303ea 0xee001808f02d6) (w 0xd2010c3c50041 0xb5a01ac3c50092 0x3fc01a86f30042 0xd61e280490002)) (q (w 0x6e411801b012d 0xd61e28049006a 0xf6446880a3001d 0xf7c010809b013e) (w 0xe2c2798435004e 0x3e00283c50092 0x9e37d89190d89 0x6e1e280490035))))) (q (q (q (q (w 0xd400d800f004d 0xf14008803b0026 0x544010863c801f 0x12400786ad034a) (w 0x3e0088013078a 0x83c17480550139 0xf5c15480590236 0xc0c8847b0956)) (q (w 0xdfc14d833a8037 0x6741788609041e 0xaa400d86e90a6e 0x246437884ab07ae) (w 0x4375847b0322 0x4bc06f40218006 0x15409a81c5017e 0xc29880b7006e))) (q (q (w 0x6c378809d004f 0x1b0c01083cf0dd2 0xec00786b30dd6 0x3e00080130022) (w 0xfa008c1570c29 0x23c0b981c1016e 0x29c1e780030266 0xc09980e9011e)) (q (w 0x18ac3cc80f48027 0x954009401b8752 0x44c06980e28043 0x8431580c3021a) (w 0x6a010c0030002 0x401083d3079e 0xf200dc013001e 0x192430680b70342)))) (q (q (q (w 0xcc40a78159080a 0x29440008a610de6 0xe92010c0030562 0x6c5288021079e) (w 0x4c00780010562 0x64425887c68037 0x4dc02240218622 0x403783690112)) (q (w 0x5401ac07d0862 0x1f1c011804b0062 0x8400486330bee 0x64405b81030342) (w 0x33c0218311086a 0x3c009801b0a7a 0x12c3e340218006 0xc440c880c3021e))) (q (q (w 0x33c01080110006 0x46009800f0a7a 0x19440a9806d0c25 0xc061891701ce) (w 0x54c06885f68043 0x14bc01782c70c2a 0x4407a80210c66 0x4600d800f0752)) (q (w 0xcc08680dd0215 0x245c03581570c92 0x4431587030186 0x46001801b0002) (w 0x36c19f80350011 0x8c00a80410e86 0xd242a380b7037a 0x14425686150062))))))) (q (q (q (q (q (w 0x1f1c2e081570096 0x33c06c80d70436 0x644021853d0bee 0x18ac31980f50622) (w 0x441e983cf0c5a 0x3c1d482f7000a 0xc00d80130002 0x3c0098a610013)) (q (w 0x860ae80088023 0x1bcc0a782c70c91 0x6c38180090042 0x20f2004c0010022) (w 0xf4c086811301a6 0xc004861f0186 0x1af200dc15d0023 0x18f41fa82c7003a))) (q (q (w 0x6c35a83cf029e 0x2435b801108f6 0x2600780010026 0x1440dc801f0645) (w 0x262008c5970ad2 0x5cc31081311412 0x12c060401382c6 0x30c036810f04c2)) (q (w 0xc0b189190c42 0x18540ce82ee8037 0xf4c31080270a62 0x26429e80cf0036) (w 0x58c009837b1412 0x4e0018009001e 0xdec2a680710051 0x4c06a831108f2)))) (q (q (q (w 0x29c01f80a3001e 0xc047813301d2 0x6c03d80248037 0x29c01f80b7011a) (w 0x4047813301d2 0xc00780130012 0x3c53080128037 0x4bc0c0401b8036)) (q (w 0xb5c05b8055038a 0x29440ad82a90c1a 0x76001800101fe 0x74381802705ad) (w 0x4c07f801b0d8e 0x4e004800f0002 0x26433c806d04c1 0x1431080c3122e))) (q (q (w 0xf3c0b1831100ce 0xf3c07488750006 0x161d482f701ea 0xf3c00a80390d89) (w 0x3a402380a703ea 0x6e001808f0266 0x6c0078a610009 0x4c00c80090026)) (q (w 0x13a002c0090002 0x3c50486bd004e 0x1ab405d80010d6e 0x3e0018009000a) (w 0x1ab400781d30d69 0x52002c009000a 0x23c03f8047005a 0x2600181290422))))) (q (q (q (q (w 0x5d4083800b01d1 0x3e00181290422 0x52004c1330011 0x4a400540138346) (w 0x3400240198006 0x1d4058400d8006 0x84400480190d86 0xc00680050252)) (q (w 0x5a40a880168033 0x3400c83c50d86 0x3e0018005001e 0x1d34009c0ef0025) (w 0x5e001812905aa 0x2c2000c00101f2 0x3400081ad0026 0x140948211001e))) (q (q (w 0xf1400540018006 0x1a005c0030252 0x2c00086e900b6 0x1409482110012) (w 0x74c31040078006 0x25bc008400f81ea 0xd0404385a1002a 0x165c18a88cb0606)) (q (w 0x1244101804d0822 0x1b3c1888059079e 0x11fc36286bf0d92 0x3400780070056) (w 0x4a410880090016 0xc002805f0002 0x74c1ab80b0800f 0x40948211000e)))) (q (w 0x84400b8003000a 0x180050252 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have good : Claims4 f s2544196 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1166 85),Z2375,Z3901⟩,⟨(R u79 Z344 79),Z1527,(R u124 (R u114 Z2675 114) 124),Z4017⟩,⟨(R u16 Z566 16),(R u101 (R u65 Z1704 65) 101),(R Z3205 u122 122),Z4152⟩,⟨(R u114 Z925 114),(R u56 Z2031 56),Z3572,(R u114 Z925 114)⟩⟩,⟨⟨(R u65 Z62 65),Z1214,(R u79 Z2417 79),Z3925⟩,⟨Z455,Z1547,(R u114 Z2796 114),Z4041⟩,⟨(R Z669 u69 69),(R (R u36 Z1840 36) u44 44),(R Z3259 u123 123),(R Z669 u69 69)⟩,⟨Z971,(R (R u106 Z2166 106) u122 122),Z3661,Z971⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1309 u25 25) u28 28),(R Z2486 u80 80),Z3947⟩,⟨(R u106 Z500 106),(R u79 Z1585 79),(R u56 Z2869 56),Z4066⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1906 37),Z3321,(R (R u79 Z771 79) u80 80)⟩,⟨(R Z1036 u92 92),(R Z2222 u123 123),Z3761,(R Z1036 u92 92)⟩⟩,⟨⟨Z178,(R Z1393 u123 123),(R (R Z2618 u49 49) u59 59),Z3988⟩,⟨Z542,Z1634,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z4099⟩,⟨Z830,Z1983,Z3439,Z830⟩,⟨(R u85 Z1073 85),Z2332,Z3854,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1170 85),Z2385,Z3908⟩,⟨(R Z401 u80 80),Z1533,Z2700,Z4021⟩,⟨Z600,(R u106 Z1756 106),(R Z3210 u122 122),Z4167⟩,⟨Z930,(R (R Z2060 u100 100) u120 120),Z3579,Z930⟩⟩,⟨⟨(R u65 Z67 65),Z1222,(R u79 Z2424 79),Z3931⟩,⟨Z473,Z1553,Z2806,Z4048⟩,⟨Z706,(R u37 (R Z1888 u5 5) 37),(R u124 Z3291 124),Z706⟩,⟨Z982,Z2170,Z3670,Z982⟩⟩,⟨⟨Z139,(R (R Z1337 u92 92) u122 122),(R u114 Z2579 114),Z3954⟩,⟨(R u106 Z504 106),(R u79 Z1589 79),(R (R u56 Z2885 56) u64 64),Z4073⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1932 101),Z3328,(R (R u79 Z775 79) u80 80)⟩,⟨(R Z1040 u92 92),(R u124 Z2255 124),Z3784,(R Z1040 u92 92)⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1482 85),Z2636,Z3997⟩,⟨Z546,(R (R Z1653 u80 80) u92 92),(R u121 Z3137 121),Z4124⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1988 101),Z3508,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1104 85),Z2359,Z3875,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z1189 56),Z2394,Z3916⟩,⟨(R Z405 u80 80),Z1539,(R u101 (R u85 Z2742 85) 101),Z4029⟩,⟨(R (R Z616 u80 80) u92 92),(R u36 Z1773 36),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R Z616 u80 80) u92 92)⟩,⟨Z945,(R u121 Z2102 121),Z3632,Z945⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1265 121),(R u79 Z2428 79),Z3938⟩,⟨Z488,Z1560,(R u56 Z2815 56),Z4052⟩,⟨(R Z721 u80 80),(R u101 Z1892 101),(R u124 Z3297 124),(R Z721 u80 80)⟩,⟨Z988,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3721,Z988⟩⟩,⟨⟨(R u36 Z157 36),Z1341,(R (R u114 Z2588 114) u122 122),Z3960⟩,⟨Z516,(R u79 Z1596 79),(R u121 Z2942 121),Z4083⟩,⟨(R u16 Z790 16),(R u101 Z1937 101),Z3339,(R u16 Z790 16)⟩,⟨(R u85 Z1060 85),(R u106 Z2262 106),Z3792,(R u85 Z1060 85)⟩⟩,⟨⟨Z287,(R u85 Z1493 85),(R Z2644 u123 123),Z4003⟩,⟨(R u79 Z551 79),(R (R Z1657 u80 80) u92 92),Z3155,Z4132⟩,⟨Z894,(R u101 Z1998 101),Z3514,Z894⟩,⟨(R u85 Z1109 85),(R u106 Z2366 106),Z3884,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1199,Z2411,Z3921⟩,⟨(R u65 Z443 65),Z1543,(R u56 Z2767 56),Z4035⟩,⟨(R u79 Z648 79),Z1811,Z3241,(R u79 Z648 79)⟩,⟨Z967,(R u106 Z2152 106),Z3654,Z967⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1277 121),Z2472,Z3943⟩,⟨(R u106 Z495 106),Z1580,Z2852,Z4060⟩,⟨(R u79 Z763 79),(R u101 Z1898 101),(R Z3314 u120 120),(R u79 Z763 79)⟩,⟨(R Z1013 u28 28),(R Z2217 u123 123),Z3756,(R Z1013 u28 28)⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1389 u92 92) u123 123),(R (R u114 Z2593 114) u122 122),Z3984⟩,⟨Z532,Z1601,(R u58 (R u57 Z2953 57) 58),Z4089⟩,⟨(R u16 Z794 16),(R u101 Z1941 101),Z3432,(R u16 Z794 16)⟩,⟨(R u85 Z1065 85),(R u101 Z2304 101),Z3828,(R u85 Z1065 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1511,(R u56 (R u36 Z2653 36) 56),Z4013⟩,⟨(R u79 Z557 79),(R u37 (R u1 Z1672 1) 37),Z3194,Z4139⟩,⟨Z921,(R u56 (R u36 Z2023 36) 56),Z3525,Z921⟩,⟨Z1129,Z2371,Z3896,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1167 85),Z2379,Z3902⟩,⟨(R u79 Z346 79),Z1529,(R u114 Z2677 114),Z4018⟩,⟨(R u16 Z570 16),Z1712,(R Z3206 u122 122),Z4153⟩,⟨(R u114 Z927 114),Z2046,Z3575,(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z63 65),Z1216,(R u79 Z2418 79),Z3926⟩,⟨Z459,Z1548,(R u114 Z2797 114),Z4043⟩,⟨Z671,(R (R u36 Z1842 36) u44 44),(R Z3260 u123 123),Z671⟩,⟨Z972,(R (R u106 Z2167 106) u122 122),Z3663,Z972⟩⟩,⟨⟨(R u65 Z128 65),Z1319,(R Z2487 u80 80),Z3948⟩,⟨(R u106 Z501 106),Z1586,(R (R u56 Z2880 56) u64 64),Z4069⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1908 37),Z3322,(R (R u79 Z772 79) u80 80)⟩,⟨(R Z1037 u92 92),(R u106 Z2250 106),Z3762,(R Z1037 u92 92)⟩⟩,⟨⟨Z179,(R u85 Z1475 85),(R Z2619 u59 59),Z3990⟩,⟨(R u79 Z543 79),Z1636,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4100⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),Z3488,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2343,Z3861,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1171 85),Z2387,Z3909⟩,⟨Z402,Z1536,(R u37 (R u21 Z2710 21) 37),Z4024⟩,⟨Z606,(R u114 (R u106 Z1758 106) 114),Z3211,Z606⟩,⟨Z936,(R u121 (R u106 Z2093 106) 121),Z3614,Z936⟩⟩,⟨⟨(R u65 Z68 65),Z1225,Z2425,Z3933⟩,⟨Z476,Z1554,(R u56 Z2811 56),Z4049⟩,⟨(R Z718 u80 80),(R u101 Z1889 101),Z3293,(R Z718 u80 80)⟩,⟨Z983,Z2188,Z3680,Z983⟩⟩,⟨⟨Z141,(R (R Z1338 u92 92) u122 122),(R u114 Z2580 114),Z3955⟩,⟨(R u106 Z505 106),(R u79 Z1591 79),(R u121 Z2939 121),Z4074⟩,⟨(R u79 Z776 79),(R u101 Z1933 101),Z3333,(R u79 Z776 79)⟩,⟨(R Z1041 u92 92),Z2256,Z3787,(R Z1041 u92 92)⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1487 85),Z2639,Z3998⟩,⟨Z547,(R Z1654 u92 92),(R u121 Z3138 121),Z4126⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1995 101),Z3509,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1106 85),(R u106 Z2361 106),Z3880,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 Z1191 56),Z2399,Z3917⟩,⟨(R u1 Z408 1),Z1540,(R u101 (R u85 Z2745 85) 101),Z4032⟩,⟨(R (R Z617 u80 80) u92 92),(R u36 Z1774 36),(R (R Z3236 u59 59) u64 64),(R (R Z617 u80 80) u92 92)⟩,⟨Z946,(R u121 Z2106 121),Z3635,Z946⟩⟩,⟨⟨Z87,(R u121 Z1268 121),Z2429,Z3939⟩,⟨(R u106 Z489 106),Z1562,Z2849,Z4055⟩,⟨Z722,(R u101 Z1894 101),(R u124 Z3302 124),Z722⟩,⟨Z989,(R (R Z2195 u44 44) u59 59),Z3722,Z989⟩⟩,⟨⟨Z158,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R u114 Z2589 114) u122 122),Z3981⟩,⟨Z521,Z1597,(R u121 Z2943 121),Z4084⟩,⟨(R u16 Z791 16),(R u101 Z1938 101),Z3341,(R u16 Z791 16)⟩,⟨(R u85 Z1061 85),(R u124 (R u106 Z2265 106) 124),Z3816,(R u85 Z1061 85)⟩⟩,⟨⟨Z288,Z1496,(R Z2645 u123 123),Z4004⟩,⟨Z554,(R (R Z1658 u80 80) u92 92),Z3158,Z4134⟩,⟨Z897,(R u101 Z2000 101),Z3515,Z897⟩,⟨(R u85 Z1110 85),(R u106 Z2367 106),Z3885,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z1200 56),(R u79 Z2412 79),Z3922⟩,⟨(R u65 Z446 65),Z1544,(R u56 Z2768 56),Z4036⟩,⟨Z650,(R Z1813 u100 100),Z3246,Z650⟩,⟨Z968,(R u106 Z2154 106),Z3656,Z968⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1280 121),Z2475,Z3944⟩,⟨Z497,(R u79 Z1582 79),(R Z2855 u120 120),Z4063⟩,⟨(R u79 Z765 79),(R u101 Z1901 101),Z3317,(R u79 Z765 79)⟩,⟨(R Z1014 u28 28),(R Z2219 u123 123),Z3758,(R Z1014 u28 28)⟩⟩,⟨⟨Z172,(R (R Z1390 u92 92) u123 123),Z2594,Z3985⟩,⟨(R Z533 u15 15),Z1606,(R u124 Z3095 124),Z4090⟩,⟨(R u16 Z795 16),(R u37 Z1960 37),Z3433,(R u16 Z795 16)⟩,⟨(R u85 Z1066 85),(R u101 Z2317 101),Z3829,(R u85 Z1066 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1512,(R u56 Z2654 56),Z4014⟩,⟨Z558,(R u101 (R u65 Z1692 65) 101),Z3198,Z4140⟩,⟨(R u114 Z922 114),(R u56 (R u36 Z2028 36) 56),Z3563,(R u114 Z922 114)⟩,⟨(R u85 Z1156 85),(R u106 Z2372 106),Z3898,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1168 85),Z2382,Z3903⟩,⟨Z386,Z1530,(R u124 Z2682 124),Z4019⟩,⟨(R u16 Z576 16),(R (R Z1737 u42 42) u50 50),(R Z3207 u122 122),Z4159⟩,⟨(R u114 Z928 114),Z2052,Z3577,(R u114 Z928 114)⟩⟩,⟨⟨(R u65 Z64 65),Z1219,Z2420,Z3927⟩,⟨Z462,Z1550,(R u114 Z2798 114),Z4044⟩,⟨(R u16 Z684 16),(R (R u36 Z1843 36) u44 44),(R Z3262 u123 123),(R u16 Z684 16)⟩,⟨Z980,(R (R u106 Z2168 106) u122 122),Z3665,Z980⟩⟩,⟨⟨(R u65 Z129 65),Z1331,(R u121 (R u114 Z2516 114) 121),Z3951⟩,⟨Z502,(R u79 Z1587 79),(R (R u56 Z2881 56) u64 64),Z4070⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1910 37),Z3325,(R (R u79 Z773 79) u80 80)⟩,⟨Z1038,(R u124 (R u106 Z2252 106) 124),Z3763,Z1038⟩⟩,⟨⟨Z181,(R u85 Z1478 85),Z2626,Z3991⟩,⟨(R u79 Z544 79),Z1641,(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4101⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1986 101),Z3491,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1076,Z2345,Z3868,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1180,Z2388,Z3911⟩,⟨(R Z403 u80 80),Z1537,(R u37 (R u21 Z2716 21) 37),Z4025⟩,⟨(R (R Z614 u80 80) u92 92),Z1765,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z614 u80 80) u92 92)⟩,⟨Z941,(R u121 (R u106 Z2096 106) 121),Z3619,Z941⟩⟩,⟨⟨(R u65 Z69 65),(R Z1230 u120 120),(R u79 Z2426 79),Z3934⟩,⟨(R Z481 u42 42),Z1557,(R u56 Z2812 56),Z4050⟩,⟨(R Z719 u80 80),(R u101 Z1890 101),Z3294,(R Z719 u80 80)⟩,⟨Z984,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3716,Z984⟩⟩,⟨⟨(R u36 Z151 36),(R Z1339 u122 122),(R u114 Z2583 114),Z3956⟩,⟨Z506,Z1592,(R u121 Z2940 121),Z4077⟩,⟨(R u16 Z788 16),(R u101 Z1934 101),Z3335,(R u16 Z788 16)⟩,⟨(R u21 Z1044 21),(R u124 Z2259 124),Z3789,(R u21 Z1044 21)⟩⟩,⟨⟨(R Z191 u100 100),(R u85 Z1488 85),(R Z2641 u123 123),Z3999⟩,⟨Z548,(R (R Z1655 u80 80) u92 92),(R u121 Z3143 121),Z4128⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1996 101),Z3510,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1107 85),(R u106 Z2362 106),Z3881,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1193,(R Z2404 u15 15),Z3918⟩,⟨(R u65 Z434 65),Z1541,(R u101 (R u85 Z2746 85) 101),Z4033⟩,⟨(R u79 Z645 79),Z1808,(R (R Z3237 u59 59) u61 61),(R u79 Z645 79)⟩,⟨Z954,(R u106 Z2145 106),Z3641,Z954⟩⟩,⟨⟨Z88,(R u121 Z1271 121),Z2435,Z3941⟩,⟨Z491,Z1566,Z2850,Z4056⟩,⟨(R Z723 u80 80),(R u101 Z1895 101),(R u124 Z3303 124),(R Z723 u80 80)⟩,⟨(R Z1010 u28 28),(R (R Z2196 u41 41) u59 59),Z3724,(R Z1010 u28 28)⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R u114 Z2591 114) u122 122),Z3982⟩,⟨Z522,(R u79 Z1598 79),(R u121 Z2944 121),Z4085⟩,⟨(R u16 Z792 16),(R u101 Z1939 101),Z3412,(R u16 Z792 16)⟩,⟨(R u85 Z1062 85),(R u124 Z2268 124),Z3817,(R u85 Z1062 85)⟩⟩,⟨⟨Z293,Z1500,(R Z2646 u123 123),Z4006⟩,⟨(R u79 Z555 79),Z1659,(R (R Z3182 u61 61) u64 64),Z4135⟩,⟨(R Z906 u50 50),Z2011,Z3521,(R Z906 u50 50)⟩,⟨(R u85 Z1111 85),(R u106 Z2368 106),Z3886,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 Z1201 56),Z2413,Z3923⟩,⟨(R u65 Z447 65),Z1545,(R u56 Z2769 56),Z4037⟩,⟨(R u79 Z656 79),(R Z1814 u100 100),Z3252,(R u79 Z656 79)⟩,⟨Z969,(R u106 Z2158 106),Z3658,Z969⟩⟩,⟨⟨(R u65 Z118 65),Z1282,(R Z2483 u80 80),Z3945⟩,⟨(R u106 Z498 106),Z1583,(R Z2856 u120 120),Z4064⟩,⟨(R u79 Z766 79),(R u101 (R Z1904 u69 69) 101),Z3318,(R u79 Z766 79)⟩,⟨(R Z1015 u28 28),(R Z2220 u123 123),Z3759,(R Z1015 u28 28)⟩⟩,⟨⟨Z173,(R (R Z1391 u92 92) u123 123),(R (R Z2615 u49 49) u59 59),Z3986⟩,⟨(R u79 Z539 79),(R u16 Z1609 16),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4092⟩,⟨(R u16 Z796 16),(R u37 Z1971 37),Z3436,(R u16 Z796 16)⟩,⟨(R u85 Z1068 85),Z2325,Z3830,(R u85 Z1068 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1513,(R u36 Z2657 36),Z4015⟩,⟨Z562,(R u101 (R u65 Z1698 65) 101),Z3199,Z4148⟩,⟨Z923,(R u36 Z2029 36),Z3564,Z923⟩,⟨(R u85 Z1157 85),(R u106 Z2373 106),Z3899,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1169 85),Z2383,Z3905⟩,⟨(R Z400 u80 80),Z1532,(R u124 (R u114 Z2688 114) 124),Z4020⟩,⟨(R (R Z589 u28 28) u44 44),(R u114 (R u106 Z1755 106) 114),(R Z3209 u122 122),Z4161⟩,⟨(R u114 Z929 114),(R (R Z2058 u100 100) u120 120),Z3578,(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z65 65),Z1220,(R u79 Z2421 79),Z3930⟩,⟨Z471,Z1551,(R Z2803 u120 120),Z4045⟩,⟨Z703,(R (R u36 Z1844 36) u44 44),(R Z3263 u123 123),Z703⟩,⟨Z981,(R (R u106 Z2169 106) u122 122),Z3668,Z981⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1336 u92 92) u122 122),(R u114 Z2577 114),Z3952⟩,⟨(R u106 Z503 106),Z1588,(R (R u56 Z2884 56) u64 64),Z4072⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1911 37),Z3327,(R (R u79 Z774 79) u80 80)⟩,⟨(R Z1039 u92 92),(R u106 Z2253 106),Z3764,(R Z1039 u92 92)⟩⟩,⟨⟨Z184,(R u85 Z1481 85),Z2630,Z3992⟩,⟨(R u79 Z545 79),Z1647,(R u121 Z3132 121),Z4102⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1987 101),Z3505,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1103 85),(R u106 Z2356 106),Z3874,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,Z2390,Z3913⟩,⟨(R Z404 u80 80),Z1538,(R u101 (R u85 Z2736 85) 101),Z4027⟩,⟨(R Z615 u92 92),(R u36 Z1770 36),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z615 u92 92)⟩,⟨Z944,(R u121 (R u106 Z2100 106) 121),Z3620,Z944⟩⟩,⟨⟨(R u65 Z70 65),(R Z1232 u120 120),(R u79 Z2427 79),Z3935⟩,⟨Z486,Z1558,(R u56 Z2814 56),Z4051⟩,⟨(R Z720 u80 80),(R u101 Z1891 101),(R u124 Z3296 124),(R Z720 u80 80)⟩,⟨Z985,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3719,Z985⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1340 u92 92) u122 122),(R u114 Z2586 114),Z3959⟩,⟨Z512,(R u79 Z1595 79),(R u121 Z2941 121),Z4078⟩,⟨(R u16 Z789 16),(R u101 Z1936 101),Z3337,(R u16 Z789 16)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u124 (R u106 Z2261 106) 124),Z3791,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z284,(R u85 Z1490 85),(R Z2642 u123 123),Z4000⟩,⟨(R u79 Z550 79),(R Z1656 u80 80),(R u121 Z3144 121),Z4131⟩,⟨Z883,(R u101 Z1997 101),Z3512,Z883⟩,⟨(R u85 Z1108 85),Z2365,Z3883,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z1195 56),Z2409,Z3920⟩,⟨(R u65 Z441 65),Z1542,Z2753,Z4034⟩,⟨(R u79 Z647 79),Z1809,Z3239,(R u79 Z647 79)⟩,⟨Z959,(R u106 Z2147 106),Z3652,Z959⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1274 121),(R (R Z2456 u44 44) u64 64),Z3942⟩,⟨(R u106 Z492 106),Z1571,Z2851,Z4058⟩,⟨(R u79 Z761 79),(R u101 Z1896 101),(R u124 Z3309 124),(R u79 Z761 79)⟩,⟨(R Z1011 u28 28),Z2205,Z3752,(R Z1011 u28 28)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R u114 Z2592 114) u122 122),Z3983⟩,⟨Z528,(R u79 Z1599 79),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4086⟩,⟨(R u16 Z793 16),(R u101 Z1940 101),Z3424,(R u16 Z793 16)⟩,⟨(R u85 Z1064 85),Z2276,Z3826,(R u85 Z1064 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1501,Z2647,Z4008⟩,⟨(R u79 Z556 79),(R u37 (R u1 Z1666 1) 37),Z3186,Z4136⟩,⟨Z920,(R u56 (R u36 Z2017 36) 56),Z3524,Z920⟩,⟨(R u85 Z1112 85),Z2370,Z3895,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1213,(R u79 Z2415 79),Z3924⟩,⟨(R u65 Z449 65),Z1546,(R Z2778 u50 50),Z4040⟩,⟨(R u79 Z657 79),(R (R u36 Z1839 36) u44 44),(R Z3258 u123 123),(R u79 Z657 79)⟩,⟨Z970,(R (R u106 Z2164 106) u122 122),Z3660,Z970⟩⟩,⟨⟨(R u65 Z126 65),Z1288,(R Z2484 u80 80),Z3946⟩,⟨Z499,Z1584,(R u56 Z2866 56),Z4065⟩,⟨(R u79 Z767 79),Z1905,Z3319,(R u79 Z767 79)⟩,⟨Z1016,(R Z2221 u123 123),Z3760,Z1016⟩⟩,⟨⟨Z175,(R (R Z1392 u92 92) u123 123),(R (R Z2616 u49 49) u59 59),Z3987⟩,⟨Z541,(R (R Z1628 u28 28) u64 64),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4094⟩,⟨(R u16 Z797 16),(R u37 Z1972 37),Z3437,(R u16 Z797 16)⟩,⟨(R u85 Z1069 85),Z2329,Z3832,(R u85 Z1069 85)⟩⟩,⟨⟨(R u79 Z343 79),Z1516,(R u56 (R u36 Z2666 36) 56),Z4016⟩,⟨Z565,(R u101 (R u65 Z1703 65) 101),Z3200,Z4149⟩,⟨(R u114 Z924 114),(R u56 (R u36 Z2030 36) 56),Z3568,(R u114 Z924 114)⟩,⟨(R u85 Z1159 85),(R u106 Z2374 106),Z3900,(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
