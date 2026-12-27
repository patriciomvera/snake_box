import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1335350) (lf 155653) (lf 155653)) (lf 1368103) (lf 14027448519) (lf 16712122600)) (node (node (lf 92918464454789) (lf 14362894422) (lf 92918464454789) (lf 92918464454789)) (lf 16040452263) (lf 1108007568553951382) (lf 3391773)) (node (lf 46732801122309) (lf 103916399665309) (lf 141302345490653) (lf 3440987)) (node (lf 120407194837147) (lf 47833655336967) (lf 1941739) (lf 109960827043856))) (node (node (node (lf 4630618117) (lf 1335403) (lf 4630618117) (lf 4630618117)) (lf 792726454291169416) (lf 5436448785) (lf 208915397443644)) (node (node (lf 112710479126669) (lf 123158724870216) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 121510330736797) (lf 3211569)) (node (lf 117108525670533) (lf 17114325151) (lf 13134568226422340206628) (lf 3424613)) (node (lf 990878240020267148) (lf 8486466157489704943750) (lf 7449927759) (lf 109961363914776))) (node (node (node (lf 1543577607) (lf 1376363) (lf 1543577607) (lf 1543577607)) (lf 1053944579064430754) (lf 5704933395) (lf 17249067233)) (node (node (lf 1187857) (lf 125358687682646) (lf 1187857) (lf 1187857)) (lf 103915996995733) (lf 69825364451415) (lf 3342661)) (node (lf 118207768879251) (lf 581699) (lf 13208364209366475784230) (lf 3539313)) (node (lf 53328528793629) (lf 12175328519692063703106) (lf 1657385143260479568) (lf 13087506460))) (node (node (node (lf 1122313) (lf 1597494) (lf 1122313) (lf 1122313)) (lf 15906218125) (lf 120960574963908) (lf 3547567)) (node (node (lf 12013723795) (lf 139653278580836) (lf 12013723795) (lf 12013723795)) (lf 1531963) (lf 123710025097375) (lf 3391821)) (node (lf 2214797333) (lf 97926681079912863791333380) (lf 128108608659625) (lf 3359103)) (node (lf 1466531) (lf 14027432133) (lf 2056419) (lf 10603749406)))) (node (node (node (node (lf 1204357) (lf 13422362659) (lf 1204357) (lf 1204357)) (lf 10847144907794593103878) (lf 14966972615) (lf 1007707)) (node (node (lf 92919001391241) (lf 15302418532) (lf 92919001391241) (lf 92919001391241)) (lf 8781505959783715618958) (lf 1794139) (lf 3178789)) (node (lf 99516071190675) (lf 103915996946589) (lf 123709958095056) (lf 3375457)) (node (lf 981886983818403986) (lf 98530627489893313900199942) (lf 1941613) (lf 126453501706256))) (node (node (node (lf 9463472261) (lf 17046683683) (lf 9463472261) (lf 9463472261)) (lf 1044931881915941000) (lf 6510223377) (lf 1720444884832075870)) (node (node (lf 918828892453707908) (lf 15772221512) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691405331) (lf 995415378645057692) (lf 3506485)) (node (lf 7822230220957683957892) (lf 12819341489) (lf 1062977070778040516) (lf 3359079)) (node (lf 1302559) (lf 12101532526851584983048) (lf 69826438291535) (lf 125354526933016))) (node (node (node (lf 4765048839) (lf 12080037940) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 14698586323) (lf 3187075)) (node (node (lf 7674638247921714299016) (lf 16644751446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103366241173652) (lf 69825364418591) (lf 3375433)) (node (lf 118208171532435) (lf 1630403) (lf 9076870068535266394278) (lf 3506547)) (node (lf 18143888220177) (lf 1925325) (lf 1657384043480219696) (lf 123155772080156))) (node (node (node (lf 13745036271621) (lf 15033172022) (lf 13745036271621) (lf 13745036271621)) (lf 4228259887) (lf 120960574849172) (lf 3326221)) (node (node (lf 29138736029715) (lf 2031723) (lf 29138736029715) (lf 29138736029715)) (lf 12685107355) (lf 140202699579599) (lf 3391829)) (node (lf 10268885140) (lf 125908377215173) (lf 136904835899593) (lf 3473791)) (node (lf 55528894275589) (lf 14832738501) (lf 1859763) (lf 117658348077086)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 783718705347707014) (lf 16040714383) (lf 17114816731)) (node (node (lf 7379454313395251101828) (lf 1597547) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1369121227842879504) (lf 14967087323) (lf 3211559)) (node (lf 117110136283283) (lf 69823216705591) (lf 1859683) (lf 3490145)) (node (lf 85835946946058649289785356) (lf 113812943986823) (lf 893005) (lf 85772107743256))) (node (node (node (lf 10000375941) (lf 1376323) (lf 10000375941) (lf 10000375941)) (lf 1417379) (lf 123709085556881) (lf 9445881521099734106334)) (node (node (lf 87420906365063) (lf 123159530176596) (lf 87420906365063) (lf 87420906365063)) (lf 1482805) (lf 69825498701915) (lf 3227961)) (node (lf 30238650343447) (lf 12752224432) (lf 1062977070777794724) (lf 3506535)) (node (lf 105014032031887) (lf 128106595147913) (lf 140203773452463) (lf 16644243480))) (node (node (node (lf 13355786375) (lf 117659824472116) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 14698569875) (lf 3293443)) (node (node (lf 1204243) (lf 15033262176) (lf 1204243) (lf 1204243)) (lf 4228309015) (lf 105785658223678075989245982) (lf 3490121)) (node (lf 963853893275631750) (lf 46734412161093) (lf 9076870067985174806694) (lf 3219847)) (node (lf 10625473221738958618640) (lf 1794243) (lf 811091) (lf 15771861020))) (node (node (node (lf 9740205138888510980100) (lf 1925174) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449468967) (lf 52232641372183) (lf 3227925)) (node (node (lf 15944596496389) (lf 17047683198) (lf 15944596496389) (lf 15944596496389)) (lf 4094124085) (lf 8265145767599913156766) (lf 3539285)) (node (lf 1269787) (lf 125908377182341) (lf 1117020816129425608) (lf 85771570872336)) (node (lf 99517145063557) (lf 14832738445) (lf 16712130791) (lf 10604077086)))) (node (node (node (node (lf 873787397950718084) (lf 15301640227) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121808009) (lf 5436465225) (lf 25502367852)) (node (node (lf 42333143965709) (lf 17046683715) (lf 42333143965709) (lf 42333143965709)) (lf 11879686313) (lf 123709890978005) (lf 3244331)) (node (lf 99516071190661) (lf 12819325087) (lf 8634112179769926238370) (lf 3309923)) (node (lf 121506572230797) (lf 127008023109831) (lf 130307497500845) (lf 11275534360))) (node (node (node (lf 13221666949) (lf 14362673238) (lf 13221666949) (lf 13221666949)) (lf 1532079) (lf 1008921229322190992) (lf 9445881518900173848766)) (node (node (lf 113810124955783) (lf 15772319828) (lf 113810124955783) (lf 113810124955783)) (lf 4094074901) (lf 53332690001951) (lf 3350935)) (node (lf 47832446984211) (lf 17181425840) (lf 13208364209916567371846) (lf 3408241)) (node (lf 999903581552459918) (lf 8560226109437932765320) (lf 1076488969238724782) (lf 10940022812))) (node (node (node (lf 11208417415) (lf 15772057652) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 1531270608053633044) (lf 3416479)) (node (node (lf 10134659219) (lf 126459138850916) (lf 10134659219) (lf 10134659219)) (lf 34638307581975) (lf 123710025162959) (lf 3244363)) (node (lf 18143619768341) (lf 55530236715013) (lf 7047274569) (lf 3441021)) (node (lf 417827) (lf 5436448837) (lf 2056439) (lf 10940039198))) (node (node (node (lf 92919001325703) (lf 13423370312) (lf 92919001325703) (lf 92919001325703)) (lf 11879702671) (lf 1540282755446259734) (lf 3522841)) (node (lf 46732801155093) (lf 4094009373) (lf 193520556818464) (lf 3473751)) (node (lf 10404224882845128286226) (lf 1630279) (lf 893035) (lf 11275468816)) (node (lf 125906229502117) (lf 7449747535) (lf 16577781975) (lf 1376419))))) (node (node (node (node (node (lf 155655) (lf 1597475) (lf 155655) (lf 155655)) (lf 56628540203047) (lf 14966989007) (lf 17181909224)) (node (node (lf 92919001325701) (lf 15033172035) (lf 92919001325701) (lf 92919001325701)) (lf 12819226767) (lf 1108003719927611542) (lf 3522845)) (node (lf 83417800140907063963435012) (lf 12685058221) (lf 141302345490641) (lf 3490139)) (node (lf 102814874558611) (lf 56629748359175) (lf 1958123) (lf 116557896908816))) (node (node (node (lf 4630683653) (lf 1925283) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957412) (lf 6510223433) (lf 25502253116)) (node (node (lf 95118293049477) (lf 125357748158536) (lf 95118293049477) (lf 95118293049477)) (lf 3691421747) (lf 1008927827197329612) (lf 3326257)) (node (lf 117110136348821) (lf 140200551866527) (lf 13134550210374361710628) (lf 3457381)) (node (lf 990895282651873428) (lf 1646665) (lf 7449927727) (lf 116558433779736))) (node (node (node (lf 4764803079) (lf 1925288) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 6107619411) (lf 17249018081)) (node (node (lf 44531361882121) (lf 126458199326806) (lf 44531361882121) (lf 44531361882121)) (lf 99517816152213) (lf 52232909938719) (lf 3211591)) (node (lf 87421443301511) (lf 680003) (lf 131407277777063) (lf 3359091)) (node (lf 18144022437905) (lf 1695949) (lf 1657385143260479536) (lf 109961632350236))) (node (node (node (lf 13745036271623) (lf 13422362678) (lf 13745036271623) (lf 13745036271623)) (lf 8707709976289488437388) (lf 120960574963860) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 15772467302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228358203) (lf 140202833862815) (lf 3440973)) (node (lf 10330320810210796666888) (lf 97926681115943859833552900) (lf 136904835915977) (lf 3383707)) (node (lf 1859747) (lf 14832771277) (lf 2056403) (lf 13087522846)))) (node (node (node (node (lf 1335429) (lf 13423108168) (lf 1335429) (lf 1335429)) (lf 96218610196615) (lf 16040714439) (lf 1007675)) (node (node (lf 110511187435657) (lf 15435874371) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 6376087635) (lf 3195173)) (node (lf 117108257235091) (lf 851282596235411612) (lf 140752589668572) (lf 3408225)) (node (lf 1286173) (lf 98531217785703672605851654) (lf 893029) (lf 15771762704))) (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (lf 483373) (lf 123709085573321) (lf 1720444884832075838)) (node (node (lf 1171471) (lf 16644636744) (lf 1171471) (lf 1171471)) (lf 12550840499) (lf 1008927826794610844) (lf 3522869)) (node (lf 1237015) (lf 17248542909) (lf 1062977070778040484) (lf 3408231)) (node (lf 86441664369572614550798358) (lf 12101532530700077023240) (lf 69826438291503) (lf 126454038577176))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 9597689991) (lf 9597689991)) (lf 4094009381) (lf 14295916691) (lf 3195139)) (node (node (lf 936845489248256140) (lf 139652339056726) (lf 936845489248256140) (lf 936845489248256140)) (lf 99517749035156) (lf 69825364353055) (lf 3408201)) (node (lf 118208171532423) (lf 1728707) (lf 8781695141208057757862) (lf 3252619)) (node (lf 53328528777241) (lf 1695939) (lf 1007715) (lf 125354795368476))) (node (node (node (lf 40133315338245) (lf 15301640246) (lf 40133315338245) (lf 40133315338245)) (lf 7449485359) (lf 1761367) (lf 3358995)) (node (node (lf 46730922074131) (lf 2031851) (lf 46730922074131) (lf 46730922074131)) (lf 12819325083) (lf 122609976598687) (lf 3424597)) (node (lf 84122707067016) (lf 117111478853765) (lf 136904835899561) (lf 3506559)) (node (lf 10773132750418740527108) (lf 15906480325) (lf 1728691) (lf 123155906297886)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 1035923583015338118) (lf 8781650092566125265038) (lf 17114816699)) (node (node (lf 1155085) (lf 1925315) (lf 1155085) (lf 1155085)) (lf 11879702697) (lf 16846135515) (lf 3309863)) (node (lf 86321931657349) (lf 34638307647519) (lf 6913040483) (lf 3514795)) (node (lf 10478020867438799962132) (lf 127008023060679) (lf 892973) (lf 86871619387416))) (node (node (node (lf 11074117765) (lf 1597608) (lf 11074117765) (lf 11074117765)) (lf 1532077) (lf 123709085524113) (lf 9445881521099734106302)) (node (node (lf 96217938927759) (lf 125358553464916) (lf 96217938927759) (lf 96217938927759)) (lf 33538661834789) (lf 53332690034719) (lf 3309881)) (node (lf 47830836387863) (lf 140750240579760) (lf 1892455) (lf 3285391)) (node (lf 855771350710796430) (lf 128106595131529) (lf 131407143362735) (lf 139648178307096))) (node (node (node (lf 10134610055) (lf 123157382692916) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 1744981) (lf 3326211)) (node (node (lf 1543675923) (lf 15772418144) (lf 1543675923) (lf 1543675923)) (lf 3691307031) (lf 123710025195735) (lf 3539273)) (node (lf 963857191877664902) (lf 55530505183301) (lf 1908841) (lf 3375485)) (node (lf 1335331) (lf 1925339) (lf 811059) (lf 16644276252))) (node (node (node (lf 84122371432583) (lf 2031670) (lf 84122371432583) (lf 84122371432583)) (lf 7449600047) (lf 1540282755446358086) (lf 3375385)) (node (lf 46731190542357) (lf 4094124061) (lf 1843297) (lf 3359063)) (node (lf 17044376608787) (lf 7822338331541218279556) (lf 1049465172316979368) (lf 86871082516496)) (node (lf 125906229469349) (lf 15906480269) (lf 16712130775) (lf 16644292638)))) (node (node (node (node (lf 1089541) (lf 15302156388) (lf 1089541) (lf 1089541)) (lf 128104984289445) (lf 6510223439) (lf 208915397443644)) (node (node (lf 9887797121270329483268) (lf 17047249022) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686289) (lf 121510733455517) (lf 3309867)) (node (lf 117108257235077) (lf 17114325179) (lf 1876069) (lf 3342691)) (node (lf 121506572181645) (lf 127008023044231) (lf 130307833036972) (lf 98966247473176))) (node (node (node (lf 13221798021) (lf 15033761888) (lf 13221798021) (lf 13221798021)) (lf 1925295) (lf 1728595) (lf 9408965512754617893054)) (node (node (lf 113811198828687) (lf 16644735060) (lf 113811198828687) (lf 113811198828687)) (lf 3557072917) (lf 69825498701903) (lf 3547567)) (node (lf 47832447049751) (lf 17181409456) (lf 13208364209916567371814) (lf 3441009)) (node (lf 999903581552427150) (lf 1044945627757707400) (lf 1144045712696787118) (lf 11275567132))) (node (node (node (lf 13355901063) (lf 16644472884) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 1531270608053633044) (lf 3449251)) (node (node (lf 10403094675) (lf 15301697636) (lf 10403094675) (lf 10403094675)) (lf 11437260579116744491030) (lf 140202833862871) (lf 3260747)) (node (lf 13745439023113) (lf 55531042086981) (lf 7047258185) (lf 3473789)) (node (lf 811043) (lf 7315497029) (lf 2023651) (lf 11275583518))) (node (node (node (lf 110511187370119) (lf 14227767363) (lf 110511187370119) (lf 110511187370119)) (lf 16040468655) (lf 12617996332616565440534) (lf 3277083)) (node (lf 29139004465157) (lf 11658617006051033448476) (lf 1585320401457250336) (lf 3490135)) (node (lf 10404369013426501148690) (lf 47834058006599) (lf 909419) (lf 98965710602256)) (node (lf 125906229436549) (lf 6375989319) (lf 141303956300009) (lf 12080021539))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1335363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137479) (lf 16040730831) (lf 2056315)) (node (node (lf 110511187370117) (lf 15033983072) (lf 110511187370117) (lf 110511187370117)) (lf 16040583343) (lf 1108007568553853078) (lf 3522847)) (node (lf 83418980732527781374738436) (lf 12685058205) (lf 141302345474257) (lf 3211615)) (node (lf 120407194820755) (lf 56630687948871) (lf 1925347) (lf 117657408552976))) (node (node (node (lf 4630814725) (lf 2031651) (lf 4630814725) (lf 4630814725)) (lf 1044928033423917192) (lf 53331750363153) (lf 2089087)) (node (node (lf 112710479093893) (lf 126457259802696) (lf 112710479093893) (lf 112710479093893)) (lf 3557187603) (lf 1008927827197329564) (lf 3391797)) (node (lf 117110136283269) (lf 140200551768223) (lf 13134568226422339960868) (lf 3506533)) (node (lf 990895282651873420) (lf 44535120453701) (lf 8523735119) (lf 117657945423896))) (node (node (node (lf 2617434119) (lf 2031784) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 5839151123) (lf 141304291852512)) (node (node (lf 792713258540826760) (lf 14362173526) (lf 792713258540826760) (lf 792713258540826760)) (lf 103915996881045) (lf 69825364418639) (lf 3227975)) (node (lf 118208171548823) (lf 811075) (lf 128108608413863) (lf 3391859)) (node (lf 53328528793625) (lf 1679555) (lf 1657385143260282928) (lf 116558702215196))) (node (node (node (lf 40133315338247) (lf 14227767350) (lf 40133315338247) (lf 40133315338247)) (lf 1433647) (lf 117112082825364) (lf 3211529)) (node (node (lf 1220629) (lf 16644882534) (lf 1220629) (lf 1220629)) (lf 8254890043) (lf 140202699612375) (lf 3457357)) (node (lf 84122707067016) (lf 117111747322053) (lf 136904835915945) (lf 3408255)) (node (lf 1351717) (lf 15906513101) (lf 2056371) (lf 109961766567966)))) (node (node (node (node (lf 1597573) (lf 14227767331) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 13893165199) (lf 8523833435)) (node (node (lf 110512261177481) (lf 15436636262) (lf 110512261177481) (lf 110512261177481)) (lf 3288719377) (lf 6107586587) (lf 3227941)) (node (lf 99516339626131) (lf 1564735) (lf 140752589668560) (lf 3440993)) (node (lf 33537051025429) (lf 118211393167559) (lf 7315693645) (lf 16644177936))) (node (node (node (lf 11074084997) (lf 12080971828) (lf 11074084997) (lf 11074084997)) (lf 10994736881380318609442) (lf 123709085573265) (lf 1720444884831944766)) (node (node (lf 25840603766799) (lf 139651399532616) (lf 25840603766799) (lf 25840603766799)) (lf 12148170899) (lf 1826911) (lf 3506487)) (node (lf 47830433718291) (lf 17248542897) (lf 1044961022799544484) (lf 3424615)) (node (lf 86441664369572614550765582) (lf 12101532530700077006856) (lf 110621361574202983892762670) (lf 10201423896))) (node (node (node (lf 10134560903) (lf 109963242962996) (lf 10134560903) (lf 10134560903)) (lf 3020201997) (lf 14698602707) (lf 3227907)) (node (node (lf 936845489248256136) (lf 125359358771296) (lf 936845489248256136) (lf 936845489248256136)) (lf 103366241058964) (lf 105784551419033653416149022) (lf 3424585)) (node (lf 711652314142883974) (lf 1859779) (lf 9076843046387410583718) (lf 3449251)) (node (lf 53328528777233) (lf 1794255) (lf 1007699) (lf 126454307012636))) (node (node (node (lf 40133852209157) (lf 15435874358) (lf 40133852209157) (lf 40133852209157)) (lf 4228243495) (lf 52232641470535) (lf 3522835)) (node (node (lf 46731190509587) (lf 17046683755) (lf 46731190509587) (lf 46731190509587)) (lf 9224227824150620029082) (lf 140202699579551) (lf 3473749)) (node (lf 10268885128) (lf 125907571875973) (lf 128108474212521) (lf 3539327)) (node (lf 99517413531813) (lf 13758931085) (lf 1126035161941164210) (lf 125354929586206)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 1712209) (lf 1144052309766652090)) (node (node (lf 15944059559941) (lf 2031683) (lf 15944059559941) (lf 15944059559941)) (lf 97318524493969) (lf 14832853147) (lf 3162411)) (node (lf 99516339658901) (lf 69823216672815) (lf 106993846205060452603936802) (lf 3539297)) (node (lf 10478020867438799912972) (lf 118210990497927) (lf 7315693645) (lf 10200834072))) (node (node (node (lf 13221601413) (lf 13423149128) (lf 13221601413) (lf 13221601413)) (lf 1925293) (lf 1008921229322191048) (lf 9445881521099733975230)) (node (node (lf 113810124972175) (lf 126458065109076) (lf 113810124972175) (lf 113810124972175)) (lf 33538661834773) (lf 53332690001999) (lf 3326265)) (node (lf 30238247673863) (lf 17181425852) (lf 57731273482279) (lf 3342703)) (node (lf 999886538786652302) (lf 1044949476249747652) (lf 140203773255855) (lf 86871887822876))) (node (node (node (lf 11208351879) (lf 125356405981236) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 186922681647172) (lf 3350935)) (node (node (lf 1812111379) (lf 16644833376) (lf 1812111379) (lf 1812111379)) (lf 34638307680295) (lf 140202833862875) (lf 3162443)) (node (lf 963857191810515078) (lf 55531042054213) (lf 7047274597) (lf 3391869)) (node (lf 303139) (lf 1053962173398220994) (lf 679987) (lf 139648446742556))) (node (node (node (lf 92918464454791) (lf 17046683702) (lf 92918464454791) (lf 92918464454791)) (lf 91277957943850287122137102) (lf 1540282755446358038) (lf 3408153)) (node (lf 29138736029701) (lf 4094074925) (lf 53332689952801) (lf 3408215)) (node (lf 32437673631771) (lf 8412634141899923931268) (lf 1117020816129196200) (lf 9663963152)) (node (lf 125905424130181) (lf 1695823) (lf 17114783975) (lf 139648580960286)))) (node (node (node (node (lf 2483101701) (lf 15435874339) (lf 2483101701) (lf 2483101701)) (lf 128104447385737) (lf 44535388905489) (lf 25502367804)) (node (node (lf 95117487743109) (lf 116561655005256) (lf 95117487743109) (lf 95117487743109)) (lf 11879653521) (lf 123709890928845) (lf 3326251)) (node (lf 117110136316053) (lf 12819226783) (lf 59930162520133) (lf 3375461)) (node (lf 121508719730829) (lf 7896134315035445444742) (lf 1957999) (lf 10200989720))) (node (node (node (lf 7231862348606289805445) (lf 15302197348) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532067) (lf 5839167571) (lf 141304358969569)) (node (node (lf 927837190414786694) (lf 139652204838996) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661720085) (lf 53332689936415) (lf 3178821)) (node (lf 47832446984199) (lf 1597507) (lf 13208337187768711561254) (lf 3457393)) (node (lf 18144022470681) (lf 1044949476249747592) (lf 7449976913) (lf 98966515908636))) (node (node (node (lf 13356032135) (lf 139650057355316) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 186922681532436) (lf 3482023)) (node (node (lf 14161191059) (lf 15772450916) (lf 14161191059) (lf 14161191059)) (lf 3691421721) (lf 123710025162911) (lf 3293515)) (node (lf 18143619768329) (lf 55531042021381) (lf 136904835916005) (lf 3506557)) (node (lf 1351843) (lf 5167947789) (lf 2023635) (lf 98966650126366))) (node (node (node (lf 110512261111943) (lf 14228676692) (lf 110512261111943) (lf 110512261111943)) (lf 12819226791) (lf 1108007568553951430) (lf 3293467)) (node (lf 46731190509573) (lf 12685107381) (lf 1585320401457250336) (lf 3359067)) (node (lf 87421711769747) (lf 56630151028807) (lf 876643) (lf 9664118800)) (node (lf 8412490009117514285188) (lf 7449731143) (lf 140754200477928) (lf 12080930868))))) (node (node (node (node (node (lf 1106053) (lf 1597603) (lf 1106053) (lf 1106053)) (lf 10846928735012479320070) (lf 14027448463) (lf 1040507)) (node (node (lf 110512261111941) (lf 15301640259) (lf 110512261111941) (lf 110512261111941)) (lf 16040452239) (lf 9076798001593970114710) (lf 3326241)) (node (lf 86321931657363) (lf 12684992669) (lf 1153045214564942032) (lf 3318163)) (node (lf 981871590655615122) (lf 56630687883271) (lf 2056427) (lf 125353990062096))) (node (node (node (lf 78582687194285503361908741) (lf 2031779) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1044931881915957384) (lf 5436416017) (lf 69826438225983)) (node (node (lf 918828891648401540) (lf 13422649416) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959873587) (lf 1008927827197264028) (lf 3424565)) (node (lf 7822122132367603810436) (lf 1144019321196232862) (lf 128108474179749) (lf 3539301)) (node (lf 990895282651824268) (lf 12101532530700077023300) (lf 8523735087) (lf 123155503644696))) (node (node (node (lf 4764917767) (lf 17047027838) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 14430150867) (lf 3162371)) (node (node (lf 936828446616682632) (lf 15772336214) (lf 936828446616682632) (lf 936828446616682632)) (lf 103366241173668) (lf 52232641437727) (lf 3342663)) (node (lf 118207768879239) (lf 1614019) (lf 9076870068535266394310) (lf 3424627)) (node (lf 53328528793617) (lf 1794253) (lf 1657385142991847472) (lf 117658213859356))) (node (node (node (lf 40133852209159) (lf 14362001462) (lf 40133852209159) (lf 40133852209159)) (lf 3288719399) (lf 990909030104334484) (lf 3178765)) (node (node (lf 15944596496403) (lf 139653412798566) (lf 15944596496403) (lf 15944596496403)) (lf 12819341499) (lf 140202699612319) (lf 3375445)) (node (lf 84122707067016) (lf 125907840344261) (lf 128108608430249) (lf 3441023)) (node (lf 55528894341157) (lf 14027432077) (lf 1859795) (lf 116558836432926)))) (node (node (node (node (lf 1204359) (lf 14228414548) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 14966972559) (lf 8523833403)) (node (node (lf 110512261243017) (lf 1925187) (lf 110512261243017) (lf 110512261243017)) (lf 3288702993) (lf 12765696389844703002650) (lf 3326245)) (node (lf 117108525670547) (lf 34638576148511) (lf 140752589652176) (lf 3473761)) (node (lf 33537319477269) (lf 127007486189767) (lf 7315693613) (lf 139647641436176))) (node (node (node (lf 13221568645) (lf 1376310) (lf 13221568645) (lf 13221568645)) (lf 1433773) (lf 123709085556937) (lf 1720444884026638398)) (node (node (lf 43432789811215) (lf 117661971955796) (lf 43432789811215) (lf 43432789811215)) (lf 12550824083) (lf 53332690034775) (lf 3522871)) (node (lf 17044108140551) (lf 17248526513) (lf 1062975421309026468) (lf 3457383)) (node (lf 87421577519247) (lf 110514274869385) (lf 140203773452495) (lf 15771828248))) (node (node (node (lf 11208302727) (lf 116560312827956) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 14430134419) (lf 3252619)) (node (node (lf 936845489248239752) (lf 126458870415456) (lf 936845489248239752) (lf 936845489248239752)) (lf 4228309031) (lf 105785658228184424664121374) (lf 3457353)) (node (lf 963857191877664914) (lf 1613893) (lf 9076870068535266164902) (lf 3187075)) (node (lf 53328528744465) (lf 1925327) (lf 1007667) (lf 10469859356))) (node (node (node (lf 40133852274697) (lf 876598) (lf 40133852274697) (lf 40133852274697)) (lf 3154436111) (lf 52232641470487) (lf 3178773)) (node (node (lf 46732801122323) (lf 17047576702) (lf 46732801122323) (lf 46732801122323)) (lf 1548349) (lf 140202699514015) (lf 3490133)) (node (lf 10268868744) (lf 125908377247941) (lf 136904835670185) (lf 83572547584016)) (node (lf 125905692598437) (lf 15906611405) (lf 17114800375) (lf 126454441230366)))) (node (node (node (node (lf 1597587) (lf 15033720928) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 53331750412361) (lf 8255283261)) (node (node (lf 24740957921293) (lf 2031811) (lf 24740957921293) (lf 24740957921293)) (lf 11879702673) (lf 9224371956933029675162) (lf 3195179)) (node (lf 117108525703317) (lf 69823216672799) (lf 15504023779) (lf 3228003)) (node (lf 103914386186389) (lf 127007083520135) (lf 7315693613) (lf 10939990040))) (node (node (node (lf 11074183301) (lf 14228455508) (lf 11074183301) (lf 11074183301)) (lf 1433763) (lf 941365585509941392) (lf 9445881521099197104318)) (node (node (lf 96217938911367) (lf 14227955796) (lf 96217938911367) (lf 96217938911367)) (lf 4094074917) (lf 69825498701911) (lf 3178813)) (node (lf 47832447000599) (lf 140750240579760) (lf 56631493189671) (lf 3375473)) (node (lf 999903581552459926) (lf 936859236700815496) (lf 1144045712696983758) (lf 10469269532))) (node (node (node (lf 13355835527) (lf 126455917625396) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 186922681647124) (lf 3391749)) (node (node (lf 82814444134824463330082835) (lf 139653010145376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 34638307680279) (lf 123710025195679) (lf 3195211)) (node (lf 1253401) (lf 46734143692805) (lf 57731273498697) (lf 3416479)) (node (lf 319523) (lf 1679437) (lf 1666398938913718322) (lf 10603487262))) (node (node (node (lf 110510650499207) (lf 13422362691) (lf 110510650499207) (lf 110510650499207)) (lf 11879702695) (lf 1540278906820018198) (lf 3473689)) (node (lf 46730922074117) (lf 4094074909) (lf 193520556818512) (lf 3424599)) (node (lf 50029859676187) (lf 8412670172895966150788) (lf 1117020815994978472) (lf 10939924496)) (node (lf 99517413499013) (lf 5436465223) (lf 17114783959) (lf 1376291)))) (node (node (node (node (lf 4630585349) (lf 15436374118) (lf 4630585349) (lf 4630585349)) (lf 128104984289417) (lf 6510223437) (lf 208915397443644)) (node (node (lf 95118293082253) (lf 117661166649416) (lf 95118293082253) (lf 95118293082253)) (lf 797232803100295312) (lf 123709890928797) (lf 3440943)) (node (lf 99516339626117) (lf 17114325167) (lf 13134568226422340206660) (lf 3391845)) (node (lf 846763051944411276) (lf 8486430125394151096454) (lf 8523735143) (lf 13087473688))) (node (node (node (lf 1105927) (lf 15436415078) (lf 1105927) (lf 1105927)) (lf 1925307) (lf 6107603027) (lf 17249067257)) (node (node (lf 927837191354310790) (lf 123159664394326) (lf 927837191354310790) (lf 927837191354310790)) (lf 11363464594523139899412) (lf 69825498701855) (lf 3227973)) (node (lf 87421443301523) (lf 565315) (lf 13208364209916567142438) (lf 3482023)) (node (lf 18144022470673) (lf 1044949476249731208) (lf 7449944145) (lf 10469425180))) (node (node (node (lf 7305658333200028598407) (lf 548918) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 121510330671253) (lf 3514795)) (node (node (lf 10403111059) (lf 16644866148) (lf 10403111059) (lf 10403111059)) (lf 20938391576) (lf 140202833862863) (lf 3342667)) (node (lf 2214797335) (lf 97926090784102505085681668) (lf 128108608659657) (lf 3539325)) (node (lf 1368227) (lf 12249124497688531337228) (lf 2023603) (lf 10603642910))) (node (node (node (lf 84122371432581) (lf 14362001475) (lf 84122371432581) (lf 84122371432581)) (lf 11745419407) (lf 999917328870719638) (lf 3375389)) (node (lf 46732801187861) (lf 12685107357) (lf 193520556703776) (lf 3391835)) (node (lf 102815008792731) (lf 56630687899719) (lf 1007723) (lf 13087408144)) (node (lf 8412526040113556504708) (lf 7449862223) (lf 17181909238) (lf 442403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ca479c37f08e5 0xb3247ac385096a 0x18b247bc11f03e2 0x23ee18b88f98c0e) (w 0x115247ec43d08e9 0x1bb447fc6190b9a 0x1c8c32d865d0eb2 0xd542ad85250e42)) (q (w 0xc7c120465d8b16 0x159c1dc431b8636 0x240e3ab871e9203 0xfb405349058e72) (w 0x242618282c8920f 0x242e2fb84e908f9 0x1b24486c7630de5 0x244625f88fa921f))) (q (q (w 0x1c2c489c7570ea9 0x13e448bc619122b 0x2f248dc5951233 0x167c315491d850e) (w 0x17742f18630923f 0x248e2ea84749243 0x1202492c43d08ad 0x1d8c3b049278bee)) (q (w 0x18b4495c7531253 0x24b630384c90c3a 0x24be09f81430031 0x24c621e813b08ed) (w 0x11fe23f85dd0909 0x24ce092836b08c9 0x186449ac9130e71 0xc7412049378b82)))) (q (q (q (w 0x144c29c49398632 0x1c2c3ab86809277 0x24f62b786028d03 0x24fe37987630dcd) (w 0x1d0e33187430bad 0x6ca4a0c7510dad 0x1d8c38449438642 0x13f44a3c761128b)) (q (w 0xa640f682209293 0x2536320850a9297 0x1be24a7c3210c69 0x218a4a8c72f0e7e) (w 0x1f6a4a9c873127a 0x25563f987e5127a 0x1c2c4abc7570dd1 0x256e2b6852892b3))) (q (q (w 0x13fa4a2c9450de5 0x257637486590e16 0x1c424afc94508e5 0xe4c24147118e26) (w 0x258e303862892c3 0x18a2375c74d0dd5 0x181c31549658b9a 0x13b41ca848492cf)) (q (w 0x237412044858bee 0x25a60ee81ed03e6 0x1d4a4b5c39508fd 0x4743e2496d8ec6) (w 0x177c164496f8f7a 0x25ce14c824092e3 0x232a4bac36508d1 0x20b24bbc5ef0be6))))) (q (q (q (q (w 0x21324bcc837023a 0x1cda4bdc89d023a 0x25fe394897d8ec6 0x260642d811d1175) (w 0x260e42e811d1179 0xf0434d87070db9 0x17cc2ff4985845a 0x262615682c8930f)) (q (w 0x15bc300498b8222 0xe561ca8018931b 0xce24c7c1ed0599 0x195434e49918642) (w 0x111c231469d845a 0x45408b884e9327 0xf841de496f92de 0x1d5c35249958776))) (q (q (w 0x209c44b80188d4b 0x1c8c39f86ec912f 0x148c4ccc459132f 0x167c2aa89369337) (w 0x11724cec6070b16 0x1c4c377499f92ba 0xe561a483949343 0x268e0ee81df0449)) (q (w 0x1ca24d2c4dd08fd 0x26a638e89a78ec6 0x17fa34dc69b0459 0x25f43b049ab8bde) (w 0x89a4bec62b0ec3 0x8a24d6c567041e 0x5ba4d7c29903da 0x1f8c00c49b1822a)))) (q (q (q (w 0x5140a381410fb2 0x220449787e88fc7 0x1f9a3f1c7e31026 0x24be43e880f125e) (w 0x188a4d9c74d0eb1 0x124c2f649b58b16 0x26e62f88600936f 0x13ea4ddc06102dd)) (q (w 0x22c0b649bd839a 0x2706495861a937f 0x5ba4e1c63f1179 0xfac2cd49c58226) (w 0x27261b4852c938f 0x1bda2a2c5451371 0x272e3b386f78e9a 0x1d3436649cd88e6))) (q (q (w 0xeac4e8c70d139f 0x19324eac4fd13a7 0x1434c89d78e96 0x14b412e859a93b3) (w 0x97411449db8a52 0x1b624eec59b04ae 0x275e1e0800513ae 0x187248bc91709ed)) (q (w 0x18724efc6590eaa 0x278e27f89e1922a 0x14824f2c74b0db1 0x12dc23949e78b96) (w 0x1ba43ab86ca93d3 0x18b24f6c3a713d7 0x195432949ef928e 0x14b412b89c68ca7)))))) (q (q (q (q (q (w 0x19560f9852b0452 0x1c7c22a85d10a3d 0x13da38fc6590dd2 0x12fc4e3c76b0e22) (w 0xd3c29449f19222 0x1c4c37d49f388aa 0x2622356c6ad13eb 0x3fc22b49f7821a)) (q (w 0x27ee2f885fc93f3 0x13fa4fec6070c39 0x280630c89ff922a 0x219a4afc95f09f1) (w 0x162c4354a0385ba 0x281e21184fe940b 0x13e2504c9e109f1 0xb744324a0b928a))) (q (q (w 0x283e3098240941b 0x19e2508c7130da1 0xc1c49c46798cc2 0x13f2509c33b0672) (w 0xd5422a4a158852 0x286607987bc942f 0x117450dc6eb0eb1 0x14b42c4834f0c32)) (q (w 0x173422b4a1d8a56 0x1d643778a1f8c3a 0x1a9c354865b0cbe 0x193c32680048cb7) (w 0x115c49f89e88c9b 0x5fc0db464f887a 0x1aa62c588a28d4f 0x2886426835510a9)))) (q (q (q (w 0x288e435835510c5 0x1dea1edc3db0c31 0x19843574a25884a 0x289e10682408d5f) (w 0x20f2514c58b10a9 0x19843554a2b8b16 0x1aae4ec822c8cc3 0x21d24ecc9d109fd)) (q (w 0x108c1d34a2d85ba 0x1a6634c822c945f 0x1864518ca1b08ad 0x28d62e686189467) (w 0x28de373875308ae 0xf0251cc5cb0a3d 0xbf412046d98db2 0xc2418082409477))) (q (q (w 0x11542e6861c8613 0x28f632c86e90eaa 0x1c3c39ec73f0e79 0x290627f85c9147f) (w 0x290e1aa855b074d 0x18442738181092d 0x29162118a428303 0x1f0a523c9030d95)) (q (w 0x9641644a4981e6 0x1b3e39f86ce9497 0x3e450c4a4d8cee 0x293e4f584589433) (w 0x294621184290f01 0x12529c9570ce9 0xcc2323c6490c8e 0x13e2324c28b05de))))) (q (q (q (q (w 0x161c5074a558396 0x295e5298456941f 0x296630884e70c75 0x198e33186f308ed) (w 0x27a252dc4570dce 0x4cc3ef49e9887a 0x297e25f87e694bb 0x1d72530c3710a59)) (q (w 0x18144f1465f8cbe 0x19643aa861894c7 0x1d560be81a28cb3 0x299623c894509f9) (w 0x299e41c84b7108d 0x2992534c1371091 0x25744fc4a6b8846 0x1841d5495d887a))) (q (q (w 0x29be072845694db 0x29c617b81c11411 0x1202539c58b0c31 0xbd430d4a75888e) (w 0x251427b4a778b26 0x29ee030816494f3 0x25061e089410e09 0x23c0b744d189a2)) (q (w 0x29fe0be81b494fb 0x1ab616d86ad08ed 0x28ea540c75d14e5 0x7345044a3b8606) (w 0x18a43b085c29507 0x2a1e16e8868950b 0x2a2629683eb0a55 0xd543118a1b08a9)))) (q (q (q (w 0x2a3622384649517 0x1872547c7630e39 0xbdc07f89251436 0x7f4128833a9523) (w 0x170a549c2c9006e 0x132423c497d92fa 0x174429c4a9586fe 0x28ea54cc477152f)) (q (w 0x2a6e19c8335052e 0x249254ec0f30f7d 0xa6c18d4a9f81e6 0x24e2550c3350676) (w 0xb1c19a8a9303f2 0x2a8e21383aa9527 0x332552c0bb0371 0x167c3144aa78166))) (q (q (w 0x5d40bb89849553 0x18a43b085c69557 0x294e5298162955b 0x17fa557c74d0ecd) (w 0x145c2a64ab18c86 0xeb2559c5f10aba 0x294c22c4ab593d6 0x261a529c1bd01e6)) (q (w 0x26cc3904ab78c86 0x2ae6292861b1367 0x11f255dc4d908f9 0x23c255ec44d09a6) (w 0x2afe320861d0c0e 0x2b0647e893f08ad 0x2b0e17f83070481 0x14ba562c4e30c69))))))) (q (q (q (q (q (q (w 0x295c0b14ac7869e 0x186c4b6872894af 0x1ca6289858b0a76 0x181c4b6ca310c39) (w 0x14fc4a884769463 0x2b2e0798a309593 0x29361d58a4d02c5 0xb32566c7570e55)) (q (w 0x12a42834acf83ca 0x2b4e20585ba95a3 0x261256aca470751 0x14f256bc5a90b56) (w 0x243c1d44ad98ba2 0x2b762b1860095b7 0x170c56fc74d0e75 0x174423d4ae18e5a))) (q (q (w 0x2b8429d4ae38a72 0x2b96027816c95c3 0x1ca6303859f0e51 0x296e21e837f14b5) (w 0x144c2cf858b15c1 0x5bc01682ca95c3 0x132447d4ae78232 0x26a64d4852095d3)) (q (w 0x14f2482c9050b85 0x1bec2e987130e62 0x2a4a2e9c4770d5a 0x622356c9390606) (w 0x10bc28746fb89ae 0x2bae0bb848e9527 0x116c576ca1b0c41 0x1c863a6872095df)))) (q (q (q (w 0x147a293c5270595 0x1d8c33f4997932e 0x5dc57581930dfa 0x2abc396467f8886) (w 0x2ab63038aac8dfb 0x1cba557c6f908e5 0x2b34374472f8e7e 0x2b3604289c48dd3)) (q (w 0x186a575c0ad1555 0x162c55c4af18b16 0x1cfc3914ab986aa 0x5b401581688e47) (w 0x2bd62ae860095e7 0x2b7c3664af78be2 0x24e413b83388d9b 0x24e256fc3031476))) (q (q (w 0x2be619a833b0536 0x24e414b80b30511 0x2be41818a3b15be 0x2b6656c847695bf) (w 0xeda57dc17f05d9 0x272c47e4afd869e 0xac01682cc9397 0x9f402c82108057)) (q (w 0x2bfe2cf88b48423 0x2c0645a843d1185 0x11dc2918a8f0de5 0x1bce289837f06aa) (w 0x4ec26489cb15d1 0x2a3e028854c9397 0x1b4638986d10755 0x1722581c11d08c9))))) (q (q (q (q (w 0xcc2582c619126a 0xcbc5534b07864e 0x2c262f482c6954f 0xeb20fbc1f71271) (w 0x17a41654b0b884e 0x2c3e18b892c961b 0x2aaa329c6530009 0x6fc0c98195012e)) (q (w 0x2c163038b049623 0xcd2589c4db08fd 0x14fa58ac2ef061a 0x7ec1654b1786fe) (w 0x171c36683aa9633 0x14ea366c4270b3e 0xe5c1de4b1b8a26 0x292e52582ca963b))) (q (q (w 0x55258fc4db124d 0xea2590c009000e 0xbbc5674a4f949e 0xdfc289853c959f) (w 0x167c1bf8ac89647 0x2c9e21e8aca964b 0x53e0a9800f029d 0x49a0a9c9390671)) (q (w 0x1cb2594c00f000e 0x109c3b7472d8e9a 0x2cae13d8a0e8edf 0x8e611782390615) (w 0x1192560c43d1581 0x46c0b78b2d805e 0x197c3114b2f8bba 0x181c55c465f8dde)))) (q (q (q (w 0x1a1635d86848ddf 0x27961e089e50d7d 0x162c2c88b3186c2 0x2cd62f0852e9667) (w 0x283c12083230c69 0x18dc2ec8638966f 0x1fbc09d886c8c6f 0x2ce615681548c73)) (q (w 0x247259dc4c911f1 0xd4483491d8822 0x8460ef8210920f 0x16da30ac5870c29) (w 0xd241d045b78b06 0x16e62c185b88743 0x14621cfc349073d 0xd241ce4519869a))) (q (q (w 0xdde1a38376873b 0xdd21b9c34706e5 0x77c1094375868e 0x16ee2c185ba8427) (w 0x7f22cdc5810b35 0x7740ff41fd83ba 0x2cf62f9860083ff 0x2422569c58315a5)) (q (w 0x75c1034909822a 0x8260eb8208840f 0xd821b1c33f06c5 0xd041c44361867e) (w 0xe2e1a0838a8713 0xd7a0f5c1d503d5 0x15ec2d6435f867e 0x14562be85148b5b)))))) (q (q (q (q (q (w 0x26b2242c14b0909 0x17c456e457d80fa 0x2c8e2ab8b22935b 0x277254ac1331529) (w 0x155457049dd8b02 0x1ca62aa872895c3 0x2afa377c55b0ddd 0x156c55c4abf8c86)) (q (w 0x19fe261867e9573 0x2c92599c5791665 0x15ec56b4b258ab2 0x1b362ac86cc95af) (w 0x12328c6510009 0x195c01340058c96 0x192e33580d6804f 0x8b206bc66d01ad))) (q (q (w 0x1a5c11646578d2a 0x9d634f8274845b 0xf02335c6d50781 0x1b6c1e0466d8dae) (w 0x1a5e36e83c08d2b 0xf7a1e0c6df0781 0x1b941ef469f8dc2 0xf7e37183de8dab)) (q (w 0x123a36bc6ff091d 0x1c0424746db8e06 0x1b7638b8514891f 0x145236fc71b0a29) (w 0x1d142eb45158e32 0x1b8e3a385d68dc3 0x192a2ebc7490bad 0x1d5c013464b8ec6)))) (q (q (q (w 0x1a7e3ab869e804f 0x1b8236bc7570dad 0x1cfc36a46e18eae 0x1b8e3a686e28dab) (w 0x1a0a36dc7130db5 0x1aec06b46838d76 0x195e3a7865681af 0x1a2a335c74f0cd5)) (q (w 0x1d44002468b8ea2 0x8b63a8822c800b 0x19c2336c7510cd9 0x1d2c34646718e96) (w 0x1ac63a586b08d1b 0x1b1235dc74b0d7d 0x1d2c36e46bf8e96 0x1a5639986948d8b))) (q (q (w 0x194233ec7070cf9 0x1c1c34b46518e0e 0x1a3e35c868e8d2f 0x1a1a334c6b90cd1) (w 0x1ae435146878d72 0x1ad635c86b48d47 0x6235cc8930031 0xd2c00c43cb8796)) (q (w 0xd1e1a380188697 0x6236ec8030031 0xcf400c46e59122 0xd261a48018867b) (w 0x621a6c34d0031 0xf4400c43c5878a 0x1bfe419801887a3 0x62380c8890031))))) (q (q (q (q (w 0x21f400c470390f2 0x1c4e44d80188e0f 0x6238bc8810031 0x223400c471990c2) (w 0x1cce3cf80188e37 0x6239fc8850031 0x1dfc00c47459096 0x663e080188e8f)) (q (w 0xf5200bc01707a9 0x341ea4749900e 0x4e00983d4801b 0x1ae21eac8230e91) (w 0x78c28c46b99046 0x74e0e986dc8a33 0xcf236ec8210dc9 0x78c1a6433d900a))) (q (q (w 0x1b7e0ed86de869b 0x1b1228ac1db0a29 0x1fe437f46c583b6 0x1bfe40d87008dcb) (w 0x1c1a380c80b0e05 0x20ac3894703901e 0x1c4e40987168e0f 0x1c6a38bc8010e31)) (q (w 0x1e5c3994719903e 0x1cce40b873e8e37 0x1d1a39fc7fd0e89 0x1ee400c47458eee) (w 0x1d1e19f8b328033 0x1bca32ac56b0ca9 0x162429746f38aae 0x292c01681fc8e93)))) (q (q (q (w 0x5c44b474b8596 0x1d36475800d0026 0x2ba432cc6590ec9 0x7fa3a7c58b0c0e) (w 0xb2a3a8c22504a2 0x1b923abc1f3055a 0x215a3b1c10b0236 0x19323bbc84d06fe)) (q (w 0x11d423c84450702 0x26420e869e8eff 0x22b220ec59506a6 0xd1a34fc8e106aa) (w 0x5cc325479f8896 0x6ac57581ac8c97 0x2caa057c1ad015e 0x1f0631b87b984a6))) (q (q (w 0xc8419c83350c6a 0x1482401c5f709da 0xc7c19c48078e46 0x20ce01b82c69047) (w 0x1862425c6bd06bd 0x244c29088618b96 0x10fc4eb48799206 0x3cc22e487d8882)) (q (w 0x2216079899e9103 0x148a444c9d90759 0x3942e882cd03ca 0x255c481845d08aa) (w 0xa6c14b8240911b 0x22461868330852f 0x224e20d841f0781 0x49a259c4b309f1)))))))) (q (q (q (q (q (q (q (w 0xaac57d41278072 0x1d0633c87409137 0x13e24cfc89309fd 0x12c427c49d7928e) (w 0x21d419087de93b3 0x2bae272874c9497 0x2a24ecc9d9133d 0xfb40544b2b8536)) (q (w 0xc5c25f862e9667 0x2d061c883b6967f 0x242a5a1c12308c5 0x167c29c4b45871a) (w 0x107c27f4b478a26 0x76c29088189693 0x52c4b54b4b83aa 0x1db434281aa969b))) (q (q (w 0x2d462c5851e969f 0x221e19f8345110e 0xbea5a9c60715e1 0xb9432b82fb8d6e) (w 0x1ade2c5887885cb 0x188c30c857f05c9 0xfb401a837485cb 0x69e09181a708ce)) (q (w 0x18aa1f6c57f0c31 0x1a5c268869b05c6 0xbcc305861c89a3 0x2d5e2fb863a96ab) (w 0x2d660a4814b112d 0x9a6134826b0c55 0x2d6e1a1833f08a9 0x2d762fc839308f9)))) (q (q (q (w 0x14f21f6c57907d9 0x147a022c045008e 0x15ec3144b5f8a26 0xe4c2a3457f8afe) (w 0x2d8e223846696c3 0x2d962cb82470c35 0x186a5b3c4471685 0xec1a34a399472)) (q (w 0x279e4f38b6496d3 0x3400b80130dfd 0x2da60ee8b6896cb 0x129a5b5c60f0c55) (w 0x2fa5b6c46507d2 0x1c4a064c0c90786 0x231c00b800d0026 0x27464e883ac96df))) (q (q (w 0x18ea5b8c2ef13f9 0x111c2434b738bc2 0x274e4e984fe96eb 0x18825bbc43f08a9) (w 0x279a5bcc5210b96 0x240c4f3c249048a 0xd641d44b7b9226 0x18644d9851e96fb)) (q (w 0x1a6a5bfc59507b2 0xe4c1de4b81862a 0x11941f483749707 0x240888b8588c6) (w 0x275e4eb88f88013 0x120423e805b0299 0x2e263038a08970f 0x11941f4800d06e9))))) (q (q (q (q (w 0x12c434b4b8b88c6 0x12c436c4b8d8976 0x162c2e44b8f8976 0x2a6c1428a3a9723) (w 0x23ba56fcaf915be 0xb1a5c9c5870c62 0x2e4a5cac1e103ba 0x17941654b938b06)) (q (w 0x27464e884f6972f 0x223644682ef1479 0xb3238fc58b0e3d 0x240c28f4b99860a) (w 0x1f9c56f87829737 0x1e1a5cec80f1172 0x24ca5cfc8dd15be 0x182430c4933888e))) (q (q (w 0x26541bb83ba9743 0x2e964ac845c9747 0x2e9e1de89950871 0xed228cc5850a31) (w 0x11925d4c3bd005e 0x256422b4bab8222 0x20cc1644bad89f2 0x2ebe494862a9067)) (q (w 0xd2a142c2850b71 0x251c3144bb1889e 0x4c43f44bb389f2 0x2ede20285ba976b) (w 0x147a5dcc0f308ad 0x2ef61a98bbb8b2a 0x1152024c0490711 0x147c2e687251342)))) (q (q (q (w 0xe261ec859516fe 0x255c2ca835b11fd 0xfdc29c4b7f9226 0xe9c43b43f987f2) (w 0x32a5dfc341067e 0x13f2014c0cd0052 0x162431140cb897a 0x2f06272847c897b)) (q (w 0x15162a385450a91 0x2b9c3724bc38bde 0x13da5e2c13f0286 0xf1c2524bc78846) (w 0x72c48c44a58956 0x1384215850c8957 0x167c30389369793 0x211c2f7894e9797))) (q (q (w 0x142c249858b1796 0x1054217800d09ae 0x20f45e483a1076e 0x154c2b18569107e) (w 0x5bc01c86430c06 0x50c0a286e5010a 0x2f24a7c843027e 0x2f260db81b50506)) (q (w 0x10bc00b8bcd89ae 0xf345e64bcf8856 0x13842548508979b 0x1b843b24bd1802e) (w 0x181c47c851317a7 0x15a4151883f107a 0x190c301882f0ac6 0x190c19c4bd5861a)))))) (q (q (q (q (q (w 0x2f540d980bd04f2 0x138c41c8847087a 0xf0c5e484ad09ba 0x2f3c4168bcd17a2) (w 0x36c0838109106e 0x1ec04586e50ec6 0x253c579816902da 0x181c54240bd9086)) (q (w 0x244c57842798b3e 0xa2c19c494f8eca 0x211c264858b04f2 0x15a42f78839107a) (w 0x180c2ff89870aa6 0x26b441f80bd0fb6 0x18f44d54a858c86 0x2f364d583269793))) (q (q (w 0xa2c19d82e70472 0x27043154bcf8c86 0x162c423859f0c0e 0x210c5e78ac3063e) (w 0x15a441e830d0ff2 0x20fc145833b05de 0x270632186030ac6 0xc7c41c874f108d)) (q (w 0x210c4e08a3b130e 0xcec2b4883d0ff2 0x190c301828b105e 0x14c05f49c18fb6) (w 0x2a2207c40f0506 0x95401883f10336 0x5b420780c7019a 0x22c286850f02de)))) (q (q (q (w 0xa7c19d40a98866 0x2a45e6823305ce 0x181c4be40a98c86 0x9562cf819b8b16) (w 0x2704054831f108e 0x158c2b4883f107a 0xc3432186030aa6 0x5ba054c0bd150a)) (q (w 0x211205ec0850232 0x1d2c0b740a98152 0x20f2173c82d12f2 0x103e2c4858b0a5e) (w 0x14942e582b70c41 0x2684391875d0a3e 0xd5421e84590dda 0x172c2e88aee8867))) (q (q (w 0x116c2e6862092fb 0x1c9439189a10eb6 0x17c42ff445b8a3e 0x15dc2b986431383) (w 0x17344cc45778152 0x26664be86210a3e 0x147a542c6430c05 0x2a14422486190c2)) (q (w 0x2b8a2bbc57715df 0x13243b386f70e5a 0x211c1bf859f15d2 0x211457b8bc9107e) (w 0x51c41787db1072 0x5b43b1812b0286 0x2a441a883702de 0x27d43b5862a95c7))))) (q (q (q (q (w 0x20bc5648477059e 0xdfc2cf8607087a 0x20fc423812b1072 0x2bdc5e4816d130e) (w 0x2b8c05488350c86 0x2bba2bbc577108a 0x15de2bb8ac98aa6 0x2b8e3ed89cb105d)) (q (w 0x28c2577cbc91089 0x1b325e7c43d05de 0x270441f46cd86fe 0x2be414587790d9a) (w 0x1fe44218bcf0676 0x2114321883500c2 0x15dc054816901ca 0x2f142ef85fe9383))) (q (q (w 0x1be43678aa2978b 0x1bba5e7c37f08ee 0x162c21982b90576 0x2f3c41f8af7107a) (w 0x20d40308bc5105a 0x1de4095843d0152 0x13409f86e500fe 0x10ce42285771382)) (q (w 0x10cc377c6431089 0x1441cf443395c6 0x10cc55b88389383 0x2b8e2de86188867) (w 0x2a3a219c4331089 0x2b242194a8f809e 0x10cc57788468867 0xb9c2938b028867)))) (q (q (q (w 0xb9e41b882d12f2 0x4fc17b8b0f0fb5 0x13424f86e50f76 0x10da293c16908c6) (w 0x143c285840307c2 0x149c3b1845f00e6 0x261c41c8b2f0bba 0x17fc41785ef108e)) (q (w 0x79433082be8a4f 0x1874207875f12f3 0x1de430384271796 0x1d8c3dd807305ee) (w 0x1184232849f01ca 0x20fc17382a30a4e 0x17bc2f88847105e 0x154c2ed85dd0bbe))) (q (q (w 0x21143218a850bfe 0x20d42bb8433106e 0x12b40da40a98152 0x10940c984fb02e2) (w 0x1cc41a8779039a 0x50c0b6807b0096 0x24a438889110fb6 0x1d7c3a9875d0d06)) (q (w 0x26aa173c6070c3a 0xbdc17344338c7e 0x2114219884705cf 0x1d8c07280a91076) (w 0x149e41781170f76 0x80c10280270d55 0x1abc0cf82db0126 0xae43b687650f76))))))) (q (q (q (q (q (q (w 0xbc417a82f7056e 0xc5c49688f905de 0x34409f80df0fb6 0x20fc372834f0546) (w 0x211c5338839105e 0x17742f88b2f08ca 0x1fdc30085ef167a 0x2a441d88411062)) (q (w 0x5a4026812b00c2 0x11d2068c52702de 0x245a17ac709121a 0x111c5338607081e) (w 0x1de423284250bce 0x1fc016802f106a 0x10cc423816f010a 0x20d421189d08aef))) (q (q (w 0x299c232834f0766 0x15dc37281410896 0x211406885530866 0x5bc0b48061009a) (w 0x346054883b0a4e 0x299a1d9c91509f5 0x173423a45278866 0xbd617a84f88aef)) (q (w 0x23e430389df0ec9 0x28223b1c2f70d57 0x1fc0b7492d8b9a 0x2b2608386e493a3) (w 0x24a423a82d10c59 0xae422b42d1921a 0xb443a986e70c3a 0x211c168c43d0c0e)))) (q (q (q (w 0x20ec42285270866 0x20e406888370152 0x1445644527905e 0x5b457981690906) (w 0x291441a4ac9828a 0x20fc57b8393107a 0xde425686290b3e 0x1b9422784830902)) (q (w 0x1f6c0a282e715e6 0x1d6449489cf1222 0x3fc17b861d0ea6 0x18fc4238607106e) (w 0x13da173c5f3130e 0x144385847f095a 0x39422b834b12ae 0x2bcc0b4843b089e))) (q (q (w 0x1f6c0a28ac902da 0x1fe441a842313e2 0x1ec1a54a45906e 0x2b240b6844f15df) (w 0x2b2656687f9028a 0x28ac57bc5690c01 0x24443b289130c32 0x1eec5228ac90fb6)) (q (w 0x18fc423860705ce 0x211429385f3130e 0x2a441d80d1105e 0x1b94156890881a3) (w 0xc140b4804d0056 0x2992173c1151362 0x108c25c852786fe 0x344173882c9363))))) (q (q (q (q (w 0x1204204839e85cf 0x17cc2278483148b 0x50c03f86e49593 0x2f160b4816f027e) (w 0x1cc5e7c14302d9 0x16841be853897a3 0x46408486e497ab 0x13fa5e2cbd1178a)) (q (w 0x13fa5ebc5c7147e 0x2f143bc4bd98852 0x2f160e081cd0fb6 0x12f25edc4b911f9) (w 0x4240b444bd85de 0x2626084898897bb 0x1a645c685a71765 0x187430c82f90b22))) (q (q (w 0x2764385891316aa 0x210441887f70c0e 0x1ac42198847178a 0x211416f86b30d6a) (w 0x20ec0ab82e70f76 0x2a6068882d0152 0x5ba068c9b30c45 0xbd2173c169009a)) (q (w 0x1ad650486b38b9a 0x14b24ecc14502d1 0x10541dc4b8d961a 0x191c35e8360978b) (w 0x27fe4ff86228d7b 0x29ea5efc1cd17b1 0x145c2944a7b81ca 0x120a5f0c5890aba)))) (q (q (q (w 0x4443724be3888e 0x3343bc4be5824a 0x11e25f3c4150852 0xb744174be986fe) (w 0x18fc2ff4beb905a 0x2fbe219884497db 0x2fc62f7863f0bf9 0x2fce17f82971425)) (q (w 0x15124f7c9ef09f1 0x2fd62f8855d0a2e 0x20f45fbc59f107e 0x24645d9858b0b3a) (w 0x21145f788470c0e 0x2fee0fc8a2a97f3 0x11e45fec9510a71 0x2fde2ce8bf697ff))) (q (q (w 0x24a45548add107d 0x2b7630386190ea6 0x2aa43b0c7610b81 0x108c48b4c018b3e) (w 0x181c5158add106a 0x2b765f78847108a 0x20fa601c9c71551 0x2b743038c0315ea)) (q (w 0x2bd65f78847108a 0x2bd42118af71069 0x2be256ecadd108a 0x23f441b4af597e6) (w 0xc1416486f70246 0xb74554882d0ece 0x17c441c882f107e 0x57c56e85df0be6)))))) (q (q (q (q (q (w 0x2fe40e587bb0c0e 0x211c42280a90f32 0x9ec5614add97de 0x284c19083350c6e) (w 0x36406e848095f3 0x12b418188330dca 0x37656e8a670be6 0x2fce06c80db036d)) (q (w 0x5ec061822b0135 0x4d4333867b02c6 0x110443e866b0d2a 0x117422b84ff07ba) (w 0x1bac38881950326 0x1d643ae86790d06 0x72c303861d0ebe 0x20cc08f82ef0f76))) (q (q (w 0x24e45f986e50036 0x20c43fb884301ba 0x12c425687f91082 0x12fc3ed882f0976) (w 0x20dc0728add108e 0x30e054879917ca 0x280206ec2970661 0x4d63038429081e)) (q (w 0x210c49c80dd0ef2 0x2b7425f87db0ff2 0x129424b800c8457 0x98c0d880b507ca) (w 0xa6c06e80c5019e 0x72c11581350ef2 0x47c01c80310f76 0xb0416186e50056)))) (q (q (q (w 0x17a42f582ab055a 0x210c5f280c30bca 0x13cc05487990ff2 0x211c25f87db095a) (w 0x5c40c9402b95ba 0x1d7c07981b90d06 0xcac5b887bb0166 0x210c17783051476)) (q (w 0x7dc06e40b58ff2 0x2d441b40c3859a 0x6e40c484951326 0xcac3dd80b30396) (w 0x1b9406183051476 0x2a43cc82ab055a 0x2b7c0158a67095a 0x12fc3ed88430ff2))) (q (q (w 0x31205acadd108e 0x524372802d0066 0xcac19780b30376 0x2d416482cb1476) (w 0x12b43fc884315be 0x211c25f87db14ce 0x18aa019c02b15ba 0x16445fb89850622)) (q (w 0x2bc430f883d0b26 0x1c2c38489131252 0xbbc51d826509fe 0x210441887f71086) (w 0x20bc25d84b10ff2 0x280205ac60715ba 0xab437281fb1456 0x10a405a82c9059a))))) (q (q (q (q (w 0x73c01588470c0e 0x2a43cc80330ef2 0x261c533402b8866 0x1342019cadd0866) (w 0x2fdc30e862b062a 0x164c2c889131252 0x280438587091456 0x1fdc0e7842909fe)) (q (w 0x12ec25888411062 0x2a43cc882f096e 0x211c3038add097e 0x2fdc31540b58866) (w 0x28043848a2b1252 0x6ec186860709fe 0x1de40588a670296 0x211c25f87db016a))) (q (q (w 0x2b74256802b0866 0xb1c5fd8a328187 0x14424385eb0876 0x5843dd809f018a) (w 0x2a43cc85f30396 0xcc196832b0c0e 0x299c0a581bb1272 0xac05a87790162)) (q (w 0x12fc3ed8843095a 0x1fe456e8433108e 0x2f9c03b883481bb 0xcb406e80c30846) (w 0x2d43bc80b10376 0x1f6c0a584ad0066 0x299c0158847097e 0x20da019cadd0866)))) (q (q (q (w 0x1f6c0a5803314ea 0x211c53384bf0be6 0x2b74256802b0866 0xce31f86348057) (w 0x2a43cc802b17d5 0xda4230402b908a 0x2d603786cc80ef 0x1d4a061c06f1615)) (q (w 0x1ca457882cf175e 0x181c2b4883d0b3e 0x24344d38a9881bb 0x4d43a98b70826b) (w 0x37441a837f0b3e 0x4dc1778433108e 0x20fc0548799105e 0x17fc30185530be2))) (q (q (w 0x211432189871072 0x23e206ec02b1076 0x20d454a89f50ed6 0x1f6c0fe84c90ad2) (w 0xb1c356883f04a2 0x180c2ef85f11066 0x1e643fc88430bfe 0xcec5f788470152)) (q (w 0x20e406e8335061a 0x20ec3778845130e 0x1bf4315402b8056 0x6c64cb845881bb) (w 0x2faa0fbc06f1545 0xae05487990056 0x14820fec43d1649 0xbd2115c5130aaa))))))))) (q (q (q (q (q (q (q (q (w 0x188a128c4af0886 0xb062c88a07122a 0x11da195c48b08ad 0x190c28543dd826e) (w 0x118401c8462881f 0x1a1418b81aa8917 0x6ae48884bf0eda 0x13fa24bc0831389)) (q (w 0xab45b444a58396 0x28ba268c2cd0592 0x1b3c19f83410aa6 0x199e2ce8bf48c3f) (w 0x1ab637a895716b5 0xbd2366c1c71429 0x4ec377c4b90382 0x16bc1c785468ef3))) (q (q (w 0x7cc16647998bea 0x1f6e2fc8b608f77 0x20ce00b800d0679 0x120a41dc0610751) (w 0x23c0b5483d8bf2 0x21062fc8960907f 0x18da4b0c36908c9 0x10242414a0189c6)) (q (w 0x17cc24044098902 0x28be04481649457 0xfa623183e908c9 0x5ba533cb6d08c5) (w 0x2a60548a758106 0x2a254cc56f1061 0x18fc4c34add8226 0x2d6e0e284f8964b)))) (q (q (q (w 0x14e25b4c12b02d9 0x15944184b6d8dfa 0x167c5b68aa8975f 0x2db630383450682) (w 0x17f25d7cbaf1115 0x18f631e8be58bde 0x12025f3cbc91131 0x111c5f5c47d00b6)) (q (w 0x52c2434bef8be6 0x2fde02c848297e7 0x158c43b861f155d 0x221a2b1c3430682) (w 0x1e40b6461f948e 0x18c41428634910f 0x2abe1b48528850b 0x12dc5fcc6071551))) (q (q (w 0x300e2f7898c97f7 0x1cb423d82d30a81 0x167c5fd87670dee 0x12dc1a283430682) (w 0x301603c82268a83 0xcc250ac1cf1429 0xa8c3704c079272 0x2d3626e8b4c9813)) (q (w 0x20ca605c3050f75 0x9f419c48338026 0x223c4194c0d8446 0x59e07281669067) (w 0x223e0b680590449 0x2582130c2610b35 0x145c29649618896 0x3046030816c981f))))) (q (q (q (q (w 0x304e20184050c6d 0x143260ac56f1509 0x1ab42394c178c86 0x140443d898710fe) (w 0x12b41a18341093a 0x190c2874501982e 0x2252280c8950a02 0x180c44a46ad8bfe)) (q (w 0x2f9e5f38894982f 0x20cc09d84e10fc1 0x143c256849108f6 0x27d44c3887f0a1a) (w 0x2f9c2cf85390e62 0x217c1a283430682 0x305c2a98501112a 0x140644a8c17175e))) (q (q (w 0x14023f0c25f0b35 0x2faa280c8950c86 0x140c2ff4833889a 0x2f9e2b28600975f) (w 0x1ab4207c505081d 0x1ab62808895175e 0x14e43988a11177d 0xd041d18baf8ab2)) (q (w 0x17bc44c859f068a 0x21da60bc5f11116 0x105460bcc17127a 0x225435688310a02) (w 0x103e44a8501081e 0x1ab42078503182d 0x140420a88951062 0x15ac30f8bbe881f)))) (q (q (q (w 0x21dc21185019062 0x103c44185531532 0x2db4445461f8c06 0x226425b85530ac6) (w 0x103c441861f0c7e 0x17c42a0888a8ac7 0x18fc44c85630c02 0x217c30f840f1106)) (q (w 0x15644878bbe8a83 0xd0c43b842311e6 0x18042a985008ac7 0x14062a0887f0be6) (w 0x2a642a08b3d10fd 0x21da280c5010a83 0x220c28084230a82 0x113c420440f881e))) (q (q (w 0xd042cf8bae8a03 0x1bd22a0c877068a 0xda41da461f9736 0x20c625c84f88d5b) (w 0x225242fc39f08f9 0x1134240440f881e 0x2a6608487569107 0xb2a5b6c10b12c1)) (q (w 0x23c0b64b9b823a 0x60e0c182ec975f 0x2ec244dc3231135 0x17e423f84810736) (w 0x41c08987029763 0x305e13d85ba977f 0x30660f982ab058d 0x151a4b9c29312e5)))))) (q (q (q (q (q (w 0xc544c24c1b8bea 0x9c41034c1d8622 0x1862103c5390a7a 0x57427e4c1f8b22) (w 0x181c5d9415d8756 0x2f562ac8bd49843 0x194a611c6411005 0x1c6a612c0ef0202)) (q (w 0x1ebc0068013002e 0xbae1758188984f 0x30a6215842f0025 0x11362fb844d1781) (w 0x11920dac2eb0369 0x1872175c5dd0216 0x30ae3038bc185ee 0x1094616c1c709f9))) (q (q (w 0x16662cc852e985f 0x16e614384110b71 0x1bca618c56b0fed 0x254423c46f3887a) (w 0x1fda619c37f1646 0x15943fb4c358ade 0x108c4e94c37903a 0x30ee1bf853c9873)) (q (w 0x186261ec1db03ae 0x20642c58b4b1366 0x31062cf853a987f 0x31024b2c96508e9) (w 0x154c620c1db03ae 0x31160f989c89887 0x2d82623c56b0c05 0x311440c4b618a2e)))) (q (q (q (w 0xdca622c80d1012 0x269c29d437387d6 0x312e0728a1c9893 0x20a43038c31187d) (w 0x17cc3008553164a 0x20a4621881c989b 0x17fc2f785f10c06 0x27ec40e4c43934e)) (q (w 0x1c74290822b0aa6 0x76c0ea858b1886 0x30c66188a849887 0x190c6188c431031) (w 0x76421e86e09863 0x26a461e4c4383b6 0x159440c881d0b16 0x30d440487f70ad6))) (q (q (w 0x26a60ed81d50aa6 0x207261acc4d1022 0x17bc2f8882917f6 0x314631f8828989f) (w 0x1c744948c4f0c01 0x76c0ea858b0a42 0x205461a8c4d1022 0xd3c5c64c539862)) (q (w 0x2e3622b845501ca 0x181c628cc510bf9 0x24a43a18c4f18ab 0x76421e8b8d0dce) (w 0x30d4626881103b6 0x20640f98c31102a 0x199c40e4b8d98a6 0x180262bc6291552))))) (q (q (q (q (w 0x1cb461e4c59986a 0x272440e87671012 0x31642ed85f1189e 0x20640f98b8d101a) (w 0x2054626881118a6 0x18a24e4cc351862 0x1fda5c6c607096e 0x31143fb49c99392)) (q (w 0x1d942ac85551886 0x176c2f88c4f103a 0x3134408860718b2 0x272461a8c31102a) (w 0x27245f888289393 0x47453e49c9986a 0x14b41f589dc9863 0x162c5a54c358a56))) (q (q (w 0xbf460c48199032 0x27264e488249697 0x45c15f82f70f6d 0x1fec0ea81d901ca) (w 0x29f43fb41d59392 0x202440686a503aa 0x1524205839c9833 0x22421287748817)) (q (w 0x4fc3eb87f713e2 0xbc40a81d30ffe 0x5bc414804d093e 0x1194219816908c6) (w 0x277c17b87b7104a 0x306440686a503aa 0x27243fd86e10876 0x17020e9c1d903b6)))) (q (q (q (w 0x15ac40c41d58b3a 0x313c40a46a58aa6 0x1e5416e87fe8eeb 0x74e4e487fb03a6) (w 0x1fda3cac1c51061 0x17bc31f85fd0d4a 0x209448186071052 0xf941df41d383a6)) (q (w 0x1f5e1f285288f6f 0x17c44148c411039 0x26343fb47fb8bde 0x202461e8c368fff) (w 0x1cac3fd86010ffe 0x1dd23fdc82503a6 0x154c3008775950a 0x74c3b288250ff6))) (q (q (w 0x1b843b2877483a7 0x7642f788290c0e 0x7660e9843d03b6 0x315c27b85bf187d) (w 0x1c2c30384b7171a 0x2a1440a8c510eca 0x1dd462a8c428eeb 0x20944d481d903a6)) (q (w 0x766201850e83a7 0x74c40885531679 0x74c59e88108eeb 0x74c59288108ff7) (w 0x1cac48186a483a7 0x74c414859f0a76 0x1dd43fd8565103a 0x74e0ed81d70fee))))))) (q (q (q (q (q (q (w 0x299a0ebc1410a01 0x1bf455441db8236 0x74e0e988248a03 0x1b1228ac3450a29) (w 0xd1436f46a5868a 0x9861f98260868b 0x15121f9c4471455 0x17bc01945458be2)) (q (w 0x1b162aa8b468067 0x2e7a36fc00f1591 0x12dc16847759036 0x1fde1498c0c85a3) (w 0x2cf23fdc1cb1109 0x176c2a747ff8ad6 0x112c004454b8a96 0xeec01c8ba28013))) (q (q (w 0x2114046878c8a9f 0x211403e88969013 0x1a6456b86a4901b 0x18a4127827305c6) (w 0x1dac1f6861911f2 0x27d448986e10dae 0x4e406a88fd0dea 0x74c21e840f0552)) (q (w 0x9cc171869881ab 0x186447c8629049e 0x27d4489876b07da 0xe0409e84770dea) (w 0x103c33786710c8e 0xb8c5c046a583a6 0xfb430c88f9049e 0x1bd44fa89130ed6)))) (q (q (q (w 0x93c34c481183a6 0x1d943a9857f0c32 0xb8c18a86e10e86 0x1b6a40ac1d305ae) (w 0xad41e08103031a 0x1dac48986e107da 0xd1440a862d0eca 0x2044239837b06fe)) (q (w 0x4dc32686510ca6 0x74c352840f027a 0x123c0c681788d4b 0x18a417185a50d2e) (w 0x1dac33e83ed11f2 0x27d437b88111226 0x35435288fd0dea 0xd544e5843d081e))) (q (q (w 0x1d0a06ac35106ae 0x4e416b8653068a 0x11d447c838106fe 0x103c486892908e6) (w 0x35422b417983a6 0x5e43a986e70c3a 0x35621e835506ae 0x175c34e858b0689)) (q (w 0xb5c1718315049e 0x15fc30c861d06fe 0x1d74239847511f2 0x1b9c4d0890d1252) (w 0x74c21e80d508aa 0x5e655a845481ab 0x1af20c6c43d06aa 0x4b423b434583a6))))) (q (q (q (q (w 0x88a096c37f088a 0x4dc52d43ed8ad6 0x108c2c589fe891f 0x1d2c03c834a8baf) (w 0x19f60ee85eb005a 0x144c352c37f0a71 0x1b6e13d8bb68d7b 0x1c1a3a5c8dd16c9)) (q (w 0x4a2408c1470282 0x133a40ac00f000e 0x11da267c66d0e0a 0x17445de470586fe) (w 0x20761a284549033 0x244c4ab83db08a9 0x191c337810287b7 0x4644e8410383a6))) (q (q (w 0x20960a08bdc8cdf 0xf2414c11d14e9 0x129c233483184c2 0x22161e283d1068e) (w 0x26a625f84b91195 0x26a43f484b70fe9 0x47433e88849353 0x7343c6467d83ba)) (q (w 0x274610582209393 0x240c489858b16f1 0x119453e83749457 0x1eec16485eb07d2) (w 0x3441154ac9823a 0x2b5e10e816e81a3 0x301433e4b47823a 0x7cc1828829044e)))) (q (q (q (w 0x2d9610c816e8cfb 0x89c33e808f0011 0x19f608e8b6503e6 0x2d1c33e821702dd) (w 0x85e4148ac9023a 0x1e44b989d10481 0xab4533888507a6 0x85c16581e10bd6)) (q (w 0x2b2418182fd060a 0x1ed210bc829023a 0x1dc233ec773039a 0x19f633e81c1038e) (w 0x4c00680170e89 0x76428547718f16 0x13dc4a288fc83b3 0x4e409e81028f17))) (q (q (w 0x9c42e34829826e 0xc84562427184ce 0x25164a48aa8910b 0x224a4c3251549) (w 0x11fa552c1110eae 0x11fa562c05900ba 0x2af2564c04d00a2 0x18a255ec5f90726)) (q (w 0x11d25a3c60d0982 0xe2a5b2c1330986 0x13144c246c78d8e 0x119a5bcc1d30982) (w 0x74c55544678bce 0x2c460e98b109557 0x12323c1d30c8d 0x74c43e400583a6)))))) (q (q (q (q (q (w 0x194e0e9865290fb 0x1942326c1d30c99 0x74c34d465183a6 0x2be0e980ae8d37) (w 0x1a6234ec1d30d39 0x74c32b469983a6 0x8b60e9822c8caf 0xb923bfc1d30efd)) (q (w 0x74c4c242e583a6 0x2e060e98c1c930b 0x23620e9c1d31849 0x1e225cfc5650ad6) (w 0x225a5eec7ab0112 0x2d82606c1070226 0x23c1144b618abe 0x17bc43a4c198ade))) (q (q (w 0x13143174c1d8bfa 0x309621185c68c5f 0x30de2f785f111cd 0x5c00680130e65) (w 0xad40814c3d91a6 0x147406980470dc2 0x11cc47e8023031e 0x115c22a861d0c32)) (q (w 0x1d9c4ab89130dee 0x181c6108b8d0eca 0x34e25b843d081e 0xcea081c6530781) (w 0xb411142b59586 0x1dbc3d0451d844e 0x289e0ef8a268edf 0x31256acad50a3d)))) (q (q (q (w 0xa5e03f8297013a 0x30fe25a84af0db1 0x3b4620c3510205 0x210a621c45501fa) (w 0xcb42fe8c458aca 0x4cc23a4c4d8be2 0x16c35c4c4f8992 0x314e2b0852a98a3)) (q (w 0xb2426885eb1605 0xe2a268c11d05ce 0x2fca1c5c6d90d7e 0x31344754bf38736) (w 0xb340f88842989b 0x12dc06a4c558232 0xc842784c578c0e 0xf4c1e788ef1726))) (q (q (w 0xb2407086b889e3 0xa7a070c2e702d2 0xc9c35c821b17a2 0x3842ef8109058e) (w 0x8d421986030bfe 0xca462a823f0476 0x5ba070c8eb065a 0x210a11ac16d01b2)) (q (w 0x50c5e6429f843e 0xa7c0b682350d72 0x23ac301823f0476 0x162c22d429f865a) (w 0x1d2c1aa851305ee 0xf2449e856b1152 0x23ac2a983d3079e 0xdc08d82251172))))) (q (q (q (q (w 0x20c3e8816f01ca 0x8ec109832d092e 0x38442c829f000e 0x3864218c4d11c6) (w 0x2aba14fc607123d 0x2162193c5850b02 0x26ac477445b85ba 0xcb4186828b04aa)) (q (w 0x15544758c4d11c6 0x116a35ccc4d11c6 0x15ac295887112d2 0x16142c0823f0476) (w 0xf3c1e980e1184e 0x23ac35c88dd0792 0x17cc57b40e19086 0x2fbc223885e8477))) (q (q (w 0x164c4c2423f8be6 0x1ae62b4860288b7 0x18ce31f85ef0c65 0x2f1242fc3790d89) (w 0x46c0b7487186f2 0x38431988ea923f 0x2f2a070c5870b06 0x109c3a589698b16)) (q (w 0x180c45485530ad6 0xf4c1e783c9127a 0x2abe3038a729357 0x231c5c9c37f074d) (w 0x15ac2948b3d069e 0x1d2a5e2c5850b02 0x244c4e78bc5155e 0x109c2e387390e76)))) (q (q (q (w 0xf4c1e783c90ab2 0x26ac475473b8b3e 0xf4c1e7829d0ee2 0x38447788430792) (w 0x12fc01c87e29357 0x2ab40b683bf096e 0x10a42b7808f14fa 0x1cec61e84391152)) (q (w 0xf4c1e787710c86 0x23bc475859f0792 0x5b46288ba6979b 0x23c53e8039046a) (w 0x23ac45485290c86 0x154c2aa855911ba 0x16041e7828b179a 0x384421829d0b0a))) (q (q (w 0x73c5d94bcd9356 0x190c4638c3d096e 0x237447588a90476 0xf3c1e485550ab2) (w 0x2f46303859f07a6 0x2ab425b8b3d16dd 0x30f445484290ade 0xf3c1e486430e76)) (q (w 0x23ac5e8859f07a6 0x26ac5e68c2711de 0x210c14e877101c2 0xf4c1e783c90516) (w 0x38462288e281c3 0x238c2c285830a8a 0x194c36340e181c2 0x38607088ea879f)))))))) (q (q (q (q (q (q (q (w 0x11d2363c11302c9 0x42c0b4473b8272 0x26ae02c8ae48ee3 0x5ae0a0810b02d5) (w 0x2b96125824f0a41 0x2f125e6c14502c9 0x26125e2c4230ab2 0xc40d14bd184e6)) (q (w 0x155412a41a5834a 0xe1c09e8ad884ab 0x7ac346869895b3 0x31362ef82c6984f) (w 0x1cd25fbc05d17ed 0x168c4c247358d3a 0x315661f84f698a3 0x17742ef890914cd))) (q (q (w 0x27ca484c601023a 0x34c3b288dd12ae 0x167c2c0843d171a 0x16142c1854511c6) (w 0x190c469863f11de 0x2f141ba45818c06 0xf2424b8a7d1152 0x1f4408b84651086)) (q (w 0x24242ee88591856 0x22e448989cf0c02 0x2e342c087650ece 0x167c1e98b3d118e) (w 0x190c469854511c6 0x18fc47785850b06 0x11e21e4c7af0c06 0x108c1bf855902ba)))) (q (q (q (w 0xc9c53988dc82bb 0x1d9448986071172 0x1dac388815d1152 0x2e343b386f7139e) (w 0x23f20aec4b70b3e 0x1bdc0ae8c2102be 0x167c25b8b8d0ece 0x57459e88c682bb)) (q (w 0x234c2a288e30792 0x160c31f864311de 0x1a4a0aec6030b0a 0x5720afc2070ca2) (w 0x1c8c28f4327988a 0xf4e1ba84608793 0x161c47784f10c65 0x108c5e544f18b06))) (q (q (w 0x22a42c1c58b0b03 0x1616471815d0aa6 0x1a922c3c30d053d 0x1bdc39688f30ba2) (w 0x18ce25b8b8d0ece 0x13c2328c987118d 0x13cc47785ef130e 0x167c319865089e3)) (q (w 0xc9c471855309e2 0x13c60ae856f1152 0x13c62788bc911a5 0x167c303894f0c55) (w 0xbbc27888ef0ca3 0x38419c833b061a 0x15ac46e832711c6 0xb3c14f40e182ba))))) (q (q (q (q (w 0x3860708842859f 0x15ac2b7858511b9 0x234c31f88ef02ba 0xc9c07088430c86) (w 0x57625b84f681c3 0x291c1d343278846 0x45c0b444f18a3e 0x1a4e50d8a168b0b)) (q (w 0x273455447af8c32 0x5145798bb08fa3 0x174439686a49087 0x167c55487d10ece) (w 0x15c1cf46a586fe 0x12ec2d4862880af 0x216617c89848b53 0x22a630582f10c35))) (q (q (w 0x18da45cc22d0d21 0x22e410448c78c82 0x22e621e83da8413 0x23aa469c2011875) (w 0x172c29d40e181c2 0x238e08b8a7c91bb 0x1932475c0830d8d 0x81456c48ef827a)) (q (w 0xd3c20a83b69213 0x2736080864c929f 0x131423983fd12c5 0x2b66100854c93e7) (w 0xf025e2c60b0c35 0x130426286071172 0xd5c1bd81029843 0xfdc1fe85c09877)))) (q (q (q (w 0xdfc34b851487ef 0xbcc310451586f6 0xe0461d4c458c16 0x104431d4c3b86a2) (w 0x38418d44118376 0x90607082408637 0x284a49cc0e11271 0x38432a4a1381c2)) (q (w 0xc2607083088cab 0x28ea4edc0e113b5 0x3845614a3b81c2 0x54e07081529587) (w 0x2a6a59bc0e1166d 0x3840064a9b81c2 0x2a860708aa0801b 0x5a009c0e10025))) (q (q (w 0x3845c5401781c2 0x2b7e0708ade9717 0x2be257ac0e115e9 0x3844b94af981c2) (w 0x30a60708c2892e7 0xad2603c0e1180d 0x38414b42b581c2 0x3860708a26852f)) (q (w 0x1d0a513c2a70e85 0x182c5134c5985aa 0x316e1458330944f 0x2b3e43c8acf0c45) (w 0xcd217dc65705f5 0xc3c2674c5d860a 0x1c62187cb81130a 0x133e00680170026)))))) (q (q (q (q (q (w 0xce419a82fd12e5 0x1e4c3d383210c82 0x35a62fc7970f66 0x244c5674c6182e6) (w 0xaf615e8622959f 0xc6a631c2011635 0xce419d8c658606 0x28ec18d833498cf)) (q (w 0x319e63382930532 0xaf648982bd10f1 0xc6a49fc93f0e09 0x31a619a833b0532) (w 0xb2a032c0650755 0x1f2a635c1e103ba 0x84a636c6ff092e 0xae43114c6f80f2))) (q (q (w 0x7cc3fb8a3a98e3 0x25cc18e833898e7 0x31d65a587bb1476 0x5400580110e2d) (w 0x31e64b9833098ef 0x7b41558c7b9272 0x20ac07282cd0592 0x1b5604c86d498fb)) (q (w 0x31fe3f68af90f95 0x320618d89730671 0x50c05c81b50375 0x11602282068173) (w 0x303a0dac0890f01 0x10a43be42078ac2 0x320e1c08476981f 0x28643c880ff0f35)))) (q (q (q (w 0x320e09e8c829433 0x1492642c64118cd 0x7cc10345258b16 0xdfc28984f0840f) (w 0xbfc1838c80990f 0x3206320830798d2 0x322608381130e65 0x20044178c810f7d)) (q (w 0x31e60bf8c78905f 0x5a2645c0e502d1 0x2dc02f4c8d820e 0x20bc434405f8416) (w 0x2a7654e879c905f 0x3212647c1e50a41 0x182436b4c9198d6 0xa961528c608daf))) (q (q (w 0x318625b815909f1 0x324e0dc8053036d 0x324a63dc17f18f5 0x68a649cc7b1272) (w 0xa740534c9598f6 0x32540cf833107e2 0x2f3a053cc7b1272 0x25cc1144c7b80f2)) (q (w 0x32560f98b4b0ada 0x325e03c814302c9 0xcd419d82991271 0x326e4b981529933) (w 0x327616682190661 0x7aa620c3571881 0x3dc3294c9f8b2e 0x169c31540eb81d6))))) (q (q (q (q (w 0x328e53e88629943 0x892652c0830e01 0x31e2653c20f0ac2 0x45453e4c799586) (w 0x32ae1498ac29953 0x2bb64fc82f715d9 0x32b638289511645 0x102e2b2840b0a99)) (q (w 0x15262a68ad30a91 0x32be3e980f30f61 0x162c289861f0e09 0x32c62b586008c3f) (w 0x1eca418c8310a61 0x1ec2659c7d501e6 0x3cc3d34cb582d2 0x25443624cb78f92))) (q (q (w 0x1c4463088fc9973 0x286c5394c6193ea 0x93c17d4a1b942e 0x187430c82e304e6) (w 0x93e30388f912c6 0x14fa4b1c2ef1505 0x1bf62cf829f0dfa 0x2872541c5b90371)) (q (w 0x14f465dc5cb0a22 0x1ba637486c48a7b 0x215a65ec56513f5 0x199e55486290cce) (w 0x225a49ac93515e1 0x32ba65fc13f0286 0x330651980e514fa 0x1dac30e818f049d)))) (q (q (q (w 0xbd437a89f51226 0x10f425b8ac111fa 0x263c053418f8c0e 0x882053c30511ee) (w 0x794649829900b2 0x1c8c47e8525095a 0x1b9c376804d121a 0x39406c845902a2)) (q (w 0xc1447b8cbf014e 0x4ac2358827087a 0x181c21e8a1a849f 0xcd428183b68a4b) (w 0x16c4a589391926 0xd3c0a8880d00b2 0x29c12788f701b2 0x209c23583051952))) (q (q (w 0x162c29288ab1982 0x10f4095818f11aa 0x21cc4e587f30c0e 0x93e2c58a3282a3) (w 0x209c21e80a701ca 0x21cc4e587f30c0e 0x20fc50b88aa8a07 0x1d640728caf0dd6)) (q (w 0x140c2c58a731466 0x54621e860702a2 0x10c621684310e99 0x226a281c6cf1075) (w 0x321241dc241141e 0x20fe0a888f1104e 0x20ea44dc13b17b5 0xc8419882990526))))))) (q (q (q (q (q (q (w 0x1adc37a494b860a 0x12e416688fd03ca 0x252c0a787f3022a 0x11ac413812b060a) (w 0x71465a414f91aa 0x12e456082f501ca 0x53c4a587f30276 0x21cc21e883f11aa)) (q (w 0x53e0a888f1104e 0x22ac3d880bd197d 0x19bc65f816c817b 0x6343c687b100c2) (w 0x281c27a81cd0396 0x223437a870b11fa 0x19be46a88ab06aa 0x1d643758a6f02dd))) (q (q (w 0x162c19882ef0c46 0x1e3440487b1053a 0xc843e981cd0396 0x3340598a3a911b) (w 0x10a43c6829d0662 0x29024c7c827082a 0x23c4c789ff0c92 0x13fc1bc894e8c93)) (q (w 0x1c8c38584770a3e 0x255c2e5890d00c2 0x28cc51b8a570dda 0x192465787b108ae) (w 0x10f4337888d0b16 0x192619088d50fa6 0x464337c887112d 0x1ec40b48109111b)))) (q (q (q (w 0x1926324812b026e 0x19244a7c7790fe5 0x53c3e9883f11aa 0x21cc21e815111e2) (w 0x22ac05e8bae829f 0x546270874c817b 0x46416289d1112d 0x2f2162c1650212)) (q (w 0x1e444b40bd82ae 0x5a416281090232 0x1926273874c858b 0x20fe21e893f142d) (w 0x32bc0e280a70fe5 0x10f456082f501ca 0x88249fc7b1104e 0x18ec041828104f6))) (q (q (w 0x274664b8325112e 0x325c0b28083112d 0x2f6e08a80a694df 0x1bac654cc831885) (w 0x28c43a98759121a 0x1eec63a82ef157e 0x2c246294abf887a 0x296c177858911ca)) (q (w 0x2afc0728a311466 0x1f4c06a84c50982 0x272c3f980bd17b6 0x10f464288f10c0e) (w 0x302a55fc1f3104e 0x263c3c54c53822a 0x274465f84ad0106 0x179418f88d502d2))))) (q (q (q (q (w 0x32fc08c8b190bbe 0xc841988a3b058a 0x314c3e986ef0fe6 0x2afc46a818f11e2) (w 0x25cc0f9843d1532 0x3252162c8271696 0x43447b8827101a 0x263e0f98305059a)) (q (w 0x2874247856111c9 0x181c072898f1156 0xc1447882cd1612 0x209c46f81f3190a) (w 0x14bc1568126931f 0xbbc1668b09058e 0x114c519861d0b12 0x181c64288f0824f))) (q (q (w 0x115c4d0875d024e 0x209c21e898f195e 0x49e3d888df03e6 0x1c2c64a8a071155) (w 0x115c52b895700c2 0x252c3e98caf0396 0x24fc47884b90fe6 0x1ec409388d5031e)) (q (w 0x21cc207843d058a 0x49e0a788df104e 0x1ec454c888d14dd 0x4ac09d81370fe6) (w 0x53c46f8873024e 0x159c1cb854e824f 0xb1609c8c40829f 0x325c446c13f0e2d)))) (q (q (q (w 0x187249fc11502d2 0x125c49f46938d26 0xb2c1738b38927f 0x24fe08a893f02d2) (w 0x190c1778c4d0bfd 0x21d4303843d0d26 0x79432e46939792 0x1a4e43186931297)) (q (w 0xf224c7c1151731 0x285c50d86ed0b96 0x10f41e4c3550b16 0x286e1568ca493a3) (w 0x394165816f05ce 0x22b435486071466 0x2f2428d843d13a2 0x2afe49c833494df))) (q (q (w 0x5a4173813f0e01 0x1aa43f28a3301ca 0x10f430389cb0cba 0x19744564b198a36) (w 0x29bc0f281f11632 0x1a4e0938bc90d26 0x1d7428d8a0510c1 0x285c37689a10e46)) (q (w 0x146c21e88631446 0x27dc1778ab894df 0x315c3f58c970e66 0x7944e58607022a) (w 0x2f6c3f24ab983e2 0x1a4c4e5898f1572 0x2ae608a8c6b14de 0x2c662b285b11785)))))) (q (q (q (q (q (w 0xc2441d84b90fc9 0x14444148b1911fa 0x8ac290835d114a 0x1d64375872108aa) (w 0x62c21e8a731466 0x1f9259cc6b70dea 0xab425c8701192e 0xbbc41482c911fa)) (q (w 0x115c22a862306ba 0x1c9439189a10eb6 0x1bd459c85cb0a42 0x22b445086a90d6e) (w 0x7940f681f10cba 0x4546358ab9131e 0x49c207843d0316 0x20a653786930a36))) (q (q (w 0xb2c64b8a1b02c9 0x3943548a329437 0x146c21e8a1b1573 0x258c64e4b398c0e) (w 0x2ae451781650f02 0x2ce40ee81ed1272 0x1f9425b818f0256 0x272c29287c31142)) (q (w 0x149628d843d0c0e 0x8a24b1c0790e0d 0x24dc1298429036a 0x151458c859d0482) (w 0x1d0c28988a50aca 0x2ae617786230ea6 0x23d41e089090ca5 0x22942b28bf09213)))) (q (q (q (w 0x1824484c9091633 0x3f4076835b1572 0x269c375845708aa 0x188c3a98759121a) (w 0xb2c17782a10556 0x10f463582cd161a 0x319a55cc51b0d52 0x1c040088b398c7e)) (q (w 0x2c625edc1090232 0x29cc3ac87210456 0x3b41ad89089633 0x268422b845501fa) (w 0x172c30485210e4a 0x1adc37a872b1632 0x1aa45ed8ab903ca 0x274445687c31142))) (q (q (w 0x103c21e88290a4a 0x29bc349851b024e 0x21ac0f9893e81db 0x4fc3f640fd88d6) (w 0x272c60585258dfe 0x2a643834693822a 0xb9c24b869311c2 0x1a4e08a8bc902d2)) (q (w 0x2c3439980830ca9 0x1fac0f98a99192e 0x286a414c115119a 0x228c3f2812b03e6) (w 0x272c4148c57031e 0xfac2cd4829822a 0x7cc59c88e09213 0x20a408a8c6b131e))))) (q (q (q (q (w 0x3b409380fd0d26 0x97e12f890881fb 0x1eec586852d0a56 0x14f2349c1f30ad6) (w 0x894436820106fe 0x1b9c03c89a7194e 0x39408c84570e2e 0x15ac0f98a990d26)) (q (w 0x14f621e886310d6 0x1eee3a98929053d 0x255c4868ca908ad 0x1c2c38484af096a) (w 0x20a621e84ff12be 0x7043f6863f0ee9 0x18246214775839a 0x255c48984570c3a))) (q (q (w 0x20a4385837b0702 0x2384211877509fe 0x1f2c55888cd18ae 0x1a4c17785df1146) (w 0x1a4e21e82cd0596 0x1e44e58bcf0fd9 0x14aa484c6ff11c2 0x176c296893f86e6)) (q (w 0x2f24484856b0c02 0x1dd4503495f88a6 0x315c4ab88e10e16 0x228c3e588cd08ae) (w 0xcbc639498f887a 0x1e450e82291612 0x286e30388170e66 0x2c2403c805f1475)))) (q (q (q (w 0x1f94095837903c6 0x63c3278a1d0e02 0x181c4e58a1b18ae 0x89446988e680bf) (w 0x193e3838079194e 0x22b2469c56b17e1 0x269c65d88d30c9e 0x15ac02f84570dce)) (q (w 0x42408c895f131e 0x103c21e869301ca 0x49c07680fd0a7a 0x325c292816880bf) (w 0x42448445258fda 0x2f2447089cb0a4a 0xdfc5cf8bf08a4b 0x23843ba84231052))) (q (q (w 0x1f2c29288cd18ae 0x17c0f981f11146 0x49c20780fd0a7a 0xddc1df405f81da) (w 0x153c02e821281db 0x306411282cb04ee 0x17c42ef808f0ade 0x100407640fd931a)) (q (w 0x1fba076cba30786 0x16c0b645259396 0x2e8c07683a10a7b 0x17c432a80fd03e2) (w 0x15bc4c6808f0bb6 0x49c235845300be 0xdfc374845880bf 0x218c4368a2301db)))))))))) (q (q (q (w 0xdfc36240fd887a 0xe9c25782c48c9f 0xdfc47988f50e0a 0x1b82162c43d1906) (w 0x144c362872b0c0e 0x10f41aa80ec8cab 0x3f41828a9c81db 0xdfc4e587e48d27)) (q (w 0x25cc0a985250caa 0xa8415586930606 0x10f463582cd0596 0x1bc3678b0a8543) (w 0x2b7c22c87890dda 0x207c3d5852506aa 0x28ca349c43d114a 0x1a4c07686a90c0e))) (w 0x190c15080e501fa 0x3b602f8127087a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(4,1026937826452086931),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(19,126033025614159698469126149),(20,936845489248256133),(21,168),(25,1148555360644874430),(34,886453928013460644046087569431),(36,12027664488512367419431),(43,1035941177416278159),(47,448185376982367502892182183988),(50,99135754491495030974455815),(59,1031445275242807497),(83,6678482552090996744340),(84,10268868741),(87,3189150858733424164177580376726053472253952017),(90,38387195193896963441631249),(92,549711271537546043973914738823),(94,9150400305011895771208),(97,12101532526851450413073),(100,4219248806174810695723536633364614),(101,12986944721041146249247),(104,486445391383330852),(105,38387453511377586915811352),(106,38387896201704660861001783),(107,130869245464505973024653331),(110,1616862093402554430),(112,1040433780048076967),(117,15089819494548301324294),(118,172127261719525183819693720542533649092548783659196468),(129,262470492037476332790507159556),(147,614072969614363113974894600244),(150,12618036865012607426579),(154,124825649627337670324174870),(167,571997214743888524563037880455),(168,9150598493086273863839),(169,1153018273174143135),(174,1585336894333050960),(175,59485062437019034444379789088444694532),(179,84122706968597),(181,968391028141875336),(188,31435207625812043975131144),(192,9408830389920510238877),(193,75564874335441879278264467),(198,31435797944143150066507784),(199,38387305919405101037289494),(205,4685968447862620012592),(210,990895282651873413),(211,564567156693471051244407005341),(213,38386973688830349721944086),(216,267426484283635822124312592404),(218,7379458821942680289296),(233,15089819494550180372486),(234,1657456061760471120),(235,1040449724912705683),(236,140752589652175),(237,67707889638217550969118853),(245,1315079681447600132),(251,12101532526851584630801),(254,38387195193903562189226006),(255,1026919682631049348),(259,1040457421158785193),(260,32040297616812779986280454),(264,105014636109975),(265,126455515504774),(267,1008923426667438233),(277,1603340847884836900),(278,1769972931565568044),(282,10268860552),(284,103915929854108),(285,136904567349449),(287,75264118773201901591314632),(288,102266259734690),(295,549494685581328404),(296,436899197472735254),(298,572013784303386672),(303,15906414781),(304,1941645),(308,1720444884831576111),(312,1657381842846081063),(314,126941269622481847775969294),(316,4685959440663499751472),(322,77380661420849021262217422),(331,56221433915197022134190213),(335,210015244574782),(338,1072080858955935917306779172883),(346,1153018273308360861),(350,15385071003414905135125),(352,436891499952046112),(354,3813873897028517398260554615837664526123679799),(359,1720444883556556839),(360,4685909891720541560885),(370,14020011913369404932124),(371,10268868743),(373,1112506219103461523),(378,3579091736498884837398),(381,32038784983802034472189980),(387,1153061703682113693),(388,851279847053607069),(391,144295676237479092629783422816950273032236),(397,140200551743650),(403,1585336894333050953),(405,1531276106215890964),(414,80273342496835),(418,247610980104290664207699984388),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(431,11953868503918762827780),(432,11953940561512800755716),(433,11953940565911115702276),(441,1067469673342738564),(442,1026932878649892996),(443,1026937276964839556),(452,3837377684775725834317),(453,2150187984958800258232302042628102),(458,7933005284632488460420),(462,963883583378350214),(463,1035941177416278150),(464,1035945575865442438),(473,1715924790650994720),(480,15053020595190753755202),(482,923326993851793540),(484,468429892288659529),(485,932334193106534532),(487,252563344724350999821138575364),(488,986377388634980484),(489,68916889244808478203641988),(490,119860593524899),(493,1878068120527716429),(494,12617964804669589348377),(495,15495751454661412421644),(500,117112082899092),(502,9187509969790390550692),(505,1121518367436087446),(507,1657384043480211527),(508,13208337187768711651407),(516,1108003719927685270),(517,5050929127632399317604550258770054),(519,67),(520,631424986976067851716553597078),(526,15385039463372227321873),(536,1117016417277452433),(537,2089209),(550,140202431144134),(557,269902968419197943425664499758),(563,1022438075987951764),(575,122060220711062),(578,1148536115969646727),(581,120960574963845),(583,31133049971391630902763540),(587,92919269892229),(594,1585320400517308441),(597,4501491996077509025817),(601,1585320401255530527),(606,25503310013),(615,1035947774888738918),(616,117110606307481),(632,267426484283635819374929559620),(640,1616862093402497118),(641,15680349512981572796484),(650,2150183035919168982243682177048642),(652,15436906723),(654,1044931881915957381),(658,69519064370981703372152887),(659,255044968012293734397047472150),(670,109411675734151),(672,900789751375331395),(674,1121527164670107874),(676,76775866388575340004229286),(677,1071984270166769830),(679,70126110207819738898407560),(689,7379161553578062700611),(699,1540298698834763798),(702,1040442026653720711),(703,210015244607582),(704,4685959440663499776073),(705,4685941425715100262473),(706,117108525703318),(707,210019539738727),(716,8449626711987856973988),(717,15906472108),(724,14093884496543895789647),(726,13503584176538181550126),(731,139654017630414),(732,16040902799),(733,139654017433774),(745,2109625640725028670359478737354774),(747,454916893577805856),(778,139654822838458),(783,257522661737848335022053425174),(791,14093884489945752133694),(793,38387453524891685003911241),(795,1153061708313116862),(796,1035914782559625239),(798,140204444549345),(803,1751936540138848260),(804,9408956492908831801503),(805,1022563257273840241868556894227),(806,1787965337157812228),(807,13208440770560342548553),(808,572013784303386684),(809,1842008532686258180),(810,4685936921014685974578),(811,1751958533056086060),(812,25703694444),(813,169880251236372),(814,55531042054180),(815,22885007420),(816,3547445),(817,1860034480363323414),(819,945861454095721044208134111284),(820,3350797),(821,14352044320389790793794),(822,14499618272979467206722),(823,9150346253019670265988),(824,3252501),(828,3547417),(830,711654512695975969),(831,302084875858032722286481743892),(832,2892061),(833,3547421),(834,3547423),(835,3350817),(837,3219749),(838,3252517),(839,3350821),(842,14794766178158820032578),(843,14942340130748496445506),(844,1783483730447679532),(845,1819512527466643500),(846,1842030525603495980),(847,9371972920119111884869),(849,3350833),(850,38387896246749453831823433),(851,8191210155471250104470),(852,125357748232264),(853,69825297104956),(854,8560320691627848442054),(855,3547447),(856,3252537),(857,4538335942979289874454),(858,3579091736497408442390),(859,229255154540580),(860,140754200338633),(861,3252549),(862,108202919607636520111628361),(863,3252551),(866,1612358492500041798),(867,707149264204136581),(870,1585320401456848913),(871,3481929),(872,15827774833589406449672),(874,128452353191104577026629649),(875,1878052727767580698),(876,14610298737421724516418),(877,139654017458353),(878,80273342496875),(879,9187514494832574906515),(880,1878068121400131634),(881,1896082519909613618),(882,92368775725188),(885,3449173),(887,3579060208549291597846),(889,31133566489239492302766102),(891,3449175),(893,68010305438936717872816274),(894,4685941425713019600934),(895,1026900988382969956),(896,900800198816596040),(897,954843394345042004),(898,12618036865013211799574),(899,1143994578694602878),(904,3514721),(905,963850593599782998),(907,80273342496822),(908,1035908187637710950),(909,684627416702812184),(911,1878058225996832836),(912,3449189),(913,3481957),(916,572013784303370278),(918,3449191),(919,3481959),(921,1008886589873487968),(922,1652879341253935148),(925,12617996332616565317651),(926,3481969),(927,810728206269186100),(928,3023129),(929,1860053722890649650),(930,657604719426961424),(931,4021795574920931483652),(932,1031448572636463213),(933,1026940575633997924),(934,136354073264332),(935,572012683852177439),(936,574473093641759578005508784260),(938,8117414156583860076691),(939,1031423831812767891),(944,1724939137671037008),(945,572008833883742237),(951,900803498022150168),(952,117108257243283),(955,8486403092793753395252),(956,3579060208550902226973),(959,983027757818548728225922727940),(965,3579091736499086557206),(970,1585320400987086873),(972,9408884439714182586569),(975,7859263343234412232836),(983,4501491998275928735817),(987,8744801638765309755528),(988,9408970012502665863330),(989,209465488760894),(992,633902378396380561943999946914),(1000,38387896242240905932324934),(1003,8560320698774741164228),(1005,8781695141208057897161),(1008,15906472125),(1009,689133764974657566),(1019,1153049059701104804),(1021,3579051200253008257049),(1023,136904567349417),(1025,1153061706769121439),(1027,15680218908594258329636),(1028,136352931848208),(1030,1117003218305491076),(1032,9371914347487110922366),(1034,954862087519248519),(1036,13134550210373355151433),(1038,56494218272293882227500336080090087428),(1041,140754602557615),(1042,118209647943827),(1047,140194175434780),(1048,70126147029229947958919301),(1049,1108007568822427783),(1053,631406246227570903356657623197),(1054,1040449725517054102),(1055,3800484190580992712726),(1056,1040449725517078678),(1057,8523395679379462021273),(1061,14315051745353585434628),(1068,2150158270771006118243477641084957),(1071,1612398076529270885),(1072,14021128836867211173956),(1080,8560194581487600410695),(1084,1878060425221546020),(1086,262468981064678267941168398340),(1088,1531270607113789465),(1089,1108007568822427798),(1090,9445881521099733999775),(1091,92919001432199),(1092,31435650338658765123092488),(1094,5866753749204746666038),(1095,8560050448708479811719),(1096,12617908287),(1097,15053020599039849799746),(1099,136349240836228),(1101,12618009843415648755743),(1108,208914457518133),(1116,1878068120661958733),(1123,1148548761964495038),(1134,13208422760010325221414),(1137,959377232891191449),(1141,761194658957279365),(1143,119989097627488584571437060),(1145,12618036868861838114889),(1147,846776247090651269),(1148,210015244501054),(1149,1720444882952577055),(1150,1540282755446382614),(1151,1711554782625964100),(1152,69823140833611887920095368),(1153,3416421),(1154,1607845547359404080),(1155,108313439240333),(1157,1148536116574019782),(1158,3383639),(1159,2810185),(1160,1720444883153903647),(1161,3416445),(1162,3121505),(1163,549498534677430352),(1164,549498534677430304),(1165,4501460470880117825568),(1166,131401304367238),(1167,117108257128581),(1168,1153061708313116883),(1169,1540282755446104086),(1170,186922815889428),(1171,1148539965200285846),(1172,3383679),(1173,3137917),(1174,436900846471970848),(1175,7822108621017824526366),(1176,12617964806318856790047),(1177,968391031363379333),(1178,202868083433532),(1179,549499634927337552),(1180,105014904504479),(1181,13208364209916567396422),(1182,140754200109225),(1183,574473397570472579475550011524),(1184,12950091770787864870978),(1185,1148505326489878670),(1186,38387896242242555669512224),(1187,3137889),(1188,9408839390520346402970),(1189,90716487983177),(1190,140202833854684),(1191,74959230424131299164217373),(1192,2941271),(1193,140748830343222),(1194,140748092145694),(1195,3416405),(1196,2892117),(1197,8707894651363880632489),(1198,29319661241973535297241117),(1200,1031441426146295955),(1201,76773025234156882953797758),(1202,115465033918161135642271766),(1203,210015244632126),(1204,572014334193737808),(1205,999917328266346631),(1206,549485889286799380),(1207,689132662241525788),(1208,135802303979668),(1209,102266461036706),(1210,990909029768831124),(1211,136905774579798),(1212,15975623494759893843988),(1213,7379386762146062336052),(1214,3984942623018180902932),(1215,3023207),(1216,1116976830227316788),(1217,9371635122109512581172),(1218,262470492037476332793191841836),(1219,17181909207),(1220,103366240968851),(1221,117110606307475),(1222,136905708085417),(1224,140754602557599),(1225,120960709206164),(1226,1044947826982305928),(1227,12581165904211053658180),(1228,940867074691396281538810707988),(1229,257522057164249056065618214932),(1230,69825901404240),(1231,123323420585954960199925792),(1232,3514709),(1233,127554691555464),(1234,1013428126947205270),(1235,3383655),(1236,1144031963700273247),(1237,11208433799),(1238,16711999689),(1239,1044934630963486856),(1240,31133418915280302805082134),(1241,3121509),(1242,25502195772),(1243,9076816019291618558130),(1244,16712007911),(1245,10268868617),(1246,12986944728737794727953),(1247,110511187476625),(1248,1035941177416278153),(1249,1157562007659987028),(1250,86321931550853),(1251,210562987049040),(1252,1116971878934913053),(1253,572004987136565279),(1254,119989023840511190087385094),(1255,3449161),(1256,468429892422901833),(1257,31435650338658765257310216),(1258,257520848090832965900962103304),(1259,572010485298741280),(1260,118208171548820),(1261,1044961022799610052),(1262,1067480668727222408),(1263,27985395772),(1264,23690428476),(1265,549492486222348320),(1266,11990861078954968186946),(1267,14021128834667986165805),(1268,12618144956902162473030),(1269,2793801),(1270,12581147876616525365316),(1271,4686022487209387999264),(1272,572010484359159839),(1273,14094852773211485651023),(1274,3514711),(1275,103366241001619),(1276,1531270608053510173),(1277,140754200363239),(1278,25502408764),(1279,486442091439161376),(1280,9445881514501254660255),(1281,117653515968537),(1282,15301713974),(1283,193520556646432),(1284,549492487161872416),(1285,188572754493472),(1286,116553870123033),(1287,1148555905367113890),(1288,3514697),(1289,1153018272503029917),(1290,1585320401456799761),(1291,1531279404348096585),(1292,810733705034899477),(1295,1711554781082255380),(1296,8412616116498780954676),(1297,1026930671908069430),(1298,6641476438213530296372),(1299,1860040527677186103),(1300,125356406054964),(1301,1878058225996628004),(1302,139646432878617),(1303,761192459732680849),(1304,572003887423651860),(1305,549498533872025620),(1306,25502253139),(1307,226506643775508),(1308,114861087431616193937047612),(1309,103915996954786),(1310,229253879201852),(1311,3023201),(1312,3984965147614192730144),(1313,12101519022650443767878),(1314,609136020496080754009288392838),(1315,2924873),(1316,7379400237759766667285),(1317,105011816611870),(1318,2109568691251538281200733216997384),(1319,257517220870620737397615394824),(1320,109960827248721),(1321,210474592166713568188476604424),(1322,1585320401456832537),(1323,25692699076967891776733192),(1324,9408947493956786569375),(1325,3800421139085892173844),(1326,711616573504430103),(1327,7822131125819473125460),(1328,8560320698775009263749),(1329,1130456838153142304),(1330,29319919505397767626555414),(1331,8265123246852728389780),(1332,810695765172363287),(1333,29319919505393919335858198),(1334,12101681162682389569606),(1336,4501442454829589061661),(1337,25502367845),(1338,92919001415813),(1339,208915396993069),(1340,188572754493520),(1341,84122706026505),(1342,110512261243028),(1343,8191070527389523140750),(1344,28723593317),(1345,8818579617206003556506),(1346,16712007905),(1347,123151745196057),(1348,1044961022799618212),(1349,3984951630218375274556),(1350,118211795779732),(1351,9076843046387410083975),(1352,549486988999696413),(1353,1153045214430601417),(1354,103367843513964111937658905),(1355,13208364209916567248966),(1357,1153025970359517329),(1359,1531271707766267929),(1360,1153061704957182097),(1361,12101532526851584565256),(1362,959376683940782227),(1363,77681158607051135160295560),(1364,1720444884832018526),(1365,2150128559605231334346751075393563),(1366,4685968447862150398000),(1367,25502408805),(1368,16712122593),(1369,1121523316177813670),(1370,12581147876616525348872),(1371,16711950551),(1373,9076811512392852299974),(1374,1040455223679312073),(1375,1153024870243909791),(1376,423386199433068564),(1377,103915527094429),(1378,122060220457095),(1379,1062975421308764229),(1380,122060220211335),(1381,4685855845774556110873),(1382,110511455936645),(1383,15385399790377429172325),(1384,633893310382804293647429370012),(1385,139654017376430),(1386,267426484283635815526437519368),(1387,1049431632984088724),(1388,9076843046387410583591),(1389,12654934849062871531528),(1390,10537345157),(1391,1153021021282099345),(1392,572013784303271974),(1393,208915397468241),(1394,13134550210374361653293),(1395,99517748945029),(1396,1720444882482815007),(1397,9408956492909435797708),(1398,4501491989479634149405),(1399,63778253305456582278062212),(1400,208915397386300),(1401,10268885125),(1402,1153010575720292497),(1403,136905708314825),(1404,9445881505700933525661),(1405,75564874335441879278280861),(1406,936859236700323909),(1407,1035944471051493460),(1408,1035945576267300947),(1409,959382182505652377),(1410,572016533283930160),(1411,9371792768440791842974),(1412,124807187701924),(1413,12101532526851450347528),(1414,124806717800596),(1415,572004985458843679),(1416,386578382675346380550001040468561434411025),(1417,1148541614467629206),(1418,17180385341),(1419,108202919607636519171989542),(1421,13208364209916567396390),(1422,8560329696077853819015),(1423,1148541614467727510),(1424,117658348609669),(1425,13208332683068834390054),(1426,17114800343),(1427,4685864854623078293529),(1428,954848893111279751),(1429,7527068804979180544132),(1430,959382179284066437),(1431,135803981471877),(1432,2150183033198643116711202311913476),(1433,887303695062114436),(1434,1130533264211607716),(1435,633902378211913112409670434975),(1436,1148554806325223586),(1437,1720444882482872351),(1438,16712007895),(1439,14093884489946423025695),(1440,7674777890300112208007),(1441,990909030104211613),(1442,1148536116574019785),(1443,1720444884026613847),(1444,193520556679200),(1445,125906632220841),(1446,1013428127148531847),(1447,115758115495227372037423126),(1448,1603338648727339076),(1449,208915732930620),(1450,25501851677),(1451,9408965508355497582782),(1452,1117010915759415428),(1453,1585320401456848921),(1454,1040453574143393993),(1455,13134568226422474448964),(1456,9076870067985376272585),(1457,990910129817288852),(1458,12617982821817683009561),(1459,990910129817165981),(1460,10268770327),(1461,1720444884026376251),(1462,1031441426146336915),(1463,981902380337037398),(1464,25502916735),(1465,9408947493957323702462),(1466,9076798001594171441302),(1467,186923084324932),(1468,2576128491667288936085707345477676),(1469,1878058225996537901),(1470,99135754586070623149162501),(1471,229254953082957),(1472,2576128490155799620174094440783916),(1473,8560329699926614810760),(1474,8412674679794329354372),(1475,74357129229057800495366290),(1476,572010485298724896),(1477,68916815457832183499653268),(1478,1720444884026662999),(1479,119688342092277903713206338),(1480,1657381844255637552),(1481,99135754595085519656919108),(1482,12617949347),(1483,138000857333908),(1484,99516809453716),(1485,959366238378950809),(1486,9445687828371732676624),(1487,1121524411662123108),(1488,25502253147),(1490,194069507112980),(1491,70125962606845551457730696),(1492,1044949476249747589),(1493,959382182505652371),(1494,3579091735399373209620),(1495,110512261243030),(1496,8523395679379461947524),(1497,4686022494356415168544),(1498,7895918079571503816727),(1499,139654017458350),(1500,1531270608053313561),(1501,13134550210374361784388),(1502,13134550210374361784393),(1503,7822126636516986896468),(1504,208915396993053),(1505,9408961004756541432034),(1506,208914457526331),(1507,193520556818505),(1508,17114800353),(1509,572016533284118608),(1510,968361341327933576),(1511,87421443178631),(1512,2251609936497372893390938420232236),(1513,1724945734069534770),(1514,1612345298024783945),(1515,4058752123909030936608),(1516,193520556310545),(1518,8486263457566811160592),(1519,193520556285969),(1520,1121523316177797229),(1521,1108003720128938134),(1522,140754603155688),(1523,136905708331177),(1524,12618036868861838041110),(1525,1108007568553951367),(1526,17114800374),(1527,1121518367436087431),(1528,17114800360),(1529,74357461301979076927676551),(1530,136905171460325),(1531,1108003719927357575),(1532,210015244574814),(1533,1720444883556900951),(1534,12654961887705280823366),(1535,272378244514564324466885181462),(1536,38387896264764402701156432),(1537,140204444295337),(1538,8560081976655523029127),(1539,846773498512949407),(1540,15385134050509878386741),(1542,1116979029519540358),(1543,79171347423286),(1544,10268885001),(1545,1153061706366836926),(1546,136904298799273),(1547,139654017433777),(1548,9187383869000824160409),(1549,9408911461862038323398),(1550,1153058409374793782),(1551,25502367821),(1552,1032565307883558269957058502722),(1553,1148541614467334303),(1554,13577299091390355546160),(1555,32038674276312695781498884),(1556,1013429776953188487),(1557,208915732537373),(1558,12986944728737794744337),(1559,12986944728737324982289),(1560,959377233696596121),(1561,31133566520765789206003734),(1562,8560320698772056473736),(1563,136905774579814),(1564,3837359656632313970696),(1565,2150158273491421285300415744196626),(1566,1008926177124515936),(1567,119687567288493311217205314),(1568,2150158272886700121074969509773318),(1570,208914457518109),(1571,140754200338601),(1572,15237506058024618049574),(1573,70126147164337936847028309),(1574,135802303979684),(1575,12618144951404268347417),(1576,2251609940426824538008949281472556),(1578,980554900497293905711885549634),(1579,4685909891720541708343),(1580,124826092322162295106363431),(1581,12752224305),(1582,140750240522397),(1583,54710129021675303019462680),(1584,1062190940680720776838831611925),(1585,13208620918393929523301),(1586,1148522921024987298),(1587,1153061704487477410),(1588,1153061704957239458),(1590,68915007406661793116618780),(1591,8486285993161497190537),(1592,208914457468949),(1595,1335350),(1596,57430396659829944861565083),(1597,92919404109959),(1598,76773726336545119343198229),(1599,633902377547830319154223890460),(1600,1148541611380326557),(1601,12617964804669790674951),(1602,1148541612185690274),(1603,267426484357436310317410361412),(1604,8264848494286016135264),(1605,10268885013),(1606,86321931665555),(1607,13134824933800324931682),(1608,1148541612185690260),(1609,549702203302671888390647160967),(1610,8449514108801221148808),(1611,761195758468890759),(1612,1153024870042583199),(1613,9445570729839324053663),(1615,10773389486934588694532),(1616,1720444884831682607),(1617,761192459597840438),(1621,851277647694807197),(1622,31133566489237843035340822),(1623,1116978479696093205),(1624,136905708314793),(1625,9371648634557662142485),(1627,8264843990133075779605),(1628,1544804498089484358),(1630,140754200354985),(1631,1116980129031184516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190c14f830d18b9 0x255c3b58a9f0f96 0xdfc1ee86f513ea 0x228c43588d90f52) (w 0x17c093843d01da 0x3f6100822481db 0x1594150c64313f5 0x3b609380ed0d27)) (q (w 0x2684382815b08b1 0x2b5438e8725121a 0x21b4289837f0a3e 0x1e7431e8565140a) (w 0x10f44318a2310ea 0x239c09b861e82b7 0x10f43d988ad0d3e 0x1ba640f8c848c7b))) (q (q (w 0xdfc1ee893118bd 0x1164373890d0dd2 0x13cc21e8c9101ca 0x197c22b46e986aa) (w 0x2e54642477585de 0x1aa464880e50eea 0x56c21e863d0dd2 0x3214470415b8d26)) (q (w 0x3b40ad881b0dd3 0x18ca076c05f024e 0x218c434886d0b3e 0x1c144a886bc82b7) (w 0x1e9c46781370b3e 0x63a414c43d18ae 0x20a43d088a1026e 0x228c62b88cc9053)))) (q (q (q (w 0x321a414c15b1052 0x21a4502886d0846 0x13c2469c8631446 0x18f247ac4230b16) (w 0x18f641488d30866 0x18f4469c43311c1 0x3b430085651052 0x28e2076c05f024e)) (q (w 0x1d7437687230b16 0x10f41aa84591342 0x18f435487748c7b 0x39462682ef087a) (w 0x18f607685df0596 0x21ac3d4848f11b1 0xb2c31e80e51146 0x49c07685df0be2))) (q (q (w 0x18f64a580ed80be 0x1d0c29d82d50c55 0x8ac38e89a71252 0x22923bac5130b3e) (w 0x10f430387750d26 0x1dd464288ac8eeb 0x49c31e88630d52 0x1dd607681e503ba)) (q (w 0x39407980a70f95 0x2362414c9cb0fda 0x20a42478b9f0542 0x228c43587a90dd2) (w 0x77402f81270eea 0x10cc45640ed81da 0x228409b818f0543 0x49c31e88630f42))))) (q (q (q (q (w 0x234a31ec05f01da 0x228c43588cd18ae 0x3b609380ed0c7a 0x170a31ec5f117cd) (w 0xe41b94245848a 0xb2c01cc52d0a56 0x18041b9c5db0bbe 0x114c076856b03e6)) (q (w 0x1c7411540ed824e 0xe1c10285d28dd3 0xa9c5e98b6a8ba7 0x305407642a78c1e) (w 0xb5c47c460f824e 0x29cc3a989290e86 0x10f43d585450a22 0x34c2ce8607096e))) (q (q (w 0x15bc0c780d30b3e 0x1ea43ce812701da 0xb5e307805f0f4e 0x15bc16b8bf10f65) (w 0xb5e02f812701da 0x2edc1e183771201 0xe5c2a5827b182e 0x9ee03e820f0afa)) (q (w 0x29cc5198c610eb9 0x181c435843d140a 0x32da2bec869096e 0x1fac40b80e5014e) (w 0x233430389cb049e 0x15f409b818f087a 0x17e16b860f00be 0x29e2b78bf111ad)))) (q (q (q (w 0x3074127c63f10e9 0x49c076805f0ade 0x106c1c28a648afb 0x18fc4734775896a) (w 0x27dc13d87069053 0x20a43ea830511ee 0x9ee2b78c370bfa 0x1fd4469c1c505e9)) (q (w 0x1f541828c7d1352 0x2fc4079843d08d6 0xe2a484c1370ade 0x295c27f8043083e) (w 0xe8c229827b0396 0x10e22b89570e16 0x1c1c03e89af1925 0x20ac18288f713ee))) (q (q (w 0x6c400e8c9e84f7 0x1b641a7868d1336 0x18420a83890772 0x1f540e58a5709fe) (w 0x26a4021851304f6 0x12b42b7846b11c2 0x4dc56084af096a 0xf741bc89570e16)) (q (w 0x242422b86e7121a 0x3b402f860f014e 0x15f416b840f024e 0x3b42b78bf1087a) (w 0xd9c3f0401d824e 0x313429680438a56 0x15bc4c685db00bf 0x80c29d40a783e6)))))) (q (q (q (q (q (w 0x164422d427b8b46 0x49c05380ec85af 0x3940b7401d803a 0x2b540d8806101db) (w 0x10f442b87770a26 0x49e5108855109a 0x49a1c4c13f0e7d 0x216c429858b0d26)) (q (w 0x108c162412790aa 0x116e42d856510ae 0x84c2a2859d1849 0x894114828b04ee) (w 0x83c59188568afb 0x15f6112857d0402 0x1840448a250319 0x19740f2857c831b))) (q (q (w 0x116c39e89a710b6 0x1b9c48686ed0d9e 0x103c424843d142e 0x63600e879b031a) (w 0x1c8c0c6851116a1 0x1e6c0938a170dda 0x288442a884d087a 0x187c42b4127803a)) (q (w 0x2b6c382418d8aca 0x116e42688570eee 0x1bcc65681e501f9 0x1a4c42b40fd887a) (w 0x212409b818d01fa 0x3f600e843d10b6 0x3f4030869308b5 0x2124093813710a6)))) (q (q (q (w 0x216c42688551442 0x217207ec43d003a 0x15f662b845b97e2 0x49c09b818d01fa) (w 0x216c21e88551442 0x3f600e884d1092 0x214a093c56b1509 0x213442481270afa)) (q (w 0x7442d80fd0ad6 0x2d614580b481fb 0x11520c6cb69031d 0x172c540457d932e) (w 0x183e22a857d1342 0x300c42e461f8b16 0x23c60a8853031a 0x63607e801d10b6))) (q (q (w 0x7407e8c1510b5 0x1a3619080328cbb 0x116a349c4b911a5 0x4dc32e8853031e) (w 0x3f42b7818d0f36 0x7600e884910b6 0x3f62ca835b0c1d 0x17f20c6c5b50c75)) (q (w 0x63e2b581f306e6 0x116e26a84df0e99 0x15f22cac4ef0c91 0x1bc529457d86aa) (w 0x162c21e8a8a8b6b 0xefc20083a08c1f 0xe145ff43a18776 0x16e431d4649898a))))) (q (q (q (q (w 0xdb4298465d8376 0x40a379c56d03ea 0x176c29647778702 0x23de0fa836d11a7) (w 0x1c1a446c1431119 0x252e0a18909827e 0x22924a8c721191d 0x290a4afc5650ade)) (q (w 0x37458d498f8d96 0x265e0f2822a81bb 0x84a4cdc89318a9 0x8a4112827784ee) (w 0x1b3c5368164935f 0x1c1452d86f901ca 0xb1250bc37f087a 0x1b9c376890d0d9e))) (q (q (w 0x286e24b87c8858b 0x1dac53b8b810c55 0x131426087531172 0xdfc09a86f513ea) (w 0x10f42cf87050d4a 0x125c3e948b98c0e 0x32fc303801d1522 0x190447889cb0fe6)) (q (w 0xb643154a1d91aa 0x1b9c4d389290a7e 0x130409c8c4108b2 0x1a941bf88b9098a) (w 0x2886303843d0b3e 0x23ac0b481070cdd 0x181c50e8a910fa6 0x2354439864111e2)))) (q (q (q (w 0x145c61a466f803a 0x181c5488a1a91d7 0x1fac0a1813f0e66 0x21a431f88d71396) (w 0x286e00e866f0c86 0x11540b385030dd9 0x4e409e8c411442 0xdfc45c84c50982)) (q (w 0x181c207843d0d4a 0x5a403c8c8882cf 0x181c54887c902da 0x286c321863f11ae) (w 0x21ca281c01d0cde 0x286e3d8866f85ba 0x13245604a1d803a 0x140c50e4a2581f2))) (q (q (w 0x28e62c581b0943b 0x1e9a50ec6431439 0x140c00e8a1d150e 0x287617b8aca8a07) (w 0x2242512c1331449 0x1894322489185de 0x1bcc46f4a4389e6 0xa742b0822894a7)) (q (w 0x183c3c688e511be 0xbdc0e6803714b6 0x1f4c0b780ff12ba 0x1fcc65f84970106) (w 0x74211878b0972 0x167449b460f8256 0x159c4808c1b082a 0x1444289837911ca))))))) (q (q (q (q (q (q (w 0x1d4c486874308ee 0x1482480c58b14e6 0x31c43ac87210576 0xadc31142bb8b16) (w 0x2684391875d0a42 0x172c15d84570dda 0x162c30f834f1202 0x22ac00e82a3087a)) (q (w 0xdb43db89dc856f 0xadc46f856d0de6 0xaee455808f0256 0x12241dc840d0e99) (w 0xd3c598856d0142 0x33422a88df019e 0x1e344ab82b7053a 0x107c20d86f50202))) (q (q (w 0x2b043e981c7082a 0x1de417a878b11fa 0xaec65f87f30972 0x1ec430788ab011e) (w 0x23c44398895087a 0x74281812b1486 0x28600e887305ba 0x108c61d8c1102f1)) (q (w 0xd1a0bcc895087a 0x89429886f300aa 0xafc31181e50b12 0xa4c63c40558ada) (w 0xbbc17b83310fa6 0xadc46f805580aa 0x35c0bc88ab011e 0x6dc23b817101b6)))) (q (q (q (w 0x1984486875d0376 0x1b9c4d084ad095e 0x39422b8ac10de2 0x209c21e832102d2) (w 0x2b0206bc01d0546 0x35c3f984b91916 0x140c52188f110e6 0x19120bcc7b10142)) (q (w 0x31041d442b789e6 0x12d4257847100c2 0x225421184f702da 0x1934329899a8577) (w 0x3f4539835d0c12 0x15207ec43d0c3e 0x209c0dd81b701b6 0xd9c438405581ca))) (q (q (w 0x12b42ca847309ee 0x3f446f856d00aa 0x4f415d88ab011e 0x1d7443982a30272) (w 0x198448686cf0e16 0x1b9c37689571342 0x5a407284570de2 0x5e444a843d0642)) (q (w 0x140c05087b1056e 0x4ec4394055803a 0x5e402a80a18fe6 0x26ba02ac01d0cde) (w 0x23ca07ec1f511d6 0x11520bcc42314f2 0x12bc2388c4113da 0x2e3215bc43d096a))))) (q (q (q (q (w 0x6d215dc60715c6 0x28ca0dac16514fa 0x10f43038b8d0b7a 0x3f62b580fc86bb) (w 0x3941bc8663146d 0x1a7c2b78a7d0a9e 0x3f4470858b0c3e 0x50c09f87070106)) (q (w 0x11ac22984b71352 0x22b207ec12b087a 0x29f4489876b0576 0x39437a89f50846) (w 0x3f456088fd0f16 0xb443d940fd8256 0x18fc07e82bb8f3a 0xea600e850300aa))) (q (q (w 0x20c48e8a7f0e0d 0x5945178c970faa 0xafa238c0e501fe 0x14540f287430c2e) (w 0x17042c485910a56 0x1984486873d08ee 0x115c37886e70dda 0x2fd428b859d08e2)) (q (w 0x285c4708829173e 0x7421e84230792 0x122609e82b688e3 0x22b421184710272) (w 0x26a443a82a3175e 0x11ac25684b7095e 0x6d2238c63f003a 0x1e2c07284230852)))) (q (q (q (w 0x16745c645159582 0x21ac3848bf51252 0x315c1e4832702b6 0x153e279843d0746) (w 0x16442c589571039 0x10a427b89170e16 0x6d60728101036a 0x24a4385835d09ed)) (q (w 0x10f422b86e712ae 0x328c09e81b486bb 0xd7407780e5087a 0x6d628a86070a9e) (w 0x11542e0834f17c1 0x2fd44ab873d0b3a 0x2384414870b0e1e 0x108c1e4817909ee))) (q (q (w 0x11c40da8baf115a 0x15431f801d087a 0x741d482bb0a06 0x103c02a863f0a06) (w 0x23cc2e58bfc8577 0xd721d4c6a506fe 0x73c5ec435d896e 0x3e41ae8a2c8793)) (q (w 0x7431f82bb08e3 0x1a9a02ac0550a06 0x272c3f942bb8646 0x1f4c509832390e6) (w 0x140e30388271522 0x21ca28acc5710e5 0xbfc64c454f85a2 0x2a443f989730fa6)))))) (q (q (q (q (q (w 0x209c30389cb0a06 0xba42fa8a828a07 0xa644b98b370c6e 0x31a44c8832109c6) (w 0xca450786348b7b 0x2c2c3c643298532 0x80411080610112 0xca419c830d05b6)) (q (w 0x12b426185f51876 0x296c1528ac111ca 0x16f43f9813b1262 0x243436782bf03ca) (w 0x1b9c37686af0cc2 0xbbc07f89f90de2 0x320463487d30472 0x21cc151850311e2))) (q (q (w 0x209c44a82b1087a 0xa9600e80550f62 0xca622b895909ed 0x39409c813d056e) (w 0x225421e816901ae 0x1e2a06bc60f0846 0x35c3f984b90276 0x108c28a88f110e6)) (q (w 0x35e3d882a511aa 0x16242c58a53197d 0x181c4e58a330fe6 0x394455843d11e2) (w 0x20542de8154854b 0xa946408c690472 0x2ebc53e823510e6 0xac4235845311aa)))) (q (q (q (w 0x1ec4455808f104e 0xa962a788f08473 0x1f4c21481cd12b9 0x25cc14e82ff0f1a) (w 0xade41389911932 0x33456182830671 0x10a43c68c69053a 0x1de43c587d3082a)) (q (w 0xadc3f984b90276 0x23c11c82a510e6 0x10f43d880d71156 0x35e4138055003a) (w 0x35a11cc06f14ad 0x28e206bc01d0cde 0xa0e4af8b9f06aa 0xa960d88a7b15a9))) (q (q (w 0x2f9215bc56b0bf9 0x140e3d487b30ad6 0x145664c8cab1425 0x2bb4292854f8f9a) (w 0x149640f843d0c0e 0x1f3407f897d0505 0x239c6348c8105de 0x21b4542858b0a4a)) (q (w 0x32f421e88cf103e 0x257c301428386aa 0x293a141c2830a4b 0x5a40b680e500c2) (w 0x6c46408a188b7b 0x10f432a858b0f66 0x1e5c1bf83550a26 0x10f42de879d0546))))) (q (q (q (q (w 0x4ac1bf83550562 0xa922dec283107e 0x16f43d3858b06aa 0x10f41bf883f0256) (w 0x2bc2152c2830a26 0x25543a98c9905de 0x10f430389cb0e86 0x16f45e488ac8b7b)) (q (w 0x15449e82a30a26 0x2284405801d01ae 0xa0c152893d12a6 0xa0e06b8055003a) (w 0x197a152cc370bf9 0x183e4fc85bd85ee 0x22b2069c59f01a5 0x183c3e180d3060e))) (q (q (w 0x10f449e880b0d52 0xa0c4e885250a36 0x34e06b8055003a 0x88a141c2dd0f7d) (w 0x21b2292c1dd03be 0x74069861785ba 0x281230fc0d70aca 0x144c1bf81b107ba)) (q (w 0x1164373890d0a36 0x6c607c843d06aa 0xc6416e8a250fbd 0x7fa17fc2ff066a) (w 0x8bc13e87f70a3a 0xbfc4b982b50672 0x287414142ff8562 0x2bb217fc43d05fe)))) (q (q (q (w 0x2814417851f0b96 0x1c8c28d82dd10ea 0x3e421e84590dda 0x17c42054459803a) (w 0x77c0f1881f0817 0x187c22c82ff0022 0x11ac1d183550362 0x34c28d80d700aa)) (q (w 0xb7443141b1803a 0x15422cc93d05ff 0x6c400e80d301ae 0x11c631284708363) (w 0x1df43ef8af50f7d 0x20041e487950c1e 0x255c38582dd140a 0x34c07c81b108ae))) (q (q (w 0x15400e843d0a36 0x6c654288d681a7 0x1e7228ec93d1145 0x24f4456460f85a2) (w 0x22e409581668c3f 0x2e7c43587a902cf 0x1956207801d0ad6 0x2a140ad8167119d)) (q (w 0x1ce42e3415b8746 0x74c145876f1842 0x4f45098af51442 0x1a9454888b90f22) (w 0x1eac4e5859f0f26 0x32f40ad87970f3a 0x34c20783a30caa 0x181c00e805501ae)))))))) (q (q (q (q (q (q (q (w 0x59e623851c82b7 0x15ac4668bc911c1 0x17f42f781b08cab 0x1540b3815b0caa) (w 0x6d20adc0d301ae 0x183c25b862501fa 0x56c20780d7003a 0x12e44fc8c7e82cf)) (q (w 0x10f40bc82c5095a 0x17f20d8c4231036 0x17bc43581b1173e 0x59c207801d11c2) (w 0x15406b815b01a6 0x3bc2448a168363 0x3f40bc82c508ae 0x30742f78c370846))) (q (q (w 0x140c0d8856b0bfa 0x35c02a801d087a 0x59c0ad840f01a6 0x17f42f7861e81fb) (w 0x59c07e851d0ad6 0x3f606980d700aa 0x1df20adc2dd10d5 0x1f7c57a8a13016a)) (q (w 0x21b450e8a250f7e 0x32f416e843d1002 0x7407e80d700aa 0x3f406b805508b2) (w 0xb7460e40b5803a 0x7405a815b0ad6 0x3f406980d700aa 0x2d6345866480ab)))) (q (q (q (w 0x23da069c39d0aa1 0x2b4c5fa40d78ada 0x59e2cf83a881fb 0x1f520d8c93d1149) (w 0x28fc27e41b581fe 0x15a443542c58b82 0xcfc62043a990c6 0x122615b802a88b3)) (q (w 0x1b1a281c0b70481 0x7345d6451d810a 0x187e2ad88de8c1f 0x19564d18973044d) (w 0x202c32fc08f1345 0x1c2c27b46638f2e 0x65404c8b108ccb 0x3400987008cdf))) (q (q (w 0x1f40a7468b802e 0x1a9e482822a829f 0x2b34173890902d1 0x1bce2d08c508d8f) (w 0x2ec05b828701a5 0xd601a8b3281a7 0x2d82143c117177d 0x13bc4a447438bf2)) (q (w 0x1e2e2ad88188edf 0x21f23dbc6411109 0x110c5b248018686 0xd1619f8344902b) (w 0x20ea1e7c341079d 0x12fc36643098612 0xa5e00582969033 0x210a417c33f1661))))) (q (q (q (q (w 0xd041c5483b89ba 0x3e00780b88717 0x174a05cc57905ad 0x15ec37942d7827a) (w 0x34e13f80d28ba7 0x1a9206ac60701a9 0x15640b3427f8ab2 0xa9e18882a682cf)) (q (w 0x2ba352c5550d4d 0x200440e40af837e 0x1af62ab86bc8d4f 0x1a4a007c3cd001d) (w 0x155400e46938266 0xea61d48a848de7 0xf3a0a8c4d702a1 0x321e7c5a50b3e))) (q (q (w 0x16b240ec42f0856 0xc940c645ad8e6a 0x16bc5e1418d89de 0x1e82192c5170aba) (w 0x3fc42647359492 0x3fc3e648438f86 0x21f62aa88e690e3 0xe22442c4b718c1)) (q (w 0xdc23443898286 0xff61fe8bd09173 0x1dfc221878b0db1 0xf841ba478b88ea) (w 0x1d56087875491d7 0xd1a1ebc3d71309 0xdbc1ea8013002e 0xd4c3bb48f786e2)))) (q (q (q (w 0x11ca3bbc3ad0756 0x29721a0c3410686 0x102c3fc4901826e 0x241600881df03c6) (w 0x11d2032c42700c9 0x252626089098886 0x4a39dc4450e75 0x2b1a4a9c3e1080a)) (q (w 0x109445249558b12 0x1bc455495d8f12 0x4dc3c9495f8f1a 0xb743d9497d8276) (w 0x26a423c499b90ea 0x2f5422181029347 0x141a4e8c705025a 0xf541a545078856))) (q (q (w 0x265e481899687ab 0x27763e681cb0f55 0x9fe13f85cd02cd 0x27b62d083851275) (w 0x1c0250bc1170f99 0x7043fa4a1980fe 0xa741104a1d8faa 0x1e2e1bd878a9443)) (q (w 0xda4047856d077d 0x23be09c88ee944b 0x28b62bc857b0b81 0xeac1d3801f06c5) (w 0x3d4074865286c7 0x1744236853881d3 0x28be08b846281eb 0x202a0c0c4490301)))))) (q (q (q (q (q (w 0x258a51cc82b0c9e 0x1b45be49638216 0xdfc096815e947f 0x4d416c853e82bf) (w 0xa7419842d9934e 0x1e2e3c584789487 0x57a524c4271499 0x1c24527c90d134e)) (q (w 0x1c02529c06700da 0x29760b782e7005e 0x3ec04a806b004d 0x1c7a013c1e906b2) (w 0x11f2035c55b06aa 0x108c516409589b6 0x7a6223847c81f7 0x174a38fc2f71411))) (q (q (w 0x1cbc11586bd03ce 0x11dc37a86f91206 0x186c5e285cd0c12 0x1c745de837f0b16) (w 0x80c06e46bd8ea6 0x177c57d40dd862a 0x78c2f64a098bb2 0x9fc4724a2d83c2)) (q (w 0x29be1c6847c94db 0x2d7a283c4d90a0d 0xd545af4a799206 0x29fe365890314f7) (w 0x1542537c4d914dd 0x2a062fc847d0bce 0x2a0e2008013073d 0xaa04ac5f70129)))) (q (q (q (w 0x8840154a8b8ada 0x1f603e802a9533 0x2e4a0c0c49b0301 0x22c4264a9d8ab2) (w 0x4fc3a24ab98ef6 0x2b1e04580850ee6 0x1f943c0813f1431 0x5bc0b482e7158e)) (q (w 0x23dc24e84609433 0x7ec5868a60958f 0xc0c17e8c9a95b7 0x11f2571c02b1932) (w 0x9fa57ac3490696 0x182405c4b11896e 0x2cc65aa861d1633 0x29aa58cc60b1631))) (q (q (w 0x144c35e4a6b86fe 0x2b0c19a46bd8aae 0x2cde2b286e49667 0x2aca5a8c56b0dc9) (w 0x3f611b81df01fa 0x4420585650cbd 0x1b92205c1e303be 0x197e008800b002a)) (q (w 0xaa266c9410999 0x7845cd49418ace 0x27320f0c7fd03ba 0xe0c29f47fd81de) (w 0x29fc1d64205840a 0x1bfc21383550b16 0x5429283ed0aa6 0x77c0ee80110016))))) (q (q (q (q (w 0x273410f8b3c939b 0x5b403080890e8a 0xac4138baf0e02 0x1e5c008800b002a) (w 0x1f8c00880150e26 0xe7a4e6c7970016 0x5b424184eb0762 0x111c2f9860107e6)) (q (w 0x1f8c4e68703112e 0x4400580150e26 0x13ae3ec85330f2e 0x1cc200cc2f70031) (w 0x1bfc51c84270da2 0x1c041bf85530ad6 0x1b4600a80110016 0x2a143eccb11102d))) (q (q (w 0x18404487450da2 0x10cc380816d1056 0x540158827175e 0x1b463cb80110016) (w 0x1f6654287d90cc5 0x1c144e6c5cd14e5 0x1cac398891313ea 0x15bc37f87011472)) (q (w 0x10cc41587d90ad6 0x2c00a802b104e 0x13ac368812b0022 0xe8c2b7866289d7) (w 0x20ac21189f08cc7 0x1c0432188170c7e 0x44005865f0cc6 0x32e423c46d1802a)))) (q (q (q (w 0x4ec264837f0dfe 0x261c30188130ad6 0x197c33187010da2 0x2c00a84331056) (w 0x2c44b84eb0022 0x2a4a275c011002a 0x13ac38b4663893a 0x13ae008800b002a)) (q (w 0x1432368c9a717a9 0x2a223ecc64109b6 0x14ac2cd81e303ba 0x17c40ea85509473) (w 0x156c21181e303be 0x207c2c6889703ab 0xdfc1bd87390db2 0x1dfc481844306f2))) (q (q (w 0x543c5847508f2 0x208440280110016 0x11ac1d189048b1b 0x184510477f904e) (w 0x73c1d587f90e8a 0x1dfc38c84eb06fe 0x44005801509fa 0x1b3c21181df03ba)) (q (w 0x156c48687090df2 0x240c39c81d48eff 0x207c2c5851f104e 0x17441bc837f06b2) (w 0x1dfc23a84790b1a 0xc941ce41d58ab6 0x77c00880fd1566 0x1fe414e83ec81fb))))))) (q (q (q (q (q (q (w 0x13ac53581cf0e8a 0x2c00a80fd0e32 0xe8c0ef81dd0022 0x3f60ea881b08d6) (w 0x78c0ee82311471 0x2c07e8896839f 0x199207ec011002a 0x102c32f41d580d6)) (q (w 0x13ac40f879708d6 0x225c63b80fd026e 0x3f6008800b002a 0x8b611686a10521) (w 0x54118cb51039d 0xc9641380110016 0x13da0eac42303a9 0x124c1e9439d974a))) (q (q (w 0x10cc1e9c615078e 0x7543818447145a 0x209c2f983250dfe 0x2c00a80fd0e26) (w 0x3f61d1823d0022 0x111c2f983d31459 0x5441584b70e26 0x10cc11e80110016)) (q (w 0x29ca07ec0fd0746 0x1a8c148423d8c0a 0x5407e889687a7 0x170207ec0110016) (w 0xc9407e43ed84d6 0xc461888b6a81fb 0xa2c03082210ff1 0x1b2c39c85c9075a)))) (q (q (q (w 0x77c0ee806b0b16 0x203c1aa855b0846 0x2c00a86ff01fa 0xc5405c40fd8022) (w 0xd442c888fe8817 0x2e844aa8b768927 0x2c00a88968b1b 0xc9407e46158022)) (q (w 0x14ec024853881fb 0x73e2b481ce8093 0x1bfa192c5cb100d 0x2c00a81cf0b16) (w 0x185407e880b0022 0x9e431e881e8cbf 0x202c2b785250516 0x204c25b861501fa))) (q (q (w 0x20ac2b78b3d0cbe 0x3f440586150866 0x4400580150dca 0x15345f88ad28a4b) (w 0x155440f85f10a8a 0x14942a981cf0dfe 0x5407e880b0c2a 0x78c0ef80110016)) (q (w 0x305437240fd846e 0x205c008800b002a 0x92c5c041cf81fa 0x2ef4115861b053e) (w 0x130448189130ed2 0x2ffc395872f0c92 0x181c2758513026e 0x1c5c1bf864f0b3e))))) (q (q (q (q (w 0x17c4409882b0e32 0x542ff89870bde 0x208440280110016 0x205c321858b0ab6) (w 0x2c0e7870101fa 0x5437f80150022 0x11a207ec0110016 0x8c407e41cf893e)) (q (w 0x3f600a80110016 0x167c30389350b85 0x142a0efc58b0aaa 0x22448341e38932) (w 0x2c07e88968463 0x2692005c011002a 0x13b42434011828a 0x3f62c58a7a802b))) (q (q (w 0x147a11bc4b3133d 0x144c600824b874a 0x1c0437f858b0d8a 0x181c2a9856f0ad6) (w 0x12ce2f98896874b 0x15342a382810b75 0x149459b88968a4b 0x12cc1a683490c4a)) (q (w 0x1b922a2c00b0796 0x1d9c481872d074a 0x18042568aa90eca 0x2c1a5834908fa) (w 0x181c2a287190966 0x1afc02443a5912e 0xf2c592874c8967 0x1c1c00583c507a2)))) (q (q (q (w 0x24f401543a5874a 0x18563dc83348a8b 0x3cc11c46498672 0x192632486368473) (w 0x1bb232fc49f08c1 0xc9622b8a33064a 0xed41dd808d0871 0x1b943a6856f182a)) (q (w 0xf443458349068e 0xed600583c50796 0x10e64fd863f0a49 0x1c643a582070dc9) (w 0xd1c1e885590ab6 0xed400583c50796 0x17c42b284388a4b 0xf2c1a4834d0873))) (q (q (w 0x269c4e846658016 0x2c59c468b921a 0x1c062b589da8d47 0x4d43a98a730e96) (w 0x1a8c38386070b3e 0x199438c837f069a 0x2c0c38d8137076a 0xac436e801d0e06)) (q (w 0x2dbc1a3834b0a4a 0xf441e283cb074a 0x149637287170016 0x1b74332c0550dc9) (w 0xed42ac83a516de 0x2c1e883c50796 0x108c035898e8d47 0x1b742ad866480d7)))))) (q (q (q (q (q (w 0xf141d28b6f076a 0x199600583d10796 0x19943a5855d13b5 0xd1c1a686a30e32) (w 0x2c1e883c50796 0x8ac159861a8abb 0x1cac48189130dc2 0x144c2c586070c9e)) (q (w 0xacc21987068567 0xf2c1d28b6f0e32 0x149439f83b507a2 0xd1c1e287010dfe) (w 0xd2421c834d0016 0xace1a6800b0796 0x11bc35e865f0031 0x18cc13f89a7187a))) (q (q (w 0xd1c19e859f0c9e 0xf2c1d28b6f0696 0x1cfc00583d1078a 0x156c2ae87030a4a) (w 0x19c3454019876a 0x11bc38d89cf0eee 0x45c3a987590b42 0x129c30c8937122e)) (q (w 0xcf436e846108ca 0x1574381834b068e 0xd4c22184450b9a 0x30f421184f106b2) (w 0xf2c1d28b6f06fe 0x162c00583d1078a 0x2f241da85d10ab6 0x1c0437f80190e0e)))) (q (q (q (w 0xf141a382b3069a 0x18f438c40198016 0x6644b86e50032 0x2a72159c5cd08ed) (w 0xcf621e845513d6 0x186a1a6c7d713b5 0x172c2be43a585f2 0x46c23243c58b9a)) (q (w 0xf461e286188797 0x10e608481190e25 0x11be03c80830e25 0x40f580b500e1) (w 0x1cb413a40018006 0x25b2038c53b0007 0x196c15f85cf0baa 0xfa46188374816b))) (q (q (w 0x2b5c30085dd1606 0x260c42381f303e2 0x57a13ac85d117a 0x269c50883dd147e) (w 0x144c38e8725121a 0x162c290415f86fe 0x10ec22388cb02be 0xfc5c285131132)) (q (w 0x15bc4568aa50e0e 0x18f447388e10aa6 0x1c8c3ad89b482bf 0xd3c2aa85130a46) (w 0x17744b8846505de 0x18f4473815f0c02 0x18f443e415f91c2 0x188c5aa885886eb))))) (q (q (q (q (w 0x1c8c385875b1692 0x9ec4f6852110f2 0x23b40e582510b16 0x21d409b85131132) (w 0x1adc39543e992ee 0xfa632188d707d2 0xdfc09b82b314e5 0x8f42f64523921a)) (q (w 0x21d429188cb088e 0x148438e87230eb6 0x18042b788ad0b16 0x239c28981e507d2) (w 0x148a11ec3750c7a 0x148438e87230eb6 0x22b446588750b16 0xdd411e893d130e))) (q (q (w 0x57c09182c30faa 0x18f447385190a26 0x7cc47081f103ca 0x1b40338a4e82bf) (w 0x21740af88bc847b 0x211c47882750f66 0xee01d88b882bf 0xcec597825903fd)) (q (w 0x190c2b5821b0bfe 0x258c0b44275950a 0x5ba161c94b02da 0xb0e161811b005a) (w 0x2c1a13ac2b104e9 0x7fc117823304b2 0x15ac10d816f0236 0x22b41e68ba683ff)))) (q (q (q (w 0x1c1c4d8818700b6 0x5bc11a81c7022e 0xcbc19682ed0f1e 0x235c1138655053a) (w 0x1c1a0c3c12b0fea 0x2c840c38059046a 0x2cf42ec85df12ee 0x239c0ff86030c02)) (q (w 0x9d4158816d0c7a 0x149a0c3c8f1108e 0x26a40e384250276 0x1e3c456887512ee) (w 0x2240478601167a 0x239c3fa8187043a 0x211c13a88d70c7a 0x252c0b6418791e2))) (q (q (w 0x61a0ffc16f0236 0x29920c3c8470586 0x266a10ec4b5082e 0x173c5784187830e) (w 0x22f40c3815e84eb 0x126424e8a8282bf 0x2aea0c3c50b0a1a 0x67a161c5f90732)) (q (w 0x2eaa1bac0d901be 0x164c31143998896 0x96c01a43e985f2 0x96e01b8a74806b) (w 0x19843ad8275057d 0x162c11587270e46 0xafe1b583ca84eb 0x118a0e7c117039d))))))))) (q (q (q (q (q (q (q (q (w 0x22f21b5c44b0222 0xbc3cf43cb9792 0x73c173816f08c6 0xf3425341cf893e) (w 0x15a435644258786 0x12dc5c444a790aa 0x14963598bb28a47 0x77e0ef8b1504a9)) (q (w 0xbbc18687bb0c35 0x77c145833b0672 0x215c0efc6070b16 0x10cc32185f110ba) (w 0x20b212ac8551562 0x95630182550ad6 0x149e3ac872114f5 0x1eba29dc0830055))) (q (q (w 0x24ac539455d878a 0x20b22bec60711f6 0x190c12a45cf8ade 0x2e3c3068aa884ab) (w 0x175636186bf0cda 0x2bd2259c4b30d31 0x17c65d8814b0292 0x24ea306cc150055)) (q (w 0x1d644d387210496 0x2f2a125c5130ea6 0x154c2b588571452 0x12dc4288b3d0c7a) (w 0x216c12a88530846 0x2c4459e88508c37 0x29cc33388548c9f 0x1c2c38489131252)))) (q (q (q (w 0x193c4dc88568cb7 0x21542c58c008c9f 0x154c2b2856b10ae 0x108c303861b0c9e) (w 0x95642d825510a6 0x216c12a843310b9 0x12fc2be4255905a 0x15960a287dd1092)) (q (w 0x21542b28baf1059 0x183a2b2c84d0476 0x41c42787bd087a 0x1ec07283b50216) (w 0x5b457981691572 0x181c32d460f909a 0x1ef456683888c37 0x13ec0e381cd0fba))) (q (q (w 0xe243ee464f8852 0x213c4b7811b0382 0x196e25b8ac08713 0x33406383651655) (w 0x105402d8053076e 0x45c08d84fb076a 0x39432d884f0712 0x1dec55c823502de)) (q (w 0x183c095861b0c9e 0x21342b28851096e 0x105453984a686cb 0xe26303861b09ee) (w 0x162c1dac55516bd 0x11e41bc8388894f 0x1d943b389130dee 0x213c4d688571552))))) (q (q (q (q (w 0x213430688530c0e 0xbd21c4c85b04aa 0xe2421e865b02c2 0x183442983650f36) (w 0x58642d8255109a 0x5821c4c98d1059 0x214c1b2879b14d2 0x216c12a884d0c1a)) (q (w 0x21442f9838882c3 0x954426816106cb 0x2634015416190b6 0x58425b83648713) (w 0x954426860d10a6 0x173c2fe416190b6 0x2174426863f0bde 0x58642d825502c2))) (q (q (w 0x13da12ac43d0d25 0x208c15a436593c2 0x24a42ea8048856b 0x149c1e84049934e) (w 0x1134419839e87a3 0x1b4033864c873f 0x15962b0802a8a4f 0x242a2e7c37d08b1)) (q (w 0x175620284011242 0x128c307c5f303d1 0x128e1f183cd0802 0x26f230dca250055) (w 0x5140b6464d8852 0x236046802a8c9f 0x198625f81c509f9 0x174423e83790a71)))) (q (q (q (w 0xa042a645398876 0x17e41c985170abe 0x2bba2dbc5b70b76 0x105c27b4085810a) (w 0x10fc2e744178976 0x1d4411345bb8882 0xe6e1cd883c8b9f 0xaa332c11b1659)) (q (w 0x29e439c46678112 0xfcc06c83488d17 0x2d6a1a4c60f17de 0x184414243f3897e) (w 0x122c1a489928c1f 0x149c36c46a3888e 0x1ab6303871e8a4f 0x167c2aa868b0b85))) (q (q (w 0x1f0c08a87a08d17 0x113c0a646b3909a 0x120c1d889c0829b 0x7c1af43b18812) (w 0x11cc2e8804486bf 0x1164d3890d08f2 0xd1a204c451136d 0x621a3c52d14c2)) (q (w 0x16621a3c34703f6 0x47c00c445183f2 0x23dc294410d821a 0xb241568018823f) (w 0xc6a0fdc2cd03f6 0x12743a644838016 0x5fc0dc45998932 0x8ce11982968d6f)))))) (q (q (q (q (q (w 0x175214bc12515b5 0x17e42f845d589d2 0x128e20184a28be3 0x92a10ec37b0439) (w 0x6fc337424b8aae 0xd061a0878a8cdf 0x1a5e34b8ca10d35 0x6234dc2e90371)) (q (w 0x7cc49f46bd801a 0x2632103c517040e 0x1bdc23a46bf8be6 0x2aa45d9876702b2) (w 0x29d20acc4b70b3e 0x9cc29f46c38232 0x135c0f1426d84da 0x6ec06f81b883c7))) (q (q (w 0x112424c807681bf 0x2d2c4b9822284e7 0x17ac57344d783e6 0x110422c46dd8cca) (w 0x1b9622e8457087e 0x342380c9b30455 0xb2416582ef03ca 0x12bc4cf40d18b16)) (q (w 0x29cc1b0470389f2 0x1c5e08b816e86c3 0x1c6e21481c709fd 0x62335c66b1095) (w 0x5b4566823500b6 0xf645d089848e3f 0x162c5d088928e4b 0x68c1f8819e8e4f)))) (q (q (q (w 0x1c2c2e689de833f 0x169e2d380b88347 0x129239fc5b10511 0x4cc23c47458846) (w 0x14bc0fa85748e97 0x8c1a245758a52 0x1b603683ac868b 0x8b21d6c3cd0c1d)) (q (w 0x8b62e085c70492 0x28ea02bc40d00ad 0x100c0074249954e 0x33406283e7086a) (w 0x2532039c0b100e6 0x28ec0b040c589aa 0x10365a5816087cf 0xd0221ac6110c69))) (q (q (w 0x1a5a307c903121a 0xffe47c862b07fe 0x62308c4e915d5 0x51c1cd46978216) (w 0x4ec2e686ee8737 0x1f1425c886514e2 0x17344f147518fce 0x1c2c4ab82f713f2)) (q (w 0x1ec5e7477b89fe 0x1e2e09f80188eff 0x13941d647978efe 0x84e13e82128f37) (w 0x9f62fb84e51105 0x623cfc49d12e9 0x9f453347af85ce 0x1eee0478c9484fb))))) (q (q (q (q (w 0x136428381e90951 0xe361e183cd071a 0xd2a254c8851249 0xee231836b0076) (w 0xdae37781c11259 0x117217fc2ff0f41 0x7d4015450793d6 0x1bbe07c892483eb)) (q (w 0x15723deca0b08f1 0x10f42aec58b0ab6 0x12b421d847c8faf 0x1ac0ea855d06f2) (w 0x1824257891880d7 0x21d434687de83ab 0x1f7625684b70972 0xf3a3b0c7611719))) (q (q (w 0x27a45c688fd008e 0x12bc4844047896e 0x240c4898860879f 0x48c5cc47f98b16) (w 0x183c39b480582c2 0xbdc311460f8e72 0x4f41c08478900f 0x204e30483649017)) (q (w 0xeec2a589530779 0x171614585c4902f 0x1cec22a8023008d 0x1d6448689290dd6) (w 0x12dc1ae843d0ea6 0x2a1445f404798ae 0x162c1e28aec9037 0x26cc55743c58ab6)))) (q (q (q (w 0x208e0a380189043 0x2ec231ec63d0055 0x17442ae48239046 0x15763ac87210a3e) (w 0x208e41181411761 0x27ba415c14515e5 0x20b625f83170382 0x20ce5508c651535)) (q (w 0x2c7241ec047155d 0xb240b04847951e 0x21262c58ace8593 0x28ca40ec81d1751) (w 0x4dc5da40f381e6 0x3600683d49097 0x1360268059102d 0x5e00b80130d79))) (q (q (w 0xf562c5855d155d 0xf522aec9510eb1 0x245a1eac3550ab6 0x3235ec4af0c12) (w 0x102c315400d8026 0x103c3ae876b0c32 0x24a44d083110c0e 0x10bc00b40138dce)) (q (w 0xf0c2028ad08817 0x10be1d682850c62 0x2d4a40bc0250cd5 0x213e5fc884d9256) (w 0xed445483f70e49 0x162c36280dd1802 0x1cb4481859f081e 0x29dc3b4873d0ece))))))) (q (q (q (q (q (q (w 0x2fe43b289130c0e 0x280c3d243f78aaa 0x311c0ef88a28e4b 0x22b431e88a50c86) (w 0x190c0ef48519792 0x161e494858690a7 0x214229ac53505b5 0x5242404855982a)) (q (w 0x16445c04149889e 0x219423888668903 0x215e0b082dd10d2 0x215442b81f300bd) (w 0x2bdc2ed823b0ade 0x215e0728a7c80bf 0x584168835d0f3a 0x1b8429a8aac85a3))) (q (q (w 0x1d9414584150d5e 0x132460283bd0eda 0x26ac02d83171676 0x1e5c09587330fd6) (w 0x23c2cf8baf046a 0x21a43d388cf0546 0x215431e843d05a2 0x181c57b80d70ade)) (q (w 0x30b43c242d182c2 0xef4388829d082a 0x26ac02d876b180a 0x1f8c00c89a91222) (w 0x15bc5d782350f2e 0x206c433808f0c4a 0x8ec2b782d10f4a 0x1e0a02dcaf701ae)))) (q (q (q (w 0x1054602829d185a 0x1c7c14383bd1356 0x1f140b6892f14fa 0x1dac48987111856) (w 0x23c5c684b70eca 0x1e8c57f88af1162 0x17c053816100b6 0x18f411d8af701ae)) (q (w 0x12202dc56f10aa 0x29cc49b8753083e 0x144c2cf858b0aaa 0x18f443640498c0e) (w 0x1262d4804880bf 0x21bc1a1892900be 0x162c2388a33146e 0xb7443480f90c0e))) (q (q (w 0x1bcc45f405f90aa 0x230a053c8cf11a2 0x1bac25488c50092 0x1d4c3ac875d1252) (w 0x103c30380a714e6 0x215431e805f0d7e 0x126303804880bf 0x205a053c6bf115d)) (q (w 0x244c1da822b1742 0x1d9420f841b1206 0x162c0538b8d0ec2 0x22dc57f88b10aaa) (w 0x18f402f887b116a 0x5641ae405f90aa 0x230207cc607087a 0x18f446c80f90d7e))))) (q (q (q (q (w 0x17c4598855119a 0x215c1ae405f80b6 0x5663d486bf1182 0x1afc46280491185) (w 0x1d4c494840f0c7a 0xa1e303858b0c32 0x5742bf85bf00a9 0x1c4414384b7171a)) (q (w 0x18643a9875d1252 0x16c0ac86070b16 0xd3c1da415980be 0x1d9420a8903077e) (w 0x181c2aa8bf91802 0xa2c60c415d8b16 0x1cf411585c303ca 0x15543b287691206))) (q (q (w 0xa2c1008ae0850f 0x23c2b78c19044a 0x269c631822685a3 0x8ac352871d0516) (w 0x162c04782d103ca 0x23343d3859f0aaa 0xd0e2b7863d119e 0x23c05384b702b9)) (q (w 0x56445a88b30f46 0x18f402d805f0686 0x115202dc56f10aa 0xde457e405f887a) (w 0x5662fb83ac814f 0x8d20aec30502c1 0x23dc23040918122 0xeb64e38bf88687)))) (q (q (q (w 0xd8e2c5859106c5 0xc8431f86151321 0x7e418182c6876b 0xaac18c8afa83f3) (w 0x13440b04305860a 0x1244958aae8633 0x4dc0e585248093 0x12d427b44a9896e)) (q (w 0x13bc20844d18836 0x149655e881c8823 0x9162c782450a41 0x582022c37f0089) (w 0x3440b041238246 0x4b6096852681a3 0x27fa08ac11502c1 0xe7a293c41f0b22))) (q (q (w 0x5821cfc3cd09ca 0x24ac61542ad855a 0xbdc18c43cd97f2 0x1f6432085d48633) (w 0x1bc43af8a1e89cb 0x14d434181948a6b 0x7b60f681608aff 0x582163c2c702c1)) (q (w 0xbf40b042cb8596 0xc0e181816085fb 0x58208ec11d02c1 0xac409442cd859a) (w 0x42608481608253 0x582088c11102c1 0x4940b041198232 0x7c60f88160824b)))))) (q (q (q (q (q (w 0x582185c2b10615 0xc040b042ab8556 0x7ce0f981608603 0x5822c7ca9b02c1) (w 0x2c340b045bf9612 0x18563ab81608bab 0x5820d3c1a702c1 0x2e740b040098012)) (q (w 0x1bce56f81608dc3 0x582399cb6702c1 0x25c40b047579266 0x85e10b81608ec3) (w 0x58240bc82502c1 0x31340b04825954a 0x216664a816090af 0x58205ec0bd02c1))) (q (q (w 0x27dc0b043098612 0x2176642816090b7 0x582430cc6702c1 0x63c0b0437386e6) (w 0x210e1588842831f 0x58214bc29702c1 0xe640b0486f95c6 0x21ee4c581608733)) (q (w 0x5821a3c34702c1 0xac42e7445188a2 0x81e10381608563 0x582086c10d02c1) (w 0x1b0c0b041fb83f6 0x135e26b81608b9f 0x582361cb9702c1 0x10e40b046dd8dba)))) (q (q (q (w 0x92612481608873 0x58201dc03b02c1 0x1eec0b0487d9312 0x20ce41981608f77) (w 0x582424c84902c1 0x7e40b048839686 0x586182816083f3 0xc1645d863d1169)) (q (w 0x2324442c32311e1 0xcae19584cc9173 0x126e24d84a1002d 0x128641c856b1035) (w 0x133630982ab0bd9 0x102a2f6c8550055 0x2af40ac440b8856 0x56626d850d0816))) (q (q (w 0x2dd21a1c4470685 0x84431d442b8bee 0x1e642d785671502 0x11f42f385e308fe) (w 0x1d32108c3930bf2 0x30aa248c49107c6 0x26cc4cc43b38766 0x111c5a2456796be)) (q (w 0x21ac41084a68b5f 0x23c053479990ea 0x1c8441b893b094e 0x1d4c3ac8415134e) (w 0x14cc57f8aaf126e 0x29e2c586070aaa 0x1fe45aa8025184d 0x206e2c5891310f2))))) (q (q (q (q (w 0x208609d84b91865 0xb2a41bc5b70e85 0x132413f48ff8bbe 0x8a46378222920b) (w 0x1f641f1894c920f 0x23fc2ff43e389b6 0x15ac46986009213 0x230c0ef88c09217)) (q (w 0x24ae46486430c7a 0x190c49589770bfd 0x232427984a11192 0x45c24b8b848943) (w 0x15642c583d0925b 0x26342c0889e87a3 0x18fc46584a1117e 0x18f446185550b16))) (q (q (w 0x32c446085ff1192 0x311c46045819192 0x25dc31e88c303be 0x1dea499c8c90b02) (w 0x1f1c4578935839a 0x41c085878514a2 0x1e423780890872 0x22fc0b68169175e)) (q (w 0x96c4d749378942 0x4fc3f1814308de 0x17ec31e81a9126e 0x96e2c088c91266) (w 0x1f1a3f1cb2115e5 0x11bc21c81070ec6 0x10e60b6816900f2 0x22444f8c2f0f09)))) (q (q (q (w 0x24443b58711011e 0x96c4d488670fd2 0x23242c089770bde 0x6aa237c4a1117e) (w 0xbb43c28171038e 0x1954196832f053a 0x8d438989ab044e 0x1f8c21c812b08de)) (q (w 0x96c3f489a9062e 0x128445f89330bf6 0x17bc4bb85df0bb2 0x20e4464858110ce) (w 0xf94200800c8357 0xda42b6895b0776 0x2c04284490bce 0x36015861b16da))) (q (q (w 0x12746148b41002d 0x1ec03b836904e6 0x3415f8b6d0032 0x15b429e83ba80ef) (w 0x2db400c807b0056 0x361b4800d057e 0x1ee480884b10cd 0x2dca042c1f30055)) (q (w 0x44416541f38bb6 0x43e087896084b7 0x9ce486892912c9 0x100622d86410a19) (w 0x286a043c0870055 0x18544224439801a 0x21c40684390222 0x2c42c88448893)))))))) (q (q (q (q (q (q (q (w 0x10e621c84498892 0x11ca237c29d0055 0xe1448689a7152e 0x1a4a250c4b50b42) (w 0x13e448a8591146a 0x1a040c944f98972 0x12dc2cf82728a7b 0xc6617783188adb)) (q (w 0x23722c0c4190b81 0x99c46e427184e2 0x1ff4372426784d2 0xf6407b882e84d3) (w 0xaa07bc45508ae 0x2fa446442938526 0x311c01543d99156 0x185642888348bb3))) (q (q (w 0x133a30dc2dd0f41 0xb32267c74d0c7a 0x31ec015465583e2 0x140628086c48d03) (w 0x22aa0f8c1f10055 0x225a349c14712d6 0x1b16015808100ea 0x1c4e21e84b90651)) (q (w 0x98e13181ef0055 0x60a3b1c6090c39 0x38426b4183855e 0x13fa070c561081a) (w 0xe4c04a42af839a 0x232453688f0812b 0x104e05d8412881b 0x14aa26bc1ab0e49)))) (q (q (q (w 0x2d3c31645618ad6 0x1fa610b802a8e4b 0x2a2114c2290055 0x205c00c40a98232) (w 0x10d2054c1ab0152 0x7b401544358bee 0x1ff603c802a83db 0x205e0a3880d82da)) (q (w 0xaa417c56b0055 0x17a4164420f841e 0x6ac40b80a8906b 0x207e275881e8153) (w 0x2c4039832d0375 0x212e0a388869073 0x18f4428c0491149 0x22ac45388ad1146))) (q (q (w 0x219e03c801890b3 0x20e4379488795e6 0x5040a388969073 0x836106802a828f) (w 0x172c38486d11631 0x23764f184ff13fe 0x7343f988390f19 0x2f1c27f84ad0382)) (q (w 0x1f4c211882709e6 0x2406521802a9073 0xb22499c1cd0a45 0x253c3e949378bca) (w 0x24ee21e88d510e6 0x21a43ef871b0ef9 0x253e658802a927f 0x195643e86550f5d))))) (q (q (q (q (w 0x623d7c8b91175 0xb6173816f005a 0x1f4a32ac6550055 0x181c43987f3105a) (w 0x181c4d489ee90fb 0xac10b88b09173 0x1fac43489cb12a3 0xaa4a9c0a911ae)) (q (w 0x1b74433495b94fa 0x22ea36ec16f104a 0x3844724867910a 0x2f400e861f0ab2) (w 0x1b7443388bb11d2 0x2a432086430016 0xac4ad86550606 0x22144138c9a817b))) (q (q (w 0x38605482fd0606 0x1b765428ad71211 0x54c0aa88251175 0xc0c23581dd0432) (w 0x2c3fb83e68433 0x55441288668fef 0x24ba412c0a908d6 0x20940d4893903c2)) (q (w 0x8643fb821f0672 0xb9c0b781690b9e 0x1b7407083030152 0x19544ad802b017a) (w 0x2f4005885c817b 0x264449d40bd8056 0xbf40ae80a912e6 0x1954015800b0866)))) (q (q (q (w 0x78440740e1817a 0xc0c18d833883c3 0x86632a80e103c2 0xbf410fc9730055) (w 0x195407081e10432 0x188c2688b3081c3 0x22f4499878283c3 0xbbc05487e90f8a)) (q (w 0xce210cc95102ba 0x2c3c3f58939043e 0xbbc05488d710d2 0x38400582fd0606) (w 0x303a36ec655017a 0x12dc30e8365008e 0x23bc17a47f78c0e 0x24940118699096a))) (q (q (w 0x28f43058b190b26 0x1c2c4f189ff12ae 0x1e3c5ef8429039a 0x1fdc47688750faa) (w 0x103c10c843d0dba 0x2f40ae82ef0152 0x2c1f3826501c2 0x1de43fa40238caa)) (q (w 0x1aac10cc8750faa 0x1a6621e846b1352 0x235c4348b0f0fd5 0x70445c46998d32) (w 0x85c3e288bd0dc2 0xc3434c89530056 0x8c06086f30b1e 0xbbc054846b0016)))))) (q (q (q (q (q (w 0x38405e865502ba 0x38621c88de8047 0x574177869912a1 0x1fac43483170c4a) (w 0x85e05e86550152 0x23522c7c0bd0fd1 0x2f410b88d70c7e 0x4ec1b542178046)) (q (w 0x1fcc43987d30972 0x57417780a90c7e 0xdae10b86550046 0x21943f386071059) (w 0x21b234cc8bd0f8a 0x1d4c02389291552 0x10f410c86070c3a 0x191431e858f0d32))) (q (q (w 0x8c05e815d05de 0x85c1b589a90caa 0x2272011c0a908d6 0x11e57f83050c66) (w 0x325c0b485cf0f15 0x72011c02b0046 0x7401540bd91d2 0x866430802a842f)) (q (w 0xf2c4c0436b8c82 0x13ac1b5458f823a 0x154c10b436b82ae 0x23c447680a9150a) (w 0xdae011858f06d6 0x8c4c080a90646 0x46408480190d02 0xbf437d43238046)))) (q (q (q (w 0x24e455f81bb0366 0x5b42b9804b03f2 0x4540a18c7b0efe 0x640ab84eb0a66) (w 0x2a1401181190212 0xc8c32185ff0bbe 0x21ac4e588b28097 0x2a4015818f0fda)) (q (w 0x214c3218023023a 0x1514025836b0646 0x23b2025c3230c86 0x2f400e843300b6) (w 0xe8c011811d0152 0x10cc02d88e0803b 0x47400e855511be 0xac3dd83a30046))) (q (q (w 0x22f200ec15709d6 0x1eec4598433014e 0x47400e815709d6 0x744c0802b0046) (w 0x2604011401d8046 0x63e58888bc814f 0x22c400e8b1112f5 0x8c08e80a90096)) (q (w 0x22f44e182188367 0x8c08e80a70366 0x85a053c15709d6 0x2494376873d01f6) (w 0x234410b41b38ab2 0x29c07285590366 0x6ce011804b0152 0x1e0410bc70b17bd))))) (q (q (q (q (w 0x228422b883312ae 0x3940d986b3115a 0x10f40ab84eb0046 0x12c054801d014e) (w 0x24a418683fe8367 0x1b9c2608591066a 0x28cc17782f905e6 0x2284518892504fe)) (q (w 0x181c1ae88d10f92 0x454072840f0366 0x74053843d0046 0xffa0d9c04b0152) (w 0x2de44d3892904da 0xbcc37384c10b22 0x9fc2ac8a3305f2 0x2284518892506fe))) (q (q (w 0x181c1ae88d10f92 0x1540154219887a 0x23b4456826d8ab2 0x103c0d9863f0432) (w 0x12c011811501ca 0x6ce05480a7003a 0x8660d9801d1155 0x42408c8839112d)) (q (w 0x255c38581b3003a 0x86452d812b124a 0x8c0728115014e 0x12c0d988d50152) (w 0x4743dd814e803b 0x42408c8897104e 0xac00e88e50046 0x187c10388448097)))) (q (q (q (w 0x239402588ab0aa6 0x74011811d0232 0x13042d380128097 0x2d544f98a3301aa) (w 0x1b9c494890d087a 0x181c49289a10eba 0x12c05e802a814f 0x74182404b8152)) (q (w 0x12e011811d0096 0x236446785691509 0x1fbc31c874f0cb6 0x10cc473877f10da) (w 0x464084871901ca 0x12c31e88b50152 0x2f600e8023023a 0x2f2443680a711cd))) (q (q (w 0x39405e88a5081e 0x18f43e6811d116a 0x7401181150096 0x315c43640a78152) (w 0x47445a80bd114a 0x29c46780a90046 0x356025863d003a 0x20cc4ae82af0f11)) (q (w 0x233c06a882911ce 0x24944ab870b014e 0x207c45a87cd017a 0x47400e804b0c7a) (w 0x2a401180e5022a 0x1a343f7401d82ae 0x2f1c3898605095a 0xbdc31e84230c3a))))))) (q (q (q (q (w 0x26843ae89570e16 0x7407f843d08ae 0x8c5e488ce8047 0xc1c01540238c7a) (w 0x207c01187cd0097 0x8e31e863f02ae 0x18f401181b10055 0x16f422b40238c7e)) (q (w 0xc1c42187c30d52 0x18f440f82b7127a 0x17bc31f801d02ae 0x18da053c43d0056) (w 0x1f743ef8a4b076a 0x1cf407d86d911de 0x103c22b8a5b0dda 0x10f40ab863d103e))) (q (q (w 0x12e4256863f0c4a 0xca054c4b5095e 0x1162019c63f0c92 0xc8452582d70fe2) (w 0x2a40778033061a 0x12bc25a835106ae 0x5e419e84ad0972 0x18f440f85590846)) (q (w 0x189421e801d02ae 0xca054c0a70046 0x1b9c48688f3095a 0x18f440f80ff08ae) (w 0x29c011843d02ae 0xc1c3e540bd803a 0x55c31e881f056e 0x21a206ac5ef0c7e)))) (q (q (w 0x2c8c3f640fb9792 0xac1698321056e 0x269c07d813b017a 0x3fc22b8a5b0dce) (w 0x17bc31f843d003a 0x2f605480a70046 0xaa084c04b0f69 0x42409d883f01aa)) (w 0x18fc0ab863d103e 0x18f440f80330642 0x10982ae 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,21762583412625716782694409),(1,108505150873358752861700110),(2,1769950938648330244),(4,1026937826451808308),(5,163),(6,125908377215129),(7,8191286701271551254663),(8,1013428126947205273),(9,12581251475901770219575),(10,77078097766906256881344662),(11,14631420108),(12,9798992004),(14,1253428),(17,9408960958018571919445),(19,126034243265919892595023877),(20,936845489248256133),(21,168),(22,90719978160274),(25,1148554809076859042),(26,108312969576589),(28,70126147164364328548991125),(29,66498779134963013769019444),(33,70126147164358281033916580),(34,1022627332334852472087108984886),(35,569516498518984145617468186708),(36,314468810313190573576125218882),(37,140754602442909),(38,70126220915305778919956615),(42,761166618121920597),(43,126457260597391),(45,9187433422340620279880),(47,186922815889476),(50,12101532526851584565255),(53,9076766413716831510601),(54,99135754491495030840303621),(56,2231322579063310801896093310566414),(57,554657590384801166672232849543),(59,1031448024021803161),(61,117658347577367),(62,13490004103),(66,15369281588),(67,13490004101),(70,13490069641),(72,60452489775871791901753476),(74,9408879932815282159817),(80,136350045757463),(83,9408960958017565270088),(84,9408960958018236375125),(87,389300641935232441916208542080267184160785),(90,382838957232390164),(92,4021795574920528740398),(94,9408960958017565270045),(97,12101532526851450413073),(98,140202833838299),(100,4219248806174810695723536633364614),(101,12986944721041146249247),(104,801722104445444148),(105,609136323133382041685091147919),(106,9408960966818087600156),(107,1112515015532159109),(110,314473646274736963223181254703),(111,999903581552402574),(112,136353737678948),(116,15089733919008555704326),(117,15089819494548301324294),(118,10268770325),(121,4501491989479633952793),(122,108202919607636519708975187),(123,56494340003892123499809954842330857497),(124,4685936918815998386201),(125,140204443435062),(126,13134550211474074804297),(129,262470492037476332790507159556),(132,42374193235327125370474653619042312220),(134,86321663098932),(135,1031441426146369683),(136,117107988783156),(143,71335183677961896652873934),(145,117108525670452),(146,117107988668468),(147,136904567431337),(148,7822122130718134927413),(150,465523892308099012833420471533647876530185),(154,124825649627337670324174870),(163,1117010915356762244),(164,1108007568553533587),(166,7933050298088102748294),(168,1117016417612955807),(169,1153018273174143135),(172,1153061707440644297),(173,125351036887065),(174,12684861492),(175,139649050722388),(176,1126002721851416628),(179,4685936917166730920009),(181,968391028141875336),(188,3800466180030908219465),(192,1148538315798208669),(193,9224227824150619857043),(195,77379738971042149819809991),(198,9408965512752537133215),(199,76774611428940299215994953),(205,4685968447862620012592),(207,923341288241315988),(209,23690108988),(210,990895282651873413),(211,564567156693471051244406808628),(213,14362550358),(218,9371648620261259255829),(231,8301994188960907337876),(233,15089819494550180372486),(234,486442092177580064),(235,1040449724912705683),(236,140752589652175),(237,67707889638217550969118853),(239,140746012024933),(240,940940818908075296045853425693),(241,1153045214363558047),(244,1108007568553976006),(245,1315079681447600132),(246,11611185204),(248,11074052148),(249,1148548762098712766),(250,15369281669),(251,12101532526851584630801),(252,125906028175412),(253,1031427678694064180),(254,38387195193903562189226006),(255,9371905343586525315198),(258,108202919607636518232317959),(260,32040297616812779986280454),(262,15503581351),(263,15503515783),(264,9408879931166014693577),(265,126456656355462),(267,228704928374801),(270,3579060206902842753046),(271,12483698850),(276,127555161325704),(277,1603340847884836900),(278,911157118285257446600089124880),(280,7268791877096472420489),(281,779206857906569349),(282,10268860552),(283,123323420585954958589034527),(284,210474592351185512525199491089),(285,136904567349449),(286,68623504908040331697814292930874253321),(287,75264118773201901591314632),(288,102266259734690),(290,111234309981779505667915821),(292,636364051308904352437985411124),(293,115154243088435036375621705),(295,141303955308598),(296,436899197472735254),(298,436896998315253785),(301,959364588171845684),(303,15906414781),(304,1941645),(305,8707894630471481794700),(307,945894393560854487196821233711),(308,8052958443916097734495101457440774),(310,477438191189270601),(312,911232072313289886909969596463),(313,15237582622516214161430),(314,3800484175735437950996),(315,126455716831366),(316,4685959440663499751472),(317,13208337187768711438383),(318,631417127814501693307265138836),(319,572013783833829449),(321,85765463965721),(322,77380661420849021262217422),(323,7768779433092912015991950239653989),(329,1450159),(331,1044961021926613044),(335,210015244574782),(336,136902620463176),(338,1153058409374793830),(339,4685968444562810036279),(341,12550823988),(342,12013690932),(344,70126110014145709307101237),(345,1540298698364862486),(346,1153061704151875741),(347,1153058410315161769),(349,9408839379524156366998),(350,15385071003414905135125),(351,959382182840967301),(352,436891499952046112),(353,1040455223410835663),(354,33249445004549917436936224),(355,103366039732276),(356,103366039601204),(357,97867541938228),(358,103365100077108),(359,1720444883556556839),(360,616554894322293183389673250917),(364,1022571721747150195295640870967),(370,14020011913369404932124),(371,10268868743),(373,1112506219103461523),(378,3579091736498884837398),(381,32038784983802034472189980),(382,12685107252),(383,109961363914805),(384,103916399468596),(385,12684992564),(386,14227914836),(387,1153061703682113693),(388,77075441242078467832651828),(389,851282595698409525),(391,144295676237479092629783422816950273032236),(392,1720444884026351671),(396,117108256514077),(397,140200551743650),(402,32644834507272616415625236),(403,1585336894333050953),(404,3579091735399373602836),(405,462801633230767016998571444031535125348372),(414,3800421139086362353732),(416,7221384601927126756510013545693188),(417,8449599697538193727694),(418,30225949719762040950767622),(419,574473397570477062181033656372),(420,75263823593770421912248452),(421,950348591616016516),(422,1044961022799651012),(430,572010484829167636),(431,11953868503918762827785),(432,114859906903030476199993348),(433,812186592784456873911763148870),(434,549492487162036284),(441,74659729681894429093560372),(442,846763051743076492),(443,1026937276964839556),(452,16712122569),(453,262474119257666047147497807878),(454,77380329266848659832119452),(458,7933005284632488460420),(460,117111142899764),(461,1040449725516685447),(462,3579091735399239286804),(463,9408947489558740263112),(464,70126184003803232857030790),(466,1711434935858208797),(468,1121520008984854582),(470,572013784035213392),(472,74357535124984168784773257),(473,38386973864497124944904221),(480,15053020595190753755202),(482,3726625153942532038685),(484,193520556253201),(485,1121520016501489748),(486,572013783833550877),(487,1540284404982276118),(488,56631627522121),(489,1841999188716781584),(490,69825767055433),(491,507587455961990950708201242668),(492,103372308125991632708026390),(493,1878068120527716429),(494,12617964804669589348377),(495,15495751454661412421644),(497,140202833797325),(499,103915527094324),(500,25501736989),(502,13577290084189959757871),(505,1585336894332592153),(507,38387305946434395986911285),(508,13208337187768711651407),(510,2251609936497299083896645445173292),(512,1148554259522519244),(516,9076816019291618295955),(517,123709689569481),(518,9372063008610239365193),(519,67),(520,77078245480468785201930390),(521,71939277558301698171461791),(523,1585336894332985417),(526,15385039463372227321873),(530,123160135065756),(533,9408839394920943370390),(535,5192928283521803732420907654348956),(536,1117016417277452433),(537,2089209),(538,9445881505704759189694),(540,136354811519177),(548,1117018615965098036),(550,140202431144134),(552,8449626711987856973876),(556,262470492295739760873408970758),(557,1148554259522642124),(563,1022438075987951764),(567,1450129),(568,4685909891720541544473),(575,122060220711062),(576,2576135922632181341779228818333740),(577,17114325164),(578,1148536115969646727),(580,140754200477925),(581,120960574963845),(583,31133049971391630902763540),(584,1117015317967151310),(585,1711554781082394697),(587,92919269892229),(589,121510330744989),(592,15237479035876695269455),(593,9187487476534352683215),(594,1585320400517308441),(595,195719982784580),(596,38387453493357688700248089),(597,4501491996077509025817),(601,3991983132392807325053002493891056829720805420),(606,25503310013),(614,9408947487359112798260),(615,119860593524838),(616,193520556761167),(619,14362001461),(626,140202833797327),(632,267426484283635819374929559620),(636,3579060205800579653657),(640,4686022490508392906822),(641,6862963503626974257287),(643,180875367579668),(650,1153014424212332701),(652,15436906723),(654,905309847033135237),(657,572010484828962848),(658,70126220946838673094656133),(659,53331481821216),(666,237500216344596),(668,886439425257561279649062641747),(669,10268778629),(670,13023671549610718085140),(672,900789751375331395),(676,76775866388575340004229286),(677,1071984270166769830),(679,77379738718807581713547292),(686,14057162137485802512482),(688,9187541524128665510052),(689,7379161553578062700611),(690,15638257893),(691,267426484357436309217093320724),(694,15237582618668124790806),(698,614089594595439601950572183685),(699,1540298698834763798),(702,572012684321939487),(703,3136216726102398369804),(704,13577299093589848612937),(705,4685941425715100262473),(706,117108525703318),(707,227061969969255),(710,114860497680808464580567125),(714,1148554259388268703),(716,1117016417478811854),(717,15906472108),(724,14093884496543895789647),(726,311994441502579288907440308268),(727,1148536116775346377),(730,1724207860542239893189139798081553),(731,9372022475663905243337),(732,16040902799),(733,262474421304676026416498253830),(735,124807187562548),(738,1657421977034260560),(745,33551491928950896100589612),(746,124805576818740),(747,454916893577805856),(748,17181909221),(758,16711950408),(760,8523395679379462021252),(774,16711950537),(775,913631789253496119636640579588),(776,1148554259388358860),(778,136904298790984),(779,126450682732569),(781,900803493190098997),(783,136354743525449),(791,14093884489945752133694),(795,1153061708313116862),(798,2040039),(803,1751936540138848260),(805,1022563257273840241868556894227),(806,1585320401456832529),(807,118208171548808),(808,572013784303386684),(809,1842008532686258180),(811,1751958533056086060),(812,25703694444),(814,631424986976103888759909769366),(815,1013427028241186973),(816,12987079838375883300889),(817,1153045213960839369),(818,959382179619610757),(819,10268844169),(820,3350797),(821,2150158272584468679683760567369732),(822,14499618272979467206722),(823,47189743978921096183509524786616369169),(824,3252501),(828,3547417),(830,711654512695975969),(831,302084875858032722286481743892),(833,3547421),(834,3547423),(835,3350817),(837,4685959440113609506864),(839,3350821),(841,9150584977884982599752),(842,14794766178158820032578),(843,959350843269759108),(845,8191210156572640796814),(846,1842030525603495980),(847,9371972920119111884869),(849,9187478468785342161058),(850,4058770141607484588068),(851,462801633311871894194208710472142482882564),(854,4685909895566684586013),(855,3547447),(856,3252537),(858,3579091736497408442390),(859,8191210155471250104462),(860,140754200338633),(861,3252549),(862,486442092177580112),(863,136903627710633),(865,137999716352052),(866,136349240926345),(867,76774205852805246517149822),(870,1585320401456848913),(871,3481929),(872,1860043277530161225),(874,128452353191104577026629649),(875,1878052727767580698),(876,14610298737421724516418),(877,139654017458353),(879,9187514494832574906515),(881,1896082519909613618),(882,102762605759835960454053894),(884,1855542427017584676),(885,3449173),(887,1531271707766464537),(889,1153010575720194100),(891,3449175),(894,4685941425713019600934),(895,1026900988382969956),(896,1715930838569099300),(897,123323420585954959998599200),(898,12618036865013211799574),(899,1143994578694602878),(904,3514721),(907,117108525703304),(908,1035908187637710950),(909,193520556302353),(911,905332937045778568),(912,3449189),(913,3481957),(914,314473645684251962642765398038),(915,123324453603625287427956802),(916,572013784303370278),(918,3449191),(919,3481959),(921,990910129816969268),(922,7379400274594278998037),(925,1540282755446136851),(926,3481969),(927,77077544251975361669415054),(928,3023129),(929,1071983720276877513),(930,1585320400047546393),(931,4021795574920931483652),(932,1031448572636463213),(933,12617996332615759814681),(934,136354073264332),(935,572012683852177439),(936,64078898313317512500641845),(938,8117526762517597233299),(939,968391031362986036),(944,135802303709236),(945,25502113852),(951,1148531716178305178),(952,117108257243283),(954,3800466176182080241686),(955,29961965646353279914391515904291907012083186728964),(957,3579051200252001648669),(959,110511590154375),(970,1585320400987086873),(971,905310946544771204),(972,1144039656590442550),(973,9445881518899636953303),(975,1013427027905683604),(983,1144050659156983966),(987,1148555360443572383),(988,9408970012502665863330),(990,3579091736498079531030),(992,633902378396380561943999946914),(1000,38387896242240905932324934),(1003,55531176370249),(1004,140202833797328),(1005,8781695141208057897161),(1008,15906472125),(1009,117658348626053),(1020,229255154540612),(1021,3579051200253008257049),(1022,10268778631),(1023,136904567349417),(1024,32039670540121858879045636),(1025,1153061706769121439),(1026,117108995498036),(1027,208914457468957),(1028,136352931848208),(1029,12617996332615961337863),(1030,10268885127),(1032,9371914347487110922366),(1033,436900847009005628),(1034,1540281106178498585),(1035,14429659271),(1036,1585336894332592145),(1037,1032474033135604596423340163101),(1038,8560302679977648242821),(1039,15436374040),(1040,255046177048793809618980880415),(1041,8523395679379461972100),(1044,1157562008867946598),(1045,118208171548805),(1047,16712016101),(1048,70126147029229947958919301),(1049,1153061703212212276),(1050,124807187431476),(1051,9371986446866886279369),(1053,8523409190178344132761),(1054,4685927911616743645239),(1055,3800484190580992712726),(1056,1040449725517078678),(1059,74357498236005668173193351),(1060,1878082415454101556),(1061,118208842637447),(1062,210565000372284),(1063,572013784303648828),(1064,4665449423242904287042824617656386),(1065,1121520010797047909),(1066,136904298537032),(1067,135802303840308),(1068,76775202161599821709377602),(1069,103364630306868),(1071,1612398076529270885),(1075,1144050659022323799),(1079,140748361293876),(1080,8486204891529061244949),(1084,1878060425221546020),(1085,117110606028852),(1086,1116979579476500577),(1088,1531270607113789465),(1089,990909030104014900),(1090,1144050655397863509),(1091,761192459732664457),(1092,31435650338658765123092488),(1094,716156463525953590),(1095,8560050448708479811719),(1096,11811676221),(1097,15053020599039849799746),(1099,136349240836228),(1101,12618009843415648755743),(1108,208914457518133),(1123,1148548761964495038),(1129,1112516666678870180),(1134,255044967495721842240943144992),(1137,959377232891191449),(1141,1026935627428962436),(1143,14647106643980540108804),(1145,12618036868861838114889),(1146,31435797993689342567563332),(1147,1031444175731146949),(1148,210015244501054),(1149,1720444882952577055),(1150,1540282755446382614),(1151,135800693096500),(1152,12752224401),(1153,3416421),(1154,572013783363952671),(1155,70126183832651601798267033),(1157,1121522214451355812),(1158,3383639),(1159,2810185),(1160,1720444883153903647),(1161,3416445),(1162,3121505),(1163,549498534677430352),(1164,549498534677430304),(1165,4501460470880117825568),(1166,131401304367238),(1167,117108257128581),(1168,1153061708313116883),(1169,1540282755446104086),(1170,186922815889428),(1171,1148539965200285846),(1172,3383679),(1173,1026944424460935254),(1174,68916630976875147480506521),(1176,12617964806318856790047),(1178,3579051200252001624081),(1179,138001326964788),(1180,105014904504479),(1182,140754200109225),(1183,1585390224741105718),(1184,15638257865),(1185,1148505326489878670),(1186,38387896242242555669512224),(1187,3137889),(1188,1540300897656692758),(1189,9371662145907978174590),(1190,140202833854684),(1191,16712122597),(1194,1031448570488528965),(1195,3416405),(1196,2892117),(1199,1117002668414541833),(1203,210015244632126),(1204,572014334193737808),(1209,102266461036706),(1211,136905774579798),(1212,15975623494759893843988),(1214,711652309847171095),(1215,3023207),(1218,262470492037476332793191841836),(1219,17181909207),(1222,136905708085417),(1224,140754602557599),(1226,1044947826982305928),(1227,1878091761571389541),(1229,139648178307125),(1230,69825901404240),(1232,3514709),(1233,846827761556663722604560433174),(1235,3383655),(1236,1144031963700273247),(1237,11208433799),(1239,8560325171035266678918),(1240,31133418915280302805082134),(1245,10268868617),(1247,110511187476625),(1249,1157562007659987028),(1250,86321931550853),(1252,1116971878934913053),(1253,572004987136565279),(1254,25502195795),(1255,3449161),(1257,31435650338658765257310216),(1258,257520848090832965900962103304),(1259,572010485298741280),(1260,118208171548820),(1262,8486204919017993150497),(1265,549492486222348320),(1266,11990861078954968186946),(1267,14021128834667986165805),(1270,13208337187768913027151),(1272,572010484359159839),(1274,3514711),(1276,1531270608053510173),(1278,25502408764),(1279,486442091439161376),(1280,9445881514501254660255),(1281,117653515968537),(1282,15301713974),(1283,193520556646432),(1284,9113547359708362563741),(1286,116553870123033),(1287,1148555905367113890),(1288,3514697),(1289,1153018272503029917),(1290,1585320401456799761),(1291,8486461624749663240220),(1292,689132111680225296),(1293,16644243509),(1294,9371657643955940237345),(1295,1711554781082255380),(1297,1026930671908069430),(1299,1860040527677186103),(1301,1878058225996628004),(1303,990909030104015001),(1304,572003887423651860),(1305,549498533872025620),(1307,226506643775508),(1310,229253879201852),(1312,3984965147614192730144),(1314,609136020496080754009288392838),(1315,2924873),(1316,2109551359182891937089464029028360),(1317,105011816611870),(1318,2109568691251538281200733216997384),(1320,109960827248721),(1321,58654294939653462651035739978771669001),(1322,1585320401456832537),(1323,25692699076967891776733192),(1324,9408947493956786569375),(1325,3800421139085892173844),(1326,7379584922732985466952),(1327,7822131125819473125460),(1328,8560320698775009263749),(1329,1130456838153142304),(1330,29319919505397767626555414),(1331,8265123246852728389780),(1333,31133418946813199529541654),(1335,9076811512392852299977),(1337,25502367845),(1338,92919001415813),(1346,16712007905),(1347,123151745196057),(1349,15638241481),(1350,118211795779732),(1351,9076843046387410083975),(1352,549486988999696413),(1354,103367843513964111937658905),(1356,96768164659336),(1358,12101528030949210136644),(1359,1531271707766267929),(1361,12101532526851584565256),(1364,1720444884832018526),(1365,2150128559605231334346751075393563),(1367,25502408805),(1370,12581147876616525348872),(1371,16711950551),(1374,1040455223679312073),(1376,423386199433068564),(1377,103915527094429),(1378,122060220457095),(1379,69219305189672520399831245),(1380,122060220211335),(1381,4685855845774556110873),(1382,110511455936645),(1386,267426484283635815526437519368),(1388,9076843046387410583591),(1390,10537345157),(1394,13134550210374361653293),(1396,1720444882482815007),(1401,10268885125),(1404,9445881505700933525661),(1407,1035944471051493460),(1408,1035945576267300947),(1410,572016533283930160),(1413,12101532526851450347528),(1415,572004985458843679),(1416,572013784035156041),(1417,1148541614467629206),(1419,108202919607636519171989542),(1421,13208364209916567396390),(1423,1148541614467727510),(1425,13208332683068834390054),(1426,17114800343),(1427,4685864854623078293529),(1428,954848893111279751),(1431,135803981471877),(1433,1153025969889755293),(1434,1130533264211607716),(1438,16712007895),(1439,14093884489946423025695),(1443,1720444884026613847),(1444,193520556679200),(1446,1013428127148531847),(1449,208915732930620),(1450,25501851677),(1451,9408965508355497582782),(1452,1117010915759415428),(1454,1040453574143393993),(1457,990910129817288852),(1464,25502916735),(1469,1878058225996537901),(1471,229254953082957),(1472,2576128490155799620174094440783916),(1473,8560329699926614810760),(1474,8412674679794329354372),(1475,74357129229057800495366290),(1477,68916815457832183499653268),(1478,1720444884026662999),(1480,1657381844255637552),(1487,1121524411662123108),(1488,25502253147),(1492,1044949476249747589),(1495,110512261243030),(1496,8523395679379461947524),(1497,4686022494356415168544),(1500,1531270608053313561),(1501,13134550210374361784388),(1502,13134550210374361784393),(1504,208915396993053),(1507,193520556818505),(1508,17114800353),(1509,572016533284118608),(1510,968361341327933576),(1514,1612345298024783945),(1515,4058752123909030936608),(1518,8486263457566811160592),(1519,193520556285969),(1521,1108003720128938134),(1525,1108007568553951367),(1526,17114800374),(1528,17114800360),(1529,74357461301979076927676551),(1531,1108003719927357575),(1532,210015244574814),(1533,1720444883556900951),(1536,38387896264764402701156432),(1539,846773498512949407),(1540,15385134050509878386741),(1542,1116979029519540358),(1545,1153061706366836926),(1546,136904298799273),(1551,25502367821),(1553,1148541614467334303),(1557,208915732537373),(1558,12986944728737794744337),(1563,136905774579814),(1564,3837359656632313970696),(1567,119687567288493311217205314),(1570,208914457518109),(1571,140754200338601),(1572,15237506058024618049574),(1573,70126147164337936847028309),(1575,12618144951404268347417),(1579,4685909891720541708343),(1580,124826092322162295106363431),(1581,12752224305),(1590,68915007406661793116618780),(1597,92919404109959),(1601,12617964804669790674951),(1606,86321931665555),(1616,1720444884831682607),(1623,1116978479696093205),(1624,136905708314793),(1625,9371648634557662142485),(1631,1116980129031184516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac06a8355094d 0x12b447986f51206 0x10f401180bd0212 0x8e05480fb014e) (w 0x29e4fa876b17f1 0x21b421e84c902cd 0x145401540a98c7a 0x21d405487df017b)) (q (w 0x55c31e881f10c6 0x1f2a054c7bf0046 0x3563e687d503be 0x21d443681df0751) (w 0x8c31e80a90746 0x1c2449f40fb90d2 0x223404588fd121a 0x3940b4816f0256))) (q (q (w 0x21d456684b706ba 0x13cc011863d01aa 0x2a607d80a90d72 0x244c360836100bd) (w 0x1d9420f81d312ae 0x1f4455483ad070e 0x12dc303843d1622 0x21b407dc35d0202)) (q (w 0x7443a863d081e 0x2a432188690046 0xbdc21e8a308153 0x7405480ff0213) (w 0x9b2054c02310ea 0x1b1c0da411591da 0x252c646411981ca 0x9ea08ecacd0e0e)))) (q (q (q (w 0xbdc5e081e10b96 0x1c2c3ae811d0faa 0x1b9c4ab89a1134e 0x3ec3bf8119124a) (w 0x1e3a08cc40f003a 0x3940e3816f0116 0x1fd409d8ac105ea 0x22e21e846b1352)) (q (w 0x2ebc65880d71295 0x4642aa802b11c2 0x3ec08a88ad0116 0x2a4011801d081e) (w 0x5a456687968117 0x22943f780e510e2 0x239c62b89cb06ba 0x8c31e801d0116))) (q (q (w 0xf14470408b8152 0x183401588ad188e 0x235c321801d087a 0x238206bc0230116) (w 0x1bd4623890301fa 0x2f43fa89310056 0x17b41bf80d70faa 0x239c54286430aa6)) (q (w 0x55c31e881f11ae 0x2f604580a90046 0x2a442989cb0fd9 0x2a4406a40d7817a) (w 0x18f440f80d70a2a 0x181c00e802302ae 0x2a142b58643017a 0xf142a787ee8047))))) (q (q (q (q (w 0x190c0118b9f1396 0x18f440f801d150a 0x2f4054843d02ae 0x233c2ac80548047) (w 0x22c01188d10c7a 0x215402d88a08047 0x2f404584530046 0x17b446740238056)) (q (w 0x16c42c88a080ab 0x22e42a84530c4a 0xa8401186bf0355 0x103c01587ff0116) (w 0xeca045c0230356 0x1ffc01540a9897e 0x17cc03588e1017b 0x6ac2f98bed0356))) (q (q (w 0x2fa06bc08b0046 0xa6c11980cf080e 0x235a03fc07f045e 0x261c05fc6430c7e) (w 0x35e01181ab01ae 0x221a07dc08b07aa 0x18f40a2864f0dbe 0x18f40a086de81fb)) (q (w 0x1fbc42987ea822b 0x3f43f641198c7a 0x6ac015811d8ffe 0x22c07d83a30046) (w 0x27c41d6886c829f 0x18f4211814f097e 0x233a0a7c0d70116 0x21a20b3c63d156e)))) (q (q (q (w 0x212c63641b1956e 0x244c615802b0ffe 0x6c418b829f0eca 0xe8c08a80d7003a) (w 0x3ec0a781670116 0x6206bc0230356 0x190c40b87eb1056 0x4540a780d70bfe)) (q (w 0x6ac2f9808b0746 0xec432740238046 0x22e2f9863d028a 0xadc44e85ef031d) (w 0x1ffc0d583050d72 0x8c2b58a851162 0x2c4402d889c81af 0x2a1445880d71386))) (q (q (w 0xc143ff856b0356 0xf2a06bc02b0046 0x35c45988b103be 0x1e0a07dc023060a) (w 0x26442eb829d039a 0xc1c3e2875105ee 0x207c07d8b11117a 0x24f444e81570c7a)) (q (w 0x35c459801d0056 0x6aa07dc023060a 0x297a07dc0fb130e 0x108c0d58c0101fa) (w 0x155431e889d008e 0x35c459858b0056 0x181c32188b1060a 0x11e01180fb1386)))))) (q (q (q (q (q (w 0x270c02383a300b5 0x11e011802b01f6 0x1ca410a8891053d 0x8042cf82d1050e) (w 0x26342ee82bf0562 0x11c006808f0ade 0x19645c6405b803a 0x167c303805b119a)) (q (w 0x2cf40d58c15001a 0x1f2a02dc0470ade 0x1d944898c2b11c6 0x16c2c588cd171a) (w 0x15bc60a8b3d0356 0x167c023801d001a 0x1e045288c2c80b7 0x5bc09f80890fca))) (q (q (w 0x1f0c2c2811714ba 0x1c442ed8c2b0a52 0x1dac658856b1226 0x12dc5c688a30eca) (w 0x167c023801d1622 0x2262c5858900b6 0x244c615892d0f95 0x111c25f8bf90eca)) (q (w 0x2240d587ff023a 0x162c02d8047003a 0x1ffc55b88cc8113 0xbdc58787ec81af) (w 0x45c37f80d518f6 0x17745028b850216 0x233432185ff165e 0x11c219801d0c7a)))) (q (q (q (w 0x3562c580d70356 0x2d1c10184c5061d 0x24a429f829f17f2 0xdd207dc59f134e) (w 0x45c016816f0462 0xbbc17b87c90b0a 0x7bc07d87530c3a 0x1584294855906fe)) (q (w 0x190c2ed88a110d2 0x3546238cb10ad6 0x164c04480d70356 0x15e42c4858b0b22) (w 0x181c023801d081e 0x1d4c30c408980b6 0x2a142b587ec81ab 0x5b40a187eb0232))) (q (q (w 0x640d58079171a 0x207c085811b0692 0x35e02381570c7a 0x112c3f581271709) (w 0xb9c0b48019027e 0x11f207dc04714ea 0x17cc08e844710be 0x35c07d84b70356)) (q (w 0x2fe425689a7008e 0x16c04480d51252 0x6aa02dc6070b3e 0x12fc26483170362) (w 0x24a414f8bf900b6 0xac303808901aa 0x2262b7802a80b7 0x28644df811b0f2d))))) (q (q (q (q (w 0x1fbc1d180470f12 0x193402a40d58c7a 0x24a438888fb01aa 0xbdc5a987530eba) (w 0x23641d1886d003a 0x18f402d8047001a 0x1e5c2be87ee80ab 0x1543e68585159a)) (q (w 0x11c00688d910da 0x6aa006c63d00b6 0x12fc26488cf156e 0x22c59e40558c7a) (w 0x12dc045c1ab088e 0x1543f785ed119e 0x11c31e83a3001a 0x22c3f7400d80b6))) (q (q (w 0x24a43888911064e 0x7461587530eba 0x34452886d008e 0x245a02ac05b0c7a) (w 0x18042b985e70e92 0x2cbc53a802f0cca 0x6ac38c802d096e 0x108c3038145027e)) (q (w 0x5bc2c2800d114a 0x1543e6811705ce 0xb6023863d00b6 0x1c44015881917b9) (w 0xb43f789110ed6 0x1543e6811702de 0x18f4436804702ae 0xbdc50b402d80b6)))) (q (q (q (w 0x2e7c2b58b53170a 0x2ba43b289130056 0x31ec34b402f8c7a 0x190c2ff8b2f01f6) (w 0x2b1c2674055808e 0x10b404880188117 0x138424f850d001e 0x1542b9808b03b2)) (q (w 0x2cbc01787ef03c6 0x190c2ff81ab0bba 0xb44678ab7150a 0x7402d886d001a) (w 0x73a006c0470c7a 0x10cc43a400f822e 0x241a017c00d005b 0x14ac2cd822f0532))) (q (q (w 0x32c448585db06de 0x57c31e802b0ad6 0x8c0238433001a 0x45c40387d480ab) (w 0x23d41a7805b88ca 0x2a1430088d70bba 0x162c289875b003a 0xdfc02a88e10aaa)) (q (w 0x10cc31e800d11ce 0x16c00e408b808e 0x154470858b0eb6 0x17740238433001a) (w 0x23ac22f850e80b7 0x17740238b2f170a 0x24447a88d68123 0x144c2fd805b069e))))))) (q (q (q (q (q (q (w 0xe8c02a88e10aaa 0x18f400688e706fe 0x268a02dc08b0866 0x161424b812b1296) (w 0x17fc05f88070faa 0x239c00e837f00b6 0x1be43ad846b0c7a 0x3402a88e10b16)) (q (w 0x26ba02ac0470866 0x22b42b7808f111e 0x57c31e805500b7 0xac0118433001a) (w 0x2614304867e80ab 0x25cc3c782e1037e 0xbdc03c8221053a 0x45c08d87d50e0e))) (q (q (w 0x79c175846501ca 0x9ec290834f0402 0x129c59189ed177a 0x177447085130b16) (w 0x207c20785ff188e 0x8c0af801d02ae 0x154397872311da 0x3447385590056)) (q (w 0x22e02384330c7a 0x28741d581171375 0x22c05f89b10846 0x18f4473837f0ab2) (w 0x1fd409d80550d9e 0x16c00680470866 0x10cc006815f0c7a 0x7fa011c02b0046)))) (q (q (q (w 0x15600680470866 0x20c383894b0ee1 0xbc011805500f2 0x3402384330056) (w 0xec433288108047 0x20440b6402f888e 0x344bb8b3d005e 0x8c0d5863d0866)) (q (w 0xbc48f4055808e 0x8c0d58977167a 0x18f40238433001a 0x894015400d80aa) (w 0xbe0e589e28047 0x2f2a023c5590b05 0x18f446140558b22 0x1e62ac88e480b7))) (q (q (w 0x20e47084a711cd 0x52045c6bf0055 0x20a200ac5f7028a 0x100c24840918c7a) (w 0x35631e823e817f 0x1e6a06bc55513d9 0x17dc1cf40fb8bee 0x456274821081fb)) (q (w 0x208a01dc1dd0075 0x15ec2d641198016 0x1fe003807e823b 0xd1a06ec5ab01b9) (w 0xcfc33541278016 0x59e1358266829f 0x23d20c7c31b0869 0x71427c41b18ab6))))) (q (q (q (q (w 0x6d614c802a8367 0xaa0dfc2150055 0x86c01541cf852a 0x23e047802a83a7) (w 0xaa040c0810055 0x82c015407580ea 0x7be111802a83bb 0x10aa015c2270055)) (q (w 0x21429641ff89da 0x1c61018070840f 0x69e0ae849f034d 0x1eaa0bdc48d02f5) (w 0x32a105c63d001a 0xdb441840cb8836 0x257c551421183ea 0x109c3c642158f1a))) (q (q (w 0x85610a88aa8433 0x12b42ce831b118d 0x2a543a5813511e2 0x24341bf88270266) (w 0x8862d085808437 0x88e32086430f5d 0x69e0d380851009 0x9bc05c83a50411)) (q (w 0x6f439281ad02ea 0xdec16d81a70fa6 0x11e4491880b0876 0x244c37b8949189e) (w 0xb7413f86af0d0a 0x13243b687650ece 0x23c43038ae9062e 0x232445588730fe6)))) (q (q (q (w 0x190403d822311d2 0x28ba0bac643081e 0x27f418c87d3093e 0x69e321864111e2) (w 0x15345a9856511bd 0x11ec3e9837905ee 0x177421d85e7001e 0x1bdc16d8201034e)) (q (w 0x1d9c20686af1226 0x1324151876d0eca 0x219c574813b062e 0x21cc3f988f1003a) (w 0x190446487b11156 0x5d60ba86430016 0x69e28b85650a55 0x247a007c00b001d))) (q (q (w 0x2ea400c42098a76 0x145c2db8405108e 0xe4c2fc87430abe 0x48609083488447) (w 0x152a112c82f17e1 0x2f8a113c397041e 0x7d4530422f948a 0x2a32118c5650a2e)) (q (w 0x15c0dd423386e2 0x8be223822e847f 0x99e11482770045 0x62136c5590df9) (w 0x6ec0be817f0a06 0x3446a426f836e 0x1fe04e807e84ef 0x27623b83fb08e9)))))) (q (q (q (q (q (w 0xa1e2cb81e70a41 0x8a214ac1e51531 0x774027824103da 0x10dc03f818e809f) (w 0xf8c41d8119002e 0x136c00584e50fb2 0x16c40da824080ff 0x18d431b83370c26)) (q (w 0x17dc0c381e8831f 0x3f400b418789b6 0x7ba0f4c3e309ca 0x138400b404f809e) (w 0x126420541e383c6 0x5a14cc50d0a16 0x198c14c84df09aa 0x1ff429d80188537))) (q (q (w 0x95c12e8228853b 0x97603a8a9884af 0x52157c1431239 0x5632e80570bc6) (w 0xcc40da82930611 0x184c10f42b18642 0x308a10fc635066e 0x190402542b78016)) (q (w 0xeac60f812c8097 0x24341bf84230942 0x8465458210825b 0x174a168c35b1775) (w 0x14e45aa83e9183e 0xb4e5dc85cd087e 0xb5e4ab8913143d 0xb86011805d04cd)))) (q (q (q (w 0x236237808d0451 0x562158c15d0561 0xa4c59941598c82 0x9dc3d342e78672) (w 0x4544ca801684ef 0xe4c4a0808f089a 0x113c026834a822b 0xe4c04a8b13103a)) (q (w 0x1ac3d44095957a 0x45403f42eb8f42 0x250404a407f8c82 0xfac3f082cc812b) (w 0x214295852d0072 0xb1a17ac5170aca 0x21c00c43078556 0x95c156830980fa))) (q (q (w 0x14b41f5859b03f2 0x250428b80850a56 0x1961c0806483f3 0x63a187c4b90d99) (w 0xc843db89910f82 0x63e32085f509c6 0x8d40b787e30251 0x244c4ab858c8253)) (q (w 0xe62df80388633 0x7ee0ae810d03f5 0x5140dd85f70029 0xc6e00e879c802b) (w 0x62191c01d0f51 0x121a03ac0750102 0x19040c3405980b2 0x1e842eb87a88103))))) (q (q (q (q (w 0x46c00c41878f4e 0x2d8a193c16b02de 0x199c193433791ee 0x316c2e343278cfa) (w 0x222a19fc30d0c4e 0x15643d043478a82 0x38445543498f56 0x38647280790aaa)) (q (w 0x111c085839b0031 0xd8602387a88697 0x8b61d5806f0459 0x2fca1b5c7410b81) (w 0x13641a1436d8bf2 0xd5c036434389a6 0xdd6104869680db 0x2f542e982711309))) (q (q (w 0x182c2c989a70e7a 0x1c2438785cb0c12 0x281c16089e313fe 0x225447488ab0846) (w 0xb0613d84b284e3 0x1b61ab850700d9 0x842131c09f04c5 0x2c1204211810e)) (q (w 0xd5e00589388483 0x283a1c0c00b1425 0x2c1f3439b8016 0xe960058ac2873f) (w 0x200a0a9c00b02a5 0x2c57c43a98016 0xece0058bb08763 0x20ea1dac00b180d)))) (q (q (q (w 0x2c43743cb8016 0xf9e00585f087c7 0x1ee21fdc00b0d45 0x2c12443ff8016) (w 0x100e00586f28493 0xe52203c00b1065 0x2c01943958016 0x9be005826e8067)) (q (w 0xac2025c00b0095 0x2c17342b18016 0x486005812085cf 0xad210fc00b043d) (w 0x2c02742b58016 0x2560058094809f 0x1492005c00b031d 0x1594109418f8726))) (q (q (w 0x2764085829c8427 0x51a206c14502da 0x111c11780fd03b6 0xd2c13e40fd8bee) (w 0x111c07e8231028e 0x51c14e891e81fb 0x13ec25689270282 0x162c403875d0e22)) (q (w 0x2a447880fd11be 0x205c20687f3064e 0x108c3e98a1b088e 0xce207ec8d51156) (w 0xf5432288df0426 0x79454c82290c4a 0x199c07f82f7016a 0x24d43c6846f1436)))))))) (q (q (q (q (q (q (q (w 0x6220edc8d50846 0x150c06d82e914b2 0xc8400a81b70662 0x12b40ed88f10bee) (w 0x2a645e68073028a 0x11bc3f98bc70452 0x70438581e50cce 0x1dec16b80b50f1a)) (q (w 0x3f445d80ff126a 0xbdc45584231436 0x2a200ac8d50fa6 0xafc00c40738382) (w 0x2a6223881702d6 0x33c0b78031028d 0x10a43c6846f137e 0x62018c08f082a))) (q (q (w 0x36e0a2877f15e6 0x249a054c08f0151 0x7d40a38019089e 0x23c1d1869304ce) (w 0x25e417040fd9516 0x184427d89950e2a 0x21cc15180fd095a 0x286c018808f1516)) (q (w 0x32c1358aaa81fb 0x1c440c98b910b82 0x1d741ad86830e7a 0x159c0f3875f0eb6) (w 0x162c2aa8275100e 0x22ec07f80fd11be 0x70403988f10152 0x23c018864f0fe6)))) (q (q (q (w 0xbdc50d889511d2 0x1fca054c7d311ca 0xc406d88f100e6 0x2a450d81d7022a) (w 0x5646a87d3002a 0x1fcc0088145047d 0xc342568873062e 0x1d4c494829f17f2)) (q (w 0x7a447886070c3a 0x2a62008ca1b11ca 0x19bc100878d08de 0x4ac07f803705b6) (w 0x14ec57988bb02de 0x12b426581190412 0xa8c18b88fb1942 0xf2c3f9889511d2))) (q (q (w 0x24a43af86830d5e 0x23c4303861d0ea6 0xc650d82f700fe 0x5417b801110e6) (w 0xc5c3f940118fa6 0x23c494864f053e 0x21cc50d8c2b0ea6 0x1cc01888e480e7)) (q (w 0x440ac88f110e6 0xcd2008c7d3002a 0x6d41d2801586ae 0x1914018c3810526) (w 0x5a4083829c80e7 0xa744e2407f82da 0x4403f8141028e 0x251c20b40119436))))) (q (q (q (q (w 0x6d419840a98b52 0x5206dc19704de 0xba00ac381036a 0x18f430b40fd85ee) (w 0x24041318356820f 0x1624502877d08de 0x4bc0338a4c822b 0x2ad422e40678706)) (q (w 0x4be31f84888233 0x128c02b80291709 0x11f409080d50f12 0xa2c25683c907f6) (w 0x2c1448b87cd0e22 0x2abc2c580fd0eba 0x108c22386070ab6 0x18f445a88e711b2))) (q (q (w 0x21aa014c4f30be6 0x253c16e8875008e 0x17cc4a780290be6 0xa4035815a8053) (w 0xa600885f3129e 0xa43d583610f65 0x442f9863d129e 0xa421980108053)) (q (w 0x15642ad88d88053 0xa601482fe808f 0x162c557824b1795 0x235c46680578b3e) (w 0x18f40238ab7119e 0x440148b25017a 0x23641ea88b48243 0x1854450414191ce)))) (q (q (q (w 0xa601480110242 0x13641a1849d002d 0xa400680108243 0x58a008c0110116) (w 0xa63c6895f0392 0x5161c284c50fa1 0x10f426480a7189d 0x51e012814e814f)) (q (w 0x22ac2ac81cb04e1 0x58c1af84a6829f 0x1c5438586791206 0x56e1d2833082b3) (w 0x32fa069c5e901a5 0x5ae0b6816f0236 0x6266158915178d 0xd920cbc9f10fe5))) (q (q (w 0x12dc45584230c0e 0xc2a0ebc0111192 0xcd42dc81b50d36 0xc8431b89910062) (w 0x1d3424a81b883b7 0x7cc21283f10b72 0xf4130857508ce 0x201a0f3c1f506e2)) (q (w 0x162c28982670aba 0x46c0f388df0ae2 0x23942798a1b000e 0x2f7a08dc7d301c2) (w 0x2c43c681cd0a7a 0x39408581710032 0x32fc0b281b70376 0x2c650d87d30236)))))) (q (q (q (q (q (w 0x6740cc82ed0481 0x176c2f48467031a 0x29459a85750e9a 0xdc401e82610146) (w 0x41201ec18103ea 0x1bd43388705088a 0xd4c5158275187e 0x144c13384f103ca)) (q (w 0xf446f85710b16 0x59465f81430036 0x2254058818b022e 0x108c50d815711d2) (w 0x114c25c87f3095a 0x2324472837f01c2 0x1f4a01ec8ab0022 0x1c3c0be85a303c2))) (q (q (w 0x1b3c0db8913026a 0xeac09f86cb0d92 0x286c44a8061053a 0x44464837f0846) (w 0x38401e80a39156 0x12e43f984ad11ca 0x1cfa01ec0111192 0x902082c293041a)) (q (w 0x4140ad811b836a 0x41619081af02fe 0x12e43f9816b1435 0x298a09ac0111192) (w 0x24743e9863b039a 0x1e340db81bb02fa 0xa743fe8667027e 0x17d409a813f9436)))) (q (q (q (w 0x12b44558423007a 0x232425c87f30642 0xf60eb88f10022 0x1e452d80a301d9) (w 0x22ac50d88c911ca 0x1e32051c8bb0022 0x1f4c114893508de 0x32fc0a18c0d006e)) (q (w 0x159409f816d02de 0x1f5c46f80a30bea 0x12b445584231176 0x12e43f983211436) (w 0x23c401e80111192 0x15dc30e403783ae 0x1c2c3848913121a 0x1dbc3a6403d978e))) (q (q (w 0x6940d083a5014a 0x38a051c105197e 0x5f41d2894301a6 0x59414e844b0eaa) (w 0x17d400881810146 0xf2051ca1b022e 0x4446488ab006e 0x1054063878c806f)) (q (w 0x65427d864d0126 0x1d7c3ae86830e22 0x1f4c02981c1100e 0x8d4072811702aa) (w 0x162c25c816f02da 0x10e40b588df0fe6 0xf600888c91436 0x162c0468a8b11bd))))) (q (q (q (q (w 0x1d745ef88070f1a 0x2d44d0870b03ca 0x10f407f89f905ae 0xf445d80111192) (w 0x36a029ca1b011e 0x23c0b281b70a3a 0xb4414389848127 0x15542898a2704f6)) (q (w 0x7cc2a340a5934e 0x27fc0e880c1123a 0x1a1c1dc81b9082a 0xf044a085f5020a) (w 0x2941a7835b11ca 0x1c8423b845506f2 0x1d4c3ac890d0dd6 0x84446f858b0c46))) (q (q (w 0x24c65f81430226 0x225425684af096a 0x232421e815711d2 0x191443983210352) (w 0x14c3e984f30062 0xdc047803d1176 0x1d1a052c0111436 0x1c243b1862309a2)) (q (w 0x1bd44868913147a 0x2b0447e80c18202 0x4446483a3014a 0xdc047803d1176) (w 0x30456040a59436 0x232425c88731136 0x22ec05287f30022 0xdc1d1808f007a)))) (q (q (q (w 0x5ac45d40379436 0x62401887d2814b 0x13cc4788645096e 0xcf2060c0111192) (w 0x27244e940c788b2 0x22ec05880610cce 0x286c47487d3018e 0x1e406083210846)) (q (w 0x12b445588e506fe 0x4446484b5095e 0x5e2058ca1b00fe 0x31e21184f70346) (w 0x232445588e50162 0x4fc0b640b18022 0x108c01b812b095a 0x22ac06085f50642))) (q (q (w 0x6140db40d39436 0x6c08f801909ce 0x9a4477820f1176 0x145c2b286d90a9a) (w 0x11cc46f837906f6 0x16242c585910822 0x187431186050b9a 0x1c244ab8913121a)) (q (w 0x34c40984f70e16 0x30419080b10bea 0x22ac47488950846 0xdc09e81390256) (w 0x28443980111192 0x6e01b80111192 0x24c29883670b29 0x1fcc46f83211516))))))) (q (q (q (q (q (q (w 0x188c09d85890b16 0x26840f2875d10e6 0xd7449280b511e2 0x22ec3e9816501ca) (w 0x44464803d00a6 0x6c50d808f0256 0xd5c137401b806e 0x108c0608196806f)) (q (w 0xf643988f11156 0xaec31d82af0d6d 0x239424d80a280a7 0x232447e83d91176) (w 0x4ac03f40938022 0x2f1c384890d0126 0x282402984ad09de 0xa4c0da839b0482))) (q (q (w 0xbbc19083311202 0xbdc3e9803d1156 0xb6a049ca1b0036 0xc4c2b2851715b2) (w 0x29cc05c88df0143 0xde41bd85f50c32 0x11d423c88e50b9a 0x244c48683d9079e)) (q (w 0x1c5438587090d5e 0x21cc151813b178e 0xbc401e88ab112a 0x24c3f984b90036) (w 0x14a01ec0111192 0xe6c12087d31412 0x11bc14981b505ee 0xc8450d82ef0662)))) (q (q (q (w 0x12e447887f300a7 0x4446484ad096e 0x13cc03940938036 0x28e00d82f70fa6) (w 0xca40bf80e5033d 0x1e3421e82410852 0x2942ca8293036a 0x23c02983311202)) (q (w 0x44464803d05de 0xbdc3e98a1b0126 0x14e05183210036 0x24c09d82b91581) (w 0x4446480530fe6 0xf404787171176 0x286c00d82f70fa6 0xdd40b4401b90e6))) (q (q (w 0xf61048cbf101a 0x444648b0f11e1 0x26ac54c40538fe6 0x24e0858375053a) (w 0x239403c85d300e1 0x18c4056828d0bea 0x18142e585910172 0x22545aa861d0c46)) (q (w 0x7bc2a98b0a80e3 0x1abc4e782db0402 0xd3c038875f0eb2 0x24c0b7846500c2) (w 0x90c0da833b04b2 0x24843c6830d0906 0x166420284311826 0x131c4a6850d0932))))) (q (q (q (q (w 0x4ec15184ad0986 0x5d402988c90fe6 0x286c01e88ab0022 0x21cc00d88d505ee) (w 0x14bc0e9811e8147 0x120a052c4610bce 0xce419d809304b2 0x1ce4013860e8127)) (q (w 0x237c30f858b0b92 0x11a4049828b014a 0x10c41f083e50f1a 0x3140ec841508b6) (w 0x2324474850f0a16 0x286c00d88d50022 0x18743048070804f 0x2bc2c886d480e3))) (q (q (w 0x1c43af875b0d0a 0x6d40498465069e 0x1e3418684830486 0x10142188c131242) (w 0xfd426f8401082a 0x9c24c8599093a 0x22ac0ba80530146 0x235417b88e9112a)) (q (w 0x6c01e87f30276 0x4446488731436 0x14e4268ae8804f 0x23c4038c6410535) (w 0x9c03b88df00a6 0x44464803d0fe6 0x235417b8a1b10e6 0x42446440278036)))) (q (q (q (w 0x76a01ec0ff0022 0x2e320800b09c6 0x239405c85f50141 0x24c452d809d06f2) (w 0x1abc486875d0c46 0x182430586e71342 0x2a44492853511be 0xbdc1518895078a)) (q (w 0x21cc09d80ff087a 0x4a2029c0111192 0x1fcc02988ab011e 0x22ec01e88f10016) (w 0x286c00887d3004e 0x2352005c01b11aa 0x2b7465f400f801e 0x9e0058a1b00fe))) (q (q (w 0xad417381b50905 0xaa01ec88502ea 0x152c029c3bd0db6 0x11ec29b88e51282) (w 0x1abc60486f705b6 0x13243b687650ece 0x23c43038ae9062e 0x1fcc09d843d0546)) (q (w 0x30344d5871f10e6 0x22ec01e808f02de 0x2c00780271192 0x286c00d88d50022) (w 0x6c46a800b0096 0x130c0bb86d68017 0x14ac0da859a801f 0xbdc4f1401b8452)))))) (q (q (q (q (q (w 0x18f430b820a804f 0x1f5458887c2807b 0x2a1c13b40778f9a 0x1f1c0c4889e80ff) (w 0x31c456408f9196 0x1dc17b86ad11ce 0x2c31e8011011e 0x227c21180268127)) (q (w 0x23c25b86070f8e 0x12dc04940279196 0x23e4cd8011004e 0x1f1c3d281cb004d) (w 0x30e42e58a52804f 0x1e8458887b28127 0x1dc04781cb13ba 0x2c31e8011004e))) (q (q (w 0x34005402780fe 0x135a013c02700ef 0x4bc0c3408f8022 0x1dc2f782dd05ee) (w 0x12b401940778016 0x1e4c17b8321018e 0x72c0e0800d0416 0x2c047802700ee)) (q (w 0x129404980fc804f 0x15641bf84230396 0x24e006879c80ef 0x23c013886d00ee) (w 0x9e005863d081e 0xa0c03bc00d0f21 0x186a013c00b004e 0x218c013800b001a)))) (q (q (q (w 0x1eca013c07f004e 0x343d640a1801a 0x29600687a88147 0xbdc16e852310e9) (w 0x2c625b83cc815f 0x2be057820b0142 0x2bc05ac08917e1 0x30600687a2815f)) (q (w 0x23c01380af0015 0x2c405a80a0815f 0x2bc0e5800b0416 0x2a013c08f004e) (w 0x1fc013828300ee 0x1de0088a02804f 0x21d441781df10d5 0x18f443684330c06))) (q (q (w 0x2c16e807f8c86 0x6ac3d240af804e 0x20bc02b80a48163 0x82c5e486030142) (w 0x18f41a486430016 0x2bc005800d0f42 0xb6414f40af804e 0x2c5a05ac59f1252)) (q (w 0x167c4d38929059e 0x2bc306800a818b 0x179c1a64027804e 0x2be1b483bf08c2) (w 0x2a74222801f0009 0x1144e788f30d22 0x104384870d121a 0x15641bf89d509fa))))) (q (q (q (q (w 0x307c4f240058846 0x167c30385c106c6 0x1314260855906fe 0x1cdc364875304fe) (w 0x1f7c1778114803f 0xb741f986190c3a 0x1dac4898711142a 0x181c25b8b8d0eca)) (q (w 0x9c0838a870b3e 0x472020c0770016 0x22a42e4826b13ce 0x1c3c48189130e7a) (w 0x13f4162821d0e16 0x4cc25c81c50846 0x1fbc2a988a50b16 0xc42fe838911b2))) (q (q (w 0x30dc4738091025e 0xc2022c63d119e 0x31e45687e50c7e 0x292c005803310e9) (w 0x1dc25c84ad0082 0x1453540d385ba 0x1f7c1278030800b 0x158c16e8005038a)) (q (w 0x1dc020804501a6 0x562002c00b004e 0x1b641c380e90d76 0x29943ba82510782) (w 0x7140d988a309fa 0x31c2f7812f0266 0x114c00288ad114e 0x10402280d30ac6)))) (q (q (q (w 0x16005802700ee 0x22b4237863f0569 0x2c002842314a2 0x266a002c041004e) (w 0x116044815717e2 0xeec1d083910935 0xda40878309015e 0x12057c0890c7a)) (q (w 0x2a1c0058041008a 0x35c4bf8220800b 0x18fc1d840418ab2 0x2c050800d0f26) (w 0x2c413b84b9096e 0x9c00284ad0022 0x2e445bd8290808b 0x80c35081c70dea))) (q (q (w 0x19b453584790c1e 0xd641a9813b1042 0x1e4c02086bd0f3a 0xc4289858b0362) (w 0x103c097863f014a 0x17bc211837f0f5a 0x18f43d58b110f66 0x119421d81788083)) (q (w 0x29428981b1069e 0x1040508117044a 0x82c1bf85591622 0x31e00687a08083) (w 0x2c4013800b0082 0x114008800504ee 0x2841fb80928083 0x82c05283890bde))))))))) (q (q (q (q (q (q (q (q (w 0x10405780050146 0x114008800b004e 0x197c24588ea800b 0x190c28785ff0bba) (w 0x10632185d9093e 0x1160058027000a 0x1e4a049cbc910e9 0x183400240af801a)) (q (w 0x2a1a002c0450016 0x2272022c1071622 0x41c02288a101f2 0x11416e802c808b) (w 0xb603b80050016 0x11605082250149 0x3041058b110fae 0xb413b80b1018e))) (q (q (w 0xb6002800b0022 0xc419c846f0ee5 0xf2452588750c7e 0x1bbc12a89570e16) (w 0x2c50682dd08e2 0x2a1c03b8005004e 0x244c55786a680ef 0x1d9420f838712ae)) (q (w 0x3bc08083ad0fa2 0xd7425b8145171a 0x34e21e86070b3e 0x226c56082bd0de9) (w 0x15543ce84b912fa 0xc405280af0b16 0x82c006863f044a 0x82c06980a1004e)))) (q (q (q (w 0x2c400280c10146 0x2c1d1840f0022 0x46016807704ee 0x2c06080051419) (w 0x29c0494005800a 0xb7432180310fbe 0x2c0138011007a 0xc2016c005011e)) (q (w 0x11203bc0af0c86 0x1e7409d89cb107e 0x23c01e8077001a 0x2c0138011000a) (w 0x440058615005a 0x16008800b0c1a 0x2e2d284bb0c51 0x2802006c2930235))) (q (q (w 0x2e0a008c6410642 0x9e4a08abd0816 0xb614c866303c5 0x2af41c9881d07cd) (w 0x29ba01ec4dd1282 0x17e441b8223089e 0x1de2698120808b 0x90200ec0050039)) (q (w 0x494119408f8526 0x2962df852a8127 0x15940d3825f0a59 0xe7a053c005010a) (w 0x2b1442b8a990526 0x2be0028beb1592 0x743d8407780ee 0x3e221800e81a7))))) (q (q (q (q (w 0x39c1e080f10ca5 0x38e156825a81b7 0x40a074c0051009 0xacc09640ed81ce) (w 0x24e002809281df 0xa7c2e084b10901 0x181c2cf89450b52 0x8fc0ff40fd881e)) (q (w 0x4c43f9832109da 0x1407140ff8256 0x215c547801a81c7 0x29c103812707d6) (w 0x38c28b8565034e 0x225a00dc005010a 0x3f203bc09300ee 0x1e3414789290e7a))) (q (q (w 0x100c5eb87090e1e 0x72c43e8423140e 0x1f4c47488d50c8a 0x24e002859f0c4a) (w 0x38c074844700ee 0x11244558079010a 0x14069801b11ca 0xc34124833080ef)) (q (w 0x80400f826d082a 0x11bc36284031532 0x1b2426482150fe6 0x2324062837f04fe) (w 0x23a4207845300ee 0x22ac03c808501c6 0x34c00d88e50892 0x1f84297401f800a)))) (q (q (q (w 0xd3c07282cd0baa 0x1de002888902c6 0xe7c18f828116ad 0x29e00282cd0d86) (w 0x49444b805d00b1 0x257c2378a99014e 0x38c308807700c2 0x108c2fb844700f2)) (q (w 0x281c07f87150cf2 0x1f4c04088d50396 0x6c455808501d2 0x34c224801f11e2) (w 0xfbc2974059800a 0xf1c1e185d5066e 0x90202ec00506de 0xe7c2df84cd08a2))) (q (q (w 0x1842378a9903ba 0x4940b18029112e 0x1641b7805d01ca 0x281c38a867901fe) (w 0x2042fb88d50396 0x6c22488ab088e 0x21407487d301c6 0x14069801f11e2)) (q (w 0x24344e780ee80b3 0x1c2c384870d1226 0x1761bf8251140e 0x39410d83030599) (w 0x8542138a4d0d92 0x101c3f9878d12be 0x17446a864107c6 0x14455837f11d2)))))) (q (q (q (q (q (w 0x14320840680bb 0x72c3c688d500ef 0x232409b805d0392 0x1f4c00f88f100b2) (w 0x6c074807911ca 0x34c22488ab010a 0x6e4398005081e 0x215c19782fd009d)) (q (w 0x7e00286010c06 0x20bc07182970032 0x6e002801b010a 0x13e002849f1105) (w 0x8a412982570149 0x8a40478005010a 0x7ec163807d0556 0x14545808502ba))) (q (q (w 0xb342df8c4a80b3 0x3ac3724081800a 0x14c425e85be811f 0x244c440834f040e) (w 0x1e341e4870b12ae 0x22ec02c87d3011a 0x1454580850036 0x1b4440040a581a6)) (q (w 0xca438483510ba2 0x2bc2568bc7073a 0x394247806d1192 0xb1c166803f0bd6) (w 0x23a4211815d03f6 0x14042801b1176 0x12b42c4891680db 0x115c169852f0b9a)))) (q (q (q (w 0x255c48989a70b7e 0xd3c17788c90bee 0x123c478870b0e12 0x24c3a287fb029e) (w 0x1e403687d3195e 0x108c17a808511ca 0x22ec43980a51156 0x103c00d80d302ae)) (q (w 0xc1a036c00509e6 0xb32049c0050602 0xbbc04040398072 0x2144178080814b) (w 0x6c0604081800a 0x6c01c40a780da 0x14042882f000a 0x17c39d83448073))) (q (q (w 0x255c1ed86f7070e 0xd743b287670fa2 0x10f43038bfb096e 0x8ec5f880b10f66) (w 0x17e28d83a30ad2 0x89401c8b710f65 0x164c5c08966815f 0x2f2c49485a90962)) (q (w 0x181c2cf83ad00aa 0x89405787b30ea6 0x108c051863d0692 0x74105805f018e) (w 0xc6c036840f014e 0x12a43e2405f800a 0x2bfc11d8059115e 0x18f400d8225117a))))) (q (q (q (q (w 0x57401787c48147 0x227401c842305de 0x89445e86070146 0xba051c0050036) (w 0xbbc3e387850852 0x181c0408059011a 0x8ec417808501f2 0x255c10b40a7800a)) (q (w 0x1f540468a9f0f1e 0x1645f880af9196 0x28c11d882f010a 0x2c6002806d00be) (w 0xbbc0ae8acb0f99 0x181c05380811602 0x18f400d823b0162 0x14036805f0146))) (q (q (w 0x31e002815c8163 0x64c33d844102f5 0x1f0c39a869501ee 0x281c29389e3114e) (w 0x1bac3af868302ae 0x18743ae87110eb2 0x15645e540eb8c0e 0x3ac0e584f50f86)) (q (w 0xc4400584b10172 0x1d4c4948bf9167e 0xe7c13286070c3a 0x28c28d859f018e) (w 0x2e002803905de 0xe2051c42311b9 0x28a05cc00502ba 0x22b43ea82650396)))) (q (q (q (w 0x2c05c8225073e 0x2e002803905de 0x108c3e68607005d 0x2c04888a502ba) (w 0xe41b982ef0912 0x6c042882f0162 0x17c207806d0c7a 0x244152400b800a)) (q (w 0x108c01787be8123 0x20443180b905de 0x89443a80a70c0e 0x6c432863d10da) (w 0x2e036800b00be 0xb1a02fc00505bd 0x14165406d800a 0x29e00282c88147))) (q (q (w 0xb32058c0050605 0x1409140b9800a 0x3be002811081d7 0xab207bc0050249) (w 0x140f540fd800a 0x40600282aa81ff 0x16fa081c005073d 0x140044105800a)) (q (w 0x41e00287328013 0x1d82084c0050ead 0x1442b410b800a 0x446002885a821f) (w 0xdca089c00505f5 0x141f14115800a 0x46e00282e4822f 0x21ea08ec0050731))))))) (q (q (q (q (q (q (w 0x14000411f800a 0x34600280d08003 0xea090c0050491 0x14424403b800a) (w 0x49600281608247 0x432093c0050805 0x1440d410d800a 0x4ae00284cc8253)) (q (w 0x212096c00511fd 0x1441a4085800a 0x4ce0028936825f 0x7b209ac00503e1) (w 0x141584139800a 0x4f600282f48277 0x7ea09fc0050645 0x140fc4143800a))) (q (q (w 0x53e03e83bc800b 0x10e087804311a5 0x9da0aac0c7014d 0x8ec46a41598016) (w 0x31243a9415b8016 0x7bc30e85d10402 0x15643e4832f1596 0x233c17780c70b3e)) (q (w 0x17cc01c882f0bfa 0x56c45088d50c7a 0x2c4588159010a 0x253a01cc6070036) (w 0x20bc042801b022a 0x2c9c177808082b3 0x23540ac80590f92 0x181c13b88bf1162)))) (q (q (q (w 0xe600d80390016 0x162417781050a55 0x34a040c6190c3a 0x11409e4159817a) (w 0x11fc1d788d2808b 0x21c1848b590292 0x12b43f98b4d04ce 0x2a2c14f8bf9062e)) (q (w 0xe405e88e5010a 0x1d944898080810f 0x2145458607010e 0xc6417781048103) (w 0x2552043c9130ec6 0x2f5411083a70a22 0x1cb44e7841906fa 0x5263b4873d0ece))) (q (q (w 0x1c0a581b5006d 0xde06381430662 0xcc419f846f0431 0x1cf43ae861d05de) (w 0xc3430386ed1342 0x284439b822c8297 0xdf45ea8731134e 0x17441a8832b0832)) (q (w 0x32bc0a5845708ba 0xc5425687f3006e 0x18ac5fc830d062e 0x11ac005840f0622) (w 0x1e4303859f11d2 0x22ac0ab801b1176 0x2f40ac88e50102 0x81404783c0806f))))) (q (q (q (q (w 0x244c043872d0926 0x1d943b3814912ae 0x22ac2cf8079006e 0x20445d88e911ca) (w 0x2f4042840f0036 0x189400d804502b2 0x2adc45d40378072 0x20655b88e4808b)) (q (w 0x10e4a785db0085 0x6c44e88bb1516 0x2140214087810a 0x16c46440439516) (w 0x1f4c0528b2680b7 0x22ac54580590c0e 0x21446480d3010e 0x4543218488810f))) (q (q (w 0x20bc021c043014b 0x6c0428087017b 0x17a043c0370072 0x1b9c24986d90d62) (w 0x130403c80c50ea6 0x10f40a2840f04fe 0x22ec47488e50c0e 0x6c04383a3027a)) (q (w 0x97202fc0371192 0x11bc3e981430402 0x4dc10a8a9f03fa 0x31436486e700be) (w 0x1e445d88e506fe 0xdc00d88c9027a 0xde04280870746 0x21401b882f0149)))) (q (q (q (w 0x6c01c80870746 0x17841b3852c806f 0xe3407d842f002e 0x6c04a8a8b00b2) (w 0x190426d85f7010a 0x4642dd8a4c802f 0x12c6578a5700ce 0x257c213807911ca)) (q (w 0x70c00b88ab027a 0x1dc3f9878d0262 0x23c40698157056e 0x2c46488d511d2) (w 0x5e00d80371176 0xa4c59481030171 0x2a2c002822904ce 0x70c52b806112be))) (q (q (w 0x45c3c68caf0fe6 0x4dc32080770096 0x235447880d302ae 0x6c45d8017087a) (w 0x1604280370016 0x1401b822511ad 0x1441780430016 0xe6a002c01b010a)) (q (w 0x120c31b86350b62 0x138c1908032802f 0x21a404280bc8067 0x14005801b10e6) (w 0x3bc07b8018800b 0x6e06383b48017 0xde0da81391531 0x6401cc1350171)))))) (q (q (q (q (q (w 0x6407b80388087 0x10e08680428073 0xe202cc0eb02a9 0xc5c4eb4039823e) (w 0x743d881c5097e 0xbe4179869c80bf 0x17c01887f280cf 0x1d7438883c88063)) (q (w 0x21f40938a730f1a 0x237c31286450062 0x2354303801d0f62 0x332018c873000a) (w 0x2ac20a878d08de 0x1c440d686611032 0x18b43b6876b0d0a 0x743d88131062e))) (q (q (w 0x1e6002886a80bf 0x352042ca230f31 0x2142043c3fb084a 0x18f4052c8a3114e) (w 0x3ac5c240ab800a 0x22ca05ec005088e 0x316182800512d2 0x33600285f305d5)) (q (w 0x12c41e08013011d 0x181c02a83ad0152 0x142cf842311b6 0x103c312808507aa) (w 0xf5446c4013800a 0x2f406280cd0026 0xfc05580470846 0x444021840f000e)))) (q (q (q (w 0x22c00e863d018e 0x292003c0050062 0x108c1d64013800a 0x2462042c087095a) (w 0x23644ee86070b16 0x103c2568013010a 0x22c00e863d010e 0x4e00280070062)) (q (w 0x21600288770149 0x17cc00e82eb0181 0x24a40b34087800a 0x1c245eb8067134e) (w 0x1f2c3a281cb005e 0x15425885790782 0xeb45e580a900ae 0x1430384230b3e))) (q (q (w 0x108c1a380870282 0x1c0098085008e 0xc4045863d0c4a 0x155c02b4007800a) (w 0x1c46688cf1142 0x14018808b0c7a 0x4e52380c2800f 0x230402d887f0091)) (q (w 0x155402b8005118a 0x1c02d88c1117e 0xbe41fe4007800a 0x275c5d987bd05c6) (w 0x72c12886b51236 0x2e12017c607096e 0x3ac02c81350bd6 0xaa018c00501d2))))) (q (q (q (q (w 0x3e44324049839e 0x16e1c4886280ab 0x1fcc18481c500bd 0x1f4c06380730222) (w 0x189447488df005e 0x34c09b8607096e 0x17e002840f000e 0x1f4a039c00511bd)) (q (w 0xc403988e9005e 0x1c069813700be 0xe2017c873081e 0xde420a8089029e) (w 0x140460087a105de 0x162c588884f0aaa 0x181c25b813f0416 0x1643e5405f800a))) (q (q (w 0x1c241c48a550bbe 0x2364588856d1146 0x7402f863d096e 0x91c1e94085800a) (w 0x9e43a984290e4e 0x155406e856d1802 0x1f3c3e68087909e 0x162c2078607096e)) (q (w 0x2962b686e8811f 0x108c48889470cc1 0x6c05288a50fde 0x42c0808389001a) (w 0x3ac02c81e50272 0x12ac04780c701d2 0x181c25b80850b16 0x7402f81370c7a)))) (q (q (q (w 0x42c588805a810b 0x18f406380eb10da 0x1e42c584ab0f7e 0x7402f8607096e) (w 0xbe003802f010a 0x24a43d88bfb0415 0x7409f8aaf0ea6 0x20f445d405b800a)) (q (w 0x1c017887300e6 0x22cc07c88d880bf 0x21c45a4073800a 0x4dc207883d116e) (w 0x1cc2c58607096e 0x17c31e805500e7 0x21b4003802f00b6 0x16c02f863d00e6))) (q (q (w 0x3162017c007005e 0x9cc58d829f08da 0x181c4d38929016a 0x233c2aa859f0a26) (w 0x4dc46688d50c7a 0x14003802f04ee 0x1c3a98aae800f 0x21a4002802f119a)) (q (w 0x245c34007805e 0x2e2a017c005088e 0xb0c005848b0932 0x111c26e836d07ce) (w 0x2b240a64055800a 0x3fa02dcb5d0766 0x34a02fc6570d12 0x237a039c007156e)))))))) (q (q (q (q (q (w 0x22aa03cc005156e 0xc44160405780ae 0x1c8439e83f9048a 0x1d643ad89a71252) (w 0xe8c557899d0ea6 0x144c2cf8ab711d2 0x15c00380790aaa 0x1c55b80790aaa)) (q (w 0x216256857c80af 0x9c0c787f300b6 0x21cc03c8941007a 0x1fca013c007156e) (w 0x2402a8b87010a 0x21cc0ab8007088e 0x17a004c0050bf2 0xf54022403d804a))) (q (q (w 0x20401388ab0012 0x55c55b887300ae 0x24ac003807900e6 0x18ba004c005000e) (w 0x13a013c0090b4a 0x22022c0590bd6 0x14c113404f8e9e 0x18944a0820f072e)) (q (w 0xf4352405380fa 0x1d9201ec59f0d16 0xcc4186829f0252 0xbcc17c803d0516) (w 0x3742c588e905de 0x21cc30388df0aaa 0x3d4371403d800a 0x1d4c3ac82d5134e)))) (q (q (q (w 0x2d4c328884f0e52 0x1554289803d00ab 0x21cc30380090b3e 0xdaa01ec00511be) (w 0x1e3421380290b3a 0x1b1407288ab0aa2 0x414087830900a2 0x83c09c80370172)) (q (w 0x22ac4af8a48806f 0x83c2a5822706f2 0x4a439c40518f1a 0x16740cd85c3062a) (w 0x1b407281d300a2 0x1e3408081c9014e 0xcc4145846f001a 0x4dc474803706ae))) (q (q (w 0x1446f858b0012 0x15e02988aa80a3 0x47c3f980510ab6 0xbbc02782f90072) (w 0x239446f887301a6 0x1c02287d3007a 0xdc1ab4051800a 0x1f4c01c811f0662)) (q (w 0x7ba01bc007008a 0xee00589410076 0x1941a9835901d9 0x22ac4af8b0b0052) (w 0x2ec3c685990076 0x130414480b70166 0x259c47c80270b3a 0x237c4748009000e))))) (q (q (q (q (w 0x1422013c005041a 0x17042cc84ad082a 0xa242ce85b30c52 0x162c3038007016e) (w 0x104a02dc00511be 0x14142cc838f0b66 0x1c3cf803b02a2 0xa201dc00b041a)) (q (w 0xa241a080b301e2 0x237c474859d0c4e 0x19600280091156 0x48405980df0d89) (w 0x12b420a84270f1a 0x22ac03286290b82 0x54c013805b0076 0x40c058820d063a))) (q (q (w 0x237c2c58607006e 0x1400380450fa6 0x109c02b8038804f 0xa4c2e4878d0206) (w 0x162c013828b08de 0xea013c00511be 0x14c01c8103065e 0x9c2ad88ab005a)) (q (w 0x1c8439e8ae90fe6 0x19e44868929139e 0x1d7c3a987590eb6 0xf4472805116a6) (w 0x103c00380450fa6 0x21cc069813711be 0x1942013c0050012 0xcc4121830d0226)))) (q (w 0x24a016c0c70036 0xa2c00686a503ca 0x144c06e82a7005a 0x162c303859f0aaa) (w 0x5b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2656529325340020047881),(1,108505150873358752861700110),(2,229),(3,1835135),(4,1040470),(5,14295408774),(6,1523889),(7,1878051078231285789),(8,140203706294431),(9,13171443683126604406801),(10,140750106124445),(11,9445881518899704086700),(12,9798992004),(13,96768567271581),(14,153),(15,136904768258183),(17,127554490237064),(19,16644743295),(20,693321382779975224727099850772),(21,127555161342088),(22,3225291878540257153248326461087772),(23,74357129229059452581429400),(24,14295826589),(25,140204444491935),(26,108312969576589),(28,14295728262),(32,1121520016569204893),(33,103364630298758),(35,126459138875465),(36,1044931331958644872),(37,17114603677),(38,70126220915305778919956615),(39,69825766809631),(42,21103969159435429500717496111397830711),(44,14295646365),(46,347129224384114561623793538227885758947350),(47,3910970977696532963332),(51,1842030525804822557),(53,9076766413716831510601),(56,140202833780937),(58,9799082121),(59,17114603665),(61,117658347577367),(62,13490004103),(63,16711950390),(65,13135225821245691904068),(68,16712016073),(69,16711868617),(70,127556839047313),(72,136904767946854),(73,12550701213),(74,1148544913673740489),(78,1540278906820091926),(80,139654687866904),(81,11946721428),(87,42207694915098217540047309693398982681),(88,1548461),(92,12617810068),(95,136354408931537),(97,12101532526851450413073),(99,1548445),(100,4219248806174810695723536633364614),(101,1585320400450224159),(104,97866467827813),(105,2031640),(107,1612345298226176079),(109,2150158270771006118225883240243206),(112,136354878627945),(113,14295531667),(116,14295531677),(121,4501491989479633952793),(126,1466515),(127,160531650748420),(128,1532083),(129,1548462),(131,120960709206173),(132,118211795820677),(135,16577429668),(136,12617752723),(139,2097311),(140,31435207616800996093755400),(141,1711427235116056604),(142,14295793811),(144,9482563306523722915976),(145,229258107355237),(146,137451504132253),(147,17181171857),(148,126034427872998607559163933),(149,1148553160078016699),(150,16577233044),(151,15235252372),(153,16845865108),(154,1351813),(156,1417381),(157,17114063005),(163,262470492258846274375459053605),(169,140749300924575),(175,139649050722388),(193,9224227824150619857043),(217,436896997778382873),(223,11879637157),(233,15637815461),(234,486442092177580064),(238,11745419399),(251,12101532526851584630801),(262,15503581351),(263,15503515783),(266,99141067694259249554702361),(271,9445881518899099844796),(275,1071984270166794375),(276,127555161325704),(277,1603340847884836900),(283,123323420585954958589034527),(284,210474592351185512525199491089),(286,68623504908040331697814292930874253321),(288,12483674284),(298,436896998315253785),(307,1044961568394117254),(317,13208337187768711438383),(322,77380661420849021262217422),(329,1450159),(330,96768164429861),(336,136902620463176),(345,1540298698364862486),(347,140202833797279),(360,13134550210374361849933),(388,13490077833),(391,1585320400987086865),(402,32644834507272616415625236),(416,7221384601927126756510013545693188),(443,1026937276964839556),(452,16712122569),(453,262474119257666047147497807878),(454,77380329266848659832119452),(458,968384434159108228),(468,140754602877087),(480,15053020595190753755202),(484,193520556253201),(488,56631627522121),(491,507587455961990950708201242668),(494,12617964804669589348377),(495,15495751454661412421644),(500,25501736989),(502,13577290084189959757871),(511,1148555909729329329),(516,9076816019291618295955),(519,67),(526,15385039463372227321873),(537,2089209),(550,140202431144134),(567,1450129),(577,17114325164),(578,1148536115969646727),(589,121510330744989),(594,1585320400517308441),(595,195719982784580),(652,15436906723),(676,76775866388575340004229286),(691,267426484357436309217093320724),(703,3136216726102398369804),(707,227061969969255),(727,1148536116775346377),(730,1724207860542239893189139798081553),(738,1657421977034260560),(774,16711950537),(776,1148554259388358860),(783,136354743525449),(798,2040039),(803,1751936540138848260),(805,1022563257273840241868556894227),(809,1842008532686258180),(820,3350797),(828,3547417),(833,3547421),(839,3350821),(847,9371972920119111884869),(871,3481929),(885,3449173),(896,1715930838569099300),(897,123323420585954959998599200),(909,193520556302353),(912,3449189),(913,3481957),(926,3481969),(930,1585320400047546393),(955,29961965646353279914391515904291907012083186728964),(970,1585320400987086873),(983,1144050659156983966),(987,1148555360443572383),(1003,55531176370249),(1005,8781695141208057897161),(1020,229255154540612),(1028,136352931848208),(1029,12617996332615961337863),(1034,1540281106178498585),(1055,3800484190580992712726),(1056,1040449725517078678),(1084,1878060425221546020),(1097,15053020599039849799746),(1152,12752224401),(1153,3416421),(1154,572013783363952671),(1158,3383639),(1159,2810185),(1161,3416445),(1170,186922815889428),(1184,15638257865),(1195,3416405),(1196,2892117),(1199,1117002668414541833),(1218,262470492037476332793191841836),(1227,1878091761571389541),(1232,3514709),(1235,3383655),(1254,25502195795),(1283,193520556646432),(1284,9113547359708362563741),(1305,549498533872025620),(1307,226506643775508),(1312,3984965147614192730144),(1316,2109551359182891937089464029028360),(1318,2109568691251538281200733216997384),(1323,25692699076967891776733192),(1331,8265123246852728389780),(1337,25502367845),(1346,16712007905),(1356,96768164659336),(1359,1531271707766267929),(1371,16711950551),(1376,423386199433068564),(1386,267426484283635815526437519368),(1394,13134550210374361653293),(1408,1035945576267300947),(1423,1148541614467727510),(1444,193520556679200),(1450,25501851677),(1469,1878058225996537901),(1471,229254953082957),(1475,74357129229057800495366290),(1488,25502253147),(1508,17114800353),(1519,193520556285969),(1525,1108007568553951367),(1528,17114800360),(1531,1108003719927357575),(1570,208914457518109),(1601,12617964804669790674951),(1623,1116978479696093205),(1625,9371648634557662142485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x4e405c80e51465 0x237c2c586070036 0x31c00488bb087a 0x6fc2a4401b800a) (w 0x282404985e103a6 0xa4c006832d024a 0x5401688e50036 0x1ebc07987d3018e)) (q (w 0x162c01388bb087a 0x34c474887311be 0x181c004846b0c4a 0x1540044015800a) (w 0x144c2aa859f0c0e 0x241408b87ec8037 0x2600280091146 0x8ac19985870e39))) (q (q (w 0xbbc08781e503a6 0x17fc004858b0036 0x1c3068643150a 0x45c3f74009802a) (w 0x2446c8643009e 0x1400380150c7a 0x1e00a800700fe 0x1022004c49b020d)) (q (w 0x642318a6701fa 0x16bc00440158016 0x2d245bf870a8013 0x640ee80488037) (w 0x3f409c81350482 0x94c12040198202 0x99c011822903ba 0x34408080190172)))) (q (q (q (w 0x51c11540198c7a 0x8e2c584a701ae 0xeda013c00711e1 0xc241ca8beb017e) (w 0xbbc08e84610072 0x244c3fc8623069e 0x162c08485f7088e 0xb600288df004e)) (q (w 0x3403e8bf70529 0x239409580150456 0x17dc00484470a32 0x237c013858b0212) (w 0x1340054037800a 0x21041c9844d14ce 0xee00484471282 0x2d541f480cb07ad))) (q (q (w 0x1fcc308827b1742 0x2fac385872b0eb6 0x144c0168723090a 0x23940708037002a) (w 0x162c0e5803b0a32 0x242fb81090fa6 0x23a42798027088e 0x2600280d311be)) (q (w 0x239448189a70045 0xc3c4a0870b0e12 0x24040ee878d0056 0x34241824103aa) (w 0x4e40e281b30612 0x1fcc07e81010072 0x4ec02c80c701d2 0x162c06988e9004e))))) (q (q (q (q (w 0x1446f88bb1156 0xa340008162801b 0x1c5452086470cf2 0x1c0c449803f01ca) (w 0x1a2434780390172 0x79407f805f05de 0x2d541f48623004a 0x75448987f910f2)) (q (w 0xcc2000c58b0396 0x49c19080158242 0x1e3440487f308de 0x12945ef8795082a) (w 0x1712011c0d3004e 0xe2c2ce802b083e 0xfc03e8227041e 0xacc177809d0072))) (q (q (w 0x154c2aa80e10b9a 0x243439e8a730c46 0x1c2438789130002 0x72c0ea80230e16) (w 0x4dc2c5800d0fa6 0x21cc45580091192 0x22ec47488df01a6 0x4a2000c005081e)) (q (w 0x1c3c5bd873d07da 0x162c3a28a410e16 0x187c01887d30396 0x108c47488df01a6) (w 0x1445d80010746 0x244c1f481288003 0x26421083de8013 0xffc10f400d8b22)))) (q (q (q (w 0xc8400887b70672 0x5cc0c8401189c6 0xf0417c80970ca6 0x1c44554025930a) (w 0x446a80271176 0xc4c0568002805b 0x9ec10185a3051a 0x17dc15b802e8007)) (q (w 0x265c02e402f89b6 0x162c1bf82150d96 0x187c1d181c911be 0x58a018c0050f1a) (w 0x2434641809d01b6 0x1b4c36485d10cf2 0x1bc0e480c30a3e 0x11143254037826e))) (q (q (w 0xdec36787770552 0xa452686730cee 0xe8c0e488df11d2 0x1409b878d00de) (w 0x12b405880168053 0x243401f880b0072 0x1ddc1e086c90ca6 0x243c10a40178bea)) (q (w 0x5c263837b0682 0xdc1ac802901ce 0xe8c2c588e9001e 0x239403784270c3e) (w 0x9c06981370062 0x1e3446f841d1206 0x443f9400f800a 0x4601388d50c82)))))) (q (q (q (q (q (w 0x3c41a9837b002d 0x30c0fb881501ce 0x19d436586f502c6 0x23942fa8011001e) (w 0xbc46481370062 0xe8c30f842700de 0x1e343e981c9005a 0x55c32080770096)) (q (w 0x237c069887311aa 0x9c207800111d2 0x10a000c0051176 0x16c410782410306) (w 0x120c1c987db0a9a 0x154c2aa813911ca 0x394091812f0172 0x29cc30285cd08ae))) (q (q (w 0x17dc46f89571226 0x140138001018e 0x33c04f8482801f 0x202420a846f1202) (w 0x1c2c38d84ff0f1a 0x31c3f981c5001e 0x9c46a80d30276 0x244c4e68456801f)) (q (w 0x934115401192ae 0x1d6401087210136 0x19c311857f0ace 0x28dc4d3851304f6) (w 0xdda00bc6690b16 0xd4107820d0192 0x23401583b9026a 0x114c23783931282)))) (q (q (q (w 0x5a010c0050002 0x8dc01088e50aaa 0x6c44a88e90352 0x1e3425284150396) (w 0x443858bdf1012 0x34c46f8157195e 0x1400087d311aa 0xc8400a83a8802f)) (q (w 0x202423780170fe6 0x12945ef84150f1a 0x32bc3e980110e16 0x21cc0ab88df001e) (w 0x401380d311aa 0x1ac455400f800a 0x235446f85f7001e 0x3e0028001004e))) (q (q (w 0x1f4c49289590045 0x9543f9813b195e 0x3c46487d71156 0x34c0ab88df11aa) (w 0x3e00280270002 0xbbc0f287010c41 0x2e1c06c81330146 0x178c2f28605163e)) (q (w 0xe3404a828511ca 0x55c26d85f7056e 0x162c025864101a6 0x14013800f11be) (w 0xc16880248023 0x32001c5130aaa 0x3114001838b06b6 0x1d7426184c707ba))))) (q (q (q (q (w 0x1fcc341890d0e46 0x2684375806900c6 0x45c37886e70dda 0x4dc54f8a571582) (w 0xe8c00888c9087a 0x1904439889511d2 0x1e340e48157195e 0x12c3e980d300ee)) (q (w 0x400788df0b16 0x462001c005004e 0x257c1aa861f084e 0x1e3465780031156) (w 0x237c00780770096 0x9c00080d302ae 0x2b943114001800a 0x9ec391875d0236))) (q (q (w 0x24944d386ed1342 0x162c2aa8513146e 0x4b400f800a8007 0x2fc445e815f0712) (w 0x3600380010112 0x6438583c90f1d 0x44407283090246 0x2840c580c70006)) (q (w 0x232c04888e10aaa 0x2fc443a808b001a 0x1400380010112 0x2bc0f283248007) (w 0x1554050801d1966 0x162c465843d0122 0x340448bf111c2 0x1400380010116)))) (q (q (q (w 0x2245f888d70006 0x9ea001c0070002 0x1c2c3848009134e 0x144c4768875140e) (w 0x18f447388e10aae 0x57c07487d50396 0x1c00080a1117a 0x18f447383d1000a)) (q (w 0xc45688d70002 0x10cc002800711c2 0x183415040038002 0x2600380010006) (w 0x40018bc90141 0x29243c7400d800e 0x1fd40308075037a 0xa4c0ee81531532))) (q (q (w 0x39400581030162 0x1f54096810f026e 0x1042ff80e310ea 0x232c45e815f06fe) (w 0x190c3068ab711ce 0x24023800d0006 0x1400380010c7a 0x2e00080031792)) (q (w 0x2b5409b823d0e39 0x144c1bf883f0106 0x239c465869f0b16 0x34306889911c2) (w 0x11c0018ab70016 0x14000863d0012 0x72411c4007800e 0x23043c387cb087a))))))) (q (q (w 0x12c03b80090016 0xc55b803300f6 0x1400680070002 0x129c0098784801f) (w 0x1dc31e8047107e 0xc55b803300f6 0xd5400680070002 0x140058009001e)) (q (w 0x1fbc2da87cc800b 0xd540028b010f12 0xcc025807b001e 0x2c229800700ee) (w 0xc55b8009001a 0x10c7a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h44 h46 h56 h58 h59 h60 h62 h64 h80 h91 h96 h108 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3986 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,(R u101 Z1985 101),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z179,Z4084,Z179,Z179⟩,(R u85 Z1168 85),(R Z2219 u108 108),Z3452⟩,⟨Z479,Z1532,Z2464,Z3737⟩,⟨Z648,Z1774,(R u101 (R u85 Z2736 85) 101),Z3906⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4007,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1036 u92 92),(R u56 Z2027 56),(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩,⟨⟨Z288,Z4105,Z288,Z288⟩,Z1235,Z2373,Z3546⟩,⟨Z503,(R u96 Z1589 96),(R Z2563 u58 58),Z3778⟩,⟨(R Z719 u80 80),Z1817,(R u56 Z2812 56),Z3928⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4028 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2074 57),(R u96 Z3300 96)⟩,⟨⟨Z353,Z4125,Z353,Z353⟩,Z1320,Z2394,Z3641⟩,⟨Z542,(R u37 (R u1 Z1672 1) 37),(R Z2620 u59 59),Z3832⟩,⟨Z781,(R u37 (R Z1888 u5 5) 37),(R (R u56 Z2880 56) u64 64),Z3948⟩⟩,⟨⟨⟨Z141,(R Z4052 u91 91),Z141,Z141⟩,(R u85 Z1112 85),(R (R Z2164 u108 108) u122 122),Z3339⟩,⟨⟨(R u65 Z446 65),Z4147,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1447,Z2417,Z3672⟩,⟨(R u28 Z577 28),Z1735,Z2677,Z3880⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1932 101),(R u121 Z2939 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3993,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z959 u20 20),(R u101 Z1995 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z184,Z4088,Z184,Z184⟩,Z1180,Z2276,Z3488⟩,⟨Z488,Z1543,(R (R Z2483 u80 80) u108 108),Z3758⟩,⟨(R Z669 u69 69),Z1787,Z2753,Z3911⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4015,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1041 u92 92),(R u56 Z2031 56),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4109,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1251 57),(R Z2380 u126 126),Z3569⟩,⟨Z510,(R u96 Z1634 96),(R Z2588 u122 122),Z3784⟩,⟨Z724,(R Z1842 u44 44),Z2823,Z3932⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4034 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),(R u121 Z2096 121),Z3318⟩,⟨⟨Z402,(R Z4130 u60 60),Z402,Z402⟩,(R (R Z1337 u92 92) u122 122),Z2401,Z3652⟩,⟨Z551,(R u101 (R u65 Z1698 65) 101),Z2642,Z3840⟩,⟨Z788,(R u101 Z1892 101),(R (R u56 Z2885 56) u64 64),Z3952⟩⟩,⟨⟨⟨Z152,(R Z4056 u91 91),Z152,Z152⟩,(R u21 Z1131 21),(R (R Z2169 u108 108) u122 122),Z3380⟩,⟨⟨Z462,(R Z4156 u60 60),Z462,Z462⟩,(R u85 Z1481 85),Z2425,Z3708⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z1752,Z2687,Z3884⟩,⟨Z903,(R u101 Z1936 101),(R u121 Z2943 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z983 u91 91),(R u101 Z2000 101),(R u121 Z3143 121)⟩,⟨⟨Z190,Z4093,Z190,Z190⟩,(R (R Z1203 u20 20) u32 32),(R u101 Z2304 101),Z3500⟩,⟨Z495,Z1566,Z2488,Z3762⟩,⟨Z692,Z1798,(R u62 (R u56 Z2767 56) 62),Z3918⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4020 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1061 85),Z2052,Z3258⟩,⟨⟨Z331,Z4115,Z331,Z331⟩,Z1288,Z2385,Z3583⟩,⟨Z518,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z2593 u122 122),Z3791⟩,⟨Z764,Z1854,Z2850,(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R u121 Z2109 121),Z3325⟩,⟨⟨Z406,Z4135,Z406,Z406⟩,(R u28 Z1347 28),Z2408,Z3658⟩,⟨(R Z562 u91 91),Z1723,Z2646,Z3868⟩,⟨(R Z798 u32 32),(R u101 Z1898 101),(R u57 Z2926 57),Z3956⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4060 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1142 21),Z2188,Z3415⟩,⟨⟨Z470,(R Z4166 u60 60),Z470,Z470⟩,(R u62 Z1507 62),Z2430,Z3715⟩,⟨Z618,Z1758,(R Z2694 u120 120),Z3896⟩,⟨Z923,(R u101 Z1940 101),(R u121 Z3027 121),Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4001,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1027,(R u56 Z2017 56),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z262,Z4101,Z262,Z262⟩,(R u96 Z1219 96),Z2356,Z3521⟩,⟨Z499,(R u96 Z1582 96),Z2537,Z3773⟩,⟨Z706,Z1808,Z2798,(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4024 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1066 85),(R Z2061 u120 120),Z3262⟩,⟨⟨Z344,Z4119,Z344,Z344⟩,(R u28 Z1300 28),Z2389,Z3613⟩,⟨Z528,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R Z2615 u59 59),Z3827⟩,⟨(R Z774 u80 80),Z1867,(R Z2855 u120 120),Z3942⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4045,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),(R (R Z2141 u44 44) u58 58),Z3331⟩,⟨⟨(R u65 Z434 65),Z4141,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1358,Z2413,Z3665⟩,⟨Z566,Z1728,(R u56 Z2653 56),Z3876⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),(R u121 Z2935 121),Z3962⟩⟩,⟨⟨⟨Z175,Z4080,Z175,Z175⟩,(R u85 Z1158 85),(R (R Z2195 u44 44) u59 59),Z3439⟩,⟨Z475,(R u62 Z1520 62),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3721⟩,⟨(R Z639 u5 5),Z1765,(R u37 (R u21 Z2710 21) 37),(R Z3900 u20 20)⟩,⟨Z927,(R u37 Z1961 37),(R u121 Z3039 121),(R Z3982 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3990,(R u1 Z9 1),(R u1 Z9 1)⟩,Z954,(R u101 Z1986 101),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z181,Z4085,Z181,Z181⟩,(R u85 Z1169 85),(R Z2220 u108 108),Z3458⟩,⟨Z480,(R u96 Z1537 96),Z2469,Z3739⟩,⟨Z650,Z1775,(R u101 (R u85 Z2742 85) 101),Z3907⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4008,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1037 u92 92),(R u56 Z2028 56),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z290,Z4106,Z290,Z290⟩,(R u57 Z1239 57),(R Z2376 u126 126),Z3551⟩,⟨Z504,Z1595,(R Z2565 u58 58),Z3780⟩,⟨(R Z720 u80 80),Z1818,(R u56 Z2813 56),Z3929⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4029 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R u57 Z2076 57),(R u96 Z3309 96)⟩,⟨⟨Z366,Z4126,Z366,Z366⟩,Z1322,Z2395,Z3644⟩,⟨Z543,(R u37 (R u1 Z1677 1) 37),Z2627,Z3833⟩,⟨Z782,(R u101 Z1889 101),(R (R u56 Z2881 56) u64 64),Z3949⟩⟩,⟨⟨⟨Z146,(R Z4053 u91 91),Z146,Z146⟩,Z1128,(R (R Z2166 u108 108) u122 122),Z3341⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,(R u21 Z1449 21),Z2418,Z3674⟩,⟨(R Z587 u44 44),Z1737,Z2681,Z3881⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1933 101),(R u121 Z2940 121),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3994,(R u65 Z22 65),(R u65 Z22 65)⟩,Z968,(R u101 Z1996 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z185,Z4089,Z185,Z185⟩,Z1182,(R u37 Z2287 37),Z3489⟩,⟨Z489,(R Z1551 u126 126),(R (R Z2484 u80 80) u108 108),Z3759⟩,⟨Z671,Z1788,(R u62 (R u56 Z2764 56) 62),Z3913⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1046 21),Z2042,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z300,(R Z4111 u60 60),Z300,Z300⟩,(R u121 Z1268 121),(R Z2381 u126 126),Z3570⟩,⟨Z512,(R u96 Z1636 96),(R Z2589 u122 122),Z3786⟩,⟨Z747,(R Z1843 u44 44),Z2824,Z3933⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4037,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1081 21),(R u121 Z2100 121),Z3319⟩,⟨⟨(R Z403 u80 80),Z4132,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1338 u92 92) u122 122),Z2402,Z3653⟩,⟨Z556,(R u101 (R u65 Z1703 65) 101),Z2643,Z3854⟩,⟨Z790,(R u101 Z1894 101),(R u57 Z2923 57),Z3953⟩⟩,⟨⟨⟨Z154,(R Z4057 u91 91),Z154,Z154⟩,(R u21 Z1133 21),Z2170,Z3401⟩,⟨⟨Z463,(R Z4157 u60 60),Z463,Z463⟩,(R u85 Z1487 85),Z2426,Z3710⟩,⟨(R (R Z615 u92 92) u108 108),Z1753,Z2688,Z3885⟩,⟨(R Z904 u20 20),(R u101 Z1937 101),(R u121 Z2944 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z988 u91 91),Z2009,(R u121 Z3144 121)⟩,⟨⟨Z247,Z4094,Z247,Z247⟩,(R u96 Z1213 96),(R u101 Z2310 101),Z3505⟩,⟨Z496,Z1570,(R u57 Z2490 57),Z3763⟩,⟨(R Z694 u46 46),Z1799,(R u62 (R u56 Z2768 56) 62),Z3919⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4021 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1062 85),Z2055,Z3259⟩,⟨⟨Z334,Z4116,Z334,Z334⟩,Z1293,Z2386,Z3586⟩,⟨Z519,(R u96 (R Z1654 u92 92) 96),Z2594,Z3823⟩,⟨(R Z771 u80 80),Z1860,Z2851,Z3939⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4041,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1104 85),Z2117,Z3327⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u28 Z1349 28),Z2409,Z3660⟩,⟨(R Z563 u91 91),Z1724,Z2647,Z3873⟩,⟨Z830,(R u101 Z1901 101),(R u57 Z2927 57),(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z172,(R (R Z4062 u60 60) u91 91),Z172,Z172⟩,(R u21 Z1144 21),(R (R Z2191 u44 44) u59 59),Z3432⟩,⟨Z472,(R u62 Z1510 62),Z2435,Z3716⟩,⟨Z619,Z1760,(R Z2696 u120 120),Z3897⟩,⟨Z924,(R u101 Z1941 101),(R u121 Z3028 121),(R Z3978 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4002,Z35,Z35⟩,Z1028,(R u56 Z2019 56),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨(R Z270 u5 5),Z4102,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u96 Z1222 96),Z2362,Z3524⟩,⟨Z500,(R u96 Z1583 96),Z2541,Z3774⟩,⟨Z715,Z1811,(R (R Z2803 u120 120) u126 126),Z3923⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4025 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1068 85),Z2064,Z3263⟩,⟨⟨Z346,(R Z4121 u60 60),Z346,Z346⟩,(R u28 Z1302 28),Z2390,Z3620⟩,⟨Z531,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R Z2616 u59 59),Z3828⟩,⟨(R Z775 u80 80),(R Z1868 u108 108),(R Z2856 u120 120),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4047 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),(R (R Z2142 u46 46) u58 58),Z3333⟩,⟨⟨(R u65 Z437 65),Z4142,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1367 u59 59),Z2414,Z3666⟩,⟨Z567,Z1729,(R u56 Z2659 56),Z3877⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1911 37),(R u121 Z2936 121),(R Z3963 u20 20)⟩⟩,⟨⟨⟨Z176,Z4081,Z176,Z176⟩,(R u85 Z1159 85),(R Z2196 u59 59),Z3446⟩,⟨Z476,(R Z1521 u32 32),(R (R Z2459 u46 46) u64 64),Z3722⟩,⟨(R Z644 u5 5),Z1770,(R u37 (R u21 Z2716 21) 37),Z3901⟩,⟨Z929,(R u37 Z1969 37),Z3083,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3991,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z956,(R u101 Z1987 101),Z3105⟩,⟨⟨Z182,Z4086,Z182,Z182⟩,(R u85 Z1170 85),(R Z2221 u108 108),Z3467⟩,⟨Z481,(R u96 Z1538 96),Z2475,Z3752⟩,⟨Z657,Z1782,(R u101 (R u85 Z2745 85) 101),Z3908⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4011 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1039 u92 92),Z2029,Z3211⟩,⟨⟨Z291,Z4107,Z291,Z291⟩,(R u57 Z1245 57),(R Z2378 u126 126),Z3564⟩,⟨Z505,Z1599,(R Z2567 u58 58),Z3782⟩,⟨(R Z721 u80 80),Z1819,(R u56 Z2814 56),Z3930⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4031 u20 20) u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),(R u57 Z2080 57),(R (R Z3311 u120 120) u126 126)⟩,⟨⟨(R Z400 u80 80),Z4127,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1331,Z2399,Z3645⟩,⟨Z545,(R u37 (R u1 Z1678 1) 37),Z2630,Z3835⟩,⟨Z784,(R u101 Z1890 101),(R (R u56 Z2883 56) u64 64),Z3950⟩⟩,⟨⟨⟨Z148,(R Z4054 u91 91),Z148,Z148⟩,Z1129,(R (R Z2167 u108 108) u122 122),Z3352⟩,⟨⟨Z459,(R Z4151 u60 60),Z459,Z459⟩,(R u21 Z1456 21),Z2420,Z3675⟩,⟨(R (R Z612 u80 80) u92 92),Z1749,Z2682,Z3882⟩,⟨Z883,(R u101 Z1934 101),(R u121 Z2941 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3995,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,(R u101 Z1997 101),(R u57 Z3117 57)⟩,⟨⟨Z186,Z4090,Z186,Z186⟩,(R u56 Z1192 56),(R u37 Z2294 37),Z3491⟩,⟨Z491,Z1553,(R (R Z2486 u80 80) u108 108),Z3760⟩,⟨Z677,Z1796,(R u56 Z2765 56),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4017 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2046,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z308,Z4113,Z308,Z308⟩,(R u121 Z1271 121),Z2382,Z3578⟩,⟨Z516,(R u96 Z1641 96),(R Z2591 u122 122),Z3787⟩,⟨Z749,(R Z1844 u44 44),Z2832,Z3934⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4038,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1082 21),(R u121 Z2102 121),Z3321⟩,⟨⟨(R Z404 u80 80),Z4133,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1340 u92 92) u122 122),Z2404,Z3654⟩,⟨(R Z559 u91 91),(R u101 (R u65 Z1704 65) 101),Z2644,Z3861⟩,⟨Z792,(R u101 Z1895 101),(R u57 Z2924 57),Z3954⟩⟩,⟨⟨⟨Z156,(R Z4058 u91 91),Z156,Z156⟩,(R u21 Z1140 21),Z2181,Z3410⟩,⟨⟨Z466,Z4160,Z466,Z466⟩,Z1496,Z2427,Z3712⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1754,Z2689,Z3886⟩,⟨Z920,(R u101 Z1938 101),(R (R u121 Z2945 121) u122 122),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1016,Z2011,(R Z3155 u126 126)⟩,⟨⟨Z258,(R Z4097 u60 60),Z258,Z258⟩,Z1214,(R u101 Z2311 101),Z3517⟩,⟨Z497,Z1571,Z2511,Z3764⟩,⟨(R Z697 u46 46),Z1800,(R u62 Z2770 62),Z3920⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4022 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1064 85),(R Z2058 u120 120),Z3260⟩,⟨⟨Z335,Z4117,Z335,Z335⟩,Z1294,Z2387,Z3587⟩,⟨Z520,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2598,Z3825⟩,⟨(R Z772 u80 80),(R Z1865 u108 108),Z2852,Z3940⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1105 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3328⟩,⟨⟨(R u1 Z411 1),(R Z4138 u60 60),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1352,Z2411,Z3661⟩,⟨(R Z564 u91 91),Z1726,(R u56 Z2648 56),Z3874⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z3960⟩⟩,⟨⟨⟨Z173,(R Z4064 u91 91),Z173,Z173⟩,Z1154,(R (R Z2193 u44 44) u59 59),Z3433⟩,⟨Z473,(R u62 Z1518 62),Z2444,Z3718⟩,⟨Z621,Z1761,(R Z2698 u120 120),Z3898⟩,⟨Z925,Z1958,(R u121 Z3036 121),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4003,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1031,Z2024,(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z285,Z4103,Z285,Z285⟩,(R u96 Z1225 96),Z2366,Z3525⟩,⟨Z501,(R u96 Z1587 96),Z2547,Z3775⟩,⟨Z717,Z1813,Z2806,(R Z3924 u91 91)⟩⟩,⟨⟨⟨Z87,(R Z4026 u20 20),Z87,Z87⟩,(R u85 Z1069 85),(R u57 Z2067 57),Z3296⟩,⟨⟨(R Z349 u69 69),Z4123,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1305,Z2391,Z3632⟩,⟨Z532,Z1659,(R Z2618 u59 59),Z3829⟩,⟨Z778,(R Z1869 u108 108),(R u56 Z2862 56),Z3944⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3335⟩,⟨⟨(R u65 Z441 65),Z4143,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u28 Z1397 28),Z2415,Z3668⟩,⟨Z570,Z1732,Z2675,Z3878⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1912 37),(R u121 Z2937 121),Z3964⟩⟩,⟨⟨⟨Z177,Z4082,Z177,Z177⟩,(R u85 Z1166 85),(R Z2217 u108 108),Z3447⟩,⟨Z477,(R u96 Z1527 96),(R (R Z2460 u44 44) u64 64),Z3733⟩,⟨Z645,Z1771,(R u37 (R u21 Z2719 21) 37),(R Z3902 u91 91)⟩,⟨Z932,(R u37 Z1970 37),(R (R Z3100 u92 92) u122 122),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3992,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z957 u20 20),(R u101 Z1988 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z183,Z4087,Z183,Z183⟩,(R u85 Z1171 85),Z2222,Z3475⟩,⟨Z486,(R u96 Z1540 96),(R Z2482 u108 108),Z3756⟩,⟨(R Z666 u69 69),Z1785,(R u101 (R u85 Z2746 85) 101),Z3910⟩⟩,⟨⟨⟨Z61,(R Z4012 u60 60),Z61,Z61⟩,(R Z1040 u92 92),(R u56 Z2030 56),Z3231⟩,⟨⟨(R Z296 u69 69),Z4108,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1248 57),(R Z2379 u126 126),Z3566⟩,⟨Z507,(R Z1605 u91 91),Z2583,Z3783⟩,⟨(R Z723 u80 80),(R Z1839 u44 44),(R u56 Z2815 56),Z3931⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4033 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1078 21),(R u121 Z2093 121),Z3317⟩,⟨⟨(R Z401 u80 80),Z4128,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1336 u92 92) u122 122),Z2400,Z3651⟩,⟨Z547,(R u101 (R u65 Z1692 65) 101),Z2641,Z3837⟩,⟨Z786,(R u101 Z1891 101),(R (R u56 Z2884 56) u64 64),Z3951⟩⟩,⟨⟨⟨Z150,(R Z4055 u91 91),Z150,Z150⟩,(R u21 Z1130 21),(R Z2168 u122 122),Z3372⟩,⟨⟨Z460,Z4153,Z460,Z460⟩,(R u85 Z1475 85),Z2424,Z3707⟩,⟨(R (R Z613 u80 80) u108 108),Z1750,Z2683,Z3883⟩,⟨Z901,(R u101 Z1935 101),(R u121 Z2942 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,(R u101 Z1999 101),(R u57 Z3118 57)⟩,⟨⟨Z187,Z4092,Z187,Z187⟩,(R u56 Z1198 56),(R Z2299 u46 46),Z3496⟩,⟨Z492,Z1565,(R (R Z2487 u80 80) u108 108),Z3761⟩,⟨Z683,Z1797,(R u56 Z2766 56),Z3917⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4018 u20 20) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1060 85),Z2048,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z309,Z4114,Z309,Z309⟩,(R u121 Z1280 121),Z2383,Z3579⟩,⟨Z517,(R u96 Z1647 96),(R Z2592 u122 122),Z3789⟩,⟨Z761,Z1848,Z2849,Z3935⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),(R u121 Z2106 121),Z3322⟩,⟨⟨(R Z405 u80 80),Z4134,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u28 Z1346 28),Z2406,Z3656⟩,⟨(R Z561 u91 91),Z1712,Z2645,Z3866⟩,⟨Z795,(R u101 Z1896 101),(R u57 Z2925 57),Z3955⟩⟩,⟨⟨⟨Z159,(R Z4059 u91 91),Z159,Z159⟩,(R u21 Z1141 21),Z2183,Z3412⟩,⟨⟨Z469,Z4161,Z469,Z469⟩,Z1500,Z2428,Z3713⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z1755,Z2693,Z3895⟩,⟨Z922,(R u101 Z1939 101),(R u121 Z3026 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4000,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1018,Z2016,(R u62 Z3167 62)⟩,⟨⟨Z261,(R Z4098 u60 60),Z261,Z261⟩,(R u96 Z1216 96),Z2325,Z3519⟩,⟨Z498,Z1572,(R u121 Z2516 121),Z3769⟩,⟨Z703,Z1801,(R u62 Z2771 62),Z3921⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4023 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1065 85),(R Z2060 u120 120),Z3261⟩,⟨⟨Z343,Z4118,Z343,Z343⟩,(R u28 Z1299 28),Z2388,Z3598⟩,⟨Z522,(R u96 (R Z1656 u80 80) 96),Z2610,Z3826⟩,⟨(R Z773 u80 80),(R Z1866 u108 108),(R Z2853 u120 120),Z3941⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4043,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1106 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3330⟩,⟨⟨Z429,Z4140,Z429,Z429⟩,Z1353,Z2412,Z3663⟩,⟨Z565,Z1727,Z2650,Z3875⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3961⟩⟩,⟨⟨⟨Z174,Z4079,Z174,Z174⟩,(R u85 Z1156 85),(R (R Z2194 u44 44) u59 59),Z3436⟩,⟨Z474,(R u62 Z1519 62),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3719⟩,⟨Z622,Z1763,(R Z2699 u120 120),Z3899⟩,⟨Z926,(R u37 Z1959 37),(R u121 Z3037 121),(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4004,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1034,(R u56 Z2025 56),(R (R u62 (R Z3182 u46 46) 62) u64 64)⟩,⟨⟨Z287,Z4104,Z287,Z287⟩,(R Z1231 u120 120),Z2368,Z3539⟩,⟨Z502,(R u96 Z1588 96),(R Z2562 u58 58),Z3776⟩,⟨(R Z718 u80 80),Z1814,(R u56 Z2811 56),Z3927⟩⟩,⟨⟨⟨Z88,(R Z4027 u20 20),Z88,Z88⟩,(R u85 Z1073 85),(R u57 Z2070 57),(R u96 Z3297 96)⟩,⟨⟨(R Z352 u69 69),Z4124,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1313 u58 58),Z2392,Z3635⟩,⟨Z539,(R u37 (R u1 Z1666 1) 37),(R Z2619 u59 59),Z3830⟩,⟨Z779,(R Z1870 u108 108),(R u56 Z2865 56),(R Z3945 u91 91)⟩⟩,⟨⟨⟨Z139,(R Z4051 u91 91),Z139,Z139⟩,(R u85 Z1111 85),Z2161,Z3337⟩,⟨⟨(R u65 Z443 65),(R Z4145 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R u28 (R Z1420 u20 20) 28) u32 32) u60 60),Z2416,Z3670⟩,⟨(R u28 Z571 28),Z1734,Z2676,Z3879⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1931 u46 46),(R u121 Z2938 121),(R Z3965 u91 91)⟩⟩,⟨⟨⟨Z178,Z4083,Z178,Z178⟩,(R u85 Z1167 85),(R Z2218 u108 108),Z3451⟩,⟨Z478,(R u96 Z1529 96),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3735⟩,⟨Z647,Z1773,(R u37 (R u21 Z2720 21) 37),Z3905⟩,⟨Z934,(R u37 Z1972 37),(R (R (R Z3101 u92 92) u108 108) u122 122),(R Z3985 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
