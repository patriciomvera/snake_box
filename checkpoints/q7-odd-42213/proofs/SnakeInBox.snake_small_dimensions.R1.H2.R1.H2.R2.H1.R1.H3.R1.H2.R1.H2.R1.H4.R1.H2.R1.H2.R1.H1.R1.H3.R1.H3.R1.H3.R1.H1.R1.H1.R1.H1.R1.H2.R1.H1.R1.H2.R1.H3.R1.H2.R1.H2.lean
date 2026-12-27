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
private def s2720462 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040583343) (lf 16846135515) (lf 3359063)) (node (lf 96216999387271) (lf 69823216607263) (lf 1859683) (lf 125353990062096)) (node (lf 87421443301511) (lf 127008023044231) (lf 1957999) (lf 15033172003)) (node (lf 125906229469349) (lf 5436465225) (lf 141304358887615) (lf 126457259802696))) (node (node (lf 11074084997) (lf 12550840499) (lf 1826911) (lf 3309923)) (node (lf 1812111379) (lf 140750240579760) (lf 1044961022799544484) (lf 125354526933016)) (node (lf 84122707067016) (lf 1044945627757707400) (lf 7449944145) (lf 14362673238)) (node (lf 97318121824421) (lf 1008921229322190992) (lf 3326211) (lf 139652339056726))) (node (node (lf 11208302727) (lf 4228309015) (lf 69825364353055) (lf 3506547)) (node (lf 46732801187861) (lf 46734143692805) (lf 1908841) (lf 125354795368476)) (node (lf 121506572181645) (lf 7315529805) (lf 2023635) (lf 12080472116)) (node (lf 1532077) (lf 186922681647172) (lf 3227943) (lf 1532077))) (node (node (lf 110512261111943) (lf 4094074925) (lf 140202699514015) (lf 3359103)) (node (lf 117108525670533) (lf 56630151028807) (lf 1925227) (lf 139648580960286)) (node (lf 53328528777233) (lf 5302181903) (lf 1007675) (lf 14227767363)) (node (lf 12684992677) (lf 1540282755446259734) (lf 3293511) (lf 12684992677)))) (node (node (node (lf 1597573) (lf 3288719377) (lf 123709890978005) (lf 3391835)) (node (lf 113811198828687) (lf 17114325167) (lf 8634112179769926238370) (lf 86871619387416)) (node (lf 118208171532423) (lf 1646665) (lf 8523735119) (lf 15435874339)) (node (lf 8412490009117514285188) (lf 6510223433) (lf 9445881521099733975230) (lf 117661971955796))) (node (node (lf 11074183301) (lf 33538661834773) (lf 53332690001999) (lf 3424613)) (node (lf 14161191059) (lf 565315) (lf 61029942616135) (lf 139648178307096)) (node (lf 10404224882845128286226) (lf 12175328519692063703106) (lf 1657385143260479568) (lf 1376363)) (node (lf 97318121808009) (lf 5839167571) (lf 3482023) (lf 126459138850916))) (node (node (lf 13355835527) (lf 450585) (lf 140202833862875) (lf 3424633)) (node (lf 99516071190675) (lf 125907840344261) (lf 7047274569) (lf 10940039198)) (node (lf 1302559) (lf 15906513101) (lf 2056371) (lf 1597494)) (node (lf 1532067) (lf 121510330671253) (lf 3309867) (lf 1532067))) (node (node (lf 110511187370117) (lf 12685107381) (lf 193520556818512) (lf 3506559)) (node (lf 7822230220957683957892) (lf 56630687948871) (lf 1007723) (lf 12080930868)) (node (lf 303139) (lf 14027448519) (lf 25502367852) (lf 15033172035)) (node (lf 15906218125) (lf 1108007568553951430) (lf 3490121) (lf 15906218125)))) (node (node (node (lf 1335443) (lf 11879702673) (lf 123709890928797) (lf 3318163)) (node (lf 26940249612297) (lf 1144019321196232862) (lf 13134568226422340206660) (lf 98966247473176)) (node (lf 1253401) (lf 12101532530700077023240) (lf 110621361574202983892762670) (lf 17046683683)) (node (lf 56628003266567) (lf 123709085573321) (lf 17249067233) (lf 14227955796))) (node (node (lf 1105927) (lf 11363464594523139899412) (lf 53332689936415) (lf 3342703)) (node (lf 7748434236364146507923) (lf 1614019) (lf 13208337187768711561254) (lf 98966515908636)) (node (lf 837756402579759250) (lf 1925325) (lf 1007715) (lf 12080144436)) (node (lf 792726454291169416) (lf 5839151123) (lf 3211529) (lf 139653412798566))) (node (node (lf 1122313) (lf 12685107355) (lf 140202833862863) (lf 3539321)) (node (lf 117110136283283) (lf 125908377247941) (lf 7047258185) (lf 10603749406)) (node (lf 999886538786652302) (lf 13758931085) (lf 1126035161941164210) (lf 15033172022)) (node (lf 4094042157) (lf 990909030104334484) (lf 3506485) (lf 4094042157))) (node (node (lf 110512261177481) (lf 12685058205) (lf 193520556703776) (lf 10939924496)) (node (lf 47832447000599) (lf 98531217785703672605851654) (lf 2056427) (lf 1335363)) (node (lf 1368227) (lf 14966972615) (lf 25502253116) (lf 15435874371)) (node (lf 7449485359) (lf 1108007568553853078) (lf 3293515) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 11879653521) (lf 1008927827197329564) (lf 3490145)) (node (lf 936845489248256136) (lf 17248526513) (lf 125909316706469) (lf 109961363914776)) (node (lf 84122774184073) (lf 128107132035269) (lf 1144045712696983758) (lf 1376323)) (node (lf 127005338443943) (lf 123709085556881) (lf 3195139) (lf 125358687682646))) (node (node (lf 4764917767) (lf 99517749035156) (lf 69825364451359) (lf 3457393)) (node (lf 46732801122323) (lf 1613893) (lf 8781695141208057757862) (lf 109961632350236)) (node (lf 33537051025429) (lf 1794243) (lf 679987) (lf 117659824472116)) (node (lf 1044931881915941000) (lf 14698602707) (lf 3293467) (lf 1044931881915941000))) (node (node (lf 84122371432583) (lf 9224227824150620029082) (lf 140202699612319) (lf 3391869)) (node (lf 99516071190661) (lf 8412634141899923931268) (lf 128108608430249) (lf 117658348077086)) (node (lf 53328528793629) (lf 6376005711) (lf 3080296) (lf 1925174)) (node (lf 11879686309) (lf 52232641372183) (lf 3178821) (lf 11879686309))) (node (node (lf 112710479126669) (lf 69823216705591) (lf 140752589668572) (lf 13087408144)) (node (lf 47832446984199) (lf 118210990497927) (lf 892973) (lf 14227767331)) (node (lf 10773132750418740527108) (lf 16040714383) (lf 1720444884832075838) (lf 17047249022)) (node (lf 16040468655) (lf 8255168603) (lf 3391829) (lf 16040468655))))) (node (node (node (node (lf 1106053) (lf 16040452239) (lf 14832853147) (lf 3408215)) (node (lf 96217938927759) (lf 12819325087) (lf 6913040483) (lf 15771762704)) (node (lf 118208171548823) (lf 7896134315035445444742) (lf 8523735143) (lf 15033720928)) (node (lf 125905424130181) (lf 6510223439) (lf 140204310257855) (lf 13422649416))) (node (node (lf 13221568645) (lf 12148170899) (lf 53332690034775) (lf 3342691)) (node (lf 10134659219) (lf 17181425840) (lf 1062975421309026468) (lf 126454038577176)) (node (lf 10268885128) (lf 1044949476249747592) (lf 7315726417) (lf 15033761888)) (node (lf 92919941079177) (lf 1008921229322158224) (lf 3350935) (lf 125359358771296))) (node (node (lf 13355786375) (lf 34638307680279) (lf 105784551419033653416149022) (lf 3252619)) (node (lf 46732801122309) (lf 97926681079912863791333380) (lf 7047274597) (lf 15771861020)) (node (lf 846763051944411276) (lf 7315497029) (lf 2023603) (lf 15772057652)) (node (lf 1925293) (lf 186922681647124) (lf 3162411) (lf 1925293))) (node (node (lf 84122371432581) (lf 4094074909) (lf 8265145767599913156766) (lf 3383707)) (node (lf 117110136348821) (lf 56630687899719) (lf 893035) (lf 1376291)) (node (lf 53328528744465) (lf 7449862223) (lf 8523833403) (lf 14228676692)) (node (lf 11611185293) (lf 122609976533143) (lf 3342663) (lf 11611185293)))) (node (node (node (lf 1204359) (lf 3288702993) (lf 123709890977949) (lf 3440987)) (node (lf 927837190414786694) (lf 17114325151) (lf 1876069) (lf 10200834072)) (node (lf 711652314142883974) (lf 44535120453701) (lf 8523735087) (lf 15436374118)) (node (lf 8412526040113556504708) (lf 53331750363153) (lf 9445881521099197104318) (lf 123159530176596))) (node (node (lf 13221666949) (lf 4094074917) (lf 69825498701911) (lf 3457381)) (node (lf 10403111059) (lf 581699) (lf 61029942616103) (lf 86871887822876)) (node (lf 87421711769747) (lf 1695949) (lf 1657385143260479536) (lf 1925288)) (node (lf 128104984289445) (lf 6107603027) (lf 3514795) (lf 15772450916))) (node (node (lf 11208417415) (lf 434201) (lf 123710025162959) (lf 3449251)) (node (lf 117108257235091) (lf 125908377215173) (lf 7047274569) (lf 11275583518)) (node (lf 34636831121431) (lf 14027432077) (lf 1859795) (lf 13422362678)) (node (lf 1925307) (lf 120960574963908) (lf 3326251) (lf 1925307))) (node (node (lf 110512261111941) (lf 12685107357) (lf 193520556818464) (lf 83572547584016)) (node (lf 1237015) (lf 47834057990151) (lf 1941739) (lf 442403)) (node (lf 319523) (lf 14966989007) (lf 208915397443644) (lf 15033983072)) (node (lf 1433647) (lf 999917328870719638) (lf 3162443) (lf 1433647)))) (node (node (node (lf 1597587) (lf 11879686313) (lf 123709890863261) (lf 3375457)) (node (lf 114910844559497) (lf 12819341489) (lf 13134568226422340206628) (lf 10200989720)) (node (lf 18143619768341) (lf 12101532530700077006856) (lf 140203773452495) (lf 17046986878)) (node (lf 56628540137479) (lf 114912858284177) (lf 17249059040) (lf 15772319828))) (node (node (lf 1543577607) (lf 103915996995733) (lf 69825498701855) (lf 3375473)) (node (lf 1220629) (lf 1630403) (lf 13208364209916567142438) (lf 10469425180)) (node (lf 981886983818403986) (lf 1695939) (lf 1007699) (lf 13087703092)) (node (lf 1044931881915957412) (lf 14430150867) (lf 3178773) (lf 17046683755))) (node (node (lf 40133315338247) (lf 12819325083) (lf 140202833862815) (lf 3187075)) (node (lf 86321931657349) (lf 117111747289221) (lf 860233) (lf 13087522846)) (node (lf 999903581552459926) (lf 14832738445) (lf 17114783975) (lf 15301640246)) (node (lf 7315267629) (lf 120960574849172) (lf 3522871) (lf 7315267629))) (node (node (lf 110512261243017) (lf 12684992669) (lf 123710025212113) (lf 11275468816)) (node (lf 47832446984211) (lf 118211393167559) (lf 1941613) (lf 1597603)) (node (lf 1466531) (lf 16040714439) (lf 2089087) (lf 15436636262)) (node (lf 7449468967) (lf 9076798001593970114710) (lf 3342667) (lf 7449468967)))) (node (node (node (lf 4630683653) (lf 1466419) (lf 1008927827197264028) (lf 3514795)) (node (lf 936845489248239752) (lf 12752224432) (lf 128108474179749) (lf 116558433779736)) (node (lf 84122707067016) (lf 1044949476249747652) (lf 1076488969238724782) (lf 1597608)) (node (lf 127004935774343) (lf 123709085524113) (lf 3227907) (lf 126458199326806))) (node (node (lf 4765048839) (lf 846776247694688404) (lf 69825364418639) (lf 3482023)) (node (lf 46731190542357) (lf 46734412161093) (lf 9076843046387410583718) (lf 116558702215196)) (node (lf 33537319477269) (lf 1925339) (lf 1666398938913718322) (lf 123157382692916)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 3326241) (lf 10994736881380318609442))) (node (node (lf 92918464454791) (lf 1548349) (lf 140202699579599) (lf 3416479)) (node (lf 117108257235077) (lf 8412670172895966150788) (lf 128108474212521) (lf 123155906297886)) (node (lf 53328528793625) (lf 7449747535) (lf 2056315) (lf 17046683702)) (node (lf 12685025453) (lf 1540282755446358086) (lf 3227973) (lf 12685025453))) (node (node (lf 918828891648401540) (lf 69823216705567) (lf 1153045214564942032) (lf 109960827043856)) (node (lf 84022336846697872777953286) (lf 127007083520135) (lf 7315693645) (lf 14228414548)) (node (lf 99517413531813) (lf 8781650092566125265038) (lf 1720444884831944766) (lf 116561655005256)) (node (lf 12819226791) (lf 12765696389844703002650) (lf 3424597) (lf 12819226791))))) (node (node (node (node (lf 1204357) (lf 8781505959783715618958) (lf 14698569883) (lf 3424599)) (node (lf 96217938911367) (lf 17114325179) (lf 106993846205060452603936802) (lf 139647641436176)) (node (lf 118207768879239) (lf 8486430125394151096454) (lf 7449927759) (lf 15301640227)) (node (lf 125906229502117) (lf 53331750395977) (lf 9445881521099734106334) (lf 15772221512))) (node (node (lf 10000375941) (lf 12550824083) (lf 69825498701915) (lf 3375461)) (node (lf 10403094675) (lf 17181409456) (lf 1062977070777794724) (lf 10201423896)) (node (lf 10268868744) (lf 1044949476249731208) (lf 7315726385) (lf 15302197348)) (node (lf 97318121824393) (lf 1008921229187940496) (lf 3416479) (lf 15772418144))) (node (node (lf 10134610055) (lf 11437260579116744491030) (lf 105785658228184424664121374) (lf 3375481)) (node (lf 83417800140907063963435012) (lf 97926681115943859833552900) (lf 7047274597) (lf 139648446742556)) (node (lf 990878240020267148) (lf 14027432133) (lf 2056419) (lf 139650057355316)) (node (lf 1532079) (lf 1531270608053633044) (lf 3195179) (lf 1532079))) (node (node (lf 92918464454789) (lf 4094009373) (lf 1843297) (lf 3408255)) (node (lf 117110136283269) (lf 47833655336967) (lf 909419) (lf 1376419)) (node (lf 10625473221738958618640) (lf 7449731087) (lf 17114816731) (lf 14362001475)) (node (lf 15906218149) (lf 135804653068439) (lf 3408201) (lf 15906218149)))) (node (node (node (lf 1335431) (lf 1369121227842879504) (lf 121510733455517) (lf 3490139)) (node (lf 927837191354310790) (lf 140200551866527) (lf 59930162520133) (lf 10939990040)) (node (lf 963853893275631750) (lf 12101532530700077023300) (lf 69826438291535) (lf 1925155)) (node (lf 1368103) (lf 5436416017) (lf 9445881518900173848766) (lf 125358553464916))) (node (node (lf 13221798021) (lf 4094074901) (lf 53332690001951) (lf 3359079)) (node (lf 12013723795) (lf 680003) (lf 13208364209916567371846) (lf 10940022812)) (node (lf 102815008792731) (lf 1679555) (lf 1657385142991847472) (lf 17047027838)) (node (lf 128104447385737) (lf 5704933395) (lf 3547567) (lf 139653278580836))) (node (node (lf 13355901063) (lf 4228358203) (lf 140202833862871) (lf 3473785)) (node (lf 99516339626131) (lf 117111478853765) (lf 860261) (lf 98966650126366)) (node (lf 122606218043535) (lf 14832738501) (lf 1859763) (lf 14227767350)) (node (lf 1053944579064430754) (lf 120960574963860) (lf 3211569) (lf 1053944579064430754))) (node (node (lf 92919001391241) (lf 103916399665309) (lf 1585320401457250336) (lf 85771570872336)) (node (lf 30238650343447) (lf 56630687883271) (lf 1958123) (lf 1335350)) (node (lf 811043) (lf 16040730831) (lf 25502367804) (lf 15301640259)) (node (lf 3288719399) (lf 1108007568553951382) (lf 3195211) (lf 3288719399)))) (node (node (node (lf 873787397950718084) (lf 97318390276241) (lf 121510330736797) (lf 3408225)) (node (lf 792713258540826760) (lf 17248542909) (lf 13134550210374361710628) (lf 10201096216)) (node (lf 18143619751945) (lf 114912455614661) (lf 140203773452463) (lf 12080971828)) (node (lf 10846928735012479320070) (lf 123709085573265) (lf 3162371) (lf 139652204838996))) (node (node (lf 2617319431) (lf 103366241173668) (lf 69825364451415) (lf 3408241)) (node (lf 46730922074131) (lf 1728707) (lf 9076870068535266394310) (lf 10469531676)) (node (lf 981886983952621714) (lf 1794255) (lf 1007667) (lf 109963242962996)) (node (lf 1044928033423917192) (lf 14698586323) (lf 3227925) (lf 17047576702))) (node (node (lf 40133852274697) (lf 12550824091) (lf 140202699612375) (lf 3219847)) (node (lf 99516339658901) (lf 125908377182341) (lf 128108608659657) (lf 109961766567966)) (node (lf 999903581552459918) (lf 15906480269) (lf 17114783959) (lf 15435874358)) (node (lf 4094009381) (lf 1761367) (lf 3178813) (lf 4094009381))) (node (node (lf 86321394720901) (lf 103915996946589) (lf 141302345474257) (lf 98965710602256)) (node (lf 47830836371463) (lf 127007486189767) (lf 893029) (lf 13422362659)) (node (lf 1859747) (lf 13893165199) (lf 69826438225983) (lf 1925187)) (node (lf 7449600047) (lf 1794139) (lf 3359055) (lf 7449600047)))) (node (node (node (lf 4630814725) (lf 3959873587) (lf 995415378645057692) (lf 3539297)) (node (lf 1204243) (lf 140750240579760) (lf 1062977070778040516) (lf 117657945423896)) (node (lf 84122707067016) (lf 936859236700815496) (lf 1144045712696787118) (lf 13423149128)) (node (lf 783718705347707014) (lf 1008921229322191048) (lf 3252619) (lf 14362173526))) (node (node (lf 9597689991) (lf 103366241058964) (lf 52232641437727) (lf 3359091)) (node (lf 46732801155093) (lf 55530505183301) (lf 9076870068535266164902) (lf 117658213859356)) (node (lf 103914386186389) (lf 1053962173398220994) (lf 2056439) (lf 125356405981236)) (node (lf 1433773) (lf 8043744303020015894674) (lf 3227941) (lf 1433773))) (node (node (lf 92919001325703) (lf 4094124085) (lf 122609976598687) (lf 3441021)) (node (lf 117110136316053) (lf 1630279) (lf 128108541542600) (lf 125354929586206)) (node (lf 53328528793617) (lf 6375989319) (lf 1040507) (lf 13422362691)) (node (lf 11879686285) (lf 1540282755446358038) (lf 3211591) (lf 11879686285))) (node (node (lf 918828892453707908) (lf 69823216672815) (lf 140752589668560) (lf 116557896908816)) (node (lf 87421443301523) (lf 127008023109831) (lf 7315693613) (lf 14362001443)) (node (lf 125905692598437) (lf 1712209) (lf 1720444884026638398) (lf 117661166649416)) (node (lf 11745419407) (lf 14967087323) (lf 3473749) (lf 11745419407))))) (node (node (node (node (lf 1335429) (lf 1450033) (lf 9224371956933029675162) (lf 3490135)) (node (lf 113810124955783) (lf 12819226783) (lf 15504023779) (lf 85772107743256)) (node (lf 118208171532435) (lf 8486466157489704943750) (lf 7449927727) (lf 15302156388)) (node (lf 125906229436549) (lf 6510223437) (lf 9445881521099734106302) (lf 139651399532616))) (node (node (lf 13221601413) (lf 1482805) (lf 53332690034719) (lf 3391845)) (node (lf 12013707411) (lf 1597507) (lf 1892455) (lf 15771828248)) (node (lf 50029859676187) (lf 647245) (lf 7315529777) (lf 15436415078)) (node (lf 128104984289447) (lf 1728595) (lf 3449251) (lf 139653010145376))) (node (node (lf 11208351879) (lf 450613) (lf 123710025195735) (lf 3408249)) (node (lf 86321931657363) (lf 117111747322053) (lf 860263) (lf 10603487262)) (node (lf 990895282651873428) (lf 14832771277) (lf 2056403) (lf 548918)) (node (lf 1925295) (lf 186922681532436) (lf 3244331) (lf 1925295))) (node (node (lf 92919001325701) (lf 11658617006051033448476) (lf 53332689952801) (lf 3441023)) (node (lf 6641530511650192507012) (lf 56629748359175) (lf 876643) (lf 12080021539)) (node (lf 1335331) (lf 100949364644900102929432590) (lf 17114816699) (lf 14362894422)) (node (lf 15906349229) (lf 135804116066455) (lf 3457353) (lf 15906349229)))) (node (node (node (lf 1597575) (lf 11879702697) (lf 123709890928845) (lf 3211615)) (node (lf 1187857) (lf 140200551768223) (lf 59930162274341) (lf 11275534360)) (node (lf 963857191810515078) (lf 12101532526851584983048) (lf 69826438291503) (lf 1925283)) (node (lf 56628540203047) (lf 6510223377) (lf 9408965512754617893054) (lf 126458065109076))) (node (node (lf 7231862348606289805445) (lf 33538661720085) (lf 69825498701903) (lf 3309935)) (node (lf 14161207443) (lf 811075) (lf 13208364209916567371814) (lf 11275567132)) (node (lf 120407194837147) (lf 1794253) (lf 1657384043480219696) (lf 12080037940)) (node (lf 128104984289417) (lf 6107619411) (lf 3383707) (lf 15772467302))) (node (node (lf 13356032135) (lf 8254890043) (lf 123710025162911) (lf 3506553)) (node (lf 117108525670547) (lf 125907571875973) (lf 7047258185) (lf 10603642910)) (node (lf 855771350710796430) (lf 15906480325) (lf 1728691) (lf 14362001462)) (node (lf 3288703013) (lf 117112082825364) (lf 3424565) (lf 3288703013))) (node (node (lf 110511187435657) (lf 12685058221) (lf 1585320401457250336) (lf 86871082516496)) (node (lf 47830836387863) (lf 98530627489893313900199942) (lf 1925347) (lf 1597475)) (node (lf 1351843) (lf 14027448463) (lf 208915397443644) (lf 15302418532)) (node (lf 4228259887) (lf 1108003719927611542) (lf 3244363) (lf 4228259887)))) (node (node (node (lf 1089541) (lf 11879686289) (lf 1008927827197329612) (lf 3440993)) (node (lf 936828446616682632) (lf 17248542897) (lf 13134568226422339960868) (lf 13087473688)) (node (lf 2214797321) (lf 128107132035271) (lf 140203773255855) (lf 1376310)) (node (lf 96218610196615) (lf 123709085556937) (lf 3187075) (lf 123159664394326))) (node (node (lf 2617434119) (lf 103366241173652) (lf 52232909938719) (lf 3441009)) (node (lf 46731190509587) (lf 1859779) (lf 9076870068535266394278) (lf 13087506460)) (node (lf 1286173) (lf 1925327) (lf 811091) (lf 116560312827956)) (node (lf 1044931881915957384) (lf 14295916691) (lf 3211543) (lf 1044931881915957384))) (node (node (lf 9739988966106397196292) (lf 16845856923) (lf 122610245099679) (lf 3375485)) (node (lf 117108525703317) (lf 7822338331541218279556) (lf 128108608659625) (lf 116558836432926)) (node (lf 999903581552427150) (lf 1695823) (lf 16577781975) (lf 876598)) (node (lf 7315365933) (lf 52232641470535) (lf 3350935) (lf 7315365933))) (node (node (lf 95117487743109) (lf 1564735) (lf 123709958095056) (lf 9664118800)) (node (lf 47832447049751) (lf 127008023060679) (lf 893005) (lf 13423108168)) (node (lf 1351717) (lf 16040845519) (lf 1720444884832075870) (lf 1925315)) (node (lf 11879702695) (lf 6376087635) (lf 3375445) (lf 11879702695)))) (node (node (node (lf 10000343173) (lf 3691405331) (lf 1008927826794610844) (lf 3228003)) (node (lf 1543675923) (lf 17181425852) (lf 1062977070778040484) (lf 123155503644696)) (node (lf 10268885140) (lf 8560226109437932765320) (lf 7449976913) (lf 14228455508)) (node (lf 1035923583015338118) (lf 941365585509941392) (lf 3293443) (lf 15772336214))) (node (node (lf 10134560903) (lf 4228309031) (lf 69825364418591) (lf 3391859)) (node (lf 46731190509573) (lf 55531042054213) (lf 9076870067985174806694) (lf 123155772080156)) (node (lf 121506572230797) (lf 5436448837) (lf 2023651) (lf 126455917625396)) (node (lf 1417379) (lf 1744981) (lf 3326245) (lf 1417379))) (node (node (lf 110511187370119) (lf 4094124061) (lf 140202699579551) (lf 3506557)) (node (lf 99516339626117) (lf 47834058006599) (lf 128108541313192) (lf 15771877406)) (node (lf 53328528777241) (lf 7449731143) (lf 1007707) (lf 13423370312)) (node (lf 15906250925) (lf 1540278906820018198) (lf 3227975) (lf 15906250925))) (node (node (lf 87420906365063) (lf 69823216672799) (lf 140752589652176) (lf 117657408552976)) (node (lf 118207768879251) (lf 118211393151111) (lf 130307833036972) (lf 14362632278)) (node (lf 99517145063557) (lf 53331750412361) (lf 141304358887647) (lf 125357748158536)) (node (lf 16040452263) (lf 14832853203) (lf 3490133) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ea3dbc4c70ea9 0x1eee13f87b98aba 0xf023dec3a907b9 0x17f43dfc5690a66) (w 0x18ac2d385a90cba 0xafc26784970c52 0xa240e647c189ea 0x14cc2bd4285850a)) (q (w 0x1f162c8847e8f87 0x18d43e3c65b0c4d 0xd461a8807a8f93 0xfa23e5c271046d) (w 0x18023e6c55508b6 0x10cc3dd47cf8cc6 0x1f4e32d86588fa3 0x80c04547d58c2a))) (q (q (w 0x150c2a684b68faf 0x1f6e28185788fb3 0x1f762a085470b09 0xfb23efc3a90785) (w 0x1f8e08187e18aaa 0x195c3f2c6630cc1 0x10fc2b6857b0fcf 0x40400a47e98aba)) (q (w 0x3dc1ef47eb81fa 0x15041f847ed8752 0x112c17983eb87d6 0x1fbe16683ce87e3) (w 0x1f4c31a47f181ca 0x73231ac5290ad2 0x1912141c283050e 0xf323f9c6610cc6)))) (q (q (q (w 0x198c2fb47f581ba 0x18f429d47f78c02 0x19542f645af8b5e 0x1fe633186128c7b) (w 0x164423c47fb8cc2 0x169430a846c8ffb 0x1ffe263852c88db 0x1854400c65b0bf1)) (q (w 0x201626d849c9007 0x11c2300c7f90c01 0x1fe62fc85a50c2a 0x12ea403c60107b5) (w 0x186c30c480985ee 0x11b623685f88c33 0x15da405c2f707dd 0x192c2fd480d8aba))) (q (q (w 0x203e22783ec8bf7 0xf6c408c5330aed 0x11b623683c69027 0x73240ac2c70795) (w 0x5bc0bd81810f56 0x206617c83ea902f 0x1aea07dc5b701f5 0x7322dbc6b101ba)) (q (w 0x37438a481b8426 0x37439a481d8e3e 0x198c319481f8ef6 0x208606e81208c67) (w 0x208e3a280dd0f29 0xca42e486110be1 0x88c11b48258376 0x204a414c0d1104f))))) (q (q (q (q (w 0x521b0c36106ca 0xa2c151436585f2 0x6ec2d185ca9027 0x20ae063811a8b97) (w 0x1f8a416c28b02ad 0x35c39b47e388be 0xc8a2dbc5b701aa 0x17f2417c321068a)) (q (w 0x1a82418c62b0c76 0x1fe41e34833899a 0x20d630d85fe8ff3 0x6d21b2c2b306c9) (w 0x192241bc16f02e2 0x200432348398c96 0x20f622388189077 0x18b241fc44f07d5))) (q (q (w 0x17240dd462d8cc6 0x18ce31986608b93 0x2106281857d0ffe 0x210e26c819b036d) (w 0x15622d4c5a90c99 0x5ec0dc48459076 0x114c41648478426 0x1f0e3e183dc905b)) (q (w 0x52424c0d50249 0x3fc364c6c90da6 0x1b62369c103020a 0x1b4c37f87670fd6) (w 0x1bec3f586d68da7 0x192c32e47eb8ec6 0x213604c867e9097 0xf3a427c0510249)))) (q (q (q (w 0x34c092485185aa 0x215616584a090a7 0x199c302c64b0c09 0x171c321859a8ccf) (w 0x79427f48578002 0x6e242cc49d0942 0x216e27f81df03ca 0x21762d286590ad9)) (q (w 0x11c442fc7d50ad9 0x218e32185ee90c3 0xf6a432c5310925 0x196c2f248678856) (w 0x1fec2bd48698bf2 0x16862d185a08ff7 0x12422d1c2230161 0x189c1e0886b8a6e))) (q (q (w 0x11a2313c5a50bf2 0x1f4421986690c32 0x181e30d860690db 0x15a2437c0cd104d) (w 0x15742b648718aba 0x1f563ea847090e7 0x1d4a403c80708d5 0xea41ed487589ea)) (q (w 0x21e61c4847090ef 0x73243dc85f08d5 0x186c2f4487d8ace 0xa8c13982828bd3) (w 0xafc1e0487f854a 0x220e05d86b09103 0xf1c442c5fb0cb9 0x128427982b90ad2)))))) (q (q (q (q (q (w 0x14cc1e14887893e 0x19742ff88898ada 0x173c2e885a70b56 0x16742cd80008b4f) (w 0x167612d856c8b37 0x16ae39a82bf0e79 0x173e3a982bf0e95 0x1cba2e8c3430ad1)) (q (w 0x16b42e945ff817a 0x174e0cc81cc8b5b 0x15e2445c4f50e79 0x6ea446c29b04ee) (w 0xe24186485790ae 0x171e2e381ba911f 0x15a4448c8850785 0xf0c29985689127))) (q (q (w 0x225e2988490912b 0x7322f7c5ef0651 0x9b40e6489984d2 0x14cc2b6426d84ea) (w 0x17e432c82758782 0x18ec31c489b8b4a 0xafc267830c913b 0x7860f08236913f)) (q (w 0x220a2f3c63b0bcd 0xe3c33d4883817a 0x165400048a18712 0x4ac0a945958b2e) (w 0x228e12d829a8b2f 0x219a43ec4f110f9 0x3bc36748678752 0x229e16a84a0914b)))) (q (q (q (w 0x13d42d286590ad1 0x196609581468b4b 0x18061f0860108dd 0x22a6390842b0e59) (w 0xe72455c28d0b1d 0x1e604a809900f2 0xf0a456c0eb0235 0x56443d48af8166)) (q (w 0x13d42b448b184c6 0x22d61d983ec9167 0x95612b82550aa1 0x95e27c82610ad5) (w 0x986194863d0c1d 0x4922b3c5671155 0xe243a5463d80e6 0x226613788989157))) (q (q (w 0x22de250834f093d 0x189245cc3b3079d 0x7f404648bb8cc6 0x22fe29b84ac917b) (w 0x84444c48c187be 0x1aca461c2a3053e 0x85c14248c58176 0xc42463c29f054a)) (q (w 0x140c2bb48c9871a 0x198645d86609197 0xc4a45dc5150399 0x212c314486990d2) (w 0x233e22583e8919b 0x23461dc844707d1 0x234e15281d90479 0x1fde3de87f70785))))) (q (q (q (q (w 0x235613582730399 0x15b246bc2b90945 0x5dc11e48919122 0x1434287882491b3) (w 0x236e29b84b08a1b 0x48a46ec64b0c6d 0x8411c48df8082 0x1eea470c0d9024a)) (q (w 0xe5c23f48e3887e 0x18a6325862891cb 0x214a418c8310921 0x13d42b548e780d2) (w 0x18ae31d862a91d3 0x18ee091801f023d 0x226414181f70545 0x85c14148eb84de))) (q (q (w 0x812476c29f054a 0xa0c041c2110106 0x23b4137889911d6 0x226410b82a491d7) (w 0x23be4618289050a 0x196c32e85f904e9 0x156432486470c96 0x17e6425864884eb)) (q (w 0x1574325c5590ada 0x236e46d83de9097 0xf84478c7cf0c89 0x15621f0c2e30ab2) (w 0x23c41ee48f38fe6 0x23de1d488f58ab2 0x1ef247cc12d04b1 0x23cc3dc46678cce)))) (q (q (q (w 0x7c010823c91f7 0x23fe05988d891fb 0x20ee2ac883b0785 0x6760fd804b0339) (w 0x238a480c0b30479 0x199e07b843f0cce 0x234a481c0430975 0x3741e748d384de)) (q (w 0x241e2a68234920b 0x127a484c5530975 0xae4189490b920e 0x243e2a68238921b) (w 0x1fa2488c3b31209 0x168400047e984fe 0x121c2a984b68b43 0x245622383ea9227))) (q (q (w 0x12ca48bc44d07d5 0x61c11c491985c6 0x247624184ae9237 0x156248fc3a91075) (w 0xc8a2d4c6390b52 0x78411c463985f6 0x192646e864883c3 0x156246ec44d0fc1)) (q (w 0xc08749218c8e 0x140c2954923800a 0x236612d88d88a57 0x212a492c5010b1d) (w 0xb2c0c4492784b6 0xa8a494c239079e 0xe34335492b8506 0x1fde1d487f6925b))))))) (q (q (q (q (q (q (w 0x176a497c023079d 0xb0c431c32910c6 0x24ce27a84f71263 0x162e2c5853d0b19) (w 0x1f5a2c6c43f0f71 0x9c1a847d786f2 0xd4602388bc804f 0x14620cec1710339)) (q (w 0xacc183451989da 0x146e276851a860f 0x1222182c2b30609 0xacc1814489856e) (w 0xef615a83bc8607 0xb5a16dc2b105b5 0xac416c42d78562 0x67e0b8819e85b3))) (q (q (w 0x13fa28ec4ed0a39 0x5bc0c444ff89d6 0x62e0b7818a8313 0x6523e5c0d50f95) (w 0xaa4162419582d6 0xb0e15482c2858b 0xbc2177c2ab05dd 0x5a40bc42f18556)) (q (w 0x1446272851082f3 0x210a242c4e70909 0x13ac42d44e780c2 0x216e2c888ee9087) (w 0x24ca1b0c43b06c1 0x139428648bd89c6 0x167e2cf80008a1b 0x6ea000c5990001)))) (q (q (q (w 0x17140dd45998b86 0x170e2f583288377 0xca22e2c5ed0651 0x17cc19445eb8be2) (w 0xd9e2fa83668653 0xfea2f6c60907f5 0x182c1fd45f18c1a 0x17ce30f848487f7)) (q (w 0x12122fac6230909 0x18fc29d44858c42 0x14ee320853a8c13 0x17b21b3c66306cd) (w 0x196c30445ed8cb6 0x17c630d85f08c13 0x170a2ccc6530b31 0x195400045c38ca6))) (q (q (w 0x6ee32a81ba8003 0x16d22e2c6550b89 0x190c2de45b58c86 0x170632185c08b7b) (w 0x177a2edc6430bb5 0x190c2f945df8c86 0x16e630885b88be7 0x167a2f0c6110bc1)) (q (w 0x18442f5459f8c22 0x16fe2eb85be8bd7 0x522ddc5d70b75 0xccc00a45d78eee) (w 0xad615a80148667 0x52158c2b10029 0xa9c00a460b8dde 0xace1598014854f))))) (q (q (q (q (w 0x5215bc2b70029 0xce400a432d865a 0x183638d80148673 0x52308c76f0029) (w 0x1d8c00a461b8ebe 0x18863bc80148c3f 0x52311c7670029 0x1dcc00a463f8e92)) (q (w 0x190e34b80148c83 0x52329c76b0029 0x19e400a46558e66 0x5635b80148cb7) (w 0xcf2009c0130679 0x2419e46638de6 0x3e007833c8013 0x175a19ec70f0cc5))) (q (q (w 0x5d424445d78e1e 0x182e0b3860a8913 0xada153c6f1054d 0x5b42fa42b782ea) (w 0x12160b684848beb 0x18322f9c16d0be5 0x1c1c308460d8dca 0x186e37b861a8c23)) (q (w 0x188230fc6fb0c3d 0x1bfc31146218e26 0x18fe376863e8c47 0x190a320c70b0c81) (w 0x1c0c32946438d1a 0x195637486548ca7 0x5232dc6710cb5 0x132c1f040158d5a)))) (q (q (q (w 0x198e15488bc87c3 0x19c62b884f30945 0x8e40f080210311 0x1a5e16783248cf3) (w 0x1ade2248451001d 0x1bbe0da81d90315 0x1bce0cd84d909ce 0x1c0e0c082230471)) (q (w 0x1c6e06580db0c19 0x1cce39a82e30e7d 0x1e1a3a4c5030e7d 0x1cf23afc7ad057e) (w 0x13343a94763899a 0x1334269877e8ecf 0x1d4c268874a8ed7 0x1dce1db82b08edf))) (q (q (w 0x19262ac86490a5d 0xa8a3bbc4d3071a 0xa411a47798512 0x22f629885688eff) (w 0x23be3e387d30926 0x1fe2499c0bb078d 0x5dc24a47f98176 0xf040598537047a)) (q (w 0x24d640087c7078e 0x84610b82110399 0x24de1c183870651 0x2c249cc22111f1) (w 0x4ac11183bb020e 0x24dc238493b819a 0x24fe212846a927b 0x25063ad828b0d9d)))))) (q (q (q (q (q (w 0x250e13f84330af9 0x1f324a2c0e30799 0xe1c238494785e6 0x252e13d857a9293) (w 0x5a40b684930e09 0x2066084881882d3 0xabc3b684f50921 0x1574474494d8552)) (q (w 0x99e2ea8266929f 0x23ba127c24f0b32 0x13a412745d589ea 0x15a2127c5710ad2) (w 0x11741f5495189d2 0x254e2b0856c88bb 0x15542c7495584be 0x7bc0f8857892af))) (q (q (w 0xab415483c092b3 0x155c17b83e892b7 0x2546271895092bb 0x24724afc1d10ae1) (w 0x193248ec1f103da 0x120c248462b8c56 0x13a4272857692c3 0x258e17b84b489d3)) (q (w 0x1b3a4b2c3b307a1 0x7442b5496788be 0xecc4a241d189fa 0x225e44b856a89fb) (w 0xac24a2c9670eb5 0x21940e84967805a 0x4c007861083a3 0x74c4af48658012)))) (q (q (q (w 0x25a615c896492bf 0x259a4b5c43311f5 0x158c2bc496782de 0xf3c1a6841a92db) (w 0x25c600982b292df 0xd0619f83410f7d 0x4c004800f0c45 0x96c43949738f3e)) (q (w 0x3440f0892890e7 0xf02494c7f10446 0x14c42b749758756 0x73c0e849778926) (w 0x1f741f441cf83a6 0x15a4466849083a3 0x25724bcc4fb067e 0x9f42e4495d8766))) (q (q (w 0x25f616e83ea92f7 0xa7612d82770539 0xb624bfc2f70645 0x26061e683cf069a) (w 0xfca4c1c00501a2 0x157443d49858776 0x10bc21285ea930f 0x262e1b4839c9313)) (q (w 0x23ac46182011131 0x16143da48eb91da 0x5bc11a48ed89e2 0x13b4476498d82e6) (w 0x263e2a4823891db 0x226414285150b15 0x96c44d499184de 0x13d43134935926a))))) (q (q (q (q (w 0x2656138823c9327 0x1e4c36b88eb0cf9 0x9c44c649978df6 0xbe44b846ad8d5a) (w 0x344159497185e6 0x1fc61d987f09333 0xc824cdc55f0ad1 0x12224cec82f05b6)) (q (w 0x8c18d448989de 0x3441e7499f8646 0x1dfe3bf82369343 0xc72100c2010a35) (w 0xeec15a49a3807e 0x3b607686d8934b 0xaf615e84fb0921 0x15c201dc03b05dd))) (q (q (w 0x11541f442ef89e6 0x163c28084ae89f7 0x18b42b6855b0a62 0x156432386450fa6) (w 0x192e299864a934f 0x26a630b88390ab1 0xf8c18149ab88d6 0x4d21b8c04d06e2)) (q (w 0x238430641358156 0x11a24d6c0fd0202 0xcbc20c49af8712 0x10b4365432f883e) (w 0x107e06a82368833 0x18d6281855d0c69 0x941a9814100f9 0x1f604b809903ba)))) (q (q (q (w 0x1c5404bc2470e2d 0x32402f860c8283 0x4920eec11f0246 0x26c6034835381b2) (w 0x127c4ce41dd83ba 0x77c0ec84c1120e 0xa1413782a5123e 0x1fdc21f872d0b22)) (q (w 0x1834082804d0e42 0x207406e80c90232 0x3ac372872b0166 0x26ce38a89b103ba) (w 0x234e2c888d30509 0x1c7c46986670e59 0x2bc07f89290e42 0x26cc092805f0c1a))) (q (q (w 0x1c544d881dd0e2e 0x1b2c372872b012e 0x1c9c48987249367 0x23dc26084c7099a) (w 0x7e40fb858b0842 0x164414f82a31132 0x24a438f86670e5a 0x3fc12387210e2a)) (q (w 0x17c3068717015e 0x47c09280eb00d2 0x26cc36586e50e56 0xa8c0fc8898815f) (w 0x10842c8858b053e 0x1c8433387f70e5a 0x3ac3068717020a 0x20744d881dd0192)))))))) (q (q (q (q (q (q (q (w 0x1b2c372872b0e2a 0x25c05780b31366 0x3f4080860c815f 0x91c38a89b103ba) (w 0x1562057c0af0e2e 0xef42a847f78996 0x24a640e811e9227 0x24d615f89351241)) (q (w 0x13cc27a84a30e49 0x22f645e84909367 0x2072490c7c71241 0x1c8240ec125012e) (w 0x183440087df020a 0x1c542ac80d90c8e 0x48c05180b3048e 0x264414f49b58e2e))) (q (q (w 0x4924c8c59111a6 0x1c74269881d136a 0x199c38b481d815e 0xafc24b49b58d96) (w 0x2cc48f49b789ea 0x16724ddc11f1373 0x1c5432388fd0fa6 0x1c5c2ae82470ab2)) (q (w 0x26ec01f80fd0c1a 0x203a2cec9b5103a 0xf415a480f8206 0x55c08f863b0152) (w 0x40c227803d901e 0x155c38b827f0d96 0x15dc13b85030e4e 0x1f942ae86e511f6)))) (q (q (q (w 0xf24dac5590c8a 0x1c5c13f86cb0206 0x25f201ec2770dca 0x8fc36584b30206) (w 0x155c38b872704fe 0x108440e8575007a 0xad448d8140807b 0xfc08c80ff0a9e)) (q (w 0xb7439283eb07d2 0x1b941898311057e 0x2bc38e881d00a2 0x25f428f856892fb) (w 0x15e428187270aae 0x17a44da8421007a 0x193c3e9862d0fca 0x1c842ac86470c8a))) (q (q (w 0xf62ae881d0b3a 0xf22cec0411205 0xf6057871d09a6 0x2bc481c4d30e39) (w 0xa2444c814092fb 0x1b9439582a3054a 0x2fc1728856936b 0x255418884f9016e)) (q (w 0x1abc1c68777123e 0x2264138867303d6 0x1c64371872b10b6 0x191c3e986e50e52) (w 0x5042ac864f0bd2 0x5062c889b5040e 0x77c1c6890d0949 0x231c142867303b2))))) (q (q (q (q (w 0x193c2f48141053e 0x1b9439589b50ab2 0x25f42c8881d00a2 0x2bc38e803d0e5a) (w 0xc4c15c89b28e53 0x17a40ec838d0eee 0x121c32782850ce6 0x81c2ac829f118e)) (q (w 0x1cac4da814109be 0x1ca438e85910dca 0x25f440e8051015e 0x19ca394c03d0e5a) (w 0x50427a88c70eee 0x1b9439589b5040e 0x25f42c8881d00a2 0x2bc38e803d0e5a))) (q (q (w 0x7420a0c7290e4a 0x24c1cf836906da 0x11f423c8347136a 0x5043908555089a) (w 0x2bc01e872d0b22 0x2644182403d903a 0xfc08c83690e2a 0x23741f4847d048e)) (q (w 0xecc2aa844d0e2e 0x207405786e50e56 0x24e2c8803d0e3e 0x121c14281d90945) (w 0x13d4393858b0e4a 0xae4171850109e6 0xc4c188852d0a5e 0x1b94395847d06fa)))) (q (q (q (w 0x12fa08cc2070b22 0x1c9438d84870082 0x140427a83d30e4e 0x14bc15c82dd05c6) (w 0x11cc18983110a5a 0x18320a0c05106fa 0x103c35b80130012 0x112422881410f8a)) (q (w 0x81c028872b0232 0xc3c15c89048233 0x1c9c12382e30e2a 0x4642a085530e2e) (w 0x193c32685e9113a 0x26d404987210ab2 0x2bc38e859112fa 0xf438f881d00a2))) (q (q (w 0x183401189048127 0x1b2c4d680fd0a9e 0x156432287e511c6 0x1c54494803f1206) (w 0x1c7c40e8717048e 0x1c84049872d007a 0x8c3064093815e 0x24a4488803f01fe)) (q (w 0x24c38b82470e2a 0xf601e871f103a 0x24e30987cf07b9 0x11aa057c55d1161) (w 0x26a423740938126 0x50626687248233 0x2ba0e8c38b0e39 0x217433240af8866)))))) (q (q (q (q (q (w 0x1c820ecc7b90aba 0x134c2ac44198832 0x134c1c4811888e7 0x1ade03181248233) (w 0x1c8445483a90125 0xf74120857a8e37 0xad2392c7cf0fca 0x88c3e5472980be)) (q (w 0x47c01f88fd0c1a 0x207606a884904e2 0xe2421682e30c01 0x25c40e87148c03) (w 0x404031860c90af 0x216e08f812501fa 0x16442ec1010245 0x141417084ac9163))) (q (q (w 0x364064860c85c3 0x11c242dc8b110b6 0x216c33948dd871e 0x216e0ac81610d96) (w 0x1b2c390842d0f79 0x3ac07e80ff121b 0x25f607b87bc9253 0x26463068929023d)) (q (w 0x8f424f825b05dd 0xbbe48d81870a9a 0x1c542ac84c10282 0x20e430a87d3012e) (w 0x414486491b8c2e 0x1672486c0eb0202 0x132c3938553090e 0x17c38e84c10282)))) (q (q (q (w 0x264448681210ab2 0x20e430987cf1236 0xf4391871f0c2e 0x1c7426587269237) (w 0x15641f782f90602 0x1c841d3890d0aaa 0x3243ef83c30c1a 0x20e448d80b301b2)) (q (w 0x184c30b88010f9e 0x1c54391871f0c2a 0x19ca48dc03d012e 0x16402f81d183a2) (w 0x243648686738246 0x18324c8c0c9023d 0x7424d6c9910c76 0x36409289b100c6))) (q (q (w 0x24344d689290c1a 0x1abc42d891b08e2 0x25c38a871f10ae 0xbba0e8c03d0e46) (w 0x3fc20c42ef81b2 0x41420c490d81fa 0xbbc486860d0202 0x11ac2ac84c10282)) (q (w 0x215c357885b1236 0xf439180970e2a 0x1f3c32286030fa6 0x19cc4d6414183a2) (w 0x216c48d84710282 0x25c38a88570d5e 0x209a0a0c03d0e46 0x155c39341d18192))))) (q (q (q (q (w 0x10c38e83ef0996 0xea4390812303ba 0x20e41e18559074e 0x11ac30a86171002) (w 0x216c4d6811f0166 0xfac021812283bb 0x26b40ee84211152 0x12ac3ec872683bb)) (q (w 0x1304122877f031a 0x15ec2ac85010a6a 0x1f9441c88731286 0x184c30b85ad0fa6) (w 0x9fc235861d0c2a 0x40c30686cb0866 0x1c5c38d810501fe 0x50439681dd01d6))) (q (q (w 0x215c357885b0e3e 0xf439180970e2a 0x7764d484708283 0x62220cc38909a6) (w 0x15c224dc02d0936 0xfc30644ab919a 0xedc08f88e1024a 0x62230ec0dd0a9e)) (q (w 0x8e40f085510932 0x47c01f812483c3 0x784111860d0933 0xd3420d840101ba) (w 0x1fd401e881d120a 0x25c38a81410c3a 0x784011812483c3 0x50406e861d120a)))) (q (q (q (w 0x24a0f0c0970e2a 0x2434390887b0a66 0x3ac01f860d01fe 0x1abc08f812510b6) (w 0x8e4016825b103a 0x15042a18905046e 0x37401e872303c2 0x25e04b87150282)) (q (w 0xb0a0f0c103023d 0x15c2161c5950bb2 0x58446e45418faa 0x19ce4d484688c3b) (w 0x20e423946af885a 0x1c6e32285588d97 0xfba38ec4d11269 0xafc499471f8766))) (q (q (w 0x1c9e12487168e47 0x11aa3eac4cd1351 0xd841b347d98ff6 0x1f943e7850905be) (w 0x232c319852886c3 0x9343dc43678a06 0x1fee1d983ca8c67 0xa6a40ec0a502a5)) (q (w 0x1c9c34748278422 0xb2c1e5468f812e 0x1f3c31688c08e4f 0x15602a88c890af) (w 0x216e24184c30925 0x1db21fbc3f70785 0x24844a648a9899a 0x1d1a460c76d099a))))))) (q (q (q (q (q (q (w 0x121c2a848c98492 0xf2c01583cc921b 0x24a603388529237 0x259a499c15f08e1) (w 0xf4411e82370446 0x250e0718271126b 0x253606d80a5054d 0x1cc24d6c0d9054d)) (q (w 0x29438149b3848e 0x156426082ef054e 0x20d404b86470cbe 0x24a177c95b1002) (w 0x26d607b842d02b2 0x230417787f50ec1 0x91c39884050806 0x232434a42ef8e8e))) (q (q (w 0x134c44742ef85de 0x1d72202c2a90556 0xbd425a49bd89a2 0x8f217ac5530a26) (w 0xe4423b49bf8302 0x1cc38c49c18896 0xab415583de9387 0x271e0d084b6938b)) (q (w 0x4ca4e4c17f0e31 0x8f24e5c25104e2 0x12524e4c9cb1392 0x2724153462b8c56) (w 0x2ac08f49c9929a 0x4824a6c94d1392 0x155c40549c980e6 0x26b605289ac9017)))) (q (q (q (w 0x27364df87031395 0x46c42280731379 0x1db44e580ab12b6 0x18ac2ac49bd939a) (w 0x27243ae84d10c57 0x5dc0bf82a70156 0xabc15489bd047a 0x27343b6894d0ec2)) (q (w 0x25c1238731135a 0xf3a177c2ef0e8e 0x60438c494d8596 0x26f616584a4935b) (w 0xbbc4e5c2490d29 0x1b408d42ef8e8e 0xf341a683ce939b 0x25be4b783cc939f))) (q (q (w 0x25c4e8c0670249 0x274e20783d2812f 0x27561f4804d07d9 0x14a24ebc10907e5) (w 0x16223e4c4910f92 0x1272100c5850402 0x157446549d98596 0x17a4327855893b7)) (q (w 0x10163ae840509a6 0x48a4eec05d036d 0xa0c14d49df80be 0x278e02e871893c3) (w 0xbec243819b1211 0x279622788189213 0x3ac08289c50ec9 0x1d8406e89b293cf))))) (q (q (q (q (w 0x2cc3018801078a 0x278c091812513ce 0xc724f1c2a9055a 0x272a4f4c3970592) (w 0xbbe3a382ef13c6 0xf4a4f1c271137d 0x2c24f5c0dd0596 0x3fc06482230776)) (q (w 0xfc441e800e93db 0x27be2628558907b 0x27c60d981fb0545 0x20f24f9c4c11095) (w 0x17c08282f913d2 0x27a626d8718907b 0xf144f380b30239 0x191c32288010f9e))) (q (q (w 0x6d24fac2a9055a 0xf40c081230096 0x13fa01ec05f13d2 0x27a425241e983d2) (w 0x27a419249f783d2 0xba4fdc39113f3 0xa9c06c818713ee 0x27de01e82ef13da)) (q (w 0xc1c24389ad0941 0x27ec4f4832113ee 0xe5c4fc4307807a 0x26b411c4307860e) (w 0xb3c15380c90446 0x253201ec03d060e 0x270c01e4307876e 0x26b624384a0807b)))) (q (q (q (w 0xf63a3803d1395 0x92434a89c30249 0x27a606e89ca9387 0x48a4e1c7471386) (w 0x27d42ac49f7820a 0x1db426682490d2a 0x32406c82a700be 0x270c3b082490d2a)) (q (w 0x50201ec747007a 0x272c01e89c30c7a 0x213c187403d8e8e 0xaac2ac864f0bd2) (w 0xf43ae84d30552 0x48a0a0c8c90d2a 0xa9c4f3830f00a2 0x36406487cf0bce))) (q (q (w 0xf1434a85f70bfa 0x2cc4f487610492 0xf43ae84d30282 0x1d1c15482ad0556) (w 0xdac1b6858a807b 0x1cc412387468283 0x1cc191403d807a 0x179e0f384fe861f)) (q (w 0x21422fec3bb1015 0xedc2d1475d81b6 0x17403382a6909f 0x91c410873090a3) (w 0x3ac46486950e8e 0x270c42788509387 0x37438c82ef01d6 0x1a543a382470e62)))))) (q (q (q (q (q (w 0x10b4235484f9192 0x1b4430981591387 0x271407e86b50f9e 0x88c3b285a30f96) (w 0x1da417789ed076e 0x232434a80dd007a 0x214406e812485df 0x91c398884f05de)) (q (w 0x232434a87470e32 0x3544df88c085df 0x1c64398832f04e2 0x1d1c01e82ef048e) (w 0x6d2177c8c90d2a 0x131c0c087710336 0x36442882a71182 0x232434a84c10192))) (q (q (w 0xa9c4df88a8854f 0x6e438188508b47 0x83c15388a90302 0x1dd437885a31132) (w 0x1c6446486950982 0x1a544f58404854f 0xf43b482ef1192 0x101642283c0807b)) (q (w 0x1fd2156c2a9055a 0x37417782390a9e 0x12540bb88c90d2a 0xaa415786470f8e) (w 0x1d842ac803d0eda 0x1d1c4d982a7055a 0xa9e2668558807b 0x1fea156c4d10ab1)))) (q (q (q (w 0xee41f642ef8596 0x168e064870289a3 0x8e234ac0cb060d 0x5644d546b581ba) (w 0x1bc621084768da3 0x161238cc0730245 0xa3449c4585889a 0x32406c861e851b)) (q (w 0xfb418089a48e8f 0x8d23b0c55707d6 0x206a3b4c1810442 0xf2416d476d841e) (w 0x154c25a42db8056 0x9e413e88248ee3 0x13d449084908feb 0x1fee27b85688923))) (q (q (w 0x1682170c4c905c1 0x190a40dc0b90186 0x1a9c004800f0026 0x94e1298132909f) (w 0x21461c88397001d 0x13ee2aa83b909f5 0x15b2129c25302a1 0x57423748a984c6)) (q (w 0x103c40a48c18716 0x80c1bc851a902b 0x19c381860a9193 0x604371493980ba) (w 0x5ac17184b0934b 0x2cc3ef49b382da 0x272e28184ae938b 0x248627a892102d1))))) (q (q (q (q (w 0x182a4f3c42d11ed 0x23d24f4c0c901b2 0xf724f5c58f0842 0x5ac4e548119022) (w 0xecc4a649cb82da 0x27d6124868a93db 0x242e0c084db1215 0xb5a4b1c48712c5)) (q (w 0x151c1f949f9869e 0x2cc44349fb8b1e 0x1574215857693fb 0x3fc033860a93ff) (w 0x280618089e9024a 0xc0450089e9023d 0x18644d74a018dc6 0x28041f484210c9e))) (q (q (w 0x1eec3884a038aae 0xfa43638421089a 0x1c02363c6eb101e 0x28042ab86c71406) (w 0x203e2ac86450fca 0x203a500c9e91271 0x26c4305480f89a6 0x1bd4405810501fe)) (q (w 0xddc007460b901e 0x41402f83eb105e 0x7fc44c823713d2 0x1c340b384b50976) (w 0xee42a5854f0aae 0x1b8a1bbc2f70c16 0x8e21bbc37709b2 0x20041e180b3134a)))) (q (q (q (w 0x1c7438285590c8e 0x1be41bb86f509a6 0x182c2a783a70766 0x18f21bbc6eb13ea) (w 0x1f7c37c460b81ba 0x210a407c0b301ba 0x128449c89a5869e 0x26942504939893e)) (q (w 0x60449c49a5893e 0x924345848709ae 0x5a249cc6eb0dc6 0x24e4382816989ea) (w 0x191c40087c7101e 0x1bac124868b0ab2 0xdde26983770dfa 0x203e38284cd1241))) (q (q (w 0x203c24381811349 0xddc37a84d900e6 0x1bac124868b0dc6 0x1a2e134876886ef) (w 0x136c0dc807313e9 0x1a2c3b681810dd6 0x26ba407c70d02ce 0x163c38089218842)) (q (w 0x1bf438882dd0d8e 0x18644d989cb0962 0x1914327862d0fca 0x1c24263816d02d6) (w 0x15242a7855906ee 0x7fc4f482390a86 0x1c242638181032e 0x1c4640786f506ee))))))))) (q (q (q (q (q (q (q (q (w 0x1c4249cc05d1401 0x60449c81b103f6 0x1c340b3868b0eda 0x1084185846883f7) (w 0xfcc1e384b10e02 0x18b43f286190d8e 0x191432786fd1002 0x1be42ac891f0c8e)) (q (w 0x2cc06e85430a9e 0x26fc11a804b009e 0x6c40fd8899033e 0x6040b6816b1272) (w 0x1c340b3868b0eda 0x1bd41bb8709098e 0x1b8c37589f5101e 0x59c4f7870482cf))) (q (q (w 0x5a20b5c3770e12 0x13140b586470f8e 0xddc38481670e0a 0x1b9c12386ea82cf) (w 0x1404294416782ce 0x5ae0ad89c282d3 0x11ba0b6c3490649 0x17f20fdc42106fa)) (q (w 0xabc242430b81fe 0x121615785f286ef 0x7a2157c2af0be9 0xd3416d41e986aa) (w 0xd3606e874685b7 0x27c21aac0030de5 0x133424845f3841e 0x17d60af87f88923)))) (q (q (q (w 0xe8a1b0c43b06c1 0x12f21d1c3a50656 0x260a1d2c4b90a7e 0x1841aa44b9876e) (w 0xd861c0836086ab 0x12f6190802b1339 0x9342e3850d0909 0x1ee42bb81d703ea)) (q (w 0x17b433489510ad2 0x180c30387d30c12 0x87c07980a10f7a 0x2860b383a9007a) (w 0x75c0fa824d0b8d 0x25442b487b90aee 0x180c30387d30cd2 0x165417280f907be))) (q (q (w 0x59c01e85b30b6a 0x75c126897a8a1b 0x19a44a885690f72 0x59c30186070fa6) (w 0x15a40eb85c68b6b 0x16bc332865709d2 0x90c126827d0c12 0x4e42f845fd82ce)) (q (w 0x25441148329018a 0x199433487d30c12 0xb8c15785fd0af6 0x16842da83db05be) (w 0x3e4078859b0b3e 0x14360b3850d007a 0x17ac1fd81390251 0x1ee42bb824d0a12))))) (q (q (q (q (w 0x1f4c33485b912a2 0x180c30386050b6a 0xf4050850d0f7a 0xb0415f86670752) (w 0xabc2d740a18576 0xb8c07982430b42 0xf6c1ee87b905ca 0x59c01e87cf0fca)) (q (w 0x15b405083c28253 0xb0409486570bee 0xaba050c3a9057e 0x75c29d85cb09ea) (w 0xb8c121824d04fa 0x1ee427485690ada 0x1f9432f83db07ba 0xf042fb88350f9e))) (q (q (w 0x2860b383a90142 0xb0a094c8690781 0x17415a413982ce 0x5bc2a780210cf2) (w 0xabe3d588648487 0x1882161c5371075 0x3a21fdc10501fe 0x1112274c00b0006)) (q (w 0xf7a222c5c50c1e 0x3944cc450d85c6 0xf022bdc3cd0a77 0x16d63e988010ba2) (w 0x59c2ca85b30189 0x165606c86b6818b 0x27422d9c0ff1321 0x5840ee45b981ba)))) (q (q (q (w 0xba1c5c38b0ba3 0x106c1e8402f83d2 0x7a619683390562 0x17c6219842d0f41) (w 0x17c436c842b0dc1 0x124c29b83dc8be3 0x37412181e88bfb 0xe240ee424382de)) (q (w 0x181e28a858e8c0b 0x1f0a307c4f50eed 0x19a607b843f04fe 0x19e621f827f11f5) (w 0x25da35bc1970361 0x1b1e3e387d309ea 0x273c1e7863d05b1 0x3744df82370a9e))) (q (q (w 0x12ae255885a85b3 0x6b606e81ad0249 0x16e40db89dd0485 0x492121c18104e2) (w 0x1cc25c46e38352 0x1b8c0c081b70486 0x68c092424381ba 0xb6406e81ad0486)) (q (w 0x1adc0e641ad8b72 0x7a419d805d0eda 0x5cc2a7822312de 0x9a413881ad0472) (w 0x16e406e82d904de 0x19bc0b086aa835b 0x5640ae866c83d3 0x13b445d41e983d2)))))) (q (q (q (q (q (w 0x19ea121c553097e 0xe241c787850422 0x24009865a85b3 0x14b22dcc683001e) (w 0x12e20f6c1ed03e6 0xfaa0f9c0d10e06 0xfaa336c04b009e 0x2342341c03f0086)) (q (w 0xbc2355c55705ee 0x1c6434745e38bc6 0x10d421d88248d6f 0x59c00046e782ce) (w 0x16860b385a08003 0x167a2cdc1670b35 0x59c2e4459f82ce 0x172e0b385ca8b93))) (q (q (w 0x16622e3c1670b8d 0x59c0dd459982ce 0x93e0b3824e8377 0x1fd2375c1671049) (w 0x59c40d46f382ce 0x1d4c262875482cf 0x1be626a89628deb 0x6522cfc59f0b91)) (q (w 0x14b20cac5c70b82 0x3c32945c18712 0x194e3d280130012 0x190a37ec5a10651) (w 0x1c0611a88fd0446 0x24c2382c8d50549 0x128c35047098712 0x1c362a684f309ea)))) (q (q (q (w 0x174a388c92d0d31 0x1a0c08e417182e2 0x1dc04a411d820a 0x12ca2e9c0630422) (w 0x121417281910a1e 0x1bac19485ef02ce 0x3ee00080fa8323 0x66c287c3010975)) (q (w 0x27c06247478aae 0x10a421185ee818b 0x1fd615d86fc8f87 0x1f7c1e080bf016e) (w 0x1fe617282df0752 0x203e16680db07a5 0x1a9a40dc2470eb1 0x2cc05e80eb023e))) (q (q (w 0x213a05ec91f11ee 0x1b8c11e48258492 0x92439586a701ba 0x13b40d589c690b7) (w 0x13c25a41ab89de 0x6ac24d8865896e 0x153c11183cf12ce 0x70c11e82370a86)) (q (w 0x219224dc4ef09da 0x216a432c4ef09da 0x1d6440d87430526 0x69e0d3872a90b7) (w 0x69c25f83011225 0x13b4278800b10ca 0x175a434c4ef0676 0x1dfc11b85510152))))) (q (q (q (q (w 0x216c43484ef09e2 0x2a640d87430526 0xcdc19880c91049 0x177c17848698676) (w 0x277c3c242f18bde 0x1a9c080891f09a6 0x2cc43485d70492 0x8dc3ac879f0522)) (q (w 0x2a42ab85530efe 0x1d0c14981cb038e 0x2a642d87931036 0x6ae0e181ab0311) (w 0x122c0d589b90479 0x18242da85ef090a 0x1dd427083a9086a 0xd8c3238003094e))) (q (q (w 0x156432287e50af2 0x219426088fb0aba 0x25cc18089d68357 0x23ec14884210356) (w 0xcc40e581c70ae6 0x130413b833b066e 0x66c39541ab90ca 0x13bc2768301097e)) (q (w 0x121607b88f68523 0x108436f82910f3e 0x6ac3da88ed0516 0x153c10d885b0f26) (w 0xa4c40d87430eb2 0x150c43284c1052e 0x23f41a941ab8152 0xcdc19888250437)))) (q (q (q (w 0x175c14987590676 0x1d0c05482230356 0x150c3bf40a99036 0x8f40bf872a8357) (w 0x205c395429181b2 0xd4e0e581c7098a 0x2cc06e891f0f25 0x157421580a08bbf)) (q (w 0x4940d481888143 0xabc26285df047a 0xcec19b83310386 0xa4c05487af0522) (w 0x8dc05685d68313 0x127a056c499023e 0x2b42ef84c106a6 0xa4427784eb0312))) (q (q (w 0x2a605487af0526 0x414091805d0e55 0x2a44b985b30bae 0xcec19b83310522) (w 0x206c3a140a98526 0x492054c0a9015b 0x1f6a0c4c1230146 0x9243ac41c38aba)) (q (w 0xcec0548291909e 0x1d0a054c331066e 0x13ac4ec42938496 0x1744361435389de) (w 0xcec19883370ca6 0x48c08285d68ba3 0x2f43cf46a78312 0x161c2c585550842))))))) (q (q (q (q (q (q (w 0x9c42ae87430f6a 0x13b4278841d0ada 0x96c3c9833b0662 0x13e437540bd853e) (w 0x1f6e06d81248eff 0xe3c324482580d2 0x16e410385910ca6 0xcc419d83370432)) (q (w 0x192639584f5098e 0xcc4329838f0ba1 0x1ad22e8c33b066e 0x23dc3c980dd0dc6) (w 0x174422986df01ee 0x10843e5879f0eb2 0x161c2c585430aaa 0xcdc10c85b90c92))) (q (q (w 0x131c39583310676 0x1d0c27884ed0152 0xcdc19882911036 0x3c442745d18676) (w 0x1e1416b83e101ba 0x127c25184db0056 0xcdc19881810472 0xb5e27784eb0676)) (q (w 0xb5c324c2470e85 0x1554210879f0eb2 0x1eac2c3858b0a86 0x194a16bc4f109da) (w 0xcec19883370ce6 0x4cc20f86488ce7 0x54c0ab808b0016 0xcec19b81cb038e)))) (q (q (q (w 0x175c0d586488117 0x150c04580fd0202 0x1084216858f0dbe 0xe3c27884ed0ce6) (w 0x16e416b85910ca6 0x22e198833b066e 0x136c03986970d4d 0x1b7c0ae81190f0a)) (q (w 0x15542c7842108be 0x1d62099c4ed09e2 0x1eac099879f0116 0x16e416b85910ca6) (w 0xa44198833b066e 0xb5c14c85910742 0xcc419d83370432 0x174405484c70e56))) (q (q (w 0x4ce2ae88b28117 0x11ea0d5c2e30619 0x1e9426d8353017a 0x13d41be838f0f56) (w 0x232c29587ff0842 0x19343e987e5113a 0x140c2ac86470c8a 0x22c3da84c70aba)) (q (w 0xcec19b82190b72 0x81c054872b0662 0x1ffc3658636817b 0x81c05e8785071a) (w 0xcec19b82190b72 0x1ed439585030662 0xac2eb40bd8116 0x6240918325009a))))) (q (q (q (q (w 0x136c039863d0646 0xdf41c687ab0f0a 0x227429587ff09ea 0xcdc2dc85590c9a) (w 0x1ed428183310676 0x1cac10c8207098e 0x242c14942d78116 0x13d41c687ab0f0a)) (q (w 0x193444e852b0ffe 0x140c27584c70ab2 0xa6416b884f0f6a 0x8642dc808b017a) (w 0xcdc19882070e56 0x154c2c3408b8676 0xa4e2d085e2817b 0xb5e0e5870f05b1))) (q (q (w 0xcec19b83310521 0x71c40b80ac8523 0x13bc275849f0396 0x1564260872b0f56) (w 0x3cc1ee42d9854e 0x163c2c8846286a7 0x19a43da85530b0e 0xcdc27684f10292)) (q (w 0x175a20fc3d50676 0x55a231c0c901b2 0x47a23dc04d0092 0x26c415980c901fa) (w 0x18ec2d982b28a57 0x161e148870f0206 0x1c3c2c3852b0605 0x47a19bc291066e)))) (q (q (q (w 0xcdc056452b8196 0x1f3c3f2841e866f 0x1e7c16c86450eb2 0x1b7c04587af0152) (w 0x107423c4337866e 0x18ec138829906e2 0x1c3c2d982b30436 0xcdc17b833b0662)) (q (w 0x206c3a1808b0f5e 0x32408d421b8522 0x128c0c382b301fe 0x14415c82bf0f56) (w 0x1e9416b8311061a 0x13ac38783bf0436 0x206c3a182dd09de 0xb6432785e90522))) (q (q (w 0xcdc17b878509a6 0x1ed210dc08b0f5e 0x96c14c884b017a 0x86c3c9834d0936) (w 0x13c440d874309a6 0x1e1414880a909da 0x22c3d7833705ee 0x108423d86de817b)) (q (w 0x1d643e788770fda 0xb7405482d90c8a 0x1ebc05e83010f3e 0x20843a140a98116) (w 0x13402182911036 0x2a60548793017a 0x2f625f81a70969 0x22c3d784ef09da)))))) (q (q (q (q (q (w 0x21cc3da41a78152 0x69c2a18553046e 0x1d0c32380dd0fa6 0x1ebc148881b05b2) (w 0x271411b41a78116 0x155c3da879f10e6 0x1f4c05e85430aa6 0xb643a186471002)) (q (w 0x1ebc27784ed1036 0x69c3c980a90116 0x2a602588de8117 0x2f607f80cb0241) (w 0x69e01580a50565 0x71c3d58817093d 0x71e27784eb0396 0x72e0ea81d70925))) (q (q (w 0x16120eac1030235 0x86e27684f10aaa 0xb5e17680f911b5 0xb660bc85bd0b8d) (w 0x18c2176c5430469 0x13c18243378b96 0x107e0e3872a86e3 0xc8223dc5070dd5)) (q (w 0x8fc0e1449380e6 0x13ae21584688937 0x35c08f44ed8712 0x15a444288808b0b) (w 0x40c31d87608b0f 0x16f602c81228b73 0xf12024c0490609 0x142429643c5857e)))) (q (q (q (w 0xe6e1cd84768ba3 0x44e47b8113123d 0x11de2b0825d0ad5 0x178e29681d30a51) (w 0x18c632387d30ff5 0xa422dac3a90b69 0x47c14845df8bbe 0x140c48c46378bbe)) (q (w 0x48c02e84628c77 0x175a324c291023e 0x3f408085d793a2 0x1d6447186df0c6e) (w 0x177c2ac86450fca 0x118c2eb46378522 0x118e32485b3020a 0x1a3c14886370f3e))) (q (q (w 0x160c23c45d7815a 0x8cc1de841d0aa2 0xcc427880c901ba 0x8ce14884ef0676) (w 0xea43e2837d0251 0x1eac3c9841d057e 0x18f42d1878503e6 0x49408780510d1e)) (q (w 0x9c41198499023e 0x164440982a3054a 0xa44045833b0662 0xf542eb87b50f4a) (w 0x164410d4129815a 0x175c3da81290f3e 0x133420f41298f4a 0x4a605681290982))))) (q (q (q (q (w 0x232c10dc531095d 0x6b43c942338a06 0x1d64120872b11ee 0x1ed421584650522) (w 0x3ac08f43318252 0x1d0c19888fa8677 0x4a43da842b1036 0x1fe421486628663)) (q (w 0x1b0c1ee83df0abe 0x9c4075856d0ae2 0xa2c14d811f04b6 0xf04045877509c2) (w 0x11940d687930752 0x279a045c1290522 0x6c04586df01ee 0x1e4c1d4891f0782))) (q (q (w 0x1f4c3e7872b035a 0x156432386451002 0x119414887430bbe 0x22e3ac83310252) (w 0xb5a094c0f90b35 0x91c04542d78326 0x36c090408b8eb2 0xa44231872a8663)) (q (w 0x22e056808b0f3e 0x166a148c1770361 0x13340e343bd8186 0x2b4395808b0982) (w 0xd8c1ac852c8117 0x71e01c80c4815b 0xd061a084f70a5d 0xa821afc35f1019)))) (q (q (q (w 0x5a42c742a1840e 0x15742da832882d3 0x1bf21b1c4350876 0x252a20ec2c105be) (w 0x56407d441f8ac6 0x27c01e846b017e 0xb8c2f58376813f 0x97c2b740fb85be)) (q (w 0x6c0e344638ac2 0x20043e783c107b6 0x156447b86470c8a 0x27a0e3c03d0752) (w 0x1f3c30c83db0072 0x156447b86450c9e 0x107204fc1c70752 0x59a0e3c2bb05ca))) (q (q (w 0x71c19483df01ea 0x3d605c83a90576 0x14ba20ec43d086e 0x138649b83290686) (w 0xa7a277c0f307bd 0xa12278c08b11a6 0x22c0e642858116 0xa0e0458282839b)) (q (w 0x9b22b1c08b10fd 0x22c42c426d8116 0x160e04588988adf 0x24aa2ebc08b11a9) (w 0x22c46145df8116 0x2604580088c6f 0x842324c08b118d 0x22c00742118116)))))))) (q (q (q (q (q (q (q (w 0x4e0458012801f 0x23aa334c08b11a5 0x22c4b846738116 0x1a9e045883c8d2f) (w 0x1db2361c08b104d 0x22c42846cb8116 0x1b8e04589e08dbf 0x174a37ec08b0e09)) (q (w 0x22c0b845d38116 0x5c610e85ae8117 0x13c415181f90b05 0x15840b841f98b22) (w 0x7e60fc858a82e3 0x195210ec2070535 0x23642b844f18012 0x1664133470591de))) (q (q (w 0xa7c13486ca84cf 0x1a7c14585910546 0x166634686a90d12 0x2cc382c7d30e09) (w 0x13d42ac891f0c8e 0x1cae124875a8e1f 0x91c34847438d52 0x17fc48f47598492)) (q (w 0x1c3c3ac876d8d26 0x1d1412586a88eb3 0x1e1612386928eeb 0x7e6334859103f1) (w 0x13d42ac87050c8d 0x1e4e12389408cd3 0xa943cfc26f0509 0xa1414f47a58546)))) (q (q (q (w 0x1e9410782130b06 0x15c411785aa8f4b 0x191c3e988ef0c4e 0x2cc31e84f50ab2) (w 0x1c3c347891f0916 0x2524384422f8eb2 0x193c30c82a903ba 0x4ec12745ab8ab2)) (q (w 0x15c4294895f03e2 0xaa449886630682 0x71c188413b8036 0x93e15480b5022a) (w 0x96c11c870d0ae1 0x189e35089bf0302 0x16ac233813b049e 0x108c214868f044e))) (q (q (w 0x101400d82b90166 0x191c3e988010752 0x193444e864f0bd2 0x8bc1d4883b0ab2) (w 0x1e8c4f186be849f 0x164435687a48e13 0x2cc2cc80bb0e12 0x7c42b082668d5b)) (q (w 0x16d42b8852912be 0x24c4331833f0682 0x2ec05a83df038e 0xae400d862701de) (w 0x1f3c44e83c112b6 0x191432688010fa6 0x1a3c1d485590c8e 0x10f421b80b3044e))))) (q (q (q (q (w 0x1b1205ac68f0d5a 0x1eb405d89bf04e2 0x8bc05a80b30d52 0x2d648f824f0d1e) (w 0x7ac2b083430efd 0x96c2eb856d0ae2 0x1a44123876c81df 0x93e10382a483e3)) (q (w 0x13c20f8c0b503e1 0xa1219fc013001e 0x13c614f82a50426 0x2d40f882490bfd) (w 0x14c18840b5923e 0x16ec0b381c702ca 0xf41a084e11262 0x14e05c80c10036))) (q (q (w 0x59e0b9816f0471 0x1fe430889290d81 0x1b7409d80fd0202 0x193444e87d3007a) (w 0xf7c32388010782 0x156432287cf01d6 0x13cc0b4413b8752 0x128c14a85430a92)) (q (w 0x6044df890f0472 0x119c08f87a50276 0xf0415c801b0b56 0x191c3268801113a) (w 0x10b421484230ab2 0x59c11384210752 0xae4338413b8166 0x211432383c10fa6)))) (q (q (q (w 0x26fc487825b0ab2 0xea409d87a30302 0x1084059816703f2 0x150c3eb89ea8277) (w 0x55412c80eb0202 0x1b2c43e812d02a6 0xa6c10782190426 0x19c32a41678516)) (q (w 0x47c092849901fa 0x7c605986cd02d3 0x81c0fcc7930535 0x17a43e9811100a6) (w 0x16ac326889d0c9e 0x191c40083c10036 0x59214ac3a90ab2 0xca437585bb0412))) (q (q (w 0x15c44af85610686 0x1f4c01e80530ada 0x193444e864f0bd2 0x20041e0801b0b56) (w 0x3041d485590c8e 0x7c4088829504b6 0xf0400d85ab08ce 0x108c2ac86471002)) (q (w 0x4ec1d4842d0852 0x59611780b50d1e 0x111440982070159 0x1cec2c8803d0d9a) (w 0x3bc3fc86b083e3 0x1cbc0f8843d0fda 0x22742b682bb07f2 0x20043e9889b0f9e)))))) (q (q (q (q (q (w 0x191c322864d04b6 0x18f42ac84f10e6a 0xf4374873b0b22 0x1b6c0b386be81df) (w 0xf7a0b3c4f10b22 0xd0c222835d0676 0xf042b6857107f2 0x191440087d30f9e)) (q (w 0x96c01e85590c8e 0x59e1d4842102ce 0x3d4331822d0ae1 0x20043e987cf0782) (w 0xea42ac86470c8a 0x59c21b843d0186 0x59407780c1007a 0x1a3c059822f0276))) (q (q (w 0x91c31f40f5816a 0x44003800d02cf 0x59407780f503e3 0x2d4347822f0276) (w 0x91c3ad40ef8166 0x6042f9858281eb 0x1b2c14382a28277 0x59634589bf0b06)) (q (w 0x14c36282070ac5 0x119c0b287450182 0x108c2f885930b56 0xf54232842d0852) (w 0x1c4c3d680b30222 0x227432785e90fa6 0x20041e0801b0c9a 0x2d434785590c8e)))) (q (q (q (w 0x14e1d480ef045e 0x26fc487825b0ce1 0x24a403d41658302 0x4b40a381430826) (w 0x7e410c82130d96 0xc4203dc6e10e26 0x166c1ac83df0066 0x13e42e38445038e)) (q (w 0x15c40f583f90ac2 0x1ec12d85d70ada 0x30405c841d0d8a 0x1e1c15d81650e8a) (w 0x6c02987a70c7a 0x1f3c2f483c10572 0x191432788010fa6 0x1eb438985590c8e))) (q (q (w 0x8bc1d480b301de 0xce05a868f007a 0x44003800d0c7d 0xce019891e80a7) (w 0xa6a03dc24b0f09 0x1cba05ac2830d96 0x1b2c15140ef8492 0x94c0ab4143850a)) (q (w 0x1d4a043c101010e 0x2cc38b866902ca 0xf0415c87d3123e 0xea42ac86471002) (w 0x59626b89ac828f 0xf7a0e3c38f0ced 0x120c24a41f985ca 0x1a1c0608690845f))))) (q (q (q (q (w 0xa3c30342539106 0x3e40fc42958aa6 0x7741c7866a81f3 0xb962c887a483f3) (w 0x5dc194c4f5092d 0x9ac13981428683 0x9ae2c8814389e2 0x1a4a1fcc2470ea1)) (q (w 0x9ac35944138496 0x1aa220ec6ed0e2e 0x44c04f44458492 0x104c019891f1356) (w 0x1f4c3348626813f 0x156405982b90c8e 0xea4348891f080a 0x27c12482470d1e))) (q (q (w 0x23dc07589ba813f 0x27e019809f0227 0x1cba24ac8c50d25 0x27c3a886ed05ca) (w 0x12142cc44978d1e 0x1a3c24b82490d22 0xcc089809f0066 0x12162af85ec8227)) (q (w 0x19c34085a30cb5 0xfe224bc05d00da 0x107204fc113013e 0x91c04f81130182) (w 0x1d0c04fc91f0226 0x107638c87868227 0xc4c31085a30ebd 0x144033805d071a)))) (q (q (q (w 0xc244e6811b0d0a 0x11cc32785e91372 0x1d1447b80eb083a 0x27c39681130066) (w 0xcc04f80f48067 0x26fc45987528067 0x1f4c059849504e2 0x1564323868f0aba)) (q (w 0x22cc350409f8066 0x157449380b3137e 0x9242ac86470fa6 0x27e019809f0d1e) (w 0x44e0aa804502a5 0x44a05ac12d0169 0xf0a05ac0b50506 0x191c40083a9013e))) (q (q (w 0x3bc348409f8ab2 0x196a04fc09f01df 0x404308861b0c1e 0x8640d4811b01fa) (w 0x5ec4df86e3040e 0x44e31e823d02fe 0x44c36e89b70da9 0x8f44df81770c7a)) (q (w 0x44e2ac86470f8e 0x1b9c0e1837702e1 0x7ac27a84f90de6 0x44c12d85830ad6) (w 0x19143f287d30752 0x156432385b50bd6 0xf421d84350aba 0x44e019843f028e))))))) (q (q (q (q (q (q (w 0x44c0b788730479 0xcc2ac86470fa6 0x6e2089c91f0166 0x60434584db0d96) (w 0x27c089868e828f 0x174080811a8227 0x182444080fa82e3 0x195400b85a1043e)) (q (w 0xf407580fd07be 0x1cbc07c880102e2 0xb041e040178752 0x19c32a809d0b36) (w 0x1cbc07c80170236 0x20040b8803d0752 0xd8c2da87cf0bde 0x15742ac86470c8a))) (q (q (w 0x1b3421d8435007a 0x1a3c31e8735087e 0x5e0898033013e 0xa7c15282130505) (w 0x3e636585de813b 0x23da00bc9b9002d 0x5e04f80170676 0x27e0cb805d0361)) (q (w 0x1fd200bc9b9002d 0x142c2bc40fb8582 0x65e31e874a8227 0x64210fc3a90809) (w 0x2cc2d78197091a 0x21c412b822904ba 0x16d4316884b123e 0x156432386450fa6)))) (q (q (q (w 0x10d400b83a90aba 0xcc10f82a90876 0x64634780170826 0x18cc05c80c30b3d) (w 0x7d442583c304ae 0x1f941ed880d0072 0x191440087d30f9e 0x156401e88f70c8e)) (q (w 0xcc1d4855d11f6 0x5a019c191002e 0x254200bc033048e 0x5c2ac86470fa6) (w 0xce0eb8266802f 0x552061c4211249 0x21f414641919192 0xbec25e4197839a))) (q (q (w 0x3f431f421f89b2 0x95e02e86208453 0x79e0f3834f09fd 0x27e2146c04d0245) (w 0xae250849f0056 0x12ba160c2c90bcd 0x1dfa0c7c507031e 0x2cc092433b89ee)) (q (w 0xdde07e865486c7 0x1952202c8310781 0x163a209c8e70312 0x241c015441d8a2e) (w 0xafc202443b937e 0x12362898302880b 0x12560ab88c90b1d 0x136c0c182cf0949))))) (q (q (q (q (w 0x60c167802f094b 0x8a60808228805f 0x138608080fd0c41 0x67a2b5c5e5113d) (w 0x135c0dc419f83ee 0x5b442141f78432 0x224a0b6c4a5059e 0xea42ae89ff0a3e)) (q (w 0x20043f2861508d2 0x10ac1d483c30bee 0x166e0b188dc8b33 0x16861e1880308d1) (w 0x14ba2d5c4db1211 0xc0c25f45af913a 0x3ee15480fa8607 0x12822dac38308d1))) (q (q (w 0x1d2a2ddc2cf030e 0x1b2c0db45e5848e 0x91c3aa45ed906e 0x181e26687a28bff) (w 0x182637b8073106d 0x596167818302c9 0x17b2307c2470ecd 0x185423446278116)) (q (w 0x189e03986268c67 0x8ce31687e50465 0x1eda331c4c7002d 0x18243724671848e) (w 0x24007861a8c13 0x131c3d446ad8026 0x10ee0c0843a8d7f 0x87a372c2490ea5)))) (q (q (q (w 0x141423d421f80c2 0x214101830288f7 0x155c37c42038112 0x4e615481388607) (w 0xa4a062c03d0189 0x9b40cb42938556 0xbe035802e832f 0x174a136c4d90c4d)) (q (w 0xaa449845d3800e 0x113e22785b88553 0x21a155c2ab05e1 0x138c19d40878016) (w 0xcee272847a85e3 0x2d20fec1fd0405 0xcd404340b5801a 0x80e2668668810f))) (q (q (w 0xa4e28485030525 0x11ee1cb83910011 0x54a19bc3370a21 0x4f40a7412f825e) (w 0x1184147841c827b 0x107606086b2829f 0x1ec22dcc2fb0565 0xf6a262c7ad098a)) (q (w 0x133435f44a98952 0x19a626686c08c4f 0x1cfa35fc4cd0e0d 0x89412c46ed898e) (w 0xdde080837684b3 0x215237bc4c70f01 0x229a37cc48709aa 0x1962384c4870306)))))) (q (q (q (q (q (w 0x4c15840cf819e 0xb54168833d001e 0x17662ec82c48cb3 0xf72386c0f11149) (w 0xd4a21ac435075e 0xdb400743538762 0x91c3a6470f868a 0x1d6627988d68e2f)) (q (w 0x1d7e07b80f10d11 0x1bda3b6c4d9061d 0x28c07346f789a6 0x1e0619e82b48eff) (w 0x11ac0b581590d0d 0xe161c2847082d7 0x1e1e34381610cd5 0xaaa3c9c98d0dd1))) (q (q (w 0x1eae1ed83dd0072 0x195230dc0630c35 0x136c19247af81b6 0x4a23dac2cb00e6) (w 0x139429440f381e6 0x64162412989c6 0x13ba162c311061a 0x15c2d880010762)) (q (w 0xb5c18683110032 0x812000c03d05c6 0xf5c25640578a2e 0x16e419042d78a6e) (w 0x1c2403986950596 0xec61248754861b 0xc321ebc4d30e95 0x1a8a186c6f902de)))) (q (q (q (w 0x145e12484ef898e 0x16c639f84cb0e69 0x1d422dcc8230d51 0x39432147c58492) (w 0x95e06582568f97 0x264a3ebc2190535 0xfa23f6c4cf057e 0xe2409447f5889a)) (q (w 0xcc603483308253 0x21ea3fcc3b307d1 0x724098480384c6 0x204e03d80ee8393) (w 0x205e0b981750aa1 0xfa20e4c0110391 0x44a40dc44b05e6 0x152c25f48218502))) (q (q (w 0xc1225fc55707d2 0x1fd2413c369001e 0x92432147f58aaa 0x136c34748318c7e) (w 0x20f60d8868e906f 0xc74030c0610d1d 0x6ae26481aa908b 0x132628982fd0ee1)) (q (w 0x213e39c80170b6d 0x214633a806f0e69 0x1a433780fd0cb5 0x3f430d465b80de) (w 0x126432d86d50cf6 0xf2a30dc125023e 0x3e232dc659081e 0x1a3c04e826f04d2))))) (q (q (q (q (w 0x150c2a783e881f3 0x19ee2af82f08cdf 0x19ea36ac9550ada 0xaf4375467b8ac2) (w 0x116c22a833e857b 0x216626b860c90ab 0x149e27a85270589 0x1a3a130c2610885)) (q (w 0x5cc35a444389b2 0x123c2b8485b82de 0x219642d86e8891f 0x182626084cb0c11) (w 0x15541ba837913f5 0x2e41de437982ae 0xef61b483048173 0x1842434c40f11c9))) (q (q (w 0x1c6430646119166 0x21ee12d864a90e7 0x192c1e1487f8786 0x1e4c059887e9103) (w 0x1ba40b781730472 0x1e4e2ac86471002 0x1ba435a86fb0c12 0x1a340b9816f03e2)) (q (w 0x1826218846882e7 0x11f235ac8f31019 0x22da43fc591089a 0x127c27f817502de) (w 0x16be27a85ae9107 0x5d40b781bf1105 0x18ca0dfc85902eb 0x173410646338fda)))) (q (q (w 0x1fb432341bb8376 0xe24319420d8ab2 0x18ce13c896c8b9b 0xaee15d84f70f7d) (w 0x1d664cd875912e9 0x18fa3dfc10b07e5 0xec25648598492 0x924029403b895e)) (q (w 0x220e20883d280a7 0x5d626081750d7d 0x1afe37d82270f26 0x1f4c47481bf0e0d) (w 0x5d412d85590c8e 0x156c0068011000e 0x1afc1d98557102e 0x37f)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,487341180580491557492088282619629269090320),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,6980034645),(19,108313439240333),(21,70126147164364328548991125),(23,1031434826929045637),(25,32947139568993738032529436),(29,7261909808262209505806627541467208),(30,67),(36,1035941177416278159),(41,1335321),(42,12101532526851584630801),(43,77076658808259823610937486),(48,13490004103),(60,554659404659050865896937603208),(61,1245237),(62,8154397711225463095432),(65,8781505959233355767953),(67,8191286701271551254663),(69,1040433780048076967),(73,3579091736498884837398),(75,10268868741),(78,1153024870042583199),(79,6494042136800291659911),(80,4685909891720541708343),(84,11208433799),(86,1657381843852976176),(87,572010482547023901),(90,67102319739095689299468423),(92,14647097636781151133702),(94,968391028141875336),(97,9408965512751395758175),(98,15717068780757343856017412),(103,8117526762517597233299),(118,7895918079571503816727),(119,12080840756),(121,14647106643980540108804),(122,17046683701),(124,140749636386975),(125,262470492295739760873408970758),(137,1720444884831682607),(140,53332622778400),(142,999917325045104775),(148,1657383493724545097),(151,8191340761509711290518),(153,25502408805),(154,981886983952621719),(156,30225949719762040749342724),(157,77379812776014699077902498),(158,57430950017113410491293838),(160,1153061706366836926),(161,1153061703682113693),(163,8449514108801221148808),(167,9408965512752537133215),(178,1040457421494231173),(179,80273342496821),(180,6641589062293907472436),(181,106391228194838840737456159),(182,8560320685028160897157),(184,761195758468890759),(185,10939588632),(186,1335401),(188,1315079681447600132),(196,10268860552),(197,1026919682631049348),(199,13208337187768711438383),(200,8818579617206003556506),(202,32038674285319895036256262),(203,77075699505508196780597405),(206,105014636109975),(207,126455716831366),(211,7342691439533838475398),(213,12101528030949210136644),(214,1008923426667438233),(221,3910970979345934680080),(223,1040449724107628707),(225,210015244574782),(227,79171347423286),(228,89620802142363),(229,13134550210374361653293),(230,102266259734690),(231,14021128834667986165805),(232,103366240968851),(234,968361341327933576),(236,69825297104956),(238,57181114859552),(240,118208171548820),(243,15906414781),(244,711654512695975969),(246,1657381842846081063),(248,1335349),(249,959376683940782227),(251,8523427179288220278920),(252,5608458773935159509016),(253,1585389678407458848),(254,609136323133382041685091147919),(256,77380661420849021262217422),(257,12147916901),(262,57181383336009),(264,102266460979345),(269,13208422760010325221414),(270,12752224305),(271,69823878752916079658573959),(276,716156463525953590),(279,13134550211474074664996),(281,15237582619218283315238),(289,631419243840446821342454792354),(295,17181409329),(297,810733705034899477),(298,1108009767241474203),(299,628937921492556288231935606910),(300,9224227824150619832467),(304,2150173131189928875084353894891550),(307,32038784983802034472189980),(309,1148541611380326557),(310,8523301087845039808665),(314,57180309454908),(321,105014904504479),(322,140200551743650),(326,109411675734151),(328,792726454290939941),(329,38387490274247046858850308),(330,9408965504507206557855),(334,140749300031549),(336,140750240579633),(339,3080293),(340,262473514794756239832910438404),(341,262474119257666047147497807878),(342,25233760329),(343,1026940575633997924),(344,887298196832829572),(345,896305396087570564),(346,950348591616016516),(347,124804368744580),(349,1711554781082394697),(350,3969676942344038108339192898724007469734281260),(352,1067479019258683581),(353,57181249118228),(354,6653432566578965862614287772098630),(363,108202919607636519708975187),(364,32038674276312695781498884),(365,125359158239381),(368,1612345298024783945),(370,1148541612185690274),(374,135802303979684),(375,1031445275377049801),(376,4021795574920528740398),(378,9408884439714182586569),(385,1071983720276877513),(386,1035941177416278150),(387,1031441426146295955),(389,1040449724912705683),(390,70126220964851972092272793),(391,8560226109437932544153),(404,1603338648727093284),(406,923326993851793540),(407,123160135106716),(408,959377231817392261),(409,932334193106534532),(411,311994441502579288907440308268),(412,986377388634980484),(413,33551491928950896100589612),(414,119860593524899),(415,981897982156111924),(416,1603372184033337412),(422,815235655193903188),(424,113260906135695),(425,1540282755446136851),(426,8523422693281852891271),(431,1720444882952773703),(432,1860056470931497033),(433,10268770325),(434,7933005284632488460420),(435,38387896264764402701156432),(440,1035941177416278183),(443,6641544022998964535348),(444,77077212323189069018554518),(450,1585320400316342304),(453,468427692459663377),(461,1013431976714641553),(465,123159329702032),(466,1071984270166769830),(472,15435874329),(478,1035942826683719814),(482,12544240880419607224340),(491,13422633014),(496,463922444504735766),(501,122060220711062),(504,1013428127551529110),(507,1531276106215890964),(508,15033172021),(509,9371914347487110922366),(514,32644834507279763442909257),(521,60755163970650914732163124),(524,6510157856),(526,702608274738290709),(527,1720444882952609823),(538,1540300897656692758),(541,70126147101307335890870441),(545,15638257865),(546,139648178307127),(551,8523409190178344132761),(558,968387732626989206),(561,208914457518109),(566,29319919496390568237596692),(569,3080265),(571,208914457518133),(573,1013429776953188485),(578,1878052727767580698),(580,15436906723),(582,77077839584549018143350918),(583,1711423388368994341),(584,6778798148),(585,8560194582591139291289),(586,631424986976103888759909769366),(587,6678482547141717557264),(588,10268868743),(589,1720444883556556839),(594,1062975419631083653),(596,103367253227169749989515346),(597,486445391383330852),(604,1026937826452086931),(606,70126110207819738898407560),(607,8781690632659889864870),(610,1144040764491153513),(612,9408884439714182652111),(616,1108007568822427798),(624,9371662145907978174590),(627,1040442026653720711),(628,954862087519248519),(629,1585336894333050960),(630,1585336894333050953),(631,126454038601752),(632,1153061704957239458),(637,140202431144134),(638,990910129817165981),(639,15906472108),(646,12618036865013211799574),(647,74357498236005668642668679),(648,13503584176538181550126),(651,126454038601783),(652,139654017630414),(653,131407076245678),(654,139654017433774),(659,6653432568090270711082964692287537),(661,117108257243283),(669,7859209291242790887558),(672,486442091439161376),(689,1153018272503029917),(691,9408947493956987871391),(693,15348145979623324852294),(695,1044961022799610052),(701,66498779337645340180627590),(705,103915996954786),(706,117108525703318),(707,4501491998275928735817),(709,1153061708313116862),(710,1720444882482872351),(714,99516071157893),(715,8191210140077953040531),(716,572010484829167636),(717,193520556253201),(718,9076843046387410083975),(719,262463237744553761983627837444),(720,3579091735399373602836),(721,1031423831812808851),(722,27985395813),(723,169880251236372),(724,3022952),(725,9408879935013365555335),(726,3547447),(727,1914087023015755824),(728,1035937877538447412),(729,118209647943827),(730,193520556818511),(731,689132662241525788),(732,9371617095063800545304),(733,8560320698774204096645),(734,84122707042439),(735,3350821),(736,13577299091390355546160),(737,14352044320389790793794),(738,14499618272979467206722),(739,1783483730447679532),(740,1819512527466643500),(741,1842030525603495980),(742,454916894987296841),(743,1026930671908069430),(744,13577375652582880043056),(745,6862968002277859770501),(746,229255154540580),(747,103915527094429),(748,14315123807345938309124),(749,3252549),(751,1153018273174143135),(752,3318087),(753,1657385142991847469),(754,13422362677),(755,15906472125),(756,3514697),(757,14942340130748496445506),(758,1044937379474096264),(759,14610298737421724516418),(760,1144031963700273247),(761,1153049059701104804),(762,3579051200253008257049),(764,3121529),(765,3449173),(766,7221384602531700378310817012285462),(767,15435874357),(768,31133418915280302805082134),(770,57181114802208),(771,125359358812256),(772,1585320400517718047),(773,959377233696596121),(774,92368775725188),(775,15301681205),(776,14020552397007642198138),(780,3514721),(781,689132111680225296),(782,193520556285969),(783,954843394345042004),(784,1143994578694602878),(785,963850593599782998),(787,15436906601),(788,3449189),(789,468429893160960036),(790,3383655),(792,25301041229),(793,1720444884026351671),(794,572016533284118608),(795,1153025970359517329),(796,8560329696077853819015),(797,108203546796935025296744486),(798,110512261243028),(799,80273342496822),(800,1035908187637710950),(801,684627416702812184),(804,1153061704957182097),(805,6980001852),(809,1008926177124515936),(810,810728206269186100),(812,1031444175731146949),(813,69219305189672520399831245),(816,3137893),(817,6912925781),(819,572004987136565279),(820,125354795409436),(822,122060220457095),(823,122060220711091),(824,15435898933),(825,1153021021282099345),(828,572014333119619103),(829,554002682785316910),(833,122060220211335),(837,125906632220841),(839,168),(842,1031441426146336915),(843,65894390187793823386845316),(851,8449622213886123122823),(853,1040455223679312073),(854,981897982156275784),(855,468427693399605279),(858,69826371190878),(859,13490135190),(865,855787295776981137),(867,1878058225996628004),(868,711649014467035166),(869,102266461036706),(872,468427693868965917),(873,689133764974657566),(874,114851974604914899124863005),(879,1013429776953188487),(881,846773498512949407),(882,15301640217),(883,2576128491667288936085707345477676),(885,262470492037476332793191841836),(886,126455917649972),(887,574473093641759578005508784260),(888,123709823778911),(889,2576128490155799620174094440783916),(890,126459138875446),(891,15436677225),(892,1040457422299799716),(894,1153018273308360861),(896,56826191981916165036359704),(897,1031423831812767891),(898,15385399790377429172325),(900,8560329707623531487365),(902,86867257270295),(903,1076480171736342663),(904,900803498022150168),(907,14227767349),(908,110512261243030),(909,3375208),(910,99512581005385),(911,1108003720128938134),(913,12544240880419002884121),(914,124826276897696021939372087),(915,1031445275242807497),(916,63778253305456582278062212),(917,17046683673),(921,8486403092793753395252),(929,17046896766),(931,8560329705974398263431),(932,1035926878865449012),(940,114860497680808464580567125),(942,1031441426750316677),(943,711652309847171095),(944,8523395679379461947524),(945,125356406022196),(947,15301681206),(948,1031427681311695017),(949,15302459497),(950,8523332621290513440921),(951,125357748199478),(952,9408911461862038323398),(953,7859263343234412232836),(954,139650057568382),(955,59378527240209),(956,140754602557615),(959,6641530511650326749316),(960,65894242622850078675615876),(962,10200981528),(963,5756068777312087449624),(975,1148522921024987298),(978,1153061704487477410),(981,56826647007791321735487001621160362056),(983,64381941411478205394632756),(986,8449568166842304110745),(987,15435898934),(988,210015244501054),(989,1720444882952577055),(990,1540282755446382614),(991,4990022472863264961729953019347078),(992,55531042054180),(993,119687567288493311217205314),(994,15033171993),(995,3416421),(996,33249445004552116728627268),(997,64381978300462753186365464),(998,1148536116574019782),(999,3383639),(1000,1720444883153903647),(1001,3416445),(1002,2891877),(1003,104466222489745),(1004,4686022487209387999264),(1005,117108257128581),(1006,1153061708313116883),(1007,186922815889428),(1008,1148539965200285846),(1009,1148536116573626521),(1010,3383679),(1011,3137917),(1012,572004985458843679),(1013,7822108621017824526366),(1014,229254953082953),(1015,959382182840926341),(1016,968391031363379333),(1017,3137913),(1018,1148541614467727558),(1019,25233776713),(1020,1108007568553976006),(1021,25502367821),(1022,140202833854684),(1023,1657385142924738608),(1024,3416405),(1025,4501442454829589069853),(1026,8707894651363880632489),(1027,3579091736498885148704),(1028,74357498236005668642955430),(1029,1040449725517078678),(1030,210015244632158),(1031,990909029500002437),(1032,115465033918161135642271766),(1033,1474712),(1034,1013427028241260745),(1036,999917328266420359),(1037,9076811512392852299977),(1038,8191210140077483270291),(1039,7379386762146062336052),(1040,1720444884831559711),(1041,9371635122109512581172),(1042,117111478493317),(1043,8486484173537817460935),(1044,117110606307475),(1045,707149264204226696),(1046,1148541610709139598),(1047,1044947826982305928),(1048,83572682702980),(1049,125354526973976),(1050,3514709),(1051,15638241481),(1052,3449209),(1053,57180309569556),(1054,96768164659336),(1055,1013428126947205270),(1056,4685936917166260994096),(1057,1067480668727222408),(1058,936859236700815495),(1059,1044934630963486856),(1060,99516339658888),(1061,8523677756),(1062,64685205987628932890542096),(1063,64684172866381859869065244),(1064,6641516992599805034512),(1065,86321931550853),(1066,9408843898519966613556),(1067,124825649627337670324174870),(1068,80273342496793),(1069,117110136397977),(1070,87421443178631),(1071,23690428476),(1072,549492486222348320),(1073,11990861078954968186946),(1074,117108928356404),(1075,12618144956902162473030),(1076,1153045213960839369),(1077,13134568226422340083780),(1078,572010484359159839),(1079,103366241001619),(1080,25502408812),(1081,7416280250847398510724),(1082,15301713974),(1083,1540282755446382662),(1084,193520556646432),(1085,12684427347),(1086,1148555905367113890),(1087,140202833797328),(1088,1531281053615357972),(1089,1013427027301343380),(1090,3121493),(1091,70126147164337935034785812),(1092,1711554781082255380),(1093,125356406054964),(1094,14094159245809590157422),(1095,12101532540045925859396),(1096,549485889286799380),(1098,1711554782625964052),(1099,114861087431616193937047612),(1101,229253879201852),(1102,3481969),(1103,12101519022650443767878),(1104,109960827248721),(1105,12752126013),(1107,8560320698775009263749),(1108,208915396993053),(1109,109957673001014),(1110,84122572750871),(1111,186926976639058),(1112,87421443252359),(1113,25502367845),(1114,1108007568553975958),(1116,118211795779732),(1118,14021128836867211173956),(1119,13208364209916567248966),(1120,12986944728737324982289),(1124,16040902799),(1125,1720444884832018526),(1126,3121509),(1127,9076811512392852299974),(1128,1108009218089869510),(1136,99517748945029),(1137,1720444882482815007),(1139,110511455936645),(1140,208915397386300),(1143,1878060425221546020),(1144,3088727),(1145,3137640),(1146,468426044132179990),(1148,75564874335441879278280861),(1149,69825968455742),(1150,103366240837765),(1151,103366240018453),(1152,103366241058837),(1153,13423149161),(1154,959382182505652377),(1155,124807187701924),(1158,9224480049372071608498),(1159,124806717800596),(1160,968391031027835033),(1162,1013430327111630998),(1163,1148541614467629206),(1164,108202919607636519171989542),(1165,120960574963845),(1166,13208337187768912715823),(1168,193529012559945),(1169,117658348609669),(1171,12684615784),(1175,959382179284066437),(1177,1585320400517308441),(1178,66498779337639292866560134),(1179,15053020599039849799746),(1181,968373436358566035),(1182,123323420585954960199925792),(1183,1585336894333083680),(1184,105011816611870),(1185,8117526774613701533830),(1186,1004420922859765790),(1187,1148536116574019785),(1188,193520556679200),(1190,1031441426750709908),(1191,208915732930620),(1192,3113067),(1193,25501859899),(1194,25501851677),(1195,9408965508355497582782),(1196,1720444884831576111),(1198,1040453574143418569),(1199,25501769773),(1200,13134568226422474448964),(1202,990910129817288852),(1204,990910129816895557),(1205,572014333790765087),(1209,981902380337037398),(1212,4501473983878291660877),(1214,12617996332616766644255),(1215,8560329699926614810760),(1216,8412674679794329354372),(1218,9076798001593164415123),(1219,572010485298724896),(1220,122408425186410819356295234),(1221,1008921229187940551),(1222,12617949347),(1223,138000857333908),(1226,99516809453716),(1227,9445687828371732676624),(1229,25502253147),(1230,70126110207819738898301060),(1231,1044949476249747589),(1232,959382182505652371),(1233,7674750867053080666247),(1235,631423777164660349730556444710),(1236,2891880),(1237,57181114974240),(1239,193520556818505),(1240,110513066549381),(1242,3579060208550902226973),(1246,8707908163812835532964),(1247,1031427680908943508),(1248,1013430876867518665),(1249,1585320400987095071),(1250,186926976655445),(1252,905316444102901908),(1255,117112082899092),(1256,92919001415813),(1257,1013427027905642644),(1258,1108007568553951367),(1261,210015244574814),(1262,8560081976655523029127),(1263,110511187476615),(1266,1013428127148531847),(1270,1031442526463664276),(1273,15637405756),(1275,118207768756359),(1278,70126147164337936847028309),(1279,1720444884026662999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720462,get4 s2720462 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720462 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fc320805302e5 0x14e0068011000e 0x44003885b1061 0x5d400b861f001a) (w 0x5d60068011000e 0x5d431180531319 0x14e0068011000e 0x13f20bac64b1075)) (q (w 0x7c432a41bf8822 0x34008800700a6 0x360b38654800f 0xc72029c103107d) (w 0x18fa0f8c3e903f6 0x7ee1ea86d304fe 0x11a4309823f0465 0x1ab2119c4c70712))) (q (q (w 0x14c329823310e6 0x18fc320827f0d92 0xad415983ef0aae 0x1c19683390666) (w 0x7ec1f5842103f6 0xf02029c0070566 0x17841a1803b0a6e 0x1ffc0e985c90de6)) (q (w 0x131c13e82790a52 0x7fc28e41fb8a06 0x20c2119c4bb096a 0x27cc119405380a6) (w 0x1f940e186410aae 0xacc15b856d0cae 0x14c2b980070666 0xaba119c25b0aba)))) (q (q (q (w 0xd0e26084cd0ade 0x1f4c17681810c21 0x19040e186650d1e 0xad415983e90aae) (w 0x15741198053000e 0x128c0c0868e8467 0x15a445984f3055e 0x10843dc86650fa6)) (q (w 0xac419c82b70466 0x14c003832d0666 0x194a006c00d0aba 0x34310844d1242) (w 0x1c19c8333065a 0x7c40ac801480a7 0x14c35680731092 0xac40b386550c1a))) (q (q (w 0x1b242aa82b50566 0x1884226865308be 0xcb419c8333001a 0x124c3564015800e) (w 0x156426084d30c1a 0xac400a86171072 0xce419683330566 0xad415983e9000e)) (q (w 0x343108555000e 0xa2c3eb400d9062 0x187c4828830802b 0xac415b8343002e) (w 0xce40068973056a 0x1954003832d0666 0x57c0ee400d82ce 0xe243f6856a80a7))))) (q (q (q (q (w 0x7c60c6863a82cf 0x8ce1c4842308d1 0x2752157c44b13a9 0x14cc1ef432d888e) (w 0x14cc29884048673 0x101606d83ce8687 0x275407f875d056d 0xade2a5853f07da)) (q (w 0x124e32387d30265 0x188a27ec3430ad1 0x188a29bc0c901b2 0x188a2b5c06300b2) (w 0x22422f0c05d00ce 0x169c11885350a72 0x26c1b780948463 0x115e22b84d08a73))) (q (q (w 0x13840918257023d 0x36c010812484af 0x604396402184ae 0x3d441142578e8a) (w 0x1aa4125825689c3 0x1024207882684af 0x95a2d3c47908fa 0xfec08f44e189c2)) (q (w 0x13841d983cf005a 0x2212bc2570f2a 0x233a270c415081a 0x111217ec55705fa) (w 0xecc4c0875b1392 0xfec3a1460d805a 0x1836016860d07f7 0x188429d80cb0ee9)))) (q (q (q (w 0x1c4c2ab83ef0602 0x1836306802d0766 0x1ec426284830c55 0xae43d681770c1a) (w 0xfec3ca82570e5a 0x24443a24257805a 0x1d6c12482470d52 0x268212bc79504ae)) (q (w 0x13e42b843fb876e 0xa44e844c584ca 0x126425c810e8053 0x16e43058181023e) (w 0x843ad82470e8a 0x1cac35482570f2a 0x111c26840218e5a 0x1016166840484af))) (q (q (w 0x210a25cc0d71105 0xb3c2528325072e 0xedc06883cc8b73 0x4ee09d843a8c17) (w 0x4941e680230ee5 0x12e620884b90932 0xcae19583350835 0x22306c42b130d)) (q (w 0xcfa308c69705e6 0xff61fe836b068e 0xcfa168c2d113a5 0x1a3a1ccc399072a) (w 0xd0c2c3461f80ce 0x1eec3f388b28687 0x19840e145878aba 0x18ae02e87148c43)))))) (q (q (q (q (q (w 0x18ee08280ff0ca9 0x1b32320c00301cd 0x16dc06d815906ee 0x130c4b046538e6e) (w 0x11a234bc4f50cc3 0x19ec2b646ad90be 0x96c2eb81eb0ae2 0x1b263bc86fc8d7f)) (q (w 0x99e13c827d04cd 0x1cd213cc65b067d 0x21543f0427d89a6 0x141bb811e8cb7) (w 0x1600b87370196 0x312383c06d0e29 0xf6c3de801b0072 0x20043e783c30782))) (q (q (w 0x10ac23486150c26 0xcd41ce40c58752 0x1bb2389c347082e 0x1b3408187131016) (w 0xdf4062886d0e72 0x1cbc08881370e76 0xd1c20b83ff01de 0x962389c737065e)) (q (w 0x9b4142800d0bae 0x6dc0be81830332 0x16ac03882190372 0xe8438a86ed0ec6) (w 0x3bc3898745073a 0xcbc19a84010806 0x13041a386e9082e 0x1c4e074863c84b3)))) (q (q (q (w 0x3bc03985b90312 0xcfc38a87630816 0x13041a3827d0722 0x1aac19f425984b2) (w 0x121c2b7472d8722 0xd1c26087630596 0x966376825904fa 0x55c2a387ef06ed)) (q (w 0x1d142a9828b0b1e 0x186406b84690856 0x58c366864f0d22 0x19d40ee86af0ab2) (w 0xe441c9873b0836 0xdf419f836d06de 0x257439c8259068e 0x2534445475d87fa))) (q (q (w 0x54c28086530a52 0x1d142a9828b0b1e 0x186444e84690856 0x1b34327864d0d22) (w 0x774357855902be 0x1004201873b0d62 0x1d741da8409081a 0xdf41df895d0e72)) (q (w 0x1cf23aec25907fa 0xffc1f444a5894a 0x105c2ab83fd05ee 0x1cdc00b87390e5a) (w 0x1d761a382590eba 0x7da3b9c4d70d1d 0x1cf438a80630052 0x156432785e9113e))))) (q (q (q (q (w 0x13441f4863b05ba 0x1cdc00b87390aae 0xcfc1cf840907fe 0x9641a383fd06fa) (w 0x7de077875d0e6a 0x1584104820b0579 0x22cc29785310abe 0x191c3e987c709ea)) (q (w 0xcca105c64d113a 0x1b3439b80050e12 0x1d1439c88e3002e 0x12d43b8819b0aae) (w 0x121c26b872f074a 0x19143f2820b0e7a 0xdf437487410e62 0x19d41b4836d06ae))) (q (q (w 0x7dc38a8559072a 0x3bc3ae873504b2 0x4fc1bb8150800b 0x84404a415180ea) (w 0x154c2b3815103ef 0x1abc27686cd0e8a 0x1cec39a837d0dd2 0xe8c383836f06da)) (q (w 0x156432786190656 0xd1c3ae8005073a 0x54612c83fd01de 0x54439c85570ff1) (w 0xe744c58335082e 0x1d741a383fd000a 0x18ec18b83ea800b 0x27b415b80db0ade)))) (q (q (q (w 0x5461a383fd0596 0x196c108c7db0c75 0x1cf427a86350e8a 0xdf41d0806f02a2) (w 0x1439f8259068e 0x2012037c3350766 0x13d439e868f059e 0x1d1429f863509e6)) (q (w 0x245427d83e90c76 0x129438a41518e7e 0x1d1431a84f309ea 0x1cfc1f3863b0402) (w 0x13cc24e888a856f 0x156432387d310e2 0x196c26887450a7e 0x1bc473832e857b))) (q (q (w 0xc5c1ff82bd0c76 0xd1c3748611062a 0xada037c25907fa 0xffc15e806f08ea) (w 0x184418a83170802 0xff41be86e906d2 0x1be0028259068e 0xe4419f83ff02a1)) (q (w 0xff4037834706fa 0xcfa0a8c259000a 0x1d1433a84fb0726 0x1cec0ee886d02ba) (w 0x40c39786cd02a2 0xff41be806f07d6 0x7ea037c259068e 0x163a0a8c1c3085e))))))) (q (q (q (q (q (q (w 0x6462aa828b0322 0x6443a281510e5d 0x1004201840d0e6e 0x1b341c9833f07ea) (w 0x57c0ad86750d62 0x1cc40ee84690b36 0xd1c1fe837d0e82 0x1bc348830907aa)) (q (w 0x1f9431686471002 0x227432786190c8a 0x1cfc12c85590c9a 0x93c2964151800a) (w 0x96c2b484f70676 0x13141e188810a66 0x1cdc358825312aa 0xcfc1fa84090816))) (q (q (w 0x54439d84750722 0x193440087d3113a 0xdf439885590c8e 0x1439f8259068e) (w 0x13a408e406f80de 0x47412982c2823b 0x47616e83bd095a 0x1d14425829d0385)) (q (w 0x14b4103811d09f6 0xaec4aa84c50676 0x102420587370d62 0xff41be873107ea) (w 0x191c3e9880104b2 0x227432287e50c5a 0x1bc39a84730c9a 0x47623a80050e7e)))) (q (q (q (w 0xa820a8c7dd0f99 0x70c12d852d04ee 0x5443a2884b0e92 0x47419f882706da) (w 0xd1c1fe837d08ea 0x227432287e504b2 0x1bc39a84730c9a 0x99a08ec0050e7e)) (q (w 0x18d40e1872f03ae 0xecc3e687451096 0xcd41958417026e 0x1d0408e839d1316) (w 0x1f9412c834706fa 0x1bc39a84730c8a 0x7da037c0050e7e 0x58c0868675007e))) (q (q (w 0xe8a086c6e90222 0x1a441bb86c311ce 0x1b3439d86e9021a 0x554055812d027e) (w 0x1b3435f828b02ae 0x774357835706de 0x1044206873b067e 0xff41be86e90e62)) (q (w 0x1ce400b8737068e 0x156432387d300de 0x21ec27840ab84b2 0x1b3407b87150a1a) (w 0xe440a087350516 0x1ba423a8409067e 0x1ce400b8737068e 0x156432287cf00de))))) (q (q (q (q (w 0x436002873f04b2 0x54c1bb86530fdd 0xe7436686910516 0x1abc124840307fe) (w 0x1cec20d832b03ba 0xdf4055872f021a 0x5c39b834707fa 0x2ae12c806f0e72)) (q (w 0x13dc29682090dcd 0x1d244aa86751196 0x104420486b10732 0x21c40eb84eb0e76) (w 0x1f4c3f28619113a 0x191c322864f0c9a 0x1d142ae884b0ab2 0x1ce400b87370156))) (q (q (w 0x964002873f00de 0x161be87410e62 0x1be1b6836902a1 0xaa2055c7b50d1d) (w 0xc0c3a4410d8036 0x40c091411d8a02 0x1c6038868e825b 0x121c26a81ff0975)) (q (w 0x146428e855705ee 0x5063f9857c827f 0x1952034c0690e51 0xdfc23441518196) (w 0xe3c4204155885e 0x1b3413b86750866 0xa7c3a282070432 0x175c0a186fd013a)))) (q (q (q (w 0x199c36641918dd2 0x7de376855883af 0x130413b896b0d99 0x83c2f682a30ac6) (w 0x50c0c88745038a 0x646054805d0dd2 0x15e040805700f1 0x15c33a815d03b9)) (q (w 0xe2423285930512 0x10cc0a040578e6a 0x1ac2040c5590e92 0x4f4371405780ae) (w 0xddc0b88287010a 0x130426d80570d9a 0x83c04f85ed0316 0xc37481bd038a))) (q (q (w 0x1cfc0c880a900ba 0x117c2c940578d62 0x84c0b880b5109e 0x1ba435885d70536) (w 0x2d62db8124810b 0x214366815d0c09 0x119414d82190cea 0x15c2eb873f0322)) (q (w 0x16c439a86b10dd2 0x1d1404086cc80af 0x6c40be82850506 0x17402b8277052e) (w 0x1ba439f81910152 0x6da02bc5b10d62 0x15c26e80818dde 0x15e054805d0006)))))) (q (q (q (q (q (w 0x1c62042c5b70c79 0x21400b8739020a 0x31202bc0570dda 0x19d43a28739071e) (w 0x86424385ab0e8e 0x444273835509aa 0x135c3a340c580ae 0x134c106413d890e)) (q (w 0x1ce409e873d0e6a 0x31439a84d3002e 0x15e02e80b500ae 0x48c092863b109d) (w 0x1cbc1bb81d6816b 0x1cd439c8719010a 0x1d143b184d3027a 0x1cec05a86e904d6))) (q (q (w 0xc02e86b100ae 0x17400180b50dda 0x1cd4186871280af 0x130404086ed09a6) (w 0x2a402e80030016 0x1cd2042c057026e 0x5c1c58737061a 0x86409e86750e72)) (q (w 0x17400181b70102 0x23ba040c0570152 0x13d410c86470522 0x1cd41c586750ab2) (w 0x20426b84d90e7a 0x21402b80a900ba 0xe24000872e8103 0x1f3c02b81110716)))) (q (q (q (w 0x193c2f486450c5a 0x20439f80850ab2 0x270c36640818e72 0x18f409183770ca6) (w 0x193c30c80810e6a 0xc39c80170ab2 0xaaa040c08500ba 0x157c21e86eb031e)) (q (w 0xf741ef84f70a62 0x131432585710ada 0x1f3c32387d312aa 0x96c2ac86450c5a) (w 0x19e43a2859109e2 0xc437487410e62 0xddc36680eb0e72 0x20439d81230e5e))) (q (q (w 0xc042805713ee 0x1423c405780ba 0x9e439e400588fa 0xf7429983a711d2) (w 0x191c32287d30f9e 0x1084224845108e6 0x1644278825b000a 0x1cbc02b86790e8a)) (q (w 0x48c07583770d9a 0x20400b873b0e6e 0x1ba404289f70e72 0xe9202bc05d0006) (w 0x14ac32a40818a3a 0x2d606d892e810b 0x18ea042c3b3010a 0x21631580850c3e))))) (q (q (q (q (w 0x316406851f08d1 0x84209ec06d0d1d 0x16440024141810a 0xb620bec44d000b) (w 0x15c32a41918396 0x2f4090871501b6 0xcfa042c141010a 0x2140774121881e)) (q (w 0x72e24985588283 0x101a0ebc00b0c81 0x8020d3c3cb034e 0xb544b241fb8aca) (w 0x48620481208403 0x5604e80150b25 0x225a106c55d1005 0xf12108c7c70fa6))) (q (q (w 0x200415f84f510d6 0x229c158424f8f8e 0x61c00642538942 0x37c006425384a6) (w 0x10b436840cd819a 0x1cdc00b873881bf 0x32c06d833284b3 0x9e62d7864c84cf)) (q (w 0xca143c0d10f95 0x88c0064033849a 0x93611e8187046e 0x2032148c0070509) (w 0x1c220fac7b903ea 0x374143429789ae 0x7060e085d2850f 0xcb214ec4db0619)))) (q (q (q (w 0x116c03742a18772 0xaa6230837880df 0xca155c3970e59 0x10b40b5403389c6) (w 0xade03585b882d7 0x3215ec5250a4d 0x5a0b2c5ab02ca 0x22c277430d9066)) (q (w 0x1c0218ac68b04de 0x6cc0dc83150082 0xc3434581810d96 0x1a3c00b84c10d1a) (w 0x23f40538858861b 0x1eda053c23d046a 0x104053826f0116 0x1a2c36581b30372))) (q (q (w 0x1a3c0c082490982 0x5a020c017000e 0xc3402082490ece 0x183c3b140419026) (w 0x87c25e82b31362 0x1cc31e86270312 0x1dac34784c1000e 0x1d2c2658754814f)) (q (w 0xc3612383d68567 0x66437b431584fa 0x10ec36585830366 0x1c18a81810d16) (w 0xc56053868f0982 0x1edc0e283910101 0x13412385ed061e 0x3413580570152)))))))) (q (q (q (q (q (q (q (w 0xadc0a3818901d2 0xc54039863d0d6e 0x1a3c0208007014e 0x10600b84c1077e) (w 0x2062f581130b91 0xf041e189510219 0x2a6254880c814f 0x21c2074c0090019)) (q (w 0x9243a5410d85e2 0x9ae06c89d0838b 0xade26a82cf0941 0x155c24384d51011) (w 0x155422689d4861f 0xcb61d886a2862f 0x2032197c35d06bd 0x1c9a19dc35b06b2))) (q (q (w 0x6ca1aac3b50812 0xd5e0c0868b0d96 0x23821acc0b31159 0x3ea05ac0b50a9e) (w 0xf1c1e183ab075a 0xd7608289de86b7 0x8e412d81770955 0x15621afc4f5046e)) (q (w 0xd6c4008647062a 0x1bc42c343158612 0x1c840a3879905b6 0xc743d0837d0dfe) (w 0x48c369804d0e9e 0x1df402f837d0f2e 0xb6e06480d90c46 0xde623584231279)))) (q (q (q (w 0x16d21c9c0d70249 0x15b42b8867b0862 0x191c32787d30c32 0xe3c0ae8470872b) (w 0x11a4061852c8733 0x193444e864f0c32 0x21441ae84128187 0x56c0ac86910d62)) (q (w 0x157c3d543a18e6a 0xe1c1c185690a66 0x1f4c3a0852f0712 0x227432287cf0c8e) (w 0x1439d43b98c9a 0xef615c8328800b 0x163a169c2d307a5 0x15b21e2c51b10fa))) (q (q (w 0xce2ae88710066 0x11ba1eec3891265 0x1fcc0fb43df86fe 0x14321f3c74913fe) (w 0x5421fec7f711e2 0x19521ffc9c90662 0x60c26f44019056 0x276a201c49d0946)) (q (w 0x14cc053440b8842 0x1442053c99b0ad2 0x176c31782c505c6 0x10a421187c30bd6) (w 0x6e401483768823 0x1b3407780730246 0x1cbc38a87e50fa2 0x13d41dc40298e76))))) (q (q (q (q (w 0xa74103873d0ec6 0x10ac32280ef0052 0x1cec1f384d9094e 0xa638a81410e72) (w 0x1564409829d0ec5 0x50439c83e70052 0x13aa014c73b0e2a 0x195c30988710a46)) (q (w 0x1cec0148737002e 0x1cbc1d4842b0e4a 0x1cec01487370aba 0xe860ae83a08053) (w 0x1b3413f84330fb2 0x1cbc4098073025a 0x1cec2ae83090e2a 0x1cf2014c0290e72))) (q (q (w 0x27208ec133023a 0x15cc425859304b6 0xe2423484330d9a 0x193c30c87150dd2) (w 0x1cec01487350ab2 0x16d2014c02904fa 0x1cec214873b0c26 0xbac00d8138813b)) (q (w 0xea443b83c30782 0x11cc13e829d0e6e 0x20e439e855903ee 0x185430b87d51002) (w 0xd4c193871508d2 0x10a4397809d0f9e 0x276409873b0706 0x46c09cc0cb0f5d)))) (q (q (q (w 0x11a41ec831100a2 0x1cd413e838904b2 0x3ac30c85e907aa 0x46c4e2873685d7) (w 0xbac039832787fe 0x3bc02b873b01d6 0x191c400864f0e2a 0x1cc02b832685d7)) (q (w 0xba193c0ef0e2a 0xea41e187630166 0xf5438a873704b2 0xbc06d863c805f) (w 0x3bc38a832706ee 0xddc2cb8654805f 0x141c3fd841081b7 0x1cfc39988570672))) (q (q (w 0x1cf435880db052e 0x1cc43a0820b02c2 0x1c540778057013a 0x5c12c82eb0612) (w 0x191c3e984d303ba 0x10842f486450f9e 0x11a421686cd0516 0xf54239864f0c32)) (q (w 0xa43a2873b0712 0x7b40f7824481b7 0x14d42ad867b0186 0x96c2a9856d0ae2) (w 0x19d400080150e7e 0x10b4366828b01b6 0x17a430c889d08d2 0x16b43e987cf0c5a)))))) (q (q (q (q (q (w 0x1914327864d05d6 0x11cc26986510c8e 0x1cbc39886e90712 0x27439d80290e8a) (w 0x36e07787150222 0xddc32a881d0235 0x15643b1816d03df 0xa2c01788010c8e)) (q (w 0x1d14210842d0d9a 0x1cc02b873b0052 0x36c39a84d901de 0x96c00a416d8e2a) (w 0xe3c29186750ae2 0x191c32f84690ab2 0xbc40088350c2a 0x1cd438a873b0dd2))) (q (q (w 0x148c053420b81b6 0x1f4c3098469070e 0x25f430187cf1002 0x1d8c266829d0e6e) (w 0x27439d87150e5e 0x1b3406d873501de 0x1cf204ec16d0416 0xa7432385330b4a)) (q (w 0x27412c855911ea 0x5b410586cd01ee 0x3bc1ea87150e5e 0x43a04ec0db0e6a) (w 0xffc400802f0312 0x1bb40fb82590c8e 0x36c39a8073013a 0x1c541ea80ef00ae)))) (q (q (q (w 0x1ce41d0873a805f 0x22bc4e4409d805e 0x1b343f18103074e 0x200430c846b013a) (w 0x1d1438a86470c9e 0x1cdc39d83090052 0x29e0178739010a 0xc8432a82cf0ec5)) (q (w 0x15c0fb82f70616 0x1cc05385590982 0x29e01787390e2a 0x26bc39a40db84fa) (w 0x15643278619014e 0x29e409873b01b6 0x49404d80250ca9 0x19d442882190312))) (q (q (w 0x1cec1be8389071e 0x9638a80ef00ae 0x1bb43b1830b02c9 0xa43a2871504fa) (w 0x36e077802f0e72 0x1cec06d802503b9 0x27409686cc804b 0x1ce438a830900e6)) (q (w 0x27601280ef005e 0x3de081828b0551 0x14e403a863b0801 0x56433a86b10432) (w 0x1d1407b86cd0732 0x156432786190052 0x1ce439d802501b6 0x1c540778057005e))))) (q (q (q (q (w 0xa24451839480eb 0x86403c808d03d6 0xe640ac86750d62 0x193c30c87310d9a) (w 0x27439d80db0ab2 0x1d14077802500ae 0x1d603a87150052 0x96c0b080150ce9)) (q (w 0x2cc06981750d62 0x40c145811b03de 0x21439b842100ea 0x29c39d802f0e72) (w 0x3bc012805701b6 0x1ba438a80290e8a 0x195416e8984802b 0x14403383110c76))) (q (q (w 0x27439a8057002a 0x36c2ac864f0bd2 0xa43a285550e2a 0xbc39c80ef0842) (w 0x1cec053802508ce 0x20940a8863c802b 0x96409868f00ae 0x204c34780570271)) (q (w 0x204c0b4868e8053 0xbc33c86cc805f 0x1cdc012827d0052 0x5439787390082) (w 0x47c4e8863a804b 0x44a017c8130d1e 0xeac19786eb0de6 0x17a41e182bb0622)))) (q (q (q (w 0x99440087d30fca 0x1914327838d04be 0x156433a81750c8e 0x9f4028806d0d62) (w 0x1adc09180c70e6a 0x1cc43a0863b0caa 0x50439b868f00ae 0x2cc39788130aba)) (q (w 0x20202bc025005e 0x20043e987e50576 0x97c13284410872 0x212c47d86470c8a) (w 0x1d0439a827d08e6 0x1cbc13f855d0e62 0x1f9408e857880db 0x1d632386450fa6))) (q (q (w 0x7dc15582f70ed9 0x1ac42ae806d00ea 0x50439b802f01a6 0x19c09686cd04fe) (w 0x204c00a868f00ae 0xf4a012c72f004a 0xa4090847f068a 0x1ce419f80410e6e)) (q (w 0x140be844908a2 0x119401287450b22 0xcd40fd4005802a 0x14b40e981ba802b) (w 0x2dc2cf40258a52 0xbe1ba80488053 0x188a024c33d0c21 0x22c4369811f0192))))))) (q (q (q (q (q (q (w 0x1a7433f86d90b2a 0x11ac0af816102b2 0x15e3cb86bd0c32 0xd2c1ce836b010d) (w 0x1fc02c8099012a 0x17c36f832280b3 0x1df41fa82fb09aa 0x140c18a82f10f36)) (q (w 0x1d943ce85090a16 0xb6a033c0310f12 0x1f2036c67f071a 0x1df4091839b008a) (w 0xdf403683150ad6 0x15dc2968421015a 0x1e74249879900ce 0x36431180310166))) (q (q (w 0x11942ae85730192 0x227432287e5040e 0x191c3e988710c9a 0x255406e87890ab2) (w 0x1af42ac86470fa6 0x96c446406d81aa 0x1e64438856d00ce 0x157432384930fa6)) (q (w 0x19c3e9895480cf 0x2cc03685590c8e 0x37406480d90c46 0xd5a033c0d50d7a) (w 0x1c843cd87990336 0x1bfc26084c7099a 0x1b4479806680db 0x19e06480d90c46)))) (q (q (q (w 0x12036c5830009 0xabc00740758d16 0x15942c440798542 0x1fe11288f880fb) (w 0x2172040c0cb0019 0x3f4006408580be 0x27622a8014810f 0x32053c35d0019)) (q (w 0x1cc0a340ad8932 0x1e840208794816f 0x3be131817481b7 0x3de13d82810dd5) (w 0x1f9430c80c510e1 0x191c322864f0fa6 0x7c19940c58ab2 0x3f60c1868e803f))) (q (q (w 0x4ba089c36d0739 0x221427e411d88b2 0x13d426783428243 0x10841d383e8825f) (w 0x59c2e6812f05ba 0x44e1a58112825f 0x48627a81210e45 0x27fc3de80390525)) (q (w 0x83201cc42b10ce 0x1f4c45e413982c2 0x26520a0c4f50f8e 0xb4a0a3c00501c6) (w 0x15c20a8c00909c2 0x1c3c191416584c6 0xe20b3c321074a 0x17ec1a983c10036))))) (q (q (q (q (w 0x195c32e87cf0fca 0x28421585990752 0x28646681328073 0x842099c1050019) (w 0x1d820b4c4f5057e 0x3fc3b041338266 0x40c22e41338266 0x19243cf863682db)) (q (w 0x84424786c682fb 0x18e20c1c7d309ea 0x8dc00241bb8b3a 0x7be27a870483a7) (w 0x3b20fbc47b133d 0x243c040ed81e2 0xfc02581668013 0x4c00780e881e3))) (q (q (w 0xca412d88fe81d3 0xafc3e38169049e 0x3c0044167899e 0x48626781208013) (w 0xac20b4c4fb01d1 0xf2c48d8407014a 0x7ee1cb80e8814b 0x253a105c5c30bb1)) (q (w 0x1f22106c9db0fce 0x21d426185030906 0x2a2108c7550ea6 0x1982054c7cf0fca) (w 0xdf43e383250572 0x130c4ed83670cca 0x5211bc4f50aba 0x9c400240158aaa)))) (q (q (q (w 0x93e32c83ca848b 0x96627a84f70589 0x6160c2826f0469 0x97e1c1842908d1) (w 0x5b2138c9010009 0x6fc002416d85e6 0x38e0718004837f 0x1213ec35f0009)) (q (w 0x88c00240d581aa 0x142c4ac852c8447 0xa4e26b843a8503 0x1be43f859100dd) (w 0x120bdc17b0009 0x8e40024235846a 0x9a613480048473 0x12137c26f0009))) (q (q (w 0x8ec00240dd81ba 0x8f611e80048477 0x12073c22701cd 0x34400240c98192) (w 0x36606c800481a3 0x12072c0e50009 0x884002417f82fe 0x6060c080048443)) (q (w 0x62a0c3c1870009 0x211c002418b844e 0xa7631b8004852f 0x12150c9070009) (w 0x24ec00242a9921e 0xabe38180048557 0x1215fc9970009 0x24d400242c58ce6)))))) (q (q (q (q (q (w 0xb6e4df800485a7 0x12175c9430009 0x1fc400242f1869a 0xc563b4800485e7) (w 0x12193c5a30009 0x6b400243298af6 0xcce2d98004835b 0x1219ac5950009)) (q (w 0x14ec00241f383e6 0xd0e3808004867f 0x12176c2ed0009 0x80c00243458e3a) (w 0x65e0cb80048407 0x121a5c86f0009 0x1e9400242e585ca 0xd4e24b8004869b))) (q (q (w 0x121aec5bb0009 0x89c3bf40f981f2 0xd9e305800486bf 0x1209dc13b0009) (w 0x20a4002436b87f6 0x94e129800486eb 0x12143c2870009 0x89c0eb40cd819a)) (q (w 0x89e126800483af 0x12126c26b0009 0x263c002426b86ae 0x2d605a800486af) (w 0x12033c0670009 0x14dc002405780ae 0x7460e8800486ef 0x1205bc0b70009)))) (q (q (q (w 0x7bc002417d82fa 0x59e0b3800483df 0x120c2c1850009 0x121c15b40058526) (w 0xade124874e8527 0xee24185030075 0x3de220843901ed 0x59c3cc892705b5)) (q (w 0x1df426984730c8e 0xb9406d80670c7a 0x1d3c12482470d3a 0x19e3c486ff0d1e) (w 0xcee19d832f0621 0x3a21c1c2490d39 0x1d3a1c3c40d082a 0xd0411c4395848e))) (q (q (w 0xae4459865d0c52 0x20cc03d836b0446 0x1aa42ae83070d42 0x7ee1c881fa860f) (w 0x11f40fd86ab0029 0xecc1274015889a 0x94c2a5894c849f 0xc6c1928043067e)) (q (w 0x6742c7431b86d6 0xbd428984d9097e 0xfa42a5854707d6 0x251a0cec2f70aae) (w 0x91c19443258766 0x1c2c1d9807911a2 0x1a8a194c6ab0eaa 0xfac08283418492))))) (q (q (q (q (w 0x14f41e680a505f2 0x111c3aa870b0652 0x270407483b30d56 0x1c7a052c3b3102a) (w 0xecc40a43299346 0x440d380128723 0xd7c07383f107d6 0xe441d9853d1236)) (q (w 0x22d448d835e834f 0x279421083b3034e 0xbcc1b3800c86bf 0x1a5a1afc9e506be) (w 0xea1cbc27f0c42 0xee2e2862d0bba 0x11141cb82490d11 0xe6e12486a0872f))) (q (q (w 0xec3124397872e 0x1574108869712f2 0x1b3c22084390906 0xe5c3ab875b0ea6) (w 0xae400683170c4e 0xf5417983cb06ce 0xf417783b30612 0xee1af80a5094e)) (q (w 0x69c45a80a30215 0x10841af803b03ae 0x95c02483ee8077 0x12640d80790216) (w 0x72419e8447080d 0x14f408582b107e2 0x245400741c98092 0x1112007c2f907e2)))) (q (q (q (w 0x1d6a0ebc39b046e 0xc6425381d70422 0x1a820ebc2b906fa 0x19943e3822f0dca) (w 0x8d40bb802113b6 0x9440eb83230982 0x8615c83bf0262 0x8420389c101d1)) (q (w 0xbe400783e5007e 0x246c1e580e70392 0x12429e85430aaa 0xe4405282ef0766) (w 0x69c26840218076 0x28c1f88013088e 0x2e1c8800b06ce 0xee4f282f30019))) (q (q (w 0x8401d891b01cd 0x3a005c3b30016 0x5cc1e582b1020a 0xecc088880f0196) (w 0x6fa007c391014a 0xf34007800b00f6 0x28434b400b8766 0x924007c75b0ea6)) (q (w 0xf3c18383b10572 0xbf405180ff13da 0xecc009832507e2 0x4e005840f0812) (w 0x7e18e8683003d 0x861d982cb129a 0x9f200fc3c9003d 0xc94007839b048e))))))))) (q (q (q (q (q (q (q (q (w 0xae400380210cde 0x41419683b3079e 0x7c1e782cd001a 0x18441f8844b05fa) (w 0xecc00380e903f6 0x4c005840f0812 0x1d34124869a8017 0x255400e82d8801f)) (q (w 0x13d43e988ef0282 0x7e09f83028027 0x1ff2010c5430471 0xee226887f068e) (w 0x9541f981030269 0xc9c2f081248093 0x1c82050c72101ba 0x91c148823d02f6))) (q (q (w 0x28c12380dc8147 0xdf41c7884c814b 0x6c4260804703ba 0x5ec10985e1052e) (w 0x32435e81590e42 0x1e5c12380d506ee 0xa4405180a500ce 0x1b2023c28b0db2)) (q (w 0xa2402380a3848e 0x1bfc05140478dfe 0x1e6413c85588147 0x19fc1c78247062a) (w 0x81c10c86cb0f2e 0x28c14f829b0b22 0x28e3d086ff008e 0x1e6410180b302e9)))) (q (q (q (w 0x1bfc0d680b70f12 0xd8a052c24704b6 0xe2c1a2817506a6 0x9140d686bd0f12) (w 0x1e5c052877d048e 0xa8c14d859104b6 0x1e8402380a3041e 0x1e6412380b6808f)) (q (w 0x11c26984cd0efa 0x90a023c7210dfe 0x16f41bb40a38442 0xcd436940a5823e) (w 0x19c3cb80570866 0x2dc2c9813a80af 0x39e2ac84c10e42 0x15cc05080670dfe))) (q (q (w 0x1c82098c74f008e 0x4d606a824505b6 0x11c098864f00ae 0x15e05080a50e9e) (w 0x18643cb861d0d79 0x28403381350c9e 0x15cc07380570cfe 0x28403386ff008e)) (q (w 0x98c35940578e9e 0x2961a3841a8143 0xc841a483690011 0x152c16584db100a) (w 0x1a540038069076a 0xc82004c68f0156 0x17c34784db051a 0x242028695001a))))) (q (q (q (q (w 0x3b43a740098596 0x184190405f8e1a 0x2ae0c0868e80d3 0x8e2073c2230aa1) (w 0x1f9440840ed81a2 0x1ac34741318f9e 0xbcc068800c80d7 0x864347413593da)) (q (w 0x18b445f83da8277 0x10a428282e90f9e 0x31621580c4834f 0x140c14081ed0435) (w 0x227432287e50c5a 0xc41ad41b18c9a 0x2e605c835a837f 0x8f20e4c20f0d1d))) (q (q (w 0x14041bd41d782fe 0x5fe0bf868e83db 0x30a107c55f0ad9 0x22c135421190fa) (w 0xa5c03ac4d700ea 0x11dc2e4408b89ae 0x12dc24684ba8437 0x1d34020874e845f)) (q (w 0xbdc3fa42378ea2 0x9460d6868e8487 0x1e6212ac0470e9d 0x1e640e58057099a) (w 0x1a3a12ac25500ae 0x36404b41b98372 0x25c199800c812f 0x155403e409784aa)))) (q (q (q (w 0x5ee0bd868e80fb 0x48c12bc05d0d1d 0x1a3a13cc10504d7 0x15340e9427d8336) (w 0x95413c80968503 0x3241118238812f 0xa3602e800c84ab 0x1a3a0ccc1990d1d)) (q (w 0x1f5c3474005800a 0x13144aa80288563 0xb360b0860c8053 0x1e3216cc54903a5) (w 0x80c36e42db8406 0x181c3348767136a 0xb6e16d83a9002e 0x1d4436783990ced))) (q (q (w 0x1e2c21686d685d3 0x7440eb80ac85df 0x17c43ec40ad8d1e 0x6b43c541d18aba) (w 0x1d4433381d78d1e 0xc1e04b87a70db6 0x19e218ac63d0d1d 0x1d343ca831989a6)) (q (w 0xa32193c77b0dae 0x2d609281f3016a 0x212a146c041064d 0x1dec3ca832d89a6) (w 0x25c2c880b50082 0x1a3c18a80ad04b6 0xcce0208096816b 0x177c08781f3064d)))))) (q (q (q (q (q (w 0x9bc1ea816f0352 0x1c2f9806c82df 0x43c0f9828c8353 0x1faa0f9c09707aa) (w 0x7cc0a4828310ca 0x5bc0d481af0546 0x1264092811f049a 0x2d4199826f012e)) (q (w 0x2d605683150d1e 0x1a3c05a800705c9 0x934008800c816b 0x5a008c34d0932) (w 0x4604b80111206 0x2dc1368627002d 0x1c134826f012e 0x4605680110d1e))) (q (q (w 0xa8a0b7c8650df5 0x440b7826f050a 0x1b2c34741a9815a 0x5bc0d48269035f) (w 0x1b52008c0ad0022 0x19f20d4c57104be 0x94435d8795059a 0x75c122825b012e)) (q (w 0xa0c0d782a283af 0x1e9c3a887e90db6 0x9a4137825b012e 0x2b405a8011000e) (w 0x1ab401c81c6835f 0xe62ae842b0ada 0x171c21480f30125 0x19ec27c87df0036)))) (q (q (q (w 0x1504400889b0ac2 0xe3c0b0861510c2 0x1d6c36286850c3a 0xea40d780390f66) (w 0x96c04b803d03ae 0x7ac00880b5048a 0x6e056800700da 0x1d6c36289b50dc1)) (q (w 0xea41ea85f103b2 0x1d443f486da8073 0x74201cc0390f4e 0x1aec3ca82bf02b2) (w 0xe4183868f035a 0x23c162829d04ee 0x25c1ea80070036 0x2d4056824504b6))) (q (q (w 0x27c08740118022 0x47c16d8181055e 0x91404b83d5035a 0x1c0368299016a) (w 0x4634780ad0022 0x5c408f824d010d 0x832008c68f0022 0xff440f401b887e)) (q (w 0x1fac16b82410d6e 0x1f9447188cb0386 0x37402080d90c5a 0x1c6c28184c70aba) (w 0x25c020874d098e 0x1a3a01cc01101ba 0x36c047c591069a 0x4406e83d50072))))) (q (q (q (q (w 0xe604b811102e6 0x1d3204fc663012d 0x18b42628013031e 0xa9c32386450fa6) (w 0x1e443c684c30906 0x1a3c05b809f0b6e 0x4440b9801101ba 0x3ac0ac8600815b)) (q (w 0x19f445885bd0dae 0x1e2c17885b70716 0x132c06e80970072 0xe600880ad103e) (w 0xe2056c6150c39 0x2b43404039813e 0x27741e182191002 0x1d40cd86c10f46))) (q (q (w 0xea400880d50166 0x1a3c02e82970082 0x2dc3d44075812e 0x133434780750dee) (w 0x32406c8007001a 0x1d626080390022 0x5a04fc0b7043d 0xbc203ac09700ea)) (q (w 0x3743c7816f013e 0x1d434780390022 0x19f445882ee813f 0x1e2c1c4838b08d2) (w 0x11cc327861909a6 0x1a3c02e808a815b 0x23c06d84930f1a 0x27c40f8473015a)))) (q (q (q (w 0x25c0b785b707aa 0x1d417880390f1e 0x1a3a008c01101ba 0xdbc04640398286) (w 0x6f410b81c10136 0x243a5405d80c6 0x35c25c40638ea6 0x2f44fb863e80eb)) (q (w 0x23612380108117 0x32047c1b50d1d 0x92434f40978616 0x27e05d81748137) (w 0x12056c4f70c69 0x1d4c03d8309048a 0x5c3a78557025e 0x1acc088874d09a6))) (q (q (w 0x1ea002c41902be 0x61c31f40b58222 0x19bc1f5823b0212 0x2cc08a831105ba) (w 0x45c1738310816f 0xfdc17083ad01f6 0x134c16183c3078e 0x191431686471002)) (q (w 0x2ee3fb864f0bd2 0x45405b85cf0625 0x2d415582450176 0x1b3c35984690842) (w 0x56c0af85e90c32 0x1d5c3fb81dd0c9e 0x5c3a783890612 0x143aa40b589a6))))))) (q (q (q (q (q (q (w 0x272002c74d016a 0x3840a8409d8aaa 0x2de22d819c816b 0xcda05dc0070265) (w 0xc02e40c989ca 0x17600382528007 0x1f206ac553045d 0x13dc15e407d850a)) (q (w 0x36e109868e81b3 0x1a3a070c2150d1d 0x69434740f38342 0x1ce039868e81f7) (w 0x1a3a032c0650d1d 0x68c347405b80b6 0x43e0d9868e8213 0x128208ac1b70d1d))) (q (q (w 0x1cc19041178156 0x151c01780488267 0x12540ab81530a8a 0x40c2aa845f023a) (w 0x1262c8872a805f 0x142c13d84350219 0x23ec3e987cf06c2 0x10fc32386450262)) (q (w 0x1d2c36783d708e6 0xadc01e80490492 0xc64354404980be 0x4434e86890d32) (w 0x1dcc24f405f848e 0x164402f411d890e 0x1c03a405f8092 0x1d4050856c80eb)))) (q (q (q (w 0x442ac86470fa6 0x1a4c11b83d70aba 0x1194024805f0eb6 0x187c3ed40498b22) (w 0xa7c12d832c80bf 0x52c08c87510092 0xf542c68277087e 0x156432287e5048e)) (q (w 0x7d4086843509a6 0x1f3c3f28361083e 0x156432386450fa6 0x1d2c21f803d09a6) (w 0x12612386cf048e 0x3203ac40901d1 0x4fc1b681bb133e 0x155c18184d5090e))) (q (q (w 0x404043410d85ee 0x121c07e88a6810f 0x29418e41018ee6 0x4fe16a88b88263) (w 0x45404780db0315 0x6e40cf808e8287 0x54604687508297 0x1a7a001c0770005)) (q (w 0xec07440778f8a 0xc03e409d813a 0x113c05d80e9073e 0x1c037887f0076) (w 0x1bc04e4003889a 0x15542d387f88077 0x273c03a406f889a 0x7ea03ac33f079a))))) (q (q (q (q (w 0x1f623e84790812 0x1f4228844901d1 0x44c04a407d90d2 0x23243ff82070132) (w 0x187c00640998a02 0x7940dc409d84ae 0xd4404a411383be 0x6e408a81e30a72)) (q (w 0x1a4a04ac13d01c2 0x163a8874b000a 0x1d3a070c1290f05 0x1372094c74d002e) (w 0x54e41e81150156 0xa7a0abc37f0c11 0x15b20b7c0db0522 0x12c429882c3045a))) (q (q (w 0x2e41738311006a 0xaec0ab84270bde 0x20043a88389135e 0x191431686470fa6) (w 0x156432786190bd2 0x2e606080ee806b 0x1d5c008803d0069 0x250401786ce806b)) (q (w 0x1d52017c6b30ae6 0x2e4017874b006a 0x842017c6f70022 0xa6c10380db0392) (w 0xbe046802e806b 0x7240cb408d800a 0x306145829b01b6 0x8f405981bf0199)))) (q (q (q (w 0x7740ac8687048a 0x200435083890156 0x193c30c81570c8e 0x3841a282490ab2) (w 0x26c2ac864d113a 0x55e124869881df 0xa2077c07b01de 0x1a1c0f580bf0326)) (q (w 0x9140368175134e 0xa2c22f803504b6 0x1c2aa86890712 0x156432387d3007a) (w 0x193444e80e10492 0x55c077809b0ab2 0xbc046834100f6 0x164401d40298dee))) (q (q (w 0xd60b782a4805f 0xa201dc591048a 0x14044ab4029805e 0x36c0e485c110fa) (w 0x1c5a017c29b040e 0x44007408d8052 0xa6014808d0137 0xa437b82470251)) (q (w 0xe62c88038811b 0x5c34e82490251 0x23400880290dee 0x3e0468011001e) (w 0xa64738189014d 0x642046c22d0fbd 0x120c248801d031e 0x191431686470f8e)))))) (q (q (q (q (q (w 0x22cc2b885610ab2 0x2222053c5d509ea 0x3205fc8010fa6 0x13c0a540e181fe) (w 0x1cc014404f811e 0x3be05c86b28053 0x3c2638029048e 0x55c023812882af)) (q (w 0x17fc2b984c70cc6 0x55e3db8128808f 0x19a023c04700f5 0x251c0b440678082) (w 0xd742a782c906ca 0xa841a58235022e 0x2ac41b8007048a 0x4ec03881b882e3))) (q (q (w 0x5ce3c381f880e3 0x18642cd82490ced 0x1c403b81730c9e 0x3c41b80ab02e2) (w 0x5c62ac80470022 0x1a8c35280a70d41 0x191c3e980110d26 0x91406040a78ab2)) (q (w 0x7bc29988ae8183 0x200443a87530ad2 0x29c12481758fa6 0x5c42ac8647008e) (w 0x29c28b87b6814f 0x52053c0470022 0x3e00780a70b22 0x145c00880170705)))) (q (q (q (w 0x3c023801102ae 0x3c04d8717001f 0x561eb8128801f 0x25a023c1510d3d) (w 0xbdc2218133059e 0x3a204bc30f04fa 0x1cc27d80b7105e 0xad2053c2f70886)) (q (w 0x245c0fb83bb01e2 0x2de35582f70486 0x3c63b785cf04e9 0x1d4c078822b0f81) (w 0x16a401740f18e96 0x55e003857f0b02 0x175c0ab816f0d91 0x55e00780070a2a))) (q (q (w 0x21f42c783e30245 0x3ee14d80db01f6 0xa2c04a89a905d1 0x5be00787730522) (w 0x12d40cc85d701f5 0x5bc0ab8553096e 0x1acc07884870ee6 0x1d2c1eb80050172)) (q (w 0x1a82078c00f000e 0x1d4207dc699025e 0x1ea078c24701e2 0x3c600780f1014e) (w 0xb7433b815d100d 0x10b408a84bb0276 0x16841ac8092825f 0x10b41d4838f02ba))))) (q (q (q (q (w 0xac404a82908127 0x6642eb80930cee 0xea42a98149025e 0x175c03f800c8127) (w 0x3f417d887d039a 0x23c25d80db0392 0x1fe2438553022a 0x23e411282930019)) (q (w 0x36c079887d039a 0x9f40cc85d70536 0x24c4a086cf00fe 0x1fe24380730ae6) (w 0x5dc30e80710ced 0x1acc05f82310c2a 0x1d9c03f841d0142 0x1d3c09480150982))) (q (q (w 0x3c4007800702a2 0xa00ac24700f6 0x19c03d8591014e 0x2da001c00f002a) (w 0x134c34c40158886 0xd3c2f3823c80ff 0x2ac24f84a10056 0x45a015c4870ee6)) (q (w 0x1ac006408f890e 0x1d9c094406b80c2 0xac12480fa8127 0xc0088553000a) (w 0xd3c0b44095801e 0x2ac24f84a105ea 0x29e17b8443090e 0x1d4c0ba8647054d)))) (q (q (q (w 0x1f4c44a40b78ece 0xa9c05986471002 0xe6c05fc4f50406 0x4404a80a7016e) (w 0x4403b800f0006 0xd143cc40958006 0xac3b580170efa 0x5e04a800f0006)) (q (w 0x614089822300d5 0x127c250834f09fe 0x29e22184870156 0x2fc053839b0125) (w 0x3c0018011002e 0x59c3234017812a 0x1acc09087528127 0x1a6204ac6930e96))) (q (q (w 0x9242ac86a10126 0x54015876b012a 0x5c008803b00ce 0xe00780070006) (w 0xa3c04140158e2e 0x26a00bc5150332 0x1d62001c0150006 0x89a00ac7d31002)) (q (w 0x1a4a01dc245019a 0x4435040678022 0x24e12e89528107 0x16e02d80650019) (w 0x2941b288450019 0xbcc1e5836b070e 0x3a416380070766 0xdc402583f2812b)))))))) (q (q (q (q (q (q (w 0x1fe413c83048137 0x29e2aa800300f6 0x99c07f809d0249 0x1554349827907da) (w 0x29c12380070766 0xa441e240a78006 0x2de00380db0392 0xc141b8804302a5)) (q (w 0x26c01f81528087 0x20a04dc04307e6 0x96c0bb80ab0d8e 0x2fe11183750472) (w 0x19414580990b1d 0xd5c343838b0cd6 0x34085817f0182 0xfcc04d8287017e))) (q (q (w 0xecc2aa80b70086 0xe2435186f70006 0x1c00886990d3e 0x17041d181ec80cb) (w 0xfc0a982070276 0xbfc1f9804b008a 0x1bdc00183b30aaa 0x8041018082807f)) (q (w 0x340bf81470656 0x19401f8287017e 0x191c34c80030d3e 0x442ac864d113a) (w 0x1ba022c6f7014e 0xc022804b8b22 0x772032c24b008b 0x1bdc1c4804502b6)))) (q (q (q (w 0x2ac36386dc80df 0xdd411c825b02ee 0x1efa04cc0d10446 0x155405b80430136) (w 0x255a053c0030766 0xdcc13780bf8522 0x5fc1f9823d06ae 0xfc006810b01ca)) (q (w 0x15540378099014e 0x11408886f70766 0x191c00180650096 0x1f14239864d113a) (w 0x1be001804b008a 0x13cc011840309b9 0x7fc294883d021e 0xaa4036858f0a02))) (q (q (w 0x3940bf823d06ae 0x26c1f98107001a 0xecc2aa80b70086 0x1c14580030dee) (w 0xcfc4b4888e8047 0x1b2021c00705ba 0x5fc1698357029e 0xfcc083800d01ca)) (q (w 0x8c01f832b0086 0x1bdc1d985550712 0x1bc06080030096 0x227432785e900ca) (w 0x1f1400384730c9a 0x714001804b008a 0x5943594023808a 0x1a4c004802910ea))))) (q (q (q (q (w 0x191c3e982470006 0x19c4011824b0ab2 0x159424480e68053 0xbcc04a813506ca) (w 0xc944ea83e90052 0xecc2aa80230016 0x2ea011c0070006 0x1ec001802300be)) (q (w 0x81c028883c8053 0x25941de8082807f 0x38c1c381770156 0x1b40174043828e) (w 0x564344828b002e 0xe24343817308e2 0x193444e864f0c32 0xa400886990ab2))) (q (q (w 0x1c001802312ba 0x144c148858e805f 0x38c021817b05b2 0x1f1c0178147048a) (w 0x4434f85590c8e 0xa400180230aaa 0x26a40ad8878805f 0x1163a587510d9e)) (q (w 0xa0413e83010145 0xe1c175817b03a6 0xecc0a3824501c6 0x144c05f404b800e) (w 0x38c025817b05b2 0x8c0018147048a 0x924022404b8052 0xc011802f12ba)))) (q (q (q (w 0x92402986b2808b 0xa6a032c04b0712 0xa2c09d801700da 0x14c35c406f800e) (w 0xc4ae80651142 0x8c014806f0096 0xbe022802f0f8a 0xc5c3fc82fd00e9)) (q (w 0x11600383b30aaa 0x88c006827d0a1d 0x128432c8565121a 0x40405584870992) (w 0x11401784c10ed6 0x1554011895d0052 0x26aa011c0030766 0x8c22687510842))) (q (q (w 0x4f405a808a8053 0x5740ac86770d66 0x25141eb86930052 0x113400185730ea2) (w 0xc24011845508b6 0x161405a80e08053 0x92c1238028805f 0xecc06e89ce8053)) (q (w 0x1f1c0218686808b 0x11cc08c864702b2 0x117c210868900fe 0x115407480450612) (w 0xc014802308b6 0x8c21081188087 0x2512025c04302b6 0x15cc021804b0492)))))) (q (q (q (q (q (w 0x11403b40438046 0x116c22a80e90052 0x10c011844d0006 0x203c1f181308053) (w 0xa42f240438662 0x2f4021800c8097 0xbc02582c700e6 0x3a4226800304f2)) (q (w 0x1ec011845b08aa 0xd940528328805f 0xdac1e580e3050e 0x1a6417982c7139e) (w 0xecc2aa802f008a 0x1154074844d0006 0x1c014802308b6 0x32014c029038a))) (q (q (w 0x38c05283650652 0xb1c4e783cb06d6 0x1554017802905e6 0x3a422680030766) (w 0x1c011845b08aa 0x1792014c0f50047 0xc4006402f8c0a 0x2cc06380d306b6)) (q (w 0x10e10e852c8063 0xb74058854307e5 0x27418883bb0256 0x1b3c0ea810300a2) (w 0x11621084670866 0x114025c8ab08d1 0x191c40087570062 0x193c30c81550bd2)))) (q (q (q (w 0xbc12380290ab2 0x15d402140298f0a 0xa42f2402f84ee 0x1d6a014c7170496) (w 0xa407740318046 0x91c1eb8717048e 0x10e464858a8053 0x116223844b049d)) (q (w 0x3a2028c05f0101 0x1c0e6405388ae 0x1be003828280cb 0x21f203ac0070ac5) (w 0x1c0364077800e 0x20600385d680db 0x5f2045c00701f1 0x1c18d4095800e))) (q (q (w 0xe600380388133 0x272003c0070181 0x40c09181e10196 0x204037829e8137) (w 0x1be03a81c901b6 0x48c08f80c70139 0xfe0c6803e80eb 0x112c022840f01d1)) (q (w 0x262449b80ac808b 0x15140fe40a3884a 0x218a052c553052a 0x14bc29682590a0a) (w 0x4543b9818a814f 0x2041398199107a 0x9a056c13b0562 0x33c1e8814504e6))))) (q (q (w 0x46a013c12b076e 0x14409240b1813a 0x9ac028811e8167 0x1f62c8807c816b) (w 0x2de21b81270909 0x6e424f80db09fd 0x114c1458042817b 0x10e075875f105a)) (q (w 0x18b43f2849b1231 0x28c4ed40bf8a06 0x3640e7821a8147 0x29c10585db123a) (w 0xc4400c85ef0bd6 0x14f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,487341180580491557492088282619629269090320),(1,2089172),(2,1008922878186553398),(3,140198404137012),(4,125908377215129),(5,123709488275657),(6,9798992004),(7,17114644692),(8,1253428),(9,1032474033135604596423340163101),(10,15385616006044254429269),(11,1148544910317838481),(13,4685936921015021436959),(15,9371986446866886279369),(16,135800693096500),(17,2089175),(18,911157118285257446600089124880),(19,66498779107938667225833616),(20,968390481539768373),(21,1040457422232682548),(23,111228111952331932521070655),(24,14429438006),(25,14020097487810041593884),(26,17181958332),(28,17114603677),(29,125904618569780),(30,67),(31,90163242131465),(32,15100207189),(33,633902377621630800749513859095),(34,8449622218285310992597),(35,15033171992),(36,900806795416231989),(37,1585377026507522102),(39,1044961570743156872),(40,117108257235078),(41,9076766471448373223574),(42,12101532526851584630801),(43,1031441972680376372),(44,554657590384801166672232849543),(45,9799082121),(46,70126147164364874680680500),(47,14295441541),(48,13490004103),(49,959350839980916790),(50,12483674284),(51,3624304664),(52,1044945627757707399),(53,13490077833),(54,12685000756),(55,17181171869),(56,127556839047313),(57,13490135177),(58,10537345174),(59,140204578291884),(60,9076811512392852275335),(61,1245237),(62,140202833780937),(63,109961364185112),(64,12685000861),(65,125351036878872),(66,110511590154375),(67,87421443301508),(69,17181171764),(70,1531271707766530101),(71,1044962122512498740),(73,25501851701),(74,140754602303540),(75,1040457422434017433),(76,70126147105815334437290036),(77,118211795476633),(78,10268852361),(79,468421094517481497),(80,85766001049653),(81,8276225965178804414623697244790850),(82,631419243692944934043598971023),(83,1280748871088730830448630782087022245047459994621099500246142974181429),(84,124826276821139776546201682),(85,15369281588),(86,69822476552637709686964277),(87,572010482547023901),(88,84122707067026),(89,117108257128582),(90,14295441558),(91,15384994432874115751965),(92,57180309331997),(93,1040453574142926980),(94,8560320698774405283976),(95,124826276816636176448954423),(97,7647099845563655673508011121967152),(98,69825968480343),(100,38085258954455229361668140),(106,631419546256495281921452195974),(109,1450157),(111,468427693399203869),(113,117108525670452),(114,117107988668468),(118,959364588171845684),(122,17046683701),(123,314468810017930061362114166815),(128,127008962683013),(132,11208532105),(134,9371986446866886238354),(137,130307698565256),(139,1044961022799544372),(142,129757876101284),(148,117661972103222),(150,118208171548808),(153,1044945627757707417),(154,8449577176790337634356),(156,4685909895566684561425),(157,1450129),(158,10268844169),(159,1031442526463230085),(160,229255154540612),(161,8560316162184865415221),(163,117108995498036),(165,1044961568394117254),(168,15033639008),(178,208914457468957),(181,12987210473002788118559),(182,968387732828315801),(185,5756068777312557735960),(188,1315079681447600132),(193,229255154540604),(202,32038674285319895036256262),(204,15503581351),(211,15237479035876695269455),(212,940940818908075296045853425693),(213,12101528030949210136644),(216,13909417045911195484207),(220,127555161325704),(225,210015244574782),(228,1450159),(229,8523677797),(231,14021128834667986165805),(238,57181114859552),(243,15906414781),(244,711654512695975969),(248,108205022640044264320065609),(253,123709689569481),(257,9932939316),(261,2150183033198864486649485104529412),(263,25502113852),(272,12550823988),(273,12013690932),(276,716156463525953590),(281,1585320401255981129),(282,103366039732276),(283,117661972037686),(284,97867541938228),(286,103365100077108),(290,12684861492),(298,90170222338100),(304,2150173131189928875084353894891550),(312,103365099290645),(318,15503515783),(323,959348643239198744),(336,124807187562548),(339,3080293),(342,25233760329),(344,12752224401),(345,126457259827254),(349,1711554781082394697),(352,1067479019258683581),(360,1031448024021835924),(374,135802303840308),(390,13422633013),(407,210015244378183),(412,1540298698364862486),(413,115464517409323772233195528),(417,56825564738566216843952152),(426,1031448024424554697),(442,117110606028852),(444,123323420585954959998599200),(450,1585320400316342304),(451,121510330744989),(453,468427692459663377),(457,117108525703304),(458,14362001461),(491,13422633014),(494,1585320400047546393),(495,12986944728737727979552),(496,463922444504735766),(508,15033172021),(510,463918595878494230),(517,210021687222375),(526,702608274738290709),(545,15638257865),(561,208914457518109),(566,29319919496390568237596692),(569,3080265),(585,25301082213),(610,25501736989),(629,1585336894333050960),(631,126454038601752),(639,15906472108),(646,12618036865013211799574),(718,9076843046387410083975),(735,3350821),(740,1819512527466643500),(741,1842030525603495980),(744,13577375652582880043056),(753,1657385142991847469),(755,15906472125),(756,3514697),(757,14942340130748496445506),(762,3579051200253008257049),(764,3121529),(766,7221384602531700378310817012285462),(767,15435874357),(771,125359358812256),(780,3514721),(781,689132111680225296),(783,10268778629),(790,3383655),(792,25301041229),(793,1720444884026351671),(801,684627416702812184),(805,6980001852),(822,122060220457095),(833,122060220211335),(851,8449622213886123122823),(853,1040455223679312073),(858,69826371190878),(882,15301640217),(890,126459138875446),(891,15436677225),(892,1040457422299799716),(904,900803498022150168),(929,17046896766),(943,711652309847171095),(947,15301681206),(949,15302459497),(953,15638257893),(955,59378527240209),(963,5756068777312087449624),(987,15435898934),(994,15033171993),(995,3416421),(999,3383639),(1001,3416445),(1010,3383679),(1019,25233776713),(1021,25502367821),(1024,3416405),(1036,999917328266420359),(1037,9076811512392852299977),(1040,1720444884831559711),(1047,1044947826982305928),(1049,125354526973976),(1051,15638241481),(1052,3449209),(1054,96768164659336),(1061,8523677756),(1065,86321931550853),(1072,549492486222348320),(1078,572010484359159839),(1082,15301713974),(1091,70126147164337935034785812),(1102,3481969),(1104,109960827248721),(1108,208915396993053),(1120,12986944728737324982289),(1143,1878060425221546020),(1169,117658348609669),(1183,1585336894333083680),(1184,105011816611870),(1188,193520556679200),(1199,25501769773),(1215,8560329699926614810760),(1220,122408425186410819356295234),(1230,70126110207819738898301060),(1237,57181114974240),(1246,8707908163812835532964),(1258,1108007568553951367),(1261,210015244574814),(1278,70126147164337936847028309),(1279,1720444884026662999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720462 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x12c401b80010329 0xce4283895f0122 0x24c294852f0a62 0x29c27b89490ff6) (w 0x1d52000c1ab0622 0x4743a940378aae 0xc43a740918eaa 0x26241ef85ea8063)) (q (w 0x25fa049c385127e 0x1e52053c6ab03f6 0x20dc4de40c18006 0x1d3c005874c818f) (w 0x4341dd881a8017 0x11200fc557003e 0x40405d8045888e 0x1e6403980a68177))) (q (q (w 0x130403d876b0c0e 0x214c00640a7899a 0x1d407f8105013a 0xe5404b830c80eb) (w 0x2762ff807b014e 0x27412381cb0ea5 0x29c1238030814f 0x2e403a86b2814f)) (q (w 0x1ea065c07b0e9a 0x91c065407580ea 0xe54053809d0176 0x2761fc85ff00f6) (w 0x1b3c02f82290169 0x9f40a140a780f6 0x110c02f812500a2 0x29c0a4804900e6)))) (q (q (q (w 0x17e04e824700f6 0x17c05dc247046d 0x191a02fc09d07aa 0x2843a582ad0306) (w 0x1d6c3a9803900fa 0x10402f80c10ece 0x17e03d809d02a2 0x17a01ac5910069)) (q (w 0x524024405f848e 0x274065c247014e 0x33603d805f0012 0x12ea05ac0b500f5) (w 0x242026c27d009a 0xb4409281090bce 0x2d4026805101aa 0x122c3ad80350aa6))) (q (q (w 0x54406684870ee6 0x2741ea805f0012 0xf5405d824700f6 0x30a01ac5ff013a) (w 0x228403b855307ae 0x81c0e480db0b26 0x250414d829f0562 0x136253803508ca)) (q (w 0x129c01a842d0095 0x11cc327804d0c32 0x2c2025c2470e96 0x2941c3814d004e) (w 0x1ec06b80170112 0x7240cc8289040a 0x248c08d40178a2a 0x230433b813d015a))))) (q (q (q (q (w 0x186400b86cf085a 0xa243a584730c9e 0x35c253803507aa 0x12c040875b00f6) (w 0x21c08d4017848e 0x16443a80510202 0x4f409d86cf02ca 0x191c33b81590fa6)) (q (w 0xe24239838b03ba 0x1ec232874b07ae 0x5c35984a7006a 0x17e41534017848e) (w 0x1acc031887502ca 0xc2400480730726 0xc403d8247002e 0x2140594017848e))) (q (q (w 0x1acc0378048804f 0x5c2b984650b26 0x12612384a7006a 0x12413183d71095) (w 0x186a024c247002e 0x4e4367808500a2 0x1cc1c986b3015e 0x5c21580490612)) (q (w 0x1ec12384a7006a 0x1d43594049872a 0x12e04d86cf015e 0x5c25380350092) (w 0x15b200bc07b048e 0x195c2fb8049811a 0x5c001875a809b 0x1f4c0244051848e)))) (q (q (q (w 0x14844ff40499002 0x12430a866509d6 0xd43a681290aba 0x1441238017094e) (w 0x14a024c2470e9e 0x11b2028c10302da 0x1c442981e9083a 0xdf402886cf0866)) (q (w 0x20bc19182b9005a 0x26743a680310266 0x25c039844305ee 0x1241ea80370052) (w 0x129c01a8017048e 0x69c000401780f6 0x44401e82330712 0x1d54171875700f6))) (q (q (w 0x191c3e987c7002e 0x17a4322862d0f9e 0x193444e864f0c32 0x192c28640018ab2) (w 0xe405a80a101d6 0x19143e7800102a2 0xacc3ad874b0ab2 0x91c1df80170eaa)) (q (w 0x37c0a8400180f6 0x1b3c359807d00f6 0x1ec004875b0dea 0xe4c0138247002e) (w 0x1d3c03d800100e6 0x260658001848e 0x91c36780af0d65 0x18c050801a805b)))))) (q (q (q (q (q (w 0xb401a8247014e 0xc2400080270726 0xe5403d800900e6 0x260b080928003) (w 0x5c000800f01e9 0x6e00b85fe801f 0x4a41d480a90099 0x10ac00d82470e9a)) (q (w 0x2ec007855d0002 0x1d4000c3950002 0x56421989aa801f 0x3c09686b30d9e) (w 0x91c3ad807b00e6 0xa200dc0010046 0x1d6c03d801b0096 0x1edc0008023048e))) (q (q (w 0x2a00dc017048e 0x3c35983d50172 0x91c000801b0ea2 0x20e43fb874b0f6e) (w 0x157435988a90cba 0x91c3ad8755001e 0x60008023002e 0x17a432287e50675)) (q (w 0x4008400b8c9e 0xdd42ce800c801f 0x45c1a785e7017a 0x121c3b9811d0202) (w 0x5e00080ab0aae 0x4d441b82f900d1 0x9200dc0010596 0x18cc2f185c90012)))) (q (q (q (w 0x19143f285030362 0x193444e864f0c32 0x72403240098712 0x260048558804b) (w 0x1a72013c0e5027d 0x127a014c00100ae 0x7ec04c402d8542 0x4165883706aa)) (q (w 0xbb42ce8342806b 0x45c1a785e7017a 0xde2438773023a 0x1dcc08e81e70941) (w 0x22024c0010156 0x1e43214009807a 0x8e409f82d10446 0x8600083b30042))) (q (q (w 0xbb441e81c900d9 0x44ea86830cda 0x8414380450097 0x1fc35180090d3e) (w 0xecc00d8699002e 0x2ac0a386870d4a 0x2ac01b40098002 0x2fc322401b8002)) (q (w 0x1a7c01a86990ab2 0x6c35184ef018a 0x2600780090d3a 0x2da010c0350d31) (w 0x7ac0d44037875e 0xa2c14d825b00da 0x1f4c30c816b0d12 0x5cc323864f0276))))) (q (q (q (q (w 0x8c34e803d0ab2 0x82a022c0010d0e 0x14cc18880190ff6 0x17a401b81ab087a) (w 0x1c441f083fd0fa6 0x10c323864f0d12 0xb8c2ac808b012a 0x1a7c0108591006a)) (q (w 0x1a8c2778687008a 0x2ac00d869d028e 0x3c35286a90046 0xf41df848b0012) (w 0x88c07640098002 0x6e00081468033 0x861a4804f063d 0x62013c001004d))) (q (q (w 0x167405e40198002 0x45c02e834f05da 0x121c3b9811d0092 0xd600080ab0032) (w 0xde00085910129 0x1a4a004c2490011 0x1260048043801e 0x1564327861907b9)) (q (w 0x1d54205804a809b 0x1f940138017001a 0x1d3c1d985590c8a 0x405580190062) (w 0x44c01084fe802f 0x20dc06386f900d6 0x405580190596 0x1d6c0f8883c8043)))) (q (q (q (w 0x19dc09d803700b6 0xd43aa82e300aa 0x843a5804d0ea2 0x1914327862d0bd2) (w 0x6c35980170ab2 0x2400080ab0032 0x841eb40178092 0x52a004c009002e)) (q (w 0x1aa2006c00d0c3e 0x221a008c0010022 0x2184243825b04e2 0x1bc0b9878709de) (w 0x164c2ae886d0d12 0x2434d800308ca 0x20dc038866b071e 0x172200bc0010156))) (q (q (w 0x18cc2f185cb0146 0x140c0d887e5113a 0x156435186450c9a 0x1a6403f802b0712) (w 0x44033803d002e 0x2400786a50006 0x44c01640178002 0x405581b903b6)) (q (w 0x8612480168033 0x8840dc80190049 0x91401d823500c2 0x6600088370156) (w 0x77415c808f0f6d 0xe3c00c86b30bea 0x20dc038867702c6 0x5c08880050156))))))) (q (q (q (q (q (w 0x24010874d08ca 0xa844fe40058002 0x5e12d8001047a 0x5e200cc00101c5) (w 0x415040218002 0x9e0008342804b 0xca016c0010405 0x400940338002)) (q (w 0xd600081168027 0x95201dc0010155 0x400340498002 0xae000802a800f) (w 0x32000c0010105 0xec02488370d4e 0x5e00b856c801b 0x1261248005008d))) (q (q (w 0x13cc12d8025093d 0x9a025c5690ada 0x52c01a849f0582 0x12bc34488190902) (w 0x276c11f827f0842 0x195c31687e50386 0x157401d84ef0096 0x343518503106e)) (q (w 0x1c44017400d8092 0x9dc425825b0562 0x19343f2889d0386 0x140c2ac86b50c8a) (w 0x3437b800f0d46 0x3400f802a801b 0x92402485730012 0x5412d8024801b)))) (q (q (q (w 0x174200ac7d3041e 0x3c34d40258702 0x92401440278012 0xa402080268053) (w 0x3600680490492 0x3400182490021 0x46021800d8012 0x343a6855d002d)) (q (w 0x1f4c41b803b0012 0x7c3db85590c8e 0x1d441ea80310006 0x5e004800d000a) (w 0x15740e188210065 0x3da00fc7d3026e 0x276c318809f04ca 0x19143f2855d0386))) (q (q (w 0xac3aa801f0d66 0x1f943238757007a 0x1d341eb85590c8a 0x12ca00fc00d0012) (w 0xcbc0058025007e 0xaec00a850304c2 0x7c015875513b6 0x1f4c31687e5113a)) (q (w 0x191c322864d1002 0x5c3a583d70ab2 0x1d3401e803b0062 0x1400687570012) (w 0x2411b801107aa 0x2002c00d000a 0x3c41980050396 0xa9a004c249000a))))) (q (q (q (q (w 0x2400287530926 0x1b9400280008013 0x3c344400b800a 0x460078686801b) (w 0x1aa200ac00f0d49 0x5e004869d0046 0x7e004800f0e85 0x3c0188249002d)) (q (w 0x10b42fe40178012 0x1f3c006875f02ee 0x1914003801b0f8e 0xa9c27a80450c8e) (w 0x3c00080431066 0x640164001800a 0x16fc00e8020800f 0xde40a084c511de))) (q (q (w 0x9243ab86b302be 0x193c3e98619000e 0x133415384f50c8e 0x7c00b80010016) (w 0x6004803d0182 0x4a006c7c5008d 0x1e8a009c7d3098a 0x1400f8039000e)) (q (w 0x1e000800c800b 0x924007807d0d31 0x3403e874a801b 0x2400f80c1000e) (w 0x1ddc1048012800f 0x1a7c00880370cd6 0x13d4323800f002a 0x3626985590016)))) (q (q (w 0x82417182df0191 0x1ddc02a8529039e 0x118c01b8677071a 0x3412486b30ea2) (w 0x17a444e800b09ea 0x193c32687c70fa6 0x1400b85590c8e 0x30400f800709a6)) (w 0xa000c0090002 0xf8001077e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h20 h28 h44 h46 h56 h58 h59 h60 h62 h64 h80 h91 h96 h108 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720462 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1170 85),(R u101 Z2310 101),Z3716⟩,⟨Z332,Z1573,Z2488,Z3910⟩,⟨Z543,Z1811,Z2806,Z3999⟩,⟨Z924,(R u56 Z2017 56),Z3246,Z4107⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1268 121),Z2382,Z3773⟩,⟨(R u1 Z411 1),(R u96 (R Z1656 u80 80) 96),(R Z2591 u122 122),Z3932⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1868 u108 108),(R u56 Z2865 56),(R Z4024 u20 20)⟩,⟨Z1016,(R Z2061 u120 120),Z3327,Z4132⟩⟩,⟨⟨(R u65 Z117 65),(R u28 Z1347 28),Z2402,Z3840⟩,⟨Z478,Z1727,Z2647,Z3953⟩,⟨Z715,(R u37 Z1908 37),(R u121 Z2937 121),Z4044⟩,⟨(R u85 Z1062 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3501,(R u85 Z1062 85)⟩⟩,⟨⟨Z177,(R u62 Z1518 62),Z2428,Z3880⟩,⟨Z503,Z1771,Z2700,Z3980⟩,⟨Z792,(R u37 Z1971 37),(R u62 (R u57 Z3112 57) 62),Z4081⟩,⟨(R u85 Z1107 85),(R (R Z2195 u44 44) u59 59),Z3649,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 Z1192 56),Z2356,Z3735⟩,⟨Z346,(R u96 Z1588 96),Z2537,Z3919⟩,⟨Z556,Z1818,(R u56 Z2814 56),Z4003⟩,⟨Z932,(R u56 Z2028 56),Z3260,Z4114⟩⟩,⟨⟨(R u65 Z69 65),Z1294,Z2387,Z3778⟩,⟨(R u65 Z441 65),(R u37 (R u1 Z1666 1) 37),Z2600,Z3939⟩,⟨(R Z639 u5 5),(R u37 (R Z1888 u5 5) 37),(R (R u56 Z2880 56) u64 64),(R Z4028 u20 20)⟩,⟨Z1027,(R u57 Z2067 57),Z3335,Z4141⟩⟩,⟨⟨(R u65 Z127 65),(R u60 (R u28 Z1404 28) 60),Z2411,Z3860⟩,⟨Z488,Z1750,(R u56 Z2653 56),Z3962⟩,⟨Z724,(R u101 Z1934 101),(R u121 Z2941 121),(R Z4052 u91 91)⟩,⟨(R u85 Z1069 85),Z2161,Z3524,(R u85 Z1069 85)⟩⟩,⟨⟨Z182,(R u96 Z1527 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3885⟩,⟨Z510,Z1782,(R u37 (R u21 Z2720 21) 37),Z3984⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1985 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z4085⟩,⟨(R u85 Z1112 85),(R Z2217 u108 108),Z3658,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1216 96),Z2368,Z3756⟩,⟨Z370,(R Z1605 u91 91),(R Z2562 u58 58),Z3923⟩,⟨Z565,(R Z1843 u44 44),Z2832,Z4015⟩,⟨Z955,Z2042,(R u96 Z3300 96),Z4118⟩⟩,⟨⟨Z88,(R Z1313 u58 58),Z2391,Z3825⟩,⟨Z455,(R u101 (R u65 Z1692 65) 101),(R Z2618 u59 59),Z3944⟩,⟨(R Z665 u69 69),(R u101 Z1892 101),(R u57 Z2923 57),Z4036⟩,⟨(R Z1036 u92 92),(R u57 Z2080 57),Z3352,Z4153⟩⟩,⟨⟨Z141,(R u85 Z1481 85),Z2416,Z3864⟩,⟨Z495,Z1755,(R u60 Z2661 60),Z3967⟩,⟨(R Z772 u80 80),(R u101 Z1938 101),(R (R u121 Z2945 121) u122 122),(R Z4056 u91 91)⟩,⟨(R u21 Z1078 21),(R Z2168 u122 122),Z3569,(R u21 Z1078 21)⟩⟩,⟨⟨Z186,(R u96 Z1538 96),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3899⟩,⟨Z522,Z1788,(R u101 (R u85 Z2746 85) 101),Z3991⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1995 101),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z4089⟩,⟨(R u21 Z1133 21),(R Z2221 u108 108),Z3668,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1225 96),(R Z2378 u126 126),Z3762⟩,⟨(R Z404 u80 80),(R u96 Z1647 96),Z2577,Z3928⟩,⟨Z593,Z1856,(R Z2853 u120 120),(R Z4020 u20 20)⟩,⟨Z969,Z2052,Z3319,Z4125⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1338 u92 92) u122 122),Z2398,Z3829⟩,⟨Z469,Z1712,Z2643,Z3949⟩,⟨Z677,(R u101 Z1898 101),(R u57 Z2928 57),Z4040⟩,⟨(R Z1041 u92 92),(R u121 Z2102 121),Z3447,(R Z1041 u92 92)⟩⟩,⟨⟨Z172,Z1496,Z2424,Z3874⟩,⟨Z499,Z1761,Z2683,Z3971⟩,⟨Z781,(R u37 Z1960 37),(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64),(R Z4060 u91 91)⟩,⟨(R u85 Z1103 85),Z2188,Z3632,(R u85 Z1103 85)⟩⟩,⟨⟨Z288,Z1566,(R (R Z2484 u80 80) u108 108),Z3905⟩,⟨Z532,Z1800,(R u62 (R u56 Z2768 56) 62),Z3995⟩,⟨(R Z904 u20 20),(R u101 Z2000 101),(R (R Z3233 u59 59) u64 64),Z4102⟩,⟨(R u85 Z1159 85),(R u37 Z2290 37),Z3708,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1171 85),(R u101 Z2311 101),Z3718⟩,⟨Z334,(R u96 Z1582 96),(R u57 Z2490 57),Z3913⟩,⟨Z545,Z1813,(R u56 Z2811 56),Z4000⟩,⟨Z925,(R u56 Z2019 56),Z3256,Z4108⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1271 121),Z2383,Z3774⟩,⟨(R u65 Z434 65),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R Z2592 u122 122),Z3933⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z1869 u108 108),(R u56 Z2871 56),(R Z4025 u20 20)⟩,⟨Z1018,(R Z2062 u120 120),Z3328,Z4133⟩⟩,⟨⟨(R u65 Z118 65),Z1353,Z2404,Z3854⟩,⟨Z479,Z1735,(R u56 Z2648 56),Z3956⟩,⟨(R Z718 u80 80),(R u37 Z1911 37),(R u121 Z2938 121),Z4045⟩,⟨(R u85 Z1064 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3517,(R u85 Z1064 85)⟩⟩,⟨⟨Z178,(R u62 Z1519 62),Z2430,Z3881⟩,⟨Z504,Z1773,(R u37 (R u21 Z2710 21) 37),(R Z3981 u20 20)⟩,⟨Z795,(R u37 Z1972 37),(R u57 Z3118 57),Z4082⟩,⟨(R u85 Z1108 85),Z2214,Z3651,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 Z1198 56),Z2359,Z3737⟩,⟨(R Z349 u69 69),(R u96 Z1589 96),Z2541,Z3920⟩,⟨(R Z559 u91 91),Z1819,(R u56 Z2815 56),Z4004⟩,⟨Z934,Z2029,Z3261,Z4115⟩⟩,⟨⟨(R u65 Z70 65),(R u28 Z1299 28),Z2388,Z3780⟩,⟨(R u65 Z443 65),(R u37 (R u1 Z1672 1) 37),Z2601,Z3940⟩,⟨Z645,(R u101 Z1889 101),(R (R u56 Z2881 56) u64 64),(R Z4029 u20 20)⟩,⟨Z1028,(R u57 Z2070 57),Z3337,Z4143⟩⟩,⟨⟨(R u65 Z128 65),(R u60 (R u28 Z1410 28) 60),Z2413,Z3861⟩,⟨Z489,Z1752,(R u60 Z2655 60),(R Z3963 u20 20)⟩,⟨Z730,(R u101 Z1935 101),(R u121 Z2942 121),(R Z4053 u91 91)⟩,⟨(R u85 Z1073 85),(R (R Z2164 u108 108) u122 122),Z3525,(R u85 Z1073 85)⟩⟩,⟨⟨Z183,(R u96 Z1529 96),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3895⟩,⟨Z512,Z1783,(R u101 (R u85 Z2736 85) 101),(R Z3985 u91 91)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1986 101),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4086⟩,⟨Z1129,(R Z2218 u108 108),Z3661,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1219 96),Z2370,Z3758⟩,⟨Z398,(R u96 Z1634 96),(R Z2563 u58 58),(R Z3924 u91 91)⟩,⟨Z566,(R Z1844 u44 44),Z2849,Z4016⟩,⟨Z956,Z2044,(R (R (R Z3311 u120 120) u124 124) u126 126),Z4119⟩⟩,⟨⟨(R u1 Z90 1),Z1320,Z2392,Z3826⟩,⟨Z459,(R u101 (R u65 Z1698 65) 101),(R Z2619 u59 59),(R Z3945 u91 91)⟩,⟨(R Z669 u69 69),(R u101 Z1894 101),(R u57 Z2924 57),Z4037⟩,⟨(R Z1037 u92 92),(R u121 Z2093 121),Z3412,Z4160⟩⟩,⟨⟨Z148,(R u85 Z1487 85),Z2418,Z3866⟩,⟨Z496,Z1756,(R u60 (R u56 Z2664 56) 60),Z3968⟩,⟨(R Z773 u80 80),(R u101 Z1940 101),(R u121 Z3036 121),(R Z4057 u91 91)⟩,⟨(R u21 Z1080 21),(R (R Z2169 u108 108) u122 122),Z3579,(R u21 Z1080 21)⟩⟩,⟨⟨Z187,(R u96 Z1540 96),Z2463,(R Z3900 u20 20)⟩,⟨Z528,Z1796,Z2753,Z3992⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1996 101),Z3211,Z4090⟩,⟨(R u21 Z1142 21),Z2222,Z3670,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1235,(R Z2379 u126 126),Z3763⟩,⟨(R Z405 u80 80),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2583,Z3929⟩,⟨(R (R Z612 u80 80) u92 92),(R Z1865 u108 108),(R Z2855 u120 120),(R Z4021 u20 20)⟩,⟨Z972,Z2055,Z3321,Z4126⟩⟩,⟨⟨(R u1 Z104 1),(R Z1339 u122 122),Z2399,Z3830⟩,⟨Z472,Z1723,Z2644,Z3950⟩,⟨Z683,(R u101 Z1901 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4041⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),Z3475,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z173,Z1500,Z2425,Z3875⟩,⟨Z500,Z1763,Z2689,Z3972⟩,⟨Z784,(R u37 Z1961 37),Z3105,(R Z4064 u91 91)⟩,⟨(R u85 Z1104 85),(R (R Z2191 u44 44) u59 59),Z3635,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1569,(R Z2485 u80 80),Z3906⟩,⟨Z533,Z1801,(R u62 Z2770 62),Z3996⟩,⟨Z920,Z2009,(R (R Z3234 u59 59) u64 64),Z4103⟩,⟨(R u85 Z1166 85),(R Z2299 u46 46),Z3710,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1180,(R u101 Z2320 101),Z3719⟩,⟨Z343,(R u96 Z1583 96),Z2511,Z3917⟩,⟨Z547,Z1814,(R u56 Z2812 56),Z4001⟩,⟨Z927,Z2022,Z3258,Z4109⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1280 121),Z2385,Z3775⟩,⟨(R u65 Z437 65),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R Z2593 u122 122),Z3934⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z1870 u108 108),(R u56 Z2872 56),(R Z4026 u20 20)⟩,⟨Z1021,(R Z2063 u120 120),Z3331,Z4136⟩⟩,⟨⟨(R u65 Z125 65),(R Z1367 u59 59),Z2406,Z3858⟩,⟨Z480,Z1737,(R u60 Z2649 60),Z3960⟩,⟨(R Z719 u80 80),(R u101 Z1932 101),(R u121 Z2939 121),Z4049⟩,⟨(R u85 Z1066 85),(R (R Z2141 u44 44) u58 58),Z3519,(R u85 Z1066 85)⟩⟩,⟨⟨Z179,(R u62 Z1520 62),Z2435,Z3882⟩,⟨Z505,Z1774,(R u37 (R u21 Z2716 21) 37),(R Z3982 u20 20)⟩,⟨(R Z798 u32 32),(R u37 Z1974 37),(R u121 Z3143 121),Z4083⟩,⟨(R u85 Z1109 85),Z2215,Z3653,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1203 u20 20) u32 32),Z2362,Z3739⟩,⟨(R Z352 u69 69),Z1595,Z2547,Z3921⟩,⟨(R Z562 u91 91),(R Z1839 u44 44),Z2823,Z4006⟩,⟨Z936,(R u56 Z2030 56),Z3262,Z4116⟩⟩,⟨⟨(R u65 Z71 65),(R u28 Z1300 28),Z2389,Z3784⟩,⟨(R u65 Z446 65),(R u37 (R u1 Z1677 1) 37),(R Z2615 u59 59),Z3942⟩,⟨Z647,(R u101 Z1890 101),(R (R u56 Z2884 56) u64 64),(R Z4033 u20 20)⟩,⟨Z1031,(R u57 Z2074 57),Z3339,Z4147⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1449 21),Z2414,Z3862⟩,⟨Z491,Z1753,(R u60 (R u56 Z2658 56) 60),Z3964⟩,⟨Z768,(R u101 Z1936 101),(R u121 Z2943 121),(R Z4054 u91 91)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2166 u108 108) u122 122),Z3546,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z184,Z1532,(R (R Z2459 u46 46) u64 64),Z3896⟩,⟨Z518,Z1785,(R u101 (R u85 Z2742 85) 101),(R Z3986 u91 91)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1987 101),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),Z4087⟩,⟨(R u21 Z1130 21),(R Z2219 u108 108),Z3663,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1220,Z2373,Z3759⟩,⟨(R Z400 u80 80),(R u96 Z1636 96),(R Z2565 u58 58),Z3926⟩,⟨Z576,Z1845,Z2850,(R Z4017 u20 20)⟩,⟨(R Z957 u20 20),Z2046,Z3317,Z4123⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1336 u92 92) u122 122),Z2394,Z3827⟩,⟨Z463,(R u101 (R u65 Z1703 65) 101),Z2641,Z3947⟩,⟨(R Z670 u69 69),(R u101 Z1895 101),(R u57 Z2925 57),Z4038⟩,⟨(R Z1039 u92 92),(R u121 Z2096 121),Z3415,Z4161⟩⟩,⟨⟨Z159,(R u85 Z1490 85),Z2420,Z3868⟩,⟨Z497,Z1758,Z2676,Z3969⟩,⟨(R Z774 u80 80),(R u101 Z1941 101),(R u121 Z3037 121),(R Z4058 u91 91)⟩,⟨(R u21 Z1081 21),Z2170,Z3598,(R u21 Z1081 21)⟩⟩,⟨⟨Z284,Z1543,Z2475,Z3901⟩,⟨Z530,Z1797,(R u62 (R u56 Z2764 56) 62),Z3993⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1997 101),Z3231,Z4092⟩,⟨(R u21 Z1144 21),Z2276,Z3680,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1248 57),(R Z2380 u126 126),Z3764⟩,⟨Z406,(R u96 (R Z1654 u92 92) 96),(R Z2588 u122 122),Z3930⟩,⟨(R (R Z613 u80 80) u108 108),(R Z1866 u108 108),(R Z2856 u120 120),(R Z4022 u20 20)⟩,⟨(R Z983 u91 91),(R Z2058 u120 120),Z3322,Z4127⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1340 u92 92) u122 122),Z2400,Z3833⟩,⟨Z475,Z1724,Z2645,Z3951⟩,⟨Z703,(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121),Z4042⟩,⟨(R u85 Z1060 85),Z2112,Z3491,(R u85 Z1060 85)⟩⟩,⟨⟨Z175,(R u62 Z1507 62),Z2426,Z3876⟩,⟨Z501,Z1765,(R (R Z2694 u120 120) u124 124),Z3973⟩,⟨Z786,(R u37 Z1969 37),(R u62 (R u57 Z3106 57) 62),Z4079⟩,⟨(R u85 Z1105 85),(R (R Z2193 u44 44) u59 59),Z3644,(R u85 Z1105 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1571,(R (R Z2486 u80 80) u108 108),Z3907⟩,⟨Z539,Z1808,(R u62 Z2771 62),Z3997⟩,⟨Z922,Z2011,(R (R Z3236 u59 59) u64 64),Z4104⟩,⟨(R u85 Z1167 85),(R u101 Z2304 101),Z3712,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1182,Z2325,Z3722⟩,⟨Z344,(R u96 Z1587 96),(R u121 Z2516 121),Z3918⟩,⟨Z551,Z1817,(R u56 Z2813 56),Z4002⟩,⟨Z929,(R u56 Z2025 56),Z3259,Z4113⟩⟩,⟨⟨(R u65 Z68 65),Z1288,Z2386,Z3776⟩,⟨(R u65 Z440 65),Z1659,Z2594,Z3935⟩,⟨Z622,(R u37 Z1873 37),(R u56 Z2875 56),(R Z4027 u20 20)⟩,⟨Z1022,Z2064,Z3333,Z4140⟩⟩,⟨⟨(R u65 Z126 65),(R u60 (R u28 Z1398 28) 60),Z2409,Z3859⟩,⟨Z486,Z1749,(R u60 (R u56 Z2652 56) 60),Z3961⟩,⟨(R Z720 u80 80),(R u101 Z1933 101),(R u121 Z2940 121),(R Z4051 u91 91)⟩,⟨(R u85 Z1068 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3521,(R u85 Z1068 85)⟩⟩,⟨⟨Z181,(R Z1521 u32 32),Z2444,Z3883⟩,⟨Z506,Z1775,(R u37 (R u21 Z2719 21) 37),Z3983⟩,⟨Z830,Z1983,(R u121 Z3144 121),Z4084⟩,⟨(R u85 Z1111 85),Z2216,Z3656,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1213 96),Z2366,Z3752⟩,⟨Z353,Z1599,Z2560,(R Z3922 u20 20)⟩,⟨(R Z564 u91 91),(R Z1842 u44 44),Z2824,Z4008⟩,⟨Z954,(R u56 Z2031 56),Z3263,Z4117⟩⟩,⟨⟨Z87,Z1305,Z2390,Z3824⟩,⟨(R u65 Z447 65),(R u37 (R u1 Z1678 1) 37),(R Z2616 u59 59),(R Z3943 u20 20)⟩,⟨Z648,(R u101 Z1891 101),(R (R u56 Z2885 56) u64 64),(R Z4034 u91 91)⟩,⟨Z1034,(R u57 Z2076 57),Z3341,Z4149⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1456 21),Z2415,Z3863⟩,⟨Z492,Z1754,(R u56 Z2659 56),(R Z3965 u91 91)⟩,⟨(R Z771 u80 80),(R u101 Z1937 101),(R u121 Z2944 121),(R Z4055 u91 91)⟩,⟨(R u21 Z1077 21),(R (R Z2167 u108 108) u122 122),Z3566,(R u21 Z1077 21)⟩⟩,⟨⟨Z185,(R u96 Z1537 96),(R (R Z2460 u44 44) u64 64),Z3897⟩,⟨Z519,Z1787,(R u101 (R u85 Z2745 85) 101),Z3990⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1988 101),(R u62 (R (R Z3183 u46 46) u58 58) 62),Z4088⟩,⟨(R u21 Z1131 21),(R Z2220 u108 108),Z3665,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1222 96),(R Z2376 u126 126),Z3760⟩,⟨(R Z401 u80 80),(R u96 Z1641 96),(R Z2567 u58 58),Z3927⟩,⟨(R u28 Z582 28),Z1850,Z2852,(R (R Z4018 u20 20) u91 91)⟩,⟨Z968,Z2048,Z3318,Z4124⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1337 u92 92) u122 122),Z2395,Z3828⟩,⟨Z466,(R u101 (R u65 Z1704 65) 101),Z2642,Z3948⟩,⟨Z671,(R u101 Z1896 101),(R u57 Z2926 57),Z4039⟩,⟨(R Z1040 u92 92),(R u121 Z2100 121),Z3424,(R Z1040 u92 92)⟩⟩,⟨⟨(R Z162 u20 20),(R u85 Z1493 85),Z2421,Z3873⟩,⟨Z498,Z1760,Z2677,Z3970⟩,⟨(R Z775 u80 80),Z1958,(R u121 Z3039 121),(R Z4059 u91 91)⟩,⟨(R u21 Z1085 21),Z2181,Z3613,(R u21 Z1085 21)⟩⟩,⟨⟨Z285,Z1553,(R (R Z2483 u80 80) u108 108),(R Z3902 u91 91)⟩,⟨Z531,Z1799,(R u62 (R u56 Z2767 56) 62),Z3994⟩,⟨Z883,(R u101 Z1998 101),(R (R Z3232 u59 59) u64 64),Z4094⟩,⟨(R u85 Z1156 85),(R u37 Z2287 37),Z3707,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1251 57),(R Z2381 u126 126),Z3769⟩,⟨(R u1 Z408 1),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R Z2589 u122 122),Z3931⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z1867,(R u56 Z2862 56),(R Z4023 u20 20)⟩,⟨(R Z988 u91 91),(R Z2060 u120 120),Z3325,Z4128⟩⟩,⟨⟨(R u65 Z116 65),(R u28 Z1346 28),Z2401,Z3835⟩,⟨Z477,Z1726,Z2646,Z3952⟩,⟨Z706,(R u37 Z1906 37),(R u121 Z2936 121),Z4043⟩,⟨(R u85 Z1061 85),Z2117,Z3496,(R u85 Z1061 85)⟩⟩,⟨⟨Z176,(R u62 Z1510 62),Z2427,Z3878⟩,⟨Z502,Z1770,(R (R Z2698 u120 120) u124 124),Z3976⟩,⟨Z790,(R u37 Z1970 37),(R u62 (R u57 Z3111 57) 62),Z4080⟩,⟨(R u85 Z1106 85),(R (R Z2194 u44 44) u59 59),Z3645,(R u85 Z1106 85)⟩⟩,⟨⟨Z331,Z1572,(R (R Z2487 u80 80) u108 108),Z3908⟩,⟨Z542,Z1809,(R (R Z2803 u120 120) u126 126),Z3998⟩,⟨Z923,Z2016,Z3245,Z4106⟩,⟨(R u85 Z1168 85),(R u101 Z2307 101),Z3713,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
