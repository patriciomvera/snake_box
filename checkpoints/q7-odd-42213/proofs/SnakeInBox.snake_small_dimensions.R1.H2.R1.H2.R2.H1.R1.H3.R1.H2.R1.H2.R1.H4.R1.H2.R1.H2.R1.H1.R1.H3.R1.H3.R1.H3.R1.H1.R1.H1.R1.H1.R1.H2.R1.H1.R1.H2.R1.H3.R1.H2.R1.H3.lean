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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033761888) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876603) (lf 1008921229322191048) (lf 1720444884026638398)) (node (node (lf 112710479126669) (lf 14227955796) (lf 112710479126669) (lf 112710479126669)) (lf 4094074917) (lf 12839366270349736509468) (lf 3227961)) (node (lf 47830433718291) (lf 17248526513) (lf 1892455) (lf 3482023)) (node (lf 86441664369572614550765582) (lf 128107132035269) (lf 8523735087) (lf 10469425180))) (node (node (node (lf 10000343173) (lf 12080472116) (lf 10000343173) (lf 10000343173)) (lf 4094009381) (lf 8043744303020015894674) (lf 3162371)) (node (node (lf 936845489248239752) (lf 126459138850916) (lf 936845489248239752) (lf 936845489248239752)) (lf 3691421721) (lf 105784551419033653416149022) (lf 3162443)) (node (lf 118208171532435) (lf 1613893) (lf 1908841) (lf 3391869)) (node (lf 53328528777233) (lf 1794243) (lf 1657384043480219696) (lf 98966650126366))) (node (node (node (lf 10134560903) (lf 13422362691) (lf 10134560903) (lf 10134560903)) (lf 7449468967) (lf 12617996332616565440534) (lf 3178773)) (node (lf 29138736029715) (lf 4094124061) (lf 140202699579551) (lf 3539287)) (node (lf 84122707067016) (lf 7822338331541218279556) (lf 128108608430249) (lf 9664118800)) (node (lf 10773348923200854310916) (lf 7449747535) (lf 1728691) (lf 12080930868))) (node (node (node (lf 92919001325703) (lf 16644595832) (lf 92919001325703) (lf 92919001325703)) (lf 11879702673) (lf 6510305365) (lf 3326247)) (node (lf 99516339626131) (lf 69823216705567) (lf 6913040483) (lf 3424613)) (node (lf 981871590655615122) (lf 118210990497927) (lf 1925347) (lf 13087473688)) (node (lf 127005338443943) (lf 8781650092566125265038) (lf 1040507) (lf 15435874339)))) (node (node (node (node (lf 1597573) (lf 1925288) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 1008921229187940496) (lf 140204310257855)) (node (node (lf 25840603766799) (lf 123159664394326) (lf 25840603766799) (lf 25840603766799)) (lf 103915996995733) (lf 53332690001999) (lf 3547567)) (node (lf 47832447000599) (lf 140750240579760) (lf 13208364209916567371846) (lf 3424627)) (node (lf 855771350710796430) (lf 8560226109437932765320) (lf 140203773452495) (lf 116558702215196))) (node (node (node (lf 13221601413) (lf 548918) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 1531270608053633044) (lf 3252619)) (node (node (lf 10134659219) (lf 139653278580836) (lf 10134659219) (lf 10134659219)) (lf 171531867422744) (lf 140202833862875) (lf 3342667)) (node (lf 963857191810515078) (lf 46734143692805) (lf 8121032807) (lf 3506557)) (node (lf 319523) (lf 663629) (lf 811091) (lf 109961766567966))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 16040468655) (lf 999917328870719638) (lf 3473689)) (node (lf 46731190542357) (lf 11658617006051033448476) (lf 9371950412022486253726) (lf 3318163)) (node (lf 10268868744) (lf 47834058006599) (lf 136904835670185) (lf 126453501706256)) (node (lf 125906229469349) (lf 7449862223) (lf 16712130775) (lf 1335363))) (node (node (node (lf 92918464454789) (lf 117661166649416) (lf 92918464454789) (lf 92918464454789)) (lf 797232803100295312) (lf 6107602973) (lf 3309867)) (node (lf 99516339658901) (lf 11732412989545260630046) (lf 1876069) (lf 3408231)) (node (lf 4093878299) (lf 127007486173319) (lf 7315693645) (lf 123155503644696)) (node (lf 92919941079177) (lf 6510223439) (lf 17114816731) (lf 1925283)))) (node (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 5704933395) (lf 9445881521099197104318)) (node (node (lf 96217938911367) (lf 136353804124246) (lf 96217938911367) (lf 96217938911367)) (lf 103366241058964) (lf 69825498701855) (lf 3211591)) (node (lf 47832447049751) (lf 565315) (lf 13208364209366475784230) (lf 3424633)) (node (lf 999903581552427150) (lf 12175328519692063703106) (lf 1076488969238724782) (lf 126454307012636))) (node (node (node (lf 7231862348606289805445) (lf 14362001462) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906349229) (lf 117112082825364) (lf 3350935)) (node (node (lf 10403111059) (lf 16643981419) (lf 10403111059) (lf 10403111059)) (lf 12819341499) (lf 123710025162911) (lf 3473749)) (node (lf 2214797335) (lf 117111747322053) (lf 7047258185) (lf 3408255)) (node (lf 1368227) (lf 15906513101) (lf 2056439) (lf 125354929586206))) (node (node (node (lf 1122313) (lf 15301640259) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 9076798001593970114710) (lf 3522847)) (node (lf 29139004465157) (lf 12685058221) (lf 1585320401457250336) (lf 3473761)) (node (lf 32437673615379) (lf 56629748359175) (lf 1117020815994978472) (lf 85772107743256)) (node (lf 8412490009117514285188) (lf 14966989007) (lf 2039929) (lf 14227767331))) (node (node (node (lf 92919001391241) (lf 13422649416) (lf 92919001391241) (lf 92919001391241)) (lf 3959873587) (lf 6510256157) (lf 3326257)) (node (lf 117110136316053) (lf 17114325167) (lf 13134550210374361710628) (lf 3211631)) (node (lf 103364630364308) (lf 8486466157489704943750) (lf 7315693645) (lf 15771828248)) (node (lf 128104447385737) (lf 53331750363153) (lf 892989) (lf 17046986878)))) (node (node (node (node (lf 1409359877) (lf 117659824472116) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 14698586323) (lf 17249067257)) (node (node (lf 26940249612297) (lf 15033262176) (lf 26940249612297) (lf 26940249612297)) (lf 34638307680295) (lf 69825364418639) (lf 3424585)) (node (lf 118207768879251) (lf 1614019) (lf 8781695141208057757862) (lf 3539321)) (node (lf 53328528793625) (lf 1925325) (lf 1657385143260479568) (lf 139648446742556))) (node (node (node (lf 2617434119) (lf 876598) (lf 2617434119) (lf 2617434119)) (lf 4228259887) (lf 1540282755446358086) (lf 3326221)) (node (node (lf 14161240211) (lf 139654620758136) (lf 14161240211) (lf 14161240211)) (lf 16845856923) (lf 140202699612375) (lf 3408215)) (node (lf 2214797321) (lf 125907571875973) (lf 128108608659657) (lf 3539327)) (node (lf 55528894341157) (lf 15906480269) (lf 2056419) (lf 139648580960286))) (node (node (node (lf 40133852209157) (lf 1925187) (lf 40133852209157) (lf 40133852209157)) (lf 1450033) (lf 16846151899) (lf 3326245)) (node (lf 83417800140907063963435012) (lf 851282596235411612) (lf 140752589668560) (lf 3228003)) (node (lf 102815008792731) (lf 98531217785703672605851654) (lf 876643) (lf 11275534360)) (node (lf 56628540137479) (lf 13893165199) (lf 17181909238) (lf 15033172003))) (node (node (node (lf 15944059559941) (lf 117661971955796) (lf 15944059559941) (lf 15944059559941)) (lf 12148170899) (lf 696397) (lf 3391797)) (node (lf 117110136283269) (lf 1144019321196232862) (lf 1062977070778040484) (lf 3375473)) (node (lf 34636831121431) (lf 12101532526851584983048) (lf 8523735143) (lf 10469269532)) (node (lf 1044928033423917192) (lf 123709085573265) (lf 69826438225983) (lf 1597608))))) (node (node (node (node (node (lf 1106053) (lf 15302197348) (lf 1106053) (lf 1106053)) (lf 10994736881380318609442) (lf 941365585509941392) (lf 141304358985967)) (node (node (lf 95118293049477) (lf 15772319828) (lf 95118293049477) (lf 95118293049477)) (lf 4094074901) (lf 1826911) (lf 3178813)) (node (lf 30238650343447) (lf 12752224432) (lf 57731273482279) (lf 3539313)) (node (lf 87421577519247) (lf 128107132035209) (lf 69826438291535) (lf 10469531676))) (node (node (node (lf 11074084997) (lf 15772057652) (lf 11074084997) (lf 11074084997)) (lf 7315365933) (lf 1744981) (lf 3187075)) (node (node (lf 1204243) (lf 15301697636) (lf 1204243) (lf 1204243)) (lf 8120623157) (lf 105785658228184424664121374) (lf 3195211)) (node (lf 118208171532423) (lf 46734412161093) (lf 7047274597) (lf 3416479)) (node (lf 53328528744465) (lf 1925339) (lf 1007715) (lf 10603642910))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 122609976533143) (lf 3277079)) (node (lf 46730922074131) (lf 4094074925) (lf 140202699514015) (lf 3178845)) (node (lf 10268885140) (lf 8412634141899923931268) (lf 136904835899593) (lf 13087408144)) (node (lf 99517413531813) (lf 6375989319) (lf 1126035161941164210) (lf 442403))) (node (node (node (lf 110511187370119) (lf 17046683715) (lf 110511187370119) (lf 110511187370119)) (lf 11879686313) (lf 794715) (lf 3162411)) (node (lf 117108525670547) (lf 69823216672815) (lf 106993846205060452603936802) (lf 3457381)) (node (lf 981886983818403986) (lf 127007083520135) (lf 2056427) (lf 109961363914776)) (node (lf 127004935774343) (lf 1712209) (lf 1007675) (lf 15436374118)))) (node (node (node (node (lf 1204359) (lf 16644374648) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 1728595) (lf 9445881521099734106334)) (node (node (lf 87420906365063) (lf 125358687682646) (lf 87420906365063) (lf 87420906365063)) (lf 103366241173668) (lf 69825498701911) (lf 3178821)) (node (lf 47830836371475) (lf 17181425840) (lf 13208364209916567371814) (lf 3252619)) (node (lf 999886538786652302) (lf 1044945627757707400) (lf 140203773452463) (lf 117658213859356))) (node (node (node (lf 11074183301) (lf 1597494) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 14295908548) (lf 3260675)) (node (node (lf 10403094675) (lf 15772467302) (lf 10403094675) (lf 10403094675)) (lf 4228358203) (lf 123710025195679) (lf 3359055)) (node (lf 1253401) (lf 55530236715013) (lf 7047274569) (lf 3539325)) (node (lf 417827) (lf 630853) (lf 811059) (lf 116558836432926))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (lf 12819226791) (lf 1108007568553951382) (lf 3522841)) (node (lf 29138736029701) (lf 12685107381) (lf 1843297) (lf 3375457)) (node (lf 1269787) (lf 56630151028807) (lf 1117020816129425608) (lf 15771762704)) (node (lf 125905424130181) (lf 7449731087) (lf 17114783975) (lf 1597603))) (node (node (node (lf 92919001325701) (lf 123158724870216) (lf 92919001325701) (lf 92919001325701)) (lf 1466419) (lf 745501) (lf 3326251)) (node (lf 117108525703317) (lf 12819325087) (lf 59930162520133) (lf 3424615)) (node (lf 4093911069) (lf 127008023044231) (lf 7315693613) (lf 125354526933016)) (node (lf 128104984289447) (lf 5436448841) (lf 17114816699) (lf 16643981347)))) (node (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 6107619411) (lf 9445881518900173848766)) (node (node (lf 113811198828687) (lf 139652339056726) (lf 113811198828687) (lf 113811198828687)) (lf 4228309031) (lf 69825364451415) (lf 3227975)) (node (lf 47832446984199) (lf 581699) (lf 128108608413863) (lf 3449251)) (node (lf 18144022470681) (lf 1695949) (lf 1144045712696787118) (lf 10469859356))) (node (node (node (lf 1105927) (lf 15033172022) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 14295793812) (lf 3391749)) (node (node (lf 12013723795) (lf 16644923512) (lf 12013723795) (lf 12013723795)) (lf 12685107355) (lf 140202833862863) (lf 3490133)) (node (lf 1677910025) (lf 125907840344261) (lf 66527500738633) (lf 3441023)) (node (lf 1466531) (lf 14027432077) (lf 2023651) (lf 126454441230366))) (node (node (node (lf 40133315338247) (lf 15302418532) (lf 40133315338247) (lf 40133315338247)) (lf 16040583343) (lf 778331) (lf 3178789)) (node (lf 46731190509573) (lf 12685058205) (lf 141302345490641) (lf 3490145)) (node (lf 10404369013426501156891) (lf 56630687948871) (lf 1925227) (lf 86871619387416)) (node (lf 8412526040113556504708) (lf 16040730831) (lf 25233924200) (lf 14228414548))) (node (node (node (lf 110511187435657) (lf 15772221512) (lf 110511187435657) (lf 110511187435657)) (lf 3691405331) (lf 794701) (lf 3277107)) (node (lf 99516339626117) (lf 17114325151) (lf 13134568224772871192612) (lf 3285391)) (node (lf 103364630364300) (lf 1646665) (lf 7315693613) (lf 136349643374616)) (node (lf 128104984289417) (lf 5436416017) (lf 208915397443644) (lf 12080971828)))) (node (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 14295916691) (lf 17249067233)) (node (node (lf 792713258540826760) (lf 15772418144) (lf 792713258540826760) (lf 792713258540826760)) (lf 34638307680279) (lf 52232641437727) (lf 3457353)) (node (lf 87421443301511) (lf 1630403) (lf 9076843046387410583718) (lf 3187075)) (node (lf 53328528793617) (lf 1695939) (lf 1657385143260479536) (lf 10603487262))) (node (node (node (lf 4764917767) (lf 1925174) (lf 4764917767) (lf 4764917767)) (lf 7449485359) (lf 1540282755446358038) (lf 3358995)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 140202699612319) (lf 3424599)) (node (lf 10330320810210796666888) (lf 125908377247941) (lf 128108608659625) (lf 83572547584016)) (node (lf 55528894275589) (lf 1695823) (lf 2056403) (lf 1376291))) (node (node (node (lf 40133852274697) (lf 1597547) (lf 40133852274697) (lf 40133852274697)) (lf 3288719377) (lf 14967070875) (lf 3211559)) (node (lf 86321931657363) (lf 1564735) (lf 140752589668560) (lf 3309923)) (node (lf 120407194837147) (lf 98531217821735768159698950) (lf 1007723) (lf 98966247473176)) (node (lf 10846928735012479320070) (lf 16040845519) (lf 16712122600) (lf 15033720928))) (node (node (node (lf 9887797121271134814221) (lf 123159530176596) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12550824083) (lf 5704884253) (lf 3522869)) (node (lf 6641530511650192507012) (lf 12819341489) (lf 1044961022799544484) (lf 3408241)) (node (lf 86440483642843358226989070) (lf 12101532530700077023240) (lf 7449927759) (lf 10940022812)) (node (lf 1044931881915957384) (lf 123709085556937) (lf 1720444884832075870) (lf 13423149128))))) (node (node (node (node (node (lf 1204357) (lf 15436415078) (lf 1204357) (lf 1204357)) (lf 1433773) (lf 1008921229322190992) (lf 141304358985951)) (node (node (lf 112710479093893) (lf 136353669906516) (lf 112710479093893) (lf 112710479093893)) (lf 3557072917) (lf 53332690034775) (lf 3309887)) (node (lf 47830836387863) (lf 140750240579760) (lf 61029808365639) (lf 3359091)) (node (lf 122606218076311) (lf 1044949476249747652) (lf 69826438291503) (lf 13087506460))) (node (node (node (lf 13221568645) (lf 136351522422836) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 5704933445) (lf 3195139)) (node (node (lf 1543675923) (lf 15772450916) (lf 1543675923) (lf 1543675923)) (lf 8120623129) (lf 105785658223678075989245982) (lf 3244363)) (node (lf 711652314142883974) (lf 55530505183301) (lf 66527500755045) (lf 3441021)) (node (lf 1335331) (lf 1053962173398220994) (lf 1007699) (lf 10603749406))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 135804653068439) (lf 3375385)) (node (lf 46732801122323) (lf 4094074909) (lf 8265145767599913156766) (lf 3342685)) (node (lf 84122707067016) (lf 8412670172895966150788) (lf 136904835899561) (lf 109960827043856)) (node (lf 125905692598437) (lf 7449731143) (lf 17114800375) (lf 1335350))) (node (node (node (lf 110512261111943) (lf 17047249022) (lf 110512261111943) (lf 110512261111943)) (lf 11879686289) (lf 6510305309) (lf 3195179)) (node (lf 117110136283283) (lf 69823216672799) (lf 15504023779) (lf 3506533)) (node (lf 981886983952621714) (lf 127008023109831) (lf 1941613) (lf 116558433779736)) (node (lf 1035923583015338118) (lf 53331750412361) (lf 8523833435) (lf 1925155)))) (node (node (node (node (lf 1335431) (lf 17047027838) (lf 1335431) (lf 1335431)) (lf 1433763) (lf 5839167571) (lf 9445881521099734106302)) (node (node (lf 113809185431687) (lf 126458199326806) (lf 113809185431687) (lf 113809185431687)) (lf 103366241173652) (lf 53332690001951) (lf 3227973)) (node (lf 47832446984211) (lf 17181409456) (lf 13208337187768711561254) (lf 3375481)) (node (lf 999903581552459926) (lf 1044949476249747592) (lf 140203773255855) (lf 123155772080156))) (node (node (node (lf 13221666949) (lf 13422362678) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 14295908500) (lf 3293443)) (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (lf 4228341811) (lf 123710025162959) (lf 3375445)) (node (lf 13745439023113) (lf 97926090784102505085681668) (lf 66527500755017) (lf 3359103)) (node (lf 811043) (lf 893005) (lf 679987) (lf 117658348077086))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 1108003719927611542) (lf 3326235)) (node (lf 46730922074117) (lf 12685107357) (lf 6510338081) (lf 3408225)) (node (lf 17044376608787) (lf 56630687899719) (lf 1049465172316979368) (lf 136349106503696)) (node (lf 125906229502117) (lf 100949364644900102929432590) (lf 17114783959) (lf 13422362659))) (node (node (node (lf 110511187370117) (lf 125357748158536) (lf 110511187370117) (lf 110511187370117)) (lf 3691421747) (lf 6510256205) (lf 3178801)) (node (lf 99516071190661) (lf 17114325179) (lf 13134568226422340206660) (lf 3457383)) (node (lf 846763051944411276) (lf 7896134315035445444742) (lf 893005) (lf 126454038577176)) (node (lf 97318121808009) (lf 6510223437) (lf 1144052309766652090) (lf 16644333688)))) (node (node (node (node (lf 873787397950718084) (lf 109963242962996) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925307) (lf 5839151123) (lf 9408965512754617893054)) (node (node (lf 927837190414786694) (lf 125359358771296) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228309015) (lf 52232909938719) (lf 3375433)) (node (lf 84022336846697872777953286) (lf 680003) (lf 9076870068535266394310) (lf 3473785)) (node (lf 18144022470673) (lf 1679555) (lf 7315726385) (lf 15771861020))) (node (node (node (lf 1543577607) (lf 15301640246) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 1761367) (lf 3547567)) (node (node (lf 14161207443) (lf 17046683755) (lf 14161207443) (lf 14161207443)) (lf 12819325083) (lf 123710025097375) (lf 3539285)) (node (lf 2214797333) (lf 125908377215173) (lf 8121032777) (lf 3473791)) (node (lf 1859747) (lf 15906480325) (lf 2023635) (lf 15771877406))) (node (node (node (lf 40133852209159) (lf 15435874371) (lf 40133852209159) (lf 40133852209159)) (lf 16040452239) (lf 745555) (lf 3227941)) (node (lf 46732801187861) (lf 12684992669) (lf 15101313232) (lf 3514795)) (node (lf 10404369013426366930962) (lf 56630687883271) (lf 893035) (lf 10200834072)) (node (lf 1368103) (lf 14966972615) (lf 141303956300009) (lf 14362001443))) (node (node (node (lf 110512261177481) (lf 136352864600136) (lf 110512261177481) (lf 110512261177481)) (lf 92484965266054652776169490) (lf 6510190621) (lf 3309875)) (node (lf 117108525670533) (lf 140200551866527) (lf 13134568226422339960868) (lf 3309935)) (node (lf 103364630315148) (lf 44535120453701) (lf 130307833036972) (lf 139648178307096)) (node (lf 792726454291169416) (lf 6510223377) (lf 2089087) (lf 1376310)))) (node (node (node (node (lf 4630814725) (lf 125356405981236) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 14698602707) (lf 17249018081)) (node (node (lf 936845489248256140) (lf 136354475212896) (lf 936845489248256140) (lf 936845489248256140)) (lf 34638307581975) (lf 69825364418591) (lf 3490121)) (node (lf 118208171548823) (lf 1728707) (lf 9076870068535266164902) (lf 3219847)) (node (lf 18143888220177) (lf 1794255) (lf 1657385143260282928) (lf 10940039198))) (node (node (node (lf 4765048839) (lf 16643981366) (lf 4765048839) (lf 4765048839)) (lf 4228243495) (lf 1540278906820018198) (lf 3490067)) (node (lf 1220629) (lf 1548349) (lf 140202699579599) (lf 3473751)) (node (lf 84122774184073) (lf 117111747289221) (lf 136904835915977) (lf 10939924496)) (node (lf 10773132750418740527108) (lf 5436465223) (lf 1859795) (lf 1376419))) (node (node (node (lf 84122371432583) (lf 1925315) (lf 84122371432583) (lf 84122371432583)) (lf 1369121227842879504) (lf 14698569883) (lf 3227943)) (node (lf 99516071190675) (lf 34638576148511) (lf 17181712592) (lf 3375461)) (node (lf 120407060603027) (lf 118211393167559) (lf 1941739) (lf 10200989720)) (node (lf 10847144907794593103878) (lf 14966972559) (lf 17181909224) (lf 15301640227))) (node (node (node (lf 86321394720901) (lf 125358553464916) (lf 86321394720901) (lf 86321394720901)) (lf 1482805) (lf 696349) (lf 3408183)) (node (lf 7822230220957683957892) (lf 17248542909) (lf 1062975421309026468) (lf 3441009)) (node (lf 86441664234464075638292494) (lf 12101532530700077006856) (lf 7449927727) (lf 11275567132)) (node (lf 1044931881915941000) (lf 123709085556881) (lf 1720444884832075838) (lf 14228455508))))) (node (node (node (node (node (lf 1335429) (lf 1376363) (lf 1335429) (lf 1335429)) (lf 1417379) (lf 1008921229322158224) (lf 141304358953199)) (node (node (lf 918828891648401540) (lf 139652204838996) (lf 918828891648401540) (lf 918828891648401540)) (lf 11363464594523139899412) (lf 69825498701915) (lf 3350935)) (node (lf 47830433718279) (lf 17181425852) (lf 56631493189671) (lf 3391859)) (node (lf 122606218043535) (lf 936859236700815496) (lf 110621361574202983892762670) (lf 109961632350236))) (node (node (node (lf 10000375941) (lf 139650057355316) (lf 10000375941) (lf 10000375941)) (lf 12685025453) (lf 5704818709) (lf 3227907)) (node (node (lf 82814444134824463330082835) (lf 136354743648356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8120606745) (lf 123710025195735) (lf 3293515)) (node (lf 963853893275631750) (lf 55531042054213) (lf 57731273498697) (lf 3473789)) (node (lf 303139) (lf 5436448837) (lf 1007667) (lf 13087522846))) (node (node (node (lf 10134610055) (lf 14228676692) (lf 10134610055) (lf 10134610055)) (lf 12819243183) (lf 1108007568553951430) (lf 3408153)) (node (lf 15944596496389) (lf 4094009373) (lf 9371954918371161129118) (lf 3211615)) (node (lf 10268885128) (lf 1630279) (lf 128108474212521) (lf 117657408552976)) (node (lf 99517145063557) (lf 5302181903) (lf 16712130791) (lf 1597475))) (node (node (node (lf 84122371432581) (lf 116561655005256) (lf 84122371432581) (lf 84122371432581)) (lf 11879653521) (lf 745557) (lf 3244331)) (node (lf 86321931657349) (lf 69823216607263) (lf 8634112179769926238370) (lf 3359079)) (node (lf 1286173) (lf 118211393151111) (lf 893029) (lf 117657945423896)) (node (lf 97318121824421) (lf 5436465225) (lf 8523833403) (lf 1335403)))) (node (node (node (node (lf 1597575) (lf 12080037940) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 6107603027) (lf 9445881521099733975230)) (node (node (lf 96217938927759) (lf 15772336214) (lf 96217938927759) (lf 96217938927759)) (lf 99517749035156) (lf 69825498701903) (lf 3293509)) (node (lf 47830836371463) (lf 1597507) (lf 13208364209916567142438) (lf 3408249)) (node (lf 999903581552459918) (lf 1044949476249731208) (lf 1144045712696983758) (lf 125354795368476))) (node (node (node (lf 13221798021) (lf 14227767350) (lf 13221798021) (lf 13221798021)) (lf 12684992653) (lf 117112082825364) (lf 3326211)) (node (node (lf 14161191059) (lf 139653412798566) (lf 14161191059) (lf 14161191059)) (lf 8254906427) (lf 140202833862871) (lf 3391829)) (node (lf 18143619768329) (lf 97926681115943859833552900) (lf 8121032805) (lf 3383707)) (node (lf 1351843) (lf 14027432133) (lf 1666398938913718322) (lf 123155906297886))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 1108007568553853078) (lf 3408159)) (node (lf 46732801155093) (lf 103916399665309) (lf 6510223393) (lf 3440993)) (node (lf 32437673631771) (lf 47833655336967) (lf 1117020816129196200) (lf 139647641436176)) (node (lf 125906229436549) (lf 14027448519) (lf 16577781975) (lf 13423108168))) (node (node (node (lf 110512261111941) (lf 126457259802696) (lf 110512261111941) (lf 110512261111941)) (lf 3557187603) (lf 794709) (lf 3211569)) (node (lf 117108257235077) (lf 12819226783) (lf 13134568226422340206628) (lf 3506535)) (node (lf 86321998758028) (lf 8486430125394151096454) (lf 892973) (lf 10201423896)) (node (lf 128104984289445) (lf 6510223433) (lf 1007725) (lf 17046683683)))) (node (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (lf 1053944579064430754) (lf 14430150867) (lf 141304358969569)) (node (node (lf 927837191354310790) (lf 126458870415456) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691307031) (lf 69825364451359) (lf 3408201)) (node (lf 87421443301523) (lf 811075) (lf 9076870068535266394278) (lf 3506553)) (node (lf 53328528793629) (lf 1794253) (lf 7315529777) (lf 136349911810076))) (node (node (node (lf 4764852231) (lf 15435874358) (lf 4764852231) (lf 4764852231)) (lf 3288719399) (lf 52232641470535) (lf 3383707)) (node (node (lf 12013756563) (lf 17047576702) (lf 12013756563) (lf 12013756563)) (lf 12550824091) (lf 140202833862815) (lf 3359063)) (node (lf 1677893641) (lf 117111478853765) (lf 136904835916005) (lf 3506559)) (node (lf 1351717) (lf 13758931085) (lf 2023603) (lf 136350046027806))) (node (node (node (lf 40133315338245) (lf 15436636262) (lf 40133315338245) (lf 40133315338245)) (lf 8781505959783715618958) (lf 8255168603) (lf 3309861)) (node (lf 46732801122309) (lf 103915996946589) (lf 17181712606) (lf 3539297)) (node (lf 87421711769747) (lf 98530627489893313900199942) (lf 909419) (lf 10939990040)) (node (lf 56628540203047) (lf 16040714439) (lf 140754200477928) (lf 14362632278))) (node (node (node (lf 110512261243017) (lf 139651399532616) (lf 110512261243017) (lf 110512261243017)) (lf 12550840499) (lf 794653) (lf 3375413)) (node (lf 117110136348821) (lf 140200551768223) (lf 1062977070778040516) (lf 3342703)) (node (lf 1302559) (lf 12101532530700077023300) (lf 1957999) (lf 86871887822876)) (node (lf 1044931881915957412) (lf 123709085573321) (lf 69827243663455) (lf 1376323)))) (node (node (node (node (lf 78582687194285503361908741) (lf 126455917625396) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7315267629) (lf 14430134419) (lf 141304291852512)) (node (node (lf 936845489248256136) (lf 139653010145376) (lf 936845489248256136) (lf 936845489248256136)) (lf 11437260579116744491030) (lf 69825364353055) (lf 3539273)) (node (lf 118207768879239) (lf 1859779) (lf 9076870067985174806694) (lf 3375485)) (node (lf 53328528777241) (lf 1925327) (lf 1657385142991847472) (lf 11275583518))) (node (node (node (lf 9597689991) (lf 17046683702) (lf 9597689991) (lf 9597689991)) (lf 3154436111) (lf 1540282755446259734) (lf 3522835)) (node (lf 15944596496403) (lf 4094124085) (lf 122609976598687) (lf 3490135)) (node (lf 84122707067016) (lf 125908377182341) (lf 136904835915945) (lf 11275468816)) (node (lf 10773348927599370608674) (lf 6376005711) (lf 1859763) (lf 12080021539))) (node (node (node (lf 92918464454791) (lf 16643981379) (lf 92918464454791) (lf 92918464454791)) (lf 11879702697) (lf 1126021967331868826) (lf 3309863)) (node (lf 117108257235091) (lf 69823216705591) (lf 1859683) (lf 3391845)) (node (lf 837756402579759250) (lf 127008023060679) (lf 1958123) (lf 10201096216)) (node (lf 96218610196615) (lf 16040714383) (lf 2056315) (lf 15302156388))) (node (node (node (lf 95118293082253) (lf 126458065109076) (lf 95118293082253) (lf 95118293082253)) (lf 29140480991253) (lf 630813) (lf 3522871)) (node (lf 1237015) (lf 17248542897) (lf 1062977070777794724) (lf 3457393)) (node (lf 86441664369572614550798358) (lf 128106595147913) (lf 8523735119) (lf 98966515908636)) (node (lf 483373) (lf 123709085524113) (lf 1720444884831944766) (lf 14362673238))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20da45dc34d0871 0x71c14848bd8a52 0x17842ff48bf81e6 0x10ea461c2e51183) (w 0xbc410b48c5881a 0x16942ff42ed85da 0x23262a08388918f 0x1b7a465c61b09b9)) (q (w 0x233637d86df8e46 0xa32043c3b7010d 0x12f422348cf85a6 0x1cbc35b48d18b9a) (w 0x230a46ac69511a7 0x1c8c39048d78922 0x25612a80948e43 0x10ea46cc5790bf9))) (q (q (w 0x16ec21648db8b5a 0x237e2e6844a91bb 0x1c7c470c72f0e59 0x45c08d801491c7) (w 0x1034088843c91cb 0x11242da844e91cf 0x113e256835d0893 0x23a607c8337085d)) (q (w 0x85a475c7210df5 0x1422476c2eb05de 0x1cbc38648ef89c2 0x3c421648f18e5a) (w 0x23d62a485dc91e7 0x23de35b872f0d59 0x18de31b87050b5d 0x622382c71d0d45)))) (q (q (q (w 0x1cbc36548f985e6 0x134447ec72d11f7 0x98c0e181f491ff 0x23de47b84289203) (w 0x167a481c61b09ad 0x1c0435e49058a52 0x23d441649078dda 0x23d43cf4909907a)) (q (w 0x1aba485c7b70f52 0x151c27b490d8e46 0x23ee47d86b6921f 0x1b4a488c35f0a35) (w 0xd7c22646d38daa 0x24562f085fa9227 0x17ea48bc4b10895 0x246e21c89198b4a))) (q (q (w 0x17f248ec3310855 0x229410b491f8bc2 0x24860d781c30392 0x1c7a491c3610891) (w 0x3c43c449258e5e 0x16dc14649278efe 0x24ae13182169253 0x224a496c3310865)) (q (w 0x1fca497c5c50b92 0x2052498c7fd01e2 0x1be2499c86701e2 0x24de37389358e5e) (w 0x24e641280f11109 0x221a49dc0f10289 0x1a9a49ec82701e2 0x80c1c886690d92))))) (q (q (q (q (w 0x25062e485d8927f 0x3944a1c2790519 0xf1c1e5891a928b 0xf2e2a485da878f) (w 0xc2a48dc3610029 0x18c4335494785e6 0x105c216466b8406 0x252e17981909293)) (q (w 0x249c07480eb102d 0xe2c1d7838c924f 0x253e1128216929b 0x5233cc7230cf1) (w 0x1ac2430c7ed10c2 0x10a44a8c6e30e02 0x1daa4aac4f112a7 0x1b5435949578a5e))) (q (q (w 0x246e18d891a8d67 0x25660d781b103f1 0x248a4adc7130e21 0x12c4224495d894e) (w 0x258639786e692bf 0x19a410149638dba 0x25962e285d88cd3 0x17f449ac9350e59)) (q (w 0x15040f181fa92cf 0x98c0e181fc92d3 0x252e25b894a92d7 0x522463c8c70875) (w 0x1e9c00a496d81d2 0x47c08c87a78f3a 0x23943d6496f823a 0x25be4b787d71096)))) (q (q (q (w 0x211c3e988e50f55 0x25c6389872491cb 0x5224b9c5c70bb5 0x1bec2d0497580a2) (w 0x116430285ec92ef 0x17ca302c211041e 0x1864443497991c6 0x25f6073814892f7)) (q (w 0x13ea4bfc3b50ae9 0x144c4b94981866a 0x1aee38986ba8a27 0x261621c89838e66) (w 0x1b3c4c3c7130d31 0x262e268837b1313 0x15d24c6c70b0c4d 0x263e27b84fb045a))) (q (q (w 0x15d4114822d03f9 0x44c686a49323 0x1c2c352498d8722 0x26562d184ee9327) (w 0x1a5a4cbc48b0871 0x18ba4ccc6af0e46 0x8a44bf462f8c62 0x72427c81fd09f6)) (q (w 0x25fe2d484ec8c63 0x250a35fc6d50d7d 0x171c2eb499b81c2 0x267e1508830933b) (w 0x10e24d0c5671069 0xa8441749a3881a 0x269e2f58216934b 0x192a4d4c6d50d39)))))) (q (q (q (q (q (w 0xb54476464b8c6a 0x13424d5c30d0616 0x3243bf49ad87ea 0x18a43138000935f) (w 0x18a62b3886c8c4f 0x26c640a83271039 0x26ce41a83271059 0x85a33fc6350cfd)) (q (w 0x159c40149b583c2 0x26e60ac8172936f 0xdda31ac6350cf5 0x199c101467b87de) (w 0x26ee2d184ec8ccf 0x85a352c6a50721 0xb3c10b49bd8596 0x1c0437f42d785ae))) (q (q (w 0x117a4dfc6d10dff 0x17a425d815b82b6 0x270636f86968977 0x1a6a4e1c22b0519) (w 0x2716324869b8e02 0x10a24d7c0cf135d 0xfd43a249999332 0x169c2ff49c787de)) (q (w 0x272e48686469393 0x188631186210001 0x188e12c82bd0605 0x1e8a4d3c563134d) (w 0x12443d549cd820a 0x274605e842c939f 0x5c24e9c33f09f5 0x20c0ba49d582ae)))) (q (q (q (w 0x10fc47d84d08107 0x1ffc245880c91f7 0x2766084880e93af 0x10024edc3ef11f5) (w 0xece04f809b0766 0x170a200c4170895 0x17ca15bc2b9056e 0x4fa4eec56f0586)) (q (w 0x1c1436349df80a2 0x129625287058722 0x26f24f0c0770291 0x24d42cd49bd85a2) (w 0xa8441949e38bf6 0x13ec1da84f893cb 0x27a620b842e93cf 0xc324f5c72f0db9))) (q (q (w 0xa3401581d1044a 0x27be4b3859a93db 0x27c61a6849d087d 0x10f44f9c5a90a11) (w 0xc1c13089bc93eb 0x3243c049f78616 0xc3413282ec93f3 0x73447649fb860e)) (q (w 0x27b6145830713da 0x63a4fec3f306f5 0x23c04f49ff8126 0x280e2bc85fa9403) (w 0x167a396c9eb0e59 0x4ea502c5fb126a 0x1c4c39949cb9396 0x282630e85d8940f))))) (q (q (q (q (w 0x171c29b84e50a35 0x283603f81749417 0x10a2507c58b042d 0x272e0c980c91396) (w 0x1b82508c61d1281 0x284e2f9897192e2 0x129c2234a1589ea 0x107c2264a17883a)) (q (w 0xc3411282909433 0xb3416a82169437 0x287e25b860e943b 0x1b9a510c32109f9) (w 0x159c28585f3124a 0x241c21e46e789c2 0x74414549258a1e 0x4ea511c20904ee))) (q (q (w 0x1ba24e2c37b138a 0x6dc1484a258e46 0x28a61eb8592944f 0x24fa515c9c106f1) (w 0x1432516c5830b0a 0x23541bc4a2f8b52 0x28ce29e85da9463 0x166c51ac7130df9)) (q (w 0x259c2cf4a378dd6 0x14242d4844092cf 0x28de51b850a9473 0x1b9a51dc043028d) (w 0x28da51ec5e10af2 0x28de27085790ace 0x3b40a48023051d 0x290624e88c2947f)))) (q (q (q (w 0x166a4b1c96309dd 0x168c2844a43919a 0x23b416889ec948b 0x291e255816293db) (w 0x1b82524c3fb09b9 0x254427646e18e26 0x281e50386ea92a3 0x10e2502c5e11409)) (q (w 0x1c043764a4b8d7a 0x1abe51286ae8ddb 0x17ca512c06d12f9 0x159c50a4a4d8ace) (w 0x1c043714a15864e 0x51c01081428dc7 0x293e29b85da8e03 0x28d434c4a518b8e))) (q (q (w 0x23b4122830a8d33 0x23b2529c2d1137a 0x2956183830d04ca 0x295e130808f04ad) (w 0xb444de8a5311da 0x28bc21e4a5394aa 0x2966469870c945f 0x296e1a685d3087e)) (q (w 0x10ea52ec8f10ba5 0x103452fc5d314b2 0x298e0ac82ba94c3 0x2302532c9831189) (w 0x8c1484a6794ba 0x2f451340218042 0x29a62bc887e944f 0x2232535c49d14cd))))))) (q (q (q (q (q (q (w 0x1ada536c87f081a 0xc9c21e84f113d6 0x253a35bc4e1069a 0x2994520494f848e) (w 0x146a4f5c111093a 0xb4450d4a65808a 0x1b5434e837a9437 0x29be078842e8d3b)) (q (w 0x2802538c2f90605 0x16fc1454a018602 0xdf253ac4f914e7 0xfcc1be4a778642) (w 0x29ee2df828e94f3 0x253ec41714dd 0x172c28b462f8c5e 0x129c2244a7f89ca))) (q (q (w 0x2a0e25784489503 0x2a1615e82db060d 0x23b441f8a6b0f45 0x143a535c2db05da) (w 0x73c1474a87869a 0x167c34c837a9513 0x142a34cc3f30af2 0xd8c1c64a8b89c2)) (q (w 0x270e4e1828e951b 0x237a388ca350e21 0x1c3c2e94a35895e 0x140018128951f) (w 0x26664cc8378800b 0x1432548c5790b35 0x1d42549c34d09c2 0x2a5e1698a9588fa)))) (q (q (q (w 0x2a662bc834d1249 0xa3c217833503a1 0x2a76476830a9537 0x1cea375c7130dd5) (w 0x9244d34a9f87e6 0x2a8e24184d69543 0xb66102820f05b1 0x524552c025085d)) (q (w 0x2852553c5b501de 0x1a243284aa98bc2 0x2aae4bc88c08ca3 0x264e1c889930d19) (w 0x184630885b10c25 0x2302309c2790251 0xf7c04a4aad893a 0x21e0148086812b))) (q (q (w 0x163a2f6c5630bd9 0xc6c1b8458f8abe 0x16462af859086e3 0x139a1b7c31b06dd) (w 0xc6c1b644e7863e 0x108618e842086db 0xd021a2c3190689 0xc641a143418632)) (q (w 0x7960d881e48687 0x15d22c9c55f0b25 0x6bc0e845758aba 0x74e0d781d283a3) (w 0x253a557c5c90bb5 0x157c514494f835e 0x233e07488ce9453 0x7720edc1a903b5))))) (q (q (q (q (w 0x6ac13a41dd8352 0xcbe188832e84eb 0xd6a1abc31306ad 0xc4c1ac435b8626) (w 0x6f60d381bc86b3 0x161a196c3110659 0x156427145878aae 0x7060d381c089c7)) (q (w 0x25a20dfc1a7037d 0x171c519496980ca 0x2a4e2938a929467 0x26424f8c10513e1) (w 0x84c51149918aba 0x28de2918a369447 0x2aa251ec5231479 0x12641e34aa98a62))) (q (q (w 0x28562988a14878f 0x28b254cc52b1531 0x148c3734a2d8aae 0x1a6629586988dcf) (w 0x2535c83b14d5 0x1894000462d8c5a 0x631580008c4b 0x29a00fc633003d)) (q (w 0x18f4053462b8c76 0x29e31f80a68c67 0x80a31dc6630405 0x19cc13a42038cca) (w 0x9d633a82748c7b 0xe4231fc6a10721 0x1a9c1c846638d46 0xe4635483908ccb)))) (q (q (q (w 0x138a1e6c6ab0799 0x1b6c27146738db2 0x19d638385ae89c7 0x18aa2d7c7090b5d) (w 0x1cbc1e6462b8e5e 0x7e391801e879b 0x16ba33ac7230ce9 0x1b5431945af8e26)) (q (w 0x29e34480a68c67 0x18fa31dc71b0c75 0x1c74312463f8e36 0x80e38e82028c4b) (w 0x1952331c71d0cc5 0x1c2c32e46558e16 0x1a0638586808cbb 0x1a4a344c70b0d19))) (q (q (w 0x1c2c339468d8e16 0x637980008ce7 0x18b2347c6c90d1d 0x1b24332462d8d92) (w 0x196634386588ccb 0x1982326c6870c99 0x1a1c31c46618d0e 0x19c634386708c73)) (q (w 0x52343c85d0029 0xc7400a439b8736 0xc6618c8014863b 0x52349c7c70029) (w 0xc3c00a46a190b6 0xc6e18d8014861f 0x5218fc31f0029 0xe8400a4395872a)))))) (q (q (q (q (q (w 0x1a8e3fc80148743 0x52353c8530029 0x211c00a46a99086 0x1b2643280148d57) (w 0x5236ac84b0029 0x215c00a46d99056 0x1bce3b080148db7 0x52383c84f0029)) (q (w 0x1d0c00a47099026 0x563c280148e17 0xe92009c0130749 0x241d247138f96) (w 0x3e00783a48013 0x1a1a1d2c7e90e25 0x6d427346878fd2 0x1a4e0d2869289cf))) (q (q (w 0xc3a350c7e70d41 0x6d418f430f8f92 0x138e0d684e2863f 0x1a8a339c1ad0ce5) (w 0x1f7c35346a38f7a 0x1aa63e786a88d4f 0x1b22355c7d30d55 0x1f5c36a46c98fe2)) (q (w 0x1b663e286d88dab 0x1bca36dc7e30db5 0x1f6c38346f38eae 0x1c263e087088e0f) (w 0x52385c73d0e15 0x14b452d40158ef6 0x18c62a286308e27 0x1ada38dc7c514d5)))) (q (q (q (w 0x8c0e846b78a4e 0x218238ec28f1386 0x22cc004800f0026 0x5fc0b48a4c8e47) (w 0x1ce439886510e42 0x178424e82e51482 0x7e411281d28e5f 0x72413c828e8e7b)) (q (w 0x37c07786a28e87 0x20541a6881e8ec3 0x10541a786268f0b 0x207a3e3c43b087e) (w 0xc9c43b47cb8af2 0x14bc40e47f99152 0x20ae29788349027 0x210e297853510d9))) (q (q (w 0x18aa423c41b0631 0x1c442d0414d829a 0x14d41f9862b8ba6 0x212e1138aa08e23) (w 0xc2c183860f0c22 0x213e2e684c105e6 0xa2a429c2f10615 0x288c13b88578056)) (q (w 0x2176345832c90b7 0x103e208840f1319 0x216e13b885b0519 0x9961328261042d) (w 0xe42432c2db0605 0x298a511c3e907da 0x155c2cd4a5b84ee 0x192c3814a6b8aaa))))) (q (q (q (q (w 0x107c09080ba8e07 0x2a86070815704f2 0x1e8a42dc85b04c9 0x18da558c83f05e6) (w 0x3e418744eb89d6 0x3dc2164ab381ca 0x23461ae88d0956b 0x142255bc0f90859)) (q (w 0x26a55cc4e10af2 0x17fa045c08b00fe 0x13bc3ee4abb85c2 0x248a55ec1a7035a) (w 0x19440bf49238246 0x159c2764abf8e72 0x2b06188831710a2 0x2b0e2aa855b0be5))) (q (q (w 0xb22562c5e11499 0xa41a142c98d06 0x3dc0ba8431076e 0x48409188608053) (w 0x8e411d85fc876f 0x173c1af84468473 0x2b1e33883908d07 0x2a2a564c03b0a19)) (q (w 0x1c52565c23b046e 0xf242844acd8dc6 0x2b22568c3c3159f 0xe9c19640398072) (w 0x2b4e27084ec9593 0x2b561d583ad09e9 0x2b5e2ad85570bf5 0x145256cc3ad09d9)))) (q (q (q (w 0x13043d14adb86be 0x15cc10e85f295bb 0x2b8620b8ab495bf 0x20fa4ddc9bb0be5) (w 0xf941bd4add95ba 0x2b96017831895c7 0x2b9e2b9899515bd 0x24009800f0d4d)) (q (w 0x105c07b843095d3 0x2b960d78ae495d7 0x2bb62aa855909d9 0xc6a577c5e70bf9) (w 0x3c36a4af18026 0x2bce44780130012 0x2626268898906f9 0x9e407289c31535))) (q (q (w 0xcac1bc49c391d2 0x2bd620b86829537 0xe3257bc3470891 0x3942164af986be) (w 0x111c026812495f7 0x121c3324afd8896 0x13043d24487891e 0x159c2d04aff90c6)) (q (w 0x2c0e1eb86149603 0x294c4fb82531379 0x182c45b4a5394aa 0x6bc1454b058ac6) (w 0x157c5824b078366 0xbb42c58610960b 0x1dea584c2d1137a 0xb4c1484b0b85a6)))))))) (q (q (q (q (q (q (q (w 0x2c3e36f84ec961b 0x1dec588c2d3160d 0xd741b08af09627 0x2c56072831a95e3) (w 0xe2a474c41711d1 0x101258bc94d068a 0x139a4a6c38d129a 0x941c24b198ac2)) (q (w 0x3942174b1b871a 0x215e42b828c963b 0x164258fc8e10bf9 0x107c18e4b2184a6) (w 0x2c9608187ac9647 0x1df2593c3d30b25 0x2b3a594c7fd15c2 0xc9456c4b2b8696))) (q (q (w 0x2b4656884d095b3 0x14221abc03d06ad 0x2b4656883c1077a 0xc4c18883771081) (w 0x256e4ad85d2965b 0x144c28b4b2f8d9e 0x2cc62e285138a2a 0x1341ea844306d9)) (q (w 0x2cce05881648887 0x45c08d8a3f0d45 0x2cde23e877c966b 0x1a8c3b080db0ffa) (w 0x1c040a1814700c6 0x3bc23e87fc9673 0x2894036877d0292 0x2ce408b811b0d46)))) (q (q (q (w 0x2cee25a84d49673 0x278a59ec6750e61 0x18324f1c5790bc2 0x293259fc5c50b22) (w 0xc2a5a0c7310e42 0x12742b389e304b2 0x17143ff8803101a 0x17644a085210a86)) (q (w 0x201459c879f0bba 0x25925a1c61d1466 0x259417c4b458c2e 0xc3415882d9168f) (w 0x17f216cc61d04b2 0x20342bc85e112f2 0xb6450e82f10ace 0x200c16d87bd1012))) (q (q (w 0x96418682bd0a86 0x18742ee853d100a 0x1cbe088872e85b3 0x1df43ff880d032a) (w 0x26f4169894105e2 0x200c3de880905b2 0x9643fa830d0a86 0x6563cf861d0bba)) (q (w 0xf741288047012d 0x1cc04f84db028e 0x9640ca873f07fe 0xffc26e40738c3a) (w 0xac4134830c812f 0x187404b8b470412 0x159c2f089ee812f 0x2034134c579032b))))) (q (q (q (q (w 0x200c039809705e2 0x148429e8543100a 0x2d0c16d861d0bba 0xa8c3fa40739672) (w 0x1a8a16cc7f3012f 0x50c0a380dd00c6 0xffe076814887bb 0xf761ee897980da)) (q (w 0x1fcc49880e9166d 0x186c50d82ec93df 0x286c4f5880c9437 0x4644e187ff0ffa) (w 0x52403186a3016a 0x25e41ee87f513de 0x1ef440480970fe6 0x2ce63cf80731016))) (q (q (w 0x14bc4028a7f1005 0x120c53085210a52 0x26f412482450c22 0x203430d83070616) (w 0x1fcc4e187fd13d6 0x2d408c82a30ffe 0x1b403186a30fea 0x20240a1814901fe)) (q (w 0x1e7c039880b0f7a 0x202c04b89ef1672 0x46c351409780e6 0x1fcc4bc83dd022e) (w 0x202c04b87f50546 0x14b42e9407380e6 0x2d64988142812f 0x15942b384fd1005)))) (q (q (q (w 0x234c55188c487bb 0xc9c20684290d5a 0x27be2e385d89387 0x1cc2a8854d0c3a) (w 0x17742e9880a8aa3 0x1b7c406870f0c36 0x159c52689bb0bc2 0x18742ee4a7f864e)) (q (w 0xa44074877c9673 0x6dc14087f308fa 0x2a3a5a1c2bd09ea 0x29fc5a18b498dbe) (w 0x2ce4405895b0e4a 0x1cc3fd83270aa2 0x15322a8c8030ace 0x187459c85d90b8e))) (q (q (w 0x24c43fa82a31016 0x154603985510292 0x1ccc35d86eb1471 0xd342bc8a41093a) (w 0x29445a28805101a 0x1e7c3ff82a31016 0x3fc08d811f0fea 0x5240a389310ec2)) (q (w 0x24c603987fb0ffa 0xa4c35f87370bf9 0x10343fa8925087a 0x1ffc1a685790bc2) (w 0x2504402880d01fe 0x18745288b45028e 0x249649880730ff6 0xa8c3f9896d166d)))))) (q (q (q (q (q (w 0x3a416c495b8fea 0xc1a4b6c47d0efa 0x286e30d8a1b1612 0x202a51cc2d3166d) (w 0x1544498892512b6 0x14d459c880a8aa3 0x1fec2a889258a42 0x27ac3fa455180e6)) (q (w 0x2d1440549318f3e 0x159c19384f492b7 0x25b64b6814294ff 0x1a6c1be83e309b9) (w 0x2c2619384290d62 0x1df439f82611439 0x201423e834d0d32 0x964584880314a2))) (q (q (w 0x1ef440483070616 0x2cda584c61d081a 0xd3434c4b3785aa 0x1a644f788048d33) (w 0xc3452a82590e7e 0x202458488ed166e 0x18743fd80510f7a 0x50c05e896d1016)) (q (w 0x17624b6c55100e6 0x27f24f7cb350b6e 0xd3421e86bd0d36 0xa0c1428aa89613) (w 0x201452888031386 0x1444f787f31612 0x3fc20680730ff6 0x45c35180670e7e)))) (q (q (q (w 0x19e2a8896d0082 0x19c4058aa314c1 0x82033c96d01fe 0x202c15187f31472) (w 0x1fd435180670c3a 0x15444b68041022e 0x1141b740679262 0xa1608e89168507)) (q (w 0x245e0338a110ffd 0x1c04057803f0639 0x24c614281910286 0xb943cf811d0962) (w 0x15e440285cf0fea 0x1ef453385fb05b6 0x174c38688e10bc2 0x1e7c08e893092db))) (q (q (w 0xb6c3de87f505ca 0x143c08e8af69263 0x201417282930f3e 0x17e449885cf0fea) (w 0xb62498c4830aa2 0x4642e0831d1512 0x11242238041027a 0xdec19383471006)) (q (w 0x154402887bd06fa 0x13524e1c0730ff6 0x173c4e189ef87c6 0x24c42fe8579100a) (w 0x23844d4896d0906 0x174c386871712c2 0x19c3ff89171016 0x2992033c5e10aa2))))) (q (q (q (q (w 0x249403349178086 0x1fea033c0730ff6 0xb62492c073124a 0xc2c18682f1137a) (w 0xb62498c7bd1012 0x29dc27f42d99472 0x1cfc112822907e6 0xb6418389fb05da)) (q (w 0x24c42e987171352 0x1ef44048b391016 0x249430d855100a2 0x1cc3fd8067101a) (w 0xdf419083dc92db 0x26a411283f30e22 0x139438b82ed0e7e 0x9642e9830713f6))) (q (q (w 0x174449882d90a9e 0x1fec30d87bd1012 0x1cc4b68b451016 0x2034492855100a2) (w 0x1c4439f43dd80ce 0x96416c856713f6 0x186c3de88091262 0x1cc3fd8067101a)) (q (w 0x13d216cc3dd1006 0xb644ad43dd8dbe 0x135a033c067101a 0x286c1b742d9895e) (w 0x10409e83cf0fe6 0x28d422384db0546 0x105c2e684af0fea 0x154403987bd1012)))) (q (q (q (w 0x4f630d80670ffa 0x1d8427280430a3d 0x159c21988051006 0xc841a3834d0aee) (w 0xdf41bd859f0b42 0x964465805107c6 0xde41908a6e8a9f 0x2014151834d0fe6)) (q (w 0x153c2da85cb0fea 0x1c5c38a89a90dfe 0x24c409e87ff0ba6 0x1cc3fd861b124a) (w 0x19c3fe855100a2 0x153e29a87fa827b 0x1704351802514dd 0x29043cf8b35022e))) (q (q (w 0x153c2e9870d11c2 0xa8c3f980b50082 0x19c3fe85510fea 0x1cc3ff813d101a) (w 0x94351413d9016 0x2d453e80410232 0x4f43fa82a30fe6 0x19c3fe85511016)) (q (w 0xf441d78402816b 0x1d8402e84dd09ae 0x10ac2ec85b5085a 0x2d430e85d90b6a) (w 0x1cc2a880670ffa 0x19e30c896480bb 0x1df402e84771001 0x16d4216407381d6))))))) (q (q (q (q (q (q (w 0x9421940b58bb6 0x10b2201c149027b 0x100c35185518836 0x1cc0a481430082) (w 0x100e59784d080e7 0x100a3b0c5350ba5 0x1342201c53507de 0x11bc400492587de)) (q (w 0x1ce03987fd00ba 0xc72498c3f50b41 0x150c2ed495b80c6 0x270e1a688fa92db) (w 0xdba50dc3ef091a 0x113451ac44b07aa 0x51a51cc5c9083e 0xd2c2844a518236))) (q (q (w 0x3740a14a658af6 0x250e06e894294ef 0x2a262248045028d 0x2bde0a180410291) (w 0x277a584c5b511e5 0x1c342e949df817a 0x2ca623b8b28965f 0x1a8a59ac4170899)) (q (w 0x10fa59bc0f901ca 0xa943fa4b43869a 0x2d3603987591697 0x2d3e3f982a10fe9) (w 0x2d465a680671015 0x2d4e2e286190bad 0x26aa5a5cb4b1015 0x1d625aac2cd04ca)))) (q (q (q (w 0x144a5abc0731696 0x2d662e3853709ca 0x1a925adc579100a 0x16a422a84ed075a) (w 0x115621d87c70692 0x2ca427a82810fe5 0x108c2f08567149a 0x17ea594cb51101a)) (q (w 0x10a42d2840f0afe 0x1ffc2398b290ffa 0x23844c3837708aa 0x243436f872111a6) (w 0x4cc09b805500b2 0x262436686cb0d9e 0x1fdc3dd83ef09a2 0x20340398759100e))) (q (q (w 0x1156290813396a2 0x1f1c08081070c5d 0xf324c4c6a50722 0x234c2bf8349078e) (w 0x234c4c483c791c2 0x105c26887ff0d96 0x1ff4215846307de 0xc841d583270656)) (q (w 0x201c3fb87bb08aa 0x2d4440680730eb2 0xf1c2398988879b 0x14c409984630656) (w 0x1fdc3dd88d307de 0x20340398759100e 0x241c284413396a2 0x24924c4c43f08ab))))) (q (q (q (q (w 0x1ffa099c1330d96 0x2d5c1e68133155e 0x17ec2bb8b5a8267 0xfbc26886cb11c2) (w 0x203409988030bc2 0x1fca099cb5716a2 0x10b43fa80f70542 0xf3603987590b6a)) (q (w 0xa040de86550d49 0x293456f8ad1003a 0x1bac36984ef09da 0x1ccc39b86df0e42) (w 0x278c2bc85fb0e62 0x200c4db880509c2 0x176c29085430a7a 0x11cc3fe877d079a))) (q (q (w 0x1784237847708c6 0x201c3fb81330ff6 0x4ce5ab8b51101a 0x280c140c9350b31) (w 0x14f440283cd8af2 0x178426785db0a42 0x1604563825c8cab 0x16642d0821d0afe)) (q (w 0x1cd439086ff149a 0x1fca492c5e10e62 0x18d42d582d3050e 0x23b439584ef0606) (w 0x86456f821d0436 0x1bfc2d0825904ba 0x24d63de88090dc6 0x23b43f9885b0605)))) (q (q (q (w 0x1ef440482190586 0xaac460485b857a 0x293442d893f158f 0x198c33789350e4e) (w 0x1cfc3dd857f0b02 0x201c40189250bc2 0x11cc49285fb0fee 0x1fec1f7853108c6)) (q (w 0x1fdc40189b70caa 0x1e7c09a81a3100e 0x4cc0cf877d0332 0x2d5c2f080730eb2) (w 0x176a32acb51101a 0x105c215473f8a42 0xd3419087ff10b7 0x150c3fd837b06fa))) (q (q (w 0x1ccc4c3873f0bb6 0x1ec00f473f9406 0x1cfc527880480f7 0x1cc3ac81330272) (w 0x20345ab86550bc2 0x25b43fd413996a2 0x19545ab813907de 0x295209cc46f0ffa)) (q (w 0x23143fe465596aa 0xb4c14686bb01ee 0xa8450187f30e66 0x171c3ff87f5100a) (w 0x4c409c85b70b92 0x4cc0cf877d0bc2 0x20345ab80730eb2 0x92450e413196a2)))))) (q (q (q (q (q (w 0x26ac17983070c22 0x4e619389548267 0x1a8c05480af0895 0x172424182d110ae) (w 0x63239fc13113ae 0x1df2492c0a90156 0x24d635180f308e2 0x202439f88ed124a)) (q (w 0x12443cf84830f7a 0x2cdc3fe8131101a 0x1cfc13c89348e7f 0x1ff239fcb370ffa) (w 0x4c44eb846f1292 0x1ff239fc0670e7e 0x1e7c091846f0802 0x20344eb84910b92))) (q (q (w 0x4c4241873f00ce 0x1cfe30c860e8263 0x1cc3ac8131169d 0x4c603987591696) (w 0x1a623fec3350855 0x16c53c469980b6 0xa4c58f871e924b 0x200c2bc8a3d149a)) (q (w 0x27d2401c5e10a86 0x10fa49ac8d312c2 0x200c3fd834d1546 0x42415e8067101a) (w 0x201403987590fea 0x1ffc2ec85dd0b8e 0x2d34405861d1282 0x17f24dbc1311002)))) (q (q (q (w 0x1bb439b850f0526 0x15e44db86bd0d7e 0x1fec1a685e10a42 0x19c40687f51006) (w 0x171c40282bd0bba 0x18744a087ff0bb2 0x4c44008b4d1016 0x26de30e8b4a9007)) (q (w 0x27c435f87371181 0x74424e85430ff6 0x27b440282250f3e 0x16dc2e388570516) (w 0x1ef440485d90bba 0x2d4440680730eb2 0x200c18382db061a 0xa9440589410ffe))) (q (q (w 0x89603987590fea 0x5fa3cfc69506f5 0x26dc112480382d2 0x4c440080730eb2) (w 0x89650385fc8263 0x27f2402c9510851 0x4c45a7485780b6 0x2a62098c0730eb2)) (q (w 0x148c2774759881a 0x42421e495189c2 0x275e2978850936f 0x21442978b491581) (w 0xc1c15a894e93db 0xa94414494f861a 0x293e27285c293eb 0x10b252ac61d09ad))))) (q (q (q (q (w 0x5fa54cc42b005a 0x124439c865105ca 0x1ac4be417f91ae 0x2b4652a884c9547) (w 0xa44146827915c9 0x2b9607b82d30862 0xc3a58fc8f50fed 0x2a642168b298156)) (q (w 0x148433d4b3788ba 0x2d2e34d83110626 0x234c4cb861910c5 0x2cdc2378844969b) (w 0x2132568c45b15a2 0x3bc5944b3788de 0x2d3e0cd89ac9653 0x20425a8c0ed061d))) (q (q (w 0xa8c42f4b558546 0x1e0a5abc82915a2 0x22fc1874b5b88fa 0x1e0c039815d05a6) (w 0x2044479884508fa 0x10ca0aec45d16ae 0x217a22ec0f5066e 0x20a45688783854a)) (q (w 0x19ea0aec15d0ebe 0x2b4618883130a6a 0x13525abc1c90521 0x1fda5aec4ad07ee) (w 0xc4c21e4b5f80ee 0x79c28b4b61862a 0x2d960e387f696c7 0x58a5b3c05106f1)))) (q (q (q (w 0xa420b1c2b305a6 0x13c25b2c16316ca 0x2d941874b69959a 0x2c40a14b659652) (w 0x11325b2cb2916ca 0x1dc0a24b6b8b9e 0x244e2e7891296db 0xa425a8c0ab16a1)) (q (w 0x1d0c0b1494f929e 0xb4c5ad4b6f96ae 0x2da65b485d296b7 0x2c45b688410a66) (w 0xa440db81c7061e 0x211418b831116b6 0x2d445b7885116ca 0x9e40e3830e96a3))) (q (q (w 0x20425adc28d0522 0x20a403982a316a2 0xcd42174b5182ba 0x2db60e487f696cb) (w 0x13fa5b7c4b70c21 0xa943af4b71866a 0x2d464148b5116e7 0x2dd622583d50899)) (q (w 0x4fa5bbc5c90895 0x2ac0a14b7980e2 0x159c2794b7b8162 0x1d0c1478851036e) (w 0x1b7c5ad8163016e 0x252442489b70d72 0xa843fb88111566 0xc5c18883150626))))))))) (q (q (q (q (q (q (q (q (w 0x58e0358148816f 0x58c3fb44f380e6 0x2ca421680b9063a 0x2de3e480b70ebe) (w 0x2da05cc5490fed 0x13ca05bc82902ba 0x2cdc4224ab381ce 0x18644a040b7816e)) (q (w 0x2dec559830e9653 0x2d6c5bd816096b7 0x2ac380830e96b7 0x6165ad81850286) (w 0x2d841c180ff028d 0x1bbc4d486bf165a 0x17741f185790a12 0xc5c189861d09b6))) (q (q (w 0x218c4248855030a 0x28242e285c90b8e 0xe0e2908b38830b 0x281c2844185830a) (w 0x2dee29f87f696b7 0xc4c2bc8b5b1405 0x6125bec5e1062e 0x2dc5a8885f02ba)) (q (w 0x10a409b837882bb 0x15e422a8b60826f 0x171c42488550212 0xc5c18985d91282) (w 0x2dc0ae875f0c3a 0xe0c4148b5110be 0x5765a8885f016e 0x61630b85c50bad)))) (q (q (q (w 0x2dc0ae8b4510c5 0x112a05bcb5110be 0x5920aec447009a 0x57415b845b0982) (w 0xade2e4800b082e 0x218c15b81371089 0x25844d486b31572 0x139c56086dd0dca)) (q (w 0x14fc428884110aa 0xc4c3fb85450a92 0x2dc188831510b2 0x47c54441378a42) (w 0x12bc5be8862856f 0x1e921c1cb370906 0x12bc25888631186 0x11bc36e884d11c2))) (q (q (w 0x120c42285211582 0xe0c42a44e7856e 0x211415b84e70a6e 0x2df457f42b78a42) (w 0x10b4075816102ee 0x120c22d836b10aa 0xadc20b815d089a 0x20a409b875f023e)) (q (w 0x14842e480b70016 0xc44189867a826f 0x172420b815c856f 0x4de09b8aae8707) (w 0x1132273c12308a1 0x23342cc46178096 0x2dec4b947a589da 0x21045a58a4a919b))))) (q (q (q (q (w 0x14f618a83130a7a 0x51a525c9c11581 0x14ac5be4a8980c2 0x135c24184b710c6) (w 0xae415a8b3e9583 0xf440b284c9041e 0x2c26b84dd08b6 0x2154426861d1582)) (q (w 0x182c590860e82cb 0x2e459c884c8573 0x4dc46681651082 0xcd427b4165816e) (w 0x265c4b2886288b7 0xada560c3150626 0x2b0435e869b0a56 0x4dc4248b1f1082))) (q (q (w 0xade0b288cd10aa 0xfbc1bb8b4d0d29 0xc4418a83130a56 0x2bfe2f08a029583) (w 0x17141e54b1f8916 0x265c4c18b1e9643 0x2b044208b2110c6 0x14424c1c3150626)) (q (w 0x1aec3758441052e 0xc4c2bc8b1f0e66 0xa5e2458317062a 0x59415b89830fed) (w 0x4dc42488cd10aa 0x26a438b85d2826f 0x5964208ad10a6a 0x26b215bc06103f5)))) (q (q (q (w 0xd9c22845118346 0x260e0318146919b 0x1fda4cbc8ed0605 0x9b433a49ad80c2) (w 0x2b4625889229583 0x3fc08f8b611091 0x21140788b549643 0x2f435c890d0852)) (q (w 0x26b40a381491642 0xe1a4d6c311062a 0x2dca59fc3fb0666 0x4dc42f80b7135a) (w 0xb4c5ab40b79052 0x26b61698170826f 0x3c45a5c3350865 0x9e420f80ba969b))) (q (q (w 0x3a5a8c11901ba 0x174a4aec44f12ba 0x92c1854b618a4a 0x2cfc4ae4b7b83ee) (w 0x2576031811f06c2 0x50259fc5470fed 0x10a45908141817a 0x1c3c386890d11a6)) (q (w 0x7e25bfc311062a 0x7245c0c1470096 0x1760318b3f00ba 0x13fa119c2330ae9) (w 0xe3a5c1c233167e 0x2e1e1fb8b85967e 0x3b40e78b830061 0x17405b8b51061e)))))) (q (q (q (q (q (w 0x13945b684fa8063 0x2cfc1c5803106e2 0x2e12018c05d170e 0xa3a018c03107f6) (w 0xc3c06e827916da 0xc602e80310672 0xc202ec41b16c9 0x139427d403196be)) (q (w 0x20a40188b72816f 0x1d7c5af81488063 0x3c45b94b3f854a 0x2cfe4148b3f16a3) (w 0x174a5afc11f028d 0x14bc152875f16fe 0x3b4187806310a2 0x2114152875f01ba))) (q (q (w 0xc64148031167e 0xc4039c9e100e5 0xde2018c82916e6 0x174c38b89a912ea) (w 0x210429a83110626 0x27d64fa875f0062 0x2c841bc8051028d 0x374469869b061e)) (q (w 0x1d7c35686b101da 0x2d4442282a50852 0x210429a89f5017a 0xc4418a83130062) (w 0xa8c41440319052 0xe32018c0311022 0x152459c49f580ee 0x217c30e84dc9643)))) (q (q (q (w 0x8c42ba4b3f8062 0x2db626985d896a3 0x29525b9c53f0bb5 0x2cfc018885f16da) (w 0x1bbc4d48b2c96db 0xc4c1b9852b0a12 0x17144318579062e 0x21025bfc5c710aa)) (q (w 0x217a5bfcb7f11ea 0x2dfa5c1c03114aa 0x1fdc5b68b8309a6 0x2cfc1f1803110be) (w 0x15145258b2c8063 0x21041f78a4b8fee 0xc442685210172 0x2df442a4b3f8bba))) (q (q (w 0x218c24585210a7a 0xc44268b3f0c32 0x171c14b88548a7b 0x1864431853d0bb6) (w 0x20a459f8031109a 0x14ac46a8b2c852f 0xc5442083ef1176 0x176c2908a4a8a7b)) (q (w 0x292e14b88490b92 0x2e414b8aaf1091 0x210214bca4b0173 0x213414b83ef0172) (w 0x107c48940b98062 0x210647f8600852f 0x1e0a424cb0f0d71 0xc3a3c1c8290172))))) (q (q (q (q (w 0x111a47fc06100d6 0x3a40b8491386de 0x21540f181f89497 0xc3c4f685290392) (w 0x217c06e80ed11fe 0x1e0c3af85210172 0x21545ab89d690ab 0x23fa587c0b910be)) (q (w 0x275c0e481fd0e86 0x2c3c4de825f10aa 0x2e442f88590f92 0x1fdc3c1875f0a42) (w 0x1d7c5a681648fef 0x217c018884d0f06 0xc459b41658172 0xa3c2e088f28063))) (q (q (w 0x6dc3c1875f01e2 0xc5c38786df09e2 0x174c0b288510622 0xc442280b910be) (w 0x2e442f8b550fee 0x14bc2e940319052 0x59607889488173 0x216a299c5330ba5)) (q (w 0x1074225475f866a 0x1fde06e87428f07 0x19d2414c0df00b9 0x3c4147427f84fe) (w 0x21561cb84c690a3 0x182a479c077028d 0xbd452d460b895e 0x37407686aa85eb)))) (q (q (q (w 0x112c1b58b2291ff 0x1aaa4ebc5cf0892 0x164a52dc0db01ce 0x9dc1454b0f8492) (w 0x97c4954b238392 0x2cb62e585149257 0x2cde16f82e3127d 0x1424286824103b5)) (q (w 0x159c5a484ec967f 0xfac1d58376969b 0xdec09784d096ab 0x29962958a64825f) (w 0x18ba427c61b109d 0x1bca5b6c0c501ae 0x1dc4004800f0026 0xfdc1fd800e96fb))) (q (q (w 0xac6158821696ff 0x2e0e1f8819b09a1 0xf7e12a83df0b21 0x1a4a5c2c5450f75) (w 0x2e1e030806b0e86 0x10fa35bc40d0d6d 0x2e261a68a93120e 0x1eea5c5c5490f75)) (q (w 0x14325c6c7e10a7e 0x2e3e0d681a9069a 0x2af25c8c5790a15 0x1a4a5a4c5671692) (w 0x297a349c0dd01da 0x10ea52fc6150906 0x6a45c849199232 0x2e4e2908b91835a))))))) (q (q (q (q (q (q (w 0x26025cac5c1051d 0x15142ee4b978392 0x2e6e20b8b649733 0x29d25cec2a50ea9) (w 0x2b6a53ac1c90a8e 0x2e5c3ee4adb89ca 0xd025cbc7d10f9a 0x3dc3bc4b9f876a)) (q (w 0x11bc3e884771292 0x2e8450887d89743 0x1fbc5c987e09743 0x17642e285c70bba) (w 0x26743f04b9392c2 0x1b7427789510a42 0x6b40d385671726 0x2e165c28b389727))) (q (q (w 0x18745c28b930fb9 0x6ac2068674970b 0x258c5c74b93835a 0x14fc3ee87e10ace) (w 0x2e2c3e687bb0a8a 0x258e0d681a70a42 0x1f825c5cba10faa 0x17142e387ef163e)) (q (w 0x1b7447085db163f 0x6b40d3856709de 0x1f645c58ba10faa 0x11bc3ec4ba3970a) (w 0x2e2c2ed4ba5970a 0x1f343758b8e974f 0x2c7c4c087e10e66 0x1f445d385b30b8e)))) (q (q (q (w 0x2e8c3ee81c9174a 0x2e143ec8ba10faa 0x122c2fd4ba39716 0x2e8c3dd4ba58bc2) (w 0x2e4c5cb87ba9747 0x1f84398852b0a46 0x2e9c2d985c7163e 0x1f645d087d50bc2)) (q (w 0x2e165d18b8b170a 0x2e2c5c28b530fdd 0x12bc46187ee970b 0xa14223879b0906) (w 0x1a4c5c342858f86 0x2e2e23e87788f37 0x2e4e5c285350fd5 0x3c40748b8b0fa1))) (q (q (w 0x2e5e1da89909717 0x2e1e27c84fb170e 0x2e5e27c8b9709f5 0x139429d81c9170d) (w 0x1f0c3dd82a50eaa 0x2af25c3cb850fd6 0x2e863ee8abd8ace 0x1c3c36f8b8b170e)) (q (w 0x1f0c15287550ba6 0x2e1e5c98b850fd6 0x1fac3ee852f1691 0x7245cb4b49970a) (w 0x150403b8b4909ca 0x1d543dd8b870f9a 0x2e143f587c3054a 0x2e1e1658b229693))))) (q (q (q (q (w 0x151c0fe80771739 0x2e1c49581c90f86 0x2e143f587e5034a 0xa1423b87d89727) (w 0x2e3c28687d5068e 0x6a4386896111c2 0x2e143f58529035a 0x1de42e98b490fc2)) (q (w 0xa3c16985b70b82 0x7240ef869316ae 0x1f845c287eb0a52 0xa165c987cd1692) (w 0x7d2286c0610f35 0x24ac0e4850d050a 0xa163f281a5170e 0xa144de8b8b16ad))) (q (q (w 0x1f0c5ce87e5034a 0x6963dd8b850fd6 0x1f840d28b610fb9 0xa165c287eb1692) (w 0xa1438786df1579 0x1f840d287dd0a4a 0x6965c287eb1692 0x3ac14382c50ef1)) (q (w 0x1efc0d381ab017a 0xa8c3e141a7834a 0x19e40d3842c850b 0x6b433a840b0fa2) (w 0xf5c1b641a78356 0xa143df41ab8a2e 0x15dc2cc4285834a 0x14842a28ba087af)))) (q (q (q (w 0x19e658f87d88a1b 0x69c3aa82a10f85 0x1eea0d3c1a50f7e 0x171430c85d70a1a) (w 0x1a4e36f85e10fde 0x1a4c3aac2850fd5 0xec427b41a7834e 0x1fbc5c887e08d27)) (q (w 0x1eea3bcc5c50b8e 0x2e3c5c6479b8796 0x1de42ed879b0f9a 0xa143f581a70dd2) (w 0x176c59c86788ef3 0xa143f587790a42 0x1f6423781a70e62 0x1faa0d3c9631672))) (q (q (w 0x6943df81a70546 0x16ec21841a58f86 0xa161e884dc834f 0x6943ea8521155d) (w 0x69455787d48b77 0x69459487d48cf3 0x1ba436f850c834b 0x6943f785790a16)) (q (w 0x16ec33c853f0fc2 0x6960d681a90f76 0x280a0d4c119052d 0x6943aa41ad940e) (w 0xa5e18b84e2834b 0x8ca18bc3170ce5 0x105c5bb42338772 0x138e07888fe8773)))))) (q (q (q (q (q (w 0x1cfa286c5c70a25 0xb4c52545138b8a 0x19ce2918ab88b77 0x2dea33cc00b1471) (w 0x14bc5a6473f84be 0x1de610d8ae68eab 0x2aba1e3c499078d 0xe4c203479b8a8a)) (q (w 0x16cc28e44078812 0x106c57d44098a32 0xf1e1f383c68a33 0x14761c5802d162d) (w 0x1eee405806510c1 0x10a23dfc0a91431 0x233c3ba47c384fe 0x16dc2e28799104e))) (q (q (w 0x1054080843c8f9b 0x15140fb47d1869a 0x1c74030831c8fab 0x1c760d785c10046) (w 0x13843ecc34d0a11 0x1f861248b268fbb 0x10ea3f2c8a515d1 0x188424284130202)) (q (w 0x694196868b0c7e 0x47c08c86c88fd7 0x4041a9898c8fdf 0x23fe0d288c50872) (w 0x128e33186c70945 0x2b624b1c34d0879 0x3e458a498d8b52 0x36251cc42d1433)))) (q (q (q (w 0x3660d286210c82 0x58a310c11914ed 0xc64218464181e2 0x124424688929497) (w 0x1eb424587b894ef 0x16a421d4a7794ee 0x292a55ec4ef1573 0x1c760d780f10e3a)) (q (w 0x180e30386030b85 0x1c42303c58b0c29 0xb944634a4b8ace 0x299a463c111093a) (w 0x2932573c49d05ca 0x1b7c3908567132a 0x2ba62e0842c932b 0x52257dc0f1051a))) (q (q (w 0x2c7e0788b1583e2 0x19040fd82b70e39 0x7b40a446418392 0x1c7428c86408e3b) (w 0x7a40a4464181e2 0x19060788b1f0c82 0x3c43208ae9051d 0x147c2af8a0e8c83)) (q (w 0x9943a24a0f8b96 0x1d161f783f510e6 0x3c00480130e15 0xa1426b474b8e96) (w 0x8dc120859e850b 0x287e1798a1e8483 0xac24ffc2f713fd 0x5bc0b88251045e))))) (q (q (q (q (w 0x11220c5c18d0316 0x1122117c04b009e 0x285a158c041008a 0x17ea58fc5cf06be) (w 0x10ea2f2c5e50926 0x4c224ac105092a 0x126449f4b4991e6 0x28b25a6c1a50926)) (q (w 0x6940004a2d834a 0x18960d286248003 0x18ba207c1a5081d 0x694313462f834a) (w 0x18b60d2862c8c4f 0x19aa334c1a50cd1 0x694333466b834a 0x18ee0d2863a8ccf))) (q (q (w 0x1f1a101c1a50405 0x69449f47c7834a 0x2cde0d28b36927f 0x22820d2c1a516d9) (w 0x20da5b0c53f0a8a 0x1d225b6c5db0b8e 0x21825bbc76d00e2 0x2b6a5bdc0db01ce)) (q (w 0x1dc0fe4adb8a72 0x171441f4b858a92 0x12643004b8b8bae 0x2e361f7859e8c03) (w 0x22ba09cc4e10271 0x1c1a5c7c5c50b8e 0x226c0098009001e 0x2e4e31783909723)))) (q (q (q (w 0xa2c01082790de5 0x2e7650e830c972f 0x2e860fd802303ed 0x26d254fca9f0ec5) (w 0x28ac27649b58362 0x17ec1df85989457 0x1bfc38688e10afe 0xdac28d4ba38e2a)) (q (w 0x2ea62e781e3174f 0x121624484850d49 0x10ca5d5c3231725 0x20225d6c33701de) (w 0xbfc2eb8baf8a7e 0x41421d4bb18b8e 0x1343434bb3893a 0x2ede151883a976b))) (q (q (w 0x2eee5d88bb99166 0x2df25dec04506d9 0x1c741484bbf854a 0xa94404877101e2) (w 0x157c0f78b629783 0x13c28a4b638ac2 0x2f0e2b0855f0a2e 0xbec5d88bc11165)) (q (w 0x2f0641d8bbb1046 0xd620f5c1eb1011 0x1e525e2c6a50d1a 0x2f260748bc788fa) (w 0xa3441d82a50ee2 0x208c5d888b305f6 0x2f2e5e088831776 0x7461058b6303a1)))))))) (q (q (q (q (q (q (q (w 0x7441488bc9177d 0x11e4352831709d2 0xe6420684930cea 0x21642a983a3073e) (w 0xf2438780030a02 0x174c38688e10bfa 0x2f0c2908a670bc2 0x2bcc1b584e683a3)) (q (w 0x299c17c848303a2 0xe6410a82110bea 0x20ec16d83a3073e 0x20220e8cbc30a42) (w 0x157c1b5851f03c6 0x444530420b8ac2 0x1ed4105888f09cf 0x22dc58282f30906))) (q (q (w 0x220c5d888b303a2 0x20ec2e0826b1782 0xbfc17d8bbb1046 0x2f2c2db8bc30a42) (w 0x82e01083fe83a3 0xe8c1cf8399177e 0x74434382fb1076 0x2eec4118bcb04f2)) (q (w 0x20220e8cbb11166 0xffe0768291038e 0x3c40748bc71105 0x2c1417984c496c7) (w 0x2c161d1839f116e 0x50c14680b30d0d 0xbec1ff8b6315ee 0xffe5db882285f7)))) (q (q (q (w 0x2a40a442fb85f6 0x7cc4044bb1828e 0x1a1c08d8b46976f 0x8445db81471762) (w 0xbec45985dd042a 0xa8c45942fb85fe 0x2ede23e8882968f 0x1ac3ca814901de)) (q (w 0xbee40482fb1546 0x20ea46cc5e111b1 0x2efe5be8bbb854a 0xe641cf83a305f6) (w 0x2f0e15388229783 0x116e2b0855d08b5 0x22da5e4c2a11045 0xb6c12c826912ca))) (q (q (w 0x22cc0e888ab05fe 0x74445585231782 0x20ec4908bc883a3 0x854108854509f2) (w 0xbec5be85610aba 0x22941cc839f0746 0x20245e088b303a2 0x2e44238879483a3)) (q (w 0x220c1d18399073e 0x25962e4896c85f7 0x17241c184171225 0x2f062b7893e9227) (w 0x18325e4c5430bb9 0x5225e5c6190b8a 0xfd43154bcd81de 0x7445e58bb88c57))))) (q (q (q (q (w 0x2e425e7c5630abe 0x1d2c12c861b0c56 0xe641d1839f04ce 0x7445e588b30a52) (w 0x20242b385630abe 0xbee32082fa8c57 0x220c078871d10a1 0x12dc3da811114c2)) (q (w 0x233c447883b05f6 0x18442db85cd0906 0x14a4404862b0c1a 0x157c0e88bcb1166) (w 0x2efc5e788230ac6 0x22cc1d1839f0732 0x158c2af81d11796 0x3c40848b7c85f7))) (q (q (w 0xb443983410e26 0xa3c27c84fd0a8e 0xe8c1cf83990392 0x208a1a0c5610aba) (w 0x20ec1a0862b8546 0x16dc2e68483111e 0x22cc452860d0c22 0xd062b1855f1796)) (q (w 0x11bc44186410c55 0xe8c1cc839f1722 0x158c2af8bcb1166 0x2efc41d83410c36) (w 0x20241cc83a3073e 0x157c0e88bcb1166 0x19aa17dc2fb0ac6 0x29941c882210556)))) (q (q (q (w 0x114c56c84ef149a 0x8f436f872112c2 0x9a42b386fb0df2 0x28142cf84e1146e) (w 0x14842a283f30fca 0xe6447a85dd10e6 0x21642a983a3073e 0x24fa1a0c5e10af2)) (q (w 0x13bc11082ab08a6 0x2b645268a65047a 0x154c2708a370ace 0x18ae29585e110b2) (w 0x223c38ec34d06ed 0x151427b8aaf0642 0x1f925dfc5610aba 0x261c2fe8bbf0c56))) (q (q (w 0x1b7c390896111c2 0x167c37d86f90dfa 0xe6429583f3140a 0x17842bc83a3073e) (w 0xfd426c889a8c57 0x280c482848307c6 0x1c3438a88e10dfe 0x22cc2f085790ba6)) (q (w 0xd0445985290682 0x99c3a582fb116e 0x20241cc83a3073e 0xb44b7434184b2) (w 0x51c1c7848b0922 0x152403b89e1140a 0x2e44202887307ea 0xe7c3a5861d0c56)))))) (q (q (q (q (q (w 0x13662bc83990746 0xe3c026802d0d0d 0x27841c68bb1028e 0x2294439854700ee) (w 0x24142b383e307e6 0x174c38a86ff1522 0xe7c3a584d91166 0x22dc2bc83990746)) (q (w 0x51c5da894c89b3 0x1dc4f0802d1762 0x22cc43984f70c3a 0x148c294852b114a) (w 0xe7c12c84d90a42 0x202413385610aba 0x2e4226cc34105f6 0x116c30e888308de))) (q (q (w 0x14ac45288b310e6 0xe6429085230a52 0x2bca37ec3a3073e 0x1524502848b155e) (w 0x18ac5c8887307ea 0xe8c1cf83990c3a 0x2f0a315c6fd0af2 0xfcc452887314ea)) (q (w 0x1bfc54889050ace 0x18ac45985d30e2a 0x22dc2bc855d0dfa 0xd0418084d916fa) (w 0x2024133874b05f6 0xe8c1cf839904b2 0xbec5d788aa85f7 0x22ac2b0855f0a1a)))) (q (q (q (w 0x1fa43a2434185f6 0x6dc27c44d9842a 0x1bf65dd88b28c57 0xe7c1cc8b7d0682) (w 0x24841ff47458746 0x157427c82150422 0x148440488a50ac2 0x14323a5c0b90ba6)) (q (w 0x157c3a588b3175e 0x1d2e17d88ab0ac2 0x157c2b0850d1771 0x4fa53ac2fb1156) (w 0x43421d4a9181ce 0x202429f8b4696fb 0x20ec17d88ab14ea 0x185430d84c494eb))) (q (q (w 0x231c45b85cb0c1a 0xe7c2af856302ee 0x1a1a306c4350746 0x642463c0dd01da) (w 0x50a5dac04d0092 0x25e418d80dd022e 0x1c04310831a9773 0x2eee3a287e9023a)) (q (w 0x1fa45dd8bb906d9 0x50a5dcc745073e 0x29d44114bbb81be 0x23843064bb99772) (w 0x1d2c386883b11a6 0xbec45581d1111e 0x135a306cbb90f6a 0x82c38083010886))))) (q (q (q (q (w 0xd7c3f486210636 0x208c17d88ab0c1a 0x4fa105c74514ea 0x73c18d811901ba) (w 0xc8419388a509fa 0x13641bd837700a2 0x15743f4820b1136 0x29d441183470ac2)) (q (w 0x1d2c38b89a90e8a 0x21cc1a088b30a6a 0xbec455860d06be 0x82c0b288828417) (w 0x18343a28a751046 0x120c5da87b48417 0x20ec46989a311ce 0xd1c0e8874b0e1a))) (q (q (w 0x22ac105836b111e 0x24ec41141d185f6 0x134022874514ea 0x7460e888830416) (w 0x7ae28f81eb0a29 0xbec45585610abe 0x29d44118b0903a2 0x233c5e3420b8e8a)) (q (w 0x29d441181eb0b6e 0x22ac3a285610abe 0x82c44181d105f6 0x7ae0258a3a83a3) (w 0x82e08c80df0289 0xbee01680ab0635 0x364234847b0d49 0x248427c40d98c4e)))) (q (q (q (w 0x157410a8211114a 0x88c27742118ac2 0x173430542158442 0x2efa111c55f0ac6) (w 0x5c21a0c3ef0a56 0x9a2013c173004e 0x44c51742698a46 0x119c564444386aa)) (q (w 0x11ee2db828a88d3 0x1bda26cc04f0c2d 0x13c1b7455d8cd6 0x84610888088c17) (w 0x226a306c5e10be5 0x185e2ee861d08de 0x278443983410685 0x10bc40483991546))) (q (q (w 0x16d423b879501d6 0x1ccc44189870bb6 0x2abc4478ba50c2e 0x226c28688ab0af2) (w 0x22dc2b0855f0c3a 0xd063b885dd0c32 0xd34295812f087d 0x743f5412f87de)) (q (w 0x13b41aa83530752 0x13844a88673079a 0x116c45285670a46 0x178442c85531106) (w 0x21cc37587310dbe 0x261c39b86d3025e 0x15e45d287330d76 0x223a097c46f0916))))))) (q (q (q (q (q (q (w 0x22ac1a0812f155e 0x187445b889b0a1a 0x17742b0855f0c32 0x2cfc316865e825f) (w 0xe665d7812e8683 0x2f2a22dc3430855 0x157c2b188b7160a 0x21cc2a488088aa7)) (q (w 0x220a2afc3cd07de 0xf3423784831226 0x14841cf887307de 0x159c2f088ab025e) (w 0x1484245855e873f 0x22dc2b385e1025e 0xb6c46c455f8c32 0x22ec2d487d88c2f))) (q (q (w 0x2e9439986bb0dd6 0x2504447462d8916 0x17144a085528cbf 0x197a2a9c4cb116e) (w 0x14842a985790c5a 0x152443983991156 0x2d1444d4553825e 0x2d042fe45538aa6)) (q (w 0x22dc32fc5790bc2 0xc3416d82bd0aa6 0xe6445581d10616 0x154e0978545114a) (w 0x202237bc29311b1 0x157c44745538aa6 0x15142a488a5073e 0x186445b812f1156)))) (q (q (q (w 0x154c404861d1136 0x27041bb412f8732 0x3ac0a1439989da 0x154e4c28a02873f) (w 0x1f622afc3eb0b41 0x154c39985a90dd6 0x1d161a685791406 0xdba3a5c3210865)) (q (w 0xc9c21447e98092 0x1dc409786fc8fd7 0x123c2c185fa8dfb 0x104c24984388ee3) (w 0x15fc2cf4859869a 0x404083862e90e7 0x178c15f85f28203 0x167c10f8598914b))) (q (q (w 0x244e101865a9157 0x1bfc2b683a90b31 0x186c30849218e2a 0xefc1e183769277) (w 0x244e48981dc930b 0x1bf2517cb630df9 0x2a1a51dca2f0286 0x1844634a758af2)) (q (w 0x2b2637e8143028e 0x46c343c1630d0d 0x29043da8a3b022e 0x174c38688e11076) (w 0x4bc45986fd145e 0x47c46386868f6b 0x1ed44478ac90c42 0x22cc1ff81310dfa))))) (q (q (q (q (w 0x182426b4687825e 0x3c414484210b86 0x15841d1856301ba 0x14645db42898dfa) (w 0xa2457b81430252 0xc2c18682d30f2a 0x1bf40e8861b128e 0x10d434388b71136)) (q (w 0x74609788b307fe 0xa2641d812f168d 0x744447861b0445 0x74644d8687116e) (w 0x4bc459852f0421 0x208a0e8c1d10a42 0x142a0e8c1d10512 0x15e450182118b46))) (q (q (w 0xa2607f81428447 0x27821d1ca6101d2 0x1ac54843ff81d6 0x190423788828843) (w 0x74437e88231012 0x1586089862683a3 0x142a221c1d90885 0x7422b1c23d0486)) (q (w 0x4bc459883b0546 0x746089862e825f 0x156c100863d0c6d 0x23fc1a98ace8403) (w 0x18f61e289148c13 0x189c10086090d49 0x2584469840d0002 0x182623383908403)))) (q (q (q (w 0x17ca13ac2ad04e9 0x8742d046878bc6 0x126423c83908dfb 0xd245c947958926) (w 0xf142cc47b58652 0x179c55d43bd877a 0x9d41e286649013 0x2b5c2d389c90bf6)) (q (w 0xd34332829684eb 0xa5c31b48238692 0x11e423386a49077 0xc8c1a787b49107) (w 0x126c08a843c8647 0x41c886430786 0x35c018840d034a 0x15e441d4001818a))) (q (q (w 0x4bc17641158bee 0x85e097821685db 0x26aa2fbc12f11d9 0x4bc3184643825e) (w 0xb5e09782d68c63 0x26f23dac12f131d 0x4bc50e483b825e 0x226e0978a9c911f)) (q (w 0x22459c12f13ed 0x4bc4fd4009825e 0x9960978264916f 0x4a007c12f001d) (w 0x4bc5294013825e 0x23b60978af0918f 0x253a47fc12f12b9 0x4bc32a4947825e)))))) (q (q (q (q (q (w 0x4ce09781328cab 0x2dfa495c12f1255 0x4bc0c5494f825e 0x257609789968317) (w 0x26d24c7c12f1739 0x9c431b412f825e 0x26ae11d8586932f 0x265a4dac2990c6d)) (q (w 0x96418145e38bc6 0x26f60048708932f 0xb22275c5ef09d5 0xb4c18342c98c76) (w 0x24fc16e84a29393 0xb2c49542dd966e 0xbcc30d830b060e 0x1d5c3ba87530ed2))) (q (q (w 0x27ee152883e93ef 0xa9c3ba4a1d8eea 0xa8c3ae4a2f904e 0x294e0ea8a8a9477) (w 0xbb2548c2a3104d 0xc2c1868a9d85a2 0x20ec17683069577 0x2aee55d825f04c6)) (q (w 0x26f2564c2a30e11 0xbb24dec013001e 0x2b3e183830d04c6 0xa3a578c05306f5) (w 0x1e3a582c1b3035e 0x297a584c6a71546 0x3fc08d85b7012a 0x5640c6818f0576)))) (q (q (q (w 0x99c131892b134e 0x256179830304be 0x1c2252fc06103c9 0x52457b811700d6) (w 0xa8c36c4b418286 0x44003800d168f 0x2dfe151883e96c7 0x44003800d0db1)) (q (w 0x115c59584a2973b 0xa9c51d44578b46 0x28ee49583028947 0xa944074b2b8bee) (w 0x2ed613b892a975f 0x2ede176892b0615 0x2da01cc039167d 0x46c36c40b78a76))) (q (q (w 0x2ee61a7843c967f 0x1d6a5dfc4e109e1 0x3564d7875101aa 0x181e2e582f70c0d) (w 0x2aea4d7c1131771 0x20cc3e28bc38c36 0x186c5674bc78262 0xa943b4875705a6)) (q (w 0x1d425e3c131178e 0x11f45e38781054a 0xb4c04a4bc788de 0x25640087db0f5e) (w 0x16ec169861b128d 0x103404a880181d2 0x186c3bd8aba812b 0x2543be878d128f))))) (q (q (q (q (w 0x11f45e3846f0906 0x2c457b8706812b 0x143c680e90b76 0x10d43c680e90286) (w 0x2f1c237847d02ee 0x159c27a4095812a 0x2de0e480b68b77 0x1df61a684e10731)) (q (w 0x251c5e388010129 0x25604a847d0262 0x2b3c16682d5176d 0x1fcc5dbc61b128f) (w 0x206c23e877f0f82 0x26a04ac09508de 0x39c383409b811e 0xa8c4194bc781b6))) (q (q (w 0x2f3e23780951797 0x1e025e8c2a70eb9 0x1fd63e287f5176e 0x254151847d179e) (w 0xf725e7c83f012b 0x6dc2e9870f0ace 0x2d5c14888a90ff2 0x2a4407482d313c2)) (q (w 0x1dd423e8799101a 0x25604a8bcf054a 0x1dd21eec1591475 0x3c00a4a3b854a) (w 0x20ca548c0090026 0x27e43ae4bcf8fea 0x1f145e1880e93f3 0x2f4e098846f1066)))) (q (q (q (w 0xa943ad84e713ed 0x11bc04a813117a6 0x2f4e5828bc289cf 0x20045e1847d0ef5) (w 0x11f41d1878c9003 0x55c0c543a39002 0x139c1d181309003 0x1dfa1d1c09508de)) (q (w 0x206c5db84e788fa 0x11bc09883a30f82 0x1840ab87088747 0x1f0409f818b00d6) (w 0x2f562378bca8317 0x11f43fa4bd78746 0xe8e1d182a317ae 0x4bc30385b9141d))) (q (q (w 0xe8c50e47f5842e 0x2f66479887697af 0xdf436487f70ff1 0x144035806107e6) (w 0xdcc5bc813f0e9e 0x2f6e23e879896f3 0x1c5c4d48b7901d2 0x298407f8bd90ec2)) (q (w 0x20345eb8095104e 0xe8c5bf40958746 0x55c4d64095812a 0x1e8c16988bf0db2) (w 0x189c01980bd13f2 0x126424983130d4a 0x1d7406680c308f2 0xe8e04a849d0262)))))))))) (q (w 0x10f401881010f29 0x10343ae80cd0746 0x2542e9870d11a6 0x6dc21385ba8203) (w 0x2f45ab82910ed6 0x174c38786df152e 0x40409882a50747 0x203)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3813571724458719117348580249998586405498036230),(2,117658348609669),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,126033025614159698469126149),(16,103366240837765),(19,103364630364293),(20,68916630976875148755771549),(24,67),(28,886453928013460644046087569431),(46,1031441426146295955),(51,2089209),(57,13490135188),(61,567635518703615654761033194116099912826885),(65,846771848238760069),(67,108313439240333),(69,53199119352651849338519687),(74,567520080482197589),(75,206716307038281),(77,6494042131301458346120),(83,130869245464505973024653331),(90,136904768659604),(91,1040457421158785193),(92,25233924197),(106,810733705034899477),(108,17613995142105041031073924933650268164),(128,3671492508606812323850774664355861),(138,1022660578643478133876143570994),(151,1040433780048076967),(152,168),(153,9445881505700933525661),(155,1031423831812841620),(156,257522661737839327822798422036),(158,117107921592453),(160,84122706968597),(166,1022563257273840241868556894227),(173,9224371956382669463709),(174,1108007568553951367),(177,92919001415813),(178,118211795656857),(191,38386973688830349721944086),(194,140204444549345),(197,4503140641507796221498039943200820),(202,4685968447862620012592),(210,15089819494550180372486),(211,138003005079700),(212,1040449724912705683),(213,4990047236500344315685013342699654),(214,1616862093402497118),(222,1315079681447600132),(223,1315106070263595045),(224,1315106069726666756),(232,123615875086332472095555588),(233,1026919682631049348),(237,1324087980348203014),(238,1324114368627269638),(242,126455515504774),(245,11208433799),(256,2531760464959142639275102505317450561347376994478089879556),(257,1769972931565568044),(261,968391028141875336),(264,13208422760010325221414),(266,13134550210374361653293),(267,102266259734690),(273,115465624213968196417077286),(274,1616862093402554430),(279,122060220457095),(281,1941645),(284,1720444884831576111),(288,1657381842846081063),(306,102266460979345),(308,572013784303386672),(314,519972560056396412634057443997034027048978),(319,126035018141776923609833493),(320,1724939137671037008),(321,1035941177416278153),(322,17181712591),(324,10268868631),(331,222108194734179),(344,122060220211335),(347,8560081976655523029127),(348,77380661420849021262217422),(356,32038784983802034472189980),(363,851279847053607069),(364,140754602959063),(366,144295676237479092629783422816950273032236),(374,140200551743650),(378,77078245219249011094184093),(381,7342691439533838475398),(391,80273342496835),(395,218259904036963),(396,887298196832829572),(397,896305396087570564),(398,950348591616016516),(399,124804368744580),(401,2150158273491421285300415744196626),(406,11953868503918762827780),(407,11953940565911115702276),(416,59485062437019034444379789088444694532),(417,1026932878649892996),(418,1026937276964839556),(427,12027664488512367419431),(428,12027736546106405347334),(429,12027736550504854511622),(438,963883583378350214),(439,1035941177416278150),(440,1035945575865442438),(449,1121518367436087431),(456,15053020595190753755202),(458,923326993851793540),(460,267426484283635819374929559620),(461,932334193106534532),(463,117108525703318),(464,986377388634980484),(465,448185376945541568739038920725),(466,119860593524899),(473,67707446857794294348103816),(475,9150553421901131186296),(476,1121518367436087446),(478,1657384043480211527),(483,1860056470931497033),(485,136905708085417),(486,38387896264764402701156432),(491,1657456061760471120),(494,57430913168664008729010331),(495,16040902799),(511,959377232891191449),(512,1108007568553975958),(513,544988887534608416),(515,123159329702032),(516,1071984270166769830),(519,262468981064678267941168398340),(528,761194658957279365),(545,108211478896886720403791879),(548,122060220711062),(551,1013428127551529110),(554,12654961887705280823366),(555,3992004913288940323454209287984094064637657118),(557,8412674679794598215812),(558,117111478526085),(564,11953900031864933490692),(573,135802303979684),(578,119687567288493311217205314),(579,122408425186410819356295234),(586,12617982821817683009561),(593,10201538613),(594,2555846082063747991168796903096350),(605,1148538315596882077),(620,1108003719927357575),(625,815235655193903188),(627,98966516178996),(629,15237501552774313713714),(633,10268868741),(646,1121527164670107874),(648,1585320401456799761),(649,1148555360644874430),(652,14295670931),(654,70126110207819738898407560),(665,206716307021897),(670,7379161553578062700611),(679,109962438058089),(680,14295400595),(681,38387896242240905932324934),(686,1652879341253935148),(687,13577290084189758627888),(688,119989097627488584571437060),(689,13208337187768711503919),(698,15906472108),(707,13503584176538181550126),(711,139654017630414),(712,131407076245678),(713,139654017433774),(727,1896082519909613618),(733,1603338648727093284),(753,1860040527677186103),(754,1720444884026613847),(758,139654822838458),(763,105014904504479),(768,14093884489945752133694),(769,9482775003198496850098),(770,141304090321071),(771,9408965504507206557855),(772,15053020592441974685762),(773,1035941177416278183),(774,208915732987964),(776,1153061708313116862),(777,7896021713497137275014),(779,210019539738727),(784,118209647943827),(785,12751183921),(786,1769950938648330244),(787,1787965337157812228),(788,125357748232264),(789,1062977070778040357),(790,38387453524891685003911241),(791,1842008532686258180),(792,9187509997278986576008),(793,129660319644891343849947155),(794,3547445),(795,1860053722890649650),(796,3350797),(797,1751958533056086060),(798,1720444882952773703),(799,14352044320389790793794),(800,117110136447129),(801,1153018272503029917),(805,3547417),(806,3350811),(808,3547423),(810,1153010575720292497),(812,3350821),(814,3252519),(815,572013784303386684),(816,3350823),(817,14499618272979467206722),(818,14942340130748496445506),(819,1783483730447679532),(820,1819512527466643500),(821,1842030525603495980),(824,3350833),(825,1612358492500041798),(826,1878068121400131634),(828,9187514494832574906515),(829,12101532540045925859396),(831,3547447),(832,3252537),(833,1040453574143393993),(835,208914457526331),(836,3252549),(838,3252551),(839,3318085),(841,8560320698774741164228),(844,38387195193896963441631249),(845,3481929),(846,15827774833589406449672),(848,80273342496875),(849,92368775725188),(850,14610298737421724516418),(851,1026900988382969956),(852,900800198816596040),(853,954843394345042004),(855,2941269),(857,3514709),(859,31133566489239492302766102),(861,3449175),(863,3514711),(868,1143994578694602878),(873,3514721),(874,963850593599782998),(876,80273342496822),(877,1035908187637710950),(879,3416421),(880,3449189),(881,3481957),(883,4501501006575768666150),(885,3449191),(886,3481959),(889,684627416702812184),(891,1720444883556556839),(894,13577290084189959856173),(895,3481969),(896,10268885125),(897,3023129),(898,12950091770787864870978),(899,1008886589873487968),(900,810728206269186100),(901,657604719426961424),(904,544994933439070225),(905,4464575988282216226838),(909,7047430921820389957686),(910,99135754595085519656919108),(912,3416445),(913,1117012568181407864),(918,3137893),(919,38387121406910771925082141),(926,574473093641759578005508784260),(927,1153049059701104804),(929,1031423831812767891),(930,38387896246749453831823433),(933,14295400517),(938,66527232278596),(940,38387195193903562189226006),(943,125908511531209),(944,25233924169),(952,14093884496543895789647),(956,14021128834667986165805),(958,267426484357436310317410361412),(961,1108007568822427798),(962,8486403092793753395252),(970,123315119551120691188899906),(973,136904567349417),(975,15200585535083281694728),(978,33249445004552116728627268),(979,711649014467035166),(986,1044961022799610052),(989,9150490364358582894712),(991,1108003719121903763),(993,8458606640825314068308624958464037),(995,983027757818548728225922727940),(997,1035926878865449012),(998,9187591007088039657496),(1000,12618036865012607426579),(1002,9187509969790390550692),(1004,108202919607636519910301769),(1006,108202919607636520111628361),(1008,139654017458353),(1010,1026940575633997924),(1012,1035941177416278159),(1013,12544240880419607224340),(1015,9371914347487110922366),(1018,5172586444332014540822760685584543),(1019,1031423831812808851),(1020,9371972920119111884869),(1022,125908377288905),(1024,67101360449850463573147795),(1025,708130114515669463339425308694),(1026,267426484283635822124312592404),(1028,1720444882952609823),(1033,1026919679208005684),(1041,2150183035919168982243682177048642),(1044,1031441426146336915),(1045,125352446599222),(1053,103915996954786),(1056,38387453493361538668937248),(1057,125357748330601),(1059,7859263343234412232836),(1060,12654952880505891864644),(1061,9408970012502665863330),(1063,1148541614467334303),(1064,959366238378950809),(1065,140754602557615),(1066,9371954918370355814558),(1067,12101532526851584630801),(1068,12618144960200965808201),(1069,14430150852),(1070,14315051745353585434628),(1072,1116972980930379896),(1074,12617908287),(1081,13577375652582880043056),(1089,1783483732259881026),(1095,103915527094429),(1101,1153018273174143135),(1106,208914457518133),(1109,1657385142991847469),(1113,1153025970359517329),(1115,1153061704957182097),(1117,12618036868861838114889),(1118,126451958226998),(1119,846776247090651269),(1120,210015244501054),(1121,1720444882952577055),(1122,1540282755446382614),(1123,1153021021282099345),(1124,69823140833611887920095368),(1125,17114603728),(1126,74357129229057803783684231),(1127,99517748977817),(1128,1148536116574019785),(1129,3383639),(1130,2810185),(1131,1720444883153903647),(1132,210015244574782),(1133,1540282755446104086),(1134,16846069908),(1135,1148539965200285846),(1136,3383679),(1137,3137917),(1138,7822108621017824526366),(1139,12617964806318856790047),(1140,968391031363379333),(1141,3121521),(1142,65894390187793823386845316),(1143,13208364209916567396422),(1144,3137913),(1145,110512261243030),(1146,140754200109225),(1147,1544781406935744532),(1148,1148505326489878670),(1149,29319919505397767626555414),(1150,3137889),(1151,8449622213886123122823),(1152,815246651652620424),(1153,17114603742),(1154,13577348634285194215472),(1155,2941271),(1156,1153014421393047606),(1157,1153008374079094814),(1158,3416405),(1159,8707894651363880632489),(1160,74357498236005668642955430),(1161,32040297616812779986280454),(1162,210015244632158),(1163,9076843046387410083975),(1164,115465033918161135642271766),(1165,7933005284632488460420),(1166,117112082899145),(1167,210015244632126),(1168,207265324662861),(1169,999917328266420359),(1170,12101532526851450413073),(1171,689132662241525788),(1172,135802303979668),(1173,102266461036706),(1174,117111747322004),(1175,136905774579798),(1176,13577290084191100600337),(1177,7379386762146062336052),(1178,124825649627337670324174870),(1179,3023207),(1180,9150274193224595308596),(1181,1148548761964495038),(1182,9371635122109512581172),(1183,262470492037476332793191841836),(1184,17181909207),(1185,103366240968851),(1186,117110606307475),(1187,1153061703682113693),(1188,14430150804),(1189,1148541610709139598),(1190,70125962606845551457730696),(1191,1013429776953188487),(1192,1603340847884836900),(1193,1607831801718931476),(1194,257522057164249056065618214932),(1195,1026904286045216792),(1196,127554691555464),(1197,63778253305456582278062212),(1198,846773498512949407),(1199,1013428126947205270),(1200,3383655),(1201,12618036865013211799574),(1202,136904567349449),(1203,38387896273771600412131376),(1204,1040442026653720711),(1205,1044934630963486856),(1206,136905708314825),(1207,689133764974657566),(1208,3121509),(1209,16712007911),(1210,10268868617),(1211,1873556825594003504),(1212,110513066549381),(1213,1157562007659987028),(1214,86321931550853),(1215,13134568226422340083780),(1216,8560320698775009566884),(1217,110511187476615),(1218,12101532538946816909380),(1219,3449161),(1220,272378244514564324466885181462),(1221,257520848090832965900962103304),(1222,13134550210373355151433),(1223,1153018273308360861),(1224,1067480668727222408),(1225,11990861078954968186946),(1226,1878058225996628004),(1227,12752224305),(1228,257517220870620737397615394824),(1229,103366241001619),(1230,140754200363239),(1231,117653515968537),(1232,15301713974),(1233,1540282755446382662),(1234,116553870123033),(1235,1148555905367113890),(1236,3514697),(1237,13503584176538181550129),(1238,99516339667092),(1239,12617964804669790674951),(1240,8412616116498780954676),(1241,1026930671908069430),(1242,124826092322162295106363431),(1243,12617964804669589348377),(1244,846779544954445964),(1245,114861087431616193937047612),(1246,981897982156111924),(1247,3023201),(1248,2924873),(1249,255044968012293734397047472150),(1250,2109568691251538281200733216997384),(1251,109960827248721),(1252,140750240522397),(1253,210474592166713568188476604424),(1254,711616573504430103),(1255,7822131125819473125460),(1256,14295908373),(1257,8560320698775009263749),(1258,846764151657365651),(1259,8523395679379461947524),(1260,810695765172363287),(1261,29319919505393919335858198),(1262,208915396993069),(1263,84122706026505),(1264,110512261243028),(1265,4685959440663499751472),(1266,123151745196057),(1267,1044961022799618212),(1268,118211795779732),(1269,572004987136565279),(1270,15301812291),(1271,15101313105),(1272,103367843513964111937658905),(1273,13208364209916567248966),(1274,8560226109437932544153),(1275,54710129021675303019462680),(1276,702645110458204181),(1277,139646433435673),(1278,12101532526851584565256),(1279,9408839390520346402970),(1280,77681158607051135160295560),(1281,1720444884832018526),(1282,4685968447862150398000),(1283,3137895),(1284,16712122593),(1285,1121523316177813670),(1286,846771848238760081),(1287,631419243840446821342454792354),(1288,16711950551),(1289,196271013724220),(1290,4501460464281638633508),(1291,1108009218089869510),(1292,7859209291242790887558),(1293,31133418915280302805082134),(1294,139648178307193),(1295,9445881521099733999775),(1296,1062975421308764229),(1297,15053020599039849799746),(1298,110511455936645),(1299,103366240018453),(1300,139654017376430),(1301,267426484283635815526437519368),(1302,314470321470415540720478142508),(1303,1144013271600185465),(1304,12654934849062871531528),(1305,16711999689),(1306,609136020496080754009288392838),(1307,572013784303271974),(1308,7859258840735571787910),(1309,1143997876692525111),(1310,572013784303370278),(1311,99517748945029),(1312,1720444882482815007),(1313,1607845547359404080),(1314,13208422760010325221446),(1315,68010305438936717872816274),(1316,140752589529289),(1317,544991085148373009),(1318,208915397386300),(1319,9224480049372071608498),(1320,87421443178631),(1321,13208620918393929523301),(1322,16711950558),(1323,8781505959233355767953),(1324,3088727),(1325,7822126636516986896468),(1326,25703686248),(1327,8486285993161497190537),(1328,4464580491881843695638),(1329,75564874335441879278280861),(1330,1612345298024783945),(1331,572023680109625406),(1332,1035944471051493460),(1333,202317321011248),(1334,1035945576267300947),(1335,959382182505652377),(1336,9371792768440791842974),(1337,124807187701924),(1338,108203546796935025296744486),(1339,1144031963700273247),(1340,12101532526851450347528),(1341,124806717800596),(1342,968391031027835033),(1343,13134550210373489336356),(1344,1013430327111630998),(1345,1148541614467629206),(1346,17180385341),(1347,108202919607636519171989542),(1348,92919001432199),(1349,13208364209916567396390),(1350,8560329696077853819015),(1351,27918278760),(1352,981897982155915292),(1353,13208332683068834390054),(1354,85772108210200),(1356,14295908485),(1357,99135754586070623149162501),(1358,1148522921024987298),(1359,900803498022150168),(1360,968373436358566035),(1361,92919269892229),(1362,959382179284066437),(1363,135803981471877),(1364,4685927905018734149668),(1365,4686022493256701952060),(1366,1720444882482872351),(1367,16712007895),(1368,105011816611870),(1369,10537345157),(1370,117112082702493),(1371,117112082702469),(1372,1540285504695230486),(1373,1153061704487477410),(1374,7221384602531700378310817012285462),(1375,115758115495227372037423126),(1376,15385134050509878386741),(1377,25502244924),(1378,208915732930620),(1379,1720444882952626235),(1380,6641485465757173096503),(1381,13208337187768912715823),(1382,3088741),(1383,1153061704957239458),(1384,1013428127148531847),(1385,13134568226422474448964),(1386,1603338648727167012),(1387,210015244607582),(1388,13134550210374361784393),(1389,9076870067985376272585),(1390,1004420922859765790),(1391,1711434935388479533),(1392,118211795656861),(1393,99135754568059523376398344),(1394,959382181498822790),(1395,4686017987457581506591),(1396,14295654548),(1397,968391031027835037),(1398,1603340298196131908),(1399,1720444884026376251),(1400,99135754491495030974455815),(1401,981902380337037398),(1402,1040453574143418569),(1403,10268868743),(1404,8560329699926614810760),(1405,117110606307481),(1406,74357129229057800495366290),(1407,210015244574814),(1408,1657381844255637552),(1409,77078245480477032680317118),(1410,12148039828),(1411,12617949347),(1412,68915007406661793116618780),(1413,103915996864540),(1414,99516809453716),(1415,139654017433777),(1416,12148039837),(1417,12148039708),(1418,1049431632984088724),(1419,70126110207819738898301060),(1420,15436906723),(1421,1044949476249747589),(1422,959382182505652371),(1423,1040455223679312073),(1424,136904298799273),(1425,1031427681311695017),(1426,7895918079571503816727),(1427,139654017458350),(1428,17114800343),(1429,6936813535814825033887),(1430,9408911461862038323398),(1431,27649843304),(1432,9408961004756541432034),(1433,981886983952621719),(1434,1108003720128938134),(1435,2576128490155799620174094440783916),(1436,16712007905),(1437,123709018464415),(1438,1724945734069534770),(1439,5866753749205551972406),(1440,6641589062293907472436),(1441,12618036868861838041110),(1442,17114800353),(1443,657599221734514741),(1444,13490135190),(1445,125908377215124),(1446,2576128491667288936085707345477676),(1447,1585320401456848913),(1448,15906472125),(1449,17114800360),(1450,1477237857550147654),(1451,1031427680908943508),(1452,136905171460325),(1453,14130701413602044952646),(1454,123709488226505),(1455,118207768756359),(1456,1121524411662123108),(1457,10939736117),(1458,1031441426750709908),(1459,12101681162681919782980),(1460,4464580495730872451108),(1461,1040449725517054102),(1462,136904767750198),(1463,9445881514501254660255),(1464,8707908163812835532964),(1465,136905708331177),(1466,1108003719927685270),(1467,8486263457566811160592),(1469,9150292209824074612856),(1470,12617996332616565317651),(1471,139646433435701),(1472,8560050448708479811719),(1473,12986944728737324982289),(1474,9187383869000824160409),(1475,125906632220841),(1476,31133566520765789206003734),(1477,1153058409374793782),(1478,13577299091390355546160),(1479,136905774579814),(1480,1008926177124515936),(1481,262470492037476332790507159556),(1482,116010624778388),(1483,56826191981916165036359704),(1484,140754200338601),(1485,1031442526463664276),(1486,1335350),(1487,1067469673342738564),(1488,1044931881915957381),(1489,13909417055807135875151),(1490,1720444884026662999),(1491,74357498236005668642668679),(1492,8560329705974398263431),(1493,17614096571487847391846150224063021060),(1494,117111478493317),(1495,98964167098393),(1496,10268860552),(1497,12618144951404268347417),(1498,815249950724399266),(1499,1148541611380326557),(1500,12617964804669790404615),(1501,117108257243283),(1502,963883583378350217),(1503,13134550211474074664996),(1504,269902968419197943425664499758),(1505,1148541612185690274),(1506,2150187984958800258232302042628102),(1507,8264848494286016135264),(1508,140754200338633),(1509,123153423269941),(1510,117108257128581),(1511,140194175434780),(1512,83571004325941),(1513,1148541612185690260),(1514,123153423179829),(1517,139648446742613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf763d1871b07b9 0xa440b881af0386 0x1274098878105a6 0x63254bc09508fa) (w 0x1c6c5bcc18f008e 0xf763d187c507ba 0xda44b48bbd03e9 0xda62bb81e30a3e)) (q (w 0xb6c46c85fd106e 0x98c539847b0606 0x10d436c83dd0386 0xb4c2f0849d0906) (w 0x238409880e101e6 0x1e0404a85d30e1a 0x2caa1eec47d152e 0xa440e1871b82b2))) (q (q (w 0x2de24d6c2d3135a 0x1db254bc71b0bee 0x11ec46c85fd06d2 0x70c1318b3714e6) (w 0x3843798a970432 0x1d4416988bf135a 0xf7415287570ea6 0x12742418131086a)) (q (w 0x178423c84990926 0xc4423e870d11c2 0x243420681010852 0x40604a85d30e1e) (w 0x1d6a1b4c71b02e1 0x40608083dd975e 0x2cae181826306d1 0x3345bcc6271105)))) (q (q (q (w 0xec18980a50746 0x23842fd83c514c2 0x1c3446984390bc2 0x40420680950ba6) (w 0x141414b43a38262 0x1a1c15684eb0c6e 0x178447085fb158e 0x18dc2828bc4855b)) (q (w 0x42c13a84eb8646 0x1a14121803b05d2 0x17ec1e283110cca 0x1034469843911c2) (w 0x43414d84ea84eb 0xf1433282ad04ea 0x10e42fd83110076 0x1c8446988e10852))) (q (q (w 0x1c3423c8467121a 0x299c2e98a610e1e 0x9d604a840d0bc2 0x4061ee81010746) (w 0x1e8c23e89ad0f01 0x292c385429b8f8a 0x45c08d86a70d52 0x96413381ed027e)) (q (w 0x71c0e18b5712ba 0x1ea2156c9e10522 0x278415687b114fe 0x1b7c1488b57036e) (w 0x178a156c5d30e1e 0x2cdc5a688d9052e 0x17cc11a85670ade 0x103415682bd1076))))) (q (q (q (q (w 0x199438688e10e42 0x17842e9870f08f2 0xa6c01884990926 0x2c2a14dc095093a) (w 0xa6c0d7829108fa 0xab641186368537 0x1ddc1d1c06114a1 0x3a406e80ed002a)) (q (w 0x25424e847d0536 0x151c49581fc8537 0x4c2275c1c9170e 0x4fa14dc1010536) (w 0x2002282c0610236 0x20c1b445e3822e 0x45c384847d0efe 0x1dfa041c5050f82))) (q (q (w 0xca421480d30316 0x1ac38480a30c4e 0x203c4d78083027e 0x24342828031081a) (w 0x159c41186748107 0x5c1a7862f04e6 0x3fc384843d101e 0x17cc3bf818b0bc6)) (q (w 0x1a9404182bd08fa 0x1c843ca847911a6 0x17842e9870f0e1a 0x124c2418031081a) (w 0x1e8428287c10932 0x4c44f08815093a 0x20e14d80950202 0xc1c18682630bed)))) (q (q (q (w 0x34e495889a8147 0x39c06d83a30e11 0x1e84041847d0efe 0x4c404a849d0536) (w 0xa2453040838202 0x9d2080c1010106 0x20e0418101017a 0x18ba080c3291755)) (q (w 0x17f2061c0c3019a 0x278441642758b02 0x10f401a83788513 0x26a438688d3069e) (w 0x119c156429b8e2e 0xab6189840d0bc2 0x21b4c06b0db1 0x234c21480cf08f2))) (q (q (w 0x1c3c386829b121a 0x124c041840d0ba6 0x2f41444001812a 0x174c387890d0852) (w 0x20c206800117a2 0x9bc15640018262 0xa6e19383110646 0x141409f85e306d1)) (q (w 0x8dc5a642ad8f8a 0xafc2f8859b0a1e 0x18dc1438115052e 0x1b64019810104de) (w 0x70415680e701b6 0xa6c21e80ff13ba 0x1e8c2418329064e 0x1c8438c8635093a)))))) (q (q (q (q (q (w 0x1bfc386896111a6 0x178423c86650e2a 0x1e5432c84930932 0x1c3c23e87810622) (w 0x103404180950ba6 0x2cfa000c001084e 0xa2447980a901ce 0x12743d18001105a)) (q (w 0x604a847d0f02 0x2f4208ac5810b35 0x609880830002 0x10a406280d716f1) (w 0x1a3457f8358818b 0x11e423388830536 0x238448a83c5018a 0x243446984390076))) (q (q (w 0x1c3c386840d0062 0x20c04a85d314c2 0xa8c04140018002 0x265c53540018002) (w 0x17f416d8ac3057a 0x1c5439088e10dfe 0x156c2e9870f0e1a 0x2782041c0010aae)) (q (w 0x2f0c44c409581d2 0x208440387e708de 0x20e0008083116a 0x1c3c33a826d1071) (w 0x1564206855b0ba6 0x223a000c0010106 0x241c549408384be 0x6ac28d40d792c6)))) (q (q (q (w 0x28a428b41ab8a7e 0x21244b141c18a36 0x176a11bc56709c2 0x241c339426f8a8a) (w 0x2364503850e8513 0x1abc33942978af2 0xab629f899c8537 0x2182191c8eb1499)) (q (w 0x1e5a194c1170236 0x12c0fa435988fa 0x120c0db8a9704c6 0x234c37188c50b76) (w 0x49c35686b10082 0x26b405e80a90852 0x103416988bf0652 0x3fc21a80010fda))) (q (q (w 0x1edc193835906d3 0xf16000883d13d6 0x2a5c18384d3070d 0x12c02689010bee) (w 0x2a419081270f76 0x2544d68369117e 0x43f6843505a6 0x22741e2887506b2)) (q (w 0x20f44f587b708de 0x2c9c28f40958002 0x13540f1847b040a 0x22b40db84df152e) (w 0x13d427683470906 0x1b8c21e88c512c6 0x10a435686b111a6 0x2f42068875064e))))) (q (q (q (q (w 0x1fb44d680e110c2 0x49e16988bf0002 0x99c0248087070d 0xc0c0c4817309a6) (w 0x17dc38d8a97060e 0x23645038a8a8093 0x75416d88ad0af2 0x98c480830312d2)) (q (w 0x159c09387bb0092 0x1dcc084846f113a 0x26b407080e910c2 0x17d43f682d3117e) (w 0x25441e89eb0f6e 0x12600083590002 0x2561fc83fd0e45 0xbd2093c69b16cd))) (q (q (w 0x2f0a0b9c217134e 0x402488b90fda 0xbd6237889c8093 0xca2024c0010092) (w 0xda643a877312f2 0x21821c3c4571345 0xfe607683c59512 0xa7c2fe858103b9)) (q (w 0x21d41b488f287fb 0x19f414f43698256 0x258c41181dd0cea 0xc5a213c9af087a) (w 0x1afc33a873711b2 0x178432e84270d72 0x4fc0358860862f 0x3a44d644278a0a)))) (q (q (q (w 0x27ac3db835908af 0xbd43f68bc31172 0x160412d896689a7 0xc5e2f0831707e6) (w 0x22fc3f687bb09d5 0x724169829101c2 0x22e02f808a8ab3 0x156e1e383490f3d)) (q (w 0x11e423383171105 0xfcc02d855b081a 0x156443a808b0e9a 0x218416d87b70bee) (w 0xc0c4f580e104d6 0x22e4148828b117e 0x24ac0e48bc305a6 0x43f688a7170e))) (q (q (w 0xbd4000877306b2 0x12441e803109a6 0xfe4213408b8002 0x4243db87730fee) (w 0x20f404580ff0222 0x1260008049114e 0x1472045c5791489 0x1b6218bc54106c6)) (q (w 0x50c28283f9822e 0x184a213caa301d2 0x109c0a1828f15ee 0x11f43c0442781d2) (w 0x156621a842709a7 0x3fc0f886b716d9 0x6dc07481430292 0x1566416855909a6))))))) (q (q (q (q (q (q (w 0x522adc0e91619 0x52457b827900d6 0xe8c00a45e3851e 0x1ddc2f180dd01da) (w 0x2d145ed89eb08fa 0x184e23e87868bc7 0x1ea22f1c55b0bc5 0x27ac55486a9022e)) (q (w 0x24a415e812b0f9a 0x52457b81f10bb6 0x6dc0b380e90286 0x45c00a4659838e) (w 0x1abe3bb814315ee 0x254a38cc5f7060d 0x11f435785bb017a 0x10344f58613064e))) (q (q (w 0x6dc0e3865917b6 0x1245a285590bc6 0x178e23788328ab3 0xaf450a46598ab2) (w 0x1ebc28287071336 0x27ac2f080e908de 0x1ea2357c1c7036e 0x27ac2ad86af08ae)) (q (w 0x3a458286590ab2 0x14fc2c58b3088af 0x18dc47383868d5f 0x13b436e88d312c2) (w 0x1abc44b84e1069a 0x103444f856708f2 0x1abc44b4387864e 0x9dc31b821709c2)))) (q (q (q (w 0xaf4146826b0b7e 0x85a357cb05142a 0xa342df8277070e 0x1b7435785a705a6) (w 0x2c14206889f0b76 0xe1e237832701d2 0xe1c2d3c46f10d5 0x115c2ad81b70386)) (q (w 0x19642ac80490062 0x115e23e878c870f 0x184364465988de 0x1c6e30c8aba8d5f) (w 0xe1e2ac83870cb1 0x10d441a81c9084d 0x1a9c08b87b0884f 0x4de07489eb026e))) (q (q (w 0x4dc45487f70d91 0x2d140a18af71546 0x1ac318413781d2 0x1fdc2828a7b0e0e) (w 0x3a444a87af0392 0x15d2282c9eb08de 0x1c6c4544559876a 0x3a4582855b0392)) (q (w 0x12421381370a0a 0x8c42ac4137870e 0x29ec27d84f90463 0x109e0e4854516ae) (w 0x141638f88e111b1 0x109c2acc47d0f1d 0x27ac52887b0884f 0x156e35388a900c2))))) (q (q (q (q (w 0x13ec38dcb9f09f1 0x156c2a285db0b66 0x3b432c8423168a 0x4dc269842701ba) (w 0x1562213c049070e 0xe1c09b84270392 0xe1e1a2838e826f 0x91428e804f03c9)) (q (w 0x15245c281f9051e 0xf2c2e385b700ee 0xe4c1e78386884f 0x27ac3d94387962e) (w 0xdc402681468ab7 0x109c0e38b17070e 0x1dc2d985c70c62 0x108c09b85490796))) (q (q (w 0x10a209bc049086a 0x26cc14dc34d0536 0xdc6206882d106e 0x3621c3c34d0ce5) (w 0x268c1bc89850032 0x1b7437288d31352 0x1adc278810d0226 0x1034270834d0272)) (q (w 0x178433a4019864e 0x36627086730dd2 0xa6e20683270535 0x109e1b882d313f1) (w 0x3641a689eb0f51 0xb44495889b0ab6 0xa3c1358277084e 0x109e2068b050522)))) (q (q (q (w 0x1ac402d869b14f1 0xc9c46384290e92 0x21bc3f1876d0ab6 0x2ed41454631881a) (w 0x1e1c58982d30c86 0xa6c4f587a908fa 0x109c05e83710c62 0xa6e09b80490c3a)) (q (w 0x187446c82db1391 0x1afc39b847d0f1e 0x22843b5834d136e 0x103414d886d106a) (w 0x7e214dc1370092 0x18744ce437183aa 0xa6c318c53f084f 0x4b4214429b8092))) (q (q (w 0x1b9446986b312c6 0xd342768a2b0dba 0x14fc4d0883709c2 0x26cc41f875d030a) (w 0x8da096c40d105a 0x21dc3fc88af0212 0x2f0a0c2c40d0eea 0x239c4fb46598fc6)) (q (w 0x234c32c834d136e 0x2f4c05e84290d5a 0x196619384cb081a 0x2f0a309c2d30c25) (w 0x61432c8613160e 0x22a232cc631025a 0x19643ef87779786 0xa6e09b80490536)))))) (q (q (q (q (q (w 0x20cc41b85790c59 0x241c3ee4659905a 0x225c084857912c6 0x169c206846f0ed2) (w 0x1f3623788948f3f 0x1df23cfc6590f3e 0x20cc4d0883707de 0xe623bec82d1366)) (q (w 0x6121ccc3ef0ace 0x6163cf877d00ce 0x1e7c0c280671151 0x12414d85db0a7e) (w 0x159c4dd4185826e 0x1acc39486b10dc6 0x184c20683270852 0xa3c05e847b057a))) (q (q (w 0x1e3a14dc1850b6e 0x11ec14d847d05a6 0x41c5dc4185830a 0x1acc1c884290186) (w 0x1b7437288d3078e 0x268427a847908ce 0xc4206875d025a 0x643b6412d864e)) (q (w 0x45611c81148033 0x10a406183490c11 0x234c35989af136e 0x16ec36e86e508f2) (w 0xa6e193840d0032 0x4dc02480310c62 0x6dc09b8049025a 0xa642fe412d830a)))) (q (q (q (w 0x258447086370a16 0x13842bc89510dba 0x1824318886e8c13 0x21da304c40d0bc2) (w 0x20b431486091786 0x6dc0d78049025a 0x26b43c7412d830a 0x27ac3d880bd0192)) (q (w 0x2d8421388a08c13 0xb7c0a980a6884f 0x1f6446c81010b56 0x1bb439b84290c9a) (w 0x12640ec890d0f2a 0x1af435f847d08ce 0x1d143ac86c10d72 0x182421389630af2))) (q (q (w 0x42420685e113d6 0x21b441a876b0eee 0x4dc0248031025a 0x802053c185035e) (w 0x33436e847908ce 0x4e42788107014a 0x1d7441b84e10d6e 0x2961938031081a)) (q (w 0x32449482d30f21 0x19841fe40c9817a 0x15cc2b88391166e 0x231427a83490926) (w 0x238437189af136e 0x1ac42d5867f11a6 0x10a44aa86b50d5a 0x1adc5c785e10192))))) (q (q (q (q (w 0x103405280190212 0xc9c2e381b70062 0x14fc14d877c8033 0x12401880190bb6) (w 0x4dc0538185036e 0x29603388768033 0x1f3405380190b4d 0x171c5b94019814e)) (q (w 0x32610d859a814f 0x13ec27c802d173d 0x16cc2db828f005b 0x15140e485db019b) (w 0x6602484230032 0x2bba096c6dd12a1 0x4de2f38271167a 0x4e60248b210031))) (q (q (w 0x2c9c1c983451191 0xd8c2048249161e 0x54e03281e312d2 0xc0c241825913c5) (w 0x25ac44b85f7152e 0x384383806502a6 0x1e3416989ad117e 0x27ac3d7856708fa)) (q (w 0x152421188950fb6 0x642f1846f0bea 0x227a0a9c1390092 0x20fa0c2c54916a6) (w 0xd4c47d42018c32 0x22ba10dc48907d2 0x11bc0c242498c32 0x12400c81530272)))) (q (q (q (w 0x13e41998b508273 0x61623d84fb02a7 0x7242a483cb0b66 0x15f40eb850a8537) (w 0xd162b68bc08667 0x4e4024829b0031 0x14405e81488033 0x1e142708a2b100a)) (q (w 0x207440a840d103e 0x45c38440499362 0x159c31880488273 0x207400088251036) (w 0x12600c875b08de 0x8de29f8237103d 0x207c3c28a3112c5 0x6dc1b843fd902a))) (q (q (w 0x35e20686b701ae 0x8dc06b8631103d 0x4412880f0212 0xff206bc019081a) (w 0x206c06b80510c62 0x26c440780490212 0x44128815103a 0x126237840d0032)) (q (w 0x206a06bc5451671 0x12406b823788de 0x1260008019104a 0x8da06bc2590d31) (w 0x6400088251642 0x3342eb40198092 0x1c8a024c5450392 0xb211bc4a90966)))))))) (q (q (q (q (q (q (q (w 0x272a1b8cb5714e6 0x24343e143fd80b6 0x10344b186b70d72 0x2622213c4e1064e) (w 0xdb2278c49906a6 0xce427f44f58b12 0x2e4a27fc5470396 0x16cc27d4571869e)) (q (w 0x18260e583390afb 0x1b221fcc11b07f1 0x2a2a309c11b022e 0x6dc4a84225844a) (w 0x79612281e48c53 0x1e32122c1fd03f2 0x2cdc2fe46319546 0x1c7c23c873713ba))) (q (q (w 0x24d435f84990926 0x15e44b18745069a 0x1e5a330c5e1081a 0x1edc194847d1546) (w 0x227430d88b913d6 0xa742fe46998002 0x1ab44b088e10a1e 0x124c08681010852)) (q (w 0x1d141a686610932 0x1ad62f0840d0af2 0x10840a180db0789 0x20f434c847d0f2e) (w 0x11f431843c58002 0x1ebc08d81170e0e 0x20cc30c889f13d6 0x1ac2210c3c50c3a)))) (q (q (q (w 0x1ad40628141024e 0x124c08681130202 0x1d141a686610932 0x3162f08031081a) (w 0x51c0a18061178d 0x108430e847d0f1a 0xa8441e4127878a 0x400c81418ee6)) (q (w 0xb9c2bf893e878b 0x277455685fb1012 0x11e423387210e6e 0x127446286b90d7e) (w 0x49c1e244218bc2 0x11e4233893e878b 0xf1630e83c48c63 0xf1434cc9e50ed1))) (q (q (w 0x1082093c1270032 0xaf443243c5820a 0x49e23781268843 0x1ac63db81111079) (w 0xd3445d85a308a9 0x1cb457f44558e8a 0x109c2f784ec8d6f 0x1ae436f84e1064e)) (q (w 0x1eda213c40d12c6 0x190c360c83d13d6 0x1ca63f6847d0f2e 0x24ac3cb82cd0145) (w 0x27ac394847d0f6e 0x2edc1ac47298fda 0x1fb441e87291172 0x417a8001024e))))) (q (q (q (q (w 0x20144ef8a2a8e53 0x1df62a285d68eef 0x20e05180830c85 0x156e23e855b0f22) (w 0x11f43c8479f8fc6 0x1e7c4578bb70f87 0xab444b87e3106e 0x2f402889988f3f)) (q (w 0x3523ecc143028e 0x159c3ba8805176e 0xc9c270840d01b2 0x1d741368757069a) (w 0xc9c13e840d0fb2 0x1e7c21380ff069a 0x159c193877681ab 0x109c07f80d50ed2))) (q (q (w 0x1e7c270840d069a 0x28c15e8a4c81ab 0x27ac31b890b0e3e 0x21da06cc40d0bc2) (w 0x138400080d9168a 0x1ca409388f504da 0x242443587cf0032 0x43cf80d511ea)) (q (w 0x11bc39481270032 0x366150878081ab 0x109e0d781b103ed 0x35431bc2a1106d) (w 0x1dde394853f0032 0xd3440289b71341 0x1ab446984e909c2 0x33c20683270852)))) (q (q (q (w 0xa841e287a2819f 0xc4166830705d6 0x1cfc5d081d28d5b 0x263c18582050496) (w 0x92e13e86ad1256 0x92e125847d01b1 0xa8441f847d179d 0x171c0d546ad8032)) (q (w 0x6c40da87e30357 0x1ddc356824b001a 0x49c21a8373019e 0x6406a84e90e52) (w 0x92e150882c819f 0x1ca409386ad91ea 0x11bc067801901aa 0x35659c889e819f))) (q (q (w 0x3123bbc8f510d9 0x1dac062c66101fe 0x642a28b61106a 0x31444b479f8062) (w 0x3161b98b390cb2 0x44c35a81a50f29 0x1d743b687450cc2 0xc43cf82ad018a)) (q (w 0x640938729019e 0x2e643bb40c58bc2 0x22545a288a8834b 0x171406a46598a8a) (w 0x69406286590bae 0x11bc0678729024e 0x3561508834818b 0x195432180d70e81)))))) (q (q (q (q (q (w 0x11f41e287810f46 0xa8401887c5106e 0x3143948127055a 0x1ca409386ad0032) (w 0x2e2a06bc019018a 0x35c06a85450542 0x33c39481270032 0x1bfc2d040c5818a)) (q (w 0x3561b6851e819f 0x200a06bc2bd02e9 0x151c304412782d6 0xab65148b58834b) (w 0x13421e2c57908a9 0x20d222ac599137e 0x402304c82d0a86 0x1df409841018622))) (q (q (w 0x195604882168623 0x7ea32cc531114d 0x20da330c9591256 0x14bc44a46ad8546) (w 0x1ca603b89588d6b 0x1e563ab87778f9e 0x19823cfc2a31055 0x88a3e2c077025e)) (q (w 0x2111c96111c2 0x1ddc3de47d98a52 0x2400786a88eef 0x14a445047dd8026) (w 0xdc60e483709003 0xc5a401c2a51069 0x290c4a8431780ca 0x5c408d8b7a900b)))) (q (q (q (w 0x24412a80d4900f 0x3ac52d40938126 0x9562e78ada81ab 0x2632261c4c313fd) (w 0x186c50f48238a62 0x103e18a840e9093 0x5ca24ac4130929 0x15043e2417385ae)) (q (w 0x1f162488b4e85af 0xd12432c3131789 0x93404943458aaa 0x93629587448127) (w 0x4da1e2c52b0789 0x148c402413785be 0x201629180188e8b 0x22304c6091671))) (q (q (w 0x161a45fc3fb07ee 0x12a44a7455d8aba 0x14dc2c48b30918b 0x148c45748c989ca) (w 0x24061fb8b3a91d7 0x22ba483c3630635 0x2002292c8a90a4a 0x14bc3ef48018a5e)) (q (w 0x242e294881e9213 0x21ba09cc11b0271 0xac219494f8a52 0x1f407a817492a7) (w 0x139429c898092ab 0x91e123821692b3 0x259e27281cb13a5 0x1f1c20988230d49))))) (q (q (q (q (w 0xebc1a148238876 0x260607189d492d3 0xc62264c4190991 0xcec1d2800f0026) (w 0xc942b84985867e 0x10e22b8c37d06f6 0xcba189c313062a 0x4244e643158d16)) (q (w 0x6d40d587bc931b 0x13124ccc00d0362 0x2bc2262c393072e 0x104c21d499d87e6) (w 0x43c3e349a38926 0x10545be410f8c4e 0xf6e1ed84d4935b 0x13561d783d3001d))) (q (q (w 0x28824d8c2a3105d 0xdd43b149b38aca 0x27263ca87bc937f 0x272e3a6805b10e9) (w 0xbe6102820905f1 0x273608881090ea5 0x275641f82a10ee9 0x10aa4efca77087d)) (q (w 0x104c5c949f78632 0x27e64b187d114ca 0x3ea4a7c535129d 0xe9418e49ff8152) (w 0x285636f8628940f 0x93612685a50789 0x42e3e3810b021d 0x43e18989ad03a1)))) (q (q (q (w 0x7462bd835311dd 0x10f250fcad71169 0xec4324a21882a 0x1e4201dc4390876) (w 0x3ac219486581d6 0x1e640cb87b89463 0x291613381f49487 0x208a525c0ef0e11)) (q (w 0x151c1c748238692 0x158252dc33500ee 0x6c197410d821a 0x2882197c37b06ee) (w 0xc942428627021a 0xd3422183770656 0x26a4386896111a6 0x304317410d8e2e))) (q (q (w 0x10dc28440c18196 0x241c1c540cb8b52 0x259c03b8829066a 0x121629a882c8887) (w 0x110e4ac81af0885 0xa942b0c5290ed9 0x259e075842c920f 0x1dd225dc4190975)) (q (w 0xa944194a21927a 0x29ae24e871294c3 0x29fe3f883870f9d 0x1aba549c0f90de5) (w 0x16454d46af81be 0xd343e88340952f 0x41c1aa89348683 0x24d414e850e820f))))))) (q (q (q (q (q (q (w 0x99c181429d92c2 0x208e411843e8fa3 0xd0254dc3f31389 0x7a554c8d312c2) (w 0xcac068807900ae 0xb7c2ff401f8376 0x12bc22340798bce 0x179e20b844681a3)) (q (w 0x892561c32715d9 0x298a112c2e303ae 0x57a56dc5b10b6e 0x128c1ee4aed8426) (w 0x6cc0da85c295e3 0x2bb60088aec960b 0x111a585c24d1159 0x1b7c5694b0f86ba))) (q (q (w 0x2cc61938ad2962f 0x2c3a59dc6970dbe 0xb9c13a4b0f895a 0x3462e680d084eb) (w 0x1b6459ec2a50de5 0x2d662a38130967f 0x4c25b3c1f50261 0x14ac38e406580ca)) (q (w 0x16241b28b2c8e3b 0x206400c892686cb 0x261421545899042 0x73c53d89d296db) (w 0xb4416580d294f7 0x111a051c1310146 0x111a5b9c5b70b82 0x525bcc31b063a)))) (q (q (q (w 0x11bc23b86ab15d6 0x2df6245824c95d7 0x25da4edc34d13b5 0x223c183497784b2) (w 0x2e7e2a287de9717 0x1a8a5d0c53f0d45 0xab45054bab8a8a 0x1ca2156c20d0362)) (q (w 0x6c400681ab0a7e 0x4435141ab836a 0x1a8a394c00d000e 0x165c1974baf8a76) (w 0x1c1425045978ace 0x2ed62a081308e0b 0x2ee60d781b310a1 0x14b43bb4bbd8f82))) (q (q (w 0xf0c49f47778a42 0x7641a8850e9783 0x159c59d837c83b3 0x148435383f3064e) (w 0x1c00884270faa 0xd460d881af001a 0x1c2c1a881f3155d 0x1aa40a3805100e2)) (q (w 0xa8c09887ed11e6 0x1d5c00680070022 0x25bc00680110daa 0xdba1a8c757000e) (w 0x51c22684bf06fe 0x105c2e485db0772 0x2cee1518860897f 0x25bc1a886ab097e))))) (q (q (q (q (w 0x3400380110daa 0xd463ce85010eae 0x29fc1f9869d0ddd 0xd3429085450d4e) (w 0x4400680070d52 0x1a765be87da897f 0x1c438584bf1672 0x1aa40a387f100a2)) (q (w 0x4c43f688f300ce 0x3400380110546 0x1a743ca44bf8eae 0x120c52a469d9672) (w 0x15e41a687db1312 0x1a9c35484e116fa 0x1a7429085450a92 0x4c43f680670fe2))) (q (q (w 0x3400380110546 0xd461a884bf01fe 0x12fe1b985490f29 0x2ce434ec46f0fb5) (w 0x1e5429080c48f2b 0x27223cac7290fce 0x1e7600085210a5a 0x1440388a790e15)) (q (w 0x272600680070022 0x11e402b8053081d 0x2f438587eb14f2 0x27240fa814904ce) (w 0x2cc437289a90d66 0x14843538567064e 0x1f6c30e8b390efa 0x6bc25f86a908de)))) (q (q (q (w 0x1b542e487e70362 0x3400880070f2a 0x1c00886a30eae 0x3544a44053801a) (w 0x11dc5be877b0daa 0x19c3f8861d0fb6 0x1ca425f86a90eae 0x4400680070d56)) (q (w 0x1a9c144843e83eb 0x1514088849d069a 0x7d44a085dd0fae 0x1fc439484bf0d52) (w 0x1c008805300ce 0x1c59d8351001a 0x1a8a029c00d0022 0xa263e781f5897e))) (q (q (w 0x1c00880530db1 0xb9446c4053801a 0x1f4c3ce86d912de 0x1d5c0d981af10a2) (w 0xd46008800d000e 0x5225fc8f30d45 0xd440a180e908fa 0x21443e9877714ba)) (q (w 0x1d5c3e081b3035e 0xd46008800d000e 0x1a7416cc61b05b1 0x1f043ab88510fa6) (w 0x1f4a34ec1b3035e 0x1f04428877788de 0x272623e87d28f2b 0x6cc3ab88511626)))))) (q (q (q (q (q (w 0x14e0d780530f82 0x1d5c0d781b30f29 0x1fb23cacb9d0546 0x443e7879503ea) (w 0x2cea0fac00d000e 0x34003801100ce 0x1e743eb4795973a 0x643eb469d8d3a)) (q (w 0x18645a989410a42 0x1a74430479d8fce 0x21443e987bd0f3a 0x6cc00887950f82) (w 0x1d5c0d7800d000e 0x14242d187708367 0x174c386896111c2 0x160c0fa834b0a5a))) (q (q (w 0x1a7602981b30fe2 0x151427c85650799 0x14243de87df0b46 0x1dc60da81af11de) (w 0x1dc437687351229 0x123c34e87ed0a56 0xd2c0d987f10b06 0x7d602981f507ca)) (q (w 0x1a76376873515fd 0x14844778b9f0f79 0x1b544b784488ee3 0x442418499093e) (w 0x1dc23cac00d000e 0x160c1a58b390d3a 0xeec1b9836f0f2a 0x7d43ed8501001a)))) (q (q (q (w 0x1b22029c75700a6 0x1c0088053168a 0xa240fa87db001a 0x14e00680070022) (w 0xd420faca5d1229 0x21840d987f1168e 0x34003801100a6 0x6d40d789e680a7)) (q (w 0xa265d587ec8367 0x6ce27c81b30ae9 0x10fa067c567019d 0xf5c28f43518692) (w 0xfbc0da81b10b8e 0x174c43043bb8a62 0x1a943f185690776 0xd341a486fb0e1e))) (q (q (w 0x1f1c36f8413068e 0x44411843b087e 0x1f9c3e4800d000e 0xdcc4cc43d78a62) (w 0x1c342e987ed086a 0x2912209c53111a6 0xdec3de870b00a2 0x1b6c029834d0346)) (q (w 0x1c00884d10826 0xfbc0d881af001a 0x234c36586bd0d36 0x1bec1dd44138a62) (w 0x1d5427687ed0dbe 0xd3419587e30ace 0x10fc1eb85a9068e 0xeee29884130876))))) (q (q (q (q (w 0xab450588c906d9 0x1f52156c1b1001a 0x68c38587bd04ce 0xab436d805313b6) (w 0x6bc00680070022 0x1f7c21a83730362 0x81c0d941a38776 0x2ebc0d9c1b5035e)) (q (w 0x218438987e3055b 0x3400880070346 0x1ca20d1c3bb0fbe 0x1f8c3ab84350356) (w 0x2e740d1810900a6 0x1ca43208ac88357 0x1c29a80010d56 0x6ac430800d0022))) (q (q (w 0x440d181090eae 0x68e5ce800d000e 0x1aac5ce81651591 0x4400381a30daa) (w 0x1c5ce8b3d001a 0x596237800d0022 0x6ae101866f04b9 0x44101cbab0365)) (q (w 0x5943f6800d000e 0x17b41cb845a8777 0x105c5828067072f 0x17241dd846f0d56) (w 0x68c36a81650fda 0x84c00680070022 0xe5c582416586e6 0x122c36a84170b92)))) (q (q (q (w 0x3400380110fe2 0x5941b980670426 0x1bc423986628347 0x1f9c3e4810d0b0e) (w 0x5941e48453173a 0x1bfc2d085990476 0x159c1f785310e2a 0x19c412e410d8bea)) (q (w 0x229401487c0872f 0xaf420b877b127e 0x293436a847708e6 0x1f9c3e485e10916) (w 0x44353856708a6 0x1f021ddc00d000e 0x5dc452812514fa 0xc8419284a5127e))) (q (q (w 0x1734223834706ee 0x43436a841711be 0xf2411d83bb0fe2 0x114c2d085990ef2) (w 0x1b7c39089a90dfe 0x1d8438787170e2a 0x14c42b381a310c2 0x3400380110d4e)) (q (w 0xfbc1b987e70f92 0x2cf2086c1650906 0x2e7400680070022 0x14c5d787e282cb) (w 0x1c00881650256 0xa2408681b3001a 0x6cc00680070022 0xa94430410d821a))))))))) (q (q (q (q (q (q (q (q (w 0x68e16f8aee82cb 0x1a8a086c10d0eed 0xa2602987e305ae 0x142216bc2a50db1) (w 0xa221abc50b06ae 0x1c1098757040e 0x2e72103c011001a 0x21841038213854a)) (q (w 0x1f3c0068011000e 0x150c0d94207821a 0xa242b386a68513 0x1f3c00680070022) (w 0x1f8a1ddc207021a 0x109c12c89e3014e 0x81c08687cf0a92 0x2abc1dd87d70916))) (q (q (w 0x81c03387f10a92 0x44351810d0f9e 0x28a21ddc00d000e 0x171c286851b16a6) (w 0xa2435385230fc6 0x1f3c10383bb0a42 0x340038011021a 0x43610681b50362)) (q (w 0x1c0088b210d45 0x6c608687db001a 0x17cc46c8221166d 0x1c8439a8ad912a2) (w 0x1bb427884930dbe 0x138408489890dd2 0xe1c2bc85e100a6 0x1fc436d86d9069a)))) (q (q (q (w 0x25042e285c70fae 0x3400380110bb2 0x159c29887e70f92 0x1aa408687db0c3a) (w 0x4400680070362 0x3400380110d4e 0x4400680070406 0x1784191859a821b)) (q (w 0x6c62b385230af2 0x6ce29081b31211 0x4400689c90029 0xab43ef4015800e) (w 0x174c3878721149a 0x43443081b3057a 0x177c0068011000e 0x5420b85cf160a))) (q (q (w 0x1b6c1098052802b 0x1c0868861002a 0x2cfa00ac00d0022 0x1c08688611772) (w 0x4355800d0022 0x1c08688610366 0x2c1a0d9c00d0022 0x1c0d986d5002a)) (q (w 0x56588800d0022 0x1c220d9c071010d 0x434430801516c6 0x1e0068011000e) (w 0x17ca006cb470e11 0x562b2823301ae 0x2cc206bc11d12bd 0xdd4276410d8ace))))) (q (q (q (q (w 0x19cc27083cd036b 0x151435486a70ace 0x80e2f085210a92 0x87c103ca65127d) (w 0x166411e85a3055e 0x15e411189051406 0x83647089610a6a 0x10d44b782e50db1)) (q (w 0x1c5437f820c8427 0x174c23684610e1a 0xc3c350842b0d56 0x14a4003831d0632) (w 0x12fc3ee420d87de 0x1e9c06b8b91041a 0x1b6443086db05ca 0xc6c22685c90b9e))) (q (q (w 0xe541d0839b063a 0x11242418213000e 0x35e003831b0426 0x1724106c1650db1) (w 0x164a109c0d70de6 0x88628d8515049e 0x17d41108ba10419 0x1bcc109831f0636)) (q (w 0x88e003839b01ae 0x1b7c37582030d45 0x120c50187310e66 0xc7418d84470bb6) (w 0x88c36d8213000e 0x1bcc36c81650bc2 0x1a341ab40d781ae 0xa84575870882cb)))) (q (q (q (w 0xc64226896f0de6 0x172421a831d0636 0xe6c5088b910db2 0x5dc00383a1072a) (w 0xe6c50885f5098e 0x17245bc80070742 0x1ed43f24203800e 0x2cfa109c5210a5e)) (q (w 0x299c2418b73119e 0x1aac23e8a910426 0xc6c18c831f0856 0xe541d0839b063a) (w 0x80c43080d7000e 0x35e1018861001a 0x1b242578aeb1721 0xc641cd839501ae))) (q (q (w 0x2d1c38480070742 0x84c59487228427 0x1c1ca83a10736 0xc6c22380d70d92) (w 0x1b242e68007063a 0x23d409840d781ae 0xc2c42583068427 0xc744fb42238c22)) (q (w 0x1d42024233800e 0x2cfa11ec3850716 0x4290838b00ee 0x35c579831b0632) (w 0xe541cd83a10fba 0x8cc35586a3000e 0x1524590823c8513 0xc6435182890e46)))))) (q (q (q (q (q (w 0xe6c1d087dd0636 0x27e211ec007072a 0x1a8a144c8d312c2 0x2bcc35082ad818a) (w 0xe6c11e852b01ae 0xabe00383a1072a 0x8f435085310559 0xe6c1ca80d715e6)) (q (w 0x1ed2156c0070742 0x1b6c15687e50a6e 0xe6c18c831f055e 0xab600383a1072a) (w 0x8ce15682330d55 0x45449f420d841a 0x11fc23582c1058e 0x83610686f2855b))) (q (q (w 0x32157c1d514e9 0x4355820d14de 0x8f411988610a6a 0xe5418e80d715e6) (w 0x1c1d083190736 0x35e256815c801b 0x10f2106c4a702b9 0x1a4c3da42338b4a)) (q (w 0xc3e16385f2847b 0x10ba18fc66b068a 0xab4526432381de 0x1c842b385e11746) (w 0x1bfc38688e10e1e 0x1ac36a42ad8e2a 0x2c5405a437580c2 0xe1e443893d101a)))) (q (q (q (w 0x26a44db8a970681 0x1b7437288d312c2 0x13ba1a0c34d09c2 0x105c44983410ace) (w 0x10b427088630816 0x21dc28c86c90066 0x22bc45485210a92 0x23aa05ac0b5014e)) (q (w 0x11dc44f4341814e 0x2d5414443958c3a 0x13841a68109152e 0x13bc36e86e51352) (w 0x21dc449883f0ace 0xd041ca88f51282 0x3943cc86c90066 0x22bc27080b501ee))) (q (q (w 0x6dc43188b5014e 0x2d60e488a9038e 0xa2602c80551551 0x1dd441380b5110d) (w 0x2d640688b9070e 0x74a1a0c02f12a5 0x17641868aa70456 0x2ce430e854503de)) (q (w 0x51c3578142870f 0x8c0a443958c26 0xe1a1cac39501de 0x8ac538438784fa) (w 0x3bc0e982050412 0x8262a281ef0292 0x13443b839d1299 0x3ac3648a1b02c2))))) (q (q (q (q (w 0x1d3c0a48bb10336 0x99c18082ff0576 0x1ee444f81fb0cc2 0x2ec4364416181fe) (w 0x24bc00281610096 0x176c55785b10b6e 0x29c45782090bba 0x20341c3827d028e)) (q (w 0x4444e141619172 0x24bc53b819b07e2 0x2abc3a78877107e 0x7c403880770bb6) (w 0x29c45787b902c2 0x22e44068387113e 0x3bc309814682c3 0xe540b041f18292))) (q (q (w 0xf9447d4161901a 0x5844ea42098912 0x203205ac887016a 0x24f20b0c8270392) (w 0xa9c0b0438796fe 0xe1c05a81618eea 0x1fbc0a14387816a 0xe1c20b842f005e)) (q (w 0x58605a8161110e 0x28ba1c3c7ef1439 0xdac3648a1901be 0x105c3f885cf089a) (w 0x2da21d0c949005e 0xe84457852509c2 0x58419088a9036e 0xbc1c38887016a)))) (q (q (q (w 0x29f4413402f816a 0x20fc15282a30eea 0xbe05a8887005e 0x58605480b102d9) (w 0x2d20b6c41b1639 0xac0b1438793f6 0x2bdc28c81288057 0xa8c4138a210286)) (q (w 0x2d44438395107e 0x20341c38775005e 0x2d62538782805f 0x2642191c3370645) (w 0xce427f838f07f6 0xe1e5a28886866f 0x5242168025108d 0x22012ca3115ee))) (q (q (w 0x10ca1aec8ed06ba 0x2a1413443958676 0x14142f941b18362 0xc3418582bd05b6) (w 0x17842b381b104b2 0x171c413881f0363 0x207450480670c3a 0x9a42a287f284d3)) (q (w 0x29c3f942698bba 0xeee03581308743 0x23621e4c5490fe5 0x187413443d78e5a) (w 0xfc603087f284d3 0x1c22202c57f0c61 0x2052209c11f0232 0x18b4213c7f313c2))))))) (q (q (q (q (q (q (w 0x206c03388270af2 0x207c291881904d2 0x59433343a18742 0x48c0908b7882cb) (w 0xc07d442f93ae 0x116e590813088a7 0x258437081b511dd 0x6d6270871f0e4a)) (q (w 0x206c230c46f102d 0x1296412826908db 0xe0c0908a990405 0x1e8425283b9082e) (w 0x120c24584911032 0x48641282691036 0x80e5be8aaf1031 0x80e1018973103d))) (q (q (w 0x207c40e85670799 0x80c290853f0a8a 0x206c1f785e10242 0x209a090c82504d2) (w 0x1fcc412812100ce 0x11bc5d688168243 0x23cc3f942038826 0x2072101c8150406)) (q (w 0x205c4938b4b0742 0x2054101846f08ee 0x9a62918ad28407 0xcd440e83a18ace) (w 0x10ec205842b0642 0x1cc439986df0d76 0x205c519881f1406 0x209409088150bc2)))) (q (q (q (w 0x205422d881b08de 0x1fca252c8250242 0x276425244bf8796 0x116c40d82030eb6) (w 0x80e4128121102a 0x129640c85c9097d 0x209409088150406 0x12fe1e581308407)) (q (w 0x206c101848b0949 0x2094090881508b6 0x17141e485d68407 0x80c41388150c32) (w 0x263a090c8250242 0x11642e1420390a6 0xf2605480ad0896 0x189a22cc5351029))) (q (q (w 0x278202cc05900aa 0x14ec09844a581fa 0x13c65e68412898f 0x4c227fc5c90bcd) (w 0x4740a3450594b6 0x1d603a81308a13 0x1342286c5bf0175 0x146a292c4910332)) (q (w 0xd7c2728539049e 0x93e2c785930b9e 0x1c22036c06d12b5 0xe4c42a453781be) (w 0x14fe4f587a08727 0x5222a1c90b0ba5 0x15a6030846f124e 0x27822c3c73d03f5))))) (q (q (q (q (w 0x14ec5d4458f924e 0x104c2c445a389ca 0x14fa2c4c1470292 0x23cc2c7880f0272) (w 0x14d42d188151032 0x1f045db88271026 0x1dfc2b4881b0b12 0x242c090800300c2)) (q (w 0x18400181210b12 0x205422184a48a7f 0x14842c3890b0a6a 0x184001800b0242) (w 0x59e29f816703d6 0x135a252c4770a7d 0x209c30d88cb118a 0x4e43d0881915ce))) (q (q (w 0x129440d8147101e 0xc090816716be 0x207229fc061102a 0x16942058a4d16da) (w 0x1c3439088d30876 0x12a425987610e1e 0x2b3c15e84d70906 0x14fc57388270c36)) (q (w 0x3fc09c87a1101e 0x6440d8817028e 0x59c5af8819094a 0xc09087c11042) (w 0xb94420416780c2 0x14fe2c98408894b 0x2daa1eec3dd0241 0x2eec384456986d6)))) (q (q (q (w 0x168e0778aa48b13 0x104a2c4c4170b12 0x4f22c4c5890776 0xfc42c4413d81de) (w 0x1626038813087e3 0x13c22e3cb170df5 0x59c38444f187e2 0x82c0a287f301de)) (q (w 0x4820a2c4f107e2 0x2a418d41218ba2 0x82e27f83830772 0xba21c1c14507b9) (w 0x17fc48a8243158e 0xba633286850bc2 0x117a1dcc00b08a5 0x26e217dc42b05f6))) (q (q (w 0x9861308265111e 0x27a215cc5e90571 0x82c4a4433f867e 0x180a1f8c4171532) (w 0xad412340b38166 0x1b7c39089ba848f 0x94e129859288a7 0x15e429185c70b35)) (q (w 0x159c4bf87ea89e3 0x13fe36f890d064e 0xa0a2c9c41f0249 0xa0e5ba844d06fe) (w 0xcb21bfc2c1127d 0x16a401c432d8036 0x2584469843f0872 0xdb41ea8b028073)))))) (q (q (q (q (q (w 0x13ec4e9831886db 0xf540e7800c87ab 0x384079800c87ab 0x171e4c284f681c3) (w 0xe6a2a7c54f1015 0x1c521cdc0df01de 0x39454940cf819e 0x17b63aa881c8bbf)) (q (w 0x73c14682790019 0x1c17641cf8522 0x1c5c4d48b548c4f 0x90c48a46718ba6) (w 0x3c42ef46859182 0x110e2a384428bbf 0x832349c0f914f5 0x173c217420d883a))) (q (q (w 0x8261a48208883b 0x6d2085c3130215 0x1bc19b41b58a4e 0xab629782ac866f) (w 0x208a217c5950b2d 0x2b5c17443138626 0x16564ab800085d3 0x2e1c168812f0ac1)) (q (w 0x165c0218b968b2f 0x72449581f703fa 0x14843ab8595170e 0xb5a2cac1310002) (w 0xa441458021015a 0xb4409788bc8043 0x7dc0fe80430042 0xa942908b871256)))) (q (q (q (w 0x400381310392 0xa9441580008043 0x8657885950042 0xc6c4bc879f1025) (w 0x20045d883170a3a 0x1484003807713c2 0x20da056c8430262 0x121216bc82d0a5a)) (q (w 0x147622c831b8546 0x20ec0fb81e1129d 0x7245c383711256 0x4c429080070a3a) (w 0xfdc29f4371815a 0x19844fa88bd041e 0x59c0f5804d0546 0x2ec407e800d176e))) (q (q (w 0x27845a4833709d6 0x1c056837100ee 0x148421181310042 0x2400640218002) (w 0x2dc0e4871a815b 0xc7c24040b789ca 0x18fc36183910bc2 0x83e2e483ca81fb)) (q (w 0x20b218fc4910949 0x3b40b14337854a 0x139429c891086e3 0x12bc0ae44a58b9e) (w 0x38c2a8451d8b9a 0x14fe1e1863c8a5b 0xefe1e083bf1229 0x258a1e0c4ab09ad))))) (q (q (q (q (w 0x63a2cac40d11ee 0x1ff2058c1910162 0x24ac0fb418f8832 0x283a2cbc1c9170e) (w 0x170451f436d86da 0x47c4c1463d8b46 0x1a8607581488d3b 0x1b7c2b982150c19)) (q (w 0x122c34242158e42 0x16a419085ec8d47 0x249c01d8a311696 0x208423b84630efe) (w 0xfbc40a83e907da 0x1c3446980010b42 0x206a01dc7150dfe 0x18fc42e45ed9206))) (q (q (w 0x1aa619085ba8d4f 0x28945d8804d0019 0x1a3c23446ab828e 0xe9e1d38669127e) (w 0x2b8a234c4631445 0xcf4219468f8692 0x16444d38614867b 0x41424e8ab88b23)) (q (w 0x1b0e2c582568d5f 0x150a1f2c3e509a1 0x4844128ba511e2 0x29644b146e98f96) (w 0x41421f4097812e 0x1bc62418afe8ddb 0x51c0fe802b0271 0x235c3d083dd00ee)))) (q (q (q (w 0x206c40787f311c2 0x204c2b3803a8273 0x4e42218259103a 0x1404245870d07ba) (w 0x48441286e90a82 0x1fcc1c188191036 0x2bc422188128273 0x206437481390ba6)) (q (w 0x209440d87f30706 0x4e640d84610242 0x150640d838308c1 0xd1459b86fd0c19) (w 0x1c841e386ff08e6 0x1c5423182df05c6 0x1d84533870f0e1a 0x2044410845907de))) (q (q (w 0x2094407848b102a 0x4e42a088190242 0x110c23041399036 0x1fcc2a184591026) (w 0x206c3868af10ba6 0x1a3a221c121104a 0x3fc4d4813f00a2 0xd243b0843f0e2e)) (q (w 0x249c4f0881508b2 0x20943f9846f08ee 0x234c40d84890242 0x4844128af10886) (w 0x8cc526832e8887 0xd1c3fa87848467 0xb5416680ff0466 0xbcc595818b057a)))))))) (q (q (q (q (q (q (q (w 0x1c8446989a90f42 0x1c3438b8483091a 0x1d841f784030e1e 0x1f042c7881508b2) (w 0x1dfc09c88270fe6 0xf742378477124e 0x2044239863f0d16 0x209440d84631042)) (q (w 0x4ba119c4430242 0x180c38481c504f6 0x251c27c85150a36 0x207429d84e502ce) (w 0x16942058015149a 0x1dfc3f987c10876 0xf742378477124e 0x209c2e5870f0e42))) (q (q (w 0x26b431780170272 0x1334407870d11a6 0x118c23983910466 0x204422188211036) (w 0x784286836c84f7 0xb34302841b02ae 0x62c38482d5111e 0x59c4a382f31656)) (q (w 0x1dfc40b87f30f82 0x206c2378477124e 0x209c2e583dd086a 0x4443d080ff0272) (w 0x26ac2cc418b901e 0x62c13d85f10076 0xd3c1a6862f002e 0xf7409c83470f0a)))) (q (q (q (w 0x1bd41c8846f102e 0x204423184730cca 0xdcc26788210886 0x26b438a86ff0a6a) (w 0x20943b0870d11a6 0x8cc266880f0242 0x6c087403b9036 0xec21f837706f6)) (q (w 0x1c3438b88d31352 0xe4440787610a6a 0x484412846308e6 0x133422188111042) (w 0xee40d8233099e 0x11bc23b8927084d 0xee01d83dd1036 0x11b2087c0df1495))) (q (q (w 0x2bc401d8819028a 0x278201dc121104a 0x4c40b38bad0a6e 0x4e6090882515e2) (w 0x2bc40988167021d 0x4c2087c121104a 0x4844128af11682 0x51457387a0828b)) (q (w 0x205c09c8459021e 0x48441288190042 0x104a09cc03b101e 0x2bc4098814302c6) (w 0x139a0a2c121104a 0x4c40b3870901b6 0x20945788383102e 0x59e09c81450242))))) (q (q (q (q (w 0x205c0a280e709cd 0x4e457881670706 0x10ca09cc121104a 0x205c08784dd075e) (w 0x12cc40c89bd0042 0x186c2f682d90952 0x4844128139104e 0x166a01dc03b0996)) (q (w 0xae2087c5f3043a 0x87c0d54121873a 0x1fa209cc5990b3e 0xe941ae414587b2) (w 0x62e500883a82cf 0x22240d5c4710f15 0x3c423e8878843f 0x240a119c0e90f16))) (q (q (w 0x20ec01d427b8952 0xb365c3803a8573 0x35e10680d7001d 0x83636f88d30625) (w 0x26e44782610135 0x32045c08b1405 0x18c528426181be 0x18c08b800c80c7)) (q (w 0x3d4071800c86bb 0xe0e2f08aaa86db 0x320adc4ab02b5 0x2bdc00643d98d3a) (w 0x104e03b84ea87bb 0x109e4498021110d 0x110e3c580210f11 0xc7222cc8a5127d)))) (q (q (q (w 0x118621685190682 0x11bc236c4770f11 0x72e0e581308957 0x133622e852d0019) (w 0x2e92267c3210861 0x3dc58644e78502 0x83437c450d8076 0xcf4004420d8df6)) (q (w 0x44c1a7843e867b 0x102426a838c8227 0x277422c44d58716 0x145659c888888b3) (w 0x4c2296c11f0019 0xc9c22940a7814e 0x14b44eb45378ace 0x14b408c89d68a5b))) (q (q (w 0x22dc54e88b28a5b 0x159c3a584528a83 0x163e48b8a8c8a87 0x2c6a146c28d0075) (w 0x42459245ed917e 0x260048a068c07 0x1356020804b09a9 0x2adc07c83411729)) (q (w 0x4c00780ac8683 0xf9c1de8376815b 0x289a302c6fb0d2e 0x14dc27f85bb057a) (w 0x13fe29883270dbe 0x2229bc46b127d 0x2ac18c4009801e 0x2ae2158a9908be)))))) (q (q (q (q (q (w 0x2cda1fdc3fb0159 0x18fc18a468b8afe 0x18fe00e86a6862b 0x2bfc347c8e31589) (w 0xef40dd83a68d3b 0x8941e68269114a 0xc42b3867312a2 0x1ccc37586df0af2)) (q (w 0x17844ee87350dfe 0x148c57f87310e42 0xe9e4cf87668377 0x18745cc81b110d9) (w 0x2d1443b80a710de 0x1a9e30e81b0877b 0xa7a30bc8e10c2d 0x2c841de45038a06))) (q (q (w 0x15e427087a48dd3 0x20dc41a89a10a46 0x1bf6237882e8deb 0xec15087099066) (w 0x1c2c0e481848e17 0x25b42d985490dd2 0x19d42818a04830b 0x1cc412c83e30cfe)) (q (w 0x127415b838d0e72 0x7ac02682e5155a 0xd7407f87070f5e 0x1dc2bc88f31762) (w 0x20cc3b4889704da 0x1ba4053840d08de 0x17844b681a50a92 0x11bc28a41a58076)))) (q (q (q (w 0x6964b28549034a 0x6dc2ce85f1050d 0xf8c15b81f904b2 0x2f406a838d03d6) (w 0x11dc3c489e10d56 0x1ce439a86350dfe 0x21ec03b8ba504da 0x1d94534882f10f2)) (q (w 0x61414d803b034a 0x152437480a712ca 0x1ba415085e281ab 0x22644028888830b) (w 0x614107846f112e 0x21e20c2c6e9014e 0x118c31f41a5841e 0xfa436f826912a2))) (q (q (w 0x2e94273873107da 0x21ec2918567034a 0x211443f888114d2 0x61637480a7030a) (w 0x61443e86e90f99 0xc84134418581aa 0x1cc41f186df071e 0x17842918aff079a)) (q (w 0x9645c242698ace 0x1bfc4a8859b036e 0x148c39887350dbe 0x9640ea8a368537) (w 0x1dc2a48b8503f2 0x258452981fa856f 0x25443a286dd04b2 0x159c03b82b7036e))))) (q (q (q (q (w 0x22543b485790a46 0xd762a480a7112e 0x1dc0d2848b04d1 0x11bc43f887d0eca) (w 0x29c06a818506ba 0x48206ac5490dd2 0xb4c01d41218b9a 0x6964b4842a830b)) (q (w 0xcbe2b3856d065d 0x7360e682d10515 0xb4c13b82eb14c5 0xbae57d803a85a7) (w 0x17b218fc579063d 0x324277435d963e 0xd3401c40c98ad6 0xfb6570803a87d3))) (q (q (w 0xea07bc0f70075 0x9e401d40e981d2 0x160411c859e84f3 0xeac1f5837c8473) (w 0xbae16282ea86fb 0xea0e1c1c30075 0xa3c01d428b8516 0xb2e165803a851f)) (q (w 0xea168c2d10075 0xa4401d40f181e2 0x3ee13e80fa8523 0xea079c0f30075) (w 0x39401d40dd81ba 0x3b6076803a81cb 0xea07cc0f90075 0x9dc01d41c7838e)))) (q (q (q (w 0xb3e167803a84ef 0x74a0e4c1c90075 0x25ac01d41d384fa 0x140e539803a89cf) (w 0xea2b5caa10075 0xa401d459d8e86 0x146628c803a8053 0xea2f8c8c70075)) (q (w 0x2b9401d463f96ae 0x138e271803a8ceb 0xea383c8e90075 0x1fdc01d470b9646) (w 0x1ca6494803a8e37 0xea396ca390075 0x188401d46418c82 0x1cf650c803a8c43))) (q (q (w 0xea3a1cb970075 0x13ac01d447b88f6 0xda61b4803a89d7 0xea0b9c1730075) (w 0x2f0c01d474f9336 0x1d5e55d803a8eab 0xea066c0cd0075 0x1a4c01d40498092)) (q (w 0x28e051803a8d27 0xea3adc27d13fd 0x251401d416d82da 0xf561ea803a8ee3) (w 0xea2c3c27d0b0d 0x177c01d40b7816e 0x386070803a8bbf 0xea13ec27d0771))))))) (q (q (w 0xdc401d41cf839e 0xee62cb803a86e3 0xea2cbcb950075 0x8cc01d463d8c7a) (w 0x62e0c5803a8467 0xea230c4610075 0x104c01d47779286 0x15062a0803a8827)) (w 0xea1a0c3410075 0x4ff89fe 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(2,117658348609669),(3,163),(4,981900731069595794),(6,9798992004),(7,119860593524871),(9,119860593524883),(10,1711498161065984122),(12,6235476935654773530676),(15,126034243265919892595023877),(16,123703179010133),(18,959355791609110676),(19,103364630364293),(20,68916630976875148755574836),(21,92919806763141),(22,70126147164364328548991125),(23,139649050722388),(24,67),(28,1022627332334852472087108960310),(29,1474612),(36,77380439965325850861445172),(41,10939588632),(44,14647043593583743614985),(46,1031441426146295955),(49,110511590154375),(50,13490004103),(51,2089209),(54,7785431311701242953865),(57,13490135188),(58,13490069641),(60,1720444882952609847),(61,567635518703615654761033194116099912826885),(65,1153014424212332701),(67,108313439240333),(69,115465624213968196417077318),(73,609136323133382041685091147919),(74,9150598490336890331256),(75,4464575984433589985302),(77,57127722438029772546211976),(81,140748361293876),(82,136902620463176),(83,2040039),(85,619037123106312035833765601414),(86,14631420108),(88,999903581552402574),(89,77682892826202086195781779),(90,1108009218089869462),(91,574474002144062851230515363892),(92,25233924197),(96,15089733919008555704326),(97,15089819494548301324294),(98,761166618121920597),(100,111234309981779505667915821),(101,108202919607636519708975187),(102,74659729681894429093560372),(103,1697914240901972016),(104,1148541614467727558),(105,9445570729839324053663),(106,9187433422340620279880),(107,9076811512392852275335),(108,85765463965721),(110,84122639949876),(112,86321663098932),(114,117107988783156),(116,86321931657268),(118,84122639835188),(120,117108257234996),(121,86321663090740),(123,117108525670452),(124,117107988668468),(125,5756068780064155664437),(126,517250301364432679682361954840655342026798),(128,262470492295739760873408970758),(131,124825649627337670323806215),(133,119998505593084561550729220),(134,13134550211474074804297),(135,114861530216527656754413613),(137,12617996332615961337863),(138,115465993148859566548385839),(144,9445881510103007060183),(147,86441664369588557469425686),(150,1855542427017584676),(151,1040433780048076967),(152,168),(153,9445881505700933525661),(155,4685968444562810036279),(156,911157118285257446600089124880),(158,117108257136773),(160,136349643374645),(162,126457260597391),(166,1022563257273840241868556894227),(169,70126147164358281033916580),(173,9224385467181551575197),(174,1108007568553951367),(176,846763051743076492),(177,92919001415813),(178,3991983132392807325053002493891056829720805420),(179,8043748803320638677191),(182,117111142899764),(185,77075441242078467832651828),(191,38386973688830349721944086),(194,12684861492),(197,636364051308904352437985411124),(199,125908779966665),(202,4685968447862620012592),(209,1720444884026351671),(210,8412674679794933760132),(211,138003005079700),(212,1040449724912705683),(213,963856088674517077),(214,1616862093402497118),(216,140746012024933),(217,7268791877096472420489),(218,115154243088435036375621705),(221,314468810313190571925918113845),(222,1315079681447600132),(223,1315106070263595045),(224,76775866388575340004229286),(225,95119098552372),(227,92919806599220),(228,125905424130100),(229,15369281669),(230,125906229543085),(231,1031427678694064180),(232,13208337187768913027151),(233,1026915284114505781),(236,108202919607636518232317959),(237,1324087980348203014),(238,1324114368627269638),(242,126455716831366),(245,11208433799),(248,9371905343586525315198),(250,572023680512360542),(256,141303955308598),(257,1153061704151875741),(259,487301963791058882442325576713708761366572),(260,3579060206902842753046),(261,75263823593770421912248452),(262,913631789253496119636640579588),(263,136903627710633),(264,13208422760010325221414),(265,17181909193),(266,15385156571807825543213),(267,102266259734690),(269,3800466176182080241686),(271,1008923974744850517),(272,76775866388575340004491462),(273,9445881521647878914210),(274,314473646274736963223181254703),(279,122060220457095),(280,15906414781),(281,963854442896736308),(283,9408956494009484279928),(284,115465993148859566279753775),(286,1044961022799651012),(288,1657381842846081063),(290,8560325171035266678918),(291,860284847150874779),(292,1157562008867946598),(293,109955995050009),(294,572013783833829449),(295,9372022475663905243337),(297,139654017433791),(298,1071983720276877513),(304,959350843269759108),(306,102266460979345),(308,70125113741325498596499550),(311,136905708314793),(314,1720444884831559711),(315,12550823988),(316,12013690932),(317,17114603739),(318,702645114753835061),(319,126035018141776923609833493),(320,1724939137671037008),(321,74357535124984168784773257),(322,17181712591),(324,68623504908040331697814292930874253321),(325,103366039732276),(326,103366039601204),(327,97867541938228),(328,103365100077108),(331,4685941425713019600934),(333,7768779433092912015991950239653989),(334,1022571721747150195295640870967),(342,113945944516667357748805661),(343,108205022640044264320065609),(344,122060220211335),(347,616554894322293183389673250917),(348,103915527094324),(356,32038784983802034472189980),(357,12685107252),(358,125906632122420),(359,103916399468596),(360,12684992564),(361,1126002723327828125),(363,1035937873579024438),(364,17114603735),(366,144295676237479092629783422816950273032236),(372,63473212897509327787927834625114030110),(373,959370084991082525),(374,140200551743650),(378,136354475212885),(380,139650795937950),(381,5071152112486908197570549644435590),(391,1711434935858208797),(392,140754200477925),(393,7221384601927126756510013545693188),(394,2150183033198864486649485104529412),(395,69823878752916079658573959),(396,887298196832829572),(397,109959283810357),(398,950348591616016516),(399,38387195238936808475852831),(401,959382182840967301),(404,9150301217023463555192),(406,11953868503918762827785),(407,812186592784456873911763148870),(409,13208337187768711438383),(411,109959283539993),(414,981901830580764805),(415,1031442526463230085),(416,14295277620),(417,1026932878649892996),(418,4021795574920528740398),(424,12617996332616364138518),(427,7261909808262209505806627541467208),(428,136349911810133),(429,12027736550504854511622),(430,70126220946838673094656133),(434,9408884439714182652111),(436,74959636531760384105316404),(438,117108525670534),(439,1035941177416278150),(440,92919001292852),(442,7895967656007152246870),(446,1477237857550147592),(447,2150158270771006118243476835762205),(449,572016532612694076),(451,1121520016501489748),(456,15053020595190753755202),(457,1144037465621373086),(458,125908377247892),(459,1841999188716781584),(460,31435797993689342567563332),(461,7859245309593845407878),(463,117108525703318),(464,195719982784580),(465,92919404109959),(466,119860593524899),(467,117657945423925),(473,67707446857794294348103816),(475,9150553421901131186296),(476,8560320667435773739060),(477,10268778629),(478,1121520015696535624),(479,210015244394575),(480,140752589643935),(482,4685936917166730920009),(483,1860056470931497033),(484,74357276821027540949966995),(485,136905708085417),(486,38387896264764402701156432),(490,574473397570477062181033656372),(491,196271349227582),(492,968384431072100484),(493,131406740717775),(494,84122572832900),(495,16040902799),(498,12986944728737727979552),(500,1022627332334852472087108984886),(502,118211795460148),(504,1121518367436087458),(508,716156463525953590),(509,1013429776953229513),(510,1724207860542239893189139798081553),(511,959377232891191449),(512,1108007568553975958),(513,544988887534608416),(514,314470321581073481666503491628),(515,123159329702032),(516,1071984270166769830),(519,32039670540121858879045636),(521,8449514102203681546292),(526,8523395679379462021252),(528,11811676221),(531,9371959417022582866041),(535,812186592784366797520699441201),(545,8301998720048258031644),(548,122060220711062),(551,1013428127551529110),(553,15385071003414905258044),(554,33249445004549917436936224),(555,123155772080213),(556,63140804521182237807349739803839471662),(557,16711950537),(558,117111478526085),(560,7859056158409160179764),(564,1837526928593657922),(566,116558702321748),(573,135802303840308),(578,109959283810358),(579,122408425186410819356295234),(586,1540281106178498585),(593,10201538613),(594,1040457422434017446),(597,14228357217),(605,1148538315798208669),(607,16712122569),(609,1148531716178305178),(610,1008928926440464542),(611,15638257893),(612,76775017757273259461165214),(614,117111478526086),(615,117112082432069),(617,10469679158),(618,70126220915305778919956615),(620,1108003719927357575),(625,689132665597231156),(627,1044930232648269876),(629,8449514102203681407028),(632,4685959440113609506864),(633,10268868741),(634,77077839584549018143350918),(639,1878056575655551028),(641,124807187562548),(642,1031441426616492185),(644,118208171548808),(646,117108995498036),(648,1585320401456799761),(649,1148555360644874430),(650,1121523864926158934),(652,14295392308),(654,1148541614467727495),(658,12987079838375883300889),(662,8523395679379461972100),(665,206716307021897),(667,262466865186185472215703978013),(670,7379161553578062700611),(671,210015244378183),(672,1153061703212212276),(673,15385543905565236568124),(679,136352864993385),(680,14295400595),(681,38387896242240905932324934),(684,125354795368533),(685,5192866362035992099268148060659767),(686,311994441502579288907440308268),(687,13577290084189758627888),(688,1035911485299957784),(689,13208337187768711503919),(692,1040449725516660871),(693,968361341596360756),(696,29961965646353279914391515904291907012083186728964),(698,15906472108),(702,1112516666678870180),(707,70126110014145709307101237),(708,10268844169),(711,74357498236005668173193351),(712,5172623584951930275257692554887330),(713,7933050298088102748294),(714,31133049971391631775154196),(715,116009483796532),(718,1031417233333706804),(721,959382179619610757),(723,123158724780104),(727,1896082519909613618),(733,1603338648727093284),(739,71335183677961896652873934),(751,959348643239198744),(753,15033081910),(754,1720444884026613847),(755,1108007568553976006),(758,8560302679977648242821),(760,1153010575720194100),(763,105014904504479),(768,14093884489945752133694),(769,963857185367072791),(770,15348177515266009800772),(771,9408965504507206557855),(772,1121520008984854582),(773,1035941177416278183),(774,208915732987964),(776,1153061708313116862),(777,9371662145907978174590),(779,227061969969255),(784,118207768846388),(785,12751183921),(786,1769950938648330244),(787,17114325164),(788,1603372184301789285),(789,1062977070778040357),(790,38387453524891685003911241),(791,1842008532686258180),(792,32039670517597262464794668),(793,129660319644891343849947155),(794,3547445),(795,126450682732569),(796,3350797),(797,1751958533056086060),(798,959350842464444468),(799,1031427680103465012),(800,117109331009588),(801,1153018272503029917),(805,3547417),(806,3350811),(808,3547423),(810,6862963503626974257287),(812,1117018059967373385),(814,3252519),(815,572013784303386684),(816,1044937379474096264),(817,14499618272979467206722),(818,14942340130748496445506),(819,1783483730447679532),(820,1819512527466643500),(821,1842030525603495980),(824,544992734684454982),(825,1612358492500041798),(826,959382179888021556),(828,9187514494832574906515),(829,12101532540045925859396),(831,3547447),(832,3252537),(833,1040453574143393993),(834,210015244501039),(835,208914457526331),(836,3252549),(837,2576140874392338474293129160089644),(838,3252551),(839,210565000372284),(841,1044961021926613044),(844,123155503644725),(845,3481929),(846,572013784303648828),(848,117108525703304),(849,1720444883154165807),(850,14610298737421724516418),(851,1121520010797047909),(852,1603389776219381796),(853,905332937045778568),(854,126451958202421),(855,12618144958001673658393),(856,1116979577060253719),(857,3514709),(858,1026943868463816800),(859,196271349227614),(861,3449175),(863,3514711),(864,9150296699128104280149),(865,77077544251975361669415054),(868,1143994578694602878),(873,3514721),(874,963850593599782998),(876,80273342496822),(877,1035908187637710950),(879,3416421),(880,3449189),(881,3481957),(883,4501501006575768666150),(884,136904298537032),(885,3449191),(886,12617996332615759814681),(888,210021687222375),(889,684627416702812184),(890,8486529164445791846454),(891,1720444883556556839),(894,14227873846),(895,3481969),(896,10268885125),(897,3023129),(898,2150173131189928875084353894891550),(899,968391031362986036),(900,15034122294),(901,1031427681311596596),(904,544994933439070225),(905,4464575988282216226838),(908,1153024870243909791),(909,1031417233669251124),(910,12101528030949210136644),(912,3416445),(913,1117012568181407864),(916,135802303709236),(918,7859258840734296490036),(919,38387121406910771925082141),(926,7859209280796557885492),(927,1153049059701104804),(929,56825564738566216843952152),(930,4058770141607484588068),(933,14295400517),(935,103364630306868),(938,1148541611380326452),(939,1153061703682113588),(940,38387195193903562189226006),(941,5756068781163868618805),(943,125908511531209),(944,25233924169),(952,117110606028852),(955,103364361871412),(956,14021128834667986165805),(958,1153058410315161769),(961,1108007568822427798),(973,136904567349417),(978,33249445004552116728627268),(989,9150490364358582894712),(991,1108003719121903763),(993,126454307012693),(994,1585336894332592145),(1000,104466222489745),(1004,66527366406229),(1008,139654017458353),(1013,12544240880419607224340),(1015,9371914347487110922366),(1020,9371972920119111884869),(1022,125908377288905),(1024,126459139006569),(1025,125352446558233),(1027,614075084865842269174975619192),(1028,1720444882952609823),(1044,1031441426146336915),(1045,125352446599222),(1057,125357748330601),(1060,1148555360443572383),(1061,9408970012502665863330),(1063,1148541614467334303),(1067,12101532526851584630801),(1068,12618144960200965808201),(1069,14430150852),(1072,1116972980930379896),(1074,8486461624749663240220),(1081,13577375652582880043056),(1089,1783483732259881026),(1095,103915527094429),(1101,1153018273174143135),(1106,208914457518133),(1109,1657385142991847469),(1117,12618036868861838114889),(1118,126451958226998),(1120,210015244501054),(1121,1720444882952577055),(1126,74357129229057803783684231),(1128,1148536116574019785),(1129,3383639),(1130,2810185),(1131,1720444883153903647),(1132,210015244574782),(1133,1540282755446104086),(1134,16846069908),(1136,3383679),(1138,7822108621017824526366),(1139,12617964806318856790047),(1143,13208364209916567396422),(1146,140754200109225),(1148,1148505326489878670),(1149,29319919505397767626555414),(1150,3137889),(1151,8449622213886123122823),(1152,123708951306399),(1153,17114603742),(1155,1035911485299957815),(1158,3416405),(1159,8707894651363880632489),(1161,32040297616812779986280454),(1162,210015244632158),(1163,9076843046387410083975),(1164,115465033918161135642271766),(1165,7933005284632488460420),(1166,117112082899145),(1167,210015244632126),(1168,207265324662861),(1169,999917328266420359),(1170,12101532526851450413073),(1171,689132662241525788),(1173,102266461036706),(1174,117111747322004),(1175,136905774579798),(1176,13577290084191100600337),(1177,7379386762146062336052),(1178,124825649627337670324174870),(1179,3023207),(1180,9150274193224595308596),(1181,1148548761964495038),(1183,262470492037476332793191841836),(1184,17181909207),(1187,1153061703682113693),(1188,14430150804),(1189,1148541610709139598),(1191,126457259958377),(1192,1603340847884836900),(1194,959370085260206213),(1195,1026904286045216792),(1196,1040457422299799716),(1198,846773498512949407),(1200,3383655),(1201,12618036865013211799574),(1203,117112082505881),(1204,1026935627428962436),(1207,689133764974657566),(1208,3121509),(1210,10268868617),(1211,1873594759013793872),(1213,1157562007659987028),(1214,86321931550853),(1216,959370085394522259),(1218,1031444175731146949),(1219,3449161),(1221,257520848090832965900962103304),(1222,86867257270295),(1225,11990861078954968186946),(1226,1878058225996628004),(1227,12752224305),(1230,12101532526851584565255),(1231,117653515968537),(1232,15301713974),(1233,1540300897656692758),(1234,116553870123033),(1235,1148555905367113890),(1236,3514697),(1239,12617964804669790674951),(1240,116556353404981),(1241,1031448570488528965),(1242,124826092322162295106363431),(1247,7379382221162167181336),(1248,2924873),(1250,2109568691251538281200733216997384),(1251,109960827248721),(1253,9150485859658302169097),(1254,711652309847171095),(1255,7822131125819473125460),(1256,14295908373),(1257,8560320698775009263749),(1258,139648178307125),(1259,8523395679379461947524),(1261,31133418946813199529541654),(1262,208915396993069),(1263,846827761556663722604560433174),(1264,110512261243028),(1265,4685959440663499751472),(1266,123151745196057),(1268,118211795779732),(1269,572004987136565279),(1270,15301812291),(1271,15101313105),(1272,103367843513964111937658905),(1273,13208364209916567248966),(1277,139646433435673),(1278,12101532526851584565256),(1281,1720444884832018526),(1286,846771848238760081),(1287,631419243840446821342454792354),(1288,16711950551),(1289,196271013724220),(1290,1878091761571389541),(1291,1108009218089869510),(1293,31133418915280302805082134),(1295,210023767433310),(1298,110511455936645),(1301,267426484283635815526437519368),(1302,314470321470415540720478142508),(1306,609136020496080754009288392838),(1307,572013784303271974),(1309,1143997876692525111),(1310,572013784303370278),(1312,1720444882482815007),(1313,9371657643955940237345),(1315,68010305438936717872816274),(1316,140752589529289),(1318,208915397386300),(1319,9224480049372071608498),(1322,16711950558),(1323,8781505959233355767953),(1327,8486285993161497190537),(1328,123153423269913),(1330,1612345298024783945),(1331,572023680109625406),(1332,1035944471051493460),(1333,38387859348748909282582550),(1334,1035945576267300947),(1339,1144031963700273247),(1340,12101532526851450347528),(1344,1013430327111630998),(1345,1148541614467629206),(1347,108202919607636519171989542),(1348,92919001432199),(1349,13208364209916567396390),(1351,27918278760),(1354,85772108210200),(1356,14295908485),(1357,2109551359182891937089464029028360),(1359,900803498022150168),(1361,92919269892229),(1363,135803981471877),(1366,1720444882482872351),(1367,16712007895),(1368,105011816611870),(1369,10537345157),(1370,117112082702493),(1374,7221384602531700378310817012285462),(1375,115758115495227372037423126),(1376,15385134050509878386741),(1377,13134563722822712729673),(1378,208915732930620),(1379,1720444882952626235),(1381,13208337187768912715823),(1382,3088741),(1384,1013428127148531847),(1386,1603338648727167012),(1389,9113547359708362563741),(1390,1004420922859765790),(1391,1711434935388479533),(1395,4686017987457581506591),(1396,14295654548),(1398,89620802142363),(1399,1720444884026376251),(1402,1040453574143418569),(1403,10268868743),(1404,8560329699926614810760),(1406,74357129229057800495366290),(1407,210015244574814),(1408,1657381844255637552),(1412,68915007406661793116618780),(1413,74961886890404044908191817),(1415,9076811512392852299977),(1418,1049431632984088724),(1420,15436906723),(1421,1044949476249747589),(1423,1040455223679312073),(1424,136904298799273),(1427,139654017458350),(1428,17114800343),(1430,9408911461862038323398),(1431,27649843304),(1432,107598382910852910686052425),(1433,981886983952621719),(1434,1108003720128938134),(1435,2576128490155799620174094440783916),(1436,16712007905),(1441,12618036868861838041110),(1442,17114800353),(1443,657599221734514741),(1444,13490135190),(1446,2576128491667288936085707345477676),(1447,1585320401456848913),(1448,15906472125),(1449,17114800360),(1450,1477237857550147654),(1452,15638241481),(1453,14130701413602044952646),(1454,123709488226505),(1456,1121524411662123108),(1458,1031441426750709908),(1459,96768164659336),(1462,1031444175731179726),(1463,9445881514501254660255),(1464,8707908163812835532964),(1466,1108003719927685270),(1467,8486263457566811160592),(1469,9150292209824074612856),(1470,572013784035156041),(1472,8560050448708479811719),(1473,12986944728737324982289),(1476,31133566520765789206003734),(1477,1153025969889755293),(1478,13577299091390355546160),(1479,136905774579814),(1481,262470492037476332790507159556),(1484,140754200338601),(1485,1031442526463664276),(1489,13909417055807135875151),(1490,1720444884026662999),(1491,74357498236005668642668679),(1494,117111478493317),(1496,10268860552),(1497,12618144951404268347417),(1498,15638257865),(1501,117108257243283),(1502,117108928356404),(1503,13134550211474074664996),(1504,2150170653798176453410861072367660),(1508,140754200338633),(1509,123153423269941),(1510,117108257128581),(1514,123153423179829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea3bdcab50075 0xb4c01d41cd839a 0x2214053887e8077 0x224436088b885a7) (w 0x1dfe15288308d83 0xd5e270857906ad 0x2e8c233811508b1 0x1c3c39085e10ace)) (q (w 0x1c5437f870d11c2 0x61423e84428f0b 0x1c3c27f888b0c7e 0x8cc4f088690ec2) (w 0x20c415282a30ece 0x1e12119c8790262 0xdea3c2c52f08f2 0x1d9a1dfc3bf0a7e))) (q (q (w 0x151428a4789854a 0xa8c41845158ffe 0x1e7637481308f2b 0x4821fbc3f707f5) (w 0x12bc26d83f7163e 0xfee20b8b6c8243 0x1cf41ea85bd16c9 0x5b41c2838f008a)) (q (w 0xe1620b88d082db 0x35c50b82a30e59 0x1f8c1f888ad082e 0x136e58f8837094e) (w 0x112408f82a50ed9 0x16c421680ab06c2 0x1f8c1f888ad09b6 0x105c58f84a7106e)))) (q (q (q (w 0x105c48e8b5d015a 0x136e20b891c8157 0x112400882fb0025 0x2a643ad80fb089e) (w 0x4626d84170b62 0x1d6a17dc4a30281 0x105c00884011532 0x3239ecad10906)) (q (w 0x2b4439e87070a32 0xf5e1eb83a08e7b 0x22e43db879f85ca 0xd5a3d0c8a7107a) (w 0xd5e33189610d22 0x28ec3cf82a50ea5 0x1e7e152876a8d23 0xd5c36e46918d22))) (q (q (w 0x125c37a83a10752 0x20fc41a87a3093e 0x1e8440086911072 0x1c00683f10a3a) (w 0x1c1c21585190642 0x1d7c20b8373086a 0x120c05585010062 0x2a409243578e7a)) (q (w 0xd5c13e80110802 0x11321abc4830e7a 0x35c09280b502ce 0x129c22f40b5961e) (w 0xc642278aed074a 0x59e05a85b1024a 0xd842278a81001d 0x1e7c1348a3a801f))))) (q (q (q (q (w 0xe9437a883e874b 0x9a445c43a58a02 0xf8c1c083a5114e 0x1adc2dd42698642) (w 0x200c3b54381914e 0x2bfc39886df177e 0xa2c0db802f0702 0xacc134838d0a42)) (q (w 0x57e190842302be 0x57c22f8b5d0159 0xd8400784450082 0x2a6421580fb02ce) (w 0x16c42db85c90b9a 0x2ac3af8417016a 0x1e0a05ac35709b6 0x113c00984a70022))) (q (q (w 0x136c00585190152 0x2b44383800c8017 0x4454c80fa8023 0x2e20b800b016a) (w 0x10ac18c811f001d 0x4ac5d680df00a6 0x3e26d80ab082e 0x2c1f685c905f5)) (q (w 0x35c0064011801e 0x2c22e80e30022 0x10b426d8417001e 0xa943b2400b882e) (w 0xa94417400f905e 0x4442468b888023 0x2a612782548027 0x1e5a055c5b7051d)))) (q (q (q (w 0x127412640b58886 0x7f452f81f682bf 0x11bc119888882cf 0xdd40a442698846) (w 0xace3ff80f10e36 0x176a17dc0ab0bb1 0x222a18cc5450afa 0x1874053888d0362)) (q (w 0x24bc2ec43579122 0x1454448861d06ae 0x1e2a1abc8910996 0xd5c44480eb08ee) (w 0xe06237887886c3 0xd861ab888906c2 0x22421d2c26f1121 0x1d2c3d244018bb2))) (q (q (w 0x21e41e5886907de 0x1864449857908de 0x13842b385230802 0x22341b083a51116) (w 0x22441ab8889014e 0x6c45cc888a86c3 0xd8449780a7111a 0x37c1c043a59122)) (q (w 0xe060a3814306ea 0x912200c3571112 0x25bc08d83750056 0x29c0bb8401022e) (w 0xd8444883a50baa 0xdd600287008057 0x1c44348b830e8d 0x235c39b86d300ee)))))) (q (q (q (q (q (w 0xac53b88310f5a 0x22441b0892f0b8a 0x5fa038c3571112 0xaec3a3814b0336) (w 0x198417f830104ce 0x2ec436a81eb03f6 0xdd41c080ff00e2 0xe942ea802b0f5a)) (q (w 0x16dc2d883571112 0x22441b08831125e 0x70c3ff402b8ffe 0xac15186270522) (w 0x5fe151802a80e3 0x6aa15dc07101e2 0x8cc444817f01d2 0xac03882bb10f2))) (q (q (w 0x6ae15182b880e3 0xac3eb82f100e2 0xac3eb81aa80e3 0x222c06785d28357) (w 0x1d1c1fa817f0e16 0x964133892b1112 0x6ac18383030c36 0xac44987d700e2)) (q (w 0x61432084aa819f 0x186c01582a31112 0x33c12f830b0606 0x104a038c89300e2) (w 0x14bc434888b0546 0xac3eb80710a6a 0x9dc50740718ffe 0x8cc10f8878819f)))) (q (q (q (w 0x18fc3ff417f8056 0xacc0bf80e9030a 0x6ae162878082ff 0xe2c1d883cf0011) (w 0x16f419a8547121e 0x20a4003806d0832 0x1b63fe81310a0a 0x87e4c686031061)) (q (w 0x220e4c1c90261 0x170a004c41b0832 0x39414742b384f2 0x176071805c8577) (w 0x38e46988e11231 0x502037c06f0261 0x1674405435780da 0x1bc3dd835701ca))) (q (q (w 0x1c1c072800c86c3 0x13ac40543759736 0xd5c1b0c361000e 0x99e133813086af) (w 0x234c4b089f30871 0xe06244857b06a6 0xe96245857901c5 0x5d2175c2bd05d5)) (q (w 0x1662079c07d01e6 0x90410843cf87ce 0x23844b085790472 0x84638a86ff0e1a) (w 0x4c2103c563040d 0x2d0c448423984be 0x2e64098424190ea 0xef61de87fa84bf))))) (q (q (q (q (w 0x10064388ac31145 0xf8221cc1c70521 0xe8c09843e18aee 0x6b60d686728887) (w 0x21820e3c1c70261 0x1116098806900be 0xee2227c5271661 0x4be29d82cd025e)) (q (w 0x19a2166c53b09ce 0x13d428d43b9914a 0x84418445d8a2e 0x34222fc833105e) (w 0x2c2c45c40d186be 0xac1d344899122 0xa0614085fc874f 0xde224bc54509f1))) (q (q (w 0x2afc2ff403d807a 0x13d6320813089d7 0x21e2134c2690055 0x4c2134c26909ea) (w 0x3b427941fd83fa 0x13cc310800c89e7 0x70c09844f384d2 0x141603081308387)) (q (w 0x145e08f8515828e 0x4c229dc5450261 0x16fc14641e383c6 0x9a428b84f28a8f) (w 0x13ce02987e284d3 0x167606e8279051d 0x1e1a2d8c11f1511 0x322e1c86708e2)))) (q (q (q (w 0x180e38085ff80c2 0x188608c811f10c1 0x4c20f0c1e10261 0x122c533463f8fa2) (w 0x1a46255887a8cc3 0xf7235bc26f0261 0x22121eec7770872 0x8c00644398d82)) (q (w 0x4c2011caf70292 0x11dc3cb43dd87ba 0x4c4320887a8dab 0x10d401086c08c83) (w 0x1bd629a8ae68d83 0x22143d5882f110e 0x18f42ff470190ce 0x1c022ffc1490a32))) (q (q (w 0x29a40d1463d8d82 0x11ac306812f068a 0x1c8447083c710fa 0x1d84387870d055a) (w 0x2214440882f110e 0x22b2385c00710ce 0x6432c852b025e 0x1c2c01088b106d2)) (q (w 0x8d42ff80b50c7a 0x186c30e80070572 0xaf413484350062 0x1cc1ee82d1030a) (w 0x1fb406942358262 0x8416582d10d82 0x2c5417d40d384d2 0x146438042fb9672))))))) (q (q (q (q (q (q (w 0x6bc0f6889b0252 0xae20f6c2d1086a 0x18f21b4c0070e7e 0x9a421a81290a32) (w 0x17dc5de88e48253 0x7cc185812902ee 0x50c1b881ed06d2 0xb441348af70292)) (q (w 0x4c411a82fb01a6 0x1d52039c3dd00e6 0x1ce0988073000e 0x4c400c846f1131) (w 0x4a65de87d281a7 0x12aa0f6c92b0261 0x7ce320818509ea 0x1cc0f9818508ad))) (q (q (w 0x1cc0f9846f07ba 0xd5c453407387ba 0xb4c316886683e7 0x22c400c423594d2) (w 0x6409842fb8002 0xda624e869c86af 0xa545a480971265 0x280c46c88e50196)) (q (w 0x3b44b088e11482 0x14a42f080f10042 0x20bc2948b2f0af2 0x1cc07882690042) (w 0x186c3ab8130812f 0x10d404b8427052b 0x4ac029807301e2 0xe1c49c409784d2)))) (q (q (q (w 0x14c14a437181e2 0x14841ab43dd8256 0x22e445a82691672 0x1cc04b837107ba) (w 0xd5c2fa86c086af 0x25c039893904d2 0x3b406e800d0886 0xb2c523409780e6)) (q (w 0x17dc38c81910312 0x51c2a6803f039a 0x3a408d83a300c6 0x3409580530a02) (w 0x2ce403980ed01ba 0x25c30e85d90b6e 0x20d44f5887c80c7 0x9a409880490f62))) (q (q (w 0x1a9c30e807301e2 0x84c0318357012e 0x22d2024c0970c3a 0xbec00c806701aa) (w 0xdcc03980f104d2 0x19c06a88a880c7 0x1f640318523114e 0xdcc03980f104d2)) (q (w 0x4ac02981310826 0x1cc07880e90d22 0x11dc49340538092 0x1cc078804910f6) (w 0x25e5be888680c7 0x9a4031852b01a5 0x170c43540638092 0x1cc07880e900c6))))) (q (q (q (q (w 0x2252024c04900a6 0x3a4097878f08e2 0x184273802100e6 0x2282029c2690262) (w 0x4c4029894f0826 0x3b4003800d0a5e 0x1484024807301ba 0x18e209831680a7)) (q (w 0x3b443087ed01e2 0x124456807301ba 0x153a069c0530262 0x21d42908659016e) (w 0x3b402988ad01a6 0x14e024807301e2 0x9a402982fb0261 0x4a403184e280a7))) (q (q (w 0x12403980f110fe 0xb32031c0530262 0xab443e813100c2 0x1d843488295084e) (w 0x10d401880631266 0x2204094892701d2 0x12443f826905a6 0x1cc078805309c6)) (q (w 0x29c3e1887e80a7 0x3a4078804900a6 0x251c098404980e6 0x13cc23e879100a7) (w 0x18e05386190256 0x4c437488f510d5 0x144a039c46f0c32 0x1e3a05bc6190446)))) (q (q (q (w 0x29c279877d128e 0x34e2e286190256 0x13cc52a80530f19 0x37630c812b014e) (w 0x4c406983270741 0x120c45d86b90dbe 0x18c237847d01ba 0x2bfa031c073081a)) (q (w 0xf12039c6bf0e6e 0x29c41b840d093a 0x376041813081a7 0x20b441f80d30f46) (w 0x18c09580a709e6 0x6c43c740d38f02 0x1822074c7910f32 0xdcc41f88370362))) (q (q (w 0x20cc03180a701a6 0x18742f140d388de 0x22a2069c47d01a6 0x1ae45cc86df021a) (w 0x3743dc88e70262 0x1e741a6847d0f32 0x22bc59c861d0a42 0x4ac05384f3113e)) (q (w 0x37623780d300c6 0x34c35389eb0f61 0x11f407440ed81ba 0x13cc076808301d3) (w 0x1874031812b014e 0x18742ad8b390a8a 0x34c09580a709e6 0x14ac062406381ba)))))) (q (q (q (q (q (w 0x18c44c80a7112e 0x354435406388de 0x11bc21180630dd2 0x225a031c13101ba) (w 0x3542d340838f3a 0xaa062c6e90846 0x2942e88063041e 0x4c2062c131018a)) (q (w 0x186444f40d38f36 0x11bc4a080dd8c3a 0x3b62e880630056 0x47428486790c05) (w 0x46433c410d814e 0x1a9c3d7411d814e 0x3a2094c0a70f66 0x18742d8800d1546))) (q (q (w 0x47407685f5014e 0x1744031802b06e6 0x3a6062813109d2 0xb9407483d7112d) (w 0x3b4053846f0252 0xdcc098810d064e 0x1744031802b018a 0x11bc074883281db)) (q (w 0x284441940e981da 0x1e6c2d88b0881db 0xdcc08e847d0262 0x18c01580e9018a) (w 0x171404b40638ba2 0xb4c5e4877d10ce 0x21ec2e8879b0056 0x25e03185451672)))) (q (q (q (w 0x25ec5be80d510cd 0xac59c887b012e 0x18c169879b0a8a 0xe1a04bc1310ba2) (w 0x25c43e887b0362 0x31603185d105a6 0x2df444389470955 0x4ac05384f3018a)) (q (w 0xb4c09888f510ce 0xaa062c0630ba2 0x3162e880c51282 0xac1e6810d139d) (w 0x29c433823507de 0x21f42b381310a46 0x21ec2e882d3012e 0x3144bd85e10c3a))) (q (q (w 0xdcc06a409780c6 0x4c4062897b012e 0x108446c409780c6 0xadc14d8a3d03ce) (w 0xc8c2c381d50af2 0x1dc2a483cb0b6a 0x316024809700da 0x35623b89670f1d)) (q (w 0x2c8403680c5112a 0x31604b83cb0b6a 0x225423b83ff0f1d 0x1b459080c50ace) (w 0x259c3c340c5812e 0x21b413785b508ee 0x159c062809716fa 0x1e6c20b80d481d3))))) (q (q (q (q (w 0x25c2e880e90056 0x284444a40d58ace 0x69426e40e98f36 0x18742ec8aa70b6a) (w 0x4362b38097112a 0x17940eb849905b9 0x238428788d915fe 0xa1a08ec57912c2)) (q (w 0x6cc0b0412f93a2 0xe7c07580230292 0x4bc15e82c50f1a 0x6dc0e2811d0cee) (w 0x13dc295834d04da 0x16d44358833092e 0x9bc2a2861d0b66 0x3a4015810d1732))) (q (q (w 0x159c2b6856f01aa 0x12401885550aca 0x8e06280970ba2 0x21b42cc83ef1129) (w 0x176413785210c3a 0xc842da83a10bb6 0x35604b8433085a 0x9643c6861d0619)) (q (w 0x14ac2cc859b07de 0xb1406a80eb0f0e 0x1b7437c85f3057a 0x35604b80490e3e) (w 0x4a459c85450f61 0x2e940a3811b0f5e 0x82c006802b00c2 0x13cc2e880df01de)))) (q (q (q (w 0x3a604b812b014e 0x58c57b85510019 0x120c074810d812e 0x8c06a88e115fe) (w 0x3a62f08579018a 0x127417280ed0055 0x236457f80e90922 0x31401180d511c2)) (q (w 0x8e2bc85e10ba2 0x31641a806d1059 0x4c2011c0230261 0x11dc04140d58a92) (w 0x20e053802306e6 0x1e440758af70999 0x29c01180970106 0x45c09e86da8107))) (q (q (w 0x3ac57b8149073e 0x29c01184770f22 0x1f145bb40e9812e 0x235c39b86d30262) (w 0x3ac0a480e90f66 0x25c09584770f22 0x3a601180a7106e 0x2b1421682c510c9)) (q (w 0x1cc4390813116c2 0x982076c0a71482 0x1764553810d0746 0x2db2086c0970c3a) (w 0xf04086854d050a 0xac2da80ed0f66 0x284459c861d0bb2 0x20dc04180e9112e)))))))) (q (q (q (q (q (q (q (w 0x174405380490046 0x3ac0124023812e 0x8c033883e804b 0x81413181668107) (w 0x16cc19d84f90aea 0x4c42a2826f0632 0x19c011802f014e 0x10aa074c063012e)) (q (w 0x16d41cc80ed8642 0x138459c85db113e 0xd3407488a90a46 0x19c0538023115e) (w 0x10ac04b410d812e 0x25a426e411b8b6a 0x227a08ec097154e 0x46c190811d0732))) (q (q (w 0x22a429184e10baa 0x22bc1a6837301d2 0x43403380a70046 0x3fc30989de81d3) (w 0x11dc3cc839f1546 0xd3407485d901ba 0x1af421a80a7115e 0x3a604b80670046)) (q (w 0x152403b8b810489 0x29c074810d90ee 0x18c0338023005e 0x3b41d040e98262) (w 0x17645cc85b51152 0x22bc09880e90dc6 0x25c03380a70046 0xdec075897481db)))) (q (q (q (w 0x37450d83ef1486 0x22bc1a6852b01da 0x444074869b014e 0x8c04b80670f72) (w 0x8c01780a7021a 0x18e098806300ce 0x8c04b806703e1 0x1b243098bba81bb)) (q (w 0x18c06e806100d6 0x25c03381310106 0x168c3f740618046 0x51a031c4170506) (w 0x24bc55780630fde 0xac05380670046 0x1ae04b85d100c2 0x24bc55780631799))) (q (q (w 0x8c2e880610056 0x1ac053809700ce 0x18615180488047 0x32031c1f90261) (w 0xa943b4406b8352 0x2bba04bc0490107 0x81c46c40dd8556 0x258447088a513ba)) (q (w 0x118c37d86f90e42 0x159c270859908e6 0x14ac2bc83ef0bc2 0x3b6053888c81d3) (w 0x43629585351159 0x22ba08dc0210ec9 0x4c208ec8a90742 0x29c1244129841e))))) (q (q (q (q (w 0x58629181d0827b 0x118207ac0f50679 0x1c2964163835e 0x6262ab855c82cf) (w 0xf220d2c5850449 0x1c1ea40af815e 0x6be2e5845c8353 0x10ba0d9c5310731)) (q (w 0x17bc13f41c58ada 0x4c400c84e1089e 0x16541b984e90802 0x258c35c86df177e) (w 0x661938527081a 0x4c20e6c2630261 0x7bc09841d183ce 0x1de03b813083cf))) (q (q (w 0x4c2034c0690261 0x77c098405f80be 0x7a60f4813083bf 0x4c20f7c1f70261) (w 0x72427d413183f6 0x7de03b838a83e3 0x1db20fcc1850051 0x22a0fdc0a70046)) (q (w 0x27f2045c7370dde 0x81e43a874d1396 0x120c2bb82ed1275 0x27c437689351172) (w 0x234c1a687ed020a 0x83e2bd83ce8417 0xfe050803f0139 0x10e404ec2a508bd)))) (q (q (q (w 0x28630d861d0996 0x120412e856d0abd 0x19ac31d86c50cda 0x88e30d89fa8427) (w 0x1684492821d0425 0x183423f83eb0756 0xb844d1834501fa 0xf1c4d486ff0b02)) (q (w 0x38c533872111a6 0x1c3c38687170e2a 0x1e8c2428761093a 0x88c152882d1072) (w 0x1dfc21180310996 0x1432111c0a1043e 0x244a0fcc1f90392 0x53c11f8345061e))) (q (q (w 0x1e5c0c984eb0302 0x102c1a4829f03f2 0x2ecc21f88db0226 0x194439086bb1346) (w 0x1ccc150824d0cfe 0xb9424e87390e62 0x1edc45c85e11482 0x22c44488875107a)) (q (w 0x186c10f80a10446 0x4ba050c61d0062 0x159427284c70c56 0x178456285f3114e) (w 0xbac4b38796825f 0x187430d88b9025e 0x131c453414f8092 0xd1c162851b158a)))))) (q (q (q (q (q (w 0x16f401284410f2e 0x7540a785b50816 0x18d439086bb053e 0x1cc439984890cfe) (w 0xb9424e826d0e72 0x12431e8a410222 0x21d441e87b71172 0x1c30d88910ee6)) (q (w 0x1dd20a7c0a10c3a 0x1d9c3a987630dea 0x13e20c0c2a30092 0x6020fcc4e5098e) (w 0x6060a780a10c36 0xd12012c0070049 0x1e040d5860d08d6 0xb842bf8721004a))) (q (q (w 0x299c0fa870f05ce 0x1214024849d0ba6 0x20fc3ae845f0f46 0x2840a781811062) (w 0x28630d84cb0062 0x155c2bf872101f9 0x1c3c235847f05c2 0x14d43b08a6703ea)) (q (w 0xeec5e640fd893a 0xe7c07e8780829f 0xc407f81790806 0x1a14000882f0946) (w 0x23841518aad093a 0x3f629a85d30e1a 0xdf416280570425 0xd1449f860d08e6)))) (q (q (q (w 0x15e2f089dd0a6a 0x42c02b80fd1345 0x178434289dd0cce 0x26a437f8809143e) (w 0x1c8446988e1078e 0x1c3c38687170e2a 0x17d429a85d30002 0xa8c416849d0062)) (q (w 0x3f615187a300af 0xf4c2c78b1b0019 0x95429c84e5049e 0x2d4a085c35f0b9e) (w 0x78c20441798a76 0x28d459a418186c6 0x13940e589d28427 0x5140c841cb898e))) (q (q (w 0x7340e941458892 0x84a111c13100c6 0x11459a4213882e 0x79403142258082) (w 0x14ac14b41e583fa 0x56432a800c846b 0x6460c6819102ae 0x8c44e80611065)) (q (w 0x10f41e1843a847f 0x24542b18bc0848b 0x138451685fd11de 0x6e427742498bc2) (w 0xb0c2b98a130ae6 0x93e53087688373 0x10c10b81c303f9 0x2b2021c1ef03be))))) (q (q (q (q (w 0x2b20efc3c1096a 0x292426b84b30952 0x14141dd800c84ab 0x8a411681fc84c7) (w 0x8b602f8b668453 0x9a641780011061 0x2d9c09881c90a95 0x20404680ac84df)) (q (w 0xc1a01fc03f013e 0x178a040c1cd0c4e 0x8e40b9406180c2 0x2361798303039a) (w 0x184384846f0105 0x206040830c80c3 0x7b204fc61b030a 0x5ce30783090bd6))) (q (q (w 0x213a030c2d900c1 0x1844d841ed800e 0xa0e024800e84ff 0x9a2030c06104fe) (w 0x9fe030894f0546 0x9a2029c61b00a5 0x253c0008767054a 0x3c13f804900c2)) (q (w 0xf62007c27f0092 0x792030ca251762 0x182027c063009e 0xa8c269406180ee) (w 0x9a2031c00f00c2 0x14a43ec806300e2 0x9a2031c6ad0bea 0x18c2514071917a)))) (q (q (q (w 0x8ce010823280c7 0x20ca046c1850119 0x18c04bc46f012e 0x9a430d812084d3) (w 0x43c4400f801e 0x12403889070092 0x26c4007c00f00c6 0xc2c11c8b8a80c7)) (q (w 0x3c031828280e3 0x18e11f8768801f 0x2ed40fb833900d5 0x1ae25281e306be) (w 0x17b420f84d50639 0x2c7c1af80d11506 0x2f5416c823281a3 0x3465da80d08243))) (q (q (w 0xa420fbc5350ec5 0x13ec01683b516a2 0x139426381c909f2 0x9fe13b828a84d3) (w 0x1be032806f0019 0x1c3a04bc121012d 0x174c3b5876309fe 0x9a442184d3054a)) (q (w 0x12404f823301a2 0x3c0038121012e 0x267204bc9b1001f 0x12345a7409f869e) (w 0x78417b8a5681a3 0x3c14141218b16 0x140c016400f812e 0x61407081ce805b))))))) (q (q (q (q (q (q (w 0x73e024876a812f 0x32119c1231199 0x2b202fc05f00d2 0x12c228428389b6) (w 0x145c1b742878c16 0x173400784a30bce 0x4641318148852b 0x1d7428b844b0736)) (q (w 0xa8c00384170b9a 0x164214ac00f052a 0x1c0e682390c4e 0x182c022826e852f) (w 0x104137429b86de 0xa1e14d8451050e 0x6dc0e48995039d 0x9e43b8828f057a))) (q (q (w 0xade23b87508557 0x177c1558125011a 0xa5c14d8451050e 0x3c20b85cd0ba2) (w 0x1c0248769129e 0x2e3420383e0824b 0x104137825904ce 0xd9c228804b008e)) (q (w 0x3c20b85cd0ba2 0x143415b404b929e 0x177c155800d038e 0x3c3b481250096) (w 0x1c5437f870f0ec6 0x253c14a80490ba6 0x9be153812585b2 0x10602380410765)))) (q (q (q (w 0x11e33a82a50f01 0x17342e88297050e 0x11dc137800f082e 0x12c0234287824a) (w 0x49420b8477050e 0x1bfc007826f05b2 0x49453087610e2a 0x11e092833705b2)) (q (w 0x184025c4770f01 0x11c15382a30eba 0x11c007800b1796 0x17a458c82b280c3) (w 0x1c1c14183751236 0xe140ae844700c2 0x3c20b85cd008e 0x53c0b34047800e))) (q (q (w 0x186251800f008e 0x49612c805116cd 0x7244f486a9039d 0x9be28680f7036e) (w 0x9bc0308049056d 0x1da42e9870f0dbe 0xa0e030800f0092 0x151c0f1836b019d)) (q (w 0x3dc33a81c3051a 0x1c20b850d030a 0x33e0308047001e 0x33c143c2a50095) (w 0x179a067c28314c2 0x105c2e6851d0e5a 0x78c5d34283800e 0x17a45278279001a))))) (q (q (q (q (w 0x13941b284fb130a 0x148442181cb0392 0x2bd40308283019e 0x3c20b85cd008e) (w 0x3d408c8b46808f 0x12f423b8781073e 0x11c25788330972 0xa8c3ae8517001e)) (q (w 0x3c42164061854e 0x9bc3a840cf882e 0x100c38781970dbe 0x120c3a981f70ec2) (w 0x11c06783730982 0x100a078c00f00c2 0x3c40cc80470906 0x3d41528adc81eb))) (q (q (w 0x3c602385f501e2 0x3c03080cf049d 0x3c60788047095e 0x184067891d0ec5) (w 0x12e4056800f082e 0xcdc0788047097a 0x3c20b891d01e2 0x11c25e84b9015a)) (q (w 0x17e44cb859e808f 0x11c41f406185b6 0x21dc3af88a8819f 0x3c6457852b0a46) (w 0x3d63b6852b0ec5 0x43429181f310e9 0x2c640574197915a 0x2dd43af8331015a)))) (q (q (q (w 0x9f43ad80fb0426 0x105c42d89491532 0xa02057c5c9014e 0x6ec43640fb8af2) (w 0x26a433d8871105a 0x22e05386370116 0x1dbc3b180e90ed5 0xc4053808b0eda)) (q (w 0x22542f081ac8117 0x2cd41a3808b112e 0xd0c29083930246 0xdb425f8aaf0d6e) (w 0x2a6405784830642 0x105c1f8885b1292 0x1c2fa85c9014e 0x3a623787648117))) (q (q (w 0x3a40f9c2a10df9 0x1842045c08b0d32 0xfbc4bb421387be 0x13645b385670dbe) (w 0x22a408e8877044a 0x1adc1b680f1005e 0x2bc59484bf0642 0x108c20b885b1292)) (q (w 0x1662057c5c9014e 0x2bc0f940f18e06 0x89405780e8844b 0x22e0a086990116) (w 0x277448a868b1181 0x1b34365872111c2 0x1a404d40af8bc2 0x1a6003895500fa)))))) (q (q (q (q (q (w 0x1f625384ad07f5 0x50204dc5810809 0x1d92045c08b1422 0x4641314225952a) (w 0x9be04581490286 0x145c130c14f04c1 0x2dec310851484fb 0x221423e879701ce)) (q (w 0x8c045826f04fa 0xccc0b2408b8116 0x596003821681cf 0x190a10bc0070bed) (w 0x1c4d3426f800e 0xa0e00382b88503 0x226a14ac007111d 0x1c1324297800e))) (q (q (w 0xaae003831c84cb 0x275a099c0070265 0x1c4ae42b3800e 0x28e00380a28573) (w 0x91a166c0070839 0x1c1f84247800e 0xb9e003884a85b3 0x17c20c5c0070315)) (q (w 0x1c2a042eb800e 0x5b6003816c85db 0x64205bc007016d 0x1c0294191800e) (w 0x236003808c80a7 0x5ca038c00700e1 0x1c1014173800e 0x1e00380428407)))) (q (q (q (w 0xc1a021c35f06b9 0x73414a82f7842e 0x98a17dc26f0472 0x36e0a3814301b6) (w 0xbda092c1d50249 0x18da137c26f039a 0x186418842f7814e 0x14ac29888a0861f)) (q (w 0x120c5ad8afe862f 0x15e4226844b068e 0x272c0ce813a8633 0x76c285431d8e9a) (w 0x116438f8961020e 0x154a083c6a50cba 0x1e920edc3530932 0x6b2191c3ab0752))) (q (q (w 0xcc62f083530932 0x278c39986eb1595 0x17842458ba5020e 0x138429185670af2) (w 0x1cc5d941078662 0xc8a039c40d093a 0x1b841894323875a 0xcce38f872511a6)) (q (w 0xe8219bc2670261 0x192c36f813b065a 0xc0a196c6d70d9a 0x16fc0494339852a) (w 0x52407783288677 0xccc56240ef828e 0x22c400b81cb114e 0x7542638336802f))))) (q (q (q (q (w 0x1f1414f88a70e9a 0xe0c057867f0ace 0x230c17284730e72 0x217c09f83290f6e) (w 0x22b400b84631162 0x11dc3cb80eb16fa 0x122c43a846f110a 0x504045889104da)) (q (w 0x230c47e8b82802f 0x50400b85890e9a 0x22c448848b10ea 0x1e5c17d87b7107a) (w 0x132c2fa861f08ee 0x6340ab86d4802f 0x2be0a08263022e 0x45e11c81e10d85))) (q (q (w 0xce40a3c1cd02c9 0xbcc0c18159022e 0x181c2dc8092822f 0x3bc0a040938b96) (w 0x22c448848d0f6e 0x1edc1798483015e 0x22e40458891091a 0x11bc44240af802e)) (q (w 0x264a057c0af01df 0x16842cf832f0af6 0x1a603483288307 0xaac30a858d0081) (w 0x69c21885b50836 0x241e8803e8083 0x10c420c841b0556 0xc0c14a8041098a)))) (q (q (q (w 0x3ac09f80690116 0x2834313403f8282 0xfa0c6c2fd0083 0x1d34034818d000a) (w 0x60c12c80990406 0x11dc3cb80eb027e 0xdec190805108e6 0x1af434d86ff0e3a)) (q (w 0x65c4ed834d0482 0x504458885f115a 0x132c23180171172 0x22c448887507de) (w 0x130c391403f8846 0x9c0b78295010a 0x2ea013c1170652 0x55c14a88f90676))) (q (q (w 0x4fc131841b1302 0x172c04584bb004e 0x32013c14101d6 0x146c59681e30166) (w 0x293445384c709ca 0xd1c21d85a50816 0x1b2c47d872111a6 0xfbc5c1819b0d9a)) (q (w 0x131c0e940518b96 0xb540f08b670262 0x1a6133863f052a 0x1a43a6805100e1) (w 0x11dc3cb80eb027e 0x2160a0808b1122 0x80c03f80510e99 0x189c14a81cd02ea))))))))) (q (q (q (q (q (q (q (q (w 0x4fc002808505e2 0x224423b879701d6 0x1463db81410116 0x13940d781e909f1) (w 0x293400a88a7098e 0x1c84469843b0b4a 0x1d345c186cd0d96 0x1edc02885050b12)) (q (w 0x11dc3cb80eb004e 0x224443a8141007e 0x3bc00b88b90116 0x3ac36a4015815e) (w 0x1dc07781410292 0x21a00ac141002a 0x2604218816f05aa 0x4fa00bc1570836))) (q (q (w 0xbec3cb402784c6 0xfe265861f08ee 0x4fc1318589002d 0x11dc442879701d6) (w 0x3fc028c14108de 0x22c44886b1002a 0x85c0c84015802a 0x9441ce83b2810b)) (q (w 0x4fc15a81651666 0x1624133863f00fe 0x91c075817080ff 0xc1c186879705f2) (w 0x50430f82c5007e 0x22142658015057a 0x201c028403f88de 0x541628797057a)))) (q (q (q (w 0x7340b281590282 0xaf417983030472 0x541628797007e 0x1944044817c807f) (w 0x34410486d7127e 0x52c03f874d0336 0x2214075817102ea 0x217c237846308e6)) (q (w 0x123426588751162 0xaf441e81110f6e 0xb143cb82c3057e 0xfc3db8141002a) (w 0x3ba01fc08b1122 0x1e5c01f80770d42 0x560a08015058a 0xfe28a82610285))) (q (q (w 0x4ba028c14f0652 0x1c8426b82850992 0x122439c87310c6a 0x224445c849d1482) (w 0x5444e826d0116 0x7ac5b3407f8f6e 0x21e06f826104c6 0x1fc044c4831205)) (q (w 0x14443a808b0142 0x5444e82c50282 0x79c2e34099907a 0x2be21585bd09fa) (w 0xc34043822b0c4d 0x7c10640878616 0x19642b385a10df6 0x21c12c80af114e))))) (q (q (q (q (w 0xebc1d8874d0866 0xa141f18237012a 0x22c426e84d704f6 0x5444e808b1122) (w 0x28403f80990282 0x44444e82c510ea 0x50400a80510f6e 0x7e0458891107a)) (q (w 0x95203fc68f1481 0x1fc45c80958c36 0x1edc00f806d114e 0x20f4045889100a2) (w 0x5444e82c50282 0x7c23e8884803f 0x2acc194401f8f2e 0x14600f814101b6))) (q (q (w 0x80c03881cd0c4d 0x4c2038c6c10142 0x102403fc38d0fc2 0x110428388ad176a) (w 0x19fc56086bb053e 0x127439c87310e66 0x22e42f08a4105ca 0x1edc088840d04da)) (q (w 0x2dec0f586ab107a 0x221403880770292 0x7c01280511122 0x50400a889d0116) (w 0x5444e801f00a6 0x13e40e68574802b 0x18dc0fd401f83fa 0x2df41254051814e)))) (q (q (q (w 0x2664f2806280e3 0x1d72050c08b074d 0x8c3a840af8046 0x5423b80d90167) (w 0x8c3ba40998132 0x346011876e8177 0x1d9206fc0230ed5 0x2cc00a41178046)) (q (w 0x22c4cf40b381b2 0x14ec0d8883481b3 0x20dc03385dd107e 0xa84097c61d014e) (w 0x1d9a098c099002a 0x6e459b402b8056 0xcc432f849308fe 0x178406f81ad09c2))) (q (q (w 0x2d142ee80bb0a76 0xd3416280d10062 0x540fd808b0056 0x12dc17982128283) (w 0x50e07f89cd1296 0x29c07a861d0281 0x1d7400a80230ec6 0x26409880150046)) (q (w 0x238414e88d881eb 0x1bdc54341318af2 0x5062bc896111c2 0x26407a845b0029) (w 0x16f411e40998166 0x2ce19a838f0856 0x1c7420a801b0c49 0xfa44c388bb0cb6)))))) (q (q (q (q (q (w 0xd436586cf11a6 0x14ac1a6898b09a2 0xbdc00a403587de 0xcbc1d5899281eb) (w 0xd342bc871d0b32 0x93424c84930a56 0x27920a5c6f90d2a 0x1c606c80f500e2)) (q (w 0x118c05981071069 0x20e4239803101aa 0x1b4c288874100ea 0x122c2bc8ba50e6e) (w 0x1c417b89e50542 0x622038c0d9002a 0x22942d0823b0ef2 0x1b4436f87210dfe))) (q (q (w 0x134422a82090d9a 0x414246819907de 0x1ecc290886f0ace 0xbec2eb84bf1142) (w 0x2e3c457813d061e 0xbea03ac0a7112e 0x3d643b87a90c32 0x2ac400a80b7107d)) (q (w 0x364246848300e2 0xd44ed41078542 0x1e8c10082fa806b 0x14f415080350332) (w 0x3640388075020e 0xcb201ac0150132 0x1a941aa80c10d12 0x23ec10d84630722)))) (q (q (q (w 0x664239886d09a2 0x3d42e2830f020a 0x108c01a887710e2 0x1c403a81070a7a) (w 0xd600a809901b2 0x21dc13386190405 0x5401a83ef138e 0x275201ac0710132)) (q (w 0x1d606a812b16a6 0x35402e806f0165 0x1c403a803480bb 0x83a01ac9e5002a) (w 0x1c62958161126e 0x8c3a986190265 0x123424580150176 0x120c045802b00c6))) (q (q (w 0x1de203ac099006a 0x2c0412e86df0e42 0x75c337819b0d72 0x198c4ed843f041a) (w 0xcac19281110026 0x1d4c03884630eba 0xbec27085670366 0xc4187861901be)) (q (w 0x17141f7834d0ede 0x29c3b68b7d0eea 0x13843a581b28027 0x2ec075817901be) (w 0xd342958b7d0026 0x8c3b1401383f6 0xac04c80150026 0x1d4045803500c6))))) (q (q (q (q (w 0x2ec0dd80ae8027 0x7ec06f84bf0b8a 0x1741b9803501a2 0x1d400a80990026) (w 0x10ac54c89688027 0x187426e85d90b6a 0x4c015c61d04be 0x2d1441f4035802a)) (q (w 0x1c6011875280bb 0xd400a845b0025 0x2ec0bc80de8027 0x1d62378116806b) (w 0x154a045c01303e5 0x11e43188b4d06a6 0x2792057c5e1081a 0x4c03a408b8116))) (q (q (w 0x1d60458063002a 0x5408b80131349 0x1cc02e40138026 0xa8430e82fb0f46) (w 0x5404c807500a2 0xbea02ec0130142 0xd2038c0710c3a 0x1d7408889eb0032)) (q (w 0x28402880710046 0x5404c80750026 0x1d400a83bd00ba 0x4e03a801508b6) (w 0x123c2fd40158546 0xa9c00940238afe 0xee201ac0150eba 0x1a2456581c50ef2)))) (q (q (q (w 0x1a943328183062a 0x1c74239837b0036 0x17611c814680a3 0x1c630d82f316dd) (w 0x1ce41b81f91069 0x20c203ac2650e75 0x11c44f408b819e 0xf9433240999112)) (q (w 0x28623a8465090e 0x2ce58f83f715f1 0x29240ef40c1976a 0x3c44340cf89ae) (w 0x3665ac8b7081a3 0x4a06fc5ed0599 0x56c05640f58f0a 0x24b448088dd0012))) (q (q (w 0x20c4005882e8013 0x2c7c1af80de815b 0x2c3a06fc4b1176a 0x173c054810b083e) (w 0x4163ca80128153 0x41e0e5807d02cd 0x2ca085c015106d 0x210c35a888b00ee)) (q (w 0x4c2978521006a 0x98c4be800c8167 0x36e06d8119023e 0x2cc082806b0635) (w 0x1ae08580350026 0x20bc20b827d0859 0x20e441a85d301ea 0xd403580310546))))))) (q (q (q (q (q (q (w 0x22a035c013020a 0x1ae009806b0546 0x20bc23e80db0f01 0x36c01a40b3806a) (w 0x41c15180b281b7 0x4c01a810500d6 0x4c5e580130d5a 0x2ce415801280d7)) (q (w 0x1e8c0a783f9007d 0x78c11140f5806a 0x2ed40a7814904c2 0x3d40bb80fd00ee) (w 0x1ac15180350026 0xa8c22f41078026 0x1ac21a81070217 0x1c443a041078026))) (q (q (w 0x150c043825904ce 0x6ac41685330e1e 0x14c30d89a1012a 0x344059883f106a) (w 0x8fc0098021020e 0x202043c03500d6 0xa8c04340818c36 0x15c07a40878026)) (q (w 0x1b403580150026 0xd202bc035010e 0x13428d403f807e 0x2d44039404d83c6) (w 0x6bc1ca814903d2 0x172c01f804d04c2 0x131c274883f0102 0x1b411f805709ca)))) (q (q (q (w 0xd40358435010e 0x1ac21a810b002a 0x13600986ad0026 0x5943d1815902e1) (w 0x2ac41818239039a 0x1d04020863e80af 0x134246882d1706 0x1c5c02b86d30a02)) (q (w 0x3ac41f882d0ec2 0x1060098035002a 0x24c0c38017004d 0x95c01a80eb0242) (w 0x162c11c81e105e2 0x1a4002813e802f 0x12345c187410b12 0x1c5c36980170f46))) (q (q (w 0x10d4178882d0ec2 0x3ac0098501009a 0x10414a883f006a 0x11dc0264005802a) (w 0x5400287810a02 0x1dc350804a800b 0xd400a8005002f 0x540458501009a)) (q (w 0xbec07e40058026 0x174430f80130f02 0x1400985f50996 0x11dc00a8501009a) (w 0x13400b8501009a 0x41401a80150a02 0x11dc06d8780800b 0x54280804d000a))))) (q (q (q (q (w 0x140437e804c800b 0x142002c015000a 0xc423183ef0702 0x1441b834d1072) (w 0x258438787210dbe 0x1bfc38b89a90e1a 0x5e00985d30e2a 0xfc07f80890e25)) (q (w 0x20fc4168017047e 0x108c002883705ae 0x5e01a8013002a 0x25401a8477047d) (w 0x1a8400a883f0f02 0x20c401a801700ee 0x21643314017802a 0x19c401c88d30cb6))) (q (q (w 0x7d41a6870d0b06 0x20e416b882d0ba6 0x4c2458015106e 0x3d2002c0050062) (w 0x3fc00a882d14d6 0x5c002804d007e 0x5402540058026 0x3140d58368804f)) (q (w 0x9c026801501ea 0x1dc1b980170d42 0x160828035000a 0x1bf200bc1a10141) (w 0x4c0858005002a 0x4e06d8005800a 0x53c01f81190db1 0xd400280150a2e)))) (q (q (q (w 0x1423e882e800b 0x1600a80130f02 0x26a438688e1077d 0x1402440138e2e) (w 0x1dc448b800c802b 0x7c41da8b51003e 0x139426381f90396 0x9e00281c90b9e)) (q (w 0x22ac33480170271 0x23842bc82110346 0x1bfc38b86d30e1a 0x59200bc3ef0e2a) (w 0x5c2e940358472 0xe607c833e802f 0xfe002817f0ecd 0x5b2020c50309f1))) (q (q (w 0xcd45ac818f07ee 0x245c3a1404b800a 0xed45a8801f08f6 0x139426381f903e2) (w 0x5644988074809b 0xc240b8834504b2 0x1d4407b818508c6 0x8c30f807905b6)) (q (w 0x122c33084770d46 0x17842fa80310996 0x12452087530ee6 0x8c427d4023800a) (w 0x140e484c703f2 0x5e018801680a3 0xe5413c80d70de5 0x105c055828f067e)))))) (q (q (q (q (q (w 0x8e41414057800a 0xac4117847b16ce 0x1f4034c00502ba 0x1da402b85df00d7) (w 0x9c0fb876d002e 0x1dbc20b875f0ec6 0x140e4850d0ea2 0x140e4804c802f)) (q (w 0x174c0a0870c809b 0x1da4025876300af 0x1343b6856108ee 0x14343a880170ece) (w 0x1400a87730392 0x1b60258762802f 0xdec00d8b550629 0x26a4235871d0936))) (q (q (w 0x1c5c3a98a9f0e26 0x174c05182ed0286 0x1b430d804b069a 0x15843a882b70ed2) (w 0x1343b3850d0eda 0x1dcc3ba80470392 0x13a400b80150ede 0x5e00280310846)) (q (w 0x2fc1c880c70c5d 0x12e13c82ba8037 0x2e4a026c0050a19 0x13c1c4406d817e) (w 0x1401c404f8762 0x12c41db81448073 0x1ce16d82e50f6e 0x7a025c0050095)))) (q (q (q (w 0x6a41da847b122e 0x131c0fc805103e2 0x140e4804b09ca 0xe40358860803f) (w 0x1e5c23b889c80a3 0x12c026841700a2 0x1400b82a50392 0xb6c0c5830280a3)) (q (w 0x7540a5823507c6 0x99c22282eb16ce 0x1a5424e82070f6e 0x22440a0834d049a) (w 0x22c4018842300a2 0x21d408681c90096 0xa9400f88ad06c2 0xa42035c005002e))) (q (q (w 0x1a5405e820b05a2 0x272c10383f3138a 0x28c17687b70e9a 0xd3423b889d0c36) (w 0xbb203ac00510ea 0x227403bc0050c36 0x1d40ce819f0e9a 0x22e402888910212)) (q (w 0x434456879700d6 0x21d40e4801f009a 0x1400b82a506c2 0x14600a875c802f) (w 0x1bc4034406b802e 0xe4013800d106e 0x105c2e9870d11c2 0x724025808b1062))))) (q (q (q (q (w 0x13c2ba4027800a 0x3644ac806f0452 0x724025833516b2 0xabc5b34039800a) (w 0x99c03b805f107e 0x20dc1a688570e82 0x20b423b8833003e 0x1c5c4b089a90072)) (q (w 0x1e0401385d30e1a 0x140e4804b009a 0x121200fc06b002e 0x7e00b801f0072) (w 0x5e00f80171079 0x11ec18082cb000d 0x3400285db0bba 0x72429d804b0d26))) (q (q (w 0x1dea003c005002e 0xeec0f24017800a 0x1243ba401f801a 0x1243b34027800a) (w 0x1c0744039800a 0x8a40204049802a 0x140e481fd044e 0x12615280488083)) (q (w 0x9dc0fe80410069 0x61404b828b00ca 0xd60028b590392 0x10600380490df9) (w 0x3ba024c199063d 0x9fa020c0070082 0xa42025c005059e 0x14ec0028007005a)))) (q (q (q (w 0x12aa016c0050392 0x11b2027c007006a 0x1c027802d030a 0xb6020846f000a) (w 0x1e42020c0050309 0x14154404f88ee 0x1a6002828a80bf 0xb42035c0050519)) (q (w 0x14148407d800a 0x21e00280f68103 0x3e2044c00501c9 0x140de4093800a) (w 0x2ae00282768143 0xa0a059c005037d 0x1428140c5800a 0x366002856a81af))) (q (q (w 0x1462014c0050051 0x141f640db800a 0x3ae002872881cb 0x1d3a077c00508f5) (w 0x1416440f5800a 0x33600280cc81ef 0x1dc2051c0050145 0x142cb40f9800a)) (q (w 0x416002818a81fb 0xea083c00502c5 0x141a0403b800a 0x38600280e08217) (w 0x3ca088c00509fd 0x140e440f3800a 0x4660028546822f 0x70a08fc005038d)))))))) (q (q (q (q (q (q (w 0x142ce4121800a 0x236002808c8267 0x73a09cc00504d1 0x1414d413d800a) (w 0x160028096827f 0x4cc5ac88ff003d 0x1941c6401f822e 0x3bc0a9857c812f)) (q (w 0x50e020806a8267 0x516152802d00c5 0x1ada0a3c2a500c5 0x14ec08b8007019a) (w 0x52401a84568293 0xb443d8145113a 0xd41124145800e 0x7e0a2801f000e))) (q (q (w 0x10431f8a9f00c1 0x1bfc46c822505b6 0x7d4386871511c2 0x543b685790ba6) (w 0x7e00f8007129e 0x7c030c0150ee5 0x2a409c401f81a6 0x17d4003801f0153)) (q (w 0x526152801f828a 0x524442803506b1 0x26ca0a5c0d3000e 0x2994107837709be) (w 0x1bac4c383e70696 0x53e39a86ff0e66 0xc09181cd0109 0x54e02080050606)))) (q (q (q (w 0xb9424187b706b2 0x15e42fe8aff05b6 0x22b400388850bc2 0x43a0abc14901a6) (w 0x18ca087c631068a 0x406214810102a2 0x103c02c892500f5 0x2cc0808411084a)) (q (w 0xa7c0eb810f03fe 0x199432b86a50206 0xe4423e80c30c72 0x1ee486872108f2) (w 0x8cc22682ff027d 0x12c417d812302a6 0x1704077800501a6 0x2ce08b804100d2))) (q (q (w 0x2cc3db82e500f5 0x1e5c020806904d6 0x1bac37f81d908fa 0x53c33f8467130e) (w 0x1cc439987350e6e 0x4342f081570e72 0x22c445688750af2 0x13a40a58149110a)) (q (w 0x34c08b8031000e 0x1c054801f028a 0x21ca00fc1450bea 0x543b2407b87ce) (w 0x2212059c0070153 0x284445640c39422 0x1adc2d981328203 0x219c4428b590267))))) (q (q (q (q (w 0x4ca09fc117000e 0x2242099cb59022e 0xa9444840ed81da 0x84059403f807e) (w 0x2d2059c03f00c2 0x21d401a814988fa 0x1c05982a5027e 0x33430e83108167)) (q (w 0x14ec099c133019b 0x1c08b80b3027f 0x21fa059c01f028a 0x15e086888500ae) (w 0x11e4352868100bd 0x76c018824d0926 0x22c445685e1081a 0xdcc09c80570042))) (q (q (w 0x7c01f80070166 0x754116405f828a 0x1d6413380b5000a 0x17c084820708fa) (w 0x22b41a681410d2a 0x4e408680570042 0xdcc00f8007007e 0x160a281170166)) (q (w 0x45c002853b0199 0x1c0a280b306e6 0x7e0688884800b 0x227a01fc0991139) (w 0x9a02bc00f0042 0xd62013c00f054a 0x9c45c805f80a6 0x1400f802d007e)))) (q (q (q (w 0x14c0a44027800e 0x10d402b889d1172 0xb4003801f004e 0x4cc0a24005800a) (w 0x1c08b80050a76 0x183c2c58280800b 0x2da013c6270c22 0x134a01fc4b705e6)) (q (w 0x1c002882f006a 0xb8424f810e806b 0x236457f846704ea 0x1c41780310bc2) (w 0x15e400287211072 0x23843878139106e 0x174c38a86ff0e1a 0x15e0028007090a))) (q (q (w 0x4c03d81250a1d 0x119c2bc87050a7e 0x4e441b8aff08f2 0x258447086ff00ae) (w 0x12142e9870d0e2a 0x20f40458035105a 0x20bc018811701a6 0xb40028839000e)) (q (w 0x45c09f4013886a 0x4c22f883d1066 0x16002802d000e 0x1e04480930019) (w 0x299a009c0410571 0x1d4c24882e512ae 0x2ac0b282390026 0x104028812100d6)))))) (q (q (q (q (q (w 0x1400a8087009a 0x7340908b66805b 0x15e08f8080806b 0xb415b407b801a) (w 0x15a016c0150eca 0x1ea02bc00d0126 0x3943c0407b81c2 0x14ca044c477054a)) (q (w 0x2240084093855a 0x21c0a14011805a 0x15e07c8056805b 0x11bc00a8011049d) (w 0x20cc00a80830023 0xa9401c40118022 0x4600888310022 0x1b5423780e51109))) (q (q (w 0x460088891113a 0x219a041c0051069 0x212044c46f01ca 0x123c091893f0432) (w 0x1eac16f84630906 0x69407d83cd08e6 0x1d9444080030092 0x21f42b385e1002a)) (q (w 0xc441782d3000a 0xc5c1f780e508de 0x10407a807b0112 0x4409485d1014e) (w 0x11dc3c74003800a 0x48c18c4049800a 0x21600383430726 0x17244a48a9910b6)))) (q (q (q (w 0x12427084170bea 0x1484027800505b2 0x4409480a7155e 0xe00184ab0006) (w 0x2a6442d808505b1 0x17242fa84171292 0xb744194049800a 0x2bfc46c81b515be)) (q (w 0x18143d284f1022a 0xc9c23386fb0e62 0xc8c024887b0222 0x13842b385790bc2) (w 0x226444b886b0a4e 0x29c0018895109a 0xe00280110252 0x1e2a024c9c11249))) (q (q (w 0x12fc23b85b5002e 0x13e237887910d2 0x1e2c36f86290099 0xfbc2cc84770df6) (w 0x159c2378879009e 0x222c44485230af2 0x442e8800301da 0x2ba40164003800a)) (q (w 0x4840404011810e 0x13e02080e10026 0x24fc17486af0429 0x2b142318ac708e6) (w 0x234c47082430aae 0x2e8c53381f50e42 0x2e4297870f0e1a 0x159c2f0848b13da))))) (w 0x42c83d000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,15033426006),(2,229),(3,14295408774),(4,8301994210401518330004),(5,123709488275657),(6,9798992004),(7,17114497145),(8,1745053),(9,96768567271581),(10,153),(11,14295908509),(12,3800484190580992712726),(13,2150158270771006118225883240243206),(15,136353669955668),(16,123703179010133),(17,63478101339546516217257317486003937304),(18,14295474329),(19,9445881518899704086700),(20,8412674679794329682077),(21,136904298897608),(22,14295646365),(23,139649050722388),(24,67),(26,11611193480),(28,14362001432),(29,137451504132253),(30,99135754459967082723344391),(31,140204444491935),(32,1548445),(33,8560329705424642711685),(35,17114521721),(36,13171443683126604406801),(37,12550701213),(38,14295531677),(39,96767694839942),(40,442392),(41,17114603677),(43,14295728262),(44,14647043593583743614985),(46,1523889),(47,1148554259521798229),(48,16643981336),(49,15033171992),(50,13490004103),(51,2089209),(52,12617924772),(53,12617924756),(54,17614096554156082120506435504072343556),(55,13490077833),(56,140203706294431),(57,41210733380679236764733111220908318775),(58,2843682606154666528436500744140298542511235094),(59,17114603665),(60,1720444882952609847),(61,103364630298758),(62,1548461),(63,76775608134141813516976264),(64,12617810068),(65,819254),(66,74958086744018625575174169),(67,14295474325),(69,69277353426998),(70,17114063005),(73,38387859362267404746375197),(74,17114603721),(75,1044949476249747591),(77,38387490427377133992493100),(78,963886876610789401),(79,12101532534548367286279),(80,160531650748420),(81,2097311),(82,136902620463176),(83,2040039),(84,14227767320),(85,1532083),(86,1013420422849003574),(87,2576128494085140615847362341224492),(88,999903581552402574),(90,9150598488138068492316),(92,25233924197),(93,139654687866904),(96,1040455223410761864),(97,1013428127886409812),(98,1548462),(100,111234309981779505667915821),(101,108202919607636519708975187),(103,140752589496479),(106,16712016073),(107,15235252388),(108,118208171581587),(109,1745043),(110,1720444884026368059),(111,1040455223410761887),(113,15237582622516214161430),(114,14430150813),(115,3991983132392807325053002493891056829720879148),(116,116558433886232),(117,16577429652),(118,117655798071382),(119,16577429668),(120,1265571975679246416),(121,103364630290565),(123,3910984495092619116572),(124,14295728275),(125,38387896264764402701041726),(126,14161313940),(128,1035951623782727782),(130,9482563306523722915976),(131,117109062533254),(133,1745029),(135,4237642503637884281561097025362400874445881390),(136,229254953082953),(137,12617996332615961337863),(138,115465993148859566548385839),(140,15235252372),(141,8301989679861305368600),(142,13135225821245691904068),(144,1417381),(147,86441664369588557469425686),(150,1855542427017584676),(151,16711950390),(152,124826276816636176448929847),(155,4685968444562810036279),(158,15301640216),(163,123153423269943),(166,1022563257273840241868556894227),(175,572013783363952671),(185,9445881518899099844796),(192,1071984270166794375),(196,38085258954455229361668140),(200,67102393526066486445260932),(202,4685968447862620012592),(209,1720444884026351671),(210,38387896246749454301323311),(214,4686022490508392906822),(216,140746012024933),(224,76775866388575340004229286),(232,11879637157),(238,1324114368627269638),(240,15503581351),(241,15503515783),(243,15637815461),(246,140202833797279),(247,127555161342116),(253,16710942744),(259,812163626551371781150496833561),(266,15385156571807825543213),(267,12819202207),(271,117658347577367),(272,76775866388575340004491462),(274,116558702772248),(284,1450159),(290,1540278906820091926),(292,4259929638372424429939190039788397352238661676),(297,139654017433791),(307,1450129),(311,140750106124445),(323,85770027933721),(324,68623504908040331697814292930874253321),(331,140749300924575),(342,113945944516667357748805661),(344,122060220211335),(345,1040453574142902404),(347,85772108308504),(358,1040453574142976132),(371,1148555909729329329),(378,136354475212885),(381,17181171869),(393,7221384601927126756510013545693188),(395,126459138875465),(398,5679688767733557450794167292837908),(401,495453140394197069),(408,572013784303591503),(424,12617996332616364138518),(428,136349911810133),(429,12027736550504854511622),(447,2150158270771006118243476835762205),(456,15053020595190753755202),(459,1841999188716781584),(464,195719982784580),(466,15237582618668124790806),(475,9150553421901131186296),(486,38387896264764402701156432),(491,572013784303435838),(493,131406740717775),(510,1724207860542239893189139798081553),(516,1071984270166769830),(540,9372062999814012649592),(546,1116972981668618360),(551,13134568225872584286281),(553,15385071003414905258044),(557,16711950537),(564,1837526928593657922),(586,1540281106178498585),(607,16712122569),(615,117112082432069),(617,10469679158),(629,314473645684251962642765398038),(632,4685959440113609506864),(658,12987079838375883300889),(667,262466865186185472215703978013),(684,125354795368533),(692,1040449725516660871),(696,29961965646353279914391515904291907012083186728964),(713,7933050298088102748294),(727,1896082519909613618),(733,1603338648727093284),(768,14093884489945752133694),(770,15348177515266009800772),(779,227061969969255),(785,12751183921),(791,1842008532686258180),(797,1751958533056086060),(799,12752224401),(805,3547417),(806,3350811),(808,3547423),(812,1117018059967373385),(814,3252519),(815,572013784303386684),(817,14499618272979467206722),(825,1612358492500041798),(833,1040453574143393993),(835,208914457526331),(838,3252551),(845,3481929),(846,572013784303648828),(851,1121520010797047909),(857,3514709),(858,1026943868463816800),(874,136349911810145),(879,3416421),(880,3449189),(881,3481957),(883,4501501006575768666150),(885,3449191),(894,14227873846),(895,3481969),(904,544994933439070225),(912,3416445),(919,38387121406910771925082141),(930,4058770141607484588068),(944,25233924169),(956,14021128834667986165805),(959,117655865049113),(991,1108003719121903763),(1013,12544240880419607224340),(1020,9371972920119111884869),(1025,125352446558233),(1060,1148555360443572383),(1067,12101532526851584630801),(1069,14430150852),(1089,1783483732259881026),(1120,210015244501054),(1121,1720444882952577055),(1129,3383639),(1130,2810185),(1131,1720444883153903647),(1132,210015244574782),(1136,3383679),(1150,3137889),(1162,210015244632158),(1167,210015244632126),(1168,207265324662861),(1169,999917328266420359),(1170,12101532526851450413073),(1183,262470492037476332793191841836),(1192,1603340847884836900),(1195,1026904286045216792),(1200,3383655),(1208,3121509),(1219,3449161),(1236,3514697),(1239,12617964804669790674951),(1242,124826092322162295106363431),(1247,7379382221162167181336),(1250,2109568691251538281200733216997384),(1253,9150485859658302169097),(1254,711652309847171095),(1265,4685959440663499751472),(1269,572004987136565279),(1271,15101313105),(1277,139646433435673),(1288,16711950551),(1290,1878091761571389541),(1301,267426484283635815526437519368),(1307,572013784303271974),(1310,572013784303370278),(1312,1720444882482815007),(1328,123153423269913),(1334,1035945576267300947),(1340,12101532526851450347528),(1349,13208364209916567396390),(1351,27918278760),(1356,14295908485),(1357,2109551359182891937089464029028360),(1359,900803498022150168),(1374,7221384602531700378310817012285462),(1378,208915732930620),(1382,3088741),(1386,1603338648727167012),(1389,9113547359708362563741),(1406,74357129229057800495366290),(1407,210015244574814),(1427,139654017458350),(1436,16712007905),(1442,17114800353),(1446,2576128491667288936085707345477676),(1470,572013784035156041),(1489,13909417055807135875151),(1498,15638257865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x142044c4bf1059 0x1c5447086ff0046 0x4f405c852f0e1a 0x8e00280150ee6) (w 0x8c00882a50da9 0x21404140998006 0xc01180990107 0x35404b80568047)) (q (w 0x1d8c15e834707c6 0x1a7429181ad079a 0x4f40fd856716fa 0x21600285e10916) (w 0x11dc2db802d0f1d 0x22845be886d097e 0xe5a04bc005014e 0x278c1fa8469043a))) (q (q (w 0x1a7429181a5079a 0x122c3c987910133 0x2ce2b380310bc2 0x149205bc3a50259) (w 0x1ecc1f788d711fa 0x17400980b710de 0x48407580ab097e 0x134043802d036e)) (q (w 0x159c23b80b30082 0x21408480a7012e 0x2df40444085802a 0x104043883701d6) (w 0x21423b8781014e 0x3a2011c0030046 0xa944424085802a 0x8c042808308de)))) (q (q (q (w 0x11bc43e40838006 0x26443f4085800a 0x122c018846f1102 0x1bf404285670bc2) (w 0xc0118083014e 0x8c41981470047 0x236421b89b48107 0x238409880e31516)) (q (w 0x15e427085e112c2 0x227405388970a46 0x18c08488950106 0x21600280030046) (w 0x1343c6846b06fd 0x25440648323036e 0x1c7c36e86f9158a 0x226442681a5010a))) (q (q (w 0xc19885670bc2 0x225c291857909c2 0x2254041889d014e 0x8c41980050046) (w 0x629780008107 0x1b7437c80c9015d 0x213409b81a5010a 0x13842f0840d1132)) (q (w 0x29c44b85230af2 0x20c43d8001113a 0x1401188950006 0x4f2000c0231066) (w 0xe0028803000a 0x8e07280250ecd 0x9620b80db15f9 0x105c2588a990599))))) (q (q (q (q (w 0xacc15885928107 0x170401440858d06 0x22600a87528053 0x1dba04bc0150ea1) (w 0x46c0304099802a 0xa401640af802a 0x282014c0050082 0x1ea050c63b0ca6)) (q (w 0x88203dc04101b2 0x2143df84ad0232 0xd7c060804300de 0x17d42e78bb501be) (w 0x39441740438002 0x21615687810222 0x2ce0008a1100c1 0x2de0028a11114d))) (q (q (w 0x42c190807307ad 0x2dc280800b10b6 0x68c07340738002 0x258447086ff0192) (w 0x1c3438a8ba30dbe 0x15e42b385e10e1e 0x1ea060c52309c2 0xb9424187b71246)) (q (w 0x450888d915fe 0x109409b80f680f7 0x1bfc1d080c9158a 0x1cc439a86df0e42) (w 0x22c423e879700f6 0x148c0d284e10af2 0x1cc06185e1016e 0x43a03dc0011422)))) (q (q (q (w 0x1bec39887270346 0x44423386e30c0a 0x1ec43a844f064e 0x148c0d280730186) (w 0x2dc2b385e10af2 0x1ce0008a111162 0x10c061804106b1 0x1ee0008a110016)) (q (w 0xc84398816908a5 0x40c42d88c309d6 0x1edc241819305ca 0x36c0418afd0f2e) (w 0x1784000841701ca 0x173c41e812b0ace 0x32600288750cb2 0x12c41db82190321))) (q (q (w 0x1e43db809b05b6 0x446189151182 0x7405040799162 0x1b9c3118a36803b) (w 0x15e42f082db0526 0xdcc06085d28137 0x26fc15280990a52 0x1b7c37583a10ce6)) (q (w 0x3ec46c87310e66 0x542f082a50136 0x92204dc5290ace 0x2384562846701ba) (w 0x2484390821512c2 0x15e42e9870f0e1a 0x1e02050c4e10a52 0x2b4072882d0126)))))) (q (q (q (q (q (w 0x26c41c80a1105e 0x24e00180310002 0x2c02180410449 0x49a005c0150002) (w 0x15a4328845301fe 0xc8400687390e62 0xb9442d810b1186 0x25c57e80890906)) (q (w 0x8c20b80db0106 0x362e785670002 0x340548111151d 0xa943b6800b0ec6) (w 0xc2978093002a 0x2b402084d28017 0x20dc00a80010086 0x1c3a006c0930016))) (q (q (w 0x344168761010a 0xc4001800b1072 0x77402a803c8017 0x5ec09a87ea801b) (w 0xde4359835b006e 0x13b40aa80590dca 0x16ac2d6827104e6 0x1284081800d053e)) (q (w 0x193436382db00f2 0x1a34020863f01e6 0x1d341c886630cba 0x119c4418797022a) (w 0x1cc4302892508f2 0x19f432786970df6 0x30c088832708fa 0x1ec43a80c90cb2)))) (q (q (q (w 0x22c441e80730202 0x159c09580311422 0x178400580b70166 0x2e00280010996) (w 0x36005877f0071 0x3444886a701d9 0x14000800b1116 0x2c2bf86008017)) (q (w 0x21c0048028801b 0xab452087530ea2 0x26402880a9002a 0xc400580010042) (w 0x1cba004c70d11c2 0x174a010c00b02d6 0x443c040098012 0xc415285d3055a))) (q (q (w 0x14bc00480030a5e 0xa9404c40098006 0x27405740239072 0x426580230012) (w 0x262e8800b086a 0x78c1b1807f0301 0x8e03285f5176a 0xaf42dd89711589)) (q (w 0x176c03581b70a42 0x16d42e080fd0642 0x5e04380170866 0x15e4278801d0e89) (w 0x3ec1d48536803b 0x7412c830305b6 0xc415e82c1058e 0x2c19885671162))))) (q (q (q (q (w 0x17844538523034a 0x760028009107a 0xa644b080cb0b5d 0x1a7451e871f0e4a) (w 0x74014cac50cbe 0x2c2bc852309c2 0x24453883d0bc2 0x15dc078401d800a)) (q (w 0x147c3a683f3063a 0x11422280bd10ea 0x20406b80ef00de 0x78c0048121006a) (w 0x21d44e58a9a806f 0x78c2048181068e 0x17ea01cc0090e9a 0x1b7c4708ad5169a))) (q (q (w 0x166c17186fb0df2 0x79c01c8577032a 0x1ac03480bd036e 0x1743a680ab033a) (w 0x85c181825904ce 0x42445885e1006e 0x2445385670016 0x8c43a4039800a)) (q (w 0x1edc01c8531007b 0xb04163805701f2 0x18401882bd0042 0x7445688a7107a) (w 0x1400480110f2e 0xc0c01b82168043 0x443cb805701f2 0x41c0f740378012)))) (q (q (q (w 0x1b2003c007176a 0xc7404f83250656 0x1c43a89cb14f2 0x95c048808f0e9a) (w 0x230400685770926 0x229c458800b123e 0x3600281e10012 0x17ec2cc848313dd)) (q (w 0x404882570aee 0x2445385670bc2 0x7840034039800a 0x23c063831c800f) (w 0x15dc2fc82570626 0x2443a88a71162 0x1112021c0050016 0x1d34082808f0162))) (q (q (w 0x166424183e307e6 0x1c43a80430bf6 0xbbc14b800d0072 0xdc062807d03c2) (w 0x1e5c45385670bc2 0x3600280090022 0x3141f9803d00ad 0x99c11c85a10e9a)) (q (w 0x229c2b3800d04b2 0x1a006c0050012 0x8c02b80c50602 0x342988875019e) (w 0x1b8437f8a410f6e 0x192c46988e1130e 0x1cac38f87250e4e 0x744568021158a))))))) (q (q (q (q (q (q (w 0xc400080110f2e 0x20f40308109114e 0x1e00280090016 0x86416d80f70cbd) (w 0x3602080130606 0x1743a281b70095 0x69409b800d04b2 0x17842bc852309c2)) (q (w 0x2c9c1ed400d8ace 0xd4022851f04a6 0x4840f180d701de 0x4c0278303040a) (w 0x4e02080010bea 0x16e40f381d10381 0xbfc01d8adb0096 0x22b4009823900ba))) (q (q (w 0x2d4020826f001a 0x2214206843908fa 0x22c441e88a7000e 0x2c21a80010bea) (w 0x7ea003c0050012 0x14000813d0d4e 0x1784014800a8013 0x3627085230af2)) (q (w 0x21b40af80a30f61 0x1b72009c0050016 0x79c4a883050c2e 0x3415e80ef036e) (w 0x2ce42ec80130ace 0x1c000845b0c3a 0x2c0c9872e801b 0x7405187b2803b)))) (q (q (q (w 0x228400b861d0f22 0x1c0538009001a 0x409780050002 0x6c40094009800e) (w 0x1e4417d87b2801b 0x3443f847d13d6 0x2c000845b0c3a 0x1a9c41b400b814e)) (q (w 0x29c004800b106a 0x60028001000e 0x43b380470ee9 0x1dd44fd88b8800f) (w 0x1a004c001002a 0x400a808b054a 0x6dc2468abc800f 0x1b7c4698089139a))) (q (q (w 0x1c3c386808d009a 0x255c05c8567056e 0x1400a813d00a2 0x6dc26785ba8017) (w 0xb402680870b82 0x1b7c143800d8a5e 0x2c00180b90e1e 0x400f8009000e)) (q (w 0x2c00886d48017 0x18a005c001003e 0x2b34006401194c2 0x14c44a86b50ba6) (w 0x42006c0050012 0x2543b140118016 0x20b2009c2a5002a 0x240088013012a))))) (q (q (q (q (w 0x4e16086868023 0x4c49f849b06a1 0x1c42358089139a 0x16643bc825b0aee) (w 0x1cec54f871108fe 0x1443b4809700ee 0x541b980310132 0x234c38787210dbe)) (q (w 0x159c38a86ff0e1a 0x1c29a85d30006 0xc2c1738172802b 0x12dc17980711092) (w 0xd341a48188802f 0x215c2cc877904b6 0x1dc3a083f30e22 0xa943c088330026))) (q (q (w 0x1bfc0018567002a 0x1c5436f87211352 0x1c2e9870f0e2e 0x240088535001a) (w 0xe000800b003e 0x2274004809510e9 0x92003c0030016 0x3625785cd03da)) (q (w 0x81c34b8a1500e9 0x6744538567069a 0x143a6865906e6 0x91400d813a8023) (w 0x16a432588d3135e 0x2494276869f0d2a 0x4e084805b033a 0x15c413984150299)))) (q (q (q (w 0x191432483490d36 0x229c458831d138a 0x1d3402d8373033a 0x9a00ac0050212) (w 0x44c02b848300fa 0x1a5431788d30066 0x6e2e585710722 0xd2418988d5040d)) (q (w 0x5405f801b0936 0x22c423580130656 0xfcc32c83730ace 0x42400888ad00b6) (w 0x11fc36f800900c2 0x4e002874d114e 0x227430d80170f6d 0xd2400d40158012))) (q (q (w 0x125405f80c7064a 0x1ae409d892510ae 0x5400986470d2e 0x42400888ad0b96) (w 0xfcc02d800d1122 0x1e5c0ce80070cb2 0x186c03b80530e9a 0x18441e889d0256)) (q (w 0x2c00188b1114e 0x1400f80090062 0x3c17a40038002 0x17c00180090846) (w 0x240018423001e 0x13423b87988007 0x11bc0008887005e 0xc0338001113e)))))) (q (q (q (w 0x1c22d80a4800f 0x2ea004c0010006 0x40018007168a 0x116c01588868017) (w 0x2d140008003000e 0x1b72006c003000e 0x47451581090512 0x159c270834d0032)) (q (w 0x22a445788930ff2 0x34005845b10c6 0x2418b80071422 0x40028003014e) (w 0x14c2ac800c8003 0x3e0028001000e 0x641d080490e8d 0x87c03b80a7062e))) (q (q (w 0xc0038a11007e 0x3c193800b0002 0x16002800d0012 0x1d243d983fd0f21) (w 0x3c193800514da 0x1dc01f8053043e 0x2c00684230002 0x29c0038a110012)) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  intro h20 h28 h44 h46 h56 h58 h59 h62 h64 h80 h91 h96 h108 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4025 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1057 21),(R Z2058 u120 120),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z288,Z4118,Z288,Z288⟩,(R u28 Z1299 28),(R u46 Z2351 46),Z3583⟩,⟨Z516,(R u96 Z1647 96),Z2594,Z3830⟩,⟨Z749,Z1856,(R u56 Z2815 56),(R Z3945 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1081 21),Z2112,Z3317⟩,⟨⟨(R Z405 u80 80),Z4141,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u28 Z1397 28),Z2404,Z3661⟩,⟨Z551,Z1712,Z2647,Z3874⟩,⟨Z792,(R u101 Z1898 101),(R (R u56 Z2885 56) u64 64),Z3964⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4079,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1142 21),(R Z2196 u59 59),Z3412⟩,⟨Z462,(R u62 Z1510 62),Z2427,Z3724⟩,⟨(R (R Z613 u80 80) u108 108),Z1760,Z2683,(R Z3902 u91 91)⟩,⟨(R Z906 u20 20),(R u37 Z1961 37),(R u121 Z2944 121),Z3984⟩⟩,⟨⟨⟨Z175,Z4098,Z175,Z175⟩,(R u96 Z1216 96),(R u46 Z2330 46),Z3506⟩,⟨Z491,Z1569,(R u57 Z2490 57),Z3778⟩,⟨(R Z666 u69 69),Z1800,(R u101 (R u85 Z2745 85) 101),Z3927⟩,⟨Z969,Z2009,(R u62 (R u57 Z3106 57) 62),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4029 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),(R Z2063 u120 120),Z3256⟩,⟨⟨Z308,Z4124,Z308,Z308⟩,Z1320,Z2387,Z3620⟩,⟨Z522,(R u96 (R Z1656 u80 80) 96),(R Z2615 u59 59),Z3837⟩,⟨(R Z771 u80 80),Z1867,Z2849,Z3950⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4051 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),(R (R Z2141 u44 44) u58 58),Z3322⟩,⟨⟨(R u65 Z434 65),Z4147,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R u28 (R Z1420 u20 20) 28) u32 32),Z2411,Z3670⟩,⟨(R Z564 u91 91),Z1727,(R u56 Z2652 56),Z3878⟩,⟨(R u21 (R u1 Z842 1) 21),(R u46 (R u37 Z1907 37) 46),(R u57 Z2926 57),Z3969⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1159 85),(R Z2218 u108 108),Z3436⟩,⟨Z472,(R Z1521 u32 32),Z2434,Z3756⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z1770,Z2693,Z3911⟩,⟨Z924,(R u37 Z1972 37),(R u121 Z3028 121),Z3991⟩⟩,⟨⟨⟨Z179,Z4104,Z179,Z179⟩,(R Z1231 u120 120),(R u46 Z2336 46),Z3524⟩,⟨Z497,(R Z1574 u32 32),Z2541,Z3786⟩,⟨(R u46 Z681 46),Z1810,(R u56 Z2765 56),Z3931⟩,⟨Z1018,(R u56 Z2019 56),(R u121 Z3143 121),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),(R u57 Z2074 57),Z3261⟩,⟨⟨Z343,Z4130,Z343,Z343⟩,(R (R Z1340 u92 92) u122 122),Z2392,Z3644⟩,⟨Z531,(R u37 (R u1 Z1666 1) 37),(R Z2620 u59 59),Z3860⟩,⟨(R Z775 u80 80),(R u37 (R Z1888 u5 5) 37),(R Z2855 u120 120),Z3954⟩⟩,⟨⟨⟨Z87,(R Z4055 u91 91),Z87,Z87⟩,(R u85 Z1111 85),(R (R Z2168 u110 110) u122 122),Z3328⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1475 85),Z2415,Z3712⟩,⟨(R u28 Z571 28),Z1749,(R u56 Z2659 56),Z3882⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),(R u121 Z2935 121),Z3973⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,(R u85 Z1169 85),Z2222,Z3467⟩,⟨Z476,(R u96 Z1537 96),(R (R Z2460 u44 44) u64 64),Z3761⟩,⟨Z630,Z1775,(R Z2699 u120 120),Z3918⟩,⟨Z932,(R u101 Z1986 101),Z3052,Z3995⟩⟩,⟨⟨⟨Z184,Z4108,Z184,Z184⟩,(R u57 Z1248 57),(R u46 Z2342 46),Z3551⟩,⟨Z501,(R u96 Z1588 96),(R Z2565 u58 58),Z3820⟩,⟨(R (R Z720 u80 80) u110 110),Z1817,(R u62 Z2770 62),Z3935⟩,⟨Z1031,Z2029,(R u62 (R u46 Z3178 46) 62),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4040,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R u121 Z2096 121),(R u96 Z3297 96)⟩,⟨⟨Z370,Z4135,Z370,Z370⟩,Z1352,Z2399,Z3654⟩,⟨Z542,(R u101 (R u65 Z1692 65) 101),Z2643,Z3864⟩,⟨Z784,(R u101 Z1892 101),(R (R u56 Z2880 56) u64 64),Z3960⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4059 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1131 21),(R (R Z2191 u44 44) u59 59),Z3380⟩,⟨⟨(R u65 Z450 65),Z4166,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1493 85),Z2420,Z3718⟩,⟨(R u28 Z582 28),Z1754,Z2676,Z3886⟩,⟨Z901,(R u101 Z1941 101),(R u121 Z2939 121),Z3980⟩⟩,⟨⟨⟨Z156,Z4092,Z156,Z156⟩,Z1182,(R u101 Z2316 101),Z3496⟩,⟨Z480,(R Z1551 u126 126),(R (R Z2485 u80 80) u110 110),Z3769⟩,⟨Z647,Z1788,(R u37 (R u21 Z2719 21) 37),(R Z3922 u20 20)⟩,⟨Z956,(R u101 Z1997 101),(R (R (R Z3101 u92 92) u108 108) u122 122),Z3999⟩⟩,⟨⟨⟨Z258,Z4114,Z258,Z258⟩,(R u121 Z1271 121),(R u62 (R u46 Z2346 46) 62),Z3564⟩,⟨Z505,(R Z1605 u91 91),(R Z2589 u122 122),Z3826⟩,⟨Z730,(R Z1842 u44 44),(R u56 Z2811 56),Z3941⟩,⟨(R Z1039 u92 92),Z2046,Z3231,(R Z4021 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4026 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2060 u120 120),Z3239⟩,⟨⟨Z290,Z4119,Z290,Z290⟩,(R u28 Z1300 28),Z2382,Z3598⟩,⟨Z518,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2598,Z3832⟩,⟨Z761,Z1863,Z2823,Z3947⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4045,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1085 21),Z2117,Z3318⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,(R u28 Z1398 28),Z2406,Z3663⟩,⟨Z556,Z1723,(R u56 Z2648 56),Z3875⟩,⟨Z795,(R u101 Z1901 101),(R u57 Z2923 57),(R Z3965 u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4080,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),Z2214,Z3427⟩,⟨Z463,(R u62 Z1518 62),Z2428,Z3742⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z1761,Z2687,Z3905⟩,⟨Z920,(R u37 Z1969 37),(R (R u121 Z2945 121) u122 122),(R Z3985 u91 91)⟩⟩,⟨⟨⟨Z176,Z4101,Z176,Z176⟩,(R u96 Z1219 96),(R u62 (R u46 Z2332 46) 62),Z3517⟩,⟨Z492,Z1571,Z2511,Z3780⟩,⟨(R Z669 u69 69),Z1801,(R u101 (R u85 Z2746 85) 101),Z3928⟩,⟨Z972,Z2011,(R u62 (R u57 Z3112 57) 62),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4031 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),Z2064,Z3258⟩,⟨⟨Z331,Z4125,Z331,Z331⟩,(R (R Z1336 u92 92) u122 122),Z2388,Z3632⟩,⟨Z525,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R Z2616 u59 59),Z3854⟩,⟨(R Z772 u80 80),(R Z1868 u108 108),Z2850,Z3951⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4052 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3323⟩,⟨⟨(R u65 Z437 65),Z4149,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1449 21),Z2412,Z3680⟩,⟨Z565,Z1728,(R u56 Z2653 56),Z3879⟩,⟨(R u21 (R u1 Z847 1) 21),(R u46 (R u37 Z1910 37) 46),(R u57 Z2927 57),Z3970⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1166 85),(R Z2219 u108 108),Z3439⟩,⟨Z473,(R u96 Z1527 96),Z2435,Z3758⟩,⟨Z618,Z1771,(R Z2694 u120 120),Z3913⟩,⟨Z925,(R u37 Z1974 37),(R u121 Z3036 121),Z3992⟩⟩,⟨⟨⟨Z181,Z4105,Z181,Z181⟩,Z1235,(R u62 (R u46 Z2339 46) 62),Z3525⟩,⟨Z498,(R u96 Z1582 96),Z2547,Z3787⟩,⟨(R u46 Z687 46),Z1811,(R u56 Z2766 56),Z3932⟩,⟨Z1022,(R u56 Z2023 56),(R u121 Z3144 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),(R u57 Z2076 57),Z3262⟩,⟨⟨Z346,Z4132,Z346,Z346⟩,(R u28 Z1346 28),Z2394,Z3645⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),Z2630,Z3861⟩,⟨Z778,(R u101 Z1889 101),(R Z2856 u120 120),Z3955⟩⟩,⟨⟨⟨Z88,(R Z4056 u91 91),Z88,Z88⟩,(R u85 Z1112 85),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3330⟩,⟨⟨(R u65 Z446 65),Z4157,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1481 85),Z2416,Z3713⟩,⟨(R u28 Z573 28),Z1750,Z2661,Z3883⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1935 101),(R u121 Z2936 121),Z3974⟩⟩,⟨⟨⟨Z148,Z4088,Z148,Z148⟩,(R u85 Z1170 85),(R u46 (R u37 Z2278 37) 46),Z3488⟩,⟨Z477,(R u96 Z1538 96),Z2469,Z3762⟩,⟨(R Z642 u5 5),Z1782,Z2700,Z3919⟩,⟨Z934,(R u101 Z1987 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3996⟩⟩,⟨⟨⟨Z185,Z4109,Z185,Z185⟩,(R u57 Z1251 57),(R u62 (R u46 Z2343 46) 62),Z3559⟩,⟨Z502,(R u96 Z1589 96),(R Z2566 u58 58),Z3823⟩,⟨(R (R Z721 u80 80) u110 110),Z1818,(R u62 Z2771 62),Z3937⟩,⟨Z1034,(R u56 Z2030 56),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R u121 Z2100 121),(R u96 Z3300 96)⟩,⟨⟨(R Z400 u80 80),Z4136,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1353,Z2400,Z3656⟩,⟨Z543,(R u101 (R u65 Z1698 65) 101),Z2644,Z3866⟩,⟨Z786,(R u101 Z1894 101),(R (R u56 Z2881 56) u64 64),Z3961⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4060 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1133 21),(R (R Z2193 u44 44) u59 59),Z3401⟩,⟨Z455,Z1496,Z2424,Z3719⟩,⟨(R Z587 u44 44),Z1755,Z2677,Z3895⟩,⟨Z903,Z1958,(R u121 Z2940 121),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z159,Z4093,Z159,Z159⟩,(R u56 Z1192 56),(R u101 Z2317 101),Z3500⟩,⟨Z486,Z1553,(R (R Z2486 u80 80) u108 108),Z3773⟩,⟨Z648,Z1791,(R u37 (R u21 Z2720 21) 37),Z3923⟩,⟨(R Z957 u20 20),(R u101 Z1998 101),(R (R (R Z3102 u92 92) u108 108) u122 122),Z4000⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4115,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u121 Z1280 121),(R u46 Z2347 46),Z3570⟩,⟨Z506,(R u96 Z1634 96),(R Z2591 u122 122),Z3827⟩,⟨Z745,(R Z1843 u44 44),(R u56 Z2812 56),Z3942⟩,⟨(R Z1040 u92 92),Z2048,(R (R Z3232 u59 59) u64 64),(R Z4022 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4027 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1060 85),(R Z2061 u120 120),Z3240⟩,⟨⟨Z291,Z4121,Z291,Z291⟩,(R u28 Z1302 28),Z2383,Z3611⟩,⟨Z519,(R u96 (R Z1654 u92 92) 96),Z2606,Z3833⟩,⟨Z763,(R Z1865 u108 108),Z2824,Z3948⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4047,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),(R u46 Z2122 46),Z3319⟩,⟨⟨(R u1 Z408 1),Z4143,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u28 Z1404 28),Z2408,Z3665⟩,⟨(R Z559 u91 91),Z1724,Z2649,Z3876⟩,⟨Z830,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),Z2215,Z3432⟩,⟨Z469,(R u62 Z1519 62),Z2430,Z3749⟩,⟨(R (R Z615 u92 92) u108 108),Z1763,Z2688,Z3906⟩,⟨Z922,(R u37 Z1970 37),(R u121 Z3026 121),(R Z3986 u91 91)⟩⟩,⟨⟨⟨Z177,Z4102,Z177,Z177⟩,(R u96 Z1222 96),(R u46 Z2333 46),Z3519⟩,⟨Z495,Z1572,(R u121 Z2516 121),Z3782⟩,⟨(R Z670 u69 69),Z1808,Z2753,Z3929⟩,⟨(R Z988 u91 91),Z2016,(R u57 Z3117 57),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4033 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1065 85),(R u57 Z2067 57),Z3259⟩,⟨⟨Z333,Z4126,Z333,Z333⟩,(R (R Z1337 u92 92) u122 122),Z2389,Z3635⟩,⟨Z528,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R Z2618 u59 59),Z3858⟩,⟨(R Z773 u80 80),(R Z1869 u108 108),Z2852,Z3952⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4053 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3325⟩,⟨⟨(R u65 Z440 65),Z4151,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1458 21),Z2413,Z3707⟩,⟨Z567,Z1734,Z2655,Z3880⟩,⟨(R u21 (R u1 Z849 1) 21),(R u46 (R u37 Z1913 37) 46),(R u57 Z2928 57),Z3971⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1167 85),(R Z2220 u108 108),Z3449⟩,⟨Z474,(R u96 Z1529 96),(R u46 Z2439 46),Z3759⟩,⟨Z619,Z1773,(R Z2696 u120 120),Z3915⟩,⟨Z927,Z1983,(R u121 Z3037 121),Z3993⟩⟩,⟨⟨⟨Z182,Z4106,Z182,Z182⟩,(R u57 Z1239 57),(R u46 Z2340 46),Z3545⟩,⟨Z499,(R u96 Z1583 96),(R Z2562 u58 58),Z3789⟩,⟨(R Z718 u80 80),Z1813,(R u62 (R u56 Z2767 56) 62),Z3933⟩,⟨Z1027,(R u56 Z2025 56),(R Z3155 u126 126),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4038,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1073 85),(R u57 Z2080 57),Z3263⟩,⟨⟨(R Z349 u69 69),Z4133,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u28 Z1347 28),Z2395,Z3652⟩,⟨Z533,(R u37 (R u1 Z1677 1) 37),Z2641,Z3862⟩,⟨Z779,(R u101 Z1890 101),(R u56 Z2872 56),Z3956⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4057 u91 91),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,Z2170,Z3339⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1487 85),Z2417,Z3715⟩,⟨(R u28 Z577 28),Z1752,(R u56 Z2664 56),Z3884⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),(R u121 Z2937 121),Z3976⟩⟩,⟨⟨⟨Z150,Z4089,Z150,Z150⟩,(R u85 Z1171 85),(R u46 (R u37 Z2281 37) 46),Z3491⟩,⟨Z478,(R u96 Z1540 96),(R (R (R Z2483 u80 80) u108 108) u110 110),Z3763⟩,⟨(R Z643 u5 5),Z1785,(R u37 (R u21 Z2710 21) 37),Z3920⟩,⟨Z936,(R u101 Z1995 101),Z3083,Z3997⟩⟩,⟨⟨⟨Z186,Z4111,Z186,Z186⟩,Z1256,(R u46 Z2344 46),Z3560⟩,⟨Z503,Z1595,(R Z2567 u58 58),Z3824⟩,⟨(R (R Z723 u80 80) u110 110),Z1819,(R (R Z2803 u120 120) u126 126),Z3939⟩,⟨(R Z1036 u92 92),(R u56 Z2031 56),Z3211,(R (R Z4018 u20 20) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4042,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),(R u121 Z2102 121),(R u96 Z3309 96)⟩,⟨⟨(R Z403 u80 80),Z4138,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1358,Z2401,Z3658⟩,⟨Z545,(R u101 (R u65 Z1703 65) 101),Z2645,Z3868⟩,⟨Z788,(R u101 Z1895 101),(R (R u56 Z2883 56) u64 64),Z3962⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4062 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1140 21),(R (R Z2194 u44 44) u59 59),Z3408⟩,⟨Z459,Z1500,Z2425,Z3721⟩,⟨Z593,Z1756,Z2681,Z3899⟩,⟨(R Z904 u20 20),(R u37 Z1959 37),(R u121 Z2942 121),(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z172,Z4094,Z172,Z172⟩,(R (R Z1203 u20 20) u32 32),(R u101 Z2320 101),Z3501⟩,⟨Z488,Z1565,(R (R (R Z2487 u80 80) u108 108) u110 110),Z3775⟩,⟨Z651,Z1796,(R u101 (R u85 Z2736 85) 101),(R Z3924 u91 91)⟩,⟨(R Z959 u20 20),(R u101 Z1999 101),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4001⟩⟩,⟨⟨⟨Z284,Z4116,Z284,Z284⟩,Z1288,(R u62 (R u46 Z2348 46) 62),Z3574⟩,⟨Z510,(R u96 Z1636 96),(R Z2592 u122 122),Z3828⟩,⟨Z746,(R Z1844 u44 44),(R u56 Z2813 56),(R Z3943 u20 20)⟩,⟨(R Z1041 u92 92),Z2052,(R (R Z3233 u59 59) u64 64),(R Z4023 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4028 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1061 85),(R Z2062 u120 120),Z3242⟩,⟨⟨(R Z296 u69 69),Z4123,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1313 u58 58),Z2385,Z3613⟩,⟨Z521,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2610,Z3835⟩,⟨Z768,(R Z1866 u108 108),Z2832,Z3949⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4049,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1104 85),(R u46 Z2135 46),Z3321⟩,⟨⟨Z429,Z4145,Z429,Z429⟩,(R u28 Z1410 28),Z2409,Z3668⟩,⟨(R Z562 u91 91),Z1726,Z2650,Z3877⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1906 37),(R u57 Z2925 57),Z3968⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4082,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1157 85),(R Z2217 u108 108),Z3433⟩,⟨Z470,(R u62 Z1520 62),Z2432,Z3752⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z1765,Z2689,Z3908⟩,⟨Z923,(R u37 Z1971 37),(R u121 Z3027 121),Z3990⟩⟩,⟨⟨⟨Z178,Z4103,Z178,Z178⟩,(R u96 Z1225 96),(R u62 (R u46 Z2335 46) 62),Z3521⟩,⟨Z496,Z1573,Z2537,Z3784⟩,⟨Z671,Z1809,(R u62 (R u56 Z2764 56) 62),Z3930⟩,⟨Z1016,(R u56 Z2017 56),(R u57 Z3118 57),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4034 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),(R u57 Z2070 57),Z3260⟩,⟨⟨Z334,Z4128,Z334,Z334⟩,(R (R Z1338 u92 92) u122 122),Z2390,Z3639⟩,⟨Z530,Z1659,(R Z2619 u59 59),Z3859⟩,⟨(R Z774 u80 80),(R Z1870 u108 108),(R Z2853 u120 120),Z3953⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4054 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1110 85),(R (R Z2167 u108 108) u122 122),Z3327⟩,⟨⟨(R u65 Z441 65),Z4153,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1462 21),Z2414,Z3708⟩,⟨Z570,Z1737,(R u56 Z2658 56),Z3881⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3972⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),(R Z2221 u108 108),Z3462⟩,⟨Z475,Z1532,(R u46 Z2450 46),Z3760⟩,⟨Z621,Z1774,(R Z2698 u120 120),Z3917⟩,⟨Z929,(R u101 Z1985 101),(R u121 Z3039 121),Z3994⟩⟩,⟨⟨⟨Z183,Z4107,Z183,Z183⟩,(R u57 Z1245 57),(R u62 (R u46 Z2341 46) 62),Z3546⟩,⟨Z500,(R u96 Z1587 96),(R Z2563 u58 58),Z3791⟩,⟨(R (R Z719 u80 80) u110 110),Z1814,(R u62 (R u56 Z2768 56) 62),Z3934⟩,⟨Z1028,(R u56 Z2028 56),(R u62 (R u46 Z3166 46) 62),Z4015⟩⟩⟩,⟨⟨⟨⟨Z35,Z4039,Z35,Z35⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2093 121),Z3296⟩,⟨⟨(R Z352 u69 69),Z4134,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1349 28),Z2398,Z3653⟩,⟨Z539,(R u37 (R u1 Z1678 1) 37),Z2642,Z3863⟩,⟨Z781,(R u101 Z1891 101),(R u56 Z2875 56),Z3958⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4058 u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1130 21),Z2181,Z3341⟩,⟨⟨(R u65 Z449 65),Z4161,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1490 85),Z2418,Z3716⟩,⟨(R u28 Z579 28),Z1753,Z2675,Z3885⟩,⟨Z883,(R u101 Z1938 101),(R u121 Z2938 121),Z3978⟩⟩,⟨⟨⟨Z154,Z4090,Z154,Z154⟩,Z1180,(R u37 Z2290 37),Z3495⟩,⟨Z479,Z1543,(R (R (R Z2484 u80 80) u108 108) u110 110),Z3764⟩,⟨Z645,Z1787,(R u37 (R u21 Z2716 21) 37),Z3921⟩,⟨Z954,(R u101 Z1996 101),(R (R Z3100 u92 92) u122 122),Z3998⟩⟩,⟨⟨⟨Z187,Z4113,Z187,Z187⟩,(R u121 Z1268 121),(R u62 (R u46 Z2345 46) 62),Z3563⟩,⟨Z504,Z1599,(R Z2588 u122 122),Z3825⟩,⟨Z724,(R Z1839 u44 44),Z2806,Z3940⟩,⟨(R Z1037 u92 92),Z2042,Z3225,(R Z4020 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z61,Z4043,Z61,Z61⟩,(R u21 Z1080 21),(R u121 Z2106 121),(R (R Z3311 u120 120) u126 126)⟩,⟨⟨(R Z404 u80 80),Z4140,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1367 u59 59),Z2402,Z3660⟩,⟨Z547,(R u101 (R u65 Z1704 65) 101),Z2646,Z3873⟩,⟨Z790,(R u101 Z1896 101),(R (R u56 Z2884 56) u64 64),(R Z3963 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4064 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1141 21),(R (R Z2195 u44 44) u59 59),Z3410⟩,⟨Z460,(R u62 Z1507 62),Z2426,Z3722⟩,⟨(R (R Z612 u80 80) u92 92),Z1758,Z2682,(R Z3900 u20 20)⟩,⟨(R Z905 u20 20),(R u37 Z1960 37),(R u121 Z2943 121),Z3983⟩⟩,⟨⟨⟨Z173,Z4097,Z173,Z173⟩,(R u96 Z1213 96),(R Z2325 u110 110),Z3505⟩,⟨Z489,Z1566,Z2488,Z3776⟩,⟨(R Z665 u69 69),Z1799,(R u101 (R u85 Z2742 85) 101),Z3926⟩,⟨Z968,(R u101 Z2000 101),Z3105,Z4002⟩⟩,⟨⟨⟨Z287,Z4117,Z287,Z287⟩,Z1296,(R u62 (R u46 Z2349 46) 62),Z3579⟩,⟨Z512,(R u96 Z1641 96),(R Z2593 u122 122),Z3829⟩,⟨Z747,Z1854,(R u56 Z2814 56),Z3944⟩,⟨(R u21 Z1046 21),Z2055,(R (R Z3234 u59 59) u64 64),(R Z4024 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
