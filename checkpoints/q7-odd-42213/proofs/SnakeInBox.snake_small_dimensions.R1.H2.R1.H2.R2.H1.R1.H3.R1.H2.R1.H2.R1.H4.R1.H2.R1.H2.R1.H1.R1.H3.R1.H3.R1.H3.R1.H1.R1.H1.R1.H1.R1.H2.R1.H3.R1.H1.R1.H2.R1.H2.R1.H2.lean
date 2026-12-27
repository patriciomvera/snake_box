import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2722917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080021539) (lf 57349) (lf 57349)) (lf 15906349229) (lf 132505178579089) (lf 16443547829)) (node (node (lf 92919001391241) (lf 123158724870216) (lf 92919001391241) (lf 92919001391241)) (lf 1458342) (lf 8265118743802991411352) (lf 3408153)) (node (lf 17044108140563) (lf 1728707) (lf 6510338129) (lf 3539287)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 7584194637) (lf 86871082516496))) (node (node (node (lf 4630618117) (lf 1597608) (lf 4630618117) (lf 4630618117)) (lf 12819226767) (lf 14295916691) (lf 8523833403)) (node (node (lf 113809185431687) (lf 139652204838996) (lf 113809185431687) (lf 113809185431687)) (lf 4094124061) (lf 6510256157) (lf 3195179)) (node (lf 119307280490633) (lf 125907571875973) (lf 106993846205060452603936802) (lf 3457381)) (node (lf 125906229502117) (lf 14027432133) (lf 69826572574767) (lf 11275534360))) (node (node (node (lf 1543577607) (lf 117659824472116) (lf 1543577607) (lf 1543577607)) (lf 11879653521) (lf 52232641470487) (lf 141304358756543)) (node (node (lf 12013707411) (lf 15301656676) (lf 12013707411) (lf 12013707411)) (lf 1432179320012783646) (lf 69825498701855) (lf 3178821)) (node (lf 981886983818403986) (lf 98530627489893313900199942) (lf 61029808365639) (lf 3441009)) (node (lf 128104447402121) (lf 7449731087) (lf 132507192074417) (lf 10469269532))) (node (node (node (lf 40133315338245) (lf 15033983072) (lf 40133315338245) (lf 40133315338245)) (lf 3557187621) (lf 136904298930391) (lf 3162371)) (node (node (lf 99516071190675) (lf 17047576702) (lf 99516071190675) (lf 99516071190675)) (lf 17248542909) (lf 123710025162911) (lf 3293515)) (node (lf 86441664369572614550798350) (lf 119310502125765) (lf 1080992018976014504) (lf 3219847)) (node (lf 1925295) (lf 62127843418185) (lf 1666398938913718322) (lf 11275583518)))) (node (node (node (node (lf 548883) (lf 14227767331) (lf 548883) (lf 548883)) (lf 3288719399) (lf 132506252353681) (lf 3080313)) (node (node (lf 7379382255801213173892) (lf 15772221512) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228358203) (lf 778331) (lf 3277083)) (node (lf 47830433718279) (lf 55530505183301) (lf 123710025179345) (lf 3318163)) (node (lf 811043) (lf 1925325) (lf 110016382146554406048989228) (lf 109960827043856))) (node (node (node (lf 9463472261) (lf 15033761888) (lf 9463472261) (lf 9463472261)) (lf 1450033) (lf 1744981) (lf 1007725)) (node (node (lf 927837191354310790) (lf 14362173526) (lf 927837191354310790) (lf 927837191354310790)) (lf 11658617006051033448476) (lf 696349) (lf 3178801)) (node (lf 118757524668552) (lf 7822338331541218279556) (lf 1603340847750594628) (lf 3408231)) (node (lf 1026915284316102788) (lf 13758931085) (lf 110621361578709332567638062) (lf 109961363914776))) (node (node (node (lf 2617434119) (lf 12080472116) (lf 2617434119) (lf 2617434119)) (lf 8855234388183685070992) (lf 1540278906820018198) (lf 1153061708313116862)) (node (node (lf 29138736029715) (lf 136354743648356) (lf 29138736029715) (lf 29138736029715)) (lf 1564847) (lf 69825364418639) (lf 3211591)) (node (lf 103914386186381) (lf 113812943986823) (lf 1612349146650951718) (lf 3539313)) (node (lf 792726454291169416) (lf 16040730831) (lf 9445818464107210014928) (lf 13087506460))) (node (node (node (lf 84122371432583) (lf 1597542) (lf 84122371432583) (lf 84122371432583)) (lf 4094074901) (lf 136903762043033) (lf 3252619)) (node (lf 117110136283283) (lf 140750240579760) (lf 140202699612375) (lf 3178833)) (node (lf 122056462254222) (lf 128106595147913) (lf 893035) (lf 3441021)) (node (lf 3288703013) (lf 62127843385361) (lf 2007219) (lf 109961766567966)))) (node (node (node (node (lf 1597573) (lf 835619) (lf 1597573) (lf 1597573)) (lf 7449468967) (lf 5839167571) (lf 140754200461528)) (node (node (lf 95118293082253) (lf 117661971955796) (lf 95118293082253) (lf 95118293082253)) (lf 12685107355) (lf 16846119067) (lf 3227941)) (node (lf 1253401) (lf 55531042021381) (lf 1153045214564909264) (lf 3473761)) (node (lf 10773132750418740527108) (lf 1794243) (lf 130307497500845) (lf 9664512016))) (node (node (node (lf 10000375941) (lf 1925288) (lf 10000375941) (lf 10000375941)) (lf 11879702697) (lf 1531270608053633044) (lf 208915397443644)) (node (node (lf 97316511015053) (lf 139652339056726) (lf 97316511015053) (lf 97316511015053)) (lf 12685058221) (lf 53332690034775) (lf 3375413)) (node (lf 10404369013426501148690) (lf 1630279) (lf 1603340847750348836) (lf 3342701)) (node (lf 11745435815) (lf 5436465223) (lf 1144045712696787118) (lf 125354526933016))) (node (node (node (lf 11208302727) (lf 139650057355316) (lf 11208302727) (lf 11208302727)) (lf 11289668610479358230546) (lf 118761685926086) (lf 17249067257)) (node (node (lf 46731190542357) (lf 16107044966) (lf 46731190542357) (lf 46731190542357)) (lf 17114325167) (lf 105784551419033653416149022) (lf 3424585)) (node (lf 103364630364300) (lf 963883583311200390) (lf 136904835899593) (lf 3375481)) (node (lf 1044931881915941000) (lf 13893165199) (lf 9445818464106941382832) (lf 123155772080156))) (node (node (node (lf 110511187370119) (lf 16107044931) (lf 110511187370119) (lf 110511187370119)) (lf 846776247694688404) (lf 136903762026697) (lf 3350935)) (node (lf 99516071190661) (lf 17181409456) (lf 122609976598687) (lf 3473749)) (node (lf 18144022470681) (lf 128107668906121) (lf 1941739) (lf 3383707)) (node (lf 7315365933) (lf 114912858284177) (lf 1859795) (lf 125354929586206)))) (node (node (node (node (lf 106662426886276) (lf 16643981347) (lf 106662426886276) (lf 106662426886276)) (lf 16040468655) (lf 5839151123) (lf 1040507)) (node (node (lf 774704907479523460) (lf 14227955796) (lf 774704907479523460) (lf 774704907479523460)) (lf 16845856923) (lf 745557) (lf 3227943)) (node (lf 2214797333) (lf 125907840344261) (lf 1153045214564909264) (lf 3309923)) (node (lf 125905692598437) (lf 5436448837) (lf 69826572574823) (lf 139647641436176))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 132503030833321) (lf 9002984002601856041108) (lf 1720444884831944766)) (node (node (lf 936845489248256136) (lf 15772418144) (lf 936845489248256136) (lf 936845489248256136)) (lf 851282596235411612) (lf 69825498701911) (lf 3277119)) (node (lf 120407060603027) (lf 47833655336967) (lf 8707908163813707907236) (lf 3309935)) (node (lf 97318121824421) (lf 6375989319) (lf 1657386792662171728) (lf 131951596797976))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (lf 1532083) (lf 119311441764553) (lf 17249018097)) (node (node (lf 46732801187861) (lf 16108052592) (lf 46732801187861) (lf 46732801187861)) (lf 17114325167) (lf 140202833862875) (lf 3162443)) (node (lf 34636831121431) (lf 1477224663142154308) (lf 136905372803241) (lf 3473785)) (node (lf 1433773) (lf 53331750412361) (lf 1007667) (lf 15771861020))) (node (node (node (lf 110510650499205) (lf 17046683715) (lf 110510650499205) (lf 110510650499205)) (lf 1098981675319459988) (lf 123709622395033) (lf 3227913)) (node (lf 117108525670533) (lf 680003) (lf 8265145767599913156766) (lf 3408215)) (node (lf 53328528793617) (lf 8560262138234951729288) (lf 1941613) (lf 3506559)) (node (lf 12684992677) (lf 132505178579145) (lf 16712114405) (lf 131951999451166))))) (node (node (node (node (node (lf 155653) (lf 548899) (lf 155653) (lf 155653)) (lf 15906218125) (lf 132506252353737) (lf 16443416757)) (node (node (lf 110511187435657) (lf 125357748158536) (lf 110511187435657) (lf 110511187435657)) (lf 1556646) (lf 9150562459341049888920) (lf 3424537)) (node (lf 47830433718291) (lf 1859779) (lf 6510338081) (lf 3178845)) (node (lf 303139) (lf 1695949) (lf 7584194605) (lf 11275468816))) (node (node (node (lf 2483200005) (lf 13423149128) (lf 2483200005) (lf 2483200005)) (lf 16040583343) (lf 14698602707) (lf 17114816731)) (node (node (lf 96217938927759) (lf 123159664394326) (lf 96217938927759) (lf 96217938927759)) (lf 4094074925) (lf 794701) (lf 3244331)) (node (lf 10268868744) (lf 125908377247941) (lf 128658163130562) (lf 3506533)) (node (lf 125905692565637) (lf 15906513101) (lf 69826438291535) (lf 98966247473176))) (node (node (node (lf 2617319431) (lf 123157382692916) (lf 2617319431) (lf 2617319431)) (lf 16174686377) (lf 52232641372183) (lf 1153061709118554334)) (node (node (lf 14161191059) (lf 15301697636) (lf 14161191059) (lf 14161191059)) (lf 1564859) (lf 69825364451415) (lf 3227973)) (node (lf 981886983952621714) (lf 98531217785703672605851654) (lf 1612349146651181126) (lf 3457393)) (node (lf 97318121808009) (lf 100949364644900102929432590) (lf 141303419363537) (lf 11275567132))) (node (node (node (lf 40133852209157) (lf 15301640259) (lf 40133852209157) (lf 40133852209157)) (lf 33538661834789) (lf 123709622509721) (lf 3187075)) (node (node (lf 117108257235091) (lf 136355548954736) (lf 117108257235091) (lf 117108257235091)) (lf 17248542897) (lf 140202833862863) (lf 3342667)) (node (lf 86441664369572614550765582) (lf 110514274869385) (lf 1117024664621220008) (lf 3375485)) (node (lf 1925307) (lf 62128917192781) (lf 2056437) (lf 98966650126366)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362001443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228259887) (lf 8855446076609906966728) (lf 141303956185305)) (node (node (lf 7379454313395251101828) (lf 131954818023496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228341811) (lf 745555) (lf 3375389)) (node (lf 47830836371475) (lf 55531042054213) (lf 141302345490649) (lf 3375457)) (node (lf 1351717) (lf 1695939) (lf 132507057823949) (lf 116557896908816))) (node (node (node (lf 10000343173) (lf 15302197348) (lf 10000343173) (lf 10000343173)) (lf 62125695688721) (lf 5704933445) (lf 8255283261)) (node (node (lf 1187857) (lf 15772336214) (lf 1187857) (lf 1187857)) (lf 12685107381) (lf 630813) (lf 3211569)) (node (lf 14496768136) (lf 8412634141899923931268) (lf 1603340847750594596) (lf 3424615)) (node (lf 1026919682631049348) (lf 15906480269) (lf 110621361574202983892762670) (lf 116558433779736))) (node (node (node (lf 4764917767) (lf 15772057652) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 1540282755446259734) (lf 1148555359906676926)) (node (node (lf 46730922074131) (lf 139653278580836) (lf 46730922074131) (lf 46730922074131)) (lf 1564831) (lf 52232641437727) (lf 3227975)) (node (lf 103914386137229) (lf 118210990497927) (lf 13208364209366475784230) (lf 3359091)) (node (lf 1044931881915957412) (lf 14027448463) (lf 9445818464107210014896) (lf 109961632350236))) (node (node (node (lf 92918464454791) (lf 1925187) (lf 92918464454791) (lf 92918464454791)) (lf 3557072917) (lf 123709622493385) (lf 3260675)) (node (lf 86321931657349) (lf 17181425852) (lf 122610245099679) (lf 3277139)) (node (lf 122058542669978) (lf 119310502109321) (lf 909419) (lf 3473789)) (node (lf 4094042157) (lf 62128917192721) (lf 2056419) (lf 116558836432926)))) (node (node (node (node (lf 1204359) (lf 876579) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 6107603027) (lf 136905574121688)) (node (node (lf 112710479126669) (lf 123159530176596) (lf 112710479126669) (lf 112710479126669)) (lf 12819325083) (lf 1126021967331868826) (lf 3309861)) (node (lf 18143619768329) (lf 97926090784102505085681668) (lf 123709958062288) (lf 3490145)) (node (lf 10773348923200854310916) (lf 1925339) (lf 1080994218401956012) (lf 15771762704))) (node (node (node (lf 11074117765) (lf 16107503728) (lf 11074117765) (lf 11074117765)) (lf 11879702673) (lf 1098997070630109380) (lf 2089087)) (node (node (lf 792713258540826760) (lf 125359358771296) (lf 792713258540826760) (lf 792713258540826760)) (lf 12685058205) (lf 69825498701915) (lf 3391797)) (node (lf 87421711769747) (lf 47834058006599) (lf 130307497681093) (lf 3211631)) (node (lf 11342766215) (lf 6376005711) (lf 1974385) (lf 10201382936))) (node (node (node (lf 13355786375) (lf 13422362691) (lf 13355786375) (lf 13355786375)) (lf 1482931) (lf 122060287959238) (lf 17249067249)) (node (node (lf 29138736029701) (lf 16643981414) (lf 29138736029701) (lf 29138736029701)) (lf 17114325151) (lf 105785658228184424664121374) (lf 3457353)) (node (lf 846763051944411276) (lf 1646665) (lf 136904835899561) (lf 3408249)) (node (lf 385059) (lf 16040845519) (lf 9445818463007429755056) (lf 125354795368476))) (node (node (node (lf 110512261111943) (lf 16107724912) (lf 110512261111943) (lf 110512261111943)) (lf 1098981675319574692) (lf 119311307448473) (lf 3514795)) (node (lf 117108257235077) (lf 1597507) (lf 140202699579551) (lf 3490133)) (node (lf 53328528793629) (lf 8560262142083443769540) (lf 1958123) (lf 3408255)) (node (lf 11879686309) (lf 132506252353743) (lf 1859763) (lf 10604036126)))) (node (node (node (node (lf 1089541) (lf 17046683683) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 102157552558725185994768402) (lf 1007707)) (node (node (lf 918828891648401540) (lf 15772319828) (lf 918828891648401540) (lf 918828891648401540)) (lf 9224227824150620029082) (lf 745501) (lf 3309863)) (node (lf 1677893641) (lf 112713432342661) (lf 140752589619408) (lf 3375461)) (node (lf 99517145063557) (lf 663629) (lf 62129856897103) (lf 85772107743256))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 11879686289) (lf 1098995421161226388) (lf 1720444884026638398)) (node (node (lf 936845489248239752) (lf 131956428636256) (lf 936845489248239752) (lf 936845489248239752)) (lf 1564735) (lf 53332690001951) (lf 3309887)) (node (lf 102815008776339) (lf 56629748359175) (lf 9003056068993060733092) (lf 3342703)) (node (lf 92919941079177) (lf 7449731143) (lf 1657386792662171696) (lf 136349643374616))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 1466515) (lf 136903762043093) (lf 17249018081)) (node (node (lf 46732801122309) (lf 16643981419) (lf 46732801122309) (lf 46732801122309)) (lf 17114325151) (lf 123710025195679) (lf 3195211)) (node (lf 52231030448159) (lf 1477220814650114056) (lf 132506789159081) (lf 3506553)) (node (lf 1532077) (lf 62127843434569) (lf 811091) (lf 131951865233436))) (node (node (node (lf 92919001325701) (lf 17047249022) (lf 92919001325701) (lf 92919001325701)) (lf 12819259559) (lf 136904298930329) (lf 3227925)) (node (lf 117110136348821) (lf 811075) (lf 9371954918371161129118) (lf 3424599)) (node (lf 18143888220177) (lf 8560262142083443769480) (lf 7584194661) (lf 3539327)) (node (lf 11611185293) (lf 114912724066449) (lf 16712114389) (lf 136350046027806))))) (node (node (node (node (node (lf 155655) (lf 1597475) (lf 155655) (lf 155655)) (lf 8707709976289488437388) (lf 123709085524113) (lf 1117027413064843444)) (node (node (lf 110512261177481) (lf 13422608456) (lf 110512261177481) (lf 110512261177481)) (lf 12752142502) (lf 9150593986187843141784) (lf 3473689)) (node (lf 17044108140551) (lf 1613893) (lf 6510223393) (lf 3342685)) (node (lf 319523) (lf 1679555) (lf 7315693645) (lf 98965710602256))) (node (node (node (lf 4630683653) (lf 14228455508) (lf 4630683653) (lf 4630683653)) (lf 16040452239) (lf 14430134419) (lf 17114816699)) (node (node (lf 113810124972175) (lf 125358687682646) (lf 113810124972175) (lf 113810124972175)) (lf 4094074909) (lf 794653) (lf 3309867)) (node (lf 118757524668552) (lf 117111747289221) (lf 1876069) (lf 3539301)) (node (lf 125906229436549) (lf 14027432077) (lf 69826438291503) (lf 10201096216))) (node (node (node (lf 4764803079) (lf 125356405981236) (lf 4764803079) (lf 4764803079)) (lf 132503030800529) (lf 1540282755446358086) (lf 1153061709118554302)) (node (node (lf 945853788618653843) (lf 15772450916) (lf 945853788618653843) (lf 945853788618653843)) (lf 12819325087) (lf 52232909938719) (lf 3293509)) (node (lf 1286173) (lf 98531217821735768159698950) (lf 1612349146651181094) (lf 3482023)) (node (lf 128104984289445) (lf 14027448519) (lf 132507057660081) (lf 98966515908636))) (node (node (node (lf 40133852274697) (lf 15302418532) (lf 40133852274697) (lf 40133852274697)) (lf 29140480991253) (lf 136903762043081) (lf 3195139)) (node (node (lf 99516339626131) (lf 139654083887216) (lf 99516339626131) (lf 99516339626131)) (lf 17248526513) (lf 123710025097375) (lf 3359055)) (node (lf 122606218076303) (lf 128107668906183) (lf 9150666052578913616040) (lf 3391869)) (node (lf 128655344124076) (lf 62128917192777) (lf 2007267) (lf 10603749406)))) (node (node (node (node (lf 1106053) (lf 15033172003) (lf 1106053) (lf 1106053)) (lf 7449485359) (lf 8855378520966094717072) (lf 1153058410180968664)) (node (node (lf 7379454317793297612932) (lf 136352864600136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8254906427) (lf 16846151899) (lf 3522847)) (node (lf 47830836371463) (lf 46734143692805) (lf 141302345490641) (lf 3408225)) (node (lf 55528894341157) (lf 1794255) (lf 132507057823917) (lf 117657408552976))) (node (node (node (lf 11074084997) (lf 1376358) (lf 11074084997) (lf 11074084997)) (lf 62125695672337) (lf 5704933397) (lf 1007677)) (node (node (lf 26939175854089) (lf 131955757547606) (lf 26939175854089) (lf 26939175854089)) (lf 12685107357) (lf 12839366270349736509468) (lf 3244337)) (node (lf 118757524668552) (lf 8412670170696942895236) (lf 1603336999258325028) (lf 3457383)) (node (lf 1368103) (lf 1062963875027648652) (lf 140203907735727) (lf 117657945423896))) (node (node (node (lf 4765048839) (lf 131953475846196) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 999917878962176198) (lf 141304358969585)) (node (node (lf 46732801122323) (lf 876646) (lf 46732801122323) (lf 46732801122323)) (lf 2089151) (lf 69825364418591) (lf 3375433)) (node (lf 86321998758028) (lf 118211393151111) (lf 136905372803301) (lf 3391859)) (node (lf 1044928033423917192) (lf 14966972615) (lf 8892402629997261095088) (lf 116558702215196))) (node (node (node (lf 110510650499207) (lf 1597547) (lf 110510650499207) (lf 110510650499207)) (lf 33538661720085) (lf 136904298930389) (lf 3293443)) (node (lf 99516339658901) (lf 140750240579760) (lf 140202699612319) (lf 3375445)) (node (lf 999903581552459918) (lf 128107668971721) (lf 876643) (lf 3539325)) (node (lf 7315267629) (lf 101553901283135817486237712) (lf 2056403) (lf 117658348077086)))) (node (node (node (node (lf 1597575) (lf 1925155) (lf 1597575) (lf 1597575)) (lf 11879702695) (lf 5704933395) (lf 140754200363224)) (node (node (lf 112711552868493) (lf 125358553464916) (lf 112711552868493) (lf 112711552868493)) (lf 16845889723) (lf 6510305365) (lf 3326245)) (node (lf 2214797335) (lf 97926681115943859833552900) (lf 140752589668568) (lf 3514795)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 1067481769849749676) (lf 131951059927056))) (node (node (node (lf 13221601413) (lf 16644374648) (lf 13221601413) (lf 13221601413)) (lf 16174686383) (lf 972894631594852500) (lf 1720444884832075870)) (node (node (lf 936828446616682632) (lf 15033221216) (lf 936828446616682632) (lf 936828446616682632)) (lf 12684992669) (lf 53332690034719) (lf 3522869)) (node (lf 102815008792731) (lf 56630151028807) (lf 9003074085041039229124) (lf 3260783)) (node (lf 11745419399) (lf 7449747535) (lf 62129856946257) (lf 10201423896))) (node (node (node (lf 11208351879) (lf 13423370312) (lf 11208351879) (lf 11208351879)) (lf 12550840499) (lf 122060220809414) (lf 17249067233)) (node (node (lf 46730922074117) (lf 17046683750) (lf 46730922074117) (lf 46730922074117)) (lf 140200551866527) (lf 105785658223678075989245982) (lf 3490121)) (node (lf 103364630315148) (lf 44535120453701) (lf 128108474212521) (lf 3424633)) (node (lf 483363) (lf 16040714383) (lf 1007715) (lf 10469818396))) (node (node (node (lf 84122371432581) (lf 16643981379) (lf 84122371432581) (lf 84122371432581)) (lf 1098981675319574676) (lf 136903762026649) (lf 3547567)) (node (lf 117110136316053) (lf 565315) (lf 140202699514015) (lf 3539285)) (node (lf 18144022437905) (lf 7969930299079227113608) (lf 1925347) (lf 3441023)) (node (lf 12685025453) (lf 123709085573265) (lf 1728691) (lf 10604077086)))) (node (node (node (node (lf 2483101701) (lf 12080971828) (lf 2483101701) (lf 2483101701)) (lf 11745419407) (lf 14430150867) (lf 1007675)) (node (node (lf 87420906365063) (lf 131955623329876) (lf 87420906365063) (lf 87420906365063)) (lf 1548349) (lf 6510256205) (lf 3326247)) (node (lf 2214797321) (lf 125908377215173) (lf 1859683) (lf 3391845)) (node (lf 125906229469349) (lf 630853) (lf 62129856897071) (lf 86871619387416))) (node (node (node (lf 7231862348606289805445) (lf 109963242962996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16174686381) (lf 1098997070629994644) (lf 14093884496544365527102)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 69823216705567) (lf 69825498701903) (lf 3350935)) (node (lf 120407194820755) (lf 56630687948871) (lf 9003074083391570215076) (lf 3375473)) (node (lf 97318121824393) (lf 5302181903) (lf 1657386792661942320) (lf 139648178307096))) (node (node (node (lf 40133852209159) (lf 14362894422) (lf 40133852209159) (lf 40133852209159)) (lf 1482805) (lf 119311441764505) (lf 17248952545)) (node (node (lf 83418980840616371454885892) (lf 16644923512) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 140200551768223) (lf 123710025162959) (lf 3244363)) (node (lf 52231030431767) (lf 1477224663142154248) (lf 136904835670185) (lf 3539321)) (node (lf 1925293) (lf 62128917192783) (lf 811059) (lf 136349911810076))) (node (node (node (lf 110511187370117) (lf 116561655005256) (lf 110511187370117) (lf 110511187370117)) (lf 12752142502) (lf 136903761928345) (lf 3277079)) (node (lf 117110136283269) (lf 1614019) (lf 9371950412022486253726) (lf 3473751)) (node (lf 53328528777241) (lf 8560262142083443753096) (lf 62129722662989) (lf 83572547584016)) (node (lf 15906218149) (lf 132506252353741) (lf 16712114357) (lf 139648580960286))))) (node (node (node (node (node (lf 548871) (lf 13422362659) (lf 548871) (lf 548871)) (lf 1433647) (lf 132505178546321) (lf 2039929)) (node (node (lf 110512261243017) (lf 13422649416) (lf 110512261243017) (lf 110512261243017)) (lf 8120606745) (lf 9150593986187708924056) (lf 3522841)) (node (lf 47830836387863) (lf 46734412161093) (lf 1585320401457250336) (lf 3211615)) (node (lf 417827) (lf 1794253) (lf 7315693613) (lf 13087408144))) (node (node (node (lf 4630814725) (lf 14362673238) (lf 4630814725) (lf 4630814725)) (lf 8781505959783715618958) (lf 14698569875) (lf 1144052309766652090)) (node (node (lf 927837190414786694) (lf 14362132566) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094009373) (lf 696397) (lf 3326251)) (node (lf 14496768148) (lf 125908377182341) (lf 59930162520133) (lf 3359079)) (node (lf 810742502202318980) (lf 15906480325) (lf 110620845065368920025317422) (lf 13087473688))) (node (node (node (lf 4764852231) (lf 12080431156) (lf 4764852231) (lf 4764852231)) (lf 16174686353) (lf 1540282755446358038) (lf 1153061709118423230)) (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (lf 17114325179) (lf 69825364451359) (lf 3342661)) (node (lf 85835946946058649289785356) (lf 118211393167559) (lf 1612345298024710182) (lf 3506545)) (node (lf 128104447385737) (lf 14966989007) (lf 141303419314385) (lf 10469531676))) (node (node (node (lf 9740205138888510980100) (lf 835651) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4094074917) (lf 119311441666201) (lf 3227907)) (node (node (lf 117108525670547) (lf 139654620758136) (lf 117108525670547) (lf 117108525670547)) (lf 12752224432) (lf 140202833862815) (lf 3457359)) (node (lf 104464276209806) (lf 119310502125705) (lf 1925227) (lf 3416479)) (node (lf 1417261) (lf 53331750363153) (lf 2007251) (lf 13087522846)))) (node (node (node (node (lf 1204357) (lf 15301640227) (lf 1204357) (lf 1204357)) (lf 4228243495) (lf 1728595) (lf 140754200461544)) (node (node (lf 86321394720901) (lf 139651399532616) (lf 86321394720901) (lf 86321394720901)) (lf 12819341499) (lf 14967070875) (lf 3178789)) (node (lf 10256524826167014998022) (lf 55530236715013) (lf 141302345441489) (lf 3440993)) (node (lf 55528894275589) (lf 1925327) (lf 132507057627309) (lf 123154966773776))) (node (node (node (lf 13221568645) (lf 1376363) (lf 13221568645) (lf 13221568645)) (lf 1369121227842879504) (lf 5704818709) (lf 892989)) (node (node (lf 44531361898505) (lf 136353804124246) (lf 44531361898505) (lf 44531361898505)) (lf 103916399665309) (lf 1826911) (lf 3309875)) (node (lf 1269787) (lf 8412670172895966150788) (lf 13134568224772871192612) (lf 3506535)) (node (lf 1324083581831888902) (lf 1695823) (lf 1080995317913600174) (lf 123155503644696))) (node (node (node (lf 9597689991) (lf 136351522422836) (lf 9597689991) (lf 9597689991)) (lf 3557187603) (lf 122060287959250) (lf 141304358969569)) (node (node (lf 29139004497941) (lf 1925222) (lf 29139004497941) (lf 29139004497941)) (lf 12819226783) (lf 69825364353055) (lf 3408201)) (node (lf 103364630364308) (lf 927851487757353094) (lf 132506789388457) (lf 3252619)) (node (lf 1044931881915957384) (lf 16040714439) (lf 9445818464107209818288) (lf 117658213859356))) (node (node (node (lf 92919001325703) (lf 1925315) (lf 92919001325703) (lf 92919001325703)) (lf 11363464594523139899412) (lf 123709622493337) (lf 3326211)) (node (lf 117108525703317) (lf 17181425840) (lf 140202699579599) (lf 3391829)) (node (lf 122058542669966) (lf 119311039013001) (lf 1007723) (lf 3359103)) (node (lf 4094009381) (lf 123709085573321) (lf 2056371) (lf 123155906297886)))) (node (node (node (node (lf 1597587) (lf 16107044899) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 6107619411) (lf 2056315)) (node (node (lf 112711552966797) (lf 14227914836) (lf 112711552966797) (lf 112711552966797)) (lf 12550824091) (lf 794715) (lf 3211559)) (node (lf 1677910025) (lf 117111747322053) (lf 140752589668560) (lf 3539297)) (node (lf 95119098552453) (lf 1679437) (lf 1957999) (lf 136349106503696))) (node (node (node (lf 11074183301) (lf 17047027838) (lf 11074183301) (lf 11074183301)) (lf 11879686313) (lf 1098997070630109332) (lf 1720444884832075838)) (node (node (lf 936845489248256140) (lf 15033262176) (lf 936845489248256140) (lf 936845489248256140)) (lf 103915996946589) (lf 53332690001999) (lf 3309885)) (node (lf 120407194837147) (lf 56630687899719) (lf 9003074085041039229092) (lf 3285391)) (node (lf 95668787273862) (lf 5436465167) (lf 62129722499121) (lf 15771828248))) (node (node (node (lf 13355835527) (lf 14227767363) (lf 13355835527) (lf 13355835527)) (lf 12148170899) (lf 123709622509781) (lf 141303956250849)) (node (node (lf 46732801155093) (lf 16107044971) (lf 46732801155093) (lf 46732801155093)) (lf 12819226783) (lf 123710025195735) (lf 3539273)) (node (lf 1302559) (lf 40136939708425) (lf 136905372803273) (lf 3449251)) (node (lf 10994736881380318609442) (lf 1712209) (lf 1007699) (lf 10469859356))) (node (node (node (lf 92918464454789) (lf 16644595832) (lf 92918464454789) (lf 92918464454789)) (lf 1098977826827436180) (lf 136904298930377) (lf 3383707)) (node (lf 99516339626117) (lf 581699) (lf 9371954918371161194702) (lf 3359063)) (node (lf 53328528793625) (lf 8560226109437932765320) (lf 2056427) (lf 3473791)) (node (lf 15906250925) (lf 123709085556937) (lf 1126034062429536434) (lf 15771877406)))) (node (node (node (node (lf 4630585349) (lf 1376323) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 14698586323) (lf 8523833435)) (node (node (lf 96216999387271) (lf 136353669906516) (lf 96216999387271) (lf 96216999387271)) (lf 4094124085) (lf 794709) (lf 3162411)) (node (lf 10330320810210796666888) (lf 117111478853765) (lf 6913040483) (lf 3424613)) (node (lf 125905424130181) (lf 893005) (lf 69826572574799) (lf 10200834072))) (node (node (node (lf 1105927) (lf 116560312827956) (lf 1105927) (lf 1105927)) (lf 132503030833297) (lf 1761367) (lf 141304358985919)) (node (node (lf 10403094675) (lf 139653010145376) (lf 10403094675) (lf 10403094675)) (lf 69823216607263) (lf 53332689936415) (lf 3547567)) (node (lf 981886983952629915) (lf 56630687883271) (lf 9003074085041038983332) (lf 3408241)) (node (lf 128104984289447) (lf 7449862223) (lf 1657386792527724592) (lf 86871887822876))) (node (node (node (lf 13745036271621) (lf 15033172035) (lf 13745036271621) (lf 13745036271621)) (lf 4094074931) (lf 123709622509769) (lf 1157564758855909600)) (node (node (lf 86321931657363) (lf 17046683755) (lf 86321931657363) (lf 86321931657363)) (lf 12819341489) (lf 140202833862871) (lf 3260747)) (node (lf 86441664369572614550798358) (lf 1477224663142137864) (lf 1117024664621449416) (lf 3187075)) (node (lf 1532079) (lf 53331750395977) (lf 679987) (lf 139648446742556))) (node (node (node (lf 110512261111941) (lf 117661166649416) (lf 110512261111941) (lf 110512261111941)) (lf 1556658) (lf 9150593986187843240136) (lf 3375385)) (node (lf 6641530511650192507012) (lf 1630403) (lf 1843297) (lf 3490135)) (node (lf 53328528777233) (lf 647235) (lf 62129722662957) (lf 85771570872336)) (node (lf 12684992653) (lf 123709085556881) (lf 16443547861) (lf 1376291))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c3a474c3370889 0x9e2341c6830eae 0x9fa138c2710bd2 0x66c138427984a6) (w 0x186431c48eb81ee 0x23be208844691db 0xb1e16382d103c9 0x146a168c5d70c71)) (q (w 0x1d9c38e48f18caa 0x26a479c73f0e3b 0x12ec22548f58752 0x23e6159827491ef) (w 0x1bda47dc4ef0899 0x23fe36688fd8ee2 0xa123b2c7670ec9 0x179429f4901843e))) (q (q (w 0x6f417345398a72 0x240e11280a68a7f 0x50a482c5990c6d 0x241e0a681550522) (w 0x10d2484c5df088d 0x1dba21ac43d0bce 0x242e3b1843d8ee2 0x243626e834708a5)) (q (w 0x243e07e831f0871 0x502488c7650e7d 0x23da0a0c25b04b2 0xb3c0f248f7820e) (w 0x147c2a142cf858a 0x11d423e887c9227 0x2234239889e922b 0x11c43d54917922a)))) (q (q (q (w 0x245e48b87bb0f52 0x246623e847b1101 0x246445e84791119 0x1ea423b87ae9237) (w 0x1d4248ec91b0f76 0x1bb248fc76f0ee2 0x1782490c6f70ee2 0x1b6a3a5c6770e96)) (q (w 0xb4c0b349238ec2 0x20942378828924b 0x24a63b8870a924f 0x10c2495c5070ede) (w 0x195428a49219242 0x22042398892925b 0x11e4237887c925f 0x1c4c283492f925e))) (q (q (w 0x119c45146738ce6 0x11e443f49319102 0x1112498c93108c6 0x1d1437e49338bb6) (w 0xb6c14149358e5a 0x24e62ae8614926f 0x9fa49dc5db0a59 0x1d9c377493d85b6)) (q (w 0x24fe2aa85348ddf 0x1112494c9290ded 0x1ac24a0c6770dee 0x1c5438946778cee) (w 0x250e30c86348e27 0x11144a2c5d70c69 0x252618b8432928f 0x252e4478479117d))))) (q (q (q (q (w 0x114a4a6c6190c6d 0x1dc43b1494f8696 0x254e2ab861492a3 0x25563e280f50f99) (w 0x10d24abc23703c9 0x90c1784959862e 0x2576201851a92b7 0x257e3e584790fa1)) (q (w 0x258643e80f51079 0x1c9c4b1c7710e79 0x259e2ae861292cb 0x25a642780f5113d) (w 0xe0435287090dc1 0x6cc140496b83ae 0x3a412b827492db 0xef41e0894692df))) (q (q (w 0xf061a58018877b 0x9fa4a3c19504e1 0xb4c17749718576 0x75c33886a692e7) (w 0x25d6166827e8d4f 0xb2c4bbc1b30505 0x25ee169816e92f3 0x20fa4bec25b04fd)) (q (w 0x25564aa80ed01de 0xa024bfc5990c75 0x94c13a49818bd2 0xde41d0837a9307) (w 0x261e0f981e4930b 0x62359c7670d65 0x1d14378487790ee 0xd2c22849898e42)))) (q (q (q (w 0xc5c07384349317 0x263e0d88282931b 0x1bca4c8c5f50875 0xbfc1e046f38e2a) (w 0x264e12181d08783 0x1c9a4cac7570ea9 0x266638d89978ee2 0x75a4cdc5f50501)) (q (w 0x258c3b746a58d4a 0x18da4cec5bd12c7 0xf3c2d8499f92c6 0x109c09c84929343) (w 0x8dc0ca81d09347 0x269e12182ee934b 0x624bdc4e712f5 0x90c0e747e78fce))) (q (q (w 0x1d5c3b449a98ab6 0x26b62fd86129357 0x16fa041c0830249 0x85417349af8e7e) (w 0x194445049b18436 0x26d606381289367 0x14ea4dbc0eb0259 0x11c430949b9863a)) (q (w 0x248c39949bb8bf6 0x1bea4dec5a70702 0x26fe3ba86fb8eae 0x1d5c36849c1888a) (w 0xd744e2c70f1387 0x1d3c33349c78a0e 0x14ec0fe85929393 0x7f40e849cb8a6a)))))) (q (q (q (q (q (w 0x1b724e6c59303ee 0x27261c0800b1392 0x1b724e7c5ef0c95 0x175429549d18e9e) (w 0x275625c844493a7 0x312337c6710cdd 0x176c294467184ae 0x1bfe38a86fe93af)) (q (w 0x10c24ecc25903c9 0x17f430749db8bb6 0x277e16182ea93bb 0x18362fd845b0c19) (w 0x1b524f0c62503c9 0x19d434349e38e2a 0xbbc15a82ce8d0f 0xfac28349e585e2))) (q (q (w 0x27a606887c493cf 0x199e33486670015 0xba2334c5f90a69 0x17224f5c21b042a) (w 0x17e430745c987ae 0x17441d1859493db 0x4d40b549ef8b96 0x27ce129827293e3)) (q (w 0x20ac2bd86591065 0x27de09a815093eb 0x2ea33ac6750d69 0x6844f946b58482) (w 0x27ee182853a93f3 0x75a4fec3e506b1 0x175429446a38d46 0x1b7636e838093ff)))) (q (q (q (w 0x792500c2ab03c9 0x1d0a157c2b7055e 0x1d0e38882b78e8a 0x124a501c4af0c95) (w 0x124e31184ed026e 0x9d2502c71d0d9d 0x7e413a4037806e 0x1b4e3a286d2940f)) (q (w 0x35c4f44a098d0a 0xf941f5878893d3 0x28362ec86389417 0x198633186610015) (w 0x1912331c2cb05cd 0xaec13c4a0f859a 0x27862bb89e09423 0x192a509c3270a75))) (q (q (w 0x17a413f4a1585b6 0x2866099814e942f 0x2da50dc05b0171 0x24a42834a1d8122) (w 0x41c3f449298896 0x209c25c8836943f 0x39c09980c49443 0x184a511c42104b6)) (q (w 0xf944944a2588b6 0x26b623a89ac944f 0x1852514c13302cd 0x10742274a2b88fa) (w 0xa6414b85f6945b 0x160c1518630852f 0x28be2fc86128533 0x248e1c089230e0d))))) (q (q (q (q (w 0x87405344d589aa 0x28ce043812c9463 0x24f251ac6cd06b1 0x113a4e7c2db139e) (w 0xac45004a378bce 0x18d44b185ba9403 0x28ee23d86149473 0x289251ec7710e35)) (q (w 0x8740544a258bf6 0x267e4cf85ba947f 0x290619b84cd0895 0x1124521c5db0a85) (w 0x291e2fe8610948b 0xbac178823b058d 0x292e23086109493 0x18d2526c3e906b9))) (q (q (w 0x267431a4a4f8b32 0x29463ab8774933b 0x294e2fd846d0c21 0x17a413e4a558cb6) (w 0x8640fa824894af 0x292a52cc2ef05d6 0x29762fe8a5b8cb6 0x1c7e31889ab0e3d)) (q (w 0xab40f24a5f8a62 0x298617782eb03ea 0x113201bc03713e5 0x1142531c42309ae) (w 0x24ec2184a65884a 0x137c323493b8616 0xad40f24a67859a 0x25443934a69855a)))) (q (q (q (w 0x15ec2a286310e4f 0x154430949518a3e 0x282408f4a6b88ee 0x1641404a0986ba) (w 0x29be0c5827094db 0x552538ca0506b5 0x16944b54a7383f6 0x176c2a345a58b46)) (q (w 0x29de3ab874094eb 0x6da53cc72b0b76 0x29e42a24a7b8436 0x29f6028812a94f3) (w 0xa0413f8a6d14f5 0x29f40db4a7f88a2 0x29f6140827f0436 0x2a0630c859912a1))) (q (q (w 0x147c2cc857b14f1 0xbc41648a6894f3 0x29a44ef4a8385de 0x2a0c11e823503ca) (w 0x2a162ea854293bf 0x14a2543c3f70a35 0x19dc3b74a899312 0x1dbe528872a8cef)) (q (w 0xb3a4cec6191339 0x294617582f1047a 0x1462396c7450e59 0x1452545c3f309ba) (w 0x17041774a8d89ae 0x26da547c2cd0c8a 0x15ec3184a9180fa 0xc2c2bd8a5e9527))))))) (q (q (q (q (q (q (w 0x79411d8a8294bf 0x2a5e0d68280952b 0x49a390c7450e41 0x1b4254cc12b0056) (w 0x85417746d194ee 0xbc411d82ce94ef 0x8f40f24a9b85d6 0xbac17882c30592)) (q (w 0x1d564d58754953b 0x112c4d5c8fd0ea1 0x182254fc3370c12 0x26ac2234aa1923e) (w 0x2a962088aa38c12 0x9f2553c2c303c9 0x2a844764aa9859a 0x2ab622b8a2c9557))) (q (q (w 0x299a557c0c714dd 0x166444b4a678caa 0x13345554ab1913a 0x22b419b888a9567) (w 0x2ade1298aa8956b 0x14b437bca3d0ded 0x147c19b830b0892 0x261e10b8986947b)) (q (w 0x1b5638a86d506b9 0x10e238ac9ab0c11 0x12a43ee4ab981ea 0x29be53785309577) (w 0x2af62f285f304e5 0xfa41af4abf8a6e 0x17942f982769583 0x19be337800a9587)))) (q (q (q (w 0xbaa3aac7550c11 0x2802562c29d0576 0x29dc13e4ac7846a 0x178c5074a778592) (w 0xbbc1648a009593 0x13343f54acb85e2 0x2b3e19b8548959b 0x2b4630081a504ed)) (q (w 0x94c13c821b0501 0x16f4368835c95a7 0x151256ac3e90b32 0x281c13b4ad78a3e) (w 0x2b6626f844e940f 0xa0a56dc7530c11 0x16ea56ec1ad0576 0x165c3254adf8b32))) (q (q (w 0x2b8e10e816e95c3 0xa0a572c2d70506 0x147c2a34215842a 0x9e2574c33715cf) (w 0x27843224aeb859a 0x2bbe32d861095db 0x1540594af18bfa 0xb3c1774af380a2)) (q (w 0x2bde3b7863a95eb 0x2782395c7570e55 0x77c15c47578432 0x17bc32241df83b2) (w 0x86653b821915f3 0x856164821505dd 0x297a57dc2cb0505 0x1afc3464a5f8c32))))) (q (q (q (q (w 0x1afe23b89528d1b 0x27824a9c33108a1 0x2bf632486470b5a 0x27461c089d10d85) (w 0x2a7257fc2531279 0xbc2563cacb158e 0x14f2565c2b1047a 0xb543234b018bd6)) (q (w 0x1f6a16ac9e103ca 0x13344764b038952 0xcc0fd81a8960b 0x240e1ea8902960f) (w 0x28fa47ac03511e9 0x1545184a3f80aa 0x189e2bb86269463 0xd422d8c5730b61))) (q (q (w 0x15cc2d7435185fe 0xd3e17f834e8b5f 0xcba291c3030a45 0xbf4194432f85fa) (w 0xcae17e832a8653 0x2432196c2fd0659 0x15c42c9490d88be 0x16562b885948b27)) (q (w 0x27ca4d0c5731341 0x195c35f4b098bfa 0x23e607688f88d7f 0x6ba2c4c5690b11) (w 0x61c12841af830a 0x106e17c841a84a3 0xd0218ac2f50629 0xbdc1a2434185ee)))) (q (q (q (w 0xd0e17b8342868b 0x16a20c8c1830321 0xbd418945a98ad6 0x16ae2b585aa8627) (w 0x14822d3c56b0b4d 0x60c0c945218ada 0x26e62ff89b88327 0x2ae2509c5ff1425)) (q (w 0x41c5204ab98c06 0x27362b889cc9483 0x16921dec4c90779 0x19b400545a58ad6) (w 0x1996332800a8cdb 0x75a005c66b0015 0x1a840eb466b8d3e 0x946357825083af))) (q (q (w 0xe0234fc6d90701 0x1b7c1c046a18db6 0x1b6637083808d5f 0xf0a1c0c6e30701) (w 0x1b9c1e146db8dca 0x106e375841a8787 0x1782290c7190a41 0x1dc436d45e18e9a)) (q (w 0x17863b385e08db7 0x19aa1e1c7450785 0x1d7c34f466b8ebe 0x19963b086648d3f) (w 0x1a820ebc76103ad 0x1d3c33c46a18ec2 0x19ee3a7867a8cf3 0x1a62348c74f0d21)))))) (q (q (q (q (q (w 0x1d3c36146998e9e 0x1b2e3a786ca8d87 0x2a36fc7370e69 0x1cdc357400b8e6e) (w 0x1b1638486c48d5f 0x1b62336c7090cd9 0x1af434a46d98e12 0x1a7635e869c8d2b)) (q (w 0x6235ec86f0031 0xc0400c438b8716 0xbf617e80188603 0x62370c8050031) (w 0xbcc00c46e390da 0xbfe17f801885e7 0x62181c3030031 0xe4400c4385870a))) (q (q (w 0x1b9641080188723 0x62373c8650031 0x216400c46eb90aa 0x1c6643d80188e13) (w 0x6239ac8730031 0x21a400c473790ba 0x1d363d380188e8b 0x623a7c8610031)) (q (w 0x1e1c00c475f9076 0x663e480188ec3 0xe5200bc0170729 0x541ca40118022) (w 0xe560c48520802b 0x6a2290c653151d 0x6a613b8a07005a 0x4400a801710ed)))) (q (q (q (w 0x95c13b476791ba 0xb1c13f4771833a 0x38c07986e48f0f 0x20f419b88468f4f) (w 0x106419c86668f93 0x1b62402c4470896 0x211a410c4cb098a 0x223a41dc84d0b32)) (q (w 0x9da42ac8cb0616 0x6cc18048598336 0x7d43ab485d9336 0xbbc17586470c92) (w 0x2a9a430c2d30eaf 0xbc417582330476 0x21a6182843a90cb 0xc4a436c3d70175))) (q (q (w 0x2c1c0aa486f8d82 0x104c4e4487384e2 0x12bc22a4413882a 0x17ec22d8610882b) (w 0x8ec11981e490f7 0x2a3e15d82e69393 0x2a9e1ee83e30701 0x16e2585c0e50e11)) (q (w 0x27243cb4b0d8afa 0xb2c13f4b0f91ba 0x1fec589c2531623 0xb2c16687fc962b) (w 0x149e293874a962f 0xbf258cc09d02dd 0x3ec21b4b1b813a 0x23ee1a388fa963b))))) (q (q (q (q (w 0x2c7e28f85990a85 0x2ea590c33111a6 0x2ca591c08f00f2 0xaf431c4b258122) (w 0x624295880e964f 0x10f433f4b298306 0x1dec346815e9657 0x218c2bd852882bf)) (q (w 0x18c2596c2f505f6 0x2a4a597c5690ade 0x2cce44a8b318c32 0xbc417382cd0cbd) (w 0x2cde166864a966b 0x2ce607d8459086d 0x18da487c603121d 0x1ba2105c20b041a))) (q (q (w 0x1b1a1f6c3ed0d3e 0xbd401283130cde 0x107422c844e8d8f 0x2cee2b6852a8dd3) (w 0xb3417482b115f9 0x12c2a34b3d8ca6 0x8341048ad6967f 0x2d0e39087589683)) (q (w 0xee45a2c3bf0a85 0x2cfe0248b3e968f 0x14a25a4c3990625 0xb341744b4b8a3e) (w 0x15bc2b58634969b 0x1b1e21786c6969f 0x10ea5a8c51f167d 0xed431a4b53883a)))) (q (q (q (w 0x2cea5aac4bd0a0e 0x7ac3184b3b8ad2 0x107459c4b578b0e 0x27fc3184b398c06) (w 0x2c7620e8b1c93ff 0x2d5a5acc3e706bd 0x1b9a4e9c58713a6 0x2d6e0088017002a)) (q (w 0x1d6a5aec4c11555 0x12bc5554b5f93c6 0x107407d843a96c3 0x15a42b6852896c7) (w 0x2d9e310863696cb 0xbfa5b4c72d0eb1 0x8f41764b6b802e 0xbb632982d315fa))) (q (q (w 0xb3459e823d15f9 0x5439b4b3d8ca6 0x2db645580170022 0x271628389c506bd) (w 0x8f411a82c715d9 0xc3c1ad4b6f8ca6 0xacc07d898296e3 0x1ce42d34b738c06)) (q (w 0x2dd619884528b4f 0x2dde20e845b089d 0x11525bcc0e9086d 0x12cc36e4b7b884a) (w 0x116c21b44b3897a 0x10f44764b7d883a 0x2e0618289c496ff 0x7925c1c57b0b7d)))))))) (q (q (q (q (q (q (q (w 0x23825c2c23d046a 0x2e1e2b985770c86 0x625c4c33108a9 0x2daa07dc0fb01fa) (w 0xbfa5b5c3470696 0x10744874b8b81d2 0x2e3618d837c921f 0x26164c2832f06f1)) (q (w 0x148a07dc0e901f5 0xbc1b945238aea 0x3a421c437b86f6 0x2e4611185ae971f) (w 0x2d625c9c5990fe5 0x2c743e14b5980ca 0xcd45a24b1d904a 0xc242c28528968b))) (q (q (w 0x2d1e5a385068b0b 0x150a5cac04d0681 0x2d1c5cbc3b50762 0x2e6639985a8968f) (w 0xbdc17a835910a5 0x2e401480b69737 0x2e7e25f8506973b 0x11325d0c1b104f9)) (q (w 0x26543044ba389d2 0x189a5d3c70f174b 0x1d6a14ac63f052a 0x196430a463f8e26) (w 0x141a5d5c5571753 0xa0a5d6c18107ce 0xfbc28c4baf835a 0x166430c8a389763)))) (q (q (q (w 0x2ece2d786449473 0x2ed63b987651525 0x18425dbca170c21 0x11e40954bb98c9e) (w 0x1b9412d8a7c9777 0x11e45dd807d00e2 0x15ec30c899e94fb 0x2eee02886e4933f)) (q (w 0x1e9a5dec2530501 0x49c095845100a6 0x1de431d4bbf883a 0x2f0e07681269783) (w 0x29ea5e2c3371059 0x29ee13f828100a2 0x29f42b2847b0255 0x28ec30488348acb))) (q (q (w 0x1c7441b87530caa 0x15ec54989ff0c32 0x196c30a4a3b8616 0x3b43e14bc788f6) (w 0x99c40e84a904e2 0x2f2614e85310316 0x2f245e5c71d15b5 0x20d45d287691476)) (q (w 0x208c1858565178e 0x20cc415857b14fa 0x1da6493812a8acb 0x1da22b2c4ff0aca) (w 0x17e4308476989fe 0x18da51dc47b0cb6 0x18642cc854915ba 0xb3410a8a60974b))))) (q (q (q (q (w 0xcdc5d24a618caa 0xb2c58287e09793 0x20b25e6c2830576 0x10f453088371792) (w 0x18243e18751132e 0x4ac23188270952 0x20d453e88231062 0x20cc2b287691476)) (q (w 0x1da625487c28acb 0x2a7451dc21514d2 0xbba54ec65d1062 0x2a744934bcf859a) (w 0x159627f85650256 0xbaa51dc8311475 0x28ee51d8a9d8596 0x5bc014804f0dc9))) (q (q (w 0xb2c0aa814f0266 0xa0a5e8c4a90f86 0x5bc3e18a69043a 0x142c5e882e10952) (w 0x159441881211476 0x1b940288afa9477 0x159425487c301be 0x28ee51d81271532)) (q (w 0x2b525dbc65b176d 0x2f142224ad5866e 0x1044304875111fa 0x17a453d4bd1899a) (w 0x20d432d847b0c22 0x159451d87e117a2 0xd3a51dca7d1046 0x113c22884dd00a6)))) (q (q (q (w 0x179c2318a7e94f7 0x209c32d8a4b0bd2 0x96c5dd4bd19476 0xaec54c827f0506) (w 0xd725ddc4631556 0x118c2b2805b16ea 0x144a5baca7d1046 0x2eec2578b7507ae)) (q (w 0x20d4304875b13c6 0x28ec413846317a2 0xacc3b44a3b8aca 0x1f0c10c8a688ed3) (w 0x2f3c41882df0952 0xb3417542198caa 0x20dc32a821916eb 0x2efc41242199476))) (q (q (w 0x28ee27f8219124e 0xf5c5ddcbc506b9 0x1d6c4f188f100b6 0x208c51d88270c12) (w 0x864493856514fa 0x1445e64a3b89fe 0x1d4421e81270f4e 0x20942b288270c12)) (q (w 0x20dc27f8219124e 0x20945df88351476 0x295427f8219124e 0x184210cc219104a) (w 0x2f144e345658ca2 0xb3441b49278972 0x1e0c0bf83e7124e 0x14403488230506)))))) (q (q (q (q (q (w 0x209c095805b00e2 0x1e9c10c8829177e 0x1a609380ef0f86 0x9fa3d3cba70a0d) (w 0x31c09349278bea 0x29f61f287a69477 0x1a45dfc49f1049 0x1142034c2191052)) (q (w 0x193430a4bc59336 0x2f460388300979b 0x24a25e9c551145d 0x2f561f284bb066e) (w 0x113c5ebc3cd069d 0x2f6e212845117b3 0x2f762cd83350a85 0x20725efc599106d))) (q (q (w 0x3840934be195d6 0x2f96029812a97c7 0x2f9e30180f51305 0x87602a821d036d) (w 0x2efa5f4c2c904fd 0x1a410c882908e6 0x5bc10e828297d7 0x8642528828843b)) (q (w 0x48c02d8bba97db 0x2eee304875b13c6 0x209422e80ef104e 0x20a41f28069093e) (w 0x20d45f687c30432 0x2efa5f6cbeb1046 0x20a45f68bef88ea 0x1f0a5f6c0690432)))) (q (q (q (w 0x20c44ef8bf1894a 0x8644148bed1066 0x2fd6301827497e7 0x9fc0da825b0dc9) (w 0x20c41738a690506 0x2fe615d8aaa97ef 0x3bc091807517ee 0x1e0c12384a50f86)) (q (w 0x20dc5f7883507ce 0xad41734bf78ca6 0x2fdc0778bba97f7 0x2fc44198bef106a) (w 0x2fbc23f882717e6 0x1a45f5882317da 0x23a25ddc2191052 0x265c0d68a7594ea))) (q (q (w 0xaec3a8828311fa 0x2fae19b8aab0c12 0x2eec5f7c45d177d 0x2eee10c882900d2) (w 0x2fbe3198bef1441 0x1d5a5f9c5ef04fd 0x2fbc41b82cd0ca6 0x2fb44198bbb095e)) (q (w 0x1a603482191052 0xb4c3c181790fc1 0x86641882eb1492 0x2926218826b0a59) (w 0x23a42cc86ff1781 0x1bbc38e8a489777 0x2f0610f82829493 0x183a5f6c7510c11))))) (q (q (q (q (w 0x2fde3268bef8a9a 0x1d607580750245 0x240258ec4a51639 0x107422849018446) (w 0x3f407486e497fb 0x30060db828097ff 0x1482601c3d30b5d 0x20d430789750bde)) (q (w 0x1a43d0881d050e 0x87e10f85ae8a43 0x2072602c3370895 0x1a43d0828716e6) (w 0x2be657c8aa8980f 0x2dd415985210ac1 0x20d42fd85250c1e 0x209425287c3180e))) (q (q (w 0x19443088471093e 0x1f0c60388350bf6 0x148624f84a5104a 0x2f825bac5e912e9) (w 0x27925f0c835050e 0x1f0c604c2ad1392 0x5f410c87e10f06 0x1e8441881770302)) (q (w 0x45c4e3421980d2 0x21ec41383371252 0xf9410c849f104a 0x1544419882d1046) (w 0x19442fc860f17ee 0x148441580690f42 0x209460387c28433 0x2f82290c49f094a)))) (q (q (q (w 0x86603487a10432 0x1b72290c5211069 0x176c2458529073e 0x2f8622388050666) (w 0x2c7429882671039 0x116c30c857b1526 0x86441b84290bf6 0x167c31a4b1d8a42)) (q (w 0x10c42eb841317ef 0x209c2518b1d104a 0x10f44e1835917c2 0x1bbc38e876511fa) (w 0x45c08d805d00c6 0x2714386870b0e1e 0x207c3ff83e50a0e 0x20dc03487a1105e))) (q (q (w 0xb240f24b1d8432 0x196441889de97c3 0xd4c2b08bf10a42 0x4243374bf18a4a) (w 0x1b741c088050206 0xef61de86da980f 0x10f447e859f0666 0x18542fd84808db7)) (q (w 0x128c6034c0b8c1e 0x2c7424b830f0db6 0x302c32c883307ca 0x20bc40f87ff11fa) (w 0x148427f80690f42 0x20dc21f8bf106a6 0x24d42a14b1d8432 0x19646054c0d8896))))))) (q (q (q (q (q (q (w 0x1c2c28383e51066 0x13fc034843f163a 0x2c765f883530a42 0x2c744138a25177d) (w 0x20b258ec52117e2 0x141c385843d149e 0x20cc30c8bbf87ca 0x2efc41b4bf18cb2)) (q (w 0x2fbc4194bbf8432 0x2fc42fc8619177e 0x20dc2908b1d1056 0x27241784b1d8432) (w 0x17ec2388610977f 0x208c290849f104a 0x1a4436e4bef963a 0x2d1c01382670322))) (q (q (w 0x14ac2948a9316ae 0x1c743b2872b0e26 0x18d43b987750ef2 0x20b428f8a390b32) (w 0x26ec2a8882b13ea 0x127c24b84a3104a 0x2fbc32c88330c32 0x20bc40f8b1d1046)) (q (w 0x2c762908219106e 0x1bfc1ae81170895 0x258c2dc4b4793c6 0x2fbe2cc8a4f12c7) (w 0x141630c8505105a 0x14125f8c28911d9 0x19644198b1d13ea 0x141610c88370a42)))) (q (q (q (w 0x208c413833706b9 0x10ca4fac9bb144a 0xc144138c0f883a 0x208c1ae835f066e) (w 0x270c4fa85510c16 0x20b42fc8a4f0eea 0x1a43d08b1d023a 0x196441985050c32)) (q (w 0x47610c88370a42 0xf9441185511375 0x148432c8833023a 0x1194309411d8a0a) (w 0x2092282c5510433 0x2a6a08ec49f023a 0x5f43e1811d1812 0x5dc3f081810f06))) (q (q (w 0x20c403487a1163a 0x14864e482e6823b 0x20dc2608b130fc1 0x2a6e328864693eb) (w 0x17d402c84551442 0x12bc13f82830bde 0x20dc26087e09443 0x2aa258ec2cd0596)) (q (w 0x19242f78901036e 0x6da604c6510c8e 0x13043f0828315c6 0x2c745108c09106e) (w 0x27d2510c11d095e 0x20d4143881d15d6 0x1a43d0811d1442 0x12bc22a8826823b))))) (q (q (q (q (w 0x20dc3f08aab099a 0xaec16682cb14da 0x3dc072827f0dca 0x179c25487c310e6) (w 0x180c41286010bd2 0x20943b485fd106a 0xc7421947698c06 0x19456a49f588d6)) (q (w 0x2b560328ac09443 0x2b8e4188ad31401 0x291647e89971489 0xbc258ec46d15e1) (w 0x9e4604c2c3130e 0x20c432d89f31823 0x2b8c3b4811d1052 0x27cc4188c109827))) (q (q (w 0x208a608c76915c6 0x209c298845f0616 0x2aac3a984cd0e3a 0x684415857b0c12) (w 0xb2416581e50fc2 0x9e40c588310576 0x2bac41b811d1052 0x2b8c609883513e6)) (q (w 0xb0c13c4c138ed2 0x19744198c13182b 0x209408e88291822 0x3944a786e49827) (w 0x12a418587c31046 0x133438e88270a62 0x18245558753095e 0x1f840d0882b0af6)))) (q (q (q (w 0xaec16482cb03ca 0xdc0c58c1504f2 0x20cc12989f31306 0x20c432d865d106a) (w 0x2b8c3b4811d1052 0x304c4128aeb106e 0x304c4188c089827 0x9e4571876913e6)) (q (w 0x304e366835c9813 0x100c2e94c17948a 0x1074536844c9833 0x12bc266882708ae) (w 0x1f84555811d1052 0x2ffc13c82bb0596 0x196c41a82531306 0x2bac41b8c091822))) (q (q (w 0x474414876915c6 0xd7c4e187748ed3 0x20cc03283e911da 0xad45df89df0f06) (w 0x209418584a90f86 0x474414865b14a6 0x20dc15d8287106a 0x20c416181e5059a)) (q (w 0x1e843b4881d0592 0x8a45414ae380d2 0x12a441687c31472 0x208c35f88330af6) (w 0x294c412883115c6 0x20d408e88290cb6 0x20741668837050e 0x2b8e03487a10ed2)))))) (q (q (q (q (q (w 0x20b422389bf149d 0x153420881071066 0x17e4525860f104e 0x209430c8ae31056) (w 0x474414865b14a6 0xb3441b8287106a 0x1da440e82cb0fc2 0x292a4dfc0690f42)) (q (w 0x13344138461146e 0x20a432d89bf095e 0x20dc1438835023a 0x207416587e1059a) (w 0x1f8603487a10ed2 0x20a24dfca890861 0xa1c41a811d176e 0x1a43d08769103a))) (q (q (w 0x45c2244a898fc2 0x1b3c37c811786b6 0xc2c28f83371492 0x208c2a6882b105a) (w 0x1184413841108ee 0x20a432d8a53104a 0x20741438835023a 0x20ae03487a10ed2)) (q (w 0x1f844158a170c1d 0x20d408e88290cb6 0x1e843b4881d050e 0x1b4c08b482b80d2) (w 0x10c437686f111fa 0x191c5ef41178822 0x9fc0d685ef0a92 0x265c22284af0506)))) (q (q (q (w 0x1945264ae391fa 0xbbc15689c90f06 0x1b3425487c305d6 0x20cc416833715c6) (w 0x208c41384111056 0x20c4544847708c2 0x20a432d8a53104a 0x20741438835023a)) (q (w 0x1f8403487a10ed2 0x47628f852a80d3 0x2b1a156cbcb1659 0x21ac24f885f0cba) (w 0x261a3b4c2871072 0xa4e17882eb0526 0x14523b4c76910e1 0xe421b47838cb6))) (q (q (w 0x1f862fd87a18866 0x20ae4388559103d 0x1924416c22502dd 0x2b8e0bc89e69513) (w 0x2ede07c831f0869 0x2efe17a82f713f9 0x207a5efc19d04e1 0x2d7c1ad4bff810e)) (q (w 0x30261e5816e96bf 0x9c2608c6010ee1 0xc7421c42938526 0x307657388669837) (w 0x25e04b85910409 0x114260fc967103d 0x49a610c44f079a 0x2040914c2388f6))))) (q (q (q (q (w 0x309e2fe8274984b 0x207a614c76f0a85 0x23cc2dc4c2b8aa6 0x2e4432348f38a52) (w 0x15744dd4c2d8c86 0x30c623e8966985f 0x278c619c75b0c11 0x1bc0e74c35977e)) (q (w 0x306e2ff8c1a986f 0xb9a61cc18113cd 0x11cc5194c3b859e 0x30fe1fb8512987b) (w 0x10da620c4e70a2d 0x155440f4c438842 0x311e1018592988b 0x182260dc4211835))) (q (q (w 0x312617a82f716be 0x113a625c2010b25 0x38c1794c4d8846 0x195c2ac8614989f) (w 0x1cbc4f18b9a98a3 0x23fc5cd4c538a86 0xbe442983e511d2 0xbdc2cc8c5291ff)) (q (w 0x3cc6274b9b85f6 0x1bc03d82f2989f 0x3156076814e98a7 0x4aa607c31d181d) (w 0x26d42184bff97fe 0x16c62449b58dde 0x1804070877098af 0x316612d82808ee3)))) (q (q (q (w 0x315e4298c570255 0x28bc5ffc87517fe 0x306e0718c1a98b7 0x217a62ec0710255) (w 0x2f245df88791772 0x1bc44cb843d0da6 0x28ec2184bbf8dda 0x214c17a82f9177e)) (q (w 0x317e6158c5a977f 0x31243a9805b1369 0x26d617a82f90c12 0x2172622cc4518b5) (w 0x10e4094842100f6 0x38c629812a98c3 0x26d442b8c6118a7 0x311443a881f10a6))) (q (q (w 0x30d442f49b598be 0x4ac0e0881e988b 0x316c4da85e90502 0x10c40638122936b) (w 0x31243a9805b0dde 0xbd417c8c498c12 0x317e10885a898b7 0x1d444cb85470a86)) (q (w 0x19f461a86090dbe 0x112422284bb021e 0xbe41bf82f70e2a 0x44417d8009000e) (w 0x1c38a89d4800f 0x11bc22e885f10b6 0xbe417b8c5b10ae 0x2624f8856800f))))))))) (q (q (q (q (q (q (q (q (w 0x11e4239837f90be 0x219c4da800710a6 0x11ec23a837e8dbf 0xdfe4da86df10ea) (w 0x23fa36fc5fb0ac9 0x21e425c85fb183e 0x127c42b84750dbe 0x6b460e471590ce)) (q (w 0x21e425d87e5126e 0x23f44cb89d5088a 0x1c5443a86090ea2 0xdfc43182f905ee) (w 0x6b449b87e48e2b 0x111457388790976 0xbdc47e899713aa 0x26d64338bed05f2))) (q (q (w 0x30762fd84750c21 0x178260fc64d0012 0x92c13f426584ca 0x186415d8c358bc2) (w 0x1be437f877911da 0x307c43c84b913aa 0x21d417d82f905ee 0x218c38a8871136a)) (q (w 0x1174093471586fe 0x307e38a885b13ab 0x114460f8be5189d 0x1c5442d845d083a) (w 0x2f9616682828e2b 0x2e6a5b4cb690c11 0x1c540044b9b87ca 0x217c23d8aee8e2b)))) (q (q (q (w 0xbe42184aef8e2a 0x2cb44154c1f85ea 0x11ec51d8c1e9057 0x217c41587230de6) (w 0x17ec42b837f0e2a 0x1c5442f8bc715de 0x1bce02d812a86ff 0x214a415c37f17fd)) (q (w 0x11bc23c88571892 0x1c5442f82f505f2 0xdfe415837f10ea 0x1c5601780390251) (w 0x20ae02880531789 0x4aa51dc38709f5 0x315a1b1ca6506c6 0x217a577c37f063a))) (q (q (w 0x219c32d88791736 0x214c2ff8c1d0aca 0x21d22b2c37f063a 0x15962b28aef95de) (w 0x11d42378c4510e9 0xdfc18e88530aca 0x11d415688748acb 0x6b42a388669737)) (q (w 0x11125e2c2fb05ee 0x2ffe17c82f70976 0x2ffc320844f10b5 0x2ee416d885f0fca) (w 0x92c3a5861910f2 0x2f144cd82830502 0x2cb438d88fd132e 0xab443a85fb183a))))) (q (q (q (q (w 0x159417d82f91736 0x19062ac89ac8acb 0x1f962378c53024d 0x49c07784a50f8d) (w 0x217c4da885b08ba 0x21c432088750fca 0x26b2320c81f0aca 0x1c43347e58a9a)) (q (w 0x21d41bf831d10a6 0x21c432088630fca 0x1f94577481f8aca 0x1594438864110c6) (w 0x20ac0954565903e 0x15345df88708c83 0xcb42fc8a2f10ce 0x159442b837f0e2a))) (q (q (w 0x262b280088fcb 0x2442f847b0fc9 0xcb46158a2e8fcb 0x1f9442d84690e2a) (w 0xbca196c56506fe 0x11f438a836318ba 0x14421b1c32d06fe 0x2c7c25788790c9e)) (q (w 0x1c6c47e8997088a 0x218c1978b2d0742 0x15941bf82f905ee 0x1f962fc8a6a865f) (w 0x21c43f28715065d 0xcb423e837f0d7e 0x217a196c36310b6 0x2f4a004c32d0012)))) (q (q (q (w 0x24433432d88fa 0x94c30082768013 0x1c1b58852865f 0x21d41bf81270246) (w 0x119c09540078012 0xdae043812a86c7 0x182443a437f88f2 0x10c437787530012)) (q (w 0x215c17a82f9018e 0x1e43380070aca 0x312004c4df0c85 0x152a09cc4270272) (w 0xb6c1424427835a 0x4ee09d829a8acb 0x1c2214dc19d065d 0x226c00a8011002e))) (q (q (w 0x3840788708865f 0x37c07587088d7f 0x67412a82728e2b 0x214e1188956903f) (w 0xdf41e7805306a1 0x12241c0495786e6 0x8440d7439f873e 0x14a24dac5430a8e)) (q (w 0x141a535c57b1796 0x19ba089c35d0226 0x1d32577c0cd01b6 0x1edc0088015002e) (w 0x10840748670965b 0xfbc1fb80148ce3 0x2efe14781e49737 0x7225e2ca310505)))))) (q (q (q (q (q (w 0x303a5e9c0330052 0x108c5d14bff8bfe 0xf9c0bc85068847 0x8941ea85ae9747) (w 0x29de2f78a76981f 0x49c54c80df0dc1 0x28f62088a3c983f 0xcdc57489350895)) (q (w 0x30ae2ab89ba926b 0x2032622c55d0ffd 0xb245d04c499496 0x61419b85469743) (w 0x314e4088c4f8312 0x11ec5dc4c57932e 0x31862cc854498b7 0x216630180fd10b1))) (q (q (w 0x14b2487c459121d 0x318e0c481830616 0x1f02632c49f1019 0x394633c8090952) (w 0x3dc6334c6981d2 0x6cc63486e110b2 0x263a633c2530502 0x30540f24c698592)) (q (w 0x20545008271032a 0x1ffc1298ba118ce 0x25164a28446982b 0x2afa627cb69189d) (w 0x9c255fc19d0aaa 0x2bdc2a24c6781e2 0x1564326860e95ef 0x6240c28c608c9b)))) (q (q (q (w 0x186425c863498d7 0x1804155881e98db 0x9bc15287c0903f 0x60c0c380c701de) (w 0x28cc637cc151002 0x201c3ff86b308e6 0xb344d34c719012 0x31d6037812298e7)) (q (w 0x49a63bcc4f1021 0x31dc40c8c7988ea 0x31c440486b318de 0x18bc5f7881098df) (w 0x15ec40b4c718972 0x1564594c80f1652 0x2e0421d4c778aa6 0x9bc06381190236))) (q (q (w 0x103c359818318e2 0x62460a88010bc2 0x12e41f285fb030e 0x194440d8659102e) (w 0x1c743ff8c770c1e 0x11b440641198bf6 0x1ffc63b86130232 0x2ca208cc5fb0e3a)) (q (w 0x201c4dd85570aa2 0x10ea08cc71d0232 0x20625c0c5ff063a 0x202408c8c71850e) (w 0x31bc3cf8c151002 0x31be143879e8233 0x19443078c770ffd 0x1c7430c881b0bf6))))) (q (q (q (q (w 0x31f60cb81d098f7 0x214c37081e500f6 0x96c12c81b30362 0xb3440a827f0506) (w 0x200414387ff0f3e 0x206430c881b182a 0x31fe404811918f6 0x201c2ad85551651)) (q (w 0x1c743ff8811189e 0x202408c8c7b1032 0x2ca656d811998fe 0x1ffa627c3a30a69) (w 0x314c4034c7b92ce 0x4643948c7b18ff 0x2ca440c84750bf6 0x30ac63f4c7b9012))) (q (q (w 0x2ca440c81190e52 0x1ae41604c2b9012 0x125c25181770d5e 0x31b447685070b3e) (w 0x200c0ea81d30972 0x1e7c3b9870d1026 0x11b440683e518f6 0x26ec40385fb0c26)) (q (w 0x202459488190232 0x206a0e9cc2b102e 0x17ec30781d30ca2 0x74e59488191012) (w 0x74c6298c45100d 0x2ca440c81190e52 0x17ec32c860e8233 0x2ba44cc8c6283a7)))) (q (q (q (w 0x1534403880f1022 0x9f20eac1850aae 0x298463246b984b2 0x46440a84a90f82) (w 0x18642f08ada9007 0x6240c388031036 0x201a401c1190822 0x206c40b880f14be)) (q (w 0x29840ea85530aba 0x205424f880d178e 0x1f0440188190306 0x31da0eac1190952) (w 0x20343a58bc70e36 0x6240c3849f0c5a 0x206408c841103aa 0x315c40341d59006))) (q (q (w 0x18b663b855d0e36 0x183a0eac1d50ffd 0x203431688038cb6 0x4642fc849f0ffe) (w 0x9bc315852e901b 0x1bc433a874b0e42 0x61c21886f50dda 0x305440081890306)) (q (w 0x196c23b86148307 0x60c185880718ca 0x203440787ff0c5a 0x305440080d70822) (w 0x31c408c81d50f3e 0x305440081d50f3e 0x60e23c8a328233 0x11fa0c3c0870245))))))) (q (q (q (q (q (q (w 0x7560938123010e 0x3192297c5ed0875 0x1854404862b88c2 0x46440585590c1a) (w 0x202a306c7ff0cb2 0x21ea316c119144a 0x46440586f58ca2 0x1ca438e8c76900f)) (q (w 0x201c40d85990a8a 0x6143ff862d1022 0x18b630688170312 0x18b4404865b18c9) (w 0x2b2424f8c48900f 0x151463585971036 0x31dc38d8811132e 0x6240c288070ffe))) (q (q (w 0x183440b81191016 0x18520c2c62d1012 0x46440588070c56 0x6160c2862d1012) (w 0x174c0c4c3c90b61 0xec194460d8b96 0x18ae212885c8077 0x3192316c3fd0a35)) (q (w 0x202c22e880908c6 0x2064143879f0232 0x1e7e60a8801030a 0x1f0407184a91011) (w 0x4ac4158c1f0dc2 0x202c3cf81271532 0x1dbc52741198232 0x206408c8c6e8dc3)))) (q (q (q (w 0x46660a8801030a 0xe52003c0070f49 0xeac623418585f6 0xe562fd8b7c85f7) (w 0x2ffa35fc0f50d7d 0x11cc60d476f88b2 0x1e963018b628f3f 0x27d23e0c287000d)) (q (w 0xacc62a47ff8bfe 0xe7e2b4839e9003 0x2f6a403c60316f1 0x1da400348098026) (w 0x202e3008abe8ed3 0x1b6a406c1e913a5 0x108440346db8992 0x203e25c8bba900f))) (q (q (w 0x261236dc3db0db5 0x1e5a408c3790072 0x21da409c835010a 0x10c240ac83500e6) (w 0x40c224481784ca 0x183a40cc3370832 0x1bc180481b8ab2 0x6a62fa802d0352)) (q (w 0x147c42ec3370a85 0xd642078868930b 0x278c3a888fd088a 0x23145ad48698eb6) (w 0x10e02181ae9333 0x105c4e9c103088d 0x1b0434f86610962 0x134a330c1190626))))) (q (q (q (q (w 0x1122269c6a10e0e 0x15f42944707866e 0x2e2a4fac5db0612 0xd8421b4a5f81fa) (w 0x4b21b0ca5f0876 0x94c42c4abf88de 0x2ca617e843a95b7 0x22c25adc32b0875)) (q (w 0x1ff25b1c4c10976 0x2d8e5b187ed0972 0x17d45bccc751651 0x180c3b8819d04ee) (w 0x2de23b8cadb01ea 0x180c13b85f504ae 0x48a5bccadb01ea 0xcac21d84210352))) (q (q (w 0x11cc07a86030712 0x4fc1c38b5a96fb 0x48a5c5c4210ce2 0x180c5c54bbb81ea) (w 0x180c0d48b289717 0x2f2c08e41a981ea 0x1f4c3ed87d50af6 0x13dc4164b298566)) (q (w 0x1f7227bc6530b9a 0x13dc25282b31652 0xe0c21d83a70742 0x4f416782ef16b6) (w 0x6a421086711716 0x214c5dd81c700de 0x2de40c58b7d1402 0xac415582b30ee2)))) (q (q (q (w 0x11cc56d80f50c06 0x180c4c1847508ba 0x31a4500413d81ea 0x4f609e88b917ce) (w 0x4f407a81c70251 0x73c61b81a88557 0x4b20d4c19d15b6 0x201c0d444f78386)) (q (w 0x6a607a813d09ee 0xaac0d481bb0251 0x10da0d4c13d01ea 0x6a413b82ab8bea) (w 0x4f609e80f50c06 0x6a61f583e71115 0x5400880170ec1 0x8442de44f78f26))) (q (q (w 0x175c5fb46718412 0x201e4958a4e8ee3 0x53c11081ff177d 0x20b60b58169029a) (w 0x2ca630f84c30c69 0x251608384cd1289 0x131608384c5088d 0x11e45adc36b00d1)) (q (w 0x130c264896a96f3 0x17c421d4b7d8232 0xe6c2834b8b8bca 0x169608c85a49777) (w 0x1992005c1190015 0x46420946658232 0x19be08c866e8827 0x19b2333c1190ccd)))))) (q (q (q (q (q (w 0x464352466d8232 0x1a9e08c86a68d4b 0x19aa351c1190d45 0x4640eb466b8232) (w 0x201608c880483af 0x1b1a4b5c11912d5 0x46460346c78232 0x46608c8aee977f)) (q (w 0x22ba577c3d912d5 0x1eb25e5c7bb08ba 0x2f2e5e5845b08ea 0x73a5edc0df10ed) (w 0xc242944be78366 0x11a43d54bf792d6 0x3ac43b4bff9122 0x2f2c5ff4c0781be))) (q (q (w 0xd542a34bff8c0e 0x1dcc38e851f0a5a 0x173260ac7750e56 0x166457b4c1b8b62) (w 0x1a640d74c1f8a3e 0x862622c6a31857 0xf942de42198aba 0x31262a98a2e988f)) (q (w 0x4aa524ca490e51 0x543a74c5380de 0x315645c80170022 0x113a62bc66f0701) (w 0xb40e54c63884a 0x33c3e64c65839e 0x8040aa4c6b81ae 0x29c42944c6f8406)))) (q (q (q (w 0x1a7c38184ac94e3 0x31de0d1853898e3 0x167c31a83b30b71 0x1d6415b8751087a) (w 0x31fe199844498f7 0x1b72041c4670105 0x2762640c4b70962 0xa0c13f89d98362)) (q (w 0xa0c4ec87869907 0x2766163864a8f0f 0xc7c07984730869 0x10d40158374990b) (w 0x41c2234c87863e 0x90c4184c89899a 0xb344704c8b91b2 0x14d401d8536991b))) (q (q (w 0xee2ba85710712 0xb2c4708b6311d9 0x10f421f82bb059a 0x1fda647c6090ea2) (w 0x30c35e4c91960a 0x1b7436583429927 0x2e1c16984f8992b 0x2e1e1c9838f11c2)) (q (w 0x31544558411101e 0x11ec234889b1112 0xe3c1c4847508fa 0x1fda407c2bb0726) (w 0x18644824c978596 0x233c15d8c8b120b 0x326655082cd11c2 0x14d264dc2871095))))) (q (q (q (q (w 0x15d42b8831d0bfe 0x267e2cc899e993b 0x233c15d8229191a 0x328643d889a993f) (w 0x183a645cc9f1915 0x23142fc82e30aa6 0x20c464c88dd1916 0x14162fc85049917)) (q (w 0xee2fc8a250075 0x191264cc58312d5 0x3cc55f4c9f8ca2 0x15dc2b98644957f) (w 0xd8e04383629947 0x1fdc0bc8a7d1112 0x15dc32584af09e6 0x3bc0914ca58ae6))) (q (q (w 0x9fc0a0889b0a7e 0x13e4492849f15f6 0x23746528bc50c96 0x31542bb8573193e) (w 0xe3c27b8ca30caa 0x141a0a0c3890726 0x18243ad87131406 0xfac0a08b2d0302)) (q (w 0x328c172865518aa 0xe4c1c7824109ee 0x20c412188d90712 0x15cc6458c9f11ba) (w 0xdfc44441418aee 0x7bc14486a68a7f 0x14ac5498bdd0702 0x1d944cb84890b0a)))) (q (q (q (w 0x1cfc39e820f0e3a 0x147c53c899f0af6 0xfa44cc899d0b7a 0x24e430a88890aa6) (w 0x159c1c9838f0712 0x249630c859910d6 0x7bc144848912d5 0x2a4c5ee820f0a56)) (q (w 0x147c53c857b0b0a 0x280e30c886b0ace 0x22ac645c33706b1 0x154c334803b060a) (w 0xee1a985750ae2 0x18dc01d8a031331 0x1d944cb843d1386 0x1cfc39e87410e3a))) (q (q (w 0xe241f4899d0b7a 0x18642cc8393071e 0x19a624f889a8077 0x222423b847118aa) (w 0xe3c1c489250076 0x145c45c47418726 0x16f425783d707d6 0x1d6421e82b7149e)) (q (w 0x18642cc86090ea2 0x17da3a0c74111ba 0x94c2ba8577083a 0x1d0447045758c06) (w 0x13dc12188d90282 0xe241c9838f0482 0x4aa3a0c2291062 0x2224492c08708fa)))))))) (q (q (q (q (q (q (q (w 0xe4c1c784f70076 0x14fa501c8d90712 0x1d6415b85bd07d2 0x280c46e865f0c12) (w 0xe241c9838f09ee 0x8a447088d90b32 0x50441882430482 0x2894334453f8e82)) (q (w 0x267425c8b6d1407 0x315444483eb0aba 0xe3c1c4865b0076 0x326a01dc5990726) (w 0xfa446288891016 0xadc56f85bd0af6 0xec46e86090eb2 0x238446c85990ae2))) (q (q (w 0x1d04172853f165a 0x90412184f70282 0xe3c1c482291062 0x178201dc8cf0726) (w 0x3ac09141418832 0xe264be86bc85cb 0x4a227bc0e3024d 0x7c4295453f81c6)) (q (w 0x15dc00441f183de 0xb4447440098ae6 0x29d2168c8fd087a 0x37c35e4741866e) (w 0x29d624c8b489017 0x20c24cdc99b08a9 0x6f40db4b498a9e 0x16422841bd80a2)))) (q (q (q (w 0x32961a784509947 0x1d0647e89970e81 0xd3a653c6a70e75 0xcdc4444ca980b2) (w 0x32ae23184791156 0x18c2656c59d12d5 0x203c1774caf8c32 0xec2e588d9119e)) (q (w 0x203e30a85710ae6 0x22ac1858337022d 0x22e423b84611112 0x226c06b88cf093e) (w 0x212c2fc85fb118a 0x203c3db89dd0c1e 0x127c45c480f8c2a 0x226a658c80f0cb6))) (q (q (w 0x32c63db8cb1135a 0xf9419b81130895 0x196c50188b89967 0x9c3304a03901e) (w 0x14a419f833d0736 0x147c08e8b1f17de 0x226c64e88c50af6 0x1c7430c886b0ace)) (q (w 0x32cc444872b0ee6 0x1bec4e187790e26 0x12e42cc8c6d0eea 0x280c4554661893e) (w 0x23644678cb10cc2 0x196c32c88e11172 0x72a330c80f0ca2 0x19b434d480f8316))))) (q (q (q (q (w 0x203c295466d936a 0x280e24b85a4901f 0x15dc4708b87193d 0x15644184b878ae6) (w 0x20c264ec66111b2 0x2fbc1f288890aba 0x32ce15987d89963 0x127c2578b771135)) (q (w 0x233c44483e517de 0x32c265ac57b0c32 0x15ec30c86610972 0x1944470865911b2) (w 0x32de15d89049963 0xbc265cc03b05dd 0x176c42e4cb39966 0x1dd437d872b11d2))) (q (q (w 0x201a65dc4b918da 0x1f6265ec4c102ee 0x32844554cbf894a 0x21ec3344ca1893e) (w 0x32825c3c4ff170e 0x233c5c385991976 0x19842ae8889193a 0x18645da8636970f)) (q (w 0xc2c08b4bb58b32 0x15dc1668c9e822f 0x294c45c4ca18ae6 0xa244b54b87970e) (w 0x12241078b5707c2 0x24142dd85b91526 0x1dac56b8bdd149e 0x1c844cb843d0e7e)))) (q (q (q (w 0xc2c294871b0e3a 0x166430c8b871136 0x147c2bd8ca111c2 0x154c2ae88c51112) (w 0x233c330886b0ace 0x22aa2b3c831193a 0x15744628cb51962 0x238433088cf0aa6)) (q (w 0x20c432d88b90ca2 0xd622b3cc9d0ace 0x49a330c529140a 0x2704527486b81de) (w 0x28161f085be9383 0x1dd42ed872b10b9 0xcdc2cc8a4f1382 0x2e1e02b834e96af))) (q (q (w 0x32ca64ec30b0861 0x328601d88b9094a 0x265c57481ad156d 0xcdc032835d0d9a) (w 0x2420488ab0f26 0x231444483d71942 0x172c467855b0a9e 0xec2b885730b9e)) (q (w 0x15dc50740098ca6 0x2464d4a0f8ae6 0x26418856711ba 0x237255bc55b1061) (w 0x32844258567050e 0xc2c5a488c49943 0xcdc45585751136 0x1d6c4f1835d06be)))))) (q (q (q (q (q (w 0x23741eb85cb0c12 0x10243c980650ace 0x15cc2e784031112 0x326c46c803b0ae2) (w 0x23743db88cf1942 0x2ce44554b498ace 0x129425c889b0fb2 0x1e4c0c08507093e)) (q (w 0x182431f83d7080e 0xec2e6856711ba 0x237464d85710ae6 0x12e45f545718ace) (w 0x326c2ba86688c7f 0x2374467863f1156 0x15c44448b398ace 0x197445c800911c2))) (q (q (w 0xacc65f457191b2 0x2459c88e097d7 0x2646c865d1172 0x12f625e85a30c69) (w 0x15c40048ab71111 0x2646c87b71692 0xcdc20b84c30889 0x25ac1508c708ae3)) (q (w 0x2ce620c8666956f 0x2a9e2838497154d 0x2d2608181090cdd 0x326e30e829f0c61) (w 0x283a650c619149d 0x32844708a0f8caa 0x18243a8843d119e 0x159c46e80091172)))) (q (q (q (w 0x147c1858a6a9963 0x226c5b98cbe9967 0x32c4143884b093e 0x32c63db856711ba) (w 0xadc2c0839b0b71 0x19543244cb58eb2 0x330625487d8997f 0x24144674cc38566)) (q (w 0x226c66182e70576 0x15d6004803b0aea 0x2cda662c2cb05dd 0x1af22b9c5730aee) (w 0x231442c829b01d2 0xa746618a931136 0x1d4c4bc876505ce 0xec26686090fee))) (q (q (w 0x212c12980091062 0x15cc4708619050e 0x12bc2b388dd0f6e 0x10f42ba40099962) (w 0xa1c42586090ea2 0x12bc3db857311c2 0x15d62b388dd1962 0x22ac2668c970011)) (q (w 0x12bc2b988e10aea 0xb2c64840099962 0x324c53d45758576 0x4ac54c81271056) (w 0x2b3a2bbc00908c6 0x32ac46747b78b32 0x6b42a448598012 0x32462cc8283166f))))) (q (q (q (q (w 0x32e432e88cf11b2 0x1d444cb843d0aea 0x159c46e88590c12 0x1f64254889a8aeb) (w 0x1bc35e80df01c6 0x15d40938a990256 0x15da2bac00900d2 0x242ba88ab16f2)) (q (w 0x283c45c45759172 0x173a2bac57511c2 0x2fac54745778812 0x159c46e803b1556) (w 0x17542a248598aea 0x23662cc8a4f1173 0x23842ba84b910b1 0x226c0778c3c90b3))) (q (q (w 0xae431f849f1112 0xec0f181dd05ce 0x233c47085750012 0x159c46e88591062) (w 0x15d42b388dd191e 0x283e03d82e490b3 0xae441889790712 0xb3427c8aff05ce)) (q (w 0xe3c0f181dd0ae6 0x13fc004803b0726 0x77642c8575087e 0x78e10782130a89) (w 0x1f6227cc02f0651 0x1af442cc7f71452 0x1f40bc817f014e 0x20c092879300e2)))) (q (q (q (w 0x241c781e108ce 0x4f433440838aea 0x24418857509fe 0x3645d18858824b) (w 0x226c3c980a70d7a 0x117403d808100de 0x20c09381231112 0x15d4004838f03c2)) (q (w 0x119c5194083818e 0x5fe6128792814f 0x141c053888907ce 0x31c00485750106) (w 0x23141988ae68107 0x24233855508a2 0x114422e866883c3 0x62c0e881e11952))) (q (q (w 0x265c389808304de 0x1d743a8875b0cea 0x15d401d838f0c12 0x9fc12581ad124e) (w 0x233c0d9838900f6 0xaec0ee88ab0506 0x20c4092884b0012 0x23820f0c56711ba)) (q (w 0x9fa334c2cd1556 0x21661258a0d191a 0x5fe3fb8ba302fd 0x20c05382cb1112) (w 0x20e0048575018e 0x3cc3ec84a11135 0xa0c0d9838901d6 0x223ecc0090aea))))))) (q (q (q (q (q (q (w 0xc431548c586c6 0x28fc65480b308aa 0x2e8c3c980810392 0x13ec3fb88c51112) (w 0xe3c3ec82cd0596 0x15d427f803b0726 0xc63ad87130012 0xe241c9c07b0245)) (q (w 0xe2600482830366 0x22241c482cb02fd 0x9bc0c58031014e 0x19d400485750106) (w 0x21643ad87130eba 0x7744558751087a 0x20c4092884b03c2 0x159c30488dc8063))) (q (q (w 0xaec33440318062 0xc414e803b05ce 0x2382018c56711ba 0x3ac405403b8982) (w 0xec3fb40838012 0x12bc2ba857312f2 0x115201dc0310106 0x1af42128083869e)) (q (w 0xec091807b00de 0x774455838f06c6 0x20c40048031095e 0x1174516403b9982) (w 0x2401d889b014f 0xc425781dd1156 0xefc1d985bc8013 0xee64a84488063)))) (q (q (q (w 0x2d24337833f0891 0x11141dd8942824b 0x15ec56f417f8992 0x18c20eec759056e) (w 0xa2c12841e18b0e 0x10145cd890284a3 0x5ac28b8649026e 0x24273865512f6)) (q (w 0xe3e30e86308713 0x235a202c6630ff9 0x4d40b345678b72 0x1f8c49e88508ae7) (w 0x20f41c488508aeb 0xe041dd83331286 0xe2642482f70932 0xbb617682b515f9))) (q (q (w 0x130c26484a70701 0x3b415988728c57 0xc341998c568cd3 0x236456e897e8d7b) (w 0x9fc1618be08f27 0xeec2dc47d98012 0x188459347f78762 0x9441dd86d88c43)) (q (w 0x2d3c2ec8a0d0c6a 0xcdc36c818484a3 0x24163480b8666 0x129c24c86dc858f) (w 0x212e32a8c409063 0x1af618383390d79 0x216632585ef12e9 0x1122444c2cd0c8d))))) (q (q (q (q (w 0x19f41dc84cb021e 0x104408c800b0702 0x2e06680db000e 0xb3a087c00903c9) (w 0x244f241198012 0xb3e00489ee83cb 0x272a157c009055d 0x24500467d8012)) (q (w 0x22ae0048a689137 0x2a52462c0091505 0x2452848cf8012 0x23860048ac691bb) (w 0x2bd2481c009130d 0x2416a49878012 0x46004801085ab 0x2722432c00910c9))) (q (q (w 0x2400a49c98012 0x5e0048016802b 0x2e124e5c00916dd 0x244ef49e58012) (w 0x27be0048b6a93bf 0xa4a290c0090a41 0x2453042938012 0x214e00488529403)) (q (w 0x30ea416c0091059 0x246414a0d8012 0x276600489d89453 0x9c2004c0090f0d) (w 0x197447047879136 0x1d7a51fc7db1467 0x180447c4a518022 0xaa60f882a891f3)))) (q (q (q (w 0x256a293c6290a4d 0xa1c3de495b8566 0x29a611888aa94c3 0xb3432a82ef05d6) (w 0x2a3e0d68ad69507 0x19741218acb130d 0xbc415882c6952b 0xb1c1754ac785de)) (q (w 0x2b1c11882371136 0xbc415a82c6958f 0x8dc15c4acb85de 0x19545634af58c4a) (w 0x2f7c15987de958f 0x31c3de88cb01a2 0x5c00a8a5081a3 0x6642c6853694a3))) (q (q (w 0x27c44294afd8a9e 0x11fc0934aff85ce 0x2dae3298c72964f 0x14e2018c2290061) (w 0x2dbe2a781990b1a 0x134a5c2c04106b9 0x1ec0e84b45968a 0x214c1734b9b8652)) (q (w 0x214a5f0c11917bf 0x2fae17882eb0586 0x210a4dacb3f1369 0x112259fc7af01ae) (w 0x60c3e543398672 0x30ee28f852c984b 0xa0a16ec2dd1511 0x3643d142d785ae)))))) (q (q (q (q (q (w 0xb5206cc9e90f36 0x156c60c42d585ba 0x9142ad81ce85bb 0x2a262bd853093d3) (w 0xb1c0044c3d8316 0x310605180b28013 0x127c4218a831039 0x31ce57584a90f8a)) (q (w 0x31cc641c2870f5d 0x61c4144c8d893e 0x1d3a0c3c43f164e 0x61c593c0df01d6) (w 0x181c21482cd12ee 0x12a43e88829191a 0x303c3254187893e 0x28043e14c8f82de))) (q (q (w 0xbba64bca831927 0xb345f5888915ea 0x31cc12e8c970caa 0x2bd60c38c93095e) (w 0x2bd219cc10d0671 0xc42024af58952 0x28cc472887909a6 0x30f41384031917e)) (q (w 0xacc063842f01a2 0x1f62068c4a90fbe 0xc4408e819103ce 0x214412984110a4e) (w 0x18040ce89f2880b 0x17640f78630987b 0x15ec08e84050322 0x127c45f8a3311ca)))) (q (q (q (w 0xacc61e88cb0622 0x20dc42884a90fbe 0x1044068843111aa 0x1d9438e86ef11ca) (w 0x208434987510ea6 0x18243ac82b70062 0x122424f88bf1466 0x1f7c1598879094e)) (q (w 0x2bd441b88510952 0x9c40ca87d88063 0xacc01880ed01a3 0x94c25487df106e) (w 0xa1c018caf510a2 0x4d44558520880b 0x5bc0b581b1178a 0x134c58b8283075e))) (q (q (w 0x134e43c84af0ffa 0x14864a5836b111d 0x199c085870711a9 0x104419c8879061a) (w 0xce400584308d27 0x1d4437788fd0d26 0x20c429086090ea6 0x10143de84d30996)) (q (w 0x21e441b84890822 0x12a43ef849f094e 0x2f7a005c03115ea 0x8dc5fd4031826a) (w 0x5c00a80188673 0x8dc00444058022 0x132e32a82cd05de 0x1d32269c1331059))))) (q (q (q (q (w 0x1a4e3cd80e501ee 0x1ec03781330ebd 0x2502410c123105a 0x104430487510f92) (w 0x100c2ad85d0905b 0x18244d584449283 0x26ae11b82ee9297 0x2bd60838b1704fd)) (q (w 0x61c265c4cb00d1 0x195416689aa830f 0x2f16161810e9357 0x2a940838b1704f1) (w 0x1ef414387bd10a2 0x22fa5efc1870016 0x23525fdc187093e 0x1484208894b066e))) (q (q (w 0x2f7c5fd84ff0016 0x1baa005c187106e 0x10bc537418792f2 0x1ee42bd8a93053a) (w 0x1e7414d8a950f62 0x342290c0c70f5e 0x1f54068c2530566 0x104417b862b024a)) (q (w 0x32c063875111fa 0x1d9429084a901aa 0x1d4c03486190e3a 0x2c266849f0c12) (w 0x18ae5a4862a9297 0x18ac3b4829b0559 0x148406a894b0892 0x133424f80690822)))) (q (q (q (w 0x1d4c3b2871d0c32 0x2c304875111fa 0x6e413e42ad818e 0xacc34982710cc6) (w 0x1e6c12989790596 0x94c3ec45218f3a 0xaa23b4c271032a 0xaa628f89050512)) (q (w 0x2c0c3ea87d31526 0x18643e88a330536 0x1d9438e806901a2 0x1b6435b8751087a) (w 0x1bbc208843105ea 0x18243a984a70992 0x34600584a90986 0x90c39a81dd0e89))) (q (q (w 0x25e433186e70452 0x18ac01d494b987a 0xfc3fc8a930552 0x1f9c519830b0622) (w 0x30f44a587ef0fe2 0x104415980e501ee 0x23f43b2871d00d2 0x1b6435b8751087a)) (q (w 0x1d4c25384c905ea 0x133426186190c12 0x8a40ee403b8016 0x77661e86630fa6) (w 0x226c154c1b115f5 0x28cc58187d503ba 0x34401d87d10f7e 0x104421880690a42)))))))))) (q (w 0x127c30487530dde 0x2c15684a9099a 0x53c09a8be08077 0x2bfc15488aa81a3) (w 0x1f8c25487c50596 0x133425780690076 0x3b8016 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,548888),(4,17114169513),(5,567520080616415317),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(24,7010609517658979410075),(27,1098981675319574661),(29,45943645734855539493085236),(33,161631296610313),(52,168),(58,86321931624581),(65,8191322758109472555142),(75,69218567184781239748165789),(83,122060220833945),(104,6936750483770103275668),(108,810733705034899477),(125,959366236432547868),(135,12483674284),(137,7140220298471078672558488222375959),(139,30528587061584317322043412),(140,12819202207),(142,1603340847884836900),(146,8296352310013454361379438493581316),(156,986386185466314899),(157,75564874335441879278280851),(158,1008923426667438233),(160,15385134050510213890067),(175,115758115495227372037423126),(191,14094852773211485651023),(193,1013420428419604628),(194,222108194734179),(195,7379458825241819643976),(196,139654017458350),(200,1315079681447600132),(201,1315106069726666756),(212,1080973868241920017),(215,161631296610310),(222,97318457368713),(233,136905372795093),(234,74961665921338910543388820),(235,1769972931565568044),(239,103915929854108),(240,1711434935388569645),(241,1612345298024652847),(242,140749300818077),(248,1603336999258267693),(261,1720444884831576111),(266,2097327),(268,1121530462063894697),(270,122058542743711),(271,131957436039335),(296,63473212897509327714118340331534966802),(306,126035018141776923609833493),(312,103366241058964),(316,1556661),(329,1153024870847832212),(330,141304090280127),(331,1099002567986733211),(332,1711434936193818669),(333,125906229469332),(341,1098997070629855380),(343,103915996954781),(347,3481969),(355,17114325164),(359,77380144857964065150337196),(360,124826276812127629019258942),(362,1153061707238965407),(363,11745411231),(366,77380144848953015792959657),(370,86321931550853),(374,77380661380303427791478941),(377,80273342496835),(381,16108069005),(382,108311694327940),(383,109411205955716),(384,116008275722372),(385,124804368744580),(393,11953868503918762827780),(394,11953940565911115702276),(404,954875284611965060),(405,1026932878649892996),(406,136904567234713),(407,981901280825409620),(412,104465215856797),(416,12027664488512367419398),(417,12027736546106405347334),(418,12027736550504854511622),(423,113263121064070),(424,117661570228358),(432,73752334255334215948607622),(433,118210990252185),(437,118760746066073),(445,8560262142083443769477),(447,123708548391065),(448,15053020595190753755202),(450,112709740839044),(452,37272551500556646808185946469074131802424552775732),(453,113809252466820),(455,208914457526331),(456,120406322233476),(457,92919001415813),(458,136903627808916),(463,1837528577726857282),(478,68629144009654251201440942259461283910),(480,968384434159108228),(481,128452427041132916653998094),(502,2271892346101135253292025345753104),(514,981897982155915292),(521,262468981064678267941168398340),(522,118211594469471),(525,14757800630218742456338),(529,1148538315999994054),(531,13208620918393862373446),(538,118761551593620),(542,3383679),(585,1148538315596882077),(601,119688342092277903713206338),(606,14093884496543895789647),(610,12617982821817683009561),(613,2089185),(617,999886538987962515),(618,2555846082063747991168796903096350),(635,118761551241363),(636,954875284611965065),(642,136904567349449),(657,1868003),(659,15237501552774313713714),(663,1130537661184376980),(668,1062977070777794724),(671,972894627769245832),(690,140199679279263),(691,13577884562641187070032),(696,12618144960200965808201),(697,855786744209186958),(698,810745797917704222),(699,77380144857966263972266129),(706,1603336999258398793),(708,13429734148748914294828),(713,131957301805228),(714,130307430383788),(722,314470321470415540720478142508),(723,14905473675745324285998),(724,13503584177088541343790),(725,13503584176538181550126),(727,131957436039342),(728,139654017433774),(740,9445818464107210014801),(752,1878068121400131634),(774,77380624486822979772481710),(784,1720444882952609823),(787,139654822838458),(790,1153054010859258061),(799,4686017986908497043529),(800,118761685459079),(806,1148554810553671849),(816,32644723813294625893433412),(818,1769950938648330244),(819,1787965337157812228),(820,1026920232118362265),(821,1751958533056086060),(822,886396201584064480235101405188),(823,1842008532686258180),(824,1657386790648406055),(825,1932097572764778528),(826,3547445),(827,3137845),(828,3252489),(829,3252501),(830,73753330478608783041462468),(833,2892057),(835,3547417),(838,3547423),(840,3252517),(841,6678405983748827086872),(842,3350821),(844,3252519),(846,3350823),(847,14352044320389790793794),(848,14499618272979467206722),(849,1783483730447679532),(850,1819512527466643500),(851,1842030525603495980),(855,14794766178158820032578),(857,3416373),(858,936841640957542536),(860,12752216230),(862,2150158273491421285300415744196626),(863,815235655193903188),(865,3252549),(866,3318085),(867,2804229396311583113222),(869,3252551),(872,3023177),(873,3481929),(874,1932088225506574344),(876,14942340130748496445506),(877,15237582624165011775561),(878,14610298737421724516418),(879,140204444418261),(880,13245334269153927553118),(881,80273342496875),(882,92368775725188),(883,1026900988382969956),(884,122060220833993),(885,900800198816596040),(887,3416405),(889,14496768009),(890,140204444410069),(891,2924887),(893,3449175),(895,3514711),(899,12618036865013211799574),(900,954843394345042004),(905,3514721),(906,7822126636516986896468),(908,1143994578694602878),(910,3416421),(911,196271013724220),(912,3481957),(915,3121511),(917,3449191),(918,3481959),(922,1080944183911415920),(923,963850593599782998),(928,15237474527328594370598),(929,3023201),(930,80273342496870),(933,1860053722890649650),(934,684627416702812184),(935,1008886589873487968),(938,3121273),(939,140754602934462),(943,810728206269186100),(944,657604719426961424),(946,3416445),(947,1117012568181407864),(948,103366241099924),(951,125908511531209),(952,14093884491595489370191),(961,136904298971352),(963,99517480599700),(969,14094924830807268581470),(975,1031441426146336915),(976,1098997070630109317),(978,968391031027835037),(979,544988887534665760),(987,108203546837467421943078950),(992,8120721461),(996,900818887359651892),(1004,1458348),(1008,1121515068766961797),(1010,136904567431369),(1011,711649014467035166),(1019,1657386792527716423),(1023,1031448024021876937),(1024,99516339667097),(1025,136905574121697),(1026,983027757818548728225922727940),(1027,314473646385412920766806753312),(1028,118761685844115),(1029,2150183035919168982243682177048642),(1030,1711563578248929325),(1031,881483432162743517769810878562),(1032,574473094970082794893888102536),(1033,1117003217701371920),(1034,9150490364358582894712),(1035,8458606640825314068308624958464037),(1036,12618036865012607426579),(1037,1153058410181042345),(1039,125906632220841),(1040,549699785340307155944584937524),(1045,118761685328007),(1046,60452932353585231971393588),(1048,1783483732259881026),(1053,1080962875139153972),(1061,140202833739935),(1065,12483698857),(1066,9371972920119111884869),(1068,140203706269886),(1070,13208364209366475923529),(1072,140754602934431),(1074,17181409425),(1076,7647072599696611569513285185773638),(1077,118761551274137),(1078,792713258406576209),(1079,14315051745353585434628),(1081,8412562073858579079316),(1083,1116972980930379896),(1085,140754200223957),(1092,140754603163870),(1101,12685058222),(1109,12685000861),(1116,1612356293946564646),(1122,17181311133),(1127,1153023770866458769),(1132,115465624213973144219402278),(1134,140753663131807),(1136,17181843637),(1140,12618036868861838114889),(1141,846776247090651269),(1142,210015244501054),(1143,1540282755446382614),(1144,140202833805520),(1145,34156213174253781957345348),(1146,108313439240333),(1147,12618009843414641926169),(1148,1031423832416821401),(1149,9408812373322977894601),(1150,3383639),(1151,60450460408816211336028227),(1152,16040476847),(1153,105015844151461),(1154,1720444884228038718),(1155,8043492071200085131404),(1156,1540282755446104086),(1157,3137917),(1158,123709488226505),(1159,968391031363379333),(1160,3121521),(1161,1612349146651205702),(1162,1121515614495211592),(1163,977347095474798616),(1164,1121515614495309896),(1165,977365239832772680),(1166,977347096280104984),(1167,3137913),(1168,1544781406935744532),(1169,12950091770787864870978),(1170,136902687924377),(1171,1728702),(1172,29319919505397767626555414),(1173,1724931989905735712),(1174,140202833854680),(1175,977365238222061640),(1176,977365238222078024),(1177,1540285504695230534),(1178,31133566520765789206003734),(1179,17114120351),(1180,1153058408301666473),(1181,107606942186582415551791124),(1182,17114218655),(1183,73753182891143743537709225),(1184,77380144857960215047700649),(1185,210015244632158),(1186,115465033918161135172050969),(1187,846776247359185044),(1188,9002984002601856114889),(1190,210015244632126),(1191,999917878962102407),(1192,36876406957859438825275430),(1193,118761685925959),(1194,689132662241525788),(1195,72241877984119475637133508),(1196,972894631259349140),(1197,1153054007906082973),(1198,1153054010859258057),(1199,8006589573650897764380),(1200,7379386762146062336052),(1201,1724940787072729168),(1202,3023207),(1203,1121530462131003561),(1204,9150274193224595308596),(1205,262470492037476332793191841836),(1206,11946762375),(1207,1098995419684708499),(1208,1458239),(1209,140754602557599),(1210,2089138),(1211,12752068743),(1212,11342700679),(1213,140202833338510),(1214,1556627),(1215,14093884491596093440062),(1216,2007206),(1217,134153036538004),(1218,13208364209366677250121),(1219,140749300924575),(1220,2924885),(1221,972895731106521223),(1222,7969952819276588228755),(1223,12752117929),(1224,1098995420221563028),(1225,1085495064887853192),(1226,3449209),(1227,3383655),(1228,1026940575633997924),(1229,122060220711078),(1230,4685981961959567392816),(1231,4685981958111746310192),(1232,139654017376430),(1233,1126021967331434643),(1234,1044934630963486856),(1235,140753663148201),(1236,1085478022457639048),(1237,140202833453225),(1238,136904768659609),(1239,1873559574641508400),(1240,12617900199),(1241,1157562007659987028),(1242,13209192871697911955479),(1243,972863841443577989),(1244,8560320698775009566884),(1245,136904768659657),(1246,2271904730338006202848682145497134),(1247,32644723813297375276466196),(1248,314473646385412919117069566022),(1249,3449161),(1250,29319919473868721810046984),(1251,29319919473868721944264712),(1252,12483698833),(1253,140203907727537),(1254,8855504636049311998088),(1255,140203706269855),(1256,11990861078954968186946),(1257,12617996332616565071891),(1258,118211795427476),(1259,1603340847750471748),(1260,1148555359906676908),(1261,1531278304836354068),(1262,140754200363189),(1263,17181843613),(1264,140204578291884),(1265,3514697),(1266,16174760113),(1267,12987016787982039646225),(1268,8892235959972979155080),(1269,140750106255527),(1270,140754200363237),(1271,8043748802220925706372),(1272,999903583431549085),(1273,134153036538020),(1274,13134590742770001485897),(1275,846779544954445964),(1276,1099004215777730733),(1277,9003056068993060470853),(1278,12101573072442572193860),(1279,14021128836867009577020),(1280,17114603677),(1281,314470321470447065917869735980),(1282,13577312604386918735920),(1283,1098977826827509908),(1284,198092471764557110219083251720),(1285,900799097895395409),(1286,103365905580191),(1287,92919269892229),(1288,1482815),(1289,8560320698775009263749),(1290,1148555359906676895),(1291,2007230),(1292,846764151657365651),(1293,936845489248256009),(1294,7674638263315883761806),(1295,7379409246058533036055),(1296,314470925933311835585707712529),(1297,117108659953811),(1298,136904768676053),(1299,279803768798001336046537932822),(1300,12752093353),(1301,1153058409375408281),(1302,122060287959253),(1303,136904768790744),(1304,113260906021007),(1305,16175079605),(1306,1855527031841275972),(1307,134705074340055),(1308,4685981960860659859504),(1309,9371954918370355814558),(1310,31133566489239492302766102),(1311,1013409432430575644),(1312,103367843513964111937658905),(1313,1612349146651058246),(1314,15237506057473788264470),(1315,140754200232117),(1316,108504818994115355989278773),(1317,1153058410180911319),(1318,12101573059248230899720),(1319,14093884496544566927454),(1320,981897982156111924),(1321,140754200305877),(1322,16711950549),(1323,16443228326),(1324,9445813961054250926224),(1325,136905574064343),(1326,136904298913973),(1327,959376134184804486),(1328,1143997876692525109),(1329,1013430327178879174),(1330,118761685827731),(1331,140204511600855),(1332,103915728478365),(1333,544997684097597508),(1334,13356122247),(1336,32644723813290777401393160),(1337,846771848775704724),(1338,11953900031864933490692),(1339,17181925551),(1340,4685981958111746195494),(1341,8302007728900404740233),(1342,4464621025928227135520),(1343,972895731106332840),(1344,4685981958111746293798),(1345,140202833420445),(1346,1612356293946564678),(1347,1153045214162165961),(1348,1603343596529418276),(1349,9445818456959042117839),(1350,1153045214363582679),(1351,1612380483202375781),(1352,972888030967963781),(1353,1711434936194211900),(1355,1458215),(1356,14496768133),(1357,1148555360644874430),(1358,17181409439),(1359,4464575988282216226838),(1360,3137657),(1361,544987237797478422),(1362,544987237797502998),(1363,1010265461698437987236542169120),(1364,17114218662),(1365,69827109306430),(1366,123709958054101),(1367,103366240018453),(1368,1080980467325198420),(1369,572023678968512543),(1370,8855401035659521876039),(1371,17614218278326683267950884537697157164),(1372,7969952822025031950489),(1373,136349911810133),(1374,124807187701924),(1375,1013427024415490181),(1376,12101573059248096681992),(1377,124806717800596),(1378,17180385341),(1379,140202833518761),(1380,140754603122926),(1381,140754602557597),(1382,7822131125819338842196),(1383,13208364209365737611302),(1384,1031423832416747653),(1385,1482927),(1386,12101573059248096747537),(1387,1612349146651205670),(1388,1148541614534877394),(1389,117110136447109),(1390,516135),(1391,13577375657532561612848),(1392,1148555358832672879),(1393,12987016787982039638033),(1394,14899601567),(1395,1612345298226036774),(1396,13208332683068834390054),(1397,2089141),(1398,9445881514498905718956),(1399,17614238560735380151456110419145769004),(1400,136904298922165),(1401,792725353370058887),(1402,801710008743174167),(1403,38387453520385336395939878),(1404,1153061708312854694),(1405,1360031),(1406,9003096601389706879145),(1407,8191210156021677023389),(1408,9261364533069014925476),(1409,131951865233493),(1410,1720444882482872351),(1411,125355601207437),(1412,136901815607460),(1413,64079746868077093224218708),(1414,13577312605488041033805),(1415,1116994974048518160),(1416,1458335),(1417,1482911),(1418,136351589531678),(1419,12818825246),(1420,999903581552386183),(1421,7268733317656396030084),(1422,136904298897589),(1423,13208440776058035019846),(1424,108208011336856023962886245),(1425,7674750854955835465861),(1426,6494033123002691993736),(1427,8264848494286016135264),(1428,1720444884026613847),(1429,3137817),(1430,981897982155882520),(1431,25502244924),(1432,1711437684973281340),(1433,114856365533520330727522364),(1434,1117024664017141936),(1435,1612380483202375750),(1436,14647106653327127003140),(1437,195720251220004),(1438,140203907596469),(1439,8264952076524132671509),(1440,1612345298225864751),(1441,3088741),(1442,3992004910464269970325055974527337174386884638),(1443,129660762533411989328805913),(1444,15089828501747556081668),(1445,1603340847884836932),(1446,140754602655920),(1447,210015244607582),(1448,1612345298225651719),(1449,1098996520874180756),(1450,115465402853049207104331808),(1451,38387896287281850478157897),(1452,12101501001654058819601),(1453,14497161369),(1454,572023679639601183),(1455,1697897196391268360),(1456,122604070314046),(1457,1144031963700273247),(1458,195720251220036),(1459,1720444884026376251),(1460,2941049),(1461,17114734761),(1462,981902380337037398),(1463,1085493417432424617),(1464,12101519016052702380037),(1465,14295670941),(1466,2089205),(1467,136904097587413),(1468,15101141145),(1469,122060220711059),(1470,2576128491667288936085707345477676),(1471,227057674731582),(1472,1031441426750709908),(1473,1657386792057962544),(1474,12101424440460527722503),(1475,113263121064079),(1476,122060220809287),(1477,124808865546388),(1478,70125667467949770584162437),(1479,73752444949314404689027219),(1480,131957436039359),(1481,711638567697113118),(1482,12027664488512367419431),(1483,1612345298024800335),(1484,14462814868921438027822),(1485,4706043976286440924873786215661721),(1486,936845489248256133),(1487,12986944721041146249247),(1488,11946811561),(1489,12986944728737324982289),(1490,14094924830807268581446),(1491,2891897),(1492,136905372795096),(1493,136905372664009),(1494,12986944728737324933137),(1495,1556519),(1496,9445746397715736682697),(1497,77380661420845721116459182),(1498,4685981958111746310204),(1499,972894630990553221),(1500,1148554810553540824),(1501,1585320401457225760),(1502,1482918),(1503,465523892125557326400555437718122614956036),(1504,16040575151),(1505,118759403790489),(1506,12819218604),(1507,136904768757913),(1508,115465624213973144219344969),(1509,977398225181523992),(1510,1148554810352271576),(1511,17181958320),(1512,7785431306752970793092),(1513,792726454290980997),(1514,279805582297411222430007156758),(1515,122608969900166),(1516,7969961829224555274374),(1517,74959193782878819228614776),(1518,13208377720165357969481),(1521,118759403757715),(1522,2089126),(1523,1044931881915711623),(1524,1458351),(1525,17181409449),(1526,3375225),(1527,38387896287284599861264464),(1528,1720444882952626235),(1529,2056382),(1530,959370086871089300),(1531,3969679664935280474793129573946818688950059052),(1532,105011884269662),(1534,118761685950662),(1535,1121515609998917656),(1536,97868213190790),(1537,131957436178606),(1538,12618036868861838041110),(1539,9150292209824074612856),(1540,999914030134444191),(1541,77380439978843247753101464),(1542,33249260510085932839911446),(1543,16108085391),(1544,1031423831812767891),(1545,1855527031841275912),(1546,115758447712288025130352676),(1547,272377941692732534111579848712),(1548,77380144848956865694474416),(1549,628946386445513113324024627374),(1550,140754200207513),(1551,38387564200851427920691238),(1552,118761685926095),(1553,136904298406036),(1554,68008313055465469347692572),(1555,1121499673456427156),(1556,1724939137335443526),(1557,218256145440774),(1558,9445881521099331322062),(1559,136903493492905),(1560,1121530461124108441),(1561,3506297),(1562,1878105506406219858),(1563,8560081976655523029127),(1564,12987016787982039588881),(1565,1603338098971279396),(1566,125906699329705),(1567,1013431976446238921),(1568,6494042131301458346120),(1569,1098997070629601427),(1570,3910970977696532979718),(1571,13577312605487772540976),(1572,136904567357609),(1573,131957301805245),(1574,122060489294039),(1575,73753035317191154398240964),(1576,1121528813467664553),(1577,118758598451335),(1578,1008926177124515936),(1579,262470492037476332790507159556),(1580,1360019),(1581,1148554810553540761),(1582,118760745934983),(1583,13503584177088541343783),(1584,13208440776058034995238),(1585,122060287959187),(1586,1044931881915957381),(1587,846776246755074181),(1588,1433769),(1589,954848886466486293),(1590,1720444884026662999),(1591,130303739011220),(1592,262472305868963647901279993884),(1594,92919001415815),(1595,8707908163811694452869),(1596,136903493099668),(1597,13909417055807471452239),(1598,8560081978854747472005),(1599,12617996332616565514313),(1600,119687567288493311217205314),(1601,1008889887535661109),(1602,117111478493317),(1603,7969952820925856006277),(1604,12618144951404268347417),(1605,12101528030949210136644),(1606,1148541060483326037),(1607,9408965509455009005727),(1608,13208724510531811860550),(1610,2150187984958800258232302042628102),(1612,2292182188181057955849465059819566),(1613,208914457518133),(1614,12544240880419607224340),(1615,1148555360645005502),(1616,1720444884228038750),(1617,972895731106242695),(1618,7969961829224957935750),(1619,1652879341253935148),(1620,113263121064103),(1622,18777597050402363529304283675741339692),(1623,208915732987964),(1625,4464621029227231879241),(1626,207265526038605),(1627,1720480069539733607),(1629,4685968447312595968073),(1630,314473646385412920765866827801),(1631,1148548761964495038),(1634,17181311135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722917,get4 s2722917 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722917 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90c2ad89571281 0x7765088aaa829f 0x612154c03b0016 0xa2c293874b0a82) (w 0x10f431a8bf1071e 0x150464a428b8c32 0x42c12886bd0e96 0x1aec109804b0582)) (q (w 0x18d41dd82f50db2 0x104447e8445087a 0xbd41dd86d90516 0x10f421884450c6a) (w 0x1264377876511fa 0x2a943a98751094e 0x104430c8aab0c12 0xe2422242518016))) (q (q (w 0x129c47e843d0fc6 0xaec3a881071692 0x10445558609154a 0x1e8c06c80d51072) (w 0xec154884304a2 0x28fa01dc00b093e 0x18c43e887d30af6 0x1da414e82b30952)) (q (w 0x1d9430c84b90536 0x256a145c6090ea6 0xa2c005429b8cba 0xaa6405874a8517) (w 0x3c400c89790f7d 0x12a414580ed01c2 0x742145c00b099a 0x67440f855510a6)))) (q (q (q (w 0xec1458068855b 0x48c0d881bc8517 0xb2c14181bd85ce 0x12a441087c48583) (w 0x1a426687e3095e 0xc46145800b0076 0xbac17882370231 0x37c4bc875e8713)) (q (w 0xc4425487c501d6 0x2c266828b0fc6 0x26a2145c03b00d2 0xb245e243118366) (w 0x9c40e182e68a43 0x1b6456085a68387 0x1dfc24c842f066e 0x70c15984a912be))) (q (q (w 0x16c04083bb0426 0x48c09384451286 0x129c47e843d13c6 0x182415d87510eb6) (w 0x2c2088aab04a2 0xa2c24f8111000e 0x9420e1c0690076 0xa2c0e18251818e)) (q (w 0x149e2bc8a708387 0x181c21f842903a9 0x169c0c1882c8b4f 0x70c034803b0516) (w 0x317201dc28b04a2 0x35433741c388f2 0x168431b42518196 0x169e26986ea8517))))) (q (q (q (q (w 0xdae3e5895f06d5 0x104430c84990551 0x1ec2d342a985ee 0x60c61287e90246) (w 0x19744ef418398ea 0x4644f8810e8b4f 0xb2c32e89a68c57 0xb2c4558afe8cc7)) (q (w 0x1aee57287db0d6f 0x1f52018c8ab0061 0x5ac0d680310f6e 0x1aec57282cb15f6) (w 0x18243a889970cc6 0x1aee257800b0952 0x60c07580df030d 0x1aec1bf84a906d6))) (q (q (w 0x2c26684b9095e 0x60e38387f281d7 0x169c3fc8ba50fe5 0x133420881830886) (w 0x1d4421e899711fa 0x1fa20c1c00b0c12 0x12a43df818306fe 0x3ae075800b099a)) (q (w 0x1f440ea8979164d 0x181c21f84290952 0x12e426680eb0fde 0x93c15440eb8016) (w 0x60e18582f50d7a 0x1e6a0c3c2870e99 0x16ea154cae50d6e 0xa1c154436b8b42)))) (q (q (q (w 0xec07584a9095e 0xaa4143879c8553 0xec00580eb099a 0x199c41840eb80d2) (w 0x10c406680db0553 0xd0c2a08c34819b 0x126441881830d96 0x33430c84a70576)) (q (w 0x12c21e89430776 0x1f0437788fd088a 0x2a943a987510822 0xec0058aab0c12) (w 0x2b5c3d9400b81d6 0x1a6436e403b835a 0x3361cd83588097 0x15ac0d685451199))) (q (q (w 0x1d444cb82810ada 0x230a06dc00b0c12 0x3ae0c5819d1676 0x36a0c1c2870f69) (w 0x18243a985e10496 0x2c2b684110ade 0x2fac53488c48017 0xd0e4fd835a81b7)) (q (w 0x24e21ddc5ef0ae9 0xbec01e444388ee 0x7044c044778a72 0x94c50387d88a83) (w 0x1ade32d80da8aeb 0x1aee35b849f1085 0x278235ec96d10ed 0x206a3dbc5f70362)))))) (q (q (q (q (q (w 0x148413e47c18cae 0x20860ca85209017 0x23ac3b480e50d79 0x1af6129800b0566) (w 0x2b4c15788211611 0x263a157c6bd04f2 0x1af6158889b0a42 0x2c223b4c00b1575)) (q (w 0x1da435e87d9032a 0x5b2157c253055e 0x12a43e24769981e 0xabc42786bb1043) (w 0xd441bb42af8016 0x20b64888a928d77 0x342488c08513d1 0x1d9a068c2b3128e))) (q (q (w 0x1d9a4a3c3f507fe 0x1ec43b494b89da 0x304a4adcc750246 0x2a124afc6db0666) (w 0x1bc38c49818b32 0x27c630581d093d3 0x27ee3b1843d1209 0x281e1f2857b0cc1)) (q (w 0x26141ac85970b91 0x82c1b545c9866e 0x9540ca810e86d7 0x24a2508c27504e2) (w 0x28fe25b83dd067a 0x3262534c65111a9 0xb4c54d4a6f8b02 0x20440944a858fc6)))) (q (q (q (w 0x2a56194867c9023 0x3142552c47b0c21 0x11ec5784aff88f6 0x1364271876695e3) (w 0x252e27a894a9677 0x24e25d2c55d0901 0x16b41674bc588fa 0x2a12167c8ab056a)) (q (w 0x205a542c4af0976 0x1c1c51e86f90dde 0x205e28f830b0822 0x303251ec337163d) (w 0x14e25efc4c9067a 0x2f862aa819f0642 0x134a5f8c3f70ecd 0x134e093895b0a16))) (q (q (w 0x4724adc1191451 0x29b417f4a298316 0x25e45ed84d297f7 0x2d5c46944d3941e) (w 0x1f7426987fb099a 0x18641bf888d0952 0x197432a88e311ce 0x1f421bfc00b117a)) (q (w 0xb9c45584d38952 0xb2c4ad898f046e 0x21c196881097b7 0x220448e83310aba) (w 0x1fbc2668b571382 0x22ec30c88b517b6 0x196c3288659117e 0x444208842906fe))))) (q (q (q (q (w 0xcdc60b432d8016 0x167c4b5437f8b32 0x2c1431a8621057e 0x12643b287790532) (w 0x23bc37c86ff094e 0x25aa31ac619099a 0x28c2408c4a70932 0x5ac0b3824109ca)) (q (w 0x263c455803105ce 0x18d2018c2cb15f6 0xc43fd4635820e 0x239c25487dd0c6a) (w 0x1eec32e865511c6 0xc6157800b10ea 0xc2477ccb70505 0xce44ad40318cb6))) (q (q (w 0x1f443f783398596 0x22fc45d84a90c6a 0x217c3d786510cb2 0x2c1968031117a) (w 0x9ac2954031855e 0xc624f8030865b 0x1bfc39687790f25 0xb8c35c46358dfa)) (q (w 0x18a429446b990a6 0x1c7428f830b102e 0x14a620887070df2 0x1f7240bc4e710c1) (w 0x16ba430c4a901b6 0x27843234a3189c6 0x218216fc23705be 0x22f2430c00b0062)))) (q (q (q (w 0xfe42e94bdb893e 0x304e1208cc487f3 0x27843228a3105bd 0x17242bc89be85bf) (w 0x154c4f645c98a3e 0x1adc25487d49463 0x4aa612c8b5182f 0x2f1c23d86110a82)) (q (w 0x30d6254879a8a83 0x1f422a0c5410d6e 0x1504639c4a901b6 0x150624f88610062) (w 0x324e25289df0f95 0x222456481b11805 0x32562f485e31552 0xb1c64f8c031535))) (q (q (w 0x183a601c2370462 0x305c2404c97992a 0x10a421f85590c2a 0x15642e4811106a6) (w 0x1bc436986ed132e 0x35c208830b0862 0x1bc661288608b93 0x6b42bd8afb0ff1)) (q (w 0x14a457489bf020e 0x10c437689970a3e 0x1bc406b84110616 0x150443080310b92) (w 0xfcc2d84529855e 0x172c2e9890107e7 0x172625487ca8a83 0x14a443088810d6e))))))) (q (q (q (q (q (q (w 0x14a42218c728a53 0x14a624f88610062 0x28c425480db0fa5 0xc629488610062) (w 0x315a294c4a90fa5 0x1112376c33f067a 0xd6a378c3370c6a 0x10f43c94861803a)) (q (w 0x1b442dc49bf932e 0x146623d85188da3 0x141a135c26b0239 0x18423a1c5b90e86) (w 0x272a5d2c60f174a 0x154430a45c18b82 0x764600455188fa 0x300651880689397))) (q (q (w 0x23620d3c1f9034d 0x1fea46cc997087a 0x543754c178596 0x2d3a612c0170022) (w 0x166c6564c57887a 0x326616d8c8e98e7 0x1c52247c48f0285 0xe74363471581de)) (q (w 0x14fe22e853e8d8f 0x1312209c2f90825 0x194464b44c5882e 0x32ae23c895c992f) (w 0xd82656c4c115c5 0x15a453743618c06 0x1bb617b86ec94df 0x31ca601c2431805)))) (q (q (q (w 0xb4c1764c738ad6 0x257e1ed895e85db 0xbb2167c653059d 0x18cc57a42ed8ca6) (w 0x28ae2ab8a2a95eb 0x16aa658c5ef0509 0x17cc13f45ab994e 0x32de1fa8512994f)) (q (w 0x55265cc9c9016d 0x5ba660c08f01f2 0x7f40d54cc3814a 0x43a662c1cb18ca) (w 0xfdc1be4217842e 0x33261f085b8998f 0x3322665c1f9021d 0x15f659483810afa))) (q (q (w 0x2862664c0e70ebd 0x5c17e4a1981ce 0x33361938323002a 0xbde17b82f90889) (w 0x111a17cc6c10629 0x33462618ccf882e 0x436333810d1009 0x334e07180f30e9d)) (q (w 0x1cd205ac09d0169 0xb345d74cd581c6 0x335e0ca8272975f 0x33663cb80651119) (w 0x24e266dca311039 0x2a5c5744cdd88e2 0xff42e74a97932e 0x33862d7864899bf))))) (q (q (q (q (w 0xbba671c4750c29 0x1c745144ce58482 0x165c2578c0c9453 0x2d5c2eb86f099cf) (w 0xc7423984328de3 0x33a607a843a96af 0x42e402810b0219 0x4362cd833d1225)) (q (w 0x2ca2402c0ef0869 0xafc31d4ceb8b32 0x33560798cd48c77 0xdf2676c4730255) (w 0xc7423980870aaa 0x1d0456e82d099df 0x15ac4c288cc85a3 0x15a42b5856699e3))) (q (q (w 0x1a841088b988acf 0x15a6678898515d2 0xd741ac801f0629 0x34c064866e9733) (w 0x155418e837699e7 0x33de4df8bec99eb 0x26e267cc3310a91 0x7c2984cfb8aaa)) (q (w 0x44180401d803a 0x2016239880499fb 0x124a67fc4af0de1 0x14c1b94493883e) (w 0x38c4f44d0186fa 0x2dc24f4ca990256 0xcfc2254b7180c6 0x10644e94d038212)))) (q (q (q (w 0xcdc40c866c93a7 0x42419f8a448cdb 0x341e0d68afa9a0b 0x19b2684c24105cd) (w 0x1c2c336c8fd132e 0x271c283805d00c6 0x25540964d0b866e 0x335666a8126825b)) (q (w 0x1132686c3cf0b5d 0x299c2f684df08be 0x235c1f285669a1f 0x344632882ee8acf) (w 0xa0a689c219105d 0x2fcc5334d159952 0xa1c4244bf3859a 0x2b4607e8ad09a2f))) (q (q (w 0x345e46f8aeb1a2d 0x1bd468cc49f1131 0x28dc5dc4d1b91be 0x22da68ec46109be) (w 0x345c46d8d1d1a36 0x113268bc8df1152 0x1ed268dc41d08ae 0x17b45334d179a2e)) (q (w 0x1b8a56cc46315b2 0x249c12d8ca31532 0x347e16689750506 0x22dc68f845d1a31) (w 0x22a446f8d1715b2 0x1f5c22e886a91bf 0x345e24f84a51132 0x4ac06f882b0dc5)))))) (q (q (q (q (q (w 0xa943eb81271532 0x2b5c4614d1f88c6 0x1dd4034872b187a 0xa0415d81ad0c6e) (w 0x347c424825304f2 0x15ac2b78b2f053a 0x347e4668d17116e 0xaec690c927089d)) (q (w 0x10f45a78637095e 0x22dc2318d1f0ec6 0x345e2b5856f1a2e 0x1a268fc3d102dd) (w 0x156c0344d238a9e 0x2d961858b649a4b 0x1e0a693c5e70899 0x12a444c478388c2))) (q (q (w 0x23ac56d8d298fae 0x94c35e896d0dc6 0x318c14380691092 0x2d92695c78311b6) (w 0x30f446186091686 0xa1c03488490d7a 0x115c22f8899110e 0x1ed43c188db1a56)) (q (w 0x1e0e45488df1a2e 0x34a25a1c1b905d1 0x1a432d86b710f6 0x2d9655089428d6f) (w 0x1ade2b586b711b6 0x1ada694caa1169d 0x22a446f8783095e 0x1fd42608d288d6f)))) (q (q (q (w 0x3ac41747839626 0xaec31b87730e3a 0x15ac2b78b0904f2 0x1d8a075c78311b6) (w 0x1fd459784c118ae 0x22623c1c29d1626 0x1e0c0754b098942 0x60c42440eb916e)) (q (w 0x1adc46f8d1701d6 0x116c58440eb9152 0x2c443eb85f508a2 0xf9440341838672) (w 0x15bc2ac88d7119a 0x15bc5128d188adf 0x60c3fa81770982 0x34620c1c8db105e))) (q (q (w 0x2d3a2b7c4af16ee 0x15b42b588cd1852 0x221c0c1856f0662 0x17ec68c418391b6) (w 0x3ac46d81831a26 0x345c3da86b7116e 0x199a075c8a911be 0x2bc36e811f01a6)) (q (w 0x274c28383b7008e 0x1bec389816311ee 0x1de43c586870d1a 0x125c467877b0eea) (w 0x186425187cd0c72 0x22840838177094a 0xb2416187eb16c6 0x9fc58882bb059a))))) (q (q (q (q (w 0x11e44888571132 0x144a057c4e5196d 0x2c6a0b1c4e51812 0x5bc21b840d017e) (w 0x136c20f851302d6 0xc8c18e8163199a 0xecc4994163864e 0x96c5884183972e)) (q (w 0x1ec037870909b7 0x2c144d944e58256 0x2254574872d0eee 0x70415d8615145e) (w 0xa0413f8891035a 0x21f412d8809112e 0x1ec043806f0e12 0x2f32272c4e50fd6))) (q (q (w 0x634639456d8ab2 0x1c74396811d130a 0x186c22486f90dfa 0x15ec318838f0bae) (w 0x1d8c38d8585066e 0x15be14387aa871f 0x22ba35bc0130105 0x22223c1c7ad050e)) (q (w 0x272c3ec44d989b2 0x20be1a3844c8feb 0x20ba467c30b1695 0xc02417c4dd08be) (w 0x20bc4a78c6306f6 0x137422f83ef068e 0x20be15f828a86f7 0x237e22f84dd1761)))) (q (q (q (w 0x24ce1e28015069d 0x1a24e5c55500d1 0x1cc0344a2f8392 0xf242e1840a9613) (w 0x2ea2e1c64b0c8e 0x23a211fc407047e 0x101e20888cf0dee 0x10ca37bc609122d)) (q (w 0x17a41554b1b999a 0x109412d80c48557 0xbfc180844c965f 0x19de33b8636969f) (w 0x129438487a50031 0xf8c58647a5893e 0x2e5e31989b2961b 0x1bc2470c65911c1))) (q (q (w 0x19644ef4bb18972 0x302657f8068979b 0xbbc614c25913c9 0x32de1668c5784fe) (w 0x1f32689c3e7138d 0x224c5e68d17894a 0x15645d44d199812 0x2094272812a9a53)) (q (w 0x327c1e9821e89cb 0x25d414185ef1536 0x2ec44508d2b859a 0x11ec48b8bff1126) (w 0x225c088860709ca 0x722272cd19113a 0xcdc5134d19832e 0x26be11489ae944f)))))))) (q (q (q (q (q (q (q (w 0x19121c7c51f071d 0x25d42f78a9b19ce 0x225428f864f059a 0x205c3f54ce7866e) (w 0x13943d58ce7020e 0x22ac17548178c9e 0x205e40b889699cf 0x20945d2856d1929)) (q (w 0x139421f83530902 0x2e9652b86108adb 0x15b640b8b970ad9 0x184240bc5590c25) (w 0x205c4124b978cb2 0x10fc1a984ff0902 0x15b44508bb1113a 0x1964023481789ca))) (q (q (w 0x205c2f485fd107e 0x1eac21f8bb1113a 0x225c2b688a109ca 0x205e2578942808f) (w 0xa740d68a81112d 0x256c140819513e6 0x225a696c5fd04a6 0x34b43f584cd0de2)) (q (w 0x224c2fe87c1113a 0x228444a8825008e 0xa741c44d2d8ada 0x22745588a45071e) (w 0x198c44b833710ae 0x304a1c4c8930cb6 0xdfc1f4878b0cb6 0x19ba1bfc4cd0fd6)))) (q (q (q (w 0xe041bf806300ba 0x1bfc40c870713ea 0x291439784c30e36 0x2ac451e8c0d17be) (w 0x1eac44c8857113a 0x225c19b851f09ca 0x13341c487ea86ff 0x17a414081ad126a)) (q (w 0x225c449837f0f82 0x19bc264857c86ff 0x1cf43bb8b710de2 0x1cbc4cb872d13c6) (w 0x198c44e8ab1147a 0x40c08481070fd6 0x215c44b833706fe 0x13943d588951132))) (q (q (w 0x11c449856d1142 0x11e696883f104a 0x306a081c46118a1 0x264a084c3830742) (w 0x226c508437f8ab2 0x13bc2748a508713 0x15362a689ec8adb 0x2e62066c39d0199)) (q (w 0x13422bec57b0b6e 0x156c37244d19246 0x29c5eb84508b6f 0x25aa053c45d083a) (w 0xda41a747c18772 0xfa436a872e86d3 0x24d61a78d1a9247 0x28aa4c9c3c5069d))))) (q (q (q (q (w 0x10f447749ed8cb2 0x75c355822e93eb 0x16fc2dc820d03af 0x8ba355c57b053e) (w 0x2e542a14a2b8302 0x196c2214b958a8a 0x2f5e26f8aac8887 0x166430c882d0b75)) (q (w 0x135c49a482d8af6 0x11bc0c34935871a 0x11325efc6550a36 0x2b7446c4c0d88c2) (w 0x304e21e874512fe 0x11424bfc97f0e89 0x25aa60dc30105fe 0xa340f68c5197ba))) (q (q (w 0x293c2dc820f0baa 0x265c2cc88d90b7a 0x127424a8745087a 0x18243a88759056e) (w 0x21dc38486eb07ca 0x11a422e846718aa 0xe2c17986e308c6 0x306c25783850722)) (q (w 0x83e18082ff08aa 0x205a146c28710ed 0x10ca24ac44d087a 0x312c173449d88ae) (w 0x207c0ce88530a7a 0x117c3758cb31332 0x10f44a184af169e 0x127438486090ea2)))) (q (q (q (w 0xc0417e83030b66 0x21dc3a285990576 0xe441c586e514ba 0x117c24a4817870a) (w 0x32cc3048c250ea2 0x180c30087090dce 0x166418082ff102e 0xe441c58a5d10ee)) (q (w 0x27ca24ac745070a 0x94c35e827d1686 0x11943048876902f 0x1dd41f28995184a) (w 0x2d3c30b8a4f197a 0x1f9c27d85f70982 0xc041818b1304a6 0x1d14107874d0c66))) (q (q (w 0xe141c5849518aa 0x127c384481f8722 0x315440f86031333 0xe141c58391092a) (w 0x1d7c1078186892b 0x17ec4cc481f892a 0xe2c1c8881f0ece 0x1cac5474b43870a)) (q (w 0x1b9c6508775174a 0x196c23085f9095e 0xaec18082ff181a 0x2d0c62a87450b32) (w 0xa341c883850716 0x12543af820f0e9a 0x12562a9867c841f 0x1cf41f2857b0b71)))))) (q (q (q (q (q (w 0x125437586e71826 0xc0c2d986e50432 0x31543a2859905fa 0x83c40f876714b6) (w 0x10541c883850716 0x22aa107c30105fe 0xce4372481f8146 0x13ec38484a1080a)) (q (w 0x13fc228845508b6 0xe2c319830105fe 0x114219cc3850722 0xbfc19c8c5508c2) (w 0xe141c8838b0602 0xbac48182f08673 0x2a3e301843289f7 0x12bc304891f12fd))) (q (q (w 0x83c19c887708aa 0x2662107c30105fe 0xc0417f845108ba 0x83c38c84df18aa) (w 0x11541c883850716 0x1eda19cc30105fe 0x1af4554860319ae 0xa1c372875f04a6)) (q (w 0xc0418186f510ee 0x119449c80688f6f 0x1d343db8998923f 0x1ede10787190672) (w 0x299c16685e3102d 0x195443b82870ebe 0xbfc26f8c0d00d2 0x1edc62a497f8602)))) (q (q (q (w 0xe2c19c874d12fe 0x83c38c83850722 0xce61668756841f 0x19f23abc5fb0865) (w 0x1ede18185ff0aaa 0x8b44bfc4b712d5 0x16fc28384970456 0x8b60c083eb0946)) (q (w 0x834251849712fd 0x25fe2dc85bf0a0e 0x11c4239818710ed 0xe141c58391184a) (w 0x186c2558c729687 0x326c54985b9031a 0x1c743b282b7023a 0xa942bd87530eb2))) (q (q (w 0x2d3e32a8c948c37 0xf5c3a2861b0c11 0x21c40283750032 0x17ec43b828d165a) (w 0x1edc3738b430866 0xbfc17e82f30b66 0xe2c1c88c250602 0xc21bac6e5070a)) (q (w 0x1c24372861b8dc6 0xe44107837516da 0x2db21bac38b070a 0x3ec21d461b8c36) (w 0x31543dbc603094a 0x1c24612830108d6 0x83c5b682fd055e 0x1d7c1c883850716))))) (q (q (q (q (w 0x1c24301843306ea 0x2db418082fd055e 0xe141c58391041e 0x10ca1bac3750ebe) (w 0xdd4372480588e2 0xabc3db870886eb 0x2db417e830104ba 0xe441c2838b041e)) (q (w 0x2d0c58e8c549687 0x83c5b682af0e12 0x9741c883850716 0x83c30d4b1d8dca) (w 0x186e1c883850716 0x31bc29e81f914e5 0x186e30d86e483f3 0x3274298826d13fd))) (q (q (w 0xc2c377871d0eca 0xa8c11686aa84db 0xadc385838f1936 0x1be437e88fd0eca) (w 0x1d343a283e50e0e 0x294c60e86e718aa 0xc0c2d98651092a 0x2db417e82f30dc6)) (q (w 0xe441c2838b041e 0x186c38485fb06ea 0x10ca116cb1d0ebe 0x17ec5d88c5508da) (w 0x8b438c8745071f 0x83c5b6830105fa 0xdd41c883850716 0x18c2116c61b0e12)))) (q (q (q (w 0x1d942f0811d04c6 0x186451e87290e3a 0x2eca131c51f0af6 0x2c5c13f898f0bde) (w 0x194460e874d020e 0x2db43a282630e32 0xdd41c8838b041e 0x12543738b1d0ebe)) (q (w 0xe1430d87090bf6 0x8b42d9830305fa 0x17ec24a86e70af6 0xbf41c2861b0e12) (w 0x1d5a116c5b30606 0xbf41c7426388da 0xe2c1078b6d0602 0x186c3848391070a))) (q (q (w 0xbf4219438f86ea 0x186c38485fb0602 0x1742818a088d57 0xc2420c8c810cce) (w 0xc262ed8661061e 0x1d8412082d31a21 0x1d5e0bb81810fce 0xcdc2bd8309144d)) (q (w 0x1104685430987ca 0x31c21d44418bb6 0x1d343ab84410612 0xbcc37186ab08ea) (w 0x31541f2820f16da 0x1b9c1c7871904c6 0x16cc18185fb092a 0xc0430d8709045a))))))) (q (q (q (q (q (q (w 0xe441c2838b05fa 0x8b6372874506ea 0xa32131c59910b9 0x2f22184c74d045a) (w 0x1d441c7c43d132e 0x21dc1ba84418c12 0xe2c1078b6d045a 0x25aa24ac391070a)) (q (w 0x126c15082a706d6 0x12543a242a18956 0x12545758718892b 0x1112184c3090ebe) (w 0x10d224ac4170912 0x3154202846f0e2a 0x1c2417e84970936 0xe2c1078b6d0016))) (q (q (w 0x8b443b8391070a 0x31cc3a2461b8612 0x1b9c2bd85b91936 0xa6438a843b0bfe) (w 0x1edc252875f080a 0xbf417983e50946 0x1d9400587090602 0x18243ac82b70ea6)) (q (w 0xe141c5820f16da 0xdd411688770722 0x2a4a202c61b0612 0x3bc3738019054a) (w 0x1d9421984350bfe 0x2ae43af86090ea6 0xc042028c5508de 0x21dc00587090612)))) (q (q (q (w 0xe2c1078b6d045a 0x101617e8391070a 0x33a2355c46f0869 0x140c63f46e58c06) (w 0x634106897f12d6 0x128c29585b90b7e 0x17fc62a86e707ca 0x1b8c21a843b08de)) (q (w 0x23f43a9871d05e6 0xadc3ad87130ea2 0x175430d86090eb2 0x1014314861d0bae) (w 0x1c2418486e50ebe 0x8b443b83750016 0xe141c5820f16da 0x186e17e83010722))) (q (q (w 0x2f7c32a8ce50819 0x1a425282cd18aa 0x1d7c30d80ef0032 0x101430c87190dca) (w 0x21dc00587090612 0x2db41ba8353045a 0xe2c1c28301041e 0x83e2d9839105fa)) (q (w 0x19f2116c3fb06ed 0x250a184c373189e 0xa9c31844058b3e 0x2a4a153c6a714de) (w 0x15ec30c8c7b0542 0x1d4421e87530eca 0x2fd2150c759056e 0x1ec39b440d81ea))))) (q (q (q (q (w 0x1b405a459f80de 0x18c02e866c816b 0x7cc0fe860c8c37 0xf2c059460d83b2) (w 0x19642a643cb8176 0x187611988aa8a9b 0x19b647384750255 0x20dc33681c71359)) (q (w 0xf6449441c791ce 0x6e435c466d896e 0x65c26d87188373 0x136e41b897912b6) (w 0x2f522ecc5d91525 0x22fc47286b982ee 0x17ec3078a530ab2 0x23540838cdd111e))) (q (q (w 0x1ff43de887b1162 0x41c5ea88d48dc7 0x1c8a372c7bd02ee 0x2ddc08e84af0ce6) (w 0x154c46a88cb0af6 0xf9437288b1144a 0x23940bb8c2f111e 0x1b8c32d8659117e)) (q (w 0x239c3fe87bd0316 0x228426d81c7106e 0x1f6412c810e838f 0x19ce3018b8e89b7) (w 0x1c62371c9e9024d 0x1af413e896f0366 0x66c29082530c06 0xa1c41b8851032a)))) (q (q (q (w 0x36c0dc82e68dcb 0x1b9445041b98a42 0x7ec0dc41c7838e 0x108433941b982aa) (w 0x22ac170898e8ce7 0x1f7c07780db0372 0x1b8a0dcc8bf094a 0x1ef445081b908de)) (q (w 0xc520dcc837038e 0x135c62641c78732 0x1dac2ec826e8dc7 0x47439287210cea) (w 0x3bc35545d98af6 0xfe62c783f88d57 0x1b962c5854f0ba5 0x1d7a390c45917f9))) (q (q (w 0xd1c008472580e2 0x2b144cf475793de 0x27ec3184761905a 0xbc4177829d0576) (w 0x18642bd87610452 0x1ede57f881c8ec3 0x2072416c2af1039 0x17e423d86130aa6)) (q (w 0x89611280a892b7 0x2a6203dc07b00d1 0xabc41f497f88f6 0x27a652c8644933f) (w 0x2992416c82d107d 0x4ac415875f06d2 0x2f1c26e897f08f6 0x210452a882c86d3)))))) (q (q (q (q (q (w 0x1d84423436986d2 0x20b64ad88450cb6 0x190c54d83c91721 0x21424adcc5b0bc6) (w 0x213428c895b105a 0x20721b4c7b706d2 0x196c1b44519810e 0x1ede06f8c2286d3)) (q (w 0x1a236fc4750dbd 0x88c087482d8ab2 0x12cc30f8a4e8447 0x12ce36486cb0d42) (w 0x336a30fc00d01fd 0x40c40e46c98cb6 0x40c3b0884c8207 0x1b24422865b108e))) (q (q (w 0x1b262fd899e8207 0x40e0818841103a 0x21124adc5591039 0x213440e85530ec2) (w 0x256e32d884712b6 0x40e4ad81031005 0xd7423780650f45 0x1d6c25789e30a2a)) (q (w 0x1f243c286091556 0xf5c2018409107a 0x174410082229007 0x20fa111c28f0ba6) (w 0xaec11182af1006 0x213c12182ef05e2 0x2412401c81d0206 0x25fe423895b9542)))) (q (q (q (w 0x12bc266816b0fc5 0x8a44298291133a 0x27be1eb82ef05d6 0xfa441e846b0a35) (w 0x1e1428b84af133a 0xbbc4f782290482 0xabc41f897f0576 0x213c401884d1076)) (q (w 0x6aa401c81d0206 0x33bc422497f846e 0xf5c1f4857b107a 0x9042de85bb0f0a) (w 0x58c29a49ef8452 0x21142bc85ff194e 0xb9c14e8a930c62 0x213430c846f13de))) (q (q (w 0xc7418441638576 0x151419887c90a3a 0x16f410581af0a92 0x20ec30c851307ae) (w 0x21344238ca1095e 0x6b44fa43098bfe 0x11ac3e489ef8a92 0x20fc54988450612)) (q (w 0x265c3a987650016 0x1b7434c8759056e 0x2ca44248ca10992 0x32d441c8751087a) (w 0x20ec42688470c12 0x147429a43098c32 0x21140f1831d0bfe 0x15e42bd8a6f107a))))) (q (q (q (q (w 0x8a43c285bb1442 0xa7414482e71a12 0x58c3d18d050612 0xaec26684c90fc6) (w 0xadc59486371942 0x1d643b28997087a 0x20e430487530ea2 0x20ec4268619108e)) (q (w 0x200c32e800b107e 0x58e40e8103109e 0x10bc128833b06b5 0x2b7c0f4811c84a3) (w 0x110c03443098afe 0x11b44cf8840885f 0x1b24420457f88c2 0x2142364cd1d1772))) (q (q (w 0x1a42bf86c90206 0x15fe24f883e8207 0x156430786c98bf6 0x200e08188430cb2) (w 0x267e081857f1085 0x12e44208b77109e 0x213c0818843095e 0x2104512857e93eb)) (q (w 0x2fba4fdc8471762 0x154c42388450af6 0xf9430c89f513f6 0x40c4218803109a) (w 0x28ac4e34803909e 0x724348805b0d5a 0x62c0f481910452 0x16fc5a081ad061e)))) (q (q (q (w 0x1cbc2a386610a56 0x2d1c28f87470e46 0x21043d187c9108e 0x127c41f86f50dbe) (w 0x210c1a983e50af6 0x194451888450206 0x2134364864c8cc3 0x193608188430cc2)) (q (w 0x25ca167c2cf1699 0x12ec31287e310a6 0x194437a8841150a 0x40c421864d133e) (w 0x2074427880310a2 0xdd4071857e8207 0x4ac54c812700e2 0x15ec5a54071907a))) (q (q (w 0x20fc617881c86eb 0x20f42178843093e 0x1a2081c84f0206 0x30a4174464d985e) (w 0x1f8c1658d208cc3 0x2e52356c4af0982 0x4dc52844b38966 0x237411a88aa8d93)) (q (w 0x1874432423583ca 0x1244313461d918a 0x2c6a14bc2970bee 0x12342fb44918bfe) (w 0x892060c0c1089e 0x174333422587aa 0x2c41f405d80c6 0xf56231846f1082))))))))) (q (q (q (q (q (q (q (q (w 0x1236173881f02d9 0x1a2313c7690c95 0x4dc3e246df99de 0x13ac2788a508e47) (w 0x13c6042806889d7 0x1d1e26081770a0d 0x31123b4c5f508a9 0x1f45e84803809a)) (q (w 0x207e1c18a3a80fb 0xd641af80450689 0x127c4aa8122808b 0x25fc0e6434580de) (w 0xf5409548dd839e 0x40c1a2897f9086 0x40c4bf84a500de 0x1cc4d4434580de))) (q (q (w 0x40c303848512ff 0x7224cfc4ff068a 0x5bc059811903f6 0x90c03584af013a) (w 0x13045f288508393 0x21420e4c1c90fc6 0x40c5f2828317f2 0x20fa0e4c1c913eb)) (q (w 0x2eb424f883d08b2 0x278c5c4835c93f7 0x116441e83e700ca 0x2826304875b083a) (w 0x25fc4fd8487095e 0x1e14304875b0e26 0x1e8c08186070392 0x7264cf84ff068a)))) (q (q (q (w 0x1304243c9790fc5 0x170c11389e092ff 0x24420582c70792 0x170e05c80b3074a) (w 0x1ac2e1805708a9 0x28243e287850482 0x20f453e84af094a 0x1e8c27f841d08b2)) (q (w 0x40c0e4884d068a 0xb4c58c41c98afe 0x6043f1878509e6 0x1c8c0b4434582ee) (w 0x141c52884eb02fa 0x1e1405c83d70802 0xf5c05c4169975a 0x1e143f181770a0e))) (q (q (w 0x90c4bf8bad02d2 0x5a60298057069a 0x21341f28747090d 0x2ea0b4c81d02d2) (w 0x31643af807717a6 0x22ac5fc82e68803 0x10040d884a50f8a 0x2112200c24700d2)) (q (w 0x8c243cb810a5a 0x1d7c08f80e70d8e 0x340c376801b00be 0xabc41f81b3108e) (w 0x8e41e844b1092 0x39c06e8025090d 0x1cc0c5875f023e 0x26a40e58c6500b6))))) (q (q (q (q (w 0x1b742ad867b0046 0x2eec5d183b1107a 0x23f4389844b0a0e 0x176c20c86870e3a) (w 0x1d443ad883f081e 0xabc551875d0ea6 0x90c42488390c12 0x169c42181450206)) (q (w 0x39c21d4023820e 0x962ff831d0842 0x15da06ec25b0fb1 0x1b72243c2470cba) (w 0x12e42d188e91672 0x107422c898a8aef 0x20f233dc83d0b87 0xd4c05345198a32))) (q (q (w 0x20403445198a32 0x1c8e0298bfc8d8f 0x2d7a28cc51908ba 0xc1422886090662) (w 0x25aa4bfc41d086a 0x25942dc44b5896a 0x117428c812a92cb 0x267e30381028a33)) (q (w 0xa124fdc0f91991 0x2aac15d84511952 0x135c26e8a51062e 0x10dc2f48435095e) (w 0x28264cf884f083a 0x20741f282451099 0xcc402d83590176 0x2d643c2845112fe)))) (q (q (q (w 0xe841d48317107a 0x1d6c4f18435060a 0x14643d188430c12 0x7bc298497f883a) (w 0x125c4b585870c62 0x5dc15e84a316aa 0x84c4bf84eb0fc6 0x1d9421e87131286)) (q (w 0x1d4c3a8875b0e3a 0x282442186091556 0x17fc18288450c32 0x20e42578437086a) (w 0x14643d1841d1092 0x7be516899f109e 0x1f144fd81690cf5 0x7bc20e8451094a))) (q (q (w 0x1e8c304875b0e26 0x267c42788430a32 0xd6c1988a6482d3 0x1ad43c244eb93c6) (w 0x13ac02d881d00ca 0xe41d083a901fe 0xe63d18145060a 0x113c25789711555)) (q (w 0x146401c84330bd2 0x10740f7899f109e 0x1cac0d68ae68073 0x25c447687750502) (w 0x211c198844f095e 0x21144a487210bd2 0xe1c20e83830922 0x20f401c8c32828b)))))) (q (q (q (q (q (w 0xe64cf884f028a 0x23720a2c65d0c59 0x5140d9855f14f6 0x27ec07c85c300d2) (w 0x5a424880390f8a 0xe0c0f7899f083a 0xa843044039870e 0x27ec0d989f4828b)) (q (w 0x1a435684a50f8a 0x4c30f416983de 0x135c26e8a5083df 0xe40b48843155a) (w 0x2e402984008073 0x9041eb83e5109a 0x5a45d3874682d3 0x210c2608459107a))) (q (q (w 0x116c427806908ae 0x5a628c87a30072 0xe422d8ba7109d 0xf4463480a88543) (w 0x107422a816900ae 0x271a0b4c7e300d2 0x1e1403283e71712 0x1f8c260817702d2)) (q (w 0x210c22c883d083a 0x14643d1803908ae 0x25e468f834e82d3 0x5a422a84018596) (w 0xe422c841d00d2 0x5ac05286c882d3 0xad40aa44eb82de 0x1f1427581190122)))) (q (q (q (w 0x13ae0bb817d0fc6 0x263c298c8ab05cd 0x129455587c50576 0x2eb43c280690482) (w 0x2da2e1c84f0f46 0x22ac4fb461f813a 0x170a119c2331392 0x210c0b484af0542)) (q (w 0x116c22c8457107a 0x207201cc5190072 0x28c3af80b300ee 0x5540a688ab0266) (w 0x2f5c42840a393f6 0x8cc05141698072 0x1f8c01c8851068a 0x1e8c0b4884302ee))) (q (q (w 0x24c27540a38a32 0x5dc3f184f30146 0x5a4421834513f6 0xe442885190f46) (w 0x6043c2817d0f8a 0x14643d181691086 0xa8625287c48147 0xd162ff832716a5)) (q (w 0x21342f186530c85 0xd7418283e516a6 0x18243ad89e306b6 0xebc1e786dd00ba) (w 0xe442888491072 0x14643d181691086 0x268a275c3310206 0x2f42758a510c46))))) (q (q (q (q (w 0x11544fd86e9107a 0x13ae20e803910a2 0x170e374838d069d 0x14ac2df81e90321) (w 0x8442d483e50af6 0x265c15b891315ce 0x1d4c3a887590e3a 0x1a3c39c851f0c12)) (q (w 0xebc34f86d9108e 0xd1442285c314a2 0xcc4275875f0036 0x212441c89fb08aa) (w 0x210c0818039083a 0x7a6374883d02d2 0x115402c81c91039 0x10740f48059889e))) (q (q (w 0x210c01c88510146 0x107402c41c982d2 0xd3a02cc03910a2 0x72402c84550706) (w 0x210c051841d0dd2 0x3c483405982d2 0x2ec02789fb011a 0x24c1238b6b016e)) (q (w 0x141c5d683d70f0a 0x29f43ad884d0e26 0xd4c08187a30c12 0x5a442185190146) (w 0x13a42b684f3095e 0x10d2046c03910a2 0x19ec22c831713f6 0x1642b6808d107a)))) (q (q (q (w 0x210c15084a3092e 0x16601c885102d2 0xd6a046c5fb1009 0xf645cf40a39712) (w 0x1c743b289fe8207 0xd41d483288393 0x15ec4eb8c9c806b 0x7a638e86ef0616)) (q (w 0x60a123ccb10c95 0x7d410b41838762 0xfec05a4217851e 0x27241628572816b) (w 0x32bc24a8ab68543 0x1d4447e87530eca 0x105c5a88576858b 0x14b4474844b061e))) (q (q (w 0x1c7437d872b0b0a 0x147c25c87730eea 0x2182194ccbb066e 0x12420b8577061e) (w 0x23a44c2844b0b0a 0x12e419b832915d2 0x270c37d87730e3a 0x12628f87750e56)) (q (w 0x1dd44ca849f0ded 0xca467880488653 0x1263ba872b000e 0x17d41988b370509) (w 0xc4a194c44f08a6 0x176c4da434f803e 0x265c47e844b088a 0x40408286668763))))))) (q (q (q (q (q (q (w 0x14ec50982fc8203 0x114e107873487f7 0xfee30083fb034a 0x1804290889b13f1) (w 0x13ae6668534892b 0x21021eac3d5109d 0x14b641f884f0016 0x10ca275c5ff09d5)) (q (w 0x964481456d8bea 0x2b9c62f89128ae7 0x141c24b8aee8aef 0x137c67045c39776) (w 0x18b65d082cd0caa 0x47a321c96d1949 0x131c0ad838104a2 0x32844828cb5099e))) (q (q (w 0x1d6c4f18751087a 0x32c06a82a884a3 0x1e8c41c88490197 0x103c20a89f481ab) (w 0x10a429680d50862 0x18243a986ef0c0e 0xcd419d8331035a 0x176c63040d586aa)) (q (w 0x265c541843110a2 0x1d4c3a887c50dde 0x210c03486090952 0x32c1f2835501aa) (w 0xcec3d188391092 0x129c20940cb866a 0xd7c031811b0862 0x1d6c4f187530dde)))) (q (q (q (w 0x13440ae825080c7 0x21442cc89051942 0x12a43e284991506 0x1a1c42188391092) (w 0xc1c3a8843d0eba 0xcd4065806306ae 0x182400588490676 0x1d7a031c0690f46)) (q (w 0xd62065ca7b084a 0x1b6c1da8589061e 0x33206ac56b0db2 0x46e304875b13c6) (w 0x3541da8b850ccd 0x111420b841912d6 0x2df439889430896 0x23f435286a70d46))) (q (q (w 0x84c4a140d5887a 0x4d40b6425191da 0xaa6301896e826b 0x32aa183c2b119ad) (w 0x17fc5ab430f8cba 0xd5e235894886ab 0x1252207c62309b1 0xda41ea44138592)) (q (w 0x85e10b822286d3 0x422111c2cb02d5 0xccc3364109874e 0x42e17b810a874f) (w 0xbde0cc8b9b16dd 0x4e20b6c29102d9 0x44229413984b6 0x186415384ac87ab))))) (q (q (q (q (w 0xa9e34f87030702 0x277210cc5fd0431 0x2d220ac5590cb2 0x2440a840b58126) (w 0x20f423d8a46892b 0x39c62144d98cb6 0xed41d989428b13 0xed65c5853a8767)) (q (w 0x17cc12c8afd021d 0x5e425d87a6821f 0x71c1ad425987d6 0x248438341c786ba) (w 0x11ec28d466d8822 0x1bbc38e893a8cf7 0x1b2620f87fe8d6b 0x31f237bc6591035))) (q (q (w 0x67c0e8470380fe 0x1cc60ef89ea8e43 0x189a116c3190459 0x922311c623026e) (w 0xbac0fa89e914ee 0xb42124c2cd05de 0x119c62e42d18972 0x14844298d188c4f)) (q (w 0x128c1c047358586 0x1d7655384b70962 0x1c742c381f1195d 0x12944aa47a78eca) (w 0x18fc2d4480590d2 0xf941ef86d90e72 0x217410888050306 0x23a43a085db082e)))) (q (q (q (w 0xcdc41f88391092 0x18243a8899711fa 0x1ccc25186a08e73 0x12c425b88391092) (w 0x1f8c25789ce8d43 0x1cce25c88510976 0xa1440e85ff021d 0x15244c281ad108a)) (q (w 0x213410387330b2e 0x181c21f852d066e 0x15240d68936850b 0x23dc3f189970b2e) (w 0x18243a888fd066e 0x1cce25c88510f46 0x28542d48b371961 0xb6c14287330d42))) (q (q (w 0x23f447b87e3132e 0x1e8c19b86090ea2 0x12e442884b7095e 0x1b7434c83b0850b) (w 0x105c089818307be 0x1c4c14288e90896 0x1d6c47e899713c6 0x20e442486090ea2)) (q (w 0x210a089c3370f46 0x1a7c4374285925a 0x25ac3628a7487bf 0x29421ccc3990d4a) (w 0x137c271852d06ae 0x2b2432286490bda 0x16a61668655081e 0x2e32192c3250869)))))) (q (q (q (q (q (w 0xccc4e346a180fe 0x17a408746c587b2 0x103e32a840e821f 0x1d7a194c2bb0651) (w 0x9140344733813a 0x213c5508c6c848b 0x1c92402c83b133e 0x20fc239812d1522)) (q (w 0x20fc3e28a230f8a 0x1f2468d8840825b 0x2ebc42847258662 0x21ae239886a9037) (w 0x18fc39c8b7510a1 0x20fc3e2886b107a 0x213c423849f094a 0x21ae25d8739933e))) (q (q (w 0x6cc0d883af0151 0x21448883ed0172 0xebe2d983d70156 0x90c1d780230f09) (w 0x20f40ab88391092 0x211c3d18107153e 0x2112011c99f109e 0x2cd467a829d1526)) (q (w 0xec412080850662 0x1a743c285d70eca 0x96455187530ea2 0x8c42686090eba) (w 0x1a427f88391092 0x127c41f84971776 0x20f40bb850707ae 0x12ec4238107153e)))) (q (q (q (w 0x21ac3d184a50f8a 0x2142011c99f109e 0x2e9c011408596d6 0x2072011c99f109e) (w 0x1642bf43af810a 0x8c2bfc84107db 0x1e4e3c988508047 0x261457482110085)) (q (w 0xd7434c86c31732 0x20e442485011902 0x3340058751132e 0x1d6c4f183530f92) (w 0x10e4cf884f108e 0x29f4089c7390225 0x213c42388410086 0x6da021c3ed133e))) (q (q (w 0x2b9422a80550802 0xb2c0b789270506 0x1d045d8881a80ab 0x10c28188470ea2) (w 0x1542798792836f 0x8c3f181b71082 0xd4c3a8843d132e 0x6de0218503108e)) (q (w 0x6dc1f681131081 0x267c42780430a06 0x25e440e4043908e 0x1f14511801b0ebe) (w 0x44e252849f107e 0x11142eb84bd075d 0x44c33786ed0702 0x20e44248d0313a6))))) (q (q (q (q (w 0x1d4421e88fd108e 0x4b43d184970946 0x129401187e3093e 0x2142089c043107a) (w 0x44c25784b905da 0x8c3f184a50f8a 0x323a089c84d0afe 0x59416588510776)) (q (w 0x20142bf412d8fc6 0x44c2d98023025a 0x1e145118732825b 0x19bc1f587c50036) (w 0x340c4e98507094a 0x14b43ae8223095e 0x212409683ed1082 0x23f401187e31072))) (q (q (w 0x44c3ad87130ea2 0x2da096c847133e 0x1e1452880930466 0xfac3e284ed09ea) (w 0x141c252885107ae 0x1f8c42384af1942 0x1c4c3a8843d0046 0x4b40b781130eb6)) (q (w 0x4b601187e30596 0x342432f82b50011 0x2074165899f01b6 0x5f43e281810f0a) (w 0x8c3f185b3025a 0x1c2096c11309fe 0x3264279852d08e6 0x10c41e89750bde)))) (q (q (q (w 0x1e8c4cf81130b66 0x8e01187e3025a 0x328442084670d59 0x1e8c0118851100a) (w 0x20f408985b3025a 0x211c3a8843d0086 0x31a4087827e8047 0x1c603f87208087)) (q (w 0x267c42780230c11 0x10e29080428047 0x168c15e80d50589 0x278c21e8b050f4e) (w 0x1d4c38e85850eb6 0x2ba428f885d0422 0x3563048751132e 0x2144087c2cd15f1))) (q (q (w 0x2ba42cb81ad01aa 0x147c3a8899710ba 0x20f43e488450c12 0x20e4424855b0a9e) (w 0x213c005865d108e 0x210c33187e3133e 0x58c04240d58046 0x2074011884301aa)) (q (w 0x207406d8820810b 0x5a441f40d58cba 0x210c042884101aa 0x6b455440858046) (w 0x1c942cb85ef0a92 0x265c16686491112 0x210c42386090ea2 0x3564cf884f0046)))))))) (q (q (q (q (q (q (w 0x1f243f18d070a91 0xe441d8841128a 0x1d4421e899711fa 0x213c42380850c12) (w 0x41c2254039933e 0x21043f187c90227 0x4b625784df09ce 0x2144096865501a9)) (q (w 0x18243a888fd0072 0x267c42780231086 0x7d42d78aec8073 0xbac17784e303be) (w 0xb3432a8a01050a 0x35601180851086 0x354428883b13dd 0x1f243048751132e))) (q (q (w 0x1e8c23785191082 0x8c42188470072 0x267c4278085109a 0x4ac54c80ca8073) (w 0x8c42183690c82 0x32e4cf80390a5a 0xb3432a812d0c91 0x210c2cb883b10a2)) (q (w 0x1d4447e80850046 0x1e8c4cf884f0c12 0x187412440d58196 0x58e32a8a83025b) (w 0x14d429e819f0ac5 0x58c477885082cb 0x210c4108549035a 0x265c042884d0046)))) (q (q (q (w 0x20fc3048751087a 0x267c42788470072 0x8c423806301aa 0x267c4278085109a) (w 0x32c01c883f107a 0x29441fb88f08073 0x11ac32a851509c6 0x11ac61f8a5080c7)) (q (w 0x20ec19489048197 0x117c042884d108e 0x265c01c80231086 0x3562578751087a) (w 0x343c2f783470c59 0x3544df416994ce 0x5a442886090ea2 0x211c214852d00d2))) (q (q (w 0x21442680231086 0x35601c899f109e 0x16606a8059107d 0x20ec5948cb507bd) (w 0x4345a7802710a2 0x265c21e8433023a 0x1d4c3a883050e3a 0x20e4424860914d6)) (q (w 0x11ac1a9899f109e 0x211c28f80591082 0x1ffc422881d0af6 0x210c06a883f0072) (w 0x166042884d0046 0x214467b84af0195 0x211c5d085af0b52 0x267c4278085109a))))) (q (q (q (q (w 0x16420f85f50072 0x35441f80231086 0x12bc6504059903a 0x211c031851310a2) (w 0x20fc2358085109a 0x1641f7838d01aa 0x10f401188430072 0x267c42786090ea2)) (q (w 0x81417086e48047 0x2dbc17b80350742 0xd6121858d0332 0x16e42de81ed03ad) (w 0x1661e88b868073 0x18e12b80e1184d 0x53a042c89b0045 0x8cc62040cb8806))) (q (q (w 0x4640b340d59156 0x8ec08c8134821b 0x260452741359392 0x181c24f891a829f) (w 0x15644114167922a 0x59c44586590c2a 0x75e2218832836f 0x114c0f6c25b0fe9)) (q (w 0x31744f689251532 0x22720b3c167036e 0x7d645d81b7893e 0x114a0ebc1d71115) (w 0x6da108c0f901ce 0x1f6a111c55d1376 0x88c419423b894a 0x75e44581d71176)))) (q (q (q (w 0x26a41bf821b1995 0xbc4147821706de 0x1964121893905de 0x85e0eb80690aae) (w 0x85c0eb86591925 0x174c1f985ca8437 0x1f2c254887c8447 0x22044ef8a530493)) (q (w 0x75c32c821b042e 0x85e470802283af 0x86e0eb828711c5 0x114c12d842514fd) (w 0x119c31383631532 0xb1606d8068850b 0x18cc32f84a50fb6 0x2c45642ed9176))) (q (q (w 0x317422942f7850a 0xbdc44e8473190a 0xbb4472897504b6 0x75c471821b0f72) (w 0x2fac419421b9116 0x2bac32f82151136 0x86e0eb821b0046 0xbb62398c5d19a9)) (q (w 0x22b4176800b1139 0xa1c01142ed850a 0x1e404780d485ef 0x506127814080f3) (w 0xe240d980e908a5 0xc1c2908c690506 0x238c005889d0c06 0x2d84631432984a6)))))) (q (q (q (q (q (w 0x239413c84530576 0x22b40b4845f12da 0x5a612988e30652 0x227435e88eb1605) (w 0xa1c011816915b6 0x86c17687b900d2 0x5a60eb88e31116 0x1c435087030b29)) (q (w 0x86e121855b1832 0xbb6201865d00d2 0x86e201865d0435 0x9e4141873109b5) (w 0x198413f43298a42 0x1ef43b28cae86c7 0xdbe22f82ec86d3 0x20921bfc23d07f1))) (q (q (w 0x1aea1c4c8270016 0xe0c006855b00fe 0x2c3d6431b8636 0xc6c1c443af8f56) (w 0x321a18dc36f0806 0xc6c23583bb86a2 0xdbc00684030706 0xbb623582ec8637)) (q (w 0x22c41e8c00b1141 0x1c0c038859487db 0x1974121855b05ba 0xdbc18d82ed0712) (w 0x2c3e6407182d2 0x2c19742ed8f9e 0x144141431b96da 0x165418e80ca865f)))) (q (q (q (w 0xb741298603060e 0x32e235865d0486 0xdbe235831d12ad 0xec5a683690e51) (w 0x165466287b10402 0xa1c3cd82a506de 0xc3c20180cb0046 0x25042cb855b01b6)) (q (w 0x1a412182dd0af2 0x28cc011403b8cba 0xec1d782870197 0xdca01dc169061e) (w 0x1d5c00a801705fa 0xb7622f837b0dc6 0x117c53286e30ead 0x1b8c486801486d3))) (q (q (w 0xda42db436f88be 0xec1b7840305ba 0xca201dc07102d2 0x19742ad80db06fe) (w 0x173c5f985b080e3 0xca40ec823d0b1e 0xe0c201865d0b4e 0xb762358958847b)) (q (w 0x229c194c00b112d 0xdfe59e802286df 0x2a1a1c4c0710711 0xec11e838908d6) (w 0x205a01dc1690cba 0x94c30183070a42 0x1ea432e882305ee 0xbde06d8822847b))))) (q (q (q (q (w 0x8f601d823d02d1 0x38c375806f1045 0x24bc54c812b024e 0xec11e84ff0852) (w 0x5a432e82f6847b 0x8f443e85c90076 0x25dc034403b8076 0x1f2c63488aa847b)) (q (w 0xbde12182e7094a 0x18e21c4cc9b12d5 0xb2c3f484c11542 0x223c30c82f70576) (w 0x22040b4882316d6 0x2dcc01142f78076 0xfe62ff8b5287e7 0x6d60da809f044d))) (q (q (w 0x8a113c36708a9 0xafc4b543679626 0x13040ee4401857a 0x10da0eecb730fd6) (w 0x107422c898b01f6 0x180c2ba44378c06 0xc42276c4a501f6 0x1f3427687c300e6)) (q (w 0x127c252836703ba 0x77601182f702d2 0x345a188c49f0f55 0x2c4494367893e) (w 0x89c22744ed8c06 0x13b44518aab095e 0x156c18389a50bce 0x9e415d82530fb2)))) (q (q (q (w 0xec0b481dd1052 0x22fa0eec02305ee 0x127c450422795d6 0x94c183860305ef) (w 0x89c13c8521106e 0x8c0ee8aeb0076 0x89e2518a0283bb 0x1a213cc4e50f55)) (q (w 0x67c03443079892 0xf261e4840a833f 0x83a023c04710f9 0x2b52227ccc11432) (w 0x258c63644ed8d9e 0x4b6328812c8a2b 0x224228cc0ef18f1 0x3dc5854047808e))) (q (q (w 0x8042ca452d8f9a 0x12c62588cce8aaf 0x17ec20e845b0865 0xc9619280108ab7) (w 0x228a1c4c2990711 0x9b22b1c7ad178e 0x9b62bd81e9085a 0x7262bd830b0391)) (w 0x8a0f8c1f117ed 0x42d984e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,548888),(4,17114169513),(5,8120885333),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(14,1603340847749865477),(17,1474612),(18,1031441426146369683),(24,92915846799445),(26,4888635187877106481868554301153433),(27,1098981675319574661),(28,911158025127205117360901308432),(29,123703179214920),(33,132506520486057),(34,812187196989031197201966637124),(35,9187505487084370067540),(36,948327659004252305221149712408),(37,10884056434532395089986),(42,122060220727455),(44,13423403151),(46,14647043593583743614985),(49,1121499673456222355),(52,168),(56,1085491219013378217),(58,86321931624581),(60,7416442385382524461189),(61,10268778629),(62,950370032562618505),(65,8191322758109472555142),(66,12685000756),(70,1121513419298119876),(75,69218567184781239748165789),(81,99140108531157692871901192),(83,968391031296041094),(87,1013428677306998929),(90,7564070381167729320071),(96,604183051560720600715033223315),(101,16175079476),(102,180325074935878),(104,815244451958202516),(106,6973585418524357132424),(108,810733705034899477),(109,17181253789),(110,1409171),(117,876630),(125,959366236432547868),(128,14647012049144898576388),(129,12986944720490987782175),(132,76775681921120307311411374),(133,119998505593084561550729220),(134,94568671559822),(135,140754603065510),(137,12617996332615759814681),(139,30528587061584317322043412),(140,12819202207),(141,66525621461062),(142,1603340847884836900),(146,8296352310013454361379438493581316),(150,1148554810284638365),(154,8191151593282797183118),(156,120407060545683),(157,75564874335441879278280851),(158,1008923426667438233),(160,15385134050510213914643),(162,38387859393795352796086301),(167,115465624213973144219402310),(175,115758115495227372037423126),(177,140203840512157),(178,5030641768989042602242183387447429),(179,136899466231880),(180,16107044936),(182,8191210156572640796814),(191,14094852773211485651023),(193,13209409044479287631951),(194,222108194734179),(195,5608467797629438206005),(196,139654017458350),(200,1315079681447600132),(201,1315106069726666756),(207,15369281669),(211,851279296895164548),(212,1080973868241920017),(215,161631296610310),(218,8781505959783715446919),(219,131955623329889),(220,139649050722388),(222,7010609517659516248212),(225,123708548259975),(227,812186592452325402544458235908),(228,15385093519762700967996),(233,136905372795093),(234,74961665921338910543388820),(235,16711024712),(238,66527970263092),(239,103915929854108),(240,1711434935388569645),(241,1612345298024652847),(242,140749300818077),(244,15385093519762700967956),(246,11275493510),(247,810733705035423879),(248,3969679664935280474793129573946818689151483950),(250,131956429455472),(252,73752924623199418168090772),(261,1720444884831576111),(263,80273342496881),(264,1080981019094589574),(266,2097327),(267,16712081460),(268,1121514518205604009),(269,8892344072204908306565),(270,122058542743711),(271,131957436039335),(273,633902075796053850299458519214),(274,131402243891334),(275,38387490413872932180148268),(278,70126147069782688925884552),(281,797224555756265612),(282,140753662894237),(285,131951865233505),(286,1556615),(287,8892235962170593083528),(290,16174686353),(291,1148548761762906278),(292,116561655595080),(296,210015244501039),(300,4464621025927757029393),(305,108203546837467422681391177),(306,126035018141776923609833493),(309,13134568225872584024085),(310,15385093519762700967989),(312,103366241058964),(316,136903425425432),(322,131955825385625),(325,14093884496544566591535),(326,9150242659781671559193),(329,1153024870847832212),(330,141304090280127),(331,9372044992012438880411),(332,1711434936193818669),(333,1085491217402503325),(336,797224555756265614),(339,4237314469940709847222841121073646036557709358),(340,117110606307475),(341,118761551454356),(342,1031434827734524040),(343,92914571714612),(347,3481969),(352,846769649349763220),(354,2097309),(355,17114325164),(359,77380661380308927899893917),(360,15237582618668124790857),(362,1153061707238965407),(363,11745411231),(366,1013427027905683604),(367,42540468473845467053829812978365857961),(370,86321931550853),(374,963886878959804444),(377,80273342496835),(379,139652204839009),(380,14315123807345938309124),(381,16108069005),(382,108311694327940),(383,109411205955716),(384,116008275722372),(385,124804368744580),(387,16711983320),(388,111234310058345647269781549),(391,132506252288153),(392,116558433886232),(393,11953868503918762827780),(394,11953940565911115702276),(397,8043744303019680432249),(402,8043753310768690528389),(404,116556353552471),(405,1026932878649892996),(406,13134568224772871069717),(407,12751806599),(412,17181958366),(416,12027664488512367419398),(417,6653234534863066328966780940763144),(418,1031442526463230085),(423,11953868503918762827785),(424,117661570228358),(426,1031441426750709913),(427,9003024534998502449353),(432,7859258841836291530886),(433,140753663148220),(435,14228357217),(436,1013428127350202515),(437,115465993148859566883962927),(439,117661972242534),(442,1603343596663906372),(445,1044958823038181577),(447,140203907596340),(448,15053020595190753755202),(450,112709740839044),(452,517249470738941896732370571442872218198062),(453,113809252466820),(455,15237582624166085582921),(456,120406322233476),(457,92919001415813),(458,136903627808916),(460,17613914012468440440500121121725972484),(463,1837528577726857282),(467,3579060206902842753046),(471,963886878691368984),(472,15238334719805694337094),(473,210015244394575),(474,73753035317184006699909268),(477,534854782361883498803218137221),(478,68629144009654251201440942259461283910),(480,968384434159108228),(481,128452427041132916653998094),(484,8855513638850856059080),(485,932341889620869256),(488,1144030862041358423),(490,8855419053362740609158),(495,2150158272584468679683760567369732),(502,1144031967324389497),(505,14295474228),(508,1031442526463623316),(509,594281345004146896828609216646),(512,2576128490155799620174094440693791),(514,1720444884227965007),(515,32644797613789417134792777),(518,959370086871089305),(519,17114603739),(521,15369494709),(522,136905372377257),(525,14757800630218742456338),(529,1148538315999994054),(531,13208620918393862373446),(534,1121499673254854708),(535,16711950537),(538,118761551593620),(539,968391031363379228),(542,3383679),(544,4686017992406457835593),(545,136904298799273),(551,64382236586409380491083889),(553,131951194325124),(571,594281345004011761899538546821),(579,1085498367919530129),(582,67102393544080884954775697),(583,1004404982089474194),(584,8449590689239293116622),(585,1148538315798208669),(586,846771848238809233),(590,9003024536098215444676),(600,1540284404982276118),(601,285879038751113741322322267948967764501564111989571650),(602,17614238573113873849913672600012554271),(606,14093884496543895789647),(610,1540281106178498585),(613,2089185),(616,2150173131189928875084353894891550),(617,123155772080213),(618,2555846082063747991168796903096350),(620,9187491968584946090036),(621,1425580),(626,136903425990740),(629,71335183677961896652873934),(630,15348200016220977831953),(632,13490069641),(635,118761551241363),(636,954875284611965065),(637,140750106345637),(642,136904567349449),(650,38387564232380473804513360),(652,136903493132441),(656,1564844),(657,1868003),(659,71632581495862568285667336),(660,125354795368533),(662,7822234720708013490204),(663,1130537661184376980),(664,104465417224349),(668,1062977070777794724),(671,968391028141875336),(672,633902075796053850299458535600),(678,16712081637),(680,1153058409174081689),(683,130307430383805),(685,136903627808964),(689,9187523501475093987352),(690,140199679279263),(691,1657456611449118793),(692,487305287043602413890328299680920874065986),(694,1098997070629994675),(695,954846692007116853),(696,12618144960200965808201),(697,105015374389413),(699,906280312266837836901995102278),(702,6653432569299380998138330962509873),(706,1603336999258398793),(708,1098997070629675155),(713,131957301805228),(714,130307430383788),(719,7895967656007152246870),(722,314470321470415540720478142508),(723,16175079581),(725,311994441502579288907440308268),(727,131957436039342),(728,139654017433774),(736,140203907686577),(737,58488181990143065556479070402932736032),(748,34155954888289009623400468),(752,1878068121400131634),(774,9445877012551364354213),(781,1022569605905532875519182446601),(782,17181155473),(783,7674638255618497020039),(784,1720444882952609823),(785,77077876437507517023772829),(789,999894786331893917),(794,1544804498760589406),(797,14093884489946221633567),(799,4686017986908497043529),(800,118761685459079),(801,65289927305010855410024617),(806,16711852233),(818,1769950938648330244),(819,1787965337157812228),(820,1026920232118362265),(821,1751958533056086060),(822,31133049971391631775154196),(823,1842008532686258180),(824,1657386790648406055),(825,972894630655205523),(826,3547445),(827,1391682112034029630),(828,3252489),(829,1153058408905703577),(830,73753330478608783041462468),(833,2892057),(835,3547417),(838,3547423),(840,3252517),(841,6678405983748827086872),(842,3350821),(844,3252519),(846,3350823),(847,14352044320389790793794),(849,1783483730447679532),(850,1819512527466643500),(851,1842030525603495980),(853,1013427027301343385),(855,14794766178158820032578),(857,3416373),(858,15385039467770273890324),(859,8191322758109472555155),(860,279805582297411222429939998742),(862,12685058217),(863,815235655193903188),(865,3252549),(866,29319919505397218072068104),(867,10268844169),(868,1031448024424554697),(869,3252551),(872,1481746407194722384),(873,3481929),(874,1932088225506574344),(876,14942340130748496445506),(877,15237582624165011775561),(878,14610298737421724516418),(879,1031441426616492185),(880,13245334269153927553118),(881,123709756735703),(883,1026900988382969956),(884,122060220833993),(885,900800198816596040),(886,262474421489161483201370275844),(887,3416405),(888,4685981958111276752969),(889,14496768009),(890,140204444410069),(891,136905574195369),(893,3449175),(895,3514711),(899,12618036865013211799574),(900,954843394345042004),(905,3514721),(906,707149264137011284),(908,1143994578694602878),(910,3416421),(911,196271013724220),(913,972895731307323527),(915,3121511),(917,3449191),(918,3481959),(922,860280448701497477),(923,963850593599782998),(929,34156213174251582665654304),(930,80273342496870),(931,12987079838375883300889),(933,1860053722890649650),(934,684627416702812184),(935,1008886589873487968),(938,3121273),(939,981902929958609095),(944,1152991331179356261),(946,3416445),(947,1117012568181407864),(948,122060220711091),(951,125908511531209),(952,14093884491595489370191),(961,1117010365533306933),(963,99517480599700),(975,1031441426146336915),(976,1098997070630109317),(978,64986994743195018181247073),(987,1121520012810723475),(992,2150170653798176453410861072367660),(1004,1458348),(1008,1121515068766961797),(1010,136904567431369),(1011,711649014467035166),(1019,1657386792527716423),(1024,99516339667097),(1025,3911029531088892821543),(1027,314473646385412920766806753312),(1028,118761685844115),(1029,11946786982),(1030,1711563578248929325),(1031,881483432162743517769810878562),(1032,32039670517597262464794668),(1033,1117003217701371920),(1034,9150490364358582894712),(1036,12618036865012607426579),(1039,1144037465621373086),(1045,118761685328007),(1046,16712081641),(1047,14093884496544566468639),(1048,1783483732259881026),(1061,140202833739935),(1065,12483698857),(1066,9371972920119111884869),(1068,140203706269886),(1070,13208364209366475923529),(1072,12101392913613734584325),(1074,17181409425),(1076,7647072599696611569513285185773638),(1078,792713258406576209),(1081,8412562073858579079316),(1083,1116972980930379896),(1085,140754200223957),(1092,140754603163870),(1109,12685000861),(1116,1612356293946564646),(1122,17181311133),(1127,13134568225872584286281),(1132,15237582624166085640230),(1135,1153045214095073481),(1140,12618036868861838114889),(1141,846776247090651269),(1142,210015244501054),(1145,34156213174253781957345348),(1146,108313439240333),(1147,12618009843414641926169),(1148,1031423832416821401),(1149,9408812373322977894601),(1150,3383639),(1151,60450460408816211336028227),(1152,16040476847),(1153,105015844151461),(1154,1720444884228038718),(1155,8043492071200085131404),(1156,1540282755446104086),(1157,3137917),(1158,123709488226505),(1159,968391031363379333),(1161,1612349146651205702),(1163,977347095474798616),(1164,1121515614495309896),(1166,977347096280104984),(1167,140754200223945),(1169,13245271191818223099912),(1172,29319919505397767626555414),(1173,1724931989905735712),(1175,977365238222061640),(1176,977365238222078024),(1177,981899631423717575),(1178,8302021239699488178310),(1179,17114120351),(1182,17114218655),(1183,73753182891143743537709225),(1185,210015244632158),(1187,9150598490336890331256),(1189,9408956492908697215096),(1190,210015244632126),(1191,999917878962102407),(1192,36876406957859438825275430),(1193,118761685925959),(1195,72241877984119475637133508),(1197,572023680713678910),(1198,1153054010859258057),(1199,4685981949314176983048),(1200,7379386762146062336052),(1202,1616854396015837264),(1203,1121530462131003561),(1204,9150274193224595308596),(1205,262470492037476332793191841836),(1206,11946762375),(1209,140754602557599),(1210,2089138),(1211,12752068743),(1212,11342700679),(1213,140202833338510),(1214,1556627),(1217,134153036538004),(1218,13208364209366677250121),(1219,140749300924575),(1220,2924885),(1221,972895731106521223),(1222,7969952819276588228755),(1224,1098995420221563028),(1225,114912388505734),(1226,3449209),(1227,3383655),(1228,954843394345042017),(1229,122060220711078),(1230,4685981961959567392816),(1232,139654017376430),(1235,140753663148201),(1237,140202833453225),(1238,136904768659609),(1239,1873594759349370960),(1240,12617900199),(1241,1157562007659987028),(1243,972863841443577989),(1244,8560320698775009566884),(1246,2271904730338006202848682145497134),(1247,1860056472676524126),(1248,314473646385412919117069566022),(1249,3449161),(1250,29319919473868721810046984),(1251,29319919473868721944264712),(1252,12483698833),(1253,15638241481),(1254,8855504636049311998088),(1256,11990861078954968186946),(1257,1540282755445891091),(1258,118211795427476),(1260,1148555359906676908),(1261,1531278304836354068),(1264,140204578291884),(1265,3514697),(1266,16174760113),(1267,12987016787982039646225),(1270,136905372541081),(1272,77682671366166519336960136),(1273,134153036538020),(1278,12101573072442572193860),(1280,17114603677),(1282,13577312604386918735920),(1283,34155881087822258210652228),(1285,900799097895395409),(1286,103365905580191),(1287,92919269892229),(1288,9002857884217687482516),(1291,2007230),(1292,959370085394522259),(1293,936845489248256009),(1294,7674638263315883761806),(1295,7379409246058533036055),(1296,314470925933311835585707712529),(1297,117108659953811),(1299,279805582297442755326731616278),(1300,1878091761571389541),(1303,96768164659336),(1304,140754200338601),(1306,1855527031841275972),(1307,134705074340055),(1308,4685981960860659859504),(1310,108203546837467422882717769),(1311,34155954870289456265691158),(1312,103367843513964111937658905),(1313,1612349146651058246),(1314,15237506057473788264470),(1316,108504818994115355989278773),(1317,1153058410180911319),(1318,12101573059248230899720),(1319,14093884496544566927454),(1321,140754200305877),(1322,16711950549),(1323,16443228326),(1325,136905574064343),(1326,136904298913973),(1327,959376134184804486),(1328,1143997876692525109),(1329,1013430327178879174),(1330,118761685827731),(1331,140204511600855),(1332,141303955308646),(1334,13356122247),(1335,34156176199688194714189870),(1336,32644723813290777401393160),(1340,4685981958111746195494),(1341,8302007728900404740233),(1342,4464621025928227135520),(1344,4685981958111746293798),(1345,140202833420445),(1348,1603343596529418276),(1349,9445818456959042117839),(1350,1153045214363582679),(1351,972894631594852533),(1352,972888030967963781),(1353,1711434936194211900),(1354,4949502224636011730339409711136900),(1355,15237812302249389121609),(1356,14496768133),(1358,17181409439),(1362,1153058410180911257),(1364,17114218662),(1365,69827109306430),(1366,123709958054101),(1367,103366240018453),(1368,1080980467325198420),(1369,572023678968512543),(1370,8855401035659521876039),(1373,136349911810133),(1374,124807187701924),(1375,1013427024415490181),(1376,12101573059248096681992),(1377,124806717800596),(1379,140202833518761),(1380,140754603122926),(1381,140754602557597),(1382,7822131125819338842196),(1383,13208364209365737611302),(1384,1031441424804364421),(1385,1482927),(1386,12101573059248096747537),(1387,1612349146651205670),(1388,140202833797273),(1390,516135),(1392,1148555358832672879),(1393,12987016787982039638033),(1394,14899601567),(1395,1612345298226036774),(1396,13208332683068834390054),(1397,2089141),(1400,136904298635417),(1401,792725353370058887),(1402,1148515767353024535),(1403,38387453520385336395939878),(1404,1153061708312854694),(1405,1360031),(1408,9261364533069014925476),(1410,1720444882482872351),(1411,125355601207437),(1412,13490004103),(1414,13577312605488041173069),(1415,1116994974048518160),(1416,1458335),(1418,136351589531678),(1423,13208440776058035019846),(1424,108208011336856023962886245),(1425,7674750854955835465861),(1426,6494033123002691993736),(1427,8264848494286016135264),(1429,3137817),(1430,981897982155882520),(1431,118207835963539),(1432,1711437684973281340),(1433,114856365533520330727522364),(1437,9408956494009484279928),(1439,8264952076524132671509),(1440,1612345298225864751),(1442,3992004910464269970325055974527337174386884638),(1444,15089828501747556081668),(1445,1603340847884836932),(1449,1098996520874180756),(1453,14497161369),(1454,572023679639601183),(1457,1144031963700273247),(1458,69827109437534),(1459,1720444884026376251),(1460,2941049),(1461,17114734761),(1463,1085493417432424617),(1464,12101519016052702519301),(1467,136904097587413),(1468,15101141145),(1469,122060220711059),(1471,227057674731582),(1472,1031441426750709908),(1473,1657386792057962544),(1477,124808865546388),(1481,711638567697113118),(1482,886463599641378489965073776712),(1483,136905574195416),(1484,812186592452325406393152118854),(1486,936845489248256133),(1487,12986944721041146249247),(1489,12986944728737324982289),(1492,136905372795096),(1493,136905372664009),(1494,12986944728737324933137),(1496,4685981958111478079561),(1498,4685981958111746310204),(1499,972894630990553221),(1501,1585320401457225760),(1502,1482918),(1503,465523892125557326400555437718122614956036),(1504,16040575151),(1505,118759403790489),(1506,1153058407294771353),(1507,136904768757913),(1509,977398225181523992),(1510,16712081565),(1511,17181958320),(1515,140202833797333),(1516,7969961829224555274374),(1517,136354475212885),(1518,13208377720165357969481),(1520,1062975419631083653),(1521,118759403757715),(1522,2089126),(1523,1044931881915711623),(1524,1458351),(1525,17181409449),(1526,3375225),(1527,38387896287284599861264464),(1528,74961702832839809687953528),(1533,109413353537668),(1534,118761685950662),(1535,1121515609998917656),(1536,17181909221),(1537,1148555360644505769),(1538,12618036868861838041110),(1539,9150292209824074612856),(1540,136905372737689),(1541,77380439978843247753101464),(1543,16108085391),(1544,1031423831812767891),(1546,115758447712288025130352676),(1547,136352260620318),(1548,77380144848956865694474416),(1549,972895726811005060),(1551,38387564200851427920691238),(1552,118761685926095),(1557,218256145440774),(1558,9445881521099331322062),(1560,1121530461124108441),(1562,85772108210200),(1563,8560081976655523029127),(1564,12987016787982039588881),(1565,1603338098971279396),(1566,125906699329705),(1567,1013431976446238921),(1570,3910970977696532979718),(1571,13577312605487772540976),(1572,136904567357609),(1574,122060489294039),(1576,3991987215781190081523141789265487285484634156),(1577,118758598451335),(1578,1008926177124515936),(1579,17181843646),(1580,1360019),(1581,1148554810553540761),(1585,122060287959187),(1587,846776246755074181),(1588,1433769),(1589,954848886466486293),(1590,1720444884026662999),(1592,262472305868963647901279993884),(1593,279808000370424893023302664236),(1594,92919001415815),(1595,8707908163811694452869),(1596,136903493099668),(1597,13909417055807471452239),(1601,1008889887535661109),(1602,117111478493317),(1603,7969952820925856006277),(1604,12618144951404268347417),(1605,12101528030949210136644),(1606,1148541060483326037),(1608,13208724510531811860550),(1610,1153061708783026345),(1611,1148554810285162665),(1613,208914457518133),(1614,12544240880419607224340),(1615,1148555360645005502),(1616,1720444884228038750),(1617,972895731106242695),(1619,1859774),(1620,113263121064103),(1622,12987079847173117173777),(1623,208915732987964),(1626,207265526038605),(1627,17181958385),(1628,936850986806395020),(1630,314473646385412920765866827801),(1631,1148548761964495038),(1632,959370085260206213),(1633,999912929481711761),(1635,70125999545371894375547016),(1640,1540300897656692758),(1641,8265100695865148883040),(1644,9150485859658302169097),(1647,77380144857966263972503728),(1649,1153058409375506585),(1651,140750240465053),(1653,14093884491596093415511),(1654,117111478493320),(1657,15089733919008555704326),(1658,69218862422772157221511304),(1659,572023680713678942),(1660,1612398075388420134),(1661,8449626716386238996644),(1662,8043730788922128744582),(1663,8227819876156455968841),(1664,8560262142083443753095),(1665,12618036868861837647879),(1666,15237506057473787895815),(1670,131957435981998),(1671,1148541614467653830),(1673,29319919442341872734969864),(1674,113263121064126),(1675,116558702321748),(1677,1013431976379195590),(1678,140204444491991),(1681,16175145189),(1682,16175145161),(1683,1103503968993730758),(1684,136905372663977),(1685,17114800368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722917 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5600b801507a9 0x1b3c1ed87f706b1 0xa7455743598e7e 0x1c740e481e91512) (w 0x6a43ca41c98616 0x15d600a8cfc8353 0x11c6238845b10fd 0x11c443e84651121)) (q (w 0x15fe25287ce88e3 0x8d22c7c3f707a9 0x1a7c17c42358cb2 0x16a62d981d685f3) (w 0x2a0c12445b7992e 0x193c2db855d14a6 0x16de01383de8493 0x1726650890b1661))) (q (q (w 0x173e01185fd12cd 0x13602682091889 0x28e22ebc9670f51 0xe6c639404d809a) (w 0x220a2fac5bb0b7e 0x196c3b0865b1462 0x223c44285a91116 0x196c3b042498492)) (q (w 0x92622182488b53 0x2042221c2671525 0x6b453c8a8103d6 0xaec15f82bd14ae) (w 0x189e6508905099e 0x9c3fb8b410731 0x326c58f85bb0b72 0xadc5a5811d0532)))) (q (q (q (w 0x1ddc38e87650e56 0x1fbc31387730eea 0x18642bd85e91622 0x217c45b86130b32) (w 0x1574124849f116a 0x12ca1ccc5cf03ae 0x12f4251850112ca 0x15ec30c851f1942)) (q (w 0x1fdc5a083888967 0x125c58f8b0d0b76 0x1ddc3b2872b056e 0x8c25987730eea) (w 0x226442b88910432 0x186444b82491126 0x125c2db42198af6 0xf7438e8b4b023a))) (q (q (w 0x31b428a877307c6 0x2ac4449857b0432 0xe6442b88971132 0x8665d581d70492) (w 0x864459849f1129 0x158210ccc490492 0xe6630a86110bf2 0x7dc63b43e38b82)) (q (w 0xace15980228967 0x14062bd85811731 0x6860d082b104e5 0x2ca28ac4591319) (w 0xdc0114561844a 0x16de27a8cc2806f 0x192c2f185ed0871 0x14ba1e4c3c9005e))))) (q (q (q (q (w 0x14c4c944398bc6 0x1640488a1d0166 0x14be19b83b080b3 0x8a076c0ed0045) (w 0x178c580425784ae 0x168410585bc8b83 0xe741f0835e8b43 0xf862aa883486bf)) (q (w 0x8a0cac1950045 0x9dc011427384e6 0x9d613a802284ef 0x8a158c2b10045) (w 0x9c401140f581ea 0x173e475802284e3 0x8a07fc25d01fd 0x39401140f781ee))) (q (q (w 0x386070802281cb 0x8a074c0e90045 0x3f401140f181e2 0x17b62fe802281fb) (w 0x8a2fec25d0c09 0x180401146038c06 0x66e0cd80228c03 0xae2129c2530045)) (q (w 0x95401142b984ba 0x6760ce802284ab 0x6aa0d2c1a50045 0x27cc01141ab84ba) (w 0x184e57580228c0b 0x8a313cad30045 0x2b0c011462d957a 0x77e12e81de8c9f)))) (q (q (q (w 0x8a330cb150045 0x260c01146639822 0x3ee07d80228d43 0x8a356c8730045) (w 0x1afc01142938526 0x1afe40080228d77 0x8a372c90f0045 0x4f4011436186c2)) (q (w 0x1c0e5f18022827b 0x8a390ca5f0045 0x2ef401146698cd2 0x1cc612e8b3e8e4b) (w 0x8a35ec6bd0045 0xab4011473391f2 0x36612e80d8855b 0x8a349c6930045))) (q (q (w 0x30f401147398f0e 0x1d7656380228e83 0x8a14dc29b0045 0x284401140d181a2) (w 0x103620680228ebf 0x8a3c2c7a50045 0x9740d34787951e 0x1e4e52e8022834f)) (q (w 0x8a339c6730045 0x104c01142a98552 0x105620a80228827 0x7ba1fdc3fb0045) (w 0x2b4401141ef84ba 0x1e8e578802284bb 0x8a3d2cc670045 0x14b40114437886e)))))) (q (q (q (q (q (w 0x18e03180228a5b 0x8a3d3cbc30045 0x68401141c98392 0x147c2cc8b948047) (w 0x265c36e86cb114e 0x1d4c3a88c7b0392 0x1d04452857b0c12 0x126425382ed0566)) (q (w 0xfb445686190952 0x216c454875d0196 0xe220d0c0691122 0x15ec63d849906d6) (w 0x10f43a987650c32 0x1d763ac82b70ea2 0x169c3e1c4a905d9 0x1824253875d115a))) (q (q (w 0xfb4448885b1152 0x269c01a85208f8b 0xd6034865d061e 0xbb445580df0379) (w 0x25dc14187370952 0x31a445389050576 0xfb4303878300d2 0x6843048751087a)) (q (w 0x283c3e140df9122 0x131c20041bd80d2 0x6f406f42ed899e 0x22440d086070f06) (w 0x22b42a7803481bf 0x1a43e288a501be 0xd630381a10f06 0x2fac17781df05bd)))) (q (q (q (w 0x28044d582cd16d6 0x1a40d080350caa 0x37e253875c806b 0x209a0d0c21519cd) (w 0x49c09580e30b3e 0x6f6451803508de 0x325445685a91161 0x17e445288a70ab2)) (q (w 0x158c413865b154a 0x228c08881bd115e 0x8560558812837b 0x16ba16fc3ef0b1d) (w 0x4cc1c243ed9202 0x5bc0b58767013a 0x5be16d86230b6e 0x117c5468bf10a35))) (q (q (w 0x1dbc44f43ef91be 0x100659888c90952 0x124622b841d0921 0x156620e845911f5) (w 0xa1c3d985c90f61 0x158e15283530076 0x17240b480711069 0xa942b188c911a6)) (q (w 0x1e1c046876f06a6 0x12bc071841d062e 0x1c616e845f18c6 0x2340388a6111cd) (w 0x178c53383170f0e 0x117c071841d06ae 0xa1c3cd407185ba 0x38c03887dd06af))))) (q (q (q (q (w 0x1e1c04682dd0a2a 0x1c620e845f062e 0x83c5db8c8506ad 0x1f72046c3530076) (w 0x10dc0468877176e 0x295422f841d1316 0x178c5338a60811b 0x83c64287a10dca)) (q (w 0x10744c583530076 0x178c3d042dd88be 0x1074473887714ce 0x10744c582dd14aa) (w 0x298c16f42dd88be 0x2cc21abc45f190e 0x1ecc3d88b1f0e4e 0x1b9419882a5050e))) (q (q (w 0x16cc1078357190a 0x262c3b783530076 0xb74046845f083a 0x10043938b1e886f) (w 0x20d2200c8d30662 0xd4c20081690436 0xa943b788c905ba 0x10dc43b808d0dca)) (q (w 0x295422f841d1316 0x321c2018356811b 0x262c21b8877011a 0x23652a845f083a) (w 0x1c6046807106d1 0xc2046c8e910f9 0x1bc210dc83511b6 0x2c10d42dd899a)))) (q (q (q (w 0x173c072887686af 0x65413884a90fba 0x1f64158883512da 0x25465c42b184a6) (w 0x190c3b3808b07fe 0x1b8c0958c210152 0x76c0ec842508c6 0xda643b825b0fb2)) (q (w 0x1c2a0f6c1ed10ed 0x2043cb8ba316fe 0x12843ee8c070246 0x130413f82bb03da) (w 0xd4c0ab8369117a 0x21dc12d897511ce 0x1e5c5878b248103 0x118c5ed41ed83b6))) (q (q (w 0x20d2040c0810c82 0x12943ee4369941e 0x118c45e83690803 0xd5c45780811532) (w 0xce019809a8103 0x26e2aa819d0a71 0x10a424f80351145 0xd5e27f81bc806b)) (q (w 0xda6308849f17fd 0xa0412d859f0245 0x4a40cb89f0886f 0x9ec2cf873705d2) (w 0x9ee0d9823704b6 0x14742a981990a6d 0xaec60f8af7114a 0x16e42bc827b04fe))))))) (q (q (q (q (q (q (w 0x10dc0d688d90e7a 0x136c4588b630b32 0xf941608c691a56 0x1bdc45683571146) (w 0x22bc4538c3110fe 0x9fc12d859e84f7 0x4441b482e10246 0x9ec45783571146)) (q (w 0x22b45e687ce84f7 0x6b415d8c1f094a 0xa0413f88b116c6 0xd5c45188a712ea) (w 0x17e445285e91622 0x15fa13dc27b115e 0x9ec24f889101de 0x9ee41383571146))) (q (q (w 0x9fa10ec2cb0439 0x32da160c2530826 0xda645683578ca6 0x68c29e82030079) (w 0x80e1d185928347 0xde41d183c50ae9 0xc742ff8555127e 0x1f420f85f108e6)) (q (w 0xd5403486df0f3e 0x1a45b7804280fb 0x6740344043863a 0xd562f987d8833b) (w 0xf16210841f0ae9 0xab220fc74100d1 0x9da156c069102a 0xb1c322443781d2)))) (q (q (q (w 0x136e12180688943 0x9443b881517cd 0x21dc1f08d008ac7 0xc742ff8bb70b12) (w 0x22f436482df08d6 0x3fc15645758086 0x341dd42ad80fa 0x10d40578421055a)) (q (w 0x11ac18e85ff0866 0x22f436482df00e2 0x1e5c0b887fb0086 0x1eec2ba87dd02f6) (w 0x33d441a40af80fa 0x7b409b810c855b 0x27405a806d07aa 0x1fec0c087970086))) (q (q (w 0x2bc0be87dd02ee 0x113a04ec07d0f76 0xab203cc45300f2 0x1b404e83f10692) (w 0x1e5c02188e300f2 0x1f740bb87fb0302 0x1f43dd80af02fa 0x2bc0be87dd004a)) (q (w 0x2052036c07d0f76 0x276012807981f2 0xdc40fc80331371 0x27421a8b8b120e) (w 0x85418e85ff004a 0x2052019c38d0706 0x20d204ec013001a 0x288c43b40af80fe))))) (q (q (q (q (w 0xce019809d015e 0x55403981a70565 0x14d401683ab10ee 0x2e2c1b883c51372) (w 0xc742ff84351702 0x9403c8033004a 0x17fc21084328067 0x1fc0344073863a)) (q (w 0x1ce039881500f3 0xb2c0dd8ca719f5 0x1a0c61c409d95f6 0x1fec08384bb023e) (w 0x33c0348813013a 0x16c036807d0f76 0x116445780330fba 0x238c039846b117a))) (q (q (w 0x198c41a40338086 0x1e440a803301d2 0x341298bfa8067 0xd941fd40138026) (w 0xd8421a8b8b0842 0x10c18e80130e42 0x26c1d189cc8027 0xddc41a8043063a)) (q (w 0x4c019831d07c2 0xb7c1f0837c8027 0xc7445e846b0d92 0x329a039c0330086) (w 0x1a42aa867d059a 0x26e021831d0bfe 0x111204ec24100d1 0xcf447e89971486)))) (q (q (q (w 0x33d2057c4b70b36 0x27341c183a306a2 0x24fa05ac5550086 0xb2c4bc80b5194e) (w 0x1dbc019831d0bfe 0x19e4033410d906a 0x1c2c36e811f15c6 0x1c0447e84a30d0e)) (q (w 0xc00280c913a6 0xe08384970976 0x239c3cb822d0135 0x23dc650805f0662) (w 0x1a1c47e843d023e 0xcc03687170e16 0x41c469804311c6 0x4343fd84bb0f76))) (q (q (w 0x15543b788af00e6 0x158a002c07d00d2 0x12943cb87dd0482 0x238c00d800515c6) (w 0x4343fd84bb0086 0x15543b788af00e6 0x94229400580d2 0x129405a87dd17c2)) (q (w 0x1a40198667007e 0x128c36e83530006 0x28fc46d88750026 0x1fec083849711a6) (w 0x1cc02188e3021a 0x1dbc457807d0f76 0x34c002400380da 0x4c03e87bb0006)))))) (q (q (q (q (q (w 0x162f489908007 0x22e2009c4c10c41 0x265c2cc85a10ce2 0x1d6415b8751087a) (w 0x82c10488b8804b 0xfe0f18c508067 0x1a2033c1e30515 0x3014457406d8462)) (q (w 0x135c3b34073911a 0x31ac06c87aa8137 0x3260cd8270816b 0x2c7a004c00900d1) (w 0x66c03440d98dc2 0x168c26483bc821b 0x5f621e88fd0766 0x2b5c39687771209))) (q (q (w 0x664034419b8b32 0x7b60d68c1e834f 0x96c15587a101fd 0x36c32185e904a6) (w 0x1c420e8c2100d2 0x2acc3d641f988ae 0xb2c3ce82bb03f2 0x1cd20fcc2cd0f7a)) (q (w 0x1fe62c874d00fe 0x7e4104cb5d0f5d 0x1ef415d82cb0f3a 0x2c120fcc7bb059a) (w 0x1ecc3d687af0092 0x17ec43d861114aa 0xb343de82bb03f2 0x1263d882cb0f3a)))) (q (q (q (w 0x245c3d78bb10f71 0x181c32d86590f66 0x85630487ba83f3 0x1a2116c42903f2) (w 0x1ecc3dc8a3d0bae 0x8b410a85fb0cb2 0x2c143ba89950e56 0x175a10ac7b10f7a)) (q (w 0x15ec5f7806907ca 0x1ecc3d787b90982 0x17ec32d865917fe 0x151a116c4290c32) (w 0x1cac03f81ad12a6 0x1304476877500d2 0x1c422c898b0f5e 0x8543d6841d0f52))) (q (q (w 0xb2c3ce80490576 0x1ecc28f82cd0f7a 0x203c034407f8f62 0x66c3b981ad0e3a) (w 0x1ee42af89050af6 0xd4c5ae87af0cba 0x1eec3d9851f00fe 0xaec1718215045a)) (q (w 0xb2c3ce87b10092 0x88a024c2cd0f7a 0x27942c680690a9e 0x256c3dc407f8cba) (w 0x1ecc52a87bb00fe 0xb2416185210092 0x1fe16687bd0576 0x2ffa0cdc2090f79))))) (q (q (q (q (w 0x1eec5188c4903f2 0x1a421487bd0336 0xb3415d804900fe 0xc44024c2cb0f3a) (w 0x66e3718b2c80ff 0x8141bd85390752 0x117c42981990aaa 0xdec2c8819a8333)) (q (w 0x22ac03485550332 0xebc22f84a90f36 0x6663d587e50f76 0x1eac0cdc5a71869) (w 0x1fc3d7804903f3 0x114215874a8413 0x16d40c286cb049a 0xe2436c86dd12d6))) (q (q (w 0x129c482828b0c6e 0x131c3b2843d13c6 0x1d4c3a8875b099e 0x8243dc86091556) (w 0x1e743da80070016 0x1eac30c81e70596 0x1ebc0cc87a90a4a 0x1ef4024841300fe)) (q (w 0xb241618521059a 0xb743d641858576 0x17e452d87b30f72 0x1ea40c287bb0a9a) (w 0xb2403f87af0332 0xb343de85210586 0x1fe02482cb0f3a 0x1ecc3b0819b0f71)))) (q (q (q (w 0x6163d887ab0cb6 0x1ed400380df0c11 0x1ce4254869281bf 0x1a4129819512da) (w 0x1eec0fc87b901be 0x37e3d887ab030a 0x1fc06f849f0f5d 0x14843de80490f56)) (q (w 0x12d2024c2cd0592 0x1a9203fc5c30206 0x57c31c40df9936 0x61609e806882bf) (w 0x22420ccc03504f5 0x6f427f8199030a 0x66e07a89d48333 0x74403441f98332))) (q (q (w 0x3c41c9806883a3 0xa6c254801881e3 0x1c0c384806908a6 0x1ccc269420988c6) (w 0x62c1598270842b 0xc2c2548c3b0fa2 0x1c7445a82151166 0x38412b86090ea6)) (q (w 0x1d3c38189311126 0x6640fc80f10412 0x8560ca806881c3 0x38445e84690e05) (w 0x66407882090e9e 0x1bc03440e183f2 0x1a2104c12b01e3 0x17cc13a42238aa6)))))))) (q (q (q (q (q (q (q (w 0x3b4269422d8bca 0x224c39280510246 0x8220fcc1f901c2 0x66407081f908c6) (w 0x7e625287de81c3 0x1e920d4ca0b0351 0x3b406841a5834a 0x8c624f887c81a3)) (q (w 0x1fac17382bb16b9 0x127c15980d11142 0x1a409e824306ce 0x34630980e109fe) (w 0xacc120c2930d7d 0x13fc32f836701da 0x181c27f813d0487 0x22745588c468517))) (q (q (w 0x34414542939142 0x34607080690c26 0x1be54c806f08a5 0x90c1b384690f4d) (w 0x38427f813d0332 0x1054158889e8333 0x3440cc84ff027a 0x95448140d181c2)) (q (w 0x1a2070c2f105d6 0x2aaa068c61301a2 0x4f40ea41998972 0x4f603480d1087e) (w 0x7562f185ef04e9 0x2c121c3671125 0x224c25d87ea84eb 0xa6e24f889e8517)))) (q (q (q (w 0x94c216840d117a 0xab40c28274855b 0x182c61b427581a2 0x214c22989b1024e) (w 0x17b412080c90ebe 0xab6216825500c6 0x2a541c381430d7d 0x49c23e84750c16)) (q (w 0x9541568669034a 0x197c2f6842d00c6 0x9d41208613045a 0x65412987d880c7) (w 0x1cca0d2c2710287 0x6960d286ad04a6 0x2dc09f838d0151 0x13ec04580c50a1e))) (q (q (w 0x76c0f9805108a6 0x1f643138281005a 0x179c3008b070246 0x49c23c82530d42) (w 0x50c0d2806304e2 0x95c09d405184e2 0x464506845310a6 0x7540ca80c918ea)) (q (w 0x146034805104e2 0x34421f818508fd 0x19640704063824e 0x1441388063085a) (w 0x18c4f6813c80c7 0x14602880cb00a2 0x10f426483b310d1 0x1af403440638ea2))))) (q (q (q (q (w 0x1445f480848117 0x11044b0405184a6 0x184c0e1889d1142 0x2c35d80f50196) (w 0x1a2064c05101a2 0x86c4b440e19a52 0x1e8c02880c901a2 0x1a415780d08193)) (q (w 0x3b4064824281a3 0x32602880f501a2 0x225a076c4790a35 0x14407a80d10192) (w 0x2f1c23d83e280a3 0x2f1444040c98ca2 0x127c32880690492 0x3d62a68d2a81a3))) (q (q (w 0x316c06485e31805 0x2f3406d812c8193 0x2f3a096c6510fa2 0x127c254812d0192) (w 0x32632880d106a6 0x1f4c1858a971469 0x19ec2f485f907ae 0x1f543e58337154a)) (q (w 0x2f3406d839881a3 0x1f4a068c47b01a2 0x36e3ea87df0ec2 0x2a440e187b708a5) (w 0x15440b380db08f6 0x324068835313da 0x34416287d081a3 0x8743f740d1893e)))) (q (q (q (w 0x1bc401884af099a 0x196445d88b7116a 0x86403440318cb6 0x22fc01889191102) (w 0x10a4068865b093e 0xa12018c4a90192 0xc413d81670b66 0x2a6410740c98c0e)) (q (w 0x11a406486411012 0x59c303803104f6 0x9ec23480e08193 0x22fa068c6070062) (w 0x1ba06dc65b0ca2 0x1a4234812b1012 0xd4c303803104f6 0x1a2018c0d10192))) (q (q (w 0xc4272406f92ce 0x3cc62984528063 0x326018847501c6 0x16cc0648c790061) (w 0x146401840c980d2 0x4b62ae806881a3 0x4ee018847501c1 0x38406480d10475)) (q (w 0x22ea068c03108ea 0x324068813b14aa 0x73403440318062 0x34669283788193) (w 0x241209dc28916cd 0x10f464d8299007e 0x1cfc39e8765132e 0x147c2dc84a3092e)))))) (q (q (q (q (q (w 0x16641f286190af6 0x4f62358bb6807f 0x48a09fc96d00d1 0x94c09f41438d8e) (w 0x59e0d98068827f 0x2394465837511a9 0x116c2fd8b96830b 0x69620182de832b)) (q (w 0xc9207dc0fb0a59 0x197462b41b381f2 0x8e30080228387 0x1ada038c0711269) (w 0x15ac2d541cd884a 0x7ce17e878483ab 0x15b2060c0c30181 0x15ac4de40c38bd2))) (q (q (w 0x86e17a83de8433 0xca10ec4b70d89 0xcf40be4033841a 0x8b62c0857c82fb) (w 0x147c467862904c9 0x30ec3368069055e 0x104438386f90e3a 0x8dc034423b8616)) (q (w 0x8e611c8068846f 0x1a20cbc19700d1 0x6fc03441c5838a 0x21e0438068837f) (w 0x1a203bc07700d1 0x704034406b80d6 0x6c60d880688383 0x1a20ddc1bb00d1)))) (q (q (q (w 0x73c03441cb8396 0x73e2318c1a80d3 0x906300819d0a75 0xde2121c4db00d1) (w 0x772124c467010e 0x1d340eec20f050e 0xbf43758d250492 0x342124c2ff08a6)) (q (w 0x17fc29d40d1810e 0x148429842559a46 0x9d65b48ae884cb 0x114c41685fb0c1d) (w 0xa2643b865910ee 0x1cda068c47301a1 0x1c241a982490016 0x114c17e82ff01a2))) (q (q (w 0xab616683628493 0x165c0d68653021d 0x29c39b898515d2 0x18243a8899708a6) (w 0xae2087c2490dd6 0x197417882ef051e 0x3bc21d42498d56 0x9243a784a50032)) (q (w 0x9540d3830109b6 0xc0c17e84530bfe 0x18fc05387368033 0xd4c3a2810f0e32) (w 0x114a00cc0190dce 0x2acc38c410f89b6 0x1f9a124c2bb059a 0x1cda124c2490596))))) (q (q (q (q (w 0x197417782491836 0x643a7846f021e 0x114c17f80d10dd6 0x90200cc05105fa) (w 0x73c18d40d19a46 0x644cc410f8e9e 0xe141c8838b021e 0xc443b40198032)) (q (w 0x43e0c380198032 0x2ea4230849f0e9d 0x43c43b8453105a 0x61c0ca8708830f) (w 0x6c4455418788a6 0x73e14182e7032b 0x61c14642418596 0x14f20c3c0190e9a))) (q (q (w 0x20b40e942498bfe 0x114c143828883a7 0x1b9a12ac0190e9a 0x35c229854d022e) (w 0x643a682550e12 0x1d1410781d7066e 0x43c43b81870e6e 0x195c4168614821f)) (q (w 0x114c0878216822f 0x32c229421790ee 0x43c0f94255821e 0x1cea0f9c2550e9e) (w 0x15a42bb8417024a 0x23f440c8337132e 0x1f9c16581c2824b 0x49431f8a410e9e)))) (q (q (q (w 0x16141ae8b710306 0x23f44cb861b13c6 0x1d4c3a8875b0e3a 0x147c229820f05e6) (w 0x7743a283370dce 0x1cdc10b80190e9a 0x34410b860903e6 0x114c17e8303021e)) (q (w 0x1ec62c81f281a3 0x60e2e28202824b 0x1eca0eecd230b99 0x1cbc0a741f38062) (w 0x3164068414f8ef2 0x80e03d80f10382 0x223445783370225 0x26e26e809a841f))) (q (q (w 0x174a12ac41d0939 0xa2626d865d1a46 0x217447385970941 0x464653428d84c6) (w 0x239c37884cd0ff6 0x2932147c8d30caa 0xd52157c79719b2 0xe0c2758539034e)) (q (w 0xac61d58323070e 0xa343cb8cd91245 0x223419b8237013a 0xbc216fc51d0bd6) (w 0x1eec16f835503fe 0x17fc12a88af08de 0xa24471846b0646 0xb7e23683ab074a))))))) (q (q (q (q (q (q (w 0x145c17782c709f9 0x9240e281a7130e 0x234c1c3838305be 0xe9419185ff04aa) (w 0xb7e158846d0756 0x24c15c829102d5 0x2640a4816a8523 0x69c08c82e70522)) (q (w 0xac41248165038a 0x1bc426687fb0a16 0xeac1d2828911c6 0x22bc235888d11a6) (w 0x239c19185ff04aa 0x52623682df0caa 0x1741ae83e90f2d 0xa3c0a089e3012a))) (q (q (w 0x147413187290e5e 0x132426186dd0292 0x195447386190de2 0x21d446d839705be) (w 0x234c19b846f0f76 0xc8c2ff8255115e 0xa24471846b111a 0x25623683ab074a)) (q (w 0x5aa0a0c2af1119 0x212c08c88e719fe 0x77c11082e68293 0x39c05f81490152) (w 0x34447184210876 0x1dc035858b0b22 0xffc05d80b7075a 0x9544578383013a)))) (q (q (q (w 0x11ac44683230bfe 0xb1c65f40a988da 0x291447384af0b2e 0xcdc0838a410226) (w 0xcc1c4411391fa 0x1864510895f0ae2 0x15e41d1884b11ce 0xce43a88db072e)) (q (w 0x52646983371921 0x14240a482d511cd 0x46401983ad0a1e 0x23f446981130ff6) (w 0x239a019c43d132e 0x142428e8c2d04c6 0xeb429e85c10a1e 0x265c0198591034e))) (q (q (w 0x50436786cd0eca 0x234c19b83830b66 0xce66c8797111a 0x5961fe858b0511) (w 0x85c04f806b0171 0xacc074806d0132 0x193c011825d010a 0x67429e85f30c5a)) (q (w 0x17fc19183ad012a 0x1474011828c812b 0x265c29e85c10be6 0x50401986cd033a) (w 0x2542878947074a 0xcdc23787bb070e 0x17fc12a88af11a6 0x238c235888d0646))))) (q (q (q (q (w 0x239a011c46d02ca 0x1fec08c884b0292 0x50436689970226 0xce44688d3066e) (w 0x34421080e90875 0x2a405d807700d6 0xbec2c88033013a 0x59447180230746)) (q (w 0x17fc12a88af08d6 0x234c23787bb0646 0x8cc30f402388da 0xb401583b48067) (w 0x13c05b402d8bfe 0xcc068404f8176 0x160450240339446 0x1c1435484ad045e))) (q (q (w 0x2afa04ac6a70cd6 0x3c4068409980f6 0x96c068409f8256 0x4ac19780d08153) (w 0x1aac08587ca81d3 0x3a400d8abf005e 0x2c1431082bb0d46 0x3a623784f7099a)) (q (w 0x27e27b8099013d 0x2ec0d8809104c9 0x1482089c09d145e 0x287c3d441198122) (w 0x133467b87b28293 0x25345c987f882cb 0x5943ce416b960a 0x18404a4165850e)))) (q (q (q (w 0x32bc251835f054a 0x186414c8a6f12d6 0x126c07488b4812b 0x254668815914fa) (w 0xaf414c86a30216 0x1b6c4f182b7057e 0x2aac3b288fd087a 0x1d6c3ac88970c32)) (q (w 0x2c26687530ea2 0x1fcc44288cd0c12 0x2560b28111000e 0x10f42a48add02d5) (w 0xcdc3048751132e 0x16cc67b84cd0fd2 0x345204ac0950b32 0x3a620e8bfd1842))) (q (q (w 0x2f92085c0e301a1 0x334c094415982ce 0x2ff2094c08702b2 0xc5c3c3416597b2) (w 0x156420e842318aa 0x5ac1a5836082d7 0xaf4401416b883a 0x150c2a2890506d6)) (q (w 0x1664394873f0ee6 0x97c2ec419d8c32 0xa942e441c584c2 0x9561e68ca88443) (w 0x59212ec5ed00dd 0x15cc0344165883a 0x85a130c2830502 0x24f449b825b02ce)))))) (q (q (q (q (q (w 0x7040dd834284cb 0x22cc09185ff00b6 0x6b40b38ae719a6 0x1fbc1658ca70506) (w 0xe0434e852f099a 0x217c19b85710236 0x23f40058893116e 0x278c3a8817d132e)) (q (w 0xc445e86090eb6 0x22044978b5a8383 0xc445e800b0382 0xa260b382428383) (w 0x22020e0c1c11169 0x2b5c56788b300fa 0xc445e800b1126 0x4a6239812880fb))) (q (q (w 0x22fa146c25b12e9 0xa3e0d681c117ca 0x220400581291125 0x70445f8031117a) (w 0x12bc16688588253 0x151c2cb85db11d2 0x1d4447e899700fa 0xa3c0e088bf0c12)) (q (w 0x4a419b8031117a 0x984064407d916a 0x4a60b38b090193 0x147c45982230a6d) (w 0x1f020e0c8b50a3a 0x18dc489894303c6 0x78e30c851f0b4a 0x6362c3818d0a55)))) (q (q (q (w 0x98615185870e3e 0xa22147c4b91a05 0x2be2144cb091a4a 0x318a148c5ad0362) (w 0x158212aca6504aa 0x342157c00d00ee 0x4600b80150022 0x5612d80ff0555)) (q (w 0x28ba00bc46f013d 0x17bc1f6409f865e 0x137c1668a670c92 0x3c403d810e8557) (w 0x7dc0fe81d080f7 0x7de2b3888681e3 0x151203ec07d1145 0x2841ea41fd93b6))) (q (q (w 0x28602780b90126 0x2841ff83f507a9 0x2e607d82708143 0x3ee0c3807b05c9) (w 0x61e0288159051a 0x12a40c3849f0fa1 0xb1e24f8c828563 0x22aa158c2b11919)) (q (w 0xa4616682ad0522 0x1e6a156c6530f36 0x2b64254828702c6 0x18456042d58c26) (w 0xb5616a82b080c3 0xb5414384a90559 0xb541bf82b115b2 0xd9a156c2b109be))))) (q (q (q (q (w 0x2b82158c893030e 0x8dc0368c4713c2 0xac216ac2e70452 0x184c156856f055a) (w 0xac456c856e8563 0x4aa156c613055a 0x181c3c1828d00f6 0x181c23f82ad0016)) (q (w 0x2c1b442b1855a 0x1bcc1ae42df8b66 0x278c19b889307ca 0xb962b786090eb6) (w 0xec45dd84170095 0xa2c0b98103011a 0x2b2c4b987cd0fd6 0xcdc44988571132))) (q (q (w 0x136c32988fd10fa 0x1d6c38982e5113a 0x225c44886090ea2 0x181c23f82b110fa) (w 0x2292025c4cb055a 0x2c045841f0392 0x22b443f86090ea6 0xb7c02582ad0016)) (q (w 0x9d444a408d855a 0x22c554841f035a 0x21f444b889104a6 0x12e02582ad011a) (w 0x1c52046c3dd173d 0xb6c091828302ce 0x18bc2fa4103810e 0x16c0e841738932)))) (q (q (q (w 0x9d604e82e68393 0x13c413a819500d1 0xa141634195813a 0xd1c155428b8096) (w 0x12c14586551a1e 0xa2c00580348517 0xa142b7428b8c26 0x15ba142c04b0516)) (q (w 0x224412c87eb0206 0x5a40ca878b050a 0xa2c449804b06a6 0x2745914285859a) (w 0x1fac1b682590f16 0x61c08189b71122 0x224c1a98169050a 0x564087804b010e))) (q (q (w 0x224c68b828b051a 0x40e145856f0516 0x103c0d2865501d9 0x12c14581030ade) (w 0x194c5e7404b8c26 0x12e1ab804a81db 0xf2c10283a30815 0x1eba081c0910176)) (q (w 0x8a4436418780fa 0x2762102c5bb0b72 0xa160ec82d91782 0x9fc3258d0d0ed1) (w 0xf02142c5ef050a 0x1dc229428b8a7e 0x1174074406b80d6 0x3214145845081d3))))))))) (q (q (q (q (q (q (q (q (w 0xa2e22c841d010e 0x22ac123c1b1048d 0x56420e80828557 0xf3c42c40838096) (w 0xb3420e808308aa 0xa1413f40838096 0x12c3748082850b 0x272c0cf81d08107)) (q (w 0x3e41a242ad80f2 0x6607980188563 0x1c743b284430a55 0x22ac0d88c5881e7) (w 0x1df40498275120e 0x84453e879d02f2 0x13a400884f3095e 0x1ee40ac808309de))) (q (q (w 0xd4c02582cd01d2 0xb66252879a858f 0x12c16680e9058e 0x82405340e986a6) (w 0x3a43d780a788ba 0xd4c04184df0096 0xb1e50b8b5281d3 0xb1a16dc97d021d)) (q (w 0xa1c07442c78422 0x12a074c61306ae 0x321408740a7814e 0x82405380870a7e) (w 0xb62053c04b08ba 0xc5c0ac82cd058e 0x4407480a70f52 0x12c04184ef09d2)))) (q (q (q (w 0xf045fe40a786ae 0x116437283170ce6 0x12c053819b0f52 0x20c27784e90022) (w 0x29e309828701d2 0x12c074828b1101 0x320c053808309be 0x5ac04184df014e)) (q (w 0x3a4053888108b2 0x20e025808309be 0x130411481e50fd5 0x29f424f88a10526) (w 0x197c3048759056e 0x20c0db84ff0c0e 0x59c4cd40a786ce 0x29c11840e9869a))) (q (q (w 0x43e165823c814f 0x9020b5c08305ed 0x66e26087eb09b6 0xaec13a814b0245) (w 0x1b1c12280bb11da 0x141c1eb83e70f16 0x1c4c24f87ab0336 0x18243a8875b087a)) (q (w 0x8c414380a702d6 0x52e25487de814f 0x3ea053c0a706cd 0x3ee11e827f04b6) (w 0x3ec15d850311d9 0x66e0d381d082d7 0x10f4053816b0f55 0x127c45086090ea2))))) (q (q (q (q (w 0x29e1b382870106 0x5ae2d2863b12d5 0x1304009840512d5 0x4429180c083cb) (w 0x9162e488d28183 0xa2e3ea80ef0f65 0x28e44ce83db14dd 0xffc00842c78b32)) (q (w 0xc5c06042df87ea 0x3fc0b28c210ede 0xe543f085fb03de 0x30620e855b08b6) (w 0xf2c050808f042d 0x24c00840a180d6 0x1ac4a380a10176 0x3c247815281ff))) (q (q (w 0x744044802b0052 0x76c15a860d02ce 0xa630e87d90502 0x136c3198367046a) (w 0x1964416860f0bd2 0x8d426d80288057 0xac44984a90fa2 0x1964416860f0bd2)) (q (w 0x18cc070845b08ca 0x10f400981e28053 0x1e2c5d6870b132e 0x8d43f584c10c3a) (w 0x128c24b851f04c2 0x224c44a861906ce 0x2ffc44b889910ae 0x19642d981d7087e)))) (q (q (q (w 0x1b3c051402b8a9a 0x174c0d881888113 0x62c2bc81cb0b96 0x22438e86b5119e) (w 0x136c30e878f00ca 0x1964416860f0bce 0x1534459830b116a 0x12a43e885b303ae)) (q (w 0xac24f87af0e62 0x18cc0148b7701c2 0xae36a814e8053 0xc1c195810f103d) (w 0x17ec060821100de 0x156c22d83950fc2 0xa4319841d16ee 0x28e16581a08113))) (q (q (w 0x53e260849f0fd5 0x7b20a9c49f112d 0x2740ca80690576 0x9043f5418989e2) (w 0xf941498cbd0452 0x686319843f08e2 0x36456b829f0099 0xc1c44a8b330af6)) (q (w 0x1cac15b82990342 0x1dcc3ba87770eca 0xd9c30c849f1942 0xc440db81530b32) (w 0x18aa026c43f01d6 0x90457281a1846e 0x134257814f036f 0x2b41ae404d86ce)))))) (q (q (q (q (q (w 0xf6c19a83c3045e 0xb1c335896b0d52 0x1dd44e187770b32 0x2fc0aa40ad9942) (w 0x40c048806b02a2 0x27413a8521034e 0xfa4115899c80d7 0x81c455806b0f1e)) (q (w 0x30aa048c8811176 0x150c2a288310676 0x15e40c581c117ba 0x93414f8c9b04de) (w 0x14144408091015a 0x166442f88b70bf2 0x12a43e884a70932 0x1dd4395877b0cea))) (q (q (w 0x32843b987650532 0x24645d8619116a 0xa7c0b98b411005 0x22cc2e480d915ae) (w 0x1cac15b82990122 0x1dcc3ba87770eca 0x166442f88b71942 0x24630c88bb116a)) (q (w 0x1bbc39581af03f9 0x1dcc3ba8001061a 0xaf413786370326 0x1a4434c824d053e) (w 0x186441884d112d6 0x1fba000c4a70932 0x2b625784cf00aa 0x25ac00082bd0ced)))) (q (q (q (w 0x129c24c84d10c32 0x8a40e4811e8003 0x25342dd810102b6 0x10f415b801b033e) (w 0x1dac11e82db0d0e 0xa64290876d0ec6 0x2fe30c81e70b06 0xadc1f4822b0b79)) (q (w 0x18dc03587770f1e 0x410382bf1156 0x2b441884d1017e 0x149411185051102) (w 0x166442f88b7087e 0x126430c88bb116a 0x1ae25487d1094e 0x9b4056819d09a1))) (q (q (w 0x217c45b843f06a6 0x147c30c82610af6 0x82c2fa40ad916a 0x1cf43bb83891936) (w 0x6744cb872d0eca 0xcc43f78b1f099e 0x1bc2f48d271622 0x984056888108ca)) (q (w 0x1ac459851f0af6 0x217c45b8091095e 0x129c24c8619116a 0x1ebc44987311176) (w 0xa60148089009a 0xa0c2f7821f0c89 0xf944d7404d84fe 0x328c517857b0e3a))))) (q (q (q (q (w 0x232c0c2888f0e46 0xc1c10888e50372 0x1bd4326830501c2 0x156c22d83950182) (w 0xb3a035c429083a 0x1be41684db0a9a 0x22617b865106ce 0xbdc14284ef0099)) (q (w 0xbdc3288089059a 0x13b2035c02900d6 0x1e3c03788bb03d2 0x3004459830b0c3a) (w 0x12a43e8891f1102 0x36c37a889301ae 0xa403587af117e 0x1ae01383148053))) (q (q (w 0x5dc1f5880711a5 0x18743fd87970982 0x186425287dd0146 0x22f43dd865f11c6) (w 0x1fea037c6330052 0x12943ee84c10482 0xf6449584bc8113 0x23c03b80d48123)) (q (w 0x14c12140ad9982 0x24cc0ee40bf82ce 0x14cc09c83231342 0x2cbc1fc82970362) (w 0x85c073825b18b2 0x17fc26d841d017e 0x148205fc2b11a46 0x59c11e81cb034e)))) (q (q (q (w 0xf4c1e381dc8183 0xfe414b87670a66 0x39c12d8b2f0272 0x115440f80c1042e) (w 0xc69182b1017e 0x136c120841d0bfe 0x1e5c66c8d12817f 0x171c12140c1911a)) (q (w 0x1dc45580bb0362 0x136c30e8cc1011e 0x188413081e281ab 0x10f44cb86190a3e) (w 0x1e5c5d6870b11a6 0x21d446d80d50207 0x7ec05980c081ab 0x15c0298a2f0a42))) (q (q (w 0x11540b3823d0662 0x107444680d501a2 0x136c12087fb02ee 0x2edc1e0844c80a7) (w 0x14e20e805308b2 0x123c08182b50929 0x34411e85210586 0x21d446d888d01aa)) (q (w 0x14c26d82410ff6 0xa2406840539192 0x22f40298459176e 0xd042d2854a80a7) (w 0x63c2f08c15049a 0x1b74337841b0d96 0x1d1c1db83810d5e 0x1a34395871302c2))))))) (q (q (q (q (q (q (w 0x1dcc3ba8779020a 0x147c476815f0ef6 0x4bc0f382bb11a6 0x2cbc3ec827f035a) (w 0x2f4073825b18b2 0x5dc05f88c900a6 0x236c21f82410ff6 0x1864319889f10ea)) (q (w 0x136c04484db117a 0x12943ee84970946 0x2eda029c8bd093e 0x14c037405788b2) (w 0x502029c0290f76 0x13541df83b90da2 0x10fc0ab86e9015a 0x12bc471887511b6))) (q (q (w 0x22ac157824680df 0x22604e8cc1011e 0x1a1c38e832d023d 0xaaa05ec7490e7e) (w 0xb342dc82d50b2e 0x47c1348a92817f 0x2f434387650baa 0x336405f87490e7e)) (q (w 0xd4c15888c90af6 0x238c3dd82cd0112 0xc1421c864a8113 0x6043a189c50b2e) (w 0x2b4037879719b2 0x3e447384f305a6 0x15c44688e307ca 0x1b74080808880df)))) (q (q (q (w 0x21d446d84af097e 0x15c44683e50036 0x1eec3fd817711c6 0x8bc05580c08113) (w 0x19ac4b586a90fee 0x326c5c1820d101a 0x1c4438e8765056e 0x2243a185070e1a)) (q (w 0x236c03787fb02ee 0x125c25187bb10ea 0x23242bd805311ce 0x15c44688e307ca) (w 0x227c25287dd0562 0x15e01488bd093e 0x15c0ac82cd05b5 0x15e014805311ce))) (q (q (w 0x1f7402b86530521 0x14c47388bd094a 0x2ab444f40298052 0x14e01487dd0952) (w 0x15e26b84dd0921 0x1be0cf80770225 0xb6c5bd80590a41 0x2741c680e90142)) (q (w 0x8f408c804e80b3 0x8dc0c14089813a 0x67c19082ad0a72 0x253c2898c6301a2) (w 0x286446845f1396 0x8141eb85990089 0x11604780770176 0xb8417181bb012d))))) (q (q (q (q (w 0x205416d8c590a42 0xc64680837d00f2 0x227c02b805280ef 0x14e01487dd0952) (w 0x12a444f8b211a35 0x23245498763132e 0x18643ee82a500a6 0x12bc12240978052)) (q (w 0xa9402988c9012e 0x14e47188e70fba 0xa6465085a10001 0x1a143b2843d056e) (w 0x40408f86810cfe 0x166406b86191062 0x133c19a802a8003 0x1e5c66c81750002))) (q (q (w 0x234c1a9887511b6 0x3fc28786e28003 0x2007c00f00de 0x1872000c79707d2) (w 0x6c000809d001e 0x149447184ff087e 0x32840ae8904801f 0x1b34343843d023e)) (q (w 0x5d418680610dae 0x35c3cb8cd90002 0x85a000c8d306a6 0xae0448059039a) (w 0x18742878c4d128d 0x10fc00780010056 0x149444f88e309fe 0xd4c02a87fb155a)))) (q (q (q (w 0x23ca007c8e70142 0xac2cc851f07ae 0x114471857b11a6 0x20c43cb86cb013a) (w 0x1b3c39f835915aa 0x10fc1a9830b04da 0x2ab444f887511b6 0xae47188c90af6)) (q (w 0x298c2cc89651641 0x144c3b388d307ae 0x223422f890d187e 0x3c464857b0056) (w 0x2ea007c8e311ce 0x24c285842514f6 0x27430e80ff128e 0x13fc21f83530002))) (q (q (w 0x1fec04d84d711c6 0x15c44f852509c2 0x272c1fb80768003 0x4446845f07de) (w 0x6007809b11ce 0x99c3b9871d0239 0x15ec46985c9149e 0x3c25780011192)) (q (w 0x1eec473861900a6 0x227a000c8e30052 0xa43ee84a917ae 0x6014800102c6) (w 0x2ff4006801514d9 0x12a444f845702ca 0x169c1a980290fba 0x2572006c0290002)))))) (q (q (q (q (q (w 0x2232007c65d08be 0xa4000800f001a 0x362308a368003 0x227444a82210f99) (w 0x1f2a007c8a1112e 0x1f4c650877304da 0x12a43ed87df0faa 0x3425782c5001e)) (q (w 0x294c5258c01123e 0xa40008d1d0cb6 0xa40008461022e 0x3bc006c1270003) (w 0x129444f87dd1796 0x44421f88bd093e 0x264085400f8002 0x301a00ac4630412))) (q (q (w 0x227c25487dd0412 0x3c231800d002a 0x600080310002 0x8ca006c0ed11cd) (w 0x164a007c2a10162 0x272c15685390966 0xa60cf8476802b 0x13c05b8225090d)) (q (w 0xb2c29081ff0402 0x1974204886505de 0x116071807a8057 0x13e2027c9cb0335) (w 0x69c0e885390212 0x14e0ec82390b1a 0x239c4718bb111a5 0x156000888d115e)))) (q (q (q (w 0x15e0c9806b10c1 0x842248115028d 0x1cbc1ad81c70dfe 0x93c131805d0262) (w 0x9bc2ee85df049a 0x1a44361868900ae 0x1b7435780cf054a 0x1b3414c80cd18e2)) (q (w 0x13243b1868b0d62 0xcdc378838f0912 0x22bc46d887511a6 0x239c30c8001111a) (w 0x1232010c4290a4a 0x144c3ee82df026e 0x227c241809d0952 0x1fec01081410596))) (q (q (w 0xe3c25784cd0d9a 0x22bc46983370de2 0x22f43dd8001111a 0x8647188e700aa) (w 0x2a4c64d836b03e1 0x1d8c38d873d0eee 0xe3c24484c90e5a 0x18643788a3d0a3e)) (q (w 0x5ec08f40558af6 0x234a02cc79719b2 0x21d401088c900aa 0x22bc47388e311b6) (w 0x1512010c001111a 0x1d8c4cb8d05035e 0x17636e86990712 0xb2c45581a105cd))))) (q (q (q (q (w 0x13340db87fa80c3 0xe6c479406b895e 0x132406c4077873a 0xdca044c619067a) (w 0x6c4030850b0a1a 0xc143fd82cb0506 0x1bbc37d84311912 0x27043b987750662)) (q (w 0x1f74162806b1942 0x127c20884a9117a 0xc4e5889f01ae 0x1ae30c8001115e) (w 0x28e43ba872b1681 0x186425c8c6d00ba 0x22428f857b0b32 0x2a0456e8bb4812f))) (q (q (w 0x236c43a8c71054a 0x1dc00088af0112 0x2662cc857b0a3e 0x174394877300cd) (w 0x35c20881c50bc2 0x236c43a80970132 0x22bc04487bb0c32 0x15ec28f80770002)) (q (w 0x178202ec8e70b32 0x33ac2e4877304be 0x147c02e84c30916 0x4457806b1192) (w 0x234c3dd88e70c32 0x3222010c8e30042 0x17620884cd0c6a 0x4d405983c91739)))) (q (q (q (w 0x3e40478383014a 0x124c166816f0366 0x1ae25781b680cf 0x22bc45e84bb0ff6) (w 0x60406040778002 0x30c2b240898f2e 0x114c0198af30742 0x252c00781b30126)) (q (w 0x288c249806709ea 0x22f404484850042 0x444688af066e 0x41c35c400f8f76) (w 0x1f7403b800f0ff6 0x445788bd094a 0x3e44688e30f76 0x286a019c97b0ff5))) (q (q (w 0x16408f82df1392 0x41c0b88a450cfe 0xcdc3ee80cf0066 0x103c4468001115e) (w 0x19242cb86470c4a 0x303c0b182cd0caa 0x195416687bb0c92 0xce01088d3001e)) (q (w 0x2ba42cb81ad15f1 0x146c01188c9130a 0x1b4c396814105be 0x2cec3fd820f0dfa) (w 0x103c01984af09ce 0xcdc3dd800f0caa 0x238c4698001115e 0x3e01082cd111a)))))))) (q (q (q (q (q (q (w 0x127c45e81631575 0x840078023913e 0x129403587dc801f 0x19e05682648067) (w 0x2bd418f80f90009 0x74189400584ca 0x33cc361811f06ea 0xe0436e86870e3a)) (q (w 0x28fc38b870d067e 0xfac0c08c391252 0xcc03380050f2e 0x10a41a988db10ea) (w 0x22bc00188c90af6 0x1f74251849711c6 0x8400788d3094a 0xdd2002c0010f76))) (q (q (w 0x1a1c38e811f069e 0x6aa00ec7170e1a 0x9d45918113056a 0x1e5c40983d7013a) (w 0x9aa019cc390a0e 0xcc386801d0e3a 0x12ec51f86dd0d86 0x143fd810702ee)) (q (w 0x125c25184a50fba 0xd4c45788db10ea 0x23242bd8429059a 0x3c46988e30006) (w 0xe00087bb0042 0x1444002c4e30099 0x1954207846b034a 0x3c1668003117a)))) (q (q (q (w 0xe01080230042 0x195400286550671 0x860e188bc801f 0xa0c0d885310801) (w 0x84165800309b6 0x2322010c2cb0006 0x18c42bc858703ba 0x165c11383d70546)) (q (w 0x250c49486190026 0x21d426d80ed11ce 0x1eec0bb81070006 0xcdc01087fb0976) (w 0x1d943bc8001115e 0x234c10786f90dfe 0x843fd84bb0f76 0x8e000888d115e))) (q (q (w 0xa7417482cd11cd 0x63c2cb826f18da 0x2eec1eb86ed0ba2 0x445788db0a0e) (w 0x4c151816a8067 0xcc32988e704de 0x1bb40c7833d10ea 0x22bc46d84bb1776)) (q (w 0x2eec37680d30002 0x23dc48484c513a6 0x1acc47e843d0e2e 0x236c340867f0d0e) (w 0x12ec3dd8177020e 0x234c26d8d250ff6 0xc0108023115e 0x8fa019c8c90002))))) (q (q (q (q (w 0x7443cb81ab03f6 0x34c08f805b00be 0x274c25186ed0036 0x41c46d88f7098a) (w 0x1fec25d87bb02ee 0x22bc46984db1a4a 0x10c01980010042 0x782019c0030046)) (q (w 0x31b400985a50546 0x194c167404d8c32 0x125c5dd804d11ce 0x1d9438587790802) (w 0xcc37c88fd0dfe 0x5dc43a80431192 0x34943fd84bb0f76 0x8c45788d309b6))) (q (q (w 0xa6c00080030042 0x165c2138aa88047 0xb3444486490bde 0x1cc47385db095e) (w 0x23f44cb8a410e0e 0x1f7406780590cfe 0x234c19b85a70056 0x22bc01087fb020e)) (q (w 0x22f432e87bb0002 0xc26d888d0046 0x47c595863c8067 0x3c4174805b0576) (w 0x255c18b85950aae 0x12a444f804308d6 0x22bc0838619099a 0x17442cb8c190002)))) (q (q (q (w 0x197401984031a4a 0x1f740b880cf09b6 0x8c45e80030b4e 0x343dd80210ff6) (w 0xae2001c00309b6 0xbac607823702da 0xb4c32489730146 0x14042cd89d0801b)) (q (w 0xa010c5bf0b7a 0xc043829b19da 0x53415a88f48047 0x4cc2108a190876) (w 0x108409980c50bd2 0x3bc091807b0d8e 0x129444f87dd0067 0x271a02cc003093e))) (q (q (w 0x1b1c3cb83e702f2 0x1f74077812300b6 0x20444f84bb094a 0x22bc46983370006) (w 0x223402c87fb0002 0x38c00c40238046 0x1954273800c8033 0x116022812a801b)) (q (w 0x227a02cc2fb0491 0xc01188bd002e 0x12bc03087dc80bf 0x234c0d886f10952) (w 0xb2c006828311ce 0x8c45e80810ff6 0x17c44688e30006 0x22f2006c001115e)))))) (q (q (q (w 0xc006802316f2 0x67c6638014801b 0x305a00ac9cb0642 0x197444f8c570102) (w 0x8c45e8003002e 0xa02fc88d001a 0x17c01188bd061e 0x2ec43e54003801a)) (q (w 0x363ed87d50fbe 0x1e643c78bb10f11 0x8e3c687950f22 0x42bf84a50019) (w 0x9bc1258b10801b 0x1a7c34a86c100ae 0xa6459884ab073e 0x1d8c35886cd0c62))) (q (w 0x186419b80cf071e 0x12a437884c90986 0x1fbc45b885f054a 0x1f4445a86f1099a) (w 0x22ec44088bf1146 0x34ac000800d030e 0xd8006 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429388853),(1,16643981365),(2,9445881515600766558398),(3,548888),(4,2089132),(5,8120885333),(6,8855446071658748510261),(7,140203840512190),(8,14631420108),(9,1720444883153936415),(10,72543998799092186361168005),(11,15101239449),(12,117108257235078),(14,3936522552265619299470093817521707383928307732),(16,33618195134648570349399342404619977174844850061360),(17,76775644991608310876733456),(18,13909417050858997809199),(20,72544109497560028454912133),(21,132506252083345),(22,8560320691627042611333),(24,2039961),(25,959354142341668917),(26,117655865049173),(27,1098981675117879348),(28,911158025127205117360901308432),(29,123703179214920),(31,2576145826152975343767178990600245),(33,132506520821961),(34,972894627769262133),(35,9187505487084370067540),(36,12819038232),(37,17114497145),(38,4259959583220652617865709831458995492438319135),(39,1031434827399012488),(40,1253428),(41,76775681921133502457774253),(42,2576145826152975343761681432461365),(44,72543998803594136385781901),(46,38387564200843730735063065),(49,7647072599696611718132072821891142),(52,127555161342088),(53,10671595615),(54,1450159),(55,1031438674414411909),(56,1013430327111753862),(58,86321931624581),(60,13490004101),(61,84122438541365),(62,123159664861280),(63,479135186863207427197262271050928605102111),(65,17114521721),(66,12685000756),(69,1548340),(70,12987016787981033013279),(72,314473646016451016044577366048),(74,60452120723882431667167285),(75,1416251145350903116105522701243098738740076569),(78,1450129),(79,855780697365053575),(81,17181171869),(83,7933054824775393484853),(84,12013584516),(86,959354142341603461),(87,15237519568273341603919),(90,954848893110493205),(92,6936714435726596800540),(100,15570616456),(101,16175079476),(104,9798992004),(109,141303955308640),(110,1409171),(111,122115527793020603333984300),(112,16712081624),(114,86321663205428),(117,876630),(121,126035018209345214893277237),(122,17114800357),(123,86321663090740),(125,968378384026640437),(126,117107988668468),(134,11074052148),(135,1302663),(139,136905372737752),(141,66525621461062),(142,1603340847884836900),(146,968365189618540678),(148,15570903175),(150,16712016073),(156,120407060545683),(157,1720444884026368059),(158,1013427027636887685),(159,1105972),(161,10268868753),(162,38387859393795352796086301),(164,7379409281793667956759),(165,139648446742613),(169,14227914849),(172,2089095),(177,140203840512157),(179,1368199),(180,16107044936),(190,1860056472005304399),(191,14094852773211485651023),(194,13135225826743250042948),(195,123159664394264),(196,4706016727398668808901124619542622),(198,1603336999258202157),(200,1315079681447600132),(202,1044945627220517009),(203,11611185285),(204,572023679639806014),(206,8437796866045212761223268288266271),(207,15369281669),(209,604183958513249633632395526277),(210,123709689569481),(212,1080973871396167761),(216,1433767),(218,8781505959783715446919),(219,14899470493),(220,139649050722388),(222,117658012614742),(223,15637815463),(225,16175079614),(231,12752126109),(232,127555161325704),(233,16712081621),(234,38085258954455229361668140),(235,16711024712),(239,103915594154037),(242,519972560441801815532257888515025644388383),(244,15385093519762700967956),(249,16710942744),(250,131956429455472),(251,1657456617690325089),(252,139648446742625),(257,15637618825),(266,11611185204),(268,277332120254960645426268094510),(269,262470492258846274375459053572),(270,3579060206902842753032),(273,16712016101),(275,38387490413872932180148268),(278,812186592932053344499106627633),(280,116561655111752),(283,1450157),(285,3800484190580992712726),(286,1556615),(288,11812462749),(296,210015244501039),(297,1466420),(298,972895730435154067),(299,12013690932),(300,4464621025927757029393),(302,136903694819380),(304,549494686453506093),(312,103365100077108),(313,1098981675118133300),(314,12752224401),(315,1098976176620339252),(316,136903425425432),(317,117658012811350),(325,959348641091518488),(326,2089107),(327,103367843513969610435272711),(330,141304090280127),(332,1711434936193818669),(339,4237314469940709847222841121073646036557709358),(340,117110606028852),(345,12684861492),(347,3481969),(352,1876020),(354,2097309),(360,15237582618668124790857),(363,11745411231),(364,85772108308504),(365,104462598307893),(366,4685981958110806876191),(374,314468810017930061362114166815),(380,2150183033198864486649485104529412),(387,16711983320),(388,111234310058345647269781549),(392,116558433886232),(404,116556353552471),(424,117661570228358),(427,2089201),(435,14228357217),(436,140202094755926),(437,115465993148859566883962927),(439,117661972242534),(442,1603343596663906372),(448,15053020595190753755202),(452,517249470738941896732370571442872218198062),(455,15237582624166085582921),(467,3579060206902842753046),(471,963886878691368984),(488,1144030862041358423),(502,131957436039346),(505,14295474228),(515,32644797613789417134792777),(535,16711950537),(538,118761551593620),(539,9002970472558433034292),(542,3383679),(544,4686017992406457835593),(571,594281345004011761899538546821),(600,1540284404982276118),(617,123155772080213),(620,9187491968584946090036),(621,1974449),(632,13490069641),(640,812186592932053344499576414278),(650,7933059331129169125523),(656,1564844),(657,1868003),(659,71632581495862568285667336),(660,125354795368533),(663,15238334719805694337097),(664,104465417224349),(668,1062977070777794724),(672,633902075796053850299458535600),(678,16712081637),(696,12618144960200965808201),(703,117658213949526),(723,16175079581),(724,9187491928450087575653),(728,139654017433774),(740,4685981958111746572348),(758,16712114228),(766,1117027413064843317),(769,16443416628),(770,134153036398644),(777,2089012),(781,1022569605905532875519182446601),(782,17181155473),(799,4686017986908497043529),(806,16711852233),(816,136347495333918),(818,1769950938648330244),(821,1751958533056086060),(830,73753330478608783041462468),(835,3547417),(858,15385039467770273890324),(865,3252549),(868,1031448024424554697),(876,14942340130748496445506),(878,14610298737421724516418),(888,4685981958111276752969),(893,3449175),(895,3514711),(905,3514721),(910,3416421),(914,1359924),(917,3449191),(918,3481959),(923,963850593599782998),(929,34156213174251582665654304),(931,12987079838375883300889),(938,3121273),(939,981902929958609095),(946,3416445),(948,122060220711091),(952,14093884491595489370191),(969,136904298913844),(1025,3911029531088892821543),(1029,11946786982),(1030,1711563578248929325),(1045,118761685328007),(1046,16712081641),(1047,14093884496544566468639),(1066,9371972920119111884869),(1092,140754603163870),(1109,12685000861),(1122,17181311133),(1127,13134568225872584286281),(1140,12618036868861838114889),(1142,210015244501054),(1150,3383639),(1151,60450460408816211336028227),(1152,16040476847),(1154,1720444884228038718),(1163,977347095474798616),(1166,977347096280104984),(1172,29319919505397767626555414),(1175,977365238222061640),(1185,210015244632158),(1190,210015244632126),(1192,36876406957859438825275430),(1210,2089138),(1220,2924885),(1221,972895731106521223),(1227,3383655),(1238,136904768659609),(1241,1157562007659987028),(1247,1860056472676524126),(1248,314473646385412919117069566022),(1249,3449161),(1250,29319919473868721810046984),(1251,29319919473868721944264712),(1253,15638241481),(1256,11990861078954968186946),(1265,3514697),(1267,12987016787982039646225),(1278,12101573072442572193860),(1283,34155881087822258210652228),(1297,117108659953811),(1299,279805582297442755326731616278),(1300,1878091761571389541),(1303,96768164659336),(1311,34155954870289456265691158),(1316,108504818994115355989278773),(1319,14093884496544566927454),(1322,16711950549),(1323,16443228326),(1325,136905574064343),(1330,118761685827731),(1332,141303955308646),(1336,32644723813290777401393160),(1340,4685981958111746195494),(1349,9445818456959042117839),(1353,1711434936194211900),(1358,17181409439),(1364,17114218662),(1370,8855401035659521876039),(1373,136349911810133),(1380,140754603122926),(1382,7822131125819338842196),(1383,13208364209365737611302),(1387,1612349146651205670),(1396,13208332683068834390054),(1410,1720444882482872351),(1412,13490004103),(1416,1458335),(1427,8264848494286016135264),(1432,1711437684973281340),(1440,1612345298225864751),(1442,3992004910464269970325055974527337174386884638),(1444,15089828501747556081668),(1453,14497161369),(1454,572023679639601183),(1457,1144031963700273247),(1458,69827109437534),(1473,1657386792057962544),(1477,124808865546388),(1489,12986944728737324982289),(1496,4685981958111478079561),(1499,972894630990553221),(1503,465523892125557326400555437718122614956036),(1526,3375225),(1536,17181909221),(1540,136905372737689),(1541,77380439978843247753101464),(1562,85772108210200),(1564,12987016787982039588881),(1590,1720444884026662999),(1605,12101528030949210136644),(1613,208914457518133),(1614,12544240880419607224340),(1615,1148555360645005502),(1616,1720444884228038750),(1619,1859774),(1622,12987079847173117173777),(1623,208915732987964),(1626,207265526038605),(1630,314473646385412920765866827801),(1647,77380144857966263972503728),(1649,1153058409375506585),(1657,15089733919008555704326),(1659,572023680713678942),(1660,1612398075388420134),(1664,8560262142083443753095),(1681,16175145189),(1682,16175145161),(1685,17114800368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722917 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1ec202bc0310f79 0xf4c1f6405f8062 0x178c2f48ac91112 0x19344d980618c1e) (w 0x19341b34067825a 0x224a039c00d0006 0x1cc3e8864d0952 0x11a006c003001a)) (q (w 0x196c52a8c010952 0x1ce00680030002 0x1ee203bc27b0f59 0x10bc00140818062) (w 0x2d12039c00d00e6 0x129c24c80550e52 0x8ec0f48407020e 0x30043e9851f0af6))) (q (q (w 0x1f1c27f842f0f96 0x1e6c32d87d50fae 0x29543e680b50062 0xc00087cf0062) (w 0x3603987db001a 0x322c20c801f0cc9 0x14bc4e188e90d2e 0x104385870f11fa)) (q (w 0xf9419b89c70a0e 0x120418380468083 0x1ce653867c80ab 0x67c193802d08ed) (w 0x8f439b402d81f2 0x88c1658a23005a 0x186465e88a50fda 0x22a442d800d007e)))) (q (q (q (w 0xf940008003114e 0x22ac0df82e8805b 0x19242f789011552 0xe2201fc2cd1112) (w 0x16743b28c9f0c2e 0x1d0c38685970b36 0x125c01f84af1746 0x1e342bd81770946)) (q (w 0x187430788a50fda 0x194407a82cd0146 0x21fc1f2802d1162 0x22a442d85fb001a) (w 0x19340018001114e 0xb600180011146 0x21e511810f01a1 0x10f414c825103c9))) (q (q (w 0x125c386870b0eca 0x12e430c84a30e8e 0xe7424b8bbe8113 0x8744e2870b11fa) (w 0x12e40c0806513ce 0x6c056802307ca 0xf9404487f3010e 0x219c46688b5110a)) (q (w 0xb4319800d0002 0x23e05680868113 0x47c111805b00d1 0x15146798883035a) (w 0x2342ed8381012e 0x1fa422384b102ee 0x1cac47f81110292 0x1c4c25c84a3051e))))) (q (q (q (q (w 0x1a1c3ba86fb0ef2 0x221c2cc8c6d0ef6 0x1e2404e808f1762 0x31b43bc87131872) (w 0x16e2cc84b91762 0x16e4280839d13a1 0x130c19b85991916 0x1cf436686f10992)) (q (w 0x23c1c7802307d2 0x220437884cd0fde 0x22402d885f116e 0x10a400680030002) (w 0xc326802d0c66 0x83440681d480b7 0x1d9415b8c9b0b7e 0xe9c38687110e3a))) (q (q (w 0x5dc1f285070e86 0x22142bd81070976 0x28c32688c10fe6 0x22d446a8a6901ea) (w 0x23632880a28113 0x32049c88f0fd2 0xfc3074097836e 0x404b8b630ca2)) (q (w 0x12bc001800d0bf6 0x1060208a26807f 0x28c328808f0045 0x25e328861c8047) (w 0x60401187fd0f02 0x23fc000804102ee 0xb402d8089007e 0x72011c003001a)))) (q (q (q (w 0x1b7419f8cf30d86 0x24a451f84970702 0x5dc25188830a0e 0x221c04980f5020e) (w 0x23fc2148023111e 0xb402d8089007e 0x223a00ec003001a 0x741f281a9012e)) (q (w 0x7602d800d0006 0x8e03c8b0901a1 0x76001864d0039 0x16c00e8d2b117d) (w 0x234472401d8006 0xb625d84b90ff2 0x6c40da80a904f9 0x231c13a806f1156))) (q (q (w 0x23b402685970576 0x1d943bc87f91286 0x1be437f809d011e 0x24a422583d70352) (w 0xfe251849710e2 0x2d243fc801b010d 0x2441c0803f020e 0x235c44584970c32)) (q (w 0x34ac47284a310e2 0x1e52016c02d11a2 0x5dc0c087f9011e 0x23440068ab5005a) (w 0x22ec00088ad0006 0xd4c0b4402d803a 0x1ef200ec01d005a 0xb63d98bb11a56)))))) (q (q (q (q (q (w 0x10a40018475122e 0x400e818700ee 0x281c1828434807f 0x3bc183805f0a3e) (w 0xb60f98337005a 0xc01680310f51 0x740c38077001a 0xc326803f0002)) (q (w 0xb40408002805b 0x760018a55003a 0x2242016c0310f39 0x7400088a3093e) (w 0xfe11888808063 0x154183849f1165 0x408884810006 0x54c45a4041803a))) (q (q (w 0x233c4c48c9c80b7 0x402a841101ae 0x10402d857b0222 0xfc001801d0062) (w 0x127c13c403f803a 0x401f81870083 0x225201fc01d0006 0x6540c48521009e)) (q (w 0x30e43c5809d09e2 0x12e452787790e26 0x19c450404f8c32 0x127c0a9812d009e) (w 0xfc00e800d0006 0x1ac3f7404f8062 0x2a202ac8b500ba 0x2d2400d8b110252)))) (q (q (q (w 0xcf437d8381088e 0x15465089c10eea 0x22dc42f84a70932 0x1fbc30c812d0822) (w 0x18200dc8b500ba 0x4b400d88bf01b6 0xc018804f1126 0x6e01f801d001a)) (q (w 0x61c001801d0081 0x7d200dc0010036 0x3200dc01b003a 0x6c001865b058a) (w 0x6e32d82c4801b 0x224400181d30019 0x12a43e7401d8002 0x3841a984810036))) (q (q (w 0x408885b303ae 0xc006801d0852 0x41a98c0a803b 0x3432c882d0222) (w 0x342d981d70006 0x153402340318006 0x4070842f08da 0xc6018800d0006)) (q (w 0x147c185806514e1 0x1f543e9877f066e 0x17a42a085790952 0xb142a6802b0c1e) (w 0x136c00e882d0c66 0x10a408880e10902 0x16cc0eb83530002 0x149a01fc003001a))))) (q (q (q (q (w 0x150419b851f00ca 0x235446588550f32 0xac30785e906ae 0xd4c240803f0a9a) (w 0x40eb80e109b6 0x3441681110b66 0xc400e84290006 0x7600680030cb2)) (q (w 0x13fc32c8ce31815 0x4001800d105a 0xc1a9801d04f2 0x1ea402187b08057) (w 0x26b432687a88063 0xc006882d003a 0x7400182790056 0x11b408b800c8057))) (q (q (w 0xc000801d030e 0x30243d5403f8056 0xc0158187007e 0xae000801d001a) (w 0x195c600403f893e 0x400e803f030e 0x2ba2020c00d0006 0x17a414081ad1492)) (q (w 0x1ec4185851f0c1e 0x302441687b30082 0x195c03b802b0822 0x400e803f030e) (w 0x16cc0eb800d0006 0xd42000c003001a 0x1da2001c3731a02 0xa0c25781ad19f2)))) (q (q (q (w 0x265c1658b11137e 0xa1c000400d8b32 0xe2015c7b3003b 0x343ce8cad0026) (w 0x1eb42cc843d0f6a 0xadc0158bb1004a 0x1d443ad87590e26 0x1ebc3de860907ca)) (q (w 0x96000801d0f72 0x2d04116880d01bd 0x1b6401082f90d86 0x128c1ae801f0dba) (w 0x2bc19b8c8b003f 0x278c15b84970056 0x1d6438e8765132e 0x18243a987510eb6))) (q (q (w 0x1ed43d787ad07ca 0x10a400e80070f72 0x4012804b0106 0x150c40185448043) (w 0x1e7414c82ec804b 0x328430c8905196a 0x20c3de8599001a 0x1ed43dc80070f5a)) (q (w 0x1d4421e87530eca 0x400e802b0c12 0xac22087b88073 0xe601c8001003a) (w 0x1ef4024800f0041 0x229a007c01d0072 0x8600088b5014e 0x444980a71121))))))) (q (q (q (q (q (q (w 0xfe1b488b08073 0x12c45f80a71161 0x20c45340418002 0x89c4a1404391aa) (w 0x9043ce80130982 0x1ef400384a50f36 0x7400784db0106 0xac3048751087a)) (q (w 0x16c466f40138002 0x1c42bc8a8b0022 0x1eac0ef8caf08ae 0x1e6c61a82e9054a) (w 0x4c3d785a70cba 0x1ef430487530eca 0x3c26d80010106 0x1eb400e8049047a))) (q (q (w 0x147c1304011803a 0x15e43aa8cae8027 0x67c0e8802f0a72 0x34400987b11a46) (w 0xa8c024823d01ba 0xac00784db0c32 0x43d680830f7a 0x4600881e7003a)) (q (w 0x12416881c30f5d 0x443048751001e 0xbe00e80010056 0x6b43228597159d) (w 0x12413f82830bde 0x3c01787bd0ca6 0x443048751132e 0x3e00e80010056)))) (q (q (q (w 0x4646580831149 0x14c401181b100d1 0x223a011c2cb1446 0x2282015c87f0106) (w 0x4e43ab402f8096 0x1dc40bf404794ca 0xec000404f8992 0x12943d74055801e)) (q (w 0x11a02dc01d00aa 0x262c06880e70a2a 0x107402d879b176e 0x7400787a908b2) (w 0x7402a87af0622 0x2fb2023c01d0f5a 0x20c3de87b3001a 0x11c000801d0f5a))) (q (q (w 0x147c079819c801b 0x1ec42bd87b30026 0x1ed422f80150c32 0x343ce80830f7a) (w 0x11c2d982db00f2 0x43d68049047a 0x4e007801d0f52 0x1eb40418cf70f79)) (q (w 0x4c3d784c10f66 0x1ef4023800d0f3a 0x7400087ad0106 0x63c251821a801b) (w 0x15ec1ba852b092e 0x1c743da800f0a3e 0xa2009c01d0ea6 0x1e74043807901f2))))) (q (q (q (q (w 0x560ca877d04b2 0x2a4c30b80050c8d 0xec32a85b30092 0x16007801d0002) (w 0x21c3de819d0f39 0x14ac09e81630e3a 0xa9413382a30f36 0x1ea421f83af0f6a)) (q (w 0x15ec3d9851f0b66 0x74006800f0076 0x143de40298002 0x18243a987651662) (w 0x4007803b0052 0x1ca002c01d0f5e 0x17fc0d280030706 0x1ec44e5831d0d92))) (q (q (w 0x11ac01d85b3000a 0x3c3d487af075e 0x740068049087e 0x8c3ce40038002) (w 0x128c3cd8497009a 0x1ea46928007094a 0x2c3d5803109b6 0x10f43a98765001e)) (q (w 0x400186090ea2 0x1ef400e87b3001a 0xa002c01d06ae 0x52011c01d05b2) (w 0x1ec418e89cb0092 0x1ecc3a880af0026 0x143dc80030c12 0x34000800b0f56)))) (q (q (q (w 0x8c007801d0f52 0xc02281268007 0x2e8c0a18798800b 0x3bc01987fd16c6) (w 0x7e4001801700fa 0x1c4c03e8357111e 0xc00b86090eb6 0xc9c0d1400d8002)) (q (w 0x8dc0cb81d10abe 0x25d40048ca70bd2 0xb3400c807b01a2 0x43038159051a) (w 0x7c4fe40098006 0xcdc24b83e5015e 0x2446a888f11ca 0x278c15b800d03ee))) (q (q (w 0x1d6438e8765132e 0x18243a987510eb6 0x1f42148111000e 0x260008003002e) (w 0x24002c4730009 0x2e2c02c40098006 0x360cf8327007a 0x2d0464d818d00fd)) (q (w 0x4428f8b830af6 0x1e340bc84a3001a 0x1c01987ed00ea 0x1cdc00c88a90222) (w 0x22c4146807b02b2 0x1c7401583e50b66 0x1d444cb87530eca 0x1d6415b875b0e26)))))) (q (q (q (q (q (w 0xfc00181bd0c12 0x15fc00080090086 0x140048003037a 0x295c03140098006) (w 0x22ac10c81b10666 0x234426d82e7092e 0xa2c3ea8033012a 0xaec10984a50946)) (q (w 0x1c0cc860916ca 0x12e400080030222 0x73c3e5400d910a 0x136c0cc82bb094a) (w 0x18fc25c8cf702d2 0x1f40028001001a 0x360018009002e 0x1e3415d809d039d))) (q (q (w 0x1fb45b18ba316ba 0x1c4c25287cf0066 0x443f86090eb6 0xc0de80090c66) (w 0x160018005001a 0x4002804b07a1 0x1419480008013 0x12940e787cc801b)) (q (w 0x136c00281990576 0x18fc25c8cf702d2 0x2c00680090002 0xb2c566400f8002) (w 0x136c34d82ef0a5e 0x15c444e86d90cba 0x1d4447e817d071e 0x1c19b86090236)))) (q (q (q (w 0x226400680090222 0xc007807d0016 0x21f2003c0050002 0x14003892f16b6) (w 0x4001800f0016 0x224401a8000800f 0xa002c007000a 0x95409240078256)) (q (w 0x2d6c003882b00f6 0x22ca003c0050006 0x28bc691818b0d6a 0x31c59381670192) (w 0x17da004c4db0246 0x14c14a85230bfa 0x80c12d84250272 0x24290807b0242))) (q (q (w 0x12a43e880fb118a 0x29c440860709b6 0x117423184670072 0x18243a9843f0006) (w 0x40028083000e 0x3ec15d894c8013 0x2445d8599087a 0x1d4421f80210082)) (q (w 0x117423380a70c12 0x1400384630002 0x10fc01c84d30006 0x117423380a708c6) (w 0x40018005000e 0x412b84368003 0x20bc15e82a68007 0x12ac30c8b050936))))) (q (q (q (q (w 0xacc05c40058eca 0x1e0008367094a 0x9da004c00104e5 0x4138400d8002) (w 0x4600080fc801f 0x17b2009c0010321 0x430140158002 0x660008252802f)) (q (w 0x21200ec0010c09 0x4309401f8002 0x8e00086608043 0x1c92014c001006d) (w 0x4065402b8002 0xce00087928063 0x136201ac0010551 0x41f940378002))) (q (q (w 0xee00080e48073 0x14201ec00101ed 0x4086403f8002 0x10e00082148083) (w 0x972022c0010581 0x409f40478002 0x6000808a8093 0x223201ec03d01a1)) (q (w 0x227a01bc7a9006e 0xbc44f404b8066 0xd401480d0805f 0x1040064029802e) (w 0x3a006c0170022 0x4014404d8082 0x132028c0190092 0x342008c0d10022)))) (q (q (q (w 0x124021804101ba 0x14402480070083 0x4601a8010800f 0x1e00380511125) (w 0x1a01ac03b0079 0xd4269403b893e 0x1240008041001e 0xb5a003c0070076)) (q (w 0xd43ed403b8362 0xfe01f87ba807b 0x3a018c031000d 0x227400084a9007a) (w 0xc402880410092 0x19ac34780128063 0xc42cc8ad68027 0x3c01a8aba807b))) (q (q (w 0x14402080010096 0xce00380490066 0x2252009c0270025 0x4a013c0450a52) (w 0xdd408e836b0276 0x7ac38e873d0eee 0x29e439489970e5a 0x18642cc8951007a)) (q (w 0x1f52009c0310af6 0x9c0098867028a 0x3c01a802b035a 0x124020800101d6) (w 0xcc009c03100a2 0x22bc2d488a6804f 0x1c01388a50026 0x7a009c0450062)))))))) (q (q (q (q (w 0xb2c11e80110076 0x13c00287f10023 0x1d4c3a888fd087a 0x59c021880a800b) (w 0x6400b80290012 0x1f4c00286088013 0x13fc43188c30072 0x1c009800b0062)) (q (w 0xa740044005808a 0x18243a987651662 0x92002c031000a 0x166428f83090276) (w 0x2cc44cb871d1132 0xadc1b587530eca 0x22542bd86190eb2 0x143048751087a))) (q (q (w 0x114009800b0062 0x4c21f800506de 0x1f5402e87be800b 0x2600980310f9a) (w 0xa743b98a290039 0x15ec30c85c9149e 0x11400288c90062 0x133400887fa8017)) (q (w 0x1400988d30016 0x17401f400b802e 0x8c01880050026 0x234c002800b113e) (w 0x2474023400b800a 0x1400384ff006e 0x295400340058016 0xb7400240118016)))) (q (q (q (w 0x2c00981f3005a 0x10bc43e40058062 0xc400382dd00ba 0x14008800b0026) (w 0x6c25480088027 0x2c00387eb0013 0x225a00dc011000a 0x1400d80130012)) (q (w 0x1600580070022 0x1c32d80011539 0x2282002c0050016 0x27a004c00500a2) (w 0x7c0b3806d0592 0x3400e800301a2 0x6401781b9002e 0xd40a54003800a))) (q (q (w 0x1240208001001e 0x601080050006 0x1c2178021111d 0x15a001c0050002) (w 0x2e00280010042 0x1c6a004c0210011 0xcdc0c28a710c36 0x22c442a857b0a3e)) (q (w 0x10bc43c88cb11aa 0x1c52d80090016 0xc01885b3002a 0x8400280450002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h44 h46 h52 h58 h59 h62 h64 h75 h80 h81 h91 h96 h115 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have good : Claims4 f s2722917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3983,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1111 85),Z2053,(R u121 Z2981 121)⟩,⟨⟨Z184,Z4105,Z184,Z184⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2271,Z3433⟩,⟨Z513,(R u101 (R u65 Z1703 65) 101),(R u46 Z2437 46),Z3724⟩,⟨Z795,(R u37 (R Z1888 u5 5) 37),(R u62 Z2767 62),Z3897⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4021 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1169 85),(R u121 Z2100 121),(R u57 Z3118 57)⟩,⟨⟨Z333,Z4123,Z333,Z333⟩,(R u62 Z1510 62),(R u46 Z2342 46),Z3519⟩,⟨Z606,Z1754,Z2511,Z3780⟩,⟨Z927,(R u101 Z1932 101),Z2815,(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4040,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1225 96),Z2183,Z3247⟩,⟨⟨(R u65 Z440 65),(R Z4141 u115 115),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1574 u27 27) u32 32),Z2392,Z3632⟩,⟨(R Z669 u69 69),Z1787,Z2606,Z3828⟩,⟨Z1025,(R u37 Z1974 37),Z2892,Z3941⟩⟩,⟨⟨⟨Z154,Z4086,Z154,Z154⟩,(R u28 Z1290 28),Z2255,Z3317⟩,⟨⟨Z488,Z4161,Z488,Z488⟩,(R u96 Z1636 96),Z2415,Z3668⟩,⟨Z748,Z1846,(R Z2696 u115 115),Z3868⟩,⟨(R u85 Z1068 85),Z2023,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3963 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3995,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1130 21),Z2057,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z189,Z4109,Z189,Z189⟩,(R u21 Z1449 21),(R u46 (R u37 Z2278 37) 46),Z3446⟩,⟨Z521,Z1724,Z2466,Z3756⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1892 101),Z2776,Z3906⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4025 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1182,Z2117,(R u62 (R u46 Z3166 46) 62)⟩,⟨⟨(R Z352 u69 69),Z4127,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1521 u32 32),(R u62 (R u46 Z2348 46) 62),Z3545⟩,⟨(R (R Z615 u75 75) u92 92),Z1760,(R (R Z2562 u52 52) u58 58),Z3786⟩,⟨(R Z932 u81 81),(R u101 Z1938 101),Z2830,Z3928⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4044,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1231,(R (R Z2194 u44 44) u59 59),(R Z3262 u123 123)⟩,⟨⟨Z462,Z4145,Z462,Z462⟩,(R u96 (R u91 Z1584 91) 96),Z2399,Z3644⟩,⟨Z705,Z1798,(R (R Z2619 u52 52) u59 59),Z3832⟩,⟨(R Z1036 u92 92),(R u101 Z1987 101),Z2906,Z3948⟩⟩,⟨⟨⟨Z172,(R Z4090 u115 115),Z172,Z172⟩,(R u28 Z1300 28),Z2259,Z3322⟩,⟨Z495,(R u96 (R Z1654 u92 92) 96),Z2420,Z3689⟩,⟨(R (R Z772 u75 75) u80 80),Z1854,(R u37 (R u21 Z2710 21) 37),Z3876⟩,⟨(R u21 Z1077 21),Z2030,(R u121 Z2934 121),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4003 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1142 21),(R u57 Z2067 57),(R (R Z3101 u92 92) u123 123)⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,(R u85 Z1481 85),(R u101 Z2322 101),Z3491⟩,⟨Z565,Z1732,(R Z2482 u110 110),Z3761⟩,⟨(R Z904 u20 20),(R u101 Z1898 101),Z2798,(R Z3911 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4029 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1213 96),(R (R Z2141 u44 44) u58 58),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z382,Z4132,Z382,Z382⟩,(R u96 Z1537 96),Z2383,Z3563⟩,⟨(R Z644 u5 5),Z1765,(R (R Z2567 u52 52) u58 58),Z3817⟩,⟨(R u91 Z967 91),(R u37 Z1959 37),(R Z2858 u115 115),Z3932⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4049,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1256 u27 27),(R (R Z2220 u75 75) u123 123),(R u96 Z3297 96)⟩,⟨⟨Z472,(R Z4150 u115 115),Z472,Z472⟩,(R u96 Z1588 96),Z2404,Z3654⟩,⟨(R (R Z721 u80 80) u110 110),(R Z1817 u115 115),Z2687,Z3858⟩,⟨(R Z1041 u92 92),(R u101 Z1997 101),Z2910,Z3952⟩⟩,⟨⟨⟨Z176,Z4095,Z176,Z176⟩,(R Z1335 u92 92),Z2263,Z3328⟩,⟨Z499,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2426,Z3712⟩,⟨Z778,Z1864,(R u101 (R u85 Z2736 85) 101),Z3881⟩,⟨(R u21 Z1085 21),Z2044,(R u121 Z2942 121),Z3973⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4011,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1159 85),(R u57 Z2080 57),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R Z294 u69 69),Z4118,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1493 85),(R u62 (R u46 Z2335 46) 62),Z3501⟩,⟨(R u28 Z577 28),Z1750,(R Z2486 u80 80),Z3773⟩,⟨Z922,(R u37 Z1906 37),Z2811,Z3917⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1221,Z2167,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z404 u80 80),Z4136,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1551 u126 126),Z2388,Z3610⟩,⟨Z651,Z1774,Z2590,Z3824⟩,⟨Z1016,(R u37 Z1969 37),(R (R Z2880 u52 52) u64 64),Z3936⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2251,(R u96 Z3308 96)⟩,⟨⟨Z478,Z4155,Z478,Z478⟩,(R u91 Z1597 91),Z2411,Z3661⟩,⟨Z730,(R (R Z1839 u44 44) u52 52),Z2691,Z3862⟩,⟨(R u85 Z1060 85),Z2016,(R u57 Z2925 57),Z3956⟩⟩,⟨⟨⟨Z180,Z4101,Z180,Z180⟩,(R Z1340 u92 92),Z2267,Z3353⟩,⟨Z503,(R u37 (R u1 Z1677 1) 37),Z2430,Z3718⟩,⟨Z786,Z1868,Z2753,Z3885⟩,⟨(R u85 Z1107 85),Z2049,(R u121 Z2974 121),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3989,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1112 85),Z2054,(R u121 Z2982 121)⟩,⟨⟨Z185,Z4106,Z185,Z185⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2273,Z3434⟩,⟨Z516,(R u101 (R u65 Z1704 65) 101),(R u46 Z2439 46),Z3742⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),(R u62 Z2768 62),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4022 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1170 85),(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨⟨Z334,Z4124,Z334,Z334⟩,(R u62 Z1518 62),(R u62 (R u46 Z2343 46) 62),Z3521⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z1755,(R (R Z2537 u81 81) u115 115),Z3782⟩,⟨Z928,(R u101 Z1934 101),Z2823,Z3923⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4041,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1226 96),Z2188,(R Z3258 u123 123)⟩,⟨⟨(R u65 Z441 65),Z4142,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u96 (R u91 Z1580 91) 96),Z2394,Z3635⟩,⟨(R Z670 u69 69),Z1788,(R (R Z2615 u52 52) u59 59),Z3829⟩,⟨Z1027,Z1983,Z2893,(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z156,Z4087,Z156,Z156⟩,Z1293,Z2256,Z3318⟩,⟨⟨Z489,Z4162,Z489,Z489⟩,(R u96 Z1641 96),Z2416,Z3670⟩,⟨Z749,Z1848,(R Z2698 u115 115),Z3873⟩,⟨(R u85 Z1073 85),Z2025,(R u121 Z2931 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3997,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1131 21),Z2058,Z3095⟩,⟨⟨Z190,Z4110,Z190,Z190⟩,(R u21 Z1458 21),(R u46 (R u37 Z2281 37) 46),Z3451⟩,⟨Z525,Z1726,Z2467,Z3758⟩,⟨Z883,(R u101 Z1894 101),Z2791,Z3907⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4026 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1192,(R u46 Z2122 46),(R u62 Z3167 62)⟩,⟨⟨Z353,Z4128,Z353,Z353⟩,(R u96 Z1527 96),(R u62 (R u46 Z2349 46) 62),Z3546⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z1761,(R (R Z2563 u52 52) u58 58),Z3787⟩,⟨(R Z934 u81 81),(R u101 Z1941 101),Z2832,Z3929⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4045,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,(R (R Z2195 u44 44) u59 59),(R Z3263 u123 123)⟩,⟨⟨Z463,Z4147,Z463,Z463⟩,(R u96 (R u91 Z1585 91) 96),Z2400,Z3645⟩,⟨Z714,Z1800,(R Z2620 u59 59),Z3833⟩,⟨(R Z1037 u92 92),(R u101 Z1988 101),Z2907,Z3949⟩⟩,⟨⟨⟨Z173,Z4092,Z173,Z173⟩,(R u28 Z1302 28),Z2260,Z3323⟩,⟨Z496,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2421,Z3703⟩,⟨(R (R Z773 u75 75) u80 80),Z1859,(R u37 (R u21 Z2716 21) 37),Z3877⟩,⟨(R u21 Z1078 21),Z2031,(R u121 Z2939 121),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),(R u57 Z2070 57),(R (R Z3102 u92 92) u123 123)⟩,⟨⟨Z288,Z4115,Z288,Z288⟩,(R u85 Z1487 85),(R Z2325 u110 110),Z3495⟩,⟨Z570,Z1734,(R (R Z2483 u80 80) u110 110),Z3762⟩,⟨(R Z906 u20 20),(R u101 Z1901 101),(R Z2803 u126 126),Z3913⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4030 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1216 96),(R Z2164 u110 110),Z3211⟩,⟨⟨(R Z400 u80 80),Z4133,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1538 96),Z2385,Z3564⟩,⟨Z645,Z1770,Z2573,Z3820⟩,⟨(R u91 Z970 91),(R u37 Z1960 37),Z2859,(R Z3933 u115 115)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4079,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 (R u91 Z1265 91) 121),(R (R Z2221 u75 75) u123 123),(R u96 Z3299 96)⟩,⟨⟨Z473,(R Z4151 u115 115),Z473,Z473⟩,(R u96 Z1589 96),Z2406,Z3656⟩,⟨(R Z722 u110 110),Z1818,Z2688,Z3859⟩,⟨(R u21 Z1049 21),(R u101 Z1998 101),Z2911,Z3953⟩⟩,⟨⟨⟨Z177,Z4096,Z177,Z177⟩,(R Z1336 u92 92),Z2264,Z3337⟩,⟨Z500,Z1659,Z2427,Z3713⟩,⟨Z781,Z1865,(R u101 (R u85 Z2742 85) 101),Z3882⟩,⟨(R u85 Z1103 85),Z2045,(R u121 Z2943 121),(R Z3974 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4015,Z35,Z35⟩,(R u85 Z1166 85),Z2086,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R Z296 u69 69),Z4119,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1496,(R u62 (R u46 Z2339 46) 62),Z3505⟩,⟨(R u28 Z579 28),Z1751,(R (R Z2487 u80 80) u110 110),Z3775⟩,⟨Z923,(R u46 (R u37 Z1907 37) 46),Z2812,Z3918⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1222 96),(R Z2168 u110 110),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4137,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1553,Z2389,Z3611⟩,⟨Z656,Z1775,Z2591,Z3825⟩,⟨Z1018,(R u37 Z1970 37),(R (R Z2881 u52 52) u64 64),Z3937⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,(R u121 (R u91 Z1277 91) 121),Z2252,(R u96 Z3309 96)⟩,⟨⟨Z479,Z4156,Z479,Z479⟩,(R u91 Z1598 91),Z2412,Z3663⟩,⟨Z734,(R (R Z1842 u44 44) u52 52),Z2692,Z3863⟩,⟨(R u85 Z1062 85),Z2017,(R u57 Z2926 57),Z3957⟩⟩,⟨⟨⟨Z181,Z4102,Z181,Z181⟩,(R u91 Z1378 91),Z2268,Z3415⟩,⟨Z504,(R u37 (R u1 Z1678 1) 37),Z2432,Z3719⟩,⟨Z788,Z1869,(R u62 Z2764 62),Z3886⟩,⟨(R u85 Z1108 85),Z2050,(R u121 Z2975 121),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3990,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1128,Z2055,(R Z2998 u126 126)⟩,⟨⟨Z186,(R Z4107 u115 115),Z186,Z186⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2274,Z3436⟩,⟨Z517,Z1712,(R u46 Z2450 46),Z3749⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),(R u62 Z2770 62),Z3901⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4023 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1171 85),(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨⟨Z335,Z4125,Z335,Z335⟩,(R u62 Z1519 62),(R u62 (R u46 Z2345 46) 62),Z3524⟩,⟨(R (R Z613 u75 75) u80 80),Z1756,Z2541,Z3783⟩,⟨Z929,(R u101 Z1935 101),Z2824,Z3926⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4042,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1227,(R (R Z2191 u44 44) u59 59),(R Z3259 u123 123)⟩,⟨⟨(R Z455 u75 75),Z4143,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u96 Z1582 96),Z2395,Z3639⟩,⟨Z671,Z1791,(R (R Z2616 u52 52) u59 59),Z3830⟩,⟨Z1028,(R u101 Z1985 101),Z2901,Z3944⟩⟩,⟨⟨⟨Z159,Z4088,Z159,Z159⟩,Z1296,Z2257,Z3319⟩,⟨⟨Z491,Z4164,Z491,Z491⟩,(R u96 Z1647 96),Z2417,Z3680⟩,⟨Z765,Z1852,Z2699,Z3874⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2028,(R u121 Z2932 121),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3999,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1133 21),Z2060,(R Z3099 u123 123)⟩,⟨⟨Z191,Z4111,Z191,Z191⟩,(R u21 Z1462 21),(R u101 Z2316 101),Z3467⟩,⟨Z530,Z1727,Z2469,Z3759⟩,⟨Z901,(R u101 Z1895 101),Z2792,Z3908⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4027 u20 20) u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1198,(R u46 Z2124 46),(R u62 (R u46 Z3168 46) 62)⟩,⟨⟨Z359,Z4129,Z359,Z359⟩,(R u96 Z1529 96),(R u46 Z2351 46),Z3547⟩,⟨(R (R Z617 u80 80) u92 92),Z1762,(R (R Z2565 u52 52) u58 58),Z3789⟩,⟨Z936,(R Z1957 u110 110),Z2841,Z3930⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),(R Z2217 u123 123),Z3295⟩,⟨⟨Z469,(R Z4148 u115 115),Z469,Z469⟩,(R u96 (R u91 Z1586 91) 96),Z2401,Z3652⟩,⟨(R (R Z719 u80 80) u110 110),Z1809,Z2684,Z3835⟩,⟨(R Z1039 u92 92),(R u101 Z1995 101),Z2908,Z3950⟩⟩,⟨⟨⟨Z174,Z4093,Z174,Z174⟩,Z1305,Z2261,Z3325⟩,⟨Z497,(R u96 (R Z1656 u80 80) 96),Z2424,Z3707⟩,⟨(R Z774 u80 80),Z1861,(R u37 (R u21 Z2719 21) 37),Z3879⟩,⟨(R u21 Z1080 21),Z2034,(R u121 Z2940 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1156 85),(R u57 Z2074 57),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z289,Z4116,Z289,Z289⟩,(R u85 Z1488 85),(R u46 Z2330 46),Z3496⟩,⟨(R u28 Z571 28),Z1737,(R (R Z2484 u80 80) u110 110),Z3763⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),(R Z2804 u126 126),Z3914⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4031 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1217 96),(R Z2165 u110 110),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z401 u80 80),(R Z4134 u115 115),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1540 96),Z2386,Z3570⟩,⟨Z647,Z1771,Z2588,Z3822⟩,⟨(R u91 Z979 91),(R u37 Z1961 37),Z2862,Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4080,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1268 121),(R (R Z2222 u75 75) u123 123),(R u96 Z3300 96)⟩,⟨⟨Z474,(R Z4153 u115 115),Z474,Z474⟩,Z1595,Z2408,Z3658⟩,⟨(R (R Z723 u80 80) u110 110),Z1819,Z2689,Z3860⟩,⟨(R u21 Z1053 21),(R u101 Z2000 101),(R u57 Z2923 57),(R Z3954 u115 115)⟩⟩,⟨⟨⟨Z178,Z4097,Z178,Z178⟩,(R Z1337 u92 92),Z2265,Z3339⟩,⟨Z501,(R u37 (R u1 Z1666 1) 37),Z2428,Z3715⟩,⟨Z782,Z1866,(R u101 (R u85 Z2745 85) 101),Z3883⟩,⟨(R u85 Z1104 85),Z2046,(R u121 Z2944 121),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4017 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1167 85),(R u121 Z2093 121),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z331,Z4120,Z331,Z331⟩,Z1500,(R u46 Z2340 46),Z3506⟩,⟨(R u28 Z582 28),Z1752,Z2488,Z3776⟩,⟨Z924,(R u46 (R u37 Z1910 37) 46),Z2813,Z3919⟩⟩,⟨⟨⟨Z87,Z4038,Z87,Z87⟩,(R u96 Z1223 96),(R Z2169 u110 110),(R Z3237 u59 59)⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,Z1569,Z2390,Z3613⟩,⟨Z657,Z1782,Z2592,Z3826⟩,⟨Z1021,(R u37 Z1971 37),(R (R Z2884 u52 52) u64 64),Z3939⟩⟩,⟨⟨⟨Z150,Z4084,Z150,Z150⟩,Z1288,Z2253,(R u96 Z3310 96)⟩,⟨⟨Z484,Z4157,Z484,Z484⟩,Z1599,Z2413,Z3665⟩,⟨Z743,(R (R Z1843 u44 44) u52 52),Z2693,Z3864⟩,⟨(R u85 Z1064 85),Z2019,(R u57 Z2927 57),Z3958⟩⟩,⟨⟨⟨Z182,Z4103,Z182,Z182⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2269,Z3427⟩,⟨Z505,(R u101 (R u65 Z1692 65) 101),Z2434,Z3721⟩,⟨Z790,Z1870,Z2765,Z3895⟩,⟨(R u85 Z1109 85),Z2051,(R u121 Z2976 121),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3993,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1129,Z2056,Z3052⟩,⟨⟨Z187,Z4108,Z187,Z187⟩,(R u28 Z1410 28),Z2275,Z3439⟩,⟨Z519,Z1723,(R (R Z2460 u44 44) u64 64),Z3752⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),(R u62 Z2771 62),Z3905⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4024 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1180,(R u121 Z2109 121),(R Z3155 u126 126)⟩,⟨⟨(R Z349 u69 69),(R Z4126 u115 115),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u62 Z1520 62),(R u62 (R u46 Z2346 46) 62),Z3525⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z1758,Z2547,Z3784⟩,⟨(R Z930 u81 81),(R u101 Z1937 101),Z2829,Z3927⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4043 u115 115),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 Z1228 96),(R (R Z2193 u44 44) u59 59),(R Z3260 u123 123)⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,(R u96 Z1583 96),Z2398,Z3641⟩,⟨Z692,Z1796,(R (R Z2618 u52 52) u59 59),Z3831⟩,⟨Z1031,(R u101 Z1986 101),Z2902,Z3947⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4089 u115 115),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u28 Z1299 28),Z2258,Z3321⟩,⟨⟨Z492,Z4166,Z492,Z492⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2418,Z3684⟩,⟨(R (R Z771 u75 75) u80 80),Z1853,Z2700,Z3875⟩,⟨Z1076,Z2029,(R u121 Z2933 121),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4001,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1140 21),Z2064,(R (R Z3100 u92 92) u123 123)⟩,⟨⟨Z284,Z4113,Z284,Z284⟩,(R u85 Z1475 85),(R u101 Z2317 101),Z3488⟩,⟨(R Z533 u27 27),Z1728,Z2478,Z3760⟩,⟨Z903,(R u101 Z1896 101),Z2795,Z3909⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4028 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1203 u20 20) u32 32),(R u46 Z2135 46),(R u62 (R u46 Z3178 46) 62)⟩,⟨⟨Z360,Z4130,Z360,Z360⟩,Z1532,Z2382,Z3560⟩,⟨Z618,Z1763,(R Z2566 u58 58),Z3791⟩,⟨(R (R Z957 u20 20) u27 27),Z1958,(R Z2855 u115 115),Z3931⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4047,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1245 57),(R (R Z2219 u75 75) u123 123),Z3296⟩,⟨⟨Z471,(R Z4149 u115 115),Z471,Z471⟩,(R u96 Z1587 96),Z2402,Z3653⟩,⟨(R (R Z720 u80 80) u110 110),(R Z1814 u115 115),Z2686,Z3854⟩,⟨(R Z1040 u92 92),(R u101 Z1996 101),Z2909,Z3951⟩⟩,⟨⟨⟨Z175,Z4094,Z175,Z175⟩,(R Z1313 u58 58),Z2262,Z3327⟩,⟨Z498,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2425,Z3708⟩,⟨(R (R Z775 u75 75) u80 80),Z1862,(R u37 (R u21 Z2720 21) 37),Z3880⟩,⟨(R u21 Z1081 21),Z2042,(R u121 Z2941 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1157 85),(R u57 Z2076 57),Z3105⟩,⟨⟨Z293,(R Z4117 u115 115),Z293,Z293⟩,(R u85 Z1490 85),(R u62 (R u46 Z2332 46) 62),Z3500⟩,⟨(R u28 Z573 28),Z1749,(R (R Z2485 u80 80) u110 110),Z3764⟩,⟨Z921,Z1905,Z2806,Z3915⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4033 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1219 96),(R Z2166 u110 110),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z403 u80 80),Z4135,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1543,Z2387,Z3603⟩,⟨Z648,Z1773,Z2589,Z3823⟩,⟨(R (R Z985 u81 81) u115 115),(R u37 Z1962 37),Z2875,Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4081,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1271 121),Z2250,Z3307⟩,⟨⟨Z475,Z4154,Z475,Z475⟩,(R u91 Z1596 91),Z2409,Z3660⟩,⟨Z724,Z1822,Z2690,Z3861⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,(R u57 Z2924 57),Z3955⟩⟩,⟨⟨⟨Z179,Z4098,Z179,Z179⟩,(R Z1338 u92 92),Z2266,Z3341⟩,⟨Z502,(R u37 (R u1 Z1672 1) 37),Z2429,Z3716⟩,⟨Z784,Z1867,(R u101 (R u85 Z2746 85) 101),Z3884⟩,⟨(R u85 Z1106 85),Z2048,(R (R u121 Z2945 121) u123 123),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4020 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1168 85),(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨⟨Z332,Z4121,Z332,Z332⟩,(R u62 Z1507 62),(R u62 (R u46 Z2341 46) 62),Z3517⟩,⟨(R Z587 u44 44),Z1753,(R u57 Z2490 57),Z3778⟩,⟨Z925,(R u46 (R u37 Z1913 37) 46),Z2814,Z3920⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,Z1224,Z2170,Z3241⟩,⟨⟨(R u65 Z437 65),Z4140,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1573,Z2391,Z3620⟩,⟨(R Z668 u69 69),Z1785,Z2593,Z3827⟩,⟨Z1022,(R u37 Z1972 37),(R (R Z2885 u52 52) u64 64),Z3940⟩⟩,⟨⟨⟨Z152,Z4085,Z152,Z152⟩,(R u28 Z1289 28),Z2254,(R Z3311 u126 126)⟩,⟨⟨Z486,Z4160,Z486,Z486⟩,(R u96 Z1634 96),Z2414,Z3666⟩,⟨Z747,(R (R Z1844 u44 44) u52 52),(R Z2694 u115 115),Z3866⟩,⟨(R u85 Z1066 85),Z2022,(R u57 Z2928 57),Z3960⟩⟩,⟨⟨⟨Z183,Z4104,Z183,Z183⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2270,Z3432⟩,⟨Z506,(R u101 (R u65 Z1698 65) 101),Z2435,Z3722⟩,⟨Z792,(R u37 Z1878 37),Z2766,Z3896⟩,⟨(R u85 Z1110 85),Z2052,(R u121 Z2980 121),(R Z3981 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
