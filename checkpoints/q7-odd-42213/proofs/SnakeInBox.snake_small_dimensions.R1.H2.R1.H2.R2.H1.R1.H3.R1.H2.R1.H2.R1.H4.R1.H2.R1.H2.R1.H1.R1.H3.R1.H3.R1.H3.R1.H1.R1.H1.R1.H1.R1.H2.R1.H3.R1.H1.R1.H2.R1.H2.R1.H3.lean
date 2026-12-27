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
private def s2722615 : Store4 := (node (node (node (node (node (lf 155653) (lf 16040583343) (lf 136904298930391) (lf 3178789)) (node (lf 95118293049477) (lf 12685058221) (lf 123710025162911) (lf 3252619)) (node (lf 47830836371475) (lf 927851487757353094) (lf 7584194637) (lf 139648446742556)) (node (lf 417827) (lf 62128917192781) (lf 2056315) (lf 1597542))) (node (node (lf 9463472261) (lf 16174686353) (lf 8265118743802991411352) (lf 3326265)) (node (lf 82209907429036952849072140) (lf 17114325151) (lf 12986944728738600452128) (lf 83572547584016)) (node (lf 17044376608787) (lf 12175328519692063703106) (lf 69826438291503) (lf 12080021539)) (node (lf 1026915284316102788) (lf 132505178546321) (lf 1720444884832075838) (lf 131954818023496))) (node (node (lf 13355835527) (lf 1098981675319574676) (lf 53332555767837) (lf 3375445)) (node (lf 29139004465171) (lf 581699) (lf 1876069) (lf 85772107743256)) (node (lf 85837127537679366701088780) (lf 14027432133) (lf 9445818464107209818288) (lf 14228455508)) (node (lf 483373) (lf 14698569875) (lf 17249018081) (lf 131955757547606))) (node (node (lf 110511187370117) (lf 12819341499) (lf 69825498701915) (lf 3514795)) (node (lf 99516339658901) (lf 125908377247941) (lf 6913040457) (lf 136349643374616)) (node (lf 86441664369572614550798350) (lf 7449731143) (lf 1859763) (lf 12080431156)) (node (lf 11611185293) (lf 9003002018649834291348) (lf 3178761) (lf 1925222)))) (node (node (node (lf 1204357) (lf 11879702697) (lf 136903762043033) (lf 3244331)) (node (lf 25840603766799) (lf 1564735) (lf 122610245099679) (lf 3375485)) (node (lf 18143619768341) (lf 5436416069) (lf 110016382146554406048989228) (lf 10603749406)) (node (lf 10773348923200854310916) (lf 62128917192721) (lf 8523833403) (lf 16107724912))) (node (node (lf 10000375941) (lf 1482931) (lf 14967087323) (lf 3547567)) (node (lf 936845489248256140) (lf 17114325151) (lf 1585320401323032608) (lf 11275468816)) (node (lf 87421711769747) (lf 1925325) (lf 140203907735727) (lf 14362001443)) (node (lf 96218610196615) (lf 8855446076609906966672) (lf 1153061709118554334) (lf 123159530176596))) (node (node (lf 40133852274697) (lf 12752142502) (lf 6241820749) (lf 3490133)) (node (lf 29138736029701) (lf 1728707) (lf 13134568224772871192612) (lf 98966247473176)) (node (lf 121508719730829) (lf 14832738501) (lf 1007667) (lf 1376358)) (node (lf 1532079) (lf 1531274456545771540) (lf 3187075) (lf 15033221216))) (node (node (lf 110512261177481) (lf 12550824091) (lf 69825498701903) (lf 3424615)) (node (lf 117110136316053) (lf 8412670172895966150788) (lf 8121098341) (lf 11275567132)) (node (lf 999903581552459918) (lf 14027448463) (lf 16712114389) (lf 139650057355316)) (node (lf 15906218125) (lf 1540278906820018198) (lf 3522833) (lf 16107044971)))) (node (node (node (lf 1597587) (lf 11879686313) (lf 136903762026697) (lf 3211569)) (node (lf 96216999387271) (lf 1564859) (lf 140202699514015) (lf 3506557)) (node (lf 10330320810210796666888) (lf 119310502109321) (lf 130307497500845) (lf 117658348077086)) (node (lf 99517145063557) (lf 132506252353743) (lf 8255283261) (lf 17047249022))) (node (node (lf 13221666949) (lf 1466515) (lf 16846119067) (lf 3227975)) (node (lf 1543675923) (lf 12752224432) (lf 141302345441489) (lf 116557896908816)) (node (lf 120407060603027) (lf 1794243) (lf 7584211053) (lf 1925155)) (node (lf 97318121824421) (lf 6107619411) (lf 1148555359906676926) (lf 131955623329876))) (node (node (lf 110510650499207) (lf 12752142502) (lf 121510733455517) (lf 3424599)) (node (lf 83417800140907063963435012) (lf 55531042054213) (lf 1062975421309026468) (lf 116558433779736)) (node (lf 990895282651873420) (lf 14832738445) (lf 2056437) (lf 16644374648)) (node (lf 1417261) (lf 121510599237829) (lf 3293443) (lf 136354475212896))) (node (node (lf 7379454313395251101828) (lf 4094124085) (lf 69825364418639) (lf 3211631)) (node (lf 117110136283269) (lf 47833655336967) (lf 893035) (lf 116558702215196)) (node (lf 53328528793629) (lf 16040845519) (lf 16443416757) (lf 14228676692)) (node (lf 7449600047) (lf 118761685926086) (lf 3375385) (lf 17046683755)))) (node (node (node (lf 2483101701) (lf 132503030833297) (lf 123709622395033) (lf 3522869)) (node (lf 927837190414786694) (lf 1564831) (lf 9371954918370892693662) (lf 3408255)) (node (lf 118757524668552) (lf 936859236700815496) (lf 69826572574823) (lf 131951999451166)) (node (lf 125906229502117) (lf 114912724066449) (lf 1711434935858593852) (lf 125357748158536))) (node (node (lf 9597689991) (lf 11363464594523139899412) (lf 6510321755) (lf 3260747)) (node (lf 14161191059) (lf 17181425840) (lf 1153045214564909264) (lf 15771762704)) (node (lf 981886983818403986) (lf 7315529805) (lf 141303419363565) (lf 12080971828)) (node (lf 96768366002340) (lf 14698586323) (lf 17249067249) (lf 125358687682646))) (node (node (lf 84122371432581) (lf 20938948632) (lf 121510330736797) (lf 3375457)) (node (lf 99516339626131) (lf 112713432342661) (lf 7449927751) (lf 10201382936)) (node (lf 34636831121431) (lf 6376005711) (lf 2056419) (lf 116560312827956)) (node (lf 12685025453) (lf 8117540287063797563540) (lf 3449251) (lf 131956697071716))) (node (node (lf 86321394720901) (lf 4094009373) (lf 140202833862875) (lf 3482023)) (node (lf 47830433718291) (lf 98531217785703672605851654) (lf 1925347) (lf 10469818396)) (node (lf 53328528777241) (lf 53331750412361) (lf 17181909236) (lf 15033983072)) (node (lf 16040468655) (lf 119311441764553) (lf 3326235) (lf 139654620758136))))) (node (node (node (node (lf 155655) (lf 16040452239) (lf 123709622509721) (lf 3227941)) (node (lf 112711552966797) (lf 12685058205) (lf 123710025097375) (lf 3449251)) (node (lf 47830836371463) (lf 963883583311200390) (lf 7584194605) (lf 10603487262)) (node (lf 811043) (lf 53331750395921) (lf 1040507) (lf 1925187))) (node (node (lf 10000343173) (lf 8855234388183685070992) (lf 9150593986187843141784) (lf 3178813)) (node (lf 97316510998665) (lf 140200551866527) (lf 1585320401457348640) (lf 85771570872336)) (node (lf 32437673631771) (lf 1695949) (lf 69826438094895) (lf 1597475)) (node (lf 1026919682631049348) (lf 132506252353681) (lf 1720444884831944766) (lf 136352864600136))) (node (node (lf 13356032135) (lf 1098977826827436180) (lf 6510321741) (lf 3391829)) (node (lf 46732801122323) (lf 680003) (lf 59930162520133) (lf 86871619387416)) (node (lf 85837127663781805736280084) (lf 14832771277) (lf 1153054011731607728) (lf 14362673238)) (node (lf 10994736881380318609442) (lf 1744981) (lf 17248952545) (lf 136353804124246))) (node (node (lf 110512261111941) (lf 12685107355) (lf 53332690001999) (lf 3539297)) (node (lf 117108525703317) (lf 125908377182341) (lf 8121098343) (lf 139648178307096)) (node (lf 104464276209806) (lf 14027448519) (lf 1728691) (lf 15772057652)) (node (lf 15906218149) (lf 1761367) (lf 3227913) (lf 16107044966)))) (node (node (node (lf 1597573) (lf 132503030849705) (lf 123709622493385) (lf 3309867)) (node (lf 43432789811215) (lf 69823216705567) (lf 140202699612319) (lf 3391869)) (node (lf 1677910037) (lf 119310502125765) (lf 132507057823949) (lf 13087522846)) (node (lf 99517413531813) (lf 123709085573321) (lf 17114816731) (lf 16643981379))) (node (node (lf 11074117765) (lf 12550840499) (lf 14832853147) (lf 3178821)) (node (lf 936845489248256136) (lf 140200551768223) (lf 141302345490649) (lf 98965710602256)) (node (lf 102815008792731) (lf 1695939) (lf 1080995317913600174) (lf 15033172003)) (node (lf 11342766215) (lf 5839167571) (lf 1153061709118554302) (lf 125358553464916))) (node (node (lf 9740205138888510980100) (lf 1556658) (lf 6241820701) (lf 3539285)) (node (lf 46732801155093) (lf 1859779) (lf 130307497681093) (lf 10201096216)) (node (lf 846763051944411276) (lf 15906480325) (lf 811091) (lf 1376363)) (node (lf 1925295) (lf 1531270608053633044) (lf 3195139) (lf 15033262176))) (node (node (lf 110512261243017) (lf 16845856923) (lf 69825498701855) (lf 3178861)) (node (lf 99516339626117) (lf 1630279) (lf 7584129097) (lf 98966515908636)) (node (lf 122058542669966) (lf 14966972615) (lf 16712114357) (lf 13422362691)) (node (lf 8707709976289488437388) (lf 1540282755446259734) (lf 3358995) (lf 16108052592)))) (node (node (node (lf 106662426886276) (lf 132503030833321) (lf 119311307448473) (lf 3391797)) (node (lf 96217938927759) (lf 12819325087) (lf 9371954918371161194702) (lf 3539325)) (node (lf 119307280490633) (lf 119311039013001) (lf 1080994218401956012) (lf 123155906297886)) (node (lf 125906229469349) (lf 123709085573265) (lf 208915397443676) (lf 116561655005256))) (node (node (lf 7231862348606289805445) (lf 1482805) (lf 9224371956933029675162) (lf 3162443)) (node (lf 82814444134824463330082835) (lf 140750240579760) (lf 9445746397716005191888) (lf 117657408552976)) (node (lf 102815008776339) (lf 1925339) (lf 62129856946257) (lf 16107044899)) (node (lf 92919941079177) (lf 5839151123) (lf 141304358969585) (lf 136353669906516))) (node (node (lf 92919001325703) (lf 8120606745) (lf 123709890928845) (lf 3490135)) (node (lf 86321931657363) (lf 97926681079912863791333380) (lf 1099004218327990436) (lf 117657945423896)) (node (lf 8117414155484147122316) (lf 15906480269) (lf 2007267) (lf 17047027838)) (node (lf 3020201997) (lf 121510599237781) (lf 3326211) (lf 139653010145376))) (node (node (lf 24740152582149) (lf 4094124061) (lf 69825364418591) (lf 3244399)) (node (lf 6641530511650192507012) (lf 56630687948871) (lf 909419) (lf 117658213859356)) (node (lf 53328528793625) (lf 14966972559) (lf 1117027413064843444) (lf 14362001475)) (node (lf 91277957943850287122137102) (lf 122060287959238) (lf 3408153) (lf 17047576702)))) (node (node (node (lf 4630585349) (lf 11879653521) (lf 136904298930329) (lf 3211577)) (node (lf 927837191354310790) (lf 2089151) (lf 1843297) (lf 3441023)) (node (lf 14496768136) (lf 972888033719779464) (lf 69826572574799) (lf 136350046027806)) (node (lf 125905692565637) (lf 132506252353741) (lf 208914457788476) (lf 13422608456))) (node (node (lf 11208302727) (lf 134702322458773) (lf 6241869909) (lf 3293515)) (node (lf 945853788618653843) (lf 17181409456) (lf 1153045214430691536) (lf 131951059927056)) (node (lf 981886983952621714) (lf 6241755205) (lf 132507057660081) (lf 1376323)) (node (lf 92919873962120) (lf 14295916691) (lf 17249067233) (lf 14362132566))) (node (node (lf 92918464454789) (lf 171531867422744) (lf 1008927827197264028) (lf 3408225)) (node (lf 117108525670547) (lf 125908377215173) (lf 13208364209366475784230) (lf 10201423896)) (node (lf 34636696870927) (lf 7449747535) (lf 2056403) (lf 117659824472116)) (node (lf 11879686285) (lf 9003002018649834406036) (lf 3514795) (lf 136354743648356))) (node (node (lf 95118293082253) (lf 11658617006051033448476) (lf 123710025195679) (lf 3359091)) (node (lf 17044108140551) (lf 118211393167559) (lf 2056427) (lf 15771861020)) (node (lf 53328528777233) (lf 62128917192783) (lf 140754200461528) (lf 15301640259)) (node (lf 12819226791) (lf 136903762043093) (lf 3440925) (lf 12819226791))))) (node (node (node (node (lf 9518817198302440767492) (lf 8781505959783715618958) (lf 136903762043081) (lf 3162411)) (node (lf 918828891648401540) (lf 12684992669) (lf 140202833862815) (lf 3187075)) (node (lf 10256524826167014998022) (lf 1646665) (lf 7315693645) (lf 11275583518)) (node (lf 1351717) (lf 62128917192777) (lf 1007707) (lf 1925315))) (node (node (lf 11074084997) (lf 3959857203) (lf 1794139) (lf 3211583)) (node (lf 792713258540826760) (lf 12819226783) (lf 12986944728738600452128) (lf 86871082516496)) (node (lf 50029859676187) (lf 1679555) (lf 110620845065368920025317422) (lf 13422362659)) (node (lf 1368103) (lf 8855446076609906966728) (lf 1720444884026638398) (lf 139651399532616))) (node (node (lf 1122313) (lf 1098981675319459988) (lf 53332555702301) (lf 3424597)) (node (lf 29139004497941) (lf 1614019) (lf 7315693637) (lf 10200834072)) (node (lf 85837127663781805736230924) (lf 15906513101) (lf 1153054011597390000) (lf 15033761888)) (node (lf 1433773) (lf 1531274456545771588) (lf 1157564758855909600) (lf 139652339056726))) (node (node (lf 92919001391241) (lf 12819325083) (lf 69825498701911) (lf 3457381)) (node (lf 99516071190661) (lf 7822338331541218279556) (lf 7584145481) (lf 86871887822876)) (node (lf 122056462254222) (lf 14966989007) (lf 1126034062429536434) (lf 131953475846196)) (node (lf 12684992653) (lf 1540282755446358086) (lf 3178765) (lf 16643981414)))) (node (node (node (lf 1204359) (lf 11879702673) (lf 136904298930389) (lf 3326251)) (node (lf 43433863536647) (lf 69823216607263) (lf 140202699579599) (lf 3416479)) (node (lf 2214797335) (lf 114912455614601) (lf 132507057823917) (lf 109961766567966)) (node (lf 95119098552453) (lf 132505178595529) (lf 17114816699) (lf 16644595832))) (node (node (lf 13221601413) (lf 12148170899) (lf 14967070931) (lf 3227973)) (node (lf 936845489248239752) (lf 17248542909) (lf 141302345490641) (lf 13087408144)) (node (lf 120407194837147) (lf 1794255) (lf 1144045712696787118) (lf 15301640227)) (node (lf 11745419399) (lf 6107603027) (lf 1153061709118423230) (lf 14227914836))) (node (node (lf 84122371432583) (lf 1458342) (lf 123709890978005) (lf 3359063)) (node (lf 46732801187861) (lf 1613893) (lf 1099008066820260036) (lf 13087473688)) (node (lf 990878240020267148) (lf 13758931085) (lf 679987) (lf 1925288)) (node (lf 1925307) (lf 12544200348022960848916) (lf 3227907) (lf 15772418144))) (node (node (lf 6198790635083801870468) (lf 9224227824150620029082) (lf 69825364451415) (lf 3309933)) (node (lf 117108525670533) (lf 47834058006599) (lf 8121000009) (lf 13087506460)) (node (lf 999903581552459918) (lf 16040714439) (lf 16443547861) (lf 13423370312)) (node (lf 4228259887) (lf 999917878962176198) (lf 3178773) (lf 16643981419)))) (node (node (node (lf 1089541) (lf 11879686289) (lf 136903762026649) (lf 3424565)) (node (lf 113810124972175) (lf 17114325179) (lf 9371954918371161194654) (lf 3359103)) (node (lf 10268868744) (lf 972891882211819716) (lf 1067481769849749676) (lf 125354929586206)) (node (lf 125905424130181) (lf 123709085556937) (lf 208915397443644) (lf 117661166649416))) (node (node (lf 1105927) (lf 33538661834773) (lf 1810525) (lf 3195211)) (node (lf 10403094675) (lf 17181425852) (lf 1013431976714764496) (lf 125353990062096)) (node (lf 120407194820755) (lf 1053962173398220994) (lf 7584211025) (lf 16643981347)) (node (lf 97318121808009) (lf 102157552558725185994768402) (lf 141304358969569) (lf 139652204838996))) (node (node (lf 110511187370119) (lf 20938391576) (lf 123709890928797) (lf 3539287)) (node (lf 99516071190675) (lf 117111747322053) (lf 9003074083391570215076) (lf 123155503644696)) (node (lf 990895282651824268) (lf 1695823) (lf 2007251) (lf 13087703092)) (node (lf 7315365933) (lf 134705007206549) (lf 3350935) (lf 15301656676))) (node (node (lf 42333143965709) (lf 4094074925) (lf 69825364353055) (lf 3285391)) (node (lf 7822230220957885309074) (lf 56630687883271) (lf 1941739) (lf 123155772080156)) (node (lf 53328528793617) (lf 16040714383) (lf 2039929) (lf 14362894422)) (node (lf 11879702695) (lf 122060220809414) (lf 3424537) (lf 136355548954736)))) (node (node (node (lf 2483134469) (lf 16174686377) (lf 136903761928345) (lf 3227961)) (node (lf 1187857) (lf 12819226783) (lf 53332555735073) (lf 3506559)) (node (lf 118757524668552) (lf 972891882211819656) (lf 69826572574767) (lf 139648580960286)) (node (lf 125906229436549) (lf 123709085556881) (lf 2089087) (lf 13422649416))) (node (node (lf 13355786375) (lf 846776247694688404) (lf 53332555767885) (lf 3342667)) (node (lf 1220629) (lf 1597507) (lf 6913040483) (lf 136349106503696)) (node (lf 1286173) (lf 7315497029) (lf 1153054011731837104) (lf 1597608)) (node (lf 96768366002312) (lf 14698602707) (lf 141303956250849) (lf 14362173526))) (node (node (lf 110510650499205) (lf 4228358203) (lf 1826911) (lf 3440993)) (node (lf 117110136283283) (lf 117111478853765) (lf 7584145509) (lf 15771828248)) (node (lf 34636696838159) (lf 5436465167) (lf 2056371) (lf 123157382692916)) (node (lf 15906250925) (lf 9002984002601856041108) (lf 3547567) (lf 139653278580836))) (node (node (lf 112710479126669) (lf 12685107381) (lf 123710025162959) (lf 3391859)) (node (lf 47830836387863) (lf 113812943986823) (lf 1941613) (lf 131951865233436)) (node (lf 53328528744465) (lf 53331750412305) (lf 16712106200) (lf 15302418532)) (node (lf 11745419407) (lf 119311441764505) (lf 3522845) (lf 11745419407))))) (node (node (node (node (lf 1106053) (lf 1369155862660497452) (lf 119311441666201) (lf 3195179)) (node (lf 918828892453707908) (lf 851282596235411612) (lf 140202699612375) (lf 3219847)) (node (lf 1253401) (lf 5436416071) (lf 7315693613) (lf 98966650126366)) (node (lf 55528894275589) (lf 53331750363153) (lf 1007675) (lf 16107044931))) (node (node (lf 13221568645) (lf 3557187603) (lf 6376087579) (lf 3350935)) (node (lf 936828446616682632) (lf 17114325167) (lf 1585320401457250336) (lf 9663963152)) (node (lf 10404369013426501148690) (lf 1794253) (lf 140203907735759) (lf 14227767331)) (node (lf 11745435815) (lf 8265082710607389065360) (lf 14093884496544365527102) (lf 117661971955796))) (node (node (lf 13745036271621) (lf 12819259559) (lf 6510321693) (lf 3473749)) (node (lf 46731190542357) (lf 1630403) (lf 7315693605) (lf 11275534360)) (node (lf 121506572181645) (lf 14027432077) (lf 1007699) (lf 15302197348)) (node (lf 1532077) (lf 12544200348022960848916) (lf 3162371) (lf 125359358771296))) (node (node (lf 110511187435657) (lf 16845889723) (lf 53332690001951) (lf 3359079)) (node (lf 117108257235077) (lf 8412634141899923931268) (lf 8121016393) (lf 10469269532)) (node (lf 122058542669978) (lf 16040730831) (lf 16712114405) (lf 136351522422836)) (node (lf 15906349229) (lf 1540282755446358038) (lf 3326221) (lf 17046683750)))) (node (node (node (lf 1597575) (lf 16174686383) (lf 123709622493337) (lf 3359023)) (node (lf 87420906365063) (lf 1432179320012783646) (lf 140202699579551) (lf 3441021)) (node (lf 2214797333) (lf 119310502125705) (lf 132507057627309) (lf 116558836432926)) (node (lf 125905692598437) (lf 114912858284177) (lf 1144052309766652090) (lf 17046683715))) (node (node (lf 11074183301) (lf 1532083) (lf 14967070875) (lf 3342661)) (node (lf 1204243) (lf 17248542897) (lf 141302345474265) (lf 109960827043856)) (node (lf 102814874558611) (lf 1925327) (lf 1974385) (lf 835619)) (node (lf 95668787273862) (lf 5704933395) (lf 1153061708313116862) (lf 15772319828))) (node (node (lf 92918464454791) (lf 1556646) (lf 123709890977949) (lf 3408215)) (node (lf 46732801122309) (lf 46734412161093) (lf 1099008066820260004) (lf 109961363914776)) (node (lf 990895282651873428) (lf 15906611405) (lf 1666398938913718322) (lf 16107503728)) (node (lf 128655344124076) (lf 1531274456545656852) (lf 3252619) (lf 131956428636256))) (node (node (lf 7379382255801213173892) (lf 1548349) (lf 52232909938719) (lf 3342701)) (node (lf 117110136348821) (lf 56630687899719) (lf 8121098313) (lf 109961632350236)) (node (lf 18144022470681) (lf 13893165199) (lf 16443547829) (lf 14227767363)) (node (lf 7449485359) (lf 122060287959250) (lf 3211543) (lf 16644923512)))) (node (node (node (lf 872488965) (lf 16174686381) (lf 136904298930377) (lf 3506485)) (node (lf 113810124955783) (lf 1564847) (lf 9371954918371161129118) (lf 3383707)) (node (lf 14496768148) (lf 7969930299079227113608) (lf 1957999) (lf 10604036126)) (node (lf 99517413499013) (lf 132505178579145) (lf 208915397312572) (lf 123158724870216))) (node (node (lf 4764917767) (lf 4094074901) (lf 53332555817045) (lf 3244363)) (node (lf 12013707411) (lf 140750240579760) (lf 1153045214564942040) (lf 9664512016)) (node (lf 981886983952629915) (lf 6241787981) (lf 7584194641) (lf 17046683683)) (node (lf 792726454291169416) (lf 14430150867) (lf 17249067257) (lf 123159664394326))) (node (node (lf 110512261111943) (lf 20938948660) (lf 123709890863261) (lf 3318163)) (node (lf 117108257235091) (lf 125907840344261) (lf 1099008066820014244) (lf 125354526933016)) (node (lf 1302559) (lf 5436465223) (lf 2007219) (lf 109963242962996)) (node (lf 11879686309) (lf 9003002018649834406084) (lf 3416479) (lf 15772450916))) (node (node (lf 9887797121270329483268) (lf 4094074909) (lf 123710025195735) (lf 3342703)) (node (lf 7822230220957885309060) (lf 98530627489893313900199942) (lf 1958123) (lf 125354795368476)) (node (lf 18143888220177) (lf 1712209) (lf 140754200461528) (lf 15033172035)) (node (lf 12819243183) (lf 123709622509781) (lf 3522841) (lf 139654083887216)))) (node (node (node (lf 4630683653) (lf 132503030800529) (lf 9150593986187843240136) (lf 3309881)) (node (lf 82209907356971112272592904) (lf 17114325167) (lf 1585320401457348688) (lf 3539327)) (node (lf 1269787) (lf 972891882211803272) (lf 69826438291535) (lf 1376291)) (node (lf 810742502202318980) (lf 132506252353737) (lf 1720444884832075870) (lf 15772221512))) (node (node (lf 11208351879) (lf 1098981675319574692) (lf 6510321749) (lf 3277139)) (node (lf 29138736029715) (lf 565315) (lf 128658163130562) (lf 139647641436176)) (node (lf 33537319477269) (lf 7315496973) (lf 1085498367919390896) (lf 13423149128)) (node (lf 96768365985928) (lf 14430134419) (lf 17249018097) (lf 15772336214))) (node (node (lf 92919001325701) (lf 4228341787) (lf 53332690034775) (lf 3490145)) (node (lf 86321931657349) (lf 125907571875973) (lf 8121016421) (lf 131951596797976)) (node (lf 86441664369572614550798358) (lf 6375989319) (lf 1859795) (lf 125356405981236)) (node (lf 12684992677) (lf 9003002017000365523092) (lf 3383707) (lf 876646))) (node (node (lf 112711552868493) (lf 12685107357) (lf 140202833862871) (lf 3506547)) (node (lf 47830433718279) (lf 118210990497927) (lf 7584194661) (lf 136349911810076)) (node (lf 303139) (lf 53331750395977) (lf 17181909208) (lf 835651)) (node (lf 16040452263) (lf 123709622509769) (lf 3522847) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf923fdc2ef07c9 0x19723fec2f308c6 0x9122fac5f50d06 0x92a11ec23d0aae) (w 0x64411e42458452 0x160c2d1465d81d6 0x20061d583e68fff 0xa5614a829f039d)) (q (w 0x212401c5470b45 0x119c1f54805869a 0x20261418240900f 0x1a2a405c6970c99) (w 0x203e32d880d8d1a 0x204e25188118b26 0x942282c5050886 0x154c26b425183fe))) (q (q (w 0x14642d044d189a2 0x20562ad85a889af 0x5340aa82630275 0x20662a683e6902f) (w 0xf661f0855507b1 0x1a521f0c3ab0791 0x2076344881b8d2e 0x11cc40fc5970b46)) (q (w 0xbec1f948218b06 0xb741ee482388fa 0x3f4403482581e2 0xa4c14e81ce900f) (w 0x105420e87928527 0x1e8c20987b2853b 0x10443684827853a 0x20a641386e10d9e)))) (q (q (q (w 0x20ae20e841b0f2d 0x20ac3e884190f45 0x1b3c20b86d4905b 0x1902417c82d0dc2) (w 0xf1c418c64d0d2e 0x17ea1e3c3ab07ca 0x153a419c6150d06 0x18d233dc5df0cf6)) (q (w 0x1a5c32c46358d0e 0x129c34ac695106b 0xf9441883ca906f 0x104c3d448398756) (w 0x103c3c9483b8f2e 0x1eda41dc83b0832 0x1e5241ec797080e 0x20f641e84030832))) (q (q (w 0x92a41fc2a9049d 0x1a3432148418552 0x1932422c65b1087 0x196c2544835906a) (w 0x8e2423c6430bae 0xf92419c1451066 0x198432f4849906a 0x212e2c1859e8cbf)) (q (w 0x17ec322c6830c89 0x167a1e6c145079a 0xb541eb45fb8a8e 0x213e17f83f2909b) (w 0x62c0c987d7039d 0x214e26f87c690a3 0x1bc2082c5ef0209 0x73a2f7c6eb01d2))))) (q (q (q (q (w 0xb541ec48558422 0x216610e82ba90af 0x1d5a42dc39f0975 0x1eca42ec79301d2) (w 0x18ea42fc76701d2 0x70c190860b0cae 0x218e0d5824c90c3 0x219606e822d0481)) (q (w 0x4a433c21d0565 0xa8415c486985fe 0x70c2ea860c90d7 0x21b614d824a8c1b) (w 0xa64437c1ab049d 0x21ce069811490e3 0x92a43ac2a102d5 0x38c3ac48778462))) (q (q (w 0x16922f7c5ef01c2 0x8a412048798a32 0xc6c1a0831c90f7 0x21fe0eb81ce90fb) (w 0x4a309c68d0c25 0x10743e1478d8f1a 0x10243ca4881880e 0xfc2440c8810f46)) (q (w 0x13a436b488385fe 0x69c12748858dbe 0x222642383ce910f 0x21a2445c6610c91) (w 0x8740df4869858e 0x199e34b8666911b 0x70a447c5630499 0xdb4296460b8c16)))) (q (q (q (w 0x10a41a483349123 0x224e25c84bb06d6 0x10ce1e081310865 0x6fa44ac213037d) (w 0xae244bc2110316 0x121443a4899843a 0x1c2e385801290eb 0x6f244dc4470289)) (q (w 0x111c2cb489d843a 0x22862b4857c913f 0x46a451c17b0949 0x7d415848a580ce) (w 0x16dc3da48a783f6 0x22ae06f811c9153 0x15f2456c2db09a5 0x19c2457c5690822))) (q (q (w 0x18d629283210c6a 0x1a6c458c6830ca1 0x173245ac3e51167 0x78c28948b78d02) (w 0x6fa45cc4cd09a6 0x22ee28981dd03c6 0xc8400288b70c6d 0x2046408849e916f)) (q (w 0x165a45ec55d0b61 0x165a45fc5d70d16 0x230e25488c1901e 0xf92462c6810c6d) (w 0x1a542d148c788ca 0x174e2ea85d29193 0x127a2eac22d0175 0x194a465c69d0cbe)))))) (q (q (q (q (q (w 0x8bc0e748cd8cc2 0x23462c18592919f 0x234e22080cd0791 0x12a246ac56b0af1) (w 0xa4415a48d7901e 0x212642484a291b3 0x12a246dc8450945 0x32c1f048dd870a)) (q (w 0x238646084a291bf 0x15da471c8350945 0x73a2bbc56907f6 0x17742fb458d8b1a) (w 0xae414282928bef 0xe2425348e58576 0x23a606386ea91cf 0xf22475c6450d1d))) (q (q (w 0x1924476c5970a8e 0x185c2ec85db0d1e 0x173400245d98c2a 0x159c26645cd8b9e) (w 0xf2441888c68b9f 0x7d415946158756 0x159c2bc461783f6 0x150c1a2851491df)) (q (w 0x4ac0b348f18a7a 0x23d6137859691e7 0x23de3cc84ff0f41 0x164a47cc60d0ced) (w 0x8a411f48fb867a 0x23fe133856491fb 0x1d1c27f85bf0e9d 0x240e09581509203)))) (q (q (q (w 0x23f22eec5dd0c31 0x18240e146198332 0x241647583c88c13 0x151c2c949078b26) (w 0x190434483c91213 0x18de31b83209217 0x21ea486c27d039d 0x151c2cb490f8506)) (q (w 0x190c34583c51223 0xbc120468b8bae 0x24560ef82409227 0x1aba474c0cb11d1) (w 0xf3a48bc3850712 0x122ebc5d70c86 0xac22e3c5c90b8e 0x5e425145c98532))) (q (q (w 0x246614d85aa8c87 0x163248dc2890489 0xb341e2458d89f6 0x19341f445cf8b9e) (w 0x177e1e486410bbe 0x247623288e3118d 0x134a48fc3ab118d 0x176c348492185c6)) (q (w 0x248e2ab824a8bb7 0x2a2492c129029d 0x20d4253492780f6 0x11943a9492987d6) (w 0x4a405d492b8e86 0x24b61dd823101b6 0x2282497c3fb0af9 0x10242be4931882a))))) (q (q (q (q (w 0x110442388d29267 0x10742bf48478756 0x24de05a8164926b 0x238249cc5d90471) (w 0x164a49dc27702e2 0x60c47c493d89fe 0xd6c0f8854f0a4a 0x7542998271046a)) (q (w 0x127c2cf87ff09e2 0x1a6c33f85930b2e 0x1a0c33086890cb2 0x193432886530d2e) (w 0x160c1d5891f0c2a 0xedc1f7435b887e 0x9ac13485648ca3 0x9ae232835a84d3))) (q (q (w 0xd6e28182750b29 0x127a329c37f093d 0x159c2be4661906a 0x2660fe80988cff) (w 0x107441ac06b0239 0x24fe2aa83ee91f3 0x24324a0c56b0af9 0x23ac2cb490d8502)) (q (w 0x9dc066844b07c2 0x24be2b4892e9287 0x2516177847307d5 0xae415a820d1219) (w 0x252622583e0928f 0x85414a494b818e 0x15ea4a6c2b50576 0x14642cf494f8802)))) (q (q (q (w 0x254e22583c892a3 0x25562b4840d0af5 0x76411149578b82 0x256615c82b503f2) (w 0x256e2b585c1129d 0x8a4489c91311f9 0x257e1df83f092bb 0x258614d847f0b59)) (q (w 0x16ec2cb85830ff1 0x200441883c892c7 0x1a5c32083c892cb 0x2004474864d0896) (w 0x1bac2b487590756 0x9fc14281ce8c9b 0x25a620b857c92cf 0x112c482c9050b2d))) (q (q (w 0x25b6063896b8b06 0x71c11581a1047d 0x25c6021824c92df 0x21824b9c1e102a9) (w 0x6ba4bac51f0a42 0x25e6125897783f6 0x25da4bdc03b0235 0xfc4126824b12e2)) (q (w 0x7ec4bd81ae92ef 0x177a4bdc24d0496 0xae22efc3ab05de 0xa5c4b3497d841e) (w 0x23624bfc2b90576 0x85c10781cf12ce 0xe5425d48d992fe 0x166647585989303))))))) (q (q (q (q (q (q (w 0xad415d82170525 0xe4423e84b89307 0x11dc22784b6930b 0x22ae03088aa930f) (w 0xf124c4c4ff0b29 0x19e433248319062 0x46c01181168ccb 0x262e0fa82b88cf3)) (q (w 0x2636140890d0526 0xad415d82150525 0x8340498204931f 0xa04486898d0526) (w 0x85c0e7498d931e 0xad415d8291052e 0x264e14881ce9323 0x9224cac8b31001))) (q (q (w 0xfdc32849978536 0x8c012823c9333 0x25862dd89609337 0x26763d683ab0f75) (w 0x267e3e082ef0f41 0x90a43fc1f710fd 0x150a4d0c5530ac2 0xd4c04349a3873e)) (q (w 0x174e2e98004934b 0x9224d3c20f1219 0x24624c5c2971316 0xa5c48649198aa2) (w 0x1c6a4d4c2bb0572 0x23c05548219042 0x26b622585969357 0x8a412281fb0499)))) (q (q (q (w 0x245648a8242935f 0x93c4d8c1fd02d5 0x7d412742a5854a 0x26d614d82449367) (w 0x26de2b585c10af5 0x15924b6c3ab12d9 0xa4c15c49b98172 0x19a634186689377)) (q (w 0x254a0fcc1f90b19 0x7241434683819a 0x15742d541c9838a 0xa5c4d982b8937b) (w 0x25961d589649367 0x26fe1f282ef0fc9 0x166a4e0c299049d 0x17fa2edc6490bb6))) (q (q (w 0x105c2bf45ff8c52 0x16b4294858c8c93 0x231431649c38b5e 0x2642316c2d30642) (w 0xaea462c9a9134e 0x1ffa4d3c281042e 0x7840d049a988e6 0xb440249c58056)) (q (w 0x26601f8098900b 0x14b22c7c4fb0b1d 0xb1c181452d89ee 0x14ae27b852a8607) (w 0x12fa180c2c70601 0xb1417444bf8596 0xb9616282e485d3 0x208a173c2c505cd))))) (q (q (q (q (w 0x13d4289482387fe 0x145627a85148a27 0x23f2448c4f71121 0x16f432449c78ad6) (w 0x202607088089393 0xed2284c4f10a11 0xafc16943b58586 0xbde16082f685a7)) (q (w 0x149217cc2c105f1 0x5fc0c4452589e6 0x22b62b688ac8313 0x2512490c56d1241) (w 0xb14449494581fa 0x22ee27a88ba9127 0x258a49dc4471275 0x13cc4ba49638b82))) (q (q (w 0x19362b5864c92eb 0x122e8c5d10009 0x17ac05940058b96 0x172e30281c28167) (w 0x7ca0e1c6070385 0x18cc19041f38c1e 0x181631c83208bd7 0xc82303c63b0641)) (q (w 0x18fc1da43218c7a 0x153e33e854e876b 0x7ca059c6970165 0x1a342a741f38d2e) (w 0x17f631485fc8a9f 0x172a2f4c6290bd1 0x1a142f545cb8d0a 0x1634380048bd7)))) (q (q (q (w 0x178a0e1c6870385 0x1a0430145e38d02 0x183e340861c8c07 0x181230ec6810c61) (w 0x195c2e846058cea 0x181e32b86068ba3 0x179a2fcc6270bf1 0x189c31045e78c4e)) (q (w 0x189e3c280128c43 0x4a195c32b0025 0xb1400942c98592 0x18a63918012858b) (w 0x4a15ec2bd0025 0xb2c00942c7858e 0xc9619280128597 0x4a198c3310025))) (q (q (w 0x1df400946318e7a 0x18e63b680128c67 0x4a31dc7710025 0x1e24009463d8f22) (w 0x195e3ba80128c7f 0x4a33ac7810025 0x1de4009467d8d9a 0x1a163aa80128d03)) (q (w 0x4a343c6ad0025 0x4419a40138dda 0x2e00583348023 0x2572007c00f0669) (w 0x940d043358ad6 0x1e320d0c243122a 0x1fbc005800f0022 0x64c11682428d1b)))))) (q (q (q (q (q (w 0x1ab614a824a8d2f 0x1b3606b80e70c61 0x173218ec39f0639 0xf9c1f583b305e2) (w 0x1bb60c8824285e3 0x1c8e27684df0f35 0x1cf626f84e90fc5 0x2ce11381210165)) (q (w 0x16bc0fcc1d903f1 0x1d5615c82b50b5a 0xad410682151325 0xbc11f476d8576) (w 0x5523b8c96f0456 0x22da3bac23d138a 0xf3a1d7c3af075a 0x31c4444779818e))) (q (q (w 0x1dc4120477d8882 0x8340e747718456 0xa241584781842a 0xdec1c083208f0b) (w 0x1fbc3c086bc8f13 0x10f423483208f23 0x10f63c484a9094e 0x92a45bc6950945)) (q (w 0x25be114895d8532 0x118425149938e36 0xa6c38e49cb886e 0x200c1e449cd8532) (w 0x196c32c88431036 0x121c34649cf8946 0x10f64e5843c93a3 0x272e1a68215010d)))) (q (q (q (w 0x2b24e9c0790159 0x26aa4eac07900ba 0x1ec05249ab80a2 0xa2e14585a293af) (w 0x57a4ecc81b0be1 0x12a20afc69f0bfe 0x160c4c449db887e 0x2776311827a9313)) (q (w 0x9cc4efc5870b2d 0x27544d5878c84e7 0x20962b888249357 0x7b60f681ef0b41) (w 0x7be1db83f907dd 0xf7a4eac29b0565 0xe8418c49e1876e 0x44007863293c7))) (q (q (w 0xd2422d49e58016 0x4416349e787ba 0x270c10b82b693d3 0x14224f5c5b90542) (w 0x1492336c6070cda 0x3c32b46778cee 0x27b63df80110016 0x270a4f7c5590b61)) (q (w 0x21ea4f8c5b9052a 0x27ce2b8828301de 0x1a3240ac81507d9 0xfba4fac38d072e) (w 0xb9a4fbc3b707f6 0x27e61ed83dd0692 0x164a4fdc00901ba 0x1ffa4fec3c5098a))))) (q (q (q (q (w 0x160c47048b7916e 0x181a500c46b13ff 0x273a303c46908c2 0x1ffa501c441018e) (w 0x8044864a059036 0x26364c7898d128e 0x73a503c43f0945 0x4a504c217041e)) (q (w 0x8f2505c0ef01e2 0xbfc4f44a0d8506 0x37416349e985f6 0x20961db8824941f) (w 0xc6a508c2d9063d 0x282a43ec87d05d2 0x13e425f4a0b81ba 0x284e06e83dc897f))) (q (q (w 0x285625188450791 0x128a50bc2010a55 0x1a542cf4a198cbe 0x146450ec4a31437) (w 0x2ac01080a8943f 0x288e0d382489443 0x204a512c385093d 0x15fa513c179088e)) (q (w 0x840434a298b7e 0x12e2515c0a90156 0x16d42bd4a2d8716 0x28c620c811a945f) (w 0x154318823112f5 0x25ee20c8a3100c2 0xa41a88147010d 0xa605380ab03b6)))) (q (q (q (w 0x4720a3c56907b9 0x1d22518c06101ca 0xec3184a3389c6 0x28de2738748946b) (w 0x1d2251cc0e1022d 0x17042bf4a3b85de 0x28dc3a84a3d8836 0x25ec39f8a3d147f)) (q (w 0x290614d82b892f7 0xf92521c2990569 0xc0251dc80b1476 0xfbc1f8847d007a) (w 0x93c1188a34948b 0xad251ac6790496 0xd9c40a4a478536 0x28dc39f481586c6))) (q (q (w 0x292e2db857a9493 0x1cfc51b89310ea1 0x45c366811b00aa 0x196440583e68d9b) (w 0x24ee2c1893a946f 0x128a252c80f0949 0x158c1254a37946e 0x24ee235893a949b)) (q (w 0x1ffc2c188bf0d31 0x2382527c44704ee 0x210c34182770a8e 0x294621f84a30cb6) (w 0x1d3a51aca350235 0x24c0b14a339466 0x238411b89ce94a7 0x18c252ac583087e)))))))) (q (q (q (q (q (q (q (w 0x19e4354804d01a6 0x1ba40ba811b022e 0x1b343a0893b14aa 0xa64382846b0512) (w 0xa6c3a9897b0e8a 0x11044e746cd946a 0x28ee51d8658946b 0x1e2252ac5190e91)) (q (w 0x223c1f84a578bce 0x296611b83c8911f 0xb2252dc5e700ed 0x28e439c4a5d80aa) (w 0xdac1804a5f8d9a 0xfc4531c3ef14c3 0x13408d4a65877e 0x39406a863094cf))) (q (q (w 0x299e5338a69822e 0x29ae4d382950569 0x299e0bd8a670d51 0x1b34536c9b50e71) (w 0x29c606a811694df 0x29ce08c80551491 0x29cc05e891b139d 0x246e2208a6714d2)) (q (w 0x24ac1f9803d0235 0x1d4c534891b08ba 0x297c374874114de 0x25ec3a286cd0e72) (w 0x181c28e8a1c9237 0x164c13c85010c12 0x196c40682730b2e 0x10f62c18441087a)))) (q (q (q (w 0x181e3a5873b0e3e 0x299c3038a290e9d 0x1d042b58a4b0ea6 0x96c30f86210c1e) (w 0x297c374891b0ea2 0x1ce44bd8745020e 0x3a443d425b8d9a 0x3a408b46078ae2)) (q (w 0x96e366873904b6 0x18264708547146d 0x134a366c5b910d5 0x18408a491b9342) (w 0x297e02a81149343 0x18ae2e3862b05a5 0xe2446bc8d70b35 0x2ac4e580a694cf))) (q (q (w 0x1aa43828319011e 0xbac0bd817106ee 0x1ba41f284a3093e 0xfc0fe81ae9397) (w 0x2734382883f02d6 0x1174232892b08ce 0x7f620387430e8a 0x1ba40b8895d0e09)) (q (w 0x29a631880d3016e 0xac42718a090e9d 0x58c4b387490256 0xa64127803f035a) (w 0x8845194a6f8e9a 0x1ec0564a738156 0x93c14881cf0f02 0x1aa4539803f0122))))) (q (q (q (q (w 0x272c537870502ea 0xddc18c803114d2 0xf94251849f05d6 0x1904421880b0cb6) (w 0x1d3405e81130792 0x1d0c20987410756 0xfe20e8751080e 0x25e24e5c2970495)) (q (w 0x16924bcc6310462 0x212432c881b09b2 0x1d4c38281750946 0x93c4cb82890532) (w 0x19c354874912f2 0xeac31881150462 0x101c3a1803f14be 0xfc4d084130e82))) (q (q (w 0x92a01fc74503fa 0x10fc01f41fd845e 0x25ec3a284130e82 0x11742d6403f84b6) (w 0x196c3a9849f0b6e 0x250c42185810b06 0x250e1d584470d06 0x1d0c4a182450e71)) (q (w 0x250e20a87410812 0x1c143a981710879 0x183c4a182990536 0x9643a0861f0c42) (w 0x1cec38f8575082a 0xe1412d81070e96 0x25ec3a2803f0e7e 0x10f6277875084b3)))) (q (q (q (w 0x96601f873f04b2 0x10f601f843d0e7d 0xeac21f8a3b093d 0x20fc0fa89668c1f) (w 0xa6c382897f056a 0x183c49584670b6e 0x102420a87430e82 0xe1412c86e9087a)) (q (w 0x96c4bd87450e9a 0x21aa0fac03f0e7e 0x119c4f88705042e 0x1d0c3a6845d1256) (w 0xb4441887fa84b3 0x187e4918578887b 0x20c62df86218536 0x1ce43748289149d))) (q (q (w 0x884462897f0572 0x1d3430783870d52 0x96441887530b7e 0x10542df87430e82) (w 0x7d43a78a3f0812 0x1d1412d803f0e7e 0x15c4120403f92f6 0x96614282b083eb)) (q (w 0x92c1178a090571 0x183e2ae824a84b7 0x1c1241fc0cd12c9 0x93a435c6a902ea) (w 0x16cc2bc494383fe 0x25ee184849e92f3 0x193c405868b0cb2 0x1a2e21f83ab0ff6)))))) (q (q (q (q (q (w 0x16606f80590229 0xfc2128c20104a1 0x6bc12649a1876e 0x28fe1b8852a9477) (w 0x1de252fc1ff0a55 0xbbc1f5477985a2 0x94c4f9873894d3 0x265a537c03f0d8e)) (q (w 0x16dc31049bd937a 0x1d441298a6c8c43 0x29b601f86c70c42 0x29ce13f878111c9) (w 0x1ba253ac5b711dd 0x10fc223874114de 0x232646484a294df 0x1c1434e81731431))) (q (q (w 0x286614482990ffe 0xac435482210e9d 0x128c24f817d0a6e 0x1a74406865f0b26) (w 0x29bc50c85830d32 0xfc3638a6d0ea6 0x1aa411085c494ef 0x126c0be82b50562)) (q (w 0x1d4c3a88a6f1432 0x29e601f86c714da 0xdf428484df0a49 0x1d021bec5310706) (w 0x13143b8877d0ae2 0xe0e01f86c70982 0x28405e815b0281 0x14242b7833f10f6)))) (q (q (q (w 0x1aa41be83830e8e 0x1ce43a682211412 0x7c401f86c704a6 0x81c15885310e9e) (w 0x19ac147827b0a62 0x184431286710c46 0x70c2e585fd0bd2 0x128c0ea825d0cc6)) (q (w 0x7c453c881311c2 0x286453b87ff0b3e 0x1d2c38f858314de 0x1d44536875304a6) (w 0x2382050c03f0d8e 0x1ba42c18a6f02f2 0x1ce4050826f0506 0xfc363875104a6))) (q (q (w 0x15e2050ca6d0ea6 0x29543a741418b7e 0x186c12b415b8282 0x28743ff81f10386) (w 0x206c2ba874b0e3e 0x204c0ea84a30cb2 0x29b43a9858311c2 0x206c3ff825d0142)) (q (w 0x160c47084a30cb2 0x96a103ca6d0ea6 0x218428d874f0b7e 0xf241e783ad067a) (w 0x196c421873b0e9a 0x238440981d50946 0x95e38f874b0b06 0x2842c1815b1439))))) (q (q (q (q (w 0x1d042b48a6d0ea6 0x1ffc50c81f104ae 0x196440d80a1143a 0x238411b82710946) (w 0x81c53687530b06 0x73a0adc03f0d8e 0x15a42104207852e 0x1d3a12bc5790afe)) (q (w 0x95c2df825b89d6 0xc14050849b007e 0x16fc12b427b87c6 0x24bc21f8740867b) (w 0x56c050827b0e86 0x206c4a8874884f7 0xe142538659067f 0x23bc2df874f0b06))) (q (q (w 0x1d4c050827b0e8e 0x22bc3a0427b94da 0x9ec39f837d887e 0x1a220adc0a102b6) (w 0x160c24e8593067e 0x9ec1be881084f7 0x9743ff427b8b06 0x9ec275873e867f)) (q (w 0x1d3c0ad87471202 0x29b43a980a10b7e 0x1394457873e84f7 0xe0e1db83d686fb) (w 0x16fc3a7837d0e91 0x10142be437d8142 0x127c1c2873f093b 0x10fc4b287431436)))) (q (q (q (w 0x184652a85670b06 0x9ec308837d0e81 0x29b43a985bf0e9e 0x56c086810f0142) (w 0x263a050c03f0d8e 0x5e437480a114e6 0x5cc382817d0d52 0x1d3401f86c702b6)) (q (w 0x11ac4b787048143 0x16b213dc75302b7 0xfd4495837d8b6e 0x93c2ae85630086) (w 0x1c12308c45d0496 0xa6c14c875308d6 0x9440d789968c47 0x16dc2d685af0aba))) (q (q (w 0x93c4d881ae8ce3 0x19c43a9846b0e0a 0x28422e86230c22 0x1ce44da827a8c23) (w 0x284308875104a6 0x1d1a050c03f0d8e 0x137c3a4461189d2 0x15ac2b787510e8e)) (q (w 0x102c16d83d68c47 0x1aa64d7890c8ce3 0x21fc15d47498e9a 0x23f43a5c2450522) (w 0x2843a2874d0b82 0x25923b8c7490c46 0x1d2a3bec0fd08e6 0x188c3a488fd0e9a))))))) (q (q (q (q (q (q (w 0x73c0cc86108e97 0x23f4122874d052e 0x188c3a487710ea2 0x184614882448333) (w 0x1d2c2e1874f0332 0x15120ccc0a10e8a 0x9dc40f4623873e 0x96a3a4c5830896)) (q (w 0x1d043a486e911b2 0x2843a285c112aa 0x1d4c14482530ea2 0x66439c874d0536) (w 0x1cfa12dc03f0d8e 0x1d142e0825b0c92 0x1ce412987510142 0x96e01f86c70332))) (q (q (w 0x170412d88ef0e8d 0x94c3a880a10e8a 0xfc36381990e72 0x100449f894e84b7) (w 0x96c22e84730e86 0x1d4405087450b82 0x1c1414d875304a6 0x1b1c0cc87390532)) (q (w 0x1d142e0861f007e 0x1ce412987510142 0xfe01f86c70332 0x28da050c2d1079d) (w 0x66621c845f0762 0x1dfa12dc80f0b35 0x99443f461f89be 0x12a23a2c2bb056a)))) (q (q (q (w 0x11041e7474b82f2 0x80c0b54771818e 0x24060ba88e6903f 0x24ae07682dd07b1) (w 0x8f22f2c5e500ed 0x1ac39d498f8326 0x28662b786969363 0xf723a2c7450479)) (q (w 0x14440f54a1b85b6 0x12142d74a558106 0x180e3018188890b 0x29b61f7836b07e1) (w 0x452537c41b022d 0xd241ee4a7380ca 0x279c1ed434987b6 0x29de0b984a293cf))) (q (q (w 0x25e253cc56b0481 0x285c2d649798ace 0x159c3bd45a98b52 0x15f250bc4e10af2) (w 0x14c0de4a7b883a 0x286e2b68a1a94fb 0xac253fc17d11cd 0x104c41a4a818526)) (q (w 0x2a162ad83ee9507 0xf62543c3950969 0xeec1ed4a8985b6 0x6e40fd82b89517) (w 0x2a3e0f48512951b 0xfba548c3bb1435 0x16f42bf43bd877a 0x2a56272876a9527))))) (q (q (q (q (w 0xc5254bc38d0a85 0x2a6617d838d05b6 0x53a54dc4670945 0xb6c1c14a9d81c2) (w 0x26c64d8811a8707 0x1cea54fc4e70efd 0x73c28684d1031e 0x2a863c182970522)) (q (w 0xec26980250579 0x93c2ab85610462 0x13bc3c38aa10496 0x15bc06a86969543) (w 0x2a8e118824c8d2f 0x46a522c3bf1489 0x1e2c4d8876b1542 0xe7c18f49b18cfe))) (q (q (w 0x2a9606b8a909543 0x452553c0550235 0x210c1e58aa9817a 0x16c429c84cc9557) (w 0x15742ab85610b5a 0x119c38482a91082 0x231c1f2878f08ba 0x193a29cc2c30582)) (q (w 0x1cec03585391556 0x1dcc3b784e30f0e 0x106420384130eee 0xafc16184e70ed6) (w 0x1e1a29cc77f1362 0x1c2650b84e50b7e 0x14e43c5841d0ed6 0x1dfa29cc9b10efe)))) (q (q (q (w 0x292a4d8c77b09ba 0x14e44d84a178ad2 0x15a420a857a9363 0x2ab620e8a289557) (w 0x1dfc557c4e10ed6 0x26c43c3861f0f16 0x93a29cc5390ef6 0x155c2be49b18536)) (q (w 0x2ace035831e9563 0xc408c4ab5873e 0xf44474031804e 0xc9c24b488f8076) (w 0x2a5654a877e956f 0x24c430fc61f0f15 0x24c454f878a9573 0x2ae43bd82db0ed6))) (q (q (w 0x223c08d4ab98a72 0x25a62b389689577 0x1e1a55ec41d0cfd 0x1dec3bf84dd155e) (w 0x1c243bf4aaf8cfe 0x1c26557841d0ed6 0x1c243c58a9f0ed5 0x8a42b78242955f)) (q (w 0x139c188876a957f 0x1e2c29c8117022a 0x119441c80bd0e12 0x6fc0c786ad0f1e) (w 0x6ac15e8231043a 0xb042718787113a 0x2ae43b782bf0f06 0x2abc035853905be)))))) (q (q (q (q (q (w 0x1dfc39d87090f16 0xc46203811a857b 0x2abc03582bd0ee6 0x1ac08d42bd8e76) (w 0x2a7c3b584190a73 0xaf43bb87090f16 0x1c2430f42bd8e76 0x67a15ec2bd0ef6)) (q (w 0x4c405d461f83c2 0x69426d41318782 0x4ce099826c8783 0xc5a136c193157d) (w 0x39431d470980ba 0x8ac11f473b81aa 0x82442a476f8326 0xdb401e83028f07))) (q (q (w 0x236a42ac315063e 0x236e22088d302e2 0x2a7e21f85831025 0x10fc557c5831439) (w 0x30c06785d29573 0x3c008867c957f 0x1752560c6dd0016 0x4e22eac3bb01ba)) (q (w 0xe540074ac384ca 0x13bc3f14ac58716 0x2641274ac789ce 0xe0e2b683829593) (w 0x227a0b2cac302c9 0x165a44fc58304ee 0x5d42534ac384ea 0x19c20f4acb870e)))) (q (q (q (w 0x2132566c115022e 0xdd4295484d88a6 0x15744c54acf8406 0xbe61ab82f89317) (w 0x45c33c80d30c51 0x12fc13389b886af 0x62c0d581cf0c52 0x99e2b582290e62)) (q (w 0x288a4dcc4eb0e49 0x1cc43544a23852e 0x99e0c982668d53 0x1c7a568c46b0945) (w 0xcd4120823f04ce 0x9144d7824d0d52 0x28ba133c56b0452 0x3c437643358836))) (q (q (w 0xfe441246a98ae2 0x2096486823e8ddb 0x64c0e784bf11fd 0x8ee398823b0316) (w 0x1cd42b784df0e59 0x8ec412826784ce 0x9144d787310172 0x244a05cc2290e5e)) (q (w 0xa440e781d904ce 0x18a40c88023037e 0x9140d5872f0172 0x8a4398824d135e) (w 0x8ee14b88868173 0x8f40c58611039d 0x288c05c8731121a 0xe7c29f40b98452))))) (q (q (q (q (w 0x12fe30e867284cf 0xf9a05cc0b90e3d 0xfe450d45fb8bf6 0x39411e4611876e) (w 0x160c23289508ce7 0x23fe4a8872e904b 0x28be2c184650b3d 0x1dba1f0c43f07c1)) (q (w 0x25f23b7c56f04fa 0x29ac4d3890d052a 0x8e413b86e692fb 0x5fc0c080bd01c6) (w 0x1c7a535c0b90e42 0x29ac41a4ad39506 0x1c9438f86130826 0xa6c44c4ad58e4e))) (q (q (w 0x2b66273872e95af 0x45a56dc0530229 0x29ac56c8735082a 0x2b5656a87270c26) (w 0x1ccc56ec4e50e5d 0x2b7e2b485790b7e 0x2b7e56f88af0e49 0x2b862b682db07bd)) (q (w 0x2b7c571c2530e69 0x1b1405c87210e4e 0x5cc54d4ad595aa 0x2a5e2938a969537) (w 0x15e2572c2530d89 0x6340df4ae78b6e 0x73c575c05f15d3 0x6ac0d387830c52)))) (q (q (q (w 0x92c1278231045e 0x1c0a576c29b0e62 0xa6c14c87371352 0x2b6439247038512) (w 0x1b140718ad315b3 0x2b4e05c872104a6 0x5ec5358a730d4d 0x111c34988e10bba)) (q (w 0x119456986e7113e 0xac42e1826f0e56 0x94c36285830572 0x2e4390871f043a) (w 0x29ae57687368d4f 0x1c7c36287030d4e 0x1c9c05c872104a6 0x1cba353cad50d32))) (q (q (w 0x1a9e353873309c6 0x1a9c39a8adf0e4d 0x160c23288fe8d4f 0x26e439648ff8d32) (w 0x15e42bf8567083a 0x1cac47f87370b6e 0x138439748ff947a 0x159c20e872d0e4a)) (q (w 0x1c7a4dcc5790afe 0x8743994ad395da 0x1cbc4b384e30562 0x1b9c1278731034e) (w 0x1a6432087030d06 0x1cdc2c1854f0cf6 0xeac0c1818115a6 0x2e4390871f0d4e))))))))) (q (q (q (q (q (q (q (q (w 0x33422589388e63 0x1c840bf818104ee 0x60449c4ad38172 0x24e605c872102fe) (w 0x1cac345846514d5 0x23e43928a6f0e5e 0x1cc439a8939017a 0x28f4395468b8d4e)) (q (w 0x1cd434588f9887e 0x26e2345c6a70e62 0x24e639887350b7e 0x1ccc47f884314b1) (w 0x1c8434588f91272 0x1cd435383ab0172 0x15e2345c71f0e62 0x10fc39587318b82))) (q (q (w 0x32c1d586410792 0x1cda47cc0b90e42 0x19ec2c1873795ce 0x60c0c0856711f2) (w 0x1a9c34586c50756 0x8e42c884c891f3 0x191c2ee867b0cca 0x6041e5864b0c82)) (q (w 0x2e4390818302fe 0x206c381824a8993 0x170432445918aae 0x160c2c887368c8f) (w 0x10fc1e486410cf6 0xb4439286470e56 0x60447c872d0992 0x1c8406583ab0306)))) (q (q (q (w 0x1a9c34586c50172 0x1c8434586c515c6 0x1ac20f41838172 0xaea264c117022a) (w 0x192c2ee823904de 0x1c9421f80cb0142 0x1014396872b0d8a 0x1c9c2b384010812)) (q (w 0x8742bb85790afe 0x2e4390817f0302 0x1c7c2df81830e52 0x6062db857682ff) (w 0x15f42028add0e49 0x5fc39981830e52 0x1ccc26e872e8b23 0x16442b3872d02fe))) (q (q (w 0x15141b3852c82ff 0xe6c25d43678a7a 0x1b142038ad88b23 0x1ca405c872104a6) (w 0x19260bf87350306 0x1b9c06b8ad30e4d 0x46c44783570c52 0x1ca432481170cf2)) (q (w 0x5fc39a8ae50306 0x1b2a05cc0b90e42 0xd4c547417f857a 0xaf6074873a8307) (w 0x2a921abc3f90705 0x15b433843838826 0x19261418a9c8c53 0x2ca332c3f91531))))) (q (q (q (q (w 0x15c44fd40b38182 0x19c60068a648183 0x2a3233dc5b912f9 0x5e4501468b8412) (w 0x3d400480f68d4f 0x1254196849881eb 0x3061dd80c081ef 0x12563a880690d79)) (q (w 0x126635a84df0d6d 0x1b163a880570f19 0x254a315c0b90c55 0x15242a6859711d6) (w 0xe1427f88d68d97 0x68402982c88dcf 0x27920d0c563004a 0x3e41f347038fae))) (q (q (w 0x1c8617783e88e3f 0xf6a392c0f1141d 0xc2e39283df0616 0x18ac190843b0789) (w 0xf121edc0b90ba6 0x2034421844911f6 0x171c2f680d08e4f 0x103c08e40d18172)) (q (w 0x1aa611486a88bdb 0xb14394c45b07bd 0xf7a395c3250662 0x119c3e2472d85ce) (w 0x119438e472f88d6 0x1f52397c72f0e22 0x2b6c395473389ce 0x64c12185630e6b)))) (q (q (q (w 0x1aa407485710d2e 0x8b439a47378506 0x3a42b882430ac6 0x45239ac2830d52) (w 0x116c1ef83bb0342 0x15c4194833305ce 0x1cee141841301d2 0x4dc193842b0e59)) (q (w 0x452396c3bb0baa 0x15c4396488f81d2 0x15c40d0872a8e5b 0xb9c39441a181d2) (w 0x23dc53386ae85cf 0x209a394cac70f42 0x1ca43fa87db0dce 0x1bdc27686ee8dcf))) (q (q (w 0x5ec24c47298506 0x5ec35e44998e52 0x9bc37384990dfe 0x124c40f44998506) (w 0x1264373c5b90a7e 0xae421a834f0686 0x1ca437f481f8646 0x1b9c24c84470506)) (q (w 0x207c1ef834b0682 0xa4c15c82e70646 0xeec2ea872d026a 0x223c03280530342) (w 0x1cd439d890d0f06 0xa0413e82830e6e 0x1aa407485710786 0x21ec20a83fd0826)))))) (q (q (q (q (q (w 0x6da09ac0e90ae2 0x8ec48642e78352 0x4d609a87cd0c0e 0x1aa40de8a7d0341) (w 0x4720d0c1930506 0x1ac06041b5836a 0x6d40c981bd0342 0x4620d0c0e9026a)) (q (w 0x181c07481a10366 0xb9c0e741a1826a 0x1cac19980530f06 0x90c2b1822d13ce) (w 0xa0413e82830342 0x1aa407485710c0e 0x5ec3724135826a 0x5d435141a18d4a))) (q (q (w 0x1e820d0c1a102e2 0x1a1a0dac389070e 0x1ae4007800b0022 0x126641b895085cf) (w 0xf9a2eac2dd0e11 0xfa237c0fd08de 0x181e20c85398a72 0x1aa62a9855f07bd)) (q (w 0xcde25383370945 0x171a35cc0b912e9 0x2e400245c78172 0xebe05c83ae800b) (w 0x17322e9c0b90ba5 0x2e42e845cd8172 0x182e05c860a8ba3 0x172a306c0b90c19)))) (q (q (q (w 0x2e40e145cb8172 0xbc605c82f08387 0x2afa373c0b910c1 0xff43e140b98172) (w 0x105436947098dc2 0x6f2384c70907f6 0x1cae02987298356 0x1cb606980df0f19)) (q (w 0x14fa2e8c5d10c15 0xe143fa460b8a5a 0x12c2e385e08e6b 0x117c21b8a148bc3) (w 0x2c0078680886f 0x34239bc7cd0022 0x2c401b854f046a 0x200400f813f0986))) (q (q (w 0xf142cb859307ca 0x210c40688b10792 0x2ae451786990d36 0x11941d5817f0b06) (w 0x2c62e98320803f 0x8fc4cd822d0cf9 0x4fe1df83ee81a3 0x8d60de80250371)) (q (w 0x130e06580c50de1 0x55239dc4030975 0x134240fc1e903ce 0x14082419b8336) (w 0x4160d388ce800b 0x1ab2430c24f0496 0x16c2082c24f020a 0xc417246ad852a))))) (q (q (q (q (w 0x39c20983d88063 0x8c18b488f85ba 0xf9a467c2dd07b2 0x1d32475c47301fa) (w 0x1f5a47cc7eb043a 0x138c47c48ff89a2 0x135e2c184d69273 0x13324bac2530ec5)) (q (w 0x13e427a82db0ada 0x26e649c87e092fb 0x23e63f084dd11f1 0x1f5c2b382af0af1) (w 0x23e64dc87ef11f2 0xad24dcc5670939 0x28bc34c880d11ea 0x23d63df843f0b06))) (q (q (w 0x16aa4f2c5030dcd 0x39c2f649e78b6e 0x27ee03583108bdb 0x1fba501c0e30229) (w 0x23e44f389399272 0x1eba27dc4fb09ee 0x1044202873711ea 0x15fc272879f082e)) (q (w 0x1464199832f0652 0x1fac27d87f31272 0x23d647c874d043a 0x23e6035841d0235) (w 0x138c27287ef0f3e 0x24e63a6821d0fd6 0x10fc232817d1439 0x17043d787bf0e6e)))) (q (q (q (w 0x1fbc3cf897d1372 0x137427184e50fae 0x1464199832f0652 0x2b043f987eb0b06) (w 0xb9c27d88f51272 0xca43a6821b043a 0xb9e3f08333065e 0x45a199c0df0229)) (q (w 0x214426744fb81ae 0x13d40e681cb0fae 0x72e3eb856f09f2 0x139c3eb897d0f3d) (w 0x200c3fd41cd89be 0x189a401c80b1036 0x10ec2c9462781a6 0xc041f848518b0a))) (q (q (w 0x24e60e5874c91eb 0x159c3eb84dd0fc1 0xb9c29e87eb0af2 0x173a507c4f509ee) (w 0x7c34c87d71086 0x146427a83ab145e 0x16fc3f584f90fc2 0x1f3421f85b70fe6)) (q (w 0x1eba00fca0f0b82 0x24cc3df801f1262 0x13743eb401f8dba 0x1f8400f856709f3) (w 0x7e50785bf0fd6 0x1fac3f084e50f3d 0x13e22e7ca0f0b7e 0x13943cf87af12fa))))))) (q (q (q (q (q (q (w 0x2ae408688008faf 0x28bc34d88b10fae 0x13e23ebc51908ca 0x1f5c3df85cf1372) (w 0x1f343f587e1003e 0x16dc2e085bf0fe6 0x1ac18d401f941e 0x173e21c86b889f3)) (q (w 0x1f5e23581730931 0x116a3f9c465093d 0x51e1eb814701c6 0x2542499c0e3022d) (w 0x10418048b5916a 0x1fbc26f89388083 0x1fbc3f08975003e 0x147c2cf4939803e))) (q (q (w 0x24e436e451f88d2 0x19ae2e5866a8dbb 0x3e607c80ff0ba5 0x3fe2c382710b29) (w 0x190a2c3c58312a1 0xe8c2a045d3888e 0x1fac133879e8c87 0x13d427b84e309ce)) (q (w 0x1f3400f87ef05ce 0x17c19942678fc2 0x46607381188f9b 0x20d249cc02705c9) (w 0x17c08a4835880e 0x25f613b86fa92eb 0x189e36e80df0c4d 0x1942507c30107e9)))) (q (q (q (w 0x1cac313465187fa 0x126c26486dd05ce 0x1d34133801f0786 0x137c3f046278dba) (w 0x1d3400f87ef0396 0x25f436582388397 0x17740668441030a 0x1bec3b188d30c96)) (q (w 0x23fa365c2670756 0x1ac3cf803109da 0xca436581bf0226 0x7c3f782e709ea) (w 0xc636e874d0786 0x72c01881150db9 0x1faa018c7bf0c4e 0x1e7c1d384ef0a7e))) (q (q (w 0x1d34018806500d6 0x13d4197832909ee 0x1b7400f87ef05ce 0x1d32018c2670936) (w 0x1f820e5c6dd13f6 0xc40e5879f09ce 0x1f82018c01f0fde 0x1fbc01887af039a)) (q (w 0xd84425401f803e 0x72e23883e50063 0x270a0e6c5070b29 0x1dd2133c9eb050a) (w 0x81a173c0e10506 0x81e00f824b0522 0xc52145c5890515 0xa52194c419073e))))) (q (q (q (q (w 0x10ec31b4295803e 0xac30f432f8892 0x13d614d85ac874f 0x224a0e7c01f039d) (w 0x7c14944f7803e 0x141e00f88e48527 0x22e22c4c01f11e1 0x7c486461f803e)) (q (w 0x1b2e00f89668c4f 0x260a36ec01f12fd 0x7c46246fb803e 0x1d8e00f887e8e9b) (w 0x26ea3cfc01f1321 0x7c4a347af803e 0x2e00f800a8f7f 0x25323b6c01f0ed9))) (q (q (w 0x7c3c047e1803e 0x3e00f800e8f03 0x27c2008c01f0021 0x7c4c647eb803e) (w 0x21fe00f8a088fdf 0x236233dc01f0cf5 0x7c4f44893803e 0x1d1600f87449173)) (q (w 0x2b123c1c01f0f05 0x7c54048c5803e 0x218600f886091b3 0x412356c01f0d59) (w 0x170c3a6401f803e 0x23960058684820b 0x2772404c56f1011 0x16e43e748f18b96)))) (q (q (q (w 0xa0c42c48ff8b76 0x251e12986e2921b 0xad44a6c2090d95 0x259e14d85bb0572) (w 0x170c10e89a70f5d 0x25f614082948f5f 0xae415d82850529 0x260e0d3862692ff)) (q (w 0x2396008800f11c9 0xad415d82110529 0x63c28684ce931b 0x26ee2dc8ad69323) (w 0x270e0c7850d09a1 0x1a2e0c9868b0c4d 0x2776172805f037d 0xaec15a82910f05))) (q (q (w 0xaae15581ce93d3 0x25e04b816502d5 0x59636a80cb0eb9 0xc7620c806b0639) (w 0x1d924f5c4191569 0x1b224f8c6df0196 0x23a647486c1019a 0x7a504c0cb0dad)) (q (w 0x24c052401f852a 0x34c06f868094b3 0x82c10981ce94cb 0x15bc0c988fc8417) (w 0x966108825894cf 0x246a535c0d3022d 0x2734125491b8326 0xa440e74a6f81fa)))))) (q (q (q (q (q (w 0x87442a89a29503 0x24362e1890c951b 0x64c3b78783037d 0x2a660d5889c951f) (w 0x2a9a540c2971501 0xa4c1274a9d8832 0x2ad62e18892954b 0x2afe14988f3039d)) (q (w 0x73a562c2530cf9 0x137c36c41fd83fa 0x27a44a686dc95a7 0x112c13b8598929b) (w 0x31c37045998d06 0x60c0194ad58dfe 0x24541034ad789a2 0x2b662b589158452))) (q (q (w 0x221a478c1d511e1 0x2b7614086271502 0xc6256fc43f12c9 0x113c3464ae38606) (w 0x2b96241868c889f 0x1a32573c0530f19 0x5f435e448b8916 0x8ac0c581ce95db)) (q (w 0x24a2577c241047a 0xdee231837b05e6 0x28da578c5b70fcd 0x14044f24af382e6) (w 0x246c50c82c493cb 0x2bd6150837c9237 0x119c5794af78e0e 0x2be6172861e95e7)))) (q (q (q (w 0x26da57dc41b1525 0xe7c27b441b8836 0x113a18ec9eb063a 0xb5c268444f88ae) (w 0x124424544f78a16 0x1f3c19a87f68917 0xa142948588866b 0x119c57b49b78d96)) (q (w 0xd8c18149eb88ba 0x22f257bc31b063e 0xb7c26848bd959e 0x22f40b54afd832a) (w 0x2bfe1ca868c917b 0xb1a580c29310c1 0xeac21e4b0392e2 0xa6412c8b00887b))) (q (q (w 0x1e16137878484b3 0x1fea335c66b0a11 0x241a330c3850cc2 0xeac2c18a2f0a66) (w 0x206c32d849f087e 0xeac1e486411086 0x12a2580c465087e 0x23ca582c17d0712)) (q (w 0x202c4df48f38546 0x127a4dfc6830c82 0x1512422c3c9108a 0x1b2c4c64b07872e) (w 0x176e13b85da931b 0x2c2636c89350f35 0x263414f82090571 0x24640d38a3e853f))))) (q (q (q (q (w 0x155c2a8899709ea 0xe44296498d8af2 0x14f42a28251147f 0xbd417980b09617) (w 0x2c3603481be8163 0x234a587c0cd0e01 0x71451d4b119116 0x67e0ef819e9477)) (q (w 0x1fd2589c0610665 0x6f258ac7db09d6 0x196c24f4b178f06 0x2c6e14c871a9633) (w 0x44005800f0c71 0x2c7e2718760963b 0x138c3ea4b218eca 0x13843f24b238fb2))) (q (q (w 0x2252593c7db164b 0xa8c1554895831e 0x2a9c535863c8547 0xa4c0fe42ab9156) (w 0x10be217813a83fb 0x11ba1d7c2c3075d 0xafc315446f8762 0x160bf80048c57)) (q (w 0xc72455c5b71319 0x15c4185431d8832 0xafe15f862c8617 0x246a04bc00d012d) (w 0x13c44f2462d8ade 0x2c616080b09237 0x99a21bc3b1086d 0x16e44db42678542)))) (q (q (q (w 0xebe1d783da931b 0x99a04bc32d012d 0x167453742678b72 0x26de07e8af287b7) (w 0x1d5a23dc47b15c9 0x1d824f2c6ef019a 0x15841254a6b89ca 0x1f7426f87e694df)) (q (w 0x1d7c26f876095cb 0x214e42987c895e7 0xf9244ac895003d 0x2b4c36b4b2989b2) (w 0x1c8c399879895a7 0x1cf639e8b228e67 0x2c8e3d084e30f35 0x2a21c9c3930969))) (q (q (w 0x3b40aa4b2b8f02 0x7dc0e74b2d80f2 0x2cbe0ef81ce83ef 0x1e32492c0db1249) (w 0x102c5444b3181b6 0x3c00882c49513 0xf92599c2e305c2 0x42160c2c10586)) (q (w 0xec41f342c38866 0x40c17843e588da 0x23c05341038b9a 0x11b602f8ae68867) (w 0x18fa33bc60d0ced 0xe1c3cd4ae781ae 0x62c11f4b358d6e 0x1af402487a2966f)))))))) (q (q (q (q (q (q (q (w 0x2b1e5638b228093 0x2c8e37c81790db1 0x1b92222c4450951 0x7945154b3982f2) (w 0x5640024a2b8152 0x1b040bd86a0800b 0xb6c20983d69677 0x2cfe2098a1a967b)) (q (w 0x40a222c3810889 0x452080c2f10202 0x7c42924103809a 0x157c26a42f18b3e) (w 0x167e14685a48a4b 0x46a2d2c0e715cd 0x29cc3574ae78826 0x1ec54082b094e7))) (q (q (w 0xb6c2098ab29683 0x2d0e16d83189567 0x2d1636c84e30dbd 0x1e925a3c00b0591) (w 0x1d5a5a4c7e709ce 0x1b3a5a5c76109ce 0x2d3e36c8b4d89ce 0x2d4618f803d0629)) (q (w 0xac238fc3b30e3d 0x169408b4b538436 0xdb61b6852a8b4b 0x156c23f83ff07d9) (w 0x155c5254b5592c2 0x18408c4b5790da 0xa6c30789608233 0x293652683ee8c1f)))) (q (q (q (w 0x25720d8c1b10565 0x13fc54f4ab19562 0x111c13b88e096b3 0xe4e241839296b7) (w 0x120e27f880d0b35 0x19fc5aec4e10f55 0x1ac5afc7930f5a 0x9f613e887e96c3)) (q (w 0x2d8e36982530f85 0x1f9223cc47909e9 0x28ec1034b6589ca 0xffc17d83ec9477) (w 0x11f45164b6788fa 0x3c1804a2d87fe 0x6dc01f4b6986c6 0x2dae02b803e836f))) (q (q (w 0xfcc1f8842d092d 0xe8410c80ac885b 0x1aac03387568433 0x155c2b1834896db) (w 0xefc11880ba8693 0xb1c16483ec96df 0x9340d5874087db 0x2dc61148ad9057a)) (q (w 0x224a3a6c5bf0e99 0x8bc43f4b738b7e 0x2dde12582b916eb 0x2bac31d4b798536) (w 0x92c43082310426 0x8d431d486190de 0x8bc123820b0e56 0x24ec3da420b8462))))) (q (q (q (q (w 0x257414d86f10e1e 0x1d04430820b16e6 0x2bec3d48b710eb2 0x1d045b0811a8417) (w 0x279c1b88a5e846b 0x21b4127855d06fa 0x139441442478536 0x1eb40838575046a)) (q (w 0xad2105c20b0f62 0x2d743d642358d96 0x218626e87ac8e57 0x22ea575c4011525) (w 0xd043054b5d804e 0x2a9c57b460b8646 0x24d25b0c06b05b6 0x29841f845b38b66))) (q (q (w 0x19461fe83b70ca2 0x283a530c457150d 0x16b42d7855b0a4e 0x260622989808ab7) (w 0x12da507c45507b1 0x165a25bc477089a 0xb1c1f84a878876 0x13bc31c43f18592)) (q (w 0xfc420484070f1a 0x2dee129878c96e3 0x256c5bec4e30f19 0x6c447e4b7f8cea) (w 0x6c61148add0492 0xe1458e840516f9 0x15941f685810fae 0x25bc114870b092e)))) (q (q (q (w 0x19f42ce82c90596 0x2dfc39b867516e2 0x125e19883250656 0x15ac2b7873d0f19) (w 0x2b1224bc52f092e 0x125e24b868516e2 0x1a342b384dd0c65 0xc941958331092e)) (q (w 0x139431c4b7d8cea 0x125c3468675093a 0xcc4192832b16fa 0xad43b182ba892f) (w 0x2dfe2b883d696fb 0x14bc274861f0e05 0x2e042b787029703 0x138c33a4b8389d2))) (q (q (w 0x127a5c3c78d170b 0x299a5c4c385087e 0x18c43428b8b95ba 0x159c30f4b8d84a6) (w 0x14bc5c6868d171f 0xcc419582c50596 0x2dc65b8867d064a 0x2e465b884eb0c65)) (q (w 0x16dc5c9c4050afd 0x2c74274868d172b 0x18f45b886331722 0xc94198832b092e) (w 0x1d5614d8754892f 0x16bc15c81f90569 0xb2c2b6861e83f3 0x104c562878c96e3)))))) (q (q (q (q (q (w 0xcac1988b1d0822 0x13a43c64b91864a 0x18cc5c883d70ad2 0xb24162852f16e2) (w 0x2a0c5604b71864a 0x2c742b483d516f6 0x18c4192832b0662 0x1a41d443d596e2)) (q (w 0x14bc541c3150636 0xcc458e82c7058a 0x2dee31883250656 0x2dec22a84f901e5) (w 0xb2416382c507ba 0x2dc43188233163a 0xcc4192832b07aa 0x2e3c5c343d59722))) (q (q (w 0xb14165852f0e06 0x13e619583250662 0xb2c3c685731701 0xcac1928331058a) (w 0x160c455863c8ae7 0x19f421f80cb120e 0x15cc20b841d0e6e 0x14bc27c84c109fe)) (q (w 0xeac3188233163a 0x125c1ea863b13da 0xf5619583250662 0x2e1434686471505) (w 0xb14297863107aa 0xcac1988b1d058e 0x137433a43d5864a 0xb2c2978b8f0c66)))) (q (q (q (w 0x1e3224bc325058a 0xb1416584971706 0x1a14192832b0662 0x1074525432b87aa) (w 0x125e20883d687ab 0xcae19584e50ce9 0x207c26a81df12e5 0x15a420a814689ab)) (q (w 0x13e62078a0e828f 0x212a2b9c3990631 0x39c1ee46318a36 0x35407286568c7b) (w 0x7d607481f48e07 0x195e029805f0cad 0x2412219c0510865 0x176411c85490a9a))) (q (q (w 0x75c0f183668a93 0xda40524367838a 0x16fc4774369815a 0x1cde10686ca8bb3) (w 0x24a2244c4890779 0x2d4a231c46306f2 0x29414980930d96 0x86c012802b031a)) (q (w 0x81c11781ce903f 0x11441b4800a920b 0x15c4509497388b2 0x1646229859093db) (w 0x4ea433c5c310cd 0xeec4f6442b8856 0x9e4281859a93db 0x283e23b83bc8a07))))) (q (q (q (q (w 0xe461c885bd0965 0x18f2509c4091281 0x38c27c463d85ba 0xc7c1ca88ba89f3) (w 0xb1a541c2df15fa 0x2c1a017c02f016e 0x142c2a24b078a1e 0xc8c196845a963b)) (q (w 0x27fe23289fe96a7 0x22e645c82fb0015 0x10a41b2834311c9 0x2dee101809a96e3) (w 0x16aa5c0c05f007d 0x8040e7495992b2 0x2e1600380f29707 0x1d7c32384e10ead))) (q (q (w 0x1cc639887610ace 0x15142a181e71705 0xe7c5a54b8384c2 0x87415c82bb1706) (w 0x2c8439c87310ece 0x2c825c3c7310ece 0x1cc43b38b870b86 0x159c270875e8e63)) (q (w 0x2e1e2df87610af2 0x133c269834b16b9 0x29ac3b244cf832a 0x2752535c767170e) (w 0x23e439c4b5d931a 0x11944b24b878eae 0x2e3e26e875e92cb 0x1d5c5c8c8af0eb1)))) (q (q (q (w 0x28da5cbc76714d6 0x10fc1d58965021e 0x1d745c386c9172e 0x1d9c53587570c8e) (w 0x10fc1d58a14972f 0x4340858b911733 0x1d745c386c9172e 0x1d9c53587570c8e)) (q (w 0x206c2c387608217 0x2d6427f810f1216 0x43621f89b90ebe 0x1d640868a290ec9) (w 0x42c3ad8405115e 0x191c3ae8b870d92 0x42e3b38a6b0eae 0x1d7c3b284dd0ec1))) (q (q (w 0x1d6c2028a291372 0x191c3ae810b08ca 0x42e3b38a6b0eae 0x15e43b08567171d) (w 0x1d9c08587690b6e 0x1b2c107898c821b 0x27ac1ed864d148e 0x10142a885570eb6)) (q (w 0x25e451486c90af2 0x16dc08687650b66 0x191c3ae810b0ed2 0x42e3b38a6b0eae) (w 0x4361d5843f136d 0x99a087c8c1093d 0x2dd41594267891e 0x204c2a38a148b67))))))) (q (q (q (q (q (q (w 0x1d7e14c8a4c8c9b 0x1b2a460c26f13fd 0x83e28386fb041e 0x141e36e87370ed9) (w 0x9a42b284310b1d 0xc545b883f284d3 0x2bf429d81be87e7 0x239409f8331032a)) (q (w 0xbfc3328397061a 0xc3616d835707e6 0xc7c031813f0d09 0xd5c1f982ff061a) (w 0xbc126430d85b6 0x239418f84f70366 0xbfc186842916e2 0x2c84332873907e6))) (q (q (w 0x2d2c16d861106ae 0xfe45a5402f95e6 0xdd45bd402f805e 0x2d2c1cf8b20861b) (w 0x10c653784cc87e7 0x228a27bcab3007d 0x24c51545658712 0x1a401f458f841a)) (q (w 0x11ac0b984a68ccb 0x1cde2b183f48df7 0x2ada451c06114b9 0xbc42d1490b8646) (w 0x11a41bc849e85e3 0x274e02d89d2931b 0x14c085889d1641 0x36c1ef49eb8356)))) (q (q (q (w 0x28ae2b682db0776 0x190a523c231040d 0xfa321c2210b86 0x8840564a4d80ca) (w 0x42e2ba810a94bb 0xbe085802f0ecd 0x2e12535c46b14ed 0x1b2c1584a77801a)) (q (w 0x1e0436589029567 0xb8c4f04903841a 0x15a424b4ab78ada 0x2d6e2c18b5a892f) (w 0xb6016834d05c9 0x1d5c37780e10d9d 0x9840ec81f685cb 0x10ce1cc843283ef))) (q (q (w 0x2dc636980c50de5 0x20a41d5843f13f9 0x2034421858309be 0xb124fec4e10d32) (w 0x18fa490c4d31242 0x24840ce863f8656 0x189c30c49218ade 0xac230cc56f1502)) (q (w 0x8bc3b14b758536 0x2e1606b878c96f7 0x1e3208cc4130231 0xc7a5c3c0d701ce) (w 0x23c21cbc2d5072e 0xc9c24948f184ba 0x139c38b44938646 0x23d25c8c70d171f))))) (q (q (q (q (w 0x7c442548f590c6 0x114c3464b978ffe 0x4ac0b44b9b889a 0x21962b88864973b) (w 0xc7259bc281166d 0x15b459e4b9f8b86 0x2136205884c967b 0x1d5223cc58b08f1)) (q (w 0x123440a4ba18b6e 0x186614b8618902b 0x23c20fbc1f71705 0x13cc33b48f189e2) (w 0xd2e1a5860a8cef 0x402176c2ed08c5 0x104c5b041018582 0x118e0318a828583))) (q (q (w 0xc7a305c0db10ad 0x137c38a4a8385ae 0x22543b44b618e2e 0x234440e884a912b) (w 0x188c4d184fd0a2e 0x1b0c367844b08e6 0x8743d784ed0d82 0x221436b890d0b86)) (q (w 0x170c4d186ce91a3 0x7fc36c8b4509ce 0x7fe3b787830c4e 0x6fc0ff803b01a1) (w 0x15bc0c987830372 0x34601f88d10ede 0x8fc4cd80b71719 0xec4c1856f047a)))) (q (q (q (w 0x1dbc3c181b9037e 0x26a205bc03f0326 0xa2423980fd132a 0x1cf43d7886716c2) (w 0x34405b803f15ba 0xa6c30c8ae4816f 0x2b7443340b7816e 0xfc05b8b8b0e7a)) (q (w 0x2b1c2ab8990816f 0xb5c00f824b14de 0x16b426883711582 0x131c2c086d70b56) (w 0x6142cd859709fa 0x9dc44585490d22 0x1b0414d89530896 0x16ec4b3847911d2))) (q (q (w 0x2dc1d586e30d92 0x2c7447240d1807e 0x2c841f9821d152e 0x11e457985bb1696) (w 0x34412987690b76 0x1662068c0b7007e 0x1b3c360862309fa 0x139c2e1821d156a)) (q (w 0x94c36c8b450b06 0xfc05b83ab0e62 0x2e7c39e40b781a2 0x270a068c733007e) (w 0x2a040ffc18f13ba 0xae415d81f70736 0x34401f85c3043a 0xf0c05b8607158e)))))) (q (q (q (q (q (w 0x3461188130816f 0x1be2098cb291095 0xfce377823f89ce 0x127223cc00b0c7d) (w 0x155c4ae449d8ad6 0x42445883e6898f 0x14644a88a1d0d36 0x160c49e410988ca)) (q (w 0x1dbe2b787328b5b 0x2a2a03ec07d0865 0xd7c018443381b6 0xd7e35484d28063) (w 0x221c3d7c991039d 0x8bc3d7486794de 0x86c58647af8ac2 0x234622a892a910f))) (q (q (w 0x23961dc844d0c51 0x6fa486c06315d1 0x72430b4983832a 0x15ce16b85728c2f) (w 0x7644ac898b0445 0x88e14d82b9056a 0x28c3c0812f0295 0x25662038aa6825f)) (q (w 0xb4a4c5c72f0945 0x38c08e42d3927a 0x26562328b96823b 0x266e1c481750951) (w 0x5cc3648b6d0621 0x18c50849dd8eae 0x2a2e1a8814a9423 0x151c45f414f829e)))) (q (q (q (w 0xec44244a978cb6 0x142442843b188be 0x1eba22fc66f0642 0x111c3a545098aae) (w 0x42c58f87668cdf 0x87e10f803e8e97 0x164a424c50d0a7d 0xce6221849f0672)) (q (w 0x1bac5a584131265 0x1d9c21f84470eb2 0x139c3b048518216 0x1a12574c10b0ece) (w 0x8744f589d310e6 0x2ba45b68b210e72 0x5d40b886ab0dd6 0x214424f84a306ee))) (q (q (w 0x1aae233810b0ece 0xac4428c27f10cd 0x15b416d89c31502 0x139c3ab821d15e6) (w 0x2c8408587670ec2 0x1bac0868759007e 0x1aac3648a9b088e 0x2252355c10b0ece)) (q (w 0x1ac3ac83ab0262 0x1ce457983e30582 0x1bae08587670ec2 0x136451789bb0ed1) (w 0x1ce437586c9100e 0x206c59084e70eae 0x119c35586591016 0x1aae08587670ec2))))) (q (q (q (q (w 0x11ac50087851191 0x26ec21f87690b06 0x1d645908739043a 0x1d9c355875b005e) (w 0x1b260ba802f8216 0x1d8427389dd005d 0x42c3b386ab0eb6 0x1424125402f8d92)) (q (w 0x18c4c145098476 0x1aac43b86848d57 0xa643a58765043a 0x21c457984e70eae) (w 0x42c3b387610e72 0x1422017c02f0e0e 0x1cc43ae410b9502 0x183422f402f805e))) (q (q (w 0x142607e83ea88bf 0x259c111c5070445 0xab458e460d8b76 0x7fc016834103d6) (w 0x874286818f1386 0x7a60f489a4805b 0x1b7a020c36f0081 0x25a0ffc6fd018e)) (q (w 0x2941a383a506ca 0x136047804d0156 0x25e11680d514f1 0x16fc15a827d0571) (w 0x8743458588814b 0x189c15c82010502 0x1eea100c21d10b2 0x186c12a427d89be)))) (q (q (q (w 0x9f43e142558386 0x6fa100c2010b7e 0x1ee434b81930cae 0xba100c21d0402) (w 0x189c017427d8cf6 0xd1e1cf8a8c8683 0x12da19dc33b11f5 0x240c52c436f87ee)) (q (w 0x12440b444b78d96 0xa4c0b141698546 0x162610d87468547 0xa640948a530d95) (w 0x186c2c482b08c37 0x14cc58c45898532 0x10fc1e489071086 0x8541498b9c8a67))) (q (q (w 0x12344e8461b8f02 0x234c2a388c28cf7 0x12a432d884304ee 0x2ab43d24685887e) (w 0x2b644f2468b8fee 0x10745b9829d017a 0x227c418868a8d93 0x222c348874d005e)) (q (w 0x2dcc37786c90792 0x10fc20e87a10756 0xa742ba882d1102 0xa7451487a0853b) (w 0x1b261188a3a8d17 0x2ab447c86790c7e 0xa7614e868b154e 0x259405e890f03fd)))))))))) (q (q (q (q (q (w 0x1f043d887f7087e 0x257438c41ff8f9e 0x26d40ff468b81fa 0x1d3436f87c10d16) (w 0x15ac20b84050822 0x1d343d041ff8452 0xbc14e894103fe 0x105e32387a083ff)) (q (w 0x1a2e37e889f0fed 0x1a443a7894d1156 0xeac21f83c91116 0x10443e087b10196) (w 0x1f3c36f857f080a 0x1c1e21f83c88dd7 0x1cc6421865b14d5 0x11ac12cc2590e31))) (q (q (w 0xcec35c87e28e73 0x210c4068ab9079e 0x75432d8271075a 0x2a7c50388e1142a) (w 0x10fc06585830f0e 0x96219dc8af0f62 0x1fdc39c833b02e6 0x101455842598b6e)) (q (w 0x24ec4ff87190f82 0x1bf40bc8277088e 0x16dc3fb874f04b2 0x1b7c20b87cf0dd6) (w 0x9660ff829d0f42 0x227444681fb165d 0xaec13081f70626 0x16fc10e857f0572)))) (q (q (q (w 0x1e920fbc259007e 0xa6414d870d1276 0x16fc44986ef16ee 0x7ee0ff81f704b2) (w 0x1e92189c26f0a91 0x1f4a19dc5bf16f2 0x96419d88311392 0x28fc29e433b83f6)) (q (w 0x13f439f821d0a8a 0x10043ca83ab0b32 0x7243c985831526 0x224c3cf89550dde) (w 0xcec2ce81f70f2e 0x8cc12c85bf03f6 0x11945cc41c983fe 0x77e0ef89d483ef))) (q (q (w 0x9c40f880370ba1 0x30c06788c904ea 0x160c4ff8ab9146e 0xeac23281f7123a) (w 0x112c3be41fb887e 0x9663a6802e83ff 0xef219dc3ad0d71 0x114c42b43bd890e)) (q (w 0x29c44ac863e882f 0x20d2243c4071462 0x1ac547454581aa 0x1bae12987f48ba3) (w 0xefc4bb47398392 0x27ec33c863f0462 0xfa3a3c40712b2 0x24ec37e874b929a))))) (q (q (q (q (w 0x1d363e7859d0b8a 0x2c4c31f81ab1465 0x119c1d588db0dfa 0x18fa3abc7470f82) (w 0x104c08c8759954e 0x26c411887570f62 0x1b7c3a687f710da 0x1e840e487f50e72)) (q (w 0x27a43a741198f9e 0x26d42e289b30c4e 0x72408c802f0e73 0x104c55385a48233) (w 0x34c420868a8b4b 0x248c267468b8462 0x222c348868b0c7e 0x132443880bd07c2))) (q (q (w 0xbc3e7829914de 0x16943d8873d0e72 0xfc3fa87470f82 0x1a2e129802e899f) (w 0xa643758245005d 0x133e38c84cf0dbe 0x1bae02e8079096d 0x59e0b3837302c5)) (q (w 0x1e840e48119099d 0x10c01d83168233 0x2dc2d287b086e7 0x1cf2267c7470f82) (w 0x94c01787f51716 0x46426786df007e 0x133e0e487f50f42 0x1aac508890d0a29)))) (q (q (w 0xfc2d2c21d0c46 0x169239cc39f0b86 0x24122d2c39f0b86 0x2a04122824f0c2e) (w 0x16ce2d9824a8c2f 0x2c1a3a6c3ff0e71 0x2dc3a0474f842e 0x18c57147578e86)) (q (w 0x1d6e16c8323000e 0x1d7636880b70da5 0x1d341cf875b0ead 0x1d8618188ce8eb7) (w 0xc8c3ad840b08a6 0x1d6e3a68007073e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19041799252138310980648964),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(15,17114169513),(20,8154397711225463095432),(22,596756317761046542214925459609),(23,1474612),(24,210015244378183),(31,168),(32,13423403151),(36,9150485859658302169097),(38,4868332962466785702914012541493383),(44,86321931624581),(62,7564070381167729320071),(75,1121499673456222355),(76,113260906021007),(80,12544240884268099248148),(82,136905372450997),(88,262474421489161483201370275844),(89,124824616379946375282081811),(91,123703179010133),(92,15089819494550180372486),(96,8412688192242479177875),(104,120407060545683),(122,954862087519273109),(123,1144037465621446814),(124,15089828501747556081668),(127,208914457518133),(128,119998505593084561550729220),(129,84122572824711),(130,16175079605),(132,21103969166862767283573406774688161813),(133,132506520486057),(134,436896998315253785),(135,4501442454832206708796),(140,131956428636232),(142,972894628037730440),(151,56826044376436179616276617),(152,115465033918157287351574610),(153,75564874335441879278280851),(154,1008923426667438233),(159,122060287959187),(160,16712106225),(163,616561847453757594453954560153),(167,923341288241315988),(173,815243900054413407),(175,115758115495227372037423126),(178,8264952076524132671509),(179,113812205461658),(180,9408771817283408576654),(191,548888),(192,140204444410069),(193,16108069005),(196,1315106069726666756),(204,436899197472735254),(205,1062975419295572101),(207,851279296895164548),(208,711654512695975969),(216,1153055657777602729),(218,1080973868241920017),(219,96768164659336),(225,1769972931565568044),(228,16711024712),(229,14094852773211485651023),(230,1711434935388569645),(231,12483674284),(239,1153061704151965861),(244,130302598029444),(246,1720444884831576111),(247,122060220833993),(249,124825649438156246720233486),(250,959370086871089305),(251,4685909891720541372436),(252,1153061709185532094),(253,314468810091766587698415312928),(254,11678351519),(255,38386604889056314461986836),(256,8892294513365406130262),(259,1458348),(261,136903425990740),(263,140753662894237),(268,8892235962170593083528),(271,16174686353),(273,1153061708446892189),(282,140750240465053),(285,1433769),(286,103366241058964),(287,85770027737116),(290,1556661),(291,17114800368),(296,16040476847),(298,3910970980995202121752),(299,9445854485206170927256),(300,16712081460),(301,194071050813500),(307,1148550410560331933),(308,9372044992012438880411),(309,38387158345452511361024053),(310,125906229469332),(313,208913383776285),(317,1144013822429503583),(318,17114734644),(325,1720444882952609823),(329,12819202207),(330,17114325164),(334,136899466231880),(335,140754602500253),(337,94568671559822),(338,14899601567),(341,9371918877475420184702),(350,815235655193903188),(351,262473514794756239832910438404),(352,8449572673190710550681),(353,75566055071188231870718099),(354,108311694327940),(355,109411205955716),(356,116008275722372),(357,124804368744580),(361,7708117871409498564297890300731396),(370,7379368705414207340568),(371,8412706189046654935193),(372,1026937276964839556),(374,3579060206902842753046),(376,945896811412547764048678862926),(379,12027664488512367419398),(380,12027736547755672788998),(384,113263121064070),(385,117661570228358),(389,66498779337646440900370566),(390,131402243891334),(392,118210990121096),(393,6973283637760729841684),(398,9445818456958035107993),(400,15053020595190753755202),(402,112709740839044),(404,8892344063958369992857),(405,80273342496881),(407,14610298739071461736514),(408,120406322233476),(409,86321931550853),(410,75264635363066668051726432),(411,1585320401457225760),(412,14021110830164813267021),(413,2576140873485459673672115334627372),(414,9187564039377218240664),(415,1720444882952626235),(416,12685000756),(419,633898146196754210506172563625),(420,972894631259168916),(421,9372031469667812245678),(427,1031445275377049801),(429,1711434936193818669),(431,73752924596187167796265108),(435,1153061158758228133),(436,932341889620869256),(438,131957435981998),(439,1153045214363574485),(441,7969930299079092658311),(445,34155954870289456265691158),(446,1148555360644874430),(449,1031441426146336915),(456,75264524615086170844102863),(457,8302025743848468373649),(459,8892303538159263228040),(467,98967322140813),(471,462801633311871894194208710472142482882564),(472,3579082731498989207584),(474,14757800630218742456338),(478,140202431152343),(480,13208620918393862373446),(483,28413151353713249686683668),(486,1866192158128120523177374324523020),(490,1148554810553344153),(492,990910679573102740),(493,1148515767353024535),(496,1531277205459083284),(498,1540300897656692758),(502,8191327264453851922564),(504,972895726811005060),(505,109961632751644),(523,8302007727800557576340),(525,136904298635417),(533,995397782834733202),(534,76775054659769705311027358),(535,1004404982089474194),(536,1099008066820014270),(537,9003002018649833971859),(539,3579078225700204052500),(542,31133566520768538924982345),(546,12987016787980898795549),(551,9150598491985956544632),(559,517247809061950484974035898784748176523308),(561,72543998799092186361438341),(566,9150346253019401756792),(567,1540281106178498585),(572,8855419053362740609158),(573,9150598493085333971064),(577,1878063173799215164),(578,9445881514501254660255),(579,1080982121559269529),(580,120411020517535),(581,9408956492908697215096),(585,1144037465621446861),(586,1117003217701371920),(587,9187469457737461080260),(588,314473646385412920766806753312),(590,136903627710645),(594,14056855885013754445856),(603,66497893664223128965972104),(607,3006791),(609,954848886466486293),(611,2007199),(612,74961665921338910543388820),(615,16107044936),(616,129757741613220),(618,604183958513357732669514031252),(619,1720444884228038718),(634,140754603163870),(635,1031441426616492185),(636,1013427027301343385),(637,118761551241363),(641,1711429986982141981),(642,4501460470880117825568),(643,17181155473),(644,12617996332615759814681),(649,131957301805228),(650,130307430383788),(655,14093884496543895789647),(658,9003074083390563582116),(661,131957436039342),(662,139654017433774),(665,302091525835650985559698587668),(668,14497161369),(674,7933005274737353629843),(676,3394583748519789887508),(679,1878068121400131634),(685,633902378027445694214442565766),(690,106389641527148872808505361),(697,8449532134196792926344),(699,140754200223957),(707,1720444884228038750),(708,8412431456273836417124),(710,140204578291884),(711,62871669742819338093822097),(712,9445818456959042101453),(716,4501491989479634149405),(719,14093884489946221633567),(722,8892344072204908306565),(724,9445881521099331322062),(726,1711437684973281372),(729,140753663148220),(739,1751936540138848260),(740,12617908383),(741,1751958533056086060),(742,1787965337157812228),(743,2576140873485902440565880637571116),(744,1031434827734524057),(745,1585320401456832537),(746,65289853509024612403519621),(747,1878051627853185044),(748,16712081637),(749,1535786852735688733),(750,3547445),(751,31133234447846165530722324),(752,21763099804354644795244548),(753,3252489),(754,14315015698960621871108),(755,3350797),(756,3547409),(757,14352044320389790793794),(758,1013427024415490181),(759,689132662241525788),(762,2892057),(763,3547417),(764,3350811),(765,115465033918161135642271766),(766,3547421),(767,3547423),(769,1787984030600568836),(770,14794766178158820032578),(771,15101141145),(772,29319919527919613383016470),(773,66498890031623881197068435),(774,140203840512157),(775,17114603735),(776,1031442526463664276),(777,3416373),(778,38386973855493776128655380),(779,17181278364),(780,15369494709),(781,8191151593282797183118),(782,3252551),(783,9003092097790079762628),(784,2089209),(785,9445818463006959935664),(787,12685058222),(788,8449622216635707965641),(789,30225949719762040749342724),(790,8449424030210194456708),(792,1720444884227965007),(793,1026900988382969956),(794,2271904730338006202848682145497134),(795,14610298737421724516418),(796,900800198816596040),(797,954843394345042004),(798,73752444949314405024342149),(799,131951194325124),(801,1085498367919530129),(802,3449173),(803,16711950537),(804,990891434361176217),(806,32644576221334235582300180),(808,968391031296041094),(809,12986944728738600427593),(811,7895967656007152246870),(814,846776247090651269),(815,3514721),(816,279805582297442758076450619465),(818,13490069641),(819,3383655),(820,3449191),(821,277331515939669825596911108140),(822,2271899778577775274351287710793772),(823,1585320400517308441),(824,118761685844115),(825,846776246755074181),(826,80273342496870),(827,33854018585804027250196524),(828,14496768133),(829,9408956492909435781240),(830,684627416702812184),(831,16711983320),(832,1008886589873487968),(833,1531270608053510173),(834,3579051200252001648669),(835,657604719426961424),(837,12080586777),(838,1117012568181407864),(842,3137889),(843,1031423831812808851),(851,38386973864499874327928857),(852,1022438075987951764),(853,1031434827398979717),(854,1148555359906676908),(860,314470321470415540720478142508),(866,9150490364358582894712),(868,11275493510),(869,12685000861),(870,140203907219615),(878,17181311133),(883,262470492037476332793191841836),(885,66498336521189987133300869),(886,968391031363379333),(893,12987079838375883300889),(897,7896021699202881994838),(899,1531277205324840980),(900,977398225181523992),(901,711649014467035166),(911,1540282755445891091),(912,12618036865013211799574),(913,13422764133),(914,959376134184804486),(915,1878068120527716429),(916,96768365756551),(917,125358553333833),(918,9150292209824074612856),(919,1144031963700273247),(920,12581251468755078471705),(921,15302459513),(922,9150665990447714410569),(923,122060220711091),(924,1085491219751575685),(925,9445746396616157954201),(926,16107995257),(930,1153024870847832212),(931,131955825385625),(932,4685896379820604301341),(933,2097309),(934,1085491219684466821),(935,1153054009516957869),(938,17181958366),(939,1013427578130989177),(940,8855410043411284246660),(941,8892344066157594058873),(942,8301998720047989596184),(943,122060287959199),(944,4462664967585729376767198501060741),(945,105015844151461),(950,17181409425),(951,134703597658233),(952,12544222866020157857817),(954,68916889132202542184505492),(956,102762421323924269040902169),(960,12483698833),(961,12483698857),(964,123314603042287727034376258),(966,1116972980930379896),(968,1116994974048518160),(983,9003096601386552770729),(991,140750240522385),(998,92919269892229),(1003,314473646385412920765866827801),(1008,140754602655889),(1013,140203907596460),(1015,140749636362385),(1017,12987079838376689066064),(1021,12618036868861838114889),(1022,12618036870511105556559),(1023,210015244501054),(1024,1540282755446382614),(1025,124826276812127629019258942),(1026,108313439240333),(1027,12618009843414641926169),(1028,1031423832416821401),(1029,3383639),(1030,3416445),(1031,3121505),(1032,4501491996077509541968),(1033,4501491996077509541920),(1034,9445881502405955821775),(1035,66498963570875804693971084),(1036,1540282755446104086),(1037,3383679),(1038,3137917),(1039,6235742678274056265861),(1040,614066016741436871463250935868),(1041,123709488226505),(1042,14093884491596093464663),(1043,977365239832674376),(1044,977347095474798616),(1045,1121515614495309896),(1047,977347096280104984),(1048,17114800369),(1049,1866130252360779871084523250941964),(1050,968384432145899668),(1051,1724931989905735712),(1052,3468379745758919294996),(1053,977365238222061640),(1054,977365238222078024),(1055,28413151353713248545513494),(1057,3416405),(1058,29319919527918515348176916),(1059,29319661241973535297241117),(1060,8892402626147359522989),(1061,210015244632158),(1062,9003024534998502449353),(1063,999917878962102407),(1064,73753367358564688618397853),(1065,125359358943328),(1066,8818516562414382162116),(1069,9445818456959310561481),(1070,7379386762146062336052),(1071,9150274193224595308596),(1072,116555816673364),(1073,11946762375),(1074,117110606307475),(1075,9003096601387291066537),(1076,968384434159108228),(1077,756691608481308705),(1078,2089138),(1079,12752068743),(1080,11342700679),(1082,140202833338510),(1083,1556627),(1084,14093884491596093440062),(1085,134153036538004),(1086,68916741666347340694356100),(1087,16174760113),(1089,972895731106521223),(1090,1080989265096024088),(1091,110512261333137),(1092,29319845709414273399390228),(1093,3514709),(1094,132502493888648),(1095,990909029500002437),(1096,139654017376430),(1097,17181843613),(1099,99517413531784),(1100,140753663148201),(1101,85837312131222542831747084),(1102,132502493905032),(1103,1711437683899146269),(1104,16711876821),(1105,950370032562618505),(1106,118760745934993),(1107,12617900199),(1108,1157562007659987028),(1110,1031448573777617060),(1111,16711852233),(1112,3449175),(1113,3137879),(1114,314473646385412919117069566022),(1115,4685909895569302077472),(1116,981902929958609095),(1117,1080994216388403336),(1118,9408920463560983077023),(1119,229256362426428),(1120,6973441270347375239200),(1121,4501442453731889610784),(1122,1013429776953188487),(1123,12618144956902162448454),(1124,38387896215219308503482400),(1125,1724931989905834064),(1126,3514711),(1128,8302007727800288780421),(1129,12544222866021097578525),(1130,17181909173),(1131,3984933619668022165536),(1132,103365905580191),(1134,12987016787981905764384),(1135,12544200349122673680409),(1136,4501442454832206544928),(1137,1544788004811014176),(1138,1031448024424554697),(1139,12987016787982039646225),(1140,810733705034899477),(1141,12618144951404268347417),(1142,14021056770475804819476),(1143,17181909221),(1144,4021673968383801278492),(1145,1148539963320819869),(1146,65289927305010855410024617),(1147,1080989268317151304),(1148,136902687924377),(1150,134153036538020),(1151,141304357847136),(1152,12987016787982039638033),(1154,1425580),(1155,4501491993328126410772),(1156,208914457788499),(1157,1144037465621373086),(1158,905320293735932037),(1160,208913383972924),(1161,1098981675319574661),(1162,16376045716),(1163,900799097895395409),(1164,140754603122926),(1165,34156176199688194714189870),(1167,12618144956902162473030),(1168,72543998803594135379001478),(1170,8117526762517597233299),(1171,7674638263315883761806),(1172,29319919505397767626555414),(1173,8117540287063193264261),(1174,117108659953811),(1175,16711868629),(1176,16711852185),(1177,118761551274137),(1178,140754200109209),(1179,999886538451083406),(1180,954875284611965065),(1181,572010482547023901),(1182,1711434936194211932),(1183,134705074340055),(1184,16711876789),(1185,16040575151),(1186,103367843513964111937658905),(1187,1143997876692525109),(1188,1531271707766267924),(1189,1531271707766267929),(1190,17181253789),(1191,1153058410180911319),(1192,14093884496544566927454),(1193,1531270608053313556),(1194,140754200305877),(1195,16711950549),(1196,118210990121095),(1197,136904298913973),(1198,1458335),(1199,118761685827731),(1200,140204511600855),(1201,14020683044826605387836),(1204,136904567431369),(1205,4685855845774556110868),(1206,4685864854623078293529),(1207,1482911),(1208,13356122247),(1209,547233879157993619320214716549),(1210,92919001415813),(1212,140204444623077),(1213,12986944728738600394821),(1214,140200551882933),(1215,140754602557597),(1216,9445746394417000456393),(1218,9445818456959042117839),(1219,9445746396066469306525),(1220,1711437684973281340),(1221,106394844035934000012558368),(1222,12987079838376689000521),(1223,1031427680908943508),(1224,9003096601389706879145),(1225,136351589531678),(1226,1720444883154165807),(1227,17114218662),(1228,123709958054101),(1229,12987016787981905420305),(1230,117661972086867),(1231,8855401035659521876039),(1232,118761685950662),(1233,9445818464106471563440),(1235,140753663074477),(1236,1720444882482872351),(1237,5030552625516973389041000359534712),(1238,1711434934314827805),(1239,1482927),(1240,2089126),(1241,2097327),(1242,2089141),(1243,3579082729299630088217),(1244,136904567349449),(1245,17114734761),(1246,1153061708312854694),(1247,5030334715728009633668558378934301),(1248,1360031),(1249,1085493417432424617),(1250,125355601207437),(1251,136901815607460),(1253,1458351),(1254,12818825246),(1255,314466089898014508338383159316),(1259,6494033123002691993736),(1260,3137817),(1261,1585320400853270560),(1263,208913383784507),(1264,9003002018100078477460),(1265,8892235975917911023752),(1266,7379508363184359145493),(1267,1148555360645005502),(1270,972894630655205523),(1271,1148548762098712766),(1272,8855247886883912065045),(1273,14295670941),(1274,9150670547930928717944),(1275,136904097587413),(1276,604183655912936430039030988932),(1278,948327659004252305221149712408),(1279,4685909894469454888992),(1280,4685909894467642720287),(1281,117108525703304),(1282,227057674731582),(1283,1585320401457291296),(1284,8412399899736201928725),(1285,959366236432547868),(1286,99516809453716),(1287,123709756735703),(1289,136903627546777),(1290,29319919527918515347783700),(1291,140204444418261),(1292,1031423831812767891),(1293,8449581680390569533588),(1294,38387896273767753061204000),(1295,314473646385412920766806851616),(1296,936845489248256133),(1297,11946811561),(1298,12987016787982040137801),(1299,4501491996077509025817),(1300,16712081624),(1301,8449599694788474675347),(1302,1153045214095073481),(1303,1720444884026662999),(1306,314466089897982970494594555924),(1307,29319919527919614859411478),(1308,118759403790489),(1310,16711950489),(1312,17181958320),(1313,17181409439),(1314,8302007728899733217417),(1315,1409171),(1316,13423149177),(1317,140204444647640),(1318,10268844169),(1319,4685909895567288737821),(1320,3579091735397427052573),(1322,69218567184781239748165789),(1323,81304430810679363213336642),(1325,15089778950056423038980),(1326,1085481869137510536),(1327,131957436039335),(1328,8302034751047589240989),(1329,7969961829224555274374),(1330,8264848494286016135264),(1331,125906699329705),(1332,12618036868861838041110),(1333,12987079838376688607257),(1334,118761685926095),(1335,1859774),(1336,118759403757715),(1337,7379458821943418486800),(1338,17114800357),(1339,810733705035423879),(1340,1121499673456427156),(1341,136905573867673),(1342,792726454291079303),(1343,12987016787982039588881),(1344,1564844),(1345,8449581677641454919816),(1346,138003609223383),(1347,1711434934717685820),(1348,8449622216635707891860),(1349,8154384221867863130260),(1351,125906229469320),(1352,8449581680389965119635),(1353,136905372737752),(1354,13422698563),(1355,194069976997948),(1356,132502493659271),(1357,12986944727638752878617),(1358,123708548259975),(1359,4685959436814605000736),(1360,8892344072204908527752),(1361,1360019),(1362,11544084639),(1363,118760745934983),(1364,10268770325),(1365,140754200207513),(1366,136905372541081),(1367,4685968444013859799072),(1369,104465417224349),(1370,16175079581),(1371,8449599695888791535749),(1373,118761685459079),(1374,136904567234713),(1375,999894786331893917),(1376,981897982155882520),(1377,1711434934784532525),(1378,5608467797629438206005),(1379,16107765881),(1380,113262449524879),(1381,12986944728737324982289),(1382,74961665921338909469606033),(1383,16108085391),(1384,12987079838376688615455),(1385,125354527105048),(1386,9150287705672744869909),(1387,72543998668459206308331653),(1389,92919001415815),(1390,12685058217),(1391,3579091736499086082068),(1392,8449599694789079015572),(1394,139653278580857),(1395,117111478493320),(1397,136905372737751),(1398,9150233644883486449689),(1399,9002857884217687482516),(1400,141303955308646),(1402,1148555360644874399),(1403,7969957320676856627334),(1404,604187283170069167737939755140),(1405,136905372737689),(1406,1062975419631083653),(1407,74961702832839809687953528),(1408,4685981954812272091156),(1409,109413353537668),(1410,12987016787981905371153),(1412,1153058400650199064),(1413,77380624486822979302736048),(1415,9371648620261259255829),(1416,15827743311141397766173),(1417,110511455936645),(1418,1117024664285020233),(1419,102265924141192),(1421,136352260620318),(1425,702645111599407137),(1426,136347495735369),(1427,136354743648329),(1429,936850986806395020),(1430,8117526762517462917253),(1432,74961259836229473207877752),(1433,1031444175731146949),(1434,900799097157197905),(1435,1098977826827509929),(1436,5829873742162616893465),(1437,5756068777312087449624),(1438,8449599694789079015577),(1439,8449568167941815607444),(1440,846773497506177165),(1441,8449568166842304348296),(1442,131951596871704),(1443,8043730788922128744582),(1444,139651399532665),(1446,900803496478826520),(1447,109961364316184),(1448,972891882211803271),(1449,123160135065756),(1450,1148541614467653830),(1451,17114800344),(1452,38387564191842029642883104),(1453,4685909895566684586013),(1454,9445881516150723313821),(1455,1121515068699770964),(1456,125354929758238),(1457,1117010365533306933),(1458,136347495833673),(1459,1013428127752904905),(1460,981899631423717575),(1461,13490004103),(1463,118207835963539),(1464,7895909108658213396501),(1465,16712081565),(1466,17114300592),(1467,17181843646),(1468,17181958385),(1469,105015374389413),(1470,140750106345637),(1471,8117540287063797563573),(1472,10268778629),(1474,74961259818215074698395768),(1475,9150544411403207360632),(1476,12987016787982040080457),(1477,15369412777),(1478,8449266384980709154841),(1479,86869539364894),(1480,109961766969374),(1481,140754200223945),(1482,140204444410057),(1483,210015244501039),(1484,3579091736499086163988),(1485,9150598491986426708088),(1487,1085491218744680601),(1488,17114800350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722615,get4 s2722615 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722615 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ea39cc40b0e71 0x1ed225cc4b90852 0x14523b2c7c5016e 0x874311890d0d56) (w 0x1d6c39c87570b86 0x1bc2355c4cf0e9a 0xd1a39cc6f3016e 0x15c459b851505b6)) (q (w 0x170c10e86230452 0xb6c42a43478816 0xbc1298ad30816 0x268c5cf839f068e) (w 0xd1e2e1803f043a 0x94c082c105005d 0xfc5cf83470eba 0xb1418a4347899e))) (q (q (w 0x22e400780110e9b 0x1d6e1ff8823141e 0xffc4af8a0f1171 0xd1c1cf875a8ecf) (w 0x185a1a3c6ab099e 0x1aae2e1894d0e9e 0x143c2a0860f0a59 0x2ad430b81c5042e)) (q (w 0x85e191839f0b86 0x1eb220bc40b082d 0x1d5a287c7bb016e 0x102c4c045418d56) (w 0x170c1a382170a82 0x2a040d84217899e 0x1a2c1148571166e 0x6c636785c30e7e)))) (q (q (q (w 0x133a1a3c2530d9d 0x1cfa0d8c2170362 0x45c06b863900a6 0xf0c41d86790236) (w 0x6c610b81b10936 0x2a04114876f166d 0x8743458add0566 0x133c2e186cf0e7e)) (q (w 0x29141f84541842e 0x100c55d86790236 0x1e4c05b87950a82 0x1cca0d8c2170362) (w 0x24141e1824b005a 0x1ebc39942178476 0xfc11d82170aae 0x21bc01f4217899e))) (q (q (w 0xbc09a8a488a83 0x2144377460f8f26 0x21a345c56d088e 0x29cc0328a5d01ce) (w 0x59c0b1817b1592 0x1c3436582630dde 0x564285823b10ce 0xddc1f5853f1092)) (q (w 0x1ffc3f9851709b2 0x202c40d865f145e 0x165c4ff86890d22 0x1194399856d0d16) (w 0x21bc13786510f2a 0x160c10e879b0562 0x1b9a0acc9bb0f4a 0x226044866d01fe))))) (q (q (q (q (w 0x128c0b083550872 0xf440ba811f0586 0x18e449986af0176 0x6fc013834b00f6) (w 0x14342ac855f03d6 0x1ebc4c8818f1386 0x1ccc39180f70ada 0x197c56d83390ca2)) (q (w 0x38c14285ff101a 0x1bbc34f86990d3a 0x1c342358a4f0b46 0x2a0414c829703a2) (w 0x1e942c181590512 0x183c39f821d1376 0x1dac26782170f26 0x9e0d887970f3a))) (q (q (w 0x278207bc9f3005d 0x24410241598ada 0x9c1a34091835a 0x6b610e82b0804f) (w 0xbc39f8b8b0e65 0x6b401f4027804e 0x2384464826f0512 0x2d820d6c1790b06)) (q (w 0x9ec2358b8b12de 0x167401784cf035a 0x225c18783f4835b 0x1c2c540813f077e) (w 0x218c141865d048a 0x1174114872f0dca 0x9c235815b12de 0xa0c2e4415b8b3a)))) (q (q (q (w 0x1be426f86f6840b 0x23240f888f0842f 0x5cc5008a1d1026 0x8145b042638b06) (w 0xbc10e8b8b042e 0x25bc017420584c6 0x8141318705042f 0xbc26781ad02b6)) (q (w 0x6b6533874082b7 0x8163d584df0f59 0x27cc14181ad13e6 0x282c2b88914835b) (w 0x15c54c4263888e 0x6b437882630dd2 0x133c0ad843f088e 0x1b1a0adc02f004e))) (q (q (w 0x6b6569802f1716 0x6be15e8835035d 0x213c1b9890b05d1 0x9344d78407035e) (w 0x65c33942638452 0xbfc1c6842c832f 0x26bc20381af04c6 0x6820d7c229049a)) (q (w 0x213c1f642639472 0x98c464845d027e 0x7d40cb81af087e 0x241431382890c32) (w 0x25bc45289af048a 0x160c2ce8229080e 0x7c40ea8254835f 0x204c470825d09e6)))))) (q (q (q (q (q (w 0x7562c188c9143a 0x10fc22385ef022d 0x1cbc452826303aa 0x167401781ad035e) (w 0xa0c264877484ab 0x111c2f786f11012 0x98e0178435087e 0x9ee2648acd10d5)) (q (w 0x14fc10183750a59 0xe8452e80ab03d2 0x38408981a10442 0x98c0ea827b01ca) (w 0x8a439782550826 0xbc0d681af0b3a 0x9c01784cf12de 0x1bc2013c1c90362))) (q (q (w 0x9a089c43f088e 0x1864429402782b6 0xbc0d88027048a 0x2b945c58752804f) (w 0x9e0178027136a 0xa3a0adc4430b9d 0x1b420d0c1c30c4a 0x65401f41ad8416)) (q (w 0x6be06583e0832b 0x1e4a0e1c81b145d 0x238c1f541d58e56 0x2cb4492832a83d3) (w 0x24ac219832a8407 0x88e2db8222848b 0x70a12ac17b16b5 0x6bc06586410a66)))) (q (q (q (w 0x70e2c184650756 0xba131c8bf0c9d 0x79c28a427b91aa 0xbc0778a0c851f) (w 0x10e42c2810e8587 0x1b4c51e87b685d3 0xce61c38684861f 0xd1e3f0897d0f7d)) (q (w 0xba1aac5890c7d 0x31c483437394f2 0x23145a340c78896 0xea21bac3950716) (w 0xc5418d834300a2 0x29c0ed8086871b 0x3c23c40878156 0x6d435d41db8022))) (q (q (w 0xf460078b46836b 0x1e521f6c51b1235 0x1e9a208c41107f6 0x10462088793080a) (w 0x83a216c39503b5 0x86c15d420f8b7e 0x136629781c888f3 0x146e2c3881d1311)) (q (w 0x1e62296c941005d 0x1e8426e85c111de 0x191c26cc79b09b2 0x10ce22a84328a67) (w 0x18a418f83bb06e9 0x4c22acc2db11ca 0x1c5a098c80b1036 0x29ac26e857d098e))))) (q (q (q (q (w 0x10fc49e86910cbe 0x1f22263c1c90b06 0x72429984c709ba 0x2c02263c1c910c2) (w 0x160c21f83ab0212 0x11ac4ae87148213 0x1f542be85570b0e 0x16260e485330f8e)) (q (w 0x220c443881f06a9 0x2c1437b87150d6a 0x203432f889f14d6 0x15542c486990d3a) (w 0x1ee424e857d005e 0x1eac3ea843f0212 0x19fc29984c70f8e 0x1b5a1aaca290392))) (q (q (w 0x28a43a3449d91f2 0x162626e86d8898f 0x131c2e4c4dd0f75 0x1fca263c1c90b12) (w 0x197c2638a2f0a6a 0x164c34486911036 0x7242c184ff087e 0xd561aa867f093a)) (q (w 0x1f2424ec4dd0f8d 0xd5443087aa898f 0x14cc33f81c9098e 0xeac21f83c486ab) (w 0xb7616e8af6878b 0xba0cdc1dd0335 0x2ccc1eb42838506 0x173e46585868b13)))) (q (q (q (w 0x182a2f7c5471439 0xba305c45907f2 0x3bc017460f9226 0xec621c83b081df) (w 0xba070c0e1005d 0x207444f422d845a 0x1a4c47646258b0e 0x17f40a246278c96)) (q (w 0xba32ec44b0c4e 0x90c017418b8316 0x906120802e8487 0xba140c281005d) (w 0x8f401740e981d2 0x3ce11980f2847b 0xba075c0eb005d 0x35401740d981b2))) (q (q (w 0x37606e802e81ab 0xba072c0e5005d 0x15ac01740f181e2 0x15c62b8802e8ad7) (w 0xba2b7c56f005d 0x8a401741918322 0xa1e11982868453 0xba115c22b005d)) (q (w 0x67401741938326 0x68e11981a2833b 0xba345c8fd005d 0x269c01746b5938e) (w 0x1ba64da802e8d8f 0xba382c9af005d 0x2864017473f9326 0x1d3e43d802e8e83))))))) (q (q (q (q (q (q (w 0xba060c0c1005d 0x1dd401747538fde 0x1d6e4c7802e8eaf 0xba3a2c745005d) (w 0x192401742bd857a 0x1bb6376802e8c93 0xba136c26d005d 0xc2c01746978d2e)) (q (w 0x4d609a802e8617 0xba3b4ca71005d 0x8cc07a47258e4a 0xb9e173802e81eb) (w 0xba0b2c23302c9 0x2024017476b95ba 0x1dd6547802e8edf 0x27c23bec23311d1))) (q (q (w 0x18b401747858466 0x1e7e577802e8c5b 0xba3d7c23313c9 0x284c01741f583ea) (w 0x1fbe5bf802e8f7f 0xba0cfc233033d 0x27b4017480992b6 0x207e432802e903b)) (q (w 0xba1d3c233074d 0x2e2c01746198c32 0x20d6490802e905b 0xba119c23314ed) (w 0x19cc017441b8836 0x121e243802e8ce7 0xba052c0a5005d 0x80401747038e06)))) (q (q (q (w 0x65e0cb802e8403 0xba04bc097005d 0x174401745458a8a 0xbe1a3802e8ba3) (w 0x4be10686cb025d 0x1cf21a3cb9f007d 0x210601f8105105a 0x212627684e90361)) (q (w 0x2e7c44c802d1501 0x1eea016c03f0b86 0x2d8c01687c109c6 0x21243dc85751082) (w 0x8d64d98234805b 0x1146228845903b5 0x46c06b86570e85 0x1edc016840f022e))) (q (q (w 0x195c18787c28caf 0x17543c6430f820e 0x27424a45d580a2 0xe2e1c5842c813b) (w 0x12ea128c2510a55 0xffc227898715fe 0x15b42c4442d945a 0x286a227c3f7076e)) (q (w 0xf439288350abe 0x162640e8315063e 0xf740c1c1830a49 0x1e340ce80f10066) (w 0x163c1a04033903a 0x10a41a1868c87bb 0x111c252889e8a4b 0x163e4958b30894b))))) (q (q (q (q (w 0x1af427f825b0ac9 0x19ec4fa83990fea 0x5e425287f9077a 0x9dc22e8377088e) (w 0x11dc550838a84b7 0x1b844478b848733 0x1bfc1cc87d104b6 0xd5c1ec87db0b1e)) (q (w 0xbfc1db85250616 0x96e1fc831b05f6 0xc541198023058d 0x156454483bb06ea) (w 0x8ce472862905b6 0x94c36c851b0dad 0xdd613b83050362 0x146c26786ab0ea1))) (q (q (w 0x9dc1ba87db0fca 0x1fbc24b8357060a 0x117406b83b705aa 0xdd620b83ff027e) (w 0x125c1ba89470ff1 0x15444b082d50fde 0xffc06b83b7109a 0x94c3604375882e)) (q (w 0x182c06b83750dfe 0xb543f78497082e 0x1b5a1bac3b707fe 0x1bb412986d909ba) (w 0xc140d8832b111e 0xffc1db888306ae 0xef626e87e48733 0xef426785a50ea1)))) (q (q (q (w 0x1e341ab87db060a 0xffc1db88830732 0xdd43b3439992ae 0x114c3b343758732) (w 0x2d9c0ed439986ea 0xdd4229844d076e 0x125e1db8b66882f 0x3c00582c70e99)) (q (w 0xe6420b839f092e 0xffc1ba844d08a6 0xe6613b89ac86eb 0x1f0220bc7390dfd) (w 0x20e2100c7430402 0xeac4228309060e 0x45c36c4309887e 0xc2405e83e3083e))) (q (q (w 0xf0c05b810d08ce 0x2dc3e484e7060a 0x25ec1e2430989ce 0x193c40588430cb2) (w 0x1f9421f83ab0ff6 0x2d943fa444d88ce 0x11343e88ab5092f 0x1bfc1d589be894b)) (q (w 0x1d543fc4559894a 0x258c2ac845d08e6 0x1a0c13b888b0d22 0xeac25286ff0896) (w 0x125a252c44d0fa2 0x11343e884a5020a 0x1d444168b26889b 0xc26184844c894b)))))) (q (q (q (q (q (w 0x2caa226c17115a1 0x1a34038839d00fe 0x46c536809b11ea 0x7141df8403141e) (w 0x1e341188207038e 0x3340b88a3480ff 0x1cb408a439d88d6 0x1566364878c877f)) (q (w 0x1af45658a050cb1 0x1bfc396811500ca 0x92c1448559073a 0x55c03f87d108d6) (w 0x8c443687f9060a 0x1e444eb40658f1a 0x2c5a03fc1c70d7a 0x218c0d5846d045e))) (q (q (w 0x196032800d0ea2 0x1d421cec7cd0ea1 0x1a122acc9050476 0xa6c15c85b90e6a) (w 0x5c40ec893b0ff2 0x2dd419c87908acb 0xce449d87f88673 0x5c42ac81c70aca)) (q (w 0x100c3e8839d0dfe 0xc243e180650cf2 0xc26015808480cb 0x1eda19cc19309a1) (w 0xb61e1843f005a 0x1eea1cec49b061d 0x2aa42a4455989ca 0x8a443187028acb)))) (q (q (q (w 0x163e2b5876b0e9e 0x1e540a084e50f81 0x5063e187bb14f6 0x1bca2acc5590f29) (w 0x137452787c116e6 0x92c3e2872f0512 0xe743db87bb10da 0x1ee42ab895d0b1e)) (q (w 0x5060a087c30ace 0x1d0a1cec17b0d09 0x186412541418282 0x16e45bc45678452) (w 0x16960718b3e8b1f 0xf42305c3450a25 0x133418d834506c6 0x157c20982db0ada))) (q (q (w 0x13dc1c188a30772 0x18f41c1875886c7 0x13de1b1856d0826 0xc7c18a8055058d) (w 0xc6c17f82c08c53 0xfc16d841300aa 0x154198845a80ab 0x13dc3148343073e)) (q (w 0xd8c2d28b3d0c7a 0xb6c2b683830826 0xfc4e1810a80ab 0x64c01f410b85b6) (w 0xeec1dc83d08583 0x9b6136803e85ff 0xd8e01f86c50ee9 0x1ca21c1c21d007d))))) (q (q (q (q (w 0xee6515878d0d8a 0x23442198b510f19 0xe2c20582db0ada 0xf4608587d111ca) (w 0xd8e02a80f306c5 0xeec1b180070ec1 0x15b41eb83d90726 0xe2c1ba840b05b6)) (q (w 0x1c6c08587d111ca 0x1bfc0bb86bd02de 0xd8e02a86e107a2 0x86c50d83a70305) (w 0x28840198029014e 0xb6c2b6800700ba 0x42c472838b0816 0x1f441b18b9b012a))) (q (q (w 0x5bc38d81770d7a 0x15437083d10dfe 0x18fc49b8a908053 0x254014808700a2) (w 0xd8c2298b9b08f6 0x5bc0bb871b0d7a 0x23941c583d10dfe 0x1b8408587d10816)) (q (w 0x36c548402980aa 0xdac2ea83168067 0xe3c04a89ab0c36 0x91403e82fe80bb) (w 0xcc02e845107ae 0x42c3fa82db0ada 0x5cc38d817d0d7a 0x1b8401481790dfe)))) (q (q (q (w 0x4b4151403380aa 0x1f402881db00fe 0x5f435e810b011e 0x5e437f81730e36) (w 0x17602a86e10052 0x1f631f86eb0405 0x1741c782fd1685 0x42c3fa807d00a2)) (q (w 0x5cc38d817d0d7a 0x1b8401481790dfe 0x28c5a1405180aa 0x9fc095836b0296) (w 0x2544d587810c36 0x14422883d3071e 0x1c6c0be86bd0216 0xa40bc86ff02e6))) (q (q (w 0xce01980550dc2 0x2ac30d836b1685 0x28ac2288095071e 0x42c0bc86ff0066) (w 0x5cc38d817d0d7a 0x14602a86e10052 0xa4c0b485c5056d 0x4bc05489270292)) (q (w 0x11441c7809500a2 0xcc06d81291456 0x5e435e871b0dfe 0xa424d817d02e6) (w 0xa602a86e10216 0x44431682370c11 0x119c07e86630bee 0x1b430887c31336)))))))) (q (q (q (q (q (q (q (w 0x1b84004800d01b6 0x1af4022802900aa 0x1f4408587f5086a 0x8dc120403388aa) (w 0x119c2b0860904de 0x17dc088861f01fa 0x1f0c07e8a9b0cc6 0x1b8416d856d0c22)) (q (w 0x42c21a802900aa 0x1b12028c4550fa2 0xcc028805d81da 0x172019c323008a) (w 0x14604e80331456 0x205c26a83091159 0xcc51580510d52 0xc8c04e82db0ada))) (q (q (w 0x1b12019c71b065a 0x1d42028c00d000e 0x24b43c6406d80c6 0xce019805100da) (w 0x55402b819f0505 0x133401283530f1a 0x2b8435482ff115a 0x114451582db0ada)) (q (w 0x28ac02e810b0066 0xce085803308a2 0xa6c14c88210ff1 0x187c13b8a6f0512) (w 0x1624119843508a6 0x23941ba838b0f86 0x15408582db0ada 0xc52028c0330dfe)))) (q (q (q (w 0x7bc03483030752 0xe3202bc00d007e 0x8c02b878d007a 0xf5c22d8b530852) (w 0xb6c2b6855f1436 0x187c02880330216 0x14608582db0ada 0x134411d818f1209)) (q (w 0xeec1eb803f069e 0xfa02bc2db0ada 0x15c362805d80c6 0x29bc456405180a2) (w 0x15e4e082990366 0x119c08885f514fd 0x125402b871b01fa 0x15437080c5007e))) (q (q (w 0xcc37f80450052 0x102c3e883f90f86 0xce08587f500a2 0xcc06e87410ea1) (w 0x2c0a019c05d0d8a 0x14600680070452 0xc2c35483bb1069 0x42c16d80510e4a)) (q (w 0xce41a288ba80a3 0xc643a8810b05b6 0x146028803305b6 0x1d4419c834f1175) (w 0xcc08582db00a2 0x119428c8aae80a3 0x23941c5831e80af 0x42c16d87d10816))))) (q (q (q (q (w 0x96c0f740638066 0xcc16d83f9063e 0x27bc511852a80d3 0xd0c292861f0ac2) (w 0x10c4d8406d8536 0x1a40368b430606 0x15b409e8b53007e 0x126c019810b05b6)) (q (w 0xa6c537404380c6 0x42c16d856d0c3e 0x10c37f845900d3 0xfe417d831a8087) (w 0xb6c3f280570f86 0x18c01980290fea 0x114402187f9086a 0x11740f7406d8216))) (q (q (w 0x1f9402b85870f86 0x1bfc44f86891036 0x10d402187f900da 0x144014810b0fea) (w 0x86c01f404380c6 0xd141818b4280db 0x1f608588bb0646 0x15b414c88710862)) (q (w 0x10c1ab803305b6 0x24244db407f8ea2 0x12a043c4430a02 0x18dc08889010bc6) (w 0x202c22185f70cb2 0x2fc38f8a370caa 0x119c00080030766 0x21a001c0fd0332)))) (q (q (q (w 0x12e2338337101e 0x1fe435e857300d1 0x201c2c3804705d6 0x17dc405881b0222) (w 0xcc01486630cb2 0x3f43f2810b0fea 0x1fc38d84670dc2 0x10c1ab87c300c6)) (q (w 0x86c1dc406980aa 0x24042e986bd0dfe 0x42c3fa801500d2 0x18c03f871b08ce) (w 0xfc02183570f86 0x18fa034c0550dc2 0x1f437f8afd1456 0x17340f48035088e))) (q (q (w 0xfc23380330162 0x12c31b83050006 0xdec3f6878b00a2 0x1c6c07e81990fca) (w 0x18c08587f500fe 0xd5c3e180550dc2 0x1a2001c0290086 0x15437080030192)) (q (w 0x11942fd400380a2 0xa2a014c81b1016 0x1004507403388d6 0x10e104803e806b) (w 0x1463d18a690f85 0x1b42031c4770d19 0x8f2034c4c30efa 0x7c01f407d8322)))))) (q (q (q (q (q (w 0x1fe0c8803e803f 0xeac21f84671089 0x2560c7803e810f 0x26a204ecad30dc1) (w 0x1b6436986d513fa 0x15a42bb857b12ae 0xa6c3718289013a 0x28e36b82990d86)) (q (w 0x20a4053c4e50dbd 0x2ae2ba85bf0db2 0x27205fc3c3013a 0x28e05180bf1142) (w 0x1b8447780ab0cfd 0x1b82055c3c3168a 0x2ac2ec810b169a 0x1a82051c0a30db2))) (q (q (w 0x5d436581eb00f6 0xfc46486c1031e 0x160c43f850d149e 0x2ae368843f08d6) (w 0x1b0c0518619168a 0x2a0414d86e30532 0x2fe14482970522 0x3763688b890d9d)) (q (w 0x30c06782f50c55 0x1b4c1f0891f078a 0x140406e83051372 0x2034458865f0b26) (w 0x1a6434d869d1086 0x2fc37086d910f2 0x11ac21f80ab0dbe 0x2a0414882970512)))) (q (q (q (w 0x1b8c2c182990d86 0x130405186d10536 0x283c56040ab8c32 0x208c268834d017f) (w 0xffc3c1818f03d6 0x208c28880be81bb 0x1b04365803f01ba 0xfa05fc3ff0e92)) (q (w 0x4fc427867d08c6 0x2fe1ff80bf08ba 0x1d7405f852f0361 0x1b4418289690dc2) (w 0x2ad41cc86c0817f 0x160c2d08699101a 0x37428b853c81bb 0x18642e1887f0a1a))) (q (q (w 0xa44540829b0dc6 0x1b5405186d10512 0x13bc36f40dd8156 0x1b5405f86cf01ba) (w 0x1b8c05186190156 0xa5c1488a810536 0x29c36c40dd8512 0x37437085d9014f)) (q (w 0x2ac36a80bf0d9e 0xa4414b82890c32 0x28c14d86e31502 0x11cc17783c68157) (w 0x1df436c8aeb0da6 0x964360844b05a2 0x137436f81c9156a 0x2fe36b86d10db2))))) (q (q (q (q (w 0x221429784ed0361 0x2fe36b80bf0dc2 0x160c49e8a050d11 0x5c444986c081bb) (w 0x1b7c23585bf1192 0x11ac21f80dd013a 0x2ac36b80bf0daa 0x1b0c2c180a30da2)) (q (w 0xa2414d82990dc6 0x28e2c28a86813b 0x12a2055c17b11ad 0x3761c480bf82f6) (w 0x2660b3809902c5 0x582096c5ef1429 0x168a045c4750116 0x4d401f412f82be))) (q (q (w 0x5042748200827b 0xfa0a4c5670f72 0x25d401f415f837e 0x139c33a416381ca) (w 0x1da4404878d02cf 0xc7401f41698806 0x18fc2e181690c72 0x1f1a0b4c4030ed2)) (q (w 0x60e276803f0e82 0x20f20c7c2830479 0x1a0406a87690306 0x60e0a4816302d2) (w 0x1da20cfc18b007d 0x1a040c187d10812 0x58e0a4816302d2 0x46c0b4c053007d)))) (q (q (q (w 0x76e2048aba8307 0x9020f7c4e70f91 0x1e5a100c5530ac2 0x76c3e8895903de) (w 0x60a0edc14902c6 0x5240b181db0806 0x63e070818e82c7 0x5aa0cbc281032d)) (q (w 0x136047804d055e 0x19ca047c9170369 0x21a443e419d833a 0x1ac44687750322) (w 0x1cca0c8c545080e 0x64410e81bf0326 0x126c01f81350292 0x64439941b582c6))) (q (q (w 0x3543a0849b026a 0x7be0b3863883b7 0x14c09a819103b6 0x52401f81b500be) (w 0x1bba02fc1630936 0x2b1a0dac7930882 0x17e0a4805f090e 0x76e3cc84dd0f35)) (q (w 0x76c3df84eb0fb5 0x80e0a4805f090e 0x82633c80530c7d 0x1fd4204811b0ed2) (w 0x20b402f81490406 0x86e25287a28407 0x6fa0c8c19104b2 0x6fe34b819308da))))))) (q (q (q (q (q (q (w 0x17c0a481910405 0x17e0b1849b026a 0x1d8a026c04d0ea5 0x52615d82b50456) (w 0xfa0b1c18f0ede 0x13435e405f80be 0x11740b8817b0e36 0xe1424d8b890952)) (q (w 0xfa026c6ff0fea 0x124c0b5418f8eb6 0xa0c02f83e307ba 0x27fa049c3410126) (w 0x1fe4137805f02f6 0x5ae14186ff088e 0x1af40498377021d 0xa4c2c1844702d6))) (q (q (w 0x9bc14182810dfe 0x1fe402f84650936 0x2b3440f878c8127 0xf8442f41038206) (w 0x1a644218103017a 0x160c0cb82890b46 0x126c11088d90562 0x171402f846507c6)) (q (w 0x24c3fc849b0ea6 0xf8c09a84c88127 0x902081c03f00be 0xb9a09ac5510aba) (w 0x1c5a0b5c14b0856 0x2d620c8c6b71336 0x1ecc3ed846502e2 0x1fd438d86ff0ff2)))) (q (q (q (w 0xdcc0fa856f0fa2 0x1ba402f82290e9e 0x2120c7c18f0e7a 0xac4e2835108f2) (w 0x1d140e386490296 0xae11e816316fa 0x1e0c31f88a714f9 0x25c2b5807d0f3e)) (q (w 0x5aa0b1c3730456 0x19220b5c23d138a 0x2be4193813b1516 0x67408b841d082a) (w 0x25c115816302d6 0x8042e2856b06e6 0x25e0c7802b0dd2 0x58e0c58229040d))) (q (q (w 0x8a43b7416b847a 0x45c01584af0eae 0x26a015c09702d6 0x12c40548137065a) (w 0x18fc5be80710176 0x940e381d70076 0x4541038705049a 0x1d3c2aa856f138a)) (q (w 0x8f408b84190452 0x8f40b1802b012e 0x1e0c11681328057 0x2b6c14988d90c7e) (w 0x8f409a818b00fa 0x107a015c03f0056 0x45c02f83e3027a 0xdcc2df81488077))))) (q (q (q (q (w 0xee015823d0076 0xac01d8aad0205 0xf52015c02b020a 0xc3ed403b8ad6) (w 0x1f63b5803e80e3 0x8a401589cb0681 0x41454e8ac68057 0xac02f80b7057a)) (q (w 0x28f408287f4812f 0x2a7410d409b812e 0x35404d832b012e 0x25e20d802b01ca) (w 0x1c6a04dc41d154d 0x5ec0b886bd0126 0x217c37487f903ee 0x17c01387d10dfe))) (q (q (w 0xa7401580e1017a 0x40e18280970127 0xec20e83550fb9 0x3a427184dd0fb6) (w 0xfc2e883050056 0x139c42f403b8206 0x40e015803b10ba 0x40a099c289116d)) (q (w 0x40e01580e90416 0x210c357865b01b9 0x1e5c0da8953005e 0x2f427282e50f4a) (w 0x41c01580e901c2 0x17c01d81030756 0x13943cb4135812e 0x4d409ecb01026f)))) (q (q (q (w 0xec081802b017a 0x1e9209ac09700be 0x16dc09e814989ca 0x25c01580bd026a) (w 0x4d602f81030076 0xa4a09ec1130c29 0x1c4c052c0a50d8e 0x190440587fb08e6)) (q (w 0x4f437a87cf1292 0xac07480e1017a 0xbbc04b81030756 0x58e02f8135053a) (w 0x25c19a827d0fa5 0x1fda0b5c1350ad6 0x119c374871d014a 0xf84320880b0ff6))) (q (q (w 0xac05e816302d6 0xa7402f81030756 0x4f43fb40a5826a 0x2942df85b70f9e) (w 0x2f409a829d05de 0x25c01580e901c2 0x1fe2052c05f0206 0x64c44641359692)) (q (w 0x2b1c3998a4900a6 0x35407287a30c72 0x4f6052803b0056 0x1343ed821d037d) (w 0x139c270803f0f1a 0x29401d80d501ca 0x4f41f088430cb6 0x38408180e90226)))))) (q (q (q (q (q (w 0xee02f802b017a 0x4f401d84e70fa1 0x1f5201dc097014a 0x14c01d888d0326) (w 0x13b40b3803f158e 0xac06a80e5060a 0x2b1c2e887d4809b 0xec08c84e9007e)) (q (w 0x14e026805f016e 0x134029852f0125 0xec3f2805f016e 0x13401d87ac809b) (w 0x19d2026c02b01d2 0x13407280d50136 0x1c5a029c03b0056 0x196c225844d042e))) (q (q (w 0x1eb405e89491086 0xac07086f901d2 0xec04b87c900be 0x2cd405f86b68127) (w 0x24c57887e7005e 0x210c32d80970f92 0x1be422580531292 0x3a401d804d0f5a)) (q (w 0x17c01580bd01c2 0x117457a87168057 0x165c5c480870b02 0x163c3f1402f870a) (w 0x196c2258277005e 0x254c44586911086 0xbe01580cd0756 0xbe0178a3d0f91)))) (q (q (q (w 0xbc37c829f007d 0x16dc0838b090b6e 0x14cc49a8796805f 0x176c1e4403b8b6e) (w 0xa7c3d786ef11ee 0x16dc01588ef126a 0x10fc01f829d0a5e 0xdf201dc3ab0076)) (q (w 0x91a026c5b703f2 0x2dcc37b40538a5e 0x11745d0405f8fb2 0x29d402f843d010f) (w 0x21e04387fa80bf 0x3344a986411016 0x10fc029805f0127 0xec01783ab0056))) (q (q (w 0xeac049802a80a7 0x88a017c03b005e 0x16dc37a8b73129a 0xbe029802f147a) (w 0xee51e874b0de9 0x1bf421e85d90ded 0x1bbc38084e508ca 0xbc3a580538df2)) (q (w 0xee49a803b087e 0x2f402fc41d022d 0x1bf421f8b0100a6 0x16fc2e086f50e02) (w 0xf12029c02f0076 0x210c406862f05a6 0xbd434c83810172 0x139445a89510b9e))))) (q (q (q (q (w 0x11942c1843f0756 0x1e6a049cb01019e 0x1202fc38500be 0x206c1f385a3006e) (w 0x17c3f986591016 0x24c3ef826b03f6 0x2c0405e80c3019e 0x41c0bf858308ca)) (q (w 0xaaa002c43f0756 0x145788149083a 0x14c017803b0056 0x265419f845e800b) (w 0x1a742cb8ac3131a 0x233440687270cb2 0x231c21e864f1016 0x1fa4177858308ca))) (q (q (w 0x1414e87f70fc6 0xac083817f087e 0xec2df802f0756 0x1f3c27287c8800b) (w 0x17e2e085bf00a7 0x20ac3cb8355007d 0x170400287d300be 0x1601783c30076)) (q (w 0x33413b83ab12d5 0x17e01580050077 0x1f4c3f384e50a65 0x1fda02fc02f00be) (w 0x17c01d87d315f6 0xee002802b005e 0x176402fc4e10fb9 0x227c3f3829d0fee)))) (q (q (q (w 0x234c017888b0d22 0xec1d5802b000a 0x1f7455e81488127 0x1f9c049859b09fe) (w 0x234c4458691113e 0x1413b844b0076 0x1601783ab0056 0x1d1a017c5830731)) (q (w 0x140a0829d0a5e 0x19e4195403b8aea 0x102401d8abb0ce2 0xa742ba80050282) (w 0x5042048a288077 0x1f4a049c575000a 0x1cea04bc5c10b6e 0x82204dc4570736))) (q (q (w 0xfc204811b0ce2 0xc142ba80050282 0x1610580930076 0xee13b84470b35) (w 0xfa002c9310009 0x227401f40938376 0x111c0bc88c2814b 0x139427787e48173)) (q (w 0x35605b86d0817f 0x452070c863007d 0x8a407040e5949a 0x3a60d5803e81c3) (w 0x2dda081c39f0715 0x13c433541198b86 0x58e2798634827b 0x25ca0b5c4f10cd9))))))))) (q (q (q (q (q (q (q (q (w 0x14741f6418b80f2 0x12e0b9804a831f 0xe6434883ab1621 0x84401f41938b06) (w 0x676109803e832f 0xfa0c6c18d007d 0x16c01f406b80d6 0x13e027803e80b7)) (q (w 0xfa0d3c1a7007d 0x6cc01f41a98352 0x6ce0dc803e8357 0x134a01fc1bd007d) (w 0x19f20dac56f0582 0x17643c641b9971a 0x101c0f741bb8c7e 0x6e60dd81b907e2))) (q (q (w 0x101c0ddc06b0635 0xcac1298026837b 0x75e33289e2837f 0x18e40de81bf0cf9) (w 0x134a0dec2c7058a 0x2a0455941f58ada 0xe7400981a703ef 0xddc3408687012a)) (q (w 0xca40eb815f007e 0x18e40da806b0632 0xb1426f84e70c66 0x18ec31f82c70596) (w 0x7bc209831a836b 0x75e16282c70356 0x1e340a384151525 0xb24162863f03ae)))) (q (q (q (w 0x6ea0a3c331064a 0xa6c2d941bb8826 0xae4130828683af 0x7be27c85c30576) (w 0x2ae13b84470155 0x235c0ba8aa50e15 0x52c132813a83f3 0x7e413788d90562)) (q (w 0x4c07183df086a 0x7bc34083870156 0xfc5268687010a 0x142c16483310706) (w 0x13340a3809509fa 0x42c2b681f50c72 0x4e16582c50c7e 0xb1c0dd84ed0c71))) (q (q (w 0xac16280130c66 0x6e427686328027 0x6d433a4085837a 0x4e31f80130706) (w 0x4e00980050f19 0x13840e440ab958a 0x19d40dc86330656 0x1b2a09dc0ab0f1a)) (q (w 0x93c1588147834e 0x18ca0dac2990297 0x72431f85d909c2 0x6e63c686750656) (w 0x59c0df40ab8156 0x59e009867d0372 0x59a0ddc2990231 0x182a0decb811546))))) (q (q (q (q (w 0x3a40b341bf8a76 0x20cc2a683cc83df 0x5e00c801b002e 0x2b5a00cc0050db1) (w 0xb7200dc19505be 0x14220fac0070826 0x7e63d187c305de 0xd7a031c47d00c5)) (q (w 0x962b680250046 0xe605680390151 0x59a100cb810bd9 0x59a101c11b02d2) (w 0x80410142098462 0x1ec0fb420389f6 0x1b40db80ad034e 0x82e06b8166836f))) (q (q (w 0x26c2108c21f02bd 0x298c4d0421381d2 0x87613b851a8437 0xfa10dc3b70435) (w 0x87e127824d16f6 0x222c34883990055 0x9b2111c5831292 0x1ea411180bd019a)) (q (w 0x214c273879700aa 0x292111c0050fa2 0x454532822d81d2 0x1f3c03582230dea) (w 0x1f4427384e30f2e 0x1522111c7c9000a 0x8ce13b80cd0896 0x8ca11dc23110d9)))) (q (q (q (w 0x25fc0af86f5030a 0x23fc02a83830f52 0x1f4427188530f9e 0xac11187d3000a) (w 0x139c3cb806b0f92 0x15600287d10f92 0x2dac049c21f0125 0x16c108422381d2)) (q (w 0x8ce0cf8a808423 0x26f2116cb6b0459 0x59a122c529034e 0x2e008800f0016) (w 0x3e11880f30691 0x80a008c5910015 0xdbc00840f3881e 0x1a2a008c3f7130a))) (q (q (w 0xe0c03e82b30466 0x261c04d800a8407 0xd3c005409b930a 0xffc51684b90976) (w 0x16bc2ae82508467 0x96e23f829b12c2 0x9860b48b810155 0x7760ee81e302bd)) (q (w 0x78e10f818d03dd 0x1eda10fc23104c1 0x20c0f5426580aa 0x4ec13083328107) (w 0x9b62c78ac68277 0xa6c0eb82450d95 0x1e4c27387ac83af 0x9f62738796848b)))))) (q (q (q (q (q (w 0x9fe0cb80431209 0x93c58980d303dd 0x7be03582a9022a 0x166a140c23707c1) (w 0xcbc05186370a02 0x203448887068147 0xac2145c43f1086 0x51c01f429180da)) (q (w 0xfe03686650522 0x96a0a3c2531689 0x96e2dd8b5505f6 0x6540af8197003d) (w 0x8ec10986750527 0x138c39e814700d6 0x9b61368305099e 0xa5e036866502bd))) (q (q (w 0x2aa136c26d0dd1 0x1ac11d82130526 0xa762dc8a408527 0xe92136c58f04d9) (w 0x2b41b481eb068a 0x99436a429f80f6 0xaa61cd800a8547 0xeac1c48aa91089)) (q (w 0x250c35642ab88ce 0x1cda153c1c5054e 0xa9c12585b106da 0xac36b42a78aba) (w 0xaee13889de856f 0x13e027805b0c7d 0x57a153c2a70495 0xb0602e82bd832a)))) (q (q (q (w 0xc040b6800d0271 0x94c569400d8082 0x4e60768ab68083 0x3fe0e0816b01fd) (w 0x71c1fa82670019 0x149c27a858b0fd6 0x362dc829b0b5e 0x1942009c0e70025)) (q (w 0x2aa073c3fd0306 0x1ac18840ab90ee 0x70614c854082db 0x6d206fc0df0109) (w 0x34c04242678706 0x1665268059022a 0x150412582310275 0x3a402c86b6810b))) (q (q (w 0x37e06980de80b3 0x4ee04e827f0561 0x2d2213fc09502bd 0x3a406f42c584da) (w 0x22da049c093022a 0xa2414c8b9108d6 0xb145a7843f010a 0x16427386ae81bf)) (q (w 0x6f414c8b9102ea 0x24c0428169149a 0x1661298b4f01be 0x6144ae821f02bd) (w 0x24ec13b85491722 0xe0c1f98441019a 0x1641628b4f158e 0x4ac04c405984a6))))) (q (q (q (q (w 0x24e0ca84d0810b 0x1b9a02cc0590489 0x68204cc6b90b3e 0x18c437340df83e2) (w 0x1f720b4c46b0066 0x139426e87a506ae 0x139436741a18fce 0x137403887a2837b)) (q (w 0x1b62038c7e5017e 0xaa210fc6f901c6 0x2a142d44035806a 0x16d423f84b3102a) (w 0xe4401a42458802 0x16d423f82450966 0x10bc0a940358802 0x1bc01180210012))) (q (q (w 0xa141b380e902be 0x141c103824d038e 0x10d4089820f0013 0x15e42ab83830b3a) (w 0xe0c00440218b7e 0x1ea422586f5041e 0x16fc2bc85570042 0x10d451483fb080a)) (q (w 0x1cac0e440098b3a 0x1f22010c5d90a5e 0x1764011c7c709c2 0x8421f852f0392) (w 0x1ec2004c00913ee 0xa6411a4021887e 0x54e21f87ac80df 0x10420e3c43f0da1)))) (q (q (q (w 0x1eaa107c3e309ca 0x83c33f823589ba 0x83e0108153087e 0xa94122c197157d) (w 0x2d40aa424d836a 0xa7c03d804f02a2 0x1b41488a81012a 0x1f244dc813680f7)) (q (w 0x1f3c3e4849d0f9e 0x26004892f041e 0x16aa05ac43f0f69 0x92c127855d14be) (w 0x28a40d087f682a3 0x2d720aac3fb0302 0x16dc08983830bb2 0x12340a84181816a))) (q (q (w 0x60414d80b5054e 0x10d40aa80b50b6e 0x23bc01141518012 0x54404b8b930f2e) (w 0x12643f240098012 0x1af423581730712 0x1bfc03785070e36 0x17143fa8583088e)) (q (w 0x167400487d10dc2 0x11ac0da871a812f 0x147a0a8c4470dfe 0x12da0aac379106e) (w 0x1e6596807900b6 0xf6074803d0149 0xb844488b690a7d 0x9a40d384cb01a2))))))) (q (q (q (q (q (q (w 0x8c45518b6f02b2 0xedc01e81b901b6 0xf609c856d0706 0x15040d980951501) (w 0xd9429f418181d2 0x9a434684cb06e2 0x8c45b780d102b2 0x242c0c081b901b6)) (q (w 0xc09c803d07ea 0xe0c0da83b70ada 0x1f6c59287a2807b 0x24ac116816681a3) (w 0x136a068c0d107f2 0x138411282f70d72 0x18dc1da861d0a9e 0x58437d835d0c0a))) (q (q (w 0x3ec2ff86690cbe 0x1a7c34c869b0d3a 0x1f9425e87ff025e 0x69408f81d10512) (w 0x2a8c5b782070496 0x34405780db0462 0x1c6c0b9803d0fb6 0x1e2c3f683e3036a)) (q (w 0x1f442c1859d0f66 0x10d41c181510706 0x111c37f84390886 0x24aa01ec7d1087e) (w 0xf404b40af87f2 0x1e8a01ec0090dc2 0x1bfc09c80af162a 0x1f4421f87b3088e)))) (q (q (q (w 0x2aa04bc4350012 0x25c057c2130536 0x25e004803d0ff2 0x25c068c5b903ad) (w 0x1fe43e884470dfe 0x1eca004c009007a 0x2437f844b1332 0x11dc23e844e807b)) (q (w 0x65402d81b6812f 0x13440cb81be80b7 0x59c0ca82df0582 0xffc42784b5027e) (w 0x6ac52a40db8f46 0x2a8c54082ad055e 0xc7c02e86c50156 0xf207dc2d716a2))) (q (q (w 0x112c3d98435012e 0x1f6a04bc0090dfe 0x1fd404b812f877a 0x10d424b80da812f) (w 0x3ea06dc7f5025e 0x1e8c1ff842d072a 0x4bc06d8063092e 0x25e3fa8009012e)) (q (w 0x25c0048ab50079 0x1c0078970807b 0x1e031821b1342 0x112c3d983f7007a) (w 0x2ad418280090dfe 0x216a007c009012e 0xf62e1843507fe 0x25c01e800f0f45))))) (q (q (q (q (w 0x100449f400f8012 0x1eac10e86f0807b 0x25e3da87ad0f62 0x1bf437b84eb0ddd) (w 0x2a0204bc0970896 0x25a06dc6dd032e 0x2e4c01e845d0e96 0x17044aa894f11de)) (q (w 0x10d4004800f006a 0x2400784011526 0x3e032871a8013 0x38c01ac1170011) (w 0x111c3d986ff0e12 0x41c1f187d1087e 0x804105403d8012 0x1cb204bc4030306))) (q (q (w 0x1ecc22586ff0306 0xf42018035012e 0x170c04d40358012 0x1401a403d8806) (w 0x1740af40098012 0x1fd403887b2806b 0x1dc2138a56812f 0xe240e9801d0286)) (q (w 0x29442a485fd0702 0x25c31386850cba 0x1e2c3f6800904ee 0x3143e881790fea) (w 0x7f204bc6e10dfe 0x26e0da81970086 0x287a07dc5811279 0x1fd209cc58308d6)))) (q (q (q (w 0x2fc3d1415180e2 0x1fe414d82a6817f 0x1c6c0b987e50272 0x24a0acc0090fea) (w 0x24f42c987db09fa 0xb6432d8547101a 0x117433d8a07142a 0x1fe405780bf02b2)) (q (w 0x5443d980cb0272 0x5cc3fa80090fca 0x1b8404b809b0e36 0x17940a240938fa2) (w 0x17f41bf83870bd6 0x1a4c461846108d2 0x9dc44f858316b6 0x1fe4247800c812f))) (q (q (w 0x1fb400487a3012e 0x6340e880350f16 0x69c0dc81cf002a 0x93c2b18231045e) (w 0xe0c0e0829912ba 0xd614e87f8801b 0xe0c006871b1276 0x1bfc06287d102f2)) (q (w 0x7aa057c0930dc2 0x24140b38081031a 0x93c12581a70462 0x13f409980818a82) (w 0x160c500881104de 0x1c6c0b9838308d6 0x1fe435e83870136 0xa4205fc7a301a2)))))) (q (q (q (q (q (w 0x26c38d846b0266 0x14fa099c0d10ff2 0x26428b842513ea 0x14143f2851f143a) (w 0xe0c3c587ed0fb6 0x13f4500827504e2 0x11ac00485831026 0x273c144808082b3)) (q (w 0x2fc0ac810b0f66 0x29ac32c881b0706 0x160c40984fd0266 0x1fe4500826f08d6) (w 0x26c38d817301a2 0x2450082370012 0x1fe404d871b02e6 0x1b8404980af01a2))) (q (q (w 0xb3c0b540818fa2 0xf241e78593075a 0x1e8a049c843101a 0x12043af40af892e) (w 0x208c507800a817f 0x66c289400b87fe 0xb7c0ca82c109a2 0x2984427813f0372)) (q (w 0x6ac041413387fe 0x202041ca8109fa 0x17400d413f84b6 0x6c11181668037) (w 0x50c08f8b6f025e 0xbc0b786930bfa 0x2437f80f504ee 0xdd43d980cb0fea)))) (q (q (q (w 0x1c6c09f87f90dc2 0x6e04083ff017e 0x2a8c15782ad0105 0x203436280ab0b26) (w 0xc7c5a8869900ba 0x18c256895105ae 0x4bc09987e508ba 0x1fe42c1801b085a)) (q (w 0xffc3fa8009027e 0xfba00dc081015e 0x2ad41db83f7000e 0x7ca003c0810036) (w 0xa340f6808d0a46 0x172c2e385eb034a 0x62416786010366 0xf3c0c2801d03a6))) (q (q (w 0x1c3d987790a92 0x51409181250242 0x6ec38d816f0286 0x1a3c2fe881b0c8a) (w 0x242cb86930d12 0x1e8c1c1878b0fda 0x1bfc13b86e1018a 0x2042c1801b156a)) (q (w 0x2a41868642800f 0x2a040f281e70072 0xe8c3b682b90532 0xa6c2ad402f8b86) (w 0x1c3fc847f0426 0x1e00d80810b86 0x1c1cf82330c45 0x20400d85c30706))))) (q (q (q (q (w 0x6e06b8260800f 0xf8c08387090435 0x41c1f187090306 0x18e0b680068073) (w 0x6341084081815e 0x5ec0b382870d7a 0xe0c0e0800d0562 0xa6437f80cd0102)) (q (w 0x1c6c4ae822f0462 0xe43d9800700ca 0x363e880070f46 0x1c20180bf001d) (w 0x342e180110f66 0x25a006c7a30102 0x19742a481d3003a 0x1c0b6800c8023))) (q (q (w 0x26c00787b2801b 0x1e8c00680070072 0x361308114800f 0x46c08b80d304c1) (w 0x147c34a898c801f 0x1e03180068073 0x5cc28c846b0259 0x1b5c3ea87150fb2)) (q (w 0x5cc09640639412 0x9dc05c408188d6 0x20c04d86f08107 0xe142c187d70e1e) (w 0x1b443d687b10f26 0x2c8c34286f8811b 0x1dc204bc38509ca 0xe04322801d057e)))) (q (q (q (w 0x152432e835908c2 0x9dc50e80830d1e 0x13742c1889f02f2 0x1e743cd86ef0a32) (w 0x20e00480970d9e 0x1bf40bc82770021 0x1b7c3c387e9099e 0xfec04680690106)) (q (w 0x202008c009000e 0x164c38b83ad031e 0x210c406809b0792 0x2374461865b04e2) (w 0x25e2c180cb070a 0x25c0b9809b0e2d 0x1b0a054c4e5012f 0x1b642e7846b0136))) (q (q (w 0x2341c28a950152 0x26c38640a987f6 0x1e6c06585190102 0xfec04680a90d9e) (w 0xb4413a80928153 0x276c44488c30cb6 0x5cc04d87188127 0x9c413a833a8157)) (q (w 0x11ac5008081142a 0x24c1bf809b0e32 0x1e142c180390156 0x1b7c3f18787099e) (w 0x2404680110152 0x1e5a008c00707f6 0x1004008805380a6 0x5243fb4011800e)))))))) (q (q (q (q (q (q (w 0x4600880a98fce 0x2ae27584e50fa9 0x4400385b711de 0x2fe27087d88173) (w 0x2e43f185b711de 0x1b6205cc011000e 0x13743d040d389ca 0x2e43cd8a750f32)) (q (w 0x1f1a008c011000e 0x1ed205cc4dd14ea 0x20a046c92f011a 0x1dfc3f187e7012e) (w 0x24003808d0196 0x20c27280be8107 0x29c00380110cfe 0x445ab80068107))) (q (q (w 0x13ac3ea40838106 0x1f6427087e2811b 0x1e62053c67f012f 0x1e6c00884dd0cfe) (w 0x20e04187a1000e 0x1c008867f0155 0x460038011014e 0x1c00884d90f2d)) (q (w 0x1400340118106 0x101445040118022 0x1a4432f8a6a8107 0x1f544ae85ad0e2e) (w 0x18a053c0190fce 0x1f72031c95d09ba 0x8d403180bf89ba 0x15f44dc8557014e)))) (q (q (q (w 0x131a031c083080a 0x2e4a031c0631372 0x1c00480630b82 0x4418284cf0022) (w 0x140038011172a 0xd2c49c4011800e 0x143404a815f09a2 0x4f2031c1c5033a)) (q (w 0x9c413a852106fe 0x28439887168107 0x1eb42ab80cb12ba 0x1f542df892f0af2) (w 0x25600c879b0fce 0x24c50080830c99 0x5cc23580810072 0x1eac38a85830196))) (q (q (w 0x138436b877b0fba 0x24bc2bc855712ba 0x25429781c90b7e 0x2400380110bb2) (w 0x72420080228013 0x1764004852f1452 0x1c41880070022 0xc140e440098022)) (q (w 0x1c008852f0012 0x442003c007000a 0x2635e804902ee 0xa6436582450561) (w 0x11cc126871a8023 0x11c445a402388ba 0x12b418a403985e6 0x93c0d380110956))))) (q (q (q (q (w 0x23ac166871b0532 0xbac42188b10796 0x161c45a86990d36 0x1f4437f874b0046) (w 0x32c0e183ab0896 0x1c3e180030f66 0x13743ed40118b06 0x1f9437087f90022)) (q (w 0x161a008c7f5015e 0xeac23988eb1166 0x20e46f87b28093 0x20a049c4e50f45) (w 0x1f0c347864500e2 0x8c2c34071800e 0xeac1e486411036 0xc37f87b30196))) (q (q (w 0x16b42cb87db04ee 0x24c2c186e100e2 0x1c3e180110fca 0x932008c7f50ff2) (w 0x21d438d402388ba 0x1f4430686fe80e3 0x5443d9843f0896 0x13fc30140838022)) (q (w 0x140c2a480a3003a 0x9dc0bc889b0076 0x222c348864b0bfa 0x24e1d580cb0792) (w 0x1af4049803f0dfd 0x1fb43c587fd160a 0xa6c3f280af0fea 0x196c320880b0022)))) (q (q (q (w 0x1b8406583c91086 0x5443d983ab0106 0x1c2049c0070f86 0xa6c0ab8485159e) (w 0x1d405840718b76 0x51417a80170bc2 0x5bc05983e90222 0x1c438d80fd08de)) (q (w 0x1fb43c586ff04ee 0x202c32585fd0bee 0xeac06583c90c82 0x1f4430680070f86) (w 0x20c0a887b30126 0x1b8405783050fca 0x4643e840118022 0x5e44ff8034802f))) (q (q (w 0x2acc37f8277088e 0x441c1824f034e 0x1c3e186e10532 0x5e14c8011002e) (w 0x9d42ca84fd0a7d 0xcc28b815b06ee 0x262c42589290b06 0x1e2c1c1829d0ff2)) (q (w 0x1b840b980fd0022 0xbbc00b871b08ce 0x196434e80070f86 0x193c40588cd101a) (w 0x119c37087e503f2 0x1e8c3e180170e36 0xa6c3fc4071800e 0x8e4517826f0566)))))) (q (q (q (q (q (w 0x2c42a181870a2e 0x1fb4253833706ee 0x26203ac0070f86 0x1fe411c803304ea) (w 0xbcc3c580750b72 0x119c19b80b1030e 0x32400387c30fda 0x11bc38f83370162)) (q (w 0x206c33188071032 0x17c42fb86131016 0x5cc07e87ed0be6 0xe0c38d84670dc2) (w 0x4400b87c30fca 0x86203ac7db000e 0x57c35e81a303c2 0x3240888045008e))) (q (q (w 0x151c28280b1002a 0x201c237871f07ce 0x1b840b980fd0fda 0x1f941c1871b08ce) (w 0x1f6c00380170f86 0x44038810b00ea 0x1b842e986fe808f 0x5c3e1871b08ce)) (q (w 0x9d40e64075800e 0x160c51780330d72 0x1fe42dc8b5c8067 0x1d40cc83370066) (w 0x233440686590d3a 0x1f6c023864f1016 0x5cc07e878b0216 0xe0c38d84670dc2)))) (q (q (q (w 0x5c03887c30fca 0x2b7a023c0070022 0x3f402387b30196 0x5c38d84670dc2) (w 0x265a023c0070f86 0x16bc2ae85170782 0x152c22e829b09ea 0x251439080510ff2)) (q (w 0x242f8880b0cce 0x2ad401786ff018a 0x1c6c07e87e505de 0x1b8400387c3002e) (w 0x1e8c02387d10b86 0x1662004c0110706 0x27642d3402f8756 0xacc02282890222))) (q (q (w 0xb5428a828f03ba 0x1ecc085840b10aa 0x3f42c18473005e 0x188c27e80070f86) (w 0x241cf85430a2e 0x5bc06283830b86 0x1f440088ab50dfe 0x1b8400b871b008e)) (q (w 0x260088383006a 0x111c44f880f1449 0x5e57380088023 0x61406e82970d79) (w 0x33414585490cb6 0x1ac00b87b3087e 0x7bc2e240478012 0x11c37f849b00de))))) (q (q (w 0x1c600487f5015e 0x171415585070d79 0x1f0c3d987f50936 0x120c32740758e36) (w 0x1d414988010fb6 0x1bfc038871b08ce 0x5c3d9843f008e 0x1f0c3fa80af00d6)) (w 0x38c009000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1117018615965098104),(2,2039961),(3,14429388853),(4,136349643374645),(5,123709488201929),(6,84122572832821),(7,118757793144885),(8,38387564173825980456411165),(9,959350843269857414),(11,9150544437790613897269),(12,16710942744),(13,959350843269783605),(15,2089132),(16,1080980466318450781),(17,10671595615),(18,8449599694788138967173),(19,66527970263092),(20,15237582622516415488022),(21,1253428),(22,963836846952595541),(23,4501491990579347103773),(24,210015244378183),(25,4259959583220652617865709831458995492438319135),(26,1117025210551222392),(28,38387896287281850008354895),(29,1711427238538682397),(30,1085491219684106393),(31,110513670561937),(32,125354527105077),(33,1450159),(35,614079012435711789244520767517),(36,38387564200843730735063065),(37,4169401057656137048089),(38,140204444467390),(39,131951194415241),(40,846825948168123464490605592598),(41,131956429357152),(42,123155570753623),(43,38387564200849228763422752),(44,7933054824775393484853),(45,1031438674414411909),(46,13490004101),(47,1144039658134233161),(49,9372031482862958608557),(50,74959046060272253382598687),(52,954848893110493205),(53,13490135177),(54,1450129),(55,17181171869),(56,74962255793747675041931286),(60,8117526746574544314501),(61,594280438125287716375512719505),(62,1548340),(63,11074052148),(64,314470019017608720323377831956),(66,7010605012959840411792),(67,103372566537981324211929161),(68,34711912872636402772268666680921760253188405075983),(69,708140088780875086135868735505),(70,125351909703753),(71,1080973871396167761),(72,8781505959783715446919),(75,131956697071689),(77,1302685),(78,12819038232),(82,16174596232),(84,139654084493438),(85,15301746761),(87,136355549610104),(90,1144030862041161821),(91,123703179010133),(92,9408960997051973034080),(95,1144039658134315111),(96,8412688192242478899252),(99,4501491989479633952793),(104,17114734749),(105,83570467610648),(106,8301989679861305368600),(108,86321663205428),(109,17181434013),(110,12987016787981905403921),(111,4095654600562530680862),(112,1105972),(114,10268868753),(115,118211795812505),(116,1368199),(117,86321663090740),(119,117108525670452),(120,117107988668468),(121,15101239449),(123,14295474228),(124,15089828501747556081668),(125,1711505854694203484),(127,7707592978182900941903086785880117),(128,119998505593084561550729220),(129,123709689569481),(130,16175079476),(132,38387564200849228427862041),(133,132506520821961),(134,436896998315253785),(135,4501442454832206708796),(137,116558702321757),(142,972894628037730440),(150,314470019017617731374547206164),(152,15237582618667923464274),(154,139654621364350),(155,1008916275277914208),(156,38387564200849228762972191),(157,12617711640),(158,33853944789819433645621292),(160,117658012811350),(163,131951596871733),(165,12752126109),(167,923341288241315988),(169,116555078443101),(170,314473646016451016044577366048),(175,11812503688),(177,277332120254960645426268094510),(178,8264825944947502260245),(179,9798992004),(180,519972560441801815532257888515025644388383),(182,14430052505),(191,548888),(197,66801010639403517983391877),(200,106391301945795135186673756),(201,4685909891720541544477),(202,15369281669),(203,1450157),(204,436899197472735254),(207,11611185204),(209,1026915284114505781),(211,1433767),(212,11745419399),(214,136903425425432),(215,12544222867120810532889),(216,123703179214920),(221,16175079583),(222,900803495941955608),(224,1302663),(225,38387564173822132971020313),(227,954846690396577816),(228,16711024712),(229,14094852773211485651023),(231,12483674284),(234,125358554284116),(237,125357748265032),(239,1153061704151965861),(241,95118829961352),(244,29319919527919614054105110),(250,7896165840779505369221),(251,96768701595805),(253,314468810091766587698415312928),(255,38386604889056314461986836),(257,140753864892468),(258,125358553636948),(260,12013584516),(265,2089095),(267,1302580),(271,959348641091518488),(273,1646727),(276,1466420),(277,12550823988),(278,16174882951),(285,2089107),(286,103365100077108),(287,85770027737116),(288,1098981675118002228),(289,1098976176620339252),(291,17114800368),(296,131957436039346),(298,4685909895566684561425),(299,9445854485206170927256),(300,16712081460),(304,84122438541365),(305,188574432198716),(306,123159664861280),(307,16174538909),(309,38387158345452511361024053),(310,2089081),(313,208913383776285),(317,17181909044),(318,1008916275814785120),(319,125905893957768),(320,12544222867120810598453),(321,12684861492),(328,12752224401),(330,17114325164),(331,13490225297),(337,123159664394264),(338,14899601567),(341,3103545423205124685141276025413649),(347,125351036878872),(349,208913383776309),(350,125905893654661),(353,117108995498036),(372,436900847009005628),(374,3579060206902842753046),(376,945896811412547764048678862926),(380,12027736547755672788998),(391,117658012614742),(393,6973283637760729841684),(400,15053020595190753755202),(414,9187564039377218240664),(419,132506252288153),(429,1711434936193818669),(446,1148555360644874430),(449,1974449),(459,8892303538159263228040),(471,462801633311871894194208710472142482882564),(472,436899197473046560),(478,136347495833701),(479,9150292209823202197624),(493,1148515767353024535),(498,1540300897656692758),(505,109961632751644),(520,1121515609998917704),(523,9150598488138068492316),(539,3579078225700204052500),(546,12987016787980898795549),(580,120411020517535),(581,9408956492908697215096),(607,3006791),(609,954848886466486293),(611,125359358877792),(615,16107044936),(619,1720444884228038718),(634,140754603163870),(637,118761551241363),(643,17181155473),(647,1013427578130604134),(661,131957436039342),(662,16711876660),(668,14497161369),(672,1556615),(676,3394583748519789887508),(684,117661166870614),(690,46246430529025513919782948),(691,1876020),(693,16712114228),(696,16443416628),(707,1720444884228038750),(710,140204578291884),(711,2089201),(726,1711437684973281372),(740,117655328301142),(743,38387564200849228897681488),(745,1585320401456832537),(747,1878051627853185044),(748,16712081637),(750,3547445),(751,31133234447846165530722324),(755,3350797),(756,3547409),(764,3350811),(766,3547421),(767,3547423),(771,15101141145),(775,1098981675117879348),(778,38386973855493776128655380),(779,17181278364),(784,2089209),(786,38387564200849228897361949),(795,14610298737421724516418),(803,16711950537),(809,12986944728738600427593),(814,3136216726102398369804),(815,3514721),(816,279805582297442758076450619465),(818,13490069641),(823,1585320400517308441),(827,33854018585804027250196524),(831,16711983320),(851,38386973864499874327928857),(858,136901815468084),(869,12685000861),(870,140203907219615),(883,262470492037476332793191841836),(884,2089012),(893,12987079838375883300889),(913,13422764133),(915,1878068120527716429),(918,9150292209824074612856),(921,15302459513),(926,16107995257),(927,136347495333918),(933,2097309),(935,134153036267572),(946,9371959417022582866041),(952,12544222866020157857817),(964,123314603042287727034376258),(966,1116972980930379896),(1008,140754602655889),(1017,12987079838376689066064),(1021,12618036868861838114889),(1023,210015244501054),(1024,1540282755446382614),(1025,124826276812127629019258942),(1026,108313439240333),(1027,12618009843414641926169),(1028,136904298913844),(1029,3383639),(1030,3416445),(1033,4501491996077509541920),(1037,3383679),(1039,117110606028852),(1042,14093884491596093464663),(1043,977365239832674376),(1044,977347095474798616),(1047,977347096280104984),(1053,977365238222061640),(1054,977365238222078024),(1055,28413151353713248545513494),(1057,3416405),(1058,29319919527918515348176916),(1059,29319661241973535297241117),(1061,210015244632158),(1065,125359358943328),(1078,2089138),(1087,16174760113),(1093,3514709),(1101,85837312131222542831747084),(1103,1711437683899146269),(1108,1157562007659987028),(1111,16711852233),(1112,3449175),(1114,314473646385412919117069566022),(1115,4685909895569302077472),(1116,981902929958609095),(1118,9408920463560983077023),(1120,6973441270347375239200),(1121,4501442453731889610784),(1124,38387896215219308503482400),(1126,3514711),(1136,4501442454832206544928),(1139,12987016787982039646225),(1143,17181909221),(1145,1148539963320819869),(1154,1425580),(1164,140754603122926),(1167,12618144956902162473030),(1170,8117526762517597233299),(1172,29319919505397767626555414),(1174,117108659953811),(1176,16711852185),(1181,572010482547023901),(1189,1531271707766267929),(1192,14093884496544566927454),(1195,16711950549),(1198,1458335),(1206,4685864854623078293529),(1212,140204444623077),(1226,1720444883154165807),(1230,117661972086867),(1231,8855401035659521876039),(1232,118761685950662),(1236,1720444882482872351),(1248,1360031),(1254,12818825246),(1267,1148555360645005502),(1276,604183655912936430039030988932),(1279,4685909894469454888992),(1281,117108525703304),(1287,123709756735703),(1291,140204444418261),(1294,38387896273767753061204000),(1299,4501491996077509025817),(1300,16712081624),(1303,1720444884026662999),(1313,17181409439),(1314,8302007728899733217417),(1315,1409171),(1317,140204444647640),(1318,10268844169),(1320,3579091735397427052573),(1325,15089778950056423038980),(1326,1085481869137510536),(1333,12987079838376688607257),(1338,17114800357),(1343,12987016787982039588881),(1344,1564844),(1345,8449581677641454919816),(1353,136905372737752),(1355,194069976997948),(1359,4685959436814605000736),(1363,118760745934983),(1365,140754200207513),(1369,104465417224349),(1370,16175079581),(1377,1711434934784532525),(1379,16107765881),(1381,12986944728737324982289),(1385,125354527105048),(1386,9150287705672744869909),(1387,72543998668459206308331653),(1394,139653278580857),(1398,9150233644883486449689),(1400,141303955308646),(1405,136905372737689),(1408,4685981954812272091156),(1410,12987016787981905371153),(1413,77380624486822979302736048),(1415,9371648620261259255829),(1421,136352260620318),(1425,702645111599407137),(1436,5829873742162616893465),(1437,5756068777312087449624),(1440,846773497506177165),(1442,131951596871704),(1444,139651399532665),(1453,4685909895566684586013),(1455,1121515068699770964),(1461,13490004103),(1464,7895909108658213396501),(1467,17181843646),(1475,9150544411403207360632),(1479,86869539364894),(1483,210015244501039),(1484,3579091736499086163988),(1488,17114800350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722615 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2e5c1b0865302c5 0x197c02883eb07ca 0x1a44405881b0052 0x1e2c223889f0d12) (w 0x1f0c3fc84650f46 0x280c37f4075800e 0x14bc1c186cd00ea 0xa1440240838012)) (q (w 0xeec49283df029a 0x10d408740938252 0x2ec1c385570126 0x29341dd81290d7a) (w 0x1e8c071808304c2 0x160c00387c308ca 0x1b3403a86ff0ff2 0x20e29780090706))) (q (q (w 0x1bfc041841f001d 0x2400386cd00ea 0x3e1c1852f0936 0x297415c81e50529) (w 0xddc1c386bd0fc2 0x14440586590942 0x16e43d183830fca 0x202c02887e48107)) (q (w 0x1af41c384a10cb2 0x5c403a8083149a 0x1e8c2978009088e 0x1f0c007871b08ce) (w 0x2e5c0b14051800e 0x110c177881b0052 0x230c17689290cb2 0xe1c0ba8acb05d2)))) (q (q (q (w 0x1eca014c58308ce 0x1af45268a0300ca 0x1bfc06887f90052 0x1e8c007871b00a2) (w 0x2400387c30f16 0x209c08d400f8a5e 0x10fc13188008053 0x11942c1802900a3)) (q (w 0x1bfa03ac6cd0ff2 0x472041c7f91276 0x1443d940958826 0x1fe42c18083012a) (w 0x1ac03a871b08ce 0x241c1800f060a 0x68a028c0070f86 0x1c00181f503be))) (q (q (w 0x16e41c1806b02be 0x20fc3d940038012 0x34437f84470006 0x1d438d846700a2) (w 0xe0c007830500d6 0x2400387c300e2 0x18427d878c8007 0x452007c11b154e)) (q (w 0x1bc37f4051970e 0x1fe42e284650022 0x1c3e187f50936 0x127c54b866080c3) (w 0x155c0494071870a 0x29341dd81290176 0x1bfc071811504c2 0x10d421f84470f66))))) (q (q (q (q (w 0x117445e40758012 0x1fd4030807110da 0x1f9403a80070f86 0x293402840618532) (w 0x64c12a87b30d7a 0x2acc3fc86ff08ca 0x69c03083830d9a 0x2414c824f01d2)) (q (w 0x14600387c30f46 0x5743738073013d 0x200c07f8101172e 0x17a4406880b1036) (w 0x1964221863709c2 0x27fc0aa86630cb6 0xe1c0ba8acb05d2 0x4540228a4d0d7a))) (q (q (w 0x160c49d86ff01c6 0x1ecc23387ed0f16 0x1f0c3f2800900ca 0xe0c2978035000e) (w 0x1e8c028871b015e 0x84c3fc40038006 0x45405e872d1602 0x5c02387b30dfe)) (q (w 0x2403580070f86 0xa403a8564802f 0x78c00f40358012 0x8b41df80830476) (w 0x57c0c280350e36 0x1ac00b87f50706 0xe0048003060a 0x5e2e280db0569)))) (q (q (q (w 0x2b2c07180e50d79 0x1a74032865f0f66 0xa2414c87ff0e36 0xe0c13b86ff0562) (w 0xc1378009015e 0x1f0c3fc84650f46 0x8845a0401f800e 0x884042887e806b)) (q (w 0x11614c824f0562 0x8ec1098261077d 0x9dc37f801f0012 0x23cc37f401f8006) (w 0x10c0cb8277039e 0x11e150826f0562 0x119423387f90e36 0xc00387c308ba))) (q (q (w 0x126c2e2806e80a3 0x18600182770dfe 0x211409580bd029d 0xeac21f81cf0712) (w 0x122c02181970d7a 0x11c15882910052 0x7c182826f00d6 0x14400387c30fea)) (q (w 0xc13b86ff0012 0x5a014c0610542 0x9dc37f826f0936 0xaac35e40178006) (w 0x1ecc21f829b0522 0x7c137806b012a 0x1c6c00387c30fea 0xc13b86ff0052)))))) (q (q (q (q (q (w 0x3a00bc0170012 0xd4056400f8826 0x1af403383a10442 0x3c3d981fb02ea) (w 0x1e2c3fc80450e36 0x9bc00387c30fda 0x9dc37f8017003e 0x1bfc06880090006)) (q (w 0xe001801704ee 0x32007c0d70025 0x46a006c0e3125a 0xa242a040138036) (w 0xc30387d0802f 0x2c6a00dc009015e 0x170c3d98b7700ca 0xc3e8800901e6))) (q (q (w 0x2200fc7a30036 0x7c00187d1068e 0x111c46140038036 0x1394377400984ee) (w 0x7e37e86f90037 0x1aec35b84e50d5d 0x1bcc00887948053 0x1e92008c7c10f8a)) (q (w 0x2d6c3f387f700e2 0x4400f8277088e 0xe140044035800e 0x160c3e086f30f2a) (w 0x263e2801108ca 0x1c00484650069 0x4633f87dc8013 0x1b7a004c0090151)))) (q (q (q (w 0x240bc8b23037a 0xc0028053003e 0xd600286c08013 0x2600182470011) (w 0x89c03b81d30471 0x17e42f381270002 0x19bc06e84450f12 0x11ac223827702f2)) (q (w 0x161c26b825f084e 0x206c32f889b0286 0x1a2434885dd0bfa 0x1f043e2889f0d26) (w 0x5e43dd87bd0ee6 0x111c13b81410da6 0x2e840014001800e 0x1e9c2088a168087))) (q (q (w 0x4021845d14a2 0x5045b886d302f2 0x241828003000e 0x10e00286da8003) (w 0x1b5a022c0050dc5 0x11943124047800a 0x20a4454857e80a3 0x740e98a5a80a7)) (q (w 0x15241c483810f12 0x33442384370cba 0x14a00ec44704ee 0x14e00e8305115e) (w 0x1fc400e88af0f69 0x9dc22389ff0f1e 0x13d41b88250803b 0x15e42a885571232))))) (q (q (q (q (w 0x14dc01d40619152 0x6bc423888b0d22 0x18645780608077 0xc14267801d0076) (w 0x7613b844713fe 0x64021805100a5 0x740bf8305099e 0x7600080090006)) (q (w 0x834295858d13cd 0x1b0c15c8491042a 0x16dc14d804d1676 0x640288045000a) (w 0x740bc8171099e 0x2418280030002 0xdf407d86f68003 0x11744e68a750d22))) (q (q (w 0x2e6408687011116 0x1bc42618057035e 0x1bf437c88af0226 0x1bcc0048003006a) (w 0xc4a00ec001000e 0x1bc426182b1030a 0x22bc03682970226 0x1a8c14c80050d82)) (q (w 0x1b040b9817d0dca 0xc000801d000a 0x2e43e940018012 0x1f2445787a912da) (w 0x1f3c3db86f504ee 0x1c00480010546 0x15643e040018006 0x21c3ee4009800e)))) (q (q (q (w 0x761d584eb0faa 0x76a01ac4dd0f31 0x25b4320880b003a 0x255c47781d51296) (w 0x2400182770b82 0xae40ec8904803b 0x117414c82a5056a 0x202c07e87fb0e32)) (q (w 0x252c22586410bbe 0x17044ab87b10756 0x2400e87e3099e 0x260008003018a) (w 0x1b7a00ec1410da5 0x140de403b800a 0x2401d804d8032 0x191c00140098006))) (q (q (w 0x6a004c0010012 0x400186f90c8e 0x2d7a000c0090dfa 0x9456b40098842) (w 0x6e076819505c6 0x22bc012c0070ab1 0x7040b340518006 0x2e5c0b44053925a)) (q (w 0x1964406881b06b6 0x12c37d81990cb6 0x11942c180fd02e6 0x1e4027818a8097) (w 0x14c4409404f80da 0x206c00d884b086a 0x5f447386590156 0x24b4029804f0052))))))) (q (q (q (q (q (q (w 0x11941c2804b0e2e 0x1dfc3ef87c90f36 0x6e2c180510002 0x14a014c07900a5) (w 0x1ea025c92d009e 0x14dc3cc859504de 0x4e437d84dd086a 0x1abc025870d02e6)) (q (w 0x1a74406865f14fe 0x11942728a2f0d32 0x6c09b85190b06 0xc45780510002) (w 0x15a457885788037 0x1462db806e809f 0x13a02bc7a50e1a 0x196001801b09ca))) (q (q (w 0x1943d28a750069 0x6e001801b009e 0xd602e8b6b02cd 0x6e00188af0035) (w 0x1fda027c2470fa5 0x119c232871900a2 0x244104824880a3 0xa4402d86cb034e)) (q (w 0xcc28b82890fb2 0x1a7438c884b0ffe 0x23340368029101a 0xfac1bb808f0c9e) (w 0x10d41d887871252 0x5402940298886 0xa407e80f90e32 0xec42c181550642)))) (q (q (q (w 0x110c3c387e90f42 0x9c413a80de8053 0x23844648a1d01fa 0x1fdc2c1802903d2) (w 0x1443f187e9048e 0x1c6402586ba8053 0x267c014817302fa 0x1f0400187e30002)) (q (w 0xa600d87cf000e 0x6c0148305099d 0x105406988288037 0xa600d83c30006) (w 0xce33f84eb008d 0xc01980050d9d 0xc45780290036 0xa401d80028053))) (q (q (w 0x6e00189570036 0x1394014c67f0fa9 0x1e5c08487928067 0xa601480330097) (w 0x16dc086806f0e29 0x2433f80110f8e 0x108400080030052 0x9400d8007020e)) (q (w 0x46046879a8013 0x130400884e10095 0x1384275879a8023 0x43402b40298012) (w 0x4401487970f26 0x400180250012 0x26001804d0036 0x1acc0be80230259))))) (q (q (q (q (w 0x2043888299007e 0x1f12008c43f0a32 0x1eec0008011048e 0x1c00d87a70196) (w 0x2400387b70006 0x141c32d81908023 0x6bc578884300de 0x960a987ad0386)) (q (w 0x1374540827f0f55 0x1ac40368665007e 0x254434e865f14fe 0x1ed2014c58308ca) (w 0x96012802900c2 0x1a92019c03f0d7d 0x16dc03782b900da 0x196c58289cd0066))) (q (q (w 0x6bc21f810d1086 0x400180250386 0x9600880090036 0x1f2402480230e25) (w 0x257411182088067 0xc841f380f9002a 0x22d434d82f31162 0x112421d80330b0e)) (q (w 0x160c1d587cb0eee 0x563e480490e26 0x190440d80230b0d 0x12438980150792) (w 0xeac08381650f92 0x4401287a9009e 0x2400d80010006 0x20342d683ae8023)))) (q (q (q (w 0x1a641c082f51086 0x30c06785cf116a 0x2c042328039145e 0x10fc1d585830a32) (w 0x541238044802b 0x6c0d680430032 0xc140bf8007003a 0x1c00882a30006)) (q (w 0x155c1ed40098012 0x10842ef87f71496 0xbbc00280cb0c2a 0x1f8c267803b060a) (w 0x1ec400387c10006 0x2400d87cf0042 0x17043a58000800b 0x1d2a000c0050006))) (q (q (w 0x13843dc40058b82 0x1eec29781c90bb2 0x260018001000e 0x41c003830504ad) (w 0x72400180010b7e 0x4600180010a5e 0x191c20685d903a9 0x4400080031452)) (q (w 0x1be427086f68023 0x155c58584fd005e 0x160c3a585d90af2 0x10841c180090b3a) (w 0x1c1e181071452 0x429781c9060a 0x17c3f340098006 0x72400485d90b1e)))))) (q (q (q (q (q (w 0x4400180010a5e 0x2600080030b7e 0x126c2df8aab04ad 0x6b400380030002) (w 0x4600183050012 0x2449888af0d9d 0xc0d680110006 0x2a4c00040118012)) (q (w 0x1c00482a3081a 0x1b4200ac0110006 0x44151801515f6 0x1c00480010006) (w 0x6427080468023 0x164c4ca813c802b 0x1c9c34e82bb1586 0x160c32788cd101a))) (q (q (w 0x11c4bc8045123e 0xeac000852f0006 0x1c004801d087e 0x130400a40118022) (w 0xc00c82ef0022 0x460038009003a 0x4415185bd11dd 0x400180070012)) (q (w 0x5427086d6802b 0x441518afb0db2 0x400180070012 0xc000852f0392) (w 0x1b64001c2530003 0x1f2402c87ba800f 0x139c00340098002 0x6c400040078002)))) (q (q (q (w 0xe5c45c4011800e 0x8c44d08489006a 0xc36783f912ba 0x8c401a4015800e) (w 0x15240c2895d02be 0x111c00a86d100d2 0xc00386cf0d82 0x1b5436f809b0706)) (q (w 0x200ac0030022 0x1c367810b15a6 0x1a8200dc0030dbe 0x5d4360809d007e) (w 0x6c0e388e11276 0x1b3c00a86c308d6 0x9b43718583000e 0xc00886d50002))) (q (q (w 0x44137813a8023 0xac2008c0030da6 0x51c0004015813a 0x46008852f0037) (w 0x1c0d8852f1689 0xc36a80010006 0x860208000803b 0x165c36c81310d11)) (q (w 0x11942c1801504de 0x1b440e386e30756 0x74010810b04da 0x441c180070d9e) (w 0xe00d80010006 0x1cf43e483470e65 0x185a003c0030002 0x3cc1a385c300c6))))) (q (q (q (q (w 0x1c3e487e3007a 0xc000830f04da 0x46297873c800f 0x40c54140158002) (w 0x2b1c0358a0f0016 0x20f400a87c90f76 0x4003852f09de 0x4c08b40078006)) (q (w 0x3cc287400b8006 0x400383e300aa 0xa042cb40078006 0x5634486410027) (w 0x10fc421880d0025 0x98415e81668027 0x2d241c182130476 0xc0008733158e))) (q (q (w 0x2e209800a8037 0x1ada00dc0030036 0x3a412a800f01ca 0xc00689c10df2) (w 0x26a4144814a803b 0x1adc56586591036 0x4542328003149a 0x1c5c49d83f3043e)) (q (w 0x1e6c5638383003a 0x11940008003020e 0x3c07286ae803b 0x270437780e904aa) (w 0x222006c003001a 0x17fc40681610116 0x1a7c34c84430872 0x2a044d488b703a2)))) (q (q (q (w 0x47c0ba814b0512 0xeec11880bb0d5e 0x41c0bf8261149a 0x138c26783830f3a) (w 0x24ec37780e30e46 0x139c232800d0e1a 0x4540018001003a 0x1c3449d86ef01c6)) (q (w 0xc00e84e7001a 0x99400584650002 0x36001801b01e6 0x4007c4e70f29) (w 0xc005800d0f76 0x3609880148017 0x1c0400ac2770a91 0x57c0fb8185161e))) (q (q (w 0x2941c181a704fe 0x1ac57287f7016a 0x1f9c09a84e304ca 0x9b42ba87b50eca) (w 0x6e00180010016 0xbe429a84bf05e1 0x28bc0e58037060e 0x196c34c88010fe6)) (q (w 0x9ac23280130c9e 0x1c3d6899d02a6 0x1e00d85830016 0x137c3d5827f1209) (w 0x1e4c03580a5034e 0x138c26783830016 0x1c000800309ce 0xeac21f800c8027)))))))) (q (q (q (q (q (q (w 0x6c2c184650026 0x139c003400d800e 0x14e43c940078002 0x2dc00580071076) (w 0x4001800d04ca 0x1c00787ba800f 0x33400a400d8002 0x69c0c281f70de6)) (q (w 0xe0c052815f04fe 0x137c27187b90f82 0xc016800d00d6 0x1eec00587a70002) (w 0x5b40014007800e 0x2914130400b800e 0x46c03580070006 0x16413e400d8006))) (q (q (w 0x400580e70012 0x600383e30006 0x1c00084030019 0xe16180018006) (w 0x9ea003c00104b1 0x90a004c00115e2 0x4120400b8002 0x3e000823c801b)) (q (w 0x3c2009c00101dd 0x42b540158002 0x7600085708037 0x8aa010c0010451) (w 0x435a40238002 0xb6000827a804b 0x1cfa017c0010dd1 0x43a740338002)))) (q (q (q (w 0xde00080c0806b 0x41201cc0010c1d 0x4404403b8002 0xfe000881e807b) (w 0x3da013c001004d 0x406c40418002 0x11600082168087 0x3aa023c0010505)) (q (w 0x4015404d8002 0x13e000807e8057 0x159a028c001033d 0x429640538002) (w 0x15e000820280ab 0x1f202cc00101c1 0x415b405b8002 0x13602681668003))) (q (q (w 0x59a006c0470019 0xe600e803f0072 0x7400a804f0015 0x176027800e8017) (w 0x6a4052405f82ce 0x16c01c406196d6 0x17201cc02100b2 0x17a00ac167002a)) (q (w 0x291c0b3405d807e 0x17e02c8051009e 0x812031c4ed004d 0x32032c03900a6) (w 0x52006c01d0026 0x13142eb4015807e 0xfe25188130cb6 0x19e029802b15a5))))) (q (q (q (q (w 0x1a60298011004d 0x17c00780430099 0x4f2021c04700b2 0x13bc14682cf04f2) (w 0x9cc2c185930b2e 0x210c40686a70ee2 0x29ac276865b0dee 0x10c0898b8f08d6)) (q (w 0x14c03383c300d2 0x14c4298065008a 0x8c03081ce8087 0x11c006805d00a2) (w 0xfa011c0130006 0x1ecc007843f017a 0x17c0b9846b00b6 0xac37080330072))) (q (q (w 0x14c3e887db0b06 0x101402a400f8086 0x1c04b81c88067 0x14c0ed403980a6) (w 0x3c01c80330156 0xc1419e403380a6 0x3c01581c90f82 0x1eec3dc84dd0066)) (q (w 0x1f52007c0530066 0x158c4fc403380a6 0x1b8403180008073 0x9a01fc0530056) (w 0x230400a4043860a 0x1bfc1168179088e 0xc1426780230086 0x13c01c4015807e)))) (q (q (q (w 0x740018013001a 0xc4403400380a6 0x202c40d87170cee 0x19640f8825d04f2) (w 0x174c45b89ff143a 0x160c232823f088e 0x36013800f09ce 0x270400681731671)) (q (w 0x84005816701d2 0x22dc00b8166801b 0x840bc84470016 0xdc001800d0dfe) (w 0xf8c01f80150846 0x14c007802b08ca 0x2e0bc8b988007 0x9c27384ed0065))) (q (q (w 0x1bfc56a800a801b 0x1ecc086871b04ce 0xc01f800d0fea 0xe015800f08ca) (w 0x92c01280511501 0xe001802100b6 0x1f5445784e50f31 0x13a4000400b80a6)) (q (w 0x36029802b0dc2 0x4e029873d0fb5 0x13a40208a270dfd 0x1194006801309fe) (w 0x160c001852f001e 0x426e8018801b 0x22bc00f401580a6 0x2c27f8a270082)))))) (q (q (q (q (q (w 0x542c1852f08ca 0x2e001800f001a 0x206c37088250031 0x71c2d6868909d2) (w 0x6029802b0002 0x1bfc54f850715d9 0x13fc2748a270f66 0x11942ce85c50026)) (q (w 0x2c00085830a5e 0x1f52006c00f0006 0x4e02987ab0212 0x42402580290de1) (w 0x4c27f8a2709ca 0x2c00084650b06 0xd2000c00f0006 0x1eb4580805b017a))) (q (q (w 0x2c006801b0002 0x1f42000c00f0006 0x14c00087c700c6 0x131c00087cf000e) (w 0x1f62000c0530002 0xe02980010076 0xb2005c5c300ad 0xac370400d8b7a)) (q (w 0x4e01d8000801f 0x4c00184ed099d 0x5401e87f4802b 0x4e00080130f82) (w 0x2e00e800b0001 0x3e01580d5001d 0x1ecc38d8ad503fd 0x6ec20b800f002a)))) (q (q (q (w 0xf8c005802b156a 0x400680010026 0x1f8c27084ce8017 0x1f6a001c0030016) (w 0xef2005c053007a 0xc000800b007a 0x14c00880028017 0x1ee2005c00b001b)) (q (w 0x14c001800b0b92 0x1be402486e48017 0x3e00580030de2 0x343ed84dd0005) (w 0x4600687e500a6 0x424d882f00a9 0x1c52006c011001a 0xc3d587d50092))) (q (q (w 0x2009c0530016 0x3200ac01112ae 0xc008801909ca 0x1243238792801b) (w 0x2c001800109ca 0x5e00680150022 0x1600280c7001d 0x2c000870f0756)) (q (w 0x4c27f85830022 0x3e0018015001a 0x5c3d6899d0009 0x3400984ff001e) (w 0x2c1f18001002a 0xe00185830022 0x42e0805b1485 0x1f72000c0030022))))) (q (q (w 0x14c00087f909d2 0x43ee87f900c6 0x2fa001c02f00a6 0xc140e480090c42) (w 0x1602980010006 0x1fda001c0070005 0x1f9c3d2800309ca 0x178001000a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  intro h20 h28 h44 h52 h58 h59 h62 h64 h75 h80 h81 h91 h96 h115 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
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
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722615 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1170 85),Z2255,Z3488⟩,⟨Z290,(R u96 Z1537 96),Z2415,Z3854⟩,⟨Z525,(R Z1814 u115 115),(R u62 Z2767 62),Z3960⟩,⟨(R u21 (R u1 Z847 1) 21),Z2025,Z3105,(R Z4090 u115 115)⟩⟩,⟨⟨(R u65 Z62 65),(R u96 Z1228 96),Z2271,Z3587⟩,⟨Z377,(R u96 Z1589 96),(R Z2457 u44 44),Z3895⟩,⟨Z619,(R u37 (R Z1888 u5 5) 37),Z2824,Z3983⟩,⟨(R Z932 u81 81),Z2056,(R (R Z3233 u59 59) u64 64),Z4110⟩⟩,⟨⟨(R u65 Z127 65),(R Z1337 u92 92),Z2342,Z3707⟩,⟨Z465,(R u37 (R u1 Z1672 1) 37),Z2541,Z3918⟩,⟨Z693,(R u101 Z1932 101),Z2909,(R Z4023 u20 20)⟩,⟨(R u21 Z1046 21),(R u121 Z2109 121),(R u96 Z3309 96),Z4129⟩⟩,⟨⟨Z182,(R u85 Z1475 85),Z2385,Z3763⟩,⟨Z497,Z1755,(R u52 Z2650 52),Z3937⟩,⟨Z748,(R u37 Z1970 37),(R u121 Z2943 121),(R Z4043 u115 115)⟩,⟨(R u85 Z1108 85),Z2169,Z3351,(R Z4149 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 Z1213 96),Z2259,Z3521⟩,⟨Z308,Z1553,Z2421,Z3873⟩,⟨Z566,(R u52 Z1830 52),Z2776,Z3967⟩,⟨(R Z906 u20 20),Z2031,(R u57 Z3118 57),Z4096⟩⟩,⟨⟨(R u65 Z66 65),(R u121 (R u91 Z1265 91) 121),(R u101 Z2304 101),Z3620⟩,⟨(R Z403 u80 80),(R u91 Z1598 91),(R (R Z2461 u44 44) u64 64),(R Z3900 u20 20)⟩,⟨Z645,(R u101 Z1892 101),Z2841,Z3997⟩,⟨Z968,Z2061,(R Z3258 u123 123),Z4115⟩⟩,⟨⟨Z159,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u62 Z2346 62),Z3713⟩,⟨Z473,(R u101 (R u65 Z1703 65) 101),(R Z2566 u58 58),Z3923⟩,⟨Z717,(R u101 Z1936 101),(R u57 Z2925 57),(R (R Z4027 u20 20) u115 115)⟩,⟨(R u85 Z1066 85),(R (R Z2140 u44 44) u58 58),Z3318,(R Z4134 u115 115)⟩⟩,⟨⟨Z186,(R u85 Z1490 85),Z2390,Z3787⟩,⟨Z501,Z1763,(R u52 Z2658 52),(R Z3943 u20 20)⟩,⟨(R Z774 u80 80),(R u101 Z1988 101),(R u121 Z2975 121),Z4049⟩,⟨(R u85 Z1112 85),(R (R Z2194 u44 44) u59 59),Z3399,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1219 96),Z2263,Z3546⟩,⟨Z332,(R u96 (R u91 Z1580 91) 96),Z2428,Z3878⟩,⟨(R Z587 u44 44),Z1859,Z2798,Z3971⟩,⟨Z923,Z2045,(R u62 Z3167 62),Z4102⟩⟩,⟨⟨(R u65 Z70 65),(R u121 (R u91 Z1277 91) 121),(R u101 Z2322 101),Z3645⟩,⟨(R u1 Z408 1),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2478,Z3907⟩,⟨Z651,(R u101 Z1898 101),(R u52 Z2860 52),Z4006⟩,⟨Z1016,(R u57 Z2076 57),(R Z3263 u123 123),Z4120⟩⟩,⟨⟨Z174,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2362,Z3719⟩,⟨Z480,Z1726,(R Z2590 u116 116),Z3929⟩,⟨(R Z721 u80 80),(R u101 Z1940 101),(R u121 Z2931 121),(R Z4031 u20 20)⟩,⟨Z1076,Z2154,Z3325,Z4138⟩⟩,⟨⟨Z190,(R u62 Z1507 62),Z2399,Z3820⟩,⟨Z505,Z1774,(R u37 (R u21 Z2710 21) 37),Z3950⟩,⟨Z781,(R u101 Z1998 101),(R u121 Z2982 121),Z4082⟩,⟨(R u21 Z1144 21),(R (R Z2220 u75 75) u123 123),Z3432,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1224,Z2267,Z3570⟩,⟨(R Z349 u69 69),(R u96 (R u91 Z1585 91) 96),Z2433,Z3882⟩,⟨(R (R Z615 u75 75) u92 92),(R Z1867 u116 116),Z2811,Z3977⟩,⟨Z927,Z2050,(R u62 (R Z3183 u58 58) 62),Z4106⟩⟩,⟨⟨(R u65 Z115 65),(R Z1313 u58 58),(R u62 Z2332 62),Z3666⟩,⟨(R u65 Z441 65),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R Z2486 u80 80),Z3913⟩,⟨(R Z669 u69 69),(R u37 Z1908 37),Z2887,(R Z4017 u20 20)⟩,⟨(R (R Z1037 u92 92) u116 116),(R u121 Z2096 121),(R u96 Z3299 96),Z4125⟩⟩,⟨⟨Z178,(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),Z2373,Z3758⟩,⟨Z491,Z1751,(R u52 Z2600 52),(R Z3933 u115 115)⟩,⟨Z730,(R u37 Z1960 37),(R u121 Z2939 121),Z4039⟩,⟨(R u85 Z1104 85),Z2165,Z3333,Z4144⟩⟩,⟨⟨Z284,(R u62 Z1520 62),Z2411,Z3830⟩,⟨Z516,Z1788,(R u101 (R u85 Z2745 85) 101),(R Z3954 u115 115)⟩,⟨Z790,Z2016,(R (R (R Z3100 u92 92) u116 116) u123 123),Z4086⟩,⟨(R u85 Z1159 85),Z2251,Z3449,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1171 85),Z2256,Z3491⟩,⟨Z293,(R u96 Z1538 96),Z2417,Z3861⟩,⟨Z530,(R Z1817 u115 115),(R u62 Z2768 62),Z3961⟩,⟨(R u21 (R u1 Z849 1) 21),Z2026,(R u62 (R u57 Z3106 57) 62),Z4092⟩⟩,⟨⟨(R u65 Z63 65),Z1231,Z2274,Z3598⟩,⟨Z391,Z1595,(R (R Z2458 u44 44) u64 64),Z3896⟩,⟨Z621,(R u101 Z1889 101),Z2826,Z3990⟩,⟨(R Z934 u81 81),Z2057,(R (R Z3234 u59 59) u64 64),Z4111⟩⟩,⟨⟨(R u65 Z130 65),(R Z1338 u92 92),(R u62 Z2343 62),Z3708⟩,⟨Z469,(R u37 (R u1 Z1677 1) 37),Z2547,Z3919⟩,⟨Z694,(R u101 Z1933 101),(R Z2910 u116 116),(R Z4024 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2117,(R u96 Z3310 96),Z4130⟩⟩,⟨⟨Z183,(R u85 Z1481 85),Z2387,Z3764⟩,⟨Z498,Z1758,(R u52 Z2652 52),Z3939⟩,⟨(R (R Z771 u75 75) u80 80),(R u101 Z1985 101),(R u121 Z2944 121),Z4045⟩,⟨(R u85 Z1109 85),Z2170,Z3353,(R Z4150 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1215,Z2260,Z3524⟩,⟨Z309,Z1569,Z2424,Z3874⟩,⟨(R u28 Z568 28),Z1846,Z2791,Z3968⟩,⟨Z920,Z2042,(R u121 Z3143 121),Z4097⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1268 121),(R u101 Z2311 101),Z3632⟩,⟨(R Z404 u80 80),Z1599,Z2467,Z3901⟩,⟨Z647,(R u101 Z1894 101),(R Z2855 u115 115),Z3999⟩,⟨(R u91 Z970 91),(R u57 Z2067 57),(R Z3259 u123 123),Z4116⟩⟩,⟨⟨(R Z164 u20 20),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R u62 Z2348 62),Z3715⟩,⟨Z475,(R u101 (R u65 Z1704 65) 101),Z2573,Z3926⟩,⟨(R Z718 u80 80),(R u101 Z1937 101),(R u57 Z2926 57),(R Z4028 u20 20)⟩,⟨(R u85 Z1068 85),(R (R Z2141 u44 44) u58 58),Z3319,Z4135⟩⟩,⟨⟨Z187,(R u85 Z1493 85),Z2392,Z3810⟩,⟨Z502,Z1765,(R u52 Z2659 52),Z3944⟩,⟨(R (R Z775 u75 75) u80 80),(R u101 Z1995 101),(R u121 Z2976 121),Z4079⟩,⟨Z1128,(R (R Z2195 u44 44) u59 59),Z3401,Z4155⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1221,Z2264,Z3564⟩,⟨Z334,(R u96 Z1582 96),Z2429,Z3879⟩,⟨Z606,Z1862,(R Z2803 u126 126),Z3972⟩,⟨Z924,Z2046,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4103⟩⟩,⟨⟨Z87,Z1288,Z2325,Z3661⟩,⟨Z429,(R u96 (R Z1654 u92 92) 96),Z2482,Z3908⟩,⟨Z656,(R u101 Z1901 101),Z2862,Z4009⟩,⟨Z1018,(R u57 Z2080 57),Z3295,Z4121⟩⟩,⟨⟨Z175,(R u28 Z1410 28),Z2366,Z3722⟩,⟨Z486,Z1735,(R Z2591 u116 116),Z3930⟩,⟨Z722,(R u101 Z1941 101),(R u121 Z2932 121),(R Z4033 u20 20)⟩,⟨(R u21 Z1082 21),Z2156,Z3327,Z4140⟩⟩,⟨⟨Z259,(R u62 Z1510 62),Z2401,Z3821⟩,⟨Z506,Z1782,(R u37 (R u21 Z2716 21) 37),Z3951⟩,⟨Z784,(R u101 Z1999 101),(R Z2998 u126 126),Z4083⟩,⟨Z1154,(R (R Z2221 u75 75) u123 123),Z3433,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1225 96),Z2268,Z3582⟩,⟨(R Z352 u69 69),(R u96 (R u91 Z1586 91) 96),Z2435,Z3883⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),(R Z1868 u116 116),Z2814,Z3978⟩,⟨Z928,Z2051,(R (R u62 (R Z3184 u58 58) 62) u64 64),(R Z4107 u115 115)⟩⟩,⟨⟨(R u65 Z117 65),Z1334,(R u62 Z2335 62),Z3668⟩,⟨(R Z455 u75 75),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R Z2487 u80 80),Z3914⟩,⟨(R Z670 u69 69),(R u37 Z1910 37),Z2901,(R Z4020 u20 20)⟩,⟨(R (R Z1039 u92 92) u116 116),(R u121 Z2100 121),(R u96 Z3300 96),(R Z4126 u115 115)⟩⟩,⟨⟨Z179,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R Z2379 u126 126),Z3759⟩,⟨Z492,Z1752,(R Z2620 u59 59),Z3934⟩,⟨Z738,(R u37 Z1961 37),(R u121 Z2940 121),Z4040⟩,⟨(R u85 Z1105 85),Z2166,Z3337,Z4145⟩⟩,⟨⟨Z287,(R Z1521 u32 32),Z2412,Z3833⟩,⟨Z517,Z1796,(R u101 (R u85 Z2746 85) 101),Z3956⟩,⟨Z792,Z2019,(R (R Z3101 u92 92) u123 123),Z4087⟩,⟨(R u85 Z1166 85),Z2252,Z3454,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1180,Z2257,Z3517⟩,⟨(R Z296 u69 69),(R u96 Z1540 96),Z2418,Z3866⟩,⟨(R Z533 u27 27),Z1818,(R u62 Z2770 62),(R Z3963 u20 20)⟩,⟨Z883,Z2028,(R u62 (R u57 Z3111 57) 62),Z4094⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1242 57),Z2276,Z3608⟩,⟨(R Z400 u80 80),(R u91 Z1596 91),(R Z2459 u64 64),Z3897⟩,⟨Z622,(R u101 Z1890 101),Z2829,Z3993⟩,⟨Z936,Z2058,(R (R Z3236 u59 59) u64 64),Z4113⟩⟩,⟨⟨Z141,(R Z1340 u92 92),Z2344,Z3710⟩,⟨Z471,(R u101 (R u65 Z1692 65) 101),(R u52 Z2553 52),Z3920⟩,⟨Z697,(R u101 Z1934 101),(R Z2911 u116 116),(R Z4025 u20 20)⟩,⟨(R u85 Z1060 85),(R (R Z2138 u44 44) u58 58),(R Z3311 u126 126),Z4132⟩⟩,⟨⟨Z184,(R u85 Z1487 85),Z2388,Z3780⟩,⟨Z499,Z1760,(R u52 Z2653 52),Z3940⟩,⟨(R (R Z772 u75 75) u80 80),(R u101 Z1986 101),(R (R u121 Z2945 121) u123 123),Z4046⟩,⟨(R u85 Z1110 85),(R (R Z2191 u44 44) u59 59),Z3372,(R Z4151 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1216 96),Z2261,Z3525⟩,⟨Z319,Z1573,Z2425,Z3875⟩,⟨(R u28 Z571 28),Z1851,Z2792,Z3969⟩,⟨Z921,Z2043,(R u121 Z3144 121),Z4098⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1271 121),(R u101 Z2313 101),Z3635⟩,⟨(R Z405 u80 80),(R u96 Z1636 96),Z2469,Z3905⟩,⟨Z648,(R u101 Z1895 101),(R Z2858 u115 115),Z4001⟩,⟨(R u91 Z979 91),(R u57 Z2070 57),(R Z3260 u123 123),(R Z4117 u115 115)⟩⟩,⟨⟨Z172,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2356,Z3716⟩,⟨Z478,Z1712,(R Z2588 u116 116),Z3927⟩,⟨(R Z719 u80 80),(R u101 Z1938 101),(R u57 Z2928 57),(R Z4029 u20 20)⟩,⟨(R u85 Z1073 85),(R Z2142 u58 58),Z3321,Z4136⟩⟩,⟨⟨Z188,Z1496,Z2394,Z3816⟩,⟨Z503,Z1770,(R u52 Z2661 52),Z3948⟩,⟨(R Z776 u75 75),(R u101 Z1996 101),(R u121 Z2980 121),Z4080⟩,⟨(R u21 Z1131 21),(R Z2217 u123 123),Z3412,Z4156⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1222 96),Z2265,Z3566⟩,⟨Z335,(R u96 Z1583 96),Z2431,Z3880⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R Z1865 u116 116),(R Z2804 u126 126),Z3973⟩,⟨Z925,Z2048,(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4104⟩⟩,⟨⟨Z88,Z1294,Z2329,Z3663⟩,⟨(R u65 Z437 65),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R Z2483 u80 80),Z3910⟩,⟨Z657,(R u101 (R Z1904 u69 69) 101),(R u52 Z2865 52),Z4011⟩,⟨Z1027,Z2086,Z3296,Z4123⟩⟩,⟨⟨Z176,(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),Z2368,Z3724⟩,⟨Z488,Z1749,Z2592,Z3931⟩,⟨(R Z723 u80 80),Z1958,(R u121 Z2933 121),Z4037⟩,⟨(R u21 Z1085 21),Z2162,Z3328,(R Z4141 u115 115)⟩⟩,⟨⟨Z262,(R u62 Z1518 62),Z2402,Z3823⟩,⟨Z508,Z1785,(R u101 (R u85 Z2736 85) 101),Z3952⟩,⟨Z786,(R u101 Z2000 101),Z3052,Z4084⟩,⟨(R u85 Z1156 85),(R (R Z2222 u75 75) u123 123),Z3434,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u96 Z1226 96),Z2269,Z3583⟩,⟨Z353,(R u96 Z1587 96),Z2450,Z3885⟩,⟨(R (R Z617 u80 80) u92 92),(R Z1869 u116 116),Z2815,Z3980⟩,⟨Z929,Z2052,Z3211,Z4108⟩⟩,⟨⟨(R u65 Z118 65),(R Z1335 u92 92),Z2340,Z3670⟩,⟨Z459,Z1659,(R u57 Z2490 57),Z3915⟩,⟨Z671,(R u37 Z1911 37),(R Z2907 u116 116),(R Z4021 u20 20)⟩,⟨(R (R Z1040 u92 92) u116 116),(R u121 Z2102 121),Z3307,Z4127⟩⟩,⟨⟨Z180,(R u21 Z1449 21),Z2382,Z3760⟩,⟨Z495,Z1753,(R u52 Z2648 52),Z3935⟩,⟨Z741,(R u37 Z1962 37),(R u121 Z2941 121),Z4041⟩,⟨(R u85 Z1106 85),Z2167,Z3339,Z4147⟩⟩,⟨⟨Z288,(R u96 Z1527 96),Z2413,Z3835⟩,⟨Z519,Z1798,Z2753,Z3957⟩,⟨Z795,Z2020,(R (R (R Z3102 u92 92) u116 116) u123 123),Z4088⟩,⟨(R u85 Z1167 85),Z2253,Z3458,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1204 u20 20) u32 32),Z2258,Z3519⟩,⟨(R Z298 u69 69),(R Z1551 u126 126),Z2420,Z3868⟩,⟨Z565,(R u52 Z1824 52),(R u62 Z2771 62),Z3964⟩,⟨Z903,Z2029,(R u62 (R u57 Z3112 57) 62),Z4095⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1245 57),(R u37 Z2291 37),Z3613⟩,⟨(R Z401 u80 80),(R u91 Z1597 91),(R (R Z2460 u44 44) u64 64),Z3898⟩,⟨(R Z644 u5 5),(R u101 Z1891 101),Z2840,Z3995⟩,⟨(R u91 Z967 91),Z2059,(R Z3237 u59 59),Z4114⟩⟩,⟨⟨Z152,(R u91 Z1378 91),(R u62 Z2345 62),Z3712⟩,⟨Z472,(R u101 (R u65 Z1698 65) 101),(R u52 Z2554 52),(R Z3922 u20 20)⟩,⟨Z715,(R u101 Z1935 101),(R u57 Z2924 57),(R Z4026 u20 20)⟩,⟨(R u85 Z1062 85),(R Z2139 u44 44),Z3317,Z4133⟩⟩,⟨⟨Z185,(R u85 Z1488 85),Z2389,Z3784⟩,⟨Z500,Z1761,(R u52 Z2655 52),Z3941⟩,⟨(R (R Z773 u75 75) u80 80),(R u101 Z1987 101),(R u121 Z2974 121),Z4047⟩,⟨(R u85 Z1111 85),(R (R Z2193 u44 44) u59 59),Z3380,(R Z4153 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1217 96),Z2262,Z3536⟩,⟨Z331,(R (R Z1574 u27 27) u32 32),Z2427,Z3876⟩,⟨(R u28 Z577 28),Z1853,Z2795,Z3970⟩,⟨Z922,Z2044,(R Z3155 u126 126),Z4101⟩⟩,⟨⟨(R u65 Z69 65),(R u121 (R u91 Z1274 91) 121),(R u101 Z2317 101),Z3641⟩,⟨Z406,(R u96 Z1641 96),Z2473,Z3906⟩,⟨Z650,(R u101 Z1896 101),Z2859,(R Z4003 u115 115)⟩,⟨(R (R Z985 u81 81) u115 115),(R u57 Z2074 57),(R Z3262 u123 123),Z4119⟩⟩,⟨⟨Z173,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2359,Z3718⟩,⟨Z479,Z1723,(R Z2589 u116 116),Z3928⟩,⟨(R Z720 u80 80),(R u101 Z1939 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4030 u20 20)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2143 u44 44) u58 58),Z3322,Z4137⟩⟩,⟨⟨Z189,Z1500,Z2395,Z3817⟩,⟨Z504,Z1773,(R u52 Z2664 52),Z3949⟩,⟨Z778,(R u101 Z1997 101),(R u121 Z2981 121),Z4081⟩,⟨(R u21 Z1133 21),(R (R Z2219 u75 75) u123 123),Z3424,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 Z1223 96),Z2266,Z3569⟩,⟨Z344,(R u96 (R u91 Z1584 91) 96),Z2432,Z3881⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z1866,Z2806,(R Z3974 u115 115)⟩,⟨Z926,Z2049,(R (R u62 (R Z3181 u58 58) 62) u64 64),Z4105⟩⟩,⟨⟨(R u1 Z103 1),(R u28 Z1300 28),Z2330,Z3665⟩,⟨(R u65 Z440 65),(R u96 (R Z1656 u80 80) 96),(R Z2484 u80 80),(R Z3911 u115 115)⟩,⟨(R Z668 u69 69),(R u37 Z1907 37),(R u52 Z2871 52),Z4015⟩,⟨(R Z1036 u92 92),(R u121 Z2093 121),(R u96 Z3297 96),Z4124⟩⟩,⟨⟨Z177,(R (R u28 (R (R Z1416 u20 20) u27 27) 28) u32 32),Z2370,Z3756⟩,⟨Z489,Z1750,(R Z2593 u116 116),Z3932⟩,⟨Z724,(R u37 Z1959 37),(R u121 Z2934 121),Z4038⟩,⟨(R u85 Z1103 85),Z2164,Z3331,Z4143⟩⟩,⟨⟨(R Z270 u5 5),(R u62 Z1519 62),Z2409,Z3825⟩,⟨Z511,Z1787,(R u101 (R u85 Z2742 85) 101),Z3953⟩,⟨Z788,Z2011,(R (R Z3099 u116 116) u123 123),Z4085⟩,⟨(R u85 Z1157 85),Z2250,Z3439,Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1227,Z2270,Z3586⟩,⟨Z375,(R u96 Z1588 96),(R (R Z2456 u44 44) u64 64),Z3886⟩,⟨Z618,(R Z1870 u116 116),Z2823,(R Z3981 u20 20)⟩,⟨(R Z930 u81 81),Z2054,(R (R Z3232 u59 59) u64 64),Z4109⟩⟩,⟨⟨(R u65 Z126 65),(R Z1336 u92 92),(R u62 Z2341 62),Z3703⟩,⟨Z462,(R u37 (R u1 Z1666 1) 37),(R (R Z2537 u81 81) u115 115),Z3917⟩,⟨Z683,(R u37 Z1915 37),(R Z2908 u116 116),(R Z4022 u20 20)⟩,⟨(R (R Z1041 u92 92) u116 116),(R u121 Z2106 121),(R u96 Z3308 96),Z4128⟩⟩,⟨⟨Z181,(R u21 Z1461 21),Z2383,Z3762⟩,⟨Z496,Z1754,(R u52 Z2649 52),Z3936⟩,⟨Z747,(R u37 Z1969 37),(R u121 Z2942 121),Z4042⟩,⟨(R u85 Z1107 85),Z2168,Z3341,(R Z4148 u115 115)⟩⟩,⟨⟨Z289,(R u96 Z1529 96),Z2414,Z3840⟩,⟨Z521,Z1800,(R u62 Z2764 62),Z3958⟩,⟨(R u21 (R u1 Z836 1) 21),Z2022,(R (R (R Z3103 u92 92) u116 116) u123 123),(R Z4089 u115 115)⟩,⟨(R u85 Z1168 85),Z2254,Z3467,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
