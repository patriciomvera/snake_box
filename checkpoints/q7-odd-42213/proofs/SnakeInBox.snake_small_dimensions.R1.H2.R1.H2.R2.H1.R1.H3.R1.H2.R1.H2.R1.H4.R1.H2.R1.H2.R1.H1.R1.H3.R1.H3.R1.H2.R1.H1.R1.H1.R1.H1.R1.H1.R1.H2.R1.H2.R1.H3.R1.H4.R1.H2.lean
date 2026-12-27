import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2581228 : Store4 := (node (node (node (node (node (lf 57349) (lf 35738222026805) (lf 123709890896033) (lf 3178861)) (node (lf 10182981059645083369476) (lf 811075) (lf 2056427) (lf 116559507521576)) (node (lf 56628540137479) (lf 7315497029) (lf 16712130791) (lf 136352864600136)) (node (lf 16040468655) (lf 1098999269653364884) (lf 3293461) (lf 16040468655))) (node (node (lf 13221568645) (lf 106115557138605) (lf 1099008067021340836) (lf 9664118800)) (node (lf 1827007) (lf 14295867589) (lf 140203773452495) (lf 126455917625396)) (node (lf 468400752277372936) (lf 7449862223) (lf 17114816699) (lf 15033262176)) (node (lf 11879702697) (lf 14832853147) (lf 3326247) (lf 11879702697))) (node (node (lf 9731907717) (lf 11732696719620923899950) (lf 9076870067985174806694) (lf 1597468)) (node (lf 15100813457) (lf 1646665) (lf 1153052362329948336) (lf 13087801408)) (node (lf 1532077) (lf 53331750363153) (lf 9445881521099734106302) (lf 1532077)) (node (lf 3959873587) (lf 105180088500219139439820828) (lf 3350935) (lf 3959873587))) (node (node (lf 7674566190327676371080) (lf 35738289045536) (lf 1908905) (lf 1597603)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 2023651) (lf 15033983072)) (node (lf 15906250925) (lf 8265082710607389065360) (lf 3187075) (lf 15906250925)) (node (lf 1098981675319574676) (lf 140202833862875) (lf 3342667) (lf 1098981675319574676)))) (node (node (node (lf 1597573) (lf 4094124061) (lf 9445746397716005126304) (lf 3342701)) (node (lf 117110136283269) (lf 1859779) (lf 1941677) (lf 11275165736)) (node (lf 95668787273890) (lf 15906513101) (lf 1153058410315284712) (lf 126458065109076)) (node (lf 8781505959783715618958) (lf 52232641470535) (lf 3211553) (lf 8781505959783715618958))) (node (node (lf 13221666949) (lf 105565801316524) (lf 61029808365607) (lf 9664380944)) (node (lf 53328528777233) (lf 47834058006599) (lf 16040960209) (lf 139650057355316)) (node (lf 128104984289417) (lf 14027448519) (lf 8188166204) (lf 15435915366)) (node (lf 97318390276241) (lf 53332555816989) (lf 3260715) (lf 97318390276241))) (node (node (lf 13490069641) (lf 12953575599) (lf 57731273269289) (lf 15033171996)) (node (lf 417827) (lf 468414498119122952) (lf 1007699) (lf 123158187999296)) (node (lf 1532067) (lf 14027448521) (lf 9408965512754617893054) (lf 1532067)) (node (lf 1482805) (lf 123160135155916) (lf 3293509) (lf 1482805))) (node (node (lf 3422724115) (lf 141300197728433) (lf 16712016073) (lf 15033720928)) (node (lf 11342749829) (lf 1925325) (lf 2056403) (lf 1597547)) (node (lf 8707709976289488437388) (lf 5704933395) (lf 3260675) (lf 8707709976289488437388)) (node (lf 34638307680295) (lf 17114603743) (lf 3178845) (lf 34638307680295)))) (node (node (node (lf 2483101701) (lf 4362575917) (lf 1892579) (lf 3309935)) (node (lf 33537319477275) (lf 46734143692805) (lf 69826438291503) (lf 12080037940)) (node (lf 22542605918217) (lf 14832738445) (lf 140754200461544) (lf 139652204838996)) (node (lf 35737416622097) (lf 6308945990) (lf 3195173) (lf 35737416622097))) (node (node (lf 4765048839) (lf 35738356211759) (lf 495453140528414758) (lf 136349106503696)) (node (lf 1297089471455658000) (lf 56629748359175) (lf 16040730801) (lf 14227767350)) (node (lf 1044928033423917192) (lf 13893165199) (lf 2089087) (lf 16643981419)) (node (lf 12953460905) (lf 6510321749) (lf 3277107) (lf 12953460905))) (node (node (lf 9887797121271134789636) (lf 17114325167) (lf 16712016103) (lf 16643981340)) (node (lf 1466531) (lf 8560226109437932765320) (lf 679987) (lf 136352327729216)) (node (lf 3288703013) (lf 123709085556937) (lf 17249067233) (lf 3288703013)) (node (lf 33538661720085) (lf 69825498701915) (lf 3227975) (lf 33538661720085))) (node (node (lf 46731190509587) (lf 1153027620231151776) (lf 1925227) (lf 16644333688)) (node (lf 1368103) (lf 1794243) (lf 1728691) (lf 17046683715)) (node (lf 7449485359) (lf 1744981) (lf 3178761) (lf 7449485359)) (node (lf 4161200166) (lf 53332690051153) (lf 3318163) (lf 4161200166)))) (node (node (node (lf 4630814725) (lf 4094074909) (lf 1099008067021586596) (lf 3219847)) (node (lf 51131384602653) (lf 13758963909) (lf 16040911055) (lf 109963242962996)) (node (lf 57727649128485) (lf 7449747535) (lf 1007675) (lf 1925206)) (node (lf 35737416572945) (lf 8255168603) (lf 3326245) (lf 35737416572945))) (node (node (lf 40134925950983) (lf 69823216672815) (lf 9076870068535266394278) (lf 12080021532)) (node (lf 1843361) (lf 98531217821735768159698950) (lf 17248886961) (lf 876598)) (node (lf 483373) (lf 53331750412361) (lf 69827176546366) (lf 139654620758136)) (node (lf 1466419) (lf 6510321693) (lf 3244351) (lf 1466419))) (node (node (lf 11745239183) (lf 35738356162593) (lf 15638257833) (lf 442403)) (node (lf 24741763391493) (lf 647245) (lf 2007267) (lf 14228676692)) (node (lf 7315234853) (lf 14027432081) (lf 17249018049) (lf 7315234853)) (node (lf 270245118056103956) (lf 69825364451415) (lf 3162443) (lf 270245118056103956))) (node (node (lf 46732801187861) (lf 1597507) (lf 1007723) (lf 105564391079976)) (node (lf 30239321546759) (lf 5436448837) (lf 2007253) (lf 123158724870216)) (node (lf 4228243471) (lf 46734747664404) (lf 3178765) (lf 4228243471)) (node (lf 4501284810151336230938) (lf 53332622934048) (lf 3228003) (lf 4501284810151336230938))))) (node (node (node (node (lf 155655) (lf 4362575931) (lf 1153045214564942032) (lf 3195245)) (node (lf 12147925125) (lf 1614019) (lf 1941613) (lf 11274993704)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 17114783975) (lf 139651399532616)) (node (lf 12819226791) (lf 1098995421161226388) (lf 3326229) (lf 12819226791))) (node (node (lf 11074117765) (lf 105565801365684) (lf 1892455) (lf 105562780467216)) (node (lf 999903581619568782) (lf 14295801989) (lf 140203773452463) (lf 12080472116)) (node (lf 468400752277356552) (lf 6375989263) (lf 8255283293) (lf 15772418144)) (node (lf 106114751783057) (lf 14698569883) (lf 3162411) (lf 106114751783057))) (node (node (lf 11342520453) (lf 11732696719070832541742) (lf 1908841) (lf 13422362652)) (node (lf 15101075617) (lf 57729259987013) (lf 1153052362061512880) (lf 109964048269376)) (node (lf 1925293) (lf 12396576851988690042896) (lf 9445881521099733975230) (lf 1925293)) (node (lf 3691405331) (lf 123709890978005) (lf 3178821) (lf 3691405331))) (node (node (lf 7674638256168252850316) (lf 35738154827808) (lf 16712016073) (lf 13423108168)) (node (lf 11611218085) (lf 1695949) (lf 2023635) (lf 15435874371)) (node (lf 12684992677) (lf 1728595) (lf 3195139) (lf 12684992677)) (node (lf 1098977826827436180) (lf 15101321435) (lf 3178833) (lf 1098977826827436180)))) (node (node (node (lf 13020446852) (lf 35738221977645) (lf 1153045214564843680) (lf 3211631)) (node (lf 10738630792) (lf 1613893) (lf 15906480301) (lf 15771959336)) (node (lf 126455515504802) (lf 14832738501) (lf 140754200477940) (lf 14227955796)) (node (lf 1450033) (lf 51682885648454) (lf 3244321) (lf 1450033))) (node (node (lf 13221798021) (lf 1564735) (lf 56631493189671) (lf 123154966773776)) (node (lf 53330676293661) (lf 56630151028807) (lf 16040960177) (lf 12885426230)) (node (lf 792726454291169416) (lf 14966989007) (lf 8188035132) (lf 15772467302)) (node (lf 11879686313) (lf 6241869909) (lf 3309867) (lf 11879686313))) (node (node (lf 110512261177481) (lf 140200686117039) (lf 66527500509225) (lf 15435874332)) (node (lf 811043) (lf 468418346611163144) (lf 1007667) (lf 126456722931776)) (node (lf 1925307) (lf 15101206735) (lf 17249067257) (lf 1925307)) (node (lf 33538661834789) (lf 123160135106764) (lf 3342661) (lf 33538661834789))) (node (node (lf 5570207763) (lf 141300197728417) (lf 16712016041) (lf 15436374118)) (node (lf 12148121765) (lf 1695939) (lf 2056371) (lf 1925315)) (node (lf 1433647) (lf 6107619411) (lf 3293443) (lf 1433647)) (node (lf 34088551858214) (lf 17114587355) (lf 3211615) (lf 34088551858214)))) (node (node (node (lf 4630585349) (lf 4362575901) (lf 15637979301) (lf 3342703)) (node (lf 51129237069845) (lf 11953832472922519257092) (lf 13503516619794991923246) (lf 105565196386356)) (node (lf 57727112241189) (lf 1695823) (lf 2056315) (lf 15033172054)) (node (lf 35737416605737) (lf 1794139) (lf 3227941) (lf 35737416605737))) (node (node (lf 1122313) (lf 69823350956087) (lf 468430992672604198) (lf 139647641436176)) (node (lf 1297089473536073756) (lf 56630687948871) (lf 17248919761) (lf 704566)) (node (lf 1044931881915957384) (lf 16040845519) (lf 69827243532351) (lf 16644923512)) (node (lf 11879653521) (lf 53332555767837) (lf 3178813) (lf 11879653521))) (node (node (lf 95117487743109) (lf 1144019871287689390) (lf 15638257865) (lf 17046683676)) (node (lf 1859747) (lf 1044945627757707400) (lf 67076786634802) (lf 139650862661696)) (node (lf 4094042157) (lf 14027432137) (lf 17249067201) (lf 4094042157)) (node (lf 32988906012708) (lf 53332690001999) (lf 3260743) (lf 32988906012708))) (node (node (lf 46732801122323) (lf 9445602264933595480224) (lf 893035) (lf 17046986878)) (node (lf 30239724216359) (lf 1925339) (lf 2040053) (lf 17047249022)) (node (lf 4228243495) (lf 51132995510293) (lf 3211529) (lf 4228243495)) (node (lf 4228358203) (lf 53332690051105) (lf 3342687) (lf 4228358203)))) (node (node (node (lf 9463472261) (lf 4094009373) (lf 1062977070576468132) (lf 10939924496)) (node (lf 51131384569877) (lf 14295834821) (lf 16040911023) (lf 116560312827956)) (node (lf 216195324652584968) (lf 6375989319) (lf 8523833435) (lf 16643981398)) (node (lf 11215908654132681342992) (lf 4501428942933745877018) (lf 3211559) (lf 11215908654132681342992))) (node (node (lf 40134925950981) (lf 11732417495893935570990) (lf 8781695141208057757862) (lf 442396)) (node (lf 12953329809) (lf 127007486189767) (lf 1153052362330144976) (lf 1925174)) (node (lf 483375) (lf 53331750395977) (lf 69827176415294) (lf 483375)) (node (lf 3691421747) (lf 6241820749) (lf 3277119) (lf 3691421747))) (node (node (lf 13892722831) (lf 35738221944865) (lf 136904835915977) (lf 1335350)) (node (lf 29139809902597) (lf 745549) (lf 2007251) (lf 704579)) (node (lf 7315365933) (lf 15101206729) (lf 141303956119745) (lf 7315365933)) (node (lf 32988905898004) (lf 69825364418639) (lf 3195211) (lf 32988905898004))) (node (node (lf 46732801122309) (lf 565315) (lf 1941739) (lf 11274838056)) (node (lf 56628540153895) (lf 6241787981) (lf 2007221) (lf 126457259802696)) (node (lf 7449600047) (lf 50583239688212) (lf 3178773) (lf 7449600047)) (node (lf 12819341499) (lf 53332622835744) (lf 3309923) (lf 12819341499))))) (node (node (node (node (lf 9518817198302440767492) (lf 33539064504349) (lf 1013431976714698912) (lf 3244397)) (node (lf 14295408773) (lf 1630403) (lf 1639370194860736556) (lf 123156577386536)) (node (lf 88859811120685952352403462) (lf 14027432133) (lf 2039929) (lf 14227783764)) (node (lf 11745419407) (lf 9003002017000365523092) (lf 3293467) (lf 11745419407))) (node (node (lf 13221601413) (lf 105565801365676) (lf 61029942616135) (lf 13087408144)) (node (lf 1318945) (lf 7822338331541218279556) (lf 140203773255855) (lf 15772057652)) (node (lf 128104984289447) (lf 7449731087) (lf 8255152189) (lf 136354475212896)) (node (lf 12953460911) (lf 1810525) (lf 3195179) (lf 12953460911))) (node (node (lf 13490004101) (lf 12953575611) (lf 66527500755017) (lf 14227767324)) (node (lf 303139) (lf 40136939708425) (lf 1153051262549885104) (lf 116561118134336)) (node (lf 1433763) (lf 12396644407632502292496) (lf 9445881521099197104318) (lf 1433763)) (node (lf 92484965266054652776169490) (lf 123709890928845) (lf 3195205) (lf 92484965266054652776169490))) (node (node (lf 7674638256168252850312) (lf 106115691421873) (lf 16712016041) (lf 14228414548)) (node (lf 99517145063557) (lf 1679555) (lf 2023603) (lf 15436636262)) (node (lf 11611185293) (lf 5839167571) (lf 3227907) (lf 11611185293)) (node (lf 9002857884217955877012) (lf 140202833862863) (lf 3211601) (lf 9002857884217955877012)))) (node (node (node (lf 1089541) (lf 35738221977629) (lf 1153045214430625952) (lf 3244399)) (node (lf 1270046982634954770) (lf 46734412161093) (lf 1957999) (lf 136350717116456)) (node (lf 1384489) (lf 15906480325) (lf 136905708437736) (lf 15772319828)) (node (lf 35737416622121) (lf 6308946002) (lf 3293473) (lf 35737416622121))) (node (node (lf 2617319431) (lf 35738356244535) (lf 61029808136231) (lf 126453501706256)) (node (lf 53330676293649) (lf 56630687899719) (lf 17248936169) (lf 1597494)) (node (lf 1044931881915957412) (lf 14966972615) (lf 67077457805372) (lf 136354877866086)) (node (lf 106114751766673) (lf 6241869853) (lf 3326251) (lf 106114751766673))) (node (node (lf 13490266249) (lf 17114341567) (lf 1621353597059530792) (lf 876572)) (node (lf 1351843) (lf 468418346611146760) (lf 811091) (lf 12885778496)) (node (lf 1053944579064430754) (lf 123709085573265) (lf 141304358969569) (lf 1053944579064430754)) (node (lf 33538661834773) (lf 1826911) (lf 3162439) (lf 33538661834773))) (node (node (lf 1220629) (lf 869299194305052832) (lf 15638012073) (lf 1335403)) (node (lf 12148056197) (lf 1794255) (lf 1859795) (lf 16643981379)) (node (lf 3288719399) (lf 5839151123) (lf 3326211) (lf 3288719399)) (node (lf 4161200178) (lf 17114587343) (lf 3277151) (lf 4161200178)))) (node (node (node (lf 2483200005) (lf 33538661785629) (lf 15906414757) (lf 3252619)) (node (lf 33537319477269) (lf 11953868503918561476612) (lf 13503584176538449985582) (lf 12080144436)) (node (lf 57727649128487) (lf 5436465223) (lf 1040507) (lf 15435874390)) (node (lf 26941055115281) (lf 6376104027) (lf 3260709) (lf 26941055115281))) (node (node (lf 22541129293831) (lf 69823350956079) (lf 495453140528185382) (lf 1335324)) (node (lf 1319057) (lf 56630687883271) (lf 17248919729) (lf 15033172022)) (node (lf 1044931881915941000) (lf 8781650092566125265038) (lf 69826438225983) (lf 17046683755)) (node (lf 12953460881) (lf 6510321741) (lf 3195197) (lf 12953460881))) (node (node (lf 112709673787525) (lf 1581121) (lf 15638257833) (lf 11275624488)) (node (lf 1351717) (lf 1044949476249747592) (lf 2023669) (lf 13423370312)) (node (lf 7315267629) (lf 15101206733) (lf 141304358772929) (lf 7315267629)) (node (lf 32988906012692) (lf 69825498701911) (lf 3293511) (lf 32988906012692))) (node (node (lf 29139004465157) (lf 1153027620231053472) (lf 909419) (lf 98967321215016)) (node (lf 25841275035655) (lf 1053962173398220994) (lf 16712114389) (lf 116561655005256)) (node (lf 3154436111) (lf 50583239802948) (lf 3293449) (lf 3154436111)) (node (lf 4094124083) (lf 53332689952801) (lf 3162467) (lf 4094124083)))) (node (node (node (lf 10000343173) (lf 95507501207548606221221916) (lf 1099005867595432100) (lf 92368640737296)) (node (lf 1269903) (lf 117111478853765) (lf 17114718415) (lf 12080300084)) (node (lf 468400752277372964) (lf 7449731143) (lf 8523833403) (lf 17046683734)) (node (lf 106114751783081) (lf 14967087323) (lf 3227943) (lf 106114751783081))) (node (node (lf 40134926016521) (lf 11732696719620923932726) (lf 9076843046387410583718) (lf 12885426204)) (node (lf 15101075617) (lf 113263121064130) (lf 1153052362330144944) (lf 16643981366)) (node (lf 10994736881380318609442) (lf 44535388905489) (lf 69826371108926) (lf 10994736881380318609442)) (node (lf 3959857203) (lf 6241820701) (lf 3309887) (lf 3959857203))) (node (node (lf 1187857) (lf 35738289143856) (lf 2040041) (lf 12886237248)) (node (lf 10773096719422698307588) (lf 745551) (lf 2007219) (lf 1597526)) (node (lf 11879686309) (lf 14027399313) (lf 17248821441) (lf 11879686309)) (node (lf 846776247694688404) (lf 12913153249393756520526) (lf 3244363) (lf 846776247694688404))) (node (node (lf 10182836931262867980292) (lf 581699) (lf 1958123) (lf 13087604776)) (node (lf 56627600613383) (lf 7315529805) (lf 16443416757) (lf 13422649416)) (node (lf 4058562945784431820814) (lf 1098999269653364932) (lf 3227925) (lf 4058562945784431820814)) (node (lf 9224227824150620029082) (lf 53332488618016) (lf 3342691) (lf 9224227824150620029082))))) (node (node (node (node (lf 1335429) (lf 4094124085) (lf 1153045214564941984) (lf 3309933)) (node (lf 14295670933) (lf 1728707) (lf 1941709) (lf 126455112319016)) (node (lf 127005338443943) (lf 14832771277) (lf 1153058410315284712) (lf 123159530176596)) (node (lf 16040583343) (lf 1098999269653250196) (lf 3178785) (lf 16040583343))) (node (node (lf 11074183301) (lf 103916332548268) (lf 61029808365639) (lf 116557896908816)) (node (lf 35736342732817) (lf 1630279) (lf 17248936173) (lf 136351522422836)) (node (lf 128104447385737) (lf 4058707078566841466894) (lf 8188166236) (lf 139653010145376)) (node (lf 106114751766697) (lf 6510321755) (lf 3244331) (lf 106114751766697))) (node (node (lf 11342585993) (lf 140200686117051) (lf 66527500754985) (lf 704540)) (node (lf 319523) (lf 468418346611163204) (lf 1007715) (lf 12885606464)) (node (lf 1925295) (lf 123709085573321) (lf 9445881518900173848766) (lf 1925295)) (node (lf 12550840499) (lf 123160135155924) (lf 3227973) (lf 12550840499))) (node (node (lf 7674638256168252833928) (lf 106115691323553) (lf 15638012073) (lf 1335382)) (node (lf 12148088997) (lf 1794253) (lf 2056419) (lf 1925187)) (node (lf 15906218149) (lf 6107603027) (lf 3252619) (lf 15906218149)) (node (lf 1098981675319459988) (lf 15101321423) (lf 3293521) (lf 1098981675319459988)))) (node (node (node (lf 1409359877) (lf 4362575925) (lf 13060772241828601151522) (lf 3285391)) (node (lf 14631256219) (lf 42336097181701) (lf 69826438291535) (lf 139649252048936)) (node (lf 26940786663461) (lf 13758931085) (lf 140754200477928) (lf 136353669906516)) (node (lf 26941189333009) (lf 5839142982) (lf 3178789) (lf 26941189333009))) (node (node (lf 4764803079) (lf 69823350956091) (lf 495453140528414790) (lf 15771762704)) (node (lf 1297071879269613584) (lf 47833655336967) (lf 17248936145) (lf 13422362678)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 7248511036) (lf 139653412798566)) (node (lf 12953460909) (lf 53332555767885) (lf 3178801) (lf 12953460909))) (node (node (lf 900812294115631236) (lf 17114325179) (lf 1908967) (lf 1925148)) (node (lf 1368227) (lf 1044949476249747652) (lf 811059) (lf 15772155968)) (node (lf 1417261) (lf 14027448465) (lf 141304358969537) (lf 1417261)) (node (lf 29140480991253) (lf 53332690034775) (lf 3211591) (lf 29140480991253))) (node (node (lf 29139004465171) (lf 1153027620231151792) (lf 136904835670185) (lf 1925283)) (node (lf 6641602578041397330052) (lf 1925327) (lf 1859763) (lf 16644595832)) (node (lf 4228259887) (lf 14698586323) (lf 3350935) (lf 4228259887)) (node (lf 3691397158) (lf 1843297) (lf 3293535) (lf 3691397158)))) (node (node (node (lf 4630683653) (lf 4094074925) (lf 1099008067021586628) (lf 3187075)) (node (lf 51129505521685) (lf 117111747322053) (lf 17114718439) (lf 13087703092)) (node (lf 26940786647049) (lf 6376005711) (lf 1007707) (lf 876630)) (node (lf 35737416605713) (lf 6376087635) (lf 3309861) (lf 35737416605713))) (node (node (lf 40133315338247) (lf 69823216705591) (lf 9076870068535266394310) (lf 11274616860)) (node (lf 1581217) (lf 98531217785703672605851654) (lf 17248886993) (lf 15435874358)) (node (lf 385069) (lf 1712209) (lf 69827176546398) (lf 17047576702)) (node (lf 7084346957107568115856) (lf 53332555702301) (lf 3211583) (lf 7084346957107568115856))) (node (node (lf 112161729912964) (lf 35738356260897) (lf 15638257865) (lf 12080930868)) (node (lf 29140078370853) (lf 1044949476249731208) (lf 2056437) (lf 14227767363)) (node (lf 4094009381) (lf 123709085556881) (lf 17249018081) (lf 4094009381)) (node (lf 29140413874196) (lf 69825498701903) (lf 3342663) (lf 29140413874196))) (node (node (lf 46731190509573) (lf 1153027620096835744) (lf 876643) (lf 11274731560)) (node (lf 56628003282983) (lf 1679437) (lf 16712114357) (lf 13422477384)) (node (lf 7449468967) (lf 50583239802900) (lf 3326217) (lf 7449468967)) (node (lf 8254906427) (lf 53332622934096) (lf 3195235) (lf 8254906427)))) (node (node (node (lf 11074084997) (lf 106115557187765) (lf 1099008066618687652) (lf 98965710602256)) (node (lf 1826959) (lf 13490495621) (lf 17114718383) (lf 123157382692916)) (node (lf 468396903785332744) (lf 5302181903) (lf 17114816731) (lf 126458870415456)) (node (lf 97318524493969) (lf 14832853203) (lf 3309863) (lf 97318524493969))) (node (node (lf 9740205138888510980100) (lf 11732696719620923932718) (lf 9076870068535266164902) (lf 548892)) (node (lf 12953329809) (lf 126457663250626) (lf 1071986469257216176) (lf 17046683702)) (node (lf 1417379) (lf 53331750395921) (lf 9445881521099734106334) (lf 1417379)) (node (lf 3557187603) (lf 6241755165) (lf 3326271) (lf 3557187603))) (node (node (lf 2951695242168969052172) (lf 35738289143840) (lf 1908937) (lf 1335363)) (node (lf 10773132750418740527108) (lf 876635) (lf 2056439) (lf 15033172035)) (node (lf 12685025453) (lf 15101206673) (lf 3162371) (lf 12685025453)) (node (lf 1098981675319574692) (lf 12913288357932669026382) (lf 3293515) (lf 1098981675319574692))) (node (node (lf 10182981046450943836164) (lf 680003) (lf 1925347) (lf 109962437656616)) (node (lf 56628540203047) (lf 6241755205) (lf 17114800375) (lf 15772221512)) (node (lf 11879702695) (lf 990909030104334484) (lf 3277077) (lf 11879702695)) (node (lf 1548349) (lf 141302345474257) (lf 3342697) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x79a39dc2ad0715 0x14ea0eec1dd09ba 0xd941c641e78a2a 0x149c26483748e7b) (w 0x91c125814c8e7f 0x1d06264853a848f 0x10cc3a1c4cf03dd 0x1d1e15683908e8b)) (q (w 0x106e20d84d90841 0x4f411c80f303d5 0x159c2c785a701ba 0x142af85650ac2) (w 0x1d2626581ec8843 0x1d2e1f383e305e9 0xdfa3a6c4d10719 0x7b21bfc38709b6))) (q (q (w 0xd941bb43878376 0x22414e83828e9f 0x914124814c8ea3 0x9260438380848b) (w 0x143a3a9c3650715 0x176a287c51109aa 0x13d428345118c32 0x1d5e128814c8eab)) (q (w 0x14da3acc467082d 0x9223adc38b0992 0x8cc29d424989fa 0x1d7e234850e8ebb) (w 0x1d8631c80870c89 0x7aa3b1c1a70299 0x10320bac17902ea 0x6ec0eb417986b6)))) (q (q (q (w 0x1d9e04386748ecb 0x1da635480870e21 0xb842d585f10bbd 0x127c0a6476b827a) (w 0xc943ad476d88fa 0x11bc286431f863e 0x2dc1268274864b 0x4f42b785ac8eb7)) (q (w 0x1dbe3a0838a8b5b 0x1bbe33886ef0015 0x1a4a3b8c4f10709 0x1b123b9c69f0186) (w 0x4c23bac7070186 0xde23bbc0cd019e 0x146c29d477986ca 0x1df626883788ef7))) (q (q (w 0x142a2d5c5ab0279 0xfa4205477f89fe 0xc2c17a47818172 0x102c206832d073a) (w 0x1e160d882748f07 0x1b7633386dd0015 0x1b6636c86650015 0x14aa3c3c2bb0ded)) (q (w 0x10623c4c3b90432 0x294131478b8906 0x1e3e28a852a8f1b 0x14323c8c23303d5) (w 0x83c3c7479389e6 0x1e5e05586448f2b 0x10723ccc1bb03a5 0x8640e9479b8536))))) (q (q (q (q (w 0x1e7e265852a8f3b 0x182a3d0c3d50715 0x124c3d1c2e10a22 0x1e9e265875c8f4b) (w 0x83413147a98f22 0x1eb60dd81ea8f57 0x142d386150ac9 0x1ec624185288f5f)) (q (w 0x7aa3d9c019023d 0xee41fe47b58456 0x1ee607881ee8f6f 0x7823ddc3650f41) (w 0x39c20c47bd83fe 0x15b62b7856c8f7f 0x39c20c84b50269 0x15be036837a896b))) (q (q (w 0x1f062b085c30525 0x149a3e1c2e10bb2 0x8cc3d647c58a2a 0x1f261e6838a8f8f) (w 0xdda3e5c0d50839 0xff23e6c3b300f2 0x122c17a47cf8682 0xa1426184bd0652)) (q (w 0x130c0b084ba8917 0x1f46107825e82c3 0x19123e9c2130c71 0x14840a647d58772) (w 0x1f660dd81ee8faf 0x14223edc33707f9 0x159400247dd89ee 0x13441bb45658ace)))) (q (q (q (w 0x1f7e145837a8acf 0x12123f0c3010a4d 0xb842ec85610c02 0x1f96083814c8fc7) (w 0x7523d7c7af0279 0x6ec0ea47e78996 0xff23f5c20f0fd3 0x169c09e47ed8762)) (q (w 0x1fbe26781ea8b4f 0x1fc61bb84c90a4d 0x5322eec5dd05c1 0x132429547f3843e) (w 0x7823fbc3750feb 0x83432747f982c6 0x1ff6265853a8ff7 0x121d7c3af06e9))) (q (q (w 0x157a2b0c5610abe 0x18ea2afc0050f82 0x12043eb47c18426 0x1ffe1d883f88faf) (w 0x200628f83eb0a91 0x194a401c365071d 0x1c423e6c3650f9a 0x7ba402c1bb0f22)) (q (w 0x1072403c38f09a2 0x13441c748098546 0x20361e483849017 0x1ec2407c3d507f1) (w 0x1e7c0ea47b1841e 0x204e10c81d49023 0xb5a40ac5150f11 0xa6c1be48178536)))))) (q (q (q (q (q (w 0x1a0c1ea868e9033 0x20761dc86389037 0x193a40fc24f0a91 0x1f2c08f48218772) (w 0x208e27a850c8f97 0x15a412c04700c9 0x209e03280630082 0x20a610c807903a9)) (q (w 0x144617085110bd5 0x22a40fc521103d 0x86431e482b809a 0x20be0558638905b) (w 0x78a3f9c2210fe5 0x120c297483181da 0x20960d988249067 0x50611181410451))) (q (q (w 0x864111c3bd0a55 0x20d61de874e8453 0xc2425e483780f2 0x133421748398986) (w 0x68c3f9483b871e 0xdda41ec27504e2 0x164032483f877a 0x1144208843c9083)) (q (w 0x128c0a648438a02 0x14ac28a8738908b 0x21261f48542908f 0x1daa2e2c6190b89) (w 0x10ca425c48f0922 0x3ec21a484d899a 0x21460d28274909f 0x102a429c3510819)))) (q (q (q (w 0x145429b4855879a 0x1a5c352874a90af 0x9dc0d782448e97 0xd2c205485984e2) (w 0x2176209838290b7 0x1e4a42fc3a506fd 0x9d2228c50108a2 0x8843f9824502fe)) (q (w 0x9dc0d6824490c3 0x1640c441ad84e2 0x1fcc43082450346 0xe3a0c4c1ad0442) (w 0x157425e41a3909a 0x218e1de878e90c3 0x7600e801f03b9 0x1bea432c48d086d))) (q (q (w 0x107a37dc44b088e 0x60c08448678906 0x1c241b2871490d3 0x21b641f865090d7) (w 0x2102437c0870705 0x13bc0f1484184d2 0x15b400244d989b2 0x21c628184388adb)) (q (w 0x20c2439c02300cd 0xab41c7483189f6 0x21de22e850e90eb 0x78a43cc2ad0869) (w 0x1f5c2a047f98ff2 0x2f4122827490f7 0x142622e850890fb 0x219243fc1810fad))))) (q (q (q (q (w 0x1e441f4865854e 0x220e01083829103 0x138c26a80850116 0x221e28a8538910b) (w 0x151c2a1849f0fad 0x125c40f87571113 0x6bc13b47578a06 0x137c2a3481f8442)) (q (w 0x33c43444df8a8a 0xafe14282be8a8b 0xa9215ec2850579 0x33c08442a58506) (w 0x42e067810a8213 0x1212077c0cd01dd 0x31c082448588e6 0x40e0638102820b))) (q (q (w 0xa520e2c0c90389 0x9ec149429584f6 0xae613e82b88527 0x125215bc27d056d) (w 0x11d4249449588ea 0x103e23b840e8927 0x37a06ec0c501b9 0x13e43cd40df818a)) (q (w 0x1e6e27c88088a8f 0x1e0a404c4fd10dd 0x50c24547838506 0x6b605d81ac8917) (w 0x212a18fc3db063d 0x2ec0c4484b88ea 0x12d627b84b48313 0x12062c0c50841)))) (q (q (q (w 0x158c00244218ad6 0x162b480048ac7 0x4f22b4c5a30279 0x16a409e456b8b4a) (w 0x7162d881c4827b 0xb822d1c5d905c1 0x177c17045a58bb6 0xb862f082e08b53)) (q (w 0x103a2d8c5f9081d 0x17dc20745d98bfa 0x177e2fd840e8bb7 0x1732207c5f5081d) (w 0x185c2b445cd8c2e 0x168e30b85a28ad3 0x1642207c617081d 0x18642da45918c32))) (q (q (w 0x178630c86028b6b 0x15aa2b1c6190ac5 0x18642d2456b8c32 0x176e30c85da8b4b) (w 0x164a2bec6150af9 0x18542ce45938c2a 0x171e30a85c68b3b 0x16c22e8c6150ba1)) (q (w 0x183c2ca45b18c2a 0x174e30785d28b2b 0x4f2002c60f0009 0x17c42ba413d8c1e) (w 0x16062f885808aeb 0x16322c2c5f10b09 0x17c42e4458d8be2 0x17562f885d48b93))))))) (q (q (q (q (q (q (w 0x17ba2f3c5f10bcd 0x17c421045ef8be2 0x16a62f885a88843 0x16622dfc5c10b7d) (w 0x17042d045998b82 0x15de2e085768b43 0x2a2c1c5c10b05 0xbac00545c18dd6)) (q (w 0xa1e143800a85d7 0x2a141c2830015 0x9e400545f18dd2 0xa16142800a84f3) (w 0x2a144c2890015 0xbc400542e585ca 0x17d633e800a85e3 0x2a2fbc6d50015))) (q (q (w 0x1bcc00545f98d82 0x17f6356800a8bf7 0x2a301c6e50015 0x1a5c005460f8dc2) (w 0x185e312800a8c2b 0xbd2005c6410015 0x2417a46198cc2 0xbd633786188013)) (q (w 0x17c22e0c66f0b81 0x197c13c45f18cda 0xa26069828884f3 0x177a2ecc0cb0bb1) (w 0x32c20745df8196 0x176e06585da881f 0x17d2065c0cb0b61 0x198c2fb45b18caa)))) (q (q (q (w 0x17de32e85f88beb 0x17f22fcc6730bf5 0x19ac30145fb8cb6 0x180e334860e8bfb) (w 0x185a307c6570c29 0x18d400546158c36 0x12d623284b48017 0xe9427688670a5d)) (q (w 0x185e27c837f0706 0x18660df81bd0f5d 0x1bba30dc45f102d 0xb5a312c7330012) (w 0x190622f835b053e 0x71c32dc4890449 0x13640ee81e30832 0x197623080e709f6))) (q (q (w 0x198624383550975 0x14843fc822503c1 0x11b416a467d89d6 0xab4350469786b6) (w 0x125c25e46ad8d32 0xabc2b246c188b2 0x1b561c6839106da 0x1f4a33ec4d70cf9)) (q (w 0xd2c20146e1841e 0xa0c1bf46e587ca 0x122408387d68dd3 0x125c36085410872) (w 0x1b0623084110a06 0x57e26f815f10fd 0x752375c28b0709 0x3f43d746f38efa))))) (q (q (q (q (w 0x8ac13647d381ee 0x1dee1e8877a8ff3 0x47240bc1c303d9 0x4ec1204869820a) (w 0x93435f413b847a 0x90626881ec847b 0x10ca187c30f00ad 0x3e40f7486f81f6)) (q (w 0x1cdc00485f890ff 0x11cc23c85289117 0x16ce2d9821c911b 0x7cc11f813d0b75) (w 0x224623c8526911f 0x824449c5190a55 0x1d4627e8750912b 0x225e0b781710a71))) (q (q (w 0x226613f827b06e9 0x66e0cd85690b5d 0xd0c2d7c5a30bc5 0x226e26784328bc7) (w 0x22760b7816d03e1 0x224244fc16f03d5 0x54c297489188e6 0x228e10188929143)) (q (w 0x8fa452c457097d 0x125c26148a783ee 0x11e423a85369153 0x22b628e853a9157) (w 0x125c26f48af845e 0x115c1ae84be9163 0x22d61ae82d09167 0xb2a45bc22f04bd)))) (q (q (q (w 0xac14148b98672 0x22f600a811e9177 0x1522450c1551141 0x33445d48bf892e) (w 0xe0c18583c89177 0xbe417e873e9183 0x23160ad87e29187 0x1eba463c6130925)) (q (w 0x145c29547af8422 0x22de10188b69193 0x232e0c681930b55 0x233638c80090db9) (w 0x1e3a121c5bb0485 0x139c2a448cf83fe 0x234e457876a91a3 0x7b21b3c36706e9))) (q (q (w 0x91c43d47a78f4e 0x21ee2a981af034a 0x235622b84971071 0x235e2a9849710f6) (w 0xfe246cc0f50241 0x84c29548db8772 0xf442d448dd8772 0xcbc2a448df87ae)) (q (w 0x20f40c387f291c3 0x2ee05d81ad0312 0x5320c3c33f07f9 0x77a0c4c1af034a) (w 0x78a0d6c0d1019a 0x22400541af89d6 0x1e9e11987a6907b 0x141a471c0fb0239)))))) (q (q (q (q (q (w 0x181a472c4ff0a96 0x239e24282930b92 0x23a61bb815b002e 0x7aa475c10b025d) (w 0x23be11888ed81fe 0x10ba478c10103dd 0x1252479c319062a 0x6c03148f58c16)) (q (w 0x83c294401b80ca 0x23de19682bc80c7 0xb9e1e582e7078d 0x15a41e3c6010909) (w 0x23e602b80668797 0x23ee1f383470815 0xe0a47ec54d0efd 0x20c04548ff89ea))) (q (q (w 0x21ea481c0451203 0x106a43dc503092e 0x13cc47e49058906 0x1dfe2a7877e91fb) (w 0xfda483c0410115 0x91c1384909879a 0x7fc419490b903e 0x19fc2228686921b)) (q (w 0x24462a9875a921f 0x1072489c4d90839 0x1cea48ac4d509c2 0x3ac20c484d909a) (w 0x104420c49178912 0x246e15687ba9233 0x140427f86870d1e 0x14262a58508923b)))) (q (q (q (w 0x20c248fc3650e75 0xa6c1bf40898112 0xc7e18f83269243 0xfe2114c5150451) (w 0x98a193c3a7079e 0x102a491c2111142 0xe5c1bb492586b6 0x14542694397872a)) (q (w 0x24a607d81ee924f 0x2262495c21310c5 0x22ec0ee492d8762 0x24c60dd84d2925f) (w 0x18fa499c49f09bd 0x140c45f463f80f2 0x9fc13e838e917f 0x24de15d8436926b))) (q (q (w 0x77249cc5030942 0x125c29f493b81ce 0x24d436d493d8a06 0x25061f284de927f) (w 0x15443c04943893a 0x1e410681d48f03 0x251e00f808a928b 0x185a4a4c16701dd)) (q (w 0x6c43ad494b8536 0x18fc1bc494d8aa6 0x137a31fc27b04fe 0xfb426f494f87d2) (w 0x164c06e4951893a 0x116c280850692a7 0x141e119825e88b7 0x25561c0830b0705))))) (q (q (q (q (w 0x1422460c8c10701 0x13cc472450989e6 0x143a234c46912af 0xf141bf49598ab6) (w 0x25762ab850e92b7 0x1e9a4afc29b082d 0x1b430b496187aa 0x258e0e981d501aa)) (q (w 0x9b24b2c21304c5 0x6ec4094967848a 0xe8c1d0838092d3 0xe8e04389208743) (w 0x25ae1ad80b90819 0x684096818304e9 0x25be053826292db 0x972320c0450c81))) (q (q (w 0x30c20549718466 0x25d611981ec92e7 0x83c0e949778376 0x25ee03687e892f3) (w 0xdd24bec0ab04bd 0x252420b497f8762 0x252626d84ed083a 0x97a4c0c35b05ad)) (q (w 0x13d42854983841a 0x21c27e81e2930b 0x262627d81e2930f 0x1b623a6c74d03dd) (w 0x1b624c5c70d0012 0x71c0ef498d8106 0x6743b1498f81ce 0x1d8e2818436833b)))) (q (q (q (w 0xb824c8c2bd0875 0x1daa4c9c303072a 0x3ba4cac2370472 0x1ec2b649978056) (w 0xec43fb499980e6 0x542b689929337 0x74c29581d50a52 0x186630c81d49327)) (q (w 0xf2a4cec2170a55 0x14ac294830302b2 0x164c43f80dc8797 0x267e2d585a70842) (w 0x74c4d0c1590a5d 0xc41c749a3842e 0x104c40449a583de 0xe943c749a7930e))) (q (q (w 0x1e3c1d282489353 0x26b61ad84be9357 0x7ba4d7c4f103c5 0x31e32c80c9018e) (w 0x137a064c301058d 0xa9232cc48d079a 0x13944c349b1861a 0xf5429b49b39046)) (q (w 0x153c3ee49b58a2a 0x1f761a087b68a9f 0x14a24dbc3b10e9d 0x111c21849b9890a) (w 0x10ec19489909377 0x259e05b8966937b 0x263e27d821f131d 0x207c3f9824710a1)))))))) (q (q (q (q (q (q (q (w 0x1e8c24a48519216 0x10e419782bc9217 0x26fe195840c865f 0x102a4e0c0430115) (w 0x271606089c386be 0x32a2efc2810bbd 0xa042ec40cb8502 0x103e140840e8bb3)) (q (w 0x2632140c2810bb5 0x13fc2a745db810e 0x1b962a886e48a9f 0x1ba24c6c4f91031) (w 0x140c46b49c7810e 0x21462a9885091af 0x10ee21d84e1087d 0x235a21fc4ff0a11))) (q (q (w 0xeec461450985d2 0x235e37d890e9187 0x157a487c5d909a5 0x13944d3455f818e) (w 0x7aa4d3c50b09c6 0x10c24e4c1f303ea 0x1fbe0b8816f0fde 0x1baa4e5c2ad085d)) (q (w 0x1bae1c582c706c6 0x27362d285eb07bd 0x157c17083ab06e9 0x7ba4e7c0c70ada) (w 0x1f841ba49d18386 0x5c3d749d38776 0x31c1bb83750a56 0x15842bd807c8f5f)))) (q (q (q (w 0x54406f49d5818e 0x27662c780de93af 0x22a483c083120d 0xee43c749db8186) (w 0x1364230879a93bb 0x20324efc08701ca 0x13c417282f10506 0x13f407381e301a2)) (q (w 0x2112406c9df010e 0x2116281844108fa 0x277e31780090c29 0x21224dfc9bf080d) (w 0x8442954849849a 0x146c1ec853693c3 0x27963a4853893c7 0x1daa4f3c5d7056d))) (q (q (w 0x27a606383d907b6 0x27ae1fd82fb07f1 0x1f4a425c0c71095 0x31c2b047d3818e) (w 0x1606380048ac3 0x15b22b1c0c70ac5 0x31c2b2456d818e 0x108606384208acb)) (q (w 0x16b22d5c0c70b55 0x31c2d345ad818e 0x15a606385688b4f 0x4f22b5c0c70ad5) (w 0x31c36a413d818e 0x234e06388d28dab 0x232a3b5c0c70ed5 0x31c0cd48cb818e))))) (q (q (q (q (w 0x223e063888e8337 0x18624cac0c71329 0x31c4c94619818e 0xf2e06383ca9327) (w 0x267a4ccc0c71331 0xce43b540c7818e 0x27b621085aa933f 0x1832158c2b10865)) (q (w 0x15c2306c4930aca 0x10842cb49ef8ac2 0x2430149f181ba 0x15b417049f38e46) (w 0x98c11688ca93eb 0x2ac46d49f784be 0x3fc11c87ac93f3 0x13bc26e886693f7))) (q (q (w 0x1f9606787e490cf 0xf062d185e90781 0x74c0ea801513e1 0x14540ea86a88bd3) (w 0xe2a4f8c52b0996 0x17624fec3db0552 0x27fe15682af1332 0x1772121c13d0485)) (q (w 0x124a500c3d3079e 0x1e44084a0382e2 0xa40454a05877a 0xdfa503c2a50042) (w 0x1a2a504c29d010a 0xd6c25d4a0b8362 0xdda506c47b08fa 0x114c4af4a0f8762)))) (q (q (q (w 0x257e23f847b09f2 0x193a508c3d503cd 0xe1c35d4a138432 0x113c21c4a158456) (w 0x286622a8418942f 0x78449784f11011 0x1bfa404c4fd010e 0x20fc327492f92be)) (q (w 0x174415b4a1b80da 0xd9450d4a1d8bba 0x287e06585dc9437 0x1704132801d1201) (w 0x761338a150d4a 0x1c32132c03d0245 0x7aa133c0871436 0xf5439e490181f6))) (q (q (w 0x286e07d8120942b 0x106a480c1bb1201 0x111c5054a21854a 0xa6c27c84169417) (w 0x1bfc511c47f08f6 0x289e2ac8876944b 0x277c0c582650dfd 0xba417982ef036a)) (q (w 0x11ec23f841901aa 0x2a41d983fc9453 0xbbc4f9864f1457 0x288c38682f305d2) (w 0x12ec19b8a29141a 0x277c345847b08fa 0xba417982ef036a 0x28b605483fc9453)))))) (q (q (q (q (q (w 0x484517c0fb0d75 0x117c518c6ff007a 0x277c345818b1452 0xba417982ef036a) (w 0x28a651387331416 0x106406a88e30d75 0x11ec0c58a290972 0x1ccc505868b08fe)) (q (w 0xf5446648e3944e 0xcdc4f983b107ee 0x11f422f84bb141a 0x11ec17982ef05d2) (w 0x12042a087371462 0x1f7c20d4a0d88fa 0x28bc08e80d503a2 0x27cc39b83b10f1e))) (q (q (w 0x28342ae85530972 0x13ec27c86a50e1a 0x1ccc50588e309aa 0x62c0da89df144e) (w 0x11ec17982ef05d2 0x253a00ec68b003a 0x3ec3ec42f388fa 0x238e04289da8fbf)) (q (w 0x724efc4d50831 0x119c511401d8362 0x140c2a04a0b8e1a 0x288e2b689e6941b) (w 0x28a600e844f0e55 0x50c20c8997082d 0x10e24cbc47f08f6 0x265c26a8a318212)))) (q (q (q (w 0x1cac0e481470362 0x265e23e847f003a 0x134a519c0730e19 0x14cc2694a3586da) (w 0x265e5148996946f 0x19bc15e89030509 0x1a92514c0b705de 0x422514ca29132e)) (q (w 0x28e62208437024a 0x1cac23f814708fa 0x26aa51dca29003a 0x140c0f0873703fe) (w 0x21c51d84e309ca 0x1cac4cb86a509fa 0x7fc43149ab803a 0x78403688349477))) (q (q (w 0x1cdc38c864f1476 0x28e426a84e50a06 0x51c23e89970d4a 0x28a400e872b08fe) (w 0x193a00ec9ab0e1a 0x26ae12e89978426 0x1b3c0c586bb0466 0x12ec2a887371453)) (q (w 0x6dc23e847b06be 0x28e60a38143003a 0x1c8c32780ab12c9 0x74367818b1472) (w 0x28e622a8965889e 0x1efa51ec0ab0c9d 0x7aa3dfc47f08f6 0x8ac4d547fd8ffa))))) (q (q (q (q (w 0x11f424085030a92 0x26ae00e86cf0316 0x1cdc51fc23303e1 0x7436780f11356) (w 0x10e426a87be9357 0x259423f847d1356 0x62c3fd825c9357 0x1522520c01d0d9e)) (q (w 0x8ac11987370a06 0x1a92521c47d0902 0x1b3c52189ab1482 0x1aec4b28455003a) (w 0x1cdc119876e9357 0x1ea439b476f8a06 0x23de47b89aa8f53 0x28e623e8a390875))) (q (q (w 0x3c409287630f51 0x11fc23e86bb1472 0xf344b2801d0d9e 0xf343a641259356) (w 0x1aec4d580f10e32 0x1ea43b784388f53 0x23dc22b87190d76 0x26ac1e68125054e)) (q (w 0x74367847f08fa 0x1dbe0d9862e824b 0x3540e981bb0d75 0x1c34502864e8f53) (w 0x1fec3d4841909f2 0x74367847f08f6 0x23de118876a8f53 0x1a943dfc4fb0f7d)))) (q (q (q (w 0x111451247a98f52 0x26ae4fc864e92cb 0x25c2512c7410e75 0x8940ef4971841e) (w 0x28e627c841883bf 0x1aec51fc0fb147d 0x49439587a90d16 0x1d1a520c01d0d9e)) (q (w 0x154425d4a4587aa 0x291e23d847d06be 0x277e23f847b13bd 0x292635d822b03e1) (w 0x1c64426c2ad1099 0x277c5248549079a 0x1aec07d811d01aa 0x111c0c5847d0902))) (q (q (w 0x1cdc092872b0d16 0xfa4efc7a91482 0xad40d149ef93de 0x1c644e889ef0347) (w 0x494395805d0dce 0x47409086bb0022 0x1a2c22389df0316 0x1ea40db81250e56)) (q (w 0x28bc00e81470286 0x1ea434581250e56 0x13fc484853e80bb 0x1c341d8847d0902) (w 0x12ec19b84ff0eaa 0x1ccc23e847b0a96 0x1cdc523872300ba 0x50c3d481b71482))))))) (q (q (q (q (q (q (w 0x292202ec01d028e 0x49439586bb01f6 0x12ee07d884c836f 0x137c1e687190d76) (w 0x1cac0db875588fa 0x6de02e8443024a 0x6dc3d4c45f0dfd 0x119c34541b780ba)) (q (w 0x1c62426c05d036e 0x11f426f83cd0e8e 0x1dba484c1250e56 0x24241158261015a) (w 0x1b3c0c5884d0dfe 0x12e40db868b003a 0xeac29341b780ba 0xfa42a4476f8a2e))) (q (q (w 0x12e402e484d8456 0x2426230805c8973 0x277e23e822b129d 0x226e07d889b03d5) (w 0x277c092872b0d76 0x4943958719055a 0x2424345845f0dfe 0x1c8c25c805d0886)) (q (w 0x83c12e405d836e 0x1cdc00e8a28824b 0x16b4309401d80ba 0x6de06a81d280bb) (w 0x12f225cc5150a51 0x242623d847d003a 0x1e9c35d4a298ab2 0xf5451486cf145f)))) (q (q (q (w 0x28a64ab87370e32 0x1c8a517c3d5145d 0x24264848a290aae 0x212a514c36506e9) (w 0x11744844a41874e 0x291e1ea83f69213 0x1a2a524c0d5083d 0x20843c74a4b8f7e)) (q (w 0x6f40e9482183fe 0x293e0e081ea949b 0x29461eb848f0a6d 0x10ca529c5690c01) (w 0x16bc1a24a558fa6 0x169c07c85648b5f 0x155412682f294af 0x296607d872a85e7))) (q (q (w 0x296e28b83950a4d 0x297628c82070a51 0x297e37384711399 0x1cac18d83211075) (w 0x297e1e68a4314be 0x298618b831b058d 0x8bc2d54a638516 0x29c12f4a65846a)) (q (w 0x5dc0f84a678c5e 0x11c42d2860b0926 0xd944e94a698dce 0x3e4006860c94d7) (w 0x7c42e081c301e6 0xc843738a3f03da 0x8cc3d385150a72 0x4aa306c6cf0d76))))) (q (q (q (q (w 0x1704078804301ca 0x74306868b03e2 0x183636786bb0466 0x74115855d04e9) (w 0x6e44184a6d8186 0x29b413381ed0b82 0x183638c860d0d76 0x1aea536c02106fd)) (q (w 0x183435286cf12ee 0x8dc4804a6f8e46 0x269421080c50bbe 0x11c41b2807309a6) (w 0x29c600a81bb0dce 0x26542ee89010195 0x134c1c689fd072a 0xe0414d83630dfe))) (q (q (w 0x29c438684f906fe 0x6ec28a86e708e2 0x1702538c06d074a 0x1a2c539c08b0086) (w 0x1b40ac830314e2 0x14ac3f4852903a6 0x1a940dd85150186 0x1a9450986bb0c1a)) (q (w 0x1c8c53787190c1a 0x7c42208a588c1b 0x12042a4822b0a8a 0x1516345847f08fa) (w 0x1ebc53583ab14bd 0x7bc11682310996 0x3ec15a89d103e2 0xa9c2a285030e56)))) (q (q (q (w 0xd9439e8803079a 0x183439b86e708e2 0x257c15e45458d16 0x11fc177847d0882) (w 0x3ec42681f08883 0x11f424084410e56 0x7bc109879e8883 0x1cac1d280fb0c9e)) (q (w 0x110427185030702 0x151438684fd0212 0x1b3c13381470d16 0x1c8c30687370d76) (w 0x1c8c13380b914e6 0x99c2aa875a84cf 0x183439b8723003a 0xd7c4ef8a6684cf))) (q (q (w 0x83c32785510982 0x7423d847d0d9e 0x1a9430687370e46 0x1cdc39182f304ce) (w 0x292a133c7190c1a 0x110c48487330896 0x11ec23e89ac85e7 0x99c2218723003a)) (q (w 0xbce13382f30dfe 0x11f422289ad0dfd 0x2424399801d08f6 0x110613384430e46) (w 0x7423d847d10c1 0x130613384430e46 0x1c8c1f48a430f59 0x130436782f30d4a)))))) (q (q (q (q (q (w 0x140c21c80f10d76 0x1cac23f860d0e6e 0x99c221847d0882 0xfec056862e84cf) (w 0xbce133833706ba 0xc745348a3d13d5 0x1d0429e877b0f42 0xf5435d8a3f0466)) (q (w 0x110634582670e6e 0x740f388210ff1 0x1b3c05b84c184ce 0x99c39b83d50882) (w 0x151617984be8883 0x18361338a2f0e6d 0x1304327c0a50ffd 0x2034386826707aa))) (q (q (w 0xfbc220860d0d9e 0x99a220c2670e6e 0x6643d544c1947a 0x1dee26384308e47) (w 0x11ec23e846d0a89 0x257c5194545803a 0x74c00a80d7018e 0x6ec37384710fd2)) (q (w 0x1eae07d89d08f3f 0x35c3d7c72b018e 0x1fa40e9879f002a 0x1e7e0dd86e708e2) (w 0x7fc0e985150795 0x8ac11b823904da 0x79c0dd801d08e2 0x1cdc1ea80b70d76)))) (q (q (q (w 0x1b3c22086a504ce 0xaf421b44418c1a 0x11f417988a48c1b 0x99a3ffc01d08f6) (w 0x5644f648219356 0x286c08e852f0022 0x1b9c238825907e6 0x3ec118822d04ce)) (q (w 0x9661e68a430e56 0xed41fe82fd0a5d 0x274412c89f70b52 0x290c39580fb0346) (w 0x20841e683d3079e 0x99c35d86e708e2 0x50c15e884484b3 0x11fc177814b0cde))) (q (q (w 0x51c3ff81090882 0x52e07d81f08287 0x1aec12c81430e56 0x1d2429541438d16) (w 0x99c35d825f07e6 0x50e34582590286 0x7423d847d1165 0x50e4cb814284b3)) (q (w 0x4d409584590215 0x51c02385c101ca 0xd0437f4147803a 0x170613383fb0a8a) (w 0x1daa0c3c3b5030d 0x97c0b78197045a 0x1aec373847104c6 0x64411882608cdf))))) (q (q (q (q (w 0x19bc10182110b5a 0xf4c1e7818705c2 0x13040a3862f0b82 0x1b9c23886cf0286) (w 0x50e35286bb04ce 0x50c0a3c01d1221 0x1b5437f41438882 0x8b411885a70f3e)) (q (w 0x74c12e80db01ae 0x1aec0dd86e708e2 0x8b42d341918286 0x644087874c8983) (w 0x50c35d81bb03a6 0x50c34586cf0ff6 0x1cac3aa87a88323 0x9342a98a0d097a))) (q (q (w 0x7423d847d0902 0x1eba240c4410d16 0x11c411682311486 0x43c3d645c18dce) (w 0x36c06b85c104ba 0xf3410781bb03a6 0x1a2c24086cf0322 0x18320c8c1430d76)) (q (w 0xbbc23e84590a06 0x1d1c395447f88fe 0x11042a286ff08fe 0x51c36744818322) (w 0x169a0a3c4410902 0x11c6238848192a6 0x98a2a2c1010345 0x11c40a889a307e6)))) (q (q (q (w 0x99c0dd822d0462 0x7540e9801503da 0x4340a186bb0376 0x1fec36781470322) (w 0x137a0a1c1430d9e 0xf340a1824d0aa6 0x50e23e8441028e 0x4d20a3c0fd0561)) (q (w 0x43c0e9419188c2 0x14aa158c25d0f5a 0x117c2a344418762 0x1706109897c88e3) (w 0x1aea0a1c1430e31 0x98417983cd1486 0x96431780ad0332 0x112c39586ff097e))) (q (q (w 0x11ec23e868b088e 0x1ccc0a18443003a 0x159212cc2671212 0xec452342f380f6) (w 0x12f419b85530e6e 0x7423d847d097e 0x183613381430886 0x18be0a184430f7d)) (q (w 0x11c0268361097d 0x96430686ce8cdf 0x1aea306c62f04b3 0x3c430686a50fb2) (w 0x50c221801d0266 0x11f412c866f04b2 0x7423d82ef05d2 0x50c221826707de))))))))) (q (q (q (q (q (q (q (q (w 0x112c49742598e32 0x96438689650e56 0x50c22189090e66 0x1a2c12c8a0a8c1b) (w 0x3c43a6462f8c1a 0x1cdc02383d50266 0x18bc25f847f06c2 0xbbc174847d0e32)) (q (w 0x99c1f7801d08f6 0x1cac306868b0d76 0x1ccc12c870d12ca 0x760a184431212) (w 0xadc01780310241 0x96618d838e8287 0xd9a133c2b5071d 0x172c1708293072a))) (q (q (w 0xad615a880285d3 0xe2c177c31d10ad 0xeac464436187b6 0x48c0b6810488f7) (w 0xc408f447d823e 0x183628c89b888ff 0xeac2d1876b0c02 0x19be28c85288c5f)) (q (w 0x37c09081370209 0x1832345c47d13ae 0xbe41fe460d8406 0x1aee11985388d4b) (w 0x10842cd85970d15 0xa3451146cf8ac6 0x7c423a80f905c2 0xf641198a3f13ca)))) (q (q (q (w 0xd941c7831b126a 0x47c4eb81208dab 0x11e403186cc8dcf 0x29ac17046ff88e6) (w 0x1c361ec83db0a2a 0x11f238cc8350c71 0x15ac190859b085e 0x47c091816d0ed6)) (q (w 0x1cce2a8896a8e57 0x17642c785a10d15 0x80c3174737881e 0x19ba317c3ab0ed6) (w 0x18342b5474d8406 0xacc23e859b0bc2 0x47c0b681930c5e 0xbfc00980190246))) (q (q (w 0xa4415489f48bc3 0xacc07b876a8c1b 0x1e7e00788bc8eab 0x1ea600780150245) (w 0x1ebe23c847709a5 0x76a3dfc18f0b4d 0x48a3fdc0d70416 0x1e431e47ff82aa)) (q (w 0x1b3e00b86ce9043 0x21361ad845f059d 0x218616282ad08f9 0x22b202fc05f13dd) (w 0x35c06248a5846e 0x167423e40c58376 0x1d5608f85a70eaa 0x22b628e81f30a75))))) (q (q (q (q (w 0x113c24b84110ec5 0xaa41568a1e9167 0x170c159840e917b 0x134c45e82930f86) (w 0x1772464c2ff0a4a 0x1efa484c3bb0756 0x27bc08f4195832a 0x15942d3819502da)) (q (w 0x81c52647bf927e 0xab416286ce925f 0x17e02f81208d9f 0x24fc3e987bf0239) (w 0x24fc02f47bf842e 0xb842d0810480bf 0x169a082c2a9055a 0x47249ac11d01e6))) (q (q (w 0x36c3b2495381e6 0x232c49a495f80f6 0x6ec0e9820b0402 0x7dc11885a68403) (w 0x177c0cc84d304ba 0x35c4fb89290162 0x6ec3d78201041e 0xc0429741f78b16)) (q (w 0x24244e783750403 0x132c293458b8aca 0xa34157860c926b 0xe3c017847e92cb) (w 0x35c10a81da88ff 0x10d40bd849492d7 0x27fc2ef80fb1202 0xb6c1cc82e909a6)))) (q (q (q (w 0xd940dd87af05ba 0x14cc48742dd8c26 0x7bc0f680fb121f 0x26ae24b8a0c932f) (w 0x36c3fd8561078d 0x26b60ea81bf03b6 0x1dac01c88cb11b1 0x26b412c87c30b52)) (q (w 0x36c26581bd0a52 0x1fec0ed81d5111a 0x18341c748d9841e 0xd940df855f0c9a) (w 0x212c21a460d927e 0x32c2f580f707be 0x26b62ee85a50ed6 0xa4c21a81110595))) (q (q (w 0x5f24efc5cb0bb2 0x10d24fac1170222 0xa4c2e1840f01ee 0x16b409d89f50596) (w 0xc841ed89df0b7e 0x134c4d683170646 0x35c10385251192 0x18343d781d703aa)) (q (w 0xeec46c83b11102 0x24fc1bc839706ee 0x63c1a2460d86ca 0x179407a82cb0242) (w 0x16943b582af0072 0x72c44682590f86 0x11fc06b893f037a 0x754464838e81eb)))))) (q (q (q (q (q (w 0x183407a87af031f 0xe5c1bb83bb0762 0x3d61b2893f06f2 0x5b432687550e55) (w 0x48c26781bd042e 0x4c0eb81db023e 0xeec07a800101b6 0x24fc1bb8379072e)) (q (w 0xe3a07ac3651102 0x14b4180855f10c2 0x166c0e684cb06e6 0xd940e7847f0ac6) (w 0x72e49f807300f6 0x11fc2b282591211 0x24fc039807b06ca 0x72c1ba888d03af))) (q (q (w 0x3d41b281cf039a 0x179618084848397 0x83c4d1860d8a5e 0xe64269472b8c12) (w 0xe3c4b289ff0eab 0xd943d78073127e 0x104424b8a1690c3 0x1efc51148c98a06)) (q (w 0x162c1c781d1040e 0x172c430829305b2 0x1cc03d893f1332 0x3d41b281cb0f5e) (w 0x1efe242852e8b17 0x24fc430c2591399 0x8041b287af11b3 0x11fc0e8878f08f6)))) (q (q (q (w 0xd940e583730b16 0x1f8a4b2c73d01ea 0xf4c1e7852f0602 0x11fc06b81d112ca) (w 0x3d449f83730b16 0xd9439e81cb0f5e 0x121406586048b17 0x14544dc460589a6)) (q (w 0x169430385eb07be 0xd943d7893f0b52 0x9641dd83950762 0xdd40eb80d703a2) (w 0x3d40e587af0b16 0x63a07ac3650e7a 0x257c1bb8379072e 0x63e1b281bb0f5e))) (q (q (w 0x3cc3d6816f00bd 0x6ec06b8051018e 0x14649f85610af2 0x1464028852503a5) (w 0x2cc42785d909a6 0xc8c19082c703ee 0xeec484831b062e 0x1ebc44083b106e6)) (q (w 0x161c2b284211332 0x26940c780730ac2 0x257c49f83650376 0x1cc21082dc80a3) (w 0x63c4cc870d12be 0xd940dd87af134a 0x6544a985aa80bf 0x14bc05781d1040e))))) (q (q (q (q (w 0xbe418083fd1346 0x6ec49f82e107be 0x35c3df40b38be6 0x65616c81bb03a6) (w 0x3cc3d6816f0239 0x6540e882170b56 0x213c2ec84d30a32 0x17c059831b0642)) (q (w 0x161c02883750e56 0x10842b286090e1a 0x63c03989990ac2 0x257c440873d127e) (w 0xd940dd89a50f5e 0xb14345405181ea 0xa4c02fc38f10ea 0x3d6157838e8167))) (q (q (w 0x63e00082590f86 0x17e2cb859f00bd 0x24fc1b286cf071d 0x17a0e5c55f032b) (w 0x5c146818f0b52 0x1f0c02fc93f06ca 0x105a0ebc017127e 0x28dc40b41f7889e)) (q (w 0xadc1c742dd8386 0xb742b682910647 0x14961ed83650bbe 0x15b400c8013023d) (w 0x2324350457993a2 0xbc373458b8d52 0xe3a345c0f90bbf 0x16442b180f90bbe)))) (q (q (q (w 0x173407d82b68bbf 0x16642e1868b0af2 0xb6c16f82e90526 0x133c3da84de8d17) (w 0x3ec4278433091a 0x7c407c856c8d9f 0x5c11988170daa 0x25c12f46d5927e)) (q (w 0x3c4464409b8136 0x7de20881f68e57 0x532123c01d048d 0x743c1414d803a) (w 0x91600e82448f07 0x21623dac01d0fe5 0x743ab47bf803a 0x1fce00e887c8eaf))) (q (q (w 0x2ea004c01d0011 0x740c440bb803a 0x214600e88508313 0x67242cc01d10f5) (w 0x744b3419d803a 0x7600e87e490f7 0x7aa3f2c8a709a5 0x10cc24a84cf02f6)) (q (w 0x1f243ec0fb109e 0xb82453c9d10f3e 0x27542b680ab0d4a 0x2142352c017127e) (w 0x1f9440b4953819a 0x15e42b680f300d2 0x63c3f2c5bf002e 0xf4c1708a010196))))))) (q (q (q (q (q (q (w 0xe3a4b2c3cf07aa 0x131c4d287e513ce 0xd941468a6b0996 0x1cf41ea83d3127e) (w 0x24fc39e836512ca 0x21a24b2c3731122 0x87409b88a102ae 0x173c2eb85b50b42)) (q (w 0x37a10ec38f056e 0x55c2dac57f0b2a 0x874001847f00fa 0x14bc1fe8519012a) (w 0x75c17c830114d6 0xd94448896500be 0x1cf41e783d300a2 0x77210ec01706e6))) (q (q (w 0x56406f45cf92a6 0xd9410e897e8baf 0x134c0fa81c4843b 0x175c2c78595081e) (w 0x75c1cc8a5b08f6 0xc00b83731122 0x1cf4028825908fe 0xb1439b41c586ca)) (q (w 0x654034838f09a6 0x65600b805106ca 0x1a42e1840f09a5 0xe640ca89cf0526) (w 0x14439e836503ae 0x9640e28017127e 0x6561b286b90e7a 0x11fc4eb8143071d)))) (q (q (q (w 0x16442e98323038b 0x1f141ef85eb0bda 0xb6416d828d0602 0x14439e8365032a) (w 0x19aa0cac01706e6 0x7d606786731192 0x168a191c21d0329 0x1f435c857b04b2)) (q (w 0x649f80030002 0x287445e89271399 0x27541c780690636 0x9642d2440f927e) (w 0x3c00a847d0b36 0x103e000893f081e 0xef41ca83bb0d72 0x1441b2832306ea))) (q (q (w 0x1a2a191c21d0e7a 0xd940c7838f055e 0x11f649f80510e7a 0x149c23d815b0909) (w 0x168e05e89c28b2b 0xb8439e83990b29 0x24fc23e856d0c12 0x1cf41b2807104b2)) (q (w 0x165600b83730646 0x16fc11f81f30a55 0x27341cc84d30bb2 0x1f140ad89948b7f) (w 0x3cc2df83d90f1e 0x275403489d1102e 0x16541c7831b08fa 0x24fc028873d06ca))))) (q (q (q (q (w 0x5c1b98323043a 0x1f9223ec3731122 0x164414085d3038a 0xf7c2f585ed0be6) (w 0xa3418087c5002e 0xd9423e82d905b6 0x87449f80510e7a 0x1c7a0e2c3730646)) (q (w 0x13ec3de42819192 0x1ebc296847d8372 0x14b623984790d46 0x24fc2cac3bb1399) (w 0x280c29c45bf872a 0x134c4ea81e90f52 0x32c07c861105ba 0x24242c188a70b52))) (q (q (w 0x1c3428a83bd0776 0xe5449f805106ca 0x1cf42df82dd8e7a 0xc8c0e28375043a) (w 0xd9439e825906ca 0xc8e1de864c843b 0xd940e28375043a 0x87643a87c2838b)) (q (w 0xc041fe80950a5d 0xf4c49f821d05f2 0x5c1d8873d079e 0x8722c1c36512fe) (w 0x275210ec017127e 0xad649f8051056a 0x9b406a818b0239 0x173c35f45bf83ba)))) (q (q (q (w 0xad43d586910c7a 0xff429780a503fe 0x160c10e82f90602 0xec44bf852d002e) (w 0x714036805106ca 0x1cf41e783d507a6 0x16fc0ff847a8b07 0x72a2dfc0b7047a)) (q (w 0x1cf44e685bf01fa 0x1c4036893f00a2 0xd941de837500ee 0x16fe133856281fb) (w 0x1cf41ef82db01f9 0x1c403b85bf0bd6 0x7143558365127e 0xd9439e82590b06))) (q (q (w 0x75a07ec0510d22 0xf641ed851514d6 0xd941de837501fa 0x192207ec0510e7a) (w 0x3f431d45bf8186 0x213c190887c81fb 0xab434583de8b9f 0x17ac2c185cf0636)) (q (w 0x15b438685df0c16 0x27541de83750e7a 0x68c028893f0f3e 0x3f40e280fb13a2) (w 0xc8c29640fd86ca 0x1b4028836501fa 0xd9441f863c81fb 0x14920e2c0fd0347)))))) (q (q (q (q (q (w 0x14962bc85d101f6 0x26dc2df88510ca5 0x3f441a81c50c6a 0x14b6004860e838b) (w 0x14441a81c50c71 0x63c29241c581fa 0xd9438689090b52 0x1cf41ed83d9127e)) (q (w 0x18ec32685258776 0xd943a7883506f2 0x50a07ec1c501fa 0x15ac2e681c581ee) (w 0xfc1c785730ae2 0x15c623f811d0246 0xfc1c781c50241 0x15d42c0807d0006))) (q (q (w 0x163c2cb85cd0ad2 0x84412d857101be 0xff429780ab015a 0x75c02f82f90602) (w 0x1cf41e783d300a2 0x3f41d888a31122 0x17e1b2897f002e 0x1a920e2c7ab0569)) (q (w 0x3e640b81f101f2 0x84409185d70a5d 0x1dac2c988cb058a 0xf4c50085a90f86) (w 0x14ba091c8a3079e 0xbe418083fd04ae 0xe3c07c82310246 0x25fc448801700be)))) (q (q (q (w 0xd941e983cf0762 0x3f449f80510e7a 0xc040c781ca80bf 0x1ae41ba847b0a5e) (w 0x1c403b83bd0426 0x24fc028873d06ca 0x3dc08e40f981fa 0x14bc108856b01be)) (q (w 0x17bc18085911196 0x6541ef89cd0bd6 0x17c49f80510e7a 0x3f41ba80171146) (w 0x16d403e412386ca 0x4720e5c00308fe 0x16642d685d7031a 0x21d426982e90856))) (q (q (w 0x296c03489e1071e 0x48c15a82db0732 0x24fc028873d032a 0x5c45180f900be) (w 0x9641b280fd06ea 0x2182091c73d06ca 0xe5402f893f06ca 0x48c0cac3bb0e7a)) (q (w 0x1ebc23e888c8247 0x1441b281230d46 0x9641ef412380da 0x84c2ef847b0bd6) (w 0x1cf41b2807100ee 0x17c07e893f00a2 0x1d541ef42c58246 0x4f42d385ed0196))))) (q (q (q (q (w 0x275403489d101e6 0x24fc1c7831b0396 0x14bc18089cc8397 0x17c0e5821108f6) (w 0xe3c18d81c51146 0xb140288375002e 0xd9407e8123127e 0x2242091c1950e7a)) (q (w 0x48e09181958646 0x66410883cb0239 0xfc11a822f14ca 0x10ac21386e7110e) (w 0x1a41c7887509a6 0xf6c2d48001056a 0x3e428a8a6b081e 0xd9402883d900be))) (q (q (w 0x48c38685770b32 0x607e873d127e 0x1ea40c681930c5d 0xd940eb83750002) (w 0xf6c1ec893f00a2 0x48c28a8a6b0e7a 0xb72000c6b901fa 0x28fc29c837508ea)) (q (w 0x145400082330daa 0x1cf41b2812307b6 0xe5c46c400181fa 0xddc1dd89b70e7a) (w 0xe3a01fc3650002 0xeec1bc818f0bc2 0x3f4000839706ee 0x17e1b2893f0e7a)))) (q (q (q (w 0x16642d085c70165 0xfc1ed870d0bba 0x24fc028818f00be 0xeec39e839706f2) (w 0x19341b2800106ee 0x16aa01fc001106a 0x149443040518462 0xeec4db839706f2)) (q (w 0x401f836506ee 0x20d4326893f0e7a 0x125c3b140018002 0x15a42d9403f88a6) (w 0x2ce0dd89a480bf 0x207c3f940f99332 0x260207ec55d0362 0x14ba091c04d08da))) (q (q (w 0x13ec0ff81e310ce 0x244a0c7c93b01ce 0x716073846109f6 0x19540e5c0b710a1) (w 0x1e431b41d78002 0x1a3c1bb81d70cea 0x26220ebc00106ca 0x17a2117c0d1019a)) (q (w 0x1e42df42b59346 0xb764a681d6858b 0x118407184890835 0x1aa403c865285d3) (w 0xb741ba828b031e 0x75e0eb836500da 0x1d3a16ec0070bf5 0x208434941d783ae)))))))) (q (q (q (q (q (q (q (w 0x10c09a4323831e 0xa2c1914397854a 0x19e4036836506ea 0x17da0ebc1d70002) (w 0x1d3a191c65d0106 0x242d841d783ae 0x103e128814c8797 0x13ac0e3876d0a91)) (q (w 0x3e61b280f8884f 0x11f6118889d04c1 0xad223fc9230b55 0x83c05980730376) (w 0x11fe451847e856b 0x120c26581b70835 0x11f423f41b78a56 0x1b40e2867708fb))) (q (q (w 0xbe41fa85a90516 0x1d3c1e783d30002 0x13ae1b283751132 0x2744118821d0205) (w 0x167403e8003102e 0xf3c1e98a010afa 0x18da10ec0ab002e 0x13ac1fe80ab038a)) (q (w 0xdd4145806d0002 0x13ae0eb874f06ca 0x11fc131816f04bd 0x16a423e8691041e) (w 0xf3c1e982f907ea 0xfd61b283751132 0xb8431d80f90439 0xdd444c83cf07a6)))) (q (q (q (w 0x14ba10ec0ab06ca 0x1496348847f841e 0x29ac29782570e91 0x15c61b283750602) (w 0xdd410e83010a4a 0x13ac1fa83fd06ca 0x8760eb874f0002 0x63a1fac4cb03a5)) (q (w 0xd941ba828b00da 0x40c7867689d7 0xdd4145874f00da 0xd9412c418f86ca) (w 0x15a411881f084b3 0x1f44ea857b0062 0x15ce2d685d880fb 0x274426982310856))) (q (q (w 0xe3c03e8069102e 0xe6423d89e10426 0x63c034c259139a 0x24fc10e81d71146) (w 0xd941ba80170392 0x17bc23e407d8e9e 0xb6c16c83df0ae2 0x1f42758677031f)) (q (w 0x1d3c10e81d70002 0x10bc22a86b680fb 0x273418d83210836 0x132c26381d301aa) (w 0x83c241852b08f6 0x433b86910a4a 0xdd4145893f043a 0xb661b281d700fa))))) (q (q (q (q (w 0x1a41b282b506ed 0x24fc10e800105b2 0xd941bb8375002e 0x1492034c1d71146) (w 0x8740348301031e 0xd940eb807d06ea 0x1f6215810280d3 0x14aa0c7c2130c6d)) (q (w 0x13434b41d787ea 0x71614581c4843b 0x192215ac48d09bd 0xec403442d98172) (w 0x1a41ca85948733 0x1a612c8399127e 0x53212cc20304bd 0x19220d0c1a10356))) (q (q (w 0x163c06e4399877a 0x1f603e84d287bf 0x18ea034c0690e79 0x2204329442f906a) (w 0x13ae48185b088fb 0x19d450a86850186 0x5cc08145258002 0x15d64e888170ae3)) (q (w 0x15d42b680770c6d 0xd9433b80f510ea 0x19ec034870d0b42 0x22f426945778002) (w 0x19fc2bb873c8af3 0x21d42ba45778002 0x167c33b80f50ada 0x19ec1ec85a905c2)))) (q (q (q (w 0xddc17f82910e7a 0x19fc4fe857706f2 0x41b286790a4a 0x8e403e429180d2) (w 0x1f60f681ef0a66 0x7fc43180fd0c91 0x1a41ea80b71276 0x77451d863481fb)) (q (w 0x3f603480fd019a 0x20c005452580da 0xa44292883501fa 0x7fc431863c81fb) (w 0x68a292c0691276 0xa4407e852500da 0x15b40e1857881fb 0x24fc1c7860f001a))) (q (q (w 0x29ac1b2869101ea 0xf6449f85150e1a 0x1dcc148882b0d32 0x68e07e806907aa) (w 0x1c620cec19d0fe5 0x1cf407e81a300da 0x68e05c84ea81fb 0x27940f881770205)) (q (w 0x21d415786770466 0x68c33f8365071e 0x1c342d083d50d0a 0x68e03480010cf6) (w 0xc408185a1118d 0x27940f8842d02ee 0x3f2081c365071e 0x40a0d1c73d0346)))))) (q (q (q (q (q (w 0x1a411983db0002 0x70e13d87c28207 0xdcc4f084850f89 0x145453585a90c0e) (w 0xdd41de863a83e3 0xf6c1ec836503e2 0x7c603480fd127e 0xd940f881c506f1)) (q (w 0x1b421741a38346 0x1cf407e81030346 0x40c39e41a38d22 0x74a07ec0fd0346) (w 0x280c12e410382b2 0x225c12e41a38a72 0x7c64408648838b 0xd9407e88810c75))) (q (q (w 0x7b42d0890e8523 0x6ec1b282ad00fa 0xbee17d82c686f3 0x2cc0008379071d) (w 0x1a407e829106ca 0x134c21582b686f3 0x7b42cf85330baa 0xe3c1ed807d03de)) (q (w 0x1a40dd80b306f2 0xa441b280fd0002 0x22a000c1950e7a 0xcbc21e4069824e) (w 0x17e0ad805e80fb 0x283c32440fd82f6 0x21b2093c83f06ca 0x126c21c419586ca)))) (q (q (q (w 0xcbe05687ce8523 0xb1a1bcc3e70c49 0xa44d8442f85fa 0x78c014c41d0832) (w 0x9da21ec4e109ca 0x2f43f9816382c6 0x13ae1d88a288937 0x14e2292c43f0d51)) (q (w 0x8d40e2453382ee 0x83c3f38062838b 0xb5c19482be8aef 0x123421d457985a6) (w 0x165641b86508b07 0x1e522cfc0190de5 0x8b447b45a18762 0x16d60bf810a8b67))) (q (q (w 0x18f22dfc1350262 0x11943c945cd906e 0x17660ff87f88b9f 0x7bc2efc173111d) (w 0x17ae52984848bc3 0x10322f6c34b0c49 0x33c09645ef86aa 0x85c44745f3819a)) (q (w 0x40608089ec8c23 0x5322c1c2a70b05 0x1420cfc1a9033e 0x36c0624051845a) (w 0x6a648185f6818b 0x18be331804d0eed 0x1952345c4a30871 0x242fa46978c5e))))) (q (q (q (q (w 0x1b5649886a28d4b 0x140c0a6801d0d15 0x1bce24c89368d17 0x29522c1c0f10b05) (w 0x133e26781bf037a 0x2462127c24f081d 0xfac1e5440f889e 0x1c662d48a648e1b)) (q (w 0x192239bc2331201 0x35c0e9474f841a 0x1db601c81208eab 0x2122012c025061d) (w 0x115c379430f8aaa 0x9ee13d855e8de7 0x286a2afc4f5134d 0x24fc4f74777888e))) (q (q (w 0x126e066849a8f27 0x10f2213c4e5084d 0x3fc3f7443d89aa 0xe00185748f57) (w 0x2812082c2af0209 0x34421345758432 0x41613e8104884f 0x213213ec3e306f1)) (q (w 0x2ac28343798516 0xf941f0852c8f7b 0x1a14223871e8f87 0x1f96223864a8f9f) (w 0x1f9e34784470e5d 0x1e843fe85830a79 0x122c345453d87aa 0x10941c541a18342)))) (q (q (q (w 0x19cc24b8870884b 0xada245c0cf01a6 0x9c1bf45838baa 0x104422985468d17) (w 0x1fe62088a188fdf 0xf641b5851b0735 0x81410a85aa8737 0x8560de81d4840b)) (q (w 0x146e1ea87410a79 0xc60f780310721 0xa8c15082f50505 0x1d06119851a8a7b) (w 0x24fc0dd80d7018d 0x20861b5838c8ffb 0x24fc2b0857b00fd 0x15ec00a81d28af7))) (q (q (w 0x21261b6838c906f 0x3cc3d648618af6 0x1d3c3f448678472 0x265c0b985ac8e9f) (w 0xdb44e888171092 0x1fa40ab81bb018a 0x55e0dd887f0eca 0x1082434c5ad118d)) (q (w 0x816102806f00ea 0x20ea2afc55f0a1d 0x13341c542b5856a 0x21c61f0893c90db) (w 0x250243ec24d12a1 0x196441d48998496 0x129625288988cb3 0x102a44cc2f5050d))))))) (q (q (q (q (q (q (w 0x21d2453c34b07ce 0x6cc09948bd89a2 0x231e11b85aa8267 0xff246cc33b0b49) (w 0x209a1dbc33b076e 0x2824374482780b6 0x6b60d686568dd3 0x1be247bc0ab0c6d)) (q (w 0x5ec249490f90f2 0x15842e144938a6e 0xf3c1d483f89227 0x26404b87e88753) (w 0x20de41b87e88133 0x23d62d2817711e9 0xb2c16380130529 0x24642e38a009233))) (q (q (w 0x24de00a80dc924f 0x1b0a41bc1bb106d 0xa1a49dc6cb088a 0x111438149518012) (w 0x111432549538e5e 0x1a84222869892cb 0x25fe05e867892cf 0x21d24a4c0851291)) (q (w 0x23c421042418482 0xa8c20f48f180a2 0xa8c3b888309313 0x20c607689888ee3) (w 0x262634782330ced 0x265e23b84751375 0x15ea4d3c0f314ad 0x15942ee8909075a)))) (q (q (q (w 0x25241be4909927e 0xc5c436494986fe 0x87c0c4486d91e6 0x207c3df87f3135b) (w 0x1c8e0538722903f 0x26c6109821b111d 0x26e614d84670835 0xdfc1c1839f0791)) (q (w 0x85c3aa439f89fa 0x137427889548eab 0x26ee05488da89bb 0x77420f83a51219) (w 0x3b4151877109b2 0xe9c170477189fa 0x270e00086c6921b 0x7fc109876103c1))) (q (q (w 0xf6439d49cf8392 0x1ec420d49d586d6 0x76c0ea80d50996 0x29240ed47b1841e) (w 0x248440c806d09da 0x14ac29483a50906 0x17ca40cc29b09f2 0x13dc0ef45f38362)) (q (w 0x52406680d1027e 0x129c22d82bc83bf 0x140442184390932 0x33422e8419019e) (w 0x19ca22dc0d309e6 0x23942fd85b10e6e 0x13cc22e8007064a 0xc9441182a4864b))))) (q (q (q (q (w 0x107420c830d000e 0x34c27980cd08ba 0x13fc25c8672861b 0x83c22d85fd061a) (w 0x13cc22e84190906 0x183c2fb80d3019a 0x77e003867103be 0x1f2186c88703e9)) (q (w 0x28a03ec0d3019e 0x10ec1768331011e 0xf3433480b91322 0x221c0f3851b091a) (w 0x8cc0a480d3019e 0x140c33985fb04a6 0x5240a2866700fa 0x1f6003866b0bee))) (q (q (w 0x792047c6e10f1d 0x84c32b876109fa 0x33406881ff041e 0xe2a0a2c0070db2) (w 0xbea0a4c36b072a 0x8cc2fd425385fe 0x1f4227866a85f7 0xc9618183c080fb)) (q (w 0x1b62198c51107b9 0xbea1eec0010fde 0x17dc18681f5000e 0xf7217dc48d000e) (w 0xc36003866b019a 0x3343f788030cc9 0xf76153866b0cce 0x10ea186c4430619)))) (q (q (q (w 0x199c067830d07ba 0x1f603e82fb0cd6 0x183c0ea84cb1031 0x252c003806d010e) (w 0x110c00086d9028a 0xbee00385f7019a 0xbec06980cd0a8d 0xf762238696861b)) (q (w 0x1f418686650002 0x28e217dc2fb0582 0x120c186c0d3019a 0x1b640a285150a52) (w 0x116e00384450002 0x23cc4e588f50865 0xb1c263851704a6 0x120c14585290a5e))) (q (q (w 0x116c27c830d083a 0x19b432f80d3019a 0x40a286d9055a 0x242a22dc007088a) (w 0x10cc1c581770642 0x145428b82531396 0x14a429784c70992 0x1114156866d0cbe)) (q (w 0x16c407d85fa894f 0x17dc03e845b08c2 0x1c0ef82fb0bea 0x5241f885ae8a03) (w 0x16c4295838b007a 0x10cc23084c7099a 0xb2417e886d0a02 0x120c20f828b058e)))))) (q (q (q (q (q (w 0x34c06684f9094e 0x514156866d0cbe 0x116c22280010db2 0x77c03e82fb0bea) (w 0x261a03ec0070bee 0x1b720a2c0cd01a2 0x11141ee4149800e 0x1f40a441df8886)) (q (w 0xbce03982f280fb 0xdda17dc33b0ed5 0x204a20fc07306d2 0x11c222dc00b00da) (w 0x2a069c0d3019a 0x1c22d44718432 0x129e232865488b7 0xdb429a86111325))) (q (q (w 0x21d441d83910992 0x195441585f5055a 0x116c2a280fb01fe 0x197c00381ed03de) (w 0x5240dd82550cda 0x526221807d016e 0x7bc07d85f30ca9 0x5260dd814900fa)) (q (w 0x222dc5590ebd 0x110c1ee41df83be 0xf141a382f487bb 0x1406203840b0786) (w 0xf8417a83c510a5 0x14062aa850107ca 0x52600381490bf5 0x144632a84670c5d)))) (q (q (q (w 0x77e33281df0db9 0x3340a48657130e 0x199228dc00701a2 0x433345479476) (w 0x151c2fc854f0886 0x199431a81ad000e 0x146c33884f7130e 0x52432b80d100fa)) (q (w 0xacc1c84149819a 0x1b720d6c1490cce 0x1c0a481ad07a6 0x110c42784a6835b) (w 0x1c1ed86dc894f 0x1f425389588a37 0x6b4334848f0556 0x23f42fc44a78292))) (q (q (w 0x19a416e8007094e 0x1d7c33144a7835a 0x19a403e855b094e 0x131c29b44a7835a) (w 0x3ec42784310636 0x52416e8511091e 0x129c37783dd0cc6 0x14040ef42dd800e)) (q (w 0x30c33182dd0bf2 0x1bbc03e81ad0cd2 0xad20efc007094e 0x199c12682b587d2) (w 0x1f40d686690aaa 0x129c37784450556 0x6b60a481df000e 0x19cc247851b10ad))))) (q (q (q (q (w 0x7920a4c149035a 0x17f20d6c657107a 0x6b20efc0070292 0x3440ff820f0426) (w 0xf0c20340d1819a 0xf141e182f4835b 0xbd627e837c85bb 0xe121bec06d10bd)) (q (w 0x13f41d283b9107a 0x14840d0876287bb 0x125c22c84e70a3e 0xe3a0d0c551127a) (w 0x2141c144a78992 0x144604186dc8a03 0x1df228dc0430db9 0x14ba2a3c94500f2))) (q (q (w 0x159c0ec454f8426 0xd341ab888a83b3 0x26e443a8702869b 0x120c20743578e5e) (w 0x252c381456789f2 0x1f9c3e98433055a 0x1cd434785670e5e 0x35429584c70de2)) (q (w 0xd5a2b3c52f02b2 0x120c06a852b0992 0x1d403785670a5e 0x75c0e489f100da) (w 0x86444a85750e22 0x13e43fc43578772 0x1d4037856706ae 0x27c406a848300da)))) (q (q (q (w 0x225438881d70a5e 0x7241dc85750432 0x159e07685f886af 0x1aa2209c4130a19) (w 0x39c35445678ace 0x18be271885c8c23 0xff231ac51311b9 0x1a2a32fc33b076a)) (q (w 0x8640eb466d8056 0x1a2e06a86530772 0x2214077815d02c5 0x58e2ad80c3130a) (w 0x7240b1868b0e4d 0xe9410781d682c7 0x17e436980d50cda 0x83c3cc416382c6))) (q (q (w 0x58e0b187388d17 0x2e42fc8085128d 0x1d7e00f85f88d2f 0xae1c1802b0bf1) (w 0x138c01580850bf1 0x1ce423284f51046 0x38c122402b82c6 0x1c44015856682c7)) (q (w 0x19b41d281d68057 0xf142f7456781aa 0x56c0aa82628bdf 0x1df610389a68ec7) (w 0xd0a308c68b0c21 0xd0e1fe83f9062e 0x184635f80d50c21 0x35403681db0ed1)))))))))) (q (w 0x190632085f88fa7 0xff41e982fd0bc5 0x66428b852f13f2 0x1c9c1dc82630a56) (w 0x1bc439a82c10c82 0x2f1c2130d1e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,1324114369231257619),(2,1805979735667294212),(4,119860593524869),(5,1081372),(13,7674638256168252850309),(14,1040433780048076967),(18,13221855373),(20,73753035303672658330419349),(21,1144005023518097492),(24,423386197420032007),(31,1148544913740734662),(40,14905446628856175190060),(46,1652879341253935148),(47,269902967459890680502558244892),(49,67077457584181),(52,1049431632984146068),(62,1573027),(68,117110136520837),(71,98964570079297),(76,418865005472260125),(77,418870503634346005),(89,391858251249393671),(93,1153027619626958993),(98,21103644531929143198848045331077283846),(99,17613609726801645458228834252303253508),(100,4021858626415561875526),(101,26643054691),(104,1098995418006036541),(105,14295834787),(110,1315075283132653572),(111,1315079681447600132),(119,810742502202318980),(122,47834259333127),(124,123615875171906914477318165),(126,2251617368972795316747496375877660),(128,17614360195764928077432756408097587204),(129,490925348289396781),(130,2150158273491089243907087965470759),(132,11678318759),(133,15436464295),(145,123708548612265),(146,35738289086512),(147,1008854150991724564),(153,1044928033423761544),(157,1432213955031851062),(158,1806001728584532012),(160,12886450356),(161,807168341448865030987638505513),(162,14295670947),(163,3837386691974174941191),(164,1335399),(165,56629010030633),(166,102266259734690),(171,2576128489248662452534512252690452),(175,633902378396380561943999946914),(176,1153052362061512877),(177,869299742785708194),(186,30239925592079),(188,1153045214430568608),(195,53331481591825),(196,106115355779234),(199,92363339309096),(200,96768365985928),(202,1116958684124717076),(205,32038895664264827462058000),(206,77379554359466430687420578),(207,837766848812695697),(208,9408879932815751585954),(209,906210496653136089734894305340),(212,905329090365751360),(214,9445746397715938058400),(215,1130537659036631188),(219,8560172015657754787893),(225,32039854985043498058162180),(226,572024227247915055),(229,140200686035106),(235,50581561843748),(236,3394583748519789887508),(238,103366241058964),(239,1884323),(243,8523595838),(248,1008859098794049589),(250,10939777126),(251,134156258173124),(256,50582702825532),(258,262463237855265752723526688774),(266,32989308690452),(270,123708548628649),(273,67075914039325),(276,69824693051421),(279,12148039828),(286,106115690905654),(288,463918595274424375),(289,38085074311363111413989420),(290,106115691282594),(291,1148524020670759074),(292,120960574963893),(295,140200551743650),(297,468425493705203782),(300,35738289135648),(306,3837251556495415607313),(307,56630687973383),(316,1081411),(317,2804229396311381688324),(318,1117016417612955768),(320,1148541061422694496),(321,13221773444),(322,13355991172),(323,14161297540),(324,1859716),(328,9076843046387410395302),(329,1459208065542299652),(330,1459212463857246212),(338,954875284611965060),(344,19647332235249081842548777),(346,633902377437005707638255312966),(347,12027736546106405347334),(348,12027736550504854511622),(350,13826064583),(351,15436726471),(354,7121168344774156394517),(364,10805313564),(366,1013431426489106595),(368,15053020595190753755202),(370,13758644356),(371,15034196180),(372,13154754729),(373,13892862084),(375,69825297244231),(376,14698168452),(377,14647097636781151133702),(378,990909030104334517),(381,17614238560735380225243086713983975468),(390,129757943079075),(391,1148555360443572417),(399,38387453479846891496267846),(401,105565264355392),(402,2211045119104011747347490360803356),(403,53332421566496),(407,436899746289295377),(408,262472306053458114634320543810),(417,101553347930352102320373776),(422,9371959419221404950654),(427,76771438670024414465531933),(432,69824827506767),(435,50583642480708),(444,123708548628549),(446,117111142457365),(447,120960574849172),(451,4161200181),(459,574468258824028433212132106404),(460,123151745523797),(461,572007736318550042),(463,8265100723905849893012),(464,1098998719897100436),(465,120960574890165),(468,436899197472735261),(471,436895898602676292),(475,436891499951816733),(480,2150173130585465956269840052797468),(483,213312571277356),(485,981897982156013608),(494,7859258839086303813725),(495,1747420847360221188),(506,67623992074276),(519,134156258173092),(521,1121531563521646757),(525,129757942939812),(527,50583239565331),(528,1823994134176776196),(530,4095650118955552137298),(531,9408839381174900383916),(535,4021858624766025973828),(541,1071984270166769830),(542,9113736524087724253348),(543,2089209),(544,67076719550524),(552,2040039),(557,16711753921),(564,17114800329),(568,8858869813),(573,6107603004),(574,1143983580289581109),(575,59379802447925),(576,32038674249289998237212676),(578,200118431744044),(581,127558852305022),(585,110621398517228527652814911),(586,1648386740299874350),(589,1153045212618424485),(594,9445881507353221144751),(595,8255103046),(602,9482747974450886811784),(604,8523710524),(605,31435871762645741338026025),(608,119687567144360528807575596),(615,17614380569785721819540063253036343300),(620,124806717800596),(622,117111747141780),(623,1153061708313116862),(629,53332153114692),(640,1098995421161226373),(643,571992890830938144),(644,9408879921819226218658),(647,17181909224),(648,12147925078),(653,11342520406),(658,136901278285876),(662,981897982156111924),(665,572024227046481959),(670,119861063303365),(674,468430991934283783),(675,382843356084346909),(679,59379802447901),(687,140754200207541),(688,1751936540138848260),(689,1769950938648330244),(690,1787965337157812228),(691,959357439265177653),(692,1751958533056086060),(693,1769972931565568044),(694,1842008532686258180),(695,81919790981188),(696,10847144917140509089798),(697,3911169165218134999084),(698,5704687645),(699,59377990410260),(700,1044961570877636744),(701,3099179116718851145732),(702,3252501),(704,3318037),(705,14942322109752514502662),(706,3318043),(709,810739200848347188),(710,3318049),(712,3219749),(713,3252517),(714,1116958684124717109),(716,3350821),(718,3252519),(719,3136216737647807332357),(720,572010484694786101),(721,1153045214564720785),(722,14499618272979467206722),(723,1783483730447679532),(724,14942340130748496445506),(725,1819512527466643500),(726,1842030525603495980),(727,262472305868950137102397882384),(728,11275370536),(729,2150158270771006118245676999958572),(730,15436488871),(735,1044961568729890952),(736,53330676531229),(738,3219781),(739,3252549),(740,3318085),(742,864738962915721269),(743,16712122537),(744,3252551),(745,3285319),(746,3318087),(747,1315111018065862660),(748,869291495843684413),(749,12147925076),(750,14610298737421724516418),(751,38085074315869460290175015),(752,311992928795602618697852010540),(753,628934294678082324917360263197),(754,200118431686700),(755,3318097),(756,163426221028544491710826299398),(757,4021867631414518071340),(758,9150598490336890814584),(759,1153045213960839328),(760,1081451),(761,127556302217379),(762,13422854216),(763,12885983296),(764,17046732926),(765,1081398),(766,15436120166),(769,15033466976),(770,36876259347866505580003372),(774,1639360846528741420),(775,12080676916),(776,1144007225158647873),(778,9664757776),(779,959374483776503868),(780,2150098844208105591415719610859524),(781,117111948648584),(786,1117012568181407864),(791,9113790578828997075092),(794,137995219378205),(799,5704802357),(800,139653077868670),(807,88517196365909),(812,633902376145346312360340152390),(813,130305014341818),(814,105565264355476),(815,53331481927712),(816,1153052362061652173),(822,120960574595205),(823,7248248891),(830,1148555906575147156),(837,35737819324452),(843,1144038014705770622),(850,981897982156275784),(854,8486403092793753395252),(861,572024230267854903),(864,77380661335249838392287394),(871,633902377325937933076073472041),(874,6641377364520427208759),(876,14228160596),(878,1081430),(880,12080128061),(882,140202833838287),(883,88255421988844984502124548),(884,990909029500076180),(885,40545916528959928319303275651009159238),(887,16644079736),(889,1108012517094449353),(893,1035937873579024425),(895,12885778485),(902,9408843893572164190248),(908,2576128490155799620174094575067180),(913,292763115588919313),(917,17114652711),(921,140202833838281),(923,4685936901221664596009),(925,463922444504809545),(926,6308946005),(927,59379802611780),(928,70126220505421030774808631),(929,6644228134),(930,468430990793433126),(931,56631157776457),(932,8254898231),(933,1013432525396541492),(934,7248289851),(935,8264573726323926016020),(936,959382182841196677),(937,51682885673030),(938,29140413947945),(939,9445881510652762488994),(940,9003074081740625051817),(941,140754602696880),(942,572024229194113079),(943,139649050812542),(944,81919253839900),(945,59927746158624),(946,30240126828564),(947,959359089606295592),(948,1143996227424780340),(949,262470492037476332793191841836),(950,3837251556495415623687),(951,7248502869),(952,117110136275077),(953,810736450055700532),(954,954851638131720256),(955,4464575966839121977352),(956,47834460618772),(957,554003234286264358),(958,17613609734229285804612571495567343620),(959,140204444647617),(960,17114603728),(961,9445746390018014355616),(962,1153027620230996128),(963,1040445326731427912),(964,67076719288349),(965,1099005867595169901),(966,88515048603696),(967,8523579452),(968,571992890495352870),(969,2656412220204165152772),(970,69825162911797),(971,954816452954169377),(972,32989040255012),(973,1044959372659425413),(974,29140413874205),(975,468396903785209861),(976,572010484829143110),(977,13540387581146570522690),(978,274854729019115366590001463342),(979,69825297129527),(980,468400752277233669),(981,468430989786751023),(982,34088551882790),(983,7181320242),(984,1044942870051987476),(985,3837233538248413872133),(986,869298644079460514),(987,53331682918429),(988,11207630898),(989,572010484829167686),(990,4685909879624235933725),(991,1153027620096721056),(992,4362575926),(993,9408852910117267865652),(994,8523710556),(995,571992890495377446),(996,122601385640006),(997,604184865207614306663943946248),(998,9371513496329654018101),(999,8486511172590022500448),(1000,35738289086496),(1001,9371689165305041027132),(1002,116554742866004),(1003,1148555905367113890),(1004,3691421734),(1005,114905475416096),(1006,436889298177073169),(1007,56628540252201),(1008,67076383940677),(1009,32947139699609123953328172),(1010,1035894441795461148),(1011,9371981909726180876393),(1012,32989040254996),(1013,35737819324436),(1014,53332018855968),(1016,59379802611732),(1017,9445746381770133438626),(1018,6174695484),(1019,50583239688252),(1021,292763115857453076),(1022,2150079035656319750811386629996548),(1023,4021858607171692167176),(1024,1148553160883396798),(1025,5839167558),(1026,76774611343354311962173478),(1027,47833453879334),(1028,14295728309),(1029,5839044659),(1030,123159597981865),(1031,572010485164728352),(1032,50581561843732),(1034,69825498357789),(1035,4161200147),(1037,1144006670839177256),(1038,98962556821556),(1039,9445746381770468901024),(1040,6308978775),(1041,136905708339413),(1042,936841641964216462),(1043,62871780490838325389951121),(1044,46732801359901),(1046,105557411733557),(1047,810701263603138593),(1048,9003074081741430235269),(1049,15905554492),(1050,47834460299284),(1051,25389656068923176257732614),(1052,1153052362061488304),(1053,495453140528324678),(1055,46734747344916),(1056,636364051456599911014700556424),(1058,631419243840446821342454792354),(1059,1144050652847767612),(1060,6308945939),(1061,314470321470415540720478142508),(1062,123708548628676),(1063,4058752127206894788649),(1064,1148524019999588512),(1066,1153045213624926303),(1067,8523726942),(1068,1148544911525945506),(1069,1153045214564835488),(1072,28412966872730374338822148),(1073,69824693108765),(1074,9076843046387409870919),(1075,571987392802971689),(1076,33551602663459632861003820),(1077,126458065109075),(1079,3837386691973973729321),(1080,9445881521098727366875),(1081,62870636617056572025143429),(1082,56630687973449),(1083,2097401),(1084,4058752127208035786790),(1085,869298093988085922),(1086,140754602811585),(1087,30239925542919),(1088,46734747541533),(1089,9002970490149545255045),(1091,8523726910),(1092,77380661402821425928437922),(1093,1144034165945630846),(1094,876604),(1095,38085074315869460290191404),(1096,876636),(1097,6174507067),(1099,69827176046639),(1100,981900731069595780),(1101,3837386676580274069545),(1102,3691388975),(1103,247725470584791078),(1104,6174416941),(1105,6174548027),(1106,69825297080375),(1107,140752589545632),(1108,9445881511203122577584),(1109,8523702366),(1110,69825297096763),(1111,69825297129531),(1112,1153061707843354814),(1113,17114652870),(1114,8560194582591139094664),(1115,69823350923296),(1116,3837359659931050491912),(1117,1613989),(1118,56630687899699),(1119,1148555359436914878),(1120,9003020034147855515796),(1121,5704917069),(1122,32947139699609123953328189),(1123,122106193731488467680346156),(1124,17114652838),(1125,14905446628855839596585),(1126,119860593524822),(1127,12684615772),(1128,9408947493957323702462),(1129,21103644601263457654040081686669410348),(1130,9445881510651621875888),(1131,1035937876733272169),(1132,973052910991602402545413726274),(1133,53332622442525),(1134,67076719386653),(1135,122408425186410819356295234),(1136,77078245480477032680317118),(1137,1013427027099844741),(1139,4021732521227411881988),(1140,269898736994379865885369737277),(1141,70126183832651601798267016),(1142,463904850171019311),(1143,463906499438460975),(1144,17614360195767043992805522884022910980),(1147,756658068074594337),(1148,515044718053547161498277707908),(1149,1153045213558153376),(1151,1121513419298078868),(1152,463904850171043881),(1153,110513066606725),(1154,127556503502957),(1155,99516540919941),(1156,262471398731841019023376564228),(1158,123314344747336098625716290),(1159,554657587949583221822182842406),(1160,17114341552),(1161,1463706163987136516),(1162,135805256892580),(1163,1099005867595309229),(1164,97926828689898649003040838),(1165,4685936918815998386249),(1166,616568796932023486016026910760),(1167,463922444504834121),(1169,50581897322528),(1170,1153045214564786336),(1171,144297005506052078873730826370291860029506),(1172,56628540227625),(1173,69824693149725),(1174,6510256195),(1175,3959857188),(1176,549493036112338997),(1177,1153061707239112879),(1178,7248511027),(1179,1315075283132653589),(1180,9408884439714182586569),(1181,8486403099393105141824),(1182,1153061709118496990),(1183,67),(1184,9445881514501254799550),(1185,1153061707440578750),(1188,73753035276651610053705896),(1190,17114341545),(1191,1153061708313141438),(1192,981900731069595810),(1193,9371981927318366920809),(1194,1098995421161300116),(1195,17114800360),(1196,136904768757953),(1197,1013427027905642644),(1198,16712007905),(1199,382836208453361669),(1200,572010484829003831),(1201,959374476796403762),(1202,1035894441795723292),(1203,8486403092796035375156),(1204,30240126771220),(1205,238715522013962260),(1206,77379812613877415105822880),(1207,292766964349378577),(1208,571992890495377456),(1209,1153045214564843713),(1210,69823350890546),(1211,69823350890549),(1212,35737685082148),(1213,81917643251765),(1214,436884902144081949),(1215,1013402285940146216),(1216,1044958822098567304),(1217,292768064196575261),(1218,140754200477909),(1219,117110136520868),(1220,1144006668691431464),(1221,981901280825409620),(1222,120960574963913),(1223,106115422920873),(1225,20272877106370138091793196425368715270),(1226,2576128490155799620174094440783916),(1227,544994385696464934),(1228,15089819494550180372486),(1229,53332018757692),(1230,67076383744045),(1231,17614238560735380151456110419145769004),(1232,50581561778213),(1233,50581092057133),(1234,391858251249369095),(1235,2150098843603716459575852614696964),(1236,14832099388),(1237,1153061709118496958),(1238,869298644079485090),(1239,1098994319703179412),(1240,4649056922774018572317),(1241,1121523864859746468),(1242,69826371133527),(1243,53332153114644),(1245,53332622417937),(1246,71939646596776409890881702),(1247,1153045214430617760),(1248,92919471177861),(1249,105560096284736),(1250,140752589668497),(1251,990909028157898884),(1252,33539064520742),(1253,4058752127208774099017),(1254,311992929976338370547801489474),(1255,9002826357364987797565),(1256,3691298835),(1257,67075914219597),(1258,572013783632502857),(1260,1747425245675167748),(1261,123708011348104),(1262,69825498415133),(1264,67076383842349),(1265,69826371084375),(1268,2576128491667288936085707345477676),(1269,53332622811168),(1273,1008926177124515936),(1276,53332622712861),(1277,572013781216305199),(1280,119687567288493311217205314),(1283,954875284611965088),(1286,9445881521099197178046),(1287,53332018872340),(1288,69825498636350),(1290,69825498636373),(1293,3837386668332997222408),(1295,32040297801484556246286402),(1296,71335183601388607151308932),(1298,4685936917166730846270),(1299,2040001),(1301,436895898468065297),(1302,436899746758762513),(1304,74357719601440902301991080),(1306,549493036447842323),(1311,572013781887410217),(1312,2576140873485902440565880637571116),(1314,572013784035156041),(1315,572010485164728400),(1319,34088820334630),(1320,572024229798355023),(1326,7248240693),(1328,468426593351049284),(1329,887266307572621385),(1330,14905541226988472623148),(1333,67076048461901),(1334,990909025943101573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2581228,get4 s2581228 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2581228 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27e445183170ed5 0xee41fe83b70752 0xc5418b838a8753 0x23e218ac2fd068a) (w 0xb3407680eb0066 0xc542f582f70602 0x14bc35488cb0bce 0x1cd40eb87f51146)) (q (w 0x6340c5844b01aa 0x1a3c0cc86330326 0x960b28024862b 0x271c082868b0d51) (w 0x19c019811f0592 0x19b41bf828b004a 0xc541d283bf075a 0xea439380c106be))) (q (q (w 0x6340c986330fa6 0x112c131818b0332 0x184434785e30e06 0x1bc439a86730426) (w 0xac388871d01aa 0x8c02b40258ca6 0x16c032806102ba 0xf141e1888b069a)) (q (w 0x8c33685f88047 0x2ac31987270ebe 0x2943888653014e 0x9c4e04023804a) (w 0xce34b8710804b 0x194a02bc5e103d9 0x2034354806186ae 0x1c4438e80330e4e)))) (q (q (q (w 0x2a43ee40338056 0x1c74030876880cb 0x1d5402b402b8056 0x1cd435f81bb0f32) (w 0xcc347802301aa 0x1aa43b885f88067 0x1c9c01587110066 0x1da43af89da8057)) (q (w 0x8e01186d30056 0x17e432982190acd 0xa52011c7110046 0x84c4b7402b85f2) (w 0x21da030c1990067 0xa2c3d8411f8aae 0x57600087790886 0x14020b2c1b10259))) (q (q (w 0x83c4bd429d853a 0xd162a888a8862b 0xd361d888c307f9 0xe7419583070a59) (w 0xa86150895a8657 0x14b201cc0390571 0x1a9a15cc34b06aa 0x1a9a1abc69f023e)) (q (w 0x21941c543a9944e 0x1dcc49243b790ae 0x1cf41e683d50d3e 0x1502280c69904aa) (w 0x424296824b0a3e 0x216449c88d5092e 0x1404354858b0a06 0x111c34c86a10822))))) (q (q (q (q (w 0x195c00084430896 0x140634e810d0752 0x14f42b3c48703ed 0xe9401383848a7b) (w 0x120c24487c501de 0x104427c81f7083a 0xd6c4b34027889e 0xd74516861e870b)) (q (w 0x17861d2835d866e 0x15e22f1c4d10f71 0xaf44594611853e 0xb9a339c9670cdb) (w 0x23c354469786b6 0x1a6422586750342 0xcac1d286570d2e 0x89a047c2e7070a))) (q (q (w 0x281c13a81fb05d2 0x1a4c33a81b104ee 0xffc18386990896 0xd6c04782e70802) (w 0xf0c15c408f85ce 0xf22047c08f0343 0xb9e04782b9860e 0xbb43398a470d51)) (q (w 0x1a7c1d2833705ce 0x1a7a173c69d011e 0x18e4173808f0bc2 0xda44d381ee811f) (w 0x154c49e42e789a2 0xcdc41783fc85db 0x12c413a4369874a 0x1a4c126855309be)))) (q (q (q (w 0x1a7c1fe8369014a 0xcac1d283370342 0x23c34e80010d36 0x291c0d0869e8657) (w 0x434d832b0d52 0xe9419b808f0d3a 0xe94370852a811f 0x23c1ab41a18a2a)) (q (w 0x23c1d4869306d2 0xcae482852e811f 0x70a1abc5c71231 0x1141434369802e) (w 0xa3614683ae870b 0xb1a1d7c4930a75 0xf5c19c8537063a 0x149c07e8856863b))) (q (q (w 0x14540f3878f03e6 0x102c047840681fb 0xffe0428882811f 0x14b2200c08514d9) (w 0x84411d4493878a 0x215c0bd88ad0ed6 0x16a42de85150a76 0x12c62ae85ee8477)) (q (w 0xae165802b0591 0x124a29bc5531161 0xf405744938786 0x22b40bd805c8b8f) (w 0xf644f181e7075e 0x11c099405d8a2a 0xaf419688e08267 0x1b141098644857b)))))) (q (q (q (q (q (w 0x19ce27d89168bc3 0x191a34bc5750c79 0x1bc6382869d1052 0x1d7e34d80010d39) (w 0x5c419083950f49 0x223412e853b0a72 0x1e3c28a80630606 0x2141754769841e)) (q (w 0xf0c1e283ca8ee3 0xa5c1a982d68f63 0x5bc17e876a852f 0x98c12f852f06a7) (w 0x17a3e9c9231146 0xb4403405f83e6 0x132c3c8402d805e 0x39c014865c83e7))) (q (q (w 0x197622c841109f6 0x14a40d183030f45 0x14ac1ca85150f1e 0x221c0f383210a2a) (w 0x1e8e26880f48347 0x195a3eec4570915 0x346068820f09fa 0x267a32bc44503e9)) (q (w 0x27ac1fc83fb074e 0x7b42b881ee8fdf 0x1a8c37081a28ae3 0x1fe634882330d2a) (w 0x10843e2828f085d 0x124442585ab04a6 0x9740aa8528851f 0xdac147442f8422)))) (q (q (q (w 0x8dc29a88490e76 0x11d415685450482 0xbf40644241927e 0x1212064c2530f8a) (w 0x5ec42b428f8c12 0x614084480783ce 0x21f20c2c43b066a 0x155425243358aa6)) (q (w 0x204e27d8830894b 0x17a099c46b0265 0x11d4434405f88e6 0x20a6223884e9033) (w 0x252240fc55d103d 0x9fc173482b89f2 0x8ee455823a84ff 0xd12173c8910fa5))) (q (q (w 0x111435b47d386b6 0x1b5435c482f8d5e 0x9ea23cc47908ee 0xdd429786d58602) (w 0x20c61098077077a 0xa2c1b981b708fd 0x740b241b7841e 0x104433980e7131e)) (q (w 0x20f61538802803b 0x30c4924843843a 0x22441b4484f8aba 0xb621b4c37506ee) (w 0xef41bbc40507de 0xf341bb4853874a 0x217e24181f690bb 0x12641f382bb0309))))) (q (q (q (q (w 0xa642b3418586b6 0xe941de885c8933 0xd6c1608369071a 0xd941b0851514d6) (w 0x1dbc0ad805c8acf 0xd842b382df08f6 0xd9a02ec42306ca 0xeac23d876f11d2)) (q (w 0x22ca16dc36505b6 0xb7e4458009050a 0x210c0008443030a 0x28c20c2c05d0fba) (w 0xd9e25f843902fe 0xd9c24b847d0d51 0x121c24c84d509f6 0x42218365030a))) (q (q (w 0x174421841106b6 0x154428f8870830b 0xeae2ba865286cf 0xe740bc447d8d52) (w 0xe762ae80c3109e 0x1740c283670c81 0x194c1de837480bb 0x43f381230516)) (q (w 0xd841b4418586ca 0xf8c1bb456794d6 0xd841b483a5077a 0xb041b2851514d6) (w 0x1740c2839306b6 0xc8c4408692830b 0x1b2c31e84470cf2 0xdde1f0884e8647)))) (q (q (q (w 0x20fc03882671061 0x1342df464186ca 0x402e844301ce 0x1a1c32086368b7f) (w 0x18432547dd8582 0x18622389c50c5a 0x1a842ff80f902b9 0x249207cc001089a)) (q (w 0xf842a883ef05b2 0x1f742df80f90c82 0x41bb832300c2 0x24fc02e82c106ca) (w 0x3e60c283e10aa2 0xa2c1d287c10fed 0xddc35581230806 0x3e435b84470cee))) (q (q (w 0x40c2855107c2 0x215a07cc05d06b6 0xa9c1bc4185884a 0xf341d2838b06ea) (w 0x1574061884f02f2 0xe94372432386ca 0xa2c14c83750796 0xa9c10e884d0fce)) (q (w 0x1741b2838b030a 0x3e6000844701f2 0x8761e6835b10a5 0x274c28a87810fcd) (w 0x213415f831306d2 0x8741ba828b0246 0xb041b282db01f2 0x3e6000805d06b6))))))) (q (q (q (q (q (q (w 0x159a091ca6b06d1 0x1842a887e70a2a 0xd9400083cd043a 0x17407c88430d0e) (w 0xd941c682c105b6 0x18419186ca80c3 0x10e202ec05d01f2 0x140c27387d702fe)) (q (w 0xd2c1aa82de80c3 0x110c24b836702c2 0x3e609f85510a62 0x38c2628355072d) (w 0x235c0d5848905d2 0x3e62a8844301f2 0x1d5c09fc6570cc5 0x137a0d5c5510a62))) (q (q (w 0x1544298813f049e 0x1741b880f907d2 0x2594321421d8002 0x14c409f824e857f) (w 0x402e837101f2 0x1d9403c82be85bf 0x235c06a80e712ce 0xdc407c81ab105e)) (q (w 0xba6000805d07d2 0xa9401084ab11d5 0x138417489150832 0x110c16f888909aa) (w 0x235c2a88531027e 0xdc407c83e90356 0x87424f805d0002 0xd5405c8408827f)))) (q (q (q (w 0x8761f4813f0aa2 0x39c4b380790ec9 0xc2c15f841b01aa 0x20bc09f8487043a) (w 0x3e41f481ab11ae 0x174000844306e2 0x236046839a81f3 0x4fe3d78a1f09a5)) (q (w 0x18243e2899d0909 0x1ec03989991212 0x56c1e341ab8a2a 0x1c43e2852b0ac2) (w 0x56e28a83bd00ee 0x43bc82c31005 0xa961578802843b 0x29ac1b483bd0c85))) (q (q (w 0x1c0c16d851506c2 0x3e41b282a5055f 0x7423e42a580ba 0x158c2cd85708587) (w 0x6ec0ae807b00e6 0x108c1b8865d0d52 0x1b4c000844b0d1e 0x110c34786bf0586)) (q (w 0x17407c893f054a 0x18e20aec0010896 0x11e410e815b0356 0x24fc1b8865d0587) (w 0x1454535836506c2 0x8740ad863685bf 0x4225893f05be 0xb0a16fc51514d6))))) (q (q (q (q (w 0xd8449f8443003a 0xb7c28a8a6b06ca 0x57402e82a50002 0x6ac40f8674803b) (w 0x7432a8689043a 0xd8453582df016e 0xd94225815d0a2a 0x402e893f054a)) (q (w 0x17407c8365055e 0x8740ad864a803b 0x145453586e301ea 0x111400e895306ca) (w 0x3d602e80f90002 0xb6c1b483bd057d 0x1454535836101ea 0x17407c801d12a6))) (q (q (w 0x12e200ec00106ca 0x36408e815502a6 0x12e40ac879881b3 0xe5429540f5842e) (w 0x7436340f98a2e 0x4720a9c6d10d8a 0x20c4e0415b913e 0x5ec18c88188107)) (q (w 0x79c42b83f71096 0x114c14f841c82bb 0xf0c1e286a48357 0xa7e18d82ee843b) (w 0x25e04a80970f1d 0xa9618c831710ad 0xabe0b9817b0869 0x19a0d6c3e30359)))) (q (q (q (w 0x7cc29c42bf8622 0xb0e3c1898083e7 0xb7e22380fb0e89 0x70a174c2bd1089) (w 0x93436042ef85f2 0x1efa17cc1b10aa6 0x8143b2430b8ab2 0x154c45442058f32)) (q (w 0xdbc1e182488623 0xc8e115897c8633 0x21c1ff801f135d 0x113c518436989fa) (w 0x6460c5819086ef 0x26ba0d7c4d7035d 0xc5c1a9437989b6 0x3e412f892307fa))) (q (q (w 0x2ac4fc82630a5e 0x1a8c45186390426 0x1e021a9c81d0d2a 0xd4c34f439786b6) (w 0x186a1a9c699072e 0x1a7c31c83b906ba 0x183a1aec69b072e 0x3f21e2c699008a)) (q (w 0xe6c1fc878f0122 0x201a048c3d5074e 0x1f0c04740fd87aa 0x22e21cdc5510bde) (w 0x202c0f643c78552 0x10264fc863887ff 0x1492212c0ab0f6d 0xea434980ab101e)))))) (q (q (q (q (q (w 0x1a7431c83b90a0a 0xfea1d4c11f0d3e 0x12143b743fb8672 0x14aa21cc60905c2) (w 0x113628a87c500be 0x1a4a229c4f9081d 0x1f242a444098812 0x140223cc4e906c6)) (q (w 0x684202447d8aa6 0x6860f383cd0172 0x84c173c2e707f9 0x5c421a449f8772) (w 0x10d6157826102da 0x149a1a9c3530d51 0x12ae1da83f705fa 0x215a26dc3f1124d))) (q (q (w 0x285434e450191be 0x19d434f847d0d52 0x20f4459447d8d36 0x258435086a90a4b) (w 0x1a6c34e875f088e 0xea433a86a70d22 0x15c611885688ac7 0x1a7c23e85630d25)) (q (w 0x8dc0e081f888fb 0x212448941f98a3a 0xf4c48c802d0076 0x20a2016c2a9078e) (w 0x137c35086ad091a 0xf3419a824d0cda 0x1a741d486a70d22 0x22cc356451d8aa6)))) (q (q (q (w 0xcd43364563854e 0x133443786a10b7f 0xb0428e85630716 0x1a7435486750d22) (w 0x1a641e2835c8a3b 0x11f4354851d06e2 0xe3c2f1858a86bb 0x1a9c34e856305be)) (q (w 0x1aa41d486750d22 0xf141608352878b 0x1a821a9c35d0d26 0xd845288363004e) (w 0x15b21aec69d0a2a 0xb8407d854501b2 0x1a541ae89950f4a 0x79c42489b501fa))) (q (q (w 0xa6c28a83d50956 0x1a4434e89610122 0xb206cc6750d46 0x1a6425d87a50672) (w 0x26d404884ab01b2 0x1a744b083d501fa 0x1a5435183530a2a 0xdc433a869f0d22)) (q (w 0xfac45f402d88fa 0x42429681830a3e 0x110c354858b1272 0x1a8427c84990822) (w 0x19d42258699088e 0x11f41d486a7005a 0x138c1b183b681b3 0x1a7406c802707aa))))) (q (q (q (q (w 0x1a8434c829b0822 0xb422184470896 0x1a9c34f867508fa 0x9430740278752) (w 0x9c02680b7026a 0x1a7434887410d26 0x1d0434981b10d3e 0x11b434f869d0d22)) (q (w 0xa6c2bc4025804e 0x9c012804d08da 0x9450a869a804b 0xe42012c69d0d3e) (w 0x1d1c016c7a50552 0x145425589610122 0x1a540f38239136a 0x1a4401286990d46))) (q (q (w 0x9634f869d07aa 0x1aa206cc5530f09 0x960138025129a 0x9e34f83d30812) (w 0x2ac4fc83cf093d 0x9c34f86950c72 0x127a012c0250d26 0x93406c40278156)) (q (w 0x96012869c81b3 0x7434e43538736 0x1a9c1a9835d8d36 0x9405c80250752) (w 0xe6e05c802486a7 0xd4c35485070d21 0x27c20243b78dc2 0x16e02d80250926)))) (q (q (q (w 0x209402d82230d35 0xedc053861f06be 0x1aa401285150dc2 0x1a4c1cd863906a6) (w 0x941ad81a080b7 0x1fe204fc6910466 0x27c34c844b0482 0x1a7428a842f0d76)) (q (w 0x1aa4119805b0cea 0x1a9c349869106a6 0x12c43a5405b8752 0x9543b9855d011e) (w 0xd7401283ef00b6 0x9601283a90d4e 0x1b7202dc8410f69 0x2940548629120e))) (q (q (w 0x1c4c32383b307f2 0x9c44d68274811f 0x199c40f409f8ab2 0x3cc0ad41a18186) (w 0x88e1f2885a82b7 0xdda1a9c8510049 0xd7628184970822 0x1f821bbc7b50049)) (q (w 0xf9446642ff85fe 0x3ec0f9439b87c2 0x113c33941f38466 0x1e8c43f43a98822) (w 0x205c11884c0876f 0x165c2c9858100fe 0x21821e2c01501ba 0x19f401240318062)))))))) (q (q (q (q (q (q (q (w 0x14543c4864287d7 0x79c25589948813 0x224a23ec51501ea 0xc044734493840e) (w 0xdd44d1852f0933 0x110440884c900f6 0x239a260c1bb0762 0x1d943f8837b0032)) (q (w 0x7bc0b981008a0f 0x7f2080c1bb070e 0x14760a6824d0fae 0x191a0dfc1bf1469) (w 0x1c42296c7050aea 0x199a2b1c71d003a 0x191202ec66500ba 0x262a2bcc647003a))) (q (q (w 0x1c222c0c8cd003a 0x20622c5c715003a 0x5640ed4593853e 0x5722cbc2170972) (w 0x86c10480910956 0x2461dc85150f1e 0x29020aec3b10fa9 0x6dc3fb4209876a)) (q (w 0x178e07887ca8437 0x18a2ffc5750c91 0x8442d6460f8996 0xcce199843a8c3f) (w 0x18ea161c35b0585 0x3e424f443b93f2 0x18b61e78820893f 0x18e610c83b90a5d)))) (q (q (q (w 0x1fa12cc22d04b1 0x86c40846418006 0x250210dc3b1041e 0x13dc28544a18942) (w 0x195e10986488a17 0xac610781bb0561 0x197649f82170ef9 0x1ec32e466383a6)) (q (w 0x8cc158465d80e6 0x19f60ff899a8ceb 0x16602c82510145 0x28e1a8834712a1) (w 0x19e2128c0091131 0x84c323418f831e 0xb82348c6c706a3 0xee4323433d867a))) (q (q (w 0x6ec33181ee8d27 0x85c08185288cc7 0x15c611685708207 0x142c31b88810049) (w 0x229c1e5469586ca 0x9544bf81ad0962 0x1a6e2ba86368d33 0x17a234ec8090049)) (q (w 0x1fa4264806f134a 0x6ec10c89a30a56 0x147234fc3b90bd3 0x943da81e501d6) (w 0x139446083a10d3e 0x154c499854309c6 0x1b41f786550cf6 0x13a428f88c08743))))) (q (q (q (q (w 0x9341f7806d0742 0x72e0e580248743 0xe8632a83a112d2 0x135426b85530a85) (w 0xd4a1d0c24d0742 0xf341fc80a50bd2 0x19ec1dc86830742 0x72a1d0c68f0caa)) (q (w 0xe8434086550aea 0xf7401241cb8d1e 0x48e1b281228743 0x18da0e5c1cb0c6d) (w 0xfb438643dd8772 0x72e0e5867687db 0x102c20683e50f61 0xf2c1f0840689d3))) (q (q (w 0x17bc274834b0f62 0x1a142aa869887c3 0x1a0a274c68f0396 0x1a342748681003a) (w 0x72e0e58685144e 0x8ee0f389950475 0xfc42d2860b075d 0x1d8c4f443af8672)) (q (w 0xf6c1e080a7116e 0x1d8c2f543f18606 0xfc44578637014e 0x18c0e2878f0606) (w 0xc6428a8025041e 0x187433c868f0726 0xd7c2ae85510796 0x19ec202840706aa)))) (q (q (q (w 0x2e43d883710d12 0x262433c43938d0a 0x1a3c1e581e70962 0xe4c1e683e907c6) (w 0x20aa1c9c6850172 0x115c3e944e98536 0x18dc0c788628a3b 0x289c47b86788d43)) (q (w 0x25f42a589888d47 0x157c26e89cf0c6e 0x13d41b88a270cf2 0xfea2afc767004a) (w 0xee440843fb87a6 0x289c33c8637041e 0x280413385648d4b 0x1a1c344867b07f2))) (q (q (w 0xee4037807508a2 0x1b44aa83630c6e 0x1a0c35284f505ee 0x289c33c855f11ee) (w 0x203c234868e84cf 0x1a0c13386810762 0x152c34742f78d46 0x2474156850b0f76)) (q (w 0x1a1c01282f70cfe 0x1a0c133868108a2 0x99e13386810d36 0x19da17bc20f1021) (w 0x104c1bc43638f4e 0x13d41c084e306fe 0x1a3c4b086768703 0x99c513867907da)))))) (q (q (q (q (q (w 0x134408143ed8d06 0x152c31a853e8827 0xfe440d84ff093a 0x150a234ca270cf2) (w 0x13fc28f854b0646 0x1a3a191ca270cf2 0x11a41e58323101e 0x1a8c0c786370d06)) (q (w 0x289c13383ed07ba 0xc8e27c853c84cf 0x98c031815107e9 0x92031c20b0ec6) (w 0x78401241e383c6 0x82e10f802483c3 0x9210fc2210049 0x7940124087810e))) (q (q (w 0x7760ee802483cb 0x92110c4fb0049 0x13f401243dd89ee 0x396072802487db) (w 0x92113c1c9044d 0x39c01241c7838e 0x3ae075802481cf 0x3ba076c0ed0049)) (q (w 0x7240a040ef8392 0x92612480248283 0x921fac4b50049 0x2ec012446989b2) (w 0x127648180248177 0x921d1c3a30049 0x261c01244b58bb6 0x13de3a8802489b3)))) (q (q (q (w 0x9227dc9b30049 0x241c01244fd901a 0x109e21380248a7b 0x92117c22f0049) (w 0x6a4012443d887a 0x14fe40980248353 0x922afc81f0049 0xe7c0124145828a)) (q (w 0xbd617a8024873f 0x1bc22edc6730049 0x22401246358392 0xc6618c80248113) (w 0x92041c0830049 0xde401241af835e 0xda61b4802486f3 0x920d0c1a10049))) (q (q (w 0x27c012408f811e 0x14462888024813f 0x9202dc05b0049 0x142c01243a98752) (w 0x7260e484e88a17 0x19a012c3810049 0x3543ce406786b2 0xd6620b841b0442)) (q (w 0xe061ad845f05a9 0x18d20d5c4110355 0x68635981a10376 0x14e40f383210661) (w 0xa7c16543218a2a 0x167c0ed4331854a 0x15d42bc44e980f6 0x167e3c7871c8a73))))) (q (q (q (q (w 0x106a339c2370189 0xc1624384c5060a 0x1a7a262c8150e25 0x11a420e4677927e) (w 0x187e101861e8d37 0x1a7e4d3876d0841 0x1cea351c0c30939 0x86440846a5899a)) (q (w 0x1aa64ca88868d4f 0x85c08e81550971 0x13940f146ad81ae 0xbfc28344d589aa) (w 0xbfe28a83b106f6 0x19420c3c0a9030d 0x35c3ff45078af2 0x1b86085812c8d83))) (q (q (w 0xa64243845f082d 0x121e18184848533 0x14aa371c8df0fdd 0x1a4e10785150d26) (w 0xc6415084a51199 0xa8c14144a5810e 0x199c1bb84a5073e 0x224143439f810e)) (q (w 0x13e41cf84dd12aa 0x9ba1cfc0870cce 0x91c0a68553034a 0x7740f080eb038e) (w 0x21c27c8667073e 0x199c0d2887a873f 0x3ac0e3814d0d8e 0x13e433381dd03c2)))) (q (q (q (w 0xe9412441a5810e 0x9260ff839f0b3e 0x92427880890db9 0x142a044c6c7034a) (w 0x47c38d41a589aa 0xe7e28d83f48493 0x3c405681330c51 0x92438987c70fa2)) (q (w 0x1c6c1cf871b0466 0x4cc270850c8267 0x1b1c38d846b09e6 0x1c6c235850e8267) (w 0x143c31781a4873f 0xe7a1fac087130a 0xec423f41338266 0xf7e2b883de873f))) (q (q (w 0x129603d83870f32 0x4cc26ec43f0e39 0x1fb2099c6b30e36 0x1b82278c0ad0682) (w 0x11ac3c2816312da 0x114433381b10ab2 0x4cc05b871b0266 0x18a40cc878c8267)) (q (w 0x1a440998683016a 0x1372099c0b70d8e 0x924389871b0d26 0x1d84012870482c7) (w 0x1c4c1d283b90762 0x1aca235c71b0492 0x137634181b91252 0x1a442cf843f0e35))))))) (q (q (q (q (q (q (w 0x58e0b1846b04aa 0x1c6c09986670615 0x912185c1630d8e 0x118c027446b8cce) (w 0x143c04581a5003e 0x4cc235809e89e7 0xc2c10f86670e36 0x131204fc1630d8e)) (q (w 0x1dfc38e809f0492 0x58c363870509ea 0xecc35341338e36 0x1c4c04f813300f2) (w 0x4d203cc6470492 0x5ec3d6409f8886 0x1464240413382ee 0x1c720b1c52b1346))) (q (q (w 0x16ec11f40d981b2 0x1f7c38a4177827a 0x199c2a9827510b2 0x36438e8683049a) (w 0x36638e866706a6 0x774124c0ed0db9 0x196c29f430b810e 0x11a40f181c70dba)) (q (w 0x21c110830b0492 0x642044c08904aa 0x4aa0c8c0e70a36 0x191a095c19f0f72) (w 0x4ac3148263014e 0x1acc28d83510cce 0x14440f181c70372 0x4ae0c880e70442)))) (q (q (q (w 0x20fa0c8c72b0e29 0x9fc4d3864700e2 0x8cc38e82e9029e 0x199c38b822b045a) (w 0x1c540e386830db6 0x6e40f780f109ba 0x137438a81ab03da 0x6bc38286dd001a)) (q (w 0x78c0dc846909aa 0x22409586b30a22 0x1b72006c2490442 0x3436380bf0a7a) (w 0x1f14462852a80e3 0xf441fe833f0a2a 0x23c1d980a907ae 0x1c4c36d87170c8e))) (q (q (w 0x18a404481a10e0a 0x3436380d900e2 0x3436386b3016e 0x8cc0a58818801b) (w 0x4e42438a5c80e3 0x2dc29880d88113 0x157a047c6c70d66 0xf4c24f40a9817a)) (q (w 0x1a140c7863707f2 0xe1430d40bd8d06 0x28c15c40bf81a6 0x28e1b780d3017e) (w 0x28e051845f0391 0xb4c184832904a1 0xa6c27c84670eb2 0x34c1c2836f09da))))) (q (q (q (q (w 0x942051c0a3017e 0x28c1d183070692 0xb3a051c36f017e 0xbc41e440bf850a) (w 0x117c05f830706b6 0x34c051898d053a 0x1c9a051c29b09f2 0x205439c40bf8f1e)) (q (w 0xdbc128412b8ca2 0x147c14c89f28297 0x1384468414f89ce 0x6be1238540833f) (w 0x18dc055867b0179 0xee405ec6850cf2 0xf5404841c987de 0x92605188d6848f))) (q (q (w 0x19e4128c55d0d31 0x1a1440a809084ff 0x1a2433c81cb04fe 0xf82048c6370cf6) (w 0xd8c34785510172 0x18dc04889f90d0a 0x22c32a87708123 0x1042d8427f8182)) (q (w 0x15444a1427f84fe 0xefc1d687188537 0x8ac14d868f0f1e 0x29c019825f032e) (w 0x19ec3448679031e 0x242053c6370626 0x1a0c1a5855d10aa 0x9fc30e80a70186)))) (q (q (q (w 0x29c1f78392814f 0xfc430e41978d06 0x101425c81c506be 0xf341ec852b0172) (w 0x1a2428a818f0122 0x1a0c1f783710cf6 0x94433c80a70f62 0x63c031861884ff)) (q (w 0xdc1bf82f500da 0xb2c21a828b0026 0x1a1c12482ad058e 0xf2c0a5861d06ce) (w 0x1a2419b835506be 0x19e405387b10cf6 0x15441f080a504a2 0x4e341827f0d1e))) (q (q (w 0x19fc00983e90805 0x1a3c2a880a70f62 0x9fc347873304fe 0x15b2009c0a70f62) (w 0x72431b402f805e 0xf54048403784aa 0x19e400986850396 0x1a0c0098685006e)) (q (w 0x9c18b89f88027 0xee4295851707fa 0x4c133868c804f 0x1a32009c1970d0a) (w 0x4c340801d0d2a 0x1a0439e8682806f 0xc5c21c40918026 0x225c0b6877a814f)))))) (q (q (q (q (q (w 0xec40e580bc8297 0x24400e868507aa 0x24600986810d06 0x1a0c27f854d006d) (w 0x24434682670d0a 0xdc350868e806f 0x1a04048868d144e 0x124444340138026)) (q (w 0x6ec4d184a4806f 0xa3a048c20f05ee 0xa3423f80dd0b32 0x83c22084c903ae) (w 0x268a05ec2f700f6 0x83c22080bd0996 0x3762b781e4817b 0x16aa0b6c44b0ed9))) (q (q (w 0x21d20c7c93f0d3e 0x24fc478819786da 0x8c4116818e8393 0x72e15686ce831f) (w 0x92611c85330f59 0x9462ee85af06ad 0xa9424783db063d 0x228c1b9821484cf)) (q (w 0x113c1a242038406 0xb1c007802e84ff 0xec43f8402f859a 0x24c0fc80c6851b) (w 0x9243f4879900ea 0x6ec28a878f01ea 0x8cc3b440c78432 0x8e407a88c6851f)))) (q (q (q (w 0xa761d886b08537 0xae6388821b0da5 0x1ac4165c01d0d65 0x39c00942cf8d6a) (w 0x4d609a801285a7 0x194a174c18904e9 0x196381863300ca 0x1ce40ff89dd0ca1)) (q (w 0x21ec0e3818885eb 0x33411080eb03c2 0x173c00940eb83ba 0x1bbc0a2805c8313) (w 0x176351845b0152 0x156c0ef80bb09e5 0x9d205dc0c308a2 0x30c2d181b50142))) (q (q (w 0x276c1b4804e8143 0x6044a78846809f 0x19c41bb82450fe6 0x87c0ff801d077a) (w 0x60433280a88303 0x3ac050804f0a0e 0x157400680bb00ba 0x87c338819c809f)) (q (w 0x176006801d0416 0x30c4ac80690349 0x17cc4b6837680d3 0x9140a286d88143) (w 0x39c050812904ea 0x30c10f808b0106 0x13c2ae806900ba 0x122c335404f81d6))))) (q (q (q (q (w 0x514332405d8292 0x20e051864280d3 0xba2050c2f50e49 0x82c10f822f048a) (w 0x1be205dc0b701d6 0x1e3a073c7070146 0x13c0ff84fd02ba 0xb442b412981d6)) (q (w 0x5ac321844b0976 0x193431d83770dd2 0xed41d3815d00d2 0x233c1d283b10772) (w 0x3ac49f81290026 0x572016c00d07aa 0x2ea012c3a5004a 0x9446740698ab2))) (q (q (w 0x13c298802d0142 0x39404f402581d6 0x1c442fc80010086 0x13c00684fd0aa6) (w 0xb607580bb04d2 0x132c145883306b1 0x1f9c22083750822 0xd940ff86530142)) (q (w 0x13c2a98443001a 0x9401680eb0176 0x27e0ae800d0002 0x2ec04f85530e21) (w 0x154c05d409f804a 0x12dc25789bc8143 0x3ec032805b0e5e 0x7bc27b836901e2)))) (q (q (q (w 0x6e40a2826b0bf2 0x4c1b8802309b2 0x3ac05d86bf005a 0xdc4011846906f2) (w 0x1564050809f004a 0x14d435240258176 0xab4414889b0866 0x14ac1d286e90df2)) (q (w 0x3ec2a987270a2a 0x2ec0ff871f0f9e 0x4c075800d0cd2 0x1a439286b509fa) (w 0x1baa016c04f004a 0x94202dc3db054a 0x26540aa815904ca 0xdc402d87a5110e))) (q (q (w 0x7a408e40658896 0x26540aa8159027e 0x1e9442b88870712 0xeb41df8065053e) (w 0x112c3c784b9074a 0x127430140658a2a 0x194393409f8df2 0x108c04f87210aa6)) (q (w 0xfb427e8013005a 0x2ec13581ff127e 0x5ac00686b50c92 0x1c94075866906ee) (w 0xb6027802500d2 0x1c1c1de8553017d 0x2ec0128649005a 0x9607581ff009e))))))))) (q (q (q (q (q (q (q (q (w 0x2016c1490151 0x12d4012404f888e 0x26dc41a864880cb 0xb4006806500da) (w 0x254c000402d804a 0x1b409340658e72 0x3400e8365004a 0x34012806d032a)) (q (w 0x192a034c025096a 0x1a42288709106a 0x940368087005a 0x112425d4025801a) (w 0x243a034c3d5005b 0x28c357409f8146 0x2a623280128143 0x55a05dc1310025))) (q (q (w 0x120c25c8a5d03a2 0x1c7c459840f0e4e 0x1c8449f82a7055a 0x13e41c780bf81aa) (w 0xca426140e58e0e 0x22cc24b866d10b2 0x1922075c44f0aa6 0x1c8449f815b040a)) (q (w 0x49e0dd887f0896 0x19cc36480eb0e4d 0x44408b87ad031e 0x170c437802b0e3e) (w 0xdb427c8561017e 0x49c06d80e5099a 0x4383887f0eaa 0x6ec3348721127e)))) (q (q (q (w 0xd72015c44b0582 0x2fe334824b05f2 0x113c0758939029d 0x150427384d70cd2) (w 0x154c24b8503017e 0x3961518616817f 0x18a4318801d0c4d 0x4a600e800c824f)) (q (w 0x77a02dc2a900b5 0x26f40ef4131889e 0x33c144830d0952 0xa0c098835b0506) (w 0x4c60988282829f 0x102c3c1833305b9 0x4c40ef80c3081a 0x53c2ae8283019e))) (q (q (w 0x77a098c28300fa 0x740a7c67108a2 0xa0c36e81310db2 0x1f422c85f28263) (w 0x5942fb415583be 0x112c00984b901a2 0x34c2fa88bb019e 0x110c141830d0906)) (q (w 0x199a068c283029e 0x554009414f89d6 0x3440a786d882af 0x4c430182830516) (w 0x176141844300ba 0x1cfc241840f03bd 0x11c44cd40d18762 0xa2c36c80d10442))))) (q (q (q (q (w 0xa0c09886031176 0x4fc035802e81a3 0xe9c1d781cd05c2 0x120c3e284b9076a) (w 0x7d42298515063a 0x17c40a481df028a 0x17d445d828b04f2 0x4c430180d101a6)) (q (w 0xe2017c05d0506 0xb3416380fd0ba2 0xe9c1d7876b0bba 0x120c3e28a5d076a) (w 0x4c28a8597063a 0x5540a281f508a6 0x17c4017814903be 0x17445d828b04f2))) (q (q (w 0xa0c06880d30bea 0x4a017c1310c06 0xb14012403988da 0x346171832280bb) (w 0x1a6a069c4730bd5 0x940d441318442 0x52623a87a4828b 0x52a0a7c4730fc5)) (q (w 0x138c23c414b82e2 0x59628a81c482ab 0x1ff20b8c2b304cd 0x1114120418181b6) (w 0x6560d38012831f 0x4a070c0e10025 0x11bc009419d8362 0x69e2308012834b)))) (q (q (q (w 0x4a0d4c4550025 0x11c00941b18366 0x12e0258012808f 0x4a026c04d0025) (w 0x41c00940438086 0x38e0718012820f 0x4a074c0e90025 0x4bc009412d825a)) (q (w 0x42608681088027 0x8ea077c10d01dd 0x704038410d9156 0x4be3e285f880e3) (w 0x6ce10b86c10971 0x10720dcc4831269 0x2a0e2c22105a6 0x59c07741cd8c72))) (q (q (w 0x22d2077c41d082e 0x1b12025c0390096 0x10720b3c6c30146 0x4b20f0c1a709f2) (w 0x33406781df0352 0x1854515800a819b 0x213402583370c06 0x11142fa804d05a2)) (q (w 0x334142802f0886 0x183c4bc404b8db2 0x17dc0ce804a819b 0x1b7400084470436) (w 0x33e05186d908be 0x13e169804f0db9 0x13a105c0010db9 0x17f405186d9019e)))))) (q (q (q (q (q (w 0x13e1448285007e 0x82c22184470389 0xa1401f85fd005e 0x12a40d740cf8512) (w 0x17dc26b84890966 0x107420d891505a2 0x110c223804d0436 0xa1401f85fd005e)) (q (w 0x82c067804f0512 0xfc05186d8807f 0x1fd41dc857a807f 0x83c447404f80d6) (w 0x274409983d31326 0xb44808755098e 0xab443780fb1052 0x33e0dd84450a8a))) (q (q (w 0x9dc13a81fb044d 0x180a0d7c0c30aba 0x17dc0ce81af039a 0x3540718483019a) (w 0x13e40d381e1082e 0x17d20e6c289005e 0x133a0f0c44b0146 0x76c0ea896b01b6)) (q (w 0x2c1c1821900da 0x77c2fe8287055a 0x13e42fa80ef089e 0xbc2f882790146) (w 0x1b740e681e10512 0x7360c1810881df 0x21c03e82870705 0xbc07783ed004a)))) (q (q (q (w 0xbc0d381c481df 0x22cc09741c58512 0x111c20b85fd0906 0x180c00083b10886) (w 0x71411085810dba 0xa1417282f105d6 0xa24017802500fa 0xfa03ec0ef0db2)) (q (w 0x198a01fc5f903ea 0xbfc06a807b00e6 0x85c241841b0bf6 0x17d401f878f0f8a) (w 0x17c422184470896 0x1b641d8807d005e 0x3bc36c820b01de 0x180c00e86dc805f))) (q (q (w 0xbe07786d9005e 0x22cc2fc82290015 0x17dc0ce804b0bfa 0x1b7400084430436) (w 0xa1403e80ef0db2 0x180a005c02f02ae 0xbc4175800b0b02 0x3bc017815705ca)) (q (w 0xbe054895c8017 0x17e42fd89610db9 0x143c2ab854b0c06 0x2c3778a270bee) (w 0x2e00586ef08ba 0x125c2458285086d 0x140c0d485f90512 0xc5c07c82e6807f))))) (q (q (q (q (w 0xfc2fc404b87fa 0x1f61f681e4807f 0x1b2a033c1b100cd 0x1aba077c451144e) (w 0x238a097c6b70e8e 0x24dc0ea41578086 0x15ac10381bd125e 0x2a44ab41bd8b22)) (q (w 0x1044074879a838b 0xb4c27d41db8352 0x4d4074800a83bf 0x1b22074c9710316) (w 0x78635a8a270e9e 0x138c47f82a30c05 0x78403680a91046 0x78405481de83c3))) (q (q (w 0xb4c21e850c83bf 0x7c40ef83dd0152 0x77e0ef870706ca 0x2ee09a85b50175) (w 0x7860d2804d08a2 0x71416980e90e4d 0x6940268a270d92 0x3a635a81df03c2)) (q (w 0x118c22886110c05 0x694022800a834b 0x1ad445e8928808b 0x1c7c02286f901d2) (w 0x63c073404588a2 0x1ad411986bb085e 0x11439280010a2a 0x39e00080e681d3)))) (q (q (q (w 0x39c156818f1075 0x11439286b501ea 0x39e07486c9004a 0xb6c0b883990245) (w 0x1be405187070a2a 0x11439280e7088a 0x81c40b899281cf 0x6ec28a88a5046e)) (q (w 0xae01586b481d3 0x1922091c0450e4a 0x6f42cd8003018e 0x1b7c07a82490246) (w 0x39c35a85150e42 0xe38380a30df2 0x195c063c2330345 0x1b7c00180250d92))) (q (q (w 0xe35a80e70e42 0x7042d6865702c9 0x10bc1ec813f05c2 0x9436482330eba) (w 0x29ac07387210dbe 0xc1b283610a2a 0x3a42b941238d6a 0x3d412480b31262)) (q (w 0xc1b283610246 0x39c28a87210dbe 0x227412e40038d6a 0x1ad411886490426) (w 0x2fc39340e78d92 0x48e07380e98006 0x1c7c000809f0e0d 0x5ec0b984430246))))))) (q (q (q (q (q (q (w 0x1be42228878813f 0x1c7c02287250146 0x3541de81d88247 0x4d4324805d03fe) (w 0x674026827504de 0x111c22285530df2 0x1c7c09187070002 0xc39380450e4a)) (q (w 0x5cc11580e7004a 0x1c9c05f809f02f6 0x23b202ec0e70006 0x1ad438f80250376) (w 0x39c05f805d01ce 0x1d9202ec0030e4e 0x60200cc019002e 0x27e3b287e9040e))) (q (q (w 0xe32073c2070429 0x1ad2091c38f0636 0x3a438f80250fbe 0x154c0ce875a81d3) (w 0x3a40018727027f 0x596021800a81d3 0xb4a0bdc1e90391 0x1b2409a80d50d16)) (q (w 0xcc32441a581d2 0x69c0b281a48067 0xcc36441658d6a 0x6c40c5862b01d2) (w 0x298c4e6403382ca 0x28c01586f882cb 0x1c1c02287250066 0x35c0e786048057)))) (q (q (q (w 0x69434586b4834b 0x90c12e41a58a46 0x1d3406b81190302 0x1fdc1dd81a5019a) (w 0x1cc2218447036e 0x83c015800106ca 0xcc02e80030e42 0x11439280e90d92)) (q (w 0x27cc0c188008057 0x104414c81090de6 0x88428184971192 0x111c225871f0df2) (w 0x1c9401980030e4e 0x142bf40cd808a 0x27443cf83b70102 0x232407886b5000b))) (q (q (w 0xcc00187270dbe 0x438380a30df2 0x12040c02b019a 0x20438f86b501f6) (w 0xcc36f80a30df2 0xac06680010e0e 0x232c0288a4e800b 0x29841c5402b8326)) (q (w 0xefc2ee82950552 0x98c26485170162 0x175c10885290a5e 0x1b9c08e803d01be) (w 0x172c2c3858f0056 0x15b42b084210aca 0x1be41db87210dbe 0x274400087070146))))) (q (q (q (q (w 0x1c7a015c0e90d92 0x20615382ad1166 0x2324208844f0bc5 0x3ec3d9802a8163) (w 0xb2414580b10e3e 0x20435a83ed0066 0x438380a30df2 0x2060018727019a)) (q (w 0xac07880fb0501 0x28c37c80810076 0x33400087070d6a 0xae01980030e4e) (w 0x2044073830301a5 0xac10787fb0aee 0x1b2402e8033000a 0x8d401b400581d2))) (q (q (w 0xce12685368057 0xa4201bc0a30e05 0x2a02ec1a9020e 0xb4c20d40098012) (w 0x113c3304081834e 0x3360b080608163 0x53206fc497068a 0x9cc29084a3032a)) (q (w 0x22074c54309be 0xd2c00441078a3e 0x6a40ce83111072 0x2a08cc49706ce) (w 0xf0c0044007800e 0x25cc2f784070696 0xf9c00441618186 0x12242294183835a)))) (q (q (q (w 0xa7405e419581c6 0x6964e186c4817b 0x1aca0dbc0050e25 0x2420dec6b10002) (w 0x11c09a40918762 0x18840d382d30362 0x12e02583f88393 0x73e49f820f0762)) (q (w 0x1abc1d8832f0391 0x2f435741cf839e 0x2b60e780ad0392 0x24205ec4430435) (w 0x19f2048c0ad0dfe 0xb4c09881dd0516 0xa2c04040ad834e 0x1b4146837b0906))) (q (q (w 0x20604883b1015a 0x2463e8806307bd 0x1b5c0ae85e10095 0x206040804b8f2e) (w 0x1b0c36584450349 0x24434540818102 0x2b600087128123 0x1c1c37c871f088a)) (q (w 0x4a429c80818102 0x2642f441298102 0x1fa400a85070122 0x1c2c282820f0d16) (w 0xad2048c7050dae 0x154435883ff0456 0x1c2438282ad088a 0x20604081290dea)))))) (q (q (q (q (q (w 0x202094c0f10259 0x12245104081827e 0x4c610d81b6825b 0x15e20e4c0810072) (w 0xd6c16b828b0a8e 0x7240408039009a 0x12c36241c98d2e 0x18c1f989a28097)) (q (w 0x724025870680c7 0x7241cb80808393 0xf1403180308393 0x1fac34580150376) (w 0xa2c27780dc80c7 0x120c110841b0832 0xec43fa8a0e81bb 0x1fdc145832a839f))) (q (q (w 0xb4c05d41d98426 0x2040e4804d0072 0x3760ff80dc8103 0x1d9407382170901) (w 0x4fc04041c98fd2 0x30c16183808103 0x1b520efc039009a 0x4c20f0c07300f6)) (q (w 0x1b1a098c0810352 0x14e404081310a4a 0x144c1e682ec8263 0x120c1d8852707ee) (w 0x2fc18884bd066e 0x6742a984970352 0x4620f2c1310102 0x20409881e50aaa)))) (q (q (q (w 0x5340e381e28233 0xb4c110805d0052 0x6a400384110752 0x8840d5803e8053) (w 0xa401fc53105a6 0x46404081318a06 0x6ae33b86448233 0x1c1a031c67700c5)) (q (w 0x46435887050356 0x1d6c0af80e88357 0x140c1f4824d061e 0x24436287750aaa) (w 0x6ac1f78081000e 0x20409881190d62 0x3a617986188123 0x81c08cc5190881))) (q (q (w 0x6ec0ad82048263 0x21fc2bd809e82bf 0x1e4c09041ab8376 0x5cc0b6856083cb) (w 0x179424c82430c02 0x75c101839f01ae 0x1cc49f87f506ea 0x83c1d8881100f6)) (q (w 0xe7a039c0010e2e 0x1ca06bc9a30932 0x17fc0488531017a 0xaec14c800880e7) (w 0x22cc20882211002 0x1adc3578503092e 0x2440de84470896 0x1ce039822b017b))))) (q (q (q (q (w 0x46a0b6c0250d55 0x1d5401a81d10bbe 0xc0426580af0a5e 0xbcc1498a6b069a) (w 0x26dc275889100f6 0x112c1d885750c7e 0x17142c680bd0002 0x4ec2db85bd0b72)) (q (w 0x8ac0488531011e 0x111c056403580e6 0xd436480bf0e3e 0x34a01ac09100e6) (w 0xe7c4cd87550602 0x2762039c20f0376 0x8444d040ad8ae2 0x3ec08e8011015a))) (q (q (w 0x18344cd40ad8eee 0x29c1fe40bf8762 0x2fc12b834d07f2 0x24fc2b885ad0c02) (w 0xec44488231045a 0x3c4464864a814f 0x14bc0558159023a 0x2b405382111246)) (q (w 0x8c403983b11122 0x2b60488035045a 0x70c0f781230321 0x132c26480170602) (w 0x73c4cd847b0a5e 0x112c053821113c2 0xec444880ad088e 0x1262053c0350122)))) (q (q (q (w 0x73c4cd852f002e 0x22fc32540ad8762 0x230c04a83f7079a 0x144c43f827b069a) (w 0x12644e88527126a 0x8ac29880ad0bbe 0x112c22383b11122 0x26dc27580170002)) (q (w 0x132c43f40958122 0x48c1c78a6b056e 0x16ec2e285d30526 0x4e409b823f0b6e) (w 0x111c2258017012a 0x41b289b709d6 0x24429880a7011e 0xeec0694035806a))) (q (q (w 0x6da053c52b0a52 0x115c0664035806a 0x154424b89ab0a3a 0xb2c01a40ad86b6) (w 0x3ec3a18430819b 0x253c24684970b16 0x33404885510456 0x2b437b40cd806a)) (q (w 0x1c223844b0b16 0x7406680ad8122 0x269a01ac22b006a 0x24fc3d68131083e) (w 0x2322066c3b11122 0x6ec3aa411b839a 0x4348825c823b 0x4047803504aa)))))))) (q (q (q (q (q (q (q (w 0x4ee22386b6826f 0x2f2092c0350249 0x4ec09280bd8236 0x242092c091026e) (w 0xcb4083413b8276 0x14dc28488b31356 0x46c35586af0aa6 0x4ec048844b000e)) (q (w 0x49609b8125020f 0x34a0acc7e50121 0x1344069c93513a6 0x4240f5816b0996) (w 0xec410888c901e2 0x56446480f11392 0xd4130825d0156 0x4940488137036e))) (q (q (w 0x1e6432e876482b3 0x111c39487ad0226 0x111c01a86cb004a 0x5640928091026e) (w 0xd439587ac8227 0x7aa0c8c113024a 0x88407881f70372 0x13ac1d8828b1192)) (q (w 0x5640898191011e 0xd601a8125036e 0x4dc04884470b15 0x74056811b006a) (w 0xd60488137006a 0x53c08b82ab0591 0x228c101892f0606 0x11ec31f81930e9a)))) (q (q (q (w 0x131c0a340ad841e 0x2b42d380a701d2 0x13a431f8193031a 0xce421c40a7841e) (w 0x96c1a683fd0686 0x16b42f38601017e 0xec445185ab0ad2 0x6340c980ad925a)) (q (w 0x23c38980bf8332 0xd404880010e2e 0x5da078c13b01d3 0x4c4066816f00e6) (w 0xec4450889112be 0x6640c680ac80e7 0xd41d888a11122 0x70406940ad8122))) (q (q (w 0x462066c4cb09a2 0x3340f58177111e 0x228444880fb0f56 0x9436540cd8762) (w 0x14c403980ad019a 0x43898091006a 0x24d40f5407381e2 0x13ac04a80170932)) (q (w 0x228405f808f136e 0x6dc39483b1002f 0x1cc223844b022a 0x1ce01a809101e2) (w 0x110c039821b0179 0x3a4083809101d2 0x1cc448801680e7 0x3a408a844b0762))))) (q (q (q (q (w 0x5e0db8091006a 0x1ce38b80a70019 0x249402482bf0735 0x30403986f702f2) (w 0xd7c2a8801d0316 0x2440cc8505024e 0x9fc00b858b006a 0x1414093835f0316)) (q (w 0x5c01a80910332 0x111c1a2858a8093 0x49c1af80490886 0x62c04885050332) (w 0x740478017006a 0x9540254017802e 0x12a01ac0170e0e 0x22024c255002e))) (q (q (w 0x5c358404b8162 0xab41cb86f480e7 0x5c1f486cf0e0a 0x1cc04880350aa2) (w 0x125c08d894e80e7 0x24400b80730e12 0x12a01ac0350aa2 0x12e24b855106ce)) (q (w 0xaec02580490e0d 0x112c38486f51166 0x5c0488035088e 0x1b143ef8024806b) (w 0x1ac40488017006a 0x3aa024c0170e12 0x1c19a80090a12 0x154c1268a0d0a3e)))) (q (q (q (w 0x12424b80350d8a 0x84c0134017802e 0xd632180278156 0x22fc0cf805d0fad) (w 0x2972024c007092e 0x1b0a02ec139029e 0x2a039c93f006a 0x13414b4085810a)) (q (w 0x83c41640918072 0x29e0718134812b 0x2b60ce80b70bb1 0x53c2e482950639) (w 0x224497860701b6 0xed428a813914ba 0x6a420c4089874e 0x2f61d886c88163))) (q (q (w 0xec438440bf8d8a 0x34e003814c819b 0x2222071c0070fe5 0x1c43d40e9800e) (w 0x3c6003824e81d7 0x37a030c00700c1 0x8343de4007800e 0xe601c80a681bf)) (q (w 0x29e07b814b0241 0x2c207bc6750d6d 0x354241841109f2 0x1e3c19285288163) (w 0x1f7c35e41078a2a 0x674488812a8227 0xcc39c41158da2 0x1cb2019c3cd07aa)))))) (q (q (q (q (q (w 0xce38d80330226 0x6d432889bb0c61 0x454019812b1222 0xd0421280338da2) (w 0x15403341138e02 0x384419816880ab 0xd3c413405380a6 0x2743ed801a80cf)) (q (w 0x12bc43980128037 0x13940748549095a 0x164069810b03fa 0x189428f88bf0036) (w 0x15402980f100ce 0x6c41dc8047016a 0x44c31881410dde 0x2ac0958255079a))) (q (q (w 0xcc4fc8033041a 0xff43aa82fa8027 0x1bb44c182590462 0x6ec05587010e62) (w 0xf3c1e983b90066 0x27e4009871b0d7a 0x4e05186510066 0x1fda00dc0850115)) (q (w 0xbdc03d820f01ae 0x165438740338762 0x4e38d801300a7 0x1e042f781ad0bd9) (w 0x4b202ac0b90aa2 0x15740ef4059860a 0x86010861680f7 0x1574258827d02c1)))) (q (q (q (w 0x27600987250186 0x6ec04e89750da1 0x154392409d8d7a 0x4e04e87390026) (w 0x14a04ec4491435 0x6a009c71b0026 0x289c369401b808e 0x6e00d8622808f)) (q (w 0x59a029ca270d89 0x35e1b880d3944e 0xca070ca270d85 0x216c00440e98376) (w 0x42e2f781ad0306 0x1cbc35b80df0c95 0x37e009845101de 0x44e00980a90a1d))) (q (q (w 0x236c4dd80a50035 0xf5400985590c7a 0x14c023811300f2 0x8cc512401b8026) (w 0x18ec052c07907aa 0x44e03c83d513f2 0x194c270878b0c71 0x2a408980231046)) (q (w 0x37c00d801309ea 0x1c4405286b08227 0x6e06f801b0226 0x3bc513802d0d55) (w 0x1e4009804707aa 0x291403c40a58036 0x6c22880f681bf 0x29606f8013014a))))) (q (q (q (q (w 0x4c22887df0e5d 0x29435f801b014a 0x16ca00dc013087e 0x4a052c1ed0c5a) (w 0xf5401b40d781ae 0x2ea06fc0790036 0x1e9c0118703009a 0x35c00980a908a2)) (q (w 0x37c21d801b01be 0x1ac2054c01b01ae 0x2a438886c512c2 0x71403c8013144e) (w 0x34c00940a98026 0x114433a872e81a7 0x1cdc01b40d78026 0x6c05080d301ae))) (q (q (w 0x6e009843f0152 0x1c2435880fb1009 0x1b1421f801308a2 0x4c51380a90036) (w 0x155c05c810a8037 0x2a600d81b70026 0x14c39b843f0e21 0xbc22887090d62)) (q (w 0x6c0db80a90026 0x4c51385cc8037 0x11a054c0790036 0x1e4009843f0f76) (w 0x4c07782ad0036 0x117410d40d380f2 0x34e00d80d30026 0x4c069802f036d)))) (q (q (q (w 0x4c21f80d6805f 0x35c3ef802e81af 0x22017c02f0152 0x10344df835507c6) (w 0x6c1de82d9080e 0x6dc0098557074a 0x1e5405440d381a6 0x10fc01780d30d7e)) (q (w 0x1e3c35f402f8026 0x3a400d83b1041e 0x2a421f801b005e 0x6e03c80050026) (w 0x4e00d811f0025 0x124a00dc0c911bd 0x1d1a017c0e706fa 0x221a054c2ad0cb2))) (q (q (w 0x165c425876b055e 0x11140b889d50192 0x34e00980e7055a 0x22047c08f0e39) (w 0x26d439040d181a2 0xcec28040d788ea 0xb2416687d9085a 0x24fc00c801101bf)) (q (w 0x16ac0e48013088a 0x464fd876501ce 0x24fc00c800f01bd 0x215a007c013088a) (w 0x134c214842b0036 0x6ec28a89d100d6 0x1fa00dc013088a 0x16ac2bf801b001e))))))) (q (q (q (w 0x20544fd893f027a 0x6ec11b81ec801f 0x3e008800f0037 0x234c3b583f3116d) (w 0x4628a8a51074e 0x3240b8818f0d51 0x4c22289d5055a 0x299404d810680d7)) (q (w 0xac06985a90022 0x5c406489d50f1e 0x4c2228001055a 0x94c26d4011841e) (w 0xab43a388750fea 0xae00984450002 0xcec1da8201058d 0x37e246866080ff))) (q (q (w 0x39e28a84130f41 0x27540698097020d 0x4c222800102e2 0x129c0814097841e) (w 0x124a069c2ad0376 0x226009844b0112 0x15ac1e385890b8d 0x26d404487ef1032)) (w 0x24fc07e881507aa 0x3a6009844b0002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,123153825923159),(2,15033172055),(3,77380661425344924375326928),(4,14631420108),(5,132),(6,704564),(7,21103644623548494202708664273422614568),(8,2576128494085140561804167282597932),(9,983093),(11,17114497145),(12,37936842579973),(13,69822948237365),(14,123703179010133),(16,7859051647112213209148),(17,139649050722388),(18,1581108),(19,53330743664669),(20,9076838532340676722728),(21,262474421747415898583701356597),(22,3800452665382795665449),(23,117111142178869),(24,232759024621528839717965176836),(25,3579051195854760615986),(26,900773256620425281),(27,139652271947848),(28,905320293735661608),(31,1148544912061792296),(33,9195003944),(34,136904230830167),(35,139654687866944),(36,77078097838970447452274728),(37,140203236532430),(38,13490004008),(39,29319550552490896521216004),(40,14905446628856175190060),(41,136903425425472),(42,1148554259522560120),(43,38085074315868360375943212),(44,633895425633972653187442966660),(45,4949452701289053853503239628644425),(46,3320765255824525713461),(47,32945590051500394952376348),(48,77078282337941882249027756),(49,262472607989738079968081387560),(50,76775940166527386445865045),(51,7637870877608305229969),(52,38387195238940657974698025),(53,2576128494085140561804166611509292),(56,2576140865928935305203199806636073),(57,109964048474184),(60,983126),(61,123708548587560),(62,7859159749997756579892),(63,3837359658831538864188),(64,1148544363044741160),(65,14294777884),(66,1745045),(67,14295408692),(68,314466089528994048025710469161),(70,698236568946338024480699547666),(71,8456421440),(72,117111747321896),(74,12885401653),(75,21103644623548192081934231106505580577),(76,418865005472260125),(77,418870503634346005),(78,3800358072196757004296),(79,32038563600351852950093842),(80,14294777910),(81,1745097),(82,17614238553306833221347592050521292844),(83,4685941425711475925000),(84,77380661150554969770483785),(86,106107100438568),(88,1040448619226136613),(89,391858251249393671),(93,1044961568394117160),(94,1008911875889078336),(95,1008922877649199168),(98,21103644531929143198848045331077283846),(99,38387305941911552959938615),(100,572014332448677958),(101,26643054691),(102,1035944469373657181),(103,171522419651779695392949513425079096483881),(104,127008224485582),(105,3800421132487614701613),(107,123153826013271),(108,869282697469149239),(110,70123748560647611488903220),(111,1153049063056842863),(112,136902620020800),(113,1153045212618424492),(114,959356890516594748),(115,4685909891719534911533),(116,21103644621072614234818373113684000809),(117,106115489988780),(118,11074052148),(119,16710942784),(120,17114325164),(122,69822679785517),(124,6376087612),(126,69825498636335),(128,2150190453584585946956089062998020),(130,2150158273491089243907087965470759),(132,11678310441),(134,314465183056012789434508877868),(141,140203236253737),(142,30240126902313),(143,2040033),(145,5839142991),(147,1117016416874266640),(148,1044931881579380775),(151,1035937871766937654),(152,53332018683957),(153,61026586763311),(154,1044931881580167208),(159,17114341416),(161,807168341448865030987638505513),(162,110511656534068),(164,33551455035463848864268334),(169,1117016416874659904),(170,9408911450314413629510),(171,1013427027099820072),(173,3837170492802037260324),(174,14227873885),(175,2150192929464553828238399742648326),(176,1153045214564884673),(177,2150163217090148449205513728860164),(178,32734795242288337422743018450180448322),(179,105558754000960),(182,4295409716),(184,69825901289551),(186,30239925592079),(187,38085074315869460088864812),(189,17614360247762943568253731528771952644),(192,262460819782265594581468094482),(193,9445746398265291145376),(194,4685945929314257789010),(195,53331481567249),(196,16712122408),(199,314473344080171035315707240492),(202,127007888613416),(203,56630687899667),(205,32038895664264827462058000),(206,12953460776),(208,123709286785110),(209,38387305941911552959955004),(210,116561118298176),(211,1908776),(212,15638257704),(213,2150143408538362590585680780476420),(214,1153045214363558048),(215,1013416030843011125),(217,4685941398223551012872),(219,1835104),(222,14227931190),(223,549493036447866899),(227,12550823988),(229,5192928275054083547768540939870249),(235,50581561843748),(236,8560027891123360374813),(237,127007888285736),(238,103365100077108),(240,32946364855288285513293830),(241,1098976176620339252),(242,2109548876654053458386376405860356),(243,8523595838),(249,4685968447310448222249),(251,134156258173124),(252,571990141984759834),(260,314470321470447075263718572076),(270,8302030245798761529416),(272,2007092),(273,1153061707440578720),(286,106115690905654),(291,314468810091766577252920623133),(292,572024226576769071),(296,144297005485757288962770558487691243569168),(327,4685932398172464144437),(333,14905541226988338339893),(334,116554742865974),(335,8523472967),(336,123709353992340),(343,468430990793498671),(344,292768064330965033),(348,76775349789647836401115189),(350,9408965512752067567806),(359,116556353503286),(361,11073388584),(364,10805313564),(365,50033618231368),(367,544992184458731561),(368,15053020595190753755202),(375,32039854998555396451901444),(377,14647097636781151133702),(394,81917978796085),(396,123709756710964),(400,314468810054886610900305330238),(403,53332421566496),(408,572014332582895624),(414,1010191111911868859714204352529),(435,140203236532443),(436,117107183362100),(451,4161200181),(459,17114603721),(462,123709756612801),(464,7859258839080666636340),(468,15503564852),(469,139646433140789),(480,2150173130585465956269840052797468),(482,2150143411560750917590800148955157),(501,1148555906574876724),(506,1153058410180812852),(509,436896997912944672),(512,120960574365829),(516,900789750972612661),(527,50583239565331),(531,9408839381174766108724),(535,67074571878445),(541,53332622712886),(542,9113736524087724113972),(543,2089209),(544,67076719550524),(550,38386789261939053112442908),(552,2040039),(553,129757875970212),(564,124805576818740),(574,2576128492272010163367046256451637),(575,59379802447925),(578,200118431744044),(585,6174498869),(586,1648386740299874350),(589,1153045212618424485),(592,9445881510652964102334),(595,8255103046),(597,67076719624269),(600,1013427027905618080),(604,8523710524),(608,3579051195854425088053),(632,436895897998598161),(637,1121523864859607092),(643,136354543075356),(662,14227783733),(674,468430991934283783),(679,59379802447901),(688,1751936540138848260),(689,1144038014638342265),(691,314473645610591117377687666760),(692,1751958533056086060),(694,1842008532686258180),(700,123709286195228),(702,3252501),(704,8302016734450123636857),(705,14942322109752514502662),(706,3318043),(709,1035951623581409382),(710,3318049),(713,38387490409355038364647468),(718,3252519),(720,572010484694786101),(722,14499618272979467206722),(723,1783483730447679532),(724,14942340130748496445506),(725,1819512527466643500),(726,1842030525603495980),(735,140203236327617),(736,53330676531229),(746,3318087),(749,127558516842548),(752,116561118134333),(754,200118431686700),(759,1153045213960839328),(763,12885983296),(765,1081398),(783,1842030526073380910),(790,6510305367),(794,116554004340786),(796,59380137893917),(800,5963711797205984335449634971492356),(807,88517196365909),(815,53331481927712),(822,140203236376776),(823,7248248891),(826,571992890495377449),(827,3579060193707361107997),(837,35737819324452),(840,12885606461),(846,14295728180),(854,4685941398223551012902),(878,1081430),(881,551278538056528997677131735270465764425760),(893,1035937873579024425),(895,12885778485),(913,292763115588919313),(931,56631157776457),(932,8254898231),(937,51682885673030),(945,59927746158624),(949,262470492037476332793191841836),(954,954851638131720256),(963,1040445326731427912),(964,67076719288349),(967,8523579452),(968,571992890495352870),(972,32989040255012),(980,468400752277233669),(981,468430989786751023),(982,34088551882790),(992,4362575926),(994,8523710556),(998,9371513496329654018101),(1004,3691421734),(1007,56628540252201),(1013,35737819324436),(1034,69825498357789),(1047,1035937873579024438),(1051,25389656068923176257732614),(1053,495453140528324678),(1060,6308945939),(1063,123709957939393),(1067,8523726942),(1071,134155922341997),(1073,69824693108765),(1075,571987392802971689),(1077,126458065109075),(1079,3837386691973973729321),(1084,4058752127208035786790),(1087,30239925542919),(1091,8523726910),(1094,876604),(1101,3837386676580274069545),(1106,69825297080375),(1113,17114652870),(1124,17114652838),(1132,973052910991602402545413726274),(1134,67076719386653),(1143,463906499438460975),(1149,1153045213558153376),(1158,123314344747336098625716290),(1165,4685936918815998386249),(1167,463922444504834121),(1173,69824693149725),(1178,7248511027),(1181,8486403099393105141824),(1182,1153061709118496990),(1183,67),(1199,382836208453361669),(1200,572010484829003831),(1201,959374476796403762),(1204,30240126771220),(1211,69823350890549),(1212,35737685082148),(1214,436884902144081949),(1227,544994385696464934),(1230,67076383744045),(1233,50581092057133),(1234,391858251249369095),(1235,2150098843603716459575852614696964),(1236,14832099388),(1240,4649056922774018572317),(1242,69826371133527),(1243,53332153114644),(1250,140752589668497),(1253,4058752127208774099017),(1256,3691298835),(1258,572013783632502857),(1276,53332622712861),(1280,119687567288493311217205314),(1288,69825498636350),(1290,69825498636373),(1311,572013781887410217),(1320,572024229798355023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2581228 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1544336811b0941 0x3f404485aa81ef 0x40e009844b0002 0x17401e80a70ed5) (w 0x4c22580c904a2 0x5c406485a90206 0x4c225800113aa 0xf412840a7855a)) (q (w 0x32405381b301ce 0x112c00089d502e2 0x1c42053c2ad0026 0xed448640c9802e) (w 0x41e0d086c68207 0x4085c3650309 0x4560ce81ae8227 0xb52003c0071279))) (q (q (w 0x2208bc787068e 0x1c7400b83670122 0x45c36386b3051e 0x4c160804d00f6) (w 0x24638a81a9127e 0x1b1c08381950229 0xd2c1f28006822b 0x1c743368551000f)) (q (w 0x2443598115051e 0x24649f87150352 0x45649f828f0d65 0x26a2048c091036d) (w 0x60c0b04095812a 0x45e061855d0962 0x1e2a880070095 0x12e03689690c79)))) (q (q (q (w 0x4a036c1db0015 0x24fc1474119859e 0x1b408c80170e22 0x2440028013003a) (w 0x16402181348233 0x6742ae849b01c6 0x1b408c815300f6 0x24400285050352)) (q (w 0xa8c00540598026 0x83c35b81bb12c6 0x1400980590b16 0x55c005406d8122) (w 0x162c03686cb01c7 0x4c048800500b2 0x1b6013863a80b3 0x2462118059127e))) (q (q (w 0x65419680f10091 0x12628188b30cda 0x1bfc048837100c5 0x24612a842300b2) (w 0x191a078c06300b1 0x24408cc93f004e 0x75a048c42300b2 0xee410c86390162)) (q (w 0x2c6323842300b2 0x4962be859d0c81 0x7540e980150061 0xed424940318376) (w 0x5cc0188a01047e 0x4942dc83870fb2 0x74c0ea888d002a 0x16433b81bb127e))))) (q (q (q (q (w 0x24402486d2824b 0x8c09481ea8093 0x9dc13685530456 0x6ec05b81a9033a) (w 0x244058812503fe 0x28c024842306e2 0x2c604886ab0093 0x12405885bf0d7d)) (q (w 0x19dc31e40498146 0xc2092c0590163 0xf5433b81e7015a 0x2441b88125015b) (w 0x18ec21180590092 0x108c02c8049102a 0x108c02c87890c8e 0x1b12024c0490a2a))) (q (q (w 0x5c15c8961142a 0x45436340918026 0x16400b80910e3a 0x6a400980490846) (w 0x1c4401986d28123 0xce00981bb002e 0x4c00b83ab0e21 0x164c3a941158092)) (q (w 0xf544da80ad114a 0x145412480f500b2 0x2440dd8635024b 0x24608a80490846) (w 0x1ac2094c5a10d61 0x108c02c812b942a 0x1acc08a80910092 0x18c05840498122)))) (q (q (q (w 0x5f2031c3710dfe 0x5d43d58133055e 0x7b2048c1bb01fe 0x592058c1bb02ee) (w 0x124c01780f90606 0x24fc05882070cde 0xab404880d30dfe 0x4c49d86c30e8e)) (q (w 0x5ec04d83c4805f 0xdc406981ef02c6 0x5410781bb11de 0x101a048c68b0fd6) (w 0xfa42a88223043a 0xbc04887030172 0x6dc37f80590092 0x19dc325402f80c6))) (q (q (w 0x154c13840638092 0x20da048c0b703fe 0x4c2228545032e 0x194c12680908137) (w 0x19dc1b880630136 0x18e01786770c86 0x18c048c0e3036d 0x264131402f805e)) (q (w 0x8b408089a302a2 0x54323806f070e 0x1b1c10787eb0f32 0x1c5438b81bb127e) (w 0x36200ac049005e 0x560178015016e 0x124365872901e1 0x560518014805f)))))) (q (q (q (q (q (w 0x9c32540638d56 0x26e024893f00b2 0x190c015c93f0055 0x1bfc49f8027041e) (w 0x22031c0630136 0x2e40d685ef0446 0x6dc35f80b18aa2 0x18e051801500c6)) (q (w 0x18c00a813f0d7d 0x18c00a86b280c7 0x1b0c07a818e802b 0x4c4da86cb0d56) (w 0x26c01586ae80c7 0x1bfc0318961041e 0x1aa015c0150092 0x1b3435586c301a6))) (q (q (w 0x2641e0409b927e 0x11cc18183db07b2 0x12e43c781e704be 0x266119820f127e) (w 0x2de02c809b06e2 0x12e400880970ec5 0x83c05b86b90d5e 0x24fc01580590136)) (q (w 0x2b40974011802a 0x244015c04907aa 0x46008801506e2 0x82408685850119) (w 0xc4452829b14a2 0x24fc01780f51092 0xf5428a853b136a 0x460518010805f)))) (q (q (q (w 0xc0c1ca83f30641 0x97c25c878f03ce 0x8cc1078717127e 0x23600880150d66) (w 0x3d438b8371001d 0x4438a86f7002a 0x55c36e400f8092 0x234363800f0e26)) (q (w 0x4435980a30022 0x460328710801f 0x5603189610251 0x16416789770135) (w 0x14140408011002a 0x560098049001e 0x441781850249 0x4c1ea802b06ca))) (q (q (w 0x1ac37a402b8092 0xb3c00e80f50e16 0x540158059036e 0x20449f85050022) (w 0x460098049001e 0x6740ff803901d5 0x1afc0db80330982 0x3c04087110ac6)) (q (w 0x13416080130092 0xa3c36540158022 0x1ac2015c93f0d6e 0x12ac0158113005e) (w 0x1241ea87890dfe 0xae00a8515001e 0xb3c00e809902a5 0x3c282802b036e))))) (q (q (q (q (w 0x1f12015c013002a 0x26dc059837503c2 0x1adc384886b019a 0x44160800f0092) (w 0x44c056402f802a 0x42c0de403387aa 0xf5401780330d62 0x5600a802b001e)) (q (w 0x4400a807b036d 0x3c29640118056 0x464363400f8022 0x56391800e8023) (w 0x1b1a015c117036d 0x258431e402f92ee 0xb32017c815005e 0x11fc17e81430602))) (q (q (w 0x2940878111071e 0x1f7c3ec804f0206 0x36c2d685d507a6 0x8c411680510062) (w 0x83c3f58979004e 0x21fc08e893f0562 0x1b2a019c00f0376 0x120c06a80cf08a6)) (q (w 0x18f431c815f02ce 0xbc008887f0066 0x1bfc1b8893f0376 0x1aaa017c013001e) (w 0xbe49f802f00da 0xb6404580210015 0x1e6406a818100de 0x1fac18a8231045a)))) (q (q (q (w 0xce00782b1041e 0x22c2fb80950801 0x7c01040398172 0x2e404585f700ae) (w 0x474019804b0072 0x6dc00786ff0376 0x104005401f805e 0x188406080850116)) (q (w 0x7c355863b002a 0xb3200ac02f036e 0x1f1424285e505fa 0x7e49f83310206) (w 0xf4057865f0dc5 0x16b42c68601003e 0x24fc04485ab0ad2 0x219c08e8815001e))) (q (q (w 0xdc405186f7001e 0x7e12a808f0e2e 0x18b41c8829f08f9 0xfbc49f83d501ae) (w 0x5bc0c381e48043 0x269c30487ad090a 0x1d424981810ada 0xee431c815f00de)) (q (w 0x47449f808312d2 0xbe00781bb10fe 0x3c08e81bb00ad 0x124c1da805c8067) (w 0xc4316817707a6 0x47449f8033070e 0xb82018c021001e 0x2bc32f83fb064e))))))) (q (q (q (q (q (q (w 0x5bc2c38121007a 0x1eb406d856d0ac2 0xc4079815b13a2 0x3c0dd887f127e) (w 0xce4d387d88063 0xee403780750926 0x24fc017803112d2 0x95400f800f023a)) (q (w 0x16fc394402f86e2 0x1cd405186fd1396 0x84017847508ee 0x66a00fc02b003e) (w 0x1ea419882cd067a 0x6ac1b580190076 0x32c0df84d3013e 0x6ec00d85a70b5a))) (q (q (w 0x474035851510ce 0x5200cc93f001e 0xe9c082401b803e 0x3a407386ad133a) (w 0x1454007893f014e 0xf5425580a101fa 0x1ae400a8255036e 0x45c28a801b0d66)) (q (w 0x8f4054401f802a 0x28405185bf0d6e 0x7c35f85530d66 0xca00ac01b002a) (w 0xec4098895f083e 0x47449f87170e0a 0x3c00a81bd036e 0x401087108037)))) (q (q (q (w 0x6f400b81b70036 0x41a00dc013002a 0x6c2b181bd12ee 0x7e0098015002e) (w 0xf342c080df10ad 0xe7442788fb08be 0x4c00b85630dea 0x24c0fc40218aba)) (q (w 0x57c037878f018a 0x8400c89690432 0x1c2c0dd887f127e 0x404c81530eea) (w 0x158c00781bd003e 0x5400d83ef002e 0x1cba00ac0130a0a 0x2c401b401988a6))) (q (q (w 0x28c22584088037 0x7e00a800f0026 0xdc2df803502cd 0x24fc05186fb003e) (w 0x4c00a844b06e2 0x45c0b3401f801e 0x1bec07b80370cea 0x5422583710146)) (q (w 0x7c0db800f0026 0x4c00a844b0142 0xae296801f801e 0x27c2d382f30c89) (w 0x6ec43f8849114a 0x3d4433881507aa 0xfbc49f80d70256 0xbe015801f001e))))) (q (q (q (q (w 0xac01787cd0e21 0xae009801f002e 0x54c00e80c30041 0xb3c2b18675020e) (w 0x112c282802b036e 0x7c00b800f002a 0x4e006800f8026 0x3c0d385db0449)) (q (w 0x11a40ee81e3038e 0x3c1698221010e 0x191a00ac00f004a 0x7e363851511ba) (w 0x3ec248807103d5 0x14542178313110e 0x1a4406340218466 0xc6415080090042))) (q (q (w 0x5449f87170e26 0x1b1c007801f010e 0xe9c02d8148803f 0x8e4255844d074a) (w 0x91c5088857005a 0x1b440b386cd0896 0xdc411083d512c2 0x3c0438515127e)) (q (w 0x1e3c0ff869c8043 0x2e41a58405074a 0xa8418c800907ce 0x84001800f010e) (w 0x342001c015003e 0xa00fc3e707c6 0x42001c00f004a 0x1c72008c00f004a)))) (q (q (q (w 0x4600887130162 0x3c051802500e5 0x169430f807e8043 0x8c424a860b0c26) (w 0x21e41e983cf1136 0x3ec01682ad132e 0x40a015c44b127e 0x120c29485270c3e)) (q (w 0x144c030816b097e 0xc4c19482bd0212 0x232408d8503092e 0xea449f866d1166) (w 0x194c326800f089e 0x24fc013802b0c96 0x17a013c0110146 0xed403f85271362))) (q (q (w 0x131c24a860b0b4a 0xf3c44d886f055e 0xb4156887907a6 0x3c225893f01f6) (w 0xe8420a807c8057 0x120c294852703fe 0x109c2898061097e 0xcb419482bd02aa)) (q (w 0x46c2818497054e 0xea4227866d1166 0x1b34369802b0d96 0x28c0128087004e) (w 0x54010800f0022 0xab416f40218006 0x194c1d2854e804f 0x7c05c8483080a)))))) (q (q (q (q (q (w 0xdc4011872f0032 0x21c15080090696 0x9c058800f0632 0x15440e586ca8033) (w 0x6436983e501ee 0xa8400480a3004a 0x3c2258319010e 0x4401080050036)) (q (w 0x272002c0150006 0xff2004c03d0332 0x20ec24a860b11b2 0xab41938449127e) (w 0xf4c4be82310023 0x84c05583b913f2 0x9436887310ca2 0xfac15e4019801e))) (q (q (w 0x1cb4459811b0a06 0x1c0401280870032 0x3c05181b70e72 0x1439c807900aa) (w 0x392001c003002a 0x21c3e085fb01da 0x3c001800582da 0xc28280788007)) (q (w 0x6e1ea843a8033 0x2a00fc55707e9 0x11405c808b06d2 0x640018961010e) (w 0x8c27d4021801e 0xc1b8845d087e 0x860108023801e 0x16010800f0009)))) (q (q (q (w 0x38400a80690045 0x1407780190146 0x7c0db40158006 0x5400780030442) (w 0xe007800502da 0x2ea002c0dd0f89 0x194a005c00b0086 0x110200ac71103b2)) (q (w 0xc36280bf000a 0x16007851507de 0x10ea00cc0250da1 0x57400a83d512c2) (w 0xc00b82d3034e 0x159a00ac00f0026 0xd9428a844b05b6 0x258435881bd053a))) (q (q (w 0x160c028401f8006 0x8444d287490246 0x149c2978935094e 0xa2c39781f70906) (w 0x41ba844b088e 0x1afc39a83b106ca 0x88400a801f0e22 0x3c0098003002e)) (q (w 0x69c01f800a8003 0x2a00ac00f05a6 0x69c00a843d0052 0x1af44b0873905a6) (w 0x3c00080130006 0xdd403b82ee802b 0xff41d88365136e 0xf4c05583270762))))) (q (q (q (q (w 0xb04328801f93f2 0x86001870f0e62 0x1c0400184f10e1d 0x247c1e980108047) (w 0xb8c03340118762 0x2324336810902fe 0x1cb2013c00f0752 0x170411880270022)) (q (w 0x18c405a86510156 0x5401087010046 0x1cc435e89610e72 0x400980030e1e) (w 0x110c16980048003 0x9400b86d3034a 0x217a002c00f0006 0xdd43e286cb0516))) (q (q (w 0x6941108005088e 0x2f41b280170da6 0xc01283ef0d8a 0x640008013001e) (w 0x1c42000c00f0002 0x1ac421f800d12c2 0x16007800300a6 0xf544b0864f0289)) (q (w 0x7c3294013801e 0xb0400980470e6a 0x5b400d86be8027 0x1421f800d0026) (w 0x622009c00f0002 0x117400182d3087a 0x4200ac00f0002 0x194c05585c10462)))) (q (q (q (w 0x1cd43978703002a 0x1421f8a15008e 0x4006801308a2 0x246c35f4011801e) (w 0x1400886b70d5e 0x4c228800d087e 0x2a000c00f0002 0x3c21182d3034e)) (q (w 0x1b140648a3f000b 0x2e0078003004a 0x2c11985e10345 0x1b1408f870f0192) (w 0xc3858707004a 0x2e0078001127e 0x5b2006c00f0049 0x40db400f801e))) (q (q (w 0x1e4421780708023 0x8cc0f98491091e 0x5c2b181530a2a 0x141a009c0fb0a0a) (w 0xc08f80159256 0x47c1cb87388033 0x271400481268037 0x1c0439c855107d2)) (q (w 0x6400d8003023e 0x44001800d0026 0x54a002c00b000a 0x340088005023e) (w 0x1a4443140058006 0x3400b85630af2 0x44005801d0006 0x1ce400180148013)))))))) (q (q (w 0x2c08f844f000e 0x4408f80050e5a 0x2408f86d10012 0x218a002c011001a) (w 0xc358863b0f82 0x1e002800f000a 0x1afc00b811f0d79 0xc00286b5000e)) (w 0x2 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h62 h64 h75 h76 h78 h79 h92 h108 h114 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2581228 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1501,Z2476,Z3810⟩,⟨(R Z483 u12 12),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2746 85) 101),Z4023⟩,⟨Z956,(R u37 Z1911 37),(R u121 Z3027 121),Z4111⟩,⟨(R u85 Z1159 85),(R Z2166 u108 108),Z3418,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1537,(R u114 Z2593 114),(R Z3902 u91 91)⟩,⟨(R u79 (R u75 Z769 75) 79),(R u114 Z1755 114),Z2849,Z4043⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1972 37),(R u121 Z3144 121),Z4135⟩,⟨(R u120 Z1215 120),(R u101 Z2311 101),Z3506,(R u120 Z1215 120)⟩⟩,⟨⟨(R u76 Z178 76),(R Z1578 u15 15),Z2646,(R Z3948 u78 78)⟩,⟨(R u76 Z821 76),Z1818,(R u120 Z2909 120),Z4066⟩,⟨(R u85 Z1062 85),Z2029,Z3259,(R u85 Z1062 85)⟩,⟨(R u57 Z1248 57),Z2351,Z3613,(R u57 Z1248 57)⟩⟩,⟨⟨Z401,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 (R u114 Z2686 114) 120),Z3992⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121),Z4086⟩,⟨(R u85 Z1106 85),Z2059,Z3318,(R u85 Z1106 85)⟩,⟨(R Z1337 u92 92),Z2411,Z3670,(R Z1337 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u62 Z1510 62),Z2485,Z3817⟩,⟨Z505,(R u101 (R u65 Z1704 65) 101),(R u120 (R u114 Z2792 114) 120),Z4028⟩,⟨(R (R Z983 u67 67) u91 91),(R u101 Z1934 101),(R Z3100 u92 92),Z4117⟩,⟨Z1180,Z2181,Z3470,Z1180⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1552 u78 78) u126 126),Z2607,(R Z3908 u107 107)⟩,⟨Z792,Z1770,(R u120 Z2888 120),Z4049⟩,⟨Z1034,(R u101 Z1985 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z4148⟩,⟨Z1220,Z2333,Z3522,Z1220⟩⟩,⟨⟨(R u76 Z185 76),(R u79 Z1587 79),Z2657,(R Z3952 u78 78)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1842 u44 44) u164 164),(R u57 Z2924 57),Z4070⟩,⟨(R u85 Z1069 85),(R u120 Z2043 120),Z3263,(R u85 Z1069 85)⟩,⟨Z1288,(R (R Z2379 u78 78) u126 126),Z3639,Z1288⟩⟩,⟨⟨(R u1 Z414 1),Z1647,(R u120 Z2690 120),Z4000⟩,⟨(R u114 Z925 114),(R u101 Z1892 101),(R u121 Z2940 121),Z4093⟩,⟨Z1128,(R u57 Z2074 57),Z3323,Z1128⟩,⟨Z1352,(R u79 Z2418 79),Z3742,Z1352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u62 Z1515 62),(R u121 (R u114 Z2516 114) 121),Z3824⟩,⟨Z674,Z1727,Z2824,(R Z4034 u91 91)⟩,⟨Z992,(R u101 Z1940 101),(R (R Z3104 u92 92) u108 108),Z4123⟩,⟨Z1190,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3489,Z1190⟩⟩,⟨⟨(R u1 Z104 1),Z1558,(R (R Z2616 u59 59) u179 179),Z3915⟩,⟨(R (R Z799 u12 12) u15 15),Z1775,(R u120 Z2895 120),(R Z4054 u91 91)⟩,⟨(R Z1039 u92 92),(R u101 Z1997 101),Z3211,Z4156⟩,⟨(R u120 Z1226 120),(R u62 Z2341 62),Z3559,(R u120 Z1226 120)⟩⟩,⟨⟨(R Z272 u5 5),(R u79 Z1599 79),(R u114 Z2675 114),(R Z3958 u78 78)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1867,(R u57 Z2928 57),Z4076⟩,⟨(R u21 Z1077 21),Z2048,(R u120 Z3298 120),(R u21 Z1077 21)⟩,⟨Z1305,Z2385,Z3645,Z1305⟩⟩,⟨⟨Z466,(R Z1655 u92 92),Z2700,Z4012⟩,⟨Z936,(R u101 Z1898 101),(R u121 Z2944 121),Z4101⟩,⟨(R u21 Z1133 21),Z2117,Z3351,(R u21 Z1133 21)⟩,⟨(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),Z2437,Z3756,(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u62 Z1519 62),(R u114 Z2589 114),Z3868⟩,⟨Z687,(R u114 Z1750 114),(R u120 Z2838 120),Z4038⟩,⟨Z1002,(R u37 Z1961 37),(R u62 (R u57 Z3112 57) 62),(R Z4128 u107 107)⟩,⟨Z1199,(R u37 Z2290 37),Z3496,Z1199⟩⟩,⟨⟨Z151,Z1571,Z2642,(R Z3944 u78 78)⟩,⟨(R u79 (R u76 Z810 76) 79),Z1791,(R u120 Z2903 120),(R Z4059 u91 91)⟩,⟨(R u21 Z1046 21),Z2016,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4166⟩,⟨Z1235,(R u62 Z2345 62),Z3609,Z1235⟩⟩,⟨⟨(R u79 Z334 79),Z1614,(R u120 Z2680 120),(R Z3985 u91 91)⟩,⟨Z895,(R u37 Z1873 37),(R u121 Z2932 121),Z4082⟩,⟨(R u21 Z1083 21),(R u120 Z2053 120),(R u120 Z3308 120),(R u21 Z1083 21)⟩,⟨(R (R Z1313 u58 58) u154 154),Z2394,Z3661,(R (R Z1313 u58 58) u154 154)⟩⟩,⟨⟨Z478,Z1659,(R u37 (R u21 Z2720 21) 37),Z4019⟩,⟨Z944,(R u37 Z1906 37),(R u121 (R u114 Z2980 114) 121),Z4105⟩,⟨(R u21 Z1143 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3372,(R u21 Z1143 21)⟩,⟨(R Z1470 u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3769,(R Z1470 u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u62 Z1504 62),(R Z2482 u108 108),Z3811⟩,⟨(R u76 Z499 76),(R u101 (R u65 Z1692 65) 101),Z2753,(R Z4024 u107 107)⟩,⟨Z959,(R u37 Z1913 37),(R u121 Z3036 121),Z4113⟩,⟨(R u85 Z1166 85),(R Z2167 u108 108),Z3420,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1549 u78 78) u126 126),Z2594,Z3903⟩,⟨(R u79 Z774 79),(R u114 Z1758 114),Z2850,Z4044⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1973 37),(R u62 Z3166 62),Z4136⟩,⟨Z1216,(R u101 Z2320 101),Z3517,Z1216⟩⟩,⟨⟨(R u76 Z181 76),(R Z1579 u15 15),Z2647,(R Z3949 u78 78)⟩,⟨(R u76 Z822 76),Z1821,(R u120 Z2910 120),Z4067⟩,⟨(R u85 Z1064 85),(R Z2034 u56 56),Z3260,(R u85 Z1064 85)⟩,⟨(R u57 Z1251 57),Z2356,Z3632,(R u57 Z1251 57)⟩⟩,⟨⟨Z403,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u114 Z2687 114),Z3994⟩,⟨(R u114 Z922 114),(R u101 Z1889 101),(R u121 Z2937 121),Z4089⟩,⟨(R u85 Z1107 85),Z2064,Z3319,(R u85 Z1107 85)⟩,⟨(R Z1338 u92 92),(R u79 Z2412 79),Z3689,(R Z1338 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1511,(R Z2486 u108 108),Z3820⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1712,(R u120 Z2795 120),Z4029⟩,⟨(R (R Z988 u67 67) u91 91),(R u101 Z1936 101),(R (R Z3101 u92 92) u108 108),Z4118⟩,⟨Z1182,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3471,Z1182⟩⟩,⟨⟨(R u65 Z71 65),Z1553,Z2610,Z3909⟩,⟨Z793,Z1771,(R u120 Z2889 120),(R Z4050 u91 91)⟩,⟨(R Z1036 u92 92),(R u101 Z1986 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z4149⟩,⟨(R u120 Z1221 120),(R u62 Z2335 62),Z3524,(R u120 Z1221 120)⟩⟩,⟨⟨Z186,Z1588,Z2667,(R Z3954 u78 78)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1843 u44 44) u164 164),(R u57 Z2925 57),Z4072⟩,⟨(R u85 Z1073 85),(R u120 Z2045 120),(R u120 Z3295 120),(R u85 Z1073 85)⟩,⟨Z1293,(R (R Z2381 u78 78) u126 126),Z3641,Z1293⟩⟩,⟨⟨(R u1 Z415 1),Z1648,(R u120 Z2691 120),Z4004⟩,⟨(R u114 Z927 114),(R u101 Z1894 101),(R u121 Z2941 121),Z4094⟩,⟨Z1129,(R u57 Z2076 57),Z3325,Z1129⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3752,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u62 Z1516 62),(R u114 Z2583 114),Z3825⟩,⟨Z678,(R Z1735 u50 50),(R Z2829 u56 56),Z4035⟩,⟨Z993,Z1958,Z3105,(R Z4124 u107 107)⟩,⟨Z1193,Z2276,Z3491,Z1193⟩⟩,⟨⟨Z141,Z1560,(R (R Z2618 u59 59) u179 179),Z3917⟩,⟨(R (R Z800 u12 12) u15 15),Z1782,(R u120 Z2899 120),(R (R Z4055 u91 91) u107 107)⟩,⟨(R Z1040 u92 92),(R u101 Z1998 101),Z3227,Z4157⟩,⟨(R u120 Z1227 120),Z2342,Z3598,(R u120 Z1227 120)⟩⟩,⟨⟨Z285,(R Z1601 u91 91),(R u114 Z2676 114),(R Z3960 u78 78)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1868 u108 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4078⟩,⟨(R u21 Z1078 21),(R u120 Z2049 120),(R u120 Z3299 120),(R u21 Z1078 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2387,Z3647,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z469,Z1656,(R u37 (R u21 Z2710 21) 37),Z4016⟩,⟨Z941,(R u101 Z1901 101),(R u121 (R u114 Z2974 114) 121),Z4102⟩,⟨(R u21 Z1140 21),Z2135,Z3352,(R u21 Z1140 21)⟩,⟨(R u21 Z1449 21),Z2439,Z3757,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u62 Z1520 62),(R u114 Z2590 114),Z3899⟩,⟨Z690,(R u114 Z1752 114),(R u120 Z2839 120),Z4039⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1969 37),(R u57 Z3117 57),(R Z4130 u107 107)⟩,⟨(R Z1206 u56 56),(R Z2299 u173 173),Z3500,(R Z1206 u56 56)⟩⟩,⟨⟨Z157,(R Z1574 u15 15),Z2643,(R (R Z3945 u78 78) u91 91)⟩,⟨(R u79 Z811 79),Z1797,(R u120 Z2906 120),(R Z4060 u91 91)⟩,⟨(R u21 Z1050 21),Z2022,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1050 21)⟩,⟨(R u57 Z1239 57),(R u62 Z2346 62),Z3610,(R u57 Z1239 57)⟩⟩,⟨⟨(R u79 Z335 79),Z1620,Z2681,(R Z3986 u91 91)⟩,⟨Z897,(R u37 Z1875 37),(R u121 Z2933 121),(R Z4083 u107 107)⟩,⟨(R u21 Z1085 21),(R u120 Z2054 120),Z3309,(R u21 Z1085 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2399,Z3663,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z479,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z4020⟩,⟨Z945,(R u37 Z1907 37),(R u121 (R u114 Z2981 114) 121),Z4107⟩,⟨(R u21 Z1144 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3412,(R u21 Z1144 21)⟩,⟨(R u85 Z1475 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3773,(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1506,(R Z2483 u108 108),Z3813⟩,⟨(R u76 Z500 76),(R u101 (R u65 Z1698 65) 101),(R (R Z2776 u50 50) u56 56),Z4025⟩,⟨Z962,(R u101 Z1932 101),Z3052,(R Z4114 u107 107)⟩,⟨(R u85 Z1167 85),Z2168,Z3447,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1550 u78 78) u126 126),Z2600,Z3905⟩,⟨Z777,Z1760,Z2852,Z4045⟩,⟨Z1022,(R u37 Z1974 37),(R u62 Z3168 62),Z4138⟩,⟨(R u120 Z1217 120),Z2329,Z3519,(R u120 Z1217 120)⟩⟩,⟨⟨(R u76 Z182 76),(R u79 Z1582 79),Z2655,(R Z3950 u78 78)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1822,(R u120 Z2911 120),Z4068⟩,⟨(R u85 Z1065 85),(R Z2035 u56 56),Z3261,(R u85 Z1065 85)⟩,⟨Z1256,Z2366,Z3633,Z1256⟩⟩,⟨⟨Z404,Z1634,(R u114 Z2688 114),Z3996⟩,⟨Z923,(R u101 Z1890 101),(R u121 Z2938 121),Z4090⟩,⟨(R u85 Z1108 85),(R u57 Z2067 57),Z3321,(R u85 Z1108 85)⟩,⟨Z1339,Z2416,Z3690,Z1339⟩⟩⟩,⟨⟨⟨Z35,Z1512,(R Z2487 u108 108),Z3821⟩,⟨(R (R Z639 u5 5) u15 15),Z1723,Z2806,Z4031⟩,⟨Z989,(R u101 Z1937 101),(R (R Z3102 u92 92) u108 108),Z4119⟩,⟨Z1187,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3473,Z1187⟩⟩,⟨⟨(R u1 Z91 1),Z1554,Z2613,Z3911⟩,⟨Z797,Z1773,(R u120 Z2890 120),(R Z4052 u91 91)⟩,⟨(R Z1037 u92 92),(R u101 Z1995 101),(R (R u62 (R Z3183 u58 58) 62) u190 190),Z4151⟩,⟨Z1222,(R u62 Z2339 62),Z3525,Z1222⟩⟩,⟨⟨(R u76 Z187 76),(R u79 Z1589 79),(R (R Z2670 u50 50) u56 56),(R Z3955 u78 78)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1844 u44 44) u164 164),(R u57 Z2926 57),Z4073⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2046,Z3296,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1294,Z2382,Z3642,Z1294⟩⟩,⟨⟨Z459,(R Z1653 u92 92),(R u120 Z2692 120),Z4007⟩,⟨(R u114 Z929 114),(R u101 Z1895 101),(R u121 Z2942 121),Z4097⟩,⟨(R u21 Z1130 21),(R u57 Z2080 57),Z3327,(R u21 Z1130 21)⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u79 Z2428 79),Z3754,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1517,(R u114 Z2586 114),Z3854⟩,⟨Z683,(R Z1737 u50 50),(R Z2830 u56 56),Z4036⟩,⟨Z996,(R u37 Z1959 37),(R u62 (R u57 Z3106 57) 62),(R Z4126 u107 107)⟩,⟨Z1194,(R u37 Z2278 37),Z3493,Z1194⟩⟩,⟨⟨Z147,Z1562,(R (R Z2619 u59 59) u179 179),(R Z3942 u78 78)⟩,⟨(R u79 (R u76 Z808 76) 79),Z1785,(R u120 Z2900 120),(R Z4056 u91 91)⟩,⟨(R Z1041 u92 92),Z2009,Z3231,Z4160⟩,⟨(R u120 Z1228 120),(R u62 Z2343 62),Z3599,(R u120 Z1228 120)⟩⟩,⟨⟨Z286,Z1606,(R u114 Z2677 114),Z3982⟩,⟨Z883,(R Z1869 u108 108),(R u121 Z2930 121),Z4080⟩,⟨(R u21 Z1080 21),(R u120 Z2051 120),Z3300,(R u21 Z1080 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2388,Z3649,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z476,(R Z1657 u92 92),(R u37 (R u21 Z2716 21) 37),Z4017⟩,⟨Z942,(R u101 (R Z1904 u69 69) 101),(R u121 Z2975 121),Z4103⟩,⟨(R u21 Z1141 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3357,(R u21 Z1141 21)⟩,⟨(R u21 Z1452 21),Z2444,Z3765,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1521,(R u114 Z2591 114),Z3900⟩,⟨(R u79 (R u75 Z761 75) 79),Z1753,(R u120 Z2840 120),(R Z4040 u107 107)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1970 37),(R u57 Z3118 57),(R Z4132 u107 107)⟩,⟨Z1213,(R u101 Z2304 101),Z3501,Z1213⟩⟩,⟨⟨Z160,(R Z1576 u15 15),Z2644,(R Z3946 u78 78)⟩,⟨(R u79 Z813 79),(R (R Z1813 u67 67) u107 107),(R u120 Z2907 120),(R Z4062 u91 91)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2024,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u57 Z1242 57),(R u62 Z2348 62),Z3611,(R u57 Z1242 57)⟩⟩,⟨⟨Z353,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 (R u114 Z2684 114) 120),Z3988⟩,⟨(R Z906 u50 50),(R u37 Z1879 37),(R u121 Z2934 121),(R Z4084 u107 107)⟩,⟨(R u85 Z1103 85),(R u120 Z2056 120),(R u120 Z3310 120),(R u85 Z1103 85)⟩,⟨(R Z1335 u92 92),(R Z2404 u15 15),Z3665,(R Z1335 u92 92)⟩⟩,⟨⟨(R Z480 u12 12),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z4021⟩,⟨Z946,(R u37 Z1908 37),(R u121 Z2982 121),Z4108⟩,⟨(R Z1154 u151 151),(R Z2164 u108 108),Z3415,(R Z1154 u151 151)⟩,⟨Z1496,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3774,Z1496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u62 Z1507 62),(R Z2484 u108 108),Z3816⟩,⟨(R u76 Z501 76),(R u101 (R u65 Z1703 65) 101),(R u120 (R u114 Z2791 114) 120),Z4027⟩,⟨Z969,(R u101 Z1933 101),(R Z3099 u108 108),Z4115⟩,⟨(R u85 Z1170 85),(R Z2169 u108 108),Z3469,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1551 u78 78) u126 126),Z2606,Z3907⟩,⟨Z791,Z1765,(R u120 Z2887 120),Z4047⟩,⟨Z1031,(R Z1983 u167 167),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4140⟩,⟨Z1219,(R u62 Z2332 62),Z3521,Z1219⟩⟩,⟨⟨(R u76 Z184 76),Z1583,Z2656,(R (R Z3951 u78 78) u107 107)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1839 u44 44) u164 164),(R u57 Z2923 57),(R Z4069 u107 107)⟩,⟨(R u85 Z1068 85),Z2042,Z3262,(R u85 Z1068 85)⟩,⟨(R u121 Z1268 121),(R (R Z2378 u78 78) u126 126),Z3635,(R u121 Z1268 121)⟩⟩,⟨⟨Z405,Z1640,(R u114 Z2689 114),(R Z3998 u107 107)⟩,⟨(R u114 Z924 114),(R u101 Z1891 101),(R u121 Z2939 121),Z4092⟩,⟨(R u85 Z1109 85),(R u57 Z2070 57),Z3322,(R u85 Z1109 85)⟩,⟨(R Z1340 u92 92),(R u79 Z2417 79),Z3694,(R Z1340 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u62 Z1513 62),(R Z2511 u50 50),Z3823⟩,⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z1725,Z2823,Z4033⟩,⟨Z990,(R u101 Z1938 101),(R (R Z3103 u92 92) u108 108),Z4121⟩,⟨Z1188,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3488,Z1188⟩⟩,⟨⟨(R u1 Z92 1),Z1557,(R (R Z2615 u59 59) u179 179),Z3913⟩,⟨(R (R Z798 u12 12) u15 15),Z1774,(R u120 Z2893 120),(R Z4053 u91 91)⟩,⟨Z1038,(R u101 Z1996 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z4153⟩,⟨(R u120 Z1223 120),Z2340,Z3545,(R u120 Z1223 120)⟩⟩,⟨⟨(R Z190 u67 67),(R u79 Z1595 79),(R u120 (R u114 Z2674 114) 120),(R Z3956 u78 78)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1865 u108 108),(R u57 Z2927 57),Z4074⟩,⟨Z1076,(R u120 Z2047 120),Z3297,Z1076⟩,⟨Z1296,Z2383,Z3644,Z1296⟩⟩,⟨⟨Z465,(R Z1654 u92 92),Z2693,Z4008⟩,⟨Z930,(R u101 Z1896 101),(R u121 Z2943 121),Z4098⟩,⟨(R u21 Z1131 21),(R u121 Z2096 121),Z3328,(R u21 Z1131 21)⟩,⟨(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),Z2435,Z3755,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u62 Z1518 62),(R u114 Z2588 114),Z3866⟩,⟨Z684,Z1749,(R u120 Z2837 120),Z4037⟩,⟨Z1001,(R u37 Z1960 37),(R u62 (R u57 Z3111 57) 62),(R Z4127 u107 107)⟩,⟨Z1196,(R u37 Z2287 37),Z3495,Z1196⟩⟩,⟨⟨Z148,Z1566,Z2641,(R Z3943 u78 78)⟩,⟨(R u79 (R u76 Z809 76) 79),Z1788,(R u120 Z2902 120),(R Z4058 u91 91)⟩,⟨(R u21 Z1044 21),Z2011,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4161⟩,⟨Z1229,Z2344,Z3608,Z1229⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1609,(R u120 Z2679 120),Z3984⟩,⟨Z894,(R Z1870 u108 108),(R u121 Z2931 121),Z4081⟩,⟨(R u21 Z1081 21),Z2052,(R u120 Z3307 120),(R u21 Z1081 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2390,Z3651,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z477,(R Z1658 u92 92),(R u37 (R u21 Z2719 21) 37),(R Z4018 u91 91)⟩,⟨Z943,Z1905,(R u121 Z2976 121),(R Z4104 u107 107)⟩,⟨(R u21 Z1142 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3359,(R u21 Z1142 21)⟩,⟨(R u21 Z1462 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3767,(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1527,(R u114 Z2592 114),Z3901⟩,⟨(R u79 (R u75 Z768 75) 79),(R u114 Z1754 114),(R u120 Z2841 120),Z4041⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1971 37),(R u121 Z3143 121),Z4134⟩,⟨Z1214,(R u101 Z2307 101),Z3505,Z1214⟩⟩,⟨⟨(R Z163 u12 12),(R Z1577 u15 15),Z2645,(R Z3947 u78 78)⟩,⟨(R u76 Z820 76),(R (R Z1817 u67 67) u107 107),(R u120 Z2908 120),(R Z4064 u91 91)⟩,⟨(R u85 Z1061 85),Z2026,Z3258,(R u85 Z1061 85)⟩,⟨(R u57 Z1245 57),(R u62 Z2349 62),Z3612,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z377 u136 136),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 (R u114 Z2685 114) 120),Z3991⟩,⟨(R Z908 u50 50),(R u37 Z1885 37),(R u121 Z2935 121),Z4085⟩,⟨(R u85 Z1104 85),(R u120 Z2057 120),Z3317,(R u85 Z1104 85)⟩,⟨(R Z1336 u92 92),(R Z2406 u15 15),Z3668,(R Z1336 u92 92)⟩⟩,⟨⟨(R Z481 u12 12),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2745 85) 101),Z4022⟩,⟨Z954,(R u37 Z1910 37),(R u121 Z3026 121),Z4109⟩,⟨(R u85 Z1156 85),(R Z2165 u108 108),Z3417,(R u85 Z1156 85)⟩,⟨Z1500,Z2475,Z3800,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
