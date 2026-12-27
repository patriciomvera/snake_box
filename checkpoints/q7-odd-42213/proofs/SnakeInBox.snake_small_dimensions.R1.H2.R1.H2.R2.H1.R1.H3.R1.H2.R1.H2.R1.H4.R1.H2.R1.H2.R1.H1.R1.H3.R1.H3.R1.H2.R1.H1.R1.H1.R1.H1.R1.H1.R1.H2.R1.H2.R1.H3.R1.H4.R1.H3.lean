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
private def s2613628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354877866086) (lf 57349) (lf 57349)) (lf 12684992677) (lf 6376005711) (lf 9445881521099734106334)) (node (lf 927837190414786694) (lf 33538661720085) (lf 1745097) (lf 3277119)) (node (lf 14698373275) (lf 35738356244535) (lf 131407143297191) (lf 12885426204)) (node (lf 127005338443943) (lf 14295834821) (lf 1153051262549885104) (lf 136351522422836))) (node (node (lf 1089541) (lf 11745419407) (lf 1513254010252525584) (lf 3195139)) (node (lf 3422740499) (lf 34638307680279) (lf 51132995575837) (lf 3244363)) (node (lf 1318945) (lf 12953575607) (lf 15638257833) (lf 12214255651)) (node (lf 26940786647049) (lf 127008023060679) (lf 2023603) (lf 117660629778496))) (node (node (lf 4765048839) (lf 11879702697) (lf 5839151123) (lf 3326229)) (node (lf 10182981046450943836164) (lf 4094124083) (lf 17114587355) (lf 3195235)) (node (lf 1351843) (lf 35738356162593) (lf 1941739) (lf 1925155)) (node (lf 1044931881915957412) (lf 14027399367) (lf 17114783975) (lf 1925315))) (node (node (lf 9740205138888510980100) (lf 3691421747) (lf 52232641470487) (lf 3326245)) (node (lf 1237127) (lf 4094124061) (lf 1099008067021586596) (lf 9663905808)) (node (lf 12148056197) (lf 1153027620096835744) (lf 16040911023) (lf 126455112319016)) (node (lf 1925295) (lf 1053962173398220994) (lf 16846119099) (lf 15772319828)))) (node (node (node (node (lf 286727) (lf 17046683755) (lf 286727) (lf 286727)) (lf 1433647) (lf 5302181903) (lf 9445881518900173848766)) (node (lf 2951695233922430500872) (lf 270245118056103956) (lf 2040009) (lf 3178821)) (node (lf 51131384569883) (lf 69823350956079) (lf 8781695141208057757862) (lf 14227767324)) (node (lf 100617059360903) (lf 14295801989) (lf 811091) (lf 109963377180726))) (node (node (lf 2483200005) (lf 16040452239) (lf 14027432137) (lf 3260675)) (node (lf 14161191059) (lf 34088551858198) (lf 123160135155916) (lf 3211601)) (node (lf 1319057) (lf 17114341567) (lf 128108608430249) (lf 1597475)) (node (lf 3837138962656239321096) (lf 8486466157489772093634) (lf 1859763) (lf 15772155968))) (node (node (lf 11208351879) (lf 106114751766697) (lf 14698602707) (lf 3293463)) (node (lf 117110136283283) (lf 4501284810151336230938) (lf 9371954918371161194702) (lf 3178861)) (node (lf 1351717) (lf 35738289045536) (lf 1941613) (lf 16644333688)) (node (lf 1044931881915941000) (lf 647245) (lf 16577781943) (lf 116561655005256))) (node (node (lf 13490004103) (lf 3691405331) (lf 47834259308566) (lf 3326247)) (node (lf 14429642887) (lf 35738221912093) (lf 1099008067021340836) (lf 13087408144)) (node (lf 25841275035655) (lf 811075) (lf 140203773452463) (lf 139649252048936)) (node (lf 1417261) (lf 6241755205) (lf 8188166204) (lf 126458199326806)))) (node (node (node (lf 1335429) (lf 4228243495) (lf 4058707078566841466894) (lf 17249067201)) (node (lf 7674566190327676371080) (lf 846776247694688404) (lf 6376087635) (lf 3342661)) (node (lf 51131384569877) (lf 11732696719620923932726) (lf 1908841) (lf 876572)) (node (lf 6715398561535624495238) (lf 56630151028807) (lf 2023669) (lf 126456051843126))) (node (node (lf 13221601413) (lf 35737416622097) (lf 14027399313) (lf 3350935)) (node (lf 29139004465171) (lf 855784546461073558) (lf 1576312102422495310) (lf 3178845)) (node (lf 12953329809) (lf 12819292335) (lf 16712016041) (lf 14227767331)) (node (lf 97318121824421) (lf 57729259987013) (lf 16712114357) (lf 14227767363))) (node (node (lf 13356032135) (lf 12953460909) (lf 51132995510293) (lf 3244321)) (node (lf 117110136283269) (lf 16845873339) (lf 17248821409) (lf 3342701)) (node (lf 10773132750418740527108) (lf 106115557105825) (lf 15906480301) (lf 100066832859176)) (node (lf 483375) (lf 12175328519692063703106) (lf 2056315) (lf 13422649416))) (node (node (lf 13490069641) (lf 12148170899) (lf 1761493) (lf 3260715)) (node (lf 12282159239) (lf 4094074925) (lf 56631493189671) (lf 15033565200)) (node (lf 56627600613383) (lf 1859779) (lf 17248936169) (lf 13087703092)) (node (lf 4094009381) (lf 14027432133) (lf 2089087) (lf 139652339056726)))) (node (node (node (lf 1597575) (lf 11879702695) (lf 13893165199) (lf 17248821441)) (node (lf 1204243) (lf 9002857884217955877012) (lf 6241869909) (lf 3293511)) (node (lf 999903581619568790) (lf 106115691405495) (lf 66527500509225) (lf 11274616867)) (node (lf 1384489) (lf 56630687948871) (lf 2007219) (lf 139650191573046))) (node (node (lf 1543577607) (lf 35737416572945) (lf 5839167571) (lf 3178765)) (node (lf 46731190509573) (lf 1107989974220062870) (lf 140202833862863) (lf 3293535)) (node (lf 303139) (lf 9371810785588751548590) (lf 893035) (lf 1835043)) (node (lf 128104447402121) (lf 468414498119122952) (lf 17114800375) (lf 1835075))) (node (node (lf 40134925950983) (lf 11879653521) (lf 50583239688212) (lf 3195173)) (node (lf 1252030384766599174) (lf 35738222026805) (lf 1892579) (lf 3342703)) (node (lf 12148088997) (lf 1153027620231151792) (lf 13503516619794991923246) (lf 109962437656616)) (node (lf 1417379) (lf 1794255) (lf 8523833435) (lf 117661971955796))) (node (node (lf 9731956871) (lf 1482805) (lf 2040023) (lf 3277107)) (node (lf 1319061) (lf 106115557138605) (lf 468430992672604198) (lf 1335324)) (node (lf 88859811084653856798556166) (lf 46734143692805) (lf 1153052362330144944) (lf 15033860148)) (node (lf 11879686309) (lf 15906480325) (lf 69827176546366) (lf 16644833400))))) (node (node (node (node (node (lf 155653) (lf 139653412798566) (lf 155653) (lf 155653)) (lf 12684992653) (lf 7449747535) (lf 9445881521099734106302)) (node (lf 1187857) (lf 32988906012708) (lf 2040021) (lf 3309887)) (node (lf 119859250946194) (lf 69823350956091) (lf 135805189808295) (lf 548892)) (node (lf 100616656707719) (lf 13490495621) (lf 1007715) (lf 139650057355316))) (node (node (lf 1409359877) (lf 16040452263) (lf 15101206735) (lf 3219847)) (node (lf 3025491222364862709779) (lf 30239992635415) (lf 6241820701) (lf 3293515)) (node (lf 35736342732817) (lf 140200686117047) (lf 16712016103) (lf 12215148598)) (node (lf 57727649128485) (lf 127007083520135) (lf 2056419) (lf 15033958464))) (node (node (lf 10134560903) (lf 106114751783057) (lf 102157552558725185994768402) (lf 3211543)) (node (lf 10182981059645083369476) (lf 4228341811) (lf 140202699579599) (lf 3228003)) (node (lf 1368227) (lf 292768064666468384) (lf 1958123) (lf 1335403)) (node (lf 8560081976655523119240) (lf 15638012103) (lf 17114783959) (lf 16644595832))) (node (node (lf 9740205152082650513412) (lf 3959857203) (lf 52232641372183) (lf 3211559)) (node (lf 1499287) (lf 35738221977645) (lf 1062977070576468132) (lf 9663963152)) (node (lf 6641602578041397330052) (lf 565315) (lf 17114718415) (lf 11275165736)) (node (lf 1532067) (lf 5436448837) (lf 8255283293) (lf 136353669906516)))) (node (node (node (node (lf 9518817198302440767492) (lf 17047576702) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 7449862223) (lf 9408965512754617893054)) (node (lf 2951695242168969052172) (lf 32988905898004) (lf 1117015867253227720) (lf 3195205)) (node (lf 33537319477269) (lf 69823216705591) (lf 9076843046387410583718) (lf 14362001436)) (node (lf 127005875364007) (lf 7822338331541218279556) (lf 811059) (lf 116560447045686))) (node (node (lf 4630683653) (lf 1450033) (lf 15101206733) (lf 3293443)) (node (lf 14161207443) (lf 30239925518358) (lf 1826911) (lf 3293521)) (node (lf 1581217) (lf 12819325111) (lf 2040041) (lf 1597603)) (node (lf 468396903785332744) (lf 7896134315035445444742) (lf 1728691) (lf 136352327729216))) (node (node (lf 13355835527) (lf 97318390276241) (lf 14698569875) (lf 3326231)) (node (lf 12147925125) (lf 12819341499) (lf 15101321425) (lf 3195245)) (node (lf 29140078370853) (lf 35738154827808) (lf 1639370194860736556) (lf 17046683683)) (node (lf 385069) (lf 745549) (lf 16577650871) (lf 117661166649416))) (node (node (lf 9731907717) (lf 92484965266054652776169490) (lf 51682885550102) (lf 3162411)) (node (lf 14429905047) (lf 4362575917) (lf 1892455) (lf 109960827043856)) (node (lf 56628003282983) (lf 1614019) (lf 9372022478413690945710) (lf 100067638165556)) (node (lf 3288703013) (lf 7315497029) (lf 8188035132) (lf 14362173526)))) (node (node (node (lf 1597573) (lf 7449468967) (lf 14027448519) (lf 141304358772929)) (node (lf 7674638247921714299016) (lf 1098981675319574692) (lf 8255168603) (lf 3162439)) (node (lf 3394471143134332141580) (lf 11732696719620923932718) (lf 66527500755017) (lf 1925148)) (node (lf 8486322024707362447522) (lf 56630687899719) (lf 2056437) (lf 12214689846))) (node (node (lf 13221666949) (lf 35737416605737) (lf 15101206673) (lf 3178761)) (node (lf 46731190509587) (lf 1107989974220161190) (lf 1576329145188302926) (lf 3211615)) (node (lf 15100813457) (lf 140200551833775) (lf 15638012073) (lf 14228414548)) (node (lf 92919941079177) (lf 40136939708425) (lf 2007253) (lf 14228676692))) (node (node (lf 7305658333200028598407) (lf 11879686289) (lf 50583239802948) (lf 3293473)) (node (lf 1237015) (lf 12819325083) (lf 9445746397716005126304) (lf 3211631)) (node (lf 99517413531813) (lf 141300197728433) (lf 1957999) (lf 105564391079976)) (node (lf 876603) (lf 1695949) (lf 1040507) (lf 15772221512))) (node (node (lf 13490266249) (lf 12550856883) (lf 15101255881) (lf 3309867)) (node (lf 14429905047) (lf 4094074909) (lf 61029808136231) (lf 15771762704)) (node (lf 56628540203047) (lf 1613893) (lf 15906513073) (lf 109963242962996)) (node (lf 3020201997) (lf 15906513101) (lf 69827243532351) (lf 15436873830)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 16040714383) (lf 1157564758855778496)) (node (lf 1543675923) (lf 1098981675319459988) (lf 51133398294557) (lf 3342663)) (node (lf 999903581619568782) (lf 12953575611) (lf 1908967) (lf 11275624488)) (node (lf 26940786663461) (lf 56630687883271) (lf 2056439) (lf 13087801408))) (node (node (lf 4764803079) (lf 11215908654132681342992) (lf 6107603027) (lf 3244301)) (node (lf 46732801187861) (lf 9076653868811560468630) (lf 15101321423) (lf 3318163)) (node (lf 319523) (lf 1581121) (lf 909419) (lf 1835171)) (node (lf 97318121808009) (lf 468418346611163144) (lf 16712130791) (lf 1835203))) (node (node (lf 40134925950981) (lf 12953460881) (lf 9003002017000365523092) (lf 3227941)) (node (lf 1252047976952643590) (lf 4362575931) (lf 15638225061) (lf 3252619)) (node (lf 11342749829) (lf 1153027620231151776) (lf 13503584176538449985582) (lf 116559507521576)) (node (lf 1925293) (lf 1925327) (lf 8523833403) (lf 15034122324))) (node (node (lf 11745239183) (lf 33538661834789) (lf 15101239497) (lf 3309875)) (node (lf 1220745) (lf 105565801365676) (lf 495453140528185382) (lf 11274616860)) (node (lf 88859811120685952352403462) (lf 11953832472922519257092) (lf 1071986469257216176) (lf 126455917625396)) (node (lf 12685025453) (lf 13758931085) (lf 69827176415294) (lf 17047486590))))) (node (node (node (node (node (lf 286725) (lf 16643981419) (lf 286725) (lf 286725)) (lf 15906349229) (lf 6375989319) (lf 9445881521099733975230)) (node (lf 26940249612297) (lf 32988906012692) (lf 1843401) (lf 3326271)) (node (lf 33537051025429) (lf 35738356211759) (lf 9076870068535266394310) (lf 1597468)) (node (lf 127005875314855) (lf 14295867589) (lf 1007699) (lf 105565330604086))) (node (node (lf 2483101701) (lf 12819226767) (lf 123709085573265) (lf 3227907)) (node (lf 10134659219) (lf 34638307581975) (lf 6241755165) (lf 3342667)) (node (lf 158331889221648) (lf 12953575599) (lf 15638257865) (lf 12885426211)) (node (lf 216195324652584968) (lf 127008023109831) (lf 2056403) (lf 126456722931776))) (node (node (lf 11208302727) (lf 12953460911) (lf 14698586323) (lf 3227927)) (node (lf 12147925139) (lf 4228341787) (lf 17114587351) (lf 3309923)) (node (lf 1466531) (lf 35738289143856) (lf 1925347) (lf 1925283)) (node (lf 1044928033423917192) (lf 13490512009) (lf 17114783927) (lf 17046683715))) (node (node (lf 9731907719) (lf 3557187603) (lf 51682885648454) (lf 3227943)) (node (lf 1761431) (lf 35738221977629) (lf 1099005867595432100) (lf 10939924496)) (node (lf 1368103) (lf 581699) (lf 17114718383) (lf 15771959336)) (node (lf 1925307) (lf 6241787981) (lf 8255152189) (lf 139652204838996)))) (node (node (node (node (lf 1106053) (lf 139654620758136) (lf 1106053) (lf 1106053)) (lf 4228259887) (lf 6375989263) (lf 17249067257)) (node (lf 97316511015049) (lf 99517816152213) (lf 6376104027) (lf 3227973)) (node (lf 51129505521685) (lf 69823216672815) (lf 9076870068535266164902) (lf 1835036)) (node (lf 127005338427527) (lf 1630279) (lf 679987) (lf 117659958689846))) (node (node (lf 4630814725) (lf 35737416622121) (lf 14027432081) (lf 3318163)) (node (lf 7748434236364146507923) (lf 34088551759894) (lf 69825364451415) (lf 3227987)) (node (lf 1843361) (lf 140200551866551) (lf 1908937) (lf 13422362659)) (node (lf 468400752277372936) (lf 8486430125394151096454) (lf 9224480056518695862450) (lf 139650862661696))) (node (node (lf 11208417415) (lf 11879686313) (lf 8043744303020015894674) (lf 3178785)) (node (lf 14295408773) (lf 12685107379) (lf 17248821471) (lf 3244397)) (node (lf 29139809902597) (lf 106115691421873) (lf 1941709) (lf 17046986878)) (node (lf 483373) (lf 745551) (lf 2039929) (lf 15034024008))) (node (node (lf 11342520453) (lf 12282405043) (lf 14967038151) (lf 3195179)) (node (lf 12282159251) (lf 4362575901) (lf 61029808365639) (lf 116557896908816)) (node (lf 30239321546759) (lf 1630403) (lf 17248936173) (lf 105565196386356)) (node (lf 4094042157) (lf 5167947789) (lf 67077457805372) (lf 15772336214)))) (node (node (node (lf 1204359) (lf 7449600047) (lf 14966972615) (lf 17249018081)) (node (lf 7674638256168252850312) (lf 1098981675319574676) (lf 4501428942933745877018) (lf 3227975)) (node (lf 855771900466610318) (lf 11732696719620923899950) (lf 66527500754985) (lf 16643981340)) (node (lf 8486285992611741450374) (lf 47833655336967) (lf 2007267) (lf 15772074038))) (node (node (lf 13221798021) (lf 26941055115281) (lf 8265082710607389065360) (lf 3211529)) (node (lf 46732801122323) (lf 1107989974220161174) (lf 140202833862875) (lf 3244383)) (node (lf 15101075617) (lf 17114325175) (lf 15638012073) (lf 14362001443)) (node (lf 97318121824393) (lf 468418346611163204) (lf 2007221) (lf 14362001475))) (node (node (lf 1122313) (lf 106114751733905) (lf 50583239802900) (lf 3326241)) (node (lf 47832446984211) (lf 16845889723) (lf 1859683) (lf 3285391)) (node (lf 11611218085) (lf 141300197728417) (lf 69826438291535) (lf 11274838056)) (node (lf 10994736881380318609442) (lf 1679555) (lf 1007707) (lf 136352864600136))) (node (node (lf 9887797121271134789636) (lf 12282388627) (lf 1843415) (lf 3326251)) (node (lf 1319063) (lf 4094009373) (lf 495453140528414790) (lf 136349106503696)) (node (lf 56628003266567) (lf 46734412161093) (lf 17248886961) (lf 116560312827956)) (node (lf 7315234853) (lf 14027432077) (lf 69826438225983) (lf 1835115)))) (node (node (node (lf 1597587) (lf 16040468655) (lf 1712209) (lf 3162371)) (node (lf 3422724115) (lf 1499191) (lf 6241869853) (lf 3162443)) (node (lf 999903581619536014) (lf 140200686117051) (lf 16712016103) (lf 12080021539)) (node (lf 22542605918217) (lf 98531217785703672605851654) (lf 2023651) (lf 109964048269376))) (node (node (lf 2617434119) (lf 106114751783081) (lf 5704933395) (lf 3178773)) (node (lf 46732801122309) (lf 1531963) (lf 17114603743) (lf 3342687)) (node (lf 417827) (lf 35738356260913) (lf 876643) (lf 15435874339)) (node (lf 128104984289417) (lf 468418346611146760) (lf 16712130775) (lf 15435874371))) (node (node (lf 40134926016521) (lf 7084346957107568115856) (lf 1761367) (lf 3260709)) (node (lf 1237139) (lf 33539064504349) (lf 15637979301) (lf 3187075)) (node (lf 12148121765) (lf 9445602264933595480224) (lf 17114718439) (lf 117659019165736)) (node (lf 1433763) (lf 1794243) (lf 17114816731) (lf 126458065109076))) (node (node (lf 13892722831) (lf 33538661834773) (lf 16711950549) (lf 3162431)) (node (lf 87970997764232) (lf 103916332548268) (lf 131407277777063) (lf 12080021532)) (node (lf 100617059377319) (lf 11953868503918561476612) (lf 1153052362329948336) (lf 12080472116)) (node (lf 11879686285) (lf 15906480269) (lf 69826371108926) (lf 15435915366))))) (node (node (node (node (node (lf 155655) (lf 16644923512) (lf 155655) (lf 155655)) (lf 15906218125) (lf 7449731143) (lf 9445881521099197104318)) (node (lf 44533509529617) (lf 29140413874196) (lf 2040033) (lf 3350935)) (node (lf 51129237069845) (lf 69823350956087) (lf 9076870068535266394278) (lf 13422362652)) (node (lf 127004935774343) (lf 13758931077) (lf 1007667) (lf 13087719478))) (node (node (lf 4630585349) (lf 16040583343) (lf 14027448465) (lf 3252619)) (node (lf 10403094675) (lf 34088551858214) (lf 12839352759550854397980) (lf 3178833)) (node (lf 158333969637404) (lf 140200686117039) (lf 15638257833) (lf 12886237248)) (node (lf 468400752277372964) (lf 127008023044231) (lf 2056371) (lf 12885778496))) (node (node (lf 13355786375) (lf 11879702673) (lf 14295916691) (lf 3277079)) (node (lf 14295408787) (lf 8254906427) (lf 17114587343) (lf 3342691)) (node (lf 1859747) (lf 35738289143840) (lf 2056427) (lf 16643981347)) (node (lf 1044931881915957384) (lf 14027399365) (lf 16577781975) (lf 17047249022))) (node (node (lf 11342520455) (lf 3959873587) (lf 51682885648406) (lf 3309863)) (node (lf 12282159239) (lf 4362575925) (lf 1099008066618687652) (lf 105562780467216)) (node (lf 30239724216359) (lf 680003) (lf 140203773452495) (lf 136350717116456)) (node (lf 1053944579064430754) (lf 7315529805) (lf 8188166236) (lf 15034138710)))) (node (node (node (lf 1204357) (lf 7449485359) (lf 7449731087) (lf 17249067233)) (node (lf 6493974569610265067656) (lf 134702322458773) (lf 8255152219) (lf 3293509)) (node (lf 51131384602653) (lf 11732417495893935570990) (lf 9076870067985174806694) (lf 15435874332)) (node (lf 127005875298439) (lf 47834058006599) (lf 67076786634802) (lf 15033876534))) (node (node (lf 13221568645) (lf 26941189333009) (lf 15101206729) (lf 3326211)) (node (lf 1220629) (lf 105015642742935) (lf 69825364418639) (lf 3277139)) (node (lf 15101075617) (lf 17114325179) (lf 1908905) (lf 13423108168)) (node (lf 468400752277356552) (lf 1646665) (lf 2040053) (lf 13423370312))) (node (node (lf 13355901063) (lf 106114751766673) (lf 1744981) (lf 3211553)) (node (lf 14295670933) (lf 12685107355) (lf 15101321377) (lf 3309933)) (node (lf 10773096719422698307588) (lf 141300197744817) (lf 1941677) (lf 98967321215016)) (node (lf 385059) (lf 876635) (lf 1153058410315284712) (lf 126457259802696))) (node (node (lf 11342585993) (lf 12550840499) (lf 9076798001593970114710) (lf 3244331)) (node (lf 118209782145171) (lf 33538661785629) (lf 61029808365607) (lf 117657408552976)) (node (lf 56628540153895) (lf 1728707) (lf 16040960177) (lf 12080144436)) (node (lf 7315267629) (lf 7315628109) (lf 7248511036) (lf 136353804124246)))) (node (node (node (lf 1335431) (lf 4058562945784431820814) (lf 16040714439) (lf 17249018049)) (node (lf 7674638256168252833928) (lf 1098977826827436180) (lf 1810525) (lf 3260743)) (node (lf 999887088542466190) (lf 11732696719070832541742) (lf 57731273269289) (lf 17046683676)) (node (lf 8486322024707295297670) (lf 56629748359175) (lf 2007251) (lf 136351656640566))) (node (node (lf 1105927) (lf 35737416605713) (lf 1728595) (lf 3326217)) (node (lf 29139004465157) (lf 1107986125593821334) (lf 140202833862871) (lf 3277151)) (node (lf 1335331) (lf 17114325167) (lf 1925227) (lf 14362632278)) (node (lf 128104984289447) (lf 360328107062231048) (lf 16443416757) (lf 14362894422))) (node (node (lf 22541129293831) (lf 12953460905) (lf 46734747664404) (lf 3178789)) (node (lf 47832446984199) (lf 1548349) (lf 13060772241828601151522) (lf 3309935)) (node (lf 99517145063557) (lf 869299194305052832) (lf 69826438291503) (lf 13087604776)) (node (lf 1433773) (lf 1925325) (lf 1007675) (lf 139651399532616))) (node (node (lf 112161729912964) (lf 12550824083) (lf 1761481) (lf 3178801)) (node (lf 1237129) (lf 106115557187765) (lf 495453140528414758) (lf 286748)) (node (lf 56628540137479) (lf 42336097181701) (lf 1153052362330144976) (lf 117659824472116)) (node (lf 7315365933) (lf 14832738501) (lf 69827176546398) (lf 1925344)))) (node (node (node (lf 873787397950718084) (lf 12819226791) (lf 44535388905489) (lf 3187075)) (node (lf 5570207763) (lf 34638307680295) (lf 6241820749) (lf 3195211)) (node (lf 999903581216882830) (lf 106115691372719) (lf 15638257865) (lf 12080930868)) (node (lf 26940786663433) (lf 127007486189767) (lf 2023635) (lf 116561118134336))) (node (node (lf 4764917767) (lf 97318524493969) (lf 6107619411) (lf 3277077)) (node (lf 10182836931262867980292) (lf 4228358203) (lf 140202699612375) (lf 3162467)) (node (lf 811043) (lf 35738356260897) (lf 1007723) (lf 15436374118)) (node (lf 792726454291169416) (lf 114912455614661) (lf 16712130743) (lf 1925187))) (node (node (lf 9740061023700435124228) (lf 1466419) (lf 52232641470535) (lf 3309861)) (node (lf 12282159251) (lf 4094124085) (lf 1099008067021586628) (lf 3219847)) (node (lf 11611185285) (lf 1153027620231053472) (lf 16040911055) (lf 15033761832)) (node (lf 1532079) (lf 1925339) (lf 17114816699) (lf 14227955796))) (node (node (lf 13892706439) (lf 29140480991253) (lf 1843413) (lf 3211583)) (node (lf 12550627475) (lf 1564735) (lf 128108608413863) (lf 12214255644)) (node (lf 96218610196615) (lf 13758963909) (lf 1153052362061512880) (lf 15772057652)) (node (lf 15906250925) (lf 5436465223) (lf 141304358756543) (lf 15772467302))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae2407c39308c9 0xa6a158c2b10b42 0xad2148c2910b32 0x174c2fd429b84da) (w 0x204621c84668573 0xc7618e832703cd 0x11aa409c5850bf5 0x165427448158726)) (q (w 0x59c15344e389c6 0x19bc0a781d5061a 0x189430f86270cae 0xd5a274c00b0c3a) (w 0x8a40404817836a 0x16842d485069033 0x167c2d286009037 0x207e2c382a8903b))) (q (q (w 0x1152410c2610551 0x38400f48238872 0xc940f3482581ba 0x5640e2431b8636) (w 0x122424387cc864b 0x1fe424287d4904f 0x10e423247d5904e 0x20a636f869e904f)) (q (w 0x79a415c47f0ebd 0x12043ed482d866e 0x11fc3e4482f8f9a 0x20ce4178831890a) (w 0xac241ac4850f95 0xcd415a4837866a 0x16142fb48398b8a 0x12143d1483b88ca)))) (q (q (q (w 0x12143fd483d8f3a 0xc1c2fd483f8fae 0x210e32180d89083 0x211637e80cf0e11) (w 0x79a423c5a10529 0x121438648498492 0x984143484b8e0e 0x1f240678772909b)) (q (w 0x1e0406787e2909f 0x18b6316864890a3 0xf4433986bb0d45 0x103c41d464983aa) (w 0xca41af440f8812 0x18c433a483b8256 0x171415a467583aa 0x2156409846490a7))) (q (q (w 0xc8442bc1830561 0x216e0c1805290b3 0xa52322c6db0c89 0x18c4325485d84da) (w 0x217e0fc81e68c97 0x1f0e3a487c3003d 0x1db2196c32d03cd 0x1e7a430c779026a)) (q (w 0x712431c7db026a 0x115a432c1410286 0x12f408e48678872 0x21ae2ec85fa90d3) (w 0xada436c12b01f9 0x163422b486f8b8a 0x19ce33981d490e3 0x2092439c25706bd))))) (q (q (q (q (w 0x209607287370f6e 0x51439185cb056d 0x4841a548758286 0x21e62e985ea90ef) (w 0xa9a43dc5d10bd5 0x8641ab487d860e 0x984141487f843e 0x220e1c084e49103)) (q (w 0xa0a442c5e10b59 0x161c2f5488785e6 0xf4441486d29113 0x2102446c5591117) (w 0xa9a447c87d0b0e 0x1b6c312489184c2 0x2256005866f1127 0xf4400588930d41))) (q (q (w 0x225e2a485e89127 0x210a44cc02d0355 0x188e00586210c46 0xa9a44dc5a70c15) (w 0x40c08f489d85fe 0x227e0b282aa823f 0xa52450c26d052d 0x56427048a385ae)) (q (w 0x45c1698338914b 0x18c431748a7823a 0x2b613880ac8c5f 0x79a318c5490bcd) (w 0xa5c14a832b0402 0xad2454c26d0536 0x1a241bd48ab8642 0xf4434e88ad8c3e)))) (q (q (q (w 0x22c613981e6915f 0x2242459c5d30bcd 0x52427248b5860e 0x22e61b984e4916f) (w 0x21f245dc587054d 0xf8245ec26102ca 0x15fc2bc84130aa2 0x7fc2bb48bf86da)) (q (w 0x16bc2e741ff8afe 0x164c23686009183 0xb9c1a348c38b9e 0x231e17686fc918b) (w 0xd2a464c1650559 0x177c0f348cb85ce 0x233e13082aa919b 0x2a468c5b10b9d))) (q (q (w 0x137a312c6270c4a 0x163422a46278b5e 0x87c10c835891a7 0x10d621a857691ab) (w 0x179a46bc4491109 0x1b242a548d987d6 0x236e1e8869d0c3e 0x50c0c588b10569)) (q (w 0x237e136829291bb 0x752470c18103cd 0x57446f4895912a 0x23962c3828491c7) (w 0xb9c473c2610509 0x19be33781d491d3 0xf42475c58b054d 0xbdc0f346a18d42)))))) (q (q (q (q (q (w 0x23be2c285ea91db 0x80414a48f188a6 0x23d6172871291e7 0x17ea47bc37308ad) (w 0x187400548f98b0e 0x22b430e461f8c3e 0xbb437f461d8016 0x23362a388cc915b)) (q (w 0x177447dc4c10c15 0x1b7c33f830e91fb 0x11a247fc3d10d3e 0x29c08149018872) (w 0x240e1c484e4814f 0x116a482c58d08d1 0xcd430544a98952 0x225a484c4ab120f))) (q (q (w 0x2224142489785ce 0x242e12f82849113 0xa12486c1b109c1 0x34c08e490f85e6) (w 0x244e197860a9223 0x6aa48ac0e301f9 0x12ac48848b7916e 0x2ec142491188d2)) (q (w 0x20a4359491785e6 0x177c489482987a2 0x246611080809227 0xbea476c2f911d9) (w 0x58414b491b8402 0x75c0ef82fa923b 0x248624387fa923f 0x122430084150755)))) (q (q (q (w 0xdb42e788c30b26 0x134a461c0511242 0x230a491c4970242 0x13fe28084ff0b76) (w 0x230e27283f909c1 0x13fe27f860d1241 0x17aa492c0e30569 0x208a493c2f30946)) (q (w 0x24ae05d89298946 0xfce2bf83f30af1 0x24b6234858909e9 0x79a497c4a308a9) (w 0x7e414849318ad2 0x13f42c041f986c2 0x174c40649338afa 0x12f430249358bd6))) (q (q (w 0x1a2e36f868a926f 0x24e60278051056d 0x24ee2aa85570c91 0x141a49ec58909f1) (w 0x5bc27d493f89b2 0x250e122835e9283 0xc6a4a2c5d30bed 0x251e1ad836104a2)) (q (w 0x65243ac0eb10e9 0xad40a1821901ce 0x13f415949498566 0x246a27ec3230c06) (w 0x246e14b82950596 0x79a4a5c0d30569 0xd8418c831f04a2 0x62c159494d86b6))))) (q (q (q (q (w 0x254649e8468929f 0x21e24a9c6190af1 0xc8c15949558946 0x14543e749578b8a) (w 0x152427347cf8a32 0x217e10d885e92b3 0x2bc4adc92f0e29 0x257e023850a92bb)) (q (w 0x25862ca85a90525 0x258e2ca85a9052d 0x2a1fec3fd00ed 0x1704283462f8c5e) (w 0x259e12288ec92cb 0x23b24b4c18f056d 0x25ae1b0835f063e 0x11a248ec5b51239))) (q (q (w 0xe4c27d496d8726 0x25c60b0829092df 0xaca196c3330659 0x87c15b49738446) (w 0x253a4bac26d0536 0x172414d494f8b92 0x25e62a6857c92ef 0xac2479c8f3052d)) (q (w 0xb442d6497b85fe 0x25fe065891c92fb 0xac24c0c3930f49 0xcb414d49838432) (w 0x22a64ba88a8930b 0xa6a4c2c5c51309 0x180a4c3c3230b8a 0xc6c1af4989919a)))) (q (q (q (w 0x14ac2e7498b825e 0x263e02682b2931b 0x233243ac29d10e9 0x12143b94991843a) (w 0x265605d892e9327 0x77e0eb81df05f9 0x14124cbc5a70c05 0x260c1af499989b2)) (q (w 0xc841584983863e 0x26762e985f89337 0x182430285651199 0x2686176870e933f) (w 0x268e13680e31071 0x1574489882d133d 0x259c4a6482d8b82 0x9441b0491392d6))) (q (q (w 0xcbc302494d85f2 0x18224b3c8cd03ce 0x20622cdc6070b36 0x12448c441b8836) (w 0x64e0a181928c0f 0xea22b5c5430ad5 0xdb41d643a986da 0xeae1b683aa875b)) (q (w 0xe2a226c36f0899 0x50c0c8438b86d6 0x65e0a181968323 0x58a0cac1430329) (w 0x16c446f41638282 0x20662df829a8c13 0x2342450c5b11141 0x50442f48d18b7e))))))) (q (q (q (q (q (q (w 0x152e29c854a90bf 0x5e20bdc13b02f5 0x4f413541798276 0x110e1b3844284d7) (w 0xdea1bec36306f9 0xd941ce437b86c6 0x156e29d855a873b 0x135a2acc53b0ab1)) (q (w 0x4e40a744d78a7a 0x54609c8150829f 0x220a42cc0f110b1 0x16fc49248838b66) (w 0x240e2d989029233 0x22fa46ec5c911b9 0x12bc20748bf83b6 0x13f62e284fc881f))) (q (q (w 0x13a2492c53b1275 0x18ac00544e98272 0x1886310800a8c57 0x752005c6290015) (w 0x19b40ea46298cd6 0x75633881d48cd7 0x9aa336c67904d5 0x1a741e8426b8cf6)) (q (w 0x19e634f83d08ce3 0xf4233dc6a307a1 0x1ab422143d18d4a 0x110e35784428d3b) (w 0x135a34fc6c309ad 0x1b0426b46a38d8e 0x1ab636284d68d4b 0x19f226bc6bf09ad)))) (q (q (q (w 0x1b74349467d8dba 0x18a636e86288d27 0x135a338c6dd0ce1 0x1b7c32c44d78dba) (w 0x1abe36f86ca8cb3 0x19aa310c6df0c41 0x1b7c33c466b8dbe 0x1a9636f86a48cf3)) (q (w 0x199232dc6db0cb5 0x1b6c34646658db6 0x1a5636d86948d1b 0x1a7a34ec6db0d39) (w 0x1b5432e469f8db6 0x1a5e36a86968cbb 0x752005c6d50015 0x1aec32941d58daa))) (q (q (w 0x1a3e35d868e8ca7 0x1aaa34cc6bb0d31 0x1aec35c46ab8d76 0x18ae35d862a8d73) (w 0x1a1233dc6bb0cf5 0x1a1c33046858d0e 0x19a634386688cc3 0x190231bc6870c6d)) (q (w 0x1a1c32a46418d0e 0x1a1e3e0801e8cab 0x7a1b7c36f003d 0x1ca400f436b86d6) (w 0xdb61b6801e8d77 0x7a1b8c371003d 0xf7400f43d587aa 0x1afe3ab801e87bb))))) (q (q (q (q (w 0x7a360c7af003d 0x1e6c00f46c38f66 0x1b1e3e3801e8d8b 0x7a365c7b7003d) (w 0x1eec00f46d58f0e 0x1b763b8801e8db7 0x7a36fc6e9003d 0x741f0401f8e0a)) (q (w 0x1ba639583e0803b 0xf82009c01307c1 0x1d1437440198032 0x1a1e3a2868687c3) (w 0xdc235dc1370d75 0x4fc3514371828e 0x1ab609f86ac8d47 0x1a9226bc13f09ad))) (q (q (w 0x4fc34f46a5827e 0x1afe38d86be8d3f 0x1b0a360c72f0d81 0x1c9c36246c38e66) (w 0x1b1e3a686c68d8b 0x1b52365c7370d95 0x1cec36d46d58e46 0x1b7638f86dc8db7)) (q (w 0x7a36fc6e50dbd 0x2374158401f8df2 0x99413188948dcb 0x39c06f87c28dd3) (w 0x1c9e2e4850a8e0b 0x153c17d4729830a 0xa4414b84e104de 0x14bc0ac85b512c6)))) (q (q (q (w 0x153421585768e57 0x1dc617d82948eaf 0x1e1e0ac8271052d 0x1dea3cdc32d10a5) (w 0x15e23d7c7730726 0x231a2bcc5270aba 0x37c35f47b385ce 0x60446647b781ce)) (q (w 0x15e430185070a9e 0x14bc26c85c10aba 0x1eee0c285068af3 0x1f062cd81fb1321) (w 0x224a3e3c37308b5 0xa12429c43d0876 0x5c444a487190e2 0x5940d3489382d6))) (q (q (w 0x93c12181e6918f 0x93e0b784f68487 0x23762a984ab0c01 0x24ee09d8139034d) (w 0x22aa4b5c2690551 0x22ae2e5826d01e6 0x74618881d10629 0xc4619083290f31)) (q (w 0x13e218ac58d0551 0x5b4155499182de 0x4c00c86c6934b 0x14fc2f449a79016) (w 0x14fc2f349a98a72 0x26b6133858e9357 0xb844d7c5d70bd5 0x26c62e1860a85c3)))))) (q (q (q (q (q (w 0x26ce106820f0bf1 0x26d61b3836308a5 0x83410588bb1365 0x8ec31486769177) (w 0x19de33886a68477 0xab24dbc58b09f1 0xa9a4dcc20d0416 0x14e44d549bb841a)) (q (w 0x4ec09c81aa9357 0x26fe0f685ee937b 0xc4a4d7c2db135d 0x15742bf49c1858e) (w 0x14fc29d85f69387 0x271e2ed85fa938b 0x15742cd49c98606 0x27361d085049397))) (q (q (w 0xd1a4e7c55d0a4a 0xd41b549d18606 0x275601481aa93a7 0x182a4dfc1ef137d) (w 0x172c14d49d78aba 0x274e0a089d293b3 0x17e24edc0f30575 0x1b642ac49dd8bb6)) (q (w 0x2786175889493bf 0x141a4f1c5d50bd5 0xb6c4e849e58aba 0x8b4119867293a3) (w 0x27a6184834893cf 0x27ae2b0818b0a0d 0x7400980190d95 0x1a0418b49ed8fda)))) (q (q (q (w 0x416082849493df 0x267a24ac43b08a5 0x26224f8c611063a 0x18441288245063a) (w 0x27ce0b781aa9313 0x6b24fac6d70ab1 0xcdc4cf49f782d2 0x202c00e89a693f3)) (q (w 0x27ee26287e4934f 0x182a4fec0f31071 0x9140f349ff882e 0x18044054a0184a2) (w 0x5041494a038a8e 0x150c5014a05828a 0x281e2d382969407 0x642504c2eb0695))) (q (q (w 0x88e28585050446 0x23340f3832f0c05 0x180a123c253048e 0x91c2bf4a0b8aca) (w 0xdec34786ce848f 0x11540fb802b0a96 0x70e0cb81c2941b 0xc14507c173054d)) (q (w 0x100c1ff84f49423 0x2856369855a9427 0x13da4e7c5c3139d 0x17442c1860b0aa6) (w 0x13fc2834a178bd6 0x13fe2dc85f10a0a 0x152a50cc2e70bd1 0x28763148a1b8d92))))) (q (q (q (q (w 0x184c18e82f903f1 0x287e1c9876083f3 0x26224b4c5c912d1 0x40a4c4c5c10aba) (w 0x15242714a21859e 0x257e022895e9447 0x143a512c54d0b01 0xc741ad4a27808a)) (q (w 0x144c3b04a29929a 0x258c2724a2b8eb2 0x106e20d860a945b 0x88611085c90329) (w 0x28be2c8859d09c9 0x203a20dc5a70835 0x5742704a31927a 0x11b408e4a338a9e))) (q (q (w 0x28de1988918946b 0x263251cc4d909c1 0x89c4b9498d8c1a 0x16fc4c7881892e7) (w 0x265c4ab498f84da 0x28ee0c58569132f 0xac251ec04d0329 0x103c2084a3f82ca)) (q (w 0x10461c983ba881f 0xada520c2190329 0x26fc1a540f181e2 0x124422a49bf85d6) (w 0x4f41534a43891a 0x174c2c74a458276 0x29260b782aa948f 0x163a525c2ed12a9)))) (q (q (q (w 0x128c4da4a4d84c2 0x29462b2859a949f 0x8a62cd82290239 0x1c0a529c0bb0e05) (w 0x1c0e23f87b1149e 0x275a527c43309a5 0xe7c28249d78b82 0x295e2e0856714ab)) (q (w 0x180252cc1590521 0x273252dc5c10aba 0xd9423449cd8b8e 0x12e42cd4a5d86ce) (w 0xb941424a5f8ac6 0x1e1a530c0bb05cb 0x95c41d4a638b6a 0x294c22b4a658c22))) (q (q (w 0x166a529c36306ce 0x131c2cd4a67897a 0x1bc07e45638ac6 0xc1c1a34a698252) (w 0x26362d7898c94d7 0x2102536c55309e9 0xe2c2724a6f8ba6 0x16ec28e88c094e3)) (q (w 0x16ee18d83568a3b 0x3f2487c261121d 0x48c1a54a7381c2 0x29de26c84e494eb) (w 0x245a53cc3070689 0xc1c1544a7b84c2 0xb9c1414a7d84c2 0x1c0e38187b894ff)))))))) (q (q (q (q (q (q (q (w 0x1e1a540c1650359 0xada541c5b5018a 0x17144834a8584ea 0x2a2619182b0950f) (w 0xa5a545c185056d 0xa5a546c0cf0b6e 0x2a461368a8f8b6a 0x18021a1c2390685)) (q (w 0x19940bd4a93896e 0x10843558666952b 0x2a5e0ac8a908d57 0x5942a9889b10dd) (w 0x273a44dc4f909ea 0x32c3614a9989b2 0x26c44a4a9b818a 0xa9c50882ab0602))) (q (q (w 0x5641378292912b 0x8f611e88489423 0x1412424c5c90565 0x171c1d54a9d8b82) (w 0xf4254fc5070a12 0x1432550c3ef091a 0x1922551c55d0b82 0x58a552c30b061a)) (q (w 0x13643944163806a 0x2d405e862e954f 0xb4e16981029553 0x17a4014862f1541) (w 0x2aae14185eb050a 0xa12556c0e30561 0xb4c08b46e98dd2 0x2abe17885ea85a7)))) (q (q (q (w 0x984132802d0c45 0x188e22882850516 0x2872553c521154d 0x17ac2f483ef03ea) (w 0x35c4d2814e943b 0x19cc337862b0cb6 0xa0c0fa85ee9563 0x1042344ab385e2)) (q (w 0xe7255ac0d70556 0xe4c27c4ab787fe 0x2aee21c858e9573 0x1bda55ec7350e62) (w 0x1e1c35d4887910e 0x1aea3c3c06700da 0x9b407380df12fe 0x2b0607686ba957f))) (q (q (w 0x2ae2561c37309c5 0x2af2562c13f0276 0x4fc09e848308f2 0x2af64d1874b0ba6) (w 0x1cd4563c4750e71 0x4fc2e9858f0872 0x125c43c4ac9827a 0x1374565c2d708b6)) (q (w 0x1cc40678a8d052a 0x10dc13685b51592 0x4f409f85d30b1e 0x33c56582949593) (w 0x11dc3964acb8b6e 0x3c62e280f0959b 0x9b4078804d1071 0x125c43d85ac81e3))))) (q (q (q (q (w 0xb5c26e845b09b6 0x3242238295052e 0x171413680f10d76 0x1cc42db8ac90e96) (w 0x344136891c81e3 0x1cd2068c73101e2 0x148439e8ac513fa 0x2b243a5851104da)) (q (w 0x23c2078c52d0e5a 0x1bdc1d984a305da 0x6ac28d873d09f2 0x14b439680f10e32) (w 0x144409f81390276 0x2afc4c340d181a2 0x2b243a580d10e4a 0x3c60738ac081a3))) (q (q (w 0x1aec0c180670649 0x2a5c06880c50196 0x31406586ba864b 0x136e4e98aca888f) (w 0x2554398847f0e71 0xb5c2e2874b0dee 0x13761368591052a 0x21ee30584ab08cd)) (q (w 0x137626e8abf12e9 0x24fa4e9c42f0af5 0x17244b9893f8316 0x14a4b9c0d104da) (w 0x6ac27c8055071a 0x3c435d82b1044a 0x4e409d80c50196 0x1cf428a84dd027e)))) (q (q (q (w 0x1c6455e874712e6 0x62422340f1864a 0x1d2a078c4dd01e2 0x3cc23741898ba6) (w 0x163c2fb84370956 0x14143a585530ba6 0x4fc09e83a1139e 0x145439e84d90b92)) (q (w 0x18c226ec5190e5a 0x11ec39c4631892e 0x174c2c784390e62 0x4fc09e855d0e96) (w 0x79c2f0801c92e7 0x5840ae854d0d76 0x1cc41c0888309be 0x4f42e8858f0872))) (q (q (w 0x3c409f8741026e 0xe7c283818f0b6a 0x172406884d90a0a 0x145439e85190e5a) (w 0xc9438c8abd0e8e 0x12ac483874a8703 0x10dc2c784650ba6 0x14141c683810b5a)) (q (w 0x172409f813d12e6 0x1cb428a873d09b2 0x16d426e87350a32 0x1d1c06883250e32) (w 0x2521c0c26d157a 0x1ce4099c4330266 0xc8439282390dc6 0x24ec11584470092)))))) (q (q (q (q (q (w 0x4e409d81ab00aa 0xadc19287190702 0xd1a26ec29b04da 0x4c439286f705da) (w 0xc8439245e18242 0x3f42f086e30472 0x24ec14d82ff09ba 0x4e409d81ab00aa)) (q (w 0x137619287190702 0x33c37b89290e61 0x23b442e85e1815e 0x16440788741026e) (w 0x3c626e85cb0e6a 0x10c42bf84850c35 0x3c439282390dc6 0x2b1427b872d0aa6))) (q (q (w 0x172c2e487350e7a 0x34409f84dd0b8a 0x4ec55e893b0456 0x2afc19287190702) (w 0x4f409d887c81a3 0x4f409d82aa81e3 0x1b6431b8060864b 0x6ac49d855b0472)) (q (w 0x2b1427b84f90732 0x24002813b0a2a 0x160e7813f0272 0xe2a004c3eb0769) (w 0x169423741cf87f2 0x137609a835e8703 0x169609f813d1575 0x1ce230dc2f90639)))) (q (q (q (w 0x152c2f44907890e 0x1b403386ba9277 0x170430246bb81fa 0x1744002860f0e7a) (w 0x12f452282ff0b4a 0x241c3a380f10e96 0x1639c80d10e42 0x1438c8a830d75)) (q (w 0x4ec15580d3025a 0x1ce40688721027a 0x11fc39840058bc2 0x13da002c739000a) (w 0x11d439a40f18a2a 0x1b8a002c739000a 0x15402e80fd0262 0x4ec15589bd01a6))) (q (q (w 0x1c840028725027a 0x73c272413181a2 0x111c3c346bb89c2 0x23b450881e6888f) (w 0x13840c0854f0dc7 0x16d426c81590382 0x144428c871904ae 0x241c3a38741026e)) (q (w 0x1b8a39cc0050e4a 0x95c2a781c10302 0x143928741026e 0x13642da815909c2) (w 0x178409846e38a42 0x1ce656387350e72 0x88c2d285c10311 0xf1424080690e62))))) (q (q (q (q (w 0x34c09585e101fa 0x1c8409e813b0556 0x1cd4002872501a2 0x1cb429284d9158e) (w 0x1a637187190e72 0x28420c4c12b0b75 0x111a111c5b505ee 0x14bc0e485b500ce)) (q (w 0x4dc0ac8223047a 0x4de00287250e82 0x1439285e110d9 0x4c4566400581a6) (w 0x1d1c034873d0a2a 0xecc5664131920e 0x1cc437b84a308b2 0x1cd409880af019e))) (q (q (w 0x26f427c8055000a 0x1c8409f813b064a 0x4dc38c851501a2 0x241c3a380690e7a) (w 0x23b418e8942800b 0xeaa034ca29129a 0x3f2068c507082e 0x221a098c0e700ce)) (q (w 0x4f4002871d0272 0x4de0688728800b 0x4e607e80730915 0x24fa09dc5d90b1d) (w 0x165427f413d8b92 0x1834291855d0b9e 0xd601a838a827f 0x1a7a192c3690d59)))) (q (q (q (w 0xda435143c586d2 0x135e1b484d6888f 0x2a6a1b4c3690d49 0x170409f44ff819e) (w 0x148e29c8aa0827f 0x28ea034c61100d1 0x167428645a58b92 0x16e44c645098a12)) (q (w 0xcce19985a48a1b 0x163a2d2c7cf1455 0xa8431785b9888e 0xae41ca839301aa) (w 0x14381846508ce 0x114c21c83790b77 0x1430e45cf8872 0x18363078a4e8bc3))) (q (q (w 0x187615f82c1054d 0x83434fc8eb09ed 0x10dc3e346a3841e 0x12ca352c465076a) (w 0x11ba356c6790d66 0x114a224c5c30892 0x18bc2f083d10932 0x9a415546e3800a)) (q (w 0x236422946f781aa 0xac4f04719893e 0x1422a84530bd6 0x187c31e80be8e3b) (w 0x10041dd4721800a 0x542392c38f104e 0x8d4210472d83d6 0x1cd632b81508e63))))))) (q (q (q (q (q (q (w 0x55c4b1852f1205 0xdac2544739819e 0x3841eec3d507ba 0x56414b81450b56) (w 0x1ce406785b71506 0xf74033886c8953 0x56414b81450b56 0x1ce406785b71506)) (q (w 0x37c36d43dd8952 0x38406e86da8953 0x143c2a189308e73 0x7436f473d8b82) (w 0x1b7e37980190026 0x1d0606a80d70e41 0x1d1e2e184b708dd 0x110a3a5c329126d))) (q (q (w 0xbac2f544438922 0xa9c01e80da8923 0x207c2fc47878552 0x221e34d839c8f8f) (w 0x224a46cc0051249 0x1430f4893800a 0x2e002800a8c3f 0x214a310c0050c41)) (q (w 0x143174853800a 0x189600286248c5f 0x19ca315c0050c55 0x1433a4673800a) (w 0x19be002866e8ceb 0x19aa314c0050c51 0x140ea466b800a 0x1926002864883ab)))) (q (q (q (w 0x8ea475c00513cd 0x1444a423b800a 0x241e0028aa4912b 0x1ba2311c0050c45) (w 0x1455546e9800a 0x24c60028a1c924b 0x2ac249fc0051551 0x11c43f74005800a)) (q (w 0x18ac33949438906 0x26361cb84f892e7 0x141a4dec81b056d 0x273e26c81850a42) (w 0x18ca2b5c56b0af5 0x18ac32f49e18c3e 0x6436d49e7829e 0x27f63fb801d0026))) (q (q (w 0x23aa508c62f07a1 0x28761a3834b0602 0xb9c18189310505 0x2562514c5830b16) (w 0x23824acc5a90b32 0x1ac425348e18286 0xa44f344a78ce2 0x2242358c283050a)) (q (w 0x241c324899d0426 0xbc416f849f0932 0x5d42ab84fa9457 0x1a8449f83c5072a) (w 0x11920bac64907a2 0x111a51dc4af071e 0x29161c98395127e 0x27ba421c6211085))))) (q (q (q (q (w 0x26c39049ef83aa 0x2a6e1078558949f 0xac43cd817d1161 0x128c05d88889163) (w 0x2a961ba8a109543 0x24a422980b90166 0x2aa61ca838f0872 0x1e52545c5c91515)) (q (w 0x121c3fb4aab8642 0x2aee0c2850e9563 0x15da55ec2570ec9 0x2afe2a08543085e) (w 0x15142a18a810a0d 0x137c01a84e09503 0xd62a2854107ae 0x273a560c5191579))) (q (q (w 0x2b163ca89cf8b92 0xeaa563c2f30e25 0x95c0b14ac9808e 0x76c2d984e109be) (w 0x2b3628885450a82 0xf0426f85910a09 0x2b043e98577078e 0x15142a085430a22)) (q (w 0x2b3e24287f68783 0x2a023ddc5c90f75 0x1b7c01a805d0b22 0xf5c115825b0a36) (w 0x113c3e983df07b6 0x1d94567834f0782 0xd3e558880704ae 0xf6c1eb847f13f9)))) (q (q (q (w 0x146c28343c187be 0xd3c1e087e09503 0x141c0288504869f 0x143a568c5450a86) (w 0x15142a1818f1272 0x2bc497871295a7 0x1a8434a839c95ab 0x2b5621c8ad495af)) (q (w 0x202a56cc3c50d41 0xf0c1d54adb8652 0x25c606589708787 0x6ba56ec0eb056d) (w 0x96c36f8adf80ba 0x139c0ac81490eca 0xf6c1eb822b0b6a 0x144c2a2854107be))) (q (q (w 0xd3c3ff88070fa6 0x11e423884770716 0x25c61a6897107ae 0x2b860678ad50fc1) (w 0x17e4277c4ef054d 0xbfc56d85d30b1e 0x1e5414a825f0872 0xd3c3ff8ae110ba)) (q (w 0x2b6e1a689710fda 0x1d94571c16f054d 0x2b6c3f0847f07ba 0xa5442e825f0f2a) (w 0x25c43f682ff15c2 0x16d41a787ff069a 0x25c60b781ac869b 0x2aac56dc26115c5)))))) (q (q (q (q (q (w 0x1ffc17f82570eca 0xd361a6877f069e 0xd3e06f80e70d0d 0x10d2555c38b09c5) (w 0xf6c1eb854304b6 0x145455e44358a82 0x2b8e2958806957b 0xf1c21a847d0069)) (q (w 0x16bc29586270aee 0x15142a085430c2e 0x8ac56f87d2806b 0xf7c1ed825b0dbe) (w 0x1514270814907ae 0xf6c4fe43c78a82 0xf1c55f83df07ae 0x3cc4f643c78eca))) (q (q (w 0xdcc15883b90726 0x5940b784e70f2a 0xf5c0d781ad0292 0x15142a083df07b6) (w 0xf1c29687d300ba 0x1b7c3b2834d0456 0xf5c1ef83db04b6 0xf1e01a8807157a)) (q (w 0xf1c21ac61913f9 0xf1e1eb83df07b6 0xf5c2968abf13f9 0x1e5223ec3df07b6) (w 0x5940b786278566 0x11f43e9805d035a 0xf1c2c88599086a 0x1b7c01a8807157a)))) (q (q (q (w 0xf6c1eb822b04b6 0xd63b2834d07be 0x233a1e3c54314cd 0x28f415a443582de) (w 0x1644270447d8566 0xd612b8034947b 0xa5a55ec5c10c05 0x221a55fc5a10b22)) (q (w 0x146c3ff48878c5e 0xcc1c54ae5806a 0x16d414884e715cf 0x2ba62a2854107ae) (w 0x5940a48a3d0a0d 0x27f251ec1ad035e 0x17451e4aeb890e 0x1b7c2a0822b1582))) (q (q (w 0x201c12b876504b6 0x151401a87ff15d6 0x150c1eb83db07be 0x13840b184de84b7) (w 0x58e2a2854103b6 0x151413c85070b22 0xd43ff82570a86 0x64406f82b48dbf)) (q (w 0x16641c18ad10d0e 0x52427084e30b22 0x8ac36f8165034e 0x1d941a6854103c2) (w 0x151401a87ff04ae 0x240236fc25b0fa6 0x2b441c681911296 0x16442cc85070a0a))))) (q (q (q (q (w 0x1b7c56687e102c6 0x96c3e989cd0fda 0x9e41a681e104ae 0x150c2a280350ffe) (w 0x34c48087e082c7 0x1b7e220858e84b7 0x163a4a5c3c50b1d 0x2b940b149cd8be6)) (q (w 0x119e06a846682c7 0x172414d897f069d 0xd340b1877f04da 0x1f821a7c0350ffe) (w 0x244251ec8270902 0x181c3f088270872 0xeac0c882550902 0x141c2828ad1071a))) (q (q (w 0x1514095845d03c2 0x1ffc1a7854307b6 0x1a1a488c34d006a 0x47a560c0c50196) (w 0x2b3600a804f0096 0x2b34572c4850755 0x2bae1ef83db03ca 0x540268049023d)) (q (w 0x46c0628a20823f 0x6c43038abf0526 0x78408f819104aa 0xd341ef83db03ca) (w 0x4ac1a781630efe 0x27f208fc5a10b22 0x117408f850915d6 0x150c1eb83db07be)))) (q (q (q (w 0x24441a680350ffe 0x171c3f684850992 0x150c2838a9f0b82 0x1ffc2a283df07b6) (w 0x24443f6411f806a 0x1ffc08f85030742 0x20451a43d7806a 0x22ac072819104aa)) (q (w 0x78408f83d70756 0x47e095834d07b6 0x3f412ac0c50205 0x46408e8081011a) (w 0xf7c1ed81e503c2 0x394236812b069a 0x2361ed811f0786 0x23604681630efd))) (q (q (w 0x2b3208fcabd1015 0xf7c0f288270956 0xe9c3f6838d069a 0xf0e01a87ff011a) (w 0x58c3bf80cf10d9 0x1f84046804f008e 0xb5c4aa408d8786 0xa5405789288787)) (q (w 0x202c3f687130786 0x16442d085c10b8e 0x1fb423b8ae887af 0x14440d3814915c2) (w 0x14140db87650456 0x1f841eb850f02ca 0x150c01a87ff0782 0x58c3bf808d0a8a))))))))) (q (q (q (q (q (q (q (q (w 0xd4c1e1811e8993 0xd342a387130992 0x1f8401a87ff0a86 0xd44148411f8782) (w 0x69c0a4811f01fa 0x13402285110eca 0x14140b281b70322 0xd3c3bf83d70a1e)) (q (w 0x15140f0854302c6 0x23401a87ff0456 0x15da01ac3c10fc2 0x2363fb86150866) (w 0x10e42d685b70fc1 0x47e2a28547086e 0x58e1a282ed0e25 0x12ac1a6c121114d))) (q (q (w 0x29bc02680490692 0x17243ca8191060e 0x8ac2a285050a12 0x15dc307880b0f52) (w 0x9742a185410866 0xd3e0f081db006a 0x12e027804b114d 0x7842e485c715ca)) (q (w 0x1174572435187b6 0x11d43f6435387b6 0xd4456883530783 0x183c1a784cd09a2) (w 0x15042a184330aee 0xd40f081db04ba 0xd462a08ac2869f 0xd4e2a185471211)))) (q (q (q (w 0x79419c83df1599 0xd3c3fb44c983c2 0x140e290834f8a36 0x181e2a285411149) (w 0x1eee2a285430f75 0x58a452c8f9054d 0x151c2e0860b05fe 0xd43d4822b0a86)) (q (w 0xa44053811891f3 0xab416b812101a6 0xce41838a790692 0x5940d888f91016) (w 0x8ac1ef81e503c2 0xd43d4829d069e 0x6c62c88606814f 0x15142a180a70a0e))) (q (q (w 0x23d41a240a7869e 0x23e601a87a90456 0xc1c40585c10c15 0x24262a1854705fe) (w 0x242405388f90efd 0xd3c29080350f52 0x23e647a877e814f 0xd3c2a180a71589)) (q (w 0x202c1838854814f 0x1eec28387950b82 0x1441d387ed0a06 0xd43d485450a86) (w 0xe3405384ab069e 0x223e447880a90ab 0xf6c42a846d0755 0x172455d446d814e))))) (q (q (q (q (w 0x142242ac5450a86 0x223a281c5430a06 0x140c0b281b7153a 0x15142a188550f2a) (w 0x12ac1a780350f52 0x12ac51e434f814e 0x29c1d087ed071a 0x1c4a053c34f08da)) (q (w 0x964379834f8246 0x1ea411583070692 0x964379446d806a 0x8ac1a783488a07) (w 0xd3e28180350f52 0xd3c281c2ff1559 0xa0a1a7c46d0f2a 0x984270814911ea))) (q (q (w 0x17143ca81b10efe 0x15042c8834f1016 0x6c601a87a90a8a 0xa0c12f82610c4d) (w 0x2a84389434f8292 0xd3c27085b30fc2 0x150447a834505fe 0x1ea40d8822b0a8a)) (q (w 0x16d430341b1806a 0x181e23182ac869f 0x6c60d8834f0efd 0x189e3ca80eb0561) (w 0x150c2a385c31525 0x24462578924911f 0xa4a510c0e3056d 0x28d60f281db05f6)))) (q (q (q (w 0x9742a085430119 0x78401a81db0362 0xa1c2da877e811b 0x52404d80a109be) (w 0x16c1b983510c4a 0x10841dd83b500b2 0x12b435086790d52 0x240451d84650e32)) (q (w 0xe4c23f87e10872 0x1efc2a285410a6e 0x1ffc28a85d30fee 0x1f4c3fb83c1014e) (w 0x974041808d100e 0x1d940f081db006a 0x26dc43e40838362 0x1214041408d82de))) (q (q (w 0x34c15d40838fee 0x183c2bb435185fe 0x15de2a085430866 0x182518c3931461) (w 0x35c4a849e193c2 0x15dc3fb49518736 0x6c412e80831016 0x20e01a81e103b6)) (q (w 0x6c62ea84990bcd 0x96e07e847f04b5 0x20a12ec5750105 0xcd449b45778a5e) (w 0x8ac0b149378b8a 0x299a0b1c0350f52 0xa9a51ec54305fe 0x1e544dbc16f136e)))))) (q (q (q (q (q (w 0x2a4e51e80a70ffe 0x10e455dc47f0fc1 0x171430084ab08ca 0xe4c2a185471526) (w 0x29c3ff888f0fda 0x15dc3b2852d0fa6 0x1fdc12e80830a22 0xbfc183862684bb)) (q (w 0x974236880a8c4f 0x132429683ac88db 0x974053808307b6 0xa4a1d6c035053a) (w 0xa4a264c5910b42 0x1324237825f0b2e 0x69c16b877f0292 0xeb453c887d15b6))) (q (q (w 0xc1c04185110456 0xd43d4825d1016 0x1ffc236876502de 0x12ac45243ad814e) (w 0x11b43b2816f075a 0x202c18380a70ffe 0x39401a87a904ba 0x1ea413688f881cb)) (q (w 0x189c1a28add006a 0x202c01a87a90456 0x3943ca85cb04ba 0x1f84087882281cb) (w 0xa5405780cf0e26 0x8ac1a4834505ae 0x3943f680350f52 0xac415b82ff0b22)))) (q (q (q (w 0x2d442143ad81c6 0xb9c4bd834488db 0xeb43bf822b01c6 0x22921d6c0350f52) (w 0x5bc183808d0c0e 0x1e542bb87650c0f 0x1ffc0418511075a 0x202c01a87a9014e)) (q (w 0xeb607287ed04ba 0x18942fa809b1029 0xee40ce805909f6 0x139c3e983730726) (w 0xc0c184866f0a5a 0xd140a4814d0296 0x1dfc1738283050a 0x1d94303879504da))) (q (q (w 0x1efc2a285410a6e 0x1ffc04185110456 0x202c01a87a9014e 0x97c07287ed04ba) (w 0x20c29783ad0b32 0x1140da81948107 0x182c44e879481cb 0x5942a1854706a6)) (q (w 0x24320dac4ab0106 0x17140c981b7836e 0x13e42c585b3036a 0x15142a081e11462) (w 0xe4c289808302ca 0x6da0dac0a70ffe 0x6de04185450a82 0x1f4c23881b50fd9))))) (q (q (q (q (w 0x52446f877e836b 0xd140d382d711ea 0x6dc2fa87650326 0x13ec2c485b308ca) (w 0x8ac0f0839309f2 0x6d4405808302ca 0x1f4c28980350f52 0x1fb201ac0a70ffe)) (q (w 0xd6240803508e2 0x1f4a0dac6750db1 0x29c3ff8513090a 0x1fb41c987d284bb) (w 0x58a1a9c475090a 0x13ec21c84650bea 0x97423a83530fda 0x29c3ff808302ca))) (q (q (w 0x58a01ac0350fc2 0xd4405860f147a 0x52414140358fee 0xd42d7880682c7) (w 0xd457141b7836e 0x201c30a87f684bb 0x16fc12e88c1006a 0x20c0f081b70326)) (q (w 0xd601a8807014e 0x1dc2041c5d30bd1 0x29e0f281db019e 0x1eec28388bd0f29) (w 0xd620dbc5450a86 0xd40f281db05fa 0xd3e1a7876484bb 0xa9a1d6c2630505)))) (q (q (q (w 0x15542fb457784ce 0x1dc631486c88c4f 0x23aa447c4f30355 0x23ac1a548bd8c56) (w 0x19de33b842091eb 0x23e6337816d0c49 0xf1e3098329078d 0x24362ea848d0bcd)) (q (w 0x25ee2eb82df0bd1 0xac4549c04f0755 0x1eec0c288550a52 0xbfc1a3452987b6) (w 0x100420283b490ab 0x19ca561c373157f 0xd1a562c3090606 0x1192566c6f30246))) (q (q (w 0x13e427d85890bea 0x17240b287ff06a6 0x2b4617f829b0562 0x6b438c888b1535) (w 0x3f423f80550fc2 0x47c15b8ac102ca 0x14dc27585c915a6 0x45a08fc26d0f7e)) (q (w 0x65400a80490206 0x45e1ef81e503c2 0x6bc2f482330a95 0x19c402a82d70d92) (w 0x2b5438c80fd052a 0x9b43df85370872 0x29c3f04ad38eca 0x164451a814915a6))))))) (q (q (q (q (q (q (w 0x1d9408f8117056e 0x4b4071826d0f52 0x60c5608a96814f 0x16440ac8a34822f) (w 0x9b40538117056e 0x12bc25585d30bf2 0x38c56882b9095a 0x9431240a78782)) (q (w 0x1bdc0d381ad01ae 0x156454d8213055a 0x14dc35086790da6 0x10e438c411f8f7e) (w 0x181c08f8abb146b 0x12b42e985f90816 0x29c3ca830714de 0x19c040411f8f52))) (q (q (w 0xf6c0f08a6901fa 0xf7c453811904aa 0x2060f081e50672 0x5940368157037d) (w 0x37407082ad0d0e 0x47c3b2808101a6 0xc1c2f88035025a 0x29c3ca8a6f0956)) (q (w 0xd7a040c3c10f52 0x4d401a80a78c32 0xbfc053411f8642 0x143a053c135006a) (w 0x11fc1d587e107ae 0x7842a18191090a 0x289a0abc54507b6 0x2b541eb80fd008e)))) (q (q (q (w 0x15142a1847f0fc2 0x6e42824047826a 0xf5c0ab83ab0a1e 0x15141ed8543008e) (w 0x1f8424280fd08ba 0x11e09a8ae108fe 0x35c06a83790c5d 0x1ffc1c9896d0772)) (q (w 0x10e451a83d1008e 0x11fc02a87d30fc2 0x1efc29b80fd090a 0x11e5708795026a) (w 0xaa4343825f1239 0x11c06980dd01c2 0x17e420584ad15c2 0x1e542e980a70572))) (q (q (w 0x11e1e08081023e 0xd140d7814b1589 0x23d2040c23900ba 0x1954040812513a2) (w 0x126451d83d10cf6 0x1f4c3f08439132a 0x1efc29b848508fe 0x174c2f4887907de)) (q (w 0x1fdc023877f05ce 0x2ae2040c7650f52 0x14a455687ff02ca 0x14dc17f83091452) (w 0x21420840a788ba 0x83c2ac8125010e 0x29c2fc8347068a 0xf4433d86550dae))))) (q (q (q (q (w 0x10e44ca84991476 0x121423f87d30fc2 0x21e41f787bf0a6e 0x1dfc17385d30bd2) (w 0x2043fb87a9008e 0x129a040c7f70782 0x148c01e810d127e 0x17e41a3840b091a)) (q (w 0x22d453788e70552 0x2043ca8261060e 0xb9c2f4887907de 0x1efc29b87a90ba6) (w 0x2063fb80470efe 0x11c190861904b9 0x28ec55a8a10810f 0x1f8421c8499016a))) (q (q (w 0x14dc242847f0fa6 0xfbc01482610f7e 0x17ac47385e90506 0x11c3bf82610ba6) (w 0x1dfc56380870f2a 0x1fdc04083c1008e 0x183c2198932808f 0x6b40ca82390de6)) (q (w 0x15040f08055008a 0x2063b28165006a 0x21e26884cf1405 0xadc07e81170101) (w 0x1cf2040c5c504da 0x21ec1d587ff055e 0x20406980e712da 0x76c2e28ae1010e)))) (q (q (q (w 0x7943a285430a8e 0x1174405854507b6 0x1f8421c84850fa6 0xe4c4db408188fe) (w 0x18042e087ff010f 0x150c2a38a3d097a 0x1f4c3b2860f0f2a 0x2a0c34340a7890a)) (q (w 0x1cf208bc06700da 0x1ffc25589091192 0x34c1c683531022 0x29c08b80fd04b6) (w 0x2043ca8ae1025a 0x1d140ed847f0fc2 0x1ea4405854503ca 0x20ea040c0470fee))) (q (q (w 0x1fdc01a80810c26 0x2b32040c0471016 0x183c2be8433147a 0x150c3d482e70e26) (w 0x202c3fb80350a82 0xf1c040877f008e 0xf04023880b0fee 0x14641a740478fee)) (q (w 0x2062888ab1100e 0x11c0408acf0fa5 0x29e4e987d28103 0xd42a085430a32) (w 0x14443fb8ab1100e 0x144c0534117808e 0x201c01a85410a86 0x11c28887f71562)))))) (q (q (q (q (q (w 0xf406a8910814f 0xb9c45a82a90572 0x1efc29b83070ba6 0x1ffc3dd879504c2) (w 0x144408b8765014e 0x47e040877f008e 0xd42a0854312a5 0xd602385110fee)) (q (w 0x47c3f685c7036d 0x45c3b280a70ffe 0x2043bf80470a22 0x224208fc0350f52) (w 0x1dfc3fb84bd1212 0x1e5401a87a90102 0x59408b87650f76 0x47c40585c10a0e))) (q (q (w 0x150c05387ff0a8a 0x13da01ac0470a22 0x5bc37b40478b06 0x29e02e83ba8103) (w 0x45e1a2819b1121 0x263208fc17712a1 0x14bc0e4415782e2 0x22440cd828282ef)) (q (w 0x2c32341b7868a 0x14b444141db8f0e 0x79605e862483c3 0xe7401d80410359) (w 0x96e01f8a4e84ab 0x1c0c21c881108ca 0xd24085834484bb 0xd3e2028468855f)))) (q (q (q (w 0x12521a9c39b08d1 0x1a441e8837b091a 0x6b401c89008783 0x163a1e3c1710736) (w 0x101c4a243d7891e 0xf7e257846507b7 0x2772208c4bd0c19 0x19bc56284af1536)) (q (w 0x134624c89e2899f 0x1c5c37f89870e01 0x1724190829a8a47 0x6bc105817a8a53) (w 0x1040d545378356 0x150e2eb893a8a83 0x126433886490d92 0x151e136886e8a8b))) (q (q (w 0x5ea306c5d70bd1 0x1cb40a881ad0396 0x19a429b417b8a6e 0x14ec279840707a2) (w 0x1bce19d85228d0f 0x17e22a1c2db0a85 0x197c0bd4713860e 0x1d16310862b0cc6)) (q (w 0x5b41e88375110d 0x181c3e382ad0a76 0x101452e84ad060e 0x6aa3b2c43908d2) (w 0x197c0b789710e5a 0x6b23bfc62b110e 0x17823c3c1ab0e5a 0x1e9a3cac0270766))))) (q (q (q (q (w 0x1e9e29c853f1432 0x25144e284070c91 0x18ac13547a986ca 0x174c51a83d084d7) (w 0x1bf23ddc4ad095e 0x13d429b47bf9252 0x1924335840b0cc6 0x1f4e0d581af0416)) (q (w 0x251415c82150f51 0x1f8610a88fe8f53 0x1fb63c789a30ff5 0x5ea3fbc4850e0d) (w 0x19c435086570cca 0xe4c2dd817a8fff 0x19842e988af0766 0x2b5a2ddc3d10cd2))) (q (q (w 0xde4013802d111e 0x12644a284070b76 0x163c1518786900f 0x195c334817a9017) (w 0x201a43dc4d7088e 0x119401f83e90e06 0x1ffa403c8110872 0x28443d858f091e)) (q (w 0x123c40547ff8e8a 0x362247c4470cbe 0x147c551480b8c5a 0x229e3e687fb0fe6) (w 0x69a291c5230ed9 0x72c10888b582a2 0x17944758345062e 0x135c330858f0bae)))) (q (q (q (w 0x1a24348868f0cfa 0x17841bd83990142 0x19f601f83e9115e 0x126432482db0a89) (w 0x23d616d860c9193 0x150e35785430cd5 0x23241cc85370cc6 0x6bc0d5820b0466)) (q (w 0x1abe1f48027005a 0xe3c1d983930ffd 0x10e429186af0cfa 0x126401f83e901a6) (w 0x5bc44c85e08a47 0x284233ec7950726 0x229a3ffc379071e 0xb40d581650fee))) (q (q (w 0x1e5433e87ff0bc2 0x24a424c852301aa 0x115c1f48703100e 0x119401f838d08aa) (w 0x123a291c8110872 0xde43ff862f0c56 0x35433e87950872 0xe72247c3e9007e)) (q (w 0x1a541bc802d111e 0x251420386a10b76 0x204421c8465007e 0x1bce37986fc8b77) (w 0x184c1b0861b06bd 0x186e01a81350e2e 0x11941c686f9114e 0x594403c6fd0872)))))))) (q (q (q (q (q (q (q (w 0xb40d781ab0456 0x354247867d0bc2 0x34c38185bb0de6 0x10e4232803f07d2) (w 0x1bca247c4991022 0x22bc06a8407128a 0x123c01383b30f2a 0x1c0c29189290932)) (q (w 0x115422b83e901a6 0x204421c8465007e 0x123c4948710891f 0xe640b58648891f) (w 0x16ee54a866e8a47 0x142a33ec3230569 0x50c0f3488f831e 0xad415b8319063e))) (q (q (w 0x128450848a7806a 0x275247fc0b90936 0x2e442149098046 0x8c01481ae9223) (w 0x8cc0da8a9a9267 0x84c47f825d1266 0xc1c2fe88a5080e 0xfc04d87030c0e)) (q (w 0x2714408843908ca 0x202c47549539392 0x210c01f809b1266 0x263625187009017) (w 0x59438b85470dfd 0x97401180290356 0x1c0c488881101a6 0x10e4232803f0136)))) (q (q (q (w 0x4b420845479022 0x1c5c38686e10823 0x14fc29e858e8dc3 0x24cc11c86e09223) (w 0x1cf2370c49704ba 0x1a1c4a249d389b2 0xfc381849f0932 0x97401180290356)) (q (w 0x10e42328279091e 0xa9415c46879022 0x8c01481ab0d0e 0x9e4408848f04ba) (w 0xfc42146878946 0xdd41e849d588ca 0xbd410a866e93bb 0x25544a282b905c2))) (q (q (w 0x204421c89d493c7 0x8bc33749d58e06 0x1ffc152886a9407 0x18ac32f83750f0e) (w 0x204421c8465007e 0x278c29c88b2944f 0xac01f8a4f0c4a 0x204404d845308ca)) (q (w 0x9e424787030872 0xb8c14546878d0e 0x2f423649e38296 0x202a514c70308db) (w 0x272404d803f0e06 0x221c02a8a269017 0x4b4203802b01fa 0x181c4a985fd08a6))))) (q (q (q (q (w 0x2bc04d880b060e 0x123c3be87790eda 0xfc06986870e06 0x202e408843908ca) (w 0x7b60a581ed0515 0x17ec20385d907a1 0x7bc0d745d98bfa 0x289e381884292a7)) (q (w 0x13a43ff830b10d5 0x354426814b0bc2 0x2044232803f04c2 0x10e422a845707d2) (w 0x1ffc522813a90d7 0x4ee05a843906ea 0x1d1251ec0bb0e01 0x2e437e4a5d8056))) (q (q (w 0x21340a6886a952b 0xecc1c9853690d7 0x22e04589e09563 0x13a24e3c30b138d) (w 0x2752274c2610296 0x1c3255cc0b5017a 0xa43a24abb8176 0x5943b981ab0726)) (q (w 0x3f4158848500aa 0x1d1609a80af0ed6 0x13b4484862f088d 0x1d1415282a10b1e) (w 0x174c15c894505fe 0x123c3bc809b1016 0xfc06986870e06 0x1a1e408843908ca)))) (q (q (q (w 0xa1424c82df0f51 0x5340a589d504ca 0x115422b83e908ca 0xbc43d447458872) (w 0xa1c14582630932 0x115c1f484650e8a 0x1c0c236843908aa 0x204421c8465007e)) (q (w 0xbc4186866e88db 0x1e402947458572 0x13a43a282828f53 0x21ac05e8625138e) (w 0x2714236826101aa 0x2044232803f0d0e 0x14da236c7030872 0x6ac33785230cca))) (q (q (w 0x176c15f85fa8a47 0x157426c8a9c8ccb 0x2ac42f046878a36 0x202e2e2867c8e8b) (w 0x5342f084990ffd 0x1d12435c3e90e06 0x115c1f486210cc6 0x10e4232803f08aa)) (q (w 0x126429147459022 0x6ac0d781ed0416 0xa1c1318745004e 0x115c1f4870310d6) (w 0x10e4232803f08aa 0xe4c56c41ed9022 0xe6426b4745871e 0x1d141bd88af0d12)))))) (q (q (q (q (q (w 0x21ae1f485e50b1e 0x1c0c21c89c58932 0x7b40018265050a 0x10e4232845508ae) (w 0x97c33e87a683db 0x1e4c40489110b8a 0x123c40880d303da 0xaea0f6c46d0872)) (q (w 0x1264350467d8b8a 0x8d450147a7893e 0x82c4f081aa846b 0x1c0c312866f046a) (w 0xeb616f83ac93ab 0x280e1c983b314b9 0x69a045c08b0359 0x224e381889313aa))) (q (q (w 0x2ae40f64a5d85e2 0x8e41f286aa9573 0xa449983bd0a6e 0x1df447f825d0046) (w 0xe4c50184530a8e 0x1aae3818439071e 0xfc513c09b144d 0x2b06408843908ca)) (q (w 0x151c563c9930ef1 0x7b404d846d0d56 0x204421c8465007e 0x1c0c04545479572) (w 0x114c379898c8117 0x11b456080b90056 0x204421c80d303da 0xf5a0f6c5471572)))) (q (q (q (w 0x115c1f487ff064a 0x10e4130891108aa 0x59c33743d78726 0x1782355c1a70a8f) (w 0x1bce22a845707d2 0x213255cc16f1129 0x1bca560c0bd029a 0x2b04315843907ae)) (q (w 0xb6447586aa87af 0xb66130828305c6 0x1754355c9dd08a5 0x2444522858f0f4e) (w 0x18bc1c7843904c2 0x35c1eb8ac10c4a 0xc1433749dd81aa 0x8e42c78345058e))) (q (q (w 0x287455c8125064a 0x1c0c16c82e70296 0xb1e32882611222 0x1d42eb85470115) (w 0xc941e484090b1e 0x18ac4888887156e 0x189431d862f0d36 0xfac2f742d98e06)) (q (w 0x1e9c37184530a8f 0x834337463b8c4a 0x163c0cd85d71122 0x18ec1cc832505b2) (w 0x984488814b0502 0x1c0c31586250872 0x224c16c419b8176 0xa0c16f82f113aa))))) (q (q (q (q (w 0x244416381270336 0x1944315843904c2 0x277405d87030c4a 0x3543818ac107ae) (w 0x1754554419b81ae 0xa9c162811285b3 0x21411a82670c3a 0x221c3bf816f13c2)) (q (w 0x11442f083c907da 0x412042c7030c4a 0x128c21c84d10baa 0x5bc17a88b4820b) (w 0x2141e482550c76 0x26ac0828aa90bc2 0x123c12e84a308a6 0x1a6c21c84650336))) (q (q (w 0x354315865f0c5e 0x7b440880d70e06 0x44e2c385e6810b 0x1aa42eb87310ce9) (w 0xf141e886790b1e 0xef41f287a70932 0x114c4998703071e 0x24440b781670056)) (q (w 0xa401181ab0546 0x11940cd848f010a 0x8d621c81ed1022 0x8d437088071319) (w 0x594499822b0172 0xa401181ab02de 0x123c042802b08a6 0x11b440884650336)))) (q (q (q (w 0x96a042c43903da 0x204422984650056 0x6520cdc7030872 0x15942ae867d0092) (w 0x1714302859b0b4e 0x8d61dd837a83db 0x96e1ba83950ffd 0x38c19a81ed0239)) (q (w 0x97601d854083db 0x11a401e80390355 0x50c159425d84ba 0x1540d642c5828a) (w 0xf5e421846885eb 0x156a051c0d50145 0x5bc56d84fb042a 0xf042c78a45064a))) (q (q (w 0x24441e683cb0926 0xfb636c843904c2 0x5bc236c5f30b71 0x2af2247c2ab0552) (w 0x187c50d45418aba 0x994145814d13c6 0x23ac4fb45b9850a 0x22bc33d864900b2)) (q (w 0x1b2411686288c3b 0xe401e854b035a 0x16e430e840508d2 0x5342c382630bd2) (w 0x278c14582851352 0x1ffc1eb45b985ce 0x10e413285e10e22 0x236427d43d78e06))))))) (q (q (q (q (q (q (w 0xf14359816b0966 0x187635086790c92 0xdec27d819d0775 0x85a328c691088e) (w 0x13ea10bc1a1033a 0xdec34484d702d6 0x19d40e882170776 0x102c25786510d0a)) (q (w 0x163c30e8401081a 0x52c16f85e510d6 0xf5c4888287050a 0x115424f85b9132a) (w 0x10e438184571486 0x6b4117842083a3 0x16435481690776 0x22bc33c8649072a))) (q (q (w 0x1a3c367893a82d3 0x11a401c83bb06f6 0x26a40b484050802 0x1c0c2c3826304f6) (w 0xc9210bc25d0296 0xeec27d837b0d1e 0x10042058039007a 0x21ac0b4858f08d2)) (q (w 0x244414282df0bca 0x74412e814b042e 0x115c5218455093e 0x1f4a0b4c4390e06) (w 0xbc410587110a46 0x6ac0d7858b04c6 0x53401382870516 0x290c24f81690002)))) (q (q (q (w 0x2654381845508ae 0x2ac423441698872 0x17b41f585e11086 0x198c13e858708a2) (w 0x10e413f825d0c42 0x74638180b5017a 0x18943d38843069d 0x2d405e843904ba)) (q (w 0x114c4d482178e06 0x10e413f827d03a2 0x124c2c741d182d2 0x11a412d8a45045f) (w 0x2d405e87031086 0x2a0213dc4391222 0xf5e2e084d90aba 0x10862e283230c09))) (q (q (w 0xa0416f8a5d110d 0xf24421863b08d2 0x24fc348827b06f6 0x244405a80bd0e06) (w 0x9ee0b4843903a2 0x108430285c10f21 0x17ba291c7010622 0x1a3c36785b98a96)) (q (w 0x11a401c83bb06f6 0x1c0c35684050802 0x52c2288911017a 0x151c21c825d0502) (w 0x974140887909a2 0x10e40e8845104f6 0x11a213dc08502d2 0x191c2a3c40501b2))))) (q (q (q (q (w 0x10e449f800b07a2 0x18ee05a80bd0e06 0x191e1ca80590771 0x151624f822d0a89) (w 0x15141a28ac50965 0x123433d86790d66 0xc5c1a34545893e 0x7543298681024a)) (q (w 0xf14366467d8ce6 0x1aa62c7869b8a96 0x8b433e85d70c1a 0xf40d684fb0472) (w 0x102c25784690072 0x24443818545080a 0x24ea306c49f0872 0x1b3c35984b30ba6))) (q (q (w 0x2444381867b0cf2 0x1b3624f848d0872 0x1a6e2c7869b0bd1 0x1e3c3d186110841) (w 0x1b8430785228dc3 0x20fc27d869b0ba2 0x102c2578469007a 0x191c30686cd080a)) (q (w 0x85c0a582810c76 0x9ec229848d093e 0x12ac0b481d11222 0x5a621c8995010a) (w 0x1004205862f0ca1 0x163c234861d01aa 0x52c16f85e510d6 0x21345218285093e)))) (q (q (q (w 0x2444560845508ae 0x74621c8261156a 0x59c448820d0115 0x9840a58075000a) (w 0x1d6381861f0c72 0x175c03a85e50505 0x49c4a084470b1e 0x103420583b5058e)) (q (w 0x127c3d384050802 0x24fc488899508a2 0x187c32686250c56 0x98455a81d1016a) (w 0x1d656087030872 0x2b0405a862b07d9 0x2ad40e8893f0f76 0x22e21c82611222))) (q (q (w 0x16e2093c6bd0965 0xf2413082830296 0x224410681a6842f 0xa04178867302ce) (w 0x111c2c785d7042e 0x49c202840b1282 0x1b443dd80750116 0x74405a893f0c56)) (q (w 0x244456080850e06 0x5a421c8261156a 0x25b41d9817a80eb 0x18bc050808b88d2) (w 0x1a3c32f412786f6 0xf41dd878706f6 0x101420084690072 0xf423441698002)))))) (q (q (q (w 0x197c1ca80590f0e 0x40b4867b115e 0x746024822082f7 0x26c32f86670115) (w 0x210c50184688117 0x85e01587030872 0x22c10b42218bc2 0xac1ba817b0cf6)) (q (w 0x1c0c45787030872 0x52412e408b8056 0x244404e826b1522 0x74e057870303a6) (w 0x1eb2135c0b311fd 0x146c26f427b9346 0xfb606a896a858f 0x11a2206c269139a))) (q (q (w 0x9c0d5839d0546 0x163c317802d06f2 0x12bc21c8325081a 0xb401381aa8a47) (w 0x1dea2dcc6f70c5e 0xd6a306c78307ae 0x18e601a813503f2 0x5b4323c03b0f0d)) (w 0x5b432384688ca3 0x191e32c862101ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144294180267714720978730915843553859092484),(4,4021858626415561875526),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,80273342496796),(26,235),(35,554003234286264358),(37,628940642682630724100044357767),(52,9408893426019696132256),(58,468422195707027497),(64,463918594066292755),(65,8523710524),(66,468426044132204585),(67,31435871731112846626840617),(69,9683608115389810435192077194979611266200002437141),(70,38387232159441056772317225),(81,26297162090371741957390355),(83,3837283095438648746001),(86,7748447747163028619411),(104,4990047236500344315685013342699654),(114,1035925232752582793),(120,4464607518428148080678),(130,3468397761257946718229),(137,7248511027),(139,19647332235249081842475045),(143,468430991934283783),(147,20540663212429773680015761073513639787585118094103517107109892),(152,824251651279978631),(153,1013406682913554568),(155,40878466961410820634091620507504132230),(156,614085967227608355171910992020),(157,1416241614287347687134003805873288013120970758),(158,1071984270166646959),(159,17114800359),(167,1315075283132653572),(168,1315079681447600132),(171,3837386691974174941191),(177,90713736257586),(180,17281890989542605986325909657476210695),(186,778587062877597414863522444535021409837985480296792162325),(187,96768365985928),(188,10847144907794660253702),(189,1182081068773170219138751092532070464880975879),(196,8633945524590058242210),(200,819750800968704134),(201,1035927981531660455),(202,1035923583082487942),(203,1035927981531652230),(205,28413151353713248478396437),(216,7248502869),(218,1652879341253935148),(219,19647332235249081842548777),(225,4706088535477877643381044008779910),(231,1067469673342738564),(232,1112489724550111375),(233,249116768540006934392876841603570927312900),(234,1806001728584532012),(237,212945636320753039272520499204),(239,12685050031),(240,124259109773476),(242,119989023840511190087385094),(246,9445881505702342885536),(252,5172593872878760172897590335242388),(255,1153052362061512877),(267,141571921717750138172972188071083672485894),(272,9500730840775638869159329554308792814300404170756),(273,106115422920873),(276,77380661294717441678770326),(279,441404996392206386),(282,802216580480057762345920823300),(285,32038895664264827462058000),(286,8633945523490613698722),(289,8633945523490613641361),(291,5192928282312582782919344987062417),(295,4058752127208773836841),(298,807168341448865030987638505513),(301,2150158273491421285300415744196626),(302,3837314625581896466439),(309,262471398990104467994314973190),(317,864791745916813376),(328,103366241058964),(333,1107989974220185750),(343,292768063861006357),(344,104465886920854),(348,8523595838),(354,135252682399907),(355,1099008066954477764),(361,67103426629303556386209934),(364,2494998852345987930215192268914717),(368,6174498845),(370,292763116192899092),(378,617050326775963686),(392,106115690905654),(394,45633893752854),(397,1053948428495978658),(398,9408893426020367302818),(402,27112816739),(406,9408893424920318804130),(409,9445881510650816422063),(417,2398355985747239239697),(422,628940642424331266672179658785),(423,427889798859579414),(424,9076622340864583655447),(425,463918595878076423),(436,26374619235),(437,887298196832829572),(438,896305396087570564),(439,950348591616016516),(440,124804368744580),(445,1459208065542299652),(446,1459212463857246212),(448,9261373532570748764310),(453,954875284611965060),(462,12027736546106405347334),(468,1035945575865450695),(469,963883583378350214),(470,3959857188),(480,8275485590293334547251287871209476),(481,103912372346909),(482,26643054691),(483,31435871731119442756968455),(488,15053020595190753755202),(490,923326993851793540),(491,17114652838),(493,69825297244231),(494,1008923427472842921),(495,69824827506767),(496,119860593524899),(502,47832917008403),(505,1153052362061488304),(510,130303671771268),(518,38387010762492722228420627),(519,38387453479846891496267846),(520,140202833838225),(525,631423777164660390964994629766),(528,9445881521098123124919),(538,463901001746030614),(545,14757823148216879308818),(547,27381252195),(548,9408839397120100843670),(550,981902380739747986),(563,423386199232012307),(566,123315119533106292343693362),(574,74357424264358147099312296),(583,1010197458956893768208167018518),(584,67076383842349),(586,50583642480708),(595,262471399174598936929398964252),(596,1008906931979468932),(612,135802303979684),(615,4505289598187145576770025466120169486176075820),(616,6107603004),(619,26106183779),(621,527425932019624851274736910463),(622,1153045212618539184),(625,129757942939812),(628,172881056005563541084963187352185109266436),(631,4095641109555126394930),(638,633902378359536635932738773170),(639,99515802632276),(641,12282282047),(644,1071984270166769830),(646,2089209),(654,17181909223),(657,2507465043326784918893411075591938060496883999386311663622),(660,1040437629077069974),(667,727940178934492589958258294790),(672,1153061709118496958),(673,14499618265282013151276),(674,17614198003345022083402609351037648937),(675,688323377040990087716052025350),(677,200118431744044),(684,1648378493358686254),(685,1648386740299874350),(689,140754602811582),(693,628944875140655635248625090734),(699,34088820334630),(700,77380661335249838392287394),(717,1153061708313116862),(722,1035937876733272169),(732,8295763045718387087059775989792774),(733,262474118076966323544475885574),(743,314473645684387100871780540471),(748,1010197459362776192571587182654),(752,22972247214609227875139588),(771,38387232159450402621153321),(772,1121499673590669476),(774,810739200848347188),(781,68009198611783643414118428),(782,1182081069437885636505658597233264351527665705),(783,1751936540138848260),(784,1769950938648330244),(785,230282539526695494737429979142),(786,1787965337157812228),(787,572024229798330447),(788,1751958533056086060),(789,1823994134176776196),(790,3318039),(791,1842008532686258180),(792,15906611322),(795,3350793),(796,633902377437019264621860896916),(797,17614197995917986568899581996653780998),(800,3350805),(802,3252503),(803,65300434878959124280299824380154888196),(804,262470492037476332793191841836),(805,3350807),(808,722988417633657445935946457092),(809,3318049),(810,3350817),(812,3219749),(813,3252517),(814,3285285),(816,3350821),(818,69825297096763),(820,3350823),(821,1769972931565568044),(822,14757656497436332810258),(823,1783483730447679532),(824,14352044320389790793794),(825,1819512527466643500),(826,1842030525603495980),(827,32039854998555396720312336),(828,14499618272979467206722),(829,14942340130748496445506),(830,20937491029980753209759087004464939024),(834,3350847),(835,17114652870),(837,3219781),(838,3252549),(839,3318085),(841,3187015),(842,3252551),(843,3285319),(844,3318087),(845,36876001003374181490245676),(846,14647120165776485146642),(847,4058752127206357917734),(848,14610298737421724516418),(849,3837386668333064380454),(850,40545916528959928319303275651009159238),(852,36876259347866505580003372),(853,8275485589386824681509549414883394),(854,38085074455495893286748226),(855,9683608112667052998726665894964896954717491478533),(856,163426221028544491710826299398),(860,3318111),(861,73753035303672658330419332),(863,756685010740740136),(864,900800198816596040),(865,954843394345042004),(866,864771401797632064),(867,1143994578694602878),(869,963850593599782998),(874,819735405523927094),(877,123155101302916),(878,810728206269186100),(879,549493036447842323),(881,17613995152012189008475724079551266820),(882,8634116662475879710870),(884,2150098844208105591415719610859524),(889,210474592314445141816838766596),(891,47832447107091),(897,67),(898,1116993323036344440),(905,572024230267854903),(908,67075914219597),(910,166075409194554278433489542603624016920582),(912,19949194611137382822494212),(914,3837314627233714348040),(915,8560329705973257527462),(916,8560329705973257527465),(917,105565264355476),(918,1315079681783144452),(920,101552757571491347288137769),(922,1747425245675167748),(924,15033622660),(926,631419243840446821342454792354),(928,215421516141055859897210675204),(930,262473212563341868572330221634),(931,9408852905719624155286),(933,9445881521099733999809),(939,1153052362061652173),(946,37269707990831382095103903609872653905238503342084),(952,1643872141999194156),(963,88255421988844984502124548),(970,22972210321121080456060934),(973,77077654900915705845399702),(979,14610298739071461736514),(980,7305658333200229924999),(983,8486403092793753395252),(985,12080128061),(987,824251100920053800),(989,123315119551120691188899906),(991,810695767387176980),(992,633902378396380561943999946914),(993,1116972980930379896),(995,572017629976780822),(999,1035937873579024425),(1002,983112),(1008,18445188599786478742658568088633950262),(1014,123157450047542),(1019,15100084252),(1023,144294679154210597108698960016868626284550),(1029,1148524020133937302),(1031,463922444504809545),(1032,51682885672982),(1033,69825297276990),(1034,463922444504735766),(1035,58337681405923517195878537),(1036,1121500773102297238),(1037,1071984270166614182),(1038,1153061708313116883),(1039,67624126308374),(1040,34088551882774),(1041,50583374045204),(1042,10134519894),(1043,51682885673030),(1044,12950091770787864870978),(1045,14295564328),(1046,77380661348783180349800610),(1047,15033073736),(1048,15100182600),(1049,688200),(1050,123709420126280),(1051,140200014823574),(1052,140200014921878),(1053,140754602696880),(1054,12885491776),(1055,17046683720),(1056,572024229194113079),(1057,2435213424755130548228),(1058,81919253839900),(1059,1112523260997050516),(1060,1040435979809603750),(1061,589852),(1062,30240126828564),(1063,900801844728102964),(1064,1116974629257904180),(1065,262468981064678267941168398340),(1066,105007723020320),(1067,855784545856962695),(1068,106115154387079),(1069,59848580340445931772117127),(1070,1098981675453816980),(1071,1053947328648847525),(1072,98966851551284),(1073,116559037759552),(1074,127554691555464),(1075,47834460618772),(1076,9408852891972372971662),(1078,106112939622536),(1079,1148518522240155798),(1080,382843355748802580),(1081,1153027620230996128),(1082,14429905059),(1083,88515048603696),(1084,8523579452),(1085,2109623168470694459698347409195012),(1086,571992890495352870),(1087,869298093920936096),(1088,32989040255012),(1089,1044959372659728548),(1090,74357940935341590908985522),(1092,50581561843732),(1093,13540387581146570522690),(1094,274854729019115366590001463342),(1095,74357498236005667501957255),(1096,34088551882790),(1098,144296838723723621971026709771024144056324),(1099,130300315705397),(1100,3837233538248413872133),(1101,42374132388109499931057606114581168198),(1102,105007051849766),(1103,91812912316438),(1104,1121496924677243028),(1105,1098977826827305021),(1106,572008833883758630),(1107,9076667379610442629270),(1108,609140252437304072374580330644),(1109,118210453495989),(1110,100059920703542),(1111,262470492037476336092465086468),(1112,631420149206578397316054794390),(1113,8523710556),(1115,604184865207614306663943946248),(1116,1099005867595169861),(1117,69822679752751),(1118,2150098845719447346883892655210500),(1119,77380034150470326601253037),(1120,140754200477928),(1121,1099005867595505828),(1122,35738289086496),(1123,752158315597078564),(1124,2150165700526935846865768452309036),(1125,35737685065760),(1126,1148555905367113890),(1127,30240126844950),(1128,1153058409375260853),(1129,50583239548948),(1130,1153027620096827559),(1131,74357940935341591244529842),(1132,314470321470415540720478142508),(1133,32947139699609123953328172),(1134,9445881521099733065823),(1135,1098981675453816996),(1136,8634116660276118233255),(1137,1098981675453817005),(1138,67623992074260),(1139,32989040254996),(1140,35737819324436),(1141,14905446628855839596585),(1142,8633945525140149616802),(1143,6174695484),(1144,50583239688252),(1145,1098977826827509908),(1146,7248289851),(1147,108307600261140),(1148,17613609726801645310645872814238875652),(1149,9408965512754617868478),(1150,1148553160883396798),(1152,47834460635158),(1153,1044959372659425413),(1154,47833453846550),(1155,2576128490155799620174094440783916),(1156,468396903785209861),(1157,98410317651988),(1158,7248535643),(1159,30240126771220),(1160,7181320242),(1161,77379886400858108795830432),(1162,100616052572296),(1163,46732801359901),(1164,136901949841586),(1165,9002875904114224939156),(1166,99517748904069),(1167,12886450351),(1168,17047691390),(1169,9445746397715198877729),(1170,20272877106370138091793196425368715270),(1171,67075913981981),(1172,47834460299284),(1173,47834460495901),(1174,4058752127208035762198),(1175,46734747344916),(1176,4501482968534873391141),(1177,468400752277233669),(1178,1144050652847767612),(1179,1153061709118447799),(1180,1107994922022486151),(1182,468430991665971238),(1183,15089819494550180372486),(1184,4058752127206894788649),(1185,14295171158),(1186,8523726942),(1187,9445786914167584997536),(1188,74357424264358147099336872),(1189,1787996129121157170),(1190,1153027619627049120),(1191,1040435979809603759),(1192,3837386685925653004295),(1193,4021858607171692167176),(1194,69824693108765),(1195,1148524020133937318),(1196,107764153352301),(1197,1116958683990474772),(1198,1116974629257912402),(1199,9076843046387410083975),(1200,124807187701924),(1201,124806717800596),(1202,9408911461862038323366),(1203,633902378211967181993612247202),(1204,1040432131183132807),(1206,463918595878494230),(1207,4058752127208035786790),(1208,3837386668332997222408),(1209,262463237744553761983627837444),(1210,1107986125795221654),(1211,1040435979809628310),(1212,1153052360450875568),(1213,7248240693),(1214,74357940935336641697374386),(1215,12148162693),(1216,8486367012868504215616),(1217,9445602261084432236694),(1218,77077654900917355112841366),(1219,1148524020133961878),(1220,9408893446911222489250),(1221,77379886544978794094362786),(1222,105559358087232),(1223,1121500773102297223),(1224,3837386691973973729321),(1225,123707138310196),(1226,46734747541533),(1227,633902378211985180450276958374),(1228,1108016365787996358),(1229,106115154362518),(1230,8523726910),(1231,77380661402821425928437922),(1232,126450682830909),(1233,17114259637),(1234,247725470047715335),(1235,1144034165945630846),(1236,876604),(1237,876636),(1238,549493036112371767),(1239,6174548027),(1240,9408965508355497582782),(1241,69827176046639),(1242,6174711875),(1243,3837386676580274069545),(1244,30239858483222),(1245,247725470584791078),(1246,74357719601440899416244374),(1247,50581897322528),(1248,11732696752056584101934),(1249,9445881511203122577584),(1250,144295177614709018265466232381316297801732),(1251,69825297080375),(1252,69825297129531),(1253,1153061707843354814),(1255,130857387352233),(1256,69823350923296),(1257,77077544288009656045191330),(1259,1148555359436914878),(1260,968378385771700374),(1261,9076766462650871070886),(1263,1837529677708247086),(1265,292763115857453076),(1266,9408947490659057287334),(1267,19948899517284195091136516),(1268,571992890025566240),(1269,9076843046387410460847),(1270,981902380337037398),(1271,38085074311363111413989420),(1272,77078097852481246535712930),(1273,3837386668332527419400),(1274,1819515279198765102),(1276,77380661402821424921804962),(1277,1004420928631717972),(1278,123159933731020),(1279,77078245480477032680317118),(1280,1053948428160475298),(1282,134153036538019),(1283,1130537659036631188),(1284,35737349496864),(1285,9445881521099733713071),(1286,269898736994379865885369737277),(1287,463904850171019311),(1288,262470492037476332790507159556),(1289,468430992672694351),(1290,1765480330611507246),(1291,5172623582532897584992720542728230),(1292,67077457584181),(1293,213312571277356),(1294,122105418783588137889505312),(1295,8486258926477447323688),(1296,135252212596902),(1297,127556503502957),(1298,1153049061915992240),(1299,243207025671061508),(1300,3136189716049103593478),(1301,2576128491062752248309297376059445),(1302,9003056050848098713748),(1303,135805256892580),(1304,3837386689776091471910),(1305,1099005867595309229),(1306,67076048461901),(1307,136901480038575),(1308,1099008067021627556),(1309,572004986935435337),(1310,864737861994717205),(1311,104465886789671),(1312,1035925232349929606),(1313,52232909922324),(1314,245138425051357206955090681877),(1315,69825565704242),(1316,463901001544704022),(1317,69824693149725),(1318,549493036112338997),(1319,19949194611138482535448580),(1320,1153061707239112879),(1321,5704802357),(1322,74357719601440902302261449),(1323,9408884439714182586569),(1324,103366241099924),(1325,1153061709118496990),(1327,1153061707440578750),(1328,382841706011574301),(1329,99517144924307),(1330,17114341545),(1331,1153061708313141438),(1332,92918800089233),(1333,571992890830938144),(1334,1076417492459208774),(1335,69825297129527),(1336,604184865207686419244234604676),(1337,87970863448199),(1338,292766964349378577),(1339,1099005867930976420),(1340,571992890830938160),(1341,46732935602205),(1342,571992890495377430),(1343,35737685082148),(1345,12148088979),(1346,1107986124788383891),(1347,1148555359906676919),(1348,1148524020133838998),(1349,1040432131183288470),(1350,117110136520868),(1351,99517749035156),(1352,100617461989524),(1353,963883583378350231),(1354,810694665660702725),(1355,100617462030484),(1356,140203236450505),(1357,1648378493358686257),(1358,9408911461862038323398),(1359,589329584920792348176835461254),(1360,46733271146525),(1361,1148545463832068262),(1362,17614096571487847391846150224063021060),(1363,127006882062505),(1364,2150163226158346632553077234221085),(1365,71335183601388607151308932),(1366,12752183462),(1367,67076383744045),(1369,50581092057133),(1370,391858251249369095),(1373,123151006998549),(1374,9445881521099197178046),(1375,468426593351049284),(1377,887266307572621385),(1378,14905541226988472623148),(1379,12080185396),(1380,963883583378350217),(1381,7859258839086304477311),(1387,2150187984958800258232302042628102),(1388,32040297801484556246286402),(1389,463904850171043881),(1391,3837251556495415607313),(1394,1013427577728589958),(1395,954875284611965077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613628,get4 s2613628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e4349816f0739 0xdec33086890ca2 0xf3e1e583cf0782 0x154c2c5889d0b35) (w 0x19460b7894109f2 0x1d94156816d0c5d 0x17e2349c30707da 0x8cc54d84cf0a7e)) (q (w 0x189431582af045a 0x1b4c34980d70e82 0x1c0c21c802b0c8e 0x181c18383ed095e) (w 0x4440868346899f 0xb1e26c82c68223 0x79a18ec0350639 0xd418d41e7806a))) (q (q (w 0x1a4e01a86e48637 0x23b2366c0351151 0xd44a346e1806a 0x1d9601a882c8dcb) (w 0x217a3bfc0351225 0xd419647d3806a 0x201e01a898a865b 0x2612416c03512cd)) (q (w 0xd43cd485f806a 0x4e01a80128f37 0x62121c0350485 0xd400e4019806a) (w 0x21ae01a89f0803b 0x28020fcc03503f1 0xd41234887806a 0x1a601a8068848f)))) (q (q (q (w 0x8f2449c0351311 0xd40c4423d806a 0x227601a88e08313 0x163a01ac0351161) (w 0x85415348a99382 0x250427c855b0b16 0x242405f48b182de 0x22a41f648b58dee)) (q (w 0x16e43178167013a 0x542454c6850056 0x542470c63f0cba 0xb0433648ed83ea) (w 0x195c32e84d70b1e 0x124c48684d111da 0xac22889ab0116 0x1d40b4825d000e))) (q (q (w 0x21ea160c439010a 0x274234858f0766 0x1d421c82170136 0x135c2c742178056) (w 0x1b8c1bd809d0d12 0x10e40458493042e 0xac3818075010a 0x74c3c942178582)) (q (w 0x289c1a741d38efa 0x74c04282c1042e 0x85e21c80750056 0xf4160c0390f0d) (w 0x1cb412a834f88d2 0xe74234425584ba 0x196434b8255144e 0x22cc25986b30d6e))))) (q (q (q (q (w 0xf241e5837507d6 0x1d40428439042e 0x1cfa10bc02b08a2 0xece0a1874d07ae) (w 0x19c432e8405069d 0x2fc0e9863d0c7e 0xd3e38180070002 0x2b5c3a28a470d59)) (q (w 0x1c84234809d080a 0x151a26bc703144e 0x198c33386790c5a 0xc01180290a6e) (w 0x135e1a7870309ae 0x16d407185c90d99 0x1d0c3be87930ffa 0x123424f80af09ae))) (q (q (w 0x10e410b84530946 0xf3a29bc08500ea 0x35c0bd8469072a 0x1c0c03a80850872) (w 0x10cc30782468a8f 0x1b9c2e0855d0a36 0x91e1d987ad0f4a 0x179c26881f70a95)) (q (w 0x1b441e880850926 0x179e38185470c5e 0x174245886d048d 0x34c1d7872500aa) (w 0x12bc0b484690bc2 0x113c05985e7080a 0x1d42e6843908ba 0x14dc05780850e06)))) (q (q (q (w 0x17aa123c02b08a2 0x111c3428313057e 0xafe35684930b1e 0x21e445981f7120d) (w 0xfb40b382bf095a 0x151c390809d0dee 0x91c3a08469080a 0x1c0c03a80850872)) (q (w 0x26ac01584510a6e 0x954454424788a2 0x1af432c83690d2e 0xac25986b30d6e) (w 0xf2c1ba83eb1166 0x21421c82470792 0x114429b870300ea 0x9561eb87f2848f))) (q (q (w 0x18e41af821d0dc1 0x228a15fc613026a 0x17b4189c25f0b6a 0x14e429f877d1222) (w 0xdd624f86ac86d3 0x17e22a3c48d0e06 0x1c8414f89331536 0x5b436b840d0b1e)) (q (w 0x190445a867b078a 0x174c251849f0f4e 0x1c0c03a84390f76 0x151c0b6c085091a) (w 0x14dc1238453010a 0x186c12a440d8872 0x20f430683b30e2e 0x24cc484822b02ca)))))) (q (q (q (q (q (w 0x1c0c03a84a30e82 0x91c1da84af08a6 0x103420284690802 0x103621c8537010a) (w 0x1c4229bc5d71359 0x114c20685478946 0x1cb2123c439048e 0x18fc12e83c70cba)) (q (w 0x1d421c80bf0e42 0x8ac0d343c78e06 0x103614883570292 0x134213dc27b0f09) (w 0x4ac188840d05ae 0xc440b882208623 0x1c0c03a80850d5a 0x114c05c80b3015e))) (q (q (w 0x11a2188c4390946 0x18841cd81710582 0xf2c18841718cb2 0x5c435980850966) (w 0x1d438180b30172 0x289c23441718872 0x5a61e4840502d2 0x5a4123817104f5)) (q (w 0x1d405c84a308a6 0x7b20b8c439010a 0x1db443087830c26 0x5c40f6c7790ed6) (w 0x66404284ab00ea 0x174c51a808a82e3 0x114c0b884ad095e 0x1d404284390946)))) (q (q (q (w 0x9ee09a870c82e3 0x9ec0fc82bf0b35 0x1be438b870d0c26 0x1dfa0f6c1ed0e02) (w 0x1be437f81f98c32 0xafe380812b0e1a 0x1543b987af0771 0x218407180fd090a)) (q (w 0x22c15f87790ed6 0x12b425785d3146a 0x12ac03a817103da 0x13ac0578199010a) (w 0x102c4584171848e 0xf3c25941ed9282 0x1acc0f684050726 0x18bc3dd86470da6))) (q (q (w 0x1c842518453010a 0x254403a87031212 0x5c4123816f0dee 0x151c1b441718872) (w 0x2bc03a843902e2 0x10e4497870082e3 0x6aa123c17103db 0x5bc29142bf947e)) (q (w 0x1de2160c5b90d2a 0x1a438b43118fda 0x24a412386f904f6 0x1d449486fd02e2) (w 0x74408e436982e2 0x38c19082b1056a 0x66437f81d184da 0xb021cdc6fd0256))))) (q (q (q (q (w 0x1eec3d3867b02f6 0x12b438180750872 0x127c2e98085095e 0x115c1cd87110583) (w 0x1d421c88231252 0xda412381710956 0x2041e34171810a 0xfac0bd82208103)) (q (w 0x74c22984d10bde 0x2cc05c84a305da 0x1c0c03a80850872 0x5ac0d3422182e2) (w 0x17bc175866b02a2 0x1ae41f5865911d6 0x85c25986ad0d66 0x26bc3818075010a))) (q (q (w 0x10e40b884530056 0x97447080be848f 0x8b40d3425d800e 0x13c4330867511da) (w 0x11a44b6858f0782 0x243404d809d0922 0x91c1e383cb0926 0x1c0c03a8085042e)) (q (w 0x114c01589af0442 0xac0b4843902e2 0x1d4042843908a6 0x11a420286ac82d3) (w 0x1d421c8a4f042f 0x127c042848d0e06 0x3642a18642848f 0x2324202846906d3)))) (q (q (q (w 0xc499822d0466 0x123424f834f048e 0x1d4042843902d2 0x5a611081710e06) (w 0x1df448883131351 0x2bc03a843902d2 0xabc15281a682d3 0x11a432b88eb11da)) (q (w 0x2ad4202861f0c56 0x17bc35985870966 0xbb432384d10bd6 0x2cc05c84a305c2) (w 0x1c0c03a80850872 0x12ca123c16902e2 0x19bc35b83c5045e 0x27437b816703aa))) (q (q (w 0x11a4202825d0e42 0x1ab2117c7030e82 0xbac26885ef07d6 0x101404089af045e) (w 0x114c015874108d2 0x5a4381824700ea 0x206042843902e2 0x1d421c8741042d)) (q (w 0x123412381690e06 0x85e040849f010a 0xb6c2f2894b0cdd 0x49432988ea845f) (w 0x8bc34d83470bae 0x11a412ec2a3054a 0x8e40b788c9080a 0x24cc484822d0466))))))) (q (q (q (q (q (q (w 0x91c040849f042e 0x5c438180850872 0x151c4d5408182d2 0x69a040c08102d3) (w 0x2b1411c82eb1262 0x267403083090606 0x163c27884ed0f0e 0x293c04e846912da)) (q (w 0x12bc33d834f078e 0x8842e98a3509ae 0x198421c8075095a 0x1c0c04087bb0c6e) (w 0x2322030c171010a 0x184499822d0466 0x1d421c808b08a6 0x21425784ad0e06))) (q (q (w 0x5c404085d3146a 0x267419e893280c3 0x18429d81d31352 0x2040b880750872) (w 0x114c29d816c80c3 0xc1c26786070bf2 0x20425785d300c2 0x5c403a80850872)) (q (w 0x206092834880c3 0xdec0d3805d0422 0x198432a868f02a2 0x8bc2238325045a) (w 0x17942c782eb10f6 0x1740cf80808117 0x1a041bd83170776 0x19cc0ea86910ca6)))) (q (q (q (w 0x22c27d816b0cea 0x102c23488430142 0x5ec35684050802 0x20617582db0e06) (w 0x22e11682390cf9 0x1a3c092805d06f5 0x6b40a8865f0ca6 0x8442dd416d834e)) (q (w 0x22c1a2834b02da 0xd2a045c69b0bae 0x1740cf816d824a 0x1954347837b0776) (w 0x17a42a586d10d9e 0x22c27a84fb0b06 0xdec05381248117 0x19fc341868b0ca6))) (q (q (w 0x8cc1a2834b062e 0x28404581cd0396 0x100420584691086 0x1c0c0bd86ad080a) (w 0x290c22b80750102 0x115424f8929010a 0x2060b8843900c2 0x11a4116823306d1)) (q (w 0xb401386af035e 0x127c22b817b0006 0x5c40308a4308aa 0x10e4381808500ea) (w 0xb6c175861c8007 0x6bc02e81248117 0x17a411981f50696 0x163c3a2808b0a8a))))) (q (q (q (q (w 0x19a432a868d024e 0x1eec35088af0cc2 0xc04084af0ba6 0x115c381807502f6) (w 0x127c49480851486 0x5c421c806108aa 0xe03089290e22 0xbac040c3050ce5)) (q (w 0x4944758a1d0692 0x193c192805d0a6e 0x1bcc323862b0e4a 0x250403a817b1252) (w 0x101423480d50816 0x290c22b82c10d5a 0x1c0c0308455093e 0xc21c8171010a))) (q (q (w 0x8cc11c825c80eb 0x9c0d781ab045a 0x11a44a08075005a 0xb0435684050816) (w 0x127c4948a4308ae 0x5c4001843908aa 0x1c44381808500c2 0x115a001c0611252)) (q (w 0x1b841ad406184d6 0xd6c17b823c80eb 0x216194861306be 0x24fc045c2611569) (w 0x95c4a68806814f 0x25642f741278c32 0x5642da82d7052e 0x16d4516417194b2)))) (q (q (q (w 0x1b820bdc1590a5e 0x92418e419f82fa 0x13820e9c35b06c2 0x4ac03442178a9e) (w 0x1bea110c0030e36 0x8843a7822f8176 0xc21c876908aa 0x5140a08a8e8443)) (q (w 0x97655986b0848f 0x88213dc0bb04f5 0x153c27142af94ca 0x1c5a160c52f02aa) (w 0xdcc0b887830176 0x10e405782af08a6 0xd2110c8230442 0x28f43b64035866a))) (q (q (w 0x169c30242af82e2 0x171407183351072 0xe2c03681c885c3 0x29a420d811c8627) (w 0x4c407183351072 0xdcc15741318b8a 0x1d4c057843908a6 0x88641182210006)) (q (w 0x79a157c2230479 0xb4c08e4317866e 0x211a03fc0e100fe 0x10e405342d38b22) (w 0x189406b89b8814f 0xd3e18283ed0692 0x9721b4c9bf0ce5 0xb9c04580b504c2)))))) (q (q (q (q (q (w 0xda64d7836884bb 0x15242c3816309c5 0xd3c1b441638bd6 0xd2c1068346869f) (w 0x285c3bd420d86d2 0x20dc3d98165030a 0xda62e280e3066a 0x1dac1bdc2e70bdd)) (q (w 0x17bc19f881e8737 0x10e422983eb146a 0xf062c38282867f 0x114c1b980af02e1) (w 0x5c43a843c78872 0xdcc41180af0006 0x1d620b8c43908a6 0x3f424280550e4a))) (q (q (w 0xf3e001875f025a 0x1c94242806f0dd5 0x48402f813901fa 0x18cc1068123079e) (w 0x35c176861f0c56 0x11a4069809b0e82 0x173422e844f080a 0xac05782790006)) (q (w 0xf3e411843908a6 0x10431483050559 0x103605f87210c7a 0x13c420dc675088d) (w 0xfb437b858f060a 0x1d04234840d013a 0x124c268849105da 0x5c41e7809d8d5a)))) (q (q (q (w 0x9e43818221135e 0x208c21c84530056 0x1ad435c834e82e3 0xbb43a084b3067e) (w 0xf2c1e4802b0bde 0xcfe21c845307d6 0x9e438183c70ea2 0x208c110800302e2)) (q (w 0xd3e2908a7682e3 0x138c27a85210f21 0x52435684050816 0x13442c385830506) (w 0xe6c17385490bd6 0x1c0c00187510ed6 0x8840b8845306e6 0x97422a43c78872))) (q (q (w 0x1c944c9425d8872 0x18cc106812300be 0x35c176861f0c56 0x1014234809b0e82) (w 0x1de404e80030872 0x1c0c00183c704ba 0x10e422a84530056 0x17e1108171135e)) (q (w 0xfac1cd837b067d 0x114c22a870300be 0x17e21c822102e2 0xa0c35881eb0689) (w 0x5c62788178813b 0x24740ae87b70f35 0xc38d87691522 0x17c1368823015e))))) (q (q (q (q (w 0x17c41180af152e 0xcfe1e085ea841b 0x1d8428f83bb0eb1 0x11a427a84e30072) (w 0x1014200840b0292 0x161c2c186ad0506 0xfac2f584d10c76 0x1d3c1bd82e70a92)) (q (w 0x8341b989b5053a 0x17c411843908a6 0x1e0a1cdc0030442 0x88410684ab06d2) (w 0x8d2106c05f0736 0x11a432f80390d1e 0xa0c2028401029e 0x18ec2c386ad1566))) (q (q (w 0xb9c1f585eb09a2 0x26d4015820d06f6 0xc21c882308a6 0x17e02f829d0442) (w 0x5ea106c39508d1 0x50414b417b86e6 0xcdc1144221828a 0x8d605d86fe8453)) (q (w 0x35c10643378ed6 0xda6096870c841b 0xdd21cdc15911bd 0xdd6381805f091a) (w 0x1fdc07e80550e49 0x7242b984e2878f 0x564307852f09a6 0x219c00f837300ce)))) (q (q (q (w 0xf1c05780c50196 0x240406986fb0e1a 0xda424b84ab0006 0x128c02f8375080a) (w 0x183c269437580be 0x5641a743c7883a 0xf261b9834f8b6a 0xdd402f84a30df9)) (q (w 0xe3455387ae86eb 0x10360738856879f 0x1076120824d03cd 0x17c249c4a30e19) (w 0x1af449f8456899f 0x123435684b307d2 0x135e32b814e8967 0x1bfc380861305c1))) (q (q (w 0x148e09a870089eb 0x13d626784ab09e9 0xef41da803b0965 0x2bc48544b3957e) (w 0xb9c07181311072 0x1bec37f812d0956 0x133c1ba84f50006 0x135a098c05f0946)) (q (w 0x188c426861f05e2 0x1004259845106f2 0x127c24687030d5a 0x11a406a84850e0e) (w 0x123400186ad080a 0x1c0c24f84390116 0x133c02f83750262 0x5c60b8858e8967)))))))) (q (q (q (q (q (q (q (w 0x42417780a313cd 0x21341428457005a 0x98438184b30176 0x10e41ba81310116) (w 0xe6a051c05f0006 0xcac0f341098b6a 0x2a9c40141318662 0x17c25187168657)) (q (w 0x34c408405f8146 0xcc654b87788147 0x12f4194822900e9 0x204409a861301a6) (w 0x1c6c3af87530e9e 0x91c04240758006 0x113c41180af0272 0x8a609585cd08ba))) (q (q (w 0x114c23283c91301 0x8a441e83758872 0x1be2114c81101a6 0x124c09a80850946) (w 0x17c03a8229131a 0x119416c8772810b 0x1c0c21c84850bd6 0x1bf40e982d70946)) (q (w 0x1db438f87790c26 0x17c03a808510c2 0x50c437872280eb 0xfac2f04085828a) (w 0xbb408285ef1552 0x114c04d819b0172 0x119401f870308aa 0x1c3a082c8110872)))) (q (q (q (w 0x9b454587070726 0xc37d84850dfe 0xf1a0cdc4a301a6 0x1543fb83bd097a) (w 0x125c22880d301fa 0x1ffc38341d38946 0x10e424281d308ae 0x127c251803f0e06)) (q (w 0x74e0cd80d50932 0x2bc22b87ff1095 0xfc381843903a6 0xda406a8499093e) (w 0x119438684a30336 0x41425188110872 0x41608284a30dfa 0x66e26084c713f9))) (q (q (w 0x10e41c7825b00c1 0x41403a40618936 0x24ac386407580be 0x119401689c4820b) (w 0x2134142845508ae 0xb412d86f283a7 0xa14145845704ca 0x5b2114c4d10872)) (q (w 0x18c0f981eb0112 0xffc204838f0d62 0x98412e82830f4e 0x189431a864f1452) (w 0x8a404d80bd0c42 0x18e21c899505ce 0x1c3a044c10500e9 0x11941c68393154e))))) (q (q (q (q (w 0x1bfc37d84850e0e 0x2ec02f80030872 0x163a0b6c08900ea 0x114c12d8a450baa) (w 0x1c1c0f9c38f0f4e 0x22c3128465090a 0x17c21c816d04c2 0x2ec05e80b50e06)) (q (w 0xd7a0b6c08900ea 0x1c0430983230492 0x1bec0518085006a 0x24a400185230dfe) (w 0xd60b6808900be 0x10e401a826103a5 0x5b4381807500be 0x1c0c0018062806b))) (q (q (w 0x10e4031c465007e 0x1d401a805f1022 0x1d618c81e6806b 0x1b40338a830d8d) (w 0x1c5a044c86d010b 0x34c04480af1252 0x1da402f87831022 0x22601a87ad0006)) (q (w 0x1da41c683930655 0x10e43cc84650006 0x2f431281f282db 0x35404582610f8a) (w 0x20fc21c816d08ca 0xd402f80891022 0x115424c825a8113 0x354232808908ae)))) (q (q (q (w 0x20fc3e2843902da 0x22601a805f1022 0x3f20b6c26d1515 0x1fec069812d010a) (w 0xd43b4805f1022 0x20fa042c0af0006 0xd3c40141d3806a 0x11941b981d30726)) (q (w 0x1da402f843908ae 0x2160428003006a 0x2143c180631021 0x10e402f80350112) (w 0xc242875e806b 0x18e49486fa80bf 0xfb4042c21102f1 0x2e437d40898dee))) (q (q (w 0x8344b680890c5e 0x4d425581d10ea2 0xd43dd86690872 0xee20e9c0030eaa) (w 0x3f4317805506f2 0x74c06984630136 0x83405787550f76 0x12ac01a81d10ea2)) (q (w 0x74e21c8003026a 0x12640f9c7450b1d 0x1d442e782a10453 0x34c1c9876112ee) (w 0x17ec408846505fe 0x1d7c2e981d3146a 0xc21c87590eaa 0x25b404441d3806a)))))) (q (q (q (q (q (w 0x1d44106862f01aa 0x19ec1e881d10cce 0x1d5425584ad0256 0xe4c294876084bb) (w 0x35403086fa85b3 0x34c01f82d90ea2 0xde412e881108ca 0x74c22b845507d2)) (q (w 0x1d3c02f87591476 0xc21c87550ea6 0xc340b8405f806a 0x18615482ab0be6) (w 0xb0c2c784ed0649 0x2b5a0b8c5d30bee 0x74e12d858f09da 0x17dc20383630fc1))) (q (q (w 0x74a12ec43908ca 0x5c412e80d50542 0xd8c01f84070cf6 0x126422b84650bee) (w 0xae44118811093e 0x74e01a84390ba6 0xb5c4aa81270e19 0x49e01a812b14b2)) (q (w 0x50414883c30df1 0x1aaa093c035024e 0x49a12ec26b0c5e 0x7cc234426b815e) (w 0xde431780d504d2 0x216422b86ff1096 0x127c00f87bb006e 0x49c41180c50196)))) (q (q (q (w 0x1c0c21c85d31252 0x49e1358035095a 0x88c299823d0391 0x49c02f426b82b2) (w 0xa860338a72824f 0x296416b89550e01 0x2bc0f642c3806a 0x2cc12e41ed8586)) (q (w 0x49c0f6425d8172 0x614072412780be 0x2ab41ab80fd02fa 0x7ca072c32101c6) (w 0x1b74010862f04d2 0x1c0c06980dd08d2 0x3943b5820d0542 0x2a5422b41ed8872))) (q (q (w 0x1b7404c862506f2 0x8340f680fd00da 0x1c0c21c80e50ed6 0x255437e41ed8542) (w 0x28d435081ed05ae 0x12b438185d30f76 0x12143b9876d095e 0xd4430805f0ef2)) (q (w 0x2bc3df41ed824e 0x1d2093c12703da 0x6ec1ab4075863e 0xe4c44641bb8522) (w 0x255443c884b0932 0x101c10a81bb05ae 0x28d407e8465128a 0xae440882ff01a6))))) (q (q (q (q (w 0x1c0c01a84390ba6 0x6ee02f81270256 0x7b60bf8067037d 0x6ec0e9c0af03a5) (w 0x8544fa41bb824e 0x28ec4a2867b0726 0xdd451a849908ca 0x1c0c21c85d30572)) (q (w 0x49c3d184850f3a 0x6ee0dd805f006a 0x117422780a30271 0x6f428440a38b9a) (w 0xbfc2a98357102e 0x22320dec2b9128a 0x21e451a82150932 0x1c0c2e982b9128a))) (q (q (w 0x11941c980351476 0x6f416b81270872 0x3f4232838d0f5e 0x1db421c881101a6) (w 0x218405184850ee6 0x6ec01a805f024e 0x18ba02fc12703a6 0x1d4435f80890042)) (q (w 0x1d5407080e301ba 0x16d436640a38cd2 0xe5405182d30e36 0x12143ac896d08d2) (w 0x1d7c3aa87bb0872 0x5e2051c003006a 0xc1c3e382ad0426 0x25b41ca80a30ea2)))) (q (q (q (w 0x12143ac843908d2 0x1d543dd86690ebe 0x1892051c0350006 0x97c3a88ab501aa) (w 0xde42da82950d9a 0x118c07e80550772 0x10e416980a301a6 0x12143ac812d0e36)) (q (w 0x174c51a86a10ebe 0x1d5401a84ad095e 0x255437d40a38006 0xc01a80a305ae) (w 0x28c05780628147 0x19a44ef40638006 0x84c02080a382f2 0x11a43e382ad09e6))) (q (q (w 0x8c1dc40418872 0x2a9206ec37908ae 0x18c02f412786f2 0x25dc50f875880c7) (w 0x1d4415c82ff090a 0x13cc10980a282f3 0xc1c2fe88a5080e 0x10e4232803f0006)) (q (w 0x5e4051c0351022 0x204423280d30ebe 0x17c001843900c6 0xc0204063806a) (w 0x10601a8307095e 0x22ba0bcc5571191 0x152c45941bb86c6 0x19ec36784510922))))))) (q (q (q (q (q (q (w 0x1e220dec5d3146a 0x7ce3c781d3890a 0x38c0b642c3952e 0xb0c4b686ff0e1e) (w 0x36400080be8587 0x114c25182c30136 0x12b40318439037a 0x1eec3258641095e)) (q (w 0x601a805f0e06 0x121407e806d0d81 0x5ec22b40bf8272 0x603184390002) (w 0xe5423480390771 0x17e40f481788073 0x5b417f81310e1e 0x1be400f80e3081a))) (q (q (w 0x1c0c2e989290dfe 0x208c21c845707d2 0x314065801f806a 0x12bc02f8001015e) (w 0x1d02000c063006a 0x49c06e845704ba 0xd418383ed0872 0x2fa0b6c0d700be)) (q (w 0xb5c1a381210542 0x11742278a8314b2 0xc1c03180d30b9a 0x17c020846302da) (w 0x12b425787030002 0x128c42540bf806a 0x5ee057882302f3 0x104231816d017e)))) (q (q (q (w 0x12b425787030002 0x1c72000c03500be 0x36418486450f4e 0xd944e485d30572) (w 0x204421c8465007e 0x28ec408809b006a 0x17c00080350872 0x10e42e98228817f)) (q (w 0x2a5c36a40d986ca 0x8a607e82a100da 0x8a2150c3310f1d 0x34c4218099025a) (w 0xde401f83650542 0x10e423280bf08ae 0x26603180011022 0x32c0628a3b003d))) (q (q (w 0x26401a8439015e 0x74a00fc06300be 0x7c03182a1152e 0x4051801f02f6) (w 0x97437e400180be 0x12bc256876f0072 0x10e401a84570002 0x7e00087791326)) (q (w 0x12b43b781bd00bd 0x7c0008035095e 0xf3a00fc0010f7e 0x43b5874f075e) (w 0xc00f843908ca 0x264a00fc001158e 0x1043bc846302da 0x7c05184ad095e))))) (q (q (q (q (w 0xd402f80010ede 0xef402a89148003 0x2ec31d836907ca 0x10e401c8457015e) (w 0x7e01a84ad0002 0x421c823508ad 0x149c394401f803e 0x114a01cca8b0b52)) (q (w 0x1fda00fc439003e 0x17e22b80418176 0x18e00f80010872 0x2bc05d836901f9) (w 0x1cc07184570133 0x421c80630f9a 0x2a6c1a24063803e 0x18c0f940a38bf2))) (q (q (w 0x8bc22b401f803e 0x40018439003e 0x17a40fa814e803f 0x21ca031c2e70516) (w 0x18c38083210c32 0xd400185d30946 0xde409684510002 0x12b41f483d10cc2)) (q (w 0x7c1b18035095e 0x26cc1a2406382f2 0x3940ba879c817f 0xb7c057858f146a) (w 0xb5c13e82e705e2 0x10e42e988791046 0x12141b18001006a 0x12bc00f8063025a)))) (q (q (q (w 0x1c3200fc035095a 0x4140004063932a 0xda409c401f803e 0x96c13280d881cb) (w 0x265437f40d986c6 0x7e00f84390002 0xa2c0fa802d029d 0x1bea09cc2e70bd2)) (q (w 0x7c0008439132a 0x8bc22a401f8006 0x2f431287a682db 0x5d622b8453016a) (w 0x19fc0b88139061d 0x1e9c33c867b0cb6 0x174c51a84510932 0x25142038175042a))) (q (q (w 0x10e45298465007e 0x2d405e89728273 0x21e422a8aaf0cca 0x251401f82150272) (w 0xae4529881108ca 0xd400184390ba6 0x36200fc01f0002 0x174c51a81750932)) (q (w 0x36601a84391476 0x184154866908d9 0x98421c84630726 0x5c61f283b48273) (w 0x354317812707a2 0xc09c846901ba 0x7c38184390116 0xd425784ad0002)))))) (q (q (q (q (q (w 0x163c278839c81bb 0xaa433385f30d32 0x12bc23180610556 0x4e6381817480c3) (w 0x1c0c09c8a2b0c45 0x3740308469095e 0xc01a82610116 0x4e600f84390002)) (q (w 0xa1c1f4802d1421 0x354020817588ae 0x12bc06e806108d2 0x22c1308003095a) (w 0x401a87030872 0x3644134041803e 0x1c0c00084390116 0xc342ec40d9803e))) (q (q (w 0x7c431786250cde 0xa1c0bcc665005a 0x17c22883e90c46 0x209c40880d501b2) (w 0x10e404582610082 0x7c00080350e06 0x1cc04c81748083 0x18423480d301aa)) (q (w 0x12b425780dd0f9a 0x10e404582610006 0x7c00080350e06 0xfa40bc405f8082) (w 0x98422b8287050a 0x2ec07240d98e06 0x34c06a80d9015e 0x10402f88271022)))) (q (q (q (w 0x22c2e6845d089e 0x7c00080350872 0x17e3fb80e48083 0x49c030846901a6) (w 0x117422784ad095e 0xd413080030b9a 0x22c05d80af08a6 0x10422a80b50e06)) (q (w 0x186000801f0872 0x34c057844f00bd 0x18441388110276 0x10422984550176) (w 0x22c13085cd08ba 0x401a87030872 0x29c3dd4041803e 0x1c0c21c813908aa))) (q (q (w 0x17e00f8001006a 0x10e4045822f01b1 0x17c40880d5104e 0xc00f8001006a) (w 0xc020816d0082 0x60b480010872 0x50438f88a10e91 0x7e07186cc8007)) (q (w 0xee201ac0d10a15 0x121c3bc40419172 0x186497870c80bf 0x71a053c43912b5) (w 0x158428340d19592 0x3761f383b481b3 0x73a072c1cf09c1 0x4e627284e10066))))) (q (q (q (q (w 0x4bc403820106c1 0x5a610985f88277 0x138a0b6c9f91059 0x4e20bac54d06fe) (w 0x3420bcca5912c2 0x9cc40d8417083a 0xe60c28a8b0072 0x2fa068c4af14dd)) (q (w 0x239450c40bf8612 0x154c284417b85ce 0x73e4958714837b 0xdb20e9c02d10e1) (w 0x15404c41f39272 0x84e10c81968133 0x8a624f84990c91 0xb82117c7710a95))) (q (q (w 0x121c0314235897a 0xe340de40638872 0x92c11f81e6837b 0x2061808080847f) (w 0x13a2125c2e50e19 0x35c1a9425b829a 0x266069809884bb 0x49a143c22b035d)) (q (w 0x235423e412786c6 0x58427242a18566 0x1cc43242c38706 0x2bc47b42d38e5e) (w 0xb4e169871a85b3 0x5e2170ca4d0ef9 0x157c4d3417982b2 0x17244de42e58aba)))) (q (q (q (w 0xc3e2af8a548613 0xc5a18cc131147d 0x27ac0f34317865e 0xcbe28d8a388657) (w 0xa12198c1310d25 0x9cc48c435384ca 0xa0a1b4c13103ce 0x1640d643758296)) (q (w 0xe6e25f844886f3 0x5d21cec26d12fd 0x184c3a541758a5a 0xb0e2da82c28787) (w 0xc3a1e3c5c913d5 0xd9c429430f8a4a 0xf3e38187208793 0x1e521f2c51512e1))) (q (q (w 0x50409d43eb86ca 0x88611086cc8277 0x1fa1b2c36515ad 0x16d40bc4015802a) (w 0x5ce0b986a280ff 0xe2003c0070111 0xf2437140398a4e 0x5e601d83ea8113)) (q (w 0x521e4c2f31541 0x4ac0e8401587b2 0xe420b8a9283a3 0x1b6a01cc9cf154e) (w 0x14543f943eb873a 0xfc41c544098ebe 0x16a415a43bf877e 0x15744b2441d8b3a))))))))) (q (q (q (q (q (q (q (q (w 0x11260a181470e9a 0x118e0a28143056d 0x27a2236c25f0575 0x118c198447d845a) (w 0x1f408e43318b92 0x126e10d81e680fb 0x4de0c285c9026d 0x12ce1b8836d0e51)) (q (w 0xb7616e82ef0ce5 0xdaa177c2630509 0xe141f08019003a 0x52c00243e18712) (w 0x302267c70304c2 0x306381861f0c7a 0x2242233c44108cd 0x1b6a274c30d02ce))) (q (q (w 0x19d2063c0c7019a 0xfb4233848f0422 0x96c22080d50dee 0x213447381f104c2) (w 0x7c606b89a4819b 0x277a066c261019a 0x1d4349448f8cea 0x2c405b862a89db)) (q (w 0x95c1ac42dd85ba 0x167c2d582b289e3 0x13d60a9829289e7 0x158a291c4b514b5) (w 0x17437845298652 0xbd611582f48a67 0x19ca2a1c1ff0659 0xb3c08a45458616)))) (q (q (q (w 0xb3e071899a822b 0x1c7a2a3c18f1091 0x25bc3e64561940a 0x7e067801e8ac7) (w 0x15ce087810d0515 0xba617482330695 0x15662fb82150ab1 0x239a2dcc5851026)) (q (w 0xdf2087c10f021a 0xed61dd83b5004e 0x1f5a0a7c029029d 0x1c3a2ddc8030a26) (w 0x144c3b945cf8a26 0x94c09845d78ef6 0x4bc3a94253823a 0xc5618a896c8bb3))) (q (q (w 0xa9649682a509f5 0x79a04dc09b0181 0x177c1e38505117e 0x224c55e85a30bba) (w 0x178619186110aba 0x17963f584750fe9 0x3c629e853b01e1 0x69a2f3c55f1331)) (q (w 0x59c47c45ed804a 0x1e9c24e80c08be7 0x17f638186250d42 0x141c28280510321) (w 0x201c17b88868c1b 0x108230dc94d0dca 0x21d439b461d896a 0x159c1d28a9c8c47))))) (q (q (q (q (w 0x25140de84648acf 0x18b61198a08837b 0x18ce343805107ad 0x1e821bac2f106e9) (w 0x211414a46358002 0x18de13c82d705da 0x79c46682cd09f9 0xccc1af835b03f6)) (q (w 0x9cc44342cd8646 0x13f6128835e8667 0x11aa31cc4870fb5 0x203a31dc92d11ba) (w 0x138a31ec43f095a 0xa140a48587112e 0x15aa320c2e70516 0x6fa2b5c3d307e2))) (q (q (w 0x51c28542af855e 0x14ac46046478286 0x1224241838a8c97 0x139427083f90022) (w 0x51c2d781410a56 0x298437c45af8e92 0x1b5418384488c9f 0x51400d82ff13b6)) (q (w 0x50c2e380170022 0x154c4ce84488ca7 0x50c0a385c70a0e 0xd2329c73f0ca6) (w 0xd60a38143002e 0xf6420c81030235 0x1cec0968a9f0a12 0x267415c85530956)))) (q (q (q (w 0x5c0f181470286 0x1b5419c83070036 0xd42e085c90e9a 0x1b140f181dd0ca6) (w 0x6c00b80110e7e 0x46e1f481708207 0x40e081851b0e7d 0x12c20b8c3ef094d)) (q (w 0x121439d41dd9052 0x120436141038206 0x4400d85110002 0x5044414339802e) (w 0xb4a1f4c339028e 0x1ccc00082d38a2a 0xce41d7810307d2 0xfa623f873a8673))) (q (q (w 0x5c28980010d86 0xce436080110036 0x4400d85af0206 0x5145464103802e) (w 0x11c436141458282 0x1b2c00b801b0022 0xce600b80110036 0x15840f181d905f5)) (q (w 0x144428982d283c7 0x1c7c2da81e285a7 0x7762aa81dc83c7 0x98405a80bd03b5) (w 0x984327833883b7 0x40c0f186230daa 0x5c008801b0d8a 0x78e05a81e48207)))))) (q (q (q (q (q (w 0x6c36584750e75 0x7820f2c011002e 0x20f0c1470282 0xfa439985af05a6) (w 0x185c32541e583ca 0xce623a86ca85a7 0x51e0a381411185 0x25a1f4c82508dd)) (q (w 0x25e1c583fb07e2 0x106625188ef125d 0x11741b7836d07d1 0x4b400a43e98956) (w 0x1344ab40158976 0x1b2a258c26d130e 0x1b2a25dc0c50196 0x1b2a2b0c0df01ce))) (q (q (w 0x1b2a2d7c06b00ca 0xa22311c06700da 0xe942f3428991a6 0x193e2a684de8bcf) (w 0x79a329c2e71101 0xd2a32dc8a704e6 0x1c9a32ec1f703de 0x1004232465f89b2)) (q (w 0x11fc3fd43ff87fe 0xf8c1be46618fca 0x19961768a7487c7 0xdcc32046678472) (w 0x190600088670a22 0x29aa334c2570381 0x183c4e1466d85da 0x19fe2a98a668cfb)))) (q (q (q (w 0xd62340c4750eed 0x16f416946838666 0x16f602f878085a7 0x16f40008519158d) (w 0x14b42148a248b7b 0x69c0a481748853 0x179a214c4290456 0x153416345e78b8e)) (q (w 0x1a1c31983aa8d0b 0x10f42f982aa8d17 0x288c2f746938b1a 0x1a5e34683b48d2b) (w 0x179a0ddc02b0375 0x15642fd45e78a36 0x1a662e1886a8ab3 0x172c13a80ef056d))) (q (q (w 0xeec1f183b881df 0x1a6e30889ca87c7 0xc601883fb0715 0x171430585a70565) (w 0xb2c0fd849a87f7 0xeac20a89fe83f7 0x17241d1888e882b 0x138410288de8937)) (q (w 0x147c2da84d902ba 0x112e22588848d47 0x13640ae86a30d75 0x89c15d46a38b6a) (w 0x1aae2e4818b027a 0x25da357c2cb10b9 0x16d405486af0156 0x217405289768153))))) (q (q (q (q (w 0x2a42d682d105aa 0x16d413684d90b92 0x1e7c17687088153 0xa6406486a28157) (w 0x79c0ae84e1040a 0x16d413684d90316 0x3e054801b001e 0x3c13680a5056d)) (q (w 0x81414c400f8b92 0x2962da815d09c2 0x2940f380ed0d55 0x136400d80a9001e) (w 0x4e448e400f84da 0x2a62da81610586 0xa640f3844d12f9 0xeac09c854f07b2))) (q (q (w 0x340b082c309c2 0x5c36d40c98b6a 0x1344b440ed8022 0x2a40f986db0a16) (w 0x3b413684d90b92 0x14643eb40a9801e 0x3241b640ed8ed2 0x141409e8143031e)) (q (w 0x9b426c85c90a0e 0x126c1b540c9801e 0x29427280330272 0x16d413684d902ba) (w 0x24e43934033801e 0x9b426c85c9031e 0x146424286c0814b 0x234405487c30002)))) (q (q (q (w 0x1afc1b584df0ada 0x29425986c30d96 0x32400785b509b2 0xd4448040a5873a) (w 0x1ccc323838d133a 0x2940a183b30e6e 0x172427580c90aa6 0x78401a40a584da)) (q (w 0x2a62da8a32806b 0x11141f0864f0031 0x13c15d82d50b5a 0x16d413685010756) (w 0x13641e380a903ce 0x157c2e480a5006a 0x1394481836a809f 0x113c26d86608193))) (q (q (w 0x3240b0836f0aba 0x3c027850b031e 0xd426c85b504da 0x322027c5c9014a) (w 0x14140c7836d02c2 0x3c2da84d90a0e 0xd62e480a5006a 0x126c161847b0db5)) (q (w 0x13640528035009e 0x13e2388035801e 0x2962e483a7111d 0xdac1c3855f0025) (w 0x17441f485f68193 0xf541b785ad05ca 0x235c06484e502c2 0x62c2a9803303ce))))))) (q (q (q (q (q (q (w 0x172428585050c8e 0x13c00785b504da 0x32626c8035014a 0xe1c00988d70655) (w 0xcc1b6816109ca 0x3c2da826d0b92 0xe9426c80a5009e 0x29c2007c0350192)) (q (w 0x3c0088141028e 0xd402780c90742 0x238a007c5b509b2 0xce2da80750dc2) (w 0x1bc2007c51b001d 0x245c38540358f52 0x2232027c7d90eee 0x17e4107840b091a))) (q (q (w 0xfbc4d483450bf6 0xb9c43c85d31432 0x4f613987d28193 0x21f200fc5b7003d) (w 0x4e439541438b0e 0x149c26c85b502b2 0x28c1f7888a828f 0x12342e988790bd2)) (q (w 0xae420585d30bd6 0x163410640a3933a 0xa6628983b283c3 0x21615480850555) (w 0x17442c18a6d0c15 0x2a6c45d81b48577 0x22cc1bb80dc836b 0x2364339811b0c56)))) (q (q (q (w 0x7bc2f440dd8aae 0x14da161c2eb068a 0x374230826709de 0xae41f68315095a) (w 0x47c1c987030a76 0x203c21f80dc85a3 0xb4418585f508ce 0x1c0c29d8393023e)) (q (w 0x22cc1f3800881bb 0x184429440098236 0x66e25e819a85a3 0x13d2172c0eb0ac1) (w 0x177430e431585f2 0xce18f80328657 0x123a1a8c5c50bc1 0x14544a0436b8a76))) (q (q (w 0xdde30c861a86df 0x76a1c3c3f90ad5 0xd9c34941db8e06 0x1e3453c87a086cf) (w 0x10bc33e43a18fe2 0x1e2428987908757 0x9ae039826a8767 0x14fc29e82e10f25)) (q (w 0x11440b1837a85c3 0x19a20b1c2e706e6 0x2a40ac8223113a 0x11b42c7437b89b2) (w 0x267448082ff01a6 0x6ea1e3c4390ba6 0x6ee22984551356 0x12521eac37f0d09))))) (q (q (q (q (w 0x126426881b1141a 0x1a1a0d8c4390796 0x7400c801306da 0x86430643cb934e) (w 0x148a1ecc57b0a0e 0x1c5a1f3c60f0bba 0x138a1f4c7830792 0xb660ac8a9705b2)) (q (w 0xb6416b85490105 0xcb44cf42d98212 0x40c19643f98b8a 0x28d40dd44458652) (w 0x1186449867c889b 0x168c46682190a0d 0x10ac1e544678b82 0x15741f381ff0846))) (q (q (w 0x76430785f10a22 0x1604215831283b3 0x9342a782c102aa 0x183c28881d90b4a) (w 0xa6614c872e83b3 0xa64160c4bd07f1 0x12140ec860f0be2 0x1d92189c44f0002)) (q (w 0xf2e30785f10532 0x17c414c83170b35 0x113c0ec84bd0c1e 0x1c1a1fcc001090a) (w 0xa6418b446d8b9e 0x121422781d90be2 0x2ec236447b8002 0x5240ac85d7109a)))) (q (q (q (w 0xf2c18983b30b4a 0x121425e844f03b2 0x340e1448f8002 0x13841c5802f0ade) (w 0x16442ce848f145e 0xa64288847b133e 0x1694189860f0be2 0x113c0ec84bd0796)) (q (w 0xfe42b284850002 0x10ac09684d2805f 0x70e25e802f0c1e 0x5642eb80bb1099) (w 0xfdc23684e30292 0xecc017854d0386 0xc4c25e83cb0b4a 0x4288844f03b2))) (q (q (w 0x2b642c7402f890a 0x56407240bb9222 0x39626c85b5069e 0x17241c68553078d) (w 0x219a0e1caa7139e 0x1e241e88127127e 0xf7c25681c305c2 0x144421c81bd146a)) (q (w 0x9942c585870002 0x3940c3803714a6 0x113c0008511001a 0x117401c879883b3) (w 0xe622e80388533 0x6f4189c4ad0cf5 0x28d42c783251476 0x1c0c3c487930ba6)))))) (q (q (q (q (q (w 0x10e414c81d90072 0x5c27580010a22 0xf7c1894039830e 0xb842c78325037a) (w 0x144421c85d3146a 0x61c38184eb0002 0x4288800d01ca 0xe414e8261089e)) (q (w 0x1c5a01cc485005e 0xe601780391256 0x18bc0938a9510cd 0xc940e1876b04d2) (w 0x12b433d80bb07a2 0x174c51a81bd1476 0x1df43c187730ede 0x113c0c380e50072))) (q (q (w 0xbc00085110872 0xdc00684eb090a 0xd24090804a8073 0xdac0da85090412) (w 0x1c4c16185530a76 0x174c14e84eb060e 0x1d4c28c879c8097 0x2ec133804a8387)) (q (w 0xf7c51a84ab095a 0x144421c85d3037a 0x70c38184eb0002 0x4bc1bb404b8002) (w 0xdda0ecc0170b7a 0xcec0ec874f0bb2 0x12b405d82610096 0x13ac0178511037a)))) (q (q (q (w 0xf7c2e98a35002e 0x121401c87030872 0x2bc436404b8002 0x6d41a68348837b) (w 0x21f4255853b04ce 0xc1c53787130586 0x1240c681bd0386 0x12c0b28045009a)) (q (w 0xf7c2e984eb005e 0x121401c829d0872 0x1d8c093404b8002 0xa8c0d241b58eb2) (w 0x2404016802711d6 0xd9404481c30cf6 0x6d428c81d90fa2 0x2ec130826704d2))) (q (q (w 0x12c43384550932 0x28d401b84eb0e06 0x121401c83df0ba6 0x1dca013c4390002) (w 0x1d3a025c789001e 0x12c28c8751001e 0x1e2419085468097 0x9940e181b50a32)) (q (w 0x126405d825f0c82 0x13ac433845506c6 0xf7c2e98a35006e 0x226000804b0872) (w 0x12b413e89a907a1 0x1b6422385590b1e 0x12c0448a53127e 0x174c51a83df004e))))) (q (q (q (q (w 0xe401b84eb0872 0xe40768001090a 0x9e01784850002 0x1b444598aaf0a95) (w 0x2f405a893f0bfa 0x7dc50d40398ba6 0x2cc45985eb0c3e 0x2262e984a30172)) (q (w 0x240405d80a1024d 0x219c22a83b10932 0x2e60008a350872 0x3f403680e5066d) (w 0x1bfa072c44f015e 0x4dc09680e51252 0x1214000851108ba 0x240406984d9004e))) (q (q (w 0x12c49386fa81cb 0x146424285d301ca 0x4dc3cc40e58002 0xe5410680e50ed2) (w 0x144421c845d0a32 0x9c01784850002 0x128c38340e589b2 0x174c1ef8a350376)) (q (w 0x394076c7d70362 0x396242802f0872 0x6d63b181370f25 0x174c43383630171) (w 0xfa205cc43907be 0x2641db41bd86f6 0x198c1c783ff010a 0x114c31286210f4e)))) (q (q (q (w 0x19040b180bd016a 0x113c0a3878304c2 0x202427585110872 0x1eb400085190ed2) (w 0x1da409b8799037a 0x39426c80270a22 0x1174242802f0e06 0x1bf2042c0010a32)) (q (w 0xb8405c80890072 0x13ac22781470133 0x28d421c83df0e06 0x1bea0dec29d0ba6) (w 0x6f43b180b90112 0x428c870309d6 0x1daa0dec5d3146a 0xe40258137028e))) (q (q (w 0x11740de81b50172 0x13642758511089e 0xf7c00085190e06 0x51e2e98a350872) (w 0x12c09b837b0ed5 0x11740da80b90072 0x1c0c26c84eb0a22 0x10e41ef80010a32)) (q (w 0x12e0a385d3146a 0x13ac288837b0131 0x28d421c83df0e06 0x12c14e81470ba6) (w 0x121401380e50002 0xddc3a7404b810a 0x1c6c3b180b90072 0x28d40a3812b0096)))))))) (q (q (q (q (q (q (w 0x146404285d307be 0x39401384eb0872 0x3b400084850e06 0x9e242802f0872) (w 0x83405c80890e1d 0x1ff42e98a350f7a 0x144c01385bb0872 0xe6242802f0002)) (q (w 0xb642eb83c90e1d 0x14442d280390766 0xbc24285bb0872 0xe601380010a26) (w 0x6c40dd84a308d9 0x174c51a83df0072 0x121401780270b76 0x2202013c0010872))) (q (q (w 0xbe178808303ea 0xe63ee85150eb5 0x12e2ea848d0bd5 0x1eac3cf80270f41) (w 0x2264dd81a6810b 0x26628f838309c9 0xf6205cc0cb0521 0x14140b08159077e)) (q (w 0xb1c19784d90b8e 0xf6a072c5b50a36 0x43443c40ed880a 0x10044a2410b8216) (w 0x85427d41378806 0x231c15941478422 0x50e0a185f8836b 0x6ee25684af024d)))) (q (q (q (w 0x564111823d0381 0x70e20a873c837b 0x95c30883290af1 0x7de30b851c83b3) (w 0x8362ee84c10c09 0x9f644082dd1099 0x5da14cc51b0c19 0x164c50341778456)) (q (w 0x10ec21e81268547 0xaa2159c45908aa 0x16cc19742c7920a 0xb76309832a85b3) (w 0x2a1a170c5c51135 0xc143144313919a 0xc2c13382c8864b 0x184443942c98bb6))) (q (q (w 0xff219bc3290657 0x11fc3bc4207840e 0x1dd40138680869b 0x1de402f8781069a) (w 0x4d439b837680bf 0x2260b38088869b 0xa62034c06900bd 0x59e2e0855d09b2)) (q (w 0xa661af83331291 0x1182199c6e100bd 0x17a1a7c42f0a4a 0x12e44f642238446) (w 0x5bc0a14363896a 0xcc4ec4143860e 0x136428d80a886cb 0x7860f081f08153))))) (q (q (q (q (w 0xdee2cb859f0441 0x2a321c1c00f00bd 0x3e4110438b84da 0x185c3bf85b101ea) (w 0x4143ed43958b7e 0x67e0cf81bc8763 0xa820dec2650dbd 0xbcc04142a18d06)) (q (w 0x1f641e4870a8767 0x1fc401387e4876f 0x1c2c0138708877f 0x11402182b0878f) (w 0x1fa401387dc8087 0xf6622788328797 0x17a1edc3c90f91 0x1f2c1ed83e99156))) (q (q (w 0xf6438387c9004e 0x7c02f43db890a 0xb361668350803f 0xa2a1a8c3db0f99) (w 0xbc404183f783ea 0x67e0cf810887f3 0x3c20480011065 0x1f9a007c73b04d6)) (q (w 0x3e39d800f06ca 0x3c07380df07d5 0x3e02f835107b6 0xd6427888931481) (w 0xd4600087da84d7 0x9ae4ab82c504d5 0x22da1b2c44b0039 0xf2438643eb82ca)))) (q (q (q (w 0x28621ffc7db07fb 0xc7c4a744018b0e 0xa9c01e81da863f 0x1c320edc2610552) (w 0x2554386440385da 0x1f6c09f8921080b 0x9840db413f8906 0x1e8c201813e836f)) (q (w 0x1c2a09fc48703ee 0x10563d081f785da 0x25404881fd00ed 0x107e20f83d083fb) (w 0xa1213bc27706c9 0x9843368879021a 0xc04192436585da 0x10ee243875e864b))) (q (q (w 0x16140588ab50d61 0xbcc55985eb11ce 0x10e4226443d84c2 0x1f6263807c888f) (w 0x1d6c01384750eb9 0x1d7c21d87671056 0xeae29283aa8877 0x17a0b6c4c502d9)) (q (w 0x9c402f444b9032 0x28640f583c084e3 0x7ae171865d0696 0x1fa171c4970821) (w 0x54c02f407f8a42 0xa4e149805e82a7 0x17a14bc29700bd 0xa5402f429b8536)))))) (q (q (q (q (q (w 0xbde17b805e852b 0x17a17cc2f900bd 0xa4402f40cf819e 0xf062da805e8523) (w 0x17a062c0c500bd 0x16c402f40cb8196 0x11362db805e8823 0x17a147c28f00bd)) (q (w 0x9e417e426d84da 0xa36146805e85fb 0x17a137c26f00bd 0x57402f415982b2) (w 0x5860b0805e82bb 0x17a22ac8df00bd 0x88402f44598c12 0x1186450805e8443))) (q (q (w 0x17a236c98700bd 0x23cc02f447b9346 0x123e48d805e891b 0x17a24ac85f00bd) (w 0x258402f449992ea 0x12ce4b1805e8937 0x17a0efc27903bd 0x276402f44b594c6)) (q (w 0x134e4c7805e898f 0x17a26dc4ff00bd 0x2b402f44ef9596 0x13d654b805e815b) (w 0x17a27dca9100bd 0xf7402f44ff9506 0x1326264805e87bb 0x17a1cec39d00bd)))) (q (q (q (w 0x42402f41d183a2 0x7e60fc805e8213 0x17a123c24700bd 0x18dc02f4315862a) (w 0xabe157805e8a03 0x17a1bbc37700bd 0x12c402f4145828a 0xce019805e8963)) (q (w 0x17a027c279009d 0xa8c02f40e581ca 0x2e605c805e84f3 0x17a151c38b00bd) (w 0x67c02f434d869a 0xe2e25d805e833f 0x17a1bdc37b00bd 0x2a402f4395872a))) (q (q (w 0x17e03f805e8153 0x26203fc1670fd1 0x984027409989b2 0x8f21a6c78d069a) (w 0x3b41dd423d8446 0xbd407e44bb826e 0x74c14542f586be 0xf241e341d3817a)) (q (w 0x4bc1a681f90793 0x11fc1a6c7370fb2 0x147e185825a8a3b 0x15342c083f109c5) (w 0x147628e87e687e3 0x1474291c4870fdd 0xe74382451d8fce 0x17cc1bc862a8a4f))))) (q (q (q (q (w 0x14a62c4880e86f3 0x267415c849d03b9 0x129443c41dd90f2 0x1f220eec2ed03ba) (w 0x241c4ce4537901e 0x177425f86008a77 0x168414b453d8b86 0xf1c38a453f8b22)) (q (w 0x15660a589528a8f 0xdfc2a6852d09bd 0x137e1f7854a86ff 0x152e17385eb1432) (w 0x135a2afc47f0fcd 0xe7417244d7864a 0x9b4524878c85cb 0xa5a2b0c75d04be))) (q (q (w 0x148c3f3456b8292 0x1d7428a807e8a47 0xcde19b87f080ff 0x2bc46780d305e9) (w 0x1fc3f488e702de 0xd6c122889305ae 0xa7439b861106be 0x1fc4291875d0652)) (q (w 0x1fc439b8069066e 0x916138829480ff 0x122a17ac1611049 0x21a41d043378266) (w 0x1bbc3f3840d00f2 0xd14090812305fe 0x20940bb833b0696 0x7dc065838b0e16)))) (q (q (q (w 0x103627f862302b2 0x56427f862302ed 0x8fc44f81be82ef 0x8fe091870a837f) (w 0x6fc377856f8696 0x188c0fb873701a6 0x97c27d878d09fe 0xf04206829704de)) (q (w 0x3f20dfc17702b2 0x10340bb81bf10ee 0x5de27f862303ee 0x24ba0dfc00d1049) (w 0xd9c2f9870b0166 0xc1c3f881c303d2 0x1cdc3f582ff0602 0x1fa4137875d0f6a))) (q (w 0x97c15581650ac2 0x15843f480990552 0x34c3ec86cb0042 0x97c259853f04f2) (w 0x1e340df838b052e 0x9c41e0855f02ee 0xf040df838b052e 0x10c2e505ea))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,824248351939559476),(2,144294180267714720978730915843553859092484),(3,10847144930335655264275),(4,572014332448677958),(5,1805979735667294212),(7,869295341517209652),(9,119860593524869),(10,15101190279),(12,119860593524871),(14,119860593524883),(15,1108002618603749428),(16,963853339157078068),(19,123703179010133),(23,69822679785517),(24,116561655931021),(25,869299743725207604),(26,67707151556752433409482768),(28,8486457129394494054484),(32,604184865207470191478015836168),(33,104465886683271),(35,554003234286264358),(37,6376087612),(39,963886874261626930),(47,8523350635138596020276),(48,123151007236116),(49,136895036825653),(52,1148524018724503604),(58,869299743725289634),(62,9408771827179080302737),(63,7896075746245157240887),(64,14905446628856175190060),(65,8523710524),(66,9150598488138068787264),(67,31435871731112846626840617),(68,3837170492802037260324),(69,391858251249393671),(70,38387232159441056772317225),(75,524947030216791854562606645380),(76,1099005316161634437),(77,3099179117818564100100),(78,1338799984786681399450123550998534),(81,38387305941911552959955004),(82,8560329705974398378119),(83,1116958684124717076),(84,15503564852),(85,116561118134333),(86,7748326147773932134452),(92,103365099954228),(93,302088200514816231442559287346),(95,572024227247915055),(96,3099179116718851145732),(98,10000425012),(99,123159597719686),(100,4685932398172464201781),(101,10000310324),(102,2576128489248662452534512252690452),(103,14295408692),(104,572004986733994039),(108,9076843046387410395302),(110,314470321507367581710836752428),(114,71939794170722952454520884),(118,8523472967),(119,118209782268051),(120,544994385696464934),(129,1573027),(130,123151141478453),(132,103366375317556),(133,69821203193877),(135,418865005472260125),(136,418870503634346005),(137,7248511027),(138,7010614031154278482062),(139,19647332235249081842475045),(141,468425493705203782),(143,468430991934283783),(147,262470492295739760873408970758),(152,105015642783906),(153,1013406682913554568),(155,8523489359),(156,73753035303672658330419349),(157,1153045212618424485),(158,860288146155643045),(159,2040039),(161,4685968447310448222249),(162,14295523380),(163,468430990793498671),(167,1315075283132653589),(168,1315079681447600132),(169,95119098552372),(171,3837386691974174941191),(172,11342749748),(174,11611185204),(176,11074052148),(177,8559672094107072110613),(179,1148544910787723432),(180,572024227046481959),(182,9445881518898629935266),(184,269902968529932455462302138396),(185,468430989786751023),(186,13758963876),(187,963863234761728052),(188,342312608973602825),(189,59377990410260),(196,869298093988085922),(200,819750800968704134),(201,1035927981531660455),(202,1035923583082487942),(203,1035927981531652230),(205,17114587340),(207,8560158545545971122228),(216,50033618231368),(218,609123930057148819025361707044),(219,2398355985748178935849),(221,2576128491667288976621953020477446),(222,549493036447866899),(231,1116958684124717109),(232,999905232430628916),(233,46733271146501),(234,1806001728584532012),(236,1148544911525879970),(237,3173222820734921252885),(238,314468810313123002537875062813),(239,12685008949),(240,391853303446970375),(241,14647097636781151133702),(242,1335399),(243,102266259734690),(245,35737685041184),(246,792729753027379335),(248,391843407506776071),(249,74356280534697629862477956),(251,117653516066877),(252,8301904128513567621172),(253,105016045478050),(254,62871669612198455084646532),(255,1153052362061512877),(259,15905955972),(262,1153061708849963198),(265,1035927981732978822),(267,1099005867595243684),(272,9076897063189559279668),(273,106115422822452),(276,262471398990104467996261335084),(279,4021867631414518071340),(282,140754602959031),(285,32038895664264827462058000),(286,869292046204289076),(287,963817603619627025),(289,869296994543485073),(290,1098981673104728116),(291,10939957300),(293,1008842054216073236),(295,4058752127208773836841),(297,549700692329833284543766995086),(298,140202766286950),(301,21103644531929143198848045331077283846),(302,463918595878346759),(309,5192928282310922377770136589713542),(310,12282388532),(311,12550823988),(312,12013690932),(315,74357940935334443680751763),(317,869283244473229333),(318,262463237633904823839481896966),(323,797194311400980488),(324,3394583748519789887508),(326,98417364869172),(327,134701248585780),(328,103365100077108),(329,1098981675118133300),(330,1098981675118002228),(331,1098976176620339252),(332,5192905994554511962463921920819360),(333,1107989974219931700),(336,5192905994554511962466671706570914),(337,117110270623796),(338,33249297426088228964261943),(343,58336906543590480477749300),(344,104465886920854),(345,32039928803546089866297350),(348,8523595838),(349,631423777164660360175984369734),(351,57430728615622984956411912),(352,9445881507351610359970),(353,67074571878445),(354,135252682399907),(355,391851654649405462),(356,571990141984759834),(358,77380661335251488129433760),(359,12953510054),(360,17114456257),(361,16711868609),(364,129757875970212),(366,1148541614736023735),(368,5172564151739347282571593406758982),(369,140202833223773),(372,292758717542432797),(375,32989308690452),(379,106115557187636),(380,106115557072948),(382,103916332482613),(388,8781695141205171814550),(391,1108012517094449353),(392,123153758470196),(393,77077802650511429902631074),(394,9002880400566489784372),(395,140200551743650),(396,824253300681654311),(397,106115691282594),(398,1148524020670759074),(399,1040437629077045423),(402,14352044306644888641580),(405,1148524020603625632),(406,1148522920622260386),(407,134156258173092),(408,127005875339414),(409,869298643609600052),(411,614082944839218302955891572872),(412,1013390189500858454),(415,50581561843748),(417,2398355985747239239697),(422,8301998720050741059670),(423,9408879932814342496418),(424,1008922872884559959),(425,32988905766931),(433,9408852910117939150934),(434,571992890495377437),(436,1121496924207546530),(437,4095636594410358423596),(438,896305396087570564),(439,4464607518426269147177),(440,124804368744580),(442,29140413947945),(443,1013416029903388724),(444,4516045199707470388600080980147937699560570884),(445,950360136756658228),(446,1459212463857246212),(447,134155586871497),(448,9261373532570748764310),(449,15503646772),(451,76775349870719781284741294),(453,963852242866847796),(458,1121502422369583156),(461,1148538315932745878),(462,12282011700),(464,76774685616783690067050544),(468,1035945575865450695),(469,1148544913673625776),(470,3959857188),(472,123159530102837),(473,69826236555293),(474,97926828689898649003040838),(475,117661971955765),(479,9371959417022582866041),(480,2007092),(481,1148555360443572417),(482,26643054691),(483,1013427578130604060),(484,8301998720045908926517),(485,8486515701484524347494),(487,1918587496001439842308),(488,15053020595190753755202),(490,134155922415817),(491,17114652838),(492,1744968),(493,1013416031312355400),(494,1008923427472744500),(495,69824827506767),(496,119861063303365),(497,97926828689894800309157892),(498,4464575966839121977352),(499,140203236532443),(500,118210453495860),(501,604184865207614341302788104200),(502,47832917008403),(504,1153049061714428068),(505,1153052362061488304),(507,490925348289355796),(508,69822545502228),(509,9408911456361728368806),(510,15033081909),(511,15034122293),(512,59377990410291),(513,15032918077),(514,123153825833020),(516,1035951070872805481),(519,38387453479846891496267846),(520,16712114228),(522,117660629778493),(524,46733270949908),(525,3911169165218134999084),(526,124807321936022),(527,1010191111911868859714204352529),(528,9445881521098123124919),(532,9445656314170799628326),(538,463901001746030614),(541,1376296),(542,27808503881873112013537309),(545,14757823148216879308818),(546,140200551833772),(547,36875632104527553310081096),(548,127558852305022),(549,1121500773102043188),(550,16443416628),(554,1098981675453677620),(556,1121499673590530100),(560,1121496923536261172),(561,135252212474006),(563,631425288912419899384035377314),(566,1148524020133707828),(573,17114259508),(574,571992889958408224),(582,1098976177224319028),(583,9002875904114023366708),(584,67076383842349),(585,15033147477),(586,9408663730892552978484),(588,1107986125392363572),(589,124807187562548),(595,262471399174598936929398964252),(596,1008906931979468932),(600,1148524020133584948),(602,92918665863220),(605,572014332582895624),(611,968378385771446324),(612,135802303840308),(615,17614035657403322253988199937570127876),(616,6107603004),(617,1121500773101920308),(619,262462935697606831461552660484),(621,81922609545268),(622,1153045212618539184),(623,200118431883308),(625,129757942939812),(628,571987392802971689),(630,8523265057398753345686),(631,7859258839086102732852),(632,1153027620231151785),(633,116011228913830),(634,100616656551988),(637,100616321007668),(638,1153027620231028896),(640,9002812794887784079412),(641,12282282047),(644,1071984270166769830),(646,2089209),(654,14362878038),(655,21103644531930654356122563617545666566),(657,14362280022),(659,1116993323036246068),(660,463925193753681993),(665,1008885486267473929),(667,64080447601127274584899666),(669,2576138398512259912545276376047660),(670,1153061708313092311),(672,1153061709118496958),(673,633902377916810261919564226722),(674,122106193731488467680346156),(675,1117016417009041436),(677,1639377338934665260),(684,4021858611570007154696),(685,1648386740299874350),(687,14363041878),(689,67707225091501858132516902),(691,9408884439714182652111),(693,1098976175545810981),(695,7895593808853796782097),(697,418863904819781661),(699,34088820334630),(717,1153061708313116862),(722,1035937876733272169),(727,963850594338021462),(732,13503588675189469765710),(733,9371981927318366920809),(754,876630),(755,15503909071),(758,3837138962656239099909),(766,262471398731841019023376564228),(771,38387232159450402621153321),(783,1751936540138848260),(784,1769950938648330244),(786,1787965337157812228),(787,572024229798330447),(789,1823994134176776196),(790,35737148137504),(791,1842008532686258180),(792,15906611322),(793,17114652807),(794,7896071221203576725568),(796,16711843924),(797,5192928283521803164900275335512086),(798,572013783632502857),(802,3252503),(804,262470492037476332793191841836),(805,17181909238),(808,633902377325937933076073472041),(809,35737819324452),(810,3350817),(812,3219749),(813,74356059173766546995822742),(814,59927746158624),(815,1044962120432017574),(818,35737349365777),(819,35736879603729),(821,1769972931565568044),(823,1783483730447679532),(824,14352044320389790793794),(825,1819512527466643500),(826,1842030525603495980),(827,32039854998555396720312336),(828,14499618272979467206722),(829,14942340130748496445506),(830,9408884439714115485872),(831,1153061707440439407),(835,17114652870),(837,1148544912935469256),(838,3252549),(839,3318085),(842,1044942876696084540),(843,119989724897865631441428550),(844,9408839394919600980130),(845,1148544913472233662),(846,14647120165776485146642),(847,4058752127206357917734),(848,14610298737421724516418),(850,40545916528959928319303275651009159238),(852,36876259347866505580003372),(854,38085074455495893286748226),(856,163426221028544491710826299398),(865,954843394345042004),(867,1143994578694602878),(877,123155101302916),(884,2150098844208105591415719610859524),(891,47832447107091),(897,67),(898,1116993323036344440),(905,572024230267854903),(908,67075914219597),(920,101552757571491347288137769),(922,1747425245675167748),(924,15033622660),(931,9408852905719624155286),(939,1153052362061652173),(946,9445881510652762488994),(963,88255421988844984502124548),(973,9408663734191759048854),(980,7305658333200229924999),(992,633902378396380561943999946914),(993,1116972980930379896),(999,1035937873579024425),(1002,983112),(1027,9445746381770133438626),(1029,1148524020133937302),(1031,463922444504809545),(1034,463922444504735766),(1037,1071984270166614182),(1038,1153061708313116883),(1040,34088551882774),(1047,15033073736),(1048,15100182600),(1049,688200),(1050,123709420126280),(1051,140200014823574),(1052,140200014921878),(1053,140754602696880),(1056,572024229194113079),(1062,30240126828564),(1063,900801844728102964),(1064,1116974629257904180),(1066,105007723020320),(1069,59848580340445931772117127),(1073,116559037759552),(1076,9408852891972372971662),(1079,1148518522240155798),(1084,8523579452),(1086,571992890495352870),(1087,869298093920936096),(1088,32989040255012),(1091,106115355779234),(1092,50581561843732),(1094,274854729019115366590001463342),(1096,34088551882790),(1097,1148544911525945506),(1098,144296838723723621971026709771024144056324),(1100,3837233538248413872133),(1110,100059920703542),(1113,8523710556),(1118,2150098845719447346883892655210500),(1122,35738289086496),(1125,35737685065760),(1126,1148555905367113890),(1127,30240126844950),(1131,74357940935341591244529842),(1132,314470321470415540720478142508),(1133,32947139699609123953328172),(1139,32989040254996),(1140,35737819324436),(1141,14905446628855839596585),(1142,1315111018065862660),(1144,50583239688252),(1146,7248289851),(1149,9408965512754617868478),(1150,1148553160883396798),(1155,2576128490155799620174094440783916),(1156,468396903785209861),(1159,30240126771220),(1164,136901949841586),(1167,12886450351),(1169,9445746397715198877729),(1170,20272877106370138091793196425368715270),(1172,47834460299284),(1174,4058752127208035762198),(1175,46734747344916),(1177,468400752277233669),(1178,1144050652847767612),(1179,1153061709118447799),(1182,468430991665971238),(1185,14295171158),(1186,8523726942),(1194,69824693108765),(1195,1148524020133937318),(1198,1116974629257912402),(1199,9076843046387410083975),(1204,1040432131183132807),(1206,463918595878494230),(1207,4058752127208035786790),(1212,1153052360450875568),(1213,7248240693),(1217,9445602261084432236694),(1224,3837386691973973729321),(1227,633902378211985180450276958374),(1230,8523726910),(1231,77380661402821425928437922),(1232,126450682830909),(1239,6174548027),(1240,9408965508355497582782),(1241,69827176046639),(1243,3837386676580274069545),(1244,30239858483222),(1251,69825297080375),(1255,130857387352233),(1256,69823350923296),(1257,77077544288009656045191330),(1259,1148555359436914878),(1265,292763115857453076),(1266,9408947490659057287334),(1271,38085074311363111413989420),(1273,3837386668332527419400),(1277,1004420928631717972),(1278,123159933731020),(1285,9445881521099733713071),(1287,463904850171019311),(1289,468430992672694351),(1290,1765480330611507246),(1292,67077457584181),(1296,135252212596902),(1304,3837386689776091471910),(1306,67076048461901),(1307,136901480038575),(1317,69824693149725),(1318,549493036112338997),(1320,1153061707239112879),(1321,5704802357),(1323,9408884439714182586569),(1325,1153061709118496990),(1327,1153061707440578750),(1331,1153061708313141438),(1332,92918800089233),(1335,69825297129527),(1338,292766964349378577),(1341,46732935602205),(1342,571992890495377430),(1343,35737685082148),(1346,1107986124788383891),(1348,1148524020133838998),(1356,140203236450505),(1361,1148545463832068262),(1365,71335183601388607151308932),(1373,123151006998549),(1375,468426593351049284),(1377,887266307572621385),(1378,14905541226988472623148),(1389,463904850171043881),(1391,3837251556495415607313),(1394,1013427577728589958),(1395,954875284611965077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25407e80790715 0x2ce094843100e2 0x16bc0d582710ad5 0xcda0dfc0fd00aa) (w 0x6fc1c5807900ca 0x1a2c28c87e902de 0x4a403e80b30f96 0xbfc18386ef0fe2)) (q (w 0xd2c1a3822b0472 0x148c2af83c10b9a 0x840bb875d03ee 0x47426580948167) (w 0x14c0c9821f0432 0x139a0c9c0790752 0xfd4103807702ba 0xf040478095012e))) (q (q (w 0xe8417f886880ef 0x136403b822b068a 0x1f9c24280150326 0x157c006807900ca) (w 0x840bb81f70676 0x28c3f8408f8242 0x6bc3f4834107ae 0x6fc0a4816502de)) (q (w 0x1f2c1388519052e 0x3f402a80710b5e 0x1d741e087b50fd6 0x8409081f702ee) (w 0x23c1c540978a46 0x23e059829d012e 0x2cc047823f0ddd 0x25e11c856e811f)))) (q (q (q (w 0xe2c2468319037d 0x9b41e0873700ca 0x1fa428a80970dde 0x84047878d0706) (w 0x148c0fb81770eba 0xf4c21281fc8167 0x52420e84e68327 0x81c1a281a705fe)) (q (w 0x254048822b0062 0xea402981650866 0x1fa428a84850326 0xe2c03c87e70a46) (w 0xe741e080b301fa 0x1e341c180970dde 0x5dc3ae8021011e 0x1bbc094855f03ee))) (q (q (w 0x7dc0bb875d012e 0x8428e87a08043 0xfc13480da8043 0x14544db887d055a) (w 0x19bc1b5864502de 0x137c4bd4031860e 0x17c403f403f839a 0xb3414c407f8256)) (q (w 0xcac03f878d0b8a 0x184439b812b0652 0x23e27882a080ff 0xdda03fc07f0f41) (w 0x161c2f44091825e 0x25e43c87fa812b 0x2ce106856d11f5 0x168c2ee837f13f9))))) (q (q (q (q (w 0x153c0ae84e2825f 0x64e3088a0a82ef 0x16920dfc32d0c05 0x183c52f41c38902) (w 0x2761f6809c83ef 0x11a05cc1610171 0x2672023c9b30416 0x7f656286730aae)) (q (w 0xf6448803d1041 0xc0438183790ce5 0x97c1494207860a 0x86603c84da8417) (w 0x5a618681691121 0x8fe35086770d2d 0x4dc2aa84af081d 0x9e64e7843a84d3))) (q (q (w 0xbba084c1090875 0xa6616d89af08a2 0x12150c51b0cf9 0x220405b81070592) (w 0x21e4017816911ce 0x1617982610ba6 0x151205bc3070191 0x1e32155c30d005e)) (q (w 0xb363c7878b004e 0x1a842fe825d0789 0x28d4526887909a2 0x2f421c82e70ba6) (w 0xb9c47380d1016a 0x5660ac843a817b 0x10ea172c4710041 0x4403441c98392)))) (q (q (q (w 0x17ac2e88a0a85eb 0xbd41aa84a30b86 0xbe418e833305ae 0xa4217ac70d0022) (w 0xbd606582f502c2 0x1fec05c82d70809 0xb9401087db05ea 0xbd6443835e8173)) (q (w 0x2e601084750171 0xc3628c84b50875 0x9c418cc3c10529 0x2e423a86db018a) (w 0x1a43fd40b98042 0xb5c38684a310f2 0x1f6c39d80b900d3 0x4ac172802108ea))) (q (q (w 0xcae28989b68173 0x1fcc19bc05f0875 0x1e3a1a0c5130a32 0x16a414a40338066) (w 0x274c3fd43558b2a 0xbdc38684a310f2 0xa1a1b3c2d705f2 0xd9c14883570292)) (q (w 0x19c022843b0a32 0x1f3400b80fd00aa 0x52414942878ff2 0x171c2ba850a86ef) (w 0x14ca1bcc49b074e 0x59413781ad0486 0x1f3400b83790526 0xd21bcc43b0456)))))) (q (q (q (q (q (w 0x69c0d7816500ba 0x1f3421d83790292 0xf0402f822b074e 0xd041ad835701f6) (w 0xe9c14387f90f9a 0x3a43ed847908ee 0xccc0c68366806b 0x1f6c00b83a7006a)) (q (w 0x9bc1e08292806b 0x1740a486f10486 0x8ac0b783e5034e 0x8f421d405f8a26) (w 0x1fcc034835700be 0x5c263878f006a 0x1fe423b87cd01d2 0x1fea01ac7db08f2))) (q (q (w 0x11bc25585ff0572 0x132415785ab00a2 0x88c0f38153062a 0x19c11e83610782) (w 0x14617f80e9002e 0x115c0d584a102f1 0xa4c05781490566 0x1c343fa83c1052a)) (q (w 0xa9c050825f0b1a 0x5bc1958391055a 0x1f3401b80510876 0x11e43fc82ff08ee) (w 0x8ac2b8836080a3 0x1144af81af0a1e 0x3a407e835500aa 0x24ba02fc3a70b8e)))) (q (q (q (w 0x79c16a85ad086e 0xa3c14684d902ba 0x5c0a4805f015e 0x4e202fc70d0b8e) (w 0xa4424d83c10a36 0xd0402887f300be 0x11e43fc84770f9a 0x1fcc19b87db006a)) (q (w 0x1f341a0803500a2 0x1f6c23c87f908ee 0x14c07d835480a3 0x3a42e383a70a1e) (w 0x19c4f9843a80bf 0xcac0ac406980aa 0x5240348053071a 0xf0410582a680a7))) (q (q (w 0x14c0f6843b02de 0x89410d805f0fe6 0x3a4028887f044e 0x1f341a0803505fe) (w 0xcc23c87f908ee 0x2e40958035002e 0x25a019c02105ca 0xbe4386831d0946)) (q (w 0x4ac01a803305ae 0x5c17280210fb6 0xce01084750172 0xd60628271052d) (w 0x221a028c0c50489 0x57414a818904de 0x14e14881410782 0x201c10e8a671269))))) (q (q (q (q (w 0x128c3a483330636 0x17e17c82d7004e 0x151c02f87330121 0x1174243805308fe) (w 0x1cca02fc6190066 0xc6c17a4069828a 0x14c17b82f9048e 0x12043e640b98256)) (q (w 0x50630b80b881d3 0x26dc27c85f50a51 0x12043e6839306de 0x10240b786110ff6) (w 0x10ec01980b90fe6 0x5043fc878f07ba 0x4dc352415380be 0x2b7c11f4137895e))) (q (q (w 0x267448381ef03ea 0x14642278137111a 0x2ec14f81a682f3 0x117c48381ef03ea) (w 0x3b44468945133a 0x125c24e84a502f2 0x174c28c88790106 0xf643fa86110ff6)) (q (w 0xf7421d815309d6 0x2e416b8703089a 0x824019878f0e1a 0x1fe4029873b0666) (w 0x25a076c05f0282 0x3b43ed84a30c22 0xb5c02f80b90e1a 0x67c204405f80a6)))) (q (q (q (w 0x25e39d80010a22 0x134c06f839d0db5 0xc7c04b87f90896 0x1cec3ed833300ea) (w 0x9b402982f90066 0x18e43f1409780be 0x1a9425581d08173 0xf740e18033089a)) (q (w 0x25c0a28333063e 0x3b602f826d00a6 0x50625884a908d9 0x255c27984ef0ff5) (w 0x25c0a282f900ea 0x59402f826d00a6 0xee40f783730352 0x19dc041805d11b6))) (q (q (w 0x125c24e813701da 0x5043fd88790012 0x1c343f98393073a 0x113416b87030fea) (w 0x70c15181490876 0x514199831f07ba 0x3c1368053012e 0x3e3fc803300be)) (q (w 0x17c04b81450729 0x149c4c1400f801e 0x4d400180530666 0xe02f800f090e) (w 0x3c27a84cd03a1 0x7e2001c00300be 0x4d4001802700d2 0xe019805f001e))))))) (q (q (q (q (q (q (w 0x1f6c007c1e50121 0x1c32029c003019e 0x14c057805f9252 0x3e001800f0066) (w 0x14e40685bb0001 0x10e400180af00c1 0x10ea030c033004e 0x184053406780ce)) (q (w 0x1860198003015e 0x122c03080690121 0xc067803308ba 0x1a424287da80d3) (w 0x18600180cf00c2 0x4fc3ee89290e1d 0x2bc067800f00c2 0x18c001c0330006))) (q (q (w 0x3c1698522801f 0x158a007c6390b9a 0x120c00740338902 0x186298843a801f) (w 0x332031c1c50875 0x1524041897b0502 0x1fcc343832f0ff6 0x1fd4381838d0726)) (q (w 0x19443f940698292 0x1e8c3fd869b0c22 0x224410382ff0a3e 0x1a241f1819d0342) (w 0x11a425580d50c3e 0x5342d9806908ca 0x14643ed87f50e06 0x1d6130837503e2)))) (q (q (q (w 0x1a2c44984130afd 0x146c30886870aba 0x22413e870c8123 0x7c428c87f50e06) (w 0x2443fd409784c2 0x2244103851f0f46 0xf8c3f9819d0342 0x187c03486891322)) (q (w 0x1d42c484410b66 0x7c41ba8097029a 0x1c0c22e80010fb6 0xebc130873b0fea) (w 0xfcc4fe40698a32 0x157429e85e70a36 0x1d639d88930c22 0xc9c19181d902cd))) (q (q (w 0x295c09740978e76 0x1d439d851b0122 0x25c30185a30b26 0x25e308855d0b82) (w 0x26a053c0eb0929 0x33601e809b8052 0x1bbc37a80270dd9 0x33c2a3812301db)) (q (w 0xadc2c885bf091e 0x9b40328043008a 0x19619d847501c6 0x1fba097c0270041) (w 0x94a09bc12f1252 0x135429b80770956 0x213c1c984f90b12 0x1f6442887dd0072))))) (q (q (q (q (w 0x1ea442d8165026e 0x151c09180ed00f2 0x3f424380af019e 0x121423a83a900ca) (w 0x9b4006801512d2 0x38c19d81030242 0x1f0c013838a802b 0x32c06284db08ea)) (q (w 0xe607180fd090e 0xbea032c475025d 0x3fc1e08051091a 0xcec03287c3015a) (w 0xafa028c06b090e 0x13ec24681490262 0x1464032c26d0782 0x10ec02880b90f92))) (q (q (w 0x151c09180ed14d2 0x11fc243848508ea 0xe402a80fb06f6 0x48413680e3002a) (w 0x123200ac33b0206 0x11409882b70b22 0x1c3201cc26d0086 0x3f403586f10246)) (q (w 0x38c00a81210196 0x154186806480a3 0xcec08180390db6 0x16fc11040398876) (w 0x1f3401c87f90822 0x1bc407e8a6900e2 0x38c028870d0246 0x1f9a01cc0150242)))) (q (q (q (w 0x772032c7db1252 0x11742e5829b05fe 0x1b6c4b487f300ca 0xe405780cf018a) (w 0x9b43fa87fb0e1a 0x38c00a870308f6 0xe0c3f9401580a2 0x14629a843a8073)) (q (w 0xa035c4b706c5 0xc9c0c9407184f6 0x2b6231865a80ef 0x6fa05cc5c302d9) (w 0x14e411740cb8b8a 0x2ce2ee80b281ff 0x236a081c2e70a01 0x83c02341378a72))) (q (q (w 0x2fe2e980be808f 0x133a0a0c39904d1 0x144c06e4145829a 0x54e124843a81bb) (w 0x10ea0b3c24d0875 0x14bc21d416d84ae 0x626290843a82f3 0x10ea0c6c2590875)) (q (w 0x1bc21d41938482 0x1ce039843a80df 0x10ea036c06d0875 0x5f421d419d8372) (w 0x5fe0bf843a82fb 0x10ea0c0c1810875 0x61421d4187830e 0x5560aa843a830b)))))) (q (q (q (q (q (w 0x10ea0adc15b0875 0x60c21d419f8366 0x6a60e0843a8307 0x6420d9c1c70875) (w 0x6640ca41918332 0x6661338030832b 0x6e617885590105 0x6fe1e0815909c9)) (q (w 0x23a0e0c40114fd 0xc8c4cb408f8646 0xbf20e1c5c50c22 0x18641b0835f0596) (w 0x11fc36d4135826a 0x71e10f8190838b 0x1b0c36d80270671 0x121c36d41c5838a))) (q (q (w 0x27920e2c1c50f86 0x14120e8c1850312 0xdc42ae844906da 0x139a0ecc1890d8e) (w 0x17040ec41e58b66 0x3bc0e241d98d8e 0x6440c440ef80da 0x15742d185050a1e)) (q (w 0x64c0f341ed94b6 0xe14271419382ce 0x24f44b641f98a9a 0x53c14242078726) (w 0x19ac16f8263075a 0x15c092414f8cb2 0x82e2f8831080af 0x61e1d181870a11)))) (q (q (q (w 0x2a22107c0df03e5 0x92a10dc0e70306 0x56414b421d815e 0x3be0c280ee8447) (w 0x88e22682710445 0x19605780650e19 0x84e0e4821300c5 0x38c070873902b6)) (q (w 0x38609f80f700c2 0xac415b813d0365 0xac40be81e681ef 0x4f63cd832d04e6) (w 0x89603081670391 0x75c09f819700ce 0x1840b381a8832f 0x8be0308062844f))) (q (q (w 0x11820cbc197044d 0x65c11280fb020a 0x71207dc4830fb6 0x9bc13881e702fe) (w 0x104439d8065052e 0x5f60be8368832f 0x1fd43dc80bd032d 0x1f6c00787a308ba)) (q (w 0x3ec0be878f0906 0x3e408a40bd8e76 0x79c13782970526 0x1b6a07cc17f0092) (w 0x41420880f9006a 0x1cec05e87fb062e 0x3ec07084830fb6 0x714033822e817b))))) (q (q (q (q (w 0x2f605e8411006a 0x2f4070c4830761 0x1f6c0828158817b 0x2f605e80f98906) (w 0x184112817d00c5 0x3e405e806d0e76 0x3ec030821281f7 0x2f4006806d01f2)) (q (w 0x37c0e2400d827e 0x1cec00f406181ce 0x38c110401f8b7e 0x16fc00f8065017b) (w 0xf3a00fc41108ba 0x114c22b84a31212 0x25b412e80d5024e 0x145c31e843901a2))) (q (q (w 0x120c3ed406582de 0x1fd400f878f00ca 0x1f34006800f0f46 0x1fec09f87f30912) (w 0x52006c0e10a1a 0x3e4e889af007e 0x124411f8665094d 0x1b3c00781fd11d6)) (q (w 0xe4c31e80090cf6 0x1ee40a080010ba6 0x3a4303878f0fea 0x343fc80010fb6) (w 0x232c0ac82a2801f 0x48c3dc813703de 0x1f6c1768083047e 0xe4c00481410c7a)))) (q (q (q (w 0x1fd43dc800f105e 0x3e00687f90002 0x129c4598491026d 0xe4c31e8009001e) (w 0x50400085d3105e 0x343fc87f50f72 0xb0c06e882e801f 0x3c3c783070e26)) (q (w 0x343fc80010ba6 0x1fe4000882e801f 0xa944ce401f801a 0xbc00f839301ba) (w 0xc00687f90f1e 0x10201fc00f0f46 0x16cc02a819d033e 0xac40c180c701fa))) (q (q (w 0x4ac19080e3083a 0x1fe400087db0726 0xfc00787a3001a 0x343fc80011066) (w 0x3f402a83e2807f 0x1e8c000812b01c6 0x18f4350868d001e 0x50400f83930012)) (q (w 0x1fd43dc800d0ff2 0x5ac39886488083 0xeb40d583bb035e 0x19c4353814d00b6) (w 0xd4a02ac7b90fea 0xdc386862f05e6 0x15402080af018e 0xe4c31e800907a2)))))))) (q (q (q (q (q (q (q (w 0x1f6c3fa87b9003e 0x1fe401f81410002 0x3c3d18003001a 0x6ac02d87cc803f) (w 0xaac28f84810c56 0x5bc08f8adb0dee 0xc01f801f0f1e 0x43ed800f0f46)) (q (w 0x343fc87f50f72 0x5042498446801f 0x12043ed85d30362 0x1fe400785130f9a) (w 0x56427d400f801a 0x1ee428180c8803f 0x288201bc7f3030a 0x1fcc0c285c904da))) (q (q (w 0x614167403f801e 0xfc01b87a30fe6 0x37c5424037801e 0xfe033806d038a) (w 0x10606483210f45 0xac415b82ff04da 0x1563f985c90f72 0x116a01cc00f0071)) (q (w 0x31c1c481e50c62 0x1f3428c80010fb6 0x9d436d815f0132 0x13642e985990b56) (w 0x38c02a818f0662 0x1fcc00687f9006e 0xbfc0204037801e 0x1ee40718037056a)))) (q (q (q (w 0xe400787f30b92 0xb7c1f68924806f 0x9842e989c70616 0xdc034878e8073) (w 0x1c32020c00d0ff2 0x53c3318007000a 0x1ee401781690082 0xdc3c785d30fea)) (q (w 0x1f6c24087cd001e 0x100c18380a2800b 0x1ee400280030f46 0xdc3c7800f0fea) (w 0x19d420180be800b 0x12b405d83d104ce 0x1e8c18388410586 0x3c3fa87b90006))) (q (q (w 0x10e41ef85d3146a 0x1e01b878f000a 0x22c52680390835 0xf7c003802f02d2) (w 0x1fd43dc80050872 0xdc3c7800f0ba6 0x1e1368318800b 0x1bc4069806f01f9)) (q (w 0x48409189b9045a 0xbb4007c347068a 0x1c3c783050e1a 0x33c02f87da800f) (w 0xa741884037815e 0xc140074039800a 0xb5c38680390f1e 0x272003c037000e))))) (q (q (q (q (w 0xc1413081b7007a 0x6140c481b2801f 0x60c254813c8073 0x7240d9815502b6) (w 0x8c4378806f02f2 0x3f2020c73b0456 0x9d410e81c500da 0xac441c818304be)) (q (w 0xd1409082ff01c6 0x10617380411196 0x5d452b88fd13f9 0x1fcc3e684d90aba) (w 0x145428c814900ab 0x17e0d681a50a22 0x15628a851900a9 0x139427080b307c1))) (q (q (w 0x13dc3f940658b66 0x1f403284d509b2 0x12043e6805d0de2 0x1fe402a80010fb6) (w 0x15600287fb001a 0x1b4430f865500ad 0x994011854b0d92 0xcfc14585730b0e)) (q (w 0x1ee402a81490506 0xbfc02f88cb0242 0x1fec3d182e7068a 0x8e00687f9000a) (w 0x1f344b7851b0fe5 0x144400087db0902 0x84410a80e30046 0x1714020822d068a)))) (q (q (q (w 0x1c173800f0f1e 0x343fc87b90f46 0x1e0e580050ff6 0x3e00280970ff5) (w 0xcc3ed4023800e 0xce00687f90002 0x84428880230fe6 0x144c4b74041842a)) (q (w 0x343fc84810f9a 0x128c14440558fe6 0x1c3403882d70292 0x1cc1af83590392) (w 0x144c30887cd02da 0x1543ed80010a2a 0x1fec00687f90fe6 0xbfc0038003000a))) (q (q (w 0x25c02082150422 0x10600380050ff6 0x6542d380e71015 0x154c30881c30c06) (w 0x1e3c2e283230066 0x1fcc0b585151122 0x1fec00687f90046 0x1c0018209000a)) (q (w 0x3d440540238082 0x5b4301835f0b4e 0x1562e285530c22 0x34c496839301d1) (w 0x15401981651512 0x343fc80010fb6 0x8c00380050ff6 0x56c25480ac80ab)))))) (q (q (q (q (q (w 0x1cc0b681c902aa 0x15428885130f9a 0x343fc85c50436 0x8c10480050ff6) (w 0x283a011c7f3000e 0x1563f9800304c2 0x1543c783230045 0x10400380050ff6)) (q (w 0x106487870c8047 0x1fec00380970045 0xac4264007800a 0xb7c0a24023805a) (w 0xbba015c84d11ce 0x28c4417402d85be 0xcc2a9860b0956 0x202c54485a702ca))) (q (q (w 0x143fd85c50646 0x3c3f985150002 0x1f3202ac00d0ff2 0x1543c7848100d2) (w 0x145400087db01a6 0x1fe400787f30006 0x81c4174055801a 0x3c3f985150002)) (q (w 0x15e02a800d0ff2 0x24b4255855307f5 0x12043e6839308d6 0x1e3c191805702ca) (w 0x43ed8055086a 0x1fec00687f90a2a 0x3c3f98003000a 0xfec2558814801f)))) (q (q (q (w 0x18440b6883a80ab 0x3c00287fb00af 0x53c2058a14801f 0x143fa8033101e) (w 0x7443f94033800e 0x17142d4826d0066 0x7a045c0050ff6 0x60c3f980c70066)) (q (w 0x171404582b7030a 0x343fc80010fb6 0x143fd813d03d2 0x614184401f8e76) (w 0x1fea019c1890aba 0x22e0698005106e 0x22c0b2893d003d 0x34c01987f30726))) (q (q (w 0x1fca00fc0050ff6 0x22e0b28185040e 0x19e4335811b135d 0x156c22286d303d2) (w 0x154c21f840b00aa 0xe4c496896d102a 0x206c036820e80ab 0x157401c80331546)) (q (w 0x22c02a87f30312 0x1fd439d87b9003e 0x171400787a3000e 0x441980050ff6) (w 0x4f200fc00d0ff2 0x1cc0e4815501c6 0x6143f985130f9a 0x6ca019c5110e76))))) (q (q (q (q (w 0x7c2888033007e 0x1fec00687f90b8a 0xdc186401f800a 0x5243e681c50ca6) (w 0x6a4033807300da 0x1e8c00687f90366 0x7c3c78511001e 0x71432982228067)) (q (w 0x19c0368149018e 0x1f6c0bc81b30352 0x343fc80330002 0x7c3c7800f0f46) (w 0xc3422683508067 0x67c0e287cd006a 0x1fe4033807300da 0x56201cc037001a))) (q (q (w 0x1e8c0e481490ca6 0x1994386403f801e 0x35c358823700ab 0x1bc41738261119e) (w 0x1ee401f806f0072 0x3c3d181650dee 0x7c3c7803302f2 0x3c02a87a2803f)) (q (w 0x7c0c6822b0de2 0xce333870c803f 0x1e42d4819510dd 0x474032868b00f6) (w 0x38c0cd812900fa 0x1bc40fc84810b8a 0x3c3d1845d0066 0xce00f80050ff6)))) (q (q (q (w 0xfbc0f28ac30d59 0x28642f584d50a92 0x12ac02582bb05c2 0xe4c4b6880f01a6) (w 0x1ee4019851b0fe6 0x3c3d182e70fea 0x146400287fb0b8a 0x1fe400f84810f9a)) (q (w 0xcb40da4033801a 0xfbc07f81e90466 0x29fc19f83ad04be 0xca01cc5c505ce) (w 0xe4019c149066a 0x1c00287fb0e76 0x1e3c28c800f0f46 0x7c24087cd00d2))) (q (q (w 0x70201cc00d0ff2 0x1a43c780390066 0x143fd84810f9a 0x1fe400787a3003e) (w 0xed2019c7db001a 0x1fcc3e78a130732 0xb6433d868f0f9a 0x15241f786cf0902)) (q (w 0x28642f5854b0292 0x162421f8a7f06ea 0x1f6c019858d0b0a 0xb9c00f87f50f72) (w 0x343fc800f0f46 0x52c13f86a88067 0x62c0f483128073 0x194c1d6878f01fe))))))) (q (q (q (q (q (q (w 0x1fcc39d85e30072 0x5144f783448073 0x70447a814b0346 0x127c23284ab0072) (w 0xf5c34388f1071a 0x14543f981630aba 0x421c80b50a22 0x1fec3fa82e70066)) (q (w 0x1e8c00f8007000a 0xce00687f9001e 0xc3c4fe821f11f9 0x1364319837f0322) (w 0x17042ae83d70706 0x14643f987cd0782 0x7c00287fb0a2a 0x18fa01cc00d0ff2))) (q (q (w 0x24240f080c30016 0x5943c7800b8dee 0x1fec3dc83d70706 0x12043e6801f000a) (w 0xcc01c80010fb6 0x2a01fc00d0ff2 0x171405e400b82de 0xfc3f9800b0f1e)) (q (w 0x1fec3dc84810f9a 0x1134057801f000a 0x1fe401c80010fb6 0x1b6a005c033001a) (w 0x88407380df02c2 0x1fec3c785c50546 0x1f6c2268037000a 0x343fc80390002)))) (q (q (q (w 0x23ac04085768067 0x2afc23240378466 0x1294350837d071e 0xd2c2c285d5024a) (w 0x23b417585e90bde 0x1e1c0d3805d02a2 0x1a443268657006e 0x18bc30f862b0c4a)) (q (w 0x1f340f087f50f72 0x1bdc00087db0902 0x3c3d1800d0ff2 0xe4c34387f2806f) (w 0x146c1f5403f871a 0xda025c3d709b2 0x12c3f9816f1132 0x113400f83b906e6))) (q (q (w 0x12043e6803f0066 0x1fe401c80010fb6 0xfe00287fb001a 0x12e0b2816f04a9) (w 0x1f3401f805b006e 0x43ed80330902 0x1fec00687f90072 0x3fa006c01f000a)) (q (w 0x5ec444802d07de 0x2c00682e713c6 0x3c3d18007003e 0x6140c4865e800f) (w 0x3607b80628017 0x1fec3d180750fe5 0x11c455d87da801f 0x7e00182d711ce))))) (q (q (q (q (w 0x1c43ed83e103c9 0xc8c20e8003050a 0x804102880b04be 0x79c25f84c306be) (w 0x9cc03b8421110e 0x3ac191880b0b4e 0x170c39d801f0f1e 0x11c43ed401f85ae)) (q (w 0xce001870d14f6 0xc8c13684b104d5 0xcc047878e806f 0x25c39d85c3003e) (w 0x1442ae8186803f 0x6240c080d88067 0xfe0b7869e8073 0x4c00c801d0389))) (q (q (w 0x5e40ac84e28027 0x7628d87568033 0x19f4028c1ff08cd 0x54c0f340558aba) (w 0x166c1ae85df0ad2 0x20743a340658c0a 0xab41c6855301a6 0x12dc0b78651007e)) (q (w 0x143c026874680d3 0x157440e85c103da 0x13625b8a5b0b46 0x1c621585510af9) (w 0x13602683a50026 0x712039c0d30c75 0x25e2008c011002e 0xbdc19988870aca)))) (q (q (q (w 0xc8c2e28037058a 0x4600d8010802f 0x6e0aa854f05b1 0x9d4033806d0389) (w 0x37c0628220806f 0x1de31a879e80eb 0x1e3203cc0070fcd 0x26c203dc78b0002)) (q (w 0x168c05c83170ada 0x13140df801902ee 0x7ac26b401982f2 0x6203ec653118a) (w 0xbb425188f106e6 0x1e8c1fe873b0e1a 0x1fcc28980010fce 0x11d400cc7db0f9a))) (q (q (w 0x22e00c83c90103 0x183c0fb820d0025 0x22c040812e813b 0x8d43c5408b8032) (w 0x43c21e40b38c1e 0x239c014854700fa 0x1f7c2e682e70ca6 0xa92014c7d90f62)) (q (w 0x3f203ec2ff0cfe 0x1bb403781330432 0xd1c1a281230456 0xb1c06980ab025a) (w 0x2cc014854700fa 0xe4c289860f0b9a 0x1f243ee80810fb2 0x212037c0190116)))))) (q (q (q (q (q (w 0x1bc00c85cd08ea 0x153c555401980ae 0x2b4466807280af 0x1ce23b801880df) (w 0x20601680ff02f5 0x62039c07300f1 0x17ba00cc073090a 0x17342a384150946)) (q (w 0x23c41b9869480e7 0x9c1a6408b8946 0x3ac077800c815b 0x62426c80a5030a) (w 0x159c2158012814b 0x12dc52d85a300aa 0x1c2059c3e70c1e 0x1804065806b02ce))) (q (q (w 0x17040c285070b46 0x1ae30781890aba 0x440598027009d 0x9c035878d04c2) (w 0x640c483fd0166 0x9bc14b404f8022 0xf0401c813903ce 0x4426c80a902b2)) (q (w 0x9dc0ec406b8312 0x26401c8a5703ce 0x2a40ac83c107aa 0x6242e085f109b2) (w 0x1704008806b0066 0x13e02780190067 0x1ae00c818507ad 0x11d4038c04f0fb5)))) (q (q (q (w 0x20ec3e080648133 0x170425e83290786 0xa43cf88630c26 0x1c400c80110132) (w 0xcc027806b0f16 0xe0430240298032 0x194417f80d3071a 0xce2e18adb086a)) (q (w 0x235a027c1e30dd1 0x22413e406584de 0x304015406b84c2 0x6b2038c26103e2) (w 0x2a643e640898bda 0x145428c87f30133 0x2ee1bf80128173 0x1e3c00a84030695))) (q (q (w 0xc3c240bd87fa 0x30e075829a8183 0x1454000801f0fcd 0x1e8c04b86110fe6) (w 0x1cd204bc029017a 0x93c3f940bd864a 0x160c30589d70aa6 0x127c07f40c58ba2)) (q (w 0x2f2063c5eb0bd2 0x12c02f81a7004a 0x1b2401482ff0a96 0xa406287f5064a) (w 0x1f9c26285c305fe 0xa43f380b9012e 0x12c0d3405f800e 0x131406285e903ea))))) (q (q (q (q (w 0xa400087e70b86 0x2a6403c404b85d6 0x14643f980b98f9a 0x7a064c0290a2a) (w 0x12c02f401f8c22 0x43f3801f0f46 0x12e17f80970192 0x17e1a589230bd5)) (q (w 0x27bc1088377034d 0x17c16b82e705b6 0x9c2f280290be2 0x10ac2e885a70b26) (w 0x170c30285dd0026 0xbfc0fb860f096e 0x105402f40978096 0x27449b842b0ba2))) (q (q (w 0x183c01382ff097a 0x17e2e2833b0096 0x15041d5852500a1 0x146217860f0aba) (w 0x9c04b805f0f19 0x11d403f405f8096 0x17c04bc02700ff 0x23a405e405f8096)) (q (w 0xec2c58025112a 0x5bc32884f7034e 0x154c2ae83cb07ca 0x11d43f584bd14ce) (w 0xa4381860f05fe 0x12c013805f012e 0x168c2ee80ba804b 0x2cc30287cf0b26)))) (q (q (q (w 0xa400885c3096e 0xee28881f70c1e 0xec1e580510f95 0xa400885150a32) (w 0x170c25b899e8077 0x183c16040518c1e 0x9c01d802503d2 0x17e00882ff0096)) (q (w 0x5bc0d381f500e5 0xb3425e87650796 0x7a402880ad00be 0x9c307803b004a) (w 0xa400882ff0096 0xbb400a86fe804b 0x941a4834505ce 0x14600f87a28097))) (q (q (w 0x17e1eb8633038d 0x14401284030689 0xdd2028c0010fce 0x1574387407384c2) (w 0x25e25b860f0b36 0xbb404b805f1341 0xd1414e860f00d2 0x9401480510096)) (q (w 0x420a83448097 0x1fc012804b0676 0x3fa012c0510002 0x92025c1130e32) (w 0xcd43c840518192 0x9c01d80290a2a 0x150a034c051004a 0x2cc02f87cb085e))))))))) (q (q (q (q (q (q (q (w 0x144400880690aba 0xec30780290a32 0x1a60288025004e 0x14541e584730f9d) (w 0x17c02880250052 0x9c01d8069053a 0x96014802500a2 0x4dc0d083910771)) (q (w 0x26bc14c83ad07de 0x1344529823311ea 0x160c0ab403b85ce 0xec33780c7009e) (w 0x74c5298233045a 0x127c040403b85ce 0x1461fe820a809f 0x161c2c682670095))) (q (q (w 0x31c26280c48097 0x170c17f8301067a 0x12a034c7a30466 0xa9c20382670452) (w 0x1c0c034803f136e 0x8cc0b9816f0fea 0x1fcc3f3801f0f46 0xa402880250002)) (q (w 0xeb445e403f8192 0x58c1dc81a100b2 0x13c444404b816a 0xe3417381d30096) (w 0x146c34383830132 0x8cc11687f50f72 0x9427585f1001e 0xa400087e7007e)))) (q (q (q (w 0xb9c03481168097 0x94116801f0ca6 0xfc27585f1001e 0x1e3c01480010fce) (w 0x12fc4eb400f8096 0x3942a680130bba 0x3c2ae85e700be 0xa400087e70096)) (q (w 0x146405c400f807e 0x3e014803f001e 0x183c2ae83e70099 0x11d4007401f83ae) (w 0x1fac01d8020807f 0x940148027106a 0xa84007803f0796 0xfc07684330456))) (q (q (w 0x9401482390b9a 0x19f41e5403b801e 0x10cc01d85110a2a 0x173411c803f01da) (w 0x3c012822b0052 0x3e007802700fe 0x166c191801f0d31 0x7e30784b70aba)) (q (w 0x1bb2012c00f0fb5 0x2ac33385eb05c6 0xcec49b85d10e12 0x3c01280290c1e) (w 0x7600e80128077 0xee007803b0f15 0x1f2201fc4750049 0xfc3ec8393090a))))) (q (q (q (q (w 0x183c00784bd0ca2 0xfe01d8029004a 0x1f742ae805f14cd 0x3c01d829d007e) (w 0xee012860f0052 0x157430783e70039 0x1a1c1cf87db003b 0x145428c87dd0f92)) (q (w 0xee00780290076 0x184400189fb0065 0x1e7c01485f10a2a 0x79a019c00f0076) (w 0x1ac0808149042e 0x294408c85910b3a 0x4c260820d0e12 0x10a429682d10256))) (q (q (w 0x2b6c21a82ff01a6 0x1ec43ef80110006 0x3c01d879f0c22 0xfe014816f0a2a) (w 0xfc3e4839300f9 0x98456d87d903e2 0x145430880030066 0xec01280290f3e)) (q (w 0x3c3ee878b001e 0x9441c9806e8067 0x11d40ef835f0fb2 0x18440088863011e) (w 0x1e7c19185c50fba 0x7dc009842b002e 0xcc1ed832305ba 0x1e7c30887dd0a2a)))) (q (q (q (w 0x3c01d80250052 0x224c00f8090802f 0x440128017069e 0x3e007803b0f3e) (w 0x4dc4bd401788e2 0x9cc15a401f839a 0x96008813103ce 0xa623c84750ff1)) (q (w 0x201a019c01103cd 0x44098403b8022 0x12e00884ec807f 0x7ca026c01103f5) (w 0x44053404f8022 0x166008819280a3 0x6b2008c01100a9 0x17a2023c16b008e))) (q (q (w 0x1562e9887902e2 0x61415b80370019 0x1f8a006c5c90312 0x11fc3fc4037839e) (w 0xde01487ef006e 0x49a02bc3f100ad 0x17e21c84530c7a 0x3fa034c42d0025)) (q (w 0x12bc313406f8606 0xde243803680ff 0xdc01480070a45 0xde04a82848053) (w 0x236432481471339 0x50431e800907f2 0xa401683930a26 0x110c1e685b8811f)))))) (q (q (q (q (q (w 0xfbc03740918d3a 0x1f9c00b87fa80df 0x1c2c00b8716812b 0xbc41fb8036802f) (w 0x163c04f8090806f 0xaf433781d5078a 0x246227801b0066 0xaa204bc30703b5)) (q (w 0x98418583ad019a 0xf404b809a8133 0x29f41b288e91102 0x14ea01ec2e7060e) (w 0xe4c004814101ba 0x25e01485130c7a 0x19ec562811100a9 0x2431e8879011e))) (q (q (w 0x144c00083930282 0x15204dc2e70052 0x50431e808f0216 0xb9c01485130002) (w 0x174023864880ab 0x1464004823f003e 0x431e81410052 0x7e1c980290a32)) (q (w 0x7c0dc805d047d 0x431e81410012 0x261c980290a32 0x1f9200fc00b0f15) (w 0xd343d04047801e 0xde01b808080bb 0x3600680e715c9 0x2c052841700f2)))) (q (q (q (w 0x4d2005c5c904f2 0x4452d408182da 0xe404880408023 0x1b4c13085c709b2) (w 0xbc2e98169029e 0xe601487f5012a 0x1e8402e801b0101 0x12e4008401b8052)) (q (w 0x1a2c30780118846 0x1e3400d80b70fe2 0x1fa40c4800b090a 0xffa005c4750e06) (w 0x171c052878f0072 0x2e00580790fe6 0x4630780110039 0x2c00dc47f000d))) (q (q (w 0x9e420b800c803b 0x3601482cd003e 0x3c3f28703016d 0xa4013801d001a) (w 0x36005845d000e 0xec02b806d0391 0x12140b686190276 0x62400e800d010a)) (q (w 0x2c003845d0b9a 0x11fc1e5400d8052 0x2c22e8007001a 0x36275800b8052) (w 0x129a00ec47f00f1 0xfbc25784ad021e 0x21e415c83470a72 0xc1c17387030106))))) (q (q (q (q (w 0x26c02a865c803f 0x14c3f240398106 0x1f7c04b87c88077 0x1e41668027005e) (w 0x1c0c2e6803b0016 0xa4006801d0032 0xee2428078805f 0xefc03c402f805e)) (q (w 0xa4006801d0032 0x1c0c01c87c8801b 0x21424282e70fbe 0x17340058079004e) (w 0x2e006801d0052 0x18640b6832109b9 0x2e03c800b005e 0x2c006c01d076d))) (q (q (w 0x11c423a83fe8017 0x72005c00b0033 0x264016401d8032 0xef420f823a805b) (w 0x8c02d89330976 0x163c0158071087e 0x19bc33a83c5037a 0x174c2748261005a)) (q (w 0x1c0c0058073012e 0xae00c80788047 0xefc03d803d00b9 0xa400e800f0056) (w 0x41c164402d8032 0x1ac058887904b6 0x20c4011890f05e6 0x1f7c13081f10e06)))) (q (q (q (w 0x1ec0168001003e 0xac00783bf0016 0x7e014801d0032 0x3fa006c0190019) (w 0xdc08682e913a2 0xecc43c80bf094a 0xa2011c2f30016 0xac00c801d078e)) (q (w 0x7400787e50046 0x8e014800d0002 0x8c03b83db00f1 0xa400e801f0032) (w 0x186427e804a8057 0x1f7403c80e30642 0x2c38180090256 0x1dc3ef800f0fca))) (q (q (w 0x7400f80190046 0xac014800d0002 0x1f2401380788003 0x2c00085190f96) (w 0x600c8029003a 0x600080190075 0x190c11980890c41 0x99c05080db0062)) (q (w 0x155c43e82ad072e 0x50c2aa816f011a 0x2618385190e06 0x82005c00100c9) (w 0x11c42af400d8002 0x6423f80048033 0x6c23f8094800b 0x6c4a14005800a))))))) (q (q (q (q (q (q (w 0x1340214005800a 0x660c181a900c6 0x6e0e2806d0425 0x8ac0c68a750dd9) (w 0x6c03380ab0392 0xf040ac8179006a 0x1c24001879f09d6 0x77200ec001000a)) (q (w 0x7428a83070c0e 0x1f7c38180470e12 0x400280030f3e 0xc1c05580a2803b) (w 0x121c3f18047003a 0x1f7c3ed80030f3e 0x760008703000a 0xa5a00fc0010525))) (q (q (w 0x414a40218002 0xa600083c08047 0x9ba015c00104d9 0x40ae402d8002) (w 0xc60008454805f 0x88201bc00108b1 0x424640398002 0xf600084988077)) (q (w 0xe0a020c0010739 0x4072404b8002 0x15600080a880a7 0x5da02bc00107d1) (w 0x40ac405b8002 0xe000800280bb 0x14200ac0010029 0x401a40518002)))) (q (q (q (w 0x18e0008108806b 0x302032c00100e9 0x4061406b8002 0x174045870c8003) (w 0x34494854680db 0x2bc036848708ea 0xb400f802105ae 0x6c03381c900b2)) (q (w 0x13ac0028029006a 0x6e00e817900ba 0x1f343fa80090129 0x2423c87f88013) (w 0x1e400387a308ee 0x1c52004c0030036 0xb0c0cc401f9496 0x50c2ab855510fa))) (q (q (w 0xefc04285d3060e 0x173400780f1004e 0x292c2a3402182de 0x127c48485fc805b) (w 0x11940dd805f08ae 0x145c1c980d701aa 0x1f5403f896d100a 0x174c21c816f090e)) (q (w 0x145c04340598a46 0x145c1c9860f00fa 0x16424387d5101a 0x1400180210a46) (w 0x7400d800908ea 0x2c10480328013 0x153447a801306d6 0x154c20580530a92))))) (q (q (q (q (w 0x174c4ce8a6f0586 0x1fe43d18095060e 0x15400185e70b8e 0x1e4003813f09b2) (w 0x2400280290fe6 0x2552005c475000f 0x3c1df83c7082a 0x9c00580050006)) (q (w 0xb2005c007003a 0x146c008880d000a 0x200400e8475090e 0x2c00384870012) (w 0xc00584870f56 0x22b44aa4007800e 0x1c002878b0dfe 0x1e5a004c00700d6))) (q (q (w 0x243cc800f090e 0x1e00280070f1e 0x2600280030f3d 0x62005c0470fc5) (w 0xd40e2400f82f2 0x1c02e80290082 0x1c031805d001e 0x40818854801f)) (q (w 0x172c00a802b0052 0xbfc0004011800e 0x174c20180c68027 0x4423e89d10c5a) (w 0x11d40078007002a 0xd1c17680168033 0x172c00a800105fe 0x5e003845d0032)))) (q (q (q (w 0x4600b801f0021 0x66049842700d1 0x80c00c83430de9 0x1c5401882ed009a) (w 0xbc1cd8049008a 0x1440278837038a 0x104382800100ca 0x54007802b0052)) (q (w 0x4440680070b96 0x1c2e58013002e 0x46006800188f2 0x21e4116823300dd) (w 0x40c1a58083068e 0xac00280290016 0x2e0038015001e 0x10c158891f0329))) (q (q (w 0x8c01d80fd007e 0x9c382812d12ba 0x12c015802900f2 0x10e4000833b001e) (w 0x4400580070082 0x2b9c02683868003 0xe4017805b006e 0x24640308a37007e)) (q (w 0x1401484890082 0x14342df804b0056 0x6000852b000e 0x145403b40098012) (w 0x117400187a50f56 0x3c003804b000a 0xb5c20c40058002 0xbc05780310e02)))))) (q (w 0x3cc01e80250072 0x1400685cb00ae 0x400380290012 0x185400087a2800b) (w 0x1c00285bf0c96 0x6 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h15 h28 h44 h48 h58 h59 h62 h64 h76 h78 h79 h92 h108 h114 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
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
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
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
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4151,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R u37 Z1960 37),Z3258⟩,⟨(R Z349 u69 69),Z1305,(R u108 (R u76 Z2264 76) 108),Z3610⟩,⟨(R u79 Z660 79),Z1554,Z2639,(R Z3946 u78 78)⟩,⟨Z969,(R u114 Z1752 114),(R u120 Z2911 120),Z4047⟩⟩,⟨⟨Z35,(R u85 Z1167 85),(R (R Z2035 u48 48) u56 56),Z3319⟩,⟨(R u1 Z420 1),Z1353,Z2347,Z3665⟩,⟨Z777,(R u79 Z1585 79),(R u114 Z2677 114),Z3985⟩,⟨Z1001,Z1799,(R u121 Z2938 121),Z4069⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1215 120),(R u57 Z2080 57),Z3420⟩,⟨(R Z481 u12 12),(R u21 Z1452 21),(R u79 Z2424 79),Z3767⟩,⟨(R u85 (R u65 Z862 65) 85),Z1614,(R u101 (R u85 Z2736 85) 101),Z4006⟩,⟨(R Z1037 u92 92),(R u108 Z1849 108),(R u121 Z3036 121),Z4094⟩⟩,⟨⟨(R Z163 u12 12),(R u57 Z1239 57),Z2183,Z3496⟩,⟨(R u79 (R u76 Z543 76) 79),(R u62 Z1510 62),(R u114 Z2589 114),(R Z3896 u78 78)⟩,⟨(R u114 Z929 114),(R Z1658 u92 92),(R u120 Z2839 120),Z4027⟩,⟨(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z3150 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4160,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1129,(R u37 Z1971 37),Z3262⟩,⟨(R Z376 u136 136),(R (R Z1313 u58 58) u154 154),(R u108 (R u76 Z2269 76) 108),Z3632⟩,⟨Z681,Z1562,Z2643,(R Z3950 u78 78)⟩,⟨Z979,(R u114 Z1758 114),(R u57 Z2926 57),Z4053⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1171 85),(R u120 Z2049 120),Z3323⟩,⟨(R u65 Z441 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2379 u78 78) u126 126),Z3690⟩,⟨(R u79 (R u76 Z808 76) 79),(R u79 Z1589 79),Z2683,Z3990⟩,⟨(R Z1012 u148 148),Z1812,(R u121 Z2943 121),Z4074⟩⟩,⟨⟨(R u65 Z126 65),Z1219,(R u121 Z2102 121),Z3428⟩,⟨Z495,(R Z1470 u157 157),Z2429,Z3810⟩,⟨Z883,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2753,Z4012⟩,⟨(R Z1041 u92 92),(R u37 Z1873 37),(R u121 Z3040 121),Z4103⟩⟩,⟨⟨(R u76 Z176 76),(R u57 Z1251 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3506⟩,⟨(R u76 Z547 76),Z1514,(R u114 Z2593 114),Z3905⟩,⟨Z942,(R u37 (R u1 Z1678 1) 37),Z2850,Z4033⟩,⟨Z1076,(R u37 Z1910 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1140 21),(R Z1983 u167 167),(R u120 Z3299 120)⟩,⟨Z401,(R Z1335 u92 92),(R u37 Z2287 37),Z3641⟩,⟨Z690,(R Z1576 u15 15),Z2647,(R Z3955 u78 78)⟩,⟨Z983,Z1771,(R u121 Z2930 121),Z4058⟩⟩,⟨⟨(R u65 Z68 65),Z1190,(R u120 Z2056 120),Z3328⟩,⟨Z465,(R Z1388 u92 92),(R (R Z2404 u15 15) u48 48),Z3742⟩,⟨(R u76 Z820 76),(R u79 Z1596 79),(R u114 Z2688 114),Z3995⟩,⟨Z1016,Z1821,(R u121 Z2976 121),Z4081⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1223 120),Z2135,Z3471⟩,⟨Z505,(R u85 Z1482 85),(R u108 Z2480 108),Z3817⟩,⟨(R Z908 u50 50),Z1646,(R u120 Z2795 120),Z4018⟩,⟨(R u21 Z1050 21),(R u37 (R Z1888 u5 5) 37),Z3105,Z4108⟩⟩,⟨⟨(R u76 Z185 76),(R u121 Z1271 121),(R u108 (R u76 Z2253 76) 108),Z3522⟩,⟨(R u79 Z555 79),(R u62 Z1518 62),Z2610,(R Z3909 u48 48)⟩,⟨Z946,(R u101 (R u65 Z1704 65) 101),(R u120 Z2890 120),Z4037⟩,⟨(R u21 Z1081 21),(R u101 Z1932 101),Z3211,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1156 85),(R u101 Z1997 101),(R u120 Z3310 120)⟩,⟨Z406,Z1339,(R u62 Z2335 62),Z3649⟩,⟨(R u79 Z773 79),Z1580,Z2667,Z3981⟩,⟨Z989,Z1782,(R u121 Z2934 121),Z4064⟩⟩,⟨⟨(R u1 Z90 1),Z1199,(R u57 Z2067 57),Z3372⟩,⟨Z477,(R Z1392 u92 92),Z2416,Z3755⟩,⟨(R u21 (R u1 Z836 1) 21),Z1601,(R u37 (R u21 Z2710 21) 37),(R Z3999 u48 48)⟩,⟨Z1025,(R (R Z1842 u44 44) u164 164),(R u121 Z3026 121),(R Z4085 u48 48)⟩⟩,⟨⟨Z151,(R u120 Z1227 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3489⟩,⟨(R (R Z533 u12 12) u15 15),Z1501,(R u121 (R u114 Z2516 114) 121),Z3825⟩,⟨(R u114 Z924 114),(R Z1654 u92 92),(R Z2829 u56 56),Z4022⟩,⟨(R u85 Z1061 85),(R u101 Z1895 101),(R u57 Z3117 57),Z4114⟩⟩,⟨⟨(R u79 Z331 79),Z1288,(R u108 (R u76 Z2259 76) 108),Z3559⟩,⟨(R u108 (R u76 Z604 76) 108),Z1537,(R (R Z2618 u59 59) u179 179),(R Z3942 u78 78)⟩,⟨Z959,Z1727,(R u120 Z2907 120),(R Z4041 u48 48)⟩,⟨(R u85 Z1103 85),(R u101 Z1937 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4138 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4153,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1110 85),(R u37 Z1961 37),Z3259⟩,⟨Z353,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 (R u76 Z2265 76) 108),Z3611⟩,⟨(R (R Z669 u69 69) u78 78),Z1557,Z2640,(R Z3947 u78 78)⟩,⟨Z970,(R u114 Z1754 114),(R u57 Z2923 57),Z4049⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1168 85),(R u120 Z2045 120),Z3320⟩,⟨(R Z429 u137 137),Z1355,(R u62 Z2348 62),Z3668⟩,⟨Z791,Z1586,(R u120 Z2678 120),Z3986⟩,⟨Z1002,Z1801,(R u121 Z2939 121),(R Z4070 u48 48)⟩⟩,⟨⟨(R u65 Z116 65),Z1216,Z2086,Z3424⟩,⟨(R Z483 u12 12),(R u21 Z1458 21),Z2425,Z3769⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1627 u28 28) u160 160),(R u101 (R u85 Z2742 85) 101),Z4007⟩,⟨Z1038,(R u108 Z1852 108),(R u121 Z3037 121),Z4098⟩⟩,⟨⟨(R Z165 u12 12),(R u57 Z1242 57),Z2188,Z3500⟩,⟨(R u79 (R u76 Z544 76) 79),Z1511,(R u114 Z2590 114),Z3898⟩,⟨Z930,(R u37 (R u1 Z1666 1) 37),(R u120 Z2840 120),Z4028⟩,⟨(R u85 Z1069 85),(R u37 Z1906 37),(R u62 Z3166 62),Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4161,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1130 21),(R u37 Z1972 37),Z3263⟩,⟨(R Z377 u136 136),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u108 Z2270 108),Z3633⟩,⟨Z683,Z1566,Z2644,(R Z3951 u78 78)⟩,⟨Z980,Z1760,(R u57 Z2927 57),Z4054⟩⟩,⟨⟨(R u1 Z44 1),Z1182,(R u120 Z2051 120),Z3325⟩,⟨(R u65 Z447 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2382,Z3694⟩,⟨(R u79 (R u76 Z809 76) 79),(R u79 Z1591 79),(R u120 (R u114 Z2684 114) 120),Z3992⟩,⟨(R (R Z1013 u28 28) u148 148),Z1813,(R u121 Z2944 121),Z4076⟩⟩,⟨⟨(R u65 Z127 65),Z1220,(R u121 Z2109 121),Z3430⟩,⟨(R u76 Z499 76),(R u85 Z1475 85),(R u108 Z2466 108),Z3811⟩,⟨Z894,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2776 u50 50) u56 56),Z4015⟩,⟨(R u21 Z1044 21),(R u37 Z1875 37),(R u121 Z3041 121),Z4104⟩⟩,⟨⟨(R u76 Z178 76),Z1256,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3517⟩,⟨(R u76 Z548 76),(R u62 Z1515 62),Z2594,Z3906⟩,⟨Z943,(R u101 (R u65 Z1692 65) 101),Z2858,Z4034⟩,⟨(R u21 Z1077 21),(R u37 Z1911 37),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1142 21),(R u101 Z1985 101),Z3300⟩,⟨Z402,(R Z1336 u92 92),(R u37 Z2290 37),Z3642⟩,⟨(R Z695 u142 142),(R Z1577 u15 15),Z2655,(R Z3956 u78 78)⟩,⟨Z984,Z1773,(R u121 Z2931 121),Z4059⟩⟩,⟨⟨(R u65 Z70 65),Z1193,(R u120 Z2057 120),Z3351⟩,⟨Z466,(R Z1389 u92 92),(R (R Z2406 u15 15) u48 48),Z3752⟩,⟨(R u76 Z821 76),Z1597,(R u114 Z2689 114),Z3996⟩,⟨Z1018,Z1822,(R u121 (R u114 Z2980 114) 121),Z4082⟩⟩,⟨⟨Z139,(R u120 Z1224 120),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3473⟩,⟨Z512,(R u85 Z1487 85),Z2485,Z3820⟩,⟨Z920,Z1647,Z2806,Z4019⟩,⟨(R u21 Z1057 21),(R u101 Z1889 101),(R u62 (R u57 Z3106 57) 62),Z4109⟩⟩,⟨⟨(R u76 Z187 76),(R u121 Z1274 121),(R u108 Z2254 108),Z3524⟩,⟨(R u79 Z557 79),(R u62 Z1519 62),Z2613,Z3913⟩,⟨Z954,Z1712,(R u120 Z2901 120),Z4038⟩,⟨(R u21 Z1082 21),(R u101 Z1934 101),Z3227,(R Z4134 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1157 85),(R u101 Z2000 101),(R Z3313 u126 126)⟩,⟨(R u1 Z408 1),(R Z1340 u92 92),Z2336,Z3651⟩,⟨(R u79 Z774 79),(R u79 Z1582 79),(R u120 (R u114 Z2674 114) 120),Z3982⟩,⟨Z990,Z1785,(R u121 Z2935 121),Z4066⟩⟩,⟨⟨(R u1 Z92 1),(R Z1206 u56 56),(R u57 Z2070 57),Z3375⟩,⟨Z478,Z1393,(R u79 Z2417 79),Z3756⟩,⟨(R u21 (R u1 Z842 1) 21),Z1606,(R u37 (R u21 Z2716 21) 37),(R Z4000 u48 48)⟩,⟨Z1027,(R (R Z1843 u44 44) u164 164),(R u121 Z3027 121),(R Z4086 u48 48)⟩⟩,⟨⟨Z157,(R u120 Z1228 120),Z2168,Z3491⟩,⟨(R (R Z534 u12 12) u15 15),(R u62 Z1504 62),(R u114 Z2571 114),Z3854⟩,⟨(R u114 Z925 114),(R Z1655 u92 92),(R Z2830 u56 56),Z4023⟩,⟨(R u85 Z1064 85),(R u101 Z1896 101),(R u57 Z3118 57),(R Z4115 u48 48)⟩⟩,⟨⟨(R u79 Z334 79),Z1293,(R u108 Z2260 108),Z3560⟩,⟨(R u108 (R u76 Z606 76) 108),(R (R Z1550 u78 78) u126 126),(R (R Z2619 u59 59) u179 179),(R Z3943 u78 78)⟩,⟨Z962,(R Z1735 u50 50),(R u120 Z2908 120),Z4043⟩,⟨(R u85 Z1104 85),(R u101 Z1938 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4140 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4156,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1111 85),(R u37 Z1969 37),Z3260⟩,⟨Z370,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u108 (R u76 Z2267 76) 108),Z3612⟩,⟨Z677,Z1558,Z2641,(R Z3948 u78 78)⟩,⟨Z971,(R u114 Z1755 114),(R u57 Z2924 57),Z4050⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1169 85),Z2046,Z3321⟩,⟨(R u65 Z434 65),Z1358,(R u62 Z2349 62),Z3670⟩,⟨(R (R (R Z799 u12 12) u15 15) u48 48),(R u79 Z1587 79),(R u120 Z2679 120),Z3987⟩,⟨(R (R Z1010 u28 28) u148 148),Z1808,(R u121 Z2940 121),Z4072⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1217 120),(R u121 Z2096 121),Z3425⟩,⟨(R u76 Z488 76),(R u21 Z1461 21),(R u79 Z2427 79),Z3773⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u101 (R u85 Z2745 85) 101),Z4008⟩,⟨(R Z1039 u92 92),(R u108 Z1853 108),(R u121 Z3038 121),Z4101⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1245 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3501⟩,⟨(R u79 (R u76 Z545 76) 79),Z1512,(R u114 Z2591 114),Z3899⟩,⟨Z936,(R u37 (R u1 Z1672 1) 37),(R u120 Z2841 120),Z4029⟩,⟨(R u85 Z1073 85),(R u37 Z1907 37),(R u62 Z3168 62),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4166,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1131 21),(R u37 Z1973 37),(R u120 Z3295 120)⟩,⟨Z385,Z1322,(R u37 Z2278 37),Z3635⟩,⟨Z684,Z1571,Z2645,(R (R Z3952 u48 48) u78 78)⟩,⟨Z981,Z1765,(R u57 Z2928 57),Z4055⟩⟩,⟨⟨(R u1 Z45 1),Z1187,(R u120 Z2053 120),Z3326⟩,⟨Z455,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2394,Z3701⟩,⟨(R u79 (R u76 Z810 76) 79),Z1592,(R u120 (R u114 Z2685 114) 120),Z3993⟩,⟨(R (R Z1014 u28 28) u148 148),Z1814,(R u121 Z2945 121),Z4078⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1221 120),Z2112,Z3469⟩,⟨(R u76 Z500 76),(R u85 Z1478 85),(R u108 Z2467 108),Z3813⟩,⟨Z897,Z1634,(R u120 (R u114 Z2791 114) 120),Z4016⟩,⟨(R u21 Z1046 21),(R u37 Z1879 37),Z3052,(R Z4105 u48 48)⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1265 121),(R u108 Z2201 108),Z3519⟩,⟨(R u79 Z550 79),(R u62 Z1516 62),Z2606,Z3907⟩,⟨Z944,(R u101 (R u65 Z1698 65) 101),(R u120 Z2887 120),Z4035⟩,⟨(R u21 Z1078 21),(R u37 Z1912 37),(R (R u62 (R Z3183 u58 58) 62) u190 190),Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1144 21),(R u101 Z1995 101),(R u120 Z3307 120)⟩,⟨Z404,(R Z1337 u92 92),(R Z2299 u173 173),Z3645⟩,⟨(R u79 Z771 79),(R Z1578 u15 15),Z2656,(R Z3958 u78 78)⟩,⟨Z985,Z1774,(R u121 Z2932 121),Z4060⟩⟩,⟨⟨(R u65 Z71 65),Z1194,Z2059,Z3352⟩,⟨Z469,(R Z1390 u92 92),Z2411,Z3753⟩,⟨(R u76 Z822 76),(R u79 Z1598 79),(R u120 Z2692 120),Z3997⟩,⟨Z1021,(R (R Z1839 u44 44) u164 164),(R u121 (R u114 Z2981 114) 121),Z4083⟩⟩,⟨⟨Z141,Z1225,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3475⟩,⟨Z528,(R u85 Z1488 85),Z2488,Z3823⟩,⟨(R u114 Z922 114),Z1648,Z2823,Z4020⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1890 101),(R u62 (R u57 Z3111 57) 62),Z4111⟩⟩,⟨⟨(R Z272 u5 5),(R u121 Z1277 121),(R u108 (R u76 Z2256 76) 108),Z3525⟩,⟨(R u108 (R u76 Z598 76) 108),(R u62 Z1520 62),(R (R Z2615 u59 59) u179 179),Z3915⟩,⟨Z955,Z1723,(R u120 Z2903 120),Z4039⟩,⟨(R u21 Z1083 21),(R u101 Z1935 101),Z3231,(R Z4135 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1159 85),Z2011,Z3317⟩,⟨(R u1 Z414 1),Z1341,(R u62 Z2339 62),Z3661⟩,⟨(R u79 Z775 79),Z1583,(R u114 Z2675 114),Z3983⟩,⟨Z992,Z1788,(R u121 Z2936 121),Z4067⟩⟩,⟨⟨(R u1 Z102 1),Z1213,(R u57 Z2074 57),Z3412⟩,⟨Z479,Z1447,(R u79 Z2418 79),Z3757⟩,⟨(R u21 (R u1 Z847 1) 21),Z1608,(R u37 (R u21 Z2719 21) 37),Z4003⟩,⟨Z1034,(R (R Z1844 u44 44) u164 164),(R u121 Z3028 121),Z4089⟩⟩,⟨⟨Z160,Z1229,Z2170,Z3493⟩,⟨(R u79 (R u76 Z539 76) 79),Z1506,(R u114 Z2583 114),Z3866⟩,⟨(R u114 Z927 114),Z1656,(R u120 Z2837 120),Z4024⟩,⟨(R u85 Z1065 85),(R u101 Z1898 101),(R u121 Z3143 121),Z4117⟩⟩,⟨⟨(R u79 Z335 79),Z1294,(R u108 Z2261 108),Z3606⟩,⟨(R (R u76 Z612 76) u92 92),(R (R Z1551 u78 78) u126 126),Z2627,(R Z3944 u78 78)⟩,⟨Z967,(R Z1737 u50 50),(R u120 Z2909 120),Z4044⟩,⟨(R u85 Z1105 85),(R u101 Z1941 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4157,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1112 85),(R u37 Z1970 37),Z3261⟩,⟨Z373,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u108 (R u76 Z2268 76) 108),Z3613⟩,⟨Z678,Z1560,Z2642,(R Z3949 u78 78)⟩,⟨Z972,(R u114 Z1757 114),(R u57 Z2925 57),Z4052⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1170 85),(R u120 Z2047 120),Z3322⟩,⟨(R u65 Z437 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2351 u48 48),Z3689⟩,⟨(R (R (R Z800 u12 12) u15 15) u48 48),Z1588,(R u120 Z2680 120),Z3988⟩,⟨(R (R Z1011 u28 28) u148 148),Z1811,(R u121 Z2941 121),Z4073⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1218 120),(R u121 Z2100 121),Z3427⟩,⟨(R u76 Z489 76),(R u21 Z1462 21),(R u79 Z2428 79),Z3774⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u101 (R u85 Z2746 85) 101),Z4011⟩,⟨(R Z1040 u92 92),(R u108 Z1855 108),(R u121 Z3039 121),Z4102⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1248 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3505⟩,⟨(R u76 Z546 76),(R u62 Z1513 62),(R u114 Z2592 114),Z3903⟩,⟨Z941,(R u37 (R u1 Z1677 1) 37),Z2849,Z4031⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1908 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R Z4124 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1133 21),(R u37 Z1974 37),(R u120 Z3298 120)⟩,⟨Z400,Z1334,(R u37 Z2284 37),Z3639⟩,⟨Z687,(R Z1574 u15 15),Z2646,(R Z3954 u78 78)⟩,⟨Z982,Z1770,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4056 u48 48)⟩⟩,⟨⟨(R u65 Z65 65),Z1188,(R u120 Z2054 120),Z3327⟩,⟨Z459,Z1384,Z2399,Z3703⟩,⟨(R u79 Z813 79),(R u79 Z1595 79),(R u120 (R u114 Z2686 114) 120),Z3994⟩,⟨(R (R Z1015 u28 28) u148 148),Z1818,(R u121 (R u114 Z2974 114) 121),Z4080⟩⟩,⟨⟨(R u65 Z129 65),Z1222,Z2117,Z3470⟩,⟨(R u76 Z501 76),(R u85 Z1481 85),(R u108 Z2468 108),Z3816⟩,⟨(R Z906 u50 50),Z1641,(R u120 (R u114 Z2792 114) 120),Z4017⟩,⟨(R u21 Z1049 21),(R u37 Z1885 37),(R Z3100 u92 92),Z4107⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1268 121),Z2222,Z3521⟩,⟨Z554,Z1517,Z2607,Z3908⟩,⟨Z945,(R u101 (R u65 Z1703 65) 101),(R u120 Z2889 120),Z4036⟩,⟨(R u21 Z1080 21),(R u37 Z1913 37),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1154 u151 151),(R u101 Z1996 101),(R u120 Z3308 120)⟩,⟨Z405,(R Z1338 u92 92),Z2329,Z3647⟩,⟨(R u79 Z772 79),(R Z1579 u15 15),Z2657,(R Z3960 u78 78)⟩,⟨Z988,Z1775,(R u121 Z2933 121),Z4062⟩⟩,⟨⟨Z88,Z1196,Z2064,Z3359⟩,⟨Z476,(R Z1391 u92 92),Z2414,Z3754⟩,⟨Z830,(R u79 Z1599 79),Z2700,Z3998⟩,⟨Z1022,(R (R Z1840 u44 44) u164 164),(R u121 Z2982 121),Z4084⟩⟩,⟨⟨Z147,(R u120 Z1226 120),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3488⟩,⟨Z532,Z1500,(R Z2511 u50 50),Z3824⟩,⟨Z923,(R Z1653 u92 92),Z2824,Z4021⟩,⟨(R u85 Z1060 85),(R u101 Z1892 101),(R u62 (R u57 Z3112 57) 62),Z4113⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u121 Z1280 121),(R u108 (R u76 Z2258 76) 108),Z3545⟩,⟨(R u108 (R u76 Z600 76) 108),Z1527,(R (R Z2616 u59 59) u179 179),(R Z3941 u78 78)⟩,⟨Z956,Z1725,(R u120 Z2906 120),Z4040⟩,⟨(R u21 Z1085 21),(R u101 Z1936 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4136 u48 48)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1166 85),Z2024,Z3318⟩,⟨(R u1 Z415 1),Z1352,(R u62 Z2346 62),Z3663⟩,⟨(R u79 Z776 79),Z1584,(R u114 Z2676 114),Z3984⟩,⟨Z995,Z1797,(R u121 Z2937 121),Z4068⟩⟩,⟨⟨(R u1 Z103 1),Z1214,(R u57 Z2076 57),Z3417⟩,⟨(R Z480 u12 12),(R u21 Z1449 21),Z2420,Z3765⟩,⟨(R u21 (R u1 Z849 1) 21),Z1609,(R u37 (R u21 Z2720 21) 37),Z4004⟩,⟨(R Z1036 u92 92),Z1845,(R u121 Z3029 121),Z4092⟩⟩,⟨⟨(R Z162 u12 12),Z1235,Z2181,Z3495⟩,⟨(R u76 Z541 76),(R u62 Z1507 62),(R u114 Z2588 114),Z3868⟩,⟨(R u114 Z928 114),(R Z1657 u92 92),(R u120 Z2838 120),(R Z4025 u48 48)⟩,⟨(R u85 Z1066 85),(R u101 Z1901 101),(R u121 Z3144 121),Z4118⟩⟩,⟨⟨(R u79 Z344 79),Z1296,(R u108 (R u76 Z2262 76) 108),Z3608⟩,⟨(R u79 Z656 79),Z1553,Z2630,(R Z3945 u78 78)⟩,⟨Z968,(R u114 Z1750 114),(R u120 Z2910 120),Z4045⟩,⟨(R u85 Z1106 85),(R u37 Z1959 37),Z3247,Z4149⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
