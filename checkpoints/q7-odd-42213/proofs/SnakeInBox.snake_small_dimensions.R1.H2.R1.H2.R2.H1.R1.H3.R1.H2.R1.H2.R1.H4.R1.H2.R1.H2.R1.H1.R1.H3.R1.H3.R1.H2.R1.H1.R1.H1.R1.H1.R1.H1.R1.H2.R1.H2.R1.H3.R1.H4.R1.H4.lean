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
private def s2613628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067638165556) (lf 57349) (lf 57349)) (lf 1044931881915957384) (lf 468418346611163144) (lf 17248886961)) (node (node (lf 9740205138888510980100) (lf 15772336214) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106114751783057) (lf 14027432081) (lf 69827243532351)) (node (lf 14295670933) (lf 12819325083) (lf 6241820701) (lf 3260715)) (node (lf 1351843) (lf 292768064666468384) (lf 9076870068535266164902) (lf 109960827043856))) (node (node (node (lf 1597575) (lf 116560447045686) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 1679555) (lf 2007267)) (node (lf 9887797121270329483268) (lf 3691405331) (lf 1744981) (lf 9408965512754617893054)) (node (lf 14429905047) (lf 4362575917) (lf 140202699612375) (lf 3178821)) (node (lf 11342749829) (lf 1153027620096835744) (lf 128108608430249) (lf 14227767324))) (node (node (node (lf 10000375941) (lf 139650862661696) (lf 10000375941) (lf 10000375941)) (lf 15906218125) (lf 7315496973) (lf 2007253)) (node (lf 6493974569610265067656) (lf 32988905898004) (lf 51682885550102) (lf 3178761)) (node (lf 14698111123) (lf 35738356211759) (lf 1859683) (lf 3178833)) (node (lf 88859811120685952352403462) (lf 13758963909) (lf 1925347) (lf 1597475))) (node (node (node (lf 11208302727) (lf 17047249022) (lf 11208302727) (lf 11208302727)) (lf 12819226767) (lf 14027448519) (lf 1040507)) (node (lf 1220629) (lf 1107989974220161190) (lf 1794139) (lf 3178785)) (node (lf 999903581216882830) (lf 140200686117047) (lf 56631493189671) (lf 3244399)) (node (lf 57727112241189) (lf 98531217785703672605851654) (lf 16040911023) (lf 16644333688)))) (node (node (node (node (lf 155655) (lf 109963242962996) (lf 155655) (lf 155655)) (lf 385059) (lf 15638012103) (lf 1153052362329948336)) (node (node (lf 110510650499207) (lf 15772467302) (lf 110510650499207) (lf 110510650499207)) (lf 106114751766673) (lf 5839167571) (lf 69827176415294)) (node (lf 47832446984211) (lf 9224227824150620029082) (lf 6241820749) (lf 3211569)) (node (lf 1351717) (lf 35738154827808) (lf 66527500754985) (lf 15771762704))) (node (node (node (lf 1089541) (lf 15772074038) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 1794255) (lf 2023651)) (node (lf 112711552835717) (lf 12550856883) (lf 50583239802900) (lf 17249018049)) (node (lf 12282159239) (lf 4094074909) (lf 14967038159) (lf 3342661)) (node (lf 6641602578041397330052) (lf 680003) (lf 16712016073) (lf 1925148))) (node (node (node (lf 13221666949) (lf 14228676692) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 13758931085) (lf 16712130791)) (node (lf 7674638256168252833928) (lf 1098977826827436180) (lf 122609976533143) (lf 3178765)) (node (lf 33537319477269) (lf 69823216672815) (lf 15637979301) (lf 3318163)) (node (lf 100616656707719) (lf 117111747289221) (lf 1639370194860736556) (lf 13423108168))) (node (node (node (lf 11208417415) (lf 13422649416) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 14966972559) (lf 8523833403)) (node (lf 29139004465157) (lf 9076653868811560468630) (lf 4501428942933745877018) (lf 3178789)) (node (lf 4362346525) (lf 12819325111) (lf 468430992672604198) (lf 3252619)) (node (lf 216195324652584968) (lf 127007083520135) (lf 140203773452463) (lf 100066832859176)))) (node (node (node (node (lf 548883) (lf 12080472116) (lf 548883) (lf 548883)) (lf 1417379) (lf 8560226109437932765320) (lf 1007699)) (node (node (lf 11342520453) (lf 16644923512) (lf 11342520453) (lf 11342520453)) (lf 12953460905) (lf 5839151123) (lf 141304358953199)) (node (lf 1237139) (lf 4362575931) (lf 6376087639) (lf 3244349)) (node (lf 29140078338053) (lf 106115557105825) (lf 1908967) (lf 1335324))) (node (node (node (lf 2483200005) (lf 13087801408) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 1053962173398220994) (lf 2056403)) (node (lf 11745239183) (lf 1482805) (lf 14295802005) (lf 3195139)) (node (lf 1319063) (lf 106115557138605) (lf 6376104017) (lf 3260743)) (node (lf 56628003282983) (lf 1728707) (lf 15638012073) (lf 11275624488))) (node (node (node (lf 1543577607) (lf 15436636262) (lf 1543577607) (lf 1543577607)) (lf 4228243471) (lf 6376005711) (lf 17114783959)) (node (lf 5570207763) (lf 34638307680279) (lf 1761493) (lf 3293461)) (node (lf 14966595735) (lf 11732696719620923932718) (lf 1062977070576468132) (lf 3342691)) (node (lf 127005875364007) (lf 1630279) (lf 15906480301) (lf 14362632278))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 35737416605737) (lf 5436465169) (lf 1144052309766652090)) (node (lf 10182836931262867980292) (lf 4228341811) (lf 9224371956933029675162) (lf 3326245)) (node (lf 1581217) (lf 140200551833775) (lf 128108608413863) (lf 9663963152)) (node (lf 468400752277356552) (lf 8486430125394151096454) (lf 16040960209) (lf 109962437656616)))) (node (node (node (node (lf 1335429) (lf 105565330604086) (lf 1335429) (lf 1335429)) (lf 1925295) (lf 647235) (lf 679987)) (node (lf 110512261177481) (lf 3691421747) (lf 14698602707) (lf 9445881521099734106302)) (node (lf 1499287) (lf 35738221977645) (lf 8523604047) (lf 3277119)) (node (lf 95119098552453) (lf 1153027620231151792) (lf 16712016103) (lf 12885426204))) (node (node (node (lf 9463472261) (lf 126456722931776) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 7315529805) (lf 1728691)) (node (lf 44533509398541) (lf 32988906012708) (lf 52232641372183) (lf 3293443)) (node (lf 87970997764232) (lf 105565801316524) (lf 51683221176352) (lf 3195211)) (node (lf 56628540203047) (lf 42336097181701) (lf 876643) (lf 12215148598))) (node (node (node (lf 4764917767) (lf 1925315) (lf 4764917767) (lf 4764917767)) (lf 16040468655) (lf 5302181903) (lf 16577650871)) (node (lf 14161207443) (lf 30239925518358) (lf 1745097) (lf 3277079)) (node (lf 999887088542466190) (lf 12953575611) (lf 1892455) (lf 3309933)) (node (lf 8486322024707295297670) (lf 47833655336967) (lf 13503516619794991923246) (lf 1925155))) (node (node (node (lf 40133315338245) (lf 136353669906516) (lf 40133315338245) (lf 40133315338245)) (lf 11215841098488869093392) (lf 12396576851988690042896) (lf 8188035132)) (node (lf 14295408787) (lf 12685107379) (lf 6241869853) (lf 3326247)) (node (lf 303139) (lf 1581121) (lf 9076870068535266394310) (lf 100065222246416)) (node (lf 792726454291169416) (lf 40136939708425) (lf 17248919785) (lf 11275165736))))) (node (node (node (node (node (lf 155653) (lf 105565196386356) (lf 155653) (lf 155653)) (lf 1044931881915941000) (lf 468418346611146760) (lf 1153052362330144976)) (node (node (lf 9740205152082650513412) (lf 136353804124246) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 12953460911) (lf 14027399313) (lf 69826438225983)) (node (lf 117110136283269) (lf 16845889723) (lf 761933) (lf 3309867)) (node (lf 1368227) (lf 35738289143856) (lf 9076870067985174806694) (lf 116557896908816))) (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 1794253) (lf 2007251)) (node (lf 95117487743109) (lf 12282405043) (lf 46734814781461) (lf 17249067257)) (node (lf 12282159251) (lf 4362575901) (lf 14967070935) (lf 3195205)) (node (lf 12148121765) (lf 1597507) (lf 2040041) (lf 14362001436))) (node (node (node (lf 11074117765) (lf 13422362691) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488437388) (lf 14027432133) (lf 2007221)) (node (lf 7674638247921714299016) (lf 846776247694688404) (lf 14967038151) (lf 3211529)) (node (lf 14698373275) (lf 69823350956087) (lf 13060772241828601151522) (lf 3293521)) (node (lf 100617059377319) (lf 14295834821) (lf 2056427) (lf 1335363))) (node (node (node (lf 13355786375) (lf 116561655005256) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 14966972615) (lf 1007707)) (node (lf 29139004465171) (lf 1107989974220161174) (lf 6376104027) (lf 3211553)) (node (lf 1318945) (lf 12953575599) (lf 61029808136231) (lf 3260783)) (node (lf 26940786663433) (lf 98531217821735768159698950) (lf 17114718415) (lf 17046683683)))) (node (node (node (node (lf 286727) (lf 116560312827956) (lf 286727) (lf 286727)) (lf 483375) (lf 13490512009) (lf 1153052362061512880)) (node (node (lf 11342520455) (lf 136354877866086) (lf 11342520455) (lf 11342520455)) (lf 12953460909) (lf 6107603027) (lf 69826371108926)) (node (lf 47832446984199) (lf 1548349) (lf 6241820701) (lf 3309873)) (node (lf 29140078370853) (lf 106115691421873) (lf 57731273269289) (lf 136349106503696))) (node (node (node (lf 1409359877) (lf 136351656640566) (lf 1409359877) (lf 1409359877)) (lf 3020201997) (lf 1925327) (lf 2023635)) (node (lf 112161729912964) (lf 12282388627) (lf 46734747664404) (lf 141304291852480)) (node (lf 14429905047) (lf 4094009373) (lf 17114587351) (lf 3162439)) (node (lf 1368103) (lf 811075) (lf 16712016041) (lf 16643981340))) (node (node (node (lf 13221798021) (lf 14362001475) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 15906480269) (lf 16712130775)) (node (lf 1204243) (lf 9002857884217955877012) (lf 9076798001593970114710) (lf 3178773)) (node (lf 51129505521685) (lf 11732417495893935570990) (lf 15906414757) (lf 3342687)) (node (lf 127005875314855) (lf 13758931077) (lf 1941709) (lf 14227767331))) (node (node (node (lf 13355901063) (lf 15772221512) (lf 13355901063) (lf 13355901063)) (lf 35737416622121) (lf 16040714383) (lf 17114816731)) (node (lf 46731190509573) (lf 4228358203) (lf 14967070875) (lf 3227941)) (node (lf 4362346513) (lf 140200551866551) (lf 495453140528185382) (lf 3187075)) (node (lf 468400752277372964) (lf 127008023109831) (lf 9372022478413690945710) (lf 105564391079976)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772057652) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532077) (lf 647245) (lf 1007667)) (node (node (lf 110512261111941) (lf 17046683755) (lf 110512261111941) (lf 110512261111941)) (lf 11879653521) (lf 14430150867) (lf 140204578824415)) (node (lf 12282159251) (lf 33539064504349) (lf 8523604059) (lf 3162431)) (node (lf 10773096719422698307588) (lf 141300197728433) (lf 16712016103) (lf 11274616860))) (node (node (node (lf 4630683653) (lf 109964048269376) (lf 4630683653) (lf 4630683653)) (lf 11879686309) (lf 1679437) (lf 2056371)) (node (lf 13892722831) (lf 33538661834773) (lf 9003002017000365523092) (lf 3227907)) (node (lf 1237129) (lf 105565801365684) (lf 6376103969) (lf 3293511)) (node (lf 30239321546759) (lf 1859779) (lf 1925227) (lf 12080021539))) (node (node (node (lf 2617319431) (lf 876611) (lf 2617319431) (lf 2617319431)) (lf 7449600047) (lf 7449747535) (lf 17114783927)) (node (lf 3422740499) (lf 34638307581975) (lf 16711868617) (lf 3326229)) (node (lf 10403111055) (lf 11732696719620923899950) (lf 1099005867595432100) (lf 3342697)) (node (lf 127005875298439) (lf 47834058006599) (lf 1957999) (lf 15435874339))) (node (node (node (lf 22541129293831) (lf 126458065109076) (lf 22541129293831) (lf 22541129293831)) (lf 26941055115281) (lf 5436448841) (lf 7315628093)) (node (lf 10182981046450943836164) (lf 4228341787) (lf 1810525) (lf 3211559)) (node (lf 12953329809) (lf 17114325175) (lf 127008828350631) (lf 10939924496)) (node (lf 97318121824421) (lf 8486466157489704943750) (lf 17248936169) (lf 116559507521576)))) (node (node (node (node (lf 1597573) (lf 12214362166) (lf 1597573) (lf 1597573)) (lf 1532067) (lf 745551) (lf 67076786634802)) (node (lf 13490266249) (lf 3959857203) (lf 14430134419) (lf 9445881521099733975230)) (node (lf 1761431) (lf 35738221977629) (lf 69825364451415) (lf 3309887)) (node (lf 11611218085) (lf 1153027620231151776) (lf 15638257865) (lf 548892))) (node (node (node (lf 10000343173) (lf 12885778496) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 6241755205) (lf 9224480056518695862450)) (node (lf 1771031555610981269512) (lf 32988906012692) (lf 51682885648454) (lf 3318163)) (node (lf 1269787) (lf 1564735) (lf 6308986912) (lf 3244363)) (node (lf 56628540137479) (lf 46734143692805) (lf 1007723) (lf 12885426211))) (node (node (node (lf 4765048839) (lf 16643981379) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 7449862223) (lf 2039929)) (node (lf 12013756563) (lf 34088551759894) (lf 2040021) (lf 3293463)) (node (lf 999903581619568790) (lf 140200686117051) (lf 61029942616135) (lf 3342701)) (node (lf 1384489) (lf 56629748359175) (lf 13503584176538449985582) (lf 1335403))) (node (node (node (lf 40134925950981) (lf 139652204838996) (lf 40134925950981) (lf 40134925950981)) (lf 11215908654132681342992) (lf 14027448521) (lf 67077457805372)) (node (lf 117110136283283) (lf 12685107355) (lf 6241869909) (lf 3162411)) (node (lf 319523) (lf 35738356260897) (lf 9076870068535266394278) (lf 105562780467216)) (node (lf 1044931881915957412) (lf 44535120437257) (lf 17248919761) (lf 15771959336))))) (node (node (node (node (node (lf 286725) (lf 12080144436) (lf 286725) (lf 286725)) (lf 385069) (lf 114912455614661) (lf 1153052362330144944)) (node (node (lf 9731907719) (lf 139652339056726) (lf 9731907719) (lf 9731907719)) (lf 106114751766697) (lf 941365585509941392) (lf 69827176546398)) (node (lf 954862087049461892) (lf 12550824091) (lf 6241755165) (lf 3326251)) (node (lf 1466531) (lf 35738289143840) (lf 1908841) (lf 117657408552976))) (node (node (node (lf 1597587) (lf 126456051843126) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 1925325) (lf 2007219)) (node (lf 112709673787525) (lf 12550840499) (lf 51132995510293) (lf 141304358969537)) (node (lf 14429642899) (lf 33538661785629) (lf 17114587355) (lf 3227973)) (node (lf 11611185285) (lf 565315) (lf 1908937) (lf 15435874332))) (node (node (node (lf 13221601413) (lf 13423370312) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 15906513101) (lf 16443416757)) (node (lf 7674638256168252850316) (lf 1098981675319574692) (lf 16577650887) (lf 3293449)) (node (lf 119859250946194) (lf 69823350956079) (lf 1892579) (lf 3211615)) (node (lf 96218610196615) (lf 13490495621) (lf 1941613) (lf 1597603))) (node (node (node (lf 11208351879) (lf 117661166649416) (lf 11208351879) (lf 11208351879)) (lf 16040452239) (lf 16040714439) (lf 1007675)) (node (lf 46731190509587) (lf 1107986125593821334) (lf 6376087635) (lf 3244321)) (node (lf 35736342732817) (lf 140200686117039) (lf 495453140528414790) (lf 3285391)) (node (lf 57727649128487) (lf 127007486189767) (lf 17114718383) (lf 17046986878)))) (node (node (node (node (lf 548871) (lf 117659824472116) (lf 548871) (lf 548871)) (lf 10994736881380318609442) (lf 128106595147913) (lf 1153051262549885104)) (node (node (lf 13490004103) (lf 139653412798566) (lf 13490004103) (lf 13490004103)) (lf 11879686289) (lf 5704933395) (lf 141304358985967)) (node (lf 1252030384766599174) (lf 35738222026805) (lf 14832845004) (lf 3178813)) (node (lf 24741763391493) (lf 141300197744829) (lf 66527500509225) (lf 139647641436176))) (node (node (node (lf 2483101701) (lf 139650191573046) (lf 2483101701) (lf 2483101701)) (lf 7315234853) (lf 1794243) (lf 2023603)) (node (lf 9731956871) (lf 12550824083) (lf 50583239688212) (lf 3162371)) (node (lf 118209782145159) (lf 95507501207548606221221916) (lf 17114587343) (lf 3211591)) (node (lf 30239724216359) (lf 1614019) (lf 15638012073) (lf 17046683676))) (node (node (node (lf 7231862348606289805445) (lf 14362894422) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243495) (lf 1695823) (lf 16712130743)) (node (lf 1543675923) (lf 1098981675319459988) (lf 14430150857) (lf 3227925)) (node (lf 33537050976269) (lf 96114251527134608856891438) (lf 1099008067021586628) (lf 3228003)) (node (lf 127004935774343) (lf 14295801989) (lf 1941677) (lf 14228414548))) (node (node (node (lf 13356032135) (lf 136352864600136) (lf 13356032135) (lf 13356032135)) (lf 26941189333009) (lf 1712209) (lf 17114816699)) (node (lf 46732801187861) (lf 4094124083) (lf 14698569883) (lf 3260709)) (node (lf 1297071879269613584) (lf 17114325179) (lf 495452590436827174) (lf 3219847)) (node (lf 468396903785332744) (lf 127008023044231) (lf 16040960233) (lf 11274838056)))) (node (node (node (node (lf 1106053) (lf 136351522422836) (lf 1106053) (lf 1106053)) (lf 1925293) (lf 630851) (lf 811091)) (node (node (lf 11342585993) (lf 17047576702) (lf 11342585993) (lf 11342585993)) (lf 12953460881) (lf 14698586323) (lf 140204578824383)) (node (lf 14429642899) (lf 4094124085) (lf 6376054863) (lf 3211583)) (node (lf 10773132750418740527108) (lf 141300197728417) (lf 15638257865) (lf 12080021532))) (node (node (node (lf 4630814725) (lf 116561118134336) (lf 4630814725) (lf 4630814725)) (lf 12685025453) (lf 5436448837) (lf 1859795)) (node (lf 927837190414786694) (lf 29140480991253) (lf 1761367) (lf 3252619)) (node (lf 1319061) (lf 105565801365676) (lf 6376005665) (lf 3342663)) (node (lf 56628540153895) (lf 1613893) (lf 893035) (lf 12080930868))) (node (node (node (lf 4764803079) (lf 1925187) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 6375989319) (lf 16577781975)) (node (lf 10134659219) (lf 34088551858214) (lf 1761481) (lf 3211543)) (node (lf 12819030159) (lf 11732696719070832541742) (lf 1099008066618687652) (lf 3178861)) (node (lf 6715398561535624495238) (lf 56630151028807) (lf 69826438291535) (lf 15436374118))) (node (node (node (lf 40133315338247) (lf 14227955796) (lf 40133315338247) (lf 40133315338247)) (lf 35737416605713) (lf 5436448785) (lf 8188166236)) (node (lf 10182981059645553156114) (lf 8254906427) (lf 6241869909) (lf 3227943)) (node (lf 12953329809) (lf 17114325167) (lf 131407143297191) (lf 92368640737296)) (node (lf 128104447402149) (lf 1646665) (lf 17248936145) (lf 117659019165736)))) (node (node (node (node (lf 1204359) (lf 13087719478) (lf 1204359) (lf 1204359)) (lf 1925307) (lf 12175328519692063703106) (lf 2023669)) (node (lf 7379454313395251101828) (lf 3557187603) (lf 14698569875) (lf 9445881521099197104318)) (node (lf 12282159239) (lf 4362575925) (lf 69825364418639) (lf 3326271)) (node (lf 99517145063557) (lf 9445602264933595480224) (lf 15638257833) (lf 1597468))) (node (node (node (lf 11074084997) (lf 15772155968) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 7315497029) (lf 2040053)) (node (lf 2951695233922430500872) (lf 29140413874196) (lf 51682885648406) (lf 3326211)) (node (lf 1270046982634954770) (lf 35738356244535) (lf 6308888608) (lf 3293515)) (node (lf 88858040197222780681601030) (lf 11953832472922519257092) (lf 1941739) (lf 12886237248))) (node (node (node (lf 9597689991) (lf 16644595832) (lf 9597689991) (lf 9597689991)) (lf 11745419407) (lf 7449731087) (lf 1153058410315284712)) (node (lf 14161240211) (lf 105015642841255) (lf 2040009) (lf 3326231)) (node (lf 999903581619568782) (lf 106115691372719) (lf 61029808365639) (lf 3162479)) (node (lf 26940786663461) (lf 56630687948871) (lf 17114718439) (lf 1925283))) (node (node (node (lf 40134926016521) (lf 126458199326806) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783081) (lf 14027448465) (lf 7248511036)) (node (lf 12147925125) (lf 16845873339) (lf 6241820749) (lf 3195179)) (node (lf 417827) (lf 35738356162593) (lf 8781695141208057757862) (lf 9664225296)) (node (lf 8560081976655523119240) (lf 468418346611163204) (lf 17248919729) (lf 136350717116456))))) (node (node (node (node (node (lf 548869) (lf 13087703092) (lf 548869) (lf 548869)) (lf 483373) (lf 14027399367) (lf 1071986469257216176)) (node (node (lf 92918464454791) (lf 15435915366) (lf 92918464454791) (lf 92918464454791)) (lf 11879686313) (lf 1728595) (lf 69827176546366)) (node (lf 1237015) (lf 16845856923) (lf 761885) (lf 3178801)) (node (lf 1859747) (lf 35738289045536) (lf 66527500755017) (lf 126453501706256))) (node (node (node (lf 873787397950718084) (lf 12214689846) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 1695939) (lf 2056439)) (node (lf 112711552868493) (lf 12148170899) (lf 50583239802948) (lf 17249067201)) (node (lf 118209782145171) (lf 4094074925) (lf 140202699579599) (lf 3293509)) (node (lf 12148056197) (lf 581699) (lf 1908905) (lf 876572))) (node (node (node (lf 11074183301) (lf 14227767363) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 15906480325) (lf 17114800375)) (node (lf 7674638256168252850312) (lf 1098981675319574676) (lf 14430036119) (lf 3326217)) (node (lf 33537319477275) (lf 69823216705591) (lf 15638225061) (lf 3293535)) (node (lf 127005338443943) (lf 14295867589) (lf 7315497005) (lf 13422362659))) (node (node (node (lf 13355835527) (lf 126457259802696) (lf 13355835527) (lf 13355835527)) (lf 8781505959783715618958) (lf 13893165199) (lf 8523833435)) (node (lf 46732801122323) (lf 1107989974220062870) (lf 8255168603) (lf 3293473)) (node (lf 2214830097) (lf 17114341567) (lf 495453140528414758) (lf 3342703)) (node (lf 57727112224777) (lf 127008023060679) (lf 140203773452495) (lf 98967321215016)))) (node (node (node (node (lf 286739) (lf 126455917625396) (lf 286739) (lf 286739)) (lf 1433773) (lf 14027399365) (lf 1007715)) (node (node (lf 9731907717) (lf 16643981419) (lf 9731907717) (lf 9731907717)) (lf 106114751733905) (lf 6107619411) (lf 141304358985919)) (node (lf 1252047976952643590) (lf 35738222026781) (lf 1826911) (lf 3195197)) (node (lf 29139809902597) (lf 141300197744817) (lf 1621353597059530792) (lf 286748))) (node (node (node (lf 4630585349) (lf 12885450816) (lf 4630585349) (lf 4630585349)) (lf 4094009357) (lf 1925339) (lf 2056419)) (node (lf 113809185431687) (lf 6863008549520194945170) (lf 14832804037) (lf 3187075)) (node (lf 1237141) (lf 106115557187765) (lf 1144036915530088654) (lf 3227975)) (node (lf 25841275035655) (lf 1630403) (lf 16712016041) (lf 11274616867))) (node (node (node (lf 1105927) (lf 15435874371) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 5436465223) (lf 17114783975)) (node (lf 3422724115) (lf 1499191) (lf 16711868629) (lf 3277077)) (node (lf 3394471143134332141580) (lf 11732696719620923932726) (lf 1099008067021586596) (lf 3309923)) (node (lf 100617059360903) (lf 7822338331541218279556) (lf 15906480301) (lf 14362001443))) (node (node (node (lf 7305658333200028598407) (lf 139651399532616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622097) (lf 5436465225) (lf 16846119099)) (node (lf 46732801122309) (lf 8254890043) (lf 16846119067) (lf 3309861)) (node (lf 1319057) (lf 12819292335) (lf 131407277777063) (lf 9663905808)) (node (lf 468400752277372936) (lf 7896134315035445444742) (lf 17248936173) (lf 13087604776)))) (node (node (node (node (lf 1204357) (lf 139650057355316) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 745549) (lf 811059)) (node (node (lf 13490069641) (lf 139654620758136) (lf 13490069641) (lf 13490069641)) (lf 1466419) (lf 14295916691) (lf 9445881521099734106334)) (node (lf 1237127) (lf 4094124061) (lf 8523604055) (lf 3244351)) (node (lf 99517413531813) (lf 869299194305052832) (lf 15638257833) (lf 12214255644))) (node (node (node (lf 2508919334607006007301) (lf 117660629778496) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12684992677) (lf 6241787981) (lf 1859763)) (node (lf 1187857) (lf 33538661720085) (lf 52232641470487) (lf 3260675)) (node (lf 1220745) (lf 103916332548268) (lf 6308986960) (lf 3162443)) (node (lf 56627600613383) (lf 46734412161093) (lf 909419) (lf 12214255651))) (node (node (node (lf 2617434119) (lf 1597547) (lf 2617434119) (lf 2617434119)) (lf 12819243183) (lf 7449731143) (lf 16577781943)) (node (lf 14161191059) (lf 34088551858198) (lf 2040023) (lf 3227927)) (node (lf 855771900466610318) (lf 106115691405495) (lf 1099008067021340836) (lf 3244397)) (node (lf 8486285992611741450374) (lf 56630687899719) (lf 69826438291503) (lf 876579))) (node (node (node (lf 40134925950983) (lf 15772319828) (lf 40134925950983) (lf 40134925950983)) (lf 35737416572945) (lf 5436416017) (lf 8188166204)) (node (lf 12147925139) (lf 12819341499) (lf 761947) (lf 3309863)) (node (lf 1335331) (lf 9371810785588751548590) (lf 135805189808295) (lf 98965710602256)) (node (lf 128104984289447) (lf 44535120453701) (lf 17248936113) (lf 126455112319016)))) (node (node (node (node (lf 1335431) (lf 109963377180726) (lf 1335431) (lf 1335431)) (lf 1053944579064430754) (lf 1695949) (lf 2056437)) (node (lf 1155085) (lf 3959873587) (lf 8043744303020015894674) (lf 9445881518900173848766)) (node (lf 14429642887) (lf 35738221912093) (lf 12913288357382577635406) (lf 3350935)) (node (lf 12148088997) (lf 1153027620231053472) (lf 136904835915945) (lf 13422362652))) (node (node (node (lf 13221568645) (lf 136352327729216) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 7315628109) (lf 16712114357)) (node (lf 97316511015049) (lf 270245118056103956) (lf 47834259308566) (lf 3350935)) (node (lf 12550627475) (lf 69823350956091) (lf 6174670880) (lf 3342667)) (node (lf 88859811084653856798556166) (lf 11953868503918561476612) (lf 1958123) (lf 548899))) (node (node (node (lf 10134560903) (lf 17046683715) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 4058707078566841466894) (lf 2056315)) (node (lf 7748434236364146507923) (lf 855784546461073558) (lf 136353804878024) (lf 3293467)) (node (lf 999903581619536014) (lf 12953575607) (lf 61029808365607) (lf 3211631)) (node (lf 22542605918217) (lf 56630687883271) (lf 16040911055) (lf 16643981347))) (node (node (node (lf 9740061023700435124228) (lf 14362173526) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879702697) (lf 14027432137) (lf 2089087)) (node (lf 14295408773) (lf 12819325107) (lf 761941) (lf 3244331)) (node (lf 811043) (lf 35738221944865) (lf 9076843046387410583718) (lf 13087408144)) (node (lf 1044928033423917192) (lf 468414498119122952) (lf 17248886993) (lf 139649252048936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9a44cc3d70975 0xb3216fc2df0c5a 0xb8a161c2c30c4a 0x198434442e78546) (w 0x227624484bc9137 0x227e33a8611094d 0xd6e1ad8365043d 0xb62450c6110d11)) (q (w 0x1302451c5690c2e 0x18842ab48a587ae 0x99405a45518aa2 0x18b431b857a84cb) (w 0x18ac31886968aaf 0x22a630982d6914f 0xb5a455c6190979 0x122425448ad8532))) (q (q (w 0x3dc07e8026915f 0x44408b80269163 0xaac15481449167 0xd641b1821e916b) (w 0x22de0cf81fe86b3 0x22e626d84dd10c5 0x22e443684d910f1 0x202426c880a9177)) (q (w 0x22fe24484ba917b 0xb7a460c76d0e71 0xdcc17148c386e6 0x196417148c58ca6) (w 0x23263088684918f 0xd0c34448cb8976 0x7160e2821e919b 0x1e82467c6d50219)))) (q (q (q (w 0xb1a468c7950202 0x1b5408748d38c5a 0x235e142821e91ab 0x236640484dd1029) (w 0x1b6a46dc2990579 0x6ac16a46bb8d76 0x205c080887a8db7 0x1c0c3a4873c91bb)) (q (w 0x87a46fc20d083a 0xb92470c5bf0bca 0xa9c16348e38392 0x232a473c0fb11cb) (w 0xb8a22cc45908ba 0xd9c1cf445d8676 0x1afc38248cb82e2 0x194c1714705841a))) (q (q (w 0x23ae0e482de91d3 0xaac17148ed86be 0x1b5e3b486d691df 0x1b72478c2a3058d) (w 0x23ce08686dd8d7e 0x9a47ac233043d 0xb7a42ec7e110ba 0xdac10f48f78386)) (q (w 0x23ee31c84b291f3 0x7fa47ec2910405 0x1a2247fc1810306 0x5c409c49018cce) (w 0x241632982e49207 0x832483c6190955 0xa441cf47038e06 0x1f4442688b29213))))) (q (q (q (q (w 0x196417248b38236 0x60c0c287b91217 0x243e1488200921b 0xca433c49118b62) (w 0x153a48ac5071227 0x58c1c449178b8a 0x246e33086789233 0x247623685cb0c0d)) (q (w 0xb5248fc65f0cf1 0x9541cb49218686 0xc7448d492384b6 0x249e351887a924b) (w 0xae2494c1690f41 0x13ac297492b8532 0x57c0ab846309d7 0x24be3b586fa925b))) (q (q (w 0x24c6079820d0d96 0x1b22499c3c30aa5 0x286050820d125e 0xae2364c66f0c75) (w 0x184c33c492f8652 0x24de30c82ba926b 0x1d7a49cc5170975 0x176449dc41d1182)) (q (w 0x24fe30988cc927b 0xb524a0c31b0711 0x1da435949438532 0x251e00986ff128b) (w 0x12ca4a4c6710c75 0xf441fe494b89e6 0x4c4a2873a929b 0x18cc3504945883a)))) (q (q (q (w 0x18ec34782e2929f 0xcec16a468f8556 0x254e283853e92a3 0xb624aac14502c1) (w 0xa8c16449578356 0x256e244893892b3 0xb124aec30b058d 0x153a4afc21f0346)) (q (w 0xc041bb4961833e 0x1af24b1c15f02b2 0xa9c06f46bd8d7e 0x153c2fe82028d7f) (w 0x3842564965833e 0x245e48b867492cf 0x19d24b4c65f0ce9 0x25b6330896b8b8a))) (q (q (w 0xb1c1b48237043d 0x25be15182e70592 0xb8a4b8c2a90c75 0x1c841de497386be) (w 0x107439b89758d5e 0x25e6154821e92ef 0x250a4bdc6610ce9 0x143c25d497d8686)) (q (w 0x26060c4855292ff 0x260e28080ed0951 0x14fa4c2c61305a9 0x173c218498788ee) (w 0xebc305860508c2 0x262e31e865c9313 0x1e524c6c31d0709 0x141c3d0498f8646)))))) (q (q (q (q (q (w 0x264e336821e9323 0x20d24cac29905b1 0x24543d0499792fa 0x266e236853e9333) (w 0x4a4cec63f0cb9 0x245a359c6b50d66 0x18f42a646b58c7a 0x267e30c84a8922f)) (q (w 0x268612d82550731 0xaf24d1c4850c05 0xed425649a5933e 0x26a61858678934f) (w 0x1d9a4d5c4990d91 0x10f433a49ad8e0a 0x1abc3aa85c8935f 0xb8a4d8c41d0e6e))) (q (q (w 0x26ce0c181d112f2 0x18ea4dac2a30589 0xa9c01349b78606 0x26ee0e3821e9373) (w 0x26e24a3c9470419 0x26f616182c7034e 0xf3a4dfc1a31369 0x153c2a9803f088e)) (q (w 0x270631f819f12ca 0xaea4e1c6130575 0x271e18e89c58532 0x272633682ad0c75) (w 0x8324e5c4ff0a7d 0x185c16a46ff8dfe 0x12a43088674939b 0x1cee39d841c939f)))) (q (q (q (w 0x26e24e8c32f043d 0xb3616682c7033a 0x129c4dcc6110cf1 0x18cc12d86a093a7) (w 0x241c15e49d583aa 0x276611b82c693af 0x1ea206dc0db055d 0x184c34449db8636)) (q (w 0x277e27e84a693bb 0x4a4e0c9c103a9 0x1ab2357c6af0d5a 0x14ea356c01312ea) (w 0x41c26049758a02 0x278e287853a93c3 0x9c06b80d50d1d 0xa8c4da82c7008e))) (q (q (w 0x264e2e189928d1f 0x1a824f2c4ff0a75 0x1e624f3c66b0a4a 0x14043ca49e98a02) (w 0x27b624484be93d7 0x12244f7c9830f59 0x176419f89ac93e3 0x26b6342868904a6)) (q (w 0x27ce25f861905b1 0x26f24fac3cd0aa5 0x143425949bd8c7e 0x27e628b853a93ef) (w 0x1a824fdc6a310f6 0x27fe28789fd86e6 0x280633089150f2d 0xaea49ac9350575))))) (q (q (q (q (w 0x41c16c4a03852e 0x281e19482ba940b 0x24b2504c3d113c1 0x198448a4a0b86be) (w 0x283e083815e941b 0x18ea508c0e10965 0x1e52509c4970556 0xdb43504a158a0e)) (q (w 0x20640e587ea942f 0x286e06e849e9433 0x7b250ec1190271 0x5a43d149819302) (w 0x288604a80c6943f 0x31c062808f0155 0x12fc2878a0e9447 0x28963548840941f))) (q (q (w 0x289e19480ed0575 0x13fc26b89130f45 0x19c450d863a9227 0x24b40ac830101b6) (w 0x13741f740db875e 0x244a496c4630603 0x244e33083d112b6 0x58c0b48a0b1069)) (q (w 0x119c3d085070a76 0x136c26b84dd07de 0x265a505c06d075e 0x10a423380db02e2) (w 0x208426b84dd07de 0x60c0d584db10ee 0x36e158806d075e 0x1b41d784d70601)))) (q (q (q (w 0x192450580db08c6 0x36e489863d0ae6 0x265e26d84d710e1 0x36e48980db0a2e) (w 0x18ea489c2af1291 0x26da182c307060a 0x244c182815d05fe 0x119c08c8111093e)) (q (w 0x137409883ef0852 0x19240c184db09ae 0xac42b9806d075e 0x24b217fc0db0c7a) (w 0xc1e03683af0992 0xbfc215811b0601 0x1b41d780db060e 0xbfe13b838881b7))) (q (q (w 0xc0643d89f11109 0x41c183c0710271 0x136c26b83008993 0x23043a240db81b6) (w 0x1a823a2c51f083a 0x85c33681d506d6 0x19b450b436b8306 0x244e04880269183)) (q (w 0x1dba496c25d0169 0x36a4a4c16b02d2 0xca43cc40db8d46 0x5740888144936f) (w 0x253c46249f182be 0x1e524a7c11906e6 0x1a8c40b4a0b82d2 0x136c40583d112b6))))))) (q (q (q (q (q (q (w 0x36e06d84d7101a 0xd7c1c682cd03a9 0x1b41d7818304b6 0x127c1828144942f) (w 0x285c0ae815f0222 0x24e45124a1782e2 0x285a50dc3d10912 0xebc03681831162)) (q (w 0xcc44e84a178c7e 0x286c50b883693a3 0x118c21484db0ae6 0x36c26e83ef08ce) (w 0x1b426b83af0c92 0xdac11b8334942f 0x60c0e589590d1e 0x15cc03683af0c92))) (q (q (w 0xdae352863f0aea 0xcd2347c1a70591 0xa9c4894a1b9182 0x8d40ea82c90406) (w 0x22c450d820f046e 0x275416349138306 0x1a941b58913059a 0x60c4588575142e)) (q (w 0x13741f784630c7e 0xebc324857101b6 0x248a1b5c06d09ae 0xb1c15181d502e2) (w 0x1b40c188b1059a 0xe344f842cd875e 0x20d4166832f072a 0x10a431f84db06d6)))) (q (q (q (w 0x13741f7846708c6 0x1b426b83af01b6 0x141c0b489fa859b 0x135c43882cd0f42) (w 0x60c4de42cd89b6 0x244e2e2867c86d7 0x13fc12a830b0c0e 0xfbc230836b059a)) (q (w 0x60c45884d709ba 0x1b42b8857501b6 0xa4c51042cd875e 0x26cc06c849e9247) (w 0x87c17e82f70c76 0x60c1518959046e 0x18fc2b983af0c92 0x10a41b582cd1382))) (q (q (w 0x22c426e83ef0856 0x60c26b84db01b6 0x15cc2b8806d075e 0xccc109833881b7) (w 0x15c4324898a859b 0x111c2a740db81b6 0xb8a19cc5530667 0x142c33c436b8232)) (q (w 0x142c45745738652 0x18124dec0ed1163 0x1592222c60b088a 0x27424e0c4bf0c2a) (w 0x27561cf839b0502 0x31a4f8c50b0951 0x15142bf49fb8162 0x87a50bc6490b26))))) (q (q (q (q (w 0x190c1634a1b8bd2 0x19e433088969443 0x28a62c9865c944b 0x1c8a515c3b50aa9) (w 0x192451447238eda 0x1ac03682e49453 0x17542eb88de945b 0x28c630a8568945f)) (q (w 0x15aa519c5450af5 0xa0c1cf4a35836a 0x28e63308684946f 0xe6c1d0828b06b1) (w 0x2436090890c9477 0x60c12a811d03ad 0x160a51ec2e105c6 0x29062e98a3f87a2))) (q (q (w 0xb82521c33b1135 0x15be1b086990ade 0x27441ac8255073d 0xa241ac4a458662) (w 0x99a523c39b0742 0x29141ac82810162 0x99e523833113a2 0x87a522c10705c5)) (q (w 0xe841ab835d0516 0x7441704a498736 0x293651884be9497 0xb82527c50b1235) (w 0xb0a528c65306c2 0x15e201dc03b007a 0x16244334a538ba6 0x17142aa4a558b1a)))) (q (q (q (w 0x21cc244887c94af 0x296e2c8860494b3 0x1eaa47ac25711e9 0x15fa52ec0e113e2) (w 0xe4c4fd4a5f80c6 0x188431b82c493f7 0x188431b82c894c3 0x299632a858294c7)) (q (w 0x4a225c44b0155 0x193c2bd46bd8d7a 0x164432a857e94cf 0x1f42014a698a8a) (w 0x29b614189d094d7 0x2742537c1d305c9 0x29c61d0839f06ba 0x1a3a021c0430191))) (q (q (w 0xf5c25f468f8c86 0x29d61eb856a94e7 0x31a53bc1a70585 0xdc447c4a79815a) (w 0x29ee12f82e091f3 0xa8c173825b05c9 0x292e32b8a4a94fb 0xb2253fc65705cd)) (q (w 0xcec16f49d993b2 0xbf431d4a818356 0x2a1607e868e9507 0xdbc16f825d02bd) (w 0x2a2647c82e6950f 0x2a224b7ca7d12dd 0x27444af4a898ca6 0x257e1738a7d06ae)))))) (q (q (q (q (q (w 0x2a2e1b0865305cd 0x302546c9930d31 0x1972547c06100ca 0xb3c4864a918b46) (w 0x96612c8992921b 0xcda529c3d114a5 0x1a6210bc20f042e 0x15142bc43378c66)) (q (w 0x2a561af82de9527 0x264a54bc6610d0d 0x2a6634f869b0bca 0x1e7a54dc3230f49) (w 0xcec34d4a9d8646 0xa8c08c88c4953f 0x29c45368a489543 0xcc414583a094db))) (q (q (w 0x1a74313869e94e3 0x99623582648d3b 0xaba34fc0651259 0x170c33842af830a) (w 0x17ae2df85ea8ce3 0xfc21f9c3af07e5 0xebc1f743f1875e 0x127e1d8849e87df)) (q (w 0x7521e7c3ad079d 0x60c0ec41d58306 0x75e0c181d683b3 0x26d20d4c1810351) (w 0x18fc4ac492d8c7e 0x23d60c088f492b3 0x6f22e4c5b50b91 0x5ec0e041bd82f6)))) (q (q (q (w 0x6fe0bd81be8383 0xef21dfc3a5077d 0xe9c1f143bd874a 0xf861d383e087c7) (w 0x17622edc5b70bb5 0x16e42a145d98b6e 0x64e0bc81928a87 0x23b20cac1790329)) (q (w 0x190449948ed8252 0x2a8e326836a9267 0x26ca4fac64113e9 0x8544c449b38cae) (w 0x291e0b98a469313 0x15ba22cc51d08b1 0x16dc517456f8ca6 0x99e0b98266945f))) (q (q (w 0x4a4b2c63f12c9 0x1ac400946b98d72 0x4e35b80128d63 0x83235bc6fb0419) (w 0x1c0410646fb8dfa 0x1bf639b841c841b 0x1072380c7390839 0x1cfc20e47378e7a)) (q (w 0x1ce63a68542883b 0x150a39ec7510a85 0x1dac38945438e9e 0x1cae3b5872a8e27) (w 0x1ada39fc76b0eb9 0x1dac37e46b78ed6 0x1c3e3b6870e8dfb 0x1bea358c76d0d61))))) (q (q (q (q (w 0x1db438046fb8eda 0x1b363b486cc8e03 0x1bd2375c7690dd5 0x1da439246f58ed2) (w 0x1cbe3b4872e8e4b 0x1bb239cc7690e71 0x1d943b146ed8eca 0x1cc63b287308e9b)) (q (w 0x832009c7650025 0x1d24362420d8eca 0x1b463a486d08d8b 0x1b9a36fc7490dbd) (w 0x1d2439346e78e92 0x1cce3a487328e4f 0x1d1a3a1c7490e85 0x1d2435c47478e92))) (q (q (w 0x1cde3a487368d73 0x1bc238ec71f0e39 0x1c7c37c46f18e3e 0x1b1e38f86c68df3) (w 0x9a369c71f0da5 0x109c013471f90b2 0xec61d88026884f 0x9a1d6c3ad004d)) (q (w 0x215c01347498f82 0xe8e1d180268e9f 0x9a1d7c3af004d 0x108401343b38766) (w 0x10b621680268843 0x9a3a8c7ef004d 0x2124013475d908a 0x1d9641880268ec7)))) (q (q (q (w 0x9a3b4c861004d 0x2074013476b909a 0x1f0642880268edb 0x9a3f7c807004d) (w 0x1e74013477f8efe 0x960128430804f 0x10c23cec7c50861 0x84218401b8036)) (q (w 0x10c63ee879c8043 0x1d2238fc7dd0e3d 0x1f6c3a7474982ee 0xe8e3e183a28e9f) (w 0x1cf21d9c1870765 0x5fc2a1473d82fe 0x1ce60bf87388a87 0x1d723a8c7b10ea1))) (q (q (w 0x1f343b1475d8f92 0x1d963de87648ec7 0x1daa3b4c7e50ed1 0x1ee43b6476b8fa2) (w 0x1e763ea87c08edb 0x1dfa3e0c7b50fdd 0x1e4401347738ee6 0x1dfe4d982de804f)) (q (w 0x1d923e2c5ab12c9 0x251a3f7c11d0226 0xaec0c7829d0536 0x9442e48078582) (w 0x2076448801b0042 0x20c608e811310b9 0x72c422c6570afd 0x21362e683349093)))))))) (q (q (q (q (q (q (q (w 0xb0c164854f054a 0x169c0cf864314c6 0x276419a82c690a3 0xb2242bc6330cda) (w 0x23a242cc19f054e 0xf5c407486191f2 0xf6435949659012 0x26ce25e84c10922)) (q (w 0x2a96151819d0591 0x263a42bc61f10ad 0x44c3a8498f863a 0x72c2bd4aa7823a) (w 0x962555c5dd1553 0xed42594259846a 0x4b454782e4955b 0x11c1624aaf8cb2))) (q (q (w 0x123424589449563 0x241e48382ba928b 0x251e0d881b7128d 0x2ace0c481ab03d5) (w 0xa061448281043d 0x2402144c33b072d 0x5e40f549018a26 0x10f42564ab582f6)) (q (w 0x2ae615082d6956f 0x1964151812b12e5 0x2af627a84a69577 0x7aa55fc5130a75) (w 0x82c1a94ac18382 0xd9c416420b869e 0x186416b434f86be 0x2afe27c8abe86a7)))) (q (q (q (w 0x15a2561c4490155 0x943b24ac5836a 0xb62563c01b0042 0x843b44ac98366) (w 0x29e2565c8950036 0xd9c1ce40898112 0x252e070894a94f3 0x19da566c12d0ed1)) (q (w 0xcb2567c5b50b76 0x83438c4ad18e1a 0x19d2569c2eb06a2 0xa7c30d4ad58b76) (w 0x2b66332867895af 0x19443504adb862e 0x924125868695bb 0xea41d284a695bf))) (q (q (w 0x91c4c28ade95c3 0x1a9c53c49858492 0x9ec35b870694f3 0x11e437e874095c7) (w 0xe641988a988e83 0x15a2572c6a706c2 0x91c16d4ae78c2e 0x92416a4ae98492)) (q (w 0x2b562da8ad495d7 0x2bb60bd817903d9 0x2b62577c2250cf9 0x166c3034af18622) (w 0x29e60b98a7895e7 0x15a257ac52b1081 0x1a6a57bc05700b2 0xbd41a84af98a56))))) (q (q (q (q (w 0x2bee2ee860a85eb 0x2bf62dd85b70d09 0xcfc57fc6690d11 0x2c0e2ee869c9603) (w 0x2c162cd84830c0d 0x166c583c3e70af1 0x120c2084b098bba 0x14f422986849617)) (q (w 0xcfc1c24b0d8a32 0x2c46295882c961f 0xeb2589c46f0801 0xc40f64b158096) (w 0x2c6621e841c962f 0x1a82577c22715dd 0xcec3444b1b8bba 0x2c560c08b14963b))) (q (q (w 0x2b1a58fc12b05d1 0x197c3504ac7907a 0x2c8e28c86889643 0x227a592c1ab05d1) (w 0x26c2593c4350872 0x1d9c2ec4b298462 0x2cb633186789657 0x1c0a587c311161d)) (q (w 0xe1a597c26b04e2 0x7442bd4b31868a 0xa2c54c4b338bc2 0x1a9c329836115ca) (w 0x6c010876a95cb 0xd5259ac881004a 0xc2c48d43558e32 0x2ce631786a0966f)))) (q (q (q (w 0xb5a59dc48b094d 0xd6c54c493f927e 0xd6c5464b3d8d4e 0x2a36353828b0506) (w 0xe7614a81730739 0x2cfe2cd85dd0889 0x2d0635385dd151a 0x7ba5a1c487094d)) (q (w 0x141c29d41af835e 0x1a5c317857a968b 0x2d1e2cc86a30bba 0x36c34b862f0af1) (w 0x1a8c2cc8b470bba 0x141c1918678968f 0x146428987369693 0x1464289873a9697))) (q (q (w 0x2d3e2458abc969b 0x2b2e44a80251595 0x21ba5a8c52b10f5 0x4ac4624b538a56) (w 0x2d5e23286a096ab 0x99c4ea826313a1 0x14fa133c173148e 0xa0c10f49d588ea)) (q (w 0x1a5c44a4a478516 0x6041624b598b86 0x16fc5ac4b5b830a 0x2d7623b878296b3) (w 0x132a5afc6330591 0x9a5b0c10707a2 0x99c3c14b638206 0xe225b2c7cd10ee)))))) (q (q (q (q (q (w 0x3ec5b14b678642 0x24fe1a1893e96c7 0x15fc2bc825f03a9 0x2ac655882c696d3) (w 0x1a625b5c1b503d5 0x2b40604b6d8bca 0x2dbe29586a08183 0x17241de87270eb1)) (q (w 0x12a4118803316e3 0xd040dc82d496e7 0x114c227856496eb 0x2de63af85da96ef) (w 0xe9c1d283fd1085 0x31c01c80c496f7 0x16742ee86068073 0x2df60e182e0818b))) (q (q (w 0x2aaa584c6511611 0x174c2b34aab8b3a 0x19e432f860f0d42 0x15e406d857a96ff) (w 0x19da5c0c64701b7 0x1d542e44b83863a 0x5a44ba4b858d6e 0x29be32b8a6e970f)) (q (w 0x2a3632785dd1519 0x15425c4c2fb0289 0x18452f4b8b8b8a 0x18362e5860c94bf) (w 0x1b412f857503ad 0x29c41ad839a971b 0x2e461858912971f 0x69c31b82c30a9e)))) (q (q (q (w 0x1fda5c9c6430d1e 0x2e4a5cac7f10b0e 0x1a9c4654b9381fa 0x2e665318552972f) (w 0x75a132c2650d41 0x154a5cdc25d0cae 0x9925cec61d0c52 0x191416342658c66)) (q (w 0x28c65188898973f 0xcec08382df0356 0x161c5d0c89b114a 0x68c2a74ba387ae) (w 0x130c0af4ba58b9a 0x2ea6324865c974f 0x153a5d5c36f1545 0xf5c4ad4bad8a8a))) (q (q (w 0x2a463518a90975f 0x245a5d8c4891131 0x29ea5d9c5930a8a 0xcdc5284a7b84c6) (w 0x75a19bc1d10bd2 0x6ac16f4bb580d2 0x164c2a280da976f 0x116422f4bb98c92)) (q (w 0x5cc140839688bf 0xa06352869a82e7 0x15ca5ddc25503ad 0x4a417245738cc2) (w 0x2ef6288853a8253 0x2bbc1c44bbf89ee 0x13942544bc18642 0x5f416a44e589c6))))) (q (q (q (q (w 0x151431d4bc382f6 0x198430d4bc58c7a 0x2f260da82d8978f 0x2b825e5c323149d) (w 0xa6430d4bcd89fe 0x217a5e7c3ab0752 0xc8c48d4bd19272 0x2f5628b8b8697a7)) (q (w 0x1e6a5ebc5e50d39 0x1e6a5ecc8471306 0x2f344234bdb81da 0x2f7e0b4879a97bb) (w 0x2f041c480b90141 0x5a4191853f029e 0x1c42987bf0a0e 0x193c58d40a1882a))) (q (q (w 0x4ec050879a8173 0x15e2050c33d0682 0x193c2f3841587ca 0x2f8e0cf82c297c3) (w 0x2f9632785dd0d2d 0x2f9e1d483a71271 0x14cc57782471261 0xe0c15d866502d2)) (q (w 0xc744a1861b070a 0x214c3df83a90532 0x1e1d58011000e 0x2f7c1c283230f35) (w 0x286417881b0142 0x211a177c2ef15ad 0x2c1a3cdcbcd09a2 0xe9c25f48538caa)))) (q (q (q (w 0xc6c15d49318752 0x15145b44b0781da 0x213a5efc65507ce 0x1a742e985dd0aca) (w 0x143c42f83670d4e 0x210c2c684bb1272 0xe9c26884d91096 0x2fa65ee83ab0752)) (q (w 0x2fae35382911195 0x1344425893910be 0xe9c5f487ed17ba 0x12fc4254be98752) (w 0xea41d381070236 0xea45ed84aa97db 0xe9c5624bdb874a 0x2fa40504bef8756))) (q (q (w 0x2fa63218ab08143 0x2fc62f1852d0d39 0x64a5f9c65f0c35 0x25409c4bf58dd6) (w 0xd0c1c24bf782de 0x28426d885a97f3 0x2fee2c58bee8143 0xe1a050c0a117b9)) (q (w 0x18fc1634bfd84ee 0x2a4631e8a9097ff 0xcd2466c6611199 0xf3c2a94c0185f6) (w 0x19242c9898a9807 0x2f9c351885e980b 0x30260cf82c8980f 0x2332605c3c30a99))))))) (q (q (q (q (q (q (w 0x13644234c0d8a2e 0x30461918388981f 0x212a609c359072d 0xa645034c158f36) (w 0x305e08b8138940f 0x213c4218bfb0fd9 0x30662c885a50b4e 0x3dc153849b01bd)) (q (w 0x96c1cf4c1b822a 0x2f1a60ec27f03f6 0x16025e3c3ab0752 0x289a60fc65507ce) (w 0xd0c16b4c218532 0x2f12612c2991847 0xc7415c4bc58c92 0x2fec602884e984f))) (q (q (w 0x212c60384dd1086 0x262a5fdc81b09ae 0x301c5fd87ed0b5e 0x2f425fdc4d71096) (w 0x135c4258bfb0c8e 0x182a5e8c3a9074e 0x5a41c2447b88f6 0xd9c003882e97f7)) (q (w 0x15b2603c81b0676 0x20bc427800705a6 0x1a8435385d30bba 0x206c1d583a70d36) (w 0x17409c40078a1e 0x22c04883a280bb 0x190c10188591853 0x7141d14c2b833e)))) (q (q (q (w 0x30a44fa82a503fe 0x216453182c9046a 0x19140cf8be31856 0x1f0c5e688470202) (w 0x210a0e2c58510aa 0x1634607cbcd181e 0x2f4442d81c50fda 0x1740ea857a838b)) (q (w 0x56432785dd0162 0x12ec083885f0a1e 0x151442589311272 0x2fbc0b7884f09a2) (w 0x40405083a90fda 0xff423b877d1832 0x210c1d383a51036 0xa4c615405d89b2))) (q (q (w 0xff423b877d00ba 0x40426c88431832 0x17640d83a5074e 0x211a5f7c4ff094d) (w 0x1760e28bcd00ba 0x143c0b78c0702b5 0x24c425d877d020e 0x2dec421884b08ee)) (q (w 0x2f1c42f84d909a2 0xa6405083a9074e 0x1744028bcd108e 0x301c00340a19036) (w 0x213c49884bb0c9e 0x197c330858710be 0x13445e788431096 0x211c1d483a709b2))))) (q (q (q (q (w 0x206c02e8805179a 0x1e0508bd110b6 0x216202ec1ab03dd 0x217a050c64301ee) (w 0x71600385171542 0x1dfa3bec31b0709 0x1c42a87c311f2 0x17340e8821e9037)) (q (w 0x17742a6857b1182 0x1f0c1fa84df0c82 0x1514003865710aa 0x2f62498c5910cb6) (w 0x2014498884309b2 0x143c1d484b5038a 0xe9c3cd884b0976 0x8ec2a941c58752))) (q (q (w 0x18f42c98bb31036 0x15145f681c510b6 0x217c5f38c14838b 0x93c2ed41c5838a) (w 0x1b643a685690aca 0x10641d384bf021a 0xeac008800d0752 0x24e42c38007059e)) (q (w 0x2f3442384d11096 0x27f2006c3a9074e 0x17bc2a640118ca6 0x189431b869b0d42) (w 0x194c1b988c50c66 0x24e425d885f0a1e 0x106600383a9074e 0x714427800d181d)))) (q (q (q (w 0x212c2d18418838b 0x2fb40e2885b09ae 0x217c2ee894e838b 0x1c32b850f0a2e) (w 0x1d361b082de8833 0xb923cdc63905c5 0x1914164481b8396 0x18dc17249318202)) (q (w 0x280c171494f9092 0x213c20c84ba9407 0xe9c268884b001a 0x7141e188430752) (w 0x365ee84db10b6 0xb220e2c4430c0d 0x210e15184198c86 0x210a1c0c2770701))) (q (q (w 0x16442bc484f833e 0x2f1e2a28b0896f7 0x1d8a5e7c8ab05b1 0xb125e8c0f701fa) (w 0x235a5ecc19f054a 0x195c170427d84fa 0x2f76327857891af 0x15ec2be865507dd)) (q (w 0x10fc271841c97cf 0x25c632b897097db 0x301e1a3834911bd 0x6f2607c04b0351) (w 0x6f62b28569049e 0x305607380ef0d79 0x1afa60cc4ff13a5 0x2fb2614c49701f6)))))) (q (q (q (q (q (w 0xaec33b80310d7a 0xb7a5f6c2b90cf2 0x1c145954c2b8232 0x1a141a4834708a6) (w 0xc9c33c4c2d8d12 0xfac23484ca985f 0x25c26f4469816a 0xfdc3a04c318272)) (q (w 0x14dc3318439089e 0x274c33c867d0976 0x1552619c48909fe 0x8b45c24c358ba2) (w 0x2e1633c8677087e 0x1bac0858ac90325 0x30de38186ff0d72 0xae461cc22d0cf9))) (q (q (w 0x16c25f4c3b864e 0x15a261ec10b05b2 0x122430d4c3f87ae 0x310e3e787cb1883) (w 0x1e3a622c5171139 0x21643a44c47925e 0x1e3a42cc08b0122 0x2a143a44c49968a)) (q (w 0x312e151811d0226 0x7e2626c1230e91 0xd745be4c4f846a 0x5fc0bd8c3e96fb) (w 0x314607088ae987f 0x5f426d84d71885 0x2a843f1866102fe 0x5dc625895e9887)))) (q (q (q (w 0x1e3a4afc2a30fb2 0x13fc4af87bb17a6 0x186c24487cf0cb2 0x190c0be817f0cc2) (w 0x12cc279891a92bf 0xb1c2a48bd38616 0x257c3e581011262 0x186c24382a30c86)) (q (w 0x257e0be817f0cc2 0x19140808bd3058d 0x314e26a87c697a7 0x2312094c6530251) (w 0x4a6151812900d2 0x151c279891f0c75 0xb2418585490966 0x1d2407d8497058e))) (q (q (w 0x1f8c32982a30252 0x4a63e5864512be 0x4a408182a30d1d 0x2d543e741038f96) (w 0xa8c2cb87d3187e 0x1f1c4af87e30b0a 0xc8c4e941298b4a 0x15a43c783f90a16)) (q (w 0x1ebc0f685910fa6 0x5ec2d287c70252 0x40c2c2817f02f2 0x1eec6258a8a8207) (w 0x40e4af87e30206 0x22da094c11d1899 0x3f43a481c90116 0x151e427810301ee))))) (q (q (q (q (w 0x152607b80fd0e91 0x246a45bcb1517a5 0x1f8c3c7891f8a0e 0x1874163830b0ca6) (w 0x143c25e495f8546 0x312c53e4bd38d42 0x744519495f92be 0xa8c32b8a7b1467)) (q (w 0xf440374c4d8206 0x9840f6856900e2 0x3f4094874905be 0x5fc0bc817b01ee) (w 0x31343e9858912be 0x151c3d78c430fbe 0x1bc0e7854880df 0xf9c534406f92be))) (q (q (w 0x73e39787608253 0x132a130c6610fc5 0x1a14243850f0256 0x1f8c2e986610c36) (w 0x5f41f38b090af2 0x1f4c2a2865702fe 0x257e2c687c70b12 0x29a633085170d09)) (q (w 0x31362e985dd0fc6 0x1d2410f866f0049 0x15340d381a30b96 0x12243e583c31266) (w 0x5dc0be865f0c36 0x190c037817f0fb2 0x15e41f2857b03a6 0x1f1c32b81030a8a)))) (q (q (q (w 0x1f7c2c487d30b1a 0x19be2a387af1886 0x198428789fd0fc5 0x18ec243861b0976) (w 0x31342bc83d10cde 0x151432b817f02fa 0x257c3e785890fa6 0x40c2a387af0c86)) (q (w 0x19be1518c430fbe 0x122c1fc84350e81 0x5a425484ad0a7e 0xd7c3dd82770a02) (w 0x1f4c2b4856708ae 0x4040e987cb0f1e 0x1efc0bf80e10a92 0x5ec0f68ab50fae))) (q (q (w 0x151c3d7866f02f2 0x1d2617382a305ca 0x1eec3c783230709 0x1eea3dfc16302ea) (w 0x1efc3b8827706be 0xb9c19d87490272 0x5ec0f68071156a 0x151c3d7866f02f2)) (q (w 0x1e3c45887ca8e93 0x23c43dfc0e10202 0x1bc3ec817713a2 0x1d2432c87cf0c3a) (w 0x120c355860a80df 0x1bc3dd82770ee2 0x30fc2b387c70ba6 0x196432b87cf0fa6))))))))) (q (q (q (q (q (q (q (q (w 0x40c0bf87490ca6 0x5ec6218ab504d2 0x312c2a387af0cde 0x40e46484bc80df) (w 0x151e0be817b1241 0x16243e38bdf0fa5 0x19be2c287af0b1a 0xb623a4c6390591)) (q (w 0x19723ebc17d02f6 0x1b1c04048c98b56 0x2ad42ed82770ece 0x159c2b483dd03da) (w 0x140bd8589187e 0x8240bf81790016 0x82621e83fc800b 0x1b1e2e9850f0d39))) (q (q (w 0x132a4afc447079d 0x2ad635089fd8c62 0x16a43e98c3f0f8d 0x31025efc5850b26) (w 0x1f3a61fc17f02fa 0x1f4a5efc4d717be 0x191c32487e3175e 0x1f8c3308c3e9883)) (q (w 0x18fc620865d0d46 0x1f1c5ef84d70f9e 0x67c3d74bdf89ba 0x2f7c26d87ca9883) (w 0x310e23b895297bf 0x1a82625c4ff115d 0x5f428784b717e6 0x15b43e94bf382fe)))) (q (q (q (w 0x12e45f985d30bba 0x5ec16c817f1892 0xcec2a387e302fa 0x15b603787b71786) (w 0x15b62b681690f1d 0x15b432780050fa5 0x2f7c3ef85470fc6 0x3022002c06f0f6e)) (q (w 0x1ebc2b6862d0c3a 0x159a002c7bf000a 0x161c629456d8b12 0x143e78bdf0fbe) (w 0x14ac55a4bf38fa6 0xcec2e983d10ca2 0x159c2b487e3020e 0x2fcc2a382d91786))) (q (q (w 0x5fc0be817b0fa6 0x143e7806f0f6e 0x14fc228851e97e7 0x19e4245837b0a76) (w 0x13fc58d865f0c36 0x14ac36e87cb0e96 0x1f8c19d810f09a2 0x5ec2a382d91786)) (q (w 0x5fc007800b02fa 0x2fcc32a806f0f6e 0x2742002c0050f9e 0x67c42c81ff038e) (w 0x5dc321859717c6 0x152400287bb0fb2 0x5d43b8400b87da 0x41c038807d0272))))) (q (q (q (q (w 0x5f40bd82d915da 0x1bc3db80050f76 0x2c3d7866f001f 0xf9c1f687c70a92) (w 0x2e5ef87df00de 0x12b428783fb0a6d 0x1f2c3c784cb0a16 0x2bb40708101020e)) (q (w 0x5ec2c6800f05b2 0x1edc5ef87df02fa 0x257c2a9454780de 0x67c5c9866f8a9e) (w 0x13fc32185970a8a 0x1ebc26883f50f96 0x2e32a800b0a8e 0x314a2a3c54910b1))) (q (q (w 0x3c620400b8016 0x1e3c4f880e10592 0xb240e685488e97 0x1ebc148819f03f6) (w 0x1f1c3a585850b1a 0x121c24987cb09aa 0x1f7c00586230c72 0x2e00287bb17be)) (q (w 0x15264e88bd9043d 0x7ec2a781c70b9a 0xa443218545033e 0x5dc2c2858d0f5e) (w 0x1eec5ef87df0fb2 0x71c2a4474b800a 0x5dc14885cd03f6 0x153c00287bb0fb2)))) (q (q (q (w 0x165c2a28643033e 0x1dc608384ca8a93 0x1f3c3a587bf001d 0x193c130474b8016) (w 0x2343e58b69187e 0x1efc09c840b09b2 0x5ec16c810702e2 0x1eec03787b702fa)) (q (w 0x151400587cf000a 0x1ebc3a587c70b36 0x11845f3400b8a92 0x5c4609408d8afa) (w 0x190c1978bd884c3 0x190c04585468a93 0x1d2e1fb85368a8f 0x9f42d385470405))) (q (q (w 0x1f640bb819f0a92 0x240a0bbc0050f76 0x41c00287bb0f7e 0x16240078c52800b) (w 0x2f7c3ef800b0fa6 0x151e0b189e2801f 0x142c25683f918a5 0x38408087cb0f1e)) (q (w 0x1c400287cf001e 0x5ec3eb8aed0ad2 0x162403787b702fe 0x2c3e981770f5e) (w 0x28da002cbdf0fbe 0x2e3c53889d106b6 0x3e49d85da8017 0xfba037c3611211)))))) (q (q (q (q (q (w 0x5ee2bd817788ca 0x5fe08e808b0271 0x143d98179188d 0x178c23d400582fa) (w 0x2440cc820282f3 0x11962ee8b8082fb 0x11ee09c809b09bd 0x19723c7c64d1191)) (q (w 0x199c30d47af8c9a 0x1ede32b8a328f67 0x18dc2608a410205 0x195c16f82e1020e) (w 0x18845c047bb8a2e 0x1a8c2cc85dd0cba 0x11962cc84648c43 0x1a6a2ccc04b079d))) (q (q (w 0x171430147bf8cbe 0x150e1d585428f8f 0x1cf239cc3ab0e71 0x4045e843ab8756) (w 0x188632786208e7b 0x2d1a3e5c29514f1 0x192406d47cf8c9e 0x1f5e3278aaa8fa7)) (q (w 0x2d02140c6470501 0x1a9c00547d98c9e 0xcde32b83368017 0x1602234c65508d1) (w 0x2a422bec57d0c52 0x10943ec45818c8e 0xcde1b883368fb3 0x10721b8c509164d)))) (q (q (q (w 0x2e523efc4f509fa 0x4ac40c47e394aa 0x1af41d5861a90b3 0xf641eb810905a2) (w 0x1c25d84bd1136 0x12241dd8005059e 0xcb2464c489094e 0x1ab2519c0ef01d6)) (q (w 0x1d0c3ac46ad800a 0x29062d581fa946f 0x29c617582ed05a9 0x9244e6c9cd0acd) (w 0xf5c2b24a798496 0xff42438aac9523 0x18542544aab8976 0x22c0e481fe955b))) (q (q (w 0x7400a810495db 0x194424c84ca9637 0x2af655e841c8933 0x2c9e00286bd0d5a) (w 0x2d0608482a105b1 0x2d1e28489af094d 0x1435786cb01e1 0x2e3e11181949703)) (q (w 0x27d25c9c6e90329 0x4040ce8a630b4e 0x10b41d689f6972b 0x18e408b89f78842) (w 0x2840cf82c9030a 0x2f0e5ca81010c8a 0x18e44fb808b1205 0x2840cf82c9030a))))) (q (q (q (q (w 0x2f0c5ca81010c8a 0x1a44346863a93ef 0x1a462f486a08d1b 0x286a5cac19f03f1) (w 0x286e32785830b7e 0x8400d80250ee5 0x13fc29b4bc38f12 0x4240858b8097a3)) (q (w 0x2f7e190867897b3 0xb5c16a8057021d 0x2fce39a83e097cf 0x302629e84370a75) (w 0x28ba4d6c0051359 0x144034a2f800a 0x251e0028946900f 0x4a357c0050d5d))) (q (q (w 0x143584013800a 0x251600289448d63 0x1aca35ec0050d79 0x1435c46b3800a) (w 0x1c0e00287028d73 0x1bfa382c0050e09 0x1435b46ff800a 0x1bee00286fa8d6f)) (q (w 0x26ca106c0050419 0x1446f49b3800a 0x2cbe0028b2e91bf 0x2b4a571c00515c5) (w 0x146164ad3800a 0x301e0028c069827 0x2e125f6c00517d9 0x1460a4b85800a)))) (q (q (q (w 0x160028c36982b 0x220a616c46f11bd 0x80261bc4db09a2 0x1c0a61fc08b0392) (w 0xf6c2b44c418d72 0x17643598760988f 0x226449c845707b2 0x313613a88de9893)) (q (w 0x15140e585970af5 0x315604a81f898a7 0x181a2f5c5eb0c0d 0x1b02119c23b0466) (w 0x1ae43774c578d5e 0x19244464c598326 0x1af420e4c5b8c8e 0xe2419e8b2e98bb))) (q (q (w 0x5a45a24c5f870a 0xb6430b856698c3 0x18dc3128a5698c7 0x80401e81fa94af) (w 0x26ee0c189ba98cb 0x18e4315812105c5 0xaec0188c5898cf 0xaec40b4c598572)) (q (w 0x31a633c86130cc2 0x31ae28e83d30975 0xf5c1ec8c150755 0x233e35888ce98db) (w 0x15fa1aac20d06a9 0x31be32a81cd07da 0x1cea638c0cd1701 0x1762639c5150a22))))))) (q (q (q (q (q (q (w 0x70c4bc4c758496 0x25e632682df05c6 0x142c63bc0ed1269 0x2d663288b5898f3) (w 0x206a63dc3b718b9 0xd7c414481b8cae 0x31fe2df8bb898fb 0x1fea640c1cb0b05)) (q (w 0x3b43d44c838522 0x16fc02e857a990b 0x16642a7405d8b82 0x17042de84250a9a) (w 0x321e1b088948b33 0x314a644c58d1905 0x13fc2544c538cae 0x19042ca8c0a9917))) (q (q (w 0x226a605c5c10b7a 0xd9c44a8c8d8a2e 0xca43d44c8f8676 0x324e03183ee9923) (w 0x303a64acc911389 0x19042a7854d0522 0x16142e085bd042a 0x153430e8578992f)) (q (w 0x21ac301840f080e 0x16f42df85851912 0x323c44044078b82 0x17042df8853191f) (w 0x195c5544c998b2a 0x1f430e805c9553 0xa542c88bc30b32 0x10bc215842504d2)))) (q (q (q (w 0x38446d405d90d6 0x250c08381df0272 0x326e038829905ae 0xe3c20384a100b9) (w 0x224414887fb1932 0x1344647405d98fe 0x31fe2c8857a880f 0x17602e840710ed)) (q (w 0x1f4203c4d910d5 0x32662cb854e991f 0x16fc2bd806d0af1 0x302c4354c9d8b82) (w 0x3844f887a8993f 0x1cec39783e09943 0x32862448ca09947 0x2252652c7390e75))) (q (q (w 0x10241f74ca786ce 0x32a607e8a768813 0x2f0c655c07d03e1 0x67c0c487fb052a) (w 0x109413486430aaa 0x17042de842f0856 0x2224448886b0b0e 0x134426a83cf00ba)) (q (w 0xe2c654842509ae 0x166626e85989953 0x32860808ca110ed 0x1a1c2afc55f05a9) (w 0xcec65386610c36 0x20a416382970912 0x1744448ca111e2 0x32b61c58ca91102))))) (q (q (q (q (w 0x1fec657c1b505a9 0x20a4656887713ee 0x328416388f1052e 0xe2c65488810676) (w 0x23221c5c05d1112 0xe2a464c6610a2e 0x6d40f7438b8c86 0x32b614c8cae9953)) (q (w 0x22b44144c7d98fa 0xa4463e87fa995f 0x204c02e88890676 0x47438f405d8716) (w 0xa544d1438b8226 0x16f421584250b7e 0x31f62c48c829347 0x16f41e186410a99))) (q (q (w 0x32c64358c838b82 0x245c301840f1345 0x16f42df86a90b46 0x32ac435440f8b82) (w 0x10ac14a8bc304d2 0x153c0c48425085e 0x14fa4d1c5bd0b82 0x1ea4655c1670a02)) (q (w 0x11b44d18c8310ee 0x1fec2de85bf0c06 0x10bc21582951786 0x62451549a3884a) (w 0x16f40f884031457 0x59c29f4cb38b82 0x1f423b8cb2996b 0xf5c0958b349967)))) (q (q (q (w 0x20a41da82df07fe 0x6240d581b50aaa 0x10ac21281f103de 0x1f42e085bd085e) (w 0x9a44d185a510d6 0xa545e187fb00ba 0x31f4212842f0856 0x21aa4d1c40f1122)) (q (w 0x20a2659c3c31966 0x12b407088f116d6 0x303c659887709fe 0x15342a783b50312) (w 0x9a44d186010726 0x1fec2e085bd042a 0x10bc21582951786 0x103c4488c7d084a))) (q (q (w 0x145c26a8b349347 0x180c23684ff0a6e 0x10ac21285bf0b4a 0x20a2301c5bd085e) (w 0x2cd60d581b505c2 0x180c435807d03de 0x16fc2e18699112a 0xadc4d385508c07)) (q (w 0x246c59a81eb0312 0x1a9c300889509fe 0x190440988770c06 0x268c30e86250c86) (w 0x2f0c207889118fa 0x10ac2128269052a 0x1fec02e85bd085e 0x180e0da8994881f)))))) (q (q (q (q (q (w 0xb8a4d1c3150e05 0x153a4d3c2e1176a 0xa442074b358c3a 0x2dae2d68c82881f) (w 0xb8a5dac65116dd 0x196431d48b5916a 0xa8c2e085c30926 0x2dac43b4c7d8c8a)) (q (w 0x32ce605887696d7 0x32ca65bc64f0d31 0x18741644cb392b6 0x1af45f94cb98c5a) (w 0x103c2c888889977 0x282650482e8997b 0xf3a515ca2b07fd 0xb0c2aa8cbf8092))) (q (q (w 0x17042de84250c86 0x62459a857a9983 0x1f40f781f10356 0x2f0c2de82691912) (w 0x224414887fb052a 0x170420788890fa6 0x16fc212842b085e 0x153c607854c966b)) (q (w 0x17042de82151787 0xac42bd861d181f 0x222414885bf0b82 0x44c1714c89881e) (w 0xf1464e871f03aa 0x153c2a8861d0c4a 0x32240d581eb0312 0x1742de821904d2)))) (q (q (q (w 0x103c44482910ff6 0x322659a886b0b82 0xf440ea8a4513d9 0x18942bd8579193a) (w 0x325c43b8c0f0c3a 0x21ac42988811912 0x17410c8291166a 0x170420788890562)) (q (w 0x39c43b4a458b7e 0x303e09d815a966b 0x23ba522ccbd1489 0x12f2477c71f0716) (w 0x2a141c54c898212 0x204c151865705ce 0x103c444805d148a 0x325e26c88768717))) (q (q (w 0x143c1e883ef117e 0x193c3508bdd193a 0x170421585bf0b86 0x12245074cbd896a) (w 0x136434f8877117e 0xf441f781d5051e 0x8642bd8579193a 0x10ac2e08171096a)) (q (w 0x103c444838b0b7e 0x3f438f4a0f80ba 0x19c4aa4cc381ee 0x2552662c01d00d6) (w 0x331e00e806900ca 0xb140ae80f71711 0xa3c0f9869f1972 0x87410c8cc703aa))))) (q (q (q (q (w 0x204c02e842f0856 0x18740b8838b148a 0x32cc1f741f38c5a 0x7cc2be83d1198a) (w 0x10ac21784b5043a 0x222465e88950b7e 0x14bc507805d081e 0x15ec32786551102)) (q (w 0x1704217842b0b7e 0x22020f9c40f1112 0x7cc2bb83e7141e 0x2e9a2bbc40f1112) (w 0x46c0ea828f016a 0x7cc2bb83ef1576 0x5c402e842b0432 0x15de07b814483e7))) (q (q (w 0x57c05a80bf0272 0x10ac10e821902b6 0x130c0b8805d085e 0x10ac0f984090236) (w 0x2fc5228812817f 0x7ce65b8894817f 0x87445f850f1989 0x22041e8805d085e)) (q (w 0x103c44480bf07da 0x204c08089028813 0x2fc0358063148a 0x1e2205fc40910ee) (w 0x4e40f78175191e 0x16143fd806900c2 0x15e40d581f703aa 0x170410c85bf0b06)))) (q (q (q (w 0x2fc207888904d2 0x291440981010716 0xc2c48f87a88813 0x193c16388951207) (w 0x191408084090c5a 0x103c4448a451026 0x283e1858a4e8813 0x283c16380e11161)) (q (w 0x195444a88810f52 0x293e30e862d0c9e 0x328444084d51981 0x9a42c281eb0312) (w 0x6ac2bc81f70ff6 0x102443b8a4f0b06 0x17042df840f1112 0x2e9e5228813017e))) (q (q (w 0x2e9c1c98a0f03e5 0x16fc02e85c30f52 0x102443b840f1112 0x4e41c882c280bb) (w 0x1fec0f5818900ba 0x75403480610b0a 0x160c2bc81ab03ee 0x29141c58813149e)) (q (w 0x9a42e082190b7e 0x21dc05f840f1112 0xc8c3d4405d8812 0x16fc2e189fe817f) (w 0x1ea40b48c1083e7 0x17602e883d04d2 0x25820fbc1690f51 0x2aa21c5c5c10b7a)))))))) (q (q (q (q (q (q (q (w 0xb521c8c5c10b7e 0x193c350440993ba 0x170c19d8343112a 0x8a437d440f8b7e) (w 0x195c64049618de6 0x1ea24ffc5c10b7e 0x237a0b2c78902ca 0x2dbc44a4a458682)) (q (w 0xe2e321838a949f 0x293a554c4b905b5 0x16fc2e1833b0686 0x2e9e08d8138949f) (w 0x293c1a186511129 0x320609082de949f 0x1ea2647c5871961 0xdcc6154cb198c2))) (q (q (w 0x32e645088989967 0xae265ec6410a9d 0x2b9c4904cc9831e 0x1ac446a4ccb836a) (w 0x28c61eb8a3091ab 0x293262bcc570101 0x28c2526c3df0216 0x22044148ccd836a)) (q (w 0x1a7432886530a1e 0x333e2df85c30d32 0x19d2668c5a510d5 0xb52669c66309f6) (w 0xb12573c1b515ce 0x102266ac61d0c5a 0x6d41a18ccb1552 0x335e0c482b89553)))) (q (q (q (w 0x166266cc6610ced 0x129a2ccc63d09b6 0x13dc5174cdb8912 0x226430a8a9099bb) (w 0x33862878a3899bf 0x14da2ccc5a30b31 0x19c1f84ce38a2e 0x339e55d888099cb)) (q (w 0x2e8a674c38b0ff5 0x28bc3424ba38a2e 0x33ae330853109ee 0x1a12676c29b0571) (w 0x1d52677c5190baa 0x16943034cf18d6e 0x33d6358870899e7 0x1aca67bc9750f51))) (q (q (w 0x19d267cc6ff0366 0x19da67dc66309c6 0x27fa67ec665062a 0xfba67fc88907a2) (w 0x27fc2d082df00d6 0x27fe21583910396 0x7ca5dacbb51129 0x7ce28b88950ca6)) (q (w 0x213a680c4fd0a7d 0xcec1c24d0381c2 0xd1419f87029a0b 0x330c5fb81d69a0f) (w 0x57c32b8cc70d3e 0x87410c82e705be 0x342608c842f0856 0x7bc085802d0d65))))) (q (q (q (q (w 0x93c16d8b4103d6 0x1c043af85d918ea 0x342e42a85b30e76 0x2d2686c489168d) (w 0x8645fb81390116 0x258c0ad85770856 0x86410e8377085e 0x15de32b82e886ef)) (q (w 0x22c04880a10e3d 0x286c206857a9a1f 0x1e2413b8ca91112 0x1f742df8215012e) (w 0x103603885c1043a 0x6d41eb8a2b03d9 0x21ac64985831112 0x16f421585bf081a))) (q (q (w 0x103603884b50b82 0x1664448858d19d1 0x59429e4a2b8b0a 0x33cc0b2c46d0906) (w 0x1742de85bf1927 0x2dea679c51719d3 0x22641e888890cae 0xcec5bdc8a11272)) (q (w 0x14bc2e085bf1a12 0x145c25a842f0856 0x11dc3c44d11912a 0x58c0b7853d1a27) (w 0x145c679886b1a22 0x7dc6044d11912a 0x240449c84571a16 0x2aa41a188a10d16)))) (q (q (q (w 0x225428b8d111052 0x240c1444d118ff6 0x5c468ac05d1136 0x225428b8d11107a) (w 0x345e0b286069a23 0x228444c8c9310d5 0x16f42df8d090676 0xa8c40d888900ba)) (q (w 0x14bc28b8d110232 0x225425a842f0856 0x181c2d8886a9927 0x14f43c4846d08ee) (w 0x16fc649816302de 0x225428b805d0b7a 0x31343c44c939a22 0x5bc22b8c09070e))) (q (q (w 0xddc127893902c6 0x1024450868b1202 0x20a449f8343020e 0x16cc1bc8b011926) (w 0x10bc215852f10aa 0x344444a8517096a 0x34540b189e486ef 0x20f44fb88770a2e)) (q (w 0xdde44a8d1106ee 0x199c24788991359 0x276c1c4827111be 0x7dc29e8c0908de) (w 0x2c0442a85b3068a 0x1fec679886b0a2e 0x313644a83771026 0x145c2e085bf16f5)))))) (q (q (q (q (q (w 0x2254679886b189a 0x1e2413b894096f7 0x25060b1816f0f52 0x312423983b90805) (w 0x33cc22b886b1a16 0x1a2c4808c9b1272 0xd0c08481ad1142 0x20a4554893f12fa)) (q (w 0x21543fd894116f6 0xddc40988950a2e 0x2aa630785669283 0x16f42df85b11a2d) (w 0x28c44444b7b80ba 0x12d461589ff0356 0x24e444c8cfe93ff 0x21ac4ff833b1142))) (q (q (w 0xae2624c51716f6 0x1bec35883190322 0x93c2b181bf0de6 0x42c450868b1272) (w 0x24fc4be83430212 0x2c0442a85b30532 0x312441441918a2e 0x22544a081db0322)) (q (w 0x22d249fc3771026 0xb7c03281d70cae 0xd7c08c815f02b6 0x22d60b8842f0432) (w 0x62c0028c0b1669 0x16cc4e282b90062 0x2d024a0c29910aa 0x22240028b35836a)))) (q (q (q (w 0x2504018818b1817 0x21542d989c50572 0x4244d949418532 0x21ac00286ff1367) (w 0xae44a080310316 0x145c42a85b3138a 0x31261a483470532 0x2d434f8cc50af9)) (q (w 0x16fc2cd86070906 0x10bc215821d0432 0x21da34fc05d0b7a 0x169464188db1466) (w 0x29345a086b9031e 0x57a519c855036a 0x176434f845713c2 0x10ac2978a331112))) (q (q (w 0x29a428b84b5085e 0x1c3438287670e06 0xcec0b883270d6e 0x204c624893f107a) (w 0xd1c1a485b306ee 0x1f4200469f912a 0x176429e83d302da 0x333428b85b31826)) (q (w 0x1b9c3b3869f10d6 0x283419387030e0a 0xd24624866114d2 0x225428b85b3068e) (w 0x1a7e49f83771026 0x22241e885910af9 0x228465681ab1272 0x22d4414869f1286))))) (q (q (q (q (w 0x10bc215852f0b7e 0x204c44a8517096a 0x1fec49f883d06ee 0x246c27f8c968d3f) (w 0x21ac02e83970616 0x5c428b835f13fe 0xae43308b848e1b 0xd1c1a483970616)) (q (w 0xa6402e85b30676 0x5c438688291136 0xddc40988950a2e 0xdde49f883d0d3e) (w 0x233a34fc1f319d1 0x6dc30c84911992 0x215444c88a51462 0xfba386c1f3059e))) (q (q (w 0x164449fc579193a 0x1a7c435870d1112 0x204c2e087fb063a 0x10ac2df86531542) (w 0x1a7e41e8377096a 0x21ac51881ab1965 0x1a7c3eb8b7b1112 0xddc0f985c1107a)) (q (w 0x18401f88ee8d3f 0x3840c485550272 0x17042de82bb0572 0x18941cb830b05be) (w 0x23140b88813052e 0x1a7c1b081191542 0x1a7e1bb805d0ca6 0x16f42df816515e5)))) (q (q (q (w 0x8b4620470d80ba 0x32a40f5867d005a 0x21542d9837d0a66 0x22240da8341067a) (w 0x19f23ebc50f081e 0x1cdc281853f0872 0x29345a087d718be 0x14442078889036a)) (q (w 0x16cc658850f0a2a 0x1f5e34f882910aa 0x19c4f0c5ff018d 0x286c2bd840d07de) (w 0x8743ee85bf042a 0x12d402e85c10856 0xddc327869f1052 0x327403289e080cf))) (q (q (w 0x1c3403381d500c2 0xddc02e82190c9e 0x101a033c7fb0d3e 0x19c44481b51462) (w 0x16cc61988770c8a 0x1e241c2816310aa 0x20a43eb838304ee 0x1ae2033c7fb0d3e)) (q (w 0x3d40ee81e3006e 0xb5461e81091832 0x22a421e84410da2 0x19f459788df0c26) (w 0x14cc57889b90cf2 0x21542d985150a22 0x5a41c1826b04e2 0xde34f8829070a))))))) (q (q (q (q (q (q (w 0x193c2c1829f0db5 0xf5c1e9888911be 0x140c27b8aab07a2 0x59429b886b09e6) (w 0x21dc304864508da 0x9ac01b8c3300ce 0x1f5c1c1827704e2 0x17042de85b30b7e)) (q (w 0x20a41bb805d10aa 0x204c3fd8ca10d3e 0x16f42df8b04806f 0x2fc01b406780ba) (w 0x2fe27c87a8806f 0x80c0fc859d03b1 0x45c38f819d01eb 0x86404a8bf70222))) (q (q (w 0x11dc435421980ba 0x2752203c53d16f6 0xcf446f440d8a06 0xe241c2824904ea) (w 0x1a7c41488550b66 0x9bc1a0838684eb 0x9d418883210e0a 0x1454288840d083a)) (q (w 0x7dc10c8789080e 0x16cc41e80371942 0x204c34f882910aa 0x86602e8b96806f) (w 0x21aa01bc377006e 0x1bfc4a080051366 0x63c0c5833d0682 0x21542d982b90706)))) (q (q (q (w 0xdc34f88290532 0x9d608586b284df 0x1bfa203cb41179e 0x101c4a18441867a) (w 0x63c0c5826b03ba 0x21542d982b904de 0xdc34f88290532 0xdc3fd883d13b6)) (q (w 0x22246678cd084df 0xd9c3538cb70c0a 0x1742de85bf0b86 0x302a203c3770ff6) (w 0x16cc19e8341081e 0x7744a146db90aa 0x63c0c586db0706 0x143c18e82990572))) (q (q (w 0x1fec203883d04de 0x9be01b869f1052 0x16fc2ce864f127d 0x9e2203c5c10856) (w 0xe14384822302d6 0x42416986b10706 0x2dd451881bb114a 0x2dec43584071112)) (q (w 0x215415d82b90062 0x20a414c8377096a 0x9bc0ed80370d3e 0x20f236dc03713b6) (w 0x8661bb86db0432 0x1b6e2d98bf50dfd 0xe22384c1bb1499 0x1b6c1118c3b0a66))))) (q (q (q (q (w 0x1b6e14c833d0682 0x42c0848cf504f1 0xb5c123822302d6 0x1b6c1c183851286) (w 0x215415d82b90062 0xdc34f88290532 0x20f410c826f03b6 0xde01b883d13b6)) (q (w 0x9be12682530acd 0xdc1b386a70d39 0x16fc1bb82190a1e 0x8660fb8384806f) (w 0x196409082e70676 0x2c9213cc0371102 0xdde15c81eb052e 0x16f42df86ab0c09))) (q (q (w 0x21da34fc59900ba 0x1c3607386db89a2 0x222442a85b3128e 0x1dc38686b28faf) (w 0x2fc20e470d90aa 0x14ec29e8c0908de 0x1f5c38681ef06fa 0x1c1401b888110aa)) (q (w 0x9e44098b010dfe 0x2fe43585b3068a 0x201c30b81b7188d 0x222443580bf0576) (w 0x62c34f85910b4a 0x204c42a85b3031e 0x22541a287fb04f2 0x33ac4d640bf907a)))) (q (q (q (w 0x2c3429d853d1812 0xddc309837d04e2 0x225458080bf0572 0x196409088550b66) (w 0x204c19d80371102 0x2dbc3fd883d04f2 0x220432c85bf0b86 0x80a05fc33b006e)) (q (w 0x62404883778b4e 0xaac0e482b90e3e 0x2fc17182df052e 0x220432c812100ba) (w 0xcec13c8813006e 0x2fe41e8219107a 0xdc4408a4f0431 0x2fe41e80bf1052))) (q (q (w 0xe0c4a181dd0571 0x2f9c00986d88433 0x15c066803104f3 0x271445689430572) (w 0xfc1e745b38532 0x59c3d4403f89a2 0x134427f88768d3f 0x2ed234fc69f0a76)) (q (w 0x1e240ba83971206 0x1742df85c30d3e 0xcec34fc0371102 0x321443b470d817e) (w 0x1a7c05f47d789a2 0xd8444d88948fbb 0x1f763ee870d017e 0x6d4444865518fd)))))) (q (q (q (q (q (w 0x22042e085bf0356 0x13fc33c4807806e 0x201c16a86131207 0x21dc3ee88290e1a) (w 0x1fec01b888109a2 0x17409b8b948fbb 0x25060b18cf6927f 0x25d454781670f11)) (q (w 0x330c49f87a90156 0x854687813901fa 0x21dc4a0805d084a 0x22043ee811b13ee) (w 0xb8a4d9c0bf006e 0x275614b89dd190e 0x189447780490aa9 0x16f416f82e30392))) (q (q (w 0x21da4eec6590b82 0xd7c4ee49419282 0x4e4268894093bb 0xb7c0e488ef0122) (w 0x6244ee835f0cb2 0x19644ea87d7057e 0x1f5c2d988288faf 0x1c3401b888110aa)) (q (w 0x2fc3ee89b31026 0x41c0908cae817f 0x1c3401b8881017e 0x33da05fc9b31026) (w 0x31f42d9c87703ee 0x16ce08085b28e1b 0x1c3441488070ff5 0x23523ebc0371102)))) (q (q (q (w 0xdfc0f7807700f6 0xb6c16a82a113ca 0x1fec05f88550fae 0x204c3868829149e) (w 0x21ac36d80371102 0x1c3601b888109aa 0x2fc18585b317c5 0x2fa2d9c8130e1a)) (q (w 0x2fe41e85b313b6 0x329a2d9c3bb0959 0x2fc34f833b1136 0x1a7e2d28932817f) (w 0x330c0558135155d 0x174212821501fa 0x288415180371102 0xe1c18582770f12))) (q (q (w 0xb9c19d81f7070a 0xdc44086590546 0x135444041f78ff6 0x201c0f64215806e) (w 0x1f5e1918bfa8e1b 0x7dc4148a4f0f52 0x20f401b88811026 0x1f760b58bfc83ef)) (q (w 0x201e58386191305 0x20f40fb88ef8f52 0x250601b8ce683ef 0x58c0ba8d130a7d) (w 0x16fc2e18adc9367 0x2fc28780371102 0x283c0b883968b87 0x170e02e85c3112a))))) (q (q (q (q (w 0x1c7e66188e50e3d 0x186424683bb04f1 0xdc42a84a9095a 0x1c438648558a02) (w 0x13c42a80e10272 0x33040c481a70e3e 0x21ac4d984a10c86 0x20a42e1833b042a)) (q (w 0x8563d485011282 0x283c1c68b591129 0x22043d485c3042a 0x1fec05f850f006e) (w 0x143c45a421583ee 0x3b464882ba871b 0xe3441482990f52 0x2fc0fb82151026))) (q (q (w 0x7de01b88810db6 0x14fc23685a70c0d 0x7dc02e85bd0b7e 0x1ea4280883d02d2) (w 0xe366878138842b 0x143c49f806502b1 0x51466181f7017e 0x5c4217821d01ee)) (q (w 0x26cc1c6421d842a 0x220410e84d510d6 0x14040fb8215006e 0x13541f8421d8f52) (w 0x30ac26581cb071b 0x19644c1848706be 0x143c01b88810856 0x1ea40fb8215017e)))) (w 0x5fc21d1026 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144294180267714720978730915843553859092484),(3,1491011),(5,9408893426019696132256),(6,67),(7,311994441502525245713119985710),(8,1148555359906676919),(9,1805979735667294212),(13,1053962173398220933),(16,1053962173398220935),(18,1053962173398220947),(19,80273342496796),(27,15771435095),(28,7674638256168252850309),(29,103366240837765),(31,968386083494076553),(33,62870636617056572025143429),(46,1925297),(51,129208120058001),(55,9445881489759424290976),(68,7674750854956036792455),(70,589329584920792349826102902918),(80,12148088979),(92,1148555359436914878),(95,8670793955847663583317),(96,6493974569610130817159),(98,9408902454111483855017),(109,9187586565073144701154),(122,55012618830098828113281158),(129,572017632124526614),(148,127008023060646),(178,1058460824886820929),(185,70729281746455554384216209),(187,1076477972109123718),(188,9445881511201511907504),(189,4990047236500344315685013342699654),(190,1044931882184417413),(191,824251651279978631),(200,71029077767203091640655912),(201,1315075283132653572),(202,1315079681447600132),(212,810742502202318980),(215,3837138965954975301639),(222,727940178971584252433408524294),(223,10847144907794660253702),(224,10847144912193109417990),(226,8781713156154913759408),(231,3006791),(234,819750800968704134),(235,1035923583082487942),(236,1035927981531652230),(249,129204897964119),(251,129203891781736),(260,4021858626415561875526),(261,1432213955031851062),(262,1806001728584532012),(266,1058451475615514709),(267,12685050031),(268,19647332235249081842548777),(270,1058445428301561941),(281,1071984268623061157),(300,9408970012502665863330),(304,8633945524590058242210),(306,631423777164660390964994629766),(307,9445786914167115235473),(311,468430992672546863),(314,119989097627488584571437060),(316,212945636320753039272520499204),(318,8633945523490613698722),(320,9408965514402811355326),(324,869298093987987519),(343,837769598330101906),(353,103366241058964),(358,12886450356),(367,104465886920854),(371,1107989974220185750),(375,441397847553171511),(378,11732696752056584101934),(383,292766963879641105),(384,1144031967324389429),(386,9076897086833086128283),(387,87970997764105),(409,9003056067342384013476),(411,9445881510650816422063),(412,1099005867595505828),(423,106115690905654),(425,45633893752854),(426,38085074311363111413989420),(428,1053948428495978658),(429,9408893426020367302818),(437,135252682399922),(440,5704917069),(443,96768365985928),(448,2398355985747239239697),(453,129208187003049),(454,1035946125621256326),(456,1058473471284535465),(462,1153027620231151761),(465,80273342496835),(469,27381252195),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(478,1459208065542299652),(479,1459212463857246212),(487,954875284611965060),(496,12027736546106405347334),(497,12027736550504854511622),(503,963883583378350214),(504,1035941177416278150),(505,1035945575865442438),(515,9408897950512259334313),(516,572008833883758630),(518,5167644689),(519,8671010168207565119543),(522,74357719601440902302261449),(524,99517749035156),(526,15053020595190753755202),(528,923326993851793540),(531,932334193106534532),(534,986377388634980484),(536,119860593524899),(544,119687567144360528807575596),(546,1153052362061488304),(549,130303671771268),(556,69824827482127),(558,1107986125593690175),(559,38387453479846891496267846),(562,140204444541154),(564,571993285661066193087746924678),(573,74961296977426596993613972),(588,9408839397120100843670),(591,981902380739747986),(612,87970862522377),(626,52232909922324),(629,1144036915261587611),(673,27112816739),(675,14966595676),(676,106115422920873),(680,129757942939812),(683,1071984270166614182),(687,4095641109555126394930),(694,4464607518428148080678),(695,633902378359536635932738773170),(697,69824693051421),(699,8523251546600273920150),(702,1071984270166769830),(704,2089209),(716,2040043),(729,414377899861377029),(740,200118431744044),(748,1648378493358686254),(749,1648386740299874350),(757,628944875140655635248625090734),(769,463901001746030614),(774,1153049061915992240),(784,17114800359),(823,73753035303672658330419332),(824,139654822838458),(838,77682892848727232232439986),(839,99517748904069),(840,77078245480481981489201327),(846,1153061708313116862),(847,124259109773476),(854,22972247214609227875139588),(855,1751936540138848260),(856,1769950938648330244),(857,1787965337157812228),(858,9187523508076727451740),(859,1751958533056086060),(860,1823994134176776196),(861,3318039),(862,1842008532686258180),(863,7748447747163028619411),(866,3318025),(867,1153061705090981983),(868,74357940935341590908985522),(870,3252501),(872,3318037),(873,3350805),(875,3252503),(877,15772344404),(878,3350807),(879,3318043),(883,3318049),(885,3252517),(886,3285285),(888,3350821),(890,3252519),(892,3350823),(893,1769972931565568044),(894,14352044320389790793794),(895,1783483730447679532),(896,14499618272979467206722),(897,1819512527466643500),(898,1842030525603495980),(900,468430991934283783),(903,3219773),(905,3187007),(910,3350847),(913,3219781),(914,3252549),(915,3318085),(917,3187015),(919,3252551),(920,3285319),(921,3318087),(923,14942340130748496445506),(924,26643054691),(925,14610298737421724516418),(926,99515802632276),(927,3187055),(928,262470492148165809933201719312),(929,3318097),(930,311992929939422362203222278210),(931,3318111),(932,1098994319703179412),(933,423388947407233093),(934,1148524020133838998),(935,80273342496875),(936,756685010740740136),(942,900800198816596040),(945,954843394345042004),(946,864771401797632064),(948,1143994578694602878),(949,963850593599782998),(950,819735405523927094),(952,9076798001593970114583),(953,657604719426961424),(958,292768064196575261),(959,8634116662475879710870),(967,1153058410180567209),(973,1108001519562055830),(974,1035908187637710950),(983,1153058410180968631),(985,572011034853392434),(987,1071984270166646959),(989,8523251546599468294231),(991,9445881518899099844731),(992,810728206269186100),(994,9482747974450886811784),(995,1153052362061512813),(997,140200686092433),(999,140204444541150),(1001,1121527164670107874),(1003,4362584093),(1004,9408879921819226218658),(1006,35738288988177),(1007,15053020596840490975298),(1009,1035937876733272169),(1015,864791743903596608),(1027,46733606690845),(1037,1040432131183288470),(1038,1117012568181407864),(1048,1116993323036344440),(1057,100617461989524),(1058,8560329705973257527462),(1060,8560329705973257527465),(1062,130305014341818),(1063,100617462030484),(1064,105565264355476),(1065,8781695141208057897161),(1067,1148555906575147156),(1068,968379483134885942),(1070,1116972980930379896),(1072,77077654900915705845399702),(1100,463922444504809545),(1101,8523595838),(1102,51682885672982),(1103,59379802611780),(1104,69825297276990),(1105,3837386676579804168214),(1106,463922444504735766),(1107,1153061708313116883),(1108,67624126308374),(1109,51682885394454),(1110,34088551882774),(1111,50583374045204),(1112,47834460299284),(1113,10134519894),(1115,527425932019624851274736910463),(1116,16710795336),(1117,8053751880),(1118,98961684234292),(1119,51682885673030),(1120,1148553160883421371),(1121,140200014823574),(1122,140200014921878),(1123,968378385771675798),(1124,4685887373722404855863),(1125,140754602696880),(1126,69825297129527),(1127,2435213424755130548228),(1128,81919253839900),(1129,1112523260997050516),(1130,3173137230899041058820),(1131,1040435979809603750),(1132,98964100153396),(1133,30240126828564),(1134,1143996227424780340),(1135,262470492037476332793191841836),(1136,1148549309102653602),(1137,9076622340864785694855),(1139,1098995419684708499),(1140,1148522370866495638),(1141,855784545856962695),(1142,106115154387079),(1143,129198321049653),(1144,1098981675453816980),(1145,1842001935952134150),(1146,1053947328648847525),(1147,855784546259771542),(1148,9408893424920318804130),(1149,9003002016999425859732),(1150,1044941227764777096),(1151,127554691555464),(1152,8523571262),(1153,8187977788),(1154,1148518522240155798),(1155,382843355748802580),(1156,1153027620230996128),(1157,968374537145335958),(1158,14429905059),(1159,1044941227764793480),(1160,905329639316308104),(1161,15905554492),(1162,8187715613),(1163,1121526065158439108),(1164,88515048603696),(1165,8523579452),(1166,1071984268421759057),(1167,8523317277),(1168,571992890495352870),(1169,936841641964216462),(1170,69825162911797),(1171,1157562007659987028),(1172,116553870221345),(1173,32989040255012),(1174,1121499673590669476),(1175,29140413874205),(1176,117110136520868),(1177,1044959372659728548),(1178,50581561843732),(1179,45633759518740),(1180,69824827506758),(1181,13540387581146570522690),(1182,274854729019115366590001463342),(1185,34088551882790),(1186,262468981064678267941168398340),(1187,2150190453584585897409895756611588),(1188,9664208929),(1189,9002970490152766119957),(1190,896273505820680260),(1191,609136625549232319139190980758),(1192,105007051849766),(1193,5368971293),(1194,67103426624814250410000526),(1195,91812912316438),(1196,1121496924677243028),(1197,69824827531334),(1198,1098977826827305021),(1199,1067469673342738564),(1200,10884056418588134064165),(1201,628940642424331266672850813070),(1202,8486403092793753395252),(1203,81919790981188),(1204,16845209692),(1205,15905800284),(1206,15905841244),(1207,609140252437304072374580330644),(1208,75566866777478066511241399),(1209,1107991623487602838),(1210,51682751021085),(1211,262470492037476336092465086468),(1212,616564868735153834017265303702),(1213,8523710556),(1214,571992890495377446),(1215,122601385640006),(1216,604184865207614306663943946248),(1217,46734747541533),(1218,69822679752751),(1219,50582434086929),(1220,77380034150470326601253037),(1221,140754200477928),(1222,35738289086496),(1223,12080128061),(1224,14227841108),(1225,1148555905367113890),(1226,30240126844950),(1227,16710811732),(1228,116556420513845),(1229,14026506272),(1230,1153058410315186357),(1231,50583239548948),(1232,1153027620096827559),(1233,14905446626656480772140),(1234,414377898519330836),(1235,74357424264358147099312296),(1236,12684574812),(1237,74357940935341591244529842),(1238,314473646127153998484904353836),(1239,67076383940677),(1240,32947139699609123953328172),(1242,1098981675453816996),(1243,105557411733557),(1244,6174695484),(1245,8634116660276118233255),(1246,47834460495901),(1247,1098981675453817005),(1248,4058752127208035762198),(1249,67623992074260),(1250,32989040254996),(1251,35737819324436),(1252,77078097897519442973646995),(1253,5704908832),(1254,4058752127206357917734),(1255,59379802611732),(1256,8633945525140149616802),(1257,50583239688252),(1259,382843355278901268),(1260,1098977826827509908),(1263,46734747738180),(1265,14966030368),(1266,6308929568),(1267,1148553160883396798),(1268,105559358087232),(1269,98962288320564),(1270,47834460635158),(1271,1143983580289581109),(1272,46734747344916),(1273,391851654179504150),(1274,1044959372659425413),(1275,117110941851817),(1276,69825163092000),(1277,636364051456599911014700556424),(1278,9261373532570748764310),(1280,100064081395765),(1281,74355948493288903081893908),(1282,83016819294246),(1283,30240126771220),(1284,609126650398519927660924878935),(1285,98960409002017),(1286,8523259933),(1288,9003002017000365522965),(1289,75566940623001156706558099),(1290,12080357428),(1291,136904701427878),(1292,8523260544995784310824),(1293,631419243840446821342454792354),(1294,100616052572296),(1295,117653516066849),(1297,62871669684270893737582734),(1298,1144050652847767612),(1299,46732801359901),(1300,140754200461543),(1301,129204763828297),(1302,1107994922022486151),(1303,314470321470415540720478142508),(1304,3837386689776091471910),(1306,4058752127206894788649),(1307,2990417),(1308,8523726942),(1309,9445786914167584997536),(1310,74357424264358147099336872),(1311,9076870067985174544455),(1312,1121493075581255844),(1313,12818833502),(1314,17614096554156082120668585983862038572),(1315,1053948428160475298),(1316,77379886400860857709117600),(1317,1040435979809603759),(1320,1148524020133937318),(1321,9076843046387409870919),(1322,1035937873579024425),(1323,107764153352301),(1324,1035945576267300947),(1325,1153052362330136752),(1326,1116974629257912402),(1327,9076843046387410083975),(1328,124807187701924),(1329,124806717800596),(1330,8781690634858913120422),(1331,9408911461862038323366),(1332,8523726935),(1333,3837283095438514528273),(1334,77379886400858108795830432),(1335,1040432131183132807),(1336,33539064520742),(1337,463918595878494230),(1338,4058752127208035786790),(1339,103366240927877),(1340,3837386668333064380454),(1341,1108016912255041711),(1342,1107986125795221654),(1343,1040435979809628310),(1344,100615380787239),(1345,74357940935336641697374386),(1346,12148162693),(1347,999899734335553686),(1348,77077654900917355112841366),(1349,1148524020133961878),(1350,9408893446911222489250),(1352,4058752127208774099017),(1353,1108016365787996358),(1354,106115154362518),(1355,8523726910),(1356,77380661402821425928437922),(1357,126450682830909),(1358,109955995148349),(1359,9445881521099733975103),(1360,17114259637),(1361,136901949841586),(1362,9002835366219214913669),(1363,824251100920053800),(1364,554003234286264358),(1365,40545916528959928319303275651009159238),(1366,54432000286740),(1368,1098981675319574661),(1369,752191854459879465),(1370,631423777755100336306609701014),(1371,490942942623146004),(1372,34088551628819),(1373,118210453495989),(1374,1010191111727405922576937549890),(1375,69825095532573),(1376,5963285945831363328468749115490310),(1377,108313439215748),(1378,3837386691973973729321),(1379,981897982156210240),(1380,247725470047715335),(1381,1144034165945630846),(1382,76774722469722402436710526),(1383,876604),(1384,117268165960611931365933084),(1385,38085074315869460290191404),(1386,876636),(1387,549493036112371767),(1388,6174507067),(1389,6174498845),(1390,9408965508355497582782),(1391,69827176046639),(1392,6174711875),(1393,32038895664264827462058000),(1394,9408839382824302059682),(1395,3837386676580274069545),(1396,30239858483222),(1397,247725470584791078),(1398,1044935730206638215),(1399,6174416941),(1400,6174548027),(1402,1004420927289540672),(1403,468430992672219143),(1404,9445881521099733917886),(1405,9445881511203122577584),(1406,8523702366),(1407,69825297104955),(1408,69825297129531),(1409,1153061707843354814),(1411,382841706011574301),(1412,1148544913740849353),(1413,8560194582591139094664),(1414,69827176292384),(1415,69823350923296),(1416,1004420926618452022),(1417,468417796855349256),(1418,108312969494662),(1419,3837107435808439205893),(1420,123314455468331288261861442),(1421,116560313360519),(1422,105011884277854),(1423,9076766462650871070886),(1424,9408947493956987895931),(1425,69827176292414),(1427,17613995152012189008475724079551266820),(1428,32947139699609123953328189),(1429,1837529677708247086),(1430,6174761020),(1431,14905446628855839596585),(1432,571992890025566240),(1433,9076843046387410460847),(1434,463918594066292755),(1435,12684615772),(1436,9408947493957323702462),(1437,50583642480708),(1438,77078097852481246535712930),(1439,9445881510651621875888),(1440,47832447107091),(1441,116004651442244),(1442,6308495389),(1443,67075914219597),(1444,8187813917),(1445,14942434715137905098818),(1446,14610393321811133169730),(1447,6107603012),(1448,1004420928631717972),(1449,1004420927826411592),(1450,140202162446514),(1451,77078245480477032680317118),(1453,134153036538019),(1454,954842291477553225),(1455,1130537659036631188),(1456,9076798001593969074199),(1457,959366236432547868),(1458,9445687834975312445456),(1459,35737349496864),(1460,609136625549358428175966994566),(1461,129206106529876),(1462,9445881521099733713071),(1464,4021732521227411881988),(1465,269898736994379865885369737277),(1466,463906499438460975),(1467,468430992672694351),(1468,1765480330611507246),(1470,9076667379610442653865),(1471,5172623582532897584992720542728230),(1472,19949194611137382822494212),(1473,67077457584181),(1475,51682751291421),(1476,119859452272786),(1477,127556503502957),(1478,131404995559591),(1479,1315079681783144452),(1480,15906349148),(1481,1747425245675167748),(1483,17114341552),(1484,9003056050848098713748),(1485,9113515823514512384134),(1486,135805256892580),(1487,959370086871089300),(1488,453124441610608634865467859014),(1489,6752080354657738350665),(1490,1099005867595309229),(1491,118208238616712),(1492,1153058410180968679),(1493,136901480038575),(1494,1099008067021627556),(1495,572013783364051017),(1496,463922444504834121),(1497,136905037242564),(1499,104465886789671),(1500,16712057063),(1501,1035925232349929606),(1502,50583642497056),(1503,6107619360),(1504,50581897322528),(1505,73753182904654541010337960),(1506,1126036811544150194),(1507,140203236450505),(1508,463901001544704022),(1509,69824693149725),(1510,696387),(1511,423386197419933718),(1512,6308929616),(1513,631424986976139899957829845014),(1514,572004987136647197),(1515,1153061707239112879),(1516,215421516141055859897210675204),(1517,5704802357),(1518,9408911461862038323398),(1519,67076383842349),(1520,9408884439714182586569),(1521,103366241099924),(1522,1153061709118496990),(1523,10256777048639016419346),(1524,103366241173637),(1525,17114341545),(1526,20272877106370138091793196425368715270),(1527,5704925252),(1528,140754602811582),(1529,15053002574194771812358),(1530,1787953244006555652),(1531,92918800089233),(1532,571992890830938144),(1533,35738289143837),(1535,1121499673456427156),(1536,105565801250971),(1537,604184865207686419244234604676),(1538,17181909223),(1539,2576128490155799620174094440783916),(1540,6308864032),(1542,69824827367479),(1543,999903581619535899),(1544,35737349390365),(1546,15089819494550180372486),(1547,87970863448199),(1548,5704810556),(1549,118209647952019),(1550,77379812613877415105822880),(1551,8781695141207319584934),(1552,46732935602205),(1553,571992890495352854),(1554,571992890495377430),(1555,35737685082148),(1556,959366236768223379),(1557,12752183462),(1558,2150158271677700514482395692777516),(1559,67076383744045),(1560,74961296977421648520183953),(1562,9003029034199143522468),(1563,14295171158),(1564,50581561778213),(1565,50581092057133),(1566,391858251249369095),(1567,1044935730676441223),(1568,262463237744553761983627837444),(1569,40134322135057),(1570,69824827531286),(1573,5839167508),(1575,6973648475517619568776),(1576,81919790997589),(1577,130857387352233),(1578,792726454291169425),(1579,21763099804354644795244548),(1580,163426221028544491710826299398),(1581,136905774579814),(1582,262470492037476332790507159556),(1583,122105418783588137889505312),(1584,6308765725),(1585,4058752127205888016406),(1586,1044931881915957381),(1587,118211661512887),(1588,1144013267573112852),(1589,572004986935435337),(1590,245138425051357206955090681877),(1591,8560329705974398263431),(1592,19949194611138482535448580),(1593,14610298740171107565634),(1594,1648378493358686257),(1595,414377898989232157),(1596,46733271146525),(1597,17614096571487847391846150224063021060),(1599,1108016365720846502),(1600,118210252169382),(1604,423386199232012307),(1605,5704925204),(1606,8523538494),(1607,8671014666863148605543),(1608,15771082805),(1610,129196307685396),(1612,9003074084491081621668),(1615,129208120156232),(1617,2150187984958800258232302042628102),(1618,32040297801484556246286402),(1620,3837386668332997222408),(1621,46734613127185),(1622,463904850171043881),(1626,50582903824401),(1627,9445881521099197178046),(1628,4685936917166730846270),(1629,252563344724350999821138575364),(1630,1062977070576607396),(1631,954875284611965077),(1634,8191336262859966857351),(1635,8191336257911895941255),(1637,38387232159441056772317225),(1638,31435871762645741338026025),(1641,7248502869),(1642,135802303979684),(1643,90713736257586),(1644,8523710524),(1645,50583374045252),(1646,314470321470429051519360253996),(1647,4058752127208505663561),(1648,14966317166),(1649,69825163092048),(1650,1035941177416278159),(1654,32989308690468),(1655,69827176489039),(1656,1643872141999194156),(1660,17613609726801645310645872814238875652),(1661,7248535643),(1662,7248240693),(1664,46734613520416),(1665,100617462030357),(1666,105007723020320),(1667,14905541226988472623148),(1670,67076048461901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613628,get4 s2613628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87440980ed1929 0x23b405f421d8f52 0x7dc10a821d1052 0x46c01b88810db6) (w 0x20a201bc0371102 0x59428781f3081e 0x22040b58277070e 0x181c03388530f12)) (q (w 0x16242c6888910d6 0x17042de85bf0ff6 0x224401b858500ba 0x23bc40940678b32) (w 0x19c01b85850716 0x2fe07786b280cf 0x1a9c44a84ff19c5 0x16fc303860508da))) (q (q (w 0xdc2c2805d0b7a 0x19e033883d1102 0x28ac4098c9118ed 0x1ea428084d510d6) (w 0x327a033c03700ce 0x21dc64788890b1a 0x16142cc889100ce 0x19c5b54165806e)) (q (w 0x22520f9c1650ff6 0x28ac40984070322 0xe4441481f310d6 0x323c44481650ff6) (w 0xdc2c2806710ee 0x6462cc88911102 0x6ac09c8107179d 0x236c28b820101c2)))) (q (q (q (w 0x22540c48175012a 0x181c203854f090a 0x27dc40981f30c82 0x16fc4408191107a) (w 0x17042de842b084a 0x1fec1c8882900ba 0x21dc647888902ca 0x16142cc889100ce)) (q (w 0x19c43b84d1006e 0x15402d81ee806f 0x164638405d87c2 0x122444e84bb00cf) (w 0xd40f84165801a 0x7ce22a84be8323 0x10741de84e31675 0x1444f641f78e52))) (q (q (w 0x8560db83df03de 0x87639483bd1579 0x12ec1c5c4571471 0x2b41f943918a3a) (w 0xfce20880c708ce 0x1cea203c4fb1659 0x2a2c3cc440f89ea 0x702212c7ad0f2e)) (q (w 0x10ae0f681f1048e 0x7b2217ca510f59 0xa8c482448580b6 0x7bc10281c08b33) (w 0x16f62158b8f032a 0x16fe40c85991081 0x1a1a2e0c4350a7d 0x1bbc2de45c38686))))) (q (q (q (q (w 0x1b6e35886b90de6 0x6d46548b8f03d9 0x1c3635c8cbb0dde 0x7ba38fc4350779) (w 0x1ab23c4c1ed171e 0x205a3d4c02f07f2 0x2e0c41d47fb918a 0x1072409c5b50b76)) (q (w 0x146c28e86611a1a 0x20f645887949053 0x150a429caa1103d 0x21561f0861b0e66) (w 0x21ae1dd83d318b9 0xb8a0c8c02f0321 0x74c2bf487786c2 0x197c58e82e29103))) (q (q (w 0x60c10f48898c4e 0xb8c172835706ba 0xac58b4891806e 0xac01881f0912b) (w 0x16ec2dc861a916b 0x9b613686fe91cb 0x1a2422b86670839 0x3446748ef8d16)) (q (w 0x21ac63687b2927f 0x1ece0738489076e 0x1b6a4a0c0ed0f31 0xf5c21546db8066) (w 0x3bc467442b87f2 0xd1c57f49b380b2 0x19a4175868893ab 0x17742a28bdc8cd3)))) (q (q (q (w 0x194c43b49db8b22 0xf4c1eb8ca493bb 0x27fe32982e893c3 0x9b2207c509081d) (w 0x315c0f6426d84e6 0x1acc37f826d048e 0xc546764273801a 0xf5c1fc86da8a13)) (q (w 0x3406689b28db7 0x251c13981ea9367 0xe12139c327001a 0x33449f4a0f861e) (w 0x28ae25d80591443 0xf5c20e86f90381 0x6b40f541c187a6 0x3bc0c788da9467))) (q (q (w 0x293e21e867c949b 0x1acc2078b27094e 0x2abe3098674951f 0x12ec27f874b094d) (w 0x10d410e4abd8912 0x14dc0778c15089e 0x13fc25484a715aa 0x227425d8059157a)) (q (w 0x288210ec00d0912 0x315a55ec0590066 0x10d4386853902ce 0x1d2c00686ad0826) (w 0xcc02c8165157a 0x227406684a70976 0x13fc10e8c4b0912 0x876212879482cb)))))) (q (q (q (q (q (w 0x129c25d803300cd 0x19e0068489113a 0x27fc212c06503ad 0x1a7431985e50bba) (w 0x21aa29cc6530d36 0x57a2f2c3b707b2 0x14e608c83730a72 0x7b2242c0550909)) (q (w 0x121425f805700a2 0x6140c182e0890b 0x1d2e03881ee8e1b 0x176a435c109097d) (w 0x6d4656856b04a6 0x7dc30d8c6d0a86 0x239420d841709ce 0x7de3b384890532))) (q (q (w 0x6ba20dc5dd196d 0x1cdc46f8077165e 0x9ac35b41af92ee 0x15c2e481ef0eaa) (w 0x6bc22a84bf00a2 0x233c21584be835f 0x129433d843d0d5a 0x1ac437982b30c26)) (q (w 0x3bc24482b5090a 0x7ca215c00d01ce 0x1214359840f119e 0x3407380ef0912) (w 0xacc21584a7159e 0x7ce6258489056a 0x19f415ac43d0b91 0x1d6c18e8c3b0857)))) (q (q (q (w 0x31b4273861a93ff 0x3446784bf0bca 0x122447280e701de 0x15142ee8c7e89cf) (w 0xd8434d4abd8c9e 0x9cc65d4af38ca6 0x2a3c25f82b7062a 0x139c1de8413119e)) (q (w 0x3bc0068c150e52 0x12240f988e501ce 0x10f40d742739896 0x122457884070cfa) (w 0x139e2e4867c835f 0x144433e843d1361 0x12140c582b70a2a 0x312c00684a504e6))) (q (q (w 0x12240b281f311ca 0x9ce3538af283e7 0x7ce24481f317dd 0x293407386b903ed) (w 0x30f46258c151052 0x7de244829911ca 0xc541368a330e05 0x30ec33e816d056e)) (q (w 0x107421a843d0a7e 0x139a136c299001a 0x104c14c82b90316 0x250c12481ea89cf) (w 0xadc1938703035a 0xeac30d866509ce 0x9b422a845b146a 0x13fc25389ff03ee))))) (q (q (q (q (w 0x1ae4359875b0dc2 0x312c0738c150d5e 0x29344c18165001a 0x122414c8c3d11ca) (w 0xfe42de41f383e6 0x1bba0fbc4bf14e6 0x10043c483bd0e4e 0x114425f805100ae)) (q (w 0x12fa136c00108aa 0xf6403b878900ae 0x9b439b89770dde 0x1945cd426d8002) (w 0x1bbc37b81f68757 0x1b6c25f41f7819a 0xcc0068489119e 0xedc136873703ee))) (q (q (w 0x7de00684890066 0x139e019800d12ee 0x15322decaa11081 0x42455c46db8b22) (w 0xd401781ec8def 0x203a414cb410d7a 0x1a72467c817157a 0x15a42e9861712a2)) (q (w 0x2af24a8c1b5146a 0x151436d49ff8356 0xd6e01b835a8db7 0xd6210fc037043d) (w 0xdc3bf4359806e 0x25be01b896e8eff 0x28ea4e8c03713a1 0xdc5364a33806e)))) (q (q (q (w 0x23d601b88f49477 0x292247cc03711f1 0xdc5444a49806e 0x218601b886094db) (w 0x8200dc0370035 0xdc0124021806e 0x2a2601b8b3c804b 0x291a133c03704cd)) (q (w 0xdc0054a47806e 0x2a3601b8a8c8017 0x9f20b9c03702e5 0xdc130427d806e) (w 0x25e601b897884c3 0x186a01bc0371375 0x170420e42f585ea 0x345c086bd02d2))) (q (q (w 0x60400545c18066 0x33c17a86f69377 0xcc41486bd035a 0x1ce413680cf8e3a) (w 0x145c28a841d18e6 0x2fcc25f426d8a22 0x52461e8bd9019e 0x19f429f86130c1e)) (q (w 0x10d41db843d1a1a 0x145400681f30912 0xcc25281650a2e 0x7cc0b2848904da) (w 0x33e2528ad5001a 0x81457782291581 0x1cd438786f9065a 0x31c425f83e10e5a))))))) (q (q (q (q (q (q (w 0x1bb40ca426d801a 0x121407882290d9e 0x19940a4826d0012 0x10f4686867d0a7e) (w 0x33c0fb84e7086a 0x14540f9848915aa 0xcc25281650a22 0x9b650e882c819f)) (q (w 0x65217ac9bb0585 0x33c5f7470f845a 0x2af43ea40cf8912 0xb0a38ec1830fca) (w 0x190c4ae472d93a2 0x2044472867b052e 0x2b5a2ddc5b50b76 0x142c3d3467b8cca))) (q (q (w 0x19e419585c88e6b 0x1d5457b860f0cea 0x25dc37e86bd14e6 0x52433e4739883a) (w 0x1ce421a843d0a7e 0x144428a800d01ca 0x2fbc01984ff02ca 0x33407847398912)) (q (w 0x10744bb86d314e6 0x14e2414c033001a 0x14e640188170d4e 0x121410a86ed171d) (w 0x12240788b810d9e 0x7aa10ac00d03e6 0xb0c1cb818904d2 0x6ac151842e8d9f)))) (q (q (q (w 0xd3c17a86cf105a 0x14e440042f58f32 0x85459a81db05ea 0x14fc33e81630616) (w 0x1ce44148435087a 0x13fc5f785bb0066 0x38428781f30912 0x144428b8515019e)) (q (w 0x16f440c40cf82ca 0xbd65db81ec842b 0x1f02067c0cf1895 0xeac0af442f8036) (w 0x4641af82df05c6 0x6c402e43ab8546 0x1b0437d872b0a73 0x288404084bf0d86))) (q (q (w 0x121624281eb03e2 0x20425f853903dd 0x1b440788009019a 0x1bbc39586b70d8a) (w 0xdfc24281950dd2 0x19f40b4816b0642 0x7dc21a843d0a7e 0x144428a81f309ce)) (q (w 0x13fc5788ad502ca 0x12245f78033019e 0x17045e081ae8103 0x7cc07281690646) (w 0x5942888515001a 0xcc06784ff15aa 0x17020d7c48917de 0x7de37b82db0366))))) (q (q (q (q (w 0xc840f8870f0cf9 0x237c3758b2f07f2 0x1454639873712ee 0x19f2242caf10a22) (w 0x10d421e853f06f6 0x12fc0fb8341090a 0xcc04081af17b2 0x144427f8bef15aa)) (q (w 0x7cc0b284890a2a 0x2b52040c0cf001a 0x20462540cf8e6a 0x5961a087028103) (w 0x6be2ca85dd17b9 0x2b420f9ca510ed9 0x67439641f78d6e 0x139e14c8c3c890b))) (q (q (w 0x295c33e4539982a 0x67c321830b0592 0x190c5cc45bb97c6 0x27422dec19f0b4e) (w 0x8421745c18386 0x17342a7442f804a 0x169c367c19b0d8b 0x1c3e0b8800a8ddb)) (q (w 0x1e4a395c0810f62 0x12a439587e701da 0x1cae04084890ffe 0x10660c281810831) (w 0x1caa396c08b03b1 0x17342a8473597d6 0x1eb239cc5a70336 0x16ec40b895d81da)))) (q (q (q (w 0x38439a84a7076a 0x7ca395c72b0912 0x61400c801f0306 0x1cac45741f38046) (w 0x16ec4a088028e57 0x2314319869a8e6b 0x2506329811906e6 0x26ee1e780910405)) (q (w 0x23145fb826502bd 0x194c0bf811906e6 0x129c1da873482ff 0x2043f580e10912) (w 0x87a132c8af0e56 0x1874469472b86ea 0xa9447086a08e6b 0x122429c48d38c66))) (q (q (w 0x1acc0858ae88a73 0x23861a086f7070e 0x28765788bc10e05 0x17143098cd70aa1) (w 0x238450e4a578cf2 0x3842de87e911c3 0x6f2547c033076a 0x2a8454741bd95ee)) (q (w 0x10d429a8c730e6e 0x22bc28885150102 0x2a3e24484a715c2 0x6fa55cc4830191) (w 0x1bdc5a083411052 0x1b3437a80f10012 0xcc288851518e6 0x16f43c9482982d2)))))) (q (q (q (q (q (w 0x204547853f02d2 0x122425383b501c2 0x2fd2547c265115e 0x184c63982b91876) (w 0xc7433e8679087a 0x9241c24ac18fce 0x287618e8a1d0712 0xcc57088e11002)) (q (w 0x23864578489094e 0x6ac0e58b7f101d 0x4641b988c3131e 0x1cdc4708a1d0ca6) (w 0x143c21a853518e6 0xcc56085110a2a 0x12242538ae1115e 0x14e441448e18102))) (q (q (w 0x144428a841d0f2e 0x5a424484a715c2 0x2b4618e867c9053 0xdec4544ad79002) (w 0x2b845ec8d0d0cfa 0x1224253843d0066 0x20a421e8ad715a2 0x5fc0b48489094e)) (q (w 0x2b04470853f02c6 0x3842878081151e 0x1224253803315c2 0xae20bfc265115e) (w 0x3842dd48298c26 0x1ffc24484a7076a 0x14e458c8ad08b77 0x5fc41685bb102e)))) (q (q (q (w 0x122425388af0102 0x99428a851115c2 0x5fc42787fe8b77 0x16ec45780e10102) (w 0x2fdc0b5878c91c3 0x5fc40b8119143a 0x238456085bb01c2 0x129c57088af0066)) (q (w 0x16ee04082650912 0x205c39b843d15a1 0x2b84470817f0b76 0x122428a8511094e) (w 0xc64381417f84ca 0xc8c3c94265861a 0x238641486788b77 0x28760c281810591))) (q (q (w 0x1a4632783750d21 0x12a2547c16f0edd 0x13fc0bf4ac192ba 0x2b5e0cf89b482ff) (w 0x23aa570c3110709 0xa1c10f48eb823a 0x1ba40c94ae984fe 0x8ac11180bc95e7)) (q (w 0x2b5e3218ad68457 0x2bfe1b78369043d 0x11ea582c50b0f59 0x22bc070853b02c6) (w 0x41c32d84b50942 0x14b45634b17913a 0xfdc3564b198a4a 0x129c0668033086a))))) (q (q (q (q (w 0x16400688af0a6e 0x13fc44e84890976 0x24143dc417f82fe 0x13a2457c1850306) (w 0xf5c3d24b1d8cc6 0x206e155881a964b 0x2c5a1abc357043d 0x59c0334b2789fe)) (q (w 0x30c43ba84ff13ca 0x145c44e810702e2 0x20432d84b50942 0x22c43c9406781c2) (w 0x6fa033c0670102 0x2cb65a086f7049a 0x278627d89e10c35 0x5fc04080670fd5))) (q (q (w 0x186c2ae854280cf 0xbc6330868505e2 0x80a2a1c51702fd 0x67c2a485ad04fa) (w 0x305a597c4df0abb 0xd741ab4b358116 0x9c0458b2e86af 0x11ec3c880f701fa)) (q (w 0x2c5c44e8501020e 0x5c432d84b50942 0x2c5a597c0670a86 0x140458b49e993d2) (w 0x19c2a189e8962f 0x2c5c3ca49e9965e 0x19e4f480670a86 0x2caa4f4c5a70401)))) (q (q (q (w 0x31ea37cc1bf0df2 0x2f543c94b178776 0x19e0bf80670102 0x115c2b1824f0df1) (w 0x2041a1868b0812 0x227424484bb00b2 0xe944bb456382fe 0xdbe1b788f68df3)) (q (w 0xe9c244866113c1 0x150c593806691ef 0x25de11682b880cf 0x27863438c750705) (w 0xe942f2829d11ed 0x8b401a81928bcb 0x23de18e86770582 0x39c07786b3081d))) (q (q (w 0xd2a593c4ab094e 0x1bac38a82f111ee 0x13ec20787010e6e 0x94c3308d0d094a) (w 0x16451c8457164e 0xbc62448bdb0976 0x19a407380ef1881 0xbc448d84a9185e)) (q (w 0x12ec51c805904a6 0x198444d8bdb113a 0x19c0bf80810912 0x13ec2f242f18a86) (w 0x31ac3308d0d164e 0xff2207c17f0912 0x103c45f4437886e 0x1c033848909ce)))))))) (q (q (q (q (q (q (q (w 0x23ba207c2f1059e 0x1af435986ff0692 0x10ec33480350452 0xa6425582bd0576) (w 0x2f22f2c2cf000e 0xae205ec22f044a 0x1bfc0b680bd0456 0x11641a483470a7a)) (q (w 0x13f43ef88ef089e 0x22fc16780070532 0x1abc36080830dca 0x3b407785390d66) (w 0x2274084840f0bca 0x2042a188bf0ac6 0xb3c003848909ce 0x206178806702fe))) (q (q (w 0x22fc3d9871f0a6d 0x3bc29c87290a86 0xa6404084a70952 0xb3c003848909ce) (w 0x33c178806702fe 0x1ed44ac87e080cf 0x4644b740818302 0x2f60bd857e8107)) (q (w 0x205440b86a31281 0x19c28785171a06 0x256c26e896482f7 0x167c0e5894e82ff) (w 0x256c1e8811902fe 0x5fe68188150c9a 0x1e52115c83114d9 0x5ee0bd8d03170e)))) (q (q (q (w 0x94c117c23103ed 0x20c40e1848485e3 0x225c41f8a8b14a2 0x29b2207c2a301c2) (w 0x274222cc8410fde 0x27640ce845916fa 0x193431f8959058e 0x103e07082a3081e)) (q (w 0x1e3a22cc11910ed 0x193435284590c4a 0x103c40a88171006 0x384040817b02fe) (w 0x313c66a417b80ce 0x7241728aff032e 0x3dc42e808b11d6 0x1f84151811901fa))) (q (q (w 0x27e20bfc84f00ce 0x27c4013440f89fe 0x25bc24480fd01ee 0x46417281830392) (w 0x18fc32682a302f6 0x5ee0bd883d02fe 0x2ea20bfc63d0f1d 0x45c42e44598b3e)) (q (w 0x17842bd44858222 0x158e0b589868a87 0x274a2f2c5251039 0xcd411f8555076a) (w 0x190c1648a63054a 0x2172360c30b033e 0x1b9659a81390122 0x1b9238fc43907f9))))) (q (q (q (q (w 0xb0a372c0a114ba 0xde452e819f0d82 0x1b06033848909fe 0x311444b87e10e1d) (w 0x1e3e03386c1107e 0x1e3c08381710dc9 0x19c24486c1107e 0x1b9612b815e8d83)) (q (w 0x23223c7c1110ed9 0x1aa419a47b389fe 0x18b4152823f0cba 0x2f8c53182c90a9e) (w 0x20f60cf85ab0c7e 0x20f443bc0e11895 0x1244af46c18d82 0xb2441ec5530a9e))) (q (q (w 0x336a464c6290c5a 0x160440b48ef89fe 0x5ec40087b311ef 0x19c36088151012) (w 0x1b0403388d882f7 0xa020bdc17b07ea 0x1a1a140c50f06ce 0x23244ce46c1849e)) (q (w 0x25324a7c5ab033e 0xf042a8494d88da 0xa9410f49598b96 0x179629685e492bf) (w 0x2e0a4a7c63f129d 0x15f252ec31d1386 0x26f43d54b278ba6 0x2cd62f383ee965f)))) (q (q (q (w 0x25e2483c035120d 0x183c5484b3d95fe 0x1e3e08b878e96b3 0x2dae08b81110ed1) (w 0x24925b7c3b51831 0x28b41d74b7b89fe 0x291619e8a4496fb 0x7fc5c2c25503b1)) (q (w 0x174c6294b8f8406 0x2e664de8798972b 0x1eaa144c30b0511 0x9345694b9b8652) (w 0x17225dac2d91753 0x289c3cc4bb799e2 0x4743ae4bcf8532 0x1bd46394bd58226))) (q (q (w 0x60c0fd4be3837a 0x102c1004bef8302 0x1e7a205c1cb1092 0x2fd614c8bf3944e) (w 0xf7e1ef83dd18b9 0x592593c3d1164d 0x25840df4165867a 0x258623b8a6a837f)) (q (w 0x2c5a0bbc17716d1 0x26844d34a6b874a 0x13743f842e185c2 0xf140d385529343) (w 0x1f2404d88fe962f 0x2da62f4857a91ff 0x1ec25fec0ed1389 0xdc5b448ff91fe)))))) (q (q (q (q (q (w 0x2b2a5b4c64f043e 0x1052565c5dd0bbe 0x6ac59344158bbe 0xdb61b6872a964f) (w 0x2eb2395cb33043d 0x2bfc3bf4bad8b22 0x304e35c82649817 0xae260bc5e90f6d)) (q (w 0xdec29d4c338316 0x374276849e9883 0x13b603b81ee81bb 0x1262561c0451585) (w 0xa8c54244998a42 0x1e3e08c878e950b 0x2c5a4acc5a512b1 0x195c5994b178c86))) (q (q (w 0x10562cd84149667 0x2e024a2c3a91289 0xe943564b81801a 0x1ab62c48ca8874b) (w 0x31c2622c00d18ad 0xe9c3d44c47801a 0x1be353806e8f53 0x328a4b7ca1d12dd)) (q (w 0x18b44694a1d874e 0x232630e88c891a7 0xf7a205c5a10815 0x6e453c43df874e) (w 0x2226319888894f3 0x702004c0091659 0x2bf44d641c187b2 0x1ea602a87a887b3)))) (q (q (q (w 0x234a4d6c32918f1 0x5c41d548d3830a 0x7061d381c08757 0x21ba1d3c1ab1461) (w 0x18cc1744b2d89ba 0x73c2ec46278c4e 0x2a144ec822a839f 0x258a115c7e10546)) (q (w 0x16243d246e58dca 0x1ffc2c4888c92c7 0x270e1bd89c29893 0x24e42048b270d15) (w 0x110c1e744098a2e 0x18dc1714405880a 0xcec3454b278c52 0x15f431b85d305d2))) (q (q (w 0x12f41e881070afe 0x313628b86571272 0x299a2adc55b0975 0x60c0c387e50bba) (w 0x18dc1548b6894cf 0x313e0e588f911ae 0xb92629c73307c1 0x2cc262bc1850306)) (q (w 0x315c6054b3184d6 0x2cc0af4c0b8cae 0x15142ca893298bb 0x95e12b821e98d7) (w 0x27d2636c5451931 0x2822638c5450342 0xcec2e9857d0aae 0x313430888a10d0a))))) (q (q (q (q (w 0x21222abc6570a2e 0x1c0a424c3b3075e 0x13a2187c30f063e 0x199e28d848f0cce) (w 0xc4e18983250e05 0x235a504c29b0575 0x174c19d85830c6e 0x130408188a107a2)) (q (w 0x12ea081c657097a 0x1a2c45085d3147e 0x145c45084088b07 0xb6402d84c08813) (w 0x9dc0f8405b8216 0x8401283ac91af 0xf1e1e683c70862 0x1c14c818b0009))) (q (q (w 0x123c25e4005859e 0x1abc36580f2947f 0xc415c46cb801a 0x12446444c4d8d96) (w 0x288424884bc98eb 0x6b44a14c798d96 0x44c40d4c7b8692 0x2b260858ac89037)) (q (w 0x1dfa595c7051655 0x3a435c4c7d86ae 0x28c2189c31301c6 0x26c4884c7f8d8e) (w 0x320e14883989223 0x57a642c6150975 0x2262275c15709d6 0x5c41cf4c878c32)))) (q (q (q (w 0xd9c5f84c8986b2 0x323e36389c097e3 0x8023a5c2690e95 0xd1c3814c918526) (w 0x325623987009927 0x14fa62fc30f18bd 0xe1a282c4730a0a 0x317e62f834104d6)) (q (w 0x283a46bc07d11ad 0x2cc5114a0f867e 0x73e0e783e09447 0x1b2a0abc2fb02ad) (w 0x5d41cf4c9798ea 0x326e08c8a949933 0x1c625adcb5b0f69 0x5a43c94c9d841a))) (q (q (w 0x328608084b2993f 0x5ca041c1010105 0x21409c41738426 0xc7c13883889947) (w 0x1a1412985d8863f 0x12f402c8a1c994f 0x5cc3bf4a1d8976 0x1abc390417386be)) (q (w 0x144427c853a8eff 0x60c48887c889f3 0x313662689c49223 0x2fda429c8531011) (w 0x32a63cb876f0232 0x6040c18c550ee5 0x31560118019003e 0x2de213ac10904e9))))))) (q (q (q (q (q (q (w 0xefa5bcc701049e 0x32be20083fd005e 0x1c96657872518e5 0x1b0c358849110d5) (w 0xff4200802f00fe 0x1fe00683d70e12 0x24ca361c2991899 0x161c419486b8b5a)) (q (w 0x161c4374c4d9072 0x161c3d24cb1911a 0x203c2c388089967 0x2294248893e9977) (w 0xd4c5394cc19132 0x2704169856a86a7 0x330e06686ca9383 0x1a3a664c3cd0aa9))) (q (q (w 0x332247dc3cd11f6 0xd0c3f44cc9834e 0x262410f4ccf8ffe 0x19ac3368b330af2) (w 0x17745468cb70c5e 0x1592336c3610d4e 0x33c43a49898b12 0x2552067c87f09a2)) (q (w 0x15b2668c42908ce 0x2a4a2b6c5b90b6e 0x24dc2544a938bbe 0x335601681ea926f) (w 0x250c66bc1ad19f1 0x26b43cb4cdb8cca 0x2ddc2288c8499cf 0x131c51683ee990b)))) (q (q (q (w 0x15ec2bf82e50bbe 0x28b63d98836898f 0x15ec2bc806d03a9 0x33ae1978a4699d3) (w 0xfc2486c90d0fa1 0x2b4a676c4610042 0x1542678c3230656 0x2f722d6c3c30b5a)) (q (w 0x1d722f3c5e707d6 0x2840cf8a8515da 0x9c45b34bdd8b0a 0x20340bd88d096cf) (w 0x231e1af88c699e7 0x33d64ed806d1579 0x2d12619c3271865 0x325c63c4cf782ce))) (q (q (w 0x15542798b9098f3 0xf3447d8a630586 0xcd247dc645034e 0x4460888c29027e) (w 0x20da5c8c4f70839 0x23441634c2980ce 0x325e158830b0646 0x21ea67cc5930aa5)) (q (w 0xbe42b74cff8c42 0xe6c11a821f1326 0xbe61b08337073e 0x1e8219bca0d0f41) (w 0x15be67f86611692 0x340e3e985d314d1 0x1ebc3128a4305c5 0x19342b788350d52))))) (q (q (q (q (w 0x33fc4cb85170b26 0xaa4523456f8232 0x145c4a0887a8f5f 0x249e28b89270a1e) (w 0x21ec5188a811971 0x21cc2c581190b02 0x1d8a2b7c9270ade 0x25e4155828702fa)) (q (w 0x19343e688eb05c6 0x1d8a0bec5af0232 0xb745748c3f18ca 0xb763e682ab0552) (w 0x80c11c816f0191 0x11b423b8783012a 0x25e4493853c92f3 0x249e2b787f30b5e))) (q (q (w 0x249a4bcc7cd1679 0x4644bc8929050e 0x20d2493c56f0fe6 0x5f416e892712e6) (w 0x19342b787f30b5e 0x5f632d88bb0232 0x265a16ec33710f5 0x146c44c417d82fa)) (q (w 0x110c2f54337891e 0x244424456f883e 0x206c0e581ff15da 0x60c0c3857e8bd7) (w 0x1f4432a83e71037 0x149c290842e9093 0x25ce2d1898a924f 0x29924bcc29117dd)))) (q (q (q (w 0xf3a4c5c1870306 0x111c00c84dd09b6 0x6042d185530a9e 0x29963f081870c7a) (w 0x2a061eb8c7f0ad5 0x1e42576c5030ce9 0xd0c5334b07960e 0x8c19d8b1f0eda)) (q (w 0x195400f8019030a 0x2a5c5334b1f8306 0x61c32a857b0ba6 0x1c7258fcb1f0306) (w 0x2c7c3ea4b3d952e 0x60c00f80bc963f 0xd0c20440bd830e 0x193c32b87e50eda))) (q (q (w 0x1d9458f87d1017a 0x8c00f80190faa 0x30fe4c7891a963f 0x1ed446886450595) (w 0x614185831d0646 0x8c00c87630302 0x138c25d4c65803e 0x10ec21b4c7f891e)) (q (w 0x1db43c78576886f 0x1f522bbc33b0686 0x1d8a58fcb1f0b22 0x15da67fc06718d6) (w 0x7c00c81850046 0x2cf438e85778306 0x7c00c80230eca 0x16544244b3d8faa)))))) (q (q (q (q (q (w 0x2cf62e98b3c9093 0x33fa4c5c3e71315 0x8c00f87d50302 0x1db267fc5850032) (w 0x33fc2bd86570812 0x7c00c80230aee 0x262c3e881870306 0x16542bd45778faa)) (q (w 0x2cf42bb87690c9e 0x61c0c187d5163e 0x7c00c80230eca 0x262e26c87628aef) (w 0x64011858500ce 0x6044994b1f803e 0x23fa59ecb1f030e 0x1f3403388ff8b12))) (q (q (w 0x2c7c1fa8577167a 0x61c0c08cbc963f 0x198433b85c5167b 0x161c033876318ca) (w 0x32f600c8023003e 0x15a267fc2d31149 0x10dc5bb8a9116f2 0x19f41fe860f0cc6)) (q (w 0x154c2e283b50cee 0x60465e8641167a 0xf5c3ed87c3030e 0x161c0338c650ec6) (w 0x2de600c8023003e 0x12ec127845b001d 0x198c21b8a910ad2 0x19f430786110cc2)))) (q (q (q (w 0xf5c3ed87c30cee 0x24143b4400f8b0e 0xe0c66086830f1e 0x6d40f1807b0eda) (w 0x60c0c285a70ea2 0xed41ff805316f2 0x319400785c50aaa 0x1d8c32081870302)) (q (w 0x15dc2c383d700ce 0x299458f875d0eca 0x78e011801f0032 0x185433c85310975) (w 0xff42b289058c1e 0x3c2e28555076a 0x19040c3818118ca 0x7c2c380670ec6))) (q (q (w 0x2de61eb80190046 0x2de40f189050ad1 0x17142aa83b507fa 0x61c0c08641001e) (w 0x19c3b18c6507ae 0x15dc58f875d0b0e 0x64011876514ca 0x614498400f803e)) (q (w 0x24cc3e441e38302 0x61c0c085850b0e 0x241626887628aef 0x1dac00f80230032) (w 0x24ce00f80190046 0x2d6c10d82110669 0x16142c388fe8423 0x1ed43218210963f))))) (q (q (q (q (w 0x2de607687908423 0xa6407380ef04f1 0xa64583893284f3 0x3c108890d0eda) (w 0x7c00c80230eca 0x161c4ac87c8801f 0x11ac55a42118302 0x1262235c65108ce)) (q (w 0xe3600f8431071a 0x2fa235c46b02bd 0x11cc46f40bf81ce 0x11dc1838402921b) (w 0x6ec1ed856a9267 0x39c24684a8960f 0x14a40a2815a98cb 0x5c410d80230852))) (q (q (w 0x237a10dc33b001e 0x12b43ae8325076e 0x3b428084d5138a 0x1f941a38349004e) (w 0x86c218838d09c2 0x1f0c00f80190046 0x237a10dc5590fb6 0x1f0c30a848b04de)) (q (w 0xbac1148c8b0fb6 0x2de414c89c5057a 0x22cc10d84330422 0x7c01180190ed6) (w 0x84426b87e08423 0x6400f80230ed6 0x86e2c384008423 0x6401184a10209)))) (q (q (q (w 0xbbc35b438d8562 0xedc0c989450dd2 0xaf449982290776 0x11dc10d8561138a) (w 0x135c038885d0b0e 0x1f6c3b9838d0272 0x1d740dc81bb0532 0x3c0b8876b09aa)) (q (w 0x8c00f80191166 0x2dc1478c548373 0x1ec40dd82790372 0x1f0c1088cad1286) (w 0x60434f41b9801e 0x6e44824211830e 0x7c00c80230ed6 0xbbe19480268373))) (q (q (w 0x1c0c307826f19b5 0x30ec56d867918b2 0x1ae414c87db0a0e 0xca44e280e301d2) (w 0x6401180270f86 0x15dc3848577003e 0xe3426d87e0871b 0x10c64bc800e871b)) (q (w 0x1972270c38d0371 0x1da431e86470d4a 0x8c26e875d0f66 0x14a6007801f0032) (w 0x1ecc3b483671501 0x3c00f80190046 0x1a943b44561836a 0x16143ae87b30ac2))))))))) (q (q (q (q (q (q (q (q (w 0x7c00c87510a52 0x6e427087cd0046 0x1f3429485a9001e 0x10c2294c1b909c2) (w 0x19a218c5290b56 0x10c43f04529963e 0x6e427087cd0a52 0x1d8c26687c88373)) (q (w 0x10c600f80190046 0x25ca270c58511fd 0x15de32685618d52 0x7c00c876d001e) (w 0x1e3c16f45a98046 0x8c0dc876d06be 0x3c0c1801f0032 0x197626a876a8373))) (q (q (w 0x2d6c254830b1371 0x13fc20c864301c2 0x6043da89310f9a 0x26e4254469f830a) (w 0x1f0e48887b08f1f 0x28e20dcc1b90d3d 0x1f6e0dc85190baa 0x114c2278a350f85)) (q (w 0x3c21884ff0a6e 0x1d8a218c4e10372 0x10c43e88529071a 0xe3600f80190046) (w 0x6e41c685150cb9 0x1da40f9869f0f92 0x6400f80230fb6 0x13743f0438d801e)))) (q (q (q (w 0x7e21c6c7c9071a 0x7e60c181810522 0x5d43538295073d 0x1f465687730676) (w 0x86c03881f90ea2 0x64011858110ba 0xe341ea846f003e 0x1a7c00781f30372)) (q (w 0x15943078cee83e7 0x17541c683d50b0e 0x7e60dc81f30fca 0x28d43d885ab12f1) (w 0x1ec41488a408437 0x10c60c181810b16 0x1f84218821b0b51 0x7cc3f285d503f2))) (q (q (w 0x6e4007838d07aa 0x61c0c083388373 0x1ed45b182ca830f 0x7e60dc879c83e7) (w 0x7e210dc8b30995 0x7e6011801f0032 0xf3c22484430191 0xc7419181f28673)) (q (w 0x60400f81850616 0x142c4dc89f0830b 0xe3629584ca83e7 0x12d41d883af0435) (w 0xc1e07083068437 0xe6a10dc50f0435 0x96634e839f04b2 0x13cc2838b630965))))) (q (q (q (q (w 0x33ec25d44318c8a 0x19146504443891e 0x142e30884be89c3 0xa8c545806914a1) (w 0x3dc07e876a8a53 0x44c08e876a8b53 0x19760808b9e8b57 0x1a7e04580910ed5)) (q (w 0xbfa15fc99f057d 0x2bdc53942ff82d6 0x16b462c886f1962 0x16b644681db10be) (w 0x1d4632085c51759 0xf5c3e1c4d910dd 0x223462489470ad2 0x217c44987ff0ea2))) (q (q (w 0x8b40c486790c1e 0x184c2d647518cfa 0x62433c86110c1e 0x1d4433e85c5045a) (w 0xac463480e901c6 0x2b6c4d6887b11c2 0x31b22d6c5070652 0x38c3a885ad0c82)) (q (w 0x31a40c485c501d2 0x2b6c43d88e10cfa 0xac428389ad0652 0x1d4626d887a8b5b) (w 0x2eca3edc19f102d 0x140c29f48ff8bde 0xfac549493388e6 0x267e3a88896928b)))) (q (q (q (w 0x2382520c5cb0a99 0xc744954a818652 0x2bde0cd83589527 0x224644882a9043d) (w 0x37a58fc4d110f5 0x147c29b40df8c66 0x2b360938acc8a3f 0x2d6e11882270711)) (q (w 0x335a422c5451089 0x2a4c3ed4b63862a 0x14ec22884788fb7 0x4443b44b798a7e) (w 0x23740cb819d11e2 0x19da088c87b102e 0xa6c309835516b6 0x6244498111184e))) (q (q (w 0x23ac1c4824906f2 0xc8c1c2833b105a 0xa6e0c487da8223 0x44430e862506d5) (w 0xe1419d829b105a 0x10e43a041118646 0x19f4630853f0a2a 0xe2433c82770cc6)) (q (w 0x217c44983f50a0e 0x237a14dc3230ffe 0x13e46308af108a2 0xdae283853f0a0a) (w 0xdaa11cc2391585 0x21bc1c4826b04e2 0xc8c08887ff0536 0x2c7c442885f1126)))))) (q (q (q (q (q (w 0x5a43d641118f5a 0x2ed416b41118222 0xdae2d687ac8537 0x2c7c44289f7102e) (w 0x444420899f10f6 0x16b60b38c4289f3 0x2b6c577874195c6 0x7b412387ad0a0e)) (q (w 0x1364437858d03e2 0x1c43ff81891126 0x21ec27c81110272 0xdac46e47db933e) (w 0xdae4cf8b1f110a 0xa644958c330535 0x2dac01e826d020e 0x1ffc08881891126))) (q (q (w 0x2daa136c36b09f2 0x21ec136881711f6 0x21040b8836b0fb6 0x10d41df41118222) (w 0x18f42a28cf884db 0x13e614881fa86d7 0x36e2a28c5b01b5 0x14fa3edc32317f1)) (q (w 0x1f02475c4ff06e2 0xf8a08ac11f022a 0x1f435648fb80ee 0x37606e8304933f) (w 0xe62561c29f19ad 0x135c40a4b1f8f5e 0xd9c0b88258973f 0x226412cc50f0502)))) (q (q (q (w 0x202431e8a29101e 0x122440a86a50f6a 0x13745cf880d1016 0xa0640a84db102a) (w 0x28a61a3834903ed 0x15825cfc5771001 0x2ed64068bb38c96 0x2ed25fcc4db1029)) (q (w 0x205414088170f66 0x20545cf8bf91016 0x174c51c428191b2 0x18ec277867091b3) (w 0x294c25d4305860a 0xd7c64c44ef9472 0x27e40b38777052a 0x19b440b84ff0f2a))) (q (q (w 0x203c2c287b50cae 0x294e14080670b12 0x42c22b8349039d 0x227425d8a391136) (w 0x1a620e7c4890a2e 0x75421783650cd6 0x33d45f08b3f0bba 0x205c467864f151a)) (q (w 0x15145298801039e 0x16342c48809101e 0xa043da80670b0a 0x11fc30641cf83b6) (w 0x6244ac447f8b4a 0x183623f826903d6 0x73c529c4d51019 0x203c4cf8776967f))))) (q (q (q (q (w 0x1ed41348a8d052a 0x16b43ca499f8502 0x13925cfc4810eee 0x1f7c17984e9019a) (w 0x88c35b86fd0d5e 0x7b437486f114f2 0xeec1fc87890d5a 0x6d42c68811100a)) (q (w 0x33435942f387aa 0x2d3c255873b112a 0x18541ea82d505e6 0x15ac58386170c1e) (w 0x203c0da856718c6 0x172c30485d30bba 0x10cc2c68811100a 0x2024140899f173e))) (q (q (w 0xbce40b8801167e 0xb6a219c5dd14b5 0xcec3358ced0ee2 0x1a7434b88a70c12) (w 0xf4424c44e58ca2 0x318c2b5842f020e 0x6d427285d30bc6 0x16342e68433101e)) (q (w 0x249c54489271012 0x2cfc404899f05e6 0x194414087b51002 0xbce0e7880d102e) (w 0x484171863315f1 0x205c32882f306c2 0x4e20e7c1cf101a 0x19544a242f399e6)))) (q (q (q (w 0x13962e586da8867 0x37c27844e9878e 0x12bc1e385230282 0x19d206fc4930962) (w 0x15342e28661142a 0x49421980df0c82 0x16146378c710f82 0x1514404858d0fce)) (q (w 0x2da206fc4cd1976 0x37c40b41259392 0x31c43e086cf024a 0x151432087e718de) (w 0x202465d858d0caa 0x161424987b5099a 0x13cc02384b281bf 0x17142e6897b0352))) (q (q (w 0x151432086db0aa6 0x196426540478b22 0x282c40141258256 0x12be30c89568927) (w 0xfba258c059188d 0xb62259c9db19ea 0x133630c848d19ae 0x28a2278c6a717c9)) (q (w 0x173436d45238686 0x1b3e5c5867c8c13 0x1be237ecab30a9d 0x129c25487718066) (w 0xeec01884aa8f13 0xedc4ef44ab832a 0x10ce2c884328fbf 0xff2453cca70d11))))))) (q (q (q (q (q (q (w 0x1464237868508ae 0x100c02a83e2924f 0x11bc29b43e387fa 0xbc451c49458a32) (w 0x226c48d82eb0cea 0x11b403f42f18cc2 0x16b43bb828f018e 0x136445e880d1976)) (q (w 0x76c08284a109a2 0x203c0328015003a 0xa040e48801039a 0x5c4034808b0272) (w 0x16b4404407f8f2a 0x22c2c2890e92af 0xa3c4f4490f80fe 0x1fc04585ad0eee))) (q (q (w 0x20340bd88bd0f2a 0x1344082407f921e 0x5400e811f0272 0x1fe0b8808b00fe) (w 0xb92487c6511511 0x267e32c82ab024e 0x1e2624485110f11 0x27260ba82950191)) (q (w 0x247a4c3c9870eed 0xc841a549df8646 0x28e4129866911be 0x1cdc38d86610d12) (w 0xaac66883f08697 0x23b446381cb0552 0xffa334ca9506be 0x2c0a136c40104da)))) (q (q (q (w 0x1f40b643ff8d4e 0x1f761a187dc91db 0x130e26184c50d41 0xf3a23dc17108f5) (w 0x3212022c0450892 0x44c3b14449889e 0x8d412b444f823a 0xdf416d423585ee)) (q (w 0x324212bc6ad036a 0x18540de437d812a 0x2d5a0dec4c10976 0x2202262c3ef08c6) (w 0x26d24f4c65707d2 0x15140d1854f047e 0x1b22505c5950c86 0x282c337449d893a))) (q (q (w 0x19be32185450346 0x7443db826305d1 0xbdc47842638cae 0xbdc06c8a7e85ef) (w 0x29fa06bc64301ae 0xbf418188f101aa 0x151432b80d70c76 0x1e8206bc6430546)) (q (w 0x19ba06cc8350646 0x153c11f82cb01f6 0x15140e8821f0346 0x8c00b86430546) (w 0x35417240fb81ae 0x35632b80fb0546 0x68c2a7823f0595 0x48c13140fb8c86))))) (q (q (q (q (w 0x35c06a80fb043e 0x35615185450046 0x69c58b883d0d1d 0x256c3b440d78c86) (w 0x2a0a091c7630ed6 0x10a4165821f093e 0x153c1f7883d0b9a 0x190c00a81a7162e)) (q (w 0x6400f812284c7 0x15fc0348a6e85ef 0x195c06b8b7d0246 0x35417b82a30a8a) (w 0x1dac534876880d3 0x35c5be857f03a6 0x35415185450cae 0x35c1e8881a81af))) (q (q (w 0xeba034c65700d2 0x1edc0c181d304c6 0x151432b857b0af2 0x177406bc0d50546) (w 0x20f44f483ac8247 0x68c07d85530092 0x35432182a30a8a 0x35c2e980688093)) (q (w 0x84405e40698246 0x35e3218ba4817b 0x12541e38a410041 0x1ac17483030c76) (w 0x190c151857507de 0x151459980d7043e 0x177c32b8069017a 0x154c4fa83ac81f7)))) (q (q (q (w 0x128445b81108247 0x48c0d383b10bba 0x35407d857f03a6 0x2f42a286430546) (w 0x48a07dc65700d2 0x15e40e983af034e 0x35432185450af6 0x2f632b8069017a)) (q (w 0x31ac0888a690ed5 0x3ec2ee89e9162e 0x1a425080bd0ba6 0x1344034c0d50a8a) (w 0x195c1f68880817b 0xf2c2ef801a81f7 0x86c3424123875a 0xec431d8acb0cbe))) (q (q (w 0x48c2a981a70842 0x174c024821f1356 0x15fc2bc881b03a2 0x35432182a30cae) (w 0x151403480fb017a 0x6c4d5872a8247 0xebc0d385530796 0x190c15186570092)) (q (w 0x151407d80bd01aa 0x126034812307d6 0x640c081871805 0x2f409183e70092) (w 0x126321854500d2 0x30d2034c1070a15 0x26fa05ec6430346 0x356321835713a2)))))) (q (q (q (q (q (w 0x1552024c5910091 0x1d6c15a4123808a 0x98e4d68798830f 0x1e8a174c3c70a99) (w 0xbde438880d144e 0x20321e3cbf310c5 0xf2e405881500ce 0x2c72174c64105d1)) (q (w 0x24f21f3c48b09f6 0x1a1c125845b09c6 0x10fc56783830d12 0xc7448d86611706) (w 0xfbe15488f487d7 0x1822041c6450105 0x237a214c6410786 0xe1433e82490872))) (q (q (w 0x12565e08af10712 0x27ca117c2eb045d 0x14ba2bac05500a6 0x237a297c41f0846) (w 0x24822efca0f0a0a 0x20f442846098c26 0x16742a28643033e 0x278421f893a8c77)) (q (w 0x138c330891b0cee 0x226c22d86610cf2 0x164c06d466f952e 0x1b2608b8ca281b7) (w 0x61418e86450f69 0x14f427b8c2c830b 0x1f02395cc090a76 0xee438f481b8936)))) (q (q (q (w 0x1c0c21b86b912f6 0x19da1dcc5d7145e 0x1c7e1908383044e 0x12dc14f855f0cf5) (w 0x1bdc1a9851b0772 0xb3c00385b71136 0xee21a9c70907ae 0x1a0c63a8899091e)) (q (w 0xf5c3848353068e 0xd4e16780070b6e 0x10dc4bd84390411 0xee63ad85c88413) (w 0x226c25bc2531471 0x157e3538bf08a37 0x36a2d5c1210b55 0x191447340db8ab2))) (q (q (w 0x21463218cc88cf7 0xdf2440c12b118d 0xd7406a437d8b5e 0x19b6329866c81ab) (w 0x8ba235c52d08d5 0x16dc595422f8b6a 0x8ae321822a916f 0x28d20b9c11902e5)) (q (w 0x111c2b748c78b12 0x131e32b84c6888f 0x133213cc00d04f1 0x2bf41a543a98752) (w 0x125656a84948697 0x1ce2266cbdd1011 0x20922b7c19b1376 0x1572473c81f0b0e))))) (q (q (q (q (w 0x10f41d248f18136 0x129452b8ad091eb 0x13e249dc31d076a 0x35c0cf8549006e) (w 0x2b543b840378a8a 0x1b6a3b8c4a70952 0xf0427249ab8b8a 0x334c5b98b3a9377)) (q (w 0x122420b84fb080e 0x15ec12a8ce889f7 0x26b43d649bf8c0e 0x34341c8877093c3) (w 0x156e2ad8a3893e7 0x27d632988f91531 0x282e1b3800f11f1 0x15ea507cd0d0ee1))) (q (q (w 0x193c317899304aa 0x28a6659879e944f 0x186a51ac13d0ccd 0x202230dc8e5194a) (w 0x1f9a472c81f0092 0x23942c687e90092 0xde01b863a9483 0x336231dc9ad0f49)) (q (w 0x6340f58227044a 0x3364116892a831b 0x1aa44ce4225864e 0x138c33c499d8b5e) (w 0x11cc68044e38cc6 0x296e57581ea94af 0x28bc1298453116d 0x29be44d8a390a6e)))) (q (q (q (w 0xf162ca83c50aa5 0xbb617682eb05ad 0x69c0cf8405137d 0x2eb42a286550af2) (w 0x101632185910db6 0x246a1c5c4550715 0x28e253fc1490296 0x87a541c45308a2)) (q (w 0x2a2631b82a90dda 0x2a5612682530ad5 0x228a304c6090d0d 0x7ea451c589036a) (w 0x9f60cf854904fa 0x131a2a4c4c51435 0x1be2205c1cb0816 0x1aa46024435886a))) (q (q (w 0x286e3548a32898f 0x2ace33585250d35 0x236a2bac0510ae9 0x2bea189c92b0626) (w 0x16446744acb8d4e 0xf5c28b8ba095d7 0x3f407b8b7c95f3 0x9a41bb4afb8546)) (q (w 0x2c0e0b786c886ef 0x1d2258bc61f16bd 0x123453547498c46 0x2cae25684a90916) (w 0x177a485c2a31215 0x5a428c8b31063e 0x1b745f345df970e 0x122c246841d180e)))))))) (q (q (q (q (q (q (q (w 0x2e342614b3b8c32 0x145447587888987 0x203440588110a76 0x2a263128a88967f) (w 0xbc25abc4d91011 0x199c29d891b028e 0x146a333c51709ee 0x26c433a451b8a2e)) (q (w 0x200432f801096bf 0xbc21e82750cea 0x140c239840107fa 0x20443af87610e02) (w 0x144428a850f100a 0x10923b0c517102e 0x189c06589550dda 0x24fc460866b1326))) (q (q (w 0xb3c1b986530022 0xad457640cb820e 0x200413a875718e6 0xff4028802f0196) (w 0x201440887b50802 0x205c287880f07ae 0x14c45af40cb8a2e 0x183c2a080cb08e6)) (q (w 0x914102824f0ad2 0x20442e987610bb6 0x145428b83d7100a 0x15a2065c80f0a22) (w 0xf4c58944258362 0x189e63087948a83 0x254a3b0c5030e6d 0x8841ec48c182d2)))) (q (q (q (w 0x25941eb81191816 0x1ecc4ad880107a6 0xa0440186610a2e 0x136c40588090cb6) (w 0xa0647b84d7101a 0x14f20c3c705030d 0x172466943d988de 0xa0247bc75b083a)) (q (w 0x8bc33c428189ba 0x2eb249fc66112f6 0x263c48149538c82 0x205c405866112ab) (w 0x177c0b48abe95db 0xd7c27545df8f2a 0x200c05a811902e2 0x302c11e8172816b))) (q (q (w 0x120c04b89c90232 0x105459984d5016a 0x2bb440186570f6a 0x2d62ca854513d2) (w 0x5cc0d2823f0a9d 0x74c234821b0ae2 0x57c31282ab024a 0xd7c4408c6705be)) (q (w 0x151432b850f02e2 0x1ed40908c7d041e 0xa2c46c860682e7 0x2f4423685910b9a) (w 0xf2c0908c7d02e6 0x2bb440180b51482 0x76c16787b51016 0x2d640b8281102a))))) (q (q (q (q (w 0xf340d285cd0aa9 0x284c16f81d30f82 0x195c44d88890676 0x134440b880d0a2e) (w 0x31f405a86410a8a 0x200a0b9c1190f6a 0x145c0b981a58c4e 0x205c05a84d1101a)) (q (w 0x145c52187ba816b 0xcec5ca868682e7 0x5cc406812105be 0x2d43f381cb0cc2) (w 0x66c2f540b5902e 0x1ed42cb8c4f0b2e 0x25fc3504173816a 0x19b210dc631090e))) (q (q (w 0x264c4b844158b22 0x15143208429043e 0x3432234c595182e 0x145435087890cbe) (w 0x122427f84bb0a1e 0xf4410d84691016 0x1ed41fa85dd13b6 0x203405a86571022)) (q (w 0x1734119854e88d3 0x74426284611326 0x33d42c889db0966 0x1ed42a28657157a) (w 0x29041e58641016a 0x5cc167881508d2 0x5ce05a85dd0502 0x5cc26889551015)))) (q (q (q (w 0x195c2ee86a10cbe 0x74605a83ff1006 0x73e33f86a7039d 0x5cc05a852b03a1) (w 0x49205ac0b506e6 0x5ce32c81190f36 0x7460b1816f130d 0xfc4092863916a9)) (q (w 0x492119c52b0bc6 0x11ac1f886a10c62 0x158c3bb80ad0466 0x46427f81d102be) (w 0x205c29583730cb2 0x20220e8c0b507ea 0x7460e8823389aa 0x15ba234c5df0fcd))) (q (q (w 0x2ba42d38739088e 0x12843da836915fe 0x2d408c836f0cfe 0xda454482e286d3) (w 0x12841e586590f6a 0x11a408c836f0502 0x201440884d51012 0xa0425083cb03a2)) (q (w 0x80c11c83f283a3 0x120c14984d50192 0x294a11cc09b02de 0x5ac54487fb081e) (w 0x1f9c1b782390eee 0x7442c28cbb0b12 0xa0440a87b50232 0x12520e8c0b5101e)))))) (q (q (q (q (q (w 0x22f429f8bbd08de 0x201428381690646 0x74440584d1101a 0x15c248810c83a3) (w 0x107451888990dba 0x1e52086c4730a6a 0x112420e41d183a2 0xda624a853e8473)) (q (w 0x15aa1b7c5070646 0x19da1f9c2470496 0x10e433a4469931e 0x130a235c5030a6e) (w 0x27743a684cb0c66 0xd8432c812118ce 0x7440b88802892b 0x13ae29887248987))) (q (q (w 0x145c40b86a71281 0x15be28781d11006 0x2cc05683f102e5 0x15bc406812b02be) (w 0x14fc28784770eee 0xd7c05a8a150a76 0xfd426181d11006 0x19433481d68167)) (q (w 0x319c16f8a870996 0x4ac1af815f0cb2 0x75e0e88803016a 0x1ddc14a8b37072d) (w 0x14ac29b881708ee 0x200c1af81d70a1e 0x75e1fa84c303a2 0x2294224848f0219)))) (q (q (q (w 0x201440885371132 0x2d44078587059e 0x20540eb880d0166 0x75c406856f0502) (w 0x120c04440b3942a 0x199c1a54089852a 0x2a0c330846b0cf2 0x74416788051022)) (q (w 0x73c45e40b58a6e 0x2d440b806f0fce 0x7444018a150ade 0x202452980b30986) (w 0x2e0425640b38166 0x1234201805500f6 0x1f7c23983b70412 0x2404402858d1362))) (q (q (w 0x8c440885231646 0x202c27f86790cea 0x205405988010cc2 0x51c58e40b58502) (w 0x11ac4ba89b11676 0x198433c86750462 0x12b2086c4ff128a 0x23ac1db81d18292)) (q (w 0x144c4d881d789fe 0x8cc4a280b5021a 0x200425a88051022 0x198433c86750462) (w 0x13fc05981cf102e 0x287205ac7e71016 0x19841c88b4709f6 0x122428b85890b1a))))) (q (q (q (q (w 0x205c05a880d0796 0x202c3f38811039e 0x2f6205ac281102a 0xf4459f89ed02d2) (w 0x203c40b803313b6 0x13fc60684a9094e 0xf2c24485890b1a 0x20044058805101a)) (q (w 0x2cc14087e7102a 0x203c5e38808821b 0xa0440a85890b1a 0x2d842b441cf8fce) (w 0x1864243861505b2 0x200c119810c8797 0x5a462382568467 0xf6c1fb83f90a7e))) (q (q (w 0xa0440a80b31002 0x2f7c0c3425789fe 0x185c3078b750cea 0x129c44a82570ad2) (w 0x20440da83cb0952 0x200440584ff15e2 0x25ac36d41878166 0x96c350861f0cbe)) (q (w 0xed42c8854519d2 0x2cc40584a7119e 0x95e40b880f0bba 0xb541fbc3410d6d) (w 0xeec15a8cd70eaa 0x276c4a689be87f3 0xfe42ee85910a8a 0x123433a8bdf0b8a)))) (q (q (q (w 0x203c12b86190c22 0x14ac0e78233030e 0x201440888170ca2 0x202c27f8af1021a) (w 0x200c05987e71002 0x200c40584ff187e 0x31d43bf40b5816a 0x1454657857500f6)) (q (w 0x231a03dc3d30a82 0x1a7440789650ba6 0x143c2af83670966 0xa0440a80b31002) (w 0x2592086c6a7101a 0x12ca0c3c3d113b6 0x2b1440781cf8abe 0x4340c384bb0c2a))) (q (q (w 0x2cc3f3880107ea 0x2d5c268880d102e 0x197c234410d816a 0x33a44df86910b8a) (w 0x16442a289db08c2 0x231a119c4b30c9e 0xa0440a880f0196 0x8ca065c0b31002)) (q (w 0x1f9c40480cb0bba 0x143c40681870166 0x12fc25788ce8197 0x61c31380cb1146) (w 0x2d4268880d0c82 0xa043f38801102a 0x43440188170166 0x4361fa8b568197))))))) (q (q (q (q (w 0x203a065c0b50196 0xe446778487008e 0x61e268880d0cc2 0x6d4384818d0d79) (w 0x61c603893d083a 0x31d4534851b100a 0x198428b846b1136 0x203460686670786)) (q (w 0x2044059880109a2 0x11bc03d41878fce 0x61c4048ccd127a 0x146c534866708d6) (w 0x19844068c0d0a2e 0x201440880cb09a2 0x128405987e71002 0x149405c407b816a))) (q (q (w 0x754217825b0cd6 0x2cc40b88cf17c2 0x19044dd85450b0a 0x10a463581a9002a) (w 0x16344048589101e 0xa0440a807b0fce 0x121c27740cb816a 0x32c02385170c56)) (q (w 0x20241e18545101a 0x16242c680df101e 0x1f9c05a807b0b0a 0x2152023c281102a) (w 0xe4444d810b05a2 0x145c4ad855b097a 0x2cc40080670912 0x1984140881507ea)))) (q (q (q (w 0xf9a03dc10d1016 0xd2449f88df028e 0x28e444d853708a6 0x14ec23588cd13aa) (w 0x25ec11888051022 0x2004330890309fe 0x10f40e840b58166 0xd2449f8c0711d6)) (q (w 0x8c440288110686 0x198448184ff12f6 0x146428980b31002 0x1ec52940b5816a) (w 0x201440889b080f7 0x19e44bd8231128a 0x75c3ca40cb8cc2 0x202c03d88090196))) (q (q (w 0x240426886610cf2 0x27ac268880b016a 0x28c205ac4d11016 0x141c17940cb99fe) (w 0x1c429e8ce302c6 0x130408380470a82 0x199c065893d07a6 0x29a4330846b181a)) (q (w 0x2044402889b0692 0x2cc400807b1012 0x11bc05a880d0a2e 0x11ac53480cb127a) (w 0x204444d86670692 0x198428b8809100a 0x20340598801181a 0x65c07b016a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,1491011),(4,10847144930335655264275),(5,1148524019999588512),(6,67),(7,1573027),(8,1148555359906676919),(9,1805979735667294212),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,80273342496796),(27,8560329698276810334377),(28,7674638256168252850309),(29,103366240837765),(31,968386083494076553),(33,62870636617056572025143429),(34,116561655931021),(35,12080971828),(36,15503646901),(45,423386197420032007),(46,807168341448865030987638505513),(51,66527433515093),(52,83021383000134),(55,1148524020133863584),(61,110512999227444),(63,869293695471509556),(64,824248351939559476),(65,1108002618603905186),(68,905329638712156295),(70,589329584920792349826102902918),(80,12148088979),(89,12282396724),(90,118209580621876),(92,1148555359436914878),(94,1017926228882399405),(95,14647097636781151133702),(96,6493974569610130817159),(98,9408902454111483855017),(101,98964570177588),(103,876630),(106,869299743725363362),(107,127558516908205),(108,116561118134333),(109,136905171460222),(110,74357940935338842264133787),(122,55012618830098828113281158),(125,8560329705974398378119),(129,69822218338743175975985174),(136,139649050722388),(138,968372886065676340),(145,73753182877625248006832269),(146,999917328870719671),(148,127008023060646),(171,7010614031154278482062),(178,14905446628856175190060),(185,999917328065347767),(187,40878608940755437874414784485063458950),(188,9445881511201511907504),(189,761165517469425716),(190,136903426236500),(191,140754199961769),(194,117108927635517),(200,468412297619251205),(201,1315075283132653572),(202,1315079681447600132),(210,105565196632116),(212,810742502202318980),(215,1148544913740734662),(220,1335399),(222,727940178971566247381821734952),(223,2150187976193350061137708989063174),(224,2150158273491089243907087965470759),(226,8781713156154913759408),(231,1148544912935420097),(234,819750800968704134),(236,1035927981531652230),(241,14295670947),(249,46733270949908),(251,262462633392378466706752110620),(252,1884323),(260,572014332448677958),(261,1432213955031851062),(262,1806001728584532012),(264,14295834787),(266,864790642713690166),(267,12685050031),(268,19647332235249081842548777),(269,77078097870489597529219142),(270,5534590710853910560796),(271,102266259734690),(274,69822679785517),(277,9408956470916921065592),(279,32945590051500394952376348),(282,105016045478050),(284,8275485593014081778220100504617026),(300,9445881520546420899935),(304,869298093988085922),(305,105558821044277),(306,14905446628856040955950),(307,1153027619626958993),(310,97926828689894800309157892),(311,468430992672546863),(313,1148555358832697527),(314,14647106643980540108804),(316,25995041347460474903633926),(318,8560158544446459527330),(320,16711581748),(324,869291495843684413),(333,311992928795593608199726792726),(343,837769598330101906),(346,200118431686700),(351,3394583748519789887508),(353,103366241058964),(358,12886450356),(366,139652204494901),(367,104465886920854),(368,5192905994554511962466671706652840),(371,1107989974220185750),(372,8707908162163903733966),(374,33539064520726),(375,657599221734023221),(376,38387305905897049524961308),(378,57430728615622984956411912),(379,963886880570130482),(380,633902377732338309335967088800),(383,35738154770449),(384,1144031967324389429),(386,76775866442615785679896731),(387,87970996723721),(391,14905446628856040898589),(393,262463237633904823839481896966),(399,292758717542432797),(409,9003056067342384013476),(411,572013783632502857),(412,524947030216791854562606645380),(421,314465183056012789434508877878),(423,106115690905654),(425,314470321507367581710836752428),(426,38085074311363111413989420),(427,869299743725289634),(428,106115691282594),(429,1148524020670759074),(436,27808614616386797918715936),(437,136904701411492),(438,140200551743650),(439,3320765250326900244509),(440,5704917069),(443,92919739514929),(446,136900540416145),(448,2398355985747239239697),(453,8523472967),(454,9408947481311798935702),(456,69824827506767),(462,1153027620231151761),(465,80273342496835),(466,2804229396311381688324),(467,6161680951611394547785),(468,2150145892881106406623418683408388),(469,999905232430735528),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(476,224307687555116),(478,1459208065542299652),(479,1459212463857246212),(482,9003051563742487937157),(483,954873076997595186),(485,609133602643964089856338354214),(487,954875284611965060),(492,51682348703776),(495,262474421489161483201370275844),(496,12027736546106405347334),(497,807168341448901064183173947460),(499,51683154108442),(501,4685932398172464201781),(503,860288146155643045),(504,1035941177416278150),(505,468430990793383983),(507,117571946960034927953240108),(511,1148544913472233662),(514,71939794170722952454521013),(515,6107603004),(516,8560329651539981877303),(517,70126220951324678992298153),(518,5167644689),(519,69824827531296),(522,1148544911525994658),(524,12148039828),(525,1153061709118496958),(526,15053020595190753755202),(528,923326993851793540),(530,3837386691973973663785),(531,932334193106534532),(533,1639360846528741420),(534,986377388634980484),(535,981897982156111924),(536,7859258839086304116829),(537,15503909071),(538,32039854998555396451901444),(539,468425493705203782),(544,119687567144360528807575596),(545,59379735519302),(546,1153052362061488304),(547,76775349870719781284741294),(548,468430991934496847),(549,130303671771268),(551,954863736451006548),(556,1153058410180960425),(558,1107986125593690175),(559,38387453479846891496267846),(562,140204444541154),(565,8188051533),(573,74961296977439791737127060),(575,140751247319216),(578,136349576364152),(585,105565196288033),(586,9408839394919601070248),(588,1148538315932745878),(590,74357940935341589365407891),(591,981902380739747986),(597,88254721147695765486141477),(600,2619671861042086060036),(601,1148544912935469256),(603,69825297113135),(610,631424986976031819071848169606),(611,16711999681),(612,87970862522377),(614,7379521881131409014836),(624,990909030104334517),(625,6376087612),(626,134155922415812),(627,391858251249393671),(628,9003051559345247076557),(629,17614380549985633289339639402496311362),(630,3837251556495415623687),(632,1148555359436914881),(636,1044941227764793508),(637,50033618231368),(642,42336096878621),(644,3959857188),(645,67625804152854),(653,8523538479),(655,105785658210167277107150926),(660,1148524020133961863),(663,139652943757517),(668,123615875171906914477318165),(672,468422195304538120),(673,9076843046387410395302),(675,14966595676),(676,23295470272987316679700125695383792625984000508038),(680,129757942939812),(683,8560329682331609587799),(685,4685945929314257789010),(686,7416460411876467294344),(687,17114456257),(688,16712122561),(689,50582434357265),(694,544994385696464934),(697,69824693051421),(699,16711688375),(702,1071984270166769830),(704,2089209),(705,609136323133165828765366542398),(716,1148518522441482390),(724,963869836059918422),(725,100615448461398),(726,4899184657),(729,414377899861377029),(733,92363339309096),(734,107764287611028),(735,58035117810536893215408182),(736,58337644489923968843964578),(737,572024230267854903),(740,200118431744044),(748,1648378493358686254),(749,1648386740299874350),(754,1148554259388268664),(755,9408884439714182652111),(769,463901001746030614),(772,4685968426419525967910),(774,9445656314170799628326),(781,302088200514816231442559287346),(784,17114800359),(797,126450682994741),(814,117110606307506),(819,4685950426316345442356),(822,9408884439711967797410),(823,38387305941911552959955004),(824,139654822838458),(829,117110606307475),(838,77682892848727232232439986),(839,99517748904069),(846,1153061708313116862),(847,963863238788849750),(854,4464575966839121977352),(855,1751936540138848260),(856,1769950938648330244),(857,1787965337157812228),(858,9187523508076727451740),(859,1751958533056086060),(860,1823994134176776196),(861,3318039),(862,1842008532686258180),(863,7748447747163028619411),(864,572024227046481959),(865,25389656068923176257732614),(866,1099005867595243684),(867,1153061705090981983),(868,87970863521927),(869,3099179116718851145732),(870,3252501),(871,1044942876696084540),(872,3318037),(873,3350805),(875,3252503),(877,134156258173124),(879,3318043),(882,628940642424331268322118254734),(883,3318049),(885,3252517),(886,134155586609321),(888,3350821),(890,3252519),(891,47832917008403),(892,32039854985043498058162180),(893,1769972931565568044),(894,604186074354929992805298602025),(895,1783483730447679532),(896,14499618272979467206722),(897,1819512527466643500),(898,1842030525603495980),(900,468430991934283783),(902,135252682399907),(903,140200686035106),(905,3187007),(910,10939777126),(911,67074571878445),(913,3219781),(915,3318085),(917,262471700778783466290145493024),(918,8486322024707429556361),(919,3252551),(920,3285319),(921,3318087),(922,135802303979668),(923,14942340130748496445506),(925,14610298737421724516418),(926,99515802632276),(927,3187055),(928,262465353586153062415385067549),(929,3318097),(930,311992929939422362203222278210),(931,3318111),(932,116010624778388),(933,797212457570738214),(934,1148524020133838998),(935,80273342496875),(936,139654687866964),(942,900800198816596040),(944,14942340132398569209922),(945,954843394345042004),(946,864771401797632064),(948,1143994578694602878),(949,963850593599782998),(950,819735405523927094),(952,27808614647920792275877960),(953,657604719426961424),(958,292768064196575261),(967,50583239622676),(974,1035908187637710950),(980,342312608973602825),(983,869295345410384034),(985,572004987136712759),(987,1071984270166646959),(991,9445881518899099844731),(993,139652271947848),(994,9482747974450886811784),(995,1153052362061512813),(997,140200686092433),(999,140204444541150),(1001,1121527164670107874),(1003,4362584093),(1004,9408879921819226218658),(1005,571992890495205405),(1006,571992890495279121),(1007,46734747738185),(1009,1035937876733272169),(1015,864791743903596608),(1027,46733606690845),(1033,12885778485),(1037,7933050310181522538548),(1038,1117012568181407864),(1044,67623992074276),(1048,1116993323036344440),(1054,73753035303672658330419349),(1057,100617461989524),(1058,1044962120432017574),(1060,127007083225174),(1062,130305014341818),(1063,100617462030484),(1064,1062973771169046661),(1065,1148527860974534708),(1067,1148555906575147156),(1068,968379483134885942),(1070,1116972980930379896),(1072,9408663734191759048854),(1077,1017930627264356516),(1083,9999933525),(1088,118210453495986),(1096,74356059173766546995822742),(1098,468396903785209861),(1100,463922444504809545),(1101,8523595838),(1102,51682885672982),(1103,59379802611780),(1104,69825297276990),(1106,463922444504735766),(1107,13503588686185123004494),(1108,67624126308374),(1109,51682885394454),(1110,34088551882774),(1111,140198672515126),(1112,47834460299284),(1113,10134519894),(1114,468400752277233669),(1115,4095636594410358423596),(1116,16710795336),(1117,8053751880),(1119,51682885673030),(1120,5369241629),(1121,140200014823574),(1122,140200014921878),(1123,4464607518426269147177),(1124,9113736524087724253348),(1125,140754602696880),(1126,69825297129527),(1128,81919253839900),(1129,9408839381174900383916),(1130,3173137230899041058820),(1131,3837251565841264443409),(1133,30240126828564),(1134,1143996227424780340),(1135,262470492037476332793191841836),(1136,50581561843748),(1137,9076622340864785694855),(1138,1040441469917642804),(1139,8486403093895547002934),(1140,1148522370866495638),(1141,5704884256),(1142,87045352525140980528283657),(1143,5839167556),(1144,905329640121639074),(1145,1842001935952134150),(1146,4021714505176212094980),(1147,123314344693284656625762348),(1148,1148522920622260386),(1149,807167736395659413864101257225),(1150,1044941227764777096),(1151,1157562009472786628),(1152,8523571262),(1153,8187977788),(1154,968354193227153492),(1155,3136216737647807332357),(1156,1153027620230996128),(1157,968374537346662550),(1158,2150158271677774301458690530983980),(1159,9408839394919600980130),(1160,106114214813768),(1161,15905554492),(1162,8187715613),(1163,1121526065158439108),(1164,88515048603696),(1165,8523579452),(1166,1071984268421759057),(1167,8523317277),(1168,571992890495352870),(1169,936841641964216462),(1170,69825162911797),(1171,4686022491056672153668),(1172,116553870221345),(1173,32989040255012),(1174,1121499673590669476),(1175,29140413874205),(1176,117110136520868),(1177,5167980576),(1178,50581561843732),(1179,414377898989232148),(1180,69824827506758),(1181,8559672094107072110613),(1182,274854729019115366590001463342),(1183,38386789261939053112442908),(1184,140754602934455),(1185,34088551882790),(1186,69825163026505),(1187,2150190453584585897409895756611588),(1188,9664208929),(1189,9002970490152766119957),(1191,9445854478608161480873),(1192,633902377325937933076073472041),(1193,129757875970212),(1195,900818885010497553),(1196,13758963876),(1197,69824827531334),(1198,1143983580289343509),(1199,815249950523097250),(1200,468414497984684049),(1201,1035894441795461148),(1203,81919790981188),(1204,16845209692),(1205,15905800284),(1206,15905841244),(1207,9076897063191639670932),(1209,17181909238),(1211,490925348289396781),(1212,127556302217379),(1213,8523710556),(1214,571992890495377446),(1216,604184865207614306663943946248),(1217,46734747541533),(1218,69822679752751),(1220,4464607518428148318249),(1221,905303798443966548),(1222,35738289086496),(1224,14227841108),(1225,1148555905367113890),(1226,30240126844950),(1227,16710811732),(1228,116556420513845),(1229,14026506272),(1230,1121531560098963625),(1231,118209782268051),(1232,136900472537128),(1233,14905446626656480772140),(1234,414377898519330836),(1235,74357424264358147099312296),(1236,12684574812),(1237,134155922341997),(1238,5704687645),(1239,67076383940677),(1240,32947139699609123953328172),(1241,3136266277794537988117),(1242,1098981675453816996),(1243,105557411733557),(1244,6174695484),(1245,134155922415817),(1246,47834460495901),(1248,33249297426088228964261943),(1249,4538191810746502094868),(1250,32989040254996),(1251,35737819324436),(1253,5704908832),(1254,4058752127206357917734),(1255,59379802611732),(1256,869298644079460514),(1257,50583239688252),(1258,69825297080375),(1259,382843355278901268),(1260,1098977826827509908),(1261,17114652870),(1262,1148524020133937302),(1263,8523358237),(1264,139646433140789),(1265,14966030368),(1266,6308929568),(1267,1148553160883396798),(1270,47834460635158),(1271,1143983580289581109),(1272,46734747344916),(1273,314473645610591117377687666760),(1274,9445881505702342918306),(1275,117110941851817),(1276,69825163092000),(1277,636364051456599911014700556424),(1278,9261373532570748764310),(1279,17114652711),(1280,100064081395765),(1281,74355948493288903081893908),(1282,83016819294246),(1283,30240126771220),(1284,32989308690452),(1285,140200551833772),(1286,8523259933),(1287,302085178200289716716452823112),(1288,9003002017000365522965),(1290,12080357428),(1291,136904701427878),(1292,8523260544995784310824),(1293,1121502422705127584),(1294,2150187986168168849249794175631432),(1295,117653516066849),(1296,243207025671061508),(1297,62871780490838325389951121),(1298,1144050652847767612),(1299,631425288912419899384035377314),(1300,1035937873579024412),(1301,28412966863737468869582852),(1302,64684615471110852134305847),(1303,314470321470415540720478142508),(1304,3837386689776091471910),(1305,1153027620096721056),(1306,698236568946338024480699547666),(1307,2990417),(1308,8523726942),(1309,9445602261084834906272),(1310,74357424264358147099336872),(1311,51683154124822),(1313,12818833502),(1314,2150158270771006118245676999958572),(1315,106115355779234),(1316,9445602263833748193440),(1317,1040435979809603759),(1318,382836208453361669),(1319,50582702825532),(1320,1148524020133937318),(1321,110512998891572),(1322,1035937873579024425),(1323,46734412161056),(1324,1035945576267300947),(1325,31434100677034289236590628),(1326,59377990410260),(1327,9076843046387410083975),(1328,124807187701924),(1329,124806717800596),(1330,1335416),(1331,127558852305022),(1332,8523726935),(1333,262470492295739760873408970758),(1334,9408663735841026490518),(1335,314465183129853808924875505708),(1336,33539064520742),(1337,463918595878494230),(1338,4058752127208035786790),(1339,103366240927877),(1340,468430989786751023),(1341,1108016912255041711),(1342,1107986125795221654),(1343,69821203193877),(1344,50581091942429),(1345,8523489359),(1346,12282404997),(1348,824257149777813666),(1349,1148524020133961878),(1350,1148544911525945506),(1351,10804756496),(1352,4058752127208774099017),(1353,35737819324452),(1354,468430990793498671),(1355,8523726910),(1356,77380661402821425928437922),(1357,126450682830909),(1358,109955995148349),(1359,9445881521099733975103),(1360,17114259637),(1361,136901949841586),(1362,9002835366219214913669),(1363,824251100920053800),(1364,554003234286264358),(1365,40545916528959928319303275651009159238),(1366,54432000286740),(1367,7248511027),(1368,1098981675319574661),(1369,1153061708849963198),(1370,631423777755100336306609701014),(1371,490942942623146004),(1372,7416383839136319111304),(1373,118210453495989),(1374,17114652838),(1375,69825095532573),(1376,9371513493580740706357),(1377,2150098842696874520912291057254404),(1378,3837386691973973729321),(1379,981897982156210240),(1380,391843407506776071),(1381,9408884439712974512304),(1382,9371914363979785339006),(1383,876604),(1384,59379802447925),(1385,38085074315869460290191404),(1386,876636),(1387,103366375415977),(1388,6174507067),(1389,6174498845),(1390,9408965508355497582782),(1391,69827176046639),(1392,35738289135648),(1393,32038895664264827462058000),(1394,9408839382824302059682),(1395,3837386676580274069545),(1396,102266461036706),(1397,74357719596934550942761128),(1399,6174416941),(1400,6174548027),(1401,1747420847360221188),(1402,1004420927289540672),(1403,869299742785708194),(1404,6752080345311889514569),(1405,9076694401208408096917),(1406,8523702366),(1407,105015642783906),(1408,69825297129531),(1409,9933299847),(1410,139646433206357),(1411,4058752127207096115207),(1412,1148544913740849353),(1413,8560194582591139094664),(1414,69827176292384),(1415,69823350923296),(1416,1004420926618452022),(1418,108312969494662),(1419,138000857333908),(1420,1148540514217754688),(1421,116560313360519),(1423,77378373754336014643912866),(1424,9408947493956987895931),(1426,1035875747950551068),(1427,124807321936022),(1428,32947139699609123953328189),(1429,32039928803546089866297350),(1430,139654687866952),(1431,1116958684124717109),(1432,571992889958408224),(1433,1044962122311065775),(1434,77077839584549018143350918),(1435,12684615772),(1436,9408947493957323702462),(1437,21103644581454906052675932435790618668),(1438,129757943079075),(1440,47832447107091),(1441,116004651442244),(1442,6308495389),(1443,67075914219597),(1444,8187813917),(1445,14942434715137905098818),(1446,14610393321811133169730),(1447,6107603012),(1448,1004420928631717972),(1449,1004420927826411592),(1452,4538394495273078022217),(1453,59927746158624),(1454,954842291477553225),(1457,17613609734229285804612571495567343620),(1458,9445687834975312445456),(1459,35737148137504),(1461,139648111247486),(1462,9445881521099733713071),(1463,13221142588),(1464,4021732521227411881988),(1466,463906499438460975),(1467,468430992672694351),(1468,12396626390484810727440),(1469,69824693149749),(1470,74356280534697629862477956),(1471,5172623582532897584992720542728230),(1472,1918587496001439842308),(1473,67077457584181),(1474,1035927981732978822),(1475,51682751291421),(1476,119859452272786),(1477,127556503502957),(1479,70126183859670450447646854),(1480,15053020596840021196866),(1481,1747425245675167748),(1483,17114341552),(1484,864738962915721269),(1485,136347495407669),(1486,135805256892580),(1489,6752080354657738350665),(1491,118208238616712),(1492,38085074315869460290175015),(1493,136901480038575),(1494,134156258173092),(1495,572013783364051017),(1496,463922444504834121),(1497,16711868609),(1499,4021867631414518071340),(1500,16712057063),(1501,1035925232349929606),(1503,6107619360),(1504,50581897322528),(1505,73753182904654541010337960),(1506,1126036811544150194),(1507,140203236450505),(1508,463901001544704022),(1509,69824693149725),(1510,696387),(1511,864737861994733621),(1513,631424986976139899957829845014),(1514,900820540922560584),(1515,1153061707239112879),(1516,215421516141055859897210675204),(1517,5704802357),(1519,67076383842349),(1520,9408884439714182586569),(1521,1182081070102560494009047964644375387787558935),(1523,10256777048639016419346),(1524,103366241173637),(1525,17114341545),(1526,20272877106370138091793196425368715270),(1527,127555161366691),(1530,900766659550568501),(1531,92918800089233),(1533,35738289143837),(1534,382838957366747165),(1535,1121499673456427156),(1536,105565801250971),(1538,17181909223),(1539,2576128490155799620174094440783916),(1541,127005875339414),(1542,69824827367479),(1543,999903581619535899),(1544,35737349390365),(1545,2150098845719558045365482201071620),(1546,15089819494550180372486),(1547,1148545463831945391),(1548,5704810556),(1549,118209647952019),(1550,77379812613877415105822880),(1551,8781695141207319584934),(1552,46732935602205),(1553,571992890495352854),(1554,571992890495377430),(1555,35737685082148),(1556,7896071221203576725568),(1557,12752183462),(1559,67076383744045),(1560,74961296977421648520183953),(1561,29140413947945),(1563,14295171158),(1564,50581561778213),(1565,50581092057133),(1566,391858251249369095),(1568,423388946870296637),(1570,2656412220204165152772),(1571,1918587497101152796676),(1572,9371981909726180876393),(1573,5839167508),(1574,8486403099393105141824),(1576,81919790997589),(1577,14942322109752514502662),(1579,135252212474006),(1580,163426221028544491710826299398),(1582,8191286718314249896081),(1583,122105418783585388170838045),(1584,6308765725),(1586,50583239565331),(1593,14610298740171107565634),(1594,51682885427219),(1595,414377898989232157),(1596,28412966872730374338822148),(1597,571987392802971689),(1599,51133398310982),(1600,118210252169382),(1601,1153027620231151785),(1603,463922444504735795),(1604,1153027619291496610),(1605,5704925204),(1606,8523538494),(1607,5192928265382676990855906528378902),(1609,122106193731488467680346156),(1610,118780872892249444759183426),(1611,9002826357364987797565),(1612,1153027620231053457),(1613,12953510054),(1614,1436706559140151340),(1615,92363339137057),(1620,761189704510177296),(1621,46734613127185),(1622,463904850171043881),(1623,97926828689898649003040838),(1624,9371981927318366920809),(1626,50582903824401),(1627,9445881521099197178046),(1628,4685936917166730846270),(1629,8486403092796035375156),(1631,954875284611965077),(1633,3099179117818564100100),(1634,8191336262859966857351),(1635,8191336257911895941255),(1637,38387232159441056772317225),(1638,31435871762645741338026025),(1639,9371765736939972976680),(1641,7248502869),(1642,3837138962656239099909),(1643,2150098843603716459575852614696964),(1644,8523710524),(1646,314470321470429051519360253996),(1647,4058752127208505663561),(1648,14966317166),(1649,69825163092048),(1650,1035941177416278159),(1651,100061262823477),(1652,609138438975003871658447847592),(1653,869298644079485090),(1655,69827176489039),(1656,4649056922774018572317),(1658,17114652807),(1659,6308470801),(1662,7248240693),(1665,9187523510829667311703),(1666,105007723020320),(1667,14905541226988472623148),(1670,67076048461901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24f430384f712d5 0x19841a48a690ba6 0x11b4239846f0812 0x200c14888051022) (w 0x20342c38585181a 0x20240598801016a 0x20540658cbb008e 0x130203dc07b0502)) (q (w 0x285467140cb8992 0x1ee05a880d00f6 0x205a05ac6a71211 0x37e023807b17d6) (w 0x51e28a810d834a 0x5a4630851106dd 0x200c0a388050f2a 0x5a41b7414781be))) (q (q (w 0x6361b380b4830f 0x119c057881b0995 0x143c03d88170ca2 0x51c4068115021a) (w 0x696120844a815f 0x10bc26a8ce50931 0x51c406807b102e 0xdb4607814e83a3)) (q (w 0x29c48788030646 0x2bc0d280c503a2 0x143c03d88170f6a 0x202c3ca8501021a) (w 0x248c0a3880d09a2 0x25414980c9013e 0x11441b740af808e 0x31619184e30a7e)))) (q (q (q (w 0x32405780410271 0x5bc0238293012a 0x43440280c4815f 0x134440587950a02) (w 0x294a062c147101a 0x255c3bb41a5828e 0x266c0d28795015e 0x134440587950a02)) (q (w 0x3d2057c147101a 0x2bc08a80910332 0x1fc148890f041e 0x2cc3da80c51006) (w 0x203403d8817008e 0x11e086850f028e 0x11e02380df0925 0x1ee2e987c712f5))) (q (q (w 0x1daa03fc46719c9 0x2b40518c3101ee 0xd6406380c902aa 0x2be3e88267071e) (w 0x3dc07e80890ed5 0x3164fd89d08167 0x2cc61888b314ee 0x11b4250865b012e)) (q (w 0x1e1426f87d104ce 0x14dc41b816302ce 0x128432d8b870a76 0x220a059c7a30a02) (w 0x3141cb40df89ba 0x99c14a8483015e 0x5c426c80970fa2 0xe7a057c0df0cb6))))) (q (q (q (q (w 0x37e354839b19d6 0x67c2d3869f0405 0xb9a07ac2910142 0x296a086ca850b56) (w 0x2c0234115835a 0x17742a28aea828f 0x1ebc51e41558c9e 0x274402341a5873e)) (q (w 0x75e21d89ae83a3 0x83e1a181b50c11 0x8ce2a2859101ad 0x3cc37b83410881) (w 0x64c37786eb0da2 0x16c63c42418062 0x19042748ac680b7 0x99e024804684af))) (q (q (w 0x2b0a140c857008d 0xa8c49842d18542 0x145c1c88a1c85e7 0x4c409a896e8787) (w 0x19343548a3b0c7e 0x5c44d48a3287f3 0x15843238b2d0cc2 0x13fc26e86a90f92)) (q (w 0x12b2214c8b90813 0xd844d3442f856a 0x198448a879e8877 0x112e51788b68883) (w 0x89444d846b180d 0xc5456c44538cc2 0x132c2438c8a88cf 0x123e21e8b7088d3)))) (q (q (q (w 0x3bc2538c3b0cfa 0x13fc48189350c22 0xd45b844938532 0x12be46d89cf095a) (w 0x9f2261c8eb16f1 0x2c7c170427d8b82 0x21c44d687a285c3 0x13a651d80468993)) (q (w 0x17e030805f05bd 0x22da277cae5008d 0x18a45e145238716 0x2aec023456f8c3a) (w 0xb3c4d688e48ae3 0x26b42b845758f3e 0x260c26645958f3e 0x219403384890fc6))) (q (q (w 0x13363cf85750b2a 0x464605828b072d 0x1104437457586be 0x165404180468b2b) (w 0x1f2432b84cd10c6 0xbe433640838d4e 0xbe448d886e85f3 0x29243cf830b0a0e)) (q (w 0x20e0b887c90106 0x21bc3cf830b123d 0xa8c005865d0b83 0x177e3e48863008e) (w 0x85c43786530875 0x177c3cf82b1141a 0x85e04184cd02e2 0x28f430085fd0add)))))) (q (q (q (q (q (w 0x292415883970516 0x20c0b885df042e 0x20e1af84cd0f92 0x13340b885950bbd) (w 0xd84353839e842f 0x20c1548a47042e 0xe5a041c1710f92 0xd7c03782910b82)) (q (w 0xb02037c1710106 0xc9c66c8083845a 0x2b940a88a8a842f 0x9f456b41518016) (w 0x11e451b85c884fb 0x1e9c178443b8872 0x11ac53742f186f2 0x246c19583170cce))) (q (q (w 0x264218bc5070cc2 0xa2448d447989fe 0x59c21d44cd9136 0x14dc17882311506) (w 0x11e2178c91b12f6 0xbc429d456f89b2 0xeaa037c06f0ade 0x1bc287851701ea)) (q (w 0x2eea037c0471576 0x3d61cc8c83151a 0x1bea0a8c18302a1 0x176c3af87010b8e) (w 0x198c2b3856908ae 0x19f433c8adb0c1e 0x31243d6888d0a0e 0x70c0a8889310be)))) (q (q (q (w 0x27441ab82451496 0xc2c15181ab0306 0xd5c61541518662 0xcc40a88a510fca) (w 0x1f9406a41518546 0x44432289b485e3 0x9f4624439990f6 0x9f602485850fca)) (q (w 0xbc41738be91599 0x9f403388850cb2 0x9f60a882a30732 0x14a4528870d01e9) (w 0x9f432983610d4e 0x11c151806f02a2 0x3d62818cdc80df 0x340a0a8c06b02bd))) (q (q (w 0x188441685930a8a 0x9f426b882284fb 0x2fbc544840a84fb 0x164c599817f0bee) (w 0x1274012417f8a8a 0xe6626d817c85e3 0x30142f78b6f122d 0xeae2a285930fa6)) (q (w 0xe640248047063a 0x102e49d89d28733 0x2f121ccc39904f9 0x3ec58a82ab0936) (w 0x20da22bc5930a8a 0x19c422b849d94d2 0x12c1e782130846 0x17bc48b854f1786))))) (q (q (q (q (w 0x1f4c2e9863d180a 0x151423288410b26 0x5fc26d85770092 0xe642c985450fa6) (w 0x134c24e404984fa 0x11942bb88410092 0x15143e985d304fa 0x2602024c3990b26)) (q (w 0x184c5c1404b8356 0x9f6352845882ff 0x292a1ccc3210e09 0x31843cb435d86ba) (w 0x30142f7891688af 0xed42a2859301b6 0x221424484ff094e 0x138c1b740db89ae))) (q (q (w 0x11662888a3e86df 0x127619485070cf9 0x2b8206dc0db0ea1 0x18f413e44d3867a) (w 0x2600480f284fb 0x14a60248c0d132d 0x14a42b7c62101b5 0x1656324899c8a53)) (q (w 0x36c2ca8a0d008d 0x14a441a87a104fa 0x102c49a427d89b6 0x9f2205c4ff063a) (w 0x1ecc2b743ab8756 0x2a7413e80490a53 0x20ca1d5c4dd0756 0x131c02483ab0a52)))) (q (q (q (w 0xbda1d5c27d09ba 0x128402480470532 0x12842cf83ab006e 0x9e201bc4dd04fa) (w 0x25f415e827980ae 0x9f614c8343184a 0xa6416b827905a9 0xde26b803684f3)) (q (w 0x1c16b82d105b5 0x331c50b42d1859e 0xa6410c43ab998a 0x2d8a294c31d0433) (w 0x15be1678007064e 0x135c51645958572 0x1194419883501b6 0x18f42a289bb04ae))) (q (q (w 0x95e211841f0092 0x1ecc06d8b190f9d 0x136c41a40db8092 0x20dc12b883301b6) (w 0x36e26384d709ba 0x95e07380ef0add 0x53a232c5f70191 0xf3c47f413b8276)) (q (w 0x53e5dc8c0509b6 0xf3e2f4895f0d19 0xbf40ad813517fd 0xa9406e8bc50606) (w 0xf3c29785e1043e 0x6a460284db093e 0xde400780370c92 0x2ee42a2863d01b6))))))) (q (q (q (q (q (q (w 0x1a4c1d540db8846 0x127c5e286710d2a 0x17440d182af05d2 0x12416780db0426) (w 0x745dc85930a8a 0x76211841f022e 0x53c00e833306d5 0x124167864902ee)) (q (w 0x164c2a2863d006e 0x5da00ec4dd1772 0x2ee400e801509ba 0xb3c32485450b26) (w 0x7626b80370092 0x57201bc30b1831 0x1faa024c0b106ea 0xc8c3d140db8b76))) (q (q (w 0xbc20a7c83701bb 0x165416c415d855a 0xedc60341778532 0xabe28c8b2a855b) (w 0xbc619389770ced 0x1f6c48d814b0575 0x1e7a0a5c3230532 0xcf41fb42fd935a)) (q (w 0xcce32385608607 0x1fa432587b30fe9 0x10a4354857712e6 0x136c3f983330ffe) (w 0x96635282588667 0x31621b5c9ad0f25 0x271430880e3187a 0xa641948c3b0cf2)))) (q (q (q (w 0x1c3c02343758a0e 0xf3e3d889ad0757 0x1dd42d684d90fe1 0x143c5eb89d1073a) (w 0x1a9c1b387f30f62 0x1fb41e78375008e 0x14ec0b1800a873b 0x1fb41ba8047073a)) (q (w 0x13443fa85070f62 0x2e3ff83cf0fe6 0x283a1cec431008d 0x2c3c943cf8912) (w 0xfde28387928017 0x32e1e980cb0a81 0x108e3f4852b0929 0xc2c1948ab1008d))) (q (q (w 0x197c4ee8679154e 0x9ce139861f0c66 0x18440748a2b0979 0xca414b86790576) (w 0x2a8408c804713ba 0xfdc3f482730a1e 0x3172139c4230fea 0x9cc3c943f78a5a)) (q (w 0x1dc2005c7ff0016 0x13fc3308d0d09f6 0x108e2cd8c1e84e7 0x256c244838b04e5) (w 0x2c1fa84d50fea 0x226c603834a84e7 0x2a0c28c85368697 0x240c594897a8863))))) (q (q (q (q (w 0x144c33084ff0412 0x1d7c45344958a32 0x127e23785310e02 0x1faa263cc610f25) (w 0x1a6a296c333193e 0x215c1c2833b0d46 0x191c19987eb01b6 0x14be28a83d88667)) (q (w 0x143c1b58333008d 0xf5c29d895b0ffe 0x13fc00e87f71342 0x1fd426d87f30a5a) (w 0x312c3fa433389ae 0xc7449a452d81c2 0x1fcc29683328adf 0x11a199c4d709b6))) (q (q (w 0x13dc29d42a7854e 0xbc630c82f08a5b 0x20a22c9c3731565 0x2d6c1c48b830446) (w 0x65c02345958632 0xb161628046832f 0x11a164c2c9008d 0xb1c02342e785ce)) (q (w 0xcbe1978046858f 0x11a198c331008d 0xb2c02341018202 0xb0e16180468597) (w 0x4122cdc643008d 0x3dc02341058562 0x3f607e804681ef 0x11a2cfc63f008d)))) (q (q (q (w 0x67402345bb8c8a 0xa8e1518046833b 0x11a152c2a5008d 0x68c023419f833e) (w 0x69e0d380468347 0xb320d4c2b10351 0x26d402342cd8562 0x171e49680468b83)) (q (w 0x11a2e8c96f008d 0x2a2c02345df8f8a 0xee01d80468bc3 0x11a2f4caa1008d) (w 0x29b402345eb93b2 0x17de53e80468bdf 0x11a2fec68f008d 0x298c023460194c2))) (q (q (w 0x18865b280468c13 0x11a313cc1b008d 0x24c402346318e7a 0x190e35f80468c7f) (w 0x11a322c84f008d 0x28402346479086 0x19264fb80468143 0x11a325c2b11635)) (q (w 0x16fc0234667950a 0x16662cc80468b7f 0x11a10ac215008d 0x1574023466991a6) (w 0x16f62de80468abb 0x11a338cad7008d 0x1064023468d8e6a 0x1a3e46480468833)))))) (q (q (q (q (q (w 0x11a348c94f008d 0x1974023422b8456 0x1a4e42880468cbb 0x11a34acc97008d) (w 0x138402341e383c6 0x19ee33d804689c3 0x11a06ac0d5008d 0x35c02340bd817a)) (q (w 0xac615882f681af 0x11a17bc405008d 0x2c5c02344059216 0x1a963a480468d47) (w 0x11a35fcaa5008d 0x43402346d195f6 0xbce1798046821b 0x11a059c0b3008d))) (q (q (w 0x16a402340df81be 0x2be05780468b53 0x11a062c0c5008d 0xfe402346dd91e2) (w 0x11e119804687f3 0x21ca119c4810191 0x24ba37bc879003a 0x15342a8859b0312)) (q (w 0x5560aa887c8e1b 0x10021e2c5450789 0x7b2387ca830716 0x4e2392c8db04ae) (w 0xb0239ac39f0e96 0x221239cc0ef120e 0x1c1ba473d9236 0x18242a94375859e)))) (q (q (q (w 0xe6618883988e93 0x1d2e66b84ed0d71 0x1cdc5fd831f1a0d 0x5d40a3475182d2) (w 0x19ac29086968ee3 0x89c66c46978ca2 0x89e0c5832703d6 0x1dd630e862d0591)) (q (w 0x13fc25681d7095d 0x2adc25747778cc2 0x59c20644af939e 0x80c39681fa881b) (w 0x172c2d2854c8e5b 0x10f459d43c18782 0x17223bfc4a9095a 0x2d2c3954789887e))) (q (q (w 0x16b43b887848f2b 0x1f443d184d910ca 0x1f4414182608f37 0x68c152821f106e) (w 0x19043e882c3058e 0x141c39e47af8202 0x1ebc3d1830b0f36 0x1a7c2ef479b906e)) (q (w 0xdf43c245df8142 0x25f44c681ab02d6 0x220c2ef88830686 0x4bc032815686fb) (w 0x7fc11a8ae9026a 0x80c16482c5171e 0x1f44050819f0d3e 0x18dc4cb84ff124a))))) (q (q (q (q (w 0xb3c00e863d06fa 0x55e41b88830b5e 0x220c5bd84db10e1 0xdf461b869086fb) (w 0x20dc441815709ba 0xdf627f8ad082af 0x9e4495830315e5 0x160444245df81de)) (q (w 0x21920abc88302ae 0xafa348c88309ba 0x16bc14982030312 0x1e8c280831b01da) (w 0x220c41b8997012a 0x5ac23b89ca8f5f 0x265c3d787850f63 0x1a463488883106e))) (q (q (w 0x3f42d485ab11c5 0x16ac2e847af8546 0x1a442cf87af0d7e 0x220c0ab88230c9a) (w 0x55c2b0888282af 0x2bdc60e872c8d23 0xa4435485af1212 0x19340ab801d0fa2)) (q (w 0x55c0b888830d22 0x16ae33385aa82af 0x5bc3c282771231 0x20dc0a781570fea) (w 0x13fc4cb415782e2 0x2f2441145af9106 0x1a463fa82970546 0x53c39e85811105)))) (q (q (q (w 0x286a0a7c5af06f2 0x20dc44181570fa2 0x1f441ac45af829e 0x1f44441815701be) (w 0x53c41b85af0662 0x26b44cb8882829f 0x5520a7c7a3029e 0x80a0aac7f50b12)) (q (w 0x94c4a141578b0a 0x6344424253849e 0x83438c8350831b 0x26540838734841b) (w 0x21f44e281b501c2 0xa0c546830b02aa 0x1f44353839f0736 0x53c3fa8367059e))) (q (q (w 0x1f440a3818d110a 0x163446b4155910a 0x136458188650f0a 0x19ec0c481a70ed6) (w 0x53c3cd81010586 0x125c6008642831b 0x1e140b786c90ed6 0x8dc0d388b305fe)) (q (w 0xc2c3cd83790202 0xbfc3c24237831a 0x1a4a141c76b1606 0xa941538283109a) (w 0xc2c11b86090592 0xde4080859b031a 0xf342de418d8f36 0x1e142d687a2846f)))))))) (q (q (q (q (q (q (q (w 0x219411b88b317ee 0x1fd40cf860910d6 0x22ca0c6c101031a 0x5a41c441a7834e) (w 0x67c06e87a306ee 0x22ca11bc0a10d3e 0x27fc43e4283802a 0x1e8c07289f086ef)) (q (w 0x152411083a919ae 0xcec19e8343110a 0x1fd442587d110fe 0x6ac348887d054a) (w 0xf1416b829705b2 0x1dac014869110fa 0x1dd4351810710e2 0x16a416482970c12))) (q (q (w 0x63411b88230506 0x16a416482a70b36 0x16ac0d3859b0506 0x4e405685a8834f) (w 0x5bc2418097018e 0x9a413b878509be 0x53c0c6865b0712 0x69c11b87f501ba)) (q (w 0x2bc26f40dd943e 0x20dc0a7818d0cb6 0x2ca433c40af81ba 0x14fc23a866112f6) (w 0x14040b385190a26 0x212c43f87a30166 0x63443880b3829e 0x20dc0aa80af0f0a)))) (q (q (q (w 0x2cc44241a781ba 0xa8c06a85ab11d2 0x37441b88710fa2 0x2be0578785031a) (w 0x2bc4118171034d 0x43a057c0dd106e 0x248416d80590542 0x1b5c0da858915ce)) (q (w 0x2ce1a186ff116e 0x356103878919f9 0x3760b8867f02a9 0x208c32982f90349) (w 0x5c41b380b501ba 0xb8205ac6a70fa2 0x2d441b40dd9906 0x14ec28a836e816b))) (q (q (w 0x6363fa80db0f26 0x225a0d2c6130ced 0x15420d3c7ab141a 0x2ce211bc5cd0346) (w 0x1a9c5b642838c52 0xbe647c869885c3 0x1a621b7c5070f55 0x1fb40c6435b86b6)) (q (w 0x6363f5879302d2 0x145c18b43cd8a0e 0x125e26c87e288eb 0x1fac0058a0d062d) (w 0x31843c987ed0ff2 0x15435e43178f26 0xde41e687928a93 0x2c28b8316879b))))) (q (q (q (q (w 0xc5e25a83cd0fd6 0xc5e18b84d10fe9 0x1adc5a584b71201 0x25143aa87591362) (w 0x8c41e6c6730b92 0x61c2288c60896f 0x141c33c86630a7e 0x13fc62086888b53)) (q (w 0xc5c3f986611206 0x11ac17584b68b57 0x226c48184ff12f6 0x9cc3f884b78cc2) (w 0x1fb43fc85ab0fd6 0x1faa139c3170fe6 0x9ce139800b098e 0xc5c3f9836b04cd))) (q (q (w 0x131e22888f686d7 0x17743ff8ccf152d 0x102c13345ab8ba6 0xc5c3f985ab0b5f) (w 0xc5c2d787f28b57 0x2c843ff45af8fd6 0xbda2dec97b0cea 0x102c2de86438b8a)) (q (w 0x15ec2d78ce904b6 0x9cc28787eb0b56 0x1fcc27f86550a8a 0x28140af45ab862e) (w 0x23ac3ef81630c32 0x9743f48a7111be 0x1fe412287b706c6 0x198448182310fda)))) (q (q (q (w 0x1fcc00584ff12f6 0x15ec67481ab062e 0x1e4a12ec36b0a8a 0x23ac1db84ad0292) (w 0x9742e98a97180e 0x240c118836b0fd2 0x1984289851912f6 0x1fe427f85ab0016)) (q (w 0x1954139850f0fda 0xc5c3f984d50fe2 0xf440b9425d8b22 0xcec1a48a950fd2) (w 0x9cc2eb850f152e 0xff20b9c25d0fee 0x2e021b1c3b708e6 0x52401586b91346))) (q (q (w 0x2d1c52b8403091a 0x2cac4d883b708e6 0x12544bd83db0462 0x144c28c84ff1206) (w 0x5cc1b5c6610b0e 0x1fe426b87fd0b0e 0x9cc18b87f30fda 0x1fc20b9c25d0fee)) (q (w 0x2aa20b9c17309aa 0x26c22d5cadf048e 0x2384271822d0fbe 0x1fe418e8ad11372) (w 0xc5c3f984ff0fda 0x36c27145af8fe2 0x2c3f687f90e8a 0xf6c0158b8081b7)))))) (q (q (q (q (q (w 0x61c20184ad091a 0xedc3ef847306c6 0x36c0c3c4ff082e 0xccc3fe85870b5e) (w 0x1fdc25a82730fda 0x5cc00587eb04ba 0xc5c3f984d50fe2 0x46c1838aac81b7)) (q (w 0x14fc0b185650802 0xccc27f87fd0b0e 0x36c22d845508de 0x1fdc13983170fe6) (w 0x36e26a87f104ba 0x145c27f800b0319 0x1fcc06d87f504e6 0x175c54b400b862e))) (q (q (w 0x126c09384ca81b7 0x15c45641278cb2 0x30ec2ef41739286 0x63618e856f0532) (w 0x2b440c986f10771 0x240c30888e10fbe 0x9762b780ef063a 0x974139c6131875)) (q (w 0xf3212ec31d1206 0x25ec4a28bdf030e 0x61e57886611236 0x2fea183c0bf1655) (w 0x259c16543179a0e 0xee62c684ec8667 0x250a1e6c49114e5 0x117a20bc3490d82)))) (q (q (q (w 0x117e54185d50a3a 0x2822276c6710015 0xc461888af1094a 0x1522252c30b0c01) (w 0x152620183fd0056 0xff401580551701 0x13fc4e740558806 0x16be1a183ea8acb)) (q (w 0x16f61a482251925 0x15fa2efc4ff1041 0x21022bdc57b166a 0x2a331c87b0816) (w 0x5bc62e4671833e 0x80e101800a8ce7 0xb1a1cfca47073d 0x16b43d6467b8b36))) (q (q (w 0x246c348c86f0f1a 0x23c18584790d27 0x914571403b8076 0xb1c3d681d115b6) (w 0xa9c27f8aef0b36 0x1da443d88930fca 0x1cfc2ec469986f2 0x7b413d81b50e0e)) (q (w 0xb0c19d81890d0e 0x246c4a2830b072e 0x1984134837915de 0x2b6c57145d9930a) (w 0x2b5457785d90f3e 0x2dc34c898508f2 0x4dc0388379013a 0x2de00584d10076))))) (q (q (q (q (w 0x132c3118639058d 0x1334185850f0d1a 0x18c34884791236 0x4dc09980b7010a) (w 0x2de0b8826909a2 0xb0a2ecc7c9028d 0x184c33c830b026e 0x9240f682d50312)) (q (w 0x51a311c071048e 0x2b6c3a0468d8f22 0x2bbc56a83790d1a 0x17660b885d90c46) (w 0x2dc2ec84d108f1 0x2de05784d50016 0x3dc153859b0591 0x51c01d45d98312))) (q (q (w 0xee0b8801909a2 0x132c185852b0d25 0x46c3ba86a50586 0x13440318479026e) (w 0x1da2031c03b013a 0x166c55e8bad12da 0x1764268879d08f2 0x135401d8063010a)) (q (w 0x7bc35681890356 0x1c405780b703e2 0x172c01f403b8016 0x166c2a28bad0aa6) (w 0xb2201fc58514aa 0xfa031c0f7054e 0x189a01fc00b09aa 0x1dc4153849b060a)))) (q (q (q (w 0x195452f809d0eba 0x135452a859b0a8a 0x163401f8181007a 0x2c057803b0b0a) (w 0x246c185867a8077 0x1dc407b82a7105a 0x134404e876d0bbe 0x16b43cb403d8f72)) (q (w 0xf4047803f8ef2 0x207a01ec571103e 0x2140308405007e 0xec26a803d023e) (w 0x1354057403b815e 0x13c2378b2a807b 0xfe3ce887310ce 0x1cdc1188759085d))) (q (q (w 0x1854245867516ee 0x1e3c25483710c22 0x143c29b80e1001a 0xa54266408595aa) (w 0x2760b38b510f06 0x2b5401f808511a2 0x1f8c29d853702c6 0x3dc07e80e1015e)) (q (w 0x143c0808479007a 0x14ec0b1809c807f 0x11e405788d10a1e 0x2a0c59d40858202) (w 0x26c204ec00d16a6 0x12a4245809d08de 0x273c2da84390462 0x1e3c2878537001a))))))) (q (q (q (q (q (q (w 0x74c202409d81c2 0x3f43ae881f023e 0x99c3b640b781ee 0x2dc2378b2b009e) (w 0x21429b809d019e 0x384057850f007e 0x11e401e80f701fa 0x1b44234403f8202)) (q (w 0x47c00f80e10cb2 0x19d43aa82b4810b 0xeec308848d0d5e 0x1e3c19584ad0952) (w 0x3402780850f2e 0x40423c80e1015e 0x3f42b8876c813b 0x27440f40b781ee))) (q (q (w 0x21605780b7010a 0x27600684311675 0xf441f68ac510cd 0x2de43786510996) (w 0x1b6408782ed0751 0x47c05b83bb0026 0x12b42da800d009e 0x12a42468615090e)) (q (w 0x1f2c3b940138462 0x1da4013875d0b5a 0x16d4057809d0026 0x8c418584ad087a) (w 0x273c25486110cf2 0x29542cd86da8027 0x171425683b50026 0x3f40708085139e)))) (q (q (q (w 0x4e080847901ee 0x98406385ff046d 0x246c1858621015a 0x51c14a88dd0672) (w 0x5d431887cd01fa 0x234443185ad0f06 0xfc009810108f2 0x4e01e803b0016)) (q (w 0x58c0ba8b5d0a7d 0x4c0b88ba6807b 0x1572009c0af0076 0xee1fa809b1222) (w 0x67c00985a711f9 0x16b43b9403f8026 0xec05080270eba 0xfc04a80910116))) (q (q (w 0x48c12140138026 0x5c4519403b8c02 0x173401d403f8fc2 0xe3c26a83590346) (w 0x166c26887e1007e 0x1e2c23b8cb48077 0x13541cb886d052a 0x21e427f87ab02e2)) (q (w 0x4c057803b09a2 0xfe48f87aa8077 0xec042c8970616 0x2bc26b803b8026) (w 0x135c3f083aa8143 0x4e00980af0142 0x291a050c03103d1 0x68c1638261054a))))) (q (q (q (q (w 0x2de16181810b36 0x31e0dc8a670fa9 0x1e7a091c1e30f99 0xd641cf413789b2) (w 0x2dc19783310832 0x11e448d417582e2 0x67e05b830b0c92 0x333451c80cb1279)) (q (w 0x1364122879f0b1a 0x48c3d3879703a2 0x141c28184f708f2 0x67c0058b3709fe) (w 0x2dc0ba8395001a 0x11e2065c0130a2e 0x32c0428b3709b6 0x55a065c0b70cfe))) (q (q (w 0x2dac0bd8091033a 0x1aa423d86a710f6 0xe4c00984b50c92 0x1c320abc0b702ea) (w 0x151430983b51226 0x2146248903094e 0x4c244830b0f5a 0x2dc0ba86a70b0a)) (q (w 0x2120bdc0cb02ae 0x5d40bd80670d4e 0x5ee05b84790026 0x5d40bd86a710f5) (w 0x1a9c0ba417b8196 0x17fc2fa808c833b 0x6d434880c5111a 0xb6426c81330356)))) (q (q (q (w 0x78c1ca8107022e 0x1284088863f052e 0x1b240478768811b 0x23409c84d90d22) (w 0x20b40ab800b072a 0xa9c30480b702ea 0x32c25081110c7e 0x5d4354819d02f6)) (q (w 0x14745418aaa811b 0x2341158084818b 0x2041fc80b7010b 0x19140464081811a) (w 0xf40a3887a8197 0xc2c091806f1236 0xf605b8479011a 0xf4033858d00dd))) (q (q (w 0x4c04080cb0016 0x29ec5e9403d811a 0x197c2f08653020e 0x246c4dc86790222) (w 0x4c40a340818546 0x1e9457c8111043a 0x125c03780810a0e 0xb3c185801306f2)) (q (w 0xd5c17986490942 0x78c0e8835d0662 0x23415180b7007a 0xfe2040c0b7010a) (w 0x204046803d03c6 0x225c0b3840e807b 0x5c404481470f16 0x3dc07e87ab10ba)))))) (q (q (q (q (q (w 0xfd421481b9007a 0x162403340818026 0x2c0098081010b 0x51c23a887a8103) (w 0x204468887502e2 0x404009800d06f2 0x6e436e81b9007a 0x4c25a84de8103)) (q (w 0xf4040808d8202 0x5c452180de8103 0x20400981b90a2e 0x21ec09a81468103) (w 0x6e401e81010102 0x20601e801310ee 0x2de44b8cb100cd 0x32e00988770079))) (q (q (w 0xf2045c08b0015 0x59c4fc408d811a 0x2240a3878310f6 0x48c046847902e2) (w 0x4c06588d10c62 0x1e92044c03d0202 0x22400e88731162 0xf407081010102)) (q (w 0x1e944de80138026 0x96444c403d803a 0xf4244801d03f2 0x15dc3cb403d8812) (w 0x27ba040c013137a 0xf424484290f66 0x53a01ec0130102 0xf632d803d1766)))) (q (q (q (w 0x162c6664081932e 0x3222046c5170113 0x1bb4148801d03f2 0x18a443d808d0016) (w 0x2042b085810c7a 0x196c37b84290d52 0xf601e817d1042 0xf2040c4d9103d)) (q (w 0x7fc005403d89b6 0x2a34230860a8197 0x1a9c4ed85dd0966 0x18bc27840df8b22) (w 0x17ba091c5270bce 0xa2c12141318242 0x170c22d88b68267 0x55e0188cc2828f))) (q (q (w 0x5a4013417582e6 0x62457f82f482f7 0xa8c2cd86470bd6 0x23c4a4419d8b1a) (w 0x4640b180fd0272 0x167c32685d0833f 0xcec157889a83a3 0x196426a82e70f3e)) (q (w 0x234402787a701c2 0x13c62587a2809f 0x5ec23c88d101c2 0x17a408080f70f5a) (w 0x13e0b4819f0232 0x2c3cf819d0f55 0xb3c4a48ca9012e 0x5ac0b48379001e))))) (q (q (q (q (w 0x7440b1813900e2 0x312027c119009e 0x5cc595409787a6 0x16440fc40c584f2) (w 0x676271852c82f7 0x7e4007859d12f1 0x61427c8764833f 0x60c2c6800b19b2)) (q (w 0x1714108875d162a 0x29942c283ad167a 0x198435a4185875a 0xecc58a876309fe) (w 0x1f24477884883a3 0x74e2c4858d0faa 0x74c0ffc19f0015 0x6143b181d110ba))) (q (q (w 0x31c2c283ad076a 0x7e2063c3ad0b0a 0x13fc44f85c5175a 0x166c1778c18830b) (w 0x2c541da8763030a 0x3442a44185875a 0x127c159841d0c36 0x25ec66c850309ee)) (q (w 0x254c33089270b8a 0x6e40fc81e30e3a 0x2c541da83a30e9e 0xeb40c282110eba) (w 0x1cbc47d41d1818e 0x1cec20183fd0a36 0x140c27b849f11be 0x249c2e2897b19fa)))) (q (q (q (w 0x254c0058661042e 0x7e40cf81e30e3a 0xe8c3a781d10372 0x1d740638b15076a) (w 0x31e1d681850422 0xe320c2c5b10015 0x164a0cfc6510236 0xd9417041d18ca6)) (q (w 0x78e0b8857483a7 0xbe2108cc571121 0x16d45db421d8ca6 0xa2e2cd874884b3) (w 0x24f2153c31d0d29 0x16d44d842af8b6e 0xb1e12585aa8567 0x86a170c64f0af5))) (q (q (w 0xf7422f421b8c56 0x160c7800485db 0x235217ac58706a5 0x22bc43042f9801a) (w 0xa140054305859e 0xa1e143800a850b 0x2a0ccc1990015 0xa3c0054197832e)) (q (w 0xa46148800a851f 0x2a197c5a70015 0x168400543318b2e 0xa4e149800a8673) (w 0x2a13fc27f0015 0x2640054095812a 0x26e04d800a8133 0x2a048c0910015))))))))) (q (q (q (q (q (q (q (q (w 0x70c0054087810e 0x71e0e3800a8387 0x2a0e6c1cd0015 0x66c00541cb8396) (w 0x6860d0800a8337 0x2a049c0930015 0x72400541f583ea 0x7ee0fd800a8393)) (q (w 0x2a100c2010015 0x76c0ea400b83fa 0x6a60ed81a883ab 0x12da0edcafd0695) (w 0x13fc0c341fd8a1e 0xe8c3a7819f0ed2 0x1da20c3c3b1075e 0x16140c3434b92f6))) (q (q (w 0x1e742d2875d0ec6 0x67c3b443538b22 0xec41d7835312fa 0xcbc2c8879d036a) (w 0x12dc63d836a86a7 0xe8c3a7819f0ed2 0x9a1acc3b1075e 0x4c3b687631842)) (q (w 0xd4e3b683530eca 0x49429581fd0ed1 0xebc1d1874f06a6 0x16943ae87630762) (w 0x2834013435389a2 0x7f43b1435d8ed2 0xe8c3a784d1024a 0xec41d7819f0ed2)))) (q (q (q (w 0xec0c3876483fb 0x67c32d84b506b2 0x7f43b683b1075e 0x3384092403b920a) (w 0x1da42e9825f03aa 0x19542bf81878af2 0xec41d783b313b6 0x171455741fd86a6)) (q (w 0xec26a875c84bf 0x154a01dc1fd0f3a 0x9a0fec59b0ce2 0x31c1acc1fd135a) (w 0x127401343658766 0x171406381fd071b 0xecc1b2876305d2 0xec1a9842d084e))) (q (q (w 0x31c1a983588077 0x284446d43598766 0x72c4bd876d09e6 0x276c32a857f0ed2) (w 0x17140c485870f3a 0x136417485530eba 0xebc1ac87630c82 0x7f4213842d0762)) (q (w 0xd661d980c706a6 0x2c240948655030d 0x16342c4875d0f3a 0xebc1d9803b06b2) (w 0x217201dc3530762 0x6a201dc03b09ae 0x4a62a9854d0476 0x1d920c3c2910401))))) (q (q (q (q (w 0x26458541a98816 0x136441a4099830a 0x19042a9423b9066 0xcc40fd4353865e) (w 0x60e0c0818303f2 0x11b43b98cab004d 0x1d7404d84110132 0xebc06385850b0e)) (q (w 0x24aa04cc7630306 0xec3b5418385de 0x6240c1867085df 0x5fe0bf8c268307) (w 0x174c35389930439 0x60466c856b0222 0x5fc3b280270652 0xba40fe83d70b8a))) (q (q (w 0x1e7426885870ed6 0x60c3b681cb0386 0x10b40c483b30336 0x1d740d584a1084e) (w 0x31c0c081f509b2 0x5fc26d885c82ff 0x1d94148809882ff 0x1dac03385890816)) (q (w 0x13643b1803b0b4a 0x19c4042876a8307 0x67c3b541f58076 0x60c0fa435980ce) (w 0x6bc3ce84d90ec6 0xd620c1c3b3075e 0x7f20fac3af0762 0x31c0fa85850b12)))) (q (q (q (w 0xecc1d781af0f3a 0x17ec2f8835a83eb 0x10443b2861f0b9a 0x102c2a98551173a) (w 0x31c2c285890136 0xecc1d781af0f3a 0xbba0c1c1f50306 0x3720c1c18300ce)) (q (w 0x262a0d7c3610d4e 0xd8406e41838306 0xc740d7876481bb 0x1b2a0d7c6530616) (w 0x34606889b90a0e 0x14545f6831d15a5 0x30cc3078b4104a6 0x6d44638089195a))) (q (q (w 0x161c38483d7158a 0x1a416f41f58532 0x66c2e28a0b0cee 0xcbc1a982e902fe) (w 0xb02034c3b3018e 0x8720bfc8e11296 0x17b42e686770cbe 0x6242aa85c50bf2)) (q (w 0xf5c034812902fe 0x1d7426886410ed6 0xecc0638183035e 0x109c21683b10ab2) (w 0xe32034c35d0372 0x1904197854d0b8a 0x4a20bfc3b3018e 0x31c320803b02f6)))))) (q (q (q (q (q (w 0x5ee3b5817f0766 0x1a43b6808d03e9 0x16443ce874f0746 0xecc06386410252) (w 0x5ec0bf84d90eba 0x23612d81d480d3 0x1382094c2a30cb9 0xec4210842d0a1a)) (q (w 0x31c0348013001e 0x31c19781fc80d3 0x276c1a5417b8766 0x16242a6879d0b8a) (w 0x1dac03384ff0b0a 0xebc0bd859b0076 0xecc0638013001e 0x1d8a007c0690ec6))) (q (q (w 0x5ee00780690352 0x5fe3b4871d0305 0x5dc37f82750ed5 0x31ec07780e70076) (w 0x1db43bb81810312 0xc542e281e30aa2 0x246c4bd830b064e 0x1e743ae817b02fe)) (q (w 0xe8c2c285890b1a 0x13fc00780c70e9e 0x25ea0bbc0690ec6 0x7e438e85911716) (w 0x1dac01d81810372 0x31c27f817700ce 0x9a063c0690ec6 0x1e744ed87690ae6)))) (q (q (q (w 0x102c3b282910132 0xec3b580670b0a 0xebc00780690ec6 0x1da2007c0c703fe) (w 0x1d8c1eb895b0b02 0x137426d876b0eba 0x217400e879d09ae 0xebc2bc400f801e)) (q (w 0x1da41d985dd14ce 0xda2013c64f0662 0xee29f845109c6 0x3a013c0270ed1) (w 0xb2a034c091133e 0x72400740998b76 0x5de1498232818f 0x5ee00e803d1071))) (q (q (w 0x5fe143827f043d 0x43c37480030325 0xc3418c86bb0d6e 0x6ec15d82bd04ca) (w 0xa6416a827905ae 0x2094452881e8007 0x18dc2c141819046 0x41c16f82e50676)) (q (w 0x40e32b81cb0206 0x4b60e4812d05bd 0x60e1f481cd0af9 0x17f20d4c2930405) (w 0x72c03441af81fa 0x6e62dd85d080d3 0x6ee1018b850195 0xb7c17283ef0401))))) (q (q (q (q (w 0xb7c0e1821e839b 0x7e643088f90552 0x31a0fec2870405 0x87646288c30556) (w 0x47608e8113001d 0x326a119c6710c8d 0xd0c337425b8396 0x9fe04a813884cb)) (q (w 0x8060e583310401 0xaf601a803311b5 0x236c4e283150009 0xb2e18a8a088583) (w 0xba625f84550979 0xbbe35382911195 0x2af42a285910095 0x21e04380c08097))) (q (q (w 0x36a060c1cd0195 0x17740c140db868a 0x143c0444183830a 0xd161eb8951039b) (w 0x150a1a5c36707fd 0x27320e3c331038e 0x940074353836a 0x154200dc01b0042)) (q (w 0x3a010c32f0ce2 0x660118019003e 0x7e0cd85cd12a5 0x8e0458091001d) (w 0x3dc2e840258556 0x3f406340f78226 0x194c07b85d10b32 0x3f62ef825c818f)))) (q (q (q (w 0x21921acc52b1281 0x97603384ff04ba 0x208a1adcc291069 0xa1aec82100ce) (w 0x632001c29916ea 0x254101418d89fe 0x1de419786710526 0xe3601d853a86cb)) (q (w 0xe3e006831d09fe 0x13fc2b184ed06c9 0x14ec01d830b10a6 0xee006838f09fe) (w 0x207a1b2c5e906c9 0x1bac3ab40fd81fa 0x238460c82b50326 0xc741be84ff0e72))) (q (q (w 0x7fc09081f90442 0x5ac1b280fd04ba 0x4bc063403b8076 0x102a063c59b0466) (w 0x239c06380fd8b0a 0x19c0c6403b8076 0xda01dc03b1026 0x19c414582c3076a)) (q (w 0xed40104037865e 0x3842b284ad0b8a 0xec27f8021806e 0x13fc20580208077) (w 0xe32010c03b0b0a 0x24a4423847901b2 0x90a010c0210077 0x66c2a88045059a))))))) (q (q (q (q (q (q (w 0x31e19782870b9a 0x1ef440c812103f1 0x161c1ad80c7179e 0x8441a88331072) (w 0x20f425281f2818f 0x166c01b879901c2 0x20d4063832f0ce2 0x32741a640218042)) (q (w 0x31e0d581fa806f 0x1efa010c2ef0041 0x366185867906ce 0x12ba097c4d50041) (w 0x29720b5c2991876 0x102a0c6c2cb04b2 0x64e1318021030a 0x30ea01dc03b1069))) (q (q (w 0xea0ffc5950a66 0x7fc02d41938326 0x2a4c01882990482 0x65c0fe41ff938e) (w 0x7f603380ae832f 0x153c1da86370665 0x9062e2859b0aa2 0x4be0c9812f03f9)) (q (w 0x1b3a0fec4ff0f1d 0xc8c12ec9d3076a 0xb14185825c84c7 0x80c23c817f054a) (w 0x166c33880190136 0x4bc0c980210b0a 0x80c1348c10825f 0x8404d81850ce2)))) (q (q (q (w 0x20d43d081690326 0x1b40dd4021825e 0xc2c120406d8196 0x861778020825f) (w 0x72c09080690181 0x1a6198854501f6 0xb8452f806b0181 0x193c2a28331108a)) (q (w 0x3bc47a406b8396 0xcc420540fb81ce 0x17345d641938042 0x2b7430f89930336) (w 0xa6416a833b15ea 0x2af40e381ab1432 0x193c00c867f0a8a 0x9060c980210bba))) (q (q (w 0x42461d86bd11ed 0x129c4f683bb076e 0x2864226829909ce 0x276c55e84b307a2) (w 0x122441d882f1066 0x286455e425d906e 0x163a145c0210326 0xa2c0b585390ea6)) (q (w 0x20dc27f825d07ea 0x9040c9882f06b6 0x6a0c9c0210ab2 0x177435386970246) (w 0x197c28784f08247 0x171427f86750a6e 0xcc4565860508da 0x8414886a70bba))))) (q (q (q (q (w 0xa9416441938326 0x166c0e3883d043e 0x642a280470ce2 0x57401342418662) (w 0xf140e38be1043e 0x11c338859b1376 0xcc4327867f0a8a 0x111409140278306)) (q (w 0xa4435385dd0662 0x64013824082bb 0x64c01081838c9e 0x9761ba87a08327) (w 0x84145c1cb1579 0x5740c9803a85c3 0xdd40ff415d8042 0x57412e887083ff))) (q (q (w 0x60c0c982e11042 0x6dc1dc415d8042 0xf444fe869a8307 0x180c4a8833b020e) (w 0x1e7a0c9c651195a 0x1994481425d900e 0x1bfa199c31505c3 0x2f6c63286b308ce)) (q (w 0xd966238c8a869b 0x16ca1c6c2671031 0x454189438f916a 0x11ac1ef43138532) (w 0x130401486110922 0x41c2278459097a 0x31140f7402990ea 0xe561b08c988727)))) (q (q (q (w 0x275a1cfccd503dd 0xe8e0c780ef0322 0x1d5412683b90d5d 0x62c15a848f06aa) (w 0x129c470831106fa 0x3bc073800d1372 0x33c18e84ff126a 0x123c1be40e780ce)) (q (w 0x3f407343119876 0x2092073c15d0cfe 0xec21d5c81f178e 0x67c31c849b035e) (w 0x5bc0af807f015a 0x46c1fa85630ef2 0xeb426a881e875b 0x19fc588833b0032))) (q (q (w 0x197c3218674875b 0xeb41d7c5dd0172 0x19fc58884ff0676 0xb41fd848e875b) (w 0x7ac0f78b4f19a6 0xd54228824d0e8a 0x14fc5e088eb0a76 0x2f3457883ad009e)) (q (w 0x33c27f815d0cfe 0x2a6a1aac0e7096a 0xeac027838904ce 0x5741aa85890b1a) (w 0xf0400d435581ce 0x15142cd89e707ca 0x207c32785dd13b6 0xd742c4858d104a)))))) (q (q (q (q (q (w 0xcec2f483ad82ba 0xda073c0e706aa 0x2384307818b04de 0xadc64543558cf2) (w 0x251c13781eb0c2a 0xccc1aa8327006e 0xde27f8c650746 0x9be3368bc71065)) (q (w 0x13a21aac0131031 0x6435384ef0a8e 0xb9e09082e68763 0x1e943cb84150f31) (w 0x33c00c8bdb006e 0x26b433f80e7096a 0x9bc3d2403782ba 0xdc2c285890b1a))) (q (q (w 0x57400c89ad0f2e 0xec410a403781ce 0x39c01b867f06aa 0x99c41c403789fe) (w 0x2ea40f443b380de 0x19f46198073056e 0x23ac21e861302da 0x3bc05f83bd1a1a)) (q (w 0x2f6c62588ef15aa 0x19c2c684ff135a 0xee41d983ac8773 0x1c6c38b87230dce) (w 0x16242c6820b0e2a 0x19fc01b80b500ce 0xde073833b02ba 0x3064619843d04b1)))) (q (q (q (w 0x39e18e829906fa 0x30e2105c3031725 0x7ac016820b0642 0x3062016c6ad036a) (w 0x14fa105c4ff0856 0xdec475853b098e 0xc0c38287550416 0xd0419e82cf000e)) (q (w 0x1e92181c4ff15aa 0x8b40f581ab157a 0xc845e0867d02d2 0x13fc56a802d0606) (w 0xdc19e834101ce 0x108c5a9402d82ba 0x6ac3d285dd0172 0x19fc07880cd05b2))) (q (q (w 0x10f41de87290da6 0x5a4309865f0066 0x2f7c0fe8c190cfa 0x163418183211782) (w 0x13fc073802d0b12 0xd0419e815d0676 0xba41bb437d806e 0x1b4c07880cd05b2)) (q (w 0x10f437c83bd0e52 0x5a430986110066 0x7f460c84070cfa 0xc0c1908bc117be) (w 0x2b5401685890b1a 0xd041be84ff01ce 0xb601b815d067a 0x2934078c05105f1))))) (q (q (q (q (w 0xadc0b542f998ca 0x7bc0f4858d0926 0x30cc66b899505f2 0x293414c833318ca) (w 0x13fc56a82cf000e 0x1bc4255811482d7 0x1d543ad848f0d6e 0x26e445a86130cca)) (q (w 0x19e460c820b0cfa 0xbe627f8ad50f1e 0xc0e27f842f0ac9 0x1d2c475807316f1) (w 0xc0c07281490d5e 0x1d0c3ad8711065a 0x1ba437786f10dd6 0x2ea40f581ef032a))) (q (q (w 0x13fc56a82cf000e 0x12b217cc2f905d6 0xb620c8c191116a 0xbe2150c2a1019a) (w 0xbe627f819102d6 0xfec03e816d0a7d 0x1b9c1de80e506ef 0x1c5438d87230d62)) (q (w 0x7ac0f881b306a2 0x306433e843d045a 0x64416780070f1e 0x6ce102820709fe) (w 0xef420983710a3d 0x1b9c3a38377045b 0xd4438a871b0e46 0x8c40f88cd3113e)))) (q (q (q (w 0x6440d982290656 0xbe4102820709fe 0x19f4019848e8367 0x7c627f81fd1832) (w 0x5340a480bb0985 0x1d6c3888303065a 0x1bbc37886eb0e86 0x163427f81e7032a)) (q (w 0x159424784ac8177 0x123c557414d89fe 0x3c41d482d9094e 0x2ec0f4814d0542) (w 0x2b545d4820d04a2 0x7c4175816b09fe 0xc0a05dc1b30b1a 0x1adc0fb875501d6))) (q (q (w 0xd401781e881e3 0x12b401580a0805f 0x2ec07881ad005e 0x13fc56a81f105d6) (w 0xae0d9858d02d6 0xef4390871306a1 0x19fc60c867d087a 0xbe0ae858d09fe)) (q (w 0x1c6c39187470459 0x334c44f83510e2a 0x13fc33f802f0462 0x81c0ae858d096a) (w 0xcc60c402f840a 0xcc44f403583fa 0xbc01a82310aca 0x19fc25a81b30056)))))))) (q (q (q (q (q (q (w 0x13fc016803702ba 0x143c05c87a48057 0x23ac1b881490a6e 0x2abc32f8ac9074a) (w 0x2ea42478b410cea 0x2b5419d867f03e2 0x19c2c6858909fe 0x57462588ef0066)) (q (w 0xf843098ac8805f 0xef417484bf1a1a 0x1c5c391873104ea 0x8141a887150e32) (w 0x1634019802f040e 0x122462588ef0b12 0xb401580b500ce 0x57416780070cfe))) (q (q (w 0x114099402b806e 0xf042e780bd0346 0xc8c0278796805b 0xd61c38383063a) (w 0x1ea42b440378056 0x12b4308861503ae 0x7bc5bf82b70952 0xe8c199894703d6)) (q (w 0x854022c4ff18ca 0x33c328815d0cfe 0x1bf2050c82f00ce 0x19d42c88abd0b8a) (w 0x187c32f84ff02ba 0x20e42ee80b90506 0x1e92050c0370142 0x5744d68bdb008a)))) (q (q (q (w 0x1161ff8067019e 0x13fc02283b106a9 0x14ac01b86510142 0x1441e58364808b) (w 0x13fc0c886ad036a 0x2841d78a9a8143 0x13fc56a819105a2 0xc8c18e82cf0ca2)) (q (w 0x114015815d0706 0xf440838ab48177 0xd4c57382db0ba6 0x2ea05ec651036a) (w 0x319466b40bb8a56 0xb3c00389430666 0x6a078c4ff15aa 0x187c317866b005a))) (q (q (w 0x36434e869b0bc6 0x6441c86a7121e 0x3c41d7802d8ca2 0xb3c05e84ff0322) (w 0xac02280bb02ba 0x2ee52680f0808b 0x2062022c52b0089 0x1dc53540bd86e6)) (q (w 0x2f61a780bc81b3 0xac01a81338cfe 0x33d40464035808a 0x2843d2808d957a) (w 0xc740b482cf0ca2 0xac0ae83870706 0x2b540c882d10a56 0xac0ae804509fe))))) (q (q (q (q (w 0x1ea42534149806a 0x27c40728613168e 0x2b9c05082d50796 0x28627f86ad036a) (w 0x39604683671071 0xac16786510142 0xd9c57a40a182ba 0x2b540c882d10142)) (q (w 0xac33f84ff0176 0x52401a815d008a 0x2d450f8386806b 0xd6033802b006a) (w 0xd401583210705 0x13fc19388e0808b 0x2dfa050c15d0316 0x16fc0d581eb0452))) (q (q (w 0xe3442c8af51072 0x57433f83550762 0x2d405084ff0ca2 0x4cc01a804500ce) (w 0xa6461940a1808a 0x19e411886748177 0x2d405c802c8267 0x13fc05a852b005b)) (q (w 0x197c16a81b501ca 0x13fc05d81330c26 0x19c02280350056 0xd6050815d059e) (w 0x116133808d0759 0x1be41c863b00dd 0x161400c83ab04de 0x2860ae858d0b12)))) (q (q (q (w 0x16342c4806f1049 0x197c1e7406f82ba 0x12ec28785150172 0x122427f89db07a2) (w 0x5261b9808c81cb 0x5742c684fb01ca 0x39603780a1016a 0x57201bc035006e)) (q (w 0x2d1c12c414d92c6 0x184c30c818b955e 0x6ac0ea82d5048a 0xc841678abd19ea) (w 0x2af40d58a7109fe 0xe1c1c18169029a 0xdc0ae80350056 0x24ac12b88da829b))) (q (q (w 0x1624443894303c2 0xac41c80130323 0xdc0ae80350b12 0x27fc4a14195829a) (w 0x6ce0ca80370056 0x20cc091c5cb0245 0x16142ee8bc705ee 0xb520ebc15d0b1a)) (q (w 0x166c0d586db04be 0x23bc27f83b5157a 0x6540d981d7016a 0xac01b82cf029a) (w 0x11bc47b402b806a 0xdfc475853f16f2 0x1c143a187550416 0x13fc57887030d6e)))))) (q (q (q (q (q (w 0x9ac1388035979a 0xac0ae803784ee 0x7b20a6c067019e 0x2fc3d2894700e6) (w 0xc0c10580ef056e 0x1bfc35b8ae30eaa 0x2bbc6328bdb135a 0x13fc0ae84670056)) (q (w 0x19e455487a480e7 0x1ea40f640bf89fe 0x322c5a384a7056e 0x159c55483f30c2a) (w 0x92c12384ff18ca 0x91c12580bf0f4a 0x19c067802b00e6 0xd52039c15d135a))) (q (q (w 0x1cc3288067021a 0x53433f80bd029a 0x1cc01b80b480e7 0xac0ae8067019e) (w 0x1bc443803680e7 0xac0ae80730b12 0x924073820c80df 0x2b54526833301e2)) (q (w 0xd2039c4ff15de 0x2bbc56a827704d6 0x574015803589fe 0x186414f818a817b) (w 0x2b4c17040bf8c26 0x29e405f82d5041a 0x13fc5778ad5036a 0x39e0098838817f)))) (q (q (q (w 0x19fc03980bd017e 0x2f6037815d0056 0x39c2908a9f0321 0x11fc00d866b0ca2) (w 0xdc41c86a702f2 0xac1348589110e 0x2fe0ae8a550b0a 0xcc2478aaf05a9)) (q (w 0x2d462588ef005e 0x2bbc01b80bf005f 0x16340f2888709fe 0x57403780bd0b12) (w 0x33c01b406f8056 0x6a05fc067017b 0x39e30f866b09ca 0x148429b891d0035))) (q (q (w 0x17340e240f18a1e 0x19ac4c980e70036 0x643cb8c170172 0x13fc2c8843301e2) (w 0xac134806f0bba 0x2fc05a89ad0292 0x1bc033815d0056 0xbdc091881881cf)) (q (w 0x17742c880e704ce 0xac05f80b500de 0xb205fc06702ba 0xbdc07885c512d2) (w 0x9a42c88433011a 0x13fc03785dd0ab2 0x1cc01a80b5059e 0x57401580bf0cfe))))) (q (q (q (q (w 0x148405c402d80ce 0xbdc2e5801b0cd6 0x1ce2ee8433011a 0xb425a80bd0141) (w 0x112050c15d0056 0xb42c2806f0816 0xb407280a102ba 0x250c1248ad2808b)) (q (w 0x2840eb802e8143 0x2b54577803703e2 0x19fc27f8045059e 0xb40f2858d00de) (w 0xea015c15d0056 0xd62016c02b06f2 0xac01688350d4e 0x8fc2d2854e805f))) (q (q (w 0x74c10f88630312 0x18941548a310572 0x2c9c0d582970c66 0x1624014874d13ba) (w 0xc2c009836102ba 0x194c00c802d106a 0x143c4a040298056 0x1a9c00c80dd0052)) (q (w 0x194c439802d106a 0xa6015802f10e2 0x1a9c0098b510325 0x20d40ae867f0b12) (w 0x87a017c02b005a 0xc4c0a181890d8a 0x2f5c0ad861d0c52 0x6c2928ab30f42)))) (q (q (w 0x18342d2855f02e2 0x32b4301833b020e 0x211c43a80190026 0xac01688350d4e) (w 0x218c0ae81b50b12 0xbc43883450e12 0x21cc2c480291042 0x57401688350d4e)) (w 0x298056 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2150190459630211214250160066830376),(2,2150150837085366486082543937691666),(3,1491011),(4,48854727042712331440346837525450629124),(5,8560081975006121230376),(6,67),(7,9798992004),(8,1148555359906676919),(9,1581108),(12,163),(13,14631420108),(14,2040039),(15,127007888613416),(16,1148544363044741160),(17,9799016488),(18,100617327550504),(19,9408879919617584562216),(20,140203169316985),(21,140201960611925),(22,140201960611905),(26,46733606658089),(28,7674638256168252850309),(29,14228652116),(30,2040001),(31,136347965653052),(33,62870636617056572025143429),(35,15503564852),(36,9408839372927153684625),(37,77078024051979853190471688),(39,100609676443681),(42,257515709381282297887949234194),(45,232759024621528839717965176836),(46,807168341448865030987638505513),(47,104465886683271),(49,134151425646644),(51,66527433515093),(52,1108012516356055080),(53,9408879926766961352744),(54,70126183936238790938525736),(57,77077544364585144031805481),(61,9445777915210573406300),(63,126457260597391),(64,117110202761270),(65,490925348289355796),(66,544992185599828009),(67,6493974569610130808872),(68,3800452665382795665449),(69,9195020328),(70,1148544911391768617),(72,9195003944),(73,110510113595432),(74,9731907624),(75,4949452701289053853503239628644425),(76,7859159749997756579892),(77,13490004008),(78,2576128490760557718428331748548652),(87,14362001460),(89,1416262035217472893586792406134290453312667689),(90,140202094542912),(91,76775940166527386445865045),(92,1148555359436914878),(93,30240126902313),(96,74357498019799896817729576),(98,2150163224949346994436955225645109),(99,1044931881579380775),(101,1044926384022028328),(103,876630),(104,3099426836139034591236),(106,200117357862965),(107,127558516842548),(108,2150158272886700121074967832051721),(109,69825901109295),(111,9408879926766961434786),(122,38387490413870733156892716),(123,1108019661033857076),(125,32946364855288285513293830),(126,57730065244213),(128,14295408692),(129,8523219990610918957096),(130,954845044417790005),(136,139649050722388),(138,3837170492802037260324),(142,12282159236),(146,999917328870719671),(147,999917328065290387),(148,117110606323764),(150,968378385771323432),(151,70123748560647611488903220),(152,9408807852128613974068),(153,8188035117),(155,14294777884),(157,5718905027003175641100),(163,2576168107864461350941290377101356),(165,571992890495377437),(167,14362280022),(168,8191250689517230866567),(170,7896075746245157240887),(171,3099219652964123844614),(174,140201960611880),(178,14905446628856175190060),(181,36573179266159419031158825),(185,34088551882759),(186,207992666979528472166406479893),(187,7563885725885284810792),(189,16710942784),(190,136903426236500),(191,102266460979240),(192,69521130735124712574599190),(193,4464575976734726627335),(194,15638011944),(195,1044941227563221032),(198,2804197862319776432148),(203,1044930230432989224),(204,95118829854760),(205,11611185192),(206,6107398176),(207,140202162667718),(208,11074052136),(209,11611185204),(210,7248248883),(211,139654620708917),(212,1044925283235332136),(215,11946467380),(220,9076757451601110794292),(221,70126183859667699789512744),(222,727940178971566247381821734952),(223,2150187976193350061137708989063174),(224,2150158273491089243907087965470759),(225,100617059360808),(227,1108012517094187048),(228,100616522227752),(229,127005875298344),(230,8227711775469734387753),(231,1148544912935420097),(232,140754602909879),(234,819750800901324841),(236,1035927981531652230),(237,314465183056012789434508877868),(241,127006546559159),(249,46733270949908),(250,20937795367648888228774221682519220265),(252,9408663730892552978472),(253,1044931881714614312),(255,32039744331594605110140968),(256,1040432131048800296),(257,1044931881580167208),(260,572014332448677958),(262,38085074315869460088864812),(263,4685968447310448222249),(264,9076667379610174193814),(267,69822545502228),(268,2398355985748178935849),(269,9408911450314413629510),(270,1148518520360828968),(271,102266259734690),(274,69822679785517),(275,4685941398223551012902),(277,9408956470914706243636),(279,32945590051500394952376348),(281,100615246479400),(282,105016045478050),(283,127556503576628),(284,8275485593014081778220100504617026),(285,105558754000960),(288,9076838532340676722728),(297,61026586763311),(300,490934144717930540),(301,127006546518056),(302,900766659550650421),(304,869298093988085922),(305,8560027891123360374813),(306,38387305941911552959938615),(307,15503646772),(310,97926828689894800309157892),(313,67626139557933),(314,14647106643980540108804),(316,3173222820734921252885),(318,38386567995586860485615652),(319,720658413684662312),(320,1148555906574876724),(321,1148548762098712766),(322,106114751766568),(323,11879686184),(324,869291495843684413),(325,140203236188200),(327,106114751537192),(328,12953460776),(329,11879456808),(333,311992928795593608199726792726),(337,12282388532),(338,12550823988),(339,1098976171250950205),(342,172881056492408227286786146725565334741036),(343,33551455035463848864268334),(344,963886874261626930),(345,4021795574921199894572),(346,200118431686700),(350,37936842579973),(351,3394583748519789887508),(352,262469584494457800642984574994),(353,103365100077108),(354,1098981675118133300),(355,572014334193311791),(356,1098976176620339252),(357,3959857172),(358,12886450229),(360,32038821863774984626946052),(366,139652204494901),(367,104465886920854),(371,1108003718585311284),(372,47834259382294),(374,69825901289551),(375,17114341416),(376,67075779764269),(377,117110270623796),(378,314473344080171035315707240492),(379,71939794170722952454520884),(382,109956867620917),(383,35738154770449),(384,1144031967324389429),(386,1148518522240204950),(387,8052379083746471807875246555832326),(391,14905446628856040898589),(392,227806659558818712177550442500),(393,2150192929464553828238399742648326),(395,122106193731489567527501853),(399,292758717542432797),(407,1908776),(408,15638257704),(409,5704736821),(411,572013783632502857),(412,128108608430120),(421,140203236507841),(422,262471096758536963352227266564),(423,106115690905654),(426,100059853537332),(427,869299743725289634),(429,7896161332229927927872),(430,7896161326732369788982),(433,468421095658692678),(436,27808614616386797918715936),(437,2576165633193603882823382542598190),(438,140200551743650),(439,16643981405),(442,391843407708094493),(443,713081270615765593135920676873),(448,2398355985747239239697),(453,8523472967),(455,31435465893736024822325253),(456,69824827506767),(457,2109548876654053458386376405860356),(458,9445881489759424348305),(460,1842030526073380910),(462,7859258839083149664308),(463,468400752277372933),(467,6161680951611394547785),(479,1459212463857246212),(480,134155586871497),(481,314468810276247540334978498632),(483,954873076997595186),(486,463918595274096659),(492,51682348703776),(497,807168341448901064183173947460),(499,51683154108442),(501,4685932398172464201781),(504,1035941177416278150),(507,9408771827179080302737),(511,1148544913472233662),(517,127549053607989),(518,5167620113),(519,69824827531296),(523,572024226576769071),(525,1153061709118496958),(526,15053020595190753755202),(530,3837386691973973663785),(538,32039854998555396451901444),(539,468425493705203782),(541,4021755042524284944400),(544,109959686193205),(545,59379735519302),(547,76775349870719781284741294),(548,468430991934496847),(549,2576140869556192473976843096408108),(551,954863736451006548),(553,314468809981099630206749433909),(555,100061866893366),(556,6107619350),(558,1107986125593690175),(562,77682302390743850795761800),(563,6174498869),(565,8188051533),(570,38387305874357558482206749),(572,1736797),(578,136349576364152),(583,490931946432856068),(585,382845554772074549),(586,314468810350057033527837900866),(588,1148538315932745878),(590,7248191517),(600,2619671861042086060036),(601,1148544912935469256),(603,4685950427965478740034),(610,631424986976031819071848169606),(612,117661971955765),(614,7121235933955757949020),(617,35738087776288),(627,391858251249393671),(629,17614380549985633289339639402496311362),(630,103366374359080),(637,50033618231368),(642,42336096878621),(644,3959857188),(645,67625804152854),(653,8523538479),(657,38387490409355038364647468),(660,292768064330965033),(663,47834058006560),(672,468422195304538120),(676,1012666387158558897180176982034),(683,8560329682331609587799),(685,4685945929314257789010),(687,17114456257),(689,50582434357265),(690,7248453652),(694,544994385696464934),(695,50581897388052),(696,118210453495860),(704,2089209),(717,2007092),(724,297273313561149469),(726,4899184657),(727,4685932398172464144437),(734,14905541226988338339893),(736,1098981675453677620),(737,572024230267854903),(739,1121499673590530100),(740,200118431744044),(744,9076897063189559279668),(749,1648386740299874350),(751,116560447119414),(754,1148554259388268664),(756,17114259508),(763,1107986125392363572),(769,463901001746030614),(772,124805576818740),(781,302088200514816231442559287346),(805,116558232870965),(817,9371990941119120654389),(819,12282011700),(820,9408839381174766108724),(822,9408884439711967797410),(824,11073388584),(825,999912929481638033),(839,9113736524087724113972),(840,139651399680126),(846,1153061708313116862),(855,1751936540138848260),(856,1769950938648330244),(857,1787965337157812228),(859,1751958533056086060),(862,1842008532686258180),(865,25389656068923176257732614),(867,1153061705090981983),(870,3252501),(873,3350805),(877,134156258173124),(879,3318043),(882,628940642424331268322118254734),(883,3318049),(890,3252519),(893,1769972931565568044),(895,1783483730447679532),(896,14499618272979467206722),(897,1819512527466643500),(898,1842030525603495980),(900,468430991934283783),(903,572014332582895624),(911,67074571878445),(914,2150192935207172841350569497231368),(915,3318085),(917,262471700778783466290145493024),(921,3318087),(923,14942340130748496445506),(934,1148524020133838998),(936,21103644591356310488466182758748987421),(944,14942340132398569209922),(955,38386531043546420218265620),(958,292768064196575261),(959,172881555277442533867509609379641036210196),(970,67294743415097290440494274186465083424),(984,46734143660049),(985,572004987136712759),(993,139652271947848),(1003,4362584093),(1004,9408879921819226218658),(1006,571992890495279121),(1015,864791743903596608),(1027,46733606690845),(1033,12885778485),(1038,1117012568181407864),(1048,1116993323036344440),(1054,73753035303672658330419349),(1088,118210453495986),(1098,468396903785209861),(1100,463922444504809545),(1101,8523595838),(1102,51682885672982),(1104,69825297276990),(1106,463922444504735766),(1108,67624126308374),(1109,51682885394454),(1110,34088551882774),(1114,468400752277233669),(1115,4095636594410358423596),(1117,8053751880),(1119,51682885673030),(1120,5369241629),(1121,140200014823574),(1122,140200014921878),(1126,69825297129527),(1136,50581561843748),(1139,8486403093895547002934),(1141,5704884256),(1142,87045352525140980528283657),(1143,5839167556),(1145,1842001935952134150),(1153,8187977788),(1158,2150158271677774301458690530983980),(1161,15905554492),(1162,8187715613),(1165,8523579452),(1168,571992890495352870),(1171,4686022491056672153668),(1173,32989040255012),(1177,5167980576),(1178,50581561843732),(1179,414377898989232148),(1180,69824827506758),(1183,38386789261939053112442908),(1184,140754602934455),(1185,34088551882790),(1186,69825163026505),(1188,9664208929),(1193,129757875970212),(1196,13758963876),(1197,69824827531334),(1198,1143983580289343509),(1200,468414497984684049),(1206,15905841244),(1213,8523710556),(1214,571992890495377446),(1217,46734747541533),(1220,4464607518428148318249),(1225,1148555905367113890),(1226,30240126844950),(1228,116556420513845),(1229,14026506272),(1231,118209782268051),(1234,414377898519330836),(1237,134155922341997),(1238,5704687645),(1241,3136266277794537988117),(1243,105557411733557),(1244,6174695484),(1248,33249297426088228964261943),(1249,4538191810746502094868),(1250,32989040254996),(1251,35737819324436),(1257,50583239688252),(1258,69825297080375),(1261,17114652870),(1262,1148524020133937302),(1263,8523358237),(1264,139646433140789),(1265,14966030368),(1266,6308929568),(1267,1148553160883396798),(1273,314473645610591117377687666760),(1274,9445881505702342918306),(1280,100064081395765),(1281,74355948493288903081893908),(1283,30240126771220),(1286,8523259933),(1296,243207025671061508),(1297,62871780490838325389951121),(1298,1144050652847767612),(1299,631425288912419899384035377314),(1300,1035937873579024412),(1303,314470321470415540720478142508),(1304,3837386689776091471910),(1305,1153027620096721056),(1306,698236568946338024480699547666),(1308,8523726942),(1314,2150158270771006118245676999958572),(1315,106115355779234),(1318,382836208453361669),(1319,50582702825532),(1322,1035937873579024425),(1323,46734412161056),(1324,1035945576267300947),(1332,8523726935),(1333,262470492295739760873408970758),(1337,463918595878494230),(1338,4058752127208035786790),(1343,69821203193877),(1344,50581091942429),(1350,1148544911525945506),(1351,10804756496),(1352,4058752127208774099017),(1354,468430990793498671),(1355,8523726910),(1356,77380661402821425928437922),(1361,136901949841586),(1366,54432000286740),(1367,7248511027),(1372,7416383839136319111304),(1374,17114652838),(1375,69825095532573),(1376,9371513493580740706357),(1378,3837386691973973729321),(1380,391843407506776071),(1383,876604),(1384,59379802447925),(1386,876636),(1393,32038895664264827462058000),(1395,3837386676580274069545),(1400,6174548027),(1407,105015642783906),(1408,69825297129531),(1410,139646433206357),(1411,4058752127207096115207),(1414,69827176292384),(1415,69823350923296),(1426,1035875747950551068),(1427,124807321936022),(1429,32039928803546089866297350),(1430,139654687866952),(1431,1116958684124717109),(1432,571992889958408224),(1440,47832447107091),(1441,116004651442244),(1442,6308495389),(1443,67075914219597),(1444,8187813917),(1445,14942434715137905098818),(1446,14610393321811133169730),(1448,1004420928631717972),(1452,4538394495273078022217),(1459,35737148137504),(1469,69824693149749),(1470,74356280534697629862477956),(1476,119859452272786),(1480,15053020596840021196866),(1483,17114341552),(1484,864738962915721269),(1485,136347495407669),(1489,6752080354657738350665),(1493,136901480038575),(1494,134156258173092),(1495,572013783364051017),(1496,463922444504834121),(1503,6107619360),(1509,69824693149725),(1514,900820540922560584),(1516,215421516141055859897210675204),(1517,5704802357),(1519,67076383842349),(1521,1182081070102560494009047964644375387787558935),(1523,10256777048639016419346),(1530,900766659550568501),(1533,35738289143837),(1534,382838957366747165),(1542,69824827367479),(1545,2150098845719558045365482201071620),(1546,15089819494550180372486),(1553,571992890495352854),(1554,571992890495377430),(1555,35737685082148),(1557,12752183462),(1559,67076383744045),(1561,29140413947945),(1563,14295171158),(1566,391858251249369095),(1573,5839167508),(1574,8486403099393105141824),(1576,81919790997589),(1577,14942322109752514502662),(1580,163426221028544491710826299398),(1583,122105418783585388170838045),(1584,6308765725),(1586,50583239565331),(1593,14610298740171107565634),(1594,51682885427219),(1595,414377898989232157),(1597,571987392802971689),(1599,51133398310982),(1600,118210252169382),(1603,463922444504735795),(1606,8523538494),(1607,5192928265382676990855906528378902),(1610,118780872892249444759183426),(1613,12953510054),(1623,97926828689898649003040838),(1624,9371981927318366920809),(1627,9445881521099197178046),(1628,4685936917166730846270),(1631,954875284611965077),(1637,38387232159441056772317225),(1643,2150098843603716459575852614696964),(1644,8523710524),(1647,4058752127208505663561),(1651,100061262823477),(1655,69827176489039),(1656,4649056922774018572317),(1658,17114652807),(1659,6308470801),(1662,7248240693),(1666,105007723020320),(1667,14905541226988472623148),(1670,67076048461901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x574353808d0d39 0xac01688350bba 0xffa017c0290a56 0x19fc017836116a2) (w 0xa4015802d106a 0x6c3ec80de805f 0x32dc33580190abe 0xb441a86a706ce)) (q (w 0xac01780290bba 0x32ba015c4d10053 0xc8c2d4402d8e4e 0xde1f88124805f) (w 0x11603f815107e1 0x24c0c281a10405 0xbe0b4802e80df 0x71c4c9407f8f3e))) (q (q (w 0x642ee80b90506 0x81c1598cfc8127 0x2f603f88328143 0x2f205fc6d30e51) (w 0x3fc00740dd800e 0x39618e89b681bf 0x39e4bd8c2f0565 0x210443d88070f59)) (q (w 0x436582887a81e3 0x48e0e5835f1901 0x8c20083d1024d 0xd7c096407180e2) (w 0x4b64cf8022824f 0x278209cc1210271 0x11e429f41498056 0x146433080e6829b)))) (q (q (q (w 0x53429880e78a26 0x27940a48a57001a 0xac506887a829b 0x218a0a6c14d0f42) (w 0x27120a6c14d05fa 0x9e40018253037e 0x25f41a180570d16 0x2c0414c8c2304fa)) (q (w 0x15e03488388007 0x186a038c0710271 0x152458383b70946 0xf8a0a8c299182a) (w 0x16f41b583b70e66 0x39e1a4894501ce 0x1b5425682bd0d61 0x340b98be704f2))) (q (q (w 0x80a0aecc650532 0x28bc3d241798336 0x18441db80690d0e 0x26941bd8229061a) (w 0x144c49b84a9095a 0x19640b48bdb0a66 0x252404a813901c2 0x270c345418b82c6)) (q (w 0x2bfc50141918d0a 0x64e00c82210632 0x28bc3d282930401 0x5a45ed84f509fa) (w 0x6445808949012a 0x12a41bd88a08323 0x62c0c98191126e 0x25432c813901c2))))) (q (q (q (q (w 0x25243cf87970236 0x62e0a4816302d2 0xfc202bc65900ad 0x48c1af87870ce6) (w 0x1d4029856900ae 0x121c09283d10802 0x192c55684a91656 0x58c095807101c2)) (q (w 0x14d467385190a1e 0x5340a4818b0a66 0xda029c4b5019e 0x49c3c084870ce6) (w 0x260c08d812306be 0x14c3cf883302ce 0x5340c5850f19ce 0x2284155845c806f))) (q (q (w 0x38402084a9020a 0x48404a81390192 0x1dec14980418cb2 0x87c14284cc80a7) (w 0x220464082a90386 0x11dc236805306be 0x339c0b184790a6e 0x5340a4818b006e)) (q (w 0xa3c02040538032 0x1e7c41981670f02 0x11e429b846d00a6 0x5240b1803719ce) (w 0x57201bc14d0316 0x1e9c1a180030a66 0x12d41bc816901e2 0xe01b814d0056)))) (q (q (q (w 0xc2c19d828f072d 0x59c5fe815d0f1a 0x12d43d6810d01e2 0xab2020c1630056) (w 0x314256848b064a 0x2514076898317fa 0x1c41987991076 0x12d40734053859e)) (q (w 0x2b5429a82cf000e 0x13fc14c815d078e 0x12d40a680370082 0x15c14884cc80af) (w 0x10427f805302c6 0x12d40a680370006 0x1a2001c02b05ba 0x32c441680378caa))) (q (q (w 0x1a462640418056 0xdc3cb40538cb2 0x80a01bc8071452 0xafc0c48881004a) (w 0x28a428080ed0652 0x80202bc2910b0a 0xa4402b81cb025a 0xdc0208a0100a6)) (q (w 0x5c414440038006 0x5743cc80378522 0x2dec23c8a0d1236 0xb7400184b50292) (w 0x36420040038056 0x29ac5a1404187fa 0xf54307898880a7 0x7b202bccef0baa)))))) (q (q (q (q (q (w 0x132a034c077036e 0x14e1e883db00a6 0x1a411182c704f5 0x11dc38583070306) (w 0xd8c0208b4b169a 0x15c287851300a6 0x2dec4f0404198ca 0x78c3d240538056)) (q (w 0x12dc3cc830b0082 0x33c0908a0d1236 0x14c6738659096a 0xc4f0800d08f2) (w 0x1072020c2fd0056 0x144c341868102a2 0x11dc1db89450a6e 0x5cc609405392c2))) (q (q (w 0x15e63d83430432 0x85c2b2843d0139 0x15a034c4ad0952 0x2b8c0b54057819e) (w 0xd1c0348053044a 0x31ec5268c6500ae 0x278456a8945018a 0x3401584b508f2)) (q (w 0xa641e380030082 0x30cc12c40418082 0x1c9c1df892680a7 0x14243ac818f0566) (w 0x19841038cfd01aa 0x153a02bc4f70a06 0x133c23c40698662 0x87c15482e280e3)))) (q (q (q (w 0x1eaa03ac01915fe 0x20d2038c50700e2 0x13fc439407789fe 0xc5419386fe813b) (w 0x122c1db82b2818b 0x36625484ad0cea 0x264a073c019043d 0x6451940ed8032)) (q (w 0x41600c8a9881e3 0x2a32092c019148d 0x6413041278032 0x4e600c8356825b) (w 0x19b20a4c01915fd 0x641b6414d8032 0x57600c823482a3 0x2df20b3c01913e9))) (q (q (w 0x64513416b8032 0x4c600c81308307 0x7e20bfc01902fd 0x64013418b8032) (w 0x13644d688788033 0x6140bc40278f56 0x21e41948c7682f3 0x1c63d5807109a2)) (q (w 0x1c20bec17d1041 0x1904034407189ae 0x1a60c485c50a8a 0x69a0c8c6031055) (w 0x64e41f8291172e 0x143c28b834b112d 0x1a9c4a08190832b 0x145c0ca88971116))))) (q (q (q (q (w 0x64603888830a1e 0xa543d58cf70f15 0x6460c881a7172e 0x28c20cac2950729) (w 0x6440c9419b8b16 0x2e5c5124191907e 0x64e41f836f0522 0x56a01fc03f112d)) (q (w 0x49c17d888b039a 0x2e5c1b380f1024a 0x41c0b8803f0d4e 0x3c6038888310da) (w 0x106c287819b1115 0xd8431981ab0d36 0x1a9c4ee874d0ca6 0x21b4078882b007e))) (q (q (w 0x41c41f80711106 0x2e6c01381930322 0xb9401280c0804f 0x9632b83310396) (w 0x9a01fc0f901bd 0x30643684771182 0x90a06fc0a502ed 0x3c605181991226)) (q (w 0x2074058814301cd 0x5bc339815f02b6 0x41e23e8a2281f3 0xe60a9899b0071) (w 0x17cc2fa80430015 0xc2431681050d42 0xe402480e703b2 0x41c40e866b0172)))) (q (q (q (w 0x37c078815101f2 0x141c04a816f002a 0x27c09d400b8526 0x56056808702b2) (w 0x39c40e80a702ed 0x56c058813f0282 0x2540b7867302be 0x121400a800f1a0a)) (q (w 0xb3428382930016 0x143c060878b02de 0xc6c0b481a706f2 0x2e0138c61004e) (w 0xd0429f8c331219 0x223c42d877d09a6 0x9c14c816910da 0x20ac28885150a0e))) (q (q (w 0x318400580711106 0x17cc101400b804e 0x62c4a08011050e 0x194c1b982e30c66) (w 0xf2402640158232 0x2ec4054887901fe 0x222c00a850f0bca 0x62c0e580910332)) (q (w 0x5608c88c3043a 0x29424084650021 0x2c40b380f901da 0xdcc08c816f02be) (w 0x17d44f34011811e 0x28c0a280c903a2 0x23c0088213051a 0x5bc0ad8653002e))))))) (q (q (q (q (q (q (w 0x2312008c3730232 0x2b4008800f0556 0xbfc3c5816f02be 0x2c00a811906e6) (w 0x21b401381a70636 0x3182005c0711106 0x1eac013800b0a1e 0xc444e9400b89b2)) (q (w 0x13fc2b780ef063a 0x2c59788788023 0x8a005c0711106 0x28343d140158226) (w 0x9e01e8840802f 0x20ca01cc03d1069 0x120400d4043807a 0x12619f82588037))) (q (q (w 0x2c00e84db10e5 0x21e26d800a809b 0x32e2047c00b0072 0x1c40a785170686) (w 0x23c043887b02fa 0x2c2c0800b009a 0xb5c22c8a44809b 0x13602688ba810f)) (q (w 0x134005803d1731 0x9a01ec071029e 0x53c005858112b6 0x5ec1eb804d00e2) (w 0x1c6038814f0016 0x1c400585a30815 0x246c5964071809a 0x13fc18e80710016)))) (q (q (q (w 0x2c01e8581009a 0x2c02087a08017 0xf5c64788a4807b 0x1c60d282ba809b) (w 0x23e446802b10f9 0x221204fc0b51109 0x2c014887b0082 0x208c015882c8147)) (q (w 0x29e0e58556814b 0x29a2024c43f0091 0xac41b40a98b6e 0x48c44240b19082) (w 0x1eb205ac331029a 0x1c205cc7a30056 0x1cda038c3270106 0x141455f8b4b07b2))) (q (q (w 0xc6c18b808382d2 0x3261a182788183 0xd1c284817505ad 0x3240ab40df8532) (w 0x52c4e3892b02e6 0x32618e8343184a 0x29cc4dc843709d5 0x161c03383d7114a)) (q (w 0x13ac64340e78016 0xf5c49a82bb01db 0x3c6005858700ce 0x55c62c80ed11c1) (w 0x2c2c3806707ae 0x3407380f1019a 0x140c52783fc81f3 0xbc449c40ff88e6))))) (q (q (q (q (w 0x15c23341058cc2 0x23b202bc00b0b1a 0x22dc37d85410dc6 0x145c53480570e56) (w 0x19c006851b141a 0x1c0a091c00b0b1a 0x1634033851b00ae 0xbb410487370016)) (q (w 0xf5c005858d066e 0x32bc2218238824b 0xf5c005806704b2 0xdda093c7050e52) (w 0x3fc1fe84010652 0x1b9c09384730a06 0x2c2c6800d0e06 0x6dc518413b87ae))) (q (q (w 0x140c28384eb02ae 0x3416584670a12 0xf5c005858d00ce 0x29d4363819a827f) (w 0x1d64224802c8283 0x10dc63f80d50566 0x1634033846719fa 0x492016c3d70016)) (q (w 0xe0a06ac3d7020a 0x2d62092c26b152a 0x10dc3b386790bb6 0xb409387050826) (w 0x3541eb800b0b1a 0x2c0208862805b 0x2194015886e824f 0x516014887a8057)))) (q (q (q (w 0x14f20a5c5031721 0x30ba0a6c5150892 0x1c40c6414f84e6 0x5b4238844a80e3) (w 0x14ec29b8a3907ce 0x1b84381800d1696 0x12242ad41538d6e 0x30aa0adc06702b3)) (q (w 0xfac411833b0396 0x59e43e800d0b5e 0x44408980230195 0xcc40e5828b004a) (w 0x44e00685ae8047 0x134441181190049 0x5de017879682eb 0x1284011817b801a))) (q (q (w 0x62c0538a008317 0x24a053c1750662 0x12cc00f846302a2 0x7fa00fc64f13b6) (w 0xde440980a70942 0x5d601780b88127 0x2c049818b801a 0xae40ab82ba8127)) (q (w 0x29c2ac8112831b 0x1a447040938126 0x2e42838329093a 0xa3c10140698016) (w 0x1bd40044095812a 0x42c0c640098d9a 0xc402d40a78532 0x16e14c82bb0572)))))) (q (q (q (q (q (w 0x31cc1a8850308cd 0x22b44ca824d00b6 0xc40048717014e 0x3415c82bb159e) (w 0x7a004c3750532 0x24c0348841096a 0x11dc03c8402803f 0x44406382d48063)) (q (w 0xe841cb86a70676 0xa640b883310522 0x24c03480090616 0x136400f85590942) (w 0x210403588188013 0x7e25a80930012 0x12d401181cf1059 0x136400484a1003e))) (q (q (w 0x29405a80b0803f 0x24c0058009003e 0x7e1ba87988013 0xdd444d803700b5) (w 0x128400f80238a2e 0x206201bc0090126 0xdc00485170206 0xdc3cb40698126)) (q (w 0x9400a8200806f 0x28340348291006e 0x13443d140158012 0x243308915002a) (w 0x5612d88228013 0x303441a87b31065 0x9600580290cc6 0x221401bc167106d)))) (q (q (q (w 0x242ac8029004a 0x2102012c3310016 0xa64014887b0022 0x34341e140118016) (w 0x20d441b848909f6 0x3400886610b5e 0x156401283f51026 0x135400140258012)) (q (w 0x2c00480250007 0x2c0148300804b 0x148c45f40698012 0x145c534802313aa) (w 0x1ae3308417044a 0x156401282990562 0x2400180690012 0x3f403340258016))) (q (q (w 0xa443d8841110a 0x2dec41040798016 0x9408188190127 0x2403c85170012) (w 0x15640048079006e 0x208425b881e806f 0x9400681030152 0x1e600480690a2e)) (q (w 0xce404d81cb030d 0x312c4d9889c816b 0x2084063c95b0a2e 0x940048079016a) (w 0xdc00a8069006e 0x2c0048003004a 0x204c0ff801e8013 0xdd43d240158942))))) (q (q (q (q (w 0x1a9c1cd401f8012 0x1b0a012c1710616 0x161c38480a7079a 0xd9c01240378016) (w 0x128400f80370f5a 0x541ba879f06ea 0x20dc005818b002b 0x5c40aa401f802a)) (q (w 0x7fa00ac015003e 0x7e0048839110e 0x2f8a00ac4d90029 0x19e444c8a730c1e) (w 0x39428380ff1372 0xf5c41d800d0f32 0x313441980091072 0x5600a800b0012))) (q (q (w 0x24006802f0f49 0x9b405f80f2804b 0x6066800100a2 0x3e40c680ed029d) (w 0x39c07f80f10002 0x1e7c01bc00d07ae 0x34017831d0942 0x3401788131452)) (q (w 0x54012800b0012 0xcbc04a401589b2 0x128417781110d22 0x62c00ac4d9002a) (w 0x1a600a88370016 0x540348379013d 0x20cc11282f4802b 0x2c53488391032)))) (q (q (q (w 0x239c01b881e80d3 0x1a4606831d004a 0x128400489151026 0xde00a86610016) (w 0x6f437983370e01 0x28e41eb85d50412 0x209441388e7103e 0x3400585170046)) (q (w 0x5425080798012 0x1b7c51a4037806e 0x16f467780f503b6 0x89463a805b13aa) (w 0x1a24534800d003e 0xda00fc5170cc2 0x9441c403789b2 0x2e8c05e40258012))) (q (q (w 0x54012800d0016 0x1e1a012c4d9006e 0x72467b803f04fe 0x46464d81710f4a) (w 0x1e0204ac5170012 0x72467b803f04fe 0x46464d81710f3e 0x145c00580951746)) (q (w 0xdc00a802509b2 0x9400b8014804b 0x5e05b887a802b 0x5c0348c0d0125) (w 0x2400a865b0042 0x156c03540258016 0x1e4244806711ce 0x94004800b0a2e)))))))) (q (q (q (q (q (q (q (w 0x54010865b002e 0x4b2012c00b0012 0x124c148830b02f2 0x8443d882d0022) (w 0xfd40058009002a 0x20e2008c0250136 0xde00688250b5e 0xdc0ad801f1041)) (q (w 0x145c48a881308d6 0x198400580150012 0x3ec4bd401f8022 0x27462584e7094e) (w 0x24412887314b2 0x4401283f5002a 0x2c0ad8022804b 0x5641ae40238a2e))) (q (q (w 0x145c01280231042 0x4400f80150016 0x1eb419482be8023 0xa44101818912ba) (w 0x1614086840b1082 0x21ec00b80670136 0x2400a80210cb6 0x31c43940178016)) (q (w 0x20d40ac835a803f 0xea010c5170016 0x7c010831d1206 0x4416780150012) (w 0x7a010c0170cc2 0x4416780150012 0x2ae43c14009802e 0x2d1467b80ab02c6)))) (q (q (q (w 0x2c9c3d0861d0782 0x5e422781390422 0x6140c381c300de 0xa4400a88630136) (w 0x2c0088ba30a2e 0x56c0108009002e 0x2400b800b0a2e 0x2400a84c88013)) (q (w 0x460c580b08013 0x2c00484d10005 0x5a418f80c08007 0x20d401e8003001a) (w 0x28c0678041024e 0x2c25a84d109aa 0x135412e88628013 0xc004858d09a2))) (q (q (w 0x135441940158016 0x2c004858d002a 0x1044cc40098006 0x134405186610016) (w 0x218a00ac4b509aa 0x163426a84d117ea 0x5e0058003002a 0x207c481830b03c5)) (q (w 0x19842688863002e 0x542c68a550056 0xc25a800909aa 0x32441b40098016) (w 0x30343cc40158012 0x2a00aca0d002a 0x10f420140118022 0x12fc568843900ba))))) (q (q (q (q (w 0x52c04381dd03be 0x1454301899501a2 0x55c0c787050e66 0xd0419e816500b6) (w 0xc744e38c27005e 0x2b2405d800d0a52 0x20e200bc0030532 0x17140c481f512a6)) (q (w 0x1e6424e83130476 0x540088ac9002e 0x204c250800d0532 0x52a008c00b0006) (w 0x24e41c8805911e6 0x14c30c829d1156 0x246c66c846b067e 0x146c3308c8d0a2e))) (q (q (w 0x5618e8003001a 0x3400881771031 0xad421c84028023 0x1c3c0a5897b0b92) (w 0x24cc3ca4017801a 0x1d5400b807d02da 0x1c0c35b87050dce 0x2834001800d00ae)) (q (w 0x7e06f82ca802f 0xc63d80bb002d 0x21fc25084d910ca 0x5cc0c640178012) (w 0x27a010c299115a 0x5e1bc8009002e 0x1164260838b08a5 0xb04359889505a6)))) (q (q (q (w 0x2a400f8c750dfe 0x31ec5068c8d0a2e 0xa6456480bb001a 0x10341c9401f8006) (w 0x1d6c4a185c90492 0x119c00286bd19ae 0x127418980e301d2 0x3409b8a070a0e)) (q (w 0xa6400b8ac90176 0xc457140058006 0x9d416082bd116a 0xc54062829b0212) (w 0xc05d8299001a 0x119c28180a08047 0x16c22c820d0a2a 0x3401180a70042))) (q (q (w 0x8600f80030176 0x24cc2978bbf0839 0x1b840f7807d02da 0x63c35e86af0492) (w 0x6b408a8b411286 0xa64564800d0042 0x12e429b40218006 0x26542e4843901fe)) (q (w 0x119c35e8cd70eb6 0xca424e80e301d2 0x140108a070a0e 0xa6456480bb001a) (w 0x12841bc80170006 0x2a440e78886800b 0x16e444984d910d2 0x5c00f80050b6e)))))) (q (q (q (q (q (w 0x1600884a10012 0x89c61784f70381 0x3406a8123020a 0x5e28d86610006) (w 0xde428b846b0102 0x1441188270022 0x4ea010c6610012 0x93c09f86191866)) (q (w 0x337c0c088990336 0x208c41383790006 0x240e788250102 0x4426c8021105a) (w 0x185c6194023800a 0x4fc2e9813b1522 0x504026869d0362 0x2094011850f069e))) (q (q (w 0xc04084d9039e 0x1a9c411882706f2 0x140088021105a 0xd8c3bb40058012) (w 0x4f43928153056e 0x1b7c4ca805100b2 0x31943818cd7069a 0xccc5268c7b1236)) (q (w 0x221406489ad09fe 0xa4006887f10e2 0x24002835d0176 0x21ea008c00b0006) (w 0xa40088067003e 0x2c004800506ba 0x4600487a2800b 0x4400fc00d005d)))) (q (q (q (w 0x44506809e8043 0x1dba008c0210012 0x86001831d05fe 0x9c445a80011441) (w 0x49407f802d00e2 0x1416783d701ce 0x44006831d00ce 0x12ca000c00b0006)) (q (w 0x1e9408c837307ee 0x13643cf8001151e 0x1eb4010831d05fe 0x141678009002a) (w 0xc00883791026 0x145c23580168003 0x4400282cf0cc2 0x10040258b24802b))) (q (q (w 0x258423b807d076a 0x543d680110006 0x1a9c1ca40178f4e 0x1400a82950f5a) (w 0x5c3b787a70f32 0x600081370c82 0x112421d4015803e 0x143c67b85370f0e)) (q (w 0xd840ca869b0836 0x197c11d86530d4e 0x283448a814f0f86 0x19c0028507093a) (w 0x5400580110002 0xf5c212813a802f 0x5c4a98839003f 0x1714233814f1026))))) (q (q (q (q (w 0x62448a860f093a 0xc00085071502 0x4ea010c0150022 0xd843c381410362) (w 0x1e343208bad0d4e 0x28340108015000a 0xca456780170b5a 0x12742e28467029e)) (q (w 0xc2838a810312 0x42011c0110002 0x223200fc003003e 0x1a9c0ca402592a6) (w 0x840028023004a 0x62424e85c5141a 0x2454307801f1502 0x2b3c283814f08ce))) (q (q (w 0x5c00a80010652 0x1601482dc8003 0x2c00880670002 0x13642c684408003) (w 0x5600080030016 0x1f0c0e7807f0475 0x3426c8a55002a 0x42c684a10012)) (q (w 0x14004c0030016 0x25ec56040058016 0x23bc0a780ef091e 0x1424484ff1896) (w 0xc000858d0022 0x600580090052 0x6e2001c30f0ea1 0xe7c35840058242)))) (q (q (q (w 0x43c05986d504e2 0xb6c1ed829f01a6 0x6d466585d71242 0x1634006820f0baa) (w 0xe9c16f40098686 0x199c4188bfb0676 0x145c133888b0b16 0x4057400b8002)) (q (w 0xcbc06b83348023 0xb0c16482a50002 0x19c42cd81010c12 0x5600080130002) (w 0x19842688b490f45 0x5c2688836802f 0x13dc04b82ae802f 0x11ac49f801f89e6))) (q (q (w 0x323451c80890692 0x8ec41d858d08ea 0x166c28b8c0d107e 0x198416780070942) (w 0x5400b80010202 0x37200bc0010026 0x1c0ba4021859e 0x400980b1059e)) (q (w 0x136400980208047 0xe6407f40218002 0x176c3af87670e02 0x14542888ae70682) (w 0x2241eb856d14ea 0x16341678007036a 0x19d41cc814a804b 0x91430385c50cee))))))) (q (q (q (q (q (q (w 0x13140ea865f0306 0x193c2ee844d08c2 0x276c55e8cf5011a 0x164402380070966) (w 0x1e943d687a70002 0xb3c003802f004a 0x9601184b509b2 0x3fc33a8cf1045d)) (q (w 0x176c3af87010a06 0x2b9c5628a950c1e 0xf5c53a85150a22 0xb3c00381b50112) (w 0x262015c0010b1a 0x19d4185839d0a96 0x60c30385c50cee 0x131410d86690cbe))) (q (q (w 0x17741e8846308c2 0x276c67a808d0c9e 0x20e402385910966 0x9441d88410056) (w 0x13640098101059e 0x840008023096a 0x14fa010c017002a 0x27042ed875f192a)) (q (w 0x2efc2c582cf000e 0x2fec1a0802387ae 0x5a42838c610a2a 0x20fc44787ab0646) (w 0x1312012c0010026 0x33d4046864f0502 0xb3c012888b13b6 0x225c43680130202)))) (q (q (q (w 0x30dc00084d9096a 0x5e00b80150042 0x2cc458781471199 0x10e415940218cc2) (w 0xae2688010804b 0x432c81010009 0x5c0bd8354800b 0x1d841b4402d8002)) (q (w 0x6741c287c31a0e 0xc141858b67029a 0x219c52a81a3009e 0x199c5ea812910d2) (w 0x4c26c82f30476 0x415182670942 0x7a018c015001a 0x145c5d1891b08d6))) (q (q (w 0x16343308a690a36 0x4094830b0202 0x44408c8304803f 0x166c17981a3003e) (w 0xc400082a30942 0xac0168015001a 0x32c0ae805e802b 0x1eaa00fc1c903f6)) (q (w 0x8cc26c886d0016 0x220c094830b112e 0x20fc080822b000a 0x5400b882b0026) (w 0x25ea002c4db0002 0x278c265400b825e 0xa94164883d0c6a 0x1b4149817f1292))))) (q (q (q (q (w 0x166c045811f0406 0x19c4347824108f2 0x400284d5065e 0x3c04881ba802b) (w 0x21ec13187ac802f 0x90400a80168057 0x166c03184d50d1e 0x41978671000a)) (q (w 0x277c3d540158022 0x218c0048872805b 0x2ca004c87b10ea 0x83c06d8bdf19de) (w 0x2e45788ad50cc2 0xc6002800909fe 0x12543bf84b105a1 0x25ec4a2838f0642))) (q (q (w 0x219c1328343119a 0xd456a8031011e 0xbc52a800909fe 0x25b2004c001000a) (w 0x174c01082f70a66 0xd0c46685c30e3e 0x42ac80050cc2 0x1c01780090172)) (q (w 0x8624680548013 0xc60b4808318bd 0x141455f8b310005 0x22001c1690106) (w 0x2600284d50052 0x1e5c2ef89450005 0x2441380a5103e 0xe003800509aa)))) (q (q (q (w 0x18e424d81af001d 0x1140af819f015a 0x14ac08d816f07ee 0x1e2c3d587d70676) (w 0xb444b80730ac6 0x21e426a886d09fe 0x400280150006 0x13fc03d8a968007)) (q (w 0xd0c2d284830d56 0x221441187dd0f0a 0x21c41bc80150052 0x260018883000a) (w 0x2443280310f45 0x208c43f8029110a 0x1c00280031106 0x2c4814003802a))) (q (q (w 0x1984002883500ee 0x6a43bd40098002 0x1e6400b85ad0116 0x166c00980631066) (w 0xcbc338868f0482 0x2e26a8001000a 0x5600080130161 0x82005c00b0021)) (q (w 0xedc2398b4714fe 0x144c06c82b311d6 0x12dc4a2897b0266 0x20cc41d80770b1a) (w 0x40028661106a 0x2c26a80010026 0xc0088007002a 0x56009883e8017)))))) (q (q (q (q (q (w 0xe00080030016 0xac28b8c0d08ad 0xa4338832f08f2 0x2e0008003000a) (w 0x19842c684fb13e5 0x20841ae85df0912 0x8625a8005181a 0x22a41748c5302c9)) (q (w 0x2f642858321187a 0xcc33a867d155e 0x223436d8c4b0b8a 0x129c2c68589076a) (w 0x13fc2448067005e 0x8443d882d1126 0xa4003859b0016 0x1e0008003000a))) (q (q (w 0x58416281431711 0x5440bf80650cd2 0x80c06585e5022e 0x26c4ac8017032e) (w 0x166c031832f0032 0x225c26f80010ce2 0x12d4002882b181a 0x10d2005c0070006)) (q (w 0x122462584a701d6 0x2efc27f853f09fe 0x1eac630851502d2 0x1443c888f07ea) (w 0x143d888788033 0x1454011402190da 0x41a011c4ff1762 0x33d40ea8255083e)))) (q (q (q (w 0x40238abd0966 0xac011888a8057 0x1eac0b487d70682 0x21b4010878b02de) (w 0x303444b800b0032 0x1443c888f1056 0x1e0038003096a 0xd6c2c286710011)) (q (w 0x4c0148841096a 0x26aa004c001000a 0x129c4bd8839076a 0xd6c2cd80090b12) (w 0x13fc24480291082 0x1425a8013106a 0x5400380030002 0x92001c001000e))) (q (q (w 0x2c3429d853f0a26 0x2bc606887a800f 0xe40be84d70b02 0xa004c001000a) (w 0x3034021400b89ba 0x4d416440158f66 0x5fc03282a50dca 0x45c28782030196)) (q (w 0x1eb400b8c610116 0x4c2cd867100c6 0xc00e85810b46 0xd0401140178002) (w 0x5c3d681690fae 0x9c449888d10de 0x740048581002a 0xc26b80af0016))))) (q (q (q (q (w 0x2ebc41640158002 0x2400a8825103e 0x7426b80af0b02 0xe00080030016) (w 0xa8a004c0010b35 0x40d1400b8002 0x5e00085c0802b 0x174200cc0010b8d)) (q (w 0x42f4401d8002 0x8e00085f68043 0x99a012c0010ccd 0x42b840278002) (w 0xae00082368053 0x4a016c0010ce1 0x402740138002 0xc60008130805f))) (q (q (w 0x13b2019c00100c5 0x407b40358002 0x600082e6806f 0x20d201ccbcb0f55) (w 0x21e201dc0050026 0xcbc00f403d828a 0x94019800e803f 0x7c001802d0012)) (q (w 0x7e0018035005a 0x2400082a71a09 0xc32c802f0016 0xce19d8000805b) (w 0x198427f800712f5 0xc017802d16ce 0x2e2003c00d003e 0x419d83850646)))) (q (q (q (w 0x12d40038659005e 0xe401640078006 0x11f400d400d800e 0xe043c5401b8186) (w 0xc8c0ae823d0036 0x19403087ab002e 0x230c00780150932 0x401b803102d6)) (q (w 0x2c00480251062 0xc32c802f003e 0xcc003800d112e 0x626b80030cb2) (w 0x9c4468085112d 0x1401e801f0006 0x60008010800f 0x246c13582710091))) (q (q (w 0xa9c1c48cd9070a 0x2c0028009007a 0x36001802f003e 0x3e001802f081d) (w 0x340078021000d 0x111a000c0010006 0xac00c8cbf02ba 0x2eac0a4801d002a)) (q (w 0x13740128aa3023a 0x9c00580050012 0x168c00185810c9a 0x1e01d80018002) (w 0x20e441f858906b5 0x9c00284b50026 0x2e000801f0006 0x5c3cc830b03e5))))))))) (q (q (w 0x1d400e801501c2 0x1964014812b0046 0x24003800b0022 0x135c003c0010006) (w 0x72005c001106e 0x2401287ef18a2 0x1dc00180070c9a 0x400288350016)) (w 0x26 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u112 := (R u48 Z2435 48)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4034,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u92 92),(R (R Z1843 u44 44) u164 164),(R u120 Z2903 120)⟩,⟨⟨(R Z163 u12 12),Z4128,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1216,(R u120 Z2053 120),Z3227⟩,⟨(R u76 Z501 76),(R u85 Z1487 85),(R u48 Z2342 48),Z3522⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1627 u28 28) u160 160),Z2645,Z3906⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4054,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,(R u101 Z1890 101),(R u121 Z2932 121)⟩,⟨(R Z270 u5 5),(R u57 Z1251 57),Z2117,Z3263⟩,⟨(R u76 Z548 76),(R u62 Z1515 62),Z2420,Z3632⟩,⟨(R u114 Z925 114),(R Z1658 u92 92),Z2683,(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4078,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1112 85),(R u37 Z1915 37),(R u121 (R u114 Z2980 114) 121)⟩,⟨Z400,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3351⟩,⟨(R u79 Z657 79),Z1558,Z2488,Z3689⟩,⟨Z962,(R u114 Z1750 114),(R u101 (R u85 Z2745 85) 101),Z3990⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4102,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1169 85),(R u101 Z1985 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z459,(R Z1389 u92 92),Z2276,Z3469⟩,⟨(R u79 Z776 79),Z1586,Z2610,Z3821⟩,⟨Z993,Z1788,(R u120 Z2839 120),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4038,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1049 21),(R u108 Z1852 108),(R u120 Z2909 120)⟩,⟨⟨Z174,Z4149,Z174,Z174⟩,Z1222,(R u57 Z2067 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z528,Z1496,(R u62 Z2346 62),Z3546⟩,⟨Z883,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2656,Z3913⟩⟩,⟨⟨⟨Z35,Z4060,Z35,Z35⟩,(R u21 Z1081 21),(R u101 Z1895 101),(R u121 Z2936 121)⟩,⟨Z292,(R u121 Z1274 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3308 120)⟩,⟨(R u79 Z555 79),(R u62 Z1519 62),(R u79 Z2426 79),Z3641⟩,⟨Z930,(R u37 (R u1 Z1677 1) 37),(R u114 Z2687 114),(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4082,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),(R u101 Z1938 101),(R u121 Z3027 121)⟩,⟨Z405,(R Z1338 u92 92),Z2214,Z3372⟩,⟨Z683,Z1571,(R u114 Z2583 114),Z3756⟩,⟨Z970,Z1756,(R (R Z2776 u50 50) u56 56),Z3994⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4108,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u101 Z1999 101),(R u57 Z3118 57)⟩,⟨Z476,Z1393,(R Z2299 u173 173),Z3488⟩,⟨(R u48 Z793 48),(R u79 Z1591 79),(R (R Z2618 u59 59) u179 179),Z3854⟩,⟨(R (R Z1010 u28 28) u148 148),Z1801,Z2850,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4044,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1061 85),Z1867,(R u57 Z2924 57)⟩,⟨⟨(R u76 Z181 76),Z4157,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u120 Z1226 120),(R u57 Z2080 57),Z3242⟩,⟨(R u79 (R u76 Z539 76) 79),(R u62 Z1504 62),(R u48 Z2383 48),Z3601⟩,⟨Z900,Z1646,(R u120 (R u114 Z2674 114) 120),(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4066,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121)⟩,⟨(R u79 Z334 79),Z1288,(R u108 Z2158 108),Z3319⟩,⟨(R u108 (R u76 Z598 76) 108),Z1537,(R u48 Z2437 48),Z3647⟩,⟨Z943,(R u101 (R u65 Z1703 65) 101),(R u120 Z2692 120),Z3982⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4090,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1143 21),(R u37 Z1960 37),(R u121 Z3037 121)⟩,⟨(R u1 Z415 1),Z1353,(R u108 (R u76 Z2253 76) 108),Z3418⟩,⟨(R u79 Z757 79),(R Z1577 u15 15),(R u114 Z2590 114),Z3774⟩,⟨Z980,Z1765,(R u114 Z2798 114),Z3998⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,Z1193,(R u48 Z2020 48),(R Z3155 u126 126)⟩,⟨(R Z480 u12 12),(R u21 Z1458 21),Z2325,Z3496⟩,⟨(R u79 (R u76 Z809 76) 79),Z1597,Z2630,Z3898⟩,⟨(R (R Z1015 u28 28) u148 148),Z1814,(R u120 Z2888 120),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4050,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1068 85),(R u37 Z1878 37),(R u57 Z2928 57)⟩,⟨Z186,(R u57 Z1239 57),(R u121 Z2102 121),Z3259⟩,⟨(R u79 (R u76 Z544 76) 79),Z1511,(R u48 Z2390 48),Z3610⟩,⟨Z921,(R Z1654 u92 92),(R u120 Z2678 120),(R Z3946 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4072,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),(R u37 Z1908 37),(R u121 Z2944 121)⟩,⟨Z369,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2188,Z3325⟩,⟨(R (R u76 Z612 76) u92 92),(R (R Z1552 u78 78) u126 126),(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3663⟩,⟨Z954,Z1725,(R u37 (R u21 Z2719 21) 37),Z3986⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1159 85),(R u37 Z1971 37),(R u121 Z3041 121)⟩,⟨(R u65 Z447 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u108 (R u76 Z2264 76) 108),Z3427⟩,⟨(R u79 Z772 79),(R u79 Z1582 79),Z2594,Z3816⟩,⟨Z988,Z1774,(R Z2829 u56 56),Z4006⟩⟩,⟨⟨⟨Z154,Z4121,Z154,Z154⟩,(R Z1205 u56 56),(R Z2034 u56 56),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u76 Z489 76),(R u85 Z1478 85),(R u48 Z2333 48),Z3506⟩,⟨(R u21 (R u1 Z836 1) 21),Z1606,Z2641,Z3902⟩,⟨(R Z1036 u92 92),Z1822,(R u120 Z2896 120),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4035,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1041 u92 92),(R (R Z1844 u44 44) u164 164),(R u120 Z2906 120)⟩,⟨⟨(R Z165 u12 12),Z4130,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u120 Z1217 120),(R u120 Z2056 120),Z3231⟩,⟨Z505,(R u85 Z1488 85),(R u62 (R u48 Z2343 48) 62),Z3524⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2646,Z3907⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1077 21),(R u101 Z1891 101),(R u121 Z2933 121)⟩,⟨Z285,(R u121 Z1265 121),Z2126,(R u120 Z3295 120)⟩,⟨(R u79 Z550 79),(R u62 Z1516 62),(R u79 Z2421 79),Z3633⟩,⟨(R u114 Z927 114),Z1659,(R u120 (R u114 Z2684 114) 120),(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4079,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1128,(R u101 Z1932 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨Z402,(R Z1335 u92 92),(R u108 Z2201 108),Z3352⟩,⟨(R u79 Z660 79),Z1560,(R Z2511 u50 50),Z3694⟩,⟨Z967,(R u114 Z1752 114),(R u101 (R u85 Z2746 85) 101),Z3991⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4103,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),(R u101 Z1995 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z465,(R Z1390 u92 92),(R u37 Z2278 37),Z3470⟩,⟨Z777,(R u79 Z1587 79),Z2613,Z3822⟩,⟨Z995,Z1791,(R u120 Z2840 120),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4039,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1050 21),(R u108 Z1853 108),(R u120 Z2910 120)⟩,⟨⟨(R u76 Z175 76),Z4151,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u120 Z1223 120),(R u57 Z2070 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z532,Z1500,(R u62 Z2348 62),Z3550⟩,⟨Z894,Z1634,Z2657,Z3915⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4062,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1082 21),(R u101 Z1896 101),(R u121 Z2937 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R u121 Z1277 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3313 u112 112) u126 126)⟩,⟨(R u79 Z557 79),(R u62 Z1520 62),(R u79 Z2427 79),Z3642⟩,⟨Z936,(R u37 (R u1 Z1678 1) 37),(R u114 Z2688 114),(R Z3958 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),(R u101 Z1941 101),(R u121 Z3028 121)⟩,⟨Z406,Z1339,Z2222,Z3412⟩,⟨Z684,(R Z1574 u15 15),(R u114 Z2586 114),Z3757⟩,⟨Z971,(R u114 Z1757 114),(R u120 (R u114 Z2791 114) 120),Z3995⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4109,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1187,(R u101 Z2000 101),(R u121 Z3143 121)⟩,⟨Z477,(R u21 Z1449 21),(R u101 Z2317 101),Z3491⟩,⟨(R u48 Z797 48),Z1592,(R (R Z2619 u59 59) u179 179),Z3866⟩,⟨(R (R Z1011 u28 28) u148 148),Z1808,Z2858,Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4045,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1062 85),(R u37 Z1873 37),(R u57 Z2925 57)⟩,⟨⟨Z183,Z4160,Z183,Z183⟩,(R u120 Z1227 120),(R u121 Z2093 121),Z3251⟩,⟨(R u76 Z541 76),Z1506,(R u48 Z2385 48),Z3606⟩,⟨(R Z906 u50 50),Z1647,(R u114 Z2675 114),(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4067,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1103 85),Z1905,(R u121 Z2941 121)⟩,⟨(R u79 Z335 79),Z1294,Z2168,Z3321⟩,⟨(R u108 (R u76 Z600 76) 108),(R (R Z1549 u78 78) u126 126),(R u48 Z2439 48),Z3649⟩,⟨Z944,(R u101 (R u65 Z1704 65) 101),Z2700,Z3983⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4091,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1144 21),(R u37 Z1961 37),(R u121 Z3038 121)⟩,⟨(R u1 Z420 1),Z1358,(R u108 Z2257 108),Z3420⟩,⟨(R u79 Z761 79),(R Z1578 u15 15),(R u114 Z2591 114),Z3800⟩,⟨Z982,Z1770,Z2806,Z4003⟩⟩,⟨⟨⟨Z147,Z4117,Z147,Z147⟩,Z1194,(R u48 Z2022 48),(R u62 Z3178 62)⟩,⟨(R Z481 u12 12),(R u21 Z1461 21),Z2329,Z3500⟩,⟨(R u79 Z811 79),(R u79 Z1598 79),Z2636,Z3899⟩,⟨Z1016,Z1817,(R u120 Z2890 120),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4051,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1069 85),(R u37 Z1879 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 Z187 76),(R u57 Z1242 57),(R u121 Z2106 121),Z3260⟩,⟨(R u79 (R u76 Z545 76) 79),Z1512,Z2394,Z3611⟩,⟨(R u114 Z922 114),(R Z1655 u92 92),(R u120 Z2679 120),(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4073,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),(R u37 Z1910 37),(R u121 Z2945 121)⟩,⟨(R Z374 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3326⟩,⟨Z618,Z1553,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3665⟩,⟨Z956,Z1727,(R u37 (R u21 Z2720 21) 37),Z3987⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4097,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),(R u37 Z1972 37),Z3052⟩,⟨(R u65 Z449 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u108 (R u76 Z2265 76) 108),Z3428⟩,⟨(R u79 Z773 79),Z1583,Z2600,Z3817⟩,⟨Z989,Z1775,(R Z2830 u56 56),Z4007⟩⟩,⟨⟨⟨Z157,Z4123,Z157,Z157⟩,(R Z1206 u56 56),(R u120 Z2043 120),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z495,(R u85 Z1481 85),(R u62 Z2335 62),Z3517⟩,⟨(R u21 (R u1 Z842 1) 21),Z1609,Z2642,Z3903⟩,⟨(R Z1037 u92 92),Z1831,(R u120 Z2899 120),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4036,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1044 21),Z1845,(R u120 Z2907 120)⟩,⟨⟨(R u76 Z172 76),Z4132,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1219,(R Z2059 u112 112),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z510 u78 78),(R u85 Z1490 85),(R u48 Z2344 48),Z3525⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2647,Z3908⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1078 21),(R u101 Z1892 101),(R u121 Z2934 121)⟩,⟨Z286,(R u121 Z1268 121),Z2135,Z3297⟩,⟨(R u79 Z551 79),Z1517,(R u79 Z2424 79),Z3635⟩,⟨(R u114 Z928 114),(R u37 (R u1 Z1666 1) 37),(R u120 (R u114 Z2685 114) 120),(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R u101 Z1934 101),(R u121 Z2982 121)⟩,⟨Z403,(R Z1336 u92 92),(R u108 Z2204 108),Z3357⟩,⟨(R (R Z669 u69 69) u78 78),Z1562,(R u121 (R u114 Z2516 114) 121),Z3752⟩,⟨Z968,(R u114 Z1754 114),Z2753,Z3992⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4104,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1171 85),(R u101 Z1996 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z466,(R Z1391 u92 92),(R u37 Z2287 37),Z3471⟩,⟨Z791,Z1588,(R (R Z2615 u59 59) u179 179),Z3823⟩,⟨Z996,Z1797,(R u120 Z2841 120),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4040,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1854,(R u120 Z2911 120)⟩,⟨⟨(R u76 Z176 76),Z4153,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u120 Z1224 120),(R u57 Z2074 57),Z3239⟩,⟨(R (R Z533 u12 12) u15 15),Z1501,(R (R (R Z2379 u78 78) u112 112) u126 126),Z3598⟩,⟨Z895,Z1636,Z2667,Z3917⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4064,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1083 21),(R u101 Z1898 101),(R u121 Z2938 121)⟩,⟨(R u79 Z331 79),(R u121 Z1280 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3317⟩,⟨Z558,Z1521,(R u79 Z2428 79),Z3644⟩,⟨Z941,(R u101 (R u65 Z1692 65) 101),(R u114 Z2689 114),(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z87,Z4084,Z87,Z87⟩,(R u21 Z1140 21),Z1958,(R u121 Z3029 121)⟩,⟨(R u1 Z408 1),(R Z1340 u92 92),(R u108 Z2251 108),Z3415⟩,⟨Z688,Z1575,(R u114 Z2588 114),Z3769⟩,⟨Z972,(R u114 Z1758 114),(R u120 (R u114 Z2792 114) 120),Z3996⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4111,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1188,Z2011,(R u121 Z3144 121)⟩,⟨Z478,(R u21 Z1452 21),(R u101 Z2320 101),Z3493⟩,⟨(R (R Z798 u12 12) u15 15),(R u79 Z1595 79),(R (R Z2620 u59 59) u179 179),Z3868⟩,⟨(R (R Z1013 u28 28) u148 148),Z1811,(R u120 Z2886 120),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4047,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1064 85),(R u37 Z1874 37),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z184 76),Z4161,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u120 Z1228 120),(R u121 Z2096 121),Z3252⟩,⟨(R u76 Z542 76),(R u62 Z1507 62),(R u48 Z2387 48),Z3608⟩,⟨(R Z908 u50 50),Z1648,(R u114 Z2676 114),(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4068,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1104 85),(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨(R Z349 u69 69),Z1296,Z2170,Z3322⟩,⟨(R u108 (R u76 Z604 76) 108),(R (R Z1550 u78 78) u126 126),(R u48 Z2444 48),Z3651⟩,⟨Z945,Z1712,(R u37 (R u21 Z2710 21) 37),Z3984⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4092,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),(R u37 Z1969 37),(R u121 Z3039 121)⟩,⟨(R u65 Z434 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u108 (R u76 Z2258 76) 108),Z3424⟩,⟨(R u79 Z767 79),(R Z1579 u15 15),(R u114 Z2592 114),Z3810⟩,⟨Z983,Z1771,Z2823,Z4004⟩⟩,⟨⟨⟨Z148,Z4118,Z148,Z148⟩,Z1196,(R u48 Z2026 48),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z482 u12 12),(R u21 Z1462 21),(R u48 Z2330 48),Z3501⟩,⟨(R u76 Z820 76),(R u79 Z1599 79),Z2639,Z3900⟩,⟨Z1019,Z1818,(R u120 Z2893 120),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1073 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2930 121)⟩,⟨Z190,(R u57 Z1245 57),(R u121 Z2109 121),Z3261⟩,⟨(R u76 Z546 76),(R u62 Z1513 62),Z2399,Z3612⟩,⟨Z923,Z1656,(R u120 Z2680 120),(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),(R u37 Z1911 37),(R u121 (R u114 Z2974 114) 121)⟩,⟨(R Z376 u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3327⟩,⟨(R (R Z639 u5 5) u15 15),Z1554,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3668⟩,⟨Z957,(R Z1735 u50 50),(R u101 (R u85 Z2736 85) 101),Z3988⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4098,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1167 85),(R u37 Z1974 37),(R Z3100 u92 92)⟩,⟨(R u65 Z450 65),Z1378,(R u108 (R u76 Z2269 76) 108),Z3430⟩,⟨(R u79 Z774 79),Z1584,Z2606,Z3818⟩,⟨Z990,Z1782,(R u120 Z2837 120),Z4008⟩⟩,⟨⟨⟨Z160,Z4126,Z160,Z160⟩,Z1213,(R u120 Z2047 120),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u76 Z499 76),(R u85 Z1482 85),(R u48 Z2340 48),Z3519⟩,⟨(R u21 (R u1 Z847 1) 21),Z1614,Z2643,Z3904⟩,⟨Z1038,(R (R Z1839 u44 44) u164 164),(R u120 Z2900 120),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4037,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1046 21),(R u108 Z1849 108),(R u120 Z2908 120)⟩,⟨⟨Z173,Z4148,Z173,Z173⟩,(R u120 Z1221 120),Z2064,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z512,(R u85 Z1493 85),(R u62 (R u48 Z2345 48) 62),Z3545⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2655,Z3911⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4059,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1080 21),(R u101 Z1894 101),(R u121 Z2935 121)⟩,⟨Z289,(R u121 Z1271 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z3299 120)⟩,⟨Z554,(R u62 Z1518 62),Z2425,Z3639⟩,⟨(R u114 Z929 114),(R u37 (R u1 Z1672 1) 37),(R u120 (R u114 Z2686 114) 120),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4081,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R u101 Z1937 101),(R u121 Z3026 121)⟩,⟨Z404,(R Z1337 u92 92),(R u108 Z2205 108),Z3359⟩,⟨Z674,Z1566,(R u114 Z2571 114),Z3755⟩,⟨Z969,(R u114 Z1755 114),(R u62 Z2773 62),Z3993⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4107,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1180,(R u101 Z1997 101),(R u57 Z3117 57)⟩,⟨Z469,(R Z1392 u92 92),(R u37 Z2290 37),Z3473⟩,⟨(R u48 Z792 48),(R u79 Z1589 79),(R (R Z2616 u59 59) u179 179),Z3825⟩,⟨Z1005,Z1799,Z2849,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4043,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1060 85),(R u108 Z1855 108),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z178 76),Z4156,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1225,(R u57 Z2076 57),Z3241⟩,⟨(R (R Z534 u12 12) u15 15),Z1503,Z2382,Z3599⟩,⟨Z897,Z1641,(R (R Z2670 u50 50) u56 56),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4065,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1084 21),(R u101 Z1901 101),(R u121 Z2939 121)⟩,⟨Z333,Z1282,(R u108 Z2154 108),Z3318⟩,⟨(R u108 (R u76 Z595 76) 108),Z1527,(R Z2429 u112 112),Z3645⟩,⟨Z942,(R u101 (R u65 Z1698 65) 101),(R u120 Z2691 120),Z3981⟩⟩,⟨⟨⟨Z88,Z4089,Z88,Z88⟩,(R u21 Z1142 21),(R u37 Z1959 37),(R u121 Z3036 121)⟩,⟨(R u1 Z414 1),Z1341,(R u108 Z2252 108),Z3417⟩,⟨(R Z695 u142 142),(R Z1576 u15 15),(R u114 Z2589 114),Z3773⟩,⟨Z979,Z1760,(R u120 Z2795 120),Z3997⟩⟩,⟨⟨⟨Z139,Z4113,Z139,Z139⟩,Z1190,(R u48 Z2016 48),(R u121 Z3150 121)⟩,⟨Z479,(R u21 Z1456 21),(R u101 Z2322 101),Z3495⟩,⟨(R u79 (R u76 Z808 76) 79),(R u79 Z1596 79),Z2627,(R Z3896 u78 78)⟩,⟨(R (R Z1014 u28 28) u148 148),Z1813,(R u120 Z2887 120),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4049,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u37 Z1875 37),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z185 76),Z4166,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1235,(R u121 Z2100 121),Z3258⟩,⟨(R u79 (R u76 Z543 76) 79),(R u62 Z1510 62),(R u48 Z2388 48),Z3609⟩,⟨Z920,(R Z1653 u92 92),(R u114 Z2677 114),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4069,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1107 85),(R u37 Z1907 37),(R u121 Z2943 121)⟩,⟨Z353,Z1305,Z2183,Z3323⟩,⟨(R u108 (R u76 Z606 76) 108),(R (R Z1551 u78 78) u126 126),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3661⟩,⟨Z946,Z1723,(R u37 (R u21 Z2716 21) 37),Z3985⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1157 85),(R u37 Z1970 37),(R u121 Z3040 121)⟩,⟨(R u65 Z441 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u108 (R u76 Z2259 76) 108),Z3425⟩,⟨(R u79 Z771 79),Z1580,(R u114 Z2593 114),Z3813⟩,⟨Z985,Z1773,Z2824,Z4005⟩⟩,⟨⟨⟨Z151,Z4119,Z151,Z151⟩,Z1199,(R u48 Z2029 48),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u76 Z488 76),(R u85 Z1475 85),(R u62 (R u48 Z2332 48) 62),Z3505⟩,⟨Z830,Z1601,Z2640,Z3901⟩,⟨Z1022,Z1819,(R u120 Z2894 120),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4053,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1889 101),(R u121 Z2931 121)⟩,⟨Z247,(R u57 Z1248 57),Z2112,Z3262⟩,⟨(R u76 Z547 76),Z1514,(R Z2408 u15 15),Z3613⟩,⟨(R u114 Z924 114),(R Z1657 u92 92),Z2682,(R Z3949 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4076,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R u37 Z1913 37),(R u121 Z2976 121)⟩,⟨Z385,(R (R Z1313 u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u79 Z656 79),Z1557,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3670⟩,⟨Z959,(R Z1737 u50 50),(R u101 (R u85 Z2742 85) 101),Z3989⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4101,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),(R Z1983 u167 167),Z3105⟩,⟨Z455,(R Z1388 u92 92),(R (R u108 Z2270 108) u112 112),Z3447⟩,⟨(R u79 Z775 79),(R u79 Z1585 79),Z2607,Z3820⟩,⟨Z992,Z1785,(R u120 Z2838 120),Z4011⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4127,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u120 Z1215 120),(R u120 Z2049 120),Z3211⟩,⟨(R u76 Z500 76),(R u85 Z1484 85),(R u62 (R u48 Z2341 48) 62),Z3521⟩,⟨(R u21 (R u1 Z849 1) 21),Z1620,Z2644,Z3905⟩,⟨(R Z1039 u92 92),(R (R Z1842 u44 44) u164 164),(R u120 Z2902 120),Z4033⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
