import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s2601304 : Store4 := (node (node (node (node (node (lf 57349) (lf 837769598330101906) (lf 15101272277) (lf 140204578824383)) (node (lf 9731956871) (lf 140200551866551) (lf 14967070935) (lf 3277107)) (node (lf 119859250946194) (lf 468418346611146760) (lf 15638257833) (lf 1474612)) (node (lf 1532077) (lf 5436416017) (lf 2072821) (lf 1532077))) (node (node (lf 11074084997) (lf 34088551858214) (lf 14967087323) (lf 3187075)) (node (lf 5570224147) (lf 1613893) (lf 9445746397716005191888) (lf 3293511)) (node (lf 1351717) (lf 1679437) (lf 1957999) (lf 126455112319016)) (node (lf 15906218149) (lf 5704933395) (lf 2039929) (lf 15906218149))) (node (node (lf 10134560903) (lf 4094124083) (lf 12839366271999406669900) (lf 3293461)) (node (lf 1237015) (lf 1630279) (lf 1099008067021340836) (lf 3277151)) (node (lf 56628003282983) (lf 15906480269) (lf 7449976913) (lf 136351656640566)) (node (lf 16040468655) (lf 121510330785941) (lf 17114816699) (lf 16040468655))) (node (node (lf 9740205152082650513412) (lf 8389107757) (lf 69825498701911) (lf 3227941)) (node (lf 14429642887) (lf 127007083520135) (lf 9076843046387410583718) (lf 3187075)) (node (lf 819750800968704134) (lf 14966972615) (lf 2007267) (lf 123159664394326)) (node (lf 3288670225) (lf 9076798002144061571270) (lf 9445872513899808129212) (lf 3288670225)))) (node (node (node (lf 1106053) (lf 29140480991253) (lf 136904298930377) (lf 9445881521099197104318)) (node (lf 13892706439) (lf 17114325175) (lf 17114587351) (lf 3277119)) (node (lf 999887088542466190) (lf 7969930299079227113608) (lf 15638012073) (lf 1753174)) (node (lf 3288703013) (lf 114912858284177) (lf 2007221) (lf 3288703013))) (node (node (lf 13221601413) (lf 12819292339) (lf 14967070875) (lf 3252619)) (node (lf 14161240211) (lf 1459208065542299652) (lf 9445746397715736690848) (lf 3244363)) (node (lf 1315075283132653572) (lf 6241755205) (lf 8523735119) (lf 100067638165556)) (node (lf 3288719399) (lf 14698586323) (lf 9445854497302812360920) (lf 3288719399))) (node (node (lf 13355835527) (lf 8254906427) (lf 139103322218715) (lf 3293463)) (node (lf 1252047976952643590) (lf 47833655336967) (lf 56631493189671) (lf 3162467)) (node (lf 56628540203047) (lf 6376005711) (lf 60480388137008) (lf 117661166649416)) (node (lf 12819226767) (lf 9002984002601856041108) (lf 68726792364093) (lf 12819226767))) (node (node (lf 13490004103) (lf 139100905971885) (lf 12913288357932669026382) (lf 3211559)) (node (lf 1319063) (lf 963883583378350214) (lf 8121032807) (lf 3342715)) (node (lf 26940786663433) (lf 16040714383) (lf 2023651) (lf 139652339056726)) (node (lf 97318390276241) (lf 9076798002144061472918) (lf 69827243663455) (lf 97318390276241)))) (node (node (node (lf 1089541) (lf 29140413874196) (lf 9150593986187843240136) (lf 141304359002337)) (node (lf 7674566190327676371080) (lf 4228358177) (lf 53332690051153) (lf 3227973)) (node (lf 999903581216882830) (lf 647245) (lf 8389500973) (lf 2064508)) (node (lf 3020201997) (lf 123709085556881) (lf 16712130775) (lf 3020201997))) (node (node (lf 7231862348606289805445) (lf 1499305) (lf 1810525) (lf 3326211)) (node (lf 1243022085866012676) (lf 112713432342661) (lf 1892579) (lf 3211601)) (node (lf 11342749829) (lf 6241755149) (lf 13503584176538181550126) (lf 136351522422836)) (node (lf 3154436111) (lf 14698569875) (lf 8389615675) (lf 3154436111))) (node (node (lf 7305658333200028598407) (lf 12550824091) (lf 139103322218701) (lf 3326235)) (node (lf 1237127) (lf 12027664488512367419398) (lf 468430992672604198) (lf 3195245)) (node (lf 10847144912193109417990) (lf 5302181903) (lf 1007699) (lf 138551887888456)) (node (lf 3288719401) (lf 52232641372183) (lf 563017030879117372) (lf 3288719401))) (node (node (lf 110510650499205) (lf 8523341883) (lf 15101321435) (lf 3326247)) (node (lf 1220745) (lf 44535120453701) (lf 66527500754985) (lf 100065222246416)) (node (lf 468400752277356552) (lf 5436465225) (lf 2056371) (lf 139653010145376)) (node (lf 3959857203) (lf 123709622509769) (lf 69827176546366) (lf 3959857203)))) (node (node (node (lf 2483200005) (lf 34638307680295) (lf 8255152219) (lf 141304291885280)) (node (lf 7674638256168252833928) (lf 4161241120) (lf 53332622934048) (lf 3162439)) (node (lf 1319057) (lf 1695949) (lf 16980484269) (lf 109962437656616)) (node (lf 11879686285) (lf 1008921229322190992) (lf 17114783927) (lf 11879686285))) (node (node (lf 4764803079) (lf 2039977) (lf 53332555767885) (lf 3293449)) (node (lf 12147925125) (lf 14295867589) (lf 1099008067021586596) (lf 3293533)) (node (lf 810742502202318980) (lf 14832738501) (lf 140203773255855) (lf 116560447045686)) (node (lf 4058562945784431820814) (lf 50583239802948) (lf 17114833147) (lf 4058562945784431820814))) (node (node (lf 40134925950981) (lf 8389107771) (lf 1826911) (lf 3293473)) (node (lf 14429642887) (lf 127007486189767) (lf 131407143297191) (lf 3285391)) (node (lf 127004935774343) (lf 14027448519) (lf 679987) (lf 126458065109076)) (node (lf 3288703017) (lf 51682885550102) (lf 139104127525053) (lf 3288703017))) (node (node (lf 13490069641) (lf 69823216705591) (lf 140202833862863) (lf 3260715)) (node (lf 155035032051730) (lf 468418346611163204) (lf 7047028777) (lf 136349106503696)) (node (lf 385069) (lf 5436448841) (lf 9224480056518695862450) (lf 139654620758136)) (node (lf 11289668611578937106450) (lf 14564384969) (lf 141304358985951) (lf 11289668611578937106450))))) (node (node (node (node (lf 155653) (lf 1482805) (lf 136903762026697) (lf 9445881521099734106334)) (node (lf 11745239183) (lf 17114325179) (lf 17114587355) (lf 3309875)) (node (lf 10805797015) (lf 114912455614661) (lf 136904835915977) (lf 1490998)) (node (lf 1532079) (lf 6510223377) (lf 16980549845) (lf 1532079))) (node (node (lf 13221568645) (lf 34088551858198) (lf 14832853147) (lf 3195139)) (node (lf 3025491222364862709779) (lf 46734412161093) (lf 8302034753247350751392) (lf 3342663)) (node (lf 29140078370853) (lf 5436448837) (lf 8523735143) (lf 136350717116456)) (node (lf 15906349229) (lf 6107619411) (lf 17249018101) (lf 15906349229))) (node (node (lf 11208302727) (lf 8254890043) (lf 12839492374438441861196) (lf 3326229)) (node (lf 47832446984211) (lf 47834058006599) (lf 1892455) (lf 3293535)) (node (lf 30239321546759) (lf 8707854109071898083468) (lf 7449976881) (lf 138550679928886)) (node (lf 12819226791) (lf 9003002018649834406084) (lf 1144052860663316666) (lf 12819226791))) (node (node (lf 9731907719) (lf 68723570810925) (lf 69825498701903) (lf 3260709)) (node (lf 14429905047) (lf 127008023109831) (lf 9076870068535266164902) (lf 3219847)) (node (lf 1035923583082487942) (lf 16040714439) (lf 2007251) (lf 126458199326806)) (node (lf 401449) (lf 8191327264458147414166) (lf 9335178535360133824700) (lf 401449)))) (node (node (node (lf 1204357) (lf 33538661720085) (lf 15101272265) (lf 9445881518900173848766)) (node (lf 927837190414786694) (lf 17114325167) (lf 17114587343) (lf 3326271)) (node (lf 999903581619568790) (lf 8560262138234951729288) (lf 1117020816129196200) (lf 1835104)) (node (lf 4094042157) (lf 123709085573265) (lf 16443416757) (lf 4094042157))) (node (node (lf 11074183301) (lf 105015642742935) (lf 14698569883) (lf 3260675)) (node (lf 1220629) (lf 1459212463857246212) (lf 9445746396616225063072) (lf 3260747)) (node (lf 1315079681447600132) (lf 7315497029) (lf 8523735087) (lf 109963242962996)) (node (lf 4228259887) (lf 14295916691) (lf 2056315) (lf 4228259887))) (node (node (lf 11208417415) (lf 12819341499) (lf 139103053766869) (lf 3326231)) (node (lf 1237139) (lf 56629748359175) (lf 61029808136231) (lf 3228003)) (node (lf 56628540137479) (lf 7449747535) (lf 60480119504944) (lf 123158724870216)) (node (lf 16040583343) (lf 9003002017000365523092) (lf 68727664902236) (lf 16040583343))) (node (node (lf 110512261111943) (lf 103916332548268) (lf 12913288357382577635406) (lf 3227943)) (node (lf 1237129) (lf 1035941177416278150) (lf 7047274569) (lf 1179664)) (node (lf 468400752277372964) (lf 8781650092566125265038) (lf 2023635) (lf 126458870415456)) (node (lf 97318457409704) (lf 9076798001593970114710) (lf 69827243532351) (lf 97318457409704)))) (node (node (node (lf 1409359877) (lf 32988905898004) (lf 1794139) (lf 141304358969569)) (node (lf 7674638247921714299016) (lf 4228259873) (lf 53332690051105) (lf 3260741)) (node (lf 1318945) (lf 745549) (lf 7315497005) (lf 2080894)) (node (lf 7315234853) (lf 123709085524113) (lf 16712130743) (lf 7315234853))) (node (node (lf 1105927) (lf 2039991) (lf 53332555817045) (lf 3350935)) (node (lf 1243039678052057092) (lf 14295834821) (lf 15906709701) (lf 3178845)) (node (lf 12148121765) (lf 14027432133) (lf 140203773452495) (lf 138550545711156)) (node (lf 7449468967) (lf 981902380739747986) (lf 8523833435) (lf 7449468967))) (node (node (lf 1122313) (lf 16845856923) (lf 139103053717709) (lf 3178785)) (node (lf 1499287) (lf 12027736546106405347334) (lf 495453140528185382) (lf 3309933)) (node (lf 96218610196615) (lf 7449862223) (lf 1007667) (lf 139651399532616)) (node (lf 26941189333009) (lf 51682885648454) (lf 68726725247036) (lf 26941189333009))) (node (node (lf 11342520453) (lf 4228309039) (lf 123710025162959) (lf 3162411)) (node (lf 1777825) (lf 40136939708425) (lf 57731273269289) (lf 109960827043856)) (node (lf 11879653543) (lf 6510223439) (lf 1859795) (lf 136354877866086)) (node (lf 3557187603) (lf 136904298930391) (lf 69827176415294) (lf 3557187603)))) (node (node (node (lf 4630683653) (lf 34638307680279) (lf 6376087635) (lf 141304291852512)) (node (lf 1543675923) (lf 34088887386144) (lf 53332622835744) (lf 3211591)) (node (lf 1843361) (lf 1794253) (lf 15906480301) (lf 116559507521576)) (node (lf 15906250925) (lf 1728595) (lf 16577781975) (lf 15906250925))) (node (node (lf 2617434119) (lf 136351657132200) (lf 68725987057749) (lf 3178773)) (node (lf 14295408773) (lf 13758931077) (lf 1062977070576468132) (lf 3342685)) (node (lf 1368103) (lf 15906480325) (lf 139654017630414) (lf 117659958689846)) (node (lf 11879702695) (lf 50583239802900) (lf 16980599003) (lf 11879702695))) (node (node (lf 40134926016521) (lf 68723570860085) (lf 53332690034775) (lf 3326241)) (node (lf 14429905047) (lf 113812943986823) (lf 9076870068535266394310) (lf 3309935)) (node (lf 127005875364007) (lf 14966989007) (lf 67076786634802) (lf 136353669906516)) (node (lf 26941055115281) (lf 122610110881991) (lf 9445872513900345131228) (lf 26941055115281))) (node (node (lf 13490266249) (lf 69823216672815) (lf 15101321423) (lf 3309867)) (node (lf 155037179789339) (lf 3837283095438648967176) (lf 66527500509225) (lf 138548129792016)) (node (lf 483373) (lf 6510223437) (lf 16980582645) (lf 139654889193596)) (node (lf 12550856883) (lf 16711885015) (lf 141304358887647) (lf 12550856883))))) (node (node (node (node (lf 155655) (lf 33538661834789) (lf 14564368585) (lf 9445881521099734106302)) (node (lf 13892722831) (lf 12819292335) (lf 140202699579599) (lf 3277117)) (node (lf 14966841505) (lf 128107132035271) (lf 128108608430249) (lf 1638472)) (node (lf 12483674284) (lf 101553310987325458780586000) (lf 16980549813) (lf 12483674284))) (node (node (lf 10000375941) (lf 30239925518358) (lf 14967070931) (lf 3219847)) (node (lf 10134659219) (lf 46734143692805) (lf 9445746397716005191840) (lf 3162443)) (node (lf 29139809902597) (lf 6241787981) (lf 7449927759) (lf 138549740404776)) (node (lf 15906218125) (lf 5839151123) (lf 17249018089) (lf 15906218125))) (node (node (lf 13355786375) (lf 4228341811) (lf 12839492372788973043788) (lf 3211543)) (node (lf 47832446984199) (lf 56630151028807) (lf 61029942616135) (lf 3318163)) (node (lf 56628540153895) (lf 1695823) (lf 7315529777) (lf 139650191573046)) (node (lf 11745419407) (lf 8117540287063797563540) (lf 2072701) (lf 11745419407))) (node (node (lf 92918464454791) (lf 11658900734477227950124) (lf 69825364451415) (lf 3309861)) (node (lf 118209782145159) (lf 127007486173319) (lf 9076870067985174806694) (lf 3277179)) (node (lf 1384489) (lf 13893165199) (lf 2007219) (lf 136353804124246)) (node (lf 3288670225) (lf 9076798002144061571222) (lf 9445872510601273245884) (lf 3288670225)))) (node (node (node (lf 1204359) (lf 32988906012708) (lf 16711950553) (lf 9408965512754617893054)) (node (lf 44532435656713) (lf 1144019321196298414) (lf 9371954918371161194702) (lf 3350935)) (node (lf 999903581619568782) (lf 8560262142083443769480) (lf 1941613) (lf 1884262)) (node (lf 7315267629) (lf 123709085556937) (lf 17114800375) (lf 7315267629))) (node (node (lf 13221666949) (lf 9076653868811560468630) (lf 16846119067) (lf 3293443)) (node (lf 46732801122323) (lf 117111747322053) (lf 1859683) (lf 3293515)) (node (lf 11611218085) (lf 5167947789) (lf 69826438291535) (lf 123157382692916)) (node (lf 7449485359) (lf 14698602707) (lf 8523849851) (lf 7449485359))) (node (node (lf 13355901063) (lf 12685107355) (lf 123709890928845) (lf 3162395)) (node (lf 12282159251) (lf 56630687948871) (lf 495453140528414790) (lf 3309923)) (node (lf 10846928735012546469894) (lf 6375989319) (lf 59380607877168) (lf 126457259802696)) (node (lf 16040452239) (lf 9003002018649834291348) (lf 68727664902204) (lf 16040452239))) (node (node (lf 9731907717) (lf 1564735) (lf 123710025195735) (lf 3260711)) (node (lf 1777815) (lf 1035945575865442438) (lf 7047274537) (lf 92368640737296)) (node (lf 468396903785332744) (lf 1712209) (lf 2056419) (lf 136354475212896)) (node (lf 1466419) (lf 136903762043093) (lf 69826438225983) (lf 1466419)))) (node (node (node (lf 2483101701) (lf 9002857884217955877012) (lf 6376104027) (lf 141304224751841)) (node (lf 7674638256168252850316) (lf 4094042145) (lf 53332689952801) (lf 3293509)) (node (lf 6509830161) (lf 745551) (lf 1639378441399271468) (lf 98967321215016)) (node (lf 7315365933) (lf 1008921229322191048) (lf 17114783975) (lf 7315365933))) (node (node (lf 1543577607) (lf 1482921) (lf 68725987057755) (lf 3178761)) (node (lf 12147925139) (lf 117111478853765) (lf 15906414757) (lf 3244381)) (node (lf 11611185285) (lf 14832771277) (lf 140203773452463) (lf 139650057355316)) (node (lf 4228243471) (lf 1744981) (lf 8523833403) (lf 4228243471))) (node (node (lf 22541129293831) (lf 1548349) (lf 1135030266232520908) (lf 3211553)) (node (lf 1761431) (lf 12027736550504854511622) (lf 128108608413863) (lf 3342701)) (node (lf 127005338443943) (lf 7449731087) (lf 811091) (lf 117661971955796)) (node (lf 3288719401) (lf 51682885648406) (lf 141304224768221) (lf 3288719401))) (node (node (lf 13490004101) (lf 8523341879) (lf 140202833862871) (lf 3195179)) (node (lf 1777801) (lf 44535120453641) (lf 8121032777) (lf 116557896908816)) (node (lf 15637749927) (lf 53331750412305) (lf 1859763) (lf 138553901154406)) (node (lf 3959873587) (lf 15101272279) (lf 69826371108926) (lf 3959873587)))) (node (node (node (lf 4630814725) (lf 30239992635415) (lf 8255168603) (lf 141304157634784)) (node (lf 3422724115) (lf 4161142816) (lf 53332488618016) (lf 3227975)) (node (lf 15100813457) (lf 1794255) (lf 139104127393965) (lf 117659019165736)) (node (lf 12684992677) (lf 5839167571) (lf 16577781943) (lf 12684992677))) (node (node (lf 4764917767) (lf 1531963) (lf 68725987057741) (lf 3227925)) (node (lf 14295670933) (lf 14295801989) (lf 1099005867595432100) (lf 3211615)) (node (lf 30239724216359) (lf 15906611405) (lf 131407076245678) (lf 123157516910646)) (node (lf 12819243183) (lf 46734747664404) (lf 16980598971) (lf 12819243183))) (node (node (lf 9740061023700435124228) (lf 4094074925) (lf 69825498701915) (lf 3178789)) (node (lf 14429642899) (lf 127008023060679) (lf 9076870068535266394278) (lf 3342703)) (node (lf 127005338427527) (lf 16040730831) (lf 2023669) (lf 138552693194836)) (node (lf 3288703017) (lf 122609976631495) (lf 9445872513900345131196) (lf 3288703017))) (node (node (lf 95117487743109) (lf 11732696719070832541742) (lf 17114603743) (lf 3326251)) (node (lf 14698111123) (lf 468414498119122952) (lf 16712016103) (lf 139647641436176)) (node (lf 163831125229612) (lf 6510223433) (lf 2040053) (lf 163831125229612)) (node (lf 12282388627) (lf 123709622493385) (lf 141304358887615) (lf 12282388627))))) (node (node (node (node (lf 141838207991812) (lf 33538661834773) (lf 16711885013) (lf 9445881521099733975230)) (node (lf 11745222791) (lf 140200551833775) (lf 14967038159) (lf 3162431)) (node (lf 855771900466610318) (lf 8560262142083443769540) (lf 16712016073) (lf 1736788)) (node (lf 1417261) (lf 123709085573321) (lf 2007253) (lf 1417261))) (node (node (lf 11074117765) (lf 34088551759894) (lf 16846151899) (lf 3227907)) (node (lf 12013756563) (lf 46734412128261) (lf 9445746397716005126304) (lf 3195211)) (node (lf 29140078338053) (lf 7315529805) (lf 7449927727) (lf 139649252048936)) (node (lf 1433647) (lf 14430150867) (lf 17249018073) (lf 1433647))) (node (node (lf 11208351879) (lf 4228341787) (lf 123709890978005) (lf 3277079)) (node (lf 1252030384766599174) (lf 56630687899719) (lf 61029808365639) (lf 3342687)) (node (lf 56627600613383) (lf 5436465223) (lf 60480388137040) (lf 116561655005256)) (node (lf 16040452263) (lf 9003002018649834406036) (lf 68727731888189) (lf 16040452263))) (node (node (lf 11342520455) (lf 139100906021045) (lf 69825364418639) (lf 3326245)) (node (lf 1237141) (lf 127008023044231) (lf 1908841) (lf 3309947)) (node (lf 22542605918217) (lf 16040845519) (lf 2056439) (lf 138552827412566)) (node (lf 401425) (lf 9076770979996205891734) (lf 2089087) (lf 401425)))) (node (node (node (lf 9798992004) (lf 32988906012692) (lf 16711885001) (lf 141304359002361)) (node (lf 2951695233922430500872) (lf 4228358193) (lf 1843297) (lf 3178821)) (node (lf 999903581619536014) (lf 8560262142083443753096) (lf 8389501005) (lf 2031736)) (node (lf 4094009381) (lf 114912724066449) (lf 16712130791) (lf 4094009381))) (node (node (lf 13221798021) (lf 1499317) (lf 9224371956933029675162) (lf 3318163)) (node (lf 46732801122309) (lf 13758963909) (lf 23757373539) (lf 3342667)) (node (lf 12148088997) (lf 7315628109) (lf 69826438291503) (lf 126455917625396)) (node (lf 4228243495) (lf 14430134419) (lf 8389615707) (lf 4228243495))) (node (node (lf 13356032135) (lf 12819325083) (lf 139103322218709) (lf 3293467)) (node (lf 14429642899) (lf 56630687883271) (lf 495453140528414758) (lf 3342691)) (node (lf 10847144907794660253702) (lf 7449731143) (lf 1007715) (lf 136352864600136)) (node (lf 1450033) (lf 1761367) (lf 68727664771132) (lf 1450033))) (node (node (lf 92918464454789) (lf 4228341815) (lf 140202833862875) (lf 3309863)) (node (lf 1319061) (lf 1646665) (lf 66527500755017) (lf 98965710602256)) (node (lf 468400752277372936) (lf 53331750412361) (lf 2056403) (lf 138553498501216)) (node (lf 3691421747) (lf 14564384981) (lf 69827176546398) (lf 3691421747)))) (node (node (node (lf 4630585349) (lf 1499191) (lf 6241869907) (lf 141304291885304)) (node (lf 7674638256168252850312) (lf 4161241136) (lf 53332622934096) (lf 3342661)) (node (lf 158336117121040) (lf 181425459019852) (lf 16980484301) (lf 100066832859176)) (node (lf 11879686309) (lf 941365585509941392) (lf 17114783959) (lf 11879686309))) (node (node (lf 2617319431) (lf 2039989) (lf 68725718605909) (lf 3211529)) (node (lf 14295408787) (lf 13490495621) (lf 1099008067021586628) (lf 3277149)) (node (lf 12148056197) (lf 15906513101) (lf 131407143362735) (lf 109963377180726)) (node (lf 7449600047) (lf 51132995510293) (lf 13946306041455445753914) (lf 7449600047))) (node (node (lf 40134925950983) (lf 4094124085) (lf 1135028616763703500) (lf 3244321)) (node (lf 12282159239) (lf 118211393167559) (lf 127008828350631) (lf 3211631)) (node (lf 127005875314855) (lf 4058707078566841466894) (lf 811059) (lf 123159530176596)) (node (lf 401455) (lf 47834259308566) (lf 141304224653533) (lf 401455))) (node (node (lf 11342585993) (lf 8523341871) (lf 15101321431) (lf 3244331)) (node (lf 972865490509791368) (lf 44535120437257) (lf 8121032745) (lf 117657408552976)) (node (lf 8560081976655523119240) (lf 53331750395977) (lf 1728691) (lf 139653412798566)) (node (lf 3691405331) (lf 136903762043081) (lf 141304358985967) (lf 3691405331)))) (node (node (node (lf 10000343173) (lf 34638307581975) (lf 4501428942933745877018) (lf 3162371)) (node (lf 3422740499) (lf 4026925088) (lf 141302345441441) (lf 3260743)) (node (lf 15100813457) (lf 14631420108) (lf 138554371571884) (lf 123156577386536)) (node (lf 11611185293) (lf 6107603027) (lf 16577650871) (lf 11611185293))) (node (node (lf 4765048839) (lf 4228358203) (lf 68725718556749) (lf 3277077)) (node (lf 954862087049461892) (lf 954875284611965060) (lf 1099008066618687652) (lf 3244383)) (node (lf 25841275035655) (lf 14832738445) (lf 139654017433774) (lf 126456051843126)) (node (lf 11879702671) (lf 50583239688212) (lf 17114816731) (lf 11879702671))) (node (node (lf 9740205138888510980100) (lf 8389107765) (lf 53332690001999) (lf 3195173)) (node (lf 118209782145171) (lf 118210990497927) (lf 8781695141208057757862) (lf 3252619)) (node (lf 127005875298439) (lf 14027448463) (lf 2056437) (lf 139652204838996)) (node (lf 401453) (lf 122609976533143) (lf 9445872513900345000124) (lf 401453))) (node (node (lf 112161729912964) (lf 12819325111) (lf 140202699612375) (lf 3227955)) (node (lf 14698373275) (lf 468418346611163144) (lf 15638257865) (lf 1376296)) (node (lf 1433773) (lf 53331750363153) (lf 16712114389) (lf 1433773)) (node (lf 12550824083) (lf 136904298930389) (lf 140204578824415) (lf 12550824083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4a3bec2c707a5 0x1cfa3bfc2cd08be 0x16b42f9478189d2 0x1e161ce83d48f07) (w 0x1e1e2e585510771 0x3a3c4c5510be5 0x17823c5c06900ea 0xf822f0c5e50abe)) (q (w 0x8922f2c597090a 0xf623c6c4d10aae 0x1584260478f858e 0x4f411044bb8976) (w 0x19dc094817d04f6 0x189c31086290cba 0x22a260c0070c3e 0x148c2f84791839a))) (q (q (w 0x15ac2b786028f27 0x1e5e2a982228f2b 0x1e6623d8471063d 0xf161e685630789) (w 0x160c2ed856f078d 0x1e6e0f78222879b 0x160c3cec5b90bb5 0x1e861ce83ba8f3f)) (q (w 0x3543d1c59707c9 0x1e9e068800e8f4b 0x15ac1f447a98196 0x7ec08043e387c6) (w 0x1b6433641fb83fa 0x15ec307879c83fb 0x103c206874a8cdb 0x1db4205874e8f3b)))) (q (q (q (w 0x2f41e3479d8f3a 0x1eb61ce83d28f57 0x177a3d7c6e30d4d 0x15fc2d447b18b72) (w 0x1d2c20287568f67 0x102c20087468f6b 0x183c2d447b58f6a 0x1ee6274854a8f6f)) (q (w 0x1eee3a583f90ec1 0x1eec1fa840b0e91 0x1ef616f80508f77 0x13823dfc509096d) (w 0xb741f347c185ba 0x1f1623b83e48f87 0xf4c3e3c5510bdd 0x1f2e15683c28f93))) (q (q (w 0xfa22eec5b90bb9 0xfa62cb848905be 0xf8a3d5c58b0f55 0x101439c47cd85be) (w 0x9d42f947cf8e6e 0x1f4e30887b08fa3 0x1bfa3eac645018d 0x1f6638787d78472)) (q (w 0x1f6e395840f0e61 0x6c60da81b10441 0x1da20dac1ef0421 0x19223eec58d0b22) (w 0x148c3dc462f8c5e 0x19ec36286ac8c93 0x1f223dcc17d062e 0x19f21aac35106aa))))) (q (q (q (q (w 0xf1a33ec17d0c66 0x12243d247c9874e 0x1c5411887288f4b 0x8d411787168fbf) (w 0x8c438147df8fbe 0xc323f1c6ff0fc3 0x192a3f2c30b0666 0x103c3b2464b8c66)) (q (w 0xfec3a447e787f2 0x6123f3c7e70e9e 0xcec18f42818502 0x1fae1ce83bc8fd3) (w 0x17ca3f6c47707c5 0x16ec21747ef8b66 0x1fce2ac83bc8fe3 0x12a233dc67b02f9))) (q (q (w 0x1db23fac11b08fa 0x12923b6c71f0472 0xce418f47f78846 0xb643a447f98842) (w 0xcd41e247fb85c6 0xc7c3c582ad061e 0xf223fec3a90756 0x1ff63fe87ff8566)) (q (w 0x200605d80b7001d 0x1e407b47fd8ffa 0x20160f1829e9007 0x1da413a81e30539) (w 0x44c14f48078c1e 0x25c075810e9013 0x3ae08981150dee 0x20041e487f9078d)))) (q (q (q (w 0x109c2fc85c28ff3 0x1fe41f2480b8306 0x15bc30647f9874e 0x173a406c4890f4a) (w 0xcdc25b480f8b5a 0xe561ca83331023 0x204e11982370e51 0x15e240ac2330e71)) (q (w 0x33c1e382010baa 0x39e1d387f901ce 0x203a2eac2750441 0x7bc10647f984be) (w 0xd84214848c902f 0x1ff240cc10f020e 0x1ff626a804f05b2 0x173a40dc2b30979))) (q (q (w 0x11841e9481d8aa6 0x20861be849a903f 0x1f42411c1210971 0x209623085d50aa6) (w 0x180a413c1ef0441 0x1b7c31348298b72 0x20b600386771057 0x1a94310868f0555)) (q (w 0x68428f482f862e 0x612418c4b7097a 0x14342a6483384d2 0x20ca41bc4b7106b) (w 0x20ac354483384ce 0x1732415c317000e 0x740b648398a1a 0x188c31287d49077)))))) (q (q (q (q (q (w 0x9b41104625800e 0x20f608081108fab 0x207a41fc13b0449 0xa841dc4841873a) (w 0x211628b84b69087 0xa32423c5170971 0xa360878109049e 0xefa318c6330c61)) (q (w 0x1a3c15446338156 0xc5c35288498c42 0x213621585789097 0x209a427c5ad0b95) (w 0xdf424b485184ea 0x215622c83d290a7 0x88242bc5bb0af1 0x4ec2ea48598aa6))) (q (q (w 0xdfc24e485b83de 0x217e2be85a890bb 0x18141ed855f0b51 0x97c14c43db8c16) (w 0x218e12f829e90c3 0x5ce0dd817302c1 0x5ba432c5c10309 0xbfa433c4f903c6)) (q (w 0x892434c4f906fa 0x14442e6486b83de 0x21be2a185cc90db 0x1a438c3830935) (w 0x12da313c6290c4e 0xbc09c46298afa 0x21d619585ca90e7 0x5f243bc1550309)))) (q (q (q (w 0x154c107482d905a 0x21ee0f7820e90f3 0x7fc2bc487d84be 0x19de33b817c83ff) (w 0x172a43fc5570441 0xc5a440c3bb0aa2 0x15442e746a98d52 0xafa442c3b91107)) (q (w 0x29c1004887805e 0x222628c85e2814f 0x17ca445c5190971 0x10e41dc488d8aa6) (w 0x188430f8006911f 0x1c424861e8c43 0x212606083d88c3f 0x1da2421c8430c51))) (q (q (w 0x154442148918baa 0x210e2e985cf0a1a 0x1c4a449c60f0e25 0xf5a44ac703104a) (w 0x16e43024897873a 0x226e13682269133 0x89244ec39b103d 0xf1a44fc3d70ab2)) (q (w 0xaf425e48a188aa 0x22962ac83d69147 0x20e2453c2890c19 0x30440c483984be) (w 0x22a6110822504da 0x193240ec81d041d 0xdf43fd464d8dc2 0x212616088488ff7))))) (q (q (q (q (w 0x1232455c2bd0789 0x109e1b085f9084e 0x18322fcc2b30785 0x8dc38048ad8506) (w 0x20944208738915f 0x22ce08c80969163 0x219c029805b0dfa 0x22de02d8866916b)) (q (w 0x1f9e38e87e70dee 0x211c45cc873096d 0xafc25e48478a2e 0x15e4100800b0272) (w 0x22ee423831f0b76 0x22ec45ec3ad063d 0x5fc0c180e7108e 0xb8c2d4823902c2))) (q (q (w 0x1354027858f07f6 0x8cc457820309ae 0x1c5c412871c81cf 0x16c45986f0908f) (w 0x209439b886700a6 0x16a407588069167 0xa415f4807880e 0x16c37b8093106e)) (q (w 0x219c27c880700a6 0x22cc3a4873b0ff6 0xd8418c858f03c6 0x6ec0e1836506b2) (w 0x4ec11c8161108e 0xba411984d709aa 0x1fa014c04f01ce 0x24e04b809500da)))) (q (q (q (w 0x22d204ac1ef1151 0x8e40b087270376 0x8cc09d860f0ea6 0x13c174836506b2) (w 0x25c45b86fc8ff7 0x1d4c07980f50e4e 0x20a42d4823902e6 0xd641b280290ff6)) (q (w 0x4ec07382e906c2 0x136426a804f0b1e 0x123c04a40298466 0x39e44a8768812b) (w 0xb0445882dd0e11 0x16a430787fd01ce 0xb7426a858f081e 0x1c4409d82330052))) (q (q (w 0x40405485788053 0xa62be802881cf 0x1fee39d81ef1121 0x402403c13b07f6) (w 0x1fec1f283ad075e 0x60c0e281c30222 0x4ec403823902c2 0x11642308233009e)) (q (w 0x1f4438147fb8b1e 0x103c17448078b5a 0x1fec1198806906f 0x170c07347fb8052) (w 0x39c216884c81cf 0x10b611c816081cf 0x39a403c3a707c9 0x70c065810d0402))))))) (q (q (q (q (q (q (w 0x3a40b08183038a 0x80c2e282330472 0x94c128857881cf 0x13c2c780e684a7) (w 0x1fec2be802909ae 0x8e40c1816081cf 0x34c06585790402 0xd84213848d084a)) (q (w 0x1fec073804f07be 0x80c24784d70b1e 0x98c2e640e78afa 0x78414f43df8a22) (w 0x97c08c86fd084b 0xf744058578884f 0x354083810f014e 0x4ec04a83dd8306))) (q (q (w 0x7143a2820309ae 0x44c21340958386 0x8e40b08727012a 0x1714027858f0466) (w 0x256073857d0052 0x11ac18b87af0d79 0x10ec12f884281cf 0x11ae2e088ac884f)) (q (w 0x1baa246c1c50115 0x8cc0b045c1822a 0x135c21347af8472 0xa6a213c02909aa) (w 0x79c378429b83ce 0x202e060889e8ff7 0x43c421c0ef1141 0x21360f3829e908f)))) (q (q (q (w 0x43608680cb0201 0x202c1748319108d 0x15bc2df87070ffa 0x5840e281c30c1a) (w 0x4ec11c85a70b46 0x136402782c10b1e 0x109c04a85c5091e 0x25a405c2170052)) (q (w 0x219c37880531086 0x1cdc18c8359116e 0x1ff42b785bf05d2 0x1c5c0e281c30c1a) (w 0x169c2d1881502c2 0x202c119823902e6 0x1364027858f0276 0x25401485c5091e))) (q (q (w 0x3ac14f45a7884e 0x70c3fe82e906b2 0x1c740b081e3038a 0x15fc119823902e6) (w 0x13c2d38755080e 0x3ae014825f084e 0x120c25c87e90979 0x1ff439c88170242)) (q (w 0x135c26a82330b46 0x254014825f084e 0x3ac1b082e9081e 0x70c4064029809e) (w 0xfec119823902c2 0x163c04a8029009e 0x10b2014c8af09b2 0x101c3d94095809e))))) (q (q (q (q (w 0x5ce44384b881d7 0x3ac39c813b1049 0x1d541fd885e884f 0x16a2213c0eb084e) (w 0x182c2af8361106e 0x1d7a1edc3db0c0a 0x1f9a213c0eb084e 0x3cc07a80971082)) (q (w 0xba41ac83fb0b42 0x217c16083fb081e 0xf6c21381c50276 0x6ec0aa804f0386) (w 0x13640148233012a 0xf6c389858f09aa 0xa411980950386 0x136426a804f0b1e))) (q (q (w 0x1dc4206885e8053 0xf6c0e187ae812b 0x13542c7804f012a 0x128a04ac02909b2) (w 0x146c09c40f588ee 0xc3c31484bd0042 0x10242be838d055e 0xa7c08983dc8043)) (q (w 0x6ee19d84b882ab 0xc64010815505d1 0x18543bd825f0406 0x8e439381e30466) (w 0x20c443984b88043 0x70c01081558a3e 0x8e40b0817f038a 0x80c30a804f0466)))) (q (q (q (w 0x135c26a858f0afa 0x8604a80290ee2 0x8601082370e69 0x5ca1edc3810a99) (w 0xba418c88310a3e 0x15f41fd8407081e 0xcdc03a830e82e7 0xabc25e86290272)) (q (w 0x203417443dd8afa 0x5cc0aa831907ba 0x8dc0b2804f0afa 0x8cc0b0817f0386) (w 0x135c26a804f0b1e 0x840b2860f09b2 0x16843b64155812a 0x25401086130052))) (q (q (w 0x1554266402182aa 0x17ba0aac3d7012b 0x12c427041738a46 0xf821eec58f09fa) (w 0x181a213c3ad08da 0xd8c29f442d88fa 0x14b429787b889af 0x1db62aa84d08b4f)) (q (w 0x13323d7c14509a5 0xe3425547b38a9e 0x16b42f747e788a2 0x1ff623b84a88fd3) (w 0x1484405c2c109c9 0x205605d83c6901b 0xc02412c4310789 0x210e02d88378702)))))) (q (q (q (q (q (w 0x5823b6c76d07ad 0x8ae0e1822b0096 0xf22423c04509c1 0x148c3f44873817a) (w 0x22462ca84e0910f 0x22562c583a710e5 0xf8a318c631000d 0x16c180489f88ea)) (q (w 0x22a616383d69143 0x152a140c2870501 0xb041e942878a46 0x22c6170830c915b) (w 0x15223d1c4750f45 0x148430648b38a46 0x22de042836a916b 0x17c245dc44f078d))) (q (q (w 0x143c42548bf8b5a 0x61414186069183 0x159c305486590ca 0xda43c846098c12) (w 0x1236023848c8c17 0x2252053c251014d 0x3841f4425187de 0x1e462c3881a87d3)) (q (w 0x228a40dc5811115 0x162c439488b8b0e 0xd56233835490e7 0x1a316c62d000d) (w 0x18ac00346238c46 0x18ae339817c800f 0x5f2339c67502f9 0x19fc0fc417d8cf2)))) (q (q (q (w 0x19e634081f88ceb 0xc5a0fcc68303f1 0x1a9c18b467f8d4a 0x1a0e35583168d03) (w 0xc5a352c6ad062d 0x1b2c25743178d5e 0x1aae36784ae8d4f 0x12ba356c6cd095d)) (q (w 0x1b942db44af8d92 0x1b2637485b68d5f 0x1a1a2dbc6e70b6d 0x1b8434c46878dc2) (w 0x18ae370862a8d33 0x12ba33fc6e10cfd 0x1b8c32f44af8dc2 0x1b2e37186d08cbf))) (q (q (w 0x19ca311c6e30c45 0x1b8c34046738dc6 0x18f636f863c8d03 0x19aa330c6df0cc1) (w 0x1b7c348466b8dbe 0x1a7636f869c8d23 0x1a9a33ac6df0ce9 0x1b6433146a78dbe)) (q (w 0x1a4e36c86928cc7 0x1a34fc6d90d3d 0x1b640be40078db2 0x1a0e36c868282fb) (w 0x190231cc6c50c71 0x1b1432746418d8a 0x196636286588c9f 0x1a8234ac6c50d29))))) (q (q (q (q (w 0x1b1435c46a18d8a 0x1b0e36286c28d73 0x1a92316c6c50c59 0x1a3434546a58d8a) (w 0x199e34686668d17 0x19c2328c68d0ca1 0x1a3432146718d1a 0x196e346865a8c87)) (q (w 0x1c42346c4f91085 0x7c441646c584be 0x83c09286cd83e6 0x33400746cf8426) (w 0x167427040cd81ae 0x11e418f415782ae 0x68c2ef46d188de 0x1cac163872e8db3))) (q (q (w 0x1b86291872e8dbf 0xf6a371c1e70539 0xa841e543db89ea 0x139429085f08dcb) (w 0x20aa373c56d0b56 0xc02374c3a1073e 0x1fcc107484386fa 0x22562dc86068fe7)) (q (w 0x1fba451c53f09c9 0xdec18b48c388ba 0x87c0b748c586e6 0x1a943698514918f) (w 0x232e0fb82229193 0x1262466c4330771 0x5aa467c43308ba 0x165c44a48d182a2)))) (q (q (q (w 0x235623f831e91a7 0x996132817d0d09 0xc22342c14509a1 0xcf42ef48d785b6) (w 0x1f2e22987ca91b3 0x151a46dc4310775 0x148c26648dd8a1a 0x23861bd849c91bf)) (q (w 0xf8a3e6c0e10f99 0x16c42e748e3890e 0x239e2cb860c91cb 0x38606e80e1001d) (w 0x23a60d581ad0be1 0x23ae0d581ad0be9 0x6ac0d4885911d1 0x23b6144889490b3))) (q (q (w 0x89a477c55709a1 0x174a478c1ab0352 0x96447248f38316 0x23de01e84d091eb) (w 0x23e61a683530999 0x1dea47bc03b11ed 0x16d42f948fb8912 0x136a47fc27111fb)) (q (w 0x14342ed490185ba 0x241600c816c9207 0x181a479c18d11e5 0x9b42f949078c3a) (w 0x242e071822c9213 0x2436160845907c5 0x1e1a487c5b50be1 0x173a488c323064e)))))))) (q (q (q (q (q (q (q (w 0x76433d49138b5e 0x9dc14e491583a2 0x1a26344827c922f 0x17ba48cc39f0771) (w 0xb041f1491b8a42 0xc7422a491d8182 0x248615082fc923f 0x1a9209fc13f02dd)) (q (w 0x1aa2491c46308ba 0x2332492c46308ba 0xfb41e348cd873e 0x12243a94927874e) (w 0x24ae30785dc9253 0x24b606082c107d5 0xc7a497c43b0e85 0x98414f493185ae))) (q (q (w 0x24d616e83e29267 0x138426d81c702c1 0xc340118306926f 0x24e60e5853c8047) (w 0x24aa469c8d31052 0xe3c18448d991b2 0x3a038c0710562 0xd3424d42b1875e)) (q (w 0x1832495c36f05f2 0x23e424d493b8912 0xb4601f82d091f3 0x24f613981490441) (w 0x133249fc14b0449 0x23e647c834b068e 0x13724a0c47f07c1 0x16342f384db0042)))) (q (q (q (w 0x250e12f85cc8043 0x126a4a2c36305d5 0x3140a7437f86fe 0x11ec1c384a8928f) (w 0x4240e4808a9293 0xc7423881c98216 0x9419f807e9297 0x9604880970332)) (q (w 0xbaa19fc44f0789 0x3543e2494d808a 0x10c42347c587ea 0x253e06d83e4908f) (w 0xbaa4a8c069001d 0xf9c4a9c3e506c2 0x13324aac591075e 0x17d24abc525058a))) (q (q (w 0xd3c16949598a46 0x15742b484bc92b7 0x14ac2da87b892bb 0xf4c2fa85f3069e) (w 0x22e045810e92bf 0x13724b0c52108d5 0x2102014c4db0052 0xe743be4963858e)) (q (w 0x13f4258862892cb 0x25a61d383e692cf 0x100c4b5c2b30789 0x13f4258802892db) (w 0x14a42f740298b1e 0xd561aa835692df 0xf0a1abc5290586 0x163444a49718542))))) (q (q (q (q (w 0x17e61fe85f892e7 0xa7a072c0e512d1 0xeea479c26111e6 0x15e24bac4150836) (w 0x25e62be89778962 0x20524bdc5ad0ab5 0x51411248158afe 0x25fe13a86e292fb)) (q (w 0x103c4c0c5070b51 0x261608d84a49307 0x156a437c86f0be1 0x734087498783de) (w 0x10043d549898c12 0x14cc16c84da8f57 0xfbc3d2498b8b2a 0xadc184498d874e))) (q (q (w 0x12a41af810e931f 0x264e2cd83e69323 0x1f0a4cac1a10271 0x198409447c38b36) (w 0x26662c188ba932f 0x266e1f2836107cd 0x26762c883ed07c9 0x25ca401c1191005)) (q (w 0x163c2d449738c1e 0x22ea4d0c503133f 0xf2245dc57b07fe 0xa724d1c3c70672) (w 0x16b43e849a583c2 0x26a627e899e934f 0x128a4d5c4fd0b51 0x9d43c949ad8862)))) (q (q (q (w 0x26c622683c4935f 0x26ce1f0804d07c9 0x26d62c883a707da 0xf9c1f1835b1179) (w 0x16441fb830d0fca 0x26aa45ec0430096 0x26ba4d5c58f0afa 0x12cc2d449b78b5a)) (q (w 0x22ec1e6833f0ad6 0x180c49c8606879b 0x269a45dc58d0967 0x2ac107493988c2) (w 0x1ffe2c387fe934f 0xc2a3e5c5830f95 0x56444849b985c2 0x26ca448c2e10962))) (q (q (w 0x1f324ddc5670ade 0x1fda4dec40b08ee 0x148c45f44298852 0x25ae05e896a8fef) (w 0x147a4dfc0ab01ed 0x112421749c1834a 0x27161d587fe9387 0x1fc24e3c4b10979)) (q (w 0x9d414b47f188da 0x11bc2df842e9393 0xd6c1ae8608885f 0x263e03a898e9397) (w 0xcdc1e1856f0bb5 0x21b24e6c5830666 0x9d4111486d84c2 0x152a4e8c1ef139f)))))) (q (q (q (q (q (w 0x26ca4e9c1e70702 0x163c4bc49d5875a 0x275e0f1854a92f3 0x22f61ee88bd126d) (w 0x22f23e1c3af0f85 0x12c428182dd0b22 0x276612a8298917b 0xc224edc0ab10f5)) (q (w 0x3641f1806906b6 0x277e03480f693bb 0xee24b5c40512d5 0xfbc3e449e18876) (w 0x12041f247c9817a 0x9b411649e3875a 0x279e09d816e93cb 0x1b8a4f4c3ad07c9))) (q (q (w 0x265425b49eb822a 0x26562b18573097a 0x178a4e2c0b71389 0x167c11649ed906a) (w 0x229e2cc88a693df 0x27c622785830785 0x27ce22786110f3d 0x128a403c59f100d)) (q (w 0x67c09c49f588b2 0xf9417382b093ef 0x20b2158c59b07c6 0x24f4112826f0136) (w 0x165426d49f98442 0xcbc20a831693f7 0x9e413d87b893fb 0x55e258815693ff)))) (q (q (q (w 0x255a45bc389116d 0x2bc31844eb89d6 0x97c28a4957815a 0x11241d687f09403) (w 0x93e12781008fe3 0x280e1c3838d063d 0x176c0d1824b0309 0x1b341074a058bbe)) (q (w 0x165c1d689408d9b 0x281e12781089283 0x1892504c2630b9d 0x84c0f781f3003a) (w 0xf8a505c3b7041e 0x55a506c0db07ea 0x64c2e941578a02 0x7341b4853c941f))) (q (q (w 0x98c507820c9423 0x89401f83d6941f 0xd1c1694a13818a 0x285e2308784942b) (w 0xf5250cc431101d 0x165421647c78f8e 0x2876099881a9437 0x143450fc2550bc5)) (q (w 0x12742a6829f0862 0x79c1c181151443 0x240625889009447 0x289629084590c11) (w 0x1834513c56f07d5 0x16b423085ee9453 0x28b621d87a09457 0xba2517c2f1092d))))) (q (q (q (q (w 0xcdc1874a3186c6 0x10242d44a33896e 0x238621c88e0946b 0x12aa51bc07b01ed) (w 0xc942224a3986b6 0x28f61b6849a9477 0x1f0a51fc2c10615 0xd044e047c3819e)) (q (w 0x249e2bf89268683 0x27124cec3a71339 0x162c3e449c1880a 0x1f0e1fc87c28b17) (w 0x27322fcc5870bf1 0x167c07247c9866a 0x2556006895481cb 0x234a46cc5b911b1))) (q (q (w 0x63c50048d38b2e 0x1b9e2b386e6938b 0x24ca48fc319123d 0x119c1ab493383be) (w 0x241e2ca890686af 0x137e26f856909c5 0x2442271c60f11b1 0x11843be48d9887e)) (q (w 0xd5e1b883569223 0x27362198439062d 0x18c4500c6ab0ab5 0xb2416380c30436) (w 0x86e1e983d50f06 0x176a520c6111051 0x16644764a4391b6 0x8fc120822091db)))) (q (q (q (w 0x21fe43f84ce948b 0x13320d6c1ad0356 0xe6c3724a47858e 0x134a372c3d305f2) (w 0x8bc3a14a498076 0x2405f4a4b8e66 0x1af42344a4d801a 0x10dc1dc4a4f8d02)) (q (w 0x18c430f8a51862e 0x30c0fb822494a7 0x10fc43a83b894ab 0x295e0d9853090eb) (w 0x2966310863b0161 0xb0c3d6834905fd 0x296e0c4812a8f5b 0x183252ec65d0255))) (q (q (w 0x28e42524a5f8a6a 0x298630788289473 0x2962531c43b092d 0xfaa532c0c3018a) (w 0x152a533c59708ea 0x25ba534c1a90366 0x11e4253496f8aa2 0x6344644a6b870e)) (q (w 0x173a536c5470a96 0xec0644a6f84c2 0xf8a538c2230442 0xf8a539c04b009e) (w 0xac253ac041008a 0x376005847701ba 0x29de2cd82dd084d 0x29e62d984650bdd))))))) (q (q (q (q (q (q (w 0xb4a53dc7970be1 0x119c3dc4a7d8d46 0xe2c18f4a7f88ca 0x184447643918722) (w 0x2a0e28c85da9503 0x15862b085730795 0x2a1624d83250931 0x53a543c0c107a9)) (q (w 0x1d0a544c62d0cde 0x1a0c35b4a8b8462 0x240251dca3b151b 0x255c18b490189fe) (w 0x2a463108634951f 0x2a4e094862d0cc9 0x2a5633b866b0299 0x17d254bc58d14c1))) (q (q (w 0xdf42a54a9988ce 0x2a7623085f49537 0x2452357c55b0d5e 0x2a7e14c829f04de) (w 0x2a861b782c305f1 0xebc2cf80df07c9 0x2a4215810081bf 0x36453a80f68203)) (q (w 0x29cc53a87bc9547 0x36c40347bd81b2 0x19fc3598440900f 0x83c00c8a928883) (w 0x6cc4134a73841a 0x10dc4ff87b9117e 0x29d6131825b087e 0xb1c16489570d55)))) (q (q (q (w 0x5fc0c1826a954b 0x1a260be8688954f 0x1aa2554c09b14b1 0x1832555c45f08b6) (w 0xcdc25142818502 0xa8c4154aad867a 0x2ac620283c4955f 0x202a559c2b50176)) (q (w 0x10ec1dd480b8276 0x2ade2308782956b 0x2ae6354869d05a5 0x88255dc6a70d51) (w 0x5140b74abd828a 0x2af60f78abc957f 0x21aa560c5110f71 0x18c453e486b828a))) (q (q (w 0x1394424822c94fb 0x22e425c48498b3a 0x2b0e1d2855a9173 0xf52562c5eb0ab5) (w 0x12441e4ac78186 0x20f2564c00d009a 0x20f6006804b008e 0x2b2e02680490519)) (q (w 0x19ca566c88d0441 0x89a567c669031e 0x97c14b4ad187a2 0x95c12e867c95a7) (w 0x175256bc9cd15ab 0x1f1256cc14511de 0x1a8a56dc3a70b3e 0x9843dc4add8c62))))) (q (q (q (q (w 0x2a46548805e95bf 0x1db616780c50ed9 0x172a570c6610ced 0x882571c5af086e) (w 0xf8a477c14511de 0x11645664ae581aa 0xf9c4a680f695cf 0x2ba60568624929b)) (q (w 0x9d456c8ad11599 0x19f436e4ad1828a 0x2bb602782ea95d7 0x1732577c1210419) (w 0xe741dc4af18b5a 0x2bd621a85a695e7 0x2bde1be8461092d 0xa5a57cc04905d5))) (q (q (w 0x48425f4afb83c6 0x2bfe015813895fb 0x832580c435092d 0x7d41104b0383e2) (w 0x118c29685ee960b 0x2c2621b8918960f 0x243a585c4cb02d9 0xfc407a4b0d84e2)) (q (w 0xd1c4b783d281eb 0x2c3e1c984a292df 0x2c4633b81430c4d 0x172a480c59b1201) (w 0x1732589c5af082a 0x145258ac5b104b6 0x77c14b4b17864e 0x151a58dc2611633)))) (q (q (q (w 0x2c7e2a58b1d831a 0x3ea590c4390939 0x19cc3344b23848e 0x2c9e192854c964b) (w 0x151a594c26d0531 0x2cae28785cb064a 0x2cb61a4834d05f1 0x19ea592cb25029d)) (q (w 0x1e4a597c27704e2 0x21d2598c5230f66 0x158c3e24875873a 0x2cd603180f69667) (w 0x134a59bc34f062d 0x153c2674b398276 0x295259ec1731677 0x3143134b3f828a))) (q (q (w 0x2d0e13786769683 0x1db25a2c9970ced 0x6dc267476d8296 0x1c3234b47835e) (w 0x14c4904b4994e2 0x2d2e21d85ce9243 0x15325a6c2a5077d 0xbcc1dc4b4f832a)) (q (w 0x269608a89a496a3 0x189a5a9c3f9146d 0xfc0b74b55815e 0x152a5abc2d30072) (w 0x2aa25acc3530692 0x1e141e98b5b807a 0x11f45404b5d873a 0x2d7e00e81709503)))))) (q (q (q (q (q (w 0x22525b0c34d07ad 0x187c1dc4b638c22 0x2d9e16783d696cb 0xc5c15484151231) (w 0xd444b4b698d2e 0x2dae0a382cf02de 0x1a5454ccb2f1531 0x29425b6c2a91096)) (q (w 0x156a528c6970552 0x1adc2214b6f8832 0xc5422146838d06 0x2dce50a83d296e3) (w 0x1aa2489c4371225 0x2a1424c83470866 0x2dd61ce849b07a6 0x542122c24503f1))) (q (q (w 0x2dde0b681710352 0x7e25bcc03f02d9 0x17ba5bdc12b02f6 0x2dfe2f18b7d8b56) (w 0x4ac0b7817902a1 0x29b25c0cb7714b6 0xcac1dc4b838a46 0x16d426585f0970b)) (q (w 0x2e2613a85f0970f 0x156a5c5c5b90e25 0x19945c045b78b6e 0x2e36311862d0cd2) (w 0x50c18b82a314f9 0x119413a8ad1044e 0x2e3e1ce83d7069a 0x2e460b68a5b02dd)))) (q (q (q (w 0x2e4e00b82f30c3d 0x9d453d84cb044d 0x188c53e86bd08d2 0x79c2a64a7b869a) (w 0x1cb45408734972b 0x1ee25cbc7290e66 0x1ee25ccc7e9069e 0x21d418b4b9b859a)) (q (w 0x2e7623284670b5a 0x17cc2fa8419166d 0x2e6259bc62d165e 0x2e663f48783036e) (w 0x165429a828b1131 0x2e861178702973f 0x29e416984c70ab5 0x110c5d1c3150832))) (q (q (w 0x1a3c34886990d6a 0xca430f82a9013e 0x2e025d2c3d3007a 0x19fc354865d0cd6) (w 0x18c40618b80974f 0xb1c18b86670ce2 0x2e025d4c2c305e6 0x212c17982c70436)) (q (w 0xc5c33886670b5a 0x745858ab88437 0xd3c10d82a5002e 0x2e4210dc4370fd2) (w 0x2e02585c55b043a 0x12bc355865d0ce2 0xbcc163855b1757 0x1f443128ba5013e))))) (q (q (q (q (w 0x2e925d6c3d3007a 0xca45d684191752 0xe743c283d3007a 0x5445d18b9a974b) (w 0x19cc33486770cea 0x2b444ad85f48ceb 0x2454350867504ea 0x5b40d488ff03b2)) (q (w 0xa9400b801d02e2 0xf41948ba50006 0x86c3c2839d07a6 0xe741e9803d0652) (w 0x2e845cb421b8f0a 0xf430f80c30ceb 0x10645d3495b8652 0x2e3404f8bab0ab6))) (q (q (w 0x199420c8b0a972f 0x18b418b8b0b8d56 0xb1c5cb80c30c62 0xe744ad82c305e6) (w 0x31a4adc03d0652 0x1a843564b9b8c5e 0xc5420c82d30ab6 0x740f181709747)) (q (w 0x1e144ad8ba5802e 0x256e10d839d07a6 0x5e40d7812b02d5 0x171c48a829704fa) (w 0x12bc333855b0b62 0x1a3c34b86950d0e 0x187c15482cd013e 0x1a1e01e83291096)))) (q (q (q (w 0xb0c17982c7172d 0xca41ce8ba50d0e 0x187a343c437007a 0x2e4c16381451076) (w 0xa94161882a9077 0xd1c1a789d6974f 0x20ec5d38ab91753 0x256c21b86870186)) (q (w 0xeec1de83290436 0x1e141ce83d3007a 0x18c43168b0a8437 0x2e4c1ce82a5174e) (w 0xca401e80c31076 0x256e3188b368d0f 0x31a121c2430ab5 0x2734425864b0006))) (q (q (w 0xbcc3438b969617 0xe743be82a50586 0x2c2a343c03d0652 0x2d7a585c4330652) (w 0xc41d4b37802e 0x2ea44258ab91616 0xf4c01e83290d0e 0x86c2198785073a)) (q (w 0x86e1ce83bb077a 0x5c2343c0131209 0x78c482c0130032 0x86c5aecb5d16bf) (w 0x2e5e5cd89149727 0x189401e809b120a 0x2ea61018b929737 0xf4c5d6c03d0c49))))))))) (q (q (q (q (q (q (q (q (w 0x19da5d7c785073a 0x97410941d383a6 0xa3c4464bb18246 0x74108821302e2) (w 0x2bc5744bb3802e 0xca45d9895a95d3 0x27224adc3bd1762 0x18b433b891504ba)) (q (w 0xf45cd4bb38c4e 0x8ea5cdc8ff0136 0x168410d8b9b042e 0x1e141ce83d31752) (w 0xd3c2d983169737 0x19f45d4c5f50be6 0x1a0a147c1d1051e 0x17cc2fa85b3069e))) (q (q (w 0xb1c0a8816e976b 0x1a5433582a905e6 0x2ed413b8b2f0cee 0xa3e47f8151851e) (w 0x13045d382790fdd 0x30c0da81230c3e 0x1e141e9803d03de 0xe741dd83bd0652)) (q (w 0x7cc0a8820e8fdf 0x1fbc47f8bb112b6 0x17143c283d3007a 0xe741dd83bd0652) (w 0x544001895a82a3 0xe741e9803d0776 0x4f45d941518f0a 0xf4c01e88ff10a2)))) (q (q (q (w 0x2b40578785073a 0x2e6c0a88ae91736 0x1e141ce83d3007a 0x2e3600d8b8c82a3) (w 0x1fbe0da81250fdd 0x2dda5d9c52b0be9 0x18925dac2f3058e 0x23f25dbc03d015e)) (q (w 0x48c26048fd84f2 0x146425f44c183de 0x2b40578bae9773 0xf4c01e828e9777) (w 0xeec1de83290f0a 0x2e62147c20f073a 0x83c147843704b6 0x4940918baf03e6))) (q (q (w 0xeec1de832907a6 0x7cc4ad428f873a 0xf4147895b8422 0xe741dd878507a6) (w 0xe741e9803d15d2 0x9ec33b428f8f0a 0x1425ccc78304c6 0x2e643884bbd8102)) (q (w 0x189c47e84c1041a 0x7bc06187ef015e 0xf40a88b9b051e 0x5461ce878507a6) (w 0x212a147c1dd0cf9 0x17ca260c77f0efa 0x17d25ccc5b5047e 0x23ac0b78b2f0366))))) (q (q (q (q (w 0x2ae435287b905e6 0x23ae5cc84390866 0x23ac1a782c316d9 0x2ebc0f9820f0982) (w 0xf4c01e81250246 0x10e421983bd0f0a 0xeec4ad839d0776 0x1e141ce83d3007a)) (q (w 0xe741e9803d15d2 0x2bdc53e44c18f0a 0x17d45d4834f0872 0x2bc4ab8275157a) (w 0x2e6c26080c30fde 0x1e141ce83d3007a 0x494312415182a2 0x2e5c0b844c1807a))) (q (q (w 0x8440f88bad002e 0xef4260c03d0982 0x1fbe3c2839d07a6 0xbcc1788a6902dd) (w 0x1b4c4e2854891d7 0x2e8c15484c70d2a 0xe7420c855b11d6 0xaa2369c1d10652)) (q (w 0x1adc33f86930586 0x1ade19484430d66 0x1a9c34882c70551 0x1064369855b0cee) (w 0xe7412b825f0d6e 0x2aea369c1230652 0x12ba475c2c3058e 0xaa4425868f059a)))) (q (q (q (w 0x1adc2e3855b11d6 0x1a942db495b8652 0x156a4e2c2c311d6 0x1b4c1074abb8d5a) (w 0x1fbc00181f30422 0xf4c01e83bb077a 0x86e10d8785073a 0x19da369c5990459)) (q (w 0x14523f7c1dd03aa 0x10dc3544b6d865e 0x76c0e94437887e 0x6a4548816c83a7) (w 0x74e313867703a6 0x2e320edc25b1605 0x2dc2581c2c705e6 0x26c5db4b718622))) (q (q (w 0x2e5e5dd821a971b 0x86a5cdc09b0c49 0x2dba10dcb9716ba 0xef41948ba70d5a) (w 0xb1c1ce81ef0776 0x209c0b3830096bb 0x1b24221826f064a 0xe74552855b0832)) (q (w 0x10661db86bb03de 0x2dbe0b5813d0ced 0xeec1de83290c3d 0x2e8e0a289f8972f) (w 0x2d961888b7116c9 0x2ea605781250369 0x18b41ce8b5d172d 0xbcc4634b5d9752)))))) (q (q (q (q (q (w 0x10640f183b9052e 0x2ea4318839d0416 0x106606180c516ba 0x97412b891516dd) (w 0xc5a463c1ef041a 0x244c21b85d3170a 0xe74463820b0832 0x2ea431686270c62)) (q (w 0xb0c06180c516ba 0x2dbe0b388268833 0x2d9631886bb16c9 0x29f40f781231745) (w 0x74a5c2c39d16ca 0x5ac106818b148a 0x2d9453e8145170a 0x19da0e9c39d03de))) (q (q (w 0x156c14b824904e6 0x2e8c08b86ad03c2 0x231c12f8123153e 0x174a124c65703de) (w 0xe741244a458656 0x10640e986270c5a 0x3140618ba916ba 0x106610f829683a7)) (q (w 0x2e4a54fc5530b95 0x5443c283d303a6 0x27120e9c39d0436 0x10cc505820504ae) (w 0xbc41518171092e 0xe741e9803d05e6 0xef44ab89cc840b 0x1e1401e82050772)))) (q (q (q (w 0x8161ce83d30586 0x83a10dca2f0771 0x2e9c0f989c50486 0xef4121c39d11d6) (w 0x10cc21c89cd12ae 0x812517c2c3073a 0x10ec10d420583c6 0x8161ce83d3040a)) (q (w 0x95c14884af0d5d 0x83c24d868f0d26 0x1dfc1a3834f0552 0x1304585800303e6) (w 0x1e141ce83d3007a 0x86e1db84390866 0x86c01e80c316b9 0x8141ce83d30f0a))) (q (q (w 0x82c20c421b876e 0x189454888c702de 0x18b43138b75022a 0xf4c01e809b015e) (w 0x8140f18785073a 0x86e1ce821b077a 0x2bc30f8323092d 0x86c1dd83b90136)) (q (w 0x1e141ce83d3007a 0x86e0a881d3040a 0x255c1a3832314a1 0xeec1dc8497015e) (w 0xf4102821b0876 0x5441ce878507a6 0x90a0a8cb9303a6 0xb245d341d38592))))) (q (q (q (q (w 0x23b439e42058546 0x90e01c8b788437 0xf5c01d803502d9 0x78408b42438486) (w 0x82c59782970532 0x124434141e18246 0x2ec419488c90a9a 0x2d641dd83bd12ea)) (q (w 0xcac2a6441983c6 0x1a4e42583230983 0x1abe341832f164d 0x1c0a10dc21b0ee1) (w 0x86e10d87131502 0x27de25f802713ed 0x86c38586110e25 0x1054357421b88b2))) (q (q (w 0x86c38846af96b2 0x231426083168437 0x153419588c88983 0x48c105829f092a) (w 0x2d6426089570486 0x116c1ce841903c6 0xa7c1058242918b 0xee44e6849312ae)) (q (w 0x10640f18b59118a 0x97414b48c5873a 0x15342f6832b1192 0x29460f18b5913ae) (w 0x196c4ab81e10485 0x294419183170d4a 0x1abc10d83b908ca 0x78c5ac8419118a)))) (q (q (q (w 0x5ba10dc151073a 0x15c17f441980a6 0xf5c061862094a3 0xca422186b70d66) (w 0x2c2e06180a28d6f 0x74c593c0c307ad 0x1184555884b0c4e 0x25d419486b708be)) (q (w 0x284c5d483bb077a 0xbfa0e9c39d03de 0xd245b2826f16de 0x1b1c23486c9069a) (w 0x1aac2ad81e1083a 0x255c46381231746 0x188432986270c5a 0x7bc50981d3015a))) (q (q (w 0x134a0e9cba9073a 0x7860a28abd0bda 0x54235bc5eb1401 0x544462821b03a6) (w 0x86e5ac831683a7 0x2ec4367863103a2 0x83c0f98213024a 0x15c48a813e918b)) (q (w 0x4fe42586a50f72 0x231e1a4835313ad 0x4940f888c5027e 0x97c5d88213041e) (w 0x11a42d384d2827f 0x1ee435386bd0282 0xbfa462c6a90d02 0x1aac15484d302ce))))))) (q (q (q (q (q (q (w 0x10fc09f41678d2e 0xe741de89750776 0x18945da83d6827f 0xedc2e8832b0c3e) (w 0x188c33482070aa6 0x2bc1ce82090486 0x18945b04207815a 0xe741218627086e)) (q (w 0xee42e8c0ad015e 0x4fc1ce8209040e 0x174c195821a840f 0x97c47a89151226) (w 0x86e20e855a8413 0x2bc4ab862d0411 0x2d7609f83b7015a 0x12bc2ad85b10fdd))) (q (q (w 0x134c154868f0d22 0xd401d82ff02de 0xd341a4835307ae 0x29141ce80af149e) (w 0x90c105880f1226 0xe7410383b716ba 0x81e0a881d3027e 0xb243f7c05710d1)) (q (w 0x116c2e9832b1096 0x90c105820708be 0x4fc05783b716ba 0x81e1ce815103a6) (w 0x2d761a680c707ad 0x255c00383170c8e 0x1e05680af073a 0x2d96164805705f9)))) (q (q (q (w 0x78c14b8b2f08d1 0x10ec35286810d7a 0x231c5b7c43f082a 0xee42e881230416) (w 0x74c0a8813f040e 0x18c40b3413f873a 0x2314061834906a6 0x171c4ad855b07ae)) (q (w 0x10ec21f812304b6 0xef40da8975041e 0x7bc5098ba90776 0x10ec1244167873a) (w 0x59c05686270c5a 0x2ea41ce81ef1426 0x81c10483b8840f 0x59c05689570c5a))) (q (q (w 0x284c5d481d302a2 0x4fe09f839d03de 0xf5c45482f31701 0xaa4318809f02cf) (w 0x11a45c383d683a7 0x1a0435e8645018e 0x5b4352866f16ee 0x81c2498298840f)) (q (w 0x5c0fc82450482 0x1a3c0e98003003a 0x19fc18b86650cde 0xef419489750d4a) (w 0x2dda0fcc39d0776 0x191c00e801703fa 0x133404f80c70c4a 0x7e41a6835307ae))))) (q (q (q (q (w 0x27e1ce83bd0aae 0x29420fcc66516f5 0x1a94154834d0692 0x412181f90d2a) (w 0x25d4194809f000a 0x5441ce83bb077a 0xca4527409f827e 0x7f60f186ae83f3)) (q (w 0x243a0fcc8c703f1 0x76448a84cb165e 0x2ddc0b8816d07ae 0xc00e8017018e) (w 0x148c55d40c78cde 0x64c0b842078bd2 0x275c2a482f71192 0x212c35281e3040e))) (q (q (w 0x1a943408645018e 0x25d404f81f908ce 0xeec1de832902a2 0x1a54332409f873a) (w 0xec17f8b910552 0xd341a483d7006a 0xec1eb40c78002 0x199416480571722)) (q (w 0x406386a51096 0x25d4194809f03f3 0x5441ce83bb077a 0xa2445a409f827e) (w 0x16e42cc820794da 0x2882104c7350e52 0x161438985b903c6 0x124424984390412)))) (q (q (q (w 0x117c22c839d0776 0x27c2308a4b08b6 0x59a04fc13f02a2 0x59e04d86650cde) (w 0xe743128b0307ad 0x1a940b382098036 0xe7400d82a303f2 0x82e482869302cf)) (q (w 0x78c10586af0771 0x6c0b3884a848b 0x11941ce82448493 0x4fc0a8867508ce) (w 0x82c1dc4245813e 0x14844eb81e30922 0x16e42cc82890c1a 0x11641ce87350e52))) (q (q (w 0x2e8422d846108be 0x54404f82451496 0x231c527409f827e 0x91606188ca8417) (w 0x7e418b8ba50c61 0x82c13a824508ce 0x7dc562824485ef 0xb4c10e83d68b8f)) (q (w 0x74152801702da 0x1ab42e3855b0c62 0x5b210ec467073a 0x2954318801d002e) (w 0xca44ba82f682db 0xbde1ce83bb077a 0x17460f1890514b1 0x2e422f4c0130601)))))) (q (q (q (q (q (w 0x191e0a186258072 0x3140a1862507ad 0x4e2312c65f0c46 0x168411d46758a32) (w 0x1abe04f8693842e 0xb4a45ac1e30a99 0x191c0b68699028a 0x2da415486670d1e)) (q (w 0x9b450d46478626 0x18442e882450e1a 0xe7445482c90b72 0x5c42868afc9197) (w 0x12c44adc1e30a9a 0x1daa510c7771437 0xbcc51088cb1436 0xf4432382f11152))) (q (q (w 0x6c1508585073a 0x286e04d85d09197 0x14842ab87d50c11 0x28860a287af09a2) (w 0x12fc25d84b10a15 0xf5c0628a1a9497 0x5441ce88cb1437 0xa8c16948cb827e)) (q (w 0x29541eb8145149e 0x189434f80050186 0x232c23486bd0d82 0x6c09f8151073a) (w 0x2946224831e9197 0x231c4654abb88a2 0x54409f809f05ee 0x7f41dc46af8d5e)))) (q (q (q (w 0x544357839d03fb 0x89c0a186308d5f 0x299413a8245171e 0x50c2e848cb8036) (w 0x1742562c275044e 0x9d41228ac5018a 0xbcc4ad45d185ee 0x1af4234864705e2)) (q (w 0x1ccc2c4839d0c4a 0x1d42312c4b10542 0x13fc29089d705e2 0x295409d84e109ca) (w 0x1dec2ca84b10c4a 0x191c53d46258582 0x51416788a914aa 0xe741e886250eea))) (q (q (w 0x1744357839d1436 0x4fc04f82f70036 0x7f40a888c702a2 0x2c20fec151073a) (w 0x296217bca550d0e 0x63c46845d18036 0x18fc331812a8c4b 0x1abe0c9812a8c8f)) (q (w 0x12bc2ad82410cf1 0x244c357865d0cc6 0x27c124841d1626 0x31c12180050036) (w 0xe740b28151027e 0x156c1798baa8cf3 0x82404d809d07ae 0x6c0b2813f073a))))) (q (q (q (q (w 0x1a3c257855a8413 0x82452982a9013a 0x5441ce8249083a 0x6c0b2809f027e) (w 0x2e6c5b042098cf2 0x6c0a886790412 0x2e42104c39d02ca 0x12be1eb803b006a)) (q (w 0x19e61218a5b16ae 0x19e45cd82d307ad 0x1af4360865f0d3e 0xa8c195884f08d2) (w 0xe7410483110626 0x59404f813f02a2 0x12ba104c01b076e 0x18fc33f8663069a))) (q (q (w 0x1400080b10c76 0x23ac4bd8a4e895f 0xf5c04e834d1572 0x2d7233ccb9b14b2) (w 0x19a433786810c5e 0xc009801916ee 0x153233cc4af0cf2 0x1a7e2a3853103aa)) (q (w 0x7d448281dd14fd 0x4f42e3855b14b2 0x190c17b86a70286 0x2e742d6843f086e) (w 0x5940a8813f073a 0x22a404d80b08b8f 0x6c18b884b0c86 0x2dac3318a5a918f)))) (q (q (q (w 0x2c452c863f0486 0x18fe0b2813f073a 0xd340638b9b07ad 0x51410e40c78622) (w 0x2ae210ec16d0d3a 0xe740fc82051076 0x198e0b2813f02a2 0x10dc35281f90439)) (q (w 0x119409f839d173a 0x16b40b2815108ce 0x5045ab421d887e 0x18d433986990d3b) (w 0x2e6c02f83d70c6e 0x20ee121816b02e2 0x17c1eb869d02dd 0x190405880050136))) (q (q (w 0x199434c862b0c72 0xa5441d812b0cba 0x12742e9811504c2 0x9240b383230656) (w 0x54422d845f027e 0x6c0b2843b11ea 0x18fa02fc39d13c2 0x50c2e84167967e)) (q (w 0x174a0a1c245044e 0xbcc13081710d5e 0x212c3dc8661122a 0x116c22f8aab0d4a) (w 0xa442e9424991ea 0x924191832b093a 0x29941eb814304e6 0x10ec4f0801b00be)))))))) (q (q (q (q (q (q (q (w 0x59409f8151073a 0x4ac0a0816a80bf 0x24542e982610ce6 0x1af4361832b0cbe) (w 0x5441048469149e 0x6c47a805f027e 0x4ae1ce81650772 0x1412186470161)) (q (w 0x1abc0e8816a8487 0x2da426486670cfa 0x29bc1eb88a90ab6 0x1074589809b013a) (w 0x824095863f0626 0x23d402f813f02a2 0xe740b283b90036 0xe741dc801b018e))) (q (q (w 0x31e0b2813f02a2 0x4ae1eb834d149d 0x17c09f839d1552 0x10fc0b28151082a) (w 0x105421f84af16be 0x4fc0a8839d018e 0x87c0b540c782ca 0x1a9c10d84688413)) (q (w 0x4f40be86770d82 0x90c52c809d14aa 0x5f653283d7069a 0x244c2e9832b149d) (w 0x23d402f817d04c2 0x29941eb834d02ce 0x31c09f83b90036 0x59e0b28151073a)))) (q (q (q (w 0x4fc1ce8a650255 0x54420a80c700be 0x2d7c0b3843f02ca 0x22fc4368b2e818f) (w 0x2741eb855b098e 0x1a94257863f1552 0x16b443a867908ce 0xe7409f846500be)) (q (w 0x2d7c0b28151018e 0x2b442e383b880bf 0x31c233805f1196 0x59409f8151073a) (w 0x31e08b829e80bf 0x28b40a889750415 0xe7402f83bb087e 0x2e941de412b82ca))) (q (q (w 0x23120b3c39d00be 0x45a0bec25904c2 0x64c14f817100b6 0x5f45b785cd03b2) (w 0x1a440e9855b11d6 0x212c33386710cb6 0x119c2d68b9d0d52 0x4fc0fc81670256)) (q (w 0x28b40a88975077a 0xe7402f83bb087e 0x9cc33d412b82ca 0xef410e820a82cf) (w 0xeec21f8a2d12ea 0x54402f812b073a 0x2744e2405f82ca 0xf5c230884b0cc6))))) (q (q (q (q (w 0x6c532814304de 0x117c1ce83bb0772 0x4fc0fe815108b6 0x4ae0b2805f013e) (w 0x4ac191832b1169 0x29b2095c39d0772 0x1a9436d814514ae 0xef40fc816c8287)) (q (w 0x2734321814305ee 0x116c09584910872 0x27c0fe845f08c2 0x4fc0a8839d00be) (w 0xd40b7405f82ca 0x7bc509409f8076 0x29ca09fc9570257 0x6242604143941e))) (q (q (w 0x4ac106895714e6 0x2b402f839d03de 0x52429384d282a3 0x11a20b6caa50d5a) (w 0x6120bec3110626 0x281c08741d38516 0x4fa044c0d10112 0x314478413f873a)) (q (w 0x9cc122829d0c4e 0x7e6479867a83b3 0x4ac05681ef0285 0x23d40fc414384be) (w 0x154c57784ba83f3 0x7e20fec5cf0a1a 0x231c0a741d983b2 0x141228a5504e6)))) (q (q (q (w 0x2aac31e866b0162 0x7e600d845b08be 0x2aac1068a0f132d 0x174c2e7832b0aa6) (w 0x82e392871504be 0x174a10dc13f03f1 0x1ca43a1821d84be 0x174c14887968487)) (q (w 0x1ccc532824990ea 0xe741dc832b0036 0xa44532879685e7 0xcac43a849d0ba6) (w 0x1f7c39281f90646 0xee400d8203046a 0xcac12441f9873a 0x832124c39d0772))) (q (q (w 0x173c09482f78aa6 0x1d0c121825f0a22 0x7e210dc21b0e52 0x86a0fcc7a100be) (w 0x17c55583170cc2 0xee400d845b08be 0x86e0fc87a1073a 0x4fc260829502a1)) (q (w 0x127412182f302a3 0x7e410d83230656 0xe741dc845b08be 0x8c4105421b8f42) (w 0xee400d821b03f2 0x7e602f839d0f42 0xfc3158273044d 0x82e0588a590c76)))))) (q (q (q (q (q (w 0x9cc264867d0d55 0x2741228a550ab6 0x29bc53283d70416 0x762105ca4f083a) (w 0x11a412486bf0d86 0xc4c188801b14ca 0xf5a0ecc39d0772 0xee400d834d14ca)) (q (w 0x82e10587a1073a 0x80c0fc805f0fbe 0x1e841ce83b90036 0x15d425e421b91ea) (w 0x16242848255042a 0x1cdc2e98717025e 0x86c151832b03b2 0x2ac10181f900be))) (q (q (w 0xe741dc82a10f42 0x86e28089c6825f 0x17c09782350e49 0x1334280873e825f) (w 0x293c1a683530976 0x154c2a7820d0242 0x97c28685cf1226 0x17c38b87290486)) (q (w 0x4bc1dc82a103f2 0x50c1dd4249873a 0x9241058143873a 0xee400d81f900be) (w 0x82e47a839d0776 0xcac121821d03b1 0xee41dd81f90416 0x28da097c39d025e)))) (q (q (q (w 0x62414b41d98816 0x53a105c20d14e6 0x89413982438992 0x45a124c3d10446) (w 0x6240c9829f07b6 0xbce0f7820d14e6 0x12be12b825d0cf5 0x8bc097c12f0e21)) (q (w 0x131e17b85ce8983 0x1c8427f82ff0e31 0xf5c26684bb006a 0xd341a483530242) (w 0x154c2a78a4f041a 0xcac2e78913000e 0x1c5410e825f0a1a 0xee426082a1042e))) (q (q (w 0x7e409787a1073a 0x1c44097823100be 0x92413785b6800f 0x1404e824507ae) (w 0x1bfa04ec0b114ca 0x43a058c23500be 0xa2c4c4412f9422 0x16541458a5e83f3)) (q (w 0x183423581d28493 0x19ac09f809c8983 0x2aac35283170c7a 0x27622d845f073a) (w 0x27419181510939 0x117c22d87030e02 0x6c00385c500be 0xe7405883bb0772))))) (q (q (q (q (w 0x1eb40f3805c800f 0x1c0204ec05f16b2 0x46c38540b18162 0x95c12e867682a3) (w 0x10742ad816d05e6 0x189c02f809d149e 0x7bc09f86c702fa 0x18b431086530c6a)) (q (w 0x187c056839d0256 0x4ac05686c702fa 0x1c38180b1027e 0xe741dd83b90036) (w 0x27608c86ea800f 0x17c0b6c2170fc5 0x1b8c3754007800e 0x1f4a0bec113023e))) (q (q (w 0x10ec38542f38b02 0x2c8c585441d800e 0xef400e8627048a 0x4ac0f7813f0422) (w 0x1c0c2dbc651073a 0x117c4e684390d52 0x171e0588007082a 0x166438885b9040d)) (q (w 0x117c24884390b8e 0x1074003841508b2 0x1c7c118873c840f 0xef22e3c20700be) (w 0x11a419486c712ae 0x1ad2234c415149e 0x11a45b886bb0b6e 0x11a61ce812b082a)))) (q (q (q (w 0x1c20e82070b8e 0x197409442078162 0x16de2058b0e883b 0x1c5a2e3c05f0fc5) (w 0x174602f87251502 0x54434981d90e09 0x282c06080ab165a 0xd3412f83d710f6)) (q (w 0x1c20a843f149e 0x4ac103848f0406 0x174e05885c7073a 0x11a2121c2430ab5) (w 0x81c24780070ba6 0x612003c0b10b8e 0x1c4a103c28504fe 0x14241854007800e))) (q (q (w 0x11a61b1860284ff 0x28ba2e9c01d172d 0x174c0da46398876 0xbc430f463d877a) (w 0xee404d801b0646 0xf4c01e87a1092e 0x142178c785073a 0x1c02043c153010e)) (q (w 0x18fe37f8153846a 0x75c149814f104d 0x45443846478a96 0xd1c1a786468ca3) (w 0x27345ba86690efe 0x2bc4ab86270c46 0x18e42e380c30c7a 0xf4c01e82f10162))))))) (q (q (q (q (q (q (w 0x1c02f839d0f0a 0x120c245831e85e3 0x1ec205827e8c73 0x741028b9684ff) (w 0x83c10983bd03e6 0x31a102c913073a 0x1840c88189011e 0xd1c1a882c314e6)) (q (w 0x7bc0a1820d086e 0x189c31b865515d2 0x81404d80af0c46 0x174c108414384be) (w 0x95c33d4191877a 0xbc4385420594e6 0xbce12a82f286a3 0x1baa0abc1570ee9))) (q (q (w 0x23c08b463d823e 0xf402f8142811f 0x295c13988268287 0x9bc41346478a62) (w 0xa72329c14f0cf6 0x209c32981170352 0x2194136818713a6 0x1c343238595085a)) (q (w 0x11f416382c303f2 0x1c4438285b90c22 0x2e340a886ff03b2 0x18b436e86550cd2) (w 0x2b405789570c46 0xf4060805f0156 0x1e141ce83d30286 0xbc40588351000e)))) (q (q (q (w 0x7e62e982128353 0xe741e981430ba1 0x2c41a880070f0a 0x11bc18f45d185e2) (w 0x102c53584a50fce 0x10c454587050c22 0x1d0a2e9c39d0776 0xbcc505415782ae)) (q (w 0x174c16381570862 0xef41dd803d0582 0x50c0a885d1073a 0xd44003878507a6) (w 0x2c41ce81a905e2 0x7412e8a928287 0x7bc06181b5041e 0xf40d483bd0286))) (q (q (w 0xe74058878507a6 0x152a003c00700be 0x75c14e41438a4e 0x1c389415784e6) (w 0x6a60618190800f 0x90a178c1af029d 0x88c11285eb04f6 0xbce0d9814e8487)) (q (w 0xbf21a8c40b13bd 0x174615283bd0026 0x17a22e9c2a5155d 0xa9c16983bd06f2) (w 0x19bc34086230d42 0x132c0d9814f0cd2 0x17d456685b3069e 0x17c13a87d10186))))) (q (q (q (q (w 0x1e141ce83d3007a 0x64c10642a7800e 0x17c42a182968bd3 0x17341ef8b2f0a87) (w 0xa5a1efc5ad04be 0x14ac2a4464791d2 0x198e19486828ca7 0x1c233846508c2)) (q (w 0x2bc31384368ccf 0x19e61de83b9015a 0x1ada349c1930a99 0xb1c12182230ce2) (w 0x1a660f7839d07a2 0xc5c34ec32505f1 0x174406186310ba6 0x4ac02f869907ae))) (q (q (w 0x119405885c7073a 0xb4a2e8c00708ce 0x17ac350855b0992 0x90c11282230cde) (w 0xa72121c46707a2 0x9d442c81b1011e 0x82c12e8204811f 0x18d4030808f811e)) (q (w 0x18b419283310cae 0x2bc34186270c42 0x7bc13a83bd0cf2 0x199c53a8a0a840b) (w 0x30c2338465040a 0x4ac2e8824307ae 0x2c402f800703de 0x17d2102c5c7073a)))) (q (q (q (w 0x812121c82705e6 0x171c153800708c2 0x7bc13a808e840b 0xc5c030832d0646) (w 0x118423284670ba6 0x4fc1dc800700be 0x18d431386570c5a 0x2b409580af0c42)) (q (w 0x171c1ce82050776 0x1e2e382a70162 0x210a02fc4d709b9 0x1ec2030c0130036) (w 0x4b440d408f8c1e 0x81608a885c8163 0x252a153c47b063d 0x148c3d942f381fa))) (q (q (w 0xcb601f8a7c864b 0x22a2198c50f1581 0x9d44ac44c9873a 0x171e5348a8889af) (w 0x17462a6834b0a91 0xf4a29cc5390c19 0x191a2f5c2cd08ce 0x21e44a1463584ee)) (q (w 0x75c329464784be 0xc3c1ac82ec8ca7 0x148426f46578616 0x43c508860c8ccf) (w 0x1a6600e87f28cf3 0x291a356ca4915d1 0xd3419646b58a9e 0xe741eb8785044a)))))) (q (q (q (q (q (w 0x1ade21d87f8865b 0x8b235dcb73092d 0xd7445d4285850a 0x1afe0a5882c8d7b) (w 0x5ca333c2c10ccd 0xef42e984650b66 0x17ac45480c50186 0x142444845eb873a)) (q (w 0x3ec326865c8d83 0x97412b81290866 0xeec00180c30146 0x7bc0c8820f0422) (w 0x97409440a3873a 0x6a207dc20f0422 0x132c121464d818a 0x90e42888410bea))) (q (q (w 0x2a62265c65f0c6d 0x198c22185290d72 0x12944a48a508887 0x59e13781668cbf) (w 0x86a0fcc1f90fe5 0x1cfa331c1210542 0xde434146b98466 0x1b0e4b1870c8d07)) (q (w 0x3140f7839d0321 0x2742363ca170186 0x2b3c0a7464d8c9a 0x1b8e0628b668db7) (w 0xb1c0f0c1e107a5 0x140c20785a88f2f 0xda414647ad8b1e 0xf72146c53706ce)))) (q (q (q (w 0x71c0e581cd1032 0x1eb439b41cd8a7e 0xd9c44a47b18e7e 0x177a302c5b90c0a) (w 0x244439647b391b6 0x1df439747f38e5e 0x73614681cc9037 0x28d2416ca31126d)) (q (w 0x10244c0483b8a06 0x212e28b8a429083 0x10a623884291385 0x4e242ec40f0e31) (w 0x3141ea419d833a 0x12dc33a84bc90cb 0x4dc25e46758b02 0x12c2704871856e))) (q (q (w 0x1aec4ab86a290eb 0x1c6235dc39d0776 0x13dc37f489189ee 0x231627b8726912b) (w 0x1c82463c53509b9 0x4c410d48cb89ee 0x17c27048d1856e 0x41c23881fa80bf)) (q (w 0x11ec4c84107821e 0x1fac33181b483f7 0x61443b88c68cc7 0xabc42248778b2a) (w 0x22e40cb84b8908b 0x199e09d8666832f 0x17cc2f782710b4d 0x74e14181d2918f))))) (q (q (q (q (w 0x177a0e1c1c31031 0x304401428396fa 0x226629e88989033 0x7aa41dc58f1075) (w 0x6fe04c8091037e 0x27ac06088030dd9 0x236e38b8275142e 0x1634382857b1305)) (q (w 0x2af2475c8930e26 0xf440f48f184ea 0x252e1ce81f91227 0x255e2ed856d1171) (w 0x1ece1ce82550f65 0xe743d9894b07a9 0x1eca4a5c4610af6 0x7cc10787b38af6))) (q (q (w 0x103c2d485671296 0x1cda4a5c5070af6 0x252c363895b8466 0x252e0f9820e8d8f) (w 0x1eca4b1c2770d9d 0xe740fc47b38ace 0xb3e16783d283f3 0x1ae616788650d71)) (q (w 0xe7435c894b03f1 0x141c2d4899f0f66 0x46c32f41f98af6 0x11640f189c90e7a) (w 0x164c42587b303f2 0xe7428385a90ace 0x6a20fcc6c70af6 0x7bc32641a990ca)))) (q (q (w 0x7e411987370c9b 0x23ac363839d0f3a 0x2524214831e83f3 0x159c2b5884b0236) (w 0x1c6438f84091082 0x15ec1ce86c703f2 0x2ba41ea41f991d6 0xf52214c461073a)) (q (w 0xe7410b84291226 0xb3c214465f88c2 0xb3e230839d0f62 0x27407b80790dd5) (w 0x285c4f580c1081e 0x15ec32f82cf04ea 0x2cf8156 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(16,9408961004756541432034),(17,8560262142083443769477),(18,66800826099900788803485832),(20,136905171460193),(47,76775866388575340004229286),(48,468427692459597829),(56,7969916788280344584325),(67,7305698876042572267655),(68,8191336267255999774855),(69,549707644132965457773498335366),(71,9408979025203170083004),(73,62871669684270893737582734),(74,495453140528291910),(78,1318928),(79,468400752277250055),(81,1967609158813377932975319208329222),(83,100067639189659),(88,1139538264241578153),(99,1297089473267761168),(102,12282159236),(110,1040455223477985427),(111,999917878961954963),(112,14429642884),(114,7969961830873688367239),(115,4649007398023202455628),(117,1153058410315186389),(122,8302025743298780012704),(125,10773137257317103992836),(128,14161494171),(131,68009087940328049544970382),(134,67103426624814251081130126),(149,391858251249393671),(151,8818579617206003564694),(159,15089828512194930057237),(161,468430991464464431),(168,1319008),(169,1384500),(170,4058752127208035762198),(171,3691372576),(179,222105577119788),(182,1499176),(185,69827176489054),(190,15100813374),(200,210474592314386611514491682822),(203,73753182904654541010378920),(206,851279296895164548),(212,15620193730582871516342236734183104532),(214,3837386668333064380454),(216,30239925592079),(218,30240126828564),(221,9003056067342384013476),(223,62870489056614781230874760),(225,5152286701149998079791508632027278),(228,67102983767830900373586054),(230,5152348605708929533719625082339478),(233,17114325164),(236,8301940149613870891156),(237,68723436593188),(240,2576123542324983460817662684602409),(252,42540427931291950681692713500597985300),(253,77379554463060768196919446),(254,70124929224335269256724533),(255,75566940623001156505264275),(258,53332488560657),(259,12819292332),(260,31434395847458016482066455),(261,18740564052033868079972358),(269,1099005315826131108),(270,68726725247029),(277,105014636109975),(289,400193166961083209151281371255537974706182),(290,47832917008403),(292,1148555359436914863),(295,119859586490514),(296,118211795779765),(297,9076897086833086128283),(306,4575067281746565644332),(319,1013420430366113961),(320,77078245480485829779841196),(321,633901773675207329294551203934),(322,9076622340865188479126),(323,572014334193565744),(326,76775608129641511350698134),(327,1842004136720449577),(333,34088887255057),(339,123710025187532),(344,8523395679932774531204),(359,348491185613225366143008672316464640204821),(360,12027664488512367419431),(376,10847144917140509089798),(377,68010157747885589478375558),(379,67623992074276),(395,224306412503116),(402,572024779621326918),(406,2069021206831636285093404989341700),(408,4612176960270029504558),(415,9335065929974743072916),(416,16913375373),(424,8301940144665397461127),(426,38387453479846891496267846),(427,69824827482185),(447,436900845800652817),(456,123709689569425),(458,73753035303679256004509896),(482,990910679573102740),(486,5192923331459341326499108607402132),(493,544994933439070225),(494,136904701427878),(495,222109872660533),(497,999917878962077846),(500,1148536666665328775),(524,617050326775963686),(526,1747420847360221188),(530,32988100558865),(531,9076811514592278274246),(534,9445881521099733999806),(535,9408852908469007302810),(539,1783494178157273166),(544,3542193746401240399948),(545,2576173057811156088670086385672236),(564,77380661420849020725223623),(565,1148553160883421371),(582,113260906021007),(599,222105442885678),(601,77380661420849021262217422),(605,129757942939812),(608,9408965512754617893036),(611,563000534983155748),(612,463918596079820822),(613,2400521),(619,69825901346871),(623,1071984270166769830),(625,9408979025203169960124),(629,56631426146377),(668,77078245480477032680243375),(673,572024230200721468),(688,1022438075987951764),(709,120960709206197),(723,38387490413869084560539692),(731,8302034753246343725201),(736,9664471073),(739,257522358731418487443280674820),(744,59380607868976),(745,27203967239142594794635270),(746,69822679760934),(750,9445881522748867313852),(752,1153060608667254972),(754,9408812373322977894598),(756,490925348289396781),(757,38387195193903562189365268),(764,1013430876733325513),(770,9445881522749001294014),(772,1153061708313116862),(773,131401304367238),(783,2804229396311381688324),(784,213856219611140),(785,216055242866692),(786,48851238468252644228370257188305051654),(787,218254266122244),(788,1121526065158439108),(789,213858904293420),(790,222652312633348),(791,3318039),(792,224851335888900),(793,81919790981188),(794,69827176136751),(796,17114587340),(798,15100813328),(799,426024),(800,3318037),(801,3350805),(803,68726724927508),(804,572023680042401840),(805,3350807),(806,314463067251379035295105589268),(807,3318043),(808,6510329873),(809,69826236973103),(811,574473699433001609407595872390),(812,3318049),(813,3350817),(816,3252517),(817,604184560872739675799957184532),(819,1044962114592628775),(821,3252519),(822,1148557009912430812),(824,3350823),(825,216057927548972),(826,76473118397796776538341508),(827,217707194990636),(828,631424986976103888759909777558),(829,222105241501740),(830,224854020571180),(831,213861052039244),(832,216060075294796),(833,37480242601799905454964809),(834,3837386691973973729321),(835,468396903785209861),(836,4648863265240792809516),(837,3350847),(838,40136738152465),(840,3252549),(841,468418344933236773),(842,3318085),(844,3136216737647807332357),(846,3837341644433029382212),(847,906210193905181372408134221865),(848,3318087),(850,222657145061452),(851,26643054691),(852,217709342736460),(853,27381252195),(854,2231322579062831222582272818602005),(855,1315111018065862660),(858,4538394495273078022217),(859,572025878663045173),(861,2069045968353243100729199882051590),(862,633902378359608697927306559697),(863,255033179546521786635035754500),(864,1148544912062750855),(865,8486074284391222911049),(866,16911933493),(868,15053110685878018850874),(869,3219821),(870,18135842856281024290144260),(871,18135842856281025699545094),(872,140202833862860),(873,9408695262138332397718),(876,77380587633871627382128813),(877,252558206272996199300352745478),(879,8486403092793753395252),(880,1035926878865449012),(881,463918595878346759),(882,40545916528959928319303275651009159238),(883,9261305965378909757502),(884,3136320334185749331972),(950,468430991934283783),(958,463922444504809545),(959,463924093772251215),(960,1035927977974374454),(961,69827377741886),(962,51682885672982),(963,563009333223923780),(964,69825297276990),(965,13490077833),(966,3837386676579804168214),(967,463922444504735766),(968,1044959372659728548),(969,69827176489022),(970,1153061708313116883),(971,2576123542324983460819311952044073),(972,15101321420),(973,34088551882774),(974,119305065463880),(975,9445881522748330311893),(976,50583374045204),(977,9408852906269715611798),(978,140202229817554),(979,10134634628),(980,1237124),(981,1013430876733325493),(982,1153058410180960457),(983,4058752127206894788649),(986,119303454752840),(987,77078356174465470442569944),(988,3320765255823988736044),(989,119303454769224),(990,8191327264457542975623),(991,9003074081740625051817),(992,74357498236005668642955430),(993,127008023060627),(994,135255031472338),(995,572017632124526614),(996,9445872495206566863053),(997,9335025395928628043977),(998,999917878962102407),(999,977381180335259702),(1000,69827176415287),(1001,9408979022453115945148),(1002,105007051849766),(1003,2039848),(1004,983080),(1005,977380083239551028),(1006,136905774579798),(1007,3624304680),(1008,1384502),(1009,442408),(1010,8560262140434176327816),(1011,77380587521266241387438240),(1012,69827377872990),(1013,47834460618772),(1014,1013428677844189334),(1015,436889300727308295),(1016,1139534415481462938),(1017,569520124558573217209754656820),(1018,1153061707440652496),(1019,69827377815614),(1020,69827377725493),(1021,100065222246449),(1022,9445746394417134698656),(1023,972894631594893460),(1024,14295408774),(1025,972888030498160785),(1026,4026867744),(1027,999917878962200759),(1028,10805018672),(1029,9076870067985173766183),(1030,9076838540034976899143),(1031,69827377725500),(1032,9003056067342652514500),(1033,16710549556),(1034,9187469459386929922181),(1035,32989040255012),(1036,972888030363918359),(1037,69519875879093912216346676),(1038,563000534983155732),(1039,572010484829143110),(1040,53332622778400),(1041,1099008067021586469),(1042,972894630654935133),(1043,34088551882790),(1044,9445881522749001547998),(1045,3320765255821304053764),(1046,40878608940755437874414784485063458950),(1047,3320792278522472734724),(1048,9298258019017209512132),(1049,139100905971886),(1050,130299107868720),(1051,468414497984487432),(1052,130300517498933),(1053,9445854496202428260553),(1054,8191336257911895941255),(1055,91812912316438),(1056,9445854497302812303561),(1057,468427692459982856),(1058,9335151507164628623561),(1059,9076843046387410083975),(1060,4827785482278566801817606686490711),(1062,4026794001),(1063,69827377856604),(1064,69822679785510),(1065,53332622934089),(1066,122601385640006),(1067,76473634987712128990462130),(1068,69822679752751),(1069,91817744195637),(1070,1121515615501746216),(1071,1153058410315186392),(1072,68723637919776),(1073,68723033899040),(1074,423386199232012295),(1075,40134926188552),(1076,436889300727308296),(1077,463901001746030614),(1078,8389607469),(1079,4686036011750017957937),(1080,9003056067342115446917),(1081,972894631594852533),(1082,74357498236005667501695111),(1083,77077581330138582339649705),(1084,67623992074260),(1085,32989040254996),(1086,68723168157716),(1087,4058752127206357917734),(1088,563009333223923732),(1089,68725651431484),(1090,563000536661000252),(1091,69827377815646),(1092,9335178535359059820717),(1093,1044959372659425413),(1094,69825297104947),(1095,436895898602676292),(1096,900812292571865160),(1097,141304224751742),(1098,11275280489),(1099,47834460635158),(1100,633902378470275646621268557998),(1101,105007051751446),(1102,950329346873811014),(1103,9408852906269715513494),(1104,3837283095438514528273),(1105,628947897418293168175584755878),(1106,47833453846550),(1107,1148555359906676919),(1108,463918595878494230),(1109,990910679572709509),(1110,109407715909714),(1111,2039860),(1112,70126220906302428157116551),(1113,572016533284118576),(1114,59380607877161),(1115,8781650092015966797969),(1116,73753182904654541010337960),(1117,77380661420850670529659086),(1118,9187518998432269648040),(1119,69827377872958),(1120,37782953658532082641051652),(1121,69825498669118),(1122,1144006672785547369),(1123,38387896242240906133602348),(1124,4575283472122610548780),(1125,1035920281392980070),(1126,53332421550148),(1127,572010485097603104),(1128,1099005316161675397),(1129,77380661434351023514378446),(1130,1148540514956067020),(1131,65289669037080275546341511),(1132,68725181653069),(1133,35893233101184017199268494816553115688),(1134,130299510718544),(1135,572014334193713222),(1136,53332018831392),(1137,972895730905170070),(1138,68725651243067),(1139,9408965508355497582782),(1140,69827176046639),(1141,139104932053064),(1142,1153061709319749815),(1143,3837386676580274069545),(1144,572013781216305193),(1145,68725651120160),(1146,8389361723),(1147,468430992672219143),(1148,3837386691975785865248),(1149,1135029716073300092),(1150,69825297080375),(1151,8523595835),(1152,130857387614409),(1153,9445872513900345000045),(1154,468400752277233669),(1155,631425591586668718407550746814),(1156,105011884277854),(1157,9076766462650871070886),(1158,972895727079120967),(1159,69826370846779),(1160,4685936918815998361673),(1162,222105241526313),(1163,69822209974304),(1164,50583642480708),(1165,131400163344478),(1166,999917878961037335),(1167,138553499295951),(1168,887284450118410310),(1169,1824027674583752780),(1170,1783495277937418316),(1171,1121517267924459668),(1172,1004420927826411592),(1173,3837359659931050475552),(1174,9076798001593969074199),(1175,9297978721614351212598),(1176,981902929958609095),(1177,8388976672),(1178,8523395679932774949014),(1179,609136625549358428175966994566),(1180,572025878663061559),(1181,9408965512754617835710),(1182,56628540227631),(1183,463901001544548359),(1184,1148538315999994054),(1185,68727664902197),(1186,1076486768202145926),(1187,727939573918184966781059522583),(1188,9445746394416597770400),(1190,40878426359450087458638502489129926804),(1191,9076798002144061571255),(1192,110510717608068),(1193,4990042280206309504225034221305990),(1194,75264118746180302954217619),(1195,5192923329947888935600837761532072),(1196,69825901346878),(1197,136902620020790),(1198,135805256892580),(1199,314465183056053325130361192492),(1200,1148553159809392751),(1201,314455812773993524051283443718),(1202,463922444504834121),(1203,136905037242564),(1204,9076770979996407218326),(1205,120960574890165),(1206,1121517267790143636),(1207,572008835561693263),(1208,9003002018649834405957),(1209,1148557009912316094),(1210,52232909922324),(1211,9224480056519031406770),(1212,1126036811544150194),(1214,463901001544704022),(1215,69822679613457),(1218,1153045214564942040),(1219,549493036112338997),(1221,9408884439714182586569),(1222,17114521813),(1223,972891882211819653),(1225,8523368657784919343254),(1226,8560239617486827618436),(1228,9335065929974743187604),(1229,9076770979996205965462),(1230,1121518367436087446),(1231,9445854496202495418584),(1232,9445854496202428186825),(1233,9002984002601856114836),(1234,53330475032593),(1235,81917643235378),(1236,1153058410180960472),(1237,140754200355032),(1238,8302034751047790231645),(1239,69827176489015),(1240,8302007727800557535380),(1241,9076798002144061571207),(1242,1121518367436087431),(1243,69827377815607),(1244,70126220906298579530875015),(1245,1130525566757953671),(1246,123709488177287),(1247,972865490509692949),(1248,14295834771),(1252,69823015346224),(1253,1153061706366836926),(1254,1837521980522930254),(1255,69822679760918),(1256,69822679785494),(1257,60480119447569),(1258,9076798003793396162695),(1259,60480119504937),(1260,12684083232),(1261,81917643251765),(1262,65289927291497307614773383),(1265,1108005919353659542),(1266,9076622340864584368191),(1267,752158315597078536),(1268,9076798003793396162710),(1269,6510067729),(1270,626473226745130336671731679280),(1271,7932955736241568268438),(1272,9335065929974743187652),(1273,1148557009039925461),(1274,8302025743848535490655),(1275,73753182877616450571665549),(1276,255032272667680624427061526532),(1277,9408911461862038323398),(1278,1837528577726980174),(1279,38386715538020300621275180),(1280,1837535725022232626),(1281,123709689569481),(1282,77380587633871626241040558),(1283,67103426629303556386209934),(1284,563017029805056045),(1286,1013431976379072695),(1287,563000534513369133),(1290,12027736547755672788998),(1291,572010484829167638),(1292,121504558719036),(1294,1139538264241643693),(1295,9335178535360133824573),(1296,633902377325937933076073472041),(1297,9335178535351274446865),(1298,1153061705090981983),(1299,9261373532570748764310),(1300,631423777755100336306609701014),(1301,572025879535558743),(1305,604184865207704434192567271560),(1308,9445746396616225054880),(1309,37480131907821365780660300),(1310,114905475432480),(1311,8560262138234817019975),(1312,9408979023553500029150),(1314,563000536124137532),(1315,4058752127208774099017),(1317,74962403890174455469899940),(1318,116560313360519),(1319,4649011904371877331020),(1322,47832447107091),(1323,13503584176538181550119),(1326,1747425245675167748),(1328,9408979025203304448222),(1329,563003286044188752),(1331,9408852905719624155286),(1332,57179973738535),(1334,37480759160173565156376652),(1336,10256777048639016419346),(1337,18135842874295424141901830),(1339,8523409192380991725769),(1340,69826371084375),(1342,30830486416546749686530052),(1343,38386900045993434027507756),(1345,9445872513900345000109),(1346,53332622811168),(1347,83019436843090),(1348,30829305680793252013326340),(1350,191870819483724),(1351,27203967239144242988359686),(1352,2656412220204165152772),(1354,17531416839961858464342022),(1355,1148557009912447198),(1357,495453140125556784),(1358,572017632325853246),(1359,68726725247027),(1360,3837359664329499680836),(1361,8191327264454791561351),(1363,12685050031),(1364,234199826416320516),(1365,1783478785128718412),(1366,8744770122914773704864),(1368,990909029500354708),(1369,120960574890117),(1370,563003285440184340),(1371,572025878663061566),(1372,30830929165428868883472390),(1373,139103322218702),(1374,463904850171043881),(1375,3837386668332997222408),(1377,549493036447842323),(1379,423386199232012307),(1380,8191336262859966857351),(1381,76774980796214072717869191),(1382,572008833883758630),(1384,4685941425714160394281),(1385,68723637919792),(1386,224854221955118),(1387,29319882602901320837275694),(1388,4685941425713019543593),(1389,123709488275639),(1390,179771359150084),(1391,37782252628212985899728942),(1392,161082346160172),(1393,68726725238869),(1394,122060287959238),(1395,1004372540053184550),(1396,3136189716049103593478),(1397,201764276387884),(1398,1035941177416278183),(1399,90713736257586),(1400,69827377856572),(1401,50583374045252),(1402,2576175538225075449395465706487852),(1403,572010485164728393),(1404,1035941177416278159),(1405,4161241129),(1407,810742502202318997),(1408,563003286044237904),(1410,34088820334630),(1411,572024229798355023),(1412,68725584339012),(1414,8523726907),(1416,143617668984422448746939432964),(1418,68726724976693),(1419,1639378441399312428),(1420,4161241133),(1421,8389115949),(1422,495453138984509485),(1423,60480119504941),(1424,436895898468458528),(1426,30829748429675369062522886),(1427,391858252256043027),(1428,12818284576),(1429,563017031013433421),(1431,222109872152620),(1432,572014334193483838),(1433,135256373731543),(1434,7969714098256210960519),(1435,468412297619251205),(1436,752161617890566214),(1437,554003234286264358),(1438,4685968447862754492454),(1440,14647106637931078631428),(1441,1783460090746355756),(1442,2140029502325107499012),(1443,468430992672546863),(1444,25994192765705135744663556),(1445,563017030140862524),(1446,414377899861377029),(1447,468418345805676589),(1448,3394583760615760257033),(1449,7933005268139679858836),(1450,14647097629632178044934),(1452,57180980633648),(1453,319784162389303300),(1457,9408979023552627589310),(1458,3837314620635906121735),(1462,1639378441399410732),(1471,626471413061253009550160543838),(1473,314474250516281330905391939660),(1476,69827176546359),(1477,16980598910),(1482,59380607877137),(1484,69825297096763),(1485,243207025671061508),(1487,1153061709319823535),(1488,1482806),(1496,29140078370836),(1497,69825297104943),(1500,9335151503864080212132),(1502,7305658333200229924999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c12214cbb3095d 0x8cc46d42cf859e 0x1c3232fc71910ba 0x267c3818275157a) (w 0x15ec28385a90b26 0xb3c3ce87050dfe 0xa20fcc8eb03f2 0x8cc38142cf839a)) (q (w 0x7bc0d48a168d73 0x6a6230839d0d72 0x1cf2363c3271191 0xe740d482330c9a) (w 0x18b421441a98c2a 0x10a623080ad015e 0x10a423088650e05 0x8cc0f18297073a))) (q (q (w 0x148c014873e8853 0x9d4381464d8a42 0x2ac32f82330852 0x4f442844298352) (w 0x24da32fc62d095e 0xf5c258858f0582 0xcc37180c50ed6 0x197c14b479d8e7a)) (q (w 0x141c39e82750f3a 0x1c7c3a581e30466 0x6a405780ad0852 0xe7447581f90c2a) (w 0x141c3ed85a88353 0x1cd42c6872b0af6 0x135c39441f98352 0x1eb4214c2330e5e)))) (q (q (q (w 0x197e230872b0af6 0x2aec25287e70f31 0x1cb4204811b1292 0x6a439581f90cbe) (w 0x1bbc08c82ce83f3 0x9d450b89eb0182 0x1cb41e782331026 0x1cb423084290e6a)) (q (w 0x7e430787350c2a 0x14844eb41a98352 0xdf427c802903f3 0x10244b2870c8813) (w 0x7e60fc8a608853 0x13e422c87130b1a 0x10a637f842906fa 0x15ec32fc40d1351))) (q (q (w 0x26a4206870a8e97 0x22623ccc4290af6 0x92c135479d8c0a 0x1fd435e8a608497) (w 0x1c2c35ec40d08fa 0x1e6438985b90b1a 0x3cc16744298852 0xf3c4d4823301da)) (q (w 0x1c32167c57b0bce 0xb3e1ce82cf1222 0x1cf40e6885b09b9 0x12c411980ed01e6) (w 0xf3c2c789a909fa 0x8cc39e47998bce 0x1e643b585eb0f5b 0xb3e214857b059e))))) (q (q (q (q (w 0x19d20adc15b0509 0x2e0058285857e 0x26122f5c74b059d 0x1c343be879988b2) (w 0x17ac20687a10862 0x70a167c39d059e 0x13c174816106ca 0x3cc0e684dd09b6)) (q (w 0x13f4258823301da 0x179c17783cf1352 0x3b6214857b0b1e 0x13e410b86ad0991) (w 0x1cf2079c523058e 0x1dac16380f303c2 0xe7407684f90d86 0x3b63a582cf0852))) (q (q (w 0x13e438687970e05 0x10a41ce80ed0466 0x2a8454740ed8dfe 0xedc21c843316ca) (w 0x586597829681e7 0x78c0e1c4f91535 0x2ec43528160839b 0x14ac29486a5095e)) (q (w 0x1e8421c8433039a 0x1854449870b03c6 0x13e40798af682c3 0x185444981610e16) (w 0x75c25740ed81da 0x3b607686fe81e7 0x13e440d845903f1 0x10241be87350b1a)))) (q (q (q (w 0x16e435e4161873a 0x1cb439a858d0c1e 0x15ec0b0872d0cbe 0x3b439a860f0e2a) (w 0x148454d41618352 0x123c3f981e30052 0x1d2a0f0c39d09f2 0x78439681f98c2a)) (q (w 0x1ca20f0c0ed0e2a 0x1cbc36f82330f5e 0x13e40b081e10dc2 0x6a417780ed0e2a) (w 0x34c09788a681db 0x48c106412f8512 0x56e2ce815a82c3 0x2a6054842b0765))) (q (q (w 0x5ba0d4c41901ed 0x148445341e180ae 0x10262bd84e2859f 0x201a20cc3f114ed) (w 0xfe43de442987de 0x132608f85b68857 0x21c2271c57d1081 0x13a445945b78b12)) (q (w 0x197e2788abe8bd7 0xbca140c5990501 0x3404442f3801a 0xa36299828c8113) (w 0x25ba0d6c1490359 0xc7404446ad8692 0x3b611b80ec8113 0x152a35ec0591055)))))) (q (q (q (q (q (w 0x8cc3a246c38d8e 0x3b611c80ec8dbf 0x8b219cc3390bb5 0x14fa370c5670ae2) (w 0x21c18684df06be 0xd7e170815900a2 0x29f2076c0ed0e1d 0x14c238ac5290a46)) (q (w 0xa2c29c474b95d6 0x1b407b45398916 0x1e860f1816a8f2f 0x1eda0dec1bd0c11) (w 0xdfa3d8c57b0b1a 0x13d4448437f822a 0x1ede14888788f67 0x126c2f785f515d2))) (q (q (w 0x207c01e8347069e 0xd1e1ce846107aa 0x1aec21c84331571 0xd1c1ce83d5007a) (w 0xd1e1ce8461103e 0x207c56686670be9 0x2254003434f88c2 0xd3a35dc0ed0ccf)) (q (w 0xe741a387bd84ea 0x3a1a3c00709ce 0x1ef439647db85c2 0x8c435d47298e52) (w 0x131626283d28fcf 0x9d40f7812b0415 0x1fce11a86ba8417 0x28e1ce812b0145)))) (q (q (q (w 0x1fac44b82a1147d 0x762403c00709ce 0xbbc19681510182 0x81c1164813891e) (w 0x207e274872e9037 0x3a415c4e90ed5 0x1b042bc831f0762 0x1d142dc85951316)) (q (w 0x7b427a8737068e 0x48426181b50422 0x145c35d821b0262 0x12c43f582a1096e) (w 0x3b400384e70b02 0x7fa420c7e70e02 0x1b0418f800f0762 0x16544c5887703ff))) (q (q (w 0x234442287450b72 0x160427a8737068e 0x1aec25880b10986 0xd1e076800709ce) (w 0xec60bd825714e5 0xc4c21982a91231 0x13d41d886c18d92 0x4fc34b86ab130e)) (q (w 0xd1c3de81ef0256 0xe742e280ad015e 0x1aec0b2800709ce 0x210426180ed0fce) (w 0x21144c581fe868f 0x16e42ca887711a2 0x1ca427a87350e56 0x2c43f38581073a))))) (q (q (q (q (w 0x1c27386bb0962 0xd1c38540b181da 0x12b44c340b18162 0x48418984bd0d92) (w 0x82c10682a10c3e 0x24f44e684af0772 0x1c273839d0efe 0x2bc31681ef0762)) (q (w 0x90a0ffc0a3015a 0x261c360827508c2 0x1a5c33481ff0d56 0x2bc09f83b10c46) (w 0x7bc09580a3015a 0x207c3c0882b073a 0x17143f380b109ea 0x1aec0b280ed000e))) (q (q (w 0x1a8416940a38b02 0xf4c446803d165e 0x110c18a84650f0a 0x95412e87d30e8a) (w 0x13d409082130422 0xa8421883290436 0x17143f586630776 0x123c35d8007073a)) (q (w 0x16043f384c30146 0x204c38240b181da 0x130c051870303de 0x2b405587e70d76) (w 0x1c27a80b1015e 0x46c17940b181da 0x3041c9800f063e 0x201c18782e105b2)))) (q (q (q (w 0xa84205807b04fe 0x234400384e70fd6 0x46c3d481d8827f 0x211409f80ab0e56) (w 0x2c427a872b11a2 0x1aec00384e70962 0x2c607680a30b02 0x914154869502cd)) (q (w 0x64400e825d0652 0x1fac0da887b0776 0x4ae1ce81ef0256 0x2bc27488130e99) (w 0x7bc09580ab015a 0x2c427a881f0f02 0x1f9c05186bb000e 0x1d32051c7f301da))) (q (q (w 0x100c2d440b189d2 0x285420b83d28257 0x25b209fc6a10d4a 0x18a433a85d70056) (w 0x4ae15987910256 0xff433a802b067d 0x12c427f82b30f22 0x6461c584a28057)) (q (w 0x7fe2258453063d 0x160c2dc86d90f3d 0xf6438a87c68417 0x15045bf421b88c2) (w 0x74448b42438a1a 0xa64079829c83a3 0xac38240f3965e 0xb4e092862c84ff))))))) (q (q (q (q (q (q (w 0x11ec179c085021d 0x12c427f87908627 0x145c15c84be868f 0x6242a643938b06) (w 0x2ca411643b18326 0x102e0ef8b2e8807 0x105e25881311115 0xa7a221c44f0e0d)) (q (w 0x107a205c2990816 0x187e23283a30b66 0x3cc2058179095d 0x3cc1b9813e81e7) (w 0x1945de440b88c2 0x95414a89ec80cb 0x7c60f8820e8c53 0xd3a331c3ff1355))) (q (q (w 0xf621a7c4610f12 0xfe0628225007e 0x2142331c6150cc5 0x151a34ac9d1128e) (w 0x246c42446a189ea 0x24242b685710b56 0xae418f46bb8b56 0xa6413889148d83)) (q (w 0x122c54b46c9853e 0x1c562b988448db3 0x2a22394c24d04d5 0x214406281e303ae) (w 0x136a3c0c9d11392 0x1a520bac4e502ea 0x2ca335c6770cd6 0x86a31dc6210c76)))) (q (q (q (w 0xe94563421b9736 0xf6401d88668d2b 0xf52164c2c900ae 0x1e1631d8b9b074a) (w 0x1e123dec4f91209 0x78c3de84610592 0x16ec190831e8593 0xa7425786290d4a)) (q (w 0x275c2f6852b052e 0x544251808906da 0x17b60f1845908ca 0x12ac286836d1169) (w 0x16cc4af47bd8bb6 0xa441bc85f30f12 0xa5a2d9c4f50c52 0x41a3c4cbb112c6))) (q (q (w 0x8b437581078102 0x1434136815107b6 0x9542d985e3053a 0x2ec42f686bb0f12) (w 0xd5c11886ff03c6 0xcc06b815f09ea 0x1674389800f0e1e 0x2ac2c1844f0802)) (q (w 0x9fa1edc0bb016e 0x9fe38583db0462 0x2cd21edc4011155 0x18f41ed800f019a) (w 0x8c437f868d0dd6 0xf1415083c70756 0xd9c25140cd8802 0xc04272836d0d82))))) (q (q (q (q (w 0x57c07b8053008a 0xf14150859d01ae 0x113c06640458802 0x79c37640cd8b06) (w 0x33438540d783c6 0xda418f40cd84fe 0xab40af84e500a2 0x1c14007806905c2)) (q (w 0xeac2b9833f0b3a 0x1c12156c9990752 0x34c22782ad1566 0x9fc05180cd0f6a) (w 0x1461b48050819b 0x1b02066c0cd0e15 0x25dc2dd86e705ca 0x16742c1822d04da))) (q (q (w 0x144272427f82be 0x41c377405185ca 0xa8413f868d0452 0x287c14b410793e2) (w 0xc7c13682070a3a 0x15cc1d4822d00a2 0x78c083856f0aee 0x160c3ef80f101de)) (q (w 0x1004227859d042e 0x2dc05d800f02be 0x1cac118802a820f 0x3a015c735020e) (w 0xcfc4cc83ab057a 0x11439541078802 0x78c14e811306a2 0x8b43ef826d09ee)))) (q (q (q (w 0x15cc1d4810702be 0x85c01589990aee 0x100422787310b3a 0xae06980cd0e5a) (w 0xbe41cb82c100c9 0x224251836d0666 0x242022c2a105de 0x11c436040658102)) (q (w 0x1004227804508f6 0x2a9c56588a2808b 0x228a066caad0bc6 0x11641e982c1010e) (w 0xea4028831f019a 0x15ac2b7839b0ae6 0x113c2c180450786 0x11627a81590802))) (q (q (w 0x114382850506bd 0x3bc3ec800f0802 0x59405b80bb01e2 0x14436040458476) (w 0xaf4007815900ce 0xeac2b9856b067e 0x11420089990752 0x1e9a022c02b0476)) (q (w 0x8ea028c0b70176 0xccc18f835d02ea 0xf5c22c82c10946 0x304227811b07aa) (w 0x15cc1cd856b067e 0x100402889990752 0xccc1ae831e80a3 0x1140158050810f)))))) (q (q (q (q (q (w 0x83400c87808057 0x274406181ef10f6 0xae015870a808b 0x18ea028c15b0309) (w 0x7bc43d820d0032 0xac331870a819b 0x3c605187070057 0x14642b885bd00a1)) (q (w 0xc2a028c5e10bbe 0xacc03c82d909fe 0x7fc57b8705080a 0x1bac06980510862) (w 0x2db445a40518b06 0x1c1436a837d15ee 0x48409183470cfa 0x241401b821a820f))) (q (q (w 0x5c40b581f30592 0x78c27b820d0426 0x112c1d483c2806f 0xea42bc415f8b06) (w 0x81e2ac877c82eb 0xf0a10dc83f09c1 0x2bfc1e542298ade 0x10143e5427f897e)) (q (w 0x10bc3d58728855b 0x160c22787d30752 0x1e543d5824a8593 0x1004250835d1396) (w 0xb9427242e188f2 0x2c20aec53702ba 0x160c1e640b189ea 0x1d32172c3ff089e)))) (q (q (q (w 0x19ea199c4f909da 0x23b4381435184f2 0x7fc389848b0e26 0xe6c456830886bf) (w 0xf2e156840500f2 0x23b43dc826f0e2d 0x6ac39381df06f6 0x99433786248357)) (q (w 0xf601e840b027e 0x18ea09fc4050785 0x16ac481437b8d2a 0xf6e1cd8a86879b) (w 0x102e0b985510ef9 0x177a09fc2b3027d 0x1ffa114c5830452 0xc2401282c1113a))) (q (q (w 0xe0c3788079010a 0x114c24b831f06da 0xacc0af82290862 0x118405187cf0e6e) (w 0xb4c10642298226 0x59c34a81ef007e 0xc2416d831e85a7 0xf2c0af800f085f)) (q (w 0x10144e08ab300f2 0x1c64218836d0566 0x112e41084990936 0x10c427488dd0f3d) (w 0x1654290849d0e42 0x116c30386090356 0x9b4225845908be 0x16e414f80d70532))))) (q (q (q (q (w 0x35a0d5c2550e4e 0x1184402829f0896 0x95440281ab04aa 0xb4c0f781608357) (w 0x148431c860885a7 0x1e7c28685170a92 0xb4c1af81e30e26 0x78c27b829704da)) (q (w 0x182438942d38e02 0x116424a89d70a42 0x13dc14b826d05a6 0x1a4a169c25503c6) (w 0x189c548867706fa 0x1db40b58a55002a 0x9bc38681450cbe 0x6145d081a7173e))) (q (q (w 0xb4c13482670e26 0x78c12a8297022a 0x2c5c2a5426789ee 0x1c32134c5230bd6) (w 0x19f436a8269020e 0x28c2e280370246 0x9dc4e4846111fe 0x78c27b829704ce)) (q (w 0x1c0412a81ab0dfe 0x78c13389c91742 0xde12a81ab0dfe 0x41e0f581c10379) (w 0x10c42a48a250931 0x16e42ee85df0a1a 0x160c0f1826d0e26 0x6f60db86888357)))) (q (q (q (w 0x6ae0f181ab0539 0x7062c18b8b0bbd 0x41c45a836d0125 0x1774245850d0a32) (w 0x7fc3758713010a 0x4540e0858308a6 0xdc37f81ab0226 0x12c44c581fe8127)) (q (w 0x1ecc2dc88cb0bbe 0x24c27388c509d2 0xf4a049c0370b06 0x17ac1d183d5007a) (w 0x10c41b982431476 0x1264542849b04ea 0x20140e88821053a 0x23fc0f180a30b8a))) (q (q (w 0x1c3201ec46109ee 0x1f441be822900a2 0x14342d58523116a 0x19442f085df0506) (w 0x160c01e846109ee 0x3dc1ed87fe80a3 0x2142028079004a 0x1bac57b87050712)) (q (w 0x44c028843103fe 0x118437f8651007a 0xde2c180370126 0xf60b983cd0bd5) (w 0x15bc28582b304fd 0x14342ed89570ada 0x16842c184c30bd6 0xde01b870a80a3)))))))) (q (q (q (q (q (q (q (w 0xa7c14c81df02cd 0x41e54684448127 0xacc4b58ab30ce9 0x6ae25884b70bae) (w 0x21a417c80590555 0x5e446441c186fa 0x704163869f0a62 0x19fc340868f0dae)) (q (w 0xc3a0e0c37d14da 0xacc0d5422989fe 0x139c2c187b31196 0x14340908a4a8357) (w 0x22842a681710542 0x16e17781e500b6 0x14642a389610309 0x16e412485950a1a))) (q (q (w 0xe6c4b882fc8487 0xc7a133c77d058e 0xe3c1e542698712 0xa0e2b984be84ff) (w 0xc220d5c4e90355 0xe6c1e982c112a2 0x10c41b68ab3027e 0x101415984990936)) (q (w 0x208438242d39382 0xcbc45a86fe86bf 0x17141be849d020e 0x117c22d87050146) (w 0x4bc11d435f86be 0x4fc4b5899509fe 0x4be04e82b31566 0x9401382830791)))) (q (q (q (w 0x21403c800f0122 0x7fc37583890112 0x288c04e812f0bae 0x116423087130b72) (w 0xacc20289c105a6 0xdc2d0858306be 0x15c3104027891e 0xf4c17f8017074a)) (q (w 0x11141618aa10d66 0x82413e4107820e 0x1a2c5b6817b0326 0x14c436b86dd0d96) (w 0xe8c0db83d50efa 0x18a40838297062a 0x125c45a8431065e 0x28c2e2837d1536))) (q (q (w 0x9fc18f410783c6 0x1014097815f0916 0x160c38286eb0566 0x2ac20bdc5b90b42) (w 0x4540bd42098566 0x186c2f385b9020e 0x1bfc24780370b42 0x14e20bdc583004e)) (q (w 0x1ffc0cc81eb0ad6 0x101401280970122 0x1c14042838900f2 0x41c0bd81ff0dd6) (w 0x1bfc30d85e70b72 0x123c01b85a10b06 0x41e01381150226 0x1394306813b1135))))) (q (q (q (q (w 0xb1c38684b10b2a 0xbe438182c107a2 0x704290832b114e 0x116437f89d7116a) (w 0x171422d845f08c2 0x125430d85b90146 0xdc2d08027020e 0x2954548417b891e)) (q (w 0x1c343b6865f028a 0x3c16c87030022 0x7fc45b88a70112 0x275c4e0812f0a42) (w 0x1bfc38286eb03c6 0x5ec2dc85a10b06 0x123c01b85a10c36 0x125422c81150226))) (q (q (w 0xda008c027020e 0x46008848f0356 0x9742fa81b30cd5 0x23fc066885104ea) (w 0xde11a8734804f 0x18ea044c2350e55 0x186c2f0406180c2 0x18a42a685b90a1a)) (q (w 0x21ec2188255052a 0xfc1be8061092e 0x16842c180a303de 0x54c4108695091e) (w 0x1f8400840618022 0xc3a030c061019b 0xacc202807b0a12 0x126c1b68705020f)))) (q (q (q (w 0x57c134412f8022 0xacc2028107071e 0x4540bdc7050dd6 0x1860308011025e) (w 0xaaa097c0c31681 0x6ae17f82f9002e 0xf441638a570449 0x1a4436b8a6d0356)) (q (w 0x117c2308aab0d02 0x19ca0e0c37d08b6 0x1e6c36b81eb84de 0x77c1e882c70a62) (w 0x151c2a682f903ae 0x11840e0832f0652 0xdf424e81ef08be 0x54c03080a30b8a))) (q (q (w 0x1a4455541c18022 0x7043f0427d8356 0xe9459341c18022 0xb1c3b6863b04ff) (w 0x18dc13f86228507 0xf4410d427f80ba 0x132c07d421b8582 0xbfc00b828300ba)) (q (w 0x7bc163876d05f2 0xa8412184b680bb 0x14042ca821b05f2 0x45402e870d0962) (w 0x5942c180a303de 0x70424a84590022 0x5c13f405d80c2 0xb1c3b682f905fe)))))) (q (q (q (q (q (w 0x4402e8152802f 0x33403084610e26 0x160c511817a80bb 0x1762dc805d0022) (w 0x24e35284af0125 0x184230805d0e25 0x18600c812880bb 0xc2a066c5090f21)) (q (w 0x1ec4e082b30fb6 0x1cda0bdc417080a 0x13d438241c189ea 0xc7c38a82ac8437) (w 0x41c0af830b06b2 0xacc2c1840500f6 0x9fe274870c8487 0xa0e27382430161))) (q (q (w 0xa0c273817b0435 0x1c2c008c01100ba 0x5ee3cc840a80bb 0xab617082c9063d) (w 0x27cc3e9820b0a2e 0x1c9a164c44f0b06 0x113c20082c902f6 0x1ef412a880882f7)) (q (w 0xb260f185b90fa6 0x29e4169c1870d8d 0xd5c02885eb13ae 0x78c16487130a46) (w 0x113c2c185c50802 0x119c169417b82f6 0x1442f589d714f2 0xb243a98523007a)))) (q (q (q (w 0x5ec38c81e30802 0x113c3d985830b8a 0x46c51c403d80ba 0x1eac19f83a90d82) (w 0xf422780bd0802 0xc9c340403d80ba 0x77c33485eb0a96 0x9dc13a8a95029a)) (q (w 0x153c01d879304e2 0x291c0aa84d314f2 0xb1c39383570a46 0x47c4fa877c80a3) (w 0x275c37e855506da 0x27c20bdc9d3148e 0x143415084b70ae6 0xb262c188b505f2))) (q (q (w 0xe8c1d288f70d79 0x1df43c782670aaa 0x1bf408f84a308b2 0xb241b683790702) (w 0x160c200817b0a4a 0x26520bdc2c7089e 0x65406342678176 0xc9c18b88c90cb6)) (q (w 0x17ac4e98a7913ae 0x5ec0f183570a46 0x1ecc00885c500a2 0x2340b840518c22) (w 0x6540c98385053e 0x1ab434088c90d62 0x29e42f589d7064e 0x1c643a9852303c6))))) (q (q (q (q (w 0x171401e861100a2 0x168428587b30022 0x178a01ec70d00ba 0xc7c28b8393033a) (w 0x1a4501830905b6 0x160c559896b001e 0x15bc1fe82b302be 0x113c2fc83ab0ae6)) (q (w 0x24fa01ec03d00ba 0x59c33b862d025e 0xf44266405184de 0x1424121408d8a9e) (w 0x1f4c30882ac818f 0x146428b844f0b06 0x174389817193e6 0x55410f84d282f7))) (q (q (w 0x148c35a85f0833b 0x1e4c0468958855b 0x1f8413a89d10a46 0x17aa046c03d02f6) (w 0x19a40ef86810a26 0x134c01d814d152a 0x29e4163835702aa 0x53613b82710a46)) (q (w 0xa0c04682350e59 0xab20aac011007a 0x534156417b84ea 0x5c401b808902f6) (w 0xa0c0468165018e 0x33201bc03d02aa 0x17aa044c5f90ae6 0x2360ef825d0bd2)))) (q (q (q (w 0x5e40eb86c30ca5 0x536501830e819b 0x3320aac2310e7d 0x9c33584650a56) (w 0xec061825704ba 0x55442889d1008a 0x59405185c506ae 0x443b581710eee)) (q (w 0xdc01e80c70e9a 0x9c11a872e804f 0x532013c037007a 0xeac098800f00d6) (w 0xacc2fc808902be 0x9c27380b107fa 0xf401b876b089e 0x26c31d40278022))) (q (q (w 0x178c25a8214806f 0x11615e84be807b 0x9c00881710055 0x3c0ae88328023) (w 0xea415e86c1007a 0x15ac2b785770756 0x100405e87ab067e 0xae22784b10b06)) (q (w 0x4201ec1370089 0x4602e80270056 0x71c26c83630a79 0x18242b786e107d6) (w 0xf82013c5990c0e 0xf82015c47507e2 0x4f458840458ac6 0x22bc3628afa80bb))))))) (q (q (q (q (q (q (w 0x189c21b863a80d7 0x1c2c30987128113 0x8342588822818f 0x1c842d689430a1a) (w 0x1c7c3098727136e 0x168c11c806b0e4a 0x22bc0f786c50b4a 0x11c422384a280d7)) (q (w 0xf1413383c2819b 0x55623d8190829b 0x1c0c0358275018d 0x1844469406b8466) (w 0xc142db800e818f 0xc741cb415d937a 0x11242fc815f8636 0x2a0c0ae826a82e3))) (q (q (w 0xf8c2ae85690bbe 0x40c07e80ff13d2 0x128425285bb0fe2 0xea40b8415d8892) (w 0x5741cb41798eb6 0xc740bc80a30eca 0x129408e84a10636 0x25fc39d415d8892)) (q (w 0x16442c987dd0dee 0xa6a0bcc15f09c6 0x1ce437a875f04ea 0x138c2b5859302e2) (w 0x3b40af883b1176 0x15ec2ef825502f2 0x44c2dd831d02ba 0x1124252811d0942)))) (q (q (q (w 0x28c008870681db 0x257409b800e82bb 0xf8c181830513d2 0x213437b415f937a) (w 0x3b40ae815f02e3 0x954250811d0226 0x3fc135810301fa 0x177c2ed81a3094a)) (q (w 0xc741cb85bb0892 0x1284252811d0636 0x1fc40b840fd8892 0x16ec2ef825501fa) (w 0x47408980ed02ba 0x3b62c08449094a 0x8b207ec9b305d5 0x2cec2f840ff809e))) (q (q (w 0x12e40cf88b88207 0xf842b984e482bb 0x165c520415f8b36 0x5e61ac831e82e3) (w 0xaa022c55d0089 0x14a42fa402b8b2e 0xb8c4fd417b88c6 0x23d433b41918a66)) (q (w 0x11d45b1419f91e6 0x16e430d41a38b2e 0x582118c5e10bc6 0x15dc4d1416184c6) (w 0xdec3c242358aca 0x1cec051873884cf 0x16e1c0805a8507 0xa6e33e86d50a29))))) (q (q (q (q (w 0x12f2156c4610815 0x11943be42c989fa 0x20e425d42d38746 0x84c10781210aa6) (w 0x443ab42e184be 0x121446a43058146 0x1634307879c862b 0xd5e194869c867f)) (q (w 0x5c21afc32f0881 0xae428f417188ea 0xe1628b84be86f7 0x7bc05680af1691) (w 0xd941b48a288727 0x8ea1cbc10f0b2e 0x2b45aa43ab96a6 0x2b41d083ba878b))) (q (q (w 0x7241b281088797 0x38c4f741c987c6 0x9e613c890e879b 0xf46151850f0f0d) (w 0x12921eac3350949 0x21bc4e443db888e 0x1fb21fec5ad04ea 0xf42205c3f501aa)) (q (w 0x140c49b43d1887e 0x10de0558824882f 0x125a20bc58f082d 0x11161be843f88b6) (w 0xf5a225c46d1365 0x16fc0ba444f8aa2 0x3b630880ec82eb 0xc1e18388111061)))) (q (q (q (w 0x11ee5ac85290fd1 0x3a05dc0bb0791 0x1092036c06d00c6 0x10ec3bd4425822a) (w 0x51427687a0896b 0x1ffc15989948997 0x138e12f881689a7 0xf8a289c1e315a5)) (q (w 0x24da1b3c36306ce 0x63414f451590ea 0xc8c1554195832a 0xc8e1b886828557) (w 0xb82236c46d13d1 0x1c3f584e70542 0x15f425882c885c3 0x14c624086c08593))) (q (q (w 0xbb205dc2b50175 0x1d600480750452 0x1272114c6c513b5 0xf9a15ac43b11b2) (w 0xcd418f4537819e 0x14f615c89b08a73 0x15963398655022d 0xa72070c0e10561)) (q (w 0x129a158c5f50926 0xb9c07245699432 0x7d60fa805c81cb 0x1532243c4870a61) (w 0xbaa0eec4f903ba 0xfaa298c94113aa 0x253a2c1c0e30b3e 0xcd422a45938b3e)))))) (q (q (q (q (q (w 0xc7c1c384548b47 0x3544f44387866a 0x1696040810888ab 0xd741ac87950bc9) (w 0x16de4d588ba8b67 0x11562c883fb08a9 0x13822dec2c10999 0xb7425884ff038e)) (q (w 0x71e29d853f0b36 0xce2063c475018d 0xa8c44743398676 0x18e03180648677) (w 0xbe4180803905a9 0x118c1b7849680cb 0xb9e173899289c3 0x3a29dc59b07c9))) (q (q (w 0x2964da899d014a 0x1fa40db8b9915bd 0xbf22edc5ad0be6 0x12ca155c2ff0556) (w 0x72c41442fd8b7e 0x72e2dc8607140a 0xfb440a80a5124d 0x148c08140a5874e)) (q (w 0x8e4392410384ea 0x21b42a981608967 0xd0e4fb834282c3 0x15dc1608b391215) (w 0x177607183e507c6 0xe122f6c3ad10ad 0x162409b831f0576 0x14cc0ba831e870b)))) (q (q (q (w 0x16240998bb882eb 0x161c36084b68c43 0x16b42a189428c4b 0x1d409c454384be) (w 0x33608d80cc8c53 0x89231bc5530ba9 0xe42178c22305e2 0x6342e6463988da)) (q (w 0x232a0c6c261052e 0x11bc076429789d2 0x1156240845481db 0xc4a240c5811089) (w 0x18541724313823a 0x4fe2c3813e85cb 0x112a01ec5890079 0xebc29b444b875a))) (q (q (w 0x16ce24285b28a6f 0x5321cbc48b072d 0x266c4a6414d8b0e 0x4ae2be812a8c77) (w 0x1dd202dc16500b5 0x1cfa31ec75109de 0x872328c73709de 0x97c15083b703fa)) (q (w 0x87613f800683fb 0xcb20a9c1530ccd 0x7643f180c103de 0xb8405580ad015e) (w 0x28c17781530e22 0x874261866702ca 0x13143f441538236 0x87627a875083b3))))) (q (q (q (q (w 0x54e00381530435 0x205a07cc0f90c3d 0xb861318af10326 0x88a196c3771641) (w 0x1f0211fc241047e 0x9062cd84b109fe 0xf5623b83d50ff9 0x131605180110eb1)) (q (w 0x26ec1f0838d05d5 0x15bc2b383190942 0xd2c1a487e8871b 0x1c94008871a8697) (w 0x34c43587428c3f 0x16fc29c46538182 0x11f43fa842d094a 0x9d40fd877b0b1a))) (q (q (w 0x7ee08d840d04da 0xd6455e84e50ee9 0x16fc18f84b306ba 0x16da216c58d0ada) (w 0xcd4216860306ba 0x163423e87f5094a 0x209c09d811b081a 0x11c41ed41fb83f6)) (q (w 0x10b62d984a887b7 0x11c625283350951 0x1dd207ec0fd0089 0x123c03589ab157a) (w 0x8dc39982750966 0x9b44e54539881a 0x12cc32981fa8adb 0x26ac3ba8613115e)))) (q (q (q (w 0x14e43bd8613081a 0x40a0fdc2330e86 0x14e62768103828a 0x1e322dbc6370be1) (w 0x17e231bc4f1028a 0x24d22fcc3a9088e 0xba449b465387f2 0x14649e805085d3)) (q (w 0x120e2df84830c0d 0x1eaa2dfcbb11191 0x174a223c3a9088e 0xefc1dd839f0742) (w 0x33c1d787a28ba7 0x192c538465587ea 0xe7c1d0831713fe 0x504267464b8ab2))) (q (q (w 0x2294111465b8a4e 0x3f62b180fc8cc7 0xc1c0d083370c51 0x68616489671062) (w 0x15e2183c50710bd 0x2832053c0a9014e 0x2222054c2e308e6 0x215430644738b02)) (q (w 0x9a2bcc56f0736 0x16e430e402781c6 0x125c19385ca8c53 0x124413e45cb887a) (w 0x89449684d084fb 0x13462ac839b0aaa 0xaa22aac2730c55 0x772154c9750036))))))))) (q (q (q (q (q (q (q (q (w 0x117c24b41dd8a22 0x2474113455986e6 0x9d40a284f115b2 0xbf618e82fc8ccf) (w 0x2be2335c0d501ed 0xd34266466f86ca 0x9d40a285b6869b 0x3dc03b823a8b6f)) (q (w 0x9141398b428d03 0x199433086410166 0x99a320c0190252 0x20342a5403f807e) (w 0x8bc380426785f2 0x5ce1928172845f 0x7d2173c0d905cd 0x6b40dc41f583ee))) (q (q (w 0x9ec0d8852f0292 0x6e642c81b8835b 0x9ec0d8852f0292 0xc9612d88e48293) (w 0x1e6c11281af0d7d 0x11fc4f4422583de 0x7cc56146658b2e 0x13c021830883e7)) (q (w 0x1da40a9875e8087 0x1c240a98706809f 0x1d8c0a987588d07 0x1a3621d87068d17) (w 0x1d82347c4c50ec5 0x10f457a4305860a 0xb241bd84b88d3b 0x4e427e84b10afa)))) (q (q (q (w 0x1864247806a86f7 0x14fc0bf88b88d3f 0x74425786c88d5b 0x7f60fe88848d63) (w 0x1dba15dc2bb063d 0x248c07946b383f6 0x986130867c81e7 0x11dc07186390945)) (q (w 0x1c1c05187088c73 0x1ad646c87b88cfb 0xf0a035c06b1355 0xfb62bf83a707da) (w 0xc2c26f80870619 0xc3624480e0810f 0x207226fc0a70221 0x7f621d825f03fa))) (q (q (w 0x8441c9c03b0725 0x7bc13a89d110a2 0x88c1c982208aff 0x9cc3a5439383de) (w 0x7d411346bb84ea 0x20f41ee41f58446 0x14c4df46bd9592 0xb5616a82fa8d7f)) (q (w 0x1c2c0fc840d00d5 0x2dc173800e80d7 0x2de1d38927102a 0x6820fcc6191355) (w 0x12c42be8503046e 0xbee0c082008343 0x18a281c0d511c5 0x66c0cb40638232))))) (q (q (q (q (w 0x1e411b8099037e 0x12c427e8029105a 0x1ae410b858f0afa 0x18c08c806b0472) (w 0x8dc1a0815c80c7 0x8e427e84b10afa 0x5d2031c5c500c6 0x3ac30c837b05f6)) (q (w 0x163c16482bf046e 0x123c11c86b9042e 0xa427e84b10afa 0x1c0203cc00d00d6) (w 0x48435c813309c6 0x4e611b813881d7 0x171411c807901d6 0x3ae11c813880f3))) (q (q (w 0x170c30085ff0d79 0x80431283b312f2 0x3ac0c0851b0266 0x13f425886b9042e) (w 0xc64006806b0052 0x6ec16440eb8636 0x163c416807901d6 0x171411c86b9042e)) (q (w 0xa427e84b10afa 0x211c458407980d6 0x3c065811081d7 0x17ec2fb85fd014e) (w 0x1ae410b83470c32 0x1ac01484b1091e 0x103c11b857d1342 0x3ac3058aef0b1e)))) (q (q (q (w 0x8dc38081ef04be 0x1ae42c78079081e 0xa427e84b10b8a 0xadc03a407980d6) (w 0x24dc41682d9081e 0x13f401480790012 0x1ae410b858f0962 0x8203ac06b0472)) (q (w 0x1ae410b858f105a 0x18e03180748043 0x17dc2fe804709bd 0xf7420b85150bf6) (w 0x8dc15983030c32 0xe5420781a11342 0x12c427e802906ba 0x85c2c780630afa))) (q (q (w 0x1ac24782390d72 0xc340fc40638b8a 0xfec2e2806b091e 0x2bbc164407580c6) (w 0x12241f182e30576 0x18c06a845507f6 0x1c0412f86b903de 0x123c11b807503f2)) (q (w 0x18c1fd806b0b8a 0x1d440e684b280c7 0xa445e87b10a42 0x1ae410b83fb09fa) (w 0x1d6031806b0472 0x13f403187b10e21 0xa1419c867480f3 0x242dc860f046e)))))) (q (q (q (q (q (w 0x103c20380210e22 0x15f425884fd00f2 0x8603a80630472 0x44c08c80d70539) (w 0x843898275051a 0x1ae410b84b10a2a 0x8e427e83630b1e 0x1ab203ac06b0052)) (q (w 0x12c403cc57d046e 0x145c03c40a789fa 0x18c11c8711063e 0x13f425880750042) (w 0x20c203ac06b0052 0x15f418d82b30256 0x32e33e871080f3 0x8e42c7823700f2))) (q (q (w 0x13f4258807500c6 0x60c100897880f3 0x16ec142853f0752 0xc6c18e86b9042e) (w 0x1d9a06bc4fd0962 0x18c11b80d7153a 0x1484010871304ea 0x24006806b0052)) (q (w 0x12c427e807905d2 0x85c11c8075063a 0x802006c58f0d72 0x175c0c180b70016) (w 0x163c05385ed0a7e 0x1d418d831d0042 0x1ac01484b10afa 0x8e435c8217117a)))) (q (q (q (w 0xfec4d584fd046e 0xfec4d58619001a 0x1ac2478021001a 0x3630781ca8017) (w 0x21a010ca030045 0x1fa014c0410096 0x10604b80910332 0x12e29984851051)) (q (w 0x2a7a031c45b1601 0x1ae11181f50a22 0xc7a03ac5290661 0x15ec20485df0842) (w 0x17a03cc5b90c1e 0x130c09d8b25034e 0x98c2f485cc80bf 0x11423480fc80ff))) (q (q (w 0x1fe40fd40458abe 0x15ec30a85a8810f 0x25e13785548123 0x8dc32b800909a5) (w 0x141c207800b0f16 0x109a053c9c10566 0x11bc17e40b78b22 0x152a06bc00b0b1a)) (q (w 0x121c05240fd91d2 0x17941b18828814b 0xbca088c597090a 0xfe4281412b8916) (w 0xb5c4ee413985ae 0x5d6003861e82bb 0x53620282b30299 0x1e5a0c0c25f1039))))) (q (q (q (q (w 0x11fc29841978232 0x14ac07e4199863a 0x250c0c482f681fb 0x65612e8195053e) (w 0x1c0205ec0bd0e01 0x1624380419b842a 0x2fe10180be8343 0x1c0205ac0b50e01)) (q (w 0x161438040b98172 0x6ee101826a834f 0x1c02099c1330e01 0x80c11d4137826e) (w 0x7364398700837f 0x1c020fcc2510e01 0x25ac38042019066 0x8de2c58700842b))) (q (q (w 0x2a9a11cc2031499 0x2e84380423b8406 0x9ae50e870084a3 0x3c2125c2030495) (w 0xf438040f18406 0xa1610183aa807b 0xd0a146c3850e01 0x188438042c98406)) (q (w 0xb66223870085af 0x532174c2030d01 0x2c3ac414d8406 0x2cdc46042038eb6) (w 0x2bc34c821285e7 0x5bc40582fe85ef 0xbf656a89fc85f7 0x165430686290c11)))) (q (q (q (w 0x80c051876285ff 0x98612c82608607 0x1832186c48915c9 0x14cc282815f0456) (w 0x15cc2b783e31316 0x57e16e859b07c2 0x17602e81e10c59 0x8ae2888ae10d5d)) (q (w 0xc6e22484511261 0x10b219cc0a30e21 0x1a0c387434388ea 0xc7422b8a38868f) (w 0xcac325437b8632 0x23a195c3bb077e 0x25c20e408f8af6 0x2bc1c98817070b))) (q (q (w 0xdf429189d6872b 0x6cc0db88268757 0x283c2d88b44836f 0x6dc2a543b38b9e) (w 0x147a1eec4f703aa 0xe2c02044098bb2 0x69401840418632 0x6fa09ac135097e)) (q (w 0x1fe40ba41a58502 0x237a0bac71d0e4e 0x131c10687750aae 0x4428f84bf0242) (w 0x23414d42818b0e 0x155c2f58277064e 0x2bec40789d7161a 0x1d8c29184cd03c6))))))) (q (q (q (q (q (q (w 0x44362408d8502 0x1c4c218808d0e12 0x139c387843102ea 0x69410483190582) (w 0x3c2c38573026a 0xd8c16d83611002 0xc24187850709fe 0x27043c581070566)) (q (w 0x236202856f074e 0x4dc01e84090335 0x3c1048135011a 0x161c18c82db1002) (w 0x101418485730aee 0xf615989c10f16 0x1bfc38684cb0e05 0x85419e84bf0242))) (q (q (w 0x41c2b98587045e 0x13fc01e83a9063e 0x1e2c20282b3061e 0x100c0df408d9382) (w 0x114c07b81130d8a 0x141c2bb856b0782 0xe9c176804d0086 0xacc184830f09fe)) (q (w 0xc7c046878b080a 0x41c4e083a9007a 0x15ac40d81be826b 0x4d4164851b0aee) (w 0xbb4021804d011a 0x141c27f803d063e 0x161c083830f0612 0xea42b984050566)))) (q (q (q (w 0xf64e0878b074e 0x1b32021c3a9070e 0x48c09285570cb6 0x50a046c213041e) (w 0x10fc198412583aa 0xc8413441358b92 0x18c0f287b90dd6 0x1dfc09281350a9a)) (q (w 0x23412d82630e12 0x1c3437f836d0736 0x1b1404640638e16 0xcc03187250eea) (w 0x3c05584e709fe 0x10c5598209029a 0xea401e8a03074e 0xcdc0bc40339382))) (q (q (w 0x161c28487bf0616 0xea42b984050566 0x10e01e89c10f16 0x15cc185848102f1) (w 0x236008870880c7 0xa1a0a1c3a70e1e 0x1c8c3b986f903ca 0x18c2838142829b)) (q (w 0x1e2c20282b30066 0x10c4e083a9007a 0x53426087788067 0x18e1b685a305ae) (w 0x1cea0a1c0110b45 0x1da411785230b6e 0x50e0a1871d0ec6 0xc1438e89a50ded))))) (q (q (q (q (w 0x1834136861d0022 0x13fc03181430c06 0xd641ad830b09ce 0x29c18f835d0712) (w 0xcc10a80bd066a 0x1e2c01e8a030086 0x15bc2b983a9074e 0x10144e082b30ad6)) (q (w 0xe64046891e8067 0x4d42a6403d866a 0x15641c181e5024a 0x96c38686ff0dd6) (w 0x1c243858711103a 0xf418482db03fe 0x280c217403d8862 0x4fc15985f9089a))) (q (q (w 0x2ec4e0800f00d2 0x10e2c384050066 0x92031c38911ad 0x1692053c3090092) (w 0x168c210842301a2 0x18c0ff8119014e 0x1a40558405007a 0x18e27f89b8807b)) (q (w 0xc240ff84210b45 0x36416f815d07c6 0xf2053c069080a 0x42201ec0a7052e) (w 0x29e210842301de 0xc2c2d1804d0092 0xf42848243020e 0x1a403187ff039a)))) (q (q (q (w 0x2ec4e0800f0086 0xcc09f8587080a 0x29c18f403d8566 0x1ffc1ac804d0092) (w 0x101405d89c1001e 0xcc09f83350b0e 0x126283870e8087 0xf403480430616)) (q (w 0x101405d89c1001e 0x10e15980330b0e 0xf40218049061d 0xacc4e0800f00d2) (w 0xcc20285870176 0xf61d4831e8067 0x132a021c04d01fd 0x2541e940498242))) (q (q (w 0x13622f8525059a 0x268a031c0390c61 0x280c25040698b0e 0x362c6800c812b) (w 0x77c10681930a91 0xdf453440a784ba 0x34612b81f08177 0x298a06cc2771765)) (q (w 0x62440b40ff86fa 0x4261be86a0820f 0x164a09ac3710a8d 0x112c175413f87ea) (w 0x2de2c883f3016e 0x50e151837705f1 0xf84250838d02f1 0x167c2ee414d8ade)))))) (q (q (q (q (q (w 0x1a6c1688b3a82bb 0x243c33985f11662 0xd2458e8b5882eb 0x2c18e80b6834b) (w 0x209c01d879a816f 0x7bc5078394839b 0x2d620efc25f0302 0x19fc1b7849703ae)) (q (w 0x139c094865d0c56 0x16c40fe84c70676 0x97c5a585510b5e 0x283a0f2c181015e) (w 0x2d2c0f282098aa6 0x2bc56e41e584be 0x210c03283a10072 0xa8c19d8143077e))) (q (q (w 0xf142e9403986fa 0x856319819a80cb 0xfc428385910121 0x90e4c7800e8123) (w 0xc8a134c0ab0335 0x3b404a428186fa 0x2561f884750c22 0x19ea076c4fb03c1)) (q (w 0x9cc0f5405d80ba 0x26c178879b0cd2 0x22a2002c1ef000a 0x146028821f074a) (w 0x16e43ce823b0bbd 0x2c3413b8a7e83c3 0x148c3fb88871656 0xd520f5c5ad10da)))) (q (q (q (w 0x87e1a5852d08ce 0xc0417c801300c5 0x8ee21d888080c7 0xd42139c2750a85) (w 0x1ce213bc27b05c2 0x1a343884287925e 0x1d7c0518768852f 0xb260fe875e8567)) (q (w 0x1cf439c81530e75 0xae16e802a85a3 0xb6e37a80a30ded 0x5fc0c181bb00f1) (w 0x2c19f860512e6 0x2e5203cc60f0b1a 0x13bc477417f8702 0x6ee27b80068307))) (q (q (w 0x1bfa16fc4e9000d 0x33c4aa406780ce 0x1cda067c3fb0016 0x1f0c00742eb8066) (w 0xa7c138828e85db 0x7460e88ad50532 0x22fa01bc019006d 0x10c4148884f0a82)) (q (w 0x44c1b684a70ad2 0x1cec0088282851f 0xa662cf89e48507 0xc0a06bc61301ad) (w 0x165402542f18d1e 0x6662cb81988097 0x57a08ec11d02a9 0x15ec0064155890a))))) (q (q (q (q (w 0x57e00588ba801b 0x241a092c4ed0249 0x157402243038016 0xbfe00582fe808b) (w 0x15e203ac52b00e9 0x16b431a43058ad6 0xc662cf8638861f 0x53210fc2cd043d)) (q (w 0x7a437f414d8ace 0xb3628086fe83d3 0x1bfa18ec5050dfd 0x1ec37f407780ee) (w 0x1ce03986fe80f7 0x1bfa037c06f0dfd 0x4b437f415982b2 0x4c609886fe825b))) (q (q (w 0x58a0bbc1770dfd 0x594285416382ca 0x5960b281be8647 0xc2a0dfc12104d1) (w 0x12fa134c3f900f6 0x1bc04c430b8b0e 0xc0a037c07d03d2 0x1b4c3708577027e)) (q (w 0x1364506407d8512 0x2662ce83030c1a 0x4fc2c184d905fd 0xa2403e80990ade) (w 0xa2c29a82fe80fb 0x124407e87b883d3 0x3f62d6843d08c6 0x32432e80030251)))) (q (q (q (w 0x95c12e862f0c56 0x52c1078211095e 0x7bc11083930446 0x3dc0b2807a8253) (w 0x20604081628423 0xc2a09ac5250269 0x97458c42218ac2 0x3ac011800e8517)) (q (w 0x13fc25881c706ba 0x8e16e859b1202 0x14842ab87d511cd 0x3ae0a287af0d0a) (w 0x25a20e3c2bd03f1 0x4c444541f992a6 0x8a181c2cd0962 0x19bc087430b8f86))) (q (q (w 0x2434598432787c6 0x59405c433592b2 0x2b9c333433781ee 0x7e61d381f8867b) (w 0x6e00e801b0369 0x14200ec25b03e1 0x9642b240518432 0x8660a2887e83e3)) (q (w 0x90e1d7842b0485 0x12c55d8b330395 0x90a025c4750b2e 0x2aec1b481110b66) (w 0xc6c1f8847502e2 0x20c0404095812a 0x20e1ed82a68103 0x160428c812d0971)))))))) (q (q (q (q (q (q (q (w 0x19c039800e8223 0x1224144867880cf 0x7943a440738b32 0x9a096c0070876) (w 0x21ea013c4890512 0x6941db829b04ae 0x24c4958525026a 0xdf4410849d082a)) (q (w 0x24e0f7893d065a 0x7bc49e82910251 0x1c140588092826b 0x24f409441e58e1a) (w 0x2c9212dc1ef0487 0x1d3205dc25b0176 0x21ec12b80bb0486 0x209c0e68393030e))) (q (q (w 0x44c33c826d03a6 0x7bc06a848903ca 0x17140588597079e 0x18a05dc7070b72) (w 0x2d3a031c0ad076e 0x2ec3f1418b8316 0x77e21d81de8177 0xeca0f2c3cf0e22)) (q (w 0x21f449e8019052e 0x1d743ac84e304be 0x1f8c05d81ef03ca 0xe7c14083008177) (w 0x6d41df83bd002a 0x1c2a0f2c0af0036 0x1a4c11240bb8176 0x2b4060826f0526)))) (q (q (q (w 0x205c43d82e90726 0x45409a89a705b6 0x24c0f2837d0226 0x4b43b187490e22) (w 0x7bc10b85a1000e 0xbf414f40938162 0x79c1bf817f040a 0x24f41be8017022a)) (q (w 0x1d1c3ac8755009a 0x1c2c05881ef0126 0x1f8c2d080bb0822 0x8c413789d8809b) (w 0x6942a3850d0536 0x105421880e706a6 0xcb44108157093a 0x24e1be80070b42))) (q (q (w 0xa4c54d85211275 0x2b62dc859704da 0x18fa058c68d0939 0x16ac5a5404d809a) (w 0x2ee13682910c0e 0x15bc4dd894507c1 0x4562cb86070c12 0x138c43081950709)) (q (w 0xd0c136817c825b 0xfd430880c70346 0x4d602686830e22 0x2ac09681130cd5) (w 0xfd403387e310fa 0x1a0c12f82f70caa 0x13631f8135009a 0x43c2b7866f14cd))))) (q (q (q (q (w 0x19e2cb84750cf2 0xc7a026c04d0e0d 0x2aec0e5413588e2 0x5400981b482fb) (w 0x288a009c01b1086 0xe3c03741a38ac6 0x93c0e980bf0392 0x199433c8931075e)) (q (w 0x122418687a50422 0x1c442dc83e901aa 0x165c1e785a103be 0x1be10b804d07f2) (w 0x2743d285b90345 0xf3c03781df0e22 0x1c2c3f1804d07f2 0x354332831e80df))) (q (q (w 0x1ba0d1c3f90272 0x184404a406f84fe 0x254362887a812b 0x72e04a8710834b) (w 0x4b408980d50509 0x2bc0e582170b42 0x1bc3f181a50156 0x1874013404d809a)) (q (w 0x136026870680df 0x1dd2057c0070e11 0x13a43b582f103fa 0x1a0c02680af09ce) (w 0x124c507404d809a 0x13438340af832a 0x1904057803e809b 0x21f4271801903de)))) (q (q (q (w 0x1ee41548b08815f 0x12740cf83490d22 0x55c47084991266 0x1532096c43b11ea) (w 0x55e57185d10d6a 0x12e415085750429 0x18fa0cac1a10976 0xb7c3b0404d809a)) (q (w 0x75c14d419f8ed6 0x29c54d85470676 0x8f412985210736 0x614089810b05fe) (w 0x1604088809303a6 0x12c40f785950bce 0x29e1be81fd03d2 0x1c12085c1fd0e21))) (q (q (w 0x354244810b014e 0x86c02682cd0e06 0xce438440a78e16 0xb34088c1fd0217) (w 0x5b438580a7009a 0x158c15d84bc814f 0x12a0d2c7a30cca 0x3540d2404b8c22)) (q (w 0x4c61fa80e10262 0x4c20d2c1cd14e5 0xb340c880a708ea 0x692098c04d0962) (w 0x1a0c0534191870a 0xadc17640a78262 0x56416e831d04d2 0x1f9418f41318482)))))) (q (q (q (q (q (w 0x1ec1fc894102aa 0x13405382dd063a 0x13418e811082ab 0x4460aa80a70e16) (w 0x841d78029001d 0x106416e802b113e 0xc74088868307e2 0x171a010c04d014e)) (q (w 0x18fa014c01306fa 0x18440be40218042 0x84383402b88ea 0x29e0a380ec8043) (w 0x2b5433b89cd00c9 0xdf405381250a4a 0x29e12b81e30386 0xa2c05388a70e7d))) (q (q (w 0x16e4306826d15f6 0x12240f181c30a42 0x8438587050b2e 0x239c290815c814f) (w 0xfe42dc82890912 0x29c01084f70e06 0x28e05187090e1a 0x168430e80270e05)) (q (w 0x1d8c5a38688814f 0x16c427b81bb0a26 0x131c2e781230a9e 0x29c388843b04be) (w 0x29e05180210bce 0x29c39e8027033d 0x9e2d080a30c3a 0x28e14d83110e95)))) (q (q (q (w 0x3041608a270c0d 0x2af44358a2104da 0x85c0b240a78b2e 0x9e01085a1004e) (w 0x1232088c2cb0fdd 0xe5c08786e10102 0x3aa040c0e300e6 0xf941f1856f0582)) (q (w 0x48e24480e38b2e 0x1ca040c2890101 0x1c0c09f80db0ade 0x9c23a848f02a2) (w 0xfc424f806680e7 0x29c13680c101c6 0x11d40398abd10d6 0x1c3401084f1004e))) (q (q (w 0x1ce0e2816280cf 0x9e0338683004d 0x19e3088343018d 0xbfc29081c30e15) (w 0x29e0f18afb04da 0x78c2dc82cf0385 0x1c14381870b0042 0x1c0c06d80270ca6)) (q (w 0x36c03e40c78912 0x9c2f380c711f6 0x1684037407d8e06 0x1be381807d0b8a) (w 0x95c1ee80a31169 0x29c1be81c304ba 0x1bc01384c30bce 0x1c1401084f703c6))))) (q (q (q (q (w 0x1c2c06a80270ca6 0x187405d870a80df 0x1bc2e2851310c6 0x78c01385950b42) (w 0xf32037c4890042 0x15bc2bb82890132 0x12c0b28475027e 0x8403780270b42)) (q (w 0x12e0dd8708804f 0x7f2013c0270042 0x9c128406f89ce 0x44c136867880fb) (w 0x1bca04cc80515f6 0xa4433c80930232 0x28e2dc85e704da 0x146423984310329))) (q (q (w 0x44c33c81d30266 0x26412a80a3053a 0x1684191848901aa 0x288c0f1807d0b2e) (w 0x16e40d3802109ee 0x3a051c0270e22 0x19942b983af051a 0x35409c87a50f9a)) (q (w 0x1c4405183f90912 0x13445a840a3804e 0x165c32f814501d6 0x10c42868230814f) (w 0x1eec17a80a7116a 0x3ac04c80e304aa 0x1dac32f848901aa 0xf3c2d0807d0146)))) (q (q (q (w 0x1c440d385b90b2e 0x9c01084f703c6 0x89c55485d28133 0xbec09d805900ae) (w 0x135413340a389ca 0xb5c13580a30542 0x10c424b8b590962 0x143423585e3030a)) (q (w 0x24c45a8521015a 0x165c2f3837d1536 0x13dc0f181a70b72 0x1f424481e90402) (w 0x9c38880210132 0x35432987048127 0x1c2c04c80930912 0x5ac0df89748127))) (q (q (w 0x4b40738689035e 0xdf4303855f0ae2 0x95413684590692 0x201414e8499093a) (w 0xf3c2f38933056a 0x13dc47a81e30b2e 0x8ac0ab40998876 0x132c32f8527002a)) (q (w 0x13dc58d81e30432 0x10ec47a87030e1a 0x2642cb822f0176 0x24c2e285a10c3a) (w 0x28e2448021004e 0x9c2d0861d0131 0x26604985c50042 0x8ec1df854505e5))))))) (q (q (q (q (w 0x29e27b837d0876 0x5bc11380351551 0x39c09e89750d0e 0x125c1a9874b0a1e) (w 0x78c21d89d7116a 0x2ad41cf80a6815b 0x27c55440a786e6 0x2b4053890500d6)) (q (w 0x78c47a80bb1636 0x13dc2cb83cf0bce 0x168430e82510876 0x24c2e28021004e) (w 0x122404c80a30986 0x35407140938e16 0x11d4071870c8133 0x27e27b83f501aa))) (q (q (w 0xeb412782490115 0x65c0e482e30ade 0x2e420587c501aa 0x8404f80e10012) (w 0x1f432a84750b2e 0x46c013809307ea 0x3540cb40278126 0x84013804a80fb)) (q (w 0x9e4828b4c8043 0xaa010c0210e0d 0xae2cb817106ce 0x1ca025c5a102c9) (w 0x24143674047808e 0x25c52e40738002 0x25e4c680208127 0xc7a04fc6430d2d)))) (q (q (w 0xcb4079406980d2 0xcb45c1870c8147 0x1c4c231870706fa 0xdf405880a79042) (w 0x1c4a056c413012e 0x28c41040b1812e 0xd5c49286910356 0x116406a83eb0582)) (w 0xdf40588821093a 0x28e056859b075a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,30829637780736124196659219),(3,66527433515093),(5,2040039),(6,1148557009912316124),(8,139102516093015),(9,3837359656631307509765),(11,257522661221307970811783872528),(13,37936842579973),(14,68723436593172),(16,17114497145),(17,9371986439720060657810),(18,66800826099900788803485832),(19,31435465893736024822325253),(20,17282032991165911365085035597295403014),(21,77078356151935925554438294),(25,1745097),(27,378322711207911430),(28,17282032991171654906570473737214828597),(30,117112150016204),(31,28412966872745219692077060),(32,68009715026025071334457476),(33,9076694405056833142919),(34,633902378175055679450502586568),(35,126455045546025),(36,90716621955113),(37,100063678734377),(38,1148544363044741160),(39,9371959417022582866041),(40,255041944922873346591411200004),(45,9150683996048519929873),(46,17281444704722641977908873823422398468),(47,42207978913407579308308911862795526150),(48,1315075283132653589),(49,1012666387638228292889693560853),(50,119989282180510362326441990),(51,77078356088885530771251360),(52,8043753310768959438996),(53,37782326343120140485443588),(54,9799082121),(55,563007684292026421),(56,7969916788280344584325),(57,257509664014224386503685251077),(58,4686036005705858367546),(59,9731907624),(60,1148557009912053813),(61,13490004008),(62,972895726945312901),(63,563017027187785773),(64,77077507502623843339730985),(65,77379554494590914934702240),(67,9298280533160410972213),(68,37782363308647188701167620),(69,549707644132965457773498335366),(70,139102583955577),(71,1148557009912299708),(72,1139547610023649481),(73,2324537479857164296196),(74,1148557008301646025),(75,17114521721),(76,631416523388494323061677809705),(78,1318928),(79,2662677),(81,4442380081494141556431531085832224),(82,1121517267924459717),(83,5152301555823239263142375252893728),(84,1040455223410811063),(87,37782510923166812123602984),(88,14429438073),(90,10000425012),(91,1121520016971981000),(92,10000310324),(94,14295408692),(95,954845044417790005),(101,14363033724),(102,1013430327178862800),(103,136903627702419),(104,3959857172),(107,140204444491995),(108,8523595823),(110,1040455223477985427),(111,999917878961954963),(112,1040453574210543748),(114,8523368657785120546951),(115,4649007398023202455628),(118,4464440855001540378631),(120,9372085527150213128245),(121,4685909896117984075808),(122,8302025743298780012704),(124,85233956170207278378991634),(125,10773137257317103992836),(126,2576175536109233895133781820915756),(127,563003286044188745),(128,14161494171),(129,572014334193360937),(131,270246217769164845),(132,544996035299909705),(133,14362312789),(134,67103426624814251081130126),(136,463924092832391175),(138,633902377621617325143594959038),(142,1013430876934627473),(145,631414709962578678994717564969),(146,56630217924649),(148,255041643134135797104123428904),(149,9408771827179080302737),(151,1787976884513071108),(152,127008023060520),(154,77379554490088415020302496),(155,11074052148),(156,14430101705),(159,1013431976379170999),(161,3837359663229853835334),(164,572013781216280623),(166,5192918373956085552022920720220375),(169,123703179010133),(173,1040432131183337622),(175,9445881521099935301838),(176,68723033874473),(179,222105577119788),(182,1499176),(185,572014334193680454),(186,21103725755664602350500046195415957548),(187,8560081975006121230376),(188,119860794851527),(189,69825498570814),(191,59380607819793),(192,68725651185684),(193,36573806401422976568713257),(197,57179973853229),(198,68727664525357),(200,1217080765643533599748657820876804),(204,9408875425917187055816),(205,9002857882567748780084),(206,33249297426088228964261943),(208,2007092),(209,140202162618569),(212,534838459538758675958952435750),(214,4685941425712012869679),(216,30239925592079),(218,30240126828564),(219,61026586763311),(220,38387453335714109019439118),(221,66526292647977),(222,4649079440771954163756),(224,900819989153259574),(225,495449290224042025),(227,118211795263540),(228,549710667369788644338594611334),(230,34088551882759),(232,1842042070140002336),(233,17114325164),(236,38388006931717495716503634),(237,68723436593188),(238,562993938785738793),(240,5192928284428498160185022963236917),(245,572025879132954711),(248,37782473912564182933577744),(249,549493036447866899),(250,2287643987311497232388),(252,609136020532996767301737037958),(253,138555177050236),(255,139103053717710),(257,116556286443604),(258,53332488560657),(259,463922444504735795),(260,563017579560869933),(261,9445881522747256512685),(269,13422764137),(270,1135017065582633065),(271,572025879065714767),(272,8707854111820072910996),(276,138548464771125),(277,37782953514402599168942084),(279,1499188),(282,972894631259168916),(283,120960709206068),(284,116558232870965),(287,33539064520726),(290,47832917008403),(293,105016045436981),(295,119859586490514),(301,31133013077897436169936936),(304,224858516987950),(306,4575067281746565644332),(313,69827377422389),(315,14905541237433698803765),(316,69826370822199),(318,2109610787862814789968349610188870),(321,1139528365683712054),(323,9298113876332685008950),(326,9335070434673411792948),(327,77379554490038381133307937),(331,138552692973661),(332,7932924208294592167999),(333,4575283464424686731308),(341,97926828689894800309157892),(342,572013784035156041),(344,4685968444013792444464),(345,1144053407936053374),(356,76775349789611552450289717),(358,15638257704),(360,7896161326732369723446),(361,572013783632502857),(362,54168150451399864465723891528436350982),(364,123709756710964),(367,66527366406229),(368,572025875844210733),(370,1139547610023633044),(371,1040450275608510599),(372,614083548195143307569361199157),(373,117110202761270),(381,40878588655868438485289975538365308936),(385,127007888285736),(386,9408911450314413629510),(387,1153058410315055305),(389,1144041313442390217),(390,140202229817542),(391,69827377463343),(393,1013423728363749521),(394,140202699579596),(395,224306412503116),(396,68010194893611052574179473),(397,9335065932723656401095),(398,128108608430120),(401,1117020816129196073),(402,68725651234869),(403,569519521424225362099119063190),(405,2576135918400793430707230954848276),(408,4612176960270029504558),(409,126457259827241),(410,65289927034751440615432254),(411,614083548195143307568555794473),(412,8322211925),(414,4381532826993512873825977080553510),(416,16913375373),(419,136354543091924),(422,4058752127208774164559),(423,70126220505421030774784055),(427,468425493705203782),(431,4021822604766240997454),(445,77380550627778094438146208),(447,53332622778385),(456,123709689569425),(457,3173222820734921252885),(469,4685941425714831630377),(472,57179973722149),(485,50583239565331),(486,968378385771675814),(488,68725181620297),(490,9445746394417134674080),(495,222109872660533),(502,1121517267924459716),(510,69827377463351),(517,15101255878),(530,53330340814865),(532,122060220833975),(539,972894630654484501),(544,3542193746401240399948),(545,139103322218580),(546,436899747497435209),(551,67625804152854),(554,16711901399),(565,1148553160883421371),(566,9076811514592278274198),(573,572025879132758064),(576,1139538264241840329),(577,1153061708849963198),(579,122609976647877),(582,113260906021007),(599,222105442885678),(602,9372080965826292457557),(605,129757942939812),(610,1139537157682937943),(611,563000534983155748),(612,1013431976714641553),(613,56628540153892),(619,69825901346871),(624,572010485164662857),(625,68723168157732),(629,56631426146377),(641,118761685901510),(649,68723637919785),(667,1108004270018969747),(668,69825901027369),(669,8523395679932775022742),(670,1013428677710028948),(673,69827377479733),(684,53332488675407),(694,1153061706366836799),(703,4685860351023115575332),(705,999917328870719671),(713,999917878962176183),(723,38387490413869084560539692),(729,9445881502405955821775),(734,896276805966422114),(735,307042076292124062643646701588),(736,9664471073),(741,563017030140936269),(746,69822679760934),(749,38388006882170751916015677),(752,1153060608667254972),(785,216055242866692),(787,218254266122244),(790,222652312633348),(791,3318039),(795,4464575975085928947734),(797,4990042280206309504225031604060308),(798,9298194951023394496617),(799,426024),(800,26297235877344739200376853),(803,68726724927508),(804,572023680042401840),(806,9187298273665976377398),(807,3318043),(808,8486403093895547002934),(809,1040453574143320214),(810,140202833797267),(812,3318049),(815,4464575966839121977352),(816,3252517),(817,391851654649405462),(819,549710667369640007405794680873),(822,1148557009912430812),(823,126457260597391),(824,3350823),(827,217707194990636),(830,16980295892),(833,123709421158521),(834,3837386691973973729321),(836,4648863265240792809516),(837,8486515701484524347494),(838,116556621946973),(839,1139537163924217958),(842,51682885427219),(846,314474553005990655443782287404),(847,141304291885305),(850,222657145061452),(851,26643054691),(852,217709342736460),(853,27381252195),(856,1819524072003149856),(857,138555176222816),(859,572025878663045173),(860,2039862),(861,33551454981412405790564396),(863,972865490508750857),(864,119861063303365),(866,16911933493),(872,140202833862860),(876,1148557009912447183),(877,252558206272996199300352745478),(879,139654687866934),(881,463918595878346759),(882,40545916528959928319303275651009159238),(884,3136320334185749331972),(933,38085258954455229361668140),(950,468430991934283783),(958,463922444504809545),(961,69827377741886),(965,13490077833),(967,463922444504735766),(973,34088551882774),(978,140202229817554),(980,1237124),(982,136904230830134),(987,553977392339886100),(988,3320765255823988736044),(993,127008023060627),(996,9445872495206566863053),(1003,2039848),(1004,983080),(1009,442408),(1018,1153061707440652496),(1021,100065222246449),(1022,9445746394417134698656),(1024,14295408774),(1025,972888030498160785),(1026,4026867744),(1031,69827377725500),(1035,32989040255012),(1036,972888030363918359),(1038,563000534983155732),(1040,53332622778400),(1043,34088551882790),(1047,3320792278522472734724),(1048,9298258019017209512132),(1050,130299107868720),(1051,468414497984487432),(1057,468427692459982856),(1063,69827377856604),(1064,69822679785510),(1065,53332622934089),(1077,463901001746030614),(1085,32989040254996),(1086,68723168157716),(1089,68725651431484),(1094,69825297104947),(1108,463918595878494230),(1111,2039860),(1114,59380607877161),(1119,69827377872958),(1121,69825498669118),(1123,38387896242240906133602348),(1124,4575283472122610548780),(1126,53332421550148),(1127,572010485097603104),(1144,572013781216305193),(1146,8389361723),(1148,3837386691975785865248),(1150,69825297080375),(1151,8523595835),(1154,468400752277233669),(1159,69826370846779),(1168,887284450118410310),(1169,1824027674583752780),(1170,1783495277937418316),(1172,1004420927826411592),(1180,572025878663061559),(1182,56628540227631),(1197,136902620020790),(1204,9076770979996407218326),(1210,52232909922324),(1214,463901001544704022),(1229,9076770979996205965462),(1238,8302034751047790231645),(1239,69827176489015),(1246,123709488177287),(1252,69823015346224),(1254,1837521980522930254),(1255,69822679760918),(1256,69822679785494),(1259,60480119504937),(1265,1108005919353659542),(1267,752158315597078536),(1271,7932955736241568268438),(1276,255032272667680624427061526532),(1280,1837535725022232626),(1283,67103426629303556386209934),(1284,563017029805056045),(1286,1013431976379072695),(1287,563000534513369133),(1301,572025879535558743),(1305,604184865207704434192567271560),(1310,114905475432480),(1314,563000536124137532),(1315,4058752127208774099017),(1319,4649011904371877331020),(1332,57179973738535),(1334,37480759160173565156376652),(1336,10256777048639016419346),(1337,18135842874295424141901830),(1348,30829305680793252013326340),(1351,27203967239144242988359686),(1360,3837359664329499680836),(1361,8191327264454791561351),(1364,234199826416320516),(1365,1783478785128718412),(1371,572025878663061566),(1373,139103322218702),(1374,463904850171043881),(1375,3837386668332997222408),(1382,572008833883758630),(1384,4685941425714160394281),(1386,224854221955118),(1387,29319882602901320837275694),(1389,123709488275639),(1398,1035941177416278183),(1400,69827377856572),(1401,50583374045252),(1405,4161241129),(1410,34088820334630),(1411,572024229798355023),(1418,68726724976693),(1421,8389115949),(1423,60480119504941),(1426,30829748429675369062522886),(1435,468412297619251205),(1438,4685968447862754492454),(1453,319784162389303300),(1476,69827176546359),(1485,243207025671061508),(1496,29140078370836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x15cc29082cd09b5 0x10e406a83eb14da 0x11642cd837d0876 0x20841a28707082a) (w 0x29c171837d093a 0x208424e84150d1a 0x28c18f809706fa 0x3cc41040a38e0a)) (q (w 0x1c1405183210162 0x189c04d80fa8147 0x29c00180c8814f 0xa5441a85e0815b) (w 0x1b6c43d40bb84aa 0x17d41c9825b036e 0x15fc42882750076 0xee47f81ef139e))) (q (q (w 0x19141df801b0c45 0x7bc0e68a710726 0x19c4500401b8796 0x148c014814f0142) (w 0x29a40f785b504f2 0x17bc3db85f48053 0xec249801a8143 0x25c1e7871304ea)) (q (w 0x86c38387e30146 0xee403183bc8077 0xb1402c86e9062e 0x233417c83010642) (w 0x12dc01782a1057e 0x10cc20f402f8972 0x16d4487824708ba 0xa9414d88c90dd2)))) (q (q (q (w 0x133c0b483010546 0x143401784ad09d6 0x4940e18109163e 0x16041be81110a46) (w 0x1adc388402f8b8a 0x1684191870d005e 0x25c01d87050e26 0x275c0de8512805f)) (q (w 0x7b414c888c8147 0x15c0f182fa818f 0x249453680650a42 0x138424b803908ba) (w 0xe61be84b10986 0x10cc21c80630b7d 0x275c2948039139a 0x166c35b837d116a))) (q (q (w 0xec0178713079e 0x2732017c705012e 0xe6231849303a2 0x15e29581d50385) (w 0x92a001c003014d 0x183c18a81e10a3a 0x2c336800d011e 0x12e2006c57b0b22)) (q (w 0x2941f64063859a 0x2c38640658862 0x1c1a052c70f011f 0x1ae2032c70f00ca) (w 0x3438980a791e2 0x10c403283b5052e 0x36052870f0fb2 0x12842d9814d02bd))))) (q (q (q (q (w 0x19630980d708ea 0x192040c4890101 0x1c0a032c3f30016 0x23c43d640a591e2) (w 0x1c32064c76b0ee2 0x194389800b014e 0x343eb84310e16 0x12d43af400d8e1e)) (q (w 0x6c453481b880cb 0x278c18f40a784f6 0x15dc02389ee81c7 0x281c087866f0b06) (w 0x167c06d846d0236 0x283433783f501be 0x3ae30b87fc808f 0x1c4a079c3910951))) (q (q (w 0x2c199808f0756 0xc9a064c00b0192 0x3ee06a84770236 0x44655e810984da) (w 0x102c3fe83d502f1 0x4661fd86150236 0xfec0058111011d 0x462088c70f0fb2)) (q (w 0x44436f8087016e 0x3438787d90192 0xccc06a8122810f 0x32600583fb0e1a) (w 0x81404e80810e05 0x3243d6800b0192 0x19c074802a8103 0xac28981fa8057)))) (q (q (q (w 0x184c022811504da 0xfec005808108ea 0x1f64387800d010e 0x1d4c478895a801b) (w 0x262015c00b0e9a 0x1d3419983fb1252 0x8cc39b85e70016 0x1c3c3ec800d0056)) (q (w 0x1e2c1578a32801b 0x1e940d18573075e 0x145c02484ba8057 0x4e422a831f055e) (w 0x16f41f340458a0e 0xc7c2408573095a 0x193406a813908aa 0x141c11980450e8a))) (q (q (w 0x1864276859107ee 0x16441fb8307091e 0x1dc4478873c808b 0x8cc02286b30122) (w 0x1142e2869e808b 0x23c2c883f7060e 0x141c2be802b0fae 0x36387800d07ee)) (q (w 0x18a015c4010a79 0x1732022c4b10b0e 0x1262d6880f06be 0x2afa031c12f03e9) (w 0xf41e3406789e6 0x1c4c1568704807b 0x1c24387800b0e1a 0x1f5a040c70b001a)))))) (q (q (q (q (q (w 0x1b640ff4087900a 0x74c0e1820b0a42 0x19f43eb807903c6 0x1c3c00680810c1e) (w 0x21a03cc70b0e0a 0x21e388808184be 0x117c37182a3151d 0xe74579818108b6)) (q (w 0x266346870710a6 0x19c06086bf10f5 0x101c3eb81e312fa 0x7bc04381130132) (w 0x1c4412f800b0e1a 0x1c3c00687090d72 0x19e385870500f2 0x1c2419c80330e0d))) (q (q (w 0x1c3c0408079801a 0x2064435408180ce 0x97c3eb887b0156 0x103c119870300f2) (w 0x2c38680810b82 0x19e38580670e1e 0x129438987c90da1 0x8cc07780a50956)) (q (w 0xffc30a800b0e1a 0x19f422187d905ca 0x1c2424786b30672 0x36033870f001a) (w 0x11f4206837b0269 0x1c4c06b86130236 0xc7c2b6851280f3 0x35c055802b0fea)))) (q (q (q (w 0x294389887d0c26 0x1f64005870d0e06 0x1c3c03383ff001a 0x1e2015c70f0466) (w 0x8cc005870d014a 0x343ec802b0b8a 0x29a006c70f00ce 0x2c92015c1ef036e)) (q (w 0xbc3834067839a 0x1a3c3ba402f801a 0x206046871080f3 0x21e00e84370649) (w 0x1112046c3a3149d 0x11439f4099886a 0x191c109850d0242 0x196408b409d84be))) (q (q (w 0x2341ec40a587be 0x3b417a8b9b07ae 0xdc41bc81af02de 0x144c0b080a30d12) (w 0x23600681e3120a 0x343ab803b0ea9 0x1ddc04b8762814f 0x1cec04b87448193)) (q (w 0x3a6058870881af 0x6d2077c2830e85 0xe4a088c87b031e 0x41c4e4411584ea) (w 0xc538410784ba 0x45401b40038cc2 0x274443e8817039a 0x1df208ac25f04ea))))) (q (q (q (q (w 0x15440448a4706a6 0x283c03f81270a9e 0x1db408888170186 0x98c00684ef03de) (w 0x220c1ab827c8113 0x1c163878f1152 0x81a061c00d09de 0x2074107811184fa)) (q (w 0x342778007058e 0x29cc08884c68233 0x13bc00382c7006e 0x30c08c809b001a) (w 0x10f452282f88247 0xb4c024412786ee 0x342778007043e 0x113c03f412d84be))) (q (q (w 0x1fe16381ef0112 0x18640b806110f5 0x22641381cd1511 0x19e13a806710a1) (w 0x4be3a483390e8d 0x5d42fa854f0699 0x2cf2099c2751712 0x213a09ac52f0282)) (q (w 0x1e0c461807501fa 0x25c3a940fd917e 0x82450441418e92 0x8e06e8022828f) (w 0x37600684e903d5 0x10c4090850d0441 0x53619281db162a 0x762099c1070265)))) (q (q (q (w 0x53e19c8007073a 0x532011c3f10045 0x148413c414d8156 0x73409d805f09ba) (w 0x17e13a810710a2 0x546139816d0e75 0x147c0c380050321 0x205c0908019008a)) (q (w 0x97c43d80ab0a7a 0x160f784010b8a 0x3404b805f0fc5 0x1c24258859b059a) (w 0x3a400640458e1a 0x10040664045808a 0x1bec150883680bf 0x3dc174883100a6))) (q (q (w 0x8a408d87a90a7a 0xa7a066c21d0ea2 0x47e089811f0ff6 0xba402988370de1) (w 0x1ea400685a101ee 0x14f441882a1023e 0x70412f809d0156 0x12c416680ef05d6)) (q (w 0x100418185870022 0xcc385816d001a 0x1404ec045079e 0x5b404e80cd0e16) (w 0x4425882cd0b42 0xc0c2c38033001a 0x16022870b0802 0x276006816d05a1))))))) (q (q (q (q (q (q (w 0x9d407885430e21 0x1404e80210ebe 0xf3c385800d02a6 0x1902002c70d008a) (w 0x1d4410e837d0762 0x7bc107820d015e 0x1f8c1da86c5001a 0x3400884c3000a)) (q (w 0x3360578004813b 0x276006809d01d1 0x3c61068037041d 0x14ea08fc0810019) (w 0x116408f83ef074e 0x95c03381b30bea 0x41c2ea81cd01e2 0xed4261879b0182))) (q (q (w 0x9cc3f1827503de 0x276019809d0fc6 0x3160f780c501e1 0x83c1068019007d) (w 0x24e4164403f83de 0x1da208fc00d0042 0x14010811f02a2 0xb34006809d0986)) (q (w 0x4c06c8088823f 0x14230824509ea 0x1ee2009c275001a 0x5ec01484390056) (w 0x29c00d84f506fa 0x17540e688c30026 0xacc13a810713a2 0x8408f8711025e)))) (q (q (q (w 0x130c002848f03de 0xb22009c00d013a 0xa6139800d0042 0x19c0e781b30561) (w 0x6c09080d102ee 0x4ec3aa857f0726 0x9d408385d5069e 0xc7401487110566)) (q (w 0x130c002801300f6 0x340f7809d0042 0xa6098803a8027 0x27426180050026) (w 0x1bc3884013801a 0x1d7c1598769000e 0x1ce2015c00d0042 0x274009816d0d6e))) (q (q (w 0x27401584c3000a 0x3ba015c4c3000a 0x4c015806782da 0x4e40714013801a) (w 0x4a015c3f901aa 0x130c002809d0052 0xed40574013801a 0xa7c0c480608053)) (q (w 0xc5c3308ad5102e 0x24f424a83771556 0x18622d845f03de 0xbe4102832904f9) (w 0x1861638061002e 0x1841bf837d002d 0xa431e80790ea2 0x3400883b50026))))) (q (q (q (q (w 0xed403f8640802f 0x1438284e310fa 0x83c01b82228053 0x27e201bc81703de) (w 0xaf4020405180a2 0xf2418f8077010a 0x161c29e86fb00be 0x64c1d8817f06da)) (q (w 0x674290830500a2 0x205c00c803704da 0xb1c08d86c5041e 0x1dec3a882290eda) (w 0xed400980290c7a 0x14006801103de 0x3a400b870b0802 0x3343ba4017801a))) (q (q (w 0xcc00b40198026 0xa6009870c802f 0xd4155809f0165 0x51a01ac09b0002) (w 0xd409180f10222 0xb1c06181270232 0x5e00b87e2806b 0xa432880350e6d)) (q (w 0xed4009893904be 0x1102014c017001a 0x1e0c197846708ca 0x9d412f8af1101e) (w 0x4b439b4035876a 0x5c0148005006a 0x52c3628036800b 0x1e40778275104e)))) (q (q (q (w 0x5c1da8013000a 0x3e2002c00d0022 0x2c1c34e85db0c9e 0x1a5401f88fd04ee) (w 0x17cc515801905c2 0x1200cc4610b5a 0x5a002c16d0066 0x2b2014c00502a2)) (q (w 0x9d40e689d103de 0x18bc3308005002e 0x3c412b84af0cee 0x9d408389d1039a) (w 0x5c0f78149076a 0x19c00980050ec6 0x312002c00d0052 0xb440a989d104be))) (q (q (w 0xb7c3bb40178e16 0x4c002804d0ebe 0x9cc39f4029801a 0x53c00c8738806b) (w 0x4c23085cb006a 0x16b42e2800d000a 0xa400280170052 0x5b400280cb001a)) (q (w 0x3405880058e12 0x19dc3178002802f 0x95c3868149095e 0x41c4e881cd01e2) (w 0x4c1da81ef04ea 0x1c0c00283cf002e 0x6c56b887a8007 0x4cc29687070726)))))) (q (q (q (q (q (w 0x7bc01d82ef0292 0x340028275079e 0x1c0c00980030e1a 0x3400283cf01d2) (w 0x6b40948706802f 0x11400181ef04ea 0x1922001c005079e 0x128c378836d03ce)) (q (w 0x46c23b831b0992 0xf3c022800d0816 0x66002873d07ea 0x6e193826d0669) (w 0x6406a811b08ee 0xc3a1873d07ea 0xf3c00b80450026 0xf3c00680e9000a))) (q (q (w 0x4543814003800a 0x3a40018005079e 0xe0068005079e 0x3400184e90089) (w 0xe0b68005079e 0x16001804b0019 0x18ec11a81050085 0xc7c0fc89690852)) (q (w 0x36c1d3899b13c6 0x7fc1e140138b3e 0x83c3628587090e 0x2bb406380130156) (w 0x36c1d3899b12d2 0xcc21484590b3e 0x20044f180688027 0xe9c4cd801301ca)))) (q (q (q (w 0x4e002859f01b6 0x126c35283750dd5 0x1ac44918707119e 0xc06d88030b82) (w 0x5e2cf802b0642 0x116416081730e19 0x36c2cf859307ce 0x153c05088f88033)) (q (w 0x4d446385a70f72 0xeec38680390866 0x2ec400c839b0e0e 0xc8400b80ab01a2) (w 0xc002859f0056 0x170451e40198026 0x2fc01680710612 0x1e2c22c802b002e))) (q (q (w 0x643e182dd0ca6 0x4c00280db0b3e 0x4e3858013005e 0x3200bc99b00d1) (w 0xba009c0130162 0x1c2c00983ef07f2 0x168430b84a48027 0x11dc1fa800d012e)) (q (w 0x10c440787108033 0x4c08d86c50032 0x2a40ad808a8033 0x1e2c0e48047049e) (w 0xc07b8aa300da 0x167c23680df0236 0x4fc2bb83f501aa 0xd94246402988ee))))) (q (q (q (q (w 0x724127810f079a 0x21455d402b81be 0xac18c8391004a 0xa411c80bf003e) (w 0x37c09f846d0aee 0x64002859f15b6 0x46c06a840b07ea 0xf3c074801308ee)) (q (w 0x3400184f7001a 0x3544f180168027 0xfbc1d382e71002 0xb8c28140178b36) (w 0x3400980808033 0x9c421a8074803f 0x2adc515880f15e2 0x47401e402584be))) (q (q (w 0x21c05584310572 0x161c200801d064a 0xa60098708803b 0x7c12f84250dd5) (w 0x342015c0030e16 0xdf436080a3029a 0x166424180d30256 0x9401987130e0a)) (q (w 0x5840158005042e 0x9b400885a10c3a 0x1c2c40281130a26 0x97c001800d0052) (w 0x26b440e4011803e 0x28c046847d06da 0x1bac052801d0e26 0xcc2c3870500b6)))) (q (q (q (w 0x10040b088050226 0x7c12f8011091e 0xc00282170b42 0x19f2008c00d0052) (w 0x1c008875d0026 0x1c2a00ec00d0052 0x44010875f004a 0x740068029000e)) (q (w 0x8b402a89e6803f 0x156c0f981ed0c5a 0x167433b83a30d4e 0x9b41388049022e) (w 0x11ec03986590d16 0x3740b08513100a 0x7c24781e307be 0x16b412f830f01a6))) (q (q (w 0xc0028013003a 0x1c00880210ebe 0x3427b800d0052 0x1631f80038006) (w 0x1c3413a81450679 0x361f78703000f 0xb9c1718537001d 0x3407440118b36)) (q (w 0x7fc0088005079e 0xe9c0e38711046e 0xc117800307de 0x4600188ae801b) (w 0x20400680138e1e 0xc457874e801b 0x7e001822e803b 0x1c32006c00d0025)))))))) (q (q (q (q (q (q (w 0x9d43c184590cce 0x341f780170e1e 0x32009c0050e12 0xcc42a640179272) (w 0xa744e4828f04b2 0x1164232852b03c6 0x185c27b8783117e 0xc7c1a285e70b8a)) (q (w 0x100405e853d05b2 0x9d400680170e16 0x14009870f0006 0x8ac0498b048027) (w 0x132c092865f002a 0x5600181e3028a 0x18a00bc0330e09 0x1aa4352805902ce))) (q (q (w 0x1b92012caa11086 0x117c2ac82c30862 0x143c0128b37105e 0xdf404c81dd116a) (w 0x2f41da81a103c6 0x14074801709f6 0x96001800d0026 0x3da014c10d0625)) (q (w 0x12b406088311242 0xc8c08d86850c6e 0x13ec0d084c3058e 0x3cc37e402b8006) (w 0x185c02d811b0106 0xb6400685c50342 0xc05e84010a7a 0x30409e81a8805b)))) (q (q (q (w 0x2bec14e866303e2 0x1c2c08d81e31636 0xbc1368028805f 0xe44042836b0582) (w 0x11ac375870b0236 0x11e42ca853300b6 0x684015870d005a 0x14f418f80330b8a)) (q (w 0x13ec16c80bd0802 0x943858017001a 0xc009800501d2 0x7c381400d8e1e) (w 0xa1a006c011001a 0x4e2e2880f07fa 0x841fc830b000d 0x340108713001a))) (q (q (w 0x3f2003c709000a 0x16b4009818d04b2 0x3427b871104ea 0x1ac0768aa88027) (w 0x25d43a586bb027a 0x22d40ee80e7002a 0x3fc1e8802706a6 0x78c0e188f506fa)) (q (w 0x4c3af80650282 0x3427b80210e22 0x3438340138006 0x9c5ad832a802b) (w 0x9942188143047e 0x22d40c580bb1192 0x78c2e2837d00ae 0x2bec0bd829d0006))))) (q (q (q (q (w 0x186c00a870503c6 0x9d44618013091e 0x84002800709ee 0x340108713001a) (w 0x14e43b940078e06 0x1c3a009c5e70616 0xd3c2624007800e 0x99200ac27515a2)) (q (w 0x272447e837d0316 0x5409e84ff025e 0x13dc0f184c5159a 0x24e413a871109ae) (w 0xc23083cf001a 0x5e0dd8738802b 0x5c00a81bb0ebd 0x340108007000a))) (q (q (w 0x1e00188af0e1e 0x2d200ac0030335 0xc05c40178006 0x9e00181a0804b) (w 0xa32014c003026d 0x11dc23680e10006 0x166c1fa84b101aa 0x1d02001c3f50032)) (q (w 0xae16880198022 0x40a00cc0210031 0x1c385402d89f2 0x13dc081870c805f) (w 0x2440094033800a 0x443b9401387e2 0xb4009801c806b 0xd43888005005e)))) (q (q (q (w 0x1c4401780030066 0x1c3401187048007 0x16459b82d48027 0x7dc009805d0002) (w 0x22d403a841b0ab6 0x98414786a30d56 0x2bec58d829d04b2 0x1e0c23d852b08b2)) (q (w 0x168427b88bf0c2e 0x171401783cf0bce 0x144d781e304ea 0x1c32000c0030b5a) (w 0xe00185ad135e 0x4001800b0e1d 0x4341802e8003 0x14e41014003801a))) (q (q (w 0x341a34013801a 0x26bc047802f0002 0x14009810b0b5a 0x281a000c0010006) (w 0x35408d80038cde 0xbbc0cc830d01f6 0x4e32a83f508ea 0xcdc07b8017001d)) (q (w 0x197c06a80530236 0x50401189bd0192 0x78c00680010042 0x1e9200bc3f5000a) (w 0xc41a084bf0ae6 0x3c0128029056e 0x195404a89bd0f16 0x9c00b87790e9e)))))) (q (q (q (q (w 0x60a007c3f50002 0xbbc1fa84c30212 0x1f200bc40b0582 0x1ddc00ec0e1004a) (w 0x16c37e8477002e 0x3400080270042 0x1400784f907ea 0x1c2c2618012802f)) (q (w 0x4e0008779000e 0x72400a824d0201 0x35408d807d0aee 0x2401280290f4a) (w 0x11d4009877301c2 0xfd400780170ef2 0x1c000870b004e 0x1d94010804e8013))) (q (q (w 0x4003870b0012 0x9c02d4001801a 0xf3c1a3400989f2 0x34003870b0002) (w 0xc6c07540018022 0xdb4205811b01ea 0x8c39f852313ae 0x1d0401080d709ee)) (q (w 0xfd41e7800d0022 0x1c000873d000a 0x46261801a801f 0x1bc4008801d0e7d) (w 0x11dc3a283f50012 0x1cdc27c811b01aa 0x439e8005001e 0xc1934005800e)))) (q (w 0x1400580b7019e 0x11dc20580d50236 0x3c003873d07ea 0x400680190002) (w 0x1c000800d0056 0x3e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h44 h58 h59 h64 h76 h78 h79 h92 h114 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u56 := (R (R (R Z3957 u14 14) u78 78) u120 120)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1282 u81 81),(R u76 Z2262 76),Z3252⟩,⟨(R u79 Z331 79),Z1592,(R u79 Z2421 79),Z3559⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z1844 u44 44) u164 164),(R u114 Z2677 114),(R (R Z3944 u14 14) u78 78)⟩,⟨(R u85 Z1062 85),(R u56 Z2030 56),(R u121 (R u114 Z2977 114) 121),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3318⟩,⟨(R u1 Z421 1),Z1712,Z2482,Z3649⟩,⟨Z883,Z1905,Z2806,Z4027⟩,⟨(R u85 Z1109 85),(R u57 Z2074 57),Z3052,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1452 21),(R Z2351 u14 14),Z3418⟩,⟨Z512,Z1765,(R u114 Z2593 114),Z3754⟩,⟨Z943,(R u101 Z1941 101),(R u56 Z2862 56),Z4062⟩,⟨(R u85 Z1159 85),Z2150,(R u121 Z3144 121),(R u85 Z1159 85)⟩⟩,⟨⟨(R Z165 u12 12),(R u32 Z1515 32),Z2388,Z3491⟩,⟨(R u79 Z556 79),Z1801,Z2644,Z3866⟩,⟨(R Z983 u81 81),(R u101 Z1995 101),(R u121 Z2932 121),Z4124⟩,⟨(R u32 Z1199 32),Z2217,Z3208,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1296,Z2266,Z3261⟩,⟨(R u79 Z344 79),(R u79 Z1598 79),(R u79 Z2427 79),Z3610⟩,⟨(R u79 Z772 79),Z1866,(R u114 Z2689 114),(R (R Z3951 u14 14) u78 78)⟩,⟨(R u21 Z1077 21),Z2044,(R u121 (R u114 Z2981 114) 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1368 92),(R u101 Z2317 101),Z3322⟩,⟨(R u65 Z450 65),(R (R Z1735 u33 33) u50 50),Z2486,Z3665⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1910 37),(R u56 Z2814 56),Z4034⟩,⟨(R u21 Z1130 21),(R u121 Z2096 121),Z3099,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1462 21),Z2358,Z3428⟩,⟨(R (R Z534 u12 12) u15 15),Z1774,Z2610,Z3765⟩,⟨Z954,(R u37 Z1960 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4104⟩,⟨(R u85 Z1169 85),Z2167,Z3178,(R u85 Z1169 85)⟩⟩,⟨⟨(R u76 Z176 76),Z1544,(R Z2406 u15 15),Z3500⟩,⟨(R u92 (R u76 Z597 76) 92),(R Z1813 u97 97),(R u56 Z2652 56),Z3872⟩,⟨Z995,(R u101 Z2000 101),(R u121 Z2936 121),Z4132⟩,⟨Z1220,Z2221,Z3225,Z1220⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2270,Z3293⟩,⟨Z401,(R u32 Z1609 32),Z2437,Z3635⟩,⟨(R u79 Z776 79),(R u37 Z1873 37),(R u56 Z2768 56),(R (R Z3959 u14 14) u78 78)⟩,⟨(R u21 Z1082 21),Z2052,(R u121 Z3028 121),(R u21 Z1082 21)⟩⟩,⟨⟨Z87,(R u92 (R u76 Z1428 76) 92),Z2329,Z3327⟩,⟨(R (R Z480 u12 12) u14 14),Z1751,(R u121 (R u114 Z2516 114) 121),Z3690⟩,⟨(R u114 Z925 114),(R u37 Z1914 37),(R Z2832 u53 53),Z4047⟩,⟨(R u21 Z1141 21),(R u121 Z2109 121),(R u57 Z3112 57),(R u21 Z1141 21)⟩⟩,⟨⟨Z139,(R u85 Z1490 85),Z2369,Z3449⟩,⟨(R u79 (R u76 Z543 76) 79),(R Z1787 u33 33),(R (R Z2618 u59 59) u179 179),Z3811⟩,⟨(R Z962 u17 17),(R u37 Z1971 37),(R u57 Z2924 57),Z4112⟩,⟨(R u32 Z1187 32),Z2188,(R (R Z3183 u58 58) u190 190),(R u32 Z1187 32)⟩⟩,⟨⟨Z180,(R u32 Z1557 32),(R u79 Z2412 79),Z3506⟩,⟨(R u92 (R u76 Z605 76) 92),Z1819,Z2656,Z3902⟩,⟨(R (R Z1015 u28 28) u148 148),(R u56 Z2017 56),(R u121 Z2941 121),Z4140⟩,⟨(R u57 Z1242 57),Z2254,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1352,(R u37 Z2284 37),(R (R Z3314 u96 96) u120 120)⟩,⟨Z405,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3642⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 Z1889 101),(R u114 Z2797 114),Z4022⟩,⟨(R u85 Z1105 85),(R Z2061 u120 120),(R u121 Z3038 121),(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u92 (R u76 Z1440 76) 92),Z2340,Z3357⟩,⟨(R u76 Z499 76),(R u114 Z1755 114),(R u114 Z2589 114),Z3747⟩,⟨(R Z930 u81 81),(R u101 Z1936 101),Z2852,Z4054⟩,⟨(R Z1154 u151 151),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3132 121),(R Z1154 u151 151)⟩⟩,⟨⟨Z157,(R u32 Z1504 32),Z2382,Z3473⟩,⟨(R u76 Z547 76),Z1797,Z2639,Z3823⟩,⟨Z972,(R u101 Z1985 101),(R u57 Z2928 57),Z4117⟩,⟨(R u32 Z1193 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3204,(R u32 Z1193 32)⟩⟩,⟨⟨(R u76 Z185 76),Z1566,Z2416,Z3522⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R Z1839 u44 44) u164 164),(R u56 Z2666 56),Z3915⟩,⟨(R u21 Z1044 21),(R u56 Z2023 56),(R u121 Z2945 121),Z4166⟩,⟨(R Z1256 u17 17),(R u76 Z2258 76),Z3240,(R Z1256 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1288,Z2263,Z3258⟩,⟨(R u79 Z334 79),(R u79 Z1595 79),(R u79 Z2424 79),Z3560⟩,⟨(R u79 Z751 79),Z1845,Z2681,(R (R Z3945 u14 14) u78 78)⟩,⟨(R u85 Z1066 85),(R u56 Z2031 56),(R u121 Z2978 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3319⟩,⟨(R Z429 u137 137),Z1723,Z2483,Z3651⟩,⟨Z894,(R u37 Z1906 37),(R u56 Z2811 56),Z4031⟩,⟨(R u85 Z1111 85),(R u57 Z2076 57),(R u92 Z3091 92),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1456 21),(R Z2353 u14 14),Z3420⟩,⟨Z528,Z1770,Z2594,Z3755⟩,⟨Z944,Z1957,(R u56 Z2863 56),Z4063⟩,⟨(R u85 Z1166 85),Z2164,(R Z3155 u117 117),(R u85 Z1166 85)⟩⟩,⟨⟨(R u76 Z172 76),Z1518,Z2390,Z3493⟩,⟨(R u79 Z557 79),Z1808,Z2645,Z3868⟩,⟨(R Z985 u81 81),(R u101 Z1996 101),(R u121 Z2933 121),Z4126⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2218,Z3209,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1305,(R u76 Z2267 76),Z3262⟩,⟨(R Z349 u69 69),(R u79 Z1599 79),(R u79 Z2428 79),Z3612⟩,⟨(R u79 Z773 79),Z1868,(R Z2698 u120 120),(R (R Z3952 u14 14) u78 78)⟩,⟨(R u21 Z1078 21),Z2046,(R u121 Z2982 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1384,(R u101 Z2320 101),Z3323⟩,⟨Z459,(R (R Z1737 u33 33) u50 50),Z2487,Z3666⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1911 37),(R u56 Z2815 56),Z4038⟩,⟨(R u21 Z1131 21),(R u121 Z2100 121),Z3105,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1475 85),Z2361,Z3430⟩,⟨(R u79 (R u76 Z539 76) 79),Z1775,Z2613,Z3769⟩,⟨Z956,(R u37 Z1961 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4105⟩,⟨(R u85 Z1170 85),Z2168,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1170 85)⟩⟩,⟨⟨Z177,(R (R Z1547 u78 78) u96 96),(R Z2408 u15 15),Z3501⟩,⟨(R u92 (R u76 Z599 76) 92),(R Z1814 u97 97),(R u56 Z2653 56),(R (R Z3896 u14 14) u78 78)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2009,(R u121 Z2937 121),Z4134⟩,⟨(R (R Z1230 u96 96) u120 120),Z2222,Z3227,(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2276,Z3296⟩,⟨Z402,(R u32 Z1614 32),Z2439,Z3637⟩,⟨Z777,(R u37 Z1875 37),(R u56 Z2769 56),(R (R Z3960 u14 14) u78 78)⟩,⟨(R u21 Z1083 21),Z2055,(R u121 Z3029 121),(R u21 Z1083 21)⟩⟩,⟨⟨Z88,(R u92 (R u76 Z1430 76) 92),Z2330,Z3328⟩,⟨(R (R Z481 u12 12) u14 14),(R u114 Z1752 114),(R u114 Z2579 114),Z3742⟩,⟨(R u114 Z927 114),(R u101 Z1932 101),Z2849,Z4048⟩,⟨(R u21 Z1142 21),(R Z2112 u97 97),(R u57 Z3117 57),(R u21 Z1142 21)⟩⟩,⟨⟨Z141,(R u85 Z1493 85),Z2372,Z3469⟩,⟨(R u79 (R u76 Z544 76) 79),(R Z1788 u33 33),(R (R Z2619 u59 59) u179 179),Z3816⟩,⟨Z968,(R u37 Z1972 37),(R u57 Z2925 57),Z4113⟩,⟨Z1188,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1188⟩⟩,⟨⟨(R u76 Z181 76),(R u32 Z1558 32),Z2413,Z3517⟩,⟨(R u92 (R u76 Z610 76) 92),Z1822,Z2657,Z3906⟩,⟨(R u92 Z1020 92),(R u56 Z2019 56),(R u121 Z2942 121),Z4151⟩,⟨(R u57 Z1245 57),Z2255,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1353,(R u37 Z2287 37),(R (R Z3315 u96 96) u120 120)⟩,⟨(R u1 Z408 1),(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 Z1891 101),(R u114 Z2798 114),Z4023⟩,⟨(R u85 Z1106 85),Z2064,(R u121 Z3039 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R u92 Z1442 92) u96 96),Z2341,Z3412⟩,⟨(R u76 Z500 76),(R u114 Z1757 114),(R u114 Z2590 114),Z3749⟩,⟨Z936,(R u101 Z1937 101),(R (R Z2853 u117 117) u120 120),Z4055⟩,⟨(R u85 Z1156 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3137 121),(R u85 Z1156 85)⟩⟩,⟨⟨Z160,Z1507,Z2383,Z3475⟩,⟨(R u76 Z548 76),Z1798,Z2641,Z3824⟩,⟨Z980,(R u101 Z1986 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4121⟩,⟨Z1194,Z2201,Z3205,Z1194⟩⟩,⟨⟨(R u76 Z187 76),Z1571,(R u79 Z2417 79),Z3524⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1841 u164 164),Z2667,Z3916⟩,⟨(R u21 Z1046 21),(R u56 Z2025 56),(R u121 Z2973 121),Z4167⟩,⟨(R u121 Z1274 121),(R u76 Z2259 76),Z3245,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1293,(R u76 Z2264 76),Z3259⟩,⟨(R u79 Z335 79),(R u79 Z1596 79),Z2425,Z3602⟩,⟨(R u79 Z760 79),Z1850,Z2683,(R (R Z3949 u14 14) u78 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2033,(R u121 Z2979 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2313 101),Z3320⟩,⟨(R u65 Z434 65),Z1727,Z2484,Z3661⟩,⟨Z897,(R u37 Z1907 37),(R u56 Z2812 56),Z4032⟩,⟨(R u85 Z1112 85),(R u57 Z2080 57),(R u92 Z3096 92),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1458 21),(R Z2354 u14 14),Z3424⟩,⟨Z532,Z1771,Z2600,Z3756⟩,⟨Z945,Z1958,(R u56 Z2875 56),Z4064⟩,⟨(R u85 Z1167 85),Z2165,Z3158,(R u85 Z1167 85)⟩⟩,⟨⟨Z173,(R Z1525 u14 14),Z2394,Z3495⟩,⟨Z558,Z1810,Z2646,Z3870⟩,⟨Z989,(R u101 Z1997 101),(R u121 Z2934 121),Z4130⟩,⟨(R u56 Z1201 56),Z2219,Z3210,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u76 Z2268 76),Z3263⟩,⟨Z371,(R Z1601 u96 96),Z2429,Z3613⟩,⟨(R u79 Z774 79),Z1869,Z2753,(R (R Z3954 u14 14) u78 78)⟩,⟨(R u21 Z1080 21),Z2048,(R u121 Z3026 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1393,(R u101 Z2322 101),Z3325⟩,⟨Z469,Z1749,Z2488,Z3668⟩,⟨(R u114 Z922 114),(R u37 Z1912 37),Z2823,Z4041⟩,⟨(R u21 Z1133 21),(R u121 Z2102 121),(R u57 Z3106 57),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1481 85),Z2366,Z3441⟩,⟨(R u76 Z541 76),Z1782,(R (R Z2615 u59 59) u179 179),Z3773⟩,⟨(R Z957 u17 17),(R u37 Z1969 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4107⟩,⟨(R u85 Z1171 85),Z2169,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1171 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1553,Z2409,Z3503⟩,⟨(R u92 (R u76 Z601 76) 92),(R Z1817 u97 97),(R u56 Z2654 56),Z3900⟩,⟨(R (R Z1013 u28 28) u148 148),Z2011,(R u121 Z2939 121),Z4138⟩,⟨Z1235,Z2252,Z3231,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1339,(R u37 Z2278 37),Z3302⟩,⟨Z403,(R u32 Z1620 32),Z2444,Z3639⟩,⟨(R u32 Z797 32),(R u37 Z1879 37),(R (R Z2778 u50 50) u53 53),Z4017⟩,⟨(R u21 Z1085 21),(R Z2058 u120 120),(R u121 Z3036 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u92 (R u76 Z1434 76) 92),Z2332,Z3351⟩,⟨(R u76 Z488 76),Z1753,(R u114 Z2586 114),Z3745⟩,⟨(R u114 Z928 114),(R u101 Z1933 101),Z2850,Z4049⟩,⟨(R u21 Z1143 21),Z2117,(R u57 Z3118 57),(R u21 Z1143 21)⟩⟩,⟨⟨Z147,Z1500,(R Z2379 u78 78),Z3470⟩,⟨(R u79 (R u76 Z545 76) 79),(R Z1791 u33 33),Z2630,Z3817⟩,⟨Z969,(R u37 Z1974 37),(R u57 Z2926 57),Z4114⟩,⟨(R u56 Z1189 56),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3187,(R u56 Z1189 56)⟩⟩,⟨⟨(R u76 Z182 76),(R u32 Z1560 32),Z2414,Z3519⟩,⟨(R u92 (R u76 Z611 76) 92),Z1825,(R u56 Z2664 56),Z3907⟩,⟨(R u92 Z1024 92),Z2020,(R u121 Z2943 121),Z4152⟩,⟨(R u57 Z1248 57),(R u76 Z2256 76),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1355,(R u37 Z2290 37),(R (R Z3316 u96 96) u120 120)⟩,⟨(R u1 Z414 1),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u79 Z812 79),(R u101 Z1895 101),Z2799,Z4024⟩,⟨(R u85 Z1107 85),(R u57 Z2067 57),(R u121 Z3040 121),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1447,Z2343,Z3415⟩,⟨(R u76 Z501 76),(R u114 Z1758 114),(R u114 Z2591 114),Z3752⟩,⟨Z941,(R u101 Z1939 101),(R (R Z2855 u117 117) u120 120),Z4056⟩,⟨(R u85 Z1157 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3138 121),(R u85 Z1157 85)⟩⟩,⟨⟨(R Z162 u12 12),(R u32 Z1511 32),Z2385,Z3488⟩,⟨(R u79 Z551 79),Z1799,Z2642,Z3825⟩,⟨Z981,(R u101 Z1987 101),(R u121 Z2930 121),Z4122⟩,⟨(R u56 Z1195 56),Z2207,Z3206,(R u56 Z1195 56)⟩⟩,⟨⟨Z285,(R Z1579 u15 15),(R u79 Z2418 79),Z3525⟩,⟨(R u79 Z657 79),(R (R Z1842 u44 44) u164 164),(R u114 Z2675 114),Z3917⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u56 Z2028 56),(R u121 (R u114 Z2974 114) 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1277 121),Z2260,Z3246,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1294,(R u76 Z2265 76),Z3260⟩,⟨(R u79 Z343 79),Z1597,(R u79 Z2426 79),Z3606⟩,⟨(R u79 Z771 79),Z1865,(R u114 Z2687 114),(R (R Z3950 u14 14) u78 78)⟩,⟨Z1076,Z2042,(R u121 (R u114 Z2980 114) 121),Z1076⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3321⟩,⟨(R u65 Z449 65),Z1730,Z2485,Z3663⟩,⟨Z900,(R u37 Z1908 37),(R u56 Z2813 56),Z4033⟩,⟨Z1129,(R u121 Z2093 121),(R u92 Z3097 92),Z1129⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1461 21),Z2356,Z3427⟩,⟨(R (R Z533 u12 12) u15 15),Z1773,Z2606,Z3757⟩,⟨Z946,(R u37 Z1959 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4103⟩,⟨(R u85 Z1168 85),Z2166,Z3168,(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1533,Z2399,Z3496⟩,⟨(R u92 (R u76 Z594 76) 92),Z1811,Z2647,Z3871⟩,⟨Z992,(R u101 Z1998 101),(R u121 Z2935 121),Z4131⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2220,Z3211,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u76 Z2269 76),Z3291⟩,⟨(R Z376 u136 136),(R u32 Z1608 32),Z2435,Z3632⟩,⟨(R u79 Z775 79),Z1870,(R u56 Z2767 56),(R (R Z3958 u14 14) u78 78)⟩,⟨(R u21 Z1081 21),Z2050,(R u121 Z3027 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 (R u76 Z1423 76) 92),Z2325,Z3326⟩,⟨Z479,(R u114 Z1750 114),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3670⟩,⟨(R u114 Z924 114),(R u37 Z1913 37),Z2824,Z4043⟩,⟨(R u21 Z1140 21),(R u121 Z2106 121),(R u57 Z3111 57),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1487 85),Z2367,Z3447⟩,⟨(R u76 Z542 76),Z1785,(R (R Z2616 u59 59) u179 179),Z3774⟩,⟨(R Z959 u17 17),(R u37 Z1970 37),(R u57 Z2923 57),Z4111⟩,⟨Z1182,Z2170,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1182⟩⟩,⟨⟨Z179,(R u32 Z1554 32),Z2411,Z3505⟩,⟨(R u92 (R u76 Z603 76) 92),Z1818,Z2655,Z3901⟩,⟨(R (R Z1014 u28 28) u148 148),Z2016,(R u121 Z2940 121),Z4139⟩,⟨(R u57 Z1239 57),(R u76 Z2253 76),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1341,(R u37 Z2281 37),(R (R Z3312 u96 96) u120 120)⟩,⟨Z404,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3641⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u114 Z2796 114),Z4018⟩,⟨(R u85 Z1103 85),(R Z2060 u120 120),(R u121 Z3037 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u92 (R u76 Z1436 76) 92),Z2335,Z3352⟩,⟨(R u76 Z489 76),(R u114 Z1754 114),(R u114 Z2588 114),Z3746⟩,⟨(R u114 Z929 114),(R u101 Z1934 101),Z2851,Z4053⟩,⟨(R u21 Z1144 21),Z2135,(R Z3129 u53 53),(R u21 Z1144 21)⟩⟩,⟨⟨Z151,(R u32 Z1501 32),(R Z2380 u78 78),Z3471⟩,⟨(R u76 Z546 76),Z1796,Z2636,Z3820⟩,⟨Z971,(R Z1983 u167 167),(R u57 Z2927 57),Z4115⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3198,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u76 Z184 76),(R u32 Z1562 32),(R u79 Z2415 79),Z3521⟩,⟨(R u76 Z613 76),Z1831,(R u56 Z2665 56),Z3908⟩,⟨Z1038,Z2022,(R u121 Z2944 121),Z4153⟩,⟨(R u57 Z1251 57),Z2257,Z3239,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1358,(R Z2299 u173 173),Z3317⟩,⟨(R u1 Z420 1),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2480,Z3647⟩,⟨(R u76 Z821 76),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2803 u117 117) u120 120),Z4025⟩,⟨(R u85 Z1108 85),(R u57 Z2070 57),(R u121 Z3041 121),(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1449 21),Z2346,Z3417⟩,⟨(R Z510 u78 78),(R Z1760 u97 97),(R u114 Z2592 114),Z3753⟩,⟨Z942,(R u101 Z1940 101),(R (R Z2856 u117 117) u120 120),Z4058⟩,⟨(R u85 Z1158 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3143 121),(R u85 Z1158 85)⟩⟩,⟨⟨(R Z163 u12 12),(R u32 Z1513 32),Z2387,Z3489⟩,⟨Z554,Z1800,Z2643,Z3854⟩,⟨Z982,(R u101 Z1988 101),(R u121 Z2931 121),Z4123⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2214,Z3207,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u79 Z1591 79),Z2420,Z3557⟩,⟨(R u79 Z660 79),(R (R Z1843 u44 44) u164 164),(R u114 Z2676 114),(R (R Z3943 u14 14) u78 78)⟩,⟨(R u85 Z1060 85),Z2029,(R u121 Z2975 121),(R u85 Z1060 85)⟩,⟨(R u121 Z1280 121),Z2261,Z3251,(R u121 Z1280 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
