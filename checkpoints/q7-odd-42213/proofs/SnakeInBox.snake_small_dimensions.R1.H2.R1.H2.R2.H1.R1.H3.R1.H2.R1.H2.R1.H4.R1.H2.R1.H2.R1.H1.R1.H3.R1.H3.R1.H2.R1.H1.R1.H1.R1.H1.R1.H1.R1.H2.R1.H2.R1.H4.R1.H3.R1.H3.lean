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
private def s2601304 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819325083) (lf 69825498701903) (lf 3309875)) (node (lf 3556941843) (lf 46734412128261) (lf 66528037642313) (lf 1597603)) (node (lf 56627600613383) (lf 14832738501) (lf 67076786634802) (lf 15436636262)) (node (lf 1450033) (lf 51682885648454) (lf 9335178535360133824700) (lf 1450033))) (node (node (lf 1089541) (lf 1024061) (lf 17114587343) (lf 3162443)) (node (lf 4093911067) (lf 56630687948871) (lf 1941739) (lf 11274838056)) (node (lf 468400752277356552) (lf 16040730831) (lf 2040053) (lf 15772221512)) (node (lf 3557187603) (lf 1745097) (lf 9445881521099197104318) (lf 3557187603))) (node (node (lf 11208351879) (lf 11732696719070832541742) (lf 1892579) (lf 3228003)) (node (lf 270353) (lf 468414498119122952) (lf 69826572574823) (lf 109963242962996)) (node (lf 1053944579064430754) (lf 62127843385361) (lf 2039929) (lf 14362173526)) (node (lf 29140413874196) (lf 14698569883) (lf 3318163) (lf 29140413874196))) (node (node (lf 13892706439) (lf 34088887386144) (lf 495453140528185382) (lf 3277179)) (node (lf 10773096719422698307588) (lf 1695939) (lf 1144045712696787118) (lf 123157516910646)) (node (lf 4228259887) (lf 14295916691) (lf 17114816699) (lf 138553901154406)) (node (lf 1499305) (lf 68725718556749) (lf 3227941) (lf 1499305)))) (node (node (node (lf 548883) (lf 1548349) (lf 12913288357932669026382) (lf 3350935)) (node (lf 5704425477) (lf 14295834821) (lf 16712016103) (lf 15033720928)) (node (lf 88859811120685952352403462) (lf 14832738445) (lf 2056439) (lf 1597552)) (node (lf 3288703017) (lf 1108007568553951430) (lf 69827243532351) (lf 3288703017))) (node (node (lf 2483200005) (lf 8389107757) (lf 53332690051105) (lf 3293515)) (node (lf 4093911061) (lf 127007486189767) (lf 1941613) (lf 117659019165736)) (node (lf 876589) (lf 13893165199) (lf 2007253) (lf 139651399532616)) (node (lf 12282405043) (lf 2040009) (lf 141304359002337) (lf 12282405043))) (node (node (lf 40134925950983) (lf 12819292335) (lf 1099008067021586596) (lf 3309933)) (node (lf 303139) (lf 647245) (lf 69826572574767) (lf 126455917625396)) (node (lf 7315267629) (lf 123709085573265) (lf 2056315) (lf 138552827412566)) (node (lf 34638307680295) (lf 53332555817045) (lf 3211529) (lf 34638307680295))) (node (node (lf 114358941237388) (lf 565315) (lf 9076870068535266394278) (lf 116557896908816)) (node (lf 12148088997) (lf 1925339) (lf 62129722499121) (lf 12214730806)) (node (lf 7449468967) (lf 1744981) (lf 68727664902204) (lf 16643981419)) (node (lf 2039989) (lf 139103322218715) (lf 3211559) (lf 2039989)))) (node (node (node (lf 1335429) (lf 4094124085) (lf 140202833862871) (lf 3293509)) (node (lf 47832446984199) (lf 13758931077) (lf 16712016073) (lf 917539)) (node (lf 127005875364007) (lf 7449747535) (lf 2056419) (lf 16913031292)) (node (lf 7583703081) (lf 15101255881) (lf 69827176415294) (lf 7583703081))) (node (node (lf 13221798021) (lf 1564735) (lf 53332622934048) (lf 3293521)) (node (lf 270233571573268492) (lf 8486430125394151096454) (lf 13429734148749316948012) (lf 15771959336)) (node (lf 1433773) (lf 53331750412361) (lf 16712130791) (lf 14227955796)) (node (lf 12282388627) (lf 8255152219) (lf 3162371) (lf 12282388627))) (node (node (lf 9740205138888510980100) (lf 1144019321196298414) (lf 1099008067021340836) (lf 3285391)) (node (lf 1351843) (lf 876623) (lf 110620845065368920025317422) (lf 136351522422836)) (node (lf 7315365933) (lf 1728595) (lf 8523833435) (lf 15772418144)) (node (lf 34088551858214) (lf 6241869909) (lf 3227927) (lf 34088551858214))) (node (node (lf 1204243) (lf 1614019) (lf 9076870067985174806694) (lf 136349106503696)) (node (lf 12148056197) (lf 6241787981) (lf 508967238012370992) (lf 13422362691)) (node (lf 12819243183) (lf 46734747664404) (lf 141304224653533) (lf 17046683755)) (node (lf 4228358203) (lf 139103053717709) (lf 3326247) (lf 4228358203)))) (node (node (node (lf 1597575) (lf 499765) (lf 140202699612375) (lf 3227975)) (node (lf 12550627475) (lf 47834058006599) (lf 893035) (lf 16912769148)) (node (lf 26940786663461) (lf 7449862223) (lf 1859763) (lf 117661166649416)) (node (lf 97318457409704) (lf 2040023) (lf 140204578824383) (lf 97318457409704))) (node (node (lf 4764803079) (lf 8523341879) (lf 17248821471) (lf 3293535)) (node (lf 14899429518) (lf 57729796874311) (lf 15906480301) (lf 139649252048936)) (node (lf 1433763) (lf 62127843418185) (lf 17114783927) (lf 138552693194836)) (node (lf 33538661834789) (lf 4501428942933745877018) (lf 3227907) (lf 33538661834789))) (node (node (lf 9731956871) (lf 4094042145) (lf 61029808136231) (lf 3162491)) (node (lf 1351717) (lf 1695949) (lf 140203773452463) (lf 13087719478)) (node (lf 12684992653) (lf 6107619411) (lf 17114833147) (lf 139653010145376)) (node (lf 12282388647) (lf 6510321749) (lf 3244315) (lf 12282388647))) (node (node (lf 5570224147) (lf 1613893) (lf 62129454243881) (lf 12080021539)) (node (lf 25841275035655) (lf 5167947789) (lf 1007667) (lf 14362001475)) (node (lf 16040452263) (lf 1761367) (lf 9445872513900345131228) (lf 17046683760)) (node (lf 8254906427) (lf 53332690034775) (lf 3260715) (lf 8254906427))))) (node (node (node (node (lf 155653) (lf 12550824091) (lf 69825364451415) (lf 3162431)) (node (lf 5704425491) (lf 11953832472922519257092) (lf 66528037642281) (lf 13423108168)) (node (lf 56628540203047) (lf 15906480325) (lf 2023669) (lf 1925187)) (node (lf 3288719401) (lf 51682885648406) (lf 9445872510601273245884) (lf 3288719401))) (node (node (lf 1409359877) (lf 4094074925) (lf 9371954918371161194702) (lf 3195211)) (node (lf 6241394715) (lf 56630687883271) (lf 1958123) (lf 13087604776)) (node (lf 1044931881915957412) (lf 14027448463) (lf 2072821) (lf 13422690376)) (node (lf 3959873587) (lf 2040021) (lf 9445881518900173848766) (lf 3959873587))) (node (node (lf 13355835527) (lf 12819325111) (lf 15906709701) (lf 3309923)) (node (lf 6509830161) (lf 468418346611163144) (lf 62129856897103) (lf 116560312827956)) (node (lf 1417261) (lf 62128917192721) (lf 16712130793) (lf 15772336214)) (node (lf 32988905898004) (lf 16846119067) (lf 3326211) (lf 32988905898004))) (node (node (lf 13892968591) (lf 4161142816) (lf 135805726957799) (lf 3309947)) (node (lf 10773132750418740527108) (lf 1794255) (lf 62129856946257) (lf 126456051843126)) (node (lf 7449485359) (lf 14698602707) (lf 9372081034554964132026) (lf 139653412798566)) (node (lf 2039991) (lf 6241820749) (lf 3309861) (lf 2039991)))) (node (node (node (lf 9518817198302440767492) (lf 4094124085) (lf 12913288357382577635406) (lf 3178821)) (node (lf 5704687637) (lf 13490495621) (lf 15638257865) (lf 15436374118)) (node (lf 127005338443943) (lf 1695823) (lf 2023651) (lf 16643981379)) (node (lf 62125695672361) (lf 14430150857) (lf 69826438225983) (lf 62125695672361))) (node (node (lf 4630683653) (lf 139100906021045) (lf 53332689952801) (lf 3342667)) (node (lf 6241394709) (lf 127008023060679) (lf 68727060930637) (lf 123156577386536)) (node (lf 483375) (lf 16040845519) (lf 2007221) (lf 117661971955796)) (node (lf 12550840499) (lf 1117015867253227720) (lf 141304358969569) (lf 12550840499))) (node (node (lf 40134925950981) (lf 140200551833775) (lf 1062977070576468132) (lf 3342701)) (node (lf 319523) (lf 745549) (lf 69826438291535) (lf 12080472116)) (node (lf 4094009381) (lf 123709085556881) (lf 8523849851) (lf 139652339056726)) (node (lf 34638307680279) (lf 68725987057755) (lf 3326217) (lf 34638307680279))) (node (node (lf 936845489248256140) (lf 581699) (lf 8781695141208057757862) (lf 117657408552976)) (node (lf 11342749829) (lf 1053962173398220994) (lf 508967238281003088) (lf 136351656640566)) (node (lf 4228243471) (lf 51132995510293) (lf 68727664771132) (lf 16644923512)) (node (lf 2039977) (lf 139103053766869) (lf 3227943) (lf 2039977)))) (node (node (node (lf 1597573) (lf 68723570860085) (lf 140202833862863) (lf 3342661)) (node (lf 1252030384766599174) (lf 14295801989) (lf 15638012073) (lf 1335408)) (node (lf 127005875298439) (lf 6375989319) (lf 2056403) (lf 17046683715)) (node (lf 62125695639569) (lf 1843415) (lf 69826371108926) (lf 62125695639569))) (node (node (lf 107763146522757) (lf 4228341815) (lf 53332622835744) (lf 3211615)) (node (lf 414364153214615564) (lf 1646665) (lf 13429788191944845393964) (lf 11275206696)) (node (lf 1417379) (lf 62127843434569) (lf 16712130775) (lf 15772319828)) (node (lf 12550824083) (lf 6376087635) (lf 3187075) (lf 12550824083))) (node (node (lf 9887797121270329483268) (lf 4228358193) (lf 1892455) (lf 3309935)) (node (lf 1368227) (lf 745539) (lf 110621361578709332567638062) (lf 138550545711156)) (node (lf 12685025453) (lf 5839167571) (lf 8523833403) (lf 15033303136)) (node (lf 34088551858198) (lf 8389369947) (lf 3277079) (lf 34088551858198))) (node (node (lf 1543675923) (lf 1630403) (lf 1908841) (lf 139647641436176)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 508966138500743216) (lf 13423370312)) (node (lf 16040468655) (lf 414377900465750036) (lf 141304224653501) (lf 17047576702)) (node (lf 4094124083) (lf 1008927827197329612) (lf 3162411) (lf 4094124083)))) (node (node (node (lf 1335443) (lf 8389107765) (lf 17114587355) (lf 3260743)) (node (lf 14698111123) (lf 43435608825863) (lf 909419) (lf 17046986878)) (node (lf 468400752277372964) (lf 7449731087) (lf 1728691) (lf 123158724870216)) (node (lf 1466419) (lf 16711950549) (lf 9445881521099734106334) (lf 1466419))) (node (node (lf 2617434119) (lf 8523341871) (lf 1153045214564942032) (lf 3318163)) (node (lf 14899724442) (lf 44535120453641) (lf 139104127393965) (lf 100067638165556)) (node (lf 1532079) (lf 62128917192781) (lf 16577781975) (lf 139652204838996)) (node (lf 33538661720085) (lf 14967087323) (lf 3252619) (lf 33538661720085))) (node (node (lf 11745239183) (lf 34088887386144) (lf 495453140528414790) (lf 3187075)) (node (lf 29140078370853) (lf 1679555) (lf 131407143362735) (lf 109963377180726)) (node (lf 15906349229) (lf 5839151123) (lf 16980599003) (lf 15772467302)) (node (lf 1107989974220161190) (lf 68725987057741) (lf 3277083) (lf 1107989974220161190))) (node (node (lf 3025491222364862709779) (lf 46734412161093) (lf 66527500755017) (lf 12080930868)) (node (lf 56628003282983) (lf 7315628109) (lf 811091) (lf 14362894422)) (node (lf 12819226767) (lf 52232641470535) (lf 9445872513900345131196) (lf 138555109113976)) (node (lf 4501284810151336230938) (lf 69825498701915) (lf 3309867) (lf 4501284810151336230938))))) (node (node (node (node (lf 155655) (lf 16845856923) (lf 69825364418639) (lf 3277119)) (node (lf 46732801122323) (lf 11953868503918561476612) (lf 62129453998121) (lf 14228414548)) (node (lf 56628540137479) (lf 13758931085) (lf 2056437) (lf 1597547)) (node (lf 62125695688745) (lf 47834259308566) (lf 2089087) (lf 62125695688745))) (node (node (lf 2483101701) (lf 68723570810925) (lf 1843297) (lf 3244363)) (node (lf 4093861909) (lf 98531217785703672605851654) (lf 1925347) (lf 109962437656616)) (node (lf 385069) (lf 14966972615) (lf 16980549845) (lf 136352864600136)) (node (lf 3691405331) (lf 1843401) (lf 9408965512754617893054) (lf 3691405331))) (node (node (lf 13356032135) (lf 140200551866551) (lf 15906414757) (lf 3342691)) (node (lf 794657) (lf 468418346611146760) (lf 62129856897071) (lf 117659824472116)) (node (lf 3288703013) (lf 101553901283135817486237712) (lf 16712114409) (lf 14362214486)) (node (lf 1098981675319574692) (lf 9224371956933029675162) (lf 3350935) (lf 1098981675319574692))) (node (node (lf 1187857) (lf 4026925088) (lf 131407143297191) (lf 3342715)) (node (lf 95119098552453) (lf 1925327) (lf 62129856946225) (lf 12214689846)) (node (lf 4228243495) (lf 14698569875) (lf 2072701) (lf 917611)) (node (lf 1482921) (lf 8389369941) (lf 3326245) (lf 1482921)))) (node (node (node (lf 1106053) (lf 499771) (lf 140202833862875) (lf 3227973)) (node (lf 46732801122309) (lf 14295867589) (lf 15638257833) (lf 1335403)) (node (lf 127005875314855) (lf 5436465223) (lf 2023635) (lf 16644595832)) (node (lf 7583703085) (lf 16711868629) (lf 69827176546398) (lf 7583703085))) (node (node (lf 4630814725) (lf 139100905971885) (lf 53332622934096) (lf 3178833)) (node (lf 6241624097) (lf 127007083520135) (lf 68727060930605) (lf 126455112319016)) (node (lf 876591) (lf 16040714383) (lf 16443416757) (lf 123159530176596)) (node (lf 12148170899) (lf 1794139) (lf 141304291852512) (lf 12148170899))) (node (node (lf 40134926016521) (lf 17114325175) (lf 1099005867595432100) (lf 3211631)) (node (lf 417827) (lf 647235) (lf 69826438291503) (lf 15772057652)) (node (lf 3020201997) (lf 1008921229322191048) (lf 8389615707) (lf 126458870415456)) (node (lf 30239992635415) (lf 6510321755) (lf 3293453) (lf 30239992635415))) (node (node (lf 114361021636750) (lf 680003) (lf 9076843046387410583718) (lf 123154966773776)) (node (lf 12148121765) (lf 1679437) (lf 508967238281003056) (lf 138550679928886)) (node (lf 7449600047) (lf 50583239802948) (lf 68726725247036) (lf 16912449643)) (node (lf 136351657132200) (lf 139103322218709) (lf 3260711) (lf 136351657132200)))) (node (node (node (lf 1204359) (lf 8389107771) (lf 15101321423) (lf 3162439)) (node (lf 1252047976952643590) (lf 7822338331541218279556) (lf 1117020816129196200) (lf 16643981347)) (node (lf 6715398561535624495238) (lf 7449731143) (lf 2056371) (lf 17047249022)) (node (lf 7583703057) (lf 16711868617) (lf 141304358887647) (lf 7583703057))) (node (node (lf 1105927) (lf 8523341883) (lf 53332488618016) (lf 3244383)) (node (lf 14966546575) (lf 44535120453701) (lf 16980484301) (lf 136350717116456)) (node (lf 1532077) (lf 62128917192783) (lf 17114783975) (lf 14227996756)) (node (lf 6863008549520194945170) (lf 8255168603) (lf 3195139) (lf 6863008549520194945170))) (node (node (lf 95117487743109) (lf 4228358177) (lf 61029808365639) (lf 3342703)) (node (lf 1466531) (lf 876635) (lf 110621361574202983892762670) (lf 139650057355316)) (node (lf 12684992677) (lf 6107603027) (lf 8255135803) (lf 136354475212896)) (node (lf 30239925518358) (lf 53332555767885) (lf 3293463) (lf 30239925518358))) (node (node (lf 3422724115) (lf 1728707) (lf 66528037642343) (lf 11274616867)) (node (lf 1368103) (lf 6241755205) (lf 1007715) (lf 14227767363)) (node (lf 12819226791) (lf 50583239688212) (lf 141304224522429) (lf 16643981424)) (node (lf 8254890043) (lf 1135030266232520908) (lf 3195179) (lf 8254890043)))) (node (node (node (lf 1597587) (lf 499757) (lf 140202699579599) (lf 3293511)) (node (lf 14698373275) (lf 56630687899719) (lf 876643) (lf 98967321215016)) (node (lf 468396903785332744) (lf 4058707078566841466894) (lf 9224480056518695862450) (lf 126457259802696)) (node (lf 3691421747) (lf 1843413) (lf 9445881521099734106302) (lf 3691421747))) (node (node (lf 4764917767) (lf 69823216705591) (lf 1859683) (lf 3162467)) (node (lf 14899724430) (lf 44535120437257) (lf 1135037413930401964) (lf 12080144436)) (node (lf 1532067) (lf 62128917192777) (lf 16577781943) (lf 123159664394326)) (node (lf 32988906012708) (lf 14832853147) (lf 3260675) (lf 32988906012708))) (node (node (lf 13892722831) (lf 4161241136) (lf 495453140528414758) (lf 3195259)) (node (lf 29139809902597) (lf 1794253) (lf 140203773255855) (lf 116560447045686)) (node (lf 15906218125) (lf 14430150867) (lf 16980598971) (lf 15435956326)) (node (lf 1499317) (lf 6510321741) (lf 3178789) (lf 1499317))) (node (node (lf 14161240211) (lf 42336097181701) (lf 66527500754985) (lf 12215148598)) (node (lf 30239321546759) (lf 14832771277) (lf 811059) (lf 15033172035)) (node (lf 16040583343) (lf 52232641470487) (lf 9445872513900345000124) (lf 139654620758136)) (node (lf 12819341499) (lf 53332690001999) (lf 3326251) (lf 12819341499))))) (node (node (node (node (lf 548871) (lf 9224227824150620029082) (lf 12913153249393756520526) (lf 3309887)) (node (lf 3556941829) (lf 13758963909) (lf 66527500509225) (lf 14362632278)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 2007267) (lf 917571)) (node (lf 7583703087) (lf 51682885550102) (lf 69827243663455) (lf 7583703087))) (node (node (lf 4630585349) (lf 8389107765) (lf 53332690051153) (lf 3260747)) (node (lf 6241624091) (lf 98531217821735768159698950) (lf 2056427) (lf 116559507521576)) (node (lf 483373) (lf 16040714439) (lf 16980549813) (lf 138551887888456)) (node (lf 92484965266054652776169490) (lf 2040033) (lf 141304359002361) (lf 92484965266054652776169490))) (node (node (lf 108862792384647) (lf 17114325179) (lf 1099008067021586628) (lf 3178861)) (node (lf 6509830161) (lf 13490512069) (lf 69826572574799) (lf 123157382692916)) (node (lf 4094042157) (lf 101553901350691461298487312) (lf 17249018089) (lf 136353804124246)) (node (lf 1499191) (lf 1810525) (lf 3178761) (lf 1499191))) (node (node (lf 96766755192972) (lf 1597507) (lf 9076870068535266394310) (lf 92368640737296)) (node (lf 11611218085) (lf 1794243) (lf 62129722695729) (lf 15772074038)) (node (lf 3154436111) (lf 8043744303020015894674) (lf 68727664902236) (lf 1925232)) (node (lf 16711590057) (lf 8389369933) (lf 3162407) (lf 16711590057)))) (node (node (node (lf 1204357) (lf 8389107771) (lf 15101321435) (lf 3260741)) (node (lf 47832446984211) (lf 117111747289221) (lf 128108608430249) (lf 1925283)) (node (lf 127004935774343) (lf 6376005711) (lf 2023603) (lf 16912449603)) (node (lf 3288670225) (lf 1761493) (lf 69827176546366) (lf 3288670225))) (node (node (lf 13221601413) (lf 103916332548268) (lf 436900847076114464) (lf 3211601)) (node (lf 6241624085) (lf 7896134315035445444742) (lf 62129722466349) (lf 11275165736)) (node (lf 10994736881380318609442) (lf 1712209) (lf 17114800375) (lf 126458065109076)) (node (lf 12550856883) (lf 6376104027) (lf 141304157634784) (lf 12550856883))) (node (node (lf 9740061023700435124228) (lf 17114325167) (lf 1099008066618687652) (lf 3260783)) (node (lf 811043) (lf 745551) (lf 110621361578709332567834702) (lf 12080513076)) (node (lf 7315234853) (lf 941365585509941392) (lf 8389615675) (lf 15033262176)) (node (lf 34638307581975) (lf 68725718605909) (lf 3211543) (lf 34638307581975))) (node (node (lf 114361021636748) (lf 811075) (lf 9076870068535266164902) (lf 9664593936)) (node (lf 11611185285) (lf 5436448837) (lf 508967238280806448) (lf 139650191573046)) (node (lf 4058562945784431820814) (lf 50583239802900) (lf 141304224768221) (lf 16913358972)) (node (lf 1531963) (lf 139103322218701) (lf 3309863) (lf 1531963)))) (node (node (node (lf 1335431) (lf 4094074925) (lf 17114603743) (lf 3211591)) (node (lf 1270064576834265106) (lf 1630279) (lf 1925227) (lf 16644333688)) (node (lf 1384489) (lf 5302181903) (lf 1859795) (lf 116561655005256)) (node (lf 97318390276241) (lf 1761481) (lf 140204578824415) (lf 97318390276241))) (node (node (lf 1543577607) (lf 4228309039) (lf 15101321437) (lf 3277151)) (node (lf 12751945870) (lf 40136939708425) (lf 16980484269) (lf 138549740404776)) (node (lf 1925293) (lf 53331750395977) (lf 17114783959) (lf 136353669906516)) (node (lf 1482805) (lf 6376087579) (lf 3219847) (lf 1482805))) (node (node (lf 112161729912964) (lf 4228259873) (lf 61029808365607) (lf 3252619)) (node (lf 1859747) (lf 12175328519692063703106) (lf 140203773452495) (lf 12214362166)) (node (lf 15906218149) (lf 5704933395) (lf 114248139091603012690067514) (lf 138553498501216)) (node (lf 34088551759894) (lf 68725987057749) (lf 3326231) (lf 34088551759894))) (node (node (lf 3422740499) (lf 1859779) (lf 62129454243913) (lf 11275624488)) (node (lf 30239724216359) (lf 7315497029) (lf 1007699) (lf 14228676692)) (node (lf 11745419407) (lf 1098999269653364932) (lf 139104127525053) (lf 16912449648)) (node (lf 4228341811) (lf 1826911) (lf 3244331) (lf 4228341811)))) (node (node (node (lf 873787397950718084) (lf 8389107757) (lf 17114587351) (lf 3342663)) (node (lf 119859250946194) (lf 47833655336967) (lf 1007723) (lf 100066832859176)) (node (lf 468400752277372936) (lf 14966989007) (lf 16980582645) (lf 13422649416)) (node (lf 3959857203) (lf 16711852233) (lf 9445881521099733975230) (lf 3959857203))) (node (node (lf 4765048839) (lf 69823216672815) (lf 13060772241828601151522) (lf 3195235)) (node (lf 122058542629006) (lf 468418346611163204) (lf 1957999) (lf 13087703092)) (node (lf 1925307) (lf 53331750363153) (lf 16577650871) (lf 126458199326806)) (node (lf 32988906012692) (lf 14967070875) (lf 3293443) (lf 32988906012692))) (node (node (lf 11745222791) (lf 4161241120) (lf 468430992672604198) (lf 3219847)) (node (lf 29140078338053) (lf 1925325) (lf 1076488969238724782) (lf 117659958689846)) (node (lf 3288719399) (lf 14698586323) (lf 17114816731) (lf 136354877866086)) (node (lf 16711606453) (lf 8389402717) (lf 3195173) (lf 16711606453))) (node (node (lf 115460667555987) (lf 46734143692805) (lf 57731273269289) (lf 1335363)) (node (lf 56628540153895) (lf 14027432077) (lf 679987) (lf 15033983072)) (node (lf 16040452239) (lf 52232641372183) (lf 9445872513899808129212) (lf 139654889193596)) (node (lf 12685107355) (lf 69825498701911) (lf 3227955) (lf 12685107355))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe022abc49f0aad 0xff41c04781853a 0x11d437447838542 0x152c2c847858dc6) (w 0x1e261a983828f0f 0x1e2e2b384f706d9 0x15fa3c6c4f70b21 0x7522bfc5830a0a)) (q (w 0xe1a2c1c45f09fa 0x141c228478f853a 0x3dc0e8444b8896 0x17dc070812f047e) (w 0x16e42d985bb0bba 0x163a228c00b0b62 0x13e40e947918982 0x1e5627f83828f27))) (q (q (w 0x15e23cbc19d03a5 0x1e6e29287998ab2 0x27a3cec35306dd 0x17b23cfc1b1035e) (w 0x169c3cc45ed8ca2 0x1b4c36a87998a3e 0xea438b47a18da2 0xe8439b47a38746)) (q (w 0x1e8e3d187250f4b 0x1e9e1d483a70e35 0x1e9c3aa83a50e49 0x1ea61a983808f4f) (w 0x1aaa3d5c65f0c45 0x1ebe35387ad873a 0x1ad23d8c5590af9 0x15f23d9c1e503d2)))) (q (q (q (w 0x1ed62d48559045a 0x1ede38d83a10e59 0x1edc1d2839d0e2d 0x1c6c1cb873c8f73) (w 0xe4c1d287188f77 0xaac23647bb8f76 0xe0427b858c8f7b 0x1a740f586d08f7f)) (q (w 0x15642bd47c18f66 0x1f1611c85908f87 0x24a3e3c5a90f61 0x173c04a47c98b9e) (w 0x1b041d486d08f97 0x5ac0b381d08f9b 0x5ae0ce81c082cf 0x1f3e1e384a90b01))) (q (q (w 0x13e40cf858d0481 0x14bc299874a8fa3 0x17062e085d48fa7 0x175628f85250e6d) (w 0x1f5629385250d85 0xb5c2fd863b0c51 0xc6c3df47d7825e 0x17142fe4317862e)) (q (w 0x78435d431b825e 0x77434f45fd8d3a 0x18d22fec5fd03ca 0x175a2e8c5d10cae) (w 0x1c3400f45d78b8a 0x784372470d8d2e 0x7ac37547bf8d5e 0xea43a347d983c2))))) (q (q (q (q (w 0xe6438c47db872e 0x5023eec7db0e4a 0xd4c1b84245848a 0x1f862a885908fbf) (w 0x4ba3f1c4ff06e1 0x1e341c145fb8bf6 0xf7c113856a8fcb 0x8e40c882628fcf)) (q (w 0x1fae2a5856a8fd3 0x1fb60f181e90d75 0x1faa3f7c23903a1 0x6740de47f18436) (w 0xc941df84228fe7 0x11321dfc0bd016e 0x89c0de44238512 0x1fde27c856a8feb))) (q (q (w 0xe023fcc4ff037d 0xcf421947fb87fe 0xb5c3d5864c8ffb 0x46a400c4d10fff) (w 0x13e43e2480381b2 0x201e10c8264900b 0x166a404c19d03a1 0x195c2dc480b8ab2)) (q (w 0x12f2406c00b0bee 0x55e223844d02ae 0x13ca116c22d0281 0x8b2407c4470952) (w 0xb408e422d8456 0x16d42db87c89023 0x8c40e845b78016 0x20561ef84349027)))) (q (q (q (w 0xafa05fc09f017d 0x12a42234817890a 0x206e13c836c9033 0x112240ec4b5088d) (w 0x157428e481f896a 0x3a422448218366 0x209606284349047 0x2f405c820104a1)) (q (w 0x170e2e285c2904f 0x15aa2e2c1af0a39 0x182c14148298442 0xb5c310882b8b66) (w 0x20be2a58566905b 0x1472418c2391011 0x22c1b748338ab6 0x74241bc3d9106b))) (q (q (w 0x3d43f7483989f2 0xcfc21a483b833a 0x20fe0c88264907b 0x992420c33d0869) (w 0x15840a048438436 0x12140c8811e908b 0x121419e82c2908f 0x212e0ce81d49093)) (q (w 0x15a2426c4ad0ad1 0x16e4005484f89ca 0x148422345b98b76 0x12a413c878a8b77) (w 0x1952428c449089a 0xbdc2b348538636 0x16cc32384b090ab 0x50242bc2d70c42)))))) (q (q (q (q (q (w 0x203409748598216 0x216e27c81be901b 0x86c42ec19d037d 0x218619e82be90bf) (w 0x7422fbc5f7025d 0x189416b486389fa 0x219627b856a8c4b 0xf6421a486786da)) (q (w 0x21ae25b858090d3 0x1642436c4b70891 0x16c4005486f89f2 0x20ac2d845b38b66) (w 0xf6421845b18016 0x211625388449057 0x21c62af841b0b49 0xe121b2c3650a39))) (q (q (w 0x15642ce487386a6 0x21de1a9883690eb 0x214a43cc15b045d 0x16440b684d1046a) (w 0xa4c22648538b1a 0x21f612685a490f7 0x1f9a3fbc7f7037d 0xffc35c47e78a96)) (q (w 0x6c428e487f8d52 0x91c2d2488186c2 0x221606282629107 0x22260c888878472) (w 0x2f2445c3d90f39 0xabc0bb8175064a 0x7ac1cc83a9022a 0x78c022827301a6)))) (q (q (q (w 0x89c04581be808b 0x814101851c82eb 0x12b411285688407 0xb5c3d58632840b) (w 0x220a446c40b0f57 0x65413248838ac2 0x113406c81c2911f 0x224e18184489123)) (q (w 0x15aa44ac4a909d9 0x1e7244bc22707ca 0x226e045889987ca 0xe1444ec4fb08b5) (w 0x22861f2836e913f 0x11b2451c4c10b19 0x229629884890882 0x167a453c4d90281))) (q (q (w 0xc9c27048a9882e 0x132c26687d69157 0x22be27d845e915b 0x1182458c44108d1) (w 0x13d422d48b381fe 0x22de2a5858c916b 0x1dba45cc8af0709 0x130439748bb8af6)) (q (w 0x130445b48bd8e6a 0x230629a846c917f 0x2a461c53b08e1 0x13416245c38b86) (w 0x231e14e8384918b 0x2f2464c29d08c1 0x92c12248cb80b6 0x9860c88260848b))))) (q (q (q (q (w 0x19ba466c4c109d9 0x1b02467c191031e 0xcbc27948d1874a 0x22c45048d38952) (w 0x23562a5858e9143 0x235e24384830e45 0x21140a082470b3d 0x168428485a291b3)) (q (w 0x6d606a81b48b43 0x137a2b1c4a70ac5 0x9cc15844df8946 0xabe13982ae8563) (w 0xa521b3c27506cd 0x34c08a429584e2 0x138625184e0822b 0x3ca25ec4a10979))) (q (q (w 0x128c45540f381a2 0x12ce24c84b28b47 0x422258c4990961 0x32c08341098196) (w 0x69e06681a6820f 0xa0a142c2690509 0x9ac153428384d2 0xa9613582a4854f)) (q (w 0x1352269c49b09a5 0x126c26744d58936 0x134624d84d0899f 0x38221fc49d087d) (w 0x32407140e18192 0x1ed629387b481c7 0x108a40fc523103d 0x148c43644238a52)))) (q (q (q (w 0x21ee294887a90db 0x22b218bc405062d 0x6743e848ab8936 0x114606484508fa3) (w 0x2a2dfc5bf0015 0x16f400545b58b6a 0x16f62f9812e8017 0x4ba2f9c5f5025d)) (q (w 0x17fc0d3412f8bf2 0x69e30081a68beb 0xb5a2fcc62105ad 0x189c16b45ff8c46) (w 0x188631482d68c03 0x10fa16bc62b05ad 0x191421f46238c82 0x18a631f843e8c4f))) (q (q (w 0x10fa315c643087d 0x19842ab443f8c7a 0x18fe33285568c7b 0x155a320c65d0aad) (w 0x19642ab46438cc6 0x180e32d86028aaf 0x18522f3c65b0bcd 0x196c2de46158cb6)) (q (w 0x17e632d85f88b7b 0x155a21fc65b087d 0x197c2ef45578cb6 0x16d632f85b48bbf) (w 0x17fa2f9c65f0be5 0x197c31445ff8cbe 0x190632f86408c53 0x17aa2f0c6570bc1))))))) (q (q (q (q (q (q (w 0x195c30645eb8cae 0x186632b86188c1b 0x188a2fac6570be9 0x194432746238cae) (w 0x183e328860e8c8b 0x2a30dc6510c35 0x1944097400b8ca2 0x18063288600825f)) (q (w 0x18422e6c63b0b99 0x18ec30e46118c76 0x18c631d86308c3b 0x16fa31cc63b0c71) (w 0x18ec31045bf8c76 0x179630485e48c43 0x172a2f8c6090be1 0xb8400f45cb8c12))) (q (q (w 0x9d613a801e85c3 0x7a138c271003d 0x99c00f46098e0a 0x9ce139801e84cf) (w 0x7a13bc277003d 0xb9c00f42db85b6 0x18ee351801e85cf 0x7a327c6f3003d)) (q (w 0x1c4400f46518dee 0x196638a801e8caf 0x7a32dc709003d 0x1b6400f465d8df6) (w 0x1986380801e8cbf 0x7a331c6ff003d 0x74175401f8d7e 0x199634082ea803b)))) (q (q (q (w 0xbaa009c01305d5 0x1a3c33240198032 0x1826346860885d7 0x9da133c67f04cd) (w 0x33c313427781ae 0x18ae067862a8c4f 0x18a221fc0cf087d 0x33c3114629819e)) (q (w 0x188e33b863a819f 0x194231dc6830c9d 0x1a6432b464f8d0a 0x195e34d86588ca3) (w 0x197232cc6930cb5 0x19f432f465b8d0e 0x197e34586608cbb 0x7a330c6890cc5))) (q (q (w 0x67c406401f8cf6 0x70c0df80dd0342 0x6400e870c8cc7 0x11b2332c76b0026) (w 0x1a0e08686818a7a 0xdc2351c15b0af9 0xa7436446bf8116 0xa7c2dc46d98d82)) (q (w 0x1bce1c1838706b6 0x99237bc10d08d1 0x5ec03346fb8412 0xcf4162417b82e2) (w 0x1c062ac859e8dff 0x1f82382c4bf09d9 0xcec16b470987f6 0x1f3c2794711866a))))) (q (q (q (q (w 0x126c2764715886a 0x32408d47cf8932 0x192425940cb8196 0x6940e948ad8c42) (w 0x23761e4836c91b7 0x46a46fc3fb0861 0x13fc0e948e18212 0x237e1e688de91c7)) (q (w 0x117a472c30500ad 0xc1c2be48e781fe 0x23a607e81d4860f 0x1dcc00980190cad) (w 0x23b625484ea91d7 0x13aa477c33b0869 0x1db2478c4990936 0x23ce24c849f0ad2))) (q (q (w 0x140247ac49f0acd 0x153c2b548f78346 0x14dc2d24215842a 0x5840b1858e91f3) (w 0x9b4134836c91f7 0x5840b1859291fb 0x127c24d858e91ff 0x57c41c88fa9203)) (q (w 0x17e4316483982c2 0x240e12687008c5b 0x75a482c4fd08bd 0x23d2483c16102be) (w 0x51c2b648f58932 0xec01e845e828f 0x71428a857c9213 0x127c24d858c9217)))) (q (q (q (w 0x8d42a98590921b 0x242e293890a921f 0x15e2488c52d0e71 0xc442c649138952) (w 0x1bba48ac4010866 0xa408e4917883e 0x51e0a481469233 0x244248dc5af0b3d)) (q (w 0x154c2c749118a4e 0x1bd41c586f0923b 0x247e07a81da8717 0x1e2e17782f30f15) (w 0x17ea490c54d0ad5 0x98a491c1830312 0x6432d49258476 0x249e3a1801d0026))) (q (q (w 0x1692302c6050481 0x2941dc45118a22 0x24a61aa836c814b 0x47a402c80503a5) (w 0xf7c21840f981f2 0x24b61ef88289257 0x24be20083fb0c41 0xfee20083fb0c49)) (q (w 0x23aa46ec35511b9 0x10c2475c773003a 0x107c39d4931878e 0x24d62d387c29267) (w 0x1d9c00e80190cb1 0x24e610f8264926f 0x452402c2391009 0x456236846702f2)))))) (q (q (q (q (q (w 0x24d249dc0ff0235 0x1640334307860e 0x24fe47e86f4927b 0x19224a0c41f0b49) (w 0x192625882830c22 0x250e1b781510056 0x251611b810303a1 0x116a4a3c10503a9)) (q (w 0x11724a4c311061a 0x152427a85a5097e 0x114234494b8ad6 0x2536297804588ce) (w 0x10ca4a7c21b0ad1 0x3144154951867e 0x255629c887492a7 0x15ea4abc4a90895))) (q (q (w 0x13042c94959896e 0x257618a82a492b7 0x1aca457c8af0f01 0x11141bb495f8902) (w 0x122422085ba888b 0x122422080448b77 0xc5c18e49618a62 0xc762638299062f)) (q (w 0x225a4b1c52f0e01 0xfe421848978a96 0x51c13249658796 0xecc1b74147843e) (w 0x110428e43b3875e 0x7524b4c52112cf 0x213c2c7496b81fe 0x25b60f486bc909f)))) (q (q (q (w 0x254a4b7c3a70df9 0xf9447e497187fe 0x16840bf80bc92e7 0x25de41b86f492eb) (w 0x15f24bcc08b0fbd 0x1204430497b8a46 0x24fa4bec26904d6 0x260637a897f87b2)) (q (w 0x26044be83a10de1 0x260e10c81be9303 0x26043834985833a 0x135c15484669303) (w 0xda44bf42a98a6a 0x9b413587fa92ff 0x2626062825e930f 0x262e062822104bd))) (q (q (w 0xe2a0fac1f511ed 0x1bf4383897d12fe 0x25fe4c086fc8717 0x2606136826b0709) (w 0x102428086390c85 0x97c11c82330396 0x24fc4b980af0156 0x9a413682cd0fbe)) (q (w 0xe0437a82d304de 0xe74212826d04d6 0x25fc1c986f91302 0x148c2bc46d78dae) (w 0x25ce0458982927f 0x9b435f497f833a 0x105c2d046bf84d2 0x263e21085a0931b))))) (q (q (q (q (w 0xdca4c8c5e101c1 0x25b4134826d0116 0x1c2c1d186f507b2 0x1b5c385896f0dae) (w 0x1b5e2d3896286e7 0x116a4b1c23904bd 0x152c3e2496d897e 0x264e25c80f292df)) (q (w 0x1a84383833d102d 0xe9c37886fd03d6 0x205e134826b0752 0x2656136826b0701) (w 0x1c1a4cbc3ff12dd 0x43c460497d92fa 0x2352156c2ad0882 0x30413248c18982))) (q (q (w 0x266e220844c9333 0x16824cec23904b9 0x2132190c31f0642 0x8e40e9484d843e) (w 0xd04278499f833a 0x14c44b449a1832a 0x268e0c884f092d3 0x10d24d2c2310175)) (q (w 0x82412f49a7878e 0x26ae06288069353 0x15b24d6c3d706d9 0x7741b949af8432) (w 0x26ce10c825e9363 0x24a4dac23104b9 0x1c16684090ba2 0xdcc0e382d30012)))) (q (q (q (w 0x9b413583850702 0x1bf41c986f90b0a 0x25da004c97d000f 0x1af400486f10742) (w 0x1e003826d1362 0xdcc00381e30e15 0xe744bc86f4800f 0x9b413587fb0dfa)) (q (w 0xe2a004c6bd04d2 0x77400486f90726 0x1c2c003871306e6 0x14e443e4007902e) (w 0x9ae3ca81d48013 0x64009801d0c9d 0x1cc406426d8e66 0x7444a281d50466))) (q (q (w 0x11ac29d82ae859b 0xebc16b42d388d2 0x14f42e2438b85f6 0x8f411f87d68b8b) (w 0x203601880f28ba3 0xafa40bc4410d05 0x12ac19c856705ea 0x21404685c290fb)) (q (w 0x806100809e92ef 0x1d724bec5a91151 0x25524d8c47b0902 0x7f40a04955848a) (w 0x26de2be857902b6 0x24de3b38013126d 0x16da05cc2010171 0x70c0ce81a1005a)))))))) (q (q (q (q (q (q (q (w 0x113a100c36b037e 0x123440b45b78972 0x24447480e0902f 0x17ec2fb85bf0bc2) (w 0x26ee0a7856c9373 0x26f60bf832d09bd 0x26ee11289bb0379 0x2440ea803f0709)) (q (w 0x270614b8386937f 0xe0a065c1910195 0x22c24e1c5a507ee 0x120c06548b18222) (w 0x2716076886c8197 0x79433a80cb0d21 0x1602065c1e90d2a 0x9941e384a90412))) (q (q (w 0xd0c063843509e6 0xbdc15f4675832a 0x12fc1fb85a08d23 0x169428983888d2b) (w 0x152c1ff858c938f 0x272e15a842c9393 0xaba4e6c7ff09a5 0x274623489cf864e)) (q (w 0xdda4e9c4bf09d5 0x8640de49d58a52 0x23be1ea88ee93af 0x32c33c80c913ad) (w 0x13dc3fd40c9819a 0x22c2065c915061a 0xc414a40cd8a7a 0x18ae137862a8063)))) (q (q (q (w 0x189a067c26f019d 0x9bc21f462784de 0x18a61378628887f 0x11233cc51f1269) (w 0x12641c548b18a62 0xc1e2ac83068717 0x24e2456c4991159 0x101418e4915831a)) (q (w 0x246e29a891a863b 0x11ae235850b08dd 0x1e2a183c5a7060d 0xffc3c0446f87c2) (w 0xc76199831c8f17 0x24d61e483d505ad 0x15fc48585130889 0x189c28044458afa))) (q (q (w 0x16c606485b09217 0x240a49cc5a91015 0x7cc0e849038a72 0x218c22e49d983e2) (w 0x276e14e845a90c7 0x27762ac85390a39 0x1bb24efc4fb06dd 0x278e36989e183ba)) (q (w 0x27962ff86330811 0xe224f3c7130ee2 0xdb24f4c53706c6 0x7524f5c2d7079e) (w 0xdb24f6c08f034a 0x13524f7c3e110aa 0xc3c16149f182d2 0x38a3d4c2990f52))))) (q (q (q (q (w 0x13642d249f3828a 0x11c425188a693eb 0xcfc39148a78a6a 0x169c40543438686) (w 0x57c0b484f093ef 0x13c40a488ac93f3 0xec04a49fb89d6 0x16324fec1d303a2)) (q (w 0x163a4ffc5510806 0x187c15247938f26 0x100c20287d69403 0x16a44814a038192) (w 0x141c28b8376940b 0x10cc17884308a0f 0x214e06488528a2f 0x198a455c0c91155))) (q (q (w 0x3242d946638192 0x2e064800a8b67 0x170a2dac0c90b69 0x3242dc45c38192) (w 0x16fe06485be8b73 0xc6a2fdc0c90bf5 0x3242fb431b8192 0x16f606485bc8bef)) (q (w 0x4ba2f9c0c90be5 0x324379412f8192 0x1f5e06487d68de7 0xb32491c0c91245) (w 0x3242e842cd8192 0x80606482008ba3 0x26e24bbc0c912ed 0xe3c3a340c98192)))) (q (q (q (w 0x17bc08349b98746 0x7843764a078b7e 0x282e2df85fa9413 0x178a506c5b30b8d) (w 0x27da507c0e10b7e 0x10142c94a118a5e 0x285619e84f09427 0x18f450bc3ff0b25)) (q (w 0x14c43b14a198a02 0x643304a1b8a5e 0x28763a8801d0026 0x248a50fc5c305ad) (w 0x288612f82650466 0x20b2495c0c51255 0x34c42c4a23867a 0x1f41e0809e90b3))) (q (q (w 0x6fc0148a0e944b 0xc3c2754a27837a 0xe02514c4c70b1a 0x16d43e44a2b8532) (w 0x4c409d822e8f93 0x4be0978604945b 0x18161fe83f90c49 0x1fda517c16309a1)) (q (w 0x287a518c3e50116 0x2240418a3384f6 0xa641a9889906da 0xc42244a35853e) (w 0x129425082df088e 0x1bde29e86f68063 0x186631286190549 0x15ea51bc0cf0c49)))))) (q (q (q (q (q (w 0x12842538a398a4e 0x115e22b81d09477 0x47a51ec0ff03a1 0x67451e4a3f81fe) (w 0xa242948446947b 0x1f5a144c4a50942 0xfb43994a41895a 0xa2624982889487)) (q (w 0x1e243c787330e42 0x291e1448732948b 0x2802524c5350b39 0x20342234a018b86) (w 0x128409b880d8892 0x33c2804a4b894a 0x16262c48500819f 0x2fa526c08f0705))) (q (q (w 0x2fa021c0150086 0x1602020c0150082 0x972527c52707e6 0x12844114a518442) (w 0x128c37b4823894a 0x21bc0e846f7894a 0x29561188a5094a7 0x169252bc21904b9)) (q (w 0x8c411c87730a6a 0x1b9a52cc4a3094e 0x25043b94a5b83c2 0x208e29588229283) (w 0x250252ec37f03ad 0x128c25382310472 0x8e429b87729283 0x86c12e49419282)))) (q (q (q (w 0x82c10b831a94bf 0x298e3c6878094c3 0x1fba532c1e91495 0x1f2a533c0ff120a) (w 0xa7445747cb8b6a 0x28365068050915f 0x22e615180911171 0x17da534c1170331)) (q (w 0xf3c2b34a6b8bc2 0x8c44c64a6d8a9a 0x24140e84a6f8946 0x86c45d490581fe) (w 0x22ee25084a70412 0x294a538c0850f91 0x3fc11c8a6714ba 0x29ce29c859a94bb))) (q (q (w 0x1f5a53ac0d90379 0x7ac5324a77898a 0x29e62a5856894cb 0x1b9a532c52114c9) (w 0x128c37b84691076 0xd4c1b6483b894a 0x29f61c7873294f7 0x29fe3c084fb13b5)) (q (w 0x2a0619e83ff0859 0x1b340c888bb04b9 0x1d9c0f581e90d62 0x129c3b9859d0462) (w 0x150c2a285470946 0x64412e454394ca 0x8e445d87671507 0x7a437386b10d9a))))) (q (q (q (q (w 0x151c2a181e303d6 0x113a2a1ca650a8a 0x208c358454581b2 0x22ee0cf81bc8a8f) (w 0x191a532c3cf1251 0x18b41a34a858b7a 0xb1417a84348c5b 0x8d448e4a87866e)) (q (w 0x17dc07e85b89513 0x2a361ed87d69517 0x12ca547c5a914dd 0x13242fb4a9185e6) (w 0xf1c104857e9527 0x2916522875a952b 0x2a5e10f818d04b9 0x13c454cc14909d5))) (q (q (w 0x129c2d48a729537 0xf5421a4a738946 0xb7c2538a4e953b 0x293e21284a105d2) (w 0x12942508523089d 0x2a861ee8434953f 0x17cc2f44aa38676 0x2a9e17884f2954b)) (q (w 0x13aa554c23104bd 0x2aae255856705e2 0x2ab61878313057d 0x17ea552caa5020d) (w 0x1e42557c23b046a 0x290a45ac4c1116a 0x2a405685810f3a 0x129c131825d0412)))) (q (q (q (w 0x7943584a438942 0x290c559c1911563 0x1b9c11c876f0a4e 0x1d0a521c76703ba) (w 0x290e5218ab58726 0x280c2558aa70acd 0x1c0c24b825d041e 0x152c2c784c9109a)) (q (w 0xf841ce8732954f 0x15a42b3820f1406 0x21342648aa709ca 0x152c2c78703092e) (w 0x24401285b8954f 0x2ade4f6811b023e 0x1344517816903ae 0x125c31285ff0c9a))) (q (q (w 0xd4c4f74ab98e06 0x25bc55387669577 0x290c0ee86e70472 0x3c14a4a43956a) (w 0x147406c8367153e 0x11c407a81d90236 0x148c52584950a7a 0x129c1d2839d055e)) (q (w 0xba417282df0946 0x7843588543094a 0x78435883790322 0xe7414a8a9e83b3) (w 0x3407982df074a 0x1dbc3b3813703b2 0x7660f087511486 0x6741ce89730e65))))))) (q (q (q (q (q (q (w 0x1b9c3a88a430d9a 0x7663a88ab503b2 0x163426383d305ad 0x8ec11a8a030636) (w 0x152c381849704ba 0x163c11a8a0285bf 0xb7c0c384e50b1a 0xbec3818497109a)) (q (w 0xb7e2a585690fd6 0x1d9a172c53d03b5 0x764366821b05be 0x1d4455a87511486) (w 0xb7e055825e83b3 0x972174c31505ad 0x28ec3b382091566 0xc22c6c5a9151e))) (q (q (w 0xc62a184950a56 0x6440188a5914a1 0xe941ce84390ece 0x2412018c6b10dce) (w 0x166c29a875b053a 0x128c2538a6f082e 0x1c8435880310dce 0x7942c6876f074a)) (q (w 0x1d440ec877303ba 0x29cc21b893e8063 0x10de2d484a1094e 0x1ccc21b897f0dcd) (w 0x22843b74437873a 0x1b340ec8773086e 0xe7439983530062 0xc63a88ab50ea2)))) (q (q (q (w 0x1dac3b384830a8d 0x76601884730a86 0x1dac21bc4830ecd 0x163601885478a86) (w 0x150c3b584750ecd 0x5140de49058062 0x23c4ce8a27127f 0xd4c4df81d30432)) (q (w 0x120439082890e66 0x764366819d0e06 0x1b9c11c85430ed6 0x1ac4482875b0dee) (w 0x1d9c01884730b1a 0x1d0c29d883a8513 0x1ac4482875b0512 0x1b3401884730b1a))) (q (q (w 0x2964404428983b2 0x7643668751082e 0x163435886f70dce 0x1dcc29a846901ea) (w 0x24143ad84a50512 0xc601884730946 0x26743b782091471 0x76625084a712de)) (q (w 0x16b40ec81dd0dcd 0xc43b984250322 0xc43b983ff0a86 0x2ae4062851683b3) (w 0x164c38487fb062a 0x1b9c52e82390f1a 0xc43b983ff03ba 0x7660f286b103b2))))) (q (q (q (q (w 0x12842188a9504c9 0xa2601880c50062 0xf2c10284c71519 0x152c10d89c90fd6) (w 0x295c11d82890ede 0x1c0c24b81910b5a 0x243c0ec86cd084a 0xc43b983ff0a86)) (q (w 0x31401842058d62 0x81610287668513 0x6f21e5c4f508b9 0x17cc2da821701be) (w 0x5a422c81070bd2 0x2443c685930ff6 0x20144188239011e 0x243c3818497033a))) (q (q (w 0x45c52d803107fe 0x7643668773040a 0x7664d5803081bf 0x1b34102c6b10322) (w 0x16360f0876703ba 0x1f5c3ad814b1275 0x10c41fb83f914b2 0x160438a83c7066a)) (q (w 0xa241328aa30412 0x125c2538233046e 0x163437387030942 0x64436685270062) (w 0x1d9c0188191110a 0x8240638a208513 0x940e285bf141a 0x28fc4f6811b01b2)))) (q (q (q (w 0xfdc07f88b9115e 0x16843ad85030a1e 0x128c2538a490b3a 0x1b9c06f8703092e) (w 0x64452a80310b1a 0x1dbc21287670b5e 0x229a250c0310a86 0x4dc07a81cf1382)) (q (w 0x4de252813f0d1e 0x4fe36682891561 0x1b3409f84a11561 0xa2611987d6827f) (w 0x8163b38205027d 0x9ac250c0910b71 0x464404426b93da 0x73c09b8a448947))) (q (q (w 0x1634373820501be 0x17dc0c681d881bf 0x8cc11b80df04d6 0x6f40148703092e) (w 0x1634373819d037e 0x23c51340df827e 0x74c0c681378122 0x45c38180df04ba)) (q (w 0x1634373819d040a 0x4fc10c8767027e 0x7664c885f681bf 0x10ac279426b892e) (w 0x125e0c6814f04ca 0x9aa252c1051171 0x81408b8233046e 0x1d9c24b81bf0052)))))) (q (q (q (q (q (w 0x4fc06f819d037a 0x9ae018858d0dce 0x125c135813703a5 0x81408b87030ece) (w 0x67401881bd01be 0x86409f858d0dce 0x4640de40df827e 0x174a09bc25d1012)) (q (w 0xdd209fc9fd0016 0xda4527420584fe 0x1dba135c6cd0062 0x2504018826b1316) (w 0x1d0c36681dd0dce 0x8244c4426b81be 0x37c3a189410062 0x1b340ee86e704d6))) (q (q (w 0x25cc27f883684d7 0x29f4018826b092f 0x1ac206fc0df0e86 0x150c3b580df086e) (w 0x208c24b86cc84d7 0x9ac01880df08e6 0x9ae2a380de8063 0x9ac3588031148d)) (q (w 0x1c8424087668063 0x150c3b580df0062 0xe401f811e8063 0x247c08d40df854a) (w 0xc6418784f084d7 0x99410e8aae886f 0x140e20b8a04894f 0x9722a1c02d0241)))) (q (q (q (w 0x170a2a3c2630152 0xa8c1c2458d8122 0xa0c1d789288d1f 0x21ca358c61305ae) (w 0x404151811f006e 0x18445578a128d9b 0x1b9e1348283105a 0x1bde309828313d5)) (q (w 0x1402381c4d308b9 0xc5445b47218762 0x1d0e29a880a8e67 0x2abc2028a2f1239) (w 0x24823adc5f70ea3 0xf243124767879e 0xe0428b8431061a 0x69a3b5c3530866))) (q (q (w 0x57c08441f783ee 0x4723b7c11d0242 0x49c0d34773807e 0x153c2b4480581c6) (w 0x47c09281089047 0x20ee3b789f301c6 0x4940a5824104b5 0x49e4f980e3024e)) (q (w 0x10d2120c4eb0ec9 0x11642c7487385de 0x8e42c748a78aa6 0x247e3218500920b) (w 0x16fc2f485e31075 0x9ec50049218b6a 0x75c24d80fd05ae 0x100c11c8a5d0f26))))) (q (q (q (q (w 0xd4c1c283131302 0x28fc4f9811c9277 0x16fc50085e301fe 0x4744f9811e9283) (w 0x27064e985a09303 0x274e01382b70b61 0x8e43c9845903ad 0x16d450086330812)) (q (w 0x65427949eb8626 0x248c253826293e7 0x1b52502c90f094f 0x1aec36986c70a06) (w 0x28e615087d69427 0xba251dc2ef0b61 0x2abc2c885930762 0x93c43a42e98b7e))) (q (q (w 0x1b82521c53509b2 0x77436d4a4583ba 0x292e0d185fa948f 0x27fc15284550a01) (w 0x14222ac2cf0762 0xa84502883b0182 0x17942e58455105a 0x184c30885e70c2a)) (q (w 0x16c414180770c16 0xe0401e82f5000e 0x17742f5883a940b 0x20ea2f5c5f90c4a) (w 0x17942f885c3011e 0xa6415b829d05ae 0x14040e68980949f 0x17742f8883a94ab)))) (q (q (q (w 0x140452bc43f0c4e 0x281403b82b7053a 0xf400387c50f92 0x23c5024a598702) (w 0xf417a80070b62 0x29641d88a4f0702 0xe0401e82f5000e 0x28e2502c3530f12)) (q (w 0x17dc2fa810908aa 0x164a084c5f30bd2 0x42411c8a5d12ba 0x243c0c489230c3a) (w 0xb4090811d02be 0x2814001827f004e 0xe0401e82f5000e 0x20b2084c78906a6))) (q (q (w 0x115617a82a107a2 0x155c093812b11c1 0x144280818f0182 0xa9441d862b059e) (w 0x184403b835308aa 0x1c01e85b1011e 0x182c30a85e70c06 0xa0c30985cb0bca)) (q (w 0xec42f5405185ea 0x248403b8a570a02 0x178c1d88a54824f 0x170c2df82d70c4e) (w 0xadc14e8127011e 0x1c1a980510532 0x24a028c03d05ea 0xe9439141278b82))))))))) (q (q (q (q (q (q (q (q (w 0x4840c887530322 0x14413f8027005a 0x4241a983810f12 0x426071811a80a3) (w 0xa7407f88110b61 0xa6450f412b93a6 0x226402843b184fe 0x1461a9836f06e2)) (q (w 0x1d9422ac1910f9d 0xba2028c0510aaf 0x77437442e98b86 0x175c00180928b97) (w 0xbd40038935105a 0x9c2a145d78792 0xdbc1ec80508a87 0xf8c50f405186a6))) (q (q (w 0x24622f3c08907a2 0x2243e445eb8046 0x4822fac073000e 0x17d2301c0230052) (w 0x1e241a98381007a 0x179a3e7c0510beb 0x1c11c8593062a 0xd4c1c0803d00e6)) (q (w 0x1443e7890d0f12 0x49e09389228f9f 0x1f2401e80730c06 0x11e02c80469023) (w 0x238624f849d0a01 0x2bc05587711441 0x232a3b8c0890b7e 0x19bc1168417049e)))) (q (q (q (w 0x1f1c0c781910d26 0x232e01883c70a4e 0x14042f382a10c4d 0x8cc0e5864311c2) (w 0x2bc055835304b6 0x16fc2e183e507a2 0x96e01e80730112 0x1dc4465874f1441)) (q (w 0x2242df80af0156 0xe0412d803d00e6 0x1ddc003878906a6 0x17d41f2825b0322) (w 0x1e2402880070f9e 0x6dc3b8c3530702 0xe0401e87c88f9f 0x151a48cc0071197))) (q (q (w 0x243448782391246 0x274e13d82d692bb 0x1cc2df895d1231 0x1c3e7836d0056) (w 0x1e241a98381007a 0x232a3e7c1b700a2 0x232e003878906a6 0x6b40e8809f1349)) (q (w 0x3640e2819b0356 0x73c3f0409f8236 0x178c13d89810762 0xd4c1c0803d0b7e) (w 0x85c0e149198f12 0x94c437495d81b6 0xb40e081c30242 0x2345384253804e))))) (q (q (q (q (w 0xba24d2c00710df 0xdc44ae82f504a6 0x248c10b899c84a7 0xba62dc85bf0bee) (w 0x1cc01e80071021 0x71c0f64811921e 0x150402886cb1022 0x1e241a983810f9e)) (q (w 0xc542a882d68f9f 0x1f22408c5930b22 0x28e601e8a05800e 0x11441d8823d0fc1) (w 0x23c0b580db0b62 0x1e241c0803d033a 0xd4c1b7837105ea 0x293e0d089728fc3))) (q (q (w 0xe0401e800704a6 0xd4c1b7890d0f12 0x20c407b82e894ab 0xe0401e8007121e) (w 0x234486878906a6 0x29544d287cf010a 0xd4c1c0803d0f9e 0xac49042e98f12)) (q (w 0xe0415b89188f9f 0x3743f0491986a6 0x13242c947e182d6 0xf404687c89243) (w 0x67406d8450934b 0x7040d0825288a3 0x10b448c8a3a84a7 0x243400383d906da)))) (q (q (q (w 0x1cc1a98381007a 0x28ba48cc5f50f12 0xc6c310818b0ca6 0x164440883150aa6) (w 0x73c07f83d50b26 0x4741b688dd11fe 0x8c01580290c06 0x1c02885f51232)) (q (w 0x24341a983810f12 0x1e04416491985d2 0x7c42c84a3b8f06 0x5a42c94a558aa6) (w 0xadc47f811f155e 0x243430c86210fae 0x186652a83d50792 0x186418a82990dcd))) (q (q (w 0x232c0d081bf1476 0xf400380dd01b6 0xf241b887890702 0x24341a9836f07aa) (w 0x2434003836f04a6 0x1e241a98381007a 0xe0401e800710de 0x2802129c78906a6)) (q (w 0xc5426883d51502 0x20242c9881101ee 0x25dc32a8239147a 0x94c04787e1011a) (w 0xf448680071232 0xba43c483530702 0x1c06e87c884a7 0x48230cc03d05d3)))))) (q (q (q (q (q (w 0x67c51c8027024e 0x49e01e86190382 0x1e241a9838106e2 0x1b9e2d487528c33) (w 0xa7451b47e18ef2 0x188448f48118532 0x1402437c2991022 0x293c30c48cb8c56)) (q (w 0x23cc10d876c8c33 0x1442ab861891ff 0x246629c81da8c33 0x247e0c581850bed) (w 0x1b3a45dc2131175 0xadc3e747718ee2 0x1cc4d247cf853a 0x97a4d2c381000e))) (q (q (w 0x1cc5024a01841a 0x17d62fa86189477 0xbd41d8862b0e41 0x674470836f06e2) (w 0x17da30cc29d06a6 0x16c2390c11b01ee 0x293e1b7837105ea 0x113a52ac0ff0599)) (q (w 0x5aa52bc5230aee 0x293a52cc08d01ba 0x29642df83530c32 0x1c82537c08b14b7) (w 0x6f410b820b1246 0x274c1b64721833a 0x23c0038a6e93a7 0x110452b4a6f8122)))) (q (q (q (w 0xdb447085e694e3 0x48408d82b7039a 0x283406080b294e7 0xb241658941012e) (w 0xd4c12d836d0b62 0x24404785b90bb2 0x73c12e45d9800e 0xdb415b898114fb)) (q (w 0x38c0a581290bce 0x1c2df85e314e6 0x248c2aa83b08253 0x26040e688e10a02) (w 0x1dc41b682b704f6 0x18ac09485e30322 0xa6400385bf053a 0x2441c08a6f00a2))) (q (q (w 0xd4c2fa8789011e 0xbe40a585d88253 0x16c408d88e10bee 0x73c0e582370466) (w 0xd4c12d854706da 0x1c048808f0b72 0x96e3c483530702 0x25041b682c90b61)) (q (w 0x63c0c88a0d0ee2 0x96c048808f000e 0xe0453780510252 0x94c2fa878906a6) (w 0x1d9c2a680a48253 0x4a2052c3e506a6 0xe0453780510112 0x4a61a985f50f12))))) (q (q (q (q (w 0x6e410588e110dd 0x48421683c90402 0x1c15b82b504f6 0x6e61a98381007a) (w 0xdc44bb85571269 0xf400381b906da 0xd4c1c082990f12 0x10cc12c82008373)) (q (w 0x96e01e8007056a 0xdc44bb87651269 0xf4003835304b6 0x272c1b6425b8532) (w 0xd4c0c8825b05f3 0xd4c3c483810372 0x6e41eb82f88373 0x28620dcc3530702))) (q (q (w 0x183c1058255087e 0xa0c0df84330c16 0x6843c1830d062a 0xf409385d70006) (w 0xf243c483530702 0x296a093c36b07aa 0x49a12dc03d011e 0x1e24003825b0aae)) (q (w 0xdac0dc83530702 0x47c0dd8a7c824f 0x31c3e48a0d0e42 0x2342df85b90ed6) (w 0xe0401e800700e6 0x1f220ddc78906a6 0x1c0dd88e1033a 0x1cc1a98381007a)))) (q (q (q (w 0x1f220ddc08d0f12 0x82c12b81bd0946 0x16e4491876b033e 0x1c039808d0b7e) (w 0x1d941a98381007a 0x6e43c481bb0322 0x49e1a9812706e2 0x2342d882ef0859)) (q (w 0x49c1b7836d00e6 0xd4c1c0803d000e 0x94c09481b90f12 0xc3417786f6824f) (w 0x23d4216808d12ee 0x49c1eb836f06da 0x1e241c0803d0372 0x4a4129800706a6))) (q (q (w 0x6e61ec8128824f 0x6ee01e802b1475 0x250421780c31419 0x1c2d882c905de) (w 0xac01e81bb1396 0x1e24039836d0702 0x49c028812906a6 0x91438040518372)) (q (w 0x1a4c37484b70a72 0xc429185590af2 0xf1c1fb86e70187 0x67c49141278eee) (w 0xd4c093836e8253 0x49e3bc8353106e 0x6e613d829f0761 0x49e028808b024d))))))) (q (q (q (q (q (q (w 0x4720ddc0390ee5 0x6ec1c2803b006e 0x25cc094825c8377 0x4a63108aaf0432) (w 0xdc44ae82f50eca 0x100c202808b06de 0xd4c003812700a2 0x109c0948408824f)) (q (w 0x22b42ff84f30c66 0xdc41d9895d05ea 0x64421b845506de 0xbbc17b84f28253) (w 0x4a212dc82d04a7 0x14400383530116 0x1241614127824e 0x1ee047807a8253))) (q (q (w 0x140418c84610c55 0x18f430c82d701ee 0x293c2e184510192 0x29c03d800b0b7e) (w 0x26fc4708a590422 0xbd40ce81bf0766 0x36c1a9836f06e2 0x23c1c2421182d6)) (q (w 0x1c045821085f3 0xec6291844c8423 0x49e093821100a1 0x1f5c024892301f1) (w 0x16f207cc82d0c42 0x12c408f86470306 0xe144d180370076 0x3e4189830f0632)))) (q (q (q (w 0x8543b3856d05ee 0x24c1c240f986a6 0x2c16b85d30626 0x234003835312ee) (w 0x124160400b810a 0x22840934211853e 0xadc41d412786a6 0x1dc217c385118e)) (q (w 0xe1221fc2830b86 0x173c0498409114e 0x17bc3b785ff0c66 0x114608e80070c42) (w 0x7cc228842904bd 0xb401381a703ee 0x17bc305843f0006 0x18842fc82d70bc6))) (q (q (w 0xdc417a83b3000e 0x1dba0d3c35306de 0x174c01680270bda 0x116c03b80930f92) (w 0x69c1898319070a 0xd4c1b884fd000e 0x7de2f18804834f 0xa0c189830f0251)) (q (w 0x6ec0fb86110c42 0xbd40d380050002 0xd4c1b783710766 0x4a60938051000e) (w 0x69e36581dd0dc9 0x2792094c129024e 0x77437741bb85ea 0x30e3f080c303ef))))) (q (q (q (q (w 0xc6450989e31346 0xfdc00381bb061e 0x172c36741bb878e 0x1164557891c887f) (w 0x4741c281891246 0x9c049876f0242 0x24e2f78003005a 0x232a228c127087d)) (q (w 0x482251c5870982 0x13b415e88ad029e 0x18840c884a31346 0x24c416845111c2) (w 0x101431085ff0b9e 0x238409380070376 0xbd402883b30252 0x24e1a9836f06e2))) (q (q (w 0x260414186110bc5 0xe1401b803b0586 0x6ee0008313061e 0x1244c0803b0709) (w 0x188441685e3053e 0x24c000c0010376 0xdbc1b883b305ea 0x144003835311c2)) (q (w 0x24e4458129024e 0x64438082310a8d 0x1aec36785a90a72 0x4a61fb86d50d8e) (w 0x114605780ab04c9 0xfdc09480c30322 0x17bc21740c3878e 0xe12094c0730bc6)))) (q (q (q (w 0x1c1a987c90f9e 0x172c509442f8056 0x155621785b08947 0x22a429a86e30d9a) (w 0x140c04185470462 0x1c2ac8a450b52 0x6440fb82530056 0x30c1b68a130946)) (q (w 0x10ba061c9e306a6 0x9ec00086210252 0x4a600383530056 0x7de301800704b6) (w 0x6440fb845106d9 0xd4c36586cf04a7 0x96e06184050806 0xac00381291059))) (q (q (w 0x10be04185e68253 0x94a12dc5cb04b5 0x100c1a9825b08aa 0x49c02880c3080a) (w 0x7dc1b640c38126 0x1b3c4d18191084e 0x14e412685a5097e 0x1b5436586bb0ab2)) (q (w 0xffc1fe83f706a6 0xbbc41241f787f2 0x774372812904a7 0x4a61fc83fd06d6) (w 0x4a412dc3d906d9 0x30c4f181f706a6 0x24e09380510126 0x64421d88d30af1)))))) (q (q (q (q (q (w 0x1b5436785590b52 0x98a061c5230d8e 0x644094c99d015a 0xfdc06182390d9e) (w 0x30e1a9836f078e 0x7de29a84d91271 0x15f4349875d045a 0x1d4c01885270ab2)) (q (w 0x128e3bc84518dce 0x22cc2518191086d 0xfdc18985878632 0x174c2ab89e48ba7) (w 0x176604788da8baf 0x6240c887511245 0x170c01680270242 0x431082d70ca6))) (q (q (w 0x176448085e7880a 0x175e2eb823914ba 0x16260d285890bb1 0x170c01680270239) (w 0x175c06145ed93da 0xdc417a83c70766 0x30e003835306de 0xc3c18c89a30eed)) (q (w 0x17d63b689e50baf 0x3fc31585890bcd 0x101431082d70bda 0x30c3b680010bea) (w 0xdbc1b883b305ea 0x151a061c00706a6 0x8c16245898322 0x183e01c89808bcf)))) (q (q (q (w 0x183c1c2461981fa 0x177c2da809101fa 0x183e25b80f28bbf 0x24c0e3854103d9) (w 0x1b360c884f28c7b 0x1bde15a88c708a2 0x17b430a80ff0549 0xa0c2f2860b0c32)) (q (w 0x185616582d50d62 0x149c2bc84a90ded 0x29c43ae46198ab2 0x162409080d9038a) (w 0x66c0d181c91246 0x189c2ee85011302 0x1c2e185b30b7e 0x20c01582790a4e))) (q (q (w 0x231c14f85a90c32 0x151230cc2b706a6 0x64427981210952 0x1d8c22087790a8b) (w 0x11042a287528d63 0xadc35886190e9a 0xdfc30a82b5118e 0x149c1fb800706a6)) (q (w 0xed416a802b04f2 0x14040e585888c33 0x1bde31384510d63 0x12fc27e88130b41) (w 0x1c8607f88b308be 0x113c22584410929 0x3640e285770ea3 0x68c0e689230236))))) (q (q (q (q (w 0x189c37b85010336 0x149c2a085a90e42 0x1cc2df85c304f2 0x46a2bbc02b000e) (w 0x64452a84f3029e 0x260437384fd057a 0xac07f872108be 0x248c401844e8ed7)) (q (w 0x11040d181cd096a 0x1bdc3a6850107e6 0xda42bb876b0c4e 0x9e4293805107ee) (w 0x177409385bf0b86 0xe1404880730b66 0xacc015800706a6 0x189c35884a287e7))) (q (q (w 0x27c02d822c8947 0x19cc1188189017a 0x13f402681d114aa 0x149c07f845f1302) (w 0x295a339c0310d36 0x248c08d809f01b2 0x110428081a3039a 0x19cc3b186270946)) (q (w 0x16fc2d885dd07e6 0x1cc04885c30b66 0xeb41da8619070a 0x1c1a982d50596) (w 0x149c093805107ee 0xa9204fc02b04f2 0x238407f89e504f6 0x23c03a89ed070a)))) (q (q (q (w 0x18dc2ef861b000a 0xd4c04f84090c66 0xac0938051000e 0x8cc2c48936813f) (w 0x15dc1f783e90c7e 0xac00380730b86 0xeac1f783e911d6 0xe1403985b10566)) (q (w 0xb4418981bb0ba6 0x27c18582c9059e 0xde41b485410056 0x30c1fb800706a6) (w 0x18f402881270126 0x11541f189e4813f 0x8dc38141bb875e 0x3fc0ea81d709fa))) (q (q (w 0x11441f189e6839b 0x18dc32281bb039a 0xfdc189837f0812 0x177a0e6c3af078e) (w 0xebc20486330112 0xdb40e6838500e6 0x161c0618353000e 0x27c1b683c7039a)) (q (w 0x24c1fb800706a6 0x27e31e8051024e 0x24ec0eb80fd0b85 0x163a0e6c2390bb2) (w 0x624517875b093e 0x16e42df85470306 0x19340e680910b12 0x1c1a9802b0bbe)))))))) (q (q (q (q (q (q (q (w 0x297411c85d9080a 0x2be05782de839b 0xd4c11c81cd06da 0x15143bb42cf8186) (w 0x102430a82b5056e 0x14ac1a985df0c66 0xade22082790da6 0x12fc4d182b50e4d)) (q (w 0x11b423887770916 0x110415b89ed01ea 0xade14b877f0a6a 0x231c4f6861513d5) (w 0xadc3b080ff0546 0x1dda151c35306fe 0x189c28081cb0b12 0x12540c8880e8397))) (q (q (w 0x260421e82bd0eee 0x72c22980ff08be 0xb2c1da82830566 0x18cc30985dd0812) (w 0x2442ef85c30b66 0x1504151838500e6 0x1b4c295800706a6 0xac13c82cf013e)) (q (w 0x14409380930186 0x24c167809f0bae 0x1dda061c051024e 0xebc2fa82c90376) (w 0xb3c04f80c306da 0x49c049800706a6 0xc40a0409f80a2 0x50601881568187)))) (q (q (q (w 0x8b20abc0310489 0xc446c41bb8062 0x4e01880128397 0x7200cc0310031) (w 0xc44db401d8062 0x9160188954845b 0x27a018c03110b1 0x22ca151c1170aca)) (q (w 0xb5a095c49b0256 0x1c2e180c510e6 0x95c06f42b78056 0x75c177827b086a) (w 0x24407e8001070a 0xd4c2ef8617056e 0x15940498007024e 0x45c02883f907fa))) (q (q (w 0x37e015836b0546 0xb3e31486410a01 0x185c152827b10dd 0x17641c28233059e) (w 0x37c002808f00ea 0x1594049800706a6 0xa8c1fc83ff07fa 0x1402002c11700a2)) (q (w 0x248c32182630392 0x1412d407583ea 0x16151855706a6 0x18ac51080750bd9) (w 0xf5449a86210002 0x141b783710852 0x1c09383530aae 0xffc1fe85650126))))) (q (q (q (q (w 0xa8c08b805107f2 0xbbc15e85b0800b 0x17741b684351302 0x17ac2d983d9018a) (w 0x4ac16b4075800e 0xdbc1b883d50bda 0x3fc4f688b900ea 0xa8c1fe83f9000a)) (q (w 0x1441a985650126 0x1608b8007024e 0x38a03ac8f50ed9 0x6142794093829e) (w 0x23da06fc4eb09aa 0x2914363412b8a9e 0x7d6009801e8393 0x88415b814701f1))) (q (q (w 0xff40038083018a 0xf5c03a805107f2 0x26b40158005022e 0x42aa40f986a6) (w 0xdb43b3856d05ee 0x2241f28221034e 0x49c02883530106 0x27920d3c117000e)) (q (w 0x46a12dc3850626 0x248c0498547039e 0x16cc2df83850bba 0x13e420489bf0626) (w 0x1d9c2b5856d0c66 0xf9410a82210bbe 0x1441a980830112 0x3e408b8007024e)))) (q (q (q (w 0xf9447a40f9834e 0xf941b640f981f2 0xd4c07c81a7039a 0x3e608b812700a2) (w 0x22620d3c2370bf5 0x415b40f981f2 0xdbc1b682ef0106 0xd4c06283d9086a)) (q (w 0xff43b68007024e 0x3e404f805107f2 0x2792000c005022e 0x10bc1b840058ba2) (w 0x4c00e865c80a3 0x3e600e8650813f 0x25dc093c19d137d 0x10d44778a22839b))) (q (q (w 0x640fa42a384d2 0x26ec51341f5803a 0xb4604586d4859f 0xb2616482cb0811) (w 0xb7e009801d0c45 0x2f21d5c24f0185 0x1f0a030c0610172 0xd4c0e640b9896e)) (q (w 0x16e40488906839b 0xfce11b85d904c6 0xb3a228c1470bf5 0x86c0938085033a) (w 0x114610a8450859f 0x12a427c8a750895 0xfcc22844a38ad6 0x26422a2c6b70d3e)))))) (q (q (q (q (q (w 0x13e430281bd1376 0x86c2b6856b05ee 0x97a2aac6b70d3a 0x155e228826502c2) (w 0x15de35d86ed0436 0x7341f984510da5 0xdb401588fd0aee 0x1bb20e6c79d06a6)) (q (w 0x15121f9c6bb135e 0xff43028621018a 0x774129802b07f2 0xd4c1b688fd03ca) (w 0x151601c838488a3 0x11422bbc4f90379 0x732228c79d0002 0x181416b8621018a))) (q (q (w 0x114447e83f907fa 0x7361a9836d04a6 0x73422881e10aa9 0x1e741b688fd0056) (w 0x1d9a0e6c00106a6 0x15b2129c9e50442 0xd4c1b682f70442 0x1ea41d286a488a3)) (q (w 0x171c2ab80c1009e 0x24411085b30b7e 0x4189838500e6 0x1e741a9836d0056) (w 0x17f40f286ab04a6 0x6dc1b981cd0002 0x12344cd455588a2 0x15540f286b68b0f)))) (q (q (q (w 0x6407c45558002 0x123437140f98026 0xc4c18c844b08b6 0x13d40de80d913ca) (w 0x12a42b5876709f2 0x1a7c35d83f30436 0x9e41b981cd0002 0xfce1a9855506da)) (q (w 0xb3e1a982cf06dd 0x30402787a911a1 0x16cc2df85c70aae 0xe1403980910442) (w 0x94c00083530626 0x41f982cf0d8e 0xdb40158373039a 0x11442aa835306de))) (q (q (w 0x289c0a2825c84a7 0x85c2fd42cf837a 0x22c36943f38416 0xd4c2aa836f04a6) (w 0x15aa228c1dd04a7 0xb0c35245558aee 0x112c01b86ad0916 0xc6406c838508b6)) (q (w 0x27940de8313061e 0x1d9c00584f909ea 0x86c25482f70ad6 0x23f40e3869d135e) (w 0xd4c1b6845104f2 0x40e682530f3a 0x1b4a005c25303c2 0xd4c0058451106a))))) (q (q (q (q (w 0x73614f83848017 0xadc1778091105a 0x1a7c0628083086a 0xfe41fe80070002) (w 0x1e741a9836d0056 0x42fe425383ca 0xade4de80bc853f 0x30c29a82470b42)) (q (w 0x93c4ba44518396 0x6ec4ac84508aaf 0x16a42ac85270aae 0x174600086770b13) (w 0x1aaa2e9c24f0b41 0xfdc00086b90ba2 0x774005825303ca 0x14d412789f484a7))) (q (q (w 0x31415186ce8ba3 0xff41fc84970056 0xd4c129836f06da 0xdbc04586ba8547) (w 0x13a2ebc35304a6 0x421b87a9032a 0x12a411689c08bbf 0x10ec2bc8a2d065e)) (q (w 0x17ae2d485590f8e 0x13cc275818709a9 0x17b61c288c7056a 0x12dc2fac55708a1) (w 0x14d40a181ca8c2b 0xe142f686d90966 0x24e22f6c6c10cf6 0x142c21e86c912da)))) (q (q (q (w 0x5542258a57091a 0x28b42f6837f08a2 0x194c2ef86150f86 0x16cc2df85c70c8e) (w 0x1a7413c856506a6 0x17ac36085a90002 0x112e1fb85230cf6 0x112a0e6c0910399)) (q (w 0x1b0436781cd04f6 0x2c3638083074a 0xdbc1b6802b06e6 0x175c151835304a6) (w 0xb441a9836f0116 0x2e129835306de 0x1e7404581c70bf9 0xf64005c00b0002))) (q (q (w 0x40f286aa84a7 0x16a43da85f48547 0xa8c0f286770d6e 0xf1c1fb800107ca) (w 0x161a228c2530016 0x2a2e3c52b01d2 0xf6436345d787ca 0x27922efc4510016)) (q (w 0x1b3a2f6c3e3075e 0xe1413f808f0896 0xf8c2f68313155a 0x1b0421281cd0d7a) (w 0x2c2eb86d3074a 0x112e1a984510bbe 0x167c12585230459 0x1b4c2ac85a90497))))))) (q (q (q (q (q (q (w 0x14e412986c70bae 0x114433d844b0d76 0x112e00583c707ee 0x1aac228c1e10dc1) (w 0x25fc12980010baf 0x177407042538896 0x92e29c824a8bbf 0x435b85030d3d)) (q (w 0x1ba429185ea8bdb 0x17b40f0867d0dda 0x2c1e383f707ca 0x94e129844b036e) (w 0x29c111807b141d 0x5ac0df8371005a 0x49c0ce83730116 0xd4c2258253038e))) (q (q (w 0x30a005c00b0002 0x1d8a03dc2490486 0x78437740a7902e 0x90e00086b90447) (w 0x79435c42538016 0x17ae005844b8002 0x94c2f5897f0da9 0xb4527400b8016)) (q (w 0xbbc15a85b084a7 0x10b41b680730056 0xe0401e80070f3a 0x20222f5c78906a6) (w 0xf642f545ed820e 0xbdc2d845eb8016 0x884052856d146a 0xdbc1b680730112)))) (q (q (q (w 0xd4c1c0803d000e 0x2872039c3e50f12 0x16c620d80a58842 0x1adc2c4c4170b11) (w 0x415181e50cee 0xa8e00585eb00e6 0x113c22086d90701 0x9e40738523096e)) (q (w 0x434e835306da 0x1b6429a81cb0da6 0xe0420b8557074a 0x19ec36386d30b52) (w 0x17ac03983530546 0x6e402845578016 0x1461e883530532 0x17ac03982a31425))) (q (q (w 0x14436040738016 0x23c0488381074a 0xa8c363878900e6 0x2c1a980070aae) (w 0x6e452740738bd6 0x94c0e042a3805a 0x8dc404425386e2 0x1ca2abc4d513e2)) (q (w 0xa8c0e145eb8116 0x25cc10c83d10342 0xdc41b7803d000e 0x6416f42a386a6) (w 0x27e00c809e85bf 0xe0230ac1e10db5 0x17ac00587890546 0x29a039c07306a6))))) (q (q (q (q (w 0x112a053c297053a 0x61c13142a380e6 0xa8c168444b846e 0x1cc12142d180e6) (w 0x67404782528487 0xe0401e87130486 0xa8c36a878906a6 0x90e168800b00e6)) (q (w 0x226c06c83b10efd 0x1bbc246844102d6 0x90c14e80a70ec6 0xe04168837104f2) (w 0x1cc35c82a30daa 0x2e00083530016 0x1ce32f848f0d05 0x20c21785c313a5))) (q (q (w 0x1441b640a78112 0x16d430e8281054a 0x41c2f485ef0bfe 0x75c22c8169007e) (w 0x1461a983850f26 0x176420284030d42 0x90e000800b0472 0xdc2129c27f1465)) (q (w 0x1a94053c253014e 0x100c3508353074a 0x2c1ff86ab080a 0x176412180910002) (w 0x400585fd0472 0xdc419c85e68487 0x195414082a509a2 0x17c42ff85b50c3a)))) (q (q (q (w 0x5a408385e90bde 0x294c2a8831508b2 0x8e43e2808f0b26 0xd4c1c0803d0002) (w 0x17f4140c00b0f12 0x90e00086a10486 0x1ce13b80730c75 0x1014201800100a1)) (q (w 0x2c11c85d9000e 0xa8e134882c80a3 0x29a152c4c90b1d 0x2c11c85d906a6) (w 0x79412140a78122 0x1b1c05388d08487 0xffc201840500a2 0x90c35e829f0502))) (q (q (w 0x29e4bc80518016 0x90e2c78a2f04b9 0x162c16184ed068d 0x2c412e80370182) (w 0x53c0a2814d070a 0x38412981b9012e 0x25cc0e181a1033e 0x14400083530432)) (q (w 0x17fc317836b07fe 0xb5c2f286010bb6 0x2c202840305ea 0x97204bc27f04d2) (w 0x132427640b191f6 0x70c0168282829b 0xdac02880970432 0x101417a85f90c16)))))) (q (q (q (q (q (w 0x20d4134800b0806 0x2e0288353014e 0xf413482190401 0x2c3c483530702) (w 0x1e2201ec0a700a2 0xd4c1b7800b134a 0xafa005c051007a 0x25fc028403d85e2)) (q (w 0x794365400b8016 0x2c00086af00a3 0x67400087be812f 0x12741a9849f0a02) (w 0x11b2000c00b012e 0x169c3d8400b93a2 0x29e073886c812f 0x19920dcc0c71079))) (q (q (w 0x9e443342018836 0xa7e17982be8503 0x170a168c4b70185 0xc563c182d7094a) (w 0x113422483030979 0xec640f8294868f 0x2902217c4c113b5 0x27e4503449f8956)) (q (w 0x13cc18884ec89a3 0x179626e85a48bb7 0x179e08b80010f81 0x24e22f5c2950281) (w 0x8022f7c4d70a6a 0x10144b742018842 0x2c611d80b08bfb 0x180610d885b129d)))) (q (q (q (w 0x11aa30bc1870299 0x9e44ab4619897e 0x2f44de85a48c37 0x189e12983708c3b) (w 0x30a314c4f513b5 0xf5c3f8462f9106 0xf841e787d68c6f 0x18f654284b087c3)) (q (w 0x186231fc24903b5 0x15444514619852e 0x124c15646418806 0x179c4bf87d8855b) (w 0x8dc50546438002 0xabc23846458466 0x69e11981a68ce7 0x1b82341c09d0185))) (q (q (w 0x78c37146b192fe 0x189e00386268def 0x1a3a381c091011e 0xcb4413468f8122) (w 0x202a389c4db0656 0xcac380475b8842 0x1b1a3b5c5590b3a 0x1b223b7c6c90f16)) (q (w 0x273c08a47718f02 0x94e13482528ee7 0x72a134c95d0cc5 0x1c0412781bb0172) (w 0x111c307844c8173 0x235c352460f8a46 0x1f7c13c88908f07 0x1ae424187788f17))))) (w 0x19dc24186928f27 0x1ec626c84688f53 0x1ed636784830d39 0x1f2635684830eb9))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(2,17614218290707897049534109230584750124),(3,67),(4,1148555359906676919),(5,609136625549358436973267959942),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,810728206269186100),(24,1040433780048076967),(30,3837341644433029382212),(32,8191336257911895941255),(33,8191336262859966857351),(34,9187586565073144701154),(35,108862792409223),(40,11342274612),(48,999918977936408711),(57,490279570148915054280358805576),(58,16912310364),(61,105015642783906),(73,1315111018065862660),(75,9408979025203170083004),(79,981897982156128310),(82,9408848406518580215904),(83,1139538264241578153),(87,6241632277),(88,69827176136751),(92,633902378470275654318923620514),(95,8191336257911895769230),(97,102266259734690),(100,144294180267714720978730915843553859092484),(101,4685909891720273322016),(102,1071984270166646959),(103,1787996129121157170),(111,7423673909982550660257605707481129),(112,1315075283132653572),(113,1315079681447600132),(121,810742502202318980),(124,1135026966690889852),(131,10847144907794660253702),(132,722988416932649641539545645060),(138,609136625549358428175966994566),(147,391858251249393671),(148,572008284127944752),(149,563003834994483255),(151,38085074311363111413989420),(155,2287666511357753573417),(159,212945636320753039272520499204),(160,9298258019017209512132),(163,68725651120160),(166,4685981960860726591535),(171,1148522920622260386),(179,30239925592079),(181,30240126828564),(186,68725181423666),(189,105015105691788),(211,1819512527802261548),(218,837769598330101906),(220,53332488560657),(221,1139514621721690274),(228,123151745204276),(229,77380661402821424854696098),(230,391858252457369607),(236,32038674249289998237212676),(250,981897982156111924),(251,9408979015306290380975),(256,1148554259388268664),(257,9076897086833086128283),(258,414377899861377029),(264,3837314620635906121735),(266,8389361723),(273,139649319157814),(278,633901773896676362166604251298),(288,495455339820154960),(289,906210496653181138926179958844),(290,77380661434355418943291554),(293,633902378470293656622670995618),(297,262470492295739760873408970758),(301,20937491106743614927114551351960944662),(304,508940846780194848),(307,80273342496835),(308,262463237818372264576912883718),(309,609123930057148819025361707044),(310,981901280825409620),(312,887298196832829572),(313,896305396087570564),(314,950348591616016516),(315,124804368744580),(320,887277852243435580),(321,1459208065542299652),(322,1459212463857246212),(324,2150158270771006118244576951386156),(330,954875284611965060),(335,4021858624766025973828),(337,32039854985043498058162180),(338,572024230469156911),(339,12027736550504854511622),(340,9408884439714182586569),(342,1148544912062750855),(343,963883583378350214),(344,1035941177416278150),(347,131407076376766),(356,1576329145255452749),(358,17614360195764021198591594200123359236),(359,163426825749722230154764369926),(360,1139541010336301218),(361,589329584920792348176835461254),(363,15053020595190753755202),(365,923326993851793540),(367,981897982156013608),(368,932334193106534532),(370,1040435979809603750),(371,986377388634980484),(372,16322454104337234301960198),(373,119860593524899),(380,391858252256043027),(387,9408979025203169960124),(394,1182081070102540199220044141508099173890801668),(395,38387453479846891496267846),(397,1842030525603495980),(398,572019280922140745),(400,1153061706366836926),(417,109957673000977),(419,9298258019017209249956),(434,75566940623001157109170323),(435,981902380739747986),(441,1491011),(453,15053034108739421585474),(469,1148522920823586978),(472,626467785914823261993194258564),(473,52232909922324),(479,9371954913422083604622),(485,554003234286264358),(496,2535563671855448907461402672087084),(505,1819512527668027438),(509,119688342092277903713206338),(529,1044959372659728548),(535,38387564205356127328329801),(539,508963938873499696),(543,7516635188),(546,77380587606836833867497653),(549,62126098341920),(552,123156644495414),(554,62129588469801),(555,4095641109555126394930),(565,1071984270166769830),(567,68725181653069),(587,6510256181),(591,2535581007852476998544656895000622),(592,119989097627488584571437060),(593,70124929224335269256724533),(594,468430991934283783),(595,14905541226988002680864),(600,1639371844329504812),(601,1639378441399271468),(606,138554371571884),(615,13503584177088541540430),(616,18777455063624665444250617059949461508),(617,13503584177088541343790),(618,13503584176538181550126),(623,131407076245678),(624,139654017433774),(641,140204712927415),(643,124809335447748),(648,9408947493957323702462),(651,53332622811168),(673,468412297619251205),(674,391858249034440711),(675,4161142805),(682,563000534983155748),(683,110621361574200783258705973),(689,1144052860663316666),(699,67623992074276),(703,1153060608667254972),(705,3837386676579804168214),(707,1099005315826131108),(708,1148557008301367458),(710,123615875086332472095555588),(720,1153061708313116862),(721,139654017376430),(728,1148541065248735328),(729,1751936540138848260),(730,1769950938648330244),(731,9003029034199143522468),(732,1787965337157812228),(733,136905037242564),(734,1751958533056086060),(735,1823994134176776196),(736,3318039),(737,1842008532686258180),(738,75566866777478066511241399),(739,127006747828393),(741,12147621942),(742,3318029),(744,1148555359436914863),(745,1153061708313116847),(746,139104663568468),(747,123151745204264),(748,47832917008403),(749,508966138500735024),(751,1747420847360221188),(752,3252517),(754,77078245480477032680243375),(755,761165517469425716),(757,623995532835135331207757758596),(758,727939572995847766944275300358),(759,9408979015306290381007),(760,3350823),(761,1769972931565568044),(762,1153061707238965410),(763,1783483730447679532),(764,14352044320389790793794),(765,1819512527466643500),(766,572025877991907383),(767,14499618272979467206722),(768,68726724927508),(769,468400752277233669),(770,119687567288493311217205314),(772,80273342496875),(774,3252549),(775,76473118397796776538341508),(776,3318085),(778,109962504765494),(779,572019282331631663),(780,1044962118283944007),(781,127554355568709),(782,9408965512754081022142),(784,14942340130748496445506),(785,756685010740740136),(786,14610298737421724516418),(787,2150158272886847717547753259286534),(788,4538394495273078022217),(789,27112816739),(790,2271892347914856037619194541916176),(791,77078097870495643770126498),(792,3318097),(795,572025878663045173),(796,3318111),(797,900800198816596040),(798,33853944816841031409844268),(799,1107986125593895078),(800,572019281995980887),(801,92915712581717),(802,262463237929061735117369688068),(804,33853944681730844303654916),(807,954843394345042004),(808,1134987379439861884),(811,1143994578694602878),(812,80273342496880),(813,963850593599782998),(814,819735405523927094),(815,1035908187637710950),(816,1008886589873487968),(817,2150098844208105591415721020260358),(818,1117012568181407864),(825,4990062091780815740251610734182534),(826,76473782561602588541460497),(828,1148557009912430780),(832,8560329705973257527462),(833,986383987449807003),(839,463918595878346759),(840,4021858626415561875526),(842,1153061705090981983),(849,77380587633871627382128813),(856,1008906378532266037),(863,5704802357),(870,508966138500743209),(875,1148557009912316094),(876,8486403092793753395252),(883,1157565308946219104),(889,119989355976491107170304004),(891,136904633532470),(893,12683968544),(895,4169432588350818648072),(896,9445881522749001416894),(897,17614096576441723501253926498907381780),(898,1076422440597127216),(900,69825498669118),(902,1116972980930379896),(904,123314603042287727034376258),(905,1144045712495468726),(906,42041906573270440252408935167459459104),(912,633902377325937933076073472041),(921,572025878461669447),(929,9445881522748464619742),(936,74962403890174455469899940),(941,9445881522749001547983),(947,68725584339004),(949,9445881522749001294014),(951,569520124558573217209754656820),(952,69519875879093912216346676),(953,40878608940755437874414784485063458950),(960,463922444504809545),(961,900812292571865160),(962,1035927977974374454),(963,69827377741886),(964,51682885672982),(965,604184865207123403860475289620),(966,69825297276990),(967,463922444504735766),(968,572024230469492798),(969,1144006672785547369),(970,51682885394454),(971,34088551882774),(972,1148557009912430812),(973,9445881522748330311893),(974,50583374045204),(975,119859049816219),(976,71334740735372763992096820),(977,8053751880),(978,136352931709012),(979,8053850184),(980,92369916469353),(981,12950091770787864870978),(982,117109263433768),(983,92365419872296),(984,77078097843478997297914022),(985,12147687464),(986,810740300024455220),(987,123151745450056),(988,6443139144),(989,6443155528),(990,74357498236005668642955430),(991,7181090856),(992,8053489704),(993,9445881522748867313852),(994,69827176415287),(995,9408979022453115945148),(996,1035920281392980070),(997,3173137230899041058820),(998,98964100153396),(1000,96113661366432238636785710),(1001,136905774579798),(1002,139104663273524),(1003,262470492037476332793191841836),(1005,13489864790),(1006,8053768264),(1009,46733808001044),(1010,572008835561537558),(1011,69827377766453),(1012,572019278774345760),(1013,69827377725500),(1014,16710549556),(1015,69822679760934),(1017,32989040255012),(1018,68723033915428),(1019,563000534983155732),(1020,45633759518740),(1021,572010484829143110),(1022,508960090515644448),(1023,13540387581146570522690),(1024,2271904730338006202848682145497134),(1027,3557163040),(1028,34088551882790),(1029,9445881522749001547998),(1030,73753182904654541010337960),(1032,262473212563341868572330221634),(1034,68725986951200),(1036,1099005867595432045),(1037,108308070047826),(1038,9335151507164628623556),(1039,1139538264241840292),(1040,76473634987712128386293907),(1041,68726724984891),(1042,6510313552),(1044,8389607516),(1045,53332622876704),(1047,69827377856604),(1048,69822679785510),(1049,76473634987712128990462130),(1050,50583239802933),(1052,69822679752751),(1055,62126433837088),(1056,508960090381426720),(1057,68723033899040),(1058,1148555905367113890),(1059,508946892819054600),(1060,4169401049959085973512),(1061,30240126844950),(1062,68727664943149),(1063,38388007008284184792236081),(1064,73753035303646265017598037),(1065,314473646348532946167048814636),(1066,563017029805252677),(1067,277331515939624790701357154348),(1070,32989040254996),(1071,68723168157716),(1072,4169432588350818664516),(1073,4058752127206357917734),(1074,68725651431484),(1075,563000536661000252),(1076,53332018855968),(1077,9335178535359059820717),(1080,1148553160883396798),(1082,9445881522749001547966),(1083,53332153114677),(1084,130304812990644),(1085,1044959372659425413),(1086,37783433377475084505653318),(1087,9371909852130196578344),(1088,75566940623001156706558099),(1089,1148553160883421371),(1090,6510067760),(1091,69825498374192),(1092,572019281593032745),(1093,53332153114644),(1094,311992929939422362203222278210),(1095,62126433763345),(1097,9003056067342384013476),(1098,1067415241476603952),(1099,69827377668149),(1101,68725315903541),(1102,495453140528291910),(1103,4058752127208035762198),(1104,68725181661237),(1105,572024230469492830),(1106,136904701427878),(1109,314470321470415540720478142508),(1110,37480722203628425615786028),(1111,3837386689776091471910),(1112,1121527164670107874),(1113,4058752127206894788649),(1114,4685981958661636407358),(1115,69827377872990),(1117,68723436593188),(1118,1035944471051493460),(1119,572025879736934494),(1120,572025879736934462),(1121,8781690634858913120422),(1122,3837283095438514528273),(1123,463918595878494230),(1124,4058752127208035786790),(1126,4685981960860727042096),(1127,9664077865),(1128,123707138310196),(1130,69827377872958),(1131,109959283810345),(1134,53332421550148),(1135,69825498669088),(1136,7181320242),(1137,45633893752854),(1138,108313439215748),(1139,3837386691973973729321),(1140,247725470047715335),(1141,1144034165945630846),(1142,1067415241476603984),(1143,508960089911697440),(1144,62129588469840),(1145,16912310332),(1146,8389484636),(1148,9408965508355497582782),(1149,69827176046639),(1151,16912310325),(1153,1153061709319749815),(1154,69827176546359),(1156,468430992672219143),(1157,1837535725022232626),(1158,8523702366),(1159,8523595835),(1160,134702322122836),(1161,9445872513900345000045),(1162,68727060406304),(1163,1004420926618452022),(1164,1148522370866495654),(1165,631425591586668718407550746814),(1166,69826370846779),(1167,14610330271413866733609),(1168,572019281391763503),(1169,1819512527466668073),(1170,69822209974304),(1171,981902380337037398),(1172,50583642480708),(1173,8389402718),(1174,8389607521),(1175,122408425186410819356295234),(1176,121502545199136),(1177,1004420928631717972),(1179,119860593524848),(1180,9408979023553500029150),(1182,96766755176583),(1183,270245118056210477),(1185,2271899774345981467347977513771069),(1186,56628540227631),(1187,463901001544548359),(1188,468430992672694351),(1189,42374132388109497791028127430919815206),(1190,9408961004756541432034),(1191,68727664902197),(1192,436900845800652817),(1193,6510329941),(1197,572019281996005438),(1198,29140078370836),(1199,756671264898752552),(1200,16712057063),(1201,69823015346208),(1202,563003285842878496),(1203,9224480056519031406770),(1204,1126036811544150194),(1205,463901001544704022),(1208,69825498636373),(1209,5704687666),(1211,15089819494550180372486),(1213,1153060609606779068),(1214,9408979025753060155582),(1215,5704704053),(1216,88255421988844984502124548),(1217,3557179412),(1218,3691421716),(1219,69825498636355),(1220,6510067772),(1221,8389402686),(1222,1153061708313141438),(1223,1153061708312993982),(1225,8744680027829260558468),(1226,6308945987),(1227,572025878663061559),(1228,4026925073),(1230,69823015346224),(1231,69822679785494),(1232,508967238012313617),(1233,508967238012370985),(1235,121502545084448),(1236,12684083232),(1237,6509994032),(1239,68726725247029),(1240,126451958227017),(1241,4161183776),(1242,12818284592),(1244,14295171158),(1245,563000534513369133),(1246,16040902799),(1247,391858251249369095),(1249,631424986976139899957829845014),(1250,1139538264241643693),(1251,77078097870495646521802942),(1252,572025879535558743),(1254,2555860942180513008015369606545454),(1258,120960574963908),(1259,3557179428),(1260,33539064520742),(1261,4058752127208774099017),(1262,77078356151936474907336882),(1263,54432000286740),(1264,138550612820022),(1266,311992929976338370547801489474),(1268,1148539965468762310),(1270,47832447107091),(1271,563017029335531597),(1272,13503584176538181550119),(1273,508966138500743185),(1275,9408979025203304448222),(1276,508963937866604583),(1277,2515298598550982996049172416266306),(1278,10256777048639016419346),(1279,69826371084375),(1280,4161232928),(1281,2576128491667288936085707345477676),(1282,243207025469734916),(1283,252559716987521837668862312452),(1284,138549807513654),(1288,1148557009912447198),(1290,4169459613798484222000),(1291,572017632325853246),(1293,136905774579814),(1294,1008926177124515936),(1295,262470492037476332790507159556),(1296,14905446626106859135008),(1298,14161494171),(1299,163426221028544491710826299398),(1300,4686022496006420889679),(1301,423386199232208969),(1302,12685050031),(1304,68725181481013),(1307,32040297801484556246286402),(1308,319785261900906500),(1309,243207025671061508),(1310,463904850171043881),(1311,3837386668332997222408),(1313,1153061709319823535),(1314,123157449801782),(1315,109963310071862),(1316,9445881521099197178046),(1317,14905446623357811671084),(1318,423386199232012307),(1320,8389115952),(1321,572008833883758630),(1327,68723637919792),(1328,1842030525804879918),(1329,4685936917166730846270),(1330,68725584339012),(1331,4685941425713019543593),(1332,97318457409577),(1333,1319612968828518444),(1334,68726725238869),(1338,90713736257586),(1339,18777597050402363529304283675741339692),(1340,69827377856572),(1341,50583374045252),(1343,4058752127208505663561),(1345,62126568210473),(1347,3837359658831538552840),(1348,8523726907),(1349,17613609726801645310645872814238875652),(1352,1639378441399312428),(1353,119688342123810798424244268),(1355,68727060545581),(1356,4169459613797343174701),(1357,508967238012370989),(1358,436895898468458528),(1360,53331683287072),(1361,62128917159968),(1362,262474118076930293647676858374),(1364,12818284576),(1365,4612235519711716900941),(1367,1819524075560099884),(1371,8052374130474456311964522525278231),(1373,563017029469773901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x161e14580eb0b0d 0x2f405b840f0f3d 0x1f6643b86d08f9f 0x7400980190c75) (w 0x30c01887b08fbf 0xa1c40e40318a6a 0x20340aa8448850f 0x1f864b8877c8f63)) (q (w 0x18623f8c97f0dd5 0x91c1d5461981ea 0x200e0f186e88757 0x21d2402c0c504c9) (w 0xfdc481480f89be 0x106c21089369027 0x16c448148179206 0x22c44587a6903b))) (q (q (w 0x20b620d82de904f 0x233241bc2391479 0x78c36d483b88f2 0x216617988ac907b) (w 0x268a3e6c8270f99 0x12144b08827897e 0x8c451e485b867a 0x209e41389f690db)) (q (w 0x1ac2437c19f0fad 0x1ac643b83a703c6 0x8ba407c76b101d 0x12a436641fd83fa) (w 0x216642c89a290e7 0x18fa448c1e30dc1 0xec430741118222 0x183a1d8c01101a2)))) (q (q (q (w 0x2266006863f852a 0x2852453c155089d 0x61c1f948a9890a 0x1dc41fb88269173) (w 0xcf436a852f090a 0x1b1a3b8c35310b6 0x1b3c3b88827874e 0x1dc63e686b10d3a)) (q (w 0x258442dc4bf1429 0x1214212876f0322 0x1a7441383530d9e 0x1ac63e687710d62) (w 0x1f62066c4d90199 0x130c53b476f8d62 0x93415b80088ee3 0x1d5428187f0856f))) (q (q (w 0x1ac43be86d10ede 0x1f3606d81bc8edf 0x1f6635882190da1 0x1fc63b789710f4d) (w 0xd9a088c53d0221 0x2ec03ec07d0782 0x66c332851d082a 0xda44b983e907de)) (q (w 0x1f410343c186f2 0x25ca465c1af0b8a 0x232c06181110336 0xde41b48581096e) (w 0x15e2465c4410a46 0x103c33284b50872 0x147403e80bb082a 0x14f4220852306d2))))) (q (q (q (q (w 0x9e425b88a68873 0x10e40d78371045e 0x1a5c1bc83c11196 0x14f41a984410a46) (w 0x1dd40c8825d0462 0x1dbc3ec89710eaa 0xf0635886d10d6a 0x188221cc049023d)) (q (w 0x2abc3ce83d107c6 0x157408880c30286 0x1da412e83c10a2a 0x64418e86970e16) (w 0x1ad43ba876f0fb2 0x2aba1e0c6b10fe2 0x9ec3108a8312ba 0x1d7c3c0840306e2))) (q (q (w 0x1f6442e86eb0782 0x1da41a9876f063a 0x1ad43f886d10e16 0x211a1e0c6b10eea) (w 0x22c1e043e38092 0x19ca3b7c6b10da2 0x17e031805f02fe 0xc1a0bfc02f11c9)) (q (w 0x10644f443078a3e 0x115624184548f3b 0x28fa3ecc4751199 0x140c40e47f188fa) (w 0x9be1378810903b 0x1c4a030c01500c1 0x126424f471389ae 0x1dc624d8770893f)))) (q (q (q (w 0x214a02fc17700bd 0x89c5184177921a 0x9be24e826e9023 0x8b2030c2e300c1) (w 0x1ac20fbc70103ee 0x105c05c449d83d2 0x214e06288408d63 0x229e19c804b143d)) (q (w 0x232e12985510f89 0x15e2466c1eb0939 0x14540ed48d38602 0x7841e048d98a12) (w 0x1bac4c286d08783 0x1f821e0c8cd0782 0x23343f0c755119a 0xf040ee86ea91b7))) (q (q (w 0xe9446d48e5919a 0x23de466877491b7 0x1e24048808f1195 0xc743b4835306e2) (w 0x239446d88f70e4a 0x1c0a3c4c8cd0efa 0x3f4313470386a6 0x100c38185d903ae)) (q (w 0x8e43b483530f12 0x1c9447b831d11ca 0x189e466877d11b6 0x121415f88a70581) (w 0xf0431387b28e07 0x6ac04e82068c4f 0x6ec0618665048e 0x174415489c5050e)))))) (q (q (q (q (q (w 0x149c34b848b0882 0x94c38147898ab2 0x232e06287fc914f 0x1d542c4c6970b11) (w 0x189c1e088cd1116 0x189e06289628783 0x1f8246dc1911429 0x149c05c47e1893a)) (q (w 0x179205cc5a70a5e 0x10c22f2c421049e 0x239606285b90c0a 0x1e2424582870401) (w 0x1c92100c4410a4e 0xf6406282011082 0x22447788e48403 0x1a3c1ec80c50106))) (q (q (w 0x77437582010ebe 0x12743b4870b0eea 0x1f841e083530ede 0x122426b894c8403) (w 0x12743aa468f8882 0x64408d42018402 0x12742c482008f13 0x1bac11c85468403)) (q (w 0x1dbc100877d03ba 0x1ad41e087750322 0x5c42d04201893a 0xf0404586d082e3) (w 0x127606389508783 0x1eca1e0c8cd0781 0x8061e08201022e 0xf0623a847d0d65)))) (q (q (q (w 0x1aac2c4c4830ea5 0x235c4af87828edf 0x294c30c85928f07 0x1e2a30cc3ff0ff6) (w 0x4239808b0432 0x148c0ee87b50f17 0x41e087c90882 0x120c3b247b38402)) (q (w 0xfe415147b58d5e 0x20ac015830f05de 0x3141b6836f086a 0x1e0c159835307b2) (w 0xbbe10080010f6a 0x1ed634f84830dd1 0xbbc3b785a90d61 0x1f243d487930a6a))) (q (q (w 0x15040f685230782 0xbbe10080010f66 0x8e430c83a50edd 0x1f243d987b505de) (w 0x11cc1a983c10f06 0x1862177c2010002 0x2741e246b18472 0x1aec35886c6878b)) (q (w 0x1aee0f082ee8d63 0x1b223d9c1e505dd 0x1d4a3dac6cf08ea 0x723f0c74d08ea) (w 0xab400f81b306ca 0xc42c382870552 0x1b5436085590a6a 0x1b3c33d86b10902))))) (q (q (q (q (w 0x29c35d852306a6 0x423982ef0882 0x148c220878b0402 0x21dc3f041b38402) (w 0x80400081b30f6a 0x1104291878a8367 0x120446842ad8402 0x6cc00082ad0d9e)) (q (w 0x25fc3c241b38402 0x1aec00081b30f6a 0x1c720d9c7b30402 0x98a100c72308ea) (w 0xfc416f42ad955e 0x121442d42df87d6 0xd96409877885df 0x14942ac86a30f35))) (q (q (w 0x9344d986d48b0f 0x32c21946a38462 0x1aee0c189248d63 0x2abc12f88b904c5) (w 0x1ece11d82a48f17 0x2f23dac0dd0b7d 0x105620a87e180ba 0x204e1f483ef04d9)) (q (w 0x216e220848b0845 0x149425a828d089d 0xfac1f8866490ef 0x23360c68aae9173) (w 0x17ea339c4e10ce5 0x992468c20d043a 0xee2466c25f119a 0xee620183590aa2)))) (q (q (q (w 0x14d42d4841703ed 0x4941f941f78ab2 0x6fa3c5c78b119a 0x51413248e5833e) (w 0x13ba47bc2170386 0xff41fc85570e22 0x13be32a81c706e6 0x155e1ff878d0c31)) (q (w 0x2440ea803f070d 0x186624084ea807f 0xbac00c801d04e1 0x32232ac293051a) (w 0x87415648fd81b6 0x23f2156c8cd0322 0x23360e38373033a 0x7da44ac16d1129))) (q (q (w 0xa1416041f78a46 0x6440c38a068583 0x267c4ce88310122 0x100c1ac838291fb) (w 0x20e408c81069203 0x17a410c8547037a 0x8e40ce80070b6a 0x12bc54941199062)) (q (w 0x247c19c84f309e2 0xd6c52644af8c4a 0x241e0c889aa8bd3 0x1f3a48fc3dd0fad) (w 0x13e43d9492580b2 0x16fa3d9c1bf04d2 0x47c55780dd0092 0x30c07a81430236))))))) (q (q (q (q (q (q (w 0x1fc08881db0132 0x14f403883610362 0xefc02340718462 0x21e2023c11300b2) (w 0x76c2be8579035e 0x2042df411191b2 0x36c0248aaf04d2 0x8ec10c811b023e)) (q (w 0x287402e80b68363 0x4441f583f10f3e 0x840d880f503b6 0x19b403880470cc2) (w 0x201c12e80c10462 0x8640f086ab0322 0x1d643a985ad0902 0xe743aa874f0d12))) (q (q (w 0x14f4292800706f2 0x1b1a023c1b30f72 0x1ba2038c047073a 0x21c47e4111930a) (w 0x267c047821910ba 0x1d643a9800708a6 0x21e604888e8877f 0xe7436383bf0dc1)) (q (w 0xa408c407180e2 0x4660ce885d037a 0xefe04080870b7d 0x8640f1899d0dc1) (w 0x1d4c0f586ab0322 0xe6c36388e98eb2 0x17c168407180e2 0x23640d787cf0b02)))) (q (q (q (w 0x1104291853d03b6 0x46c06e81b085a3 0x249451686728363 0x6c407a81db05a2) (w 0xde40608669082a 0x14f43428731000e 0x120c11881910d86 0xe94220873b0e6a)) (q (w 0x6cc3dc80710e5a 0x105406086688363 0xdc2a242d19026 0x13fc0ed80f5023e) (w 0x9a60df82690336 0x8c413282d10361 0x784353819104ba 0x1b0c39687350432))) (q (q (w 0x6c60d980710e6e 0x267c04882190231 0x114c39d82390bb2 0x1b0c0d886dd0366) (w 0x1cb41d381b300e2 0x22ba08cc1b300e2 0x13ec1c041b18d2a 0x15161af851c85a3)) (q (w 0x19ce06a80d705d6 0x1f3e2ac824f0459 0x23f61f583f11439 0x9d2100c9b10401) (w 0x104c2f742eb85d6 0x15e425a826c8bdf 0x1e040e7878c924b 0x288249ac8af0f1e))))) (q (q (q (q (w 0xcdc550493b91a2 0x8dc0c182629283 0x1884253493b9276 0x1e040bb44a791be) (w 0x28020bbc3590aa2 0x8cc34f4551846a 0x63419d89030fae 0x1a8435786b30d72)) (q (w 0x5b4276490382c2 0x255645687d712a3 0x145c15688df0c41 0x255e0a98198855b) (w 0x1e02489c5491225 0x1a924acc8a309ee 0xffc4afc7fd0742 0xfc3da81bc92db))) (q (q (w 0x1ed60d385e9033a 0x97c3da88170dd1 0x1d9438382650312 0x172a3dac79b096a) (w 0xf3419886211442 0x1c8c21884330a2e 0x8243da86cf0742 0x24c435987650e0e)) (q (w 0x1a4c2c385f48f6b 0x20404388cc902f 0x97c08881bd0466 0x1d940ce82650306) (w 0x13742e949318dd2 0x24c436784dd8376 0x205c1f583f1126e 0x8243da83f706ca)))) (q (q (q (w 0x3143bc86b30d26 0x18840bb83448ba7 0x145c55780cb0c62 0x6240c7825f0866) (w 0x1c1c10483ff04ca 0x174c06286b30eca 0xf04476879a82ef 0x12fc21a86ad078e)) (q (w 0x167c2d089030a6a 0x257c1fb83fd07f2 0x1564132825f0462 0x63e0bb82090d72) (w 0x8241ff883f12bd 0x5dc104883f031e 0x1740364177818a 0x1c8a0c7c181119e))) (q (q (w 0x1f5c19b83458742 0x98c10e820d046e 0x1d94383818f04ca 0x1ba4197830b018a) (w 0x10d421883f906ca 0xfac49b83c70d66 0x15f406287c3096a 0x63e29287790ab2)) (q (w 0x243c3b28707094d 0xffc21980cb0a2e 0x3140bb818f0d66 0x6640b981708197) (w 0x17421a832f00da 0xb7c33380c50842 0x15f433a84b7078e 0x149435c85590f86)))))) (q (q (q (q (q (w 0x13b434a843082e3 0x1f0c2be84a9078e 0x149422241738ab2 0xfe419d8954831f) (w 0xf1c218843507fa 0x241c10e86d5031e 0x5cc0f884550aca 0x1c29281910462)) (q (w 0x3140c88263107e 0x5c6065817702e2 0x15f422082a905bd 0xf043c185590f92) (w 0x5c423984830f26 0x5c606581770a4a 0xab20b9c0c512d9 0x24344c38433066a))) (q (q (w 0x5c40b980c507fe 0x8dc46640cb8196 0x21c12e81bd02e3 0x67442e81ef0102) (w 0x8243a786c7045e 0x1a40bf844c82e7 0x1b3406c843d065e 0xa7407f811b08be)) (q (w 0x290c38d874d092a 0x5cc0dd83a100b6 0x304336881d0dc2 0x1bec34485410a4a) (w 0x1dbc35587530322 0x1e6c25a84a90b0e 0xc820b9c0cb0eb2 0x28b44ab806d136a)))) (q (q (q (w 0x1aac3a981910412 0x19b402e842109ba 0x1bec0b988fd0182 0x1aac34487590322) (w 0x1f620b9c0cb0ea6 0x170a0bbc8a31226 0x46c04080870202 0xb5c45680db12ba)) (q (w 0x1f644ff84f105e6 0x5dc20280db8982 0x11c3a641018aca 0x1b1c4ce86e10202) (w 0x1d3c37e85410a4a 0x5cc35581910b0a 0x32c3b787530412 0x4064ce8a44808f))) (q (q (w 0x6440b98209008e 0x11e06586ab0ea6 0x36c0bbc0710e99 0x1d3c37e85650d8e) (w 0x1d4c0c885850ede 0x11c47e830b0d56 0x64408080cb02e6 0x1d4c355820902e6)) (q (w 0x8c44c740478196 0x13b412e84bf0203 0x1dbc35581910432 0x23f43e184a90ea6) (w 0x14943ac85590afa 0x9720b9c0cb008e 0x9407141018202 0x1fc42fb811b0bc2))))) (q (q (q (q (w 0x1d6a0bfc4c501fe 0x8340bf874d0a6a 0x9143708101043a 0x1a243a784ed097e) (w 0x1aac0b984b70322 0x1f0c25487530ede 0x1d642ac857d11fa 0x40606580470a4a)) (q (w 0x4042c280cb00e1 0x12a43ec817682e7 0x1d4c0c881010b0a 0x5de06581b70d56) (w 0xc2c0b980db0e99 0x6dc0bb857f11fa 0x1dbc3a786fd0aca 0x1d4c0c88101008e))) (q (q (w 0x1ee206dc0cb0d56 0x2841dc87d70672 0x974131821d041a 0x1b34185874f0dfa) (w 0x12a411c81910c2e 0x18c05e4173948a 0x3041fb866d02f6 0x18e11c82630f8a)) (q (w 0x18c370807b04d5 0x3b407880c300ae 0x15242ae81c501b2 0x5cc2bd85090a2a) (w 0x63c1e383f111fa 0x14940d980db0d8e 0x404023876f0d12 0x32c35587530322)))) (q (q (q (w 0x97c0c681a6808f 0x61c38a405784ca 0x188402b820911a2 0x25041fe83f900c7) (w 0xe84352833d0ffa 0x149406286af0d42 0x32e44a858080f7 0x36e05680ab0385)) (q (w 0x4064ca85e90b19 0x170c0808795007d 0x1d9201fc5e9132a 0xffc358417388aa) (w 0x8740c4826482ef 0xafc025828482f7 0x22b20bfc33d1092 0xa7406f84d5024a))) (q (q (w 0x17fc305864d02fe 0xcf44fd849b0bf2 0xe843c140df800e 0x12a406c8750824b) (w 0x2314279812104f2 0x5fe1598193009a 0x13ec22d80fb09a5 0x3ee3c0829d115e)) (q (w 0x28ec149803504e1 0xd4404383770de6 0x1f440fc8501037e 0x220412f81831246) (w 0x10fc3748219100e 0x133c22085351276 0x194c07d875d0c56 0x1d9431086250c0e)))))))) (q (q (q (q (q (q (q (w 0x16142ac86b30d26 0x1ff44a080070a4a 0x10cc1988431079a 0x109402385410b5a) (w 0x2403d869e81f7 0x1acc19e89fb097e 0x1ee2ac80070aca 0x22041bb82930cb1)) (q (w 0x2ec2208059144a 0x248c0f782b7017a 0x201c3518539119e 0x24ec21f85cb0dd2) (w 0x1ec06f81730c42 0x14940d985650ab2 0xffc1fb8941000e 0x16b407d83f907fa))) (q (q (w 0x1ee21280470a82 0x172c37486a30179 0x19bc310805d1276 0x1c3598765126e) (w 0xcc41fb83ff07f2 0x10d4218833d067e 0x1ec1e383eb07e2 0xf34218407b9282)) (q (w 0x22b44a840df87f2 0x98c10e820d0636 0x64441f8711066a 0x159439185170866) (w 0x291a07dc71f01be 0x241c31086c11276 0x3ec1fe87231546 0x1c03d86a50e3e)))) (q (q (q (w 0xf1203dc3a101be 0x31403d40fb86be 0x2ac42e407b824a 0xf343884125815a) (w 0x1b520c4c4330862 0x794367418f83ca 0xe840f286c08327 0x15c22588d083f3)) (q (w 0x7e403d42458c42 0x864043885c83f3 0xb5c01f819304d7 0x1ff419883cd0eca) (w 0x1ec21984310a2e 0x1ba2156c0c5000e 0x3143fe82df83c2 0xfa156c2ad00f6))) (q (q (w 0xd140fc818904d6 0xab400383a10e3e 0xe8430a4189818a 0x62603d82ad0312) (w 0x97a0fcc08f0941 0x250410c8621034e 0x126424d8240855b 0xc8646880568483)) (q (w 0x18e19e894100c5 0x201c10c893f0559 0x1f3c2d042ad833a 0xafc01382848677) (w 0x27c40ea433f8586 0x27ec19f837f053a 0x18142ff860d0c9a 0xcf41fc83fd07fe))))) (q (q (q (q (w 0xd963b282ac83ab 0x17ca1e0c3f907fa 0x13543cb864d0466 0x61c0c6837f053a) (w 0xbd427584f3057e 0xff41ff81d505f6 0x10d41e088f1033a 0x75419e836483ab)) (q (w 0xff400381b30aca 0x18a0eac18907f2 0x64c4788559000e 0xff41fc81d50a4a) (w 0x64a031c07b0312 0x18c0c74365867a 0xffc03d81d506ca 0x183430240638312))) (q (q (w 0xafc17a818f867e 0x12fc4a089fa83ab 0x123429a846706cb 0x1c2b286e30882) (w 0xd9400443c1867a 0x75414b829d0782 0x6cc2b2843511e2 0x15641fc83fd000e)) (q (w 0x6241fb82df067a 0x88a0eac07b00c6 0x1ec03181d507fe 0xd6c17c40638312) (w 0x75602785c90b6a 0x752031c0c500c5 0x129415f82c3004e 0x322013c007053a)))) (q (q (q (w 0x8dc11981450e3e 0x97c0de83a10102 0x201c135821910ba 0x3140ce8063000e) (w 0x75655182448193 0x1c03d819300a2 0x3240c483f907fa 0xa40704051818a)) (q (w 0x18c02886148193 0x752028c3a100f6 0x18e0e3837301be 0x8020c4c86f037d) (w 0xfc16b41938742 0xe040888359010e 0x1d941a282b90662 0x18a01fc37300a2))) (q (q (w 0x120419a80638e3e 0xe8428b8051007e 0x120436d403f8866 0xe8401f81118dd2) (w 0xab4391403f80a2 0x18a0eac7650742 0x1ba2031c0510902 0x1b6a0eac37303aa)) (q (w 0xe840ea848100c6 0x14401f83fd07f2 0xe8424086c0807f 0xfe028803f0d9e) (w 0x31401f81e500f5 0xfc0f0807a807f 0x1d8c23d8728807f 0x242417481bc80a3)))))) (q (q (q (q (q (w 0x1e3c27f84fb06b6 0x12c46640638f02 0x27b408d82370466 0x1ee07f8a3d0fe2) (w 0x86403183f7056d 0x64403d86e10ab2 0xfc3a7874d0ea6 0x16b4355871b0d8e)) (q (w 0x1e0c2a0803f008e 0xeb402e865480c7 0x102411883f7017a 0x18d40e88781089a) (w 0x13ec21e80d90cda 0x13402585b909fa 0x27b422f811b0986 0x3fc45987f1094a))) (q (q (w 0x7240c8829d0dfa 0x18c0db803f0a4a 0x1d4c38d85ad0b0a 0xfc3a680470d56) (w 0xe742a084950f06 0x238c46340638742 0x16fc0fc894683ab 0x88e11981a70bee)) (q (w 0x1c6c14e83390581 0x13cc060804f0742 0x53c2e4860b00ae 0x16d42d985bf031a) (w 0x21740de80810446 0x1c08b821904d6 0x12940ce82370e9e 0x1982027c03f0366)))) (q (q (q (w 0x13c22840578526 0x864167404f807e 0x45c0ce85d9094a 0x1c3a9804f08a2) (w 0x64c1ce8063007e 0x227c0e78460809f 0x1304314858e8327 0x9ae03b89828447)) (q (w 0x79436342ad940a 0xe7401f8063009e 0xfc1ce874c809f 0x8ec12e404f809e) (w 0x44e08981da80c7 0xae62ac853512f9 0x2040de823302e1 0x180c0ce82190a8e))) (q (q (w 0x5c601f89850e9e 0x81a160c5730f61 0x220c0d7806d016a 0x30c0cc832f097e) (w 0x12a425b84f309da 0x110406682c10b02 0x270a05ac5350ab2 0xfdc2ca83811472)) (q (w 0x7fc2e280bb06a2 0x24f413841998a6a 0x5540ac844f0526 0x15cc4ab8199045e) (w 0x14d42208881145a 0xfc03885590a4a 0x2940044155809e 0x13b41bb84bf06be))))) (q (q (q (q (w 0x160425484b50886 0x8c433680b502aa 0x201c2a380810182 0x1b842ac86890a4a) (w 0x1b9c0c8860302e2 0x1b1c023804f00e2 0x1aac243803f0d56 0x32c13440a5807e)) (q (w 0x8c406e866d02aa 0x9740e180c10342 0x149410c8807037e 0x1564344874f0dfa) (w 0x1c437381910a6a 0x1aac3638047009e 0x5c4052803f0dc2 0x1b1c02386e70322))) (q (q (w 0xfc03886ab090e 0x10842d240a5809e 0x135c10c825d0462 0x29429a855911fa) (w 0x1b1c03886e70322 0xfc3558047009e 0xddc51280b6814b 0x174402f841b0caa)) (q (w 0x8ac0dd824f0bca 0x1a24220852506f2 0x156401f871b014a 0x18ba05ac04f0a6a) (w 0x13b425f85b10ba2 0x160425484b5096e 0x6442ac8535016a 0x150429287530b5a)))) (q (q (q (w 0x121c0238689009e 0x2d601f871b0d56 0x113c03081ad00ad 0x220c06180ed038a) (w 0x14d426b85b10bca 0x15c42ba856f0b5a 0x149405a83f111fa 0x1a2402784410a82)) (q (w 0xfc38d80a5008e 0x135c07d8a1c808f 0x16c40e585a50ae2 0x110429288770892) (w 0x4ec29a85590d12 0x3644eb4057848e 0xfc027819d00ae 0x1b1c038803108a2))) (q (q (w 0x1234053803f0d12 0x11c0f2804f0882 0xfe0c8899c8063 0xc61d0839d0061) (w 0x1a7a023c04b0241 0x137a027c6b90472 0xe240bc8465064e 0x167c2d0851311b2)) (q (w 0xcf412040578a72 0x29638f80718eca 0x78c3df81730ed1 0x1fe41b740a78dca) (w 0x2de0c88804816b 0x744065c0f71515 0x55610c8a8281f7 0x1c2dc83d30c49))))))) (q (q (q (q (q (q (w 0x252418782d082e3 0x68613f83708333 0x6be38b84810e69 0x1ec25f87430e5d) (w 0x1cd439881911346 0x9c0fb872e80f7 0xb8c03d834f00ca 0x1a1421287b905ba)) (q (w 0xe740d783930e56 0xfa421d832f074a 0x12fc275873480cb 0x1f542bc833b0952) (w 0xe740d7868500ca 0x10ec197855b074a 0x7943d7406587d2 0x24442bc84a90d9a))) (q (q (w 0x1594111872f0232 0x10943dc83e90ab6 0x1cec19783930e56 0x1cec11c8735073a) (w 0xe740d7843b00ca 0x92a032c3e9074a 0x2ea03dc39d0d0a 0x15e4116815b0d06)) (q (w 0x25ec34285230ab6 0x13433441f78ab6 0x78405e87af00b6 0xa7416181f70492) (w 0xcbc0ee81190e5e 0x19436e807b0876 0xe943dc872b035e 0x10942ad839d0726)))) (q (q (q (w 0x35c28e406587d2 0x6cc362407b81aa 0x6cc32741f78d86 0x103c03241ff8062) (w 0x8ae1e5858e840f 0x90649381b304d9 0x164a123c5371271 0x289a124c401098e)) (q (w 0x8542fb424b895a 0x15642d64269828e 0x1f32136c57f0b02 0x28c0fd42c1844a) (w 0x1b72051c7871406 0x5fa0fdc6df0366 0x192c259417f8682 0xffc4ac42d18636))) (q (q (w 0xba6244844c85bf 0xbe645884bf1391 0x127a193c7e70e75 0x1e02197c54f0a9a) (w 0x1cb219dc3590806 0x11b21a2c1b30062 0x14ec15580d301ae 0x10640fa42ab8d0e)) (q (w 0xc40fb434f883a 0x34c46143658d8a 0x12241a343c181ae 0x34409985650a42) (w 0x78c32e413381ae 0x5c008801b068f 0xf2e0f58676878b 0x188a1f5c1eb0d2d))))) (q (q (q (q (w 0xf1411c83eb147a 0x4400b81e9003e 0x7a1e2c6970036 0x6c34b81e9147a) (w 0x203a1f5c0170022 0x118221dc52f0b4e 0x159a0d8c29d0362 0x12c24f831507b6)) (q (w 0x1a243c0884707f2 0x16ac26184f509f6 0x6c44f6846108be 0x1a641d4863b053a) (w 0x8c411b82330876 0x4e407f847907d6 0x114c349868d0cfe 0xf1432b83990d0e))) (q (q (w 0x5c008801b0d2e 0x1a5c1a386970796 0x6c600d8011002e 0x6cc18ac3a30c9d) (w 0x6c434581330d32 0x6c34b83990d0e 0x1ea099c0170022 0x168a03dc35d0a4a)) (q (w 0x14ec234846d0272 0x4434c81ff0cb6 0x34c06b80170036 0x7944bf801e8363) (w 0x4400d81e10cba 0xe4c3444347802e 0x188c0c888a906bb 0x440ff865b068e)))) (q (q (q (w 0x1ec34280170036 0x12fc0d885590d26 0x7fc32d853b08d2 0x18ec06b80d30d32) (w 0x1ee00d80170022 0xcf4275861b057d 0xa5c1c9868901a2 0x11a425f869308da)) (q (w 0x120406980d70a76 0x5c008863b0d26 0x2a0d8c68b0036 0x2e06b80d3002e) (w 0x11ac1718329017d 0x1e1c25f83f705a6 0x4f406b80d311aa 0x94411c801b002e))) (q (q (w 0x14d429e869b0cba 0x4e403d81b10016 0x5c008868b027a 0xe74344400b8036) (w 0x193c3c383ff00f7 0x7fc34c84730002 0x4e600b80110036 0x7440af849f0d25)) (q (w 0x8c412e80090cba 0x13e42a4854d0b4a 0x19fc10a856b0ada 0x195c29a81ff0d32) (w 0x1a2c00880170036 0xd641d783808013 0xf617a803c82bf 0x248c0d8c48d0ced)))))) (q (q (q (q (q (w 0x946346867f0c42 0x1a4c169c4e9067d 0x88412e82511046 0xf4312860d0002) (w 0x11c414b815f0cfe 0x35c34586570a6a 0x7fc34c847301a6 0x1a34008801b002e)) (q (w 0x4f400d80be868f 0x241a3823105c6 0x14d423883250652 0x1a2c06b80d30cae) (w 0x5c0ff86990442 0x2618580110036 0x8c411c82e50cb9 0x3540048139017f))) (q (q (w 0x2c31d868b01a6 0x2600b80110036 0xbec12881a30145 0x100c12f88390292) (w 0x8e44ce8569080a 0x19742a587eb0f8a 0x11c429a853d0d36 0x1a641108009055e)) (q (w 0x35c069868703fe 0x44345868d0cfe 0x26005801b002e 0x44051c38f0c9d) (w 0x19ea09cc0170036 0x15ac104821b038a 0x34406a85050a92 0x4f42d7859a827b)))) (q (q (q (w 0x195c2a0842507ae 0x24345853b0272 0x159400d80170022 0x2432b841f06ba) (w 0x4e600d80170022 0x148c22788730c45 0xcf415f8279091a 0x91c344813d8d26)) (q (w 0x195c20f81390d32 0xf0414b80d701a2 0x18ec00584730d16 0x24008801b002e) (w 0x4400d813c8273 0x11cc06b80d1002e 0x4f614b835d0d32 0xd72123c7ab080d))) (q (q (w 0x4e409e854b125a 0x2c004868b0782 0x6c00b80110c76 0x8e40ed865c8013) (w 0x6c209cc8d50462 0x1a4c344833d1346 0x1a2c25f84730726 0x6c004800b0c76)) (q (w 0x19ca09ec0170022 0x113c32a828d0abe 0x188c0c884ed0952 0x4400d848d0a52) (w 0x11cc06b80d1002e 0x118c25f84d70d26 0x6c409c869a8363 0x7fc00086990c9e))))) (q (q (q (q (w 0x12fc231813d0d0e 0x35400584730012 0x5c008801b01a6 0x216c32740098d16) (w 0x122c15580010017 0x34400b80110036 0x4400d800a8273 0x2fa005c0d1002e)) (q (w 0x5c00880d50036 0x297c00f40bf81a6 0x1ea409181e50302 0x34400b80110036) (w 0x1a2c09c847301a6 0xe942778688827b 0x49c04789770496 0xe0410d819d037e))) (q (q (w 0x60432e801f070a 0x48c0f081e5052e 0x1a4c29a811708da 0x4f405f86570f52) (w 0x11cc155800b06a6 0x35c06980d10272 0x4400d868d0cfe 0x2e004868b002e)) (q (w 0x1a640ff848b0555 0x5c008801b0016 0x193a004c0090d16 0x11cc005c0010742) (w 0x2fe00b80110036 0x2fc06b80d10845 0x794450801e817f 0xd4c000847d0cee)))) (q (q (q (w 0x1a6400480bf0d0a 0x5c008801b03fe 0x34e14684bc817f 0x134c19f833d13c9) (w 0x18842fc86530c16 0x117c1c081690632 0x152c2a6803d13b6 0x15a42b684f509ee)) (q (w 0x414e868d0cfe 0x5c0ff869908f6 0x1962093c0110036 0x109c03d413989c6) (w 0x13d427d856b0702 0x113c13c82bf08b6 0x34411081270952 0x4327852901ae))) (q (q (w 0x5c0ff869908f6 0x4e414e80110036 0x12a42278279057e 0x35c0688529024e) (w 0x43278221053a 0x18ec0ff869908f6 0x6c0998009017e 0x196a03dc0170022)) (q (w 0x5c008801b0146 0x31441f86588147 0x5c00883930d12 0x79431182090036) (w 0x196c06880d5038a 0x5c008867b00f6 0x2fe33d852b0036 0x196a068c4b5089d))))))))) (q (q (q (q (q (q (q (q (w 0x5c00d8011072e 0x35c24a83b081ab 0x78406a88110d32 0xda400484530a82) (w 0x4fa004c1b70146 0x3560ce8085011a 0x19740ce89730145 0x4cc03d80bf0012)) (q (w 0x2600b80110036 0x14dc194832d138d 0xd5c1b74011817a 0xdba00dc085002f) (w 0x1954227407b90ca 0x8f448e40858952 0x1ee1f2807a8147 0x152c11c884f1339))) (q (q (w 0xe4c0628a1c817f 0x2416d82e105ce 0x197411c865681af 0xe22093c53f0a6e) (w 0x1ff431d4133883e 0x4f623981408273 0x6a60d4852713b9 0x14dc13a82730265)) (q (w 0x4e450e41338012 0xb6c06b8393072e 0x4e600482e705c2 0x23bc50e41b187ee) (w 0x6343eb864f0726 0x116c1318313071e 0x13e427a83b5128a 0x11d42608791123a)))) (q (q (q (w 0xb6c06b82670c12 0x4e400482e705c2 0xe2206bc1330cae 0x1992099c27504e6) (w 0x197432f80d70a66 0x6c4099853f0a76 0x2417382e105b6 0x49c0d8838881af)) (q (w 0x2413a827301ae 0x119c0bc84e081af 0x14ac09e412788da 0x124429081408267) (w 0x4e209ec6650273 0x9c416d82770aca 0x124430741798012 0x9c413b81790ca2))) (q (q (w 0x5e60048117036e 0x5e438684830015 0xb6c17080d7124e 0xb9c3ef800905ce) (w 0x5e600482db05c2 0x1c340ff84930281 0x9c413b8529073e 0xb9c3ef80d7124e)) (q (w 0x188c00482db05c2 0x6740ba41b182f2 0x190c23a80730cba 0x9c413b81390e1a) (w 0x5e431187df04e6 0x90432889270c9e 0xb6c17380d70362 0x7a039c00905c2))))) (q (q (q (q (w 0x5020bac07303ce 0x4cc2f3864f0a5a 0x9dc1388073003e 0x1c3406b892703fe) (w 0xb6c17082e702ea 0xb843ef84930012 0x4ce00482e705b6 0x1f7c06b800b124d)) (q (w 0x2416d82e105ce 0x1f7c1388277027a 0x2416d82e105ce 0xe7c332400b8aca) (w 0x2c32881ff0482 0xb9c3ef80d7124e 0x2e00482db05c2 0x14c408a81a9024d))) (q (q (w 0x11e4332865f0272 0x188c00584730906 0x1f7c039801f0266 0x9cc13882e704ee) (w 0x2413a82db05c2 0x24404788a68017 0x7a444d801e80e7 0x35c49381b30ca2)) (q (w 0x2417382db05c2 0xfe42164133862a 0xf4c1ce8a1d067a 0x194424080010c9e) (w 0xb8406b892703fe 0x1c3400482e705b6 0x46a09cc00b0266 0x188c24f818513f2)))) (q (q (q (w 0x197c280848d03e6 0xcfc14e837b04de 0x504227860d01b2 0x12ac1fe86050a52) (w 0x15ac2b3842d0952 0x9c4133860904ee 0x194424080010c9e 0xb8406b892703fe)) (q (w 0x1c3400482e705b6 0x2c19e81390266 0x249c0ff865107be 0xb9c16d82e101ae) (w 0x4e6099870d0012 0x193c09c839d1439 0x35c49384810002 0x2417382db05c2))) (q (q (w 0x4e600581330e1a 0x12a42948a75089d 0x9c413b82270ada 0x194424080010c9e) (w 0xb8406b892703fe 0x1c3400482e705b6 0x4e427c800b0266 0xddc1ce83f48273)) (q (w 0x9c409c801f0a5a 0x1204000864f04ea 0x4cc38681ff0016 0xb6c17080d7124e) (w 0x275200fc00905ce 0x4327801f078e 0x4cc386800b0902 0xb6c17080d7124e)))))) (q (q (q (q (q (w 0x24138827505ce 0x7e24287748017 0x4ce21b84c7116d 0xc6c24f82290ad1) (w 0x25cc04587e28273 0xd4c450877e827b 0xff431041758366 0x3fc23c878882f3)) (q (w 0x1bc19180668353 0x79e10d87f28363 0x5aa0ffc19114bd 0x524132424b81b2) (w 0x1104340415182a2 0x8a4256856c84a3 0x99e11089988453 0x9be290844105d1))) (q (q (w 0x1162208a1b0089 0x1b3a138c22112c5 0x7ac34e426184c2 0x19e4104823104c2) (w 0x16ec40742618da6 0x1dac20c81f50602 0x14bc51682610dae 0x1e841d181f70b4e)) (q (w 0x1b4c33c85850a82 0x5f40e541f5818a 0x12dc1a786d71422 0x169c297867b096a) (w 0x7d436983a303ee 0x221c3f641cb904e 0x72c36a83a70d8e 0x7ac34e86cf0322)))) (q (q (q (w 0x164c21482628397 0x1f603e820283eb 0x13ca0fbc1a30195 0x158a0c5c4850316) (w 0x80e101851d0786 0x1b3a130c2970f39 0xe22139c6c10902 0x65413342758a7e)) (q (w 0x9de306833e84cf 0xaae00083970d89 0xb6e00083930d89 0x1b0416d88530d8d) (w 0x251a155c3e50556 0x31436342db9212 0xb9601582a285c3 0x72c368839706c9))) (q (q (w 0xc0c46942e78aca 0x9fc014837085d3 0xe415340e381c6 0x10b2153c2bf058a) (w 0x202a180c4010662 0x15642cf822d02fa 0x8e4260822a82fb 0xbc18282948457)) (q (w 0x6661868198805f 0x8b61ac835b0e05 0xc1642684f90581 0x3b4224815b0389) (w 0x2c32c430d8a56 0xc561b188328017 0x3c4009829101a1 0x14f408940d18a56))))) (q (q (q (q (w 0x14ac07685b68227 0x1a9c0d986a88647 0x1741a4806a864b 0x1ae110883e80bb) (w 0x1adc39388db0ead 0x195422343298eee 0x1ddc44d8744865b 0x7c39243478e6a)) (q (w 0xcb200fc7830d6a 0x6cc3a3432d8a52 0x264c137434f8e6e 0x12242208655065a) (w 0xc641d7880086b7 0x16442c7816309ca 0xbec2b288f304ba 0x86c3f5854b129e))) (q (q (w 0x58417987d682c7 0x854132825f0ada 0x25043eb4147828e 0x13e43f7435d8aa2) (w 0x90c17d87fe86e3 0xebc2a587eb0ad2 0x1e1c18c854b0ad6 0x1224022424391aa)) (q (w 0xdee2948966808b 0x16fc417827d053d 0x133445585fb007a 0x9740a48568853f) (w 0x115c09543b1843e 0x100c14f837d0346 0x126c3c385d903aa 0x129414e81c706e6)))) (q (q (q (w 0x1e041ac829e8257 0x4ac11e858b0bd2 0xdcc24d829d094a 0xbcc348412b838e) (w 0x22da0eac03d105e 0x204a11ec78702da 0x105c2d8429f87da 0x1162298044876b)) (q (w 0x42143c523050d 0x126416840118842 0xf0623b842e85a3 0x88a1e1c0090be9) (w 0x11f4459422388ee 0xf2e4ca86f2878b 0x9a20d0c08d0341 0x139c169426991ea))) (q (q (w 0xfae24284ae85a7 0x51a06ac00701a9 0x45c0bf414791ea 0x1c9c23d876082ff) (w 0x1adc241877687eb 0xdac25189ae880f 0xb921b5c21b04f2 0xb961b6836f11ea)) (q (w 0x1d9c53689431251 0xb2e1a982cb079e 0xb920abc00902ad 0x241d542e59576) (w 0x1c9c2408776879f 0x9cc40d85c68847 0x8042a0801f1022 0x6cc1a9842307ca))))))) (q (q (q (q (q (q (w 0x2a00fc001074a 0x28dc28044238026 0x152c09c442d91c2 0xebc2b5413985ae) (w 0xcdc54e442f8a9a 0x122c145844c8887 0x7cc0f881d28517 0x110424587bc83e3)) (q (w 0xc439741f38a76 0xc4c39944458366 0x2a405587ea88a3 0xc4418788b68153) (w 0x1adc01886a68623 0x5940b6846088af 0x1ce400f874888b7 0x1b4a230c39d0726))) (q (q (w 0x11960f4846392fe 0x11e4115c0ff0455 0x100c202825288cf 0x11c607f858288d7) (w 0x101c50481e508c5 0x1194231c77b0002 0x118e23181e30dda 0x45416c800d0bd5)) (q (w 0x452093c441024e 0x32c3f742af855e 0x157c20d859e88cb 0x7a4230877a88ef) (w 0x5e223cc75708c3 0x10d421983af07ba 0xcc406f87d682f3 0x98c10681790306)))) (q (q (q (w 0x26240bd893b1282 0x1c3c3b68491818a 0x11e41c7874913c2 0x79435b83a10e4e) (w 0x12fc2d785a08927 0x1dec2038777142a 0x8e43bf8231084a 0x126c0c887768937)) (q (w 0x1db424886b70e4e 0xe3c3a489e10e1e 0x1adc1d0872708f2 0x1f5a248c3a303ca) (w 0x5ec2188331079a 0xbb4062893b02f2 0x1dfc210841b01f2 0x124c11c82370466))) (q (q (w 0x79435b849107ee 0x11e4387876d13c2 0xe3c3a483a10e4e 0xd541ab825282f3) (w 0x1d221abc37506de 0x5e439c8463072e 0x1aec0bd835c88f3 0x1c244a980c50802)) (q (w 0x1c3c3b683930eae 0x79435b84630e92 0x1c9c11c81790e72 0x1ce21aec77f08f2) (w 0xd744f0447987b2 0xaf4065811c86bb 0x237407180830112 0x18842f083550766))))) (q (q (q (q (w 0x83419881830bee 0x110c131817b1276 0xf640628989086a 0x6dc387876d12a6) (w 0x79420389e10d6e 0xafa071c1790e72 0xcdc13d80f904c2 0x3e6231874905da)) (q (w 0x101c15983190651 0xcf43bb411d83ca 0x47444683c9104a 0x1c3c3b6801101f2) (w 0xd7423187490b0a 0x5e439c81e5080e 0x38e3ab80e30462 0x38c0bc89530e71))) (q (q (w 0xe5c39340e38eae 0x1ce4231874901c6 0x1dea071c46102f2 0x25aa071c0e303d2) (w 0xfe41298073034a 0x1b643c08a7b07fa 0xf5c35e86cb0d92 0xe9c36383530396)) (q (w 0xbbc4b040738d82 0x476062881481f3 0xf8a0bcc4fd11cd 0x1b04364807301fe) (w 0xe8c36183990d8a 0x1b1c360819101f2 0x1f043f686cf074e 0xcc421940738a82)))) (q (q (q (w 0xb5c2588a6c81f3 0xea403941cb8c96 0x94e291886a80e7 0x1712130c92b0da5) (w 0xcb2177c0c3108a 0x15642d743298972 0x8840a384348663 0xd94130414787be)) (q (w 0x63e213818e84c3 0x16f20e5c31b0395 0xac1414355846e 0x1b4a1e4c3b306bb) (w 0x12b40c542ab8556 0x1b441bc82608317 0x98636383fd00e6 0x31449583f9028d))) (q (q (w 0xde41b286d30d7a 0x98436380730da2 0xd96062814684c3 0x1cc368839704e5) (w 0xaaa139c2610d8a 0x10d419e86c105ce 0x1b1c1ec86cf04e6 0x984362838f0d86)) (q (w 0x98617080730da2 0xe4c361801f0d89 0x98403986d1073a 0x98611080be80e7) (w 0xbfc1a6831f00c1 0x18602c806d00ce 0x2152032c40d00c9 0x104c493406785ea)))))) (q (q (q (q (q (w 0x774039406d881a 0x7de0d281f684e7 0xaae3a484630e71 0x40c0b7c83902dd) (w 0x40e11f8167099a 0xb8601881b30e69 0x10d2173c2f70c91 0x89c53c42f7861e)) (q (w 0xc7e408872a85ff 0xf8e3a5801f0e75 0x101e39f801f0e5d 0x89453c814f0385) (w 0x1036222873e844b 0x1b821a2c3450e79 0x34c2244413874e 0x1224220852104de))) (q (q (w 0x204436e40d381e6 0x27e194809e884f 0x203218ac1b50629 0x7ea194c4e10262) (w 0x27a222c3a30732 0x118633e88450abe 0x4d404f81b50a89 0xabc00a800d01a6)) (q (w 0x1484298839f08c2 0x136434781eb088a 0x109c24484411162 0x27e22286ed00e6) (w 0x1cc04f838d084d 0xbe204fc4450dda 0x27c37784890882 0x27e20984450dda)))) (q (q (q (w 0x7a404f83990dbd 0x34e1b58866813f 0x1cb204fc1e3013d 0x4c42d142f99022) (w 0xe7e27c894e86d7 0x1e2a209c3a70ead 0x11bc3eb4427925e 0x1cc0ba874a888b)) (q (w 0xdac25e417583d2 0x9bc2248303024e 0x14c410d81bd01b2 0x45c0ce8369038e) (w 0x11042908565013e 0xc52093c0450912 0x12d431f88eb001e 0x4c409d84db101a))) (q (q (w 0xb6444c400f8882 0x11042d184e1022a 0x14c42448045001e 0x5d41b4809f038e) (w 0x45c093877f0a3e 0x7ac35c400f836e 0x7a4039400f801e 0x51a007c00f008b)) (q (w 0xe540074115885e 0xe8c39d400f82ea 0x12ac2b6400f801e 0x1ca0a3c3db024f) (w 0x34c3fb417583ca 0x352069c3d70436 0x20c40e080d58076 0x7960ce8239133e))))) (q (q (q (q (w 0x6740e980d503a1 0x74c0fb81d681ab 0x104a0fbc1c706e6 0x1cf439681b31136) (w 0xe9c1cc83a3008a 0x10c02088a48607 0x10e0ce81368083 0x6400e80d70481)) (q (w 0x35e1f783ed0026 0xa5209bc33d0239 0x1ca18ac26f0746 0x36404f80ed03ce) (w 0x3ce0f480f286d7 0xc560f5831506d6 0x102079c1eb01e5 0x25a42b185990b2e))) (q (q (w 0x3b40da832d06ce 0x71c07981350972 0x25842448441013e 0x10616e82d9002a) (w 0xc54020889304dd 0x27c0e385310ee6 0x1104290856503d6 0x1061d489610912)) (q (w 0x10400683a90ee5 0x14c4220848912c2 0x1060f5809f038e 0x71c29887731299) (w 0x21e432240f3813e 0x6740e383730086 0x1061cc8040826b 0x7a431f82e90c1d)))) (q (q (q (w 0xaac00685590b4e 0x12241d483a301e6 0x1040f585210882 0x71c38940f38732) (w 0x1caa137c961013e 0x3cc0078239142e 0x27c1818961097e 0xb640f4835a85b3)) (q (w 0xe64157800d0032 0x7ac04f81c70a62 0xb66244844104de 0x12d429081e90651) (w 0x1040f582ab0482 0x1224220826f01e6 0xe6416c836912c2 0x6d44b4426f8752))) (q (q (w 0x18fc270835f0276 0xb8c04f81c70ab6 0x6d6244844105ba 0x7a40da8a170e91) (w 0x3cc00782390082 0x541818961097e 0x12241d482af001a 0x7ac13782e30882)) (q (w 0xe64298809f038e 0x3e2d3817c801b 0x1ada009c01305d5 0x6421140158442) (w 0x64009401d803a 0x15f41dd801c8027 0x15642d3851f060e 0x1fac05581be8033)))))))) (q (q (q (q (q (q (w 0x106110819d04e2 0x13b427982f10ee1 0x3ce1198354813f 0xd4c0f488a100e5) (w 0x5f621281b30826 0x289a0dac8fb09e1 0x217427b8081137e 0x67411389bb0ad6)) (q (w 0xd4c17241e987be 0x9c61ef86b684df 0x1f82157c4211059 0x8fc09c42d98842) (w 0x23540518aab080a 0xb762a589ff116e 0x1a92172c42f0811 0xff407c42e98752))) (q (q (w 0xc0e10d87f685d7 0x6220d6c1ad00e5 0x97c132816111ee 0x13dc3c082e882c3) (w 0x1aa400686ad0ad6 0x1adc1cc8271002a 0x3842f086048313 0x15544d780870956)) (q (w 0x1a8448a81890fee 0x5435986a90d5e 0x1adc1cc8271018a 0xfe41fe82448313) (w 0x77434f81270862 0x1cc35486af0d42 0x31400a86b30312 0x49e35b839904e2)))) (q (q (q (w 0x6d20c4c24d08ed 0xc439841b58992 0x11643fd41dd8eda 0x15da138ca170f1a) (w 0x544132894f028a 0xce416242e9842e 0x1dc1c2406780ce 0x16e422d822d085a)) (q (w 0xfac55582bb057a 0x4b426482a5036a 0x12418e854b090e 0x1b32096c0070096) (w 0x127c22a81390672 0x1c18e8487025a 0x16fc03b80ce825b 0xaec0c585fb0bee))) (q (q (w 0xe044ac823d0706 0x4b416a83590806 0x1c02580490a96 0x33e0ef807280ef) (w 0x1ca096c1c500e5 0x149c039418b8a56 0x7162968072836b 0x1ca0efc1b7045d)) (q (w 0x3a403941ab8356 0x3b6076807281d3 0x7b2078c0f100e5 0x6ec03941ed836e) (w 0x8b648880728377 0x1ca117c1b71459 0x2e4039423d8b8e 0x7f60db81fc8173))))) (q (q (q (q (w 0x1ca08cc1b70231 0x34403941b78646 0xaee186807281a3 0x1cba039c0e300e5) (w 0xa2a071c737001a 0xc64123428b8882 0x91e2a5858f0f0e 0xe2a16ac8110555)) (q (w 0x78c3a3430d94c2 0x169419885a0862b 0xdcc0f443238a6a 0x6cc39f41e9838e) (w 0x6ac28e432981c6 0x10e42df432d8ac2 0x29ac04940cb8196 0x5ec5574093895a))) (q (q (w 0xcc606286211312 0x1c5c14e817903a1 0x1cea0bcc0ff08fa 0xae611882390572) (w 0x25a1aac1b308c5 0x20fc35440978a3e 0xd6e06281eb0e8a 0x26ba1b3c3a70e8d)) (q (w 0x3cc2ef436b87ae 0xe560f587468717 0xd9c39e88a90fb9 0xe5435487450322) (w 0x12fc43688748747 0x1aa4006873f0746 0x1f4c18a86df072a 0x20c43a3874b0b4e)))) (q (q (q (w 0x1cfc18a86df01fe 0xe543548747001a 0xd9c1ad873c862b 0x1d1c18a87490436) (w 0x202218ac747008a 0x7621adc16902da 0x7662b589bb0a9e 0x3bc227815d0065)) (q (w 0x10c41fe811481df 0x5635486ab002a 0x4a08ac3cd123d 0x1442009c36106be) (w 0x22741c0415d8a16 0xd7e1fe84c30542 0x31435080150d6d 0x86405c40158d56))) (q (q (w 0x19dc36b823104be 0x2e601886b5018a 0x13c12f82190f81 0x2e601880c50172) (w 0x4ec18381df019d 0x1b5c21d82af0262 0x15940d984570d6a 0x52067c6a9049a)) (q (w 0x5621286b707be 0x115c35a800d019d 0x33e35485650366 0x1aac01883790029) (w 0xe3c3544307873a 0xc3c4954307860e 0x15ac2a6843506ca 0xc1c1c686b486cb)))))) (q (q (q (q (q (w 0xc1c1cd86b486cf 0x49c06780b8872b 0xd9c35483070d6a 0x1ad205cc3950d56) (w 0x1ab2067c30703c6 0x21fc35c800d12b6 0x13c1ca86ab06ce 0x1ad405c804f819e)) (q (w 0x3a05cc6b3060e 0xfc4157400f8a5e 0x13c35a40cf8172 0x12d4157404f860e) (w 0x1ad402780cf0f32 0x13e35980b9060e 0x1eb205cc5d9059d 0xc1c35a804f024e))) (q (q (w 0x6f40a784ec809f 0x2392067c217031a 0xf94414418d8416 0xc1e1c986aa855f) (w 0x1a9c00f817d0d69 0x8ec490417d809e 0xe56408827286cf 0x1aaa1cdc1450fe5)) (q (w 0x1aa4192801f002a 0xe8e19e8618802b 0xcf402788690d4d 0x3141cb86a50d66) (w 0x2a6421b4307860e 0xc1c00a43bb861e 0x1aa200ac04f0d4e 0x1ad409386ab02fa)))) (q (q (q (w 0x13c1838325002a 0x13e44d8354802b 0x1e5a093c4cd11a9 0x262201dc8090076) (w 0x9bc1aa417d955e 0x35e1f480d684df 0x17ea183c4870871 0x32e0e383730196)) (q (w 0xc962f7829f0f8d 0xf3611b82330195 0x4b21edc19105c1 0x9740e982090336) (w 0x1fc406c840d0572 0x6cc01883db0242 0x25ac15c840c87d3 0x6cc018819d0f2e))) (q (q (w 0xfa6243852307d2 0xee416283390fad 0x16fc39d802d063a 0x28410e820d064a) (w 0x1cd410488d1015a 0x103407b81cf04ba 0xdcc09087f1023e 0x7740188523038e)) (q (w 0x23c0d984870aca 0x2861ed83e90122 0x16a420b829d0e41 0x8e415c83e3081a) (w 0x4860d984870062 0x234410e80f70211 0xc942df81190bc6 0x824206804b0092))))) (q (q (q (w 0x98c12e81790142 0x121c1ed81210bb2 0xacc21281c706e6 0x15940ee80310a46) (w 0x4640ba40a18366 0x97410483250213 0xc429184250572 0x12dc1e141218366)) (q (w 0xf8c2d484170f86 0x82439a88b502f3 0x103414e852304ba 0x6cc05080150242) (w 0x16a44c642b98062 0x8e40c983e3097e 0xa7415c81938462 0x540188121081a))) (q (w 0x120417042b98142 0x17bc14f8924858b 0x196291855900ca 0xbc103805d0481) (w 0x464074823d103e 0x1cd40ca866900ca 0xc42128441091a 0x17c1810366)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(2,17614218290707897049534109230584750124),(3,67),(4,163),(5,9798992004),(6,2040039),(7,77078356174464369454448802),(8,140202162643134),(9,117112150016204),(10,1376296),(11,50583239294995),(12,9408979025201760682172),(13,50583239565331),(14,14631420108),(15,123703179010133),(19,257522661221307970811783872528),(23,42540427886743339928845370868034625585),(24,139102516093015),(29,34088551882759),(30,468425493705203782),(31,572019279110004777),(32,69827377422389),(33,279256165937225769),(34,2039860),(35,3837251556495415607301),(39,5839167541),(40,9371981927318366920809),(43,9445881505704490549431),(47,74357461319992925010387087),(48,1008916279506116743),(49,69823015288879),(51,37783433377475084505653256),(53,68727060373536),(54,9408852910117939150934),(56,58830852202569),(57,16912449588),(58,16912310364),(59,2576175541247758888266520236204041),(61,68725181480980),(62,74357940935338842264133787),(66,73752813906715526955303021),(73,2535581007852476854415173825634308),(75,1148557009912299708),(79,18777536198221792527885992874081648684),(80,626465669851507188926289207337),(81,69826370822199),(82,109958344278113),(83,876598),(84,69827377242133),(87,6241632277),(88,69827176136751),(90,414377898989232148),(91,62128917020713),(92,1764733062343445058122414819704838),(95,572025879736582199),(97,102266259734690),(100,1315075283132653589),(101,144297005019182631150448742424893144055812),(102,1148545463831945391),(103,4169459613795531243565),(104,9335070434673411792948),(105,1044903839536947253),(106,3173222820734921252885),(107,1139534415615606897),(109,51130847756321),(111,53332421566496),(112,1315075283132653572),(113,116556286443604),(118,11611185204),(119,1099002567047094405),(120,11074052148),(121,1751958533391704108),(124,436900846203641888),(125,17613609736706072651362042559250710532),(128,15089860038491833032708),(129,572013781216280623),(131,10847144907794660253702),(132,9372085527155112149079),(136,900819989153259574),(137,1040435979809603719),(138,262472608211071987804788867116),(140,9372085527150213128245),(142,8389402704),(144,626467483646281171966412382256),(146,51130982113313),(147,572025879065509935),(148,572008284127944752),(149,2576175538225112369901912153579564),(150,1098981675118133300),(151,38085074311363111413989420),(153,4686036006805034360880),(154,2150150837689829395888759013261316),(155,68727060832329),(156,21104030014092484674631916113218715694),(158,5704810549),(159,212945636320753039272520499204),(160,9298258019017209512132),(163,563012082338471996),(166,4685981960860726591535),(168,7315234848),(170,62126568153129),(171,140200551833772),(174,1148548762098712766),(175,51133398310982),(176,2150158270771006118242927549612052),(177,4686036000755170132021),(179,30239925592079),(181,30240126828564),(183,38387453335714109019439118),(184,309517049787010576661472133124),(185,8121049129),(186,1384500),(187,572010484829118496),(188,626471412655397631529019490425),(189,3020234784),(190,14905541226990620082220),(191,74962403336178916489764881),(196,1153061708849963191),(197,2007092),(198,3959857172),(199,144297005506052080687230254271076388880450),(201,344403144202331754115818424284248013266999),(204,468430991934496847),(208,382851053202612229),(211,1819512527802261548),(212,508963386433019940),(213,12550823988),(214,12013690932),(215,954873080286355540),(216,113811265822860),(217,16979255381),(218,16980549684),(219,1017926228882333748),(220,53332488560657),(221,1139514621251829812),(226,16443416628),(228,123151745204276),(229,20771459326483900381411281915747876908),(230,391858252457369607),(234,4686036001855420047430),(236,20771337597356400662571190830609244164),(238,558512881428783188),(239,103916332482613),(242,4685860351023115575332),(243,68723168157732),(244,4612122915423690072104),(246,136351657033781),(248,33539064520726),(249,127008023060646),(250,4685968444013792444464),(251,32038821863774984626946052),(252,14647106643980540108804),(253,1139528367697477686),(254,105016045436981),(255,563012079989465129),(256,126457259958377),(257,628949711360505988119847649435),(258,414377899861377029),(264,3837314620635906121735),(266,8389361723),(273,4685981958110806876222),(274,572025875709927444),(276,68727060791341),(277,4685981958661636284457),(278,134698496589876),(279,12685008949),(289,314474553042897657137050665020),(290,279806488733480985624857468960),(291,2576175536713659888931101622157374),(292,572019281593229374),(293,90713400713236),(296,1044962120432017574),(297,1139548159443697837),(301,20937491106743614927114551351960944662),(304,69827377897527),(307,8389533713),(308,1783494178089844768),(309,29138601803795),(310,76473708774693921722433724),(311,36875632104527553310081096),(312,38387195238944507204976679),(313,1499188),(314,999917328870719671),(315,119989724897865631441428550),(320,887277852243435580),(321,1459208065542299652),(322,1459212463857246212),(323,1139538264241840329),(324,2150158270771006118244576951386156),(325,1099005316161634437),(330,954875284611965060),(337,32039854985043498058162180),(338,572024230469156911),(339,807168341448901064183173947460),(340,9408884439714182586569),(341,138552828133500),(342,1992487063386608156676),(343,8389607509),(344,1035941177416278150),(347,1148555359369806007),(348,5132006767423546968253052641271856),(349,1044959370310688820),(352,562979093835259945),(354,1139477233225359433),(356,1576329145255452749),(357,4612190471619271630920),(358,17614360195764021198591594200123359236),(359,163426825749722230154764369926),(360,4575283464424686731308),(361,802219301633099083632540696625),(362,1135024768069312565),(363,15053020595190753755202),(364,140201625632913),(365,3837386691972967055367),(366,2576175538829796654158256926113847),(367,4685981958111478079561),(368,139096342003799),(370,105785658358789363949223996),(371,4132561604457372418052),(372,68723033874464),(373,436896997912944672),(375,5172618633494152180603390147264674),(379,436901396831920160),(380,1008922873152929845),(383,69827377856565),(384,572010485164662857),(385,68725651185684),(386,563012079385419817),(387,4464440855001540378631),(390,2211045118801780238390740793073710),(392,69827377635407),(394,14362280022),(395,38387453479846891496267846),(397,1842030525603495980),(398,572019280922140745),(399,963886876879142965),(400,14905478176593018208288),(401,77078171657476889766510782),(403,9371900821291441750069),(404,9335088446873300566118),(406,77078097897519442973646900),(407,37783470270965980770877486),(408,2576128492271862535370161540005929),(413,572013783632502857),(415,97926828689898649003040838),(417,109957673000977),(418,1139533865389334624),(419,1135024768069533749),(423,1139547059529613432),(426,8322211925),(427,32039928803546089866297350),(429,61026586763311),(430,1459208065542299669),(431,4169432591650964299855),(434,4612122918173207396384),(435,69826572435503),(437,563009333559468085),(440,69827243204646),(441,1491011),(445,9224480049370997866674),(453,32038858757263131979063300),(458,12281946197),(461,270246217769164845),(463,68726724927539),(465,4464621033075992436809),(469,140200551743650),(472,68727664525357),(473,52232909922324),(474,140202699489376),(477,4169459613798350053421),(479,1823994136525709318),(480,4685981958111545188425),(481,140754602934444),(482,4464607518426269147177),(484,97926496680033268401766469),(485,14647138180724011745284),(486,17614380495507203436382029689793953796),(487,17114325164),(496,2535563671855448907461402672087084),(497,9371959417022582866041),(505,1819512527668027438),(506,9298194951023394496617),(509,119688342092277903713206338),(515,8486515701484524347494),(518,1139537163924217958),(521,138555176222816),(522,123708951216273),(531,2576145826152753955805151369797664),(534,302088200514816231442559287346),(535,68725852823612),(539,508963938873499696),(541,9408979025202230313134),(543,7516635188),(545,436895898267099168),(546,20771337592412197324946041076980236332),(549,62126098341920),(552,69827377619015),(557,468430990793498671),(562,21103644531929143198834536181731049476),(563,572019281995685929),(565,2576128491667288976621953020477446),(568,3837386676579804192790),(571,1153061708849963198),(572,1135023662652203101),(587,6510256181),(590,53332622778385),(591,309519165997544756919495245870),(594,468430991934283783),(606,138554371571884),(616,18777455063624665444250617059949461508),(641,140204712927415),(643,124809335447748),(673,468412297619251205),(675,4161142805),(682,563000534983155748),(683,70126220505421030774784055),(708,1008872844031688745),(730,1769950938648330244),(732,1787965337157812228),(734,1751958533056086060),(735,1823994134176776196),(736,3318039),(737,1842008532686258180),(742,3318029),(746,139104663568468),(747,123151745204264),(748,47832917008403),(749,508966138500735024),(752,3252517),(756,51682885427219),(758,727939572995847766944275300358),(759,1148557008704381135),(760,3350823),(763,1783483730447679532),(765,1819512527466643500),(766,572025877991907383),(768,68726724927508),(769,468400752277233669),(770,119687567288493311217205314),(774,3252549),(776,3318085),(782,9408965512754081022142),(784,14942340130748496445506),(786,14610298737421724516418),(787,69825498415159),(790,2271892347914856037619194541916176),(795,572025878663045173),(796,3318111),(798,33853944816841031409844268),(800,572019281995980887),(810,119861063303365),(816,1008886589873487968),(817,2150098844208105591415721020260358),(818,1117012568181407864),(861,69822142816288),(863,5704802357),(870,508966138500743209),(875,1148557009912316094),(891,136904633532470),(895,4169432588350818648072),(896,9445881522749001416894),(898,1076422440597127216),(900,69825498669118),(902,1116972980930379896),(906,42041906573270440252408935167459459104),(949,9445881522749001294014),(960,463922444504809545),(962,1035927977974374454),(963,69827377741886),(964,508963935249285156),(970,51682885394454),(972,1148557009912430812),(975,119859049816219),(977,8053751880),(978,136352931709012),(979,8053850184),(985,2576145826151610100033948357918726),(987,123151745450056),(988,6443139144),(989,6443155528),(993,9445881522748867313852),(994,69827176415287),(997,3173137230899041058820),(1003,262470492037476332793191841836),(1005,13489864790),(1008,122059683774609),(1010,572008835561537558),(1011,69827377766453),(1012,572019278774345760),(1013,69827377725500),(1015,69822679760934),(1016,4464575966839121977352),(1017,32989040255012),(1018,68723033915428),(1019,563000534983155732),(1022,508960090515644448),(1025,16711024694),(1026,6510051376),(1027,3557163040),(1028,34088551882790),(1031,77380661434359820144066734),(1032,8389304373),(1034,68725986951200),(1036,1099005867595432045),(1040,76473634987712128386293907),(1045,53332622876704),(1048,69822679785510),(1050,50583239802933),(1051,572013781216305193),(1053,4685981960860659482665),(1054,136902620020790),(1055,62126433837088),(1056,508960090381426720),(1057,68723033899040),(1061,30240126844950),(1062,68727664943149),(1064,73753035303646265017598037),(1065,62128917282889),(1067,277331515939624790701357154348),(1068,20605326119331164377463208779991842857),(1070,32989040254996),(1071,68723168157716),(1072,4169432588350818664516),(1073,4058752127206357917734),(1074,68725651431484),(1075,563000536661000252),(1078,860244157368016937),(1080,1148553160883396798),(1085,1044959372659425413),(1086,37783433377475084505653318),(1090,6510067760),(1091,69825498374192),(1092,572019281593032745),(1093,53332153114644),(1094,311992929939422362203222278210),(1095,62126433763345),(1096,136904230830134),(1099,69827377668149),(1108,4169459609948582707241),(1109,314470321470415540720478142508),(1110,37480722203628425615786028),(1116,9335169515514951745656),(1117,68723436593188),(1118,1035944471051493460),(1119,572025879736934494),(1120,572025879736934462),(1124,4058752127208035786790),(1125,62128917299273),(1126,17614035657403322253988199937570127876),(1128,222108462850094),(1130,69827377872958),(1131,109959283810345),(1134,53332421550148),(1135,69825498669088),(1138,32989308690452),(1140,1144051209582936117),(1143,508960089911697440),(1146,8389484636),(1148,9408965508355497582782),(1151,16912310325),(1152,69825095983126),(1154,69827176546359),(1155,62128916963369),(1157,1837535725022232626),(1159,8523595835),(1162,68727060406304),(1163,1004420926618452022),(1164,1148522370866495654),(1165,631425591586668718407550746814),(1174,8389607521),(1175,122408425186410819356295234),(1177,1004420928631717972),(1178,38387232159454252388393015),(1181,1819512527265275936),(1184,53331481927712),(1186,56628540227631),(1189,42374132388109497791028127430919815206),(1191,68727664902197),(1193,6510329941),(1198,29140078370836),(1202,563003285842878496),(1205,463901001544704022),(1209,5704687666),(1215,5704704053),(1216,88255421988844984502124548),(1217,3557179412),(1220,6510067772),(1221,8389402686),(1222,1153061708313141438),(1227,572025878663061559),(1230,69823015346224),(1231,69822679785494),(1232,508967238012313617),(1233,508967238012370985),(1235,121502545084448),(1236,12684083232),(1239,68726725247029),(1244,14295171158),(1245,563000534513369133),(1246,16040902799),(1254,2555860942180513008015369606545454),(1260,33539064520742),(1261,4058752127208774099017),(1263,54432000286740),(1266,311992929976338370547801489474),(1271,563017029335531597),(1273,508966138500743185),(1276,508963937866604583),(1278,10256777048639016419346),(1281,2576128491667288936085707345477676),(1283,252559716987521837668862312452),(1290,4169459613798484222000),(1300,4686022496006420889679),(1301,423386199232208969),(1304,68725181481013),(1309,243207025671061508),(1311,3837386668332997222408),(1316,9445881521099197178046),(1317,14905446623357811671084),(1320,8389115952),(1321,572008833883758630),(1327,68723637919792),(1328,1842030525804879918),(1329,4685936917166730846270),(1330,68725584339012),(1331,4685941425713019543593),(1332,97318457409577),(1333,1319612968828518444),(1334,68726725238869),(1340,69827377856572),(1343,4058752127208505663561),(1345,62126568210473),(1347,3837359658831538552840),(1348,8523726907),(1352,1639378441399312428),(1355,68727060545581),(1357,508967238012370989),(1361,62128917159968),(1362,262474118076930293647676858374),(1364,12818284576),(1365,4612235519711716900941),(1367,1819524075560099884),(1371,8052374130474456311964522525278231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71c1b9819d059d 0xbc20684a502ea 0x95c2ec82590566 0x28400a82c50572) (w 0x88c084840c80bb 0x1742d487350e76 0xc421282b904ae 0x6cc0508015058a)) (q (w 0xbc2d4810880bb 0x64a017c4250242 0x88c0bc40658062 0x19412f82090e6a) (w 0x174017840d053a 0xc40508015058a 0xbe0d985230566 0x1564407822f0af9))) (q (q (w 0x2a2411d8a0280bb 0x130446088bf1556 0x9da032c54b109a 0xc5a050c6250c5a) (w 0x3a618884cb080a 0x11e2084c23902c5 0xf6436e412187be 0x1cec0d9874a82f3)) (q (w 0x81e069873a8327 0x1b8436e801f0dbd 0x4ec0ef80188447 0x10ec3b586d70262) (w 0x662d3852f001a 0x27ca098c5410629 0x16a42bc41df8682 0x9cc36f422f8ab2)))) (q (q (q (w 0x72e4f781ca847b 0x16fc10a82290bf5 0x223421842418106 0x120c00042578886) (w 0xf4c1f389e484b3 0x13d427d856b0702 0xa741e2845f0986 0x11d4000427781fe)) (q (w 0x1df40288000853f 0xae61d0872680a3 0x19ac338801f0cd1 0x1b7c01881fa858b) (w 0x106420e801c83f7 0x7761aa81dc859f 0xca2036c41100d9 0x14e40c44311881a))) (q (q (w 0x3e28f800e8313 0x246a18bc4990c79 0xb2c1aa4325801a 0xca624c88568597) (w 0xc8a19cc5fd06a9 0x12640494323801a 0x2c62a580b08127 0x2332074c2a101d1)) (q (w 0x12ac16942a181ba 0x4ae23d812a85a7 0x521a0c0070f95 0x225c1aa41eb83d6) (w 0x65e0cb80148703 0x52072c0e50029 0x123c00a43b9891a 0x7860f08014878b))))) (q (q (q (q (w 0x52085c10b0029 0x43400a410f821e 0x39e0738014821b 0x52075c0eb0029) (w 0x48c00a417582ea 0x48e08b8494802b 0x4b208bc11703d9 0xe7c3fa41ed81b2)) (q (w 0xf6e294844e873f 0xf9e1bc802f0689 0xfa602a819700dd 0xfae04d840f0175) (w 0xc8a0e2c1c50259 0x382127c24f09b2 0x16f404a85dd0006 0xfcc10582170b82))) (q (q (w 0x74c08281bf0382 0xe0ce81d101aa 0x1fac04ac3d3093d 0x141c1ed41c185fe) (w 0x70611381c083a3 0xf0a105c0310e2d 0x22443aa43db883e 0x21c040813487db)) (q (w 0xe3c39e885d0582 0xfb40ce82190e9e 0x1d344368018826b 0x8c419243ed801a) (w 0x156420f82b687df 0x1b840e488110eae 0x1104075887a8393 0xbc44f242b78772)))) (q (q (q (w 0x4d41f6875687e3 0x4d60f58541008a 0x3fc42f82c10599 0x6840e68355033a) (w 0x343a6874f0dfa 0x4d4396804506a6 0x22440f583a90e36 0x3441b874c826b)) (q (w 0x4d43ac80451122 0x210c139413583d6 0x30437e83290292 0xcec1108a790142) (w 0x1edc14e81d501d2 0x43a786fd00ca 0x4d43aa83450eae 0x4ac3db406586f2))) (q (q (w 0x1b8411c89050762 0x1d5c000854b00ca 0x4d43aa8379068a 0x3a41f2826e80cb) (w 0x1d5c23a854b0596 0xe843968379068a 0x1d54032847b0e36 0x1e243a94065826a)) (q (w 0x1c6c227848701b2 0x11041d085290526 0x152c4a784a905f2 0x8c429e81db01ea) (w 0x78437e827302c6 0x1d541bc83450eae 0x286032874d026a 0xde41a283950ead)))))) (q (q (q (q (q (w 0x1fa060c1350eaa 0x1cb429483610406 0x1104050800b0182 0x8c4089853d0b0a) (w 0x1d3437e827302c6 0xde41a2875700ca 0x70203fc1350eaa 0xc5c0c884830266)) (q (w 0xbec03f819b0582 0x253c11a856b0162 0x784139821b02c6 0xd143ab854b0dfa) (w 0x1941bc81350eaa 0x8e405f824280ff 0x1943a786fd0442 0xd143ab807f0dc2))) (q (q (w 0x19609a875506f2 0x88412e818302e9 0x1d5c13986e1046e 0xde409a8755068a) (w 0x28601d80b880ff 0x10e11b819d0086 0x26f205cc589023d 0x157c43880bd064a)) (q (w 0x11341468655076a 0x11743a640bf8a52 0xb6405f843d0882 0xe8438d804d0cda) (w 0xd142c480010e5a 0x1d6409a875506f2 0x36c2aa40bf80ca 0x2e442180bf01b2)))) (q (q (q (w 0x1d5c10d825d0462 0x4d43aa8379068a 0x13b40c48084817f 0x1d3422087530b5e) (w 0x13433682d91192 0x3641d085290e36 0x11cc000811b0e5a 0x5940b680b9017e)) (q (w 0x7840c1825d0462 0x86c02186e10a72 0xd143ab86fd00fe 0x1d6409a875506f2) (w 0xac0b5407f80ca 0x84c472402d805a 0xe141898382810b 0x84405586628173))) (q (q (w 0x1bf418d8613050a 0x20fc182807f0e9e 0x120c12c87b70436 0xd143ab87530956) (w 0x2fe1bc81350eaa 0x62416c865503a1 0x12a405f82330dc2 0x8c42d780650eb2)) (q (w 0x14a40bf866d03fe 0x1d5c12c87b70e5a 0x1d4c2418379068a 0x37406c81350eaa) (w 0x2ac30040c1878e 0x86c3a9883f0182 0x4d43aa83450eae 0x10dc51540c186f2))))) (q (q (q (q (w 0x21944d7856b065e 0x180c05f40db8436 0x3041cf88bb0386 0x96424187b701b6) (w 0x1d4c03f86fd0322 0xde41a287570436 0x297a05fc1350eaa 0x12b445d81e7025e)) (q (w 0xee412840c1873e 0x276c14b874d021a 0x1cb41d0871b05a6 0x1d541a287570002) (w 0x1d4c2728379026a 0xc6c30980c109ce 0x22ec37084fd095a 0x1d3c0f387f5073e))) (q (q (w 0x1d5c3a9807f00ca 0x4d43aa8379068a 0x177407980a08183 0x67442f802901c2) (w 0x1d3c37e81450bae 0xde41a287570436 0x2fc06081350eaa 0xa405581d88143)) (q (w 0x1fc3a7819d10be 0x210c05f80c10436 0x1d541a287570142 0x2fc2eb8379026a) (w 0xf32050c17500ff 0x17a433084ad0042 0x12fc1fb836109da 0x14d4524832506f6)))) (q (q (q (w 0x88413b825d0e9a 0x15840d58a6900c2 0x16bc3a786fd0276 0x1c6c0bf866d0322) (w 0x62c12c872d0742 0xde41a2875700fe 0x1d5405087530906 0x1d6434483ab026a)) (q (w 0xc2403440bf80ca 0x1d32034c37705fa 0xd442ce878109b2 0x1954034850d0a26) (w 0xb641fb83b50836 0x1a241d585af0786 0x19b402d80650eb2 0x1cb41d0871b02fe))) (q (q (w 0xd1403f818b04b2 0x2843a9848306f2 0x2fc06181350eaa 0x19540db40698d12) (w 0x167423b832b076a 0x88412e82310b3e 0x64428785150a32 0x1cb413986e100d2)) (q (w 0x16bc03f80a104b2 0x1d5c03287590ea6 0x4d43aa8379068a 0x113c16c8654817f) (w 0x1d3429a844108ee 0x56c12e823104ee 0x3b405f81c50412 0x19b413986e100d2))))))) (q (q (q (q (q (q (w 0x1cb41d0871b02fe 0x2840c882590906 0x1d3c37e807f0316 0x1d4c3ab80650eb2) (w 0xde43aa83450b5e 0x8ec0934069826a 0x28607f886280ff 0x214a05fc4970db9)) (q (w 0x1b8436d86e902f2 0x12dc07384488183 0x78406040db8a46 0x386034873c8183) (w 0x39e36e80010dbd 0x15e20f824d00ad 0x97c089c2310c39 0x24cc2ac85370432))) (q (q (w 0x49e24b80c50b0a 0x2514014812103b1 0x1cbc0f3821b10be 0x2940ce84970e72) (w 0x48606081270402 0x304090897f0e59 0x6e418682648243 0x31c0ca849d03be)) (q (w 0xd7c4a2833d004e 0x1c5c39787350e56 0x71c1b980a5092e 0x4840708201033a) (w 0x8cc4d440c18182 0x13ac25482d104da 0xf1c44683190776 0x1ff42258435075e)))) (q (q (q (w 0x71c1b985410886 0x5d2063c33d0002 0xba41c540c18182 0xf7c11083648243) (w 0x4ae06286f5024f 0xe4c11185030555 0x20444bf80c1084a 0x130c144413582ea)) (q (w 0x268412e84ad02da 0x90209dc19503be 0x13e427a894505b6 0x29b404f41498112) (w 0x56e1c980c0813f 0x1cac01785030db9 0x27942f4817082db 0xf409d80270332))) (q (q (w 0x10c01481d902be 0x674252885d0fe6 0x5b439c81e10dba 0x1bd439884250b0a) (w 0x1cd4397872b053a 0x5d410c87170402 0x30609a815b0182 0x1bfc012802302d5)) (q (w 0x125c3704023805a 0x4ee4bf81e1026b 0x3020adc5af00ad 0x125c39e415f872e) (w 0xd520b6c00102d7 0x5c63a9874501a6 0x1d3418880d30ec1 0x5b4239817108ea))))) (q (q (q (q (w 0xe94060416d82be 0x260a0b6c16d0183 0x12940628321077e 0x78436e819d128a) (w 0x1cbc37a87310e6a 0x5b40af872b0e5a 0x2e420440c18182 0x1cd20afc54d0706)) (q (w 0x5b439780c108ea 0x1f5c1e48a648183 0x10d4134830f0c1a 0x112c4778431122a) (w 0x159403a81c706e6 0x1ea03ac3d7042a 0xf9415782210292 0x176c22284f28293))) (q (q (w 0x1464096416d94da 0x5d20b8c18b0892 0x31406f40c18182 0x6263c280e681bf) (w 0x6563a6829f0e79 0x39e4bf811101cd 0x55c177851b1231 0x334220852301b6)) (q (w 0x4ea066c10d0772 0x39e0f080e70726 0x208400580eb0515 0x36c00e80c306c6) (w 0x11041e282870a46 0x42e0f9810b021e 0x10940f0897f0445 0x39e073813b0722)))) (q (q (q (w 0xdcc011833d09a1 0xaa4085410d838e 0x42e1e285350882 0xf644a982f70489) (w 0x43e47781c706e6 0xa52073c0e702e9 0x112422382ed01d6 0x13ac0c384a905a2)) (q (w 0x7bc25f80cf142a 0x93c1d580c30646 0x67419e84811266 0x42c06d86dd0e2e) (w 0x11041dc80cd0a46 0x1cb406080090b0a 0x4ac07387390e6a 0x10ca066c0e70e5a))) (q (q (w 0x2a8c122833507fa 0x1b7406dc0c501be 0x1bd439881e101d7 0x1cb4066872b0e6a) (w 0xbc3dc40cd81ce 0x10941c9872b005f 0x39c06681e10dba 0x3361c980cc8217)) (q (w 0x76405781250241 0x86c021885f0052 0x1fd437a872b0e62 0x1b74066819d0e72) (w 0x5d4073810b03c2 0x5ac24b81c8819b 0x15c0ca40e78366 0x16bc24b86e10ea6)))))) (q (q (q (q (q (w 0x45a02bc54101ce 0x3342a08057038e 0x552073c39300af 0x42e2d487010462) (w 0x39c02b850305a9 0x15e4bf80e70312 0x257405a83d11159 0x13b417983330116)) (q (w 0x8c419184bf1346 0x8640c886bf1506 0x39e066848300ae 0x39e07384970e35) (w 0x191c4d18a9109d9 0xe5c0734111897e 0x15040ad40e7883e 0xa6c16141218aca))) (q (q (w 0x39a024c3330092 0x39e4bf81350242 0xe4c07384970ea5 0x33412c816b01cf) (w 0x148c25a822e8243 0x35c12c810b00da 0xb5429a85ef019a 0x15e073812100ae)) (q (w 0x1d4c036c47301a5 0x1d1400f800106aa 0x2a0a02bc0e700ae 0x12dc0b840d38226) (w 0x82430e83ab01da 0x1504091841f01a6 0x156406685370012 0x34e1cb805700e6)))) (q (q (q (w 0x1b6c19e80c50e29 0x245c12783970376 0x156400485850dc2 0x120c0c88273036a) (w 0x31a06bc057019a 0x5cc0da8585018a 0x33406980d70906 0xd72063c05700e6)) (q (w 0x2a8c46e83b30c22 0x3144a9810f1276 0x3340b980c7019a 0x15c03980d301ae) (w 0x3cc08888f8818f 0x644131817b0462 0x34404c800a81cf 0x16040a183bd0186))) (q (q (w 0x13b417984a905a2 0x2ec25f80591346 0x8cc11b88f9017a 0x6440da85590462) (w 0x3ea068c1bb083e 0xdd400b84ff04fe 0x83410e80ad06de 0x2b60c88a830a8e)) (q (w 0x2b4118801101a1 0x11040bf866d01ce 0x5cc0da8559000e 0x1c6c12780d70906) (w 0x34c063841f072e 0x24066805700e6 0x7b408d40118a82 0x145403a812f02ca))))) (q (q (q (q (w 0xfdc19e859f0a0a 0x10c421a82090462 0x161448a883f04c6 0x85447a81910a6e) (w 0x5b203ac3d70906 0x131401280c78126 0x64405081a90fe2 0x1d2050c483152e)) (q (w 0x15942a085af018a 0x1d606680570022 0x112c10f820f018d 0x31e0c88483107e) (w 0x286541820f0141 0x24c0a1809f1295 0x954119823707b6 0x9406380a10462))) (q (q (w 0x1b8407f81a90fe2 0x15042d7819104e6 0x1d3c37e85650a6e 0x33402b874d0906) (w 0x9ca012c0750022 0x1ac066409380ae 0x2b42a483ee80d7 0x1ac1cb871b055e)) (q (w 0x1d3c37e80110aca 0x1d404986e1004a 0x461c9841f019a 0x8dc04180890195) (w 0x6441108a8300f6 0x120c1f28229042a 0x4402b843e804b 0x26040c18a6a80d7)))) (q (q (q (w 0x2cc07e8307041a 0xaf404180530b7e 0x23741d983b704fe 0x1c8c1a1844304ae) (w 0x254c187817b0e0e 0x24ec2e683d9086a 0xe5c46b8765018a 0x1d4c1bc80570b0a)) (q (w 0xe4c066801100d6 0x33412c823c8023 0x13b2029c01100ae 0x11b425f82c71032) (w 0x1ae245844108d2 0x3d408d80d910a1 0x62c220848b00d6 0x150c141406b8906))) (q (q (w 0x10d446e8611067a 0x314551810f1276 0x96439e874107b2 0x14c00881910906) (w 0x180c1024075819a 0x12a4382898c80f7 0x98c10482310f86 0xb42041c5a904ca)) (q (w 0x13b40d482f3029e 0x14d425f840709e2 0x8cc11b8701131a 0x3340c884830462) (w 0x22620b82ab0b52 0x20c04480ad0f75 0x1be402b82ab036a 0x120c02984250e82)))))))) (q (q (q (q (q (q (q (w 0x4412c80750322 0x14d40354075819a 0x5241f287190e7e 0x1be402b8075004a) (w 0x120c02981910e82 0x9606682590022 0xff405c81010c25 0xac17682a30506)) (q (w 0xdb413c888b0282 0x110413986e90596 0x121c1eb875d0316 0x6cc3a9847308fa) (w 0x7c000835506a6 0x4401287650e8a 0x1cb2008c0cd00ae 0x3340088735016e))) (q (q (w 0x201a012c2730432 0x4406687350322 0xe5c38b402b818a 0x20fc1048715067a) (w 0x1cd40c884830ab2 0x1ce40628011019a 0x44396802b045a 0xac11080b68057)) (q (w 0x4439680cd0e6a 0x14e2a081168057 0x3aa015c3930055 0x1cac37a8731004a) (w 0x4439a802b0e5a 0x1b7202bc503004b 0xac3958057005e 0x1ce40088025084a)))) (q (q (q (w 0x9ac2dc402f8022 0xf2c14282111476 0xccc31289e50c1a 0x12fc4d184ed05e6) (w 0x120c2c283ad10e2 0x1ae51d82ac80af 0x13fc3ca83d304b5 0x1d610d89830fee)) (q (w 0x21942b5863302bd 0x1d404080ab0b6a 0xbb407a830700d6 0x15c3cf801d1232) (w 0x86c42185390b0a 0x11a02bc1ff0462 0x1ee4241805701ba 0x19a420b80bb082a))) (q (q (w 0x1cc40ff823104ce 0x9401784250dea 0x33439a802b0e56 0x12023c0110dba) (w 0x17a4164842f086e 0x8cc0d382a10c72 0x86c0ff81e70086 0x11c0ce82c10906)) (q (w 0x109437a87310b0a 0xac3958025005e 0x64406680110e6a 0x9cc00880cd0e6a) (w 0x15b41f883828087 0x13dc2a686cd0bb6 0x64410f884d095a 0x15e0e78ab6808f))))) (q (q (q (q (w 0x1c5a035c43705c9 0x15a424f83a50532 0xe0c1c384f706b2 0x18e402b822100d6) (w 0x120c39881a70bee 0x1cac0178191084a 0x33437a87350056 0x8dc11980250b0a)) (q (w 0x1ae00880430dba 0x15b402b82f10c49 0x11c2a686cd0bb6 0x1ac10f884d095a) (w 0x64421284830e62 0x9401780430dba 0x1bd439a802b0e56 0x29442c280cd0022))) (q (q (w 0x4439a802f0322 0xb9c1b54011819a 0xdc1a040259376 0xbe0ce82c08057) (w 0x49a01bc38f0021 0x11e1b98043818a 0x1cea02bc443084d 0xf74456406b87b2)) (q (w 0xf6445e83a31536 0x1ff421a806b0802 0x9d43744075867a 0xd422f82b1020a) (w 0xd5c4ef83f7056a 0x20ac21a830106ea 0x1de43ae83d90116 0x1c41b182e30e6a)))) (q (q (q (w 0x205403a4035806e 0xeb401b8035067a 0xdc0358434806b 0xcfc02b87fc8107) (w 0xa5c01e83fb0c1a 0x10d41fb80710712 0xd8c19e80830ffa 0x113202bc0350a76)) (q (w 0x110429186e90496 0xdd413c81e10772 0xf6404588110eee 0x1c01a80570e6a) (w 0x162c2f885ec806b 0xe41d1861f0992 0xf454382fb054e 0x210201ec33d05ea))) (q (q (w 0x15e01b877900d6 0x7840bc803d0489 0x1ff41d7830b06f2 0x1d4229833d086a) (w 0x1ff421a83af07be 0x1c40038037067a 0x1c624b8734807b 0xd400e8057007a)) (q (w 0xf6213882a806b 0x1c7c394872311de 0xdc00380350e2e 0x1c21387fc806b) (w 0xbb402b80a500e2 0xf43914057806a 0x1c5c378871f0e52 0xdc01a82ed00ae)))))) (q (q (q (q (q (w 0xf624b8716806b 0x173c1ba802d0b69 0x1c01d89fd01aa 0x242a00dc01b033a) (w 0x43408380790be2 0x6742a980a30982 0x31401a402d93f2 0xd424b81ae806b)) (q (w 0x1cdc1bc89b8806b 0x12ec0fe405787b2 0x25c2d382cf00ba 0x14cc0068799001e) (w 0x15a007c0090a3e 0x241c3ba405783d6 0x1dd2038c05700bb 0x241c39a40758ffa))) (q (q (w 0xf640388057071a 0xd241a5801c80af 0xe4c1c6872c803b 0x104c00788e880e3) (w 0x1c41c983c707ca 0xe4c3aa400f80ae 0x5ba007c057001e 0x15e11f816713f2)) (q (w 0x30a038c97f0e6d 0x240dd40798012 0x31400784348013 0x1c943ba8755067a) (w 0x20e10c8626801f 0x1baa038c3a100e1 0x3c038808983c2 0x8640628775107e)))) (q (q (q (w 0x4fa007c3930eaa 0x1c60ce8081010e 0x3a049c0830ef9 0x26c32a400f8732) (w 0x2260498088812f 0x250446f82eb0661 0xdda049c219018a 0x1c2c0494097812e)) (q (w 0x1d1c392877d0ed2 0x1e92044c089001e 0x3c3a3877d0702 0x31444740898112) (w 0xf3a049c7750432 0x16403080bd032e 0x1cdc15b875e80c3 0x26e0078747009e))) (q (q (w 0xd3404e83e900f1 0x16c1bb828f0cca 0x187405e80bb0a1a 0xa3c1a6409d8fc2) (w 0x15407281b10066 0x272019c19707d2 0xcc1e787e11172 0x15642ea809b08a6)) (q (w 0x2241fb80930ce2 0x1d1c0278737084a 0x22e404b4033801e 0x2aa41b087e10176) (w 0x22403080330e1a 0xfdc10c80c5084a 0x1cdc04986710baa 0xce0078747009e))))) (q (q (q (q (w 0x1dec02ac1370ee9 0x1dd2019c7250066 0x1c9401980619196 0x24b2019c3a100ba) (w 0x17da02ec7d70a9e 0x94433408983f2 0xf5c181808d0436 0xcc0278736804b)) (q (w 0x1cda019c00f0e8e 0x3c3a3804f073a 0x28fa019c0330eaa 0x54c037404f88fe) (w 0xb7c04186f680df 0x3c18a8033001a 0x2340418802811b 0x241c0f5408d8066))) (q (q (w 0x236019808d0ef2 0x20f4019883703d5 0x34046871d0e52 0x3c18a80690066) (w 0x24e41f81ea811b 0x23410c8aa90031 0x3c07080c50066 0x23600783148033)) (q (w 0x20fc04bc1eb0065 0x22204dc0c50432 0xbc11b8233010e 0x3fc4b5880910ba) (w 0x1d943bb822703d6 0xdcc0ce809b0eba 0xcc0068019011a 0x1ba409b86ec805f)))) (q (q (q (w 0xcc0f18019005e 0x31410d8092805f 0x6439380330e46 0x6600780e1005e) (w 0x641aa82b30f45 0x6140a6402f811a 0x89c41f4089915a 0x2341d08346811b)) (q (w 0x159400c800f012e 0x3c07080c5005e 0x190442c883a801f 0xca00cc1910982) (w 0x212a007c00f074e 0x218401c810d0056 0x15a015c0810dfe 0x2a92017c19d06b6))) (q (q (w 0x10343b040338076 0x15e04487d68073 0x22ac3eb845b11a9 0x3a419d81d5044a) (w 0x3c042829d08f6 0x1cb401a872a810b 0x125c3ac4089801e 0x23600780110e76)) (q (w 0x24e36f80370ddd 0x25e39e80370eb1 0x188204dc1fb0dd9 0x250446f892f01f2) (w 0x8640be809d818a 0x85c1cd899c813f 0x188455780ae8143 0x75419d87eb010a))))))) (q (q (q (q (q (q (w 0x3c23d829d01d2 0x2a404240a38436 0x1fcc064885c810b 0x202401d8a06814b) (w 0x8e401988308153 0x1d1401b87788067 0x1c641aa87168157 0x2be0ee8740815b)) (q (w 0x1c62059c0110325 0xdc39440b78416 0x4439d40b98e32 0x1c03889828187) (w 0x1c611c803b033a 0x424063c1e10dbd 0x1c436f40c9800e 0xe7400840cd83c2))) (q (q (w 0xe4c00780cd0e96 0x3464bf8092819b 0x7843708071012d 0x1a2066c00f019a) (w 0x35e06680d3873a 0x37600781e10445 0x8e408c81630555 0x374008873b000e)) (q (w 0x1a4007801f01ae 0x101a06bc0cd06f2 0xde400780d7073a 0x31a06bc0cd00d2) (w 0x10c04d40dd871e 0x3c22980d7000e 0x37606e837903c2 0x7a400380db0eed)))) (q (q (q (w 0x114c06b80dd11fe 0x10a06dc00f0062 0x120401540e5800e 0xa422682790156) (w 0x6740de81bf01b2 0x1104007845301ae 0x2e406e82190772 0xae00780db0a52)) (q (w 0x374229808301ad 0x81a015c3a10056 0x20e0078011132e 0x4404180c90e95) (w 0x3c015845301ae 0xd9c05440838772 0xffc2ec84810046 0x3c06b800705c2))) (q (q (w 0xbc3eb40238472 0xcf4124802d07aa 0x2243a2801b0902 0x1fbc01d87090046) (w 0x64c11c80a1133e 0x20c15580ad015e 0x10940ce8011000e 0x3c015845301ae)) (q (w 0x44012873a8047 0x81a012c00f033a 0x1c084800f0022 0x6040b481f4805b) (w 0x3640c680150066 0x1cac0f280d50036 0x2843f7855701ea 0xaac05781930472))))) (q (q (q (q (w 0x35c01183c5005a 0x674015801108a6 0xe5c01a4015801e 0x114c06b80150037) (w 0xaaa00ac00f0056 0x64c3a5800100da 0x8e00780110e76 0x784016c6370db9)) (q (w 0x114c06b802b002a 0x114c06b802b0046 0xbe0f0809a8047 0x6c00780150046) (w 0x3c22980d70056 0x9940a280a4802b 0xb5c2f08a610fe6 0x1c21583370c0a))) (q (q (w 0xfe41fe819d128a 0x6e417a818e8037 0x1c00d8027057e 0xcdc4e6401b853a) (w 0xd640138199067a 0x6c3c08a7f093a 0xfd401c8727128a 0x5400388ff03d2)) (q (w 0x3c018819d06d2 0x8e1ce80e08037 0xe2c4c4401b8036 0x8640df87f30052) (w 0x9e00d8741033a 0x85c3f981451009 0xe7439e4027804e 0xe8400d80270053)))) (q (q (q (w 0xbc07280228037 0x1f9c00dc00f0036 0x28c0428150804f 0x10437286db14f2) (w 0x1c01380d70436 0xffc01140278036 0x26c393823914c6 0x6c00a80270072)) (q (w 0x24d2013c00f0062 0xe84013402b87fe 0x10a4123402783c2 0x1fac3c382fb075e) (w 0x1d04003825f14f2 0x6c06382390436 0x1c400d4033804e 0x3c019802f004e))) (q (q (w 0x9e028873a8037 0x88a016c9970059 0x9c01680338082 0x5400d85410182) (w 0x11ec015402d801e 0xe4056809b07ce 0x9c016800f0556 0x5400d80c10a82)) (q (w 0x940704027801e 0x1d8c3778355053e 0x6c060873b07c6 0x9c159800f002a) (w 0x6c01987e7004b 0x294a015c00f004a 0xb611c83ff04e2 0x26c01682b30f71)))))) (q (q (q (q (q (w 0x54015803906aa 0x7840128027001e 0x9400d831e804b 0x1d04001872a804f) (w 0x8e439f819d0206 0x6c06080250e96 0x9c017800f002a 0x561c78003801e)) (q (w 0x1c200dc3930dc1 0x5405f800306f2 0x94068873a804b 0x54001803706f2) (w 0xc1bc80cd001e 0x14c007400383c2 0x5ec04f40158006 0xf40018007018a))) (q (q (w 0xc0c18062804b 0x1f5c5148752804f 0x71c05380248057 0xe3c1cb808d002a) (w 0xf44168802a804b 0x13e40cf895d04f6 0x204409e8027016a 0x1c10c89730116)) (q (w 0x943dd872d0006 0x71c053838f011a 0x561c98379002a 0xe3c1cb803d0f75) (w 0xc00a848706f2 0x963a28015801e 0x5407089070005 0x1cac1ce802b804a)))) (q (q (q (w 0xf4402b402d802a 0x4f405a804905ea 0x25743d983a5015a 0x25cc0458219033e) (w 0xda4059802b004a 0xc0038749005a 0xae00a8741001e 0x54011402d81ca)) (q (w 0x28c4395402d805a 0x540158227005a 0x1c02182b88057 0x384007802b0062) (w 0xa14108402d802a 0x183404380810b86 0xbac16b862502c2 0x86406288ff1282))) (q (q (w 0xc000800701be 0xac00a80e10062 0x252016c02d001e 0x1fac0588133046a) (w 0x7fc113800705fe 0xb2017c0030322 0x454218402d873a 0x314013817b02ee)) (q (w 0x243c39880070432 0xc00a80e107fe 0x401680110e76 0x1cd2013c00f0056) (w 0x3c0158001005a 0xac00087b88067 0xd60138425001e 0xf0400c84fd019d))))) (q (q (q (q (w 0x46418e8407117a 0xc00a8007006a 0xb439c80110e76 0xcc007802b0002) (w 0xca00cc027084a 0x4439d8019005e 0x3c0158001005a 0x641d088d68033)) (q (w 0xb82013c003001e 0x5401382ab0906 0x9400c800f0006 0x3c00180190906) (w 0x54013831f004b 0x4419380248057 0x20d2016c00f004e 0xac016835307ae))) (q (q (w 0x7c39a4025804a 0x120c01280e10056 0x3c01380030032 0x3e0ba8003802a) (w 0x11200ac8d10661 0x1fa43ba40198006 0x102a012c0c50dd6 0x10d431c83af086e)) (q (w 0x221c062893b0ffa 0x64405b8487067a 0x8c1b480310e8a 0x2bc0ba82730136) (w 0xc1c783a100e6 0xae0018272804f 0xffc1d080610e49 0x452016c003008a)))) (q (q (q (w 0x99421a821d041a 0x22a426184c5018a 0xcf40c88769000e 0x1dd41d08725001e) (w 0xcb426b8012805f 0x12d41e780790646 0x93c004826d04a6 0x10940c5807507ee)) (q (w 0xc29a84410ab2 0xbc3af80c5134e 0x1c943ba877d067a 0x11418a802d0742) (w 0xe3c01380230006 0x24b2004c00300e6 0xa2009c0090a96 0x22009c013071e))) (q (q (w 0xe740324023932e 0xb72009c0130046 0x120c0e383730982 0x74c1be842c8047) (w 0x71c1b981390346 0x1da013c4030a96 0x19c53c837f03e2 0x1e1c01384ab10fa)) (q (w 0x132418e80230a96 0x71c1b9848305ba 0x240e380468047 0x9c1ce8096804f) (w 0xb61108a828053 0x4c014802701a5 0x2402a80e08027 0xe741bc83a10e4a))))))))) (q (q (q (q (q (q (w 0x292a009c0131372 0x140eb81d301ee 0x9f40e383730c42 0x1648087e503ee) (w 0xe3c013c0030479 0x10c07040138026 0x240098379000e 0x11c2003c019073a)) (q (w 0x3140874009853a 0x1ac42940138e46 0x24ea014c0b90ef2 0x52017c0c5013a) (w 0x2744a088df0d76 0x6444424015818a 0x1d14444874a8063 0x1c008800f072e))) (q (q (w 0x5cc01787168067 0xbc0094035800e 0x1c240b98373006a 0xa400780330472) (w 0x4e01980070022 0x1b6c45484c70029 0x9c3748191072e 0xdcc00986e50126)) (q (w 0x563ed8013801e 0x1c9419e811d00e5 0x39a013c0030eea 0x1d1c3b4841f018a) (w 0x15642b28725090a 0x54012877d004e 0x3c00986eb0eea 0xaac01882e08027)))) (q (q (q (w 0xde400389970472 0x1b7412c86e8802b 0x1cec12c8778804b 0x4c0078025002a) (w 0x17200ac0070022 0x47448a8237066a 0x51c4b280c51316 0xd543ba80c50442)) (q (w 0x5439b87690dd6 0x1140098373000e 0xd5409840138006 0x960038734802b) (w 0x6b2013c0030259 0xc0c540298006 0xc600180ec805f 0xaea019c00301e1))) (q (q (w 0x8e409440038006 0xde00c8774806b 0x1d4c01cc3930e89 0xee01283550026) (w 0xec427f81a30395 0x8e43f7807f08a2 0x11f42a580ff14ce 0x1d9400380110ef2)) (q (w 0xdcc01d800f006e 0x4c3a94037804a 0x1dd400f80388077 0xdc01d875d001a) (w 0x1baa012c6e9004a 0x1eea01bc2230032 0xee1bc80398026 0x119201ec4850455))))) (q (q (q (q (w 0x1ec1b7801709fe 0xd42a3821d041a 0x64401d84851506 0x1c3968373001e) (w 0x4c11c80250e9e 0x5c00980e0802f 0x268a01dc393002f 0x1062428333098e)) (q (w 0x8e407b83710549 0x11611c802c8087 0x561558015069d 0xe2023c0130f71) (w 0x5e00b8047003e 0xe6003846701c5 0x3c01c80450029 0xec00b8025000e))) (q (q (w 0x151c01a8356802b 0x10411c819101fa 0x6940a580ca802f 0x1fbc08d89d90096) (w 0x8e45418017023e 0x9424281910086 0x1cac3a0800f002a 0x1f1200bc0070076)) (q (w 0x152c16e80230b16 0x41f387310556 0xec0098373000e 0x54012800f090a) (w 0xf84235836c8003 0x152c1a980430f8a 0x83c04780910672 0x543b48373043e)))) (q (q (q (w 0xd3c155800f004a 0x1c00087370076 0xf841b64023802e 0x87c0118043000a) (w 0x8e419c803f041e 0x1cdc3b482ab06a6 0x1c00b8001069e 0x3c01d801306e6)) (q (w 0xc42000c015004a 0x400682ab007a 0x9401d8015001e 0x9840124001800e) (w 0x30c39b40018002 0x3604b8754800b 0x56008801f0eb1 0xe4c006c0690019))) (q (q (w 0xf8a00bc0130002 0x3400b87470022 0x4600380010026 0x4400280150f4d) (w 0x5e00380130002 0xd5200fc04d009d 0xc03c4023805a 0x12f2001c0290132)) (q (w 0x11242fb82910286 0x8401981f9089a 0x2a010c373005e 0x16c0ae80210006) (w 0x2ec05e89bd00b2 0x2400f8123058a 0xacc0c881b308a6 0x8c43be8417090a)))))) (q (q (q (w 0x5c0118233046e 0x3c00280150ed2 0x340088379004a 0xe00380130002) (w 0x9c00e815900dd 0x3ba004c02907d6 0xc4004800b0502 0x1f402f805900f2)) (q (w 0xacc01780bb017a 0x1104118822107ca 0x14d41aa8267058a 0x105c01180030ebe) (w 0x541bc80170efa 0x4c0068011004a 0x3c0038001000a 0x4c00d80018032))) (q (w 0x4c0008007006e 0x56 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h44 h58 h59 h64 h76 h78 h79 h92 h108 h114 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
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
  have u211 := (R u212 Z3335 212)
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
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1487 85),Z2390,Z3560⟩,⟨(R u14 Z465 14),Z1730,Z2664,Z3992⟩,⟨Z946,(R u101 Z1936 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4090⟩,⟨Z1182,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3209,Z1182⟩⟩,⟨⟨Z35,(R u32 (R u14 Z1516 14) 32),(R u79 Z2428 79),Z3661⟩,⟨(R u14 Z674 14),Z1782,(R u101 (R u85 Z2736 85) 101),Z4020⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1987 101),(R u121 (R u114 Z2974 114) 121),Z4109⟩,⟨(R u57 Z1245 57),(R u108 (R u76 Z2264 76) 108),Z3261,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1579 u15 15),(R u121 (R u114 Z2516 114) 121),Z3769⟩,⟨(R u32 (R u14 Z791 14) 32),(R (R Z1842 u44 44) u164 164),Z2811,Z4038⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2030,Z3052,Z4127⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3326,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3870⟩,⟨(R Z906 u50 50),(R u101 Z1894 101),(R Z2856 u120 120),Z4056⟩,⟨(R u21 Z1131 21),(R u121 Z2100 121),(R u121 Z3144 121),Z4152⟩,⟨(R u92 (R u76 Z1428 76) 92),Z2346,Z3491,(R u92 (R u76 Z1428 76) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1500,(R Z2406 u15 15),Z3613⟩,⟨(R u14 Z477 14),(R u114 Z1752 114),(R u114 Z2675 114),Z4000⟩,⟨Z962,(R u101 Z1940 101),(R u121 Z2935 121),(R Z4096 u120 120)⟩,⟨(R u32 Z1193 32),(R Z2222 u75 75),Z3227,(R u32 Z1193 32)⟩⟩,⟨⟨(R u1 Z43 1),(R u14 Z1520 14),Z2439,Z3668⟩,⟨(R u14 Z683 14),Z1797,Z2753,Z4024⟩,⟨(R u21 Z1048 21),(R u101 Z1997 101),(R u121 (R u114 Z2980 114) 121),Z4113⟩,⟨(R u121 Z1265 121),(R u108 (R u76 Z2269 76) 108),Z3293,(R u121 Z1265 121)⟩⟩,⟨⟨Z151,(R u79 Z1596 79),(R u114 Z2589 114),Z3816⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1873 37),Z2815,Z4043⟩,⟨(R u21 Z1080 21),Z2046,Z3105,Z4131⟩,⟨Z1352,Z2330,Z3352,Z1352⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R u37 (R u1 Z1666 1) 37),Z2642,Z3907⟩,⟨(R u114 Z924 114),(R u101 Z1901 101),Z2875,(R Z4061 u120 120)⟩,⟨(R u21 Z1142 21),Z2117,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4156⟩,⟨(R u92 (R u76 Z1436 76) 92),Z2358,Z3500,(R u92 (R u76 Z1436 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u14 Z1506 14),Z2414,Z3639⟩,⟨Z532,(R u114 Z1757 114),(R u114 Z2687 114),(R Z4009 u120 120)⟩,⟨Z980,(R u37 Z1961 37),(R u121 Z2939 121),Z4100⟩,⟨(R u32 Z1200 32),(R u108 Z2254 108),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z71 65),Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3694⟩,⟨(R (R u14 Z692 14) u142 142),Z1814,(R Z2776 u50 50),Z4029⟩,⟨(R u85 Z1060 85),Z2016,(R u121 Z3027 121),Z4118⟩,⟨(R u121 Z1277 121),(R u37 Z2284 37),Z3317,(R u121 Z1277 121)⟩⟩,⟨⟨(R Z163 u12 12),(R Z1601 u96 96),(R u114 Z2593 114),Z3823⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1880 37),Z2829,Z4047⟩,⟨(R u21 Z1085 21),Z2064,(R u57 Z3117 57),Z4136⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u14 Z2336 14),Z3425,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z406,(R u101 (R u65 Z1692 65) 101),Z2646,Z3915⟩,⟨(R u114 Z929 114),(R u37 Z1907 37),(R (R Z2884 u64 64) u184 184),Z4079⟩,⟨(R u85 Z1157 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3198,Z4160⟩,⟨(R u21 Z1449 21),Z2372,Z3506,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 (R u14 Z1512 14) 32),Z2420,Z3645⟩,⟨(R u79 Z656 79),Z1770,(R u37 (R u21 Z2710 21) 37),Z4014⟩,⟨Z990,(R u37 Z1972 37),(R u121 Z2943 121),Z4104⟩,⟨(R (R Z1230 u96 96) u120 120),(R u108 (R u76 Z2259 76) 108),Z3252,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1560 32),(R u108 Z2467 108),Z3755⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),Z1824,(R u114 Z2798 114),Z4033⟩,⟨(R u85 Z1065 85),Z2023,(R u121 Z3038 121),Z4122⟩,⟨Z1293,(R Z2299 u173 173),Z3321,Z1293⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1620 32),Z2613,Z3865⟩,⟨Z883,(R u101 Z1889 101),Z2850,Z4052⟩,⟨(R u85 Z1110 85),(R u57 Z2076 57),(R u121 Z3132 121),Z4140⟩,⟨(R u92 Z1369 92),(R u14 Z2342 14),Z3445,(R u92 Z1369 92)⟩⟩,⟨⟨(R u1 Z421 1),Z1712,Z2654,Z3983⟩,⟨Z942,(R u37 Z1912 37),(R u57 Z2925 57),Z4083⟩,⟨(R u85 Z1168 85),Z2170,Z3205,(R Z4164 u120 120)⟩,⟨(R u21 Z1462 21),Z2383,Z3522,(R u21 Z1462 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1490 85),Z2394,Z3606⟩,⟨(R u14 Z466 14),(R Z1735 u50 50),Z2665,Z3994⟩,⟨Z954,(R u101 Z1937 101),(R u121 Z2930 121),Z4092⟩,⟨(R u32 Z1187 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3210,(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z37 1),(R u14 Z1517 14),Z2429,Z3663⟩,⟨(R u14 Z675 14),Z1785,(R u101 (R u85 Z2742 85) 101),Z4021⟩,⟨(R Z1038 u68 68),(R u101 Z1988 101),(R u121 (R u114 Z2977 114) 121),(R Z4110 u120 120)⟩,⟨(R u57 Z1248 57),(R u108 (R u76 Z2265 76) 108),Z3262,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z127 65),(R u79 Z1591 79),(R u114 Z2579 114),Z3773⟩,⟨(R u14 Z792 14),(R (R Z1843 u44 44) u164 164),Z2812,Z4039⟩,⟨Z1076,Z2031,(R u92 Z3087 92),Z4128⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3327,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2625,Z3871⟩,⟨(R Z908 u50 50),(R u101 Z1895 101),Z2862,Z4058⟩,⟨(R u21 Z1133 21),(R u121 Z2102 121),Z3155,Z4153⟩,⟨(R u92 (R u76 Z1430 76) 92),(R u14 Z2347 14),Z3495,(R u92 (R u76 Z1430 76) 92)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1501 32),(R Z2408 u15 15),Z3632⟩,⟨(R u14 Z478 14),(R u114 Z1754 114),(R u114 Z2676 114),Z4004⟩,⟨Z969,Z1958,(R u121 Z2936 121),Z4097⟩,⟨Z1195,(R u108 Z2251 108),Z3231,Z1195⟩⟩,⟨⟨(R u1 Z44 1),Z1533,Z2444,Z3670⟩,⟨(R u14 Z684 14),Z1799,Z2767,Z4025⟩,⟨(R u21 Z1050 21),(R u101 Z1998 101),(R u121 (R u114 Z2981 114) 121),Z4114⟩,⟨(R u121 Z1268 121),(R u108 Z2270 108),Z3296,(R u121 Z1268 121)⟩⟩,⟨⟨Z157,Z1597,(R u114 Z2590 114),Z3817⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1875 37),Z2823,Z4044⟩,⟨(R u21 Z1081 21),Z2052,(R u57 Z3106 57),Z4132⟩,⟨Z1353,Z2332,Z3359,Z1353⟩⟩,⟨⟨(R Z402 u68 68),(R u37 (R u1 Z1672 1) 37),Z2643,Z3908⟩,⟨(R u114 Z925 114),(R u101 (R Z1904 u69 69) 101),(R (R Z2880 u64 64) u184 184),Z4062⟩,⟨(R u21 Z1143 21),Z2135,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4157⟩,⟨(R u92 (R u76 Z1440 76) 92),Z2361,Z3501,(R u92 (R u76 Z1440 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1507,Z2416,Z3641⟩,⟨(R (R Z533 u12 12) u15 15),(R u114 Z1758 114),(R u114 Z2689 114),(R Z4010 u120 120)⟩,⟨Z982,(R u37 Z1969 37),(R u121 Z2940 121),Z4101⟩,⟨Z1201,(R u108 (R u76 Z2256 76) 108),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1201⟩⟩,⟨⟨(R (R Z87 u68 68) u74 74),(R u32 Z1554 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3752⟩,⟨(R (R u14 Z695 14) u142 142),Z1818,(R Z2778 u50 50),(R Z4030 u120 120)⟩,⟨(R u85 Z1061 85),Z2017,(R u121 Z3028 121),Z4119⟩,⟨(R u121 Z1280 121),(R u37 Z2287 37),Z3318,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z270 u5 5),(R u32 Z1608 32),Z2594,Z3824⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1882 37),Z2830,Z4048⟩,⟨(R u85 Z1104 85),(R u57 Z2067 57),(R u57 Z3118 57),(R Z4137 u120 120)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u14 Z2339 14),Z3427,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 (R u65 Z1698 65) 101),Z2647,Z3917⟩,⟨Z930,(R u37 Z1908 37),(R (R Z2885 u64 64) u184 184),Z4080⟩,⟨(R u85 Z1159 85),(R (R Z2142 u58 58) u170 170),Z3199,Z4161⟩,⟨(R u21 Z1452 21),(R Z2377 u78 78),Z3517,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1513 32),(R u79 Z2424 79),Z3647⟩,⟨(R u79 Z657 79),Z1772,(R u37 (R u21 Z2716 21) 37),Z4016⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1974 37),(R u121 Z2944 121),Z4105⟩,⟨Z1235,(R u108 Z2261 108),Z3258,Z1235⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1562 32),(R Z2485 u80 80),Z3756⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z1825,Z2799,Z4034⟩,⟨(R u85 Z1066 85),Z2025,(R u121 Z3039 121),Z4123⟩,⟨Z1305,(R u101 Z2304 101),Z3322,Z1305⟩⟩,⟨⟨(R u79 Z334 79),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R Z2615 u59 59) u179 179),Z3866⟩,⟨Z894,(R u101 Z1890 101),Z2851,Z4053⟩,⟨(R u85 Z1111 85),(R u57 Z2080 57),(R u121 Z3137 121),Z4149⟩,⟨(R Z1393 u75 75),Z2343,Z3446,(R Z1393 u75 75)⟩⟩,⟨⟨(R Z429 u137 137),Z1723,Z2655,Z3984⟩,⟨Z943,(R u37 Z1913 37),(R u57 Z2926 57),Z4084⟩,⟨(R u85 Z1169 85),Z2181,Z3206,Z4165⟩,⟨(R Z1470 u157 157),Z2385,Z3524,(R Z1470 u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1493 85),Z2399,Z3610⟩,⟨Z469,(R Z1737 u50 50),Z2666,Z3996⟩,⟨Z956,(R u101 Z1938 101),(R u121 Z2931 121),Z4093⟩,⟨Z1189,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3211,Z1189⟩⟩,⟨⟨(R u1 Z38 1),Z1518,Z2435,Z3665⟩,⟨(R u14 Z677 14),Z1788,(R u101 (R u85 Z2745 85) 101),Z4022⟩,⟨(R u21 Z1044 21),(R u101 Z1995 101),(R u121 Z2978 121),Z4111⟩,⟨(R u57 Z1251 57),(R u108 (R u76 Z2267 76) 108),Z3263,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z130 65),Z1592,(R u114 Z2586 114),Z3774⟩,⟨(R u32 (R u14 Z793 14) 32),(R (R Z1844 u44 44) u164 164),Z2813,Z4040⟩,⟨(R u21 Z1077 21),Z2034,(R u92 Z3093 92),(R Z4129 u120 120)⟩,⟨(R Z1339 u74 74),Z2325,Z3328,(R Z1339 u74 74)⟩⟩,⟨⟨Z353,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2639,Z3872⟩,⟨Z921,(R u101 Z1896 101),Z2863,Z4059⟩,⟨(R u21 Z1140 21),(R u121 Z2109 121),Z3158,(R Z4154 u120 120)⟩,⟨(R u92 (R u76 Z1434 76) 92),(R u14 Z2348 14),Z3496,(R u92 (R u76 Z1434 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 (R u14 Z1503 14) 32),Z2411,Z3635⟩,⟨Z479,(R u114 Z1755 114),(R u114 Z2677 114),Z4007⟩,⟨Z971,(R u37 Z1959 37),(R u121 Z2937 121),Z4098⟩,⟨(R u32 Z1197 32),(R u108 Z2252 108),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u32 Z1197 32)⟩⟩,⟨⟨(R u1 Z45 1),Z1544,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u14 Z687 14),Z1801,Z2768,Z4027⟩,⟨(R u21 Z1052 21),(R u101 Z2000 101),(R u121 Z2982 121),Z4115⟩,⟨(R u121 Z1271 121),Z2276,(R (R Z3315 u96 96) u120 120),(R u121 Z1271 121)⟩⟩,⟨⟨Z160,(R u79 Z1598 79),(R u114 Z2591 114),Z3820⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1878 37),Z2824,Z4045⟩,⟨(R u21 Z1082 21),(R Z2058 u120 120),(R u57 Z3111 57),Z4134⟩,⟨Z1355,(R u14 Z2333 14),Z3378,Z1355⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R u37 (R u1 Z1677 1) 37),Z2644,Z3909⟩,⟨(R u114 Z927 114),Z1905,(R (R Z2881 u64 64) u184 184),Z4063⟩,⟨(R u21 Z1144 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4158⟩,⟨(R (R u92 Z1442 92) u96 96),Z2367,Z3503,(R (R u92 Z1442 92) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u14 Z1510 14),(R u79 Z2417 79),Z3642⟩,⟨(R (R Z534 u12 12) u15 15),Z1760,(R Z2698 u120 120),Z4011⟩,⟨Z983,(R u37 Z1970 37),(R u121 Z2941 121),Z4102⟩,⟨(R u32 Z1202 32),(R u108 Z2257 108),Z3245,(R u32 Z1202 32)⟩⟩,⟨⟨Z88,(R u32 Z1557 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3753⟩,⟨(R u79 Z765 79),Z1819,(R u114 Z2796 114),Z4031⟩,⟨(R u85 Z1062 85),Z2019,(R u121 Z3036 121),(R Z4120 u120 120)⟩,⟨Z1282,(R u37 Z2290 37),Z3319,Z1282⟩⟩,⟨⟨Z285,(R u32 Z1609 32),Z2606,Z3825⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1885 37),Z2832,Z4049⟩,⟨(R u85 Z1107 85),(R u57 Z2070 57),(R u57 Z3124 57),Z4138⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2340,Z3428,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z414 1),(R u101 (R u65 Z1703 65) 101),Z2652,Z3981⟩,⟨Z936,(R u37 Z1910 37),(R u57 Z2923 57),Z4081⟩,⟨(R u85 Z1166 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3200,(R Z4162 u120 120)⟩,⟨(R u21 Z1456 21),(R Z2379 u78 78),Z3519,(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 (R u14 Z1514 14) 32),Z2425,Z3649⟩,⟨(R u79 Z660 79),Z1773,(R u37 (R u21 Z2719 21) 37),Z4017⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1983 u167 167),(R u121 Z2945 121),Z4107⟩,⟨(R u57 Z1239 57),(R u108 (R u76 Z2262 76) 108),Z3259,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z103 1),Z1566,Z2488,Z3765⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z1831,(R Z2803 u120 120),Z4036⟩,⟨(R u85 Z1069 85),Z2028,(R u121 Z3040 121),Z4124⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3323,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3867⟩,⟨Z897,(R u101 Z1891 101),Z2852,Z4054⟩,⟨(R u85 Z1112 85),(R u121 Z2093 121),(R u121 Z3138 121),(R Z4150 u120 120)⟩,⟨(R u92 (R u76 Z1423 76) 92),(R u14 Z2344 14),Z3488,(R u92 (R u76 Z1423 76) 92)⟩⟩,⟨⟨(R u65 Z450 65),Z1725,Z2656,Z3986⟩,⟨Z944,(R u101 Z1933 101),(R u57 Z2927 57),Z4085⟩,⟨(R u85 Z1170 85),Z2183,Z3207,Z4166⟩,⟨(R u85 Z1475 85),Z2387,Z3525,(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1496,(R Z2404 u15 15),Z3611⟩,⟨(R u14 Z476 14),(R u114 Z1750 114),Z2667,Z3998⟩,⟨Z959,(R u101 Z1939 101),(R u121 Z2932 121),(R Z4095 u120 120)⟩,⟨(R u32 Z1191 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3225,(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z39 1),(R u14 Z1519 14),Z2437,Z3666⟩,⟨(R u14 Z681 14),Z1791,(R u101 (R u85 Z2746 85) 101),Z4023⟩,⟨(R u21 Z1046 21),(R u101 Z1996 101),(R u121 Z2979 121),Z4112⟩,⟨Z1256,(R u108 (R u76 Z2268 76) 108),Z3291,Z1256⟩⟩,⟨⟨(R (R Z139 u68 68) u75 75),(R u79 Z1595 79),(R u114 Z2588 114),Z3810⟩,⟨(R u32 Z797 32),(R u108 Z1846 108),Z2814,Z4041⟩,⟨(R u21 Z1078 21),Z2035,(R u92 Z3096 92),Z4130⟩,⟨Z1341,Z2329,Z3351,Z1341⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z1659,Z2641,Z3900⟩,⟨(R u114 Z922 114),(R u101 Z1898 101),Z2872,Z4060⟩,⟨(R u21 Z1141 21),Z2112,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4155 u120 120)⟩,⟨(R u92 Z1435 92),(R u14 Z2349 14),Z3498,(R u92 Z1435 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1504 32),(R u79 Z2412 79),Z3637⟩,⟨Z528,Z1756,Z2683,Z4008⟩,⟨Z972,(R u37 Z1960 37),(R u121 Z2938 121),Z4099⟩,⟨(R u32 Z1199 32),(R u108 (R u76 Z2253 76) 108),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1547 u78 78) u96 96),(R (R Z2457 u44 44) u176 176),Z3690⟩,⟨(R u14 Z690 14),Z1813,Z2769,Z4028⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2011,(R u121 Z3026 121),Z4117⟩,⟨(R u121 Z1274 121),(R u37 Z2278 37),(R (R Z3316 u96 96) u120 120),(R u121 Z1274 121)⟩⟩,⟨⟨(R Z162 u12 12),(R u79 Z1599 79),(R u114 Z2592 114),Z3822⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1879 37),Z2827,(R Z4046 u120 120)⟩,⟨(R u21 Z1083 21),(R Z2060 u120 120),(R u57 Z3112 57),Z4135⟩,⟨Z1358,Z2335,Z3424,Z1358⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R u37 (R u1 Z1678 1) 37),Z2645,(R Z3914 u120 120)⟩,⟨(R u114 Z928 114),(R u37 Z1906 37),(R (R Z2883 u64 64) u184 184),Z4064⟩,⟨(R Z1154 u151 151),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3187,Z4159⟩,⟨Z1447,Z2369,Z3505,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1511 32),(R u79 Z2418 79),Z3644⟩,⟨(R (R Z644 u5 5) u15 15),Z1765,Z2700,Z4012⟩,⟨Z989,(R u37 Z1971 37),(R u121 Z2942 121),Z4103⟩,⟨Z1220,(R u108 (R u76 Z2258 76) 108),Z3251,Z1220⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1558 32),(R u108 Z2462 108),Z3754⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),Z1822,(R u114 Z2797 114),Z4032⟩,⟨(R u85 Z1064 85),Z2022,(R u121 Z3037 121),Z4121⟩,⟨Z1288,(R u37 Z2291 37),Z3320,Z1288⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u32 Z1614 32),Z2607,Z3854⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),Z2849,Z4051⟩,⟨(R u85 Z1109 85),(R u57 Z2074 57),Z3129,Z4139⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2341,Z3430,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z420 1),(R u101 (R u65 Z1704 65) 101),Z2653,Z3982⟩,⟨Z941,(R u37 Z1911 37),(R u57 Z2924 57),Z4082⟩,⟨(R u85 Z1167 85),(R Z2168 u74 74),Z3204,(R Z4163 u120 120)⟩,⟨(R u21 Z1458 21),Z2382,Z3521,(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1515 32),(R u79 Z2427 79),Z3651⟩,⟨(R (R Z669 u69 69) u78 78),Z1774,(R u37 (R u21 Z2720 21) 37),Z4018⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1986 101),(R u121 Z2973 121),Z4108⟩,⟨(R u57 Z1242 57),(R u108 Z2263 108),Z3260,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z104 1),Z1571,(R Z2511 u50 50),Z3767⟩,⟨(R u79 (R Z776 u75 75) 79),(R (R Z1839 u44 44) u164 164),Z2806,Z4037⟩,⟨(R u85 Z1073 85),Z2029,(R u121 Z3041 121),Z4126⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3325,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3868⟩,⟨Z900,(R u101 Z1892 101),(R Z2855 u120 120),Z4055⟩,⟨(R u21 Z1130 21),(R u121 Z2096 121),(R u121 Z3143 121),Z4151⟩,⟨(R u92 Z1424 92),(R u14 Z2345 14),Z3489,(R u92 Z1424 92)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z1727,Z2657,Z3991⟩,⟨Z945,(R u101 Z1935 101),(R u57 Z2928 57),Z4086⟩,⟨(R u85 Z1171 85),Z2188,Z3208,Z4167⟩,⟨(R u85 Z1481 85),Z2388,Z3557,(R u85 Z1481 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
