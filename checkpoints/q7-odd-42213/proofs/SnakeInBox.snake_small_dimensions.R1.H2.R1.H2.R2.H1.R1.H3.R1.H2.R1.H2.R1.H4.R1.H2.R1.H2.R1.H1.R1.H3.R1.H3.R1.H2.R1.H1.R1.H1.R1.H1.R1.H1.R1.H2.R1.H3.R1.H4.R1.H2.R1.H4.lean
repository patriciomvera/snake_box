import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s2598491 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094009381) (lf 53332555767885) (lf 3293535)) (node (lf 92919001325701) (lf 34638307581975) (lf 56631493189671) (lf 14227767331)) (node (lf 14295408773) (lf 12027736546106338197510) (lf 508966138500743216) (lf 16107724912)) (node (lf 303139) (lf 6510223437) (lf 3195163) (lf 303139))) (node (node (lf 1089541) (lf 4228243471) (lf 15101305037) (lf 3285391)) (node (lf 927837190414786694) (lf 68723570810925) (lf 8121032745) (lf 1032227)) (node (lf 1253401) (lf 12175328519692063703106) (lf 8523849851) (lf 15033262176)) (node (lf 12148121765) (lf 1080987069898670284) (lf 3227943) (lf 12148121765))) (node (node (lf 2617319431) (lf 97318524493969) (lf 1843423) (lf 9664512016)) (node (lf 1812111379) (lf 1564735) (lf 13429788191944845393964) (lf 12080144436)) (node (lf 155035032051730) (lf 7315497029) (lf 69827243663455) (lf 16912449643)) (node (lf 1384489) (lf 121510599237829) (lf 3309885) (lf 1384489))) (node (node (lf 1677795335) (lf 3557187603) (lf 9445746397716005191888) (lf 10201423896)) (node (lf 10182836929063844724740) (lf 581699) (lf 69826572574767) (lf 876598)) (node (lf 120958896783508) (lf 7449731143) (lf 3252619) (lf 120958896783508)) (node (lf 483373) (lf 1794139) (lf 3342663) (lf 483373)))) (node (node (node (lf 548871) (lf 12685025453) (lf 12839366271999406669900) (lf 3195235)) (node (lf 1155085) (lf 34088551759894) (lf 468430992672604198) (lf 835619)) (node (lf 1237015) (lf 4765294601) (lf 141303419347153) (lf 16913031292)) (node (lf 1351843) (lf 7584096337) (lf 3178785) (lf 1351843))) (node (node (lf 2483200005) (lf 12819243183) (lf 16980353237) (lf 3187075)) (node (lf 2951695242168969052168) (lf 1548475) (lf 893035) (lf 11274838056)) (node (lf 18143619751945) (lf 1925325) (lf 8523833403) (lf 138553498501216)) (node (lf 30239724216359) (lf 1080987069898653840) (lf 3195179) (lf 30239724216359))) (node (node (lf 4765048839) (lf 132503030849681) (lf 1843297) (lf 138548129792016)) (node (lf 5570224147) (lf 1432213954964701230) (lf 139104396091597) (lf 12080431156)) (node (lf 1794203) (lf 15906513101) (lf 69827176546366) (lf 16107110512)) (node (lf 468396903785332744) (lf 120960776315028) (lf 3309887) (lf 468396903785332744))) (node (node (lf 1677795333) (lf 33538661834773) (lf 1153045214564909264) (lf 138548666662936)) (node (lf 99516071190675) (lf 1630403) (lf 110620845065368920025317422) (lf 16912449590)) (node (lf 12819062927) (lf 14966989007) (lf 3326211) (lf 12819062927)) (node (lf 1433773) (lf 6241869851) (lf 3260747) (lf 1433773)))) (node (node (node (lf 1335429) (lf 8707709976289488437388) (lf 139103322218715) (lf 3178861)) (node (lf 13758505101) (lf 8254890043) (lf 7584161895) (lf 1335403)) (node (lf 1252030384766599174) (lf 43985163288584) (lf 9445818464107209818288) (lf 14227914836)) (node (lf 24741763391493) (lf 101553901350691461298487312) (lf 3326241) (lf 24741763391493))) (node (node (lf 11074084997) (lf 1450033) (lf 69825498701915) (lf 10939924496)) (node (lf 114908697059465) (lf 1548469) (lf 1941739) (lf 11275124776)) (node (lf 17593863929864) (lf 1794243) (lf 68727664902204) (lf 16107044966)) (node (lf 56627600613383) (lf 1744981) (lf 3326251) (lf 56627600613383))) (node (node (lf 13355786375) (lf 16174686381) (lf 53332555735073) (lf 92369177608216)) (node (lf 1220629) (lf 12752224432) (lf 16980484269) (lf 12080578612)) (node (lf 14832328853) (lf 13758931085) (lf 17249050865) (lf 1032312)) (node (lf 792726454291169416) (lf 14564253847) (lf 3227973) (lf 792726454291169416))) (node (node (lf 2751602697) (lf 29140413874196) (lf 15906414757) (lf 12080021539)) (node (lf 117110136283283) (lf 11953868503918561476612) (lf 1974385) (lf 15033172035)) (node (lf 122056126677134) (lf 16040845519) (lf 3227925) (lf 122056126677134)) (node (lf 1433763) (lf 4501428942933745877018) (lf 3162451) (lf 1433763)))) (node (node (node (lf 1597575) (lf 7449485359) (lf 16980353243) (lf 3342701)) (node (lf 11745239183) (lf 12819325083) (lf 7047274537) (lf 983075)) (node (lf 1253527) (lf 647245) (lf 811091) (lf 14228062292)) (node (lf 99517413531813) (lf 132506252353741) (lf 3309861) (lf 99517413531813))) (node (node (lf 13221666949) (lf 62125695639569) (lf 1576329145188302926) (lf 9664225296)) (node (lf 936845489248256136) (lf 2072765) (lf 68727060930605) (lf 11275272232)) (node (lf 118757524684948) (lf 5436448837) (lf 140754468831420) (lf 16107044971)) (node (lf 88858040197222780681601030) (lf 50583239802948) (lf 3309873) (lf 88858040197222780681601030))) (node (node (lf 7305658333200028598407) (lf 132503030800529) (lf 53332488618016) (lf 13087473688)) (node (lf 29138736029701) (lf 17181425840) (lf 69826572574823) (lf 1597494)) (node (lf 12684796045) (lf 5436465223) (lf 3162371) (lf 12684796045)) (node (lf 1044931881915957384) (lf 14564368537) (lf 3211591) (lf 1044931881915957384))) (node (node (lf 92918464454791) (lf 12617949332) (lf 15570862244) (lf 548899)) (node (lf 99516071190661) (lf 1630279) (lf 62129722499121) (lf 1925187)) (node (lf 53328528744465) (lf 6510223439) (lf 3227927) (lf 53328528744465)) (node (lf 1417261) (lf 1810525) (lf 3178845) (lf 1417261))))) (node (node (node (node (lf 155653) (lf 3020201997) (lf 68725987057749) (lf 3318163)) (node (lf 92919001391241) (lf 34088551858214) (lf 61029808136231) (lf 14228414548)) (node (lf 14295670933) (lf 13893165191) (lf 141303419363565) (lf 983107)) (node (lf 319523) (lf 7583965261) (lf 3244315) (lf 319523))) (node (node (lf 1409359877) (lf 7449600047) (lf 16980386013) (lf 3309935)) (node (lf 1187857) (lf 1423171021246464044) (lf 16175145129) (lf 1335422)) (node (lf 18143619768341) (lf 1695949) (lf 8389615707) (lf 15772418144)) (node (lf 12148056197) (lf 1008921229322190992) (lf 3309863) (lf 12148056197))) (node (node (lf 4764803079) (lf 132503030849705) (lf 15101321423) (lf 15771762704)) (node (lf 5570207763) (lf 69823216705591) (lf 16980517101) (lf 13087703092)) (node (lf 155037179535378) (lf 7315628109) (lf 69827243532351) (lf 16913358972)) (node (lf 26940786663461) (lf 121510599237781) (lf 3326269) (lf 26940786663461))) (node (node (lf 2751537159) (lf 3959873587) (lf 1013431976714764496) (lf 15771828248)) (node (lf 10182981044251920580612) (lf 680003) (lf 62129856700463) (lf 1925174)) (node (lf 120958896783500) (lf 7449862223) (lf 3260675) (lf 120958896783500)) (node (lf 483375) (lf 6376104027) (lf 3162443) (lf 483375)))) (node (node (node (lf 286739) (lf 15906218149) (lf 12839492374438441861196) (lf 3228003)) (node (lf 9731940485) (lf 1531963) (lf 495453140528185382) (lf 1335398)) (node (lf 30238247673875) (lf 5436399625) (lf 9445818464107210014928) (lf 1032259)) (node (lf 1368227) (lf 6510223377) (lf 3211553) (lf 1368227))) (node (node (lf 4630683653) (lf 12819226767) (lf 16980353229) (lf 3219847)) (node (lf 2951695242168969035784) (lf 16980091067) (lf 909419) (lf 13087604776)) (node (lf 17593863946260) (lf 1695939) (lf 2072701) (lf 15033417824)) (node (lf 56628003282983) (lf 6107603027) (lf 3244331) (lf 56628003282983))) (node (node (lf 9597689991) (lf 11879686313) (lf 53332690051153) (lf 9664708624)) (node (lf 10403094675) (lf 1564859) (lf 139104396091565) (lf 12080472116)) (node (lf 12550627475) (lf 14027432077) (lf 69827176415294) (lf 138554572243056)) (node (lf 468400752277372936) (lf 118761551593620) (lf 3326271) (lf 468400752277372936))) (node (node (lf 2751537157) (lf 33538661720085) (lf 1153045214430691536) (lf 10201579544)) (node (lf 117108257235091) (lf 1613893) (lf 132507191861423) (lf 1032246)) (node (lf 14966841499) (lf 14027448463) (lf 3350935) (lf 14966841499)) (node (lf 1417379) (lf 6376087635) (lf 3293515) (lf 1417379)))) (node (node (node (lf 1597573) (lf 1433647) (lf 15101305051) (lf 3195245)) (node (lf 13758734477) (lf 8254906427) (lf 62129454243881) (lf 1925283)) (node (lf 10268893331) (lf 57179302821896) (lf 1007715) (lf 14227955796)) (node (lf 29139809902597) (lf 132506252353743) (lf 3178789) (lf 29139809902597))) (node (node (lf 13221568645) (lf 62125695688745) (lf 69825498701903) (lf 92368640737296)) (node (lf 792713258540826760) (lf 16980091061) (lf 1958123) (lf 11275165736)) (node (lf 119307280490633) (lf 1925339) (lf 68727664771132) (lf 983142)) (node (lf 30239724199943) (lf 51132995625029) (lf 3178801) (lf 30239724199943))) (node (node (lf 11208351879) (lf 132503030833297) (lf 53332622934096) (lf 98966247473176)) (node (lf 29138736029715) (lf 140750240579760) (lf 139104127393965) (lf 138550545711156)) (node (lf 12684845197) (lf 14832738445) (lf 17249050849) (lf 16912466044)) (node (lf 1044931881915957412) (lf 1777815) (lf 3293509) (lf 1044931881915957412))) (node (node (lf 2751668233) (lf 32988905898004) (lf 15839592644) (lf 12080930868)) (node (lf 10268876933) (lf 14295867589) (lf 62129856946257) (lf 15033983072)) (node (lf 122058542629014) (lf 14966972559) (lf 3277077) (lf 122058542629014)) (node (lf 1532079) (lf 14967087323) (lf 3227987) (lf 1532079)))) (node (node (node (lf 1335443) (lf 4228243495) (lf 123709890928845) (lf 3211631)) (node (lf 13892722831) (lf 104466222637210) (lf 8121098345) (lf 1335416)) (node (lf 10268893319) (lf 745549) (lf 811059) (lf 138552693194836)) (node (lf 11611218085) (lf 123709085556881) (lf 3326245) (lf 11611218085))) (node (node (lf 13221798021) (lf 11215841098488869093392) (lf 15101321435) (lf 13087408144)) (node (lf 936845489248239752) (lf 12685058221) (lf 62129722466349) (lf 138549740404776)) (node (lf 118757524684936) (lf 6241787981) (lf 140754468700348) (lf 16108052592)) (node (lf 88859811084653856798556166) (lf 50583239802900) (lf 3326257) (lf 88859811084653856798556166))) (node (node (lf 1122313) (lf 16174686353) (lf 123709890961617) (lf 116558433779736)) (node (lf 46730922074117) (lf 17181409456) (lf 62129856897103) (lf 14227767350)) (node (lf 14832279693) (lf 6376005711) (lf 3187075) (lf 14832279693)) (node (lf 1044931881915941000) (lf 15101272217) (lf 3227975) (lf 1044931881915941000))) (node (node (lf 92919001325703) (lf 12148048020) (lf 15839297700) (lf 1597475)) (node (lf 117108257235077) (lf 6912860231) (lf 508967238281003088) (lf 1597547)) (node (lf 158331889188880) (lf 7583965263) (lf 3277079) (lf 158331889188880)) (node (lf 3288703013) (lf 53332555817045) (lf 3277149) (lf 3288703013))))) (node (node (node (node (lf 155655) (lf 7315234853) (lf 68725987057741) (lf 3342687)) (node (lf 684626317392527492) (lf 34088551858198) (lf 495453140528414790) (lf 15033172003)) (node (lf 117110136283269) (lf 113263053914246) (lf 141303419347177) (lf 1597560)) (node (lf 417827) (lf 5436448785) (lf 3293467) (lf 417827))) (node (node (lf 2483101701) (lf 4058562945784431820814) (lf 139103053717709) (lf 3342703)) (node (lf 26940249612297) (lf 1423205656064114732) (lf 16108036264) (lf 98967321215016)) (node (lf 13745439023113) (lf 1679555) (lf 8389615675) (lf 131956428636256)) (node (lf 6641602578041397330052) (lf 1080978823360118928) (lf 3326247) (lf 6641602578041397330052))) (node (node (lf 2617434119) (lf 11879702673) (lf 1827035) (lf 131951059927056)) (node (lf 1812127763) (lf 69823216672815) (lf 16175177933) (lf 116560312827956)) (node (lf 1269907) (lf 14027432133) (lf 69826438225983) (lf 1032299)) (node (lf 22542605918217) (lf 119311307415701) (lf 3211583) (lf 22542605918217))) (node (node (lf 1140924421) (lf 3691405331) (lf 1153045214564942040) (lf 131951596797976)) (node (lf 10182981059645083369476) (lf 811075) (lf 69826438291535) (lf 16107044918)) (node (lf 120958896734348) (lf 7449731087) (lf 3293443) (lf 120958896734348)) (node (lf 483363) (lf 6241869907) (lf 3195211) (lf 483363)))) (node (node (node (lf 9518817198302440767492) (lf 12684992653) (lf 12839492372788973043788) (lf 3309923)) (node (lf 95117487743109) (lf 4228358203) (lf 1908841) (lf 876579)) (node (lf 30238247673863) (lf 5436383241) (lf 9445818464107210014896) (lf 1597566)) (node (lf 1351717) (lf 7583965201) (lf 3244321) (lf 1351717))) (node (node (lf 4630814725) (lf 16040583343) (lf 9298167940976811344076) (lf 83572547584016)) (node (lf 79724190736521) (lf 16980091067) (lf 876643) (lf 116559507521576)) (node (lf 13745371906056) (lf 1794255) (lf 68726792364093) (lf 876646)) (node (lf 30239321546759) (lf 5704933395) (lf 3260715) (lf 30239321546759))) (node (node (lf 10134560903) (lf 97318390276241) (lf 53332690051105) (lf 10200834072)) (node (lf 10403111059) (lf 1564847) (lf 132507057627309) (lf 15772057652)) (node (lf 10403094669) (lf 14832738501) (lf 69826371108926) (lf 16107159664)) (node (lf 468400752277356552) (lf 120960574849172) (lf 3350935) (lf 468400752277356552))) (node (node (lf 22541666230281) (lf 32988906012708) (lf 13060772241828601151522) (lf 11274616867)) (node (lf 12147925139) (lf 5704884293) (lf 131957436268718) (lf 14227767363)) (node (lf 12819030159) (lf 16040714439) (lf 3211529) (lf 12819030159)) (node (lf 1532077) (lf 8255168603) (lf 3342667) (lf 1532077)))) (node (node (node (lf 1204359) (lf 3288719399) (lf 139103053766869) (lf 3244397)) (node (lf 918828891648401540) (lf 4501284810151336230938) (lf 8121032807) (lf 16107044899)) (node (lf 10268893331) (lf 57179973926920) (lf 1007699) (lf 15772319828)) (node (lf 10773096719422698307588) (lf 123709085573265) (lf 3195173) (lf 10773096719422698307588))) (node (node (lf 13221601413) (lf 26941055115281) (lf 1576312652513886286) (lf 98965710602256)) (node (lf 936828446616682632) (lf 1548461) (lf 1941613) (lf 15771959336)) (node (lf 84122707067016) (lf 1053962173398220994) (lf 68726725247036) (lf 16912449638)) (node (lf 56628540203047) (lf 46734814781461) (lf 3211569) (lf 56628540203047))) (node (node (lf 13355835527) (lf 11879653521) (lf 53332622934048) (lf 10200989720)) (node (lf 46730922074131) (lf 17181425852) (lf 9298240007368015970476) (lf 12080627764)) (node (lf 14832328845) (lf 8707854109071898083468) (lf 17248952545) (lf 14832328845)) (node (lf 8560081976655523119240) (lf 122060287819926) (lf 3342661) (lf 8560081976655523119240))) (node (node (lf 79790579942186610048679940) (lf 103366241058964) (lf 15839592612) (lf 442403)) (node (lf 12147957909) (lf 14295801989) (lf 62129856946225) (lf 835651)) (node (lf 122058542629006) (lf 8781650092566125265038) (lf 3162391) (lf 122058542629006)) (node (lf 1925295) (lf 14832853147) (lf 3277139) (lf 1925295)))) (node (node (node (lf 1597587) (lf 3154436111) (lf 139103322218709) (lf 3244399)) (node (lf 11745222791) (lf 1548349) (lf 66528037642281) (lf 16912449571)) (node (lf 1237139) (lf 745551) (lf 679987) (lf 14228111444)) (node (lf 99517145063557) (lf 132505178579089) (lf 3162407) (lf 99517145063557))) (node (node (lf 1105927) (lf 11216124826914795126800) (lf 15101321435) (lf 116557896908816)) (node (lf 1204243) (lf 16980091061) (lf 13429788193594314408012) (lf 11275321384)) (node (lf 118757524668552) (lf 7315529805) (lf 139104060407996) (lf 983147)) (node (lf 96218610196615) (lf 46734747664404) (lf 3178813) (lf 96218610196615))) (node (node (lf 1140924423) (lf 3691421747) (lf 141302345474257) (lf 123155503644696)) (node (lf 46732801155093) (lf 1597507) (lf 62129856897071) (lf 15033172022)) (node (lf 103364428988556) (lf 7449747535) (lf 3195139) (lf 103364428988556)) (node (lf 385069) (lf 123709622493337) (lf 3260743) (lf 385069))) (node (node (lf 84122371432581) (lf 103366241058964) (lf 61029808365639) (lf 1335363)) (node (lf 117110136316053) (lf 5302181895) (lf 508967238281003056) (lf 1925315)) (node (lf 158336117121040) (lf 62128917192783) (lf 3293463) (lf 158336117121040)) (node (lf 4094042157) (lf 68725987057755) (lf 3211615) (lf 4094042157))))) (node (node (node (node (lf 286727) (lf 7315365933) (lf 68725718556749) (lf 3162467)) (node (lf 756688309476966532) (lf 30239925518358) (lf 495453140528414758) (lf 15033720928)) (node (lf 7822230218758660702340) (lf 5436399685) (lf 132507057856721) (lf 16912449603)) (node (lf 811043) (lf 62128917192781) (lf 3326235) (lf 811043))) (node (node (lf 4630585349) (lf 11879702695) (lf 14832804045) (lf 3252619)) (node (lf 44533509529617) (lf 12685107381) (lf 1925227) (lf 11274731560)) (node (lf 18143619768329) (lf 1794253) (lf 8523833435) (lf 15033368672)) (node (lf 1368103) (lf 1080987069898670224) (lf 3162411) (lf 1368103))) (node (node (lf 4764917767) (lf 16174686383) (lf 1827023) (lf 9664659472)) (node (lf 3422740499) (lf 1432179320012849198) (lf 16175177901) (lf 123157382692916)) (node (lf 1532059) (lf 14832771277) (lf 69827176546398) (lf 1925246)) (node (lf 468400752277372964) (lf 120960776315076) (lf 3277119) (lf 468400752277372964))) (node (node (lf 22541666164741) (lf 1482805) (lf 1153045214564942032) (lf 10201530392)) (node (lf 10268876947) (lf 1614019) (lf 69826438291503) (lf 983094)) (node (lf 10403111055) (lf 14027448519) (lf 3318163) (lf 10403111055)) (node (lf 10994736881380318609442) (lf 8255152219) (lf 3244363) (lf 10994736881380318609442)))) (node (node (node (lf 1106053) (lf 15906349229) (lf 123709890978005) (lf 3342691)) (node (lf 11611021453) (lf 4094124083) (lf 66528037642343) (lf 1925155)) (node (lf 1252013892092182534) (lf 57179973926980) (lf 8892402629997261095088) (lf 123159530176596)) (node (lf 29140078370853) (lf 62128917192721) (lf 3293473) (lf 29140078370853))) (node (node (lf 10000343173) (lf 8781505959783715618958) (lf 1826911) (lf 9663963152)) (node (lf 114908697059469) (lf 12685058221) (lf 1007723) (lf 123156577386536)) (node (lf 17593863946248) (lf 1925327) (lf 68727664902236) (lf 1925222)) (node (lf 56628540153895) (lf 12470404363979179180050) (lf 3309867) (lf 56628540153895))) (node (node (lf 11208302727) (lf 11879686289) (lf 53332689952801) (lf 10939990040)) (node (lf 84672462880915) (lf 17248542897) (lf 16980484301) (lf 131953475846196)) (node (lf 12684845205) (lf 15906480325) (lf 141304224686305) (lf 16912449656)) (node (lf 128104447385737) (lf 1827033) (lf 3178821) (lf 128104447385737))) (node (node (lf 1677860873) (lf 32988906012692) (lf 15637979301) (lf 11275624488)) (node (lf 14295408787) (lf 5704818693) (lf 131407344681134) (lf 14228676692)) (node (lf 104463940632718) (lf 13893165199) (lf 3178773) (lf 104463940632718)) (node (lf 1925293) (lf 6376087579) (lf 3178833) (lf 1925293)))) (node (node (node (lf 1335431) (lf 4228259887) (lf 14832853205) (lf 3309933)) (node (lf 9731956871) (lf 12819341499) (lf 66527500754985) (lf 16107462768)) (node (lf 10268893319) (lf 57179973910536) (lf 1007667) (lf 131955623329876)) (node (lf 10773132750418740527108) (lf 132505178595473) (lf 3227941) (lf 10773132750418740527108))) (node (node (lf 11074183301) (lf 62125695672361) (lf 12913288357932669026382) (lf 9664118800)) (node (lf 936845489248256140) (lf 16980091053) (lf 68727060930637) (lf 131952670539816)) (node (lf 972861642219094152) (lf 1679437) (lf 140754468831452) (lf 1032294)) (node (lf 56628540137479) (lf 51132995510293) (lf 3244337) (lf 56628540137479))) (node (node (lf 13355901063) (lf 16174686377) (lf 53332622835744) (lf 10201096216)) (node (lf 46732801122323) (lf 140750240579760) (lf 1957999) (lf 548918)) (node (lf 14832607387) (lf 1695823) (lf 141304157569248) (lf 14832607387)) (node (lf 1044928033423917192) (lf 15101272277) (lf 3162439) (lf 1044928033423917192))) (node (node (lf 84122371432583) (lf 12617949348) (lf 129757942939812) (lf 1335350)) (node (lf 14295441557) (lf 954875284410613892) (lf 62129856716849) (lf 1597542)) (node (lf 122058542596238) (lf 1712209) (lf 3211543) (lf 122058542596238)) (node (lf 1053944579064430754) (lf 122060556427418) (lf 3342675) (lf 1053944579064430754)))) (node (node (node (lf 873787397950718084) (lf 7449468967) (lf 15101305045) (lf 3260783)) (node (lf 13892706439) (lf 68723570860085) (lf 7584161833) (lf 16912769148)) (node (lf 1237127) (lf 876635) (lf 67076786634802) (lf 15033221216)) (node (lf 12148088997) (lf 132506252353681) (lf 3211559) (lf 12148088997))) (node (node (lf 1543577607) (lf 11879702697) (lf 15101321423) (lf 123154966773776)) (node (lf 1543675923) (lf 16980091053) (lf 13429734148749316948012) (lf 12080037940)) (node (lf 1269787) (lf 6241755205) (lf 1153060608667254972) (lf 1925240)) (node (lf 95668720124038) (lf 50583239688212) (lf 3244349) (lf 95668720124038))) (node (node (lf 22541666164743) (lf 3959857203) (lf 141302345441489) (lf 10201382936)) (node (lf 46732801122309) (lf 565315) (lf 69826572574799) (lf 835638)) (node (lf 120956615032972) (lf 6375989319) (lf 3227907) (lf 120956615032972)) (node (lf 368675) (lf 123159866671256) (lf 3293511) (lf 368675))) (node (node (lf 92918464454789) (lf 30239992635415) (lf 61029808365607) (lf 1597603)) (node (lf 12147925125) (lf 6912794631) (lf 508967238012370992) (lf 16107044931)) (node (lf 1335331) (lf 53331750412305) (lf 3326231) (lf 1335331)) (node (lf 7315267629) (lf 68725718605909) (lf 3244383) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4aa3aac4290a79 0x67413a475781ba 0x14842a5475981fe 0x14bc28a83b88eb7) (w 0x1d7e28a854a8ebb 0x9ba3b0c3510129 0x1d9612e876381ba 0xa1a3b3c2b104f1)) (q (w 0xa0a3b4c4890a36 0x6540f382c50352 0x156c2b085930b56 0x1dae00685590abe) (w 0x14da3b6c4d90a91 0x1bc097476f8986 0x1dce28b82848ee3 0x1dd6221843d0669))) (q (q (w 0x1b4a3bbc25d0509 0x1dee36787798986 0x1df616582cd03ed 0x17923bfc0fd0791) (w 0x123c27f47818c56 0x1e1626184728f07 0x43a2c0c62b0b01 0x92c0fb47878aee)) (q (w 0x88410e82828f13 0x88612b82da843b 0x14f23c5c25d04e1 0x1e3e1fc878d896a) (w 0x15f23c8c4c30a7d 0x180c2f545678ace 0x15f60f383210b5e 0x14ea3c9c19904e9)))) (q (q (q (w 0x15ac2d847958566 0x189c2bc45b183ce 0x3d407b86c48af3 0x1e6621483c88f2f) (w 0x7a2bfc56b0afd 0x14fa382c69b0e0a 0x7a3cdc42b0992 0x100c334479d828a)) (q (w 0x67c12b81da8f3f 0x1e8e22083d48f43 0x79a3d2c5270a95 0x13642a645af8b5e) (w 0x1ea60a481708f4f 0x11d23d5c2b905b5 0x148429947ad896a 0x1ec6079813c8f5f))) (q (q (w 0x9ba3d9c14d0165 0x1e0430d47b58a3a 0xa0a3dbc4e90642 0x4240bb47b984ba) (w 0x18b6038862c8f77 0x16ac3dec6270abd 0x173c17847bf801a 0x1f0619085e30ab6)) (q (w 0x11cc23c820b09a9 0x1f161fc83cc8f87 0xc8400687bd0bcd 0x1f1e01681c88f7b) (w 0xfda3e4c25d04d9 0x10641fb47cb8292 0xafc0fb47cd8292 0x67c23a42ad855a))))) (q (q (q (q (w 0x15a62b585688f9f 0x3061dd80c10281 0x114a2b5c5210a5d 0x145c14147d18712) (w 0x1f5620187ae8fa7 0x11623ebc38908ad 0xe2418a47d98712 0x1f7603987db893e)) (q (w 0x14c23efc25d050d 0x127c0e547e18972 0xb6415a877c8fc7 0xe3c22b47e585b6) (w 0x15842af800c8fcf 0x9c428e83ba8abf 0x1fa60bc84588ac3 0x14ba3f5c06d025d))) (q (q (w 0x184425f47ed8682 0x1fbe19085e30ab6 0x1e2a3f8c14702c5 0x1efc0f347f381ba) (w 0x1fd603983148f7f 0x15823f4c3890fd1 0x97413747f781ba 0x1fee1c4830e8ff3)) (q (w 0xa0a2d5c5ab03cd 0x145429747fd8a36 0x179c19047ff8776 0xaec15381f68bcf) (w 0x200e28a85329003 0x37413848058772 0x20260478210900f 0x18ca405c4d10a79)))) (q (q (q (w 0x152a406c07300de 0x10041dc480f8a2e 0x156c2ac800c9023 0x156e14e82d08ab3) (w 0x1152409c42f08a9 0x61440348158806 0x43409748178302 0x206e2e282c69033)) (q (w 0x4c240ec1490669 0x5140b0481f81b2 0x208e04780b69043 0x209613785170a65) (w 0x5940b0808b0f39 0x2da1e2c3c50782 0xe2c22b479d84a6 0x9bc06883cc904f))) (q (q (w 0x20ae0a280ce9053 0x582416c07d0169 0x5140b7482f8292 0x12e415085309063) (w 0x20d602d81349067 0x1e042fe48378212 0x20b23c0c4390642 0x5140b8482d8116)) (q (w 0x20ee20184589073 0x5dc0b9836f1039 0x1f8a3bac2e90eea 0xd9c23147e380e6) (w 0x20f603981ca903b 0x4b241fc38d0a01 0x914400484180e6 0xc52421c2d905aa)))))) (q (q (q (q (q (w 0x13642a34845871a 0xacc3a18800908f 0xaa415a81f69093 0x2136175847a9097) (w 0x213e27284e70af9 0x1212428c1af0915 0xc1c1dc48538a26 0x21562908546860f)) (q (w 0xb5416d82510ef9 0x2166220846890af 0x216e1c9843f08d1 0x217621d841308c9) (w 0x4e242fc46f0795 0xc5a430c13b005e 0x89c16c4863871a 0x219615788010efa))) (q (q (w 0xb5416d824f0ef9 0x91404c822e90cf 0xabc40088650efa 0x51c14d422f90ce) (w 0x219625a847a855f 0x1c42434c4c30a71 0xf2a435c71709b2 0x136442a486d81fa)) (q (w 0x21c6175831690df 0xc5a2b4c5690019 0xb0416a487380e2 0x8e43254875853a) (w 0x68c13a48778e9a 0x21ee04b80b890f3 0x21f61c684d909fd 0xb6243fc4d909f9)))) (q (q (q (w 0x10741e448818efa 0x221601983ca9107 0x9e2443c5210a91 0xd43b048898566) (w 0x13be25984ee8ec3 0xc12276c4b309d9 0xb9c17b430585d2 0x6fe0c581be85ef)) (q (w 0x69226ac4b109a9 0xf6443641a58312 0x222e07a876690db 0x130225ec4a90979) (w 0x12a425f44c18952 0x6e60c181b8897f 0xeba0ddc1830375 0xb7c17843af85c6))) (q (q (w 0xc06170830085e3 0x11b2274c4ab09d1 0x6040ca446d895a 0x65e0c08196832b) (w 0xf12427c4ab109d 0x124443e43c585ce 0x1dae0c0876a90fb 0x322b2c5650019)) (q (w 0x158c006455d8aba 0x158e2d381e6801b 0x79a2d3c5a903cd 0x178c19041e78b5a) (w 0x16b62f283208b53 0xc822f1c5e90641 0x17b419045e58bd6 0x17a62f983ae8643))))) (q (q (q (q (w 0xeba2f5c5f5075d 0x17c41d745ed8bee 0x17c6305846c875f 0x11b22f9c60f08d9) (w 0x183423645f58c12 0x11b6303846c8bef 0x16722bac6290ae9 0x18a42eb459d8c52)) (q (w 0x158e31485628baf 0xeba2d4c6290b51 0x18a423643af8c52 0x1656315859488db) (w 0x1572303c62b0c25 0x18ac2d3455d8c56 0x16b631585ac8b4f 0x15c22fac62b0be9))) (q (q (w 0x189c2cb45718c4e 0x168631385a08b2f 0x176a2e8c6270ba1 0x189c2f445db8c4e) (w 0x17c631385f08bd3 0x1772304c6210c3d 0x188400645dd8c42 0x79e31081e6801b)) (q (w 0x16122f1c6210bc5 0x180c2c745858c06 0x174e30185d28b1f 0x18022efc6030bbd) (w 0x180c2b246018c06 0x179630185e48acb 0x166a2e5c5cd0b95 0x17342c3459b8b9a)))) (q (q (q (w 0x16962e685a48b0f 0x16422e1c5cd0b85 0x17342dd45918b9a 0x173637e801e8b77) (w 0x7a195c32b003d 0x19ec00f42e785ce 0x182e37d801e8c07 0x7a16ec2dd003d)) (q (w 0xc9400f42e985d2 0xcc6198801e864b 0x7a306c6ab003d 0x1c2400f460f8dde) (w 0x187e386801e8c27 0x7a310c701003d 0x1bdc00f46278db2 0x18ae32c801e8c53))) (q (q (w 0x7a32cc6f3003d 0x18ec00f467b8d86 0x7600e8334803f 0xcd231dc67f0669) (w 0x6419a40138026 0xcd6349863a8033 0x180a2e6c6930b99 0x1a44305460382fe)) (q (w 0xb7633e82dc8c17 0x17da2f9c1870be5 0x61c23645f7830e 0x17d60c385f488db) (w 0x18322f8c1870be1 0x1a0c307460d8cde 0x184e34f86128c1f 0x188230fc6a30c3d))))))) (q (q (q (q (q (q (w 0x19dc31346218d2e 0x18a634586288c4f 0x1962315c64f0c55 0x19cc33d463b8d0e) (w 0x7e318801e8cb3 0x64c130825f0f7d 0x1c12318c27304de 0x1cfc0098019003a)) (q (w 0x3ac07d860c8cf7 0x1b3c26c86c88cff 0x6760ce827a8d27 0x1522355c49b107d) (w 0xeac3de46c389ae 0xe2418b46d9875a 0x6ac0d887be8ddf 0x93c12281f68de7))) (q (q (w 0x1bee085855e8def 0x2da37ec2c105a1 0x10c43d2470186ee 0xdf41c383208e13) (w 0x1c36076860e86fb 0x1402062c0c50285 0x72a3c7c4590f1e 0x13f23d2c12f0502)) (q (w 0x71a3dec4a90956 0x1f323dfc1830302 0x47406747cd888a 0x22360768145107f) (w 0x1a6c39f86f70c8d 0x444006857a911f 0x224e09182849123 0x130244ac0d104f9)))) (q (q (q (w 0xa1244bc5e50c2e 0xef244cc10b04ca 0xfec1dc489b81a2 0xfec2188454913b) (w 0x228601683be913f 0x228e1dd851d0509 0x15ca452c09702ed 0x6bc24448a7801a)) (q (w 0x3c408282dc9153 0x111c222867a81e3 0x22ae3c684fa820b 0x137c29484010af9) (w 0x1c242a6854b08a6 0x4c00c861e915b 0x12d427d48af8e8e 0x22ce26c84849163))) (q (q (w 0x2ca452c11f1149 0x22de04b88b5811e 0x13ea1c3c38708b1 0x1bea45cc4a90956) (w 0x1cc09746fb821a 0x1f1606887c49177 0xc0245ec4d909f5 0x14c43a048bf835a)) (q (w 0xa8a460c4a9095e 0x79c2e348c38b7a 0xb5a462c28d0592 0x12bc29748c78582) (w 0x232e131851e9193 0x14ca466c44707a9 0x47c38248cf8a4a 0x8642a448d1823a))))) (q (q (q (q (w 0xb7c1dc48d3842e 0x8642a648d585c6 0x1df416b48d7842e 0x236e17c831491b3) (w 0x85c10a87d311a5 0x8f42b185b28fa7 0x17be2d485ee91bb 0x237e13182c30505)) (q (w 0x147a470c51b0911 0x85c14148e3851e 0x232625488c891cb 0x239e0c181810391) (w 0x16e2474c1fd0a69 0x229c07245b98ba6 0x23ae0238488914f 0x23b603380db0261))) (q (q (w 0x2362475c04511d5 0x72246cc6a30e8e 0x154437248ef80e6 0x35420648f18dd2) (w 0x179c2f1855f0bf6 0x23d6163854891e7 0x23de38385510dfd 0x23e625784ab0a8d)) (q (w 0x1d3247dc5290a95 0x151a47ec7530aa2 0x23fe219845706ba 0xb9a480c0bf114d) (w 0x1cc09849038076 0x241e1c58316920b 0x722484c05f1031 0x12fc297490b8052)))) (q (q (q (w 0x23a60ff88e8921b 0x2122487c2eb0799 0xf32424c2b30d3e 0x62448149118206) (w 0xbe421783d49207 0x152a48ac1091227 0x96c3a649178866 0x14a42a449198c96)) (q (w 0x26c1cb80b69237 0xce419e875c923b 0x248610387ee923f 0xee2491c5230a65) (w 0x106433d49258756 0x4141ea49278856 0x6bc0e4492991a2 0x24b612d82d69257))) (q (q (w 0x2da497c2f907a9 0x6448149318116 0x10cc21885e49267 0x10cc21885e6926b) (w 0x22761d5889c926f 0x22be3a3801d115d 0x200249cc3670741 0x219c1178843045a)) (q (w 0x94412381f6845f 0x24ee0c482769087 0x1ba249ec5d90601 0x8bc31e493f8806) (w 0xb6a4a0c6830e2a 0x148c297494384b6 0x251e0a4815c928b 0x2da4a4c09102c9)))))) (q (q (q (q (q (w 0x2ca4a5c2490132 0x1bc483494d812e 0xc3c1af8456929f 0x2354376495186f2) (w 0x25560db828692a7 0x16bc2d585650df6 0xb8416f830e92af 0x209e0bc882692b3)) (q (w 0x5cc0b8822b0141 0x56e0ad80b492b7 0x5ba4aec4d10a71 0x10bc229495f8132) (w 0x258e175886492c3 0x12124b2c1170275 0x1ac24b3c4db05f6 0x13409e4969892a))) (q (q (w 0x68423a496b8272 0x126c35b496d898e 0x3cc03e813492df 0x25ce076860c92e3) (w 0xaa615486f70fc9 0x179a4bac23109f9 0xaa443349778b2e 0x25e637b82d08553)) (q (w 0x218a4bdc3d70791 0x1bc422497d80de 0x25ce07f8972908b 0x25fe1f183eb0775) (w 0x26060c181850505 0xe7c188806f0c71 0x260e16f82e106ee 0xb7c17180dd0779)))) (q (q (q (w 0x261e2a88790930b 0x1554220898308cd 0x261c38384030de2 0x1bfc4a983f90562) (w 0x26264c286c10762 0x154c38585210e0d 0xe41e4498b88ca 0x100c46a498d878e)) (q (w 0x264615c853a931f 0xb724c9c3bd0dd9 0x97428f49958196 0x26524cbc2e505c6) (w 0x262c28f499581f6 0x1bfa4c5c2e505c6 0x126c02d86a90f42 0xc3c188848d0942))) (q (q (w 0x1fea3d0c2df05c2 0x266616f82e10936 0x266e38388f71321 0xb724cec5210e15) (w 0x119a4cfc0cb0202 0x12544ac49a1873e 0x26964cc86fe9347 0x232a4d3c19f04e9)) (q (w 0xddc23149a98522 0x207621f881c9357 0x20418984a10d51 0x26b616f82e100b6) (w 0xe4c00e801305b9 0x26c61fc88d4935f 0x107c37649b38dda 0x20c31c49b19362))))) (q (q (q (q (w 0xc44250838b0d52 0x16c1ee86f10626 0xb7c17081350272 0x46443040cd819a) (w 0x265406682dd07b2 0x26b409b40cd9366 0x1284189431185ba 0x26d616f82e1135b)) (q (w 0x266a4dbc2b90a7d 0x1bc44c789b99332 0x26ee1ec86ed07b6 0xf224dec55508cd) (w 0xc424cac9bb132a 0xb844544311828a 0x46418848a985ca 0x1bb444d80cd1376))) (q (q (w 0x33416f82e3132a 0xc461cc89ae819b 0x1aa44cac0731369 0x32c07f82dc935f) (w 0xadc29c47678ece 0x27062cb8194937f 0xf241eb89b90de1 0x1bb42958429133e)) (q (w 0x267428f499f930a 0x267c38382e505c6 0x195c3b386c104ba 0xf2a066c6d7019a) (w 0x22a23b3c3c9069a 0x263c37848a98932 0x26e64c786ec933f 0x1c0a188c6f90621)))) (q (q (q (w 0x108423240cd819a 0x271618183d49387 0x11d2454c8a90d51 0xb8c44d49c78986) (w 0x1f9a4e4c6ed05be 0x1e443d47e782f2 0x1e841bb838b0c72 0x148428f825d0d82)) (q (w 0x1bfc47b82570e16 0xb8c4ca89990d52 0x33432b887b85ca 0x1e624e5c6d70e06) (w 0x4da3ccc3d901ee 0x226e16f82e31136 0x2736295899911ed 0x273e1ec80fd0271))) (q (q (w 0x26e24e8c77d05a1 0x14844cb86c1139e 0x46c38189cd0e0e 0x1b5c06689cb0e16) (w 0x14843cc87069373 0x46c4e786c1132e 0x1dbc38349cb8e16 0x1bfc46a898f07f2)) (q (w 0x3344e586ed1332 0x23564dc86d70e06 0x8bc31c838b0f41 0x266a31cc6f90cfa) (w 0x267438389990852 0x18e436047a1932e 0x26644c446398f42 0x235432b86390dda)))))))) (q (q (q (q (q (q (q (w 0x18e636b87031372 0x26aa3d0c09f02ed 0x125400c89590836 0xf5c1ea83030dea) (w 0x235608f84410df2 0x118c1bb89a30de9 0x256424d86fe931f 0x1bb24acc3771306)) (q (w 0x226e09b889b01ee 0x16c03d89b50d51 0x266e08d889b1307 0xf761ee89b31375) (w 0x226e4c1811b1136 0x263a4c1c4d9110d 0x52422088d51366 0x1c0c06686390de2))) (q (q (w 0x263e15889a691ab 0x26141de86c101a2 0x26541eb86a90dda 0x1c0c32b82df05c6) (w 0x18e4378889b11aa 0x582066c0cd0e06 0x40c4c946398562 0x18e4360489b81a2)) (q (w 0xef44c283f901a2 0x1bb416f82e312a6 0x235606683d70c73 0xf7646a83dd0cad) (w 0xc4246ac55508d5 0x256446a43118032 0xe4c21e831092a7 0x1be423584650732)))) (q (q (q (w 0x68c3bf82f68623 0xe64284847508e6 0x254c32b831111aa 0x22a437a431187ba) (w 0xc4636b83110946 0x33e08a80e9019d 0x2712188c9b10621 0x107c1e446f58236)) (q (w 0xf7406686390eff 0xc4c02d813c8c73 0xf7424d82df05c2 0x18e432b83110dfe) (w 0x18e62a987948623 0xc423cac99b05b9 0xc4616f82e31136 0x1c1c44dc99d132d))) (q (q (w 0x1b0406681610572 0x26c436b83111392 0x974220898a9153 0x1b0436b83dd083e) (w 0x13fa188c8a90622 0x83c26a43dd871a 0x135620983f6841f 0x4e2188c3110e05)) (q (w 0x24405d48a981ea 0x267a4a9c39d11ab 0x13c44c449598622 0x23dc15c8868930b) (w 0x26ba4c4c4f10e0e 0x265c36082b10442 0x1c0c4c4870b0a42 0x21ec36b42218dae))))) (q (q (q (q (w 0x21ee38183110de2 0xb744ca819d0d51 0x1b0443d80f1107e 0x8843858521132e) (w 0x1c0c36b80cd1312 0x1fe2078c9850dda 0x3c44d2419d81a2 0x3c638183110de2)) (q (w 0x10a4383889b0dad 0x1c0c17a87948443 0x21b406680cf07b2 0x1b04066c0f10cae) (w 0xee437640cf8442 0xb7c17183f9019e 0x256406686ec819f 0x226c36040cd8e0e))) (q (q (w 0x33638386d7019a 0x14ac06788f70a6d 0x266406686ff0986 0x33618886f10e06) (w 0x4d2067c0f70795 0xb8445940f181a2 0x10741e3422185ca 0x195e07e827a8623)) (q (w 0x9ea36bc0f70271 0x1212378c19f01d2 0x52c14d4795892a 0x4c00e860e8297) (w 0x183a14dc7150032 0x9da41fc0e701e6 0x8fc3c4487b833e 0xd0c1f183208f13)))) (q (q (q (w 0xb0c162857c9137 0x23de01d81a49167 0x259a4acc10304f5 0x154429f49678922) (w 0xab429e49858572 0x35c06f85689313 0x201620188049317 0x264e24a849b0e61)) (q (w 0x1c5a4cac29703ed 0x7424cdc0dd0852 0xf2a4cec037005e 0xa84299499f81d6) (w 0x9b410285349347 0x1cc47349a58542 0x26c61758476935f 0x61c0c184d9090d))) (q (q (w 0x26d61fc87ae9367 0x4d24dcc2bd04ed 0x1b409849bb81ea 0x6140c18286938b) (w 0x6400e86029393 0xb044c046038026 0x27361a0830e9397 0xb424e7c5e30bd5)) (q (w 0x27563df89d38462 0x180a4ebc34f05ed 0x180e3478445088e 0x239a4ecc497090d) (w 0x6140c18287106e 0x263a41bc0f50cea 0xa9c43d498f81fa 0x276e15882d090f7)))))) (q (q (q (q (q (w 0x21ec3c486751396 0x275243dc68f02fe 0x275634c8689092e 0x2cc05c834b0c05) (w 0x1b4317809902ee 0x1efc473823100b6 0x27244ea81091002 0x125c33a868f02fe)) (q (w 0x21ec33686990d12 0x19b424b883682ff 0xd2e34c868910f6 0xd2c32689cb02fd) (w 0x12844d7417f8cea 0x5fc40b86708697 0x18be2a7876e8c07 0x9c21c3c401070d))) (q (q (w 0x5fc3388181030a 0x1efe21487908d1f 0x26ca41bc36908d5 0x100c412487b891e) (w 0x21ee43d869891cf 0xbda4d7c42b0a6d 0xf5c44149b38076 0x1e6e15c879a9107)) (q (w 0x19d44c0887504d9 0x5fc3388181030a 0x272e14e82da90eb 0x21d24eac05b062d) (w 0x125434449dd8aa2 0x17a449b49df8d32 0x1a3433c800b0862 0x4a41a0831693c3)))) (q (q (q (w 0xddc229845913c2 0x148429784b50a1e 0x10141fe89ce93c7 0xd8426b84a313c6) (w 0x147c3448489090e 0x60c34e852104ae 0x1a3433c81870016 0x1a140c0818504e2)) (q (w 0x19b440b868107ae 0x277c0bf86710696 0xd2e4ee86990d42 0x175c09489510601) (w 0xbac2de830f062e 0x14ac21483cd054a 0xe24350855710f6 0x1a144ef834b0d2a))) (q (q (w 0x9c434080d107ae 0x1c0c2881704da 0x19c40f281df0302 0x27220bfc87502fe) (w 0x2e0058007021e 0x1a840c0c87b0d11 0x79643a85510d2a 0xc3c2a284870601)) (q (w 0x12fc18c891f08a6 0x15dc2bd86070bba 0x1c0c189810016 0xed4201852f03be) (w 0x61429081870a3e 0x13c44ef86750d1e 0x1a1434e88750aae 0xf6c34081e50d42))))) (q (q (q (q (w 0x1e0bf864d07b2 0x1554005c1810d29 0xe044f0417f90ea 0xf241fc845508b2) (w 0x154434e85210a3e 0x180c00581230d02 0xa1c08481390c9a 0x21d40c381850306)) (q (w 0x5fc3428675000e 0x1f5a003c68f01a2 0x1c350400b885e 0x5fe17285f6800f) (w 0x17ca0c0c2e50be1 0xb94236418385ca 0x61e17285f4830b 0x226a0efc5510f35))) (q (q (w 0x10543b741e58952 0xd2e25488968633 0xe9e1d48323074d 0xc821d4c407123d) (w 0x24ca236c3fb0802 0x12844b445dd803a 0x17ce039862c8be3 0x7220c1c1830a3d)) (q (w 0x255a2fac1b100be 0xa1c14281b5051a 0xa3c14145f7800e 0x1ff42434603851a) (w 0xeea303c219042e 0x45430f462d8a32 0x17f421b464d8236 0x1fb41dc44378b5a)))) (q (q (q (w 0x15bc070466d880e 0x65a070c0070ab2 0x7400f467183f6 0x19d632180190026) (w 0x114a33cc83708c9 0x108423346818806 0xfac22946858732 0x87c27f468987ca)) (q (w 0xf5c188468d842a 0x13fc0ff834a8623 0xfac2f5468f89f6 0x8ac10689948d2b) (w 0x5cc0b8815f02c2 0xa0c022810e841b 0x1441ea4699850a 0x1dcc2a4469d809a))) (q (q (w 0x1d8e12f87628d43 0x1dce1cd83950025 0x22b23cdc007109d 0x1c31847fd800e) (w 0x1bce00386f28c63 0x322acc0070ab1 0x1c2ae400d800e 0x1b6600386d88abb)) (q (w 0x157a2b4c0070ad1 0x1c2b2455f800e 0x16be00385ae8acb 0x16aa2d8c0070b61) (w 0x1c2b145ab800e 0x169e00385a68ac7 0x22420f3c00703cd 0x1c2be4817800e))))))) (q (q (q (q (q (q (w 0x20de00388dc8afb 0x229a427c00711e5 0x1c4804875800e 0x224600388c490f7) (w 0x255a37dc0070df5 0x1c4594897800e 0x1e003898a9137 0x1c12453c3d90ccd)) (q (w 0x6ea456c0e701e6 0x17ea2d1c5650b46 0x15942d748b38bc6 0x237604181d0918b) (w 0x1662479c38b0c91 0x6e2480c1950aca 0x13fa0dcc5ab0b42 0x1ec09d491f8712))) (q (q (w 0x4c00c863a9267 0xc824abc723003a 0x146c24349698ad2 0x262e0d78981850e) (w 0x14324bac4b512e9 0xb143dc49958946 0xf6c23549c9836a 0x46c34e813693bb)) (q (w 0x16a42fc840893bf 0xf521f4c3e90813 0xa448049e1860a 0x2ca4f1c26d04de) (w 0x23603e86f7011a 0x15f4443821f0f71 0xa7c20383ff1136 0xd6c27d49e58542)))) (q (q (q (w 0x25a24f3c4df0a8e 0x95c35a49e985da 0x12c429c49eb8e76 0x11cc4d9847493db) (w 0x179a4d9c4b10652 0x6bc14149ef8302 0x125c4f549f184ba 0x63442649eb891e)) (q (w 0x27ce25881cd062e 0x72c4fac1af0dc5 0x19d435a823100e2 0xca4199832f04b6) (w 0x4b24f5c73f13d6 0x129423a49f781ba 0x12c40e3818d13f3 0x27d435a873b0926))) (q (q (w 0x27ae35a89eb0462 0x27e24fdc2b913d9 0x12e42be49f98962 0x27fe0d787de93fb) (w 0x16ba500c1af0395 0xa7c3fc4a03853e 0x19d4118887c940b 0xca4199832f04aa)) (q (w 0x1d1c4f582570e76 0x21f60c689b08ceb 0x27b24d8c07313e5 0x27ae3a181f51092) (w 0x7bc23a88f708e5 0x46409a41ef8962 0x35c1ec871491ef 0x3a407c85cc93db))))) (q (q (q (q (w 0x19d633a872e93e7 0x1f3a503c4b10a6d 0x203c14147cf8962 0x17862b485e09413) (w 0x17323c3c55d0f0d 0xffc2974a0b81ce 0x23841414a0d8a46 0x1cc0e648e1835e)) (q (w 0x284626e857c941f 0x1e6a509c5210a61 0xa342be4a1587fa 0x2866241891e942f) (w 0x5dc50dc0550609 0x265250fc3d5143b 0x288633a84b10966 0x288e06c80d3112d))) (q (q (w 0x16d416188990ab9 0x181c11e802d106e 0x72418b82ff03f6 0x6bc03987f50396) (w 0xe8c0518a210d6a 0x1be4253832f0652 0x1234397851106ee 0x12c425986750a1a)) (q (w 0x2896371873b0e8e 0x724513c18d08f5 0x1cbc51086b5035e 0x1bc1bb831705d6) (w 0x1434246839f0c86 0x19d425884b30a22 0x288637d85aa8a1b 0x28a616b829d04dd)))) (q (q (q (w 0x1cec512850d0dc5 0x12c4239450d8cc6 0x9bc10085aa944b 0x1a409286fb0f16) (w 0x28ae12e86f9094e 0x28aa516c10b0255 0x17da502c125140a 0x9b42fbc0d30542)) (q (w 0x69c0ea818d0f16 0x16c0348a05050e 0x125451282eb062e 0x1f3c366825d1392) (w 0x143c1bb86f9094e 0x1d1c25884b30cea 0x7223e7c73f0e5e 0x6bc039831710fa))) (q (q (w 0x1cbc3e786b5092e 0x19d428783770e7e 0x1d0c37184b10966 0x25a23e7c73b0aa2) (w 0x97c136487d81a6 0x28961318282940b 0x253c46fc8df106d 0x6340fd847b05d6)) (q (w 0x6bc50086070392 0x1d1c25884a70dc6 0x1cbc35a8073091a 0x155439187cf0946) (w 0x13942a347cf8e76 0x1f3c2864a2b8866 0xac43d450d8cc6 0x11041eb84628f9f)))))) (q (q (q (q (q (w 0x2492518c41f145f 0x158c3084a3387fe 0x28de1308816946b 0x4b21c8c5ef0721) (w 0xcfc22c45ef81aa 0x4aa51cc381062e 0x154c4fd4a3b8df6 0xffc44d86e293f7)) (q (w 0x148429986f9094e 0x28fe28684df147b 0xffc2be8201141d 0x290619d86f9094e) (w 0x16bc521c58f02f9 0x16b42fe8434948b 0x14bc524c3e3148f 0x2936132851e9497))) (q (q (w 0x13c44fc818d141d 0x1ad4286873f093a 0x101c50b4a4f8cc6 0x13d4297853107fe) (w 0x129c3ad854709be 0x5f2528c5210df2 0x1ebc29881e50b22 0x294e52885210df2)) (q (w 0x2956253828d1489 0x14ba52bc35f0fe9 0x294a52cc4b7080e 0x1c8c4fd874314aa) (w 0x143411b82330472 0xd7c4fa848a94a7 0x211c4c184d914a6 0x1c8c4fd87430a42)))) (q (q (q (w 0x27d6286873f093a 0x1ebc529c3e30811 0x23ba52dc6f9094e 0x171416388ef835e) (w 0x129c52d828d0b4e 0x27e452b86b5031a 0x260c27d84b713ea 0x13c439784d9108e)) (q (w 0x1c8c4fd87430a42 0x8cc331873f093a 0x143435a8a4f046e 0x221c52a853093eb) (w 0x8dc4fa84f709f2 0x148452782390466 0x143439189fb0e86 0x28fc3ad44f78d6a))) (q (q (w 0x27ec3a185210a8e 0x161406083f093eb 0xa342be85af0756 0x129c25c89f50a5a) (w 0x137c270875b0df2 0x27ec3a185210a8e 0xa3452040c18a1a 0x198c29785310a02)) (q (w 0x161639f850d093a 0x137c2c284b70181 0x14843ad854709c2 0x30628689fb0e86) (w 0x1be42538a490f5d 0x1c8c4fd87430b0b 0x16f406e82a293eb 0x129c2be856312fe))))) (q (q (q (q (w 0x242437149f98df2 0x147c06a817f0aca 0x23b437c83eb12fe 0x129c4fc828f148e) (w 0x27d451fc5210df2 0x13fc25c84d909c2 0x12744fd87430a02 0x30439f86630a1a)) (q (w 0x86c3f149f58e46 0x221c25c8a3c9483 0x1c8c4fd874309e6 0xb143714a498a1a) (w 0x221c524828d13f2 0x27ec3a184b909e6 0x292c331850d0e46 0x148437c84a713ea))) (q (q (w 0x1c8c06089fb0e86 0x292626f84fe93eb 0x29644fa4a4b86b6 0x1d0c29080c11496) (w 0x1cfc24e872313f6 0x13cc4d840c18a1a 0x1cfc286849d0cc6 0xa4135887a89e7)) (q (w 0x4bc09881cd008a 0x13cc29887e300e6 0x1d0c29086f90a8e 0x143439f849d13f6) (w 0x294a4fac6630d6a 0x1e92527c6f9094e 0x169c2e282c700e6 0x1ebc1468a41094e)))) (q (q (q (w 0x12dc2798887149e 0x292c4fd87430972 0x1c8c27b80c113ea 0x1cfc35a849d0cc6) (w 0xcec20447a58a1a 0x1e94297850107c6 0x129c06089f51496 0x27ec3a185210df2)) (q (w 0x143439f849d0e46 0x27e2060c4f70d6a 0x295c3d2ca3d051a 0x13d427c84b7110e) (w 0x1d0c11b823314a2 0x1cfc24e866313f6 0x260c51f49f58a1a 0x14bc29884070f4a))) (q (q (w 0x148452889f513ce 0x1cfc24e89fb0e86 0x143411b82330cc6 0x12dc2c247a58e46) (w 0x148406084f50a8e 0x143439189fb0e86 0x221c16086750ab6 0x27ec3a180c109ea)) (q (w 0x151c52b850d0e46 0x1d0c29084f509f2 0x1cfc24e872313f6 0x1ad406086630a1a) (w 0x27d603983168b0b 0xa7433a86fd0eb5 0x27ec3a185210a62 0x1be4253840893f3))))))))) (q (q (q (q (q (q (q (q (w 0xcfc19d89f4947b 0x14bc4fc83e3147a 0x3043d2858513ce 0x27ec3a1852109ee) (w 0x143433186b5093a 0x1432060c7230e7e 0x113c4d844f78fa2 0xae429e83f909ee)) (q (w 0x143424e86630962 0x86c0e544f78e7e 0x1e9615c853c8b0b 0x13dc1c482b90f1d) (w 0x1cfc3a1850d093a 0x129c37e87fc89ef 0xae428686750df2 0x6b42af478f8182))) (q (q (w 0xb0c14387fd8b56 0x147428a85490dc6 0xee409180d501b6 0x1be4253844d077e) (w 0x26c41a184589363 0x10c4219868f0682 0x8dc27a84f90f1e 0x30437c84f70466)) (q (w 0x143435a849d0cc6 0x1d5227bc7430e7e 0x1d0c27cc4b10572 0x1e9227bc4f70e2a) (w 0x1cba3c7c45307f2 0x143424e84fb09b2 0xb0c37149b18e7e 0x13dc1c489b093f3)))) (q (q (q (w 0x13de28686b50182 0x13ca51ec8c7110d 0x1484286854709ea 0x1274279891e947f) (w 0x221a279c73f0a1a 0x8cc27a857d13f2 0x28fc218843309e6 0x1be425384b9096e)) (q (w 0x231c3ad44f38a1a 0x112429585570cea 0x13cc298829d09e2 0x26c24fcc5210a1a) (w 0x13cc29789f90896 0x1ad406084f70a42 0x148c1f1852e8183 0x306060874689e7))) (q (q (w 0x13de292829f0a61 0x107450349b18afa 0xb4e15c82d293f3 0x1d0c16085530cea) (w 0xfe414e853e940f 0x1d7c40783bb04de 0x1d1c366871501ba 0x281c2a989eb13f2)) (q (w 0x1d0c39186630962 0x27ae0fe857c8a7f 0x101c1ff84b91135 0x1be425387af0a62) (w 0xb0433a855b0a42 0x211c39749f98a1a 0x1d1c29f850d0a42 0x281e0cf847a8a7f))))) (q (q (q (q (w 0x13ea51fc75b0e8d 0x1c52520c4ff03fe 0xe243c744f989f2 0x1e3e286853f0962) (w 0x1d0a525c4010af9 0xa743f0478f8f1e 0x101416b889b0fc3 0x137c1c4845307fa)) (q (w 0x129c29085570a8e 0x112427886750df2 0x143429f878f0a56 0x28fc3a386e30582) (w 0x17ec205453f8f1e 0x17ee19f840b8bc6 0x1e3e39189fb0e85 0x5c24fdc40108b1))) (q (q (w 0x1e408f80b302aa 0x14f43ac85cd012e 0x30433a84b1111a 0x28fe15c853f085e) (w 0x226c527c6fb0509 0x198c37c84a7126e 0x11ea528c53f0866 0x6341758a538962)) (q (w 0x1b3406e878b077e 0x5e42268643147e 0x1e3c37186630a7e 0x28fc3214a558e86) (w 0x14f41fc8459071e 0x1d0c25881f51092 0x29443a346438a1a 0x25fc0988201004a)))) (q (q (q (w 0x3743b2878b04ba 0x29541c386430d9a 0x1e3c331853f0dc6 0x13e63a184f90a1a) (w 0x2494321c2eb140d 0x14fc06084b107c6 0x281e2d3859e8f1f 0xb0444d87e105a1)) (q (w 0x143433a86f9094e 0x13ea3f0c4f90a42 0x28fe25b852f0676 0x10d42fe8a590b59) (w 0xb44160854909be 0x1be4253878f0562 0x1484286853f0cea 0xd7c187478f89f2))) (q (q (w 0x1f841bb82eb14a3 0xfe41f18a2f078e 0xb4451f829d0f5e 0x14fc33a82c10a8a) (w 0xf5c27c85210a1a 0x29564c1872e8fc3 0x1b8c3c787150fc2 0x1d1c28684f90e46)) (q (w 0x1f861ad8a508f1f 0x164c29688a10329 0xb144fc856313ce 0x143406081c1094e) (w 0x6ea450c4f90a42 0x11427089f9940e 0x1ee42a48983050a 0x374150829f1142)))))) (q (q (q (q (q (w 0x198c25387650fe6 0x13e429080c10382 0xf22331c25d0a1a 0x9bc1fc88a181a2) (w 0xe92503c4f90a66 0x198c37143a58146 0x8ea331c78f0d9a 0x158c27f85b3074a)) (q (w 0xcbc19482c50a8a 0x3040e084f1094e 0x29541bb850d0a7e 0x281c14f841f08c6) (w 0xf5c41986e304ba 0x10bc29086630e2a 0x1c8c28684f90a7e 0x3063a3878f0d9a))) (q (q (w 0x13c433a855705b1 0x112428684f90a56 0x13e452a80c10582 0x143424d87470a1a) (w 0xe9607a80c18e7e 0x4ec430869d0b99 0x39c06044f98182 0x14a43b6450d8b9a)) (q (w 0x67614e819c8a7f 0x26da286c07b0a19 0x302331c5530846 0x39c27c478f8232) (w 0xf6c220878f0272 0x173227cc7230182 0x30403d80810de2 0x26de01a81648e47)))) (q (q (q (w 0x121a503c4a10e7d 0x13644238a518a26 0x158c2de82a494ab 0x296615c855694af) (w 0x121a52dc9c10b55 0x157a52ec21b0446 0x16c031813713da 0x27b606880c10df2)) (q (w 0x297e34c800d0af5 0x9b402280bf0052 0x9743fc87770f72 0xf6401982f694c3) (w 0x3041948139026a 0x276e33a89da8067 0x20c605088310b99 0x162c16182c50b4d))) (q (q (w 0x20dc4f68a0094c7 0xb0c16284f10b56 0x7bc3a3872f094a 0x7be36686b5094e) (w 0xe2c038884d062d 0x1ad427c84b103de 0x64c0c782c113b6 0x1fe43c7826d031a)) (q (w 0x1b8c4ed86cd04ba 0x20120f7c6b50582 0x1c5416888490c86 0x19d425881f5131e) (w 0x3040f782c109f2 0x20c03d88308c87 0xcbc0fa81350102 0x7420fac0d10182))))) (q (q (q (q (w 0xa1c2e681a70102 0x19d4084811b022a 0x9b40c681f50182 0xb04371825d0ff2) (w 0x7be32186cd03de 0x14ca0fac1af0e5d 0x28243a346438806 0x1ad437181ef03ea)) (q (w 0x30439189ba9063 0x30441881190e47 0x1cbe4f8872e9063 0x48437c8a610dc5) (w 0x30441886cd03de 0x20c617783be83df 0x5842ae83f901be 0x1be408781450aee))) (q (q (w 0x212605e80c10242 0x16c0e481f50dc5 0x9d40c686b5026a 0xe940f7829d0182) (w 0x21e42e641f58e46 0x7d408d811513e6 0x7d60f7829d0182 0x16f43a382c50ac5)) (q (w 0x294a1d2c4a7054a 0x3cc0c6832905ee 0xec412e80d104e2 0x1c8e06081f50d9a) (w 0x8dc426c2070a01 0x154439d8389074a 0xb0416b828d0e86 0x13e40f7829d0cea)))) (q (q (q (w 0x226c1d583f0874b 0xde409f87470a42 0x10b422981610702 0xe9429584030542) (w 0x1be425383330652 0xec40f7829d0892 0x7d436684f90e46 0x7d436686e30e5e)) (q (w 0x4e407b80c08667 0xccc1d2c71507b2 0xcce3c780c10d6a 0x1e2c0c6850d03a1) (w 0x30433a80d1133a 0x1ec42485cc894f 0x11425381350102 0xb043dc8285034e))) (q (q (w 0x974060867505a2 0x1b340f7829d0dc6 0x1b5a199c33303ea 0xccc1d244a787b2) (w 0x1bf414243338182 0x4240f7829d0cea 0x1b3419986e304ba 0x3cc50541ef83ea)) (q (w 0x222c06041f58182 0xe9633a82d08667 0x1d0a286c2c10e5d 0x1d1c14e82b90faa) (w 0x13e435a850d074a 0xe9637183330d9a 0xf5419789df0609 0xe9438a80c107b2))))))) (q (q (q (q (q (q (w 0x1c5407b81ef085e 0x1ee21d2c0c1074a 0x744160850d834e 0x1e2c14e818d05a2) (w 0x1ec371825d04de 0x30433a80d103ea 0x26cc0e7847a83eb 0x1b340fa8033026a)) (q (w 0x3041d884b10666 0xcbc1824033874a 0x1c541ec83d51266 0x10bc06083a50066) (w 0xce060811903de 0x1cfc01984a10d69 0xe9606f855e83df 0x1cea2e6c18d0f15))) (q (q (w 0x20c1d1849b0a1e 0x1c5650380328df3 0x1cec04183a30a1d 0x1b340fa849b026a) (w 0xcbc19484b30666 0x112439f86750962 0x1ad4019848d09f2 0x1b8a0fac0c10e2a)) (q (w 0x69c19986cd0fbe 0xcc246867503b2 0x1be40f781f50212 0xcbc19484b303de) (w 0x30439f86750962 0xcc24684f90892 0xd8c1ad84fe8067 0x76601681cc8183)))) (q (q (q (w 0x21520f7c3e70a3d 0xffc49141f586c2 0x17e02f812c8653 0x1ce2197c4d90d1d) (w 0x19c40e4433389f6 0x14021f3c1af1402 0x19c40e544b183fa 0x51c0b744b38392)) (q (w 0xa8c0ee82c889f3 0x15742b285c50b82 0xa3411182c68ce3 0xb4a33ac8550eb6) (w 0x130427d46b58aa6 0xa4428f46cd846e 0x76601381d88dc7 0x1be61ac83611161))) (q (q (w 0x1b361b086cd09fd 0x73238ac0231215 0x147a391c0230052 0x732397c4af095a) (w 0xb0c47d473b83fe 0x9740c7876a8e7f 0x1d1e04b80588e87 0x1e3e294828d0a95)) (q (w 0x1f5623685c30549 0x16aa424c17f0a3d 0x281243cc2370466 0x64c3c548b1853e) (w 0x145c29748fb81be 0x248e01f83149217 0x1402499c4c31309 0x263e1be83210682))))) (q (q (q (q (w 0x21224cec3410695 0x1662424c54109b2 0xcc0fb49b38ba6 0x1df6019877c83ef) (w 0xab23f2c0330fc9 0xcc40042ad8066 0x1f0e01987c29003 0x1dd2425c0331095)) (q (w 0xcc42b47758066 0x219e019886690af 0x4a440c0331101 0xcc37b40138066) (w 0x6601980188def 0x8ba00ec0330039 0xcc421422f8066 0x25e601989789087))) (q (q (w 0x1e22154c0330551 0xcc4c447898066 0x1dce01987729313 0x2742106c0330419) (w 0xcc2ee49d18066 0xce019808c8bbb 0x1d02046c0cd01c1 0x81c25f40e19192)) (q (w 0x27b6089861293b7 0x215a465c5251195 0x19624f9c5550562 0x158c4614a058026) (w 0x10de44d84369187 0x4c00e80190c51 0x281600c8a04940f 0x17418a4a09803a)))) (q (q (q (w 0x66c263847680bb 0x8c43f24a0b8946 0xbdc04081da94a7 0x1df43c482d094c3) (w 0x4c00e860c94cb 0x14cc28b826c94cf 0x199406e86ce94d3 0x29b604c80b294d7)) (q (w 0x29be07380f30c75 0x23c538c14703ed 0x29ce156816502c2 0xef253ac5930329) (w 0x27402c4a77867e 0x5141064059837a 0x29e629183f0841b 0x13fa533c01914cd))) (q (q (w 0x86c0dd4a7b89ba 0x29960a38a6494fb 0x95404a4a7f82c2 0x29fc0ae82d106a6) (w 0x832532ca650efa 0x92c3be420d8226 0x2202540c2d505b6 0x2a0415b82ab0f12)) (q (w 0x2043788612856f 0x1dec4ca46f180f6 0xbbc4f447898d9e 0x35406d85689103) (w 0x27a62708548932b 0x9b2106c01b0419 0xe4c2334a81840a 0x20d418b454f8a9e)))))) (q (q (q (q (q (w 0x206e2d3881a9507 0x274a542c2010329 0x2a2627f8a878582 0xb5a545c33b061d) (w 0x9743974a8d9086 0x2a4610388c2951f 0x45c3824a938446 0x1e4c5324a958226)) (q (w 0x14423acc2b10eb2 0x1e445b44eb89d6 0x214e26c88528f27 0x259245bc19f1371) (w 0x200413a496580f6 0xe44eb4a6581ea 0x9e201cc47908ea 0x9343c948019002))) (q (q (w 0x13740da84868f27 0x275e25b89fc89bb 0x72089c1130cb1 0x168a4fec4130842) (w 0x4a418b4a978d1a 0x269e01c89a69533 0x281620989fd1409 0x27b254dc0610259)) (q (w 0x89c0df49ed822e 0x101c1ff857c837f 0x2a7614e86fc844f 0xa1c54fc21b1121) (w 0x28d651a84be9543 0x1d92340c3890d01 0x5240af4aa3853a 0x2a9e0db88c4954b)))) (q (q (q (w 0xeea554c09b0171 0x295a2fdc3bd0bf6 0x2ab61468aab8402 0x102a557c38b0629) (w 0x64c3a1440b8706 0x2ac61c588728e87 0x27123f5c1790fd5 0x37442049c582f2)) (q (w 0x220616f88809083 0x1bba559c09d03ed 0x12743524ab585d6 0xb2c1574ab78d9e) (w 0x1fcc54287649573 0x269e0cf89a69577 0x26ba1bfc37f08ad 0xab429d49af899e))) (q (q (w 0x2afe03187da957b 0x2842560c49f123d 0x2441aa4a1189b6 0x2b0e0c7826c86ab) (w 0x20fa562c0630395 0xb8c36c483f81ee 0x1b66247887e85c7 0xca43fc4971401)) (q (w 0x12a44eb40338022 0x28062558a1093af 0x246a303c1b50c0d 0xb7c4c74a118586) (w 0x19c6146867085bf 0x9e615e810304f1 0xb7a106c0e70419 0x1ac4b442bd8f7a))))) (q (q (q (q (w 0x22041de42df8706 0x263e037813092d3 0xc4a563c20709f9 0xb7e24f830f05be) (w 0x9c2564c14902e5 0x12844b74acb8326 0x2b3624a86c892df 0x1b22567c4950dbd)) (q (w 0x1b92568c6cf091e 0x45c0894ad38936 0x2b5613082708227 0x219a56bc39508c5) (w 0x4040b24ad98572 0x26c0bb4adb8116 0x2e256fc44315bb 0x2b8604d817706d2))) (q (q (w 0x2b8e10281fb0a01 0x7da572c5531321 0x1fc05942298452 0xfc629383f095cf) (w 0x9ba3a3c0790e8d 0x3bc32c4ae984be 0x2086077882095d7 0xb9a576c49b09f5)) (q (w 0xbcc19a8019003a 0xbe41ba4aef85ea 0x1efe15c87be95e3 0x59404581450c1d) (w 0x6b443a4af382c2 0x2b962118ae495eb 0x17257bc49f13e9 0x15bc071405d871a)))) (q (q (q (w 0x15be05f80cd0ab2 0x2be616281a90f71 0x14ea57dc0970169 0x191a57ec2b90852) (w 0x1bc5574aff80de 0xab442184ea9603 0x6244dc44eb8556 0x2c0e068812c9373)) (q (w 0x16ba582c2470559 0x1dc32c4b078586 0x92612481f69613 0x231a585c38b0c89) (w 0x6bc52a4b0d8462 0x2c4649d8672961f 0x262a586cb0d0a91 0x16c55a498b89b2))) (q (q (w 0x22ce459840c956b 0x207a589c0770269 0x23e43a2406780ce 0x151c11184e8962b) (w 0x1d7e28a875f162f 0x73417584b5144d 0x8e403888730a02 0x289e2a886b690e7)) (q (w 0xada58cc3810641 0x237400f42b78aa2 0x4400b81890316 0x12ac19948dd8036) (w 0x9c17843338952 0x65258dc315061e 0x34c2b44b1d8052 0x154457e4b1f81b2)))))))) (q (q (q (q (q (q (q (w 0x2c8e24a87369643 0x1b624dcc9b90ce5 0x88437f4b2583f6 0x2c9e2b185b28443) (w 0x116c594c3f50859 0x2ec0b2815d068e 0x1ce41c483329657 0x2cb64fb87128667)) (q (w 0x2762597c4970909 0x198a4ecc4ad0956 0x2bbc1e34b318986 0x12b425587949667) (w 0x2cd606e89048f2b 0x157a3dac7b50775 0x6a43fe4b3781b2 0x110e2218ad68ffb))) (q (q (w 0x7da56bc341097d 0x1bec1434b3984a6 0x97406980d90ffa 0x104620884649677) (w 0xfc034825d146d 0x28de095813104de 0x119a59ec06f0c79 0x641824b3f8882)) (q (w 0x11042324b4186ce 0x2d0e2a983db0846 0x7419a82e70621 0xe6c3b9829b0032) (w 0x104621d84108537 0x15325a2c1190275 0x278a5a3c43309be 0xaac0a54b498972)))) (q (q (q (w 0x2bbc20d83c68297 0x2b0e1508ac28557 0xb8a5a5c3fd0641 0xefc1dd803f004e) (w 0x25ea5a6c12b0262 0x2444307497b8206 0x21ca5a7c3f90806 0x18642604b51871a)) (q (w 0x212c0b24b538b62 0x2d5e20f846296ab 0x11d2545c33f1515 0xbec1874b598312) (w 0x624261847a96b7 0x35c06f8a5e96bb 0x35c1d24a5f84ba 0x37c17f855e874b))) (q (q (w 0xbb41df830f01ae 0x16c42368453126a 0x1a4433e85ab0b5e 0xe2c541864e96bf) (w 0x6dc17f848a9507 0xefc0688a8296c3 0x2d961d683ba96c7 0x2d8c4408b6781ae)) (q (w 0x114c2a2843116c2 0x9c25b1c38b0d22 0x59406887f90402 0xfe4201869f0572) (w 0x12541c58b5f16c6 0xb0c162801f012a 0x111c0bb86a30136 0x5c008801b03d6))))) (q (q (q (q (w 0x2b2204ac2c104ba 0xb0404a8335088a 0xeac52e857c812b 0x7ae348867d0a32) (w 0x7ac1dd84030fa9 0x1fe4138828d0402 0x7ae12e86910cfa 0x2a0c15c8949003d)) (q (w 0xfe420183b70d3e 0x34400b80110036 0x7c5b186a28fab 0xae421581650122) (w 0x125400b80110036 0xe2c4b0817696c7 0x4400d801f0142 0x5ea050c1f1002e))) (q (q (w 0x10bc22a86a314c6 0xeac53c4a638d22 0x11540bd858b0b5a 0xa1a53cc6910cfa) (w 0x15740db82ff1246 0x248e0bd844f0b16 0xb4414e87af0d45 0x11641c4862104b6)) (q (w 0x5cc09f8a791246 0x269405080a314c6 0x19f43ea8b630d3e 0x34419182c104ba) (w 0x12540f580df01ae 0x193c08c8095066e 0x25600b801b0022 0x5dc1ea836f0609)))) (q (q (q (w 0x28600b83db0882 0x28434380950d35 0x25632781190582 0x1a5c2488a190629) (w 0x1a1c11882570716 0x4ec02d80a105a2 0x125418a40a18c9e 0x1a1c1c5869b03d7)) (q (w 0xf5417c8305103a 0x5440a780a102d6 0x193c09d805b002e 0x256c1b781708143) (w 0x1cfc5af414f87aa 0x10bc22086870716 0x1fe41388201029e 0x2843518705092a))) (q (q (w 0x193c08c81b504ba 0x4400d8017003e 0x247c26c861e8143 0x125411882570d2e) (w 0x4cc382868703a2 0x62c0c480a107b6 0x5c008801b0c9e 0x164c4d485628143)) (q (w 0xbbc176819505c6 0x1fe41388a830402 0x12541c581eb0902 0xf6c02d87050d0e) (w 0x7c0508139026a 0x6d40db825d0d22 0x4432781190cde 0x2372050c01b002e)))))) (q (q (q (q (q (w 0x297c05080a304aa 0x27c43dc866f036e 0x256327867d012a 0x25430784a70c9d) (w 0x5c008801b0232 0xd9c18240958c9e 0x6c04a86268143 0x193a04ac0170022)) (q (w 0xa74588414f8232 0x22a20a8c4030f5e 0x53c0a8868707b6 0x19cc0c486570d06) (w 0x25434f861f0c9e 0x26e400b801b0022 0x144c5154095812a 0x139417d8495090a))) (q (q (w 0x53e34d80950d46 0x546217811907a9 0x2d0c0a888550d3d 0xc1435184e507b6) (w 0x193c00b814f0d0e 0x219204ac09506ae 0x6c313414f8312 0xf220a8c0170022)) (q (w 0xf6422983f9107e 0x6c008860f0712 0xb0c2b141eb802e 0xa142c9821b1122) (w 0x1a40938195050e 0x126c1c489f50dde 0x70c0ca44a78402 0x8642b1859b0c06)))) (q (q (q (w 0x140427d85cf0baa 0xcfc016814f05e2 0x1e2c10084a705d6 0x126c1c486910ff2) (w 0xf320a7c15104ba 0x129e068812910e2 0x129c0a789590ce5 0x18ac3eb845307f2)) (q (w 0xe240c4860f03d6 0x126c00b801b0022 0x22ac26c868a829f 0x100c34f82b90d46) (w 0xe240a7845307f2 0x2c9c11d414f8936 0x53e0a7869a83d7 0xb0c16289d715d9))) (q (q (w 0x18a426c8705110e 0x19f400b80110036 0x10c421986a30d3e 0x53c0a883890d46) (w 0x16d414685a68c9f 0x8ec4dc87f90d42 0xc5c4fa8129024e 0x12ec1a087d90fd2)) (q (w 0x1a3c57686070686 0xe24348867d0f06 0x10c4327852b02a2 0x254248814f0866) (w 0x4400d862909b2 0x53e34d86a3002e 0x54617684b70eb9 0x251225dc10b0259))))) (q (q (q (q (w 0x34c462464f87fa 0x1f5620f84648caf 0x24ea40ec40f08c9 0x126c382483f8562) (w 0x5c00d801110cb 0x224620f897a90e3 0x279204ac0950d15 0x1a4433e852d13ce)) (q (w 0x44438883f0cb2 0x1a8c29080170036 0xa1c020812c9153 0xeb4016876b021a) (w 0xa7c45483bb077e 0x19f43b287f301ba 0x1484419825d0d22 0x4441f86590d46))) (q (q (w 0x2bba33ec0170036 0x25f400f83950f96 0x110443883c705d6 0x44518841f07ae) (w 0x53c34380170036 0x25433e860f0d23 0x19f600b801b0022 0x1d9414e84230a75)) (q (w 0x6c00886590d06 0x53c343883f002e 0x19f434f85530d22 0x189c04a814f0d0e) (w 0x53e008801b002e 0x19f61ed81190f45 0x542341c9830c51 0x259c2be4151880e)))) (q (q (q (w 0x86c289829303fe 0x29543c1884709f6 0xfec149c49b09b2 0xfe41e3860f0802) (w 0x53c17382dd0c16 0x255c1c484530712 0xba438286290cfa 0x53c19283310656)) (q (w 0x11b21e7c42f079e 0x211c229851312ce 0x34441a46878712 0x11b417683bf062e) (w 0x16c43438433126a 0x247c27d81ff0b5e 0xe2416182c509b2 0x183c4c986270c52))) (q (q (w 0xf6c1ec89570e0a 0x13c408c83cf07aa 0xcac17482dd0c16 0xf3e0a783250662) (w 0x7940e087e90475 0x169c2d884a50b6a 0x13ec25a81ff08e6 0x182c2788389123e)) (q (w 0x13640a782e705ba 0x10cc3828629091e 0x189c16282c30d0f 0x8ea348c3cf0c56) (w 0x16d43fa831500de 0x7fc21b85a706be 0xb0c27d87830686 0xf8c24784d9058a))))))) (q (q (q (q (q (q (w 0xe0c1bd8a46886f 0x196221bc3e3086e 0x25fc06880dd1002 0xdec00f8099148e) (w 0xb743058383071a 0x36c2b247a3829e 0x259c21a480181aa 0x1804400897f0c5a)) (q (w 0x13ec3c181ff0b5e 0x5dc5b084370f46 0x1a444ab83d70c1e 0xcac16e860b07a6) (w 0xb040a783250662 0xf3c31582c50586 0x18a426c8705091e 0x1212348c42f0c4e))) (q (q (w 0xefc316812d0612 0x3743ac86588613 0xf1a184c30901a2 0x1834184860f083e) (w 0x1a1c4c58957086e 0xcac17382dd0c16 0xb1416183250662 0x1c1424783cf0c56)) (q (w 0x424313862909b2 0x53c174869107aa 0x3742fd4309885e 0xc4445b860f0cb2) (w 0xcc416e860b12ae 0x184c192832b05ce 0xa4c1a18452886f 0x259c21b838909f6)))) (q (q (q (w 0x183428985150a4e 0xc24587886f108e 0x1c14314848f09b2 0x53c16e860b0c4e) (w 0x792149c3cf0c56 0xc2641387e90866 0x1cc4fa87c70df5 0xc2411d898b035e)) (q (w 0x16ac2d385b10b6a 0xe2448f84fb03fe 0x6b4259430989b2 0x10de1eb83ca879f) (w 0x212a2fdc493161d 0xf5c1e346878132 0xa4c34186128d23 0x152426c86288d07))) (q (q (w 0x22dc30647598526 0x189c1418629035e 0x1d6428b82930d06 0x255c184862a8d07) (w 0xb7430583d707b2 0xf5428984dd1236 0x152428b82850212 0x1e9c21782e90c4e)) (q (w 0xcac192886509b2 0xa4c314814f0662 0xb7430583088eb3 0x152428984dd1236) (w 0x18a443284d90c4e 0x80452547a38526 0x297c3c587f90776 0x246c16e860b0f46))))) (q (q (q (q (w 0x6dc26e85270a2a 0xd7c34186590f72 0x189c2a48513090a 0x18a443284d90f4e) (w 0x13763ac860f0526 0x18ac44c80dd12d1 0x183c26e89571686 0x12140db835f0eb2)) (q (w 0x144c28a85270f72 0x1a0c3d385490cb2 0x18a426c88870c26 0xcc4195860b0c4e) (w 0x2194149814f064a 0xab426887548527 0xa4e149861e89bb 0x1a0e09787cf0261))) (q (q (w 0x11ae2aa839f08d5 0x1d4a3acc0d30ab9 0x101422c47a38806 0xdac05947c78702) (w 0x47c30f47cf8176 0x40c38e4835823a 0x21963c586ea907f 0x20fc0c680d10daa)) (q (w 0x21c61ec877e907f 0x4da454c71d107e 0xf641e5803b0c9a 0x1772455c71d107e) (w 0x143c1ea837107e6 0x8c43a6837705f2 0x73437783170626 0x1d9c1e4818d0d7a)))) (q (q (q (w 0x193423882eb10be 0x20fc1ec83cb0076 0x16c454872b0e3a 0x241c32548b79156) (w 0xf2c17588b70106 0x1cac38e883f07b2 0x2c8c455805b1152 0xec41a48a98ea2)) (q (w 0x22ae38e883f0796 0x22de27889190a1d 0xdb61b6837107a9 0xdc6187891308a5) (w 0x22dc1b684170bb9 0xdc41bb83890e9a 0x1d9c454866b129e 0x2c8c1fc847105d6))) (q (q (w 0xf24455875110be 0xdc638e883f0796 0xf241b8841f0e55 0x17da1b8c83f0e3a) (w 0x9743c587c9024a 0x1a435e819f0daa 0x634385874500e6 0x12fc32745dd8e6e)) (q (w 0xa842af86150bce 0x1e2c3e480d301b2 0x67c49586bc8bef 0xe0417f85f70daa) (w 0x1bbc18b831306f2 0x1d143a986eb0bba 0x1cdc175818d0e16 0x19ac1b883d70e56)))))) (q (q (q (q (q (w 0x14da2eec71d1152 0x11c417586ef11fa 0xdc41eb872b0782 0x14de2ee852b0e3a) (w 0x1bac3e4829d0ea9 0x1cc35e819f0daa 0x11c40c685dd0a6e 0x2c8c38e88a90cd6)) (q (w 0x10e422944718ea2 0x16c42be86050702 0x724507821503fa 0x140c578443980e6) (w 0x192c18a809b0a12 0x4a40bc844f11b2 0xe043c04503885e 0x1c2c3a2850308b2))) (q (q (w 0x1df40bb450386ae 0x209c32584470136 0x1b5413882570a06 0xd5c21c86bd033e) (w 0x149414e8417115e 0x14bc48585350a46 0x12d410584c30ea6 0x63438587450d46)) (q (w 0x20fc1e68b2307f2 0xdc41eb872b08e2 0x1c743a888a90cd6 0x10e60698b368417) (w 0x109c238820b08e5 0x1c74238883f079a 0x10a42ab82a88417 0x82c3a687e90c96)))) (q (q (q (w 0x1a8c23883cd07f2 0x1cac454866b107e 0x82e38e837107ae 0x1af436a89f10e6d) (w 0x1df4375819b0342 0x111c04d81770582 0x192c2138417115e 0x22a433586a302f2)) (q (w 0xf341b883d70e56 0x20fc38e820b08de 0x128c3ec874c88e3 0x1bac24688ef0d7a) (w 0x22a4335818d0e6e 0xfe41b883d70e56 0x1c74105846f079a 0xdc41e98471107e))) (q (q (w 0x109c20b80128417 0x11be030881886e3 0x283a238c29f0ff9 0x2a8414245038942) (w 0x14de19c82f08a13 0x102a2eec0f70efd 0x1114577440b86f6 0x181612b81d28bef)) (q (w 0x83a327c4170791 0x7ec139420f8566 0x11044f0475583fa 0x100c1d484589033) (w 0xda41a38a08907f 0x1064504436987e6 0x115c1c3893687e7 0xe4c1cc8a0890bf))))) (q (q (q (q (w 0x19e621186789153 0x216c3428a0508c9 0x22ae03786528d0b 0xc4a1b7c36f1435) (w 0x98c3fe48af85fe 0xb0c16288c2916f 0x17de22385f6918b 0xcaa46cc3891179)) (q (w 0x81c46248dd823a 0x244e0a48174920f 0x212a48cc1491411 0x248e3f28857048e) (w 0x24ae24f82370a01 0x91e12382ad10d1 0x1962155c2ab1411 0x99443a493b823a))) (q (q (w 0x1afc0d782870e2a 0xf543608109025a 0xec418982f905fe 0x21d603982eb159a) (w 0x25a603480610abd 0x1dc32c81131071 0x2c61b480b100fa 0x194c0bc8ad90c69)) (q (w 0x1df2089c6c70ce6 0x5c40bb815712ba 0xdac33981130232 0x2c22089c3690892) (w 0x5543be80b30066 0x5c40bb8299028a 0xdac1b486730232 0x194c3e983088067)))) (q (q (q (w 0x284427f82310066 0x154436783a70d26 0x1b0436486bf0226 0x112456683770d96) (w 0xfe41bb84590daa 0xcc21186c68067 0x5d2019c34707e6 0x5c2089c2d10d0e)) (q (w 0xa660508057012e 0x57446280d11145 0x15ac045829d040e 0x1b5435f83310f5e) (w 0xf54084811d023e 0x105c36283df0532 0x18d41cb8a0907ea 0x19cc365812102f2))) (q (q (w 0x1164224834706d2 0xfe41bb80330da6 0x34417683be87e7 0x10cc4258b2b0b5a) (w 0xf5436a822b015e 0xa642c5817102e6 0x1b2c360817b0232 0x28c1b483f90ce6)) (q (w 0xf8432980330162 0x282420b86c507ea 0x114c12d8347072e 0xfcc1fc837708b2) (w 0x4641ec83d4815f 0xe8c1968367085a 0x11241f98653015e 0x2be019834706d2))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089819494550180372486),(5,122603130593312),(6,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(25,9335047911725727686708),(28,127557577244821),(44,7305698876042572267655),(46,508963937195270151),(47,184661330094096391),(51,238713322386694149),(70,1918569481602930360324),(74,1335320),(80,14027382918),(87,72845935034013273685762100),(96,508963938873499696),(98,155037179535383),(102,67),(103,118761551593625),(112,16912310364),(120,84122706968597),(130,14966947960),(137,8191210149424137453713),(165,139100973129875),(167,1335409),(168,68727060734029),(173,8154397711225463095432),(191,27112816739),(192,26643054691),(193,1837535725022232626),(194,26106183779),(195,26374619235),(202,1315075283132653572),(203,1315079681447600132),(206,103913848496181),(210,810742502202318980),(220,262460819745340580137078677510),(221,10847144907794660253702),(223,11879637126),(236,468412297619251205),(239,16980517069),(242,15053034108739421585474),(243,1806001728584532012),(245,32038674262801896899411984),(247,441403896880578610),(250,572025878461669447),(251,102266259734690),(261,11073994836),(262,122060555886739),(263,1080994216388567221),(270,30239925592079),(272,1080933736537448515),(275,2535563671855448907461402672087084),(276,860289795288826018),(279,140749636386961),(291,1153060609002447010),(292,8892168410377017901201),(316,16980287669),(329,80273342496881),(333,76472860107358096155877460),(340,17181196433),(341,68010121106633659768012852),(342,139100905914530),(343,12752224443),(347,139104395534498),(350,1010193228048634083570570797104),(361,140754468454576),(366,80273342496835),(367,18777495598732707489532599266479063046),(369,32039670540121858879045636),(371,887298196832829572),(372,896305396087570564),(376,1459212463857246212),(379,116561924366468),(384,1468229558850871302),(386,13826056326),(387,414377900465856583),(388,172882219891470142024766311582118202163225),(392,139103322153156),(396,1153060609002791125),(400,15053020595190753755202),(402,923326993851793540),(404,68725584339004),(405,932334193106534532),(407,21104009731682277039721076163185573954),(408,986377388634980484),(409,131948576833633),(410,119860593524899),(421,37480722203628425615786028),(426,8707854109071898083473),(436,1004424226965717044),(438,131406136729750),(439,1630351),(440,121510330744965),(446,123314603042287727034376258),(447,436900846203306001),(451,508960089911697440),(456,2271892347914856037619194541916176),(466,14647097636781151133702),(467,131956429430928),(468,68725181653069),(471,1751949738708197394),(482,65592084914381524554621062),(487,722988417043348118728830148612),(494,508967238012108817),(499,722988418814249066653357768708),(500,262472305979644112343537303579),(504,4685896383670841393178),(516,262472305979671137239970709570),(517,307043285808320561773151920194),(520,1153060607929049304),(539,123709353918612),(540,14647012061239526465542),(545,1013430876934627473),(565,1085491220020134033),(566,123314344747336099095494722),(567,30238717452295),(568,170158797070203461017491916287379673071620),(595,66498778860198348804268053),(600,4169450606598088532013),(601,88255421988844984502124548),(605,247711724743057416),(606,1639378441600868428),(607,1639371844329504812),(608,1639378441399271468),(618,123709958086810),(622,1139527815391453346),(628,13503521126143398363182),(629,633901773564598933446817456290),(630,16108085422),(631,16040706222),(633,68726725271643),(635,68726724976693),(636,104466155225230),(641,544961945942655001),(644,38085074302354262623354902),(646,91813382119477),(667,1459212464192790532),(671,572019281995743291),(679,9335137992517187502287),(684,1751936540138848260),(685,12752126013),(686,1769950938648330244),(687,1787965337157812228),(688,414377898519330836),(689,1751958533056086060),(690,1823994134176776196),(691,3318039),(692,1842008532686258180),(693,69827377856604),(695,3099161103420054618116),(696,3252501),(698,3186967),(700,3252503),(702,262470492037476332793191841836),(703,3350807),(704,3219739),(706,3837206520499544596488),(707,3350811),(711,3318049),(712,3350817),(714,3219749),(715,3252517),(717,3350821),(718,3186983),(720,3252519),(721,252559716987521837668862312452),(722,3350823),(723,1769972931565568044),(724,14352044320389790793794),(725,1783483730447679532),(726,14499618272979467206722),(727,1819512527466643500),(728,1842030525603495980),(732,2662705),(733,3350833),(737,3350845),(741,3350847),(742,90713400713236),(744,3252549),(745,3318085),(747,3187015),(749,3252551),(750,123709555384473),(751,3318087),(752,1472713363241877508),(753,14794766178158820032578),(754,14942340130748496445506),(755,14610298737421724516418),(756,1787978535727161362),(757,1801489334609272850),(758,1837518131628236818),(759,382819713698390024),(760,11275280489),(761,83572547723273),(762,3837386660635610390535),(763,14967021765),(765,4685981958111276490793),(768,3318111),(769,33539064520742),(770,1085495064887869604),(771,468430989786751023),(772,3285359),(773,80273342496875),(774,756685010740740136),(775,954843394345042004),(777,1134987379439861884),(783,80273342496894),(784,1080944183911415920),(787,80273342496822),(788,80273342496870),(789,684627416702812184),(790,54432000286740),(791,139104395993308),(792,2150098844208105591415721020260358),(796,139103322210485),(797,1008886589873487968),(801,563017030140862524),(806,84122774044798),(807,120411020501140),(811,17613609726801040847736056702350442500),(812,810728206269186100),(817,16980476129),(822,563017029335531597),(824,311980839500503972109145391108),(826,11732701256757736349750),(828,1153060607929024719),(829,119860593524856),(830,15101116569),(831,7859069664260307075112),(832,563012082338611285),(833,207994783005536661040464461830),(834,77380144799411771631108148),(836,53332421533776),(838,508963937866604583),(839,2515298598550982996049172416266306),(840,123709823819972),(841,1080962875139153972),(842,1801492083388342290),(844,10256668958399333072914),(846,122060287320199),(848,572017629976780822),(853,544997684566949905),(858,139103321964720),(865,131400163344446),(870,7383104139014942495836986222895145),(875,118761551241366),(876,4686017992406793510960),(881,441397847553171506),(887,508963939007627272),(888,9297974257601169399932),(889,2150190453584585897409895756611588),(890,999917878424838279),(891,102266460979345),(892,1067415241073745991),(893,14647012062339038109700),(894,12617908287),(896,792713258540826705),(898,80273342496888),(900,69825498669118),(902,7822234720708013883476),(906,468396903785209861),(913,468400752277233669),(919,7181320242),(925,4021858607171692167176),(927,69825297080375),(929,21103644531929143198848045331077283846),(931,7305671852795540676743),(938,29140346839060),(939,382835107532316694),(940,118779396986059571631013892),(941,69827377741886),(942,563009333223923780),(943,110621398472192531379150926),(944,108313439240333),(945,382838957635182617),(946,382838957366747161),(947,118761551667348),(948,3837386676579804168214),(949,172881056005563541084852520398541734068228),(950,572024230469492798),(951,140754468872412),(952,17593863946257),(953,1013429776952729733),(954,1013422079700615318),(955,34088551882774),(956,1085497814404792372),(957,1067452076055724084),(958,12819202210),(959,123709555384468),(960,38085074455495893286748226),(961,4464621033075656753200),(962,139104396050628),(963,2435078316766309433348),(964,633897237842002364171157372980),(965,30240126828564),(966,139102986403949),(967,69825297096763),(968,1153060609002799292),(969,95119098388615),(970,66527634972742),(971,84122639433780),(972,16980287641),(973,314470321470415540720478142508),(974,8892267487367984693388),(975,9297843613625530097688),(976,999912929481638023),(977,1134976381840236629),(978,16980476124),(979,572019281996005438),(980,122060488753294),(981,17181941936),(982,15570600045),(983,69827377725500),(984,118757524570245),(985,6493952053811352813704),(986,414377898989232148),(987,2271904730338006202848682145497134),(988,34088551882790),(989,122058542530583),(990,62129588469808),(991,140754468872405),(992,262470492258846274375257702404),(993,1135039063063625924),(994,117111142457365),(995,68725986926624),(996,32989040255012),(997,14899970267),(998,2072795),(999,932341889620869256),(1000,62128917299292),(1001,69822679752751),(1002,1153045214564909269),(1003,62128917299232),(1004,62128917282848),(1005,508960088904769544),(1006,508960088904769561),(1007,30240126844950),(1008,57180980633668),(1009,508933148923707417),(1010,17181311138),(1011,508960090515251217),(1012,508960090381033489),(1013,436871705521209361),(1014,563017029805252677),(1015,277331515939624790701357154348),(1016,120958897053836),(1017,382836208453320729),(1018,468418346409599001),(1019,414377898519330841),(1020,32989040254996),(1021,508963939007643716),(1022,2150098843603716459575852614696964),(1023,563009333223923732),(1024,14942245541958624911366),(1025,68725651431484),(1026,563003285440069692),(1027,382835108740366361),(1028,8707709976289488437393),(1029,139102986404013),(1030,92368640614409),(1031,69825297104947),(1032,436895898602676292),(1033,122602056810528),(1034,563003286044188704),(1035,2435213424755130548228),(1036,1013428677239816326),(1037,3910993502292410744876),(1038,9445746397715938083029),(1039,238708374114467845),(1040,120960574783635),(1041,936845491127328910),(1042,563000534983155732),(1043,53332622385169),(1044,8117526766908999114802),(1045,10067542163),(1046,936832844864536709),(1047,120960977436820),(1048,50583239294981),(1049,563017031214342189),(1050,10134519934),(1051,33853833920188962826453008),(1052,122055858217102),(1053,563003285440167968),(1054,468400752277372953),(1055,563003285440143392),(1056,382835108136296470),(1057,132503634845858),(1058,508963937195335697),(1059,572024230469492830),(1060,122106193763040056035655730),(1061,12685000866),(1062,4169432579004164341805),(1063,168797668150216573936684183442075429158916),(1064,4058752127206894788649),(1065,4686026999605779816518),(1066,69827377872990),(1067,140753663131810),(1068,140752589619408),(1069,1153054010859258063),(1070,140752589643992),(1071,8032148673972105525225734965575712),(1072,118757524684933),(1073,508963937061052424),(1074,69272789614612),(1075,140750106149009),(1076,140754468872380),(1077,1080980467325198420),(1078,117111143178393),(1079,572025879736934494),(1080,123709353566356),(1081,508963937866555409),(1082,36890458410927807207453094841627779097),(1083,1080943083862237225),(1084,14610330271413866733609),(1085,25389877416324768745963524),(1086,17614096554156082120614521895129235460),(1087,4464575966839121977352),(1088,32039855016569794759639046),(1089,139103322153108),(1090,972894627433619589),(1091,69827377872958),(1092,16980025492),(1093,1482905),(1094,1482899),(1095,102266460635152),(1096,15101239477),(1097,2287643990609495269397),(1098,103366241058837),(1099,144296838723706290810476723457673614475268),(1100,34088551653395),(1101,2576128490155799620174094440783916),(1102,53332421550148),(1103,572010485097603104),(1104,120960776314901),(1106,122058542555271),(1107,119311306784792),(1108,8892344073304956895284),(1109,810731499300200457),(1110,84122639843448),(1111,468430990658830343),(1112,68723436593188),(1113,307041169708493863709275947074),(1114,792728651904958600),(1115,2150098842696874520912291057254404),(1116,62129588469840),(1117,22542136057878),(1118,4685981960860727042128),(1119,98531217785703121776091175),(1120,16912310332),(1121,3910984495093021786156),(1122,38387305766268418042265644),(1123,140750106263615),(1124,8389484636),(1125,563003834994483255),(1126,118761148956822),(1127,68725651243067),(1128,10134519928),(1129,69827176046639),(1130,936861434247258248),(1131,69825296998447),(1132,4685981960860727042145),(1133,109408386940936),(1134,932334193442078852),(1135,2576143350271125651360332959236112),(1136,3837386676580274069545),(1137,549493036112388155),(1138,247725470584791078),(1139,4612122914324513988628),(1140,68725651152941),(1141,468430992672219143),(1142,382828510462550021),(1143,3837386668332527419417),(1144,141295566585910),(1145,1134986279256858705),(1146,96114288681857373186736174),(1147,10268868744),(1148,8523702366),(1149,382836208453361669),(1150,141295700902000),(1151,572024229395554336),(1152,19948899517284195091136516),(1153,108312969494662),(1154,22542136057876),(1155,38387416640388744190812212),(1156,247720521641435143),(1157,68726725247027),(1158,110016861820450415651160108),(1159,120960574455877),(1160,120960574849205),(1161,122060489080974),(1162,118753631723543),(1163,572024229395554366),(1164,927853685505220660),(1165,69826370846779),(1166,1085481321462112396),(1167,508967238012510256),(1168,277331515939624790701357154365),(1169,17181843618),(1170,50583642480708),(1171,139103053660280),(1172,972889682986696824),(1173,508966136889843753),(1174,1153054008510218385),(1175,122060287426631),(1176,936845489248256133),(1177,16980517084),(1178,122408425186410819356295234),(1179,119688342092277903713206338),(1180,1080987069898653895),(1181,810730955048255540),(1182,1765467134257324038),(1183,1134960438653132854),(1184,1153038064986783760),(1185,140753663131793),(1186,68726725247067),(1187,120409140920460),(1188,990904630581035153),(1189,1085481871150817420),(1190,792713258406576263),(1191,468427692124086289),(1192,468427692862636064),(1193,1085480221950484616),(1194,463901001544548359),(1195,1008926177124515936),(1196,14295670948),(1197,8191282194922742087814),(1199,855780146803818641),(1200,122602056810576),(1201,11006746693),(1202,118758598451335),(1203,62129319985231),(1204,1787965337627672585),(1205,118757524668551),(1206,132506721886381),(1207,131952670613609),(1208,84122707042437),(1209,815243901531111464),(1210,1067450426050068584),(1211,10810269458237556883522),(1212,855787295776981137),(1214,508963937061117969),(1215,52232909922324),(1216,4058752127205888016406),(1217,572025879736934462),(1218,139104396083420),(1219,139104395952316),(1220,1139540462862188706),(1221,38387564205356124442271766),(1222,120960776315013),(1223,17593863929873),(1224,17181941980),(1225,16107118697),(1226,15089819494548301324294),(1227,67074706038837),(1228,66528037576771),(1229,76473413523137769741950997),(1230,37480722203628425146023980),(1231,972894630654976147),(1232,9445818456959444811921),(1233,563017029805056045),(1234,563000534513369133),(1235,1044951674400448681),(1236,441397847553171511),(1237,1013431976714764369),(1238,544974042382540808),(1239,17181941965),(1240,20771378196846996932004104412875571244),(1241,2662693),(1242,121504558719036),(1243,990900232534524037),(1245,99516071198856),(1246,1085491220154384592),(1247,140754468831405),(1248,1787953244006555652),(1249,1153045214564909261),(1250,436871705521192977),(1251,139104396050596),(1252,572013781216305199),(1253,17181311037),(1254,490949539357368390),(1255,262470492258868793473375944722),(1256,103365905580194),(1257,12752224305),(1258,75323526479940),(1259,309519165997544756919495245870),(1260,544994385696464934),(1261,1639371844329504829),(1262,1153045214430625945),(1263,999917874800918663),(1265,163426221028544491710826299398),(1267,4686022496006420889679),(1268,572024230469156911),(1269,2150158270771006118243477641109550),(1270,1134991228871409788),(1271,32040297801484556246286402),(1272,463904850171043881),(1273,132506252124322),(1274,468418346275381273),(1275,382835107062530056),(1276,262474118076930293647676858374),(1277,436895898468458528),(1278,123709890871443),(1279,463901001746030614),(1280,279808000370424893023302664236),(1281,122106119944511073196294188),(1283,119860593524838),(1284,981897982156111924),(1285,132504305901737),(1286,68726725238869),(1287,468400752277356569),(1288,69826370822199),(1289,69827377856572),(1290,21104030009139818081447655068085469228),(1291,2150158270771006118244577354039340),(1294,999912380330131606),(1295,999917878358032534),(1296,2150098843603716468584700197396484),(1297,144296838723706290810587421937615168020501),(1298,34088820334630),(1299,1157564203730337832),(1300,9445588746429071245332),(1301,572024229798355023),(1302,247715573369307155),(1303,123709823819984),(1304,15101239504),(1305,68725584339012),(1306,33853944816841031409844268),(1307,2435240462846508867604),(1308,468427692728123400),(1309,119988322814685248619708420),(1310,9445579739234783174766),(1311,4612235519711716900941),(1312,508967238012370989),(1313,222657547345936),(1314,32040076255883895471611920),(1315,32040076422541273222185026),(1316,4685981958660092977200),(1318,549493036112338963),(1319,119988322846223092072783876),(1320,554003234286264358),(1321,17181196337),(1322,4685981958661636603942),(1323,4575269945379467411500),(1324,141303352131773),(1325,32038674249289998237212676),(1326,468430992672546863),(1327,210469756242182280372392468486),(1328,574468258824014910867908100249),(1330,815247201072857241),(1331,981897982156013608),(1332,563000534983155748),(1333,8855247886883912065045),(1334,792729751416569992),(1335,1008890439170834528),(1336,95669055668379),(1337,9335043388883439091857),(1338,1747420847360221188),(1339,418881500093194260),(1341,4169432591649823129647),(1342,10847144917140509089798),(1343,8117414163731491078292),(1344,490925348289396781),(1346,1315084628981489668),(1347,12616982577),(1348,6936484738952803778623),(1349,57180846399558),(1350,9445818437715709345954),(1351,58829375463477),(1352,4021867623168180912174),(1353,33551713361930227492012084),(1354,84122774044792),(1355,18777455063624665444250617059949461508),(1356,3837283092687386517525),(1357,13745371906055),(1358,11811676221),(1359,4649056922774018555943),(1361,851227062508625945),(1362,120960977109132),(1363,17614360195764928077432756408097587204),(1364,936862533758886024),(1365,4575269945379467411493),(1366,4575269946479180365861),(1367,468427692258238472),(1368,468427692124217361),(1369,837764099563708551),(1370,887284450722644065),(1371,8855247895680609230900),(1372,1540283),(1373,88254721026087579625398276),(1374,1153060607593136290),(1375,508960088904769543),(1376,508967237542346793),(1377,562979093835259945),(1378,468400752277372935),(1379,4169459613796068098093),(1380,122060489080982),(1381,238718270792957957),(1382,98964167532596),(1383,8121032758),(1384,1080962874736451636),(1385,131949516365878),(1386,29139474219027),(1387,1639371844329447468),(1389,990909028627521669),(1390,999912929481638033),(1391,1013423728363749521),(1392,7637807827212045525128),(1393,508963937866588197),(1394,2072801),(1395,6494015102006911402117),(1396,32989308690452),(1397,7859123705255805616180),(1398,544997684701659216),(1399,119861063303365),(1401,66498742345049960996716628),(1402,1703885831416574651561699346366468),(1403,508950742921715737),(1404,571987392802971689),(1405,936828446482432135),(1406,17181941973),(1407,79172890468361),(1408,468427692258304017),(1409,81915294171144),(1410,1139543209560907938),(1411,122106193731488467680346156),(1413,1080943082923106385),(1414,9445579712296412626993),(1415,38387564205356127059632169),(1417,689133216293068935),(1418,876638),(1419,906210496653181138927253831743),(1420,123314344747334449559617602),(1421,11953958580309893677126),(1422,1315075283132653589),(1423,15089733919008555704326),(1424,16980517077),(1425,8456708201),(1426,38387859393796452441759781),(1428,9298167940976408625307),(1430,7821901401551714566152),(1431,4464607518428148318249),(1432,16980517089),(1433,990911779286196430),(1434,382835108136353817),(1436,8892168410377152118929),(1437,65965089389670053909351535265074847765),(1438,954842291477094409),(1439,140752589652176),(1440,119860794851527),(1441,16980385945),(1442,14496768136),(1443,572019281593229374),(1444,20771479616315401206964439781539463174),(1445,1010196854899879905402200621122),(1446,262471096758649569834780794900),(1447,485327204680259454180025704541),(1448,62129386627089),(1449,37480722275684918933962796),(1450,990887586405974156),(1451,1013431976446304464),(1452,15839592611),(1453,468430991464718404),(1454,139104395755683),(1456,495453140528062471),(1458,50583239294995),(1459,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598491,get4 s2598491 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598491 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1c22e845b0d09 0x1afa057c369015e 0x1ebc45e8983120e 0xfe41bb86cb0daa) (w 0x1b2405786cf159a 0x260a019c0330da6 0x2be3d788bd120e 0x2552019c0330da1)) (q (w 0x111c50440b191d6 0x1544123422b888a 0x46411583d4848f 0xda6219884e8533) (w 0xef21d1c5511579 0xfce0cb82ef0052 0x152a1fac2ed1021 0xd84187445b962e))) (q (q (w 0x117621983790a8e 0xc02342c07715f5 0x1a1e18783170086 0x2046219837908a5) (w 0xa342978a9310a9 0x228e290875b0f5e 0x1192483c45d05c5 0xee2234c4690066)) (q (w 0x273a4aac0db05c6 0x143a4aec3eb0186 0x1f4c41b497b89de 0x23bc43f8b0f03f6) (w 0x10bc39f88270d92 0x2b34365811f07aa 0xe7405c49b980e6 0x69c52a86cf04aa)))) (q (q (q (w 0x18d404b80790e8e 0x10bc11586c9104e 0x26e4352811f07aa 0x8ac3d44747959a) (w 0x18d405c839d1412 0x23c3be47a9904e 0x26e633980b302ee 0x10bc4dc8b010c69)) (q (w 0x15c028805505f2 0xc0c56682570f52 0x1ea602b805100aa 0x122c508868d0611) (w 0x1b3c34983890d7e 0x2b3436586c10f52 0x2e2184c6c905f2 0xe2c367863504b6))) (q (q (w 0x1cc18a87dd06ee 0xbe456683090d4a 0x2212184c05100aa 0x267c32c47a981f6) (w 0xbe418987a905d6 0xf6411582990d3a 0xa66566842700b6 0xf22442c2f90625)) (q (w 0xf641d882990f2e 0x96c05d42998da2 0xec43cb8136933f 0xa661ec81190532) (w 0x8aa3cbc10115d5 0x47c49d49b9884e 0x26e64dc83c89277 0xc124e7c4290da5))))) (q (q (q (q (w 0x24ec1b683d50612 0x1b4412c84a30a1e 0x85c50b436d8d8e 0x247c4c184b70862) (w 0xdb4367869310de 0x1ebc2b584b5040e 0x20443528635139e 0xbd43648875129e)) (q (w 0x194c56686cb0d82 0xfe417586d10532 0xf244dc86c70066 0xc3a1b6c41f0796) (w 0xdb41e448759356 0x1e5c184874686db 0xa6432986d106da 0x17942e486748613))) (q (q (w 0x1b1c18486be8ceb 0xaae19383230556 0x2824184c4170f95 0x47c1ea8303064f) (w 0xaac1b687970456 0xbe408f83d48557 0x29c40b8436d861e 0x47c04b879300b2)) (q (w 0x264166817680b3 0x19cc1e683c51096 0x2ca1e2c7970556 0x57c12a816782ce) (w 0x1e5c1e2893b0116 0x2aa202cc67300b2 0xcc20b8a0904aa 0x16c4a7863500b2)))) (q (q (q (w 0x1a9418782f9062e 0x2b341eb86c713ea 0xaac14c86530da2 0x26ae2e882f08e8f) (w 0x1624dcc4171549 0x26c05a803306ce 0x18d402d89b91412 0x2d614c865300de)) (q (w 0x55432c830300b1 0x16c04d8171028a 0x1bc31a808b1276 0xf320aac2990ca6) (w 0x2d40aa8a09082e 0x5c205ac74705d6 0x47c04b83031232 0x2d41e1879700b2))) (q (q (w 0x194c02d806f0c6a 0x196205ac2ab0532 0x1df43c9808f15ce 0x26c0b88177028a) (w 0x18d412a83091412 0x4c409681790212 0xa643298673016a 0x2d615583d70d8e)) (q (w 0x1bec1608a250b55 0xb40fd860702ee 0x6bc477887f0136 0x1afc18486c91412) (w 0x271409686350212 0x1d1c05a86a500e6 0xa6432986cb0d82 0x1b4456683d70d8e)))))) (q (q (q (q (q (w 0x23c48e40b58556 0x5dc0a388430efa 0x55604d83d302e2 0x552184c94b1671) (w 0x1b3c19382ab0ce6 0x2d41c586350712 0x2d615583d70d8e 0x22c4dc87cf1411)) (q (w 0x24ec03f80d104aa 0x5e43b843c3816a 0xa2444c8af48cb3 0x25e448e8a588e8f) (w 0xb040ba81470dee 0xaa4504809b0e8e 0xf0c352808b1372 0x1afc01086590c6a))) (q (q (w 0x19cc36081091276 0x34414c86530762 0xaac1eb86c7016a 0x5cc04d89188043) (w 0xcc05b43c382ee 0xad40ae816502d2 0xb2c3be86f7011e 0x196431a86730786)) (q (w 0xf5c36380d10042 0x2d414c86530556 0xc5429b83128e8f 0xc5402386828ee3) (w 0x179a3c9c38b129e 0xf0c1bc82c10e12 0x11c07283150ae2 0x49436586c10002)))) (q (q (q (w 0x55419340e5817e 0x39434186ef0d9e 0x48c51c87930c6a 0x2d40108747024a) (w 0x194c1d886730d82 0xf5c3638acd0532 0x275a010c2ab0da2 0x215418a86cf06c2)) (q (w 0x11441fe839d0e7e 0x14c405b86bf089a 0x84c04c85210f5e 0xae442586f70da6) (w 0x57c0b28147053a 0x24433986c1025e 0xa640988652816b 0x5c40a386f681cb))) (q (q (w 0xc1402a80510166 0xc8c155867307a2 0x1a3a02ac0210122 0x1a4c1c48983168e) (w 0x1c2436486c10d9e 0xe7418480b682ab 0x5dc0a382c102aa 0x19cc08f809702e2)) (q (w 0x1a92184c091066e 0x2d402d807300b2 0xc243cb83c50212 0x1b1c56682990ca6) (w 0x109c15586d107ae 0x253a010c0550042 0x34422c83f9121e 0x5e4037838b01ca))))) (q (q (q (q (w 0xa6432980210c6a 0x1b441eb86c7159a 0x252c42540218556 0x19cc3cb809102ca) (w 0x16604b80b680ab 0x96c048805580aa 0x194c413863507f2 0x841158299085e)) (q (w 0x1b1c1c486cf06ee 0x1b4a05ac2ab07ae 0x1b3c05a88a303be 0xf5c36386cb0712) (w 0x84115842f0556 0xe7412d8054816b 0x212c3f840558122 0xb42072c2450dee))) (q (q (w 0x5ae072816302d6 0x21bc36442458ce6 0x1b3c12282b90da6 0x114c1fc809100aa) (w 0x209c31a822b016a 0xf5c3638021085e 0x8614c86530556 0xf2202ac2f50799)) (q (w 0xd4417b40b5914e 0x3643ac422b806a 0xa5c1048228848b 0x364012878a8413) (w 0xb2c27c4229903e 0x203409642978dee 0xaae14986208533 0x1a5a184c0731359)))) (q (q (q (w 0x3fc155414f829e 0x106c533432781da 0xa3454843c3881e 0x45e08b8b12878b) (w 0x106e1428a7d050d 0x2c6a27cc955077d 0xcf44e6457186ba 0x2152310ca8b0ad6)) (q (w 0x51c0ba46838446 0x53e5ae814e82eb 0xa6a0a5c2cb0295 0x12a45a9429b872a) (w 0xf1625483c48597 0x2142275c55109d5 0x12644774697892e 0x1d660698ad48e8f))) (q (q (w 0x297a3c9c4931315 0x23e433a4797819a 0x1fc624f88728ceb 0x282a439c4950e69) (w 0x1b4a453c19b14c2 0xaaa477c66901ba 0x27bc28f490f8026 0x128435d472f8e5e)) (q (w 0x284c10287c89233 0xf8c299493b8542 0x4344ca49558a46 0x27ea4c5c131025e) (w 0x265451649ad8702 0x262c03480610ad2 0x239647281c69317 0x26e6147828d0509))))))) (q (q (q (q (q (q (w 0x1df4425808f02c5 0x11044e149cd859a 0xf6c4b288189387 0x14440c49658232) (w 0x46433e83db0276 0xe541cd8a069033 0x27864bf8a46939f 0x27962118553167d)) (q (w 0x5dc1ba822d09d9 0x2792116c11f0606 0x281a276c7cd139e 0x154c20889af0cf2) (w 0x1ad41668abc8823 0x153c39886ab0462 0x198c25a8349140e 0x1904211868b08be))) (q (q (w 0x1f34208873309da 0x11042a9842308ce 0x7d61af81f48823 0xd761ae835b10a9) (w 0x117e10d82230915 0x1352276c43d1039 0x5e432444d58292 0x3e407486128a9f)) (q (w 0x4f43d489ec81f3 0x1dc30946798272 0x3f433c407780fa 0x19e61f188b280fb) (w 0xf6403e468b86be 0x1aae37888f680fb 0x1bc61d583ad1101 0xeea355c0f50d55)))) (q (q (q (w 0x1df2378c3bf0de2 0xac40bb82750342 0x12c4798453085e 0x1bc4068813500ee) (w 0x1d4c34f87411022 0x1c6c08d803d002a 0x110434e404b80fa 0x12c39483db0276)) (q (w 0xbec39a404b8236 0x176c1f383008f53 0x1ea423685e70b36 0x23cc558831505de) (w 0x1c1c3a083fb0802 0x19f439443e78c92 0x1dc02886e907ce 0x99c02589bb00b6))) (q (q (w 0x5435589190d76 0x1f438d811b007a 0x4d40188612802b 0xac413a8119111a) (w 0xfc200ac01501f2 0x543a7404b8756 0xffc2038390802b 0x226c2bf869880fb)) (q (w 0x14741d583ad0642 0x9d637b893081f3 0x15aa1f3c0210da9 0x94c12443f187f2) (w 0x94e20188128493 0xcb6191832d0859 0x186419084bf1419 0x15ac1e285328d57))))) (q (q (q (q (w 0x12843fa43c58a42 0x1e76047879c8e0f 0x228a3d4ca430b31 0xe7c23147f5876e) (w 0x114c19e852e9027 0x1544546481d880a 0x26be17689f49233 0x215a13ac77304e9)) (q (w 0x154433987738572 0x1ac04683be9377 0x18841d683170086 0x1fbc1fa838105da) (w 0x245c38486c10942 0x14bc10386cb118a 0x148436284030a66 0x1b4c27886d10d7e))) (q (q (w 0x26ba4e7c6c70daa 0x10c43f789af8702 0x1b2c25088111146 0x14cc29782070d82) (w 0x1b1420186d10a42 0xefc462889293cb 0x20fc33683410a3a 0x148420186bf0d96)) (q (w 0x24d442a49ef840e 0x273c4f286a493f7 0x1b5427889bb0da6 0x26a24ddc6c70d4a) (w 0x18d4151817901f2 0xaa410381810b82 0x1ebc2298937126a 0x155c057856b1022)))) (q (q (q (w 0x19cc295840302a2 0xe2435f86c10d96 0xf3a057c6cf0d8e 0x1cc4fa830105de) (w 0x162426c817b0fba 0x16a434785970bb6 0x1afc36086cb126e 0xe2422984311022)) (q (w 0x34402d88f6879f 0x26bc1df86ef0ca6 0x1b221e7c3cf05da 0x2d441e7844d0bf6) (w 0x2adc36286bf015e 0x1a944dd86cf0da2 0xeb434c40af8d8e 0x18c25943cf8a3a))) (q (q (w 0x1b042cb855f035a 0xbb455849a98d7e 0xbbc18082de939f 0x1cbc13289a90002) (w 0x13642a28541079e 0x176c236868f1316 0x217c21984030af2 0x1f5c44f89ad08b2)) (q (w 0x1b043658389015e 0x1b3c55b86c50d7e 0x1b4435286c71376 0xb7e25c892a815f) (w 0x2be1f380af0da9 0x1afc20182c50789 0xf9e25180ae879f 0x204436086cb0fdd)))))) (q (q (q (q (q (w 0x1484299856b040e 0xcdc4538a7e8a83 0x27bc1df865301a2 0x143c019854105da) (w 0x19cc278825707ce 0x12d414e86c5015e 0x8429085330ad6 0x221c34984d70d8e)) (q (w 0xfd2019c6c70e12 0x1a4c34785490a2a 0x1c2401086c50d82 0x204456886cf0712) (w 0xf9e01986c70da2 0x135c2a882570f11 0x1b4c05785150a92 0x143e01983e709e2))) (q (q (w 0xfd42d486110979 0x1b2c1f384f10a1e 0x1c2440886c50d82 0xf9e01986c70042) (w 0x1dec17584a308e5 0x13c436280af0772 0xe0401182e28a1f 0x1b222a0c30f0626)) (q (w 0x2b34368477b8906 0x1e243bd85408f13 0x152402288810de2 0x14541d68283050a) (w 0x1b14365850f0a3a 0x1b1c01087091022 0x2bb2019c0330d7e 0xcc36783890d26)))) (q (q (q (w 0xce36386d107ce 0x16d437780a50475 0x7fc16585a705da 0x114c2a2891f15da) (w 0x1b3a1f3c38908b2 0x2bc3698673056e 0x70436583e7056f 0xb1416186d1015e)) (q (w 0x2be36383cf0d7e 0xf3c057849b056d 0x8436286c70066 0x10c44eb40338da2) (w 0x100c4c286d2815f 0xfe401086c50d8e 0x100c3bc42b78066 0x1b1c01986c5056e))) (q (q (w 0x7fc16542b78042 0x1e0c5088aed058a 0x1004364869302aa 0xcc36284030f12) (w 0xe2436880210d7e 0xce36382b70d9e 0x275c44d84b11425 0xce01986d482ab)) (q (w 0xca15bca7102c5 0x1a418b42cb87b6 0x11044de8032879f 0x18bc01943e78066) (w 0x4b421a87f48963 0x179c2d686fb0bfa 0x1b0436582ed05de 0x1afc03780330892))))) (q (q (q (q (w 0x150601086c48a1f 0x12c436981f50a1e 0xf840378317062a 0xddc1cf88a90c6a) (w 0x1e2436a803307ce 0x12c60868a9a87cf 0x108c019450f8de2 0xa7442b46c787ce)) (q (w 0x1b1c36985210a66 0x1b5401985550ce6 0x11a21f3c3e707f2 0xcc2aa82cb0882) (w 0x7aa165c3e70ca6 0x13ec27f81eb83fe 0x198c4ba86b487cf 0x1b3c01986a10582))) (q (q (w 0x1b4456886bf0daa 0x294c28044698596 0x12d4220846706ee 0x2b4421185530cc6) (w 0x1b4401986730da6 0xf12331c2cb0d9e 0x150436a467387fe 0x1afc16286728a83)) (q (w 0x29409546738daa 0x16d4400823b025a 0xa040db85a70b5e 0x30434b848b0972) (w 0x19cc52381f513ce 0x21542a0867d0ca6 0x221c51f82c3058a 0x1b2c364869315a2)))) (q (q (q (w 0xcc22486bf0d82 0x148436882cb0d9e 0x1cba2a0c6d50cc6 0xb8c1de465384c6) (w 0x13ec34681ea8cc7 0x1a5c2458a110f06 0x1b3c35f86cb0146 0x1b5434986c905f2)) (q (w 0xddc36882cb15a2 0x259445541eb8a82 0x1a941b38033062a 0x7ac31a83770d2e) (w 0x1b24349854105f2 0x1b4416586d515a2 0x6d41e241eb8d7e 0x121428985490916))) (q (q (w 0x1b24349854105f2 0x1afc36882cb15a2 0xd5c50e43678daa 0xffc2318a4707a2) (w 0x1b2c310836707f2 0xb040f584490d82 0x1b140198847085e 0x121428985490042)) (q (w 0x1b24349854105f2 0x1b4416586cf15a2 0x11a436940218daa 0x144c2a482810042) (w 0x1a4c568848b090a 0x1b542a082f90d92 0x8636886bf0596 0x14e2019c1a911c9)))))))) (q (q (q (q (q (q (q (w 0xacc01041eb89d6 0xb2e19f87ec8567 0x14a413182c30529 0x212c0728a6c867f) (w 0xf4620b882e86cf 0x11a60a9895f1095 0x1fba275c2cb0af9 0x15241b1857d13d2)) (q (w 0xb3442545398eb6 0x93c3be81748a83 0x214c42341758dee 0x19ce13288b68c6b) (w 0x1a4e08080ef0555 0x24da350c0dd11cd 0x4940e446a58df6 0x42c08687430f16))) (q (q (w 0x6bc3dc89ff0586 0x10f621e84d48d7f 0x24ec3ad881d1135 0x181c11244d58a42) (w 0xb1410e84e7036a 0x89611486fa843b 0x2aaa360c29f119d 0xa1c14289b90436)) (q (w 0xa1c10d8aa68d8b 0x5da363c25d0eee 0xdcc0b746c9888a 0x89c1dd437382e6) (w 0xb2c1d587ee8d97 0x14cc10383bb077e 0x24b2367c5210ffe 0xfe449946d18572)))) (q (q (q (w 0x284c10282728da7 0x5433446d58542 0x1de64458020802b 0x1dee3ad8a9d0f5d) (w 0x1d6a3c1c4051429 0x15c0bb47899036 0x1fd606c887c8fdb 0x20be13780d313c5)) (q (w 0x214e56d88210525 0x215e21084130025 0x572386c0ff0e19 0x3dc335485f9652) (w 0x222e4ac802090fb 0x1e5a453c8331361 0x157449e48a9808a 0xa1445482829157))) (q (q (w 0x19cc14448a984ba 0x11c2339c0cd050a 0x9b4238c0cd0542 0x233608c88cc916f) (w 0x243a33cc67908ad 0x27f420988cf8032 0x7446748e58842 0x239e2938a46919f)) (q (w 0xa1433984b91215 0x242e26f89d68ce7 0x242447689951475 0x10cc49b846d019a) (w 0x106421588ce91db 0xfdc06582e6921f 0xa1a065c3c7131a 0x2bca1fbc25d116e))))) (q (q (q (q (w 0x2a0429848b781a2 0x2cec2d5492b8542 0x9740668ac30ff2 0x140419d8a00925b) (w 0x10ec533433b89fa 0x18cc4068aae927b 0x257e158802092b3 0x2aea4b2c4b71635)) (q (w 0x2ae22ccc5650b32 0x46409c49758562 0x1b5e08c86d6931b 0x235217ac2f50795) (w 0x40402a48d584b6 0xac43b280209353 0x36409642b1853a 0x2c1416a49b180d2))) (q (q (w 0x24d42e042d985b2 0x26ee46282a30eb6 0x19d63ad889b0ce9 0x27961ae843308a5) (w 0x1adc35e89830d61 0x138446b84fe93df 0x1a437d86a691af 0x1aa449b81310256)) (q (w 0x24c40434a018d66 0x1440504a058172 0xdbc04788230166 0xdbc0508a048167) (w 0x2d043be86c8940b 0x14402b80b9073a 0x256412d80b3140a 0xbe4090866f06de)))) (q (q (q (w 0x5dc02b8a04940f 0x256448f836f0462 0xb0431a842f0242 0xbe424285130a92) (w 0x1ac450386b709b2 0x24842b540578d7a 0x148420186210c86 0x183231ac4330862)) (q (w 0x152490cadb1042 0x3745a6437186e2 0x19fe33f887092b3 0x82438c8910041) (w 0x3d401041038206 0x22462228a6681eb 0x1152502c44714cd 0x19bc5aa4a0787fa))) (q (q (w 0x8240b74a098122 0x134124814702c6 0x183404b8afb016e 0x252c504810101de) (w 0x41a026c0910cde 0x2de20f885713fa 0x82627088d309fd 0xa7c124c25f105d)) (q (w 0xb6242bc5211066 0x81436c42d98aa2 0x208c0b489cc93fb 0x119a127c77d049e) (w 0x11043e6829b0aa6 0xe0c18b429b8846 0xba41ea4a098596 0x64009801d0232)))))) (q (q (q (q (q (w 0xaee15d80209417 0x820ccc1990041 0x9ec010427784ee 0xa9e153802084f7) (w 0x8207ec0fd0041 0x99c083427d84fa 0x3fe07f8020820f 0x82076c0ed0041)) (q (w 0x67c01040e981d2 0x6860d08020833f 0x6920d1c1a30041 0x21b401041a584ce) (w 0x2236446802090db 0x82444c8890041 0x24440104895912a 0x25064a080209223))) (q (q (w 0x82117c22f0041 0x18e4010497392e6 0x28561338a6a8c73 0x8250bca650041) (w 0x269c010427984f2 0x27ce4f98020934f 0x8250ccb4f0041 0x99c477420f841e)) (q (w 0x25b64b6802091df 0x82193c3270041 0x1c340104015802a 0x864ba80208e1b) (w 0x201a05bc267016d 0x9c01283bd0a3a 0x17e086805e804f 0x291a133c5551245)))) (q (q (q (w 0x14842a4875b06c6 0x17fc06d8a4e92eb 0x19b421a83bf0a3a 0xc522ffc31b0596) (w 0x4b250dc35d03ea 0x15ec0874a1d8df6 0x28960c782728af7 0x9741438af91441)) (q (w 0x28b616187429443 0xb0c13880d9112d 0x9743dc8af9145a 0x28ee086810b035e) (w 0x2882525c0d91595 0x64c0c787b90586 0xa3446989ea9443 0x284c4f384fd09e6))) (q (q (w 0x148451f8855110e 0xa9e153827c89fb 0x21624f5c3d71665 0x226c44348598aaa) (w 0xacc2a88868949f 0x1954250883c90d3 0x20f636e8b430d4e 0x1b9431b8ad307b9)) (q (w 0xab416b825704aa 0x20f436e85530cee 0x85c10d82230dd2 0x86e1608213058a) (w 0xf762af858d02f9 0x7b4323888f1169 0x1cee0c7873a83db 0x20f607980e70649))))) (q (q (q (q (w 0x22d604c890f14e5 0x2ba52cc343097d 0x204422980af8412 0x126c3d7829f0ad6) (w 0x1dca52fc5210712 0x88c3dc4a618aa2 0x171c164421f843e 0x87c27f45c783ce)) (q (w 0x13da531c49d0466 0x14c252cc1e114b2 0x8cc53d4a658a2e 0x29b63c586e894d7) (w 0xb5a2a7c54f0cd1 0x34c2af4a718aae 0x19fc34e813a94f3 0x19fe1eb84410232))) (q (q (w 0x1182409c8130531 0x29ee1cc83d70aaa 0x299a53ec3931461 0x110453e83c314f6) (w 0x10ec450881294f7 0xf5c0848a7b081e 0x21d2207c67f0ca2 0x107c409c3c705d6)) (q (w 0x17c41eb83d505f2 0xdb2207c441081e 0x233c1e380cb05d6 0xa6451783770736) (w 0x3441e183d70cde 0xbe440940cb8882 0x1104065810907aa 0x19442f883c307ae)))) (q (q (q (w 0xf0c1e4840f0cfe 0x8b446e40cb87ae 0x27bc1608adf0136 0xdb61ca843f0cde) (w 0xf521cdc3d70efd 0xf0e14c81090eea 0xdb404d802f02b5 0xb041e18443072a)) (q (w 0x34421f832313de 0xf5c207867f0ca2 0x18ca0adc39b0196 0x1074175897d0886) (w 0x32c0ad86bb0622 0x19442f8840f0d6e 0x15a2065c3d70cfe 0x68413e415b8086))) (q (q (w 0x109c1ce804c8623 0x1acc44d86a6809b 0xdb61fe84050d52 0x148447f84050a72) (w 0xe5635983fd0d52 0x14cc1ca893b0d4d 0x32c35785211426 0x9a439743958d7a)) (q (w 0x1524500895d09ce 0x1aa4359836d0eb6 0x9a6150852111fe 0x9a43ec84bf0ad5) (w 0x1acc2d4857d0c22 0x148447f83b10d52 0x9a615080cb0d5e 0x9a21b6c431140d))))))) (q (q (q (q (q (q (w 0x1af41ca836d0f8e 0x1dda134c0cb0d5e 0xc5c09386a70dfa 0x297c35b825b0be2) (w 0x148420283810596 0x5e431986a90d7a 0x1c221b6c0cb0d5e 0x1fbc2b189350d06)) (q (w 0x12fc40886110c2e 0x22440bb43958a5a 0x47c04b82c106ae 0x1134490875b0cea) (w 0x1aa435983f907fa 0xf0e14e80cb0d5e 0x5e4319825b0ef5 0x1522207c0cb0d5e))) (q (q (w 0x1a9c44d841d843e 0x204420784310afa 0x1aa4359804d0786 0xa840bc86330a42) (w 0x15f2207c0cb0d5e 0x8241fe852d13ce 0x103c35b8a5f0712 0x32c35786a90d66)) (q (w 0x15aa207c2a10a42 0x126c02683950786 0xa841b6840f12de 0x1acc35486bd053a) (w 0x1abc13481790c66 0x1114502436d8196 0xe5c02b83748787 0x1abc53385f10136)))) (q (q (q (w 0x44a207c3c30196 0x96c1e1840f0292 0x88c48586b7009a 0x21543ad84d70582) (w 0x284c29983fd089a 0x9a40bc863306da 0x1abc35e85210cde 0x44a111c6a90196)) (q (w 0xcfc3534269939a 0x1341e18269027e 0x136337828b1086 0x25bc3eb8389094d) (w 0x209c319804d0d6e 0x1af414f825f04de 0x24da026c0cb0d5e 0x101406c804d1382))) (q (q (w 0x22c4299826f07f2 0x88c0f0829f04be 0x32c35786a90d66 0xf2a026c6bd0a42) (w 0xbe402d831305d6 0x17c408c88cd026e 0xf24213841714ce 0x13432883d901ee)) (q (w 0xf6407e898c809b 0x81c1ca40fd809a 0x232c23f84e8827f 0x17a431181e30c06) (w 0xcf449b89351376 0x204435487d908b2 0x1d6c38488871132 0x14cc3598207118a))))) (q (q (q (q (w 0x109c4a442238a42 0x9a420789ee84d3 0x135c11181790c66 0x14cc10388c5110e) (w 0x14841d886b30ad6 0x257c35e86a707a2 0x1abc07e86510206 0x1df207ec04d0196)) (q (w 0x47c04f81770622 0xd44577860d0786 0xfe40b28911006a 0x257c44683d101fa) (w 0xd6026866f0206 0x13621482b915b5 0xd435d84291351 0xd413c86ba81fb))) (q (q (w 0x1df416684dc8447 0x2440b5435182ee 0x19bc04b83510786 0xd435d82b90852) (w 0x10c41b4416b823e 0x1fa44c7881f1472 0x18cc4068179104e 0x5ac24d86a90d66)) (q (w 0x1abc410860d007a 0x1e6432884290196 0xd435d82b901fa 0x1e42065c2230d7a) (w 0xae406586b7144e 0x1ae401a86bb0852 0x14ec55186a6806b 0x2d0c2a986390ca2)))) (q (q (q (w 0x2362065c0350d5a 0x12d43d240fd891e 0x32c35780fd02d7 0x32e43786bb0d72) (w 0x3f621f83931379 0x119442d83991279 0x88e2aa83db13ba 0x147c4ca80c70531)) (q (w 0x11f417183211102 0xc5417782ed05fe 0x299c40683e1062e 0x1acc1bb8399073e) (w 0x31e01a86ad0d52 0x3f406384411379 0x215427282230ca2 0x17c431786bb0a42))) (q (q (w 0x31e35c80cb0d6e 0x4fa111c9330d6d 0x100c2b5881d051a 0x4fe290875b0c86) (w 0x1abc09f89330d75 0x1acc06586b7018e 0x1af401a86ad0d52 0x32e1ed8464818f)) (q (w 0x3fe04580ff02c9 0x247a063c0c70d61 0x18440ff84bd0936 0xbdc19b85a90696) (w 0x12d423984750076 0xd461c48aec8533 0xefa1b4c37b09f5 0x374454436d92c6)))))) (q (q (q (q (q (w 0x103e1d68a4c8787 0x8c05282ff00e9 0xefc377830f0252 0x100417689ad0ada) (w 0x275c0ff868f0b4e 0x10cc35c8351123e 0x1aa435983890862 0x136424880350d5a)) (q (w 0x7fc2d340758d62 0xe0c2fe84ff09f6 0x1aa43598a47086a 0x1aea0ffc4d90922) (w 0x1b6450682310d6a 0x13c42528473096a 0xb041f1892505d6 0x1ae406383ed0a92))) (q (q (w 0x1ac426c80350d5a 0x1d435781ff0887 0x11ca03ac6b1018e 0xdec17584fb096a) (w 0x31c25280750fc2 0x1ac426c849109e2 0x7fe29f86b080eb 0x7fe0ff82c30d4d)) (q (w 0x1196104868d14a1 0x1ac426c84910712 0x119626c8464891f 0xd6c1c18443148d) (w 0x124435486b308ca 0x1d424786af0d62 0x1a9a03ac0c703fe 0xe8c35d41ff858a)))) (q (q (q (w 0x1adc33781ff110e 0x1ac4273821300ea 0xbb41c0830e83ff 0x110e45486a68747) (w 0x291a111c0750445 0xc5418b835f05da 0xe7c533880d07c2 0x3f44de83770732)) (q (w 0x10bc35486b30ca2 0x1adc35c8495018e 0xd435686b100ea 0x31c21780cb0892) (w 0x1594501808c8197 0xc5c1d680230252 0xbb41c0866d135a 0xbfc10386f10fde))) (q (q (w 0x100c32186350ad6 0x148424a84310866 0x1abc2aa80ca81fb 0x7fc11186bb01fa) (w 0x1acc03a86b70d72 0x31c01a86ad0d52 0x11c3ef40758d62 0x234c10a8a50818f)) (q (w 0x11cc48184748197 0x1d603a86bc83ff 0x1bc210ac1a304f9 0x3444b98223807a) (w 0xe7e01a86ad0d66 0x6541d582ed12ed 0x1fdc1dd83bf005a 0x6cc461448f81ba))))) (q (q (q (q (w 0x6ce08689b90512 0x168c2ff89830d55 0x170415181e30c06 0x36c0d98801132a) (w 0x231444c854b0a1e 0x1aa4359848f0d4e 0x15ac2908533040e 0x1ab435e807507f2)) (q (w 0x1de432844bd806a 0x16ac4e486b089bb 0x1aa435986f1074a 0xd4356807507f2) (w 0x1143bb453986ae 0x4643ba40458f72 0x14e402282c10cfa 0x194435384dd053e))) (q (q (w 0x14cc2b58207097a 0x299c1ab86bd0a42 0x108c21084130d76 0x104e03a83f90892) (w 0xefc56482c10885 0xcdc1768119085a 0xa7c09f8395085e 0x1ebc2b58a5f040e)) (q (w 0xfe435486b30d7a 0x1ae401a80750d5a 0x194420986af0a56 0x8ac1a6885e8847) (w 0x194421187788887 0x1474449883e8847 0x1c2444083b909f2 0x143c46280d50366)))) (q (q (q (w 0x1ebc10386b30d4e 0xd435688110ad6 0x15ac1038811091e 0xfe435486b30f5e) (w 0x1abc01a80750d5a 0x108e35e84230826 0x129426c829915d9 0x10c435486b30d62)) (q (w 0x1d41fc842308a6 0x1ae427886bd0712 0xa6601a84130d5e 0xeb402180df0bc1) (w 0xe8c1df86ef0d0e 0x12f61c482ed07ea 0x10ac53383570531 0x108c35d80750832))) (q (q (w 0x13761d286f08533 0x24dc26e80450d4d 0x299c1ab86a90d66 0x108c35d84190856) (w 0x1ab403a83f908a6 0x1af420986af006a 0x120c3dc86a68a1f 0x114c2a2850f0746)) (q (w 0x1abc35c85f107f2 0x1d435886bd0826 0x1832287c0350d5a 0x14e641681191072) (w 0x137404d8651007a 0x10bc227893712b2 0xd435686a90d66 0x18cc1c0837706ae))))))))) (q (q (q (q (q (q (q (q (w 0x14e4328453f8716 0x26c1ba80570606 0xddc1c58633088e 0x299c2f884d70a1e) (w 0x1aec03a84190856 0x104c35786b90846 0x1454183848480af 0x1ab429f85470a26)) (q (w 0xe9449b4303806a 0x12141fa83bb05fe 0x2462183c5130a2a 0x4641b98157028e) (w 0xbfc37880dd0ca2 0x299c1ab866f0d66 0x1ab41fc84190856 0x10426e450f806a))) (q (q (w 0xe8c18a848b126e 0xc1c2a482c10a1e 0x17c402b830308a6 0xfe435486b30d72) (w 0x1ac41ab84130d5e 0x10ac53382990d6e 0x108c35d80750832 0xd635e80350d5a)) (q (w 0x204401a839f1111 0xfe435e84130d5e 0xd621186bb00ea 0x15e1df83391699) (w 0x2b1203ac3890815 0xbdc0a742998942 0x12344d3414f8022 0x852181c4a1006a)))) (q (q (q (w 0x18f2183c12d01a2 0xb1420e429b8536 0xdc60808370873f 0x56a1d1c6810cb5) (w 0x56e18b830f0046 0xc3c01180430119 0x100c3ff408d862e 0x42c08685588817)) (q (w 0x27dc020841a8827 0x164c2ce84130fbe 0x24ec58340419576 0x24fc36d4419858a) (w 0x108e2218164883b 0x205a020c25d0081 0x67c01a4443808e 0x143e3618510833f))) (q (q (w 0x23820edc1db0069 0x3a413d4511892a 0x3344f280f881d3 0x14e61c48b0a81f3) (w 0x1c7438b886b123d 0x26b43c084548a7f 0x1ee03d80348aa7 0x1086210839913b9)) (q (w 0x246a0ebc1d70069 0x11144ab456d851a 0x944108459d888e 0x178626589be84a3) (w 0x22f22f8c21b13d1 0xa42b745fd896e 0x1cca306c0450bff 0x582311c4910936))))) (q (q (q (q (w 0x2102076c14501da 0x259c24786f111d6 0x1fdc3da862d0402 0x18be24d80cd01ba) (w 0x1bc44b488eb0259 0x259c1d682ed0bce 0x18b41dd83bf12fe 0x68c31346338936)) (q (w 0xbe41ea827d023e 0x18cc0688129062a 0x10bc317888d12be 0x1b84066845908a6) (w 0x1b6c36f849b0712 0x18403489068c5f 0x126c1de86ef0a2a 0x1d8c14888e28c73))) (q (q (w 0x1d542f3857d0302 0x140426f84d909c2 0x18e41d9816b06a2 0x1b8406680dd0dd6) (w 0xfec20083f90712 0x136436f416b8936 0x1b9c29e84b506a2 0x5ac15986eb07f2)) (q (w 0x4841ef862f083a 0x5ae36d86e70892 0x22a41d9c0450de1 0x18e625187848c5f) (w 0xcd2328c2f911c1 0x2162337c43b087e 0x29c4c5467587ae 0x28cc19b83210722)))) (q (q (q (w 0x21fc33a860f05ee 0xc4c1bb83590c52 0x1cc38284a113ea 0xb7430582930556) (w 0xd6622482eb006a 0x7c1bb806f062d 0xfe42aa846b08c2 0xf5c5ac84b50a5e)) (q (w 0xb9c175866f05ee 0x142a1c8c2ab0a42 0x13141a284ef0aaa 0x7c430f83910646) (w 0x1c14314849505ce 0xaac4e386130556 0x7c617380951206 0x2b9430983590ced))) (q (q (w 0xaac0f884a3012a 0x181401a41f185ce 0xaac481818b0942 0xb9c34d848d05ce) (w 0x53c1a689848647 0xb9c155869f0986 0x3441158422829f 0x8ae40283bf053a)) (q (w 0x183c0a7852b0806 0x53e0f8863b05d6 0x3644b488af0ad1 0xc842f3827d01a6) (w 0x284c20283fd053a 0x3442908a2b0ad6 0x25431484b50d46 0x240c0f8863b0646)))))) (q (q (q (q (q (w 0xb9c30582dd05d6 0x9ee481827a868b 0xff429189a31219 0x3642b486190642) (w 0xbfc1c0827b01a6 0xd418489f505f6 0x18a41a28b590946 0xa4c15580d1012a)) (q (w 0x18ec17582dd0c16 0xc8c173870503e2 0x128c4fa8034868b 0x12d41ca8b59067a) (w 0xa8414f861f0ad6 0x182c14982ab104a 0xbac19182e705ba 0x24121a6c1f10c76))) (q (q (w 0xc5a1acc9f508a2 0x75402d813108a2 0xd6401a84a304b2 0x62c48182ab069a) (w 0xc8c173894f003e 0x7c60f8863b05d6 0x53c0f8810304f5 0x7c61738345012a)) (q (w 0xaac0f88b210d3d 0x115a0a7c2e7029e 0x15442f041f1861a 0x11ec0d286130556) (w 0x53c15586390986 0x40c38641a58c26 0xb9e220859c84f7 0x28d2191c39d11a9)))) (q (q (q (w 0x124c53543458952 0xd660a78a18869b 0x1fba1c8c4ab0f6d 0x150423443958952) (w 0xcd619a8a0a8847 0x242a065c2190195 0x100c03e421989c2 0x7ae2a881ea80fb)) (q (w 0x9a116c09f0459 0x3343c3402781b6 0x11a606e879688c3 0xd2125c24b0069) (w 0x66401a424d849a 0x8fe11f80348333 0xd212ac2550069 0x128c01a425784ae))) (q (q (w 0x96612c803488d7 0xd2121c2430069 0x20c01a42418482 0x20604080348107) (w 0xd203fc07f0069 0x6f401a407980f2 0x66e0cd8034837b 0xd20e7c1cf0069)) (q (w 0x74401a41d383a6 0xd60ea803483a3 0x21a0eac1c10949 0x21a430940878382) (w 0xb9a0d2c2ab034a 0x22520e0c42f027e 0x1d1c4af812d031a 0x18ac08486bf00e6))))) (q (q (q (q (w 0x187c0e0833507aa 0xba414982dd0c16 0x6941958331064a 0x187a0e0c6270c52) (w 0x119c1fc83358ad6 0x4fc57c80fc88cf 0x182c33e89570c3e 0xba40d2829305ba)) (q (w 0xa4e1958331064a 0xaac149826707bd 0x99e313860f0e0a 0x11ec25a850708cd) (w 0x1d1c2208555031a 0x99c3bc862b07be 0x11ac0e0814f0c4e 0x183c24681a50c52))) (q (q (w 0x2dc1e341c18556 0x284a05bc43707ae 0x33a133c2a10e76 0x187c51d862b07b2) (w 0xb7430587df1586 0x9740d781a5029e 0x18a431381c1019f 0x18ea192c2ab08d6)) (q (w 0xfe41ac83c707ae 0x11ec25a861f0ad6 0x21b43158747031a 0x18a40e08627064a) (w 0x694155814f08d6 0xc960c684788383 0x18ac313814f0e8e 0xa4c3bc43318382)))) (q (q (q (w 0x33c43642938c4e 0xcc431382930c1e 0x11e2067c629029e 0x12d419a4293833e) (w 0x53c0d284730663 0x29a414e89d0866b 0x95c0d2818d0336 0xcc423b44378556)) (q (w 0x53c1498403086e 0x1e2c3134331834a 0xcd41fc83cd01a2 0x53c1498479031a) (w 0xcc60e083310c1e 0x183c06e83250f15 0x19f431580b70c4e 0x33c14983310c76))) (q (q (w 0x70419582e9029e 0x29742a440b78e0a 0x11ac23c40cf89ce 0xa4e0c480b68383) (w 0xba653487c504e5 0x2560908095016d 0x14c41fc85171051 0x63423d84b50a6a)) (q (w 0x1afc30f42e985d2 0xb7438284970c4e 0x18a404a862b0c16 0x19bc4d08084864b) (w 0x95c31d80350aaa 0x3743ff83f90806 0x11dc25a84c50316 0x11ac0a780b70312))))))) (q (q (q (q (q (q (w 0x25431582ab064a 0x1bcc3144035834a 0xa8414f826b0392 0x1cc48280d305d2) (w 0x19c0a7860b05ba 0x69401a860f0942 0x21604a862b0e0a 0xaac04282930381)) (q (w 0xa741744085829e 0x11e423d85051286 0x53c15580b70312 0x7c0d280350c1e) (w 0x254315808502f2 0x155422087d4803f 0x7c31d808587ae 0x7e15580350c1e))) (q (q (w 0x9da01ac9cb0ec9 0x27cc0c4895f003e 0x11ea0c4c01f0556 0x187c2b584b50526) (w 0x18ec0d28359029e 0x9c20a7c01f0312 0x62606c812d004a 0x15920c5c4130d89)) (q (w 0x11b20d2c80116ca 0x70622c84570866 0x10cc22582090af9 0x11da149c521080a) (w 0x2ea16ec4c505e6 0x39402c42e984aa 0xcc626d8368864b 0x179c2ea837b1635)))) (q (q (q (w 0x1a403089690ad2 0xd660178086866b 0x222a1b4c2631091 0xe343f84437833e) (w 0x12361fe84d488cf 0x97c4588b1d04dd 0x124e2ca85a7053e 0x10e02180470259)) (q (w 0x5da251c44715b9 0x75a252c3d506de 0x1c120dfc1db037e 0x5dc0a281471566) (w 0xac3c541d782e6 0xa7c574402b805a 0x73c074814e8987 0x253226dc07b0102))) (q (q (w 0x95c3d544ef80f2 0x141e17789008a0b 0x13c0fb819903b5 0x17340e84199837a) (w 0x7400c801e837b 0x6640e9450b8026 0x64009814e8333 0x661c98013803a)) (q (w 0x270c276885b0025 0x1084009401d87ae 0x8421c9c85b10ba 0x10860cd808f049a) (w 0x13b603d8081003d 0x1b74372816b0ca9 0x35c1db815a82d7 0x17360fe884c8b3b))))) (q (q (q (q (w 0xc5a2f0c2c10785 0xef401283ab00ea 0x37c015878b077e 0x62c2c94075819a) (w 0xbac115418b9576 0xf940f7422b8806 0x76c040814e83df 0x285c15382430332)) (q (w 0x67c074846b01ea 0x4244978aae8333 0x209c32c806f085e 0xf9620887348487) (w 0x259c198852d0c59 0x104604d80128663 0x74a13dc27b04f9 0x6dc3b44605834e))) (q (q (w 0x974066818a836f 0x218a0c5c7f30eca 0x8c3c5406580ca 0x182e01586ef004a) (w 0x13bc1b3807f003d 0xb44089815702a6 0x104c53a401f84aa 0x334112812a8227)) (q (w 0x55e268842082a7 0x8961ff852d0675 0x6c0088017029d 0x5e08a80948023) (w 0x296a00dc25505a1 0x1fe43c584c30542 0x8441a483a08677 0xd2604780bb0f9e)))) (q (q (q (w 0x3343058389152d 0x108624d86648743 0x2ea307c0dd0815 0xa62309c08f049a) (w 0xbfc55f42998362 0x189c30584608c4f 0x29ca314c49d13fe 0xc52315c90f14de)) (q (w 0x18b61bd806305fa 0x18e614f85250c85 0x2d9c2af86c10b55 0x8cc560463b819a) (w 0x1f8c08584708cdf 0x1bec43c46759082 0x19d606688410cea 0xdb6201836d0815))) (q (q (w 0xc4233bc0630391 0x134440442bb8576 0x2412188c2b30342 0x1f72268c9091002) (w 0x196c38783df125e 0x4942c984b28cff 0x1952341c7150826 0x2b5c29a469b8ef2)) (q (w 0x118234fc403100a 0x2d9c47d803f00e6 0xfc25081ca807f 0x2d9c56187fd0fbe) (w 0x33447d825d0c72 0xfe295840301c2 0x158c2cd83f30065 0x145c29286110c32)))))) (q (q (q (q (q (w 0x384299869f1006 0xa8a019c52b0806 0x71c0cb85970b7e 0x14ac20180e1153e) (w 0xefa019c033051a 0xa1a0cbc1d90e46 0xca132c265017e 0xce2018197007e)) (q (w 0xc34038817b08b1 0x17242c781a500e3 0x71c0e681ad0592 0x3344028535040a) (w 0x7740f08403032e 0x3542c78070834b 0x6b416486710b92 0x71c0e6840b0eba))) (q (q (w 0x3340d28201040e 0x7740f08403032e 0xce250803f0066 0x14cc29884070689) (w 0x18e45b387fc807f 0x100c07080cd0f72 0x23c12840718a56 0x65e12e8ac281ab)) (q (w 0x69629982070a5d 0x18e403882170b8d 0x23a429580e111f6 0x28742d541c78806) (w 0x1e403f82aa839b 0x85e20a8012840f 0x4c0a7809109dd 0x1fb418242a386e2)))) (q (q (q (w 0x26a415542c986de 0xc160bc898e8557 0x22643dc80450741 0xdc64b4831286df) (w 0x1f7a1f9c67908b1 0xe5427b44158df6 0x3ec04a452583c2 0x3ee57783cc812b)) (q (w 0x1f2a298c7cd0e95 0x1f5c22c842f07f2 0x14fa298c5310712 0xe2422c840314a6) (w 0x44224852b0aae 0x15ac4d183948a6b 0x100c29088110b7f 0x1f1c29a87170e9a))) (q (q (w 0x1d4a298c3e10a62 0x33429845c98f9a 0x39c079861e8a63 0xa5c3d981708c3f) (w 0x2dc116809f074e 0x83427688f701e6 0xfe421784490232 0x1f5c1c4863988b2)) (q (w 0xcbc32f46718022 0x10043358389019a 0x1f5c22c83e30806 0xd5c1c486710cb6) (w 0x18e600886388ce3 0x20c56e86130ef9 0x46431c83770a72 0x2da309c011085e))))) (q (q (q (q (w 0x834116809b105a 0xddc29c8011088e 0x184c22a845707f2 0x14c400986710cca) (w 0xd5c3e688ce8a63 0x20ec1fd87810ea6 0xe243ec87d7070e 0xccc3a6870b0e3a)) (q (w 0x25a40ca87588c27 0x24dc2cd80270b9a 0xe1c0e08131146e 0x1f5c4cc838901ba) (w 0x16ec121823a8383 0x32c1a88a4103ca 0xe2429f871110d6 0x1f5c21987d91332))) (q (q (w 0x112409083df0382 0x70629886130666 0x165c4b48a850eb1 0x198a0f2c027126e) (w 0x90e22b8379061a 0x28dc013806103ca 0x28544d680278262 0x184c0e087170dfe)) (q (w 0x70629883330242 0x18642cd819510c9 0xedc27d8a410982 0x1e044a8836305de) (w 0x100c1fd8745066e 0x1c743eb838908b2 0x1b7a186c0cd0382 0xd8e1c4832f865e)))) (q (q (q (w 0x1fe43c585cd0329 0xcdc1b1860b070f 0x100c49b85970712 0xc841c484590b3a) (w 0x1f5c21983370862 0x7041868333019a 0xd8c29a840c86c7 0x10c419985a90bf2)) (q (w 0xc343eb84590866 0x3340e083370712 0xd8e23f840e861b 0x15b408785290c06) (w 0x1fe43628201054a 0xf4372825d0f16 0x1ce433288f7107a 0x1cc400885c10e9a))) (q (q (w 0x100c2ce820d09da 0x10bc332845907f2 0x227c2198321126a 0x1ce406689370af2) (w 0xba2206c3370e9a 0xddc29c80830122 0xada174c665081a 0x1d2c120824d055a)) (q (w 0x100c04180910176 0x11541bb853907f2 0x1c5c33282e908ae 0x90600881c1061a) (w 0x1bfc3a68a15004d 0x484199830d0e2e 0x9e0e083370482 0x11ca0e0c8fd0a09)))))))) (q (q (q (q (q (q (w 0x4c17584c908d6 0x1e043e6835712a2 0x11641f184030ea6 0x4a120c9ad0e8a) (w 0x2e42a9809b07c2 0x192c041825912a6 0xddc1c583790896 0x702120c7450482)) (q (w 0x4a0e0c75309e2 0x254c05c809b0f9a 0x192c3a9808304b2 0xddc1c5837900fa) (w 0x19ac120845708aa 0x9c27887450e3a 0xd8c0dd4241819a 0x180c5088699008a))) (q (q (w 0xa9444d81e30a52 0x9743c587f90402 0x154428241e3819a 0x78c15bc6e9055b) (w 0x16842e0859d05d3 0x24dc49a83210af2 0x10cc4d6889f019a 0x1d02186c4590806)) (q (w 0x1164201830d055a 0x15e421982e8861b 0x24d42e089370b42 0xeec28a85bf019a) (w 0xba621980cd09e2 0x8340a2832d12b5 0x23dc04184ed0232 0xf415682e901a2)))) (q (q (q (w 0x334224893709ba 0x10cc21789ad113e 0x382106c30d0896 0x112c10682e9855a) (w 0x100c0f1420d861a 0x33419084590b3a 0xb4a0f1c9ad113e 0xb0420c86690aa2)) (q (w 0x19540f1844b0c5e 0x15e42d085c104ae 0x8343308937126a 0x26b406680270866) (w 0x2aac3fc41e38482 0x6f4478420d8f16 0x56405b82db00a6 0x27b409a80d101ce))) (q (q (w 0x20c4cf80b90116 0x13c412b82ad0c92 0x115c1bb80538022 0x6f44998668837b) (w 0xe2c1bc83f900fa 0x78c58a845708aa 0x1f6066802709e2 0xcfa0dec4110171)) (q (w 0x15f43bb80c5053e 0xc841cf889b0b0e 0x1b6c3e385211276 0x10cc21882ad0e36) (w 0x4d2062c713019a 0xb0408c801b02b2 0x2ec156871b0eb6 0xe2c31e808304b2))))) (q (q (q (q (w 0x196c062845706ee 0x6e013824100fa 0xde4009883b0b91 0x1e040f8407d86ae) (w 0x2d3417183fb077a 0x192c12c895300fa 0x26b406e80cd0e8a 0x184037806900b6)) (q (w 0x1e5402086e080fb 0xf5451b82f903ca 0x4244d680cd085e 0x37409880690eae) (w 0x31458a8242818b 0x4c4034806100fa 0x2e203ec0dd135a 0x2cf404d839704b2))) (q (q (w 0xcdc51c801300b6 0x1c4c38d88b30f9a 0x29e40a940b98dda 0x24dc36d846f0452) (w 0x1c7437687130f8e 0x254c0de40c580fa 0x207c37d86da82b3 0x9640ac805b025e)) (q (w 0xe2c1c0863d126e 0x2e43e6845906ee 0x10cc21880c50e36 0x1f438e86ed0e26) (w 0x6c224812107be 0x154436840b9804e 0x314246871a818b 0x18f41fc824f0db6)))) (q (q (q (w 0x209c22a837706f2 0x1c4c37680b908ae 0x4841ef807d0e3a 0x4401384490036) (w 0x10cc29085be8037 0x88c30f40278862 0x13b447b807d81a2 0x18bc1608173028a)) (q (w 0x10bc3a281190dd6 0x55c4e840b98cd6 0x2942ab864b0572 0xd7c11883150fca) (w 0x11243a680b90182 0x306008844f089a 0x158203ec74500f9 0x76c47b818d01a2))) (q (q (w 0xd7c18a846b00b6 0x113c06082570172 0x4a05cc66b089a 0x9644a98159072e) (w 0x166c2ce83868183 0x100c03a838908da 0x24c269821080eb 0x24e00882b913a2)) (q (w 0x7dc271828b14ad 0x8c4125823f123e 0x1e2c2e6818d0126 0x31600883890ff2) (w 0x3441db89d511ed 0x1d41ab88cf018a 0x100c3a987cd0dd6 0x114c3a683890e8a)))))) (q (q (q (q (q (w 0x193203ac74d0712 0x20c4cf81350116 0xe2c1bc864b00fa 0x704201845306ee) (w 0x33433580b900ea 0x1bc401e80b680eb 0x4406880e701e6 0x2de0a284ec80fb)) (q (w 0xcba05cc8f702c2 0x31620083fb0806 0x2a220dec9d309fd 0x1b940628b4709be) (w 0x33420186e90572 0x31600d807508a2 0x1fe43c582010549 0x1bba0e0c5c30b3a))) (q (q (w 0xf9c10680a5076e 0x2d1c26f82c509fe 0x113439f840308a2 0xb1410f854c83c7) (w 0x3440f8c20d03cb 0x78c3a582b90172 0x31439f81c108da 0x100c22883f9019a)) (q (w 0x6c03a844d162a 0x31420182b6818b 0x342bd87de818b 0xc3c17d82fd0b46) (w 0x83406b80df076e 0x1cfc0e0846d03ca 0x11342018b15018a 0x6c03a80cd08a2)))) (q (q (q (w 0x46441584ec818b 0x1b8403e80df91ee 0x1bba120c0751022 0xf9c44d80a505da) (w 0xb0c1628a4109fe 0x23dc05b8172814b 0x10bc31782c10232 0x5a05bc81100fa)) (q (w 0x2ec09a81170116 0xddc29c808304aa 0x1f412080b708a6 0x1cba00bc0751022) (w 0x56c5b082ed076a 0x1a1a003c25d000e 0x106407e82ed0bbe 0x1f61628811004e))) (q (q (w 0x5ec2c7841900a5 0x114c1bb838b0c5e 0x1d44088017016e 0xba419940178482) (w 0x5e00d80c5002e 0x19940a481df0025 0x3441ab81e302c2 0x7940e0820d08da)) (q (w 0x19a415c86550e7e 0xfe4228844d0806 0x19a2029c661019a 0x2de14e82b90f5e) (w 0x10c431785450149 0x2044066838908a6 0xb5c2a88668814b 0x113c31782c100fa))))) (q (q (q (w 0x19944088661019a 0x16b40a0804a80fb 0xe040bd858b0b02 0x1f4229873f0716) (w 0x1954052866504ae 0x14c5b38811016e 0x6c03a80170cc2 0x34405c4017819a)) (q (w 0x6f2025c20d0572 0x1572029c2c10a8a 0xf0c2bb83bf0056 0x97406680450d32) (w 0x1e3c3b1407596ce 0x1734407826e80fb 0x11b42e5857d058e 0x10041fd80cd01ba))) (w 0x137c052c8d700fa 0x1f603e88d707ce 0x1fdc3da8201091d 0xb79022))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,37360996099469839449378793362080427439651482148882),(5,122603130593312),(6,1805979735667294212),(8,163),(9,14631420108),(10,138546787024920),(11,524923150500404242318006485016),(12,1085491219885859020),(13,64077533020068875088494624),(14,140753663434965),(15,67102393481023342539874344),(16,1531956),(19,2576175538527085534362489475055669),(21,37936842579973),(25,20937876534428224466100381654593175593),(26,9445525646006643236889),(28,127557577244821),(31,309521886191296826383117172780),(32,252565460123102331798292733956),(33,39034340671495),(34,34088551882759),(37,42041297875657900480781566945136066600),(38,139102516289669),(41,56824199503846232310808639),(42,120960574455941),(43,262471096758663081733174534164),(44,936845489248239751),(46,508963937195270151),(47,247720521171632135),(50,508963937061052421),(51,238713322386694149),(56,2535541386516041477569866304397316),(58,3394583749619435872280),(59,9297848144166682435708),(60,79723788034088),(61,84121834545192),(62,95043005503199349960694578666256626554317414959620112),(63,79723788017704),(64,84121834528808),(65,84122371432488),(66,16175079637),(67,684622468900487209),(70,31435023095305515644919826),(73,139101979672740),(74,959350843269857414),(80,14027382918),(82,11601929382714764399498849934845779621875531816985),(87,1416267481563174156626793712776967084910854202),(88,3837386691972967055367),(89,109413219541137),(90,990909025942962200),(91,21103644608691702610871544537808052244),(92,8117414153284720435240),(96,1085487366695616552),(99,319785813670150151),(101,572014334193311791),(102,67),(103,4686022491058282971183),(106,8892393596405767504017),(111,84122572070952),(112,16912310364),(114,990889235673391244),(116,90170222338100),(118,120958896726068),(120,84122706968597),(122,10268876852),(124,172884213733446484913037022741950045192216),(125,990911779084812436),(126,172884214037719771400895155008103600635950),(127,990895281846394932),(129,14295408692),(130,14966947960),(131,7822104116319625445429),(137,163424709539183540252014993412),(159,314474553042897654390150832194),(165,16980074643),(167,9798992004),(168,68727060734029),(169,14646962521644095184916),(170,95044101707482679754669114417793877702729621251219502),(171,1139514071428767784),(172,8892312542607792283784),(179,6493952054910864425096),(181,1080987070099554358),(186,999896434928132238),(191,27112816739),(192,26643054691),(193,1837535725022232626),(194,26106183779),(195,26374619235),(196,238718269719232517),(197,307041169413188315497984368644),(202,1315075283132653572),(203,562980193548214313),(204,1085456580906221608),(205,11611185192),(206,103913848496181),(207,11073388584),(208,11611185204),(209,11074052148),(210,68727664771117),(217,262462028929455148593148272647),(219,3837386676579804037127),(220,262460819745340580137078677510),(221,10847144907794660253702),(223,1044925282631335976),(224,67959296560814315642311659511911735349),(227,311998672410829972944395313193),(230,17613609726801645310645864016870703108),(231,128104178720808),(232,792724804889280552),(233,1044931881714614312),(234,16108036137),(235,67102393526068135242793080),(236,468412297619251205),(237,1044931881580167208),(239,16980517069),(242,572008833413980207),(243,1806001728584532012),(245,9335137998563561824418),(246,779200809988456464),(247,53882311630898),(248,314474250590027757209719840788),(250,69827377619015),(251,102266259734690),(255,129757942530182),(259,1080944184649654312),(260,4686022496006152257583),(261,11073994836),(262,37480611379036149355233300),(263,1080994216388567092),(266,103364026212404),(267,1139532216055480524),(268,314474553079813667132507963450),(269,4686031507602916499503),(270,4685941425712012869679),(271,61026586763311),(272,1080933736537448515),(273,4981098332045319979028),(274,170159960915535336206920132221527258431532),(275,2535563671855448907461402672087084),(276,247727118711201797),(277,76170591731938091172896853),(278,1080985970319941767),(279,140748361179188),(287,11879702568),(290,14499438108649850052614),(291,139104395600034),(292,163426221249918931394223087622),(293,11879686184),(294,97318390079528),(296,8892393596405767504012),(297,1004371442890612768),(298,11879456808),(299,16174686248),(306,30239120072723),(307,38388006927186405009727496),(308,959379433189441681),(314,68010120971497629306437765),(315,12617809972),(316,16980287540),(317,846766898892406836),(318,103365100077108),(329,1416267480067650672120021707233110163949305900),(331,797226204553945230),(332,544992182982221831),(333,1139534415010627600),(337,65894316409810980351123496),(339,102815344263220),(340,17181196433),(341,1080984871143358598),(342,16980516904),(343,12752224443),(344,103909553528857),(345,16980090932),(349,11611045940),(350,1010193228048634083570570797104),(356,122059616739518),(357,68727664648261),(364,139104395706530),(366,1085495067840979108),(367,563012081197359145),(369,32039670540121858879045636),(371,14966947936),(376,1459212463857246212),(378,118761551200389),(379,116561924366468),(384,1468229558850871302),(385,954866483216588852),(386,53327991832593),(387,6936574779054211907592),(388,544974042382540825),(392,1139507474359001140),(396,1153060609002791125),(400,15053020595190753755202),(401,132504909652104),(402,8117504230224869556359),(403,131951395651636),(404,68725584339004),(405,932334193106534532),(408,309519165813135866826718683156),(409,131948576833633),(410,153825244228801788997852822837379920445449),(413,309517048384945420577664040964),(415,571990141984759834),(418,4132561606655657492524),(420,594278925639649451553334632584),(421,37480722203628425615786028),(422,508963388110790697),(424,544997684701659233),(426,8707854109071898083473),(428,684629066171596841),(430,69827377635407),(435,8117418661831949516936),(436,1000293939306824139044091813943),(438,738659064875753492),(439,2292169807571997464779979045011481),(440,119989724834808638916993042),(441,113812205420694),(446,123314603042287727034376258),(447,436900846203306001),(456,277332120254960645426268094510),(457,1153054010859258009),(458,33853944744784538091667500),(461,15101239444),(463,572024226576769071),(464,18777455063629802973214156958652841990),(465,64078676812785836301729816),(466,14647097636781151133702),(467,131956429430928),(468,68725181653069),(471,1751949738708197394),(473,262471096758649562139743133716),(481,382840056878374933),(482,4686035995257410584622),(487,468418346275250181),(488,120410818969748),(494,29016654789597514235428868),(498,15100510310),(499,2292184664061653044441381033279504),(500,262472305979644112343537303579),(504,121504558719084),(505,2515281263460686172177734709035040),(506,53332018872397),(507,2535563660369472862852026797801476),(516,262472305979671137239970709570),(517,563009333559468052),(519,549493036313665555),(521,14351864157159685283844),(522,119988322814696794364256260),(524,122106193817080500637327413),(525,88859811125191751070040070),(526,1135023660840230966),(528,1080947481573662744),(529,851269400082391181),(539,14294614056),(540,14647012061239526465542),(542,1843419),(545,2619734925730520383492),(557,110621398517234025747955790),(558,4686022491057880162372),(559,468430990793498671),(560,108099036648620036),(562,4685981958661636489263),(563,7583637521),(564,3136225745947647451142),(565,16175145000),(566,123314344747336099095494722),(567,30238717452295),(568,2535563662182935433296210846433284),(585,118781573940566444449562664),(593,113812205387921),(594,122060287754390),(595,66498778860198348804268053),(600,30238247649287),(601,88255421988844984502124548),(605,247711724743057416),(606,18777455063629804338417354494506975285),(607,1639371844329504812),(609,68723436593172),(616,122406875479741549290717209),(618,21104029996758604189170456233704349749),(621,1049422835011190824),(622,982956431121395484359301439494),(628,13503521126143398363182),(629,20771662150581448055358514477337526316),(630,689131016530862120),(631,792713258406567976),(633,68726725271643),(635,68726724976693),(636,262471096758649569837196713990),(638,314474553079809162984198832194),(641,544961945942655001),(643,210470663084071397192095645702),(644,38085074302354262623354902),(645,119860593524789),(646,91813382119477),(647,633898146602546530435076145214),(648,4464575975086398824489),(658,309518863065059534166198542389),(667,1459212464192790532),(668,131951059804241),(672,12819341474),(679,9297843639466133823521),(684,1751936540138848260),(685,12752126013),(686,1769950938648330244),(687,1787965337157812228),(689,1751958533056086060),(690,1823994134176776196),(691,3318039),(692,1842008532686258180),(693,69827377856604),(694,69826370838587),(695,3099161103420054618116),(696,97927087034389872708780102),(698,3186967),(700,3252503),(702,262470492037476332793191841836),(703,3350807),(706,3837206520499544596488),(711,3318049),(712,3350817),(714,3219749),(715,3252517),(716,1724168241020263210962497606565892),(717,3350821),(718,1012666387638228292889223798805),(721,252559716987521837668862312452),(722,3350823),(723,1769972931565568044),(725,1783483730447679532),(726,14499618272979467206722),(727,1819512527466643500),(728,1842030525603495980),(732,2662705),(733,3350833),(737,3350845),(739,4649056922773817245740),(742,508963937866719277),(744,3252549),(745,3318085),(747,3187015),(749,3252551),(750,123709555384473),(752,860234261763366933),(753,14794766178158820032578),(754,14942340130748496445506),(755,14610298737421724516418),(756,1787978535727161362),(757,1801489334609272850),(758,1837518131628236818),(759,382819713698390024),(760,38387970114800438842490927),(761,83572547723273),(762,3837386660635610390535),(763,14967021765),(765,4685981958111276490793),(766,38388006967746843095203917),(767,3099219650765100589062),(768,3318111),(769,33539064520742),(770,1044931881579380775),(771,468430989786751023),(772,3285359),(773,4169432588349610565637),(774,207992666979528472166138044437),(775,4612172460519162552345),(784,572025879132741702),(785,925801),(787,508963389251592199),(788,2454451367624149388393864824553490),(789,42041703699662244581241767091908952160),(790,508963937799446535),(792,2150098844208105591415721020260358),(793,20106865611006486890079434710205014036),(794,21104030011616605112655568466843582530),(797,2535563671553217339956758638018564),(801,563017030140862524),(807,120411020501140),(808,7342272572326658105385),(809,2474706538617374567977445682012215),(811,17613609726801040847736056702350442500),(812,53327991848977),(822,563017029335531597),(823,508967237542338601),(825,2535581006945265998886185518415876),(826,170159960956055579900406468738516590469124),(827,468396903785332743),(829,119860593524856),(830,15101116569),(831,554664240804943091941170118697),(832,563012082338611285),(833,2109534023489608060040094884749333),(834,936832844864520327),(835,12027745566500336549956),(836,53332421533776),(837,307041169782294350802862006338),(838,508963937866604583),(839,2515298598550982996049172416266306),(840,123709823819972),(841,131955690741894),(842,1801492083388342290),(843,4464607518426269147177),(844,10256668958399333072914),(845,3624304664),(846,122060287320199),(848,4612122914324513988633),(850,21103644608692608973194863281422131204),(853,8275532637153536919841301003255852),(863,2576128494387962280986937770975257),(864,68725651234869),(866,37480611392546948035944470),(867,17614360195764928077464281604348329988),(868,120409275154574),(869,20771337580031890126993015319470374932),(870,7383104139014942495836986222895145),(871,2576175538527417562241169208393748),(873,16980516957),(874,572025875709927444),(875,14497259673),(881,441397847553171506),(887,508963939007627272),(888,3911124121526621863942),(889,2150190453584585897409895756611588),(890,999917878424838279),(891,102266460979345),(892,1067415241073745991),(893,14647012062339038109700),(896,792713258540826705),(898,80273342496888),(899,544979540074897433),(900,69825498669118),(906,468396903785209861),(913,468400752277233669),(919,302088200514816231442559287346),(925,4021858611570007154696),(927,69825297080375),(929,21103644531929143198848045331077283846),(931,463901000940683289),(938,29140346839060),(940,29139474259987),(941,69827377741886),(943,110621398472192531379150926),(944,108313439240333),(945,382838957635182617),(946,382838957366747161),(947,118761551667348),(949,172881056005563541084852520398541734068228),(950,572024230469492798),(951,140754468872412),(952,11953958580309222031364),(953,140754468872354),(955,34088551882774),(956,1253428),(957,792703361794949212),(958,12819202210),(960,38085074455495893286748226),(961,2576175538225075449395465035399212),(964,314474552821482660866946351148),(965,30240126828564),(966,139102986403949),(967,69825297096763),(968,1153060609002799292),(969,4685981958108659130390),(970,66527634972742),(972,16980287641),(973,314470321470415540720478142508),(974,1085481871016599694),(975,9297843613625530097688),(976,999912929481638023),(977,1134976381840236629),(979,572019281996005438),(980,161084896190480),(982,15570600045),(983,69827377725500),(984,118757524570245),(986,414377898989232148),(988,34088551882790),(989,122058542530583),(990,62129588469808),(991,140754468872405),(992,262470492258846274375257702404),(993,1135039063063625924),(995,68725986926624),(996,32989040255012),(998,2072795),(999,932341889620869256),(1000,62128917299292),(1001,69822679752751),(1003,62128917299232),(1004,62128917282848),(1005,508960088904769544),(1006,508960088904769561),(1007,30240126844950),(1009,508933148923707417),(1010,17181311138),(1011,508960090515251217),(1012,508960090381033489),(1013,436871705521209361),(1016,62127776014353),(1017,382836208453320729),(1018,2150158270771006118239077379776518),(1020,32989040254996),(1021,508963939007643716),(1027,382835108740366361),(1028,8707709976289488437393),(1029,139102986404013),(1032,69825498677327),(1034,563003286044188704),(1035,2435213424755130548228),(1036,15101182105),(1037,3910993502292410744876),(1040,120960574783635),(1041,936845491127328910),(1042,563000534983155732),(1047,163426221028544491710826356742),(1048,50583239294981),(1049,563017031214342189),(1050,10134519934),(1051,33853833920188962826453008),(1055,563003285440143392),(1056,382835108136296470),(1058,508963937195335697),(1059,572024230469492830),(1060,122106193763040056035655730),(1061,12685000866),(1063,168797668150216573936684183442075429158916),(1064,4058752127206894788649),(1065,8117526762516657520753),(1066,69827377872990),(1067,2576175538828173128982547298197510),(1072,118757524684933),(1075,140750106149009),(1076,16980516916),(1077,1080980467325198420),(1079,572025879736934494),(1080,15101239348),(1081,138546787590249),(1083,1080943083862237225),(1085,25389877416324768745963524),(1086,117107988611096),(1087,4464575966839121977352),(1088,32039855016569794759639046),(1089,139103322153108),(1090,109408386842632),(1091,69827377872958),(1093,14295531572),(1094,1204276),(1095,102266460635152),(1097,2287643990609495269397),(1098,103365099290645),(1099,144296838723706290810476723457673614475268),(1100,34088551653395),(1101,2576128490155799620174094440783916),(1102,53332421550148),(1103,572010485097603104),(1105,4686036002956072681524),(1106,122058542555271),(1107,170161456479584663999728471862468642512942),(1109,30830486412040401280090116),(1110,84122639843448),(1112,68723436593188),(1113,307041169708493863709275947074),(1114,76473413455611269498413199),(1115,66498742345048310990667797),(1116,62129588469840),(1117,22542136057878),(1118,4685981960860727042128),(1119,98531217785703121776091175),(1120,16912310332),(1122,38387305766268418042265644),(1123,140750106263615),(1124,8389484636),(1126,118761148956825),(1127,131956026753228),(1128,10134519928),(1131,4685981958661032509487),(1133,109408386940936),(1135,2576143350271125651360332959236112),(1138,131956496638158),(1139,314473948358581881094189711426),(1141,468430992672219143),(1142,1416241615949085555483018233745566639902162969),(1143,9297843628468399939605),(1144,141295566585910),(1145,1134986279256858705),(1146,96114288681857373186736174),(1148,8523702366),(1149,382836208453361669),(1150,141295700902000),(1151,572024229395554336),(1154,22542136057876),(1156,247720521641435143),(1159,139104328851662),(1160,120960574849076),(1161,122060489080974),(1162,118753631723543),(1163,572024229395554366),(1164,9335137973273452036258),(1166,1085481321462112396),(1167,508967238012510256),(1169,17181843618),(1171,139103053660280),(1172,972889682986696824),(1173,563017027187785773),(1174,2535563661880814667870792604524569),(1176,936845489248256133),(1177,16980517084),(1178,122408425186410819356295234),(1179,119688342092277903713206338),(1180,1080987069898653895),(1181,572025875844210733),(1184,1153038058476961808),(1186,68726725247067),(1187,120409140920460),(1188,990904630581035153),(1189,1085481871150817420),(1191,468427692124086289),(1192,468427692862636064),(1194,68725852823612),(1199,1548340),(1200,122602056810576),(1202,802222928558244485494326558790),(1204,1787965337627672585),(1205,118757524668551),(1206,132506721820724),(1208,84122707042437),(1210,314474552821491685659863695422),(1212,855787295776981137),(1213,72846488539933675269521582),(1214,508963937061117969),(1215,52232909922324),(1216,4058752127205888016406),(1217,572025879736934462),(1219,139104395952316),(1220,1139540462862188706),(1221,15089819494550314680345),(1222,14496768148),(1223,17593863929873),(1224,17181941980),(1225,16107118697),(1226,15089819494548301324294),(1227,67074706038837),(1228,66528037576771),(1229,76473413523137769741950997),(1230,37480722203628425146023980),(1233,563017029805056045),(1234,563000534513369133),(1236,14765695109),(1237,1787975236655292420),(1239,3837359663229853573145),(1240,29138736037893),(1241,2662693),(1242,121504558719036),(1243,990900232534524037),(1244,33539064520726),(1250,436871705521192977),(1252,572013781216305199),(1255,3837359663229853573137),(1256,103365905580194),(1259,309519165997544756919495245870),(1260,544994385696464934),(1261,1639371844329504829),(1263,999917874800918663),(1264,262472306053435592238002880532),(1265,163426221028544491710826299398),(1268,572024230469156911),(1269,1013430877068894414),(1272,463904850171043881),(1274,468418346275381273),(1276,262474118076930293647676858374),(1277,1002769819828112259811612655682),(1278,38387859393793699971702821),(1279,463901001746030614),(1284,4612235519711314026504),(1287,468400752277356569),(1288,69826370822199),(1290,8855121764102300934165),(1293,572025879132758024),(1295,999917878358032534),(1296,2576128482901396048662391750434841),(1297,144296838723706290810587421937615168020501),(1298,270245117720600596),(1300,9445588746429071245332),(1301,572024229798355023),(1302,21103644531930654356122563617545666566),(1304,15101239504),(1307,2435240462846508867604),(1308,468427692728123400),(1310,9445579739234783174766),(1311,4612235519711716900941),(1312,508967238012370989),(1313,222657547345936),(1314,32040076255883895471611920),(1315,32040076422541273222185026),(1316,4685981958660092977200),(1317,238718270792998917),(1319,21104030006664844438919634463823945772),(1320,554003234286264358),(1322,4685981958661636603942),(1323,4575269945379467411500),(1324,13429792697192867651637),(1325,32038674249289998237212676),(1326,468430992672546863),(1328,16980517026),(1329,36574175367821401210085417),(1330,68726724984883),(1334,1134975279375351828),(1336,9298240000218237468848),(1337,9335043388883439091857),(1339,418881500093194260),(1347,12616982577),(1349,57180846399558),(1351,58829375463477),(1354,84122774044792),(1356,3837283092687386517525),(1358,11811676221),(1365,4575269945379467411493),(1366,4575269946479180365861),(1368,468427692124217361),(1370,887284450722644065),(1373,88254721026087579625398276),(1374,1153060607593136290),(1376,508967237542346793),(1377,562979093835259945),(1379,4169459613796068098093),(1380,122060489080982),(1383,8121032758),(1387,1639371844329447468),(1389,990909028627521669),(1390,999912929481638033),(1392,7637807827212045525128),(1393,508963937866588197),(1394,2072801),(1399,119861063303365),(1403,508950742921715737),(1404,571987392802971689),(1406,17181941973),(1407,79172890468361),(1409,81915294171144),(1414,9445579712296412626993),(1418,876638),(1420,123314344747334449559617602),(1423,15089733919008555704326),(1424,16980517077),(1425,8456708201),(1426,38387859393796452441759781),(1430,7821901401551714566152),(1431,4464607518428148318249),(1432,16980517089),(1434,382835108136353817),(1440,119860794851527),(1441,16980385945),(1442,14496768136),(1443,572019281593229374),(1444,20771479616315401206964439781539463174),(1445,1010196854899879905402200621122),(1448,62129386627089),(1451,1013431976446304464),(1453,468430991464718404),(1456,495453140528062471),(1459,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598491 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ac37488f10edd 0x1144226840300fa 0x1b84090844907f2 0x6c00b81790dd6) (w 0x37437086eb016e 0x62a03ec017019a 0x1b14093831705de 0x1d9412e84510806)) (q (w 0x141c1df40b78fe6 0x2da05dc0cd16ce 0x80405d844d162a 0x1f43b287f30962) (w 0x5e00b80dd0036 0x1134201873f03e1 0x1c4c025871a80fb 0x21543cd87108097))) (q (q (w 0x12c20283fd1276 0xfe4226873f03ca 0x60a025c71d0dda 0xe840dd80c90b4a) (w 0x9742948a1109b2 0x15bc10640b78d1a 0x1ddc3dc868d016e 0x1c5c3058053008a)) (q (w 0x1c4c38d82ad0572 0x27440cd81da816f 0xc5c12b805b08d6 0x15f44eb82cb0e2e) (w 0x1b0449d839f053a 0x2dc29087af0ad6 0x1bb4389844f0862 0x16b205bc0111022)))) (q (q (q (w 0x20c060858b07c2 0xe0431e817b0e2e 0x2dc229838b0712 0x196c36d804b1022) (w 0x1c7437687130036 0xae445b404b802e 0x20e389871b041a 0x1c4c38b886b07cd)) (q (w 0x2de38e81e50e7e 0x20c3e680790181 0x106a03cc6db0e36 0xac18a86fb00c2) (w 0x16ac22e83610b3e 0x21543c184d50b4e 0x1e429083fd1276 0x113439f81e5016e))) (q (q (w 0x1bb438983f908a2 0x18f436d825d0e3a 0x13641b7407982f2 0x2de50882c30107) (w 0xf9a041c5450105 0x2dc04184ff0fa6 0x2ee0088a608107 0xc5c03481290675)) (q (w 0x24ec1cf857d0596 0x2ec38d85210d82 0x113c21880830e2e 0x5e436d86ed0e26) (w 0x31638e80791022 0x1c5c05d877b0e35 0x1e406284530712 0x12c0bc863d04aa))))) (q (q (q (q (w 0x5e00d80170e3a 0x2a7403a401b959e 0xab443984030f5e 0x5c591899304ae) (w 0xe7c52b404b8036 0x100c28a8b150e7e 0x8a41df83bd089a 0x201c10080dd0056)) (q (w 0x10203ac76504ba 0x2c8c03a80cd092a 0x6e00d80170096 0x5c00d84950e21) (w 0xee42ce83bc802f 0xbec03582e30642 0x22741878317066e 0x11cc01d82eb05ee))) (q (q (w 0x13641a884b508ea 0x1b7c1c480cd0c4e 0x75437286e1002e 0x1a0200dc6eb002e) (w 0xee2908389015e 0xd42020c56d14ad 0x23c43b9404b8f1a 0x1ae00884f10dd2)) (q (w 0x3f41fa8519019d 0x1484201813f004e 0x13c437086df00d6 0x6e375801b019a) (w 0x2cba013c18f0549 0x28ac27282fb0a26 0x18c0d881c880d7 0x9bc013827080eb)))) (q (q (q (w 0x14041b0834a804f 0x7140e187db1582 0x1e2c10685cd0c06 0x1e61c48a630ff2) (w 0x14f43fd86f908d9 0x33403c83b70b3a 0xe2420083fb07f2 0x1d3420187530572)) (q (w 0x2be00b83330036 0x27c402282e30e5d 0x1f429482c311fe 0x100c47d825d041a) (w 0x1f657c840107f6 0x70430c86cd08d9 0x100420183890ff6 0x233c2238176818b))) (q (q (w 0x285407ec1191292 0xae43e68a730132 0x2ac4062874b0c8a 0xf0c1db82c10586) (w 0x100c1fc807d01a2 0x33419980af0022 0x1dba057c01b002e 0x316278875311fa)) (q (w 0x63c2b481ad0ced 0x10041fd889b08da 0x18c1d2858c822f 0xde44a8831702f6) (w 0xf0c1db8ab1022e 0x23ec03e80dd01ae 0x18c499874080c7 0xfe420180af018a)))))) (q (q (q (q (q (w 0x18e00d8017019a 0xefc4bf82ed00f1 0x22d203cc38908a6 0xb0408c817715ba) (w 0x34406e83c30cd6 0x192c3a2875300f2 0xe24229842f0fe2 0x1c203ec0110e9a)) (q (w 0x1f436081970b8e 0x23ec3a6838914c6 0x29843a9407d8e8a 0xcc03840af8022) (w 0x13c40578197038e 0x12f2019c8fb00fa 0xf0c2a2868f0c52 0x20445b3807901ba))) (q (q (w 0x1c61c484530862 0x1c42b586c10075 0x6b4301403b9022 0x1c63fc820d0de2) (w 0x15142a180070641 0x1e40884530862 0x1f34539809901f9 0x128c48740798022)) (q (w 0x1a03cc11900f2 0x1e429c8645139e 0x3441e18a150582 0x2d9c3a582b900e2) (w 0xccc01d8af91022 0x31a03cc0cd0066 0x4fc31a863b08e2 0x1e403ec7af1276)))) (q (q (q (w 0x2d9c47d83330076 0xee066803315f2 0x1a03cc01105b1 0x1e558838b05da) (w 0x5240a2807702b1 0x574056815880ef 0x5cc04c84451096 0x96c08c807702de)) (q (w 0x10bc56440778022 0xe5c1ce84530026 0x192408c807706ee 0xb04003807911de) (w 0x2d9c03880d10786 0x1f40198af91022 0xcc57c8b6711f6 0x1544463400789e2))) (q (q (w 0x3842a482470572 0xec00384af0956 0x5c06680630066 0xdca003c0110036) (w 0x77c48c8013028e 0x6e00882b90f9a 0x9c2019c4e10cdd 0x117201dc26f155a)) (q (w 0x64c1ca85d305e2 0x13dc52c88b10c2e 0xff4202852103c2 0x10cc4c5846c80c7) (w 0x1de475811080e3 0x197a03cc0f70169 0xafc0ab407d81ee 0x53c01b8348815b))))) (q (q (q (q (w 0x58c2778145040e 0x93415f81e914e6 0x9c201bc011011e 0x2be0d7825d1442) (w 0x2d63a584030e2d 0x31639a84030e21 0x15f2063c79f0cb5 0x35e3fc84c30542)) (q (w 0x113423780fd963e 0x10c420283211392 0xa8451241178866 0x5063d1871c826b) (w 0x52617d82ff0fe9 0x1df20abc3f91321 0xa5c168815b9016 0x13442988d1012e))) (q (q (w 0xfe448281790c8e 0x58600882b90e92 0x1c1404f815b02ed 0x20842fb88d101f6) (w 0x3441e680550f9a 0x4415c83f902c2 0x55c2a886670e4e 0x8fc16682d680ab)) (q (w 0xfe400882b9157a 0x1df457082a282af 0x1df408281d682b7 0x47c29e880b099e) (w 0xfe441082ab001e 0x55c2a880110572 0x81c01b815a801f 0xae441087cd04aa)))) (q (q (q (w 0x26dc1e641578022 0xbc20adc693029e 0x1540074161805a 0x1cf40388456801f) (w 0x1563a483890e06 0x191c056825513a1 0x199c15c805502f2 0x44393800f0e32)) (q (w 0x113447640558dce 0x22c08340718802 0x7cc0a580e514e6 0x4415c897905a2) (w 0x41c01781ec815b 0x23c0b1814502d2 0x2b4166877d14e6 0xfe403887e70c8e))) (q (q (w 0xae433387030e7a 0x15437380110e32 0x261c393800f0e92 0x3e3a882b907f2) (w 0x514410854102e5 0x1cca02ac011023a 0x199c381873d022e 0x1b9c393800f0e9e)) (q (w 0x396154864680e3 0x1c400886670fce 0x1c9c00785570e92 0x11bc4e480fc80e3) (w 0x1cf438183210e66 0x101422684330dce 0x3f4190410787fa 0x148423789c91456))))))) (q (q (q (q (q (q (w 0x45e008892281fb 0x1543ad82c1003d 0xe741aa401f8022 0x7c08285f7098a) (w 0x1ccc07e81790c8e 0xd9a00fc7030e7a 0x4456d808b00fe 0x2084211815e81fb)) (q (w 0x51600880ef028a 0x1c9c38c801f0dcd 0x10141fc81070e9e 0x1c9c3a7840307fa) (w 0xf458f8130803f 0xc844d4814f00e6 0x10cc02a873d0e06 0x10141fc842f089a))) (q (q (w 0x41e201871907fa 0x2bc52582c30cad 0x14844e4854b032e 0x24419240af84ba) (w 0x1b9a0a5c011073a 0x1cf401e8733015e 0x17dc1e640af8e06 0x2bc38280ef00aa)) (q (w 0x1c400f81071352 0x3c3a784030e32 0x3e1fc87270cce 0xbc40b080d904e1) (w 0x3e0078750803f 0x15621d843f13d5 0xbcc494843d1681 0x118c1eb89a90d22)))) (q (q (q (w 0x1541eb83f900e3 0x14b43b240af87f2 0x1d3c3a484d909f6 0x2bc38c873315ca) (w 0x21bc39940ef8ea2 0x1124077837b148e 0xffc3a487030e7a 0x1d440578719080e)) (q (w 0x2be3738ae50e9e 0x199c05786230e91 0xbbc1e740af801e 0x1c61eb807081df) (w 0x2bc083c555022d 0xb3c0eb400f801e 0x8b400980930496 0x2be00887cd0232))) (q (q (w 0x133c049823f1311 0x53427740938022 0xdac1d3817102ea 0x24c082867b015e) (w 0x1f3408c82b90a76 0x24e00888ad01e6 0x75c4c484cf0209 0x66c4e8877d047e)) (q (w 0x46405c80f30126 0x4400783f90572 0x1ec45640af8e9e 0x2b020afcb45131a) (w 0x27c416082d10462 0xae43a486e709b2 0x1c9c3a780af0ea2 0x2be3a786d30e66))))) (q (q (q (q (w 0x4f409c811509d9 0x1e438c413d801e 0xfe439380af0806 0x4ea03cc00f0242) (w 0x3cc4568a9500f6 0x3c03c83db027a 0xf6c2aa839280f7 0xb0437a8a1e815f)) (q (w 0x1d4443789f1085e 0x1b9c5a1874f0e66 0x3cc54a88ad07b6 0x3c03c80af0e92) (w 0x277c050407b80f6 0xfe4220867d08c6 0x3c03c807b07b6 0x55c3f48646801f))) (q (q (w 0x3c410815b023e 0x1c9c21482b90e92 0x22c03f87ce80f3 0x95404d817711a2) (w 0x2344017816680f7 0x2441ea816502c6 0x95403d867b0592 0x191c01b877d12c2)) (q (w 0x3c3e6845902f2 0x1c9c3a483890572 0x199c03c83df0022 0x24e41ef8928805f) (w 0x1df40f6882300fe 0x191c12a809b00f6 0xe24223845902f2 0x1c9c03c8749001e)))) (q (q (q (w 0xbc21589270cce 0x5140a7402f8022 0x39201bc0fd11a2 0x1e62ab87d902f2) (w 0x1c9c3a4802f001e 0x2ec017c0110cce 0x11543e389348143 0x1fe414f82a10b5e)) (q (w 0x1fc0b681ec81e7 0x1df4082892907aa 0x4c203fc0110c8e 0x25c01b40fd95fe) (w 0x1ec0098913082e 0x52c01b407b820a 0xf0401b413d884e 0x11ac263819b08ee))) (q (q (w 0x23c08484ef07aa 0x1ec3be812b0166 0x95c07e813d020a 0x105c01b40fd8022) (w 0x23c48e84ef0026 0x191c09e807b0efa 0x4412b80fd02f2 0x272438180f2806f)) (q (w 0x1d4439e800f0e66 0x3f612b82d081e7 0x13344bd81cf0421 0x247403f8323073a) (w 0xb343be80b3011e 0x3cc0bc864701fa 0xa7412b803707be 0x199c393802f0ff2)))))) (q (q (q (q (q (w 0xde00880a10e9e 0x16aa03dc13d00f5 0x24da03fc29f0542 0x157c22a84590702) (w 0x1c0c39e800f08de 0x19ea079c7510143 0x1df41e8808f123a 0x191c09e807b0a82)) (q (w 0x34c38c80f302f2 0xdc06880dd01b2 0xbc12b87270cce 0x1cca017c6e70022) (w 0x1b9c16882c113e2 0x214c4688097052e 0x1f640bc8647009a 0x199c00782b90852))) (q (q (w 0x1e4008802f0e4e 0x199c3938749001e 0x1db439940378022 0xc842e18027051a) (w 0x1c0c39e800f1022 0x14541d582ed0a56 0x1ed41dd83bf0a3a 0x1d24007871901ba)) (q (w 0x199c01780370e4e 0x3744e280e4804f 0x1c9c3338719005e 0x1d4401385570022) (w 0x444334027806e 0x1363fc86e6806f 0x9c43be818d01a9 0x96c373825d05a2)))) (q (q (q (w 0x3c29784b50022 0x13414e87510a42 0x1d3c48281790c8e 0x1c9c01780271642) (w 0x364050404d8cce 0x1e6373875101a6 0x1cca03dc8370395 0x1e409186e713fe)) (q (w 0xbc333804d0e4e 0x154415c8036809b 0xeac1768394806f 0x1e61dd83bf0a5e) (w 0xc40a3825103ed 0x252c1ac808702ba 0xe7404884c500b2 0xc6008825b0646))) (q (q (w 0xf5416880b30ef9 0x21040848031020a 0xdc3a786a1053a 0x2cd40bc864704b6) (w 0x1c9c013802f07be 0x44333804d0e32 0xbe0248314804f 0x9c20f805500e1)) (q (w 0x4ac3d48aba806f 0x13612e80dd0312 0x16608588310b31 0x13606e84b1009a) (w 0x13403780590259 0x9c06e84b10892 0x1c64333800f0e06 0x1fca026c0370dce))))) (q (q (q (q (w 0x2104258810b0e86 0x1b9c06e8825053e 0x3c33387030e7a 0x2b943a780370e32) (w 0x9e0268751004e 0x1df201bc01103ed 0x443f2404d8022 0x1c6008884a80b3)) (q (w 0xcaa050c0110ded 0x444bc40b38022 0x39600882a881ab 0x2742079c0111311) (w 0x4453940fd8022 0x5160088296827b 0x7aa0a5c01102e9 0x44211415b8022))) (q (q (w 0x586008822e82bb 0x6620b1c01103ad 0x4413a41678022 0x46008862a82d3) (w 0x9a0b6c4d91581 0xde45ad416f8232 0x5140a687ce82eb 0x8b404f83a702e2)) (q (w 0x8fc07e409f915a 0x24c267819b01e6 0x9c493867b0172 0x27a049c7cd0572) (w 0x46422380df0266 0xb52049c093004e 0x92c038809f809a 0x2e62ab8059047e)))) (q (q (q (w 0x24e013815f0126 0x352079c23902d9 0x1c453840d58572 0x191c447809901aa) (w 0x5dc0b9814701e6 0x27c422982c1085e 0x5bc1c4800f0dce 0x24c3a487270ea2)) (q (w 0x88c45640938e66 0x13b206ac73d01a2 0x51609d813901ce 0x45454a84ed0f61) (w 0x35406f4147828a 0x148451583d90e32 0x1ccc01382ad0e9e 0x51c01340d5801e))) (q (q (w 0x51c06a8750828f 0x12644e7893481ab 0x58a0a6c38b08a6 0xb4415a8455085e) (w 0x191c0bd825b12e2 0x169c2d7858b029a 0x27244f882c10586 0x1cf4381825d1586)) (q (w 0x1b9c05d874f0242 0x354399800f0232 0x57e01383d90e32 0x5340bd82530949) (w 0xb0c2d385af0b16 0x2b0c4e489f10582 0x3c08c80bb0e9e 0x1c64090873d0e06)))))))) (q (q (q (q (q (q (q (w 0x354399825d0dae 0x1d44013815f0dce 0x51a007c7270126 0x24e013800f07b6) (w 0xb0408c84410949 0x3c1ed86e713e2 0x3e3998093004e 0x27a013c29f13ad)) (q (w 0x27c202cc0590496 0xd2a049c25d0076 0x32c0e5409f8862 0x6c424540d58356) (w 0x40608082f4828f 0x12920a6c05f0de1 0x5be220815f8582 0x10c449a837d0bf9))) (q (q (w 0x148440d876c82e3 0x60e1c8885482e7 0x295a0c4c4490171 0x1340b1418b8b9a) (w 0x25607580948333 0x10cc45380270ff1 0xe2424885fd0862 0x9e43785211392)) (q (w 0x52445e85d112c9 0x12442fe8431126e 0x9e013886f0712 0x10c441981490c61) (w 0xbfc1c4834d0a42 0x66e0ca87c881d7 0x16c03780c10c91 0x6ae57e87348183)))) (q (q (q (w 0xe2404184a70fad 0x1cb43988737129e 0xf34175800f1326 0x155c214808381a2) (w 0x974137865f0e3e 0x1cdc4da80828363 0x20e38f825d04de 0x197a0ddc2c514b5)) (q (w 0x20e0d881ab0106 0x25a42af802f050d 0xdbc16285ab0df6 0x33412e80b70712) (w 0x182c05b81ba805f 0x264c199873106de 0x3c12e82710402 0xe242e6802e8357))) (q (q (w 0x126c19980d301b2 0xbe00781ab0e62 0x1cda0d5c0490ee1 0x1052017c71f005e) (w 0x6c606685ab13f2 0xbe041802f0cbd 0x1c7c0178017001d 0x20e003865a805f)) (q (w 0x2dc26c8a41112d 0x125410e80cd0712 0x9bc06987c90052 0x160a0ddc00f04ba) (w 0x10c43bb81430df6 0x14a439f82c3052a 0x34c3e48029019a 0x55a0a1c25d04de))))) (q (q (q (q (w 0x20843b082ab023e 0x6f615c8165079a 0x24ec3a5899b0e2e 0x6ec0a1889703f2) (w 0x9bc01480d101a6 0xccc06687650f92 0x3c12e8495043a 0xe2405b818a8377)) (q (w 0x125410e80cd004e 0x24d2013c00f04ba 0x221c24180b78c42 0xb5c16087b90eb6) (w 0x5e42ab864504aa 0x16bc55581530a56 0xa7410e80cd0b56 0x9c424a83330376))) (q (q (w 0x19120c5c00f04ba 0x4242148157060a 0x62c14f89b90e96 0xccc0dd83b1004e) (w 0x24da0c5c00f092a 0x48c0e0c6fb1472 0x225c4dc878f024a 0x3340c580d901a6)) (q (w 0x97424a821d0666 0x6f2092c1bb001e 0x1d2c106899b01a2 0x4940fc81e11276) (w 0x97410e83b1004e 0x3c24a83330376 0x278a013c00f002e 0x33421484a708de)))) (q (q (q (w 0x34c3b2871d092a 0x496007825d04de 0xff40a4810d036d 0x13dc36084b71692) (w 0x33444b81250ea6 0x34c24a860b0712 0x436007825d04de 0x125410f8607123d)) (q (w 0x2b8c0864125801e 0xe2400784950f92 0x5244c7410d824a 0x1fa451c831507c6) (w 0x192c03787e702f2 0x5c3a9842902ae 0x142408486fb00fe 0x182c092810d0b9a))) (q (q (w 0x974013874d0712 0x3c24a8333019a 0x225c1028b24804f 0x1f24137802901a6) (w 0x436066800f04ba 0x97424a821d0419 0x55e00784d91422 0x14b44be8633003d)) (q (w 0x21bc27e817d147e 0x3340a981570a42 0x163c2d585d1021a 0x87426c8a110b5e) (w 0x10e4007825d092a 0x97410e80cd0b56 0x1364508849516c2 0x7f45634157801e)))))) (q (q (q (q (q (w 0x284408681570317 0x1cac39084d9043a 0x125412e80270e4a 0x21ba013c00f005e) (w 0x295c0cd410d82e2 0x29042d585970c16 0x4343308a110712 0x290450885af0b62)) (q (w 0x19ac1c484d9024a 0x9c33286610cba 0x3c066802f092a 0xc540218110804f) (w 0x9bc1308969025a 0x15e400783891332 0x43611d82bc805f 0x25a451c86ef02f2))) (q (q (w 0x2d1c2f2802f01a6 0x158c40d85b30e12 0x26642d585af0b62 0x1a241d7402f801e) (w 0x6542c981850a3e 0x9bc01480d3024b 0x14a412f876304da 0x151a014c389005e)) (q (w 0x1bba0c2c4df0866 0x14844178061133a 0xd4421884330a2e 0xa427088d70412) (w 0xa61c4800f1332 0xc840948a8b0fb1 0xb1c1808709062a 0x15742b485c50bb2)))) (q (q (q (w 0x10a425341298712 0x3c00b86e90337 0xc54023812f036f 0x364419812900c2) (w 0x1d6413682730a2e 0x77452084df15c6 0xe244cc802903c2 0x175c2c94029801e)) (q (w 0x1a454581950602 0x266409887d907e6 0xb437740478712 0x434343412980d2) (w 0x11c2eb85b702f2 0x142c9859b0b2e 0x5c1d88125032a 0x4a426f84e10712))) (q (q (w 0xc52002c00f04e2 0x12021c0610086 0x14a4146828f0e12 0xe2401485cd14ae) (w 0x13ac343400589c2 0x1fc40d85db0e12 0x137c0028521053e 0xa42e6899909c2)) (q (w 0x1a1a002c00f0712 0x6541a085930bae 0x145c13881290696 0x235c10484310866) (w 0xe242e6899914ae 0x11e007856d06a2 0x148444382091035 0x142b68047021b))))) (q (q (q (q (w 0x161c480290b9a 0x25a428085b70475 0xfcc51c834300de 0x6dc1c489990fb2) (w 0x37400783890b9a 0x1384014800501a6 0x28242be404789be 0x1fc40d89690e12)) (q (w 0x137c0238521053e 0xa42e6899909c2 0x14069800f0712 0x175c1a08686800b) (w 0x16f42e08433126a 0x266452b82a511ae 0x43400783890b9a 0x173400283510ada))) (q (q (w 0x1600783890052 0x1cc2014c52b0171 0x264c1998027000a 0x9c3754005801e) (w 0x18418a4005800a 0x924017404785fe 0x11c26c8a4108ca 0xbe00784950712)) (q (w 0xbc2b6817314ad 0xe2426c84651482 0xccc372800f092a 0x1bac00784950442) (w 0x9c36e8027000a 0x1f5a002c0270caa 0x33425088bb0382 0x5e4320402780e6)))) (q (q (q (w 0x1284199860b004e 0x2264455402f801e 0x14e2198053008a 0x66c09e82cd0159) (w 0x1cfc1fc820d01a2 0xbc15c80530fa2 0x33401983890fba 0x1284199860b004e)) (q (w 0x3942a7402f801e 0x182c013802f0aae 0x3c00284a10666 0xbe0a1892c804f) (w 0xa7c03f86751355 0x9c2908a09005e 0x128437783330c16 0x3c002803300e6))) (q (q (w 0x1e3c52b40278dbe 0x28e406e868a805f 0x128448287d70fb2 0x3c3ee8073019a) (w 0x3c003871c80a7 0x3943f8864a80c3 0x9e0138736815b 0x2e600780070e2d)) (q (w 0x22ca013c0270e61 0x211c3e880a50a4e 0x1afc3ee82fb0712 0x13641a88341019a) (w 0x3c03984a10dde 0xd445208341013e 0xe2437780cd09b2 0x1f7417d84a100e6))))))) (q (q (q (q (q (q (w 0x24c375409f801e 0x27c3a980610336 0xe241a6833300a6 0x3aa029c00f0942) (w 0x21bc2fe881b051a 0xd343ee86bf1306 0x3341c482df0942 0x14ac2ab80ad001e)) (q (w 0x1284199838900a6 0x14e0078005004e 0x128419986bf0dc9 0x14c3a6800f019a) (w 0x1c7c013c005004e 0x14c35f86dc80a7 0x1c8400280cd0942 0x9e00780270e56))) (q (q (w 0x174c2b281ab0391 0x1b0429985af04d6 0x14e00780cd0942 0x186119858513d1) (w 0x20cc06e84c31489 0x1284039852100c2 0xd743834093801e 0x14c1f181490812)) (q (w 0x19c48280dd01a6 0x14840078073019a 0x20e041800e80cf 0x1fe204fc0270cbd) (w 0x18a416082650ab6 0x8c432a89f1035e 0x27c00784d91582 0x1994002865d0cd6)))) (q (q (q (w 0x4444d84005804e 0xf9400240278006 0x2965728740813f 0x8a41cf88570361) (w 0x1b7c290883308de 0xac032817c815b 0x12c42d781b10b1e 0xe7c49d849b0986)) (q (w 0x290a032c00f0a42 0x168c20c804900ba 0x34c09187df050a 0x14841cf806501b2) (w 0x126007825d0936 0x1fe425882a10361 0x334056809e80bb 0x89c31d40658e6e))) (q (q (w 0x3bc104804303ea 0x20cc24d838d108a 0x3c06e84c30a42 0x33402486de8087) (w 0x27c002844900ca 0xe6c38840498e6e 0x19648280d101ba 0x28b2056c4c30399)) (q (w 0x1f7c14283f7035a 0x292c05680d30246 0x20cc36f80e584ba 0x1cc066852100c2) (w 0x27c024800500ca 0x12639b800f0936 0x10e06680430125 0x1ef4443829d150d))))) (q (q (q (q (w 0x12425587451182 0x3c24d809f0a56 0xe0c47387a68093 0x119410d85f106f6) (w 0x2b9438d40658936 0x1d544fe82728127 0x1545ab409f801e 0x126c5208377083e)) (q (w 0x1561eb84d9001e 0x145c12f881b0a91 0x13640ab804104de 0x196007844900ca) (w 0x55c04988830dd1 0x19406880dd0892 0x37414d871a80cb 0x62c02a838d013e))) (q (q (w 0x3c24d80651482 0xbfc3b8405589b2 0x1204fc56500cb 0x3c24d822100aa) (w 0x2b943a940558092 0x117a02ac00500aa 0x55c40d84650616 0x260c24d84c30262)) (q (w 0x3ae00785211066 0x5241ae83350629 0x148451f886f148e 0x374007849b09b2) (w 0x205c097410d81a6 0x119422f82ff0616 0x4344aa829f1036 0x3ac06c80d302ae)))) (q (q (q (w 0x20cc43789830936 0x652075c00f0a42 0x16542ba8027804e 0x5f4138858b0b12) (w 0x117c1c6851b05fe 0x55c40d846514ba 0x3ac29088331306 0x4f600784c30936)) (q (w 0x117c1c682ff07b9 0x255414f881b08ca 0x4f406c80d3021a 0x148441980eb02ae) (w 0x126c110898310de 0x44c3c540eb801e 0x28dc03482a10dd6 0x44e38581310256))) (q (q (w 0x34406e839b0e39 0x112407581130263 0xf541bb88da8227 0x4f622083d71462) (w 0x1bc411386070449 0x49c09e871d0662 0x12c415085090212 0x1c2c24d825d0ff2)) (q (w 0x55e375800f0986 0x15407581130262 0x3ae02480050892 0x24a089c2ff028d) (w 0x130c40d41479106 0x4341f1805282e7 0x10c0b980d901a6 0x20cc0308a3f00ce)))))) (q (q (q (q (q (w 0x21bc35f852109b2 0x1cc066849b1306 0x55c4824043801e 0x3ac02a80430262) (w 0x10e02480050892 0xc2c1408a311659 0x1e542a4848706ee 0x12b437087451172)) (q (w 0x12402184af0956 0x10e007849b000a 0x2be407240498e62 0x3741cd871680a7) (w 0xea4355405581a2 0xc4c18b871705f6 0x2b4084802b027a 0x163c0be806f025a))) (q (q (w 0x16ac2d785b102a6 0x1bfc224825d043a 0x1b5426184950e72 0x3c3a68ae50e96) (w 0x10c00280550dca 0x2b9433440438092 0x156021865e8093 0x18602180490009)) (q (w 0x47c08e8101029d 0x1fe2033c3d7094a 0x196c1d289e10662 0x28445b085ab00ce) (w 0x14224825d043a 0x20cc437842f147e 0x3344c182c10a42 0x19ac26c84210cc2)))) (q (q (q (w 0x19540218665001e 0x1602a804300c2 0x1a641d5862d1135 0x604207851f0ed6) (w 0x1e2c261807f0af2 0x148441980cd0ff2 0x23ec0a88af904ba 0x1459087348087)) (q (w 0x3c00b871e80ab 0x3c00b870e80c3 0x15602a806080cf 0x1540028b310e69) (w 0x1c74003872a80ab 0x110c18940ad801e 0x2c8400b40e5825e 0x1c38840eb8e42))) (q (q (w 0x14590810d801e 0x15600780550942 0x15602a83e50e3d 0x47600780070e35) (w 0x1efa02ac0550e69 0x41c002413191fa 0x13a42188a4e827b 0x14843e388ff08b6)) (q (w 0x34c228812482af 0x1fe43e487af01b2 0x49649d825d0a42 0x17a434a831d0ebd) (w 0xc069805c82e7 0x79c0c0851f02e6 0x55c092829f00fe 0x24ec12e84930c36))))) (q (q (q (q (w 0x54a02ec521073e 0x11bc30d861d048a 0x14841cf893b02ae 0x1b7c1d8805c80ff) (w 0x334396871f00c2 0x17602a800509e2 0x1cb436f805300fd 0x12840398267019a)) (q (w 0x1c36d4053801e 0x14278805280c3 0x4f438f805d00aa 0x181414140538e6e) (w 0x874536803b031a 0x3c029825d092a 0x142358b2104ae 0x1bc1c580aa8077))) (q (q (w 0x574380845680ab 0x4bc51c8109126e 0x244a02ec0710132 0x26402e80c1088a) (w 0x11bc2af80550c92 0x1760388257019a 0x4bc04d84470f75 0xf4432480c10026)) (q (w 0xb74026805d00aa 0x6340fc81fb0406 0x33424a87c9105e 0x11bc23580171642) (w 0x151a02ac00f04ba 0x115429381ef08fa 0x28e43b889370292 0x15414e83d10182)))) (q (q (q (w 0x11bc58f855f0baa 0xec4066825d092a 0x34400780171642 0x1f2202ac0d301b2) (w 0x69c0e9818d0ab6 0x48c3bb87df0582 0x14c235803b00aa 0x3c00b800504ae)) (q (w 0xb0406e83b28077 0xb5c1fc806706ae 0xae43b78b210026 0x154412b87cd03be) (w 0xee002803b0e52 0x1400b8b210dd1 0xec36e803b001e 0xec07587408077))) (q (q (w 0x1c6a01dc00f000a 0x15545988085006a 0x2cc4002403584ae 0xec00280350dd2) (w 0x2b9459080ac806b 0x1401a87530077 0xd60078053092a 0x288a02ac29f0285)) (q (w 0x26c419d405d84ba 0x24ec290899700ba 0x3c12e8495043a 0x11441a2856a80cf) (w 0x49c01583170702 0x1740a980670df6 0x97424a821d0b56 0x15429089971276))))))))) (q (q (q (q (q (q (q (q (w 0x183c2f64055801e 0xa0409580d3163e 0x221c5b08487089a 0x12b446488f9151e) (w 0x154254831f0956 0x3c2908997092a 0x215423e81ee80ab 0x17941a284f30ad6)) (q (w 0xc4c18b82fb070a 0x1bec093817d0056 0x16ac033858f02a6 0x125410e84c30b5e) (w 0x14844cb893b04ba 0x13941f44067801e 0x1b04508833f0686 0x37402e829f09ee))) (q (q (w 0x265c02a872100ce 0x125412e821d1276 0x9a02ac521001e 0x1d6c49a8381008e) (w 0x16ac40d85670b2e 0x130c37084950b5e 0x4b2013c00f0daa 0x16ac2b3896900ee)) (q (w 0x9c428d80cf0b5e 0x1b8400784950eb2 0xb042ad826e80bb 0x139c06788870a36) (w 0x148424a805d004e 0x14278805504ae 0xd402986d50986 0x33c0dc4027801e)))) (q (q (q (w 0xb8400482e50912 0x125426186d5004e 0x1543708521001e 0x142788053006a) (w 0x1d6c17f80b68013 0x12542d7881b0aca 0x1f1c1658a98804f 0x10c40a4405d8702)) (q (w 0x139c443885508be 0x3c24a852100ba 0x1b041fe852480df 0x179c3e0837080e3) (w 0x28ac4d183fd0292 0x17406980d901ba 0x9c00784950a42 0x28ac370806f00e2))) (q (q (w 0x148402e80d301b2 0x334013c00f092a 0x14c01a80550012 0x15436e800509e2) (w 0x1401a805309e2 0xa742558a3c8013 0x25d202ac7f900ce 0xcfc39f834307de)) (q (w 0xa7c27b86c10586 0x3640698713112e 0x265c00e805501ba 0x13c412e821d1276) (w 0x95c290800f092a 0x6202ac5550892 0x13cc25a850f0732 0x1804272843507c2))))) (q (q (q (q (w 0x206c2d788870eb6 0x6637084490a42 0xb0452e851b1451 0x155400c84e7110e) (w 0x3c24a86d50986 0x1b6a00cc05504ae 0x15400c80dd003a 0x14c00280090aaa)) (q (w 0x12fc4a24009806a 0xc5c1c0845101ae 0xac034861902ea 0x125444b85b10452) (w 0x1e2c100825d0986 0xda00cc00f0ff2 0x11ac23a84c7055e 0x84c0da87b90582))) (q (q (w 0x1c2c284810b0032 0x634278825d0e8a 0x1fe414e878b0402 0x1cac2aa82da8033) (w 0x95c3fc829d0032 0xff429740198dd6 0x1f1c30a8149097e 0x48c37d8a510916)) (q (w 0x225c36381b5043e 0x34c06c800f092a 0x11c4f1401d84ba 0x1b041a1807106f2) (w 0x125400e829f09ee 0x7612e80d3001e 0x12142ea85710641 0x10140588149163e)))) (q (q (q (w 0x24ac4d285130a46 0x3740078495003a 0x21439586eb04ba 0x1d1400c80dd0e3a) (w 0x13c401a80090e16 0x192004c053000a 0x16ac2e9856512d2 0x762e9809e8033)) (q (w 0x6624a80190b5d 0x3c0d789d90d7d 0x32c3aa8a56806b 0x292c507827304be) (w 0x11e00784950326 0x10452b847d0dc5 0x1d64064826f031e 0x4b4023881704c2))) (q (q (w 0x35406680350dc2 0xbfc007849500e6 0x72c2418886808f 0x130c09a88371036) (w 0x33401a86e1008e 0xc1424a807301aa 0x1e3c1374055801e 0xa6447588370a36)) (q (w 0x18c202ec00f092a 0x283a017c05d005e 0x1e2202ec18f0eaa 0x1c1c227802f0986) (w 0x4b4482830500aa 0x33401a86e100ba 0x3c24a807301aa 0x9bc28d88ea805f)))))) (q (q (q (q (q (w 0x29c0e540558c62 0x147c2c8847f02fa 0x291c29b83eb0baa 0xa443c78a4b13c2) (w 0x10452b84e504be 0x35402a802f120a 0x4b402e80350dc2 0xce424a80cd00e6)) (q (w 0x3c02383090e0e 0xc6c1a284f28083 0x152430084e5086a 0x14842d7881b0a96) (w 0xbc02a8041053e 0x33401a86e101aa 0x125402e8073025a 0x181c2e3402f801e))) (q (q (w 0x1bac00789f110fe 0x130c3a2805d00e6 0xbc24a803b0ea6 0x14c002800f09e2) (w 0x16e411e402f8012 0x3941c58299003e 0x28e412f83f3102e 0x1cc06a88bb0032)) (q (w 0x125406680350dc2 0x1ea00cc00f00d6 0x1a5428f401f8de6 0x120c24085470077) (w 0x342da823d0396 0x97c06e82ff048a 0xd4370801f0a52 0x1cc06c80d301aa)))) (q (q (q (w 0x360078495019a 0x15642dd823d0531 0x343b885cf0baa 0x374013801902f2) (w 0x1cc06a80d301b2 0x3c24a80cd006a 0x125400e85ae801b 0x374039800f019a)) (q (w 0x1c3a00cc0d301b2 0x34437481471642 0xd4278800d01ba 0x360078495019a) (w 0x185c2ac85d300c9 0x343608a590c22 0x36406e84f10032 0x1b8403980d501a6))) (q (q (w 0x3c24a80cd006a 0x1dc424188f4801b 0x9b42ea85c50a2e 0x7240fe8b1f048a) (w 0x7840c78a0f0bea 0xd406c80dd001a 0x125403980d5019a 0xbc44a7400d801e)) (q (w 0x16cc2e78a39047a 0x21fc20981230c0e 0x3c066849513fe 0x6606c80dd00e6) (w 0x13c438e81310ea5 0x64375401d81ba 0x13c438e80850e56 0x9b200cc00d01ba))))) (q (q (q (q (w 0x283c0fe801d14ca 0x3400c818f0e76 0x14c24a8005005e 0x260048073001e) (w 0x1efc002400d8cbe 0x20c00286690aa2 0x12400684950cba 0x27ea00cc009001e)) (q (w 0xc5c3ef84830702 0x9400ec10f0626 0x33400180010056 0x15dc19d800f092a) (w 0x1e2c26185a70b5e 0x8c00e401f9392 0x125406680030056 0x2dc42a4003801e))) (q (q (w 0x30c28f847f0902 0x125412e852104ca 0x4001401d801e 0x16bc2b9801d01c6) (w 0x64e480cd03ce 0xb0c458860d0509 0x15dc000400384ba 0xec400f80030b4e)) (q (w 0x19ac4e486610106 0x3c00684950012 0x139411384dc8007 0x196c1608887008a) (w 0x16ac14e808505ae 0x198406684c30ff2 0x1554004866b1392 0x214002401d800a)))) (q (q (q (w 0x8e27286aa803f 0xe9417f8b610c42 0x16ac2d8801f0cb6 0x1984066800509e2) (w 0x1254004866b1392 0x11a42ff401f801e 0xb0c4588285008a 0xc32e801d003e)) (q (w 0x1400482570cd6 0xe006825d0032 0xe00180090ca9 0x19ac00c893b0ca9) (w 0x12001c0030012 0x85a00ec555022e 0x17cc43f401f884a 0xa74168823104b6))) (q (q (w 0x10642b380010ff2 0x144f882c10586 0xc00c800d0cc2 0x6004800f0cd6) (w 0x3c25080630d81 0x240008654801b 0x4042865c8003 0x600480050762)) (q (w 0x4041801d0cb9 0x3c00184a1000a 0x65c32a40018012 0xc00480010032) (w 0xe049870e8003 0x163a98ae50e55 0x5e411c838f0155 0x294390400980da))))))) (q (q (q (q (q (q (w 0x8e41c780a88033 0x15aa00ec06d02f2 0x1d6c38482190526 0x10145a54025910e) (w 0x27fc48a8850804f 0x1ec40a7402b8bf6 0x51408a811b09da 0xd65a186e8805f)) (q (w 0x2020c1190001 0xf6c0174045805e 0xa2023c001005f 0x11c38f402989e2) (w 0x41ec8044808f 0x14340e84017802e 0x5c00740498582 0x83406880de802f))) (q (q (w 0x136450880010e42 0xf6c39482ad0e4a 0x97410e8001008a 0x1241684053808e) (w 0x1fe4138829d031a 0x126000825d01e2 0x95c024813301bd 0xf6c02080290e4a)) (q (w 0x12540008053008a 0x1caa020c00f008e 0x400b8041005e 0x5c01786dc8083) (w 0x2ca00bc0010082 0x218440c869d01ce 0xf6c220813b0272 0xac00b402f8232)))) (q (q (q (w 0x1a14479402b89b2 0xd4c1a3809508a6 0x142c1e383cb07f2 0x111c22285f70e52) (w 0xb04252842f0882 0x46400b873513e2 0x6743c840418002 0x56a022c5510792)) (q (w 0x2d04252804d0996 0x109400f88cd088e 0x1042a88319008a 0x27c200fc0010232) (w 0x47439a872902de 0x1060008119002e 0x6e4f882c10035 0x7c02080010232))) (q (q (w 0x43438f4045802e 0x1045a18045008f 0x1ca200fc001003e 0x41ec83db023a) (w 0x5c00d810c8083 0x1c7a022c0010232 0xf6402080450036 0x408c801f07b6)) (q (w 0xcdc1a2401b802e 0x1114013850b0ad6 0xb0c25285b1088e 0x27c451589d90582) (w 0x3c0cb80cd035e 0x464290801715f2 0x2ac40bd401f8002 0xf2c0ab82eb008b))))) (q (q (q (q (w 0x16bc2d3858f0c36 0x7c396807d001a 0x2be40cb8121019a 0x1261d88001002e) (w 0xcdc1e3834507e1 0x111c22282e715de 0x27c416082c3094a 0x46400b8af9032e)) (q (w 0x1c7a029c0490002 0x13c40248053010a 0x15600f810c8093 0x215438783370045) (w 0x16c4217844105ce 0x276416082c3094a 0x65c06681af13e2 0x46400b8af9001e))) (q (q (w 0x2bc38f40238002 0x402480550046 0x1143e3404989e2 0x9c2b5834515ae) (w 0x158c2d8858f0c22 0x1ac00687130b5e 0x484066810d000e 0x2be400781970002)) (q (w 0x1394428400d802e 0x1d2022c01703ea 0x89c36784dd04d6 0xb0c2d5803f008a) (w 0x1c3c390871f13e2 0x1241ed83d9001a 0x40668af90a42 0x5c00d819709e2)))) (q (q (q (w 0x2bbc43e83ca8037 0x11042238445015a 0xfe0008121094a 0xfc1ed83d90159) (w 0x27fc4f881090582 0x400d803f8e6e 0xbcc1e3401b802e 0x1c9400980b9084a)) (q (w 0x12945a18447088a 0x27c401582c10e96 0x1260008119002e 0x2d0c38f87990219) (w 0x6c00080490e6a 0x7c02980228093 0x2ad438f401f8056 0x1f42ee81370796))) (q (q (w 0x1292011c0010242 0x1c7c22080430bc2 0x1cc4011810d0e22 0x12408c801f0e5a) (w 0x6c00b80010242 0x25c05e81fe803f 0x18f42308177096a 0x189c305842f06a2)) (q (w 0x1c52a84d901e6 0x408c81210172 0x27c416081af13fe 0x42003c017001e) (w 0x18fc56e8099012e 0x29542178b5102ee 0x27c416080070e4a 0xf641ed8017035e)))))) (q (q (q (q (q (w 0x1e02080010232 0x41ec83db008d 0x340b888468023 0x16c42908419019a) (w 0x3c0d789d9032e 0x5c57c89f10586 0x136408984dc801b 0x343878725044e)) (q (w 0xb0c0cb80450b56 0x6bc4f8800713b2 0x7c1ed83d90022 0x75400080cd15f2) (w 0xfc00780170036 0x3a003c0170002 0x2bc36e400d80c2 0x32008c001001a))) (q (q (w 0xd437486dd0f32 0x233200dc001000e 0xf2c28582eb110a 0x4dc02d864f0ece) (w 0x7e000811901ee 0x1b94220815f1305 0x7c00680110dba 0x1c36f86eb0036)) (q (w 0x1b72008c0010232 0x441ed83d9001a 0x5c2508001000e 0x9a40094001801e) (w 0x43bc400787a2 0x3e0008436801b 0x43a3818d1115 0x3c00686690e6a)))) (q (q (q (w 0x4600082790dd2 0x3343c986a50bf5 0x241434188ba802f 0x6e00084a1019a) (w 0x194200fc00102cd 0x21c438f40238582 0x53c04e80368057 0x1340d1802102ee)) (q (w 0x10bc08482bb04fa 0x40c008875b0512 0x40d7888d12be 0x53c1e987a0806b) (w 0x26a41e480fb0bee 0xb141e283f91222 0xf4444680110582 0x197a01fc0010206))) (q (q (w 0x1de44af803f006a 0x41c32e40418002 0x44af80068087 0x106020800e800f) (w 0x104022c00d0cd5 0x257c01f80348083 0xcf41ca40358002 0x18240c3803a808f)) (q (w 0x221c3ad84e90c36 0x1cdc01dc5211436 0xa0413f81af0352 0x241409780bf0d06) (w 0x403984a1019a 0x27640fd88de8093 0x6bc3a3887f01aa 0xdd2029c0730942))))) (q (q (q (q (w 0x221c26b814f00a2 0x44446803f088e 0xe5c49881590002 0x96c00383d10136) (w 0x14c320810312be 0xec4008804902f2 0xd438f403f8002 0x12cc4d982f0806b)) (q (w 0x29c4fa802d0596 0x6bc3a3887f00a6 0x429080730942 0xfc4388034805b) (w 0x82c13e40358002 0xec401a810312be 0xb402440358002 0xea01fc74d0e62))) (q (q (w 0x1a0c0d4828104fe 0x334482812f017e 0xee00080730942 0x441d88035007d) (w 0x1d1c0948016806b 0x9a43e14017893a 0x5c320810312be 0x14ac19986ef05d6)) (q (w 0x1cc2908a0909e2 0x40088035093a 0x6343d684fc807f 0x6bc3a384d913b2) (w 0xaa024c49d019a 0x4401a8049007e 0x2d4427881d50002 0x1040078035093a)))) (q (q (q (w 0x1bbc17584788057 0xf5201fc3b10416 0x20d422084a50046 0xfc39583d70202) (w 0x1cc27881d50e6e 0x1040078035093a 0xb2c4fa40238056 0x15ac0d28395067a)) (q (w 0x1a0a015c4a10a42 0x424c81af019a 0x128c3ce804c806b 0x191c003809b072e) (w 0x42401a890502f2 0x443887270206 0x24c44688198806b 0x41404d83970f3a))) (q (q (w 0x191c12d8269000e 0x1c9c08180350cb2 0x1ccc000895f10e2 0xd60118041001e) (w 0x5b426c85571619 0x44af852b0a42 0x3c0088751007f 0xd43a488710e4e)) (q (w 0x8c39980010046 0xd6000869b0047 0x15fc0a7803d0221 0x441fc80271352) (w 0x444686e1019a 0x228c218802a804f 0x425080731436 0x22ec05f80268057)))))))) (q (q (q (q (w 0x12840398a1b120a 0x33437086eb0056 0x11444fa40278022 0xfe41e682eb004e) (w 0x1bac37080cd0056 0x408184a10022 0x12d40d08808804f 0xfe416b856b009a)) (q (w 0x26c48884470296 0x155c31b82eb000e 0x9c2788b510dde 0x1cc295810312be) (w 0x1b7400786eb0942 0x40118011006a 0x8c373800110e2 0x53c04081be800f))) (q (q (w 0xbb41d6808c801f 0x1e41ca83a90cda 0xa7413b40118862 0x5400f80c70f5e) (w 0x21a40008007033e 0x4200fc0450002 0x4fc408856b034a 0x196c33080c70942)) (q (w 0x1c00a85210ef2 0x11406688690002 0x46000801f09e2 0x7e38a826508c1) (w 0x189c0d787930de2 0x9da011c811093a 0x9e000819f12be 0x17ec219844b0d1d)))) (q (q (q (w 0x194c4eb403589b2 0x8c408843101f2 0x5441d1856b05be 0x198400a80c70a42) (w 0x1c32d80330712 0xd432f40338002 0x127402283fb0802 0x10629580070cb6)) (q (w 0xcc02080230cbd 0x196c3308665004e 0x1c0228011001a 0x46000869b019a) (w 0x400887790ccd 0x44af827a8023 0x95c0e981db009e 0x8e000819f08d6))) (q (w 0x13c400d81af0075 0x6e003871d0046 0x1cc0168a1b0721 0x1d6c42a82c50606) (w 0xff44af801b089a 0x1c74278871b080a 0x24cc00080070046 0x1b87f2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,116556554829908),(2,8456732768),(3,213),(4,4169401032363879833612),(5,122603130593312),(6,153),(7,8560027924662559227944),(8,794648),(9,14631420108),(10,138546787024920),(11,21103948884454070547651134632843616281),(12,8322375776),(13,596723672520683866282829209625),(14,4169401032363879833614),(15,257508152414182962355876569094),(16,1531956),(17,16173924392),(18,21104030014092485191226313072179626028),(19,40),(20,123153691844648),(21,21104030033901339282308810003085336601),(23,1843353),(24,8892253984815909576745),(26,1416266118938142421071080398022577202273902633),(27,12483674284),(28,127557577244821),(31,594278923388916957990330572841),(33,132501352480792),(34,1032216),(35,33853944744786187493326892),(36,4705833502600562508931972529987609),(37,76472675504760985486213217),(38,1564844),(41,314473344117064505868792569872),(43,262471096758663081733174534164),(44,17181409320),(47,247720521171632135),(67,684622468900487209),(80,12483698833),(90,9298239993615932465245),(93,2072817),(98,1135023661175808093),(102,67),(106,4685941425711475925000),(112,16912310364),(116,90170222338100),(118,120958896726068),(119,468421095859625989),(122,10268876852),(126,12617908396),(127,990895281846394932),(130,14966947960),(131,1974497),(160,1135023662786420829),(166,262471096758649558290512683028),(167,9798992004),(168,68727060734029),(170,95044101707482679754669114417793877702729621251219502),(172,8892312542607792283784),(176,17181057076),(177,8191210147224308711544),(180,8302016720152378327173),(181,1080987070099554358),(191,27112816739),(193,21104030011615395817869537819633401902),(194,572024230469443663),(196,138554572021800),(207,11073388584),(208,11611185204),(209,11074052148),(210,68727664771117),(217,262462028929455148593148272647),(234,16108036137),(236,468412297619251205),(263,1080994216388567092),(266,103364026212404),(275,2535563671855448907461402672087084),(277,76170591731938091172896853),(299,16174686248),(315,12617809972),(318,103365100077108),(339,102815344263220),(344,103909553528857),(345,16980090932),(369,32039670540121858879045636),(387,6936574779054211907592),(392,1139507474359001140),(400,15053020595190753755202),(403,131951395651636),(404,68725584339004),(409,131948576833633),(436,1000293939306824139044091813943),(438,738659064875753492),(447,436900846203306001),(458,33853944744784538091667500),(482,4686035995257410584622),(498,15100510310),(517,563009333559468052),(526,1135023660840230966),(563,7583637521),(565,16175145000),(566,123314344747336099095494722),(593,113812205387921),(594,122060287754390),(601,88255421988844984502124548),(605,247711724743057416),(616,122406875479741549290717209),(621,1049422835011190824),(628,13503521126143398363182),(636,262471096758649569837196713990),(638,314474553079809162984198832194),(641,544961945942655001),(648,4464575975086398824489),(668,131951059804241),(687,1787965337157812228),(693,69827377856604),(711,3318049),(715,3252517),(727,1819512527466643500),(749,3252551),(753,14794766178158820032578),(754,14942340130748496445506),(755,14610298737421724516418),(757,1801489334609272850),(759,382819713698390024),(765,4685981958111276490793),(771,468430989786751023),(801,563017030140862524),(822,563017029335531597),(825,2535581006945265998886185518415876),(831,554664240804943091941170118697),(833,2109534023489608060040094884749333),(843,4464607518426269147177),(846,122060287320199),(853,8275532637153536919841301003255852),(868,120409275154574),(869,20771337580031890126993015319470374932),(888,3911124121526621863942),(893,14647012062339038109700),(900,69825498669118),(913,468400752277233669),(927,69825297080375),(931,463901000940683289),(941,69827377741886),(950,572024230469492798),(960,38085074455495893286748226),(969,4685981958108659130390),(983,69827377725500),(995,68725986926624),(1000,62128917299292),(1001,69822679752751),(1005,508960088904769544),(1009,508933148923707417),(1011,508960090515251217),(1012,508960090381033489),(1013,436871705521209361),(1032,69825498677327),(1034,563003286044188704),(1037,3910993502292410744876),(1050,10134519934),(1055,563003285440143392),(1060,122106193763040056035655730),(1063,168797668150216573936684183442075429158916),(1076,16980516916),(1079,572025879736934494),(1083,1080943083862237225),(1085,25389877416324768745963524),(1087,4464575966839121977352),(1088,32039855016569794759639046),(1091,69827377872958),(1094,1204276),(1095,102266460635152),(1097,2287643990609495269397),(1098,103365099290645),(1100,34088551653395),(1101,2576128490155799620174094440783916),(1103,572010485097603104),(1105,4686036002956072681524),(1106,122058542555271),(1119,98531217785703121776091175),(1122,38387305766268418042265644),(1128,10134519928),(1131,4685981958661032509487),(1138,131956496638158),(1151,572024229395554336),(1154,22542136057876),(1156,247720521641435143),(1163,572024229395554366),(1177,16980517084),(1178,122408425186410819356295234),(1179,119688342092277903713206338),(1184,1153038058476961808),(1187,120409140920460),(1192,468427692862636064),(1199,1548340),(1200,122602056810576),(1205,118757524668551),(1206,132506721820724),(1210,314474552821491685659863695422),(1215,52232909922324),(1216,4058752127205888016406),(1217,572025879736934462),(1219,139104395952316),(1221,15089819494550314680345),(1226,15089819494548301324294),(1239,3837359663229853573145),(1250,436871705521192977),(1260,544994385696464934),(1261,1639371844329504829),(1264,262472306053435592238002880532),(1293,572025879132758024),(1315,32040076422541273222185026),(1316,4685981958660092977200),(1339,418881500093194260),(1393,508963937866588197),(1394,2072801),(1403,508950742921715737),(1409,81915294171144),(1420,123314344747334449559617602),(1442,14496768136),(1443,572019281593229374),(1448,62129386627089),(1456,495453140528062471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598491 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x115422c8431008d 0x13c4015402d91fe 0x8c003871d0e26 0x1c05d871b0036) (w 0xb444b6804c8037 0x4235825712be 0x213c49b837e8047 0x24243f589c50df6)) (q (w 0x11b41db89508067 0x1d04250898b120a 0x14c062403b8806 0x13c4003803b02f2) (w 0x33400d83f91266 0x2c6201dc0230022 0x24242198057132a 0x10644f845508b2))) (q (q (w 0x1040bc80530e69 0xec00d80e109e2 0x10606680110046 0x19b41df851d1125) (w 0x1c2448b83950682 0x6942b588c5005a 0x38402085210c86 0x44066801b09e2)) (q (w 0x443480010076 0xfe44998140805b 0x3441b6403b800e 0x106000819f04fa) (w 0xc8435583ed0349 0x20fc1ad8057132a 0x11e40a84591212 0x425a88950815)))) (q (q (q (w 0x1d4c224822b08f6 0x13e000800712be 0xc404b86c90025 0x223441a814f0946) (w 0x68c026800112be 0x5e4325804f0342 0x4843a98041008e 0x1d1401d895f09e2)) (q (w 0x6c01688690002 0x4e0008011019a 0x1ba420e802b0045 0x1b842788011019a) (w 0x21a400380130dd6 0x67c13b40138002 0x62400dc2b30002 0x1c8c43d402d8002))) (q (q (w 0x411c89c50fd6 0x127448489410077 0x235c0aa40418002 0x1134228875b0e7e) (w 0x1c4c20283fd0082 0x1c7424e8521030a 0x942f583688083 0x178c44d8899110e)) (q (w 0x228c25b8431126a 0x614020856b034a 0x112438d85570a42 0xb424e87130e3a) (w 0x9600080070e2e 0x112408f800b0cfd 0x18f407f814f0e2e 0x127409089090076))))) (q (q (q (q (w 0x415980ed0e2e 0x11342fd87108017 0x1c5c016871d0016 0x4c1fc8007004a) (w 0x82005c0cd0022 0x8540a7403b8002 0x19fc084811f1606 0x223403987d1085e)) (q (w 0x1c38b81210892 0x2c00082b30002 0x4c066802d004a 0x4c0c4400b8022) (w 0x127401a80c4804b 0x100c1fd8401016a 0x22540a6402d800e 0x257c16b804d0342))) (q (q (w 0xd6000802d01c2 0xb5c01a82c1168d 0xd6000874b12be 0x192401a80210141) (w 0x155c016874b0fd2 0x4c00580250892 0x8600080cd0022 0x179c27c81d90abd)) (q (w 0xac24e84b709ea 0x1c2444389170366 0x15ac0d288c51132 0x38401085210f5e) (w 0x44009800b005a 0x860008025019a 0x5043f481610c95 0x11242ab80210e9a)))) (q (q (q (w 0x400380110026 0x9615c82768043 0xca00dc0010035 0x14e432280ef02f2) (w 0xae39c840107f6 0x28c016c0530e61 0xae29584a10056 0x42c02584df1101)) (q (w 0x2bdc1db805f025a 0xfec1fc80730712 0xae4015849d0666 0x227c4c583208057) (w 0xcc0bc802c8067 0x1ce42508811135e 0xb424e89ae805b 0x334009801b0056))) (q (q (w 0xd601080110016 0x165c2ed88bf0965 0x204400b80ef126e 0x1cc1c487d10fb6) (w 0xac016849d006a 0x4c00580210036 0xccc00080cd0022 0x6c015802d093a)) (q (w 0x44009800b0042 0xd943c04017819a 0xe3c00e87e709fe 0x1d343a2864b10ee) (w 0xedc25d8880803b 0x1f6c57b803d05f6 0x53c39b80730712 0xfec200801d01fe)))))) (q (q (q (q (q (w 0x223424e82b307f2 0x7600087450e9a 0x5dc08483071069 0x1cc3e88099085e) (w 0x284188804d006e 0xec00e87e90c96 0x6c00b874d0566 0x44066800b0042)) (q (w 0x5aa005c0010026 0x112400980110242 0x1d22005c0070016 0x261c3a740138046) (w 0x1c38c83f90806 0x14bc4ed8532802f 0x20443e38032803b 0x7630b801c8043))) (q (q (w 0x21a015c5210bca 0x564216869d01fe 0xddc1c0802b07c2 0x484224800708a6) (w 0x26ba015c0011022 0x1c38c87330932 0xce4ca86f0805b 0xac01689350039)) (q (w 0x191c12d8031020a 0x14841ef802102f2 0x4c39e81210892 0x1d3c3a4895f002e) (w 0x1d4400080070e32 0x334008800b0dce 0x4e00587490176 0xfe40b280890011)))) (q (q (q (w 0x67c012874e8013 0x3f200bc00b0002 0x2714323888f0622 0x7600082b30076) (w 0x234402681050949 0x191c045808f0122 0xacc1fc800902ca 0xf7c3a7801d01a2)) (q (w 0x42248121000e 0x4159827c8013 0x23444b081628043 0x840d081a3009a) (w 0x1d3c00e80d10012 0x4400b80010712 0x162004c00b0026 0x13c4224895f0aae))) (q (q (w 0x1cca008c0010a56 0x1d442788449007e 0x2c00980090022 0x2e000895e8013) (w 0x52008c0011119 0x9da009c00115ca 0x413e40158002 0x7600081a0802f)) (q (w 0x83a010c0010345 0x41e240258002 0xb600080f48057 0x3fa018c001064d) (w 0x415340358002 0xee000819e806f 0x136a01ec00101d1 0x4341403f8002))))) (q (q (q (q (w 0x2400680428003 0x10400686648083 0x24006865c8083 0x11e53b83ba8087) (w 0x147413180010d95 0xaa025c2830512 0x8d402582c3044e 0x286c029887f01aa)) (q (w 0x6bc027c49700e6 0x33405d87290046 0x1cac02087250e42 0x1c7c00380090e1e) (w 0x8e00487270012 0x14644384ab12e9 0x13e0d789d9009d 0xcc4ca840713c1))) (q (q (w 0x6b40d484e90c4a 0x1f4c0fd804a8067 0x1d6c01981cb0392 0x12ac0398a1b110e) (w 0xbec0254033910e 0x128430381af0a22 0x1d1c039887f03f6 0x14e08380228097)) (q (w 0x101c1ff8a470305 0x286c01982c50056 0x9c039804f0942 0x33457287490e96) (w 0x1ce401180410012 0x1d3400380530e2e 0x41c36e402380a6 0x8e01180090dca)))) (q (q (q (w 0xd7c28c8047148d 0x17ec34b848712fe 0x4015c49d09b2 0x1c7c019c1af0f26) (w 0x1c38780cd0083 0x8c24f80430e42 0x1c9c00487290036 0x6e01180290012)) (q (w 0x1c84066849d0081 0x8c00380090e1e 0x2439380430036 0xf92009c0130037) (w 0x4c00180190066 0x240668007093a 0xe00d80270046 0x6c0018ae50e9d))) (q (q (w 0x4e1bd8a488007 0x662c7817d09a1 0xa611b82330b5d 0x5f428f827f025d) (w 0xb8c2f3858d0a4e 0x2b8c0c883830abe 0x1f8c0d681a90b5e 0x1cc01480130a06)) (q (w 0x17ba009c49d0032 0x276401940298216 0x2782019c49d035e 0x106443875b09be) (w 0x1c32d80490e21 0x7a021c4f103aa 0x13643c9802b16c2 0x1274330865f035e))))))) (q (q (q (q (w 0x212413f8000803f 0xffc1f580190ce6 0x1d6c020805101b6 0x60a8849d110e) (w 0xb0c00c817f0025 0x1cc39680290002 0x2d44021801f0066 0x127400480cd001a)) (q (w 0x601380030046 0x58a006c8a5029d 0x5a009c01d0042 0x11d401c834f004a) (w 0x2604084801308f2 0x8c24f84f1000e 0x13c40ea8441035e 0x1ccc3b682c109b2))) (q (q (w 0x6c00185210002 0x3a000c023004e 0xb45a2896b007e 0xec33583db007a) (w 0xac400a40038002 0xc003871d0076 0xe00480010e56 0x32007c0010089)) (q (w 0x3600e8021009a 0x143a2804b0e6d 0x3c38e80cd0012 0x1600380010006) (w 0x251c472809b02d1 0xc40458035006e 0x1416088a5029e 0x192c008800b001a)))) (q (q (w 0x13c4395844108ce 0x401180030012 0x1952000c0010ea2 0x400486dd005e) (w 0x457286dc8007 0xa3419440058012 0x12e450d8a471036 0x260c437815109fa)) (q (w 0x33406a80050dd2 0x1c36d80090dc2 0xc0138073093e 0x1bac01184d90002) (w 0x86df0002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h15 h28 h36 h44 h58 h59 h64 h78 h79 h92 h96 h100 h107 h114 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2598491 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1081 21),Z2340,Z3755⟩,⟨Z181,Z1358,Z2610,Z3995⟩,⟨(R u78 Z503 78),(R Z1791 u43 43),(R (R Z2885 u64 64) u184 184),Z4096⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2022 36),Z3443,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨Z35,(R u21 Z1143 21),(R u78 Z2370 78),Z3823⟩,⟨(R Z349 u69 69),Z1518,(R u36 Z2667 36),(R Z4015 u127 127)⟩,⟨Z565,(R u37 (R Z1888 u5 5) 37),(R u57 Z3106 57),Z4135⟩,⟨(R u114 Z927 114),(R Z2058 u100 100),Z3501,(R u114 Z927 114)⟩⟩,⟨⟨(R u1 Z91 1),Z1214,(R u107 (R u79 Z2415 79) 107),(R Z3911 u115 115)⟩,⟨(R u1 Z411 1),Z1553,(R Z2778 u50 50),Z4036⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 Z1911 37),Z3225,Z4158⟩,⟨Z989,Z2154,Z3603,Z989⟩⟩,⟨⟨(R u36 Z150 36),(R u57 Z1245 57),Z2482,Z3934⟩,⟨(R Z480 u14 14),(R u37 (R u1 Z1672 1) 37),Z2815,(R Z4059 u91 91)⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 Z1970 37),Z3322,(R (R u78 Z720 78) u80 80)⟩,⟨(R u21 Z1046 21),Z2276,Z3651,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u85 Z1104 85),(R Z2351 u14 14),Z3767⟩,⟨Z247,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2618 u59 59) u179 179),(R Z4003 u115 115)⟩,⟨Z512,(R u36 Z1822 36),Z2899,Z4100⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2028 36),Z3469,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1157 85),(R u78 Z2374 78),Z3866⟩,⟨(R Z378 u136 136),(R u96 (R u78 Z1529 78) 96),(R u37 (R u21 Z2710 21) 37),Z4020⟩,⟨Z576,(R u101 Z1892 101),(R u57 Z3118 57),Z4139⟩,⟨Z941,(R Z2063 u100 100),Z3519,Z941⟩⟩,⟨⟨(R u1 Z104 1),Z1218,Z2435,Z3916⟩,⟨(R u1 Z421 1),(R (R Z1577 u15 15) u32 32),Z2793,(R Z4043 u115 115)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1934 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4162 u124 124)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2166 u105 105) u122 122),Z3611,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u36 Z156 36),Z1294,(R Z2486 u80 80),Z3938⟩,⟨Z488,(R u101 (R u65 Z1698 65) 101),Z2829,(R Z4063 u91 91)⟩,⟨(R u79 Z764 79),(R u101 Z1986 101),Z3327,(R u79 Z764 79)⟩,⟨(R u85 Z1060 85),(R u37 Z2285 37),Z3666,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1128,Z2358,Z3810⟩,⟨(R u78 Z288 78),(R u21 Z1456 21),(R u36 Z2653 36),Z4007⟩,⟨(R (R Z538 u15 15) u43 43),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2909,(R Z4117 u115 115)⟩,⟨Z895,Z2035,Z3475,Z895⟩⟩,⟨⟨(R u65 Z64 65),Z1182,Z2385,Z3899⟩,⟨Z386,(R u96 (R u78 Z1538 78) 96),(R u101 (R u85 Z2736 85) 101),(R Z4027 u115 115)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1898 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4150 u115 115)⟩,⟨Z946,Z2117,Z3525,Z946⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1223 96),Z2450,Z3922⟩,⟨Z459,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u114 Z2797 114),(R Z4047 u124 124)⟩,⟨(R u78 Z704 78),(R u101 Z1938 101),(R u96 Z3305 96),(R (R Z4166 u124 124) u127 127)⟩,⟨(R Z1036 u92 92),(R u107 Z2205 107),Z3635,(R Z1036 u92 92)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u114 Z2586 114),Z3983⟩,⟨Z495,(R Z1737 u50 50),Z2859,Z4085⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1998 101),Z3415,(R (R u79 Z772 79) u80 80)⟩,⟨(R u85 Z1065 85),(R Z2299 u173 173),Z3697,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1133 21),(R u78 Z2365 78),Z3817⟩,⟨(R u79 Z334 79),(R u85 Z1487 85),(R u36 Z2657 36),(R Z4011 u124 124)⟩,⟨(R u107 (R u79 Z545 79) 107),(R u37 Z1873 37),(R u57 Z2926 57),(R Z4121 u124 124)⟩,⟨Z920,Z2051,Z3495,Z920⟩⟩,⟨⟨(R u65 Z70 65),Z1201,(R (R Z2408 u15 15) u43 43),Z3904⟩,⟨(R Z404 u80 80),(R u96 (R u78 Z1542 78) 96),Z2768,(R Z4031 u124 124)⟩,⟨(R (R Z614 u80 80) u92 92),(R u37 Z1906 37),(R (R Z3206 u122 122) u125 125),Z4154⟩,⟨Z957,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3550,Z957⟩⟩,⟨⟨Z139,Z1227,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3927⟩,⟨Z473,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2811,(R Z4052 u91 91)⟩,⟨(R u78 Z714 78),(R u37 Z1959 37),Z3317,(R u78 Z714 78)⟩,⟨(R Z1040 u92 92),(R u107 Z2253 107),Z3644,(R Z1040 u92 92)⟩⟩,⟨⟨Z173,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3989⟩,⟨Z499,Z1765,Z2875,Z4092⟩,⟨Z795,(R u36 Z2016 36),Z3425,Z795⟩,⟨Z1076,Z2329,Z3742,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1082 21),Z2341,Z3756⟩,⟨Z184,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2613,Z3996⟩,⟨(R u78 Z504 78),(R u107 Z1809 107),Z2887,(R Z4097 u124 124)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2023 36),Z3445,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1144 21),(R u78 Z2371 78),Z3824⟩,⟨Z353,(R (R Z1521 u14 14) u32 32),(R u114 Z2686 114),(R Z4016 u127 127)⟩,⟨Z566,(R u101 Z1889 101),(R u57 Z3111 57),Z4136⟩,⟨(R u114 Z929 114),(R Z2059 u100 100),Z3505,(R u114 Z929 114)⟩⟩,⟨⟨(R u1 Z92 1),Z1215,(R u79 Z2417 79),Z3913⟩,⟨(R u1 Z415 1),Z1566,(R u114 Z2790 114),Z4037⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1913 37),Z3227,Z4159⟩,⟨Z990,Z2156,Z3604,Z990⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1248 57),(R Z2483 u80 80),Z3935⟩,⟨(R Z481 u14 14),(R u37 (R u1 Z1677 1) 37),Z2816,(R Z4060 u91 91)⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 Z1972 37),Z3323,(R (R u78 Z721 78) u80 80)⟩,⟨(R u21 Z1050 21),(R u37 Z2278 37),Z3661,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1109 85),(R Z2353 u14 14),Z3769⟩,⟨(R u78 Z284 78),Z1447,(R (R Z2619 u59 59) u179 179),(R Z4004 u115 115)⟩,⟨Z515,(R u36 Z1825 36),Z2906,(R Z4101 u127 127)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2029 36),Z3470,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1169 85),(R u78 Z2375 78),Z3868⟩,⟨(R Z379 u136 136),(R u96 Z1530 96),(R u37 (R u21 Z2716 21) 37),Z4021⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1894 101),Z3158,(R Z4140 u127 127)⟩,⟨Z943,(R u57 Z2070 57),Z3521,Z943⟩⟩,⟨⟨(R u65 Z115 65),(R u96 Z1219 96),Z2437,(R Z3917 u127 127)⟩,⟨(R u65 Z437 65),(R u96 (R u79 Z1582 79) 96),Z2794,Z4044⟩,⟨(R u79 Z656 79),(R u101 Z1935 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4163⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z2167 u105 105) u122 122),Z3612,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u36 Z157 36),Z1305,(R Z2487 u80 80),(R Z3939 u127 127)⟩,⟨Z489,Z1712,Z2842,(R (R Z4064 u91 91) u127 127)⟩,⟨(R u79 Z766 79),(R u101 Z1988 101),Z3328,(R u79 Z766 79)⟩,⟨(R u85 Z1061 85),(R u37 Z2287 37),Z3668,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1129,(R u78 Z2359 78),Z3811⟩,⟨(R u78 Z293 78),(R u21 Z1462 21),Z2654,Z4008⟩,⟨(R u79 Z539 79),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2923 57),Z4118⟩,⟨Z897,Z2045,Z3488,Z897⟩⟩,⟨⟨(R u65 Z65 65),Z1189,Z2390,Z3900⟩,⟨(R Z400 u80 80),(R u96 Z1539 96),(R u101 (R u85 Z2742 85) 101),Z4028⟩,⟨Z606,(R u101 Z1901 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z4151 u115 115) u124 124)⟩,⟨Z953,Z2122,Z3545,Z953⟩⟩,⟨⟨(R u65 Z126 65),Z1224,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3923⟩,⟨Z462,(R u96 (R Z1654 u92 92) 96),Z2799,Z4048⟩,⟨(R u78 Z705 78),(R u101 Z1940 101),(R u96 Z3306 96),(R Z4167 u127 127)⟩,⟨(R Z1037 u92 92),(R u123 (R u107 Z2206 107) 123),Z3639,(R Z1037 u92 92)⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3984⟩,⟨(R u78 Z496 78),(R u114 Z1755 114),Z2862,Z4086⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1999 101),Z3417,(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1066 85),(R u101 Z2304 101),Z3701,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1140 21),Z2366,Z3820⟩,⟨(R u79 Z335 79),(R (R Z1496 u89 89) u125 125),(R u36 Z2664 36),(R Z4012 u124 124)⟩,⟨(R u107 Z547 107),(R u37 Z1875 37),(R u57 Z2927 57),Z4122⟩,⟨(R u114 Z922 114),Z2052,Z3496,(R u114 Z922 114)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1203 u32 32),(R u107 Z2409 107),Z3905⟩,⟨(R Z405 u80 80),(R u78 Z1543 78),Z2769,Z4032⟩,⟨(R (R Z616 u80 80) u92 92),(R u37 Z1907 37),(R (R Z3207 u122 122) u125 125),Z4155⟩,⟨Z959,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3551,Z959⟩⟩,⟨⟨Z141,(R u96 Z1228 96),Z2472,Z3929⟩,⟨Z474,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2812,(R Z4054 u91 91)⟩,⟨(R u78 Z715 78),(R u37 Z1960 37),Z3318,(R u78 Z715 78)⟩,⟨(R Z1041 u92 92),(R u107 Z2256 107),Z3645,(R Z1041 u92 92)⟩⟩,⟨⟨Z175,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3990⟩,⟨Z500,(R u36 Z1771 36),(R (R Z2880 u64 64) u184 184),Z4093⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u36 Z2017 36),Z3427,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1077 21),Z2330,Z3746,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1083 21),Z2343,Z3757⟩,⟨(R Z189 u100 100),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2615 u59 59) u179 179),Z3999⟩,⟨Z505,(R (R Z1814 u100 100) u115 115),Z2896,(R Z4098 u124 124)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2024 36),Z3447,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u1 Z38 1),(R Z1154 u151 151),Z2372,Z3825⟩,⟨Z370,(R (R Z1524 u14 14) u32 32),(R (R (R Z2698 u100 100) u115 115) u124 124),Z4017⟩,⟨Z567,(R u101 Z1890 101),(R u57 Z3112 57),Z4137⟩,⟨Z930,(R Z2060 u100 100),Z3506,Z930⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1216 96),(R u107 (R u79 Z2421 79) 107),Z3914⟩,⟨(R u1 Z417 1),Z1571,(R u114 Z2791 114),Z4039⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1932 101),Z3231,(R Z4160 u127 127)⟩,⟨Z992,Z2158,Z3608,Z992⟩⟩,⟨⟨(R u36 Z154 36),(R u57 Z1251 57),(R Z2484 u80 80),Z3936⟩,⟨(R Z484 u14 14),(R u37 (R u1 Z1678 1) 37),Z2823,(R Z4061 u91 91)⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 Z1974 37),Z3325,(R (R u78 Z723 78) u80 80)⟩,⟨(R u21 Z1053 21),(R u37 Z2281 37),Z3663,(R u21 Z1053 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1110 85),(R Z2354 u14 14),Z3773⟩,⟨Z285,(R u21 Z1449 21),Z2647,Z4005⟩,⟨Z520,(R u36 Z1831 36),Z2907,(R Z4102 u127 127)⟩,⟨Z883,(R u36 Z2030 36),Z3471,Z883⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1170 85),Z2376,Z3895⟩,⟨Z380,(R u78 Z1536 78),(R u37 (R u21 Z2719 21) 37),Z4023⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1895 101),Z3178,(R Z4148 u115 115)⟩,⟨Z944,(R u57 Z2074 57),Z3522,Z944⟩⟩,⟨⟨(R u65 Z116 65),Z1220,Z2439,Z3920⟩,⟨(R u65 Z443 65),(R u96 (R u79 Z1587 79) 96),Z2795,Z4045⟩,⟨(R u78 Z702 78),(R u101 Z1936 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4164 u127 127)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z2168 u105 105) u122 122),Z3613,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z158,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2511 u50 50),Z3981⟩,⟨(R u78 Z491 78),(R u36 Z1723 36),(R (R Z2854 u115 115) u127 127),Z4081⟩,⟨(R u79 Z767 79),(R u101 Z1996 101),Z3352,(R u79 Z767 79)⟩,⟨(R u85 Z1062 85),(R u37 Z2290 37),Z3670,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1130 21),Z2361,Z3813⟩,⟨(R Z296 u69 69),(R Z1470 u157 157),(R u36 Z2655 36),Z4009⟩,⟨(R u107 Z542 107),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u57 Z2924 57),Z4119⟩,⟨(R Z906 u50 50),Z2046,Z3489,(R Z906 u50 50)⟩⟩,⟨⟨(R u65 Z68 65),Z1194,(R (R Z2404 u15 15) u43 43),Z3901⟩,⟨(R Z401 u80 80),(R u96 (R u78 Z1540 78) 96),Z2753,Z4029⟩,⟨(R (R Z612 u80 80) u92 92),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4152 u115 115)⟩,⟨Z954,Z2126,Z3546,Z954⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1225 96),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3924 u91 91)⟩,⟨Z463,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2803,(R Z4049 u127 127)⟩,⟨(R u78 Z706 78),Z1957,(R u96 Z3310 96),(R u78 Z706 78)⟩,⟨Z1038,(R u107 (R Z2218 u105 105) 107),Z3641,Z1038⟩⟩,⟨⟨Z162,(R (R Z1335 u89 89) u92 92),(R (R u114 (R Z2589 u113 113) 114) u122 122),(R Z3985 u91 91)⟩,⟨(R u78 Z497 78),(R u114 Z1758 114),Z2863,(R Z4089 u115 115)⟩,⟨(R (R u79 Z774 79) u80 80),Z2009,Z3422,(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1068 85),(R u101 Z2311 101),Z3703,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1141 21),Z2367,Z3821⟩,⟨(R u79 Z343 79),Z1500,Z2665,Z4013⟩,⟨(R u107 (R u79 Z551 79) 107),(R u37 Z1879 37),(R u57 Z2928 57),(R Z4123 u127 127)⟩,⟨Z923,Z2053,Z3498,Z923⟩⟩,⟨⟨Z88,(R Z1206 u32 32),(R u79 Z2412 79),Z3907⟩,⟨Z406,(R u78 Z1545 78),(R Z2774 u50 50),(R Z4033 u127 127)⟩,⟨(R (R Z617 u80 80) u92 92),(R u37 Z1908 37),(R (R Z3209 u122 122) u125 125),(R Z4156 u124 124)⟩,⟨Z968,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3598,Z968⟩⟩,⟨⟨(R u36 Z148 36),(R u57 Z1239 57),Z2475,Z3931⟩,⟨Z475,Z1659,Z2813,(R Z4056 u91 91)⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1961 37),Z3319,(R (R u78 Z718 78) u80 80)⟩,⟨(R u21 Z1044 21),Z2262,Z3647,(R u21 Z1044 21)⟩⟩,⟨⟨Z178,(R (R Z1339 u89 89) u122 122),Z2606,Z3991⟩,⟨Z501,(R u36 Z1772 36),(R (R Z2881 u64 64) u184 184),Z4094⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z2019,Z3428,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1078 21),Z2332,Z3752,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1085 21),Z2346,Z3765⟩,⟨(R Z191 u100 100),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2616 u59 59) u179 179),Z4000⟩,⟨Z509,(R u36 Z1819 36),Z2897,Z4099⟩,⟨(R u21 (R u1 Z849 1) 21),Z2025,Z3449,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1156 85),(R u78 Z2373 78),Z3854⟩,⟨Z373,(R u96 Z1527 96),Z2700,(R Z4018 u91 91)⟩,⟨Z570,(R u101 Z1891 101),(R u57 Z3117 57),(R Z4138 u124 124)⟩,⟨Z936,(R Z2062 u100 100),Z3517,Z936⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1217 96),(R u107 (R u79 Z2426 79) 107),(R Z3915 u124 124)⟩,⟨(R u1 Z420 1),(R (R Z1574 u15 15) u32 32),(R u114 Z2792 114),Z4041⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1933 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4161 u127 127)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z2164 u105 105) u122 122),Z3610,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z155,Z1288,(R Z2485 u80 80),(R Z3937 u124 124)⟩,⟨(R u78 Z486 78),(R u101 (R u65 Z1692 65) 101),Z2824,(R (R Z4062 u91 91) u124 124)⟩,⟨(R u79 Z761 79),(R u101 Z1985 101),Z3326,(R u79 Z761 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z2284 37),Z3665,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1111 85),Z2356,Z3774⟩,⟨(R u78 Z287 78),(R u21 Z1452 21),Z2652,Z4006⟩,⟨(R (R Z534 u15 15) u43 43),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2908,Z4115⟩,⟨Z894,Z2031,Z3473,Z894⟩⟩,⟨⟨(R u65 Z63 65),Z1180,Z2382,Z3898⟩,⟨Z383,(R u96 Z1537 96),(R u37 (R u21 Z2720 21) 37),Z4025⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1896 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4149 u115 115)⟩,⟨Z945,(R Z2086 u43 43),Z3524,Z945⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1222 96),Z2444,Z3921⟩,⟨(R (R Z455 u89 89) u105 105),(R u96 Z1641 96),(R u114 Z2796 114),Z4046⟩,⟨(R u78 Z703 78),(R u101 Z1937 101),Z3304,(R Z4165 u124 124)⟩,⟨Z1031,(R u123 (R u107 Z2202 107) 123),Z3632,Z1031⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u114 Z2583 114),Z3982⟩,⟨(R u78 Z492 78),(R u36 Z1727 36),(R (R Z2858 u115 115) u127 127),Z4082⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1997 101),Z3412,(R (R u79 Z771 79) u80 80)⟩,⟨(R u85 Z1064 85),(R u37 Z2291 37),Z3689,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1131 21),(R u78 Z2362 78),Z3816⟩,⟨(R u79 Z331 79),(R u85 Z1475 85),Z2656,Z4010⟩,⟨(R u79 Z543 79),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u57 Z2925 57),Z4120⟩,⟨(R Z908 u50 50),Z2047,Z3491,(R Z908 u50 50)⟩⟩,⟨⟨(R u65 Z69 65),Z1195,(R Z2406 u15 15),(R Z3902 u91 91)⟩,⟨(R Z403 u80 80),(R u96 Z1541 96),Z2767,Z4030⟩,⟨(R Z613 u80 80),Z1905,(R (R Z3205 u122 122) u125 125),(R (R Z4153 u115 115) u127 127)⟩,⟨Z956,Z2135,Z3547,Z956⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1226 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3926⟩,⟨Z469,(R u96 (R Z1656 u80 80) 96),Z2806,(R Z4051 u91 91)⟩,⟨(R u78 Z707 78),Z1958,(R (R Z3311 u124 124) u127 127),(R u78 Z707 78)⟩,⟨(R Z1039 u92 92),(R u107 Z2250 107),Z3642,(R Z1039 u92 92)⟩⟩,⟨⟨Z172,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u114 (R Z2590 u113 113) 114),(R Z3986 u91 91)⟩,⟨(R u78 Z498 78),(R Z1760 u100 100),Z2869,(R Z4090 u115 115)⟩,⟨(R (R u79 Z775 79) u80 80),Z2011,Z3424,(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2325 u105 105) u125 125),Z3706,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1142 21),(R u78 Z2368 78),Z3822⟩,⟨(R u79 Z344 79),Z1507,(R u36 Z2666 36),Z4014⟩,⟨(R u107 (R u79 Z556 79) 107),(R u37 Z1885 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4134 u115 115)⟩,⟨(R u114 Z924 114),Z2057,Z3500,(R u114 Z924 114)⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1213 96),(R u107 Z2413 107),Z3909⟩,⟨(R u1 Z408 1),(R u78 Z1546 78),(R Z2776 u50 50),(R Z4034 u91 91)⟩,⟨Z618,(R u37 Z1910 37),(R Z3210 u122 122),(R Z4157 u124 124)⟩,⟨(R (R Z988 u91 91) u115 115),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3601,(R (R Z988 u91 91) u115 115)⟩⟩,⟨⟨Z149,(R u57 Z1242 57),Z2478,(R Z3933 u115 115)⟩,⟨Z479,(R u37 (R u1 Z1666 1) 37),Z2814,(R (R Z4058 u91 91) u115 115)⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1969 37),Z3321,(R (R u78 Z719 78) u80 80)⟩,⟨(R u21 Z1045 21),(R (R Z2275 u100 100) u124 124),Z3649,(R u21 Z1045 21)⟩⟩,⟨⟨Z179,Z1355,Z2607,Z3992⟩,⟨(R u78 Z502 78),(R u36 Z1775 36),(R (R Z2884 u64 64) u184 184),Z4095⟩,⟨Z830,Z2020,Z3430,Z830⟩,⟨(R u21 Z1080 21),Z2335,Z3753,(R u21 Z1080 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
