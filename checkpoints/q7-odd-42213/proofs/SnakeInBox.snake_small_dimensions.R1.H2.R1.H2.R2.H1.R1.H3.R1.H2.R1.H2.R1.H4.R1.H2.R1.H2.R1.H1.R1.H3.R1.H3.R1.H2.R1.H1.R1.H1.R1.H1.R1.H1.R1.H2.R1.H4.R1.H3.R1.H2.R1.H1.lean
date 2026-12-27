import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2596368 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123159530176596) (lf 57349) (lf 57349)) (lf 62125695639569) (lf 5704933395) (lf 2040053)) (node (lf 13892968591) (lf 8254890043) (lf 68725987057755) (lf 141304358887647)) (node (lf 999903581619568782) (lf 35738289045536) (lf 9445746397716005126304) (lf 3178785)) (node (lf 828759099802173604) (lf 7315529805) (lf 69826438291503) (lf 3195235))) (node (node (node (lf 13221568645) (lf 131956831289446) (lf 13221568645) (lf 13221568645)) (lf 132504104607913) (lf 121510599237843) (lf 141303956054201)) (node (lf 5570207763) (lf 68723839311925) (lf 139103322218709) (lf 141304358904001)) (node (lf 15101075617) (lf 14295867589) (lf 57731273252903) (lf 3195179)) (node (lf 4094009381) (lf 8707854109071898083468) (lf 1080995317645164718) (lf 3252619))) (node (node (lf 10134610055) (lf 29140413874196) (lf 122610110881991) (lf 16980598971)) (node (lf 12147925125) (lf 12953559213) (lf 69825364418639) (lf 9482770504547611443392)) (node (lf 1368103) (lf 13893165191) (lf 9076870067985174806694) (lf 3350935)) (node (lf 4228259887) (lf 16040714439) (lf 141303419347121) (lf 1474612))) (node (node (lf 11342520453) (lf 3422871575) (lf 16711950553) (lf 9445872513900345131228)) (node (lf 1532059) (lf 11732696719620923932718) (lf 140202699579599) (lf 3178765)) (node (lf 22542605918217) (lf 118761216065732) (lf 16175177901) (lf 3260747)) (node (lf 16040583343) (lf 14027448465) (lf 2056437) (lf 136350717116456)))) (node (node (node (node (lf 1204357) (lf 138552693194836) (lf 1204357) (lf 1204357)) (lf 97318524493969) (lf 14698586323) (lf 16980549845)) (node (lf 2951623176328392572936) (lf 12819341499) (lf 68725987057741) (lf 9445881521099733975230)) (node (lf 53330676293649) (lf 106115557171377) (lf 23757373539) (lf 3293473)) (node (lf 828759099802157192) (lf 7315628109) (lf 13503584176538181550126) (lf 3178857))) (node (node (node (lf 13221666949) (lf 136355548954736) (lf 13221666949) (lf 13221666949)) (lf 434227) (lf 8117540287063797563540) (lf 1121531563521802424)) (node (lf 10134659219) (lf 11658900736126696767532) (lf 16980386013) (lf 141304224751809)) (node (lf 1315075283132653572) (lf 1613957) (lf 495453140528414790) (lf 3326251)) (node (lf 7315365933) (lf 7449747535) (lf 62129856946257) (lf 3309947))) (node (node (lf 13355901063) (lf 99517816152213) (lf 9076798002144061571222) (lf 1144052860663316666)) (node (lf 954862087049461892) (lf 139100905971885) (lf 123710025195735) (lf 3195139)) (node (lf 6912548903) (lf 127008023109831) (lf 66528037642281) (lf 3260741)) (node (lf 7449468967) (lf 8781650092566125265038) (lf 1085498367919390896) (lf 1835104))) (node (node (lf 112709673787525) (lf 3355754518) (lf 8255152219) (lf 9335178535360133824700)) (node (lf 12684845197) (lf 140200686117039) (lf 9371954918371161194702) (lf 3178773)) (node (lf 216195324652584968) (lf 118761216065672) (lf 16980484301) (lf 3342673)) (node (lf 35737416622121) (lf 16174948557) (lf 2056439) (lf 126455917625396)))) (node (node (node (node (lf 1409359877) (lf 131955757547606) (lf 1409359877) (lf 1409359877)) (lf 132503030849681) (lf 14698569875) (lf 16443416757)) (node (lf 7674566190327676371080) (lf 12550824091) (lf 12839492372788973043788) (lf 141304359002361)) (node (lf 1319057) (lf 9445602264933595545776) (lf 134156258132132) (lf 3227941)) (node (lf 163831125229612) (lf 15906513101) (lf 140203907735759) (lf 3244397))) (node (node (node (lf 1543577607) (lf 139654620758136) (lf 1543577607) (lf 1543577607)) (lf 12550840499) (lf 9003002018649834291348) (lf 8523849851)) (node (lf 1220629) (lf 12953559227) (lf 16980353229) (lf 141303956250849)) (node (lf 11611218085) (lf 1630279) (lf 495452590436827174) (lf 3244349)) (node (lf 12684992677) (lf 7449862223) (lf 508967238281003056) (lf 105562780467216))) (node (node (lf 22541129293829) (lf 6936804533563976614036) (lf 14564384981) (lf 68726792364093)) (node (lf 1252047976952643590) (lf 1564735) (lf 140202833862871) (lf 3293443)) (node (lf 10847144907794660253702) (lf 14027382981) (lf 1941613) (lf 3211591)) (node (lf 11879702695) (lf 62128917192781) (lf 1007715) (lf 2064508))) (node (node (lf 918828891648401540) (lf 136901614280873) (lf 14967087323) (lf 69827243532351)) (node (lf 990895282853200012) (lf 1144019871287689390) (lf 53332689952801) (lf 3211543)) (node (lf 468400752277356552) (lf 745551) (lf 1135039063399170220) (lf 3293533)) (node (lf 62126769446959) (lf 16175079633) (lf 2056419) (lf 116561118134336)))) (node (node (node (node (lf 4630683653) (lf 131956428636256) (lf 4630683653) (lf 4630683653)) (lf 106114751766673) (lf 50583239802948) (lf 17114783975)) (node (lf 7674638256168252833928) (lf 35738222026805) (lf 139103053766869) (lf 141304358969585)) (node (lf 15100813457) (lf 9445602263833815416992) (lf 134156257886372) (lf 3211559)) (node (lf 1417261) (lf 13758931085) (lf 140203773452463) (lf 3244399))) (node (node (lf 4765048839) (lf 1482805) (lf 51682885648406) (lf 8523833403)) (node (lf 1243039678052057092) (lf 16980091067) (lf 53332690001999) (lf 9482770506747171700960)) (node (lf 99517413499013) (lf 1468220762757849094) (lf 1108016365720846502) (lf 3244351)) (node (lf 15906218125) (lf 14966989007) (lf 141303419363565) (lf 131951059927056))) (node (node (lf 9731907719) (lf 9002857884217955877012) (lf 16711885015) (lf 68726725247036)) (node (lf 155035032051730) (lf 8523358271) (lf 17114603743) (lf 3178761)) (node (lf 127005338427527) (lf 14027382921) (lf 1639371844329504812) (lf 3342663)) (node (lf 12819226791) (lf 12396644407632502292496) (lf 811059) (lf 117659019165736))) (node (node (lf 11745239183) (lf 136351858458792) (lf 14698569883) (lf 69827176415294)) (node (lf 10805764239) (lf 35738356162593) (lf 53332488618016) (lf 3162395)) (node (lf 101716168335497) (lf 14631420108) (lf 62129856897071) (lf 3293535)) (node (lf 62125695672361) (lf 8855446076609906966672) (lf 1859763) (lf 131954281152576))))) (node (node (node (node (node (lf 155653) (lf 126458065109076) (lf 155653) (lf 155653)) (lf 62126769446929) (lf 6107619411) (lf 16712114389)) (node (lf 927837190414786694) (lf 4228341787) (lf 68725718605909) (lf 141304358887615)) (node (lf 999903581619536014) (lf 35738154827808) (lf 9445746397715736690848) (lf 3211553)) (node (lf 792726454291169416) (lf 6241755205) (lf 13503584177088541540430) (lf 3228003))) (node (node (node (lf 11074117765) (lf 136354877866086) (lf 11074117765) (lf 11074117765)) (lf 132503030800529) (lf 117112149942421) (lf 1153058410315284696)) (node (lf 1812127763) (lf 68723839311917) (lf 15101305045) (lf 141304358772929)) (node (lf 1351717) (lf 1679557) (lf 61029808365639) (lf 3244331)) (node (lf 3020201997) (lf 1695823) (lf 1144046262788145326) (lf 3187075))) (node (node (lf 11208351879) (lf 32988905898004) (lf 119311441649815) (lf 17114816731)) (node (lf 14295408773) (lf 139101174472877) (lf 12913153249393756520526) (lf 9482761497348356702400)) (node (lf 3154452519) (lf 15503909063) (lf 66528037642343) (lf 3178821)) (node (lf 7449485359) (lf 13893165199) (lf 132507057660081) (lf 1572928))) (node (node (lf 11342585993) (lf 4228177943) (lf 1117015867454570708) (lf 9445872513900345131196)) (node (lf 1794203) (lf 12953575611) (lf 14967038159) (lf 3244301)) (node (lf 57727649128487) (lf 972891882010476680) (lf 139104396091597) (lf 3293515)) (node (lf 16040452239) (lf 132506252353743) (lf 2007267) (lf 139649252048936)))) (node (node (node (node (lf 1204359) (lf 139652204838996) (lf 1204359) (lf 1204359)) (lf 132503030849705) (lf 14295916691) (lf 16980549813)) (node (lf 2951695233922430500872) (lf 12685107355) (lf 68725718556749) (lf 9445881521099197104318)) (node (lf 158333969637392) (lf 141300197695665) (lf 1892579) (lf 3326241)) (node (lf 385069) (lf 6241755149) (lf 140203907735783) (lf 3211625))) (node (node (node (lf 13221798021) (lf 138554572243056) (lf 13221798021) (lf 13221798021)) (lf 3959857203) (lf 9003002018649834406036) (lf 1153058410315055288)) (node (lf 12013756563) (lf 11658900734477227950124) (lf 139103053717709) (lf 141304224686305)) (node (lf 1315079681447600132) (lf 14295867589) (lf 495453140528414758) (lf 3178801)) (node (lf 11879686309) (lf 6375989319) (lf 62129856716849) (lf 3342715))) (node (node (lf 13356032135) (lf 103916265447589) (lf 9076770979996205891734) (lf 2072701)) (node (lf 1237015) (lf 16980091061) (lf 140202833862875) (lf 3227907)) (node (lf 56627600613383) (lf 127007486173319) (lf 13282196226605860044840) (lf 3293509)) (node (lf 4228243471) (lf 1712209) (lf 9445818464107209818288) (lf 1884262))) (node (node (lf 11611021453) (lf 4161060886) (lf 6376087635) (lf 9445872510601273245884)) (node (lf 846764701211852940) (lf 17114341567) (lf 1843297) (lf 3277077)) (node (lf 468400752277372964) (lf 118761216049288) (lf 16980484269) (lf 3178845)) (node (lf 26941189333009) (lf 14027432081) (lf 2023651) (lf 131953475846196)))) (node (node (node (node (lf 2483101701) (lf 138552827412566) (lf 2483101701) (lf 2483101701)) (lf 106114751766697) (lf 981902380739747986) (lf 17114800375)) (node (lf 7674638247921714299016) (lf 16845856923) (lf 123709890978005) (lf 141304359002353)) (node (lf 1581217) (lf 9445602264933595545760) (lf 129757540286628) (lf 3260709)) (node (lf 1433773) (lf 14027432077) (lf 140203907735727) (lf 3309933))) (node (node (node (lf 4764803079) (lf 139654889193596) (lf 4764803079) (lf 4764803079)) (lf 12148170899) (lf 1761367) (lf 8389615707)) (node (lf 46732801122323) (lf 139101174472891) (lf 1826911) (lf 141303956250817)) (node (lf 99517145063557) (lf 56630687948871) (lf 127008828350631) (lf 3277117)) (node (lf 11611185293) (lf 6375989263) (lf 4169459615997977296944) (lf 116557896908816))) (node (node (lf 1188959098322862084) (lf 9002857885867424759972) (lf 136903762043093) (lf 68727664902236)) (node (lf 14429642899) (lf 4362592315) (lf 15101321431) (lf 3318163)) (node (lf 96218610196615) (lf 14564253893) (lf 68727060930637) (lf 3227975)) (node (lf 12819243183) (lf 53331750395921) (lf 1007699) (lf 2080894))) (node (node (lf 1216014783430647814) (lf 136902151184553) (lf 14832853203) (lf 69826438225983)) (node (lf 990895282450497676) (lf 1581121) (lf 53332622934096) (lf 3277079)) (node (lf 97318121824421) (lf 181425459019852) (lf 1957999) (lf 3342685)) (node (lf 62125695688721) (lf 15101206673) (lf 2056403) (lf 117660629778496)))) (node (node (node (node (lf 4630814725) (lf 136354475212896) (lf 4630814725) (lf 4630814725)) (lf 132504104607917) (lf 50583239802900) (lf 17114783959)) (node (lf 1204243) (lf 68723839311931) (lf 14832853205) (lf 141304358969569)) (node (lf 15101075617) (lf 1613893) (lf 1892455) (lf 3309863)) (node (lf 3288703013) (lf 15906611405) (lf 131407143362735) (lf 3285391))) (node (node (lf 10134560903) (lf 33538661720085) (lf 47834259308566) (lf 13946306041455445753914)) (node (lf 12147925139) (lf 106115557138605) (lf 69825498701911) (lf 9482770506747171700928)) (node (lf 12148121765) (lf 1468229558850871302) (lf 1071983720075411622) (lf 3277119)) (node (lf 8707709976289488437388) (lf 16040730831) (lf 132507192107217) (lf 136349106503696))) (node (node (lf 11342520455) (lf 9002857885867424645268) (lf 15101272277) (lf 141304224653533)) (node (lf 155037179535378) (lf 69823350956079) (lf 140202699612375) (lf 3211529)) (node (lf 95668787273862) (lf 14564335813) (lf 1639378441399271468) (lf 3162443)) (node (lf 11745419407) (lf 12396716465226540220432) (lf 679987) (lf 123156577386536))) (node (node (lf 13892722831) (lf 136352328261800) (lf 9224371956933029675162) (lf 69826371108926)) (node (lf 855771900466610318) (lf 35738221944865) (lf 9445746397716005191888) (lf 3277083)) (node (lf 101716705222821) (lf 1679437) (lf 69826572574799) (lf 3318163)) (node (lf 62126769446957) (lf 1728595) (lf 1728691) (lf 136352327729216))))) (node (node (node (node (node (lf 155655) (lf 131955623329876) (lf 155655) (lf 155655)) (lf 91882494649641645491191824) (lf 5839151123) (lf 16712114357)) (node (lf 1187857) (lf 8254906427) (lf 53332555767885) (lf 9445881521099734106334)) (node (lf 999903581216882830) (lf 106115691389105) (lf 9445746396616225063072) (lf 3244321)) (node (lf 828755251310133384) (lf 7315497029) (lf 13503521126143398363182) (lf 3309923))) (node (node (node (lf 13221601413) (lf 138553901154406) (lf 13221601413) (lf 13221601413)) (lf 8855301943827497320616) (lf 121510599237829) (lf 1153058410315284664)) (node (lf 3422740499) (lf 68723570810925) (lf 139103322218701) (lf 141304224751857)) (node (lf 29140078370853) (lf 1745093) (lf 56631493189671) (lf 3260715)) (node (lf 7315234853) (lf 5436465223) (lf 1144045712428351662) (lf 3195259))) (node (node (lf 13355835527) (lf 101716973740197) (lf 9076798002144061571270) (lf 17114816699)) (node (lf 14295670933) (lf 16980123837) (lf 12913288357932669026382) (lf 3162371)) (node (lf 56628003282983) (lf 14430036103) (lf 62129454243881) (lf 3195205)) (node (lf 4228243495) (lf 16040845519) (lf 1153054011731837136) (lf 1736788))) (node (node (lf 1207006484530044932) (lf 4161159206) (lf 1794139) (lf 9445872513900345000124)) (node (lf 12550627475) (lf 140200686117051) (lf 17114587351) (lf 3211535)) (node (lf 26940786647049) (lf 114362498449544) (lf 139104396091565) (lf 3342667)) (node (lf 8781505959783715618958) (lf 132505178595473) (lf 2007251) (lf 105565196386356)))) (node (node (node (node (lf 9798992004) (lf 123159664394326) (lf 9798992004) (lf 9798992004)) (lf 106114751783057) (lf 14698602707) (lf 2007253)) (node (lf 2951695242168969052172) (lf 12819325107) (lf 12839366271999406669900) (lf 9445881518900173848766)) (node (lf 158336117121040) (lf 141300197695649) (lf 15906414757) (lf 3178789)) (node (lf 483373) (lf 14027432133) (lf 132507192058063) (lf 3342697))) (node (node (node (lf 7231862348606289805445) (lf 139654083887216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483379) (lf 9002984002601856041108) (lf 1153058410180837560)) (node (lf 14161240211) (lf 11658900736126696718380) (lf 14832804045) (lf 141304224686273)) (node (lf 99517413531813) (lf 117111747289221) (lf 468430992672604198) (lf 3244337)) (node (lf 12685025453) (lf 7449731143) (lf 62129722499121) (lf 1179664))) (node (node (lf 7305658333200028598407) (lf 101716973625493) (lf 9076798002144061472918) (lf 68727732019293)) (node (lf 5838659603) (lf 16980091053) (lf 15101321435) (lf 3252619)) (node (lf 6912598055) (lf 127008023044231) (lf 1621357445551800360) (lf 3342661)) (node (lf 7449600047) (lf 62128917192783) (lf 1153054011731607728) (lf 1966192))) (node (node (lf 13758505101) (lf 106115288703145) (lf 8255168603) (lf 2089087)) (node (lf 990879889287708812) (lf 17114325179) (lf 53332690051153) (lf 3293461)) (node (lf 468396903785332744) (lf 647245) (lf 15906480301) (lf 3244381)) (node (lf 62125695688745) (lf 132506252353741) (lf 2023635) (lf 138550545711156)))) (node (node (node (node (lf 4630585349) (lf 139652339056726) (lf 4630585349) (lf 4630585349)) (lf 97318390276241) (lf 1744981) (lf 16712130791)) (node (lf 7674638256168252850316) (lf 9224227824150620029082) (lf 139103322218715) (lf 141304359002337)) (node (lf 1843361) (lf 9445602264933595480224) (lf 134155586797732) (lf 3309861)) (node (lf 1532079) (lf 14832738501) (lf 132507191861423) (lf 3342701))) (node (node (lf 2617434119) (lf 12550824083) (lf 52232641372183) (lf 8389615675)) (node (lf 46732801122309) (lf 12685107381) (lf 53332690034775) (lf 141303956119745)) (node (lf 12148088997) (lf 56630151012359) (lf 131407143297191) (lf 3326269)) (node (lf 15906218149) (lf 7449731087) (lf 508967238012370992) (lf 117657408552976))) (node (node (lf 1188972292462395396) (lf 9002857885867424759956) (lf 15101272279) (lf 68727664902204)) (node (lf 14429642887) (lf 69823350956091) (lf 140202833862863) (lf 3326211)) (node (lf 127005338443943) (lf 13356277897) (lf 68727060930605) (lf 3260743)) (node (lf 11879702671) (lf 62128917192721) (lf 1007667) (lf 98967321215016))) (node (node (lf 9731956871) (lf 105565532881064) (lf 14832853147) (lf 69827176546398)) (node (lf 990895282853150860) (lf 35738356260913) (lf 53332622934048) (lf 3293463)) (node (lf 101716168335525) (lf 1695949) (lf 69826572574823) (lf 3211615)) (node (lf 35737416605737) (lf 16174948497) (lf 2056371) (lf 123158187999296)))) (node (node (node (node (lf 10000343173) (lf 138553498501216) (lf 10000343173) (lf 10000343173)) (lf 132503030833297) (lf 46734747664404) (lf 16577781975)) (node (lf 1543675923) (lf 68723570860085) (lf 16980353243) (lf 141304358969537)) (node (lf 12953329809) (lf 46734412128261) (lf 61029942616163) (lf 3326247)) (node (lf 4094042157) (lf 14832738445) (lf 140203773255855) (lf 3309935))) (node (node (lf 11208302727) (lf 32988906012708) (lf 51682885550102) (lf 17114833147)) (node (lf 14295408787) (lf 12953559221) (lf 69825498701903) (lf 9482770506747171569856)) (node (lf 12148056197) (lf 14430101703) (lf 1108012517094375590) (lf 3309887)) (node (lf 1433647) (lf 14027448463) (lf 141303419363537) (lf 139647641436176))) (node (node (lf 92918464454789) (lf 4228276263) (lf 136904298930389) (lf 141304224522429)) (node (lf 155037179789339) (lf 8523341883) (lf 14967070935) (lf 3227913)) (node (lf 1384489) (lf 14564237449) (lf 16980517101) (lf 3195211)) (node (lf 16040452263) (lf 15101206735) (lf 67076786634802) (lf 126455112319016))) (node (node (lf 11745222791) (lf 4228358203) (lf 1810525) (lf 572024230268092478)) (node (lf 999887088542466190) (lf 35738289143856) (lf 8302034753247350751392) (lf 3293467)) (node (lf 101716168319113) (lf 5436448837) (lf 69826572574767) (lf 3342687)) (node (lf 35737416572945) (lf 5839167571) (lf 9224480056518695862450) (lf 138551351017536))))) (node (node (node (node (node (lf 141838207991812) (lf 136353669906516) (lf 141838207991812) (lf 141838207991812)) (lf 106114751783081) (lf 14430150867) (lf 2072821)) (node (lf 26940249612297) (lf 4501284810151336230938) (lf 68725987057749) (lf 9445881521099734106302)) (node (lf 1318945) (lf 141300197744825) (lf 1859683) (lf 3277089)) (node (lf 828759099802173576) (lf 5167947789) (lf 13503584177088541343790) (lf 3342691))) (node (node (node (lf 11074183301) (lf 139653412798566) (lf 11074183301) (lf 11074183301)) (lf 1466419) (lf 9003002018649834406084) (lf 9445854497302812229816)) (node (lf 3025491222364862709779) (lf 11658630518499585720364) (lf 15101305037) (lf 141304224751841)) (node (lf 29139809902597) (lf 14295801989) (lf 61029808136231) (lf 3309867)) (node (lf 4094009357) (lf 6376005711) (lf 1974385) (lf 3219847))) (node (node (lf 11208417415) (lf 103915996995749) (lf 8191327264458147414166) (lf 16846119099)) (node (lf 117110136283269) (lf 12685058221) (lf 12913288357382577635406) (lf 3187075)) (node (lf 2751782919) (lf 15503777927) (lf 66527500754985) (lf 3227973)) (node (lf 3154436111) (lf 16040714383) (lf 1153054011731837104) (lf 1753174))) (node (node (lf 9731940485) (lf 4161159190) (lf 6376104027) (lf 9445872513899808129212)) (node (lf 14698373275) (lf 12953575599) (lf 17114587343) (lf 3244303)) (node (lf 57727649128485) (lf 118760544960648) (lf 132507057627309) (lf 3293521)) (node (lf 1450033) (lf 15101206733) (lf 2007219) (lf 123157382692916)))) (node (node (node (node (lf 1089541) (lf 126458199326806) (lf 1089541) (lf 1089541)) (lf 132504104607919) (lf 14430134419) (lf 2007221)) (node (lf 6493974569610265067656) (lf 12819325083) (lf 12839492374438441861196) (lf 9408965512754617893054)) (node (lf 158336117375009) (lf 7121298999747529801888) (lf 134156258132164) (lf 3195173)) (node (lf 483375) (lf 14832771277) (lf 132507192058031) (lf 3178861))) (node (node (node (lf 1105927) (lf 138555109113976) (lf 1105927) (lf 1105927)) (lf 417811) (lf 9003002017000365523092) (lf 2056315)) (node (lf 7748434236364146507923) (lf 106115557187765) (lf 16980353237) (lf 141304224555201)) (node (lf 95119098552453) (lf 14295801989) (lf 495453140528185382) (lf 3178813)) (node (lf 15906250925) (lf 5302181903) (lf 508967238281003088) (lf 92368640737296))) (node (node (lf 1122313) (lf 103915996881045) (lf 9076798001593970114710) (lf 68727731888189)) (node (lf 5838659591) (lf 9298023808194401697964) (lf 123710025162959) (lf 3260675)) (node (lf 6912532487) (lf 1035945575865442438) (lf 1621361843598311464) (lf 3162439)) (node (lf 4058562945784431820814) (lf 53331750412305) (lf 1153054011597390000) (lf 2031736))) (node (node (lf 11610988677) (lf 136902151184565) (lf 4501428942933745877018) (lf 69827243663455)) (node (lf 990895282853200020) (lf 17114325167) (lf 53332690051105) (lf 3326229)) (node (lf 468400752277372936) (lf 745549) (lf 139104127393965) (lf 3277149)) (node (lf 35737416622097) (lf 132505178579089) (lf 2023603) (lf 139650057355316)))) (node (node (node (node (lf 2483200005) (lf 126458870415456) (lf 2483200005) (lf 2483200005)) (lf 132503030833321) (lf 51132995510293) (lf 16712130775)) (node (lf 7674638256168252850312) (lf 1548349) (lf 15101305051) (lf 141304359002305)) (node (lf 12953329809) (lf 9445602264933327044768) (lf 1099008066618687652) (lf 3326245)) (node (lf 12483674284) (lf 15906480325) (lf 140203773452495) (lf 3211631))) (node (node (lf 4764917767) (lf 102266662445202) (lf 51682885648454) (lf 8523833435)) (node (lf 1243022085866012676) (lf 139100906021045) (lf 69825498701915) (lf 141303419248833)) (node (lf 11342749829) (lf 56630687883271) (lf 1108016365720846534) (lf 3211583)) (node (lf 15906349229) (lf 14027448519) (lf 508966138500743216) (lf 123154966773776))) (node (node (lf 92918464454791) (lf 9002839869819446395028) (lf 136904298930391) (lf 68727664771132)) (node (lf 117657878806662) (lf 4362592303) (lf 15101321423) (lf 3350935)) (node (lf 127004935774343) (lf 14564335815) (lf 62129722466349) (lf 3293511)) (node (lf 16040468655) (lf 12396716473473078771788) (lf 811091) (lf 105564391079976))) (node (node (lf 113809185431687) (lf 136352328261812) (lf 14967070875) (lf 69827176546366)) (node (lf 14966595739) (lf 35738356260897) (lf 53332622835744) (lf 3326231)) (node (lf 101716705222823) (lf 1794255) (lf 62129856897103) (lf 3277151)) (node (lf 26941055115281) (lf 132506252353681) (lf 1859795) (lf 126456722931776)))) (node (node (node (node (lf 11074084997) (lf 139653010145376) (lf 11074084997) (lf 11074084997)) (lf 106114751733905) (lf 50583239688212) (lf 2039929)) (node (lf 3422724115) (lf 35738221977645) (lf 123709890928845) (lf 141304358904033)) (node (lf 15100813457) (lf 178125984538628) (lf 61029942616135) (lf 3162411)) (node (lf 7315267629) (lf 15906480269) (lf 1144046262788341966) (lf 3342703))) (node (node (lf 13355786375) (lf 32988906012692) (lf 119311441748119) (lf 16980599003)) (node (lf 117110136283283) (lf 139101174472885) (lf 69825364451415) (lf 9482770506746634698944)) (node (lf 810742502202318980) (lf 15503843527) (lf 1108016365720617126) (lf 3326271)) (node (lf 3288719399) (lf 14966972615) (lf 141303419347153) (lf 1376296))) (node (node (lf 9731907717) (lf 4228276247) (lf 16711885013) (lf 139104127525053)) (node (lf 1269907) (lf 8523341871) (lf 17114587355) (lf 3293449)) (node (lf 26940786663461) (lf 14564335753) (lf 16175177933) (lf 3244363)) (node (lf 12819226767) (lf 16174948559) (lf 2023669) (lf 131952670539816))) (node (node (lf 13892706439) (lf 4094124083) (lf 53332555817045) (lf 141304358985967)) (node (lf 999903581619568790) (lf 35738289143840) (lf 9445746397716005191840) (lf 3326235)) (node (lf 101716705222793) (lf 6241787981) (lf 69826438291535) (lf 3162467)) (node (lf 62126769446953) (lf 6107603027) (lf 16980582645) (lf 139650862661696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d619984b9086d 0x96a41bc4af0cd1 0xb1c128c2510bce 0x94209cc0c10272) (w 0x19e212dc0c10266 0xff421c48398c62 0x6c40d980ea9077 0x194c2e98418907b)) (q (w 0xb941748196907f 0x21062e9867885cb 0x199a1ccc39900e1 0x1112333c66b0bc2) (w 0x1462335c61b09c2 0x992289c5130bc6 0x4a40c882df0286 0x1b1c366870d0e46))) (q (q (w 0x146600386c50d96 0x210e2f785f90a71 0x1a12422c5750ced 0x99a423c5ed0be6) (w 0x176c21c48498baa 0x213605e800c9097 0x213e213842b0052 0x10a621885e50851)) (q (w 0x99a218c5f30855 0x18f433048518452 0x106a42ac60910a7 0x186c224485787fa) (w 0x111c2f6844c90b3 0x216e193842c888f 0x214e2ff869110a5 0x21763f5855d0fd9)))) (q (q (q (w 0x217e35486a70fe9 0xb8e17182e7032d 0xb9e3e7845f0f89 0x1f3c430c4610f91) (w 0x18f434b866490c7 0x1a7434887fc90cb 0x20cc35487fe90cf 0x164c0f2486790ce)) (q (w 0x18b42ef862a90d3 0x18b63d3875c8c57 0x2192435c63d0cc9 0x10da436c2bf0c16) (w 0x17fc311486f87fa 0x21ce301862290e3 0x188a43ac2ef032d 0x150c2da48778d22))) (q (q (w 0x21ee1a2804c90f3 0x20bc41886970ff5 0x1574287482f90ce 0x21f61a1853c90cf) (w 0x1efc3e182730f9d 0x2206269844890ff 0x10dc441c5d30ce9 0x1efc13687c2910b)) (q (w 0x22261908426910f 0x1132445c63d0cc5 0x113630d84e5068a 0x19e2446c345088d) (w 0x1a54435488f85b2 0x224e37880d09123 0x99244ac213032d 0x10a20e3c1cb038e))))) (q (q (q (q (w 0xfc428248978642 0x226e11482409133 0x227623e85510cd1 0x1bd244fc55d0ccd) (w 0x50413246d38da6 0x17fc30488068deb 0x1c9c3bd87629143 0x65a451c19106e6)) (q (w 0x8cc12a48a58b26 0xebc1da8884914f 0x22161a2800c876b 0x182c454c2bf0cc9) (w 0x64436b87289157 0xb2c30586648e53 0x22be3208196915b 0x22c625786090855))) (q (q (w 0x126c459c4ad06f1 0xd9c1c68368916b 0x1bde36b86f6916f 0x12c445cc5630ccd) (w 0x22f61fe841c9177 0x1f4a45fc3450895 0x18f445648c18c7a 0x17ec21748c3895e)) (q (w 0x184409a832504b2 0x184c3488624918b 0x232624387d0918f 0x622465c2710c49) (w 0x18dc33c48cd8442 0x23462ae85c6919f 0x642469c5db0839 0x55c0c347278e4e)))) (q (q (q (w 0x235e25488ac91ab 0x23662b282170b9d 0x12a431185e90cc9 0x2376420843891b7) (w 0x213a0c3c221030d 0x30c214484f916a 0xde400684ad0642 0x213e42784090816)) (q (w 0x10b244bc4ad112d 0x7fc18048df864a 0x238e2a8851091c3 0x143a472c6310cad) (w 0x23a61c688e78722 0xf2c475c55f0b91 0x23be16c826491db 0x8f2478c6010c51))) (q (q (w 0xe5c2b848f38452 0xefc23b84e891eb 0x145207dc10301f6 0x117c42744e9864a) (w 0x213e301804b067e 0x1e5a444c4ab1111 0x23de2c283730c5a 0x1a1247cc5d5111d)) (q (w 0x1e8436548fb8c7a 0x143a47ec0070e46 0x24062a888ff8636 0x143c28a81b50ae1) (w 0xadc16481969207 0x241600d816c856f 0x10da483c2f504c9 0x154428749098976)))))) (q (q (q (q (q (w 0x2436071847a9217 0x243e071849d08f5 0x1442488c5690a1d 0x8a413249138ad2) (w 0xae41668196922b 0x3f414782f0922f 0x1b5c36a428f8206 0x6bc2e088f48dab)) (q (w 0x4d428881890a2a 0x2ec00645c184e2 0x23d647f84188daf 0x1a7447fc9090fa5) (w 0x1d0c18f491987fa 0xdcc3ad891b8d8e 0x4e436b8250923b 0x56c0cb8271025a))) (q (q (w 0x1a3c3e081d905da 0x196431782970542 0x91413a491f8ca6 0x5d420886430bfa) (w 0xc8c314800d06f2 0x238c48583530056 0x1f4435f8487123e 0xcfc299804b09d6)) (q (w 0x1f0c30a85350c02 0x1f141a187c71232 0x229a471c331109e 0x1a4447f48a78176) (w 0xd0c3e383fd11c6 0x238e198884f0f8a 0xff4471869911fd 0x1f1419883430f8e)))) (q (q (q (w 0xd0c3e348e3909e 0x1f14198886f11ff 0x238e47184b3109e 0x2452485c6310ca5) (w 0x48c28a491985b2 0x18fc2fe491f847a 0xff419889089243 0x1f4c47f884f0f8a)) (q (w 0x1784272868491ff 0x249616882649247 0x248c31184410d1a 0x5042ed83fd0f8e) (w 0x5d41a985149247 0x185431286230a66 0x10dc3e3453391c6 0x76434684b30882))) (q (q (w 0x14cc025833102b6 0x213c3e288ff1246 0x238c30a86230a6a 0x180431145338c02) (w 0xedc2b38378909f 0x1712471c5cd0b8e 0x189247fc5cd035e 0x114c31149238c02)) (q (w 0x117c31149278c06 0x7fc15083029253 0x7440bb815a9257 0x24b6322819682ef) (w 0xc6418b82c105c5 0xf5427b492f8226 0x232e30288ca9263 0x1b2e36686cb000d))))) (q (q (q (q (w 0xc52366c6010a1d 0x74418a4933823a 0x38407f493583b2 0x24e61fe8908926f) (w 0x194a49dc7290f3d 0x1e3c2ac493d870a 0x24fe1b9875b0d8e 0x65a4a0c0b1083d)) (q (w 0x384078494382aa 0x23f647e8190928b 0x992391c7230321 0x174c32949478bb2) (w 0x1d7c1b949498836 0x252e15781968ebf 0x253616382b5032d 0x10644a7c5d30cad))) (q (q (w 0x22b42fa825892a3 0x190c26f890c92a7 0x15b62b6851092ab 0x1442055c0ab046d) (w 0xc6c20e42378ad6 0x25662ea867892af 0x1b1e36386c5000d 0x1b124adc0df01fd)) (q (w 0xc3a362c0071236 0xc6c20c491b852e 0x257e25984f492bb 0x1a3a4b0c48709e9) (w 0x2596321896389be 0x1a1a4b3c3fd0875 0x8a413449698c7a 0x25b622f862892d7)))) (q (q (q (w 0xc0a4b7c32f0a29 0x37c077497183fe 0x8fc2ea865692e7 0x1be63d186f892eb) (w 0x10a24bbc0cb04d1 0xc94213432f865e 0x25ee176868e92f3 0x106a4bec0e301dd)) (q (w 0xa442fe497f8162 0xa9432a42938526 0x18b43ba49818aaa 0x260e263862d86e6) (w 0x25ea167c28b059d 0x76c041497b8c8a 0x261e0fe8302930b 0x26261ea810909f1))) (q (q (w 0xf5427c498b890e 0x252e15d894a931b 0x213a430c8610c45 0x1f2430a898f88c2) (w 0x118431149918a66 0x265626984fc9327 0x1f224cbc01f06d5 0x14cc4c887d30d36)) (q (w 0x25b6301896c9323 0x26662e683910b8d 0x14a24cdc4610c51 0x8344a5499d8bae) (w 0x94a4cfc3170626 0x6bc33185f50356 0x268e04081009343 0x19d24d2c079012d))))))) (q (q (q (q (q (q (w 0x1ac431249a78aea 0x142c29e49a98c2a 0x133c22249ab8c2a 0x10342648444935b) (w 0xac41608196935f 0x26c626c86888563 0x18923a2c7a70e89 0xf042d149b38c2a)) (q (w 0x15fc2c088a2936b 0x26e62eb852c936f 0x14a24ddc1490a5d 0xf9c28249bd8ba2) (w 0x19d24e0c4a5137f 0x133c28149c38c62 0x129c28249c587c6 0x132424b84fe938f))) (q (q (w 0x272e2b986849393 0xc5a4e6c61511e1 0xaec4a582e303a2 0xc6410c82e2939f) (w 0x1e40f249d18626 0x252c4e782e3041a 0x10ea4e7c9d10576 0xfc42e649b99372)) (q (w 0x2756070829493a7 0x275e00e801f04a1 0x3ba4ecc5730a6d 0x157433149db81c2) (w 0x277e01f853c93bb 0x94a4f0c5f10d0d 0x14f24f1c5e30bf2 0x17e412b49e58c32)))) (q (q (q (w 0x1b5400349e78bc6 0x27a626884468dab 0x27ae41682010f79 0x1fe24f6c3f3012d) (w 0xda24f7c6610aba 0x15d42d849f1868e 0x7fc0fe87b893e7 0x27d601180f48f73)) (q (w 0x27de3d682010f99 0x1a1a4fcc07b0791 0xb8c18b49fb925a 0xacc0cb49fd8236) (w 0xcc44ec49ff8586 0x2806285853693b3 0x1ec63d882010ff1 0x18aa501c6310ced))) (q (q (w 0x164c4964a0588c2 0x2472503c68d0d12 0x86c18c4a098aa6 0x17c428b42bb8576) (w 0xbb43444a0b8cc2 0x1a32506c92d032e 0xe62345c68b0bd2 0x10c4c24025804a)) (q (w 0x1a3630b89268733 0x2812055c2910155 0x35422642918d62 0x235602d88d4889b) (w 0x13a2489c6071225 0x181c11b44e98c1a 0x249e306896e846f 0x26824b7c6071415))))) (q (q (q (q (w 0x45c4e849858592 0xed626083b49343 0x17024e7c117139d 0x1b4400345c18c0a) (w 0x1b2636480068da3 0x642003c6cf000d 0x1c840c846cf8e3e 0x64639281908e3f)) (q (w 0xdca390c75b06e5 0x1d841b947258eba 0x1d763b183728eb7 0x14221b9c76506e5) (w 0x1e1c28447618f06 0x1d963c085088ec7 0x14223c0c7850a11 0x1eac31d45098efe))) (q (q (w 0x1e0e3d2863a8eff 0x1d3a31dc7a90c75 0x1e8c367474f8f46 0x1c863d187208d9f) (w 0x1c3a284c7a30a11 0x1e9c364470f8f4e 0x1c7e3d3871e8d93 0x1d92392c7a70e49)) (q (w 0x1e9c3c147658f4e 0x1b763d086dc8f07 0x1d1a388c7a10e21 0x1e843a947478f42) (w 0x1d863d087608ea7 0x1d22389c79b0e25 0x1e6c3aa47498f36 0x1e3cd80068eab)))) (q (q (q (w 0x1d6a0c8c79b0321 0x1dec36f475b8f36 0x1bb63bd86ec8dbf 0x1c2237ec77b0df9) (w 0x1dec3a547098ef6 0x1d5e3bd87568e97 0x1dc23b3c77b0ecd 0x1dec3bc47718ef6)) (q (w 0x1b463bd86d08ef3 0x1cfa3aec77b0eb9 0x1d0438b473f8e82 0x1bfe3a086fe8e2f) (w 0x1bba38ec7410e39 0x1d0439a46ef8e82 0x1c2e3a0870a8e6b 0x8fa3a0c60b1309))) (q (q (w 0x8cc12b477b8452 0x162c2e34785826a 0x1e6e10183008f0f 0x24b23d0c3e309f5) (w 0x1a1c29c856102aa 0x142c30c858b0f0e 0x1e8e469823e8f0f 0x199c33281af115d)) (q (w 0x5140a588fc8f4b 0x52e31e8688828b 0x1e9e10c820d032d 0x233a3d4c1490a55) (w 0xf441b947ab896e 0x28c06d48af879a 0x13e444e85b68147 0x233e11889d4913b)))))) (q (q (q (q (q (w 0x18fc26e840d121d 0x103c06980ae91a7 0x2ec06f8233015f 0x1d743c9855a921f) (w 0x27461c2841e930b 0x1062505c22f04cd 0x12dc27a4a0f88fe 0x13940a54a1188fe)) (q (w 0x52a50ac61b1427 0x13c0b84a178c36 0xaac0c887329433 0x13941758a168557) (w 0x52429647338d2e 0x28761a083629437 0x19aa50fc39b0cc9 0x13741bc4a21867a))) (q (q (w 0x992512c4e31447 0x51c1344a278baa 0x19c02f80989453 0x28b634b814a9457) (w 0x16ba517c47d0835 0xbac18a4a318aa2 0x28d62ba85289467 0x17c1bc83e10131)) (q (w 0x1ac0474a3780ce 0xf4427c4a3980ea 0x28f62ba85ae9477 0xa9a446c0d51119) (w 0x1cea51fc6cf0e5e 0x9f4520c2e10322 0x22fe06a88be9487 0x195a522c22d0bb9)))) (q (q (q (w 0x186c3474a478c6a 0x34c06a800c9493 0x7040e186769497 0x7040e1867a949b) (w 0x294634b888a949f 0x7040df8a271499 0x294e3508a32944f 0x1cae10286cf0e55)) (q (w 0x295620384510891 0x285a52bc69311f5 0x17642964a598d26 0x7040df826a94b7) (w 0x297e0e0826494bb 0x291a530c19d0cb1 0x44c5294a638536 0x299627287fe94a7))) (q (q (w 0x2092533c0370a59 0xd45334a698b16 0x29ae272883294cf 0x1732536c28505c1) (w 0x18e433c4a6f8b16 0x1fe2539c2d514e3 0x20b253ac6930d2e 0x29d653a87ff0d5a)) (q (w 0x20ac3fe86a11065 0x182c4a94a7594ea 0x29de2c5868a92a7 0x162c53cc3430a6d) (w 0x186c3498a1294f7 0x13dc1d486749427 0x5c0b64a7d897a 0x29860cf8a6094ff))))) (q (q (q (q (w 0x1a24347858b0d85 0xcc425984469503 0x19e2542c0cb1507 0x18e433b4a87897a) (w 0x2a2e2c888fa9513 0x182c16485651115 0x2a36349886a8593 0xe0441f4a8f8c16)) (q (w 0x86c18a4a9186fa 0x1a841758113140e 0x2a563cf85849527 0x1c9a54bc58b0a71) (w 0x1a3a54cc1e903ea 0xffc20c4a9b8be2 0x12c424e8378953b 0x2a863208668953f))) (q (q (w 0x281a47cc8f904cd 0x27ea551c6a105ca 0x1a8410d820f05ca 0x26407c809293f7) (w 0x32c19884468127 0xf7c1f4837881f3 0x2a9e3208662954b 0x285c47d81e11419)) (q (w 0x17c429c42c98592 0x2aa634c858b0d0a 0x14cc34285f10a6d 0x2aa634c8aa90b16) (w 0x1d72555c2ef140d 0x1d7a556c4bd096e 0x283a557c4bd096e 0x114c2154a0f87fe)))) (q (q (q (w 0x15cc33d4ab1880e 0x1a9416588ba9567 0x2ade348888a956b 0x252a55cc5890b61) (w 0x26844e7899f03c2 0xf4c27c494b822e 0x86c1078196933f 0x32c198844e9343)) (q (w 0x113c2fb853c939f 0x2af619e83789577 0xc0a55fc0bf0019 0x138c2224ac18546) (w 0xf841b44ac3867a 0x23e616c88f8958b 0x14f429b81dd02b5 0xda445b83f8958f))) (q (q (w 0xda401083609593 0x2fe05f842c9597 0x1682566c2970cb1 0x287c55b4acf83c2) (w 0x2ade23e88ac943f 0x3d2568c40f0019 0xbbc3434ad380da 0x1a643114ad58b26)) (q (w 0xeec2d14ad78c26 0x2b6e01c833895b3 0x156418f874b0f25 0x106c0d4801915bb) (w 0xb5c0a6826495bf 0x2b8e0a7826895c3 0x29ea572c5510cb1 0x15cc2954a7b8c36)))))))) (q (q (q (q (q (q (q (w 0x195c31785d10d1e 0x14dc4c8853895cf 0x19524c8c6130cda 0x15743344ae98542) (w 0x2bb61ee850295d7 0x77c0414aef89ae 0x270a041c0ff01fa 0xefc1a741df8aea)) (q (w 0x2bc63558660877f 0x27ea579c4130bf9 0x144a4fdc6190b16 0xf44ef4af58aa2) (w 0x2bde2af85ce93bf 0x25a257cc56b0cc5 0x1aa43134afb8d2e 0xf542db46278bfe))) (q (q (w 0x2bfe2ba867a95fb 0x182c15f855d14a1 0x2c0e4f385149603 0x262582c3cb06c9) (w 0x17ac28a4b0780d6 0x10242174b098bbe 0x158409d85109617 0x2c3e286842e961b)) (q (w 0x9542fa85fb0cd2 0x14dc29985389623 0x2c4e28585108a67 0x1b3258ac6990c49) (w 0xc6c2a88b178a16 0x10a258cc9510cb2 0x1a943124b1b864a 0xb142578864963b)))) (q (q (q (w 0x2c860f385b0963f 0x14ca1e9c3d30ab1 0x109a591c6150a16 0x11643144b25880e) (w 0x1a2c0eb82b0964f 0x24bc08982eb0626 0x2cae309814a9653 0x25e258ec5ff1639)) (q (w 0x116c58d4b2d88b6 0x2cbe1f885ce9637 0xc0a598c0c10dad 0x140a599c2a314c2) (w 0x2cde22a8b3587e2 0x11ae233846b0835 0x1adc09084d3166d 0x2cee28585fc9673))) (q (q (w 0xa42154b3d8c02 0x2cfe3018029884e 0x1a2a5a0c2290bb9 0x78c0814b438b26) (w 0x115427d4b458d16 0x30c1974b4787e2 0x2d26192842e865f 0x2d221fbc3f70a01)) (q (w 0xcfc29b4b498c12 0x2d3630c85971697 0x1a125a7c13504a1 0x29125a8c6190b16) (w 0x187453c4b538502 0x181c3304a798a16 0x2d5e31e8b558aba 0x2d662c884d50d15))))) (q (q (q (q (w 0x112a3c2c60f0f09 0x183446f4b5b8c3a 0x2d760da813e91bf 0x9425afc2c50ccd) (w 0x1a2a5b0c13504da 0x2d962c88b6389ce 0x198a41bc609106d 0x15ac303863d0586)) (q (w 0x2da6388812896cf 0x13a25b5c63d11ad 0xc942894b6d8a16 0x9642fc851496df) (w 0x2d262578b4896e3 0xbf25b9c62f0bb9 0x1a9c46b4b7585b2 0x185c229844891af))) (q (q (w 0x220622b888096ef 0x188a595c6911655 0xe542164b798c2a 0x7f41804b7b8856) (w 0x2c563008b1496fb 0x223a5bfc60115ad 0x4842804b818c62 0x111402484489707)) (q (w 0x12630b840708a6 0xde25c2c05b06cd 0x112c22383b9081a 0x185c22c8369116e) (w 0x113a5c3c03d008e 0x1ac43114b8981aa 0x14425c5c61708ae 0x18544274b8d8aba)))) (q (q (q (w 0x2e4608a84fe971f 0x14425c9c5f11321 0x17a446b4b958496 0x2b3c34448d78c46) (w 0xb644224acf8d0a 0x2e025ccc631172f 0x18244444b9b8976 0xdaa444c40708a2)) (q (w 0x138c4464b9d87be 0x142c0ab89e4973f 0x115444649e5868e 0xf9c27e4ba189a6) (w 0x2e962ba8a029747 0x2c45b0c2bd16c1 0x2ea61f88500974f 0x2eae09082bd01dd))) (q (q (w 0x22f25d6c2210b9d 0x75c2e24baf8162 0x2ece205842a9763 0x172a553c55d154d) (w 0x6e42b845cb83a6 0x2ede20588de976b 0x13f25dcc50b0a29 0x1abc4544bbb89ae)) (q (w 0x277630389dc9153 0x14fa58fc609163d 0x13f25dec61d0686 0x99a5dfc4a7022a) (w 0x15c25e0c22905b2 0x125c23d4bc3836e 0x2f1e3538870978b 0x16d259ec6151679)))))) (q (q (q (q (q (w 0xa8411e4bc983fe 0x26ac5c38ac69797 0x142c5c3c3430c2e 0x2f3e0368098979b) (w 0x9bc31243ef87de 0xb2c44f4bd18c0a 0x18f416589dc97a7 0x2f5e1ef85cc97ab)) (q (w 0x2f662e783bb0b8d 0x143a164c6930591 0x2f761928bdb8a16 0x10625efc5950b8d) (w 0xc945924be1890e 0x2f8e2068448964b 0x143a3cdc1090f35 0x17942fb851516ba))) (q (q (w 0x19a42a885b697cb 0x2fa6084830297cf 0x19825f5c6ab113d 0x181c31e855d0d26) (w 0x1284304842697db 0x2fc6300899a97df 0x2a2a5f9c47d0cd1 0x6cc09f4a8b89aa)) (q (w 0x29ee2858a7a97eb 0x233a5fbc84b04d1 0x65c496894d05da 0x87610e8211119f) (w 0x111c224834d15a1 0x27447e4ad18c3a 0x994570826905a6 0x4d4118825297f3)))) (q (q (q (w 0x2256103889497f7 0x245c2c7820b0b8d 0x186429b4bfd8cce 0xe24233837297ff) (w 0x162c30c853e9803 0xb7416f88a29807 0x21ce22e8872980b 0x27e2603c02b027d)) (q (w 0x245c55049f987c2 0x2d436a4aa1832e 0x121c4a84c098166 0x30361f383789817) (w 0x212c1334c0f87ba 0x6dc14481969097 0x3002608c6650cc2 0x8fc32a80170daa))) (q (q (w 0x2c92600c23d0cae 0x105c3bd4b258c1a 0x17c416286629827 0x275444a4c158bc6) (w 0x17e42f88113062a 0x33c5148128982f 0x1c9c39186d10e22 0x306e0d286589833)) (q (w 0x16860f183c70b41 0x30761528c1b0479 0x33c13480390875 0x30861d2833a983f) (w 0x237616c84bb11b9 0x215a611c4bb1075 0x11f44724c258162 0x30a63a98798984f))))) (q (q (q (q (w 0x235a441c8830871 0x8da46bc60b08c2 0x114446f4c2b8276 0x18644b44c2d880e) (w 0xa5c3344c2f8b16 0x16dc181847d0aa2 0x80c1ea810909f2 0x30ce0ee853c9863)) (q (w 0x113a61ac605164d 0x30e63478c378be6 0x30ee31884bb134d 0x30f631884bb0ce9) (w 0x223a61fc69d17a1 0x121c42b4c418976 0x31162ac86549887 0x2fea623c6190d11))) (q (q (w 0x3126136860f055e 0x312e192860d085d 0x2f5a626c29714a5 0xd1c29e4bd78b22) (w 0x1a743114c4f82ae 0x3146301845f0c26 0x2572629c58b1321 0x1d4419d495d88fa)) (q (w 0x11f43038aea98ab 0x42c27b4aeb8832 0x28ee2428a3a98af 0x199262cc69313b9) (w 0x317614b8c5b895e 0x316a62fc5f3085d 0x182462e4c5b8c7a 0x318610489a498bb)))) (q (q (q (w 0x12421dcc3b90a09 0x174c4844c6386fe 0x198253eca7d074a 0xb144ee4c658962) (w 0x22ee16288ba98cf 0x17f2634c5510b89 0xa4c05580e30c92 0x19261cf8bb48527)) (q (w 0x2dda558c6031561 0x1a5c5b34b77880e 0x2ed63498c2e96cf 0x30fa592c4511649) (w 0x1ab445d4c2f8c26 0x2aa630c8aa89177 0x2cb2299c6150a65 0x185c4404b2d8c1a))) (q (q (w 0x2a9e3038aa69103 0x2f52454c60b1151 0x183c5fd4bd58d26 0x287e31e8a1e97f7) (w 0x2a0261fc1fb1581 0x17ac29f4a818c32 0x184c58a453b8a76 0x287e3488a1e8a7f)) (q (w 0xb22548c48b1521 0x16c00642c98c36 0x11fc2428372962b 0x31b62548bd298d7) (w 0x199c4a985f3161d 0x31416584af0cca 0x2c3e3b185dc92a7 0xfda637c69511f5))))))) (q (q (q (q (q (q (w 0x127445643f78d3e 0x1d9c3c94c718c7e 0x31ce1cb86668f27 0x31d613e827f04c9) (w 0x7044a3c9470a55 0x1a5c6234c778386 0x4842824c478c7a 0x1c943ba84c498f3)) (q (w 0x31e0638abe98f7 0x31c21783530855 0x186c206844e957f 0xdcc241841898fb) (w 0x320636a86c518ff 0x320e066822f04d1 0x24f6245893d0831 0x2da642c1c90b11))) (q (q (w 0x4aa643c6c70dd2 0x1c340954c898336 0x32362cc853a9917 0x13fa647c5990d1d) (w 0x33c64343b98772 0x13442274c91819a 0x129c2804c938c36 0x13542804c9587da)) (q (w 0xbac4d84c9787ba 0x16d40cf89849363 0xa8c32b4c998b5e 0x268e17789a29937) (w 0x99c132803501a1 0x134c0698ad0993b 0xd0c4d740098012 0x12fc33a49af8c3a)))) (q (q (q (w 0x212433b4c9f8c6e 0x32863ac833a9093 0x328e25f84c11145 0x32962f185f7085d) (w 0x329e27b837f09e9 0x21c630b86a510e1 0x1f1a654c2a111c9 0x542655c7cf08a6)) (q (w 0x1dba656c6d10e36 0x318e6318caf8eb6 0x1f12658cb6d101d 0x25e2659c61f1956) (w 0x6ac2e449798bda 0x1b1c36c4cb5836a 0x4a43688714996f 0x32ee260867a9973))) (q (q (w 0x32f62b183e90b89 0xbfc18182d31531 0x3306119800c997f 0xde24ebc25313ae) (w 0xde2661c471078a 0x2bec0a5859708e2 0x21b41cd86970c32 0x331615f860b14a2)) (q (w 0x1a5c57d8cc30295 0x182c528886d0736 0x24cc4fb4cc3857e 0x9542d8888703ce) (w 0x11f417988570162 0x17642954cc78f9a 0x332e0a48cc984d2 0x154415f860b198d))))) (q (q (q (q (w 0x331e3e685430bde 0x33363e685511641 0x13d42ec843504d1 0x41c0a4852b0a5e) (w 0x33341888315110e 0x331c3e284a10f92 0x11f434b82f30ae6 0x1f1c15f860b14a2)) (q (w 0x1f342a1886d0c36 0x330c30987cf1602 0xde2580ccc50f96 0x1a2c2388cc389ce) (w 0x21b41cd86971602 0x294615f860b14a2 0x2944580cb6705c9 0x53416f891494a3))) (q (q (w 0x331e2ae85ce998b 0x11f424386690fa1 0x3cc07b80f4999b 0x31ce1ca8c7281ef) (w 0x333e0dc81b701e9 0x8f411f80171971 0x280c0e489149973 0x122c2418c051146)) (q (w 0x16ba668c2a5053a 0x334e2bd8675074e 0x18740ab834d0a79 0x335e04e8c8699ab) (w 0x336625c84b50ebd 0xa520e1c1c30b09 0x106a66dc5f10bf2 0x12ec41c4cdd890e)))) (q (q (q (w 0x3386058889a99bf 0x338e3af87530675 0x3396114814904c9 0x2c9a673c0cb10a1) (w 0x228a593c6170c02 0x5244b54ce98aaa 0x33b60a4816e99d7 0x1dea582c3311609)) (q (w 0xf542da4cef853a 0x33ce30c868699e3 0x10c67ac0470205 0x33e636a8ca099ef) (w 0x33ee2888c070a1d 0x177267ec7610bb9 0x33421c4cff8ce2 0x2bee30c8afa9a03))) (q (q (w 0x9aa681c95904c9 0xa845ba4d05886a 0x52452d88ee9a0f 0x224e364889294b7) (w 0x26e265bccb700a5 0x1c8a4dcc337019e 0x120c3294d098e22 0x17bc1294d0b8c66)) (q (w 0x12cc6814d0d8bbe 0x296c6828d029a1f 0x8f2682c14905b2 0x15e44514d118246) (w 0x345631886549a27 0x12ec68bc2d90cf5 0x50448c4d198aea 0x34761fe84189a37)))))) (q (q (q (q (q (w 0x23ca68fc481136d 0x48c1214d218542 0x349625d84f29a47 0x4fa693c2eb0d0d) (w 0x12042794d29804e 0x34b6115823c9a57 0x15fe25e857f0ce9 0x1e3a697c4831539)) (q (w 0x149c0b64d318d9e 0x34d6293816e9a67 0x280a4cac4551329 0xfcc27e4d378b52) (w 0x1c8c0a386ca9a73 0x34f62578b249a77 0xbf269fc2dd1511 0x119c3294d4183fe))) (q (q (w 0xa7432a4d438c66 0x6744514d458c6a 0xa8c0fd82fc9a8f 0x352e18d88bc9a93) (w 0x123a36ec6dd0e45 0x13f23adc75b0ede 0xe0c3ad4d4d88b6 0x354616c82fe9a9f)) (q (w 0x16da141c28301b9 0xdfc2d74d5386fe 0x1c9a6aac5530ca6 0x211216ac2db05aa) (w 0x4c3654845937a 0x320c0b5816f019e 0x355e1fe893c937b 0x2d7e35784a916bd)))) (q (q (q (w 0x269c6acc5d10a55 0x1cbc1544d5b8aea 0x12244cf4d5d8d9e 0x357e06786ca933f) (w 0x1c8a6b0c2d30e45 0x53c4dc4b6996d2 0x24540af823c9ac7 0x359e11482fd1acb)) (q (w 0x1bce64e80070de5 0x16da6b4c4870cad 0x4245be4d6b8352 0xb440a0891496fb) (w 0x35be05a86ca9adb 0xcec019803902dd 0xec41d385b49ae3 0x35d601b8cd69ae7))) (q (q (w 0x35de1fe883b086e 0x1b526bcc01b02e1 0x1a540a54d7b819e 0x35fe36284189afb) (w 0x16da6c0c3370875 0x119c54e4d838aa6 0x36163a68373063e 0x31fe3a6831f18fd)) (q (w 0x10dc6c3c3ad1385 0xdc42474d898982 0x363661084369b17 0x2a226c7c4d907ed) (w 0xb542608d918386 0x1e646c887229b27 0x120c31986568f33 0x36563bb84c49b23))))) (q (q (q (q (w 0x13d41d2847f0ebd 0xff427b8437194e 0x19a451887f89b2f 0x182c3ff863d151e) (w 0x14040718c0e9463 0x46c26c86a301fe 0x366e01c816c9b33 0x123a623c2eb188d)) (q (w 0x18bc33a4d9d8ed6 0x331a6d0c6691b3f 0x1aac6364da38d56 0x3112636c81f105a) (w 0x228c622c78f0c6a 0x19526d2c4830e42 0x36946ce4da78c6a 0x28c1434d9d8e42))) (q (q (w 0x9ac0a38cf89b4b 0x19da6d4c2d91a0a 0xdbc6c24dab85b2 0x10ec1d58da89b5b) (w 0xdf418f4da987fa 0x5b4644816e9b5f 0x36ce1c186c49b63 0x281a6dac0150d89)) (q (w 0xdca160ca930582 0x12fc26086311aae 0x18fc1ee83789527 0x181c33285010ad2) (w 0x1abc2548b5f058a 0xdc46d64db78242 0x1f4434a8b6a9b5b 0x2dae3e087c90fa6)))) (q (q (q (w 0x18642cc82ef12d1 0x36e634f8ba892d3 0x36626ddc3f106c1 0x1f246ccc7d305d6) (w 0xcec29185dc9b7b 0xdc61b88469193e 0x1d1c3a7876d091e 0x1b1418f80a50e86)) (q (w 0x29621b80370706 0x2926dfc0cd0d89 0x368a052c83b07fa 0x7fc3d687cd07e6) (w 0x6c0b881e703fa 0x1f243e880a5002a 0xdc6df40a59702 0x370626583789b47))) (q (q (w 0x173c64b83f70abe 0x1f341f9811f0d3e 0x79c0fe81ff0f5a 0x368c00a801b02e2) (w 0x10dc41d80a50fa6 0x106c20e838308fa 0x24d2052c7c907fa 0x1f2c2b985410236)) (q (w 0x1f340cb89a70cea 0x1904333889f0ad6 0x1abc2f485f10c5e 0x10dc19882bf1152) (w 0x34cc67143f787fa 0xeb448e80150036 0xfdc3e884831386 0x10dc01b838308fa))))))))) (q (q (q (q (q (q (q (q (w 0x36643e0883b07fa 0x32c3e480a50f86 0x106c23e841d1076 0x2acc29d40a587fa) (w 0x98c0a487f71153 0x5041fe84370662 0x2ace13085dc926b 0x120c451829b1b39)) (q (w 0x366614d8da69a67 0x36d40a489050d89 0xf6610083d8920b 0x1d2e38a874b063d) (w 0x367615f86af0631 0x22b436085bf06c1 0x182c275847d199a 0x369e24387d10596))) (q (q (w 0x28c63fe82cb1461 0x369c6e1c62f111d 0x19b43e183310636 0x105430f843308c6) (w 0x13c69a4da789d6 0xf2c1d2836319c6 0x15440ff85b70b62 0x18f45ea8ccd0f9a)) (q (w 0x183c1658da70fa6 0x1f0423187d10f86 0xc6c21984150c3e 0x13ac01b83310706) (w 0xff421b848708fe 0x98c65d4ccd9076 0x338c00d83ad02da 0x3344828db50d8a)))) (q (q (q (w 0x546bc4cbb806e 0x35e660188249a6b 0x1f043e88a510fa5 0x294465d843694a3) (w 0xe0c1fe883b199a 0x1074052848708fe 0x5b2052c3fd0836 0x20ec0088017126a)) (q (w 0xff421b803719ae 0x29fa49ac0a51076 0x5c0b84a7f8022 0x24ec0e14cbb8022) (w 0x35dc65d81ff03ea 0x19ec68183ad0392 0xff421b8d0505b2 0x24d6052893514e6))) (q (q (w 0xb2c4488a8f1031 0x363a547c60b18da 0x1f4c3d687cd023e 0x32ec0fe81ff0f92) (w 0x1f0c636c47d1aee 0x22b249ac0a5126a 0x333631e87cd0d26 0xfdc3e44d8f8fa6)) (q (w 0x1f44131883887ef 0x4400b83f702da 0x20ec052847d1aee 0x16ba1fbc239126a) (w 0x1c8a49ac3a5075a 0x646ba41eb83d6 0xff441d8419086e 0x8e46d3c0a51aeb))))) (q (q (q (q (w 0xa7c12143f787ee 0xbd44ac4db5824a 0x6c120824302e2 0xa7c5ba4dc5802a) (w 0x1b2c36887231532 0x2d46e2841c9b8f 0x33448c81431b8e 0xfdc3e087c314e6)) (q (w 0x20ec1fe8437006e 0xeb431b837294e7 0x10da6e2c67b0cf2 0x10741c1883b1b46) (w 0x226a6d1c3fd0836 0x368e6d18dc7824e 0x19ea1fbc3f70f81 0x23465b4dc98afa))) (q (q (w 0x6740d381711b97 0xb7431c867c9b9b 0xeb41d78dcd0552 0x1b2c3988c2119f2) (w 0x4946e6823c8cfb 0xb7c16e872300e6 0xdb41be8cf919ca 0x1b9c604874d063e)) (q (w 0x8a405980b50d96 0x374616e8a709b9f 0x374e11481250a31 0x6740b581490cf9) (w 0x43c6e9823d0552 0x1c1439882291ba2 0x2cc60486cb0eb2 0xbcc1fb8da3016a)))) (q (q (q (w 0x10dc01b864b14e6 0x19f63e8883b07fa 0x20e415282df0e45 0x375603a804c94e7) (w 0x374c11e8a730cf9 0x368c05a86cb1ba2 0xdc1fb8229019a 0xfde1fe883b086e)) (q (w 0x1d740fc879d0385 0x37141d686390e52 0x524242867b0cf2 0x10645078a4f04c6) (w 0x6400b8cbb02da 0x20ec0528d770022 0xfde1fb83fd086e 0x19f631c827d0cf1))) (q (q (w 0x98c154819d02d5 0xeb467c4a4f85b2 0x29cc5278ce50cf6 0x1cc46e88dd3047a) (w 0x3346d180b50d96 0x10dc01b83f70452 0x16ca1fbc83b07fa 0x375e0f6816f0392)) (q (w 0x37662c5850b17fd 0x36ce20d8db30839 0x123c3b78749063d 0xccc28447498706) (w 0x177418f891d0e86 0x14261c187490c9e 0x16c402983d70119 0x1e042ee408d82de)))))) (q (q (q (q (q (w 0x7e40f687228edf 0x37761c4855a9bb7 0x377e24584830ebd 0x21aa0f5c1f703d5) (w 0x157428941f78c0e 0x6fc65b816c90d7 0x3786365872303d6 0x362a696c29d1a59)) (q (w 0x2241024d8b86da 0xf642d743d787ae 0x372c0b743d787ae 0x5146f0816a87b3) (w 0x2242d78204828b 0x378e0a187229b97 0x5245fc4de582d6 0xdb46c58d7e97f3))) (q (q (w 0x11a4140877e9aff 0x27fc303886488d3 0x50c0b54de78fa2 0x371e05a8dc69bd3) (w 0x37ae6e383fd1b65 0xa7c14c8a991bc9 0x35fa6f2c229047a 0x2326bfc6d50ee6)) (q (w 0xdfc1ec408d80ca 0x7340468ded8716 0x1b8c36a8769038e 0x37be36486db0d96) (w 0x37b42ee85230119 0x37bc60c8073050a 0x1b9c37186d50ed2 0x52436486db0d96)))) (q (q (q (w 0x1941eb408d99f2 0xe2c1bf8dca87af 0xa142ee852307ae 0x31dc0b28c1900e6) (w 0x1e543b48ddd011a 0x1cb437386e30daa 0x1c140878cf90292 0x72c039408d8d96)) (q (w 0x177429185ae8397 0x30640448285040a 0xe1c1ec8c7702ca 0x1064362837d070a) (w 0x4945fc810f011a 0x52439687050452 0x35fc67c8ce50396 0x22636586e707fa))) (q (q (w 0x8f40ce8c751bc1 0x33e40a4808902d6 0x2261fe82291afe 0xbf414282d70e45) (w 0x4343c081fd0bba 0xa840928cbf17f2 0x23638282291bca 0x19431a8de307b1)) (q (w 0x1e041b683af0bba 0x1d643688cf91842 0x59636586e30daa 0x320420c83850cb1) (w 0x1c8a0e5c6cb1bbe 0x57c31a89150382 0xccc3c081650bba 0x8a4092823b0396))))) (q (q (q (q (w 0x72e36886cb07fa 0xa946f0814502c9 0x43c0e5823d053a 0x1b441fe8229011a) (w 0x37ac04486cb0e0a 0x22606780cd1b8e 0x51635186191361 0x10dc0448d770149)) (q (w 0x194a0b2c83b07fa 0x36f43e141cb8baa 0x106423e80cb18da 0x22405281650032) (w 0xff41fb883b086e 0x1ff45ab87f88113 0x81620b8da282cb 0x5bc11d826305f9))) (q (q (w 0x365c0848cb71bca 0x27405a86d10d96 0x20ec1fe8437006e 0xa6417c8d6487af) (w 0x1b2c54c8d970456 0xdc04e80b50da2 0x20ec1eb83fd086e 0xf5e1fe8205083a)) (q (w 0x1940b0808b18ad 0xa140c6823d122a 0x8a42ee877f08d2 0x20d41d283af0f02) (w 0x1b2c38286e30da2 0x58621b8037013a 0x1dfc23482851ac9 0x5843c082290bba)))) (q (q (q (w 0x1b441eb8c6b106a 0x107404e80b51812 0xdc23f8485040a 0x58641d83fd086e) (w 0x13ca102c86b0ff1 0x27405a86c506fa 0xdc0b0841b0832 0x22441d83fd086e)) (q (w 0xdf463f416187ee 0x13cc05a8c09074a 0x584243841b0832 0xff441d8437006e) (w 0x2fb43f541618112 0x20aa1d7c7ef0fda 0x5246c788331af2 0x7fc0a08331075e))) (q (q (w 0x5c0b8816d086e 0xfdc1fe8d770022 0x294044848708fa 0x29443e140a582c2) (w 0x121c052816107af 0x1ffa044c3f70112 0x29d41d788ab02ca 0x2240b08da6814b)) (q (w 0x58615682868113 0x59634a86931031 0x227c14b8d2312dd 0xa2445242ad8aba) (w 0x6c42f58a0711f6 0x1574303886b0a1e 0xfde349863d13ba 0x5b236dc0331b35))))))) (q (q (q (q (q (q (w 0x1b6c21d80350062 0xbfc0fe810c8db7 0x49411d82d505fa 0x1b9e08a8ba88dc7) (w 0x1cb635586ad0fe9 0x26142db84ed0eb5 0x10742358db50706 0x1da60ff8d730836)) (q (w 0x354a3f6c3850b6d 0x2fd24b7c75b0712 0x119c4b749b18046 0x1fb41b9496f9ae6) (w 0xe144c247ed915e 0x8ec18184f10b6e 0x1fb460486db024a 0xff43b481ff1ae6))) (q (q (w 0x8ec36d4a07896a 0x31ac2778c090606 0x7fc6b98a070832 0x207a3b4c3fd0ed2) (w 0x1a543fa4a078d5e 0x281c3ff4bf58d2e 0x13c0b74a0797ea 0x30866db87c897eb)) (q (w 0x247262bc0cd014d 0xe0c3a48c6d8972 0x371c20d841d08d6 0x35fc262474987fa) (w 0x1b8c2368c7f8efa 0x4945fc87630bba 0x1b2c3688c091bca 0x1d2405986c70e02)))) (q (q (q (w 0x371c1fe8229183e 0x9a40a48cf88dc7 0x1774142877e9903 0x8a448a852f0ec6) (w 0x30246d68c7e9a47 0xa1a6a9c3fd0166 0x8ec28c82dd0c72 0x14ba143c229024a)) (q (w 0x14660a48ce50ce6 0xaa40c580731b99 0x14643b185dd0502 0xdf4143823d00e7) (w 0x12fc26080db06e6 0x8a40878d531b9e 0x1cbc3808c0907fa 0x1b9400386fb0d8e))) (q (q (w 0x31fa154c0b30d92 0x14660598c0907fa 0x99c0a48671161d 0x10d40394b0f84d2) (w 0x36c143823d161e 0x362c1bf8519021e 0xaa420c8467091e 0x1c0460487730dc6)) (q (w 0x1c37d86c70e5e 0x1d2405986c90dca 0x8a460f8dc70112 0x57c17e407387fa) (w 0x160c21d8d2304c6 0x49411d8bf90676 0x1d6436887691bca 0x12e425a84bb0f3e))))) (q (q (q (q (w 0x1d2405986cb1812 0xff41148c1f1b8e 0xa1e21a8c8081b7 0x319c4168c471041) (w 0x162c6794205840a 0x20ac41282eb0553 0x29d410288330ffa 0x2454091815f0b66)) (q (w 0xa041428589047a 0x1774317877f031e 0x63e3cf82290ec6 0x28ec2db82010215) (w 0x339429781cd0b0e 0x36c143818f0292 0x106418d837d070a 0x12ec25a8cd918d6))) (q (q (w 0x1e7c38080730972 0x2cc60486c70d96 0x371c04484b30e92 0x1ce1fe8229183e) (w 0x186433284a9102d 0x36e31e86890bbe 0xe141b98d730ab1 0x2a646c88c1d0cb2)) (q (w 0x63e3ca82a114c6 0x2a5a102c46d0bb9 0x1e42140c6190a16 0x177432a85590ec2) (w 0x14246df843a850b 0x11ac11f84870916 0x307c6e3841b083a 0xf62143c3fd0452)))) (q (q (q (w 0x30640a189150382 0x1b84114812500ca 0x193c11e40658d8e 0x1d8c2ee863500ca) (w 0xec4046810f1376 0x377c1d583a70766 0x1b4460484870916 0x2cc36387010d96)) (q (w 0xff41148c1f050e 0x371c6d640659b8e 0x8a460f82871812 0x37a4393408d87fa) (w 0x42c11d829d03d6 0xe1427c8c1d0cb2 0x8a41b984c506fa 0xdb418f410f8efa))) (q (q (w 0x10640c7808d021e 0x1d34549870100ca 0x302436386d10d96 0x1cc04482870166) (w 0xff41148c1f1b8e 0x1f245d487cc80cb 0x2360ff896e80e7 0x43e33785750edd)) (q (w 0xc401a874b1b61 0x63e00083ab0876 0x2472143c001123a 0x17c428743b38032) (w 0x18642cc8c6e87b3 0x2d54410848f856e 0x1426305863d0cca 0x5942848b551031)))))) (q (q (q (q (q (w 0x142c43341658c7a 0x182c0b28827105a 0x5940ff8d7282cb 0x12cc1d583b11376) (w 0x334505416598f6 0x7fc6c98a988a13 0x6c00a817103ea 0x1d741b9879d0daa)) (q (w 0x341428484c1050e 0x59618d816505b2 0x21b4448848f0fed 0x1fd2247c7d30c16) (w 0x26ec247881f10da 0x12cc63d83ab0762 0x8bc67f8508891f 0x182c45589ee8a33))) (q (q (w 0xcec130843a8b07 0x1b5400d801502da 0xff43c085190bba 0x540b645898982) (w 0x16ce64186d50036 0x160e2c1872d0f99 0x6c00a817103f2 0x18bc31c86d51946)) (q (w 0x5243c085890a32 0xdcc3a885b30286 0xff4143875d0e4a 0x1f040b2848f0982) (w 0x10741c1847d08d6 0x5963e883fd0836 0x123e0ff8cbb190d 0x20aa370c01919f1)))) (q (q (q (w 0xcc6d846e38502 0x10ea372c1470067 0x1b2406781470066 0x15ac09f40338e1e) (w 0x1d262b9853a8e5b 0x16da3a5c0650f81 0x52419d476983fe 0x1b942d9874f0edf)) (q (w 0x361418f87170e86 0x1dfe00c874f86de 0x15cc2ec89250d15 0x219e0a489bb0a5a) (w 0x1dfc4f7cc910875 0x64032808907fa 0x320c3b7843a8eff 0xcc3aa8005019a))) (q (q (w 0x1dfc26287750eee 0x64032808907fa 0x10ec04e86c48edf 0x63e1b683ab031e) (w 0x5941fe80190ede 0x2a3a3b7c08900ca 0xff420c847d011a 0x2363a580890ede)) (q (w 0x324416c85091b51 0x7d438f474b8032 0x161464387971976 0x8b40a38143091e) (w 0xb64133826b1092 0x1c1c08682fe8edf 0x177431c81910556 0x7f413087990ec2))))) (q (q (q (q (w 0x32ec0b681e903ea 0x123c6488011002e 0x1424682876f019e 0x5941fe84c105b2) (w 0x123e0a082808557 0xcc3ba874f0989 0x2343e8470787fa 0x23604480650556)) (q (w 0x36c30c82cb0fd1 0x142416880db8296 0x281c00c84b30e0e 0x1d3c6ca42ab8fa6) (w 0x52419b8c83000e 0xff44f780190556 0x641fe818f0032 0x7ac0cd872a800f))) (q (q (w 0x35c4116871114ba 0x1b8460f86db0dca 0x641fe80330ea2 0x7ae3ab833a831f) (w 0xaae00285190f02 0x10d426083fd031e 0x8b43888dda8e0f 0x1d4460f86e51ae2)) (q (w 0xff401986e10edf 0x155c2d8477f8032 0x1d843918ddb0eba 0x50c33982dd0f02) (w 0x1dfc64185090a32 0x130425f83fd0e0e 0x1f0a2abc165000e 0x281c25980db05d6)))) (q (q (q (w 0x192c04680890fa6 0x375c17040db80ca 0x1df411680110e7e 0x9a4643838906fe) (w 0x10d463d84c504d6 0x219c64189b90756 0x119c05280db0292 0x1c31e841908fa)) (q (w 0x12cc1fe8a070fa6 0x1943258165011a 0x58439440078112 0x1bf43b180a30e6a) (w 0x7e4337810f0bba 0x2fac3e640a38b5e 0x98c13087c90146 0x5c65d816d0286))) (q (q (w 0xb2c1c4837f0022 0x10ec3e0875b1922 0x12fc0328165011a 0x11f404480070982) (w 0x28e1fe864b0832 0x1c9c3b286391489 0x29740fc87510eae 0x2960008cbb0676)) (q (w 0x294019876f19f1 0x177412e8848814b 0x1d943ce862f0b0a 0x29743a887570b06) (w 0x5c65d833b02da 0x1c8a06dc0010022 0x8b43888a5d0336 0x307c36d86e51ae2)))))))) (q (q (q (q (q (q (q (w 0x36c0198cf90ea2 0x11f400384c1014a 0x28c21a83fd0832 0x1943258165011a) (w 0x1c26082ab0112 0x1f0404480a307fa 0x155c4f7400780ca 0x5941fe80070032)) (q (w 0x224325808d00ca 0x28e53f8c86800f 0x2960a48c831372 0x1940448165000e) (w 0x6464340078c96 0x63a087c06501b7 0x43c067843b0efe 0x1c25c806507fa))) (q (q (w 0x311c3f4410f8112 0x17720b0c7e50fde 0x1d9439f818f94da 0x50c19d87510eb2) (w 0x27c64185090876 0xff40878005019a 0x22400384bb0972 0x320c4dc8c86821f)) (q (w 0x64155c14900ca 0x2f4c416410f821e 0x28c464c886d14ea 0x29fc05b45578c96) (w 0x155c0b045839906 0x160c0b0c149190a 0x1d74390879d0dd2 0x106423e84ed090a)))) (q (q (q (w 0x12cc03283fd021e 0x1c25a84bb0972 0x5842d9410f8112 0x1d741438c6b0f3a) (w 0x107423e84ed090a 0x1941fe810f0836 0x12d425d84b90966 0x35c2087c089000e)) (q (w 0x9ac1be84f905f2 0x33c0a382870876 0xff4019875101b6 0x22425a84b900ca) (w 0x6420b8007021e 0x1d943c185dc8067 0x142421d82d318aa 0xcc00280cd013e))) (q (q (w 0x12ec25c864b07fa 0x43c0448007096a 0xc0412e85dc8067 0x5865a98a990c76) (w 0x1bbc3c08cbf0b06 0x13bc2428c6b0eba 0x1941fe80330832 0x12ec08784b50972)) (q (w 0xce044864b000e 0x1e0465f81610b65 0x1214635875d050e 0xcc20d841d09de) (w 0x12e4325806507fa 0x43c04484b50976 0x12144824033800e 0x26e4051841b083a))))) (q (q (q (q (w 0x1c01981491906 0x1422003c06507fa 0x1b540a1809f031e 0xce39f80190b66) (w 0xdcc66c8761050e 0x28e25a84bb0972 0x32440198ca10875 0x355c2ea85d1183e)) (q (w 0x1c03283fd0fa2 0x6404484bb0972 0x19404483fd0146 0x1bac389812a8147) (w 0x5860d2812a821f 0xff40518be10fa1 0xc46d840a3800e 0x32246b8843b006a))) (q (q (w 0x1d3c21d418f8db6 0x2241fe80cf050e 0x9f432b455780ca 0x17743b1873f05c2) (w 0x3012236cc7b08da 0x12fc472890b0352 0x320c284814308da 0xeac2ab8c87013e)) (q (w 0x2241fe8c910876 0x6420b80a300ca 0xca236c0070fa2 0x1c3c3b28755031e) (w 0x13143ba87770efa 0x242c3e840338032 0xdb41b783850066 0x19404483fd08da)))) (q (q (q (w 0xce20b80a3000e 0x119c63d848b16d5 0x19dc0fc81c2831f 0x8b412e8cbb1946) (w 0x1e7428c85dd190e 0x1d743b081470286 0x122c6ef86ef0b06 0x1941fe8a930c62)) (q (w 0x1f4412ec08908ce 0x1c0328089031e 0xff401984190146 0x63e14087ca8147) (w 0x1ca2236c7d30f9a 0x17743b186ff1b4a 0x7e42d7864d0ca2 0x50c130826308da))) (q (q (w 0x324465d8a7f0282 0xec420c846700ca 0x10ec1d380330982 0xff404480a30756) (w 0x2912019c0070fa2 0x19405240a38c6a 0x46c3e440338066 0x1d4c0a48588814b)) (q (w 0x17ac4e541f98b66 0x27dc48186430b6a 0x325c1f383f306f2 0x1cc5d485010796) (w 0x1f4c351860f0242 0x1c04484b30f92 0x106c23e8c430f86 0xcc1fe841d0636)))))) (q (q (q (q (q (w 0x1c3e880650f82 0x1d7414381f888db 0x1941fe8a931bbe 0x18c404484c1097e) (w 0x215c20e81f98916 0x594236803307fa 0x224019846d0976 0x51c06d403380ca)) (q (w 0x31b206dc50904d6 0xbdc32c4147896a 0x51c1be838509f2 0x2f8400c8c9101b6) (w 0x19404483fd090e 0x43c05b40db8066 0x31ea002c0050db6 0x1312087c43b0756))) (q (q (w 0x1c8c3bb8761040a 0x27c64181430322 0x10ec1d58005190e 0xe1463d40059922) (w 0x141518d910cb2 0xeac1558a6301b6 0x106400c8c910876 0x2241fe803300ca)) (q (w 0xff4648810e800b 0x22423380db00ca 0x1c8a04fc0050916 0x43e14d864f19fa) (w 0x18d408687091531 0x98c087828505fe 0xeac21d810f84c2 0x7f40ff81491a66)))) (q (q (q (w 0x32ec53f81e903ea 0xff4002848b013e 0x1606d80330112 0x1d2c682825d0831) (w 0x2241fe80050982 0xc7a002c03300ca 0x1c9a04fc7370e8a 0xa1c6d940db85ae)) (q (w 0xeac21d80cd00ca 0x11ac20e81f918f6 0x1420d848b1886 0x43a0a3c3fd0112) (w 0x5b40f481f503fa 0x51c00d801502e2 0xec421d89bb1792 0x7e463d83ab074e))) (q (q (w 0x122c621846b083a 0x1401983fd0836 0xecc20c40058112 0x12e41fe810f8836) (w 0x140468089096a 0x162c5ff41478066 0xdf41c287691056 0x2094198850b028e)) (q (w 0x6464882ab0876 0x1941fe841b0832 0xcc04684bb1066 0x51e00280070112) (w 0x32144128c990dc5 0x1e7441981410292 0xa1c2d941658eba 0x1bbc0b28583083a))))) (q (q (q (q (w 0x51c276848518d6 0x23425c84bb096a 0xff40038033000a 0x1ca002c0650112) (w 0x1e3e987cd0d3e 0x1efa019cc0518f5 0x18c1b14065800a 0x2361148c1e8113)) (q (w 0xaec4fe41479812 0x24720b2c6b70442 0x2e9c03241f99476 0xac212ec857040b) (w 0x8843458a530b26 0x1c9a130c2eb0d42 0x1c1414e810b03e6 0x1b2c3688cb90fda))) (q (q (w 0x8a40468c1d1812 0x2cc13087cd03f2 0x1f443e08be1016a 0x12d4032800507fa) (w 0x28320fcc4b30972 0x5ec10985150bbe 0xa5c18a8c17040e 0xbac5948c1d1972)) (q (w 0x1f040028229011a 0xc6c3e481210d46 0x1f4403287d30832 0x12cc3e080b307fa) (w 0x7e612e87d303f2 0x215a12ecaf50b61 0x307465c41f983f2 0xa1e0f9810a850b)))) (q (q (q (w 0x302465c819b0fd9 0xff4114808d047a 0x144a155c0b3000a 0x9621d9c1310ac2) (w 0x144c2fc8551159a 0x7e43e1446d8a2a 0x1c14143872283f3 0xb8c44a830e850f)) (q (w 0x1f2c0f388788a33 0x15cc18a87cd07a2 0x44c1308cd90c32 0x1b2c516868b058a) (w 0x2d4059808d05d6 0x19432583fd14a2 0x7e442b84b30d2e 0x1f4c0fc84b31842))) (q (q (w 0x3674624889483f3 0x155e1658b4e84c3 0x18c1b345838162 0x7e60fc87c28b13) (w 0x222a2d9c2ef1685 0x229434746398ad6 0x51a31dc5f50462 0xdcc3e0814787fa)) (q (w 0x193625a84b906fa 0x1f4409a860f08d9 0x106418d88570162 0x144a236c06507fa) (w 0x195c2a885d51a22 0x1f0415086590db7 0x106418d846d0fa2 0x19c016446d87fa))))))) (q (q (q (q (q (q (w 0x1b8e150865880cf 0x8f2236c46d03f1 0xbec15546e58baa 0xbf2155c1470fda) (w 0x1bae11e8cb90336 0x1c9a37ec52502a1 0xde2383c299053e 0xb2c5b847098ad2)) (q (w 0x106c058860b026a 0x11b41fe84190636 0xbbc5a2470f80ca 0x1cd6177868a8e27) (w 0x1f3239fc1351605 0x13e43e082ab07ee 0x12cc25c84b50c9a 0xff420d84190636))) (q (q (w 0x15cc39a89168557 0x45428083cb0b5e 0x2d5c3e684a90d2a 0x181c44886610aa2) (w 0x12a434a863d0966 0x1c3c3e982ab0f92 0x323a0fcc46d03f2 0x7da155c61905de)) (q (w 0x1bd40c141f7922e 0x4d411682d300c6 0x79c0f881fb0e52 0xb2c44e8c310f5a) (w 0x182c43687c3199a 0x11f403287d10c7a 0x31ac27784ed090e 0xde2236c1f90972)))) (q (q (q (w 0xc8c2fb864d92aa 0x183c09a85130a22 0x45400385af0aa2 0x19423e84b30f92) (w 0x31ec1d883a70746 0x1f440fc848b08ce 0x192c2368b6a8763 0x2ee21d8c46d0762)) (q (w 0x1bd6307846d826a 0x23a1d8c3b10f81 0x1a540fb408f80f2 0x1c3e303889083ef) (w 0x1cd60fc84870f91 0x1d2e1058217032d 0xa0c62b474f8306 0x107400d86cb0a12))) (q (q (w 0x23411481470482 0x31ac141c6ff07fa 0x119c25c848519b2 0x65a37fc3b103f2) (w 0x3d4077806b01c2 0x302420e4753922e 0x31ec26283830efa 0xa0c3b644c588ce)) (q (w 0x119c2628d8b0ee6 0x1bfc141c3fd011a 0x13161d881f90e6a 0x32e237fc70d0251) (w 0x19440cf877b0166 0xf2c2b985af0b6a 0xbac03985010d16 0x143e186a30242))))) (q (q (q (q (w 0xff404684eb08fa 0x12cc0fc83b10452 0x7ec65c4073898a 0x1a328c2a11ae6) (w 0x194423e84b3022a 0x1cc1d5843b019a 0x7e4245846718f6 0x13ac1fe808d0452)) (q (w 0x1ce00283b1098a 0x68e0d1819b0115 0xa0a328c6fd0bb9 0x131427581f900e6) (w 0xd82039c7d30762 0x31ac60488bd0636 0x118c27b83cb074a 0x13ac20a861f0866))) (q (q (w 0x7e61fe84370662 0xa0e45e831b0b11 0x118c27983cb06c1 0x13ac20a861f0866) (w 0xff420c831b0662 0x22542f389d48763 0x1a5c16283150cca 0x11f424387d10c7a)) (q (w 0xbac21b81130762 0xec603283fd0f86 0x13161fe8d750835 0xde4273859d13f1) (w 0xe7c07080e3032e 0x2c407a80ef199e 0x18f423e860b0cd2 0x1f0424387d10596)))) (q (q (q (w 0x30c43d682830222 0x1f4431e860b1b1e 0x1f04262847d090e 0x187c219846300ca) (w 0x10dc19884eb082a 0x162603983fd0762 0x4241e580890f59 0x106427a84f30636)) (q (w 0x187c219846307fa 0x22619884eb082a 0x38c155891701dd 0x18c45b837909be) (w 0x31ac1d188350f96 0x118c1fe80b1028e 0x13ac20a861f0866 0x1f4431e847d0662))) (q (q (w 0x4243d68283090e 0x162404481f9020e 0x20ec06784370662 0x105403284630762) (w 0x1cc30f83fd0866 0x36bc279408989d6 0xa0e00d8db283f3 0x330a1d8c3d50215)) (q (w 0x1f4026458989be 0x82448b45e782a6 0xfac036809901ea 0x300c6b68bb48dfb) (w 0x182c15b86648e6b 0x1dbe1c883648edb 0xd92237c63308dd 0x37c1c8800d00b6)))))) (q (q (q (q (q (w 0x192466780ed0ae2 0xbbc4a647758a26 0x8cc06f825901fe 0x19242fc85108eef) (w 0x179c4a680f504b2 0x3409a860f00b6 0x3c30781350eee 0x32c3e080b119ae)) (q (w 0x136408a8db90c96 0x303c1b2477788fa 0x17dc598895500b6 0x4d400785150eea) (w 0x107418d8db30c1e 0x11f408a8db90eee 0x1f04032864b098a 0x20ec26c80cf019a))) (q (q (w 0x10dc19880890f92 0x2245b5807307fa 0x1dd638981f6898b 0x9023bbc0890f91) (w 0x1c9a141c41d0506 0xc523beccb90532 0x1c4c15880e1112a 0x29417584d901fe)) (q (w 0x1f0c41d86a30196 0x1943bb808900e6 0x1b8c1c2831e8e27 0x1c3a3bfc3fd0832) (w 0x106c23e823f052e 0x155449a470f8fa2 0x11f46ef80070252 0x14150877f047a)))) (q (q (q (w 0x8a408a84d90112 0x30243a686cb0eee 0xdc05a86c70e1a 0x20ec06683fd086e) (w 0x1e03984c50e26 0x1f4434a84a90ee9 0x45426c80cb000e 0x1e039883b0eee)) (q (w 0x1c11f82a10e1d 0x13141fe87130452 0x22c08640078eee 0x1e00387d280e7) (w 0x22604680cd0505 0xc02262c5790b69 0x65a387c2d703e2 0x6f4389c91713b6))) (q (q (w 0x1dde2438d748eeb 0x1dda3bfc1c502a1 0x24c43e647778976 0xc3c35687ad020e) (w 0x1f40a9804d00ae 0x65c00682e30622 0x8cc0968133112a 0xafc12a82510462)) (q (w 0x221c3bb87d10c16 0x1405887c10f86 0x12ec41d80cb00ca 0xff400389090662) (w 0x155c5c28b3080fb 0xc6c3e087d1110e 0xcc403e841d1886 0x105427584631212))))) (q (q (q (q (w 0x1430f83fd0866 0x1f0a03ec065000e 0x10407f4557840a 0x38428c40418202) (w 0x2eac128812d0a33 0xb8c020412d857a 0x23543e540418a32 0x6641098c05174a)) (q (w 0x4b405d800d0082 0x59415e87cd04b6 0x1f403281130f92 0x355c26084bf0966) (w 0x155c20d847d0c62 0x1063e1800707fa 0x1f02096c51901dd 0x1444340418082))) (q (q (w 0x10602081658f82 0xc3c1ce821f00e1 0x1464171812d01d6 0x1f2413087d0825b) (w 0x1f40208261814a 0x1063e087c300ca 0x9a433882df0ca1 0x594020439d84ce)) (q (w 0x17742918ce28083 0x19d401b83ad04be 0x20ec2458483086e 0xff4318883910ae) (w 0x9b41028261000e 0x1f0c020807d00ca 0x22540c440418f82 0xb8a03ec1351892)))) (q (q (w 0x21742e341658426 0x7240a842058fd6 0x10640fd896e84c3 0x1e7c549831d0b0a) (w 0x1c7439286c90e3e 0x8b401c81510e32 0x99c13585270392 0xc761fe843b1092)) (w 0x7240a881eb0e35 0x19ec68183ad0a4e 0x10dc01b800505b2 0x546003883b07fa))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544992735355641897),(3,567520080482197589),(4,1040455223477985427),(18,108313439240333),(20,9003002018649834406021),(25,29017724957491957525372972),(32,4464580488033418608692),(36,1121518367436087431),(50,756671264831758421),(51,7231862348606625349765),(57,713082479799745032160612024328),(62,869295895300350088),(65,67102983767830900373586054),(68,26297272892435025031782420),(70,47834259169287),(71,6494042131851214160008),(73,7674638251220450508936),(79,175377205469188),(81,68726054076475),(82,12953329760),(85,12081062043),(87,968371786755506323),(95,73752444949314404689027219),(99,117110136283270),(109,1819489987813916716),(123,1004423675800354956),(124,999917878961037335),(125,628941247698974383220416757902),(135,3394606280263768588364),(150,477901681466855204862767038596),(156,101167217877125),(162,1148555359436939457),(163,1842020082055028757),(165,9445881522749001416894),(168,4464580491881843695681),(176,1315111018065862660),(178,106115691323561),(187,101716705206406),(195,8892199939422498898056),(199,140203907137638),(200,220455974060076),(209,2951681734118866010120),(225,13503521126143398363185),(227,3355828239),(229,68726725247027),(239,572025879736934494),(251,1148557008301686958),(252,11953927060610865471492),(258,77380033916260051200114740),(270,1148550408278778001),(283,139103388934308),(296,846777897163456660),(301,846777897163497605),(302,7231862329362822791216),(304,10847185470977632165894),(320,140203907670182),(321,25692699171557227712626694),(322,309512817329044212311671324678),(323,119687825394271211932188705),(327,76774980764684476340158606),(328,136905372737720),(329,628949711360505988119847665819),(340,9445881521099398504638),(341,1148555359436914863),(342,77380587593326033843429396),(344,12953559214),(347,139100905971886),(349,77380144655275690485457056),(352,77380661402831873436557502),(356,9408979020803647135925),(359,9298023808193998979227),(362,1819524072808636460),(369,12953575596),(370,140200686117036),(371,14563606612),(398,11601829015748580811367715650999902123474137825298),(407,120960776315013),(440,6612379995671306050116424070217734),(441,224306412503116),(460,113260906021007),(462,5963342888958583392888911539912710),(471,8117378109642684366900),(472,10625833546546344886305),(473,132504305901737),(474,69824827482127),(476,9445746396616225054880),(479,1035950524204638342),(489,110016382146549456971333649),(491,69277554573364),(492,138005085782212),(503,8892253978219376681096),(507,1148557009375445188),(532,990910679573102740),(536,9261364524272049627284),(547,999917878962077846),(550,140202229817479),(564,15053110685878018875453),(565,52232909922324),(566,1099005315826229417),(567,4612109407376003186714),(583,140203907670055),(610,4169432591649823129647),(628,15168348324),(644,5838979091),(649,15839297700),(665,1121527164602957921),(669,130857387475110),(671,140204444623032),(694,1099002567651074212),(703,572024229798355023),(705,1139511872942579733),(708,17114587340),(720,131957436235919),(729,1153061708514443439),(736,77682782190773638266167432),(741,77380144857966262831538351),(755,7305698876042572267655),(787,9335174032858675683512),(789,140754200232120),(790,192970331111500),(796,9445881522748866920621),(797,631423777865780787003830722732),(804,138554573168781),(806,1148538865353081036),(819,1153060608667254972),(821,9408812373322977894598),(830,69825297096763),(837,1153061708313116862),(838,140754200223957),(866,342311506039324676),(867,213856219611140),(868,216055242866692),(869,218254266122244),(870,136905037201604),(871,213858904293420),(872,222652312633348),(873,3318039),(874,224851335888900),(875,99515802632324),(877,7231686686777123766325),(878,145689183371308),(879,3318025),(880,30830486412042050748956678),(881,563009333223759925),(882,67623992074276),(883,1153054010859307228),(885,160950945671151469604966121478),(886,3318037),(887,3350805),(889,3173119231343938551812),(890,127006747828393),(891,3350807),(892,3186971),(894,626464158362407490232370995336),(895,1747420847360221188),(899,1819489987679658030),(900,139104127500494),(901,3350817),(903,62126769430560),(904,3252517),(905,9335043388884110278804),(907,3350821),(911,216057927548972),(912,213861052039244),(913,217707194990636),(914,216060075294796),(915,222105241501740),(916,224854020571180),(917,33852284393686771224117264),(918,9335119953376042066052),(921,140204712845505),(922,9408979020804250976309),(927,9002893914664443650196),(928,9445872477612233072813),(930,3219781),(931,3252549),(932,127006881923183),(933,132503634845865),(935,8892168405978568753288),(937,9335043388883304874129),(938,3285319),(939,3318087),(941,4575224926977527496780),(942,222657145061452),(943,217709342736460),(944,26643054691),(945,27381252195),(946,26374619235),(947,3318097),(948,4169450606598088564777),(950,9445872513898734067886),(951,1067465824917815432),(952,3318109),(954,9335043387783793246255),(956,3318111),(957,4026966036),(958,8194254428100493942201408725073926),(959,10847144917140509089798),(960,27112816739),(962,828761848581095571),(963,77380661380308375593943209),(969,2990417),(973,508960088569397265),(976,77380144799411771899838671),(977,382843355748802580),(978,77380587606836832189685934),(979,106115355779217),(980,495453140528414761),(981,69825498669118),(984,8855301925678172479529),(988,1080943079768596521),(1047,1157494381789249600),(1050,463924093772251215),(1051,1139548160517644476),(1052,69827377741886),(1053,51682885672982),(1054,779213455983067284),(1055,563009333223923780),(1056,69825297276990),(1057,130857387319462),(1058,38387564232378275183771710),(1059,1153061708313116883),(1060,69826370846742),(1061,51682885484566),(1062,117107988676740),(1063,140754200477912),(1064,4161183766),(1065,1148557009912430812),(1066,9445881522748330311893),(1067,50583374045204),(1068,9408839395470833500310),(1069,9002984002601855647877),(1071,1157564209166024768),(1072,1153058410315284576),(1073,14563606624),(1074,9408979022452780179644),(1075,77380661294670157846200361),(1076,77077913186856835860447374),(1077,139104395755684),(1079,51682885673030),(1080,1139547611097399511),(1081,1153058410315129045),(1082,140200551858348),(1083,9408979025203304497368),(1085,7932847631706153353351),(1086,1108012517094514854),(1087,101712879157288),(1088,1121520016703504534),(1089,572017632124526614),(1090,118210855846020),(1091,101716972797992),(1092,139102651064525),(1093,9445881522748867313852),(1094,122060287959175),(1095,69827176415297),(1096,9408979022453115945148),(1097,387322213545590788),(1098,106115355779241),(1099,118761551667348),(1100,9445818456959310561440),(1101,3557064724),(1102,42041906573270440252408935167459459104),(1103,1153060609002799292),(1104,139104663568468),(1105,3320765255823988736044),(1107,1098981675520925843),(1108,8523287566048020906046),(1109,9445872513898734166197),(1110,1153060609606779061),(1111,1837530776884428881),(1112,1139529467276443796),(1113,121510666346702),(1114,14832804046),(1116,9445872508950931939516),(1117,139104395829441),(1118,47834460618772),(1119,1108004270019068039),(1120,16980598910),(1121,1153061709319676085),(1122,8117526762519073726612),(1123,1148557009912496312),(1124,138544975421525),(1125,1153058410314768553),(1126,8892199939422498881672),(1127,140199880671404),(1128,1153060609002946736),(1129,16980336855),(1131,1153060609539711157),(1132,9445872508950126370985),(1133,77380587629368026949419196),(1134,572010484829003798),(1135,118761551708308),(1136,508942496181854240),(1137,77380144857956366622785709),(1138,69827377725500),(1139,1099002567919771844),(1140,134155586904269),(1141,1085498366040318128),(1142,1085498365838753873),(1143,69823350849574),(1144,136905708208312),(1145,4026966052),(1146,9003074081733309276242),(1147,33854018585810625662386222),(1148,69825297129494),(1149,9445881522749001547998),(1150,2140029502323630850052),(1151,1153054011731607725),(1152,134155586084933),(1153,9298258023415256023236),(1155,292767514239574054),(1156,572010484829143110),(1157,69827377856604),(1158,1126021967399051474),(1159,14429888659),(1160,1139544861311606980),(1161,139103389196452),(1162,4161183782),(1163,16980091054),(1164,69823350874150),(1165,7121298997547969544253),(1166,405366852517666820),(1167,9003029029242213408818),(1168,76473634987712128990462130),(1169,140754200477880),(1170,12818202662),(1171,124259109470341),(1172,1153058410315284693),(1173,4612194960922965778464),(1174,140204578291884),(1175,140750441873584),(1177,9445602264933595480209),(1179,999903583431557270),(1180,572010484829167686),(1181,201764276387884),(1182,563017029335531597),(1183,4132561614353581309996),(1184,81919790981188),(1185,1040433780048076967),(1186,990895284665188492),(1187,495453140528119846),(1188,563009333223923732),(1189,1153027619828441233),(1190,12685058222),(1191,68725651431484),(1192,563000536661000252),(1193,1153060609204068533),(1194,140202498285778),(1195,108307600261140),(1196,69825297104947),(1197,999903581619536019),(1198,121509256011858),(1199,122602056810528),(1200,563003286044188704),(1201,9408965512754617868478),(1202,1148553160883396798),(1203,47834460635158),(1204,1153061709319823535),(1205,3557081110),(1206,136905708183736),(1208,508942496047636512),(1209,990895282853150867),(1210,563000534983155732),(1211,10133848102),(1212,1112523263144820949),(1213,1148553160883421371),(1214,990912327162527892),(1215,81919790981202),(1216,563017031214342189),(1217,4649007398023202455628),(1218,4575283472122610548780),(1219,292766963879641105),(1220,508960090381361169),(1221,4612194978517299503121),(1222,508960090381090833),(1223,140754200477921),(1224,1148554810150936802),(1225,1153058410315284705),(1226,1013430876867526816),(1227,972891881876004997),(1228,1153054011731583152),(1229,1121531563521876152),(1230,495453140528291910),(1231,563003284902903825),(1232,132504104681649),(1233,9408839390520346411162),(1234,7674638264415596716168),(1235,572024230469492830),(1236,9187577559523090243768),(1237,136904701427878),(1238,74357239914028594649227462),(1239,1040455223679320279),(1240,98967322140813),(1241,1153058410180960440),(1242,1144046262788087982),(1243,38387490413869084560539692),(1245,495453140528185385),(1246,119989724911358835788398615),(1247,9445746396616225038496),(1248,9445872500154570481824),(1249,69827377872990),(1250,77380144799408473029337248),(1251,9445746394416664912032),(1252,9445746396066469306528),(1254,136904701575352),(1255,9076798001593969074199),(1256,490942942623146004),(1257,1153054011731746992),(1258,1126004373065261234),(1259,73751411801025942693945478),(1260,1108012517093662791),(1262,1153060609606951100),(1263,1108012517093875847),(1264,9445881518900173889726),(1265,1022420481855627428),(1266,140203236073607),(1267,1022418282630906004),(1268,9408852906269715513494),(1269,9372026932528314458153),(1270,8301827554674377605256),(1272,1040450275138142343),(1273,4685981960860727042096),(1274,8117414159882596286597),(1275,131951059410985),(1276,1071978770998018193),(1277,1148550411634352305),(1279,139101174472878),(1280,135255904018630),(1281,69827377872958),(1282,140754200305848),(1284,37783101318059662709923844),(1286,9445881518899099713708),(1287,53332421550148),(1288,572010485097603104),(1289,1148557009375387838),(1290,1153061709319692478),(1291,9445881522747390746814),(1292,617050326775963684),(1293,468430992672604201),(1294,7969930302377627287687),(1295,9408979025203169960124),(1296,1148536666665402575),(1297,122609976590540),(1298,14967038156),(1299,8523227183),(1300,27490542338055),(1301,936845490254913669),(1303,121501739794452),(1305,9445881489759759892640),(1306,4685981958661636636742),(1307,8043699247229109936261),(1308,6494033124651959386247),(1309,508960089911697440),(1310,4685981960860727042128),(1311,2361457992901419450412),(1312,4648867771589467684908),(1313,4648867771589669011500),(1315,68725651243067),(1316,9408965508355497582782),(1317,14429642884),(1318,69827176046639),(1319,52507082006564404880493013468774170647),(1321,1148550409084174512),(1322,1108007568553975958),(1323,9408979023553701462238),(1324,9408979020803647135934),(1325,4685941425713019625513),(1327,27491079413798),(1328,68725651152941),(1329,68725651284027),(1330,1004420927289540672),(1331,468430992672219143),(1332,9408974517205159870566),(1333,1135029716073300092),(1335,9445881516150924902576),(1336,69825297104955),(1337,119688342177844645083955253),(1338,1157494381789184064),(1339,9445881516150925017278),(1340,15973802199),(1341,140203907670231),(1342,4685909891720273322016),(1343,468396903785209861),(1344,5172638446277990141194655717916862),(1345,972895727079120967),(1346,972895723387936791),(1347,572024229395554366),(1348,69826370846779),(1349,77380661434359820882550991),(1350,9408979022454189686972),(1352,68725181653069),(1353,15053115190025522962517),(1354,15053047628335000698926),(1357,9408947493957323702462),(1358,50583642480708),(1359,16980353230),(1360,9335151509363248971948),(1361,9408947495606255362220),(1362,16175022289),(1363,1153060609002537147),(1364,9408961006405741690977),(1365,77380661402831873436410028),(1366,1824027674583752780),(1367,1783495277937418316),(1368,1121517267924459668),(1369,549493036112207895),(1370,1139547611097309365),(1371,1153060609606459485),(1372,7423673909982550660257605573017646),(1373,74357461301979076122427542),(1374,119861197504711),(1375,73752592523266994566766726),(1376,562985690770808864),(1377,1108004270019068111),(1378,972891332254245000),(1379,9076838540037124849798),(1380,72543814291113554859917448),(1381,118761216065669),(1383,633902378359595187678180262094),(1384,8523395679932774531204),(1385,8117490733720645304465),(1386,9445881521099734130863),(1387,1148554810553671896),(1388,1144046262788169902),(1389,1468220762757849127),(1390,4132561606656395673604),(1391,277331515423093440838376136765),(1392,56629211316271),(1393,56628204453895),(1394,130300517253180),(1395,42374132388109497791028127430919815206),(1396,563017030878896181),(1397,76473782548133020070199364),(1398,9445746397715736682656),(1399,1153045214162182304),(1400,76473782561672966145056988),(1401,5071211541165059919798140304507026),(1402,13154680941),(1403,1153054009718317232),(1404,9445872513900344737965),(1405,9408979019154983493822),(1406,4169450606599229276177),(1407,572019281996005438),(1408,140204712665279),(1410,107761266991175),(1411,7674638263316085088392),(1412,16577495204),(1413,9003002020299101733012),(1414,1099010815397634221),(1416,5132053810961823121390707389276308),(1417,134156258173092),(1418,92918531563652),(1419,136905037242564),(1420,9187518948946930737212),(1421,123709823819924),(1422,1139547611433148600),(1423,140204712829121),(1424,797199263834407016),(1425,136905171460193),(1426,14765711573),(1427,16711868600),(1429,1148557009912316094),(1430,123709823819986),(1431,1153054011597529264),(1432,12147925126),(1433,563000535318634528),(1434,9445818456959444779168),(1435,9445818456959444770976),(1436,132506252402881),(1437,9224480056519031406770),(1438,1126036811544150194),(1439,9187469459386929922181),(1440,67076786634805),(1443,9445818456959444811991),(1444,139102516822164),(1445,1108016365720846543),(1446,140203236540623),(1448,9445881521099398504670),(1450,1153060609606951132),(1452,9445881516150522241214),(1453,8523368657784919343254),(1454,1067452079008948356),(1455,139104060448961),(1456,106115020169364),(1457,1153061708312993982),(1458,1153061708514320574),(1459,140204712665261),(1460,2140029502325107499012),(1462,15503892644),(1463,15839436964),(1465,137995286626354),(1466,69823350931504),(1467,1121518367436087446),(1468,1153058410180960472),(1469,9002984002601856114836),(1470,436884902143926289),(1471,140204444623064),(1472,69827377741889),(1473,9445746397716005126337),(1475,1121523315976626344),(1476,9076798001593970114695),(1477,1121530463808921815),(1478,1139544862318411940),(1479,140754200355032),(1480,1153045214564942040),(1481,1148555910400819431),(1482,9003074081739819655349),(1483,572024230469492801),(1484,572025879736934465),(1485,572025878663061569),(1486,1085486271345229960),(1487,118761685901447),(1488,15101255815),(1489,8302034753247350726816),(1490,572025879736934462),(1494,9445818463005819019433),(1495,81919455436868),(1496,9445818463005818888367),(1497,9003002018649833898131),(1498,1148557009375518910),(1499,118761551200403),(1500,134155922342052),(1501,8302025743848535875744),(1502,130857387614374),(1503,1013431976446263501),(1504,69823350874134),(1505,1135039063399170237),(1506,9224385468831423414426),(1507,1139547611433017560),(1509,562985691106394148),(1510,136904701567144),(1511,7674768869354546274440),(1512,1153058410314866869),(1514,140204713058485),(1515,1153061708514320560),(1516,1153054011597381808),(1517,134156258173124),(1518,134156258173141),(1519,9445818463005751771311),(1521,9076798003793396162710),(1522,950367285595668612),(1523,5132068673496107718019775329861680),(1524,436884902009765905),(1526,140204713058524),(1527,9335065929974743187652),(1528,136905708282040),(1529,9335178535360133562461),(1530,617050326775963686),(1531,51682885287958),(1533,846779546632364201),(1534,77380587593334832286630057),(1535,1148548762367180998),(1536,2535603286540910613948541442342918),(1538,4685878361574743728172),(1539,887308094182588581),(1540,1842018980395655174),(1541,563003285440069692),(1542,123709689569486),(1543,15101280465),(1544,77380587633871626241040558),(1545,418881499220639797),(1546,1153060608667312321),(1548,215419098104922177101034045444),(1549,563000534983090213),(1550,563000534513369133),(1551,47834259144711),(1553,572010484829167638),(1554,81919790997589),(1555,121504558719036),(1556,3006791),(1557,139103388999853),(1558,14430150804),(1559,140204444229813),(1560,626473226744648405331644784657),(1561,9076874571584802177199),(1562,1121531561575383221),(1563,9261373532570748764310),(1564,631423777755100336306609701014),(1565,4686036006804967399511),(1566,572025879535558743),(1567,563012080190726176),(1568,572024229395619905),(1569,563003285574426644),(1570,117270416693082401068769324),(1572,106115422920873),(1573,120960574963860),(1574,1148550409084076093),(1575,1108012517094137991),(1576,140204444393665),(1577,1148554810352263394),(1580,1148557009979580604),(1581,9445881522748867125436),(1582,1153060609606721597),(1583,9261364524271848161428),(1584,7674633757517434462344),(1585,37480131907821365780660300),(1586,9445872513900345131213),(1588,1153054011731607661),(1589,1837521980522930254),(1591,9408979023553500029150),(1592,140754468692149),(1593,1153060606586691772),(1594,4094124070),(1595,468430989384081446),(1596,9445746396616225063105),(1598,9408839397120100843670),(1601,5838782483),(1602,13503584176538181550119),(1605,1747425245675167748),(1606,1148544911861473446),(1608,391841756427231236),(1609,9408852905719624155286),(1610,9445818456959444689056),(1612,307043285955930541509908742220),(1613,563017029805154349),(1614,1252047979570151442),(1615,69826371084375),(1617,38386900045993434027507756),(1618,1022438075987951764),(1619,53332622811168),(1620,572025878327337013),(1621,119311306784854),(1622,30829305680793252013326340),(1623,191870819483724),(1624,963887429252333654),(1625,136903760986196),(1626,1085498366040055973),(1627,81073589989720068),(1628,18135842874295424141901830),(1629,468400752277233669),(1630,1153060609002946765),(1632,99517815898244),(1633,140202699604172),(1634,69825901010991),(1635,1153060609002700976),(1636,495453140527923222),(1637,495453140527947798),(1639,1067474069577007252),(1640,38388006877664403509452853),(1641,4686022496006420889679),(1642,1040455773166313607),(1643,234199826416320516),(1644,1783478785128718412),(1645,1022421581635739802),(1646,563003285440184340),(1647,572025878663061566),(1648,9999654948),(1649,3763541157889266212870),(1650,56629010014249),(1651,10133946421),(1652,309519165997544756920166334510),(1653,56628405936150),(1654,468430989316923400),(1655,68723436593172),(1656,4169459613798484017169),(1657,9445881521099197178046),(1658,8191210144476200812679),(1659,999903582089379975),(1660,3763487110841554223108),(1661,9003074081739215569064),(1664,51682885648403),(1665,69825297104934),(1666,4685941425714160476201),(1667,572025876515299376),(1668,161082346160172),(1669,68726725238869),(1670,1112492474403037348),(1671,122604069830694),(1672,90713736257586),(1673,279808000370424894123485380652),(1674,69827377856572),(1675,69826371108929),(1676,4685981958111478079553),(1677,91817744277557),(1678,50583374045252),(1679,2576175538225075449395465706487852),(1680,68723839246372),(1682,572010485164728400),(1683,9445881521099734106305),(1684,810742502202318997),(1685,563003286044237904),(1686,68723436593188),(1687,68725584339012),(1688,200664764760108),(1689,20771459301727517705606335405331169324),(1690,468412297619251205),(1691,4686036006805369921598),(1692,8302034753247350358161),(1693,17531121683047830522052612),(1694,16980304085),(1695,8523726907),(1696,508942496182009897),(1697,68726725271643),(1698,68726724976693),(1699,27203708975711765798461486),(1700,563012080190865453),(1701,108307734503444),(1702,8302034753247149424800),(1703,4575224926977527496773),(1704,69823350931488),(1706,4612235519711716900941),(1707,563017029469773901),(1708,554003234286264358),(1709,4685981958661636603942),(1710,4575080794195117850668),(1711,1787976882365546500),(1712,1783461190794854444),(1713,57181517570055),(1715,292768064666509353),(1716,563017030140862524),(1717,4169432579004164341805),(1719,14647097629632178044934),(1725,1842020077893992452),(1726,9408979023552627589310),(1728,463918595878076423),(1729,4612194982365254754352),(1731,572025878461669447),(1732,572025877991931983),(1733,1567320846489067599),(1734,98531217857769513719308294),(1736,68725584339004),(1740,68726725025851),(1743,137997233012830),(1744,626471413061253009550160543838),(1749,69827176546369),(1753,3136315798696392441860),(1755,139103322226881),(1757,1085491219751551172),(1760,1148541615004565708),(1761,137997232881729),(1762,15053115172981817532478),(1763,46732801286149),(1764,572019281391763503),(1768,8523595835),(1769,314454301358410541687518576644),(1770,7305658333200229924999),(1772,140203907670214),(1774,1639378441399410732),(1775,1783494178157273166),(1779,1148538864211968124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596368,get4 s2596368 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596368 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ae00384bb0f91 0x18c03c820913d9 0x12ec002831c8a33 0xb6428484c1097e) (w 0x67c5ba431d800e 0x155e31882a30caa 0x19465d285811a65 0x89c0de894d04b1)) (q (w 0x1e0405185dd1946 0x106430781350ca2 0x12ec03283fd0032 0x142454986d51406) (w 0x1d7418e80cf05b2 0x130425f86311aae 0x1c7600380410aae 0x4d428a850b0f95))) (q (q (w 0x107418d86510c1e 0x280c2ab871d10ae 0x1941fe86311aae 0x1c16c84c10976) (w 0x28f43e545578082 0x1454435850b0f9a 0xdcc1be8385026a 0x182c18d80190daa)) (q (w 0x16c2f3828e8ca3 0xde4006807f0682 0x3c07780e301be 0x324408a82cb06f6) (w 0x194420c847d0eb6 0x194179866d07fa 0x130425f84bb0966 0x32c16c850903d6)))) (q (q (q (w 0x155c3e88007019e 0x1f2a328c041063a 0x141c28587cd146a 0xc6c09a851510d6) (w 0x1f443058651083a 0xff418e84350aae 0x155e00380650082 0x14a4296866f1565)) (q (w 0x1454283850b0f96 0xc7421a860f026a 0x155c058841d0636 0x1c032804107fa) (w 0x1063e0804102a2 0xbf2032c2d51405 0x353a18ec6770386 0x1c25d84c1097e))) (q (q (w 0x2d43658dde8aaf 0x194620e84190166 0x1334337c4d706f1 0x1dde1ef85a48e3b) (w 0x1d5c2ee85250675 0x9a4133871b0ce2 0xe762608435073a 0x289c0e380730601)) (q (w 0xa7c3be407385b2 0x154039c0730dd6 0xdfc1c587050db2 0x1d6c36586c70da2) (w 0xb6420e8651016a 0x3344609438b8452 0x130425f838b0aae 0x2341ce843b019a))))) (q (q (q (q (w 0x10400280070452 0x3344600438b87fa 0x19ea21ac2290c62 0x3712130c91504c2) (w 0x1b54365872305be 0x155e33e801b0342 0x105c1c18c130482 0x1b566db87d08ce3)) (q (w 0xe2c06687c3086a 0x12cc260839d0876 0x2341148007000a 0xe2e275804107fa) (w 0xe764e183ad0ca1 0x1c7221ac4cd06f1 0x1f443ad8db706f6 0x1dcc1b8839d1b16))) (q (q (w 0x8a420e81470eb2 0x21bc27583fd011a 0x20ec3e180cd0ce2 0x8a41c5886f02a2) (w 0x10400383fd011a 0x155a0f5c1eb06e3 0x1074120823f0706 0x674045438b8452)) (q (w 0x68c11e41a7834e 0x13dc391810b034e 0xe941da82df05ba 0x8a42428c6b1b8a) (w 0x1543e4870510de 0x51c36586c70db2 0x20ec066838b016a 0xdc40f5886f02a2)))) (q (q (q (w 0x1c1fe808d000a 0xb6403941a38082 0x1b543e140738452 0xe1c1be80730f92) (w 0x1304549837300aa 0x1425984bb097e 0x1b440a38419000e 0x1b1c36c86cb0e0a)) (q (w 0x106c059808d016a 0x1602083fd0346 0x20e447282dd14e5 0x69e1cf837880e7) (w 0xb1426b84cd01ee 0x1f446db84a916be 0x7e405887c90f86 0x1d34002815100e6))) (q (q (w 0x2cc05a81470d96 0x2340d184190836 0x16020800707fa 0x14e2003c9a10629) (w 0x19240164041936a 0x33c207bc51300e7 0x6a451f41518406 0x4020f5c1cd0347)) (q (w 0x12ec57f41f98b42 0xe76098823686e3 0x14e206bc03b01ad 0x137c1bc43a58b1e) (w 0x155e10187ba876b 0x28e2328c0050f9d 0x15ac0cb405780ae 0x1b560e981028ce3)))))) (q (q (q (q (q (w 0x2fec4f18237032d 0x6140c481d1056e 0x19dc2b98538846f 0x8de09a82368e3b) (w 0x18a23adc03919f1 0x6f40cb47738c2a 0x15e10a80568efb 0x1e0628883231785)) (q (w 0xa442f58d0d0a2a 0x1e0e09a86051336 0x279c2e0c35d0b81 0x181431481350e7e) (w 0x1704236473f9196 0x14aa236c6050a16 0x33a22e0c579029a 0x25fc39f47998aa6))) (q (q (w 0x121c5cd87d30c26 0x1e0c1fe87d10f92 0x95c2f7873e8fdb 0x1b5a39fc1350c0a) (w 0x1fd403e805b00c2 0x96c4538b148daf 0x121c3fe82bd00fa 0x1e0c39f86d7184a)) (q (w 0x96e32887ed0c0a 0x1b5e0068b310f09 0x1b5a39fc7850019 0x8de11b805b00c2) (w 0x129c1bc425b84b6 0x1f023c1c4970daf 0x17fc463425b84b6 0x1f9616287e48f0b)))) (q (q (q (w 0x16c23f6c1c90ced 0x1a3a42ec5b70752 0x9c43e7486d8b3a 0x188a12dc00504b6) (w 0x7da43cc6130d36 0x2e420fbc4a903c2 0x2aac50648a58952 0x96e12d87c0916f)) (q (w 0x231e2cb861918dd 0x23562af83230a25 0x812482c2ed0e95 0xae448b874b0b26) (w 0xb8a102c5a70c96 0x24c633183130ad6 0xd3a49ac331086d 0xede1b3836b076e))) (q (q (w 0x25be08185a10d1d 0x1cc09b83290a25 0x1e8a039c1370652 0x33c37547a38036) (w 0xa84059822905b2 0x266e150877a92ff 0x96c0ae8bc112fe 0x194434d897f8fa6)) (q (w 0x272e0658bc09373 0x1d6a4dcc9b90fa1 0x10ec41d82690756 0xcdc142475b87fa) (w 0x276e1fe843b066f 0x1d6a142c0cf0509 0x26e43e449ed8452 0x121c0ae83369373))))) (q (q (q (q (w 0xcde12d80b30452 0x25d405a80b313d9 0xcdc4f6c4870542 0xa841fe89750876) (w 0x32c12d89b9090e 0x27f60a0826893df 0x25d41fe83370875 0xa1412d84870542)) (q (w 0x25d4059822902ba 0xcde12d84870542 0x40c06f80750019 0x18c088807301fe) (w 0x1cc4c487ac80e7 0x1f2c59186810d06 0x2c434c87cd066e 0x27bc5cd89750fa6))) (q (q (w 0x96c15089b9090e 0x228a039c7d10ca2 0x120c45143378af6 0x1ad43e146818916) (w 0x26263e480730ca2 0x9a44dcc1c51485 0x281e698855893df 0x1f2a505c0730f85)) (q (w 0x28c63188a2d934e 0x12ec1ea810b12c1 0x33c364870309e6 0x310c05980b51846) (w 0x121c3e687d30976 0x1a744c4807304b6 0x1f443288a0b0d66 0x1c0e176893680e7)))) (q (q (q (w 0x27b249bcd8d09e5 0x15445744961850a 0x27b61f485ce9313 0x140c28284cd0dad) (w 0x282e30089b28daf 0x2cd244cc4611131 0xcc41b24a3588c2 0x218c3114a39809e)) (q (w 0x13ac03980050c02 0x1f0c4bf86510c26 0x13645c8497f8fa2 0x2cc11489da948b) (w 0x1f2c14282a112ea 0x121c11489750166 0x96c150815d0f92 0x25d40598960850b))) (q (q (w 0x146c3e484870452 0x96c150815d050a 0xa163e887c312fe 0xa141398221125d) (w 0x18aa4b0c0730ca2 0x9cc039800510c6 0x1f324bfc651050a 0x12ec30089b31462)) (q (w 0x1944142827300e6 0x1f4a4b0c97f12c2 0x258430086250c26 0x1944142827300e6) (w 0x53c47e40738fa2 0x1d261988748850b 0x11fc06e86f90e19 0x29c14f82990252))))))) (q (q (q (q (q (q (w 0x90420d8003019a 0xff41148283047e 0x1ec04b40a782ba 0x1c6416c826081bb) (w 0xa7c09442618d92 0x106a37cc23f0482 0x192c1fe841d1a9e 0xb4c16b88fc8e33)) (q (w 0x25861018afc91fb 0x1bf2130c15d04c1 0xb4c06d46fd8962 0x12a448b889081b7) (w 0x25fe14b80f49123 0x2f7a4edcdc316a9 0xae615c89170e96 0xae4553874b17b1))) (q (q (w 0xf6433042b98aba 0x28c630385690646 0x1cc32886a70f91 0x294425d87d294a3) (w 0x294632880730d22 0x2d41304a5d9076 0x294452e80cd019e 0xb645288aff04b6)) (q (w 0x1cc32886a50f9a 0x29b618d8bb894a3 0x8a41fe8a510505 0x297406680cf04b6) (w 0x1cc32886a90f86 0x194403986910fa6 0x29760918a6c94a3 0x12ec43188a50f91)))) (q (q (q (w 0x294403980050966 0x12a408a889894db 0x194403987c90f9a 0x2bfc3e5489994a2) (w 0x188c30a82d914e7 0x17fc002889910c6 0x29b452880730ca2 0xae454f89da9133)) (q (w 0x294403987cd0573 0x33c13049db94da 0x29b405980b51846 0xb6457f825b1132) (w 0x2292130ca6d13b6 0xff414148998966 0x308c06680cf0452 0xff40448bc093b7))) (q (q (w 0x22612d822904c2 0x1f2212dc9170cc9 0x2243e942619122 0x22462738a0c8113) (w 0x2ae05580df15e5 0x198c54f856b1121 0x224631e89170cca 0x139c1bc8a9f1461)) (q (w 0x22441778b2b09be 0x224448c6130bfe 0x1ce528865100e6 0x44c044c2e30625) (w 0x5941894a31858a 0x5961628113125e 0x28c2528c1271ba5 0x17fc31285e915f2))))) (q (q (q (q (w 0x33c6c04a31858a 0x5c60f3817094db 0x33c12081271b65 0x21fc11483fd019a) (w 0x12ec41d861f1462 0x18542ff862310c6 0x3fa547c61f0f96 0x15ac1e280ab05c6)) (q (w 0x19943318a9f093a 0x2dcc549c113058a 0x30243b18b230a16 0x10cc20a80cb019e) (w 0x188c431822907fa 0x187c3e586150bfe 0x12ec547883b0472 0x187c2ff862310c6))) (q (q (w 0xde2547c7cb0c2a 0x8f254bc1970b36 0x339416e8a51149e 0x192c25d84390452) (w 0x29b405a86c70e5e 0x1f22397c0b307fa 0xb14397886311b6 0xa0a397c5ff0c3e)) (q (w 0x29b43978c830452 0x21fc547814907fa 0xa3a397c61f1462 0x236e2cd83c5078e) (w 0x7840f180fb1355 0x1f0a07dc5a303ba 0x18f4693472f8e5e 0xf145808688949f)))) (q (q (q (w 0xb144328a9f149e 0x1f4c309863d0bfe 0xf140a5472f8e5e 0x1f0a527c63d0d0e) (w 0x17fc312472f8e5e 0x41c4c64a8f84de 0x1f344a589310f5a 0x18ac4ee847d10c6)) (q (w 0xafc54785e91156 0x17fc30f87c104de 0x11f43d2472f8e5e 0x1cbe39787c29157) (w 0x1f0a07dc8db01f5 0x301a397c72f0d52 0x277436685110586 0x18e450648db8aba))) (q (q (w 0x18e60a582ef056e 0x367a498c11b09fd 0x142c5918a930ae6 0x17fc3548bd10f96) (w 0x26841ad85ce9297 0x15745538c150d9a 0x32c4a585450f9a 0x105431182c51846)) (q (w 0x9cc3df84bb0866 0x1cbc2ff86a90c4a 0x1aa444887d29297 0x65a4a5c7c31296) (w 0x217c430498d93aa 0x1f2a42fc5ff1296 0x236c3e648618c2a 0x9bc139887f0a8a)))))) (q (q (q (q (q (w 0x17ac2f485ff0c3e 0x1aa451848db8d52 0x217c397886111b6 0x16342e6472f8f86) (w 0x2186067843890bf 0x1f3a328c72f0ca1 0x1cb428a48db8e5e 0x1452396c6070a1e)) (q (w 0xde24a5c329027a 0x171c31f8a318b1a 0x301c161821b13ba 0x1574288850f0646) (w 0x15243e686070a16 0x15cc2e34a8f8f7e 0xb44171867b0aca 0x12ec1628113062a))) (q (q (w 0xb8c4ff83149527 0xfc44e988d90b1e 0x88454987c9014a 0x33e41d18ac891b3) (w 0xc5405a817f043e 0x33416281130506 0x2424231883b0662 0x10cc20a84eb0976)) (q (w 0xb8c11483fd183e 0x1f2c547850b073a 0x25743d2417f8472 0xc540bd82071772) (w 0x5fc05282c50c0e 0xe7439783fd05c6 0x8e454788d90a16 0x59432888db0f96)))) (q (q (q (w 0x236c11c87cb151e 0x1c2444541658ca2 0x16646f389ff08e2 0xb940a58afb149e) (w 0x1f4c30c860716ce 0x52e32587cb02ca 0x106c49b8c090eb1 0x2f641bc416587fa)) (q (w 0x143c31f89a10646 0x5fe2c788d082f7 0x5fa172c6071719 0x5ea0bfc9ff1342) (w 0x181c4ee8aa70be2 0x1524416417b8aba 0x166457d44638fc6 0x14e2384cb0113fe))) (q (q (w 0xeb4370472f8b32 0x1efc2a487cc8dc3 0x1fac2a487d48eb3 0x19440bd87588fab) (w 0x5fc3ea48d191b6 0x194446882b3057e 0x6020bfc14b11b6 0x4d41ce88951286)) (q (w 0x221c0c0c50b1892 0x5fc0a5815d0f82 0x9b40c0414b8f96 0x1f742a4882082ff) (w 0x236c3ac86508303 0x69a328c14b0d5a 0x3bc07a8da101c6 0x338c05883a3075a))))) (q (q (q (q (w 0x11f4242847f0716 0x242441d8165019a 0x181c1fe830d011a 0x1f2434b87d30976) (w 0xa0a0a5c14b0d5e 0x4b405880c90136 0xff420a8229183e 0x4dc5dc409b8f82)) (q (w 0x44c04d412d8652 0x142c1ce87c10296 0x5fc3288607025a 0x26e3e582c50ca2) (w 0x1f320a5c17b0f99 0x52e0a5817f8d5a 0x26c46d80050a86 0x17c447a409b858a))) (q (q (w 0x157444f89dd08fa 0x10429e41a78c0e 0xc362b4888a8083 0x1a1c5c3f1198d) (w 0x297444d400785c6 0x26c3e14651917a 0x65c4a1872e8137 0xc8c488472f8c32)) (q (w 0x217e1ef885e8fab 0x65a44fc565032d 0x8444d248d185da 0x23662c68b4a8423) (w 0x1712312c2750c49 0x1e143e948db8b2a 0x6ac2e748f584ea 0x33ec0d885108357)))) (q (q (q (w 0x181c2f485eb13ba 0x245a488c6a50aba 0x181c31e888b15aa 0xbcc31249378aba) (w 0x181c35289110136 0x33ec0d585108c4b 0x18fc24e86688357 0x1d260a08748893b)) (q (w 0x21d2312c6250f9d 0x6e4075487585da 0x25761f080908373 0x13da4c9c6151325) (w 0x1b4438349a5879e 0xcde2be833694bb 0x23d2338c6410ce1 0x319247ac09b05e6))) (q (q (w 0x49411e4a8f8ad2 0x2a6616c8ce49527 0x15cc2ba8b230f95 0x28be51786649557) (w 0x1c6625f84c10e31 0x19ea559c1ff16e9 0x12ec16c8aab9556 0x1c1a564c7cd0136)) (q (w 0x294411e4acd9b92 0xbcc13a862a95e7 0x189456488630136 0x3c3964ac991ea) (w 0x142c20e8db30636 0x218467280cd102e 0x26c1fe82d91076 0x1a9c4ed87190fb6)))))))) (q (q (q (q (q (q (q (w 0x2d43688acc8e33 0x21824edc4bb0166 0x26c1fe89db0976 0xb6404d81ff05fa) (w 0x1c643e687bf0136 0x1c1c0a1891893b7 0xcc45634acd8da2 0x205c21d850b0c2a)) (q (w 0xbe0178a6d019e 0xb640178acd05f9 0x276c40c87db03fe 0x1a9c38c80b50166) (w 0x26c1fe88f51592 0x16c2017c7c10c4a 0x19c433346258352 0x1c1a338c9170cca))) (q (q (w 0x12a4338471983e2 0x23d62bb8d128ce3 0x12c41f5806d0741 0x2fa2258c5690646) (w 0x12c433487bb052e 0x139c2c48a9f0ad2 0x1f3a3ddc6070c7a 0x11e420949db805e)) (q (w 0x17fc50f40ad815a 0x11e622a89ae8827 0x11a24d7c4db18f9 0x1a5454544698c9e) (w 0x268e27389a2943f 0x28d24a9c60f12a5 0x183c4a54a358d62 0xe2e355838a9297)))) (q (q (q (w 0xb22545c607151d 0x150c4f942c989ca 0x2a3e2a38cec93e7 0x1f255dc61d1575) (w 0x181c338407d84da 0x2afe3088abe8ce3 0x24da31dc5ef0c75 0x53463b49378d26)) (q (w 0xb0617582c09593 0x81237ec0630df9 0xb2c45342058d26 0x12bc58848a78c16) (w 0xb2c06282510c16 0x15e0888056959b 0x812160c6a10581 0x1a4444842058596))) (q (q (w 0x17fc35389929123 0x18f455b885695f3 0x215e01787d30d22 0x2ade2ae8b9513b9) (w 0x18fc57dc32306f1 0x157455b88d9162e 0x18542ff86a5163a 0x75c0cb4b038a16)) (q (w 0x235a587c5cf0b8a 0x41c47048d78d4e 0x2c8c58180fb0f9a 0x2be43e48c230196) (w 0xb6433682f30866 0x30ac58740fb8136 0x2a9c1bc85f107be 0xb2c55a8c710cc6))))) (q (q (q (q (w 0x198e2ae86a50bfe 0xa5c17e4aa7805e 0x218c31185e9145e 0x1f2c3e681ff06e2) (w 0x26c16c85ff07fa 0xbc42b80fb154e 0x1f341b887c8945f 0x2a9c51786a70f96)) (q (w 0x215c04d82d901f6 0x1f4a07dc7bf005e 0x190444f43719122 0x215e48b86650cce) (w 0x29a15cc6a50571 0x29e04d8c23019e 0x1cc43785211229 0x2be43e588990136))) (q (q (w 0x26c16c87c90d4e 0xdc40538863014e 0x8da053c7c101f6 0x29e07d80a704e2) (w 0x2aa07dc8790fa5 0x270421a40ab81c6 0x12a408a88a50772 0x29e05387ce846f)) (q (w 0x1a2a1dcc7030e5d 0x10d62c88bd7120a 0x19a2437c5b310ad 0x12c42ab48998be2) (w 0x168a2abc5890f76 0x179c1b4853b077a 0x1361a38157009a 0x11f418d83d90cd1)))) (q (q (q (w 0xf666148584877b 0x1626273859713f1 0xa523ddc013196d 0xde4176823101ce) (w 0x30ac3ea82b7032e 0x182c28582ab169a 0x38c07f40e78c7a 0x227e01e8364852b)) (q (w 0x22961a381591355 0xb6425d8aab0f99 0x1f2404d86630fa6 0x89c1344663805e) (w 0x28be1948366920b 0x1b12331c6630f9d 0x139c31c437d86fa 0x18f46388a8b06f2))) (q (q (w 0x276c34886130c16 0xbbc43646398cc6 0x155c073486d89ce 0x26c31c8bd51052) (w 0x3242073c66313b6 0x48c0b545579976 0x2c42ab890504b2 0x15140a481ff0472)) (q (w 0x155e41487e11046 0x1f86035807b12b9 0x276c30582cb0aad 0x2f54073809b014e) (w 0x39e31c866313b6 0x155e28585971321 0x1402073c0e70f91 0x235c0734639822a)))))) (q (q (q (q (q (w 0x1b54147402f805e 0xbe01787ce81cf 0x153a331c6a516f1 0xae43c687cd15fe) (w 0xb6461180cf1812 0x1f04053802f02ba 0x224403987d30976 0x21da15cc02f0136)) (q (w 0x1f222a7c5ff0c26 0x118411b42b98572 0x29a11bc2b90d4e 0xbc11b82710b06) (w 0x32b448c402f8f9e 0x8de0ca872e814f 0xff445e83bd0835 0x1f6c2a388168573))) (q (q (w 0x160e2a387ca877b 0x151c3ef46d58f7e 0x152440c48778a86 0x151c41348918fb6) (w 0x11fc67148d78fc6 0x10e401b8165090a 0x1d2433d416587fa 0x241625d89091a06)) (q (w 0x1f5424ec49d06f1 0x142c67d81b111b2 0x2576303855d1626 0xde24c8c7d506f1) (w 0x23662f4863f11b2 0x18bc57586e10571 0x223c06682cb0cf6 0xdc2ae860705b2)))) (q (q (q (w 0x26c25d84391212 0x147c68b46e187fa 0x133427f46e18dc2 0xf745dd488f892a) (w 0x276e16c890487bb 0x25740d885e915d5 0xc6c58983fd19f6 0x1574303850b0a1e)) (q (w 0x2bac3ea88d892bb 0x143c18d895d0596 0x157430383fd0a16 0x27401b837c92bb) (w 0x12cc21c843709e6 0x106400c831b07ee 0x235c5f6847d0836 0x141fe895d077a))) (q (q (w 0x5943f4437d805e 0x345c00283ad0a3e 0x25741de84bb1212 0xff404d837d000a) (w 0xb2c5754165805e 0x1b840b243f78636 0x25741de84bb1212 0x26c00283fd06fa)) (q (w 0x16441bc4165805e 0x2fb42e28495094a 0x1aac2ae88d707e2 0x2bc424a8a3086fb) (w 0xc8c1f888d90b8a 0x141be850b0a1e 0x1aac2ae8607005e 0x6c467d437d82ca))))) (q (q (q (q (w 0x4021dec50b1626 0xf1416881070516 0xf1c17e8303032e 0x79c0d681d70b4a) (w 0xef41f8838b0b8a 0x19b4355855d0c0e 0x2ec41c5428b852e 0x69c14582b707e2)) (q (w 0x15740b286ab06fa 0x120b2c09b07fa 0xbc0b281a78eb2 0xa2e1fe89da82cb) (w 0xdf63a588e30e5d 0x2d441768bff09be 0x18f43498bb50b16 0x16964ed87e6877b))) (q (q (w 0x2d022e2c1150ee9 0x106411e876308d2 0xff445e8229028e 0x6f405346e18a36) (w 0x106423e8aa1011a 0x1b8445e80b3016a 0x146c0ae809b07fa 0xc6c5898123073a)) (q (w 0x142c303855d0a1e 0x16943f746e182ca 0x26c1fe83bd0dc2 0x2ff21dec1650a16) (w 0xef4355855d0952 0x51c63543bd82ca 0x11f45f68827106a 0xef41fe88bd0832)))) (q (q (q (w 0x2cc05a8a5c8b4b 0x226c0468ae1047a 0x1b861fe88270452 0x222c3bac29711e5) (w 0x21ac09186e10d26 0x157430385a50636 0xb922d2c09b077a 0x17ac49b46e19a22)) (q (w 0x222c11482970dc2 0x181c2d2881f0d26 0x81444545a58aba 0x181c2d287ef0d26) (w 0x21aa102c1650aba 0xa5c18d82430246 0x181c1fe82b9083a 0x147c21b42b98aba))) (q (q (w 0x14840e48cac8a3f 0xdc16c89190cf6 0xff425d890911f2 0x26c0b2815d000a) (w 0x297437545a5805e 0x2464114808d029a 0x2d42d2881705b2 0x5741fe82b90166)) (q (w 0x26c10283bd02ca 0x340c29089088573 0x1fa43f384bb05b2 0x141fe82050572) (w 0x8161de802f0136 0x1aac1c5820b0ce1 0x1baa102c165040a 0xae616c8229011a))))))) (q (q (q (q (q (q (w 0xb9443585f107ed 0x8140b283fd026a 0x17c42f18664840b 0x342088954877b) (w 0x27943ea8a9f06f2 0xa2c3e98b4d025a 0x142c04d860702ca 0x150c3e5428b8f92)) (q (w 0x14208c7cd07ef 0xa2e01782050516 0x29a2d2c6070ca1 0x1f4c04684a90b8a) (w 0x26c145815d07fa 0x594285839d0a36 0x169405a80b30162 0x26c11b82608137))) (q (q (w 0xe7414584eb0c0e 0x10443e081650a16 0x26e0178205000a 0x59404d8d4b0de9) (w 0xfdc10287cc814f 0x3d428c8070840b 0xa2c08a87130596 0x4d42858913073a)) (q (w 0xff4058841908fa 0x26c05386f50636 0x8140b28607025a 0x21ca017c02f000a) (w 0x12ac1bc409b8d4e 0x102c45840a78932 0x1c24432412d817a 0x1cb401389f482cb)))) (q (q (q (w 0x142c257832509d2 0xc5410687a4840b 0x98653e84f6846f 0xb5417f87190601) (w 0xfde03d81028517 0x12ae24a84a506f1 0x65a28cc12316d9 0x1bc3be41d383a6)) (q (w 0x3bc07a870701c2 0x1be00780c30da2 0x26ca04dc6150135 0xb522d2c2730d52) (w 0x4dc49342d583f6 0x65a328c50b0b8b 0xb5418146718362 0x62c38342d585fe))) (q (q (w 0x2f9a145c28b05aa 0x8fa16ac29705f6 0x1d24441422b8456 0x1c2605e89728dc3) (w 0xa7c121819b0605 0x1cb613989b28e33 0x24a23a4c61512d9 0x31043e9477d8c2a)) (q (w 0x226a3d2c62f0c7a 0x1f0401787c50a32 0x1fbe4e083788fd3 0xcfc4a1856f06f1) (w 0x19d42b985370a72 0x17a431786410c7e 0x12bc3328667077a 0x12ec01787c50c12))))) (q (q (q (q (w 0x210448248278f92 0xe421e48d78976 0x96a46cc0cf04d2 0x96e4b48609095e) (w 0x17a42f8862f0e39 0x2c42508b1a8e3b 0xcac1bc48e38fd2 0x18fc204890c8657)) (q (w 0x49460c48f9895e 0x243622f8662920b 0x96a482c2291209 0x15bc0cb425b8c7a) (w 0x100c21c456f93aa 0x1f1447187c89253 0x1ba405c48e3805e 0x5c11e46e98d8e))) (q (q (w 0x236462e895d8dd2 0x8a416c85090f4a 0x1f143f482f30d82 0x12ec27587c1005e) (w 0x34023d2c7d311c6 0x32c2f34405880a 0x15cc0d988830e26 0x55c02d853b0306)) (q (w 0x3bc07080f5112a 0x8141a38113058a 0x1c24374800f001a 0x2c42578113058a) (w 0x101401787c50fd2 0x1e943e1822911b2 0x1f043e988e30976 0x81608887528367)))) (q (q (q (w 0x173429d83590e9d 0x8f44a1858f0246 0xa5c16182b313fe 0xace3568221104e) (w 0x41c10788ab09e9 0x8f414b83130622 0x1ab415982790a32 0x235c16882d90f86)) (q (w 0x13ac25d81b30452 0xbc3e2860911c6 0x1ba20d9c7c10fa6 0x3c006420f813a) (w 0x18c374804d025a 0x32c067809d0f5a 0x9d416c8bc10f36 0x1df44b686a90f86))) (q (q (w 0x18243e087cd05ce 0x26c3e486150c3e 0x1fa401787c50366 0x1824486404d8fa6) (w 0x6cc026802f0f8a 0x10245a68990809b 0x2c43048b490bee 0x13401787c50fd2)) (q (w 0x9e603a80908367 0xace1c683bb06f1 0x2a52161c0cf1451 0x25743bd43598e52) (w 0x1a2f3c2290b1f 0x199433386410aca 0x12642048426800f 0x2c7c3fc474f8c12)))))) (q (q (q (q (q (w 0x1e9603c88688ea7 0x18242578113000d 0x12bc5f64007858a 0x209e13989228fd3) (w 0xab2434c5f113b9 0xab6304842f0162 0x225628b8d29085d 0x16ca455c4cb16a1)) (q (w 0xbac5b248d789ce 0x207c58f87f491c7 0x248e2b98b62921b 0x166c0ac834b0a81) (w 0x231e26a88c68a83 0x23424aec2dd0e4d 0xcea468cb6511ae 0x149c0e483ad07b2))) (q (q (w 0x19ec4ac82651212 0x237416c80cf1082 0xc9444a40cf8976 0x101416e8af287b3) (w 0xab244ac2290586 0xab65aa85f3064a 0x8f41618a7114a1 0x22561148405112a)) (q (w 0x12bc4a982ad0f81 0x235e0838a32855b 0x16c246ecdc30cc9 0x24264c288a3039a) (w 0x20b24acc2c50fad 0x1ffa3a9c2ad0ea6 0x320c3744969858a 0x25ce11482c30292)))) (q (q (q (w 0x2616162825b0fed 0x5243bd8a7f12e5 0x1f9616587e492e7 0x1ba24c2c9731309) (w 0xbc4c24991880a 0x25a43f28549052e 0xc523a9c9590ea6 0x1a2c08b85731642)) (q (w 0x13d41ea84b30f5e 0x248c2d847af89f2 0x21dc3d788d703ce 0x29c52786190fba) (w 0x222c432855108fa 0x1f7c3eb87e31602 0x182462d40a78c12 0x2bf43de47af8ea6))) (q (q (w 0x8da3dec82d13d6 0x15ac17187bd022e 0x182425786670aa2 0x29c3d784630ffe) (w 0x2252053c2ad0ea6 0x29c4ac82970976 0x18bc51642378fca 0x182402684af0cca)) (q (w 0xde2231c4bb0cda 0x5246ad45418a82 0x5c602781708ea7 0xab43e6895308c5) (w 0x25ca053c237014e 0x96c3f5882110ee 0x20b43ef802f1186 0x1faa11bc2ad052e))))) (q (q (q (q (w 0x8dc25d8953112a 0x8de14b82ad0fbe 0x1f040d989730f95 0x254c14b8549005e) (w 0x199211bc2370f7e 0x8dc30484af1182 0x182425d88dc84b7 0x29c11b825b095e)) (q (w 0x33cc4b98816814f 0xbf42d882d10ae6 0x21542a889530fce 0x18f414b8891005e) (w 0x206440f890d03fe 0x12bc05387db055a 0x17c42f983d8846f 0x18244f985510cc2))) (q (q (w 0xb340d9881704b7 0x1fd40ff823712a6 0x1f6c1568819058a 0x6cc40b4237814e) (w 0x8de257823687b3 0x8dc3048c5b103d 0x24cc3db4463814e 0x19dc0f3820105a2)) (q (w 0x6cc40b857504b6 0x199c332856b0c5e 0x29c40c87db0c12 0x96e2318237055a) (w 0x96a3d7c5751995 0x29c3fa84af12a6 0x15444f983d884b7 0x206412d81ff08c6)))) (q (q (q (w 0xab405382390fb6 0x12bc4a986670fce 0x36a053c237014e 0x8de18182ff03f6) (w 0x35ea12dccaf0921 0x12ec13042ad880a 0x118e131888287b3 0x17241b2812302e1)) (q (w 0x15cc198832510d6 0x318c2018c9f086e 0x98427a84f70796 0x169c2ae8a750976) (w 0x13ac053802f0c96 0x7342c241718f7e 0xdc67145858cea 0x1f4a333c4370872))) (q (q (w 0x1f6e3e187b78d2e 0x2db40918a1906c9 0x16ac3e587dd864a 0x10dc19887cd134e) (w 0x318c2018637193e 0x13dc1e587db04c2 0x5c4017864b09ea 0x5c627580a70f7e)) (q (w 0x5c43e184bb0f6d 0x27e20b8c4eb014e 0xde400682618682 0x23e40898a370e12) (w 0x12cc34b87bd058a 0x79c2b987c30976 0x11f41c485b70b5e 0x29d42d383d109f2))))))))) (q (q (q (q (q (q (q (q (w 0x5c41bd8ca70976 0x1efc27580a70c96 0x15745ee87f682e3 0x1d642d5c6090d5a) (w 0x29c3df81710a8e 0x12ec3a9417189d6 0x13ac0bf80a68c6f 0x13ac3db80a682ff)) (q (w 0x5642f6853c8f6f 0x34389842f068e 0x6cc09e813b018a 0x1f2c384850b16da) (w 0xb1431b83250c12 0x5fc3db81070f7e 0x5663e184af02e2 0x17b420485410019))) (q (q (w 0x1c24062842f0e26 0xafc615894b0cb6 0x142c0d9850f0faa 0x1ab443b8181064a) (w 0x41c27580a70c12 0x151c2d587f882ff 0x5640bf87d70a92 0x56627580a702e2)) (q (w 0xa5c12782430f81 0x17c465286690162 0xc94435850f0246 0x13d423e86090aba) (w 0x1b7402941718f9a 0x5bc0b580130342 0xcc43ee87cb0a4e 0x154401b85b1039a)))) (q (q (q (w 0x100c3348439086e 0xc04631829704fa 0x18f43df81ff12e2 0x169c1ea83cd0d82) (w 0x329c23e83cb02e2 0xbc32584f509ee 0x13ac053861f0c12 0xeba0b8c15905e6)) (q (w 0x2c406282970486 0x48c2f88ca5106e 0x12bc192886b0a1e 0x12ec304864b0aba) (w 0x524642417f8f9a 0x6a43ce816b0b62 0x9f4484875d0342 0xa5c31e889d07a2))) (q (q (w 0x7fc4b886c10602 0x12d43df817f0b4e 0x192c0b884bb0972 0x13ac053861f0c12) (w 0x1f4a0b8c15905e6 0x169c34980cf819e 0x93e436837882ff 0x312c10285ed0812)) (q (w 0xebe258863d095e 0x1f2c4b982f719c9 0xebc06281b30f82 0x1efc3d6817f0d82) (w 0x13ac053861f005e 0x5640b8810905e6 0x314166813e82e3 0x17c465288370186))))) (q (q (q (q (w 0x12bc192886b0a1e 0x312a0bfc6090aba 0xde2124c5fd0492 0x196c12482cd8812) (w 0x6cc3ea850f169a 0x18f4285861916da 0x21dc3608181064a 0x29c30f860902fe)) (q (w 0x5c40ac82f309d6 0x5662ba8c9e814f 0xc0c0b8c19b1971 0x163a0bfc229047a) (w 0x18240178665052e 0x2eb20c0c63d0452 0x3346af42498d5a 0x1d743838236875f))) (q (q (w 0x10be00b8128846f 0x16c22a0cb1f0f85 0x17742918525120e 0x11a42488403086e) (w 0x1ca43b885510f9a 0xa7c3838837151a 0x329c0bf82970532 0xbc325840509ea)) (q (w 0x19b4053815d0c12 0x1f2c5708d630c7a 0x8e40d984af0452 0x1a4c21a417f8a82) (w 0x3761f080dc88d3 0x79c3d6811100c6 0x11a43e685b71862 0x96c1bd838906f2)))) (q (q (q (w 0x18f4017864b09f2 0xe26349886e84b7 0xe243e683d1046d 0x12e425a88f904b6) (w 0x2b84257817f0966 0x8a405386090f96 0x5fe2a082390366 0x1f2c6b186930301)) (q (w 0x60611c81b3095e 0x32c20189351ba9 0x1ca4457800d0282 0x1bc38489151096) (w 0xbdc14c829f05aa 0x6043e685e7052e 0x1824017840500c6 0x1eb4083863d014e))) (q (q (w 0x1f2c5708d630212 0x6cc0bf84af0452 0x792037c5410472 0xde410480790b3a) (w 0x1bf4102814105a2 0x179c0588c830a12 0xe243e682d50ef6 0x1bc25984f111f2)) (q (w 0x1f2c3d68d63095e 0x6cc0bf81070212 0x29c304802f0472 0x2312037c5410c7a) (w 0x1f0425780c50596 0x2b32037c06f014e 0x1a0bfc7c1110e 0x118c57f40078d5a)))))) (q (q (q (q (q (w 0x1c3e68d5b0aea 0x12ec11c804d0f96 0x5740bf806f0fa6 0x2d82026c7c3014e) (w 0x1d5c38d417f818a 0x149c4ed87ca8303 0x340c420867b086e 0x1bc3e984bb05b2)) (q (w 0xc941b2404d809a 0x79602d807c80df 0x27f2102c13516d9 0x8de3918183075e) (w 0x33a003c0070f85 0x1e00385a70fd2 0x1c20882050365 0x1e3e4804d014e))) (q (q (w 0xd82026c40912a9 0x27ca053c36b007e 0x47c69c40cf8336 0xde408a83dc840b) (w 0x2cb43a785f70faa 0x1284304845b064a 0x17b46274007800e 0x143412c425b8bee)) (q (w 0x75e0eb818285ab 0x250c0cb89df1086 0x17bc1198231001a 0x118e0628c4a8713) (w 0x11a635286ad0ff5 0x124626884550889 0x2e3a278c45710f1 0x4244c345238d36)))) (q (q (q (w 0x149e2c68a008a4b 0x11122a0c6b71705 0x158409f458f8bca 0x18260a18d3a8b57) (w 0x56a31bc3850ab1 0x1b7629c85370096 0x2e42157c2af1341 0x1c3f94495892a)) (q (w 0x78417846fd8fe2 0x1c4e6ac867685e3 0x2bb238dcacb0019 0x31ba3a7c455099e) (w 0x132424a47578c36 0x163e2ef858e892b 0x19ea248c61b0921 0x126c02647718af6))) (q (q (w 0x165c1a48bfe809b 0xa8c14d8ca28f3b 0x2ccc53187228f6f 0x186c2688d7c8f7b) (w 0x376402582808faf 0x187419f85268fb7 0x1f7e1528a928fbb 0x11120d0c1a102d5)) (q (w 0x1fca3f1c5ef0bf6 0x1e542ad47e5800a 0x18cc3cc455b8e52 0xa8417e47e78c6a) (w 0x17544c485128fd3 0xa84121823f0246 0xbc00388008fd7 0x210626d8378905b))))) (q (q (q (q (w 0x1ac45bc484389c2 0x14545ae86cc9097 0x18b426148558c02 0x18b626887568987) (w 0x31623abc2d91091 0x129c5d148498c7a 0x2cc05a86f290cb 0xf1c61c46f38452)) (q (w 0x21ae081861b0786 0x106a437c0b31add 0x21e605988778802 0x111c04183c301f9) (w 0x3f624f89be8107 0x14a21e1c5450ea5 0x28123a9c52b15b6 0x13fa441c6b504e6))) (q (q (w 0x124c27f488b8946 0x225608a89949123 0x1544324897f0ca9 0x14dc0ee85a2913b) (w 0x1ac07548c18a7a 0x231630089029187 0x235e1ea82010b6d 0x109a46ec615158d)) (q (w 0xdf45ff48f988be 0x162c2f886430c8a 0x2c2a1bec69f16a2 0xfac1b249078c22) (w 0x239e47389029213 0x9e2486c69b1489 0x121c419427980b2 0x15140ff816a9067)))) (q (q (q (w 0x1acc31149238292 0x24d60708cda9267 0x1fa24acc55f0a1d 0x17b4596496983fe) (w 0x2616256842692e7 0x13ca4c3c4e30655 0xd244d644c7898e 0x184405f49898c3a)) (q (w 0x6a40cf8302817f 0x2fe20580be934f 0x26b61a3805906c9 0x13e427a83a707b5) (w 0x3b416780f49367 0x26fe4f78266859f 0x13ea4e0c4c917c5 0x1faa4eac3e30d62))) (q (q (w 0x2ee24edc8bd0636 0x137419549dd8c02 0x27ae1a18dba93cb 0x3532215c49b0855) (w 0x116443849ef8946 0x27e634f8a6e93e7 0x27f62438a9109f1 0xde22b3c56713d9)) (q (w 0xca448149ed8926 0x116022834e93ff 0x21ca1a7c1e1032d 0x25ce35384a112e6) (w 0x2b42500c0d30019 0x115c5c74a199496 0x2de42f18c529453 0xcf41a18ace945b))))))) (q (q (q (q (q (q (w 0x1344278858f0bc2 0x13c630b84550d36 0x185c518c6b5131d 0x28de19189589467) (w 0x173c2e681b7069d 0x309c280434f8512 0x130e1d584c2948b 0x278630989e10a65)) (q (w 0x1822527c613131d 0x13941604a51845a 0x1df6301877c8583 0x297616e82df147d) (w 0x4024f2c4e313c9 0x18545184a7181c6 0x29f62b989c29463 0x14dc29c804b02ed))) (q (q (w 0x2b605682928097 0x5de4e189d9086d 0xb02149c3e915ed 0x157c5ed42c18c36) (w 0x1004304826893b3 0x1a845a84a8d8bb6 0x7e60fc868e9527 0x2972335c8470cd5)) (q (w 0xf841bc4a5d85b2 0x2a9e2b08bda952b 0x237c19285f71189 0x2bd432c48c588be) (w 0x21162ba88449557 0x25ba533ca6715c5 0x11f44af496f8222 0x18b40fb87d692bf)))) (q (q (q (w 0xd0c2858c3283ef 0x167e2cf85a30c3a 0x1644270861b14ad 0x16162c286788c5b) (w 0x9f432981eb1385 0x7ae318883911ca 0x2a8a3ebc50b19a9 0xd345ad4a578c36)) (q (w 0x102c05e8c4a869b 0x16c1a0806e9547 0x2894190898480df 0xd1422584470bbe) (w 0xc8606a840708a2 0x2132225c4a3065d 0x30b419089858186 0x2ddc054800c8643))) (q (q (w 0x1d404a40498092 0x1e9c1588944812b 0x190c56740a9841a 0x25163508a76841b) (w 0x23ea47cc60311f1 0x18f43448c1103c2 0x2cfc0248ab094ef 0x2df2024c40708a6)) (q (w 0x15d43894ab585b2 0x142c1ce4ad185b2 0x14f41aa89dc873b 0x1854285817902fa) (w 0xa240d681d282f3 0xd561f5827883a7 0x161433e81cd1275 0x18c425f8c9f1072))))) (q (q (q (q (w 0xcb403483a08b0b 0xcb63078b0c80d3 0x3249dc9270019 0x248249dc93b027a) (w 0xbc3e34921881a 0x1ee43d84adb8f8a 0xe864d883a08f63 0xd1c191876f162d)) (q (w 0x1dbe285861513be 0x11be1ff848308dd 0x1ee63068325154d 0x19640e083811145) (w 0x2ccc531830305fe 0x68e13e81a29363 0x60619d81810efd 0x183c09e8cc104a9))) (q (q (w 0x183459d425584a2 0xbf40cf86548eff 0x7344e1419f8546 0x76c0ad4aa79072) (w 0x10e29d83c90086 0x16920edc0e10201 0x17fc33145a58bfe 0x238e35088e28cc7)) (q (w 0x1f52516c6991459 0x9cc46647d58c0e 0x24ce3008932919b 0x27aa4acc60112b1) (w 0x1ab40bd49eb88aa 0x21ae273886a82f7 0x19aa0e9c1d3069d 0xe40c0434f89c2)))) (q (q (q (w 0x2a608e80a88303 0x2ada07dc0fb0f9d 0x15143d7466b8c0e 0x7960f2800c8f5f) (w 0x794005826d0e7d 0x1f2005c1e50176 0x3012005c00b00c2 0x259c0e28a430756)) (q (w 0x101468582a50706 0x106c0668c830a12 0x144c14185510ef6 0x22f460f81230636) (w 0x1f443e082291136 0x2c05883fd005e 0xbc3e8407d85e6 0x193c44e851283cb))) (q (q (w 0x48444d877b0246 0xc6c23e81e50f82 0x1f4017841d0836 0x1f4a03ec3fd0016) (w 0x2d043178631028a 0x10443e081470ec6 0x143e6854307fa 0x2c017807d0fa2)) (q (w 0x1b8a005c0050eb2 0xa8418d84170db6 0x192466782ce80fb 0x9601282ce828b) (w 0xee2141c9db0f85 0x454065819909b2 0xae43ad8cb90fa6 0x1f0c150808d0452)))))) (q (q (q (q (q (w 0x142c14180b3016a 0x7940ae83fd0a36 0x14208800b034e 0x2c423e8cce8017) (w 0x22f420c8571022a 0x1bd4288831b0646 0x1f04285860f026a 0xbc00283fd0822)) (q (w 0x12a005c00b034e 0x1f4c2c589f90c32 0xc6c5d782568097 0x96414b8d14834f) (w 0x12c3e888bd0162 0xc6c1c48551034e 0x1bd4196894b1626 0xfc4017860f026a))) (q (q (w 0x22f2025c50b0016 0x2d020d3c7c1028e 0xbc3e887c10c62 0x1e2c3b2828387fa) (w 0x146c2d3815d0a9a 0xae600580050096 0x1f4c1be8b4d1b81 0x2c28588d50572)) (q (w 0xa0e14187d28573 0xa0c4fc81730501 0x1e2c3b283f10572 0x2c2d3815d0a9a) (w 0x12e025851b000a 0x5ce2af83a111a9 0xdca141c6e70015 0x120c3188d57034e)))) (q (q (q (w 0x2f6a0d3c3fd0832 0x177c68582b98aa2 0x142c28d81770cce 0x2f6a0bbc3fd1b12) (w 0xe0e2ef8b090b56 0x504394819d02d1 0x1b7429c827f037a 0x6f62a885b91a2a)) (q (w 0x32d42b9825f1405 0xe0c0de8513027e 0x15342ee8ce312ce 0x400d80150506) (w 0x11f43c48761001e 0x1c841b9875f123a 0x5dc25984bf021e 0x169c00281a70636))) (q (q (w 0x142c28d800b07e2 0x36243188d570096 0x11f42a0400187fa 0xff425984bf021e) (w 0xbc00087d082ef 0x10e19f80428003 0x69e1f8858d09ae 0x18e20dec32313b1)) (q (w 0x9fe1f88497099a 0x434078808500e1 0x70c18e8301052e 0xb646d5870b0f2e) (w 0xdcc392811501c6 0x2c2d384eb0f86 0x36243188d570a36 0x43c23e846507fa))))) (q (q (q (q (w 0x18c46ab8d8908ca 0x1194333817707fa 0x355c28d800b07e2 0x4361fe8d890c62) (w 0x12cc1bc858d0085 0x146c00583f10cce 0xff46c486311aae 0x342c0d485848087)) (q (w 0x362408680431b22 0xcb44a581bd03ca 0x169c1fe80010c1e 0x12c285851b0016) (w 0x342c56f8a9c8003 0xff41b784831b22 0x2c0d383788087 0x74436e410d8096))) (q (q (w 0x5ca0d3c5c90a72 0xc8c0de860f094e 0x12c00583f1021a 0x1a7c32188aa8097) (w 0x2c000804b0fa6 0x147405189b68003 0x1f0c16c8dab033e 0x18c46ab84cd0a82)) (q (w 0x1424b87d10f96 0x2c1f883fd005e 0x12e3e984650002 0x12c005869f04fd) (w 0x26dc3db8c448097 0x1d7403285810e42 0x43628f89c280cb 0x8843e08d210f85)))) (q (q (q (w 0x5ce46a81350246 0x70e005869f0fa5 0x9fe3e98bd706f1 0x70c025800b0526) (w 0xde426a84348507 0x2c14181730fa6 0x1efc0e181e50096 0x5dc53e89d28097)) (q (w 0x5ce1f886b70442 0x2e0416c819f00c9 0x1f2c3df81730f86 0x18c40218d571b12) (w 0x2c2d383fd0096 0x142c181e50002 0x355c08740018002 0x24b40e885388017))) (q (q (w 0x23ca025c6190be2 0x1961528d15034a 0x1dac3cc848d1215 0x11e457d410f8e42) (w 0x30d20b9c9eb0fba 0x195a0bbc61704e2 0xb20e1c63308ce 0xe3416780f50362)) (q (w 0x297c0b5402d871e 0xa0e19485148363 0xc7630e850b10f9 0xde4481834b0a4d) (w 0x2fc1cd8409001a 0xd2e2858429085a 0x2eca1aac06d06a9 0xd440d3436f817a)))))))) (q (q (q (q (q (q (q (w 0x142c30e8537026a 0x69e3078bdb1626 0x1dca1c1c5210eb5 0x1c401438984e2) (w 0xeac6c343a1805e 0xea41d389c28773 0x7140e6852e8753 0x10d62668890882f)) (q (w 0xdf2233c69b149d 0x524568437d89b2 0x1a6c4c7448d8a8a 0x14764328abc897f) (w 0x2cb228fc0e31789 0x602249c4090926 0x320c28489670a42 0x1e1a066c005019a))) (q (q (w 0x60611086a105d6 0x7e2290c3231211 0x2c5a0fcc64301c6 0x162c4f04395872a) (w 0x137c34445278d32 0x1a8453745418c86 0x16ae24d8c4a8b0b 0x17266258abf1a51)) (q (w 0x3272319c34106d1 0x10041b98c050dee 0x2a9a1ffc5db07fe 0x261461646398976) (w 0x1b6e08a89c68c9f 0x13a2373c6011715 0x1bde2fb8be5003e 0x342a385c4871a39)))) (q (q (q (w 0x1c863ca83730ab2 0x18c448581a30cad 0x113c29a868e8347 0x1c9631e86c28a6b) (w 0x13e239fc11513dd 0xe0432947599362 0x312a3adc48909e6 0x1ca4390476b8816)) (q (w 0x9a44e7852c8ee7 0x1e1e2ed83fb0bae 0xc7a3c4c2d70d9d 0x22bc54e846b0032) (w 0x30fc3de87290e8e 0x1c3c51d84f509f2 0x1c3e16f81a288d7 0x151c52d80f904d5))) (q (q (w 0x242a3a3c2d90292 0x1cfa3dbc57318d2 0xddc10644d989b2 0x147622a851c841b) (w 0x1acc18982af062d 0x6c60a181b0855f 0x18642c5850b0db9 0x1cfe5da880e8627)) (q (w 0x1f023dec3ab0a51 0x13541bc42bf857e 0x1c3e844d58996 0x2246285832c90fb) (w 0x227630c86430d11 0x2e428482d71ac1 0x4a438a87110dda 0x23644c840b9802e))))) (q (q (q (q (w 0x1c5624d897c8ddb 0x1e9c10c82e303b5 0x22ae1178a508433 0x22f625d8d890ccd) (w 0x1acc15d82e3055d 0xabe3e087cd04de 0x1f4215dc617109d 0x216a484c02f1886)) (q (w 0x764338485b8186 0x74c1af8187119a 0x18ac18b83190512 0x61e35982730442) (w 0x237c274802710a9 0x17ac2f6845f064a 0x173c0f0877683a7 0x21520f0c3050b8e))) (q (q (w 0xebc00780b512ae 0x10e416e87df0e46 0x12ec1fe8679198a 0x1f4c3e387d10c62) (w 0x17ac30b89110f96 0x8e44998b8f15ae 0x8a430087bf0d66 0x1c041e9810a8513)) (q (w 0xc1639486cf0f2a 0xff4430886f1885 0x194c6ab8558862f 0x12ec3ef83170f22) (w 0xc5e24382290c62 0x256418489351341 0x238c1bc83230526 0x184c35982eb0a82)))) (q (q (q (w 0x1f4418b87d30a7e 0xa2422c87c715b6 0x61c15787bf082a 0x74c49942898f9a) (w 0x187c14482e70f8a 0x1f340c382af0472 0x74e5778378830f 0x263c2f581ab0abe)) (q (w 0x141423882390c02 0x220c3598a3507e2 0x61c30f87c910c6 0x61e08982af0f9a) (w 0x320d5c9b706b1 0x133428f42899742 0x20e43ad8c04855f 0x29542f780ae8613))) (q (q (w 0x2be06980bd01be 0xcbc2ef8ac31169 0x2234057800d10b6 0x73a057c451080e) (w 0x71c2c0814d1592 0x289c0e7431785be 0xb7c0e38581029a 0x73e14e8a46829b)) (q (w 0x196418cc38515b9 0x174c05a8419183a 0x8a42438d6912ea 0x107c00d8adc87a7) (w 0xa1228fc89b1292 0x8a44288269038a 0x5342bf88a2838b 0x186c26d8be2829b)))))) (q (q (q (q (q (w 0x14fe1a08360850b 0x2522130c59d04c1 0x86c2b3455f8aa2 0x167600087c68437) (w 0x13245a345df8f8a 0x203c00088028993 0x34540d282428bdf 0x1e4c2ac4671854a)) (q (w 0x203a1c0c38107b6 0x20b440643a18742 0x52e162814a87b7 0x33ea2acc4891a3d) (w 0x1ace3e082a115ca 0x20f428881b70371 0x93412580f4836f 0x15c41cd839713ba))) (q (q (w 0x39400641b98c92 0xe6c3b780f3032e 0x277448186490276 0x1064058831b162e) (w 0x121c1fe86011886 0x3964a6850b1296 0x252c126834b162d 0x180430a8b6d064a)) (q (w 0x30f2126c9cd0a16 0xd2e28585330ae6 0x2542299c4590f8d 0x121c359407d80fa) (w 0xa5626f82948d67 0x1dbe35384570929 0x191e32384731679 0x1cb23bbc1551919)))) (q (q (q (w 0x2ab4145472d8d3a 0xd3606a834c8517 0xa23c8c4af1561 0xd2429d4029916a) (w 0x16f456c458d8b1a 0x23740ee803d06d2 0x228a01ec50b1356 0x18141c441dd9522)) (q (w 0x16f625a89288713 0x13f463084d70b45 0x114c21341198232 0x1a3a26bc603080e) (w 0x18542cb84e71726 0x1cb6300872c8f27 0x21d41bc874b0acd 0x149c26f84e705da))) (q (q (w 0x1f32176c7cd1552 0x2fa2176c2ed0d32 0x7ec05c45678406 0x7ec03182368e97) (w 0xc0c16b82d303ce 0x8f400b812305fe 0x1a211bc229047e 0x37c006805d005a)) (q (w 0x51416780ed00ae 0xde2016c4ad00da 0x1fa4168802d0f26 0x8dc083874b009a) (w 0x192c0ae85670f5a 0xbb411e87c50b4e 0x8a411f80b10472 0x1f4c39687c30542))))) (q (q (q (q (w 0x14ec1598368805b 0xb43e0405786ce 0x1f14336845f0712 0x1f4c5cd87c2805b) (w 0x1a61a587d280bb 0x1f12016c02d00b9 0x2e6c3e9405d8e92 0x187c43f82ed01db)) (q (w 0x22cc1b7423782ba 0xa450c800d09ba 0x24640a0834d0b1a 0x32cc2038a2d0fa6) (w 0x1f1430182370f8e 0x1f040ae861f10fe 0x32aa014c5a704e2 0xa43e886630366))) (q (q (w 0xa613887c50c3e 0x1e4409680c30019 0x32cc3e38407069a 0x2862061c7c50366) (w 0x1a3435f865109ca 0x13ac3e287c71966 0x9c401482730186 0x9cc06187d1005a)) (q (w 0x1d2c11e402984e2 0xb643bd822905fa 0x27b2016c7c10542 0x101c4c48ab116f6) (w 0x1dec058802d0f8e 0x1f343e887d30542 0x212c43986a70d36 0x180c01487c908ba)))) (q (q (q (w 0x21fc13887c50f82 0x1740ae86150c3e 0x1f1c39680688053 0x209a016c5a50fa2) (w 0xb430a87c90d6a 0x9c44d487cc805b 0x1d945a0405d8c0a 0x1f4c318854b0f16)) (q (w 0x1f0c3e6807306fa 0x1f040ae851b0c3e 0x1f1c01483fd00ba 0x14e202ec7c9005a) (w 0x940ba83510232 0x2c5c28888c1036e 0x5141ee80ad02f2 0x2734472847d022a))) (q (q (w 0x105430a86010a16 0x1f4c150864b005a 0x118401487c10162 0x1f0415085a70ef6) (w 0x1743e48615097e 0xe2423688ca804b 0x192c30a802500bb 0x1f42012c02d0f86)) (q (w 0xa420a802515b6 0xa8403e8974804b 0x1f60148073890e 0x904056c0350de5) (w 0x8a416c8bc11232 0x51614f83368233 0x105456d861500b9 0x1f43e0405d8052))))))) (q (q (q (q (w 0x1f4401687c300ba 0x94014841515b6 0x245a016c177004b 0x29dc33284410eee) (w 0x1854348863d0a9e 0x234c1bc405d8bfe 0x158c0aa858d00fb 0x17fc3528bfd10ae)) (q (w 0x34444894175804a 0x245c2cd88d306f2 0x19a20bbc50b052e 0x1f416c85690e3a) (w 0x8a40bb85a302aa 0xd2468d89aa80fb 0x1f4c0ba8b2300fa 0x121c3e885ff00ba))) (q (q (w 0xb43e080250052 0x346c3e0405d88fa 0x1f60168025063a 0x115c03e890d0fa5) (w 0x11f4012805d0f92 0x9422b852280bb 0x1f447287d280fb 0x17401687c10542)) (q (w 0x99c056826480fb 0xa844ba80ad8452 0x10cc01687c100ba 0x2da20bac029004a) (w 0x14441cb85710332 0x48c300850b13ba 0xb5c1698527047a 0x32a43e9817505a2)))) (q (q (q (w 0x25d405a807d0f92 0x8a40ae864b0542 0x17401687c10052 0x24841468b2a80bb) (w 0x214a03ec5ff09b6 0x1f41bc8569072a 0x9430a85570e5e 0x2cf203ec39d0a16)) (q (w 0x4620bac641046a 0x1f0421980290246 0xa603e87d3004a 0x103c0ba89430639) (w 0x75c29c4119873a 0x1020bac943032e 0x840ba81951a36 0xa44ee8119001a))) (q (q (w 0x1f5c1ce807d0fa6 0x1f0401286150a16 0x8602e87d1005a 0x246406581411575) (w 0x169c01040299782 0x844f987cc8043 0x86012805d0fa2 0x57430f887f1399)) (w 0x8601284590042 0x9d2012ca310f91 0x117404d89cd049a 0x2d8042)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123703179010133),(2,66527433515093),(3,139102516093015),(4,1040455223477985427),(5,309521885453449596278091169870),(16,16711999657),(18,136904701386848),(20,69823657405496341939363893),(22,1121523315909501120),(23,16979255381),(25,29017724957491957525372972),(30,636377956169786026277132091560),(32,76775866424604137023193254),(33,563011532180086869),(34,1035945575865442447),(36,1121518367771648213),(37,9408970011955728621740),(38,17114554581),(43,8523377665533124329608),(50,69827377405997),(51,7231862348606625349765),(52,9372067512753649885271),(55,959381083732123783),(57,563003285440045109),(65,549710667369788644338594611334),(68,9445602263833815384224),(70,47834259169287),(71,6494042131851214160008),(73,7674638251220450508936),(74,7674638256168252833927),(79,175377205469188),(81,68726054076475),(82,12953329760),(83,118761216049287),(84,990898032773046412),(85,619044377583625476291826188443),(86,387356301359226901),(87,14899929301),(92,26297235922380735474081813),(95,972894630655205523),(97,1139547610426015828),(99,117110136283270),(102,4464503925739771723795),(103,38387859393796452441759781),(107,117657878806665),(109,222105711403052),(110,932341890627543176),(114,41875732781497200263975811794827141205),(115,76774980764686125607600270),(118,1143983031339114561),(123,76171181955672715442585733),(124,999917878961037335),(125,1099002018633072760),(126,9445746394417000456352),(134,38388006931717495716503634),(135,21104030014089462360109902238228889646),(150,139102718173331),(156,101167217877125),(162,2576145827663652890331965334962229),(163,1842020082055028757),(165,16980123760),(166,2576168108166766705421128999256108),(168,4169459613798484156433),(172,572019281995980887),(176,1315111018065862660),(178,9408979022453518598337),(184,148568824826250632569871810566),(185,132506655138007),(189,139104395731132),(191,117110941851817),(192,1148550411634352297),(195,16711688304),(199,140203907137638),(200,220455974060076),(207,563017027993190445),(208,3837197513300155637798),(209,38388006873149258003284014),(211,8892402629997194043573),(213,2576143351783574328584661903982636),(216,468401852191678500),(217,139103724535895),(219,9003029016604541403284),(220,5111783786804079040213526794043552),(222,134156593717453),(225,68725852823612),(226,31131979916104222539661316),(227,3355828239),(229,68726725247027),(231,68725651234869),(233,9445746395516713402528),(237,999903583431557262),(238,309512213788597724866498904108),(239,572025879736934494),(240,633902075796053849197799530681),(242,8322211925),(245,4686035996358868467764),(251,140204712927447),(252,631423777828923345248166854816),(258,1013431976714764433),(262,77380661402831324217852123),(263,378315014492176388),(264,8892267488468502978696),(268,8191223660772641087630),(269,1153054009516892333),(270,1148550408278778001),(277,32989308690452),(292,9335137998563561709737),(294,9298280536464919535797),(295,9408965512753275568303),(296,846777897163456660),(298,846777897163325574),(301,127007754363015),(302,7231862329362822791216),(304,9408839390520346288263),(316,936836693155217543),(319,9445818453109945794686),(320,140203907670182),(321,134155586535557),(322,1148538315999994006),(323,119687825394271211932188705),(324,123709487726724),(325,314470925711986937148620578848),(327,76774980764684476340158606),(328,136905372737720),(329,140753663271088),(330,1148538314254712982),(340,9445881521099398504638),(341,1148555359436914863),(342,1842023930479697924),(343,137454054760658),(344,12953559214),(347,139100905971886),(348,134155922341997),(349,140754200232151),(351,139101174472756),(352,140203907539137),(353,47832111587335),(356,1148557009375387829),(358,117112150016204),(362,73753219640495810817704084),(369,12953575596),(370,139104396001444),(371,14563606612),(376,1144045709878091962),(386,2271899775856991086838983663386657),(388,314474553411792001818159595564),(390,9445881522748867059900),(393,1148550411634196648),(395,572014334193319983),(396,504463086280081412),(398,15503909030),(400,1761493),(405,119861063303365),(406,132506319233197),(407,120960776315013),(423,77380661366789332052598982),(426,112710680453255),(428,33854018585804027250196524),(439,1098999269854716051),(440,16980582526),(441,224306412503116),(448,4132561609405778722832),(449,2129868435642554380353053873291268),(453,139104395993264),(460,113260906021007),(464,1139537163924217958),(466,9076883578784056729766),(468,69827377635407),(471,218258896773124),(472,10625833546546344886305),(473,132504305901737),(474,140202699505868),(475,8486475169086804394118),(476,69827377619015),(478,1153060608063275196),(479,1035950524204638342),(481,572019281996005417),(489,4612190474917672091701),(491,69277554573364),(492,572010484829118496),(493,1139533865389334624),(503,8892253978219376681096),(507,8191286718314249896081),(511,38386567995596757633957932),(514,6308945939),(520,131956831363177),(521,1148557009912176828),(523,468430990793498671),(532,990910679573102740),(533,9002997515050207035540),(535,1315075283132653589),(536,9261364524272049627284),(538,9445746396066469290144),(547,999917878962077846),(549,123709555384453),(550,140202229817479),(561,120960574963893),(563,17114800353),(564,1157564208629350464),(565,309519165554831910197944336416),(567,563001636575420442),(572,127008694296791),(582,572019281995767849),(583,140203907670055),(584,1148541614467727558),(585,15101288661),(586,9445872500154771898583),(590,9335151509362309693628),(597,139103322218702),(600,16980222097),(609,3542202753600629342279),(610,4169432591649823129647),(611,866596112242166784197556568142),(612,9445818456959310586071),(618,140202833862860),(619,1121517267924459716),(620,140202833780944),(628,15168348324),(632,1148554810285105367),(644,5838979091),(649,15839297700),(652,15503892517),(654,8302034752147771941024),(655,309518863138878035657555804180),(656,112713230590088),(658,436884902009708561),(665,16711884886),(666,42374213577181429352227435052864430230),(669,130857387475110),(671,972891882614456455),(672,1153061708849963198),(679,140204713124056),(683,140204444541135),(684,314474553005990655443782287404),(685,4575283464424686731308),(687,1067421837338255380),(694,1099002567651074212),(695,626473226486808366750536974510),(703,572024229798355023),(705,126451958226985),(706,9408924972109620846768),(708,1148544912465641617),(711,1103503968993730758),(718,123709420413013),(719,1144046262788219086),(720,131957436235919),(725,120410819149972),(729,1153061708514443439),(734,53332421566486),(736,508963939410526255),(738,124259109511301),(740,544758000333990621812301799558),(741,77380144857966262831538351),(751,123709421158521),(755,378335357604872198),(759,8486515701484524347494),(772,2140020493476518051844),(786,4169459613796068098093),(787,9335174032858675683512),(789,140754200232120),(790,1148557009375387855),(793,972891882613964935),(795,1639371844329447468),(796,572025878663061551),(797,77077913330979720920457388),(803,9187519001732012531890),(804,138554573168781),(806,1148538865353081036),(807,14430150790),(808,127007888580741),(819,30831076793430702073430092),(821,77380587633869977376202933),(823,123710025187532),(824,572025875709927444),(830,69825297096763),(832,37782363340203724858834988),(837,1153061708313116862),(857,4949467546596772894620516050706497),(866,342311506039324676),(867,213856219611140),(868,216055242866692),(869,218254266122244),(870,136905037201604),(871,213858904293420),(872,222652312633348),(873,3318039),(874,126455112474729),(875,9445746394416664920224),(877,1153045214162190541),(878,9076870067985174610088),(879,3318025),(880,69820151979125755559075862),(881,563009333223759925),(882,67623992074276),(883,136905372737751),(884,378313914779222020),(885,160950945671151469604966121478),(886,3468379745207820918788),(887,3350805),(890,127006747828393),(891,7859263342685864657033),(892,88253983147315782721110020),(894,9335016377178527531072),(895,1747420847360221188),(897,1148539963320828054),(899,1819489987679658030),(900,990909028627644563),(901,563003285574426692),(903,4686035995257477783604),(904,3252517),(905,4685968447862754230310),(906,986405429000274068),(907,3350821),(908,292763115857379348),(909,972891882010067078),(911,216057927548972),(912,123315045791160495952724012),(913,217707194990636),(914,77682892880257378365997248),(915,222105241501740),(916,224854020571180),(917,33852284393686771224117264),(921,140204712845505),(922,9408979020804250976309),(927,77078356138419077612617814),(928,9445872477612233072813),(930,3219781),(931,549710667369640007405794762793),(935,1153045214095073440),(937,98531513050719486512644174),(938,3285319),(939,69826370871318),(940,309514329667076999896604573728),(941,563017030140936269),(942,222657145061452),(943,217709342736460),(944,26643054691),(945,27381252195),(947,3318097),(948,4169450606598088564777),(949,120960574455955),(950,9445872513898734067886),(951,1139547610023682263),(952,572019281391902782),(953,309518862880592093428566048812),(954,12684009508),(956,3318111),(957,4026966036),(958,140754200355029),(959,9224480049370997866674),(960,76171329727817776872530084),(961,15101305038),(962,140204713124024),(963,74357129228999522687541286),(964,1751935993403359276),(972,37783101318059662709833774),(973,508960088569397265),(974,1148544913740849359),(976,77380144799411771899838671),(977,3136216737647807332357),(978,77077913186856835860447377),(979,106115355779217),(980,495453140528414761),(981,69825498669118),(983,572019281995571222),(984,1080969473349263401),(987,77380144722798345056018524),(988,132506655039661),(989,166643082891173894),(990,4058752127208774164559),(1002,16980394189),(1005,140203907670151),(1006,132506655056079),(1007,562979093835259945),(1008,932340241360101512),(1009,999917878962077875),(1010,7896071221203576725568),(1011,4612240023311276949550),(1013,882774250803863572),(1014,572024227046481959),(1015,77380587521267341637304480),(1043,1153058410314866857),(1047,1157494381789249600),(1049,9372080965826292457557),(1050,463924093772251215),(1051,1139548160517644476),(1052,69827377741886),(1053,51682885672982),(1055,563009333223923780),(1056,1148540514956067020),(1057,140202699579596),(1058,4685981958661636407358),(1059,1153061708313116883),(1060,140204713058492),(1062,117107988676740),(1063,140754200477912),(1064,4161183766),(1067,9445872510601608790190),(1068,9408839395470833500310),(1070,508966138500735024),(1071,1153054011261837488),(1073,14563606624),(1074,1013431976446238880),(1075,77380661294670157846200361),(1076,1153060609002856636),(1077,9408807865323961450646),(1078,1148555360443424943),(1079,1787975784867209222),(1080,1139547611097399511),(1082,17114325164),(1083,50583239294995),(1084,50583239565331),(1085,7932847631706153353351),(1086,117106310848599),(1088,1121520016703504534),(1090,118210855846020),(1091,101716972797992),(1092,139102651064525),(1093,9445746397715736731808),(1094,122060287959175),(1095,9445872500154771898528),(1096,132506654777517),(1097,387322213545590788),(1098,123709823836368),(1099,118761551667348),(1100,9335151509363719110844),(1101,3557064724),(1102,9445881510652762874046),(1103,936857587298918535),(1104,139104663568468),(1105,3320765255823988736044),(1106,136904701239431),(1107,139100570427539),(1108,8523287566048020906046),(1109,229707773003489284),(1110,1153060609606779061),(1111,1837530776884428881),(1112,1139529467276443796),(1114,14832804046),(1115,9445881518900375175340),(1116,9445872508950931939516),(1117,139104395829441),(1118,314474552673922236670552981580),(1119,1108004270019068039),(1120,76775866424604137023455430),(1121,6936754982421592703121),(1122,9298280541412520460436),(1123,1148557008704381135),(1124,138544975421525),(1127,140199880671404),(1128,1153061708514320556),(1129,16980336855),(1130,16174915748),(1131,4169450606599229218833),(1132,51682885386247),(1133,9445818463005819134127),(1135,118761551708308),(1136,508942496181854240),(1138,69827377725500),(1139,9298258023415256064196),(1140,134155586904269),(1141,1085498366040318128),(1142,1085498365838753873),(1143,69823350849574),(1144,136905708208312),(1145,4026966052),(1146,34156250045217882449068076),(1147,33854018585810625662386222),(1148,1121517267790217412),(1149,9445881522749001547998),(1150,2398360480549229871108),(1151,1153054011731607725),(1152,134155586084933),(1153,9298258023415256023236),(1154,215419098215602639894023913476),(1155,8117553797861740028052),(1156,53332153114644),(1157,69827377856604),(1159,14429888659),(1161,139103389196452),(1162,4161183782),(1163,16980091054),(1164,69823350874150),(1165,7121298997547969544253),(1166,405366852517666820),(1167,9003029029242213408818),(1168,76473634987712128990503090),(1169,508963387104108580),(1170,12818202662),(1171,124259109470341),(1173,4612194960922965778464),(1175,140750441873584),(1176,9445746397716005191873),(1177,1121531563320475841),(1179,140204713099505),(1180,572010484829167686),(1181,1017930625921990790),(1182,563017029335531597),(1183,4132561614353581309996),(1184,81919790981188),(1186,9408924972110560370878),(1187,495453140528119846),(1188,563009333223923732),(1189,15168086149),(1190,12685058222),(1191,68725651431484),(1192,563000536661000252),(1193,140754468642997),(1194,140202498285778),(1197,999903581619536019),(1198,1819524072674279468),(1199,122610378350624),(1200,4169450606599229415441),(1201,9408965512754617868478),(1202,1148553160883396798),(1203,47834460635158),(1204,4612194960923569856553),(1205,3557081110),(1206,136905708183736),(1207,5172633493308612027649046307061905),(1208,508942496047636512),(1209,139104932864213),(1210,563000534983155732),(1211,10133848102),(1212,1112523263144820949),(1213,1148553160883421371),(1215,990879888884990013),(1216,563017031214342189),(1217,4649007398023202455628),(1218,14295408774),(1219,1004422578101199045),(1221,4612194978517299503121),(1222,9224227824150016016556),(1223,140754200477921),(1224,3468379745205874638852),(1225,1153058410180960481),(1226,1013430876867526816),(1227,972891881876004997),(1228,1153054011731583152),(1229,68723839246356),(1230,495453140528291910),(1231,563003284902903825),(1232,132504104681649),(1233,1148531716178313370),(1234,436900846203306001),(1235,59927746158624),(1238,1040445876286398599),(1239,1148538315932745878),(1241,101553901355201108105232400),(1242,1144046262788087982),(1243,38387490413869084560539692),(1244,4648867771589668995111),(1245,495453140528185385),(1246,119989724911358835788398615),(1247,4648867770489419169814),(1248,9076811514592278274198),(1249,69827377872990),(1250,77380144799408473029337248),(1252,9445746396066469306528),(1253,83021651255349),(1254,136904701575352),(1256,490942942623146004),(1258,75264524615086170844102863),(1259,73751411801025942693945478),(1262,136904701411492),(1263,1108012517093875847),(1265,1022420481855627428),(1266,122609976647877),(1267,1022418282630906004),(1268,9408852906269715513494),(1272,1040450275138142343),(1273,139104932995287),(1274,8117414159882596286597),(1275,131951059410985),(1276,9408924972110761820336),(1277,1148550411634352305),(1278,563003285440143392),(1279,9298258023415256023173),(1280,118207634522244),(1281,69827377872958),(1282,140754200305848),(1283,4132561606655657492524),(1284,37783101318059662709923844),(1285,140754200355000),(1286,9445881518899099713708),(1287,53332421550148),(1288,572010485097603104),(1289,1148557009375387838),(1290,1153061709319692478),(1291,9445881522747390746814),(1293,468430992672604201),(1294,7969930302377627287687),(1295,9408979023553701355727),(1296,1148536666665402575),(1297,122609976590540),(1298,14967038156),(1300,1153058409308496087),(1301,936845490254913669),(1303,118760544469125),(1305,136904298913985),(1307,134156593676493),(1308,114362363207689),(1309,508960089911697440),(1310,4685981960860727042128),(1311,2361457992901419450412),(1312,4648867771589467684908),(1313,4648867771589669011500),(1314,633893310382759229058416877628),(1316,9408965508355497582782),(1317,14429642884),(1318,69827176046639),(1321,1148550409084174512),(1323,9408924967162288283820),(1324,9408979020803647135934),(1325,4685941425713019625513),(1326,571991791386394668),(1328,68725651152941),(1329,68725651284027),(1330,1004420927289540672),(1331,468430992672440327),(1332,9408974517205159870566),(1333,1135029716073300092),(1334,56630687973383),(1336,999919526551486606),(1337,1035897740867649598),(1338,1157494381789184064),(1339,77380661434359821083853020),(1340,15973802199),(1341,140203907670231),(1343,468396903785209861),(1344,5172638446277990141194655717916862),(1345,972895727079120967),(1346,972895723387936791),(1347,572024229395554366),(1348,69826370846779),(1349,140754468946125),(1350,25692736087560076143017988),(1351,544992182982221832),(1352,68725181653069),(1353,9408965510005369061569),(1354,119860794851473),(1355,8818584118607547416748),(1356,572013781887393833),(1357,9408947493957323702462),(1359,16980353230),(1360,9335151509363248971948),(1361,14765695123),(1362,16175022289),(1365,882795695307456572),(1366,1824027674583752780),(1367,1783495277937418316),(1369,572019279445590057),(1370,572010483352412177),(1372,7423673909982550660257605573017646),(1374,119861197504711),(1376,562985690770808864),(1378,972891332254245000),(1379,9076838540037124849798),(1380,57181517258799),(1381,118761216065669),(1382,139102516609205),(1383,633902378359595187678180262094),(1385,8117490733720645304465),(1386,9445881521099734130863),(1387,1148554810553671896),(1389,16980295892),(1392,56629211316271),(1395,42374132388109497791028127430919815206),(1396,563017030878896181),(1399,1153045214162182304),(1406,4169450606599229276177),(1407,572019281996005438),(1410,107761266991175),(1411,7674638263316085088392),(1412,16577495204),(1419,136905037242564),(1420,9187518948946930737212),(1421,123709823819924),(1423,140204712829121),(1425,136905171460193),(1426,14765711573),(1427,16711868600),(1431,1153054011597529264),(1432,12147925126),(1433,563000535318634528),(1435,9445818456959444770976),(1436,132506252402881),(1438,1126036811544150194),(1443,9445818456959444811991),(1446,140203236540623),(1448,9445881521099398504670),(1450,1153060609606951132),(1452,9445881516150522241214),(1460,2140029502325107499012),(1462,15503892644),(1463,15839436964),(1466,69823350931504),(1468,1153058410180960472),(1470,436884902143926289),(1471,140204444623064),(1475,1121523315976626344),(1476,9076798001593970114695),(1477,1121530463808921815),(1479,140754200355032),(1483,572024230469492801),(1484,572025879736934465),(1485,572025878663061569),(1486,1085486271345229960),(1487,118761685901447),(1488,15101255815),(1490,572025879736934462),(1498,1148557009375518910),(1499,118761551200403),(1502,130857387614374),(1503,1013431976446263501),(1505,1135039063399170237),(1507,1139547611433017560),(1509,562985691106394148),(1510,136904701567144),(1511,7674768869354546274440),(1512,1153058410314866869),(1514,140204713058485),(1515,1153061708514320560),(1517,134156258173124),(1522,950367285595668612),(1526,140204713058524),(1527,9335065929974743187652),(1528,136905708282040),(1529,9335178535360133562461),(1530,617050326775963686),(1531,51682885287958),(1538,4685878361574743728172),(1540,1842018980395655174),(1541,563003285440069692),(1542,123709689569486),(1543,15101280465),(1549,563000534983090213),(1550,563000534513369133),(1551,47834259144711),(1557,139103388999853),(1559,140204444229813),(1560,626473226744648405331644784657),(1563,9261373532570748764310),(1564,631423777755100336306609701014),(1565,4686036006804967399511),(1566,572025879535558743),(1573,120960574963860),(1574,1148550409084076093),(1576,140204444393665),(1577,1148554810352263394),(1583,9261364524271848161428),(1593,1153060606586691772),(1594,4094124070),(1596,9445746396616225063105),(1601,5838782483),(1605,1747425245675167748),(1608,391841756427231236),(1609,9408852905719624155286),(1610,9445818456959444689056),(1612,307043285955930541509908742220),(1613,563017029805154349),(1614,1252047979570151442),(1615,69826371084375),(1618,1022438075987951764),(1620,572025878327337013),(1624,963887429252333654),(1625,136903760986196),(1627,81073589989720068),(1628,18135842874295424141901830),(1629,468400752277233669),(1630,1153060609002946765),(1633,140202699604172),(1634,69825901010991),(1636,495453140527923222),(1637,495453140527947798),(1641,4686022496006420889679),(1643,234199826416320516),(1644,1783478785128718412),(1646,563003285440184340),(1647,572025878663061566),(1648,9999654948),(1650,56629010014249),(1651,10133946421),(1653,56628405936150),(1655,68723436593172),(1656,4169459613798484017169),(1657,9445881521099197178046),(1658,8191210144476200812679),(1659,999903582089379975),(1666,4685941425714160476201),(1667,572025876515299376),(1668,161082346160172),(1669,68726725238869),(1670,1112492474403037348),(1671,122604069830694),(1674,69827377856572),(1676,4685981958111478079553),(1680,68723839246372),(1682,572010485164728400),(1685,563003286044237904),(1686,68723436593188),(1687,68725584339012),(1690,468412297619251205),(1691,4686036006805369921598),(1694,16980304085),(1695,8523726907),(1696,508942496182009897),(1697,68726725271643),(1698,68726724976693),(1699,27203708975711765798461486),(1700,563012080190865453),(1704,69823350931488),(1706,4612235519711716900941),(1707,563017029469773901),(1708,554003234286264358),(1710,4575080794195117850668),(1713,57181517570055),(1715,292768064666509353),(1716,563017030140862524),(1717,4169432579004164341805),(1729,4612194982365254754352),(1732,572025877991931983),(1736,68725584339004),(1740,68726725025851),(1749,69827176546369),(1763,46732801286149),(1768,8523595835),(1772,140203907670214),(1774,1639378441399410732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596368 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185436e89b50079 0x13f201ecb8f0a16 0xd44077837908ee 0x2c5c19f87830646) (w 0x22940dc8b31158e 0x8430a803d0326 0x11844e685a70a16 0xa5c3e4866d022a)) (q (w 0x1f0c3e882a10f82 0x1a6c4c9403d804a 0x18043e4803d0fa6 0x118455980fa807b) (w 0x1efc3e1861f007a 0x180401287c90042 0x1f343588992807b 0xf63e48601007a))) (q (q (w 0x17613388ab04d5 0xb456d86a71451 0x9601287c9007a 0x18543548bd10365) (w 0xb42998b78805b 0xb63e185ff0d52 0x11645c385e316f1 0x3cc31780aa807b)) (q (w 0x1544324839b0ca6 0xa5c18d8b171206 0x169c0588b190832 0x142c30083fd090e) (w 0x18545e8803d0f8e 0x1f443e181870042 0x943be87c5005a 0x1f1401e87c71212)))) (q (q (q (w 0xf601280210efa 0x1f0c01e869d00d1 0xb6012802d0fa2 0x840168bcd0f8d) (w 0x41c0db86b2805b 0x121c4ba89710162 0x187c4b682e70156 0x142c30087bf0c2a)) (q (w 0x1afc33f89cd0542 0x8411c82751416 0x169c325802d05e6 0xf60128b2309d6) (w 0x392034c45f0499 0x192c03487c50b4e 0x3b40128b230b32 0xb4012803d0f82))) (q (q (w 0x1024215403d8f8e 0x1f619f858880d3 0xb42858c5301d9 0x1f1c01e87cd004a) (w 0x26e4ef89f0807b 0xf60108bcd0079 0x104c118864706f1 0x30ac15b876d032e)) (q (w 0x1a443c2859904ea 0x142c59185570c7a 0xbcc01280210fa2 0xa3a055c03d005a) (w 0xf1c1e2843f0222 0x10841bc8adb0b36 0x110c08240e588e6 0x230456d84dd08ea))))) (q (q (q (q (w 0x166c0f1842506f2 0x914178819713ba 0x1eb40728b3d0462 0x2e3c16c86150f36) (w 0x142c33587cd1856 0x1f4450582f304ea 0x8401687d3007a 0x1f4445680251646)) (q (w 0x845058275007a 0x2a5a072c02d05e6 0x2c8c072863f0c82 0x282c13a8c2b004a) (w 0x1f4401682f30042 0x31ca072c50b007a 0x15a44898b170496 0x84505827501ca))) (q (q (w 0xf43e8802d05e6 0x142c3ea402d8a16 0x19a2072c03d0fa2 0x1264204877f048e) (w 0x2f3456d40ed8c7e 0x3ce01e87d10042 0xde42cd84af1541 0x10540618c2b01da)) (q (w 0x1f4430a850d01e6 0x2c8c2858601007a 0x13a456d40c3804a 0x1f4428580c3179a) (w 0x30e0728021007a 0x229456d84090b91 0xddc2d188c1179a 0x84352850b0c2a)))) (q (q (q (w 0x196c4ee80251646 0x30c58b856b005a 0x2b1a076c03d0fa2 0xf041dd8041113e) (w 0x30c07683790b36 0x2c8c01686a501ca 0x9430a87d10a16 0x86055803d0042)) (q (w 0x2b6a012c69114ed 0xbbc080402d88b2 0x2534461403d80f2 0x2ec06f803d119e) (w 0x3ac03588ce8083 0x303c56540ab807a 0xec02380568187 0x17ec21182d48077))) (q (q (w 0x2abc3b8875e808f 0x1fc401787f280af 0x165c27088fa81cb 0x3b625a8d2a81d7) (w 0x1f02079c57b0f31 0xdfc47a410184e2 0x3ea082c5b10b6e 0x2e643e540fb8c02)) (q (w 0x11220bac0210233 0x128c1b741779496 0x103c069844882f3 0x6de1698788832b) (w 0x8320dcc4af065d 0xaf43e041d78c36 0x8d62d3818683c7 0x13fa11bc26f0f81)))))) (q (q (q (q (q (w 0x46c2308aef0f06 0xf9c36d42458d6a 0x2bbc12284cd06f2 0x91635a811b08c2) (w 0x8430984cb0419 0x35e06b8096848f 0xaea125c9e50091 0x25e4427424d8d52)) (q (w 0x158452b426f8bfe 0x1394069895a84e3 0x1f02146c11305d6 0xff400542b388c6) (w 0x17541c182688017 0x3344b380190016 0x121c002870b1212 0x3364d08a528017))) (q (q (w 0x317a15dc4e707ed 0x19f418242bd8bc2 0x6a469284f50c72 0x1f02167c8e51216) (w 0x301441c42d5910e 0xea425e84f285db 0xbb633882ec85e3 0x355426082df021d)) (q (w 0x327c4e18a031a7e 0x3143e0410f8c62 0x164c2e58686818b 0xcde27288b6860b) (w 0x25d21a4c6bf109d 0x17cc436434b8542 0x8cc3e0434d9442 0x2ba40cd86e48467)))) (q (q (q (w 0xc0e14f89a70606 0x1f02163c2c70f81 0x95c3e0425384a6 0x4e609c87c084af) (w 0x1f0212cc2590f81 0x8e4064425184a2 0xd4630787c08193 0x1f02060c0c10f81)) (q (w 0x182c3e040bb8176 0xdfe30887c086fb 0x1f02136c26d0f81 0x8c43e041338266) (w 0xad615a87c08463 0x1f0209ac1350f81 0x4f43e0413b8276 0x9d611c8274827b))) (q (q (w 0x4fa13bc23904ed 0xb2c3e0413f8472 0xe0e4a687c08597 0x1f021c4c7410f81) (w 0x278c3e042b7856e 0xe764f387c0872b 0x1f021e0c90f0f81 0x2f543e042c98592)) (q (w 0xf9e11c8be487bb 0x1f0210ec21d0f81 0x31c3e0441392a6 0x108661787c0818f) (w 0x1f02211c9d70f81 0x18ec3e044259a1a 0x10fe59887c08857 0x1f02220c6f50f81))))) (q (q (q (q (w 0x2b343e04463919e 0x11ce61587c088db 0x1f0223ac8a70f81 0x8e40d944779296) (w 0x2fe05f87c08367 0x1f0224cc9070f81 0xcb43e044bf9276 0x95612a87c0865b)) (q (w 0x1bda0d3c1a70f81 0x5fc3e042398472 0x132e44887c082ff 0x1f02020c0410f81) (w 0x11c3e040ab8156 0x102c12d800c808f 0x201c010880284b7 0x2d43d18242899b))) (q (q (w 0x83626f820c8487 0x350c13e8a4d1a8d 0x280c68a8cd30b62 0x13763188d551386) (w 0x186434787250d15 0x1334017880e89ff 0x148e14b82588a1b 0xad611882b504b1)) (q (w 0x75a144c3c10511 0x140c59b8c0f08f2 0x303428241d789a2 0x1154281c7831392) (w 0x17dc46f45058e9e 0xdac01f80c7097e 0x145201fc0bf06c2 0xf41c14361873a)))) (q (q (q (w 0x34240b0403d8156 0x45464a40ab8aaa 0x2fdc370843c82c3 0x43e61e810e887b) (w 0x12fe13285d91435 0x186c32184db0d09 0x14ce15f817a8a4f 0xaba29cc59f14f1)) (q (w 0x274428f454b881a 0x299c449451f9292 0x15562ed840104d2 0xffa25fc149097d) (w 0x155e20d841f070a 0x159e15084af1025 0xdaa2c4c1350a25 0xb64389458d954a))) (q (q (w 0x23cc0db86fe8b27 0x15522d1c0b5015a 0x73448a45558bae 0x18d45b441c98392) (w 0x16d20e6c657183a 0x16962a481ed0392 0x1fca2e5c48f101d 0x7b426245678ace)) (q (w 0x18161f08a1c898b 0x237a250c4a107b5 0xc94030801d0472 0x16c5ce8378803b) (w 0x10241f3800d146e 0x109c197836f0bee 0x1ba11cc3250c1a 0xde41f3800d07be))))))) (q (q (q (q (q (q (w 0x14fa037c3250816 0x237a1b7c37907be 0x126c1b7806f109a 0xf9e1928239095a) (w 0x126c1f3801d0b19 0x3200ec3250472 0x1a42fb836f08ee 0x1834062889711be)) (q (w 0x76192801d017e 0xde40268d250fa5 0x3142d540698f8e 0x1a205fc3790812) (w 0x15fc176406988a2 0x2c402687d30c62 0x122424084091896 0x2fc3e883790f96))) (q (q (w 0xf7c034847d09de 0x1a600e83cb07d2 0x13dc25d804d0fa5 0xf7c03487c706f2) (w 0x7422883cb07d2 0x8e600387c680d3 0x1a600e845100d2 0x312c05f8027027d)) (q (w 0x14dc2f6890b08fa 0x15442ae85bb0fa2 0x37645ed87b90fa6 0x1834034850b16da) (w 0xd5c1ef83e9064a 0x33846254027803a 0x1a6091890b08fa 0x157412d87d116da)))) (q (q (q (w 0x2f6c32887d30aa2 0xc9430684411bb2 0x96e013801d06ae 0x154401380690269) (w 0x3294058867080d3 0x349461e849b0ab2 0xde469687c70f96 0x114430680690a1e)) (q (w 0xc941ef83e90796 0x4d4091801d04b6 0x126c3264069804e 0x1f4c1ef83e906f2) (w 0x9dc05f406980d2 0x2fe22f868705d6 0x11f413bc90b0fa5 0x8a40a642b38566))) (q (q (w 0x1f2c3e986310ce2 0x312c05882770912 0x2fc1598d450936 0x16ec2df84650312) (w 0x17c41bc85510b86 0x1a458484e90a26 0x9c1af83df07d2 0x9e00e825b064a)) (q (w 0x114401382390fa1 0xf7c16687c9003a 0x9e00e845b07d2 0x1a62a085b912c5) (w 0xf244bd8081032d 0xde2040c59109ce 0x2fe2f88643146e 0x8e62b0813b0a25))))) (q (q (q (q (w 0x96e00e845b0f91 0x5244db819d0341 0x21c0ce872a8343 0x48c131816d02d6) (w 0x23dc5b6843d07b2 0x37442d381a10f96 0x90406240878976 0x97c1fd8c4b0162)) (q (w 0x2db421e88bd0246 0x30f404386d50a8e 0x120468a86391072 0x2e6c485847d0912) (w 0x96c25d87d10f7e 0x11443e3855d0aa2 0x35140a64087803a 0x1224318822900ca))) (q (q (w 0x1f1a0a6c90b0902 0xd920d0c01d08a2 0x5f4006825f868e 0xc3c3848b6d0ca2) (w 0x34540a682970f96 0x8840bf82e30226 0xc94485847d0f86 0x21c2b08551004e)) (q (w 0x1f4412d81a11736 0x9242b340878aba 0xc220a6c87d1026 0x1f2c25d84030afe) (w 0x18c403285dd0f8e 0x2c4625823d029a 0x11442c482291136 0x2f6c12d8027003a)))) (q (q (q (w 0x183428785070bee 0xc9404385130246 0x341416787d0829b 0x1f2c36a80070976) (w 0x312c23e87c70f7e 0x11442d3889b0162 0x17dc5ed825b003a 0x144c091860d0a1e)) (q (w 0x5f60a68325010e 0x5240b68a390a59 0x1f64407854702db 0x11f40628ca482ff) (w 0x12ec3e88b9b03d6 0x5340be817f000e 0x2f6c28985070246 0xc9430680870a1e))) (q (q (w 0x96c013801d08a2 0x1f2c36a816c810f 0x53601383250f7e 0x12242408c751a8d) (w 0x6c4329865502d6 0x1b543e88149106a 0x143c2a887bf0f96 0x17642e885d70a0e)) (q (w 0x96c192860d029a 0x366438f414d800e 0x161c35087970f86 0x79c564819b0b9a) (w 0x15cc1b2804f02de 0x286c29583310666 0x1f2c36a87d10292 0x15442d387bf0fa6)))))) (q (q (q (q (q (w 0x48c27485130a0e 0x21c0138325029a 0x10ac2fe404f800e 0xde45e5862f08e2) (w 0x16140e586530f86 0x17240e881d908fa 0xc4c30c8281059a 0x15445a687db1bb2)) (q (w 0x1ee43e881230fa6 0x142c5b681bd17b6 0x9c192860d009e 0x2a6a013c007010e) (w 0x9c0d0404f8bd6 0x48c6908134804f 0x1644273804e829b 0x9c1d9887482db))) (q (q (w 0x32920b6c16d064a 0x1a41bc417d88fa 0x17ac46a851302da 0x9c1d988750be2) (w 0x8845294069864a 0xa5c3e8814d0f86 0x4d41148123047a 0x684003802700d2)) (q (w 0x1ba034c0870fa6 0x126c13f406f8812 0x2c411086a11896 0x1f440a6889b0f86) (w 0x48c3e9813500de 0x1a42748a370b8a 0x21c01381a1000e 0x16cc23140278c1a)))) (q (q (q (w 0x1be317865280d3 0x21e32e88db056d 0x1b2c27b899f19b1 0x5b618381e0829b) (w 0x105400e802705cd 0x5e4053800c803b 0x116c192860d0896 0x2eda013c493181e)) (q (w 0x16430240bd817a 0x5fe091892282f3 0x10da0d0c0c51635 0x12e42bb8333133a) (w 0x7ae34f8b5883c3 0x2b4a124c13b04b1 0x1384195425b895a 0x9fe60784fa84ef))) (q (q (w 0x1baa012c6130049 0x6942d842b38a12 0x7ee14f81fb047a 0x13f2115c2990455) (w 0x134408f83f308aa 0xb3e321854a859b 0x1c820cdc19b11e5 0x1d443a942ed874e)) (q (w 0x2a2433b871f0ba2 0xc261f88894860f 0x2142199c13d04b1 0x168a01ac915006a) (w 0xa841a58229183a 0xd7e5cd81e48697 0x9621b7c07303c9 0x185c5e343b39282))))) (q (q (q (q (w 0x16441a743c988aa 0x2c412c434f957a 0x20ec25c800a87b3 0x2e0f289091922) (w 0x1fba1efc4a51171 0x116c052888f15de 0xf9e35784eb15b6 0x115424a874f0fdd)) (q (w 0xf261e487ce87d3 0x13ac1f380a507d1 0x3e429743e78d5e 0xb7c3f6891481f3) (w 0xfee360841287d3 0xe8c3e487830599 0x1eb439488a3115e 0x16c42d7820303e2))) (q (q (w 0xe429441f191ea 0x1c8c2e88d5910de 0xa84531865712ea 0x144c058855e8073) (w 0x19e194805f00ce 0x1f343d689f719e1 0xb3624389488407 0xb7e16f806512b9)) (q (w 0x1efa1d1c3430921 0x1a543304135826a 0x330c34744038c7a 0x2a941b1440992c6) (w 0x6260c487be86c7 0x1dca205c1e304a1 0xbc41ff4427927a 0xffe00b816885e3)))) (q (q (q (w 0x118a215c70b03c9 0x846108821d160e 0x1221bc5490009 0x1a74413443d8a86) (w 0x207a220c7bf0c26 0xca225c6b50d3a 0x6143df40338982 0x18c43f38ab8830b)) (q (w 0x1d843cf815f0bba 0x241439187291906 0xde20afc1270452 0x162c29387dd1332) (w 0xc4a238c9fb0d42 0x2fa0c0c2e90302 0x1a1c2f885e1169a 0x1a842c586190302))) (q (q (w 0x60613e8a88817f 0x83a174c5531479 0x4243e4420f802e 0xbdc69b890a8627) (w 0xf2c2808a4508fa 0x1aac1ef4489820e 0x107c14b83d887bf 0xb21ecc4871816)) (q (w 0x1a6c123402d88be 0xe861d0850c848f 0xd52189c3130f59 0x116c07e43558222) (w 0x3ae30c80ea81fb 0x920ebc45503ad 0x355c0f240258bfe 0x129600e88c48937)))))))) (q (q (q (q (q (q (q (w 0xcda1a6c61b0699 0xdfc02343378c36 0xdfe194858c808f 0xd82260c5450989) (w 0x84540436186a2 0x10e02181e4898b 0x13fa10cc1130431 0x15f407944e18042)) (q (w 0x7e626f81f881e7 0xf227bc6190a69 0x197c043403d8222 0x84e10987be810f) (w 0x1efa10ac2150f7d 0x4bc3df4217842e 0x81e10387be825f 0x1efa10fc21f0f7d))) (q (q (w 0x9cc3df42218442 0x9b613687be84e7 0x1efa111c2230f7d 0x8243df420b8416) (w 0x18e03187be8413 0x1efa02dc05b0f7d 0x54c3df41338266 0x5560aa87be82a7)) (q (w 0x1efa0abc1570f7d 0x4dc3df41318262 0x18603087be826f 0x1efa080c1010f7d) (w 0x5740ad41838306 0x4fe0ae813e82b7 0x89213dc15d04f5 0x57413a422582ba)))) (q (q (q (w 0x43e002810e82bb 0x145213ac5510395 0x4fa27fc351026a 0x140628a850f036a) (w 0x56a050c0a10dd1 0x183428b41d983b2 0xe9c0e187588a13 0x13820e1c4f509f2)) (q (w 0x118a286c2ef0b32 0xd4c224452790da 0x9b41884353889e 0x14b601087ca8623) (w 0x34438680030251 0xa6414f86d30d9e 0x53c11f82410e0e 0x8a413280ad04ce))) (q (q (w 0x4a624386e281a3 0x9a448a803711f9 0xe7c0118516847f 0x906062840a8047) (w 0x1f121cfcca50a11 0x1c6a205c7d1000e 0x142c2cf83bb0136 0x26e1a1861d14f2)) (q (w 0x2c9a284c8b5065d 0x2494524451782ba 0x26ec50d85730bb2 0x55c29d45358292) (w 0x4dc4934347868e 0x130c4dd45378a16 0x120c2a285750786 0x9cc59344838916))))) (q (q (q (q (w 0x14fe25981de8987 0x152e57f8a831089 0x1236478848d0201 0xaca2acc5f70a01) (w 0xb5c1148d67006a 0x6c00c889a8567 0x10ec1d584388abf 0x52414088168757)) (q (w 0x160450144398282 0x156447c42db85b6 0x205a2acc603064a 0x206440f87f508e2) (w 0x884175831088e3 0x207416483da8623 0xadc1c783048acf 0x18f42b1830d0cc2))) (q (q (w 0x339440b42b786fa 0x136c50b8b5105a2 0xde2182c63d07b6 0x18f42b383051516) (w 0xc1640e83db0c5a 0x26ba186c61b126d 0x60a142c28506ae 0x136c138412f825e)) (q (w 0x17c4172427186f2 0xe960aa83a486af 0x1e821edc149128d 0xf9c3f844cf899e) (w 0x21c43482e48acf 0xac09f4087826a 0x158410b85ce8057 0x85e09a8512827f)))) (q (q (q (w 0x12e4fc88ff0095 0x4c42b6457d8b16 0x19141bc8599032e 0x1a2444e868b0bc2) (w 0x211c649456d8a16 0x9ac19885730196 0x13440a4886707b6 0x10d621a866e8aff)) (q (w 0x9c22c0c45b1115 0x2cbc2688a570436 0x6ea10dc22117ae 0x6ee098806b042a) (w 0x181c2b581310a21 0x6bc0da81888263 0x6d63f287f0835f 0x35aa068c2f701a1))) (q (q (w 0x121c1a54271833a 0x89c09982588697 0x354133843f001a 0x35a2133c3c10196) (w 0xb4417b86890c5e 0xa8424381c28b0b 0x21ac14a83788387 0x161e0e187d0852b)) (q (w 0x1626002834b0fa1 0xcdc43a85b91491 0x13fc10b82390be2 0xe040e5421789ca) (w 0xc040f781bf04ca 0xe9c390872905ae 0x13d44fe8b3309f2 0x85a0dfc48714c6)))))) (q (q (q (q (q (w 0xcd429442398636 0xe42a988f4866b 0x1b403b83788073 0x12aa03bc095012e) (w 0xde204aca77143e 0x1a7c0f583378a82 0x150603d83788703 0x186c268869f0129)) (q (w 0x84c1038462812b 0x78c1758113061e 0x307428f430f84da 0x8a437c451f8452) (w 0x283c2ad81f08b1b 0x1c8c388858d0abe 0xd2c3bd87190532 0x28ec1148ae10866))) (q (q (w 0x1eb4065896e83e3 0x15cc0fd8151038a 0x2b416882d31492 0x186c21980b3016a) (w 0x13943e587cd0452 0x1dec06881f082a3 0x1624570863d02a2 0x8a421987cd0f96)) (q (w 0x344186858881a3 0xd2c18687d081a3 0x1f0c06884330822 0x303c4ca40d18f92) (w 0x11f408a82cf02a3 0x348412181cd03e3 0x1f2c3e88ae10542 0x1f0c068822903ee)))) (q (q (q (w 0x143e340d18f8a 0x20641b7881083ef 0xe84039882483f7 0x7ec2a188170697) (w 0x21243e841fb83ee 0x24721b7c2970542 0x10ac0948835070a 0x1f1c0f283fd0086)) (q (w 0xd2c1b782430b4e 0x167406881fb0f92 0x6ea068c7c301a2 0x13bc60e41bb8ad6) (w 0x3443e241fb8606 0x2e40fd86ec81a3 0x266c69080170452 0x234c12784628173))) (q (q (w 0x186c16584b10376 0xd145c441bb8c7a 0x94c12885fb087e 0x30c40dd87ac83f7) (w 0x13fa0ddc37d0c7a 0x3541a942438636 0x8cc27f8477001a 0x6ea127c5f90bf6)) (q (w 0x1f8443a41bb81a2 0x9460888689159e 0x6ee3e481bb0fa1 0xc0e2438a6308d5) (w 0x9441ec85f10485 0x18c09a8351049e 0x186c181831309ca 0x192c36187c90b4e))))) (q (q (q (q (w 0x3440dd861f0b4e 0x90e1ee87cc8377 0x17dc1bc832d0101 0x113422789af06b6) (w 0xca4442800d01aa 0x29ac040c2170782 0x90c415813511aa 0x34ba121c61b0cda)) (q (w 0x13e41d389830472 0x1433689fd09ea 0x18c1084239890e 0x846083831307ea) (w 0x8e612187cd0472 0x4d446a84e50101 0x6ec11c88190c36 0xc6c1ec408181a2))) (q (q (w 0x4d41a88217049e 0x2043e141bb8c36 0x125c28e408183ee 0x18c102811f06d2) (w 0x16da08fc45507e6 0x776685885d03ba 0x144418d85f90765 0x1544102c3510a26)) (q (w 0x163c3f18258842f 0xa2421f851d0266 0x13445d082cf022a 0xd341bc413388aa) (w 0x45409988650706 0x4ce22a84d1059e 0x129c24b834f06f1 0x134434f8b4708aa)))) (q (q (q (w 0x4ce06881328473 0x1044040c1f70102 0x1f2427281ba8487 0x34412183dd0fa2) (w 0x121c4a78cdc8377 0x4ce09981ba849f 0x6ee4a8831b1555 0x169c3e48211037d)) (q (w 0x242400c800a837f 0x1f42005c0430856 0x90c06883dd037e 0x1fd42a1800a837f) (w 0x3440df87f70fe6 0x1a2005c1330102 0x4d409f88d509aa 0x150c40883f10d3e))) (q (q (w 0x4cc00580010bde 0x2e3e280d10102 0x48c47982eb1235 0x16844bd40698312) (w 0x84c103819703b6 0xbac272811300d2 0xa3400640698c36 0x1a4040c05b00c2)) (q (w 0x4dc1cc818280d3 0xdac22188850206 0x3461bc832306ca 0xd9406a83290019) (w 0x1394068833d10d6 0x23cc064897e81a3 0xe3c2898123026e 0x4ce1c683910726))))))) (q (q (q (q (q (q (w 0x4dc19485e10a29 0xeec006868f009e 0x4cc14a837901aa 0x32099c4e50c36) (w 0x60e10f8a2b00ee 0x84c103830b1419 0x7e4099818301a2 0xbac2728113051a)) (q (w 0x20400580690c36 0x1a620881f70016 0x174436285770669 0x196432b85531412) (w 0x2062438c0b1b22 0xc3a068c297042d 0x1a63e2800b00d2 0x4fc1688ce70509))) (q (q (w 0x136c3218a570d12 0x8845eb829306f2 0x2c034861b0d42 0x1f2462683d28267) (w 0x169c09987c703ca 0x4ce00580690442 0x1a84099821b0b39 0x4ce3e2800b00d2)) (q (w 0x4cc0f186a10621 0x25da005c00b00d2 0xde449089af044e 0x1cc3e887d50c0e) (w 0xc745a681410f92 0x1a61a186190a16 0xef433486830add 0x14f429d85e30bf2)))) (q (q (q (w 0x4ce48b863d0c32 0x17942fd856f0cd1 0x25ac16880cb09ee 0xde40998141122a) (w 0x245c272863d153e 0x1a43e1413391a6 0x245c4c640698016 0x137c28688750bf6)) (q (w 0x1f5454f837912aa 0x2d343e8863d0262 0x1f24005850b00e6 0x42c143808a827f) (w 0xf441c38055038e 0xa7402ac7271476 0x1b4436287050db2 0x2cc43786c71972))) (q (q (w 0x106460e855f1212 0x121c1fe8229011a 0x1fd407287f30ffa 0x1a6034813f0ff2) (w 0x30c207803b0019 0x11e41a183a313d2 0x2c3e3803b88aa 0x29ec034c0690002)) (q (w 0xcfc1da408b8016 0x1a4c47d8cbd0e6a 0x2c2c586190fa2 0x4fe03987c8811b) (w 0x1532046c069011a 0x121c28f81470f1a 0x6d407287f30ffa 0x146c045808d0fea))))) (q (q (q (q (w 0x22e03485a70016 0x1a1a046c3ed06f1 0xfc42be88ff10ea 0x22c34f858b0c32) (w 0x592034c00b00d2 0x1a5c0758607153e 0x22e00580690fa2 0x341cc813700cd)) (q (w 0x2d34089828d0206 0x139418e81570a16 0x9a413280cb05a2 0x8a4243831d0282) (w 0x1f2400580690116 0x22e0f287c680cf 0x1b6402a40e580ce 0x1b1c36886c50146))) (q (q (w 0x157c05987630e0a 0x24243e68c0910de 0x1f1c1fe8c1f0856 0x1f241148487183a) (w 0x2c28d806701ca 0x2c05f806905e6 0xbac2b6405580d2 0x1a8c268850b0f3a)) (q (w 0x1a402a859d0c32 0xc6c41f40558016 0xd4428885150aa2 0x32033c50b026a) (w 0x262034c05b00c2 0x28e088806b042a 0x118a05fc48700cd 0x186428584cb074a)))) (q (q (q (w 0x118c2cc840881cb 0x142c09887d510ea 0x2c3e8863d0c32 0x15400580bf00aa) (w 0x15a426a40bf8f92 0x231c255840314ee 0x2c30c869506fa 0xde2075c0bf00aa)) (q (w 0x45407880e3169a 0xe5c5e1806708fa 0xd4428885150c92 0x154005850b026a) (w 0x39405f80eb0fa2 0x2e3e280550016 0x1e3c23f8ddd0209 0x6dc391886f10ee))) (q (q (w 0x4940938031047e 0x248c547853505a6 0x5245708ce519d6 0x7fc31e864b0452) (w 0x2c27287cb0a92 0x30c436f805280ab 0x49c018860701b6 0x33ac4918a8f024a)) (q (w 0x152402a83a119ca 0x1f34005863d03fe 0x30dc34440538f92 0x219c16880cb0662) (w 0x15630d8ce519d6 0xa844b4858512e1 0x186c2728055104a 0xbcc30f80530d86)))))) (q (q (q (q (q (w 0xe202ac00b0a92 0x36440948ae114c6 0x203c24382a10fbe 0x152421b80550fa2) (w 0xe6029800b0452 0xe441582a107a5 0x1f0c01cc7c900a6 0x14e01787c70e66)) (q (w 0x3374521823b0361 0x15624387df15ce 0x111c2f983310a69 0x1f4205fc61b0892) (w 0x8a4336878700aa 0x339416881490c36 0x1524029803909ca 0x155202ac7cb0016))) (q (q (w 0x52444d8cdd024e 0xdc20b8a4281cb 0x39405a88930102 0x339411487df086e) (w 0x1524243887919d6 0x10dc02a87d1101e 0x14c01c800b0cda 0x2fa01cc7c90f9a)) (q (w 0x134467580cb08aa 0x1f2c00585470072 0x35a201cc0390b3a 0x15614e80538c6a) (w 0x21e436581cf0e45 0xd0c03e81328103 0xaac3038c310f5a 0x2c2a4803909ca)))) (q (q (q (w 0x1ccc3e140bf8c7a 0x161205fc7d1017e 0x187c17981c30d86 0xc465b40e58c96) (w 0x7b42d2816f07aa 0x24544b580e51482 0x1f7c43c860909ca 0x19b405f848700aa)) (q (w 0x8a42a480390c32 0x1f343e4800b1b8e 0x2fc01d8038817f 0xee21b87c68073) (w 0xe63e680390016 0x1f2c165817f03f5 0x187c1be82f304f6 0x139401c800b0c36))) (q (q (w 0x19b41eb40bf8fa2 0x19a205fc0bf0072 0x165c2d88551153e 0xa5c16884e10ae6) (w 0xbcc05f89710602 0xdf4005854903fe 0xde2072c63d0072 0x4e4006835500fa)) (q (w 0x14341e088d308c6 0xbcc072831304f6 0x2fc01c800b0c3e 0x139401c866d07ae) (w 0x33dc0ad40bf8fa2 0xbac53c831d0b32 0x3ae66b8cdc81cb 0x15e400980ab03b9))))) (q (q (q (q (w 0x7fc1ed8923151e 0x16143e585491a92 0xc0c2438a630c36 0x192c30f82f30d86) (w 0x139401c800b017e 0x27401b8cb68157 0x16b466589bb151e 0x29fc48e8d0b0b52)) (q (w 0x5243c38cdd0832 0xf541e884870a92 0x9c451f4105879a 0x13041758ae718ea) (w 0x186c3e58149020a 0x2ac3e184870a92 0x13940058039017e 0x34bc4808d0a8157))) (q (q (w 0xf341e884f51306 0x19b427c850b06a2 0x2fc24384330072 0x4ec0fd40bf8156) (w 0xd4428684630706 0x186c005861f04f6 0x41408380e4820b 0xe400580bf0156)) (q (w 0x27d412c40ab89ca 0x2ac3e440bf8182 0xd4416382488157 0x190c28e849081cb) (w 0x149a082c4d10be6 0xb3c14483790272 0x414351861b04f6 0x187c22a81d710ca)))) (q (q (q (w 0x2ac268800b0072 0x4ce21f8254820b 0x1f3405581150209 0x41643283788157) (w 0xee00580ab0075 0x12e41d582ad0e99 0x641bd891d063e 0x106418d89091206)) (q (w 0x20841a8850b0086 0xbc40c8547090e 0x400281e507fa 0xe4055803b1022) (w 0x57a01cc7c50016 0xacc16984b919d6 0x5c4c880a1041e 0x266c69082a112d2))) (q (q (w 0x8a43ef82c30a92 0x2860938cb68077 0x248c5478c830f75 0x15240ff81491ac6) (w 0x4241ea814c8157 0x2a3c0558c830026 0x7fc0a48d631246 0x38c01e40ab8a92)) (q (w 0x98c4de403d89be 0x1074242831e824f 0xc059840110f2 0x4e639f87d08007) (w 0x69a0a3c8e911d5 0x131431786530aa2 0x1fda0abc58b029b 0x1d0c001415f8582))))))))) (q (q (q (q (q (q (q (q (w 0x5ac09281b71126 0x2a3c67581490062 0x284c41240039b8e 0x5965da87d0824b) (w 0x2c001816f824a 0x60e21982d10072 0xe4005854702dd 0x18b415b884082df)) (q (w 0x6d630d869314b2 0xe40b781830fa2 0xe14503416f85a2 0x8a40948c0b0fbe) (w 0x6dc64541298542 0x60c1518c1a8307 0x2a3c0a4816b0026 0x302c31b86588027))) (q (q (w 0xbb427c4183890e 0x60c17b89fd09ea 0xb4c0db87290f1e 0x63a0dbc48705ae) (w 0x19640d2816b0282 0x121c00981b70546 0xb4c16b816f0252 0x4e00580390b4e)) (q (w 0x5043e5858b1779 0x1bbc05b809d04d2 0x641c2831f0e9a 0x93c60586590baa) (w 0x151c0db82a31936 0x5bc24381290026 0xb4c00580390b4e 0x151c001401385ae)))) (q (q (q (w 0x79409c87d107ba 0x4c00582d10072 0x118c0a087a48007 0x1ed40d2821d02d6) (w 0x66415185250cb2 0x4c1688005036e 0xb5c0018129090e 0x2c01c85a705a6)) (q (w 0x9a41d585ca82df 0x1d3437780b7013a 0x641c2891d063e 0x364432c85d50ba6) (w 0xa8c64d824f1816 0x4a40b78547036e 0xb5c0098003090e 0x2c01c85a705a6))) (q (q (w 0xb0450a87fc8007 0xb442d3866d14ea 0x4e01c81e50f8e 0xc444940b78006) (w 0x63e43c8dc702df 0x5a41e9823b0a3d 0x1f7c304896b031e 0x371c114805510f2)) (q (w 0x1cc4153418f890e 0x107a0dbc12b0e22 0x9a20dfcd351976 0xb8204ec22f013a) (w 0x302c32c8385013e 0xdb454884c6813f 0x1cf43a28779063e 0x342c41f82e10e6e))))) (q (q (q (q (w 0x6418c41c38352 0x121c1278c0b0cb2 0xb3418c841e838f 0xc640e541dd890e) (w 0x5bc54682690832 0x6dc0b481dd013a 0x9f40c784871372 0x540b4416f838e)) (q (w 0x441ff40158036 0x28fc0a18015083e 0x121c0e3827d02de 0x19b404f4011831e) (w 0x121c33681c3090e 0x560c5818d0866 0x6e12780191815 0x6a41668019107d))) (q (q (w 0x10cc00880150036 0x2c01c85a70cda 0x4605b84870006 0x563fb87030199) (w 0x12cc00a8a930989 0x27f4548810709e6 0xb0c13486c50196 0x320c32981cb0c5e)) (q (w 0x71c4dc8319052e 0xb4401c85a70cda 0x142a3864b090e 0x2c484842b0032) (w 0xcec2ea82c2802b 0xc7c1d5843b0936 0x1ce43a28755075e 0x62c17087370e76)))) (q (q (q (w 0x151c00c8015031a 0x141fe89090856 0xc05b80110f8e 0x205a001c00b0cda) (w 0x1a3c26285730f52 0x281a008c62f0ba2 0x6e32b86550916 0x5aa001c0030f91)) (q (w 0x178451b409f8872 0x2de32183790be2 0x1a7c30d84d10d12 0xe02066c03903d6) (w 0x12c154414382c2 0x12e1f8869f0b16 0x1f1c30d84d10285 0x50e01c869f0002))) (q (q (w 0x17ba001c2d10006 0x2c2a380cd0096 0x3394092404b8072 0xe43e88bb5036a) (w 0x3aa066c00b0006 0x2a3c0a480310f0e 0x1f2a018c487037e 0x6fc02e803102ae)) (q (w 0xbcc30d8039090e 0xbf406682a10c96 0x30e2075c0030016 0x9ac2b983310196) (w 0x186c0a483db097e 0x48c13d8252824b 0x13142f085f5013e 0x187c0758125102e)))))) (q (q (q (q (q (w 0x192c14b82f30072 0x2c17e80cd0542 0x1a2a04fc4e50006 0x139452c812514d2) (w 0xe42d3866d14ea 0x21e430440cd8016 0x3ae243891500aa 0x1a2c3448591016d)) (q (w 0x186c01c87f70d42 0x162c4a2814c816f 0x121c0df80eb016e 0x169c336812508e2) (w 0x334325800b0072 0x11c204fc003013e 0x4966e38ce501d6 0x27a0a6c2c10fe9))) (q (q (w 0x212401c409f89ca 0xa043ed81d882af 0xe401887cb02c3 0x55c3e882a10c36) (w 0xc00582fd052e 0x121c0df805d09ca 0xa5c04f81570fa2 0x5a6001800b05fa)) (q (w 0x5be18286931039 0x1ff20b4c1690f91 0x62e01c830d05d6 0x63e0b082eb0fed) (w 0x62c30d80390062 0xbac53240318016 0x4940df805d0062 0x169c336818b090e)))) (q (q (q (w 0x2c04f80030072 0xe40b4814d02d2 0x1f42018c0050f8e 0xbf414b82a302ae) (w 0x33202ec0310006 0x27e00287c70316 0x33632b81a90ca5 0x1f1c52b84c5016d)) (q (w 0x139405bc64b0072 0x9940a4818f0f8e 0x121c06685d50c5e 0xc40cc8003013e) (w 0x2c002803900ba 0xe402e87c7029a 0x1a7c0eb4031800a 0xc418081070072))) (q (q (w 0x50a02ec1f70006 0xc005857f031e 0x1a7c002805d0f8e 0xe2018c0390062) (w 0x24f4503405d94f6 0x160c01841258396 0x123c48a41438016 0x53601c81430006)) (q (w 0x5045ed827504c9 0x121c18d828106a2 0x1743e381e50856 0xe43e48143029a) (w 0x5840a140038006 0x2c01880030096 0x257c5f640038072 0x27f44d9403194b2))))) (q (q (q (q (w 0x1d9c3c7818305f6 0x121c53187270d9e 0xbe401885868097 0xc01c8ce505a2) (w 0xc3441240318016 0x1f42018c0390062 0x7dc01c80310592 0xc6005803902de)) (q (w 0x4e0188013013d 0x3ac0e081291481 0x121c5308dc700aa 0x7f40f4804a8063) (w 0xc025c48714c2 0x3ae00580390b4e 0x17542ed822d0249 0x29045218052824b))) (q (q (w 0x524564812504ca 0xe2029c48714c2 0x1f1c029812982be 0xe42d3866d01d6) (w 0x14e002800b0006 0xbd400d84e50021 0x186c32582d105a6 0x492008c7f503ea)) (q (w 0x9941d6822d0d02 0x52400883db097e 0xb043fa81f51592 0x4c0298817101a) (w 0xc01c85a7000a 0x1dd416440118016 0x794412880f1092 0x4c02581288027)))) (q (q (q (w 0xc2a385a702ce 0x99200dc00b0072 0x5400c83190396 0x563e389090856) (w 0x121c530804b0036 0x58c0b387c90026 0x169c00580110a8e 0x174008c0030072)) (q (w 0xde42f081468027 0x2ed45358965098a 0x19b428581610fba 0x186400181e70016) (w 0xbcc01c80110b16 0x14e0b081388037 0x4428d80390036 0x59200dc00b000a))) (q (q (w 0x4400d809f05a2 0x23b41bc401b8072 0x27e25984db09e6 0x27c2a8806f016d) (w 0x1f740b084cb034e 0x442c5851b03ce 0xc402587c7090e 0x2c001801b0cda)) (q (w 0x6e00280390b4e 0x1400d80131019 0x29ec28d80528027 0x2c008803903ca) (w 0x12c02e80148037 0x169c00d848714c2 0x4c0b180110072 0xe3e4800b0006))))))) (q (q (q (q (q (q (w 0x167400182390071 0x7d456040038006 0xe00187c48017 0x16f43ae84b91349) (w 0xb5c06d8723024e 0x14945be899f0536 0x2e084800b03fa 0xa008c0af0005)) (q (w 0x9ec2364013803a 0x139400840158c3e 0xfbc2a080968023 0xf941bc401b8222) (w 0x6e11183ef0036 0x1bc420f855f0d91 0x8a401a8c9d015a 0x4dc289403190f2))) (q (q (w 0xe60c08d5c806b 0x1a4431e8a8b1085 0x51433d4025804a 0x12e145822b05fe) (w 0x1f3c22c854f0fa5 0x121423f804a80a7 0x12c43780568097 0x11fc3e58919029e)) (q (w 0x12e16c8021090a 0xb6402584ef14e5 0x1f3402987cf0042 0x6e088801a8097) (w 0x12e02589f30f9d 0x17c42ca88e906f1 0x2d5446985cf0b8e 0x1f52029c20b0aba)))) (q (q (q (w 0x188a02bc5691132 0x228421986a51966 0x1763e786170096 0xde2012c0251015) (w 0x2a82037cabd158a 0x2641b58209072e 0x1bc03683eb0146 0x1ecc03188d30222)) (q (w 0x9422c82d90f36 0x1f3c02e88a1100a 0x261a012c47d0096 0x9426b804911a6) (w 0x135a012c47d0f9e 0x279426b404b8496 0x12e23e804a80bb 0x1f3c02584870f89))) (q (q (w 0x1272012c0250fa2 0x1b3204bc55d037a 0x2d542f882e50056 0xbcc28b402b8aba) (w 0x963e780250133 0x1322015c6a50055 0x13f2046c08d0d62 0x134413f409f981e)) (q (w 0x213a051c69b048e 0x152a056c61708b2 0x1f22057c2d91396 0x5745f840b7804a) (w 0x28a06dc61705e6 0x36c05b40a388ae 0x180409b828281b7 0xabc084c5f101d7))))) (q (q (q (q (w 0x2e84607800d081a 0x134c27e8617032a 0x2dc06d811508ae 0x134c13f40b788fa) (w 0x1f443b786a708ae 0x13ec4ea808c81b7 0x115c34d84d10146 0x454469809e811b)) (q (w 0x11f4012881b09a6 0x37c064409f816e 0x206c22a809e8147 0x265204fc0b7004a) (w 0x11f418440c987e2 0x49605b80251036 0x49435d81150a09 0x19b4012881b05e6))) (q (q (w 0x20c204fc0b7013e 0x2dc40d809f03e2 0xca401a4025804a 0x27042f482ae806b) (w 0x11f402e409f881a 0x17449987f080bb 0x1ff202ec617004a 0x18aa05bc7f5090e)) (q (w 0x24cc05b412584e6 0x185c012887100ba 0x173c2f888e880bb 0x82c51285630cc2) (w 0x11f442b81930056 0x49e01284690bfe 0x8d405bc0b70fe1 0x17422981270253)))) (q (q (q (w 0xac029405d804a 0x17fc23e88570326 0x124094802508d2 0xae012847d00ba) (w 0x213a029c209011d 0x1164126405d8d52 0x2da047c0250f86 0x49e012847d164a)) (q (w 0x120a094c8c90f89 0x4e601088170866 0x130a0a1c1f30b69 0x20043e888190272) (w 0x23c093804b0252 0x20bc056402b8056 0x9da047c0250c96 0x2dc02484d709b6))) (q (q (w 0x202a024c47d0ffe 0x1a7405640b79066 0x23c024804b016e 0x2b2024c02b004a) (w 0xac02487f50896 0x292a015c7cf004a 0x27c2f085f113fe 0x21940a8840d055e)) (q (w 0x4841f3847d08aa 0x134c01580250ff6 0xfc463c40498056 0x12435b847d08aa) (w 0x12601580250ff6 0x34206810908f5 0x2e840a8819501c6 0x12e22b8617022a)))))) (q (q (q (q (q (w 0xac02484d308fa 0x1ad422b8930811f 0x134c015804908fa 0x574314409f8056) (w 0x38c206847b0bc2 0x115c30b811502a2 0xdac00f825c816f 0xf2c2da401f8652)) (q (w 0x2da00fc457003e 0x1fdc3fc80db0a7e 0x94047809f0ffe 0xac024808d0042) (w 0xac02486e708fa 0xae030812e804b 0x12614e82a50e45 0xc9c1bb833d06c5))) (q (q (w 0x5ea046c50900c2 0x84c044408f858a 0x32044c92f0226 0x9cc313409f973e) (w 0x2de22c86170f86 0x116430b84c30691 0x2af406140b7816e 0x12c0ca8497001a)) (q (w 0x4542698ba110ca 0x2dc025c4590c2e 0x18c258806e816f 0x1bc3cd87ac80df) (w 0x1f3c16c845911a6 0x1f243e780b70fa6 0xbcc22c86170692 0x1f4a037c7cf016e)))) (q (q (q (w 0x1bc5e387d10232 0x116430b8021016e 0xaa037c7cd0f9e 0xfe42b88141042a) (w 0x21641c880cb04d2 0xdac19e85f70a26 0x28bc07581370652 0x11340ca800d00c2)) (q (w 0x153c278861709ca 0x1f3c037822908b2 0x11340ca800c8057 0x1743e8406189ca) (w 0x1f3c22c86170f86 0x2ab445782e880bb 0x1c9c39483c3096e 0x33943ef8cc505ba))) (q (q (w 0x843e587d30a8a 0xac11487cd0f9e 0x1ad40ae405d80ba 0x116430b8b27109e) (w 0xac3e7805d0f92 0x1f3c04c802a80bb 0x1a740ae405d80ba 0x116430b8b27109e)) (q (w 0xae3e7802b00ba 0x27cc3e88ca90fa5 0x942d381870f86 0x11645bf87cf0056) (w 0x10c2012c02b0f9e 0x303c26c402b8bc2 0x22410382b080bb 0x13ac35c806f925e))))) (q (q (q (q (w 0x26605889088113 0x1c62b4856b00e1 0x1f42029c053032d 0x31443e140b78a9e) (w 0x1aa4139806e8187 0x12bc354826e81b7 0x49435487d081d7 0x4263e787c308be)) (q (w 0x42440480db0fe1 0x943e787c703ca 0x4260dc855881b7 0x1f3c22f80eb0fa1) (w 0x1f3c22f810881d7 0x3ac3fe84af01b6 0x943e381e50f8a 0x23e42fb88e681b7))) (q (q (w 0x117c301832506d6 0x2dc68c87d281d7 0x1f1c29681e505ce 0x36c01287c90f9e) (w 0x36e1978558816f 0x1f4205bc0b70f99 0x2dc3e88adb12e6 0x22d205bc7cf004a)) (q (w 0x3ac1b383b70682 0x8419280bd00d2 0xf8431940bd88be 0x65a075c35506f2) (w 0x9405e410983b6 0x2f605b864b0f9e 0x46625d80c30fa5 0x14b406181df0fa5)))) (q (q (q (w 0x943e487c70232 0xc4a061c7cf016e 0x12944c2892b02f2 0xc9406d88b5095a) (w 0x2f4061845f0c96 0x30e3e680b70f9e 0x1f3c22e80db0179 0x1f0a05ec0c30946)) (q (w 0x14b461d87d30882 0x1f3c05b80250f8e 0x13cc1d884f48187 0x154c362842a81b7) (w 0x196208cc0b50166 0x12d445784c10092 0x21bc08c870501b6 0x121c1fe8a6d1812))) (q (q (w 0x1f1406189090a5a 0x1f3c01287c90f8e 0x1f12024c0bd016e 0x1cc05b40bd817a) (w 0x1f3402487c9017a 0x1b5c1578c0e8093 0x263c57785e90bda 0x1f0a05ec1210d6a)) (q (w 0x1243e780c3848a 0x11840ba80fa81b7 0x2dc06d80490f9e 0x2de00e80498f9a) (w 0x2d5206dc15d0521 0x2dc3e240fb86ae 0x169c0c380da816f 0x247a06dc7cf0092)))))))) (q (q (q (q (q (q (w 0x5c208cc5d90a0e 0x8a468380b314da 0x1f2c1fe899b11e6 0x61c3e182a10042) (w 0x7943e780490b4e 0x48601287c7016e 0x1f4c56b807310c5 0x1f1c05b81e50242)) (q (w 0x169c0c387c3004a 0x1ce3e786010092 0x1f0c03980db027d 0x1f3c02485a7030e) (w 0x943e380b703ca 0x12600e87c4804b 0x1892039c1a5019d 0x12f433a40b7833a))) (q (q (w 0x159c40440cf8af6 0x4861f387d081b7 0x2902092c7a70f59 0x946728a8f1592) (w 0xa7c0cd8b74824f 0x23cc217877a825f 0x4261718108826f 0x1a209cc3d50285)) (q (w 0x134c2228369081e 0x187422a8479181e 0x2a8c006413f8686 0x18c00d41438a6e) (w 0x228c55689a48037 0x27c1bc41458e0e 0x2224228808d025a 0x138c084408d91a6)))) (q (q (q (w 0x44c0988155078e 0x142c18e8a790b3e 0x50425988a8813f 0xa616c89190052) (w 0xfda02ec04d00b9 0xfac54a410989c6 0xf1c2718102825b 0x25a0a3ca790a72)) (q (w 0x28a04bc6070fba 0x3d405480f11456 0x42454f837900da 0x44c46982c5025a) (w 0x19ec2e887bc8147 0x2a616c8dab060e 0x116c2c080fd0869 0x3402c807681e3))) (q (q (w 0x4b45e740fd9456 0x3c2084c21f00c6 0x26a078c6a30236 0x15441cf40098012) (w 0x34b46a2847d0246 0x265c280409b839e 0x26020a6cb6d0a16 0x3f20a8c7df0baa)) (q (w 0x22bc6c140fd825a 0x2b2c500415586e6 0x32424b8abd088e 0x134c5d08115177e) (w 0x55e3e683f108aa 0x18c43e68d690091 0x1f2401280110fa6 0xf3c0d5415d82ae))))) (q (q (q (q (w 0x13cc4e1846f0216 0x1c043938aad09ea 0x29c41bc415f8d9e 0x5863ee831d0732) (w 0x7140a780370a61 0x19cc04281610f96 0x1d6c2eb810b0966 0x57c1bd893d13fa)) (q (w 0xb4438086fb01b2 0xc404086cf0322 0x147c05a80b307d2 0x443e986310226) (w 0xa843e1829d054a 0x7432581290f8a 0x55c3e487cd02ba 0xde2040c0250f8e))) (q (q (w 0x12a448b84cf07be 0xe2c10586ab092a 0x3542059c7d108aa 0x1f4c469801b0626) (w 0x2cc3e880250022 0x2d63e387cd0102 0x217c171856502d9 0x44c0378379062a)) (q (w 0x4445d82c511a6 0x1ab411080250f8e 0x2043e880b50f86 0x7bc0a2406f8f9a) (w 0xb640188301090a 0xa7c14c83131422 0x6c3d687c500de 0x23400887d311a6)))) (q (q (q (w 0x20405987c90fa2 0x6e01287c70f9a 0x1f4400d814b0f85 0x24208401b8102) (w 0x20a018c4550022 0x32037c0df01a6 0x154408f806f006a 0x2bc3e1812109ba)) (q (w 0x4542d380311742 0x1f2c2ba84d308aa 0x443e9801b027e 0x11ba018c0250f8e) (w 0x1e6437d8aad01b2 0x21e40c885530e4e 0x19448583e9019e 0xd6318848700aa))) (q (q (w 0xd0c014809f0f85 0xc843e280350fa2 0x6c01887c90b4e 0x943e380110fa6) (w 0x1be09780a880ab 0x181c54f805706f1 0x1b3c386813680af 0x8f201ccd3f0072)) (q (w 0x1bc01c80b700e6 0x1f2c2088575062e 0x1f4c114803500aa 0x169c19087c50022) (w 0xc43e487c70036 0x742ef401b804a 0x9421987c90063 0x44c38440398036)))))) (q (q (q (q (q (w 0x1f142f3847d052e 0x3c49c8d25001a 0xd6436883b90752 0x23646e882df0f86) (w 0x8a45cd840500ca 0x30f433c8573068e 0x18c401c84bb0c72 0x6cc3e8851b0b4e)) (q (w 0x4c3e9400f8036 0x3e012800f0027 0x79400283fd0219 0x3c3e584bb0092) (w 0x4c012801b0072 0x2edc034400f804a 0x1fac60780b106d6 0x177c22d83250926))) (q (q (w 0x6c000840b0866 0x29c0a14013804a 0x18344818c0f093e 0x116c28583250926) (w 0x6c21985df000e 0xca01cc00f004a 0x77c0ac80651aaa 0x102c5d286310aea)) (q (w 0xce01287c90002 0x177c00980f10f85 0x104401987d30866 0x1f2401c87cb004a) (w 0x4e00d800f0f9a 0xe6c0a1805b04bd 0x1834287890311ce 0x192c007850b064a)))) (q (q (q (w 0x1f1401a87d28073 0x3c3e680390006 0x2e201cc0250026 0x1f2c01287cd087a) (w 0x6c00780130072 0x13a40be81cc8093 0x2c409180170b82 0x8a43bd88f30232)) (q (w 0x1f14208860d064a 0x6c01c87cb087a 0x5e00787cd004a 0x240c1b283750089) (w 0x37c027806911ce 0x11608180ff0b42 0x13e47a81391145 0x1eb402783d501d9))) (q (q (w 0x139c1bc837b0212 0x44c02680cb008a 0xbac3258433137e 0x30ec3e980490f86) (w 0x183400b82a5053a 0x8a421e87c5064a 0xe43e5841103c2 0x6c00787cd0026)) (q (w 0x794205400f804a 0x9400d800f0027 0x2a6459c87c2801f 0x1f4c00781730f96) (w 0x2200bc0250022 0x2a144dd400988aa 0x1f2c2ba83c319d6 0x5c3e685490012))))) (q (q (q (q (w 0x3c00884550fa6 0xc400bc7c9004a 0x53200dc7c9004a 0x124c607860d064a) (w 0x5c2ef800f08b6 0x1f4a018c7c9004a 0x1f2c019803980ba 0x6c3e685490062)) (q (w 0x1f2400b87c70bbe 0x25a00bc025001e 0x2a646b387cb052e 0x443e9800f05b2) (w 0x23c3e1401b804a 0x1f1c04087d10036 0x24f4333401b8f9a 0x12ec31885471b12))) (q (q (w 0x1f4c021800507fa 0x4c00e80030f8a 0x9400787cd0036 0xd43e2401b802e) (w 0x443e980170642 0x51a018c0250036 0x245408b80d505a2 0x5043e1820302b6)) (q (w 0x14e401485730b36 0x5c1a18a79063a 0x1f1c00887d30b4e 0x3c012801b0a92) (w 0x111c22880a28053 0x80c3e184b30662 0xf0c29780cb05a2 0x33ac67285751532)))) (w 0x1f4401487cb0292 0x1f1c00887d30062 0x6c2a485a7002e 0x14c00f004a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(1,17114497145),(2,66527433515093),(3,139102516093015),(4,1144046262251430103),(5,37782769222621490269462545),(7,434216),(8,17114521721),(9,8322490455),(10,9335011873578899898409),(11,786485),(13,917557),(14,1974485),(15,616562149574171692366178353200),(16,2040039),(17,9003029034199143260293),(18,983093),(19,1843413),(20,704565),(21,1130524467246309524),(22,16980582617),(23,16979255381),(28,15101239422),(29,2535600816101699329342857269387305),(30,1148538311436017716),(31,972894631460634676),(32,9408839364679943987252),(35,8744716073670656098356),(37,136904298913832),(38,17114554581),(41,56221397012697277078241320),(43,139102852333756),(45,9195020328),(48,1148553159406968964),(49,9731907624),(51,8522958762590473715752),(52,9799016488),(56,1139541007517458564),(59,65894131807253458274287751),(62,140203236384913),(67,633901773564531379452405776424),(68,628949711434274931872489021480),(69,14362312789),(73,7674638251220450508936),(74,9408979022454189727959),(76,81920126541909),(77,7859195762299483152437),(78,2550308883),(80,16019779909550963639263238),(82,12953329760),(85,309521583996816496009446694953),(86,17181909207),(93,10000425012),(94,136904298922177),(95,73752592410659409078820916),(96,10000310324),(97,16711950400),(98,14295408692),(99,117107988676660),(100,1085491220020125856),(102,68727664771117),(103,572024230469443663),(104,6051022999119355945012),(107,529901207450737291282978316430),(109,1013426472713093184),(110,932341890627543176),(114,97868145918004),(115,76774980764686125607600270),(117,981903475754467463),(118,563003285842878544),(121,38388006967750691788636218),(123,76171181955672715442585733),(124,549710667369563436866280407063),(125,1153060609002799268),(126,981881486528626833),(128,136901613223976),(130,8302034752147839107232),(135,38388007003780588386451543),(144,15101075580),(146,106115355779088),(147,2555841132720483132070587149918216),(148,138552692973661),(150,14631444625),(152,139103388934184),(153,103366442139700),(154,11073388584),(156,4169459613798484008977),(157,11611185204),(158,11074052148),(168,563012079385419817),(169,96218475716648),(170,1010196855158165849831354515504),(173,95668719894569),(185,132506655138007),(187,9076798002144061571204),(191,743156067835846697),(194,828753601908244520),(195,16711688304),(196,828759099466383400),(202,1108007568621101203),(207,563017027993190445),(208,123709823819828),(209,38388006873149258003284014),(215,1067454278367510568),(216,468401852191678500),(221,738659064540209212),(228,7449518127),(233,9445746395516713402528),(240,4169432591650964299855),(241,12953559092),(242,8322211925),(252,77078097879507244091424928),(257,8855085734207045771305),(258,8707709969686982205492),(260,97318524297256),(262,9445881518900308132059),(268,999905232027787406),(272,132504104607784),(274,8855301943827497320489),(280,12550823988),(281,12013690932),(283,136902151184436),(288,959372835851370548),(296,5192928283521803777459652706574472),(297,9002857885867223318580),(299,9002839868169239298100),(300,9002857882567748780084),(301,7859236316688711581841),(304,9408839390520346288263),(307,73752407943203821998997544),(310,106115287646248),(316,936836693155217543),(317,136352328261673),(324,123709487611956),(327,76774980764684476340158606),(343,137454054760658),(346,1098981124422664244),(348,134155922341997),(349,9408771827179080302737),(350,1130524467044843668),(351,139101174472756),(353,47832111587335),(357,16980090932),(362,101709120962600),(365,572025879065534511),(369,12953575596),(370,139104396001444),(376,2576175533993429202830648507203628),(393,123154966519841),(398,15503909030),(400,1761493),(405,119861063303365),(406,132506319167540),(409,9002857882566674915380),(411,9445881518898026217662),(424,2007092),(426,13758505095),(431,572010484829167681),(432,882806693041438772),(440,16980582526),(447,1085487371460345989),(449,12685000756),(452,9445872477611964604468),(458,1022420481855488052),(462,1022418281489924148),(476,69827377619015),(479,1035950524204638342),(480,14429610036),(481,572019281996005417),(484,139103322169464),(499,16980385985),(509,628950013665729852574159863860),(516,9408965512754617745598),(520,131956831363177),(521,140754468642868),(528,140204444229684),(529,73751411801016595033145396),(530,1112492474402897972),(531,2535603291679103700820683603165228),(532,990910679573102740),(539,544997683157966889),(543,10000318516),(550,140202229817479),(561,140199410892852),(563,17114800353),(566,139102516609076),(569,139103388934196),(570,139100570148916),(571,15167692852),(580,5192853998652575074272923622055969),(582,616568496471591135718530359348),(588,8117553797861739757620),(592,9335047914476721348704),(597,139103322218702),(614,116556286443604),(622,4686036006805437251688),(628,15168348324),(640,9003029029247045247017),(641,9445746394417134682272),(649,15839297700),(652,15503892517),(654,8302034752147771941024),(656,112713230590088),(657,9002812838873819226164),(662,2039910),(665,139104395730996),(668,1144046262251348174),(677,534855082268683806469490794558),(683,314469716601659354334378688532),(713,4685968447862754254886),(751,123709421158521),(789,140754200232120),(796,572025878663061551),(804,138554573168781),(807,14430150790),(868,216055242866692),(883,136905372737751),(894,9335016377178527531072),(903,4686035995257477783604),(906,986405429000274068),(907,3350821),(931,549710667369640007405794762793),(935,1153045214095073440),(939,69826370871318),(948,4169450606598088564777),(949,120960574455955),(960,76171329727817776872530084),(972,37783101318059662709833774),(973,508960088569397265),(981,69825498669118),(983,572019281995571222),(984,1080969473349263401),(987,77380144722798345056018524),(1009,999917878962077875),(1051,1139548160517644476),(1052,69827377741886),(1073,14563606624),(1074,1013431976446238880),(1080,1139547611097399511),(1082,17114325164),(1085,7932847631706153353351),(1088,1121520016703504534),(1090,118210855846020),(1094,122060287959175),(1101,3557064724),(1112,1139529467276443796),(1114,14832804046),(1119,1108004270019068039),(1128,1153061708514320556),(1129,16980336855),(1131,4169450606599229218833),(1136,508942496181854240),(1138,69827377725500),(1139,9298258023415256064196),(1143,69823350849574),(1144,136905708208312),(1145,4026966052),(1153,9298258023415256023236),(1157,69827377856604),(1166,405366852517666820),(1171,124259109470341),(1183,4132561614353581309996),(1200,4169450606599229415441),(1221,4612194978517299503121),(1233,1148531716178313370),(1238,1040445876286398599),(1245,495453140528185385),(1250,77380144799408473029337248),(1275,131951059410985),(1281,69827377872958),(1282,140754200305848),(1297,122609976590540),(1305,136904298913985),(1307,134156593676493),(1312,4648867771589467684908),(1325,4685941425713019625513),(1326,571991791386394668),(1340,15973802199),(1343,468396903785209861),(1347,572024229395554366),(1351,544992182982221832),(1361,14765695123),(1370,572010483352412177),(1386,9445881521099734130863),(1389,16980295892),(1406,4169450606599229276177),(1410,107761266991175),(1412,16577495204),(1423,140204712829121),(1427,16711868600),(1462,15503892644),(1463,15839436964),(1471,140204444623064),(1477,1121530463808921815),(1483,572024230469492801),(1485,572025878663061569),(1487,118761685901447),(1488,15101255815),(1490,572025879736934462),(1505,1135039063399170237),(1527,9335065929974743187652),(1529,9335178535360133562461),(1530,617050326775963686),(1565,4686036006804967399511),(1573,120960574963860),(1601,5838782483),(1612,307043285955930541509908742220),(1624,963887429252333654),(1636,495453140527923222),(1647,572025878663061566),(1650,56629010014249),(1655,68723436593172),(1657,9445881521099197178046),(1658,8191210144476200812679),(1671,122604069830694),(1694,16980304085),(1696,508942496182009897),(1716,563017030140862524),(1768,8523595835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596368 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x4c67780b10135 0xa421b87c5064a 0xc600780250036 0x2bf42bc80ed0f31) (w 0x27dc3d6820307aa 0x8c07a40338b4e 0x240c28785010736 0x142c192860d0226)) (q (w 0x226c47980b1052e 0x1f1432585a70a32 0x10dc009803b0f86 0x6c0148017001e) (w 0x4e40504023804a 0x49c52081c90362 0x30ec6728c830062 0xec01187cb0292))) (q (q (w 0x10dc0a882290586 0x6c2a480290026 0x3e012800f002e 0x5e38a825b06f1) (w 0x3c275866d07f5 0x3c16588368037 0x116c473803e8047 0x3c2858351064a)) (q (w 0x114458488be804b 0x4d420383250c9e 0x9b41204029801e 0x1d5c065854a8063) (w 0xfea01ac57505b2 0x3c179861f09d6 0x116c5f7403b8cda 0x14a458285ae8087)))) (q (q (q (w 0x21d403184090ae6 0xec40a89610f6a 0xee00388110a86 0x1bf415f826d0729) (w 0x141c021880d0076 0x15ac2b485f10bee 0x2c2465884e90aa2 0x105400e832516de)) (q (w 0x1f440038029026a 0x34f43e84029801e 0x5600780148077 0x1c200dc61f0035) (w 0x8c07e85fb017e 0xaf41858c4b01ea 0x104c55181130932 0xd44257846d018a))) (q (q (w 0x6c00782bf064a 0x5200dc7d1003a 0x6c40a8029163e 0x5601d87d1000e) (w 0x2034250800f0341 0x1f44003803b002a 0x3c08088f0800f 0x1e00387ce802b)) (q (w 0x3c09a86ab01f5 0x8c02384288037 0x12bc06282cb1162 0x12bc062802b001e) (w 0x3142164023801e 0xc9401f88e70bee 0x1c22f80228053 0x2db43e540078fa2))))) (q (q (q (q (w 0xb6400e87cd174a 0x3c09a80070f86 0xae1ca85108047 0x3c09a80310045) (w 0xc619087c68047 0x2e5c012c0250f95 0x2e6c3e4801d0f9a 0x18c432587c30062)) (q (w 0x2bf4092403b800e 0x3bc3cc81e701c2 0x44c23e8481062a 0xb440d180c503c6) (w 0x18e406786b91ba2 0x192c27584bb19be 0x1f3417986310cda 0x15d4087403f801e))) (q (q (w 0x78c00b40438a92 0x10c0124045801e 0x1f342a4803f0f92 0xec3e78031003a) (w 0x8e003864b0046 0xaf42cc82ef19e5 0x5c19588b50706 0x249a00bc00f009a)) (q (w 0x14a012c00f027a 0x44415a80e500c6 0xd444b087ad018a 0x15445b684110f9a) (w 0x192c00e8b6f0c92 0x4d427485f9000e 0xb541204031801e 0x3c09a80310f86)))) (q (q (q (w 0x9e01387cf0f92 0x1f40628111002d 0x2ac36187ad0f96 0x1f2432582f30016) (w 0x8c3e980110f8e 0x743e68549000e 0x2e00787cf004e 0x55402887170255)) (q (w 0x3b4547816b031a 0x2141ea82010066 0x3c2a481e10292 0x86402080d6802f) (w 0x4b4273807b0576 0x31408e804d008a 0x5c3d6800f05d6 0x1f0c3e980110f8e))) (q (q (w 0x31c3b5800c8023 0xe6c46b87ad135a 0x239c28789030aa2 0x443e5850b004a) (w 0xc943e685490016 0x9c3258351003a 0x1c3e780230f92 0x2e0118039001e)) (q (w 0xa2008cb7f0fa5 0x3c003864b06a2 0x1e005845f003a 0x3c1a88bf30409) (w 0x157417285f10596 0x344485400b801e 0x2c3e881290376 0x1f3c3e280030fa6)))))) (q (q (q (q (q (w 0x5e0078135000e 0x138c03d8209051d 0x444133805701fa 0xd4416588d30782) (w 0x1f4c16c82f3001e 0x7600387cf0006 0x4a40338ba50f95 0x1e6c3d6801d0fa2)) (q (w 0x1f3400187d305b2 0x1f1c00b87cf0f8a 0x1d1a00bc00f000e 0x7616c81491a1e) (w 0x1af424387b71405 0x39a011c4eb0fa2 0x1d402c80dd09c6 0xb2c006805701aa))) (q (q (w 0x3c23a88d30222 0xfd4011800b027a 0x1f143e982d905e6 0x3c3e780070006) (w 0xc3e98ab50f5a 0x1c3e787c704f6 0x3ca005c2f3002e 0x20e4501829b096e)) (q (w 0x4a416c88e51216 0xc3e887cd0fa6 0x16443d4023800e 0x8940e881d501aa) (w 0xb2c07e81330712 0x41c189847511a6 0x1f4c0ff82d90602 0x5c011827b0f9a)))) (q (q (q (w 0x2c00380030d82 0x1f1c00784eb05e6 0x78c211400b8f9e 0x1f0c110818900b6) (w 0x3c16a813506a2 0x38c03f8378802f 0x24fc07f810306f6 0x2a1c3d580d50966)) (q (w 0xf0452e800d1072 0x3c0d486310226 0x81409d813d05c6 0x35a448582970aa2) (w 0x18c43e281290f86 0x1c00187d30fa2 0x1f0a011c00f0b4e 0x8e00780230a66))) (q (q (w 0x9600380030111 0x340cb81530309 0x8c4098847700d2 0xafc12983950466) (w 0x3c09a8351004a 0x1f1c011802585aa 0x9e007800b0f86 0x6448e870f0f55)) (q (w 0x154c2ab82f10832 0x18c448580cf019a 0xc3e987d10252 0x6600780070f8a) (w 0xf0c25e84ed1931 0x44c67a40298aea 0x166c1e382e302b6 0x14e453c8473078a))))) (q (q (q (q (w 0xa43e5850b063a 0x1c3e2847f090a 0xa6007864b0f9a 0x1d4453f809d0d91) (w 0xdc2eb83390836 0x1ebc4dd852b097a 0x15242ba81490786 0x56c08b8cf48063)) (q (w 0x166c1e382e30406 0x29e42398573078a 0x1f2c285831d0a72 0x1f4c00c80290062) (w 0x8c3e685490f86 0x1c3e280030f8e 0x1f3c0058027001e 0x1f4c5cd80128017))) (q (q (w 0x6600580070006 0xd440d681af0055 0x8e00781350312 0xae200cc0190f9d) (w 0x106448587cb0636 0xff41a880170a8e 0x1f4c0028013090e 0x3c00387c50006)) (q (w 0x1f3421b8024800b 0x1c3e287c3000a 0x1f3c00780190016 0x2e199800c800b) (w 0x7943e388710f99 0x1f44003802d0f8a 0x1c3e24013800a 0x22345cf8a228033)))) (q (q (q (w 0xd4451b8477001a 0x10fc0054025801e 0x942fc85f7117e 0x3c1a882970782) (w 0x116400886310cae 0x2e00c84870c2e 0xcb443a88d1066d 0x460078351146e)) (q (w 0x118c09d85610409 0x442f88ad50706 0xd7c3e986130d32 0x61c3e1800b0f8e) (w 0x4c0028019090e 0x1f2a005c7cd001e 0x840168011891a 0x1f44005800f0c2e))) (q (q (w 0x1400c81e50f8e 0x4e00287d106e2 0x1afc056835f0f8d 0xbcc2d384eb0cda) (w 0x196421f8522804f 0x11dc28985f90aa2 0x184226813d0652 0x185c05684590d7e)) (q (w 0xbcc2d384eb06a2 0xd82014c00f0c96 0x4d402d835d087e 0x744231402b801e) (w 0xac0c48023030a 0x184c00a800f026a 0x3c00281010fa6 0xca4020800c8047))))))) (q (q (q (q (q (q (w 0x3ac1b4836b077e 0xae007812d0222 0xac0fc82d111c1 0x7fc2d3811117ea) (w 0xc63e585450292 0xde411284e704c1 0x9e41aa807700d6 0x11da019c12d0222)) (q (w 0x104128800d0be2 0xde201bc00f0222 0xdc27383bf0a42 0x188401bc20d0066) (w 0x262c3d68bf50062 0x1f4c0a485450c26 0xbcc2d380210f96 0x121c014864b004e))) (q (q (w 0xcc006403183fe 0xe7401e823308ee 0x5fc007835104ae 0x262c3d68bf50132) (w 0x1f2c3e981490a8a 0x1f1c01181ff0062 0xbcc2d380210052 0x4c3258027090e)) (q (w 0x4e002800b0032 0x2c9c3e3835f0045 0x3c00c80050202 0x185c00883708047) (w 0x1f440f2802d0f8e 0x3da008c00f0042 0x10fc09e832900be 0xf0435f844d001a)))) (q (q (q (w 0x9e00780ad08b2 0xf2014cbf50055 0x2fd2015c00f0132 0x268c1bc402d8292) (w 0x1e4048806d01d2 0xcc31081330706 0x4b4014802d006e 0xd7c3e986130056)) (q (w 0x5242a280270f8e 0x4432587cb0626 0x84275802303fe 0x6400585a7000a) (w 0x3c009810705e6 0x1f4c61d81e48023 0x8dc59384210f8e 0x4429687c3001e))) (q (q (w 0x1600580050032 0x2e02c805f0019 0x21a008c00f0781 0x1aac00d84ab07c6) (w 0x4e00780050f92 0x8ca00dc00f04b1 0x3c1a84023801e 0xa6007813c804f)) (q (w 0x1092015c00f03c5 0x3c21f402d801e 0xce00784768063 0x30201bc00f0175) (w 0x3c1444039801e 0xf600781008077 0x1f32007c00f0269 0x72009c7d10026))))) (q (q (q (q (w 0x1b9c3e187cf08aa 0x1c3e48adb0242 0x1f3400987d1000a 0x2b6c04a87d28027) (w 0x1400380270f92 0x4e3e680130fa2 0xdc442805b06d1 0x9200ec0390062)) (q (w 0x8e22a85f90046 0x1a4006849706fd 0x41c0088ba10192 0x8c00d829705fe) (w 0x3c1f88455003a 0xb6400287c9004e 0x2e2c3e780030fa6 0x1c00287c9004e))) (q (q (w 0xf45024011802e 0x1f1c00087cf0d62 0x6400287c90022 0x176c11684268023) (w 0x23bc16d83b9033e 0x18c40a48a5b05b2 0x271428140178a8e 0x11543e486b7014a)) (q (w 0xc3e980170f86 0x4c00386e70f9e 0x4400287c90032 0xabc08a81d28023) (w 0x17ac2f68027146e 0x1ac401386230bd2 0x443180010f9e 0x143e480110f8e)))) (q (q (q (w 0x1e0458440118032 0x1f32009c5eb005a 0x143e440118022 0x40b987c6802f) (w 0x643e580210f9e 0x204200ec0170022 0x20a400180010012 0x5c00e88210042)) (q (w 0x600380190022 0x144c2fc8bc30035 0xc401483290066 0x2e8408a803b10ca) (w 0x104401a401189a6 0x169c3e184550f96 0x1f4400b83e70002 0x19b400085a70012))) (q (q (w 0x5c3e883c9002e 0x17dc19481768033 0x144428984d30bd6 0x401384dd0aa2) (w 0x169c208801708aa 0x1f2c2ba8019001e 0x12c3e7401d8002 0x169c0048017003a)) (q (w 0x7600b866d0002 0x1aec22a874f0209 0x12cc00085a705e6 0x12243b480f308ca) (w 0x3504180829b020e 0x280c35d88390966 0x19b42d3861f0a92 0xb64179864b002e)))))) (q (q (q (q (w 0x400c801d03fe 0x208c22b80108043 0x8432585a7004e 0x400c8631172e) (w 0x42d38009002e 0x3322008c0170cda 0x15d422a84d301f2 0x1472010c7cb0292)) (q (w 0x17d42fd87e3055e 0xec01880290036 0x134c08d80270056 0x8200dc4551742) (w 0x400b801d0a92 0x169c00b866d0012 0x28cc41140218002 0x6c3fd40238fee))) (q (q (w 0x6e00b80110042 0xfcc00580931101 0x79c3d885f70c92 0xca400f80330a26) (w 0x2e840ca800d0052 0x185c22b8a3309a6 0x169c2ba85450036 0x400c864b003a)) (q (w 0x24011400b802e 0x19b400085a70016 0x260108011002e 0x2400b80070bbd) (w 0xb435387808017 0x5431585eb1612 0x9c4038461007a 0x52006c00f000e)))) (q (q (q (w 0x3c013803d0026 0x1f1c431802f0f9e 0x2c0068009000a 0x3600085a7002e) (w 0x1fc2007c59301b5 0x3c3188b97017a 0x11840a485750a8a 0x3e0038807099a)) (q (w 0x14b4008c00b0f9d 0x3c0458631172e 0x2c0008017001a 0x30c00840018012) (w 0x1f4a000c001002e 0x1c00087cf0006 0x119c00087d28007 0x180050f92))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h114 h116 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596368 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4115,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1201,(R u57 Z2074 57),(R u121 (R u114 Z2974 114) 121)⟩,⟨(R u79 Z346 79),(R u21 Z1456 21),Z2332,Z3245⟩,⟨(R u79 Z774 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2485,Z3469⟩,⟨(R Z1037 u116 116),(R u37 Z1908 37),Z2824,Z3767⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4150,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1226,Z2144,Z3097⟩,⟨(R u1 Z415 1),Z1513,Z2367,Z3299⟩,⟨(R u78 Z819 78),(R u100 Z1749 100),Z2604,Z3519⟩,⟨(R u21 Z1081 21),Z1957,(R Z2855 u117 117),Z3854⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2201,(R u121 Z3138 121)⟩,⟨(R u78 Z502 78),(R u78 Z1540 78),Z2399,Z3315⟩,⟨Z936,(R u100 Z1798 100),Z2646,Z3613⟩,⟨(R u21 Z1131 21),(R u101 Z1996 101),Z2900,(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨(R u100 Z183 100),(R u27 Z1355 27),(R u100 Z2266 100),Z3205⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1577 u15 15),Z2425,Z3372⟩,⟨Z992,(R (R u100 Z1865 100) u116 116),(R u114 Z2792 114),Z3666⟩,⟨(R u85 Z1170 85),(R u100 Z2044 100),(R u121 Z2931 121),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4122,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1214,(R u121 Z2096 121),(R u121 Z2978 121)⟩,⟨(R Z375 u136 136),(R u85 Z1475 85),Z2343,Z3260⟩,⟨Z797,Z1643,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3473⟩,⟨(R Z1041 u116 116),(R u37 Z1913 37),(R Z2832 u53 53),Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4162,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2165,(R Z3102 u116 116)⟩,⟨(R u65 Z434 65),(R Z1524 u14 14),(R u78 Z2371 78),Z3303⟩,⟨(R (R Z906 u17 17) u50 50),(R u114 (R u100 Z1754 100) 114),(R (R Z2615 u59 59) u179 179),Z3525⟩,⟨(R u21 Z1085 21),(R u37 Z1961 37),Z2862,Z3871⟩⟩,⟨⟨(R u65 Z129 65),Z1322,Z2219,(R Z3155 u117 117)⟩,⟨(R Z509 u76 76),Z1544,Z2409,Z3319⟩,⟨(R u27 Z945 27),Z1808,Z2665,Z3637⟩,⟨(R u21 Z1142 21),Z2009,(R Z2908 u116 116),(R (R Z3931 u12 12) u76 76)⟩⟩,⟨⟨Z286,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3209⟩,⟨(R u78 Z705 78),Z1588,Z2429,Z3412⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R u100 Z1869 100) u116 116),(R u114 Z2796 114),Z3696⟩,⟨Z1187,(R u100 Z2049 100),(R u121 Z2935 121),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4129,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1218,(R u121 Z2109 121),(R u121 Z2982 121)⟩,⟨Z401,(R u85 Z1490 85),(R Z2354 u14 14),Z3291⟩,⟨(R u79 (R u78 Z805 78) 79),Z1654,(R (R u114 Z2589 114) u116 116),Z3491⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1934 101),Z2840,Z3813⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4166,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u121 Z1268 121),Z2169,(R u57 Z3106 57)⟩,⟨Z459,(R u78 Z1529 78),(R u78 Z2375 78),Z3307⟩,⟨(R u114 Z922 114),Z1765,(R (R Z2620 u59 59) u179 179),Z3601⟩,⟨(R u85 Z1107 85),(R u37 Z1972 37),(R (R Z2881 u64 64) u184 184),Z3903⟩⟩,⟨⟨Z153,Z1335,(R u100 Z2251 100),Z3178⟩,⟨(R (R Z534 u12 12) u15 15),Z1553,Z2414,Z3325⟩,⟨(R Z959 u17 17),(R u100 Z1845 100),Z2753,Z3644⟩,⟨(R u85 Z1156 85),Z2025,(R u57 Z2923 57),(R (R Z3938 u12 12) u76 76)⟩⟩,⟨⟨(R Z296 u69 69),Z1435,(R u101 Z2304 101),Z3227⟩,⟨(R u78 Z721 78),(R Z1601 u91 91),Z2444,Z3424⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1879 37),(R Z2803 u117 117),Z3747⟩,⟨Z1191,(R u100 Z2054 100),(R u121 Z2939 121),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4137,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1222,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨Z405,Z1501,Z2361,Z3295⟩,⟨(R u79 Z812 79),Z1658,(R (R u114 Z2593 114) u116 116),Z3500⟩,⟨Z1076,(R u101 Z1938 101),Z2850,Z3821⟩⟩,⟨⟨(R u1 Z104 1),Z1288,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R (R Z481 u12 12) u14 14),(R u78 Z1536 78),Z2387,Z3311⟩,⟨Z926,(R (R Z1787 u33 33) u36 36),(R Z2642 u116 116),Z3609⟩,⟨(R u85 Z1112 85),(R u101 Z1986 101),Z2887,Z3914⟩⟩,⟨⟨(R u100 Z174 100),Z1339,(R u100 Z2257 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u27 Z1560 27),(R u79 Z2418 79),Z3351⟩,⟨Z981,(R u100 Z1851 100),(R (R Z2776 u50 50) u53 53),Z3651⟩,⟨(R u85 Z1166 85),(R Z2033 u36 36),(R u57 Z2927 57),Z4024⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1444 u76 76) u91 91),(R u101 Z2320 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z755 79),Z1614,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3441⟩,⟨Z1023,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2813,Z3755⟩,⟨Z1195,Z2061,(R u121 Z2943 121),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4117,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1202,(R u57 Z2076 57),(R u121 Z2975 121)⟩,⟨(R Z349 u69 69),(R u21 Z1461 21),Z2335,Z3246⟩,⟨(R u79 Z775 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2486,Z3470⟩,⟨(R Z1038 u116 116),(R u37 Z1910 37),(R Z2827 u53 53),Z3769⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4151,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1227,Z2152,(R Z3099 u116 116)⟩,⟨(R u1 Z417 1),Z1515,(R u78 Z2368 78),Z3300⟩,⟨Z883,(R u114 (R u100 Z1750 100) 114),Z2606,Z3521⟩,⟨(R u21 Z1082 21),Z1958,(R Z2856 u117 117),Z3866⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2205,(R u121 Z3143 121)⟩,⟨(R u78 Z503 78),Z1541,(R Z2404 u15 15),Z3316⟩,⟨(R u27 Z941 27),(R u100 Z1799 100),Z2652,Z3632⟩,⟨(R u21 Z1133 21),(R u101 Z1997 101),Z2901,(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨(R u100 Z186 100),(R u27 Z1358 27),(R Z2272 u76 76),Z3206⟩,⟨(R u79 (R u78 Z648 78) 79),(R u79 Z1582 79),(R u79 Z2426 79),Z3375⟩,⟨Z996,(R u100 Z1866 100),Z2793,Z3668⟩,⟨(R u85 Z1171 85),Z2045,(R u121 Z2932 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4123,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1215,(R u121 Z2100 121),(R u121 Z2979 121)⟩,⟨(R Z376 u136 136),(R u85 Z1481 85),Z2346,Z3261⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z1650,(R u121 (R u114 Z2516 114) 121),Z3475⟩,⟨(R u21 Z1044 21),(R u37 Z1914 37),Z2837,Z3794⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4163,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1242 57),Z2166,(R Z3103 u116 116)⟩,⟨(R u65 Z449 65),(R Z1525 u14 14),Z2372,Z3304⟩,⟨(R (R Z908 u17 17) u50 50),(R u114 Z1755 114),(R (R Z2616 u59 59) u179 179),Z3545⟩,⟨(R u85 Z1103 85),(R u37 Z1969 37),Z2869,Z3872⟩⟩,⟨⟨(R u65 Z130 65),Z1325,Z2220,Z3158⟩,⟨Z512,(R u78 Z1545 78),Z2411,Z3321⟩,⟨Z946,Z1810,(R Z2669 u50 50),Z3639⟩,⟨(R u21 Z1143 21),Z2011,Z2909,(R (R Z3933 u12 12) u76 76)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3210⟩,⟨(R u78 Z718 78),(R u79 Z1589 79),Z2435,Z3417⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R u100 Z1870 100) u116 116),(R u114 Z2797 114),Z3742⟩,⟨Z1188,(R u100 Z2050 100),(R u121 Z2936 121),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1219,(R Z2112 u97 97),(R u121 Z3026 121)⟩,⟨Z402,(R u85 Z1493 85),Z2356,Z3292⟩,⟨(R u79 (R u78 Z806 78) 79),Z1655,(R (R u114 Z2590 114) u116 116),Z3493⟩,⟨(R u85 Z1060 85),(R u101 Z1935 101),Z2841,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4167,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1271 121),Z2170,(R u57 Z3111 57)⟩,⟨Z469,Z1530,Z2382,Z3308⟩,⟨Z923,Z1782,Z2636,Z3602⟩,⟨(R u85 Z1108 85),(R u37 Z1973 37),(R Z2882 u184 184),Z3907⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1336,Z2252,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z551 79),(R u27 Z1554 27),(R u79 Z2415 79),Z3326⟩,⟨Z968,(R u100 Z1846 100),Z2767,Z3645⟩,⟨(R u85 Z1157 85),Z2026,(R u57 Z2924 57),(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1438,(R u101 Z2307 101),Z3231⟩,⟨(R u78 Z722 78),Z1606,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3427⟩,⟨Z1016,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2806,Z3749⟩,⟨Z1192,(R u100 Z2055 100),(R u121 Z2940 121),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4138,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1223,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨Z406,Z1504,(R u78 Z2362 78),Z3296⟩,⟨(R u79 Z813 79),Z1712,Z2594,Z3505⟩,⟨(R u21 Z1077 21),(R u101 Z1939 101),Z2851,Z3823⟩⟩,⟨⟨(R u65 Z116 65),Z1305,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3129 u53 53)⟩,⟨(R u78 Z491 78),Z1537,Z2388,Z3312⟩,⟨(R u114 Z927 114),(R (R Z1788 u33 33) u36 36),(R Z2643 u116 116),Z3610⟩,⟨Z1128,(R u101 Z1987 101),Z2888,Z3915⟩⟩,⟨⟨(R u100 Z177 100),Z1340,(R u100 Z2260 100),Z3198⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1562,Z2420,Z3352⟩,⟨(R (R Z983 u81 81) u91 91),(R u100 Z1855 100),(R (R Z2778 u50 50) u53 53),Z3661⟩,⟨(R u85 Z1167 85),(R Z2034 u36 36),(R u57 Z2928 57),Z4025⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1445 u76 76) u91 91),Z2325,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z771 79),Z1620,Z2482,Z3446⟩,⟨Z1026,Z1905,Z2814,Z3756⟩,⟨Z1197,Z2064,(R u121 Z2944 121),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4120,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1206,(R u57 Z2080 57),(R u121 Z2976 121)⟩,⟨Z353,(R u21 Z1462 21),Z2340,Z3258⟩,⟨(R u79 Z776 79),Z1637,Z2487,Z3471⟩,⟨(R Z1039 u116 116),(R u37 Z1911 37),(R Z2829 u53 53),Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4152,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1230,Z2154,(R Z3100 u116 116)⟩,⟨(R u1 Z420 1),Z1518,Z2369,Z3301⟩,⟨Z894,(R u114 (R u100 Z1752 100) 114),Z2610,Z3522⟩,⟨(R u21 Z1083 21),(R u37 Z1959 37),(R Z2858 u117 117),Z3867⟩⟩,⟨⟨(R u65 Z127 65),Z1316,Z2217,(R u121 Z3144 121)⟩,⟨(R u78 Z504 78),(R u78 Z1542 78),(R Z2406 u15 15),Z3317⟩,⟨Z943,(R u100 Z1800 100),Z2654,Z3633⟩,⟨(R u21 Z1140 21),(R u101 Z1998 101),(R Z2906 u116 116),(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2276,Z3207⟩,⟨(R u78 Z650 78),Z1583,(R u79 Z2427 79),Z3384⟩,⟨Z1001,(R (R u100 Z1867 100) u116 116),Z2794,Z3670⟩,⟨Z1180,Z2047,(R u121 Z2933 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4124,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1216,(R u121 Z2102 121),(R u121 (R u114 Z2980 114) 121)⟩,⟨(R Z377 u136 136),(R u85 Z1484 85),(R Z2351 u14 14),Z3262⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1651,(R u114 Z2586 114),Z3488⟩,⟨(R u21 Z1046 21),(R u101 Z1932 101),Z2838,Z3800⟩⟩,⟨⟨⟨Z87,Z4164,Z87,Z87⟩,(R u57 (R u27 Z1248 27) 57),Z2167,(R Z3104 u116 116)⟩,⟨(R u65 Z450 65),(R Z1526 u14 14),(R u78 Z2373 78),Z3305⟩,⟨Z920,Z1756,(R (R Z2618 u59 59) u179 179),Z3547⟩,⟨(R u85 Z1104 85),(R u37 Z1970 37),Z2875,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨Z139,Z1328,Z2221,Z3166⟩,⟨(R u27 Z528 27),(R u78 Z1546 78),(R u79 Z2412 79),Z3322⟩,⟨(R u27 Z954 27),Z1811,(R (R Z2670 u36 36) u50 50),Z3641⟩,⟨(R u21 Z1144 21),Z2019,(R Z2910 u116 116),(R (R Z3936 u12 12) u76 76)⟩⟩,⟨⟨(R u78 Z288 78),Z1431,(R u37 Z2290 37),Z3211⟩,⟨(R u78 Z719 78),(R u79 Z1595 79),Z2437,Z3418⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1873 37),(R u114 Z2798 114),Z3745⟩,⟨Z1189,Z2051,(R u121 Z2937 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4132,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1220,Z2117,(R u121 Z3027 121)⟩,⟨Z403,Z1496,Z2358,Z3293⟩,⟨(R u79 (R u78 Z807 78) 79),Z1656,(R (R u114 Z2591 114) u116 116),Z3495⟩,⟨(R u85 Z1066 85),(R u101 Z1936 101),Z2842,Z3817⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1280 121),Z2188,(R u57 Z3112 57)⟩,⟨Z479,(R u78 Z1532 78),Z2383,Z3309⟩,⟨(R u114 Z924 114),Z1784,Z2639,Z3604⟩,⟨(R u85 Z1109 85),(R u37 Z1974 37),(R (R Z2884 u64 64) u184 184),Z3908⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z1337,(R u100 Z2254 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z556 79),Z1557,Z2416,Z3327⟩,⟨Z969,(R u100 Z1848 100),Z2768,Z3647⟩,⟨(R u85 Z1158 85),Z2031,(R u57 Z2925 57),Z4017⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1441 u76 76) u91 91),(R u101 Z2311 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z723 78),Z1608,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3428⟩,⟨Z1017,(R u101 Z1889 101),Z2811,Z3752⟩,⟨Z1193,(R u100 Z2056 100),(R u121 Z2941 121),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4139,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1224,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R u1 Z408 1),Z1507,(R u78 Z2365 78),Z3297⟩,⟨(R u78 Z817 78),Z1730,Z2595,Z3506⟩,⟨(R u21 Z1078 21),(R u101 Z1940 101),Z2852,Z3824⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨(R u78 Z492 78),(R u78 Z1538 78),Z2390,Z3313⟩,⟨(R u114 Z929 114),(R u100 Z1796 100),(R Z2644 u116 116),Z3611⟩,⟨Z1129,(R u101 Z1988 101),Z2893,Z3917⟩⟩,⟨⟨Z179,(R u27 Z1352 27),Z2261,Z3200⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u27 Z1566 27),(R u79 Z2421 79),Z3353⟩,⟨Z989,(R u100 Z1859 100),(R u114 Z2790 114),Z3663⟩,⟨(R u85 Z1168 85),(R u100 Z2042 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4027⟩⟩,⟨⟨(R u79 Z343 79),(R u21 Z1449 21),Z2329,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 Z772 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2483,Z3447⟩,⟨Z1029,(R u37 Z1906 37),Z2815,Z3757⟩,⟨Z1199,(R u57 Z2067 57),(R u121 Z2945 121),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4121,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1213,(R u121 Z2093 121),(R u121 (R u114 Z2977 114) 121)⟩,⟨Z370,(R Z1470 u157 157),Z2341,Z3259⟩,⟨Z777,Z1639,Z2488,Z3472⟩,⟨(R Z1040 u116 116),(R u37 Z1912 37),(R Z2830 u53 53),Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4153,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1235,Z2164,Z3101⟩,⟨(R Z429 u137 137),(R Z1521 u14 14),(R u78 Z2370 78),Z3302⟩,⟨Z897,(R u100 Z1753 100),Z2613,Z3524⟩,⟨(R u21 Z1084 21),(R u37 Z1960 37),Z2859,Z3868⟩⟩,⟨⟨(R u65 Z128 65),Z1319,Z2218,(R u121 Z3150 121)⟩,⟨Z505,(R u78 Z1543 78),(R Z2408 u15 15),Z3318⟩,⟨(R u27 Z944 27),(R u100 Z1801 100),Z2656,Z3635⟩,⟨(R u21 Z1141 21),(R u101 Z2000 101),(R Z2907 u116 116),(R (R Z3930 u12 12) u76 76)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3208⟩,⟨(R u79 Z660 79),(R u79 Z1587 79),(R u79 Z2428 79),Z3385⟩,⟨Z1002,(R (R u100 Z1868 100) u116 116),Z2795,Z3694⟩,⟨Z1182,(R u100 Z2048 100),(R u121 Z2934 121),Z4041⟩⟩⟩,⟨⟨⟨⟨Z35,Z4126,Z35,Z35⟩,Z1217,(R u121 Z2106 121),(R u121 (R u114 Z2981 114) 121)⟩,⟨Z400,(R u85 Z1487 85),(R Z2353 u14 14),Z3263⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),Z1653,(R (R u114 Z2588 114) u116 116),Z3489⟩,⟨(R u21 Z1050 21),(R u101 Z1933 101),Z2839,Z3810⟩⟩,⟨⟨⟨Z88,Z4165,Z88,Z88⟩,(R u57 (R u27 Z1251 27) 57),Z2168,Z3105⟩,⟨Z455,Z1527,(R u78 Z2374 78),Z3306⟩,⟨Z921,(R u114 Z1758 114),(R (R Z2619 u59 59) u179 179),Z3598⟩,⟨(R u85 Z1106 85),(R u37 Z1971 37),(R (R Z2880 u64 64) u184 184),Z3900⟩⟩,⟨⟨Z141,Z1331,Z2222,Z3168⟩,⟨(R u27 Z532 27),Z1548,Z2413,Z3323⟩,⟨(R u27 Z956 27),(R Z1817 u97 97),(R (R Z2671 u36 36) u50 50),Z3642⟩,⟨(R Z1154 u151 151),Z2020,(R Z2911 u116 116),(R (R Z3937 u12 12) u76 76)⟩⟩,⟨⟨(R u78 Z290 78),Z1433,(R Z2299 u173 173),Z3225⟩,⟨(R u78 Z720 78),(R u79 Z1599 79),Z2439,Z3420⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1875 37),Z2799,Z3746⟩,⟨Z1190,Z2053,(R u121 Z2938 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4134,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1221,Z2135,(R u121 Z3028 121)⟩,⟨Z404,Z1500,(R u78 Z2359 78),Z3294⟩,⟨(R u79 Z811 79),Z1657,(R u114 Z2592 114),Z3496⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1937 101),Z2849,Z3820⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1282 u81 81) u91 91),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R (R Z480 u12 12) u14 14),Z1533,Z2385,Z3310⟩,⟨(R u114 Z925 114),Z1785,(R Z2641 u116 116),Z3608⟩,⟨(R u85 Z1111 85),(R u101 Z1985 101),(R (R Z2885 u64 64) u184 184),Z3909⟩⟩,⟨⟨Z173,Z1338,Z2255,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z562 u76 76) u91 91),(R u27 Z1558 27),(R u79 Z2417 79),Z3328⟩,⟨Z972,(R u100 Z1849 100),Z2769,Z3649⟩,⟨(R u85 Z1159 85),(R Z2032 u36 36),(R u57 Z2926 57),Z4019⟩⟩,⟨⟨Z333,(R (R Z1443 u76 76) u91 91),(R u101 Z2317 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z754 79),Z1609,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3430⟩,⟨Z1020,(R u101 Z1895 101),Z2812,Z3754⟩,⟨Z1194,Z2057,(R u121 Z2942 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1225,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3052⟩,⟨(R u1 Z414 1),Z1511,Z2366,Z3298⟩,⟨(R u78 Z818 78),(R (R (R Z1735 u33 33) u36 36) u50 50),Z2600,Z3517⟩,⟨(R u21 Z1080 21),(R u101 Z1941 101),(R Z2853 u117 117),Z3825⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2200,(R u121 Z3137 121)⟩,⟨Z495,Z1539,Z2394,Z3314⟩,⟨(R Z930 u81 81),(R u100 Z1797 100),(R Z2645 u116 116),Z3612⟩,⟨(R u21 Z1130 21),(R u101 Z1995 101),Z2899,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨(R u100 Z180 100),(R u27 Z1353 27),(R u100 Z2263 100),Z3204⟩,⟨(R u79 (R u78 Z645 78) 79),(R u27 Z1571 27),(R u79 Z2424 79),Z3357⟩,⟨Z990,(R u100 Z1862 100),(R u114 Z2791 114),Z3665⟩,⟨(R u85 Z1169 85),(R u100 Z2043 100),(R u121 Z2930 121),Z4030⟩⟩,⟨⟨(R u79 Z344 79),(R u21 Z1452 21),Z2330,Z3239⟩,⟨(R u79 Z773 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2484,Z3449⟩,⟨Z1032,(R u37 Z1907 37),Z2823,Z3765⟩,⟨Z1200,(R u57 Z2070 57),(R u121 Z2973 121),Z4078⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
