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
private def s2596311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925216) (lf 57349) (lf 57349)) (lf 4228243471) (lf 14966972559) (lf 141304359002353)) (node (lf 1207006484530044932) (lf 32988906012708) (lf 69825498701911) (lf 3178813)) (node (lf 1532059) (lf 9298023808194401697964) (lf 1941613) (lf 3187075)) (node (lf 1384489) (lf 1035941177349128326) (lf 67076786634802) (lf 105565196386356))) (node (node (node (lf 1089541) (lf 16913358972) (lf 1089541) (lf 1089541)) (lf 62125695688745) (lf 14027432081) (lf 3326211)) (node (lf 927837190414786694) (lf 4161159206) (lf 53332488618016) (lf 3342661)) (node (lf 122056126677134) (lf 17114325167) (lf 1957999) (lf 15771762704)) (node (lf 6789194545579406164104) (lf 745539) (lf 16980549813) (lf 12885606464))) (node (node (lf 4764803079) (lf 106114751783081) (lf 50583239688212) (lf 3277079)) (node (lf 3025491222364862709779) (lf 12819341499) (lf 61029808136231) (lf 3178845)) (node (lf 1859747) (lf 141300197728441) (lf 140203907735727) (lf 704547)) (node (lf 1532079) (lf 6241755205) (lf 68727732019293) (lf 15436636262))) (node (node (lf 1188972292462395396) (lf 8855301943827497320616) (lf 1810525) (lf 3260709)) (node (lf 1237015) (lf 106115557187765) (lf 66527500754985) (lf 3178857)) (node (lf 6641602578041397330052) (lf 1728707) (lf 508966138500743216) (lf 17046683683)) (node (lf 11879686285) (lf 5436465223) (lf 2089087) (lf 876628)))) (node (node (node (node (lf 155655) (lf 17046683744) (lf 155655) (lf 155655)) (lf 12819243183) (lf 62128917192783) (lf 141304291885296)) (node (lf 11610988677) (lf 103916265447589) (lf 12913153249393756520526) (lf 3326269)) (node (lf 12684845205) (lf 4362592303) (lf 13429734148749316948012) (lf 3309947)) (node (lf 26940786663433) (lf 1712327) (lf 2007251) (lf 12080300084))) (node (node (node (lf 2483200005) (lf 138554572243056) (lf 2483200005) (lf 2483200005)) (lf 35737416605737) (lf 6107603027) (lf 3293449)) (node (lf 2951695242168969052172) (lf 106115288703145) (lf 134156258132164) (lf 3260743)) (node (lf 53330676293649) (lf 35738356260897) (lf 69826572574799) (lf 139647641436176)) (node (lf 828759099802173576) (lf 1679555) (lf 8523849851) (lf 15772155968))) (node (node (lf 9597689991) (lf 132504104607919) (lf 51682885648406) (lf 3277083)) (node (lf 46732801122323) (lf 9224227824150620029082) (lf 495453140528185382) (lf 3162463)) (node (lf 29140078338053) (lf 9445602264933595545776) (lf 131407143362735) (lf 15435874339)) (node (lf 1053944579064430754) (lf 6241755149) (lf 68727664902236) (lf 1925315))) (node (node (lf 11342520455) (lf 434227) (lf 53332555767885) (lf 3227943)) (node (lf 1237139) (lf 139100906021045) (lf 1621361843598311464) (lf 3244397)) (node (lf 2751782919) (lf 1459208065340948484) (lf 141303419347121) (lf 11274838056)) (node (lf 15906218149) (lf 7449731143) (lf 69827176546366) (lf 16912449620)))) (node (node (node (node (lf 1106053) (lf 15436021862) (lf 1106053) (lf 1106053)) (lf 11745419407) (lf 62128917192721) (lf 3162371)) (node (lf 1171471) (lf 9002857885867424759956) (lf 139652943790286) (lf 3277119)) (node (lf 120958896783508) (lf 8523341871) (lf 16175177901) (lf 92368640737296)) (node (lf 468400752277372964) (lf 1613961) (lf 2023635) (lf 15772057652))) (node (node (node (lf 9463472261) (lf 139654889193596) (lf 9463472261) (lf 9463472261)) (lf 62126769446957) (lf 14698569875) (lf 3211535)) (node (lf 936845489248256140) (lf 105565532881064) (lf 1099008066618687652) (lf 3195211)) (node (lf 1335331) (lf 35738289143840) (lf 110621361578709332567834702) (lf 12080930868)) (node (lf 483373) (lf 1925327) (lf 8523833403) (lf 139650862661696))) (node (node (lf 13355835527) (lf 132503030833321) (lf 8255152219) (lf 3211553)) (node (lf 1243039680132456466) (lf 68723570860085) (lf 1108016365720846534) (lf 3293535)) (node (lf 95119098552453) (lf 1153027620096901296) (lf 1974385) (lf 1335403)) (node (lf 7315267629) (lf 14832738501) (lf 141304224653533) (lf 1597560))) (node (node (lf 9731907717) (lf 417811) (lf 12839492374438441861196) (lf 3195179)) (node (lf 1237129) (lf 139101174472885) (lf 893035) (lf 3211631)) (node (lf 6912532487) (lf 1630279) (lf 1153054011731607728) (lf 11275075624)) (node (lf 8707709976289488437388) (lf 7449731087) (lf 141304358985967) (lf 876630)))) (node (node (node (node (lf 1597575) (lf 16108052592) (lf 1597575) (lf 1597575)) (lf 8781505959783715618958) (lf 16174948559) (lf 3252619)) (node (lf 13892722831) (lf 4228276263) (lf 53332555735073) (lf 3195205)) (node (lf 12819062927) (lf 12953575599) (lf 16980484301) (lf 9664364560)) (node (lf 97318121824421) (lf 876621) (lf 1859763) (lf 139650057355316))) (node (node (lf 13221798021) (lf 62125695639569) (lf 51132995510293) (lf 3277077)) (node (lf 3422724115) (lf 8254890043) (lf 57731273252903) (lf 3342667)) (node (lf 811043) (lf 141300197744829) (lf 140203907735783) (lf 1597475)) (node (lf 10994736881380318609442) (lf 1679437) (lf 16980598971) (lf 1597526))) (node (node (lf 7305658333200028598407) (lf 106114751733905) (lf 14967087323) (lf 3326241)) (node (lf 1220741) (lf 68723570810925) (lf 1108016365720617126) (lf 3195235)) (node (lf 11342749829) (lf 680003) (lf 508967238281003056) (lf 983075)) (node (lf 4094009357) (lf 14832738445) (lf 9445872513900345000124) (lf 17047249022))) (node (node (lf 11342585993) (lf 837768498751226002) (lf 1826911) (lf 3326251)) (node (lf 155035032051730) (lf 12685058221) (lf 1941739) (lf 3309935)) (node (lf 127004935774343) (lf 12027736546106338197510) (lf 1007667) (lf 131952670539816)) (node (lf 7449485359) (lf 14027448463) (lf 9445881521099733975230) (lf 16912449622))))) (node (node (node (node (node (lf 155653) (lf 16107044960) (lf 155653) (lf 155653)) (lf 7449600047) (lf 16040714383) (lf 141304359002305)) (node (lf 9731940485) (lf 32988906012692) (lf 69825498701903) (lf 3244349)) (node (lf 1794203) (lf 1564735) (lf 68727060930637) (lf 3195259)) (node (lf 26940786663461) (lf 14027382981) (lf 2023669) (lf 12080144436))) (node (node (node (lf 1409359877) (lf 17046683755) (lf 1409359877) (lf 1409359877)) (lf 35737416622097) (lf 132505178579089) (lf 3350935)) (node (lf 1187857) (lf 4161159190) (lf 1859683) (lf 3162439)) (node (lf 122058542629014) (lf 1144019871287689390) (lf 69826572574823) (lf 131951059927056)) (node (lf 828759099802173604) (lf 876635) (lf 2007221) (lf 12885688384))) (node (node (lf 2617434119) (lf 97318524493969) (lf 52232641470487) (lf 3293463)) (node (lf 10403111059) (lf 12685107355) (lf 495453140528414790) (lf 3244381)) (node (lf 1351717) (lf 141300197728433) (lf 132507191861423) (lf 1335382)) (node (lf 1925295) (lf 7315497029) (lf 68727732019261) (lf 876611))) (node (node (lf 9731907719) (lf 8855234388183685070992) (lf 53332555817045) (lf 3309861)) (node (lf 5838659603) (lf 12953559227) (lf 66528037642281) (lf 3211625)) (node (lf 1368103) (lf 1859779) (lf 132507192107217) (lf 17046986878)) (node (lf 15906250925) (lf 6376005711) (lf 69827243532351) (lf 1925204)))) (node (node (node (node (lf 286727) (lf 15435915366) (lf 286727) (lf 286727)) (lf 11879702671) (lf 53331750412305) (lf 141304291885248)) (node (lf 13758472325) (lf 103915996881045) (lf 12913288357932669026382) (lf 3162431)) (node (lf 12684845197) (lf 8523358271) (lf 13429788191944845393964) (lf 3342715)) (node (lf 57727649128487) (lf 1630345) (lf 2007219) (lf 12080382004))) (node (node (node (lf 4630683653) (lf 139654083887216) (lf 4630683653) (lf 4630683653)) (lf 26941055115281) (lf 5704933395) (lf 3326217)) (node (lf 97316511015053) (lf 12953526453) (lf 134156258132132) (lf 3293511)) (node (lf 158333969637392) (lf 35738356162593) (lf 69826572574767) (lf 11274616867)) (node (lf 828759099802157192) (lf 1794253) (lf 8389615707) (lf 131954281152576))) (node (node (lf 11208302727) (lf 132503030849681) (lf 47834259308566) (lf 3293467)) (node (lf 46732801122309) (lf 1548349) (lf 495452590436827174) (lf 3211615)) (node (lf 10773096719422698307588) (lf 1153027620231151800) (lf 140203773255855) (lf 15436374118)) (node (lf 1417261) (lf 7315496973) (lf 68727664902204) (lf 16107044931))) (node (node (lf 1122439) (lf 3959857203) (lf 68725987057749) (lf 3309863)) (node (lf 1237127) (lf 16980091067) (lf 13282196226605860044840) (lf 3260781)) (node (lf 6912548903) (lf 1679557) (lf 1153054011731837136) (lf 13087604776)) (node (lf 12684992653) (lf 5302181903) (lf 69827176415294) (lf 17046683732)))) (node (node (node (node (lf 1335429) (lf 138553901154406) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 12396716473473078771788) (lf 3187075)) (node (lf 1216014783430647814) (lf 9002839869819446395028) (lf 53332690051153) (lf 3326271)) (node (lf 120958896783500) (lf 11732696719620923932718) (lf 139104396091597) (lf 98965710602256)) (node (lf 468396903785332744) (lf 114362498449544) (lf 2023603) (lf 131953475846196))) (node (node (lf 11074117765) (lf 62125695672337) (lf 119860928987282) (lf 3244303)) (node (lf 936845489248256136) (lf 1531963) (lf 134156257886372) (lf 3244363)) (node (lf 303139) (lf 35738289045536) (lf 110620845065368920025317422) (lf 12885426211)) (node (lf 385059) (lf 1794243) (lf 114248139091603012690067514) (lf 688195))) (node (node (lf 11208417415) (lf 106114751766673) (lf 6376087635) (lf 3244321)) (node (lf 1220755) (lf 35738221977645) (lf 1108016365720846502) (lf 3318163)) (node (lf 11611218085) (lf 1597507) (lf 62129856946281) (lf 1925283)) (node (lf 4094009381) (lf 15906480325) (lf 141304224653501) (lf 16912449603))) (node (node (lf 11342520453) (lf 12550840499) (lf 16980353243) (lf 3244331)) (node (lf 1515671) (lf 12953559213) (lf 909419) (lf 3244399)) (node (lf 88859811084653856798556166) (lf 56630687948871) (lf 1153054011597390000) (lf 126455112319016)) (node (lf 1433647) (lf 4058707078566841466894) (lf 141304358756543) (lf 1925206)))) (node (node (node (node (lf 1335443) (lf 983147) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 14027448465) (lf 3260675)) (node (lf 11745222791) (lf 4228276247) (lf 53332622934096) (lf 3227973)) (node (lf 14966546575) (lf 140200686117039) (lf 16980484269) (lf 9664380944)) (node (lf 101716168335525) (lf 647235) (lf 1728691) (lf 12885450816))) (node (node (lf 7231862348606289805445) (lf 62126769446929) (lf 50583239802948) (lf 3293461)) (node (lf 5570207763) (lf 4228341787) (lf 61029808365639) (lf 3178833)) (node (lf 1351843) (lf 141300197744825) (lf 132507192058063) (lf 1335363)) (node (lf 1433773) (lf 5436448837) (lf 17114816731) (lf 786499))) (node (node (lf 1122313) (lf 132504104607913) (lf 14832853147) (lf 3178789)) (node (lf 1482901) (lf 11658630518499585720364) (lf 9076870067985174806694) (lf 3228003)) (node (lf 99517413499013) (lf 811075) (lf 4169459615997977296944) (lf 1335416)) (node (lf 7315365933) (lf 15906480269) (lf 9445872513899808129212) (lf 704596))) (node (node (lf 1187977) (lf 1482805) (lf 53332690034775) (lf 3178801)) (node (lf 155037179535378) (lf 139100905971885) (lf 1958123) (lf 3342703)) (node (lf 127005338427527) (lf 15503843527) (lf 811091) (lf 11275272232)) (node (lf 4228243495) (lf 14966972615) (lf 9445881521099197104318) (lf 17046683734))))) (node (node (node (node (node (lf 286725) (lf 983136) (lf 286725) (lf 286725)) (lf 4058562945784431820814) (lf 8781650092566125265038) (lf 141304358904001)) (node (lf 11611021453) (lf 29140413874196) (lf 69825364451415) (lf 3277117)) (node (lf 14698373275) (lf 4362592315) (lf 68727060930605) (lf 3219847)) (node (lf 22542605918217) (lf 1630405) (lf 2056437) (lf 13087703092))) (node (node (node (lf 2483101701) (lf 17047576702) (lf 2483101701) (lf 2483101701)) (lf 62126769446959) (lf 16174948497) (lf 3178761)) (node (lf 2951623176328392572936) (lf 3355754518) (lf 13060772241828601151522) (lf 3211591)) (node (lf 122058542629006) (lf 1581121) (lf 62129856897103) (lf 9664659472)) (node (lf 792726454291169416) (lf 12175328519692063703106) (lf 17114783975) (lf 126456722931776))) (node (node (lf 4764917767) (lf 132503030849705) (lf 52232641372183) (lf 3326231)) (node (lf 12013756563) (lf 12819325083) (lf 495453140528414758) (lf 3277149)) (node (lf 29140078370853) (lf 141300197695665) (lf 140203773452495) (lf 786467)) (node (lf 1532067) (lf 5167947789) (lf 68727731888189) (lf 1925187))) (node (node (lf 92918464454791) (lf 8855301943827497320592) (lf 68725987057755) (lf 3326245)) (node (lf 5838659591) (lf 139101174472891) (lf 1621361844068098150) (lf 3342697)) (node (lf 3154452519) (lf 1613893) (lf 132507192107185) (lf 98967321215016)) (node (lf 12684992677) (lf 7449747535) (lf 69826438225983) (lf 16107044948)))) (node (node (node (node (lf 548883) (lf 15772467302) (lf 548883) (lf 548883)) (lf 16040468655) (lf 62128917192781) (lf 141304291786944)) (node (lf 13758734477) (lf 6936804533563976614036) (lf 17114587355) (lf 3211583)) (node (lf 103364428988556) (lf 69823350956079) (lf 16980517101) (lf 9663963152)) (node (lf 26940786647049) (lf 1712325) (lf 2056439) (lf 126455917625396))) (node (node (node (lf 4630814725) (lf 16912449656) (lf 4630814725) (lf 4630814725)) (lf 62125695672361) (lf 6107619411) (lf 3178765)) (node (lf 792713258540826760) (lf 12416622761) (lf 129757540286628) (lf 3342663)) (node (lf 158336117121040) (lf 35738221944865) (lf 69826438291535) (lf 11275624488)) (node (lf 385069) (lf 1925325) (lf 8389615675) (lf 12885884992))) (node (node (lf 10134610055) (lf 106114751766697) (lf 51682885550102) (lf 3326235)) (node (lf 1243022085866012676) (lf 35738222026805) (lf 131407143526599) (lf 3244383)) (node (lf 10773132750418740527108) (lf 1153027620231151792) (lf 8855513644349823500462) (lf 876579)) (node (lf 3288703013) (lf 14832771277) (lf 68727664771132) (lf 16107724912))) (node (node (lf 11342520455) (lf 3557187603) (lf 68725987057741) (lf 3326247)) (node (lf 12416376981) (lf 106115557138605) (lf 1621361844068098088) (lf 3309933)) (node (lf 56627600613383) (lf 13758931077) (lf 1153054011731837104) (lf 11274977320)) (node (lf 15906349229) (lf 7449862223) (lf 69826371108926) (lf 786518)))) (node (node (node (node (lf 1597573) (lf 139653412798566) (lf 1597573) (lf 1597573)) (lf 12819226767) (lf 12396644407632502292496) (lf 3195139)) (node (lf 9731956871) (lf 9002857884217955877012) (lf 53332690051105) (lf 3350935)) (node (lf 120958896734348) (lf 12953575611) (lf 139104396091565) (lf 9664225296)) (node (lf 468400752277372936) (lf 647245) (lf 2056419) (lf 12080578612))) (node (node (lf 13221601413) (lf 35737416572945) (lf 51132995624981) (lf 3178773)) (node (lf 936845489248239752) (lf 4228358203) (lf 1892455) (lf 3260747)) (node (lf 319523) (lf 35738154827808) (lf 110621361578709332567638062) (lf 12886237248)) (node (lf 483375) (lf 1925339) (lf 17114833147) (lf 1597524))) (node (node (lf 13355901063) (lf 132504104607917) (lf 8255168603) (lf 3277089)) (node (lf 12147925139) (lf 68723839311925) (lf 1071983720075411622) (lf 3342687)) (node (lf 99517145063557) (lf 565315) (lf 62129856946225) (lf 16107044899)) (node (lf 3020201997) (lf 13758931085) (lf 9445872513900345131228) (lf 16913031292))) (node (node (lf 1122437) (lf 12148170899) (lf 16980353229) (lf 3260715)) (node (lf 1515669) (lf 139101174472877) (lf 876643) (lf 3260783)) (node (lf 96218610196615) (lf 56630151012359) (lf 1007715) (lf 11275165736)) (node (lf 3288719399) (lf 14027448519) (lf 9445881521099734106334) (lf 16107044950)))) (node (node (node (node (lf 1597587) (lf 1925240) (lf 1597587) (lf 1597587)) (lf 35737416622121) (lf 132505178595473) (lf 3293443)) (node (lf 13892706439) (lf 3422871575) (lf 53332622934048) (lf 3260741)) (node (lf 14966841499) (lf 17114341567) (lf 139104127393965) (lf 9664462864)) (node (lf 101716705222823) (lf 745551) (lf 9224480056518695862450) (lf 13087801408))) (node (node (lf 1105927) (lf 91882494582086001678942224) (lf 50583239802900) (lf 3326229)) (node (lf 1812127763) (lf 8254906427) (lf 61029808365607) (lf 3293521)) (node (lf 1368227) (lf 141300197744817) (lf 132507192058031) (lf 688163)) (node (lf 1417379) (lf 6241787981) (lf 17114816699) (lf 1597536))) (node (node (lf 22541129293829) (lf 132503030800529) (lf 14967070875) (lf 3195173)) (node (lf 12147925125) (lf 11658900736126696767532) (lf 66528037642343) (lf 3309923)) (node (lf 12148121765) (lf 1614019) (lf 508967238280806448) (lf 16912449571)) (node (lf 11879686309) (lf 8707854109071898083468) (lf 9335178535360133824700) (lf 786516))) (node (node (lf 1384585) (lf 29140480991253) (lf 69825498701915) (lf 3211569)) (node (lf 155037179789339) (lf 16980091061) (lf 1925347) (lf 3252619)) (node (lf 783718705347707014) (lf 13893165191) (lf 811059) (lf 138549740404776)) (node (lf 3154436111) (lf 13893165199) (lf 9445881518900173848766) (lf 15435874400))))) (node (node (node (node (node (lf 548869) (lf 16912449632) (lf 548869) (lf 548869)) (lf 11879702695) (lf 1712209) (lf 141304224686273)) (node (lf 13758505101) (lf 32988905898004) (lf 69825364418639) (lf 3309885)) (node (lf 10403094669) (lf 69823350956091) (lf 62129722466349) (lf 3277179)) (node (lf 57727112241189) (lf 13356277897) (lf 2007267) (lf 12080283700))) (node (node (node (lf 4630585349) (lf 16107110512) (lf 4630585349) (lf 4630585349)) (lf 62125695688721) (lf 5839167571) (lf 3211529)) (node (lf 2951695233922430500872) (lf 4161060886) (lf 1892579) (lf 3227975)) (node (lf 122058542596238) (lf 35738356260913) (lf 62129856897071) (lf 138548129792016)) (node (lf 828755251310133384) (lf 1695949) (lf 2056315) (lf 12885778496))) (node (node (lf 4765048839) (lf 106114751783057) (lf 51682885648454) (lf 3162395)) (node (lf 1220629) (lf 12550824091) (lf 468430992672604198) (lf 3342685)) (node (lf 29139809902597) (lf 869299194305118384) (lf 140203773452463) (lf 1335392)) (node (lf 1925307) (lf 7315628109) (lf 68726792364093) (lf 1597547))) (node (node (lf 9731907719) (lf 1466419) (lf 68725718605909) (lf 3211559)) (node (lf 1252047976952643590) (lf 12685107381) (lf 1621357445551800360) (lf 3178861)) (node (lf 56628003282983) (lf 46734412128261) (lf 141303419347153) (lf 105564391079976)) (node (lf 11611185293) (lf 6375989319) (lf 69827176546398) (lf 983124)))) (node (node (node (node (lf 9518817198302440767492) (lf 131956831289446) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 53331750395921) (lf 141304157569216)) (node (lf 918828891648401540) (lf 9002857885867424759972) (lf 17114587343) (lf 3244351)) (node (lf 120956615032972) (lf 8523341883) (lf 16175177933) (lf 10939924496)) (node (lf 216195324652584968) (lf 14027366537) (lf 2023651) (lf 12080472116))) (node (node (node (lf 2508919334607006007301) (lf 17046683768) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 35737416605713) (lf 5839151123) (lf 3244301)) (node (lf 936828446616682632) (lf 12953526441) (lf 134155586797732) (lf 3162443)) (node (lf 158336117375009) (lf 35738289143856) (lf 69826438291503) (lf 12080021539)) (node (lf 368675) (lf 1695939) (lf 8523833435) (lf 138551351017536))) (node (node (lf 11208351879) (lf 97318390276241) (lf 6376104027) (lf 3178785)) (node (lf 1243039678052057092) (lf 68723839311931) (lf 135805189808295) (lf 3277151)) (node (lf 99517413531813) (lf 1153027620231119024) (lf 9372026984762365821102) (lf 1925155)) (node (lf 4094042157) (lf 15906513101) (lf 68726725247036) (lf 983107))) (node (node (lf 9731907717) (lf 483379) (lf 68725718556749) (lf 3162411)) (node (lf 1237141) (lf 12953559221) (lf 1925227) (lf 3342701)) (node (lf 6912598055) (lf 1613957) (lf 1085498367919390896) (lf 11274993704)) (node (lf 15906218125) (lf 6375989263) (lf 572024230268092478) (lf 15435874390)))) (node (node (node (node (lf 1335431) (lf 16107044971) (lf 1335431) (lf 1335431)) (lf 16040452239) (lf 12396716465226540220432) (lf 3227907)) (node (lf 11745239183) (lf 9002857885867424645268) (lf 53332689952801) (lf 3178821)) (node (lf 14966546583) (lf 140200686117051) (lf 132507057627309) (lf 13087408144)) (node (lf 468400752277356552) (lf 745549) (lf 2056371) (lf 138550545711156))) (node (node (lf 11074183301) (lf 62126769446953) (lf 46734814781461) (lf 3227925)) (node (lf 1543675923) (lf 4094124083) (lf 61029942616135) (lf 3293515)) (node (lf 417827) (lf 106115691421873) (lf 110621361574202983892762670) (lf 548899)) (node (lf 483363) (lf 1053962173398220994) (lf 16980599003) (lf 704579))) (node (node (lf 13356032135) (lf 132503030833297) (lf 4501428942933745877018) (lf 3293473)) (node (lf 12147925139) (lf 68723839311917) (lf 1108012517094375590) (lf 3162467)) (node (lf 12148088997) (lf 581699) (lf 508967238281003088) (lf 16107462768)) (node (lf 7315234853) (lf 15906611405) (lf 9445872513900345131196) (lf 17046683715))) (node (node (lf 11342520453) (lf 12550824083) (lf 138553297944780) (lf 3309867)) (node (lf 101165137297544) (lf 16980123837) (lf 1007723) (lf 3285391)) (node (lf 127005338443943) (lf 56630687883271) (lf 1007699) (lf 15771959336)) (node (lf 4228259887) (lf 16040730831) (lf 9445881521099734106302) (lf 983126)))) (node (node (node (node (lf 873787397950718084) (lf 16912449643) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941189333009) (lf 16174948557) (lf 3318163)) (node (lf 13892968591) (lf 4228177943) (lf 53332622835744) (lf 3293509)) (node (lf 104463940632718) (lf 17114325179) (lf 9298240007368015970476) (lf 126453501706256)) (node (lf 101716705222821) (lf 876623) (lf 2072821) (lf 12885590080))) (node (node (lf 1543577607) (lf 91882494649641645491191824) (lf 46734747664404) (lf 3211543)) (node (lf 3422740499) (lf 4501284810151336230938) (lf 56631493189671) (lf 3342673)) (node (lf 1466531) (lf 106115557171377) (lf 140203907735759) (lf 1335380)) (node (lf 1925293) (lf 7315529805) (lf 2072701) (lf 15435874371))) (node (node (lf 1188959098322862084) (lf 7084346957107568115856) (lf 9224371956933029675162) (lf 3227941)) (node (lf 12147925125) (lf 11658900734477227950124) (lf 62129454243881) (lf 3342691)) (node (lf 12148056197) (lf 1630403) (lf 508967238012370992) (lf 16912769148)) (node (lf 12685025453) (lf 1695823) (lf 9445872510601273245884) (lf 15435874388))) (node (node (lf 1155085) (lf 33538661720085) (lf 53332690001999) (lf 3244337)) (node (lf 1269907) (lf 16980091053) (lf 2056427) (lf 3162491)) (node (lf 1035923583015338118) (lf 15503777927) (lf 679987) (lf 139649252048936)) (node (lf 7449468967) (lf 16040845519) (lf 9408965512754617893054) (lf 876640))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111a2d9c4f70b65 0xa5a419c37308fe 0xbe4146c28d0b16 0xa3241ac0df02b6) (w 0x17aa41bc0df02aa 0x109c22448398b52 0x36406d81609077 0x7940f3810c907b)) (q (w 0x17242bb843a907f 0xc5c18d81c89083 0x210e2bb85ea862f 0x176a422c3d5011d) (w 0xa422edc5df0b0a 0x12ca2efc2ef0556 0xa82256c4ad0b0e 0x6e418884b382ca))) (q (q (w 0x186432d86730296 0x3c30886170c26 0x212610b80a0908f 0x212e2c9859909a5) (w 0x1122426c5790545 0x9a4151484f8afe 0x214e213843c90a3 0x215607f80d70219)) (q (w 0x215e07480eb003d 0x1e5a42cc20f02fd 0x1d9a42dc7930a1a 0x72242ec2ad0556) (w 0x176218ac3150632 0x86242fc5b50c06 0x1c1435848618a82 0x1eb4157877a90c7)))) (q (q (q (w 0x1bae37b86ea90cb 0x1762433c31d023d 0x168442f48698b6a 0x109c223486b85e2) (w 0x21be156877a90db 0x157a438c3210391 0x180c3d6487389ba 0x12a243ac82d105e)) (q (w 0x15dc2f348778a1a 0x1e5243dc44710f3 0x16d42eb487d90de 0x220618585ea90ff) (w 0x39a441c5930521 0x9340e448858c7e 0x8040fe82a0910f 0x2226134828483fb))) (q (q (w 0x222e23085010bb9 0x190a446c50d0bb5 0x58c150461f8c3e 0x1e0415787648c87) (w 0x1b4c35b488f90ba 0x22460dc83a50cee 0x1e52449c5410391 0x9d414848958b42)) (q (w 0xfac1f8887a912f 0x21ee0a7828c87e3 0x176244cc5410ad9 0xd3a44dc5a105e2) (w 0x188c33c489d863a 0xc5c1a446798372 0x176244fc2f1029e 0x1e1a450c2fd0b42))))) (q (q (q (q (w 0x188c32248a381b6 0x22960ee81c88c8b 0x1f463ad87d1003d 0x69a453c427087d) (w 0x17aa454c13b027a 0x14342b648ab8b5e 0x22be2bf843e915b 0x215a33bc6770371)) (q (w 0x215a458c7430f72 0x6a242bc7b50e7e 0xbdc1a848b384b6 0x22de2d485cc916b) (w 0xa8245cc50f0add 0x9a414048bb8616 0xfec22e8490917b 0xb221fdc127023e))) (q (q (w 0x218c378445d8b36 0x12aa45fc533074a 0x2202460c1910286 0x120445d88c38af2) (w 0x231e2da85f4918b 0x19cc464c6fd0c2d 0xd9425448cb801e 0x12bc0f4851e919b)) (q (w 0xbec0e448cf8952 0x232435948d185d2 0x64a464c3a5001e 0x120422348d3805a) (w 0x235e28084a891ab 0x12a222fc10308bd 0x146425548d98a32 0x237613482a091b7)))) (q (q (q (w 0x72246fc15d051d 0x12aa470c2eb05fe 0xb1419148e382ae 0x1882162c1270242) (w 0x233421d46218c46 0x184c34b83688c47 0x23961d286af119b 0x172244bc0d7112d)) (q (w 0xc2c46e48e78b52 0x23ae18182a091d3 0x15b41fa8517076d 0x5f21fac35f0ae2) (w 0x722476c207033a 0xbcc18a48ef8b7a 0x3a478c351069e 0x48a30bc6190c2e))) (q (q (w 0x109c46a46198202 0x23d633c86fa91e7 0x142247bc3c30b91 0xe9435786130dce) (w 0x23ee063844091f3 0x6e247ec1770391 0x15e414148cb9196 0x19ce33981b891ff)) (q (w 0x1722480c57d0541 0xe92481c43d0aee 0xb840e446b38d66 0xbe417381c8920b) (w 0x24262bb85cc920f 0x123422f490b8876 0x31413c445f8b76 0x9e60418114818b)))))) (q (q (q (q (q (w 0x12aa486c51b0bb9 0xd9421f490f8a36 0x244e2bc85ea9223 0x184e3098611001d) (w 0x184600788cd0c21 0x86c466c2cb068d 0x245e070844c922b 0x23ba48cc3650875)) (q (w 0x11ac24e48ef89fe 0x247624685fe9237 0x109c225491f8b76 0x248e2da85f69243) (w 0x23d2476c13d11d9 0x17ac1018533060e 0x9a415248f58bce 0x249e11b8334924b))) (q (q (w 0x24a614185790b99 0x49a323c7010c8d 0x12043bf492b81c2 0xc7c2ff492d8ede) (w 0x24c603780ae925f 0x24aa499c0e101ed 0x442495c44b08f2 0x31c21e49358206)) (q (w 0x141416c85ca926f 0xe9443186ca9273 0x24c6041893090c7 0x24ba161c2c30601) (w 0x844050492f8b7a 0x24f611a83349277 0x104449fc1290941 0x24124a1c46b1283)))) (q (q (q (w 0x14042ac490585da 0x15c41e7856c928b 0xd2c28d8316928f 0x25262da82f10bae) (w 0x175c2cb81dd051d 0x57418a494b83c6 0x253e04f8124929b 0x179a4a8c0970165)) (q (w 0x21408a49538a46 0x255e2a381c892ab 0x256617888211209 0x7224adc0c70521) (w 0x1a62171c2e305e6 0x14bc44846998e0a 0x15ec263495d8a5a 0x25860b584c892bf))) (q (q (w 0x179a4b1c249069d 0x36c14649658b52 0x257e4af844a92cf 0x13424b4c1010591) (w 0x404088496b8a42 0x25be28084b092db 0x1fba4b8c50d0bad 0x22924b9c7df084e)) (q (w 0xa4414b82730412 0x1664147429786a2 0x169426b48a58b0e 0x25de45284aa92eb) (w 0x25e62c385990525 0x134a310c621001d 0x14842fb497b8b4a 0x14343d5497d8606))))) (q (q (q (q (w 0x148c2ac497f8baa 0x260e29085fe9303 0x17da202c0990809 0x8e43f2498591de) (w 0xc541a749878e32 0xbd417281c89313 0x179c1b8896a9317 0x26362cf85d692d7)) (q (w 0x23ba4c7c5a90bd1 0x26462fe85f90a82 0x169c15183030bf1 0x140c47249938af2) (w 0xbb412a8350932b 0x72418f85f8932f 0x13e42eb499991de 0xd2c14882970b2e))) (q (q (w 0x16342fe429785e2 0x100c42445fb8bf6 0xd601a88448bfb 0xe02422c04f1275) (w 0x13ec2a6438186be 0xd861b084328a9b 0x5fa0bec13d02f9 0x13ec2a7417f827a)) (q (w 0x147e27c851e8867 0x21620b0c13b02c1 0xb1c062454f827a 0xb1e06d85de818b) (w 0x1422285c4f10a15 0x4d40b9450989e2 0x177e09d883c82e7 0xde21b4c35506d1)))) (q (q (q (w 0x13cc29a437986ae 0x14de27985368a6b 0x14ca298c4f30a61 0x13d4252453389e6) (w 0x52e099814a894b 0x236a0a6c1330299 0x167c487483d8b3e 0x216617d894a9093)) (q (w 0xfc21fac1bf07e9 0x13c44ca43f1890e 0x243e279895c91b7 0x252244fc13b113d) (w 0x4cc423493b8b3e 0x187630e800e908f 0x3a30ac615001d 0x19bc0dc400f8c36))) (q (q (w 0x19be33881b88c37 0xe920dcc6750371 0x1ac41d246718d5e 0x1abe35a83a48ceb) (w 0xe92358c6b70749 0x1b6c25243a58d72 0x1ade36f84a48d6b 0x129235cc6d90949)) (q (w 0x1b5c25246d98dba 0x1b5e38385b2894b 0x16ca36dc70b0b65 0x1c242d946dd8e06) (w 0x16ce37f85b28dbf 0x1a8a345c7010d15 0x1c0436446a38e02 0x186e380861a8d93))))))) (q (q (q (q (q (q (w 0x1292338c7010ce1 0x1c042d944a58e02 0x1976382865c8b67 0x19ba30ac7050c29) (w 0x1c1433a466f8e0a 0x1ae638286b88ceb 0x18da36ec7050db9 0x1bf432f46378dfa)) (q (w 0x19a637e86688cbf 0x1a9a34dc6fd0d35 0x1bf435a46a78dfa 0x198637b86608d6b) (w 0x1a7237ac6f70de9 0x1bdc354469d8dee 0x3e37b800e8d53 0x1aba0dcc6f70371))) (q (q (w 0x1b4c31446af8dee 0x18ee369863a8c53 0x195a325c6d30c95 0x1b4c34f46578da6) (w 0x1aae36986aa8d3f 0x1b4235ec6d30d79 0x1b4c30e46d18da6 0x1ac636986b08c3b)) (q (w 0x1992349c6950d25 0x1a5432646658d2a 0x19b634a866c8c9b 0x18f2315c6950c55) (w 0x1a54344463d8d2a 0x196634a86588d13 0x7a34ac7c9003d 0xd7400f43af875e)))) (q (q (q (w 0x1b4e39c801e86bb 0x7a37bc7c7003d 0xd7c00f435386a6 0xd8e1b1801e86bf) (w 0x7a1d4c3a9003d 0x1dac00f43b38766 0x1bfe3da801e8dfb 0x7a380c79d003d)) (q (w 0x1f6400f47038faa 0x1c1e3e6801e8e0b 0x7a384c7b9003d 0x1ef400f470b8f82) (w 0x1dae3c2801e8e73 0xeda00fc717003d 0x541db401d803a 0x6600c83b6802b))) (q (q (w 0x3121dbc7530d29 0x4c436940c5827e 0x1b4e3a886f68d2b 0xd8a1a9c73b06a5) (w 0x4e435b43638282 0x1b6609c86d88d6f 0x1ae2252c1390949 0x4e435a46b98272)) (q (w 0x1bde39686fc8d6b 0x1c0237ec73f0dfd 0x1d7c38146ff8e6a 0x1c0e3b187048e03) (w 0x1c22382c7570e0d 0x1d2c38547078e86 0x1c2e3a387388e13 0x7a38bc7310ed5))))) (q (q (q (q (w 0x168442c401f8e1e 0x1ce61aa88da8e1f 0x24ea3b5c2a9113d 0x25bc2e747858c06) (w 0x6400e87d08f3b 0xa0a3dac81d002a 0x9d414947b984d2 0x14e42b647bd82ae)) (q (w 0x1f1e11d83328f83 0x134c288817711dd 0x169429c87c10bee 0xc6c1a747c9894e) (w 0x1f5621080b48f9b 0x232201bc037051d 0xa0a3ecc42b0852 0x5b44654859915e))) (q (q (w 0x16d42fc416d82ce 0x94c12381c8913f 0x22be1818346848f 0xe92455c47d1155) (w 0x1bf2464c409081a 0x2f407d48db81ae 0x12844458560817b 0x24ee13989689117)) (q (w 0x13cc2ac49498b72 0x4cc0c8494b89e2 0x1bb4285495d826a 0xf0c22049958d62) (w 0x267613882a29337 0x10ea4cfc0c7087d 0x6e434249a188c6 0x254093468585be)))) (q (q (q (w 0x6400e86fe9347 0x15e415049a5802a 0x16c42348890934f 0x17b42f5849b0a52) (w 0x5a415249a99156 0x5400c87029357 0x1c405a49ad904a 0x118421e49af8106)) (q (w 0x26ce28085569363 0x2d24dac31d0699 0x1c400a89b78836 0x21405649b98106) (w 0x26f620684a09377 0x207a4dfc5230aad 0x270627884f70b96 0xae430d868105b5))) (q (q (w 0x27162d588c89387 0xad418981b90d21 0x172427b89c2938f 0x13dc2e449c38b9e) (w 0x272e13785809393 0x13124e6c5ad0b99 0x17a20b3c52702ce 0x10ea4e7c1f703f2)) (q (w 0x17b24e8c35906aa 0x21fa4e9c1f703f2 0x13cc2f449d58c06 0x269c4e749d789ee) (w 0x26d24d3c1f703ea 0x186c33d49d98c0a 0x19c435d467b847e 0x180446349db882e)))))) (q (q (q (q (q (w 0x84c46849dd8a72 0x131a4efc13d09f6 0x7d415349e18afa 0x13c44e449e383ee) (w 0x4d409981929393 0x279e0e785ce93cb 0x131a4f4c2cf1399 0xc4a4f5c043008a)) (q (w 0x14e42b849ed857a 0x13dc27985e693df 0x27ce2d885ea93e3 0x21ac41149f5860e) (w 0x1eaa4fbc81f0f4e 0x20aa4fcc6010c06 0x27e64fc87b10c0e 0x20a43d786051061))) (q (q (w 0x14e42fd49f993f2 0x27f6212856e93f7 0x64a4ffc03906b9 0xf0c1d24a018052) (w 0x279e0e889e69407 0x17e42ff85390c1d 0x281e29c85fe940b 0x2562504c5a10fd1)) (q (w 0x27fa4acc2f10ebe 0x1ea44d249ff8276 0x282e2d885e8934b 0x168417d851510fd) (w 0x28361e8803a85f7 0x107604c841d0161 0x21a62d0860110d1 0x283e1dd83bf1081)))) (q (q (q (w 0xc744c882550699 0x1bec2994a118c0a 0x285635386b29427 0x19da50bc53909a5) (w 0xbea50cc21d0452 0x6438342fb8c02 0x286e3f9801d002a 0x10ea50ec5950bfd)) (q (w 0x11cc3da4a1f8852 0x16e42ee4a2188ea 0x230e46182a29447 0x289630283171321) (w 0x95412483171309 0xc742fd49858c0a 0x28a629c8946944f 0x28ae3028539130a))) (q (q (w 0x28b620c841f0f69 0x1362517c5b90bad 0x14542eb4a318a7a 0x27fa519c1c911a2) (w 0x11f43584a358032 0x10a44d04a378906 0x209400e89ac9343 0x28e629085ec935b)) (q (w 0x128251dc5370ab1 0x9240e4440f881e 0x17d44124a3d84aa 0x4ec1474a3f89fe) (w 0x13ec51f4a41827e 0x290e2cb8292947f 0x1c12522c2ef1481 0x291e40c801d0032))))) (q (q (q (q (w 0x230a524c2d70669 0x84c0be48c38616 0xa42525c4d709a2 0x5ac0c84037806e) (w 0x2c2527c143149b 0x17da528c24b012e 0x2b2529c5410642 0x27443d94a55812a)) (q (w 0x29660a181a494af 0x1bb61b4869f0dd9 0x76c0158a5b8a12 0x5bc1504a5d887a) (w 0x5c41524a5f8612 0xf941f084c294c3 0x299616a85ca94c7 0x1772533c2f10521))) (q (q (w 0x36c1484a698a1a 0x48410a80a094d7 0x148c4b24a6d8246 0xa5e2d0829694df) (w 0x26121b0c3610b39 0x15ca4c2c5a50a72 0x180c4914a718a1e 0x29d6208856094e7)) (q (w 0x1bda53bc5a3058d 0x148c2f64a7984ea 0x265c18b834a94f7 0x29fe302889c94fb) (w 0x2d2540c979095d 0xfa41bc4a83810a 0x160c2c784ae950b 0x14ac2d88890950f)))) (q (q (q (w 0x111c2f685eb07d2 0x2a2e0ae828c9513 0x2a36288815d0955 0x12aa547c3210bf1) (w 0xfc41f94a91894e 0x17ec10682e287e7 0x2a4e478831d0696 0xd1a46fc2ed11bd)) (q (w 0x45c0874a95848e 0xb5c4f38334822f 0x113c229843c952f 0x4d409b82a088a7) (w 0x2a6e23589d09533 0xa34148827513fd 0x2a7617b85d893ff 0xd5c46a8a8f0fad))) (q (q (w 0x9a42c04a8f86b2 0x2a862a085fa953f 0x2a8e2fd8217024d 0x281a552c1b90dad) (w 0x14d426587bf0b4a 0xd6c1cd83570f96 0xdec268439b8fae 0x281e2d285450f7f)) (q (w 0xe6c11882d30669 0x18d437a81b9019a 0xa7c2c085b30dae 0x112c24a84790536) (w 0x1f4c2da8a5710da 0x1f5c3d98a9b114e 0xc0c184830b060a 0x1f0c39b835906ae)))))))) (q (q (q (q (q (q (q (w 0xd6c1aa800d000e 0x27c09340078742 0x72400a800d8642 0xd4c08a80890116) (w 0xcc408080ff0596 0x12543eb847901c2 0x2354436844b08c2 0x1ecc45380c714ae)) (q (w 0xd643e2873b06ae 0xa32003c00706aa 0x17d21cdc2ad02ae 0x23521d0c5a50a72) (w 0x1a2d9c35906ae 0x272a003c79b0206 0x1c3db4aa78572 0xd5c22540078f76))) (q (q (w 0x167c2ea4aa986b2 0x16d4556c50d1557 0x1ecc23089d0955f 0x1ef62d187bc9563) (w 0x1762559c2f70bb5 0xc7444f82f70b06 0x1f5c23c86030b6a 0x2a6c46a84470fa6)) (q (w 0xd5c3d987bb0f6e 0x96c44e4ab586b2 0x180c2cf8a9c956f 0x1c5588ab4953b) (w 0x55c154828c800f 0x14fc24785fa9573 0x16d417a85d68a7f 0x52a55dc51b0b3e)))) (q (q (q (w 0x14642ee4abd8cbe 0x2b062d38580957f 0x3da561c30b065d 0x8d41994ac580f2) (w 0x2b262d48880958f 0xa4a565c50d0955 0xa242554acd82ae 0x2b460758126959f)) (q (w 0x2b22462c16b1189 0x2a6c3d94ad38902 0x1f5c3018ad58fa6 0x1c5256bc79b0b66) (w 0xc0c11d8127012a 0x49a56cc331066a 0x1cec04a808510e2 0x24409348718f8a))) (q (q (w 0x8ec19980a90606 0x45403f88710e2a 0x4043e58ad90596 0x12543e980c70c02) (w 0x2a6c21f84610926 0x38423c87b314ae 0xd641ab8aa9088e 0x2b5c2d987d706aa)) (q (w 0xc541a3407f800e 0x1fe03f87b68123 0x23841818aa10f95 0x11e424a833115b2) (w 0x2744554844701c2 0x1cec1ab85b30fae 0x1c5616583590f8a 0x1c5638a8ab50f35))))) (q (q (q (q (w 0x2a3c08a81ef0391 0x111c2c184790202 0x1f5c06385b50bb2 0x1c542ed85b3114e) (w 0xd643e2873b06ae 0x1f4a2d9cab106aa 0x16ce3db85b31536 0x1eca38ac2ab052d)) (q (w 0x1e03f80070b66 0xdfc253817912e9 0x31c45387b280ff 0x1e00387ba8b67) (w 0x263a438c0eb01ed 0x3840914a578a46 0x2a6e2308aaa951f 0x28ba555c5b91479))) (q (q (w 0x7bc28f4a2f8a1a 0x2b5e25384ae956b 0xa8a4b8c59f12e1 0x157a56cc2690616) (w 0xd5c2234adb846e 0xb541404add86b2 0x2b8607082a295bf 0x2b8e21180870169)) (q (w 0x25c2572c2fd1119 0x15b2573c5b505fa 0x12a21fbc57307ee 0x150c2b64ae9894e) (w 0xbbc06d8ab895d7 0x2bbe06d811095db 0x1eea578c46b0875 0x16cc0884ad595aa)))) (q (q (q (w 0x1cec091832111c2 0x2ac400383550f8a 0x38446a87d715aa 0xd5c22384791552) (w 0x1e3db83590f76 0xcd22d9c1290f8d 0x18042ea4ab18252 0x2b562cf85b50a1a)) (q (w 0x3da579c5a30525 0x35414943918722 0x58257ac5a302ae 0x213c1524af783ce) (w 0x5400e86fc909f 0x24ea57cc7e30032 0x23bc483893b863e 0x2bee12b824b0392))) (q (q (w 0x2bf606980d90df9 0xa9418280b71195 0x10ca465c2a114be 0x9cc1474433841a) (w 0xdcc4794aff82ae 0x221e12088869603 0xe92581c5a509a1 0x1362582c3c7089e)) (q (w 0x2242583c5390b4a 0x582584c30f0622 0x31c56640398072 0x6ac10381a69617) (w 0x1012586c8d10516 0x238451144058836 0x32c3104a238392 0x11ac4854b0f8192)))))) (q (q (q (q (q (w 0x2c4e16081c89623 0x2c562ec85d503da 0x291e40c8015148d 0x172c01486211609) (w 0x2c5e14085cd0506 0xc601980310341 0x3da58cc2d90b99 0xf844ed4b1b80f6)) (q (w 0x111c24d85ab077e 0x109c23585cd0b9e 0x2c7621c87b893b7 0x197c07289ab0295) (w 0x2c7e33b86730c3a 0x20ec58784550db5 0x109c25f85810506 0x2c8e0eb85ce9643))) (q (q (w 0x18741d2867708de 0xa0406580c9161e 0x11541f38b210506 0x109c49084bf0b02) (w 0xb545524b219076 0x160422a8b2105a6 0x20ec4908427097e 0x85c201854c954b)) (q (w 0xb645918280842f 0xa94023844a8a9b 0xf841bc4b2181ca 0x4cc09b8ade9647) (w 0x2c9635886de95bf 0xa92593c4811075 0x22ea594c137026a 0x1602595c137026a)))) (q (q (q (w 0x2cac3994b2d884e 0x2b7e56f872e965f 0x214a598c3710899 0x8dc4ae4b33818e) (w 0x2cde11c895c966b 0x1a5606a80dd0d29 0x2ce62ff84790891 0x112259dc6a70de5)) (q (w 0x138c59a487990f2 0x2cf62cd8292966b 0x1a56468869513fd 0x25e4452807d1619) (w 0x1d3c098850d0956 0x1a524ffc1570b42 0x69c257817702f2 0x5dc0d14695894e))) (q (q (w 0x55c57f81c9110e 0x137439587490552 0x143428d875509c6 0xbc42d0874f0262) (w 0x2cfe0ae8848961b 0xd441a5870f0629 0x2d06178874f0262 0x248a5a1c2f112e1)) (q (w 0x17a5a2c5390b4a 0x14d411a86fb0c56 0x131c1b9819312ba 0x1d24315c4e1098a) (w 0x1d0459a8755168a 0x2a6445d83030ec2 0xab4155872b0e66 0x2c0028137026a))))) (q (q (q (q (w 0x1d640d981390266 0x1409a862a968f 0x6cc09c81330016 0x2c4ff872a8017) (w 0x1d642a88b470e82 0x1d842da8b430e66 0x27fe1818a988c57 0x1d843158749168a)) (q (w 0x2d0c55583488c57 0xbc45a3874f0262 0x18ae3158b2f13fe 0x1d2403e81570d29) (w 0x4c427184dd0e56 0x2d1c3ac85a10e9e 0xd2234ac62b0eaa 0x2cd410d873305e2))) (q (q (w 0x18ac3aa8b4712ba 0x1a543ac8a990606 0x2cac5a087328693 0x214c39e462b968e) (w 0xe6c2ec80c708c2 0x1cac2d0874105fa 0x18ac3b085b50692 0x140416585dc8693)) (q (w 0x12842b0833508c2 0x18ae11d84110252 0x2b1234ac15712ed 0x1cac59480e101b6) (w 0x1d64315870d166a 0x180c39986010eaa 0x16843a283490b6a 0x1d6459a872b055a)))) (q (q (q (w 0x180c30087330eaa 0x22ec39949778692 0x1d8409b81350556 0x118424d4aab92ee) (w 0xd1c4a48886965f 0x2526178874f0262 0x25745a0c21b068d 0x2a6418189490e56)) (q (w 0x2aac595873305e2 0x1d824a4c9770ec2 0x2c3434a49779656 0x1d64271872b0552) (w 0x168417886070eaa 0x5dc42546958692 0x2bfc14781c90a8e 0xab40ab874f0262))) (q (q (w 0x55c25588490ba6 0x13743958749094e 0x18043aa875909c6 0x252434a873312ee) (w 0x1d221a4c3490b42 0x4dc596469589c2 0x12042f3484b8272 0x11ac42949498b52)) (q (w 0x2aae063873d12ef 0x11e42218ac10bfd 0x172a221c139026e 0x212c39e4ac18a12) (w 0x1274235873c961b 0x1d22596c3490eba 0x1484265c5390996 0x4e459684450886))))))) (q (q (q (q (q (q (w 0x1d8409b8135054a 0x2cb654c83031656 0x1274562846b1145 0x1cac3868479055a) (w 0x183c59a84110bf2 0xc9413d8b2d0eaa 0xa940708b2b0ec2 0x1d7454c8303026e)) (q (w 0x169c3ac81350692 0x132c3074b2d961a 0x111422185f90a42 0x169c596849f08f2) (w 0xa941928139161a 0x2cac3b08137026a 0x132e1a48a990606 0x276c3a485390885))) (q (q (w 0x1cac59a800b0eaa 0x1ec07b82ad0e7a 0x4a4194870d01b6 0x1d843a687370996) (w 0x4dc15280e11656 0xd243ae8a990606 0x2b12221c759026a 0x2cd400544cb855a)) (q (w 0x1d8422185a50e92 0x2b32005c7591656 0xab422185930b06 0x1d74555800b0e56) (w 0x16942fc400b8692 0x2e00587448887 0x1d02386c4e10989 0x126c3a2400b8016)))) (q (q (q (w 0x2b361a387329557 0x5dc5184b0d8016 0x1f40358a4a9463 0xaac06d80f70716) (w 0x16a407087610b4a 0x4d439e884b054a 0x1d040058733026e 0xd2625383490eba)) (q (w 0xaa42d182e115fd 0x1ccc1778b0c8717 0x36c1cd4a4b8016 0xaa44ff8a4a961b) (w 0x2c399838b110e 0x3da4ffc74f0262 0x16c0708a4b81b6 0x1cac2708b2913ca))) (q (q (w 0x1d641a4874913fe 0x2e00587330556 0x265c482831712c5 0x14842ab434994fa) (w 0x265e0058ade92c7 0x1caa4aec21b12b9 0x1a5612d89850d2a 0x14dc26384451555)) (q (w 0x6cc09c81350aae 0x13144c2874893cb 0x27943aa853513b2 0x1bd41b48395141e) (w 0x10ec34686910d32 0x17142e187610626 0xa042d487330596 0x4dc09a884b132e))))) (q (q (q (q (w 0x4cc002874f0262 0x1cbc0db81b30272 0x1639e84270016 0xb2c3b0869513b1) (w 0x265c14085a90e66 0x1d3c09881371096 0x1cf4005872f0266 0x265c15787328263)) (q (w 0x1cac063807d01ee 0x4c43aa84e31112 0x38454c8133000a 0x2c3978759054a) (w 0x2462002c137026a 0x1754254813188c2 0x1d242cf850d094e 0x170e27184e10eaa))) (q (q (w 0x38434ac07d01ed 0x4dc09a82a50deb 0x86c1938acc8e93 0x38407b805b031e) (w 0x4d454c82a50606 0xa041658133026e 0x4cc09b87490e56 0xde23a4c00b0e5e)) (q (w 0x167c534474f8d4a 0xd94425c43b08c2 0x170c4ae834c932f 0x2576095849e8b87) (w 0x1d5427188c9166e 0x12042d785c30c0e 0x1a2434586570626 0xc0c16e86810d0e)))) (q (q (q (w 0x1cac1588a99064a 0x1cdc0db81b3035e 0x169c002875d0e9a 0xa0416581390b02) (w 0x1cbc3a287490266 0x4dc3ac84270016 0x11a42048b24835f 0x6dc24e849f08a2)) (q (w 0x26f20d9c74d0e6e 0x1b5c35785c388d2 0x6dc0d9847f08f6 0x25c20d9c74d0e6e) (w 0x6cc3aa81b78c02 0x2a6447483290ec2 0xb2c0d782af0e66 0x4cc09a87490502))) (q (q (w 0x16042d380050eba 0x1cbc3a28139026e 0xa12002c4270016 0x2c3978133026e) (w 0xd2a002c005018e 0x1439e400b855e 0x4ce2a484d0800b 0x15aa09ac2f712e1)) (q (w 0x143a041378a02 0x4e61ad86d8800b 0x1ada0d7c35b0d69 0xd6c25241b386b6) (w 0xd6e1ad86b8894b 0x2aea343c3db1569 0x18045a2468b8c06 0x1ade2cf8a2e8d6b)))))) (q (q (q (q (q (w 0x2bba35cc60115cd 0x13c458246d785de 0x1cae2d18afe8db3 0x1daa397c2ad15e9) (w 0x13c44ca47338c06 0x1cf62d28a2a8e6f 0x28ca1a4c6050691 0x169450247418b42)) (q (w 0x13542c784d88e8b 0x136613a872e89ab 0x283a397c3ad0e79 0xf54089473d88de) (w 0x11a41d243d587a2 0x7451a474988c6 0x1d560d985808e9b 0x184216dc0cb05b5))) (q (q (w 0x26c42ea4611800a 0x1d760b582a48eb3 0x1d862db84731141 0xa823b5c3d30bb5) (w 0x131215bc2b5056e 0x7e40fb89019202 0x16d43018442932b 0x26f63018ab28887)) (q (w 0x122a4f2c2ad14d5 0x10ea4ffc6750d96 0x1844502c3a508ce 0xa92507c0050c42) (w 0x10ea515c0e304e2 0x14da517c46f11ee 0x18d40664a3383fe 0x1a5251ac0050c26)))) (q (q (q (w 0x7340a64a69855a 0x29f62a385fe94d7 0x2a6607580e90e15 0x169426d84fb12ad) (w 0x5400e801e89b7 0x126a00fc7210032 0x39451a495788d6 0x7fc2af4aab81c6)) (q (w 0x74439b4ab383ea 0x173255ac5570abe 0xc844a74abb85ae 0x8540f58b12929f) (w 0x48c090810f0222 0xa8402180e683d7 0x12142f342158546 0x21342f44acd8b5e))) (q (q (w 0x2b9e356837895bf 0x1424284871121 0x127c1de849c95df 0x23d600288f495eb) (w 0x26a2487c005121d 0x140b649a9800a 0x184e002861282db 0x1852007c005001d)) (q (w 0x143ec4615800a 0x188600286208fb3 0x187230bc0050c2d 0x1433b461d800a) (w 0x19e600286788cef 0x186a339c0050ce5 0x14337461b800a 0x6e600281b88cdf))))) (q (q (q (q (w 0x22424e1c0051385 0x1450c4891800a 0x19ee002867a9433 0x271a342c0050d09) (w 0x1454449c7800a 0x2a960028aa49513 0x2c22465c0051195 0x1458b4aff800a)) (q (w 0x2c260028b0e960b 0x15ca002c005163d 0x22da587c21b080e 0x34c3e84b1385aa) (w 0x34c06c87d0962f 0x18743358172963f 0x2ca630e8676964b 0x198a595c6130c49))) (q (q (w 0x17b2596c14b0c3a 0x118c24e4b35890e 0x12042f64b3788f6 0x5400c870a9687) (w 0x15aa5a2c801003a 0xe925a3c513083e 0xc1450c4b498c42 0x24225a5c331066a)) (q (w 0x2d36235844104fe 0x25ba3b5c3d10ed5 0x17524b7c5990b16 0x2d3e2da89230b06) (w 0x2d460f781ed0229 0x135447ec13d11f9 0xa0c0148b2c96a7 0x7fc46e4b2d8502)))) (q (q (q (w 0x119c57f8891131e 0x2d5616c82d108de 0x1aca5abc0b71469 0x14ca5acc47f08f6) (w 0x16641644b5b83f2 0x96c3bb4b5d8b2a 0x13fc4c64b5f9032 0x2d86410898d89f2)) (q (w 0x20825b1c46b0879 0x13e4230846b0bb6 0x2d9e240883896cb 0x2da6181831d104a) (w 0x13440cc83850959 0x13f427c84fb09a6 0x6641c284d496d7 0x2dac2c184ab0952))) (q (q (w 0x2dae27e84f909f6 0x13ec269805709a1 0x1a9c1bc4b6d89fa 0x6bc3594b6f8d66) (w 0x160c2c9803696e3 0x2dce2d085d6806f 0xb1a5bac4f909fe 0x5ac1504b778b26)) (q (w 0x3ac1db4b7984d2 0x2d145b48b6096f7 0x286c1da83ad0762 0xcf41da83b1075a) (w 0x13845af4337866e 0x13e44604b5f89ba 0x293c25548c189fa 0x1ddc27e84f90436))))))))) (q (q (q (q (q (q (q (q (w 0x286a5b0c81d16be 0x2d14235849b0902 0xeb427d856b080e 0x209427c83b50762) (w 0x2da627d84ff0bee 0x2df625683650881 0x5ac0c8814304fe 0x2d14412846b116e)) (q (w 0x1f8c4108b690c0a 0x160c2d1859f0f22 0x86c40e8b5f16c2 0x13e41da83b1075a) (w 0x10ea5b0c777066e 0x17325a6c46b169a 0x10a42d5843d04fe 0x10342048b4d11ca))) (q (q (w 0x11ac2ff84790936 0x13ec27f8b450c12 0x13bc1da83b1075a 0x51c41088190f8a) (w 0x5ac3c887e30322 0x86c2c185a30b3e 0x1ddc40c84df066e 0x137c4604b4d96c2)) (q (w 0x1dda460c7771032 0x86c5a688c102d6 0xb2c1a548c196c2 0x31c58d4b4d916e) (w 0x20ec4298b6981c2 0x20942fd84790fe6 0x1f8c27d846b169a 0x2dfe17b898c969b)))) (q (q (q (w 0x2d364008b4d1042 0x1414204847d15fd 0x26042af85e70a06 0x13bc29185a914ae) (w 0x283a4c0c4df0f8a 0x394206843b0056 0x20cc429816b1456 0x1fcc41d849b084e)) (q (w 0x260441285fb08f2 0x26344108b4516ca 0x86c3f18b4d067e 0xed41d883ad09f6) (w 0x98c19b87c509de 0x2d8440c81c3037e 0x2242131c8c10eee 0x5ac492433f8a0a))) (q (q (w 0x26060b581949183 0x98a4c6c5830955 0x13e44714a57855e 0x20ec3f148e389fa) (w 0x10442828560969b 0x2c1658b45165a 0x9a45a680e301ca 0x11e43f988e30f22)) (q (w 0xeb42fb85fb0b06 0x6043e283b50762 0x1f8a5b0c4ff09f6 0xec45a2849b08d6) (w 0x1ee25b2c3b5075a 0x31c3c88b8185a2 0x28403480f713ca 0x27961d881c3024e))))) (q (q (q (q (w 0x52c3c882d10501 0x3ac1db8021006e 0x164c13789e501d2 0x17fc448865f0b06) (w 0x2d9423c847b16b2 0x140c28285270a4a 0x1f14277856110e6 0x13fc27d881d0302)) (q (w 0xec400f8b450822 0xd0c3f983ad076a 0x96400f821b16c2 0x20641d683b50762) (w 0x2d7c52b826304b6 0x2dfa01bc337103a 0xde01b88210c06 0x86c5a2841110e5))) (q (q (w 0xed41d88259003e 0x96c40c8523075a 0x207401b882504c6 0xde208855e803f) (w 0x49a131c5a50bed 0x1f8a029c04f00a6 0xdc426a49e591e6 0x2d7e3108ae694af)) (q (w 0x58c0a1898d09a5 0x5f24c6c195032e 0x2dac4064b6196da 0x25645ba4b65803e) (w 0x26324acc8210386 0x263627e84f909f6 0xe625580390951 0x2dfe27e84f9037e)))) (q (q (q (w 0x134a5c1c4d30b06 0x2dfc2c18b8596c2 0x203413d81c304b6 0x2dfe27d84fd003e) (w 0x20742718b650eed 0x12ac2c18b60970f 0x70c0b181910286 0x2e0c27e877709f2)) (q (w 0x2dfc40c8b8716ca 0x203427e84fb0436 0x1f8a5b0c27b003e 0x6bc2c04b658192) (w 0x2e0e2f1858096ff 0x11225c3c0d901ed 0x16945394b8981c6 0xdc443687e29717))) (q (q (w 0x16942ff8b0308f2 0x2e3627e84fb09fe 0x1f8c43684271255 0xdc40be8259108a) (w 0x70c26984d116da 0x203427d83b109fa 0x49a495c337003e 0xa3a028c05500a2)) (q (w 0x14c0be819905de 0x1e4415583370386 0xa3e2c9858316c2 0x13541b889e51689) (w 0xeb41d883b5051e 0x20345c6882509f6 0x12444958337003e 0x13ec26985a50fe6)))))) (q (q (q (q (q (w 0x203427e83b50762 0x24ac3f9428f803e 0x7c406828f099e 0x13442c18b76851f) (w 0x13f427d8b610f22 0x7e147801f101a 0x70c27d84fd1709 0xdc44f287f2851f)) (q (w 0x200414785a5104a 0x5f42488052851f 0x13ec26a8b030646 0x13f41da83b1038e) (w 0x14e147801f0386 0x1e4407080db0995 0xc0c0b188dd054e 0x13fc2d285ff09a6))) (q (q (w 0x14a147c4fd09f6 0x244c150405396d6 0x17fa19bc1630647 0xc0c18588250b4a) (w 0x10ea267c4fb09fe 0x4c42ee491388c2 0x1f8c2cf84270952 0x13fc16582d51042)) (q (w 0x22f2098c4fd09f2 0x2c44400492b8286 0x167c1b287e31042 0x4c449584ab095a) (w 0x7c3d484fd09f2 0x5541db492b8fe6 0x238e2d188e293cb 0x20025b0c445054d)))) (q (q (q (w 0x20942ff8479093e 0x13fc181830b0652 0x238c3c84b6b89f6 0x124c2b0492b9256) (w 0xb34169867896ef 0x2e3606d8292970b 0x27860b589e11175 0x2e3e16782d71121)) (q (w 0x2e46212807b0725 0x17a442c6151109 0x3944af4b2b9656 0x28ac595895f86ee) (w 0x203405187c50fe6 0x6440ca802500a6 0x20343bb84e10436 0x6fc495825f00a6))) (q (q (w 0x20340b5801f0386 0x2074495877700a6 0x14e06983b6803f 0x97e06980e91589) (w 0x41c08f85f30241 0x25407580af01ee 0x2e4e32f86729257 0x2e562d584670b91)) (q (w 0xc8a5cbc21b0665 0x5ac18589e116c2 0x2d8633c86fa93c3 0xa025ccc4610229) (w 0x149c4484b9b8286 0x2e7e2d485ca973b 0x10ea5d0c30b0bd9 0x11944874ba3884e))))) (q (q (q (q (w 0x2e9616a88bc921f 0x126a5d3c2ef06a1 0x7c2b64ba98902 0x2eae30284f909f6) (w 0xa825d6c26b0501 0x14b42f34baf84de 0x186c3734bb18906 0x2ed626081929767)) (q (w 0x19f25dbc4070add 0x239421f467d8c2a 0x19cc0b486169773 0x2ef61878a0a9777) (w 0x22425dfc237065d 0xb2c2ed4bc188da 0x8c41974bc388c2 0x7442ab4bc585ae))) (q (q (w 0xd944534bc78abe 0x1abc36284709793 0x12c25e5c3c10d5f 0x2f3627e84f90b3e) (w 0x199a15dc2bb01f9 0xef42b04bcf8cde 0x2f3e5e7817297a3 0xc1e18683070ced)) (q (w 0x185a5e9c845024d 0x6440ca80e5004a 0x109c5174bd59456 0x2f66177834697af) (w 0xe1c2564bdb8606 0x20841658b72870f 0x13e427f8ac91586 0x209419282370c1a)))) (q (q (q (w 0x28545914ac98aa2 0x1034204816911aa 0xc8c4218a7b1156 0xd1c23083030936) (w 0x13fc2d082f10bba 0x7c3e284f909de 0x285640082ab0902 0xaac00f8609174d)) (q (w 0x154456487a9142a 0x285640088250902 0x109424f81290e41 0x15bc564c801080e) (w 0x2dce00f84f909f6 0x2e9e40c88010902 0x2f763bb8a15104a 0xaac00f8bdb1071))) (q (q (w 0x2084303895897b7 0x20645ee87a917b6 0x20942408777142a 0x36c53449599002) (w 0x2f6e41d80e1142b 0x209424089590fc6 0x2a6c24d49599002 0x2541db89af080e)) (q (w 0x13fc094872101fe 0x2a6e400801f09f2 0x13e424e8bc30669 0x2a6c0914bc39002) (w 0x10344d44a9b824e 0x14ac16987e31512 0x210c2f688ab065e 0x200424087c509de))))))) (q (q (q (q (q (q (w 0x2a2654d8bc29353 0x119449c85291781 0x16a416a8949116e 0xc0c1868a891042) (w 0x154411b860d1352 0xec424887c509de 0xc944ac8791076a 0x2004412848113ea)) (q (w 0x230c0708ba70eee 0x26a640088250902 0x254c544c5750989 0x2dcc40c49538a46) (w 0xb4c0a482809537 0x5cc333866f0c2a 0x17b446a81ff0982 0xc2c07180e51086))) (q (q (w 0x13bc13488c311d2 0x200424089f50f8a 0x20944d481810293 0x124d4c9590f22) (w 0xa04014814516ca 0x9a43e284ef0f72 0x186c34082dc96cb 0x64414f883a974f)) (q (w 0x2e9c0a287e3045a 0xb2c1a686090b7e 0x2004240801f09de 0x26a43d489590f22) (w 0x2094188830f0606 0x5ac5154bc18aa2 0x2d925e1c80d000a 0x13525eec311061e)))) (q (q (q (w 0x1094050884500a2 0xec40e184fb0ade 0x1f8a5efc01f09f2 0x18740a3888905b6) (w 0x1f140b5895f1456 0xfa448b812685b7 0xb6c406853317be 0x12041da83b10922)) (q (w 0x1bec33b88011292 0xb6430d86810cf2 0x2f0440c86071042 0xc0c00f82cb069a) (w 0x1e445ee89a90f52 0xc3c18884ef12b2 0x295c40642db904a 0x210c5bc816311aa))) (q (q (w 0x120427d82db11ba 0x25643c88801104a 0xbdc30442db8eee 0xabc00f8347069e) (w 0x23740b181a8922f 0x7c2a889170606 0x2f4a48bc07d055e 0xa94212830301c2)) (q (w 0x22cc0b1856f11ba 0x13ec03e89171032 0xabc00f84f90762 0xed41d8849104d2) (w 0x1ea416d89590f22 0x2f243f142db9352 0x6fc06385df179a 0x245e0398b868bbf))))) (q (q (q (q (w 0x169414a8a4f1019 0x2aac59c89598b26 0x109c429843b0056 0xbf42ee87e308c2) (w 0x13e427d84ff01b6 0x1e442d082db0f8a 0x28d24d4c2370606 0xa8c153827102d2)) (q (w 0x214c21d802b1556 0x177423087e3084e 0x8dc4d4832f0596 0x16843e284f909fe) (w 0xbf45ba49a98f22 0xb6c4d488190c02 0x4a45a549a98f22 0xa5430e8b2b0596))) (q (q (w 0x28ac0c88143004a 0x164c0b5895f1302 0x98c2fb880d0b06 0x1f1427784fb09fe) (w 0x442527c80105b6 0xed41d6811d08ee 0xb6c2c18958823b 0xeb408e8a3e875b)) (q (w 0x293c181832f0596 0x178440c860f046e 0x4763d480db05b6 0x58c14f8b3109b5) (w 0x13f40e38753037e 0x4a44ed87e2837f 0x154440087c509de 0x71c48d87e2838f)))) (q (q (q (w 0x75c59441c79002 0x26040c885cf004a 0x1f14277832b092a 0x5ac18483051002) (w 0xed623c84cf101a 0x11b425083bf0b9d 0x28ac1da8b4b0d62 0x133c406816b12be)) (q (w 0x71c23c847f08f6 0x71e40087c509de 0x60c0c4802f0c39 0x2c840718b1101a2) (w 0xf0c1e5863b0542 0x28644488579109a 0x27a448485cd0b9e 0x13bc23f847b092a))) (q (q (w 0x8a44d488210f8a 0x2004198832f043a 0x26a441081c716e6 0x1ec059402f8eee) (w 0x444205811b0e42 0x2bd423084651122 0x17fc2038479093a 0xc9c19483ad16d6)) (q (w 0x13ec27f83030612 0xb6c00f87c509de 0xb3c165880101b6 0x118408840d185ae) (w 0x27f20e3c49b0313 0xeb600f84f909f6 0xed640081290e42 0x22442368bb70941)))))) (q (q (q (q (q (w 0x11ec1da8333043a 0xb5c0688b7308fe 0x13bc27d802f059e 0x1e4400f87c509f2) (w 0x1ddc4d488211002 0x97c41b8b7a805f 0xab406d84cb05fa 0x26a431587770e42)) (q (w 0x20043c884ff0b42 0xedc0aa81aa81a3 0x97c03c84cb01d6 0x7c0948721076b) (w 0x2e321e5c2ad1002 0x164c07480eb13ca 0x1c842fb84cb0b06 0xcd4198823b0606))) (q (q (w 0x36c16d84fb09fe 0xe6a265c2ad0f52 0x1ddc1e584cb0596 0x34408e860f01b6) (w 0x3463d487911032 0x13ec08ec6010ad9 0xed2265c01f09f2 0x103a1dac2ad003e)) (q (w 0xc14448440f88da 0xcd419881f7045e 0xcca3a9c7c509de 0xb5c33c82230612) (w 0x103c1d28753059e 0x1c845b9847f08f6 0x208406d83cb076a 0x1ea4068802f0996)))) (q (q (q (w 0xb6c40087c509de 0xc745ec402f8f22 0xb6c01782ab003e 0x6fc406402f8f22) (w 0xc245b240d182d6 0x6fe017832f060a 0x9a41948ae11635 0x6fc40081290e42)) (q (w 0x8dc13d82b10bbe 0x20643d4802f0eee 0x208416a81be8447 0x20643d48237005e) (w 0x127c2048748876b 0x20043e284ef093a 0x11fc23d83a48797 0x1f8c33c85c30796))) (q (q (w 0xccc16982cd0612 0x8dc1da8223066a 0xbc3e284ef0f52 0x88e40088190eee) (w 0x180c1dac2f70699 0x39430b43cb803e 0x177e515884f0997 0x1f142af84111655)) (q (w 0x11ac06747539002 0x27142e649599002 0x188431a89590936 0x28ac42780e50c26) (w 0x256640087c509de 0x6140c1898d1019 0xa040a3895902d6 0x263601782690f72))))) (q (q (q (q (w 0x6540c881470ea5 0x213c110820301ca 0x13bc06889c71456 0x34616d802f0bc2) (w 0x51c11c805d032d 0x19dc328861d0256 0x39407181650cde 0xb6406882a30542)) (q (w 0x1f14277898d05a2 0x2c123a9c02f04d2 0x15d410189a9938e 0xa9422284c70992) (w 0x2de40b5895f1456 0x17fc2a685a5101a 0x1d4c23c847f092a 0x1f1427784fb09fe))) (q (q (w 0xb6c01782690bc2 0x12cc33c47539002 0xe9416882d901a2 0x2bd44c684650812) (w 0x1f14277849d093e 0x346400802f04d2 0x15d410189391351 0xa9422284c70992)) (q (w 0x2de40b5895f1456 0x11fc2ff85a5101a 0x20843a980d108f2 0x88c192831d0796) (w 0x13bc27d84ff1032 0x1ddc13485e10f8a 0x34616d8801005e 0x2374111c3050ce5)))) (q (q (q (w 0x51410e81830bbe 0x13bc14081bf028e 0x6fe01782690f8a 0x6fc16a811d1041) (w 0x7c27c84fb0f52 0x34416d802f0eee 0x3445d582da823b 0xc242678bc2837f)) (q (w 0xf2e3e284ef060a 0xf2c197818311b9 0x9a41408147028a 0x17d42c185d68797) (w 0xb5441084b38c02 0x47423c83cb0596 0x1ddc06881bf0f52 0xb6c27c84fb09fe))) (q (q (w 0xa7c5a640d1805e 0x232430889a0823b 0x18d42b080cf081a 0x184c310823103ae) (w 0x213c2ef80e50ce6 0xc14184811d1456 0xa0401487c509de 0xbc13488010506)) (q (w 0x3940718b2c823b 0xcbc1518231037f 0x3440c087c5023a 0x47654d802f04d2) (w 0x1d2430e80cb0879 0x297c41986790cee 0x9a440087c509de 0x2c0c40643cb884e)))))))) (q (q (q (q (q (q (q (w 0x2c841b880e30796 0x1f8c213886d1076 0x13ec08e82d3059a 0xbc13482db09fa) (w 0x2084301889c823b 0x6822efc01f12b2 0x7c2ef816300fa 0x4743d482af05b6)) (q (w 0xa04014814301a2 0x177e01782690506 0x177a2fac01f1139 0x17d43028819119a) (w 0x4743d4831d055e 0x47606882db003e 0x13bc2efcabd0ce5 0xcd424b85608beb))) (q (q (w 0x257a3a9c23103ae 0xc242fa493982e2 0xa40688181060a 0xa0440c87530506) (w 0xbc08e87a904d2 0x6fc15149599002 0x1f1440c875312b2 0x1ea408e80d10302)) (q (w 0xbc13488010502 0x153424a8334837f 0x180441085f5039a 0xc0c18283090bf6) (w 0x200423c826909f6 0x38c33e823c8ea7 0x7d40e6812901ca 0xcbc19888dd0546)))) (q (q (q (w 0xa40df85510ea6 0xb6c3e282830502 0x3440c0802f04d2 0x6fe40087a9023a) (w 0xc2419485c31121 0x8f640087c509de 0x38c1e5897b1019 0x8f446e82a302c6)) (q (w 0x11fc13484fd09f6 0xb34169880108f6 0x12cc40c423d8fc6 0x1f8c2138b21047a) (w 0x6fc16582d51042 0x13e427d84ff0f52 0x11e4017826905b6 0x199436c41bf823a))) (q (q (w 0x1f142e585cd0296 0x7ec10184c4847b 0x8f42ba85ad0bea 0x180c410847f0302) (w 0x17fc2d2880d0bf6 0xa427d84ff08f2 0xd1c16582830502 0xb6c18e801f023a)) (q (w 0x200406881bf055e 0x15321e5c02f04d2 0x12ce0eb81cd16ee 0x16b4150816f0be9) (w 0xa4259823d0796 0x208440682830502 0x180c2d282cb1032 0x17ec2ff83470c0a))))) (q (q (q (q (w 0x11fc0df831d055e 0x3440c0811d08f2 0x13fc16d802f04d2 0xbe400801f09f6) (w 0x34646e81830501 0x190208ec269065e 0x17320dfc215001e 0x1cc07b423d88d6)) (q (w 0xf2e0ed856085b7 0x2b1a029c0d900a5 0x58c46e44b38252 0xbc3f944ff8606) (w 0x2b2423c84ce805f 0x1c8409482350666 0x2064406856f075a 0x13ec3bb84e309c2))) (q (q (w 0x2074017801f09f2 0x4c414143ad9002 0x31c06d879104d2 0x2c0c26e880c899f) (w 0x111c5b983711032 0xbc40e84fd09f6 0x50c09882808beb 0x48c147854f034a)) (q (w 0xec41db80ff14da 0x5244128269003e 0xede1d681810f22 0x109440684dd1031) (w 0x7c4d7828f0c83 0x19f61d6881d005e 0x8bc0fa82cd1651 0xa84199833101c6)))) (q (q (q (w 0x4a4093830310a2 0x8433e87210142 0x13bc1d881c3076e 0x109c1348b210f8a) (w 0x20043c88149104a 0x11e41d6807d0302 0x52441284270bea 0x29a41d681810f22)) (q (w 0x70e1d687f3099e 0x25414786410165 0x1a440e802f003e 0x16945b6422f875a) (w 0xa040658752851f 0x206409883310506 0x4a4147880d09ba 0x17d423c822f0e42))) (q (q (w 0x9a40a488250386 0xbc2678a690f22 0x1fcc21383ad0302 0x185a098c801103a) (w 0x11ac5d441498196 0x181c3028821104a 0x20642b7856d080e 0x7c27c84fb09c6)) (q (w 0xbe40e8801005e 0x6ac0e1c1431111 0x7c063805300d2 0x28543c88695055e) (w 0x1fcc0178777055e 0x1ea2029c1310f52 0xbe3bb83ad005e 0x2a94406413191c6)))))) (q (q (q (q (q (w 0x2c8415283050612 0x209413488511606 0x24841b884490902 0x1f1427e84ef09f6) (w 0x2004213805301c2 0x8bc0988790845f 0x4c44928790845f 0x38400f81a902c6)) (q (w 0x8bc3d482af00a6 0x1fcc017807d005e 0x11c0ca401f8fc6 0x157a017c3790082) (w 0x2d5a029c3ed07c6 0x20ec2238131808a 0xa3e003822f884e 0x18821d6c02d032d))) (q (q (w 0x184421d43b181ca 0x133e1bb844a876f 0x13be39e85030ac1 0xe941b4844f143d) (w 0xda450244f98d42 0x11442c044fb8d42 0x17d61f4896489fb 0xe02320c487088e)) (q (w 0xe4c05983fd012a 0xff61ce84708703 0x282a33ecb23088d 0xc1c243872196b6) (w 0x1bcc39086728ea7 0x119c2d585cc8de7 0x1dde367848a8e43 0x12741f084630d65)))) (q (q (q (w 0x109c24f844715ea 0x17744d987aa8f23 0x16843d885b510d2 0x1f1602381928f53) (w 0x11c2221c31d0885 0x169c2f346c18d82 0x16b456047e38bba 0x119c33888910dce)) (q (w 0x20062d685ca8fe7 0x1842406c58d09ad 0x1fcc360481986aa 0x2f415f46c18ce2) (w 0xa9c0b48b5e817b 0x13e23f9c30b13c2 0x2aa43f9481d872e 0x1fce213844b07ce))) (q (q (w 0xda2410c9630bfd 0x29ac0ca48258776 0xf0430848e38326 0x258e013861092b3) (w 0x13c427b8a650f4d 0x26a60e78ba6931b 0xbce50882f31321 0x121c2d48bd70749)) (q (w 0xe7440e49c5890a 0x276e1dd8610903b 0x16942a383211245 0xde425d858093cb) (w 0x11c41ce8451159a 0x1a5c34d86a30d86 0x1c3088369017e 0x1a6e22380450782))))) (q (q (q (q (w 0x1a6a4fec0e30c21 0x27f234dc83b084e 0x2ed45b74a05800e 0xfa44728027005a) (w 0x135251fc46712ca 0xa7c0b587a51472 0x58c213844706e2 0x278454285ec9473)) (q (w 0x27d450c86ab0616 0xb40cb81931472 0x111c022869b004e 0x1c51f883b084e) (w 0x109c22380450782 0xf04502469b9076 0x1aac09c4a05808a 0x114451fc3790b02))) (q (q (w 0x2c1c401439d873a 0x293e0b588090ffa 0x64c0b187a3046e 0x2814013802d032e) (w 0x109c22383711076 0xb3c360469b8d36 0x2002360c4671122 0x234c3084801859e)) (q (w 0x10fa469c96302d6 0x1a6e213843d0d36 0x2cd2502c2390829 0xa741ce8b6f07d2) (w 0x18440168193053e 0x11407188d312c6 0x20ec21384470782 0x198c34f8368873b)))) (q (q (q (w 0x201c435880894af 0x1184003839d0f16 0xb45da8378873b 0xfa435988e50d4e) (w 0x109c223804512ca 0x129c4ba4a6d9076 0xdc440487fd12eb 0x2a160b18427088e)) (q (w 0x234c308802d0326 0xf040038a6d01c6 0x20ec2138447008a 0x258a1cec39d08ce) (w 0x1c34d839d01c6 0x11421e843f0782 0xe7641d8427088e 0xe7234dc2371295))) (q (q (w 0xbf43d4439d8ffe 0xa7c59a47a98f5e 0x2dbc01683e90326 0x38c46989630c22) (w 0x9c1d64a6d808a 0x118c1e08a6c875b 0x1c41d8427088e 0xf841f489b29537)) (q (w 0x1ae45b785dd0f56 0x168c07188d30b6a 0x1e043d782fd0f62 0x2e4441549b3808a) (w 0x25d44074aa98e52 0x2b1e58388129583 0x58c5548ac115aa 0x65c0c98adb046a))))))) (q (q (q (q (q (q (w 0x2dbc01683e107d2 0x38c46989630c22 0xf041b28461000e 0x11ac231804506e2) (w 0x11840038a9b1366 0x20ec21384470782 0x2dba4d9c46b08c6 0x1c5364a9b87d2)) (q (w 0x1bac32a4a6d888e 0x1bae2ab812b0a16 0xd444fc8239045a 0xfa40cb821b093e) (w 0x18445b7802d07c2 0xaac07188d312c6 0x1141e0800705de 0x118c41d8427088e))) (q (q (w 0x2a72564c32508d6 0x1e5c3cc8a9d8b6a 0x20ec4d98a6d1592 0x118c1e08461084e) (w 0x258c0c949b388d6 0x2fc14a829d0286 0x168406d82fd04ce 0x13d43c7881f0b02)) (q (w 0xe7423589b309ee 0x10fc22383c1008a 0x1c213883b087a 0xe761f487e2817f) (w 0x8c0148a390325 0x1140038b571076 0x2fc41d8427088e 0x26ce0118a0092c7)))) (q (q (q (w 0x28060118029032d 0x8dc1148b6116b5 0xfa40ff828f1402 0x278418585ed0646) (w 0x27d44f88427088e 0x258e05f89631473 0x202417e88691005 0x13dc27a858094db)) (q (w 0x8dc0b18a4e9593 0x8c0148a010326 0x109c2238371051e 0x258e05f89630f46) (w 0x2d4408084a709b5 0x5ac2ee87a50222 0x1ebc2da85a105fa 0xdc406387350f62))) (q (q (w 0x293e0b18427088e 0xa341a3813b1299 0x280410d82ab05de 0x258c05f80c7051e) (w 0x19ca4a6c01f04f6 0x1ac385421f843e 0x290404880f702b6 0xaac1488275051a)) (q (w 0x258e00f85a105e2 0x10ec223802b0261 0x4c600384271076 0xb4c1434acd817e) (w 0xb4c5614ae1828a 0x185c30e86731432 0x2fc51c878095eb 0x16bc1d24a39929a))))) (q (q (q (q (w 0x2cc62f685eb07d2 0x20ec223804513f9 0x109c21e843f0782 0x22225b2c007169b) (w 0x2d965b28b6b828e 0x27d4474816515e9 0x111c02280070f46 0x32c4f8883b084e)) (q (w 0x28e45b28a390192 0x28e60038b5693eb 0x25343c54af5808a 0x22240a38b4c96af) (w 0x2db60548b2a969b 0x1c0e781d9032e 0xc3c2d885ee96e7 0xfa41f58b7305ba))) (q (q (w 0x185c3418b2316be 0x2dcc14045ef800e 0xc3c3398093028a 0xeec5af8b790622) (w 0x2c243508369072a 0x32406586170c66 0x109c1348ac9000e 0x2dde18789f296eb)) (q (w 0x2dee1348145108d 0x73c0c8816b0bdd 0x2dec14085ef85ba 0x1a0c1348b77025e) (w 0x2c2430b86ad0ca6 0x1ffc5b280cb0192 0x16fc4fa832516ae 0x109c2238045000e)))) (q (q (q (w 0x18840d94b579076 0xa6c2c084bb1366 0x16a441c8965053e 0x1c05f8797016e) (w 0x109c2238045129a 0x207a4a6cb571076 0x19ca5c6c4f312ca 0x2e4641c82d90622)) (q (w 0x27d4192812f0bdd 0x2ddc5bd82811722 0x185c35686530d06 0x38c5a680cb1612) (w 0x2d5c4a68b8d04d2 0x109c41d8447008a 0x1be45ad45ef800e 0x16c433c86b1045a))) (q (q (w 0x17b42f58b3107d2 0x274c14f816b08d2 0x28040c9843b1342 0xa3c011802b0052) (w 0x111c41d8007017e 0x17be2f789f1084e 0x25362d882b50bd5 0xa7c16e81cf0321)) (q (w 0xfa45af49d38616 0x2e444e98b790bda 0x1a0c5bb8b7b0502 0x38c5a680cb0c2e) (w 0x27c400385ef04d2 0x20ec2138447008a 0x6540ff855a8bdf 0x129c58146838442)))))) (q (q (q (q (w 0x256421f49d38a72 0x1a741b44959887a 0x1a761e084710d8a 0x239434b83730949) (w 0x1a742e2858106d2 0x104c05444a58782 0x2a60ca855900be 0x1b1611682210ce5)) (q (w 0x1aca4fac3c70a15 0x87a5a6c46f08ce 0x1434256421f8456 0x7d459581928457) (w 0x1c30b8673043e 0x2d5e1688bac83eb 0x8fa1fec39507f9 0x155a209c413014a))) (q (q (w 0x652209c413140a 0x7d40c84a0596da 0x28120b6c00702da 0x155c11f4a05800e) (w 0x5943394b6d814a 0x232a5c8c191171b 0xff41db4ba982d6 0xae436d43b7872a)) (q (w 0x167c42f445188a2 0x2eb60b281909757 0x25625b5c0cb16d5 0x2e425dacb6b084e) (w 0xa0416982cd1432 0x1b1c1db4b9184d2 0x20405443b78c42 0xf241de8a048153)))) (q (q (w 0x7f410180a9176f 0x185c31786210d7e 0x2f0600386150c4e 0x2edc2c084bb0151) (w 0x2f040028093057a 0x18bc31086bf1592 0x185431386170c66 0x2a60038b5f02d6)) (q (w 0x2db2209c0810825 0x12ec20983c9077a 0x1404982bd0b02 0x27d40548995031a) (w 0x188437786bf1592 0x5ac33f86330c5e 0x185c329812f16be 0xa9800e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035677211269466238532514847277060),(3,67),(5,1153027620231151785),(6,1148539964663128214),(7,1805979735667294212),(10,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,235),(23,98531291680769657035685929),(24,6789194545579405975685),(26,108313439240333),(27,4169459613798484017169),(28,9003074081739215569064),(40,122059146903687),(41,508963938873499696),(63,140203236073607),(72,70729281737446155435212962),(84,51015864414149115527493615638857468822577517178205214754931261444),(94,698235057715145910666859528215),(95,31435539689726116253474836),(98,12081062043),(104,2287666510258040610857),(139,1004423673317326988),(142,292768064666509353),(152,3468402264857574277141),(153,9076838540037729075375),(154,1153060609606951105),(155,1153054011731607661),(156,27112816739),(164,119989023840511190087385094),(165,1315075283132653572),(166,1315079681447600132),(176,810742502202318980),(179,4169432591651031081001),(182,17614380569782094230370428678681182212),(185,10847144907794660253702),(190,95668787273862),(191,126455515504774),(196,103364428988509),(215,26643054691),(217,27381252195),(219,1148557009979580604),(220,1806001728584532012),(223,25994340371182922812669956),(225,11073396756),(227,6936669407427777249360),(245,70730351792705522560581780),(250,17614380458364770611592071022116913156),(254,3355828239),(266,1252047979570151442),(267,131957436235919),(271,14610298719827592028177),(273,14610298723676822290476),(277,139104395755684),(279,28412966877254866767618052),(286,563017030140862524),(291,8633945523490613641361),(303,101166412357777),(305,9445881521099197178046),(316,990895282047819909),(326,846777897163456660),(327,3468379745757710950404),(331,77380587377133459514605716),(347,4094124070),(349,155037179830299),(353,9298023808193998979227),(354,9371945894126522908814),(355,134153372082354),(365,828755250236260485),(369,1053948428361777314),(377,633902378211998707192279056546),(381,1148557009375109293),(387,14905541226988472623148),(394,1053948428495978658),(395,9408893426020367302818),(401,69825297104934),(411,91817744515134),(415,20771479616327491572077834781940203566),(420,77077913385024565917687970),(425,80273342496835),(429,26374619235),(430,887298196832829572),(431,896305396087570564),(432,75566940623001157042061458),(433,124804368744580),(436,178125984538628),(444,1468229558850871302),(448,8486439130392838676616),(451,129755728085129),(453,106115422920873),(456,108314244595860),(461,103366241099924),(462,5132053815797784654234914101256263),(464,9445881521099398504670),(466,15053020595190753755202),(468,923326993851793540),(470,468412297619251205),(471,932334193106534532),(472,15089828501747421822980),(473,986377388634980484),(474,1153060605781328048),(475,2515256501033049214241853774282756),(485,4169432579004164341805),(490,112713163833498),(504,69824827482127),(505,38387453479846891496267846),(506,77380144857956366622785709),(507,1153054011597381808),(509,1144023719510982798),(510,1567320846489067599),(514,1071978770998018193),(519,563003284902903825),(526,1085481321462112396),(537,1144046262788145329),(545,1148557008704356545),(552,15053110685878018875453),(553,52232909922324),(558,9224322400842373619866),(559,140202498285778),(594,1182070179405121750161691111851240146736660484),(598,15839297700),(601,436884902143926289),(613,14647106643978392584196),(615,463918595878076423),(618,130857387475110),(620,12148088979),(621,631419243840446821342454792354),(631,4612194982365590298672),(636,1010191112096354314850010677252),(637,8275532635339373413657462557917188),(638,441403896880578610),(639,12819161141),(644,1639371844329504812),(645,1639378441399271468),(655,1135039063399170220),(664,13503584177088541540430),(665,13503521126143398363182),(666,13503584177088541343790),(667,13503584176538181550126),(671,1153061708514320574),(678,563000534513369133),(679,126456656355462),(729,508960088569397265),(737,508960089911697440),(749,1153060608667254972),(751,32038674249289998237212676),(759,4685941420766358315049),(762,572025878461669447),(765,1153061708313116862),(766,131401304367238),(776,2804215883863232135172),(777,1751936540138848260),(778,1769950938648330244),(779,1787965337157812228),(780,122058542899350),(781,1751958533056086060),(782,1823994134176776196),(783,3318039),(784,1842008532686258180),(785,9003074081733309276242),(788,3318025),(789,626473226744648405331644784657),(795,3252501),(797,3318037),(798,3350805),(800,572025877991931983),(801,11207688242),(802,3350807),(803,3186971),(805,3318043),(806,3350811),(811,3318049),(812,3350817),(814,3219749),(815,3252517),(816,3285285),(818,3350821),(820,3252519),(822,3350823),(823,1769972931565568044),(824,14352044320389790793794),(825,1783483730447679532),(826,14499618272979467206722),(827,1819512527466643500),(828,1842030525603495980),(829,277330607695589446404865884176),(830,98531217857769513719308294),(833,34156139369251540314693640),(834,37480611392548597437677612),(835,138554573168781),(836,3350845),(837,140204712665261),(841,3350847),(842,101166412382356),(844,3219781),(845,508965588744806441),(846,4575224926977527422980),(847,3318085),(849,3187015),(851,3252551),(852,3285319),(853,3318087),(855,307041169819187842248950251586),(856,14942340130748496445506),(857,14610298737421724516418),(858,1148557009375518910),(859,1153060609002537147),(860,140204713058485),(862,3318097),(864,1393949039022762812532239718982721870936522796),(866,14610330271413866733609),(868,3187039),(872,3318111),(873,80273342496875),(875,120959232549018),(876,15053034108739421585474),(877,15053110685878018850874),(878,14499708363666732302394),(879,14905536733288342437946),(885,20605326119329652334681916862623916048),(886,200665972908036),(889,65799361934703608568514365931156521004),(890,101166412365847),(891,756685010740740136),(894,80273342496852),(895,864771401797632064),(896,1134987379439861884),(897,1143994578694602878),(898,1080944183911415920),(899,80273342496854),(900,1035908187637710950),(901,80273342496864),(902,4464607518428148080678),(903,9445872477612233072813),(906,9445872482560035274900),(907,810728206269186100),(912,68725584339004),(917,846779546632364201),(919,9408924972109419520162),(921,631425893227580086235621040293),(923,37480722203628425615786028),(924,37783101318059662709923844),(926,68725181653069),(928,5192923331761462141452026243301538),(930,77078319285472674836906174),(932,123314344747336099095494722),(934,8634058124478226407589),(935,1765467134257324038),(937,4505248724592124453935993383109682540017229868),(938,1837535725022232626),(940,633901773896676370955582980116),(942,56628204609558),(944,140754468692149),(949,1153060606586691772),(955,14757962765303624187982),(962,77078356106882334946926754),(968,980480551227332701892322541600),(974,73752813807609391681863740),(980,4462605536486995554869335422533696),(986,119860593524856),(988,4026966036),(990,828761848581095571),(991,1108016365720846543),(992,9445881516151260635312),(994,3837242545447534395399),(995,508942496181780497),(996,633902378027486212865582768290),(998,9445881489759491457199),(1000,80273342496888),(1002,923334690366128264),(1004,262468981064678267941168398340),(1009,626471413061253009550160543838),(1017,21103604038919223993110147059335446532),(1024,68726725025851),(1030,1130530515231228070),(1036,342311506039324676),(1038,123314344738327800329027588),(1040,5172633493307947764658478781366352),(1042,178126320082948),(1049,463924093772251215),(1050,101167217877125),(1051,846777897163497605),(1052,69827377741886),(1053,51682885672982),(1054,139103389196452),(1055,95118830026900),(1056,563009333223923780),(1057,69825297276990),(1058,113260906021007),(1059,21103644531929143014340069997037010948),(1060,139103388934308),(1061,76473782548133020070199364),(1062,8254898198),(1063,51682885287958),(1064,4161183766),(1065,50583374045204),(1066,103366240919692),(1067,10134519892),(1068,382843355748802580),(1069,1067452076055724084),(1070,101716972797992),(1071,9408979022452780179644),(1072,77077913186856835860447374),(1073,12950091770787864870978),(1074,101712879157288),(1075,1148524018187550862),(1076,9408979020803512697013),(1077,1148557007965921461),(1078,51682885673030),(1079,101716973256744),(1080,101165002981511),(1081,4464621033075656753200),(1082,1157494381789249600),(1083,1139544862318411972),(1084,572017632124526614),(1085,6936804533563641110676),(1086,101712879058984),(1087,9445881522748867313852),(1088,69827176415297),(1089,9113790554088039424148),(1090,3173137230899041058820),(1091,8633945523490613698722),(1092,3557064724),(1093,42041906573270440252408935167459459104),(1094,1153060609002799292),(1095,101709120962600),(1096,262470492037476332793191841836),(1097,77077913407565104177053858),(1098,139104663568436),(1099,1098981675520925843),(1100,9445881516151260184751),(1101,9445872513898734166197),(1102,1153061705292906672),(1103,9445881522749001416894),(1104,1153060609606779061),(1105,9999908916),(1106,1022420481855627428),(1107,47834460618772),(1108,101166412488840),(1109,69825498669118),(1110,1153060609002946736),(1111,869298094524989503),(1112,10134519894),(1113,8892199939422498898056),(1114,1153060605781278896),(1115,69827377725500),(1116,1085498366040318128),(1117,69823350849574),(1118,4026966052),(1119,2271904730338006202848682145497134),(1120,56628405936150),(1121,69825297129494),(1122,4685936918815998222377),(1123,9445881522749001547998),(1124,123314603042287727034376258),(1125,17614360195767043513140630773060124676),(1126,869299194036617277),(1127,76171329727822176865321156),(1128,9335106447525834768546),(1129,257522660815430057745042259974),(1130,572010484829143110),(1131,134155586797677),(1132,1139544861311606980),(1133,815233455163998292),(1134,4161183782),(1135,9002880403865561612461),(1136,1139539361270186146),(1137,88255421988844984502124548),(1138,32039854985043497856811012),(1139,69827377856604),(1140,69823350874150),(1141,12818202662),(1142,101716705206406),(1143,1148555905367113890),(1144,9445786914167316676770),(1145,572010484829167686),(1146,2576168110887181895000463889670188),(1147,563017029805252677),(1148,277331515939624790701357154348),(1149,81919790981188),(1150,8634116660276118233255),(1151,67623992074260),(1152,495453140528119846),(1153,563009333223923732),(1154,8633945525140149616802),(1155,1053946228801650850),(1156,68725651431484),(1157,563000536661000252),(1158,9335178535359059820717),(1159,21104030009139818081447655068085469228),(1160,108307600261140),(1161,121501739794500),(1162,869299194035675185),(1163,101166412382341),(1164,108308070047826),(1165,563003286044188704),(1166,9408965512754617868478),(1167,1148553160883396798),(1168,47834460635158),(1169,9445881522749001547966),(1170,3557081110),(1171,508942496047636512),(1172,563000534983155732),(1173,77682892686567403640914055),(1174,1144006670839177256),(1175,1148553160883421371),(1176,114358941237381),(1177,101165002981399),(1178,120960977436820),(1179,81919790981202),(1180,57181517570055),(1181,1148555356550946997),(1182,292766963879641105),(1183,436899746759057425),(1184,508960090381361169),(1185,4612194978517299503121),(1186,1067415241476603952),(1187,1153054011731583152),(1188,572025879535558743),(1189,62129588469808),(1190,69825297096763),(1191,1148539964663128218),(1192,936845491261546632),(1193,4685981958661636603942),(1194,990895283725566097),(1195,563003286044188752),(1196,25692699230087530059710468),(1197,9002857885867424759829),(1198,10625761487302972407824),(1199,468430991934144519),(1200,495453140528185385),(1201,76471679349086046831935584),(1202,69827377872990),(1203,103366442524836),(1204,1126004373065261234),(1205,74357461319945091019423815),(1206,120958897053844),(1207,107764153352301),(1208,1153060609606951100),(1209,15435874387),(1210,140203236311206),(1211,563003285574426644),(1212,1022418282630906004),(1213,1148548762367180966),(1214,9445881521099733065791),(1215,633901773896676362166670852160),(1216,468430989316923400),(1217,9408965512753543889007),(1218,77077913385045457242562722),(1219,1080943081043664937),(1220,77379886400858658216181922),(1221,9335106449725394895010),(1222,105561505751093),(1223,69827377872958),(1224,633902378211998707192077582498),(1225,9445881518899099295766),(1226,468430989384081446),(1227,76473782548137974784761938),(1228,633902378211967181993612247202),(1229,490942942623146004),(1230,4160929811),(1231,81919321194564),(1232,53332421550148),(1233,999903580948406407),(1234,981897982156210240),(1235,8523227183),(1236,37480611406061045989908526),(1237,27490542338055),(1238,1144034165945630846),(1239,114361021636741),(1240,121501739794452),(1241,468396903785209861),(1242,1153061705292939440),(1243,932341889620869256),(1244,8634058123376835305605),(1245,792728651904958600),(1246,1148557009039884481),(1247,4685981960860727042128),(1248,16912310332),(1249,37782916774043436552929324),(1250,1010197460063806521014512951362),(1251,38085074315869460290191404),(1252,8389484636),(1253,67076786634811),(1254,68725651243067),(1255,69827176046639),(1256,6174711875),(1257,140203907670214),(1258,9408979022453853921468),(1259,8523702334),(1260,1148550409084174512),(1261,2988683324600327651332),(1262,9408979023553701404894),(1263,1139542110049312935),(1264,4685941425714160476201),(1265,3288719382),(1266,1153061709319823535),(1267,68725651152941),(1268,68725651284027),(1269,468430992672219143),(1270,11732696752056584101934),(1271,9445881516150924902576),(1272,8523702366),(1273,69825297104955),(1274,1639378441399410732),(1275,8117382613242311696448),(1276,1157494381789184064),(1277,9445881516150925017278),(1278,26296940792502048117538820),(1279,311992929976338370547801489474),(1280,468400752277233669),(1281,123314455468331288261861442),(1282,141570757892725433503970415326413419757572),(1283,140203236540623),(1284,134702322122836),(1285,69826370846779),(1286,66800715437450194964250757),(1287,20771337580031890127038055711911231492),(1288,77078097884006443927437474),(1289,15053047628335000698926),(1290,12148088982),(1291,9408947495606859612326),(1292,14905446628855839596585),(1293,119860593524822),(1294,9408947493957323702462),(1295,50583642480708),(1296,139103053660280),(1297,626471413061316077540284399778),(1298,631423777865834847792350462114),(1299,1153061708313116865),(1300,9445881516150924878000),(1301,5838782483),(1302,132505782591608),(1303,563017029335531597),(1304,9076883578782177681577),(1305,13503584176538181550119),(1306,2435204416456364179460),(1307,122408425186410819356295234),(1308,234199826416320516),(1309,7423673909982550660257605573017646),(1310,8892384591956164354210),(1311,36876001003375281740070918),(1312,1098981675520925859),(1313,9261364504478491115668),(1314,1098984424299995299),(1315,1080983771162443888),(1316,562985690770808864),(1317,101167217688712),(1318,468430989316923428),(1319,2453343338772503121590193326263441397649825813),(1320,1085481871150817420),(1321,9445881521099734130863),(1322,792713258406576263),(1323,161083554308100),(1324,792726454290939941),(1325,4132561606656395673604),(1326,277331515423093440838376136765),(1327,56629211316271),(1328,56628204453895),(1329,468430992672694351),(1330,563017030878896181),(1331,76473560971029160861778068),(1332,99517144940692),(1333,1315079681783144452),(1334,9335043392729313575008),(1335,572025879736934494),(1336,1153054009718317232),(1337,9408979023553499766974),(1338,4169450606599229276177),(1339,12953493682),(1340,6678527591384127406120),(1341,572019281996005438),(1342,77078245480481981489201327),(1343,1148550409084141744),(1344,9002893914664443609236),(1345,936845491127328904),(1346,38084926886049102865014823),(1347,16577495204),(1348,554003234286264358),(1349,846777897163530388),(1350,1099010815397634221),(1351,122058542628887),(1352,134156258173092),(1353,77380661348778230601416866),(1354,579414276066963901516975718545),(1355,563000535318634528),(1356,10134519904),(1357,274854729019115365490154291206),(1358,140204712886465),(1359,67076786634805),(1360,9445881516150320775343),(1361,9445881505702812704918),(1362,94294077224445336403391048912892987858681093609930758),(1363,53881573187643),(1364,9371837809931267735568),(1365,3210030734989714432004),(1366,1153060609606951132),(1367,1153061709319905500),(1368,436884902009765905),(1369,508963937866604583),(1370,2515298598550982996049172416266306),(1371,9445881516148374569129),(1372,869298094323605652),(1373,563017029805154349),(1374,1787953244006555652),(1375,9335178535359059959996),(1376,9408920450365232382054),(1377,69823350931504),(1378,828755250236260497),(1379,77078319244922132490059878),(1380,7181320242),(1381,1139544862318411940),(1382,31435539712245216116637737),(1383,9003074081739819655349),(1384,122058542530695),(1385,572025878663061569),(1386,140204713058524),(1387,134155922342052),(1388,69823350874134),(1389,4169459613797343305769),(1390,6308945987),(1391,69826370846742),(1392,292763115857453076),(1393,1085480221950484616),(1394,1153060609002799285),(1395,1837524728295251974),(1396,134156258173124),(1397,9445818463005751771311),(1398,12953493673),(1399,2576128491667288936085707345477676),(1400,563003285440184388),(1401,828761849185206420),(1402,319784162389303300),(1403,810740302977540228),(1404,119860593524820),(1405,77077913385017968378003601),(1406,10000318548),(1407,314468809833471633322033012780),(1408,4685936918815998386255),(1409,1148548762367180998),(1410,170161456337575601869779096912309474443270),(1411,1148550411634393254),(1412,15089819494550180372486),(1413,9002839869819446435861),(1414,12617949353),(1415,1153054011596349489),(1416,563003285440069692),(1417,572025878327337013),(1418,5192923331761572821935160869372066),(1419,81922609938552),(1420,563017029805056045),(1421,101165137297553),(1422,418881499220639797),(1423,10000318584),(1424,47834259144711),(1425,1468229559052197894),(1426,252559716987521837668862312452),(1427,572010484829167638),(1428,262463237744553761983627837444),(1429,2435051291319650533380),(1430,163426221028544491710826299398),(1431,121502545199184),(1432,1010197459362776192571587182654),(1433,81919790997589),(1434,572017631654699070),(1435,436899197473169440),(1436,631424986976139899957829845014),(1437,3006791),(1438,9002961468658854166676),(1439,139103388999853),(1440,869299194305118257),(1441,572017632325853246),(1442,119860593524832),(1443,1153060609002946765),(1444,262470492037476332790507159556),(1445,14905446628855973748768),(1446,119688268305299409180672066),(1447,77380661434355422500454590),(1448,130306893258900),(1449,71939720383737310022566057),(1450,2576175536713549185944262510354485),(1451,68723436593188),(1452,119687567288493311217205314),(1453,13503521126143398363185),(1454,1022421581635739802),(1455,30830486412040401280090116),(1456,1652879341253935148),(1457,563003285440184340),(1458,3468379745757778223124),(1459,572025878663061566),(1460,101164800729109),(1461,46732801286149),(1463,262474119257666047147430658054),(1464,32040297801484556246286402),(1465,141570758156406662778598415596082377572356),(1466,172880724124562050131095079152427764719622),(1467,8523595835),(1468,56629010014249),(1469,21103644531929143125007023640412209156),(1470,1062939678187626516),(1471,1787996129121157170),(1472,68723436593172),(1473,4685914399718014181426),(1474,15089914069593136472110),(1475,101165137199237),(1476,51682885648403),(1477,9408979019154983493822),(1478,14610298719827256483879),(1479,2535563670948496279326200072478766),(1480,1000375239309907264132144767012),(1481,1319612968828518444),(1482,68726725238869),(1483,97311141642272),(1484,103364026269789),(1485,90713736257586),(1486,18777597050402363529304283675741339692),(1487,69827377856572),(1488,69826371108929),(1489,50583374045252),(1490,68723839246372),(1491,37480611406061045989883948),(1492,17614360195767043513140632422327566340),(1493,1148557007965921468),(1494,468400752680050724),(1495,4161232934),(1496,572024229798355023),(1497,1643872141999194156),(1498,215427258944531909753652264966),(1500,2150158272886847717549405613752324),(1501,2150098843603384418182525842767876),(1502,8523726907),(1503,508942496182009897),(1506,563012080190865453),(1507,508967238012370989),(1508,108307734503444),(1509,307041169819187842248950194242),(1511,262474118076930293647676858374),(1512,4169450606598961078320),(1514,982955826473932651420346269719),(1515,563017029469773901),(1517,815244447595552853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596311,get4 s2596311 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596311 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155a100c2010125 0xaf411f85810976 0x26540c68005014a 0xeec1e183c5140a) (w 0x4bc054843b0c22 0x9a456481451752 0x8040b5867f0ca6 0x109c1db8b5f16f2)) (q (w 0x29600386170c66 0xa040e782b703e9 0x2d7c0b580a50322 0x9a45648007076e) (w 0xc2433940a5884e 0x8d42c0832f057a 0x2d2c5d4812d0272 0x1c5c882d5028a))) (q (q (w 0x2a632982691592 0x2042d68b8d1409 0x4e41ca83eb0b02 0x18745648b5f1646) (w 0x185c31786210d5a 0xf0c2e7418d800e 0x2d34507843b047f 0x7dc33944138c2e)) (q (w 0x16040c185ad11ba 0x104c1b98139031a 0x9a4564814504fe 0x1c30e8617084e) (w 0x7d40b6818c8827 0x104c14082d105b2 0x9a456480a9025e 0x185c329861d084e)))) (q (q (q (w 0x2dac5da80a5000e 0x29607280e3000e 0x1e8c3c58963100d 0x6364fb878e82db) (w 0x2fa0fac3950c21 0x109c22380a5051e 0x15e42e444139076 0x64c0b58a848c67)) (q (w 0x2fc20980290046 0x17bc41d8447014a 0x2b5440b40a5884e 0x1ebc55787aa8827) (w 0x1e9c54e881e8cff 0x104c40f46bf9046 0x10e45b244139046 0x9fc14f832e92c7))) (q (q (w 0x4a45958b91032a 0x32c30e86170f22 0x111c0228007016e 0x2b224cac83b084e) (w 0x2656213899504d2 0x9ac166832b01a1 0x187430b8a190f22 0x11400380b70196)) (q (w 0x8dc2098427088e 0x10fc230883b132a 0x2572209c42712c6 0x23740408185014e) (w 0x114415e81b10502 0x4e413485810db6 0x187441983e107d6 0x2dc30b86530c5e))))) (q (q (q (q (w 0x6160038447008a 0x1b6c22882bd01a1 0x61409c82690b02 0x104c35f87491066) (w 0x2dc0658b090c3a 0x118c2348963087e 0x111c022800708c2 0x1eaa068c83b084e)) (q (w 0xeec24d41858456 0x2dc06584138c22 0x1c068843d0876 0x20ec2138447008a) (w 0x13ea068c5ef014a 0x32c58483e10776 0x10f421d89c90936 0x111c02280d108d6))) (q (q (w 0x29400384271076 0x1e5c56a879281a3 0x2b5456044fb8f32 0x129c40689968c5f) (w 0x20544158aa905fa 0x2b1c414462f8c5e 0x13ec0b5862f1062 0x8d411b816306e2)) (q (w 0xa40cb8193088e 0x17bc213828f0046 0x2fc052846b08c2 0xaac1a8462f81a2) (w 0x27e427d8a4f05de 0xa40cb821b0326 0x127a406c28f0046 0x2dbc1f083e90dd6)))) (q (q (q (w 0x5ac406822d0472 0xa40cb8193088e 0x109c14780010046 0x2fc2348463000e) (w 0x118431786bf01a2 0x2962f780a508d6 0x13ec44d867f0f61 0x34456640bf93f2)) (q (w 0xaac14640a5814a 0xa3e300880281a3 0x264446382c11125 0x12a409d81e50b1e) (w 0x25c4286859f0456 0x1804160c01f0b6a 0x18be02087c48bdf 0x112c021803f0325))) (q (q (w 0x8d4096462f8c5e 0x9fc183832f0662 0x181c3d14307828a 0x158424986ae8d7f) (w 0x114c57083c10e6e 0x14c34d843d087e 0xf0c2b046eb846e 0x1abc1e38bd08f8b)) (q (w 0x224e0198af6901b 0x2036029844f1019 0x1f1646487c50749 0x125c2b083c30e6d) (w 0x18bc0a2827f066a 0x14c34d87c51612 0x11ec21386eb046e 0xcd413f862e92bb)))))) (q (q (q (q (q (w 0x10ec3a484951612 0x8dc029869b12ba 0x1e8a375c4270dd6 0x6524aec8090c06) (w 0x38c060496380b6 0x265623f88e49323 0x10fc22983c10d3a 0x9a45648b6b087a)) (q (w 0xedc245469d884e 0xc1c22a89f78daa 0x5145d481b30b02 0x18745848ac91722) (w 0x324309864f0c2e 0x109c1348b210d3a 0x2d7a183cb6b000e 0x2072527c2a502d6))) (q (q (w 0x207621382691592 0x6cc2c082bd0db5 0x2a1613488dd0992 0x324584881d13ed) (w 0x16c415f4a9d884e 0x51413f8847061e 0x179426442bf84d2 0x2dca423c16b16f2)) (q (w 0xae416e81ad0126 0x24e42381b30b02 0xe941dd82bf0502 0x2dd4242848701f6) (w 0x9a4564812f153a 0x1a043278b09084e 0x18c400786490c26 0xb7600380c90c2a)))) (q (q (q (w 0x324584842713ed 0x5ac2f18754908f 0x24a3aac2a50546 0xafc1408755088a) (w 0xef4423812f01f6 0x10ec227847107fa 0x1b1c564830705ba 0x184c340864f1612)) (q (w 0x1854318800f0c92 0x2dac052869d0192 0x1c21382691642 0xa7c0c1832e8127) (w 0xde4298844b150a 0x2e440a2827f1752 0x1bec356861d0dd6 0x2c2423f847b0902))) (q (q (w 0x1a7406486171592 0x109c1348b2116d6 0xafe2228a4e81f7 0x4d44158443101d) (w 0x14e41314135830a 0x1ebc4148813063a 0x156c4fc81351062 0xa0446e81430306)) (q (w 0x6d415c82bd0a6e 0x6cc2c085a70db6 0x4aa09ac6fb04d2 0x170c2b081858472) (w 0x2de426482030a6a 0x3ec15f813502d6 0x10ec1b283bb0786 0x120423d8b590e92))))) (q (q (q (q (w 0x1bec327809308fe 0x32458486130c2e 0x29423c80070d3a 0x9a45908ac916d6) (w 0x16943fe4093884e 0x142207dc5b50bf2 0x173c1e183a500a6 0x27a450c87210a9a)) (q (w 0x1bbc2138ac905aa 0x6d622a8580826b 0x8e62d284a7142d 0xae62e783c311c9) (w 0xaf628481af0dd1 0xaf42e542bf8b02 0x27f422542bd8b02 0xa0c235846f094a))) (q (q (w 0x2dac21e843f08a6 0x109c1348b211592 0x23740fb8a0485bb 0x514040800502ca) (w 0x1c309862d04d2 0x2042e282808103 0x25840d985810b5a 0xfbc1f680a9025e)) (q (w 0x11bc5a683e707c6 0x18745848ac908d6 0x324309864f0c2e 0x109c1348b2105ba) (w 0x2072040cb6b000e 0x2c8416e8b0916d6 0x19da054c42704d2 0x9fc168821f175a)))) (q (q (q (w 0x12842a685cf0256 0xe9424583bb0786 0x4be36a8269000e 0x2a4097839506d1) (w 0x193c040843b026a 0x187430b86a1138a 0xb740648b090c26 0x2dac04980a5000e)) (q (w 0x109c1348b211592 0x24e11b880c8103 0xfc0218a5711c5 0x2a600083e70896) (w 0x2392097c00111ca 0xb760158135800e 0x12a2183c5950951 0x2ab440143ef8b1e))) (q (q (w 0x21da298c5b5051e 0x14c440a882b094e 0x8dc02945358b42 0xf9c1f689610a6a) (w 0x14d43ff89fe8a6b 0x156e071899c8a6b 0x8a411b87531431 0x18840168027032e)) (q (w 0x4bc35883a50df2 0x27842ad89d7090e 0x14d61b285350616 0x18b6404886b0f45) (w 0x19261388b830ab5 0x1a062d0889b12fd 0x64c1bc829d0895 0x1604310802d004e))))))) (q (q (q (q (q (q (w 0x121c21381390c92 0xb401381928d3b 0x200a375ca2b0c42 0x8b4340c6810d7e) (w 0x2bbc0168027032e 0x19242d385b10c42 0x5940b581390d3a 0x19d41d286a50dd6)) (q (w 0x1c213812f0d62 0x14d431687ff090e 0xf0423084530f16 0x1c213843d087e) (w 0x280451a4535900e 0x1e4a316c007046e 0x1d4e3cc878d0472 0x1ec240ec02b16bd))) (q (q (w 0x1c564ae87630e2a 0x238a423c2391051 0x226e0b480418082 0x3940b480410895) (w 0x582020c65d0c2a 0x148426a497f8a36 0x275e040878a933b 0xde24fbc2370ac1)) (q (w 0x1bac35189fd82d6 0xda433286971136 0x13e61cb83a309f2 0x17ea332c02b000e) (w 0x131c290857d11d6 0x112a263c16b12c2 0x109c332857d9556 0xac04080a5000e)))) (q (q (q (w 0x28ac4fe844a8ccb 0x104354800901c6 0x199424586cb0d9e 0x2040528007084e) (w 0x2dc30846658056 0xe541f380a90896 0x109c01586650153 0x2940408535000e)) (q (w 0x29b434d80928ccb 0x109c003843b08c2 0x24e4eb80a50cca 0x2aac185855b0fe5) (w 0x19ba332c0070056 0x28d43788a010452 0x594279862d0a66 0xa9c56f826f02d2))) (q (q (w 0x1bc618580070546 0x1a1432a812d0661 0x6bc2c085b10372 0x8d414e8ac90de6) (w 0x28040c9821d0452 0x18b455580230052 0x156c4f086f101ca 0x1c21384870616)) (q (w 0x58c11c462d8a6a 0x1b2c27c848a8cab 0x201a342c4270082 0x294040862d0126) (w 0x18b600386848127 0x3ea342c7150f31 0x11e4316855b0606 0x31c342895d0056))))) (q (q (q (q (w 0x3c27c87768c5b 0x18b40b583771456 0x109c2be802b000e 0x109c054802b000e) (w 0xc5a007c02b000e 0x7c0e440a9803e 0xc5600f83148393 0x23c218bc01f0e65)) (q (w 0x7c470462d803e 0x1bce00f89068de3 0x241238ac01f119d 0x7c1714733803e) (w 0x1dde00f878485c7 0x262a3c2c01f1311 0x7c46847f3803e 0x234600f8998919f))) (q (q (w 0x91a00ac01f0029 0x7c00c4247803e 0x7600f801c8033 0x26e23a0c01f0e81) (w 0x7c51248e1803e 0x23c600f8a3c91d7 0x26121a4c01f0691 0x7c54a4905803e)) (q (w 0x261600f8a92920f 0x221a4c4c01f1629 0x7c57d4887803e 0x266600f8a229317) (w 0x2420f5c01f03d5 0x7c3a64091803e 0x26e600f8b528e9b 0x19ea00fc01f11f9)))) (q (q (q (w 0x197c4f1821f039a 0x18bc44d802f04de 0x104352881d1642 0xde210fc02b084e) (w 0x192409c867b8d56 0x1ffc10f88fd8012 0x11142438007084e 0x9bc32f86c493af)) (q (w 0x1a94590889b005e 0x109c020881d13fb 0x141c2ac4a058056 0x6bc33986c50d62) (w 0x5942f2830f0272 0x2814515855b0c92 0x1c21389d70ffe 0x14d40078487090a))) (q (q (w 0x3ec18e87a28a0f 0x31c342895d08f2 0x16fc04980a50a6a 0x1a0c18940fb8102) (w 0x1b5413780230d26 0xa9451a83c7077a 0x11144ff848b054e 0x131c515895f07ce)) (q (w 0x63405f80fb02d6 0x16d421d8461089e 0x109c4ae8685001e 0x31c0498479000e) (w 0x29404085bf0a6a 0x280410d816c801f 0x1c22580e11556 0x20429a80c70126)))))) (q (q (q (q (q (w 0x2fe21385bf014a 0x19dc1ad85b11395 0x278c11686a50d56 0x3ee0008a0106f2) (w 0x3ec02089fd16bd 0x160414c8ade81f7 0xd6c37c85a70a66 0x278c35286ab0d02)) (q (w 0xa450083790326 0x19ca0b6c0010046 0x9bc32f89e3039a 0x2c84317889b005e) (w 0x5b40208b5f0d4a 0x3c243800701f6 0x1114213843b08c2 0x14d404987ff017e))) (q (q (w 0x23f405280810b7e 0x2fc213800f090e 0x3e040878b014a 0x3c01585070af9) (w 0x20429a8007084e 0x3e05285bf0126 0x257c05fc9b31469 0x3c07dc16b1456)) (q (w 0x1c04080a50a6a 0xac51a400f8b7e 0x87a0b6c0070102 0x5b4072844b140a) (w 0x11fc0038081084e 0x1dda0b6c0a5001e 0x1d4441187a70556 0x294007848102da)))) (q (q (q (w 0x1e64221878c82db 0x27b42c0421f8f02 0x1ab41ad86930887 0x112c0b283790d4a) (w 0x38c05c8a2b0ab6 0x109c10f816d0012 0x120423f84790102 0x28d20b6c0a5001e)) (q (w 0x2040038a2b12be 0x5b4015850782d6 0x27e4572882a82db 0x16fc3d48ab510d6) (w 0x28ac4d980cc8d03 0x28cc340821e8d07 0x18d4341821f82d6 0x63435886710df2))) (q (q (w 0x10ec230849308d2 0x1c040842702da 0x120423f85bf08f2 0x5b6052800f08f6) (w 0x1d2437c821f0dd5 0x11a40c686b1025e 0x10f421f84610926 0x1c040842702da)) (q (w 0x120423f85bf08f2 0x5b6052800f08f6 0x87e01580071469 0xeec250832b005d) (w 0x5a4097844b054e 0x104352821f01ca 0x11fc0038081084e 0x3c0b680a508f6))))) (q (q (q (q (w 0x1602020c02b0872 0xc143a7835b0dba 0x38c05c855b0896 0x16fc21380410012) (w 0x3c23d848108fe 0x2772020c16d014a 0x1a6c40588170b4a 0xa642c046719046)) (q (w 0x2a9c50c86df0666 0x4e45a586830d03 0x11a43a486b10c7a 0x109c020843b092a) (w 0x11ec23f80070102 0x3c240816d0ce2 0x10605284790b7e 0x4e45a586810dd5))) (q (q (w 0x11a43a486b1025e 0x10421e843f092a 0x1c04084270ce2 0x120423f85bf08f2) (w 0x3c0b680a508f6 0x2fe00380be8083 0x10f421f846911a5 0x5ac515895f017e)) (q (w 0x204213800f0082 0x4ec1a4400f800e 0xd941dc8715095e 0x156a020c4a70b46) (w 0x18840b280b90886 0x2fe349802b0dd6 0xe945ac81af025e 0x5b623d848108fe)))) (q (q (q (w 0x204c41882ab0081 0x112a020c7970f5e 0x2c8455580bf15ce 0x1045eb85790aea) (w 0x3c0038081084e 0xac052848108fe 0x110e4e4881e8083 0x294213804102d9)) (q (w 0x10e422180070102 0x19840a64041801e 0x75c0a6416d8c72 0x20a45198ab4829b) (w 0x18f450886f90d06 0x1d241778a450d62 0x169421d849308d2 0x204c41882ab0b46))) (q (q (w 0x2bc440f87970f5e 0x11fc240847b0082 0x11e40038081084e 0x238a020c00f014a) (w 0xbc2258043007e 0x1d2a017c62f14d6 0x4f43b187570472 0x4bc27c844a8c73)) (q (w 0x204052842701ca 0xaac07b44f9800e 0xc4c15a85cc8cc3 0x11542c081b30d26) (w 0x76c57f467193fe 0x19c424288b711ce 0x2e4515855b02ca 0x112c1f384f9146a)))))))) (q (q (q (q (q (q (q (w 0x20405284271556 0xac21c8041000e 0x3c40384391392 0xbc05f44f98082) (w 0x1b5432e835b0d52 0xac24586cb0d9e 0x2fe0748700805f 0xf0c01788e7100d)) (q (w 0x109c27c8395072e 0x3c0038081014a 0x200a017c4390082 0x201a1adc7fd0472) (w 0x113c00389ff08de 0x17a41168b5a89f3 0x9bc14c8a0115de 0x1be43248581146a))) (q (q (w 0x1ac40d7816902ca 0x11bc5a6863d0d06 0x20421389c50b52 0xa66052844f000e) (w 0x10ec22780070d5d 0x242324c0a5084e 0xcc0f3808f048e 0x1b5c08a828d0202)) (q (w 0xaac2d182ef148a 0x1ebc32483b90f2e 0x20405284f90532 0x118402080c7001e) (w 0x79e213802f0876 0x19e21adc35b1011 0x16040d9864d017a 0x8b42ab85c10b8e)))) (q (q (q (w 0x59414e829f06b6 0x2aac50089b302c6 0x113c02080070102 0xbc24383ed0876) (w 0x79c1f3844b07c6 0x3c4038427014a 0x16b44e5402f8082 0x1e9c1338a768083)) (q (w 0x109c017878f1592 0x20407d402f8102 0x1e8a017c02f000e 0xbc213843d08d6) (w 0x1a7205ec00f0f5e 0x3ee37586a702d6 0xbbc18e8b41032d 0x16c4ac8809005a))) (q (q (w 0x36c155843f01ee 0xf9c22580e101c6 0x1c040812f13fe 0x11bc0528453087e) (w 0x2f4213843d12ee 0xbc4bb87ff005e 0x8b600a871683cf 0x2044bb81e70f15)) (q (w 0x2ad44fc41e7805e 0xd2c37c816b1466 0xbbc09786b10dd6 0x10fc24984690e92) (w 0x11fc23d831d087a 0x1e5c41885350556 0x29421381e7103e 0xbc00780070102))))) (q (q (q (q (w 0x4bc07d41e7817a 0x109c4e28b4d0d62 0x121c24280070102 0x3ee23785a9014a) (w 0x2b241338a770f1d 0x109c429843f01f6 0x79c05e802f0102 0xbc0f384810a6a)) (q (w 0x87a017c081014a 0x2f62ad82a702d2 0x173a0f3c47b1329 0xeec1e184a10652) (w 0xac55580bd03ce 0x109c2358af10886 0x3c0038081014a 0x5b406640bd805e))) (q (q (w 0x27fa0b6c0090c5e 0x122a0f3c44b07ce 0x19cc36781af036a 0x2e451581650372) (w 0x112c1f3816d146a 0x27fa0b6c0071556 0xb5c39085cf0786 0x141c4f480bd02da)) (q (w 0xac555844b07ce 0xbc00380810876 0x79a0b6c0a5084e 0x1c04084271556) (w 0x11bc052844f017a 0x2dfc33941b582da 0x28620f3c2cf0b8a 0xcc42d6812d0cae)))) (q (q (q (w 0xa7414f81e7057a 0x1b041f3844b03cf 0x8a411a823702d6 0x6d450089b3043a) (w 0x294213816d08de 0x1ffc05e802f000e 0x13cc14c40bd817a 0x19944f085e90876)) (q (w 0x2f424385a90616 0xbc04080a5084e 0x5b60968334817b 0x25620dac3090ced) (w 0x112c0718081025e 0x10fc07d89ff07ce 0x10f4237897708a6 0x109c0528007017a))) (q (q (w 0x8a411a81e68533 0x9c0cb8193043a 0x258456d8299005a 0xf9c1f183ed0896) (w 0x114c21f80fb13fe 0x109c21e846f12ee 0x1c05280bd005e 0xc842f48822804f)) (q (w 0x1b4c04d8ad10606 0xa540ae815f0392 0x36c088810101fe 0x270413385a30596) (w 0x13dc279878f1592 0x10f423080270ea2 0x11e40408427017a 0xb72013c00f014a)))))) (q (q (q (q (q (w 0x109c21e843b103e 0x24c052847b08fe 0x2f60178027001e 0x20a407dc5391605) (w 0x2f41dd83c313ee 0x112c4098371094e 0x10ec0158aab0a0e 0x1c0408427087a)) (q (w 0xbc04984811062 0x2f6013800f014a 0x28cc4098ab5108d 0x1be4418816302d6) (w 0x1baa0f3c81f0d62 0x79c341843f025e 0x124c23487490c7a 0x11fc240847b017a))) (q (q (w 0xbc013881f0126 0x2040528427001e 0xfc0ca400f800e 0xbe0ed82de804f) (w 0x200a040c01d0e01 0x9a459040938c0a 0x2f63ab8984814b 0x2c22097cab70f25)) (q (w 0x3c3b841e7814a 0xd4417680a88533 0x2a41a542bd869e 0xaf4120824d0e66) (w 0xd542e188e4857b 0x279c0fc89c285bf 0x239439c84ef0aae 0x173a1adc02b06aa)))) (q (q (q (w 0x114e165829312de 0x13e60ab85a31501 0xa4c176859311d5 0x141e0ab85a31572) (w 0xb4409582270ced 0x187459687c50ca6 0x2942a68b090c2e 0xd6a29ac2df04d2)) (q (w 0x8b22e3c2df092e 0x2a2116c01d0032 0x18be1a58351049a 0x11ec1a485c70ef1) (w 0x9ec42e829908fe 0x10f421d802b0e5a 0x12a22e3c427001e 0x150417189d90aca))) (q (q (w 0xbcc2fd85830b1e 0x1cb423c8605063a 0x13bc47242f386ca 0x14d2277c02b000e) (w 0xac003847f08f6 0x109c21e80c90876 0xbcc3bc8771001e 0x1df421d85c70eca)) (q (w 0x14d600784270efe 0x68407580730e09 0x2a42ff821314d2 0xbb439985930b2e) (w 0x168c55c88870526 0x1d5c26c838b02ae 0x141a176c2af08f2 0x4ec5794507855e))))) (q (q (q (q (w 0x1404410413f827e 0x12c419c85930b2e 0x168c55c89790526 0xb7c24b82bd02ae) (w 0x11ec21d83650056 0x4fc23c842708fe 0x1e7215ec2af018e 0x25e4165843b06ca)) (q (w 0x201c0ab85a31572 0xabc0638427057a 0xaf428382ec857b 0x31c1578479027e) (w 0x164c2fe8b38827f 0x49416480e101d6 0x221c47781010246 0xd1c1208259049a))) (q (q (w 0xae215ec31d055e 0x11ec57882bd0596 0x1c23c842708fe 0x2f215cc8290eae) (w 0x1e4c06582b90126 0x2cb205ec2af08f2 0xabc44e42b98a9a 0x4fc05e860504b6)) (q (w 0xd6c3cb40bd8a6a 0xce621382bc85db 0x19641adc2270255 0x16b41e183a51122) (w 0x13bc2e685cf13ce 0x10ec01582df000e 0x7343e244b1884e 0x2941408b09165a)))) (q (q (q (w 0x324007842704d2 0x1c19c82cb0a0f 0x245219cc4270876 0x1c0427784b1063a) (w 0xce400d8013002e 0xac16f849705da 0x109c23f847b0876 0x14d409f82af08f2)) (q (w 0x1bd422540bd817a 0x11541e189ff07ce 0x1c21d85cd0b9e 0x11e415e82cb055e) (w 0x31c05e8807084e 0xc741a5413f8a6a 0x2f43a3813e85db 0x54c28884ac817b))) (q (q (w 0xf0c2a68890827f 0x173c0f985790b5a 0x24416582e30b9a 0xd9427c8799027e) (w 0x109c23f847b15e2 0x1d8c06382af000e 0xce6415880904b6 0x1824277821b0c59)) (q (w 0x1d8c157847f08f6 0x20c419c843b0aa2 0x202421380bd0a6a 0xa3205ec853017a) (w 0xce60ab85a308a6 0x2a3c4f1445390ba 0x7240538101063e 0x1840f981fd0256))))))) (q (q (q (q (q (q (w 0xeec1e286730942 0xe94329862505a2 0x2c2430b8613165a 0x109c13480a50a9a) (w 0x32401587350f36 0x31c1b284530f02 0xd6c33945358ece 0x29430b435b8ca6)) (q (w 0x13bc25882d106b6 0x72c09f87ab05be 0x114c3c080c90a6a 0x11ec57883650056) (w 0x1e6c23c842708fe 0x31c3d7800f0ece 0xe541cb848a8963 0x32401584ef8c22))) (q (q (w 0x109c0528b090daa 0x10ec1b284530f02 0x1e6c21380c70962 0x1ec43d7800f0ece) (w 0xd1a05ec853017a 0x221a229c315110e 0xa34148831704e6 0xc5e2d082f11482)) (q (w 0x227431782e5110d 0xabc30187310963 0x5400e86f68a6b 0x12c630184b08b8f) (w 0x155a14bc85d052d 0x1de45ac88c90786 0x29417986170c42 0xac14b87650192)))) (q (q (q (w 0x148421e843b018e 0x109c396831d0bf6 0x11e43018007001e 0xc74005429788f6) (w 0xa5c179c60305ee 0x1d1c2584297817a 0x2f414b8299055e 0x3ac0aa8702852f)) (q (w 0xa44534828d04ea 0x16841788b330c5f 0x1926007877f055e 0xabc04881530355) (w 0x1ca410080a68cb3 0x38410d82590546 0x1f407b86590776 0x189431883c500c2))) (q (q (w 0x2c243098615074a 0xbdc21d8269014a 0x109c06380cb0192 0x1dfc1578763000e) (w 0x1e6423d847f001e 0xa5c40488530c92 0x294c4684201817a 0x18c61908aa0852f)) (q (w 0x164c1488649919e 0x16842da82fb052e 0x8344ef81a08cbb 0x233c2c983211672) (w 0x1cc0aa828d0526 0x38407480eb0dfe 0x16d439a85a114d2 0x5640d346658f62))))) (q (q (q (q (w 0x3ac15286ff02c6 0x1f407b80e101d2 0x31c332878104d2 0x214c0078767084e) (w 0xadc25e8aa68ccb 0x73c113853706b6 0x141c3e285570256 0x1bec30b89f90942)) (q (w 0x32c06486130c9e 0x2c241d283c30776 0x109c21d80a5087a 0x12f619081c8844f) (w 0xd6c2fd851b0566 0xb2c0e7852110fe 0x141c3e282df0aae 0x167c11382c10f56))) (q (q (w 0x185c1d283bb0786 0x32c0648b0906ca 0x223c052843d0876 0x109c23f847b0cca) (w 0x2f42df8479001e 0x8043d887350f36 0x220a05ec2010f46 0x109c0f342018b06)) (q (w 0x185c07289e283cf 0x89e184855b0666 0xae2160ca970ced 0xb5405280c904d2) (w 0xb064f482c08573 0x14042bc8b9b0959 0x89c160464f8b9a 0x31c27c877d0ccb)))) (q (q (q (w 0x2d64358802b06ca 0x11fc00783bb092e 0x10ec4e8885308f6 0x109405a4671884e) (w 0x3ac37b806f0106 0x1c4458d898b01d2 0x11fc16e46818e5a 0x20c01d468388f6)) (q (w 0x4a427c86808d0b 0x31c00786710942 0x214c213843b06ca 0x19c605e83250c1e) (w 0x2d64140854d1579 0x173c2e683c30af2 0x1a063be876505aa 0x79c11382c10f2d))) (q (q (w 0x109c21d802b13a2 0x2d641d286b110a6 0x11ec23f83bb092e 0x89e213843b13a2) (w 0xb0621386830875 0x2132349c2d50b9d 0x1a765eb85cf0652 0xac4e887971556)) (q (w 0x1a96213843b0786 0x97449589af06bd 0x1094454839304be 0x1a94349872700fa) (w 0x183c1b282c10786 0x27440158681064a 0x128409484270876 0x214c0078671044e)))))) (q (q (q (q (q (w 0x2aac426425f817a 0x2f5c25085cf0652 0x1df434183bb0786 0x274413d82ad0ce3) (w 0x1a9e213843b0056 0x109c21d868310a5 0x8e4497801e8d83 0x9741c085a50a72)) (q (w 0x1c9c09f807d084a 0x128409486a50d26 0x1a0436083bb0786 0x3c307825f0d4e) (w 0xd944e8832508f2 0x214c213843b0056 0x3c338425f817a 0x109c21d802b13a2))) (q (q (w 0x1a72338c0bd10a6 0x1a76213843b0786 0xd9442980c709f1 0x9ec33884270876) (w 0x1b162bc82808ce3 0x207418483051549 0x1b2e2258851054a 0x1a4c3938ac501c2)) (q (w 0x1a9406480a504d2 0x128409482c10786 0x1a04063847f044e 0x2744429802b0ce2) (w 0x3c05e84270876 0x214c00786a6844f 0x109c36542c1817a 0x141a338c2690192)))) (q (q (q (w 0x141e0f387c5065a 0x10942b885390701 0x1e4283882904ba 0x4a435286930e4e) (w 0x1b041dd83c30942 0x11fc00782c10d02 0xac1b289d108f6 0x2f442984270876)) (q (w 0xce2113c22704be 0x10ec1b280c70d4e 0x97e418877f084e 0x1e640f38a030d25) (w 0x3c113883104be 0x2744213843b10a6 0x89e05e847f08f6 0xa9a12fc3e70af9))) (q (q (w 0x18d4023861b0612 0x6ca160c0cd146a 0xc2425f83398cf2 0x2e42ad8a2b0b02) (w 0x2aec555844b0582 0x1992160c9ff08aa 0x122c34e86cd0da2 0xe5c1ca802b1556)) (q (w 0x97a1cac4270876 0x214c213843b0056 0x64040425f8582 0xae421e4081802a) (w 0x3c12f82b9884e 0x10ec0158007044e 0x2f44f48427087a 0xf0c349839484bf))))) (q (q (q (q (w 0x10f4003822704be 0x97e21380bd0876 0xa0459681cd065d 0xe5625f81728583) (w 0x111415182a50612 0xb34169867688ab 0x89c12f88068ae3 0x97e36285cc844f)) (q (w 0x115418286df0b01 0x2405c855b0896 0x2600380cd1556 0x87a05cc6010cb9) (w 0xcac2ad82a7008e 0x125c34183c30ac2 0x1ae4225877905be 0x1c13d82271556))) (q (q (w 0x10ec015847b08fe 0x1dfc05e8853084e 0xbf41cd421f801e 0x214c063821f05bf) (w 0x85c093421f844e 0x7242d2831f0bf6 0xc84551445591a2 0xab40ab8a80892f)) (q (w 0xd9406385a10532 0x109c10f843d0876 0xc8453e421f844e 0x4ec0e442998b4a) (w 0x19a40f380088cbb 0x2d6435883a50c6e 0x18de23d847f084e 0x2c6c05280e10ce1)))) (q (q (q (w 0x109c15887650e22 0x4a40638007064a 0xa9c0238a348ccb 0x1e4c2b0832b0ab6) (w 0x112c1b88393084a 0x19a6555871300fa 0xe4c498837d06bd 0x40c523841b0132)) (q (w 0x291a1bec75701fe 0x7ac09084730132 0x1d5c391807d06fa 0x125c175865c86fb) (w 0x18044b8822b027e 0x19c407085b506fa 0x199433480a50a0e 0xeec1e184a10252))) (q (q (w 0x11e400786370772 0xd9406380070b7e 0x109c21e843b0056 0x89c10f847b08fe) (w 0x125c22a465d817a 0x197410f878a88ab 0x4fc1f78296892f 0x16d414788030a1a)) (q (w 0x13ba09fc7470b3e 0x79c05280c90daa 0xac003865d092e 0xa3e213843d0876) (w 0xe042b784cd0951 0x109412e850d0726 0x141c03e872906fa 0x384250859f0252))))))))) (q (q (q (q (q (q (q (q (w 0x18dc33883b90776 0x16fc23c847f08f6 0xd940638007044e 0x3c3bf843b0056) (w 0x87c21e8799014a 0x13bc1478427017a 0x79c05280c90daa 0x10ec015828f0f32)) (q (w 0x87c2138007087a 0xbbc00487ae817b 0x3ac3808021106e 0x1df41568a6901d2) (w 0xe6c3b3421f818e 0x2b42113c86b05fa 0x72404b86f70642 0x40407f87110042))) (q (q (w 0x1de4396862b0012 0x1774088839b0a36 0x16842da82fd10d2 0x87c23c80c7044e) (w 0x11ac230800f084e 0x19b4234844f0d62 0x2f400387490c7a 0x2114018400988fe)) (q (w 0xc844a781250416 0xec379810b0106 0x4c0398155106e 0x29a407480eb0e02) (w 0xc63be82ad01b6 0x862085c0db044d 0x25c13783050c86 0x1c4433c85210642)))) (q (q (q (w 0x155c0e4821b044a 0x404445862b0462 0x2d441cd872d0ef2 0x21a42ee81110a02) (w 0x16842da82fd01b6 0x1804324886882ab 0xc40aa810a843f 0x1d24004843f06ca)) (q (w 0x11e40078427000e 0x124c235847f08c2 0x1dc2004c0bd092a 0x10fc063880705be) (w 0x109c4ff846f0782 0x1c05e844f001e 0x29a43b840318012 0x556070800f01b6))) (q (q (w 0x2401883e71242 0xc60ab8ad68013 0x1e2a113c0e11241 0xa3e00480bd08d6) (w 0xcd42b08305005d 0x2ee2017c23b0f8e 0x1c5c16fc0210c6e 0x11fc21380e901d6)) (q (w 0x1e043c1844f08d2 0x1e5c00787650a6a 0x2f4004878b051e 0xc0c5cb80ac86fb) (w 0x2540908127020e 0x3ac27d802f0e26 0x34c06c871700d2 0x1254249846108f2))))) (q (q (q (q (w 0x1e0c23f87490d12 0x3c3b285350f02 0x2f4004828f0f2e 0x11a421382de815b) (w 0x1e043c1847f089e 0x1e5c00787650a6a 0x243c580bd051e 0x118414784fa820f)) (q (w 0x72216fc009017a 0x49c19086f112aa 0xb7c0178713012a 0x40407f81070e2e) (w 0x1e04056837d03d6 0x12543a485350d12 0x11e43c5847f0926 0x1d943c180bd08c2))) (q (q (w 0xa3c3cb8731001e 0x36438540098012 0x1eec4ff402f81a6 0x2f4235844f08de) (w 0x26c16d870a815b 0x49c17180ff0212 0xaf4070831d0246 0xabc05683e70896)) (q (w 0x3c3b88479084e 0x41e05e846b0e8e 0xa3e12282510391 0x1ff433b81cb003d) (w 0x23742648309060a 0xa3c0d242bd82c6 0x14c118814a85b7 0x1f415e82db1006)))) (q (q (q (w 0x184c30e81010cb6 0x31c065814303d6 0x9a407187b90502 0x1eec2308479014a) (w 0xb543a3800f0ee2 0x112c070846b07da 0x1e8c056842707ce 0x2405e846b020e)) (q (w 0x156c15d8990815b 0xa1421f802d0c2e 0x109c052826903ce 0x2d643a481078c9a) (w 0x113c23f8469000e 0x72215dc009017a 0x45408880850202 0x2c2421f42bd8de2))) (q (q (w 0x27fc24583c10daa 0x41c36142df889e 0x113c16f83fd0d8e 0x1c16fc427014a) (w 0x2405e80ad0576 0x2b632d814a8013 0xaee0ea81cd014d 0x20221bec3950b01)) (q (w 0xe5600480bd08d6 0x168417e80db0c5d 0x2d640838799055a 0x113c23f84690e92) (w 0x1f5c007877f017a 0x41e00483951062 0x20c41cdc2fd1619 0x24007877f072a)))))) (q (q (q (q (q (w 0xfbc16f879887df 0x243eb8395020e 0x162c4b44009817a 0xdc403e8392817b) (w 0x1a52083c40706ca 0xe5642982df818e 0x126a1f7c4731349 0xac2094497904a)) (q (w 0x1c213843d0876 0x15942ac87788827 0x86c2c18a730a42 0x26f41a6885f0a02) (w 0x11ac3be860305ee 0x39418e841308c2 0x3c3b3883b01c6 0x3841ca44138012))) (q (q (w 0x133615783959076 0x10fc277c02d12b1 0x3dc06385079112 0x28543cb800700fa) (w 0x38407180e505e6 0x11ac15784271076 0xbce0048413099a 0x111c083c1070935)) (q (w 0x233a266c4270876 0x2d1c2eb8573041a 0x144e2d08513083e 0x14d6246848f1349) (w 0x11cc317c10303d5 0x106420f89a50a6a 0x14d639a807d0726 0x133620980090999)))) (q (q (q (w 0x27d2085c00f0215 0x157c2ab812b0466 0x185c1f4849f0ca6 0x32c37787491192) (w 0x11ac231800703ce 0x111c41d80e3014a 0x28c43784233884e 0x14d43d289970b4a)) (q (w 0x8cc3a487ab1066 0x104c28380c703ce 0x38c07085b50e6a 0x29422383711076) (w 0x1ebc0858781084e 0x1334004846108d6 0x276a085c2f3000e 0x126c21d80b70056))) (q (q (w 0x111c022800710a6 0x1e5a119c83b084e 0xbce070877d142a 0x1bdc093848f0031) (w 0xc843888083012e 0x3fc08181c90c56 0x14645a887790202 0x17743008111022a)) (q (w 0x168445082fd01b6 0x104e2da872d0eca 0x6424681030241 0x1c4c20d8421012a) (w 0x13ec2cf862b0726 0x10fc38b836500d2 0x1a5406380d901a6 0x16d4213844706e2))))) (q (q (q (q (w 0x3841798413142a 0x3c119846108d6 0x486004810b1076 0xbcc2098a1509f5) (w 0x8cc230800f08d6 0x42c004883b01c2 0x13ee04b811e899b 0x4440f586f10be6)) (q (w 0x14d604d805883d7 0x2d442ee45f382ea 0x1c5c2f986f10392 0x18de398810101fe) (w 0x444378832109f5 0x167c31587130c6e 0x31c51a802100fa 0x111c0228371000e))) (q (q (w 0x1cc42da80e3084e 0x3841798413142a 0x3c119846108d6 0x6438b44fb9076) (w 0x3fc081842111c2 0x157c0f583930436 0x4a41ef83e90e26 0x18843c886b31192)) (q (w 0x11a402283710c2e 0x10fc03e83650e62 0x111c23180e309f6 0x104c50a8007084e) (w 0x8cc230846b05e6 0x190e007883b01c2 0x18ac31b81eb0e25 0xdc432180210b3e)))) (q (q (q (w 0x111c03e87310b6a 0xbcc2098a15084e 0x384119846108d6 0x18da0f5c00f1076) (w 0x25c190811f0042 0x18ac2ec87130de2 0x3d40f589590b3e 0x48426684fb00fa)) (q (w 0xdc40038a150e62 0x38c2138447008a 0x11ac17984130b6a 0x20ec070823308c2) (w 0x486007810b0012 0x894195817311b9 0x274c41481eb8abe 0x20cc1f083e91026))) (q (q (w 0x18543a487910cce 0x141c0658b090c2e 0x11ac1b8800f01c6 0x109c223883b008a) (w 0x2408582330242 0x4a43c842f3800e 0x32c58d86170e22 0x38c28382b1018e)) (q (w 0x9ec0708325001e 0x109c223883b008a 0x1c004810b0242 0x45412186f08827) (w 0x13362108087016a 0x1334523848d0c5d 0x1f407087570e46 0x2c1c27f86b489f7))))))) (q (q (q (q (q (q (w 0x4a456a84fa89ff 0x185c3a4879107be 0x141c06380cb1612 0x20ec022846101c6) (w 0x8cc0908427088e 0xbcc00380090216 0xfa40f542f38826 0x23243c886671066)) (q (w 0x2c2430b86150e92 0xbcc07185070196 0x20ec0228463001e 0x8cc0908427088e) (w 0x42e00380090216 0xe4a090c0e11075 0x3fc1e783a900da 0x1a1c5a8810f0a3e))) (q (q (w 0x55441d41eb895a 0x123c5a241558f16 0x42c0aa42f3891a 0x119c25241558012) (w 0x10f421f8447005a 0x201c06388890506 0x48413484b10d2a 0x1eec21387a3055e)) (q (w 0xf3e3a3800f0ee2 0xa1c21f826d09dd 0x5b2136c4270506 0x1840ea81cd014e) (w 0x2d341f083eb165a 0x194413482b90502 0x32c30a86170c4e 0x1eec16a826d016e)))) (q (q (q (w 0xa120b6c045001e 0x2d120eac43f09de 0x4fc20c826d891a 0x8c4465413f9006) (w 0x4fc2ab85610982 0xeec1e18b5f0726 0xd9430883b70772 0x3c3b887bb084e)) (q (w 0x32c134880706e2 0x2cb41668676827f 0x12ec27e84708573 0x75c2b08559077a) (w 0xae416982310502 0xff45af8a5f0a62 0x1f409f843b08c2 0x201c0078771084e))) (q (q (w 0x1b1c065861d04d2 0x38c0ea87bb1612 0x111c022816d04d2 0x109c3dd83cf1076) (w 0x42e0aa810b0012 0x237209fc0a70259 0x55629b8a330612 0x1c0a0b6c0190b8d)) (q (w 0x1984039806909b2 0x1e6441d80e101b6 0x1ec4007877f0012 0x38c0ea43b78216) (w 0x31c13480a5079f 0x109c41d80e10d2a 0x1dfc15787d70012 0xedc08587b1001e))))) (q (q (q (q (w 0xfae04b80ae876f 0x1dfa1fec5270abd 0x20ec070800f0d2a 0xab406d810b0012) (w 0x104e085800f0efe 0xa040bb824314b1 0x40c08882cb0de2 0x205439484cd135a)) (q (w 0x20c41ef88330252 0x11ac3a4879108c2 0x1dfc03e88090466 0x2c240638763001e) (w 0x111c02280cb0c2e 0x9a43eb80c9084e 0x1e6400483b71076 0xcca119c10b0826))) (q (q (w 0x7221dbc309044a 0xf3a238c6f112da 0x111c02287d704d2 0x104c3cc883b084e) (w 0x2611980090216 0x299a085c46b0261 0x9d4085877d0b42 0x3dc03a806b0dee)) (q (w 0x1d94240883b01c2 0x3c3b880c7001e 0x1d40358a788217 0x168406d80f7058e) (w 0x25dc41d877d01c2 0x42c3b8800f0902 0x5ca085c00f0eca 0x223c085413183f6)))) (q (q (q (w 0x42e004800f0ece 0x8ce092804d0245 0x8ca209c10108a5 0x442119c413062a) (w 0x96404744538826 0x114c086834707b2 0xdf21ecc413062a 0xa8c15285e30622)) (q (w 0x160425d8b6e86fb 0xd5402283e90536 0x119c21f84470bce 0x20e4429883b08de) (w 0x114e00484270b52 0x55c1c588870355 0x12ee576810a894b 0x1e8a266c06910e1))) (q (q (w 0x12ee25d80090902 0x2c1a8824d0629 0xb9444387848017 0x1e2a277c00b05ea) (w 0x12ee00484810976 0x13ee25d8bdb0215 0x223c090c1210d29 0x13f608584bb001e)) (q (w 0x14c63c9885b0ad9 0x9342b085011331 0xe4c32c84070436 0x17cc303859f0f26) (w 0x1a41b283710016 0x34c38b843f11aa 0x118407080d905ee 0x109c3c583951076)))))) (q (q (q (q (q (w 0x1e04398800f111e 0x114c3cb80090216 0x13ec25d84fd018e 0xe560ff81728217) (w 0x14cc21d82311019 0x19bc37d89c506ce 0x199c33686750c2a 0x7fc137804702e6)) (q (w 0x2b7c15182a70982 0x1dc21b3c4270896 0x114e00780090902 0x7fc0b9867b0cd5) (w 0x17b419183e90982 0x111c022800f0616 0x5ce004883b084e 0xd9a25dc10b08a6))) (q (q (w 0x121c2428481001e 0x24185855b000e 0x13ee29585e886cf 0xd9c25d80e114d1) (w 0x42c0b980db0216 0x12ee240878a86cf 0x24085836702e6 0xd9e06380f68217)) (q (w 0x2f2a27ec9cf065d 0x12041aa8487090a 0x14ac2ac43558012 0x32c30b8b4c8b8f) (w 0x17ce21f843b0192 0x2ab4286859f060d 0x160425f83788c5f 0xa8c33585e30d56)))) (q (q (q (w 0x121c222837d054a 0x7f409f833286fb 0xae209fc30b134e 0x4fe09f82c105a6) (w 0xf24329862500c2 0x185c309861d077a 0x10fc2f980cb0d5e 0xae6134830b000e)) (q (w 0xae41aa8b551639 0x38c2438485000e 0x9a4052837d0896 0x109c085800f0012) (w 0xf040168b488573 0x17b21aac43f050a 0x2cc21cac8dd072a 0x188430b86730622))) (q (q (w 0xf264a6802d03a6 0x1f4157836706a9 0xae407080e30f46 0x1214243837d0896) (w 0x294134800f0902 0x42c0048007084e 0xa0c1e083c88573 0x1c134843f050a)) (q (w 0x1e8c157869486ab 0x7640e780a68793 0x76415d828083b3 0xc3c24f86730256) (w 0x2cc41f083f10622 0x1c13484690e92 0xf240ecc65310da 0x185c309862500c2))))) (q (q (q (q (w 0xd5406380cb03ce 0x5cc41d80e101c6 0x29400782b910da 0x42c0048007084e) (w 0x9a4185813e8573 0x112c07083c9000e 0xdf403083c50776 0x12042428487074a)) (q (w 0x10ec0048269001e 0x194c30e81e7018e 0x32c30986250c2e 0x10f40648007014a) (w 0x4fe08584270572 0x125c15dc0c70791 0x4fc0b9883b01c2 0x10f406581e70d42))) (q (q (w 0x1c21382b90876 0xae6229813f8216 0x189403081d90ee1 0x32c0f386170c26) (w 0x21b421380a506aa 0xae40b9883b01c6 0x3c0858009000e 0x125c3b84009827e)) (q (w 0x10f406581e70d42 0x4fc15c80090876 0x42c0038427001e 0x179c24087fe8013) (w 0x42e00484f309ee 0x13c42e4846b0ffd 0x5ce004813f89ee 0x184215ccb0b087d)))) (q (q (q (w 0x1b2435d437d8056 0x8ec24984150916 0x87c40b894b0aae 0xe641cf875109e2) (w 0x11e441184f30746 0xdf4429821f88c2 0x5cc40f85a10572 0x3c3ba87c30732)) (q (w 0x9c4133810b0f1e 0x2427a84f70b02 0x168c15c437d884e 0x10f4467895a8573) (w 0x16d42d0821f0532 0xddc4058173103e 0x1d441be80e50896 0x99c23c810b1046))) (q (q (w 0x109c27a84f70b02 0xc5a0b9c0090f1e 0x63440f8461126e 0x109c0b987a7027e) (w 0x208c3c7800f0eea 0x1e3a085c0090216 0x42c0078775055a 0x1684018410b8012)) (q (w 0xd94405813f103e 0x99c14e82b9098a 0x13dc213883b0b02 0x42c15684f509e6) (w 0x3c00487750f1e 0x13dc2138a9e801f 0x26007800909ea 0xea007c3650725)))))))) (q (q (q (q (w 0x4fe256810b8d0e 0x260a01bc23b006d 0x54c424417388f2 0x3a407587d0831b) (w 0x20dc43d83d8843f 0x14f4269429d85de 0x724477893a8573 0xdde0ba81a8862f)) (q (w 0x1c921bec48d0f69 0x36c14e43998476 0xe7e17e8966853b 0x49a1d1c51b0391) (w 0x21240e443c98412 0x81c467872b114a 0x1f41f8c1a70356 0x1a4380441582ae))) (q (q (w 0xf4c28f445380e6 0x36c379828c8917 0x10ce21984d08927 0xfc60ab88a907e1) (w 0xcfa24bc04716bd 0x3a438b433f8a06 0x13160ff85e8897f 0x13de2b083e50ab1)) (q (w 0x17fa2f1c45f0f69 0x117c3da848f0a96 0x12b22f9c5930b36 0xdf2308c50f06d6) (w 0x1504298437d891e 0x1cc417586f1051e 0x13f2298c5510b7e 0x23fc532430d861a)))) (q (q (q (w 0xdc422344fd85aa 0x2fe07580be8c6f 0x85e09382170bfd 0x190e0ac836f0959) (w 0x190a324c0ff0fa1 0x42e0ac836f0216 0x1ee2321c02d10b1 0xdbc543464d85aa)) (q (w 0xf9c24b465d82b2 0x109c225883b054a 0x19862358b12892f 0x5fa1b3c05b06cd) (w 0x6ac0d3817f840e 0x19a60b182a48ccb 0x8ce12683430465 0x44a03bc0770215))) (q (q (w 0x42e12683430826 0x271a089c2cb115d 0x19b6152834383f6 0x1862338cbb30a11) (w 0x19f424d4619863e 0x19f617183508ceb 0x2672340c1711651 0x245c58b468386e2)) (q (w 0x23c08546898d2a 0x100424883ab08e6 0xcf41198413023e 0xbdc32c824d04b2) (w 0x1d6c344810b922e 0x2338bc2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035677211269466238532514847277060),(3,67),(4,6980034645),(5,9445602263833815359650),(6,1148539964663128214),(7,114362497957957),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,1040433780048076967),(19,3837138962656239214599),(23,10000318560),(24,1099005315826229417),(26,108313439240333),(27,4169459613798484156433),(28,9003074081739215569064),(32,68726054076475),(40,122059146903687),(41,508963938873499696),(59,1135039058835308677),(63,140203236073607),(64,1135026966690889852),(72,7121289990348714901666),(73,1157565304919687264),(82,47834259169287),(84,1148524020670759074),(86,1747420847360221188),(92,631425893485965109306351435924),(94,1126034609769251003),(95,138548599619708),(98,12081062043),(104,869298094323564692),(125,1148550411634622662),(131,6235436397760904486981),(133,42706601723085747279684325902619050119),(137,869295894963937341),(139,1004423673317326988),(142,292768064666509353),(144,6789163008832310009941),(151,633902376256387107108951031860),(152,10847144917140509089798),(153,9076838540037729075375),(154,3911115110478942609412),(155,1153054011731607661),(156,27112816739),(159,76171181955672715442585733),(164,119989023840511190087385094),(165,1315075283132653572),(166,1315111018065862660),(170,110621361574200783258787893),(176,810742502202318980),(179,4169432591651031081001),(182,981897982156013608),(185,9408965512751395758175),(190,95668787273862),(191,126455716831366),(194,10625833528402255355937),(196,103364428988509),(198,139103388934313),(215,26643054691),(217,27381252195),(218,14905446628856175214636),(219,1148557009979580604),(220,1806001728584532012),(223,25994340371182922812669956),(225,11073396756),(227,6936669407427777249360),(228,102266259734690),(234,210474592093025682629977063430),(236,4549891048873094496091719882022287885786849288),(243,15089828512195668254741),(245,41875550190283192742894790240898285700),(250,2914896348305489444868),(254,3355828239),(256,1112492474403037332),(266,1252047979570151442),(267,631424986976148929156377723030),(271,10134519928),(273,14610298723676822290476),(275,83018967064646),(277,139104395755684),(278,981897982156111924),(279,28412966877254866767618052),(281,5213205724135817660789334857474168),(284,140203907670182),(286,563017030140862524),(287,563000536124137532),(291,869296994543485073),(303,563000534983155748),(305,9445881521099197178046),(310,1148540514352070752),(316,990895282047819909),(326,846777897163456660),(327,1085469776657326242),(331,633902378359595188227398795426),(332,1148555359436914863),(334,869295895300350114),(347,4094124070),(348,9076883578784056729766),(349,761190806840672277),(350,9335043388883439091857),(351,302091223530431617008029548588),(352,1338799984786681399450123550998534),(353,9298023808193998979227),(354,9371945894126522908814),(355,134153372082354),(365,72844643581776435227148424),(366,3911115110478942609429),(367,101166412382229),(369,106115557081250),(374,1153061705292939448),(377,140202699489376),(381,1148557009375109293),(387,138005085782212),(390,572024227247915055),(394,106115691282594),(395,9408686253839297642658),(401,69825297104934),(411,91817744515134),(412,3911169165218134999084),(415,2535581007852476998544656895000622),(417,38085074315869460290175015),(420,9408924951217289207970),(425,80273342496835),(426,172881056573557674857973629224730096713734),(429,980482667179423296885994389537),(430,887298196832829572),(431,896305396087570564),(432,75566940623001157042061458),(433,124804368744580),(435,101165136257033),(436,178125984538628),(443,6789194548878142144647),(444,1468229558850871302),(446,140202699489400),(448,8486439130392838676616),(451,129755728085129),(453,106115422920873),(456,108314244595860),(458,727947130258135529607120879622),(460,648584324622852145),(461,16980025513),(462,5132053815797784654234914101256263),(463,139100570427556),(464,9445881521099398504670),(465,1139541010336301218),(466,15053020595190753755202),(468,923326993851793540),(470,468412297619251205),(471,932334193106534532),(472,15089828501747421822980),(473,986377388634980484),(474,1153060605781328048),(475,62126769430560),(484,999896435800588430),(485,4169432579004164341805),(487,1764780110109788352566041040289798),(490,112713163833498),(492,477901681466855204862901256324),(501,936844939492425864),(503,9335047910078071439424),(504,1139511872942579848),(505,38387453479846891496267846),(506,77380144857956366622785709),(507,1153054011597381808),(509,1144023719510982798),(510,4169432591649823129647),(514,1071978770998018193),(519,563003284902903825),(522,1139511872942579874),(526,1085481321462112396),(537,628947897750357090496146882737),(545,16912310364),(552,15053110685878018875453),(553,1135000024628928636),(554,77380661375799826956173462),(558,9224322400842373619866),(559,140202498285778),(568,9335043388884110295188),(581,1135039063399112876),(585,828761848916770978),(587,252566065287037951859268665348),(594,7121271974300468134024),(598,15839297700),(600,9408978994412817555618),(601,436884902143926289),(605,810717758291107892),(606,1148522920823586978),(607,810730955048255540),(610,572024227046481959),(611,77380661294670157846200361),(613,14647106643978392584196),(614,101166412365959),(615,463918595878076423),(618,130857387475110),(620,12148088979),(621,631419243840446821342454792354),(631,9445872482560236658850),(635,508966138500735024),(636,882806694182461588),(637,572024230469156911),(638,563009331411722260),(639,9408979020804250976309),(643,25692699230105672135884806),(644,1639371844329504812),(645,1639378441399271468),(649,77380587633869975966884002),(655,1135039063399170220),(664,633902378470253106081398333492),(665,13503521126143398363182),(666,7305698874393304825991),(667,13503584176538181550126),(671,1153061708514320574),(678,563000534513369133),(679,126456656355462),(685,5838979091),(696,14905446628856040955950),(702,26297162157934534205808644),(729,508960088569397265),(737,508960089911697440),(739,4685981960860726591535),(749,1153060608667254972),(751,32038674249289998237212676),(753,9408830384972439847032),(759,1148557009375445188),(761,631424986016756085743777341560),(762,572025878461669447),(765,1153061708313116862),(766,131401304367238),(776,16174915748),(777,1751936540138848260),(778,1769950938648330244),(779,1787965337157812228),(780,140202632241302),(781,1751958533056086060),(782,1823994134176776196),(783,3318039),(784,1842008532686258180),(785,9003074081733309276242),(788,3318025),(789,626473226744648405331644784657),(790,1153027619828400290),(791,1153060609002799300),(792,1153061708514443439),(793,68726725247027),(795,109407715909714),(796,89618654298214),(797,3318037),(798,3350805),(800,572025877991931983),(801,3136216737647807332357),(802,3350807),(803,3186971),(804,85221144821880),(805,3318043),(806,68723839246356),(807,7231686686777123766325),(810,140203907670055),(811,3318049),(812,7121289985950198546568),(814,16577273989),(815,3252517),(816,4686035998007666155573),(818,8486331029157569429638),(820,11207589910),(822,311992928795602618697516417046),(823,1769972931565568044),(824,33853944816841031409844268),(825,1783483730447679532),(826,807167736801559851526183862278),(827,1819512527466643500),(828,1842030525603495980),(829,1824013929413140486),(830,9445602261634255274146),(831,77380661285711338512711744),(832,2150190453584585906418744278794244),(833,127004733988935),(834,7231862348606625349765),(835,138554573168781),(837,140204712665261),(841,563009333223759925),(842,101166412382356),(844,3219781),(845,508965588744806441),(847,3318085),(849,3187015),(852,3285319),(853,3318087),(856,14942340130748496445506),(858,1148557009375518910),(859,1153060609002537147),(860,140204713058485),(862,3318097),(863,1157564208629153856),(866,67623992074276),(873,80273342496875),(876,15053034108739421585474),(877,15053110685878018850874),(886,200665972908036),(888,139100905914530),(889,103915996954786),(890,101166412365847),(891,756685010740740136),(894,80273342496852),(895,864771401797632064),(896,1134987379439861884),(897,1143994578694602878),(898,1080944183911415920),(899,80273342496854),(900,1035908187637710950),(901,80273342496864),(902,4464607518428148080678),(903,9445872477612233072813),(906,9298258023415256023236),(907,810728206269186100),(912,68725584339004),(919,9408924972109419520162),(921,869298644079460514),(923,37480722203628425615786028),(924,37783101318059662709923844),(926,68725181653069),(928,633901773896662832675353378978),(930,77078319285472674836906174),(932,123314344747336099095494722),(934,981897982156251301),(937,6641575533350331662388),(938,123315119501573945978855446),(940,633901773896676370955582980116),(942,56628204609558),(944,140754468692149),(949,1153060606586691772),(986,119860593524856),(988,4026966036),(990,828761848581095571),(991,1108016365720846543),(992,9445881516151260635312),(996,633902378027486212865582768290),(998,9445881489759491457199),(1000,80273342496888),(1002,923334690366128264),(1004,262468981064678267941168398340),(1009,626471413061253009550160543838),(1017,1139516821281816738),(1024,68726725025851),(1036,342311506039324676),(1038,252563344687448504474666156038),(1049,463924093772251215),(1050,101167217877125),(1052,69827377741886),(1053,51682885672982),(1054,139103389196452),(1055,95118830026900),(1056,563009333223923780),(1057,69825297276990),(1058,113260906021007),(1060,139103388934308),(1061,76473782548133020070199364),(1062,8254898198),(1063,51682885287958),(1064,4161183766),(1065,50583374045204),(1066,103366240919692),(1067,10134519892),(1070,101716972797992),(1071,9408979022452780179644),(1072,77077913186856835860447374),(1073,12950091770787864870978),(1074,101712879157288),(1075,1148524018187550862),(1078,51682885673030),(1079,101716973256744),(1081,4464621033075656753200),(1082,1157494381789249600),(1083,1139544862318411972),(1084,572017632124526614),(1086,101712879058984),(1087,9445881522748867313852),(1088,69827176415297),(1090,3173137230899041058820),(1091,869296994543542434),(1092,3557064724),(1094,1153060609002799292),(1095,101709120962600),(1096,262470492037476332793191841836),(1097,98967322140813),(1098,139104663568436),(1099,1098981675520925843),(1100,9445881516151260184751),(1102,1153061705292906672),(1103,9445881522749001416894),(1105,9999908916),(1106,1022420481855627428),(1107,47834460618772),(1108,101166412488840),(1109,69825498669118),(1110,1153060609002946736),(1111,869298094524989503),(1112,10134519894),(1113,8892199939422498898056),(1114,1153060605781278896),(1115,69827377725500),(1116,1085498366040318128),(1117,69823350849574),(1118,4026966052),(1119,2271904730338006202848682145497134),(1120,56628405936150),(1121,69825297129494),(1122,4685936918815998222377),(1123,9445881522749001547998),(1124,123314603042287727034376258),(1126,869299194036617277),(1127,1139514621721690274),(1128,77380661402821424854696098),(1130,572010484829143110),(1131,134155586797677),(1132,1139544861311606980),(1133,815233455163998292),(1134,4161183782),(1135,9002880403865561612461),(1138,32039854985043497856811012),(1139,69827377856604),(1140,69823350874150),(1142,101716705206406),(1143,1148555905367113890),(1144,1085473625552068770),(1145,572010484829167686),(1146,2576168110887181895000463889670188),(1147,563017029805252677),(1148,277331515939624790701357154348),(1149,81919790981188),(1152,495453140528119846),(1153,563009333223923732),(1154,9408924972108614082722),(1155,58337681405932864185581713),(1156,68725651431484),(1157,563000536661000252),(1158,9335178535359059820717),(1159,21104030009139818081447655068085469228),(1160,108307600261140),(1161,121501739794500),(1163,101166412382341),(1164,108308070047826),(1165,563003286044188704),(1166,9408965512754617868478),(1167,1148553160883396798),(1168,47834460635158),(1169,9445881522749001547966),(1170,3557081110),(1171,508942496047636512),(1172,563000534983155732),(1173,77682892686567403640914055),(1174,1144006670839177256),(1175,1148553160883421371),(1176,114358941237381),(1177,101165002981399),(1178,120960977436820),(1180,57181517570055),(1182,292766963879641105),(1183,436899746759057425),(1184,508960090381361169),(1185,4612194978517299503121),(1186,1067415241476603952),(1187,1153054011731583152),(1188,572025879535558743),(1192,936845491261546632),(1193,4685981958661636603942),(1194,990895283725566097),(1195,563003286044188752),(1201,617050326775963686),(1202,69827377872990),(1204,1126004373065261234),(1205,74357461319945091019423815),(1208,1153060609606951100),(1209,15435874387),(1210,140203236311206),(1211,563003285574426644),(1212,1022418282630906004),(1213,1148548762367180966),(1214,9445881521099733065791),(1215,9335119953376042066052),(1216,468430989316923400),(1219,1080943081043664937),(1220,633901773896676362166604251298),(1221,9408924944619749523601),(1222,105561505751093),(1223,69827377872958),(1225,9445881518899099295766),(1227,76473782548137974784761938),(1228,76473561164703735578198178),(1229,490942942623146004),(1231,81919321194564),(1232,53332421550148),(1233,999903580948406407),(1234,981897982156210240),(1235,8523227183),(1236,37480611406061045989908526),(1237,27490542338055),(1238,1144034165945630846),(1240,121501739794452),(1241,468396903785209861),(1242,1153061705292939440),(1243,932341889620869256),(1244,8781690619463803961513),(1245,792728651904958600),(1247,4685981960860727042128),(1248,16912310332),(1251,38085074315869460290191404),(1252,8389484636),(1254,68725651243067),(1255,69827176046639),(1257,140203907670214),(1258,9408979022453853921468),(1260,1148550409084174512),(1263,1139542110049312935),(1264,4685941425714160476201),(1266,1153061709319823535),(1267,68725651152941),(1268,68725651284027),(1269,468430992672219143),(1271,9445881516150924902576),(1272,8523702366),(1273,69825297104955),(1276,1157494381789184064),(1277,9445881516150925017278),(1280,468400752277233669),(1283,140203236540623),(1284,134702322122836),(1285,69826370846779),(1286,66800715437450194964250757),(1287,20771337580031890127038055711911231492),(1289,15053047628335000698926),(1292,14905446628855839596585),(1293,119860593524822),(1294,9408947493957323702462),(1295,50583642480708),(1296,139103053660280),(1299,1153061708313116865),(1300,9445881516150924878000),(1301,5838782483),(1302,132505782591608),(1303,563017029335531597),(1307,122408425186410819356295234),(1308,234199826416320516),(1309,7423673909982550660257605573017646),(1311,36876001003375281740070918),(1312,1098981675520925859),(1313,9261364504478491115668),(1315,1080983771162443888),(1316,562985690770808864),(1317,101167217688712),(1318,468430989316923428),(1320,1085481871150817420),(1321,9445881521099734130863),(1322,792713258406576263),(1325,4132561606656395673604),(1326,277331515423093440838376136765),(1327,56629211316271),(1328,56628204453895),(1329,468430992672694351),(1330,563017030878896181),(1335,572025879736934494),(1336,1153054009718317232),(1338,4169450606599229276177),(1339,12953493682),(1341,572019281996005438),(1343,1148550409084141744),(1345,936845491127328904),(1347,16577495204),(1348,554003234286264358),(1349,846777897163530388),(1350,1099010815397634221),(1352,134156258173092),(1355,563000535318634528),(1356,10134519904),(1357,274854729019115365490154291206),(1359,67076786634805),(1365,3210030734989714432004),(1366,1153060609606951132),(1368,436884902009765905),(1369,508963937866604583),(1373,563017029805154349),(1375,9335178535359059959996),(1377,69823350931504),(1380,7181320242),(1381,1139544862318411940),(1383,9003074081739819655349),(1385,572025878663061569),(1386,140204713058524),(1387,134155922342052),(1388,69823350874134),(1390,6308945987),(1392,292763115857453076),(1393,1085480221950484616),(1396,134156258173124),(1397,9445818463005751771311),(1402,319784162389303300),(1404,119860593524820),(1406,10000318548),(1407,314468809833471633322033012780),(1408,4685936918815998386255),(1409,1148548762367180998),(1410,170161456337575601869779096912309474443270),(1412,15089819494550180372486),(1415,1153054011596349489),(1416,563003285440069692),(1420,563017029805056045),(1421,101165137297553),(1423,10000318584),(1424,47834259144711),(1426,252559716987521837668862312452),(1427,572010484829167638),(1428,262463237744553761983627837444),(1429,2435051291319650533380),(1430,163426221028544491710826299398),(1431,121502545199184),(1433,81919790997589),(1434,572017631654699070),(1435,436899197473169440),(1437,3006791),(1438,9002961468658854166676),(1439,139103388999853),(1441,572017632325853246),(1442,119860593524832),(1443,1153060609002946765),(1446,119688268305299409180672066),(1447,77380661434355422500454590),(1448,130306893258900),(1450,2576175536713549185944262510354485),(1451,68723436593188),(1452,119687567288493311217205314),(1454,1022421581635739802),(1455,30830486412040401280090116),(1456,1652879341253935148),(1457,563003285440184340),(1459,572025878663061566),(1460,101164800729109),(1461,46732801286149),(1463,262474119257666047147430658054),(1464,32040297801484556246286402),(1467,8523595835),(1468,56629010014249),(1469,21103644531929143125007023640412209156),(1470,1062939678187626516),(1472,68723436593172),(1474,15089914069593136472110),(1475,101165137199237),(1476,51682885648403),(1477,9408979019154983493822),(1479,2535563670948496279326200072478766),(1481,1319612968828518444),(1482,68726725238869),(1484,103364026269789),(1485,90713736257586),(1486,18777597050402363529304283675741339692),(1487,69827377856572),(1488,69826371108929),(1489,50583374045252),(1490,68723839246372),(1491,37480611406061045989883948),(1493,1148557007965921468),(1495,4161232934),(1496,572024229798355023),(1501,2150098843603384418182525842767876),(1502,8523726907),(1503,508942496182009897),(1506,563012080190865453),(1507,508967238012370989),(1508,108307734503444),(1511,262474118076930293647676858374),(1514,982955826473932651420346269719),(1515,563017029469773901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596311 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf625784a70cc9 0xc1d5c46911c9 0x104e0ea843f087a 0x118c07e86470cb5) (w 0x30416982cd0296 0xa1421e800301c6 0x109c13481d50506 0x1a763e781810d13)) (q (w 0x52a352c0990165 0x1a9e141828505a6 0x722000c0010755 0xe521d5c24f0486) (w 0x23a447985ed0982 0x21d42408804872b 0xc2459446af8b7e 0x8ec53a46b3860a))) (q (q (w 0x14e45a3837c8d77 0x6d2360c5b50742 0x152c2f141b5860a 0xc842fc85fb0b22) (w 0x17542ec85190de2 0x152e2da859f0eb6 0x564039836f0679 0x1bc41478aea867b)) (q (w 0x29ec408459185d6 0x175428c837c8bc7 0x152e2da859f0a96 0x14641b583070ba9) (w 0x74c5d345d58b3e 0x1bfa363c2b50d87 0x2b5a364c0e901d6 0x1c0ea46cb86ca)))) (q (q (q (w 0x1b2e0a186ca8d9b 0x39413484270d99 0xd82366cb2701c6 0xfba062c0c501fe) (w 0xc541a5436188ea 0x1b3e0a38b7a87df 0x1b4607b821b12c5 0x141a267c0e5099d)) (q (w 0x100c1624507884e 0x2a2201c54907fe 0xffc44f46d58d16 0xc521ffc5b50bee) (w 0xd461a583510e1e 0x3f236bc0ff107d 0x135207ec6970c8e 0xf3c22446478a76))) (q (q (w 0x145628a80a8879f 0x21b236ec9690391 0x38c240800716be 0x1b7e065883b01ca) (w 0x49c375c09b0391 0x1244046808b0752 0x40407f81030f6a 0x12463ad8111022a)) (q (w 0x217c1eb84590f69 0xffc2a387f310fe 0x1a2c054889f1716 0x452345c59f0eb6) (w 0x12bc25480330ba2 0x87c076836f0df3 0xf7c248470f8b3e 0x1122248c0c70dbe))))) (q (q (q (q (w 0x1694345472381ca 0xbc43ad83508d17 0x1ca603a8b8686a3 0x167c1b780d90df1) (w 0x1cae03580f68df3 0x225c41a87d1043e 0x5ec29a474f81b6 0x72410f837f00d6)) (q (w 0x1d3c37c82730fa2 0xbc43ad8a77112e 0x81c26a4535894e 0xdfc0bd84d689ab) (w 0x7d436f474f8392 0x1c8c0ea843b0196 0x2c9c071842704d2 0x4ca0fac0070902))) (q (q (w 0x16e43da81c906f6 0x176428d858d0b6e 0x7d423085d50bb6 0x1d6c2cf84a705ee) (w 0x178424841339022 0x25fc25744918902 0x10fc1b285d58952 0x118438786f90922)) (q (w 0xd040fa859f094e 0x109c15781330676 0x17520fac27b1022 0x267c1c8433b8b3e) (w 0x1be410f833b06ca 0x129c213827b05ee 0x124640881f50266 0x1f411986f9043d)))) (q (q (q (w 0x20440fa84a70922 0x4ce402813305ee 0x14e435a85150ad9 0x1a2c41741f5920a) (w 0x20442df813310ea 0xd4615583508267 0x1c92248c2ab0a69 0x57c25745159636)) (q (w 0x1244408453586de 0x4cc3ca889506a2 0x19d458486ac8267 0x13421a8c427087a) (w 0x17642b285830b0e 0x179c18185a7069a 0x176c5b783e9166a 0xd44230846908c6))) (q (q (w 0x235441d8371008a 0x1d32248c4270902 0x16dc478836b07ee 0x1adc1fbc4ab0952) (w 0x167c253850d12e2 0x124600384910e8e 0x23c22b2c53d1159 0x167c56545d58d6e)) (q (w 0x1b7e09d81410d17 0x15963f988f10ac9 0x124636f849105ca 0xd342c185870865) (w 0x179c18185a70bb2 0x2dbc1ef83e9166a 0xd44230846908c6 0x235441d8371008a)))))) (q (q (q (q (q (w 0x10ce2f084270902 0x1c3e40184e30ee1 0x4cc24880070866 0x13ba219c2f70012) (w 0x1246157807d1152 0x221c0d444338866 0x16541fb47779152 0x14342cf89710d6e)) (q (w 0x138c40782f707ef 0x13ba3c2c74b0ee6 0x1d2c3c28791855e 0x10ce09980090866) (w 0x20aa3c2c6df07ed 0x18e23cec77f09c6 0xcea3d4c72d09c6 0x6400e801506ba))) (q (q (w 0x1b5444f83ff08b2 0x217c43f83d70f52 0x167c253879d0b4a 0x1b7c2b247c38f0a) (w 0x151c5c547c585ca 0x1ea43e3c6d50fe6 0x1f0e3e187c50f3a 0x134a3e2c07d1151)) (q (w 0x12443e1480d8a8e 0x23c444c47c384f6 0x14344b882e50fe6 0x16d43a584e3101e) (w 0x20843c887729043 0x10cc3e188150e96 0x2072219c1330012 0x138c3b247c387d2)))) (q (q (q (w 0x2cfc1f7481d8f26 0xaac52082ab094e 0x243c2859f103a 0x15b21f7c4330266) (w 0x20723c2c8f10a7a 0xb9417887310aca 0x10cc099800907de 0x221c00f81a287df)) (q (w 0x129c1c58157031a 0x159615787c48717 0x203a1f7c49107dd 0x20863a584e307ee) (w 0xbc441084150ee5 0xfbc3a5878d0556 0xfbe21981330012 0x31c1b58935148d))) (q (q (w 0x2dbc0ea833b07be 0x11a423180e30df2 0x23541a8883b08c2 0x200c13480a50902) (w 0x5b2219c27b084e 0xdac1ef81110206 0x75419d8b6f018e 0x1be4230846908c6)) (q (w 0x29441d835101c6 0x1dc424088d504d2 0x1e74213843309c6 0x10ce13d86070c06) (w 0x164c139874f0e09 0x2cfc15582c7112e 0x181c2cf84a70a6a 0x38439586f68e9f))))) (q (q (q (q (w 0x120441d80db112e 0x1d3a410c2ab0ee2 0x14d44108a4109c6 0x129c219881d0556) (w 0x181c2cf86030f3a 0x1dcc271880e8867 0xbc42e980388e9f 0x1d3c253843305ea)) (q (w 0x4cc00480070b3e 0x2b5a099c3ef0c0e 0xd52178c36f02b2 0xd4407080e305be) (w 0x9a459088d51076 0x42a16fc481084e 0xf64017810b81d6 0xd56157860305be))) (q (q (w 0xd52090c0d30241 0x6342cf807d05e2 0x42c38b4355894e 0x1f415786030242) (w 0x167c178878b0902 0x34c381412186aa 0xabc30183d90216 0x6342cf82f100fa)) (q (w 0x1dda090c121094e 0xe2c0904355803e 0x15941f78007055e 0xb7c3c641218266) (w 0x2054157807d094a 0xb7e2b280070ffa 0x4cc16f82f70241 0x205a090c3ef0c06)))) (q (q (q (w 0x4ce3a884e307ee 0x1d4409987910ee9 0x4ce090881b0012 0x1ffc411848113e1) (w 0x4ce09081330c06 0xb7e157807d06a9 0x205c28686070f09 0x1fcc16f877509c6)) (q (w 0x1d4409982f505ca 0x48440d80091016 0x137c1fb88268243 0x1d6c27741338eb6) (w 0x24099877b10ca 0x38411941338242 0x219403e84270892 0x209c00484df0ef6))) (q (q (w 0x4cc30388750d5e 0x1de2099c1210b7e 0x8ce248872d07ee 0x93438280d307b1) (w 0x180c32c810b067a 0x167c15786070eae 0x8cc303877900fa 0x4cc00484e109ba)) (q (w 0x188a085c2f70242 0x22344b884610b2a 0x23a090c59f0a1a 0x24442544133848e) (w 0x11842e886228467 0xbd628c887e85cb 0x138c1aac6df0ead 0xd944d8862e8717))))))) (q (q (q (q (q (q (w 0x1fca1ecc427114e 0x26921f7c56d0a7a 0x25c42b685b70a76 0x12a40f281dd0ed6) (w 0x143425384ab0072 0x13843d587a50b3e 0x762219c18109c6 0xd4431381d980c2)) (q (w 0x2940f386150c2e 0x32c06487a30902 0x10cc3d3879b084e 0x42c3d687810012) (w 0x13be21381208923 0x120431381d90ce9 0xaec30a86170d5a 0x29406580c903ce))) (q (q (w 0x1b2c44441d9884e 0x1b240ec82bb914e 0x13743d2859f05e2 0x1e9c3cd84ef0f56) (w 0x2421987670f02 0x191a277c10b0f5a 0x2464317462386f6 0x16441b08b010e92)) (q (w 0x1e8c1ec849103ce 0x1cd43d3879b084e 0x2421987670f02 0x42c28684ef0f5a) (w 0x1b240ec828287b3 0x1d9c3d3879b04d2 0x1eac26e87a505e2 0x10cc3b3878107b2)))) (q (q (q (w 0x13bc16587ad0012 0xd820ecc10b0b3e 0x14344b887350b22 0x10cc3b385bf0cfe) (w 0x240ec87b10b6a 0xd862a8810b0f5a 0x16940e4801f1019 0x12461b588d887b3)) (q (w 0x9dc2ce8431134a 0x63450383d90863 0x169425382f10dfe 0x13743d2859f00fe) (w 0x1ec42da83610f56 0x1cd4219876703b2 0x76608587ad0012 0x269429e84190ad5))) (q (q (w 0x25c435b85b70392 0x13521b0c50d0e6a 0x14f42b5856d0706 0x12a41b58361119e) (w 0x13843d284a7167e 0xd8628685a10e6a 0x15cc4ef838f05b5 0x233c17482450ada)) (q (w 0x8ac255859512e2 0x14341b0876702ae 0x42c3d680090e6a 0x134a174c1d90b42) (w 0x26940e4801f0a92 0x1cd42c685b70b72 0x1cd442e8414803f 0x244c2ec43618ece))))) (q (q (q (q (w 0x7c2d0803106ca 0x129c0ab883d1092 0x13743b387a505fa 0x76417487ab09c6) (w 0x42c3d68009084e 0x11454d87e28063 0x235441d846108d2 0xd9417f843b1342)) (q (w 0x1e9425384a90072 0x1e6c213818109c2 0x167c3d680090f4e 0x1afc240810b0a1a) (w 0x16fc018855113f2 0x15bc1c189b883b3 0x1bc4175853d048a 0x7c5d184610bba))) (q (q (w 0x634254836506d6 0x14342cf8735094e 0x10ea00fc10b0ece 0x12dc3f18461020e) (w 0x1204004842711aa 0xc42a889f90d7e 0x1d9c286859f0b7e 0x42c0ec801f0f4a)) (q (w 0x8ac3a48918820f 0x1ee4419814303ce 0x1e6c21382690502 0xb2c00f87a50f4e) (w 0x1e0435f81d9020e 0x183200fc10b0062 0x10c437f41078bc2 0x169403f8a0707b2)))) (q (q (q (w 0x63408387b10b6a 0x1d9c3d284a705e2 0x7c3d584e309ba 0x1eb400487350b3e) (w 0x25aa00fc0310216 0x265c46a858d0b4e 0x1afc240842705fa 0x12a42df803113f2)) (q (w 0x129c27187ab0a1a 0x1eb400484e10f4a 0xc600f85a10216 0x42c0188361003d) (w 0xc618f81c8803f 0x1ed2083c24b12a1 0x44408a8103011a 0x14ec3df410b9442))) (q (q (w 0xba6103856c83b3 0xba21b0c5430ad5 0x7742b942e98426 0x21fc52986f0871f) (w 0x1066286859f0b6a 0x28b401c838f0955 0x176c2eb84730b2a 0x12aa1c7c50d0b3e)) (q (w 0x1ed2218c03903ba 0x11d42398a2d06c2 0x1bc401c8595155a 0x14342cf838f05fe) (w 0x11cc2ee43618eb6 0x58c341438f8b6e 0x1f4436b81608867 0xe4403a806b0456)))))) (q (q (q (q (q (w 0x38c0ea80c701ee 0x9a4593872301c2 0x201441784810562 0x1f3c3ca83610c02) (w 0x1ae00f8325084e 0x43203ac31f0979 0x106c05741ef83de 0xe46205849e86c3)) (q (w 0x1d62205c61d0ae1 0x16e41d144bd8a32 0x30407e83688747 0x75421f800301c6) (w 0x11a459b8269059a 0x30619a8427093a 0x104c21e8001087d 0x3f60a282808003))) (q (q (w 0xa02209c30b16f1 0xe8c2ed44ef8d9e 0x176a1d1c6f10bb2 0x147637881c90a3a) (w 0xdf444f84731311 0x1d6c25e89e50f6a 0x281c2d2859f0b6a 0x1d3425444bd894e)) (q (w 0x174423984750956 0xe3419d453b8b3e 0x1ec58f80d91256 0x30409487251636) (w 0x1f3c41d872301c2 0xc9415884a7046e 0x204400f8427097a 0x1ac413877b09be)))) (q (q (q (w 0x18640e440c18f2a 0x177410f851b071b 0x11e414c86f10df2 0x16d43ad853b0182) (w 0x12f42538a070b3e 0x209c3bd84df1022 0xe32060c42700d6 0x146410f837d0532)) (q (w 0x1d6c2ee86f90a36 0x281c29d859f0b6a 0xbfc01c438d894e 0x12f417fc38d0ba6) (w 0xe36213859f094e 0x251425ec5251739 0xb2c16982cd0bba 0x118423483350b3e))) (q (q (w 0x2cdc3e7881b093a 0x9a4000453b803e 0x206c59b853b08fe 0x1dec41382370f9e) (w 0xe3440884270f2a 0x7c03585b50182 0x108404383dc8003 0x30628c836b08ea)) (q (w 0x214c2678495079d 0x1e543e7800104d2 0x20141c68811084e 0xbfc2a54001905e) (w 0x129c5038a210b3e 0xb2c55842ff905e 0x146406085dd0e4a 0x16d4247837d1442))))) (q (q (q (q (w 0x9fc0c8438d8b3e 0x17c0ca43cf82d6 0x18941e783350252 0x137c0b584cf0c26) (w 0x1f3c21382ff1022 0x7c0358827046e 0x406480cb0ef6 0x3a000c8050f2a)) (q (w 0x9e2007c37b0836 0x1b34402427981b2 0x145217fc7950002 0xc2c59385b301c2) (w 0xbfc19280c70562 0x7c03588270002 0x17142284001900a 0xbfe271869a80d7))) (q (q (w 0x1f621e7c5a30a69 0x13844c0435986b2 0x14560038b2a88a3 0x129229ac35716bd) (w 0x1bcc18b44a58552 0x10561568414862f 0xe8a0fac60503e9 0xd5c5b743a38b3e)) (q (w 0x100e2a284028a77 0xa7219fc4f1067d 0x180420c429d8556 0x12f627984bc8833) (w 0x14c2097c2af025d 0x165c2f945318c02 0x15264f888f48a87 0x7aa2a5c359141d)))) (q (q (q (w 0x1c24b41eb80ee 0x168417e8896892f 0x2e157800a8ad7 0x150a298c2fd0a61) (w 0xc7c3a045438642 0x143456789708ae7 0x31608180c48b23 0x1a222e2c6010d81)) (q (w 0x60459380e50f9e 0xf5425445d1803e 0x4421eac59f0a32 0x87c2a280d91442) (w 0xf541be8619125e 0x63406283d905d6 0x167c3ad84a70b4a 0x3041cc43d58b6a))) (q (q (w 0x1f421c6c37d071a 0x163c32e818d0dd6 0x2044267869c8733 0x20142e8882f07aa) (w 0x109c3ca801f0002 0xd9418385dc8ba3 0x2cec299430788c2 0x109c25382328a67)) (q (w 0x176e46288108467 0x1d6c20a877b0466 0x14342d0801f105e 0x10fa119c8050ba2) (w 0x1d8406087b5001e 0x18342138a7b1022 0x12042d9872500f6 0xc942e88233104e)))))))) (q (q (q (q (q (q (q (w 0x201400f882f0616 0x12ac14580b8801f 0x163c28689710b22 0xbec2d0837d052e) (w 0x18042da875b0a26 0x2e62e8800f104e 0x16d44f285730d69 0x151420242338c02)) (q (w 0x9428a428b891e 0x1ed40068316852f 0x17741ed81030a36 0xbf41c681150222) (w 0x16843ad846101b6 0x414164400d8b6a 0x1ed418f827307b7 0x2cfc24888cf0392))) (q (q (w 0x1d6c2538299140e 0xc5a202c5b50b42 0x2d4414a85190a86 0xbf406d815f0bba) (w 0x1d6c230800d043e 0x174442985b50b42 0x201405c801f001e 0x3e5b08536801b)) (q (w 0xa9205cc1030245 0xde446a441584ce 0x1b843da86a307be 0x12d425384e50922) (w 0x39421385db0aa2 0xe3c00f84811076 0x16344cb44e58a1a 0x124425487b503b2)))) (q (q (q (w 0x14341c78427094e 0x20440b581928a27 0xa401184e50a26 0x9ec00682fd1472) (w 0x120441d80e50b42 0x47c02c86488047 0x984104820707f6 0x106c05780b3010a)) (q (w 0x1ec06087b50132 0x18342d987610e4a 0x28e40108023104e 0xc2c41d80e101ca) (w 0x7c192800104f6 0x1dec402882f0902 0xeec40c4023801a 0x209c1c6840480b3))) (q (q (w 0x8c000801f0d72 0xfee5008aaa8413 0xa54202c1430321 0x9ec06383fb082a) (w 0x137c0b582370f9e 0xfee413877b1022 0x2141b0c09906c1 0xbf41fd410b8216)) (q (w 0x7c00680010b42 0x8c00086b90412 0xf241624001900a 0xdbc036835c8047) (w 0x1b627c87bd07e2 0x20bc30a80e5164d 0x204427585c50dc6 0x32400487cf0302))))) (q (q (q (q (w 0x154400680010196 0x2c2437284ec8413 0x109c2a88209099e 0x400487cf0302) (w 0xf540004209801a 0x42c2d98724858b 0xc0c19086f10392 0x403e875b018e)) (q (w 0xe62085c01f001a 0x48c093821701fe 0xe3407986190216 0x7c3ad85b5058a) (w 0x42e41388050002 0x1b942f184b509d1 0x2c9c18580e51612 0x209c085882f0902))) (q (q (w 0x7c3e781810412 0x1e5440280010012 0xcf410f410b801a 0x31c34a84cd0b3e) (w 0x42e085800d0002 0x42c000818110dd 0x1d6c00680c700da 0x23a2000c10b0002)) (q (w 0xc1c21e400d964a 0x1ff2036c427114e 0x1de2085c77109c2 0x2052104c4dd09c2) (w 0x1cb210bc77f09c2 0x118c29d42c58716 0x1124022835108d2 0x10cc2f64307884e)))) (q (q (q (w 0xcf624088d50646 0x764248838f1359 0x2a44253803903ca 0x15221c5c59f0a1a) (w 0x120446a87e307d2 0x17742d3801f084e 0x7642488b44871b 0x26b21ccc4a70b3e)) (q (w 0xf262c685b703b2 0x5ec47683830add 0x72429e82b909a2 0xa24425858d0b72) (w 0x12a41b282b1167e 0xc9421384a71522 0x400482c5003e 0x1b2144c50d0b3e))) (q (q (w 0x17b42d3884b0f86 0xc2c44080e305fa 0x2354022850d0b3e 0x109c00f84810892) (w 0xe0c25b8ba08707 0x109c24088d50707 0x42c00f80070012 0xa2415886b9042e)) (q (w 0x4004801f064a 0x11e431b8b028513 0x109c18b82990a8e 0xc941588b3f058a) (w 0x16d4104874f094e 0x7c14480090f3a 0x167c17243d58002 0xc2c19e870e85cb)))))) (q (q (q (q (q (w 0xa24104874f07aa 0x400f8009084e 0xf56185833c8513 0x167c21887c10715) (w 0xe2c30084a70a1a 0x7942c6884a8717 0x2a4421380390716 0x167c25384a906ca)) (q (w 0x163415c438b8a1a 0x233c23082e9155a 0x12a41b281210876 0x486286859f094e) (w 0xbf442584910791 0xd941c581210c02 0xb1421384a70952 0x14342cf80010012))) (q (q (w 0x2dc02280588243 0x11e422484470936 0x10ec01583650bde 0x85c56a8461087a) (w 0x2421381210216 0x16dc1cc40598002 0x794425838d0b1a 0x2a4425a85510396)) (q (w 0x12a41b2843b08c2 0x109c286859f094e 0xbf41ce412180b2 0x27c422480450a76) (w 0x120446a89a108d2 0x109c21d8461096a 0xe3c1008398842f 0x31c144821705fa)))) (q (q (q (w 0x1642548365114e 0x167c25381210072 0xc1c3c641218a1a 0xd5c00483e9096e) (w 0x12044f888d51742 0x16400481210216 0x85e0008427003e 0xba61b282fd1095)) (q (w 0x23541ab8383042d 0x164090810b0902 0x400f8009084e 0x11e4230835080b3) (w 0xb144f288d10746 0x24104874f0b4a 0xcea085c00100b2 0x44437c80c71792))) (q (q (w 0x146c08582e50ba6 0x31421380a5000e 0x129c2d2859f0b6a 0x2440e82090e9e) (w 0xe3a085c00100b2 0x12ac01c874d03ca 0x167c248810b0952 0x8243a784a7140e)) (q (w 0x1c3c000800900b2 0xe600080590012 0x1c3c085c42707a9 0x1d3c00f80390f3a) (w 0x400480590412 0x2c0c1bf835e8073 0xb142b583170a8e 0x129c1e78b3f0512))))) (q (q (q (q (w 0xe4104874f0f3a 0xe6000800900b2 0x164104810b0e9d 0x400f80390012) (w 0x400480590e1e 0xa3c1fa83d88073 0xe8418f8b03091a 0x16d430086b50a72)) (q (w 0x42e1ea878a80b3 0xa040d9806b153d 0x229c13481e70876 0x1ae25a84270fae) (w 0x266405281f30019 0x324065843b08c2 0x109c03588a7000e 0x63425a8181003e))) (q (q (w 0x12a41b28a910286 0xd5402c859f0a1a 0x1ae01c84a70aa2 0x164035810b0f31) (w 0x15441aa801f084e 0x1d2202cc039094e 0x208c40a883303ce 0x229c21d846115aa)) (q (w 0x1ae0038059084e 0xa0406480cb0815 0x9a444480a514be 0x1c2138823102a) (w 0x21fc16588bc8243 0x8ac0a181210c02 0x14342cf806b06ca 0x1a2a035c01f00b2)))) (q (q (q (w 0x163c20c41219736 0x48613482cb0242 0x1ac404860110fe 0x15441aa850d0b3e) (w 0x1804298887e80d7 0x14342cf806b0f32 0x50c115406b8072 0x10fc1658365050e)) (q (w 0x14342cf842700da 0x79625b844680db 0x17b425c81ff1649 0x230c022830b11d2) (w 0x24213848111aa 0x7c00380390302 0x5bc20582c0842f 0xc2c4748269014a))) (q (q (w 0x32c10b87fd0ffe 0x109c003806d0192 0x1ac02c80390302 0x12e446a406d803e) (w 0x1e2c240830b0646 0x109c035806d0f1a 0x16602c801f0012 0xc2c13480a50581)) (q (w 0x8ac2ca82e880d7 0xe421381570d16 0x14e44bd405980b2 0x1b609e81410ec6) (w 0x6400e801506c5 0x109c0528688842f 0x1e4c26e878c8457 0x1ff426e88028513))))))) (q (q (q (q (q (q (w 0xb962cf82ba858b 0xbac38b82770591 0x1fe03f80c5063e 0x1e642da85a507b2) (w 0x4ec0ac82e50216 0x109c453836515ae 0x129c0c6801f0b3e 0xb3459642e58072)) (q (w 0xda450f42e98362 0xbae36d839708c6 0x1a840d98a9f05d2 0xf5413480a503ce) (w 0x109c2df80c90196 0x7c00380390302 0x1fa172c2e5096a 0x16d42d283d905e2))) (q (q (w 0x109c398810b0f32 0x129c0c6801f0b3e 0xeec2ae407f8072 0x118428083a50876) (w 0x8942ec85d7166a 0x342d782cb0a56 0x2024306830b00d6 0x167c01c8181064a)) (q (w 0x169c05287ff1006 0x7c02c81b3153e 0x9b430c400d884e 0x38400683d9140e) (w 0x32406584970922 0x1d1c15d826903ce 0x129c0c6807f05ca 0x1c2cf8039096a)))) (q (q (q (w 0x1b6c2518a9e801b 0x20640a18397095e 0x10ec035828106ca 0x20cc52f87490ae2) (w 0x187413482e9084e 0x1ae11580c90196 0xbac18584810729 0x199c03581b3153e)) (q (w 0x79c17486150d42 0x29411580c90196 0xb1421382691592 0x16fc003800d0512) (w 0x604000801f0012 0x62cf80590072 0xe2006c0eb097d 0x49a000c0010736))) (q (q (w 0x16bc22b401f8132 0xa0a01cc485085a 0x10cc43c405984d6 0x554464855c80d7) (w 0x1bec003847f08f6 0x1204421833c80ff 0xa94023844c8217 0xc2c085415581ca)) (q (w 0x9a40a28004831b 0x10b42244005800e 0x184c31a80ce844b 0x10bc5c4422b800e) (w 0x9b605b822a84d7 0xaee188816511b9 0x19e2162c095015d 0x156c135875503f6))))) (q (q (q (q (w 0x1b3c21780e31456 0x22243dc81d304d2 0xb9607289aa83a7 0x284a0e9c26903a6) (w 0x167c54842e98cf2 0xbc604b886085d7 0x22ca183c5650e59 0x111a19dc2af00fa)) (q (w 0x19a426b433d8af6 0xd56247863086a3 0x19da1abc31d0a7d 0xd540184383861e) (w 0x26a450040318a7e 0x14cc1bc43558456 0x9ac18784ee8717 0x1b3a1c6c26905ca))) (q (q (w 0xe3414082e513e6 0xe364f8826904d6 0x8aa125c24b0391 0x5ac4a9439584d6) (w 0xe6e03180f68733 0xe7656e826b0761 0x14ea17fc2ff102d 0xec62238449008a)) (q (w 0x132a19dc13d0675 0x2c3c19a43bb81c6 0xf563018a268793 0xd461b8844506a1) (w 0x19aa1ecc41b0d49 0xf2425043f18d56 0x2b544b884610596 0xf2630085b50a1a)))) (q (q (q (w 0x19cc30e83bb14c1 0x11da1fac305036a 0x45408683cd08b6 0x4a449e43fb816a) (w 0x13d4279870c882b 0x10b60b28bba8833 0x1422219c0290bbd 0xf8c19e44458786)) (q (w 0x124050433d94c6 0x3c4091811f0802 0x2f62c280bc8093 0x134c268805702f9) (w 0x16342c9896881e3 0x160c2c7871488af 0x1e1c000878888c7 0x12de00086fc8947))) (q (q (w 0x12fe50d800115f1 0x132e24185290bd9 0x2d2266c5051659 0x8e2267c42504ae) (w 0x3f2272c9d300ae 0x243d040fd85b2 0x19e4377850a89d3 0x16b42d5833e89d7)) (q (w 0x13be16a832e89db 0xbaa27ac0010fb9 0x218c24442eb8a1a 0x13e600486fc8913) (w 0x5c009801b0e86 0x4c00d86fc8a27 0x13bc38b4519802e 0x1f140d282ad0436)))))) (q (q (q (q (q (w 0x6c4c787a900fa 0x4f409d80170026 0x1fc3a345318a26 0x2940718b09099a) (w 0x111c16a82690506 0xdc410d87170896 0x1f1426b81a5055a 0x18e42d2818100fa)) (q (w 0x14c418587030f52 0x144c3a18519084e 0x1cec0a0813d0276 0x4c00d86ff0ea2) (w 0x1d0a03fc74b002e 0x1fc3af84cd896e 0x5c009801b0a42 0xc2c085874680ff))) (q (q (w 0x1c0a28cc74b0e86 0x1d2c03f851912f6 0x6c37f8141027a 0x153203fc0170026) (w 0x32401483f51732 0x9a452f88bd065e 0xc0404782d50f72 0xab410d825d0e2e)) (q (w 0x184403e87c5034a 0x137427087050e5a 0x4ec0de873f0012 0x1d4439d81c5027a) (w 0x1bfc25b875f00fe 0x23e00b80130036 0x138439680f50f89 0x1fc04786fd0012)))) (q (q (q (w 0x1d6c00b80130036 0x23e2da81b680ff 0x6fa07ac475157d 0x4f613480c90196) (w 0x1c1a0a0c0c90291 0x5c009801b00fe 0x324215843c80ff 0x5c00d87068293)) (q (w 0x138418341b78026 0x1cfc3ad807f0012 0xcec39641b7836e 0xc0626f8398837f) (w 0x1332183c4b70e0d 0xcee00b801b0026 0xb7c37b84e30a25 0x6f403f81b70e96))) (q (q (w 0x6c00987d1038a 0x140c2e441b7802e 0x137426b8708837b 0x7160db835f06c6) (w 0x1c5c2d185510e29 0xe66042810c85bf 0x286c3e884e309f1 0x6dc1d483af0766)) (q (w 0x11dc0cd81ea87eb 0x3840ea80c70d2a 0x9a459082a51456 0x1f4400481c502c6) (w 0xd741a9855108c6 0x109c1fa86f706be 0xecc25f8a1b0dfa 0xb7c0db83af0752))))) (q (q (q (q (w 0x286c25b836306ba 0x6dc1d483af0766 0x7ae2bb844a838b 0x135a16fc4210725) (w 0xcca1d7c4a7150e 0x37438343b3836a 0x18c38340dd81aa 0x1cc38343f580de)) (q (w 0x540e2446380d2 0x19e03382c4896f 0x4162c46b1061 0x137c11b8190899b) (w 0x143c25444f982d6 0x146611b84ee8a27 0x14c60ed81d10669 0x105a299c2d10859))) (q (q (w 0x105e250849d07c6 0xb0e08782c30229 0x182229bc66d0545 0xd1c1a5827311e2) (w 0x14ee15582ef058e 0x14f6235873d0941 0x150e2f684950665 0x10b2289c36b0a25)) (q (w 0x1f3433e454584de 0xfa4188838a8a93 0x111c4b2883901ca 0x109c2a884bb1076) (w 0x17da1c5c0010f2e 0x5f4116831b0b76 0x13945038a290a72 0x1e643a985a5120a)))) (q (q (q (w 0x13843c684a70716 0x15443ca87310012 0x107c538422d8302 0x6440a186108717) (w 0x1e221c5c38b0436 0x1fcc2ea422d845a 0x40408644bb8492 0x15ae2878ae88acb)) (q (w 0x111c41d802b15e9 0xe8630283a08ae7 0x12ea2c6c9eb14c1 0xb7421e44bb8c0e) (w 0x22c1ee45918876 0xddc171436d86da 0xdde03482af04b6 0x16be3c380090f11))) (q (q (w 0x1646213847b0b21 0x27ea2dbc0950161 0xc2c25945b98c0a 0xcf61f0833c8b8b) (w 0xa52033c42100cd 0x168c0ae84ab03da 0x17562d18a8c8ba3 0x1d5a2ebc1c50e09)) (q (w 0x37c2eb45d9836e 0x43b745db81ae 0x43fb45dd8eda 0x113c45f45e38fce) (w 0x17a40fc855507da 0x16fc4e0832f0bd6 0x22dc2d48a65078e 0xefc44841f985aa))))))))) (q (q (q (q (q (q (q (q (w 0xcd419885cf03ee 0x4c2198ca9713d2 0xe6a1f8c37907e2 0x9d40e2439b81d6) (w 0xa342d1815f0522 0x6dc03687568aab 0xa8c09882a480db 0xcbc0e885ca8263)) (q (w 0x80c4b241d185ae 0x40409245cb9072 0x6de0db86388bdf 0xd5a2f9c2090e9d) (w 0x167c24843578c0a 0x147623a851c8923 0x13aa1fbc60707ed 0x11c1f844eb89e2))) (q (q (w 0xba627982e887e3 0x3d222ac5d908a9 0x1c09e40f58b6a 0xcc64e48330827b) (w 0x189e3be84e31051 0x2062317c4dd1025 0x193c34946378786 0x10e616a83650872)) (q (w 0x18e63438b510585 0x20a201ac0350585 0x272416e462f8c5e 0x2ba216ec43b087a) (w 0xdac2b546478a02 0x2e5452e8a1e8ad7 0x109c1cb84670e42 0x7960f28964872f)))) (q (q (q (w 0xe2324cbd705b9 0x2dc42c0403981f2 0x2d5414140f99592 0x109c320826903ce) (w 0x2e7c0eb88bc8c9f 0x113c2e6465d85b2 0x145c1ee444f8b56 0xdbc257408d811a)) (q (w 0x145e043806687bb 0x1f7a24bc4b9092d 0x19ae3f785ab8002 0x6f22fac3e70be9) (w 0xf8c4b241bd8782 0x80c26443e587ca 0x15ac040466d83f6 0x2e22b5c5850b76))) (q (q (w 0x243fc467f891a 0xdbc01d46838fd2 0x1d7c0e4808902a2 0x48c07f84530202) (w 0xf440ac803a82a3 0x27c040808b0586 0x2e409381510376 0x114c07b82ad055e)) (q (w 0xb6a01dc12301fe 0xeba045c75f02a6 0x27e317815306d6 0x640e486830116) (w 0x14404e809b009e 0x1d7c416803b0e02 0x114c08080b9024e 0x69201dc12301fe))))) (q (q (q (q (w 0x1d7c04f828f0386 0x14406384530d06 0x2e404e8019009e 0x1d7c093809b0392) (w 0x3fc06c87010202 0xec06d87970246 0xd44225403b905a 0x2040ad8a0c809f)) (q (w 0x1c0408081030392 0x1bcc42a810d022a 0x46c01d40518ebe 0xf44256408b8232) (w 0x2cb204dc10f07ae 0x214446e81cd0086 0xec0648303065e 0x26c04084590fd2))) (q (q (w 0xb2c3dc88bd0286 0x604045810d021e 0x1443cb82b104d2 0x26404b87d301ee) (w 0x14603d8325012a 0x24ca045c085099d 0xb2c3dc883b018e 0xabc25287970016)) (q (w 0x201c41884810ebe 0x20b4004862700fa 0x2c0c687ae8017 0x20b400488070c5e) (w 0x12e4436400b9062 0xc2c0c683231026 0x201c41884810012 0x96c157862c812b)))) (q (q (q (w 0x1d7c40984e10efa 0xd3a04dc82d0012 0x1e5a04fc25b055e 0xb2c478838d05c2) (w 0x1d7c3e9834b069e 0x5460808188821f 0xd3435688f10cea 0x74c16580c703ce)) (q (w 0x43c1558797071a 0x20ec022809f0efa 0x42c181830f11e6 0x109c3af87d3103e) (w 0x26c25a88070902 0x20c400580950f5e 0x40c30880808017 0x118408a81111126))) (q (q (w 0x14d435683df0cea 0x31c0658b090596 0x207c3cb81d3071a 0xc3c30484270fa6) (w 0x2427088130216 0x23cc022826b0016 0x20c4240877d1076 0x14ea04ac82d100e)) (q (w 0xc0c3af80950b46 0x2427088130216 0x201c41688310efa 0x196204ac00b0c16) (w 0x34c229870106ee 0x20ec07089170d2a 0x182404a825b055e 0x20c4240800b0c16)))))) (q (q (q (q (q (w 0x28aa005c8070ebe 0x69c0ea809582c6 0x222403e8143014a 0x26e13484270fa6) (w 0x31c04d80db0f2d 0x184c5ac826a8137 0x10f432d865f08d2 0x9a4052802d0d4e)) (q (w 0x1ebc3cb8889114e 0x31c04d82af055a 0x201c21387d3103e 0xf34057409b8302) (w 0x21c03c80510586 0x123c09480810e4e 0x73433f803b066a 0xb040a583030396))) (q (q (w 0x1e5c13487af0302 0x9fc3e986130cb6 0x58c4ba403b8f2e 0x6d452f88dd1026) (w 0xec45e82d30ae2 0x38428380cb0c3a 0x111c41d826b06e2 0x26c00587d3103e)) (q (w 0x1ebc4038427014a 0xab43cb8269055e 0x2a7c52f813880a3 0x185c30e86db0ce6) (w 0x32c58482cd05a6 0x207c44488bd0192 0xea040c2690fa6 0x18843a4843d01e6)))) (q (q (q (w 0x20404d87d3103e 0x294028847f08f6 0xabc3d782ad0f2e 0x109c403800b0bc2) (w 0x32c01688a68077 0x248425c83f0821f 0x240718a2b0ab6 0x204087803b0273)) (q (w 0x294028847f08f6 0xabc15687af0f2e 0x2c2f08807084e 0x26c37a403b8302) (w 0x26c34a40518076 0x274c03b40818076 0x3ac03981590cca 0x24841b88081017e))) (q (q (w 0xec04d800b00a2 0x181418e87c88077 0xa64078405184b6 0xdc422384790ad6) (w 0x14e425389d3140e 0x189c27088130b4a 0x24005803b0efa 0x157a005c427105a)) (q (w 0x12044a9403b830a 0x26e1b582de8103 0x2fe2dd848d0bf1 0x290a087c60513dd) (w 0x162459e415b8b0a 0x1fa400587f8830b 0x2bfc32282148313 0x15fc214842b074a))))) (q (q (q (q (w 0x70e24085ca831b 0x5ce24d81730abd 0x2e8a0e9c2570495 0x14245ca41d588d6) (w 0x2432125c6ef074a 0x16d430742578b3e 0x8b6302822c851f 0x172216dc3310941)) (q (w 0xb7e236849b077e 0x190451783970761 0x109c24084e10b52 0x1e2425185af0016) (w 0x1e2c3c7822d0f32 0x15443ca87870eca 0xdc45558920845b 0x1e343cc802b13a6))) (q (q (w 0x11ac569843d0876 0x16bc005842709c2 0x1e1c3c187890946 0x186a170c7650f2a) (w 0xb843c043318612 0x16ba116c78b045a 0x8b63ca822d103a 0x20e4072829b147d)) (q (w 0x23cc0f284490c82 0x16a400484270902 0x128c3cb878b0f0e 0x181404f429b8f12) (w 0x4be302812e813f 0xb86204847f0935 0x126a1bbc46b0f0d 0x1e1c436846b07c2)))) (q (q (q (w 0x1e2c23f84a30f2e 0x1e5c1bb878a871b 0x1e0c11743778946 0x109449f8712875f) (w 0xdc42be43bf880e 0xd9401583bf0726 0x1e1c213843d0876 0x1f41bb878b0f06)) (q (w 0x4bc3c043bf845a 0xa6c3cc822d077e 0x2aac4c9412f8aa2 0xebc23c8591037a) (w 0x10ec144802b0b4a 0x1e1c0048427087a 0xa6c3cc87830f1e 0x183c3c98377071a))) (q (q (w 0x128c3cb812f064a 0x1e1a0dec78b0f2a 0x223c1bb80f71666 0x8b403e81bd0302) (w 0x10f40638076837b 0x128c1168787084e 0x6f4006812f06ee 0x4dc473400d8f12)) (q (w 0x404483412f8a42 0xaac1a44137821a 0x129c07841bd801a 0x1fba078c5a50a72) (w 0xf0447b422d8d6a 0xc543998a8a8513 0x129c2ea429b8632 0x156c18482228633))))))) (q (q (q (q (q (q (w 0x198c32f863b019e 0xe52111c0290296 0x13ec47c415582aa 0x20e42f483ed1122) (w 0x94c18a85ee86ef 0x9c42a2438d848e 0x120432083b084e3 0x44bb800a875f)) (q (w 0x1c8c0a089768763 0x2f5c28443bf884e 0x3f41df86e90b92 0x9a400385a90902) (w 0xb7c57f43c188d6 0xf5e2d4865d1072 0x14bc0b789a70409 0x1f92102c31103fa))) (q (q (w 0x14045be43f18002 0x11ac44489030286 0xb444e644299052 0x114e1e18a5a888f) (w 0x32c21d854d0b9e 0x11ac11e89290aee 0x20a43f2845984d2 0x19cc0a088888947)) (q (w 0xa940fd8169030e 0x291a252c26910a2 0x38418e867f140e 0x17cc252882b094e) (w 0x6043fa80090782 0xb6416887cb102e 0x209c3f288290946 0x248424b80088783)))) (q (q (q (w 0x32c07087f5054a 0x1f421480f70192 0x9a41e08779055e 0xf440c43c18fca) (w 0x175c21583c3005a 0x22245b189030882 0x11ac06380d301b2 0x11040168a5a8853)) (q (w 0x1fd2252c8891206 0x32421b8819014a 0x109c3fa44378196 0xee425284370876) (w 0x1f9423584290782 0xf0641484a305b2 0x214415281fb0d01 0xfc43fa443784d2))) (q (q (w 0x8ba1e0c8030782 0x10ec4bb802b0f96 0xfc4414846b084e 0x1fd43e58aaa845f) (w 0x129c13383508947 0xa7410085f314ee 0x1764251892105de 0x31c00682ab0012)) (q (w 0x109c21d89770056 0x8bc1f8882908d6 0x209c1e088030fea 0x23bc16442018fca) (w 0x4ca117c1c9063a 0x123c304834d03c2 0x17642eb809d024e 0x100408f409d874e))))) (q (q (q (q (w 0x1d0400641338246 0xe9e27a87ec83c3 0x7ba1e0c46d121d 0x7b641f84ab03da) (w 0x2be20f7c4391215 0x236a200c47308ea 0x384098446d81be 0x128e39e88908263)) (q (w 0x24a2112c47b0449 0x7be23582d503de 0xa1409ec0430279 0x9a41858ad911d2) (w 0xa8c09e82a08973 0xc24007413d84d2 0x9c415344cf8616 0x472138c0070546))) (q (q (w 0xb6429942a785aa 0x13ee14084f5800e 0x141e06480cb09e9 0xa9a145c37b0515) (w 0xb9435942a78616 0x14261348007023a 0x492297c4a70921 0xe62299c0970642)) (q (w 0x3fc29983170de6 0x21418b40d781ae 0x12da1ccc533021a 0x12de00e8a470032) (w 0x14ee3cf80010f41 0x12da19fc529067d 0xa9223ac47308ea 0x12f227dc26909f6)))) (q (q (q (w 0xef62ac8561077a 0x32198c3050661 0x16341ac42ef85de 0x1dbc41d876c8a8b) (w 0x1cf41f0854a8ad7 0xec4436849b0056 0x3943b6846b03aa 0x15ac13587750ed2)) (q (w 0xf863b785dd0efa 0xa922a5c4270c91 0xac2a58579092e 0x7541d881391242) (w 0x11ec3b6846b0012 0x17743be83e108fe 0x22404e41398ede 0xb8c0e4811506ae))) (q (q (w 0xee40f9847702da 0xeec2a68b590ce6 0xac55585790b5a 0x7541d8854b018e) (w 0x186407f876d08d6 0x4e4070867f0246 0xf8423c847f08f6 0x1df439687750ed2)) (q (w 0x1dfc3b7831d0bba 0x27647889d88113 0x1dc200fc48f003d 0xe5c16e40898112) (w 0x17d423585a917ae 0x177447984270efa 0x2243b885510ede 0x5b657f88388273)))))) (q (q (q (q (q (w 0xf861f284830935 0x125e3b680090edd 0x15ae16a86c514c9 0x24a206dc0db0019) (w 0x140c2e7457d85aa 0x9d613a800c8b13 0x164629589cf0abd 0x2352155c2ab0019)) (q (w 0x16be5a188430982 0xcd453281cd0d89 0x322e5c2d30a62 0x53c00642f985f2) (w 0xb1e163800c829f 0x32149c2930019 0xa5400642918522 0xa36146800c852b))) (q (q (w 0x322f9c8550019 0x37c00645a38b46 0x35606a800c81bf 0x322d0c5a10019) (w 0xab400642a98552 0x9ce139800c855b 0x32173c2e70019 0x574006415782ae)) (q (w 0x57e0af800c82bb 0x582158c27b0561 0xbf4006416184f6 0x17e6379800c85fb) (w 0x32313c8cf0019 0x25e4006462f914a 0x1916504800c8c77 0x3217dc2fb0019)))) (q (q (q (w 0x1ae400643498692 0x136626c800c8c93 0x3232cc98b0019 0xc5c00646638ec2) (w 0x124e249800c862f 0x10c21cfc39f0019 0x2cfc006443184f6 0x8ce119800c8ccb)) (q (w 0x321e7c3cf0019 0x292c00640d181a2 0xb0e13d82c28ceb 0x3201ac27b0069) (w 0x175400645d18ba2 0x176e2ed800c8bab 0x18e22aac5550019 0x56c006463984f6))) (q (q (w 0x6160c2800c82b7 0x32062c27b0189 0xa6c00640dd81ba 0xa6e236800c84f7) (w 0x3214ec29d0019 0x35c00643198632 0xe661cc800c81af 0x1fba006c8df0019)) (q (w 0x129c1ee446d81e2 0x20e41f6848887bb 0xa921f6c5a90bd2 0x141c0c94489807e) (w 0x10d42e641939112 0x10b40d985ad0082 0x32407e81690c42 0x23745bc87b90196))))) (q (q (q (q (w 0x1b441a7404184d2 0x32c3218286886b 0x17a606c8684850f 0x16942ff828f0bf5) (w 0x134c4a38216851f 0x16f4139859c842f 0x17e44aa83168b3b 0x9cc17382948b7b)) (q (w 0xe6429985f885cf 0x14145c9814c8733 0x14ce10087aa829b 0x1ae427806b0899) (w 0x2a1edc27307b5 0x164c149400b8002 0xa2425245fb8b06 0xa262d4846b0882))) (q (q (w 0x1296481899b0949 0x10ac152858d1109 0x30c2eb458d8afe 0x30e1c980f700aa) (w 0xea606c80d30751 0x2b2310c46b0fd9 0x4f445e80ad8662 0x99c3ae46438196)) (q (w 0x15ec2c646818ede 0x138423687f48b1b 0x2372236c76f09c6 0x177a101c1ff0406) (w 0x177e2e6854d0b5a 0x10a434a80771161 0x1fe414e87db0fda 0xc743a184b1013e)))) (q (q (q (w 0x25a412340778ff6 0x10c438d85f10b16 0xb8c28084110696 0x14842a385590abe) (w 0x1fbc2d284a709a6 0x384492816302d6 0x138c18e874301ee 0xa7610d876f0fee)) (q (w 0x129c26b8501070d 0x1fbc0a18a750b4a 0x11440cb871b02c6 0xa7402d807b032a) (w 0x1dbc27185510852 0x1fec10d87f70fda 0x1a44189429d80ee 0x7cc2d681b98372))) (q (q (w 0xb2c171823d0082 0x1fc43f6829d068e 0xc7419287b70e86 0x1dbc13480fd0ff6) (w 0x80c2af404180ee 0x1f6a101c4e30442 0x38421a40418082 0x1ee40b580c7124a)) (q (w 0xb2c236829d8fde 0xd3c1a58249120a 0x1dbc18e87430c0a 0x1f1c14e434f8fee) (w 0x1fe4301834b0596 0xd3c3fa84e30082 0x1dbc3fd831d0e86 0x136a020c7f700ee)))))))) (q (q (q (q (q (q (w 0x129c02a829104e6 0x3dc3f785550b46 0x64402d816302d6 0x86c0a181dd032e) (w 0x138c18e834701a2 0x1dbc3a183490fea 0x10406d82ef0fee 0x1c1a020c0770ff6)) (q (w 0x9d402ac8b10e56 0x36c146829102be 0x22c203bc2cb0b46 0x86c0d5429d82be) (w 0xd260ab84d908c6 0x6861d586690341 0x1c6c19a81290fd9 0x1dc3a180e10342))) (q (q (w 0x9cc13384d908c6 0x55c2d180db0526 0x118c06d80f70692 0x4445841a189b2) (w 0xd2632a87ee8023 0x1c1c34083dd0fdd 0x4406e829301c2 0xa4c13a85a30342)) (q (w 0xa742d1801101ba 0xa7606d839a8023 0x372008c0111635 0x1fb2008c011053a) (w 0x1dc008871b082a 0x152008c1a10ede 0xbbc13a80d102be 0x1e842d180db058e)))) (q (q (q (w 0x251c50d40118022 0x16e44828539091a 0xd5c18e86050e86 0x12341c58a1a80ab) (w 0x2dc4428045098e 0x1edc16587b91366 0x5ac49283570c0a 0x6f402a87ef09c2)) (q (w 0x27c3b787f70e86 0x19fc50d4077863a 0x86c0c881430c22 0x2494070807713b2) (w 0x1543f7816b09c2 0x27c3b787f706ae 0x1563a181bd063a 0x1e8203bc2ab0021))) (q (q (w 0x27e3fa805580aa 0xff206ec48d1435 0x144c5a241a18442 0x12b20dec5950b76) (w 0x287214ec51102ba 0x103c5ac42c78b1e 0x17da1a7c617093e 0x148c43c40a98152)) (q (w 0xe6e0a184f8870f 0xe1a1d5c48110f1 0x57418b43878902 0x10a60ae829487fb) (w 0x107632c80830839 0x1562160c55b0581 0xb4c118828103ae 0x16616680588463))))) (q (q (q (q (w 0x179a218c1cd1179 0x1dc423588e70aa6 0x17743be85a9092e 0x1db409c80890ef2) (w 0x7542b98b628273 0x2c213877103de 0x4e43b3876d0ede 0x92e1f1824a8273)) (q (w 0x148c2c88ab31511 0x1ec2128380886b 0x4a40e0871103a6 0xb7414e853d062e) (w 0x109c39684b50412 0xd9424b81ef08d6 0x1db4005877103aa 0xd4449042098ede))) (q (q (w 0x12a42808aab0c66 0x8243b984a70b4a 0x7bc1b2802b0b46 0x2243b381d50762) (w 0x24b423f847b08d6 0x4e43b487710902 0x1dec3b6876f0016 0x237402188508113)) (q (w 0x9a42a686428087 0x153209cc2d50afa 0x2b4c00542098af2 0xb760f7800a853b) (w 0x2a1a8c8fb0529 0xabc04443818a96 0xc4426288dc855f 0x14b424383f288c7)))) (q (q (q (w 0x11c26143e587ca 0x19cc2ba8a890282 0xb544f485cd1252 0x24a4219825e808f) (w 0x7e212fc2d513d2 0x19741c141f98616 0xc2412f43838622 0x97e134854d11ba)) (q (w 0xfce3f580010ff5 0x10ce3f581ef0f61 0x4ce0998845023d 0x11b638c80010e35) (w 0x27520abc1570111 0x121e2cf850105ee 0x59c0b582b7174d 0xffc2bd85a50cd6))) (q (q (w 0x217c2308475087a 0x222418e81450b3e 0x180c2df87f10f72 0x138c3ed82f70aa2) (w 0x14520b3c325013e 0x114453a816b0912 0xd342d2821b0cd6 0x1d0c36a848707fe)) (q (w 0x138c17b87ed0c06 0x3240658325013e 0x11d43ed816704d2 0x2eac192809f0aa2) (w 0x123c50d416785ee 0x1e8221ec91d0bfe 0x6ac044407780ee 0x37c0af80d08357)))))) (q (q (q (q (q (w 0x9d42d1829081bf 0x1664148415f81aa 0x9d414942918b0e 0xf840c640d581aa) (w 0x11e4597418d800e 0x7560ea800a8527 0x41c32c8a83062d 0x121e075872a87c3)) (q (w 0x2441a585690951 0x57413d85d706ba 0xaac14884870b46 0xaac0af80d10276) (w 0x138c00440d181be 0x34617780d081bf 0x2209dc4e10011 0x1a4044415f89ba))) (q (q (w 0x34606d80d080d3 0x28ea0d3c1a70111 0x60c2c085a909da 0x19e451581af0df6) (w 0x51c13480050ce6 0xc6c02880f08307 0x281c0de40518e8e 0x1442fb85950b0a)) (q (w 0x14630285390b4a 0x52078c2b51415 0x26dc05a845b079a 0xd041a28115021a) (w 0x140c4df41158106 0x6f6014826c835f 0x9ee428826d8086 0xa46233846f07d9)))) (q (q (q (w 0x1d0a155c59f10ed 0xd741b286fd03aa 0xc1c38042b58e16 0xc6e00587e0860f) (w 0x3219dc33b07ed 0x1bc2f4400d8b46 0xd7648d800a8683 0x3a1e6cbd70015)) (q (w 0x13c4338400f89e6 0x68626f81a087db 0x133a1cbc3970015 0x6c06b43f789e6) (w 0xcfe295833e81af 0xc320a6c4f10299 0x4c20e430d8b52 0xdce1b983e4883b))) (q (q (w 0x2212002c1470009 0x93404443e5800e 0x93e1278088849b 0x222128c2510111) (w 0x904044414f829e 0x96612c80888483 0x22212dc25b0111 0x97404442a98552)) (q (w 0x6660cc808884bb 0x222122c2450111 0x67404442438486 0x1e603c8088833b) (w 0x22203ec07d0111 0x194044407380e6 0x5d60ba808880cb 0x2220bbc1770111))))) (q (q (q (q (w 0x54c044417982f2 0x5660ac808882a7 0x2220cfc19f0111 0xab4044419b8336) (w 0x68e0d18088855b 0x2220d4c1a90111 0x6040be4089834a 0x5860c0816082fb)) (q (w 0xac20d2c18104c1 0x27c40b641818302 0x986278837682db 0x12ba158c5010c65) (w 0x215a1bbc5a302ae 0xd1c37f445b82b2 0x11645d2854f0596 0x1c2c0a18307038a))) (q (q (w 0xddc03e81ab0352 0x1bf425a8363056a 0x1bfc157825b08cf 0x1c1c00484e103de) (w 0x12262eb86fd060e 0x4ee0ab813b0e0d 0x4ea24bc0090e0d 0x3ec38486fd0912)) (q (w 0x4ee2eb836306be 0xad424b84e106ed 0xd8c1af80fb0e12 0x158c05444898bae) (w 0x1bfc2c285110ace 0x12bc2568a870726 0xc1c270807d03de 0xd7c07d8709056a)))) (q (q (q (w 0x122409d85d706c6 0x1522054c6fd092e 0x3ee302825b055e 0x1fa05dc0bb0455) (w 0x83c0be413b837e 0xd8c15a8376837f 0x274c473870286ef 0x138425487090a02)) (q (w 0x1c1c385800908d6 0x1fc1af83770b46 0xad42eb830701a2 0x2a203fc6fd06c6) (w 0x1c1a054c703036e 0x32427d86730776 0xa240a182bb0196 0xb641688501095a))) (q (q (w 0x138405488b711ce 0xad40e286d306a6 0xc1c37e846b00fe 0x2a638586fd092e) (w 0x54c0bb82e30121 0x4ec03e81ab0352 0x1c242eb825b055e 0x1bfc157825b08ce)) (q (w 0x1fc37e830703de 0x1f4438585d70152 0x1b41af84d080ff 0x1c0c1b185d70a72) (w 0x113c16d406d8b4a 0x54c4a107c6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,262469584605138265085242023954),(3,67),(4,6980034645),(5,8322211925),(6,869295895099056180),(7,38085258954455229361668140),(8,12348735540),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,1148531717184864401),(17,9371945894126724235406),(19,3837138962656239214599),(23,10000318560),(24,9445881516149313994914),(26,623988277988792413891719200821),(27,4169459613798484156433),(28,85233956170207278378991634),(29,713087618841535266178189303841),(32,106115221143638),(33,4161183751),(35,1393946316763989729062277889450565578938236972),(36,855779597047955593),(39,609136323132846051200785072150),(40,1148550411634352224),(41,508963938873499696),(42,140203906482240),(44,35738087759892),(50,79723788034088),(51,112709673779335),(52,9195020328),(53,1040401339219894294),(54,9408879889379136405630),(57,9195003944),(58,140200551743650),(59,5771886644),(60,9731907624),(62,1122344),(63,9798992004),(64,38387564205356127261220902),(68,792724804889280552),(69,132502762168456),(70,8892321549808993599661),(71,140204713058492),(72,7121289990348714901666),(73,1157565304919687264),(74,11207893011),(77,112713230590088),(78,9408924951217557684386),(79,140195249438784),(82,47834259169287),(84,309514329777766464941046857760),(86,32038932580268223836233732),(92,122060489080982),(93,378347999841009668),(94,134702926627003),(95,1153061708849963198),(96,16980222097),(97,594274090231554917116329132164),(98,9224480056518695411765),(104,1581108),(106,1098979475155214388),(107,1148539960636350516),(109,1220660),(110,1148540514352070742),(111,544997683157966889),(120,69826370838587),(122,1148557009576632508),(124,302088200514816231442559287346),(125,1148550409083961384),(126,562979093835259945),(131,1085481871150817416),(133,1040401339421220926),(135,9408924972109620846768),(137,869295894963937341),(138,77680605186699681017692293),(139,1004423673317326988),(142,292768064666509353),(144,9408979020801432109109),(151,77380144722798345056018524),(152,10847365614963398082566),(153,855775748757307536),(154,3911115110478942609412),(155,477902286077393004113463222412),(156,309517049750153122262028820520),(158,387356301359226901),(159,76171181955672715442585733),(160,14647097636781151133702),(164,50583239565331),(165,1315075283132653572),(166,309519165997400627436425879556),(167,95118829191208),(168,103366643581021),(169,11611185192),(170,3468379745207820918788),(171,11073388584),(172,11074052136),(173,1130504672546816052),(174,11611185204),(175,544997684231725141),(176,774709854475821097),(179,77078355922195161228419113),(182,314474552378742799696000466988),(185,42374213577169033840686215347518963760),(186,96218475716648),(187,127005338427432),(188,127004801294376),(190,95668719894569),(191,126455716831366),(192,105565531840553),(193,766332336755281970815627253015388247331554985248381280293),(194,950360687451996212),(196,2064508),(198,21104029996758604115365469389788381228),(201,2535563675179994834833291270717448),(204,97317987590184),(205,101716034101288),(206,101716705206312),(207,101716705189928),(208,508963388110790697),(209,828759099600830504),(210,8855301943827497320489),(211,828753601908244520),(212,828759099600601128),(213,828759099466383400),(215,38388006967746843095203917),(217,27381252195),(218,1819512527936544812),(220,38085074315869460088864812),(222,378322711207911430),(223,105014568730665),(225,572025878663061551),(226,80273342496881),(227,6936669407427777249360),(228,102266259734690),(232,563017027993190445),(233,1085469776657268881),(234,53332153114692),(236,1108018014988288207),(240,633901773896662832674883518516),(242,38388006931717495716503634),(243,15089828512195668254741),(245,67625804152854),(246,1099002565503434900),(247,563003285440045109),(250,9408979020804250935458),(252,4686036000755170156597),(254,3355828239),(256,16107708528),(257,4464621016579626623017),(258,69825900986415),(260,563017579560869933),(266,1252047979570151442),(267,5192905997880718358037614736834726),(271,10134519928),(273,262469585564422999014088417301),(274,53332421566486),(275,83018967064646),(277,378313914779222020),(278,9408979020801498726486),(279,631407757643117854173751951514),(280,34156213156219589218418733),(281,9408979020804250681396),(284,140203907670182),(286,563017030140862524),(287,563000536124137532),(288,106114751782952),(289,97318524297256),(290,132503030849576),(291,869296994543485073),(293,67793163363561774816306347239704903724),(294,106114751766568),(295,97318390079528),(296,132503030833192),(299,1139548159443697837),(300,106114751537192),(301,132504104607784),(302,132503030603816),(303,37782842987067691537596454),(304,21104030036376312076124459336202666028),(305,9445881521099197178046),(309,6308945939),(310,3099332256699642994709),(312,3910988990995329368068),(313,12550823988),(314,12013690932),(316,120958896709765),(317,378336457116655637),(323,46733271146501),(324,314474553042857115393682931732),(325,140203236384913),(326,846777896022474804),(327,77077876509571710279221438),(328,2576175536713659902441901108248638),(329,122610378350672),(330,9002857882567748780084),(331,166643082891173894),(332,1148555359436914863),(333,81922609545268),(334,572010484829167681),(339,572025876515299369),(340,106115287646248),(341,139104396001476),(342,12415565864),(343,12953526312),(344,130300517253171),(347,4094124070),(348,9076883578784056729766),(349,69822545518633),(350,9335043388883439091857),(351,302091223530431617008029548588),(352,1764733063250213232327679675793414),(353,76170444067899766597582901),(354,9372080965826292457557),(355,1148548762098712766),(366,436896998315532341),(367,563017030140936269),(368,508960090381541455),(369,106115557081250),(370,47832111587335),(371,1098981124422664244),(372,33854018585804027250196524),(373,139104396042404),(374,1153061705292939448),(375,12953559092),(376,77077913186856835860447377),(377,140202699489376),(378,9445881522748867059900),(380,12684992564),(381,1148557009375043636),(382,16980090932),(383,1080930438203580457),(384,572019281996005417),(390,572025876515356719),(394,106115691282594),(395,1148513574035144756),(396,132506654711860),(397,8322375767),(401,69825297104934),(408,1751958533525987372),(411,91817744515134),(412,3911169165218134999084),(413,139104395731132),(414,468430991934496847),(415,314474553079813667132507963450),(416,107763146563717),(417,38085074315869460290175015),(420,1148550402976432167),(423,170158797699022539169002473085546618994692),(424,604171565252566992884712636468),(426,1382790499314140938769099379110151792411951110),(427,140203907473601),(428,32039670540121858879045636),(429,980482667179423296885994389537),(430,436900846740611104),(432,113809185407112),(435,101165136257033),(436,178125984538628),(438,1062970472298815621),(441,572025879065714767),(444,1468229558850871302),(446,140202699489400),(448,4501419934634711097422),(449,14905541237436584550453),(451,4685981958111478079510),(453,9445818445956408221734),(454,8191223660772775305358),(455,1139544861982810300),(456,436900846203306001),(458,3468379745205874638852),(459,61578758774869),(460,77077212084469148891095092),(461,743156067835846697),(462,1842023930479697924),(463,139100570288180),(464,9408965510005369061569),(465,1153060607593136290),(466,15053020595190753755202),(467,2072672),(468,112710814703750),(469,572017632325853206),(470,468412297619251205),(471,2576175536713881281387383289954380),(472,53332153114644),(473,14905446628855168466976),(474,1153060605781328048),(475,62126769430560),(477,1787976885251268612),(478,18777536198221792527885992874081648684),(479,982962173703546631930700644405),(480,2576175538225075449395465035399212),(484,9408979020795257298976),(485,4169432579004164341805),(486,67076048461901),(487,15167692852),(490,1148557009174118593),(491,2576175536713696800435846708215861),(492,113811265822856),(493,9224358429639392583732),(494,134155922079877),(496,77077913267913930558210100),(498,387322213545590788),(501,936844939492425864),(502,4132561606655657492524),(503,5192923329041194566371423450169506),(504,139104327958615),(505,17047724158),(506,80274080735318),(507,33551454981413505637761068),(509,76169263404208260807491720),(510,1148513573565382708),(511,9445881522749001294014),(512,139103053660244),(513,1076487318427664534),(514,743151116342337574),(517,2150098845719558045365482201071620),(519,563003284902903825),(521,572013781887393833),(522,436884902009708561),(523,101553901355201108105232400),(524,544994385696464934),(526,9408924958911252963380),(532,9002857882568352759860),(534,262463237744544753136515039236),(536,32988906004525),(537,9371810749850529308725),(538,4685981958661636489263),(539,2150190453584585937943940529537028),(540,4612068862333228064789),(542,77078245480485828571938902),(545,16912310364),(546,1639371844329447468),(547,68725651234869),(552,544992182982221832),(553,504463086280081412),(554,9445881515600564813974),(555,135802438254779),(556,4612190474917672091701),(557,90719843418152),(558,9224322400842373619866),(559,140202498285778),(561,69827176079407),(566,16979722256),(568,9335043388884110295188),(570,139104328851662),(579,12349243527),(581,1135039063399112876),(584,16980394189),(585,828757999954968628),(593,20771337592412197324946041076980236332),(594,37783064348007571168526356),(598,15839297700),(601,436884902143926289),(603,131956026753228),(604,4685860351023786663972),(605,1139543209829343394),(606,279808000370424893023302664236),(607,139102852333772),(613,572019281593229374),(614,9371513496330056687701),(618,1071983718196191407),(626,140203907670151),(628,105560096284736),(629,4575283464424686731308),(631,562985691710398512),(634,309517048606306346713332465668),(635,508966138500735024),(636,508963387104108580),(637,309517048311104395588531273732),(638,563009331411722260),(639,9408979020804250976309),(643,309517049491786097645614063637),(644,2150150839201171137847782577160196),(645,1639378441399271468),(649,134156593676493),(650,81073589989720068),(651,13758505095),(652,4612194960923569856553),(654,9445872489157440684194),(655,1135039063399170220),(663,16980435149),(664,59927746158624),(665,16107044928),(666,3763487110841554223108),(667,38085074315868360040349718),(669,16980115520),(670,563003285440143392),(671,1153061708514320574),(673,38387453493360987906490416),(674,17614380569794185001388763292597895172),(676,9445881489759491457186),(678,563000534513369133),(685,5838979091),(690,103366643581068),(693,563009331411722276),(696,14905446628856040955950),(702,563000535318700052),(708,563012082002927676),(710,257522661184437006160797941764),(718,77078097897519442973646900),(720,16980549684),(721,2007092),(725,139103656788055),(727,38387195238944507204976679),(729,508960088569397265),(731,936845489248239751),(732,9408924972110560370878),(734,77077138351540447627845684),(737,508960089911697440),(738,572010483352412177),(739,4685981960860726591535),(741,562985691106353184),(744,1017911383931650100),(746,132506319167540),(748,1966243),(749,131951395651636),(751,20771337597356400662571190830609244164),(753,2072696),(759,122058542899342),(761,103363959160884),(762,69827377619015),(764,103915527094324),(765,1112490274037334068),(766,131401304367238),(776,16174915748),(777,1751936540138848260),(778,1769950938648330244),(779,1787965337157812228),(780,140202632241302),(781,1751958533056086060),(782,1823994134176776196),(783,3318039),(784,68725718564949),(785,132506654990502),(787,1139514621251829812),(788,3318025),(789,626473226744648405331644784657),(790,1153027619828400290),(791,1022420481855488052),(792,1153061708514443439),(793,68726725247027),(795,490930293742551044),(796,76171182140351089443242037),(797,1022418281489924148),(798,3350805),(800,572025877991931983),(801,2150148369365906164131261143384085),(802,134698496589876),(803,134155922341997),(804,140204713058356),(805,3318043),(806,68723839246356),(807,8295820002446354681567638094102581),(810,140203907670055),(811,3318049),(812,9408924942419719495732),(814,69827377405997),(815,3252517),(816,4686035998007666155573),(817,140754468692020),(818,139103388934196),(821,16980426854),(822,468430990793498671),(823,1769972931565568044),(825,1783483730447679532),(826,101165137199156),(827,1819512527466643500),(828,1842030525603495980),(829,1824013929413140486),(830,9445602261634255274146),(831,140202430939286),(834,7231862348606625349765),(841,563009333223759925),(844,3219781),(847,3318085),(851,88253983147315782721110020),(852,3285319),(856,14942340130748496445506),(858,1148557009375518910),(861,4169450606599229415441),(862,3318097),(865,37480611406061045989883941),(867,37480611406062145702838309),(871,2576128482901506729126833940480006),(876,15053034108739421585474),(878,75564874335436931207626914),(885,837764099563708551),(886,200665972908036),(888,139100905914530),(897,1143994578694602878),(901,80273342496864),(906,9298258023415256023236),(912,68725584339004),(916,12349259909),(919,9408924972109419520162),(923,37480722203628425615786028),(924,37783101318059662709923844),(926,68725181653069),(930,77078319285472674836906174),(986,119860593524856),(988,4026966036),(1002,923334690366128264),(1024,68726725025851),(1036,342311506039324676),(1049,463924093772251215),(1052,69827377741886),(1053,51682885672982),(1056,563009333223923780),(1057,69825297276990),(1058,113260906021007),(1062,8254898198),(1064,4161183766),(1067,10134519892),(1074,101712879157288),(1075,1148524018187550862),(1081,4464621033075656753200),(1086,101712879058984),(1088,69827176415297),(1092,3557064724),(1096,262470492037476332793191841836),(1102,1153061705292906672),(1105,9999908916),(1109,69825498669118),(1111,869298094524989503),(1112,10134519894),(1114,1153060605781278896),(1115,69827377725500),(1116,1085498366040318128),(1117,69823350849574),(1118,4026966052),(1120,56628405936150),(1123,9445881522749001547998),(1124,123314603042287727034376258),(1126,869299194036617277),(1128,77380661402821424854696098),(1130,572010484829143110),(1131,134155586797677),(1134,4161183782),(1139,69827377856604),(1140,69823350874150),(1143,1148555905367113890),(1145,572010484829167686),(1152,495453140528119846),(1155,58337681405932864185581713),(1156,68725651431484),(1157,563000536661000252),(1167,1148553160883396798),(1168,47834460635158),(1169,9445881522749001547966),(1170,3557081110),(1171,508942496047636512),(1172,563000534983155732),(1176,114358941237381),(1177,101165002981399),(1178,120960977436820),(1180,57181517570055),(1184,508960090381361169),(1185,4612194978517299503121),(1188,572025879535558743),(1195,563003286044188752),(1208,1153060609606951100),(1209,15435874387),(1211,563003285574426644),(1214,9445881521099733065791),(1219,1080943081043664937),(1222,105561505751093),(1223,69827377872958),(1232,53332421550148),(1233,999903580948406407),(1241,468396903785209861),(1242,1153061705292939440),(1245,792728651904958600),(1251,38085074315869460290191404),(1257,140203907670214),(1260,1148550409084174512),(1264,4685941425714160476201),(1266,1153061709319823535),(1267,68725651152941),(1268,68725651284027),(1280,468400752277233669),(1283,140203236540623),(1292,14905446628855839596585),(1293,119860593524822),(1301,5838782483),(1302,132505782591608),(1303,563017029335531597),(1307,122408425186410819356295234),(1316,562985690770808864),(1318,468430989316923428),(1320,1085481871150817420),(1322,792713258406576263),(1327,56629211316271),(1335,572025879736934494),(1338,4169450606599229276177),(1341,572019281996005438),(1343,1148550409084141744),(1345,936845491127328904),(1347,16577495204),(1356,10134519904),(1359,67076786634805),(1365,3210030734989714432004),(1373,563017029805154349),(1377,69823350931504),(1385,572025878663061569),(1386,140204713058524),(1392,292763115857453076),(1393,1085480221950484616),(1396,134156258173124),(1406,10000318548),(1407,314468809833471633322033012780),(1410,170161456337575601869779096912309474443270),(1416,563003285440069692),(1420,563017029805056045),(1421,101165137297553),(1423,10000318584),(1424,47834259144711),(1430,163426221028544491710826299398),(1442,119860593524832),(1443,1153060609002946765),(1446,119688268305299409180672066),(1447,77380661434355422500454590),(1451,68723436593188),(1454,1022421581635739802),(1457,563003285440184340),(1459,572025878663061566),(1460,101164800729109),(1461,46732801286149),(1467,8523595835),(1468,56629010014249),(1472,68723436593172),(1474,15089914069593136472110),(1479,2535563670948496279326200072478766),(1482,68726725238869),(1490,68723839246372),(1491,37480611406061045989883948),(1495,4161232934),(1496,572024229798355023),(1502,8523726907),(1503,508942496182009897),(1506,563012080190865453),(1507,508967238012370989),(1511,262474118076930293647676858374),(1514,982955826473932651420346269719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596311 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a2036c06d0e05 0x151c147413b80fa 0x9140e441b78642 0xc0a5428f84a2) (w 0x187c30d80e70cb6 0xa142b882cd05a6 0x4f415181710506 0x1a4a073c2690542)) (q (w 0xdbc09f42b588d6 0x3a403f413f82b2 0x11d410683a281d3 0xbdc49183ff069a) (w 0x6ac0bf81a685b7 0x3ac54c815902ff 0x404375807e860f 0xd36091812701fe))) (q (q (w 0x19d21a9c0090fb9 0xe941c0864f055a 0x1eec1cb83cd06e6 0x1f426e85a90ffe) (w 0x1f741d3880709c2 0xc1a1afc80506a6 0x138403e835f01e6 0xc1e25a880506a6)) (q (w 0xc3c168855b1609 0xd7e13485a916ee 0x17240e482cb02a1 0x174413081f3061a) (w 0xe94133826f0cf2 0x74406d848501f2 0x3443d1830b1102 0x129c3ff87470f76)))) (q (q (q (w 0x16a41e683070ffa 0x201c3ee84270c82 0xd7c19c4151874e 0x197423180a5153e) (w 0x1f74213864102a2 0xc1c2d487ff0f76 0xa520a8c3a7100e 0x59415082670b46)) (q (w 0xc241fe828d055a 0x7cc0a888090e8e 0x7cc3a380db0bf2 0x98602182c083a3) (w 0x9be1848269023a 0x1eec3d181d105aa 0x19f20e8c3a7100e 0x200c04982af04b6))) (q (q (w 0x1f74004815f09c2 0x202440287470ffa 0xb060e881f302a2 0x40449280e110cd) (w 0x96412680a10392 0x1d1c0d381ab02f2 0xabc0fd80d103e6 0x30c13b822e8143)) (q (w 0xe14385802f0187 0x66426b837f0712 0x1442d282e3068e 0x1d1c0e4807d055e) (w 0x281c050815302b2 0x7cc06f84a700fa 0x14440188050606 0x54440481d10582))))) (q (q (q (q (w 0x37c3ee40a18fba 0x144117c80303f7 0x74440281511012 0x1ff4270835284ef) (w 0x9de40282770583 0x31c4448143034d 0x38403e830781ee 0xabc46e885102c6)) (q (w 0x74406880a104ee 0xb401588888143 0x3440708306805b 0x1f720e8c07d055e) (w 0x129c26b83711242 0x7440a888090b4a 0x38401780f683a3 0x7440b18179124a))) (q (q (w 0xbe06882af00fa 0x22243dc82d10009 0xbc0fd880483a3 0x54440480511006) (w 0x112c1f38448805f 0x201401782c083f7 0x24c12d854884ef 0x20143a384dd1006)) (q (w 0xbc3fe81511012 0xbe1a98277055e 0x2e940a1807d0111 0xe9c403813b055a) (w 0x55a049c02f0f46 0x201c0d58143174a 0x1f401787a3074e 0xf7c2878b448277)))) (q (q (q (w 0xd433f8b4d095a 0x194409681bd0146 0xeec0e585cb08c2 0x394596825f0c2a) (w 0x31c014830301c2 0x2e9432688dd124a 0xab40cd82d504d2 0x24c0b18a2b0276)) (q (w 0x54440487ff0f76 0xe9c403802f0f46 0x249407081328127 0x1d1c249810100ea) (w 0x6640b181511012 0x1240d3412d833a 0x4045d2814300ea 0x1e8c0a88809062e))) (q (q (w 0x4b41d38807005e 0x1d1c147825d048a 0x48a024c09304a2 0x67c30882f301e6) (w 0xa3c024810100ea 0x202404982510e8e 0x9f415f404982a2 0x24e2e08ba5028a)) (q (w 0x24c2b588010009 0x138421c890b08de 0x1f7400484270192 0x154405087ff05aa) (w 0x201c01787a30092 0x247a049c805074e 0x5f40ec8b45041e 0x8e425384e50a26)))))) (q (q (q (q (q (w 0x1ff42d185a50a72 0x1240a8880909c2 0x24c079c353100a 0x28640da8bae8127) (w 0xf1c1f6412d8452 0x2b8427e89291702 0x12404980f305aa 0xbc3d180a10aa2)) (q (w 0x8bc024c3a7100e 0x201a079c8050127 0xbc3d183a7174a 0x196c19882608267) (w 0x9a432680290296 0xb543ff87bb039a 0xbc3d183a7100e 0x12b209dc0f30266))) (q (q (w 0x115201ac0a3006a 0x20c0438a9905e6 0x72c16180350e3a 0x177c2308639015a) (w 0x9a432680c70052 0x2840a888090ffe 0x4cc0a182d50c1e 0x4ec02484ef01e6)) (q (w 0xbc3d183a7100e 0xab417c828c806b 0x84c0d140a182ae 0x1d40e485f7041a) (w 0x56c31d859d0142 0x55c15681850bf6 0x183c0a888090e8e 0xbc06d83a70092)))) (q (q (q (w 0x201404980350b46 0xd60328a54805f 0x22d2024c4a70555 0x6aa032c25b055e) (w 0x5d402581c9029e 0x24e18e85b88097 0x12ec28683ef0675 0x2b60bb82b88143)) (q (w 0x32079c16b1201 0x6403f400d8552 0x68a00ac015003a 0x5c03f40198096) (w 0x7c2009c01b0026 0x54c00bc085049e 0x146c0a984aa8037 0x1cc03f401d8b3e))) (q (q (w 0x78c0f481aa8097 0x4ee274879e8267 0x39a017c02f0fd9 0x73c1e5414b8652) (w 0x4e6235813882a3 0x13aa0a7c14f0925 0x14842ab8bc7078e 0xc0c18283090bfe)) (q (w 0x2b8c00a415b88f2 0xcd40e68642830b 0x66600488bd0f72 0xc0c239853f0029) (w 0x1fc430080e715aa 0x67633f80148337 0x91400c804b0355 0x35406d849305ce))))) (q (q (q (q (w 0x660ab82ad0b46 0x12f2025c3750985 0x42023c0470a06 0x3ac2fe4011855a) (w 0x68e04c8014833f 0x53e156814f062d 0x180c15782f705d9 0x934120831683b3)) (q (w 0xaa4177831d068e 0xabc44e41e38bb2 0x9a42a684a483d3 0x836165808e83e3) (w 0x1512107c2690d4d 0x2a1c1b2843b0af6 0x30424c840d087a 0x75c29085250ac2))) (q (q (w 0xcac23686430462 0xc0c2da81990252 0x4e409e81430312 0x1fc413487b9117a) (w 0x110209cc2870012 0xb427589a1077a 0x19cc32f8007041e 0x6662e1826914be)) (q (w 0xda426489a10979 0x50421b8171008a 0x5c600380c90196 0x5c40cc832701cd) (w 0x1a7c16a80090b86 0x9a452f86730ae2 0x297c0a582cd05a6 0x4e400487f104d2)))) (q (q (q (w 0x243f687f50fde 0x200c16e87f48273 0x19ac0f788128297 0x52c26e87fd02e3) (w 0x23c0c441398272 0x2a20a5c2cb05aa 0x2a6005835d08d6 0x22f40e687f10c85)) (q (w 0x1c19a80a90f72 0x20cc1e181348153 0xe5c0ea82b5131a 0x66a0ccc00b084e) (w 0x974571818914be 0x66438d81ef04d2 0xa1c2a880a90252 0xbc0b8814b00fa))) (q (q (w 0x7dc05340a98272 0x5bc0fe806111ba 0x194c33986250256 0x153405281410c26) (w 0x1cf41e285790b5a 0x4d406483810a7a 0x7541d888330056 0x109c3d38007072e)) (q (w 0x1e8c26e818908d6 0x1e9409d853b0f42 0x130422540a98152 0x8ac1188925085e) (w 0x22f40148223037a 0x4e649c82690f72 0x5be33f801f0029 0x5bc03a851b002d))))))) (q (q (q (q (q (q (w 0x1a9c0a1802110ae 0x5e13480131112 0x1a1200dc51b0035 0x5bc42b845b06de) (w 0x5c063801b00ea 0xb4c16686730cbe 0x4c06081390596 0x9a452f807d0fc2)) (q (w 0x1f7c3f2862b0e32 0x5e3f4859f0b6a 0x1c6421281070de1 0x18044b883c90252) (w 0x16d403e8013002e 0x153200bc7dd0fd2 0x88c00dc5cb092a 0x193449c8029072a))) (q (q (w 0x1f8400b8269174a 0x1f743cf87db0fbe 0x48404740178152 0x6c0aa41218026) (w 0x2e9401482690446 0x4e63f4801b8c9a 0x1f6c3f087dd0242 0x5c26e87e50f3e)) (q (w 0xf8200bc0a90fbe 0x1cc09f40a9884a 0x13dc251856082e3 0x16641a84199972a) (w 0x168c25684ab06ca 0x24245b1419b8a02 0x5d40bf41cd88d6 0x1f41568493034e)))) (q (q (q (w 0x19ac26e87f482eb 0x4c0ba420f8002 0x6200bc01702ae 0x15c0bf40198026) (w 0x57c0204057834e 0x5c15782010bc2 0x121c09f80e882eb 0x1fbc1d880c701ee)) (q (w 0x1f40ba87fd0cd6 0x2332074c017055e 0x6ac0a188bd063a 0x1ff40af87ec827f) (w 0x2064292804a82eb 0x173428187390aea 0x11ac58887210b9e 0x84e12c83468097))) (q (q (w 0x4fa0cdc2cb0335 0x5a03cc25900f2 0x11940b9422383b2 0x140c1598457097a) (w 0xb8c0e4855f0a0a 0x104453a831d11de 0x1c6410d824d0482 0x1f41578079027e)) (q (w 0x88c3f487b30bb2 0x5c10087df09ba 0x78c07487dd01d2 0x96c0f44079802e) (w 0x5e00b80790c0a 0x5203cc48d0029 0x5641ee40e98a3a 0x166c37886dc827f))))) (q (q (q (q (w 0x117c24681b700ea 0x742488475002a 0x7bc50381890b6a 0xbc00b8013094e) (w 0x324065863682e7 0x4ac1ad80a683c7 0x10341e2806103fa 0x189416886770b86)) (q (w 0x2cb430e88190ca6 0xec406481410c26 0x29421d854d005a 0x109c3d3879b04d2) (w 0x14ec3d087af08d6 0x1860b987ab0f46 0x2d1c27f837b01b9 0x2c0c48601118e))) (q (q (w 0x29e00b85390b4a 0x18405381ef005d 0x79c37284e6814f 0x1e843d7846b03e2) (w 0x1e6c3d1813b0a76 0x154400b84b5014e 0x7640c4406180c2 0x89c07b40a780c2)) (q (w 0xb406380c90a6a 0x2c840ea83b105c2 0x1f41008041084e 0x9a4157802f08d6) (w 0x5c25a85e1014e 0x11e41d0404180c2 0x11ac2e4849b0b4e 0x7d420385010312)))) (q (q (q (w 0x14e4028810f0ada 0x4c020825b0c0a 0x2102020c061002e 0x12ac257850106ca) (w 0x129c0ab85a300a3 0x1a4039806c80c3 0x21412780b480d3 0x3762358060814f)) (q (w 0x129c18c80ad062d 0x151c21e40ad8b4a 0x742488075062e 0x6242da85a5094e) (w 0x10400b80130016 0xbc020801701ba 0x4cc13a8068803b 0x12bc1e9851f001a))) (q (q (w 0x129c0ab85a30956 0xcc431a400d8552 0x10601480cf04f6 0x26442b840104f1) (w 0x6dc09281230de2 0x1d40e481010026 0xfda034c1b70026 0x127c02983050a62)) (q (w 0x10442d986bb006e 0x2bf201bc1290476 0xaf41278085006a 0xd600981b700d2) (w 0x2d457e824308e1 0x10840438067014e 0x100401a848d096e 0x74145807d0026)))))) (q (q (q (q (q (w 0x1b642ae4035802e 0xb4c5c2847f001e 0xcd424f84a1060a 0x8ec20885b3076e) (w 0x178401a87190252 0x1ecc3f08017096a 0x1e7c3ee87db0fca 0x1e7c3ed8139003a)) (q (w 0x3e00e87dd0fc2 0x5e44928afd1265 0x2bf4061403582c6 0xe140e482e300da) (w 0x9040ac837f0712 0x6a40d384d7049a 0xabc03e84a7006a 0x5c2d280130bc2))) (q (q (w 0x85a007c00f003a 0x123446e825102c6 0x231c1818075091e 0x14e42d286010d6a) (w 0x1f8400b80130272 0x743ed800f0fba 0xd407d879e806b 0x3e00e800f0026)) (q (w 0xa642e983db0391 0x12dc03a848d017e 0x124450384ab0cca 0x169400984a702ae) (w 0x5c00785a10b6a 0x25c1218218806b 0x53c2a381770642 0x14e00780170026)))) (q (q (q (w 0xcd423f847b171d 0x104420783b7093e 0x14c38c81290476 0x1f743f287b30fc2) (w 0x7401a87e90fb6 0x14c006879e80a7 0x7400b85e1006a 0x5c00780ad001e)) (q (w 0x18a402f400d8026 0xfc2cf81b50c56 0x13e42288145028e 0x138c3358b791182) (w 0x342da82ff046e 0x3e1d380010fea 0xad452f89e9008d 0x11ac16a80fd0e42))) (q (q (w 0x138c06f81890fde 0x3417f800704d2 0xb5422c401d801e 0x76007801d1052) (w 0x1934070836708a1 0x200c40388c1046e 0x604007801d0ffa 0x1e82007c00d064a)) (q (w 0x3c000801d82ce 0x51c2c64035801a 0x5ac003888916c6 0x11433689c6808f) (w 0x11c06583e50096 0x2de413480fd01be 0x138c23581491182 0x37c0c487ef0fe2))))) (q (q (q (q (w 0xd4007800d0bc2 0x200a007c00f0a66 0xaf2007c00f02ea 0xd623a816f0752) (w 0x8f2022c151138d 0x19ca023c2d10b5a 0x1c0a48617088e 0x14e29780148097)) (q (w 0x117c03a845d0391 0x14bc23a84b704ae 0x4c0db86f10516 0x167c315846d02ce) (w 0x1fb4006801d09c6 0x1234029401d8b6a 0x167c062801d091e 0x3c2d285b5094e))) (q (q (w 0x9a007c00d01be 0x24940dc83e50442 0x2dac07e842d11ba 0x5240f7804704d2) (w 0x1784007818908d6 0x37c3f687f10f6e 0x14ca007c00d09c6 0x1fd4005880303de)) (q (w 0x1bb44d0400f801e 0x10240ed87370a16 0x45200ec8730ab2 0x5340cc402780e2) (w 0x1144293802500a7 0x2f1411b80f309f2 0xb3c029405f89c6 0x138c49383b705ae)))) (q (q (q (w 0xb3c02f4053846e 0xbe4214405f977e 0x3840b740678b46 0x99c15082a50606) (w 0x3d431582950e36 0x36c2da85a105fa 0xc240a685ce80d3 0x14c02f89e90652)) (q (w 0x8dc228802508d6 0x5ac034405389f2 0x1fb427184f90286 0x3c029818901be) (w 0x37c3f687f10f6e 0x3c3f78077001a 0x12da029c00d01be 0xa2c23a805f926a))) (q (q (w 0xbf407a862b0e36 0x36c02985b50b42 0x37c3f684e3001e 0x235c2ac4069801a) (w 0x134c26b8521070a 0x50c028406d894e 0x129c03681630322 0x62423584e30b46)) (q (w 0x14c2d2800f00d2 0x3406f87ed046e 0x1fc13a806680a3 0x151c1bf83170bb6) (w 0xf3c2d284d309ae 0x14403b4053894e 0x14600680df001e 0x11fc0fd839d0d41)))))))) (q (q (q (q (q (q (q (w 0xac1dc813506d2 0x10ec1b283b10e2a 0x203c2d184a7072e 0x440184e108d6) (w 0x1fd4004800b084e 0x340078051102e 0x10841f580348003 0x1ec0b78517010e)) (q (w 0x160c0ad400f803e 0x18ac2598941093e 0x16d427181290822 0x5941668004806b) (w 0x156c46e811d1112 0x3c58d8303018e 0x1f8419281810026 0x3e000800d0fb6))) (q (q (w 0x100415e81170531 0x230404187df06c2 0x3c070885701de 0x4c01a871900f6) (w 0x16d400687dd0fca 0xf52007c0010fd2 0x148418e8b4f0526 0x104453a855f0a02)) (q (w 0x1f942718719130e 0x180c000800d0fba 0x91c22b82da806b 0xc7430182f7136a) (w 0x7c03c845480a3 0x1e7c0288034803f 0x400987e9001e 0x11fc4608182801f)))) (q (q (q (w 0x2ec0de826f060a 0xb5428c8029072a 0xb94271864d174a 0x1ee201ac26901fa) (w 0x114071805d0456 0x138c5bc88c108a2 0x742022c26905ca 0x28ac4928191037a)) (q (w 0x169425384d302c6 0x1f842f080450fbe 0x1484101826905ca 0x343f284e30abe) (w 0x261c20880010fb6 0x1f7400780350e32 0x1f843d987e50fb6 0x742022c00d0002))) (q (q (w 0x14613482e50456 0x38c0c881470a29 0xb94460816b08a2 0x10bc027406984d2) (w 0x14425380e304d6 0x13e13487e1028e 0x28041a1855b0859 0x222445e8b570322)) (q (w 0x652036c26901fa 0x13c0b28a2b0a2a 0x1f7c2d2806d028e 0x1ecc3f085e100d2) (w 0x9a417287e509c6 0x1a600087db001a 0x38c5ab814700a1 0x3f45bc88c10372))))) (q (q (q (q (w 0x21c1fd405184d2 0x271c42880e102de 0x222445e80c70596 0x1443ef85a5009e) (w 0x1ec034821b0442 0x9a407e85bf0bc2 0x1e7c18e80450146 0x1f6c3ee800f006a)) (q (w 0x343f087b30fca 0x28ac14b400f8002 0x5ac49c84f908a2 0x17a01ac4e3046e) (w 0xd43ef828b0802 0x1c6445182fd01ea 0x1fa432285b50c56 0x3443cf87dd0fb6))) (q (q (w 0x43f284e3001e 0x10441a74045801a 0xd451580250252 0x5ac49c84f908a2) (w 0x1fa012c4e3046e 0x16f42f983d10682 0x2d4057820b0bf2 0x1ec06d80870a2e)) (q (w 0x12340818398806b 0x82c0ee81a4809f 0x108405a80af006a 0xa2c0278015010e) (w 0x1f7c01b871900f6 0x1e7c02280db004a 0x1ecc3f0801301a2 0x1f6c00687e509c6)))) (q (q (q (w 0x600780010fba 0x1fa007c29f17a9 0xda2012c8571346 0x10ac0a4843f08d2) (w 0x622001c0030192 0x114c15a4037845a 0x1a5c00140458a9a 0x6440a2833107ca)) (q (w 0x23040b5803f0832 0xfb2001cb6b08a2 0xad458880fd0786 0x173a028c2d504d2) (w 0x17e2358b11088a 0x14f424e824b0941 0x19e4373805f0652 0xc2418280070662))) (q (q (w 0x1a62df846b0886 0x62432484e10005 0xc0c000800b006e 0x58c1784003801a) (w 0x75c32c8191062e 0xb5c20a85cf0e36 0x4c00480690396 0xc028846b0606)) (q (w 0x42a883050612 0x7ec1a4406d801a 0x18f406680b7054a 0xf0c09a83690d42) (w 0x173c2bc85770056 0x2aec0e68b110e42 0x1b4270806905ae 0x16fc23580510886)))))) (q (q (q (q (q (w 0x154418283090006 0x27a001c00d0002 0xc00085510016 0xeb4500844080a3) (w 0x173c015845280d3 0x1b623581cd1622 0x1c63d286190139 0x11e403883a10e89)) (q (w 0x2064070873d0936 0x18cc2d382e5054a 0x114c1658a2b0b92 0x4c2f0806d0686) (w 0x110c18180010aa2 0x2427085bf08d6 0x341d881d50056 0xde42bc82e480db))) (q (q (w 0xda40fd844b079a 0x1a3c34c86a90776 0x6b4189868d0d22 0x1384015806d0362) (w 0x2421383b103aa 0x17840018051013e 0x3400380010aa2 0x36c14a4003805e)) (q (w 0x23c00040518286 0x8e427281be80e3 0xc106832e80f3 0x240008551013e) (w 0x21c2f983f4814f 0xc842de40ad95c6 0x384056847702de 0x196406d8271009e)))) (q (q (q (w 0x62423582d500d2 0x12cc165871b014e 0x27c3f687f1065e 0x42a8800d0026) (w 0x622034c0090006 0xcbc16582d700e2 0x2034c0690006 0x3f202ac00900aa)) (q (w 0x1a404f407184d2 0x1a600480010aa2 0xa840c8826700a1 0x1ec054405182d6) (w 0x4009871f0296 0xfb2053c00d09c2 0x15e42bf8633145e 0x58c0be82a103e6))) (q (q (w 0xb5c2a8823909ca 0x58c0c482b708d6 0xb2c0538239011e 0xc000832f0966) (w 0x29e0068069005e 0xb2c283833b1025 0x23740c388bd1112 0x1e9406884e11016)) (q (w 0x1a427080030002 0x2372034c0a7001a 0x403480030caa 0x2ba415882a08153) (w 0xd9411c85a302c6 0x27c00581d508d6 0xbc05380690152 0xe00180010aa2))))) (q (q (q (q (w 0x17c196853d082d 0x19dc30d86bd0dce 0x1fa02fc46b13d2 0x2da43dc406981fe) (w 0xb2c19281811182 0x8d438d808f0c92 0x40048003001a 0x15400487ef0312)) (q (w 0x8d410e805e80ab 0x279c2df844300bf 0x1544001808f88d6 0x154404f800d0002) (w 0x1543f680090002 0x2c3f740558012 0x11ac4f3805e814f 0x114c31982a080bf))) (q (q (w 0xec40ea806d0056 0x17e4f3805f013e 0xbc40580a708d6 0x3402a84e10316) (w 0x15600180010aa2 0x401bc079006d 0x340048055096a 0x1b4047809e80db)) (q (w 0x42a8800d0006 0x1b600487ed0012 0x400584b5006d 0x271a01bc00d00aa) (w 0x17a02ac8dd03ee 0xdc2df846b0886 0x1b40c580010aa2 0xe017800d0006)))) (q (q (q (w 0x201bc2291491 0x41400a405f8242 0xc413982c905ea 0x16840f0862700ea) (w 0x1804318805f05f6 0xc600080130b6a 0x2e9403880410c99 0x8d402e84508083)) (q (w 0x48c07f80250e32 0xeca010c02110ae 0x1094541405d825a 0xccc38c821b00f6) (w 0x8418180750966 0x4c01b805d0c3a 0x28ac3d987e10002 0xc006893902d6))) (q (q (w 0x107403781848043 0x46403189ba80db 0x1b4012807f00ea 0x35c06d8399009e) (w 0x8409487190cb2 0x4c01887e90082 0x5ac51587e10002 0x1f6c00687dd0fbe)) (q (w 0x17c32440218006 0xcf435840318002 0x127424f805d08ca 0xf8202ec16b006e) (w 0x174094871900f6 0x107c01887e90082 0x123424780150772 0x5ac515802108f2))))))) (q (q (q (q (q (q (w 0x400987df0fb6 0x1f7400687b30fc2 0x123c07440218006 0x231c4f2831f091a) (w 0x169400986010d6a 0x25411c40318a72 0xb5403881470a12 0x1f6c01887e9174a)) (q (w 0x8400187e10002 0xc3ed4031801a 0x1ac423f83908083 0x6d4339800f044a) (w 0x12cc20782cf0612 0x3e01b8235082a 0x18c2fc808507f5 0x9403f832100ea))) (q (q (w 0x13c32c80d700da 0x3a012c0db0026 0x8cc012400f8252 0x46c08640258026) (w 0x2c42fc829b006f 0x108c0438a510b6e 0x94246848f002a 0x1fa400787190cb2)) (q (w 0x4c01880410466 0x343d987e10002 0x3e01080030fba 0x247c00a841f1171) (w 0x169403c817d040e 0xdec27282390a72 0x13843ef800113a6 0x3e001800d001e)))) (q (q (q (w 0x672010c36d02c1 0xc0c070838b06ae 0x18140688b791182 0xc007879f0002) (w 0x1f7c006816b09c2 0x1cbc00a400d8006 0x98c2dd801306ae 0x3c3cf8605063a)) (q (w 0xc000800d0a72 0xe30380648003 0x3644486c30f71 0x3e57181a30165) (w 0x18fc220802d0c29 0x1c0218215027a 0x6aa012c14904d2 0xabc1a3402d82a6))) (q (q (w 0x1060788ba68063 0x102a02ec35901f1 0xaec185811d0086 0xa0c363828480bf) (w 0x21403a834c80c7 0x82032c0130106 0xdac308850f011a 0xbaa010c015083e)) (q (w 0x11ac3d7406d8286 0x1e63cf806f8f46 0x216409846b0fbd 0x722046c2c50fd5) (w 0x4c18a408f8026 0x27e009862c812b 0x17e2053c01311dd 0x4c17140a98026))))) (q (q (q (q (w 0x2c60098626815b 0x91a059c01311a1 0x4c39740b58026 0x2ee0098906816f) (w 0xc5a048c0130121 0x4c03a40bf8026 0x30e00984ba80eb 0x4da062c01303a5)) (q (w 0x4c1c640cd8026 0x276009809c819f 0xd3206bc0130b79 0x4c05040dd8026) (w 0x14e00980528143 0x13a01ac0130069 0x2541a540138026 0x3741268030809f))) (q (q (w 0x159404740958212 0x27c126804e81d3 0x28dc46481ae809f 0x178c41640f188fa) (w 0x3d61bd839281e7 0x27c02782410159 0x25204fc609009f 0x1f407b81230e52)) (q (w 0x87c06c8170812b 0x182418e8479012a 0x3cc43285bf009e 0x1f9c3fb883b0f5a) (w 0x120441d87e6812b 0x25412d8a7f105e 0x2563d687f710ca 0x24a406581351621)))) (q (q (q (w 0x162423f847b08d6 0x11ac3fb88271036 0x3cc3fb87e71076 0x1204049882e815b) (w 0x3f4174409388f2 0xc3c1d5844d07d2 0x36613488390622 0x24c07cc8c11021)) (q (w 0xdf42dc40938fee 0x364417831d016e 0x15443fb80f9096a 0x3cc04a80ad0126) (w 0xd1422a40938f5a 0x8fc40c409584a6 0x11ac49480cb03aa 0x24c07280e30fce))) (q (q (w 0xa02049c0f30fee 0x9a40718b77000a 0x2de0a88ba6815b 0x17ba06cc21f01b9) (w 0x38e30c85ff033e 0x1340558b1f0199 0xd1c05d80cf0c32 0x115c071404d863a)) (q (w 0x90412680a7011e 0xb2c432834704b2 0x271a053c7ad063a 0xb6440d8b790342) (w 0x1fdc240882f014e 0x29e208809308f2 0x134c26b837f0bf9 0x16942538a07108a)))))) (q (q (q (q (q (w 0x49c07085368157 0x1c9405388110156 0xb643d6831d1036 0x1fdc240882f04d2) (w 0x1f52053c09308f2 0xc740b78065012a 0x40405a406580f6 0x9c04189b5021a)) (q (w 0x13403280ed043e 0x20bc07980a7004f 0x1eb43fb84790902 0x13641380930596) (w 0x19cc032c3bf0fcd 0x206c3e7882f0386 0xb64168804d0fee 0x1f9a04ac09301e6))) (q (q (w 0x1044079804d12ae 0x2c7c01b404d904e 0x21c2108517015e 0x1c9403d802706fa) (w 0xb2c3d68095009a 0x1f3c03240278126 0x20bc0e186730902 0xb4440d82d90fee)) (q (w 0xdf201bc09301e6 0x2f45ae80b30a26 0x95412484570202 0x18144ec809d063a) (w 0xb2c01380370f5a 0xb743f340278126 0x242a013c0270fee 0x15f406582d5008a)))) (q (q (q (w 0x9c402403788d6 0x20414f8a7a804f 0x8842e34045870e 0x106c00a404d8e6e) (w 0x2060218bce80cb 0x179a043c0f114dd 0x27a049c5290906 0x19ac40940958b7e)) (q (w 0x1360268890813b 0x27e27989490ffd 0x29e16984311585 0xc3c5ab826d0545) (w 0x20447440ab84d2 0x108403240818616 0x10d4206801c80cb 0x148c27080410442))) (q (q (w 0x10618d87f0803b 0x21a057c00107e5 0x2c62043c02709ba 0x109c0f240b38412) (w 0x2ee00580b58012 0x2f60cb81690a29 0x55200dc01b005d 0x9a414182810052)) (q (w 0xd2c12d86088053 0xa418182cb068e 0xabc24085e11072 0x1fac01b87b08053) (w 0xde01382690002 0x109c1cb83cd075d 0x16a40fc879f0f42 0x3364c68007006e))))) (q (q (q (q (w 0x33e01380010865 0x52405280cb0a69 0x1e8421388f30762 0x7e4049879f00f2) (w 0x16fc06680cf0b52 0x7fc2a14093800e 0x16404480810436 0x12e409e80250286)) (q (w 0x22ec08581630fb6 0x14ec1f9830b014e 0x1f404981890082 0x9a400084b5005e) (w 0x404a4059804e 0x199c0984081855e 0x31c065861501ee 0x13341d880a50292))) (q (q (w 0x1c3f587fb084e 0x16415782690002 0x1f401384b5005e 0x22f408988dc8113) (w 0x6ac0d4814302c6 0x204049c2af04b6 0x20602c802700fa 0x38407b80c700c5)) (q (w 0x1204085806b0622 0x224157832504d2 0x10402c802f00fa 0x5e40d340638102) (w 0x34c14281c50286 0x9a407b8729018e 0x1f40498201055e 0xcc074408980b2)))) (q (q (q (w 0xc40d38241049a 0x2144492830302c6 0x22407080ef1162 0x18c03e82af05ee) (w 0xc602c80810312 0x204c3d2880b0035 0x192c01c401b8062 0xe0c5d883c102da)) (q (w 0x6c32e826b16ee 0x16a42f58949000e 0xb4048401b8902 0x116412d82af0596) (w 0x57c017882b006e 0x5c3f588150016 0xb603e80270062 0xce00381f90f49))) (q (q (w 0xb7c01980bb0035 0x16fc0188481131a 0x6e017802d0b52 0xc2c24085af0645) (w 0x62404e853b074e 0x6e01680310036 0x29421d81e311cd 0x1f7c4b9808512ee)) (q (w 0xce2df802d0062 0x12042df80b50051 0xbc016801b0066 0x1f9426e80448053) (w 0x2c3ee84810006 0x6c0148189013a 0x6e0188027005a 0x16a400382910b99))))))))) (q (q (q (q (q (q (w 0x1fc418582d50cc2 0x9c01880170ff6 0x22ba014c01b0fb6 0x13c304802504b6) (w 0xabc310823d0596 0x1f6c01487a1005e 0x6c3fd85a90b7e 0xa60138031002e)) (q (w 0x8143f880e70fb5 0x1fec18587ef04d2 0x9c01880170036 0x11b42088bc6805b) (w 0xc0c0708213086e 0x324065813d01ee 0x1c00682f7018e 0xabc3f687f10fb6))) (q (q (w 0x2ef403e8269040a 0x14ec00187f50a46 0x1fec3f780290312 0x6c0168031002e) (w 0x1f40494003804e 0x1f6c0188003041e 0xb401481890a76 0x2222001c0270036)) (q (w 0x9ac00288bd06aa 0x104172848116ee 0x5e00182bb04d2 0xf5a00dc0ab1701) (w 0xa7c112844d0bea 0x19cc0e886171366 0x120404f801b04d6 0x1c400382bb16ce)))) (q (q (q (w 0x6e001826905ca 0x104c25c806d0cd5 0x9c00083f30006 0xc0c1da40298fb6) (w 0x30c050809d16f2 0xc014853b0c0e 0x2352014c7f50312 0x17b442182e907d2)) (q (w 0x29c209830b16ee 0xa400480170902 0xc0c483f30576 0xb6013802f0002) (w 0xfc0c9827f0511 0x524216804b124a 0x11c5b582bb116e 0x1fc43ed87fb08d6))) (q (q (w 0xb40388001000e 0xc60138003005e 0xc4004801b0fd5 0x9c000802f005a) (w 0xb34234804c805b 0x47445584cb004a 0xc00380a70616 0x1f6c3f8802f005a)) (q (w 0xc601380010ff6 0x73c20880bd0321 0xc3618ba7016e 0x23240e34033805a) (w 0xd9403f89a101fe 0x12bc1ee8679007a 0x22f40a181450d9e 0x31c06484a70066))))) (q (q (q (q (w 0x2ddc180800d0cd6 0x1fc4017802d000e 0x1fec15d87db16d6 0x167c01380030002) (w 0x624018853b05ee 0x340648032806f 0x1f6c5b587f1005e 0xc00087fb0576)) (q (w 0x172006c031004e 0x74021802508d2 0x340d8830f0b62 0x1fc40168269000e) (w 0xc400187db16d6 0x1fec01b847d0906 0x3601780270002 0x195c464803b0b85))) (q (q (w 0x179433b867915fe 0x22f409e8145061e 0x120c23e800d0f72 0xbc0168007006e) (w 0x1fec15d87db0fe2 0x9c01880030002 0x140c0c68a9e801b 0x19e447380870366)) (q (w 0x16a423580470cee 0x1fec15d800d00e2 0xc00387f10fb6 0x9c017802d0002) (w 0x17c5008888801b 0x9ac00b8005046e 0xaec240801b16ee 0x3406f87eb0fc2)))) (q (q (q (w 0x40018007005e 0xa2002c02d004e 0x9c001800509c6 0x2b40e58ba6801b) (w 0x1ac185836f02c2 0x42c02482eb16ee 0xaec00683f10902 0x138404e804109c6)) (q (w 0x6240578003000a 0x12a006c02f004e 0x19745b581c305ca 0x2054405808504d2) (w 0x1427087df0fde 0x9c00080030b7e 0x17f41fc856e802f 0x49c051821b002a))) (q (q (w 0x11e4095818f0172 0xb7c29e80e1007e 0x13ec01e86510772 0x141c13f850107da) (w 0x524025866f0606 0xaec01281f111ce 0x11ac02385a90cba 0x1fec0f7845916d6)) (q (w 0x138c3f887f50fb6 0x9c0008003000a 0x44408180208037 0x31c16588e708c2) (w 0x74405683ed07be 0x2ddc03582df05d2 0x12044a4853304d6 0x16a4153865d0576)))))) (q (q (q (q (q (w 0x1427084e3013e 0x6c00b80270006 0xfe407a401d801a 0x11e405c8127002a) (w 0xc0c0c7849b00b6 0x237402a83b90e7a 0xd9440c827f01c2 0x9a4172853709ea)) (q (w 0x7541d880b30292 0x208c0f7845916d6 0x6c00e87eb011a 0xc00284e3002e) (w 0x342df80270002 0x160088003805e 0x12aa006c0030031 0x66c47340118c5e))) (q (q (w 0x1fc039817e802b 0x662708a4c802f 0x182c235812f131d 0xcdc311401b8312) (w 0x64011809d08f2 0x86c04181431162 0x3c1b0809905ce 0x22c1c78a1b011e)) (q (w 0x1fec2d180db0182 0x2c428685bf0002 0xc03d8425020e 0x1c6c18584250036) (w 0x1400087fb0b8a 0x3e3fb87db064a 0x239c4c789e9067d 0x13540d2401988d6)))) (q (q (q (w 0x12fc1ec837b0806 0x62433180c10cca 0x129c1e788b10032 0x1ec16580510fde) (w 0x4a438d8ac31156 0x138c11b830b0666 0x168c3ed87f50ff6 0x43068005000e)) (q (w 0x1fdc0018325001e 0x1e400a823c800b 0x3e00185a90f3e 0x16002800300ed) (w 0x16aa00ac0d10f59 0xc2c4f080198216 0x6c27080188037 0x6656981890616))) (q (q (w 0x21340fd867b0369 0x2aac0f582d71642 0xac2e485cf0c66 0x205457483b10a02) (w 0x2421d84e106ca 0x208c2668189084e 0x3400c80af0fd6 0x1400080070b46)) (q (w 0xe7c0c440078006 0x2b4c00182ad02ae 0x57c03088148013 0x1fac41584cd0312) (w 0xc0008009015e 0xfc4271801a8013 0x20aa006cad30312 0x2400687eb01be))))) (q (q (q (q (w 0x1e0008005000e 0xc2ea859900cd 0xb1c1e780d88013 0x1272006c00300ea) (w 0x15bc06287250252 0x12341be8a2d0a1e 0x7042a0800d08f2 0x11ac06d8009017e)) (q (w 0x20bc00187e70016 0x1c00287e7053a 0x4fc0bc807e8013 0x42006c0030b46) (w 0x6ac2d181df0266 0x7a008c00302ae 0x4403a82650136 0x3400b805701d6))) (q (q (w 0x1f40d581a7040e 0xc0ab85a301aa 0x1f9c14e882f10fa 0xc19285e30c1e) (w 0x16cc4be855e801b 0x462cb85930822 0x35c032803508ed 0xa5400887250026)) (q (w 0xc06d85a30152 0x87c1be80dc8023 0x25c0328931006a 0xc844a187250026) (w 0x178c1cd80110376 0x1f9c00580db046e 0x6ec24540138006 0x168c00884ab095e)))) (q (q (q (w 0xc192860f104e 0x129c0298163080a 0x178c30780131022 0xc4138237064a) (w 0x147c08181ec8023 0x12ac25783d30f6a 0x47a009c0030b46 0x1d4108817b00d2)) (q (w 0x87c009815d017e 0x129c0298a07079e 0x178c00884df1022 0x3400180db104e) (w 0x1f9c14e882f0012 0x3a003c005000e 0x43d8853b02ae 0xc068879f0016))) (q (q (w 0x1e941b286468013 0x24270843b11ce 0x43d8813b0b46 0x1e7c037800b084e) (w 0x1400180d10a76 0xc0038015000e 0x5e 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  intro h15 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h108 h114 h116 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4136 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1143 21),(R u101 Z1999 101),Z3292⟩,⟨(R (R Z272 u5 5) u14 14),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2388,Z3598⟩,⟨(R u79 (R u78 Z647 78) 79),Z1548,Z2753,Z3866⟩,⟨Z989,(R Z1817 u107 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4035⟩⟩,⟨⟨⟨Z35,Z4159,Z35,Z35⟩,Z1189,(R u100 Z2050 100),Z3327⟩,⟨(R Z349 u69 69),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3641⟩,⟨(R (R u79 Z772 79) u80 80),(R u79 Z1599 79),Z2806,Z3913⟩,⟨Z1036,(R u37 Z1882 37),(R u121 Z2979 121),(R Z4069 u107 107)⟩⟩,⟨⟨(R u1 Z92 1),Z1213,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3427⟩,⟨(R Z429 u137 137),(R u85 Z1475 85),Z2613,Z3742⟩,⟨(R u85 (R u65 Z875 65) 85),Z1645,Z2841,(R Z3997 u107 107)⟩,⟨(R u85 Z1066 85),(R u37 Z1910 37),Z3166,Z4090⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z1230,Z2329,Z3493⟩,⟨Z512,Z1527,Z2656,Z3793⟩,⟨Z930,(R u101 (R u65 Z1703 65) 101),(R (R Z2885 u64 64) u184 184),Z4015⟩,⟨(R u85 Z1105 85),(R u37 Z1959 37),Z3211,(R Z4118 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4140 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1157 85),Z2019,(R (R Z3311 u112 112) u124 124)⟩,⟨(R u78 Z290 78),Z1325,(R Z2404 u15 15),Z3604⟩,⟨(R u78 Z703 78),(R u27 Z1558 27),(R Z2776 u50 50),Z3871⟩,⟨Z995,(R u108 (R u100 Z1849 100) 108),(R u121 Z2933 121),(R Z4040 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4163,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1193,(R u57 Z2070 57),Z3357⟩,⟨(R Z377 u136 136),Z1431,(R (R u114 Z2588 114) u116 116),Z3647⟩,⟨Z797,Z1609,Z2814,Z3917⟩,⟨(R Z1040 u116 116),(R u101 Z1890 101),(R u57 Z3106 57),Z4074⟩⟩,⟨⟨(R u65 Z115 65),Z1217,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3446⟩,⟨Z469,Z1496,(R (R Z2619 u59 59) u179 179),Z3750⟩,⟨Z900,Z1654,Z2851,Z4003⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1914 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4094⟩⟩,⟨⟨(R u76 Z175 76),(R u57 (R u27 Z1239 27) 57),Z2340,Z3501⟩,⟨(R u79 (R u76 Z539 76) 79),Z1533,(R (R Z2671 u36 36) u50 50),Z3813⟩,⟨(R u27 Z944 27),(R (R Z1735 u36 36) u50 50),Z2900,Z4020⟩,⟨(R u85 Z1109 85),(R u37 Z1970 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4122 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4151 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1167 85),Z2031,Z3317⟩,⟨Z300,Z1337,(R (R Z2429 u107 107) u112 112),Z3610⟩,⟨(R (R u78 Z720 78) u80 80),(R u27 Z1571 27),(R u114 Z2792 114),Z3900⟩,⟨(R (R Z1011 u28 28) u148 148),(R u108 (R u100 Z1859 100) 108),(R u121 Z2937 121),Z4045⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4167,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1197,(R u121 Z2109 121),Z3384⟩,⟨(R Z403 u80 80),(R (R Z1442 u91 91) u124 124),(R u114 Z2592 114),Z3663⟩,⟨Z830,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2827,Z3984⟩,⟨(R u21 Z1046 21),(R u101 Z1896 101),(R u57 Z3118 57),Z4078⟩⟩,⟨⟨(R u65 Z127 65),Z1221,(R u37 Z2284 37),Z3470⟩,⟨(R (R Z482 u12 12) u14 14),Z1507,(R Z2641 u116 116),Z3755⟩,⟨Z921,(R Z1658 u80 80),Z2859,Z4007⟩,⟨(R u21 Z1080 21),(R u101 Z1936 101),Z3198,(R Z4098 u124 124)⟩⟩,⟨⟨(R u100 Z180 100),(R u57 (R u27 Z1251 27) 57),(R Z2353 u14 14),Z3519⟩,⟨(R u108 (R u76 Z600 76) 108),Z1539,(R u37 (R u21 Z2710 21) 37),Z3820⟩,⟨(R u27 Z956 27),Z1765,(R Z2910 u116 116),(R Z4025 u112 112)⟩,⟨Z1128,(R u37 Z1974 37),Z3239,(R Z4127 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4155,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1180,(R u100 Z2043 100),Z3322⟩,⟨(R u79 Z335 79),(R u27 Z1352 27),Z2450,Z3633⟩,⟨(R u79 Z764 79),(R u79 Z1587 79),(R u114 Z2796 114),(R Z3907 u106 106)⟩,⟨Z1016,(R u37 Z1876 37),(R u121 Z2943 121),Z4049⟩⟩,⟨⟨(R u65 Z71 65),Z1201,Z2135,Z3417⟩,⟨(R u1 Z414 1),(R u21 Z1456 21),Z2604,Z3670⟩,⟨(R u21 (R u1 Z849 1) 21),Z1636,Z2837,Z3990⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1905,(R u121 Z3138 121),(R Z4084 u107 107)⟩⟩,⟨⟨Z139,Z1225,(R u101 Z2304 101),Z3475⟩,⟨(R u78 (R u76 Z496 76) 78),Z1518,(R Z2645 u116 116),Z3767⟩,⟨(R u114 Z925 114),(R u37 (R u1 Z1677 1) 37),(R (R Z2881 u64 64) u184 184),(R Z4011 u124 124)⟩,⟨(R u21 Z1084 21),(R u101 Z1940 101),Z3207,Z4102⟩⟩,⟨⟨(R u76 Z184 76),(R Z1282 u91 91),Z2382,Z3525⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u78 Z1543 78),(R u101 (R u85 Z2736 85) 101),Z3824⟩,⟨Z972,(R Z1788 u36 36),(R u57 Z2925 57),Z4030⟩,⟨(R u21 Z1133 21),(R u101 Z1988 101),Z3260,(R Z4131 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4137 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1144 21),(R u101 Z2000 101),Z3294⟩,⟨(R u78 Z284 78),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2390,Z3601⟩,⟨(R u79 (R u78 Z648 78) 79),Z1553,Z2767,Z3867⟩,⟨Z990,(R u100 Z1845 100),(R u121 Z2930 121),Z4036⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4160,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1190,Z2053,Z3328⟩,⟨Z353,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2488,Z3642⟩,⟨(R (R u79 Z773 79) u80 80),(R Z1601 u91 91),Z2811,Z3914⟩,⟨(R Z1037 u116 116),(R u37 Z1885 37),(R u121 (R u114 Z2981 114) 121),(R Z4070 u112 112)⟩⟩,⟨⟨(R u1 Z102 1),Z1214,Z2183,Z3428⟩,⟨(R u65 Z443 65),(R u85 Z1481 85),(R (R Z2615 u59 59) u179 179),Z3745⟩,⟨Z883,Z1647,Z2842,(R Z3998 u107 107)⟩,⟨(R u85 Z1068 85),(R u37 Z1911 37),Z3167,Z4091⟩⟩,⟨⟨(R u76 Z172 76),Z1231,Z2330,Z3495⟩,⟨(R u27 Z528 27),(R u78 Z1529 78),Z2665,Z3794⟩,⟨Z936,(R u101 (R u65 Z1704 65) 101),Z2888,Z4016⟩,⟨(R u85 Z1106 85),(R u37 Z1960 37),Z3227,(R Z4119 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4148,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1158 85),Z2020,(R (R Z3313 u112 112) u124 124)⟩,⟨(R u78 Z291 78),Z1331,(R Z2406 u15 15),Z3606⟩,⟨(R u78 Z705 78),(R u27 Z1560 27),(R Z2778 u50 50),Z3872⟩,⟨Z996,(R u108 (R u100 Z1853 100) 108),(R u121 Z2934 121),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4164,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1194,(R u57 Z2074 57),Z3359⟩,⟨Z382,(R u76 Z1432 76),(R (R u114 Z2589 114) u116 116),Z3649⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z1614,Z2815,Z3981⟩,⟨(R Z1041 u116 116),(R u101 Z1891 101),(R u57 Z3111 57),Z4075⟩⟩,⟨⟨(R u65 Z117 65),Z1218,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3447⟩,⟨Z479,Z1500,(R (R Z2620 u59 59) u179 179),Z3752⟩,⟨(R Z906 u50 50),(R Z1655 u80 80),Z2852,Z4004⟩,⟨Z1076,(R u37 Z1915 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4095⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u57 Z1242 57),Z2341,Z3505⟩,⟨(R u79 (R u76 Z543 76) 79),(R u78 Z1536 78),(R Z2672 u36 36),Z3814⟩,⟨(R u27 Z945 27),(R u114 (R u100 Z1750 100) 114),(R Z2906 u116 116),Z4021⟩,⟨(R u85 Z1110 85),(R u37 Z1971 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4123 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4152,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1168 85),(R Z2032 u36 36),Z3318⟩,⟨(R (R Z326 u5 5) u15 15),Z1338,Z2437,Z3612⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1577 u15 15),Z2793,Z3901⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R u100 Z1867 100) u116 116),(R u121 Z2938 121),Z4046⟩⟩,⟨⟨(R u65 Z67 65),Z1198,(R (R Z2112 u106 106) u107 107),Z3385⟩,⟨(R Z404 u80 80),Z1447,(R (R u114 Z2593 114) u116 116),Z3665⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2829,Z3987⟩,⟨(R u21 Z1049 21),(R u101 Z1898 101),Z3129,(R Z4081 u106 106)⟩⟩,⟨⟨(R u65 Z128 65),Z1222,(R u37 Z2287 37),Z3471⟩,⟨(R u78 (R u76 Z486 76) 78),Z1511,(R Z2642 u116 116),Z3756⟩,⟨(R u114 Z922 114),Z1659,Z2860,Z4008⟩,⟨(R u21 Z1081 21),(R u101 Z1937 101),Z3199,Z4099⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1268 121),(R u78 Z2365 78),Z3521⟩,⟨(R u108 (R u76 Z601 76) 108),(R u78 Z1540 78),(R u37 (R u21 Z2716 21) 37),Z3821⟩,⟨Z959,Z1782,(R Z2911 u116 116),Z4027⟩,⟨Z1129,(R Z1983 u167 167),Z3247,(R Z4128 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4156 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,(R u100 Z2044 100),Z3323⟩,⟨(R u79 Z343 79),(R u27 Z1353 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u79 Z765 79),Z1588,(R u114 Z2797 114),(R Z3908 u107 107)⟩,⟨Z1017,(R u37 Z1878 37),(R u121 Z2944 121),Z4065⟩⟩,⟨⟨Z87,Z1202,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3418⟩,⟨(R u1 Z415 1),(R u21 Z1461 21),Z2606,Z3689⟩,⟨(R u85 (R u65 Z862 65) 85),Z1639,Z2838,Z3991⟩,⟨(R u85 Z1060 85),(R u37 Z1906 37),(R u121 Z3143 121),(R Z4085 u112 112)⟩⟩,⟨⟨Z141,Z1226,(R u101 Z2311 101),Z3488⟩,⟨(R u78 (R u76 Z497 76) 78),(R Z1521 u14 14),Z2646,Z3769⟩,⟨Z926,(R u37 (R u1 Z1678 1) 37),(R Z2882 u184 184),(R Z4012 u124 124)⟩,⟨(R u21 Z1085 21),(R u101 Z1941 101),Z3208,(R (R Z4114 u106 106) u107 107)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1288,Z2383,Z3545⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1544,(R u101 (R u85 Z2742 85) 101),Z3825⟩,⟨Z981,(R u100 Z1797 100),(R u57 Z2926 57),(R Z4031 u124 124)⟩,⟨(R u21 Z1140 21),(R u101 Z1995 101),Z3261,(R Z4132 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4138 u112 112) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1154 u151 151),Z2009,Z3299⟩,⟨(R u78 Z287 78),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2394,Z3602⟩,⟨(R u79 Z660 79),(R u27 Z1554 27),Z2768,Z3868⟩,⟨Z992,(R u108 (R u100 Z1846 100) 108),(R u121 Z2931 121),Z4037⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4161,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1191,(R u100 Z2056 100),Z3351⟩,⟨(R Z375 u136 136),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2511 u50 50),Z3644⟩,⟨(R (R u79 Z774 79) u80 80),Z1606,Z2812,(R Z3915 u124 124)⟩,⟨(R Z1038 u116 116),(R u37 (R Z1888 u5 5) 37),(R u121 Z3036 121),Z4072⟩⟩,⟨⟨(R u1 Z103 1),Z1215,Z2188,Z3430⟩,⟨(R u65 Z449 65),(R u85 Z1487 85),(R (R Z2616 u59 59) u179 179),Z3746⟩,⟨Z894,Z1650,Z2849,(R Z3999 u112 112)⟩,⟨(R u85 Z1069 85),(R u37 Z1912 37),Z3168,Z4092⟩⟩,⟨⟨Z173,Z1232,Z2332,Z3496⟩,⟨(R u27 Z532 27),Z1530,(R (R Z2668 u36 36) u50 50),Z3800⟩,⟨(R u27 Z941 27),Z1712,Z2889,Z4017⟩,⟨(R u85 Z1107 85),(R u37 Z1961 37),Z3231,(R Z4120 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4149,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1159 85),Z2025,(R (R Z3315 u112 112) u124 124)⟩,⟨(R u78 Z293 78),Z1335,(R u79 Z2424 79),Z3608⟩,⟨(R (R u78 Z718 78) u80 80),Z1562,(R u114 Z2790 114),Z3898⟩,⟨Z1001,(R u108 (R u100 Z1855 100) 108),(R u121 Z2935 121),Z4043⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4165 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1195,(R u57 Z2076 57),Z3372⟩,⟨(R Z400 u80 80),(R u76 Z1434 76),(R (R u114 Z2590 114) u116 116),Z3651⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1620,Z2823,Z3982⟩,⟨(R u21 Z1044 21),(R u101 Z1892 101),(R u57 Z3112 57),(R Z4076 u124 124)⟩⟩,⟨⟨(R u65 Z125 65),Z1219,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3449⟩,⟨(R (R Z480 u12 12) u14 14),Z1501,Z2632,Z3753⟩,⟨(R Z908 u50 50),(R Z1656 u80 80),Z2855,Z4005⟩,⟨(R u21 Z1077 21),(R u101 Z1933 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4096⟩⟩,⟨⟨(R u100 Z177 100),(R u57 Z1245 57),Z2343,Z3506⟩,⟨(R u76 Z594 76),Z1537,(R (R Z2673 u36 36) u50 50),Z3816⟩,⟨Z946,(R u100 Z1751 100),(R Z2907 u116 116),(R Z4023 u106 106)⟩,⟨(R u85 Z1111 85),(R u37 Z1972 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z4124 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4153,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1169 85),(R Z2033 u36 36),Z3319⟩,⟨(R u79 Z331 79),Z1339,Z2439,Z3613⟩,⟨(R (R u78 Z723 78) u80 80),(R u79 Z1582 79),Z2794,Z3904⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1873 37),(R u121 Z2939 121),(R Z4047 u124 124)⟩⟩,⟨⟨(R u65 Z68 65),Z1199,Z2124,Z3412⟩,⟨(R Z405 u80 80),(R u21 Z1449 21),Z2594,Z3666⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2830,Z3988⟩,⟨(R u21 Z1050 21),(R u101 Z1901 101),(R u121 Z3132 121),(R Z4082 u106 106)⟩⟩,⟨⟨(R u65 Z129 65),Z1223,(R u37 Z2290 37),Z3472⟩,⟨(R u76 Z488 76),Z1513,(R Z2643 u116 116),Z3757⟩,⟨Z923,(R u37 (R u1 Z1666 1) 37),Z2863,Z4009⟩,⟨(R u21 Z1082 21),(R u101 Z1938 101),Z3205,Z4100⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u121 Z1271 121),(R u78 Z2375 78),Z3522⟩,⟨(R u108 (R u76 Z607 76) 108),Z1541,(R u37 (R u21 Z2719 21) 37),Z3822⟩,⟨Z968,Z1784,(R u57 Z2923 57),Z4028⟩,⟨(R u21 Z1130 21),(R u101 Z1985 101),Z3258,(R Z4129 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4157 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1187,Z2047,Z3325⟩,⟨(R u79 Z344 79),(R u27 Z1355 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3637⟩,⟨(R u79 Z766 79),(R u79 Z1589 79),Z2799,(R Z3909 u112 112)⟩,⟨Z1020,(R u37 Z1879 37),(R u121 Z2945 121),Z4066⟩⟩,⟨⟨Z88,Z1205,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3420⟩,⟨(R u1 Z417 1),(R u21 Z1462 21),Z2607,Z3694⟩,⟨(R u85 (R u65 Z868 65) 85),Z1641,Z2839,(R Z3995 u106 106)⟩,⟨(R u85 Z1061 85),(R u37 Z1907 37),(R u121 Z3144 121),(R Z4086 u112 112)⟩⟩,⟨⟨Z153,Z1227,(R u101 Z2317 101),Z3489⟩,⟨(R u76 Z499 76),(R Z1524 u14 14),Z2652,Z3773⟩,⟨(R u114 Z927 114),(R u101 (R u65 Z1692 65) 101),(R (R Z2883 u64 64) u184 184),Z4013⟩,⟨(R u85 Z1103 85),Z1957,Z3209,(R (R Z4115 u106 106) u112 112)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1296,Z2385,Z3546⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1545 78),(R u101 (R u85 Z2745 85) 101),Z3854⟩,⟨(R Z983 u91 91),(R u100 Z1798 100),(R u57 Z2927 57),Z4032⟩,⟨(R u21 Z1141 21),(R u101 Z1997 101),Z3262,(R Z4134 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4139 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1156 85),Z2011,Z3305⟩,⟨(R u78 Z288 78),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2399,Z3603⟩,⟨(R u78 Z702 78),Z1557,Z2769,Z3870⟩,⟨Z993,(R u100 Z1848 100),(R u121 Z2932 121),(R Z4039 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4162 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1192,(R u57 Z2067 57),Z3352⟩,⟨(R Z376 u136 136),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u121 (R u114 Z2516 114) 121),Z3645⟩,⟨(R (R u79 Z775 79) u80 80),Z1608,Z2813,Z3916⟩,⟨(R Z1039 u116 116),(R u101 Z1889 101),Z3105,Z4073⟩⟩,⟨⟨(R u1 Z104 1),Z1216,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3441⟩,⟨Z459,(R u85 Z1490 85),(R (R Z2618 u59 59) u179 179),Z3749⟩,⟨Z897,(R Z1653 u80 80),Z2850,(R Z4000 u112 112)⟩,⟨(R u85 Z1073 85),(R u37 Z1913 37),Z3178,Z4093⟩⟩,⟨⟨(R u100 Z174 100),Z1235,Z2335,Z3500⟩,⟨(R (R Z534 u12 12) u15 15),(R u78 Z1532 78),(R (R Z2670 u36 36) u50 50),Z3810⟩,⟨Z943,Z1730,Z2899,Z4019⟩,⟨(R u85 Z1108 85),(R u37 Z1969 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z4121 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4150,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1166 85),Z2026,(R (R Z3316 u112 112) u124 124)⟩,⟨(R Z296 u69 69),Z1336,(R u79 Z2428 79),Z3609⟩,⟨(R (R u78 Z719 78) u80 80),(R u27 Z1566 27),(R u114 Z2791 114),Z3899⟩,⟨(R (R Z1010 u28 28) u148 148),(R u100 Z1857 100),(R u121 Z2936 121),Z4044⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4166 u124 124),(R Z61 u130 130),(R Z61 u130 130)⟩,Z1196,(R u57 Z2080 57),Z3375⟩,⟨(R Z401 u80 80),(R u76 Z1437 76),(R (R u114 Z2591 114) u116 116),Z3661⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2824,Z3983⟩,⟨(R u21 Z1045 21),(R u101 Z1894 101),(R u57 Z3117 57),Z4077⟩⟩,⟨⟨(R u65 Z126 65),Z1220,(R u37 Z2278 37),Z3469⟩,⟨(R (R Z481 u12 12) u14 14),Z1504,Z2640,Z3754⟩,⟨Z920,(R Z1657 u80 80),Z2856,Z4006⟩,⟨(R u21 Z1078 21),(R u101 Z1934 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4097 u124 124)⟩⟩,⟨⟨(R u76 Z178 76),(R u57 (R u27 Z1248 27) 57),Z2346,Z3517⟩,⟨(R u108 (R u76 Z595 76) 108),(R u78 Z1538 78),Z2700,Z3817⟩,⟨(R u27 Z954 27),(R u114 (R u100 Z1754 100) 114),(R Z2908 u116 116),(R Z4024 u107 107)⟩,⟨(R u85 Z1112 85),(R u37 Z1973 37),(R (R Z3237 u59 59) u191 191),(R Z4126 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4154,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1171 85),(R Z2034 u36 36),Z3321⟩,⟨(R u79 Z334 79),Z1340,Z2444,Z3632⟩,⟨(R u79 Z763 79),Z1583,Z2795,Z3905⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1875 37),(R u121 Z2941 121),Z4048⟩⟩,⟨⟨(R u65 Z69 65),Z1200,Z2126,Z3415⟩,⟨(R u1 Z408 1),(R u21 Z1452 21),Z2600,Z3668⟩,⟨(R u21 (R u1 Z847 1) 21),Z1634,Z2832,Z3989⟩,⟨(R u21 Z1053 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z3137 121),(R Z4083 u107 107)⟩⟩,⟨⟨(R u65 Z130 65),Z1224,(R Z2299 u173 173),Z3473⟩,⟨(R u78 Z491 78),Z1515,(R Z2644 u116 116),Z3765⟩,⟨(R u114 Z924 114),(R u37 (R u1 Z1672 1) 37),(R (R Z2880 u64 64) u184 184),Z4010⟩,⟨(R u21 Z1083 21),(R u101 Z1939 101),Z3206,Z4101⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1280 121),(R (R Z2376 u106 106) u112 112),Z3524⟩,⟨(R (R u76 Z612 76) u80 80),(R u78 Z1542 78),(R u37 (R u21 Z2720 21) 37),Z3823⟩,⟨Z969,Z1785,(R u57 Z2924 57),Z4029⟩,⟨(R u21 Z1131 21),(R u101 Z1987 101),Z3259,(R (R Z4130 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4158,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1188,(R u100 Z2049 100),Z3326⟩,⟨(R u79 Z346 79),(R u27 Z1358 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3639⟩,⟨(R (R u79 Z771 79) u80 80),(R u79 Z1595 79),Z2803,Z3911⟩,⟨Z1026,(R u37 Z1880 37),(R u121 (R u114 Z2977 114) 121),(R Z4068 u106 106)⟩⟩,⟨⟨(R u1 Z90 1),Z1206,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3424⟩,⟨(R u1 Z420 1),(R Z1470 u157 157),Z2610,Z3696⟩,⟨(R u85 (R u65 Z873 65) 85),Z1643,Z2840,(R Z3996 u106 106)⟩,⟨(R u85 Z1064 85),(R u37 Z1908 37),Z3158,Z4089⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1229,Z2325,Z3491⟩,⟨(R u78 Z502 78),(R Z1525 u14 14),Z2654,Z3774⟩,⟨(R u114 Z929 114),(R u101 (R u65 Z1698 65) 101),(R (R Z2884 u64 64) u184 184),Z4014⟩,⟨(R u85 Z1104 85),Z1958,Z3210,(R Z4117 u106 106)⟩⟩,⟨⟨Z247,Z1305,Z2387,Z3547⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1546 78),(R u101 (R u85 Z2746 85) 101),Z3865⟩,⟨(R Z988 u91 91),(R u100 Z1801 100),(R u57 Z2928 57),Z4033⟩,⟨(R u21 Z1142 21),(R u101 Z1998 101),Z3263,(R Z4135 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
