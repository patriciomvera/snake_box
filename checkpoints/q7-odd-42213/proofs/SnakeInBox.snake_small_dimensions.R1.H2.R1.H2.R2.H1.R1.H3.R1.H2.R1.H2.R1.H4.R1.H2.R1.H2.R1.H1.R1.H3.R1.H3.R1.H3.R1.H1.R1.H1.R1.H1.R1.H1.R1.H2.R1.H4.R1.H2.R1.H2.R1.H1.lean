import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2510005 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819325083) (lf 6510329936) (lf 3211615)) (node (lf 44533509398537) (lf 8412670172895966150788) (lf 110016382146554406048989228) (lf 1376363)) (node (lf 2214846493) (lf 5302181903) (lf 2056439) (lf 2214846493)) (node (lf 12684992677) (lf 51682885648454) (lf 141303419248833) (lf 12684992677))) (node (node (lf 2483101701) (lf 139100906021045) (lf 59930162520133) (lf 9663922192)) (node (lf 14161240211) (lf 127007083520135) (lf 62129856897103) (lf 1572971)) (node (lf 319523) (lf 53331750412305) (lf 17114783975) (lf 319523)) (node (lf 11745419407) (lf 6376087635) (lf 3227927) (lf 11745419407))) (node (node (lf 4764917767) (lf 17114325167) (lf 468430992672604198) (lf 126454307012636)) (node (lf 117108525670547) (lf 936859236700815496) (lf 131407143362735) (lf 13422649416)) (node (lf 6641602578041397330052) (lf 132506252353741) (lf 17114816731) (lf 6641602578041397330052)) (node (lf 1482931) (lf 15101173917) (lf 3162411) (lf 1482931))) (node (node (lf 110512261111943) (lf 46734143692805) (lf 66528037642313) (lf 1573027)) (node (lf 117657878806662) (lf 7315529805) (lf 1085498367919390896) (lf 138553766936676)) (node (lf 10994736881380318609442) (lf 14295916691) (lf 140204578824383) (lf 10994736881380318609442)) (node (lf 1564839) (lf 69825364451415) (lf 3178821) (lf 1564839)))) (node (node (node (lf 1106053) (lf 9224227824150620029082) (lf 6510215200) (lf 3342691)) (node (lf 7674638256168252850316) (lf 56630687899719) (lf 132507057823949) (lf 16912810108)) (node (lf 53328528793617) (lf 14027448519) (lf 2056403) (lf 53328528793617)) (node (lf 8707709976289488437388) (lf 122609976533143) (lf 3195139) (lf 8707709976289488437388))) (node (node (lf 10000343173) (lf 139100905971885) (lf 486445941139456068) (lf 138548129792016)) (node (lf 3556941843) (lf 7896134315035445444742) (lf 69826438291535) (lf 16913006716)) (node (lf 1859747) (lf 62128917192781) (lf 2023655) (lf 1859747)) (node (lf 1450033) (lf 2056411) (lf 3178785) (lf 1450033))) (node (node (lf 13355786375) (lf 565315) (lf 1108016365720846502) (lf 1376286)) (node (lf 810733704834072708) (lf 647245) (lf 9372022478413690945710) (lf 138552693194836)) (node (lf 127005338443943) (lf 132505178546321) (lf 2072701) (lf 127005338443943)) (node (lf 12550824083) (lf 16980287645) (lf 3309867) (lf 12550824083))) (node (node (lf 110512261177481) (lf 97926090784102505085681668) (lf 1007723) (lf 15033720928)) (node (lf 2214764553) (lf 1712333) (lf 1007715) (lf 16107044971)) (node (lf 1532079) (lf 8043744303020015894674) (lf 9445881521099197104318) (lf 1532079)) (node (lf 1107989973884518550) (lf 69825364418591) (lf 3162439) (lf 1107989973884518550)))) (node (node (node (lf 1204359) (lf 68723570860061) (lf 141302345441489) (lf 3211631)) (node (lf 5570207763) (lf 56630687883271) (lf 132507057627309) (lf 1572931)) (node (lf 6509830161) (lf 16040714439) (lf 1728691) (lf 6509830161)) (node (lf 7449485359) (lf 9076770979996205891734) (lf 3293443) (lf 7449485359))) (node (node (lf 11074183301) (lf 69823216607263) (lf 1099008066820260004) (lf 98966515908636)) (node (lf 3557007381) (lf 44535120453641) (lf 140203907735783) (lf 14362894422)) (node (lf 10773132750418740527108) (lf 62128917192721) (lf 8523849851) (lf 10773132750418740527108)) (node (lf 132504104607919) (lf 15101288605) (lf 3195173) (lf 132504104607919))) (node (node (lf 13356032135) (lf 1614019) (lf 66527500755045) (lf 14227767326)) (node (lf 2080563219) (lf 1695949) (lf 508967238012370992) (lf 15772336214)) (node (lf 15503515783) (lf 5839167571) (lf 8389492796) (lf 15503515783)) (node (lf 33538661720085) (lf 1826911) (lf 3244337) (lf 33538661720085))) (node (node (lf 95118293082253) (lf 112713432342661) (lf 2056427) (lf 1376323)) (node (lf 2147647496) (lf 1941709) (lf 811059) (lf 2147647496)) (node (lf 4094042157) (lf 46734747664404) (lf 141304359002337) (lf 4094042157)) (node (lf 2040001) (lf 140202833862875) (lf 3195211) (lf 2040001)))) (node (node (node (lf 1597587) (lf 68723570745373) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 10134659219) (lf 127007486189767) (lf 9298240007368015970476) (lf 14362869846)) (node (lf 123708011454621) (lf 1712209) (lf 16980549813) (lf 123708011454621)) (node (lf 11879702695) (lf 119311441764553) (lf 3178761) (lf 11879702695))) (node (node (lf 1543577607) (lf 12953575599) (lf 1099008066820014244) (lf 116558702215196)) (node (lf 5704687637) (lf 468418346611146760) (lf 140203907735727) (lf 117661166649416)) (node (lf 125906229469349) (lf 132506252353743) (lf 8523833403) (lf 125906229469349)) (node (lf 132503030800529) (lf 15101239501) (lf 3211559) (lf 132503030800529))) (node (node (lf 4899020805) (lf 1613893) (lf 66527500755017) (lf 17046683678)) (node (lf 5838659591) (lf 1794243) (lf 141303419347121) (lf 15772418144)) (node (lf 11342749833) (lf 5839151123) (lf 69827176546398) (lf 11342749833)) (node (lf 32988905898004) (lf 53332690001951) (lf 3277117) (lf 32988905898004))) (node (node (lf 113809185431687) (lf 125908377247941) (lf 62129722662957) (lf 14362673238)) (node (lf 52229017165847) (lf 6376005711) (lf 2056437) (lf 52229017165847)) (node (lf 7315365933) (lf 16443449557) (lf 141304358772929) (lf 7315365933)) (node (lf 4094124083) (lf 140202699612375) (lf 3342667) (lf 4094124083))))) (node (node (node (node (lf 155653) (lf 16845889723) (lf 53332622835744) (lf 3318163)) (node (lf 44533509529617) (lf 1630279) (lf 110016824881924623630434348) (lf 1925288)) (node (lf 53328528793629) (lf 7449862223) (lf 2023651) (lf 53328528793629)) (node (lf 15906218149) (lf 51682885648406) (lf 9482761497348356702400) (lf 15906218149))) (node (node (lf 4630585349) (lf 139101174472885) (lf 59930162520101) (lf 11275468816)) (node (lf 7748434236364146507923) (lf 127008023109831) (lf 62129856897071) (lf 1925312)) (node (lf 811043) (lf 62127843434513) (lf 17114783959) (lf 811043)) (node (lf 16040452263) (lf 6376087579) (lf 3277079) (lf 16040452263))) (node (node (lf 4765048839) (lf 12953575601) (lf 495453140528185382) (lf 138548935098396)) (node (lf 117110136283283) (lf 972888033719779464) (lf 140203773255855) (lf 138551887888456)) (node (lf 8412526040113556504708) (lf 123709085556881) (lf 17114816699) (lf 8412526040113556504708)) (node (lf 12148170899) (lf 16980385949) (lf 3195179) (lf 12148170899))) (node (node (lf 92918464454789) (lf 55530236715013) (lf 893035) (lf 1597603)) (node (lf 2214780949) (lf 7315497029) (lf 9445818464107209818288) (lf 15435915366)) (node (lf 1433773) (lf 14698602707) (lf 9445881521099734106334) (lf 1433773)) (node (lf 1564823) (lf 52232909938719) (lf 3227973) (lf 1564823)))) (node (node (node (lf 1204357) (lf 1548349) (lf 15101321377) (lf 3178861)) (node (lf 7674638256168252850312) (lf 47833655336967) (lf 132507057823917) (lf 17047027838)) (node (lf 2214830097) (lf 14966989007) (lf 2056371) (lf 2214830097)) (node (lf 1433647) (lf 9076798002144061571270) (lf 3227907) (lf 1433647))) (node (node (lf 11074084997) (lf 7084401006900703232156) (lf 486445941139456036) (lf 10469228572)) (node (lf 5704425491) (lf 8486430125394151096454) (lf 69826438291503) (lf 17047224446)) (node (lf 1351717) (lf 62128917192777) (lf 2023639) (lf 1351717)) (node (lf 62125695688721) (lf 14698569883) (lf 3211553) (lf 62125695688721))) (node (node (lf 11208351879) (lf 581699) (lf 1108012517094375590) (lf 1572894)) (node (lf 954862087519248530) (lf 745549) (lf 1974385) (lf 139652204838996)) (node (lf 15503532199) (lf 132506252353681) (lf 8389607532) (lf 15503532199)) (node (lf 1482805) (lf 16980222109) (lf 3326251) (lf 1482805))) (node (node (lf 756683911430455428) (lf 97926681115943859833552900) (lf 1941739) (lf 1925283)) (node (lf 2147663892) (lf 15906513101) (lf 1007699) (lf 138554572243056)) (node (lf 1053944579064430754) (lf 1744981) (lf 9445881518900173848766) (lf 1053944579064430754)) (node (lf 1581237) (lf 69825364353055) (lf 3211591) (lf 1581237)))) (node (node (node (lf 1335431) (lf 33538661785629) (lf 9445746397715736690848) (lf 3244399)) (node (lf 1812127763) (lf 98530627489893313900199942) (lf 139104127590605) (lf 1597632)) (node (lf 10625756950164884652048) (lf 13893165199) (lf 9224480056518695862450) (lf 10625756950164884652048)) (node (lf 4228243495) (lf 9076798002144061472918) (lf 3318163) (lf 4228243495))) (node (node (lf 13221666949) (lf 1432179320012783646) (lf 1062975421309026468) (lf 12886179868)) (node (lf 5704491029) (lf 468418346611163204) (lf 132507192058063) (lf 15033983072)) (node (lf 10773348923200854310916) (lf 101553310987325458780586000) (lf 8389615707) (lf 10773348923200854310916)) (node (lf 132503030833321) (lf 16980336853) (lf 3227941) (lf 132503030833321))) (node (node (lf 1122313) (lf 1630403) (lf 57731273498697) (lf 14362001438)) (node (lf 5838659603) (lf 1679555) (lf 508966138500743216) (lf 138552827412566)) (node (lf 8486285992611741450374) (lf 6107603027) (lf 139105067180221) (lf 8486285992611741450374)) (node (lf 32988906012708) (lf 69825498701915) (lf 3309873) (lf 32988906012708))) (node (node (lf 112710479126669) (lf 125908377215173) (lf 1941613) (lf 1597608)) (node (lf 144131132739452940) (lf 15906480269) (lf 679987) (lf 144131132739452940)) (node (lf 7315267629) (lf 5704810516) (lf 141304359002305) (lf 7315267629)) (node (lf 2039977) (lf 123710025162959) (lf 3244363) (lf 2039977)))) (node (node (node (lf 873787397950718084) (lf 11658900734477227884572) (lf 15504023779) (lf 3187075)) (node (lf 12013707411) (lf 113812943986823) (lf 9298226494919463764140) (lf 15033958496)) (node (lf 123708011454609) (lf 53331750412361) (lf 16443547861) (lf 123708011454609)) (node (lf 12819243183) (lf 123709622509769) (lf 3326217) (lf 12819243183))) (node (node (lf 2617319431) (lf 17114341567) (lf 1892455) (lf 117658213859356)) (node (lf 29139004465157) (lf 110514274869385) (lf 132507191861423) (lf 123158724870216)) (node (lf 125905424130181) (lf 123709085573265) (lf 17114833147) (lf 125905424130181)) (node (lf 132504104607889) (lf 16980386005) (lf 3227943) (lf 132504104607889))) (node (node (lf 4899086345) (lf 46734412161093) (lf 66528037642341) (lf 1376291)) (node (lf 10256777031044682629126) (lf 1053962173398220994) (lf 132507057660081) (lf 138553498501216)) (node (lf 792726454291169416) (lf 102157552558725185994768402) (lf 69827176546366) (lf 792726454291169416)) (node (lf 12685058213) (lf 69825498701903) (lf 3309885) (lf 12685058213))) (node (node (lf 113261375774854) (lf 125907840311429) (lf 68727060930637) (lf 15033761888)) (node (lf 52231030448159) (lf 7449747535) (lf 2007267) (lf 52231030448159)) (node (lf 11879686309) (lf 14295802005) (lf 141304224686305) (lf 11879686309)) (node (lf 4094124059) (lf 140202699579599) (lf 3342673) (lf 4094124059))))) (node (node (node (node (lf 548871) (lf 12550824091) (lf 6510329888) (lf 3342687)) (node (lf 97317584773257) (lf 47834058006599) (lf 110016824868412175078228012) (lf 16107503728)) (node (lf 2214846481) (lf 7449731087) (lf 2023635) (lf 2214846481)) (node (lf 15906349229) (lf 47834259308566) (lf 3162371) (lf 15906349229))) (node (node (lf 2483200005) (lf 106115557073053) (lf 55531981545509) (lf 12886081552)) (node (lf 1220629) (lf 127007486173319) (lf 69826572574799) (lf 16107700336)) (node (lf 1351843) (lf 53331750395977) (lf 2089207) (lf 1351843)) (node (lf 16040583343) (lf 1827035) (lf 3293463) (lf 16040583343))) (node (node (lf 10134560903) (lf 12953460897) (lf 131407143297191) (lf 139648446742556)) (node (lf 117110136348821) (lf 972891882211819656) (lf 8855513644349823500462) (lf 139651399532616)) (node (lf 1368103) (lf 132505178579089) (lf 16846119099) (lf 1368103)) (node (lf 1532083) (lf 16980287693) (lf 3244331) (lf 1532083))) (node (node (lf 110510650499205) (lf 55531042086981) (lf 909419) (lf 14228414548)) (node (lf 1543675913) (lf 5167947789) (lf 1153054011731607728) (lf 138553901154406)) (node (lf 1532077) (lf 14430134419) (lf 9445881521099734106302) (lf 1532077)) (node (lf 1368215) (lf 69825364451359) (lf 3293509) (lf 1368215)))) (node (node (node (lf 1335429) (lf 33539064504349) (lf 15101206689) (lf 3309933)) (node (lf 7674638256168252833928) (lf 56629748359175) (lf 139104396091597) (lf 12886376500)) (node (lf 6509830173) (lf 16040730831) (lf 1859795) (lf 6509830173)) (node (lf 3288719399) (lf 8191327264458147414166) (lf 3252619) (lf 3288719399))) (node (node (lf 13221568645) (lf 9298010295745849426076) (lf 468429893160960036) (lf 10940022812)) (node (lf 46732801122323) (lf 8486466157489704943750) (lf 110620845065368920025317422) (lf 14227767363)) (node (lf 55528894341157) (lf 53331750363153) (lf 2039929) (lf 55528894341157)) (node (lf 1369121227842879504) (lf 15101288661) (lf 3244321) (lf 1369121227842879504))) (node (node (lf 11208417415) (lf 680003) (lf 1108016365720617126) (lf 1597470)) (node (lf 954862087519248516) (lf 647235) (lf 508967238281003088) (lf 123159664394326)) (node (lf 127004935774343) (lf 8265082710607389065360) (lf 68727664902204) (lf 127004935774343)) (node (lf 33538661834789) (lf 1135030266031079580) (lf 3178801) (lf 33538661834789))) (node (node (lf 9887797121270329483268) (lf 117111747322053) (lf 1958123) (lf 12080971828)) (node (lf 1476558856) (lf 1679557) (lf 1007667) (lf 139654083887216)) (node (lf 1417261) (lf 5704925252) (lf 9408965512754617893054) (lf 1417261)) (node (lf 1482921) (lf 105784551419033653416149022) (lf 3227975) (lf 1482921)))) (node (node (node (lf 1597575) (lf 68723570810925) (lf 1859683) (lf 3285391)) (node (lf 5570224147) (lf 98531217821735768159698950) (lf 139104127590573) (lf 13423345736)) (node (lf 106113677893777) (lf 16040845519) (lf 16980549861) (lf 106113677893777)) (node (lf 7449468967) (lf 9076798001593970114710) (lf 3326211) (lf 7449468967))) (node (node (lf 13221798021) (lf 12953575611) (lf 1099004218327990436) (lf 13087506460)) (node (lf 3556941829) (lf 468414498119122952) (lf 132507192058031) (lf 16107044931)) (node (lf 95119098552453) (lf 123709085573321) (lf 8389615675) (lf 95119098552453)) (node (lf 132504104607917) (lf 14698586269) (lf 3309861) (lf 132504104607917))) (node (node (lf 1140924423) (lf 1728707) (lf 66528037642343) (lf 15033171998)) (node (lf 2080563207) (lf 1695939) (lf 132507192107217) (lf 139652339056726)) (node (lf 11879653541) (lf 5704933395) (lf 9445872513900345131196) (lf 11879653541)) (node (lf 32988906012692) (lf 53332690034719) (lf 3326257) (lf 32988906012692))) (node (node (lf 112711552835717) (lf 117111478853765) (lf 68727060930661) (lf 13423149128)) (node (lf 270231922305826828) (lf 1695823) (lf 67076786634802) (lf 270231922305826828)) (node (lf 4094009381) (lf 117112149942421) (lf 141304358904033) (lf 4094009381)) (node (lf 1531963) (lf 140202833862871) (lf 3260747) (lf 1531963)))) (node (node (node (lf 1089541) (lf 106115557187741) (lf 8634112179769926238370) (lf 3219847)) (node (lf 14161191059) (lf 127008023060679) (lf 1957999) (lf 15302393956)) (node (lf 123158188531868) (lf 62127843434569) (lf 16443547829) (lf 123158188531868)) (node (lf 11879702671) (lf 123709622493385) (lf 3293453) (lf 11879702671))) (node (node (lf 4764803079) (lf 140200686117039) (lf 495453140528414790) (lf 123155772080156)) (node (lf 46732801187861) (lf 972891882211819716) (lf 140203773452495) (lf 125357748158536)) (node (lf 125906229502117) (lf 123709085556937) (lf 16980599003) (lf 125906229502117)) (node (lf 3959857203) (lf 15101239453) (lf 3309863) (lf 3959857203))) (node (node (lf 9740205138888510980100) (lf 55530505183301) (lf 62129454227529) (lf 1376419)) (node (lf 14429642899) (lf 1679437) (lf 1153054011731837136) (lf 139653010145376)) (node (lf 483373) (lf 14430150867) (lf 69827176415294) (lf 483373)) (node (lf 12148056213) (lf 53332689936415) (lf 3211583) (lf 12148056213))) (node (node (lf 26939175837705) (lf 125908377182341) (lf 68727060930605) (lf 15302197348)) (node (lf 52231030431767) (lf 6375989319) (lf 2007251) (lf 52231030431767)) (node (lf 12685025453) (lf 9002984002601856041108) (lf 141304224686273) (lf 12685025453)) (node (lf 12819341499) (lf 1843297) (lf 3162451) (lf 12819341499))))) (node (node (node (node (lf 9518817198302440767492) (lf 16845856923) (lf 53332622835744) (lf 3162467)) (node (lf 7674566190327676371080) (lf 56630151028807) (lf 139104396091621) (lf 16644374648)) (node (lf 6509830175) (lf 4058707078566841466894) (lf 2056419) (lf 6509830175)) (node (lf 15906218125) (lf 51682885550102) (lf 3187075) (lf 15906218125))) (node (node (lf 4630814725) (lf 139101174472877) (lf 59930162274341) (lf 123154966773776)) (node (lf 1946329107) (lf 127008023044231) (lf 69826572574767) (lf 16644571256)) (node (lf 1368227) (lf 62127843418185) (lf 16577781975) (lf 1368227)) (node (lf 16040452239) (lf 1794259) (lf 3326231) (lf 16040452239))) (node (node (lf 11208302727) (lf 9445602264933595480224) (lf 1108016365720846534) (lf 1335326)) (node (lf 117110136283269) (lf 972891882211803272) (lf 9372026984762365821102) (lf 123159530176596)) (node (lf 1324083581831888902) (lf 132506252353737) (lf 9372081034554964132026) (lf 1324083581831888902)) (node (lf 1466515) (lf 14295867549) (lf 3260715) (lf 1466515))) (node (node (lf 110512261111941) (lf 55531042021381) (lf 876643) (lf 14362632278)) (node (lf 2214780937) (lf 14027432133) (lf 1153054011597390000) (lf 139653412798566)) (node (lf 1925293) (lf 14698569875) (lf 9445881521099733975230) (lf 1925293)) (node (lf 12819161239) (lf 69825364418639) (lf 3342661) (lf 12819161239)))) (node (node (node (lf 1597573) (lf 68723570860085) (lf 17248821409) (lf 3342701)) (node (lf 1204243) (lf 56630687948871) (lf 139104396091565) (lf 139650057355316)) (node (lf 53328528777233) (lf 14966972615) (lf 1859763) (lf 53328528777233)) (node (lf 4228259887) (lf 9076798002144061571222) (lf 3260675) (lf 4228259887))) (node (node (lf 10000375941) (lf 69823216705567) (lf 1099008066820260036) (lf 11275567132)) (node (lf 1946329093) (lf 1646665) (lf 110621361578709332567638062) (lf 14228676692)) (node (lf 55528894275589) (lf 62127843385361) (lf 2056315) (lf 55528894275589)) (node (lf 132503030849705) (lf 16980386011) (lf 3178789) (lf 132503030849705))) (node (node (lf 13355901063) (lf 811075) (lf 9076870067985174806694) (lf 13422362654)) (node (lf 1237015) (lf 12175328519692063703106) (lf 508967238281003056) (lf 126458199326806)) (node (lf 15503581351) (lf 1728595) (lf 8389607484) (lf 15503581351)) (node (lf 33538661834773) (lf 1135026967093543068) (lf 3211569) (lf 33538661834773))) (node (node (lf 86321394720901) (lf 125907840344261) (lf 1925347) (lf 1573032)) (node (lf 2147663880) (lf 15906480325) (lf 811091) (lf 139654889193596)) (node (lf 3288703013) (lf 5704925204) (lf 141304359002353) (lf 3288703013)) (node (lf 1581225) (lf 123710025195735) (lf 3162443) (lf 1581225)))) (node (node (node (lf 1335443) (lf 68723570810909) (lf 6913040483) (lf 3342703)) (node (lf 3025491222364862709779) (lf 118211393167559) (lf 130307497500845) (lf 14228652116)) (node (lf 123705863938193) (lf 16040714383) (lf 16980549845) (lf 123705863938193)) (node (lf 7449600047) (lf 123709622509781) (lf 3350935) (lf 7449600047))) (node (node (lf 1105927) (lf 140200686117051) (lf 9003074083391570215076) (lf 109961632350236)) (node (lf 5704425477) (lf 468418346611163144) (lf 140203907735759) (lf 16912449603)) (node (lf 125905692598437) (lf 132505178595529) (lf 8523833435) (lf 125905692598437)) (node (lf 132504104607913) (lf 16980336797) (lf 3326245) (lf 132504104607913))) (node (node (lf 4899020807) (lf 1859779) (lf 62129454243913) (lf 16912449566)) (node (lf 5838725143) (lf 1794255) (lf 141303419347153) (lf 126458870415456)) (node (lf 97318121808009) (lf 6107619411) (lf 2089087) (lf 97318121808009)) (node (lf 29140413874196) (lf 69825498701911) (lf 3178813) (lf 29140413874196))) (node (node (lf 918828892453707908) (lf 125907571875973) (lf 62129722662989) (lf 14228455508)) (node (lf 34636831121431) (lf 5436465223) (lf 2023669) (lf 34636831121431)) (node (lf 7315234853) (lf 14564368581) (lf 141304358904001) (lf 7315234853)) (node (lf 4228358203) (lf 140202833862863) (lf 3293515) (lf 4228358203)))) (node (node (node (lf 1409359877) (lf 139101174472891) (lf 1876069) (lf 85771570872336)) (node (lf 14161207443) (lf 118210990497927) (lf 69826572574823) (lf 15436611686)) (node (lf 303139) (lf 62128917192783) (lf 16443416757) (lf 303139)) (node (lf 16040468655) (lf 1794139) (lf 3162391) (lf 16040468655))) (node (node (lf 2617434119) (lf 17114325179) (lf 495453140528414758) (lf 125354795368476)) (node (lf 46732801122309) (lf 7969930299079227113608) (lf 140203773452463) (lf 126457259802696)) (node (lf 125906229436549) (lf 132505178579145) (lf 16980598971) (lf 125906229436549)) (node (lf 3557187603) (lf 16980385997) (lf 3326247) (lf 3557187603))) (node (node (lf 92918464454791) (lf 55531042054213) (lf 66527500738633) (lf 1572899)) (node (lf 14429642887) (lf 5436448837) (lf 1153054011731837104) (lf 126459138850916)) (node (lf 483375) (lf 14698586323) (lf 69826371108926) (lf 483375)) (node (lf 9002857884217955877012) (lf 69825498701855) (lf 3350935) (lf 9002857884217955877012))) (node (node (lf 44531361882121) (lf 7822338331541218279556) (lf 68726792429645) (lf 15436415078)) (node (lf 1318945) (lf 7449731143) (lf 2007219) (lf 1318945)) (node (lf 15906250925) (lf 1761367) (lf 141304224555201) (lf 15906250925)) (node (lf 16845873339) (lf 53332689952801) (lf 3277139) (lf 16845873339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3aa378c2890701 0x14c42ae46f38172 0x152c275836c8deb 0x8dc11e816a8def) (w 0x1be6275855c846f 0x75237dc3d9070d 0xfec1c546fd8172 0x13ec21c46ff8a46)) (q (w 0x16bc09944338866 0x10e600385850b0e 0x158a27dc49f0ab5 0x3ba380c5050a12) (w 0x13cc1c1470380b6 0x1c1e1a8836e8e0b 0x153a384c523071d 0x14141c9470b8a62))) (q (q (w 0xfcc14b838d871a 0x31c13a837c8727 0x1bee06b86fa8e1b 0x17c2387c4170879) (w 0x13bc1c047118c3a 0x1c56277842c8e27 0xa74293814b0895 0x1a6433786950d3e)) (q (w 0x1c6614e83908e2f 0x156238dc5310ab1 0x1c7e1c0871d89d6 0x1552390c5310ab5) (w 0x164c2d247238a76 0x172430185f68b27 0x1c7a2d2c161059e 0x6a180c301060a)))) (q (q (q (w 0x165c2e54305853e 0x13c421645cb82c2 0x168630c85a08e3f 0x169a392c49f0abd) (w 0x14a422645a78b2e 0x8fe11f816a8e4f 0x1572182c2530609 0x13cc1b847298a6e)) (q (w 0x17262e481608e57 0x6a396c2ef09b9 0x153a323c6470c9a 0xea4289464d842e) (w 0xc6402982c68e5f 0x1cce13984348e63 0x75239ac5450a25 0xcac203473789e6))) (q (q (w 0x1cee29d85628e73 0x171439ec6190b15 0x60c24c473f800e 0x5aa3a0c42f086a) (w 0x17ca114c2210452 0x1cf616780070e7a 0xe023a1c4e90855 0x124c217474587ae)) (q (w 0x6860d0807a8927 0x28a2cac5970b29 0x13bc21445978386 0x714289474786da) (w 0x1d2e298854a8e93 0x1a523a6c1070809 0xdca3a7c69d04be 0x82c123475184be))))) (q (q (q (q (w 0x1d5619584088ea7 0x137c184849105b5 0x13723abc25309ca 0x137424d84e502fe) (w 0x1d662a1816a8937 0x18c23adc0cf01dd 0xc6420446318166 0x16342c580068ebb)) (q (w 0x1636279836e8b17 0x7c4337475f83ae 0x1d8e23a854a8ec3 0x3aa39ac3630e69) (w 0xb8c2a54765819e 0x5260a4816a8ecf 0xdca39fc73f02c1 0xcac15947698172))) (q (q (w 0x17162e281608ed7 0x1db61b784eb0a95 0xb3a3b7c4e90851 0x13ac2a745f38be6) (w 0x192a3b9c36d0ee3 0x97c3b44775820e 0x97c22e82b28eef 0x1dee12c83728ef3)) (q (w 0x19223bec72b03ad 0x2e40eb477f87be 0x18c605c86308f03 0x19ba3c1c0710311) (w 0x16c31147858296 0x125624a84308f0f 0x15723c4c10d0c65 0x1614003478b89da)))) (q (q (q (w 0x41c32b45858b0e 0x1d8e29887628b0f 0x1d623c6c3d10809 0x14ec2b2475988e2) (w 0x1e4602c80f08f1f 0x3c23c9c27d0869 0x13b42a74795816a 0x41c324479783aa)) (q (w 0x1e6e05480ea8f33 0x144a3cec35d071d 0x1532102c207040a 0x1802103c47d042a) (w 0xdc2300c2cf0e22 0xbbc218471189d6 0xd741be479f886a 0x1e8e278842a8f43))) (q (q (w 0xbae27282eb09bd 0x1e961c284ef0879 0x3823d3c49f0ab1 0xe2a070c00b0012) (w 0xfbc1c547a987e6 0xd941c847ab86c6 0x159a3d6c52b01ba 0x1ebe295823b07ea)) (q (w 0x87610e822502d5 0x10fa3d8c74f06e1 0xc4426347b3882e 0x12a425585a48f6b) (w 0x1ee627784408f6f 0x10fa3ddc41b0891 0xfcc2094145828a 0x11d42a647bd8672)))))) (q (q (q (q (q (w 0x1f0614483868f7f 0x1eba3cec3970f39 0x121c2aa47af8af2 0x1f161f486f48f87) (w 0x10d23e3c0490895 0xd1c27247c9805a 0x1de17980768f97 0xe32179c595000d)) (q (w 0x90411f459587ea 0x90615082c4847f 0x133a3e6c3f50e11 0x7fc28947cf893e) (w 0x1f4e1a5808c8fa3 0xa243eac4170881 0x1f663ac85648faf 0x1f6e244826f085d))) (q (q (w 0x5aa3eec19f0eb1 0x8b210fc227043e 0x10c2116c16302d2 0x12e43ac47df82fe) (w 0x15aa3f0c56b0ace 0x6822b4c5690a02 0x11c42a3404b8096 0x11c623684c88343)) (q (w 0x1312156c2530559 0x94c15544c588da 0x107612b841c8557 0xda2154c2530551) (w 0x944140436984aa 0x9fe128827e8503 0x54a1c9c39b0725 0x11b42634153824e)))) (q (q (q (w 0x11ae2358498898f 0x50a0a0c1250281 0x11b43da4143824a 0x1216231848488db) (w 0x1202241c4630905 0x4840a3448188c6 0x51e126835a8243 0xa4a135c24904d5)) (q (w 0x92c14a42938496 0x4c608f8130852b 0x9a21adc465095d 0x119425642698492) (w 0x106623384188933 0x1cca099c11f0265 0x145424a44ad8a36 0x12be28d8792892b))) (q (q (w 0x1d5a264c4530fad 0xf9c180416782ce 0x151e23287b68603 0x1a08fc11f0871) (w 0x162400344398b22 0x1e2c780068ad7 0x5822c4c5c102c1 0x171c0b0458f8b86)) (q (w 0x16462f782ce82c3 0xb3a2e0c5f1059d 0x17dc16745c38bea 0xb3e2fc82ce8b8f) (w 0x51a2f7c5ff028d 0x182420c41478bfa 0x106630384188be3 0x17a22cfc61b0b3d))))) (q (q (q (q (w 0x186c2c445e98c36 0x164630d85908b13 0x10620a3c61b028d 0x18742d844198c36) (w 0x15ae30e856a8b63 0x17022c7c61d0b1d 0x18642d945c18c3a 0x16ee30c85ba8b67)) (q (w 0x17b22f1c6190bc5 0x185400345ed8c32 0x58630a8160800f 0x16722e1c6150b85) (w 0x180c2f2459d8c06 0x10e630184388bcb 0x16da2e3c6030b8d 0x177c2df45b78bbe))) (q (q (w 0x166e2ef859a8b7f 0x6a2eac5df0ba9 0x95400d42d585aa 0x946128801a84ab) (w 0x6a129c2530035 0xb4c00d425784ae 0xb6616c801a85a7 0x6a2efc6730035)) (q (w 0x1a4c00d45f58d5e 0x17e6358801a8bef 0x6a2fec6b30035 0x6416d401b8c6a) (w 0x17fe33182da8033 0xb6a007c00f05b5 0x19ac2ff4015802a 0x1076094841c85b7)))) (q (q (q (w 0x17c212bc12904ad 0x48c20c45f18246 0x106632e85de8247 0x17da2efc6650be9) (w 0x199c2fc45f58cc2 0x17e633485fc8bef 0x1cfa00dc62d0035 0xb1a2fec1bf037a)) (q (w 0x112a2ffc34704e6 0x181e0a586038a52 0xe1c1ac828b0b15 0x52c22446098706) (w 0xd541a9873c8c2b 0x186e05983728c33 0x75230ec32b0571 0x14ec2b3462d8e56))) (q (q (w 0x198e1e987288c6b 0x199618f8329059d 0x1012333c4770999 0x1194267466b87aa) (w 0x1c2d1467388c6 0x1834242400781b6 0xf4c20245a38b8e 0x1abe29186348d27)) (q (w 0x3aa358c42509e9 0x1bfa359c0ab01a2 0x29c21c4729852e 0x1cf624f843c8e67) (w 0x3c00a80190be9 0x1d5e21384d28e7f 0x10223c9c5730c69 0x8bc2ae47b58652))))))) (q (q (q (q (q (q (w 0x1f5e23a84288f6f 0x8443f1c5350a9d 0x1c3628f870c8fcb 0x1f9e0c781910ab5) (w 0x1fa6126824906d9 0x1fae0c781910abd 0x118c2c8860b0905 0x149c14e838a8907)) (q (w 0xd741cc838e8fdb 0x1fc62b7873a8fdf 0x11022eac5d5059d 0x105c21547f38082) (w 0xdcc13286188feb 0x1fca132c7e906de 0x12c427247e9807e 0x1fde119855a8fe7))) (q (q (w 0x11a623484650ab1 0x1fe62b785730d49 0x1fe4355857d0dd9 0x1aa42bb86ee8ff3) (w 0x1fa2375c7f90dd6 0xbec2ac47f9882e 0x13d23fdc3db080e 0x1dbc2a644238846)) (q (w 0x1ffe01a82508ffb 0x20061ae83990e31 0x1cfa3ffc1250ffd 0xb843a3473f8d46) (w 0x184c24c480385be 0x201e29c855a900b 0x20261be82ed0799 0x1bda405c01904a5)))) (q (q (q (w 0x1202406c2df05c2 0xe52306c5c70c1a 0x11220f3c56d03ce 0x53c224480f8962) (w 0x542fb4811896a 0x1b463688019001e 0x14ac14f80df0721 0x20561ae83949027)) (q (w 0x1f8240bc35306d9 0x1f6240cc577046e 0x15dc0da81b1046e 0x206e13182b48fb3) (w 0x1fb61cc835d0fd9 0x155240ec29d0589 0xbe420245558a7e 0xf6c1e985c6903f))) (q (q (w 0xf6c1e985f29043 0x6d40d8816a9047 0x33c1418394904b 0xe54286844a904f) (w 0x20ae23a87469053 0x202e14b829f1015 0x1c32416c0c304a5 0x14cc2a5482f86ba)) (q (w 0x1076237841c9063 0x11be162802d0579 0xdf2140c2810579 0x69426248338186) (w 0x20de357873b106b 0x68227dc53109f5 0x37c1c648398752 0xdec0ef438d853e))))) (q (q (q (q (w 0x20ee059836e86f7 0x11fe12e847f0851 0x20f615980570529 0xae241fc2870565) (w 0x14cc2a7483d907a 0x207e40f84089083 0x210e17d82f70879 0x17e02f80630be9)) (q (w 0x101a031c61106b5 0xfe41c545f587ba 0x99c05b8372908b 0x21261ec8648908f) (w 0x1c6a425c3350825 0xc3c156484d893e 0x148425887d8909f 0x214612f82b48fb3))) (q (q (w 0x1a123e3c0470f8d 0x1e3a429c67d08b6 0xf6420248558ae6 0x1284143843c90af) (w 0x19d422c867e90b3 0x19fc22a868490b7 0x1ee63dc86f090bb 0x217e245813d0861)) (q (w 0x186a430c4610d09 0x364179461b84be 0x17cc167860901a6 0xc06180830690c7) (w 0x54a183c5b30be5 0xd1c27341538332 0xe6c1a384128333 0x219e1d0836e90cb)))) (q (q (q (w 0x92412680b906e1 0x21ae20d851290d3 0x434436c0b101d5 0x92c230876a90df) (w 0x21a4356476b8492 0x21ce14c844690e3 0x158a43ac521097a 0xe1243bc5210962)) (q (w 0x15a243cc24d0496 0x21f625b887b87ee 0x1c6243fc1830281 0x9cc1be47198a4e) (w 0x123423782809103 0xa060cc83470736 0x104a441c5b30265 0xc3c1c848858676))) (q (q (w 0x127421e4887871e 0xe2c027838e9113 0x223613f84349117 0x20d62b188350acd) (w 0x1552440c51b1101 0x66c2714555890e 0x22461b08880911f 0x224e124824b0569)) (q (w 0x15a23e1c5150f85 0x1132185c30b061a 0x232226c527053a 0x1022039c34500e6) (w 0xaf21a2c0f10e62 0x1cc614b833704e6 0xe2a44ac12b0865 0xd8c1c742ab8556)))))) (q (q (q (q (q (w 0x2266286842e912f 0x143421a887f085d 0xd1c16344fd89fa 0x226e29581e890ff) (w 0x1cf244ec19506b5 0x10f239ec24f0496 0x7bc338489f88b2 0x19415f48a18d22)) (q (w 0x228e0cf84c680cb 0xb1c18880490559 0x148422348a5857a 0x20062938800914f) (w 0x5023a4c5290e91 0x6540904035806a 0x181a454c43d0882 0x11ec2a548ab8836))) (q (q (w 0x115e22b8858915b 0x75242cc10110d9 0xd8c42245fd8bfa 0x8542a748458a46) (w 0x22c606b8382915f 0x171224bc497086d 0x5dc2a848839106 0x20ba459c21503a6)) (q (w 0x53c3dd482f8732 0x22d638e83828f77 0x220245bc13d0929 0x1e3a45cc35d0732) (w 0xaca45dc4b10a42 0x170c2f748bd85c6 0x17be14185948b87 0x3c245fc2ef04fd)))) (q (q (q (w 0xc4415448c18216 0x7bc32d48c38892 0x41c42b465b8cbe 0x215e25c821e8cbf) (w 0x101a3ddc5290f75 0x139a462c3d10632 0x17c2463c48d0682 0x93c09145f1849e)) (q (w 0x22ee2b788ba8247 0x1f522ffc39d0bfd 0x11443fc47d588a2 0x155628a85548ff3) (w 0x1fd2398c3990e61 0x118c2d147f588a2 0x20de29188368b47 0x79a22dc45b0fad))) (q (q (w 0x15ec14041e78a46 0x32c00580cc8503 0x196c05787328197 0x33609781d6815f) (w 0x18ca399c5710e75 0x34c1c248c98786 0x10f2465c28906b2 0x233e20b88cd8512)) (q (w 0x234629d85250a25 0x482469c4ef06dd 0xa241c248d58076 0x97423b842891af) (w 0x31c416442989de 0x148c1b18394818f 0xf7c1ec86d4905b 0x194c1eb865891b3))))) (q (q (q (q (w 0x1d0c3df48d991b2 0x1884087862a8e87 0x40c084861e821f 0xe842004109821e) (w 0x6340ca84d0821f 0x149c14e87aa8c43 0x19613a80648f7f 0x236e06b83e91169)) (q (w 0xf8e06b83e30705 0x3a37ec1bd0df9 0x151a19dc3430676 0x196c2c243438cb6) (w 0x15ae32d856a8a8f 0xbca2c2c65b0c31 0x196c2c542f38cb6 0x10e632d84388b17))) (q (q (w 0x172a2e4c65b0b91 0x196c2e245cb8cb6 0x162632d85888b8b 0x5822c7c65b0b1d) (w 0x196c30441618cb6 0x99632d82648c13 0x1692003c65b000d 0x196c43145a58cb6)) (q (w 0x17f632d85fc8c33 0x185232dc65b1105 0x5ec27046158836 0x151c2cc48638306) (w 0x16ec090459980ba 0x542fc48838b8a 0x1b6636c8019001e 0x91a46ec2f3059d)))) (q (q (q (w 0x3741c74115822a 0x139a1c7c3650a56 0x215c42a48df890e 0x414085862a90ab) (w 0x526093814890af 0x74c0ea8025023d 0x6140bf8246823f 0x14c40ea868e82ff)) (q (w 0x1332347c54f09da 0x2386252855905f2 0x112a471c0d701d5 0x536293814d054e) (w 0x15b2472c0bd0f2d 0xfa445848e7847e 0x23a629486149163 0x3b2475c10501dd))) (q (q (w 0x1dec21948ed8172 0x23be23e85a48ef7 0x1022341c1ef0d05 0x3f407548f18222) (w 0x10c401a842e81fb 0x1a0e34186a2806b 0x1a8e0ba81790855 0x1ee2479c6f90de1)) (q (w 0x128c2d247b98512 0x23d6298854c8947 0x16f247bc34f06dd 0x100247cc8a90872) (w 0x169247dc32b07ae 0xdc247ec47908ee 0x2a446e437184be 0x23fe0de81d291bb)))))))) (q (q (q (q (q (q (q (w 0x24061ed84a90ab1 0xa241ab83e10701 0x182e2c4860a87c3 0x1022481c1bf000d) (w 0x3641794905864a 0x83c2a640d381a6 0x5c42d245358a6a 0x105c12f845a920f)) (q (w 0x13440b984cc9213 0xa2e145858a9217 0x10fa486c4e9087d 0x134a487c193032e) (w 0x97c38a491182f2 0xc0c17c84d08e2b 0x18d62b886349227 0x34c17982910709))) (q (q (w 0x245617f871a870b 0x245e1d883c10e7d 0x106248cc4cd0dd1 0x7ac337491b827e) (w 0x86c0b085d8923b 0x176605c836e82c3 0x247648e83510cda 0x17c248fc3470579)) (q (w 0x54422545f18b6e 0x1ede29c87b69243 0x248e29c81f70ab9 0x8fa492c52503d1) (w 0x249e341823b0cc2 0x232434d4925924a 0x23fe10788fe9193 0x24a62bd857d0d35)))) (q (q (q (w 0x199416782e309a5 0x24b617185a29257 0x1e4e292823b0f25 0x106c407492f8d3a) (w 0x8ec2b3480f8a42 0x106c21749318a4a 0x8de34182369267 0x1d020b5c68302d5)) (q (w 0x1a0c10e47418d06 0x126e341849a843b 0x87a11fc683047d 0x1a0c114421f8d06) (w 0x3e341800e8453 0x6200ac6830029 0x1a0c40c40198d06 0x209634188249033))) (q (q (w 0x202a3ecc6830fb1 0x1a0c19d480b8d06 0x239e34188e68677 0x21520a4c6830291) (w 0x7b448e46838d06 0x7bc2ec868c90ab 0xd461a8891d10aa 0x1f822ecc48b046d)) (q (w 0x10623f0c525124e 0x18ca42ac00f0032 0x1fa4454483b9076 0x247620b842c8fd3) (w 0x5aa49ac41508b5 0x216249bc1af0366 0x7bc325493981ae 0x24f63c9864a9277))))) (q (q (q (q (w 0x22a249fc8ab0d3d 0x7bc3454941882e 0x1a2c0f786aa9287 0x7b40f7868c928b) (w 0x16e62dc8940928f 0x6a1dbc3b70e7d 0x6e0078019002a 0x5aa42ac01510a9)) (q (w 0x38c2024941846a 0x6dc45287ca81c7 0x2526104816a8f97 0xbca4a0c2391281) (w 0x156a4a5c0ab016e 0x11b430a494d894e 0x74a30ac5291156 0x129c267494f82ee))) (q (q (w 0x7540ba813292a3 0x1a824aac1d712a7 0x112a4abc68103de 0x9c415f48c39186) (w 0x4dc24a4271867a 0x12d625a8448892b 0x9fa25dc4bb09c5 0xcc45f495985da)) (q (w 0x23ba45fc4350862 0xf0400c48ef88f6 0x1484399495b8762 0x9bc2194733897a) (w 0x1f7c0ad495d8912 0x16d409947df826e 0x18b6013862c92bf 0x13de27b85030869)))) (q (q (q (w 0x192a240c60b0901 0xcfc273460b8cbe 0x258e29b87a692c3 0x7dc0bac17502c1) (w 0xede1e583b692cb 0x192406b810701d5 0x7ce0f9876092cf 0x123e45d848f047d)) (q (w 0x9de13b813f0869 0x10ba45dc4bf0891 0x7bc343495992b2 0x237e1a388de92d3) (w 0x19724b5c1ef0c91 0x1554412496d83de 0x5ac0a488ba92df 0x9bc24948bb8a42))) (q (q (w 0x21ce25988728927 0xd601a817b0861 0x8aa0bdc31f0b45 0x12fc3dd422b83fa) (w 0x128625084a292e3 0x28605083ab06d1 0x8260e287490412 0x20b21d5c39b0f7d)) (q (w 0x117421444a387f2 0x1d262bd88c68853 0x237a13bc51d04ed 0x14a4408457b8af6) (w 0x161612685848f7f 0x1f3a1f1c35707c5 0x149447347cf88aa 0x20a629388289023)))))) (q (q (q (q (q (w 0x23f2416c46311dd 0x119425048c788c6 0xa062bd82808943 0x233a124c2491255) (w 0x85c472445388a6 0x92633982488af7 0x7a2339c05b01e1 0x133a280c5010a16)) (q (w 0xcd400748cf82f2 0xbc439148df867a 0x239e059862e91cb 0x23be33a845f0cf9) (w 0x22ea430c8610ce9 0x18fa0b3c93702ce 0x114435f48fd88a2 0x116436f46bf88be))) (q (q (w 0x95a35ec6bf0d7a 0x1afe00a8019001e 0x143e28781c51175 0x101a36fc1a50c29) (w 0xd4433b44078562 0x24ae0df81d69177 0x24de1d983c510a9 0x12b2471c8e30c91)) (q (w 0x259c33d49738836 0x5dc0b784d292cf 0x22ec1dd896692eb 0x66e0cd816a92cf) (w 0xf241d983c50035 0x25e6305869a92ef 0x25ee1dd83c30c71 0x181e12b82530c0d)))) (q (q (q (w 0x1a5a36fc6df11d1 0x25e64bc83510776 0x25f610682130b91 0x25fe0ec812d0bf9) (w 0x4bc06682630e3d 0x259c0f7897884c7 0x259e011842c8e3f 0x7524bcc1c503d1)) (q (w 0x11842664981837a 0x2616058862e9307 0xb6c00a801904a1 0x21e213ec27d04f2) (w 0xe02449c89301ca 0x2012125c24b049a 0xe1c45a860905fe 0xe060f7867685ff))) (q (q (w 0x18ba304c1ef0cf5 0x3a415c480583de 0x17862f0826a930f 0x19b24c4c2df0569) (w 0x65c37c498b83de 0xbfe17f88b50706 0x2c41e483bb0c79 0x25ec36343838e3e)) (q (w 0x1c7c05883510706 0x1be61e486448707 0x18aa45ac1070cb1 0xe0c1e480b10cbe) (w 0x197c328471f8e3e 0xe0e1c183510e3e 0xb9e173830d0029 0x121c13988991101))))) (q (q (q (q (w 0x2ec066471f8a2e 0xdee1bd84369133 0x89e11382370d05 0x21da11bc4f30de1) (w 0xf1436c443787e2 0x8f443d46838766 0x1bc60858702847b 0x32211ec4c30479)) (q (w 0xb6c12a44c38132 0x1cce1fb873292f7 0x19224c6c26d0db1 0x2646202898f8206) (w 0x18bc4c788490809 0x7ac33648498792 0x264e32f8648931f 0x12662ac81970931))) (q (q (w 0x1a122d6c58b0b59 0x98a4cac66f0afa 0x8c42af40bb8176 0x265e0f6868c84c7) (w 0x1b8e23284530dc5 0x246623184651231 0x13242e0819500c5 0x9aa031c6e308a6)) (q (w 0xace15b82b30046 0x259a160c2730581 0x24f2229c795025e 0xdfc46c83d907a2) (w 0x24ec42444c9880a 0x1a72264c4c9020e 0x1a52371c69f08a2 0x1a52424c69d08be)))) (q (q (q (w 0x182a46cc69f08b2 0x132433d460b83de 0x34c2f3493b8776 0xb1c02482bc81a7) (w 0x259e0f7869a927b 0x13261dd84c91276 0x24ee19b833f001d 0x23e240dc0591035)) (q (w 0x1ad247cc2891196 0x40407746b58e7a 0x259c33d499981ae 0x2bc3c884389337) (w 0x1e460ee815a815f 0x1a1a0cfc19f02b5 0xc44262499d8ec2 0x14041ca81a3088a))) (q (q (w 0x14942b385690a12 0x117412f882a8347 0xfd41cd838a88bb 0x1ba41958918898b) (w 0x1ba60f185668a03 0x20ae1ae83970715 0xe5207ec0fb01f9 0x119444f434f869e)) (q (w 0x1cdc1b7446788ce 0x210c17c87128e6f 0x15c62b888368e27 0x3c241bc97d0bf9) (w 0x132434c489f8172 0x209c15b49198d2e 0x354179482781de 0x19e24bec2cf01a2))))))) (q (q (q (q (q (q (w 0x164481499f83de 0x3ac07881d50072 0x26861c086969207 0x268e32581050c49) (w 0x24c24d2c4c90ced 0xa5c1c549a787e2 0x7bc1dd86769353 0x26b61a886789357)) (q (w 0x26a24d7c1ef1356 0x9524d4c3f30736 0x26a41c6838f08de 0x14ac1cd8335052e) (w 0x186c33e438d87e6 0x7bc4d5862f0cea 0x7bc4c749b18786 0x26d6118894c9367))) (q (q (w 0x7542d982130265 0x96c27983530be6 0x1d7c1b9836f04c2 0x18bc33a867105ea) (w 0x107c4ab83af10aa 0x7ac1e18631077e 0x26cc4d581ef1362 0x26de47b89a89363)) (q (w 0x7ac31883bf10aa 0x26bc29581ef075e 0x26ae08c89ab1362 0x21541cd83f31095) (w 0xebc2bf89ab077e 0x15fe4d789b103de 0x2212425c9ad0ced 0x148c262488587e6)))) (q (q (q (w 0x26ae31880ea898b 0x26b61ed84a50abd 0x26be25e82a3114d 0x26c606f80dd04a1) (w 0x7e077801f01d5 0x18d629183f50c69 0x3ac078803904c9 0xb40ad4847908e)) (q (w 0x16124dcc13b086a 0xdcc1b780390046 0x11024ddc0eb01e2 0x1fe4077803b007a) (w 0x26fe1a88698937b 0x12162e5860f0909 0x1b1a307c3290ccd 0x112a333c3510992))) (q (q (w 0x230a4e0c1270252 0x4e09481270026 0x1542300c60107d9 0x210c41f48c3884e) (w 0x14ec2b787c2907f 0x271617e85a49387 0x2b44e3c35506dd 0x4a409284ac815b)) (q (w 0x1dc63b8836e9393 0x4a609481250f3d 0x6b23cfc1ef0831 0x1bda4e5c58f0b9e) (w 0x9a237bc25b08f6 0x25b433049cd8bce 0x4bc3d180cc939f 0x27461fa879c8f47))))) (q (q (q (q (w 0xafa0f6c1ed0831 0x1692462c38b118a 0x2dc21c49d388ae 0x1e7c39f40ab8156) (w 0x273c16a82d305b2 0x275608386f28f3f 0x275e1ef81070e71 0x33c07780531189)) (q (w 0x2c43cb43918722 0x59c45348c5842e 0x12c428385410a86 0x1c6a0b3c57510ee) (w 0x15aa453c913094a 0x1c541b649d98152 0x16402b88f886db 0x23e613984fc8e2b))) (q (q (w 0x22024edc489085d 0x14ac4d448f991f2 0x1e76295879c93bb 0x1bb419588b50811) (w 0xf1c1da800e8ddb 0x149c15187a8916b 0x20ce28f88328f53 0x277e058821703b1)) (q (w 0x1542419c3611065 0x9aa23ec21908fa 0xfbc44b426b85be 0x278614e891e912f) (w 0x5be0b8816f03b1 0x26e018809b04a5 0x2582406c80d0811 0x43407849618922)))) (q (q (q (w 0xb4416b83cc93c7 0x202c14b800e93cb 0x69e0d3807a9017 0x17b42e0882312c5) (w 0x2406448238bd6 0x152e416854a92c7 0x14c43008231045e 0x13740d8847093cf)) (q (w 0xf5c37a49e989ce 0x27b614184a293d7 0x25e24f7c8430805 0x25ba11ac52b046a) (w 0x24ca0d8c1b1043e 0xc5c0d3421f8912 0x16402b858a834f 0x10061ef8400862f))) (q (q (w 0x1bfa43bc57710ed 0xc2618683090e02 0x1d320d8c57d0361 0xa0c21e430d87be) (w 0x10e02188828afb 0x1a322b8c3f50ae1 0x148c3f8468d9316 0x1dbe3b7855c8e9b)) (q (w 0x1d3208ac1bb0229 0x15723a6c4b707f6 0x106c0a644998932 0xe8404885c2829b) (w 0x170e29188188123 0xb06030829b0581 0x258a1eac3d50b49 0x44438147f18022)))))) (q (q (q (q (q (w 0x258e2a088348e07 0x17cc18dc31b0be9 0x25be06880d50b16 0x131a4bcc3170be5) (w 0x26c4400498b834a 0x106c24a480184ea 0x276605a89d8892b 0x66a17bc2f70e25)) (q (w 0x18ea0bec1fd02fa 0x10ec031419b8162 0x1c4e011826880c7 0x27c606880d50b15) (w 0x1ab635b84c90d59 0x1ade29482a11241 0x1122397c3670e5d 0x8240f0823f1316))) (q (q (w 0x7942cb49f38a52 0x1eec0d281e883cb 0x27ca0d2c529029e 0x7f400c82a90fb6) (w 0x14a430181e90622 0x4428e81c10836 0xd842848165002e 0x7f61b3809f06ca)) (q (w 0x165e23588730031 0x10d421882ef04fe 0x14a4104822103b6 0x594005851d0836) (w 0xd9c1b283610a12 0x7840fe84488017 0x2e20d85290016 0x37400c87db0551)))) (q (q (q (w 0x11240f4831108da 0x80c2a280110c06 0x70400585130eb2 0x5c28e85290836) (w 0x165a0edc16502d2 0x22fc21a843105de 0x76c0f280c303ba 0x144c102853f0a8a)) (q (w 0x106c29481650016 0x682005c51d0382 0x620b2c2d710ea 0x22fc28981650752) (w 0x6140ef80c3013a 0x22dc21a843105de 0x14a40a7816b027a 0x5c28e81c10836))) (q (q (w 0x122c4c541658016 0x5ac0ee85610862 0x2740d281e90a26 0x5c28e81c10132) (w 0x112430183110016 0x276294841b02ca 0x4f4218818503bd 0x14f400c41858a3a)) (q (w 0xaa428988390926 0x25c40d280dd013e 0xc4404e818502d6 0x2c0b286030892) (w 0x106c2948011002e 0x1f42005c51d0382 0xb5c0ef816b06d2 0x10c415488bf0916))))) (q (q (q (q (w 0x1474004813f04ee 0x131c24389588023 0x112402782a5034a 0x14a435b81510c06) (w 0x5e20d851d0382 0x5c2ef83510bed 0x8a40ef40178016 0x9dc07088bf034a)) (q (w 0x70420d8017027e 0x5aa00bc9cf0a3a 0x6140ef846b0442 0x10d421888bf04f6) (w 0x94c09f82770022 0x111c3dd812702a2 0x70420d85290892 0x2522008c00b0a3a))) (q (q (w 0x12fc11f80a10452 0x22dc00b88d10a76 0x4428e81c10836 0x22fc35b8250802f) (w 0x4f40c284350066 0x2c28e81c10836 0x144c1d38368813b 0x180c02781e90406)) (q (w 0x70420d852902a2 0x106204fc00b0a3a 0x2c04f80a18c0e 0x3a04fc09d02d6) (w 0x7fc2598513074e 0x22fc13d81df08d6 0x4fc13b84350862 0x106c294816b013e)))) (q (q (q (w 0x5c008851d0382 0x9dc1544017813a 0x694301804f04a6 0x106c00b814f0982) (w 0x273c008800b0382 0x4e4e480128023 0x5200bc51d10bd 0x144c1af827d13b6)) (q (w 0xaa402781e90406 0x5ac28e81c1088a 0x4c20d87bf002e 0x5e25985290022) (w 0x27e21a84af04a1 0x27c09f88ab0831 0x2c00b844b02a2 0x44009841b0a3a))) (q (q (w 0x4fc04f40178a52 0x1124223815104a6 0x4c005851d0836 0x1e7a070c5290022) (w 0x147404fc09f027e 0x6141ba8434824f 0x158411f8513027a 0x13c0d281e908da)) (q (w 0x106c09381510c06 0x4c005851d0382 0x13e07085290022 0x5c35b82770141) (w 0x4400980e1009e 0x46005841b0a52 0x147420d800b013d 0x4c00681ec8027))))))))) (q (q (q (q (q (q (q (q (w 0xa9c49040138016 0x12cc23540178a52 0x77c218800f0442 0x94401987ff04f6) (w 0x10d2019c51d0836 0x5ac39a80331236 0x111c4e0814f013a 0x704294844b1156)) (q (w 0x5c009800b0a3a 0x11aa019c41b0022 0x144c0a784b50aa6 0x3c39a836302d6) (w 0x10c445f827b03be 0x274129813f086a 0x2c28e81c10a52 0xa7420d80170026))) (q (q (w 0x2e00880330546 0x3409281291119 0x4c019829d0016 0x147420d8011002e) (w 0x147409e84968017 0x4e13e842e8023 0x4a00bc8610d0d 0xed43f840138a36)) (q (w 0x2152019c35f06fa 0xb1a027c3ad0772 0x221204ec26d067e 0x2c4460409f8236) (w 0x1a940b3866e8143 0x1c3a070c6610d36 0x21aa093c7d5113a 0x148c4e841298a36)))) (q (q (q (w 0x13a4444856c827f 0xb8445e414f8a5e 0x65c38d41518e96 0xeec34141658dea) (w 0x6862bc823c830b 0x269a04dc1250135 0xe6c4f041258a82 0x76e1fd83088383)) (q (w 0x12120eec45f10a1 0x97c1b641df88c6 0x79628e837a83c3 0x23aa0f6c0a91255) (w 0x11444de41fd80b6 0x21c0ce807a83ff 0x1164372407b811a 0x114437040878d86))) (q (q (w 0x2c336408d8dca 0x80e05c875e833b 0x87a102c02b00d5 0x150421b420984de) (w 0x1cb424d421f8aea 0x18dc22c86408443 0x9ee007879e847b 0x1a5a13ec82d0e95)) (q (w 0xfd4445427f937e 0xbf448a42a58a46 0xbec17c871a8553 0xbe64d2868885df) (w 0x65e0c981970885 0x9ae15b826b0569 0xada17dc5770fe5 0x184c2e083171312))))) (q (q (q (q (w 0x233217ec35b0c22 0x13a4299847b0942 0x12b2184c54f0aa2 0xd8e28684fd0056) (w 0x3c407780d51295 0x1acc16785f3062e 0x41c33589050636 0xda606b838686cf)) (q (w 0x1de41b88283069d 0x1de0c38076869f 0x258a0c3c0590571 0x5cc4e5436d85ae) (w 0x1f2a0b9c4cd09a2 0x88c3464371868e 0xfc41fb86d08447 0xdee3b385a486eb))) (q (q (w 0xc0c2d2894d0c19 0x7a21d3c6f50ab6 0x53430381c701ba 0xfe41b6414d8a52) (w 0x91c2ec84e686db 0x1f8a0ddc1bb0692 0xa6c15e43f1841e 0x10d640f88468537)) (q (w 0x26ea21bc1ef0d09 0x2e4202880d07ba 0x3743cf4445820e 0xfd43f0444781be) (w 0x11b614e846e88d7 0xd1c1c6847109c9 0xfcc41583ce890b 0x3c17884e28927)))) (q (q (q (w 0x90c1c9889708e2 0x14ac2c081e30472 0x78e1a3839b08da 0x121211cc21711e9) (w 0xe6c236800d0b02 0xf040074243868e 0x160408c83b10f7a 0x666178819888e3)) (q (w 0x1a3443689ab0c71 0x225c1d68485819e 0x14ac2c08199001e 0x91c07f839b08e2) (w 0x90c1cd8471045a 0x78c2c081eb0afe 0xb5c14b84928333 0x23b436441e385a2))) (q (q (w 0x90e47686ca845b 0x90c38582170c5d 0x9c41dc8053045a 0xfbc0678389001e) (w 0x20940a98413046a 0x240068199048a 0x7ac346846d03de 0xd1c1cd847103c6)) (q (w 0x362bf85810a56 0x3fc1dc84850f99 0x1ebc432800f0a12 0x78c00683f5024a) (w 0xe6c29581eb08e2 0x2582006c5810afe 0x7bc4254153836a 0x8b61dc800d0333)))))) (q (q (q (q (q (w 0x8ec092887d001d 0xeb400741258b02 0x90e14c891e846b 0xc44209824509c9) (w 0x241a38581109e 0xe7413a82350486 0x3bc42b861e846b 0x26ca121c0d71332)) (q (w 0x195c122c70b042e 0x14c121862b0cb2 0x18ec12286d48487 0xafc2bf82430da6) (w 0xef413a823500ca 0x6640928347073a 0x3621b800d045a 0x19623982591129))) (q (q (w 0xafc02989990c8d 0x6400d825104a6 0xef41a382db002a 0xe7448f401b873a) (w 0x4941398220824b 0x15fc2098315061e 0x4961ce83470b02 0x238c0f589850d19)) (q (w 0x4940f783bd01fe 0x6641d681990036 0x6e0068437133e 0x3744d882530579) (w 0x94415e412581be 0x225c40580150032 0x14ac1cd838d024a 0x4961a381ef0cba)))) (q (q (q (w 0x3743d688971015 0x6a110c52b0736 0x6e0068437024a 0xb441a382f113d1) (w 0x25b42c0815308d6 0x944023889a824b 0x70440e87ad0a22 0x2504092829d0e32)) (q (w 0xe6c1a3858102a6 0x374169404792da 0x11e4b6804701be 0x6c02383b90331) (w 0x19d2006c437001a 0x8e200dc00d03de 0x5dc0ec404788e6 0x54e10a88f5024b))) (q (q (w 0x66611782310b49 0x19220e0c30d0ca1 0x19ec0f7822d861a 0x7bc345801b03de) (w 0x90e33386cc846b 0xdba122c0db01d9 0xb8c38942518e3a 0x8ca138c7f5123a)) (q (w 0x2372119c58f0bba 0x2a408f4297816a 0x13b42a6411f83aa 0x11d43a142d183aa) (w 0x2e4383869885af 0x12cc151872685b7 0x1c9c17382c485e3 0x67c22442e78586))))) (q (q (q (q (w 0x21ea0a4c14902d6 0x230c16b419f897a 0x90216bc4750ffa 0x97c33b42418f8e) (w 0x237c237430f8cea 0xe2648b883a862b 0xa8615087c70585 0xb9a1c6c00f12f5)) (q (w 0x9ea022c045009a 0x256c1d8804d802a 0x64026427b8782 0xb9e29b8600809b) (w 0x10d21c6c0150719 0xf140264435821a 0x1004324446b8766 0xcf619e804c8803))) (q (q (w 0xc5a236c3670c95 0x1782237c0ef0152 0x253c2a644718b22 0x15fc3374485842a) (w 0x125e083867b0927 0x1a0433883670c91 0x1bfc188873a86cf 0xd7449b852307f6)) (q (w 0x126e2b984c90cf2 0x1112250c9f10f35 0x2152222c9b30d02 0xe641e383b50e52) (w 0x1924222867706ba 0x188c1128114888b 0xcb41e885770fc2 0x1d5420484050d0a)))) (q (q (q (w 0x19d411d865d020e 0x101208ac649088a 0x1e4c1e88649092e 0x264208ac1150d12) (w 0x26ca112c79307a2 0x18bc1128689118a 0x14241be4115822a 0x264c33c422589f2)) (q (w 0x4563458115065b 0xdf602c80b501d9 0x19ec34583f704f5 0xd433e4445822a) (w 0x8742398475048e 0x9ec05c81a10eda 0xef427c85070cee 0x7ac34684450ace))) (q (q (w 0x14942bf823b0d12 0x46434585790cba 0x19d201ac1150cf6 0x1f74123411983fa) (w 0x1dc433e820b0022 0x239c176861b0d1a 0x19dc1e786750c9a 0xe6c283852f0a82)) (q (w 0x15a42b38689072e 0xfd429186350826 0x45433d85790cba 0x4601a862f0d16) (w 0x233433e84150e81 0x67c267867f08ea 0xddc1bc867510c2 0x104c1ce83b9009e))))))) (q (q (q (q (q (q (w 0xbe42a486770996 0x13a0d0c68706a2 0xd4433b868b07ee 0xc22123c1150cf6) (w 0x68433f81a90ea6 0x218423e87e5033e 0xe74027849d0cea 0x19c412384130ad2)) (q (w 0x18bc265868b0af2 0xd4417c8677006a 0x45433d80110cf2 0x1a2c11d81f10d0e) (w 0x8ec3b281a28023 0x18bc26585790202 0x45433d83f5006a 0x19e447386490d16))) (q (q (w 0x4620cfc03506a2 0xc2c027411981ae 0x45433d85790476 0x1a2c0cf86770022) (w 0x45433d840d0023 0xb1c15082048343 0x25cc29081a38836 0x6a6429885d04e6)) (q (w 0x68e13981a312e5 0xaf4102c299009d 0x1ac49a8240848f 0x19f4123825904ea) (w 0x46c0d085210346 0x1a1c08a867b0022 0x19dc24d868903e2 0xb120d1c68b033e)))) (q (q (q (w 0x67c33b81a3040a 0x68e08a867b0342 0xafc20583110e01 0xeb4139888110aa) (w 0x86409842058772 0x81433e82d704e2 0xbcc21c85e70b6a 0x294053805300aa)) (q (w 0x24e44718999003e 0x188c07f867101ae 0x13a00fc2af0cee 0x7c33c852303c6) (w 0x1a1c0d481a30cfe 0x18bc265857903e2 0x4408d8649006a 0x1a240d081150cf6))) (q (q (w 0x1a2c0cf86770936 0x33c2f78678803f 0xcbc3788999056e 0x7c33a88610f0e) (w 0x132c34581f10d0e 0x188c32480350c5e 0x45433d80110236 0xe7408c8678803f)) (q (w 0x67c33b801f072e 0x44324811b0c46 0x13a008c1150cf6 0x19ec2bc823b10fa) (w 0x44342868b022a 0x7ac44f868c803f 0x19dc33a805b020a 0x5fc2734035803e))))) (q (q (q (q (w 0x170c0da85790476 0x19e41fa834b0cba 0x46c00f867706a2 0x1a1434581150cf6) (w 0x192401a86230022 0x45433d8011001a 0x36265800c8023 0x44006830d0cf5)) (q (w 0x7e2138372801b 0xe42006c00d0c91 0x197414e88010f32 0x1e9a01ac52b06ba) (w 0x1a1401a867f0efe 0x14c41968011001a 0xe6419640358022 0x1edc13e4035806a))) (q (q (w 0xfa41f184a7094a 0x34342867111b6 0x13a053c6490022 0x19e41ae852b1352) (w 0xd601a867b014e 0x1a1400884fb0cfd 0xd41dd8688814f 0x4561168010806b)) (q (w 0x134201ac0350cf6 0x192208cc4a70fd6 0x15fc33d41318462 0xcac200801082ff) (w 0x67e33d80350cea 0x19ba0d0c9f110b1 0x31434641a3806a 0x12e44478564818b)))) (q (q (q (w 0x6d60e1868c8353 0x70e25387e709a1 0xae20bbc1770f9d 0x3220f1c767064e) (w 0x30c34640c98396 0x7ae28c868c8187 0x1a320f8c51f0d19 0x4e434642058a3a)) (q (w 0x4f609e868c8273 0x50a0a0c1cb0281 0x8a434641438396 0x8b6386868c8453) (w 0x1a32123c1cb09f9 0x31c3464271905e 0x32e0e580ca818f 0x18c213ec1cb0d1d))) (q (q (w 0x9dc34642998396 0x7960f2868c84ef 0x130a115c1cb0455 0x20cc34642a18396) (w 0xce0e580328573 0x1a3216bc1cb0fe1 0x72c1b1400b8016 0x72e0e588f885db)) (q (w 0x33217cc7910d19 0x1df2133c2670e56 0x257a184c0230042 0xf940cc432d8b8e) (w 0x18b40ec419987d6 0x219c3004363817e 0xde602d80a086ef 0x20c40fb87e7120d)))))) (q (q (q (q (q (w 0x1c8447a88e1099e 0x279a1c8c531115a 0x1c9a1e7c3e507d6 0x12f4283850d03ce) (w 0x79e15183fb135e 0x205219ac3350679 0x160404f433d8a46 0xd741cc8728813f)) (q (w 0x102e21b86a48803 0xeb41ae89dd0099 0xfe42b1440d8772 0x192a21bc5230a82) (w 0x8c432b86550afe 0x1a743a787d6888b 0xee41d6873e88fb 0x125e1ae83970f52))) (q (q (w 0x245c354857b0c65 0x125c34b83bf0937 0x265c1f983ef0e7e 0x33c47643ef8cde) (w 0x13fc0a481a500a6 0x58c0b489b90276 0x1b7c30a88a3029a 0x149c20d800b11d2)) (q (w 0x1d3c3b4413b8296 0x4ec4a38149855e 0x1a5c2ab86610cde 0x251c337413b892e) (w 0x19bc49f8148829b 0x10ec09d82a3029a 0x1c5a09dc4970d2e 0xe6c1c581498a1a)))) (q (q (q (w 0xdfc09d8695053a 0x4ee1f785270876 0x1a5414e81490989 0x4ec355843b06fe) (w 0x150420886e88293 0x1bc03d833b0f56 0x37c07f81010c66 0x17e06e805f0c96)) (q (w 0x17c07580b9128d 0x1a5c29381fd0c4a 0x192c06783ef092e 0x1aa420a847c80bf) (w 0x17c25e8733089e 0x10ec3378785127e 0xabc24b86970a4e 0x7cc353814908c2))) (q (q (w 0x4ec35584470d4a 0xc742c2838880bf 0x7743bc80571006 0x125c34b86a10d3a) (w 0x740f986a708c2 0x216413d863281bb 0x1a940a480dd0016 0xa0c3258447019e)) (q (w 0x1f7a005c05f0546 0x143c12981370f92 0x17e20d84ff038e 0x126a06ec31d12f1) (w 0x198402f8925092a 0x10a406e405f928e 0xd3c0ee835506a6 0xa9c02f869d0f62))))) (q (q (q (q (w 0x1a440f388290506 0xabc1f785270d42 0x125c34b89470172 0x19bc3c281f30d4e) (w 0x4ec35581490016 0x4e4219400b8d4a 0x37649d82c680bf 0x37e3c7817d09bd)) (q (w 0xf3209cc99f0d31 0x424204413b85d2 0x121c00941498cf6 0x187a009c3cd0d7e) (w 0x284314416991e2 0x18f4050862682fb 0x14c462817c834b 0x4c1d981a502d2))) (q (q (w 0xba41a38349066e 0xb0c15e80530632 0x14a4094416984e6 0xd7c1d488810136) (w 0xab44b98209079a 0x146c1bf84c913ca 0x18aa04dc3fd02d2 0x6ec30f4129861a)) (q (w 0x15dc1a280ff0222 0x18cc10581290c8a 0x27244bb86430f2e 0x22e4052873104e6) (w 0xf141d9801282fb 0x4341a241bb8e62 0x22e4052817d038f 0x71c31d417d84e6)))) (q (q (q (w 0x9cc04d817d0336 0x5f61dd82428137 0x25cc0cdc12b13bd 0x1b6c31e89e5055a) (w 0x5f604d817d02d2 0x16040e3c9a301e1 0x1a40ab831109ca 0x29406481410032)) (q (w 0x10bc440802b0306 0x146c281850509ee 0xee41d6834704e6 0xdc2064c5ff00a6) (w 0xa403541578b02 0x104c176811b1102 0xd1c139884f02ae 0x94a08dc5810bfe))) (q (q (w 0x25cc439802b0032 0x50200cc9c90836 0x71a015c86302b2 0x13920a0c05300d2) (w 0x222042c413010a 0x1ac04284d9081e 0xac21980770282 0x27241298891014a)) (q (w 0x9cc1a388a5109e 0x6415683130236 0x17fc1d683b90192 0x220200cc16902fa) (w 0x9cc033802905da 0x5f42ff80190057 0x1b74023842e8033 0x146c3f787090a06)))))))) (q (q (q (q (q (q (q (w 0x11e206835d04e6 0xe941e6819b12b9 0x22e401582a1008e 0x103431e81bb0db6) (w 0x11a03bc09b0032 0x1b72023c8b90132 0x135426b84370472 0xb64018843308e6)) (q (w 0xb1c09d83a5008e 0x6ec36d863d00ee 0x26c00c88b9081a 0xf3200cc2731392) (w 0x143403087db0bfe 0xcc440871f0396 0x146c00c800905ae 0xcdc160400984e6))) (q (q (w 0xd841c6824704aa 0xa6a00cc2731392 0x1aa018c015066e 0xaf4256834902b2) (w 0x30412982570586 0xc44e480191102 0x9cc00483c7076a 0x6401580dc8033)) (q (w 0x261398009076a 0xe34018827705a9 0xf1c44083b50a1a 0x2415c89c9018a) (w 0xd1c009401984e6 0x94c16982d5057a 0x9cc00482b91392 0xcfc49e40138032)))) (q (q (q (w 0x1434116402b8062 0xac009403184ee 0x4e004803104e6 0xeb400c83190291) (w 0xc416c893d0692 0x9cc00482b91392 0x136c17c402b8026 0x124028802b00be)) (q (w 0x272401882d9127a 0x4c1af88810572 0x189a015c2730012 0x3c4019c8570212) (w 0x6401582c300a6 0xd7c44080a5075a 0x4c16c893d0692 0x2415c89c90062))) (q (q (w 0x182c09c400984e6 0x4e0d180090732 0x66004839d12ce 0x241ce80130cf5) (w 0x1dd420240098032 0x664d9814c8027 0x1e7a015c23f0ac9 0xc645c82710186)) (q (w 0x1bc4311809f0cdd 0x11e1cb840d0cea 0x33c02383bd0c5d 0x13a023c79d009e) (w 0x1922023c04707e6 0x14c442688ad079e 0x19c43408011014e 0x19fc342837f07fa))))) (q (q (q (q (w 0x11c1dd86890cde 0xd741cb804f0f52 0x12607e8648808f 0x24e4027c9b30cdd) (w 0x11c33c83bd0c5e 0x4433740478c92 0x4c43bf86f480a3 0x14202fc2cf0b96)) (q (w 0x1a0402f406b8e16 0x19ec29887fb0ce2 0x1a4c4828215008e 0x19bc01a867500d6) (w 0x1e64023867b00a2 0x1eda01ac0470cf6 0x19ec028864907be 0x19bc4c78035008e))) (q (q (w 0xd41e48688806b 0x21bc05d89f080bf 0x1a0418d85f31366 0x43434989050ce2) (w 0x19f447786490022 0x19ec02f862f0cea 0x12ec0b5406b808e 0x24dc204813d0632)) (q (w 0x1554283850b03ca 0x265424381b10f86 0x11c33d865d0d0a 0xd601a86890446) (w 0x192203bc047033d 0x164482869312de 0xd405880f101d6 0x1a04008806b00ee)))) (q (q (q (w 0x18bc08686750ce2 0x19bc023867b00be 0x11e1d9880a806b 0xd64ce81a30069) (w 0xaf420c826f0441 0xe6c19a83150482 0x149c20d865d0756 0xcac4c1405f853a)) (q (w 0x964095877c80d7 0x1de05c842f0862 0x2432042c5eb1079 0x22624f81c30c42) (w 0x2663f3818d1219 0x120433f885b121d 0x107c34084cb1266 0x243c4e9409b88e6))) (q (q (w 0x27c0ce867e813f 0xe9c04d8685002e 0x13bc1a9825904b6 0x864108836f06e6) (w 0x19bc00885310a9e 0x107c33886810eda 0x19d4317857b040a 0xd433b87610d0e)) (q (w 0x5e01a867711ce 0x5e00b84930d11 0x4cc1a9825b060d 0x80c1b78373004e) (w 0x1a044c7809b8172 0x153c0bc841f0ce2 0x19dc008874b0a62 0x215417a866f006a)))))) (q (q (q (q (q (w 0xf0c1e083b10d12 0x19ea00bc675002e 0xd433b801706ce 0x45433740178cea) (w 0x2ee01a88ba813f 0x2152060c00d0cdd 0x27c33d83c10762 0x1e9c024855a8187)) (q (w 0x340088685093e 0x17c33f836f09d6 0x27c33d80bb0cf2 0x19bc01a8677002e) (w 0x12601a867711ce 0x94443380fb0c01 0x1d2c075849f08f6 0x3400880a70d0a))) (q (q (w 0x17c33f86710d02 0xd433b804f0172 0x33c17a83c30d12 0x19ec00b80c30726) (w 0x19bc05d8679013e 0x155c028400d8092 0xf0c3b18688802f 0x304342800d0cfa)) (q (w 0x27c33d80170d16 0x1262e08084802f 0x26ca027c0bf04cd 0xd418786770ed2) (w 0x19bc00b800d0cfa 0x30430d8674802f 0x3433e80170c5e 0x5fa028c0350cee)))) (q (q (q (w 0x1d8c34488e7086a 0x144342866f0022 0x3433e80170c5e 0x3634080350cee) (w 0xbcc4e6401183de 0x10b4215802308ee 0x12a41f38300802f 0x4dc006402385de)) (q (w 0xa601487a0806b 0x146202831b07a9 0x3202fc14b0019 0x1312042c3f502ce) (w 0xc02e409f853a 0x23a400640a781b6 0x26bc28388768177 0xc2c36c40bf87f6))) (q (q (w 0x19a43ec82eb05f6 0x148411d85650a82 0x1372060c5770962 0x30434d40c385d2) (w 0x3160fb88068183 0x5840eb84f10d45 0xf1402340c982ea 0x376222894c808f)) (q (w 0x3ee1fc83fb0099 0x1ab208ac15b0019 0xfd41ba411b86a2 0x4c6291836c8257) (w 0xa02015c5250055 0x9340484137881a 0x4f6231860c8123 0x49a04cc1910131))))) (q (q (q (q (w 0x15bc06f412788a2 0x8e147802281bf 0x7fa05bc0b70611 0x6cc0064141882e) (w 0x4d609a800c8293 0x320a5c1b70019 0x6bc006414d8372 0x1a6034800c82af)) (q (w 0x32030c0610019 0x554006406780ce 0x55623282fc801b 0x1d420acc0d1062d) (w 0x97c0f0877303a2 0x2e400f820282b7 0xd5c1c28616803f 0x232c1448063024e))) (q (q (w 0x59e08b87d280c7 0x75a037c06f029a 0x8605a80ed0042 0x4560a6805f0229) (w 0x190a0b4c0110d51 0xec4764175877a 0x13ac1b7403b8ff2 0x2ac4e3843882f3)) (q (w 0x5240ab816a8157 0x122413c843282af 0x179c18e82b282fb 0x15c18b82f30be6) (w 0x25ac325417f80b2 0x92c1f1854a8307 0x14c40b2871b094a 0x5960c183e90f6e)))) (q (q (q (w 0x5940c8c38302d1 0x754012813282cb 0x163c10781bd11fe 0x255c1e7419b8b62) (w 0x14c427d884d115a 0x67e24b869e833b 0xf601e804101d9 0xcfc19b83a50db1)) (q (w 0x211436c41a3857a 0x9c415c85f8835f 0xf1c1da86d88363 0x9b409d82be8367) (w 0x100442286d9078a 0xa7420e872e836f 0xc40c281b51012 0x6dc14f8305018e))) (q (q (w 0x148c33481f1045a 0x68a018c40106ba 0x148c422838b131a 0x6ba063c40106ba) (w 0x6c4200826d0576 0xa2018c03100c2 0x83c4c04029805a 0x6164658316805b)) (q (w 0x1c3c38d890f1389 0x14c420b83430ab6 0x30e24680c28347 0x6a20d7c523044d) (w 0x1234472822905d2 0x10da0d4c1eb0a76 0x6a4114873f0972 0x6c60d7874d0a46))))))) (q (q (q (q (q (q (w 0x8ac05e81810ef5 0xfe41d986af0d2e 0x1d341db8633090e 0x6064e181b1035e) (w 0x2f43bd800d09cd 0x1cfc1e282e90d2e 0xedc31984870302 0x270c0d881af0e9a)) (q (w 0x1d942be84a2801b 0x127434b87890166 0xedc31984370766 0x8040a281e88303) (w 0x42406587650146 0x55c0a6849d0392 0xd9429184e709ba 0x2f434e841708a2))) (q (q (w 0x6a417486970c66 0x60439f83c5091a 0x1a742918451082e 0x1d341db89cf001a) (w 0x10dc061873e8147 0x28c34f84b10197 0x120a051c79f0e9a 0x1d1c40b812d107e)) (q (w 0x42612f841703c2 0x3ac06789ed0e1d 0x1a5a096c1070172 0x1b8c325812d0766) (w 0x24c4497849d0d3e 0x4b629d83f9086e 0x6240a2c20b0e6d 0x1f8403a81350292)))) (q (q (q (w 0xf2c31980bd091a 0x100a03ac3c50d2e 0x34413285990642 0x21bc078810901aa) (w 0x2f4081807507a2 0x1b8c32586970c66 0x74348869d0d3e 0x3c1e583c505ba)) (q (w 0x3e4e7874d025a 0x10dc00a84b10185 0x27ba00ac74d0962 0x1d7c097826507ba) (w 0x2f43258103082e 0x1a8401b83b70c66 0x1a7400a869f0dc6 0x564e7874d001a))) (q (q (w 0x7625b81db09c9 0xde0468009010d 0x1d61df83af0099 0x26a043c57f0d2d) (w 0x2cc39b82130c36 0x122c0a484e6811b 0xfd415282aa8167 0xbd404d40bd8a46)) (q (w 0x8543bb8633122e 0x1a4405c8737042e 0xbdc03140c38d42 0x1c5423f881b056e) (w 0x18e20b84590512 0xbec17583390099 0x40e258821f0296 0x4261a0849109c5))))) (q (q (q (q (w 0x4b634b89d50c95 0x1a5c09ac46d0d29 0x140436041818d22 0x255c0c0869a8313) (w 0x6a60b889108303 0x80c3b6806506e5 0x23431940658172 0x21a42b882f50786)) (q (w 0x115c19641af8d42 0x76427684f1040e 0x21a41b1884103aa 0x234c22b41b18dee) (w 0x24240d882150136 0x1a9405c81af0d52 0x21a4350827f0d3e 0x1a5c00c86950302))) (q (q (w 0x6c63a68074835f 0x9fa0dac1951105 0x30c00c41b78362 0x1a5c0db86a90d2a) (w 0x30e0088181035e 0x27c20c0c31f0be9 0x1ed407885f3016e 0x192c083866b0302)) (q (w 0x1a9405c8869025a 0x28a096c69b12ae 0x1bac0068015001e 0x132c4e785570d52) (w 0x19400f869c801b 0x255c05c800d0eda 0x23da006c12d0d36 0x15c41e189a90532)))) (q (q (q (w 0x26dc48b400f8a46 0x56354857b0c66 0x3e05c8523001e 0x2e400781b10029) (w 0x1a5c00685230186 0xa4c454400d84fe 0x62007c4170282 0x19ac4be400d801a)) (q (w 0x2dc08386f30302 0x7e08687b4802b 0x69a006c0110019 0x12c224844b054e) (w 0x1a54236869a8097 0x3400589570d22 0x11412a406584fe 0x27c2ca831506ca))) (q (q (w 0x9fc1cd83ab053a 0x344e78065025a 0x123c06f8722808b 0x19625885210ade) (w 0x340228785101d 0x1bac3a680ca813f 0x12c426585570d52 0x27c34e845f02b6)) (q (w 0x27e00680450d2a 0x12c404f805f0899 0x3616d800d008a 0xac09581490211) (w 0x17c22485070ac6 0xae2ba84b10a42 0x132006c0110019 0x12c42bb8437017e)))))) (q (q (q (q (q (w 0x360068018808b 0x15dc25882eb0089 0x3434b40458296 0x1712006c00d0702) (w 0x21a4056858b07e2 0x1464828050813f 0xa0c158875b0679 0x3ec023838a8147)) (q (w 0x273c1ae8523078a 0x1d5434a40478732 0x1a6c3ba869b0d4a 0x192c0838754817f) (w 0xcc07540c38d2a 0x29408e813b00f6 0x89445a8029005e 0x20d4067844709f2))) (q (q (w 0xe6440985230fde 0x4c4026826d06ba 0x100429680470b06 0xf440094029801a) (w 0x4e34d80bf0052 0xf143a683b30099 0xbe1de86328053 0x4fc067864b10b2)) (q (w 0x4400c8013001a 0x11c3f680c2808f 0x4434d86a5001a 0x1ec008800a80f7) (w 0xf1c4054047808e 0xc5a03dc9cf076a 0xe5441380cf0f36 0x1e0a051c2830146)))) (q (q (q (w 0xd34462823d043a 0x2cc26f817d096e 0xdc35e848b006a 0x15dc0a5800d0052) (w 0x11c291881902c6 0x23f432040a5939e 0x241c5807b118a 0xdc1ae85230732)) (q (w 0x10f2004c00d0052 0xa40b44037882a 0x14d2059c00d008e 0x121205fc15d027a) (w 0x53c21e80c389e2 0x10fc48680c28197 0x249c065828d0242 0x155c028835b02da))) (q (q (w 0x170430885f30b76 0x14633589050636 0x341ae85230145 0xde24e80368147) (w 0x1d640e288110a26 0x10c2061c9cf02d6 0x122c01a84e1006e 0xacc18c80c30292)) (q (w 0x2fc028818b0146 0xc6c33585f30bc6 0x132c1ae836b0a46 0x3428d841f12ae) (w 0x1a7201ac905008e 0xd405181270022 0x17cc02384cb0aae 0x255c18d85c10c22))))) (q (q (q (q (w 0xd6083866b120a 0x1a5201bc0110d3d 0x228401a80518022 0x266c0598183006e) (w 0x443ae869a806b 0x19c16383490066 0xe3c3cf807b04ea 0xd41cc888b0716)) (q (w 0x34023835d0a46 0x27c423780ea8067 0x19ac229831b0be6 0x192c34e847f020e) (w 0x1aa406086950d22 0x17c4078449082a 0xcc25880450fda 0x3402380290a46))) (q (q (w 0x29446c402992ae 0x2601480470012 0x1fb402f880f1091 0x11c0148009008a) (w 0x72004c019001a 0x12dc2b1854302ae 0x273c042401d817a 0x15d42068397003a)) (q (w 0xd7429180470012 0x3ba004c9cf001a 0x7608380f101c6 0x7402c84a1062d) (w 0xc6c33586910be6 0x192c02682dd020e 0x241fd83f907a2 0x241fa869b12ae)))) (q (q (q (w 0x2200ec0190022 0xba415e40298f1a 0xce1368399053a 0x43408383c70c55) (w 0xa41fd83f9009a 0x4a014c009001a 0xfe402680330c12 0x7401486bb07f6)) (q (w 0x4e006800907ea 0x1ec02980690349 0x1aec1cc80c7013a 0x1341fa801d0052) (w 0x3400483fb07f2 0x6cc01840138026 0xa435d83990026 0x241fa83fb003a))) (q (q (w 0x208439c4009801a 0x21a400881348027 0x582014c9a112ae 0x98c2d24031818a) (w 0x25940eb40338686 0x6ac268403583aa 0xa1c1468296808b 0x1a64b486a6808f)) (q (w 0x171203dc261030d 0x202a042c20f042a 0x273c032409d939e 0x28e4e7815680cb) (w 0x4da015c9cf0055 0x2761d78749013a 0x18603380610f3d 0x1102033c1f300d1)))))))))) (q (q (q (q (q (w 0x24140094069832a 0x2960a888208027 0x36a059c171119d 0xf5c07682b7007a) (w 0x7540df878b062e 0x19c4eb832b0ed6 0x6b412440bd8b42 0x241430e8111017f)) (q (w 0x171c05e80a9062e 0x8cc2e68663135a 0x17142e485cb0b12 0x2f603389d70ed6) (w 0x109c38181ad09a5 0x173c195883d000e 0x47c061c56b0bd6 0x2a40e980250ed6))) (q (q (w 0x51a063c06703aa 0x16bc09184f5021e 0x43c2ea40cb8266 0x109426984f5035a) (w 0x104381825d084e 0x31c02b861d056e 0x2a406589d70ed6 0x1bf40e981d5004a)) (q (w 0xcac05e8539037a 0xf6c2ac40c780ce 0x23ec06340cb894a 0x31e05e85390196) (w 0xbcc08f860f059d 0x75405481d3004a 0x1874213892c804b 0x14c40e9802500ae)))) (q (q (q (w 0x1ac1e983db09da 0x31c25381190386 0x31e19580670ed6 0xa5415b80e90ea9) (w 0x32e195856b0bd6 0x37e32080bb0c7d 0x37c01483c90b0d 0x10aa06fc0b1055e)) (q (w 0x10407780df08f2 0x6440658057056e 0x13b427880b5040e 0x25d40f681d303b2) (w 0x31c485849d094a 0x106033832b0ed6 0x17240b0810d0025 0x9c30e40138ed6))) (q (q (w 0x2fc41e40c780b2 0x1d542f485d10222 0x4cc2d785b70b66 0x31c25284a70656) (w 0x25435840bf83ae 0x20f204ac0ed0c3a 0x174c2f681ad0eae 0x25c21485c70be6)) (q (w 0x1d54088809501ce 0x275c195876b0186 0x75c06384a5094e 0xf415b409580ce) (w 0x25405f409780ae 0x7dc0fc81fb0cc6 0x6a40c880130a72 0x19c19580970082))))) (q (w 0xdec41e4095894e 0x8cc2f6866313d6 0x254298820f010a 0x275c3b584a7094a) (w 0x19c19580410352 0x12b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25994340227052891329839108),(4,17114521721),(5,1080990919263183040),(6,17114497145),(7,54172004156271720790790975113199681568),(8,193),(9,172884047884222774166268143758801782554668),(10,2292174757820554672981465240952841),(11,153824911860975420998410559714690152341510),(12,52),(13,123708011053128),(14,140202161938505),(15,62128917159965),(16,29140413759493),(17,572025879065714767),(18,10323081998932426550126005348154450049538059501574),(20,116561655111733),(21,1148550411634614358),(22,68723436593172),(23,123709353885724),(24,314474250737655754643588087836),(25,172881056756101838681926956891649461288991),(26,307041168601522567406644592660),(27,1884262),(29,36573806527532011868184583),(30,4764893191),(32,2576145826153012241758926037024821),(33,3911029531088892821543),(34,4169459613797343158289),(35,2150190460838805028505208029093909),(36,144297005607451747189217286823832900370498),(37,9076838540038266011791),(38,14631420108),(39,55531041890309),(40,1638472),(47,1892519),(48,13490077833),(49,2555893131644070396427414712950850),(50,1148557009576927463),(51,120),(52,4095645615356193062959),(53,4464621033075992436809),(55,8892344039765556920453),(57,72845344589573134576918664),(58,16980385998),(59,9003074083391569305653),(61,468421095860019205),(66,14610384314609596538926),(67,139103322144852),(68,4685981958661636489263),(70,32039670517601111292420125),(72,262472003489934794403223273493),(74,21103786620225481214062239646872936468),(75,468418346610753543),(76,572014334193311791),(77,262473514610288797446144696364),(78,9335137992516717584560),(79,309517049491750065000505458692),(80,29139004432392),(81,16174760113),(82,67294743462148080020823598852660052034),(83,5639163528150468646624258305368070),(85,1824004582758465540),(86,5704687635),(87,122406432757871135072337926),(89,508967238012215341),(91,46732801024005),(93,15973802213),(94,172882219891470140210492111423038483185708),(96,1148550411634606176),(98,69826370838587),(99,4169432588350818394117),(100,20605184127606238906142329319758987284),(102,454892702778163205),(105,1463717712080592900),(110,4686031508153813434415),(111,4827520525630138521084706240602133),(112,9408879931164470411360),(113,53332622368789),(126,52231030431764),(129,9445881516150925041857),(138,1085494514796339336),(140,4685981958661032509487),(141,8322211907),(144,161631296610310),(146,490925348289355796),(148,85770430586908),(153,1315106069726666756),(156,1753174),(161,1026915284114505781),(162,103909553512468),(166,16174686353),(168,4686036001855420047430),(169,572025875709927444),(170,171520924371698959144977193805694269505554),(172,14647043593584146309129),(178,69826572378165),(179,72846082459334432886194312),(180,2064508),(183,29140346839060),(185,279807698249713506401535770640),(186,1135030815450693660),(187,38387859393793699971702821),(188,8255086612),(189,20605326116852563957543899932555493420),(191,1260136400722547094424145385844327162080018441),(193,30),(194,14647178713120658440201),(196,1080973868913197153),(200,8322211893),(203,468430990793498671),(204,314468810017930061362114166815),(205,118781573940592283442593836),(206,314474553079777631188394983455),(207,1013428127954108518),(208,14647012061239929184260),(209,172884213733463819398723349341585698930732),(212,508963937866719277),(218,4095654597812812046342),(224,116556756164692),(225,4686022496006152257583),(239,37480722248663321169739820),(241,37783433377475084505653256),(246,3557064723),(259,563017031214342189),(271,1148550411634614491),(281,3910993502291873857566),(282,139650929655880),(283,463922444504735795),(289,139103255052384),(290,84023517438316390830374918),(296,572017632124510228),(305,572017632124198943),(308,11953868503918762827780),(309,802216581217963555740656402436),(318,1143983028855808020),(325,119989097659022580941733892),(329,12027664488512367419398),(340,69827377619015),(359,15053020595190753755202),(360,563009331076177940),(371,21103989431939094691250178431488901150),(375,69827377635407),(376,1085494518219399334),(383,2576143349063638848935083852873732),(390,8523620383),(395,1787969188669833225),(410,123709689569481),(417,314470321470415540720478142508),(424,712789),(429,13503584177088541343790),(436,51682885550111),(443,17614218290706688381977924330357768212),(444,40135731421201),(446,40135731363845),(448,14228660308),(449,16979255349),(450,123616465476733269268643844),(456,314474553079809162984198832194),(469,1040455223679312073),(496,572013783632502857),(497,6107619359),(503,1040455223947747520),(504,8389091381),(515,3579091728801565245449),(517,1966192),(518,123709488275657),(529,4501496501875354517541),(540,1823994134176776196),(546,572025328839942191),(553,3837377684773577949189),(557,4612231016111485501508),(558,563012082606973001),(563,544994385696727110),(564,8523702366),(565,16980287694),(568,2150183033198864486649485104529412),(575,4612154448320548937801),(578,563017027187785773),(588,110621398517234025747955790),(612,16980287575),(637,572025879736934462),(675,1751936540138848260),(693,1769950938648330244),(701,68725181423645),(703,16980385985),(709,1787965337157812228),(710,5704671252),(711,1769972931565568044),(713,3318039),(717,3350793),(718,3318029),(719,3186967),(721,307042076661112988414421516332),(722,262470492037476332793191841836),(723,3350807),(726,1301576577401798660),(728,3219749),(729,3252517),(732,14462715784781162397702),(733,3252519),(735,3350823),(738,1783483730447679532),(739,14942340130748496445506),(740,1819512527466643500),(741,1842030525603495980),(754,3318085),(756,3187015),(760,161085299392611),(761,14610298737421724516418),(766,2150098844208105591415719610859524),(768,2150173131189928875084353894891550),(775,4169459613798752854093),(780,2150168177918503742550628840783876),(782,4169432588350818648072),(813,32040223829836485148057604),(815,6510272543),(817,69825498669118),(818,123314603042287727034376258),(819,139103254085719),(821,53332421115935),(825,40134322061329),(841,69825498669088),(849,468429893160902701),(857,46731391918099),(858,1080933736537448515),(886,1144046255203950665),(890,69827377741886),(891,563012081533165641),(892,1144053407868239900),(893,53332152991775),(894,46733271195701),(898,51682885394454),(904,67625669918740),(906,31435871780660139847598089),(909,69827377872990),(912,69827377872958),(914,572019281996005438),(926,572019282063188035),(930,572010484829143110),(938,62128917127200),(947,68727664648261),(949,544997683828957251),(951,38387379737914290452594750),(958,382843355278901268),(960,46732801359908),(962,15503720615),(965,69825297104947),(970,29139205685253),(971,68723503702036),(975,9798992004),(977,3984965149811403816965),(978,4058752127208035762198),(979,572024230469492830),(985,495453140528439334),(986,62128917159968),(988,3837386689776091471910),(992,463922444504735766),(993,9445872513900143747260),(994,572025877991768095),(1002,544992186539229222),(1011,69827176046639),(1012,10847153946333888954391),(1019,96114288681857373186670622),(1026,12953288732),(1040,122408425186410819356295234),(1041,6632662411320140293001569326694466),(1051,67128163885980343808785914185186852868),(1054,807168341448901064183173947460),(1056,8389353532),(1057,468430992672694351),(1062,572025879736934494),(1068,29139138748438),(1075,52232909922324),(1076,5704802357),(1078,29139205857302),(1079,53329870954518),(1080,14227628085),(1084,5839020054),(1087,8892344072204908527752),(1089,3910970977696532979718),(1091,9076770979996205965462),(1097,468422194901835797),(1100,454892702778236933),(1107,4686036006805034360880),(1110,68727664943181),(1111,68727664451629),(1112,69824827506719),(1113,68723033915437),(1122,8389042205),(1123,279807395833728110513388732462),(1124,139101106602012),(1125,56630687899667),(1126,4058752127208774099017),(1130,161631296610313),(1131,463918595878494230),(1133,69826371051551),(1142,46732801130504),(1145,4685936917166730846270),(1152,572024229798355023),(1153,212947752088533837111596662804),(1154,53331481927712),(1157,508967238012370989),(1159,468430992672546863),(1161,508963938873499696),(1164,139102583783508),(1169,69825297096763),(1172,141304224686176),(1180,47832312832029),(1185,17047232638),(1186,2080894),(1190,572024230469156911),(1192,4685981960860726591535),(1193,88255274419400942188396548),(1194,10773348928149528936452),(1195,107),(1215,2150185501824502583400235148558340),(1219,3837283095438514462741),(1229,1835104),(1233,12886081569),(1238,572019281593229374),(1242,572024230469034015),(1259,572019281593180191),(1260,1769950940997263366),(1265,53328260268040),(1272,1787965338030366724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510005,get4 s2510005 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510005 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xb8c2d785e91079 0x12205fc5a30266 0x31c05f860f084e 0xf4c1ed84ed03ae) (w 0x64400981190386 0x1ac19581a90ed6 0x8ca024c067018a 0x2fe29887210386)) (q (w 0x275c04a80c50092 0x12619580410352 0x13d40d6842109a5 0x9742e380910ba6) (w 0x3a408880df0c3a 0x7dc49186630eaa 0x1dac0c880130a72 0x2e4033832b0352))) (q (q (w 0x12740208049039e 0x1692048c4a5094e 0x8cc18b866303c6 0x244298820f010a) (w 0x275c3b584a7094a 0x19c19580410352 0x20f2042c0490152 0xf6c41085e905c6)) (q (w 0x86c08c85d70bb6 0x6a43b581910026 0x31405f80670656 0x124058808500d6) (w 0xcac4eb80410352 0x102a020c40b00ce 0x624020404988c2 0x10603382af0092)))) (q (q (q (w 0x10602086ab1286 0x1261468057056d 0x1e9c48083d30049 0x22405e8539037a) (w 0xcac024849f1216 0x13ea012c06708b2 0x9406280130466 0x127c4eb80891216)) (q (w 0x102c03384590656 0x116435a82af0312 0x266c02086ed00ce 0x9605883728027) (w 0x10603380090271 0x104024c65f0305 0x36c1be40138026 0x4c4cd406b8006))) (q (q (w 0x2162d681128027 0x1a7a048c3bb0cad 0x4c008800b8016 0x2f60568006812b) (w 0x1a6205fc57f0d55 0x254061c6d30afe 0x85c13e40958026 0x5642e240c78162)) (q (w 0x32e01680f101d6 0x67c06383bd1009 0x17c427a40c78272 0x6fc0f683550266) (w 0x3c402b8059000e 0x81c05c845d01d6 0xe0206dc6510a62 0x36c4da80cb0172))))) (q (q (q (q (w 0x81c00980c70016 0x31c43880950a62 0x2a06dc013012a 0x36e00980db1286) (w 0x1ec0e18097013d 0x14c41038461065e 0x1c6a03dc0670172 0x1f9c25388a706ee)) (q (w 0x1ec08985ab0336 0x118405c86f708ba 0x19440338531040e 0x26a03dc871118a) (w 0x66c2e781ad114e 0x14c4103846108ba 0x4144da838100ce 0x31c438800b00f6))) (q (q (w 0x14c400983fd01b6 0x255c09c8945012a 0x127c018890280f7 0xc9c1738724812b) (w 0x22422280dd063a 0x21c364409788c2 0x220c1588442810f 0x127c04a820d02e6)) (q (w 0x15c23089030ce6 0x240c059806701e2 0x25c04880870172 0x127c033846107fa) (w 0x1640578836812b 0x216407880d101aa 0x1642fe409f8162 0x5a2057c0f100ae)))) (q (q (q (w 0x5dc0ec40c78776 0x5d2068c06702de 0x2cc06880b10776 0x35624f806708c2) (w 0x10f4158804701e1 0x26d419384e90a6e 0x127c03384610112 0xc405c80ae81b7)) (q (w 0x127c063809f010e 0x2e4043409f81b6 0x27c05980d501a2 0x127c0338461012a) (w 0x19c23086b50026 0x196c0ec409580f6 0xc740b9409f8dfa 0x97c04f80c50136))) (q (q (w 0x244043802504c2 0x25c24f846106f2 0x156a048c06707fa 0x75427681bd0466) (w 0x10fa04dc49f0062 0x26a021c43d0086 0x19c1fe80970122 0x195c1dd86508123)) (q (w 0x1942048c0910172 0x2cc06a80d10172 0x127c03384610122 0x19c23086b50026) (w 0x6f4021409180f6 0x25e01881d509e2 0x7542e385db0435 0xc7419384ed0a6e)))))) (q (q (q (q (q (w 0x25c0af8089136a 0x26e033849f08c2 0x26c04fc0b301a1 0x26e24f806708c2) (w 0x26c05c80c7010d 0x1ad404a80910202 0x1ec03384610026 0x24405f86ee8123)) (q (w 0xac40cb40918026 0xb407882330112 0x14c410384fb08c2 0x5fc15b409580ce) (w 0x2134300804705de 0xe4423a8531115a 0x2e40338461093e 0x1c077409b8152))) (q (q (w 0x2240cb828d0562 0x26c420820f0466 0x118404a80b50152 0x19c298820709f6) (w 0x167c0358132812b 0x75c2d585a90b62 0xcbc278828d0226 0x2314044890f032e)) (q (w 0x14c410384fb0466 0x25424f839108ea 0x19c0168461033a 0xcbc146808480d7) (w 0x83c1198089032e 0x2d4054809b1082 0x67404a806b118a 0x1ad427d8531040e)))) (q (q (q (w 0xff44a2806708c2 0x1ae03d80130122 0x21a03dc49f013d 0x255c03540858776) (w 0x5944a240418082 0xa2c15a406b8082 0x9aa048c4710be6 0x13240b4409581a6)) (q (w 0x104035800d0137 0x39404a404180ce 0xef44628632812b 0x1ac00680130022) (w 0x4e205804100ce 0x10607b80f90de9 0x1c82035c0f101da 0x54c1a185a5032e))) (q (q (w 0x116401183e102a2 0x27e033802d0512 0x13cc1f888b30345 0x2d40c283850122) (w 0x54404f85f3059e 0xa2422c802307c2 0x156a011c0671196 0x374021409182f2)) (q (w 0x10e24f84ed09e2 0x76373801d0d9d 0x19c00680290db9 0x44186869a8053) (w 0x15fc34f40af8306 0xbc403a40b38dca 0x1aa4009805f017f 0x30c05780b30022))))) (q (q (q (q (w 0x244a240b3815e 0x145c03240c580ce 0xa406286d30daa 0x761578067003a) (w 0xa637380090d9d 0x17c36a80bf0ddd 0x2cc00e80290056 0x1b4a00ec0670026)) (q (w 0x72014c6ef0012 0xdf417f401d8322 0x17e18681828057 0x1c4025841b0285) (w 0x1bc0b381150116 0x18941a5814d022e 0xbc4295805300b6 0x104078404b8f0a))) (q (q (w 0x18cc325804b11da 0x67c34b80b90af6 0x4c09c80110d3e 0xaa00ec0af003a) (w 0x22c412680d707d2 0x4c265801d0306 0x194c0048658803b 0x1aac00486988057)) (q (w 0x19c025c0110083 0x197c36b405b803a 0x41c20380ee80cb 0x1c606b86fb07b2) (w 0x1862032c0c100c9 0xe1c026828505ba 0x1a4407083d107ee 0xdc10f81030d42)))) (q (q (q (w 0x251403880650aea 0x60c1f180d706fa 0x16c00e80130996 0x232417a808c803b) (w 0x21434883fd00ea 0x2bc4ab80110d52 0xca02dc0670096 0x41c1ef866b120a)) (q (w 0x292019c5311202 0x8cc21c86f5051a 0x261a032c4590b92 0x1c619289050ece) (w 0x1c6c0cb83d3008d 0x14c403884ab0e42 0x22ba023c06708b2 0xcc03240718a62))) (q (q (w 0x255c02383f100e2 0x11e03380a9016a 0x19625582310e41 0x1a8434880330c95) (w 0x68a019c153005a 0x105c23f804d073e 0x22c3cf813300f2 0x1bc04781ed00e6)) (q (w 0xc5c319814d0696 0x3fc08089a30b66 0x32c2e2805300b2 0x1a6c325806500d6) (w 0x116401681530066 0xce34886a100ce 0x1a5c31983bd0d35 0xcc05c80b1008e))))))) (q (q (q (q (q (q (w 0x7400980110d22 0xce033804b00b6 0x64c38a89e30069 0x1ee447984f309de) (w 0x27c22c83d70e8a 0xd6033828908ce 0x21a023c6670db5 0xd4023c0470136)) (q (w 0xa242338351013e 0x38c3e0403580ce 0x8c023404d87ae 0x119c1a88035009a) (w 0x2552011c0670512 0x10e427884170b6a 0x3c406c80590e2a 0x19c465845901d6))) (q (q (w 0x4448c86a8806b 0x8dc0eb404d86fe 0xad415b802707fe 0xa24033845900b2) (w 0x179402b826a80b7 0x15e2d785b50a8e 0x110446b803f0369 0x75c27884f3119a)) (q (w 0xa2423384590266 0x15c10a803f80ce 0xb4031879700b6 0x11641a884cb009a) (w 0x8c03382891196 0xd440234035806a 0x23340da8440808f 0x7640eb821509e2)))) (q (q (q (w 0x402c82b5004e 0xb4144846708b2 0x494168402780ce 0x15c01f804d842a) (w 0xa240168063004e 0x19c465845906a2 0x9c01a8046804f 0x552013c0230996)) (q (w 0x13bc1ab830300d2 0x11643e088d70f4a 0xd603388cb0512 0x36404a89d90b71) (w 0x8c01380b5006a 0x11641a882890996 0x54c1ad402380ce 0x6542df88830c2e))) (q (q (w 0x233422087e9005a 0x93c08d88791126 0x119c01182cd000a 0x4c26580330512) (w 0x16033801d08b2 0x16944f885370fed 0x204191879501de 0x133426781ad0106)) (q (w 0x17742e785c503be 0xf7c13140138b1e 0x6f410681d4803b 0x172441084048047) (w 0x2c4086801f0046 0x5c1f28244803f 0x13c278878b118e 0x406687a3025e))))) (q (q (q (q (w 0x24c2c540018006 0x154001c86d01e6 0x134c0d680a10216 0x1dbc05882e505be) (w 0x18142d288c707da 0x6842c785cf0b96 0x5e05880230b8a 0x21b4013c03901e1)) (q (w 0x108c0eb40338162 0x13c40e6842c806b 0x1b426980f5006a 0x134a01cc333035a) (w 0x1f403f81bf006a 0x42c02a80f30b16 0xe8c13480390142 0x14dc2ae88670742))) (q (q (w 0x171400080170596 0x16742e585fb0bce 0x163c2e785c90b26 0x332000c0b10046) (w 0x4040d0845309e2 0x8c2e280010466 0x9c07540018162 0x9e06186cc802f)) (q (w 0x42c02a807d0005 0x244c44c81ad0142 0xe2ad855f09da 0x6842ac84e908a5) (w 0xc11981990202 0xb242c785c50b9e 0x8ca000c0010046 0x6f42ad855901fa)))) (q (q (q (w 0x401881d509da 0xe04386c68003 0x17201ac3310089 0xb3c276859b019a) (w 0x29a01cc9ad129a 0x1344332859b0b4e 0x3c40198039031e 0x74086886f0d26)) (q (w 0x76253860f006a 0x13b42ed821b03a9 0x26b44a686630b8e 0x15fc36e403382be) (w 0xa601480270012 0xe2c162836500c1 0xe6c1d5833507de 0x192a01ac29d0a4e))) (q (q (w 0x540784039846a 0x1a5200ac1070f6a 0x14201fc6bb0afe 0xd434d4045800a) (w 0x11401b805f0022 0xde033837f0096 0x5a401b83830271 0x11611a869c806f)) (q (w 0x24362830d0c9d 0x2542023c0670d72 0x22404c801d02f6 0x1ed4349807b003e) (w 0x19c22a80b1021a 0x741e48128803b 0x7e002803712ae 0x19c004830d0071)))))) (q (q (q (q (q (w 0x7e002801f00ab 0x1a4411a84550e79 0x2401b8005003e 0x221c235401f80ce) (w 0xe641ae886f019e 0x11c00f86f90a56 0x7e0338009000a 0x19c22a807b012d)) (q (w 0xf41494047893e 0xc7c0198823032e 0x1ec02380890652 0x255c00e806708aa) (w 0x7405c81c0803b 0x15401b8871000a 0xaa00ec01f000a 0x1b2c11a80b9002a))) (q (q (w 0x21c44ab801d0082 0x19c0028009003e 0x4448c40098272 0x26004837f06a2) (w 0x5601f840d1335 0x2dc00b80bd10d9 0x1e0200ec0b901e2 0x7e05c858d12a6)) (q (w 0x1ecc2af84450241 0x7c00784a907d6 0x15ac2da85bd0bd6 0x2dc00e86b30872) (w 0x19c05c80f1002e 0x4c16f8172803b 0x4e05c849f00f6 0x14dc42182df0b45)))) (q (q (q (w 0x374044895109d2 0x2e403d80130132 0x109c0c689508027 0x1e0400987b30002) (w 0xe424f807b0086 0x7401281010216 0x2e4011837f0aae 0x1f0a000c0150006)) (q (w 0x121c03b8507028a 0x102c02289290a2a 0x2e42288455003b 0x2ac2da402380ce) (w 0xfac128401f803e 0x16f42f5800f0952 0x2b400384390ad6 0x3c400b80b7003e))) (q (q (w 0x1e03380b901d6 0x13a442182e106ed 0x37404489510abe 0x127c0238099088a) (w 0x3e1bf85570072 0x1c4200bc0b90039 0x11c0af80dd0026 0x155c01180b9002e)) (q (w 0xf401d87d48027 0x189a00bc0670172 0x28c04e84e50692 0xc4064849d03ea) (w 0x102c494897f0d46 0x7620b803f008e 0x7425584450121 0x414009804f002e))))) (q (q (q (q (w 0x8c0008007001e 0xc05c837f0aae 0x21a000c957002a 0x90c01383510992) (w 0x44348002800f 0x102000c007002a 0x1c1bf80010052 0x1401b800900ce)) (q (w 0x17c025400182d2 0x34365400380ce 0xe0248002800f 0x1a52004c7050041) (w 0x2c34c400d8036 0xc265899b0022 0x1a7c01a86988017 0x2c028899b0036))) (q (q (w 0x1e9a005c003000a 0x22b410386b50332 0x19c265845509f6 0x103434b400f8a62) (w 0x4ca009c01b0d32 0x964141877d0faa 0x2dc46a887f058a 0x19c05c834700a6)) (q (w 0x17142d985bb00d6 0x4e4032839b005a 0x3400980b9009a 0x2c007840b1336) (w 0x60c0018001000a 0x164ab80670096 0x4434f80bb0d39 0xa443b3849908b6)))) (q (q (w 0xaa430b84390b4a 0x127424285cb0b92 0x8c423483690012 0x9342778359045e) (w 0x1f141f488db09e6 0xf8c06b85311162 0x44017400980ce 0x19c4cd8351000e)) (w 0x60c00280091272 0xc80030002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h32 h44 h58 h59 h64 h79 h91 h92 h110 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2510005 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1487 85),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3752⟩,⟨Z372,Z1763,Z2776,(R Z4028 u20 20)⟩,⟨(R u12 Z778 12),(R u37 Z1971 37),(R u121 Z2935 121),(R u12 Z778 12)⟩,⟨(R u85 Z1107 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3310,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z38 1),Z1533,Z2547,(R Z3897 u79 79)⟩,⟨(R u65 Z450 65),Z1801,Z2812,(R Z4073 u32 32)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2020,(R u121 Z3036 121),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1167 85),(R u37 Z2287 37),Z3425,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1597 91),(R (R Z2618 u59 59) u179 179),Z3954⟩,⟨Z492,(R Z1867 u116 116),Z2851,Z4108⟩,⟨Z930,Z2051,(R u121 Z3143 121),Z930⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u110 Z2370 110),Z3517,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z177,Z1727,Z2664,(R Z3988 u32 32)⟩,⟨(R (R Z560 u76 76) u79 79),(R u37 Z1908 37),(R Z2908 u116 116),Z4146⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2100 121),Z3252,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2394,Z3632,(R u92 (R u91 Z1372 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1496,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3774⟩,⟨Z403,Z1773,Z2791,(R Z4032 u20 20)⟩,⟨Z786,(R u101 Z1985 101),(R u121 Z2940 121),Z786⟩,⟨Z1128,Z2214,Z3319,Z1128⟩⟩,⟨⟨(R u65 Z63 65),Z1544,(R (R Z2562 u58 58) u178 178),Z3916⟩,⟨(R u12 Z462 12),Z1813,Z2823,(R Z4077 u32 32)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2025,(R u121 (R u91 Z3040 91) 121),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1182,(R u110 (R u101 Z2310 101) 110),Z3469,Z1182⟩⟩,⟨⟨(R u65 Z118 65),(R u37 (R u1 Z1666 1) 37),(R Z2642 u116 116),(R (R Z3963 u20 20) u79 79)⟩,⟨(R Z506 u76 76),(R u37 Z1873 37),Z2858,Z4122⟩,⟨Z969,Z2056,Z3158,Z969⟩,⟨(R u121 Z1280 121),(R u110 Z2374 110),Z3524,(R u121 Z1280 121)⟩⟩,⟨⟨Z186,Z1734,(R u37 (R u21 Z2720 21) 37),Z4000⟩,⟨(R u12 Z576 12),(R u110 (R u101 Z1933 101) 110),(R u57 Z2923 57),Z4154⟩,⟨(R u85 Z1066 85),Z2112,Z3261,(R u85 Z1066 85)⟩,⟨(R u91 Z1393 91),Z2401,Z3642,(R u91 Z1393 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1510,Z2478,Z3820⟩,⟨(R u1 Z415 1),Z1785,Z2795,(R Z4065 u32 32)⟩,⟨(R u12 Z795 12),(R u101 Z1996 101),(R u121 Z2944 121),(R u12 Z795 12)⟩,⟨(R u21 Z1133 21),Z2220,Z3325,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1573,(R Z2589 u116 116),Z3944⟩,⟨(R u12 Z471 12),Z1825,Z2837,Z4084⟩,⟨(R Z904 u20 20),Z2031,(R u57 Z3106 57),(R Z904 u20 20)⟩,⟨Z1217,(R u110 Z2359 110),Z3489,Z1217⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R u65 Z1692 65) 101),Z2649,(R Z3970 u79 79)⟩,⟨(R u12 Z513 12),(R u101 Z1889 101),(R (R Z2884 u64 64) u184 184),Z4128⟩,⟨(R u91 Z982 91),(R u57 Z2067 57),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R u91 Z982 91)⟩,⟨Z1305,Z2382,Z3547,Z1305⟩⟩,⟨⟨Z287,Z1751,(R u101 (R u85 Z2746 85) 101),(R Z4020 u20 20)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u110 (R u101 Z1939 101) 110),(R u57 Z2927 57),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1078 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3293,(R u21 Z1078 21)⟩,⟨(R u92 (R u91 Z1427 91) 92),Z2411,Z3663,(R u92 (R u91 Z1427 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1520,Z2511,Z3854⟩,⟨(R u65 Z434 65),Z1797,Z2803,(R Z4069 u32 32)⟩,⟨Z819,Z2011,(R u121 Z2979 121),Z819⟩,⟨(R u85 Z1156 85),Z2251,Z3351,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u91 Z1584 91),(R Z2593 u116 116),Z3950⟩,⟨(R u12 Z475 12),(R (R Z1844 u44 44) u164 164),Z2841,Z4104⟩,⟨Z924,Z2045,(R u57 Z3118 57),Z924⟩,⟨Z1227,(R u110 Z2366 110),Z3500,Z1227⟩⟩,⟨⟨(R u12 Z156 12),Z1712,Z2655,(R Z3980 u79 79)⟩,⟨(R u12 Z521 12),(R u101 Z1898 101),Z2900,Z4136⟩,⟨(R u92 Z1029 92),(R u57 Z2080 57),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u92 Z1029 92)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2389,Z3602,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z333,Z1755,Z2766,(R Z4024 u20 20)⟩,⟨Z731,(R u37 Z1960 37),(R u121 Z2931 121),Z731⟩,⟨(R u21 Z1085 21),(R u110 Z2155 110),Z3300,(R u21 Z1085 21)⟩,⟨(R u21 Z1452 21),Z2420,Z3670,(R u21 Z1452 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1488 85),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3756⟩,⟨Z373,Z1765,Z2777,(R Z4029 u20 20)⟩,⟨Z781,(R u37 Z1972 37),(R u121 Z2936 121),Z781⟩,⟨(R u85 Z1109 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3316,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z39 1),Z1539,Z2548,(R Z3900 u20 20)⟩,⟨Z455,Z1808,Z2813,(R Z4074 u32 32)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2021,(R u121 Z3037 121),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1168 85),(R u37 Z2291 37),Z3427,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1637 92),(R (R Z2619 u59 59) u179 179),Z3959⟩,⟨Z495,(R Z1868 u116 116),Z2852,Z4112⟩,⟨Z934,Z2052,(R u121 Z3144 121),Z934⟩,⟨(R u121 Z1271 121),(R u110 Z2371 110),Z3519,(R u121 Z1271 121)⟩⟩,⟨⟨Z179,Z1728,(R u37 (R u21 Z2710 21) 37),Z3992⟩,⟨(R u12 Z566 12),(R u37 Z1911 37),Z2909,Z4148⟩,⟨(R u85 Z1060 85),(R u121 Z2102 121),Z3258,(R u85 Z1060 85)⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2395,Z3635,(R u92 (R u91 Z1373 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1500,(R u110 Z2465 110),Z3810⟩,⟨Z404,Z1774,Z2792,(R Z4033 u20 20)⟩,⟨(R u12 Z788 12),(R u101 Z1986 101),(R u121 Z2941 121),(R u12 Z788 12)⟩,⟨Z1129,Z2217,Z3321,Z1129⟩⟩,⟨⟨(R u65 Z64 65),Z1547,(R (R Z2563 u58 58) u178 178),(R Z3940 u79 79)⟩,⟨(R u12 Z463 12),Z1814,Z2824,(R Z4078 u32 32)⟩,⟨Z883,Z2028,(R u121 (R u91 Z3041 91) 121),Z883⟩,⟨Z1192,(R u101 Z2320 101),Z3470,Z1192⟩⟩,⟨⟨(R u65 Z126 65),(R u37 (R u1 Z1672 1) 37),(R Z2644 u116 116),(R (R Z3966 u32 32) u79 79)⟩,⟨(R Z508 u76 76),(R u37 Z1875 37),Z2859,Z4123⟩,⟨(R u91 Z971 91),Z2057,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),(R u91 Z971 91)⟩,⟨Z1288,(R u110 Z2375 110),Z3525,Z1288⟩⟩,⟨⟨(R Z188 u76 76),Z1737,(R u101 (R u85 Z2736 85) 101),Z4008⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 Z1934 101),(R u57 Z2924 57),Z4163⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2117,Z3262,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u92 (R u91 Z1421 91) 92),Z2402,Z3644,(R u92 (R u91 Z1421 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1517,Z2486,Z3821⟩,⟨(R u1 Z417 1),Z1787,Z2796,(R Z4066 u32 32)⟩,⟨(R Z801 u32 32),(R u101 Z1997 101),(R u121 Z2945 121),(R Z801 u32 32)⟩,⟨(R u21 Z1140 21),Z2221,Z3326,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1574 u27 27) u32 32),(R Z2590 u116 116),(R Z3946 u32 32)⟩,⟨(R u12 Z472 12),(R (R Z1839 u44 44) u164 164),Z2838,Z4086⟩,⟨(R Z906 u20 20),Z2033,(R u57 Z3111 57),(R Z906 u20 20)⟩,⟨Z1221,(R u110 Z2361 110),Z3491,Z1221⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1698 65) 101),Z2650,(R Z3971 u79 79)⟩,⟨(R u12 Z516 12),(R u101 Z1890 101),(R (R Z2885 u64 64) u184 184),Z4131⟩,⟨Z985,(R u57 Z2070 57),Z3193,Z985⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2385,Z3550,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z288,Z1752,Z2753,(R Z4021 u20 20)⟩,⟨(R (R Z693 u46 46) u142 142),(R u101 Z1941 101),(R u57 Z2928 57),(R (R Z693 u46 46) u142 142)⟩,⟨(R u21 Z1080 21),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3294,(R u21 Z1080 21)⟩,⟨(R u92 (R u91 Z1429 91) 92),Z2413,Z3665,(R u92 (R u91 Z1429 91) 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1524 u32 32),(R u121 Z2516 121),Z3866⟩,⟨(R u65 Z440 65),Z1798,Z2804,(R Z4070 u32 32)⟩,⟨Z823,Z2016,(R u121 Z2980 121),Z823⟩,⟨(R u85 Z1157 85),Z2254,Z3359,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u91 Z1586 91),Z2594,Z3951⟩,⟨Z476,Z1848,Z2842,Z4105⟩,⟨Z925,Z2046,(R u121 Z3132 121),Z925⟩,⟨Z1228,(R u110 Z2367 110),Z3501,Z1228⟩⟩,⟨⟨(R u12 Z159 12),Z1723,Z2658,(R Z3981 u20 20)⟩,⟨(R Z538 u27 27),(R u101 (R Z1904 u69 69) 101),Z2901,Z4139⟩,⟨(R Z1038 u116 116),Z2086,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z1038 u116 116)⟩,⟨(R u92 Z1325 92),Z2390,Z3603,(R u92 Z1325 92)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1757,Z2767,(R Z4025 u20 20)⟩,⟨Z734,(R u37 Z1961 37),(R u121 Z2932 121),Z734⟩,⟨(R u85 Z1103 85),(R u110 Z2161 110),Z3304,(R u85 Z1103 85)⟩,⟨(R u21 Z1455 21),Z2425,Z3696,(R u21 Z1455 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1490 85),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3757⟩,⟨Z396,Z1770,Z2778,(R Z4030 u20 20)⟩,⟨(R u12 Z782 12),(R u37 Z1974 37),(R u121 Z2937 121),(R u12 Z782 12)⟩,⟨(R u85 Z1111 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3317,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z43 1),Z1540,Z2551,(R Z3903 u32 32)⟩,⟨Z459,Z1810,Z2814,(R Z4075 u32 32)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2022,(R u121 (R u91 Z3038 91) 121),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1170 85),(R u110 (R u101 Z2304 101) 110),Z3428,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1649 92),Z2639,Z3960⟩,⟨Z504,(R Z1869 u116 116),Z2855,Z4113⟩,⟨Z936,Z2053,(R u121 Z3150 121),Z936⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u110 Z2372 110),Z3521,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z180,Z1729,(R u37 (R u21 Z2716 21) 37),Z3996⟩,⟨(R u12 Z567 12),(R u37 Z1912 37),(R Z2910 u116 116),Z4152⟩,⟨(R u85 Z1062 85),(R u121 Z2106 121),Z3259,(R u85 Z1062 85)⟩,⟨(R u92 (R u91 Z1375 91) 92),Z2398,Z3639,(R u92 (R u91 Z1375 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1506,(R u110 Z2476 110),Z3816⟩,⟨Z405,Z1775,Z2793,(R Z4035 u32 32)⟩,⟨(R u12 Z790 12),(R u101 Z1987 101),(R u121 Z2942 121),(R u12 Z790 12)⟩,⟨(R u21 Z1130 21),Z2218,Z3322,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1551,(R (R Z2565 u58 58) u178 178),Z3942⟩,⟨Z469,Z1817,Z2829,Z4081⟩,⟨Z901,Z2029,Z3052,Z901⟩,⟨(R (R Z1203 u20 20) u32 32),(R u110 Z2356 110),Z3471,(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u37 (R u1 Z1677 1) 37),(R Z2645 u116 116),(R Z3968 u79 79)⟩,⟨(R Z511 u76 76),(R u37 Z1878 37),(R (R Z2880 u64 64) u184 184),Z4124⟩,⟨Z972,Z2059,(R (R (R Z3180 u58 58) u64 64) u190 190),Z972⟩,⟨Z1293,(R u110 Z2379 110),Z3545,Z1293⟩⟩,⟨⟨(R Z270 u5 5),Z1749,(R u101 (R u85 Z2742 85) 101),(R Z4017 u20 20)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u110 (R u101 Z1936 101) 110),(R u57 Z2925 57),Z4164⟩,⟨Z1076,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3263,Z1076⟩,⟨(R u92 (R u91 Z1422 91) 92),Z2404,Z3645,(R u92 (R u91 Z1422 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1518,Z2488,Z3823⟩,⟨(R u1 Z421 1),Z1791,Z2797,(R Z4067 u32 32)⟩,⟨Z817,(R u101 Z1998 101),(R u121 Z2977 121),Z817⟩,⟨(R u21 Z1142 21),Z2222,Z3327,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u91 Z1580 91),(R Z2591 u116 116),Z3948⟩,⟨(R u12 Z473 12),(R (R Z1842 u44 44) u164 164),Z2839,Z4095⟩,⟨Z921,Z2042,(R u57 Z3112 57),Z921⟩,⟨Z1223,(R u110 Z2362 110),Z3495,Z1223⟩⟩,⟨⟨(R u12 Z146 12),(R u101 (R u65 Z1703 65) 101),Z2652,(R Z3972 u79 79)⟩,⟨(R u12 Z517 12),(R u101 Z1894 101),Z2888,Z4132⟩,⟨(R u92 Z1026 92),(R u57 Z2074 57),Z3206,(R u92 Z1026 92)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2386,Z3551,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z292,Z1753,Z2764,(R Z4022 u20 20)⟩,⟨(R (R Z696 u46 46) u142 142),Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z696 u46 46) u142 142)⟩,⟨(R u21 Z1081 21),Z2152,Z3298,(R u21 Z1081 21)⟩,⟨Z1447,Z2414,Z3666,Z1447⟩⟩⟩,⟨⟨⟨Z35,Z1529,Z2537,Z3868⟩,⟨(R u65 Z441 65),Z1799,Z2806,(R Z4071 u32 32)⟩,⟨(R (R Z826 u76 76) u79 79),Z2017,(R u121 Z2981 121),(R (R Z826 u76 76) u79 79)⟩,⟨(R u85 Z1158 85),Z2260,Z3378,(R u85 Z1158 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1588,(R (R Z2615 u59 59) u179 179),Z3952⟩,⟨Z478,(R Z1865 u116 116),Z2849,Z4106⟩,⟨Z927,Z2048,(R u121 Z3137 121),Z927⟩,⟨(R u57 Z1242 57),(R u110 Z2368 110),Z3505,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z164 u20 20),Z1724,Z2659,(R Z3982 u20 20)⟩,⟨(R u91 Z554 91),Z1905,(R Z2906 u116 116),Z4140⟩,⟨(R u21 Z1046 21),(R u121 Z2093 121),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1046 21)⟩,⟨(R u92 Z1328 92),Z2391,Z3608,(R u92 Z1328 92)⟩⟩,⟨⟨Z365,Z1758,Z2768,(R Z4026 u20 20)⟩,⟨Z743,(R u37 Z1969 37),(R u121 Z2933 121),Z743⟩,⟨(R u85 Z1104 85),Z2167,Z3305,(R u85 Z1104 85)⟩,⟨(R u85 Z1475 85),Z2435,Z3697,(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1493 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3765⟩,⟨Z401,Z1771,Z2790,(R Z4031 u20 20)⟩,⟨(R u12 Z784 12),(R Z1983 u167 167),(R u121 Z2939 121),(R u12 Z784 12)⟩,⟨(R u85 Z1112 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3318,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z45 1),Z1541,Z2560,Z3909⟩,⟨(R u12 Z460 12),Z1811,Z2815,(R Z4076 u32 32)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2023,(R u121 Z3039 121),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1171 85),(R u110 (R u101 Z2307 101) 110),Z3430,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1656,(R Z2641 u116 116),(R Z3962 u79 79)⟩,⟨Z505,(R Z1870 u116 116),Z2856,Z4115⟩,⟨(R (R Z957 u20 20) u27 27),Z2054,Z3155,(R (R Z957 u20 20) u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u110 Z2373 110),Z3522,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z183,Z1732,(R u37 (R u21 Z2719 21) 37),Z3998⟩,⟨(R u12 Z570 12),(R u101 Z1932 101),(R Z2911 u116 116),Z4153⟩,⟨(R u85 Z1064 85),(R u121 Z2109 121),Z3260,(R u85 Z1064 85)⟩,⟨(R u91 Z1384 91),Z2399,Z3641,(R u91 Z1384 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1507,(R u110 Z2477 110),Z3817⟩,⟨Z406,Z1782,Z2794,Z4049⟩,⟨Z792,(R u101 Z1995 101),(R u121 Z2943 121),Z792⟩,⟨(R u21 Z1131 21),Z2219,Z3323,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1569,(R Z2588 u116 116),(R Z3943 u20 20)⟩,⟨(R u12 Z470 12),Z1818,Z2830,Z4082⟩,⟨Z903,Z2030,Z3105,Z903⟩,⟨Z1215,(R u110 Z2358 110),Z3488,Z1215⟩⟩,⟨⟨(R u65 Z129 65),(R u37 (R u1 Z1678 1) 37),Z2646,(R Z3969 u79 79)⟩,⟨Z512,(R u37 (R Z1888 u5 5) 37),(R (R Z2881 u64 64) u184 184),Z4126⟩,⟨(R u91 Z980 91),Z2064,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),(R u91 Z980 91)⟩,⟨Z1294,(R u110 Z2380 110),Z3546,Z1294⟩⟩,⟨⟨Z284,Z1750,(R u101 (R u85 Z2745 85) 101),(R (R Z4019 u20 20) u32 32)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u101 Z1937 101),(R u57 Z2926 57),Z4167⟩,⟨(R u21 Z1077 21),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3292,(R u21 Z1077 21)⟩,⟨(R u92 (R u91 Z1425 91) 92),Z2409,Z3661,(R u92 (R u91 Z1425 91) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1519,(R u57 Z2490 57),Z3825⟩,⟨(R Z429 u137 137),Z1796,Z2798,(R Z4068 u32 32)⟩,⟨Z818,(R u101 Z2000 101),(R u121 Z2978 121),Z818⟩,⟨(R u21 Z1144 21),Z2250,Z3328,(R u21 Z1144 21)⟩⟩,⟨⟨Z88,Z1583,Z2592,Z3949⟩,⟨(R u12 Z474 12),(R (R Z1843 u44 44) u164 164),Z2840,Z4099⟩,⟨Z922,Z2043,(R u57 Z3117 57),Z922⟩,⟨Z1226,(R u110 Z2365 110),Z3496,Z1226⟩⟩,⟨⟨(R u12 Z150 12),(R u101 (R u65 Z1704 65) 101),Z2653,(R Z3979 u79 79)⟩,⟨(R u12 Z519 12),(R u101 Z1895 101),Z2899,Z4134⟩,⟨Z1027,(R u57 Z2076 57),Z3211,Z1027⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2388,Z3598,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z298 u69 69),Z1754,Z2765,(R Z4023 u20 20)⟩,⟨Z730,(R u37 Z1959 37),(R u121 Z2930 121),Z730⟩,⟨(R u21 Z1083 21),(R u110 Z2154 110),Z3299,(R u21 Z1083 21)⟩,⟨(R u21 Z1449 21),Z2416,Z3668,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1530,Z2541,Z3896⟩,⟨(R u65 Z447 65),Z1800,Z2811,(R Z4072 u32 32)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2019,(R u121 Z2982 121),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1159 85),Z2276,Z3422,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1592 91),(R (R Z2616 u59 59) u179 179),Z3953⟩,⟨Z479,Z1866,Z2850,Z4107⟩,⟨Z929,Z2049,(R u121 Z3138 121),Z929⟩,⟨(R u57 Z1245 57),(R u110 Z2369 110),Z3506,(R u57 Z1245 57)⟩⟩,⟨⟨Z173,Z1726,Z2661,(R Z3987 u32 32)⟩,⟨(R u91 Z558 91),(R u37 Z1906 37),(R Z2907 u116 116),Z4141⟩,⟨(R u21 Z1050 21),(R u121 Z2096 121),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1050 21)⟩,⟨Z1339,Z2392,Z3613,Z1339⟩⟩,⟨⟨Z366,Z1760,Z2770,(R Z4027 u20 20)⟩,⟨Z777,(R u37 Z1970 37),(R u121 Z2934 121),Z777⟩,⟨(R u85 Z1106 85),Z2170,Z3306,(R u85 Z1106 85)⟩,⟨(R u85 Z1482 85),Z2444,Z3703,(R u85 Z1482 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
