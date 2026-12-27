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
private def s2510005 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117658213859356) (lf 57349) (lf 57349)) (lf 8707709976289488437388) (lf 53331750412361) (lf 9298240007368015970476)) (node (node (lf 9887797121271134789636) (lf 13087703092) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 16644473000) (lf 51682885648406) (lf 2056371)) (node (node (lf 5838659591) (lf 139652339056726) (lf 5838659591) (lf 5838659591)) (lf 1597507) (lf 1135030266031145116) (lf 9445881521099734106302)) (node (lf 55528894341157) (lf 468418346611163204) (lf 130307497681061) (lf 3277119))) (node (node (node (lf 1409359877) (lf 14227767326) (lf 1409359877) (lf 1409359877)) (lf 1450033) (lf 123709085573321) (lf 140203907735727)) (node (node (lf 7674566190327676371080) (lf 14228676692) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094124061) (lf 9076770979996205891734) (lf 16712130775)) (node (node (lf 10404368998033204142098) (lf 15772467302) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 55531042021381) (lf 69825364451359) (lf 1157564759124345056)) (node (lf 56628003266567) (lf 972891882211803272) (lf 131407143526599) (lf 3178833))) (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (lf 3557187603) (lf 8855446076609906966728) (lf 508967238281003056)) (node (node (lf 10403111059) (lf 16912449603) (lf 10403111059) (lf 10403111059)) (lf 103916399665309) (lf 1117015867454570696) (lf 17114833147)) (node (node (lf 2214846493) (lf 139654620758136) (lf 2214846493) (lf 2214846493)) (lf 8412670172895966150788) (lf 1144037465621479630) (lf 3293453)) (node (lf 792726454291169416) (lf 5436448837) (lf 66527500738633) (lf 3244399))) (node (node (node (lf 13356032135) (lf 12080971828) (lf 13356032135) (lf 13356032135)) (lf 9002857884217955877012) (lf 5704925252) (lf 1007667)) (node (node (lf 46732801187861) (lf 125358553464916) (lf 46732801187861) (lf 46732801187861)) (lf 69823216705567) (lf 15101288605) (lf 2089087)) (node (lf 6509830161) (lf 118210990497927) (lf 1859683) (lf 3309863)) (node (lf 4094042157) (lf 6375989319) (lf 68727060930637) (lf 123154966773776)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 53331750395977) (lf 62129856897103)) (node (node (lf 918828892453707908) (lf 123157382692916) (lf 918828892453707908) (lf 918828892453707908)) (lf 8254890043) (lf 119311441748167) (lf 9224480056518695862450)) (node (node (lf 117657878806662) (lf 15772418144) (lf 117657878806662) (lf 117657878806662)) (lf 811075) (lf 1826911) (lf 9408965512754617893054)) (node (lf 95119098552453) (lf 114912455614661) (lf 1099008066820260004) (lf 3227973))) (node (node (node (lf 4630683653) (lf 15435874334) (lf 4630683653) (lf 4630683653)) (lf 7583703085) (lf 123709085573265) (lf 131407143362735)) (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570860061) (lf 119311441764553) (lf 16577781975)) (node (node (lf 88521223397517) (lf 16107044971) (lf 88521223397517) (lf 88521223397517)) (lf 117111747322053) (lf 69825364353055) (lf 3195139)) (node (lf 11342766215) (lf 876623) (lf 1108016365720846502) (lf 3211615))) (node (node (node (lf 4764803079) (lf 14228414548) (lf 4764803079) (lf 4764803079)) (lf 1532083) (lf 6107603027) (lf 132507192107217)) (node (node (lf 7748434236364146507923) (lf 116561655005256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 139100905971885) (lf 6376087579) (lf 17114816699)) (node (lf 2214846481) (lf 56630687899719) (lf 53332622835744) (lf 3277079)) (node (lf 483375) (lf 14027432133) (lf 893035) (lf 3187075))) (node (node (node (lf 4899020807) (lf 14228455508) (lf 4899020807) (lf 4899020807)) (lf 1564839) (lf 14564368595) (lf 67076786634802)) (node (node (lf 117108525670547) (lf 131955623329876) (lf 117108525670547) (lf 117108525670547)) (lf 17114325167) (lf 15101239501) (lf 69827176546366)) (node (lf 10805805200) (lf 127007486173319) (lf 8634112179769926238370) (lf 3244331)) (node (lf 7315234853) (lf 7449731087) (lf 110016382146554406048989228) (lf 15771762704)))) (node (node (node (node (lf 1597573) (lf 138548935098396) (lf 1597573) (lf 1597573)) (lf 11879702695) (lf 62127843418129) (lf 69826438291535)) (node (node (lf 113811198713999) (lf 15772057652) (lf 113811198713999) (lf 113811198713999)) (lf 16845873339) (lf 135804250415303) (lf 16980549861)) (node (node (lf 2214764553) (lf 139653010145376) (lf 2214764553) (lf 2214764553)) (lf 1859779) (lf 53332690001999) (lf 141304358969585)) (node (lf 125905424130181) (lf 114912455614601) (lf 1099008066820014244) (lf 3227975))) (node (node (node (lf 13221568645) (lf 16643981342) (lf 13221568645) (lf 13221568645)) (lf 132503030849705) (lf 114912724066449) (lf 9372026984762365821102)) (node (node (lf 3422724115) (lf 15436636262) (lf 3422724115) (lf 3422724115)) (lf 4094009373) (lf 136903762043081) (lf 17249018073)) (node (node (lf 52229017165847) (lf 16912449643) (lf 52229017165847) (lf 52229017165847)) (lf 117111478853765) (lf 123710025195735) (lf 3293443)) (node (lf 15503515783) (lf 1794253) (lf 62129454243941) (lf 3195235))) (node (node (node (lf 4765048839) (lf 15436374118) (lf 4765048839) (lf 4765048839)) (lf 33538661834773) (lf 14430150867) (lf 1153054011731837136)) (node (node (lf 5704425491) (lf 126457259802696) (lf 5704425491) (lf 5704425491)) (lf 1135011022429913244) (lf 2056411) (lf 8389607532)) (node (lf 53328528793617) (lf 56630687883271) (lf 15101272273) (lf 3293467)) (node (lf 1433773) (lf 15906480325) (lf 1941739) (lf 10939924496))) (node (node (node (lf 9740205138888510980100) (lf 15436415078) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819259543) (lf 119311307415701) (lf 2007251)) (node (node (lf 117110136348821) (lf 123159664394326) (lf 117110136348821) (lf 117110136348821)) (lf 4228259873) (lf 15101173917) (lf 141304358953199)) (node (lf 417827) (lf 8486466154191170060422) (lf 55531981545509) (lf 3178801)) (node (lf 12685025453) (lf 16040730831) (lf 132507057823949) (lf 10469269532)))) (node (node (node (node (lf 1335443) (lf 12080021534) (lf 1335443) (lf 1335443)) (lf 11745419407) (lf 62128917192721) (lf 140203907735783)) (node (node (lf 2951695242168969052168) (lf 139650057355316) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 16845856923) (lf 122609976533143) (lf 16443547829)) (node (node (lf 1476558856) (lf 131956697071716) (lf 1476558856) (lf 1476558856)) (lf 55531042054213) (lf 53332689936415) (lf 141304224751841)) (node (lf 6641602578041397330052) (lf 7969930299079227113608) (lf 495453140528414758) (lf 3195211))) (node (node (node (lf 11074183301) (lf 1376419) (lf 11074183301) (lf 11074183301)) (lf 132503030800529) (lf 132506252353737) (lf 62129856946225)) (node (node (lf 3025491222364862709779) (lf 16107044931) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 68723570810925) (lf 136904298930377) (lf 8389615707)) (node (node (lf 2287540397372235497486) (lf 136355548954736) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 125908377182341) (lf 140202833862863) (lf 3178761)) (node (lf 11342766217) (lf 1794243) (lf 62129454243913) (lf 3178861))) (node (node (node (lf 10134610055) (lf 16644333688) (lf 10134610055) (lf 10134610055)) (lf 29140413874196) (lf 14430134419) (lf 1153054011731607728)) (node (node (lf 5704491029) (lf 138551887888456) (lf 5704491029) (lf 5704491029)) (lf 8523341883) (lf 14698569883) (lf 17249050875)) (node (lf 6509830173) (lf 118211393167559) (lf 15101206689) (lf 3309861)) (node (lf 1532079) (lf 1695823) (lf 1941613) (lf 13087408144))) (node (node (node (lf 110512261111941) (lf 16644374648) (lf 110512261111941) (lf 110512261111941)) (lf 1482921) (lf 52232641470535) (lf 2023635)) (node (node (lf 2080563219) (lf 15772336214) (lf 2080563219) (lf 2080563219)) (lf 4161241120) (lf 16980287645) (lf 140204578824415)) (node (lf 1466531) (lf 57729259987013) (lf 486445941139456068) (lf 3309875)) (node (lf 11611185293) (lf 16040845519) (lf 132507057627309) (lf 10469531676))))) (node (node (node (node (node (lf 155653) (lf 123155772080156) (lf 155653) (lf 155653)) (lf 1433647) (lf 62127843434569) (lf 9298226494919463764140)) (node (node (lf 86321394720901) (lf 109963242962996) (lf 86321394720901) (lf 86321394720901)) (lf 1531963) (lf 47834259308566) (lf 1859795)) (node (node (lf 10256777031044682629126) (lf 125359358771296) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 565315) (lf 1135030266031079580) (lf 9445881521099733975230)) (node (lf 55528894275589) (lf 468414498119122952) (lf 125909316706469) (lf 3350935))) (node (node (node (lf 2483101701) (lf 14362001438) (lf 2483101701) (lf 2483101701)) (lf 3288719377) (lf 132505178595529) (lf 132507191861423)) (node (node (lf 7674638247921714299016) (lf 14362001475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8389107771) (lf 9076798002144061472918) (lf 17114783975)) (node (node (lf 10404369013426501156891) (lf 131956831289446) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 97926090784102505085681668) (lf 69825364418639) (lf 1157563659344281824)) (node (lf 1324083581831888902) (lf 647245) (lf 127008828350631) (lf 3211601))) (node (node (node (lf 1006706695) (lf 1597603) (lf 1006706695) (lf 1006706695)) (lf 11289668610479358230546) (lf 8855446076609906966672) (lf 508967238012370992)) (node (node (lf 12013723795) (lf 16913031292) (lf 12013723795) (lf 12013723795)) (lf 139100906021045) (lf 1117015867454554312) (lf 16980599003)) (node (node (lf 18144022470673) (lf 139654889193596) (lf 18144022470673) (lf 18144022470673)) (lf 1630279) (lf 1843297) (lf 3293455)) (node (lf 385069) (lf 7315529805) (lf 66528037642313) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 1376323) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1564851) (lf 5704925204) (lf 811091)) (node (node (lf 46732801122309) (lf 126458065109076) (lf 46732801122309) (lf 46732801122309)) (lf 69823216607263) (lf 16980336853) (lf 69827243663423)) (node (lf 794657) (lf 127007083520135) (lf 6913040483) (lf 3326247)) (node (lf 3288702989) (lf 7449731143) (lf 68727060930605) (lf 125353990062096)))) (node (node (node (node (lf 1106053) (lf 15771861020) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 62127843418185) (lf 62129856897071)) (node (node (lf 17043571204103) (lf 125356405981236) (lf 17043571204103) (lf 17043571204103)) (lf 4228341811) (lf 119311441748119) (lf 16980582645)) (node (node (lf 2214780949) (lf 131956428636256) (lf 2214780949) (lf 2214780949)) (lf 1614019) (lf 53332690034775) (lf 141304359002361)) (node (lf 125905692598437) (lf 119310502125765) (lf 1062975421309026468) (lf 3293509))) (node (node (node (lf 4630814725) (lf 876574) (lf 4630814725) (lf 4630814725)) (lf 7583703057) (lf 132505178595473) (lf 140203773255855)) (node (node (lf 1204243) (lf 15301640259) (lf 1204243) (lf 1204243)) (lf 4094074925) (lf 136903762043093) (lf 2023655)) (node (node (lf 10537361549) (lf 16108052592) (lf 10537361549) (lf 10537361549)) (lf 125907840344261) (lf 105784551419033653416149022) (lf 3227907)) (node (lf 15503532199) (lf 12175328519692063703106) (lf 1108012517094375590) (lf 3244383))) (node (node (node (lf 1543626759) (lf 14362632278) (lf 1543626759) (lf 1543626759)) (lf 1466515) (lf 5704933395) (lf 141303419347153)) (node (node (lf 1220629) (lf 117661166649416) (lf 1220629) (lf 1220629)) (lf 139100905971869) (lf 549490837693284378) (lf 16846119099)) (node (lf 270367) (lf 47833655336967) (lf 6510215200) (lf 3293463)) (node (lf 876591) (lf 1712333) (lf 909419) (lf 3219847))) (node (node (node (lf 1140924421) (lf 14362673238) (lf 1140924421) (lf 1140924421)) (lf 1564823) (lf 117112149942421) (lf 2023669)) (node (node (lf 117110136283283) (lf 136353669906516) (lf 117110136283283) (lf 117110136283283)) (lf 139650796044462) (lf 16980386005) (lf 69827176415294)) (node (lf 15033704604) (lf 127008023044231) (lf 1876069) (lf 3260715)) (node (lf 4094009357) (lf 4058707078566841466894) (lf 110016824881924623630434348) (lf 138548129792016)))) (node (node (node (node (lf 1204359) (lf 139648446742556) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 62128917192777) (lf 69826438291503)) (node (node (lf 113261375774854) (lf 131953475846196) (lf 113261375774854) (lf 113261375774854)) (lf 12819325083) (lf 119311441649815) (lf 16980549845)) (node (node (lf 17593662603272) (lf 126459138850916) (lf 17593662603272) (lf 17593662603272)) (lf 1613893) (lf 69825498701911) (lf 141304358969569)) (node (lf 99517413499013) (lf 119310502125705) (lf 1892455) (lf 3293511))) (node (node (node (lf 10000375941) (lf 16912449566) (lf 10000375941) (lf 10000375941)) (lf 132503030849681) (lf 132506252353741) (lf 9372022478413690945710)) (node (node (lf 1812127763) (lf 876611) (lf 1812127763) (lf 1812127763)) (lf 8389107757) (lf 123709622493385) (lf 1153058410315284696)) (node (node (lf 52231030448159) (lf 16913358972) (lf 52231030448159) (lf 52231030448159)) (lf 125907571875973) (lf 140202833862875) (lf 3318163)) (node (lf 8486285992611741450374) (lf 1695939) (lf 66527500755045) (lf 3309923))) (node (node (node (lf 10134560903) (lf 1335403) (lf 10134560903) (lf 10134560903)) (lf 33538661720085) (lf 14698586323) (lf 1153054011731837104)) (node (node (lf 46732801122323) (lf 13422649416) (lf 46732801122323) (lf 46732801122323)) (lf 1135011022027194524) (lf 1794203) (lf 68727664902204)) (node (lf 6509830175) (lf 98530627489893313900199942) (lf 17248821465) (lf 3178789)) (node (lf 1417379) (lf 13758931085) (lf 1958123) (lf 11275468816))) (node (node (node (lf 110512261111943) (lf 1376363) (lf 110512261111943) (lf 110512261111943)) (lf 12013854871) (lf 16443416773) (lf 2007219)) (node (node (lf 117110136283269) (lf 125358687682646) (lf 117110136283269) (lf 117110136283269)) (lf 4094042145) (lf 16980385949) (lf 141304358887647)) (node (lf 811043) (lf 8486466157489704943750) (lf 59930430971973) (lf 3211569)) (node (lf 11879686285) (lf 14966972615) (lf 132507057823917) (lf 10940022812)))) (node (node (node (node (lf 1597587) (lf 548894) (lf 1597587) (lf 1597587)) (lf 16040452263) (lf 101553310987325458780586000) (lf 132507192058063)) (node (node (lf 2951695242168969035784) (lf 13422362691) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 9224227824150620029082) (lf 9076798002144061571270) (lf 16443416757)) (node (node (lf 2147663880) (lf 138553766936676) (lf 2147663880) (lf 2147663880)) (lf 46734143692805) (lf 69825498701855) (lf 141304224686305)) (node (lf 8412490009117514285188) (lf 936859236700815496) (lf 468430992672604198) (lf 3244363))) (node (node (node (lf 13221666949) (lf 12080021539) (lf 13221666949) (lf 13221666949)) (lf 1080961229026328744) (lf 123709085524113) (lf 62129856716849)) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (lf 68723570810909) (lf 1008925627905638600) (lf 8389615675)) (node (node (lf 3468132018089646800910) (lf 138554572243056) (lf 3468132018089646800910) (lf 3468132018089646800910)) (lf 7822338331541218279556) (lf 140202699612375) (lf 3211529)) (node (lf 11879653541) (lf 1925339) (lf 66527500755017) (lf 3309933))) (node (node (node (lf 11208351879) (lf 16912449571) (lf 11208351879) (lf 11208351879)) (lf 32988905898004) (lf 14698569875) (lf 1153054011597390000)) (node (node (lf 3556941829) (lf 139651399532616) (lf 3556941829) (lf 3556941829)) (lf 4228243487) (lf 16846119067) (lf 139105067180221)) (node (lf 53328528777233) (lf 127007486189767) (lf 17248821409) (lf 3326245)) (node (lf 1053944579064430754) (lf 5436465223) (lf 68727060930661) (lf 109960827043856))) (node (node (node (lf 110512261177481) (lf 16912810108) (lf 110512261177481) (lf 110512261177481)) (lf 2039989) (lf 52232641470487) (lf 2023603)) (node (node (lf 5838659603) (lf 131955757547606) (lf 5838659603) (lf 5838659603)) (lf 34088887386144) (lf 16980222109) (lf 140204578824383)) (node (lf 1859747) (lf 40136939708425) (lf 486445941139456036) (lf 3178813)) (node (lf 15906218149) (lf 16040714383) (lf 139104127590605) (lf 13087506460))))) (node (node (node (node (node (lf 155655) (lf 125354795368476) (lf 155655) (lf 155655)) (lf 3288719399) (lf 62128917192783) (lf 1957999)) (node (node (lf 95118293082253) (lf 116560312827956) (lf 95118293082253) (lf 95118293082253)) (lf 4228358203) (lf 51682885550102) (lf 1859763)) (node (node (lf 14429642899) (lf 126458870415456) (lf 14429642899) (lf 14429642899)) (lf 581699) (lf 1135026967093543068) (lf 9445881521099197104318)) (node (lf 10773132750418740527108) (lf 468418346611163144) (lf 130307497435301) (lf 3178821))) (node (node (node (lf 4630585349) (lf 15033171998) (lf 4630585349) (lf 4630585349)) (lf 7583703087) (lf 114912858284177) (lf 140203773452495)) (node (node (lf 7674638256168252850316) (lf 14362894422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33539064504349) (lf 9076798001593970114710) (lf 17114783959)) (node (node (lf 10404369013426366930962) (lf 138553901154406) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 97926681079912863791333380) (lf 52232641437727) (lf 3162371)) (node (lf 11745435815) (lf 745549) (lf 131407143297191) (lf 3293521))) (node (node (node (lf 1543577607) (lf 13423108168) (lf 1543577607) (lf 1543577607)) (lf 1482931) (lf 1728595) (lf 508966138500743216)) (node (node (lf 14161207443) (lf 17046683715) (lf 14161207443) (lf 14161207443)) (lf 139100906021021) (lf 1794139) (lf 16980598971)) (node (lf 2214846493) (lf 47834058006599) (lf 6510329936) (lf 3277077)) (node (lf 483373) (lf 7315497029) (lf 13282160193960349040712) (lf 3342703))) (node (node (node (lf 1122313) (lf 1597608) (lf 1122313) (lf 1122313)) (lf 1466535) (lf 46734747664404) (lf 811059)) (node (node (lf 83418980840616371454885892) (lf 14227955796) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11732696719070832476190) (lf 14698586269) (lf 69826438225983)) (node (lf 6509830161) (lf 127008023109831) (lf 106993846205060452603936802) (lf 3162411)) (node (lf 7315267629) (lf 5302181903) (lf 68726792429645) (lf 126453501706256)))) (node (node (node (node (lf 1204357) (lf 131951865233436) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 62128917192781) (lf 69826572574799)) (node (node (lf 9961593105863934074886) (lf 126455917625396) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4501284810151336230938) (lf 122610110881991) (lf 16712114405)) (node (node (lf 1543675913) (lf 136354475212896) (lf 1543675913) (lf 1543675913)) (lf 1630403) (lf 69825498701915) (lf 141304359002353)) (node (lf 99517145063557) (lf 110514274869385) (lf 1099004218327990436) (lf 3342661))) (node (node (node (lf 10000343173) (lf 1925150) (lf 10000343173) (lf 10000343173)) (lf 11216124826914795126800) (lf 123709085556937) (lf 9372026984762366017742)) (node (node (lf 1543675923) (lf 15302418532) (lf 1543675923) (lf 1543675923)) (lf 4094074909) (lf 123709622509769) (lf 2023639)) (node (node (lf 6936696433977169445004) (lf 16643981419) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 112713432342661) (lf 105785658228184424664121374) (lf 3252619)) (node (lf 127004935774343) (lf 1695949) (lf 1108016365720617126) (lf 3318163))) (node (node (node (lf 2617434119) (lf 15033720928) (lf 2617434119) (lf 2617434119)) (lf 12550824083) (lf 6107619411) (lf 141303419347121)) (node (node (lf 1946329107) (lf 123158724870216) (lf 1946329107) (lf 1946329107)) (lf 139100905906333) (lf 1827035) (lf 9372081034554964132026)) (node (lf 6509830175) (lf 56629748359175) (lf 15101321433) (lf 3195163)) (node (lf 876603) (lf 15906513101) (lf 876643) (lf 85771570872336))) (node (node (node (lf 4899020805) (lf 15033761888) (lf 4899020805) (lf 4899020805)) (lf 1368215) (lf 14564368581) (lf 2056437)) (node (node (lf 99516339626117) (lf 138552693194836) (lf 99516339626117) (lf 99516339626117)) (lf 4228358193) (lf 15101239453) (lf 69826371108926)) (node (lf 303139) (lf 7896134315035445444742) (lf 57731139264581) (lf 3309867)) (node (lf 7315365933) (lf 14027448519) (lf 110016824868412175078228012) (lf 139647641436176)))) (node (node (node (node (lf 1335431) (lf 1335326) (lf 1335431) (lf 1335431)) (lf 11879702671) (lf 53331750363153) (lf 110620845065368920025317422)) (node (node (lf 44533509398537) (lf 136351522422836) (lf 44533509398537) (lf 44533509398537)) (lf 16845889723) (lf 122609976631447) (lf 16980549813)) (node (node (lf 17593662603272) (lf 15301697636) (lf 17593662603272) (lf 17593662603272)) (lf 46734412161093) (lf 53332690001951) (lf 141304358904033)) (node (lf 125906229502117) (lf 119311039013061) (lf 61029942616135) (lf 3342663))) (node (node (node (lf 11074117765) (lf 17046683678) (lf 11074117765) (lf 11074117765)) (lf 97318390276241) (lf 123709085556881) (lf 1974385)) (node (node (lf 3422740499) (lf 1925187) (lf 3422740499) (lf 3422740499)) (lf 8389107741) (lf 136904298930389) (lf 2056315)) (node (node (lf 34636696838159) (lf 17046683755) (lf 34636696838159) (lf 34636696838159)) (lf 125908377247941) (lf 123710025162959) (lf 3326211)) (node (lf 11342766245) (lf 1794255) (lf 57731273498697) (lf 3342691))) (node (node (node (lf 11208302727) (lf 1925283) (lf 11208302727) (lf 11208302727)) (lf 32988906012708) (lf 14295916691) (lf 1085498367919390896)) (node (node (lf 1946329093) (lf 131954818023496) (lf 1946329093) (lf 1946329093)) (lf 1564735) (lf 14967070931) (lf 8389607484)) (node (lf 2214830097) (lf 98531217785703672605851654) (lf 15101272225) (lf 3195173)) (node (lf 1532077) (lf 1941709) (lf 1925347) (lf 98965710602256))) (node (node (node (lf 92918464454789) (lf 1925288) (lf 92918464454789) (lf 92918464454789)) (lf 12819161239) (lf 9002984002601856041108) (lf 2056439)) (node (node (lf 810733704834072708) (lf 126458199326806) (lf 810733704834072708) (lf 810733704834072708)) (lf 34088887386144) (lf 16980287693) (lf 141304358887615)) (node (lf 1351843) (lf 1646665) (lf 57731139018789) (lf 3244337)) (node (lf 15906250925) (lf 16040714439) (lf 139104396091597) (lf 11275567132)))) (node (node (node (node (lf 873787397950718084) (lf 1597470) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040583343) (lf 101553901283135817486237712) (lf 132507192058031)) (node (node (lf 97317584773257) (lf 13423370312) (lf 97317584773257) (lf 97317584773257)) (lf 1548349) (lf 8191327264458147414166) (lf 17114800375)) (node (node (lf 2147647496) (lf 139653278580836) (lf 2147647496) (lf 2147647496)) (lf 55530236715013) (lf 69825364451415) (lf 141303956250849)) (node (lf 8412526040113556504708) (lf 972888033719779464) (lf 495453140528185382) (lf 3293515))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 132505178546321) (lf 62129722499121)) (node (node (lf 12013707411) (lf 16643981379) (lf 12013707411) (lf 12013707411)) (lf 68723570745373) (lf 1117015867454570708) (lf 8523833435)) (node (node (lf 3468267126628559273998) (lf 139654083887216) (lf 3468267126628559273998) (lf 3468267126628559273998)) (lf 8412634141899923931268) (lf 140202699579599) (lf 3227913)) (node (lf 97318121808009) (lf 1053962173398220994) (lf 66528037642341) (lf 3342701))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (lf 12685058213) (lf 8043744303020015894674) (lf 1007715)) (node (node (lf 5704425477) (lf 117661971955796) (lf 5704425477) (lf 5704425477)) (lf 8523341871) (lf 15101288661) (lf 17249050861)) (node (lf 6509830173) (lf 113812943986823) (lf 141302345441489) (lf 3211559)) (node (lf 1417261) (lf 6376005711) (lf 62129722662989) (lf 116557896908816))) (node (node (node (lf 756683911430455428) (lf 17047027838) (lf 756683911430455428) (lf 756683911430455428)) (lf 2039977) (lf 52232641372183) (lf 2056419)) (node (node (lf 2080563207) (lf 136353804124246) (lf 2080563207) (lf 2080563207)) (lf 4161142816) (lf 1135030266031145164) (lf 140203773386943)) (node (lf 1351717) (lf 44535120453641) (lf 468429893160960036) (lf 3277117)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 139104127590573) (lf 109961632350236))))) (node (node (node (node (node (lf 548871) (lf 126454307012636) (lf 548871) (lf 548871)) (lf 4228259887) (lf 62127843434513) (lf 69826572574823)) (node (node (lf 112710479126669) (lf 117659824472116) (lf 112710479126669) (lf 112710479126669)) (lf 4094124083) (lf 122610110882003) (lf 1728691)) (node (node (lf 14429642887) (lf 15033262176) (lf 14429642887) (lf 14429642887)) (lf 680003) (lf 1135030265628426396) (lf 9445881518900173848766)) (node (lf 10773348923200854310916) (lf 468418346611146760) (lf 1099008066820260036) (lf 3195205))) (node (node (node (lf 2483200005) (lf 15301640222) (lf 2483200005) (lf 2483200005)) (lf 3288702993) (lf 132506252353743) (lf 140203773452463)) (node (node (lf 7674638256168252850312) (lf 15033172035) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723570860085) (lf 123709622509781) (lf 2089207)) (node (node (lf 1286173) (lf 139653412798566) (lf 1286173) (lf 1286173)) (lf 97926681115943859833552900) (lf 69825364418591) (lf 3187075)) (node (lf 127005338443943) (lf 647235) (lf 1108016365720846534) (lf 3342673))) (node (node (node (lf 2617319431) (lf 14227767331) (lf 2617319431) (lf 2617319431)) (lf 12148170899) (lf 5839167571) (lf 141303419363565)) (node (node (lf 14161240211) (lf 17047249022) (lf 14161240211) (lf 14161240211)) (lf 103915996946589) (lf 6376087635) (lf 17114816731)) (node (lf 53328528793629) (lf 56630151028807) (lf 6510329888) (lf 3211543)) (node (lf 876589) (lf 486432745389064204) (lf 1925227) (lf 3252619))) (node (node (node (lf 1140924423) (lf 13423149128) (lf 1140924423) (lf 1140924423)) (lf 1466519) (lf 5704810516) (lf 679987)) (node (node (lf 99516339626131) (lf 15772319828) (lf 99516339626131) (lf 99516339626131)) (lf 17114325179) (lf 16980336797) (lf 69827176546398)) (node (lf 123705863938193) (lf 118211393151111) (lf 15504023779) (lf 3195179)) (node (lf 4094009381) (lf 7449862223) (lf 68726792429613) (lf 9664552976)))) (node (node (node (node (lf 1335429) (lf 136349911810076) (lf 1335429) (lf 1335429)) (lf 7449600047) (lf 53331750395921) (lf 69826572574767)) (node (node (lf 113809185431687) (lf 12080472116) (lf 113809185431687) (lf 113809185431687)) (lf 12819341499) (lf 122610110881943) (lf 16712114389)) (node (node (lf 2214780937) (lf 138553498501216) (lf 2214780937) (lf 2214780937)) (lf 1728707) (lf 53332690034719) (lf 141304359002337)) (node (lf 125906229469349) (lf 119311039013063) (lf 9003074083391570215076) (lf 3211591))) (node (node (node (lf 11074084997) (lf 16107044894) (lf 11074084997) (lf 11074084997)) (lf 97318524493969) (lf 132505178579145) (lf 8855513644349823500462)) (node (node (lf 1812111379) (lf 15435874371) (lf 1812111379) (lf 1812111379)) (lf 8389107765) (lf 136904298930391) (lf 2039929)) (node (node (lf 34636831121431) (lf 16644923512) (lf 34636831121431) (lf 34636831121431)) (lf 125908377215173) (lf 105785658223678075989245982) (lf 3260675)) (node (lf 15503581351) (lf 1679555) (lf 9076870067985174806694) (lf 3342687))) (node (node (node (lf 4764917767) (lf 15302156388) (lf 4764917767) (lf 4764917767)) (lf 1482805) (lf 5839151123) (lf 132507057660081)) (node (node (lf 3556941843) (lf 125357748158536) (lf 3556941843) (lf 3556941843)) (lf 851282596235411612) (lf 1794259) (lf 2072701)) (node (lf 2214846481) (lf 56630687948871) (lf 15101321377) (lf 3244315)) (node (lf 10994736881380318609442) (lf 1679557) (lf 1007723) (lf 9663922192))) (node (node (node (lf 4899086345) (lf 15302197348) (lf 4899086345) (lf 4899086345)) (lf 2023591) (lf 14564368533) (lf 2007267)) (node (node (lf 117108525670533) (lf 139652204838996) (lf 117108525670533) (lf 117108525670533)) (lf 4228358177) (lf 16980385997) (lf 141304358985967)) (node (lf 319523) (lf 8486430125394151096454) (lf 59930162520101) (lf 3326251)) (node (lf 11879686309) (lf 14966989007) (lf 139104396091621) (lf 10469228572)))) (node (node (node (node (lf 1597575) (lf 1376286) (lf 1597575) (lf 1597575)) (lf 16040468655) (lf 62127843385361) (lf 110621361578709332567638062)) (node (node (lf 1771031555610981269512) (lf 138550545711156) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 12550824091) (lf 118211661586583) (lf 16443547861)) (node (node (lf 2147663892) (lf 15772450916) (lf 2147663892) (lf 2147663892)) (lf 55530505183301) (lf 69825498701903) (lf 141304224751857)) (node (lf 125906229436549) (lf 972891882211819716) (lf 495453140528414790) (lf 3162443))) (node (node (node (lf 13221601413) (lf 1376291) (lf 13221601413) (lf 13221601413)) (lf 132503030833321) (lf 132505178579089) (lf 62129856946257)) (node (node (lf 5570224147) (lf 1597547) (lf 5570224147) (lf 5570224147)) (lf 33538661785629) (lf 136903762026697) (lf 8523849851)) (node (node (lf 52231030431767) (lf 17047576702) (lf 52231030431767) (lf 52231030431767)) (lf 125907840311429) (lf 140202833862871) (lf 3350935)) (node (lf 11879653543) (lf 1925327) (lf 66528037642343) (lf 3211625))) (node (node (node (lf 13355786375) (lf 16107462768) (lf 13355786375) (lf 13355786375)) (lf 32988906012692) (lf 14698602707) (lf 9445818464107209818288)) (node (node (lf 3557007381) (lf 136352864600136) (lf 3557007381) (lf 3557007381)) (lf 4228341791) (lf 16846151899) (lf 8389492796)) (node (lf 270365) (lf 98531217821735768159698950) (lf 17248821457) (lf 3227941)) (node (lf 1925293) (lf 15906480269) (lf 2056427) (lf 9664225296))) (node (node (node (lf 110510650499205) (lf 16107503728) (lf 110510650499205) (lf 110510650499205)) (lf 1107989973884518550) (lf 1761367) (lf 2023651)) (node (node (lf 1237015) (lf 14362173526) (lf 1237015) (lf 1237015)) (lf 4161241136) (lf 14295867549) (lf 141304358756543)) (node (lf 1368227) (lf 44535120453701) (lf 59930162274341) (lf 3277107)) (node (lf 12684992677) (lf 13893165199) (lf 139104396091565) (lf 98966515908636)))) (node (node (node (node (lf 1089541) (lf 13422362654) (lf 1089541) (lf 1089541)) (lf 16040452239) (lf 101553901350691461298487312) (lf 140203907735759)) (node (node (lf 6493974569610265067656) (lf 14227767363) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094124085) (lf 9076798002144061571222) (lf 16712130791)) (node (node (lf 10404224882845128286226) (lf 15435915366) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 55531042086981) (lf 52232909938719) (lf 1157564759124410592)) (node (lf 1368103) (lf 972891882211819656) (lf 495452590436827174) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 548899) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3959857203) (lf 132506252353681) (lf 508967238281003088)) (node (node (lf 14161191059) (lf 16644595832) (lf 14161191059) (lf 14161191059)) (lf 95509714816837451367415836) (lf 1117012018962530504) (lf 8523833403)) (node (node (lf 1318945) (lf 138555109113976) (lf 1318945) (lf 1318945)) (lf 8412670170696942895236) (lf 1008928926708973774) (lf 3293449)) (node (lf 11342749833) (lf 1679437) (lf 62129454227529) (lf 3211631))) (node (node (node (lf 13355901063) (lf 17046986878) (lf 13355901063) (lf 13355901063)) (lf 12148056213) (lf 1744981) (lf 1007699)) (node (node (lf 5704687637) (lf 123159530176596) (lf 5704687637) (lf 5704687637)) (lf 8523341855) (lf 16980386011) (lf 9445872513900345131196)) (node (lf 270353) (lf 127008023060679) (lf 9445746397715736690848) (lf 3227943)) (node (lf 3288703013) (lf 7449747535) (lf 62129722662957) (lf 117657408552976))) (node (node (node (lf 900812293645844612) (lf 12080144436) (lf 900812293645844612) (lf 900812293645844612)) (lf 16711590057) (lf 51682885648454) (lf 2056403)) (node (node (lf 5838725143) (lf 138552827412566) (lf 5838725143) (lf 5838725143)) (lf 4026925088) (lf 1008926177527169180) (lf 9445881521099734106334)) (node (lf 29140078338053) (lf 44535120437257) (lf 486445941139210276) (lf 3211583)) (node (lf 15906218125) (lf 1712209) (lf 130307497500845) (lf 116558702215196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11fa4a2c34908fd 0x14fa4a3c34f0a22 0x1a1c26a8277092a 0x252606f811689ab) (w 0x12024a5c6b70dd5 0x197c230494d888e 0x197c375494f8da2 0x1a6434d834092a3)) (q (w 0x255628a848492a7 0x126a4abc0df04ad 0x16424acc6a50a7a 0x61a2c5c58b0cde) (w 0x2439287270ea6 0x19ec34285a88b23 0x257630386e892b7 0x257e33c867f0dfd))) (q (q (w 0x118a4b0c06f0235 0x1a9424f4963888e 0x127c354836e92cb 0x1adc36a4967893a) (w 0x127433c84a292d3 0x128e29a8359093b 0x25ae079833108e9 0x222a4aac0ff12a9)) (q (w 0x25b644988970bde 0x22124b7c5630b2d 0x25c644a8883096e 0x1aca4b9c7cb0f31) (w 0x1a3c35949758d16 0x25e638586b292ef 0x11fa4bdc36100c5 0x198c2be497d8cc6)))) (q (q (q (w 0x26062f7858692ff 0xd7c35481ab0b55 0x26161af85aa9307 0x1b9a4c3c35f0941) (w 0x197c37349898d6e 0x11924c6c47f1317 0x1adc374498f888e 0x264e36086de9323)) (q (w 0x1d324cac5b31205 0xb5417e474d8f96 0x236438588da932f 0x1cce399874a9333) (w 0xeac3b687ad0f39 0x18840ed474b839e 0xfa44c6499b8ba6 0xd8400e43e587ca))) (q (q (w 0x73c39b876e87d3 0x2636332857c8edf 0xef24cec6070dd9 0xe7a4cfc4e509ee) (w 0x724d0c39d0792 0x16b245fc859117e 0x26960d589a38d56 0xfa2173c2e703b5)) (q (w 0x1af437543e9861a 0x26a63338464934f 0x18ca3b6c76d039d 0x198412c49ab87ea) (w 0x17dc11b865a935b 0x26c64a88480935f 0x207640a881d0039 0x1b524d9c2ad04ad))))) (q (q (q (q (w 0x176c36b49b58576 0x26e60d5886a936f 0xe824ddc4d10d11 0x25a24dec3ff00ca) (w 0x8ac17f49bf855e 0x270e0d588689383 0x163236cc6d90d11 0x1b2c34449c5865e)) (q (w 0x27263338256938f 0x1b524e5c4130a91 0x25cc3df49cd855e 0x267a4e7c6150756) (w 0xb7c17e499f861a 0x274e36086fe93a3 0x1da44eac7c70e55 0x7ec30049d78012))) (q (q (w 0x76a4ecc5870b1a 0x1e6a4edc2c30592 0x27561d5800913aa 0x1e6a4eec33913b1) (w 0x19742bd49df8f8e 0x278e289847e93c3 0x11824f2c31908c1 0x17ec2c349e78626)) (q (w 0x934362868893d3 0xb1416681da93d7 0x86610c809293db 0x32239ac7370e69) (w 0x198c2bc4737848e 0x92434449ef88c2 0x161a4f9c6cb13e3 0x1b424fac4610626)))) (q (q (q (w 0x1b0c34449f78d6e 0x27ee070846293f3 0x151a4fec1630a8d 0x280640c89ff829a) (w 0x1aca501c31908cd 0x104c2a54a058d1a 0xfb42fc83bc940f 0x282618686590ca6)) (q (w 0x1c1c505c50913f9 0x7d43284a0d84d2 0x1a7c5064a0f8cb2 0x123437f4a0d8b4a) (w 0x123433686b29423 0x9a4509c7070e02 0x1a3c25586b2942b 0x286615782f8942f))) (q (q (w 0x286e3288a0f0c05 0xbfa50ec6c903b5 0x178c3694a1f855e 0x288e07f811a9443) (w 0x46a512c163143d 0x10642a44a2781ee 0x28ae06c87f69453 0x22516c3ff0a95)) (q (w 0x161a395c72d0e56 0x6ac43e472d8d1a 0x118a506ca0d145f 0x28ce12c8a318cce) (w 0x2182506c9bf1419 0x176c3684a3584f6 0x28e613d8898946f 0x28360d58a0d1469)))))) (q (q (q (q (q (w 0x206251dc1ab1469 0x176c46a4a3d92aa 0x115c4e34a3f919e 0x220c18c888a9483) (w 0x29162ec86549487 0x3dc08b4a4787fe 0x292e1e286d09493 0x119a526c3ff0ca9)) (q (w 0x69c0ed4a4f8196 0x275e4eb81ce94a3 0x21da529c0df08cd 0x58c4338a55940e) (w 0x21f252cc71114af 0x198412b4a5b8e22 0x273415780df14bb 0x1a22530c86114bf))) (q (q (w 0x2982126c6c9049a 0xe02531c27b0356 0x1da40e74a658826 0x299e16a87088ed3) (w 0x29a6231865f0da1 0x15e2535c6610da1 0x4fc08e4a6d8cba 0x1e6e3cd83aa94df)) (q (w 0xb0616382c103b5 0x1184538c65f0da9 0x29560b18a5494e7 0x294a53ac163140d) (w 0x16fc1c04a778632 0x1c4449d4a798632 0x1c5c49e4a7b8e16 0x266253dca7b1286)))) (q (q (q (w 0x26660b18a7b140e 0x1a2c3608a110d65 0x29ee46d88d91423 0x8440ed86c513e1) (w 0x29f60bb8659141e 0xc6423380df1471 0x266453d8a15123a 0x2856032811c9333)) (q (w 0xd7c2d2869f1331 0x28e60d5887a9333 0x76c4f5c45913d5 0x29ee0c8818b003a) (w 0x69c53d86dd0b11 0xc34385893710fa 0x168c03081770d3e 0x69e4cc8a390d1a))) (q (q (w 0x37c53dc31308cd 0x9fc0da88990b1a 0x69c508887d0d1a 0x169434f89991472) (w 0x58c2a441a78b46 0x28464d482589333 0x1fa53fc51b102d 0x37c12c407f805e)) (q (w 0x2a0e0b1854a9503 0x2662515c0df1455 0x69c209899994fe 0x1f4a0d3c1ab14c6) (w 0x17f42c44a8580de 0xd7c0d38866950f 0xf2c53e41a78356 0x175c36183bd10ee))))) (q (q (q (q (w 0xc3435882650d12 0x1c5c43b4a898d16 0xc3454489669517 0x168c2d280610d3e) (w 0x1aca544c36506be 0x1a2c2448a8b9516 0x2a2e3458a8a951b 0x2a2c24684931511)) (q (w 0x6ac0d3869f151a 0x123633086ea834f 0x1c9639387250011 0x28e2393c14d1065) (w 0x151a0d3ca63034e 0x37c4b14a3982b2 0x2a2607b848494c7 0x151a545c6b7146d))) (q (q (w 0x2a3e3848a8d8a12 0x2a0250ec5d71439 0x28ea548c16d02e2 0x69e0d389b914c6) (w 0x1c024dcc2490535 0x111c2414a3b8d82 0xdb425b88689527 0x272c4334a95861a)) (q (w 0x69c2898a9506b6 0x1a7c03084770d66 0x28ec43e81630d16 0x2a5634f85a504d2) (w 0x29f454bc44513c5 0xfb443e887714fb 0xd0c186836d076e 0x1841348a3b08ee)))) (q (q (q (w 0x23bc53e88e89533 0x2a6425b838f11ce 0x1acc0d385a30686 0x169434582691476) (w 0xe3e0d58a950d3e 0x21a453ec4ab10d5 0x1acc0d3838f0356 0x270a1c7c68b0d3e)) (q (w 0x11444b341a7834e 0x9b4435835f06ca 0x29f40d58061061a 0x259e28485130356) (w 0x21dc43381631395 0xe3c0d389670e2e 0x2a5c36c49678356 0x259c1af886b0686))) (q (q (w 0x168c34f81ab04ca 0x1c2c517838f0d16 0xce42c6438f871e 0x259e06d811c8db3) (w 0x270e12b86610da9 0x1a2453ec23d04ad 0x95a54ac4530d8e 0x205a54bc0d70576)) (q (w 0x3fc40b4a99829a 0x6ac1c7887a9537 0x9b4546849e953b 0x69c34f84ab08a2) (w 0xb5417c4a9f82c6 0x150c39087091543 0x144c43e4aa382c6 0x296c5514aa590d6))))))) (q (q (q (q (q (q (w 0x1a7c36a86b50d6e 0xabc1f9838f0b4a 0x92c3444a5b953a 0x296c4304aa388aa) (w 0x53440c4a5b84f6 0x296e0d58a5a954f 0x2834554c27d10f5 0x21821c7c38f14b6)) (q (w 0x2a7c1b64a0d84fa 0x296e030838f061a 0x2a9254fc27d1469 0xe8419483bd152a) (w 0x152c2a3806507fe 0x168c18680d7023a 0xabc0b1827d06be 0x1a7c52d84b7071e))) (q (q (w 0x1fd454f81a70d1e 0x69c1c7827d133e 0x69e54e827d10ea 0x1a221c7c451093d) (w 0x1b4a14bc299052e 0x1ea214cc5e30572 0x14bc2d1c3ab12e6 0xb440ea82d28a5f)) (q (w 0xdb425c886c85a3 0x1c1c33683f30d66 0x1b4a169ca130e02 0x9a41694973855e) (w 0x184186869f0356 0xb4e51781a70b4a 0x267e2c683d10b11 0xbfa509c45108e9)))) (q (q (q (w 0x21b252dc2b502ae 0xb4c51787130356 0xb7c37542d3834e 0x19942bd4a2f8a4e) (w 0x19641e68652952b 0x6400a8108953b 0xd2429384849557 0x120c3318596955b)) (q (w 0x2ac606c8962955f 0x16aa559c6070dcd 0x42255ac69f0ace 0x126a55bc00d0016) (w 0x14c424d4ab98a6a 0x11642504abb88ae 0x2afe3568105157b 0x2082560c0ff1065))) (q (q (w 0x158c2cc4ac381fe 0x1e1e3e58786958b 0x1d2a563c3f50c61 0x16a2564c6110c26) (w 0x19742cb4acb8ace 0x109c29a855e959b 0x2b462ed86d2959f 0x15fa569c3430b5d)) (q (w 0xdfc2bf4ad58bb6 0x2b661a4848495af 0x169a1c7c4a7071d 0x1f41cf4adb8c0a) (w 0x2b7e2f786de95bb 0x2b86474860711c5 0x16aa571c5271295 0x19f43804ae580ae))))) (q (q (q (q (w 0x2ba635185aa95cf 0x222575c4390cb1 0x1cd40044aed87ae 0x2bbe35185a88e6b) (w 0x16aa578c5370939 0x1672579c5670d52 0xba41734af58692 0xba61b1839e85cf)) (q (w 0x190257bc53712c9 0xa443444af98c0e 0x2bf621f80a895f7 0xd2457fc5630b35) (w 0x28be35b8a2e9603 0x161a11dc1ef0475 0x2b6a581c5f10656 0x149c40c4adb8686))) (q (q (w 0x2c1e2b385a6960b 0x1c1c38186211439 0xeac4ef87889613 0x19d43834789864a) (w 0x7e40cd47058e0a 0x16c10c419b806a 0x66e0ba819a80b7 0x18ca10cc5d70d99)) (q (w 0x174c31646338ba6 0xdce18683728c5b 0xdba317c5d30c5d 0xc442b4436f861a) (w 0xdb6186836c8ad3 0xd0222ec30f08b9 0xc2c4a943418616 0xcee185833a8d9b)))) (q (q (q (w 0xcfa19ec30b0679 0x12b4251433f8616 0x6ce0bb81b28947 0x18c21b8c30d06e1) (w 0x174430046318ba6 0x180e2e886028c03 0x6720ccc1750331 0x174c4d5419d82ea)) (q (w 0x254e3508a168e0f 0x17b24d5c5d3158d 0x17242f545ed8b92 0x17a62e485e88bd7) (w 0x90a0b7c16f0345 0xc0c19341a382e2 0xc9618183248487 0xd5a193c30506a5))) (q (q (w 0xc141aa4353860a 0x6160b6818486ab 0xc8a1abc5cb0c2d 0x172c30a43238606) (w 0x15962e685648c2b 0x27120c3c16d030d 0x1a4454346178d2e 0x1b6634b86d8938b)) (q (w 0x2ab24efc5b51601 0x19e426a4a1781fe 0x75e0eb8a0889ab 0x27721f2c52307c9) (w 0x172c56449dd8d2e 0x16460b685909413 0x22398c7310011 0x1cbc00447298e52)))))) (q (q (q (q (q (w 0x1cbe3b281ce8013 0x73a3b2c767039d 0x1ddc0d141cf8ed6 0x68e3bc81a28ecf) (w 0xeaa3b5c7970755 0x1e741d547778f32 0xeae3cf83aa8ef3 0x15923cbc7b50ac9)) (q (w 0x1ecc2b247998f62 0x1cbe3e4872e8acb 0x1d523b5c7c90ed5 0x1f2c39447558f96) (w 0x1d963e587648e53 0x1e623bbc7cb0eed 0x1f1c39e47998f96 0x1d5e3e387568e7b))) (q (q (w 0x1e423afc7c70ebd 0x1f0c00447918f8e 0x73e3e181ce8013 0x1d0239fc7ad0e7d) (w 0x1eb43a147418f5a 0x1d463d687508e87 0x1e4a3c5c7ad0f15 0x1eb43d247938f5a)) (q (w 0x1cc63d687308f3b 0x1d6a3bcc7ad0ef1 0x1e0c3b1475b8f06 0xece1d9801c8ec7) (w 0x72187c30f0039 0x22dc00e430b8616 0xc06180801c8f07 0x72186c30d0039)))) (q (q (q (w 0xebc00e43118622 0xee61dc801c875f 0x723cfc8650039 0x227400e47a5915a) (w 0x1ec6450801c8f5b 0x723d9c8c30039 0x22ec00e47b5918e 0x1f1e452801c8f87)) (q (w 0x723e4c8b10039 0x220400e47cb9152 0x1f663ec801c90cb 0xef200ec7fb0039) (w 0x210c1de401b8036 0x4600883bc8ff7 0x1fea00bc0170779 0x5ec2b443bd90aa))) (q (q (w 0x1e0e42987828ad3 0xc42180c8410601 0x5cc3cb431182f6 0x15960b985648f2f) (w 0x1e7a0b9c1730f31 0x213c3d247999072 0x1e9642287ac8f3f 0x1eca3d6c8490f61)) (q (w 0x217c3da47b190ba 0x1ed642b87c28f67 0x1f223e1c84b0f8d 0x21343e547c790a2) (w 0x1f2e41e88648f93 0x723e8c7d10fb1 0x199412c401d8fe6 0x1b5c2ec858e8fb3))))) (q (q (q (q (w 0x210e4c682548ff7 0x215615682af1021 0x2196120823f13ad 0x220621c832f0741) (w 0x4400b801b117d 0xab417f489d925e 0x229635585aa9143 0x14e400b48a98356)) (q (w 0xb7c17c48ad8a66 0x22de21c839e9163 0x223245dc2ad1161 0x1caa461c8830692) (w 0x1204242844f0696 0x224c303888c918f 0x275e11582fc931b 0x2a1e44985bd1115))) (q (q (w 0x2ab648e85bd1279 0x2b1e46d85c11239 0x2b2641385c1103d 0x2c062de85c3119d) (w 0x2c2e48d85bd1275 0x2c362d985bd1245 0x2c3e15782b50fed 0x2c4644185c11115)) (q (w 0x2c4e48d85c111b1 0x186458ac1ab0b51 0x2c663538567162f 0x11d258dc6050dd1) (w 0x1e141914b1d8952 0x15ec32e86d0963f 0x112c22489d49643 0x2c8e06c846693ab)))) (q (q (q (w 0x1c0a592c9a904ad 0x14344d34b278d82 0x101420683aa9653 0x2cb637186689657) (w 0x2cbe59586bd0dcd 0x1282598c5dd0c7d 0x143c2a34b338cfe 0x181428486fe966b)) (q (w 0x2ce63728548966f 0x1d2608180090e91 0x292259dc0cb08c9 0x14342a34b3d827e) (w 0x2d063528b26967f 0x2d0e06880f9022d 0x19025a2c53b1139 0x1df25a3c6050bbe))) (q (q (w 0x1d123bec2bf039e 0xd644ac47458012 0x2d2e06687309693 0x158c5a6c6070b2d) (w 0x2d462bb8644969f 0x24dc00880170f65 0x20c03b80a896a7 0x2d5e206854a96ab)) (q (w 0x46a5acc2e10dd5 0x172c31f4b5b81fa 0x41c3d94b5d8b92 0x2d862ed857896bf) (w 0xc0c18488ab1182 0x173c369893096c7 0x1adc5684b658b92 0x2da62ed8b2096cf)))))))) (q (q (q (q (q (q (q (w 0x1b525b5c5cf0da1 0xaa61548b6d8d76 0x1ba24b5c69b12d5 0x11825b7c2070412) (w 0x4725b8c3070606 0x9141304b738196 0x1dac3dc85ea96eb 0x18543734b778b92)) (q (w 0x1dc25bcc65d0ac6 0x1dac3d04b7b8e5e 0x126a20ec41d0f43 0x127a5bec6a906be) (w 0x274a5bfc4510952 0x17342bd4b818e1a 0x2e163868b409707 0x1ec25c3c6650b35))) (q (q (w 0x2daa5c4c107020a 0x78436b4b6b8b92 0x179418f89ee9717 0x2e3e1518b6c971b) (w 0x166a072c74501c9 0x8145624745809e 0x158c2bd4b918412 0x119c18f89d49727)) (q (w 0x165a5cacb7108c6 0x2e661f08b9787ce 0x1dd23a2c04d0e89 0x186432c47758e56) (w 0x2e762b185789737 0x2e7e2e785cb0dcd 0x2e8616c86bf0dd5 0x1d125d1c35f0b4d)))) (q (q (q (w 0x10f41cd4ba58ac6 0x2ea614e82f8974f 0x145c2a483df0dcd 0x2e0e2e48b829757) (w 0x2eb62f381e10da5 0x1b4a2b7c56f0cd1 0xf41854a6d94da 0xa8c16b82f8975f)) (q (w 0x2ece20a83869763 0x1e7a5d6c9e11759 0x2ed6008801b002e 0x1c8a5c5c1e51715) (w 0x2ede38187090c32 0x2ee622884a9130d 0x16b25ddc51b1295 0x2eba5dec6a50c32))) (q (q (w 0x142424e4baf82ea 0x27ba5e0c0f7177f 0x2efa5e1c3c10786 0x1ad43844bbf8686) (w 0x2f1e16d82fc978b 0x2f262e485cd0af1 0x140a5e5c6bf0dd1 0x274a5e6c475079e)) (q (w 0x17dc4c94bcf8c3e 0xb2634a82c917a3 0x253a5e9c01b0619 0x17a25eac3c10786) (w 0x12925ebc7790f76 0x16a25ecc70904ea 0xb7417e4bdb8c32 0x18740d785a897bb))))) (q (q (q (q (w 0xb2638682c897bf 0x6c00880170f85 0x1e041724be191f2 0x129434185a68f03) (w 0x1c225f1c35f0c32 0x169c13a8be58cfa 0x1aa430c8bbd17c6 0x41c250427586be)) (q (w 0x12925f1c6ad06c2 0x2e843a54be788a2 0x2fae224846097d3 0x2eb60f281df1759) (w 0x2df25f6c31d0705 0x12725bec4a908a2 0xd7c1cf4bef8686 0x108c217889c97e3))) (q (q (w 0x11d41e7833c97e7 0x2fde00680eb17eb 0x2fe623085730da1 0x151a5fdc3dd0a8d) (w 0x5c5d74bfd8a36 0x145c286877897ff 0x145c286879a9803 0x24dc00d8b529807)) (q (w 0x3016388895296a7 0x1912603c70b1325 0xfb42204c098bb6 0x103e207854a9817) (w 0x3dc606c3430949 0x129434185aa981f 0x304e2ed89ee9823 0x305607880f30039)))) (q (q (q (w 0x2f4e1ac836117a5 0x24ac00d80170f69 0x3066595854a982f 0x25aa60dc0eb0619) (w 0x1ae43684c1d88a2 0x308615982fe983f 0x26864d083410739 0x15a260ac0eb1829)) (q (w 0xc41cb45698baa 0xd041cb4c23873e 0x309e0758474984b 0x274c614c21d0c5d) (w 0xf546034c2b9682 0x30be35b895c985b 0x145c6018791064d 0x30ce26882189863))) (q (q (w 0xd8461ac1070939 0x30e622c830e986f 0x1bb261dc61f1435 0x1aca61ec51b05be) (w 0x18c261fc69d0e22 0x1bc5d94c4187e2 0xe041f085489767 0x31163ad81849887)) (q (w 0x46a621c4011885 0x88c5e34c4780d2 0x312e5c882fc9893 0x15e25cbc347172d) (w 0x227a626c3170bca 0x5f40e04c4f96e2 0x314e1a3838098a3 0xc9a5cccb990a91)))))) (q (q (q (q (q (w 0x1e2c3dd4c5580a2 0x7b401485e9064a 0xc7c4a74c5788c6 0x1ae436a4c598bca) (w 0x2fee5fd854a98b7 0x7025bdcb7b0459 0xf6c2cb4c5d80ca 0x2e665cc8c5f87be)) (q (w 0x226a630c7bf06ad 0x318e18283030702 0xbfa632c6190ca9 0x14642a44c67844e) (w 0xd7c0d58bbc98d3 0x31ae29d849a977b 0x119a636c1e90309 0x16a2637c32101ba))) (q (q (w 0x1a7437085a705a6 0xfcc24c836c85a7 0xec42804c7180be 0x145440b45018a0e) (w 0x58420a85488a0f 0x31d632f894498e7 0x262263bc4210abd 0xfcc1b94c798c0e)) (q (w 0x31f6347847498f7 0xe0a63fc6a71475 0x1545724c818632 0x2b962f8865a80ab) (w 0x1fd2641c2af136d 0x16f443b4c8589f2 0x16940d94c8790de 0x1912644c0610436)))) (q (q (q (w 0x14542a34c8b8832 0x18241a38596991b 0x2cd43ad8b2a991f 0x324619081850a96) (w 0x324e43385bb10e1 0xc925fcc6b717f1 0x21da192c7250f0a 0x325e4388c958b6e)) (q (w 0x151264cc51b1395 0x6542c44c9b8a2a 0x170c43b4c9d8be6 0x169c0d385a8993f) (w 0x328e28a85489943 0x1cb2652c5670b11 0x11442504ca78ace 0x32ae07387989953))) (q (q (w 0x2ad2656c4b110cd 0xc645914caf8362 0x32ce0f48b769963 0x231c07d81010e69) (w 0xfaa65ac79b0756 0x18341a283e587ca 0x32de3ab879a87d7 0x15f265cc69d164d)) (q (w 0x29fc43e4cbb8632 0x32f621c865a94ff 0x15ea65fc1071951 0x32aa660c5630b62) (w 0x142c2a34cab81da 0xacc5c582fe9987 0x12b421c855e9717 0x131e2638462998b))))) (q (q (q (q (w 0xc1c663c0df08c9 0x159c3444cc98606 0x45a666c68d1997 0x33460ac8ccf81ae) (w 0x2992669c163022d 0x299618183050b86 0x17bc45585c10af1 0x335618483030bb2)) (q (w 0x169a66bccc9113d 0x1a8c3128cd986b6 0x1a8c30c86fe99b7 0x337e3548ba299bb) (w 0x338618383050905 0x338e30f85390e09 0x339600d80110601 0x662673c0e11365))) (q (q (w 0x1aa44c34ce983f6 0x33ae1978474930f 0x17d4612cc231849 0x33b665e8439095a) (w 0x33be24f83f30941 0x33c635084ab093d 0x1aca65cc70b1971 0xf3c23a4cf38d3e)) (q (w 0x33de157825499eb 0x2a7267cc36512b1 0x18142cb4cfb846e 0x126c02f849e99fb) (w 0x34061b3849c99ff 0x1a8422884ab19fd 0x19411c81c09a07 0x12bc38e86b29a0b)))) (q (q (q (w 0x17bc2c44d078d42 0x342e19d858c9a13 0x1c0a686c5ff0331 0x1a74614c6ff1852) (w 0x22e411c86589a1f 0x105420986050fae 0xc141c0859707fe 0x2c72688c3090606)) (q (w 0x1a5c6754b1d88a2 0x344e30f870499d7 0xd8c2b381ad15d1 0x34560ab82f895d3) (w 0x339268bc14b05f1 0x195a672c8b5002e 0x7fc3004d198426 0x347622a8cea9a37))) (q (q (w 0xe0a68fc5670b19 0x2b7a690c303060a 0xd7c2d64adf8d22 0xacc5104d238d52) (w 0x8ac20b86429443 0x349e22b8cfe9a4b 0x10de21b80870151 0x34a636082cb15bd)) (q (w 0x2dea695c4230cb1 0x152a41fc8b3107e 0xe5a4dec11d137a 0x2dee1ac8423065e) (w 0x194a696c17d0b15 0x57417c4d2f8c46 0x34ce1b7849a9a63 0x127a69ac15305f1))))))) (q (q (q (q (q (q (w 0x1a0c2c34d3788ae 0x163467485869a73 0xe8269dc6710d06 0x17643224d3d8872) (w 0x260634889809a7f 0xd5a6a0c6ad04ed 0x51445d4d43841a 0x351629b86fe9177)) (q (w 0x2d325e7c539179d 0x165a5a6c309060a 0x3fc40d4d478b76 0x228c18283070906) (w 0x33943658aa29a93 0x62c19a8baf03b6 0x22d442085890b0e 0x27cc6724d4b8d2e))) (q (q (w 0x352c2f985f103b6 0x16a41b2836b0c3a 0x21042b3869715e6 0x6ac22886ad116a) (w 0x15f411c8c5093e7 0x3484032806f0fae 0x6ac4f988ab0b82 0x27ce43183090606)) (q (w 0x344432a8cd50e3d 0x1d8c3e283570dc2 0x181410683ff02de 0x165c2cd8c630472) (w 0x16ec690806f0fae 0x22e443189f3115e 0x12a4453889b14ca 0x1c1d38305094e)))) (q (q (q (w 0x313c6a486af0612 0x27ce16582608faf 0x1c541d684271875 0x4400d87ac94cb) (w 0x30e2579c8e7002e 0x1aa424e849f06d6 0x30ee10b86309873 0xe841fa805706e5)) (q (w 0x1a8c2d34c4f872e 0x2ee63548bb898a3 0x16b24f8c6ab13e1 0x25da2d6c6190d46) (w 0xf40cc4977896a 0x166c106816e99ab 0x159c4544ce58b2e 0x35262f086d09a23))) (q (q (w 0x1f3a647c5b9191d 0x1cd26a5c16502a6 0x5a6a6c0d301c6 0x248a6a7c421085a) (w 0x31fa6a8c5bb0b86 0x4460b4c7f85ce 0x5046674c179256 0x219643282569aa7)) (q (w 0x31ae352845718d5 0x15224dac6b71369 0x3fc2404d5582a2 0x7026acc4471aaf) (w 0x356e03a8189046a 0x18ba6aec1e90dad 0x9526afc21f07f6 0xd526aec2b91aba))))) (q (q (q (q (w 0x5c467b4d6187b6 0x26c26b1c83b02da 0x20da4d8c52705be 0x51417c483784f2) (w 0x30762548c1c9acb 0x55c6b3c2b505f1 0x26c607f89b09ad3 0x1202565c1af1595)) (q (w 0x6544e2498b9316 0x11442548cea9ad7 0x18643518a3a9adb 0x35c60b2854a9adf) (w 0x16842524d738832 0x159c5d145a18d12 0x35d61e283809747 0x12926bbc3d10675))) (q (q (w 0x1b9a6bcc7090cfe 0x4726bdc6b70a26 0xfd41b64d7d82aa 0x181431f4d7f8b52) (w 0x358e41b8d629b03 0x32326c1cd7f1151 0x187c6954c8d829a 0x6b41b185aa9a57)) (q (w 0x361e06582589b0b 0xb4a6c4c4b7187d 0x12e43594d8b8c32 0x20dc548883a9b1b) (w 0x363e28989fc9523 0x1522565c6ab1595 0x1fc26c8c50907fe 0x5c412c80d709f2)))) (q (q (q (w 0x216c548884702da 0x5b641b883b1ac6 0x260a0b8c2ad04b5 0xfc431947f18ace) (w 0xcea41bc6530cb6 0x10cc32d483b807a 0x181452648478bea 0x59c21d8b5490b7)) (q (w 0x159618485649307 0x5ca3cbc3090f2d 0xf5c68d41738612 0x2a463458c06949b) (w 0x35ba603c45119e1 0x12cc4404cf18e1a 0x2bfe2d98afe9103 0x2e9268dc5b31589))) (q (q (w 0x1a7c6504d638b66 0x2c5e3518b169943 0x32fa666c69f1999 0x1c346944cbf8d5a) (w 0x2dee2548b7a9a53 0x2e4a5a7c5b1169d 0x1a6c5fb4b938b66 0x31260a78c4897ef)) (q (w 0x30aa532c3b714c9 0x16f45b04c2b8d4a 0x2f663528bd896c3 0xfaa610c2291841) (w 0x1aa42d043eb8a46 0x2ede3518bb68b43 0x2fda676c71b19d9 0x100c1f54bf788aa)))))) (q (q (q (q (q (w 0x1f8c2d987e487d7 0x2af605d8abc9adf 0x2d2e0b680d51695 0x9625ffc01b17fd) (w 0x5b41924d938306 0x365638789d2864b 0x120a41dc3cf1075 0xd246cbc44f01f6)) (q (w 0x8b441f87749b33 0xd242cb477582da 0x2ed26cdc563107f 0x1a9c3444bb5922e) (w 0x198c2314d9d8d82 0x3686023816e9b3f 0x14b26d1c0fb0901 0x120a3d4c7770f52))) (q (q (w 0x17742bc4da58692 0x36a633183171b4f 0x1292079c0f31835 0x118260dc6a508ae) (w 0x56c2a54dab9496 0x146c28a89009b5b 0x208c28988349b5f 0x170446a4daf9b5e)) (q (w 0x20d2580cb011232 0x189c4d14db192d2 0x1bc437786889b67 0x36d62ed8cc08de3) (w 0x2b426dbc5151059 0x56c3f749e193c2 0x5443e6415b8f9e 0x274a0adc15b028e)))) (q (q (q (w 0x14dc2524db98e16 0x8343214dbb8d4a 0xacc36a4dbd840a 0x319e0af8c669b7f) (w 0x370602980570939 0x15ec1e285df0e95 0x2aea6e1c16d0afa 0x1b9a6e2c6a906be)) (q (w 0x262a6e3c6bd0a3a 0x12026e4c0ff0a4e 0xd526e5c0ff0a3e 0x148c3a54dcd8f2a) (w 0xe026e7c16d0a3a 0x8fc4ab4dd18b82 0x374e0a5811a92af 0x1c5c4ba4dd581fe))) (q (q (w 0x5b450449758d42 0x1c960b687249413 0x1ca2004c16d0011 0x5b44ea472982da) (w 0x1cd60b6873493ab 0x1cc2395c16d0e55 0x5b43b6473182da 0x1dbe0b6876e8edb)) (q (w 0x1cba3b4c16d0ed1 0x5b43b2472f82da 0x73e0b681ce8ecb 0x2e52463c16d118d) (w 0x5b43a44b9582da 0x2fa60b68be88e93 0x1df23a5c16d0e95 0x5b4072477d82da))))) (q (q (q (q (w 0x32d60b68cb481cb 0x3532432c16d10c9 0xb7c68b416d82da 0x375e16f8d349a9b) (w 0x5ba6ecc7310ed9 0x1d146edc7310ec2 0x89c3a54ddd815a 0x159c58a4227883a)) (q (w 0x7ec0f786549bbf 0x1c439287389bc3 0x1da43af816e9bc7 0x36e634e8db89bcb) (w 0x1f226f3c4130c85 0x242400d8011002e 0x17d421786509bd3 0x37b639a83aa9bd7))) (q (q (w 0x11643568105093d 0x37c62f7865a9bdf 0xb46f9c3cb0731 0x1fba6fac32919ea) (w 0x1ffa6fbc14902aa 0x5dc5284df981ae 0x30e41b7849c94a3 0x95c01385909bf7)) (q (w 0x3fc08b459184aa 0x9526ffc14b1bfb 0xdac2d54e018302 0x1e6a701c6a9035a) (w 0x1852702c5110a16 0x3844e14e078412 0x382e17387089c13 0x16ba706c3151bd9)))) (q (q (q (w 0x1aac6ef4e0f8356 0x384602b836c9bbf 0xd5258ac6ab1629 0x20b2709c79b0f22) (w 0x52408d4e158a4e 0x386606f81189c2f 0x106a53dca7b0b15 0x144c29183c30f42)) (q (w 0x2be44c586431b8e 0x262e45a85c70c0e 0x1a8468184511a65 0x38762f1874a9c37) (w 0x1a2270fc53f0e11 0x17542eb84510d5a 0x388e34d82451c43 0x1c02712c137022d))) (q (q (w 0x1cd46e64e278d46 0x9dc1a18a889b9b 0x38a627c880a9513 0xec19d4e2b9266) (w 0x162466a85869c5b 0x38be0a9882c99ab 0x52c4e84e3185fa 0x17542e98b149c67)) (q (w 0x12bc25c836c962b 0x38de0a582fc9c6b 0x262a71ccb1510e9 0x197441f859708fa) (w 0x16dc303895d0dda 0x8843f482391256 0xbf23f4ce391242 0x23e43f4822102be))))))))) (q (q (q (q (q (q (q (q (w 0xb7c41647e98d5a 0x38aa3f4c7e91317 0x24da715c2ad055e 0x2c923f4c7e90d4e) (w 0x1a5c18988e701be 0x17440dd85890b16 0x6ec2c44e3b8baa 0x38ec15789330d22)) (q (w 0x239a2eac5d50ba2 0x275271dce2b01be 0x58c08b8b991ac6 0xc8418f8e3b08c6) (w 0x158c2d988b50b8e 0x38ac4738e391242 0xabc49984f31212 0x119a71dc2ad1016))) (q (q (w 0x38ec2be8e3d84a6 0x248448b85630b66 0x175471588e71c72 0x175c29b87089c73) (w 0x262c49b4e3b8ba6 0x242471dce3b1c7f 0xbdc17f82d51c5e 0x38e63f482211c72)) (q (w 0xbfc32f812f0901 0x24cc41682af15a2 0x1c24387892b0a12 0x262c49b87010e2a) (w 0x8842e985d705aa 0x202c2798932825f 0x4bc17b82ad055e 0x884718412f8442)))) (q (q (q (w 0x24da718c12f1212 0x38c416a898b1c3e 0x245c71c88f9025e 0xedc2e985d70baa) (w 0x2242097c7e90776 0x4be09783b784f2 0xeee0f381ed0af5 0x174c2eb86a51a89)) (q (w 0x1fa615782f68bab 0x4be097827d125d 0x1dba48bc16305f9 0x1622497c29f0556) (w 0xacc3a5498b8d2e 0xb5407b82769a8b 0x38c638a86509c3f 0x1da2097c12f10e9))) (q (q (w 0x20b271cc1850eae 0x1a9c3804e418296 0x390e2e985d705aa 0x1f12722c6a70dfd) (w 0x182c3a54e478ede 0x392e35b86d29c93 0x1d82726c44508c5 0x1512727cce50e62)) (q (w 0x17743a54e518a26 0xc642324e538bbe 0x15e272bc0df1cab 0x37b2636c57d18da) (w 0x8fc12a4e59819e 0x145c30886e69cb7 0x397e1ff8a829cbb 0x4bc2e885d30caa))))) (q (q (q (q (w 0x2c92731c92b1cc3 0x20b2732c0df0632 0x39a61578e679a9a 0x612735c51d1bd9) (w 0xc645f54e6d8eb2 0x113428e847e9cdf 0x39a41db4e718692 0x24ac4848715126e)) (q (w 0x39ce39787b89cd3 0x107a73ac2410e91 0x39a443a47a18f42 0x37c12d4e639cc6) (w 0x174c09786529cd3 0x23e273bc92b0ba2 0x398c73b4e239c46 0x39de204854a9cc7))) (q (q (w 0x1b403487290ee5 0x39844844e79845a 0x194c49589330e36 0x17442e9892b1cc6) (w 0xb645e5412f825e 0x202e279880a8ba3 0x20b2495c76f1655 0x151a730c94d01fe)) (q (w 0x40439a4e2f9c5e 0xa9c3694e6381f6 0x55c4054e7b8d76 0x248658a89209cfb) (w 0x239a58ac70f1c85 0x38ea721c4eb1cc2 0x24ca71dc2d50d5a 0x2c5471f4e439c86)))) (q (q (q (w 0x1bb43038920962b 0x1752490c12f10ea 0x2c5449045d58e1e 0x390c47c85d5126e) (w 0x3922eac9331212 0x12422789218042 0x120408b82af056a 0x3fc17f8b15890a)) (q (w 0x22d4416814b1baa 0x1caa71fc5d51cc2 0x45c024844f0042 0x3fc3b484850902) (w 0x171c4168dd51762 0x89411485d5116a 0x38fe71f82f1025e 0x375407f8b1505f1))) (q (q (w 0x38fc730882d0296 0x242258ac5d5116a 0x2c5658a88f91c76 0x52c17c82af076d) (w 0x2c542ea8875105a 0x175634c858e876f 0x263a58ac22905ed 0x38bc1db4e3f8626)) (q (w 0x38be0b18a18876f 0x391270ace15076d 0x390e2e985d70e1e 0x24247218e15126d) (w 0x38561db85091266 0x24ca721c34b0e55 0x202a722c9091cfa 0xbe413c8891055a)))))) (q (q (q (q (q (w 0x391449988751c76 0x202e4848e1511f2 0x275243ac27910e9 0x119c519840d0056) (w 0x171c28b854b08c6 0x47402283b7116a 0x21d444880df022e 0x1d2a484c12f02c6)) (q (w 0xaac14f8e15844a 0x20b417c82fd0a32 0x37c38484c705aa 0x23e444889370d5a) (w 0x175c6db88751212 0x142445a85c70ba6 0x4bc0b18b57076e 0x36dc1db412f9016))) (q (q (w 0x4bc4738e231016 0xedc6db88f88b8f 0x95c06b8e28905b 0x1a4c710823d1c56) (w 0x239c2e38891105a 0x4be499880b025e 0x1c222e3c8751121 0xb5473389370d4e)) (q (w 0x174c2eb82af05f2 0x171c09783b70a12 0xf841c0412f9c82 0xb643b643b787ba) (w 0x2b344ae45c785ba 0x175e2238daa8ba7 0x1662405c76302dd 0x181c559882d8cba)))) (q (q (q (w 0x82c107859890eb 0x22d61ff83989123 0x27ea473c31912fd 0x190a47ccce70cce) (w 0x275a484c3e707ba 0x1c3c593493382be 0x1cd41a88482926f 0xa1c17b497f9cc6)) (q (w 0x1182566c1a30516 0x1d9c3344dab863e 0x26223b3c5cf039a 0x36de291847f07c6) (w 0xe741cd84390979 0x35866b0847e897b 0x1d9a710cdff102d 0x2f0c2a547678b9a))) (q (q (w 0x243b385471c0a 0x58c22381010e56 0xeac6e588168013 0x36ac54d8483069e) (w 0x21cc431844712fe 0xeac73783548ecf 0x26c440b43558f2a 0xd5639a83549c47)) (q (w 0x205a714c5e70da5 0x2e341aa80491baa 0x120c1f084f310f6 0x21b43b38a9b129a) (w 0x218c06880dd088e 0x388406c87f510e6 0x1cd46d583aa86ab 0x120c02485110a16))))) (q (q (q (q (w 0x58c004811b129a 0x344431887306aa 0x93c2238e2101ba 0xd5654d894c8013) (w 0x24a23b3c6bb0da5 0xdec1924dab8c7e 0x8ac3224e2b804a 0xf1425e807110ee)) (q (w 0x38ac433873b0782 0x194024837b0e52 0x1abc18988171baa 0x24431847708be) (w 0xd0c4b180d101ba 0x11842238a9b0906 0xf042a54009888e 0x38ee0cb8798897b))) (q (q (w 0x68a720c0ff1031 0x60412d41a38e62 0x37c2314e458556 0x399e22388611cc3) (w 0xacc71440098012 0x39f621c83969c53 0x16aa3b3c2a30ecd 0x1e841c34e7f8362)) (q (w 0x173c2e686689d03 0xf6c1f1863e9d07 0x2d6635f8b589d0b 0x3142743c60f0dd9) (w 0x1592744c6190ace 0x1a9c13b45658ef2 0x3a3627987fc9d17 0x17bc2c54e8f919a)))) (q (q (q (w 0x396e1538e5a9d23 0x3a4e16b82db0ed1 0x3a5648384f31011 0x3a5e351856717b5) (w 0x3a66444871b1125 0x24a269fc3ff1a7d 0x3a5c4494e9b9d2e 0x3a764458899111a)) (q (w 0x245449a8e9b123d 0x3a7e2b385869d37 0x27720edc12f03b5 0x4bc4f649dd825e) (w 0xb0609782c093db 0x286a4ecc12f13b1 0x4bc1734a1b825e 0x276e09789da85cf))) (q (q (w 0x5a008c12f0021 0x4bc00d4017825e 0x22b609788ac8037 0x31fa5e9c12f17a5) (w 0x4bc6a74c7f825e 0x2ffe0978bfe9a9f 0x2942705c12f1c15 0x2dac498412f825e)) (q (w 0x215c74b885094a3 0x3a860bb884f10be 0x1ec2751c0110f95 0x353c0088ea58036) (w 0x1f1a753c42d0842 0x3aa6008801b002e 0x22755c07b0731 0xd0c2414ead84f2))))))) (q (q (q (q (q (q (w 0x3ac612986d69d5f 0x2c82759c0df1031 0x14547594eb19d62 0x3a8e00b8ea29d6b) (w 0x17cc2c44eb78036 0xc4c3fd4eb98316 0x3af62f9858a9d77 0xa743fd4ebf8316)) (q (w 0xe8c1d2852c9d83 0x4400d87988a5b 0x2234068897e9d87 0x3ad44b14ec5888e) (w 0x3b1e3a28ce49d6b 0x120a764c2af0dad 0x46c765c7350092 0x111c0b180d11cc6))) (q (q (w 0x2dc428585110756 0x3b3622384610052 0x2a0a767c66104a9 0x111c2308ecd0782) (w 0x3b2c6ea4ecd92c6 0xeac22380d101fe 0x5c7524ecb8f52 0xaac3b64ea58022)) (q (w 0x37c44b4ed1853e 0x3b5615a87f49da7 0x3aca76bc0df1111 0x3b3418f8ecb0a4a) (w 0x258c230802916e2 0xc9276cc4471d5a 0x120c0868101070a 0x34476583e107ba)))) (q (q (q (w 0x11840148b711d9a 0xc9676c8963088e 0x1da439c8c4900e1 0x14b439587251baa) (w 0x3b1444687af06a2 0x3b1606883431a22 0x3fc73187af0a59 0x222c1598ec50906)) (q (w 0xc541e28ec90dae 0x2dc47668ed9064a 0x111c2308029171e 0x260048ead12c6) (w 0x258c004851f1d65 0x3b3c36a40099d5a 0x225a28fc577064b 0x111c0048ead1cc2))) (q (q (w 0x14b62b1857c8013 0x52c08b84f31455 0x3984444881901fe 0x139c6f44b71888e) (w 0x242c401861f09f6 0x2475a8b709d8b 0x63c68f40099d5a 0x19c08d4b718d32)) (q (w 0x8c411b81da9d6b 0x3aca766c1c11d97 0x3fc6a94eb3849e 0x3b6e0a081169db3) (w 0x158c6724edd81fe 0x152403288b49dbf 0x1d7476f48b5823a 0x28ec1fc853e9dbf))))) (q (q (q (q (w 0x85c4ed4ee1964e 0x10bc6f586df0cb6 0x72771c6950bea 0x3b96008801b002e) (w 0x15ea773c2791111 0x2e4417d4ee982fa 0x25347568e4085f7 0x8844cb40098012)) (q (w 0x1c3c38a893a932f 0x38061558e009dd7 0x111c23180df0011 0x186411b86528013) (w 0x3b0e00b8ec29ddb 0x205a777c60b0c85 0xc6c1c14ef18a4e 0x3bd608585469de7))) (q (q (w 0x3bde0be85d90af5 0x76a77cc8a90f8d 0x25b43294efb8536 0xc6c706496d9126) (w 0x3bf651788169c1b 0x3bfe06880dd0e69 0xbfa77cc3111df1 0x183c3744f0183be)) (q (w 0x18146ef898c9e07 0x3c1e4d888189e0b 0xbda004c0091d5a 0xa642e386e90c72) (w 0x3c2635b82af0da6 0x1e6a785c60f0c81 0x39840044f0d8ebe 0x79c0c34009888e)))) (q (q (q (w 0x3c3e12c82571cc3 0x67c0d58599123d 0x223a788c5cd0b96 0x20aa756c0091d5a) (w 0x3ab400480df1bfe 0x35fe6bf85aa8013 0xfa756c9ab0b51 0x14544184f13949a)) (q (w 0x3c5e08087309e2b 0x271278cc1471031 0x9e444a4f1b8316 0x16a278ec00904fa) (w 0x3234418461d8c3a 0x3c861e7833a9e3f 0x3812791cd770b11 0x52c4134f258e56))) (q (q (w 0x3ca60ef86409e4f 0x16342c4803b1aed 0x38762f08e1c9aef 0x3cae27084f10035) (w 0x11826e1c65d1b85 0x52c40c4f2d888e 0x3cc66ff88189e5f 0x3cce34e87130d65)) (q (w 0x46a79ac33b13b1 0x365279bc06f02be 0x2baa79cc6250d46 0x162a575c6210462) (w 0x3a8a79dc5f10656 0xe12751c4e11e56 0x1bc3ea4f3d80de 0x3cfe09f81670236)))))) (q (q (q (q (q (w 0x27b4765862112d9 0x18d4367883d058a 0x137c2778eb6858b 0x2cee1898b3a92db) (w 0xabc7a0ca5d12e5 0x3c2e1128f0a9e87 0xdca7a2c34308fd 0x3d1e1ce83a107da)) (q (w 0x2d3a7a4c6051345 0x18941b64f4b8692 0x644199858a9e9b 0x3d466ff88309e9f) (w 0x3c7678e800901be 0x1eaa7a9c34b1bd9 0x3c4c7a74f558e56 0x2c92789c1910666))) (q (q (w 0x19dc2c64f578056 0x37fc4194f598cd6 0x15c62b884649eb7 0xcea739ce730bd1) (w 0x1cac7494f5d8866 0x35866b085449ebf 0x4524e0c15f1381 0xd3c6f64f6180de)) (q (w 0xd0c7a44ded86a2 0x3d8e20c86429e93 0x76a7b2c16513ad 0x1cea117c235045e) (w 0x55c08e4f678eaa 0x334e06f8cd29ed3 0x2672645c22b1915 0x8c12d4f6b85be)))) (q (q (q (w 0x3c7613e8f1c9edb 0x2aba7b7c4150709 0x37927b8c10106a2 0x342442b4f738452) (w 0xfe45934f7582ea 0x45a593c6c10e02 0x205c7bbc0ff029a 0x38361818e0c9ef3)) (q (w 0x268a76dc0d91db5 0x15d42324f7b8c36 0x33c42fb82e69efb 0x3e0651584629eff) (w 0x1bac307860d1b85 0x16326e1cb590dda 0x1e527c1c333032e 0x111c2318d6102da))) (q (q (w 0x34263488d089ac3 0x3e1648585bd1205 0x161a7c3c6270b51 0x64468f4f899e42) (w 0x3ab42d54f8b8666 0x37c621c8df09d5b 0x6c00880170f49 0x3e3e2d988709f1b)) (q (w 0x258a7c8c9fb0fe9 0x16dc4894f939456 0xd6c7bd4f959232 0x3bb62fb8eec9ef7) (w 0x1a8c0ed812f1f0d 0x27a619589e89f0f 0x3e5e2fb81f10ca5 0x31fa66cc61b19b1))))) (q (q (q (q (w 0x3e664f682cd0c42 0xe547cdc1ef0cb5 0xe563968cd50b12 0x3e6e66a8f9b0b11) (w 0x3e7666a81ef0b11 0x27b27cfc13f1541 0x268a7d0cc7f0c4e 0xb347d04fa384d2)) (q (w 0x3e863178a3a859b 0x3e826c6c69f1b19 0x1b943214fa1964e 0x3e9e1128ed09f4b) (w 0x39227d4c6271595 0x136422e4e498c12 0x27c414d80c7818e 0x1a2c61644d98492))) (q (q (w 0x37162568dc4985b 0x2e8a60dc53b1835 0x1a346794ba38d52 0x2f3e3878bce9f57) (w 0x211a6d4c5bf1b51 0x5ec7ba48478e36 0x3e0e34c8f829eeb 0x2f7a6f8c71b1be1)) (q (w 0xc1c4ea4bdf8d56 0x372e2268dca93ab 0x382a57cc5b715f1 0x12ac70d4e0b8d4e) (w 0x30463548c109c37 0x38aa6e6c3051b99 0x1e47894e2b860a 0x2bae38a8aea9e27)))) (q (q (q (w 0x1e227ccc70d1f31 0xc1470947898606 0x38762e48e1c9c27 0x37b2729c5c91ca5) (w 0x172c7244ded860a 0x33b66f88cec9c93 0xe52162c70d0589 0x1a447ba43958d1a)) (q (w 0x366e2da8d9a9eeb 0x3822715c0491c55 0xb2c1624e098576 0x1a2c38c8d8c858b) (w 0x3ebe64688169f5b 0xe6a710c27d1c41 0x1bc08e4fb186ba 0x3ccc43e4fb382be))) (q (q (w 0x3ede2938f6a9f6b 0x9da710ce211ea1 0x22a27a8c6750d02 0x7b43204eaf9d5e) (w 0x10b421080109f73 0x3ef61ea89929f77 0x1fd27dfc157022d 0x9ec7334fc181b2)) (q (w 0x1941cd4e6790f2 0x1fca7e2c11b1f87 0x3ea40ed4fc781b2 0x3f26173856709b2) (w 0x13fc10984cd0e09 0x34a42f78ee30ca6 0x1b0456f89db0c42 0x189416944ff8e1a)))))))) (q (q (q (q (q (q (q (w 0x1c5c6794d298ace 0x1a2c34e89789dc7 0x3f2e13e8e6692f3 0x3f2c71080df1129) (w 0x8a4112876e9c43 0x388413c8e669f97 0x399e7c7886e9c43 0xb9c6788c9309fe)) (q (w 0x21f2164c8390592 0xa0400482c91c46 0xb2622f8e210d5e 0x20e47d489db1f91) (w 0x35ac34a887d0d82 0x321c64a88710ace 0x32546c7886c992b 0x2422f84770592))) (q (q (w 0xb2671086af0502 0x325623184f31f81 0x388e43385c110dd 0xb2616484471929) (w 0x1b7a64acc9f10cd 0x17dc7cb85a90cde 0x33c430c82e704d2 0x327e35586c10e1a)) (q (w 0x358252ec2ef14b9 0x35862238481009e 0x10e44ed86210ca1 0x1b0438684ff15be) (w 0x3d1462844ff8bde 0x1b744fa4f458a12 0x358423f49f58d22 0x231444c8daf0b82)))) (q (q (q (w 0x242238477123a 0x33c477682e69ac3 0x35844884eed8e1a 0x3b2c0eb8f869ac3) (w 0x18647a28cdc83af 0x111c6b086c10e1a 0x37327a2ce210b26 0x2b41bc802907b2)) (q (w 0x133423184610a7e 0x1424240847f009e 0x19f46b0870d19ba 0x2422384771e8a) (w 0x22621bcce210b26 0x14fe41a8dff01be 0x11fc1a181ab0b59 0x14fc3608cdd0a12))) (q (q (w 0xb2422383790e36 0x3bb40bd8b1686f3 0x24742d989268a7f 0x222c2d9888c9ac3) (w 0x241464688289b9b 0x355a776c0090b66 0x3bb448188270a2a 0x3bb67108379088e)) (q (w 0x355a4cac9951209 0x26bc1738b090a12 0x234441489af8872 0x111c2e085b310a2) (w 0x1c341648e210012 0x26bc4674f458d4e 0x244c42788270b76 0xb2422386a71e8a))))) (q (q (q (q (w 0x38840048d610e1a 0x1bb21bcceed06f2 0x1a14302827705aa 0xd0c07b85ab1346) (w 0x144c35589e30902 0x298c7838378935f 0x3bb61898f2c86f3 0x1a442f785670b0e)) (q (w 0x28b432d4f4586f2 0x5747c7c2ff0442 0x264c162829d0fee 0x298c44c88890e1a) (w 0xde42f786910ad6 0x165423f42c58592 0x3e5e16f881886f3 0x278c2ca8fc98dda))) (q (q (w 0x22242898009088e 0x38847a2888d058a 0x13cc7c942c594c6 0xb161648279058a) (w 0x20122cac2790591 0x16cc42849e38b66 0x16cc4684f45909e 0x16ec4894f938b82)) (q (w 0x2bba7e6cf93119e 0x5dc0bd885f0c32 0x6c008831095df 0x9e45434fcf802e) (w 0x3e527e9c0df1fa3 0x37fc4174f95961a 0x3f5e00485bd1fab 0xb147eb8dff104d)))) (q (q (q (w 0xb141648fd31c42 0x3e1a7e9ce210012 0x22327ebc6850492 0x39027ecc8930b6e) (w 0x34441a18a9314c6 0x3f527e9cfd30592 0x37fc4144fd5858a 0x3f5471080090b6e)) (q (w 0x3f4c7ec80df1fa6 0x16541628e210012 0x23542db88d0858b 0x1ace25b86b28b2b) (w 0x21a2710c71710f1 0x90412c4fd3858a 0x3f6e16f88169fab 0x391412d818310c9))) (q (q (w 0x3f7e17c82dd1fbb 0x3b8c38b85ef0729 0x13d476143958ace 0x328c40b4fe189c6) (w 0x1fcc27c87ac9fc7 0x3f9600c800f002a 0x24427f3c23d04ed 0xbf27f4c71b0e1a)) (q (w 0x171c7d3c2f91f4e 0x3fb62b386169fd7 0x3f4c2758f7910d9 0x73e0e787809ef3) (w 0x1e0627184f51139 0x360a109c21303b5 0x208244ec1ab0d56 0xb1446f81631bfa)))))) (q (q (q (q (q (w 0x138c27a8ee49b07 0x363c4094dfd89f2 0xbe27e9c4f91006 0x3fbe0ab8fbf1c3e) (w 0xbfc08e822118b9 0x3fc40b188249fe3 0x20627f8c25b02fa 0x1fba7f9c8891eee)) (q (w 0x360c1568ff589f2 0x37fc0d58ff11bfe 0x3fc611485c69b07 0x3fba6c1cd831fe5) (w 0x1b6253ec2ad14fa 0x3de27f7c5670322 0x256c5444d839b06 0x1b9c16a86051346))) (q (q (w 0x144c4d7865f12a2 0x13cc3ff49518d56 0x22a2544c4eb135f 0x2a227f9c311061a) (w 0x6ac35582c514fa 0x360e6c18f791e62 0x3c5a798c2ef1fb9 0x364c177811701f6)) (q (w 0xac43b64f1784ae 0x3fc417f42a18542 0xadc3b642b185f2 0x36a43cd42b7854a) (w 0x3de624088c7089a 0x3b427f8c0250af9 0xac67f582b10386 0x3fae173824904ed)))) (q (q (q (w 0xe827fbc23f04ad 0x3fe6259832f0876 0x20927fdc0e90f95 0x3c0412d4ffd9bfe) (w 0x26c44124f018556 0x5c00d830a9fff 0x400619c8335077a 0x2542801c9b11041)) (q (w 0x58c17c50058356 0xe1418b8f52a00f 0x4346704f53870e 0xc1c23f4d219a42) (w 0x1e141214307860a 0x40261e083828f0b 0x200a623c101188d 0x360c06b84f909d6))) (q (q (w 0x402c54488dea017 0x402e6c180d7058a 0xbfa806c14b1049 0x8ac624900f9da2) (w 0x2bca808c7311bc6 0x124808501389f6 0x405627c8812a023 0x1fba80bc14d1069)) (q (w 0x402c27c80d7191a 0x32344104d839b06 0x402c1628d832033 0x402e13e887c9b07) (w 0x3ada80dc27d10d1 0x13ac442501d89ea 0x9da80fcd83058a 0x323444450218212))))) (q (q (q (q (w 0x360c40c901f2047 0x4076271901ca03f 0x1474812c44d0901 0x40a611587d2a04f) (w 0x40ae1e483f1002d 0x3292816c2ad05f1 0x34e4675502f8d22 0x34e634985ef065e)) (q (w 0xdb2818cf751e89 0x3fc667503387e6 0x40de1a18484a06b 0xef481cc4530d11) (w 0x3f8281dc17902f6 0xb9c770503d84fa 0x2a442fb8ee189c6 0x17dc0f88656a07f))) (q (q (w 0x9f441c8f988bef 0x2c9c14785f7059e 0x187c6dc83ef0d3a 0xfbc2fb42cfa07a) (w 0x2c9e06b811c8bef 0x3b8c2f7846d194d 0x3b6440b4ee38d26 0x21343538ee0a07b)) (q (w 0x31fc2fb89d29dc3 0x33722fbc61f0d4e 0x17dc5e850418a66 0x11dc42686931dc2) (w 0x138c27a8de897a3 0x3b2c69781da9dc3 0x17bc33e86c51e36 0x3b2e0aa89609a5f)))) (q (q (q (w 0x3d22cacd510b29 0x55c6674d518176 0x41161de830ea087 0x121279cc5391e71) (w 0xf1419150478a12 0x412e2b18b98a093 0x205a826c3291bd1 0x141c2a3504f828e)) (q (w 0x141e27c87f5209e 0x73a559cc751565 0x6bc6d94c75841e 0x18241a7896e9b67) (w 0x41465cf8934a09f 0x1852829c6050ca9 0x384a30ac6e7041e 0x384e23f8481009e))) (q (q (w 0xd243318ec70909 0x11f47e25055928a 0x39743cd4fc58686 0x415432f844d0ebe) (w 0x3de272ecb9f128a 0x366c48f4f79868a 0x172c6d550578b96 0x8346304dab8b92)) (q (w 0x415c6cd89df0eee 0x2b7c14e8f8e93bf 0x31862f786c10e1a 0x366e06d80cf0e69) (w 0x165a7c7c32f0735 0x378a82bc66308f2 0x60c7f8505981b6 0x1f64763496792ce))))))) (q (q (q (q (q (q (w 0x47423e8e630046 0x25fa7f8c763022e 0x3fc67f880db019e 0x3fc482dc50b1831) (w 0x8c3ba4ff1a0ae 0xa2c1208101012a 0x45c08e8f01040e 0x35c803825b04ae)) (q (w 0x152c7fa88a1055a 0x403a04ac5470a2a 0x152c206863b0ef2 0x142c2888ff10c16) (w 0x45a145c0950a8e 0xd44120811b20b2 0x165c41f8e8308fa 0xa2c2e585cd20ae))) (q (q (w 0x206404a85471ae6 0x20a42a385151036 0x9e480f85470a2a 0x942bf40958a0e) (w 0x58c04a428b8046 0x182e2e188da812b 0x161a7f8c5b3104d 0xf2622083cd0792)) (q (w 0x2032807c5c3103d 0x24f282bc8070b6e 0x403c417460b8c16 0x1ff42e1880ca01f) (w 0x417613c901ea0b3 0x34ac2298011061d 0x6a413281b71b3a 0x1a4c35386c11546)))) (q (q (q (w 0x29f2695c70d09ea 0x32347fa4a7d81ae 0x3fd46958a7c9feb 0x15a47e685070d4e) (w 0x34ae04a8dcd1e8a 0x2546958d8f1ac1 0x236a695c50704f2 0x220a7fac9270b76)) (q (w 0x3b9282fc88d0b76 0x138c27c85f702ba 0x1c344c98c6109ea 0x28e2772c5ef0d26) (w 0x363c7fa50618a26 0x34ac7ba80951dca 0x5c1884ee58c6a 0x13d427185f70036))) (q (q (w 0x17bc349870d1326 0x226406b8170a0c7 0x19dc0da8276a0cb 0x418483250678d0a) (w 0x150c7e9506182fa 0x3a442c3906320c2 0x1a4c772832f1e9e 0x18d46958f750bde)) (q (w 0x407c28382790a0e 0x1cba695c50704f2 0x61c3a987251166 0x81c11f82410202) (w 0x95c08b8f0104b6 0xab406b82ff05f2 0x3db67b6811c9dcb 0x3b9615680d71dca))))) (q (q (q (q (w 0x58c77284f920ad 0x141c58682791fb2 0x141c82e8d2b012a 0x13ac283c86d012b) (w 0x34ae731878c961b 0x171c3d189330835 0x177c2ee87790eee 0x22423d1c6410c86)) (q (w 0x15c1cb4fd38cca 0xab46b250578742 0x394c1148af89acb 0x2b146e383511bca) (w 0xb643038b4f209e 0x2f44770505d85ba 0x2f4604a8fe91222 0x4186211842f0021))) (q (q (w 0x2f42816c1572059 0x3a2a5e8c0951ffe 0x13ac5e84aab9556 0x2fb60368bec97a3) (w 0x259c24280cf2021 0x52c07f8dff1baa 0x25bc1a88dda9fff 0x113c6d14ddb958a)) (q (w 0x259c06d8f309b47 0x158c7ff88249e63 0x3c5a7ffc8a7120e 0x376a78bc241019e) (w 0x5bc3b08f171e62 0x2244562896f06a2 0x36a47864ddb8ac6 0x3ffc4a29055089a)))) (q (q (q (w 0x376c30287090a12 0x413c48388a70d4e 0x3b9c16a89110d82 0x36647274da9812a) (w 0x13e44014ddb8692 0x3b9c04a902d1c9f 0x13ac04a890b1b52 0x36a65868bd11f2a)) (q (w 0x1fba786c2791131 0x240a78bc14b02ae 0x36a604a8da909d6 0x41725a6cb4d1171) (w 0x2d344d8882f1056 0x1e8c5c88f729e63 0x2b145e583510b9e 0x2d3c7a5895d1b8e))) (q (q (w 0x3cc44178607209e 0x1e8e5a689b1012a 0x209a772c1571dc9 0x3e546d489b10f46) (w 0x3b9472747a397a2 0x25477380950ad6 0x36a60df83a097a3 0x2c343d184eb17a1)) (q (w 0x1e8c27589048f47 0x1841b64095812a 0x12123d1c5a70b52 0x407c04a4b0d9ef2) (w 0x25413c8506812b 0x1a0c33c8d84812b 0x25627580948a0f 0x21125e8c25f0381)))))) (q (q (q (q (q (w 0x21e26c2c84f0b82 0x2acc43e4f31812a 0x21b44388aa510ee 0xb3c81f4f4b88ee) (w 0x3f8a167c69d08ee 0x58c16788770826 0x21b404a88791072 0x8b43978770859f)) (q (w 0x15242048e5c8ee3 0x2a9443e85b502c6 0x11dc438886f10c6 0x3882167c2cf10da) (w 0x1c2c7a54aa5812a 0xb3c04a8aa510f2 0x3cc2167c4eb10ce 0x407a167c2cf04f6))) (q (q (w 0xb3e79882cf04f6 0x205a4d3c9a71b85 0x21f4552c2ad1bae 0x16941fa862e9b87) (w 0x19fc7a884a50436 0x18be35387030e0a 0x38862df83191825 0x24a44698bbd11ed)) (q (w 0x2ef64398935123e 0x397629b84ad0935 0x16f446987f11229 0x3cc649488730b86) (w 0x3cc67988b1910e5 0x1ab430c8d9514a1 0x3d2e49a8537123e 0x1c3c78d82e71681)))) (q (q (q (w 0x9e444789731262 0x173c42985c90ace 0x9e44394f738a6e 0x24a42098daa9ef3) (w 0x304437e89a29fc7 0x3ffe13e88729823 0x1ab429b826b0e05 0x40fe2578f32a023)) (q (w 0x2d742098f73120d 0x6ac3f88e9b11a6 0x24b448a8f3110e6 0x23dc49a891f1ffe) (w 0xd7c256839696bb 0x13ac472831911a6 0x25cc6d5893107fe 0x247c2e785c91e96))) (q (q (w 0xe6a74dcbc90626 0x234c3f3835f00f6 0x36ac1ff84130832 0x25cc498853f1252) (w 0x2f241898e9b120e 0x24d42e785c910e6 0x1f9e48f8b5d11ee 0x24b42de85c11779)) (q (w 0x223a5aecb5d1ffe 0x2d743f38bbd9ef2 0x2e7456f89148fcf 0x152c49483770e1a) (w 0x165c36085c914ea 0x24b42e685cb0b76 0x24d47ff8a51053a 0x2a345c24b5d8fce))))) (q (q (q (q (w 0x2d7417c82d51fc6 0x3ffc4968a510b76 0x2d763f388f7126a 0x144193880b0f29) (w 0xea4405c5970b32 0x1f9c2e685cb0396 0x318448a4bc996ba 0x24b45288bc90b66)) (q (w 0x2f263f389351ffe 0x2f2449485b71015 0x172c0e583a916ba 0x1f9c7ff892d0b9a) (w 0x72c0a6882a8397 0x5c00887828397 0x1ab46f78d3709de 0x3a5449843a98a6e))) (q (q (w 0x67c5de897314fa 0x24b446985bb0b32 0x173c2e484af095a 0x241c35685cd0b96) (w 0x36541fa83a89017 0xea657885370d5a 0x3de45aec973111d 0x172440583a91262)) (q (w 0x126a1d4c9070b9e 0x2d02405c451094e 0x9ac5b589310e1e 0x72c48385370752) (w 0x72e3f3893511ee 0x20221d4c51b1055 0x37c06b88e509f2 0x20267ff892c8fcf)))) (q (q (q (w 0x2642583c61b160d 0x24c441582df0b96 0x2f260998e24977b 0x41425decbbd0395) (w 0x20ac08b86e90266 0x1b842e585cf01ee 0xc6c02287488267 0x119c08b811d11a6)) (q (w 0x127c22582ef095a 0x8f4343866904ae 0x1ba45e488b30b9a 0x239482885cb0b9e) (w 0x1ab43f38133071e 0x1b845de8f79111e 0x22da459c8f70396 0x234c4948343095a))) (q (q (w 0x247c2dd85b70b3e 0x6e40cf81ab1e22 0xb5443988b304ee 0x223c3f381330dd2) (w 0x17342e585cf1ef2 0x2ef447b81cb0d5a 0xb7c50c41339012 0x14245cf459f8296)) (q (w 0x4142099c1cb0266 0x241c0e586e10752 0x172c6a341338266 0x272423141cb8b9a) (w 0x10bc3198de08753 0x25ca3f3c1d1075a 0xf142f448098bb2 0x317c1ee897c9167)))))))))) (q (q (q (q (q (q (q (w 0x247e3878c2a916f 0x25f618c85b51739 0x2c9250cc29d05fd 0x16a2592c0e1055a) (w 0x40d43ff4b9f84da 0xe125dec82111ba 0x39d25e4c11b181e 0x47412b804500da)) (q (w 0x5ec3444c0f822e 0x52c3e74d4782f2 0xb144434dab82be 0x2544344e25910a) (w 0x25416287ac9ceb 0x3c00a884b1d2b 0xd6424d4e9b8032 0x3cc618c8b9c9e23))) (q (q (w 0x7e62c481f919a9 0x3c427a5c2c510d5 0xc3a788c535095a 0x3c4461b8def1846) (w 0x1ab4256842106b2 0x14d463b4f738a6a 0x2f4c73e4c77895a 0x6c0088c170616)) (q (w 0x21a260bc4ad002e 0xb145794f4b9e96 0x1a0c2d74f7997c2 0x36527ffc6a90936) (w 0x5c1b750358d4a 0x1a9472e504f87da 0x19d633a8b329cbb 0x2cce63b8b3d0945)))) (q (q (q (w 0x2af45bf84cd17a5 0xdc62498370967b 0x124e312836518a1 0x415608381050615) (w 0x1c5474490330e09 0x26247a4847ea067 0x46c01081169e93 0x2e2c5c78768a0bb)) (q (w 0x1a9429b8936a0c7 0x4740228b94926f 0x3a5a5cacc6f022e 0x33d2832ce8900c2) (w 0xb92834c6730d0e 0xb963b2877f1b1e 0x118c022802513a9 0x1dfe08b811d08ce))) (q (q (w 0x46c02380490b35 0x414064506b9ac6 0x126a836c4590496 0x17b2837c30d061e) (w 0x2cc22f6c76f0f7a 0x144c5594b31881a 0x41c61568dd69567 0x41ce1578dd71041)) (q (w 0x38726ebc2af1bad 0x121235dc6bb0d72 0x162a59bcaaf166e 0x95c0be86611012) (w 0x237a404c2af04b6 0x16aa83ac2c5012a 0xd7c83bc17702f6 0x3ada83cc84b0d52))))) (q (q (q (q (w 0x389283dc53d0a76 0x33ca83ec887012a 0x13841de507f8e3a 0x420e2788acf2103) (w 0x77c19387910ed1 0x3a166608af91d0a 0x421629b895f1cb9 0x40ba78ecf1d0f31)) (q (w 0x643cc502f8bde 0x351a843c015001e 0x4202844c4510d26 0x546bf508189e2) (w 0x42226bfc17b02ee 0x168c295508b8d82 0x40d629b90348b47 0x2052846c2df1039))) (q (q (w 0x1b1c81d508f8a36 0x424616f8814a077 0x262e0bd81751315 0x314a849c5770dad) (w 0x1a948454c5398be 0xcac2fd858ea117 0x4256348817b02ea 0x425e29d853d0779)) (q (w 0x4266360870d15bd 0x5d434885ef0b1d 0x3cec3da509b82f6 0x16ec2db8f45108a) (w 0x5d400a800f0032 0xf843a5509d8b26 0xfdc1fd8d78a13f 0x112c2314d798d4a)))) (q (q (q (w 0x185a069c0d32143 0x118a851c17b02ea 0x5d44cf50a594e2 0x9f43cc499f82f6) (w 0x429e00a800f0032 0x16ba13fc27f0f31 0x3d463e45af9b02 0x20f460a8260a153)) (q (w 0xed41d8903a982b 0xc542f0894ea077 0x42ae2e18008929f 0x1424856c9ff1039) (w 0x540078019215f 0x42ce356849aa163 0x211425483592162 0x3a543e1845114ea))) (q (q (w 0x42c600a8019001e 0xef436186ad2111 0x3a543e184f52162 0x5400c800f117e) (w 0x214c4208c30a163 0x37940f48e849863 0x198435f889104b2 0x14461886e7133a)) (q (w 0x2d3c5988ac501be 0x1a543cf87cb0ac6 0x1b0c3568d470d22 0x1f0c53a885308ae) (w 0x5400c800f1d2a 0x2e62618c6070b6e 0x21047428e5302c6 0x1afc35e8a7510a6)))))) (q (q (q (q (q (w 0x165c028899d1122 0x21d430386e70cba 0x3bfc2314e858b6e 0xef41ec83270f2a) (w 0x144742884f212a 0x21d432e865f0b2e 0x29d442288410dce 0x3c00c80151d2a)) (q (w 0x423c61886070b6e 0x3bfc263487590be 0xc9c3c787950eee 0x2cc4562805107c2) (w 0x29d4429884112de 0x3f1c4f9883c9863 0x5d40bc80cb01be 0x351c222846313e7))) (q (q (w 0x30c6618884f0d22 0x165a742c14d1029 0x151a62ac59918aa 0x1b0435285b71862) (w 0x3a543e188751d0a 0x21d600a8019001e 0x37c4f986951079 0x21d4304877f13e7)) (q (w 0x21d64298e8516ae 0x212443a907910a1 0x29d44228e952162 0x5400c800f117e) (w 0x30c63c6832290eb 0x20f4742c2791071 0x21742de85db1d62 0x6400788bf10ea)))) (q (q (q (w 0xf543004eb1802a 0x1eb434b832f0b1e 0x3c00c81d301be 0x163e0bd8175002a) (w 0x21740bd832f0ff5 0x5e434c8261053a 0x3aec53947fb82ea 0x98414e87fb1092)) (q (w 0x213c2c7883d0d32 0x5e431a80cb1d62 0x29d4422817b02ea 0x21122c7c87510ba) (w 0x29ea3fdca752146 0x212453485d902ea 0x21742c7884f0ff6 0xb5471747fb90ea))) (q (q (w 0x1f0c13c8d410f96 0xa2c6458de301f6 0x45c08e80f7008a 0x21040bb817902c6) (w 0x163c3fd85bd0bb6 0x3c45f887510ba 0x421c53a80150032 0x60c54a8d928517)) (q (w 0xa2e853828a8b1f 0x3d23fdc537071d 0x3ccc4d5487589da 0x1a7c3468ab50b52) (w 0xabc15a8c1494f7 0x5d400a8179053a 0x3dc16a8e8a982b 0x20540a5811705f2))))) (q (q (q (q (w 0x3ac66a688149917 0x207275dc2790f31 0x1aa44c250878296 0xb5484382f8a11f) (w 0x425600a800f0032 0xabc35381792042 0x3a143e58e9510ba 0x5dc00790a7117e)) (q (w 0x408600a84770032 0x217c853c9b11029 0x13741de5021a042 0x5e464550b189d2) (w 0x13cc3f94c8b82ee 0xabc156885d216b 0x1f2c42480df1916 0x5400c800f1d0a))) (q (q (w 0x1fca85bc28b109a 0x213464580d709da 0x422c42e82af0516 0x1f2c81087c3216e) (w 0x6400780151d0a 0x408602381188fe7 0x1fcc42f82af1d61 0x640078e850f96)) (q (w 0x359485a4eb1802a 0x217c145884d05be 0x3c74287cb0fe6 0x3ac442e80150032) (w 0x9e43e5428b902a 0x45c3cc80df0fe7 0xc3c6dd80f71d0b 0x14dc40587ad210e)))) (q (q (q (w 0x3ac6352828b061a 0x364624d8d910731 0x129285ac9490fe5 0xc3485a80f7151a) (w 0x421c3cc86a5061e 0xebc1d98eb11bd2 0x3aaa85ac28b0772 0x152c7c683ff0952)) (q (w 0x421c186830b14ea 0xebc1d98eb11bd2 0x42d43d6828b0772 0x37a43cc8f650fa2) (w 0xee41d783b31d62 0x1c2c4a94eab8516 0x12a44e587a4a16b 0xc3425284a10a12))) (q (q (w 0x1f2a85bc28b061e 0x2cd460c50b99d76 0x207416b82db0ede 0x3aac18087831842) (w 0xee41d783b31bd2 0x306614590871d62 0x42ee12286951b39 0xc3c85d8c190f61)) (q (w 0x1eb285dc28b0622 0x42fe34990bd9292 0x3dc85f82670d11 0x1a94843830f0622) (w 0x30643d886c10516 0x24aa60cd0bb0f96 0x37c7808549166a 0xc043c190b70f5a))))))) (q (q (w 0xecc7588de9210e 0x42ec3e583b9075e 0x207416d82d70a12 0xc3c1868c19094a) (w 0x24ae75586a50516 0x1bb43e386051c1d 0xa2c1868311133a 0x3a143d64c198f32)) (q (w 0x207428d8de9094e 0x1424252906f01ee 0xebc1d9830d0772 0x1ecc843828b061e) (w 0x707c6ad1256 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,66527433515093),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(42,1108012517093875847),(45,13825794191),(63,900812295524917382),(74,139102516093015),(99,117661972979867),(105,5704687635),(114,207993875794555023565875363844),(121,7859209291242790887558),(151,1040433780048076967),(153,876630),(173,85771571437601),(182,15089819494550180372486),(183,161631296610310),(184,29139474292756),(185,216060880781411),(194,1315079681447600132),(195,1315106069726666756),(204,810742502202318980),(205,125355601207437),(206,1026919682631049348),(209,19949416080169151068422148),(211,1121523314164293729),(217,1035923583082487942),(229,544994385696727110),(231,38085074311363110877102110),(235,348491517758056674542501813002600841552034),(237,102266259734690),(252,73753182891143742128193677),(265,860289795288826018),(268,1144052860663316666),(275,152464114477142015958780081212700852887598),(279,837766848812695697),(285,1080961229026295973),(289,11953940565911115702276),(294,77078097897519442973646995),(314,9408924972110560551113),(319,1121495822816559236),(325,1335409),(331,9076897086833086128283),(332,563017031214342189),(336,1819512527667970077),(340,8389091357),(344,14905541230839514701856),(347,14905446626656480772125),(352,851279847053607069),(354,16979255381),(356,139099495915605),(358,77380661434351571055165597),(359,9335079439123485098071),(360,138551150149788),(361,1148554810150936802),(370,262472607989643500527011856414),(371,140200551743650),(372,8523368653936024158343),(381,31435871794157193961791520),(384,80273342496835),(387,6308945987),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(401,11953868503918762827780),(402,68723503702052),(403,12027664488512367419398),(413,954875284611965060),(414,1026932878649892996),(415,1026937276696404100),(416,1026937276964839556),(425,12027736550504854511622),(426,92365285679189),(427,13503584177088541343790),(438,963883583378350214),(439,1035941177416278150),(440,8486479664990051819654),(441,1035945575865442438),(444,4095650118955552137298),(455,9076811516241478590614),(458,5132066197616804104228883494502568),(468,46733271146516),(469,15053020595190753755202),(471,923326993851793540),(473,932334193106534532),(475,468426593351049284),(476,986377388634980484),(477,468429893160902701),(478,119860593524899),(484,604187283170069174335345115336),(498,38387453479846891496267846),(500,7933005284632488460420),(501,572019280922140745),(519,53331481591825),(526,2271892346101135253292025345753104),(539,72845344589573134576918664),(558,981902380739747986),(582,69825297104947),(585,1148544913740849359),(590,999917878962077846),(593,1013428127551529110),(606,53331481894944),(611,52232909922324),(618,8265145763751085457574),(620,5071206585475893846513996392792251),(639,631425893485996649898248151202),(640,138553499222172),(643,1040447525889581191),(655,4612176966316739493941),(662,468430992873914404),(663,2555846082063747991168796903096350),(671,1148557009375518889),(690,262474119626695511910847709250),(692,15436906723),(695,4501496501875354517541),(696,3726688205987186515988),(709,129757741613220),(711,3984965149811403816965),(712,247607957346947703477347958790),(714,1080990367828877417),(719,69827377405983),(720,5071206587893929989214439466221718),(721,2150173131189928875084353894891550),(726,1148550411634393254),(727,4990044759108075236517432364171344),(739,1819524075560099884),(744,8523726907),(745,38387564232378275183771710),(746,8707894651363544965284),(747,563017029469773901),(756,13429734148748914294828),(757,13429788193594314162220),(758,307042076882518952194490089516),(763,77380661434357069821485218),(768,1135039063399170220),(769,1135037413527748780),(773,9372026963314640625769),(778,906210496653181138927253831743),(779,1031448573777617060),(782,9076883578784056729766),(790,1144046262788341966),(791,77380661375799829842083990),(792,1144046262788145326),(793,1144045712428351662),(826,1130522268155822230),(857,9445854497302812205257),(861,37783470270965980770877486),(870,1103494072113733764),(876,1031448573777313925),(888,77682892848727232232439986),(898,1153061708313116862),(899,1144045712428294318),(914,1751936540138848260),(915,138546787393569),(916,1769950938648330244),(917,1787965337157812228),(918,1121526064957112516),(919,1751958533056086060),(920,1823994134176776196),(921,3318039),(922,1842008532686258180),(923,7748447747163028619411),(926,3252489),(927,3318025),(928,3318029),(929,3318031),(930,468430992672219143),(932,25994340227052891329839108),(933,262470492037476332793191841836),(934,3219739),(936,3318043),(938,3219749),(939,3252517),(941,3350821),(943,3252519),(945,3350823),(946,1769972931565568044),(947,8389492795),(948,1783483730447679532),(949,14352044320389790793794),(950,1819512527466643500),(951,1842030525603495980),(952,33853833920188962826453008),(954,2271773491464582780496249394085892),(955,14499618272979467206722),(956,14942340130748496445506),(958,307041168527758110209454997532),(959,3911092592480805453844),(960,1139547059462455416),(961,80273342496875),(962,14315123807345938309124),(963,3219781),(964,262473514794756239832910438404),(965,3318085),(968,3252551),(969,3318087),(971,224307217989731),(972,92368775725188),(973,14610298737421724516418),(974,3318097),(975,1026900988382969956),(976,2271892347914856037619194541916176),(977,74357719596934553090506952),(978,900800198816596040),(980,2555846082366163931527589801771038),(982,954843394345042004),(984,1134987379439861884),(985,1143994578694602878),(986,1080944183911415920),(993,963850593599782998),(995,1035908187637710950),(996,1008886589873487968),(997,810728206269186100),(1000,657604719426961424),(1003,14563614787),(1004,54429382639636),(1011,76775681912113108325081253),(1012,68723637919792),(1016,1040457422434017449),(1017,761188610368110644),(1021,9408947486809692741782),(1028,1031432075196407828),(1029,9076811516241478590662),(1038,80273342496798),(1046,554003234286264358),(1051,77380624486822979638263982),(1053,116561655931045),(1055,4058752127208774099017),(1057,3837377668281373466660),(1059,1139543211977056432),(1066,138548934582325),(1069,1085497264380436561),(1074,2150098844208105591415719610859524),(1082,8301994198855975059588),(1088,8892362091552025682056),(1096,468430992672546863),(1102,8523413693230765908102),(1104,29140279623709),(1106,127008761233574),(1108,127008761233577),(1110,1148541615004549255),(1112,69823015157791),(1113,13429734148748914237484),(1114,534850852799513325921020149780),(1115,3837386685927398170694),(1117,69822545387549),(1119,1116972980930379896),(1121,8486403092793753395252),(1123,119989355976491107170304004),(1139,3837377677628765970468),(1148,5704687645),(1156,508963938873499696),(1163,6510067760),(1167,631425893449107672498691563726),(1168,207993875794555023565875388422),(1173,9408807831785098477681),(1175,1842030525804879918),(1177,7583809553),(1179,1148557008301646014),(1186,463922444504809545),(1187,463924093772251215),(1188,46732801212438),(1189,69827377741886),(1190,51682885672982),(1191,563012081533165641),(1192,1040422781911310423),(1193,140754200223957),(1194,53332152991775),(1195,46733271195701),(1196,9408812373322977894598),(1197,130857387319462),(1198,572024230469492798),(1199,1153061708313116883),(1200,40134322077713),(1201,5839167508),(1202,9408839395470833500310),(1203,3837377684773577949189),(1204,8523849788),(1205,7969952822025367494789),(1206,1139534414608760884),(1207,495453140528439366),(1208,8006697641899207491636),(1209,68727664902197),(1210,1139547611097399511),(1211,1153058410315129045),(1212,140204713124056),(1213,64987179143083960426365063),(1214,486445391383535689),(1215,123616465476733269268643844),(1216,1139543212245663940),(1217,8301940153461960220805),(1218,9076838540038265970854),(1219,8523368657784919367830),(1220,69827377872990),(1221,129757741752483),(1222,8855473082259450224692),(1223,47834460618772),(1224,69827377872958),(1225,9445881522748867313852),(1226,8486529217774857560160),(1227,12819243040),(1228,92367500353616),(1229,9408924976506190790818),(1230,572019281996005438),(1231,134155788198051),(1232,68916741666347340694356100),(1233,130857387475110),(1234,130857387475113),(1235,21103786607845476247582119300849500191),(1236,46733808001044),(1237,1144046262788087982),(1238,67623522172948),(1239,1139534415010627612),(1240,8523538463),(1241,29140413816852),(1242,69827377405981),(1243,68727060865084),(1244,1126004373065261210),(1245,9076897086833690296498),(1246,7969898771126277111828),(1247,8523849781),(1248,7583793169),(1249,68723503702036),(1250,1139536614974136484),(1251,74357940935341590908985522),(1252,45633759518740),(1253,508960090515644448),(1254,8389607477),(1255,2271904730338006202848682145497134),(1256,69822209851423),(1257,9445881522749001547998),(1258,32039670540121858879045636),(1259,62126567981073),(1260,76171329727819428086251716),(1261,1139514621721690274),(1262,76171182104325592368906373),(1263,313080715180081920597080500675855549800514),(1264,37783101313563761207377956),(1265,8412417925680926089244),(1266,55531042127945),(1267,13221142610),(1268,9335151505515361181897),(1269,76473634987712128721838227),(1270,1139514621251829917),(1271,486445941139349572),(1272,9224471042172615540923),(1273,139099160354837),(1274,9482765990501682946130),(1275,8523849836),(1276,76473634987712128990462130),(1277,46734747541533),(1278,794718),(1279,6510329887),(1280,98962556829748),(1281,55531042054164),(1282,1153058410315161816),(1283,62128917127200),(1284,314470321470415540720478142508),(1285,1826913),(1286,16711581748),(1287,1153054011731607725),(1288,382843355278901268),(1289,9002984003701568995476),(1290,9194176532),(1291,572013783363952671),(1292,12683968544),(1293,77380550699847784177729740),(1294,1148555905367113890),(1295,68723033899040),(1296,68727664943149),(1297,47830903545864),(1298,68725986730032),(1299,10133700616),(1300,508960090515308561),(1301,98966516178965),(1302,14026547232),(1303,69827377684511),(1304,5704671252),(1305,46732801245204),(1306,16711483444),(1307,68727664943205),(1308,6510329885),(1309,9445881522749001547966),(1310,810701265079681076),(1311,8855464086055177527368),(1312,74357940935341591244529842),(1313,8412616116498780954676),(1314,1085498366040080493),(1315,1085498363892047953),(1316,10133700628),(1317,68727664648261),(1318,138554573168781),(1319,9999917124),(1320,2064491),(1321,5704810549),(1322,131952670416969),(1323,131954818482273),(1324,9482775008694309814369),(1325,8389001245),(1326,553977392339886100),(1327,8389304373),(1328,98967321813077),(1329,5839167541),(1330,9408974517204422500559),(1331,9408965512754617892927),(1332,68726725189652),(1333,8389492787),(1334,4612172464368527114300),(1335,10804690952),(1336,8389287996),(1337,68725181546556),(1338,7584096329),(1339,55531042054197),(1340,4169419070955336572998),(1341,5050914272352038627562636304564390),(1342,135251070722077),(1343,139649251811423),(1344,46732801359908),(1345,794704),(1346,92368641007625),(1347,8855464075059792781364),(1348,139103321096220),(1349,69827377897573),(1350,14966071328),(1351,77078245480485827631652896),(1352,1148557009912430780),(1353,47834460635158),(1354,486445941139071012),(1355,68723033915421),(1356,11275083809),(1357,11275001879),(1358,1153054011731583152),(1359,2039860),(1360,12818284576),(1361,9224480056518695886995),(1362,756674562896601117),(1363,98962556485665),(1364,16913473660),(1365,9408803352377679986851),(1366,9372026978707803414633),(1367,4058752127208035762198),(1368,5839167517),(1369,4685981958111478079561),(1370,1121523316177813670),(1371,14362534021),(1372,74357239914028594649227462),(1373,9076811514592278274246),(1374,9076770979995400183955),(1375,118761685827731),(1376,138546787311639),(1377,116554071703575),(1378,495453140528439334),(1379,9371972920119112179817),(1380,1026930674324283422),(1381,130857387729071),(1382,1819482840182947858),(1383,77380144799408473029337248),(1384,563017031214735420),(1385,9076870067985174544455),(1386,4612194982366663966756),(1387,32644834507270416788389897),(1388,463922444504735766),(1389,1108012517093662791),(1390,534852968530387162199607001220),(1391,9445872513900143747260),(1392,8855473099851636269140),(1393,572025877991768095),(1394,9445818459157528420528),(1395,9445881518900173889726),(1396,9408879935013365555335),(1397,9408924968810616053929),(1398,1067447680156934276),(1399,132506654630014),(1400,9408852906269715513494),(1401,981901280825409620),(1402,4058752127208035786790),(1403,9408852906269715611798),(1404,4686017992406793510960),(1405,74357940935336641697374386),(1406,72846082459336082153635976),(1407,544992186539229222),(1408,1080989268317249641),(1409,9003096601389707141321),(1410,810717758291107892),(1411,9076883578784258318534),(1412,633902378211998707192077582498),(1413,9298240002412830990441),(1414,2292174759029812583532866251702276),(1415,98966516506685),(1416,8412616116501197168692),(1417,9298185943824139755625),(1418,62126568210477),(1419,1148550411634622633),(1420,1148550411634647209),(1421,131400163344446),(1422,9002979499001624690836),(1423,14315051745353585434628),(1424,563009334029361188),(1425,5704810525),(1426,46733808017437),(1427,29139205857288),(1428,69825498669118),(1429,123314603042287727034376258),(1430,4685972948162437439538),(1431,8275537589216073184804686313168962),(1432,4169459613798752854093),(1433,9445746393866841956372),(1434,53332421115935),(1435,5192928283521803164900275335512086),(1436,4685972947612547407904),(1437,108311895253074),(1438,334873742567335129681006850778585699082372),(1439,69825498669088),(1440,9445881522747390746814),(1441,46731391918099),(1442,77078171589914098054824056),(1443,8818052631172441571373),(1444,9408812373322977894601),(1445,1823994134915096582),(1446,1080933736537448515),(1447,572019281996062790),(1448,34155991781788153232621605),(1449,1144034165945630846),(1450,62871559003799854209179781),(1451,62128917159968),(1452,69825297080351),(1453,17594266484743),(1454,810716660591591531),(1455,9371914346387263750270),(1456,4612231016111485501508),(1457,1135032458007085123),(1458,16912310332),(1459,572025879736918076),(1460,563012082808430628),(1461,1024107),(1462,8389099579),(1463,69827176046639),(1464,1040457421158785193),(1465,9999482888),(1466,1098981675319459988),(1467,307042983687519092713074475052),(1468,906210496284196716207894282286),(1469,8892362086054467592393),(1470,1040453574143418569),(1471,9076798001594171465878),(1472,9408979023553701462238),(1473,58830852235300),(1474,9408979020803647135934),(1475,468430990793400358),(1476,1135025313731870844),(1477,8388976672),(1478,563007134804648013),(1479,1024059),(1480,468430992873758767),(1481,544994935452770340),(1482,3911164653923268296724),(1483,3837386691975651647561),(1484,3837386691975785865248),(1485,9445881516150924902576),(1486,486445941273698372),(1487,1108016365720846487),(1488,8523595835),(1489,1071983720276877513),(1490,468430992873545735),(1491,8892235975917911023752),(1492,12684083232),(1493,572024229395554336),(1494,563007134804353069),(1495,108312969494662),(1496,68723436421151),(1497,468427692459982865),(1498,1026940575633997924),(1499,631425591586668718407550746814),(1500,1040449725718405270),(1501,572025878662856735),(1502,7896161312436235182112),(1503,972895727079120967),(1504,972895730300346391),(1505,468429892288651341),(1506,9408947493956987895931),(1507,26391433445407),(1508,4990022472863264538348701790502920),(1509,69826370846779),(1510,5111771402567281864138860839272596),(1511,9408979023553701355727),(1512,6678514081137148731528),(1513,65894390187793823386845316),(1514,68725181653069),(1515,2271899778577775274351287710793772),(1516,631424986680919950936589779111),(1517,9408947495606859612326),(1518,69822209974304),(1519,132506655146159),(1520,981902380337037398),(1521,972895731106521223),(1522,9408947493957323702462),(1523,9076798001594171441302),(1524,2576128491365168170659189658861612),(1525,6107603012),(1526,468429891483254789),(1527,999917878961684551),(1528,8523368657784785150088),(1529,9150670547930928717944),(1530,604183655912936430039030988932),(1531,8412688192242479177875),(1532,4686036002406786572370),(1533,6510207008),(1534,69825498185759),(1535,981897982156251301),(1536,122408425186410819356295234),(1537,119688342092277903713206338),(1538,1148554810352132309),(1539,1121518367436087446),(1540,4612194982366664065072),(1541,8855446076609772716231),(1542,9076798001593969721415),(1543,212947752088533837111596662804),(1544,77077544364577448055324822),(1545,4612194982366664106052),(1546,1098995418006528061),(1547,557138912068617926376649146480),(1548,609110630065144985946791067710),(1549,1148538315932745878),(1550,968391031363379333),(1551,8389492827),(1552,68727060406304),(1553,972891882211819653),(1554,68916741666351189388239046),(1555,73752444949314404689027219),(1556,633902378359595187678180262094),(1557,633902378470248625024578281678),(1558,1148557009912176828),(1559,572025879736934462),(1560,15052921508301967499268),(1561,139654890217658),(1562,999917878962077831),(1563,999917878962102407),(1564,69823657410009289765077124),(1565,1144046262788145329),(1566,69826371133471),(1567,1148554810553671896),(1568,1144046262788169902),(1569,3837359659931050475552),(1570,1842000837849948164),(1571,47833655017479),(1572,3154370577),(1573,3837386693622704234528),(1574,4612154448320548937801),(1575,72241804197143180798927044),(1576,1148548762367180998),(1577,3837386691974577856580),(1578,807170154911494033511581073480),(1579,2271899776763833106577235863183421),(1580,68726255427661),(1581,8389353532),(1582,792726454291169289),(1583,468430992672694351),(1584,9408979020804115931168),(1585,109958142754883),(1586,9408924974859943542960),(1587,4026900497),(1588,436893149621911583),(1589,1148538315999994054),(1590,88255422209552704338296836),(1591,6778691589),(1592,122608969900183),(1593,53332622778385),(1594,38085258972461381533925406),(1595,9445746393866841956512),(1596,572025879736934494),(1597,1035950524204638342),(1598,9187451443338951557268),(1599,9445881522748464136354),(1600,3837377677628094857224),(1601,68727060865077),(1602,139102516477980),(1603,1080989266169765993),(1604,131404995559591),(1605,140198671777812),(1606,6510272543),(1607,508963389319012425),(1608,1260136400224025736392056744787298702361624607),(1609,1035937876733272169),(1610,1080973873006977129),(1611,1080990365681393769),(1612,4685981954811332132895),(1613,53332153073695),(1614,9003096601389706944685),(1615,1148557009375518882),(1616,1121527164602957921),(1617,436896997979717663),(1618,1099008066954502308),(1619,1121526065091354820),(1620,9076770979996407218326),(1621,815243902068105350),(1622,1121515618656649288),(1623,1121523316177813639),(1624,55531042054173),(1625,307042983687519092713074475045),(1626,2150168177918503742550628840783876),(1627,10810269458237556883522),(1628,1148557009912316094),(1629,3837377684775725768740),(1630,9445818463006959935664),(1631,972895731307823239),(1632,508966138433806372),(1633,53332421566496),(1634,77380144799411771564171424),(1635,46734747664437),(1636,5704802357),(1637,75566940623003906559590578),(1638,9224493560170953719986),(1639,29139205857302),(1640,53329870954518),(1641,53332018634774),(1642,73753182891143742128226472),(1643,14227628085),(1644,9076883578784056991945),(1645,1148544913740783817),(1646,9445881521099398504670),(1647,1071983720075550921),(1648,5839020054),(1649,9445881516150522241214),(1650,10847153946333888954374),(1651,46732801359901),(1652,1067452079008948356),(1653,8449581680390569533588),(1654,626470505961037424157638836400),(1655,9076770979996205965462),(1656,1148557009375518910),(1657,1153058410180960472),(1658,9002984002601856114836),(1659,68723033915428),(1660,9408879927867479834831),(1661,9445818464105129156777),(1662,1076417492459208774),(1663,9076798002144061571207),(1664,8191327264457945694343),(1665,1121518367436087431),(1666,8892091843135501639689),(1667,1121530463808921815),(1668,1139543212245663908),(1669,604183958513321708272353575044),(1670,71637304344289428509073540),(1671,633902378359608698477062373582),(1672,127008962560169),(1673,9445881516150320914622),(1674,4161241117),(1675,4161241119),(1676,77380144857966262831538351),(1677,544996034964398118),(1678,8449581680389965119635),(1679,1099005318040944804),(1680,468422194901835797),(1681,1071983719337238694),(1682,508967238012313617),(1683,9076798003793396162695),(1684,1148554809681158351),(1685,1463717712080592900),(1686,129757741613093),(1687,633901773933556344464017268898),(1688,53330475188253),(1689,4990042282019735149658621567631494),(1690,53330475188255),(1691,9076798003793396162710),(1692,76473450452711899523522708),(1693,8449559153044570308740),(1694,8892344072204908527752),(1695,1067468018236063792),(1696,968378385436033174),(1697,13503584177088541343783),(1698,2535563670948496279326199804018734),(1699,1126035163149123747),(1700,68727664943181),(1701,9664471073),(1702,8523317279),(1703,1013429776953188487),(1704,810733704968315012),(1705,29139138748438),(1706,436900846270406673),(1707,51682885648415),(1708,51682885672991),(1709,779215655408902277),(1710,68723033915437),(1711,131957436235919),(1712,9371981942711529709673),(1713,544992186538844167),(1714,34088417484829),(1715,68723637747741),(1716,8389115933),(1717,1139536614974202029),(1718,1031442526463664276),(1719,8486529173794392449040),(1720,6510215185),(1721,7584096273),(1722,4021858626415561875526),(1723,73752924623208216073109653),(1724,77077212323189069018480783),(1725,572025879535558743),(1726,15944260919304),(1727,1108012516289085603),(1728,1076422440597127248),(1729,1139537711398051893),(1730,1026930677142986857),(1731,81917173448740),(1732,9408961008055680147657),(1733,1148554810352263394),(1734,9445854496202428260553),(1735,8523620439),(1736,40878142403238244767329864066920095776),(1737,454892702778163205),(1738,9408979023553500029150),(1739,5839044627),(1740,56630687899667),(1741,1842008535035191302),(1742,9408979022453182972082),(1743,6644473876),(1744,161631296610313),(1745,6308945939),(1746,463918595878494230),(1747,4169432590551519699012),(1748,7969930299079092674725),(1749,1179681),(1750,53331682893841),(1751,139652338819167),(1752,139646365827102),(1753,140203236311215),(1754,563012082741321764),(1755,572025877991931983),(1756,1148557009912447198),(1757,9408852905719624155286),(1758,508963937866604583),(1759,8389607469),(1760,999917878961578119),(1761,1144006670838833181),(1762,1040455223679312073),(1763,69826371084375),(1764,69826371051551),(1765,6107619359),(1766,8486529193585601749044),(1767,2576128491667288936085707345477676),(1768,4464566973385440542788),(1769,2080555016),(1770,5838725128),(1771,572025878662783007),(1772,262463237744553761983627837444),(1773,257522661627167865631523520516),(1774,2109625644048984270390312673910788),(1775,130857387729065),(1776,1085498366040055973),(1777,21763099804354644795244548),(1778,3910970977696532979718),(1779,4169459613798484222000),(1780,1008926177124515936),(1781,9445872508952139899081),(1782,262474421489161483201370275844),(1783,122060287959187),(1784,9335137994716411928752),(1785,7969916788280345002120),(1786,604180029024783608161655898245),(1787,10469253137),(1788,954848888547090453),(1789,4503229787095005882048728666259588),(1790,139102516789276),(1791,5838725140),(1792,55528894382125),(1793,1040455773166313607),(1794,119687567288493311217205314),(1795,13503521126143398363185),(1796,68725181423645),(1797,9408965508355497230498),(1798,262470492295739760873408970758),(1799,7932757550916841644127),(1800,963883583378350217),(1801,2150187986168168849249794175631432),(1802,2292174755704676234238832587186220),(1803,17043906764808),(1804,46732801130504),(1805,75264118773201901591314632),(1806,309519165997544756919495245870),(1807,1107983376008601623),(1808,563012082606973001),(1809,1026930677478531177),(1810,1139528367697461300),(1811,9445881521099197178046),(1812,68727664844845),(1813,3689691127350883926025),(1814,954875284611965077),(1815,68725986803765),(1816,9408924975959790854352),(1817,8523218975),(1818,9187491977934352736390),(1819,4161142815),(1820,32038674276312695781498884),(1821,8449424029661579591814),(1822,382843355815911461),(1823,108307734503444),(1824,98961885397015),(1825,119989097659022580941733892),(1826,55528894341140),(1827,1652879341253935148),(1828,279808000370424893023302664236),(1829,69827377856572),(1830,14160666644),(1831,1139533865322020892),(1832,69825498636368),(1833,279807395833728110513388732462),(1834,454910297112125460),(1835,454910297112125493),(1836,2150158270771006118239077111218180),(1837,68723436593188),(1838,9408852905719624179910),(1839,1712225),(1840,1315106070867517444),(1841,1842020080779714564),(1842,454910296508039221),(1843,1035953269896061033),(1844,46733271146532),(1845,21103644603738431038246131261432184836),(1846,1819482839713095684),(1847,55531444805705),(1848,572013783632502857),(1849,277331515939669825596911108140),(1850,1139503072822354004),(1851,53331481927712),(1852,2271810634803806764752605657825289),(1853,68726724976693),(1854,8892344072204908544196),(1855,1108012517094375559),(1856,1248986028123200653213149531296884149048180744),(1857,7181320242),(1859,572019281391763503),(1860,1148550411634647238),(1861,1148522370530853014),(1862,1139534414205222940),(1863,1139520663330553884),(1864,1139543212245418148),(1865,1783483730783207455),(1866,9334710100518767632471),(1867,1148550411634647206),(1868,9482765963555997745204),(1869,139102583545977),(1870,54407786769205916978675764),(1871,1099008066954502340),(1872,734156016010969188),(1873,8301962686854803464244),(1874,1135026966690889852),(1875,9298172442926567202940),(1876,1035947774888738918),(1878,76775866424604137023193254),(1879,8523413668484170268694),(1881,46732801196053),(1882,17593662578695),(1883,981897982156111924),(1884,9003096601389706879145),(1885,99515601305732),(1886,1085493417432424612),(1887,1085493417432424617),(1888,73752924623199419241889917),(1889,119860593524904),(1890,77078356129417370681475100),(1891,10847153946333888954391),(1892,8389492789),(1893,40134120751121),(1894,72844643581776435227148424),(1895,67623992074276),(1896,1819512527668027438),(1897,1135006070466060309),(1898,92369446740029),(1899,1008905279020638229),(1900,47832312832029),(1901,46731324792854),(1902,47830836420628),(1903,14462715784781162397702),(1904,1139533865322922080),(1905,9335174030110903541973),(1906,54981420294173),(1907,123156644495412),(1908,743153319124181090),(1909,1157565307067269232),(1910,13221158997),(1911,4169432591649823129647),(1912,92367500337239),(1913,3837305613436785328133),(1914,53332622368789),(1915,1067443828376248418),(1916,7305671841799350550630),(1917,619027450555899340452879679642),(1918,92367500582999),(1919,1842018981268070406),(1920,29140078297108),(1921,572024230469156911),(1922,72543998596404359639982132),(1923,98964570038324),(1924,14905541237437054664757),(1925,572019282331631663),(1926,139649319157812),(1927,10773348928149528936452),(1928,9076811512392852299977),(1929,76171182104311845520310405),(1930,1116958684795887703),(1931,1277985),(1932,810701262730567709),(1933,1139536614974136489),(1934,5387052824448004186197),(1935,136347495702615),(1936,116561655931012),(1937,604183958513321706073128992900),(1938,2150175607069896720337864199553028),(1939,15301640225),(1940,4169459615997977010213),(1941,123708883837075),(1942,5839167556),(1943,12080021537),(1944,3984965150914137202761),(1945,1148554810553540824),(1946,5111771407403391016002445263831172),(1947,4899127313),(1948,1148557008704381135),(1949,1085493418036633764),(1950,468418346611163153),(1951,68008718906355283084607510),(1952,563009331076177940),(1953,68726724927508),(1954,1035953269560516713),(1955,69521204585161854402232454),(1956,69821590973803184872153170),(1957,139102583947432),(1958,77077839584549018143350918),(1959,1062975419631083653),(1960,138001461330070),(1961,1182081069770091215976833608105109136569597956),(1962,1580799754298769412),(1963,3136216737647807332357),(1964,135805055565988),(1965,138546787311636),(1966,72846082621492610465308804),(1967,262463237929012188374643032068),(1968,328780366460649489),(1969,4169459613798484017169),(1970,62128917037073),(1971,2400521),(1972,1946320904),(1973,572019281996005407),(1974,270245116848013317),(1975,3837359656632313847816),(1976,495453140528324615),(1977,1013428127551529122),(1978,139103590178928),(1979,53332152672276),(1980,9335034403677772824780),(1981,1085494517682479270),(1982,3874271165776117669908),(1983,9408979020804653899938),(1984,98966516179026),(1985,1031448572972146821),(1986,8855464099249048592480),(1987,77077544414110445611589794),(1988,73753182891143744275939460),(1989,9003051565391755419781),(1990,981897982156275784),(1991,8449568166842304348296),(1992,756690505010135093),(1993,1035937873579024485),(1994,1080990369707925609),(1995,98964569841716),(1996,9408979020801432109213),(1997,5192901046120487420537419228151976),(1998,73753182891143742128267432),(1999,12819111996),(2000,633902378470275652120437309614),(2001,130857387475135),(2002,38387564205351728073662512),(2003,14905478176593488027680),(2004,140203236565167),(2005,1153058409308528856),(2006,1139547610426384585),(2007,11275083863),(2008,7674777890300112208007),(2009,4899110929),(2010,9187577550725990121598),(2011,572019281995948063),(2012,4169459613796068098093),(2013,1013429776953188485),(2014,9445881522748867059900),(2015,1946337300),(2016,92369446412309),(2017,936859236700815369),(2018,62871559093836107930460192),(2019,89620667342869),(2020,810717759297798196),(2021,1842034377115516977),(2022,1035953272043544681),(2023,124809201172684),(2024,8855464069012478828596),(2025,468430990323638319),(2026,29139474219027),(2027,9408879907523628703906),(2028,8855473082259047522356),(2029,11275329599),(2030,262473816140686350512724017158),(2031,2576128493479902830191812697817094),(2032,139102516789416),(2033,1080922741421121609),(2034,139099160346652),(2035,1107989973079081011),(2036,1157564208629399648),(2037,77078097640784574446583958),(2038,1040457422299799716),(2039,1040457422299537541),(2040,1026887242541228062),(2041,8523156959461079302276),(2042,9371981927318366920809),(2043,32989308690452),(2044,8449622212786611429512),(2045,64381941429492603098791988),(2046,123151745474580),(2047,71939609662750368669941926),(2048,1031444175731146949),(2049,116556756082772),(2050,1040424431178752087),(2051,6510067772),(2052,3837287601237500936200),(2053,17047691390),(2054,15033172001),(2055,1080973869852729374),(2056,9445881521098324631703),(2057,9335034402577858142292),(2058,1144053407868239900),(2059,139646433239073),(2060,116554742816852),(2061,16711843924),(2062,1139527817538994228),(2063,139103724535895),(2064,21441953300487),(2065,1008905278416388127),(2066,51683154124822),(2067,69825095983126),(2068,92368641335345),(2069,1076480171736342663),(2070,4161183773),(2071,1139543212379906212),(2072,9335088418829647085673),(2073,42374031015687956116926990357118828678),(2074,1148557009174143191),(2075,109407715909654),(2076,75566940623001157109457074),(2077,9408947497255321641123),(2078,92364815638557),(2079,1148554810553540823),(2080,77380661420846272550281435),(2081,3557007382),(2082,65894242622850078675615876),(2083,122601385541654),(2084,11953981098307493601284),(2085,3837386693625053306912),(2086,67707889638215354966122592),(2087,8486484173537817460935),(2088,17046528094),(2089,1085497266528452719),(2090,968382232652865668),(2091,972891882211803271),(2092,8855337961076086874140),(2093,1010193228122421062614792028192),(2094,2147663877),(2095,8486403092796035375156),(2096,1085487370991116421),(2097,1783494179029368864),(2098,1148550411634647175),(2099,1022421580360491158),(2100,972894631259168916),(2101,36573843430036157654892551),(2102,118207835963539),(2104,572010482547023901),(2105,7821991513131512922165),(2106,1139533859148005463),(2107,135255433986211),(2108,127007083225174),(2109,9408843898519966613556),(2110,1139528365549494324),(2111,9187577559523090243800),(2112,123708883886237),(2113,633898146196754211053377945757),(2114,77380661366794279854874822),(2116,9335178536458236108963),(2117,1148557007630540963),(2118,657599221734563903),(2119,1040455773166575782),(2120,10939785279),(2121,563005483389517861),(2122,12819128380),(2123,1148540514956050595),(2124,1148557009375502524),(2125,1139543212245418147),(2126,923327541929648231),(2127,2150170653798176453410861072367660),(2128,5704417299),(2129,125908377215139),(2130,68725181480980),(2131,10939785303),(2132,5050854845789285629636077037961348),(2133,544997683157966921),(2134,657599221734318174),(2135,1004382990246117473),(2136,123709354000547),(2137,999917878962176198),(2138,1148557009912258773),(2140,80273342496820),(2142,64078455492399790840610838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510005,get4 s2510005 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510005 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ecc707908d1831 0x1cc2495c6ad1256 0x18c260cc0d101ba 0x383e2d585a70436) (w 0x3152742c4ab18f9 0x272a755c79b0f22 0x3642758c51b029a 0x128407b811b00ca)) (q (w 0x41be0a6881c9b23 0xe6a843c68d13b1 0x1f442218161142a 0x58c65182e4a16f) (w 0x19145d682091c5e 0x1ec1cd83ff0c7e 0xc2c3c18635216e 0x39ec6f48799061a))) (q (q (w 0x3a543d885db0b7a 0xebc1d9892b17c2 0xecc7c6828b0772 0x22fc14583b9075e) (w 0x2da44db82e584a6 0x22fc74a85bd0f62 0x24ac5f084b70966 0xebc1d983b91f1a)) (q (w 0x3fc40e49b78516 0x7415d86d6975b 0xb9436b4ca389da 0x16f42ed8ca31642) (w 0x1a4c45f879f0f62 0x110a172c68f0d2e 0x18d41cb839d00f6 0xee47c6830d0616)))) (q (q (q (w 0x1e6414583af0766 0xc3c185847510ea 0x110e14582e5049e 0x22fc5da8e9513b1) (w 0xb9422184b7136e 0x2f8418583110c6a 0xecc1dc8f8d1256 0x1eb2172c28b075e)) (q (w 0xb947bc87b114be 0xecc1d783b91256 0xb963cc87f30516 0xc2c1888635210d) (w 0xecc4958be1058a 0x110e14583b9075e 0xecc4958f1d17c1 0x16fc14583b9075e))) (q (q (w 0x110e221879f05ca 0x36923f9c28b1fe5 0x2f843f987c7175a 0xb941dc83b31256) (w 0x37a23f9c28b075e 0x13b4854487589d6 0x1a47a949b7896a 0x113c2888e050e56)) (q (w 0x15e418e8317089a 0x176c2df8ad90cc6 0x11ec2a4444f8826 0x1e0c837844f08f7) (w 0x104c4958be10602 0x27643cf89b71bd2 0x1ec431a83110d1e 0x9fc22187ad0fe6))))) (q (q (q (q (w 0xebc1d9830b061e 0x113e172828b0772 0xa2c2278ff30f8d 0x41bc23d8ad8889f) (w 0x1b043858d0f0a12 0x18d42098ab30f66 0x113c80f87c70fe6 0xecc4958be104fe)) (q (w 0xb9414583b9075e 0xecc1dc844f10ea 0x110c3d6828b075e 0x323440e427f8f32) (w 0x24ac5f08de90887 0xa2c1dc83af0766 0xaec06b89c2889f 0x13b43f9c01d08f7))) (q (q (w 0x26de303883e90eb 0x170c00488750f59 0x24ac5f08e950f62 0xa2c1dc83af0766) (w 0x113c172827f117e 0x75c628427fa172 0x186433e86c70d92 0x120a0ebc71519ba)) (q (w 0x1b1c81c42e58cbe 0x21d60678728889f 0xbee2b1889105f5 0x2ace2b188911895) (w 0xc0c28f6700e1 0xd6c6124bad800a 0x239e47384609897 0x314603680691bb5)))) (q (q (q (w 0x20da583c365160d 0x20de0e881ef03f6 0xc92593c157164d 0x13e44a18ca3855e) (w 0x34ea593cb271026 0x17c42c34d0f865e 0x343e6878cea9bb7 0x3a12702c4511d09)) (q (w 0x39ee228803d0072 0x3a1643e827d1281 0x2d4c78ec6ad1e21 0x3d4e22884e909ba) (w 0x3fd42b38e0310f9 0x14c42748b529ecf 0x6443d950398a6a 0x35027b3cf6710fa))) (q (q (w 0x2a8c0d581db052a 0x1aa40828bdf0496 0x42de0c7887ca153 0x2f0408b50bb9132) (w 0x250a45ac159116a 0x2cf440984f50576 0x2f8c3d980bb01d2 0x114442f825b0d5a)) (q (w 0x22d259ec0cb0952 0x3ac40987b306c2 0x244459e889901e2 0xcbc254817d1ea6) (w 0x23bc6b680390196 0x2afc1f98dee967b 0x138c27c8b5301ea 0x32fa5e0c46f09ea)))))) (q (q (q (q (q (w 0x13943d98b5306ce 0xaec40980e909ee 0x22642378bc11286 0x32c44c825b0072) (w 0x11be47790b702fa 0x128426683f32001 0x2f0635484511872 0x1a242688b072001)) (q (w 0x3d9c3548bc10186 0x114442f8ff50c16 0x160e2c1803d0d2e 0x1aa42d383f90935) (w 0x3d4e42f90549873 0x11bc2288475007a 0x21f285bc8ef0d2e 0x12741fa86550472))) (q (q (w 0x281c1ff8509127a 0x204c0ac854b0a8e 0x1fb427184f92002 0x194285fc3131766) (w 0xfe424e50c18e3e 0x2efc2a250c387ea 0x37040514bbf8702 0x8cc10f8dfb0112)) (q (w 0x18cc27284cd03a2 0x24f486090c317fe 0x42fc5df83ff0826 0x1abc2a18bb30fda) (w 0x16141898cf511b6 0x2f047428b3d0b06 0x114423a803d216e 0x217c477869708de)))) (q (q (q (w 0x8ce356838e8113 0x42dc04489112072 0x11b4477408991de 0x7ec854446f8112) (w 0x3d9c2b38e9f10fa 0x1a5c42f8ff50c16 0x18ce15d90ba8b07 0x2d6e395806916b5)) (q (w 0x152c204879b0a5e 0xf644628935202e 0x2efc80b8546977f 0x226412c80cf01b6) (w 0x13945a9887d031e 0x1b5c35c86331026 0x17bc4a186d114d6 0x236c23b817d0bb2))) (q (q (w 0x2cf404484a71222 0x13408d463391de 0x1d8c6728a6b80d2 0x165c10683570f8a) (w 0x2e5c25283430b36 0x114480b85470a12 0x19dc2b089270c6a 0x236c31985871d3e)) (q (w 0x244423786970b06 0x3a1459e8089094e 0x30342cb463391de 0x43042a386050a12) (w 0x56433b8561124e 0xf2c40985871d3e 0x18cc27a84f707aa 0x1a5c2c184510d5e))))) (q (q (q (q (w 0x224253891108de 0x11be4778e85167a 0x24f420990170a95 0x2cf446d846f0b07) (w 0x23bc04484a71222 0x11be0828b5e8113 0x226044887d0322 0x18ce27b84e50021)) (q (w 0x2ae635483651571 0x249a59ec4a317fd 0x2cf45fa4b5f8a5a 0x114426e847319ea) (w 0x3243d94b3d807a 0x127424f83610cf6 0x14b2064c4cd09a6 0x261c33dc9271ac2))) (q (q (w 0xc4c48e845102fa 0xec42a0849e977f 0x2fd419e866b075a 0xf42288b3d177e) (w 0x2cf601e885f20aa 0x92c5dfc2eb1a81 0x7440ea836b0f66 0x9e42a0819d094a)) (q (w 0x3d4c3568b5f0356 0x2b1c19e83ad0762 0x5f459e84a9094e 0xf4189891d08a2) (w 0x7540d58bbe967b 0x3cc05e819d03a2 0x1aa4250836b0f66 0x11c401e845110be)))) (q (q (q (w 0x24740be867b167a 0x3a14044887d0626 0x19ec48e447191de 0x2cf612f88988cf7) (w 0x217c01e905508e1 0x10bc2668b5288e3 0xd7c5be83970846 0x2b1c5568d610952)) (q (w 0x3dc06580c896bf 0x24440b0811b023a 0x108c21c842f16a6 0x3782064c451072e) (w 0x309a5dfc1d10e0e 0x2efc0ce8bf58d36 0x1ecc064835f0722 0xbc03d80730fda))) (q (q (w 0x20da064c45100ca 0x1ecc5fa819d0e3e 0xadc40948378d5e 0x2264272878b064a) (w 0x20dc00f818d0646 0x166c4b783c5041a 0x138c4a1857d0af6 0x10bc4938b530ac6)) (q (w 0xd0c1ac835f06c2 0x3241ce83a11a7a 0x2474228817d126a 0x22443e847116be) (w 0x3261ba88ef1d0a 0x11d43498b691285 0x11440be8039056f 0x2af423a4837927a))))))) (q (q (q (q (q (q (w 0x1cc70787b30cde 0x2df41cb839d07de 0x2efe22886a906be 0x250a15bc2b71279) (w 0x204a606c93d1b6a 0x24445e984f9116a 0x303427584e309ea 0x2efc49382b70196)) (q (w 0x5f442f80c9106e 0x11c45af891d08a2 0x23bc742808910fa 0x32c157825a8193) (w 0x226215bc17d167a 0xadc23a869b1946 0x23bc238845102fa 0x1ecc07b8d00856f))) (q (q (w 0x151c5fb81170a12 0x2d4c0b8815d1132 0xe427c84f51026 0x138c23a89110196) (w 0xadc4a1869309d6 0x11c4064845102fa 0x250a064c8ef0112 0x29f4157881309f2)) (q (w 0xdfc2a5417184aa 0xddc2878548856f 0x3774395859b0f36 0x47408d80ad0e92) (w 0x41ac18b831d056e 0x19ec2b18ab31732 0x24744628935124e 0x2c9c44c467b82c6)))) (q (q (q (w 0x58c0be82b704f2 0x12a446d84a71222 0x15f4477887d0192 0x9e444c81710cca) (w 0x5f4356867b0356 0x244425488db08ee 0x2d7c48e80c9094e 0x3a14044887d08e2)) (q (w 0x79417f408991de 0x159c45240c983da 0x35c15d825a82e3 0x11c622a8bf4856f) (w 0x1b5a33dc4b31a79 0x8b215ec2bd0bc6 0x1cc43b981011d6a 0xbe4103876d0eca))) (q (q (w 0x328c786483785fe 0x2544a1817d10fa 0x3a1404488ef1202 0x22d60a588348113) (w 0x34da593c3c10485 0x15d448e4b3d8a62 0x263c189825b1012 0xabc06f89410012)) (q (w 0x2d7e3468d1e8aeb 0x25d25dfc35f1cf9 0x77c12d4bf58962 0x2f41864bf783c2) (w 0x1c545cd4c0d8072 0x19c48088af69737 0x152a338d03f0cda 0xed42814af797aa))))) (q (q (q (q (w 0x1ec3ea4bd5875a 0x340628d8818984f 0x2f4e5e983590021 0x26143e589eb025d) (w 0x3e2c70186a91e36 0x21847ec86910ace 0xfc4625412f950e 0x27ae2d38e0f075a)) (q (w 0x4bc625ca0d1129 0x220a69ec6351c4a 0x18d42e18fd916fa 0xfbc1e58eb69ac3) (w 0x137475b43ef899a 0x10d42148eb69b6b 0x370610f8092886b 0x76a5a7cb4f1119))) (q (q (w 0x2e647554ddd843a 0x34042a44e2596ae 0x3d600580f49d0b 0x25b25d4cba90dbd) (w 0x10cc75b4eab959e 0x4143e54f53884e 0x13c47514f67820e 0x308c3e54ea3959e)) (q (w 0x19640fe8ddc9feb 0x36d26eec28f0cb6 0x129c5678db589d2 0x40461a68382959f) (w 0x2d3a80bc1511031 0x32825a7c34306be 0xa5a573c69d15ce 0x1a3c3595039818e)))) (q (q (q (w 0x40fe202852e8d67 0xa5c34484db0431 0x262456d847e89b7 0x42de2178ae495b7) (w 0x2efc6e283291d6d 0x36d285dc4511572 0x129c85d8dcd16f6 0x42fe2748eb6a177)) (q (w 0x42ec82f8ab91b69 0x1a2285dc451094e 0x2ec05e849f09ae 0x30e0618688817b) (w 0x2f423a84d11782 0x159c354869708a2 0x2c1e3548b06817b 0x40045e0c5f11d3d))) (q (q (w 0x2f45838eb72183 0x224c7018fef0f96 0x417c2e1856710c2 0x431634b883d1106) (w 0x2df41af83ef072d 0x13946d687f6a18f 0x10f421787d51d6e 0x472864cb7b07fe)) (q (w 0x1ec3ea90cb82c2 0x32c86483a100ca 0x3f64430832f1ada 0x4316862832f218e) (w 0x1ec3ea81610235 0x261c07b8bf100ca 0x355440c50c788a2 0x431c1ff843d0faa)))))) (q (q (q (q (q (w 0x37344308b7d0a12 0x35568628b11150e 0x42a413b81d505d5 0x20f40d58bdf0496) (w 0x3fbc3e586e10d52 0x159c44986971c06 0x380c7f787cb020a 0x159c44185c310c2)) (q (w 0x35542548b1120be 0x9361268f8685d7 0x3ae412682eb1131 0x224c7018fef0f96) (w 0x1aa42b3869710c2 0x220c82f8b110b86 0x114441e8d550952 0x2ae429890be85d7))) (q (q (w 0x42ec4498fd91ac2 0x11441758889094e 0x2f600680bc85d7 0x347a65fc36b197d) (w 0x1f2c19c84750072 0x114441e80bd197e 0xf542c340bd8d2e 0x1a5c05e8eb72002)) (q (w 0xd9461c40bd8ace 0x159c22880bd1873 0x62c236858c817b 0x9362b38697049a) (w 0x5344498c991131 0x1aa4228824c9933 0x93464c8818849b 0x220c2538889107a)))) (q (q (q (w 0x380c7f787cb0952 0x2f64308567017a 0x380c7f790a90f95 0x159c05e86971d72) (w 0x259205ec861107a 0x349c1b7424da0f6 0x34044fe4c9998d6 0x2c82693c899197f)) (q (w 0x222c3ab85db030a 0x1b3c5d88f130ed2 0x894114888f0c6a 0x2c86065801f10c2) (w 0x3ada6aac3fb1b81 0x10942188d6189ce 0x20c59088970146 0x378c07e81171456))) (q (q (w 0x1f5403d822110fe 0x2d0c44188610456 0x2c8600f88850296 0x2d5c2a485190755) (w 0x10ec75b8889098a 0x28c1ff84250862 0x28ac07e80830e6a 0x3554590811d0236)) (q (w 0x223c43f800b003e 0x8ac3ea807b0442 0x52c5a1888310c2 0x1caa590c8851032) (w 0x3f626e0c06d00d2 0x224a789d05f0872 0x10fc854c8830b86 0x405c2a550bb8876))))) (q (q (q (q (w 0x109480bc8890faa 0x3d8285fc3ff0842 0x28ac3ea80f70286 0x10a424e88850fee) (w 0x220c2a884eb09e6 0x41f41f690bf07de 0xffc0a9854a8287 0x50e40c81431112)) (q (w 0x1fdc1ff8f190a95 0x22241e58eb709ce 0x1f520a1c14312da 0x22226d6c43d1b5a) (w 0x3c664448aa7145a 0x2c44744906506d9 0x4527b0c44120be 0x28ac0aa806f1c82))) (q (q (w 0x224c7a984e10fee 0x42ec3ea88830b86 0x45644288871e32 0x3adc2708ab10fed) (w 0xf2c44381150842 0x3ada08acf19110a 0x3b2a85fc4211b8a 0x3a8c69b87f701ee)) (q (w 0x220c2e188931ea6 0x1f5408a86a9217e 0x15442ac8f132176 0xf2c1f78f190aae) (w 0x3d4c21090a8822b 0x4541e584dd1d6e 0x3adc1f88dde9d97 0x2c4482f88610796)))) (q (q (q (w 0x3d8472888989e27 0xf2c1ff8f13076a 0xbac4438ecb1112 0x159c4ec4e51822a) (w 0x3c4e543832f0d2e 0x1fdc72883cb1b5a 0x22240a183ff09ca 0x3f627b0c1151d96)) (q (w 0x13943fb8f611b5a 0x454765888907fe 0x3c4c7ec4dad9ca2 0x39446d68eb70846) (w 0x4560a183cb022a 0x326e4448c9b1031 0xf2c1ff8eb70842 0x36b61f78b7d110e))) (q (q (w 0x221c6d684dd1935 0x36b61f783ff16fa 0x2224728caa70a95 0x2444390bf1d97) (w 0xf2c1ff8dad110a 0x289c24e4dad822a 0x3c4c51188869e27 0x10a43ea806f0292)) (q (w 0x36b444183ef07da 0x52678c85511032 0x221c3548a491a6d 0x1fdc51580090282) (w 0x3adc26e84e1110a 0x206478c85510292 0x52608a83cb07de 0x472214c3ff1ca1)))))))) (q (q (q (q (q (q (q (w 0x178472485971c56 0x198c22586d1146e 0x55423184670cbe 0x1fdc51582a9057a) (w 0x131426e84e1110a 0x108421d8eb70faa 0x21fc44984291112 0x4540a188970796)) (q (w 0x405a0aac149111a 0xffc0aa843d0872 0x288e18a846682ab 0x112c1a683471c19) (w 0x1bc2318467070a 0x1f5426288851456 0x10fc7a98acf1d46 0x22242ab85510ab2))) (q (q (w 0x4541ff888f0852 0x5544418149111a 0x165c5158d9e8853 0x2c3c4b445598686) (w 0x15646358899146f 0x253c15482bd1c92 0x137427088850fee 0x224c08a887f098a)) (q (w 0x22340aa88830852 0xaf60a188970292 0x34922acc95f12b1 0x1f542ac8899131a) (w 0x3adc21a904f07e2 0xf2c1f78557057a 0x220c2148893022a 0x42ca15ec14902aa)))) (q (q (q (w 0x302c1da84fd08a2 0xf2c1f782bd0882 0x50e0a181550852 0xffc0a185511d95) (w 0x220c4618f3c8287 0x3adc21a84210faa 0x22141e583ff09ba 0x4540a188870012)) (q (w 0x221c1ff8c9b0292 0x156208acc4b0286 0x126a0a1c3f107da 0x52635084ab08a2) (w 0x20620aac6070ba5 0x28ac85242bd828a 0x1dfa1f6c127056a 0x1fdc4478a2b02ae))) (q (q (w 0xe5c1ac896c87df 0x41f40978439095a 0x2262214ca0d112a 0x337221ac70d1d0a) (w 0x1c3430c8deb20f6 0x225483e812f0d82 0x22546e68d27141a 0xf3c6124441941a)) (q (w 0x10e425684290aaf 0x4bc17584411112 0x225483e8dcd06be 0x45432d4429941a) (w 0x41f409784290bde 0x10d2220ca0d112a 0xffc21e87d502ca 0x10a40978df11112))))) (q (q (q (q (w 0x1104506889520fa 0x174e61e8818886b 0x22646f88acf9112 0x195430284410e1a) (w 0x4bc21485ef086a 0x10d6506889520fa 0x3aaa220cc611131 0x3a6425684f302d2)) (q (w 0xbac69e81699112 0x41f409788610472 0x302e21a8a0d112a 0x110640c89d10881) (w 0x8e43ea8c0b02ca 0x10a421a822110c2 0x283444a907d025e 0x10a61108440825f))) (q (q (w 0x225431a816920f9 0x1f540af8429141a 0x27d20b4c8610472 0x2222214c6630ac2) (w 0x10d60b48df1154e 0x174a220cd011111 0x10d42a345d387be 0x27d60b48df11112)) (q (w 0x27d2605c0290f11 0x10d463088991a02 0x5a60b48df11112 0x10d63028ba31319) (w 0x19407b8aa70235 0x225483e839f093a 0x146c4ff49f5941a 0x118460584629897)))) (q (q (q (w 0x326e5ab8e250cc6 0x225483e84ad159d 0x9cc3444acf941a 0x27a475b84571836) (w 0x2e8c2b385ab0c4a 0x41f4352869106be 0x349e3608a0d112a 0x1a94214c4291851)) (q (w 0x225483e907b0d82 0x9cc2524d3d941a 0xdc18742738d0e 0x6e40d480a30b1a) (w 0x357c14081b7036a 0x3c6c04781b2836b 0x1b0470583fd03a2 0x9cc3448459036a))) (q (q (w 0x109436086a50d22 0x16642ce83431a7a 0x12a4442883d033e 0x12b44448d730faa) (w 0x22340b48893025e 0x1a444f4907b1a4e 0x2264506889520fa 0x2c8469f41b3959e)) (q (w 0xccc384839b0b0e 0x1a2413f806504e2 0x122c08281070236 0x58c254837501ee) (w 0x224c09784ad1112 0x41ec36086a502d2 0x225483e869113d2 0x3c6c17341b5941a)))))) (q (q (q (q (q (w 0x12943438d410502 0x41ec352883d036a 0x225483e869113d2 0x6cc5678899141a) (w 0xd6421485968367 0x27a483d81b30686 0x4bc25488850d22 0x1b0483e86a502d2)) (q (w 0x2b3c44c8d27111a 0x20620d9ca0d112a 0x158471281b5966a 0xdd423b888f10fe) (w 0x41f4256888902c6 0x22340b48893025e 0x225456788991a4e 0x2a0a0d9c1b3141a))) (q (q (w 0x1c2416a89170c76 0x18241f784fb20f6 0x226444686a50d82 0x6cc30284351746) (w 0x2224442816316ae 0x224c83e84ad0952 0x6ce506889502d2 0x18ec17e82d5151d)) (q (w 0x222436086a50a96 0x181421a8899206a 0x22540b4889320fa 0x40d44448aa7141a) (w 0x41f430284351132 0x6de506889502d2 0x41f42288b492039 0x9c60d98a0d112a)))) (q (q (q (w 0x5742a584051935 0x21fc26284e70fee 0xdd483e8477111e 0x9c444281b70ad6) (w 0x349c44681691126 0x9ce0978a0d112a 0x152c20281b51935 0x3adc27d87f702ba)) (q (w 0x11dc447887f04e6 0x22140db856b06ea 0x22340b4889304e2 0x41f45a4812f1a4e) (w 0x6d60d98a0d112a 0x3adc5e9842513e9 0x1f540d9883d20f6 0x115c0b488931ae6))) (q (q (w 0x283444a907d036a 0x1a440da868313d2 0x126c1a18596836b 0x3e02139c4450cc6) (w 0x222429b827309e6 0x1a940db81b3036a 0x2234138888520fa 0x4bc50688951a4e)) (q (w 0x159c10d85aa836b 0x18b431886a906be 0x9c665f88888437 0x552139c1b51132) (w 0xd0c1af888d1f2e 0x89406c877c8853 0x10d608b8bcb0452 0xb7c6a6814b1c66))))) (q (q (q (q (w 0x10a424e80f71032 0x13ac4428fc90a12 0x6dc0da889904e6 0x223c0b488930366) (w 0x1b3c506889520fa 0x10d44424169825e 0xb7c0a58e331162 0x1ab424d881908a2)) (q (w 0x41f424e80f7111e 0x6ce3678a0d112a 0x41f40d984ad0881 0x2d3c2848a0d112a) (w 0x22540b4888b20fa 0x37920d9cfc9141a 0x6ac7ff41b580a2 0x146c44484ad10c2))) (q (q (w 0x26341af86051032 0x225483e86350366 0x337a0dbc509141a 0x27f444442738d06) (w 0x128221ac1b70853 0x181421a84ad04e6 0x6cc4c6835f0d52 0x283444a907d0c6a)) (q (w 0x7c1148e3884e7 0x9fc16f8e33134e 0x9cc08281071032 0x6cc30781b71742) (w 0x4bc83e888f10fe 0x283444a81691116 0x2c84312901c8367 0x41c0d58ef91346)))) (q (q (q (w 0x22640978375020a 0x41f41af85930366 0x6de4308a0d112a 0xb6c3848b470ef9) (w 0xbf417f82d505ae 0x2df4442811701b2 0x5a4445812f111e 0x283444a907d0d4a)) (q (w 0x6cc44c86c10d9e 0xcb482a40d98296 0x123c24a88891b22 0x52c06c853720f6) (w 0x1a9441e81b71032 0xd7c07b81b31132 0x366506889520fa 0x15f43c385dd0645))) (q (q (w 0x2eb45a1873b1982 0x41748358de300e2 0x21fc40c85630236 0x223444580f706ea) (w 0x4bc506889501b2 0x3cbc115822902d2 0x1db45a5877c836f 0x45c83582850776)) (q (w 0x3cbc17e82ff1566 0x3644468563036e 0x4bc447887f01ee 0x283444a81691116) (w 0x337c44640d98d9e 0x19042b085630c0a 0xfba0dbc5df0776 0x1df409385471212))))))) (q (q (q (q (q (q (w 0x2062139cb57111e 0x2ee4442827305b6 0x24dc44481b7050a 0x36417f82fd05aa) (w 0x5a444581b31132 0x283444a907d025e 0x14245bf43238d9e 0x2acc1398547110a)) (q (w 0x22240db8323111a 0xbfc16a8285126e 0x41f4352888b05fa 0x5a40d9889901b2) (w 0x1b3c5068895025e 0x12a427a824c836f 0x283444a907d08a2 0x18e477481c0849b))) (q (q (w 0x158c2cd896f033e 0x12941a1835f111a 0x5a4445812f20f6 0x41f40d988990d4a) (w 0x88406c8a0d112a 0x8ac3ea886100f6 0xc8431c8b9c84e7 0x19a422489d51c4a)) (q (w 0x49c3be8289050e 0x158c5cc906b07de 0x41f423b888f10fe 0x934442888b06ea) (w 0x5a40d9889901b2 0x1b3c5068895025e 0xa1e0db82250452 0xa261af83cf0735)))) (q (q (q (w 0x2224191c537123d 0xa244468435850e 0x9cc1d683bf0862 0x18d40d9889920fa) (w 0x218403d8a0d112a 0xa260db822b0faa 0x225483e85930869 0x6cc44c8635141a)) (q (w 0xc3a21ac3bf075a 0xd7c283839b065a 0x20f42188435111a 0x8ac3ea886100f6) (w 0x41f41448459036e 0x337a196ca0d112a 0x2d5c143888d0c4a 0xcb475b84a31112))) (q (q (w 0x41f4144868308ae 0x22540d9889901b2 0x4a477d4287941a 0x28c05389ed010a) (w 0x10946bc862b07de 0x1a1c22b8eb707b2 0x20f483d82730e12 0x93444286c10d4a)) (q (w 0x218403d822101b2 0x225483e822b0faa 0x2160d98899141a 0x357c10f85070125) (w 0xeb403d80870146 0x16c26a40a78862 0x21c05380a30e12 0xb5403d84451f02))))) (q (q (q (q (w 0x2232043c431075a 0xd0c1af860512de 0x21c54684a50e12 0x24dc4448b57010a) (w 0x218414382f905aa 0x6dc110822b0faa 0x18d40b4888b025e 0x283444a907d0d4a)) (q (w 0x36412688850d82 0x21679781b31132 0x2222043c6a51701 0x13342a040a792da) (w 0x225483e83590a86 0xd6405386e1141a 0x366506889520fa 0x4bc6f5860512dd))) (q (q (w 0x22341a181691116 0x283444a907d06be 0x226438680851126 0x226483d80851126) (w 0x283444a907d01b2 0x21c5fe889881b3 0x224c097896f0c0a 0xd7c4468343010a)) (q (w 0x29c0a881691116 0x225483e835901b2 0x3663ea8819141a 0x1ec32a8ef70381) (w 0x18140cf88610472 0xd0c097896f0b36 0x41f41af888d0ac6 0x5a44458a0d112a)))) (q (q (q (w 0x21444980d9087a 0x4a6277888881b3 0x5a409484eb1849 0x214449843901b2) (w 0x225483e8889095a 0x1444ea40d9941a 0x31bc5cc896f1a36 0x22142a58bc31f02)) (q (w 0x364097888f203a 0x225483e80870c0a 0x33744468563141a 0x214449870d0d82) (w 0x1fdc0a381691116 0x3582028c89901b2 0x14440c412989f6 0x151c06c40518252))) (q (q (w 0x144284881902a6 0x340451c405181b2 0x3620a3c0d90253 0x2de41dd41519a02) (w 0x89a0cfc2bf0386 0x1efc0cf82ff0446 0x1dac3bb841d0ef6 0x15242e985491742)) (q (w 0x223c43f8163167e 0x51c0a883bf06ea 0x1b3c0b4888b025e 0x4be02880d9010a) (w 0x14427381290fed 0x1460978eb701b2 0x2262094c61f010d 0x224c028812902a2)))))) (q (q (q (q (q (w 0x283444a907d010a 0x2802028c0d91402 0x14602880d90a12 0x21630f853d010d) (w 0x1baa094c31508c1 0xf8c1c0412f8c2a 0x51e28b84010dce 0x15120a8c16305fd)) (q (w 0x67e28b81698802 0x11820d9c5671c05 0x3e3a0dbc0dd13aa 0x1d2a111c07306ba) (w 0x3bc7fd42278a1e 0x301c05d830c81df 0x225a0a4c1491a06 0x9c427684eb146e))) (q (q (w 0x3d600980f4849b 0x9c629885351d6d 0x2582139c1e105f9 0x1b1c614428782c2) (w 0xafe6c087088513 0x46a196c9210235 0xb6c6a243bb9b82 0x58c5d8891705fe)) (q (w 0x10962008c6887c7 0xf8a218c99b1c15 0x87431844359c2a 0xcc482a8bb88883) (w 0x123e2df8d248917 0x26404b84110101 0x1cac3a0808b0103 0xb6c16b8e930eda)))) (q (q (q (w 0x3762045c14f0456 0x25e2b18b9120d6 0xde01b83d30675 0x22da24ac0db10e9) (w 0x7c410944a187b6 0x52c41041f1851e 0x19bc3358bda8427 0x268c638827689ab)) (q (w 0x141e35581ab12b6 0x277a298c0d71001 0x3f47af45418b26 0x3f4395454581f2) (w 0xb5c39745d381f2 0x25444f461585b6 0xd8c73f462d9182 0x116c4dd466b8d56))) (q (q (w 0x1df622d89c68ef7 0x9a417384410b51 0x1cda3c3c6ab09b2 0x87413b487584da) (w 0x22de35581af1596 0x6c1b68b030f0d 0x229413b83f5051e 0x1a6412285670d56)) (q (w 0x19fc0ea80190026 0x116c062845908aa 0x180466c801a851f 0x16241e8833b0f0f) (w 0x1364161825d0b1a 0x3434c85670d56 0x116422a867f03aa 0xa3c2d4425d88b6))))) (q (q (q (q (w 0x159c355825d04d2 0x6c581836c84bb 0x9dc1fa89ab020a 0x1b2c00988a50b52) (w 0x9743448a1d052a 0x1a643558567048a 0xa3e0ea81d90032 0x16342c483d10f0d)) (q (w 0x21d4075825f1aee 0xa5c36286cb051e 0x1aac0ea825d0d12 0x97634c82450ace) (w 0xa3e1da8cdb0431 0x1a2414784d10035 0x98407580bf1aee 0x16342c483d103fa))) (q (q (w 0x6bc0ed81951ad6 0x1a6412285670d56 0x1102147c25d0032 0x97c37d85890be6) (w 0x22dc13b868903b6 0x1a6412280bb017e 0x22941fa825d0032 0x1aac2b3828f0b52)) (q (w 0x16240fe8260817f 0x6a0fec699032a 0x1a2461989e90d86 0x22dc08280c506da) (w 0x2fc0fe81db1f52 0xa3c45285a907ea 0x1aac009801904ba 0x2fe34c82450ace)))) (q (q (q (w 0x9840ed845d15f5 0xdb46bb85f3076a 0x2c0cb8f830b12 0x17bc7c4425d8d32) (w 0x17c1b488b70c62 0x19ac0d888a50b52 0x159c34c82450d56 0x1eb416487c284bf)) (q (w 0x97e13c80bf04be 0x35dc45b89db04c1 0x97c0cb8f83156e 0x97e34c82450ace) (w 0x5d4145902f10ad 0x151a12fc25f051f 0x26c441942979b56 0x217226cc9430593))) (q (q (w 0xb0c0ed46c3851e 0xcdc0fe82610c02 0x9742c685891aee 0x6c418681971f06) (w 0x16a42d38acb02ee 0x1a6412285670d56 0x276c77d425d817e 0x1b0431382e7018e)) (q (w 0x159c6b5825f1b3a 0x31e12e8699048a 0xec6bb866b0615 0x159c0ca81fd0b1a) (w 0x97e05f8699048a 0xa5434484cf08b9 0x6c4452805f04ee 0x1a6412285670d56))))))))) (q (q (q (q (q (q (q (q (w 0x3fcc3cc46c5817e 0x76c05f86c50f0f 0x133c00846c584be 0x1804148861b0d12) (w 0x16246bb833704c2 0x1b140cb8f830b1a 0x9142b386ab03b6 0x97c063825d0d32)) (q (w 0xc347c1836c818f 0x18a445b88a500be 0x9142b380c7035e 0x2a4a063c25d017e) (w 0x1b0c1a189911c3e 0x3a84425884920ee 0x181406381770516 0x1aac2c9856b04ba))) (q (q (w 0x428c6bf40c7848a 0x18a634c8c9c84bb 0x114c8008ddb002d 0x17c13b82950d12) (w 0x1a6412285a506da 0x159c5ef862903b6 0x186c35580c704ba 0x163436c830a8b4b)) (q (w 0x65c68887988c53 0x16942d581b10c52 0x9742b38699017e 0x18a22d2c6ab018e) (w 0x169c0d8830d032e 0x2fc34c85670b52 0x1b0e35580c704ba 0x65c362c27f0f69)))) (q (q (q (w 0x16323dac6990c52 0x1a240ca81fd08d6 0x9dc4d586fb05ce 0x6c4452805f116e) (w 0x1a6412285670f6a 0x1aac063825d017e 0x3e0c3c341fd8d86 0x1b0c0fe85a50cd6)) (q (w 0x159c35580c704ba 0x63c71d40c7817e 0x1a642b380bf0c52 0x7f40078eba83fb) (w 0xdac73f41fd817e 0x186c300446b8d56 0x9842c480110586 0xc2c01d8baf066e))) (q (q (w 0x163201dc6990ace 0x76c520803b1c76 0x169c83b81af04be 0x91435585ab1a22) (w 0x11ac0fe80bf0d32 0x180201dc567018e 0x1a240d7861d0db6 0x44520845703b6)) (q (w 0x16246bb833704c2 0x97c18681970b1a 0x2fc34c82450d56 0xd7c2b3846b03fa) (w 0x2fe063803b06ca 0x3c0ba899f1a15 0x7f401d835f017e 0x1a642b380c708d6))))) (q (q (q (q (w 0x2fe14588568077 0x21f2063c45713f1 0x18c20fec817145e 0x5a122c219076a) (w 0x429212fc625089e 0x3b436242c3856a 0x6c40b840e781ce 0x1a2437d827681db)) (q (w 0x1f840a78824889f 0x3b607686c488af 0x76a2d2d0010b0d 0x347c7d4818b1fd6) (w 0x400414086298d56 0x17c01d84bf0d2e 0x12fe0d8836b06c6 0x1a04131854d0e05))) (q (q (w 0x1c4c169845d089e 0x1aac25f868d096a 0xdac05f81b10ace 0x98e36280ed00be) (w 0x12fe5af8ce9194d 0x130425d827d2002 0xd8c1b5803b04c6 0x21e2076c6c501da)) (q (w 0x244434263992a 0x1692260c885112a 0x12fc14045a58d2e 0x331c43044bf8076) (w 0x23fa361c869088e 0x1b0c46e888714be 0xec1408fab0e16 0x407c43546db8626)))) (q (q (q (w 0x3b436d84be8f0f 0x21a225fc6c506d6 0x13dc07a46db81be 0x17fc65347b5a0d2) (w 0x1ed413b82e70502 0xec35584bf2002 0x3b400b81b1017e 0x18a225fc6c500be)) (q (w 0x3e1a3dac6972002 0xf4412485890316 0x159c3558629089e 0xf3c2c546299bbe) (w 0x9dc17385ff0316 0x1ed422e86290ce6 0x1aac1b5805f097e 0x1b1400b81b1017e))) (q (q (w 0x11d427280f4897f 0x34345af462988a6 0x19ce2b390010b4a 0xf4e1eb83d3194d) (w 0xf5e4d581d90431 0x3b0a3dac31913dd 0xe8243ac4dd09d2 0x1d2a452c329085e)) (q (w 0xbe436b82070786 0x247e5c58b8f05fe 0x222c4498b61112d 0x258604a90029243) (w 0x40ba4cdc0d71af9 0x20ee2f78e9f1076 0x267e33e86c91f0d 0x120c1a183770b5d)))))) (q (q (q (q (q (w 0x15fc2bd86630ac2 0x16be57788508aff 0x26ee1458aef10ad 0x12a42288b492161) (w 0x277e34d883c938f 0x27a68038e2f182a 0x422c42e89c7109a 0x305415789de938f)) (q (w 0x21744fad09513bf 0xb544e3884b1d2a 0x271e00a800f0032 0x420430f83590ab1) (w 0x215c38a8537095a 0x2cec2c649f98516 0x111c7a2869904c2 0x5ec0ba81790012))) (q (q (w 0x213c7a280969403 0x34406e82610d32 0x2bdc1ee877f0196 0x245c0b185470a96) (w 0x28043e189f9109a 0xad4159883d003a 0x6414e82a3055e 0x5d400a800f02f2)) (q (w 0x26ec42888531082 0x212416a90950dc2 0xa2c8184a01938e 0x28de1458f74945f) (w 0x25a547ce4d1a8d 0x58c40a89671686 0x744fc884d122e 0x391464582ad053e)))) (q (q (q (w 0x158c5478695107a 0x1a945178a37109e 0xb1436089f30f86 0x271c4248a0110ba) (w 0xb5437089bb10a2 0x210400a800f0032 0x280c427496790a6 0x27cc4228a8f0d22)) (q (w 0x1f0c352908b1092 0x3c00c86c11d2a 0x16ec75049c7802a 0x16ba500c28b0b82) (w 0x16be14588570dc2 0x2a3e57f8d4312dd 0x2a3c1a68eff08cd 0x314c1d587770f7e))) (q (q (w 0xc645c68e6f0ac6 0x98414e8a72954f 0x32c06f883d0d32 0x5d4565c17908ce) (w 0x28042d78aa7109e 0x1b8442088530516 0x1a647608260959f 0x5e406580df107a)) (q (w 0x2bbe189817b02ea 0x29a441e85d90ba9 0x2bbc0bd817514be 0x16bc553884f0626) (w 0x2104429828b1402 0x271c42e8acf0dc2 0x420c00e417b908a 0x4fc0ab84a70e2a))))) (q (q (q (q (w 0x277c4f482f9109a 0x6416a817b1092 0xa2c42b8015001e 0x21220bdc9c710ba) (w 0x5ec425800913ea 0x21144e3885d1402 0x332a0bdc6e112ce 0x1a943fd428b8d2e)) (q (w 0x30642258e548b5f 0x1b43a987590e4a 0x6dc23345d580d2 0x7260e4816e836f) (w 0x1da41058f2f05f9 0x18f431b859d0392 0x307c2f185c3111e 0x418c1128eee8393))) (q (q (w 0x21061c281110ff7 0x1cac2e1888f0392 0x34443f8c190ec2 0x100c42041c981ba) (w 0x170c44781c90756 0x3443958eff129e 0x1c22068c87f01ba 0x72635a865d19fa)) (q (w 0x9c71982251c71 0x15e465d8e550bbe 0x223c32e865f0d7e 0x210612688850632) (w 0x29e40d5856115a5 0x18e431d88610af2 0x263471986050632 0x221431a88410dd2)))) (q (q (q (w 0x36444185c3049a 0x225c83e86ad0a86 0x38cc2d140d985be 0x379c32189090816) (w 0x11dc43f888f0dda 0x14444185c30d7a 0x218231dc6b7112e 0x222c31d86051bbe)) (q (w 0x190c1bb84608c77 0x18ec446898d02aa 0x934442865f0c6a 0x225c02888830b86) (w 0x18fa0aacf970d6e 0x18ee1d184030bda 0x3c1431d81290e95 0x554114822510c2))) (q (q (w 0x197c35f86b70d7a 0x221431a887f111e 0x35d2094c88b049a 0x26220aac9f70786) (w 0x2fa31dc94b041e 0x13ac7704841a136 0xdc602f8370909f 0x3ba429c1751819)) (q (w 0x12b45df40ef81e2 0x50e29e814290af 0x17da4b3ca371a5d 0x170464045f78e1a) (w 0x17b62e485ec93eb 0x37722dcc5b9136d 0x10b485f49b783e2 0x156629e855894f3))))))) (q (q (q (q (q (q (w 0x29ea1cac68b0729 0xef460b4a7b8ace 0x239e18c88e6954f 0x3f52463c307118d) (w 0x41948194acf819e 0x2bbe0378e1695a7 0x27aa57dcb6b20c5 0xc1c58649eb8d3e)) (q (w 0x2c362d9906a860f 0x247a4d3cb83134d 0x16cc04b491f96d6 0x28410a8092812f) (w 0x16ec49240a98152 0x3fc4414421591b2 0x24942d9891a9643 0x2d1e21c8b9a9677))) (q (q (w 0x20225a7c5b71249 0x21825b0c0df1c7e 0x21ec5b08b798076 0x246438c97058a) (w 0xc942ec8d2c9703 0xc9615783131d92 0x3f425a7cb4f1275 0x2e0e0048b8114c6)) (q (w 0x2e0454983431a21 0x9e47ec4b8d9706 0x2e040048b8d1723 0xec5c84b8d94c6) (w 0x2e0c0048b8114c6 0x298c5c680ff1032 0x2e0e7768b709703 0x250a519c0df1465)))) (q (q (q (w 0x2c6444c8b8d8aea 0x2e045c186af058a 0x3dc7f386689707 0x1adc4c88a9305aa) (w 0x2b045494b91888e 0x2b061628d110686 0x377c1a186051722 0x2e0c68881ab0d56)) (q (w 0x242e287b702e6 0x15ac5c0863506ea 0xc242b241738b26 0x1adc5c885d70b9a) (w 0x111c23f85231b8e 0xb140b9887a88ff 0x118c5b58c0a8acb 0x17245ae45c588c2))) (q (q (w 0x147429185c48b9b 0x1adc2eb8adb0f6f 0xdd422386ab0aca 0x17122b2c5670ad6) (w 0x2f0256dc4470a3a 0x41447094b5d8656 0x2faa5c1cadb16d7 0xe9462d8c1f18ae)) (q (w 0xc3474443a5888e 0x2d4c00d80170022 0x22644fd88129723 0x27ec30c8e3093f7) (w 0x33645c885f109e2 0x10e4223803b0d56 0x15944dd85671702 0x1c54363904093f7))))) (q (q (q (q (w 0x15944fd887d175b 0x162a0b9cb8102e6 0x17cc65e81ef13ce 0x36dc5c1456585ce) (w 0x111c49386b70bae 0x13140b9856b06ea 0x1adc2eb87b6898b 0x1ede22383750ad6)) (q (w 0x1edc1bcc3791311 0x131626284470012 0x204a2bac5751e19 0x13642628ab109c2) (w 0x5ec2b244c5858a 0x1a9c36385330e06 0x2e0422384c50e2a 0x15961738b08898b))) (q (q (w 0x1ede79d81bb216d 0x111c23182791da5 0x319a4fdc2c510f6 0x35644144b838566) (w 0x15925dfc1730a12 0x3cec75445658d4e 0x159450781950c3e 0x1c545df8b61111a)) (q (w 0x2e0421c8851124e 0x21464fd84c502e6 0x8dc0f78f3b1d85 0x17cc5078cbd0c3e) (w 0x5ec68941ef8872 0x7bc2b2909d077a 0x2efe357857496c3 0x3a2a5e0c87d13f6)))) (q (q (q (w 0x4241cd82490372 0x4463d830b03b6 0x14e445683bd0036 0x2d840f784390f6e) (w 0x5ec173410995d6 0x6e408483548373 0x2f040f78b610a12 0x13140b98b8108ee)) (q (w 0x21f2084c00910a2 0x2e040848715177e 0xde45b5410993f6 0xe942eb8db715b6) (w 0x2408486e10d6e 0x2e0431a8375088e 0x3f0a084c9fb0ad6 0xd0c4c781190626))) (q (q (w 0x1ec6b741739526 0x399c7e2839b02be 0x2a4c4a689e70686 0x4245c08439088e) (w 0x3a0c1d541ef8012 0x40407d8e630346 0x17242e781cd12e6 0x2faa07dce630756)) (q (w 0x2460f83a50ae6 0x7bc07f8b208347 0x17120e6c0090212 0x3bc45b541ef97f2) (w 0x68c35b8db70bae 0x1adc2eb81ee86ab 0x2422381a31b6e 0x2c405a817283df)))))) (q (q (q (q (q (w 0xd5443d40b1959a 0x18d41ba8447058a 0x1b840e685931702 0x2a4c1a188a8816b) (w 0x15b44c780dd01f6 0x31646db86690ac2 0x3ee35b8009088e 0x171c0588e071321)) (q (w 0x1ddc3bc87bf137e 0x111c6db83750346 0x2c635b8e2918b2 0x3ec05882790b99) (w 0xdd40d185930d6e 0x31645b585271036 0xdd422381a31b6e 0x164c5c084390c6a))) (q (q (w 0xb2405a86e1039a 0x7bc48d40b1858a 0x18d41ba82c50162 0x16a2058c1091702) (w 0x1a8c33e8a1d0422 0x2d41738e26816b 0x10e430c87151736 0x73405889bb1702)) (q (w 0x21f42ba8942816b 0x2c416286af016a 0x2c60588bc0816b 0x2c430c8715141d) (w 0x2e0421c81cd016a 0x2e442e08bb48163 0x283c21384331f1a 0x1c543708619175a)))) (q (q (q (w 0x9bc38140b583a6 0x1b1c29981c104d2 0x10cc19d80110062 0x3afc0c5865b084e) (w 0x324c7e682370be6 0x211205ac715016a 0x9e482f40fb9402 0x1f940a782ff055e)) (q (w 0x10cc57282210472 0x3f344928ea91052 0x2b4c71141099926 0x220a0b9c6190a0e) (w 0x53c17f82af04f2 0x2b9411082390fb6 0x236440f8f8d0866 0x324c7e681090b76))) (q (q (w 0x6e429c853302e6 0x3ec16284770aca 0x2c405a87150dc2 0x201a05ac45f0012) (w 0x12fa084c7fd0b76 0x344444e80130016 0x53e1d883ad0ace 0x5ce46c85c31275)) (q (w 0x382485489e716e1 0x165458086af04c6 0x98c23b814e839b 0x2d42ca8b010d5e) (w 0x5a0e9c0090162 0x377c44e83f509c2 0x1b120f7c5671a22 0x7bc82c42118022))))) (q (q (q (q (w 0x16540b981d3039a 0x11dc05a82631602 0x2422386af058a 0x11dc44e40b58162) (w 0x1654580856704c6 0x3c8a0e6c0090d5e 0x159c34c8b71031e 0x3d24293900e83a7)) (q (w 0x5cc30581cd035a 0x1abc16282630b2a 0x2e320e6c009088e 0x11fc56041ef858a) (w 0x377c35583430c0a 0x7bc2b585931a22 0x7be05a81ad0d5e 0x226444b8b051e91))) (q (q (w 0x117c0d681d303de 0x2c405a8447058a 0x2d941d541d38016 0x4bc334851d04a2) (w 0x33240b687c50f2e 0x175c6db8b7912c6 0x73431a84470d6e 0x15ac0208593016a)) (q (w 0xb1405881d310f6 0x5b605a81d310fa 0x3d240e9c5271591 0x388c5898ac7035a) (w 0x2422382c502da 0x2daa0b6c0b50162 0x73431a81a303a6 0x36dc35b85d70b26)))) (q (q (q (w 0x2458980b5158e 0x6b622380b1058a 0x1f141d5851d025d 0x4bc77f8962825f) (w 0x6b42e089151156 0x1adc2eb84471b6e 0x2456382c51626 0x2d40e686350b26)) (q (w 0x40454940b58162 0x2d60d680b50696 0x258c06f889d16f1 0x2d40b6856708ee) (w 0x298c82f40b58162 0x2405a8c9304f2 0x38744fb40b18162 0x37141958aa6816b))) (q (q (w 0x4be31a8857160e 0x26120b6c2c511c1 0x33fa0d6c6a90ace 0x238a0e6c6a50a6e) (w 0x18fa0e9c2c5012a 0x37043b441ef8bda 0x98e06f8fb284a3 0x9be1ef83dd1311)) (q (w 0x21ea1a5c1071a81 0x83c2ce43559cea 0x2c9c1c1420b8416 0x52c4194379870a) (w 0x11fe0a1855e874b 0x131638984af0ce1 0x1e6c4ea8dc12021 0x15b6224844b18a6)))))))) (q (q (q (q (q (w 0x383a2abc557072d 0xec422e457386da 0x1a0c69d9087001a 0x17160b087ea8aeb) (w 0x308a2ebc2c911fd 0x243c2568dc51d4e 0x11242258e0c8c17 0x2e72334c46708c6)) (q (w 0x1a3c61f46718b66 0x1e5e442889512e2 0x391a3dbd05b0a8d 0x35b44458a8f1566) (w 0x3dc1a181170196 0x2df44b2849b111a 0x2e3c2a3850907ba 0x1a941758a831716))) (q (q (w 0x93425488990f2e 0x22140b1888f08a2 0x28f23cbc8931106 0x40241c248518692) (w 0x1efc3e087771b82 0xdbc55d47c186ae 0x1dac58f48579d6e 0xf0460f874a9153)) (q (w 0x24563468d06915b 0x185a4a6c5190e95 0x258e3418d3b005e 0x15224b8c4e51d6d) (w 0x1c22288c5110802 0x3247254985943a 0x256e4ad8276931f 0x279e3fb8b0f1a29)))) (q (q (q (w 0x222a500cf071131 0x1443f888971516 0x362507c893110e 0x225475888891516) (w 0x4a437440d9941a 0x1814506889505be 0x224c06c888b1bbe 0x221c50790a91106)) (q (w 0x283444a88991402 0x29142bc40d99032 0x38cc6e8822107fe 0x220c5888a431032) (w 0x26942b0834306be 0x93444286ab0b52 0x15ac0d58a0d112a 0x225c61e80a6941f))) (q (q (w 0x186c40c82df1322 0x225a053ca0f0c0a 0xa544c886890d22 0x414125827705aa) (w 0x62c3e581db08b2 0x264214ac83d0322 0xa5481788971f2e 0x377c0d9861d0c0a)) (q (w 0x364053888b0ace 0x280444386ab0356 0x2afc7fa40a79132 0x218206cc4ad14f2) (w 0xb7439740a7814e 0x15fc2ed8896852b 0x283444a888720fa 0x2a1c27684c08aff))))) (q (q (q (q (w 0x4546468c651112 0x28064438a0d112a 0x2b44395804905c9 0x279c5878e93106e) (w 0x62c0fd888b1402 0x77443f888f0382 0x41745d88dd300ca 0x221c0a58051112e)) (q (w 0x28f6033872a941f 0x8d417e87d51d26 0x374c82e8a0f0442 0x3dc08288190296) (w 0x6ac053887f111e 0x2802055c0ab03ba 0x7044f3818b03f6 0x46c17e80650442))) (q (q (w 0x14444b88871c82 0x3042500c14b05aa 0x20645008a0f86be 0x29c12580ab1d16) (w 0x4541cd40ab8356 0x16b42b089210626 0x2ba41b1866b00e6 0x225402881ab014e)) (q (w 0x6dc4424a01941a 0xcc4033841107be 0x46c32086450626 0x223c08b80cb007e) (w 0x18144ad403f82be 0x3dc17e864105aa 0x222c54385db007e 0x7d4449815f1e9e)))) (q (q (q (w 0x3b343ea822103e6 0x62403c8d5b0382 0x7540558a010f96 0x225c0d586ab107a) (w 0xfe506889500a2 0x1424055c485110d 0x36cc705834306be 0x626053883d0c4e)) (q (w 0x142424c83430155 0x3dc4cf8e0b134a 0xb9c0d58fd71d16 0x2ae053883d007e) (w 0x101411482251159 0x2224320863f0af2 0x158444580d90bb6 0x2adc84787f106be))) (q (w 0x2ac30286191126 0x223c0c481db0506 0x267c028889710fe 0x6ac7eb8e8b01ee) (w 0x29c41e803f05ce 0xd98016 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,66527433515093),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(27,116561655931021),(29,15504023733),(31,8523301084546572034100),(40,139101711269940),(42,1108012517093875847),(45,13825794191),(63,900812295524917382),(64,44531429889935437517165440723790659588),(66,1148557009375387855),(67,9408979020804720935127),(68,139649050722388),(69,153825243458003363206049343902041046581252),(74,139102516093015),(75,164714279950016639465063052577125869699076),(83,139653480349748),(84,62871743399174749788635270),(85,8781690621112668725300),(88,123703179010133),(90,314474553079719074496292274222),(94,8523427204580276338740),(95,1966243),(97,75566940623001156504969363),(99,76473634987712128990503090),(100,7315234848),(104,245024075824961200627850586946425667624966),(105,5704687635),(108,69822882484603316664598580),(114,207993875794555023565875363844),(115,1080963426908545158),(118,5172608729973948614073124075487364),(119,959353042293014580),(121,7859209291242790887558),(122,98966516703367),(125,900809544128471145),(132,8486403079601895841820),(138,14027227188),(148,35726653534922220297026894698685997108),(151,8892371100951109099721),(153,876630),(161,9445881502405955821775),(163,38387896246746154290192452),(164,75263823593770421912248452),(167,631421964108148021979019542697),(168,6510051376),(170,4686036001855420047430),(173,85771571437601),(180,53332622827593),(182,1139536064278200407),(183,161631296610310),(184,127008962560166),(185,9298239987019668201577),(189,140200551669881),(194,1315079681447600132),(195,1315106069726666756),(204,810742502202318980),(205,125355601207437),(206,1026919682631049348),(207,69825498570825),(209,37783396479476191304785992),(211,1121523314164293729),(214,1040457422434017446),(217,1040457422433755271),(218,3911029531088892821543),(219,3911092592480805748742),(220,140200551743609),(228,631423777164660360175984369734),(229,544994385696727110),(230,9408852906269715611783),(231,38085074311363110877102110),(233,1139537157682937943),(235,77077913371531361771659426),(237,102266259734690),(247,20605326119329653072569700807524859948),(248,105016045478050),(252,73753182891143742128193677),(254,139649252040791),(261,468430990793498671),(264,8855419053362740609158),(265,14227767329),(266,9298194951023394496617),(268,1144052860663316666),(269,76775645059170552631640265),(273,69218862422775455957721223),(275,17614238573113873849913672600012554271),(279,837766848812695697),(281,1013431976379195542),(285,1080961229026295973),(289,11953940565911115702276),(290,76776087835077566113726638),(294,117110068994100),(296,262465353659940037060821401609),(302,9076838541687466401955),(303,42374132442593672772134381995492262023),(305,46734143561745),(311,69827377635407),(312,8302039254097393516596),(313,34088954470432),(314,9408924972110560551113),(319,80273342496881),(323,53331213074449),(324,633902378211994207992644591822),(325,75566940564456010818404530),(327,139103724937379),(330,14352138904777051815980),(331,9664471134),(332,563017031214342189),(336,1819512527667970077),(340,8389091357),(344,14905541230839514701856),(347,68723033800733),(350,98959536431133),(351,5172633493307947764658478781366352),(352,851279847053607069),(353,68725181227028),(354,16979255381),(356,138546988941399),(358,77380661434351571055165597),(359,9335079439123485098071),(360,138551150149788),(361,1148554810150936802),(370,67625804152854),(371,140200551743650),(372,8523368653936024158343),(373,7933059317379904643124),(381,3837386693622570016800),(384,80273342496835),(387,279806489139381418888288976900),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(401,77078356133924276428005582),(402,125902470553653),(403,12027664488512367419398),(406,1703885830509142358531638078619654),(413,954875284611965060),(414,1026932878649892996),(415,1026937276696404100),(416,1026937276964839556),(421,968378385436033159),(425,12027736550504854511622),(426,756672915240050772),(427,13503584177088541343790),(438,963883583378350214),(439,1035941177416278150),(440,1035947224730230935),(441,1035945575865442438),(444,802216581217963555740656402436),(455,9076811516241478590614),(458,626472924403044530714580517032),(466,16912449569),(468,46733271146516),(469,15053020595190753755202),(471,923326993851793540),(473,932334193106534532),(475,468426593351049284),(476,986377388634980484),(477,14647043593584213409810),(478,119860593524899),(484,604187283170069174335345115336),(489,1121523316177870989),(491,76776087835077566113988807),(497,2535563673064559194522267037335583),(498,38387453479846891496267846),(500,7933005284632488460420),(501,572019280922140745),(502,98964435804189),(503,6641530474811787673652),(519,53331481591825),(526,2271892346101135253292025345753104),(530,436892599463444511),(532,123157382676532),(536,77078245457959033133957282),(538,170159960956085299226799474416864209502239),(539,72845344589573134576918664),(544,1144046262788145343),(545,657599221734318167),(551,5172623589183797923290388723187862),(555,123154966773793),(558,981902380739747986),(565,127008761372807),(567,1144032512986611838),(568,972894630655205523),(573,8389042205),(575,633902377437149884406499500192),(581,8523364153085176357026),(582,69825297104947),(583,508967237810987025),(585,1148544913740849359),(586,1769950940997263366),(590,999917878962077846),(592,468430991934496847),(593,1013428127551529110),(606,53331481894944),(607,5172608729973948614067076291772548),(608,9150548947440507879476),(610,140204444491991),(611,52232909922324),(618,1148552611329007782),(620,139654889177175),(621,628949711360505988119847649435),(639,631425893485996649898248151202),(640,138553499222172),(643,8781690633208638980265),(648,436896997912944672),(655,4612176966316739493941),(662,468430992873914404),(663,2555846082063747991168796903096350),(664,963856087936049173),(671,1148557009375518889),(672,20937612818534210775861838628795260994),(674,32038969473756370651242500),(683,8412688191693260398790),(684,77380661366789332052598982),(690,9445881516150320627874),(692,15436906723),(694,144297005627753963531376739884114643533828),(695,4501496501875354517541),(696,3726688205987186515988),(697,5152341178370925285348833846952070),(698,41875732781496597018722297416554807464),(703,2743306115886801725554539441054200357103894550),(705,1144046255203950665),(709,129757741613220),(711,3984965149811403816965),(712,247607957346947703477347958790),(714,1080990367828877417),(719,69827377405983),(720,5071206587893929989214439466221718),(721,2150173131189928875084353894891550),(722,8707894651365021622478),(726,1148550411634393254),(727,1148541614467752086),(732,4685981958111545188425),(738,1134986279256858657),(739,1819524075560099884),(742,98964436107371),(744,8523726907),(745,1787965338030366724),(746,10810246937490305335305),(747,138552827437180),(756,13429734148748914294828),(757,13429788193594314162220),(758,37480722248663321169739820),(763,9408979020802640289954),(768,1135039063399170220),(769,1135037413527748780),(773,623991603198919687464784199776),(778,1751958533391613983),(779,1031448573777617060),(782,9076883578784056729766),(788,73752555643291295095881863),(790,558512880086581315),(791,77380661375799829842083990),(792,1144046262788145326),(793,117111814070405),(797,69827377741871),(820,3911092592480604028934),(821,127008761258119),(824,544994935452770372),(825,41376907172466382389112919395623305348),(826,1130522268155822230),(829,8892344070555641086088),(857,1153058410315030729),(861,37783470270965980770877486),(865,954862088324046916),(866,131951194325124),(870,1103494072113733764),(876,1031448573777313925),(877,116559507267605),(888,77682892848727232232439986),(898,1153061708313116862),(899,1144045712428294318),(914,1751936540138848260),(915,138546787393569),(916,1769950938648330244),(917,1787965337157812228),(918,1121526064957112516),(919,1751958533056086060),(920,1823994134176776196),(921,3318039),(922,1842008532686258180),(923,7748447747163028619411),(926,3252489),(927,3318025),(928,3318029),(929,3318031),(930,468430992672219143),(932,25994340227052891329839108),(933,262470492037476332793191841836),(934,3219739),(936,3318043),(938,3219749),(939,3252517),(941,3350821),(943,3252519),(945,3350823),(946,1769972931565568044),(947,8389492795),(948,1783483730447679532),(949,14352044320389790793794),(950,1819512527466643500),(951,1842030525603495980),(952,33853833920188962826453008),(954,2271773491464582780496249394085892),(955,14499618272979467206722),(956,14942340130748496445506),(957,9076897086833690034323),(958,74357940935341589365407891),(959,3911092592480805453844),(960,1139547059462455416),(961,80273342496875),(962,14315123807345938309124),(963,1139537713680515240),(964,262473514794756239832910438404),(965,3318085),(968,3252551),(969,3318087),(971,532368623166786651437090275380),(972,92368775725188),(973,14610298737421724516418),(974,3318097),(975,1026900988382969956),(976,2271892347914856037619194541916176),(977,74357719596934553090506952),(978,900800198816596040),(980,2555846082366163931527589801771038),(982,954843394345042004),(984,1134987379439861884),(985,1143994578694602878),(986,486445941139349577),(987,123314603042287726832926752),(992,1405099412452998472800808536927540671334957074),(993,963850593599782998),(995,1035908187637710950),(996,1008886589873487968),(997,810728206269186100),(1000,657604719426961424),(1003,14563614787),(1004,54429382639636),(1011,76775681912113108325081253),(1012,68723637919792),(1016,1040457422434017449),(1017,5756041750219114651701),(1021,980486294215325734282193403936),(1028,1031432075196407828),(1029,9076811516241478590662),(1038,80273342496798),(1046,554003234286264358),(1051,18611342091828325623268568281328533508),(1053,76473561187227784720318664),(1055,4058752127208774099017),(1056,139103590449315),(1057,3837377668281373466660),(1059,1139543211977056432),(1063,139102516789344),(1064,6641291790629210759220),(1065,896314743211597958),(1066,138548934582325),(1067,334876068919159280285267509521704643772468),(1069,1085497264380436561),(1074,2150098844208105591415719610859524),(1082,123709354000552),(1088,8892362091552025682056),(1096,468430992672546863),(1102,8523413693230765908102),(1104,29140279623709),(1106,8892303538159263228040),(1108,2150158272584468679683760567369732),(1112,69823015157791),(1113,13429734148748914237484),(1114,17046683681),(1115,1040457419950776470),(1117,69822545387549),(1119,1116972980930379896),(1121,8486403092793753395252),(1123,14647138180724011745284),(1139,468429892288585764),(1148,5704687645),(1156,508963938873499696),(1162,1121528813736173783),(1163,6510067760),(1167,37782252641724884629028896),(1168,623994323761534548371153911860),(1173,968354193227153521),(1175,1842030525804879918),(1177,7583809553),(1179,1148557008301646014),(1186,463922444504809545),(1187,463924093772251215),(1188,46732801212438),(1189,69827377741886),(1190,17614238573117500627372516487536672799),(1191,563012081533165641),(1192,1040422781911310423),(1193,140754200223957),(1194,53332152991775),(1195,46733271195701),(1196,9408812373322977894598),(1198,572024230469492798),(1199,1153061708313116883),(1200,1139480532833984596),(1201,567040921078029975302104744073),(1202,9408839395470833500310),(1203,77380587638373577205080233),(1204,8523849788),(1205,7969952822025367494789),(1206,1139534414608760884),(1207,495453140528439366),(1208,7859240829085774225460),(1209,68727664902197),(1210,1139547611097399511),(1211,1153058410315129045),(1212,140204713124056),(1213,64987179143083960426365063),(1214,486445391383535689),(1215,123616465476733269268643844),(1216,1139543212245663940),(1217,8301940153461960220805),(1218,631423777755100322561103593634),(1219,8523368657784919367830),(1220,69827377872990),(1221,129757741752483),(1222,8855473082259450224692),(1223,572025876179689504),(1224,69827377872958),(1225,9445881522748867313852),(1226,8486529217774857560160),(1227,12819243040),(1228,92367500353616),(1229,29139004432392),(1230,572019281996005438),(1231,9408970008103478436002),(1232,68916741666347340694356100),(1233,130857387475110),(1234,130857387475113),(1235,2576145825548438615441329004773407),(1236,46733808001044),(1237,1144046262788087982),(1238,67623522172948),(1239,1139534415010627612),(1240,8523538463),(1241,29140413816852),(1242,69827377405981),(1243,9445818447611515347106),(1244,1126004373065261210),(1245,15503483006),(1246,7969898771126277111828),(1247,8523849781),(1248,7583793169),(1249,68723503702036),(1250,1139536614974136484),(1251,1148557006623498361),(1252,45633759518740),(1253,508960090515644448),(1254,8389607477),(1255,2271904730338006202848682145497134),(1256,69822209851423),(1257,9445881522749001547998),(1258,32039670540121858879045636),(1259,62126567981073),(1260,76171329727819428086251716),(1261,1139514621721690274),(1262,76171182104325592368906373),(1263,117108928127037),(1264,37783101313563761207377956),(1265,8412417925680926089244),(1266,55531042127945),(1267,810733703222771764),(1268,959356339216982078),(1269,42208039780443430966429943704715862214),(1270,1139514621251829917),(1271,486445941139349572),(1272,9224471042172615540923),(1273,139099160354837),(1274,4464566976134219612168),(1275,8523849836),(1276,9408852905719019888797),(1277,8322211925),(1278,794718),(1279,6510329887),(1281,55531042054164),(1282,1153058410315161816),(1283,62128917127200),(1284,314470321470415540720478142508),(1285,1826913),(1286,16711581748),(1287,77077544364579097322766486),(1288,382843355278901268),(1289,9002984003701568995476),(1290,9194176532),(1291,572013783363952671),(1292,12683968544),(1293,77380550699847784177729740),(1294,1148555905367113890),(1295,68723033899040),(1296,68727664943149),(1297,46734412161044),(1298,68725986730032),(1299,10133700616),(1300,508960090515308561),(1301,98966516178965),(1302,14026547232),(1303,1139537160501665897),(1304,5704671252),(1305,5704687652),(1306,16711483444),(1307,16980418723),(1308,6510329885),(1309,9445881522749001547966),(1310,14647012041997536010244),(1311,8855464086055177527368),(1312,74357940935341591244529842),(1313,8412616116498780954676),(1315,1085498363892047953),(1316,10133700628),(1317,68727664648261),(1318,138554573168781),(1319,9999917124),(1320,2064491),(1321,5704810549),(1322,131952670416969),(1323,131954818482273),(1324,9482775008694309814369),(1325,8389001245),(1326,553977392339886100),(1327,8389304373),(1328,98967321813077),(1329,5839167541),(1330,9408974517204422500559),(1331,9408965512754617892927),(1332,68726725189652),(1333,40134791921671),(1334,4612172464368527114300),(1335,10804690952),(1336,8389287996),(1337,68725181546556),(1338,7584096329),(1339,55531042054197),(1341,616566683636723464728281989286),(1342,135251070722077),(1343,139649251811423),(1344,46732801359908),(1345,794704),(1346,92368641007625),(1347,8855464075059792781364),(1348,139103321096220),(1350,14966071328),(1351,7423673912400549873440004898406470),(1352,1148557009912430780),(1353,47834460635158),(1354,486445941139071012),(1355,68723033915421),(1356,11275083809),(1357,11275001879),(1358,1153054011731583152),(1359,2039860),(1360,12818284576),(1361,9224480056518695886995),(1362,756674562896601117),(1364,16913473660),(1365,9408803352377679986851),(1366,9372026978707803414633),(1367,4058752127208035762198),(1368,5839167517),(1369,468430992873742368),(1370,1121523316177813670),(1371,14362534021),(1372,8523409190731657134287),(1374,9076770979995400183955),(1375,118761685827731),(1377,116554071703575),(1378,495453140528439334),(1381,8449347465716450369604),(1383,3557064723),(1384,563017031214735420),(1386,4612194982366663966756),(1387,32644834507270416788389897),(1388,463922444504735766),(1390,534852968530387162199607001220),(1391,9445872513900143747260),(1392,8855473099851636269140),(1393,572025877991768095),(1395,77380661416341023655182433),(1396,9408879935013365555335),(1398,1067447680156934276),(1399,40134254968849),(1400,9408852906269715513494),(1401,981901280825409620),(1402,4058752127208035786790),(1403,563003285440143392),(1404,4686017992406793510960),(1405,217711691284512),(1406,72846082459336082153635976),(1407,544992186539229222),(1408,1080989268317249641),(1409,9003096601389707141321),(1411,1085494519158989007),(1412,633902378211998707192077582498),(1413,9298240002412830990441),(1414,4464575992131244785671),(1415,98966516506685),(1416,8412616116501197168692),(1417,9298185943824139755625),(1418,62126568210477),(1419,1148550411634622633),(1420,1148550411634647209),(1421,131400163344446),(1422,9002979499001624690836),(1425,5704810525),(1426,46733808017437),(1428,69825498669118),(1429,123314603042287727034376258),(1430,4685972948162437439538),(1431,8275537589216073184804686313168962),(1432,4169459613798752854093),(1433,9445746393866841956372),(1434,53332421115935),(1435,5192928283521803164900275335512086),(1436,4685972947612547407904),(1437,9298194966416557285481),(1438,9076811514592278274198),(1439,69825498669088),(1440,9445881522747390746814),(1441,46731391918099),(1442,77078171589914098054824056),(1443,9408924972110761762992),(1444,9408812373322977894601),(1445,1823994134915096582),(1446,1080933736537448515),(1447,9298240003512342618217),(1448,34155991781788153232621605),(1449,1144034165945630846),(1450,62871559003799854209179781),(1451,62128917159968),(1452,69825297080351),(1453,119988581118641876857143300),(1454,9003096602489420095689),(1455,1121523316177797284),(1457,1135032458007085123),(1459,572025879736918076),(1460,563012082808430628),(1462,8389099579),(1463,69827176046639),(1465,9999482888),(1466,1098981675319459988),(1467,307042983687519092713074475052),(1468,127008962314292),(1469,8892362086054467592393),(1470,1040453574143418569),(1471,9076798001594171465878),(1473,8388976657),(1474,9408979020803647135934),(1475,468430990793400358),(1476,1135025313731870844),(1477,8388976672),(1479,1024059),(1481,544994935452770340),(1482,3911164653923268296724),(1483,3837386691975651647561),(1484,3837386691975785865248),(1486,486445941273698372),(1487,1108016365720846487),(1488,8523595835),(1489,1071983720276877513),(1490,468430992873545735),(1491,8892235975917911023752),(1492,77380587633871627313725472),(1493,572024229395554336),(1494,1148550411634614491),(1495,108312969494662),(1496,68723436421151),(1497,468427692459982865),(1499,631425591586668718407550746814),(1500,1040449725718405270),(1501,572025878662856735),(1502,7896161312436235182112),(1505,468429892288651341),(1506,9408947493956987895931),(1507,26391433445407),(1508,4990022472863264538348701790502920),(1509,69826370846779),(1510,5111771402567281864138860839272596),(1511,9408979023553701355727),(1512,6678514081137148731528),(1513,8043748802220925706402),(1514,138553499181212),(1515,2271899778577775274351287710793772),(1516,631424986680919950936589779111),(1518,69822209974304),(1519,132506655146159),(1520,981902380337037398),(1521,972895731106521223),(1522,9408947493957323702462),(1523,9076798001594171441302),(1524,2576128491365168170659189658861612),(1525,6107603012),(1526,468429891483254789),(1527,999917878961684551),(1528,8523368657784785150088),(1529,9150670547930928717944),(1530,1139547611097391305),(1531,29140346839060),(1533,6510207008),(1534,69825498185759),(1535,981897982156251301),(1536,122408425186410819356295234),(1537,119688342092277903713206338),(1538,1148554810352132309),(1540,4612194982366664065072),(1543,212947752088533837111596662804),(1545,4612194982366664106052),(1548,1824004582758588422),(1549,1148538315932745878),(1550,968391031363379333),(1551,8389492827),(1552,68727060406304),(1553,972891882211819653),(1554,68916741666351189388239046),(1555,7416401858482093326352),(1556,633902378359595187678180262094),(1557,633902378470248625024578281678),(1558,1148557009912176828),(1559,572025879736934462),(1560,15052921508301967499268),(1562,999917878962077831),(1563,999917878962102407),(1564,8523413694331284504783),(1565,1144046262788145329),(1566,69826371133471),(1567,1148554810553671896),(1568,1144046262788169902),(1569,3837359659931050475552),(1570,1842000837849948164),(1571,47833655017479),(1572,3154370577),(1573,8523620383),(1574,4612154448320548937801),(1575,72241804197143180798927044),(1576,31435871780660139847598089),(1577,3837386691974577856580),(1578,807170154911494033511581073480),(1580,68726255427661),(1581,8389353532),(1582,792726454291169289),(1583,468430992672694351),(1584,9408979020804115931168),(1585,109958142754883),(1587,4026900497),(1588,436893149621911583),(1589,1148538315999994054),(1590,88255422209552704338296836),(1591,6778691589),(1592,122608969900183),(1593,53332622778385),(1594,38085258972461381533925406),(1595,9445746393866841956512),(1596,572025879736934494),(1597,1035950524204638342),(1598,9187451443338951557268),(1599,9445881522748464136354),(1601,68727060865077),(1602,139102516477980),(1603,1080989266169765993),(1604,131404995559591),(1606,6510272543),(1607,508963389319012425),(1608,1260136400224025736392056744787298702361624607),(1609,1035937876733272169),(1610,1080973873006977129),(1612,5172623584951930333818784113606856),(1615,1148557009375518882),(1616,1121527164602957921),(1617,8389042212),(1618,1099008066954502308),(1619,1121526065091354820),(1620,9076770979996407218326),(1621,815243902068105350),(1622,1121515618656649288),(1623,1121523316177813639),(1624,55531042054173),(1625,307042983687519092713074475045),(1626,2150168177918503742550628840783876),(1627,10810269458237556883522),(1628,1148557009912316094),(1629,3837377684775725768740),(1630,9445818463006959935664),(1632,508966138433806372),(1633,53332421566496),(1634,77380144799411771564171424),(1636,5704802357),(1638,9224493560170953719986),(1639,29139205857302),(1640,53329870954518),(1641,53332018634774),(1642,73753182891143742128226472),(1643,14227628085),(1644,9076883578784056991945),(1645,1148544913740783817),(1646,9445881521099398504670),(1647,1071983720075550921),(1648,5839020054),(1649,9445881516150522241214),(1650,10847153946333888954374),(1651,46732801359901),(1653,8449581680390569533588),(1654,626470505961037424157638836400),(1655,9076770979996205965462),(1656,1148557009375518910),(1657,1153058410180960472),(1658,9002984002601856114836),(1659,68723033915428),(1660,9408879927867479834831),(1661,9445818464105129156777),(1663,9076798002144061571207),(1666,8892091843135501639689),(1668,1139543212245663908),(1671,567041827846181653771925487748),(1672,127008962560169),(1675,4161241119),(1676,77380144857966262831538351),(1677,544996034964398118),(1678,8449581680389965119635),(1680,468422194901835797),(1681,1071983719337238694),(1682,508967238012313617),(1684,1148554809681158351),(1685,1463717712080592900),(1688,53330475188253),(1689,4990042282019735149658621567631494),(1690,53330475188255),(1691,9076798003793396162710),(1692,76473450452711899523522708),(1693,8449559153044570308740),(1696,968378385436033174),(1700,68727664943181),(1701,9664471073),(1702,8523317279),(1703,1013429776953188487),(1704,810733704968315012),(1705,29139138748438),(1706,16040190086),(1707,51682885648415),(1709,779215655408902277),(1710,68723033915437),(1711,131957436235919),(1713,544992186538844167),(1714,34088417484829),(1715,68723637747741),(1716,8389115933),(1718,1031442526463664276),(1720,6510215185),(1721,7584096273),(1725,572025879535558743),(1727,1108012516289085603),(1729,1139537711398051893),(1730,1026930677142986857),(1731,81917173448740),(1732,9408961008055680147657),(1733,1148554810352263394),(1734,9445854496202428260553),(1735,8523620439),(1737,454892702778163205),(1738,9408979023553500029150),(1739,5839044627),(1740,56630687899667),(1741,1842008535035191302),(1744,161631296610313),(1745,6308945939),(1746,463918595878494230),(1747,4169432590551519699012),(1748,7969930299079092674725),(1749,1179681),(1751,139652338819167),(1752,139646365827102),(1754,1013427027972620340),(1756,1148557009912447198),(1757,9408852905719624155286),(1758,508963937866604583),(1759,8389607469),(1760,1787969188669833225),(1761,1144006670838833181),(1762,1040455223679312073),(1764,69826371051551),(1765,6107619359),(1766,8486529193585601749044),(1767,2576128491667288936085707345477676),(1770,5838725128),(1771,572025878662783007),(1775,130857387729065),(1776,1085498366040055973),(1777,21763099804354644795244548),(1778,3910970977696532979718),(1779,4169459613798484222000),(1780,1008926177124515936),(1781,9445872508952139899081),(1782,262474421489161483201370275844),(1783,122060287959187),(1785,7969916788280345002120),(1786,604180029024783608161655898245),(1787,10469253137),(1788,954848888547090453),(1789,4503229787095005882048728666259588),(1790,139102516789276),(1791,5838725140),(1792,55528894382125),(1794,1121514519011033236),(1796,68725181423645),(1797,9408965508355497230498),(1799,76775866424604137023455430),(1800,963883583378350217),(1803,17043906764808),(1804,46732801130504),(1805,75264118773201901591314632),(1806,309519165997544756919495245870),(1808,563012082606973001),(1809,1026930677478531177),(1812,68727664844845),(1814,954875284611965077),(1815,68725986803765),(1817,8523218975),(1818,9187491977934352736390),(1819,4161142815),(1822,382843355815911461),(1824,98961885397015),(1825,119989097659022580941733892),(1826,55528894341140),(1829,69827377856572),(1830,14160666644),(1831,1139533865322020892),(1833,279807395833728110513388732462),(1834,454910297112125460),(1835,454910297112125493),(1836,2150158270771006118239077111218180),(1837,68723436593188),(1838,9408852905719624179910),(1839,1712225),(1840,1315106070867517444),(1842,454910296508039221),(1843,1035953269896061033),(1844,46733271146532),(1845,21103644603738431038246131261432184836),(1846,1819482839713095684),(1848,572013783632502857),(1849,277331515939669825596911108140),(1851,53331481927712),(1852,2271810634803806764752605657825289),(1853,1121514519010779269),(1854,8892344072204908544196),(1856,1248986028123200653213149531296884149048180744),(1859,572019281391763503),(1861,1148522370530853014),(1862,1139534414205222940),(1863,1139520663330553884),(1864,1139543212245418148),(1865,1783483730783207455),(1867,1148550411634647206),(1869,139102583545977),(1870,54407786769205916978675764),(1871,1099008066954502340),(1874,1135026966690889852),(1878,76775866424604137023193254),(1879,8523413668484170268694),(1881,46732801196053),(1882,17593662578695),(1883,981897982156111924),(1884,9003096601389706879145),(1886,1085493417432424612),(1887,1085493417432424617),(1889,119860593524904),(1890,77078356129417370681475100),(1891,10847153946333888954391),(1892,8389492789),(1895,67623992074276),(1896,1819512527668027438),(1897,1135006070466060309),(1898,92369446740029),(1899,1008905279020638229),(1900,47832312832029),(1901,46731324792854),(1902,47830836420628),(1903,14462715784781162397702),(1905,9335174030110903541973),(1906,54981420294173),(1907,123156644495412),(1909,1157565307067269232),(1913,3837305613436785328133),(1914,53332622368789),(1918,92367500582999),(1919,1842018981268070406),(1920,29140078297108),(1921,572024230469156911),(1924,14905541237437054664757),(1925,572019282331631663),(1927,10773348928149528936452),(1928,9076811512392852299977),(1930,1116958684795887703),(1931,1277985),(1933,1139536614974136489),(1934,1013428127752904905),(1935,136347495702615),(1936,116561655931012),(1938,2150175607069896720337864199553028),(1939,15301640225),(1940,4169459615997977010213),(1941,123708883837075),(1942,5839167556),(1943,12080021537),(1944,3984965150914137202761),(1945,1148554810553540824),(1946,5111771407403391016002445263831172),(1947,4899127313),(1948,1148557008704381135),(1949,1085493418036633764),(1951,68008718906355283084607510),(1952,563009331076177940),(1953,68726724927508),(1954,1035953269560516713),(1955,69521204585161854402232454),(1957,139102583947432),(1958,77077839584549018143350918),(1960,138001461330070),(1962,1580799754298769412),(1963,3136216737647807332357),(1964,135805055565988),(1965,138546787311636),(1966,72846082621492610465308804),(1969,4169459613798484017169),(1970,62128917037073),(1971,968372886065676340),(1972,1946320904),(1973,572019281996005407),(1974,270245116848013317),(1975,3837359656632313847816),(1976,495453140528324615),(1977,1013428127551529122),(1979,53332152672276),(1980,9335034403677772824780),(1981,1085494517682479270),(1982,3874271165776117669908),(1983,9408979020804653899938),(1985,1031448572972146821),(1986,8855464099249048592480),(1987,77077544414110445611589794),(1989,9003051565391755419781),(1990,981897982156275784),(1991,8449568166842304348296),(1992,756690505010135093),(1993,1035937873579024485),(1994,1080990369707925609),(1996,9408979020801432109213),(1997,5192901046120487420537419228151976),(1998,73753182891143742128267432),(1999,12819111996),(2000,633902378470275652120437309614),(2001,130857387475135),(2002,38387564205351728073662512),(2003,14905478176593488027680),(2004,140203236565167),(2005,1153058409308528856),(2006,1139547610426384585),(2007,11275083863),(2008,7674777890300112208007),(2009,4899110929),(2010,9187577550725990121598),(2011,572019281995948063),(2012,4169459613796068098093),(2013,1013429776953188485),(2014,9445881522748867059900),(2015,1946337300),(2016,92369446412309),(2019,89620667342869),(2021,1842034377115516977),(2022,1035953272043544681),(2023,124809201172684),(2025,468430990323638319),(2027,9408879907523628703906),(2028,8855473082259047522356),(2029,11275329599),(2030,262473816140686350512724017158),(2031,2576128493479902830191812697817094),(2032,139102516789416),(2033,1080922741421121609),(2034,139099160346652),(2036,1157564208629399648),(2038,1040457422299799716),(2039,1040457422299537541),(2043,32989308690452),(2044,8449622212786611429512),(2046,123151745474580),(2048,1031444175731146949),(2050,1040424431178752087),(2051,6510067772),(2053,17047691390),(2054,15033172001),(2055,1080973869852729374),(2057,9335034402577858142292),(2058,1144053407868239900),(2060,116554742816852),(2061,16711843924),(2062,1139527817538994228),(2063,139103724535895),(2064,21441953300487),(2065,1008905278416388127),(2066,51683154124822),(2067,69825095983126),(2068,92368641335345),(2069,1076480171736342663),(2070,4161183773),(2074,1148557009174143191),(2075,109407715909654),(2076,74357940935338842264133787),(2077,9408947497255321641123),(2078,92364815638557),(2079,171521090423769054592253014266890599022622),(2081,3557007382),(2082,65894242622850078675615876),(2083,122601385541654),(2084,11953981098307493601284),(2085,3837386693625053306912),(2086,67707889638215354966122592),(2088,17046528094),(2089,1085497266528452719),(2090,968382232652865668),(2091,972891882211803271),(2094,2147663877),(2096,1085487370991116421),(2099,1022421580360491158),(2102,118207835963539),(2103,657599221734318113),(2104,572010482547023901),(2105,7821991513131512922165),(2106,1139533859148005463),(2108,127007083225174),(2110,1139528365549494324),(2111,9187577559523090243800),(2114,77380661366794279854874822),(2116,9335178536458236108963),(2117,1148557007630540963),(2118,657599221734563903),(2120,10939785279),(2121,563005483389517861),(2123,1148540514956050595),(2124,1148557009375502524),(2127,2150170653798176453410861072367660),(2128,5704417299),(2129,125908377215139),(2131,10939785303),(2132,8855337974270226407476),(2133,544997683157966921),(2134,657599221734318174),(2135,1004382990246117473),(2136,123709354000547),(2138,1148557009912258773),(2139,9445818459157327061168),(2140,80273342496820),(2142,64078455492399790840610838),(2144,604187585475324561788092661965),(2145,1076479072627450006),(2149,53327656263688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2510005 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0c4438a931109 0x3dc68887f11fde 0xb9c0d58fd71d16 0x626053883d007e) (w 0x7ce05386190155 0x2a4c062828b1109 0x2ba40c483430f96 0x3dc4cf86ab1a22)) (q (w 0xb9c0d58fd71d16 0x316053883d007e 0x8841158c270381 0x176c06c8641033a) (w 0x1814062888b150e 0x14444b81ab0156 0x224c01f8a0d112a 0x2a1c06c40ab83e6))) (q (q (w 0x41c08287f11256 0x7cc44980ab110e 0xfc1738fd71d16 0x29c5068895107a) (w 0x29d4444403f8356 0x27c3fb8f3f0157 0x7043b680351696 0x223c1108229044a)) (q (w 0x24dc44b403590fe 0x379c32088890bb6 0x35540ed8283006a 0x2c41e86050c4e) (w 0x46c0348065022e 0x269201ac8190296 0x1f5401a8e0b18e2 0x3f5c74580f71e6e)))) (q (q (q (w 0x29c41e899f05ce 0xd601f88830356 0xa1404fc135039d 0x270404c82fd041e) (w 0x1bc115815f091e 0x356c3ea84171e6e 0x1b84447803503ba 0xfc44181ab014e)) (q (w 0xa140f5809e806b 0x26c04c82fd041e 0x8ac0af848f1382 0x26620b8f3700de) (w 0x220c27c88e71109 0x16bc055409b807e 0x2b5404d8896813f 0x19140f38ad68137))) (q (q (w 0x2ae11485df05fe 0xd644580351125 0xe1c3ca83db06a5 0x3160868eff0706) (w 0x1b42ea866318d9 0x31206cc11d1caa 0x26c51540c581fa 0x221443f8a4301b2)) (q (w 0x222c01a8f67013e 0x224c01f8883014e 0x2ac0c2409b8296 0x31408d85d50136) (w 0x21fc0a580d901ba 0x290c44584770b26 0xd47b3809f110a 0xfc05388831126))))) (q (q (q (q (w 0x291c1c040359032 0x13dc4b8409b8af2 0x8dc04d8a43110a 0x220c16a81b913ce) (w 0x283444a85611116 0x27e28387088137 0xd0c1b288970136 0x18642d6853f0cfa)) (q (w 0x29c3558035162e 0x3a2a01ac03f0356 0x26e7b387cb0496 0x2d0c17e8dc11d25) (w 0x178c40c814b0236 0x88413b864101ee 0x356c03a81c11fae 0x223c41e809b0322))) (q (q (w 0x22140d986ab10fe 0x181469287d5017a 0xd42b58e9d1bbe 0x164c0d580a70dc2) (w 0x130a04dc03f1106 0x356c3e58dfb1e56 0x26c0dc826b0dfa 0x6cc41e83ed0fee)) (q (w 0x1f5405e88850c4a 0x181450688951a4a 0xd42b58e9d1bbe 0x164c0d580a70dc2) (w 0x9da04dc03f1106 0x3f5c7c389f1092e 0x3c6c360869105ce 0x159c688809b112e)))) (q (q (q (w 0x29c355883d006a 0x3a5c58840358356 0x26e50688952152 0x1f54117818b0381) (w 0x97c69282491fae 0x3a7444e860500aa 0x2c646ef814f0d2e 0x164c41e856b0ace)) (q (w 0xd426086e10d56 0x220c05381ab0136 0x15fa055ca0d007e 0x1540e08e4102fa) (w 0x8d444386ab113a 0x223c37080990faa 0xd444180ab1116 0xfc05381ab0136))) (q (q (w 0x1946ea8818817b 0x15ec0be81c1018b 0x221c11a80bd0ac2 0xd483e88970bb6) (w 0x2643ea81ab0136 0xfc44180ab1116 0x283444a80a70dc2 0x37543d44099911e)) (q (w 0xafc2a1840306fe 0xc1c2848c1f176e 0x223c6268921063a 0x283444a86e110fe) (w 0x225c44588930bb6 0x198c2b08eae817b 0x3f5c13b80f7017a 0x20f404c899f05ce)))))) (q (q (q (q (q (w 0xd4443907d0d56 0x220c05381ab0136 0x2ac5068895007e 0x1a407240999126) (w 0x35a440c8dd51bfe 0x2254004887f05aa 0x365c5f6809f141a 0x18642d6867d0686)) (q (w 0x2ac4458099162e 0xd4443907d112e 0x6ac01f88830136 0x29c3558a0d112a) (w 0x76c50e89f0806b 0x2663608722807f 0x26e28485370851 0x27fa01ac03510c1))) (q (q (w 0x2cd45d88af7129a 0x2144b6409f82a6 0x2c346f240a7912e 0x222c6e68563158a) (w 0x1814336867d1d72 0xb6c382870310c2 0x15940ee888f05aa 0xd4446814b107a)) (q (w 0x25a055ca0d112a 0xdc10040bd98de 0x17cc75f818b197a 0xa7405e888b10c2) (w 0x2ac17e82f90442 0x223c0a58bb11686 0x117c01a888d10fe 0x15940ee8a0d112a)))) (q (q (q (w 0x1ab4053883d0e2a 0x28ac51183ee814f 0x220c4b684f307b2 0x10442b40ab80a2) (w 0x306421c84270aba 0x22cc23386530caa 0x1ef44fb83bf0bb2 0x14843b7876d1412)) (q (w 0x252c5b78605017a 0x225c35b89911762 0x35345a181e10156 0xb7c0a589d10442) (w 0x21fc44780a71132 0x283444a8035111a 0x2822053c6ad0c6a 0x2d6437681e10d7a))) (q (q (w 0x52c4e88d4d0dd6 0x22641df82df10fe 0x29c284853704e2 0x1072053c035111a) (w 0x27c54185191892 0x2e2c57b8b3513fe 0x223c1ba8051112e 0x22240a9863510fe)) (q (w 0x3f477f40bd814e 0x1e6c6e0811d0236 0x223c072cb430756 0x109473b8b3510fe) (w 0x222405e888302a6 0x20b436840a7814e 0xbf42f482050412 0x2e2c3a582db1566))))) (q (q (q (q (w 0x2f63bc87bb1762 0x29c44380b12045 0x27a053ca0d112a 0x14641f18b8b044a) (w 0x54c59a89ff16ae 0x29c449887f111e 0xbf433f8a66813f 0x2a41108d5f1692)) (q (w 0x1dc0418b550142 0x1de25681670876 0x275c7498a3d0115 0x2d0c03b87d51706) (w 0x1fdc43f888f0296 0x130404d889307da 0x283422f88951fb2 0x37bc61b87cb003e))) (q (q (w 0x27c44486ad095a 0x29c7ec84c10136 0x283422f8895006a 0x3441bb87fa80ef) (w 0x22544a7888f036e 0xd1c1c2408b941a 0x3f42e9808b0806 0x21fc08e811b01ba)) (q (w 0x36f40b7409b8296 0x182420183470b3a 0x27540458462813f 0x37043988761013e) (w 0x2d0c04d806d00d2 0x1dc441894f0296 0x224c446887f111e 0x225401a80a71fb2)))) (q (q (q (w 0x10940724077941a 0x2222045cb351cee 0x220c0a5808b0156 0x223c03b889700a2) (w 0x2794094407790fe 0x1444ae88830cbe 0x224c4468991112e 0x117c44a8fd90982)) (q (w 0x22644c682df141a 0x206401a80a700ee 0x1dc126888480ef 0x368c51c832c8137) (w 0x145407f8dff06a2 0x10d204fc16312aa 0x2e2c202850f081a 0x221c3cb89ff1506))) (q (q (w 0x21fc4478bb1013e 0x220c028889702c6 0x247c2a54051911a 0x2062053c2b5013f) (w 0x222403b803500a2 0x225c042901c80a3 0x100440c850f017a 0x29d42a588930812)) (q (w 0x226443f888f110e 0x1442a385bb0136 0x2224506889502c6 0xd44468077110a) (w 0x2234444805110a2 0x202c4434051806a 0x1672055c3431186 0xbf4068c2050412))))))) (q (q (q (q (q (q (w 0xb540e440e58416 0x1fdc5878d670daa 0x16ec79780ab09da 0x225c01a888d06ea) (w 0x1a9c028850909d6 0x1dc442809b1132 0x73a055ca0d112a 0xbfc17c8207026e)) (q (w 0xb9415e8b8f1716 0x1fdc58788870daa 0x223c6da84ed1e22 0x13ac44b80ab1106) (w 0x26c44c86a700a2 0x224a055c077110a 0x81c38186bb0e2a 0x21fc17f82f905aa))) (q (q (w 0x1b5c15e81298d6a 0x13b43fb8b0f0daa 0x13ac44b80ab07c2 0x226435380510a12) (w 0x2ae03b88850136 0x4ea09acf111b69 0x37041ec808d015e 0x220c1b78f3700d2)) (q (w 0x2bec3b68743026a 0x46c5d880e51716 0xd0c0a58897022e 0x126c07b881909d6) (w 0x16bc2538537039a 0x223443f888f05d6 0x1a9c03b8885006a 0x2ac028809b1132)))) (q (q (q (w 0x2b62046ca0d112a 0x2be01a888d1c82 0x3da209ace410909 0xe6406587f700ca) (w 0xcbc675811509da 0x3141cc413b8966 0x220c09a83430966 0x2340558887015e)) (q (w 0x31603b888500a2 0x13b458781290da9 0x225444b86711e5e 0x312094c88b141a) (w 0x4ec0948313022a 0x220c09a8343069e 0x1a9c03b8885015e 0x2ac028809b1132))) (q (q (w 0x2234046907d110e 0x2be5068895006a 0xefc242905d1bd9 0x3adc0a580ff1b96) (w 0x2bc29985391032 0x223c04688871b46 0x26c44c8035111a 0xa02028c0ab00a2)) (q (w 0x1cc140408d80f2 0x1154506808d0f96 0x23603b888500a2 0xe647c783130251) (w 0x12041a1834f0a12 0x93444c8e410906 0x111433c87cb1a9e 0x2234443845308aa))))) (q (q (q (q (w 0x144228907d006a 0x22142598a0d112a 0x3d1a04dc08d00ee 0x23404d800b0662) (w 0x14422880350966 0x3692046c077110a 0x111404688831c82 0x11444438035111a)) (q (w 0xd603b888500a2 0x221c28a84451aad 0x1dc442805108a2 0xd640c80351112) (w 0x1212028c14d0115 0x394397407781fe 0x2360ae80a68117 0xe1a04dc1ff15d9))) (q (q (w 0x17540c240a780da 0x2be1da82888157 0x23ca062c9d508c9 0x153c66e41158b7a) (w 0x13bc5f041298d82 0x14e45f0413589be 0xa4454413b8a66 0x1a8c36387028053)) (q (w 0x5b604a816c829f 0x6263a5822517ad 0x2d120d9c7d71179 0x122c1ce41b78a7a) (w 0x23fc4fd88ec8393 0x7ce29d80ae83d7 0x23a20ffc14d105d 0x2db2100c095058a)))) (q (q (q (w 0x14ec69b420f854e 0xd741cb422f8d4a 0x9c61ee854a849b 0x1dfa144cbfb1729) (w 0x37c2a38af70a32 0x41436242b5829a 0x14dc2b242bd820e 0xbae15d8e4a857f)) (q (w 0xc1e01a8a2b1bf1 0x23ba18ec0b110d1 0x1ffa196c9010162 0x2bca1aec8010162) (w 0x2b721b7cbe10162 0xe5a1bbc1b11912 0x41c0829055061a 0xfb6185839687bf))) (q (q (w 0x2cf45e980170036 0x1ab42568f7307be 0xfbe59e83bc87bf 0x41455f8b3d17a5) (w 0xf7a20bc6ad095a 0x176417544298872 0x12060f4825a886b 0xeaa247c2b91c96)) (q (w 0x9e401a44998a1e 0x23c400488de84f3 0x153e5e984a48983 0x23c20e9c1d311e9) (w 0x40c08c455da0ea 0x16760b688f28aff 0x2d7c2c483350c01 0x17560cc85670d1a)))))) (q (q (q (q (q (w 0x270a2f1c03d1eb9 0x36c72c45e9855e 0xe54346883a8c13 0xa7c4ab43959dc6) (w 0x375c23688208c4f 0xd46c585890112 0x11b634685670076 0x12ea35dc77d0035)) (q (w 0xce419980111482 0x17c40ed86bb0616 0x1a3434f846d0be6 0x328430d8bdf0a86) (w 0xec01a8a5f0ace 0x17c550827688db 0x1a7c23681b1195e 0xec01a8163055e))) (q (q (w 0x22435b897288db 0x11b46538b5f0bb2 0xd452f85671b16 0x375c411446d8076) (w 0x2ebc044846b1af6 0x76c2f9872d0b12 0x1814236824b0492 0x159c6508bdf1b16)) (q (w 0xec01a8a5f0d1a 0x2124255825c88db 0xd434f8a5f08da 0x86212ecaa90076) (w 0x1164666849f09ae 0x11ac82a8baf0496 0x297c0448d7b10d6 0x33540ba803d03aa)))) (q (q (q (w 0x3eac323872d0b12 0x362c554825d04fa 0xec01a868d0d3e 0x9762b38ca10c0a) (w 0x329a236c33910d1 0x159c4ee833907aa 0x97413e88690673 0xf5601d803514be)) (q (w 0xd426bca5f10d1 0x164237ec03b0d77 0x218c2c8c257019e 0x8f43a1c2af0ad6) (w 0x6c4657805f1d16 0x2a8c0ee86c50082 0x1a7c1ea86fd0baa 0xec01a827d0d1a))) (q (q (w 0x159c65086ef0dea 0x150c12e8fab0e42 0x2a8c19c86c480bf 0xf562b3868d0d3e) (w 0x17e13e805f10f5 0x1b1c69486730035 0x1a3434f8aa3048a 0x17540ea81d10ace)) (q (w 0x1d0c43d46738076 0x3b41d8825f047a 0x10465783691356 0x7440ee86730d8a) (w 0x1a7c13e84bb0baa 0x150c01d80350d1a 0x17c12e85671942 0x1b1c22d8ccc81db))))) (q (q (q (q (w 0x17fc13e819884bf 0x6c1958ca716be 0x92c01d8d2904be 0xda63008cd484bf) (w 0x12dc2ba832b09f9 0x150c12e827d00be 0xeb41b4445b8076 0x8641eb81d51c1e)) (q (w 0xec34f845b0d12 0x9f412585671942 0x276222dc68d04ba 0xed41d88e0f0716) (w 0x19ac362825f08b6 0x159c346869f01da 0x1292076c05f04ba 0x18c422786f9034e))) (q (q (w 0x22dc3448f35075a 0xaf4362824b08b2 0x3b425884ab08d6 0x159c650868d0d3e) (w 0x1c0a076c05f04ba 0x287417384870d62 0x1a3434f8fa9007e 0x297c47441a78ace)) (q (w 0x289443d425f9276 0x28c12f838ba052 0x69c3188c3b043e 0x17c05f8ca10956) (w 0x1a341d683c907a6 0x17fc12e85670a86 0x2d7c0c8802f194e 0xec01a80ed066e)))) (q (q (q (w 0x2d7c0c8838a843f 0x3b419b803b006a 0xcdc5af819110ee 0x28a1c5c0ed04ba) (w 0x6bc11d838b00b6 0xbc10f836d0b56 0xcdc1e48b5f0322 0x1a3434f83ad07a6)) (q (w 0x2c12e85430ace 0x297c236405b81da 0x16c4ec827d10f6 0x3b412e868d0ace) (w 0xfa02dc03b006a 0x1aec0f5421f9f52 0x16c25b8f8b0962 0xec346805f01da))) (q (q (w 0x21f461e881680b7 0x9f42b38ca10c0a 0x17f40fb8a9080bf 0x17c4bc81a7138a) (w 0xa3c2b3827d1e96 0x9b4861405f80b6 0x7de13e886a81db 0x18c40e886dd19a9)) (q (w 0x12ac4a984511872 0x159c01d827d0d1a 0x16c80f81f68477 0x42d411d425d8076) (w 0x159c650805f04ba 0x9f41ca405f80b6 0x16e01d805b00be 0x2ebc12584591999)))))))) (q (q (q (q (q (q (q (w 0x15ca02fc56708d6 0x7ec0cc83ad0016 0x1a7c6538b5f13b2 0x21b211dc5670d1a) (w 0xabc734425d895e 0x5f401a8aa910d2 0x329c0fd81991cf6 0x21b2147cb5f0076)) (q (w 0x6642fd801109be 0x2d7c01d8ca703f6 0x1272147c28f06ca 0x69c7d586f304da) (w 0x159c34f85a70b56 0x383c12e80ec834f 0xa3c2d585a7034e 0x1a7c6538b5f03f6))) (q (q (w 0xda2076c0bf0ace 0x1bc406389ab03a2 0x2ad41b284970022 0x1a7c7d5826704da) (w 0xaf401d85670d1a 0xaf419b825d173e 0x69e07685670d3e 0x31e0638b3d0e41)) (q (w 0x21b2133c3370021 0x33540ea82190e32 0xcec22c83d10d12 0x31c80082670d8a) (w 0x1a342358fab04ca 0x337c0d380ed0076 0x169c1b282d30b52 0x31e12e85670d3e)))) (q (q (q (w 0x74433a86ef1355 0x1a342c48cd500be 0x17e7d5803b0ace 0xda470781d11355) (w 0xf4443687191e66 0x9747d590c300be 0x1a7c07681a7018e 0x16c01d85670d1a)) (q (w 0xd47c8886880bf 0x3cd41bb80a502ce 0x1a24222845d001a 0x9941da83fb07aa) (w 0x18c46208245195e 0x7540fa89ab14f6 0x1c64526836903a2 0xec2b3868d0d3e))) (q (q (w 0x407c39040c79f56 0xf4406340ed91e2 0x59c183811c818f 0xddc03280a5027e) (w 0xfec1ea8f35073e 0x31041228caf075a 0x7544d58a7b0c62 0x33540fc803d03a2)) (q (w 0x1c640638f9d0b12 0x3eac2b3868d01da 0x19844b9403d8076 0xf4389886c818f) (w 0x87c11d403d9f56 0xec41e6845d0742 0x159c34689d90672 0x664017800d017e))))) (q (q (q (q (w 0x2d7c01d8ca703f6 0x407c38c88f081db 0xc343bd801a834f 0x1a7c195833306b6) (w 0x7d605f85670d1a 0xf5422e800d1e69 0xda40ea82190d12 0x7d41b683ad076a)) (q (w 0x169c16981b104ca 0x69c076803d0b52 0x159c346869f1f56 0x994344403d8076) (w 0x340ea845d0432 0xeb41da833b06d2 0x12d425c8e350476 0x6c42d3803b0d1a))) (q (q (w 0x21b42b3869f0b52 0xfd471a40ed807a 0x11741328ccc834f 0x3cd40ea800d048a) (w 0x6bc1d683b506d2 0x1a3434f85ab1c1e 0x12e425a803b0ace 0x33541e88368835f)) (q (w 0x8ec0d789ab03a2 0xec2b3868d0972 0x3b601e80ed10da 0x2c79a83b1097d) (w 0x34a434681a70026 0x12e425a856705a6 0x53e299814e834f 0x1b0a0d7c0111e69)))) (q (q (q (w 0x28742ff872d0626 0x1c4c25a80bf0e06 0x9a40a781af0a9a 0x12e438981a70b56) (w 0x34a47d4886d096a 0x159c346869f01da 0xec02d805f007a 0x17c3c3805f10d6)) (q (w 0xec1ca403d8076 0x3b625a886c80bf 0x31e15780c704a9 0x2d7c2ec817d006a) (w 0x17c554803b194e 0x16242f18f9a829f 0x1b2c2678ccc834f 0x27c4148812c835f))) (q (q (w 0x15540d7845d0a0a 0xcec124800d2072 0x17cc2f881db1c5a 0x1c7401b8d7f034e) (w 0x1a3434f84b9095e 0x17c2b38bdf0076 0x36076814f10da 0xf4006907f10d9)) (q (w 0x3613e805b0d1a 0x1dba01bcc010561 0xabc4e4403d8566 0x37c2ed8f4080b7) (w 0x167c40b405f855e 0x13b443440ed90fa 0x3413e886f00be 0x3ccc076405f953e)))))) (q (q (q (q (q (w 0xd413e84b50d1e 0x3824434412d84f6 0x9ec01a812d0fea 0x1fd202fc27d00be) (w 0x17c554827d09e6 0x53e7328866825b 0xab401a886f10d2 0x34096827b006a)) (q (w 0x17c5548fad04fa 0x21dc02f8aa909d6 0x3e8c573405f84fa 0x69e13e8876825b) (w 0x360c0d7cc8310f5 0x9f4006886f10d6 0x6c613d8035034e 0x756258835f13d5))) (q (q (w 0x7d629e86250dfd 0x12c44c380f71291 0x7e60b18a0310ce 0x30b427381f51d85) (w 0x1a0c0fc41f5859a 0x1c2c36081f48433 0x280c43341f58d3e 0x21a410c81f503aa)) (q (w 0x9f405f800d10de 0x1b6c0d8827b006a 0x7d613d803504fa 0x29d443384b119e5) (w 0x6c40d3827d0e16 0x75443342198d16 0x21a40fc8a030d06 0x7d4183821910de)))) (q (q (q (w 0x9ec01a827d001a 0x370c3fa41d58362 0x13e413d803504fa 0x33e47f041f583aa) (w 0x754255845103ea 0x21ba0d8c1b104fa 0x69c13e800d035e 0x69e0d8827b006a)) (q (w 0x21b20d7c5db13c1 0x17e13e805f034e 0x21b20d3cd4d1049 0x138400841b184fa) (w 0x362c80541d589e2 0x3bf443541f58cde 0xabc0a7886e83f3 0x3480d8f4b1552))) (q (q (w 0x9ec01a869f12ee 0x9f402f81b10e3a 0x3eb40fc8aa8829f 0x1c740a78d8d03ea) (w 0x53e13e805f0362 0x13144ba80ed1551 0x9ec01a814f095e 0x3b613e805f0362)) (q (w 0x38ba0a7c2af1fbd 0x36c06787310b8e 0x38a40b18c47029e 0x308c2669060829f) (w 0x297c83988ee8363 0x362c347827b006a 0x21ec02f80ed0cde 0x205a0fac27d0d16))))) (q (q (q (q (w 0x86643e81f99896 0x9f40768839193e 0x139c809423b80be 0x9f411d887a848b) (w 0x236480f88ca8477 0x7dc25584d684bb 0x8ec0fa8cf304fa 0x219a0fac27b006a)) (q (w 0x21bc43486b3029e 0x3434f887310c6 0x7d452f86b704fa 0x3b413d80350476) (w 0x53e13e8816801b 0x17c30c90370259 0x53c0fa80ff0a2a 0x3413e887d01da))) (q (q (w 0x186c1b289a2801b 0x53e13d8a60825b 0x9ec01a8dd7102d 0x1c5c554827d01da) (w 0x1c44805805f001a 0x3952006c05f001a 0x409202dc0df00b6 0x17840c4405f8a16)) (q (w 0x8a436b8b8f0bb6 0x268c815839e81db 0xb144114189873a 0x6c4958f7883eb) (w 0x13bc2758011002e 0x29b484981ae83ef 0x15417441af8bb6 0x219c18c886880ab)))) (q (q (q (w 0x99627c88008477 0x4112133cfbb1845 0x3b5443d42698022 0x14c02e818884db) (w 0x62600b821080bb 0x622108c5df1529 0x1af42d141898036 0x189429e89d284f7)) (q (w 0xa460a68820851f 0x21aa134c01704d1 0x13ec0c442cd995a 0x13d40c442d389ce) (w 0x297c46e42e989c6 0xcde2168188860f 0x32f219cc76b0f09 0x1c1c10b81d10c06))) (q (q (w 0x74621c8c251436 0x10bc1958da91e75 0xd6e7da886c842f 0x120a1b4c14b102d) (w 0x21c41a484471536 0x1a940574377801a 0x1f4c5428f6e815f 0x218c02888168717)) (q (w 0xfd44e9439590e6 0xf26352853d12b2 0x13dc2728b491d85 0x11d21e6c4510952) (w 0x21aa1e8c66d0cfe 0x36c08c43d39f5e 0x14e443a43d580da 0x2c8c25e877e885b))))))) (q (q (q (q (q (q (w 0x113e43987f51f82 0x1e6222dc57708cd 0x20e415e854f08b2 0x198c2b88a8088bb) (w 0x15ea236c0df0cca 0x388a243c5df1e52 0xa82257cc93160e 0x34669882fd01a2)) (q (w 0x1dfa258c98f0b8d 0x316c48f44b581be 0x1fc0cd80a28977 0x24c34d8b750076) (w 0xabc101803501de 0x1d2c110829d04da 0x2e3c5c583e3123e 0xdac30c808710f6))) (q (q (w 0x21ac43e886906ca 0x323462580510a1e 0x10042048509102e 0x152c2a3887707fe) (w 0x21cc431838b14ea 0x21e1ba81630686 0x29d42a584090179 0x58c212808710e2)) (q (w 0x21a2049c86310e6 0x218c439805109f2 0x1d2c11488768147 0xb5416b82ff170a) (w 0x39dc3bc80d10542 0x24c43d80a30fea 0x21c407285090a1e 0x21ac0b18425010e)))) (q (q (q (w 0x312c43e834312aa 0x205c4fe886310e6 0x21c40068878810f 0x12cc18e88788127) (w 0x414c4b740a38972 0x1e62068c3430712 0x114467a8df5157a 0x3bc0298df281df)) (q (w 0x1a947618ca90652 0x31ac22884a91692 0x3c401a40538952 0x1b3c13682af01df) (w 0x188468c870081e3 0x21a40a7887a8337 0x3c406589c28543 0x12ac347845119ea))) (q (q (w 0xf4c43d82a1146a 0x257c5e98a5881e3 0x14f48618cef093a 0x1a8441c822f1d86) (w 0x3c410c81631492 0x3ddc435431d8196 0x21a21c4c8170196 0xe2418e84ab029e)) (q (w 0x178436b414f90f6 0x8bc0618798863b 0x15a476183610d8e 0x35b45a4833100a6) (w 0x14ec64c40c388a2 0x30fc52b422f876a 0x381406184ab0d1e 0x1a84150868f0956))))) (q (q (q (q (w 0x86400680f1029e 0x3c612380348187 0x43020a7c0c307a5 0x365c73542478d2e) (w 0x190a150c155090a 0x16421c4c60f16de 0xa64153823f16ce 0x2a5c091438b8d6e)) (q (w 0x11e412080cf0172 0x1cac3a885270a3a 0xe2c3b4876d118e 0xa64150837d0712) (w 0xfac67080690d6e 0x3e9417e40b98b86 0x24c404a88e48247 0x11e60f48af88543))) (q (q (w 0x12760ab80d71e01 0xbfc4b981df1d9d 0xe1a25cc2ab0192 0xd225eca4b0816) (w 0x64c01a42c7858e 0x98613080348327 0xd2262c6cd0069 0x1a5401a40eb81d6)) (q (w 0x135e34d8034899f 0xd227ec6990069 0x63c01a418d831a 0x6560ca8034831f) (w 0xa020cbc1970069 0x93c0cc4281849e 0x676127819c8333 0xd2168c24f05a1)))) (q (q (q (w 0x93c53042cb8596 0xb0616080348a0b 0xd2285c9db0069 0x25ac01a454d96ea) (w 0x15c665580348a9f 0x34ea2b9c7370069 0x307401a4575849e 0x3ce07980348aef)) (q (w 0x28aa2c8c24f1dad 0x3e0c01a45d5849e 0x17861278d828bbf 0x354227fc4ff0069) (w 0x11c401a45e3849e 0x173612785cc88e3 0x18a22fdc24f1da5 0x39c01a45ff849e))) (q (q (w 0x3d612780f481cf 0x258a01dc03b0069 0x93c6874601849e 0x93e127825c8c07) (w 0x364a01acbd10069 0x284212ec3211352 0x238a190c0250046 0x96a30dc8eb001a)) (q (w 0x168a314c0e31eae 0x13dc0c445a3898e 0x264382463189ca 0x268a04cc6a30e12) (w 0x189433e868317b2 0x124e1b2853d0926 0x19ce2d48a9d1f9d 0x19d604a82c51041)))))) (q (q (q (q (q (w 0x24dc191826b0945 0x7d60fa88208cff 0x186e30d82c511e9 0x2fc219bc421066d) (w 0x37140574421895a 0x14dc2af8cc5066e 0x1a563528be6815f 0x2d2201ec2a30079)) (q (w 0x262151c4510952 0x6420b46998c4a 0x62234fc4e90d37 0x13a426e84511e3a) (w 0x1aee2288f1c8d63 0x42c4008830d07d9 0x1ac421c86bb002e 0x12b426e84e90d3e))) (q (q (w 0x1b1c29d86fe87db 0xd7c4d2469f8d4a 0x11fe29b847e8d63 0x31f401c81fb0331) (w 0x19dc33c8f590e5a 0xab413288fe8d77 0x63c2c546c3855e 0x1b3683083a08d97)) (q (w 0xabc40084f311fd 0x7c432946db855a 0xc9453941f19476 0x5144114325855e) (w 0x1b764ea8e568ca7 0x2502377c3cb0a05 0x1bce407893f136a 0x1bd6436815b0a95)))) (q (q (q (w 0x140c7e785ef0b49 0x200423d88fe8df3 0x1c166b887cc8dfb 0x1f82388c99b0fd5) (w 0x1c42389c8031336 0x1c4c382806508f6 0x10f421186f909c6 0x1941ff83cb0872)) (q (w 0x1c16197839d072e 0x33ac42986ab0515 0x2d74281845309a2 0x2545ea83731fda) (w 0x150c382869708ee 0x134662587ee8517 0xcbc6fe88091021 0x1c466b680cb16f6))) (q (q (w 0x13d438cc4e30df1 0x5644de472196f6 0x35b4065871102b3 0x5644004711865e) (w 0xcbc14587110a62 0xa2e275855c82b3 0x3fb4388c17d056d 0x243c4018bd506e6)) (q (w 0x1cb60ac828b0e0a 0x1ec39bcdab0239 0x7ec06581990e87 0x3d642c38ceb005e) (w 0xcbc34b86770cf2 0xc320fdc88100ca 0x3fb466c802f0036 0x66233cd0a30ace))))) (q (q (q (q (w 0x1d0a3b0cde1037e 0x27432c474380ca 0x156c052409d8abe 0x1d0c03e809d0c9a) (w 0x32c3b0858b0136 0x31ec851830d1a3a 0xfdc1978439189e 0x13a40fd867906e6)) (q (w 0x1c14396888109ba 0xb43008cea8137 0x26c04ec32f00f2 0x161a04dc72d1102) (w 0x259433b8911086a 0x1144197869716fe 0x6f40cc40a587da 0x140c3888f3a83f7))) (q (q (w 0x178c0528435899a 0x1c844878d6d013a 0x56404d83ed1006 0x35b405d80a48ab7) (w 0x1a7c1758910814b 0x162c2ec86490c96 0x133405283b90072 0x200c2ad83a10dde)) (q (w 0x35b41f68721121e 0xcbc85181590136 0x254c34f86f28137 0xe842c586490c96) (w 0xcbc01680390d9a 0x259437940a59ada 0x428c05285e30292 0x10d2052c4511ada)))) (q (q (q (w 0x66205dc3ed0e42 0x3cec61f87e7042e 0x24fc05d880e8293 0x3cec1d0802f0292) (w 0x29426685030dde 0x1a5c1f6835f0e42 0x29604d8705065e 0x24fc0be82b7101d)) (q (w 0x7ec32a40bb8136 0xe41fa8f471bc2 0x17bc3c085e117e6 0xcbc05d84e31a72) (w 0x29404d88fd0e0a 0x3a4423d893e8073 0x26c197880f0072 0x1c7435d86b28073))) (q (q (w 0x194204dc32f04fa 0x26c5ea85ef0e2e 0x3d1c1b9839107ea 0x1c140528039001a) (w 0x22042814039865e 0x180c34180731606 0x3d42ff8ceb1a72 0xcbc34b80390016)) (q (w 0xc3c21182228073 0x428c22a82690aea 0x108c126409b865e 0x6fc03e40a5802e) (w 0xe741cb8617087a 0x33ac074830d0622 0x139405290a30136 0x1f6197803909ee))))))))) (q (q (q (q (q (q (q (q (w 0x139403e809d0d99 0xeca01cc32f0072 0x1a0c13480a50bbe 0x3bc27b8ceb09ca) (w 0xcbc01c84712146 0xe5c21c86f880fb 0x428c18683af0766 0x1f4197803908e2)) (q (w 0x29421790568137 0x177c341854e813b 0xcbc04e809a814b 0x1bd204dc039014a) (w 0x10f426e807d07fe 0x428c05283b920ae 0x26c197803908e2 0x1b2c3278034813b))) (q (q (w 0x415c02b8061013a 0x11c485180a50772 0xe404d845319d6 0x56c3f04035865e) (w 0x19408e80579bee 0x137403e8035073a 0x10f42298ceb0196 0x29404d83b920ae)) (q (w 0xcbc01c84712146 0xe60be8ca2806b 0x1f7a030c4f90e31 0x28b42e2809502c2) (w 0x35c272880280fb 0x243c6f4832f1012 0x10bc2118e5f0aba 0x3b9c01a84b30952)))) (q (q (q (w 0x26e01a84b31cbe 0xd42598e5f10d9 0x12cc773409b8136 0x1cc7d8409d806a) (w 0xfcc70540a58766 0x3b2205dc61f0736 0x243c197858b0bb2 0x12cc04e84a90aba)) (q (w 0x243c04e8039006a 0xd425984a90aba 0xe601a84b310da 0x26e204ec67717c9) (w 0x1334269843105a2 0x3a617386c709ca 0x5f4361853104b5 0xcbc748809509f2))) (q (q (w 0xe6a07ac0350952 0x19440de82310e0e 0x3c920a4c71f0cb6 0x151c1ee841d00ce) (w 0x2b3c2a5811b20ba 0x13dc37e816300be 0x3dc30f8fcf077e 0x3a40dd90670caa)) (q (w 0x5f4528814905ce 0xdd42c38e9f0b16 0x12a431a86972146 0xcbc75f809b0966) (w 0x12dc01c80f50366 0x3234419405f806a 0x1ad436888ff0293 0x56e6518ea482b3))))) (q (q (q (q (w 0x2940ad84e510a9 0x2a8c344823d04aa 0x5642c086972146 0x17c40c8846902fa) (w 0xe407a805f0bb2 0xcbc01a84a90136 0x27dc6c788fe814b 0x117c05286a70112)) (q (w 0xe407a80350952 0xa5a052c05f0bb2 0x187c03d8e0b0a12 0x19f40748fcf0176) (w 0x2ec6d789fc8177 0x17c405286170952 0x428c75f80f500be 0xe404d8035065e))) (q (q (w 0xd425b828080bf 0x12a41e9405f80be 0xd401c805f04f2 0x17e17387008073) (w 0x23f42598f1f1219 0xd425484b70072 0xe678a88fc806b 0x1b1204dc4ed1219)) (q (w 0xd46b6857701d6 0xb546b28a9e814b 0x3edc43e40bb9972 0x21e400688710176) (w 0xd5205dc817012a 0x12c417c40e993f6 0x3d65d8881681d7 0x388c25782471d85)))) (q (q (q (w 0x3efc3fa41599926 0x81c128415b89da 0x359c52d8b8b0236 0x21cc0668157171e) (w 0x21ec1f6886710c6 0x13b43fa419989d6 0x8cc07b815b0332 0x56c29a887482b7)) (q (w 0x1b5435c80ec82b7 0x218c439826d14b6 0x20da076c7f510f6 0x21cc13680ed1716) (w 0xf643fa82a910c6 0x3b740a080d5019a 0x3a427687f5012a 0x33640b815b10d6))) (q (q (w 0x21d206ac71519c5 0x2d44e740cd819a 0xb8c1708077068a 0x372c50b8dc90a4e) (w 0x3ebc43640b595c6 0x3252076c0cd01d3 0x25c0c3414182b2 0x2edc06d80cf10e2)) (q (w 0x198435a8cf704ae 0x1da42848757139a 0x1abc43188730a8e 0x81c16a887d0d9e) (w 0x12e471782af05fe 0x58c07a886d02c6 0x3d64df80cd10da 0x506076814110d5)))))) (q (q (q (q (q (w 0x153413581931309 0x41c04887990582 0x21c25283fd020a 0x21dc29e842b0c3e) (w 0x139453a8ec30282 0x135c228883909ee 0x3b443586ad01de 0x205c625887d01ea)) (q (w 0x21e43380cd10da 0x1054066854b10d9 0x58c43380870fa6 0x21f41e680cd10da) (w 0x3b443588171896 0x28e2043c0cd10da 0x1ae42a5808d07ba 0x21c3fa826d0daa))) (q (q (w 0x334436886302c6 0x2147f040878d9e 0x3b44358a55011b 0x21b4433808710f6) (w 0x3344368219019a 0x3d62718bd281df 0x13d4349883900a6 0x21ac077808710f6)) (q (w 0x312c436405381da 0x205c029887d019a 0x21e4255897480a7 0x3dac43b408780a6) (w 0x34438851b010e 0x21e40b805310f2 0x23438583c905d1 0x13ac436808710fa)))) (q (q (q (w 0x14c43c84ab08a2 0x12ac347835a810f 0x14c43c80870186 0x2344b4887a811b) (w 0x30c43684ed04da 0x21e043805310f2 0x1fd407f90431469 0x14c43c881709da)) (q (w 0x21aa046c08710d6 0x187c43b80870176 0x21b40a78db91fc2 0x2ee0298879011a) (w 0x14c43c8aa5153d 0x23443680bb10fa 0x234436814f190a 0x21aa046c05310f2))) (q (q (w 0x13e43fa8087207a 0x2ee0298879153e 0x2ec0a7842d10d9 0x7f4046805310f2) (w 0x2ec43d808710d6 0x21e14f8ff680a7 0x3a1a046c5d30ed1 0xcac20b40bb85ba)) (q (w 0x99c02a83970f32 0x3714256812f066e 0xd7c35485671072 0xc4c0be8a108187) (w 0x33606f85870b12 0x150c7b282d50131 0x36f441640ed801a 0xe02077c6070712))))) (q (q (q (q (w 0xbe2097c3150812 0x28c4673414184e6 0x148429483aa82b3 0x2dbc102882c82b7) (w 0x21a4138844e8333 0x16dc2cd41bd80a6 0x1240338047083a 0x174c230811b0cc6)) (q (w 0x1dfc06e8eff0f12 0x2f20fdc3ab0f36 0xddc43340bd82a6 0x21a416187f483fb) (w 0x14c4348fc100a6 0x4740228668842f 0x21cc7e08157022e 0x3b0c1ec805310d2))) (q (q (w 0x85c43d84ef09be 0x2de210cc7f510ce 0x21a4279887b0a0a 0x18ac37f422380a6) (w 0x25a436a887d0d6a 0x8ce41c829d0582 0xafc0dc82bd0c5d 0x19a20cac197032a)) (q (w 0x21cc06585710082 0x2642123c05310d2 0x9362e3876d0c26 0x1ab422c81050949) (w 0x10460c8668820b 0x36fc12681050f32 0x65c0ca887d0d6e 0x21cc35682330a9a)))) (q (q (q (w 0x14d427e88631072 0x91c5c780b110d6 0x141443c822310e2 0x13c42708ec307b2) (w 0x14c43484f310f6 0x3b1c57740418aa6 0x136c3e9875d0ac2 0x3940ca80a10eca)) (q (w 0x205c1b4812b1716 0x1fc3cc80f10ae6 0xfdc119854d032e 0x12441b8848906ce) (w 0x154c2a880410686 0x13f441c88730aaa 0x324c058886b0a6a 0x88c4388247171e))) (q (q (w 0x3b0c1ec850510f2 0x13cc43d84f109c2 0x219c10c805310d2 0x1ad43158e0a8083) (w 0xb1c4b486d510fa 0x65c2a6829d0582 0x13f441c8def0f32 0x1fe02988690a0a)) (q (w 0x10403f83671869 0x2c44358535048e 0x138476183d910f2 0x13cc43d850509e2) (w 0x14c43488670432 0x14c4348505146a 0x10610c84f310f6 0x61c2248315196d))))))) (q (q (q (q (q (q (w 0x28cc23184670056 0x146405e407f81be 0xe5443640a18a1e 0x219c02988690082) (w 0x3f040ac87f48083 0x1dfa05ec05310d2 0x2f427f887716ae 0x21cc2a383dd1f82)) (q (w 0x7e443e80411072 0x14c2a1850110d2 0x5742a587f502ba 0xabc25d40bd8fea) (w 0x2d5c25a412b87ba 0x13ec761808510ee 0x21cc095887b09ce 0x152c2a383dd10c6))) (q (q (w 0x7e443e80bd1532 0x7ea05ec05310d2 0x2d5c095c8170a1e 0x20e443984ff10ee) (w 0x1041ba856b10c6 0x21a42a3854b07ba 0x56601d887100a6 0x15ac43188730255)) (q (w 0x14c434804106ea 0x4ae01d887107ba 0x4aa0caca4f04c1 0x2f40ac887b15ee) (w 0x21f454c85470a96 0xf4c029886903f2 0xb141668a04817b 0x21e40a7870b0d3a)))) (q (q (q (w 0x21a40fc887d017a 0x2f6020837500a6 0x21e43468efd06b5 0x21a44fd80b10146) (w 0x2f4436804100a6 0x75427883de8257 0x10e44b48f7304da 0x2f443680411072)) (q (w 0x566367812b10d6 0x21dc3038fdb1321 0x4ac43580c310e2 0x56402080bd10da) (w 0x3dc76d881682b3 0x137c3fa8ec30946 0x56443d84f309de 0x4ac435805310d2))) (q (q (w 0x56602080bd10da 0x29a20fcc4ff0cfd 0x162c0ea85d91f82 0x1e6419981971ee6) (w 0x7e443d8c371bde 0x20e40ac887d0a6e 0x12b4061805310d2 0x21b4020812b10d6)) (q (w 0x128c76140c3817a 0x21ec07b84ef09be 0x1fd47e082171f7e 0x21ac0acc05310d2) (w 0x10405e886d0256 0x13cc282887a8083 0x2f4436805310d2 0x3242020c0410186))))) (q (q (q (q (w 0x304c5b48c211d92 0x29ca05ec1530bb6 0x30e1578ec90a3e 0x3152095c4fb1d85) (w 0x2fd40a7419786ae 0x317c59a841c83ab 0x21cc733854b1786 0x158c029886910c6)) (q (w 0x7e6020886f10e2 0x282095c0850255 0x21c40fc8e67081e 0x1042a3850904ea) (w 0x21f40b1863506ea 0x218c0ea88791896 0x139c09540a190e6 0x21f4050887b0257))) (q (q (w 0x21b2050c8171896 0x56a0eac0a109e6 0x316417c86eb007a 0x1adc4e889910412) (w 0x218c43982df0296 0x14c434804110de 0x205c43e81d510f6 0x2f4c30f855882b7)) (q (w 0x1c5427884e11d86 0x28443684ad02b6 0x2f4c2ab40a19072 0x14c41c84f109c2) (w 0x30220adc4ad0082 0x137c438887b0b62 0x10ec19b90291b8a 0x104437815b07fe)))) (q (q (q (w 0x21b20adc0a110ee 0x7561ff815b1506 0x53c050853d05a5 0x430a0fcc15b10da) (w 0x32e46dc8c2b04d6 0x53c166870b03f2 0x2841ba8477001a 0x33020fcc15b10da)) (q (w 0x1e540be8c550c6e 0x32c77f84cf0a9a 0x21cc2a5877f096a 0x158c5868b5710c6) (w 0x21bc43c805310d2 0xdd423b81630082 0x64c22e41fb87b2 0x133c07381db0a9a))) (q (q (w 0xeac3a5892f0506 0x23c1128817166a 0xbe448b87d30122 0xb5407683fd0282) (w 0x7ec43886990c4a 0x1a94431883910e6 0x1046438b5703aa 0x28443b81f910f2)) (q (w 0xeb40ad886d02c6 0x23e1ac83d9076a 0xf6404784b50595 0x14c4348b5710e6) (w 0x21b40b180a110ee 0x81c7ee408f82b6 0x2460b1900705fe 0x23e050808f05a5)))))) (q (q (q (q (q (w 0x151c05e8c1f207d 0x58c5ab85db1506 0x21ec546808e817b 0x7e443c8c87017a) (w 0x1b840ad886d02c6 0x104437886310e6 0x21dc23b805310d2 0x2a642a38a7f0142)) (q (w 0x23c0ad886c811f 0x13cc53a886c811f 0x38c12e40a190ce 0x176c050887a817b) (w 0x1ed4020886f011e 0x219c2df805310d2 0x286020886f011e 0x28443b812b029d))) (q (q (w 0x284095887681c7 0x1dac1db816881cf 0xacc01381850ea6 0x29cc62c846711ce) (w 0x2fac073887b0186 0x21cc07188791c46 0x104437823b10c6 0x14c434808f10ce)) (q (w 0x9c1298c4481c7 0x239c5f584670756 0x67c71185e50bce 0x53c43c89f712d2) (w 0x8ec431887310f6 0x21a4433804110de 0x12439240e780a6 0x2f0c0978753070e)))) (q (q (q (w 0x9c2258b77030a 0x239c4f281ed01db 0x119c5f589ef033e 0x38f4473412b8d9e) (w 0x2f0c4cc412b8256 0x6044f7819f16ee 0x21bc5f588631086 0x4be02988690082)) (q (w 0x67c23380ed13c9 0x7a43678beb13de 0x4ac09787b511ce 0x21bc11d88631c46) (w 0x21a443380a10082 0x21f407386cf00a6 0x15f2076c08f01c6 0x16d42b180530476))) (q (q (w 0x23c433804110de 0x3b443c800d10e2 0x1b7c34081948257 0x8ec1658f310bb2) (w 0x21dc38b805310d2 0x16d4073868b0142 0x23c433804110de 0x3b443c800d10e2)) (q (w 0x38e0be80e310fa 0x14c073ca5310d1 0x14c11d812b01c6 0x38e047804110de) (w 0x3164076c4f310f5 0x104437805310d2 0x24a095c0e310da 0x1044378e230b6a))))) (q (q (q (q (w 0x8ec073409390ce 0x28d4020886f00a6 0x306473640e7811e 0x3ecc6b1812f81ba) (w 0x1124740414f9e6e 0x4bc06c8465021e 0x158c629852d1ac6 0x464011856c81b3)) (q (w 0x15b4230410f88ca 0x53c06c810f01ba 0x38c050886310e6 0x7a443385630256) (w 0x19c443480930a5a 0x21e4029808f0476 0x286020886f01ce 0x37c05e856d08c9))) (q (q (w 0x21a443188730142 0x4ac029823b10ce 0x24c020886f0ac6 0xd4c4fa40a1811e) (w 0x1e3c63680010046 0x11241d587770eb6 0x27d206cc6631976 0x2aa073c38707b6)) (q (w 0x7a406c80e70046 0x21cc3318cbb0af2 0x219c23b886910c6 0x10443780530476) (w 0x21c400688790256 0x118404780930142 0x21bc029823b10d2 0x29ca049c08f0082)))) (q (q (q (w 0x14c11d8869055e 0x24c047804110de 0x23e071886d01da 0x3438e8a6503a1) (w 0x13c402080531d86 0x21e47a580a309c2 0x21ac02988690162 0x7f443c4093811e)) (q (w 0x21ac02988690162 0x320c51a40a1811e 0x21e44fd804110de 0x21ac02988690162) (w 0x2840498877011e 0x23e047886b01d2 0x1fd40298ab110d1 0x23c0ac4093811e))) (q (q (w 0x219a049c09310d6 0x23c3fa80931962 0x14c434804110de 0x5740de8a388083) (w 0x104436808f0fea 0x14e26f81f68083 0x137c33483d90311 0x13bc5a9408f89de)) (q (w 0x30c2049c4df18ee 0x15ec01285dd0e6a 0x18947d040a18afa 0x31fc35382e70c56) (w 0x242c512893a8147 0x174416e8dce8157 0x181c6178c791a92 0x10206cc6b71442)))))))) (q (q (q (q (q (w 0x148c1f240e384f2 0x2572073c26f0c22 0x102074c607105a 0xb450940ed8316) (w 0x151c2128226805b 0x4ae21e8de0821f 0x102097c1ab0081 0x3a2a0a7c53703ae)) (q (w 0x1444194159892e 0x23bc162890082b7 0x16a47a685aa82bb 0x6161af8e5c82d3) (w 0x1d220c5c27d0081 0xc0384193809e 0x52c41141958206 0x6f632988008357))) (q (q (w 0x6f20e8cddf0081 0x188c28541bd89e6 0xbfc110865711f2 0x13cc09a8801084e) (w 0xa7438d85ef1096 0x6f60de84eb11ba 0x1020eacb1b0cad 0x6f456f813512ce)) (q (w 0x2dbc5ee41358e36 0x1de41d580eb007a 0x1adc0b2840f167e 0x5960c6804081d7) (w 0x220c6c18f0081 0xf2c328418f8b6e 0x1bdc67d81b8837b 0x243429d85071bd2)))) (q (q (q (w 0x124c30c86b1001a 0x345c157827883af 0x7b604e882505aa 0x243c58b861903ae) (w 0x18640f641d78a7e 0x7b658b853f121e 0x7b428480771049 0x26941a181d711e2)) (q (w 0x265c54e41d78c32 0x75c02041ed8e02 0x7de1428bca83af 0x3c0a07ac4f501e9) (w 0xf0c13d41f985ba 0x1274103886483f7 0x45c17f804505f2 0x7f606b82ad023a))) (q (q (w 0x115a10bc1632019 0x6a402042199a96 0x200404a835c8353 0x89e1f688208447) (w 0x1c243a586051f71 0x10342a385090a1e 0x622119c54b080a 0x31a211dc53b0a7a)) (q (w 0xaac497874b1656 0x2cd43a5424782a6 0xbe4202840d05ae 0x8a411281530a96) (w 0x11f403680b8849b 0x89418c81ee8173 0xa7c4848c4307ce 0x3c0460780370a5e))))) (q (q (q (q (w 0x2420981630a92 0x9462e1805101be 0xfba122c4f90489 0xd0212ec4ad0946) (w 0x9a61f68261879e 0x97409f8fc71491 0x1a9438a80af13f2 0x13142c4425d895a)) (q (w 0x1ecc4fb8a5f0bb2 0x28dc19587b104ba 0x1b141f687ad04d2 0x9761858baf0622) (w 0x40ec800817b01a9 0x1a941e7833b0d2e 0x245445f825d0616 0x27dc3d942698d8a))) (q (q (w 0x17643628d090f62 0x9b65d783110b12 0x9a413686971e41 0x13a419e426984ba) (w 0x97612e8269067e 0xb3c134c27d10b1 0x2d440a426d812a 0x1ec41df83010f06)) (q (w 0xca419a87a504da 0x2d6185825d0f86 0x62c45f817b1555 0x2d442f817702f2) (w 0x10205ac25d0616 0x429c3e1426d8382 0x22fa137c30b04ba 0x42c461f80d502f6)))) (q (q (q (w 0x12cc18586c508e6 0x9c413787b284e3 0x25da138c0b5067a 0x40ea139c7150d3a) (w 0x5ec06a83bd0d4e 0x9bc42f8273117e 0x1b1405a82710d2e 0x62c42c40b58616)) (q (w 0x2d43d680b102f7 0x2d6185825d0f86 0x1ee42868ba10e5d 0x152a12ec5eb16ee) (w 0x2acc5cc825d0786 0x19c429681e902c6 0x1e0c13f87c70ac6 0x1ecc3cf83130602))) (q (q (w 0x1f243e182612116 0x976185885d016a 0x1ba45948b6f139d 0x51c1df9091122e) (w 0x42243d2833d0d6a 0x9742c986a920f2 0xc4c180878304fe 0x1f0c130908b0f66)) (w 0xc2c42e80b50f92 0x28f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,66527433515093),(6,2040039),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(20,2150158272584468679683760567369749),(22,73752444958323253210849413),(26,132506520821961),(27,2576145826152753955805151369797664),(28,1117010363385913439),(29,15504023604),(30,1842040974185308206),(31,631423173033954123608208277666),(32,168),(40,3911146639524423548959),(41,139103322095729),(42,74357461319994025059098759),(43,123155772473377),(45,563005484463366197),(46,69823509836049005923197063),(47,77380661420849021798678690),(48,76473450452716297570074828),(59,51682885550111),(62,64685390603689556395892833),(63,262473514610288797446144696364),(64,44531429889935437517165440723790659588),(66,1148557009375387855),(67,3959857172),(68,139649050722388),(69,963149390935632318124653903904),(70,262463237744553761984500391940),(71,626470203729091558313382019078),(72,262473817284411508529240899590),(73,633902076238726159125127102590),(74,139102516093015),(75,164714279950016639465063052577125869699076),(76,631424382291869186307911303358),(77,1117009816113315936),(78,1148548762098712766),(79,37782510936674313209085984),(80,153824911860975420998410559714690152341510),(81,77380661434356520065532066),(82,8449577176790337634356),(83,468418346611146757),(84,62871743399174749788635270),(85,9298240000213001871408),(87,77380661308242536896733344),(88,123703179010133),(90,1013418227852689540),(92,172884214037722247280678532815382204817417),(93,69826572435503),(94,55531041890309),(95,1966243),(97,68726255427637),(98,262468980880201815603684622340),(99,68726724927524),(100,7315234848),(102,9003074083391569305653),(104,4888645082934460398743382972489829),(105,5704687635),(106,1148550411231813822),(108,38388006967747942606889026),(113,52),(114,468430990793367584),(115,4686036001306335371334),(116,4685981958661636341798),(117,38388006936217795735076881),(118,15369347237),(119,4685981958661636489263),(120,12013690932),(121,7859209280796557885492),(122,9335020892328396644514),(125,900809544128471145),(130,122060220711059),(132,8486403079601895841820),(135,17614238526070640830823786998963372063),(138,8412679134459850465366),(145,38387564205351728073539616),(148,77380661434357071432392865),(149,8892402610751847833745),(150,1085494518219399334),(151,1892519),(153,876630),(154,9335137994716412035158),(157,9408852910117939150934),(160,4161118240),(161,9445881502405955821775),(163,4624877182138796034377331239616598),(164,138546787393623),(167,9408924972110761877666),(168,6510051376),(170,4686036001855420047430),(172,77076954050753240528994470),(173,76166901905686810495361090),(174,1144053407936053374),(178,11074052148),(180,631423777496863933123563667590),(182,1139536058171293783),(183,161631296610310),(184,127008962560166),(185,9298239987019668201577),(189,1335416),(194,9408879932815282159817),(195,1315106069726666756),(196,131956026753228),(197,249),(198,15369281588),(199,544997684231725141),(201,25994524856627063637032964),(202,5639163528150468646624258305368070),(203,498227553768943085896983434676336578854958),(204,4685968447862754123823),(205,633902378359595188228338614447),(206,1026915284114505781),(207,69825498570825),(209,37783396479476191304785992),(211,123153825923132),(212,1368199),(213,14362001441),(214,1040457422434017446),(215,563012082808430652),(216,8892335065005653803141),(217,16644776003),(218,3911029531088892821543),(219,9408956492909435781240),(220,140200551743609),(222,1153054011731837133),(228,571993588077164205908774109320),(229,544994385696727110),(230,9408852906269715611783),(231,38085074311363110877102110),(232,15973802213),(233,1139537163924217958),(234,633898146602546530435076145214),(235,1148550411634606176),(237,102266259734690),(245,138552828133500),(246,633902378359595188228472807456),(247,20605326119329653072569700807524859948),(248,5192928284428498146678623201370274),(249,77380661402831324217827543),(250,139102583947294),(251,69826370838587),(252,69827176570927),(253,172883881487317051625025712916627483803678),(254,3911007010341037252612),(255,131948912320545),(256,1139542655241158743),(261,468430990793498671),(263,8389091381),(264,4169432590548365320228),(265,14227767329),(266,9298194951023394496617),(267,1835041),(268,15033565217),(269,76775645059170552631640265),(271,631423173033967643205599330466),(273,9335065928871405625372),(275,1013428127147917342),(279,77078097834465200302645448),(281,1563332546365491389680781044751117965449556405642017898527),(285,1148549861341847756),(289,11953940565911115702276),(290,139102046625876),(291,153825244086824919354070515222223807430687),(294,34156065550742352375980063),(295,8523359642333554999349),(296,168800160858396482551150656328041656500277),(303,1135039061720694837),(304,125358554259588),(305,46734143561745),(306,1139528367763800092),(307,8302016736648811298949),(308,11342733432),(310,96768164659336),(316,1384500),(317,21103989431939094691250178431488901150),(319,80273342496881),(323,53331213074449),(324,3911164660520807825428),(325,1139528367764086880),(327,77380661434359820211380431),(328,116554742792225),(330,14352138904777051815980),(332,563017031214342189),(336,558512881428783188),(337,1148536116775346377),(344,14905541230839514701856),(346,4612163453319907811359),(350,131955824976004),(351,77380661380305078736748706),(354,16979255381),(356,138546988941399),(361,139104328728733),(370,67625804152854),(371,140200551743650),(372,139104328786126),(381,3837386693622570016800),(384,80273342496835),(387,963886876879142965),(389,887298196832829572),(390,896305396087570564),(391,950348591616016516),(392,124804368744580),(398,68727060668476),(400,382835106726879237),(401,77078356133924276428005582),(402,125902470684725),(403,12027664488512367419398),(406,9371959417022582866041),(411,1080987620258488521),(412,2150183033198864486649485104529412),(416,1026937276964839556),(421,968378385436033159),(427,13503584177088541343790),(430,8301998720048258031644),(438,963883583378350214),(439,68010121097625910757654649),(444,802216581217963555740656402436),(453,38388006967725949421264902),(455,9076811516241478590614),(466,16912449569),(468,46733271146516),(469,15053020595190753755202),(471,923326993851793540),(473,932334193106534532),(476,986377388634980484),(477,14647043593584213409810),(478,119860593524899),(488,1130522268021588116),(490,40135731363845),(491,76776087835077566113988807),(495,68010010390135472353722500),(497,2535563673064559194522267037335583),(500,7933005284632488460420),(501,572019280922140745),(502,123709488275657),(519,53331481591825),(528,8523409190181431484552),(530,436892599463444511),(532,72846082635000660635172996),(536,77078245457959033133957282),(539,72845344589573134576918664),(544,1144046262788145343),(545,657599221734318167),(557,490947890425143316),(565,127008761372807),(566,55531981676597),(567,1144032512986611838),(568,972894630654926900),(572,38387859393793699971702821),(573,8389042205),(575,77380661308242536896782496),(576,490925348289355796),(579,4169459613798752862253),(581,8523364153085176357026),(582,69825297104947),(583,572025875709927444),(585,140203236450511),(586,1769950940997263366),(588,1010191112170186327141122588703),(590,3557138461),(592,468430991934496847),(604,68723033874464),(606,37783433377475084505653256),(607,5172608729973948614067076291772548),(608,8265105231898489978976),(611,52232909922324),(615,16980549684),(616,85770430586908),(618,1148552611329007782),(619,16443416628),(620,139654889177175),(638,16443547700),(645,1139514621251829812),(648,436896997912944672),(662,468430992873914404),(663,2555846082063747991168796903096350),(672,20937612818534210775861838628795260994),(674,32038969473756370651242500),(679,7969952822025367101492),(686,1139533865389334624),(690,9445881516150320627874),(692,15436906723),(695,4501496501875354517541),(699,968391031362986036),(703,84023517438316390830374918),(705,1144046255203950665),(709,129757741613220),(711,3984965149811403816965),(712,1008859098793811989),(714,1080990367828877417),(718,1139536064412590180),(719,69827377405983),(720,5071206587893929989214439466221718),(721,17614218290706688381977924330357768212),(722,8707894651365021622478),(726,1148550411634393254),(727,1148541614467752086),(732,4685981958111545188425),(738,1134986279256858657),(739,1819524075560099884),(742,68727664894005),(744,8523726907),(745,1787965338030366724),(746,85767611654165),(747,138552827437180),(752,139103723774005),(756,8389042196),(758,37480722248663321169739820),(763,9408979020802640289954),(765,1134975281522974741),(772,262470492037476332792856092678),(773,623991603198919687464784199776),(778,1751958533391613983),(781,9335088446873300566118),(782,9076883578784056729766),(787,5704736821),(788,46733271146501),(790,558512880086581315),(792,131955691208861),(793,117111814070405),(797,69827377741871),(821,127008761258119),(825,5192905997880718358037614736834726),(826,139096341798942),(829,8892344070555641086088),(842,9408839394920943370390),(845,1013428127350202515),(847,1153061708313092311),(865,963887424017506357),(866,131951194325124),(876,1031448573777313925),(877,1013427569674395701),(878,2150185507567564412954014323359748),(887,1135030266031120540),(888,77682892848727232232439986),(905,8264843985735029006344),(914,1751936540138848260),(915,138546787393569),(916,1769950938648330244),(917,1787965337157812228),(919,1751958533056086060),(920,1823994134176776196),(921,3318039),(922,1842008532686258180),(923,9663840264),(926,3252489),(927,3318025),(928,3318029),(930,468430992672219143),(932,25994340227052891329839108),(933,262470492037476332793191841836),(934,3219739),(936,3318043),(938,3219749),(939,3252517),(941,3350821),(943,3252519),(945,3350823),(946,1769972931565568044),(947,8389492795),(948,1783483730447679532),(950,1819512527466643500),(951,1842030525603495980),(952,33853833920188962826453008),(954,2271773491464582780496249394085892),(955,14499618272979467206722),(956,14942340130748496445506),(957,9076897086833690034323),(961,80273342496875),(964,262473514794756239832910438404),(965,3318085),(968,3252551),(969,3318087),(973,14610298737421724516418),(974,3318097),(975,1026900988382969956),(976,2271892347914856037619194541916176),(977,74357719596934553090506952),(978,900800198816596040),(982,954843394345042004),(984,1134987379439861884),(985,1143994578694602878),(987,123314603042287726832926752),(992,1405099412452998472800808536927540671334957074),(993,963850593599782998),(995,1035908187637710950),(996,1008886589873487968),(1000,657604719426961424),(1004,54429382639636),(1012,68723637919792),(1017,5756041750219114651701),(1029,9076811516241478590662),(1038,80273342496798),(1046,554003234286264358),(1051,18611342091828325623268568281328533508),(1055,4058752127208774099017),(1056,139103590449315),(1059,1139543211977056432),(1063,139102516789344),(1066,138548934582325),(1069,1085497264380436561),(1074,2150098844208105591415719610859524),(1096,468430992672546863),(1104,29140279623709),(1106,8892303538159263228040),(1112,69823015157791),(1114,17046683681),(1117,69822545387549),(1119,1116972980930379896),(1148,5704687645),(1156,508963938873499696),(1163,6510067760),(1175,1842030525804879918),(1177,7583809553),(1179,1148557008301646014),(1186,463922444504809545),(1187,463924093772251215),(1188,46732801212438),(1189,69827377741886),(1192,1040422781911310423),(1194,53332152991775),(1198,572024230469492798),(1200,1139480532833984596),(1207,495453140528439366),(1209,68727664902197),(1213,64987179143083960426365063),(1214,486445391383535689),(1215,123616465476733269268643844),(1216,1139543212245663940),(1217,8301940153461960220805),(1220,69827377872990),(1221,129757741752483),(1224,69827377872958),(1225,9445881522748867313852),(1226,8486529217774857560160),(1230,572019281996005438),(1232,68916741666347340694356100),(1233,130857387475110),(1235,2576145825548438615441329004773407),(1238,67623522172948),(1239,1139534415010627612),(1240,8523538463),(1241,29140413816852),(1243,9445818447611515347106),(1245,15503483006),(1247,8523849781),(1248,7583793169),(1249,68723503702036),(1251,1148557006623498361),(1253,508960090515644448),(1254,8389607477),(1256,69822209851423),(1259,62126567981073),(1260,76171329727819428086251716),(1263,117108928127037),(1265,8412417925680926089244),(1268,959356339216982078),(1270,1139514621251829917),(1273,139099160354837),(1277,8322211925),(1278,794718),(1281,55531042054164),(1283,62128917127200),(1284,314470321470415540720478142508),(1285,1826913),(1287,77077544364579097322766486),(1289,9002984003701568995476),(1290,9194176532),(1291,572013783363952671),(1292,12683968544),(1294,1148555905367113890),(1295,68723033899040),(1299,10133700616),(1300,508960090515308561),(1302,14026547232),(1303,1139537160501665897),(1304,5704671252),(1305,5704687652),(1308,6510329885),(1311,8855464086055177527368),(1316,10133700628),(1321,5704810549),(1326,553977392339886100),(1327,8389304373),(1329,5839167541),(1330,9408974517204422500559),(1332,68726725189652),(1333,40134791921671),(1334,4612172464368527114300),(1335,10804690952),(1336,8389287996),(1338,7584096329),(1339,55531042054197),(1342,135251070722077),(1348,139103321096220),(1350,14966071328),(1351,7423673912400549873440004898406470),(1361,9224480056518695886995),(1366,9372026978707803414633),(1367,4058752127208035762198),(1369,468430992873742368),(1371,14362534021),(1372,8523409190731657134287),(1375,118761685827731),(1377,116554071703575),(1378,495453140528439334),(1381,8449347465716450369604),(1383,3557064723),(1384,563017031214735420),(1388,463922444504735766),(1392,8855473099851636269140),(1400,9408852906269715513494),(1402,4058752127208035786790),(1405,217711691284512),(1406,72846082459336082153635976),(1407,544992186539229222),(1408,1080989268317249641),(1412,633902378211998707192077582498),(1413,9298240002412830990441),(1414,4464575992131244785671),(1417,9298185943824139755625),(1418,62126568210477),(1422,9002979499001624690836),(1426,46733808017437),(1429,123314603042287727034376258),(1430,4685972948162437439538),(1431,8275537589216073184804686313168962),(1432,4169459613798752854093),(1433,9445746393866841956372),(1434,53332421115935),(1435,5192928283521803164900275335512086),(1436,4685972947612547407904),(1437,9298194966416557285481),(1439,69825498669088),(1440,9445881522747390746814),(1441,46731391918099),(1443,9408924972110761762992),(1446,1080933736537448515),(1447,9298240003512342618217),(1448,34155991781788153232621605),(1451,62128917159968),(1453,119988581118641876857143300),(1457,1135032458007085123),(1463,69827176046639),(1465,9999482888),(1470,1040453574143418569),(1471,9076798001594171465878),(1475,468430990793400358),(1476,1135025313731870844),(1479,1024059),(1481,544994935452770340),(1483,3837386691975651647561),(1484,3837386691975785865248),(1486,486445941273698372),(1488,8523595835),(1489,1071983720276877513),(1490,468430992873545735),(1491,8892235975917911023752),(1492,77380587633871627313725472),(1493,572024229395554336),(1494,1148550411634614491),(1495,108312969494662),(1496,68723436421151),(1497,468427692459982865),(1499,631425591586668718407550746814),(1500,1040449725718405270),(1501,572025878662856735),(1502,7896161312436235182112),(1506,9408947493956987895931),(1507,26391433445407),(1508,4990022472863264538348701790502920),(1510,5111771402567281864138860839272596),(1511,9408979023553701355727),(1513,8043748802220925706402),(1518,69822209974304),(1521,972895731106521223),(1524,2576128491365168170659189658861612),(1525,6107603012),(1526,468429891483254789),(1527,999917878961684551),(1531,29140346839060),(1534,69825498185759),(1535,981897982156251301),(1537,119688342092277903713206338),(1538,1148554810352132309),(1543,212947752088533837111596662804),(1548,1824004582758588422),(1549,1148538315932745878),(1553,972891882211819653),(1556,633902378359595187678180262094),(1563,999917878962102407),(1566,69826371133471),(1569,3837359659931050475552),(1572,3154370577),(1573,8523620383),(1574,4612154448320548937801),(1576,31435871780660139847598089),(1577,3837386691974577856580),(1578,807170154911494033511581073480),(1581,8389353532),(1582,792726454291169289),(1584,9408979020804115931168),(1585,109958142754883),(1587,4026900497),(1588,436893149621911583),(1589,1148538315999994054),(1593,53332622778385),(1594,38085258972461381533925406),(1601,68727060865077),(1606,6510272543),(1607,508963389319012425),(1615,1148557009375518882),(1617,8389042212),(1618,1099008066954502308),(1625,307042983687519092713074475045),(1626,2150168177918503742550628840783876),(1633,53332421566496),(1636,5704802357),(1639,29139205857302),(1640,53329870954518),(1641,53332018634774),(1643,14227628085),(1645,1148544913740783817),(1646,9445881521099398504670),(1648,5839020054),(1650,10847153946333888954374),(1651,46732801359901),(1654,626470505961037424157638836400),(1655,9076770979996205965462),(1656,1148557009375518910),(1659,68723033915428),(1663,9076798002144061571207),(1666,8892091843135501639689),(1668,1139543212245663908),(1675,4161241119),(1677,544996034964398118),(1680,468422194901835797),(1681,1071983719337238694),(1682,508967238012313617),(1685,1463717712080592900),(1689,4990042282019735149658621567631494),(1690,53330475188255),(1696,968378385436033174),(1700,68727664943181),(1702,8523317279),(1705,29139138748438),(1710,68723033915437),(1713,544992186538844167),(1714,34088417484829),(1718,1031442526463664276),(1721,7584096273),(1730,1026930677142986857),(1731,81917173448740),(1732,9408961008055680147657),(1737,454892702778163205),(1738,9408979023553500029150),(1740,56630687899667),(1741,1842008535035191302),(1744,161631296610313),(1745,6308945939),(1746,463918595878494230),(1747,4169432590551519699012),(1749,1179681),(1752,139646365827102),(1757,9408852905719624155286),(1760,1787969188669833225),(1762,1040455223679312073),(1764,69826371051551),(1765,6107619359),(1770,5838725128),(1776,1085498366040055973),(1777,21763099804354644795244548),(1778,3910970977696532979718),(1779,4169459613798484222000),(1780,1008926177124515936),(1781,9445872508952139899081),(1783,122060287959187),(1790,139102516789276),(1791,5838725140),(1792,55528894382125),(1797,9408965508355497230498),(1800,963883583378350217),(1803,17043906764808),(1804,46732801130504),(1805,75264118773201901591314632),(1806,309519165997544756919495245870),(1808,563012082606973001),(1815,68725986803765),(1817,8523218975),(1819,4161142815),(1825,119989097659022580941733892),(1826,55528894341140),(1829,69827377856572),(1830,14160666644),(1831,1139533865322020892),(1833,279807395833728110513388732462),(1834,454910297112125460),(1837,68723436593188),(1840,1315106070867517444),(1842,454910296508039221),(1848,572013783632502857),(1849,277331515939669825596911108140),(1851,53331481927712),(1852,2271810634803806764752605657825289),(1854,8892344072204908544196),(1861,1148522370530853014),(1862,1139534414205222940),(1863,1139520663330553884),(1865,1783483730783207455),(1867,1148550411634647206),(1869,139102583545977),(1874,1135026966690889852),(1878,76775866424604137023193254),(1881,46732801196053),(1882,17593662578695),(1886,1085493417432424612),(1890,77078356129417370681475100),(1891,10847153946333888954391),(1892,8389492789),(1896,1819512527668027438),(1900,47832312832029),(1903,14462715784781162397702),(1906,54981420294173),(1909,1157565307067269232),(1913,3837305613436785328133),(1914,53332622368789),(1920,29140078297108),(1921,572024230469156911),(1924,14905541237437054664757),(1925,572019282331631663),(1927,10773348928149528936452),(1928,9076811512392852299977),(1931,1277985),(1939,15301640225),(1942,5839167556),(1947,4899127313),(1948,1148557008704381135),(1949,1085493418036633764),(1952,563009331076177940),(1953,68726724927508),(1954,1035953269560516713),(1960,138001461330070),(1962,1580799754298769412),(1965,138546787311636),(1969,4169459613798484017169),(1970,62128917037073),(1974,270245116848013317),(1975,3837359656632313847816),(1976,495453140528324615),(1977,1013428127551529122),(1980,9335034403677772824780),(1981,1085494517682479270),(1982,3874271165776117669908),(1983,9408979020804653899938),(1986,8855464099249048592480),(1990,981897982156275784),(1993,1035937873579024485),(1994,1080990369707925609),(1996,9408979020801432109213),(1999,12819111996),(2003,14905478176593488027680),(2004,140203236565167),(2009,4899110929),(2012,4169459613796068098093),(2014,9445881522748867059900),(2015,1946337300),(2021,1842034377115516977),(2022,1035953272043544681),(2025,468430990323638319),(2030,262473816140686350512724017158),(2033,1080922741421121609),(2034,139099160346652),(2036,1157564208629399648),(2038,1040457422299799716),(2043,32989308690452),(2044,8449622212786611429512),(2046,123151745474580),(2050,1040424431178752087),(2051,6510067772),(2055,1080973869852729374),(2058,1144053407868239900),(2060,116554742816852),(2064,21441953300487),(2067,69825095983126),(2070,4161183773),(2074,1148557009174143191),(2083,122601385541654),(2084,11953981098307493601284),(2085,3837386693625053306912),(2086,67707889638215354966122592),(2088,17046528094),(2094,2147663877),(2102,118207835963539),(2103,657599221734318113),(2104,572010482547023901),(2106,1139533859148005463),(2108,127007083225174),(2114,77380661366794279854874822),(2118,657599221734563903),(2120,10939785279),(2123,1148540514956050595),(2124,1148557009375502524),(2127,2150170653798176453410861072367660),(2128,5704417299),(2133,544997683157966921),(2134,657599221734318174),(2135,1004382990246117473),(2139,9445818459157327061168),(2140,80273342496820),(2142,64078455492399790840610838),(2149,53327656263688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2510005 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51c51790791b09 0x3d120a3c30b10ba 0xe0a12ecd8520f2 0xd0c3e880411a0a) (w 0xc4436285ab1766 0xc2c0bb8baf0626 0x41e43d280b50f92 0xc2c12e87c30d52)) (q (w 0x1dcc62d877684df 0x2acc4ef82ff045a 0x1e0c13f827182c6 0x7a4130830b0602) (w 0x314c5ce85e50a5a 0xc4c3d28bb30ac6 0x2d43e4879f0f8e 0x1a9484b849a84e7))) (q (q (w 0x88407580d110be 0x277c5cc82ff04e2 0x9cc19484a902c6 0x2e740f485d90bca) (w 0x9bc3e385630a5a 0x9fc362814704ba 0xc2c18983010f06 0x11443cf80b50f92)) (q (w 0xc2c0bd82610f86 0x2eac59f8be881a3 0x32d2075c6b70a26 0x3fc28a8dcb20ba) (w 0x3dc7454147829a 0x46a0f4c17702f2 0x3ac42f81e918ba 0x8840f282070bca)))) (q (q (q (w 0x27a40a88a6d05aa 0x2543d8816313be 0x2ebc18983010f06 0x9843cf830b02ee) (w 0x10406880b50f92 0x3622075c30b02f6 0x16d442c88450d1e 0x217c4dd87c71e8a)) (q (w 0x1020bdc79f0d8a 0x62c45f8f45200a 0x98406880eb02f6 0x2d605a87c90616) (w 0x1b14068cd0910b9 0xc2c05a8baf0622 0x2ebc18987ad1596 0xc2a075c30b016a))) (q (q (w 0x176436b80eb13be 0xc2c05a80eb1316 0x5ee0b18a1481d7 0xc4436280eb01a1) (w 0x2d605a830b175e 0x88448b82d51a81 0x47407b80650382 0x2c72068c163022e)) (q (w 0x32c4f988490d26 0xd6427783bc81d7 0x12b421c84df072e 0x1b1407580d10f92) (w 0x2d40bb817502f2 0x8e42ec81d481a3 0x198c3e88579087e 0xc6472a8fb30cbe))))) (q (q (q (q (w 0x1c6c84887ad13e6 0x11dc12e86c509d6 0x3444e387b30f4a 0x3ae05a88410f3e) (w 0x3ecc08e8d050fa1 0x58c0bb81750d8a 0x3443d280eb0f92 0x9e2068c7b10082)) (q (w 0x3444f98fe501ae 0x10413487b10082 0x34474d826881a3 0x1b12068c7b10082) (w 0x3ae05a83111302 0x37f20bbc0d71bf9 0x45c0228091055a 0x1e0c075879f023a))) (q (q (w 0x13ac3e481630602 0x3441d990b902ee 0x41bc14440918f62 0x2d44c0879f0f06) (w 0x1b143d680df0622 0x1f24075c7b10122 0x2447bc86c50852 0x3441d983af0772)) (q (w 0xebc1dc8f8d0f62 0x720bcc0d10766 0x45c0ab801d89e6 0xc346dd80f701be) (w 0xebc1dc8f79061e 0x2443d680d10766 0x7063d880eb0f92 0xab40ab88bb181d)))) (q (q (q (w 0xc0406f801d03ab 0x1f240e087b313f6 0x5e404887ad01d6 0x18b200ec0e30f62) (w 0x27ec150409193f6 0x5e621c833681d7 0x4ea068c01901a1 0x74c30d413b8a6e)) (q (w 0x7960068e1a8383 0x7ca0f4c5cf0b99 0x1a8c14741f38d4a 0x8be352822e84c3) (w 0xafa057c4ad015d 0x1a9c02f42698e2a 0x9be2e48e7280bf 0x2eda138c3ed19d9))) (q (q (w 0x68c4fd4273801a 0xa618180288347 0x182094c70f0251 0x8240cc406189d6) (w 0x3600680988333 0x2a3a04cc6a302d1 0x1c340f841698b66 0x39e1a780e683e3)) (q (w 0x2c3206ec0dd0641 0x8d402042758ac6 0x8de11b8040846b 0x10211cc2390081) (w 0x1ec02042318462 0x1d603a804080f7 0x102039c0730081 0x64402041a5834a)))))) (q (q (q (q (q (w 0x1e603c80408323 0x1020ddc1bb0081 0x172c3e04041837e 0x12b40bc8396837f) (w 0x13f40c6858c84f3 0x202c19287ac831b 0x2d40c6830d0d5a 0x1f24284801d0622)) (q (w 0x20748468bbb1296 0x2f144b9427d803a 0x17cc0dc85650c8e 0x1eb428485a50bb2) (w 0x1ecc15a86a5215a 0x74362878304fa 0x63440e83b30772 0x42f213fc311016a))) (q (q (w 0xc3425281e501ee 0x42bc35083b3061e 0x20740a6827f117e 0xc4405a818d06ea) (w 0x9a40768ebc83cb 0x1b1405a827d0f66 0x6320f2c1e50f92 0x9e43d68de9056a)) (q (w 0x20740f287a5006a 0x1b1405a83110f06 0xee41d7830d003a 0x4bc2d5418d8766) (w 0xc3c51384a483cb 0x151c28486ad061a 0x152c1ff839b00ca 0xecc1dc82791bd2)))) (q (q (q (w 0x2d418687a5075e 0x9fe03d8ba684fb 0x9fc3e8816104f9 0x2d43d282791bd2) (w 0xee41d7830d0d8a 0x1a5c2c641618766 0x5f4651801c84f3 0x79635581e484fb)) (q (w 0x7406f85d914d1 0x2d40c681750b16 0x170412e816082eb 0x169a0b0c79f08ee) (w 0x1b1430c89bb061a 0x28ca0c6c7b30622 0x7453480df08b6 0x5d60ba879f01be))) (q (q (w 0x7460289bf0f65 0x97636281750f5a 0x1f1c2b18b99013d 0x1e7c0b08c5b031a) (w 0x1ecc352827d04f2 0xc040b182af137e 0x1eb400e8311016a 0x2d612e88bf02ea)) (q (w 0x7627687f30039 0x5d43d680b50f92 0x2d422187c2816b 0x109200ec01d0f92) (w 0x1cac57d4161829a 0xabc7ee80db019e 0x5d6717820702c6 0x1eb405a8a630f85))))) (q (q (q (q (w 0x2dbc3b8401d803a 0x97600e80e2831b 0xf7413ccc5b013d 0x1f1213ec5470a96) (w 0x15040b4844d12fe 0x74a13fcd990692 0x2bf2140c4770bc2 0x20e041823902ce)) (q (w 0x36c08c802304b1 0xa0e097826c82cf 0x5c410a42858472 0xd8c0b842899626) (w 0x5cc5a78b0b025e 0x10e42a5890e851f 0x306c5ff429787fe 0x195432d83fb0e3e))) (q (q (w 0xe6c256832b0b0a 0x86414b42a1873e 0x9b4150843d0872 0xa5e01a81eb0d5e) (w 0xd2c16a8e371065 0x8c411b81db0492 0x1cc4bd82970442 0x217401a81eb020e)) (q (w 0x312c4194297851e 0x12b4154c90f0543 0x1cc00581eb1342 0x372441942b386c6) (w 0x181402c8bb911fe 0xd8c2d689431346 0x41e08385d680b3 0x1cc083805900c5)))) (q (q (q (w 0x4bc1b185ad1286 0xd8c2d689430566 0x1661478b3b025e 0xd414b836103d5) (w 0x1660d4828f00b2 0x8dc031c0ed04d9 0xdac2eb8942820f 0x2c4c10a82891d2e)) (q (w 0x16614781a900b2 0x9743308d8720d9 0x9b40be81910dd2 0xa4c0a582fd0442) (w 0xec13b883305aa 0x16a43028e971286 0x187408381db0492 0x41e42e86ab0ace))) (q (q (w 0xa141108dab13a1 0x2e24419819104da 0x41e74b8943020e 0x20cc03a8e170fd5) (w 0x1d603280f71712 0x23b43768509071d 0x312c08e890f0bf6 0x1d441982df0296)) (q (w 0xfd41b6810700ca 0x159c4a185a90c0a 0xa24355803b1d2e 0xee0b98b13042a) (w 0x243c2fd85c50239 0x3cec34d80e300eb 0x1e403d804104ba 0xd40f588ed00ca))))))) (q (q (q (q (q (q (w 0x10dc04183de8083 0x20444878239087a 0x57c53e81630fd6 0x20e09f86ad10ba) (w 0x3c3c3a990a10e49 0x45c06e80451462 0x23040418107823a 0x7ac02080e301be)) (q (w 0x15ac01d803511da 0x115410f83d68083 0x276412e83b11546 0x3fb4197819101da) (w 0x6b42d481eb0d2e 0x2d3c35581710ace 0x10601d885d0082 0x2042041c19d01c5))) (q (q (w 0x29f4487819d89da 0x20420d4c6ab12a2 0x23040b181fd0c66 0x7e00f8f7b1262) (w 0xcc400f867b121d 0x243a00fc02f02ca 0x2d1c0958de100fa 0x8dc47f84d90c32)) (q (w 0x2c2c01d801f0106 0x11d200fc0411676 0x13541c9838d16e6 0x136422a815f0b5a) (w 0x1e403d825d0fd6 0x2c2c01d826d00ca 0x7c47f80411676 0x30450c829a803f)))) (q (q (q (w 0x13640dc8a1d04ee 0x88447f86ab02be 0x76c12482390fd6 0xbe42e82370462) (w 0x1aac0dc8ab704ed 0x1f642e81db0492 0x38c03e81a91285 0x8c411b802f0f62)) (q (w 0x2cec58588ff003e 0x1e45c4401f8082 0x122c2548bb9073a 0xec42e801f06be) (w 0x108200fc0411676 0x250c154802f8872 0x1f60f58d230c32 0x2afc07184ad00e9))) (q (q (w 0x19403c807b04ba 0x23b40f5835f00fa 0x1045858b3b003e 0x5ec03e401f8076) (w 0x283c22085fb121e 0x9dc07184ad07f2 0x9745c48abf020a 0x16ac34289a311da)) (q (w 0xee0f586ad06be 0x283a020c2a11285 0x2524071407584d6 0x10403a827701ee) (w 0x16ac34288ed02c6 0x182c0f586ad06be 0xee0f5835f0076 0x1066b180471c31))))) (q (q (q (q (w 0x1046f2829f1fb9 0x391457f896f041a 0x79c045875280eb 0x19943ec82571e1e) (w 0x1ca41208f0e80fb 0x1f467240838eaa 0x189c03a80830eba 0x230408e806d00d2)) (q (w 0x1d61d285fb1262 0x118a03ec0dd1de5 0x3db40fe408b8cbe 0x7a060c0d7055a) (w 0x166097801f80b2 0x24c4082c1570181 0x4284398412b9182 0x18444b741659832))) (q (q (w 0x8dc11881da82f7 0x6b63c683788353 0xe2a0fec6971949 0x2e425e421f8002) (w 0x3c2205cc6b702aa 0x403c28e80b90ef2 0x20cc40d882b0c6a 0x2e640f83eb0cea)) (q (w 0xa6465a821f0e95 0x1adc1f58d490d6e 0xac1c3421f8c76 0x25cc06d825b0c6e) (w 0x1da46e0872b055e 0x409c0808ba10532 0x262431d8da3043e 0x206c40f86b70172)))) (q (q (q (w 0x19d480788331056 0x61a05cc9b10c6a 0x396c12b8027804e 0x1d543b282a7047e) (w 0x8c61558b14843f 0xfc402a8c2304b9 0x1aa45d185670436 0x13c08c405586be)) (q (w 0x13346f4404f8092 0x86e1cb842f0846 0x1f22144cc6b1bd1 0x37a2147c57708e2) (w 0x237a149c4f709ca 0xa5e06580df1ada 0x1b6214cc22104d9 0xa6e2b381918322))) (q (q (w 0xe620e4c35f0391 0x37a427a83290dde 0x1dea159c2a318d6 0x3c45e6835f0ad2) (w 0xfa407980a5109e 0x135c2a782b306c2 0xa8c22886a5109a 0x126c826821a814b)) (q (w 0xa8c22886a518d6 0xca41c6828881e3 0x294039828f0546 0xb6018802c814b) (w 0x3fda018c3c10f41 0x2e1c12a40f3854e 0x4dc09882f88513 0x5c2098cda5128a)))))) (q (q (q (q (q (w 0x33c432428f825e 0x36646e04005800a 0x2624448909e854f 0x158c50486e912de) (w 0xd446642b38d6e 0x26542db85bb1216 0x17d40de42b5920a 0x337430c853b1bd2)) (q (w 0x66a0dec2610d82 0x17d47de850b0796 0x1a7a0cdc4cf0d82 0x18d427d8de91d8a) (w 0x243c2ae8803010a 0xade042884e84c3 0x25bc10c82fb0369 0x196c30282391a36))) (q (q (w 0x8662fa842f1bd6 0x51416a809705e9 0x37a429d88251682 0x8fc72288cd0432) (w 0x339c07083190482 0x98415680bd164a 0x21448388a71206 0x6f448282b711be)) (q (w 0x27b2070c90f0aba 0x23e40f888030c42 0x213407085ef2132 0x157415b88df0d4a) (w 0x5406840e1921e 0x314c65940d1801e 0x5162b1897d0a5a 0x50e30f81430cb1)))) (q (q (q (w 0x6f659d80350429 0x4400b801b04b9 0x8e627784df0433 0x9862f982370cb5) (w 0x1a9429b81cd1a65 0x2f4c30f9084839b 0x34427884e11d4a 0xe14250827e856f)) (q (w 0xd246288c4d17da 0x7213fc5630b76 0x1b1c008801b002e 0x1a9429b80d50e06) (w 0x10cc2fc86568023 0x3c00a801c802f 0x13740bc401b8032 0x86215fc4b30abe))) (q (q (w 0x13a415f85390a66 0x17f40768588857f 0x1cc47d342c18d22 0x23a2163c5450587) (w 0x942165c8c914ea 0x20bc4e58251898e 0x37c6648e7700a2 0x23546b98070859b)) (q (w 0x114041873b059a 0x334c06f811d01ba 0x15ac0b186cf1992 0x374559808c859f) (w 0x3c04468881f119e 0x252431382cd023a 0xb2c66482cf01be 0x2360b185950d9e))))) (q (q (q (q (w 0x228c465805111b9 0x2d5c06f82508597 0x228c46588dd1396 0x2322128c16311f6) (w 0xb1410082cd94ea 0x234a128c6cf04a2 0x3e9a128c2511fc6 0x109404f42c58ef2)) (q (w 0x24ec41782af18b6 0x93417f42cf940e 0x236446a881f055e 0x1994787424d859e) (w 0x30c19288f2859f 0x332412642d18012 0xb6c087424d82c6 0x39dc71784b91762))) (q (q (w 0x23b444f882105c3 0x2340b1824d1192 0x37474982c2811b 0x4747808dc101fa) (w 0x16440a58b43022e 0x229c46f88cd1216 0x11dc099808d104a 0x9362ca8250811b)) (q (w 0xb32128c2d111b9 0x97c0f582510012 0x2342608595049a 0x56c46c408d8b2a) (w 0x3f2c1d5424d9182 0x23604680e284a3 0x512161cb990e95 0xabc13e414597d6)))) (q (q (q (w 0x51618c814484fb 0x1fba166c1e91261 0x1ff2168c4fb00a2 0x8bc10c82d109f6) (w 0x240998cc9010a 0xb44165882285a3 0x23447c80090266 0x862165c6af0986)) (q (w 0x1a94042822f0336 0x34636780d10e1a 0x318473b81450b39 0x23d446588a302c6) (w 0x18d436782cb01a2 0x2435784c3011a 0x332413e815a828b 0x332410b827d11b2))) (q (q (w 0x5160718145059a 0x26dc51c85091611 0x13ec1e5810904c2 0x1c3484c80850432) (w 0x1a9437080fb1f9a 0x16ec46540fb845e 0x8544fd80fb11ea 0x5140718fcd064a)) (q (w 0x3ee04686af0986 0x5b473b8cc30a81 0x18d43708c610a22 0x30427d87fe8213) (w 0x239404280d10432 0x3461178163113e 0x142407b8bef1edd 0x516639828700de)))))))) (q (q (q (q (q (q (q (w 0x1dcc3bb904b043d 0x12e462d8207045a 0x58c1578e2f143e 0x39dc0a280e302b7) (w 0x23431a80d111da 0x1abc261889f11ca 0x232447185bb02c6 0xf404f40d181f6)) (q (w 0x39473b8cc30756 0xd24084851111da 0x16ec0b180d111ba 0x2324472889f11c6) (w 0x38201ec08d01f6 0x240a04fc90f0e1a 0x16ec04f8a77064a 0x237c48288cd01c6))) (q (q (w 0x36ea01ec08d007a 0xdec07b8465088a 0x2361a1811d022e 0x13cc03a85fb074a) (w 0x34601e859500eb 0xb5478b85fd1751 0xc8c49b86910146 0x28e05f870f0d82)) (q (w 0x25ba070c12b1021 0xbe41568805011a 0x28c16a86051e2e 0x17540708937206a) (w 0x23601e859501a2 0x13cc4038f170181 0x2c4099808d124a 0x201a046ccc9007a)))) (q (q (q (w 0x41411140a389e6 0x23447b81eb09e6 0x297c664803d0162 0xb548168e8c811b) (w 0x2c446588d9126e 0x38c01e808d14be 0x8a40368544811b 0xbe417f811d022e)) (q (w 0xeec3b440d18296 0x3e7c23f40fb8a8a 0x4263878323126e 0xb540a2cd171041) (w 0x36c07d416d926e 0xb5c16d84b9019e 0x2084068c14b01a2 0x23a444f88e51192))) (q (q (w 0x3ee0a2816d11da 0xabc15689af11d9 0x23407180fb028b 0x323c70e40fb807a) (w 0x197c331844d12e6 0xd24105813105ae 0x25cc31c883e82db 0x5b432f86630fd2)) (q (w 0x4c647688210262 0x4c42798f171779 0x238c46e889f0b2a 0x38c0a288c911d2) (w 0x23604680fb007a 0x1c9403487451c31 0x199412081870ea6 0x37c732825704b6))))) (q (q (q (q (w 0x9a40ee8cc90c52 0x359441440fb8036 0x13cc49b880705aa 0x8e207dc0fb124a) (w 0x3ec0464131979e 0x4c410a40fb807a 0x5b6352803d011a 0x5b407d813111b1)) (q (w 0x3ee01e808d0d4a 0x7ac09a8e650b39 0x2c404680fb1196 0x21411c40fb807a) (w 0x249403a88548263 0x3ec01e808d0262 0xf409888d902da 0x2c407d86db011a))) (q (q (w 0x1d60718a5f007a 0x64007801504b9 0x1c0c35a89cc801f 0xabc0a582f905aa) (w 0x23b4410801581c6 0x1d404687150262 0x66352803d0a6e 0x2cda01ec20d1bc9)) (q (w 0x3ee35386c11586 0x2abc0728525037d 0x3fc0a580771b96 0x1de6cc83490b76) (w 0x238c00c88dd1042 0x1b8403a88c9113e 0x86200cc08d0c6a 0x21403ac4e709f6)))) (q (q (q (w 0x3962028c68811b 0xb5c123825105fd 0x3943bc8fa705b6 0x5b659a8cc916ae) (w 0x66e02290a10e91 0x3acc4a4811d01ba 0x88e1158f62842b 0x174c6f18c490ed1)) (q (w 0x66c117cb4301fa 0x252408e8f0101ba 0x4cc0cdc0df0c4e 0x8ba123ccc908ee) (w 0x85c123426981ba 0x5b2123c01906ea 0x3324134416d82c6 0x45c06f8f010c4e))) (q (q (w 0x52c06f8269823a 0x3c442ea8e4c84fb 0xa1e352832309e6 0x4cc1ba827d1065) (w 0xa1e1438a5f08ee 0x4c452f82b701c1 0x6412382870e2a 0x8c07e8070848f)) (q (w 0xa1e08e825b022e 0x61c6d080490511 0x1cc42e980970236 0x1d7c14380cf01b6) (w 0x3a4c3b6873d0eae 0x2084143c20705ae 0x401c0a889c10452 0x23a42db801906ea)))))) (q (q (q (q (q (w 0x23940b1889f11c6 0xade3ec8ce48513 0x1d7c3c88023064e 0xb2e07e8e930a8a) (w 0x8c193875f056d 0x8946f187930ed2 0xb2c48b8f651f4e 0x47408b80f901fa)) (q (w 0x58c072829f0556 0x143c09242b78b6e 0x46c021813d0272 0x3e9c3a8873101fa) (w 0xbb416d8232827b 0x4f40b185b705aa 0x208415b80cf01b6 0xdd43608289053e))) (q (q (w 0x23a435284770032 0x58c44f88e30182 0x2704143413d91ca 0x287c25c88210467) (w 0x4f447682af1c5e 0x58c44f88e506ea 0x6447188e90b6e 0x174a09ec24711be)) (q (w 0x45c3b481cf0046 0xa2608e80f304b6 0xa1c2a28eb50e55 0x2e3c0e742b79d26) (w 0xa2406780db056e 0x38bc50f84b9040e 0x1b8404688ed055e 0x58c44f80c10ffe)))) (q (q (q (w 0x3d0a144c37511ca 0x31a165c0f304de 0x3a4c1378757030e 0x73a063c4b91762) (w 0x36c063826f841e 0x1dcc116840f0596 0x54417c8207043e 0x31e15781630972)) (q (w 0x3043ff808d11da 0x227c47286e102c6 0xa242d9863511be 0x238c00c88df027a) (w 0x11ec3ff413d848e 0x84c17f82211306 0x12b461b8def016a 0x42447689c10fba))) (q (q (w 0x4f447484ad0a6e 0x91c0a282470032 0x13c400840b5827a 0x11ec17c87ff05aa) (w 0x4c447682af0e2a 0x2d438a80af027e 0x4600c8247027a 0x2be47b816d1045)) (q (w 0x2447888fb0012 0x23ec19289fa816b 0x70419289248213 0x2d47ca81090b6e) (w 0x1e4c3e281968263 0x2acc5cc8ed1125e 0x2acc7ee413d8ac6 0x11463088f3027a))))) (q (q (q (q (w 0x297c4a4811d03d6 0x23d447b816301be 0xdd4370800911e2 0x4c431a8cc90032) (w 0x7ac7cc9098827b 0x6c4798801064a 0x251c1e28788827f 0x68c7968ec903d2)) (q (w 0x23ca0a2c9fb088e 0xabc4fd81eb2132 0x51409f4197853a 0x18a431a837511f2) (w 0x297c487413f832e 0x16cc09f41458aba 0x30c1928912827f 0x51409f81c1124a))) (q (q (w 0x4400c8131027a 0xdd413e88228187 0x4c600c80b111ee 0x30a09eca5f03d5) (w 0x2372061c0110262 0x30c098c8df2032 0x319c749413f8022 0x1cc46248ed105f2)) (q (w 0x41740678de30e56 0x52c07f8dff1baa 0x239407d882106a2 0x3ee1ba870f113e) (w 0x417417c80cf056d 0x3fc6ff84b9143e 0x73a0cbc2af0296 0x68e07982571fa6)))) (q (q (q (w 0x23941ba81971041 0x237407d88ed113e 0x44061801911c6 0x6ec79d40fb827e) (w 0x354299836f216e 0x1c5413081b90aca 0x23a447081310872 0x238c07d85b70b66)) (q (w 0x6400d80110186 0x9d41938ce48023 0x4407140198ac6 0x6e18f8da68023) (w 0x2ba061c16304f1 0x2be084832513f6 0x2b3c6f3817d0531 0x5b4111810300e2))) (q (q (w 0x37402280650266 0x97c169880c81ab 0x20c39d874701aa 0x11453e8cc901ba) (w 0x37c23b811d022e 0x16a430284930ad6 0x443518567025e 0x1a1c0ac408382c6)) (q (w 0x1a4416081b9007e 0x4bc0b88fa90ace 0x297c0b9808281ab 0x20e007801101aa) (w 0x3540418325121d 0x209a041c011001e 0x112c40f80df1caa 0x11dc099816d0e92))))))) (q (q (q (q (q (q (w 0x45c02280dd1992 0x20c06f8163023a 0xc6462186dc81f7 0x3ec46a89191cee) (w 0x47408b80dd008a 0x37c23b813302c6 0x240a07dc0831602 0x20c07d88cd1406)) (q (w 0x144411408381be 0x27ec12788a311ee 0x42ac48540fb94be 0x20c07d88cd11e2) (w 0xc940f540838022 0x3c0403482c681f7 0x52c5a1811d022e 0x4c6419810981be))) (q (q (w 0x170c192807d1182 0x1f4192893a80fb 0x1f609781710686 0x35403e8a5f11b1) (w 0x2c40998011001e 0x3ce4029407d8106 0x246c05e813081ab 0x42441341319992)) (q (w 0x4c402d82af0c52 0x3324058813301aa 0x16e041801100fa 0x37c02d8a031231) (w 0x8bc08b405b80fa 0x207c0a58109823a 0x16c46780bd1c8a 0x1f466480df0c4e)))) (q (q (q (w 0x16e04180b10266 0x2c25f84df01f5 0x16a404c86250026 0x4bc351856702e2) (w 0x3540f5400b8022 0x23ec00588f31906 0x4404180b100b6 0x1a8c50782768017)) (q (w 0x1a1410b80df1492 0x2c1af812f03ca 0x2bc0a2405b8022 0x45447d407d80b6) (w 0x1f405a8a5f13f6 0x174187405b80b6 0x614578826708b2 0x1762568dc506be))) (q (q (w 0x159c66d80530279 0x14e007801100ba 0x228c0d581091045 0x391405e80b111ee) (w 0x37c02988f30c4e 0x2c02e88fb06ea 0x16c058800f0022 0x3dfc0f889928017)) (q (w 0x14e30c86a30e1a 0x16a433781d7049a 0x18643518133025e 0x2c0078a5f08ee) (w 0x4bc691405b8022 0x2c30c805b00fb 0x327c0f5405b8022 0x2c52f8011001e))))) (q (q (q (q (w 0x8dc00b405b80b6 0x19f437f805f0276 0x1864351812f0b52 0x16c05880178e2a) (w 0x38c00780110016 0x29f412287fe8017 0x23b4351812f0926 0x281a02dc00b0022)) (q (w 0x394061408382a6 0x23a444f882102a6 0x237c02d82af0016 0x164c140405b8016) (w 0x44005805b11ba 0x3cc2ed8026815f 0x1d6c3b787671cb6 0x5443db84b9044a))) (q (q (w 0x2bc0f582af02c6 0x227c472805b11ba 0x9e00588e911be 0x14c41082e111d9) (w 0x16a4464866f02c6 0x1a8c007812f1a46 0x186446f889f11ca 0x16e0058011004e)) (q (w 0x5d404e8101208d 0x287c15782f905aa 0x23841a1816311da 0x3a5c2d685a90bc2) (w 0x227c47286a3025e 0x44013861911be 0x9e005805b11ba 0x23a401380d50021)))) (q (q (q (w 0x34417c405b8016 0x2084057c2af0296 0x2394007805d1192 0x444748027113e) (w 0x176005805b11da 0x120c0be866719ed 0x378c110804904da 0x417406782ff00ca)) (q (w 0x37fc0a580af1baa 0x270444f88e501fe 0x4bc4748821055e 0x237402d88ed0022) (w 0xdba02dc00b00ba 0x299433e814b03da 0x4bc74b85a90502 0x2eb430c86a30b26))) (q (q (w 0x208438a814f11ba 0x3c008802700b6 0x1d22005c0e30016 0x39dc08740118e8a) (w 0x246c0468804804f 0x17616b810e80b7 0xd0c1be8a270d29 0x30e0378e78816b)) (q (w 0x13d411d80f50935 0x12a405f84510d4a 0x1b14039839881ab 0x11c431886ef07d2) (w 0xca425480bf0aee 0x13e43fe40bf8312 0x4cc53a889b0182 0x2c071816308ee)))))) (q (q (q (q (q (w 0x1cc4768886481eb 0x47407e80f900da 0x203207dcf01022e 0x3d445c80c109f2) (w 0x11dc099800b01c6 0x8cc1f140f582c6 0xabc5ab8e2f0972 0x207c46c80e5166a)) (q (w 0x4cc53a88d11136 0x426071816308ee 0x42449d8015105d 0x1a9435780f50e46) (w 0xb1a00aca0b0b2a 0x3d6780811701f2 0x229c07180c11c9d 0x85c00584770266))) (q (q (w 0x209405780e28213 0x11dc0998109121e 0x54466890b114e 0x42603680f4802b) (w 0x3f608b811d01fa 0x45a087c4f50015 0x5ac37780a900ae 0x18cc01680330196)) (q (w 0x3dc15e866d07a2 0x2f8c3528b7f1852 0x62419484510952 0x1abc06a872303e6) (w 0x151a016c00b0546 0x540168509042e 0xbe41148232805b 0x209410b82af143e)))) (q (q (q (w 0x242c15a8905121e 0x7cc05f802d114e 0xdd415180d50e46 0x2c3578133002a) (w 0x138c10c401588ee 0xce27a8085005b 0x2f2401280050185 0x382002c4011886)) (q (w 0x1fe4068408589da 0x3c5c17c8ccf0fde 0x3dc04284ed055e 0x13b43fe40a9859a) (w 0x3dc054881f1aa6 0x354c276880c8153 0x16bc07b80a9105e 0x73440583f51b2a))) (q (q (w 0x5400584a708a2 0x52054c0e30d4a 0x2a600580a907da 0x3a2c1b5824b04b9) (w 0x4bc35282bd094a 0x3413584a4817f 0x2a006c62506ca 0x29d446c40d185d2)) (q (w 0x2a45be80d1121e 0x34449d40d58016 0x20c41340d181aa 0xa6c4b98ad1147e) (w 0xb5413980bf0d6a 0x2df42288e2f055e 0x20e367800b0152 0x81c5d884b9004d))))) (q (q (q (q (w 0x2ac41781631c5e 0x2df404188b911aa 0x2c23b81330152 0x2bc41240278d9e) (w 0x242c46688a70107 0x4cc0548b7d004e 0x342013c00b08ee 0x11443528027001a)) (q (w 0x212006c00b0152 0x209a013c00b0472 0x6bc46740ab835e 0xabc5b180ab015e) (w 0x2ac319880c8157 0x4bc5be8a7d004e 0x8e414d84770266 0x129c55c85af057a))) (q (q (w 0x2c22880a9001a 0x92c2d0400d8d4a 0x11ac2d4825d0df6 0x1a5c2b382bd017e) (w 0x4bc0068b010536 0x2a45be84510d4a 0x2f4a006c0e30016 0x9e00784e509ee)) (q (w 0x9c23d89e3100d 0x1a9425480350936 0x2c01981bd08a2 0x3d440c88b888153) (w 0x18840d28431013a 0x2ae007803303b2 0x2fe00580b50a95 0x181437885610b2d)))) (q (q (q (w 0x28740ed87090492 0x1a940dc85650156 0x2c34b800d08a2 0x216c1c040ab801e) (w 0x162c2b083130b2e 0x8dc2f980ed0b12 0x3434b80bf0156 0x1efc0b440ab8016)) (q (w 0x3ec2a58495016a 0x2ac02d82751566 0x4cc31a86e10256 0xcc21288c108ee) (w 0x2364393800b001a 0x3401989251066 0x15ac063405b8016 0x2ae23b81330dc2))) (q (q (w 0x20a42978c7302b5 0x1b8423b805d000a 0x18d400584510d4a 0xbfc17c8207001a) (w 0x39dc1578c5b0972 0x2bfc5d88de4800b 0x1c40d88af1156 0x4cc002405d860a)) (q (w 0x103c161400588ee 0x233c1438bb10ac6 0x17400288d1103e 0x81c25c8c5b0156) (w 0x85c15782ff05f2 0x11dc099800d0c6a 0x30c08d400580b6 0x12e406d80cf0a8a))))))))) (q (q (q (q (q (q (q (q (w 0x287c17c820701f6 0x209410b805b855e 0x2334453890f00bb 0x340198635000a) (w 0x1623b81330016 0x28b445380c11005 0x1e41d0843d00ae 0x37bc00e80270662)) (q (w 0x142548cff0936 0x2c00684510d4a 0x472002c4770266 0xa0c2bd806504a6) (w 0xffc32a8de10bb2 0x1c9c48d8d350a96 0x7611b890f1066 0x7402bce2f03ad))) (q (q (w 0x158404e8e0b05aa 0x4bc74b85a90cfa 0xcc35280050c32 0x16007800b001a) (w 0xad40548f93018d 0xcc31a86e1037a 0x11dc099800b001a 0xb5402b401d800a)) (q (w 0x4bc2d4801f013a 0x1a94002801d0c32 0x38c005800d0066 0x1b240d48142800b) (w 0x760e6861f0dfe 0x129c00e800f029d 0x34002871507da 0x3c00584510d4a)))) (q (q (q (w 0x14ec0878218800b 0x382006c0050a7a 0x14ec10c800b09ee 0x38c002800d0a7a) (w 0x765058004801b 0x229c41280af1215 0x340028537003a 0x16a019c4770266)) (q (w 0x229c02e40578296 0x340028537003a 0xcc31a84770266 0x4bc2d6400d81c6) (w 0xd7c1e583968067 0x86400a83290952 0x74466853d0a76 0x2c0028537001a))) (q (q (w 0x19403d8712802b 0x12a407888a5004e 0x14dc006801d119a 0x1429e853b0432) (w 0x29200ac0150016 0x233425480150526 0x14dc29e800d003a 0x20ba002c00b000a)) (q (w 0x398456740159896 0x300c36e87571b82 0x7603480dd0a2e 0x1004013c37f0189) (w 0x14441a405b8a92 0x1cac0568f0e80a3 0x276625882080bb 0x3324002893500a1))))) (q (q (q (q (w 0x303c099801c80a3 0x39dc66484770a36 0x16a00ec0df023a 0x1a4028801d20a2) (w 0x37c73b811d00da 0x274477401d800a 0x207a00ec01d000a 0x7400288db1896)) (q (w 0x280c0f3807e803b 0x20d40cf8a330752 0x53400284770266 0x207c66480df003a) (w 0x74148801d029a 0x1b9c52e86ec803b 0x16e0b182c480a3 0x2cac128892f05fd))) (q (q (w 0x40a03fc163080a 0x41c4418409d8e8a 0x2a6535859a814b 0x2ae2b385ef0199) (w 0x16c16d82d700fd 0x13cc482405b880a 0x2b615781a680ff 0x182205ac59f105d)) (q (w 0x29a05fc347069a 0x139410c40a78636 0x31615180c189ee 0x16a066c3a911d5) (w 0x58c5ab854b166a 0x22f449689391062 0x58424c405b921a 0x3e439a85471cee)))) (q (q (q (w 0x474022806d1062 0x58c45e892d1f7e 0x235c486880f01ae 0x356625883081a3) (w 0x4dc1dd40ed921a 0x58459a8e2f0f36 0x20c40b185471cee 0x23449f85e9019e)) (q (w 0x22f449680ed1282 0x16c06888d7121a 0x2dfc45281b681a3 0x3efc08e80f700ca) (w 0x58c25480a51282 0xab406686ad01ae 0x3544a040a581ae 0x316052880f018a))) (q (q (w 0x2344a08bfd1061 0x3144758a5f127e 0x344052880f02c6 0xb9a02dc90d00b6) (w 0x3c5e9408d801e 0x31600785f6814b 0x122a068c00f1ee5 0x3c01f40d5801e)) (q (w 0x17e007805e807f 0x722029c00f00a5 0x3c00b40ed801e 0x16c27580cc801f) (w 0x5e40782ad01ae 0x35c00b89c3127d 0x16a00bc80f055a 0x23aa066c01709e6)))))) (q (q (q (q (q (w 0x13b402d40f194be 0x5c066893f01e2 0x211c0528270802f 0x62c00b405b89be) (w 0xe64fe8039002f 0x2962b3812f0b51 0x20c400b8dff11f9 0x33640780d7002f)) (q (w 0x1da42e386130dd9 0x19c035872b0e62 0x23ac01c809a81e3 0x5e066801701be) (w 0x1de201cc9551065 0x1cc12e409b8d7a 0x62c00b40cd80f2 0x43e106859a802f))) (q (q (w 0x13d484c80c500c1 0x3160f08fb880c3 0x456034804f0709 0x562c18a750029) (w 0x4ae1a680690709 0x36c0678b5b0ed1 0x3f4118829f044a 0x4c616f88b113a2)) (q (w 0x24444538907104a 0x5610b80151216 0x39dc2888147105d 0x1447d89291172) (w 0x29d40ff8017002a 0x4ee0e98924826f 0x4f640880951001 0x243c45389070105)))) (q (q (q (w 0x5c48580050aba 0x20ca00ac137002a 0x20e27589430262 0x52c09bc4eb1065) (w 0x20e00a8083002a 0x9e201840b004d 0x4fe47781311041 0x29c08a80d30e91)) (q (w 0x29e06f80170b86 0x29c034806d004d 0x37c08b811d01fa 0x23a013c083027e) (w 0x37c00b85c3022a 0x14430280a4811f 0x37c0a58835104e 0x280c0ab80a30d5a))) (q (q (w 0x23c201840b0b46 0x52c2a1882101be 0x20c013814b1066 0x13ac44f4027802a) (w 0x23e66480839182 0x208a013c015004e 0x24040d588a30262 0x303a013c133004e)) (q (w 0x1fba053c0d70576 0x2bc05380d389da 0x318c31e8e4a814f 0xabc17f80a7118a) (w 0x29e00b85c306ea 0x29c157814b1b61 0x3f64df8026814f 0x23bc71083251239))))) (q (q (q (q (w 0x5401380a701fa 0x2b1402e40278266 0x1d7c6e0816f0482 0x1b40fb87690eae) (w 0x47408b8c0f00d2 0x17630380170b86 0x100c205827b1339 0x170c07782dd03f2)) (q (w 0x303c062805c814f 0x29c09b813f01be 0x181c00b85c30a86 0x1a4036886480bb) (w 0x11e412d40ef823a 0x67207ec01717ee 0x31407e80d709d6 0x45630380170b86))) (q (q (w 0x2d3400a813100b9 0x17601380170b86 0x4c62cb81b50b31 0x197412b82ef12b9) (w 0x170c2e881310cca 0x5c2a180a70c0e 0x4de2758820814f 0x29e05380df1066)) (q (w 0x3f409fc0df1041 0x170c05380c5022a 0x2d3400a8607002e 0x17401380170b86) (w 0x29e06280fc804f 0x9e02e814b004d 0x17606f84eb11dd 0x47441a80690211)))) (q (q (q (w 0x250c45a805d118a 0x2ba013c015004e 0x9c4df8835118a 0x29e30380a6804f) (w 0x23fa013c133004d 0x31600b800509d6 0x1445188f7015d 0x5c0028823002e)) (q (w 0x9c0058015018a 0x18e40984027802e 0x19940d187e9044a 0xa0405c8942818b) (w 0x3f61ba8017004e 0x11dc19680951285 0x7e40fb8de48213 0x3dc4332865d04ae))) (q (q (w 0x181c2dc80a715ea 0x5407580fd0212 0x17a400b80270b86 0x3f608681ac814f) (w 0xce43cd8e430705 0x5c1ba80b88213 0xcb427688128173 0x35c23b80150172)) (q (w 0x29e00b8027014e 0x3d6a05ccd2b06f1 0x9c053800b012a 0x13b40054115802e) (w 0xa7c63a4143802e 0x34944eb8dd50556 0x170c0af806f1382 0x50c09e4145802e))))))) (q (q (q (q (q (q (w 0x5c23b800b01ae 0x29c0138115002a 0x50e7728806822b 0x50c0fe8ee51009) (w 0x5f456886d30bb2 0xabc12b825b0cc2 0xfc11a80628287 0x384400984bf08a6)) (q (w 0xa3c04c8fa90c4a 0x159c34b829b014a 0x50a009c12f0d46 0x2c013801509da) (w 0xfe08a8017014e 0x18e15789c10f99 0x7a405781450f9d 0x2bc41440998dc2))) (q (q (w 0x320c413414583d2 0x2640a28013015e 0xdd401f8d2103d2 0x29c00584770b86) (w 0x4e08a8017004e 0x2e201fca711b49 0x36c07e4099821a 0x40464185e91b36)) (q (w 0xabc23d87f9007e 0x5c1a485c30012 0x2c013801509da 0x4c08a8017014e) (w 0x20bc0a580fa8027 0x159c0978ead0406 0x1445c89290d52 0x280c4744027802e)))) (q (q (q (w 0x248c013891909f2 0x24a449d8105101a 0x23a2013c0131172 0x9c01fc0df09d6) (w 0x2d400980151276 0x5c0098005127a 0x29e02b882e804f 0x80449d89291172)) (q (w 0x5c009802711f6 0x38cc0cc80fa804f 0xfc41780af8296 0x23ec002893d0b76) (w 0x22e44948027002a 0x24ea05ac013002e 0x24a445c80b5014e 0x82c4c840a78026))) (q (q (w 0x5542478a090e96 0xd242dd80e71ce2 0xaca05ac01701e6 0x424333820f1aba) (w 0xeac06d82a712fe 0x39c40aa80b50f36 0x36641a485bb01ce 0x1dc41740b9802e)) (q (w 0x804058893b0172 0x24a445c8015014e 0x4e00b80270026 0x198433281f90261) (w 0x7446e40158c0e 0x432a013c01711be 0x3447a406f80de 0x74480400d924e))))) (q (q (q (q (w 0x29e00b800b1222 0x241405ccc4b1051 0x46c0c9838281cf 0x1ab453e8dfc81fb) (w 0xaa4073812f025a 0x22c0c640e78026 0x85c7198f010117 0x37c7d98627104a)) (q (w 0xdd40738027003a 0x7600b80130c6a 0x23c4073cc4b1045 0x35c0ea401d803a) (w 0x28e45789250146 0x8e2042c4eb0109 0x4c0978109825a 0x38cc155808a821b))) (q (q (w 0x98c31388331a9a 0x21408688ed01be 0x7405180130c6a 0x22e2798800810b) (w 0x21435588ff14fa 0x7600e80a3025e 0x4743f680650509 0x2240b1817700de)) (q (w 0x1409689431222 0x1be22f812f002e 0x23fc480869300a5 0x5c00680a700de) (w 0x1447a400d86ea 0x4244a1406f924e 0x1bc007812f1202 0x5c009801d001a)))) (q (q (q (w 0x1a44055400d8266 0x250c00288fe801f 0x3414082c8803b 0xd0c01c4085802e) (w 0x11dc09d89430066 0x19f40f64033802e 0x20cc3d182190296 0x243c7758bad14ca)) (q (w 0x1a8c30c80a50066 0xa0409d80851286 0x18d41ba800d08ee 0x26fc006c0170026) (w 0x208c00288348067 0x23c400289108073 0x23dc4518056810b 0x24d402b40a38c6a))) (q (q (w 0xe40518005118a 0x3400980170c6a 0x81c13740a38066 0x58c71781510972) (w 0x3441281e9055e 0xcc41a40ab8066 0x19cc11b805e8067 0x2942d48a650cfa)) (q (w 0x186438a8bad025e 0x2ac41480330d46 0xce00686cf0026 0x12e406782db0ee9) (w 0x1a45d882f905fe 0x52c6ff83d51e6e 0xabc01980ff1baa 0x28c00680130c6a)))))) (q (q (q (q (q (w 0x346c5968916801b 0x1dcc787822d0ac6 0x1da43b28de50eae 0xb7448b4033802e) (w 0x2dc019405f8332 0x3bc3a4829f0482 0x45c7d981331896 0x47403680691e02)) (q (w 0x5c2dd805f02c6 0x37942848ba08067 0x1ab42cd8451093e 0x6cc66488a3113e) (w 0x17c01983050612 0x47478080f700d2 0x16ec3578163022e 0x1d12019c0170266))) (q (q (w 0x40c0008d63059e 0x5c2dd8dc10232 0x4dc41240a38eae 0x280c077c8330157) (w 0x28c00182411e1e 0x1db43b487330eae 0x118c07740a3801a 0xb74374865f01df)) (q (w 0x4c31a80330c26 0xcc09980a3001a 0x3404380130c6a 0x5c2dd80ae8147) (w 0x95c33380ee815f 0x4cc05780a30556 0x4c31a800d0066 0x28c04788a68147)))) (q (q (q (w 0x3400986350066 0x25c3c582428067 0xb642e38e7701fa 0x37c0a890070186) (w 0x17c0b180cf01b6 0x5c0998c4b0b76 0xd3413a8378811f 0x1da43c587311b82)) (q (w 0x23c14f8ed10147 0x33c06d80df0266 0x5c2dd805f02c6 0x16641be8b38811f) (w 0x12543ae816f19ca 0x2be00b85bb00d2 0x199405780110235 0x5040a881df04aa))) (q (q (w 0x36c625808f0556 0x16ec02f8163019e 0x13e43fc4011802e 0x150c01380111182) (w 0x4606b80df06ea 0x1e2c398834d06f1 0xb642e380c3012e 0x16ec17c82ff05ba)) (q (w 0xa342648120804f 0x1d9411f8ba10d7e 0xbdc11687730e9a 0xc5c0bd841e80bf) (w 0xd34095838306f2 0x23e3c5879d0e62 0x171c17b819900bd 0x9c0af8111011e))))) (q (q (q (q (w 0x36c06f80170b76 0x1db202fc0cf01ae 0x2f7204bc5bb0146 0x5c2dd80970332) (w 0x6847aa852a8147 0x197435e882d172e 0x3b4430986ed0dd2 0x57c08882ef011e)) (q (w 0x16ec02f829f0146 0x36c06f80170266 0x28a02fc011019e 0x52c6a6808f853e) (w 0x36c06f813300be 0x132c05f405f819e 0xdec1be86e5078e 0x3684672811f0b32))) (q (q (w 0x1d243ae874f0236 0x5c2dd84950e56 0x28e06780d701b6 0x199c051834d0151) (w 0x78c12a86610cca 0x50417f80c903be 0x70c0e285bb0266 0x28e00b82ab1a9a)) (q (w 0x28c4198137042d 0x37c02f82ab1a9a 0x4c31a800d0066 0x17c04188a680bf) (w 0x18d401980df0022 0x464df800d0026 0x1662019c039002d 0x8141048759059e)))) (q (q (q (w 0x3e455982fd0e62 0x1b401980fb0a8a 0x16ec08b811d00d2 0x27c4884033802e) (w 0x52c01c405f802e 0xce00b80330107 0x3401980831e01 0x24d2019c0170022)) (q (w 0xe204fc8f7000a 0x27c019405780ae 0x2312019c0170022 0x25a051c8a3000a) (w 0x544803820705ae 0x405204bc163002e 0x1b0c054c017000a 0x29c01c80df012e))) (q (q (w 0x36c06783750a86 0x27c0518105003a 0x1842ce4097802e 0x77c5c980a91202) (w 0x25c15580c902a2 0xdd42a18163014e 0x7404f80a3020a 0x1402e4061802e)) (q (w 0x13ac46e405d802e 0x74030805f00ba 0x15c06f80170b76 0x4404f80a30066) (w 0x5c00680130c6a 0xce83a890e8023 0x15e2898ef515b1 0x18641980951041)))))))) (q (q (q (q (q (w 0x285c2dd8009016a 0x25e00b83490396 0x9e00b808f004d 0x2e4c33380991b49) (w 0x32417f81df04aa 0x36c6cc80270556 0xd240e585bb0012 0x148c0184027802e)) (q (w 0x44456c8383070a 0x15c013815f0216 0x16ec31a8e71012e 0x9e00b83490396) (w 0x1c943c5806906f1 0xf2018c7530eb2 0x20fc2cd8da5009a 0x61c12c86650cce))) (q (q (w 0x5c1a481cb0b76 0x20fc01e859a809b 0x96c12c82b90cca 0x403683830056) (w 0x3cc1a481cb0b76 0x12047a0402b802e 0xc4026803d8572 0xd24079827f0056)) (q (w 0x5c6cc85bb0012 0xac03b80608057 0x5c2dd80090c6a 0x43c0df402b804e) (w 0x2abc331844d07ce 0xd242dd8ad91b4a 0x3b7a018c0171b32 0xc40808099092a)))) (q (q (q (w 0x18d4013802b01b6 0x5c2dd80090692 0x1f1424783568013 0x3cc10687631bca) (w 0x348441f859b1d8e 0x1c184809119c2 0xd240e58009074e 0x16ec00986350022)) (q (w 0x17a004c017001a 0x3600b801d00ba 0x1f8a008c4f50059 0x1f6c3ef87e51746) (w 0x1aac05288268027 0x249403f8806804f 0x8fc15282568057 0x284290857e805b))) (q (q (w 0x2f4332848d1ca6 0x46c9858f0306 0x11408e40318006 0x15e2b78258809b) (w 0x46a026c04d022d 0x10e2e981390086 0x18640984f911dd 0x8ac51484190245)) (q (w 0x474026819480d3 0x35b4570406d822e 0x9c468813b1226 0x1af459540278c0a) (w 0xdc597863e80ef 0x2d5c2e8876f0bda 0x9e31a8017004e 0x4bc4118d23103d))))) (q (q (q (q (w 0x152203fc6051052 0x1dbc01b86e700ee 0x9c03f85d11662 0x1a403680cb01be) (w 0x312c158873f0e66 0x5e4210402782c6 0x23cc46789031b8a 0x132c3bc403783a2)) (q (w 0x1b8c02b86450822 0x90405b80b30dca 0x1b4081822b1266 0x45c30687330e7e) (w 0xc42e94069809a 0x19401b806905be 0x4140158117023a 0x18343028733010e))) (q (q (w 0x74403d88ce8063 0x2322009c0370026 0x1f401bc7fd09f2 0x96a034c8331046) (w 0x1bac17782f116a2 0x1de420d85a30d7a 0x1a4529846d0036 0xc40a5815f0026)) (q (w 0x41401586050c1a 0x15c203809a8063 0x19043218f0f0bba 0x8ac0358241016e) (w 0x1ccc39f806d0206 0x15e026811d022e 0x174c37480231359 0x45c08e805705be)))) (q (q (q (w 0x2df401b40578eae 0x20cc410828b006f 0xe8c1ee81ee80ef 0x5c03b84c70a56) (w 0xdc41140778a12 0xea201bc8331042 0x131c3bc890905e6 0x1dc01b846d0036)) (q (w 0x15c0a580510a12 0x1da43d387af0062 0xac043876f0eda 0x20200dc105004e) (w 0x8ac033811b0096 0x10c29081248063 0x94c3b489a70087 0x4c6a682df053e))) (q (w 0x1d44398803100d2 0x9c01582b10e82 0x36c06780df020a 0x52c03440318036) (w 0x414013802b0062 0x18c01b01be 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,17114521721),(4,598069),(5,17114497145),(6,4888593066782683864507736731852821),(7,9335137995816191041589),(8,16980287694),(9,589329277929509959468638076944),(10,314470926044068877714976038956),(11,983093),(12,54172004156271720790790975113199681568),(13,11602052046341595040708023737329390464090820149268),(14,1134976383652405334),(15,1134998373884960873),(19,11602052046341595040708027062391930267129977618476),(20,262470492258846274375459053589),(21,1035896090862026780),(22,32439150026772),(23,8892371098751414640776),(24,21741253121416119091268179565333583133991382663212),(25,1008874494372872279),(26,132506520821961),(27,571995398108014184954834698268),(28,69277353426974),(29,76170849986357324881641596),(30,68723033874452),(31,9335133488910176788501),(32,36573806527532011868184583),(33,36266653954225249792871127699920999922793590087684),(38,2147647495),(39,4764893191),(41,1148557009576927463),(42,628946084029577262529404018834),(44,1135034108012863593),(45,9335137992516717584560),(46,9335065929419147616277),(47,72846045340648159404884021),(48,1144053402029424668),(49,5756032738070781927452),(54,688374454119930255814856704016),(55,1035897191648772182),(57,13490004103),(58,16980230301),(60,13490004101),(61,13490069641),(65,69277353426977),(66,1008875593884500054),(67,3959857172),(68,139649050722388),(69,1139534415144861724),(70,17114325164),(72,68177841807427),(73,633902076238726159125127102590),(74,139102516093015),(78,688326097714452092431118819346),(79,69277353599062),(81,69277353427011),(85,139094664052766),(86,1008876143908749365),(88,123703179010133),(92,126452360855649),(93,69826572435503),(94,55531041890309),(96,14295875741),(98,94295812869173341181542888665485769701728758960209940),(99,38085775508340685484597301),(102,13490077833),(104,123709488226505),(105,123709352558620),(106,1040449725718405317),(108,38388006967747942606889026),(110,46732801024005),(112,138548935098421),(113,52),(114,508960089508675615),(115,117656267792470),(116,4685981958661636341798),(117,68177841971287),(118,8523368657785120694408),(120,21103644623547586844193606603924185097),(122,2292174748450198781169744453091332),(130,58278545891357),(131,3689731656997677563924),(148,9408979020804251197601),(150,1085494518219399334),(151,1892519),(152,272378849014390140124105392172),(153,876630),(154,9335137994716412035158),(157,1035945570361876582),(158,7896165816038547464220),(159,116551789559829),(161,527409609454731948911053152276),(164,138546787393623),(168,6510051376),(174,1144053407936053374),(178,1824004582758465540),(179,29140413759493),(182,4169441595550878572575),(188,123709689569481),(198,314473646348532921974772826128),(199,544997684231725141),(204,572014334193311791),(205,32039707442613906347302944),(206,1135030815450693660),(215,563012082808430652),(216,8892335065005653803141),(217,16644776003),(220,140200551743609),(231,38085074311363110877102110),(242,15503999174),(244,8389484597),(245,138552828133500),(250,139102583947294),(253,172883881487317051625025712916627483803678),(263,8389091381),(264,4169432590548365320228),(266,3173222822933810118686),(268,14631420108),(269,596754807009672456643341221984),(275,1013428127147917342),(279,144293848082430040318774219244415500754948),(281,90553272473318817192447575832146821753778794091773983),(284,16980385998),(295,8523359642333554999349),(302,9798992004),(306,1139528367763800092),(307,8302016736648811298949),(308,32039670490568516130037780),(310,96768164659336),(311,311998672742772285979383660574),(320,1139477233024032821),(325,1139528367764086880),(327,15504023750),(330,14352138904777051815980),(331,69219268282666969377185813),(333,127008962683013),(336,138546988941409),(344,14905541230839514701856),(346,8486511197329034125408),(351,9445881507353623863456),(352,139103590695085),(356,138546988941399),(370,67625804152854),(387,963886876879142965),(398,68727060668476),(403,12027664488512367419398),(416,1026937276964839556),(430,8301998720048258031644),(466,16912449569),(468,46733271146516),(502,123709488275657),(528,8523409190181431484552),(567,1144032512986611838),(573,8389042205),(579,4169459613798752862253),(590,3557138461),(604,68723033874464),(616,85770430586908),(662,468430992873914404),(686,1139533865389334624),(718,1139536064412590180),(719,69827377405983),(739,1819524075560099884),(744,8523726907),(752,139103723774005),(756,8389042196),(778,1751958533391613983),(787,5704736821),(792,131955691208861),(821,127008761258119),(865,963887424017506357),(919,1751958533056086060),(920,1823994134176776196),(921,3318039),(923,9663840264),(927,3318025),(930,468430992672219143),(932,25994340227052891329839108),(936,3318043),(946,1769972931565568044),(948,1783483730447679532),(950,1819512527466643500),(965,3318085),(968,3252551),(969,3318087),(1004,54429382639636),(1051,18611342091828325623268568281328533508),(1063,139102516789344),(1104,29140279623709),(1117,69822545387549),(1156,508963938873499696),(1163,6510067760),(1200,1139480532833984596),(1209,68727664902197),(1233,130857387475110),(1241,29140413816852),(1247,8523849781),(1248,7583793169),(1259,62126567981073),(1277,8322211925),(1289,9002984003701568995476),(1295,68723033899040),(1304,5704671252),(1327,8389304373),(1334,4612172464368527114300),(1335,10804690952),(1342,135251070722077),(1348,139103321096220),(1350,14966071328),(1361,9224480056518695886995),(1366,9372026978707803414633),(1369,468430992873742368),(1375,118761685827731),(1383,3557064723),(1407,544992186539229222),(1433,9445746393866841956372),(1446,1080933736537448515),(1470,1040453574143418569),(1484,3837386691975785865248),(1490,468430992873545735),(1496,68723436421151),(1500,1040449725718405270),(1507,26391433445407),(1531,29140346839060),(1566,69826371133471),(1573,8523620383),(1578,807170154911494033511581073480),(1581,8389353532),(1606,6510272543),(1636,5704802357),(1640,53329870954518),(1643,14227628085),(1645,1148544913740783817),(1648,5839020054),(1650,10847153946333888954374),(1655,9076770979996205965462),(1656,1148557009375518910),(1702,8523317279),(1762,1040455223679312073),(1765,6107619359),(1770,5838725128),(1777,21763099804354644795244548),(1778,3910970977696532979718),(1791,5838725140),(1792,55528894382125),(1806,309519165997544756919495245870),(1815,68725986803765),(1817,8523218975),(1826,55528894341140),(1854,8892344072204908544196),(1862,1139534414205222940),(1863,1139520663330553884),(1878,76775866424604137023193254),(1896,1819512527668027438),(1900,47832312832029),(1906,54981420294173),(1920,29140078297108),(1921,572024230469156911),(1925,572019282331631663),(1927,10773348928149528936452),(1939,15301640225),(1953,68726724927508),(1970,62128917037073),(1981,1085494517682479270),(1982,3874271165776117669908),(1986,8855464099249048592480),(2036,1157564208629399648),(2044,8449622212786611429512),(2046,123151745474580),(2051,6510067772),(2064,21441953300487),(2084,11953981098307493601284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2510005 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xdc41083f9109d 0x10c37640379066 0x18142e8803705be 0x10c0a580368087) (w 0x1db43b487510e62 0x33c01886050ba2 0xac00d80df01b6 0x1b200dc105004e)) (q (w 0x1ccc39f81cf1eca 0x23ca013c1630eda 0x222018c91d000a 0x159c13682c1011a) (w 0xb5448b82210062 0x1f642be823d04ee 0x3d4011802504b2 0x3dc032802702da))) (q (q (w 0x58c08b811d009a 0x5c04386ab025e 0x73c4eb806c804f 0xde3b687330e7e) (w 0x159c75682c10371 0x4c0188277043a 0x9643ec857d047a 0x3d4011806b004a)) (q (w 0x47402680f7006e 0x1aac0978635022e 0x5c0378027010e 0x5c00d801d0106) (w 0x2c00282648027 0x29f400980df00c2 0x1bc00e812f0d56 0x7ea009c0170036)))) (q (q (q (w 0x190c4848f03122e 0x183c05d82dd1c66 0x2f1a00dc2251e16 0x89400d80390296) (w 0x4e00b80090026 0x208200dca8d16f9 0x6e40f801b042a 0x58c62580b91046)) (q (w 0x19403d87368047 0xfc6e281790842 0x235449d88fb1216 0x9e0a58268804b) (w 0x13ac46480df103e 0x33201bc8d9119a 0x2094256802f157e 0x4b403a404386be))) (q (q (w 0x88402d8803025e 0xea021c0431c66 0xfb4017812f00e6 0x41401b8043121e) (w 0x13cc4784025804a 0xac01288ff1002 0x4c00481050046 0x23ec002893c8047)) (q (w 0x4b403a8812806f 0x14354812f14fa 0x401a01dc01700de 0x2c67882d50d86) (w 0x5c037803b1202 0x24c0328a6e8077 0x1400688db005e 0x5c00e8fe900be))))) (q (q (q (q (w 0x2c09482be801b 0x3fa400688cb1202 0x7401b803b00be 0x2400b802300de) (w 0x227a006c1330026 0x2afc66480cd01da 0x6cc44d88a306be 0x4e00b86af115e)) (q (w 0x4c08280b90055 0xa3c47040238012 0x20840b18214805f 0x58c625801a806f) (w 0x6e01180090026 0x4c46c81051d1d 0x3e1455f80548077 0xd7c00283ed0952))) (q (q (w 0x1d4c14a82fc8087 0x1c45188f0f0456 0x47439f804501ba 0x189c06f82b1022e) (w 0x12c1478f268097 0x18d42de8043005e 0x86a025c01706be 0x2df4254804301aa)) (q (w 0x9a021c35f07da 0x20bc474890b007e 0x3442778218804f 0x13646f803f9b8a) (w 0x3df201fc03f1205 0x8bc3a48acf016e 0x37c08b811d008a 0xd02022c0bd0c4e)))) (q (q (q (w 0x371473e84ef04ce 0x1140a58825095a 0x9c026800f007e 0x10c1af80090026) (w 0xec0258059002e 0x4c00680230036 0x3e09980170012 0x2df425481b108dd)) (q (w 0x11200dc35f1772 0xc400d88ef02c6 0x4c006828f155a 0x1446d835f013e) (w 0x5c007806f0012 0x1fb40af811c8037 0x5e4210806500f6 0x6c488805d1b8a))) (q (q (w 0x3c037801d11b6 0x3e0048017000a 0x414045401b81ce 0x23c400488f70026) (w 0x6e00788ff0036 0xa6c3358aa304b9 0x23ec2de80310ace 0x1a4c36086a300a6)) (q (w 0x23fc00d89010016 0x3400788f51196 0x3600480170026 0xd42b38cdb0c61) (w 0x4bc7bd80c0801f 0x52427680328037 0xa040f58105027a 0x3423b80eb0122)))))) (q (q (q (q (q (w 0x13e4403400d802e 0x8e06f80d711c6 0xaac24e81510055 0x8e492802317ee) (w 0x236c1558d4d103d 0x240068017000a 0x46403280ec804f 0xae5dc80f70952)) (q (w 0xac06580d51425 0xba015c4a90d26 0xaac0118e450752 0xac1558d4d027e) (w 0x34011802706be 0x3b403c846e8057 0x3c02017cbb90952 0x52c01788ef01be))) (q (q (w 0x11dc013802b0072 0x340118017000a 0x20cc61e8024804f 0x246c2b08605090e) (w 0xa3c0f2801f1346 0x236400e835f025e 0x11dc0098023004e 0x340e380170012)) (q (w 0xaac6a688228027 0x13ac47840238bc2 0x8a400b800b02a2 0x23467888fb0556) (w 0x7742f080231202 0x5c009813b001a 0x6041088e008047 0x3c00d891b1276)))) (q (q (q (w 0x250c097801f01c2 0x8c47f81eb0592 0x34009813b049e 0x1342006c0170012) (w 0x33bc008401389f2 0x12a42288cd101ee 0x3ac09940118d5a 0x158c5cc8018803f)) (q (w 0x8e08280128033 0x8c44d80110025 0x4600b8009003e 0x4466b8c4b006d) (w 0x66c477401188ee 0x28c082881309f2 0x11dc002801f0022 0x460b180170012))) (q (q (w 0x4e00b809501cd 0x440098c4b03e9 0x8e07588f68027 0x8c08284f90279) (w 0x2c0ae4025802e 0x2544518024804f 0x5c0088013004e 0x13c0208afe8023)) (q (w 0x44a009c01701be 0x1ccc37280f1013a 0x6642e3818d0262 0x19843328241002a) (w 0x22ec01688a105f2 0xab40ab849d1366 0x8b200ac13301ae 0x1ac16f8e3301d2))))) (q (q (q (q (w 0xc08b811d0206 0x184419340258002 0x1994015c13119ca 0x940a5810302ce) (w 0x1ccc00180011bca 0x1dcc3ae876d0f26 0x609980870eca 0x13c3a290210b35)) (q (w 0x199412087310007 0x1cbc3a980011e1e 0x604381330eda 0xc3a48de30231) (w 0x96c332824102fe 0xaac719815f04ae 0x60008bf71e02 0x1d743b687930055))) (q (q (w 0x11dc00040038eca 0x233414b8902804b 0x11dc00a80251512 0x4640238afe804b) (w 0x39140018ba5009e 0x5c23b8133010e 0x41242bd402b8ac6 0x3b44129878b0a5a)) (q (w 0x3534055402d8ac6 0x9401580db005a 0x3400884770266 0x1e443d540258012) (w 0x165c1f08c550a56 0x1bb4719865d0d7a 0x184c0cc82dd0dd2 0x4c72280028057)))) (q (q (q (w 0x631380010ac6 0x4cc015802501be 0x34004801108ee 0x157400a8a888007) (w 0x5600b8961002e 0x606f802b0001 0x8c2ae80150162 0x3400880170006)) (q (w 0x7c08240038012 0xad446f4015802e 0x7c00a8a88803f 0x5c00180110b26) (w 0x37c0834015801a 0x1c6c5998238803f 0x52c4128e8d105e 0x37c0998105003e))) (q (q (w 0x240088477002a 0x5c00185b70b66 0x4d447d4015801a 0x3b94279835c8047) (w 0x15742ce8023012a 0xc2d985b7002a 0xe0068011002e 0x229c45183ed113d)) (q (w 0x5c048889b1992 0x240088003002b 0x24441f688ee8007 0x9a011c00511b6) (w 0x8e00b80230516 0x4c55981650ed9 0x7c78085b3017a 0x27ec04f80150106))))))) (q (q (q (q (q (w 0x8c06f8017010e 0x3400480110006 0x20ca008c2a10007 0x23641f688ff1db2) (w 0x23b4487819d121e 0x4e00180110012 0x42d983a5003d 0x5c4fd89311182)) (q (w 0x2400680110026 0x52400e40018006 0x3600b80030002 0x3448781050339) (w 0x250c00589311182 0x600b80030002 0x1446d4003937e 0x14400400d9196))) (q (q (w 0xc01c40119026 0xbc4774013802e 0x3940144005800a 0x16f45368f4318b6) (w 0x23ec018831d0bb6 0xc1c480801b001e 0x58c52f8013000a 0x27c0068011055e)) (q (w 0x423d800900de 0x23ba002c003002e 0x3234137400b8016 0x7a40a884b9040e) (w 0x3615781631c5e 0xe0008003000a 0x1600b85b70465 0x1406385b30031)))) (q (q (q (w 0x1db43b287930eba 0x26fc051820f039e 0x7a40a884b9040e 0x2415781631c5e) (w 0xe00b80030002 0x400189bf0019 0x1611388228007 0xb942928e1d12e5)) (q (w 0x1c40038049090a 0xbe411286150e72 0x372c0108a1f0972 0x52c5d88dff01fe) (w 0xabc4e081e91baa 0x2c4069800a800f 0x50a006c007002e 0x2c006812701ae))) (q (q (w 0x26fc41280170162 0x2d3406c400d800e 0x5c2db863503d2 0x201403d8ff8801f) (w 0x4e0d784ed00c6 0x21c01e80c504ad 0x16dc0f482af1e86 0x4c40f4015802e)) (q (w 0x2c00a882501ae 0x342db818f001e 0x1e00382af002e 0x3fc25c8ce1106d) (w 0x7a4157814b1762 0x34c006c0cf01b6 0x5c058800b01ae 0x34412400f8bd2))))) (q (q (w 0xc00389bf001e 0x3c7fe80090002 0xc0048007137e 0x1440f40078002) (w 0x1c00080090b3e 0x13b4005400581be 0x1c00b80050022 0x212002c0d701be)) (w 0x400b8005015a 0x2001c0070006 0x7180030bd2 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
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
  intro h12 h20 h27 h28 h32 h44 h58 h59 h64 h79 h91 h92 h110 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u96 := (R u32 Z1606 32)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2510005 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3951,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1128,Z2016,Z2803⟩,⟨⟨(R Z272 u5 5),Z4037,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R u92 (R Z1446 u76 76) 92) u96 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨⟨(R u12 Z521 12),Z4132,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1659,(R u110 Z2378 110),Z3259⟩,⟨Z901,(R (R Z1839 u44 44) u164 164),Z2574,Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3970 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1182,Z2042,Z2841⟩,⟨⟨Z401,Z4082,Z401,Z401⟩,(R u32 Z1503 32),Z2220,(R u121 Z3028 121)⟩,⟨⟨(R Z640 u5 5),Z4149,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1732,Z2398,(R Z3314 u96 96)⟩,⟨Z955,(R Z1870 u116 116),Z2632,Z3689⟩⟩,⟨⟨⟨Z88,Z3991,Z88,Z88⟩,(R u57 Z1245 57),Z2058,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z443 65),Z4099,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1532,(R Z2274 u76 76),(R u121 Z3132 121)⟩,⟨⟨(R u12 Z778 12),Z4166,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1763,(R Z2432 u79 79),Z3378⟩,⟨(R Z1038 u116 116),(R u37 Z1906 37),Z2661,Z3821⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4017 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1339,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,Z1569,(R u110 Z2359 110),Z3211⟩,⟨(R u12 Z795 12),Z1800,Z2488,Z3505⟩,⟨(R u21 Z1078 21),(R u37 Z1969 37),Z2767,Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3955,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1133 21),Z2022,Z2812⟩,⟨⟨(R Z298 u69 69),Z4041,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1456 21),Z2198,(R u121 Z2945 121)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4136,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R u37 (R u1 Z1678 1) 37),Z2382,Z3263⟩,⟨Z921,Z1845,(R Z2589 u116 116),Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3974 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1197 32),Z2046,Z2851⟩,⟨⟨Z405,Z4086,Z405,Z405⟩,Z1510,Z2251,(R u121 Z3039 121)⟩,⟨⟨Z699,Z4154,Z699,Z699⟩,Z1749,Z2402,Z3319⟩,⟨(R u91 Z970 91),(R u37 Z1880 37),(R Z2642 u116 116),Z3752⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3996,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 (R u91 Z1274 91) 121),(R u57 Z2070 57),Z2888⟩,⟨⟨Z455,Z4103,Z455,Z455⟩,Z1544,(R u37 Z2291 37),(R u121 Z3144 121)⟩,⟨(R u12 Z782 12),Z1773,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3427⟩,⟨(R u21 Z1050 21),(R u101 Z1932 101),(R u37 (R u21 Z2710 21) 37),Z3866⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4023 u20 20),(R u12 Z150 12),(R u12 Z150 12)⟩,(R u92 (R u91 Z1372 91) 92),(R u110 Z2144 110),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z492,Z4120,Z492,Z492⟩,(R u91 Z1597 91),(R u110 Z2366 110),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z1810,Z2537,Z3521⟩,⟨(R u21 Z1083 21),(R u37 Z1974 37),Z2776,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3959,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1156 85),Z2027,Z2823⟩,⟨⟨Z336,Z4045,Z336,Z336⟩,(R u85 Z1482 85),Z2204,(R u121 Z2977 121)⟩,⟨⟨(R u12 Z576 12),Z4140,(R u12 Z576 12),(R u12 Z576 12)⟩,(R u101 (R u65 Z1704 65) 101),Z2387,Z3295⟩,⟨Z925,Z1851,(R Z2593 u116 116),Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3978 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1215,Z2050,Z2856⟩,⟨⟨(R u1 Z414 1),Z4090,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u32 Z1514 32),Z2257,(R u92 Z3097 92)⟩,⟨⟨Z731,Z4158,Z731,Z731⟩,Z1753,Z2409,Z3325⟩,⟨(R u91 Z982 91),(R u101 Z1891 101),Z2648,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1294,(R u121 Z2093 121),(R Z2906 u116 116)⟩,⟨⟨(R u12 Z463 12),Z4107,(R u12 Z463 12),(R u12 Z463 12)⟩,(R Z1549 u96 96),(R u110 (R u101 Z2310 101) 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z786,Z1785,(R u110 Z2472 110),Z3447⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),(R u101 (R u85 Z2736 85) 101),Z3899⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4027 u20 20),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u91 Z1379 91),Z2158,(R u121 Z2933 121)⟩,⟨⟨Z504,Z4124,Z504,Z504⟩,(R u32 Z1614 32),(R u110 Z2370 110),Z3242⟩,⟨(R u21 (R u1 Z847 1) 21),Z1815,Z2551,Z3545⟩,⟨(R u85 Z1104 85),(R u101 Z1987 101),Z2791,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3964 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1167 85),Z2031,Z2837⟩,⟨⟨(R Z378 u136 136),Z4049,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u85 Z1493 85),Z2214,(R u121 Z2981 121)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4144,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,Z1726,Z2391,Z3302⟩,⟨Z930,Z1866,(R (R Z2616 u59 59) u179 179),Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3982 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1227,Z2054,Z2863⟩,⟨⟨(R Z429 u137 137),Z4095,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1518,Z2266,(R u57 Z3111 57)⟩,⟨⟨(R Z745 u143 143),Z4162,(R Z745 u143 143),(R Z745 u143 143)⟩,Z1758,Z2416,Z3351⟩,⟨(R u92 Z1023 92),(R u101 Z1898 101),Z2653,Z3810⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4012,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2106 121),(R Z2910 u116 116)⟩,⟨⟨(R u12 Z472 12),Z4112,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u32 Z1557 32),(R u101 Z2320 101),(R u110 Z3187 110)⟩,⟨(R u12 Z790 12),Z1796,(R u110 Z2476 110),Z3495⟩,⟨(R u85 Z1066 85),Z1958,Z2753,Z3905⟩⟩,⟨⟨⟨Z183,(R Z4031 u20 20),Z183,Z183⟩,(R u92 (R u91 Z1422 91) 92),Z2181,(R u121 Z2937 121)⟩,⟨⟨(R u12 Z513 12),Z4128,(R u12 Z513 12),(R u12 Z513 12)⟩,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u110 Z2374 110),Z3251⟩,⟨(R u85 (R u65 Z873 65) 85),Z1821,(R (R Z2562 u58 58) u178 178),Z3560⟩,⟨(R u85 Z1108 85),(R u101 Z1998 101),Z2795,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3952,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,Z2017,Z2804⟩,⟨⟨Z284,Z4038,Z284,Z284⟩,Z1447,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨⟨(R Z538 u27 27),Z4133,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u37 (R u1 Z1666 1) 37),(R u110 Z2379 110),Z3260⟩,⟨Z903,(R (R Z1842 u44 44) u164 164),Z2577,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3971 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1190 32),Z2043,Z2842⟩,⟨⟨Z402,Z4083,Z402,Z402⟩,(R u32 Z1504 32),Z2221,(R u121 Z3036 121)⟩,⟨⟨(R Z642 u5 5),Z4150,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1734,Z2399,(R Z3316 u96 96)⟩,⟨(R (R Z957 u20 20) u27 27),(R u37 Z1873 37),Z2636,Z3690⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3992,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1256 u27 27),Z2061,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z446 65),Z4100,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1533,(R Z2275 u76 76),(R u121 Z3137 121)⟩,⟨⟨Z779,Z4167,Z779,Z779⟩,Z1765,Z2435,Z3388⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),Z2664,Z3823⟩⟩,⟨⟨⟨Z139,(R Z4020 u20 20),Z139,Z139⟩,(R u92 (R u91 Z1368 91) 92),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨Z479,Z4117,Z479,Z479⟩,Z1573,(R u110 Z2361 110),Z3226⟩,⟨(R u32 (R u12 Z796 12) 32),Z1801,(R u57 Z2490 57),Z3506⟩,⟨(R u21 Z1079 21),(R u37 Z1970 37),Z2768,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3956,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1140 21),Z2023,Z2813⟩,⟨⟨Z305,Z4042,Z305,Z305⟩,(R u21 Z1458 21),Z2200,(R u121 Z2973 121)⟩,⟨⟨(R u12 Z566 12),Z4137,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u101 (R u65 Z1692 65) 101),Z2383,Z3291⟩,⟨Z922,Z1846,(R Z2590 u116 116),Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3975 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1202 32),Z2047,Z2852⟩,⟨⟨Z406,Z4087,Z406,Z406⟩,(R u32 Z1511 32),Z2252,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u110 Z706 110),Z4155,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1750,Z2404,Z3321⟩,⟨(R u91 Z971 91),(R u37 (R Z1888 u5 5) 37),(R Z2644 u116 116),Z3753⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3998,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u121 (R u91 Z1277 91) 121),(R u57 Z2074 57),Z2899⟩,⟨⟨Z459,Z4104,Z459,Z459⟩,Z1545,(R (R Z2299 u46 46) u173 173),(R u121 Z3150 121)⟩,⟨(R u32 (R u12 Z783 12) 32),Z1774,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3428⟩,⟨(R u21 Z1052 21),(R u110 (R u101 Z1933 101) 110),(R u37 (R u21 Z2716 21) 37),Z3868⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4024 u20 20),(R u12 Z152 12),(R u12 Z152 12)⟩,(R u92 (R u91 Z1373 91) 92),Z2152,(R u121 Z2930 121)⟩,⟨⟨Z495,Z4121,Z495,Z495⟩,(R (R Z1603 u79 79) u96 96),(R u110 Z2367 110),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),Z1811,Z2541,Z3522⟩,⟨(R u21 Z1084 21),(R Z1983 u167 167),Z2777,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1157 85),Z2028,Z2824⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4046,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1487 85),Z2205,(R u121 Z2978 121)⟩,⟨⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z4141,(R (R (R u12 Z586 12) u28 28) u140 140),(R (R (R u12 Z586 12) u28 28) u140 140)⟩,Z1712,Z2388,Z3296⟩,⟨Z926,Z1853,Z2594,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3979 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1218,Z2051,Z2858⟩,⟨⟨(R u1 Z417 1),Z4091,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1515 32),Z2260,(R Z3099 u116 116)⟩,⟨⟨Z734,Z4159,Z734,Z734⟩,Z1754,Z2411,Z3326⟩,⟨Z985,(R u101 Z1894 101),Z2649,Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4007,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1305,(R u121 Z2096 121),(R Z2907 u116 116)⟩,⟨⟨Z469,Z4108,Z469,Z469⟩,(R Z1552 u96 96),(R u110 (R u101 Z2311 101) 110),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u32 Z787 32),Z1787,(R u110 Z2473 110),Z3488⟩,⟨(R u85 Z1061 85),(R u101 Z1938 101),(R u101 (R u85 Z2742 85) 101),(R Z3900 u20 20)⟩⟩,⟨⟨⟨Z177,(R Z4028 u20 20),Z177,Z177⟩,(R u91 Z1381 91),(R u110 Z2160 110),(R u121 Z2934 121)⟩,⟨⟨Z505,Z4125,Z505,Z505⟩,(R u32 Z1620 32),(R u110 Z2371 110),Z3245⟩,⟨(R u21 (R u1 Z849 1) 21),Z1817,Z2553,Z3546⟩,⟨(R u85 Z1105 85),(R u101 Z1995 101),Z2792,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3967 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1168 85),Z2033,Z2838⟩,⟨⟨(R Z379 u136 136),Z4079,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1496,Z2217,(R u121 Z2982 121)⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z4146,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,Z1727,Z2392,Z3304⟩,⟨Z932,(R Z1867 u116 116),(R (R Z2618 u59 59) u179 179),Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1230 u96 96),Z2055,Z2869⟩,⟨⟨(R u65 Z434 65),Z4096,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1519,(R Z2271 u76 76),(R u57 Z3112 57)⟩,⟨⟨(R Z746 u143 143),Z4163,(R Z746 u143 143),(R Z746 u143 143)⟩,Z1760,Z2420,Z3352⟩,⟨(R u92 Z1026 92),(R u101 Z1901 101),Z2655,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4013,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R Z2911 u116 116)⟩,⟨⟨(R u12 Z473 12),Z4113,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u32 Z1561 32),(R u101 Z2322 101),Z3193⟩,⟨Z792,Z1797,(R u110 Z2477 110),Z3496⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),Z2764,Z3906⟩⟩,⟨⟨⟨Z186,(R Z4032 u20 20),Z186,Z186⟩,(R u92 (R u91 Z1424 91) 92),Z2183,(R u121 Z2938 121)⟩,⟨⟨(R u12 Z516 12),Z4129,(R u12 Z516 12),(R u12 Z516 12)⟩,(R (R (R u32 Z1630 32) u64 64) u160 160),(R u110 Z2375 110),Z3252⟩,⟨(R u85 (R u65 Z875 65) 85),Z1822,(R (R Z2563 u58 58) u178 178),Z3598⟩,⟨(R u85 Z1109 85),(R u101 Z2000 101),Z2796,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3953,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1130 21),Z2019,Z2806⟩,⟨⟨Z287,Z4039,Z287,Z287⟩,(R u21 Z1449 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨⟨(R u91 Z554 91),Z4134,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u37 (R u1 Z1672 1) 37),(R u110 Z2380 110),Z3261⟩,⟨(R Z904 u20 20),(R (R Z1843 u44 44) u164 164),Z2586,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3972 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1191 32),Z2044,Z2849⟩,⟨⟨Z403,Z4084,Z403,Z403⟩,Z1506,Z2222,(R u121 Z3037 121)⟩,⟨⟨(R Z643 u5 5),Z4152,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1735,Z2400,Z3317⟩,⟨(R u91 Z967 91),(R u37 Z1875 37),Z2639,Z3694⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3994,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u121 (R u91 Z1265 91) 121),Z2064,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u65 Z447 65),Z4101,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1536,Z2276,(R u121 Z3138 121)⟩,⟨(R u32 Z780 32),Z1770,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3417⟩,⟨(R u21 Z1046 21),(R u37 Z1911 37),(R Z2670 u20 20),Z3825⟩⟩,⟨⟨⟨Z141,(R Z4021 u20 20),Z141,Z141⟩,(R u92 (R u91 Z1369 91) 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z484,Z4118,Z484,Z484⟩,(R Z1579 u27 27),(R u110 Z2362 110),Z3231⟩,⟨(R u32 Z797 32),Z1808,Z2511,Z3517⟩,⟨(R u21 Z1080 21),(R u37 Z1971 37),Z2770,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3957,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1142 21),Z2025,Z2814⟩,⟨⟨(R Z323 u5 5),Z4043,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1470 u157 157),Z2201,(R u121 Z2974 121)⟩,⟨⟨(R u12 Z567 12),Z4138,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u101 (R u65 Z1698 65) 101),Z2385,Z3292⟩,⟨Z923,Z1848,(R Z2591 u116 116),Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3976 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1205 u20 20),Z2048,Z2853⟩,⟨⟨(R u1 Z408 1),Z4088,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1512 32),Z2254,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z718,Z4156,Z718,Z718⟩,Z1751,Z2406,Z3322⟩,⟨Z972,(R u101 Z1889 101),(R Z2645 u116 116),Z3756⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4000,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u121 Z1280 121),(R u57 Z2076 57),Z2900⟩,⟨⟨(R u12 Z460 12),Z4105,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1546,(R u110 (R u101 Z2304 101) 110),Z3155⟩,⟨(R u12 Z784 12),Z1775,(R u110 Z2462 110),Z3443⟩,⟨(R u21 Z1057 21),(R u101 Z1934 101),(R u37 (R u21 Z2719 21) 37),Z3896⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4025 u20 20),(R u12 Z156 12),(R u12 Z156 12)⟩,(R u92 (R u91 Z1375 91) 92),(R u110 Z2154 110),(R u121 Z2931 121)⟩,⟨⟨Z502,Z4122,Z502,Z502⟩,(R u32 Z1608 32),(R u110 Z2368 110),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1813,Z2544,Z3524⟩,⟨(R u21 Z1085 21),(R u101 Z1985 101),Z2778,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3962 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1158 85),Z2029,Z2829⟩,⟨⟨Z372,Z4047,Z372,Z372⟩,(R u85 Z1488 85),Z2209,(R u121 Z2979 121)⟩,⟨⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z4142,(R (R (R u12 Z587 12) u44 44) u140 140),(R (R (R u12 Z587 12) u44 44) u140 140)⟩,Z1723,Z2389,Z3298⟩,⟨Z927,Z1855,Z2600,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3980 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1220,Z2052,Z2859⟩,⟨⟨(R u1 Z420 1),Z4092,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1516 32),Z2261,Z3105⟩,⟨⟨Z741,Z4160,Z741,Z741⟩,Z1755,Z2413,Z3327⟩,⟨(R u92 Z1017 92),(R u101 Z1895 101),Z2650,Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4008,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2100 121),(R Z2908 u116 116)⟩,⟨⟨(R u12 Z470 12),Z4110,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1553,(R u101 Z2313 101),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u12 Z788 12),Z1788,(R u110 Z2474 110),Z3489⟩,⟨(R u85 Z1062 85),(R u110 (R u101 Z1939 101) 110),(R u101 (R u85 Z2745 85) 101),Z3901⟩⟩,⟨⟨⟨Z179,(R Z4029 u20 20),Z179,Z179⟩,(R u91 Z1384 91),Z2167,(R u121 Z2935 121)⟩,⟨⟨(R Z506 u76 76),Z4126,(R Z506 u76 76),(R Z506 u76 76)⟩,(R (R u32 (R Z1627 u28 28) 32) u160 160),(R u110 Z2372 110),Z3246⟩,⟨(R u85 (R u65 Z862 65) 85),Z1818,Z2557,Z3547⟩,⟨(R u85 Z1106 85),(R u101 Z1996 101),Z2793,(R Z3943 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3968 u79 79),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1170 85),Z2034,Z2839⟩,⟨⟨Z396,Z4080,Z396,Z396⟩,Z1500,Z2218,(R u121 Z3026 121)⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z4147,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,Z1728,Z2394,Z3307⟩,⟨Z934,(R Z1868 u116 116),(R (R Z2619 u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3984,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,Z2056,Z2875⟩,⟨⟨(R u65 Z440 65),Z4097,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1520,(R Z2272 u76 76),(R u57 Z3117 57)⟩,⟨⟨(R Z749 u143 143),Z4164,(R Z749 u143 143),(R Z749 u143 143)⟩,Z1761,Z2425,Z3353⟩,⟨Z1027,(R u101 (R Z1904 u69 69) 101),Z2658,Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4014,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1325 92),Z2112,(R u57 Z2923 57)⟩,⟨⟨(R u12 Z474 12),Z4114,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u32 Z1562 32),(R u110 Z2356 110),(R u110 Z3198 110)⟩,⟨(R u32 Z793 32),Z1798,Z2478,Z3500⟩,⟨Z1076,(R u37 Z1960 37),Z2765,Z3907⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4033 u20 20),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u92 (R u91 Z1429 91) 92),Z2188,(R u121 Z2939 121)⟩,⟨⟨(R u12 Z517 12),Z4130,(R u12 Z517 12),(R u12 Z517 12)⟩,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u110 Z2376 110),Z3257⟩,⟨Z883,Z1825,(R (R Z2565 u58 58) u178 178),Z3602⟩,⟨(R u85 Z1111 85),Z2009,Z2797,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3954,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1131 21),Z2021,Z2811⟩,⟨⟨Z288,Z4040,Z288,Z288⟩,(R u21 Z1452 21),Z2197,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z558 91),Z4135,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u37 (R u1 Z1677 1) 37),(R u110 Z2381 110),Z3262⟩,⟨(R Z906 u20 20),(R (R Z1844 u44 44) u164 164),(R Z2588 u116 116),Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3973 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1196 32),Z2045,Z2850⟩,⟨⟨Z404,Z4085,Z404,Z404⟩,Z1507,Z2250,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z671,Z4153,Z671,Z671⟩,Z1737,Z2401,Z3318⟩,⟨Z969,(R u37 Z1878 37),(R Z2641 u116 116),Z3696⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3995,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u121 Z1271 121),(R u57 Z2067 57),Z2887⟩,⟨⟨(R u65 Z450 65),Z4102,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1543,(R u37 Z2287 37),(R u121 Z3143 121)⟩,⟨Z781,Z1771,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3424⟩,⟨(R u21 Z1048 21),(R (R Z1931 u46 46) u166 166),Z2700,Z3854⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4022 u20 20),(R u12 Z146 12),(R u12 Z146 12)⟩,(R u92 (R u91 Z1370 91) 92),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨Z491,Z4119,Z491,Z491⟩,(R u91 Z1592 91),(R u110 Z2365 110),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z818,Z1809,(R u121 Z2516 121),Z3519⟩,⟨(R u21 Z1081 21),(R u37 Z1972 37),Z2771,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3958,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1144 21),Z2026,Z2815⟩,⟨⟨Z333,Z4044,Z333,Z333⟩,(R u85 Z1475 85),Z2203,(R u121 Z2975 121)⟩,⟨⟨(R u12 Z570 12),Z4139,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u101 (R u65 Z1703 65) 101),Z2386,Z3293⟩,⟨Z924,Z1849,Z2592,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3977 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1214,Z2049,Z2855⟩,⟨⟨(R u1 Z411 1),Z4089,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1513 32),Z2255,Z3052⟩,⟨⟨Z730,Z4157,Z730,Z730⟩,Z1752,Z2408,Z3323⟩,⟨(R u91 Z980 91),(R u101 Z1890 101),Z2646,Z3757⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4002,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1288,(R u57 Z2080 57),Z2901⟩,⟨⟨(R u12 Z462 12),Z4106,(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1547 u96 96),(R u110 (R u101 Z2307 101) 110),Z3158⟩,⟨(R u32 Z785 32),Z1782,(R u110 Z2465 110),Z3445⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u110 (R u101 Z1936 101) 110),(R u37 (R u21 Z2720 21) 37),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4026 u20 20),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u92 (R u91 Z1376 91) 92),(R u110 Z2156 110),(R u121 Z2932 121)⟩,⟨⟨Z503,Z4123,Z503,Z503⟩,(R u32 Z1609 32),(R u110 Z2369 110),Z3239⟩,⟨(R u21 (R u1 Z842 1) 21),Z1814,Z2548,Z3525⟩,⟨(R u85 Z1103 85),(R u101 Z1986 101),Z2790,(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3963 u20 20) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1159 85),Z2030,Z2830⟩,⟨⟨(R Z374 u136 136),Z4048,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u85 Z1490 85),Z2211,(R u121 Z2980 121)⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z4143,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,Z1724,Z2390,Z3301⟩,⟨Z929,(R Z1865 u116 116),(R (R Z2615 u59 59) u179 179),Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3981 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1221,Z2053,Z2862⟩,⟨⟨(R u1 Z421 1),Z4093,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1517,Z2263,(R u57 Z3106 57)⟩,⟨⟨Z743,Z4161,Z743,Z743⟩,Z1757,Z2414,Z3328⟩,⟨(R u92 Z1020 92),(R u101 Z1896 101),Z2652,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4010,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2102 121),Z2909⟩,⟨⟨(R u12 Z471 12),Z4111,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u32 Z1556 32),(R u101 Z2316 101),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u32 (R u12 Z789 12) 32),Z1791,(R u110 Z2475 110),Z3491⟩,⟨(R u85 Z1064 85),(R u101 Z1941 101),(R u101 (R u85 Z2746 85) 101),Z3904⟩⟩,⟨⟨⟨Z180,(R Z4030 u20 20),Z180,Z180⟩,(R u91 Z1393 91),Z2170,(R u121 Z2936 121)⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u110 Z2373 110),Z3247⟩,⟨(R u85 (R u65 Z868 65) 85),Z1819,Z2560,Z3559⟩,⟨(R u85 Z1107 85),(R u101 Z1997 101),Z2794,Z3944⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3969 u79 79),Z35,Z35⟩,(R u85 Z1171 85),Z2035,Z2840⟩,⟨⟨Z400,Z4081,Z400,Z400⟩,(R u32 Z1501 32),Z2219,(R u121 Z3027 121)⟩,⟨⟨(R Z639 u5 5),Z4148,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1729,Z2395,(R Z3313 u96 96)⟩,⟨Z936,(R Z1869 u116 116),(R (R Z2620 u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨Z87,Z3989,Z87,Z87⟩,(R u57 Z1242 57),Z2057,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z441 65),Z4098,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1525,(R Z2273 u76 76),(R u57 Z3118 57)⟩,⟨⟨Z777,Z4165,Z777,Z777⟩,Z1762,(R Z2430 u79 79),Z3357⟩,⟨(R u92 Z1029 92),Z1905,Z2659,Z3820⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4016,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1328 92),Z2117,(R u57 Z2924 57)⟩,⟨⟨(R u12 Z475 12),Z4115,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u32 Z1563 32),(R u110 Z2358 110),Z3206⟩,⟨(R u32 (R u12 Z794 12) 32),Z1799,Z2486,Z3501⟩,⟨(R u21 Z1077 21),(R u37 Z1961 37),Z2766,Z3908⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4036,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u92 Z1435 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨⟨(R u12 Z519 12),Z4131,(R u12 Z519 12),(R u12 Z519 12)⟩,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u110 Z2377 110),Z3258⟩,⟨Z900,Z1831,(R (R Z2567 u58 58) u178 178),Z3608⟩,⟨(R u85 Z1112 85),Z2011,Z2798,Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
