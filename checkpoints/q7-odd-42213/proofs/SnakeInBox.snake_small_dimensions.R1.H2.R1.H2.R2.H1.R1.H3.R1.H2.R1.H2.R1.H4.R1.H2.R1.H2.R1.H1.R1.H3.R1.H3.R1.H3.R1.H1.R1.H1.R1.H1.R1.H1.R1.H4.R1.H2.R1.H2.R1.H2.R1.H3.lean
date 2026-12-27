import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (lf 57349) (lf 12148056213) (lf 12913288357382577635406) (lf 3293511)) (node (lf 13892722831) (lf 1441187618913386528) (lf 130857387475110) (lf 3359091)) (node (lf 12819112091) (lf 1925327) (lf 141303956054201) (lf 17046986878)) (node (lf 1433763) (lf 1540282755446358038) (lf 3391763) (lf 123159530176596))) (node (node (lf 4630585349) (lf 12819325083) (lf 17114587343) (lf 3490133)) (node (lf 10403111059) (lf 811075) (lf 68726792429613) (lf 3539325)) (node (lf 1843361) (lf 15906480269) (lf 2089087) (lf 105565196386356)) (node (lf 1433647) (lf 15101272277) (lf 3227941) (lf 138552827412566))) (node (node (lf 4764917767) (lf 12685107381) (lf 9445746397716005126304) (lf 3408225)) (node (lf 954862087049461892) (lf 56630687948871) (lf 140203773452495) (lf 125353990062096)) (node (lf 55528894275589) (lf 8781650092566125265038) (lf 141304358772929) (lf 116561118134336)) (node (lf 8781505959783715618958) (lf 68725987057755) (lf 3473717) (lf 15435915366))) (node (node (lf 9731907719) (lf 12953575611) (lf 13134568226422339960868) (lf 3424615)) (node (lf 153933775552520) (lf 118761216065732) (lf 811091) (lf 14228414548)) (node (lf 127004935774343) (lf 6107603027) (lf 3293443) (lf 15033983072)) (node (lf 797232803100295312) (lf 139103322218701) (lf 3277119) (lf 17046683760)))) (node (node (node (lf 1106053) (lf 170428463464486) (lf 123710025162959) (lf 3244363)) (node (lf 44533509398537) (lf 141300197695665) (lf 909419) (lf 3506547)) (node (lf 999887088542466190) (lf 1679437) (lf 8389615675) (lf 1597608)) (node (lf 3288703013) (lf 122060287959238) (lf 3375385) (lf 15772319828))) (node (node (lf 11074084997) (lf 68723839311931) (lf 53332689952801) (lf 3424599)) (node (lf 5704425491) (lf 55531042086981) (lf 1135037413930401964) (lf 3441023)) (node (lf 12953329809) (lf 6376005711) (lf 1720444884026638398) (lf 117659824472116)) (node (lf 4228243495) (lf 1794139) (lf 3309863) (lf 15033262176))) (node (node (lf 13355786375) (lf 16980123837) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 188423) (lf 12027736546106338197510) (lf 1144045712696787118) (lf 9664593936)) (node (lf 95119098552453) (lf 62127843434513) (lf 141303956119745) (lf 126456722931776)) (node (lf 35737416605713) (lf 68725987057741) (lf 3408183) (lf 138553901154406))) (node (node (lf 11342520453) (lf 17114341567) (lf 57731273252903) (lf 3309933)) (node (lf 1269907) (lf 118761216065672) (lf 2072825) (lf 15033720928)) (node (lf 101716168335497) (lf 1744981) (lf 3449251) (lf 15436636262)) (node (lf 3557187603) (lf 16980353229) (lf 3440961) (lf 3557187603)))) (node (node (node (lf 1335431) (lf 1396149972701069334) (lf 15101321423) (lf 3178833)) (node (lf 6493974569610265067656) (lf 9445602264933595545760) (lf 1958123) (lf 3187075)) (node (lf 1318945) (lf 7315497029) (lf 68727731888189) (lf 15302197348)) (node (lf 3020201997) (lf 999917878962077846) (lf 3490073) (lf 139652204838996))) (node (node (lf 13221666949) (lf 68723839311917) (lf 1585320401457250336) (lf 3178845)) (node (lf 5704687637) (lf 14295867589) (lf 62129856897071) (lf 10939924496)) (node (lf 319523) (lf 7449862223) (lf 140754602934462) (lf 12080472116)) (node (lf 11879702695) (lf 6376087635) (lf 3260715) (lf 138553498501216))) (node (node (lf 13355901063) (lf 4362592315) (lf 59930430971973) (lf 3375461)) (node (lf 5838659591) (lf 14430036103) (lf 13577312605488510992464) (lf 1376291)) (node (lf 8412526040113556504708) (lf 12396644407632502292496) (lf 1157564758855778496) (lf 16644571200)) (node (lf 11216124826914795126800) (lf 12839492372788973043788) (lf 3522871) (lf 2031723))) (node (node (lf 13758505101) (lf 1581121) (lf 13208337187768711561254) (lf 3309935)) (node (lf 12550627475) (lf 745551) (lf 2072805) (lf 1335403)) (node (lf 828755251310133384) (lf 1531274456545771540) (lf 3178761) (lf 1597552)) (node (lf 33538661834789) (lf 69825498701915) (lf 3547567) (lf 33538661834789)))) (node (node (node (lf 873787397950718084) (lf 136902151184553) (lf 17114587355) (lf 3375445)) (node (lf 7674638256168252833928) (lf 1597507) (lf 62129722662957) (lf 3416479)) (node (lf 53330676293649) (lf 14832771277) (lf 1711436586065559612) (lf 1376368)) (node (lf 12685025453) (lf 136903762043093) (lf 3326235) (lf 14362173526))) (node (node (lf 1543577607) (lf 11658900734477227950124) (lf 141302345441489) (lf 3211615)) (node (lf 14295408787) (lf 14295801989) (lf 69826438291535) (lf 13087408144)) (node (lf 1368227) (lf 16040714439) (lf 141304359002337) (lf 138550545711156)) (node (lf 16040452263) (lf 14967070875) (lf 3326257) (lf 15301738596))) (node (node (lf 1140924423) (lf 69823350956079) (lf 13134568226422340206660) (lf 3506533)) (node (lf 2214780949) (lf 8486466157489704943750) (lf 13577312604388730732592) (lf 12885426211)) (node (lf 6912532487) (lf 14027432081) (lf 3195139) (lf 14228676692)) (node (lf 106114751766697) (lf 14832853205) (lf 3309885) (lf 17046683755))) (node (node (lf 1216014783430647814) (lf 35738221944865) (lf 15973802182) (lf 3457393)) (node (lf 990879889287708812) (lf 1794253) (lf 1876149) (lf 2031779)) (node (lf 10994736881380318609442) (lf 990910679573102740) (lf 3293455) (lf 16913031292)) (node (lf 1387141674136125460) (lf 69825364451415) (lf 3293509) (lf 1387141674136125460))))) (node (node (node (node (lf 155653) (lf 846777897163456660) (lf 123710025195735) (lf 3342663)) (node (lf 11745222791) (lf 106115691389105) (lf 62129454243941) (lf 3391859)) (node (lf 12819062935) (lf 1794243) (lf 140754200232120) (lf 12080971828)) (node (lf 1532079) (lf 1540278906820018198) (lf 3522835) (lf 125358553464916))) (node (node (lf 2483200005) (lf 104466222637210) (lf 1843297) (lf 3539285)) (node (lf 84672462880915) (lf 1614019) (lf 110016382146554406048989228) (lf 3359103)) (node (lf 12953329809) (lf 8707854109071898083468) (lf 1720444884832075870) (lf 12080144436)) (node (lf 3288719399) (lf 136904298930389) (lf 3326245) (lf 139652339056726))) (node (node (lf 4765048839) (lf 106115557138605) (lf 9445746397715736690848) (lf 3440993)) (node (lf 1237015) (lf 47834057990151) (lf 140203773452463) (lf 126453501706256)) (node (lf 10773132750418740527108) (lf 1712209) (lf 141304224751841) (lf 117660629778496)) (node (lf 1450033) (lf 68725718605909) (lf 3506485) (lf 15772467302))) (node (node (lf 11342520455) (lf 140200686117051) (lf 129757741613220) (lf 3457383)) (node (lf 153933775536136) (lf 972891882010476680) (lf 811059) (lf 14362001443)) (node (lf 783718705347707014) (lf 5704933395) (lf 3326211) (lf 15301640259)) (node (lf 864788446912544912) (lf 15101305037) (lf 3350935) (lf 16913465468)))) (node (node (node (lf 1204357) (lf 170428463464470) (lf 140202833862871) (lf 3260747)) (node (lf 82209907429036952849072140) (lf 141300197695649) (lf 876643) (lf 3539315)) (node (lf 999903581619568790) (lf 5436448837) (lf 8523833435) (lf 14228455508)) (node (lf 4094042157) (lf 999917878962077846) (lf 3408153) (lf 14227996756))) (node (node (lf 13221568645) (lf 68723570860085) (lf 53332555735073) (lf 3473751)) (node (lf 46732801122323) (lf 55531042021381) (lf 1957999) (lf 3473791)) (node (lf 15100813457) (lf 7449747535) (lf 141304358887647) (lf 123157382692916)) (node (lf 7449468967) (lf 6376104027) (lf 3162411) (lf 15772418144))) (node (node (lf 10134610055) (lf 12685058221) (lf 1876069) (lf 3539297)) (node (lf 5838659591) (lf 14430101703) (lf 62129856946257) (lf 16644177936)) (node (lf 125905692598437) (lf 62128917192781) (lf 1157564759124410592) (lf 12885778496)) (node (lf 62126769446957) (lf 68725718556749) (lf 3424567) (lf 139653412798566))) (node (node (lf 11342585993) (lf 17114325179) (lf 61029808136231) (lf 3342701)) (node (lf 1532059) (lf 118761216049288) (lf 2040037) (lf 15301640227)) (node (lf 6789194545579406164104) (lf 51132995625029) (lf 3514795) (lf 1925187)) (node (lf 483379) (lf 9298167940976811344076) (lf 3473729) (lf 483379)))) (node (node (node (lf 1597575) (lf 106115288703145) (lf 17114603743) (lf 3211601)) (node (lf 7674566190327676371080) (lf 9445602264933595480224) (lf 1941613) (lf 3219847)) (node (lf 4362346513) (lf 5167947789) (lf 68726792364093) (lf 15436415078)) (node (lf 7315234853) (lf 122060220711062) (lf 3522841) (lf 123159664394326))) (node (node (lf 13221798021) (lf 68723570810925) (lf 1585320401323032608) (lf 3277149)) (node (lf 46732801122309) (lf 15369609413) (lf 69826572574799) (lf 11275468816)) (node (lf 417827) (lf 14027448519) (lf 1153061708313116862) (lf 15772057652)) (node (lf 16040468655) (lf 8255168603) (lf 3309867) (lf 139653010145376))) (node (node (lf 13356032135) (lf 69823350956091) (lf 59930430971941) (lf 3391845)) (node (lf 14429642899) (lf 15503777927) (lf 13577312605488510992432) (lf 1376419)) (node (lf 1368103) (lf 15101206735) (lf 1157563659344150720) (lf 138551351017536)) (node (lf 106114751783081) (lf 123709890978005) (lf 3391803) (lf 2031851))) (node (node (lf 13758472325) (lf 35738356260913) (lf 13208364209916567142438) (lf 3342703)) (node (lf 12684845197) (lf 12175328519692063703106) (lf 2072789) (lf 917539)) (node (lf 828759099802173576) (lf 1531270608053633044) (lf 3211529) (lf 2031683)) (node (lf 33538661834773) (lf 53332690001999) (lf 3178821) (lf 33538661834773)))) (node (node (node (lf 1089541) (lf 4228358203) (lf 140202699579599) (lf 3391829)) (node (lf 1543675923) (lf 565315) (lf 68727060930637) (lf 3441021)) (node (lf 1297089473536073744) (lf 14832738501) (lf 14020088513050138345532) (lf 2031784)) (node (lf 15906349229) (lf 15101272279) (lf 3293473) (lf 15772336214))) (node (node (lf 2617319431) (lf 106115557187765) (lf 9445746397716005191888) (lf 3318163)) (node (lf 12147925125) (lf 15369543813) (lf 69826438291503) (lf 116557896908816)) (node (lf 1351717) (lf 16040845519) (lf 141304359002305) (lf 139650057355316)) (node (lf 12819226767) (lf 122060556427418) (lf 3375413) (lf 16644866148))) (node (node (lf 1140924421) (lf 8523341883) (lf 13134568226422340206628) (lf 3539301)) (node (lf 1261025489326342152) (lf 14027382981) (lf 1007715) (lf 12886237248)) (node (lf 10847144907794593103878) (lf 15101206673) (lf 3227907) (lf 14362001475)) (node (lf 97318390276241) (lf 16980353243) (lf 3326269) (lf 17047576702))) (node (node (lf 9731956871) (lf 1441187619047702576) (lf 15973802150) (lf 3482023)) (node (lf 990895282853200020) (lf 1925325) (lf 1745077) (lf 16912449571)) (node (lf 1433773) (lf 1761367) (lf 3326223) (lf 17046683715)) (node (lf 1387137825643986964) (lf 69825364418639) (lf 3342661) (lf 1387137825643986964))))) (node (node (node (node (lf 155655) (lf 4228276263) (lf 140202833862875) (lf 3162443)) (node (lf 13892706439) (lf 141300197744817) (lf 1925227) (lf 3424627)) (node (lf 14966546583) (lf 1925339) (lf 8523849851) (lf 12886278208)) (node (lf 1053944579064430754) (lf 1540282755446259734) (lf 3227925) (lf 126458065109076))) (node (node (lf 4630683653) (lf 1548349) (lf 53332690051153) (lf 3359063)) (node (lf 1220629) (lf 1630403) (lf 110016824868412175078228012) (lf 3383707)) (node (lf 15100813457) (lf 1695823) (lf 1720444884832075838) (lf 13087703092)) (node (lf 4228259887) (lf 16711885013) (lf 3211559) (lf 125359358771296))) (node (node (lf 10134560903) (lf 12953559221) (lf 9445746396616225063072) (lf 3473761)) (node (lf 188435) (lf 56630687883271) (lf 140203773255855) (lf 9664552976)) (node (lf 10773348923200854310916) (lf 62128917192783) (lf 141304224751809) (lf 123158187999296)) (node (lf 35737416622097) (lf 53332555767885) (lf 3522869) (lf 15435956326))) (node (node (lf 92918464454789) (lf 12953575599) (lf 1892455) (lf 3506535)) (node (lf 155037179535378) (lf 114362498449544) (lf 679987) (lf 14362632278)) (node (lf 1035923583015338118) (lf 6107619411) (lf 3350935) (lf 15302418532)) (node (lf 434227) (lf 16980386013) (lf 3375425) (lf 17047683198)))) (node (node (node (lf 1335429) (lf 170427658059798) (lf 15101321431) (lf 3293515)) (node (lf 82209907429036952849055752) (lf 7121298999747529801888) (lf 1007723) (lf 3252619)) (node (lf 999903581619568782) (lf 6241787981) (lf 8523833403) (lf 14362673238)) (node (lf 7315267629) (lf 122060287959190) (lf 3424537) (lf 16644735060))) (node (node (lf 13221601413) (lf 35738221977645) (lf 1585320401457348688) (lf 3490135)) (node (lf 3556941829) (lf 11953868503918561476612) (lf 69826572574823) (lf 3506559)) (node (lf 15101075617) (lf 6375989319) (lf 140754603065566) (lf 125356405981236)) (node (lf 4228243471) (lf 6241869907) (lf 3195179) (lf 15033303136))) (node (node (lf 13355835527) (lf 9298023808194401697964) (lf 59930162520101) (lf 3228003)) (node (lf 712727) (lf 15503843527) (lf 62129856946225) (lf 138548129792016)) (node (lf 99517145063557) (lf 53331750395921) (lf 1157564759124410560) (lf 15772155968)) (node (lf 62126769446929) (lf 12839366271999406669900) (lf 3473719) (lf 917611))) (node (node (lf 9731940485) (lf 17114325167) (lf 13208364209916567371846) (lf 3211631)) (node (lf 1794203) (lf 647245) (lf 2040021) (lf 15302156388)) (node (lf 828759099802173604) (lf 51132995510293) (lf 3547567) (lf 1597547)) (node (lf 417811) (lf 1826911) (lf 3506497) (lf 417811)))) (node (node (node (lf 1335443) (lf 136902151184565) (lf 140202699612375) (lf 3293521)) (node (lf 7674638256168252850316) (lf 9445602264933327044768) (lf 68727060930661) (lf 3375485)) (node (lf 6509830161) (lf 7315628109) (lf 1711436586065690716) (lf 1376363)) (node (lf 7315365933) (lf 123709622509781) (lf 3162395) (lf 125358687682646))) (node (node (lf 7231862348606289805445) (lf 11658630518499585720364) (lf 141302345490649) (lf 3293533)) (node (lf 10182981059645083369476) (lf 13758931077) (lf 69826572574767) (lf 98965710602256)) (node (lf 811043) (lf 14966989007) (lf 140203706269886) (lf 12080513076)) (node (lf 12819226791) (lf 14967087323) (lf 3326251) (lf 126459138850916))) (node (node (lf 7305658333200028598407) (lf 4362592303) (lf 57731139018789) (lf 3424613)) (node (lf 14429642887) (lf 127008023109831) (lf 13577312605488510795824) (lf 12080021539)) (node (lf 3154436103) (lf 14027448465) (lf 3162371) (lf 139650862661696)) (node (lf 97318524493969) (lf 139103322218715) (lf 3178813) (lf 16912449643))) (node (node (lf 13758734477) (lf 35738356260897) (lf 13208364209366475784230) (lf 3375473)) (node (lf 14832607387) (lf 1695949) (lf 2072757) (lf 1335408)) (node (lf 828759099802157192) (lf 12544200348022960848916) (lf 3227913) (lf 2031811)) (node (lf 33538661720085) (lf 69825498701911) (lf 3227973) (lf 33538661720085)))) (node (node (node (lf 1409359877) (lf 94905178124558541550665754) (lf 14967038159) (lf 3424597)) (node (lf 82814444134824463330082835) (lf 581699) (lf 68727060930605) (lf 3473789)) (node (lf 1319057) (lf 13758931085) (lf 1711436585126035516) (lf 16912810108)) (node (lf 15906218125) (lf 136904298930391) (lf 3178789) (lf 14362214486))) (node (node (lf 4764803079) (lf 12953559227) (lf 8302034753247350751392) (lf 3342687)) (node (lf 14295408773) (lf 8412670172895966150788) (lf 110620845065368920025317422) (lf 117657408552976)) (node (lf 29140078338053) (lf 14966972559) (lf 141304358969569) (lf 12885450816)) (node (lf 16040583343) (lf 1810525) (lf 3391797) (lf 138553766936676))) (node (node (lf 1188959098322862084) (lf 8523341871) (lf 13134550210374361710628) (lf 3359079)) (node (lf 153933775552532) (lf 14564253833) (lf 1007699) (lf 1335363)) (node (lf 96218610196615) (lf 1008921229322190992) (lf 3252619) (lf 14362894422)) (node (lf 106114751766673) (lf 123709890928845) (lf 3211583) (lf 2031728))) (node (node (lf 113809185431687) (lf 1441187619047702560) (lf 130857387475110) (lf 3506545)) (node (lf 990895282853200012) (lf 1695939) (lf 1135043460841767092) (lf 16912769148)) (node (lf 1417379) (lf 52232641470535) (lf 3457297) (lf 17047249022)) (node (lf 1387141674136010772) (lf 12913153249393756520526) (lf 3211591) (lf 1387141674136010772))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228177943) (lf 15101321435) (lf 3195211)) (node (lf 927837190414786694) (lf 141300197728441) (lf 893035) (lf 3473779)) (node (lf 855771900466610318) (lf 1053962173398220994) (lf 8389615707) (lf 1376323)) (node (lf 1417261) (lf 12617996332616565440534) (lf 3277077) (lf 14227955796))) (node (node (lf 4630814725) (lf 35738222026805) (lf 53332690051105) (lf 3408215)) (node (lf 3556941843) (lf 1613893) (lf 139104127590605) (lf 3408255)) (node (lf 15101075617) (lf 5436465223) (lf 1720444884831944766) (lf 116560312827956)) (node (lf 7449485359) (lf 16711950553) (lf 3227943) (lf 126458870415456))) (node (node (lf 11208302727) (lf 12953559213) (lf 6913040483) (lf 3490145)) (node (lf 5838659603) (lf 12027664488512300269574) (lf 1076488969238724782) (lf 15771762704)) (node (lf 99517413531813) (lf 53331750412305) (lf 141304224555201) (lf 125357211287616)) (node (lf 62126769446959) (lf 68725987057749) (lf 3359031) (lf 16644882534))) (node (node (lf 9731907717) (lf 140200686117039) (lf 61029942616103) (lf 3539303)) (node (lf 155037179789339) (lf 118760544960648) (lf 1666398938913718322) (lf 15033172003)) (node (lf 101716705222823) (lf 5839151123) (lf 3416479) (lf 15435874371)) (node (lf 3959857203) (lf 14832804045) (lf 3408193) (lf 139654889193596)))) (node (node (node (lf 1597573) (lf 170428463366166) (lf 140202833862863) (lf 3342667)) (node (lf 114908697059469) (lf 9445602264933595545776) (lf 1941739) (lf 3449251)) (node (lf 999903581619536014) (lf 6241755205) (lf 2072701) (lf 15033761888)) (node (lf 4094009381) (lf 118761685827734) (lf 3473689) (lf 138552693194836))) (node (node (lf 11074183301) (lf 68723839311925) (lf 1585320401457348640) (lf 3539287)) (node (lf 5704425477) (lf 11953940561512599404548) (lf 62129856897103) (lf 3539327)) (node (lf 303139) (lf 7449731143) (lf 140754603065534) (lf 126455917625396)) (node (lf 7449600047) (lf 8255152219) (lf 3244331) (lf 16644833376))) (node (node (lf 11208417415) (lf 1564735) (lf 55531981545509) (lf 3309923)) (node (lf 5838659603) (lf 15503909063) (lf 62129856716849) (lf 139647641436176)) (node (lf 125905424130181) (lf 62128917192721) (lf 1157564759124213952) (lf 12885819456)) (node (lf 11215908654132681342992) (lf 12839492374438441861196) (lf 3506487) (lf 1925232))) (node (node (lf 11611021453) (lf 1144019871287689390) (lf 13208364209916567371814) (lf 3285391)) (node (lf 14698111123) (lf 745549) (lf 2039989) (lf 15436374118)) (node (lf 792726454291169416) (lf 1531274456545771588) (lf 3383707) (lf 917571)) (node (lf 1482805) (lf 53332690034775) (lf 3522881) (lf 1482805)))) (node (node (node (lf 1597587) (lf 136901614280873) (lf 14967070935) (lf 3342673)) (node (lf 7674638256168252850312) (lf 9445602263833815416992) (lf 62129722662989) (lf 3391869)) (node (lf 6510092321) (lf 14027432133) (lf 1711436586065690684) (lf 1925288)) (node (lf 11879686309) (lf 14564384981) (lf 3195163) (lf 126458199326806))) (node (node (lf 1105927) (lf 11658900736126696767532) (lf 141302345490641) (lf 3342685)) (node (lf 12147925139) (lf 15369674949) (lf 62129856700463) (lf 9664225296)) (node (lf 1351843) (lf 16040730831) (lf 141304359002361) (lf 16644472884)) (node (lf 11745419407) (lf 14832853147) (lf 3211569) (lf 15772450916))) (node (node (lf 1122313) (lf 8523358271) (lf 59930162274341) (lf 3457381)) (node (lf 117657878806662) (lf 127008023044231) (lf 13577312605488242360368) (lf 12080930868)) (node (lf 6912598055) (lf 15101206733) (lf 3187075) (lf 14227767363)) (node (lf 106114751783057) (lf 15101305051) (lf 3277117) (lf 16913358972))) (node (node (lf 918828891648401540) (lf 35738356162593) (lf 131407143297191) (lf 3408241)) (node (lf 846764701211852940) (lf 1679555) (lf 1876181) (lf 2031651)) (node (lf 385069) (lf 1531274456545656852) (lf 3326217) (lf 16912449603)) (node (lf 1387141674136125476) (lf 69825498701903) (lf 3260741) (lf 1387141674136125476)))) (node (node (node (lf 2483101701) (lf 12685107355) (lf 17114587351) (lf 3473749)) (node (lf 10134659219) (lf 680003) (lf 68726792429645) (lf 3506557)) (node (lf 1581217) (lf 14832738445) (lf 1153060608667254972) (lf 17047027838)) (node (lf 8707709976289488437388) (lf 16711885015) (lf 3195173) (lf 16644751446))) (node (node (lf 2617434119) (lf 139101174472891) (lf 9445746397716005191840) (lf 3375457)) (node (lf 14295670933) (lf 1630279) (lf 110621361574202983892762670) (lf 123154966773776)) (node (lf 55528894341157) (lf 16040714383) (lf 141304358969537) (lf 13087801408)) (node (lf 16040452239) (lf 53332555817045) (lf 3424565) (lf 139653278580836))) (node (node (lf 92918464454791) (lf 11732696719620923932718) (lf 13134568224772871192612) (lf 3408231)) (node (lf 153933104447496) (lf 14027366537) (lf 1007667) (lf 14227767331)) (node (lf 127005338443943) (lf 5839167571) (lf 3260675) (lf 15033172035)) (node (lf 106114751733905) (lf 15101305045) (lf 3244351) (lf 16912449648))) (node (node (lf 11745239183) (lf 1441187619047604256) (lf 15503769766) (lf 3539313)) (node (lf 990895282853150860) (lf 1794255) (lf 17249018041) (lf 17046683683)) (node (lf 1532077) (lf 1540282755446358086) (lf 3522833) (lf 117661971955796)) (node (lf 12685058213) (lf 12913288357932669026382) (lf 3227975) (lf 12685058213))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa62c6868f0c85 0x2c41e380dd085e 0x2ec0a682028fd7 0x1fbe28285268fdb) (w 0xdba3f8c35f0701 0x6123f9c51509ba 0x149a131c26304ce 0x1a64329426789ba)) (q (w 0xe123fbc6770feb 0x1fe62c4856f0c4a 0xc7403b47fb81c2 0x1ffe05881f88ffb) (w 0x106c1c4480183ca 0x201635286249007 0x1624403c6a50b8d 0x79406e820b1013))) (q (q (w 0x1a5a406c0b11017 0x2046320880f8d32 0x16740a248138a2a 0x205600385550aae) (w 0x149240bc0cd01b9 0x20142c44819895a 0x207626f820a9037 0x1aa42e7881f8a4e)) (q (w 0x18a431685690ad6 0x208e27283809043 0xdc2412c1e50415 0x1a94351482786be) (w 0xe2a415c6951053 0x19da416c4090596 0x134428a882f901e 0x20ce0da81649063)))) (q (q (q (w 0x13bc41ac4f50fc5 0x15142a18744906f 0x1ec42a487529073 0x9940c248399072) (w 0x111c236483b84c2 0x1cdc1d28726907b 0x1d441d28740907f 0x210e35286189083)) (q (w 0x49c3a848458c4a 0x1a0427348478f5e 0x1a642f348498ade 0x14fc29b87529097) (w 0x1f9c2a28754909b 0x864281484f909a 0x214e349860690a3 0x1a8c42ac6a50c7d))) (q (q (w 0x5aa42cc43110af 0xdca42dc1d9028e 0x1a3c2df485d908a 0x218610b850290bf) (w 0x17b42b586470861 0x2196134853090c7 0x1f8c3f2853b0ea1 0x19ec3154867909e)) (q (w 0x201c2dd48698cc6 0x21b634c861a90d7 0x16f40fd486f8c82 0x215431248718ace) (w 0x21ce2e3820890ab 0x191a43ac2cf08fd 0x21de2f686478c92 0xe3a43cc84b0b79))))) (q (q (q (q (w 0x1414291487b859e 0x21fe347861c90fb 0x18842b585c303f5 0x220e206838c9103) (w 0x21ca442c4dd0a45 0x141429248738ade 0x22264318280910f 0x107c1c8c2d10721)) (q (w 0x223612b85269117 0x1a942f2488f8a0a 0x165e34985969123 0x15bc449c5e504fd) (w 0x1a9434a48958d46 0x226640385e4912f 0xde244dc1d90309 0x7940fd489d8562))) (q (q (w 0x22863528674913f 0x13a439c48a38cba 0x9fa453c4ef114b 0x13cc3c648a99132) (w 0x1a6433b48ab89d2 0x16cc31d860c915b 0x1cda457c17905e6 0x1c0a458c4f509d2)) (q (w 0xb4400c48b389de 0x22de0a38202916b 0x16d60bc85650b69 0x14a245cc26706fd) (w 0xc5c17448bb895a 0x1a642de48bd85ce 0x1be43ba8018917f 0x230632485c28eeb)))) (q (q (q (w 0x22041b948c38c42 0x195c33d861e9103 0x231e22e8373118b 0x1a8a464c2d1071d) (w 0x225429448919122 0x232e43c8280912b 0x125425684831061 0x192431048cd8a0a)) (q (w 0x22d615288b4919f 0x234609b813902e1 0x149a469c6a50cb9 0x13941b948d58a16) (w 0x16ce2d9817891af 0x10fa450c8a10d45 0x228429248d9876e 0x23760b0817291b7))) (q (q (w 0x9f2077c0ef0775 0x171c10648df9132 0x7e42dd88e18ade 0x217e42f869a91c7) (w 0x1462472c68f0d35 0xf9c44e48e790be 0x23ae43c81f891d3 0x1e42476c2570411)) (q (w 0x822477c7410a7e 0x1a5a478c25711be 0x23ce13e884b9096 0x15ac354862d1171) (w 0x8242e585cf0ad2 0x18a245cc25707ea 0x23de35488f58d1e 0x139444688f986fe)))))) (q (q (q (q (q (w 0x22e61fa88b909be 0x1aa42e5c68f0b95 0x23f6293820911f7 0x16bc47fc68d0ab5) (w 0x23fc3044901800e 0x10b247fc2f3000e 0x204428c48139026 0x24160f281f69207)) (q (w 0xdfa483c68d0c11 0xf6c1dd490987ea 0x95c13f490b81da 0x243e2718208921b) (w 0x9ba488c1e50411 0x88608781090442 0x1162137c5650ac5 0x186c329836f09c2))) (q (q (w 0x191c21645638ace 0x201434a45658d5a 0x244e324862c8ca7 0x95c48849158b9e) (w 0x24662828518922f 0x83a408c8110865 0xdfc316856b0b9e 0xafc394835f019a)) (q (w 0x13bc20f824f07da 0x93c488491b82a6 0x247630c856f0b8e 0x76428182dd02e9) (w 0x4ec3a182630432 0x16ec40081fb045e 0x1e6c10485c70ade 0x24741b884e506be)))) (q (q (q (w 0x107c058824f078e 0x4e40da81631236 0x1c3248dc05302a6 0xd7c1bf491d8432) (w 0x11dc48d852e923f 0x23ce47985189237 0x24860fc887904f9 0x1a542b785c71221)) (q (w 0x248c16787289247 0x11dc48d852c924b 0x249e05888269237 0x14b2481c903085d) (w 0x13b43bf4929883e 0x24541c2492b9252 0xfb412780cd1222 0x13b4296852f0e4e))) (q (q (w 0x24ac0a982bf09de 0x13b43c5492b88ee 0x6c40b38162925b 0x246e48d892a82cf) (w 0xa04495c84b0a2d 0x8bc478492f845e 0x1d0c478c1e5022e 0x58c10b82190e52)) (q (w 0x832498c1530272 0x7941c28933922a 0x24de1fa8935819a 0x162a49cc49d0a2d) (w 0x133428b493b901e 0x1c9c4788740927b 0x24fe0a982170432 0x1c2a2c9c56d0b25))))) (q (q (q (q (w 0x246c2768791127e 0x25060a988f0927f 0xa5c14a82471075 0x8f41484943823e) (w 0x25160ec81851076 0x57c4a3c11f1286 0x10c24a4c7890272 0x2524385494b869e)) (q (w 0x13bc39389410e82 0x24fc276879109da 0x47c4a2493f9236 0x1c8408b890c9283) (w 0x1a5c2b385e71282 0x1cd24a0c1c30e66 0x250428a8945892a 0x24924a0c505078e))) (q (q (w 0x250c39088b904ae 0xafc4a089450a2a 0x57c1e381530272 0x249628284ef0e66) (w 0x1c8445c82cf1261 0x54c15f89250432 0x1cec277815f00a6 0x13ac39648b989de)) (q (w 0x1a6a45cc8b9124b 0x13741b8494190fe 0x15ac34d86210a32 0x25262df85c30ad2) (w 0x1d54117894d9002 0x5e41678798929f 0x1c2ad855d0b5e 0x248c106825d0192)))) (q (q (q (w 0x8cc115812f004e 0xd7c1b181f903f6 0xddc1b8829b09ca 0x15a42e385bf0c3a) (w 0x2c434a869b0ade 0x254e08f829092a3 0x93c16789310e86 0x16ec2b785c70412)) (q (w 0x57c029845703f6 0xd7c1bb815303ca 0x24c61e380b106e2 0x1d1c3db8219128d) (w 0x15742ad8006928f 0x139c2d7829f0ab7 0x4bc226814102f2 0x7ec12e80c50192))) (q (q (w 0x1a042e18209041a 0x18842b7856b0b8e 0x7944a389310c32 0x23c4058815f0272) (w 0x14641158233044a 0x54c4a88515090e 0x1f822aec505078e 0x8944004681892a)) (q (w 0x93c2df828f1263 0x16fe34d89230ad2 0xa3c30c824f10e5 0x147426e822506e2) (w 0x2c41e385bf0a2a 0xa3e3df868103ca 0x163416788170f45 0xd3c21986430ad2))))))) (q (q (q (q (q (q (w 0x77c36787e1022a 0xf1c0a98219051e 0x13bc45c855d0162 0x13ac2ae894f09d6) (w 0xf1c27788b90162 0x15a430e8370851f 0x14640fc869b09ca 0xa3c38f455d9292)) (q (w 0x24222b4c93f1236 0x16fe1af8371108a 0x15a42df82cf0e19 0xa3c1e382bf0162) (w 0x42a2b4c91b127e 0x89428c461d81d6 0xa3c2b488b28d03 0x1572147c91b127e))) (q (q (w 0x19ca2aec0b1045e 0xc4428a45698b6a 0x19ce0e1827e8623 0x1cb22e8c56d0ba1) (w 0x3ac07e4873928a 0x227e058889e9167 0x145245cc56d0b89 0x5e248dc49512a2)) (q (w 0x86438149019202 0x137c4a481f89247 0x15762ae822f0162 0x5e249fc7050e06) (w 0x25041b845af8b5e 0x137428a49458a2a 0x251e30c869506e2 0x252626f84e51289)))) (q (q (q (w 0xbca4a7c4db08b1 0x8ec0c246098c12 0x92c12081848477 0x212e425851c92a3) (w 0x1a5c1b784dd0a31 0x19e24aac5670c36 0x136432286798cf6 0x3b41dd49578866)) (q (w 0x162a4adc41912b3 0x7ea4aec5bd0d32 0x16f430d895f91ae 0x15b433f461b8ace) (w 0x7ea2b6c5ef09b2 0x22a447649618162 0x137c44648a984ae 0x171c35188ed12c7))) (q (q (w 0x17a413f49658ade 0x25a6075822292cf 0x162a4b5c4df0a4d 0x25be1b9896d90da) (w 0x15562ab8555000d 0x16ea4b8c0e90215 0x206c1c14973900a 0x25d61af80cd102e)) (q (w 0x7944bbc9330705 0xd7c4538979819a 0xb3c0a982bf0f42 0x1e74282891a92f7) (w 0x15743a1853f0f46 0xf1c0a987290f2a 0x25e248dc4eb09de 0x21cc28a497d86be))))) (q (q (q (q (w 0x1a542e7820d09be 0x1894316856f0ad6 0xd7c4be80cd0706 0xafc27784eb1236) (w 0x372439c3c702a6 0x258248dc37112da 0x21ca4bec12f0266 0x21ce4bd828f059e)) (q (w 0xe0a4bdc1230519 0x1724bfc56f0c4a 0x16322abc5570ae2 0x26062f4858d8d1e) (w 0x261613f898381ba 0x155e17985570c09 0x59a439c4e910e5 0xd7c48441678272))) (q (q (w 0x2626127820e930f 0x1dfa4c5c4df0a45 0x206c070498d859e 0x133e26784309037) (w 0x263e2b385bd03f1 0xe0c4c8c4e50419 0x265627283829327 0x171e2e386251325)) (q (w 0x265e140898101c1 0x23ce282825711e5 0x1e0a2b5c56b0d3d 0x1e2c28b849509d6) (w 0x23bc2b7822f0d2a 0x33449b84dd0b8e 0x2b4071456f92f2 0x54c15f856e8b8f)))) (q (q (q (w 0x1e3c14784ef0e4e 0x21cc4c684e910e6 0x15be07480fa851f 0x252147c4ed051d) (w 0x137c28c487380de 0x16f434b893783f2 0x1a442ca45678ace 0x164446081f88b2b)) (q (w 0x215421845bd81ba 0x170c49b4855870a 0x21dc21948c18d3e 0x263607680fa926f) (w 0x15a24ccc4950a29 0x6bc27384bd026a 0x132c11581f30656 0x148c3f78487032a))) (q (q (w 0x1a2428a8519085a 0x192434a863f0d52 0x18a431686a50d1e 0xd7c4c385bf0c4a) (w 0x7ce1fa83c70a0a 0x15a624e82330a2d 0x16fe17988530c71 0x87c12644018802)) (q (w 0x93648a8382843f 0x1a7c4cc42118422 0x8ee121823a8c4b 0x18a629188a109a5) (w 0x83a352c86b03f1 0x14b2429c27f1132 0x245623b88998826 0x24543c989350e55)))))) (q (q (q (q (q (w 0xafc0a9852d07da 0x24a423b828f09de 0x25e439d491588ee 0x13b43c884ef06be) (w 0x54c15f82cf0f46 0x10f248ac9151253 0x13b43c84979881a 0x26764a0836e9337)) (q (w 0xa3c05884ed0f01 0x26864c18280933f 0x8bc0f2899f11c5 0x1d1429b87b102a6) (w 0x24a429e828f0a7e 0x13bc39548e3922a 0x14f414780cd11c6 0x14f43c989151252))) (q (q (w 0xb3c14789151252 0x2456271845a91c7 0x1a3c2e2865503f6 0x1716350869b0be2) (w 0x11b246dc8db09a5 0x98a494c38309c2 0x267e148829703ba 0x148a4d1c07f012d)) (q (w 0x1a3c35449a5895a 0x6cc0cc81e0934f 0x19520ccc2950522 0x239628b81e191ca) (w 0xdc24d4c4030711 0x6124d5c7f1108a 0x14c24d6c23d048e 0x225c32e49af8826)))) (q (q (q (w 0x111c24a846f0a2e 0x225e43483828cbb 0x22ba4d8c3390991 0x11c24d9c4b90976) (w 0x12b432e49b589c2 0x1fdc269465d8a0a 0x19243328470936f 0x11b2316c62d09c6)) (q (w 0x18b4108466589b6 0xd5c22242118706 0x146a4dcc3e10c5b 0xaa424f83751282) (w 0x195634786548a37 0x1982462c8c508b1 0x210c3514941934e 0x198e33d86628d47))) (q (q (w 0x10fa421c3e30889 0x145a4d3c40307ae 0x12ac29649bb892a 0x195e33d8656937b) (w 0x20ea4dfc1b10529 0x2706148829703ba 0x54c4e1c2bf08fd 0x26d64da8382938b)) (q (w 0x13624e3c04908fd 0x1a4e4c515105e 0x93c148426f84de 0x19dc26849cb844a) (w 0x273e03d8096939b 0xe324e8c44708dd 0x22b426949d38816 0x17c42f746978d2e))))) (q (q (q (q (w 0xd0604083408bdf 0x26aa330c68f0cc1 0x12ac24048ad86be 0x18842b5851c9357) (w 0x18861d385028ad7 0x137c105824f0a61 0xbcc48385f493ab 0x125424d8907855e)) (q (w 0x614135853093af 0xb601687fc93b3 0x131a16cc2a505b1 0xa8c15e44c78922) (w 0x1ff61cd882c857b 0x5920b1c13902c5 0x124426441658272 0x123e24784a88993))) (q (q (w 0x20ca0a8c13702a1 0x12444d844a98272 0x129624384a4905b 0x56a251c4870945) (w 0xa6c157415b8262 0xb1e14e82c6855f 0x50a164c29d0591 0xa6c1564143825e)) (q (w 0x12fe24484be855b 0x112225ec4890979 0x4bc0a244498916 0x20ce06a888a828b) (w 0x2702445c06311b9 0x120c32e48dd8246 0x146e1e5851a8cbb 0x26ca4d8c48713ad)))) (q (q (q (w 0x4bc40a49b38912 0x15862b08006902b 0x1a2acc559000d 0x160404e40078abe) (w 0x2762c1809c8abf 0x5e22c0c5ab02f1 0x16c40bc45838b5a 0x8762e9821c82f3)) (q (w 0xbca2d5c60505e5 0x182c17945ad8c0e 0x174e30682f28b63 0x1122179c60f05e5) (w 0x193c22446058c9a 0x181e34184e68893 0x139a305c68509cd 0x1a24273460d8d16))) (q (q (w 0x139e34384e68c1f 0x8722afc6990abd 0x1a64303421d8d32 0x15f633d857c8c0f) (w 0x1642305c68f0c15 0x17c42bf45918c92 0x2762f8809c8aff 0x16aa2c0c6910b01)) (q (w 0x1a4c2cf45ab8d22 0x156634985588b3f 0x16b22c1c6930b05 0x1a342ba45ad8d26) (w 0x161634685848aeb 0x169a2d0c68d0b41 0x1a342fa45a78d1a 0x17d634685fe8be3)))))))) (q (q (q (q (q (q (q (w 0x17da2ffc68d0c09 0x19bc00345f78cde 0x5e63378178800f 0x15e22d8c66f0b61) (w 0x18ec2cd45798c76 0x17e631d85f88b37 0x1852300c63b0c01 0x18ec31a46058c76)) (q (w 0x158631d85608c2b 0x15ea2e9c63b0ba5 0x178c2d1457b8bc6 0x16662f185988b47) (w 0x176a2bbc5e30aed 0x178c2dc45db8bc6 0xbf617e80188b73 0x62151c2a30031))) (q (q (w 0xa6400c45e38eda 0xa9615280188533 0x6217bc2f70031 0x1c2400c43038606) (w 0x18ee3b280188c6b 0x62324c7590031 0x1de400c464d8e7e 0x19be3be80188c9f)) (q (w 0x6233dc7710031 0x1da400c46838eba 0x1a1e3b080188d0b 0x62344c7250031) (w 0x5c18340198d72 0x3e0078306802f 0x178a009c013060d 0x1b7414c43078de2)))) (q (q (q (w 0x112609a84488533 0x18d22f1c1350bfd 0x1bb431d45ff8da6 0x18ee37086488c6b) (w 0x193a324c6db0c99 0x1c04337464d8dfa 0x19be37a867a8c9f 0x1a1233dc6e50d05)) (q (w 0x1ba434346838dde 0x1a1e36b86888d0b 0x26c200cc6b10031 0x79c48046898536) (w 0x5c3ba468b83d2 0x1a363e9800f0026 0x1abc347c5d10415 0x5c40cb81508d23))) (q (q (w 0x1cba0cbc1611116 0x1fc2349c735095a 0x107c43246999042 0x1ae646581f68d63) (w 0x1c2603883590131 0x1452392c5f30559 0x1fd4407845b09b6 0xd8c1b088fe8e7f)) (q (w 0x21b446b81f88eb3 0x75c0c2475d917e 0x3142ad41dd83ba 0x1d96127828c8ec3) (w 0xbca3b4c3f111a9 0x13423b6c3450696 0xc6c15e4771892e 0x1df60f589008ef3))))) (q (q (q (q (w 0x28a46ac4171215 0x235e05b80e901a6 0x1be43e981dd0d95 0x240642b842e91ff) (w 0x1da61df83f10ed2 0x314485c1ed0415 0xefc1f8842e9363 0x20a413383709383)) (q (w 0x10bc320863f10da 0x276e272820a93af 0x161a4eec53b0d61 0x107c1c44007800e) (w 0x200e165880293bf 0x278620e84170d19 0x278e22384ad08d9 0x3c00980170c91))) (q (q (w 0x279e22b84d893cb 0x1f6c00780130c9d 0x1b4033809893d3 0x14ee29d853093d7) (w 0x2624e7c061139d 0x1bc04849ed86aa 0x27c61a5843293df 0xe423b0c0c90ec1)) (q (w 0x20a440f439181aa 0x207e325863f0ba2 0x1d8c3bb849508b1 0x10ca4f9c29b0542) (w 0x145c3ea49f5878e 0x26ea4fbc487091a 0x175411a49f98a0a 0x12541e3873e846b)))) (q (q (q (w 0x97c0bc85e093f7 0x123428a49fd8436 0x232606a88c893ff 0x1dd2500c5090a31) (w 0x1dd24e7c9eb139e 0x1492501c0d301aa 0xdba502c1a5034e 0x1842503c29f0536)) (q (w 0xb3c1c446118b56 0xab413785fa9413 0xe32505c29b004a 0x16e41794a0d872e) (w 0x6940d1820e941f 0x27fe24389fe9423 0x158e24f82a90ac5 0x2d2509c2291401))) (q (q (w 0x1042384007800e 0x69c0d189d0942b 0x286605780e2942f 0xdc41bb82a90eb1) (w 0xcc42364a1b940e 0xfc50a4a1d865a 0x285618582ac807f 0x116250fc41f0fcd)) (q (w 0x12242914a21888e 0xdb45054a23891a 0x289618a84589417 0x145a513c2cf08f1) (w 0x4c31a4a29929e 0x21ea515c00f002e 0xc7415e4a2d872e 0xfb41c5431d85ca)))))) (q (q (q (q (q (w 0x27963a689e4945f 0x1492517c2bf145d 0x5c1524a318a1a 0x174c33484a29467) (w 0x19a63f480e08947 0x5c00780130cf5 0x4744e7467b8f36 0x28d61b0836e939f)) (q (w 0x28de2c685e904f9 0x1a324c0c98101c5 0x82a1edc3e907b6 0x258e403882912c6) (w 0x116251cc59301c1 0xc2c28a81e183c2 0xe5c5044a3b893e 0x240648087ee947b))) (q (q (w 0x199a51fc329085d 0x24ac13e4a418ba2 0xfdc1f885d29257 0x2026404820e9487) (w 0xfc43044a4581c2 0x5c4f44a4787ee 0x107c3c849e98fb6 0x292e35785289493)) (q (w 0x10ca526c41f0ef5 0x9141014a4f869a 0x294e3fa845894a3 0xb4616582d11465) (w 0x1f3c00b80130cdd 0x2956403820a9467 0xad41754a578bca 0x145252dc35914b3)))) (q (q (q (w 0x212c1404a5d8a0e 0xe2a52fc231093a 0x10741c44a61859e 0xd541744a638596) (w 0x22f415e82e694cb 0x258e12b896294cf 0x11fc23c81b902c5 0x259e2c6896694d3)) (q (w 0xb82033c06714b5 0xb82015c2e90056 0xf1c4ab4a5b857a 0x95c4b1889294d7) (w 0x29b6403820e9127 0x29be217886f06e1 0x14c429681bd098d 0x10bc42b852294e3))) (q (q (w 0x29ce03f809490af 0x132253ac07b0121 0x285c13f4a77866e 0x8c41404a1784aa) (w 0x29ee503875694f3 0x10c253ec5a10285 0x233c1b74a1d943a 0x28ec22c84dd0cb2)) (q (w 0x1fca53fc30b093e 0x203c436849f0552 0x28fe51f84328fe7 0x116a50cc05b1431) (w 0x55c1044a7d94fa 0x564106420984aa 0x16bc2b087611503 0x5641634a838b66))))) (q (q (q (q (w 0xc9c23642c788da 0x287650e8a858656 0xa02543c1c302e5 0x54c0b94a898392) (w 0x10541c44a8b80d6 0xaac0578376951b 0x11e4471847a951f 0x145a548c52111c7)) (q (w 0xd4c2214a93845e 0x20c254bc411152b 0x21a54cc4ad0a0a 0x101c08581090376) (w 0x181c353410985fe 0x12b428286288377 0x1a9c40789ba8c53 0x125428288da9537))) (q (q (w 0x18ac33c84d091b7 0x271e02389c6953b 0x2a7e31f88050701 0x1472550c4dd0701) (w 0x786117849503c2 0x41a54fca9f085d 0x20143f84aa380fe 0x2a9e1a784d8954b)) (q (w 0x255e0e6834f12ad 0x240c554c4dd153d 0x15542f982ae9207 0x2046408851c8be7) (w 0x11ea555c3ed0a61 0x131a556c479051e 0x7744a14aaf8676 0x2c41b8423d847a)))) (q (q (q (w 0xe14434846c9563 0x21a643484709567 0x2694450c8a109a1 0x8f446e4ab5895a) (w 0x14cc0d989ac847b 0x250c08f82690522 0x2ade29f853091bb 0x24a640288d31251)) (q (w 0x149255ccaa50b11 0x120c22d4abb9282 0xd9454f4abd888e 0x2b061e08abf87de) (w 0x82c4d881570ef9 0xec41b8477d841e 0x3341c143b18756 0x2b160f281f89587))) (q (q (w 0x1c1a563c549087d 0xf1c5034ac98432 0x2b2e08b80dc940f 0x1cf24bfc97f0bc9) (w 0x95c4104acd825a 0x24f42924acf87ea 0x179c353869504f6 0x79411786071092)) (q (w 0x95c28282a1053e 0xa7c14e8ac2927b 0x2b4e46181f895a3 0xde256acac30eb5) (w 0x1dea56bc0bd0572 0x2b6e2828ad990ca 0x11e256ec35b0879 0x14ca56fc4c1059a))))))) (q (q (q (q (q (q (w 0x3c14c4ae1881e 0x21b41b74ae3802e 0x2b9e209853295cb 0x2b6a52dc02b14b5) (w 0x1a3c3174adb949a 0x24241fa88208d1f 0x2ba614f829d019a 0x196a575c4e90ee5)) (q (w 0x21443834aed9172 0x2bc61cc838c95df 0x2bce42485bb03f1 0x220a57ac3a50ead) (w 0x181c3134883873a 0x2be629b853095ef 0x1dca57dc3bd06e9 0x13bc3914afd89da))) (q (q (w 0x298a580c1e515ff 0x9f2581c773073e 0x2c1e1178b0594ae 0x2122581cb030eb5) (w 0xa8414f85051602 0x19a580c6190eee 0x1ade1a786b7073e 0x120c3b3839f14c1)) (q (w 0x195c275876313e6 0x1dbc3bb8a070c3e 0x1cf2530c7570ebe 0x1adc2198117156e) (w 0x40c14c800f0ede 0x2c043bd8a610142 0x19043ad83c70ed6 0x1ddc3af8a0710da)))) (q (q (q (w 0x2c0452646b78eae 0x1d5c3af8a070d6e 0x22f235bc75b0eee 0x2c0c35b48bd859e) (w 0x2bac57e877301da 0x18644028ad08d6f 0x1d5c35b8a61940e 0x2bac3bb875f15fa)) (q (w 0x2bf649e876e8d6f 0x6ec4474b018e46 0x104c3bd8b038a0a 0x794150829f07da) (w 0xe1a585c73d1613 0xe7456a4387819a 0xe1a56ac29f053a 0x1d6a1c3c29f053a))) (q (q (w 0x244c1c38b0d881a 0xa8414f81e50c1e 0x1102587c3ed0a0a 0x7943074b11825a) (w 0x183e28282a1053e 0x1dca589c91315fe 0x15245774b1589de 0x2c543918afd0e7a)) (q (w 0x1ddc3b98b1315aa 0x14c256ac6b715d6 0x2bae4e9840b0206 0x2bac3ad885d15a1) (w 0xa7c27687570162 0x2b543bd853d0536 0x217256ac7730d6e 0x1d6c3ab8ad10162))))) (q (q (q (q (w 0xa6c14f839d0746 0x234c4de846c8747 0x2b5242ec2a1053a 0x1dcc35b87230746) (w 0x110a1d1c77309de 0x85439146b7824a 0x2b561178800937b 0x1dec117853f0e79)) (q (w 0x22e4307880115d7 0x2c41b98623119e 0xe4257ec29b053e 0x2c0c5264b13873e) (w 0xfb4150829f03ca 0x1c8a526cb1315fe 0x13b4277875715fa 0x1cf41cf8ac90a06))) (q (q (w 0x13a43bb4a4d949a 0x29361d18a4d1593 0x2bf6027839f071d 0x14b2581c04f071d) (w 0x10fc1f180130982 0x2c4e29e876b0242 0xedc2988101087d 0x104c1d1853d1626)) (q (w 0x11643fb84d09627 0x281c1e3856a8fef 0x13b43918757045e 0x1d8a2b5c49509de) (w 0x15ae3bb856b09d6 0x9a439e8b1589d2 0x1cf258bc76f0a62 0x1d7c29f85370ad6)))) (q (q (q (w 0x1d7c3b78b171626 0x2114503456b9626 0x13a43ab8777123e 0xfb4422c29d09da) (w 0x1d6c589875f0ad6 0xfd4422456b949a 0x1cf449e8afe9627 0x152458bc7770ede)) (q (w 0x1dec589875f0a86 0x13ac4e38a669627 0x2c6600482d309da 0xfb458dc121087d) (w 0x244c1b7891f077a 0x7cc307875f119e 0x13a439187570eee 0x1dec58984ef09da))) (q (q (w 0xa6c14f829d0ad6 0x7ce2328a4d0eb6 0xa6c14f80b106e5 0x189c4368af50ad7) (w 0xa7427787231586 0x29340f9875b053e 0x247e1d3875e83e7 0x150c2a48b170ef5)) (q (w 0x21843834af58a7a 0x1cf2580cb0110c3 0x2b42577cb0115de 0x33410585cf1226) (w 0x218439181e504ae 0x1d6c3af891f15ea 0xedc5634861949a 0x2a5c4dc80130772)))))) (q (q (q (q (q (w 0x218439e49b9824e 0x1dac57787771372 0xe8c3af891f15ea 0x218654b8a708747) (w 0x1dec20989af0202 0x1d7c48f8af50746 0x26f439e410183e6 0x2ba448982570c1e)) (q (w 0xe8e14f829d1586 0x2c541f688650e79 0xe8c3bd876f108a 0x1d6c27487770a06) (w 0x229a1d1c101149a 0x189c4368a070ad6 0xe8c1d287571586 0x29343ad829f053a))) (q (q (w 0x33407043a38202 0x247e1fa888e90cb 0x95c3bb85450e79 0x12b44d285290a0a) (w 0x29843ab49b987ea 0x26f629b877709da 0x1dec48488f71371 0xa7c14e876f137a)) (q (w 0x7cc3b381010746 0x252a080ca4d0eb6 0x4043b941f3822a 0x10341cd83908203) (w 0xee61dc88d88747 0x3ea46cc3570879 0x110247bc12d048a 0x23dc39149098826)))) (q (q (q (w 0xdcc2b583bd014a 0x1d5c14d829f14f6 0x23de15b83788ad7 0x252e3b5801315c5) (w 0x10f2247c19d091d 0x2b4c1b949b98822 0x293620283ba937b 0x1dbc530c93d0e79)) (q (w 0x150c2a4877b0eee 0x3343474a7b8a7a 0x95c58681e5070e 0x2b341f684130ef6) (w 0x29ec1f0843b088a 0x13b42b543e18ee6 0x1d6c1c3862710da 0xfb4587877b0816))) (q (q (w 0x1cf43bb87730202 0x1ddc1f1843b1612 0xe1e3b98a7b07c2 0x10f21f0c2311271) (w 0xe1c57f456b8242 0x95c10543878ee6 0x29ee066893983ca 0x1dec10c8b0b10b9)) (q (w 0xa7424189e30e0e 0xf5c526485d91a6 0x293654884c11296 0x29343bd85051091) (w 0x1d8c0f2885d0ece 0x13a427587230eee 0xa8414f850309de 0x21761c387730202))))) (q (q (q (q (w 0x1c1c3bd821914c1 0x13a43918777149a 0x1dcc281810109de 0x27cc2418762949b) (w 0x29343b384e909d6 0x1dcc42e8651070e 0x1ade20986b6870f 0x1dcc57a83870edd)) (q (w 0xeee1eb83ba870f 0x252a080c4070202 0xd5c1c3810106a6 0x4063b983a7070e) (w 0x15742828adb0e79 0xf1c14f80b1128a 0x1d8c24a81010ebe 0x1d5c274877709d6))) (q (q (w 0xe1e277872309da 0x1cf41f683f515b1 0xe1c3ad8b15108a 0x13521c3c1010ebe) (w 0x2bac28e47678cf2 0x233c24a869f0c1e 0xf1c50387230ec6 0x13b43ab84ef09d6)) (q (w 0x4061c381010ebe 0x11fa1c3c5d11495 0x183e1678a6915fa 0x14a2080c1011591) (w 0x4043b7476390b2 0x211603880988203 0x189a42cc96d01bd 0x54c0b6485d94a6)))) (q (q (q (w 0x40608087729297 0xe324f9c0c30419 0x3c41114a07882e 0x292e117827c81e3) (w 0x832526c0b1102d 0x5c31d4a539046 0x29863c48013001e 0x1322563c26b12d1)) (q (w 0x74c44d4ac98366 0xc541d582f29137 0x96c12e88ae959b 0xd061aa834095a3) (w 0x2b4e1e3850510ad 0x9ba358c5410d61 0x255256cc0ab0166 0xd5c0094adb878e))) (q (q (w 0x208c1054ae386a6 0x2ba64028807019a 0x28ce3e7800f1465 0x1462345c68b03f1) (w 0x64c28e4aeb8466 0x6fc19f84c695df 0x8cc57781f6837f 0x372263c80f117e)) (q (w 0x225c2384a37946e 0x22164428380912f 0xe02577c0cd0419 0x23ec29249339266) (w 0x269257ec25715eb 0x189c5614aff87da 0x4cc0988aee9603 0x14141fa852295df))))))))) (q (q (q (q (q (q (q (q (w 0x209e1e388269613 0xa5a585c4ef0ded 0x13b437b4b0d823e 0x1a544dd4b0f8dbe) (w 0x1bfc37985051092 0x4ce09a81330a7a 0x4bc44f886b15dd 0x2bbe5878b0b0daa)) (q (w 0x1524099822f0db1 0x27c2099cb0b0daa 0xd0c17049f1878a 0x1b52587c2a7057e) (w 0x199a4becb0b12fa 0x104c21f4b139172 0x14c40618988962b 0x4c41ce840b13a6))) (q (q (w 0x140a098caef0dc6 0x274e10c8989873e 0x4c258bc3c71299 0x141437386ff0266) (w 0x117c28b83c706d6 0x1bec24a822f0a3a 0x4bc27584e90dd6 0x13b436f86f3026a)) (q (w 0x16ec4038b0b0daa 0x22e435085c10cae 0x2bbc4c486e2825f 0x125427586ea8263) (w 0x1b9c28283c70a2a 0x15142a486ff0df6 0x1bcc10c81310a7e 0x22e435084ed0dbe)))) (q (q (q (w 0x4be368812f0db2 0x4bc276897d0dbd 0x25044d2412f8dee 0x4ce15084488263) (w 0x123a09ac2a10bc5 0xe7c45e42a18642 0x11262438acc8643 0x1fca247c48313c5)) (q (w 0x240cb45e38796 0x1b461868a3a832f 0x29fa36ac1cb14bd 0x18c0cb46d98796) (w 0x158e1e58562832f 0x1b7e38d806b0d95 0x1b8e38d80630ee9 0x1b9e1df83c505e5))) (q (q (w 0x1bae260840f0a59 0x17ca379c14103f5 0x230c0fe45f3825e 0x1bee06688ac8def) (w 0x1bfe403880514a5 0x1fce0fd8aed08b9 0x11ba45ecab901b9 0x1edc51548c3921e)) (q (w 0x25f60638380921f 0x18e62d6863907fd 0x17cc17983c306dd 0x8324c4c12f04de) (w 0xdba4f1c0cf03da 0x203c43683cb0622 0x28ee26185349457 0x4c00780170031))))) (q (q (q (q (w 0x6ac26b46c78d8e 0x103c22041a38346 0x8c428c4a5386a6 0x29fe0898a8894bf) (w 0x95c0f28a5704f5 0x2a26069838c94af 0x148a55cc2cf1351 0xb22566c50b07f2)) (q (w 0xfec45746038c06 0x9ea576c12f07f2 0x1ffa577c6a10bde 0xc3421747ff83ce) (w 0x4bc4d94b0b8862 0x155609785549367 0x1d622acc12f0ab1 0x4bc1374759825e))) (q (q (w 0x156e097855a84df 0x16ca2b0c12f0ac1 0x4bc2da45b3825e 0x16be09785ae8b6b) (w 0x160a2c0c12f0b01 0x4bc0bc4583825e 0x286e0978a1a82f3 0x282a457c12f115d)) (q (w 0x4bc0034a0b825e 0x27f609789fc800f 0x2a0a3b0c12f0ec1 0x4bc3be4a83825e) (w 0x2b460978ad08efb 0x2b62345c12f0d15 0x12e43e2412f825e 0x16a40ad4ad98966)))) (q (q (q (w 0x16c43194b1d8ac2 0x2c862b085b2963f 0x5aa591c0b11241 0x15542b84b2582a6) (w 0xfec294457180ba 0xfbc1df8a6e964f 0x2ca606688bc94df 0x5c00780130d09)) (q (w 0x9bc17946858f56 0x97457a89109657 0x5b257ac1570976 0x3fa014c1730052) (w 0xf320cdc19d0336 0x20520cec5ab0c62 0x18c60fb81f90046 0x20561f983ef0c11))) (q (q (w 0x82a596c1a70979 0x1744597c1e5019a 0x2cce12786231663 0x1eaa59ac4911559) (w 0x140c59a8b37874e 0x1f6a141c2850506 0xa0c3e9428584d2 0x18242fa82c88507)) (q (w 0x26ce4d98524966b 0x236a59cc5051031 0x70c1428b3b895a 0x1f3c14187c3049e) (w 0xa163e984e90fae 0x1f0c14284830f9d 0x13ac3db42838506 0xd42141c7d30506)))))) (q (q (q (q (q (w 0x1a0414842858c22 0x2b4c3538111101e 0xf1c28283f51612 0x127445746118f36) (w 0x1e6e29f852e8d03 0x2b4e38b82190fa5 0x1244141879b0fa5 0x262e4c581f8967b)) (q (w 0x2cfe3eb84e90fa5 0xe7c34286110f11 0xbec28183a7074a 0x1f4c25683050602) (w 0x1f3c5698b3d0fb6 0x1f4a141cb3f0506 0x184624187b709d6 0x13b421983c70f11))) (q (q (w 0x45426b867d0c8e 0xbec2a48685069e 0x184425683050602 0xa0c3ed87cf0fa6) (w 0x77c3638b3d167e 0xc0417d81c30e2e 0x59c2814283860a 0x1f0c2488b1908f6)) (q (w 0x1eac2a483a70506 0xa0c3e18491155a 0xa0e06686fe82cf 0x180a17dc0cd0709) (w 0x59c3e9430184de 0xc161b3860682cf 0xfd408b80cd1125 0xfd456783848c07)))) (q (q (q (w 0x19f608b827e8c23 0x50a363c9db1585 0x13bc39948938046 0xf1c0b3874d0aba) (w 0x13a43eb84ed0f12 0x14f444c49db8fa6 0x12444ed87ab1133 0x124444c49db8fa6)) (q (w 0x89c11685b49133 0x21e643c827a95a7 0x1f5c399822f1002 0x1d340e184e909de) (w 0x13a43eb4b3d82ce 0x2cee2418b3a967f 0x2cf45a0c4ed0f11 0x276c3ed874d04ae))) (q (q (w 0x15720b3c1670fa6 0x156c52349db878e 0xb1406889b4967b 0x2d0e1e38b3e936b) (w 0x14525a2c5a10b5d 0x28545a3c5070786 0x14e0298b029693 0x2682581c4b1115d)) (q (w 0x86438b4b4b819a 0x237e46f8b2e969b 0x2d0639989db1681 0x2cfc5a6874d042e) (w 0x1a842828516969f 0x200444c88b90fb6 0x125438b8b4f0f56 0x1ccc3db8789045e))))) (q (q (q (q (w 0x1d3427784eb09da 0x22663e78b3f169a 0x2d0c4a682251619 0x1ccc27687890162) (w 0x2cfc44c816709de 0x2c3644c8503166e 0x13a43eb84ef1681 0x140c59b8b0d0e9a)) (q (w 0x6a445748999132 0x8ac1b0846f1672 0x251446988290466 0x1a541a58345129a) (w 0x1ccc28a88310162 0x13bc24a8483088e 0x1e241e384eb0f6e 0x14143b5848509da))) (q (q (w 0x1f0c25685450fae 0x12442a487ab155a 0x226429f87db0f9e 0x208c3488528890b) (w 0xfd40668257159e 0x82c04d86308ed7 0x26ec0ac81e503f2 0x1414117891707c2)) (q (w 0x203c35788b90ba2 0x26e12b8b390d4e 0x124423d8153122d 0x208c23588fc8923) (w 0x1dac1fa8acf0c22 0x1972308c0cd04ae 0x7f43e1813b1296 0x1a842e888b90922)))) (q (q (q (w 0x125428285170e2e 0x1eac29e87cf0fb6 0x1e2411789db0162 0x13ac27687330f6e) (w 0x1d3444c816709de 0x13fc27487d7090a 0x2a6c29241679132 0x1fc2242c4ad0a0a)) (q (w 0x9cc40c449190ba 0x19d435589bb09a6 0x197c4698663101e 0x18c628284ad092a) (w 0x1c5e24c8497115d 0x1a4641088230d21 0x1cce12b80cd111e 0x26ea3a6c8f91349))) (q (q (w 0x224413d478995de 0x93c59747ab9672 0x1f0e0538a828f6f 0xbea3e7c7610b5d) (w 0x12e429142fb87ea 0xe5421e44b987ee 0x28d21cac3df081a 0x94c51845238786)) (q (w 0x1f6e1cd89788faf 0x1db242ec3a115b9 0xeac28a48998b6a 0xf043b648f98a0e) (w 0x9ba47ec42f0862 0x145a4a5c0c70196 0x22ba4bcc5090456 0x14144d24a35868a))))))) (q (q (q (q (q (q (w 0x8c40e5827a9537 0x135c0c684d095df 0x1742ba85ae961b 0x22ba59fc18f166f) (w 0x45c5254b41878a 0x2d0e05886fa9497 0x2d362d88633079d 0x2d325a7c3a10879)) (q (w 0x2d4e1968b51861e 0x33401e803b1325 0x2d561ad84409327 0x16925abc14308c1) (w 0xc3426c4b598b06 0x2d665ac815a96b7 0x94e12c82530b65 0x20620b3c1670fa5))) (q (q (w 0xd7c51546658cca 0x28ae26d846e8fa7 0x26d2527c3c9149d 0xca426b49b582b2) (w 0xf42b84b5d8662 0x9bc162838296bf 0x94c5934b619296 0xaa4512836e964f)) (q (w 0x2d8e089805c944b 0xb225b2c35b05c9 0x4041804b67865a 0xf5c1f189e496d3) (w 0x17762ee825e96d7 0x145a29dc2690a75 0x95c2924b6d8a12 0x2dc618785f296df)))) (q (q (q (w 0x241a5b9c0210be5 0xe0c06f832d0042 0xdcc18787f10762 0x175a5bac35f06e2) (w 0x2dde11b85d782f2 0xfec28287d305e5 0x31c2f94b7987f2 0x7f22f9c29d0196)) (q (w 0x2d8a5bdc22d027e 0x8a45b64b63807a 0x1234245884896db 0xc9c19784d096fb) (w 0x2e0625a852896ff 0x1525c1c25d0b5d 0x86c2934b8580f6 0x17dc1574b878a1a))) (q (q (w 0x17de18783cf0c66 0x18ce1e583c30c11 0x2dc61b88b7106e5 0x145203cc1ad00f1) (w 0xc545ad41ad89be 0x2d6e5ae83ab169a 0x242a5aec1f11091 0x59c131490b819e)) (q (w 0x6160b3818484c7 0x250a41dc1671075 0x59c4a8494382ce 0x8ee0b3823a92a3) (w 0x27624d6c1671359 0x59c00749d982ce 0x267e0b3899e801f 0x4a0eec16703b9))))) (q (q (q (q (w 0x59c00b401382ce 0xb460b382d0802f 0x237211ec1670479 0x59c44d48dd82ce) (w 0x59e0b38ae29137 0x2122571c1eb1091 0x14245714b89840a 0x2e2e080890695c7)) (q (w 0x16ca5c6c00f0d0d 0x160411a4b8f84aa 0x2e465688638846b 0x3c5c9c0170c99) (w 0x2e561ab835302ce 0x2e5e1ab835313d1 0x27ec28e818f0285 0x20f25ccc80f092a))) (q (q (w 0xafc1c14b9b8662 0x2e640fa851c973b 0x7d6407849513f6 0xa5414b824304c5) (w 0x8ec13182908487 0x8ee12181d303b2 0x90e00b80131719 0xa4414b81d904c5)) (q (w 0x2e7e44d828c971b 0x5c2ff4ba19076 0x1ac1734ba3801e 0x2e9e1368184974b) (w 0xe0a5d4c22f0a39 0x137c0fb4bab807a 0x2ebe1968ac2975b 0x2ec6021877d0601)))) (q (q (q (w 0x2e4e00780131725 0x2ece113822d0b65 0x1caa5dac0b10e71 0x17e41574bb78162) (w 0x29fc1a884d89773 0xd6c2214bbb8396 0x2efe0588734977b 0x1cb25e0c1210881)) (q (w 0xb341724bc38162 0x9b451d4bc586aa 0x1504096823a9477 0x118624a84608477) (w 0xeac1e383cb0c71 0x24603f8090978f 0x2d6a5e4c05901c1 0x3ac5cf427984f2))) (q (q (w 0x574041805496b7 0x2e7e155855a80ab 0x2f2e116813f03ed 0x26b4075889b0525) (w 0x2f3e51d8184979b 0x2caa5d1c0131745 0x6a40ad4bd18556 0x252c19382f297a7)) (q (w 0x2bc21889c11616 0x252e14e83f501b2 0x42a5adcb5b01f5 0x2f56086804b8096) (w 0x2f525d0c0eb1741 0x3ea5eacba11076 0x77c03b4bd79742 0x2f5c07b828d063e)))))) (q (q (q (q (q (w 0x9ba5ebcba11076 0x14925ecc0a9015e 0x64c0fb4bdb896a 0x1494596827a8327) (w 0x2816502827a965b 0xc025eec4b509a5 0x5440b64bdf96fe 0x63c0a240298052)) (q (w 0x2f860e989ac82a3 0xdfa5f1c53d0c41 0x244c32387f11296 0x65411a494b86be) (w 0x145410d81af032b 0xf1c3f7887d0a32 0x6fc08641af8a0a 0x20be41789ba97cb))) (q (q (w 0x5c404f804501ad 0x1e243ee4be78406 0x8940ff816d0386 0x1a9c59c87c683ff) (w 0x1a3439f806b178a 0xef41eb82bd00ee 0x112c07b80fb063e 0x1de42204bc5892a)) (q (w 0x1b8c028816705ca 0x2f1407680a101ae 0x51c10087dd0a9a 0x7fc3f68be70276) (w 0x1414290850f0896 0x7fe090825704e2 0x5940db81b50219 0x149415f84ab08f2)))) (q (q (q (w 0x28448986af0706 0x83c06b85cf0ba2 0xfb40ff8153009e 0xd7c1b481210e66) (w 0x95c061850506f6 0x51c1008bd683ff 0x88a3bcc2450fda 0x76444d883b1742)) (q (w 0x35c371804f02d6 0x1de43f68203013e 0x1d4442386f9048a 0x7fe1bd842303fe) (w 0x203c356888f035d 0xfd43f886271226 0x73436f8172835f 0x22dc5eb42238386))) (q (q (w 0x1eba3bcc2450fda 0x7fe06181af03fe 0x1e2244dc3d70d19 0x22de11287dd0446) (w 0x22dc0db81b5021d 0x1a320dbc6f912a2 0x1dd418f83d7010a 0x80405180f701f6)) (q (w 0xafc58040858242 0x1f1c457847d0ac6 0x8a411884ab096a 0x88c3c488db1676) (w 0xfe4080835f0fba 0x141412b873307f6 0x7b45cf83728403 0x111c162860717b2))))) (q (q (q (q (w 0x80a111c86d06be 0x1dd405b80e9010a 0x1f1c0af81610442 0x244c30483830446) (w 0x17242e7856316f2 0x1fb41008153041e 0xfb41fc83fb036e 0xd7c09080cd0e66)) (q (w 0x9c428285210202 0x3340d7408584ae 0x2160ff80850f5e 0x77c026802d05c5) (w 0x41c07e8437086a 0x2e845ea8291051a 0x2742016c11f1076 0x1f1c2568b391282))) (q (q (w 0xa344458153049e 0x1b8c01681d910b6 0x1f7424a8945077a 0x1dd406681af0f5e) (w 0x1fb43bc80a5016e 0x1be41af8245023e 0x2143a881ff0a0a 0x185c5dd85b2805b)) (q (w 0x9c0f68b610ac2 0x11644248ae3144a 0x1f1c22382c5157a 0x2b0c3f8832d179e) (w 0x201443f86550cf2 0x1a5434d869d0bde 0x1be41af89bb0d42 0x2ebc31c4085892a)))) (q (q (q (w 0x17242e785631226 0x1b644e641b786be 0xcb423586390ac6 0x2e6c31c41ed892a) (w 0x189c31585630cc6 0x6dc10681ed1586 0x75459241b786be 0x205c02b81130d96)) (q (w 0x147409d836d01be 0x203c106845908b6 0x189c2e885930fea 0x1f1c0db87f10c5e) (w 0x137c26d85071476 0x6843ee8495010a 0x8944a882410496 0x1be411d87510846))) (q (q (w 0x6120f6c7e50826 0x13c0b841ff958e 0x80c04f80d70dc6 0xffa100c37b028e) (w 0x1a7456188f9065a 0x8863288657100a 0x2af422c80270285 0x8845524223888e)) (q (w 0x28ec3e382230ca2 0x16d42c0863d0b3a 0x68404282290462 0xd7c10081ff0306) (w 0x30c0f687ed0846 0x104c3ee84950202 0x1f9437c823b0ea2 0x1b8c0b54085805a)))))))) (q (q (q (q (q (q (q (w 0x80c29a809f0366 0x83422d81530276 0x18bc31385d10fea 0x28ec3e381b70fe2) (w 0x141c10081ff04da 0x125404284df09b6 0x104c0f687ed0fba 0x1f9421181010186)) (q (w 0x205a042c6f9005a 0x5ae1af837312da 0xca41988a9d1585 0x273a0c1c639065a) (w 0x23e20d9c35b03b6 0xaa40c1858b101e 0x44c0b58b29102e 0x29405b81b30d96))) (q (q (w 0x108c1af81470406 0x125437c823b0ea2 0x1dd20d9c7e50fba 0x42c08780e90106) (w 0x1fb40d981ff04da 0x1be4090841303da 0x40404280cd0fca 0x77c3654085805a)) (q (w 0x6de4348ac28367 0x1a543b68ae30b69 0x125436a851d1022 0x28ec3e384470fba) (w 0x1be411289510342 0x45c54f83ed1582 0x27520f6c3c706be 0x2944a28947100e)))) (q (q (q (w 0x2d843b642018406 0x10cc3e380a9015e 0x189c3208a3b1596 0x51c4fd81ff0b16) (w 0x154c24a82010276 0x2b041f681ed0fba 0x1be41af8117153e 0x30c3d783c70a1e)) (q (w 0x74c0ff422184e2 0x9a408f828d03b2 0x884111c751048a 0x28a110c6f90202) (w 0x152051c0b701d2 0x27ec0ff8627173a 0x1254100813b028e 0x1dd437187dd0aa6))) (q (q (w 0x2a7c3f683ed0146 0xd7c066811703da 0xf1c28786f90202 0x88c13882210f5e) (w 0xb43f286f9010a 0x156208868c805b 0x1fc2042c2a91699 0x1b2a051c3f5159e)) (q (w 0xb441a41ed812e 0x16444898b74805b 0x8062e485cf10da 0xb601684f90f75) (w 0x2a42110c94f1331 0x25440ff42238986 0x9064da826e8477 0x92e34a88291671))))) (q (q (q (q (w 0x2ce2171c5ef0cfd 0x20a442489d1040a 0x10c180431f91a6 0x1744402820f1586) (w 0xffe066865b0ca2 0x1cfc21ac5c90415 0x118422d836d09c6 0xd7c05480af07fe)) (q (w 0x2d8c5614437819a 0x164448980dd01be 0x39c04e4461819a 0x158e0c484d2813b) (w 0x84616281590421 0x14340f581bb1461 0x11842e789b08377 0x60c248450d84de))) (q (q (w 0xd7c1e583c306da 0x382248c495019a 0x189c5b0463d9326 0xb140ac88688db3) (w 0xb0442a46e396c2 0x1fb61f983450f13 0x1f2a42ac3c71235 0x2b0a42dc7490a7e)) (q (w 0x45c5944869857e 0x12c40ab846e9117 0x1a0624d8680916f 0x5a016c4ef0059) (w 0xdba46dc3d707c6 0x136c31248c5918a 0x12541b788c5119e 0x1364171827e8c4b)))) (q (q (q (w 0x1ad44a7c113039a 0x15aa4b6c34306b6 0x27361af8625077a 0x1ad456181131035) (w 0xb8402b806b057e 0x25b44e682a705d6 0xe9c066835f092a 0xfb4492881b8e6e)) (q (w 0x1cd439082570e66 0x2f8c31085490e76 0x25b601687390e6e 0x1ce41e386250e69) (w 0xb41af896d0e56 0x1b8e22386e2939b 0x17242c586270c79 0x156c39a81f5144b))) (q (q (w 0x273415488150b42 0x2a7c42a80a9015e 0xf1c080835f022e 0x1ce4066896d0e56) (w 0x9a455b41f5805a 0xa42548c3ed139b 0x9a44a1811f17c2 0x249254ec6d70a7e)) (q (w 0x1cec54e872103ea 0x3344b6872b035e 0x13a401687370e72 0x2162016c02d0e6e) (w 0x231c0d7c373003e 0x15d45ec850d0556 0x111c1e5863305e6 0x7d61af80cd0422)))))) (q (q (q (q (q (w 0x127c4148ae31365 0xdbc46286190942 0x143242cc505088e 0xaac179857717b2) (w 0xfec0fa88590552 0x334108869907f2 0x1492286c35f04ae 0x144c5ab45778356)) (q (w 0x55453648598462 0x149459684bd0bca 0x10c561496d84ae 0x1aa42e888f5041e) (w 0xffc42c896d0d5e 0xd7c05480af17b2 0x33412b869907f6 0x264c16443ff8a0a))) (q (q (w 0x164c40280df1586 0xdcc31186190ba2 0x1a641fd835f07fe 0x12f21ffc0cd04ae) (w 0x1ab410785250356 0xaac1b684610b9e 0x16842fa867107fe 0x18cc17985d30aea)) (q (w 0xfec1af85050796 0x33412b869907f2 0x6ac24f8aec87ff 0x149428a8a1314be) (w 0x1744414869f041e 0x95c3118619119e 0x253c36544618a0a 0x484220834306b6)))) (q (q (q (w 0x1d4428784950a9a 0x14841de88370fba 0x1d4412b869907da 0x1eec3d780cd0426) (w 0x50a25ec02d042e 0xbcc2f785a315de 0x2a3c15486a1086e 0x1254312899906e2)) (q (w 0xd7c282850d08c2 0x95c34c83f907f6 0x264c06f4461819a 0x12f423088368a1b) (w 0x84c3a881010fba 0x118601682170f76 0x116405784a10ef9 0x174443687f506e6))) (q (q (w 0xb04561862f0c4e 0x3341af821103ea 0x2ba2108c4470786 0x12f61b986190306) (w 0x12443f884e30d1d 0x1254066835f0306 0x10da248c3c30796 0xd7c25e41438286)) (q (w 0x26c401d8570886f 0x44c2e880df041e 0x2ba4594862f0b12 0xaac0c180cd0fe2) (w 0x12541af8491086e 0x216221bc3c30796 0xdb45148231168a 0xcac1424491815e))))) (q (q (q (q (w 0x44c13b84d909a6 0x203c33c84911652 0x1fc4313862b0fea 0x10dc12882550306) (w 0x3341af83cb0786 0x2ec45614285892a 0x17444028aef041e 0x23e435086950bde)) (q (w 0x10de066818305e2 0x1a542e8881d1331 0x3343f88ae90c5e 0xd7c05484368923) (w 0x29544a34437892a 0x33424884371292 0x189415582a9092a 0x29f42d7443786be))) (q (q (w 0x7fc106818709c6 0xc0451d804312a2 0x27220ffc6f90f8e 0x8c40e58a7f06a2) (w 0x2d842b086170b66 0x195456181ff136a 0x17bc2e8880511a6 0x23e435086950d36)) (q (w 0x3340c182f10766 0x189415582a9092a 0x104c12a825106be 0x1d440808285086e) (w 0x85c3f287af0426 0xcac26941ff805a 0x8c413988af09b2 0x19e44cc851d0a0e)))) (q (q (q (w 0x1254313862b101e 0xecc05489448603 0xc043f8818303fe 0xaa421b825104aa) (w 0xd7c24a82850c4a 0x33410987510202 0x1f7441a802d042e 0xb410b87bb08c2)) (q (w 0x136c34f85148307 0xaa41b788c5119e 0x2e6451241ff893e 0x20542d0855b0fba) (w 0x2a7c05480af03fe 0x4041af83c710aa 0x60c08b87bb019a 0xb410b82130ea2))) (q (q (w 0x1cea0c1c4f9106e 0x10f41f684130e66 0x44408986b506b6 0xfb440d8734850b) (w 0x1cdc10c87210e56 0x2c72180c183005a 0x3841078a110076 0x17942c485d104fe)) (q (w 0xc043f88ae90c5e 0xdb410883a7050a 0x33408080a9015e 0xb439b82190e42) (w 0x8461de81830e56 0x22bc13f81c707fd 0x8c42f681f50c72 0x28dc2c8832d0452))))))) (q (q (q (q (q (q (w 0xa1406e89751652 0xf2c1e18211074e 0x1c840668101077a 0x1cac01687370432) (w 0x1cd20fac1830e5a 0x7d40c183010922 0x1cdc45381830e5a 0x14f44d741f58306)) (q (w 0xa1612b873b0423 0x86439081f5049e 0x60c395802d0e6e 0xc061f28b1a83eb) (w 0x13ac0fa43b38a86 0x229a0fac1830e6e 0x1cdc0fa83ff878e 0x1b540a144378306))) (q (q (w 0x156c3718735092a 0x7fc40a82f30b42 0x2a454f83ef07e6 0x45c0668855015e) (w 0x249439b414386be 0x10dc080814308c3 0xb439b82190e42 0x1cdc45281f50306)) (q (w 0x7fc45741438306 0xfcc39a84610daa 0x3341af8a9f07de 0xfb457c8739022e) (w 0x94412a83ff153e 0x45c39d8143049e 0x33439081f50146 0xb40c187370432)))) (q (q (q (w 0x226a016c35f0202 0xf459a414387c6 0x37c3f8838307f6 0x60e1af858b0c4e) (w 0x50434582591409 0x188c45c81fd16f6 0x82a0fac5e70d4e 0x79412b82bf049a)) (q (w 0xdcc3ae81f483ff 0x2dfc5e3855c83eb 0x201433c83830fe2 0xd7c4dd86950d3a) (w 0xb43b9822f092a 0x1fc45bf8bc687ff 0x170440286790706 0x157421bc1f90b76))) (q (q (w 0x1dcc1ff84df0162 0xd7c0168495045e 0xffe29087dd019a 0x10c05580b317bd) (w 0x8340fc8383088e 0x22e440288490cf2 0x1a8434a869d0ba2 0x79424a835f1376)) (q (w 0x1fc45bf8b9088c3 0x12461058bcb0706 0x174445c88050cee 0xf2c32d86510fea) (w 0x12541af81e108b2 0x118428384db03ca 0x19e424841e1845e 0x1a742e888b9100a))))) (q (q (q (q (w 0x7941af86a10d2a 0x1fc45bf86388923 0x12f640286790706 0xdb40fc85bb0b82) (w 0x78415484911752 0x8bc1af84610a0e 0x1a720f0c1e5092a 0x12461af8695097a)) (q (w 0x124454984df086d 0xf2c058822f06be 0x10de016855d0786 0x1f8c3dd83ff0a99) (w 0x71c5ee43ff84e2 0x22bc161837e8923 0x79c248868b15da 0x29456244bd83f2))) (q (q (w 0x168e080846089b7 0x23b404d80d11639 0xb22d1c5a303ca 0x33421b46178162) (w 0x20044358b2e886f 0x168a312c7e104ae 0x174408080ab0166 0x1a7433c84910d42)) (q (w 0xb411785051376 0x50425e40ab892a 0x146c2e28b7b0786 0x201433c80ab129a) (w 0x1a8434a869d1172 0x8bc1af85051376 0x2ae24a8101005a 0x189405580cd03c1)))) (q (q (q (w 0x108c016822f0202 0x2d7430c41e18a7a 0x2aca25ec373118e 0xdc228dc3fb0582) (w 0x21b433c880104f2 0x1a642e485cd117e 0x95c0668b2f101a 0x108c016835f0162)) (q (w 0x7843f387df0eee 0x2a4a0f0c3ff0a7a 0x149413d8279899a 0x22e441485e70d42) (w 0x168e0fc85bb117e 0x7bc0f282571786 0x1414016822f0f72 0x2cba2e2c53d0f7e))) (q (q (w 0x95c338c0cd0402 0x7842e287bc8dc7 0x6fc29a41e187fe 0xd5c34643ff821e) (w 0x4cc4da812e8b8b 0x198c48985d303f2 0x22fc5bc86070fa6 0x17342e783fb07f2)) (q (w 0x95c10586990b92 0x794117835f0a0a 0x16444678b74825f 0x4ce2dd85c3100a) (w 0x1dcc05887399002 0xb43f180cd045e 0x1ce23bec1e10896 0x40439cc0b1019a)))))) (q (q (q (q (q (w 0x784225802d045e 0x1f9c05886e29037 0x1df429e881b0eee 0x7860f0844b005a) (w 0x145a329c6530fe1 0x203c30381f7089a 0x4644ab444d917e 0x1df655d89d08dc7)) (q (w 0x95c40dc32d178d 0x201459787f11586 0x33440085bb100e 0x7841af875f0aba) (w 0xb44ed802d045e 0x22fc5bd88ae90b3 0xcb4435c25104aa 0x203448d858b061e))) (q (q (w 0x29340b589751652 0x29bc3de8777019a 0x45c016835f0162 0x226e0f088590f62) (w 0x5c40b2c1b102c9 0x9c48341b182ea 0x246c1f9889f078a 0x22f40b58a6f0266)) (q (w 0x1ddc0588117019a 0x226c22588590f62 0x7860f0802d06be 0x40e5ad810301f5) (w 0x27c06b80090181 0x30625988ae813f 0x2c440084610265 0x126c5688b3088c3)))) (q (q (q (w 0xc94311885987f2 0x50c1b888ad128a 0x8941198103077a 0x1414423809f08c2) (w 0x150405887dd0fca 0xda43b986f90ea2 0xb40f7835f06f6 0x22ba44dc0c303c2)) (q (w 0x146c452c3cb0786 0xd7c24a8447128a 0x35a28dc4ad0a0a 0x284076843d02ce) (w 0x2162082c0fb020a 0x22b44a2862307f6 0x41442cc3bd06e2 0x118411282330242))) (q (q (w 0x14141d3809f118b 0x1cf43a787550162 0xda444d85490a7a 0xb40f7835f06f6) (w 0x146a44dc0c303c2 0xc7228dc50515ea 0x35c004806300a2 0x3ec08280a10872)) (q (w 0x12544a283bd01fe 0x7bc04f835f0896 0xb4282836906f6 0x37c013896e80a3) (w 0x5bc2ce8057028a 0x9740a9813b0b02 0x4cc597820d113e 0x8ac11980510402))))) (q (q (q (q (w 0x1f9428281e508c2 0xa2c14382890fba 0xd7c3b987510a82 0x14601680b10186) (w 0x1d5404f85051189 0x14f4280873d0e9e 0x226c05880510a92 0x7bc1af837b06d2)) (q (w 0x14606181e1005a 0x8cc08f88590205 0x141404f8461044a 0x86429f87b30f5a) (w 0x1d7c3748745176e 0xda406180510f5e 0xb40f7835f06f6 0x113c1b9405183c2))) (q (q (w 0x22fc4368607113e 0x25141e583c30306 0x2c41af84950a36 0x1184119822b03ca) (w 0x6ba04fc505019a 0x16042ce8145004e 0x2cbc44f825d0143 0x8cc04f82010266)) (q (w 0x141406684610456 0x1f74082c7e50207 0x1dcc3a885410162 0x40a0c1c02d06be) (w 0x1cf43a787550162 0xd7c0c185490a7a 0x21a081c1e1005a 0x2e840858107067a)))) (q (q (w 0x7640e981df00c6 0x54c09d828d02e2 0x2cbc106889f049e 0x11841008133044a) (w 0x47c0f280cd013e 0x14fc3d987ad0a0a 0x1ba43a28bb70432 0x14408187af0ebe)) (w 0x1460f0802d03de 0x78402888390fc5 0xa3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25389877416323669033009156),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(20,68915560930597689567289510),(21,118761216065669),(22,6235476935654773530676),(31,13208337187768711176199),(37,8191210140627507470471),(40,636377348754798118591533867093),(41,118761685573767),(42,1117016417613070540),(51,118761014304901),(60,1216014784571498502),(66,20605184120177088693891282883716882498),(72,6494042131851214160008),(77,38388006967746290856239157),(78,8782981583767186716637715365003283),(79,21104030014092485191244339017104769077),(80,17614299395585092280864087229681811476),(81,4685909891720541642774),(85,28082517586495177464164120967149953089),(96,21103786620225480697436294949256937516),(119,122060556427411),(120,104466222637203),(128,67),(130,2832532221092854318830038651043724096952508436),(132,68010157747887788702957702),(151,172884213733463818491512453273054188314646),(152,13245334269153927553118),(153,765078984502325472203953586196),(154,218259904036963),(161,136354543149262),(162,1315106069726666756),(168,1315106070867517444),(173,1324114368627269638),(177,95668787273862),(178,126455716831366),(179,123709689569415),(181,391859901389078548),(188,1806001728584532012),(194,102266259734690),(201,11363685274753373192237),(202,32947139582506186584784942),(203,8523422683936004055175),(204,633897540553135672388972970128),(205,1067474069577007252),(206,262472305979671137239970709570),(209,13577312602188096593959),(214,1711436585126035507),(216,8486331029157569429638),(217,1116998822339616784),(219,31435871780660140451610662),(221,4685968444562810060859),(223,16040902799),(238,869296994543485073),(240,636377348754798118590929870913),(246,74961075454363176883257360),(249,1585329197751713809),(250,11602029736067659083385934140875356967766721724422),(255,60148745390680775588225046),(256,770030744659466993303550083092),(260,1396172513696170031),(264,140204444491966),(270,126035017979635242799349786),(271,9298023808193998979227),(272,7708197100478707265419444872773700),(273,140204444541103),(282,32038895677780574549164076),(285,1148517422460141730),(286,1153027619828285585),(288,8296391996328656499407974377340932),(289,981897982156111924),(293,14056991010046415265854),(294,1400667318371532822),(297,14905541226988472623148),(305,1148524020670759074),(307,1720444882952806462),(311,1842008532686258180),(316,940872213290266487855325290545),(321,227055460081702),(322,75263934161626725033173044),(327,1121523314164293729),(332,80273342496835),(336,16913375373),(337,887298196832829572),(338,896305396087570564),(342,1459212463857246212),(343,1459221259950268420),(350,1026937276964839556),(355,7261909808262209505806627541467175),(356,1468229558850871302),(360,8043748802220791185540),(364,1035945575865442438),(369,3023169),(377,15053020595190753755202),(379,923326993851793540),(381,1540300898059345990),(382,932334193106534532),(384,1153060607929073880),(385,986377388634980484),(386,15385134050510213890067),(387,80273342496875),(392,14020088513049064480837),(399,562167574183426719163234791435327993823314),(400,1121523315238346888),(416,1071978770998018193),(451,1400689310483333182),(456,122060287959175),(458,1013428127954239648),(465,15101255815),(472,1531276106215890964),(473,1139547610023706840),(476,9445746396066468855963),(477,123709958086810),(493,139104865722574),(496,14020088513050473668653),(511,9408875427564709216406),(512,311992929939422362203222278210),(538,228702579736598),(539,1884584492360245422296965744937911296325075009),(548,15053034108739421585474),(550,1032479776197330569059077890098),(560,170161456479579711634997771589311632154646),(578,38388006967746293205024828),(583,13208440776058035019846),(584,111225861386506744799698991),(593,2271899778577775274351287710793772),(594,13429788191944442740780),(596,126456656355462),(604,14093884496543895789647),(606,20272836556412256590050347215369969684),(607,13503584176538181550126),(611,15385147558008279416877),(612,139654017433774),(615,106389641590200916993515552),(621,169334790389813),(627,1909593318791725106),(646,103374595819432220255485959),(657,1531292598890307652),(669,140204712902849),(682,1751936540138848260),(683,2150158270771006118218735340797956),(684,1769950938648330244),(685,1787965337157812228),(686,563000536660975669),(687,126033542186047456325828627),(688,1823994134176776196),(689,111225344864161882049978405),(690,1724931989905834064),(691,15385147558008749203476),(692,14020088513050473570349),(693,1013431976714764496),(694,11843318661460032880688),(695,990895282853150867),(696,2435051291319650533380),(698,3252489),(699,14093884496541143916583),(700,3318031),(701,3350799),(702,3481873),(703,3547409),(704,1751958533056086060),(705,1769972931565568044),(706,3252501),(710,3449113),(712,3514649),(713,3547417),(714,3186971),(715,3219739),(716,3350811),(717,3318049),(719,3219749),(720,3252517),(721,21104030036377520079543816585977675796),(723,3252519),(725,14352044320389790793794),(726,14499618272979467206722),(727,1783483730447679532),(728,14794766178158820032578),(729,1819512527466643500),(730,1842030525603495980),(732,3350833),(734,2213848007115335188500),(735,12950091770787864870978),(738,1117016417277452494),(739,1261037034869424133),(741,3449143),(744,3547447),(745,14942340130748496445506),(747,1427699359885410348),(749,3350845),(750,14462814842529937571886),(753,1878069770868924493),(759,3547457),(760,3252549),(761,30226355566147163803279364),(762,3252551),(763,37480390189264943884836868),(764,3318085),(767,92368775725188),(768,3318087),(769,572010484829003824),(770,3318097),(771,1878068121400131634),(772,14610298737421724516418),(773,1896082519909613618),(774,1945622115810689074),(775,136904701567144),(776,4686022490508124414017),(778,3318109),(779,6235476935654773530645),(781,15384967400829044949012),(782,999903583431557270),(784,140754200305848),(786,76770922008061364721385525),(788,314474553079800153585719427120),(790,9445746396616225038496),(792,888879336213870784220666568769),(793,119688268305299409180672066),(794,1026900988382969956),(796,311992929976338370547801489474),(797,954843394345042004),(798,103374595819432220926590983),(803,3514721),(804,864771401797632064),(806,1134987379439861884),(807,1143994578694602878),(809,1715923140913831958),(810,3449189),(811,3481957),(814,38388006967746293205008422),(816,3449191),(817,3481959),(818,7748766872050630666602952947974206),(820,194065949966344),(823,80273342496880),(824,262473514684107295089815363604),(825,1441249191900200992),(828,3481969),(829,981902380337037398),(830,1441205211435089968),(832,2535581007852476998544656895000622),(833,1035908187637710950),(834,1008926177124515936),(835,810728206269186100),(836,37783101318059662709923844),(837,51177427936563469212387987540404125700),(838,136354073264332),(839,188570405322774),(840,14130777969297078075414),(841,1035926878865449012),(843,14056927951404959334448),(844,4685896380921659506710),(849,3137877),(850,1400652473018236948),(856,140202833797313),(859,9445881507353825247377),(860,19647258416744840498020384),(867,12618969110135272095766),(872,37783433336941040001228877),(874,4612194975767178092576),(876,1030089729150913121985339998212),(879,16644120592),(881,34156139369260889183625233),(883,123314344747336099095494722),(885,1153061707843379407),(889,11363649242107861958661),(891,1535760461839237140),(893,423388948346871828),(895,1860038328989302806),(900,923334691372802184),(907,2292182188181463838263381710028846),(914,1747442840008957956),(921,572025878461734977),(924,32040223960462316295127093),(927,126035128867289459990429732),(934,314473646385412919117069566022),(940,262468981064678267941168398340),(942,15384967400829514850324),(944,218257487486980),(945,38387453493361538668937248),(946,7121289990348714803263),(947,15680241429891399680048),(948,4685909893919564873760),(949,572017632325853249),(950,123314603042287727034376258),(952,111225344864159682825683021),(954,136349240836228),(956,58337460013469434954121364),(958,314473646274736963223181312038),(964,255044968012293734397450125334),(973,1148554810150625470),(981,314474553079777614144354091056),(987,170437120811061),(993,421967749342159459622588177011004198264836),(999,32038969451239472898433028),(1001,15385147574503235821645),(1003,1720444884026400827),(1005,1013430876867526816),(1012,2892057),(1013,37782510954692559136620566),(1014,34155954870289456265691158),(1015,1720444885033271358),(1016,1540282755446382614),(1017,257522057164172478927826354196),(1018,3416421),(1019,279807698323500494243930701892),(1020,1265563178176659478),(1021,3468379737510031573000),(1022,123709488226454),(1023,1387155418501308469),(1024,169330495422517),(1025,140202229817551),(1026,3383639),(1027,3383607),(1028,154485544763414),(1029,279252316102770708),(1030,382840056743985174),(1031,3416445),(1032,37782916796576829731733536),(1033,37783433354953239219109968),(1034,119687567288493311217205314),(1035,153937466621972),(1036,14093884496544566927422),(1037,311998672742916423160309538882),(1038,170432557203478),(1039,1589840493758890006),(1040,1544804497485185046),(1041,1540282755446104086),(1042,170428463489046),(1043,12544348973408069525524),(1044,3383679),(1045,3137917),(1046,139654017376430),(1047,13614260143428863828028),(1048,309521886228302930912586989648),(1049,140202229817479),(1050,16644481148),(1051,1482876),(1052,1157562001754161216),(1053,106115691282594),(1054,13208364209916567396422),(1055,119309091897396),(1056,119309897203776),(1057,9445746394416664912032),(1058,7674768869354546274440),(1059,136350247157824),(1060,1860053722890649650),(1061,1445724207111176252),(1062,1157565308677881920),(1063,1157562001888608320),(1064,1153058408301600937),(1065,2398355979149968146454),(1066,37782510914158511813476372),(1067,38387896273767753061204000),(1069,9482747976646218530880),(1070,8302034753247149031569),(1071,3121461),(1072,77380661330765483305795744),(1073,1445708813008764960),(1074,153937466621960),(1075,141295700901952),(1076,188029843726418),(1077,567608602343815729944972586765678834786324),(1078,3416405),(1079,2892117),(1080,1878030185027371028),(1081,7674638263316085088398),(1082,15503909030),(1083,2892097),(1084,1391648023146627120),(1085,127008090284182),(1086,1720444885033402462),(1087,3449173),(1088,25692699239112873404039188),(1089,136904298913942),(1090,115465033918161135642271766),(1091,1720444885033402430),(1092,29319919473864323226796064),(1093,3579091736499086434324),(1094,1720444884831944769),(1095,1720444885033271361),(1096,3137857),(1097,1315079681447600149),(1098,38387453479834795660148768),(1099,257522661627167870579594543126),(1100,2292174757820739162940200808988716),(1102,990910679573176468),(1103,169330495365156),(1104,14130714927699797540944),(1105,3023207),(1106,2535563671855448907461402672087084),(1107,16711122996),(1108,4685765756189017423904),(1109,2072660),(1110,3468402264857574031380),(1111,262470492037476332793191841836),(1112,2072628),(1113,990895284665188492),(1114,968383332164452484),(1115,13208377720715449483311),(1116,3547445),(1117,14093884491596093440062),(1118,3468379745756368781332),(1119,3416373),(1120,15790975927630359339028),(1121,108210298332288151586324518),(1124,14497276039),(1125,1391648023012311072),(1126,38388006967746293205270608),(1127,3514709),(1128,101166412488840),(1129,3383655),(1130,16980336855),(1131,14429888659),(1132,8302034753247350726816),(1133,123709890871443),(1134,9445881505703014105250),(1135,3210026236890128490528),(1136,227052506890262),(1137,136905171460222),(1138,1607853794636169276),(1139,1391681012522254396),(1140,118761551667348),(1141,1445688469291941908),(1143,9482747966750613733440),(1144,4686035998006323879974),(1145,4686035995257544867872),(1146,3449175),(1147,1031445275444158612),(1148,1711436585126060123),(1149,3137847),(1150,8276094665860639745236720700375072),(1151,1116998822943662096),(1152,38388006895683750760792096),(1153,309514329740872988338164072470),(1154,169328817643556),(1155,262473514794756239832709087236),(1156,9445881507354093682848),(1157,170430141284371),(1158,1441221704109391904),(1159,1026940575633997924),(1160,170428463489062),(1161,3514711),(1162,13134568226422339821604),(1163,1396185707835727910),(1164,1711437685778513980),(1165,3394583760613008392212),(1166,1121513967912951894),(1167,14093884498192760496193),(1168,19647332235247982129446932),(1169,1121502422503948340),(1170,136901278072884),(1171,1531274456680013877),(1172,124825649627337670324174870),(1173,37783433354935644885319712),(1174,16711024724),(1175,37783433354935644281241632),(1176,169337474949173),(1177,3468379744108309430294),(1178,423386198426689574),(1179,1445708812874547232),(1180,1396185707835727894),(1181,3121433),(1182,4686036006802551218229),(1183,7084360464604760604757),(1184,3137895),(1185,1153027619828400290),(1186,37783433354950489835978772),(1187,15200680126069894455316),(1189,1062190941012775684812911058965),(1190,4612100396326377136148),(1192,103915996954786),(1193,1153027620231151800),(1194,15385147558010427047996),(1196,14899970267),(1197,17114562779),(1198,2531609),(1199,102770058244436240212721684),(1200,1387155418031472676),(1201,1860056471401144342),(1202,1860056471401144358),(1203,1265547233580154912),(1204,12752224443),(1205,1720444882952634419),(1208,999903581619536019),(1209,2810165),(1210,391859901523296276),(1211,3210102802481169088534),(1212,1711436585125765173),(1213,7121298999747529801873),(1214,1540282755446358035),(1215,1445703314645237782),(1216,176473763905544),(1217,176473763921940),(1218,2398355979149565411348),(1219,12618144956902162473030),(1220,3791296842547965798877896812522907600360095748),(1221,945879281988109298831693619220),(1222,990912327162527892),(1223,1878034033519509524),(1224,170429872652310),(1225,1540401502701559815),(1226,1540278906014556182),(1227,2398346971950310670344),(1228,14020088513050473963612),(1229,139654687866964),(1230,1715922041267961924),(1231,633902376256405123706014400657),(1232,2398346971950310670356),(1233,7674638264415596716168),(1234,14093884496544566927454),(1235,9445746396066469306528),(1236,1013430327178879174),(1237,127006881923183),(1238,106115557081250),(1239,140754602959038),(1240,20804255763),(1243,13171484235866900856880),(1244,8302025743848535875744),(1245,14020088513050473963580),(1246,25692699239116721896177684),(1247,77378373754333815083688096),(1248,12987079838376621940768),(1249,15503507527),(1250,15502729255),(1251,15503270023),(1252,309521886228293921513503588400),(1253,9445602261633180622909),(1254,140204444467393),(1255,1117007068609527953),(1256,13208364209916567396390),(1257,1153058408234492073),(1258,11438134387407160565782),(1259,314466089898014508338383159316),(1260,9445881505701738938530),(1261,563003285440045109),(1262,140204712845505),(1263,140202229817542),(1264,136354408882380),(1265,170430141087763),(1266,981897982156210240),(1267,911158024905821670478988050469),(1268,1144034165945630846),(1269,936845490254913669),(1270,7637744768020833730696),(1271,6494033124651959435400),(1272,12987016787981436035104),(1273,170434436153382),(1274,12987070831176964505632),(1275,208924121587772),(1276,14020097521898996146236),(1277,1032479775865302696979031826468),(1278,38085074315869460290191404),(1279,208915598762076),(1280,1711436584052031547),(1281,136353871487108),(1283,120411020517526),(1284,127008492945623),(1285,3431436709216217350150),(1286,122060220833942),(1287,11252991316006586122306),(1288,170427591024662),(1290,1459212464192790532),(1291,886461786031288140784654999584),(1292,1261054627055542277),(1293,6896281739058667973788143892611076),(1294,886471457437845056170932953120),(1295,1135029716073300092),(1296,13134568226422474448964),(1297,210015244607582),(1299,15973802199),(1300,940942028867007175288410374204),(1301,13208422760010325221414),(1302,127008023158934),(1303,972895727079120967),(1304,1720444884026376251),(1305,119860593524848),(1306,18777495616067495222851165422361100332),(1308,238046415077384),(1309,140203236507823),(1310,127008492937429),(1311,1585320401323024416),(1312,2941239),(1313,122408425186410819356295234),(1314,279244069765562376),(1315,119688342092277903713206338),(1316,1004420928631717972),(1317,11806479210458210877493),(1318,1261055730124234784),(1319,12987070831176427241489),(1320,869295895300309140),(1321,9445881507354093674656),(1323,4685765761686911189014),(1324,972891882479747205),(1325,8412688191693260423366),(1326,1711436585126035547),(1328,981901280825409620),(1329,14497276111),(1330,972891332254245000),(1331,8412688191692588777604),(1332,127006881939590),(1333,2535581007550171788193751384850464),(1335,29319808824936074953621524),(1336,1153061707776245966),(1337,7674638264415596716172),(1338,6493974569610130817159),(1339,139654017458350),(1340,11806479192864883843104),(1341,1396185709312221237),(1343,1441187618913361937),(1344,1396172512689307655),(1345,51509735027119074660946957828498800644),(1346,13208337187768711651407),(1347,828755251309903921),(1348,122060287959187),(1349,828759099802001447),(1350,1148538315999994054),(1351,1531279404817883141),(1352,140204444229727),(1353,14020088513050138124341),(1354,9445746397715736682656),(1355,1153045214162182304),(1356,314474553079800153585719410768),(1357,14093884498193834369118),(1359,29319919527919614859411478),(1360,1540298698834763798),(1361,7010550965915685666961),(1363,111225344855152483302244369),(1364,37178048044889095121666070),(1365,140754602672223),(1366,136905171460193),(1367,131407076384942),(1368,1531274456545771573),(1370,314473646385435442613838397520),(1371,1148554809076883646),(1372,1040455223679320279),(1374,13134590746619634556964),(1375,3579082731498988896278),(1376,4612122917624860639254),(1377,188022327492678),(1378,169328817643540),(1380,139654017433777),(1381,1261061226339942420),(1382,1720444884026613847),(1383,12655038445049581412374),(1384,314468809833471633322033012780),(1385,15089914069593136472110),(1386,1387177410411634741),(1387,120960776315013),(1388,126452360929359),(1389,15385147560759206117436),(1390,8302034753247350358161),(1391,17114652879),(1392,9445881514501254799550),(1394,1878051627853299780),(1395,1153061708313141438),(1396,227055460081726),(1397,14020088513049064284205),(1398,2576128491667288936085707345477676),(1399,11806479219254303899693),(1400,1121518367436087446),(1401,36875853429412795251048468),(1402,572024229797994543),(1403,1544801748974714930),(1405,12544781312374891642900),(1406,1400689311288770625),(1407,14094316844858177626215),(1409,18777597050402363529304283675741339692),(1410,2398355985747843219478),(1411,37781330218939061262090262),(1412,14093884498193632993367),(1413,1585320401457225760),(1414,13577312605488242360365),(1415,118752692199493),(1416,9445746397716005126337),(1417,2941237),(1418,9445881507354093748384),(1419,4612122914324513988628),(1420,136904701575303),(1421,1153045214564942040),(1422,30830043577577798159613956),(1423,12876304794493026664514),(1424,262463237744553761983627837444),(1425,25692072022796618007199776),(1427,8195039304452742415694799407947820),(1428,423386199433150484),(1429,262470492037476332790507159556),(1431,170430141284405),(1433,187479551041589),(1434,262474119257666047147430658054),(1435,262460819450183652363227676676),(1436,14093884498193834369086),(1437,38388006967746293205024816),(1438,2576128492272046993798198600974340),(1439,2150086464202991532840833551220740),(1440,17614238568165740802326436309092384812),(1441,423388948346871861),(1443,1711436585126027349),(1444,940932357460450251106844975108),(1445,3210026235789811384340),(1447,8302034753247149424800),(1448,307041169819187842248950194242),(1449,2515281263158860604197090915557442),(1450,9445746397716004733073),(1452,32040297616812779986280454),(1455,2619734905938841247748),(1458,1013418780964036744),(1459,1468229559991721990),(1460,3763487110841554223108),(1461,1013431426019229760),(1462,1711436585125814331),(1463,1720444884832075841),(1464,6896266878942124250284575321800708),(1465,30225949706249592599814150),(1466,56831393532348857358355310152226357268),(1467,37480611406061045989883948),(1469,11363649248705133256724),(1470,227056332455986),(1471,13577312604388730724423),(1472,14093884491595489198127),(1473,14610393321808985538604),(1474,7305658333200229924999),(1475,1720444882952626235),(1476,15237560097920202039335),(1477,32040223973969267557703684),(1478,633902376256405123706484179104),(1479,14905446628856175214636),(1481,1135026966690889852),(1482,1135030815786934396),(1483,1144038015041675390),(1489,119860593524904),(1490,972886384317898897),(1491,1148522920823586978),(1492,14020088505352482988085),(1493,12617964804666367746055),(1494,1387176309222187044),(1497,14905446628856040955950),(1498,1135006070466060309),(1499,1008905279020638229),(1500,1824012829767278596),(1502,9445746397715736297617),(1503,98963563388949),(1504,1153045214564942032),(1508,1261025489326317575),(1510,633883637795457573870428749979),(1512,17614319690375003757757909580850020358),(1513,1324114369768120326),(1516,1842018981268070406),(1517,14093884496544566591535),(1521,140204444491960),(1522,8818579617206003564698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152a043c2250ec9 0x27f2081c4230a42 0x2cbc10681078352 0x40e08187e48307) (w 0x10a411981a313f9 0x2cbc5268801041a 0x174445681a383ca 0x19e431188b90b26)) (q (w 0xd7c05883710c3e 0x1f7429087e3078e 0x78401680510206 0xfd45a14103819a) (w 0x1d4c1e3802d0eaa 0x1fc20d7c05103c2 0x201433c80cd0346 0x187c2e885931172))) (q (q (w 0x2c41b886230c32 0xf1c0d785210e9e 0x784016835f0ea6 0x132c4a241a380a2) (w 0xf1c1af85051612 0x21b44148641085a 0xf1c1af83710c32 0x1f841fa86fa835f)) (q (w 0x6ba145c0b1078e 0xd3c21941af87ea 0x21c400431d822a 0x1b3c0ef8123165e) (w 0x190414581af063a 0x188c43685d11172 0x8641af83c706e2 0x77c54540878162)))) (q (q (q (w 0x4542e886cd041a 0x3343f88b290c5e 0x21c43383f503ca 0x68c10c853f0162) (w 0x40c02881e1005a 0x82c22685c880a3 0x1414117835f025e 0x1872081c25703ca)) (q (w 0x334230412f84d6 0x1dcc3f285050fba 0x2d2a0d1c02d045e 0xd6c3658113039a) (w 0xef420981210882 0x1ebc0d187dd0aba 0x2c43f1822f00a2 0x1d444ed802d0ea2))) (q (q (w 0x10b20d1c7e3005a 0x4120f0c37110de 0xb4058877306be 0xd5c4ad868c820b) (w 0x104c0938a530882 0xcfc5e6810c8517 0x1be41458143098a 0x9a42098533024e)) (q (w 0x68c3f18051020a 0x24c414941058fba 0x1b2c13481df0246 0x21b445c8641063a) (w 0x6bc1b887e50c46 0x1f7408287af078e 0xb41af81a30162 0x40a082c7e300a2))))) (q (q (q (q (w 0x206c1b84103819a 0x20144678ac30fe2 0x26ba0d1c5bb0b86 0x20042dd88070f6e) (w 0x104c58d428b8c4a 0x2ac24a8436867b 0x40421180510516 0x3e2055c02d045e)) (q (w 0x2ac39c428b81da 0x2ae016822f0202 0x68e066835f0345 0xe9c090841310c1) (w 0x1bac5b5833c8853 0x27c3aa83a70852 0x1d3c080810500a2 0x282055c02d0156))) (q (q (w 0x227c597820d0352 0x4cc100822b0466 0x79406680ab0e72 0xb4058835f0202) (w 0xfb45de86cc8143 0x203434c81110226 0x2e52055c0cd04ae 0x48419e844307ae)) (q (w 0xe9c05587e70826 0x14401680a10ea6 0x68c40040a1820a 0xb411780b10206) (w 0x8cc08340ab8202 0x2cbc21bc20d0207 0x233c1fa85d11182 0x3341b888ad0c46)))) (q (q (q (w 0x1d140f283c70162 0x284016835f0156 0xcb41f7886a8157 0x2ca4406858b0552) (w 0x334526816b12ea 0x45c01680b10eee 0x28405587b10ea6 0x89c12a8b408873)) (q (w 0x246c19683ef045a 0x25d45948739101a 0x2c408b8439019a 0x2ac3d887770ea6) (w 0x286016835f0142 0x88c4d6811f1719 0x1e6c5578ab68157 0x250c0ec81d304c6))) (q (q (w 0x4dc09c816c8447 0x2cbc21b880084c7 0x22e42e881e5019a 0xd7c1b984378c46) (w 0x27a21cc02d0162 0x293204fc7ad0ebe 0x2e3442481110b12 0xdc4112844f0a22)) (q (w 0x10dc21c8801113e 0x79404f81a30f66 0xd7c31086e90ebe 0x28410c827100a2) (w 0x27e01680b1020a 0xdc421b8521010d 0xd7c058809f078e 0x4140508271005a)))))) (q (q (q (q (q (w 0x2cbc1278952810f 0x33439c8201044a 0x28410c80510202 0xb40588087020a) (w 0x8640288620810f 0x1b3204fc1050142 0x33445e8115047a 0xfd40d1c0b10dfa)) (q (w 0x144016809f0f62 0x21c08280a10432 0x8f610c86208403 0x27c3d88a910345) (w 0x86404382010fce 0x414028802d0142 0x21e4a088ba80a3 0x135a04fc2bf1355))) (q (q (w 0x9c1b940a1869e 0x22fc43681fb16e2 0x4640e6827e820b 0x8061e289068347) (w 0xefc07385950b39 0x157c1168227028a 0x7ec1b88003019e 0x22fc436810503f2)) (q (w 0x25a067c35f03ca 0x2141b844378102 0x2f42042c86d06e6 0x9c2fb44398552) (w 0x21b40fd837306e2 0xd7c10585c9117e 0x4100444d83ca 0xd7c43680cf06e2)))) (q (q (q (w 0x80634787f0819f 0xd3c08c88630345 0x151c1fa87ae889f 0x1186287875110ce) (w 0x15cc2cb809d0ab1 0x89c45c86f300ba 0x2761b989bd0c46 0x27415482ab0aad)) (q (w 0x162c06e80df0226 0x7d204ec0b1010a 0x10e427184df097a 0x125c24841f583d2) (w 0x9bc2ad82f30b5e 0x8b411388b90de6 0x10e41b989bd0c46 0x21404e8677018e))) (q (q (w 0x144287835f03ea 0x37a04ec02d0162 0x32c2c586271756 0xd7c04e808503eb) (w 0x118405887730a1e 0xfe41fd87dd005a 0x1443d785390fca 0x5142cf8572813b)) (q (w 0x37c089801f00ba 0xc2fb414581ba 0x21b4082837306e2 0x258411681450b16) (w 0x2c4099835f03f2 0xdcc5a883708007 0x143c0f28002820b 0xfe401684610ee6))))) (q (q (q (q (w 0x1443d785390fca 0x21b40824003813a 0xe0668002813b 0xfe4001809d03e9) (w 0x1ebc29c87e507f6 0x2c43b9850f06be 0x39a001c02d00a2 0x7a42af81f9044e)) (q (w 0x16641b982ab04de 0x162c37388bf10da 0x2c43b980dd1236 0xb41af80cd022e) (w 0xc23083ef07e6 0x71c26c409d80a2 0x25841138457115e 0x7940588b7b03f2))) (q (q (w 0x22fc436867906e6 0x162c2c783c5084a 0x27406580dd1236 0xb4058877306be) (w 0x118408b83ef07e6 0x27602880030fba 0x162c43680cf06e5 0x2c43b9835f01ba)) (q (w 0x45c1f783f3005a 0x274028800308c2 0x18545934003819a 0x2765a883cf0966) (w 0x18140fe835113cd 0x149c129827504ee 0xaa404e82f10a16 0x19e43568b7b06e6)))) (q (q (q (w 0x244c08988b910da 0x22f431786270c56 0x143c1af87f1115a 0x33401680b100a2) (w 0x12cc116898a819f 0xdcc1878b51013a 0x189c489886d0d5a 0xd7c3f888ad0266)) (q (w 0xb428780cd0162 0x151c3a887dd019e 0x1443d785390fca 0x223204ec7730006) (w 0x1b7c5b240e78a16 0x2dcc07181130d96 0xa9c06380cb057e 0x23d41b98b7506fe))) (q (q (w 0x1a9c354859310da 0x27417780e70d5e 0x1f943a887dd019e 0xd7c3d785390a8e) (w 0xb4058877300a2 0x2c4445409d8006 0x31e04e8003005a 0x175426884b30b55)) (q (w 0x2e1c0c7823708ae 0x79405881f912c2 0x1ab41b988bd0856 0x244c45c886d0cf2) (w 0xefc31786270c56 0x1dcc45687f1078a 0xb4001809d0162 0x1f74287886706be))))))) (q (q (q (q (q (q (w 0x31e0668051018e 0x33e05881171179 0x63c11b825d0bad 0x1ce4410889f170e) (w 0x18bc48988b90d5a 0x143c06788670fe2 0x31c06680cf8ee6 0x1440168003013a)) (q (w 0x95c04284348007 0x7941af83fb07f2 0x2760e68aa6810b 0x1132063c251171d) (w 0xaba073c3f904ae 0xea45a941058be2 0x1a340b589751236 0x1b2c1ab83530226))) (q (q (w 0xd7c1f68b550882 0x48406687730a1e 0x22e440041338f5e 0x80413a862f028b) (w 0x7940588b290fe2 0xf94099416b819a 0x4ce0b580b10f5e 0x22fc2da822d1001)) (q (w 0x162c373825104aa 0xfcc0fac80d1236 0x4cc13bc1171596 0x1441af80cd02d6) (w 0xb405880030ee6 0xd4c4ac868c855f 0x49c1f6844106ae 0xbbe3d783e50f5e)))) (q (q (q (w 0xbc610d818f16ed 0x834400889f0352 0x80431785d11172 0x79406682ef0fe2) (w 0xb400180510a1e 0x1f921e7c2af0ea2 0x10d61f683f50a76 0x45412781b30525)) (q (w 0x10d459482010222 0xf3c0f280cd0492 0xc05882af0ea2 0x5d2001c051005a) (w 0x21407341b380d6 0x2c4073c0cd010b 0x1d7c2878839005a 0x1442a185370f66))) (q (q (w 0x5ac41c42018006 0xc01682010a1e 0x7d4565420180a2 0x1dec05880cd022e) (w 0xd7c1fa83f3109e 0x14429b850f005a 0x5ac0fac2010006 0xec59f42af805a)) (q (w 0x200444f83730042 0x22e4436820d01be 0x96c12e85d10b26 0x1a6408a862f0c4e) (w 0x7940668b290fe2 0x7d405882af10ce 0x143c016835f0402 0xfb418041f580a2))))) (q (q (q (q (w 0x39c0b54201874e 0x40430b850f005a 0xfd40b540e780a2 0x5aa073c02d01ce) (w 0xd7c13b42018402 0x3340b580b10202 0x9dc10087b284ef 0xec45a98ac28403)) (q (w 0x21b4489837306e2 0x93c59785c90b9e 0xfb413b82010a62 0x39c08080b102d6) (w 0x144287802d06be 0x25da028c1f50006 0x11ec23c8153057e 0x80641d829281cf))) (q (q (w 0xdca157c4ab1559 0xf3e436889f08aa 0x1fc431786271172 0x10e6058835f019a) (w 0x10b2041c0830309 0x79439844418c82 0x118c3dd444d8c0e 0x124627887ba88af)) (q (w 0x1eec21c843505dd 0x1f4438d800309e2 0x33a177c8b109d2 0xc2a387af0872) (w 0xe38d80cd0fa2 0x118400188350e6d 0xe177850f09d2 0x33e44f81511001)))) (q (q (q (w 0x122c22641518b3a 0x13c437642ef891a 0xc2748750886b 0x1d7422a81fc8007) (w 0x10e631786271172 0x3fc07680750d19 0x22444b5407581f6 0x27e0a9809e81f7)) (q (w 0x2af2135c26b174d 0x12d4060444d936e 0x11560e38bb28183 0xc8a230c4af1605) (w 0xfa41ac832380e2 0xa1f4c4a70566 0x1ebc29c87d10266 0x129e08c88888267))) (q (q (w 0x7e207dc0fb1241 0x12f60f2825710f2 0x282a262c39b1571 0x4841ca4501861e) (w 0xa7e14f8758872b 0x2cd2288c4830c61 0x84c3bc429d853a 0x14ce24386808a37)) (q (w 0x118229bc4870e2d 0xd9453744618912 0x6ee12d81ba8a73 0x2622226c4830899) (w 0x47c28d429f853e 0x10a629e84288a37 0x1744246848b0c19 0x7940b58b2f010a)))))) (q (q (q (q (q (w 0x28c080825706be 0xa9c57d4085819a 0xc3e882768147 0x5ae27487af09d2) (w 0xc28780850fc9 0x108c09984e90e6e 0xe274873702d6 0x2da202ac40700a9)) (q (w 0x1f72042c4b3095a 0xd4c007413389d2 0x2904238416b86ae 0x108426083408a77) (w 0x157e47085888aaf 0x2a52001c4f50005 0x3ec13e4573881e 0x6dc271897681f7))) (q (q (w 0x24dc0d141b7819a 0x155a271c119069e 0x163431e4557859a 0x17a42cac807100a) (w 0xe1c10445998bca 0x1cda1c3c2570976 0xe27480030162 0x16d22cfc0590d95)) (q (w 0xa2eac1cb038e 0xd4c4dc400389ea 0x175e2e88a7a89eb 0x3722fbc0c31271) (w 0x50434546058ff2 0x372306cb7b03fa 0x48442e46158fd2 0x9f422a827e8c2f)))) (q (q (q (w 0x3fa30ec25308ab 0x2da230fc06d017a 0x72c1294621807a 0x18365d9860c8c4b) (w 0x189613e86250501 0x2eca22ec02108b9 0x5de30e862502ee 0xbaa30ec1c50cf9)) (q (w 0xd9c58e462b86b6 0x1bfc04f88848c63 0x2e42b7468185f6 0x1a2e05c87748adf) (w 0x1bfc1c0825d0c61 0x334080880515d2 0x7f40c482808c63 0x20a4340468f845a))) (q (q (w 0x1a061fa80cd100a 0x149e2e886af0a4d 0x12f2376c0031155 0xe1225ec22d0396) (w 0xe8447b46f98086 0x1bfc37c86308df7 0x5a318c805019a 0xfcc31046f981de)) (q (w 0xe02310c3810706 0x1ce61fc871786ca 0x1aca3acc36712f9 0x1ec0494765839a) (w 0xc5c19b80128127 0x3744ae8ac48ef3 0x834270853a8ef7 0x6de0db84e512ee))))) (q (q (q (q (w 0x6da29dc0cd0ef5 0x1a9459741b7819a 0x136026810e8d4b 0xa0413e81cb018d) (w 0x1ede06683808f37 0x20f21e8cb1f07a1 0xa723f4c4af0582 0x1fe61bf83810082)) (q (w 0x6ca40dc4ad1599 0xec2ad41b383be 0x174c5d9879a906b 0x2b4053826e909f) (w 0x10de1aa843690b3 0x16a228dc0bf0a35 0x7c455e45a98c02 0x13841be846c83e3))) (q (q (w 0x18c034866e90bb 0x171c0a0845c90c3 0x1bfc234838488bb 0x12417045c7900a) (w 0xb141c2404985d6 0x4ac56e48638196 0x24a4103847290d7 0x77c4bd420791a6)) (q (w 0x18445678aa088e7 0x1c7a308c3f5019a 0xe6c1c4486f84ae 0x222629f850290f3) (w 0x168a445c0b101b9 0x1df22d1c50503ca 0x26fa3bec25d02ae 0x127411a41b5836a)))) (q (q (q (w 0x14141e185190a2a 0x226e17184d4911b 0x2d521eac3d51635 0xb2c1c448c1824a) (w 0x231e001870c918b 0x2316204839b1189 0x23b61cd84091529 0x2982463c8c70e15)) (q (w 0xf5247bc67b0006 0x103418043d58806 0x151e2a3839b0603 0x2bc071802106ed) (w 0x1904436864b0b26 0x24a61ec895a920f 0x372498c1111719 0x6da00ec0e1003a))) (q (q (w 0x2bb249bc159058a 0x9ba4a0c2310452 0x201c2c689b1003a 0x10c24a4c5e50bd2) (w 0x162431f80e10112 0x3824a7c0cd15d2 0x26c4107801d106a 0x293c32585d10b26)) (q (w 0x16d44a783f305e6 0x8c411481c50b5e 0x334560827d04fe 0x293c01d8b2a838b) (w 0x83c1f9801d01c2 0x2ba42c686471362 0x17942f485ed100e 0x7160668ac1038a)))))))) (q (q (q (q (q (q (q (w 0x37407180391435 0x8fc0784039951e 0x8fe1e082f281e3 0xe2241ac03b1641) (w 0x19ac252494f854a 0xd2c3b844a58b6a 0x1dc623084d08cd7 0x11fa352c1e50d49)) (q (w 0x1b9416789578272 0x106c20a82428dcb 0x25ae117827a8837 0x4400680150bfd) (w 0xff62df83fc92db 0xdc22dfc3e311b1 0xf7431648d986c6 0x16e62dc81ce8c5b))) (q (q (w 0x14ca4b7c25b1461 0xb1c237497d84ba 0x11be1e08a5c858f 0x4400680150ee9) (w 0x98c03581e29313 0x245437941e382e2 0x24560a088bf0fea 0x26224c5c4e90df9)) (q (w 0x125431a49ab89d2 0x3400a86fd09d6 0x78a4d7c9890022 0x60409c813702fa) (w 0x78e276863a82fb 0xd3c08a8a6b0dc1 0x1ac0e1801909da 0x25b410c817104c6)))) (q (q (q (w 0x5427486fd135e 0x4e409b8011001a 0x276c0f141379312 0x1b4c0be82170d0e) (w 0x4dc32489890dfa 0x26ac00a8011001a 0x78e2768988826f 0x1bf434184830869)) (q (w 0x1b8413b89db0dca 0x5f410b868703c6 0x1bc4008800d002a 0x17fc4c48271026e) (w 0x5f6008800d002a 0x234441682dd1111 0x1b4c556821908fe 0x13ac31a84830dde))) (q (q (w 0x262409b817d0db6 0x4e4008800d002a 0x152411e41378302 0x78e4b98ac282fb) (w 0x3400a817d0bfd 0x8f609b86e90022 0x60429e882d12ad 0xcf2131c1370dd2)) (q (w 0x2c4117894d077a 0x13b4343882d0dc2 0x8f432484ef08fe 0x60409b86e904c6) (w 0x4400680150272 0x4dc37483a71316 0x134a0c0c13908f6 0x120c2568505105e))))) (q (q (q (q (w 0x1b7404d4263892a 0x8f432481810d06 0x8f6008800d002a 0x8f438081810851) (w 0x13bc34381370dd2 0x4400680150dfa 0xdb428e413789d2 0x73408982808303)) (q (w 0x3409b8774847b 0x2422006c011002a 0x37a008c541024e 0xe741c441378076) (w 0x54c240868284ef 0x34152887885bb 0x45c342436d881a 0xbdc17e830306da))) (q (q (w 0x107c1c9436d801a 0x10d60f28b068853 0x1a34152839f13bd 0x3417b830305fa) (w 0x1b6e1cf894e8903 0x259445d84ab05b9 0x20a400682a5112a 0xb7612b827f0bca)) (q (w 0x1b6e00683ed0db5 0x73400c839f1749 0xa8c2ff86db05ba 0x193c1b6800d054a) (w 0x158216ec7750902 0x13221b6c0a9015e 0x120623f84790372 0x3415282fd0a42)))) (q (q (q (w 0x1b7627787748db7 0x1824370c5f5058d 0xd141a583610dcb 0x251c54c894511a6) (w 0xf1c2418447092a 0x18ec31a85050162 0x13a427684eb0c9a 0xc0c14c83070d1a)) (q (w 0xdec00682f705fa 0x1a1c36d8683095a 0x103413b42998dba 0xbf414c8685054a) (w 0x1dd4006830305ee 0xc1e03f89ac8533 0x273231ac4ef0d0d 0xa643278683883e))) (q (q (w 0xc0c17e82dd13ca 0x9da14cc00d05ee 0xa643ba42778816 0xb7603780f68533) (w 0x15a4119813f1759 0x1b7627687748db7 0xb9c374c06b06b9 0x13ac3ba46ef85c2)) (q (w 0xbf417b8303121e 0x23dc27e46f1801a 0xbf417b83030532 0x24c452644fd801a) (w 0x1a7c29f851d044a 0x233c10c864f0b26 0xdc44f285050c46 0xf1c05889db128a)))))) (q (q (q (q (q (w 0x125427e83a70d0a 0x17fc0f786f10896 0x193431d867b06be 0xc0c14c86dd11ee) (w 0x13f600682fd05ee 0x8bc11e81131301 0x5f400c86490162 0xb9c377805700d6)) (q (w 0x23dc32684fd0d1a 0xa8c2ff86dd0c76 0xbf41818299054a 0x1dd431a800d05ee) (w 0xa661278aaa8033 0xe42151c4090721 0x13741c142a58806 0x13f6259887c85fb))) (q (q (w 0x1a2ffc0a70ab1 0x1e080890b165e 0x6219ec53d0679 0x5c31aca33001e) (w 0x2c520b3c35702ce 0x15ca31dc3a70a7a 0xf5c3c88a610a7a 0x19261d383e307be)) (q (w 0x2002030c0610125 0x296a049c35f03c6 0xf1c3f341e3859a 0x19ee1e484328c9b) (w 0x382342c12913d9 0x1b76066890512ba 0x201435082fd0a29 0x382378c5bb1172)))) (q (q (q (w 0x137c4dd455f8abe 0x22e434e81f70e03 0x125455e865b0cae 0x34c06a864e8eeb) (w 0x11e419d83888c9f 0xce419d838a905f 0xf9c1ec800e8673 0x21e6196829c8677)) (q (w 0x16dc0658bc903a1 0x6942d985830ac2 0x1bea065c28104fa 0x87c07f41a587be) (w 0x100c1c640f981f2 0x5c402981b0843f 0x6c61ef8b4e80a7 0x1bee0c5818903f9))) (q (q (w 0x1ad2248c4e90921 0xb2c007488980d6 0x222417542d185a2 0xbd419b81e29113) (w 0x90a0f1c4790902 0xcd61da83350632 0xa0c1dac9c50709 0x2cea468c0cd100a)) (q (w 0x145a131c2631396 0xa54112824f0496 0x125413181c3052e 0x664297424b8a0a) (w 0x98e11888a48333 0x123a14ac4b31149 0x2a1c381452f8a22 0x291c28589a491ef))))) (q (q (q (q (w 0x142e2fe85f50b5a 0x16b64f88a1d0dc9 0x230a2fec6e10b5d 0x29c2370c5d10cc2) (w 0xe2416586e5859e 0xe6c461c53d0816 0xe9c22581e29213 0x243e49284ed059e)) (q (w 0x92a492c17d0e05 0xfd4456424b824e 0x253e2418a209263 0x123c3974957892a) (w 0x254a4aec2bf059e 0x254e39b853f04d2 0x26b44a181d30e05 0x1cdc29f86d712a6))) (q (q (w 0x2596491873692a7 0x254a14fc999053d 0x1002491c7371246 0x254e1b083450696) (w 0x1aa24b6c3450801 0x1b8629286af0dc2 0xa24b9c4eb0e6d 0x20b4564802982f6)) (q (w 0x2ab40f1828f059a 0x1cb4241872f09da 0x2594491873712e6 0x25740f1428f8e06) (w 0x2664394869511a6 0x13b439383c7005a 0x1cb439d85050e62 0x142c1634965914e)))) (q (q (q (w 0x25ce46988290a17 0x20c434a834b068a 0x1c8c1e3802d1332 0x111c24a85050e62) (w 0x262627687269303 0x259439786931302 0x1cec381828f0e5a 0x13ac39b88a71246)) (q (w 0x1fba147c7350e6e 0x3b408646918d22 0xfd4066865292cb 0xe7c1e387290a2a) (w 0x14143918533107e 0x1cd41478737114e 0x248c39d825d04b6 0x252c34f888c8ca7))) (q (q (w 0xe7c39480cd115a 0x1cc41e083f1107e 0x97412d8737114e 0x10b41e3883e911b) (w 0xfdc43e86ad0c8e 0x1cdc45384b3068a 0x9c444686529297 0x1cec14787351296)) (q (w 0x33434846539246 0xe7c394888d87ea 0x229c491873b0ca6 0x1caa147c28f0e6e) (w 0xa3e39b828f124a 0x10ca329c4ab10f9 0xb7c1bc49238c2a 0xa34183810c85bf))))))) (q (q (q (q (q (q (w 0x24961a98242860f 0x1caa4a5cbe50a69 0x1cac18c892507ae 0xcd417f86e4924b) (w 0x275428a46e5951a 0x18bc31385d1101e 0xd7c06688a70706 0x1cd424a84ed0e4e)) (q (w 0xcd41de84eb0e5a 0x1ca415f8737114e 0x2b942e449818dca 0x58c377820f054e) (w 0x2c64066847f02a6 0x24942118319077a 0x29c41af824f0e6e 0x14c429681bd05fe))) (q (q (w 0x26043728729066a 0x7120b1c7371312 0x11a458e452d822e 0x83c5618a110086) (w 0x2a4381802d019a 0x1cc4391835f06e2 0x21b432585d10e4e 0x1b9631f88050c82)) (q (w 0x241c372839f0e51 0x93c1ec872704fe 0x192c2f783350a62 0x58c1a183bd0866) (w 0xa3c3908737124a 0x24941478721022e 0x1b961cf873682c7 0x38429281a71069)))) (q (q (q (w 0x20a413f89b1041e 0x18fc2f785d10b26 0xf6439389f50c96 0x23cc00d82310452) (w 0x30c069830304ae 0x1c8c3728391071a 0xef41a186d70e62 0x58c39d8505066a)) (q (w 0x249408b8737114e 0x1cca372c28f0e42 0x1b9439486ef87ea 0x1cec1478721124a) (w 0x58e39b88a702c6 0xfaa1ccc3990711 0xc64211816309da 0x1cdc45389250a1e))) (q (q (w 0xfd42b2891e82c7 0x45c39046e5877a 0x9ac0864835851e 0x89407b806f011e) (w 0x2a7c1f986890a3a 0xdc401280a5019a 0x1904436880f06de 0xd7c08e88350866)) (q (w 0xef436b83d90e4e 0x1cd41db83a9066a 0x90c372873b06ba 0xd0c453828f0e42) (w 0x249421183190e6e 0xc7443b823c811f 0x12fc233820c8d13 0x1354371866d035a))))) (q (q (q (q (w 0x160c2e8880f0cf2 0x192c32086450a66 0x71418e8ac104aa 0x1a241188229019a) (w 0x1c8c1aa86b5039a 0x1c841de83430e62 0x153c290808f064a 0x143c4928423051e)) (q (w 0x45c39b8163114e 0x249414787210e6a 0xccc1cc83ea811f 0x2ee20b1c31905fe) (w 0x25543cd84950936 0x1b407b82251022 0x1c9c39a835d023a 0x164c56580a509da))) (q (q (w 0x10cc32586410bde 0xedc1de83430e62 0x34c181801b0186 0xe7c1c886d7071a) (w 0x90c1478721022e 0x108c047872902c6 0x1cdc453850f124a 0x9fa047c319066a)) (q (w 0x12ac29a824f11ee 0x58e238846d02a6 0x71639384ed0e6d 0x12b446988290cc9) (w 0xfe01f8a808607 0x11b2199c0d30d0d 0xcd62708389057e 0xe4a1aec81d16dd)))) (q (q (q (w 0xd6c35b4399859e 0x10a6167842887d7 0x16b2233c41f0e75 0xce41a044719382) (w 0xd0604082428673 0x110e221808f087d 0xbaa25fc8a309a1 0x354199408f811e)) (q (w 0x90a2d6c38d0667 0xa2a121c4030812 0x1ec04a428b87b2 0x7744d688b280f7) (w 0x203c514409583ae 0x6f426441d78fea 0x94c18a85d2837b 0x149428b851907f6))) (q (q (w 0x20a43508acd10fa 0x77628285bb1172 0x1822ffc0ad0bfd 0x84156406186b2) (w 0x138627087f2855b 0x1bd2332c0190cdd 0x2ec332400d801a 0xc3cf40bb816e)) (q (w 0x2f6c4a0466d8f1a 0x17bc3e986ad04f6 0x141431786271226 0x65610d81948cdf) (w 0xb2616485a917a5 0x156c05a8137041d 0x83209bc5850ec2 0x145a2c2c20b17a6)))))) (q (q (q (q (q (w 0x636118827b031a 0x83a1b9c6f706e5 0x9361af80cd049a 0x26a078c26101e1) (w 0x121c252409b927a 0xb5616a882e894b 0xb220cac4870329 0x4a404a42c98086)) (q (w 0x16a605c889c812b 0x3e6150819b01f1 0x66e1eb84071781 0x2c42150c23114fd) (w 0xeac28c46878a82 0x102c1c443ab8a0e 0x36447a83808d13 0x12b44d288570d52))) (q (q (w 0x3245ec40d987ea 0x2a7a35bc0e301c2 0x1b9608b86d7819a 0x1b5e1e3835f0dad) (w 0x18237ac5051331 0x1bc07e406180e2 0x2b0c43c83808def 0xfcc164481d819a)) (q (w 0x20be0668ac30702 0xc061ce85430601 0x79410589cb03f1 0xd6c1dc8108906b) (w 0x123c3ef4109972a 0x1ef415f82cf0f92 0x198c1ce84eb0712 0xe3406189390b9a)))) (q (q (q (w 0x1f9a1dcc39d081a 0xee61ce83b91186 0x229a43cc3e31725 0x228e276878f0162) (w 0x1f5402884830fbd 0x13b43c784eb0f7a 0x35a459c17d0ea6 0x174441240d78016)) (q (w 0x25d4049862f04ea 0x13ac53382bf1586 0x229c0be8753074e 0x9d6276878f06be) (w 0x1e8413a800901ad 0x162c45f83ce81af 0x14406b805701be 0x1ef43ea87a106be))) (q (q (w 0x1d4c276878f09d6 0x1d4c1dc88a702fa 0x214206bc8a702fa 0x35a13ac7531072) (w 0x220c06bc71d1146 0x1e84459871c8773 0x7fc0f143cf8772 0xe9c5f182750fce)) (q (w 0xd7c45384eb0846 0x7fe3d084ed0f1e 0x424222819b10f1 0x13fc58c8121152e) (w 0xf3c3e483a703fe 0x35e38e80d70772 0x30c06688830f41 0x1aac1ae40d781ae))))) (q (q (q (q (w 0x95c33386630ba2 0x44c0e6890c8213 0xb8418d8a5a8337 0xe9c29e83ea83ff) (w 0xd761ef8ad684eb 0xeea1dcc5bf05a1 0x45436643bb81da 0xfae2358884879f)) (q (w 0x252a41cc0d70fc5 0x34444b487981da 0x17b44274883858a 0x16441f98255078a) (w 0x205c594880d1236 0x45c29c835f019a 0x1f8a29cc7530162 0x26b240bc7bd09d6))) (q (q (w 0x77c0b98297036a 0x7cc366806b0252 0x1bf43f888050c7e 0xfd43f1871d0432) (w 0x6d606688390f62 0x10e4366822508e5 0x1a643f88115049e 0x6d40fa80cd1652)) (q (w 0x20e43d887d507ea 0x86440b87df0162 0x20d20dac7e30e3a 0x44431785bb0ba2) (w 0x2c459487f111a2 0x2a443f141f5819a 0xa5c0fa8222852f 0x8640da87e710ce)))) (q (q (q (w 0x1c743f186fd04e2 0x1ddc3ea87df0a72 0x1f8a0dac8390f62 0x9f20dac1b5114e) (w 0x1db433d41f584a2 0x23f41f983ef05e6 0xa5e17e89ba8447 0x27d221cc5ab0e49)) (q (w 0x23e414e4539822e 0x22bc2fc8b488b57 0x1db2185c30b0b66 0x9322fcc49508de) (w 0x19ee0668a4516be 0x17442c988050c79 0xdb4111864b0c7e 0x1cd436a80c70b6a))) (q (q (w 0xf1c48d825104aa 0x229c066811706be 0x1c8c398828f0e42 0x88c01d86688c7b) (w 0x19a62d785b50ab6 0x1a6611481eb1609 0x55433e8b6912fd 0x19ec33481c702ae)) (q (w 0x1b541f980a9015e 0xf1c1af86d71236 0x33408b86990a5a 0x191c4a482228cd3) (w 0x214c2f681550cf7 0x45c06681c70cfa 0x33433d85ec82ab 0x7433481368cf7))))))))) (q (q (q (q (q (q (q (q (w 0x192c2e885931216 0x2bbc2d785b50446 0x55406681170d32 0x1c8c453828f0e42) (w 0x165433d41378e62 0x45c09b85e50bd2 0x1c8445387230e62 0x166209bc0cd051e)) (q (w 0x93405a4595819a 0x38406e803b007a 0x60008005019a 0x83c10580431329) (w 0x42c48807100a 0x9fc0e381790b0e 0x33434c859515de 0xb4324863a8003))) (q (q (w 0x56c40c84690e76 0x1ad42d7812b0b4e 0x13940e681c70706 0x82c577827f09be) (w 0x201441485ed041e 0x1cc42c48591100e 0xa3c39086990e06 0x71c59b402d914e)) (q (w 0x18cc14f40b5839a 0xcb42ad84df0fa6 0x203c485820b000e 0x179c4038ae910da) (w 0x1c8c05a827f0bca 0x7406e80e10d32 0x1cac3988001005a 0x1c8411880cd026e)))) (q (q (q (w 0x1b1a003c8a7051e 0x9fa0adc807100a 0x1c0ad85e5016a 0xb400e80e10d32) (w 0x4dc39587310002 0xa3c3908231019a 0xeac1794007914e 0x56c407849b065a)) (q (w 0x179c4a4892b15d2 0x2c1413e84df0bca 0x1c8c3988001000e 0x3341478721114e) (w 0x1ccc33783828003 0xafc4c480cd06be 0xe9c035835b05d2 0x229c38187230e62))) (q (q (w 0x44c35a81370e56 0x1e14787210002 0x70c1eb8341012d 0xd6c00385bf087a) (w 0x1cac38183a700d6 0x44c35a8111026e 0xfb414787210002 0x229c14787210e66)) (q (w 0x1c13a873a800f 0x44c35a81370e56 0x614787210002 0x93c14782850e41) (w 0x48422140018002 0x60008734800f 0x1a016c1211085 0x4394839d081a))))) (q (q (q (q (w 0x2d61b685b2800f 0xaec15982430b59 0xba4175895d0e5a 0x66c35a835b00d6) (w 0x1abc35485ef0cc2 0x243c349870316de 0x1c29e873b0a0a 0x4394839d0e6a)) (q (w 0x61478721114e 0x1e15d806905d5 0x29620bcc3431111 0x119c2d6424380d2) (w 0x1c8445382bf0a5e 0xe3c167872f051e 0x1cb4121824d8666 0x934396424389d6))) (q (q (w 0x8c43cd428589d6 0x11b425784610ba6 0x203c469846f16da 0x19fc33b86750bde) (w 0xafc2238483154e 0x1a419082e70e5e 0x1ad408c81cd050a 0xc241218359062e)) (q (w 0x439587230e62 0x1cb424a828f0e42 0x58a08cc8a709d6 0x4ec4fd85e70cbe) (w 0x111c0e284ff00a6 0x1cbc297873b0906 0xa3c3908117114e 0x106c53880010e56)))) (q (q (q (w 0xb3c397852f0e76 0xa3c39082bf0596 0x46445384eb0e5a 0x191c29c416380d2) (w 0x1cac2418a210cb2 0x125414787210002 0x2a3400741c5914e 0x1cbc55681e30982)) (q (w 0xae41a18727038a 0x58c17382e9054e 0x1cb4000872b00d2 0x1cb4126811909d6) (w 0x466381873509d6 0x29402b808f06f1 0x1c8408b8acb01c2 0x334000872b051e))) (q (q (w 0x29e2047c1190e52 0x88c0b1c5b50396 0x16442c985ed0c96 0x4dc1288255011e) (w 0x229c39187310e6a 0x1cac08b81190e52 0xa9c14787210002 0x14e418e8178838b)) (q (w 0x1c0c153828f0e42 0x229c0e28727078e 0x21920bcc0010e56 0xa3c390811700ae) (w 0xb9a121c0010e56 0x1c9c1af82a710d2 0x201408c8729038a 0x192c31f85930486)))))) (q (q (q (q (q (w 0x1cd408c872902f2 0x2c744c8862082f3 0x278a0e2c5cb11ea 0x253c0e28367105e) (w 0x23c15b872d092a 0x38400e87271326 0x4dc066863d04aa 0x1c8408b88a70e46)) (q (w 0x1ca4000872b051e 0x23d439a81790232 0x23e32a85cb0b1a 0x4dc128825502c5) (w 0x23c2f486430446 0x229c39187310e6a 0x1cac08b81190e52 0x23e14787210002))) (q (q (w 0x4da08cc2550cf9 0x20fc000872b0c7a 0x1cd4047839f0e52 0x23e0ca85188003) (w 0x4de1c984770a69 0xd720b1c1210361 0x9542c041798742 0x60008736832b)) (q (w 0x29c20b1c41302c5 0xe6c1dc41c585fe 0x93627c80008487 0x146a142c30f0621) (w 0x4a147c4f30dfa 0x24214fc2a50546 0x2c12048c9ad012a 0x45c56783f51046)))) (q (q (q (w 0xa8e1ec898c812b 0x128a152c285115d 0x149419888af17b6 0x133425142b78fde) (w 0x149413d8a930662 0x20a42f386a10fde 0xbfe2dd88bf1172 0x1102132c2651359)) (q (w 0xdc44a2886d0996 0x5f438c4311878e 0x1e840da878e862f 0xd0627780008667) (w 0x29a21aec46b05f5 0xe9c0be8b19059e 0xeae20a81c486cf 0x20d21dcc8510e31))) (q (q (w 0x22e438c8219019a 0xf1c1b886230ba2 0x2c400181b506be 0xe7c1d2879d0f16) (w 0x286a1dcc7ad0772 0xdc220dc3c7151e 0x2e43324441878e 0x22f449640bd817a)) (q (w 0x89423986c9022a 0x110e0668219158a 0x93c22180b11259 0x1f7c1fa80cd0d22) (w 0x110e29f87e10a8a 0x1fac4eb87611705 0x14a233c3c70162 0xe3416780d310c2))))) (q (q (q (q (w 0x45423383ed0712 0x4fc11581b30d92 0x227c40086f30276 0x13b43dc878b0162) (w 0x110c3ce839f09d6 0x1f843b787cd03ca 0x8642a287df0a7e 0x1454228803e80a7)) (q (w 0xf1c1bb84470836 0x1e2c3e28ad90162 0x13ac2768aad0f72 0x12ac0f285050f9a) (w 0x234c403887d007f 0x2bac152441b9052 0x2c41e3837704ba 0xfc3c5852512de))) (q (q (w 0x106c1f883f709da 0x234c41488cf0d42 0x16ec2e188b9100e 0x14143b787cd00a6) (w 0x15143ef853f0fc2 0xc5c3d683b90e32 0x2c458b403f8682 0x8345be810680a7)) (q (w 0x33459782331262 0xd7c1e381e5158a 0x186431188b90ba2 0x22b2083c0b1104e) (w 0x41c38542a58162 0x4b418bc70f0e1a 0x47c01f43b984e2 0x162c2728870807f)))) (q (q (q (w 0x106e058888b10aa 0xeea221c3a30cc9 0x34c50643bb880e 0x2b5c531833a88cf) (w 0xe5c1c884670cca 0x105407788b488cf 0x11b61158ac481df 0x4b4237c3df087d)) (q (w 0xfc3ee44a38742 0x105620a838c8997 0xe2266c3dd1139 0x7a41824039947e) (w 0x13361d084cc860b 0x1c7227cc979115d 0x1e12147c333051e 0x14fc26444ff8162))) (q (q (w 0x132419f88728a37 0xa020bdc17b14ee 0x89c3ff433f9136 0x1f7c4ed878a8993) (w 0x160605888268a8b 0xf522c3c8291611 0x263a1eac543073a 0x166649785e709be)) (q (w 0x1ec22d6c4df1525 0x101429845cb81ae 0x18f642f8a928c43 0x62321c9830cf9) (w 0x16d200cc61f0ade 0x18f40fc46498462 0x139611784e509ba 0x1a7c2d6c5ad03f1))))))) (q (q (q (q (q (q (w 0x8bc31188cf1172 0x196613782228c7b 0x19a61cf82cf03c5 0x2c243f880410109) (w 0x161a020c3f5130e 0x160405886190622 0x21628283f506be 0x2c22188c82d03c5)) (q (w 0x1d543a188270d46 0x41a2c0c9db0162 0xc0da858793b6 0xe9c3d983410cdf) (w 0x152442846938f46 0x1644286881c8d47 0xf2c1e18807100a 0x20042ae85bb0b86))) (q (q (w 0x8bc1af80cd0162 0x1194286c003036a 0x1a8c3aa87d90d6b 0x1b1c33787b28d8f) (w 0x13bc34987a30002 0xda433446938e3e 0x19a64cd84eb0d26 0x2942349c3ef0e2d)) (q (w 0x203c11046c7842a 0x1b1a110c4950fea 0x2072363c001017e 0x40c0fc46d7807a) (w 0x173c2e18b2f041a 0x1d02081c1e5019a 0x1d4c000810709da 0x32a083c4e909de)))) (q (q (q (w 0xa040c485b50446 0x191c2f281f713ee 0x201c45f880f0b22 0x29c08b85c90b9e) (w 0x1462065c22f015a 0xbf42da8a930892 0xfcc407880513ee 0x1fec2c585890312)) (q (w 0x10c07086dd132e 0x32c1068b1d0076 0x8bc46f825504a2 0x79408b80cd0202) (w 0xcca065c0ad014e 0x119406581f789da 0x32e083837b0dda 0xbf626084210a69))) (q (q (w 0x174c18489291725 0x10c30283f307de 0x160c17e85a50b0a 0x11943ea8333018e) (w 0x1bb408b837b0202 0x95412781e5041a 0x16244038b2f04a2 0x2b1217ec0cd1596)) (q (w 0x1a3c17e8421845e 0x162c2c888bf0bda 0x19a406680cb1596 0x552065c107022e) (w 0x40411185b504aa 0x19ec3238251022e 0x45c08085ed0b2a 0x5561288698820f))))) (q (q (q (q (w 0x2aa17ec0cb0681 0x3417e853f0432 0x73425340ab8cd2 0x11f43bc82e885fb) (w 0x94020444985ce 0x20a443f875906de 0x9634a869b100a 0x92020c56909f1)) (q (w 0xfd40d7835f078e 0xdbe12b85a2804b 0x24e2060c22d0181 0xfb4061852911f6) (w 0x11f612b8389071e 0xa2253c0c30725 0xa64168ac908ee 0x130457044778902))) (q (q (w 0xf1c01286f48983 0x13e61ac82ea804b 0x432267c81f099d 0xb72086c07f04da) (w 0x3a4086823b12a2 0x1bc11d40b7816e 0xaa16ec10d01ee 0xd4c4f2402b82d6)) (q (w 0x271c173416b86ae 0x13c22442d385a6 0x4c31a4045808a 0xf8c46d83d70027) (w 0x4e00b8012809f 0x112622c865709cd 0x98a22cc4b30ec5 0x268448d832d04aa)))) (q (q (q (w 0x2ca44ba8155130a 0x98e1af80cd0202 0xf2c154899d1331 0x18161cf833289cf) (w 0x1ab428a897d0a49 0x18d628281010d3e 0x2202302c3a50c09 0x195e0a084e189c2)) (q (w 0x2c7233dc2271241 0x2c1449080c5015a 0x1a660f2810104ae 0x1e4c3d4850d0e89) (w 0x1dac3a046dd8f02 0xccc33485810efe 0x1dfa2c0c34109d2 0x32c3a186fd93b6))) (q (q (w 0xd0419985810a42 0x1b7415780cb89d2 0x119406586dc8b03 0x2c6453440cb8682) (w 0x11fc0dc851b10a2 0xaf416941b988f2 0xcdc37440098012 0x24534847914b6)) (q (w 0xe22004c4eb09da 0x299c00780cb082e 0x12ac19b81b90012 0x13ac276847914b6) (w 0xd0423285808013 0x3341af80e68197 0x79455687930f02 0xec5ac42bd8682)))))) (q (q (q (q (q (w 0x164c41280df0352 0x8cc115862f0ba2 0xd7c049838312ee 0x1ea43c080cd0162) (w 0x32a169c1e50f26 0x14fc014433784e2 0xc5c014c21910a2 0x7bc2c383370e82)) (q (w 0xccc16982bd059a 0x13ac15f82cf09d2 0xa223cc4650682 0x1d0c18b834103de) (w 0xb4c23c877f13b6 0xb341678333057a 0x11942768009057e 0x2627584e90682))) (q (q (w 0x95c014c52b0cd1 0x15c0b48a450a06 0xe2419081530186 0x32c43a887b059e) (w 0x45c00484ed155a 0xaf627485cb0ea6 0x13a415e860f03ed 0xaf6274871c83ef)) (q (w 0x2144556853f08ed 0x7dc15e84778432 0x13a41a081ef0b96 0x7de00482f509d6) (w 0x13ac1a081ef08ed 0xbda23bc00905ea 0xc8409c806901a6 0x65c065887510f6)))) (q (q (q (w 0x13ac1a081ef09da 0xc8209cc4770012 0x32c0b4c87502d2 0x4e423b800909da) (w 0x141457e89388197 0x65e03584f88273 0x22fc40786db115d 0xcfc2f385070692)) (q (w 0x12540e6823d125e 0x8bc3d481010f5a 0x238a190c1130682 0x95419082570956) (w 0x1afc0898b0502aa 0x1d14158822f032e 0xd040f284650dba 0x1e940fb80090612))) (q (q (w 0x32c3c980cd09d6 0x6e42768478832f 0x2417a8793032e 0x11f401441978196) (w 0x140c25587450712 0xb3c0b48a270372 0x2417a8341032e 0x11e40dc40298196)) (q (w 0xa4386800905ea 0x26014860f09da 0xa4276860f066d 0x2601480090e0a) (w 0x244c57686ad10f9 0x24c1c182330456 0xc4425582bf0342 0x79408080e703c6))))) (q (q (q (q (w 0x13a400480d70682 0x139c33480cd06be 0x19a4282874b0e8e 0x13a400480d706be) (w 0x202a014c4eb0e82 0x18ec0888b290532 0xa429e86eb16d6 0x1d0400480cd0162)) (q (w 0xa63a1874f0682 0x1f343c5850d0f39 0x2bca065c34108ca 0x14341af848d0916) (w 0x19a20b4c1e50162 0x65e12782570422 0x19a428282790271 0x179435d896b04ea))) (q (q (w 0x17244038113101e 0x5a40cb8b2f11be 0xd041178465019a 0x6e6274800901ae) (w 0x65c13a85a30cd1 0x22fc2f3823d0d7a 0x6e43bf80b11002 0xd04014822f0196)) (q (w 0x13b4274800901ae 0xb5413b84808053 0xa60048029059e 0x89456481bd0525) (w 0x7941af809301ce 0xee4386870b019a 0xd9c27480d70682 0x29a416682bf09da)))) (q (q (q (w 0xa42a486a31632 0x13c31d40cb8012 0x29a416680cb025a 0x2401486a31632) (w 0x54c4e183828013 0x8ac5ac4029819a 0x17fc0fd8ac5027e 0x2cbc2c281a90b4a)) (q (w 0xa431785d11172 0x18140f2810108ca 0x3341a084e90012 0x2ac1578b088197) (w 0x161c489870b0d5a 0xe9c23282d31586 0x24302839f074a 0x189a073c34109d2))) (q (q (w 0x10c01480cb05de 0xa61a081ef01ce 0xc7409d81b30d79 0x22e432080cb913e) (w 0x188c436803f0432 0x276c05884410e86 0x1e4c3bf870d078e 0x18141cf83a5074e)) (q (w 0x65e1a084e90012 0xbbc06f83cb0dad 0x7bc05883710762 0x2aa0d9c86d019a) (w 0x6cc3c0870b07ea 0x17242e785911226 0x39c014820d1266 0x7942328197019a)))))))) (q (q (q (q (q (q (w 0x18141d283a70682 0x32a014c4e90012 0x1a8434f88b90c8e 0x1d0c01f82191332) (w 0x1dfc38683c713b6 0xe941d383410f26 0x13a40048605073e 0x1aea065c02909ba)) (q (w 0x26ec0f9822508e6 0x18fc127803f0432 0xfd444688410d2a 0x1c2c05586ef0d02) (w 0x1374065835f0f02 0x18141d283a70052 0x832014c4e90012 0x1aa42e888f5076a))) (q (q (w 0x12ac1fa8b090d5e 0x1e043858aad0156 0xe941d3834103ca 0x33427480090c0a) (w 0x32e27587a48157 0x18141d380ab0b0e 0xa41a084e90012 0x39e27587948157)) (q (w 0xa4004839f0156 0xa62598ad08013 0x632055c61513e9 0x22e417f85e70d42) (w 0x20041e583c3117e 0x95c282822f0202 0x2dbc4488a4a831b 0x1a620cbc50504ae)))) (q (q (q (w 0x95c58281ab0192 0x45c117819711e2 0x217c562419783ca 0x69c2d941ab8a2e) (w 0x1b6c4bc84d109b2 0x173445f880f0cf2 0x2d620d9c4950b92 0x1624403820d0352)) (q (w 0x14053880b01ba 0x1a5437a400583ca 0x64c28b41b9877a 0x11a402841938466) (w 0x201c5be8169041a 0x8bc40080930b76 0xc0da80cd03ca 0x15cc027405186be))) (q (q (w 0x5a61d3853d0c76 0x85c00041bd8242 0x1ac11e86c283c7 0x84641589f883ef) (w 0x1ac42242179536 0x101c3648a3306b6 0x70c08881130822 0xd0213ac27b04fa)) (q (w 0x1abc2f78275045e 0x1f841f68257111e 0x35c0de803f0e9e 0x2dfc0a0830a807f) (w 0x1df455a894f12f2 0x40424a848f157a 0x1aa433087f5095a 0x14142b486ab0cf2))))) (q (q (q (q (w 0x9d654d86a7101e 0xb84175806305b1 0x101c0b580130566 0xe9c3a3840d0822) (w 0x9d20b5c17d0012 0xfb40b582758906 0x243a4803f01ae 0x6f40be87550e96)) (q (w 0x844447416b8682 0x75c0c081f88423 0x20f20c0c8bf101e 0xf2c452846116fe) (w 0x125428e8b6d168e 0x51435042778906 0x197c33b820904ee 0x79408081810b92))) (q (q (w 0x4fc24187d9092a 0x8bc00487cb0eea 0x8bc108899b028b 0x84427587be8423) (w 0x35c01f816b0682 0x1e1213cc1bd07da 0x1ed405280b1034a 0x9e404d82570b46)) (q (w 0x5ac1a0822f0422 0x35c1f681bd0012 0x94a01fc4e9007e 0x2af426986010312) (w 0x195433c82c71672 0x1a6c34e8a851052 0x111c37a88310d2a 0x120c24a84ad0a22)))) (q (q (q (w 0x1441a0416b8a0a 0x6260de817d0eaa 0x35c11788cb1001 0x1e8c27783d50002) (w 0x73427687910312 0xd6c5cb86cf0226 0x1d541d382eb0fc2 0x26a20d2c1bd02fa)) (q (w 0x193a108cb9705b6 0x35c0a287bf000e 0x1d541d383d5043e 0x1f84277800102fa) (w 0x150c0a280d6800f 0xacc18d87bf0876 0x1d543f0800713d2 0x844277800102fa))) (q (q (w 0x84417482cb074e 0x1e8a003c791074e 0x1e4400381458312 0x13b40d281bd007e) (w 0x514327838c800f 0x1c03483a7007e 0x1e0de899b037a 0x125440787010301)) (q (w 0x10f405182ea828b 0x7dc361812506b6 0x253c58784d08147 0x28c256852f0906) (w 0x139431e869b0caa 0x2c424a89bb047a 0x8bc2f386770a0a 0x16fc27a80128147)))))) (q (q (q (q (q (w 0x8bc058836e824b 0x2b140c688e68303 0x141405881810f9a 0x17dc1c64189845e) (w 0x2b143ce85bb100e 0x8bc05883a700a2 0x28a028c03f000e 0x62402889bb101e)) (q (w 0x14141d3803f0012 0xecc06b822f000e 0x14ca028c3a7007e 0xa944a2832507f2) (w 0x141405883bd009e 0x13d43a180cd06be 0xeec2df89e5118a 0x2bd40d581210456))) (q (q (w 0x1d3c282873d0162 0x1d3c2758747092a 0x13a406b80090e92 0xfc028817d074e) (w 0x10d201fc341000e 0x26c3c5405184ae 0x243c2817d0e82 0x13bc00084e901ae)) (q (w 0x2482003c007007e 0x1a01fc1e504ae 0xd2c4b9400789da 0x120c4cc88310d2a) (w 0x141422384ad092a 0x109425f850a8147 0x2a6c25c80a30792 0x12542828483088e)))) (q (q (q (w 0xd7c06c81ae82fb 0x5f206cc505078e 0x22643b1417d895a 0x62612b84ad070e) (w 0x4c168841d0671 0x6561288194831b 0x10fc1ab84031745 0x696476839b088a)) (q (w 0x10fa0d7c2450001 0x49c1d38a97009e 0xd5c01641f78a92 0x2a5c0fb84071746) (w 0xb62a48127074e 0x49e00484050389 0x73a0fbc5651535 0x84626884d90962))) (q (q (w 0xd8434e876d0ecd 0x9e61e389450a2a 0x1db443683610881 0x290c54d81f70d4e) (w 0x16dc0e782790936 0x2bd42da85b30b06 0x1a0c38f84ad0a0a 0x9c438a8707062e)) (q (w 0xf1c1b480090e26 0x14c11582330162 0x9e6016870f0e32 0x916122826112d1) (w 0x1c3c08a82790681 0x14fc4cf4261805a 0x28c275871084f3 0x2438987150e0e))))) (q (w 0xfd41fb80a3878e 0x1c7c256850510ae 0x2438986d304f2 0xb438783c70e32) (w 0x27984c2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,16979255381),(2,262474118076961818844531441683),(3,16711950505),(4,2040039),(6,163),(7,119860593524869),(8,1148541614803255489),(9,14631420108),(11,119860593524883),(12,66498779238544705485586545),(14,153933775552517),(18,38388006967745193425166421),(20,2576145827664243249198766473338924),(21,1013429777422925957),(22,136904298733736),(28,58492928527080002236423596970835443732),(31,4685765761686911057940),(32,4237311749177297981555786200275051154778791982),(34,8523377665533124206727),(36,118761216049287),(37,8191210140627507470471),(38,8191250689517230932103),(39,15101305038),(40,4686035980413332357142),(41,563003285440004149),(42,136354543165644),(48,112710680453255),(51,118761014304901),(58,74961518311344329976971412),(60,1216014784571498502),(61,7674638256168252833927),(65,837764099563708551),(66,38388006967742993730805813),(67,13245334264205454065726),(71,7707625171273715408989293098991662),(72,544751954929962657785800917128),(73,391859901523525685),(74,38386973832963681820311574),(77,4686036006804967137333),(78,111225344855152483302383633),(79,127001042673703),(80,111225344864159682556985361),(81,5050735977550472791078225339654222),(85,37782510914157412301848596),(90,262468980437398880948345544710),(91,77077212170041940662968465),(93,12147925126),(94,14295408774),(96,172882219992887137873398128228162129575989),(99,1819512527936544812),(101,136904230862944),(103,11364509455477562056708),(107,138555177050236),(108,38388006967746292936794197),(115,136903559774294),(119,77077138554231571340345476),(120,139101174456467),(124,76171071383310059552637076),(125,314465182133603519358027694100),(128,67),(129,1059714759403766823953593966612),(130,1787984032748314628),(131,794795288322518689197960208428),(132,1616862092596879382),(134,9408839372927153684625),(140,1441205211434975279),(146,8302034753247485034656),(147,1153061709051338971),(151,1148539963320828054),(152,13245334269153927553118),(153,2072688),(154,218259904036963),(155,77077544396111991228653718),(156,4686036005153149460502),(161,136354543149262),(162,1032479775865302696978226315317),(168,14316060564865128243204),(170,562985691508899862),(173,1860034479557951510),(177,140202833780944),(178,126455716831366),(179,123709689569486),(180,140204444491936),(181,2576175538829649066693219435855937),(187,1000352270494138392211066626080),(188,15101239429),(189,9372022446524028158097),(190,63473212974268562580223480348157853762),(192,4686036006803759177781),(193,51510140682745135012031167555195731990),(194,102266259734690),(196,11601929382714598245999375912966258095230357438496),(198,65894427130823213491339409),(201,114859316620756203868667949),(202,1751958533525987372),(203,4686036000757250531381),(204,633902376256414130905671794832),(205,1441221707330756625),(206,262472305979671137239970709570),(209,11806425167262682431505),(210,9445746396616157626528),(213,4612235516959581970452),(214,1711436585126035507),(215,12953559092),(216,1013431976244936864),(217,8194863516362811662362238727618613),(218,138546787311701),(219,468430991934406694),(220,15201112482081697308773),(221,572017632392921147),(222,17114800353),(223,16040902799),(226,1153061707776245979),(235,126035128867289459990233148),(238,51344007512730298545539453113579569196),(240,29319919527918515348176916),(241,136901614182452),(246,74961075454363176883257360),(248,881447464110555515214675484723),(249,1585329197751713809),(250,1441187618913476640),(251,314474553079777631738687881296),(255,8412710711890688999622),(256,77378373745322217581068448),(259,124825649627337670324174911),(260,1396172513696170031),(264,61150653938432733974396223930172276752),(267,38388006967746293205286972),(270,126035017979635242799349786),(271,1013430327178879126),(272,126035128889807458127282244),(273,8276094665860639745236720230613024),(282,32038895677780574549164076),(285,1148517422460141730),(286,1441214007528095761),(287,1010196854899879905402200621122),(288,8296391996328656499407974377340932),(289,68010268689594547740885152),(290,12953542837),(293,5192853989889965819905063466623077),(294,1876020),(297,14905541226988472623148),(304,9187347835802805248033),(305,309517049565681166929048633364),(306,106115691421858),(307,1720444882952806462),(309,140200551743650),(311,1842008532686258180),(314,314474553079791145836574654517),(315,284383377088762633030765248297158144730067910848266284),(316,5050797892990732772748381018628181),(321,227055460081702),(322,1711436586065436741),(325,986405427121127564),(327,1135024766795030652),(330,172884213875458018691234231915361341915180),(331,7708162438157607243237202376228886),(334,32040297760945562395926534),(335,1013428677844238471),(336,1441220604597739537),(337,986405429000274068),(342,1459212463857246217),(347,34894767858756870265132534910787480476180216758316),(350,16711483516),(355,886463599641382996314285588558),(356,459410047710519335),(360,981902929958592674),(366,5172564151134810639861969258184849),(367,8117540287063730061449),(369,3023169),(376,37480611406062145702838309),(377,15053020595190753755202),(379,923326993851793540),(381,1540300898059345990),(382,34155733495845923638968337),(384,139104932864215),(385,124826276857169123924820030),(386,15385134050510213914643),(387,4503172834296600617139017358721169),(395,67707742059738269840048181),(398,1585329197751697425),(399,562167574183426719163234791435327993823314),(401,8707854109071898083473),(409,138552828133500),(410,886432171481282662989499785299),(413,121510330744965),(414,1148554809278431448),(416,2039860),(430,103367843550001706660716583),(438,1824004582758588422),(441,25692699239116721896062996),(451,4685936917165254262831),(456,122060287959175),(458,123709488275664),(460,127008492937366),(465,15101255815),(469,1153061707776221399),(472,1531276106215890964),(477,1843419),(487,1134986279256858657),(488,307041169708493863709275947074),(493,139104865722574),(496,14020088513050473668653),(500,139103590523025),(501,7748727257969004527485739950465046),(510,262472306053458114634320543810),(511,9408875427564709216406),(512,311992929939422362203222278210),(522,1148538315999994006),(525,37782510914142569163390998),(528,1387177409069359124),(532,140203236450454),(538,4611978786491584479254),(539,932341890627543176),(540,262470492258846274375257702404),(545,123709487726724),(548,302090014420140066838627778610),(550,34156213174254881670037540),(551,4169401061503622692881),(554,1000352269977598010409617891360),(555,1117022463114641508),(556,314470925711982435748956061728),(558,881497936615941464543983828997),(560,279808000370424893023302664236),(563,14899929301),(566,1387177408666705940),(567,9445746397715736731808),(568,267919558568477607174841064820129082938210620164030496),(574,65289927250924223131557941),(578,38388006967746293205024828),(583,13208440776058035019846),(584,2072676),(593,1153045214564884673),(594,37480722248663321169739820),(595,122060220710935),(596,126456656355462),(604,14093884496543895789647),(606,4685981937217804017684),(607,13245271212161739063376),(608,9445881510652964102334),(610,127008694296791),(611,15385147558008279416877),(612,1387155418836852789),(613,1581168),(614,123709353992340),(615,2576145827663911225812140488392726),(621,169334790389813),(624,257522056684557133011378012180),(625,4169401060404111065105),(627,37783433377473435775156301),(634,1013430876934627488),(638,14093884498193834295375),(639,1035944469373296661),(640,418872699906048006),(648,108505778346419773397311553),(657,1531292598890307652),(659,1400689311288639550),(662,309517049934625056153391317009),(663,38388006967746293205090369),(665,309519165997544756919495245870),(667,279807395833728110513388732462),(668,12987070831176964505665),(669,391846156487098388),(674,9298113837849777807413),(675,139103322169537),(682,1751936540138848260),(683,140203236384913),(684,1769950938648330244),(685,1787965337157812228),(686,563000536660975669),(687,225200874237116424),(688,1823994134176776196),(689,111225344864161882049978405),(691,15385147558008749203476),(692,14020088513050473570349),(693,1013431976714764496),(694,11843318661460032880688),(695,990909028627644563),(696,2435051291319650533380),(698,3252489),(699,14093884496541143916583),(700,3318031),(701,3350799),(702,3481873),(703,3547409),(705,1769972931565568044),(706,11438305440068817567750),(707,563003285574426677),(710,3449113),(712,3514649),(713,3547417),(714,176477454991367),(715,3219739),(716,6510963000425403027725480324497428),(717,3318049),(719,136349105594375),(720,3252517),(721,314474553079606475709112295444),(723,3252519),(724,990910679573176467),(725,63140865368411049205159431708470730758),(726,940927521757171778295085572116),(727,1783483730447679532),(728,14794766178158820032578),(729,1819512527466643500),(730,1842030525603495980),(732,15089724909611687182352),(734,2213848007115335188500),(735,1013431976446238880),(738,1117016417277452494),(739,15237483539476121313302),(741,138555176222816),(744,3547447),(745,14942340130748496445506),(746,15089945617330784911409),(747,1950128463478792245),(749,3350845),(750,14462814842529937571886),(753,1878069770868924493),(759,3547457),(760,3252549),(761,30226355566147163803279364),(762,3252551),(763,1396198906136109109),(764,8276163990502839726534314276036674),(766,487302628465918862921509093492559708536876),(767,1769950940997263366),(768,3318087),(769,572010484829003824),(770,138555176984700),(771,1878068121400131634),(772,14610298737421724516418),(773,1896082519909613618),(774,67132261031769992436841700808414363654),(776,572013784035156033),(779,1013431976714739857),(781,15384967400829044949012),(782,11806353092076257009681),(783,8117526762517664243845),(784,1153061707440677054),(786,1000352270494138392211066683424),(788,314474553079800153585719427120),(789,1013428676568686728),(790,9445746394417000456352),(792,15237582618118167650308),(793,119688268305299409180672066),(794,8681185784915994750603610582270010),(796,311992929976338370547801489474),(801,29318849481633907052036116),(803,3514721),(804,123617277219031559224901678),(806,9372080965826292457557),(809,1720506457818898526),(810,3449189),(811,257522056684557133011377881093),(812,479138344104290253687573984152316280881156),(814,38388006967746293205008422),(817,3481959),(818,9798992004),(821,111225344864159682825822285),(822,139104865665236),(823,53332153114677),(824,262473514684107295089815363604),(825,1441249191900200992),(828,3481969),(829,19647332230744382502076436),(830,1441205211435089968),(832,1860113648220643415),(833,140204444410049),(834,7637821338010592051336),(835,9408852909568586023105),(836,1148541614534877382),(837,1117009815576559748),(838,136354073264332),(839,96725429056282854917668884),(840,4686035996358532907030),(841,1540284404982276118),(843,14056927951404959334448),(850,391847256468660244),(856,140202833797313),(858,8522873191448774713397),(859,15090697706923750588424),(860,19647258416744840498020384),(867,1121513418156965940),(872,37783433336941040001228877),(874,4612194975767178092576),(876,1030089729150913121985339998212),(877,114859316620751259287593005),(879,16644120592),(880,38387896273771601955635238),(881,34156139369260889183625233),(882,3579091739247999860801),(883,123314344747336099095494722),(886,2072663),(887,572025878663061569),(888,93394131737687874263891990),(889,11363649242107861958661),(890,14020097521898996146268),(891,8117414164280642846865),(892,999920077381402771),(893,1387137825576951828),(894,64685353331873199203819573),(895,1860038328989302806),(900,923334691372802184),(921,572025878461734977),(924,1540300897656692758),(927,126035128867289459990429732),(934,314473646385412919117069566022),(940,188022797295635),(942,15384967400829514850324),(944,218257487486980),(945,38387453493361538668937248),(946,756683909819277361),(947,15680241429891399680048),(948,4685909893919564873760),(949,572017632325853249),(950,123314603042287727034376258),(952,500914421643819640010504582637496452988972),(954,37783101291044111051563044),(957,270245116848029716),(958,38387896273771601955954735),(964,255044968012293734397450125334),(973,122113314206249757130063904),(981,314474553079777614144354091056),(987,188022797295698),(993,421967749342159459622588177011004198264836),(999,32038969451239472898433028),(1003,1720444884026400827),(1005,1013430876867526816),(1012,108203030288100962368938063),(1013,37782510954692559136620566),(1014,34155954870289456265691158),(1015,1720444885033271358),(1016,1540282755446382614),(1017,257522057164172478927826354196),(1018,3416421),(1019,279807698323500494243930701892),(1020,6936846558568276579038940627583052),(1022,123709488226454),(1024,169330495422517),(1025,140202229817551),(1026,3383639),(1027,3383607),(1028,154485544763414),(1029,279252316102770708),(1030,382840056743985174),(1031,3416445),(1032,37782916796576829731733536),(1033,37783433354953239219109968),(1034,119687567288493311217205314),(1036,14093884496544566927422),(1037,14093884491596093415511),(1039,1589840493758890006),(1040,1544804497485185046),(1042,170428463489046),(1044,3383679),(1045,3137917),(1049,140202229817479),(1051,1482876),(1053,106115691282594),(1059,136350247157824),(1060,1860053722890649650),(1061,1445724207111176252),(1062,1157565308677881920),(1065,2398355979149968146454),(1066,37782510914158511813476372),(1067,38387896273767753061204000),(1068,1842008535035191302),(1069,9482747976646218530880),(1070,108202919607636519708975187),(1071,3121461),(1073,1540287703718486023),(1077,1013431976714764433),(1078,3416405),(1079,139649251549247),(1083,2892097),(1084,9408875427566655619232),(1086,1720444885033402462),(1087,3449173),(1089,31435871780660140451348487),(1090,115465033918161135642271766),(1091,1720444885033402430),(1093,1261054628464951318),(1094,572025878663061566),(1096,3137857),(1097,1315079681447600149),(1098,38387453479834795660148768),(1103,169330495365156),(1104,14130714927699797540944),(1106,2535563671855448907461402672087084),(1108,4685765756189017423904),(1109,2072660),(1110,3468402264857574031380),(1111,262470492037476332793191841836),(1112,2072628),(1114,968383332164452484),(1115,13208377720715449483311),(1116,3547445),(1117,14093884491596093440062),(1119,3416373),(1120,1153045214564941969),(1122,15101255887),(1123,139102583947432),(1124,14497276039),(1126,38388006967746293205270608),(1127,3514709),(1128,227064654053463),(1129,3383655),(1130,16980336855),(1131,14429888659),(1132,1531274456545263635),(1134,9445881505703014105250),(1136,227052506890262),(1138,1607853794636169276),(1139,1391681012522254396),(1140,118761551667348),(1141,1445688469291941908),(1142,1153045214095073440),(1143,9482747966750613733440),(1145,4686035995257544867872),(1146,3449175),(1148,1711436585126060123),(1149,3137847),(1151,1116998822943662096),(1152,38388006895683750760792096),(1153,309514329740872988338164072470),(1154,169328817643556),(1155,1589821251701178373),(1156,140204444491991),(1157,170430141284371),(1158,1441221704109391904),(1160,170428463489062),(1161,3514711),(1162,126034501659974902866935813),(1163,1396185707835727910),(1164,1711437685778513980),(1165,3394583760613008392212),(1166,1121513967912951894),(1169,3579082725447983874068),(1171,1531274456680013877),(1172,17114554581),(1177,3468379744108309430294),(1178,423386198426689574),(1179,57181517570055),(1181,3121433),(1183,7084360464604760604757),(1185,1153027619828400290),(1186,37783433354950489835978772),(1187,15200680126069894455316),(1190,4612100396326377136148),(1192,103915996954786),(1193,20937633108370245921887870582495256642),(1195,13134644792563942072388),(1196,14899970267),(1197,17114562779),(1199,102770058244436240212721684),(1200,1387155418031472676),(1201,1860056471401144342),(1202,999919526551486606),(1203,1265547233580154912),(1204,12752224443),(1205,11806479192865823432752),(1206,20937633108370245921905885530626293826),(1207,210015244632123),(1208,999903581619536019),(1210,391859901523296276),(1212,1711436585125765173),(1213,7121298999747529801873),(1227,2398346971950310670344),(1228,14020088513050473963612),(1232,2398346971950310670356),(1233,7674638264415596716168),(1234,14093884496544566927454),(1235,9445746396066469306528),(1238,106115557081250),(1240,20804255763),(1245,14020088513050473963580),(1248,12987079838376621940768),(1252,309521886228293921513503588400),(1255,1117007068609527953),(1256,13208364209916567396390),(1257,1153058408234492073),(1259,314466089898014508338383159316),(1260,9445881505701738938530),(1261,563003285440045109),(1262,140204712845505),(1264,136354408882380),(1269,936845490254913669),(1271,6494033124651959435400),(1272,12987016787981436035104),(1273,170434436153382),(1274,12987070831176964505632),(1276,14020097521898996146236),(1278,38085074315869460290191404),(1279,208915598762076),(1280,1711436584052031547),(1281,136353871487108),(1283,120411020517526),(1284,127008492945623),(1287,11252991316006586122306),(1288,170427591024662),(1290,1459212464192790532),(1291,886461786031288140784654999584),(1292,1261054627055542277),(1293,6896281739058667973788143892611076),(1295,1135029716073300092),(1296,13134568226422474448964),(1297,210015244607582),(1299,15973802199),(1301,13208422760010325221414),(1302,127008023158934),(1303,972895727079120967),(1304,1720444884026376251),(1306,18777495616067495222851165422361100332),(1308,238046415077384),(1309,140203236507823),(1310,127008492937429),(1313,122408425186410819356295234),(1315,119688342092277903713206338),(1316,1004420928631717972),(1317,11806479210458210877493),(1319,12987070831176427241489),(1323,4685765761686911189014),(1330,972891332254245000),(1331,8412688191692588777604),(1336,1153061707776245966),(1337,7674638264415596716172),(1338,6493974569610130817159),(1341,1396185709312221237),(1345,51509735027119074660946957828498800644),(1346,13208337187768711651407),(1348,122060287959187),(1350,1148538315999994054),(1351,1531279404817883141),(1353,14020088513050138124341),(1356,314474553079800153585719410768),(1357,14093884498193834369118),(1360,1540298698834763798),(1361,7010550965915685666961),(1364,37178048044889095121666070),(1368,1531274456545771573),(1370,314473646385435442613838397520),(1374,13134590746619634556964),(1375,3579082731498988896278),(1376,4612122917624860639254),(1378,169328817643540),(1381,1261061226339942420),(1384,314468809833471633322033012780),(1385,15089914069593136472110),(1386,1387177410411634741),(1387,120960776315013),(1389,15385147560759206117436),(1391,17114652879),(1395,1153061708313141438),(1396,227055460081726),(1398,2576128491667288936085707345477676),(1400,1121518367436087446),(1401,36875853429412795251048468),(1402,572024229797994543),(1403,1544801748974714930),(1407,14094316844858177626215),(1412,14093884498193632993367),(1413,1585320401457225760),(1414,13577312605488242360365),(1417,2941237),(1425,25692072022796618007199776),(1428,423386199433150484),(1429,262470492037476332790507159556),(1431,170430141284405),(1433,187479551041589),(1436,14093884498193834369086),(1437,38388006967746293205024816),(1438,2576128492272046993798198600974340),(1441,423388948346871861),(1443,1711436585126027349),(1450,9445746397716004733073),(1459,1468229559991721990),(1462,1711436585125814331),(1463,1720444884832075841),(1467,37480611406061045989883948),(1469,11363649248705133256724),(1470,227056332455986),(1472,14093884491595489198127),(1474,7305658333200229924999),(1476,15237560097920202039335),(1477,32040223973969267557703684),(1492,14020088505352482988085),(1497,14905446628856040955950),(1498,1135006070466060309),(1499,1008905279020638229),(1503,98963563388949),(1508,1261025489326317575),(1516,1842018981268070406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb43878053035d 0x28a13cc279044a 0x12b42828b090972 0x20a400487130e3e) (w 0x1acc1a784330c7e 0x1c3c1e3826104f2 0x662051c719005a 0x9e4051853f04d2)) (q (w 0x191c4f840a3823e 0xfdc1f888af0c6a 0x12b4282885715ea 0x1a0c38f4199878e) (w 0x14c119822b0332 0x28c10a8001062e 0x1c54383836904c2 0x1c3c004871304e2))) (q (q (w 0x1c2a016c719005a 0x1bd2016c02d09da 0x11c2051c17d1056 0x16242c988d30c96) (w 0x5043f9417d895a 0xaf210ac2ab0333 0xe5c2d4402d805a 0x34c4b8426187ce)) (q (w 0x9e608f8269083e 0x2d213dc02d0e35 0x1fba05ac15702b2 0x91c03b427d95a2) (w 0xbe408f82a30516 0x12642b1845a80ef 0x1c4c004871a8517 0xa8e1d3871a8533)))) (q (q (q (w 0x1c4a05fc0bf0001 0x1c642a684ad0012 0x126c40842a58e3e 0x13bc49f42af8696) (w 0x1c74385802d078e 0xd3440842b389da 0x51c00042bd893e 0x80e1018000828f)) (q (w 0x2165c4fb0001 0x53400042138426 0xb3641b8000829b 0x2169c9510001) (w 0x7bc5db42d591ae 0x8ee11d800085b3 0x2ed216dc1ef177d 0x2ec00042ef83de))) (q (q (w 0x3e60f780f88177 0x20f7c28f0001 0xb7400040b7816e 0x61228000851f) (w 0x916010801f12bd 0xb763c680090f09 0xb1e22384ad058d 0x14943f7833107f9)) (q (w 0xf9c00942f58a0a 0x3142b042f987b2 0x55c0e388a885ff 0x1b9c48389f08617) (w 0x15840c483f71486 0x12f45d9822715a6 0x2c459180c50192 0x1a220c4c80d0ed2))))) (q (q (q (q (w 0x59a188c39b059e 0xaa4110416786a6 0x203c5a388a5115e 0x166411e4221892a) (w 0xaa61178113039a 0x137c0fc885f04ed 0x19dc32f8775027e 0x6ac1178483028a)) (q (w 0x2c424a8281038e 0x8bc24181450bce 0x269c2e28444828b 0x50e476839b0286) (w 0x7b61a1834f03d9 0xb4a13bc2290c91 0x1dd2086c28f021a 0xaba147c233027e))) (q (q (w 0x2b5c34542af8792 0xc6e1cb8802862f 0xc8645f880f0b59 0xbde56b80b905ed) (w 0x110a19bc3570729 0x2e605c839b15ae 0x199437c8403002d 0xa7c46283790572)) (q (w 0x5e1cd83370172 0xe2205cc4cb0e9d 0x3400982d10812 0x5c1ee83d30736) (w 0xe00181b4802f 0x5fc36588ff13dd 0x1b843318a2a836b 0x95c48b84ad0b9a)))) (q (q (q (w 0xae61e380a2853f 0xa0c17d83eb0c61 0x20a440283f5019a 0x2014414888485f7) (w 0x191c00e8658866f 0xfd4442401d8b22 0x4a19cc829100a 0x12b419b433f86aa)) (q (w 0x1a842b4435387ea 0x141445c81dd06ab 0xd9e0b3843a83bb 0x1c6a1b7c4ed0e35) (w 0x21bc294437989d6 0x2e021cac521095a 0x71c26b425984b2 0x137457f83348767))) (q (q (w 0x9ec3824335895a 0xf5c16881fe876b 0xde41b786d307c6 0x102c1cd856b0736) (w 0x71429e871a83ff 0x102c0ff8167098a 0x1c3c27482b2838b 0x8e20e2c71b038a)) (q (w 0x176c312828b0fae 0x290c2f786750d56 0x234c33180b10eda 0xe4219842f0cce) (w 0x12b44e089f108e2 0x21b4241844702fa 0xa2c45740398fea 0x1f5c1f883f70cd6)))))) (q (q (q (q (q (w 0x20a41ca8679142e 0x18fc32285ef11a6 0x111c38387150c96 0x12b41bc87110906) (w 0x10941d988ae82fb 0x28d421841ff87ee 0xa2c3eb81ff04b2 0x234c33186750d56)) (q (w 0x27044f884710072 0x1c1c38a87f502fa 0x120c223836f0e16 0xe625683790e22) (w 0xe4320865f08e1 0x143c2238483095a 0x1c6c00482b30e26 0xde438887070e2a))) (q (q (w 0x71438f871906f6 0xe61da836f0e16 0xe601c81170769 0xde438884830531) (w 0xd0438d417d8e32 0x125413d87051526 0x141438c83790e22 0x2dba0ffc1c50e3e)) (q (w 0x20a409081a5054a 0xe438781ff0d2a 0x1c74282827b0e0a 0xa620ffc1c50e3e) (w 0x1c740ff83bd02d6 0xdec1bc87110e2a 0x1c140e2871f0e32 0x4840d2416b84f6)))) (q (q (q (w 0x1c3c0b583e50a86 0x59c3ed40398072 0xe601c871a82d7 0x1acc3b2811304c5) (w 0x2f644a283bd10d6 0xfec27382c505e6 0x1c7c282852f07f2 0x1c1c38a83ed037a)) (q (w 0x1c14004871306be 0x1254151871b005a 0xc1bc87110e32 0xdbc38580390e1a) (w 0x72c1148220834b 0x85c3f486a7038e 0x1444256887d0c52 0x1c7a0e2c003092a))) (q (q (w 0x1c540d281c5037a 0x1c4c1bc87110e0e 0x1c6c01687050012 0xe4386836f0e16) (w 0x1c6a0bec17d0e32 0x231c0be870f0566 0xb201cc36f0072 0x151c3368007800e)) (q (w 0x74c01c402d89e6 0x69610c803882fb 0x2442098c131091d 0x97440388290aee) (w 0x52e0a58038838b 0x74e2da86370799 0x15520ffc4ab144d 0x54210cc0c50192))))) (q (q (q (q (w 0x2ac32582191172 0x88605881010866 0x16f211cc8a10a49 0x95c0c442598162) (w 0x62608b81e50616 0xe2131cad30ed9 0x5d401c414d829a 0x51e0a3803882eb)) (q (w 0xe20b0c1610071 0x13dc3dd415f82be 0xa6616088a484f7 0xa8e2a4853f0f65) (w 0xe2152c9d30071 0x8bc26d417182e2 0x86e10d8a308567 0x2641db8319001d))) (q (q (w 0xa2407f80f70d0a 0x2a62007c06d050e 0x209207bc49b0792 0x243cb40ff8a4e) (w 0xa2641482f4850f 0x67217ac1170d7d 0x5bc01c436f861a 0x78e0f1803882df)) (q (w 0x216a1bcc05b0f9d 0x14f409343958012 0xbd608982f4824f 0x18b2030c11d00c1) (w 0xf7c30b43b38742 0x2160428002876b 0x1df2012c0250005 0x56444143b78976)))) (q (q (q (w 0xa6e14d84388773 0x6204ac2570129 0x5405b4019823a 0x2ce0598214802b) (w 0x168a05bc22f0641 0x106443c4215845e 0x24609180908643 0x43217ec34f05f9)) (q (w 0x48c183410d823a 0xc1e05886708247 0x9121e6c1170c85 0x120c1634245815e) (w 0x7660ec8038858f 0xe20edc1db0071 0x77c01c41498292 0x84e109803883bf))) (q (q (w 0xe20eac1d50071 0x19401c406b80d6 0x17e02f803880cb 0xe2031c0630071) (w 0x53c01c415d82ba 0x1a60348038829f 0xe20b6c16d0071 0x314002403982e6)) (q (w 0x5ce511827c800b 0x1eda13ec487056d 0x7ea15bc36507f2 0xf4e05680df003e) (w 0xf561b688d90ac1 0xf7612a89670d6d 0x29ca1f1c8eb0f35 0xcec56b43e783aa))))))) (q (q (q (q (q (q (w 0x2a341ec80ee8677 0x2122077c31b0676 0xcd64698829066a 0x20a445d8a2f0605) (w 0x299c01982e68607 0x5d40a98475057e 0x21c24740398072 0xe3c57882bf07da)) (q (w 0x54c09d816e810f 0x243448b89610386 0x7942f785d11172 0x5d40b281708677) (w 0x3ac041866482cb 0x20e085810f01d2 0x1772085c4ad03b9 0x1b6c4bc81718b06))) (q (q (w 0xcb41c0438f892a 0x114428e43d98706 0xff602f8a7487d7 0x2394250813f08b5) (w 0x5d2201c2330942 0x5740238185028e 0x13043108012808f 0x11e023816c82bb)) (q (w 0x4a203c3a108dd 0xecc203840f080a 0x10162ea82f28767 0x25c038807d0025) (w 0x7540c2407b80f6 0x14240f5821c80fb 0x16dc2cb858301ca 0x5f411d409783a2)))) (q (q (q (w 0x47c0d7828d03b2 0x1992072c2690426 0xff404881eb80ca 0xa3409180f501e6) (w 0x1dc2079c12903be 0x3d61e083c90a26 0xffa050c1cd0141 0xeec0b541238186)) (q (w 0x199210ec3bd0242 0x90a031c06300d2 0x21ac09582e907ae 0xe6c006835b00d6) (w 0xeec121838885d3 0xe6c006840b0242 0xff618e86c28487 0x77c4f5807b0cc9))) (q (q (w 0xffe0ef816e80f7 0x1ec19fc359067d 0x25ea203c06b00f7 0x34072440983be) (w 0x103e4d88a8281cb 0x47403781db0131 0x17c06a8b8483b7 0x70206ac2d702c2)) (q (w 0x57c136807f03aa 0x3b408641618986 0x8ac500410d8832 0xdb40628aca84db) (w 0x7aa16bc1010ac2 0x19e407a41eb80be 0xc6417b82de81eb 0x28b417382e1008a))))) (q (q (q (q (w 0x341588397059e 0x12342448b6e808b 0x53e0a7846285bf 0x7ea10dc21b16ed) (w 0x19ea0fdc1f905e2 0xfdc22c42e183ce 0x68c17180a085cf 0x22541a284048143)) (q (w 0xb8407d80c10ec6 0xb5c34780c68183 0x3ee2f785931172 0x17bc2c982d708a9) (w 0x1bc13580828347 0x262135c00d00da 0xd6403885ef0ce6 0x1b7c365864b023a))) (q (q (w 0x1f2171c44f0862 0x76c07e809901d6 0x1b2c08e835900e2 0xb8c19880a10dbe) (w 0x3419283450d1a 0x22fc436824480fb 0xf341ee85e70ec2 0x182420288af08aa)) (q (w 0xf141df86e70ba6 0x2c8c11680b105c2 0x1f204cc1e5022e 0x2c8c112809911aa) (w 0x1f4408b81e5077a 0x222c122876080fb 0x164c45c886d01c6 0x16bc26b867f0cee)))) (q (q (q (w 0x45c058822d04e6 0x1292075c25104aa 0x38c010801f09c2 0x16442b08b0d09a2) (w 0x170c06280c90cf2 0x200412c83e30b82 0x45c05881e501d6 0xf8a00fc25104aa)) (q (w 0x1db4122c5d315a6 0x14d4255801f068a 0x1f41278255083e 0x45c27487e50fa2) (w 0xf141df850f0162 0x2e2a00fc1e50202 0xfdc060407d804e 0x2c41e283bf0132))) (q (q (w 0xcea060c257022e 0x28435786c500d6 0x95c060848905be 0x4cc00f81170202) (w 0x3061558656803f 0x1d740fe8b7b00f9 0x2c401f407d917e 0x7c2418490807f)) (q (w 0x202456541338fba 0x107c23f8153094e 0x4cc3e382cf0162 0xefc12286e68267) (w 0x962122c1e5078a 0x1d82171c1e5094e 0x164c45c888b0de6 0x4da178c0b103ca)))))) (q (q (q (q (q (w 0x114c30d85c913e6 0xbc433f84d508a2 0xb8c11682730b5e 0x1f1c167847f02a6) (w 0x9141a284910906 0x107c29a80b10956 0x1dcc3e881e504a2 0x7c099824f0fba)) (q (w 0xd1425b84d48267 0x1eec44f809908a6 0x17ac27888bf0cf2 0x7c12a827f0bce) (w 0x4cc0e387730fa2 0x1db4173401f8fba 0xf141df8ad3115e 0x266113822d04ae))) (q (q (w 0x22542f584250ecd 0x2640e384b504fe 0xfc112851f0926 0x1dcc3e883bd04ae) (w 0x9c400f87e50aa2 0x13a408b87dd0846 0x2994009401f9156 0x9ea01fc00d05a2)) (q (w 0x1f1a04cc7c70906 0x107c51687e5042e 0x1eec2338a0307da 0x1f7427b839715ae) (w 0x1f8c1e3822f0f1a 0x1f0a099c01f077a 0x108412881cb0046 0x292c1408209120a)))) (q (q (q (w 0x8bc2f785d11172 0x200c538402383ca 0xd209bc39f0012 0x179c09d88bf0566) (w 0x1aec0e6823d0d72 0x8bc0338073056a 0x200c009403583ca 0x1e2c01a807392b6)) (q (w 0x20cc544866500d2 0x45c1de87911492 0x26c27683c7073e 0x13b41e382dd0f16) (w 0xbfc1f140358266 0x32405881e504b2 0x9120e3c1e504b2 0x2c412a80eb068a))) (q (q (w 0x1054033803e81d7 0x203405080c30d9a 0x1f7c00d81c701d6 0x1ef2075c7770faa) (w 0x1184075848309d6 0x1a40e3822d044e 0x20cc54486650036 0x1f7c3ea8777143e)) (q (w 0xefc1e287e7073e 0x243e484ed0f1e 0x1f243ef81170312 0xd43c787770faa) (w 0x4cc004801f09da 0x23541f4818c803f 0x5c3d24035801a 0x49c205836681d7))))) (q (q (q (q (w 0xe7404d87910a7a 0x13b416e878b0f02 0x7c1de84e90b96 0x201c2fb8302824f) (w 0x26c42b0413384ae 0x16ec357860d0ba2 0x2cc1c388bb02b2 0x79412b829f0266)) (q (w 0x1d7c3d48483088e 0xa242dd418d85b2 0x1e9c04d85ca8413 0x19c03942278012) (w 0xe7c4198a890cca 0x22fc2f3823d0d7e 0x89c3d9841f0842 0x1eb42e582d9045e))) (q (q (w 0x7c09384e9077a 0x95c104880080e7 0x26c080822f0f9a 0x6043e2420986f6) (w 0x1b3a0c0c0090412 0x22fc2f3823d06b6 0x4843f0843d1002 0xe74117833d081a)) (q (w 0xf0c1e580730302 0xef409384e90b96 0x23540924073803e 0x2062092c40d0242) (w 0x8743d7412789ba 0x53a00fc01f00e6 0xf1c3a940738576 0x8e20a7c7410e8a)))) (q (q (q (w 0x13b40a74181895a 0x1e2a11cc01f0413 0x1e12122c7df078e 0x7ea13dc7c9078e) (w 0x1d8c325825d1172 0x12a2144c1e50862 0x10240b6817500be 0x200444f82250276)) (q (w 0x2c4c01c405f83be 0xe603581df00be 0x1b341e7834f0511 0x1ef422386050072) (w 0x1e3c3ea80b109d6 0x694004827b095a 0x13ac13a878282db 0x9140b683c70f0e))) (q (q (w 0x86a0b6c00904f6 0x1abc12c828b116e 0x1d8432d86670cfe 0x111c24180b305e2) (w 0xf1452384eb0f7a 0x9ec256878f0faa 0x5d621381e50012 0x2b142368233115d)) (q (w 0x125456881808437 0x13ac3c18483051e 0x14141e383c90f0e 0xfc421283f702ea) (w 0x91413d810102da 0x1bec34b416d8012 0x123a0bac49d0ad2 0x9d41968329097e)))))))) (q (q (q (q (q (q (q (w 0x100c0d5822b115e 0x1e942238483092a 0xf0c1e58af509d6 0xb643d684ad0a0a) (w 0x1d7c3d387810b96 0x8e4276816d0f52 0x5b6004801f09d2 0x237211cc64d0f21)) (q (w 0x163a122c00d1492 0x1dec06e822b01ea 0x916122823881eb 0xf1c0068a1f11b9) (w 0x13b411c853f048a 0x7c2748209034a 0xa8c152420982da 0x7c0b682090e8a))) (q (q (w 0x20ec4f0808282db 0x1fc07881848107 0x30c0c582588413 0x16cc29b839309aa) (w 0xaac1b941a18342 0x14943b084dd0282 0x2c45688237101a 0x25a40c2414192de)) (q (w 0x6840a081871076 0x1f1c16781ff12de 0x199c33f86af058e 0x291c2ec85f505e2) (w 0x109421383f71486 0x1dcc3e8837b07da 0x9241e283bf0a1e 0x1d440f287bb0fba)))) (q (q (q (w 0x18220a0c00d003e 0x10c4259864b05e2 0x8220d0c0b10512 0x77c4e781ed03b6) (w 0xd0c1a786cb0dbe 0x20a0f6c00d023e 0x3a407e807100de 0x1b7c03d800b01a6)) (q (w 0x7b40d081150d96 0xef408f88d50282 0xefc28787730fa2 0x7c3a88249078a) (w 0x343dd87af0fba 0x5b427984f10f1a 0x1c64ee87e48017 0x5b400f87510016))) (q (q (w 0xf1c233878c8017 0xa43f7408387da 0x203c414856910fa 0xa628286410c7e) (w 0x3f61e384f70f19 0x119c4e7826113c1 0x20a432941418686 0x1fc0af86950382)) (q (w 0x8944d6826513f2 0x340ef80d50032 0x1fc13a87c680ff 0x7cc36580fd0f76) (w 0x7c3a883bd0052 0xf041e487730fa2 0x20c3ee83c70f1a 0x5b43d7800b0fc6))))) (q (q (q (q (w 0x20e1198ad080ff 0x187c03680650121 0x1bda048c00d023e 0x2b5a07ec2470252) (w 0x1f8c1e3878d072e 0xef40b687af0016 0x199402683928017 0x9a413c811f1406)) (q (w 0x1f94005804d883e 0x5b400f875100fe 0x7e2d080ce8017 0xa9203fc4b50529) (w 0x25640b541298a92 0x874005416b8242 0x5b645b85fc8017 0x280c03680650d09))) (q (q (w 0x77c08f8081021e 0x21b450d815080cb 0xfdc06482191172 0x248c3258641120e) (w 0x1b605884330512 0x3f40c2883b1545 0x1ec06980e901e2 0x1b408a86cb0dbe)) (q (w 0x12b408f88d503da 0x9c43b987d10016 0x1c4006850f0fba 0x1f1c279878d0f5e) (w 0x20ec03581b481d3 0x454365808100ca 0x47c0f6841d00da 0x1dcc3e8800b095a)))) (q (q (q (w 0x1e3428787dd04e2 0xf6c3e387af09e6 0x206038800d01d2 0x22e441481fb04cd) (w 0x1374325863f038a 0x3a60f281e1085a 0xe4a078c1ff00d9 0x1b2c36f807b01a6)) (q (w 0x1dcc16780f1022a 0x2c407483ed023e 0x7b400587d104e2 0x1ebc28787dd11aa) (w 0x1c404084f30f1a 0x215c1f6846680e3 0x1f7425685050016 0x2ce4415826c80f7))) (q (q (w 0xfc41fb8ad1115e 0x3dc54c81f7093a 0x45436581df0282 0x1dcc3e8800b00f6) (w 0x26428287dd15ea 0x88203dc7c70fba 0x290c3b689f1120e 0x206282885707e2)) (q (w 0x20a40cf8493128d 0x20ec59c814b00de 0x1b2c0ef8293049e 0x16d42d98081022a) (w 0x89411582330f76 0x1e3405880530572 0x1f1c2568af500f6 0x1dcc3e8800b06f6)))))) (q (q (q (q (q (w 0x3408f85050fba 0x278420b804480df 0x1bd4110407b947a 0x27d43208907101e) (w 0x77c0ed82008103 0xd0c1a786cb0dbe 0x14c112811f0102 0x5ec5134081801a)) (q (w 0x1b2c0ef82931076 0x14c1128081022a 0x47c037807b0f1a 0x1f8c00585210a96) (w 0x343d787dd00e2 0x20620f846680df 0x134048806505f1 0x454365841f04d2))) (q (q (w 0x2c409180aa809b 0x1b2c0ef89ce80cb 0x47c0328343069e 0x1e3420f826904f2) (w 0x101a032c7dd0102 0x1b2c13482790642 0x1f8c0328111022a 0x1bc3f287af00e2)) (q (w 0x1fac4a980aa80cb 0xdec21480c31236 0x2c03d878d0162 0x1f943ee87730fa2) (w 0x246470894680f7 0x244249849508ad 0x10a40b780c302a6 0x14c40078031005e)))) (q (q (q (w 0x7ac07980b10cca 0x9a413c81df01aa 0x134365878d083e 0x19403d8111022a) (w 0x2c0f2806f0fca 0x1ebc3ee80710fc6 0x239c562400f801a 0x8ac11985ae805f)) (q (w 0x8c02287c68063 0xc6c07786a10026 0x23cc24a87e51752 0x1eec27987e3045e) (w 0x1f4400584f7072e 0x1d443ee81170ee6 0x11600687af001e 0x1f1c06183ed0731))) (q (q (w 0x95c0c4880b13ae 0x45c3b987d10016 0x3ea026c0b10fba 0x248c32589070192) (w 0x45c271834f063a 0xf9c0c240658162 0x9ac097834303b6 0x6c4838a030866)) (q (w 0x1be006811d083e 0x246c31180c90345 0xd1420083610762 0x45c4f8842f0866) (w 0x32416b40718162 0x17bc2c984551116 0x1c608b80710c96 0x248c48d83610ed9))))) (q (q (q (q (w 0x8b456985af0ec2 0x1c40e3825104aa 0x1dcc1bd806f00e3 0x1b2c3f280b1022e) (w 0x2c3e887dd00ca 0x1e3402680650dbe 0x1f743e8800b008a 0x3e3d7800f0ea2)) (q (w 0x5dc4f88a43085d 0x16442c985ed0c96 0x10cc1b0896c808b 0x192c1b889f1085e) (w 0x1362c5859310da 0xa1401880270209 0x71444f83770dea 0x162445f886d101e))) (q (q (w 0x2c44a685050b16 0x166c02c811a80df 0x2bd401885b30ab6 0xd8c0108a090f8e) (w 0x1dcc3e8837106ee 0x8ac282839b0846 0x2c058894d0466 0xb43f180170f1a)) (q (w 0x86007840d0ea2 0xf4c01886f5003d 0x233c45c81c50d3e 0x37401086230c32) (w 0x2c44a6850501be 0x5c3c6806f03ca 0x1d4401687e30fba 0x7e00587d1001e)))) (q (q (q (w 0x30c3fe821f0d19 0xe6c20685bf003e 0x1f940078751025a 0x7c358800e803f) (w 0x340c2401f8ea2 0xc6006883a8043 0xb4a037c00d1285 0x344d6407b801a)) (q (w 0x2ae00689d88123 0x8ea069c00d05a1 0x3445a40e9801a 0x3c600680f281df) (w 0x432023c00d008d 0x49c1b8400d801a 0x162c2c4886d1052 0x3de1dd801281e7))) (q (q (w 0x3ee1cd83e50249 0x102c17440fd801e 0x1b2c09581430a9a 0x8bc2b385e7047a) (w 0x2c3ee80fd0fc6 0x1e34058801f04e2 0xa42007c00f002e 0x1bc08f81d90062)) (q (w 0x30c084848e803f 0x95c23e8087057e 0x15743c04087895a 0x4541a7806c81fb) (w 0x17c1fe406d8202 0x1a8434f88b90c8e 0x13b43da87850dea 0x1d243e481a509d6))))))) (q (q (q (q (q (q (w 0x1b3202fc0090f96 0x1e3c223806d0072 0x69427584ed0f7a 0x1f9c3a987d5095a) (w 0xe602f839f0012 0x1e1c3c880a30f05 0x45407886c080db 0xbac1a188cd0836)) (q (w 0x4ec0a480330062 0x1994061806902ca 0xce4648a89071a 0x227c1bb8027019d) (w 0x9b42d780b10b42 0x203c26389ff0dea 0x1abc35388b910da 0x2bd401983ed134a))) (q (q (w 0xdec080806d03ca 0x27f420740338a0a 0x251c40388d3116e 0x125411580c100d3) (w 0x14c2418447051e 0xcc3ec87bf0162 0xdec080806d03ca 0x1bd419a86948067)) (q (w 0x1b62828483088e 0x240d284eb0065 0xce01c805f073e 0x1d5403684eb0e8d) (w 0xe7c02f80390066 0xce27484ed03ca 0x1ecc3d8806d0195 0x79427480330f4e)))) (q (q (q (w 0xaa019c39f0012 0x2a241eb866501a6 0x10341d185bf02d6 0xae019839f0242) (w 0xe2c544801b01dd 0x30c06483ed0ae2 0x138c4eb800501c6 0x11440682e1097a)) (q (w 0x95c27687850162 0x243e087cb022e 0x2c007802b073e 0x30c01a40338202) (w 0xb7c19d86ae806b 0x3cc071818900ae 0x95c08081170162 0x1ac1f4803e8073))) (q (q (w 0x4740e18708808b 0x235433e806b007e 0x4cc05085e50d76 0x95c25687830906) (w 0x2c27984f10072 0x1b3a02fc00f073e 0x1340328acb006a 0xdec27b87910162)) (q (w 0x45c3ec8101073e 0x1b6276800e806b 0x1e4405880b300e1 0x1efc241844700da) (w 0x17c3ec8117006a 0xac0f2837b0066 0xce080800b001e 0xe7c04384f701d5))))) (q (q (q (q (w 0x38c1708378806b 0xbd435f830b101a 0x95c3d4810103ca 0x2a2202fc2d9097a) (w 0x1840c6866507da 0x11401f87a500ce 0x3cc46a805f00d6 0x95c01a878105b2)) (q (w 0x2401987a70f66 0x2c007802b073e 0x1f2c0cb87c88067 0x26c01c878e806b) (w 0x1f9c4ed87908073 0xd600480350072 0x13b401a82270f65 0x2c007802b0066))) (q (q (w 0x26c27f82148067 0x1ac315403584ae 0x8f41ba86cf054e 0xbc46785e709ba) (w 0x200405885c3117e 0x172c11780350f22 0xcc211801709d2 0xe7c004800b0056)) (q (w 0xc2459e402b801e 0xe2c33280d30036 0xfb450383911512 0x275c06180c9018a) (w 0x1b43c582db101a 0x1dbc1cf800b04ae 0x45c3f0800f0f9a 0xce01580b90f5a)))) (q (q (q (w 0x8bc28282db005d 0x5c27485cb0f16 0x1f8405c80330846 0xae007800b0056) (w 0xce3a088ef0549 0x13a43a9884d0549 0x111c24a80688073 0x6c3a587470906)) (q (w 0x4dc332853f072a 0xe7c20f88331512 0x8ac11981010a42 0x1d14058805309d6) (w 0x2c03680330072 0xac34189090a42 0x15c2019c1e5001e 0x199406480c50036))) (q (q (w 0x20cc544888b01c6 0xbbc0328a1f009a 0x14841bd87d50f1e 0x1e0a00dc1170202) (w 0x1994249849500e6 0x1a844198a891752 0x1e143c380231492 0x2408b801b13b6)) (q (w 0x4041cf84e90a42 0x3f43d8401b89da 0x13b427489090036 0x3c015800b0066) (w 0x1eb427685448017 0x13a4341800b0e9e 0x2e007802b1212 0x3e3c289db0f91)))))) (q (q (q (q (q (w 0x6ac34a80ad0c61 0x93c149822513f2 0x125406685050d22 0x1e7c37687e28037) (w 0x1174137402b8016 0x1db42c987f5060a 0x1abc35382c50856 0x26940988447156a)) (q (w 0x1f443b987c70132 0x1e341e083f50a0a 0x2c3cf87e5010a 0x77c00d4033892a) (w 0xa40f9811f0d96 0x13dc3dd803308ca 0xf041e4854b0f1a 0x1dcc211808507ea))) (q (q (w 0x143c005879f0fa2 0xd5200dc7dd0fca 0xc1c10d8ad11172 0xa6058850515ea) (w 0x22e42368175115d 0xa2019c0410d42 0x112c3f287d10ee6 0xf0c1e5800b0f3e)) (q (w 0x1d32014c4f70f1a 0xd7c01482c107f6 0x2c3cf84f70f1a 0x1fda014c7e50a0a) (w 0xca01cc30f061a 0x1dcc0ce80b1076e 0x111c01c85050fa2 0x1f9425684950906)))) (q (q (q (w 0xb041fd81308067 0x7c430340398a0a 0x206c10b86a70fea 0xe401983f9075a) (w 0xa43dd8495088e 0x1f94282800b0f3e 0xc1c0418af28053 0xd7c058850503ca)) (q (w 0x1f443b98609026a 0x13dc3c6844b0fca 0xf62019c00b0f3e 0x21f435488f5019a) (w 0xf2c01984b307f6 0x1e7c27b878d06be 0xce3ee87e50016 0xfb40d883bb02cd))) (q (q (w 0x12c18b403f825a 0xed403b80ed12ca 0x93c27a80550d1a 0x2c3cf80cd01fe) (w 0x5e41d0812d0a0a 0xc2401fc03f0083 0x1f443b9878d033a 0x1163d787e5077a)) (q (w 0x12e59788fb110d 0x8ac119807f15a2 0xf2c05885050356 0x1f943e88773008a) (w 0x1eec24a800b0f3e 0x1fc40e940458fba 0x22e440788f50db6 0x1a9c354825d04b6))))) (q (q (q (q (w 0xfec43e80ff0d5e 0x33402282ed0966 0x1e7c3e880330f76 0xa43f285050016) (w 0x1f7401587510036 0x133402483168053 0x1e341d080410562 0xea41fc83c302ce)) (q (w 0x1e7c00d87af0052 0xac3a883bd0016 0x175c350401b8fca 0x13dc3dd89f90053) (w 0x2c3cf87e5045e 0x1f409e86d88067 0x10140f487ab04a6 0x42c26481f903fa))) (q (q (w 0x174c1af80b1045e 0xfb43fc404585e6 0x2dc36586271182 0xd7c05887d10552) (w 0x276c3d7800b0f3e 0x22444b540498f1a 0x2bcc0f3840504fa 0x125424e813504a6)) (q (w 0x18cc2e980450092 0x2c41af83cb0786 0x1f443b980330f1a 0x143c2a68505077a) (w 0x1e7c3f2822f04e2 0x1f7400d802b0016 0xdfc01385f28067 0xd7c3f8875d03fa)))) (q (q (q (w 0x1eec27b878d0162 0x1aa440788f51376 0xfec0ee887d0d4e 0x141401982ed0966) (w 0x1dcc00d802b045e 0x1e7c3f287dd0fa2 0x249c3c6401b8016 0x2b4425a804a8067)) (q (w 0x8cc11583fb15da 0xf7c5768040808b 0x1ebc12d813f099a 0x1a045978905014a) (w 0x1f443b9802f038a 0x1eec282800b0f3e 0x22e42e8869509ee 0x13dc3dd89990d42))) (q (q (w 0x5ca020c7e50a0a 0x116119804509fa 0x266434a88290082 0x1f443b984f70f76) (w 0x1f94282800b0f3e 0x1a7c02285188083 0xdc430c88cf1052 0x1043c680b106be)) (q (w 0x2c3cf87d10ee6 0xac28287dd0036 0xfa020c7c70fca 0x1e7c34087af07be) (w 0xc2401587e50016 0x1f7424d85150d2a 0xac00d87e50a0a 0xfe3a880410f8e))))))))) (q (q (q (q (q (q (q (q (w 0x1e34058835f1289 0x1e7c020849b007e 0x14143ee801b0016 0xfe3a887e50056) (w 0x1e7c34a8805056d 0x13dc3dd89990016 0x2d0c3c640418a0a 0x1e7c01f83f90082)) (q (w 0x1f94015801b0016 0x9c14d403f8fba 0x23344ab8abd0da2 0x2643dd8495088e) (w 0x14143e8836909ee 0x2a6c1fd803308ca 0x1a6c414887f0caa 0xce005879f0d2a))) (q (q (w 0xdc430c88290089 0x13dc3c680b106be 0x146428a87bb0936 0x1f443b980330dea) (w 0x6c015803f0a0a 0x1f743f2800b0f3e 0x13dc558878c8067 0x21b440786f50f76)) (q (w 0xcc1b2881b0d4e 0x6c005879f007e 0xce3ee87e50056 0xcc11780291231) (w 0x1e7c3f2801b0056 0x7940c1401b8016 0x9a40ae4029819a 0xbc3138aa08067)))) (q (q (q (w 0x2cba017c0cd0ace 0x1a842e8820d0592 0x125406681e50a3a 0x1b2c36f83fe807f) (w 0x191c106831d02a6 0x1a8434f813b0ba2 0x3340f2851d120a 0x10624a800b0f3e)) (q (w 0xa7401e80430abd 0x38449d8978807b 0x2cbc0d4803b04be 0xee06681e5041a) (w 0x173c4078913052d 0x16f442c803b0b92 0xee24a80cd03ca 0xdc07080190b3d))) (q (q (w 0x142e7801d0b22 0x89411582330052 0xbcc2f0803d0076 0xef41e484270b62) (w 0x1e3406687d10ee6 0xfcc1f781e50b0e 0x62002c00b0f3e 0x155c17c868d00c2)) (q (w 0x173c323831d0d96 0x1f4411282330052 0x1e3449487dd0a42 0x76005879f0b0e) (w 0x7401f86f10081 0x1d4429083f3000a 0x1e7c24a80cd0f8e 0xe3a002c7dd0016))))) (q (q (q (q (w 0xa0c574803b8352 0x19dc33a88b9101e 0x24400c403f8cfe 0xdc08a86cb02c2) (w 0x1f1c3e8829d007a 0x6ac284825e8033 0x16942d385ff0bbe 0x79459785851422)) (q (w 0x2a844dd403d819a 0x17242e7880f1226 0xf624a80cd007a 0x191c1ac81f30d95) (w 0xa403185cf05ca 0xf411282330ade 0xb0c34684d50562 0x64192832f068a))) (q (q (w 0xef40668773057e 0x1d4408f83c90782 0x1e340f284951252 0x1e7c290803f0b0e) (w 0x2cba00cc7d10016 0x174445c880f0076 0x24d41c2862f0c4e 0x33429087d10032)) (q (w 0x10200cc00b0f3e 0x7424a851d10be 0x13dc3dd80050032 0x1d443ee85870f1a) (w 0x2c3cf87e30f8e 0x6c2a084a2800b 0xd5c01940198ea2 0x1d4400d85410d0e)))) (q (q (q (w 0xdc459984c0803b 0xd7c00e83bd009e 0x1e7c00c878d0162 0x1d4400d85410016) (w 0x6c00287af0826 0x2c3cf87c70dda 0xbcc42c80f4800b 0x3341f98427084a)) (q (w 0x6649b83c90782 0x13440d5822b08c1 0x3741c0842b09ba 0xfc08185911226) (w 0xf241e08495019a 0x1fda00cc28f0032 0x14043b682f3095e 0x24dc00c80a710b2))) (q (q (w 0x111c24a83c10792 0x150442383b28033 0x2643dd80190f5e 0x1f743e8877309ee) (w 0xac23287510a42 0x6c005879f000a 0x6fc4b281668033 0x15042098ae70022)) (q (w 0x161c3d78269025a 0x1d441de80190f1a 0x1e7c002802b08ca 0x662008c01b0016) (w 0x15d42f8805d055a 0x10dc3464019902a 0x1b2c0ef80190612 0x191c06f831d00ae)))))) (q (q (q (q (q (w 0x1f443b981030b22 0x1e7c06681e50ea2 0x73c4e440198016 0x5c44088509022a) (w 0x834597802902ae 0x15843b685b70366 0x2b405388590bfe 0x1f443b983ef0032)) (q (w 0x111c24a836903ca 0x119404c8937019a 0x1eec005879f051e 0x663a8811f09ee) (w 0x7cc2e489150ae1 0x191c01480df0eb2 0x40c01785911226 0x204a00ec495019a))) (q (q (w 0xa61a781151552 0x285428383650891 0x16dc01482110eda 0x2b442c85ff0bf6) (w 0x24a400c803f003a 0x79429087d10ee6 0x334223849506d2 0xa3c2328099126e)) (q (w 0x1e7c01584f70f76 0x4b41d940198016 0x1f7400c87af0a82 0x4400d80050ea2) (w 0xdc44678102800b 0x143c680b106be 0x14843e8802b0022 0x16005879f0036)))) (q (q (q (w 0x28ec45781870155 0xc8a008c3ed07e6 0x1a3407c83590562 0xbf43658557023a) (w 0x1dcc1de83c90022 0x2c3ee879f0fa2 0x8bc21182710aa6 0x4200cc9290fc6)) (q (w 0x6448188110696 0x29427b87bb092a 0x2b043bd878d04aa 0x8bc4ed843502aa) (w 0x1dcc37687e30aa6 0x9c400d87dd0fa2 0x33400281170846 0x15c200cc00b0f3e))) (q (q (w 0xf4c070809d014e 0x164c45c86771596 0xc3c510865b0fea 0x760f28117062a) (w 0xebc1d68af70d25 0xc0f2801d07a2 0x760668447126e 0x16f4491825504c5)) (q (w 0xa60f281171016 0x1b8c32585711471 0xbcc3b684970866 0xa405680a710b2) (w 0x1eec00e8abf022e 0x19b404c893709ee 0x1fb43e887730fc6 0x45c06680190f8e))))) (q (q (q (q (w 0x2c3cf87dd000a 0x2641208222803b 0x192c33380ad014e 0x8c3bd878d0c5e) (w 0x1f1c00e822f13b6 0x1f443b980cd0032 0x45c005879f0fba 0x59c0b14019800a)) (q (w 0x1ebc00d801d9252 0x15b414040298032 0x201431c87f08057 0x2b5404985bb0582) (w 0x1f1c017c003045e 0xf2c29087d10ee6 0x1e7c001855d0786 0x1e7c3e886b50016))) (q (q (w 0x6400d80cd0016 0x1e7c014878d000a 0x244c43140058016 0x16cc54185610b9e) (w 0xbec34a85bb0326 0x14140f280ad014e 0x223412d825d07ea 0x6e08a8bc88033)) (q (w 0x203c0538193012d 0x172435281a7117e 0x29ec12b8a570272 0x141411781e5019a) (w 0xce1e482bc8053 0x1bc00f817d0121 0x860ec8020803f 0x1d4201dc04f00e9)))) (q (q (q (w 0x162201ec7e3005a 0x1e3a01fc0dd06a6 0x81c59c404189d2 0x14ca021c4ad1052) (w 0x206c4b7851707f6 0x22e441486a11536 0x79457a81f90b76 0x12022c505095a)) (q (w 0x13a43d04049800e 0x1360d2801e8097 0x102027c4ed0009 0x2c002804b0006) (w 0x14fc00f4041809e 0xe5402640538f46 0x1e6c2ca8858809b 0x196202ac22f0a76))) (q (q (w 0x192c05680a710c6 0x8bc011853b0c5e 0x1541794023822e 0x45c15781010ba6) (w 0x8c1f983ef045e 0xfe408980288047 0xa6066873300a2 0x1e9a028c6fd0f25)) (q (w 0x39c002400f801e 0xae402940558016 0x1e5c3cc875b00aa 0x104027877f0012) (w 0x1d0c002800b123a 0x132029c00b0f26 0x243c28749010a 0x45420486ba809b))))))) (q (q (q (q (q (q (w 0x223401f8225049e 0xfe0668757008a 0xfc02ac8ef003d 0xfe3a081a5009a) (w 0x13401f801900a9 0x1d040d287570f0e 0x10402780050cde 0xb043a6401980a6)) (q (w 0xd7c1e588a515da 0x126c576403f8a0a 0x8cc01f88ad128a 0x14140228af50456) (w 0xa8c00f404586be 0x1ea43af80cd008a 0x69400487a705b2 0x14c00c87810e8a))) (q (q (w 0x660278041000a 0x3c3c387570045 0x2c02880090a1e 0x10400c89db009e) (w 0x3340174023800a 0x15741e183cb006a 0x8c3af87a90f02 0x240058051001e)) (q (w 0x64027850f000a 0x151405c800f8082 0x13c020850f0f5a 0x1d04024800f801e) (w 0x6f43aa4019809e 0x1cf402080cd008a 0x2c400487490e96 0x1400780070e86)))) (q (q (q (w 0x1e5200cc0190016 0x5a42758111028a 0x1e643ad80410f46 0x13c3bf80090f2e) (w 0x3c00280190016 0x2400587970136 0x8e0208019000a 0x116004809b0f09)) (q (w 0x11602281bd0f21 0x1f2a01ac0090069 0x15741de8009067a 0x16ec5be802e8093) (w 0x79456a80cd0202 0x15741e183cb06be 0x11401a84230092 0x13c0028023074e))) (q (q (w 0x660208019001e 0xa2011c0070e9d 0x2c3ce80230f9a 0x3c00c80050082) (w 0x2c0de87e08017 0x1600780050032 0x201419c835d0dfd 0xb43a1400b87ea)) (q (w 0x5f4010400f8f42 0xe6c20683888033 0x23a40094021859e 0x268a011c41d082e) (w 0x8c233402983aa 0x24a40094023872e 0xf2411f401395be 0x133427a80f6805b))))) (q (q (q (q (w 0xbe09083df0742 0xe5c01188c90179 0xd62358b6e8047 0x2020c0050499) (w 0x84c00f4001800a 0x101200fc54b000a 0x23c0d6404593e2 0x2c499825d0d2a)) (q (w 0x33428283f5111a 0xc025400b800a 0x13600282028093 0xd02027c005017d) (w 0x144584051800a 0x15600282ca80a7 0x1ea02bc0050599 0x1416a405d800a))) (q (q (w 0x18600281ae80bf 0x8d2031c00501d1 0x143634065800a 0x1a600281ee80cf) (w 0x2ea00ac0050029 0x140f1406d800a 0x1c6002821280df 0x51a039c0050299)) (q (w 0x140724075800a 0x11e002804680ef 0x3203dc0051125 0x229448d4005800a) (w 0x1d42006c157016a 0x1f8a03ec7490012 0x4a43c640838b96 0x4a43e340858e82)))) (q (q (q (w 0x12433640878e92 0xa1c3cf40498666 0x158402d80da811f 0x137c1f085b3016a) (w 0x203c2c6820b1362 0x17a40ab8159100e 0x9fc42985e50bce 0x16e0898155039a)) (q (w 0x2d400682c112e9 0x36066835f0006 0xf0c5ec834905e5 0x1b544d0802b0796) (w 0x7340898231093a 0x6dc14c891a8057 0xac063800d06da 0x3341af8003126e))) (q (q (w 0x36089825104aa 0x8e3cf80230f19 0x234045805900f1 0x9fc04480e08057) (w 0x207c2f285890862 0x16608b825712c6 0x1f8a03cc3c700ad 0x22e480808980a6)) (q (w 0x17bc323804504fd 0x23cc350869f0452 0xfdc04482570dea 0x4043ee80790116) (w 0x45c3b487bb0fa2 0x8c02082570f5e 0xf1c48040238ea2 0x47c018828c808b)))))) (q (q (q (q (q (w 0x1cc026403180c2 0x7a039c06d0cca 0x7a03cc5210a1e 0x7e02980230a42) (w 0x1ef408b82570089 0x8e02087470f06 0x283a00fc051003d 0x74458587390656)) (q (w 0x69c40f88210862 0x45c04a80590316 0x1d44301876b04ae 0x33408083f50fa2) (w 0x18443a74045803e 0x114004801f0f8a 0x1a44102800a808b 0xd7c3f886270c0e))) (q (q (w 0x1d243a0814f088e 0xfd406686ef0046 0x2e282850f003e 0x112011c4f30ea5) (w 0x1d402640458996 0x1c4030806d0062 0x180c267876a809b 0x7c1fa8117019a)) (q (w 0x8c02cc257008a 0x8c02c87408047 0x1d4202cc01f0006 0x22602c801f0dde) (w 0x2241d2806f0a05 0x1484011850f0a9e 0x224004800a8047 0x1a2005c0590046)))) (q (q (q (w 0x2c00f837b00a6 0x14e00580790047 0xd3c2fc818b0b71 0xd4c55a86290d2a) (w 0x16610b8483076e 0x1ed2034c4ed00a5 0x1be020878301b2 0x943c380590f09)) (q (w 0x14141fa80cd0202 0x14c004806f092a 0x2c13880690046 0x1eb4005c01f008a) (w 0x2c27987b08047 0x56c01a820e804b 0x7c06688071052 0xdbc37a403584ae))) (q (q (w 0x95c34a83f90302 0x1ea43af80350e66 0x7c01c849506d2 0x1e9c3d284830a0a) (w 0x8c00587af0012 0x2e2201ac041004a 0xcdc4e88b3906fa 0x141446988290086)) (q (w 0x120c2568447004a 0x1e943d780090f4e 0x7c00580cd0046 0x4ec03340438082) (w 0x1d140218651157a 0x1e9c0128495006a 0x2c3d287af0012 0xc7a012c0410046))))) (q (q (q (q (w 0x111c001850506be 0x243d38483095a 0x7c01287810f5e 0x104011800b0f4a) (w 0x1bd4145803e806b 0xd434a86510cea 0x1ea43af81bb076e 0x111c001850506be)) (q (w 0x243d38483095a 0x7c01287810f5e 0x104011800b0f4a 0xba005c0170007) (w 0x1443ee401f809e 0x7e00f80028047 0x56c107809f110d 0x20a012c8071052))) (q (q (w 0xbe001842301f6 0x1534001812b0285 0x1b2c29082710a1e 0x1fa01ac0230336) (w 0x221c1f086f516da 0x17942f38829101e 0xfe01184950a0a 0x95c00b878d006a)) (q (w 0x40401787bb0fa2 0x35a00bc0410006 0x14400b402f8602 0x5c025879e802f) (w 0x10e00b879e806b 0x72c114832702d9 0x144459d84850302 0x12b424184470a5e)))) (q (q (q (w 0x125402180090f2e 0x1e5401180350a0a 0x10412b80170f32 0xbc001803d0013) (w 0x3e0018009001e 0x1ca00bc0210005 0x86038806100be 0x1043dd81290e8d)) (q (w 0x240288750805f 0xa2c4b7816c806b 0xfb41c880208087 0xc1cd80231536) (w 0xdac0dd80648043 0x19e44ab828b13f2 0x1a9c35587f5101e 0x111c25687d10042))) (q (q (w 0x8c0178483076e 0x4a400580850a0a 0x2a14021400b8006 0x234c41486550cf2) (w 0x233434a869b0d3a 0x4a43e8800b0dea 0xbc2418447095a 0x2e01180030012)) (q (w 0xd40058017010d 0x2e00780030012 0x1e5400785490495 0x1e7c0d2808f0046) (w 0x2c00180090e86 0x9c2ac40098082 0x242c4ab845b0c26 0x1b442e887f506a2)))))))) (q (q (q (q (q (w 0x60435786a7039a 0x108c12b8b6f1676 0xe424a85050006 0x14bc1628447095a) (w 0x8c24180090046 0x940dc8b548017 0x66c09083ed0d96 0x2c01f87c70e66)) (q (w 0x1e340418257019a 0x19b43e887bb0a9a 0xdec00184230a42 0x8c13881010012) (w 0x2e0288041003e 0x108c04184e90079 0x2174305400f8006 0x1a5434d820511a6))) (q (q (w 0x27e424282170cba 0x5fc03a8046802f 0x860388031009a 0x1d4401080010031) (w 0x5c00440018016 0x8c24184ad0a0a 0x63c2264017888e 0xedc0dd80650316)) (q (w 0x111c00b835f095a 0x1d0403e84950906 0x141400487470e96 0xc00380410046) (w 0x2c000801f001e 0xe02087ba8003 0x1e0ed81d500c5 0x43f280810f3d)))) (q (q (q (w 0x2e11481f48013 0x1004291845111f1 0x42f1880f10da 0x5e12a861c801f) (w 0x10bc29c8347001d 0x1d8400d85930c96 0xf1c4368a8f07aa 0x2c00b85af0b66)) (q (w 0x6a007c2a1022e 0x162c50c82d70ec2 0x5c2d985af001e 0x2e08b82a10016) (w 0x17c003c007139d 0x1b7c19f80010fca 0x154c37183ab0d96 0xf1c3ee8483092a))) (q (q (w 0x1f9428782710846 0x15c004878d0f3e 0x3e00084650006 0x1f9400782430f5d) (w 0x2b6a007c0010f3e 0xe0c313880f07d6 0x111c06882c50772 0x1cfa00bc3c706be)) (q (w 0xd34320892300f6 0xb42ce849f149e 0x8c413b8195115e 0x1e2200cc255022e) (w 0x75a00dc3f3068e 0x17c42f38997055a 0x182425082a10392 0x45c00c8033115e))))) (q (q (q (q (w 0xc4c22f401984aa 0x15fc3fa807b0056 0xd3432586411246 0x15e42ce849f149e) (w 0x31c0ca88af005a 0x45c118827304ee 0x64422f401f84aa 0x15f415684250056)) (q (w 0x17ac4cb85c70fea 0x7242f885e50bce 0x18242bd84a10542 0x111c1e4802d115e) (w 0x45c00d852d04aa 0x212c1504021819a 0x8415e88af0942 0x95400d8019003e))) (q (q (w 0x45c06684470a5a 0x76c01480628033 0x1b2c36f811d067e 0x2b040aa89290032) (w 0x40400e87af022e 0x1f943e880570006 0x41b4800f019a 0x5c15e8b2a8033)) (q (w 0x2b04223852d003e 0x215405480af02aa 0x1b941f98117019a 0x1a00bc35f078e) (w 0x4740028015067e 0xfb400b86cb0dbe 0xf1c42a86e5014a 0x1f943e88101022e)))) (q (q (w 0x643c6835f019a 0x40018057001e 0x36006805a802f 0x1b7c1ad8015000d) (w 0x4843f284130d96 0x120c00680078002 0x1e3400b87af0fba 0xc02b81010032)) (w 0xe00780cd0fa2 0xcfc0b081db00c5 0xd80d6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127),(1,16643842113),(2,140202430595217),(3,16644841488),(4,16644743254),(5,435582200996430788467916615270105585557521),(6,140203236475025),(8,2854842511809787673245820418546346945073856558),(9,140203236434124),(29,74961702778785067072487572),(32,229),(36,117661972267093),(40,249),(42,213),(43,124),(46,1548462),(49,17114185900),(54,1220742),(59,2089153),(99,1819512527936544812),(106,127008022601863),(128,67),(131,794795288322518689197960208428),(140,1441205211434975279),(170,562985691508899862),(173,1860034479557951510),(175,15503581351),(249,1585329197751713809),(366,14227914836),(392,140203236532439),(398,1585329197751697425),(492,1540278906820091926),(514,2292174755704676234238833057022001),(662,309517049934625056153391317009),(714,176477454991367),(725,63140865368411049205159431708470730758),(753,1878069770868924493),(768,3318087),(822,139104865665236),(874,4612194975767178092576),(881,34156139369260889183625233),(882,3579091739247999860801),(1026,3383639),(1031,3416445),(1083,2892097),(1128,227064654053463),(1172,17114554581),(1210,391859901523296276),(1272,12987016787981436035104),(1376,4612122917624860639254),(1391,17114652879),(1396,227055460081726),(1428,423386199433150484),(1459,1468229559991721990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x3e4f885e30c81 0xf1c24a800b0dc5 0x35403680048017 0x21dc0054005801a) (w 0xf1c00286cb063a 0x1eec3e8810100ae 0xb743cf87e50f8e 0x400487dd0006)) (q (w 0xc443d740058082 0xc3e387e5000a 0x18fa002c0010f3e 0xc2400881f311a2) (w 0x2b0429682550026 0x9c43f1855302aa 0x33421187e50fa2 0x13cc00087dd022e))) (q (q (w 0x1f94494800d0d96 0xc3e38101000a 0x41c08c40098002 0x3c36a8011080a) (w 0x1b941f987dd0aa6 0xd7c1e381551582 0x2416e80490cda 0x9c421180cd022e)) (q (w 0x1f943dd87d10202 0x141bd80030f8e 0x16aa004c0410002 0x56c40785e307b2) (w 0x179c2ca880515d2 0x3341af827f0bca 0x18c02e803a8017 0x3600081210fca)))) (q (q (w 0x3e261815f08f5 0x25d401b860116cd 0x29403680c71652 0x3c031800d030e) (w 0x1c0e6800b15be 0x1f7424a87c70fa2 0xc02a82dd0092 0x1f943dd800506f6)) (q (w 0x10400080090f5e 0xc08980068007 0xe02880090f5e 0x1d42000c0010fc9) (w 0x144000800300ee 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h12 h20 h27 h28 h44 h58 h59 h60 h64 h78 h79 h91 h100 h116 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u122 Z1334 122),(R Z2408 u15 15),Z3649⟩,⟨(R u79 Z335 79),(R (R Z1632 u28 28) u64 64),(R (R Z2646 u113 113) u123 123),Z3833⟩,⟨(R u79 Z753 79),(R u101 Z1896 101),Z3097,Z4016⟩,⟨(R u85 Z1065 85),(R (R Z2193 u44 44) u59 59),Z3403,Z4115⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1487 85),(R u79 Z2428 79),Z3713⟩,⟨(R u65 Z443 65),(R u37 (R u1 Z1678 1) 37),Z2771,Z3879⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1941 101),Z3211,Z4035⟩,⟨Z1129,(R u100 Z2260 100),Z3491,Z4131⟩⟩,⟨⟨(R u1 Z103 1),(R u78 Z1532 78),Z2485,Z3759⟩,⟨(R Z509 u76 76),Z1782,Z2849,Z3910⟩,⟨Z903,Z2009,Z3300,Z4068⟩,⟨Z1180,Z2332,Z3568,Z4148⟩⟩,⟨⟨(R u100 Z174 100),(R u79 Z1582 79),(R Z2567 u58 58),Z3787⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R (R u100 Z1865 100) u116 116),(R u57 Z2926 57),Z3996⟩,⟨Z972,(R u57 Z2070 57),Z3325,Z4086⟩,⟨(R Z1231 u120 120),Z2369,Z3610,(R Z4164 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2413,Z3665⟩,⟨Z372,Z1650,(R u37 (R u21 Z2716 21) 37),Z3840⟩,⟨(R u79 Z772 79),Z1905,(R u57 Z3112 57),(R Z4021 u20 20)⟩,⟨(R u21 Z1077 21),(R (R Z2217 u105 105) u123 123),Z3432,Z4119⟩⟩,⟨⟨(R u65 Z64 65),Z1504,Z2444,Z3719⟩,⟨(R u12 Z463 12),Z1729,(R Z2803 u120 120),Z3883⟩,⟨(R u78 Z817 78),(R u37 Z1960 37),(R (R Z3236 u59 59) u64 64),Z4040⟩,⟨(R u21 Z1140 21),Z2276,Z3505,Z4135⟩⟩,⟨⟨(R u65 Z118 65),(R u78 Z1542 78),Z2511,Z3763⟩,⟨(R u27 (R u12 Z520 12) 27),(R Z1788 u36 36),(R Z2856 u120 120),(R Z3914 u120 120)⟩,⟨Z921,Z2021,Z3309,Z4072⟩,⟨Z1196,Z2343,Z3574,Z4152⟩⟩,⟨⟨(R u100 Z183 100),(R u79 Z1589 79),Z2604,Z3816⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R u100 Z1869 100) u116 116),(R u122 (R u121 Z2973 121) 122),Z4000⟩,⟨Z1023,Z2117,Z3333,Z4090⟩,⟨(R u57 Z1245 57),(R u78 Z2375 78),Z3616,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u27 Z1367 27) u59 59),(R u79 Z2417 79),Z3689⟩,⟨Z400,Z1655,(R u101 (R u85 Z2742 85) 101),Z3866⟩,⟨Z777,(R u37 Z1911 37),Z3168,(R Z4026 u20 20)⟩,⟨(R u21 Z1082 21),(R Z2221 u123 123),Z3437,Z4123⟩⟩,⟨⟨(R u65 Z70 65),Z1515,(R (R Z2460 u44 44) u64 64),Z3742⟩,⟨(R u12 Z475 12),(R u100 Z1749 100),Z2813,Z3899⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1972 37),(R (R Z3260 u123 123) u125 125),Z4044⟩,⟨(R u85 Z1156 85),(R u37 Z2287 37),Z3522,Z4139⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1554 27),Z2553,Z3775⟩,⟨(R u27 Z532 27),(R u100 Z1800 100),(R Z2880 u64 64),(R Z3981 u20 20)⟩,⟨Z934,(R Z2033 u36 36),(R Z3315 u120 120),(R Z4076 u60 60)⟩,⟨(R Z1205 u20 20),(R Z2354 u14 14),Z3579,(R Z4156 u60 60)⟩⟩,⟨⟨(R u78 Z288 78),Z1606,(R Z2618 u59 59),Z3824⟩,⟨(R u79 Z656 79),(R u37 Z1879 37),(R u122 (R u121 Z2977 121) 122),Z4007⟩,⟨(R Z1039 u116 116),(R (R Z2140 u44 44) u58 58),Z3351,(R Z4096 u120 120)⟩,⟨Z1293,Z2385,Z3620,Z1293⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1438,(R u79 Z2424 79),Z3707⟩,⟨Z405,Z1659,Z2766,Z3875⟩,⟨Z797,(R u101 Z1933 101),(R (R Z3181 u58 58) u64 64),(R (R Z4030 u20 20) u120 120)⟩,⟨(R u85 Z1104 85),Z2252,Z3449,Z4127⟩⟩,⟨⟨(R u1 Z90 1),(R Z1525 u14 14),Z2478,Z3752⟩,⟨(R u78 Z492 78),(R u100 Z1753 100),Z2823,Z3905⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1996 101),Z3293,Z4048⟩,⟨(R u85 Z1168 85),(R u101 Z2317 101),Z3551,(R Z4144 u120 120)⟩⟩,⟨⟨(R u12 Z146 12),Z1562,(R Z2562 u58 58),Z3782⟩,⟨(R u12 Z566 12),Z1817,(R Z2885 u64 64),Z3987⟩,⟨(R u27 Z956 27),(R u100 Z2050 100),Z3319,Z4082⟩,⟨Z1219,(R u78 Z2362 78),Z3603,Z4160⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1620,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3829⟩,⟨(R u78 Z719 78),(R u101 Z1891 101),(R u122 (R u121 Z2981 121) 122),(R Z4012 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2165 u105 105),Z3388,Z4100⟩,⟨(R (R Z1311 u28 28) u58 58),Z2394,Z3639,(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1335 u89 89),Z2409,Z3651⟩,⟨(R u79 Z343 79),Z1637,Z2648,Z3835⟩,⟨(R u79 Z762 79),(R u101 Z1898 101),(R (R Z3103 u116 116) u123 123),(R Z4017 u20 20)⟩,⟨(R u85 Z1066 85),(R (R Z2194 u44 44) u59 59),Z3410,Z4116⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1496 u89 89) u125 125),Z2435,Z3715⟩,⟨(R (R Z455 u89 89) u105 105),(R u101 (R u65 Z1692 65) 101),Z2776,Z3880⟩,⟨(R u79 Z811 79),Z1957,(R (R Z3232 u59 59) u64 64),Z4036⟩,⟨(R u21 Z1130 21),Z2261,Z3496,Z4132⟩⟩,⟨⟨(R u1 Z104 1),Z1537,Z2486,Z3760⟩,⟨Z512,Z1783,Z2850,Z3911⟩,⟨(R Z904 u20 20),Z2011,Z3302,Z4069⟩,⟨Z1182,Z2335,Z3569,Z4149⟩⟩,⟨⟨(R u100 Z177 100),Z1583,(R (R Z2590 u113 113) u116 116),Z3789⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u100 Z1866 100),(R u57 Z2927 57),Z3997⟩,⟨(R Z983 u91 91),(R u57 Z2074 57),Z3327,Z4087⟩,⟨(R Z1232 u120 120),(R u78 Z2370 78),Z3613,(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R u27 Z1364 27) u28 28) u59 59),Z2414,Z3666⟩,⟨Z377,Z1651,(R u37 (R u21 Z2719 21) 37),Z3841⟩,⟨(R u79 Z773 79),(R u37 Z1906 37),(R u57 Z3117 57),(R Z4023 u20 20)⟩,⟨(R u21 Z1078 21),(R Z2218 u105 105),Z3433,(R Z4120 u120 120)⟩⟩,⟨⟨(R u65 Z65 65),Z1507,Z2450,Z3721⟩,⟨Z469,Z1732,Z2806,Z3884⟩,⟨(R u78 Z818 78),(R u37 Z1961 37),Z3245,Z4041⟩,⟨(R u21 Z1142 21),(R u37 Z2278 37),Z3517,Z4136⟩⟩,⟨⟨(R u65 Z125 65),(R u78 Z1543 78),Z2541,Z3764⟩,⟨(R u12 Z521 12),(R u100 Z1796 100),Z2862,(R Z3915 u60 60)⟩,⟨Z922,Z2025,(R Z3311 u120 120),Z4073⟩,⟨Z1197,Z2346,Z3575,Z4153⟩⟩,⟨⟨(R u100 Z186 100),(R u79 Z1595 79),Z2613,Z3817⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R u100 Z1870 100) u116 116),(R u122 (R u121 Z2974 121) 122),Z4001⟩,⟨Z1036,Z2122,Z3337,Z4092⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2376,Z3617,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1431,(R u79 Z2418 79),Z3690⟩,⟨Z401,Z1656,Z2753,Z3868⟩,⟨(R u12 Z794 12),(R u37 Z1912 37),Z3178,(R Z4027 u20 20)⟩,⟨(R u21 Z1083 21),(R (R Z2222 u105 105) u123 123),Z3439,Z4124⟩⟩,⟨⟨(R u65 Z71 65),Z1518,(R (R Z2461 u44 44) u64 64),Z3746⟩,⟨Z479,(R u100 Z1750 100),Z2814,(R Z3900 u20 20)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1985 101),(R Z3261 u125 125),Z4045⟩,⟨(R u85 Z1159 85),(R u37 Z2290 37),Z3524,Z4140⟩⟩,⟨⟨(R u65 Z130 65),Z1557,Z2554,Z3776⟩,⟨(R u79 Z551 79),(R u100 Z1801 100),(R Z2881 u64 64),(R Z3982 u20 20)⟩,⟨Z936,(R u100 Z2042 100),(R Z3316 u120 120),Z4077⟩,⟨Z1213,Z2356,Z3591,(R Z4157 u60 60)⟩⟩,⟨⟨(R u78 Z291 78),Z1608,(R Z2619 u59 59),Z3825⟩,⟨(R u78 Z705 78),(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2978 121) 122),(R Z4009 u120 120)⟩,⟨(R Z1040 u116 116),(R (R Z2141 u44 44) u58 58),Z3352,(R Z4097 u60 60)⟩,⟨Z1294,Z2387,Z3632,Z1294⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1449 21),Z2425,Z3708⟩,⟨(R u1 Z408 1),(R u37 (R u1 Z1666 1) 37),Z2767,Z3876⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1936 101),(R Z3183 u58 58),(R (R Z4031 u20 20) u60 60)⟩,⟨(R u85 Z1111 85),(R u100 Z2254 100),Z3473,Z4128⟩⟩,⟨⟨(R u1 Z91 1),Z1527,Z2482,Z3756⟩,⟨(R u78 Z502 78),(R u100 Z1754 100),Z2824,Z3907⟩,⟨Z883,(R u101 Z1998 101),Z3294,Z4049⟩,⟨(R u85 Z1169 85),(R (R Z2325 u105 105) u125 125),Z3563,(R Z4145 u60 60)⟩⟩,⟨⟨(R u12 Z152 12),(R u27 Z1566 27),(R Z2563 u58 58),Z3783⟩,⟨(R (R u12 Z586 12) u28 28),(R u100 Z1845 100),(R u57 Z2923 57),Z3988⟩,⟨(R Z959 u20 20),(R u100 Z2055 100),Z3321,Z4083⟩,⟨Z1220,(R u78 Z2365 78),Z3604,Z4161⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1628 u28 28) u64 64),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3830⟩,⟨(R u78 Z720 78),(R u101 Z1892 101),(R u122 (R u121 Z2982 121) 122),Z4013⟩,⟨(R u85 Z1060 85),Z2170,Z3390,Z4101⟩,⟨(R (R Z1312 u28 28) u58 58),Z2399,Z3641,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u27 Z1352 27),Z2411,Z3661⟩,⟨(R u79 Z344 79),Z1641,Z2700,Z3837⟩,⟨(R u79 Z763 79),(R u101 Z1901 101),(R u57 Z3106 57),(R Z4019 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2195 u44 44) u59 59),Z3415,Z4117⟩⟩,⟨⟨(R u1 Z44 1),Z1500,Z2437,Z3716⟩,⟨Z459,(R u101 (R u65 Z1698 65) 101),Z2778,Z3881⟩,⟨(R u79 Z812 79),Z1958,(R (R Z3233 u59 59) u64 64),Z4037⟩,⟨(R u21 Z1131 21),(R u100 Z2263 100),Z3500,Z4133⟩⟩,⟨⟨(R u65 Z116 65),(R u78 Z1538 78),Z2487,Z3761⟩,⟨(R u27 (R u12 Z515 12) 27),Z1785,Z2852,Z3912⟩,⟨(R Z906 u20 20),Z2019,Z3303,Z4070⟩,⟨Z1190,Z2340,Z3570,(R Z4150 u120 120)⟩⟩,⟨⟨Z179,(R u79 Z1587 79),Z2594,Z3791⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R u100 Z1867 100) u116 116),(R u57 Z2928 57),Z3998⟩,⟨(R Z988 u91 91),(R u57 Z2076 57),Z3328,Z4088⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u78 Z2371 78),Z3614,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u79 Z2415 79),Z3668⟩,⟨Z379,Z1653,(R u37 (R u21 Z2720 21) 37),Z3854⟩,⟨(R u79 Z774 79),(R u37 Z1907 37),(R u57 Z3118 57),(R Z4024 u20 20)⟩,⟨(R u21 Z1080 21),(R (R Z2219 u105 105) u123 123),Z3434,(R Z4121 u60 60)⟩⟩,⟨⟨(R u65 Z68 65),Z1511,(R (R Z2456 u44 44) u64 64),Z3722⟩,⟨(R u12 Z473 12),(R Z1734 u36 36),Z2811,Z3885⟩,⟨(R u78 Z819 78),(R u37 Z1969 37),(R (R Z3258 u123 123) u125 125),Z4042⟩,⟨(R u21 Z1143 21),(R u37 Z2281 37),Z3519,(R Z4137 u120 120)⟩⟩,⟨⟨(R u65 Z127 65),Z1548,Z2548,Z3769⟩,⟨(R u27 (R u12 Z522 12) 27),(R u100 Z1797 100),Z2863,Z3916⟩,⟨Z923,Z2026,(R Z3312 u120 120),Z4074⟩,⟨Z1202,(R Z2351 u14 14),Z3577,(R Z4154 u120 120)⟩⟩,⟨⟨(R u78 Z284 78),(R u79 Z1599 79),(R Z2615 u59 59),Z3820⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1873 37),(R u122 (R u121 Z2975 121) 122),Z4002⟩,⟨(R Z1037 u116 116),Z2135,Z3339,Z4093⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2382,Z3618,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1433,Z2420,Z3694⟩,⟨Z403,Z1657,Z2764,Z3873⟩,⟨(R u12 Z795 12),(R u37 Z1913 37),(R (R Z3179 u58 58) u64 64),(R Z4028 u20 20)⟩,⟨(R u21 Z1085 21),Z2250,Z3441,Z4125⟩⟩,⟨⟨Z87,(R Z1521 u14 14),Z2467,Z3747⟩,⟨(R Z484 u14 14),(R u100 Z1751 100),Z2815,Z3901⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1986 101),(R (R Z3263 u123 123) u125 125),(R Z4046 u120 120)⟩,⟨(R u85 Z1166 85),(R u101 Z2304 101),Z3525,Z4141⟩⟩,⟨⟨Z139,(R u27 Z1558 27),Z2557,Z3778⟩,⟨(R u79 Z556 79),Z1808,(R Z2883 u64 64),Z3983⟩,⟨(R u27 Z953 27),(R u100 Z2044 100),Z3317,Z4078⟩,⟨Z1214,Z2358,Z3598,Z4158⟩⟩,⟨⟨(R u78 Z293 78),Z1609,(R Z2620 u59 59),Z3826⟩,⟨(R u78 Z707 78),(R u101 Z1889 101),(R u122 (R u121 Z2979 121) 122),(R Z4010 u120 120)⟩,⟨(R Z1041 u116 116),(R Z2142 u58 58),Z3353,(R Z4098 u60 60)⟩,⟨Z1305,Z2388,Z3635,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1470,(R u79 Z2426 79),Z3710⟩,⟨Z429,(R u37 (R u1 Z1672 1) 37),Z2768,Z3877⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1938 101),(R (R Z3184 u58 58) u64 64),(R Z4032 u20 20)⟩,⟨(R u85 Z1112 85),Z2255,Z3488,(R Z4129 u120 120)⟩⟩,⟨⟨(R u1 Z92 1),(R u78 Z1529 78),Z2483,Z3757⟩,⟨(R u78 Z503 78),Z1763,Z2829,Z3908⟩,⟨Z900,(R u101 Z1999 101),Z3296,Z4065⟩,⟨(R u85 Z1170 85),Z2329,Z3564,Z4146⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u27 Z1571 27),(R Z2565 u58 58),Z3784⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R u100 Z1853 100),(R u57 Z2924 57),Z3991⟩,⟨Z968,(R Z2061 u120 120),Z3322,Z4084⟩,⟨Z1222,Z2366,Z3608,(R (R Z4162 u60 60) u120 120)⟩⟩,⟨⟨Z333,(R (R Z1629 u28 28) u64 64),(R (R Z2643 u113 113) u116 116),Z3831⟩,⟨(R u78 Z721 78),(R u101 Z1894 101),(R u122 Z2998 122),Z4014⟩,⟨(R u85 Z1061 85),Z2181,Z3395,Z4102⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2404 u15 15),Z3644,(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u27 Z1358 27),(R u79 Z2412 79),Z3663⟩,⟨(R Z349 u69 69),Z1645,(R u37 (R u21 Z2710 21) 37),Z3839⟩,⟨(R u79 Z771 79),(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57),(R Z4020 u20 20)⟩,⟨Z1076,(R Z2196 u59 59),Z3417,Z4118⟩⟩,⟨⟨(R u1 Z45 1),Z1501,Z2439,Z3718⟩,⟨(R u12 Z462 12),Z1712,Z2796,Z3882⟩,⟨(R u79 Z813 79),(R u37 Z1959 37),(R (R Z3234 u59 59) u64 64),Z4039⟩,⟨(R u21 Z1133 21),(R u100 Z2266 100),Z3501,Z4134⟩⟩,⟨⟨(R u65 Z117 65),(R u78 Z1540 78),(R u57 Z2490 57),Z3762⟩,⟨(R u12 Z516 12),(R Z1787 u36 36),(R Z2855 u120 120),Z3913⟩,⟨Z920,Z2020,Z3306,Z4071⟩,⟨Z1191,Z2341,Z3572,(R Z4151 u60 60)⟩⟩,⟨⟨(R u100 Z180 100),Z1588,Z2601,Z3792⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R u100 Z1868 100) u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3999⟩,⟨Z1020,(R u57 Z2080 57),Z3331,Z4089⟩,⟨(R u57 Z1242 57),(R u78 Z2373 78),Z3615,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2416,Z3670⟩,⟨Z383,Z1654,(R u101 (R u85 Z2736 85) 101),Z3861⟩,⟨(R u79 Z775 79),(R u37 Z1910 37),Z3158,(R Z4025 u20 20)⟩,⟨(R u21 Z1081 21),(R (R Z2220 u105 105) u123 123),Z3436,Z4122⟩⟩,⟨⟨(R u65 Z69 65),Z1513,(R (R Z2458 u44 44) u64 64),Z3724⟩,⟨(R u12 Z474 12),(R Z1735 u36 36),Z2812,Z3886⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1970 37),(R (R Z3259 u123 123) u125 125),Z4043⟩,⟨(R u21 Z1144 21),(R u37 Z2284 37),Z3521,(R Z4138 u60 60)⟩⟩,⟨⟨(R u65 Z128 65),Z1553,Z2551,Z3773⟩,⟨(R u27 Z528 27),(R u100 Z1799 100),Z2869,Z3917⟩,⟨Z925,Z2031,(R Z3314 u120 120),(R Z4075 u120 120)⟩,⟨(R Z1203 u20 20),(R Z2353 u14 14),Z3578,(R Z4155 u120 120)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1601 u91 91),(R Z2616 u59 59),Z3823⟩,⟨(R u78 Z651 78),(R u37 Z1875 37),(R u122 (R u121 Z2976 121) 122),Z4004⟩,⟨(R Z1038 u116 116),(R (R Z2138 u44 44) u58 58),Z3341,(R Z4095 u120 120)⟩,⟨Z1288,Z2383,Z3619,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1435,(R u79 Z2421 79),Z3696⟩,⟨Z404,Z1658,Z2765,Z3874⟩,⟨(R u12 Z796 12),(R u101 Z1932 101),(R (R Z3180 u58 58) u64 64),(R Z4029 u20 20)⟩,⟨(R u85 Z1103 85),(R u100 Z2251 100),Z3443,Z4126⟩⟩,⟨⟨Z88,(R Z1524 u14 14),Z2469,Z3749⟩,⟨(R u78 Z491 78),(R u100 Z1752 100),Z2816,Z3904⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1987 101),Z3291,(R Z4047 u60 60)⟩,⟨(R u85 Z1167 85),(R u101 Z2311 101),Z3546,Z4143⟩⟩,⟨⟨Z141,(R u27 Z1560 27),Z2560,Z3780⟩,⟨(R (R Z562 u76 76) u91 91),Z1811,(R Z2884 u64 64),Z3984⟩,⟨(R u27 Z954 27),(R u100 Z2048 100),Z3318,Z4081⟩,⟨Z1216,(R u78 Z2359 78),Z3602,Z4159⟩⟩,⟨⟨(R Z296 u69 69),Z1614,Z2639,Z3827⟩,⟨(R u78 Z718 78),(R u101 Z1890 101),(R u122 (R u121 Z2980 121) 122),(R Z4011 u60 60)⟩,⟨(R u21 Z1044 21),(R (R Z2143 u44 44) u58 58),Z3359,Z4099⟩,⟨(R (R Z1310 u28 28) u58 58),Z2390,Z3637,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1481 85),(R u79 Z2427 79),Z3712⟩,⟨(R u65 Z434 65),(R u37 (R u1 Z1677 1) 37),Z2770,Z3878⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1940 101),(R Z3208 u125 125),(R Z4033 u20 20)⟩,⟨Z1128,(R u100 Z2257 100),Z3489,(R Z4130 u60 60)⟩⟩,⟨⟨(R u1 Z102 1),Z1530,Z2484,Z3758⟩,⟨(R u78 Z504 78),Z1765,Z2832,Z3909⟩,⟨Z901,(R u101 Z2000 101),Z3297,Z4066⟩,⟨(R u85 Z1171 85),Z2330,Z3566,Z4147⟩⟩,⟨⟨Z173,(R Z1577 u15 15),(R Z2566 u58 58),Z3786⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u100 Z1857 100),(R u57 Z2925 57),Z3995⟩,⟨Z969,(R u57 Z2067 57),Z3323,Z4085⟩,⟨Z1225,(R u78 Z2368 78),Z3609,(R Z4163 u120 120)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1631 u28 28) u64 64),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3832⟩,⟨(R u78 Z723 78),(R u101 Z1895 101),(R u122 Z3091 122),Z4015⟩,⟨(R u85 Z1062 85),(R (R Z2191 u44 44) u59 59),Z3399,Z4114⟩,⟨(R u122 Z1332 122),(R Z2406 u15 15),Z3645,(R u122 Z1332 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
