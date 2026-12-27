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
private def s2719986 : Store4 := (node (node (node (node (node (lf 57349) (lf 1450033) (lf 15101272277) (lf 3326245)) (node (lf 11611021453) (lf 139101174472891) (lf 14967038159) (lf 3162467)) (node (lf 5838659591) (lf 13758931077) (lf 1941613) (lf 15436415078)) (node (lf 8412490009117514285188) (lf 6375989319) (lf 8523833435) (lf 14362214486))) (node (node (lf 4630585349) (lf 106114751766673) (lf 53332555767885) (lf 3309873)) (node (lf 44533509529617) (lf 4362592303) (lf 8302034753247350751392) (lf 3252619)) (node (lf 1794203) (lf 15503777927) (lf 1067481769849749676) (lf 12080513076)) (node (lf 792726454291169416) (lf 53331750412305) (lf 69827243663423) (lf 15435915366))) (node (node (lf 2617319431) (lf 4228276263) (lf 15101305045) (lf 3293509)) (node (lf 1543675923) (lf 35738356162593) (lf 468429893160960036) (lf 15771762704)) (node (lf 999903581619536014) (lf 12175328519692063703106) (lf 131407143362735) (lf 14228676692)) (node (lf 1925307) (lf 1008921229322190992) (lf 141304291885280) (lf 1925307))) (node (node (lf 7305658333200028598407) (lf 8254906427) (lf 12913288357932669026390) (lf 3162451)) (node (lf 5704687637) (lf 9445602263833815416992) (lf 15973802150) (lf 15436374118)) (node (lf 303139) (lf 7315497029) (lf 1007715) (lf 17046683715)) (node (lf 4228259887) (lf 52232641470535) (lf 3326217) (lf 4228259887)))) (node (node (node (lf 9518817198302440767492) (lf 35737416605713) (lf 6241869907) (lf 3260711)) (node (lf 1216014783430647814) (lf 12953559221) (lf 53332690051153) (lf 3228009)) (node (lf 2214780949) (lf 117111747289221) (lf 68727060930637) (lf 16912810108)) (node (lf 6912532487) (lf 7449731087) (lf 68727732019261) (lf 126458870415456))) (node (node (lf 4630683653) (lf 3959857203) (lf 12839366271999406669900) (lf 3244349)) (node (lf 97316511015053) (lf 8523341871) (lf 9445746396616225063072) (lf 3342715)) (node (lf 990879889287708812) (lf 14564335753) (lf 62129856897103) (lf 13087801408)) (node (lf 385069) (lf 62127843418129) (lf 69827176546366) (lf 139653412798566))) (node (node (lf 2617434119) (lf 4161159190) (lf 14832804045) (lf 3293511)) (node (lf 5570224147) (lf 292768064666468384) (lf 1892455) (lf 1376419)) (node (lf 6510092321) (lf 1925325) (lf 62129856946281) (lf 15033983072)) (node (lf 4094042157) (lf 6107619411) (lf 3187075) (lf 4094042157))) (node (node (lf 1188959098322862084) (lf 35738222026805) (lf 140202833862875) (lf 3342675)) (node (lf 14295408787) (lf 680003) (lf 62129454243941) (lf 1335408)) (node (lf 1351843) (lf 14832771277) (lf 811059) (lf 125358553464916)) (node (lf 3154436111) (lf 47834259308566) (lf 3326223) (lf 3154436111)))) (node (node (node (lf 1335431) (lf 11215908654132681342992) (lf 4501428942933745877018) (lf 3195179)) (node (lf 13892722831) (lf 16980123837) (lf 53332622934096) (lf 3309933)) (node (lf 1476558856) (lf 56630687883271) (lf 68726792233005) (lf 13087703092)) (node (lf 127004935774343) (lf 16040730831) (lf 68727664902204) (lf 138553498501216))) (node (node (lf 11074117765) (lf 1482805) (lf 12839492374438441812044) (lf 3211583)) (node (lf 114910844559501) (lf 12953575599) (lf 59930162520133) (lf 105562780467216)) (node (lf 12819112087) (lf 118760544960648) (lf 69826438291535) (lf 125357211287616)) (node (lf 876591) (lf 12396716473473078771728) (lf 140754603065534) (lf 16913358972))) (node (node (lf 10134560903) (lf 12886417588) (lf 53332690034775) (lf 3244363)) (node (lf 10403111059) (lf 141300197744817) (lf 56631493189671) (lf 1335363)) (node (lf 1581217) (lf 1794243) (lf 62129722695761) (lf 876611)) (node (lf 7315365933) (lf 51132995625029) (lf 3260675) (lf 7315365933))) (node (node (lf 92918464454789) (lf 68723839311925) (lf 15101321431) (lf 3293533)) (node (lf 954862087049461892) (lf 1613893) (lf 1621357445551800420) (lf 12080971828)) (node (lf 55528357404677) (lf 13758931085) (lf 2072789) (lf 14227996756)) (node (lf 4058562945784431820814) (lf 999917878962077846) (lf 3293467) (lf 4058562945784431820814)))) (node (node (node (lf 873787397950718084) (lf 97318524493969) (lf 1810525) (lf 3326251)) (node (lf 26940249612301) (lf 9298023808194401697964) (lf 141302345490649) (lf 3244399)) (node (lf 155037179535378) (lf 14430101703) (lf 110016824868412175078228012) (lf 125356405981236)) (node (lf 101716705222823) (lf 16040714383) (lf 17249050845) (lf 15772450916))) (node (node (lf 7231862348606289805445) (lf 32988906012692) (lf 14832853205) (lf 3326271)) (node (lf 7674638256168252850316) (lf 17114325167) (lf 57731139018789) (lf 123154966773776)) (node (lf 855771900466610318) (lf 745549) (lf 110621361578709332567638062) (lf 12885819456)) (node (lf 1925293) (lf 15101206733) (lf 141304359002337) (lf 17046683760))) (node (node (lf 11208351879) (lf 4228358203) (lf 69825498701903) (lf 3178833)) (node (lf 5704425491) (lf 9445602264933595545776) (lf 468430992672604198) (lf 14362632278)) (node (lf 15101075617) (lf 5436448837) (lf 508967238281003056) (lf 917571)) (node (lf 15906218125) (lf 46734747664404) (lf 3178761) (lf 15906218125))) (node (node (lf 1155085) (lf 11658900736126696767532) (lf 140202699612375) (lf 3277151)) (node (lf 188423) (lf 11953868503918561476612) (lf 876643) (lf 14228455508)) (node (lf 99517413531813) (lf 1695823) (lf 1745077) (lf 125358687682646)) (node (lf 16040452263) (lf 122060220711062) (lf 3178789) (lf 16040452263))))) (node (node (node (node (lf 155653) (lf 35737416622097) (lf 123159866687700) (lf 3162407)) (node (lf 13758505101) (lf 12685107381) (lf 17114587351) (lf 3195235)) (node (lf 14429642899) (lf 15369674949) (lf 68727060930661) (lf 1376363)) (node (lf 1368103) (lf 7449731143) (lf 8523833403) (lf 138552827412566))) (node (node (lf 1409392645) (lf 106114751733905) (lf 68725987057749) (lf 3326257)) (node (lf 2951623176328392572936) (lf 8523358271) (lf 9445746397716005191840) (lf 3187075)) (node (lf 14698111123) (lf 118211393151111) (lf 1135037413930401964) (lf 138550545711156)) (node (lf 828755251310133384) (lf 62127843434513) (lf 69827243532351) (lf 15772467302))) (node (node (lf 4764803079) (lf 3422871575) (lf 139103322218701) (lf 3342661)) (node (lf 3422724115) (lf 35738221944865) (lf 486444291670442020) (lf 9664593936)) (node (lf 1318945) (lf 1695949) (lf 1144045712696983758) (lf 14362001475)) (node (lf 1053944579064430754) (lf 5839167571) (lf 141304291885248) (lf 1053944579064430754))) (node (node (lf 1122313) (lf 4501284810151336230938) (lf 12913288357932669026382) (lf 3227987)) (node (lf 46732801122309) (lf 1597507) (lf 130857387475110) (lf 1335403)) (node (lf 319523) (lf 7315628109) (lf 1007699) (lf 17047249022)) (node (lf 3288719375) (lf 52232641372183) (lf 3178765) (lf 3288719375)))) (node (node (node (lf 1106053) (lf 62126769446957) (lf 8255152219) (lf 3309863)) (node (lf 9731956871) (lf 139101174472885) (lf 53332690051105) (lf 3178861)) (node (lf 2214780937) (lf 8412670172895966150788) (lf 68727060930605) (lf 17047027838)) (node (lf 10847144907794593103878) (lf 4058707078566841466894) (lf 68727731888189) (lf 15033262176))) (node (node (lf 4630814725) (lf 3557187603) (lf 12839492374438441861204) (lf 3277117)) (node (lf 114908697059469) (lf 11732696719620923932718) (lf 6913040483) (lf 10939924496)) (node (lf 990895282853200020) (lf 118761216065732) (lf 62129856897071) (lf 116561118134336)) (node (lf 483373) (lf 62128917192721) (lf 69827176415294) (lf 917611))) (node (node (lf 4764917767) (lf 3355754518) (lf 16980353229) (lf 3342663)) (node (lf 3025491222364862709779) (lf 35738289045536) (lf 61029942616103) (lf 12080021539)) (node (lf 53330676293649) (lf 1695939) (lf 62129856946257) (lf 15301640259)) (node (lf 7315267629) (lf 5839151123) (lf 3195139) (lf 7315267629))) (node (node (lf 92918464454791) (lf 68723839311931) (lf 15101321435) (lf 3178845)) (node (lf 12147925125) (lf 811075) (lf 7047274597) (lf 16912449571)) (node (lf 1368227) (lf 15906513101) (lf 679987) (lf 126458065109076)) (node (lf 7449468967) (lf 51682885550102) (lf 3277077) (lf 7449468967)))) (node (node (node (lf 1597575) (lf 11216124835161333678124) (lf 14967087323) (lf 3244331)) (node (lf 11745222791) (lf 12685058221) (lf 53332622934048) (lf 3342701)) (node (lf 2147663880) (lf 12027736550504854511682) (lf 110016824881924623630630956) (lf 116560312827956)) (node (lf 783718705347707014) (lf 14027448463) (lf 68727664771132) (lf 139653010145376))) (node (node (lf 13221601413) (lf 29140480991253) (lf 123709890978005) (lf 3244351)) (node (lf 114910844690577) (lf 140200686117039) (lf 59930162520101) (lf 13087408144)) (node (lf 10403111055) (lf 118761216065672) (lf 69826438291503) (lf 126456722931776)) (node (lf 876603) (lf 15101206735) (lf 140754602934462) (lf 17046683755))) (node (node (lf 11208302727) (lf 12416614568) (lf 69825498701915) (lf 3260747)) (node (lf 84672462880915) (lf 141300197695665) (lf 61029808136231) (lf 1597603)) (node (lf 1843361) (lf 1925339) (lf 62129722499121) (lf 1925187)) (node (lf 15906250925) (lf 51132995510293) (lf 3293443) (lf 15906250925))) (node (node (lf 9731907717) (lf 68723839311917) (lf 140202833862863) (lf 3342685)) (node (lf 1237015) (lf 55531042086981) (lf 1925227) (lf 12886278208)) (node (lf 55528894275589) (lf 14832738445) (lf 2072757) (lf 138552693194836)) (node (lf 11879702695) (lf 122060287959190) (lf 3326235) (lf 11879702695)))) (node (node (node (lf 1089541) (lf 106114751783057) (lf 53332555817045) (lf 3178801)) (node (lf 26940249612297) (lf 1564735) (lf 141302345490641) (lf 3260783)) (node (lf 155037179789339) (lf 15503843527) (lf 139104127590605) (lf 126455917625396)) (node (lf 101716705222821) (lf 8781650092566125265038) (lf 1153060608667254972) (lf 15301738596))) (node (node (lf 1105927) (lf 29140413874196) (lf 16980353243) (lf 3350935)) (node (lf 7674638256168252850312) (lf 1581121) (lf 59930162274341) (lf 125353990062096)) (node (lf 999887088542466190) (lf 745551) (lf 110621361574202983892762670) (lf 138551351017536)) (node (lf 1433763) (lf 14027432081) (lf 141304359002305) (lf 139654889193596))) (node (node (lf 13355835527) (lf 4094124083) (lf 69825364451415) (lf 3211601)) (node (lf 46732801122323) (lf 9445602264933595545760) (lf 495453140528185382) (lf 15033720928)) (node (lf 12953329809) (lf 6241787981) (lf 508967238280806448) (lf 1597552)) (node (lf 8707709976289488437388) (lf 50583239688212) (lf 3211529) (lf 8707709976289488437388))) (node (node (lf 1207006484530044932) (lf 11658900734477227950124) (lf 14967070935) (lf 3293535)) (node (lf 5838659591) (lf 11953940561512599404548) (lf 1007723) (lf 14362673238)) (node (lf 99517145063557) (lf 5436465223) (lf 8523849851) (lf 126458199326806)) (node (lf 16040583343) (lf 123709622509781) (lf 3195173) (lf 16040583343))))) (node (node (node (node (lf 155655) (lf 62126769446959) (lf 1794139) (lf 3211559)) (node (lf 13758472325) (lf 16980091067) (lf 17114587343) (lf 3228003)) (node (lf 14429642887) (lf 14295801989) (lf 62129722662989) (lf 1925288)) (node (lf 6912598055) (lf 7449862223) (lf 114248139091603012690067514) (lf 139652339056726))) (node (node (lf 2483134469) (lf 864788446912544912) (lf 68725987057741) (lf 3178813)) (node (lf 2951695233922430500872) (lf 69823350956079) (lf 9445746397716005126304) (lf 3219847)) (node (lf 14832328845) (lf 127008023044231) (lf 1957999) (lf 139650057355316)) (node (lf 828759099802173576) (lf 62128917192781) (lf 69826438225983) (lf 15435956326))) (node (node (lf 1543626759) (lf 4228177943) (lf 15101305037) (lf 3211591)) (node (lf 5570207763) (lf 35738289143856) (lf 486445941139210276) (lf 138548129792016)) (node (lf 4362346513) (lf 1679555) (lf 1076488969238724782) (lf 14362894422)) (node (lf 1417261) (lf 6107603027) (lf 141304157438144) (lf 1417261))) (node (node (lf 1140924423) (lf 104466222637210) (lf 12913288357382577635406) (lf 3277139)) (node (lf 10182981059645083369476) (lf 565315) (lf 15503769766) (lf 1925283)) (node (lf 417827) (lf 3984911095072614285324) (lf 1007667) (lf 117661971955796)) (node (lf 7449485359) (lf 51682885648454) (lf 3293453) (lf 7449485359)))) (node (node (node (lf 1335429) (lf 62125695672337) (lf 6376087635) (lf 3326247)) (node (lf 113809185431687) (lf 12953559213) (lf 53332689952801) (lf 3195245)) (node (lf 2214764553) (lf 1630279) (lf 68726792429645) (lf 105565196386356)) (node (lf 96218610196615) (lf 14027448519) (lf 68726792364093) (lf 15772418144))) (node (node (lf 9463472261) (lf 483379) (lf 12839492374438441861196) (lf 3309885)) (node (lf 114908697059465) (lf 12953575611) (lf 106993846205060452603936802) (lf 11275468816)) (node (lf 990895282853200012) (lf 972891882010476680) (lf 69826572574799) (lf 117660629778496)) (node (lf 876589) (lf 12396644407632502292496) (lf 69826371108926) (lf 1925232))) (node (node (lf 4765048839) (lf 4161060886) (lf 9298167940976811344076) (lf 3162443)) (node (lf 10134659219) (lf 35738154827808) (lf 57731273252903) (lf 12080930868)) (node (lf 1297089473536073744) (lf 1794255) (lf 62129856946225) (lf 15302418532)) (node (lf 4094009381) (lf 102157552558725185994768402) (lf 3227907) (lf 4094009381))) (node (node (lf 9731907719) (lf 68723570860085) (lf 123710025162959) (lf 3244381)) (node (lf 14295408773) (lf 1614019) (lf 7584161895) (lf 16912769148)) (node (lf 1351717) (lf 14027432077) (lf 67076786634802) (lf 14227955796)) (node (lf 4228243471) (lf 119311441649815) (lf 3293461) (lf 4228243471)))) (node (node (node (lf 1335443) (lf 11216124826914795126800) (lf 14832853147) (lf 3260715)) (node (lf 927837190414786694) (lf 16980091061) (lf 53332622835744) (lf 3162479)) (node (lf 2147647496) (lf 12027664488512300269574) (lf 110016382146554406048989228) (lf 117659824472116)) (node (lf 1035923583015338118) (lf 16040714439) (lf 563017030879117372) (lf 126459138850916))) (node (node (lf 11074183301) (lf 33538661720085) (lf 139103322218715) (lf 3277119)) (node (lf 6493974569610265067656) (lf 17114341567) (lf 55531981545509) (lf 116557896908816)) (node (lf 12819062927) (lf 118761216049288) (lf 69826438094895) (lf 12885778496)) (node (lf 10994736881380318609442) (lf 14027448465) (lf 1153061708313116862) (lf 17047576702))) (node (node (lf 13355786375) (lf 12886417576) (lf 53332690001999) (lf 3293515)) (node (lf 1220629) (lf 141300197630113) (lf 495453140528414790) (lf 14227767331)) (node (lf 12953329809) (lf 1053962173398220994) (lf 62129454063665) (lf 1597547)) (node (lf 11611185293) (lf 50583239802948) (lf 3326211) (lf 11611185293))) (node (node (lf 11342520453) (lf 68723570810925) (lf 15101321423) (lf 3211615)) (node (lf 188435) (lf 46734412128261) (lf 893035) (lf 1376323)) (node (lf 10773132750418740527108) (lf 15906480269) (lf 1876181) (lf 139652204838996)) (node (lf 16040468655) (lf 118761685827734) (lf 3178785) (lf 16040468655)))) (node (node (node (lf 1409359877) (lf 106114751766697) (lf 68725987057755) (lf 3211569)) (node (lf 44532435656713) (lf 4362592315) (lf 141302345474265) (lf 3285391)) (node (lf 1269907) (lf 15503909063) (lf 139104127393965) (lf 12080472116)) (node (lf 101716705222793) (lf 1712209) (lf 2089087) (lf 138553766936676))) (node (node (lf 1006706695) (lf 32988905898004) (lf 123709890928845) (lf 3178821)) (node (lf 7674638256168252833928) (lf 35738356260913) (lf 486445941139456068) (lf 126453501706256)) (node (lf 999903581619568790) (lf 876623) (lf 140203773452495) (lf 139650862661696)) (node (lf 1925295) (lf 123709085556881) (lf 141304358772929) (lf 1925295))) (node (node (lf 11208417415) (lf 8254890043) (lf 69825364418639) (lf 3244369)) (node (lf 3556941829) (lf 9445602264933595480224) (lf 131407143297191) (lf 15301640227)) (node (lf 15100813457) (lf 7315529805) (lf 508967238012370992) (lf 16912449603)) (node (lf 1433647) (lf 990910679573102740) (lf 3227913) (lf 1433647))) (node (node (lf 9731940485) (lf 106115557187765) (lf 17114587355) (lf 3318163)) (node (lf 712727) (lf 14295867589) (lf 1941739) (lf 15033761888)) (node (lf 125906229469349) (lf 6376005711) (lf 8389615707) (lf 14362173526)) (node (lf 16040452239) (lf 14564384981) (lf 3227941) (lf 16040452239))))) (node (node (node (node (lf 548883) (lf 62125695688721) (lf 6376104027) (lf 3227943)) (node (lf 918828891648401540) (lf 106115557138605) (lf 1843297) (lf 3342691)) (node (lf 117657878806662) (lf 15369543813) (lf 62129722662957) (lf 1376368)) (node (lf 56628003266567) (lf 6375989263) (lf 2072701) (lf 125359358771296))) (node (node (lf 2483200005) (lf 434227) (lf 68725718556749) (lf 3195197)) (node (lf 2951695242168969052172) (lf 8523341883) (lf 9445746397715736690848) (lf 3277179)) (node (lf 846764701211852940) (lf 14027366537) (lf 69826572574823) (lf 12885450816)) (node (lf 828759099802157192) (lf 53331750395921) (lf 69827176546398) (lf 138553901154406))) (node (node (lf 2617368583) (lf 4161159206) (lf 16980386013) (lf 3227975)) (node (lf 1812127763) (lf 35738289143840) (lf 129757741613220) (lf 139647641436176)) (node (lf 6509830161) (lf 1794253) (lf 1144045712696787118) (lf 15033172035)) (node (lf 3288703013) (lf 5704933395) (lf 3162371) (lf 3288703013))) (node (node (lf 1140924421) (lf 1548349) (lf 123710025195735) (lf 3293523)) (node (lf 12147925139) (lf 581699) (lf 130857387475110) (lf 917539)) (node (lf 811043) (lf 14027432133) (lf 811091) (lf 123159530176596)) (node (lf 4228243495) (lf 51682885648406) (lf 3293455) (lf 4228243495)))) (node (node (node (lf 1597573) (lf 62126769446929) (lf 8255168603) (lf 3162411)) (node (lf 11745239183) (lf 139101174472877) (lf 53332555735073) (lf 3260781)) (node (lf 2147663892) (lf 56630687948871) (lf 68726792429613) (lf 12080144436)) (node (lf 127005338443943) (lf 14966989007) (lf 68727664902236) (lf 15033303136))) (node (node (lf 13221568645) (lf 417811) (lf 12839492372788973043788) (lf 3326269)) (node (lf 114910844559503) (lf 140200686117051) (lf 1876069) (lf 98965710602256)) (node (lf 990895282853150860) (lf 114362498449544) (lf 69826572574767) (lf 123158187999296)) (node (lf 483375) (lf 12396716465226540220432) (lf 140754603065566) (lf 16912449643))) (node (node (lf 2582715319200744800263) (lf 106115288703145) (lf 1826911) (lf 3195211)) (node (lf 10403094675) (lf 106115691421873) (lf 61029808365607) (lf 12886237248)) (node (lf 1319057) (lf 1925327) (lf 62129856716849) (lf 15436636262)) (node (lf 7315234853) (lf 1744981) (lf 3252619) (lf 7315234853))) (node (node (lf 11342520455) (lf 35738221977645) (lf 140202833862871) (lf 3277149)) (node (lf 14295670933) (lf 1630403) (lf 7584161893) (lf 17046986878)) (node (lf 55528894341157) (lf 14832738501) (lf 2072805) (lf 15772319828)) (node (lf 7449600047) (lf 122060287959238) (lf 3244315) (lf 7449600047)))) (node (node (node (lf 1597587) (lf 106114751783081) (lf 122060556427418) (lf 3309867)) (node (lf 1187857) (lf 16980091053) (lf 53332488618016) (lf 3211631)) (node (lf 155035032051730) (lf 12027736546106338197510) (lf 110016824881924623630434348) (lf 123157382692916)) (node (lf 97318121824421) (lf 16040845519) (lf 68726725247036) (lf 15301697636))) (node (node (lf 13221798021) (lf 32988906012708) (lf 15101305051) (lf 3309887)) (node (lf 7674566190327676371080) (lf 17114325179) (lf 59930430971973) (lf 117657408552976)) (node (lf 14966546575) (lf 647245) (lf 110620845065368920025317422) (lf 15772155968)) (node (lf 1417379) (lf 123709085573265) (lf 140203706269886) (lf 16912449648))) (node (node (lf 10134610055) (lf 1531963) (lf 69825498701911) (lf 3342667)) (node (lf 3556941843) (lf 7121298999747529801888) (lf 495453140528414758) (lf 14228414548)) (node (lf 15100813457) (lf 1679437) (lf 508967238281003088) (lf 1925315)) (node (lf 15906349229) (lf 50583239802900) (lf 3350935) (lf 15906349229))) (node (node (lf 11342585993) (lf 11658630518499585720364) (lf 17114603743) (lf 3244383)) (node (lf 5838659603) (lf 55531042021381) (lf 909419) (lf 1597608)) (node (lf 10773348923200854310916) (lf 8707854109071898083468) (lf 1876149) (lf 123159664394326)) (node (lf 11745419407) (lf 999917878962077846) (lf 3293473) (lf 11745419407)))) (node (node (node (lf 2483101701) (lf 97318390276241) (lf 68725718605909) (lf 3244337)) (node (lf 44533509398537) (lf 69823350956091) (lf 141302345441441) (lf 3342703)) (node (lf 1532059) (lf 14430036103) (lf 1135037413930598572) (lf 15772057652)) (node (lf 6789194545579406164104) (lf 62128917192783) (lf 69827243663455) (lf 139653278580836))) (node (node (lf 1543577607) (lf 846777897163456660) (lf 139103322218709) (lf 3227973)) (node (lf 1204243) (lf 35738356260897) (lf 486445941139456036) (lf 9664552976)) (node (lf 999903581619568782) (lf 876635) (lf 140203773452463) (lf 14227767363)) (node (lf 1532067) (lf 15101206673) (lf 141304224555201) (lf 1532067))) (node (node (lf 13356032135) (lf 4228341787) (lf 12913153249393756520526) (lf 3293521)) (node (lf 5704425477) (lf 9445602264933327044768) (lf 15973802182) (lf 15302156388)) (node (lf 15101075617) (lf 6241755205) (lf 508966138500743216) (lf 16913031292)) (node (lf 3288719399) (lf 1761367) (lf 3293449) (lf 3288719399))) (node (node (lf 95117487743109) (lf 12953559227) (lf 140202699579599) (lf 3342687)) (node (lf 5838659603) (lf 15369609413) (lf 1958123) (lf 15302197348)) (node (lf 125905424130181) (lf 7449747535) (lf 8389615675) (lf 15772336214)) (node (lf 8781505959783715618958) (lf 15101272279) (lf 3309861) (lf 8781505959783715618958))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8fa2c2c4fb0b09 0x16aa3dec0eb02f6 0xf0c1f347bf8af6 0x163c2b183d48f83) (w 0xabc15981c28f87 0xace2b185aa855f 0x8e21b8c371010d 0x1f1e11387c581c2)) (q (w 0x43a3e4c47f07dd 0x17e40bb47cb81c2 0x1f3600485c70b92 0x43a3e7c1fd0129) (w 0x149c2d447d181fa 0x1f562b282488fa7 0x1f5e23a846b06a9 0x9223ecc56b07cd))) (q (q (w 0xf0c1eb47db844e 0x11b418c83f08fbb 0x182634e86088fbf 0x1f863c881590e75) (w 0xac615682b10385 0x193a3f1c4ab09a9 0x1a7434747e58d4a 0x11dc2de84a28d1f)) (q (w 0x13b42ae47e782b2 0x1fae15a85b28fd3 0xfd23f6c31d09c9 0x15ec2d347ef863a) (w 0x1fce23883f28fe3 0xf623fac5630b4d 0xc7c1fb47f78786 0x70a3fcc48307ef)))) (q (q (q (w 0x5a40bc817d0f32 0x1ff615185aa8ff7 0x8740e147ff8af6 0x200e113823a9003) (w 0x7a60f681e9048d 0x91a402c2fd07b9 0x15c438948078306 0x149c3f448098ae6)) (q (w 0x185c33e86549017 0x62406c1b50682 0x5e411f480f863e 0x6d42eb86189023) (w 0x204e29385ac8c33 0xf7240ac31f07e9 0x205e17e844901d2 0x16aa407c2ef101d))) (q (q (w 0x15ac1ec48198b02 0x185e30b81b49037 0x16b2091c123082d 0xacc1f3481d8a4a) (w 0x20862248804903f 0x91a411c5030f01 0x15ac11c48258546 0xd043f28696904f)) (q (w 0x1732415c5371053 0x24309882d8d42 0x244168650905f 0x89c11b482d8682) (w 0x20ce35086509063 0xf9241ac561097d 0x10ec20b483788ae 0xa8c16548398242))))) (q (q (q (q (w 0x20f62b482469077 0x70a41fc227048d 0x1752142c285052e 0x159c25e42978bae) (w 0x34408345d587aa 0x21062bd858e8baf 0x164a421c2a3107d 0x52424948458af6)) (q (w 0x7cc0cc8192908f 0x7ce28585908333 0xac2424c54d0b21 0x54417082df051a) (w 0x21361d584949097 0x213e2c785030e41 0x22428c2710f8d 0x1ee22e6c5cf0b9a))) (q (q (w 0x15ac1eb45cf8a06 0x9c42c948538476 0x215e079810e90ab 0x70a42cc3610b1d) (w 0xa6c2d4485b831e 0x2176100854d05ae 0x200a42fc11f0259 0x20bc0da486181c2)) (q (w 0x218e2b28238905f 0x215642a827101c2 0x6d2432c6f30de2 0x158c2c746138c26) (w 0x158425e486787ae 0x1946328834090d3 0x70a435c27d0385 0x164a141c2930506)))) (q (q (q (w 0x105a149c3d50ac6 0x21be23e886d8242 0x2f2438c81b0475 0x38411d4873829e) (w 0xf642b185a890eb 0x21e604081da90ef 0x70c132c11f04c9 0x21f62b285aa90f7)) (q (w 0x171e2e485c70011 0xb5a43fc11d0279 0x59443a488184ce 0x55416b416582c2) (w 0x17242ec80689107 0x6622e4c3410c9a 0x89c125419982d6 0x153e2a78494910b))) (q (q (w 0x221e1f4856b0495 0x452444c5030b1d 0x474095488b81ba 0x1bec22b870a911b) (w 0x4fc2eb8140911f 0x224615b85b68baf 0x1642449c1210255 0x19d244ac50b04ea)) (q (w 0x11943f2c3410fca 0x7de0fb809488cb 0x1282435c28710d5 0x15a425f489788e2) (w 0x226e2b384d49133 0x149c2d3489d87d2 0x228629f81c2913f 0x70a451c46707dd)))))) (q (q (q (q (q (w 0x16ca13fc27f051a 0x5b411f48a588ee 0x22a61ca8546914f 0x22ae29885331019) (w 0x1352456c56709b1 0xee425448af8ac2 0x1f5a459c4431163 0x129a3ebc7110e3e)) (q (w 0x10dc25148b588e2 0x140c2c848b788ce 0x60c18684e49173 0x22b645683e89177) (w 0x1daa45ec3fb07e5 0x139245fc7710a4e 0xa5c004405580aa 0x230623783f0852f))) (q (q (w 0x135a461c08b0175 0xc8419948c58956 0x232623783f2918f 0x229a465c5270ab1) (w 0x14942db48a784ce 0x233e25584d8919b 0x70a1cdc0910735 0x139a140c28f0502)) (q (w 0x20cc31f48d18a4a 0x1424419c2fb0682 0xadc2d948d38a06 0x7540c048d58386) (w 0xe643e740318062 0xce01983708303 0xc20eac05903ed 0x13fc2a1403182d2)))) (q (q (q (w 0xdc627f854483ef 0x1f7a185c2ed0615 0x5ac0c9454387fe 0x6560b581948327) (w 0x14822a2c4ff0a8d 0x13f4291452189fa 0x147e27e851e8a47 0x14622a3c4ff1151)) (q (w 0x13d428b451989ea 0x145627a85148a2f 0x62a289c4f50a25 0xba41e6416382c6) (w 0xbee17282fa8317 0xc4a18ac2e70629 0xb9c18b431385ce 0x5d60b08174862f))) (q (q (w 0xbe21e6c4f70a71 0x13dc29d42f985ca 0x14de27b85368a73 0x5da256c4f90959) (w 0x4143fc417782c2 0x1f3e27a88d28a77 0x1f323efc4f71155 0x174c00447cd82c2)) (q (w 0x172e2e580088ba7 0x6d2004c5d10011 0x18440da45d18c1e 0x6d630a81b48c1f) (w 0xd02308c64d0681 0x194c1a046158c9e 0x193e32a83408c9b 0x62a1a0c6570681))))) (q (q (q (q (w 0x198c0c546538cce 0x195e332818a8cab 0x62a331c6690315 0x1a14256418b8cc2) (w 0x199634384ac8cc3 0x12b2333c6830959 0x1a9c2c244ad8d02 0x161635485848cd3)) (q (w 0x1a52301c6a30c05 0x1a8c2e846818d46 0x184635186108ba3 0x12b20c5c6a30315) (w 0x1a942fd44ad8d46 0x189e35286268bf7 0x172a341c6a50d19 0x1a9430745cb8d4a))) (q (q (w 0x185635286148c1f 0x1772333c6a50ccd 0x1a842fe45dd8d42 0x181e35086068bfb) (w 0x191a31fc6a10c7d 0x1a8434446478d42 0x195635086548d0b 0x1a6a330c6a10cc1)) (q (w 0x1a7400446878d3a 0x6d634e81b48013 0x177a326c69d0c99 0x19f42f245df8cfa) (w 0x179e33e85e68bcb 0x17c22f6c67d0bd9 0x19f42fb45f18cfa 0x190633e86408bef)))) (q (q (q (w 0x197a324c67d0c91 0x19f4338465f8cfa 0x19ee33e867a8ce3 0x193a2e9c67d0ba5) (w 0x19f4329464f8cfa 0x18e631d86388ca7 0x18022f4c63b0bd1 0x18ec2f946018c76)) (q (w 0x183631d860c8be7 0x18ba2f0c63b0bc1 0x18ec311462f8c76 0x18ee3ab80188c47) (w 0x621a5c34b0031 0x1d5400c42ed85da 0xb8e17180188cfb 0x62177c2ef0031))) (q (q (w 0xd4400c4345868a 0x1a2637b801886a3 0x62346c74d0031 0x1ca400c46958e82) (w 0x1a763af80188d37 0x62350c7630031 0x1d1400c46a38eb6 0x1a9e3a780188d4b)) (q (w 0x62354c7490031 0x1acc00c46f78e22 0x5e00b83548033 0xd52359c6d306a9) (w 0x4c1aa400f801e 0xd5637286b28027 0x19f231dc6e50c75 0x1b44171467d8dc6))))))) (q (q (q (q (q (q (w 0x19960b3866485c7 0x199a256c1670959 0x59c330466782ce 0x1a2636486888cc3) (w 0x1a52346c6df0d19 0x1b3c34d46958dae 0x1a76376869c8d37 0x1a8a350c6ef0d41)) (q (w 0x1b6435246a38dd2 0x1a9e37086a68d4b 0x1bda354c6db0d51 0x1aac00c46b38d9a) (w 0x1aae17287ce8033 0x1b4e1158229105d 0x203237bc2270471 0x130427a81cb06c2))) (q (q (w 0x149c38d4711897e 0x83c16547298e42 0x1c8427787188e83 0x1e7c27787b88e8b) (w 0x1e7427787b68e93 0x1da427787708e9b 0x13ac27787a48e9f 0x1d5e24187ea8eab)) (q (w 0x4ba3adc63d05f1 0x15842c740318062 0xf14416475f897e 0x22641244763878e) (w 0x1fae40d82388f9f 0x1fe6110821b0385 0x2062416c0f50b99 0xe941a0481988a6)))) (q (q (q (w 0x39c34a4899873e 0x31e06381189153 0x2264455c5810b4d 0x235e282855691a7) (w 0x20ba455c4531155 0x13dc2ac48d9845a 0x11ec41c48db89ea 0x47408180d29073)) (q (w 0x1a4428c40d381ce 0x8bc12448dd8c9e 0xf62470c0f511bf 0xe141a048e381aa) (w 0x215e0a1885691cb 0x124a473c41b07a9 0xf6a474c41b08a6 0x15ac12448eb8056))) (q (q (w 0x9ec0da862a91db 0x23c6045814091df 0x17aa3abc5bb0ead 0xc643e445eb8012) (w 0x23d629384d491e7 0x5c34d48f78956 0x2f247cc00f0026 0x159412348fb80fa)) (q (w 0x23fe03980bc91fb 0x16ec2d9490180fa 0x230e03688c29207 0x2f2482c2b505b9) (w 0x1f4039800f076a 0x22c04080b4920f 0x242e1d284969213 0x155a486c4bf0f3d))))) (q (q (q (q (w 0x1b72487c4f509ee 0x59e0b08167097e 0xfda416c0f91059 0x140c25e43f7820a) (w 0xbac3a5875d1223 0x108c24b491385ca 0x13ec2c887ae922b 0x15ec45c491789ea)) (q (w 0x246e31282769233 0x1d7a48ec25d0ba2 0x246a48fc5030846 0x6d431a49218c22) (w 0x2472491c2590556 0x24762cb858f09f6 0x2052492c4fb0b1d 0x15fc2c94927820a))) (q (q (w 0x24ae15a85b69253 0x24b60f081e50b51 0x24be17482e507a9 0x24c60f081e50b59) (w 0x241212ac255047d 0x1a2c28b490582a2 0x24b2499c4f50c22 0x23f60f081df11fa)) (q (w 0xebc32cc6110cb1 0x24de18e83ee926b 0x190a49cc1cb0a2d 0xb9401482f9052e) (w 0x24f61fe83f29277 0x93249fc4f9097d 0x15b24a0c1e103be 0x13d4492494384b6)))) (q (q (q (w 0x25160e48596924b 0x251e28682f30ba9 0x163a4a4c26b1251 0x252e286835910d2) (w 0x1cf22f5c5eb01c9 0x12c26c494d8906 0x7940ef88c4929f 0x254e25584be92a3)) (q (w 0xf5c1ed82f30ec5 0xe1426a4955925e 0x1244a749578702 0x256603d80a2929f) (w 0x1eea49cc35d1271 0x12ac25e495b8906 0xcec19c83ae92bb 0xd7c1b184c4875f))) (q (q (w 0x19bc06c842e92bf 0x2586328864d0b9a 0x258e27d84f70b4d 0x259614f85830b55) (w 0x1ce24b3c5730f5d 0x24ea4b4c7b90b76 0x25a43db496b87a6 0x25b61b184bc92d3)) (q (w 0x253a4b7c31d09bd 0xdfc2d349718956 0x24fa4b9c459092a 0x7242c8493f89ea) (w 0xa7c16349758a1e 0x25e6434859092ef 0x20d6287883512e9 0x3c00b80130d19)))))) (q (q (q (q (q (w 0x25160e5894492eb 0x1efa4bdc3fd0fdd 0xc412a497d889e 0x25fe22783f08063) (w 0x25fa47cc73711f1 0x11642d5497f861a 0x13d427c84bc9303 0x26162c185a89307)) (q (w 0x1f0a4c3c01705dd 0x14da4c4c35906ba 0x9cc417498b8d3e 0x25de1358976931b) (w 0x1a924c7c2a50595 0x1dfc00b800f0026 0x264e1e283d49323 0xcca4cac3fd126d))) (q (q (w 0xdf42494997863a 0x1164229864e9333 0x116422986509337 0x239e1e288e6933b) (w 0x2da4cfc4830ee9 0x14e42ac41338266 0x268e21184929343 0x1ed24d2c3a7092d)) (q (w 0x17524d3c4ff0b5e 0x8fa4d4c4230a06 0xc7c4c349ab8512 0x4c35149878632) (w 0x163a4d6c7ad002e 0x9cc16649af8afa 0x26ce09081269363 0x26d618c848107dd)))) (q (q (q (w 0x139426f81f90325 0xccc017832a936f 0x26e6185832a805f 0x16cc2d781fb06e1) (w 0xc041dd832c9377 0x191c18a49bd80e6 0x163a4dfc459133a 0x15ec28185a70916)) (q (w 0x270e041812e9383 0x5d24e2c08b0169 0xe7424b49c78c02 0xa844a882ca9393) (w 0x2736206856c9397 0x12524e7c4830b6d 0x1904348495792ae 0xa428ac51505f6))) (q (q (w 0x1f0a4e8c3d703a2 0x125a3e1c50d05e6 0x61412349999332 0x62412549d38542) (w 0x184c2e9882d13ab 0x62418a49d78c2e 0xdec26a49d989aa 0x255e4ab89db86fe)) (q (w 0xb605d802d0171 0xfba4eec2090599 0x37c1ed49df88f2 0x9c42c849e185ee) (w 0x27961d984a693c7 0x149c2ab49e788ea 0x27ae29387f093d3 0x131a4f6c50312f1))))) (q (q (q (q (w 0x14c02a49ef8a02 0x15613889ec80a7 0x27b637f84ef0e0d 0x157a4f8c5bb0b61) (w 0xe7419749f38756 0x171c31e82fa93eb 0x27e6276870693ef 0x14b42d349fb8e02)) (q (w 0x16d40fa827e93fb 0x212c0a882b505b6 0x28061ce855c93ff 0x280e25584e9097d) (w 0x281613989450599 0x2362503c57b0b51 0x93412488e1030a 0x101c20683d691b3))) (q (q (w 0x282e07e83e89413 0x1d2e3a584ef1225 0xb9417480e107b1 0x28360a4810e9227) (w 0x212616288490b51 0x283e2da81fd0281 0x1d2e2c3874b0eb1 0x2846076830507b9)) (q (w 0xefc1ff81570941 0x28561df84a09427 0x285e29e831b09bd 0x8fa50cc2910b35) (w 0x26e250dc17d049e 0x17f40bb49b9805e 0x244c2ba873e943b 0x1d743a585770e1e)))) (q (q (q (w 0x287e18184c68e97 0x244e48985730e1d 0x1fce12480f30fe5 0x1d2c2b889130e7d) (w 0x244e2b8873e8e97 0x129a510c52509a9 0x54c2514a2382ae 0x289e0a3884c944b)) (q (w 0x15b2514c44f07f1 0xffc1fb4a2b844e 0xee42504a2d88e2 0x28c62938a06945f) (w 0x4aa50dc2891435 0xf72519c15f0512 0x7642914a358606 0x28de23a84a08a47))) (q (q (w 0x7ca51cc2a30589 0x54c25041f384e6 0x92251ec4451477 0x29061138a3f8546) (w 0x11dc5114a4381fa 0x291621b84169447 0x131a523c0830179 0x108c1ea4a4982da)) (q (w 0x293614d82c49497 0x16ba1e6c1eb0799 0xb9c47a4a4f88de 0x9c416348f585d6) (w 0x294e3ec824a94a3 0x4c00780170d29 0xadc1324a558ede 0xa74060882e94af)))))))) (q (q (q (q (q (q (q (w 0x20be12389d30496 0x200252cc1f50a89 0xf0c1f44801842e 0xa9c154880c94b7) (w 0xe6e1da839a94bb 0x297e06d80e3052d 0x4a149c4230525 0x922530c3b30772)) (q (w 0x26b2531c0fd0fb2 0x10e44d6c7ad001e 0x1b4c11c4a658892 0x299e13a85928da7) (w 0x161250eca1d0c25 0x73c2cb4a69881e 0x7f41cc837094d7 0x9d4535823683fb))) (q (q (w 0x92c02683e894d7 0x115c40f4a6d8202 0x140c0b3481f8546 0x16dc22783e682cf) (w 0x29c63fa83e694df 0x195a539c0fd0495 0x3f440f4a758c9a 0x29de227889e903f)) (q (w 0x29e62bd84570b4d 0x16ca53dc4230fb9 0x13bc0b34a7d8b8a 0x15cc37581678dba) (w 0x139236ec5770dce 0x1b2a53fc1910642 0x200a0b2c6dd02ca 0x58636e86cb02c2)))) (q (q (q (w 0x7661ba81d90a41 0x2a062cd812f0ade 0xcaa541c4211215 0x15c436a4a85873a) (w 0x2a261c784a8950f 0x20da545c457108d 0x2a364b9837b0ac6 0x113c547c39d0929)) (q (w 0x2a4e0a482cc9523 0x1b2c0b080e1150d 0x59a0b0c6eb0dba 0x1b540b086e70aea) (w 0xefc480416182ca 0xbac330416582ba 0x1986175866482cf 0x199a256c2eb0959))) (q (q (w 0xdd429142eb85d6 0x148e2a9893886eb 0x23122a9c4eb119d 0x13ac4b8466589d6) (w 0x1b2e27488f68ccf 0x1f0a36ac4eb12a5 0x13d446e46dd884e 0x1bae27789108dcf)) (q (w 0x26c23e1c1c71069 0x109c4a348358416 0x23761ad894a919f 0xd0247bc4271311) (w 0x4ba488c41b0842 0x8ea0ecc59b03b2 0x5844fb493982e6 0x252e2dc85ae928f))))) (q (q (q (q (w 0xfa24a9c0fd0f81 0x275a4b8c3cb01ee 0x92c124818504b2 0x96c123498982c2) (w 0x20f426b49b184b2 0x44241ec1e503c2 0x1e644ba49f781fa 0x44c060893a92eb)) (q (w 0xf9a543c161022a 0x11441e48a9581ee 0xbe431e86110b8e 0x19d42314a9782c2) (w 0x141425e4a998c2a 0xd0420f83d49537 0x2a760b08297128e 0x2a7e07f822f0495))) (q (q (w 0x2a86213885907a9 0xf542c980291319 0x280a4c6c16107ae 0x14fc2db4aa38a06) (w 0x139c27f88a0954b 0x3c00b80189143 0x128a360c6c10026 0x10342484a899512)) (q (w 0x7ac2ae4aa78812 0x158c4fe4aa983be 0x229615a88a493fb 0x155c2ae81cb0dcd) (w 0x2ab620686569557 0x2772557c2730b25 0x141c4064ab1828a 0x58426084bf06c2)))) (q (q (q (w 0x228e18e88a29567 0x2ad62c0845b0b4d 0xc5a55bc7d50b51 0xbd41ec4ab98c96) (w 0x116c22e880c85eb 0x8a43e24abb82c2 0xef41db800e957b 0x12541ad8492957f)) (q (w 0x175627585d49583 0x1c423efc1610fbd 0x5842e3471182c2 0x260b080088b8f) (w 0x1d8a2e5c1610b95 0x58414b476382c2 0x17360b085cc852f 0x185a2e9c1610ba5))) (q (q (w 0x58430c461782c2 0x184e0b086128c33 0x183a2e8c1610ba1 0x5840da460f82c2) (w 0x25560b08954836b 0x203248ec1611239 0x584477480d82c2 0x25ae0b0896a91df)) (q (w 0x17aa4b0c16112c1 0x58449d45eb82c2 0x248e0b089229277 0x275a416c1611059) (w 0x58446c49d782c2 0x20be0b0882e91b3 0x1b4a52ec16114b9 0x58452f46d382c2)))))) (q (q (q (q (q (w 0x5860b08a1c94bf 0x28762e9860b02c5 0x1de2561c64d0cdd 0x174c30b4ac58aea) (w 0x2b262fc8176958f 0x82649a82091019 0x176603485c70bb1 0x7c3e64acb9272)) (q (w 0x2b2e07088751596 0x1aa2566c45d0b59 0x1e3400b800f0026 0x2b3e14b83408d53) (w 0x2b46125856909ad 0x2b4e0c282a9107d 0x15fc2be850d1019 0x216a56ac5930b2e))) (q (q (w 0x10a242dc4e302d6 0x1f3256bc6110cd6 0x2b6611b8239004e 0x75e0eb81d305b9) (w 0x203450381eb107d 0x9b4213841f14ba 0xdf42ab4adb84ea 0x194256ec52d0b4e)) (q (w 0x14da56fc45508a2 0x3f41244ae183ca 0x60c2704ae3844e 0x2b9e21183d695cb) (w 0x1fce14d82270fe5 0xa6c27f8ae5107d 0x1ed44be83f295cb 0x2ba62ba879892fb)))) (q (q (q (w 0x1c7a575c30d09c5 0x2b965728aed8af2 0x282a4d3c44f134d 0x25bc3bf8aef8786) (w 0x1dbc27f84df061a 0x191c18b4ae595ca 0xad44be4af18ca2 0x25f614d824901e6)) (q (w 0x1eb2579c4ff12dd 0x28c43d64af589da 0x1ed457287a30536 0x12ec4654af7856a) (w 0xad41ed87ad0f6a 0x1c7c07084eb10a6 0x15cc20c876f12ea 0x8042cd85710ade))) (q (q (w 0xd4c16782d109fa 0x2b943d18349069e 0xb3c57b87b0859f 0xb460708110859f) (w 0x2b9626382f107b5 0x1ed232cc6590759 0x164c2bd8af78b62 0xb6c13384ff0832)) (q (w 0x142c4064af98f62 0x2bf62d2824c95f7 0x1dbc3bf80e10fed 0xcbc2b883ff05e2) (w 0x140c18687b10666 0x2b6c1ed4aff8d96 0x1dbc3d887c701c2 0x131c2ba856f05e2))))) (q (q (q (q (w 0xeac3c68aff0f32 0x232c3f4839d0746 0x1d4c27e84f30a4e 0x67438f8af515ee) (w 0x804169819b049e 0x88c36082cf09fe 0x1eb41a48353069e 0x15cc3d8419d8e0a)) (q (w 0x1f042ba876e95ef 0x2c0627f85b095ff 0x16da581c4ff139d 0xeac0a38495089e) (w 0x1b0458085bd0d52 0xd241a9834f0446 0x13fc16787050f5a 0x2c162b787b09603))) (q (q (w 0x141428383a31019 0x1fa42c1858103ce 0x23142d385ad1196 0xd3c1a4856f12ea) (w 0x149c3a984f306a6 0x2c260a38496960f 0x88c3608201160d 0x1ec41a48353069e)) (q (w 0x1ed438287ad15ea 0x1342e64b079602 0x2b8c18a4b0b8ca2 0x141c30a864514ba) (w 0x232c1c0804d0a0a 0x38450486cb118a 0x15c438f89750ede 0x80458385730ade)))) (q (q (q (w 0xd4c1a7875309e6 0x2bd43d885270692 0x2bd658087b50f5a 0x1e340ac8af90949) (w 0x1fa4227839d0756 0x15ec2c38527113e 0x1eb40ce8b010f6a 0xd4c1a782230d82)) (q (w 0x80416787050692 0xac11e419d95ea 0x1f743fb858d1066 0x282430a867508be) (w 0x15dc3b7871f01c2 0x14241d187990aea 0x227c46587e90a06 0x13cc27685c1090e))) (q (q (w 0x15ec2c385270ea6 0x2ba257cc7b50f5a 0x2be40ce4b078a06 0x88c3608b0115ea) (w 0xd3c1a482010e0a 0x2804253419d86a6 0x13bc12481590b4a 0xfac4ba856b089e)) (q (w 0x296c3b785751416 0x3f41a9834f0692 0x88c04a85d68d83 0xb3c1a781bd0326) (w 0x16402e81408327 0x294c22781590326 0x1b0418684e30306 0x25bc3bf820101fa))))))) (q (q (q (q (q (q (w 0x6743d185b10f6a 0x1663d684ff059e 0x294c1f5818315d5 0x164354845701fa) (w 0xd3c1a9896f0efe 0x1e8c2d887b50692 0x16627f82cf033a 0xfaa1a4c0fd14a5)) (q (w 0x10043c6435381fa 0xfac52d84570ede 0xc344b7877f01fa 0x13fc16785b10f6a) (w 0x16426f819d0f46 0x16627f819d0f46 0x1ec2360c2971571 0x140c2ac4a018ae2))) (q (q (w 0x2bd607e88869573 0x138426f8183061a 0x2be627f896f0efe 0x644529844f0325) (w 0x1c1407e82d50306 0x13fc4b7877f00b2 0x175a0c9c19d0f46 0xc841f58095089e)) (q (w 0x6f40c984e3061a 0x1c1407e822305aa 0x25bc3bf8059059e 0xd3c0ce87a309fe) (w 0x2561e5856c80b3 0x125a0c9c1670ad9 0x15e43b7419d8832 0xb2a16ac3c3059f)))) (q (q (q (w 0x21f4123434f8292 0x23b64768a0a8baf 0x16dc3da4b0181fa 0x13fc14d82a3161b) (w 0x276c4e9880c961f 0x15842c0835d03a2 0x232c2ae89850aca 0x13cc27685270fa6)) (q (w 0x2be43d182010ea6 0x1eb402c87370546 0x28061388a0093b7 0x19a4231848b15a9) (w 0xf9c2b6830f081e 0x6242e683cb07d2 0x184c25587530496 0x13cc3078675036a))) (q (q (w 0x404122882e8cd3 0xa740b781730cd2 0xb1416682370472 0x274c100875309e6) (w 0x1cdc57c87a3044e 0x5b4418466980b2 0x2b5607087ea905f 0x131c2ba82f10ede)) (q (w 0x2c12417c4fd105e 0x16439b882f04e2 0xe742af87ac905f 0x199c3b14b058402) (w 0x1e340a4810f12ae 0x1cdc3a984f307fe 0x1e8c25584eb00b2 0x5244ab4b1195f2))))) (q (q (q (q (w 0x2be43d180590e6e 0x14ac0c388c49627 0x13cc40687631266 0x1f4a0c3c3c50ea6) (w 0x1ed43d685d1054a 0x1e3421685b90cd6 0xd8c2cd81871626 0xf6c2b183c50832)) (q (w 0x12f411a817307b2 0x13ac27e84f30982 0x99c57c87a30956 0x9c43d8826904de) (w 0x16439b8a010ede 0xefc03b8334830f 0x6f40dc83ff044a 0x106c4294b1380b2))) (q (q (w 0x14a429580d51566 0x2c43f484bb025e 0xcd41ce8b050166 0x6e43d6822500ee) (w 0x8043a984f3037a 0x1e8c25584eb00b2 0x269a058c2f115f2 0xe7418684910d96)) (q (w 0x89403b83350662 0x2c420c85990f5a 0x2be43d181bd0372 0x2032058c2f100b2) (w 0x255c1eb841b0542 0x3840a48b110596 0xbcc589878d0162 0x1dbc0c382f105ee)))) (q (q (q (w 0x9c41348a010f62 0x1d4c279826704de 0x13ac02c87370402 0x1e8c41787990956) (w 0x273c3da40b195f2 0xa6c27f82a30167 0x13fc23785b6830f 0x166651c87b4844b)) (q (w 0x80405881870589 0x1cda058c0590e6e 0x24e24d3c0590546 0x184c4e7c5cd01c6) (w 0x199c07f822713a6 0x1d4c27984ff14de 0x2be43d180590e6e 0x3fc4e74a6f8786))) (q (q (w 0x274c1248a6d0c26 0x28043b783c3044e 0x13cc162826f04d2 0x2be43d182010ea6) (w 0x1dba4e7c0590e6e 0x9bc1348a0114de 0x269c3da80590e6e 0x1e643bf89cf0536)) (q (w 0x269c33480b1105e 0x1e64058877f139e 0x2a4c3c640b1905e 0x16439b820108ee) (w 0x80452684ff0b6e 0x8042cc80590e6e 0x1e622ccc0590e6e 0x14cc55d46698aee)))))) (q (q (q (q (q (w 0x15ec15187fd140e 0x16439b875309e6 0x932417caf90f46 0x118a4d3c55307c6) (w 0x26341878423083e 0x15b4117824307d2 0x16439b875309e6 0x2be43d18189030a)) (q (w 0x12fc17b81748487 0x90c2c4858b0baa 0x184c30785fd0cea 0x12ac27989a7030a) (w 0x9cc57c87a309d6 0x298c02c873704d6 0x11dc4d1878c8487 0xa6c15f85b7089e))) (q (q (w 0x16439b84ff0486 0x9ac467882f0f6a 0xb543d8876f04e6 0x16439b85730af2) (w 0x2be43d184eb0e3e 0xb5601381748487 0x1dfc33482430b31 0x12fa121c0b10e3e)) (q (w 0xeb22ccc1cd03a2 0x23bc46e8149028a 0x1664279860f0cb6 0x15642af852b0a52) (w 0x1ec43d6826b0a06 0x120c0a4878d1296 0x16439b820109fe 0x2be43d184eb0956)))) (q (q (q (w 0x8040c382cb0f6a 0xb144ed80590e6e 0x16439b8201030e 0x90c058871f0cd2) (w 0x2c627f8a4e80b3 0x90e134826f0c31 0x175613582731019 0x196e18881011159)) (q (w 0x184a02cc0590e09 0x163a417c1750bfa 0x2822456c57d083e 0x186434f49a781aa) (w 0x276e295880c939f 0x2a5a500c57b0b21 0xa8c2d64a4d8056 0x29be105880c949f))) (q (q (w 0x203254bc4570921 0x275a582c5070a0a 0x2c4e06e8b1181ae 0xd4a58ac82d0c25) (w 0x35c5674b1788ae 0x2c6e11482369633 0x2c7622c85310b4d 0x110423883fb0941)) (q (w 0x2c8620f8992963f 0x2612591c5d10d15 0x7ac30c4b25853e 0x225e1ff8896964f) (w 0x163a594c3ff0941 0x2cb62848b2b884e 0x2cbe1be852d0ab9 0x1c7a598c4011429))))) (q (q (q (q (w 0x101c2c74b338ae6 0x4243ee4b358afa 0x107444c4b378f82 0xa5a59cc493092a) (w 0x164207bc0f701f6 0x203259dc57f04da 0x9bc5994b3d873e 0x15c44a9876e967f)) (q (w 0x56416e4b418f62 0x1dbc5a1c7c704ce 0x16fc57b85710e3e 0x16414d81870e6e) (w 0x14bc3094b458f62 0x92449c85ad105a 0x89c3cc80e10f6a 0x15bc3b7894b04d2))) (q (q (w 0x15cc2b884710e3e 0x13cc27f82c5167e 0x166a5a3c7ad0ea6 0xf5c11c841904ce) (w 0x1dbc07082b310fa 0x2bdc2b887b50e3e 0x2d1c39b85bf0162 0x13f45a0877f168a)) (q (w 0x2c227ec7b10f1a 0x1240b14b458b72 0x18142eb87d5168f 0x16b44b285270c1e) (w 0x81410584f30b56 0x2d143da81870f5a 0x16414d8b429693 0x2d0e2df85710ede)))) (q (q (q (w 0xd7c5a5c1c91019 0x16042c182390a5a 0x21f42d683d907ae 0x24c45a182b30b56) (w 0x15c438f876f01c2 0x1ed45a4873715ee 0x13f45a0877f168a 0x1e343d6875309e6)) (q (w 0x138c3d144fd8f62 0x60c3d684ff113e 0xac4c44b438ac6 0x1bac25f85590392) (w 0x134c3cc85031172 0x22843d184ed15fe 0x159c1e58b430f6a 0x1f640c1830d0ac6))) (q (q (w 0x3f452983eb07ce 0x13cc0e086e50372 0x26263d684fd0ea6 0x107c5a4c50b14b9) (w 0x13cc4228591084e 0xd025a6c57b0ea6 0x163c30c83c50a12 0x38456d827507ae)) (q (w 0x99c16b824f0e3e 0x1643a984f3169a 0x15ec3d6829b0e0a 0x1e8a5a6c2a70552) (w 0x15ec44f8b4f95f2 0x1ed427e87ad16a3 0x1dfc3c6829b044a 0x89c5764b539312))))))))) (q (q (q (q (q (q (q (q (w 0x22f645e80f30492 0x22e4576c6690e3d 0x2d563b787ad0f8e 0x18ec03a817b0341) (w 0x1641ff853b032a 0x34c38f81bd0e0a 0x2be45aa82710e3e 0x16f439b846f117a)) (q (w 0x82c162463b8162 0x21845764b5584e6 0x37c1ec802b05ee 0x158c2bf89d313ae) (w 0x18ec3a984f30aca 0x2be43d18b5515db 0x16f439b88bd0ede 0x1efc3da80b108de))) (q (q (w 0x1eb427e878d11c2 0x13f65a989890efe 0x13fc276896f0f45 0x2be60e585569313) (w 0x29325a9c2f10fed 0x231425e84d5009a 0x1d4c27986d50956 0x2d5e2b8876e949b)) (q (w 0x13bc5acc56f0f31 0x184a5aec7ad16b7 0x4440e680690bba 0x38449c88030f8e) (w 0xa4416b824f0e3e 0x1642798143028e 0x37c4b04b5f8e0a 0x124c560810f12ae)))) (q (q (q (w 0x2d625b0c75309e6 0x9140268b6116be 0x15842c084d709aa 0xa9c293889f0aca) (w 0x1cdc3d6829b0552 0x1dfc57987a3030e 0x1ec427e8b5d1682 0x2d7627f89f096b3)) (q (w 0x2d743da8b5916ad 0x2d043bf81870e6e 0x2cca5a0c7b10536 0x106c1cf880d04d2) (w 0x2b04163820b040a 0x5241a78493092a 0x13f43d6875309e6 0x1ec45ab8b410f62))) (q (q (w 0x1eb44098b4e96b3 0x1ed415a8b5c96bf 0x2d6439b8b5f16bb 0x268a5a0cb410f62) (w 0x294259bc423166e 0x10945264a518292 0xc3c3cc85030b1e 0x22843d18aff09a6)) (q (w 0xc342b18b430f6a 0x294c1f583e70306 0x1b940dc8b3701fa 0x1eb427e8b410382) (w 0x1eb45a88b408373 0x1dfc27f829b0166 0xad439b40b38372 0x25f439b46e58292))))) (q (q (q (q (w 0x15e438f822714a2 0x1b944d1876f07fa 0x2cc3df87b51606 0x2d0427e81b90efe) (w 0x1dbc4a9877e8167 0x13bc3cc85751312 0x2cca059c0b30f5a 0x19bc21641b981c2)) (q (w 0xd8c2ab44fd8c9a 0x1004250466f86b6 0x13f2450c39d0dcb 0x1fdc3ee838106be) (w 0x13cc0dc8a5b1412 0x3f43d880b30ea6 0x2b524bec7b116ae 0xd8c1af855f0586))) (q (q (w 0x81430b498986b6 0x14b459789850416 0x10b433586710c22 0x1eb43a984f31312) (w 0x1c7c0dc80b31412 0x1f324c4c7b10ae6 0xac59f852d12aa 0x21d411c85a90092)) (q (w 0x158c38f82470492 0xf5c1ed85730ad6 0x13cc15188e11312 0x1ed40dc87ad0ea6) (w 0x1ec44be877f168a 0xffc3f949898f1a 0x2bdc38f829105ba 0x262439b85bf0fe7)))) (q (q (q (w 0x25f43bf80590286 0x2b2a4c4c78d0f62 0x2cfc2b9871f044e 0x1d4c15182c70e82) (w 0x45407c80f50f5a 0x6e63da81b9021e 0x1cdc2df81590fe5 0x2d1402c89890372)) (q (w 0x1e343d8897d0efe 0x17320dcc7b116ae 0x44c06c80df0086 0x2b7c07e87d11416) (w 0x2cc3a984f30786 0x4540248aca8fe7 0x384113883f0f96 0x82c2b987410e3e))) (q (q (w 0x1dfc0c382cb11c2 0x1d4c0a48a830fe6 0x2bdc38f47f38f5a 0x9224bec7dd01c2) (w 0x13cc4ce8a5d105a 0x262605984590ea6 0x26242ab838508c9 0x15bc3cc82f30976)) (q (w 0x28241ed81cd0056 0x3843e38803044e 0x122c4be85730e3e 0x2cc3a984f3091a) (w 0x1e663d881b90f5a 0x73400f898916b9 0x200c1138a09022a 0x2bdc38f80e10f8e)))))) (q (q (q (q (q (w 0x1fcc39b87991506 0x1eb40dc87b10166 0x10c02088868373 0x1774034479981fa) (w 0x6e45ab47f395be 0x1eb43d88b5b0f62 0x1ec61df84a48373 0x116c5508b0b0499)) (q (w 0x1d4c279857b0546 0xe0407e83c30372 0x221e06f80d90166 0x25f63a984f31531) (w 0x2cc59a85030cd1 0x29b2334c7ad0372 0x19d455085cb0aca 0x1d4c443846312fa))) (q (q (w 0xf0c50583810372 0x221e06f80d90166 0x1fec14d85030f9d 0xa2411f82d702da) (w 0x3544438737049e 0x1c1402c81c1037a 0x50c3d681b90cd2 0x97c08d41bd81fa)) (q (w 0x238411780cb0237 0x7061a085f3052e 0x27dc21387990042 0xe040de87f70fba) (w 0x1d4c27980fd1416 0x6e433483c30166 0x251430b41bd8efe 0x157c2bf87d503de)))) (q (q (q (w 0x142455084270aae 0x174c2e6865111ee 0x282c08983810f32 0x13cc06c80df01fa) (w 0x19a41e180b30ea6 0x1f443d681b90e3e 0x6f638f877f037a 0x157a12fc60f0c09)) (q (w 0xa6c16347cf86b6 0x221e2278b0e8ff7 0x6f638f81bd059d 0x1dfc059888715c5) (w 0xd6c2ab42cf837a 0x2972443c5090b1e 0x25f62d28887112a 0x13cc2bd845d08b6))) (q (q (w 0x1eb40dc80b30ea6 0x16f42da498995c6 0x2b8c14d89890f6a 0x113c27f82cf0e6e) (w 0x6f43bf878d0166 0x22f4576876e837b 0x2bcc3d18a310f6a 0x113c0c38b5511c2)) (q (w 0x1e343d681b90166 0x2cb430a42cf837a 0x16a4296845f0cea 0x19a414482d70536) (w 0x2cc02c875309e6 0x15ec382824f0f5a 0x22e457447a38372 0x293616b82671313))))) (q (q (q (q (w 0x50c3d680590536 0x1dbc45e81b90af6 0xf7c059844f0f46 0x1cdc382824f0286) (w 0x2b2e3c681bd059e 0x2b2c3da85bd0161 0x6f43c682cf0e6e 0x1534595880c859f)) (q (w 0x13cc33482cb040a 0x6e43d681f30ea6 0x2b2c45e876e9597 0x25dc0c385a90a5a) (w 0x15ec3d680b3089e 0x5643d14acb8372 0x56452647a38f1a 0x15ec3d680590536))) (q (q (w 0x22f4382824f0372 0x2b2c39b87a30ede 0xf7c3c680b3089e 0x11823d1c2cf037a) (w 0x81430c867f0cd2 0xb1c1658b5504d6 0x8942de829b0e6e 0xb3c3d187b50162)) (q (w 0x1eb40dc80b309e6 0xb3e0de83df0f1a 0x211420c83ff0945 0x113c15d82710b86) (w 0x6f43c685870166 0x6e42ce82cf0e3e 0x1634475817688c3 0x174456e85f90a06)))) (q (q (q (w 0x1eb427982a9169a 0x58a334c1b90af6 0x124297825f84be 0x20fc2d48a310492) (w 0x38413a826d0cd2 0x15ec27987c710c2 0x19a611387ad0372 0x1e8e3d689890371)) (q (w 0x1182475cb070aad 0x19a2230c78d02a6 0x1e34230873702be 0x23aa230c2cf0e3e) (w 0x1eb40dc80b30b4a 0x57c25088bd073a 0x1e8c13887370882 0x15ec230876f07f6))) (q (q (w 0x1e340dc80b3089e 0x1186167871f037a 0x1bdc08487d50c75 0xa6c39b8271058e) (w 0x1ed405882250b7a 0x6f4167871f08c2 0xb62058c1b90f1a 0x61c39b824f0512)) (q (w 0x170438280590536 0x121c0dc85870b3a 0x16605984570efe 0x1640c3ca31169d) (w 0x1663d681b90162 0x16bc2db82b50b89 0x113c27f80590f6a 0x2c424385870166))))))) (q (q (q (q (q (q (w 0xa7c30b40598372 0x11644be41bd854a 0x1d4c279857b08a6 0x2c343d681b90166) (w 0x2cc22784ff0536 0x89602c871f0162 0x61e3d681b9030e 0x1cdc0c3892b0f69)) (q (w 0x16438f822514a2 0x2cc22784ff0162 0x13b45a740598372 0x1f4a02cc7ad00b2) (w 0xf0c55040b1915e 0x61e2c187d28167 0x6e62df84471431 0x135a112c1830499))) (q (q (w 0x149c44f829f8ac2 0x1186228880c859f 0x1572279c4251349 0x62432d44ff83de) (w 0x79c0f784d68c77 0x19a60e8855e8cb7 0x1c161c2837d0ab9 0x16ca38fc1450e81)) (q (w 0xc441f447378b72 0x157a3a0c0f7052e 0xf523a9c8f70a12 0x15b23b7c2f312da) (w 0xe0c3f8477f8816 0x1e8e19d842c8f1b 0x1a23d6c1570951 0x15f42c947b58bc2)))) (q (q (q (w 0x111c01847d3883e 0xc615d8153052a 0x140c2af8b350cb1 0x22f628785908cb3) (w 0x23ae1a082f307a9 0xbdc0a287990b91 0x1f444fb8a0906be 0xe043a583d707b2)) (q (w 0x3f43e083c31416 0x24ae15088d88b93 0x8b4384898d155e 0x103c37e856d0062) (w 0x17341a08adf080e 0x12ac18887410ede 0x282c1c0874b095e 0x35407e87c10786))) (q (q (w 0x1c0c2e480d901be 0x25f63a586c092db 0x1f041e18a0b0702 0x172406c80df01fa) (w 0x1c1a4b6c96d0e06 0x1bf401887090cb2 0x1dbc0a481450582 0x1342b48113049a)) (q (w 0x3544b68a6d0f32 0x1f041c087030b92 0xf0c3a580fd1416 0x111447c4031895e) (w 0x3dc48842c1886e 0xf5c2458455021e 0x18c415545c98786 0xbdc3cc81c08cb3))))) (q (q (q (q (w 0xf644fb8a0906be 0xf0c505838107ae 0x21ea0e0c0fd0f82 0x23140c28617038a) (w 0xb742da81f50a4a 0x57c11682b50b7a 0x116c37e856d0e16 0xd042e98451081e)) (q (w 0x12ac3a083110ede 0xe0436487030dea 0x1f0422783c31416 0x7620fac05901fa) (w 0x1dbe0af85bf088e 0x223c43dc2b51205 0x113c1ef876f0dfa 0x14941008ab892db))) (q (q (w 0x16f42da82dd0e0e 0x29742cc88bc9313 0x108c44449a588b6 0x1c2c4c486fd0e0e) (w 0x9340a1829b134a 0x1342b285690226 0xe043608a6d0f32 0x1c2422783c31416)) (q (w 0x37c06c81f512da 0x1bd438181c101aa 0x233c25780fd0f82 0x354144896d0e12) (w 0x1bcc07e87c10382 0x12bc01886f50e06 0x7d62bf85908063 0x16a24b6c5570f55)))) (q (q (q (w 0xd7c4a349898546 0x293601089469433 0x4441c080211065 0x8408a4ab987d2) (w 0xf641eb85c90916 0x47c09c45c98786 0x1f045048ab89597 0xf0c1eb83d906be)) (q (w 0x134c1264ab981fa 0xa8c576cab715d3 0x172c360867508c6 0x15dc37f4af38702) (w 0x163411e40318062 0x2bfe0da862a95ef 0xa443b74b0384f2 0x15ec05983408edf))) (q (q (w 0x125a583c45b08ba 0x5bc11e4b0b8292 0x1bd40e04b0d84de 0xc437880e10e06) (w 0x38438186f51572 0x22f2018c0310de2 0x7bc46248bd84e6 0x2cae1dc89ac961f)) (q (w 0x7d240ec81d09c5 0x9742b64b2d84d6 0x13ec27c856c965f 0xdec1c185569667) (w 0x2cfe2c08340966f 0x1825a0c52f0b59 0x9642d54b438116 0x9b458d4b458b06)))))) (q (q (q (q (q (w 0x1e8e19b87a29637 0x28661eb8a1907b1 0x102e205825d0b09 0x1c725a6c1ed0111) (w 0x16f44524b4f92ce 0x2d462b2858e914b 0x101c27e83630f9d 0x3fc06547cf8e0a)) (q (w 0x237e07f88de8197 0x70a157c059055d 0x16415841c380b2 0x212e02c884a8563) (w 0xa0a142c0590509 0x164435428380b2 0x9fe02c827e90d7 0x2352140c0590501))) (q (q (w 0x16400748d580b2 0x1fe602c87f8801f 0x5a009c0590025 0x164483401780b2) (w 0x261e02c8986920f 0x20024ffc05913fd 0x164530480180b2 0x2afe02c8abe94c3)) (q (w 0x15b202cc05910b5 0x21ec392485b845a 0x8b4597487b8e1a 0x2d56120856c965f) (w 0x216a5abc9250f5d 0x1d2c419485b8afe 0xb5a5adc02916b3 0x3c3594b5d8402)))) (q (q (q (w 0x2d86150861696bf 0x1d7c453c8a70b2d 0x2d962cc827696c7 0xb6a48dc5d11235) (w 0x21ec3914b678512 0x3c00b869c96d3 0x2dae1dc83b314c2 0x3c00b80130d4d)) (q (w 0xbcc3a0834096db 0xf5c1ea892f01b2 0x1ce25b7c3c313c2 0x24cc25f4b7182a2) (w 0x7bc2c981750aba 0x12345b281a903c2 0x15942b4822d0556 0x44c2fe86390c5e))) (q (q (w 0x19441a08a6d049a 0xbcc578804d0086 0x37c1ea8b6f1416 0x11443a580fd0b92) (w 0x18e611883c308aa 0x93c2de82b516cd 0x9f44004b6782a6 0xad42de82df05b6)) (q (w 0x2d9e5b3879084fb 0x236430b8241161d 0x18945b285950a1e 0x15b42e385d3045a) (w 0x3f43a584ab0622 0x2c3e2de878e8b2b 0xb6c10b86e910d5 0x50c14d8b0f05be))))) (q (q (q (q (w 0x1e640268113049a 0x93c5b385950d82 0x278407e874b0462 0xf0c1eb80d91416) (w 0x2d9c39d45958e72 0x1ee22cac5951112 0x103c2ca87bb1112 0x282c17983811532)) (q (w 0xf0c31c874b07aa 0x1d742e445958062 0x2d942c9463994f6 0x29b42b28569045a) (w 0xd045b78af10c5e 0x38439188cf14b6 0xf0c3a5863901fa 0x18e62ca845108aa))) (q (q (w 0x1c8c54c840f109d 0x282c07082f30702 0xf0c3a583d707aa 0xf5a2cac6390b2a) (w 0x213e386863981c2 0x2d8a31cc6390e49 0x89c5364b638a06 0xaba5b7ca5f16cb)) (q (w 0xa1e16f82e1050e 0x87443582af05b5 0x1e6a143c287042e 0x20ca16fc0d51436) (w 0x24725b9c2e51506 0x1d4c2ab894503ca 0xa417288330d56 0x8c4355cb73091a)))) (q (q (q (w 0x292c014845108aa 0xb7e01882df0786 0x35416f8a1b0f39 0x16541e183d70062) (w 0x1d4e50d878685bf 0xa1c419c5770dbd 0x93c0a887530b7a 0x15fc48d475381aa)) (q (w 0x1d4e3a98030923b 0x286e06a8a1b0f3d 0xb7c01885950ea6 0xd8457d42df8fba) (w 0x164c2cb81dd0afe 0x1c823a9c26704fe 0x3843918a4b0d56 0xf0c22a845101be))) (q (q (w 0x5c0098b5e8d57 0x66c4f7855896bf 0x1f4c3a9419b8402 0x874157475384ce) (w 0x66a170c2db05c2 0xad42da82dd0a4a 0xe04390875305c2 0x57c1ea8a0b05e2)) (q (w 0x1c5c38c86cd0b7a 0x1aac070870f0e46 0x18e40188595089e 0x66e3ee83c305be) (w 0x213a16fc2b505b5 0x66c39883c30aee 0x15cc43d419b8b2a 0x2d9452f88ea85c3)))))))) (q (q (q (q (q (q (q (w 0x1f743a583c305c2 0x113c0cd845508a2 0x15cc36689fe85c3 0x1dbc38b45958b76) (w 0x93c2ca46ab81aa 0x12bc018844f0d56 0x66c17087dd01c2 0x165640082d685c3)) (q (w 0x3543b747538562 0xb842b9863890f7 0x27fa170c19b0786 0x23ae2dd824f1066) (w 0x384475856f0e31 0xb843ee8031089e 0x286c1eb48eb8336 0xc417088eb0c72))) (q (q (w 0x5c34442e18786 0x15cc42748eb801e 0x66e0cd82e10786 0x1d02170c2b90385) (w 0x213e1e1871b01b2 0x17324f7c3c316dd 0x36441681130f32 0x1734080894093ff)) (q (w 0x286e15088df0596 0x2b7a5b7ca050c2d 0xa41ac848d13fe 0xf0c1ea87dd1616) (w 0x25245b7492f925e 0x1f401c49ff9436 0x2dbe13885969437 0x2cc2cb82bf0fa9)))) (q (q (q (w 0x2dd6497819a96e7 0xf0c1ea836116e5 0x2dde2b2823696e7 0x282a5bcc74b1531) (w 0x2dd45bc8b7b8702 0x24ac3604b798786 0x2abc4a48799131a 0x1b02495c3c307d2)) (q (w 0xafc126804d11b2 0xfa406c892b0226 0x66c2c98aaf01fa 0xf0c1ea80290e96) (w 0x2de4207833b0fba 0x18c5b5832e91b3 0xc3407e82f10226 0x1dc197492b9416))) (q (q (w 0x282c18682f116d6 0x1e4449581450d8a 0x101446c83c307aa 0x2dd40cd803116f2) (w 0x19dc33d89fe9257 0xa407e846316e6 0xf0c1ea8339066e 0x27fe1e18b7a931b)) (q (w 0x2dd40cd898d11b1 0x1e723eec7dd0e96 0x1f7449582f30aee 0x58a46cc3c307aa) (w 0x9bc30b492b89a2 0x384391498d84d2 0x23641eb87dd155f 0x38438b47dd8786))))) (q (q (q (q (w 0x2dae2b987dc91b3 0x283a5b9c4ab0981 0x3843904a0f8572 0xecc1dc835496eb) (w 0x21bc0ec84a5050a 0x7ec22385b902a6 0x113c257894b0b66 0x7ee46c85b901aa)) (q (w 0x15bc5bcc0e10e31 0xf5c31c892f03f6 0x1f741e1819b16d6 0x7ee15c8aa48337) (w 0x14e231cc5250b69 0x23523eec557040a 0x1e644b0492f941e 0x3f4507c0df0226))) (q (q (w 0x201c0d04aa58e96 0x108c2038aa4900f 0x66c22a84210916 0x2a943a585c8954b) (w 0x1d2c4ff8a98954b 0x27fe0cd8427080e 0xa1e2de815f050d 0x1d043db87dd0f9d)) (q (w 0x1cec33c867f0d0e 0xd6c1b18b6708c6 0x37c06c840709fa 0xe0427e835f07b2) (w 0x101c1e189ff15de 0x15cc018874b0336 0x9ac1634687954a 0x1f7628184c48e83)))) (q (q (q (w 0x101c21184271531 0x27fe57783810336 0x122c2108a0f0b91 0x2bbc1c080fd080e) (w 0x17240a987168b93 0x283e0cd870f13fe 0x1f3e2e4820f0f9d 0x13f4540835f11c5)) (q (w 0x1c342dc84190522 0x1c841df86af0f9e 0x1c5c2dc8a0f094a 0xe044ff87230b92) (w 0x106422783c315de 0x1a1c387819b080e 0x1a1e04780b489fb 0x27fa471c0650225))) (q (q (w 0x283e0cd84230e8e 0x173446f811b0195 0x27bc11d83d90056 0x17cc1e18b65044e) (w 0x1d2c56f89110197 0x66c20384550842 0x70455c411b89fa 0x27be08f81c28383)) (q (w 0xa14097812b0102 0x19fc52f83d8954b 0x101c54c846306be 0x19cc065866c94bf) (w 0x2d942038a5f0f46 0x46c3a580cb8786 0x46e27e819b141e 0x15b23d1c74b13fd)))))) (q (q (q (q (q (w 0x1e8c065492b9256 0x1d2c08d84870336 0x47c2ca40cb89fa 0x13f62b7887a8237) (w 0x19d4350803b0b95 0x1f43b08463023a 0x1b1c0ae812f0256 0x1ee427e873d0f9e)) (q (w 0x3640708725052a 0xe040e080d501be 0x10642e48aef0f26 0x1eec3b0819b080e) (w 0x32e4a980cb0f46 0x1820cdc5590e0d 0x12fa030c18d0126 0x2544164409382da))) (q (q (w 0xb260158a18831b 0x13f6137816f046d 0x1f322cac01311d5 0xb2a2e4c02b04de) (w 0x58a3d1c2a1040a 0x2a7c46f87cf83ce 0x32c22b895290f7 0x12c44a1827691d7)) (q (w 0x210442282fb0a1e 0x2c1a258c57b07aa 0x46c095494381ee 0xa6c4d288330512) (w 0x15a4258824d0832 0x54414b8a6d009a 0x3f450580d901be 0x2c1c06a80310786)))) (q (q (q (w 0x184431e864f0c5a 0x15ec059845d0e96 0x1cc208dc0cb08b6 0x15a412689a50aee) (w 0x37c14b8a6d009a 0x20ce07e8a0b01b2 0xf0c3a58b070236 0x32c2bd80b308ba)) (q (w 0x4fc02b813c8237 0x1d4e08f875280af 0x15e3a982b100ad 0x46c1ec82e50381) (w 0x1d4c095411b8786 0x16442858720934b 0x7144d289ff84ce 0x12c420c824d14ba))) (q (q (w 0x250c14b83e9009a 0xf0c06a80d901be 0x56458386cd0062 0x18b438688eb0e2e) (w 0x1c3c308863d0c9e 0x116c2bd80b308ba 0x1c3c0e0811b0196 0x20cc0e0411b8236)) (q (w 0x2cc22e83c3049e 0x32c3a58b070af6 0x1504042800e9067 0x4740e180590d66) (w 0x4bc095811f0242 0x29740e289ff0d9a 0x134258824d0832 0xc3414b884f0076))))) (q (q (q (q (w 0x282c06a80d901be 0x1c340ac81c101fa 0x18b431e88330e2e 0x1d2c3278611160e) (w 0xf0c2bd80b30236 0x117422d88eb0062 0x88c04340598196 0x269409382d706e6)) (q (w 0x5ec08dc7530562 0x54411f816902f2 0x1cea1b9c0d50512 0xdce1b984b18ae6) (w 0xdcc2a0c74b0381 0x1aaa1b9c03100b2 0x1c8c0e0863d8ade 0xdcc38786ab8e1a))) (q (q (w 0x24aa1b9c05911d6 0x92412585a30552 0x1aac12784b09067 0xc402c83730e96) (w 0xac2018c95311d6 0x192418b4059843a 0x1341b9c1630c16 0x2adc12684d303d6)) (q (w 0xa8c22e83c307d2 0x7ac1b944b18196 0x16b42eb838309a6 0xf0c1f2804b0546) (w 0xa5a025c0cb0f82 0x12c21b9c0d901be 0x16a2258c03101fa 0x12c402546ab8a5e)))) (q (q (q (w 0x73c11b40318062 0x16a457082c48097 0x213e49682c48963 0x5da475c52f0ab1) (w 0x250e11c892b839a 0xc5a4d2c29b16b9 0x168c324856d09a2 0x20cc12582490c16)) (q (w 0x1dba419c45d07c6 0x20cc577476f8ade 0xf0c5b282270196 0x236a018c9530062) (w 0x245c3d5826716ba 0x1cd412781590ae6 0x115c14d82a30f16 0x13dc27d85a70b52))) (q (q (w 0xc438e80310e06 0x260c2bb87968197 0x2bcc01089f69067 0x15b41178751067e) (w 0xf0c1f484f909f6 0x163c211883307a6 0xc427d871d09ea 0x3f4018871d12ce)) (q (w 0x27fe46d87aa9307 0x13ec27a8591057a 0x13412689670062 0xf0c4c1810107d2) (w 0x1e2a15ec0310e3a 0x13d42c78423050e 0x1cd45a784fb0dc6 0x1ecc38e8703057a))))))) (q (q (q (q (q (q (w 0x20ca065c0310196 0x84579428787a6 0xa1c1ec81110f32 0xcfc27a858f0846) (w 0x3f412787350ea2 0x8bc381871d15de 0xf0c27d80cb0ada 0x1c744b3803109f2)) (q (w 0x28aa065c9530062 0xc427c84fb0786 0x151c27040318196 0xa1e178832e8197) (w 0x5fc26383750071 0x74448d42bd860e 0x23321bac1ef067f 0x7f409f4547889e))) (q (q (w 0x1ef4408811a8ea3 0x295c0e1411b8512 0x204603589088f7b 0x2222419c527115d) (w 0xa0c3de486990d2 0x22be49688ea8f7b 0x1562360c04d0d81 0x87c40848cd838e)) (q (w 0x24260c284d69023 0x142457d49678a56 0x10dc22280169307 0x295e148870c941f) (w 0x176252fc1eb0b51 0xdfc2ac4ab98082 0x10450e4aef8abe 0x2bee2238a2495e7)))) (q (q (q (w 0x2d7a583c53d1295 0x13025a7c4350886 0xa9442742338466 0x2d761188250909f) (w 0x16da475c20511d5 0x131a5b3c14103fa 0x170a5b5c17f060e 0x12ec5b74b7b8b3a)) (q (w 0x108c1388293046e 0xe043604293844e 0xf0c1f487c10496 0x2df60c1824a8d83) (w 0x2dfe1ce82010ab9 0x2e06213841f1019 0x248a5c1c4b507b1 0x2e1e1258b8583ce))) (q (q (w 0xeac24b4b8995c6 0x4840944b8b828e 0x2e3e13a8b84971b 0x2b3a5c8c1cd1245) (w 0x2b1a567c311061e 0xc344684b938312 0x2e5e1d5855c972b 0x8ec50c802b07b1)) (q (w 0x2e6e04880ba9733 0x8e411d826f02ed 0x87c10c81c2973b 0x8e42e48874973f) (w 0xaa457f45c981c2 0x27ca57fc1cd04f2 0xa745b04ba1841e 0x14fc15c85b096c3))))) (q (q (q (q (w 0x2e96133812e9747 0x8f25d3c63f05f5 0x2c0a164c7eb0592 0x2ea612c87eb839a) (w 0xb6a5d5c2b105b5 0x1660a8884b00b2 0x2eb62d883970b65 0x13925d5c1591755)) (q (w 0x14fc4f84baf80ba 0x1e3c277878693e3 0x15b4113871c9763 0xa3c15789f09767) (w 0x8ac50c42818502 0x24ac3e342af8e96 0x38431e492b90c2 0x13ec27c8bb28c7b))) (q (q (w 0xf0c4f8c74b0382 0x254c22b863d1433 0x15bc36f463d8ae6 0x2ed60708a189767) (w 0x254c2c3844f16d2 0x1e5231ec5730c7a 0x1c325b4c79b09da 0x18f62b9863d176a)) (q (w 0xb825cac1831729 0x60c27142b7856e 0x1fee0a187fa85c3 0x16c25dac3b5016d) (w 0xe7c24a45b186e2 0x2ee62e9898c976f 0x2d3c25188b30fad 0x2e8c14247d793ce)))) (q (q (q (w 0x2eb42d841d983b2 0x16c62d2855c850b 0x276a4f3c2051319 0x20c1bb49db8a52) (w 0x146c17f844b0776 0x228e1ff88a28a37 0x25aa205c58b0815 0x54c58f496b86be)) (q (w 0x1d8e1748762963f 0x251a465c4ed1195 0xb9c526494785ca 0x9f6127827c949b) (w 0x2bc215ec0750579 0x93c08d4af185ce 0x260e27a89828237 0x2b3a582c4f51609))) (q (q (w 0x13dc4ed4acf85ce 0x20f60c2883c93b7 0x2a023a9c1510ea5 0x1443d4a81888e) (w 0x15e008805690f7 0x2a7249fc93f1565 0x1d2c3604a9d8ec6 0x29360218a4c8d83)) (q (w 0x46a408c14f1021 0x16e4540411b82a2 0x15e0a880569503 0x1562559c4ef16c5) (w 0xecc0074b4f83a2 0x14f41cd4b638772 0x273c29c4ba3890a 0x2eee090813c975b)))))) (q (q (q (q (q (w 0x2045dac0911769 0xc6e18d8ba2977b 0x282c126804d12f9 0x237c1e180df01fa) (w 0x10d423584a29747 0x28de1d98a36977f 0x2f063cf84eb0f51 0x44c22a879912f9)) (q (w 0x5244a980fd1416 0x2f0e1e180d901be 0x13245e181490fa1 0x1d545b44bc38c7a) (w 0x2f162b98a1896d3 0xa6c15187370e91 0x282c22783811746 0x2f0c5d88bc512a6))) (q (q (w 0x2da4264863d0786 0x13bc36f463d8062 0x13b438d4ba38dd2 0x13b43c74bc38e42) (w 0x15bc31e4bc58f12 0x2f1e23489ac8c7b 0x185a5e4c38315e1 0x1b4a5e5c1bd1682)) (q (w 0x1b4e586823d02e6 0x12525e6c3b70941 0x1fe405c4a8d951a 0x2cc60a98b30979f) (w 0x6f416389e70595 0x2f46048814093cf 0x10043eb4bd388ea 0x73c0e3855e8faf)))) (q (q (q (w 0x2f5e10581bc97ab 0xb32369c98d0da5 0x13025ebc2c717ae 0x6a44c64bd98042) (w 0xd3a4f3c9e717ae 0x1ac5a14bd78406 0x2f76114823897b7 0x2adc2928aeb1601)) (q (w 0x89607e822501fa 0x2f7e3868aeb8546 0x183a5f0c3cb1439 0x287430283cb1666) (w 0x1e640e6825902c6 0x27dc37b81e7003e 0x89c4018ae30496 0x1f5a5f1c0fd0e96))) (q (q (w 0x2e5453847d78b7e 0x2f9658b8a53172b 0x20225f3c0e90d65 0x2fa6264863d17c6) (w 0x2952446c0e91119 0xaa45f043b7876e 0x1d2c5318a5307ce 0x71c1664be181fa)) (q (w 0x2f925f5c26f047a 0xfaa5f2c45701fa 0x4041258bed809a 0x28d62008a3497df) (w 0x1caa5f8c149058d 0x18f45208bf38ae2 0x1d9a5efcbdf01fa 0x2c5c3b78bf58ae2))))) (q (q (q (q (w 0x1d2c31e8a1d009a 0xaa411380fd0496 0x35c06e80d515c6 0x1dbe5f48bdf0992) (w 0x3f45298bed17c1 0x1c4c0ac87d697c3 0x2f9438b47d78c7a 0x1dbe5ef876f0fae)) (q (w 0x7623ebc123002d 0x16e422381530ade 0x15c436b87750ece 0x2fa43b780d50c7a) (w 0x23c15c81fe83b3 0x2a9429f818f0432 0x240c3954aa5829e 0x2fbc089844f0292))) (q (q (w 0x287407e863d0f32 0x2b8c125829b03ce 0x1cfc3ba80fd044e 0x1dbc264863d0ae2) (w 0x7645f480d701ba 0x1dbe31e880903b3 0x116c5efc3c907cd 0x2a561e58a9497d3)) (q (w 0x2da5f6c20f0d59 0xe440094bf78116 0x18644c54bf986ce 0x2fee12787069317) (w 0xbe234cc6070d31 0xa6c31c4bfd8c86 0x18e607e8b01113a 0xfaa583c473160d)))) (q (q (q (w 0x18e607e8639089e 0x20325ffc2a70c2d 0x19c14b4c0183d6 0x295e14a8a569807) (w 0xb34163820b16c1 0x24044618688980b 0x3f41f348c3829e 0xeec4834c078792)) (q (w 0x10be561842e920f 0x2b0e294830f0fc5 0x14de2d381ef0a6d 0x1652604c5630566) (w 0x25b2605c3bb076a 0xa5a4b6c4f509ee 0x2e6a606c0dd01ae 0x3bc08d4b9b876a))) (q (q (w 0x1bbc39e8725181f 0x304e324860a9823 0xf862b383e109a9 0x305603780750d45) (w 0x2f66445817317b1 0x305e00f80210989 0x306639984ed0e71 0x306e39984eb0e61)) (q (w 0x30762498ac1085d 0x307e39c84ef0e61 0x1bca610c2a3058d 0x55c51b4c2382b2) (w 0x309e1d48556984b 0x2d5655b85a316a9 0x2c02614c1c71195 0x57450a4aed95da)))))))))) (q (q (q (q (w 0x227412284da9857 0x1bdc15f87d0985b 0x16941f54c2f95c6 0x3f4580889d1863) (w 0x2f1e2398bc6913b 0x23ba441c2231105 0x174430d4c338b32 0xa8c3854c35842a)) (q (w 0x160c15385aa986f 0x30ee1ff83ee9873 0x195c2b64c3d88de 0x1c744f187348caf) (w 0x209e41383d6987f 0x2f32620c50113c5 0x20b41254bcd88ea 0x31162dc89ba9887))) (q (q (w 0x1482512c4351449 0x83c2af45218ade 0x21b621a886c988f 0xb22624c4ed0ee1) (w 0x166a164c56b0456 0x18f438a428f851e 0x15c437c4c4b8e26 0x15c431e8694989b)) (q (w 0x314618c83ee989f 0x3142629c63d0df5 0x279262ac46d07fe 0x1be262bc3ff08da) (w 0x18f452a4c5398a6 0x11c457d4a559322 0x150a62cc5bf07fe 0x16b22a1cc5710ae)))) (w 0x42bc4590a5a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(22,7674638256168252850309),(23,118761216065669),(24,6980034645),(25,108313439240333),(37,490925348289396781),(41,15503270023),(42,37783101295547711215902773),(43,67102504278602267642634375),(44,9445602263833815359650),(48,7305698876042572267655),(73,743153319124181090),(74,549493036447842323),(88,38387564232378275183771710),(89,563017029469773901),(99,155037179535383),(101,1144041312301203622),(105,14429888659),(123,1842020080779714564),(141,869294245227544724),(145,122060556427411),(153,62870046276205269243494536),(176,32040223829836485148057604),(177,1324114368627269638),(178,123706870472837),(179,218259904036963),(186,1315079681447600132),(187,1315106069726666756),(192,131401304367238),(195,572019281995743291),(197,14351972260597132320786),(198,257522661737749244834262409248),(201,14647264289761727758386),(202,126455515504774),(204,101716705206406),(205,756665217786380336),(206,121502545084448),(218,1806001728584532012),(220,139104060448961),(222,14905541226988472623148),(224,477429394961874964),(225,102266259734690),(234,113260906021007),(235,9445800424966601416864),(236,1139537711398051893),(244,3355828239),(249,563017031214440493),(250,68726724984891),(251,139654017630414),(253,140203236507823),(254,16040902799),(260,152464114477142015958780054190553332850734),(274,127002116546622),(281,31435797993673398306627605),(289,15089914069593136472110),(298,7084396500551491420308),(303,32040297616812779986280454),(306,12752224443),(318,77077322904560024413290656),(319,106115557081250),(320,9408979015304142626978),(321,103915996954786),(322,1153061707775983790),(323,114362497957957),(327,9445872506202152771757),(329,4612140935321771057205),(331,1842008532686258180),(335,554003234286264358),(343,247613700556247612757293187076),(344,106115691282594),(345,69825297276990),(347,140200551743650),(350,1135033011521355909),(352,1013431426019229760),(356,247613699965983328697571246086),(359,4685981958661636603942),(360,46732801130504),(362,1315079681447600149),(367,9445881489759759958176),(368,130857387474983),(369,80273342496835),(373,216060880781411),(374,887298196832829572),(375,896305396087570564),(378,382851053470777349),(380,1459212463857246212),(381,1459221259950268420),(389,1026937276964839556),(393,1468229559387799623),(394,1468220762757849094),(395,1468229558850871302),(397,140203236384913),(415,32947139582506186584784942),(416,15053020595190753755202),(418,923326993851793540),(420,6308945958),(421,932334193106534532),(423,53330676531248),(424,986377388634980484),(425,6308945990),(426,119860593524899),(440,131407076245678),(441,1842018981268070406),(442,274855635860936928313903366196),(461,1071978770998018193),(471,1513271053555212304),(475,68010121088617062100770900),(486,13503584177088541343783),(496,4058752127208572772435),(507,122060287959175),(517,1837537925454864445),(535,307041169708493863709275947074),(560,17614238573116594006839822205619388460),(562,311992929939422362203222278210),(598,213861857525859),(600,7423676388582859890083266424193084),(633,563003284902903825),(638,454899300049502253),(639,4169432579004298559535),(649,13429788193594314358828),(650,33853944789819434383802372),(651,13429788193594314162220),(652,13429788191944442740780),(653,139103590523025),(655,138554371768492),(656,139104127385772),(657,1639378441399312433),(667,906210496653181138927253831743),(668,13503584176538181550126),(669,140202229817479),(672,58279955439636),(673,1153045214095073300),(674,139654017433774),(675,140200484135007),(679,4169464113549619372064),(681,56631627399206),(706,15053110685878018850874),(714,119860593524904),(716,468429893160902701),(728,38387564205351728073662512),(739,1751936540138848260),(740,2028451431028251208374657097023494),(741,1769950938648330244),(742,1787965337157812228),(743,1143983582974156901),(744,1751958533056086060),(745,1823994134176776196),(746,2535563670948496279326200072478766),(747,69825297104934),(748,2435051291319650533380),(750,3252489),(751,3318025),(752,3350793),(754,3318029),(755,3318031),(756,3350799),(757,25389877416323669033009156),(758,3318037),(760,3318043),(761,3350811),(763,3318049),(765,3219749),(766,3252517),(768,3350821),(769,3186983),(771,3252519),(772,3285287),(774,3350823),(775,1769972931565568044),(776,14352044320389790793794),(777,1783483730447679532),(778,14499618272979467206722),(779,1819512527466643500),(780,1842030525603495980),(785,3350833),(787,3219773),(791,3350845),(796,9445881440825787473990),(797,57181517570055),(798,16979255381),(799,3252549),(800,3318085),(803,3252551),(804,3318087),(806,14794766178158820032578),(807,14942340130748496445506),(808,14610298737421724516418),(809,14942268070955837972498),(810,14647120165776485146642),(811,990388907281769675807300927506),(812,14462814842529937571886),(813,468430992672546863),(815,3318097),(816,224307217989731),(817,15052948535398095282194),(818,60480052568102),(819,56631627014151),(820,4169432579004164341805),(823,508967238012477517),(824,3318109),(829,3318111),(830,80273342496875),(832,3187055),(833,3219821),(834,3252585),(835,6494042131851214160008),(836,92368775725188),(838,1026900988382969956),(839,3285357),(842,954843394345042004),(844,3006759),(845,864771401797632064),(846,1134987379439861884),(848,1143994578694602878),(849,80273342496880),(850,963850593599782998),(851,1035908187637710950),(852,1008926177124515936),(853,572024230469156911),(857,810728206269186100),(864,30830818516475327010717700),(869,572019281996062790),(873,8194355953691415560143200380420102),(874,59380540940324),(878,68726255427661),(882,8302034753247149424800),(883,307042076661112988414421516332),(885,563012082607079492),(891,4026966036),(898,508963938873499696),(904,17282012711237326575327518455906025508),(911,62126769553425),(916,1035926878865449012),(923,1148557008301703358),(928,562985691710447648),(930,125356406022196),(932,139653278580841),(933,67),(934,138553766936681),(935,125358553505876),(936,8818579617206003564698),(937,58337607600934473249865883),(938,15435898981),(939,140204712845505),(941,1747442840008957956),(943,4612172464368527310884),(945,32039670540121858879045636),(951,139103724535895),(959,441403896880578610),(966,572025878461669447),(972,5838544903),(977,62126769430560),(982,9445746396616225063057),(984,9445746397716004733073),(986,1841981044291584004),(990,1148517422460141730),(991,69827377741886),(992,51682885672982),(993,563007134804353069),(994,46733271146546),(995,5704745013),(996,1148536666665377990),(997,46732801212438),(998,30225580658762184805892100),(999,1324114369768120326),(1000,5838733332),(1001,68725584339004),(1002,8254898198),(1003,999920077381402771),(1004,51682885394454),(1005,4161183766),(1006,4612194982366663966756),(1007,314470321470415540720478142508),(1008,1134995625105686592),(1009,495453140528439366),(1010,12950091770787864870978),(1011,1148541614803321025),(1012,508967237945262128),(1013,37480611406061045989883941),(1014,15503909030),(1015,127008090284182),(1016,69827377872990),(1017,17614238573116593933007782423428120580),(1018,69826371108947),(1019,47834460618772),(1020,869296994543485073),(1021,105014165512252),(1022,69827176415297),(1023,69827377741889),(1024,869296994543542434),(1025,3557064724),(1026,990910679573176468),(1027,6494015112451868573746),(1028,16979230772),(1029,572019281995890736),(1030,262470492037476332793191841836),(1031,968383332164452484),(1032,95119098388615),(1033,572019281996005438),(1034,118761685434503),(1035,118761551667347),(1036,69825498669118),(1037,46733808001044),(1038,8523287566048020906046),(1039,69825498636353),(1040,118761551667348),(1041,963839047049715798),(1042,69823350849574),(1043,414377898989232148),(1044,13540387581146570522690),(1045,2271904730338006202848682145497134),(1046,218257487486980),(1047,32038674276312695781498884),(1048,4026966052),(1049,4686026999605779816518),(1050,563012080190726176),(1051,572010484829143110),(1052,16980336855),(1053,69823350833184),(1054,57181517258799),(1055,4161183782),(1056,69827377856604),(1057,69823350874150),(1058,69827377725500),(1059,53332622934081),(1060,38388007008284184993579068),(1061,1153027619828400290),(1062,508960090515308561),(1063,572024227247915055),(1064,68725181521973),(1065,414377898519330836),(1066,563000536660975669),(1067,572019281593229374),(1068,563017029805252677),(1069,68726054076475),(1070,3914970574576034927205941131452465),(1071,990895284665188492),(1072,5704687652),(1073,67623992074260),(1074,7084360464604760604757),(1075,563009333223923732),(1076,37783101313563761207640132),(1077,869298644079460514),(1078,139103322226907),(1079,17114562779),(1080,382843355278901268),(1081,936845489248239752),(1082,46732801359908),(1083,4685968437415044956180),(1084,8707709976289488437393),(1085,161635055099923),(1086,69825297104947),(1087,999903581619536019),(1088,7121298997547969544253),(1089,7121298999747529744529),(1090,3557081110),(1091,4612235519711716900941),(1092,563017031214735452),(1093,29139205685253),(1094,990909028627644563),(1095,1144031964371361887),(1096,140203706269883),(1097,990912327162527892),(1098,563017031214342189),(1099,1013430876867526816),(1100,123314603042287727034376258),(1101,495453140528291910),(1102,572014334193623110),(1103,572024230469492830),(1104,8302034753247149031505),(1105,127008694296791),(1106,17114603713),(1107,55617266090229096470249509),(1108,7822234720708013883476),(1109,69826371133531),(1110,68726725238869),(1111,4686022496006420889647),(1112,9445746396616225038496),(1113,9445872500154570481824),(1114,9445746394417134698656),(1115,9445746396066469306528),(1116,563017031214735420),(1117,15502729255),(1118,563017030409134125),(1119,1035944471051493460),(1120,9408852906269715513494),(1121,936845490791792785),(1122,495453140528439334),(1123,1040450275138142343),(1124,1148541614534877334),(1125,572019282331623472),(1126,4169459615997977010213),(1127,563007134804648013),(1128,127006881923183),(1129,8275537589216073184804686313168962),(1130,9445881505701738938530),(1131,4169459613798752714829),(1132,1008905279020638229),(1133,62129588469808),(1134,563007134804615245),(1135,5838979091),(1136,507923),(1137,17593662578695),(1138,123314529255310332684501058),(1139,53332421550148),(1140,572010485097603104),(1141,4685981960860726730799),(1142,47833453936662),(1143,37480611392548597437677612),(1144,8191210140627239051399),(1145,140202229817551),(1146,572019282063188035),(1147,68725181653069),(1148,981897982156210240),(1149,7674638256168252801157),(1150,8523227183),(1151,7674638256168252833925),(1152,936845490254913669),(1153,1148557008100139198),(1154,1153061705292939440),(1155,8043721765227246788741),(1156,495453140528414767),(1157,508960090381459488),(1158,76775201828339497806086180),(1159,62129588469840),(1160,123314344747336099095494722),(1161,16979230787),(1162,563003285440167968),(1163,16912310332),(1164,572025879736918076),(1165,32038895677780574549164076),(1166,309522188201296226113074610220),(1167,37783101295547713162223652),(1168,17614096554156082120664081284723015724),(1169,38085074315869460290191404),(1170,8389484636),(1171,14497276039),(1172,68725651243067),(1173,1315106072478261252),(1174,69827176046639),(1175,77380661294707545201705110),(1176,69825296998447),(1177,307042983687519092713074475052),(1178,277330608654923736974124138512),(1179,127008492945623),(1180,454892702778163205),(1181,3099395315889445421062),(1182,122060220833942),(1183,18777455061154226417482989511427604516),(1184,3288719382),(1185,88255274419400942188396548),(1186,68725651152941),(1187,3689691126247949647876),(1188,68725651284027),(1189,1148557009174143198),(1190,1004420927289540672),(1191,468430992672219143),(1192,468430992873758767),(1193,6308946005),(1194,262473817100029646078455365636),(1195,3837386691975785865248),(1196,5435883867156147364742822828769284),(1197,1135029716073300092),(1198,486445941273698372),(1199,468429892825489444),(1200,20605184100368234123130393486312914948),(1201,8523702366),(1202,69825297129531),(1203,508963939410526255),(1204,1157494381789184064),(1205,418872699906048006),(1206,7181500496),(1207,15973802199),(1208,5839044627),(1209,572024229395554336),(1210,1026940575633997924),(1211,572025876515348512),(1212,4612172464368527114300),(1213,127008023158934),(1214,3763487110841554223108),(1215,972895727079120967),(1216,572024229395554366),(1217,309519165997544756919495245870),(1218,69826370846779),(1219,8043748802220791185540),(1220,69827176546369),(1221,277332120402588641210264829996),(1222,14905446628856040955950),(1223,571992890025566240),(1224,981902380337037398),(1225,50583642480708),(1226,127008492937429),(1227,1040450275608494216),(1228,53332488609824),(1229,122408425186410819356295234),(1230,119688342092277903713206338),(1231,1004420928631717972),(1232,7423673909982550660257605573017646),(1233,563003286044188704),(1234,7121289990347640266801),(1235,81919992356949),(1236,37783101295547713162223684),(1237,869295895300309140),(1238,119860593524848),(1239,68726725247067),(1240,4094124070),(1241,986391683225780364),(1242,14497276111),(1243,127006881939590),(1244,8412688191693260423366),(1245,1153061707776245966),(1246,972890232742617221),(1247,2576128492272047038839695990079494),(1248,38388006967750141496008737),(1249,8117490733720645304465),(1250,6493974569610130817159),(1251,1842000837849948164),(1252,114905475416096),(1253,3837386693622905561120),(1254,549493036985049138),(1255,1652879341253935148),(1256,2271899776764091374508365482336317),(1257,56629211316271),(1258,56628204453895),(1259,2150190453584585924434242635448324),(1260,807170154911494033511581073447),(1261,279808000370424893023302664236),(1262,292766964148076561),(1263,1148538315999994054),(1264,55531511914501),(1265,563017030878896181),(1266,9445746397715736682656),(1267,122106193763037305243082784),(1268,4685981960860727042128),(1269,572025879736934494),(1270,15302197353),(1271,95669055668379),(1272,810695767387422740),(1273,4169450606599229276177),(1274,108864805601361),(1275,5838635016),(1276,11275149415),(1277,15436415081),(1278,572019281391935567),(1279,7181500464),(1280,69827377856572),(1281,508966138433806372),(1282,563000535318634528),(1283,69827377872958),(1284,52232909922324),(1285,5839142982),(1286,53330676203540),(1287,123709890871443),(1288,120960776315013),(1289,1013431976714756241),(1290,8302034753247350358161),(1291,17114652879),(1292,98961885667348),(1293,7231862348606625349765),(1294,30830043577577798159613956),(1295,129757741752484),(1296,1076417492459208774),(1297,9445881507353825247377),(1298,9445872500154973249752),(1299,62128917299217),(1300,118210788769887),(1301,67076786634805),(1302,15101255815),(1303,8302034753247350726816),(1304,572025879736934462),(1305,8302025731202339782804),(1306,1031448024491663508),(1307,1013430876934627488),(1308,69823350931504),(1309,1013431976714764496),(1310,1013431976446263501),(1311,69823350849558),(1312,69823350874134),(1313,69824827367477),(1314,123709958086810),(1315,7674768869354546274440),(1316,129757741613093),(1317,563003285440184388),(1318,3689691127350883926025),(1319,69826371108929),(1320,563003284097843253),(1321,51682885287958),(1322,9335034403677772824780),(1323,139100905013300),(1324,139654017433777),(1325,47834460635158),(1326,314468809833471633322033012780),(1327,572024227046481959),(1328,123709689569415),(1329,6308945982),(1330,121510330744944),(1331,563017029805056045),(1332,15053110685878018891834),(1333,563000534513369133),(1334,47834259144711),(1335,18777495598732707710884520403124232238),(1336,572017632124526614),(1337,5838880806),(1338,2150158273189152981948456065581074),(1339,1004372544080191591),(1340,572025879535558743),(1341,563003285574426644),(1342,9408974507858170740926),(1343,15503532167),(1344,9408979012005271961748),(1345,508960089911697440),(1346,118760544960593),(1347,3099395315890183536646),(1348,9445746396616225054880),(1349,572010485164728385),(1350,4685909895568966672416),(1351,114905475432480),(1352,122609573044256),(1353,53330676514864),(1354,6308945939),(1355,572010485164728400),(1356,311992929976338370547801489474),(1357,4169432590551519699012),(1358,20771337617170997999964174930765987844),(1359,5838782483),(1360,563017029335531597),(1361,563012082741321764),(1362,631425893117021212385293271185),(1363,53332421533776),(1364,508963937866604583),(1365,20605326119329653072614739004164243522),(1366,14757823148216879308818),(1367,1135006070466060309),(1368,35738154803217),(1369,55617266090229096805867612),(1370,69826371084375),(1371,69826370846742),(1372,2435145868011806728196),(1373,2576128491667288936085707345477676),(1374,46733271195701),(1375,1013429776952729733),(1376,53332622811168),(1377,4169432591651232735311),(1378,117662039179350),(1379,262463237744553761983627837444),(1380,1747451633954234372),(1381,855786744276238478),(1382,572017631654699070),(1383,262474421489161483201370275844),(1384,495453140527923222),(1385,69825901010991),(1386,46733808074805),(1387,262472305979671137239970709570),(1388,247607957346947703477347958790),(1389,2576175536713549185944262510354485),(1390,4686022496006420889679),(1391,119687567288493311217205314),(1392,13503521126143398363185),(1393,5838979125),(1394,8707894617271704395796),(1395,563003285440184340),(1396,499956188252192790),(1397,127002116546625),(1398,572013783363862550),(1399,508966138500735024),(1400,32040297760945562395926534),(1401,30830043577577798159638532),(1402,5839044646),(1403,4612176961917619044372),(1404,4169459613797343174701),(1405,1153060607929073880),(1406,572018181947047958),(1407,314474250589892651970080489509),(1408,5839044670),(1409,37480611406061045989883948),(1410,279807395833728110513388732462),(1411,1148557008704381135),(1412,53332488618001),(1413,53332488618049),(1414,454899300049461268),(1415,1157565304919687264),(1416,17614360195764928003663795611616059396),(1417,2150190453584585937947240675246101),(1418,32038969451239472898433028),(1419,69825498636358),(1420,2150158270771006118239077111218180),(1421,68723436593188),(1422,572024229798355023),(1423,123709488275664),(1424,68725584339012),(1425,1643872141999194156),(1426,69826370871355),(1427,15089936610131060293671),(1428,8302034753247283642528),(1429,1013429776953229424),(1430,68726725025851),(1431,53881573187643),(1432,1013431976714739857),(1433,7181320242),(1434,68726725271643),(1435,508966138500735047),(1436,1010196855158174857030877593632),(1437,68726724976693),(1438,18777495616067495222851165422361100332),(1439,123315119627687931564097602),(1440,572019281391763503),(1441,7305658333200229924999),(1442,69825297096763),(1443,1324114368627269655),(1444,21104030014093391959346481739516624959),(1445,2150158270771006118243477641109550),(1446,1216014784571498502),(1447,4169459613796068098093),(1448,68726725247027),(1449,108307734503444),(1450,38387453497865688186150934),(1451,16912310364),(1452,32040223973969267557703684),(1453,32040223973969267557703701),(1454,12886417461),(1455,981897982156111924),(1456,1819512527936544812),(1457,123709689569413),(1458,47834259169287),(1459,9408875427564709216406),(1460,15436906601),(1461,129757741392005),(1462,1035947774888738918),(1463,563009333223759925),(1464,10805444672),(1465,468430992873914404),(1466,98963563388949),(1467,67623992074276),(1468,1026919677798555669),(1469,141304157175935),(1470,11207589910),(1471,941349636483694696),(1472,2535563671855448907461402672087084),(1473,3726688205987186515988),(1474,38085074315869460290175015),(1475,311992928795602618697516417046),(1476,2555846079644937008643969332379670),(1477,62128917282833),(1478,990912325283381388),(1479,311998672742776795077575876647),(1480,38085074315869460290191397),(1481,2150190453584585906418744278794244),(1482,69820151979125755559075862),(1483,4169459613798484017169),(1484,2028451434957260068077355105665030),(1485,932341890627543176),(1486,88255274473445787856699396),(1487,837766848812695697),(1488,4169450606599229415441),(1489,15302156393),(1490,990879888884990013),(1491,1787984032748314628),(1492,37480611406062145702838309),(1493,77379554359467531004379298),(1494,311994441502579288907440308268),(1495,127006881800327),(1496,125359358812256),(1497,16979877988),(1498,932333093527847048),(1499,508960090515693600),(1500,2150098845719558045365482201071620),(1501,999919526551486614),(1502,932340241360101512),(1503,9445872500154771898528),(1504,1144040764491153513),(1505,126455917649972),(1506,126458870440032),(1507,1148541615004549232),(1508,33551602663466231138934790),(1509,1000293939306801620495058288684),(1510,8302025743848468381841),(1511,515041393876433066745964642444),(1512,8191286718314249896081),(1513,8301967182756507205777),(1514,508963937866588197),(1515,436884902143975441),(1516,3837377684773577949189),(1517,7305671852795540676743),(1518,32989308690452),(1519,51683154124822),(1520,572013234078015492),(1521,56080931921940),(1522,127002116628567),(1523,7859123705255805616180),(1524,69825095983126),(1525,292763115857379348),(1526,756683909819277361),(1527,51682885386247),(1528,53330676531260),(1529,139101106503744),(1530,139103254085716),(1531,7674566190327542120583),(1532,1076480171736342663),(1533,106115288703088),(1534,1837514832556367876),(1535,14905541226988338266156),(1536,2251609936497372893390938084573223),(1537,15089733899766565249030),(1538,14905478176593689411616),(1539,6308978775),(1540,110621398472192531379150926),(1541,119860794556561),(1542,1842008535035191302),(1543,959372835650085026),(1544,9371905349082270924852),(1545,2679079),(1546,92918531563632),(1547,486445941138726917),(1548,126456722956352),(1549,1035953271506542656),(1550,2515281263461055152098503842873376),(1551,125357211328576),(1552,69823350931488),(1553,123706333732928),(1554,1013430876934627473),(1555,4169459615997977272337),(1556,4685981960860659458085),(1557,1013431976714764433),(1558,4058752127208035762239),(1559,47833118318612),(1560,4685972942114318180374),(1561,2515281265576933626857288125284398),(1562,33853833920188962826453008),(1563,139649251549247),(1564,8523595835),(1565,123709958054086),(1566,140202833797318),(1567,7084360440965059412075),(1568,1067421839351357493),(1569,1787965339305558020),(1570,9408979014756534567118),(1571,4169450606598088564753),(1572,116555279818836),(1573,1139528367697461300),(1574,16979918932),(1575,1139490979067232343),(1576,122060287959247),(1577,139102583947432),(1578,15101255887),(1579,1153045214095073440),(1580,139103322169537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719986,get4 s2719986 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719986 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43a62dc43910dd 0x2bd200ec113003a 0x12fa188c1890622 0x2524309417182e2) (w 0x11bc39b4af5940a 0x45401f89548e6f 0xd0262ec9e1021e 0x843b14c5f883a)) (q (w 0x4541ed83d7007e 0x10c26c4c61821e 0x199e33381130082 0x80e10182051269) (w 0x2b1a631c9410595 0x74089822d0082 0x23846318249049a 0x319e17783ee98cb))) (q (q (w 0x163a634c5790d29 0x27b248ec597123a 0xc43964c6b85fe 0x21b6235886c98db) (w 0x260a46bc3a511ad 0x155a637c57f0afa 0x113c3f84c7193b6 0x159462084c698e7)) (q (w 0x9c411e823902da 0x2fd631e8bf49883 0x139263ac271046d 0x31e618e8c7782d6) (w 0x11e45af4c7b8db2 0x15c46254c7d88fe 0x31fe21b83549897 0x71c18a86470c25)))) (q (q (q (w 0x320650188cb166e 0x1a22641c16b09cd 0x3216008800d002a 0x31fa51ec3bd1479) (w 0xd8c56b4c7f888a 0x1f963f2845e990f 0x320a4a5c46f1295 0x10642cb4c83863a)) (q (w 0x322617884bb07ba 0x16da517c445145d 0xf5a645c1410732 0x323e06d8c8d878e) (w 0xd52648c62f04f1 0x129c219843d0766 0x10f44584c938946 0x11cc23483551163))) (q (q (w 0x1b32649c5bd1926 0x18741084c958ae6 0x155c0f28c978c1e 0x3266281826d0abe) (w 0x26fa64dc2a71309 0x8424dfc6e30da2 0x15740a48c9d828e 0x183c1cf89570c3a)) (q (w 0x1b446408507160a 0x196c2c185810dc6 0x158426a804d1026 0x13b416785270b4e) (w 0x540088c4f1766 0x1344df42cf801a 0x2ecc36588d7118a 0x313c3778527059e))))) (q (q (q (q (w 0x13b40088015001a 0x18541b98a08859f 0xe0418a86450c96 0x1f8c46b88c5009a) (w 0x26fe5d986e30da2 0x52464fc7570d9d 0x27664ec84d69943 0x191c4ec84ab1765)) (q (w 0x2a0c37186d10ca2 0x26fc6508495073e 0x313c27686a5059e 0x106c00680150022) (w 0x328427689bf0926 0x3462786a5059e 0x32524dfc011002a 0x2af44ed4bb381c2))) (q (q (w 0x193c2958beb131a 0x327c37186d10a52 0x318420d85730d66 0x2a0c4df85291766) (w 0x1a9437182cf1942 0x4400a800d189e 0xb3c63d86e0859f 0x3462785710dae)) (q (w 0x26aa167c011002a 0x3540b486c9049e 0x109430c8bfc9357 0xa42cb81f50846) (w 0xb344bc81e10416 0x26ac34d814917e2 0x5400684ef0dc6 0xb3c37685030022)))) (q (q (q (w 0x26ae0a487a283eb 0x93c2fc869b0ba2 0x163c36481750afe 0x108c06f891f039a) (w 0x99c11f85790dae 0x1b8c0b486cd03ea 0x5400684ef01aa 0xb3c37685030022)) (q (w 0x26fe56f83e683eb 0x190c31f86d901ee 0x159c1ee82f907fa 0x12fc20c842505e2) (w 0x1b8c368875f098a 0x4400a800d0d2a 0x18fc07d89be81ef 0x25ac1fe82f90db2))) (q (q (w 0x165c6448563084a 0x3dc11a89791172 0x38406e80d70d2a 0x1b44277850303ea) (w 0x3416786ed0dc6 0x3de06a8011002a 0x1a520fac41d135d 0x3400a80e10aea)) (q (w 0x15dc36649af8022 0x3de07b86df135e 0x26be2b2858b0471 0x219c280816915c9) (w 0x1b7c2ba86d70846 0x26fe16786ed01ee 0x305c5d080f50bb1 0x5240878115007e)))))) (q (q (q (q (q (w 0x26fc27785030da2 0x2b9616786ed01ee 0x645d9c2230341 0x340b5816917fb) (w 0x1b3c6428011002a 0x43a63dc06315ca 0x3dc07a8c7b028e 0x322607b80f50222)) (q (w 0x4440a3806317f9 0x440068015021e 0x23925fec16b02d2 0x2e2c24a8557083a) (w 0xa5c63d83ab09e6 0x1b8c368803f0216 0x2b943678c8917fa 0xb3c3768503190a))) (q (q (w 0x42e07b89bf09de 0x51c00c80771765 0x5ac0b4810b022a 0x4400a800d01ee) (w 0x42e57286cf190a 0x93c35982271271 0x6403b8223033e 0x42c60b8115028e)) (q (w 0x140c6428ae50d9e 0x1bb407b89bf09de 0x440068015059e 0x22d207bc16b02d2) (w 0x93c344410b82b2 0xc7461e8544859f 0x1b3e62a81bb1906 0x2e8a472c4330945)))) (q (q (q (w 0x28bc1aa49bf8aee 0xffc4378153146e 0x15ec20c86ef08de 0x1a3428188b90b2e) (w 0x3407b86db0aee 0xb32572c011002a 0x2b1a5d1c20f028a 0x1e8c07c80f5182e)) (q (w 0x1b8c368810f022a 0x157c1ce88969767 0x1b6c5d981430586 0x1064139826b01ee) (w 0x5434d850310ce 0xd525d9c011001a 0x1bbc5178c7f10de 0xf4c42083ff136a))) (q (q (w 0x1b825fec15308e2 0x2ff44ae86cf8d9e 0x2ecc28180f70db6 0x4400680150d1a) (w 0x117c4f586ce9767 0x1bbc56e86150cea 0x219c2c5841f114a 0x1b440b4823f01aa)) (q (w 0x140c13383df0dc6 0x54006868d119e 0x3dc36d8bb30022 0x3400a8bb3059e) (w 0x1b5c57285770022 0x5a42b986ec82d3 0x13b43f686e082d3 0x15e40b4458b82d6))))) (q (q (q (q (w 0x19c421441698b16 0x15ec15188488d9f 0x233e0188c689093 0x340b486d9137e) (w 0xd520b4c011002a 0x11045e9812f0106 0x35434a8c5b02a6 0x1bdc3e386ef0536)) (q (w 0xf7c0838a4315c6 0x4462786ed04e2 0x2e8c00c800d002a 0x6fc0db829904e2) (w 0x1acc62786ed0d36 0x4400a800d02d2 0x31da0dbc0f70db6 0x5ac27686e10196))) (q (q (w 0x15d436f40cb8376 0x1bb4377857b1172 0x313c06580310d2a 0x5ae0088015001a) (w 0x2f8455d85a5110d 0x2b8c5f182a901ba 0x1bbc2bd86e30da2 0x32c0b5826d04ea)) (q (w 0x313c37681690d66 0x6fe00680150022 0x2aec49688a10fd1 0x149c4f58887089e) (w 0x9b40af8441037e 0xc434a816b04ea 0x1b44377857b0196 0x1acc07b86db0dc6)))) (q (q (q (w 0x3462786ed02d2 0x32e0db8011002a 0x5ae0ac84011925 0x32c0db80f70db6) (w 0x6de0708be28197 0x32c36b803109da 0x3400881690d66 0x31e435240cb802a)) (q (w 0x4400a800d0196 0x16d42a18370837f 0x16f423781bb056a 0x32c35280f70db6) (w 0x3840088015001a 0x440b486b3037e 0x620ddc015001a 0x50c0ae82cb041e))) (q (q (w 0x1bb439b8a810536 0x3c437b826704e2 0x1b5c0dd869b01c2 0x32c35281690d66) (w 0x1b6c0088015001a 0x110461541bb81ee 0xfec2378ba30032 0x1a6c13880f70db6)) (q (w 0x1a940dd85710dda 0x440b486b30196 0x6ea0dfc015001a 0x3dc36d81bf02d6) (w 0x6ee56e8ada82d7 0x1b8c36885031112 0x1a942c581690d66 0x4400a800d0196))))))) (q (q (q (q (q (q (w 0x6fe0b586ef0af6 0x1b8c368858d0375 0x1a942c581690d66 0x4400a800d0196) (w 0x6ee0b586ef0af6 0x3e412580410221 0xf6c1e3802b0f9a 0x3840df81bb07ae)) (q (w 0x89c36887c710c2 0x1acc377857b112a 0x54006816b02d2 0x265437041698022) (w 0x1a3428185570a4e 0x2c7c1ce84710aea 0x3dc36d81690d2a 0x32c352858b0dde))) (q (q (w 0x5ac0088015001a 0x5a462c86ec82d3 0x32c35280f70db6 0x6ee0088015001a) (w 0xefc0ab8447112d 0x1b6c38f8019037f 0x32c352869b01ee 0x4400a800d0376)) (q (w 0x1a6c15181690dda 0x440b586ef0376 0x1a9a006c015001a 0x1494293818309ce) (w 0xfe40798ab7049a 0x30ea008c00d05de 0x32e238800d05de 0xd4406581490d51)))) (q (q (q (w 0x3de00683450696 0x30f20b4c48307f1 0xcb20b5c00d05de 0x31920ddc3ef1522) (w 0x5a214cc2e30cfa 0xbbc14c835581e6 0x3407b82cb0416 0x5ac2c38a7c8533)) (q (w 0xa64241829b0576 0xa661fe869482d7 0xdc60b585730d39 0x3dc2b887cb0d29) (w 0xdc4359816b0d3a 0x13b427286a682d7 0x5aa1b8c00d05de 0x34177816901e6))) (q (q (w 0x16b42a786a882d7 0x3cc1fc844f08e2 0xa8c165820b18ca 0xbbc1a882e30cfa) (w 0x3dc00683450696 0xf5207bc16b0d42 0x19241b089d90ace 0x1fa40e5861714ba)) (q (w 0x13b415482a70aae 0x37c2e9416b8a4e 0x7e42a2454381b2 0x16742a7c4e509be) (w 0x162e00682ef0696 0xffc34e8c7307dd 0x23e417785b598b2 0xd141a8834b01ee))))) (q (q (q (q (w 0x162c3538527001a 0x1b6e2bd88888da3 0x1a7434686df8846 0x15e42b985770d2a) (w 0xd2c1a886d10d52 0x2972368c00d068a 0x1fc44438b1d08a6 0xb8c33e857b112a)) (q (w 0x13b436886b30a4e 0x2762371c58b0d4e 0x2c744ce86ef8c8e 0xf7c171867d113e) (w 0x1f362c586a70a4e 0x8ec1ec84bb1901 0x1f342b2856304c2 0x235c070865b009a))) (q (q (w 0x1a5425586650d96 0x1a742b785710d1a 0xf7c33e84ed0dc6 0x1acc2c586a70a4e) (w 0x1bbc32846d18da2 0x1b442da86a88dc7 0xd2c07b88f905de 0x149c006834506a2)) (q (w 0x25d22c5c58b0d4e 0x422dac4ef0aee 0x175a008c58b089e 0x175e29284e70306) (w 0x4440985ad0d4e 0x46006858b05de 0x6ea2c5c54f0d4d 0xfd4079811300c6)))) (q (q (q (w 0x4424186a08377 0x1f6c5358b868da3 0x1aca3e6c2270f8e 0x19f421187cd0aee) (w 0x23e43ab869d01e6 0xd141a8834b01ee 0x3417786d107f2 0xfbc14c80110d42)) (q (w 0xa6600682ef0da2 0x23e414c88a50d51 0xd141a8834b01ee 0xa6600886a1001a) (w 0x99c35982cf047d 0x165c0b6823501aa 0x1a54211891f10ce 0x1d5c34e850307fa))) (q (q (w 0x3dc47c80cb0d52 0xfbc1a283510696 0x1a8400682ef0da2 0xa6434684ef0022) (w 0x32e04081268023 0x51c19780630229 0x84214cc0190782 0x794307861d185e)) (q (w 0xe742ab855f0f86 0xa6404b8077065e 0x1a2417782ed0cfa 0x140c2778b3b0d52) (w 0x444c88c4f0d3a 0x341a883450696 0xb3e22a880c8533 0x125420e8207041a)))))) (q (q (q (q (q (w 0xeac5c584f30abe 0x107416746d1828e 0x12540f282cf884a 0x1f362ab855f092e) (w 0x1dc17782ed13e9 0x140c59d86d10032 0x26442778c4f0d3a 0xd4433e82e30022)) (q (w 0x1a2400683450696 0x157c3e187cc8033 0x2cec171867d0032 0x313c34e850309de) (w 0xd141a580111322 0x2dda00cc00d06a2 0x1f0e44a827502de 0x123c2b48c99046d))) (q (q (w 0x1f0c281875f097e 0x122c08483e68f9b 0x22e42cb8563135e 0x8d414c48a18a06) (w 0x5243e688a112eb 0x140c59d86d10032 0x1aa462784ef0d3a 0x2644171867d0802)) (q (w 0xd141a583510022 0xbb45424019801a 0x162a171c00d05de 0x1a8417185570a4e) (w 0x34177834b114a 0x140c13888f90532 0x341a883450696 0x218c45c429989de)))) (q (q (q (w 0x15c434e80d50532 0x15d4346801907ba 0x165a00cc00d05da 0x140c220875f12ea) (w 0x15c4346869d09de 0x6600c84190aea 0xdc40c1822714e5 0x644c886950062)) (q (w 0xd2c1a283510022 0x16d44674019801a 0xd2c1a880111322 0x64359800d068a) (w 0x794161891c8023 0x16242ab855f128a 0xa6623683f68033 0xfa2171c46707ed))) (q (q (w 0x16e451242ed8ac6 0xd2e1dd832e85df 0xdc6382852d0fe1 0x6322c5c0d70b95) (w 0x9220c6c4ab0cb6 0x183c2e5829d0182 0x2b8c2f540c18e96 0x20ba2dac74b11be)) (q (w 0xb1c1308711038e 0xc003818d059a 0xc41740078956 0x162425f418d84ba) (w 0x16644e588ef031a 0x2ccc207800704ba 0x43c06b80c30ada 0x3c00840078956))))) (q (q (q (q (w 0x298400b818d935a 0x1b45fb440f8772 0x78414e82ce8b13 0xb341638497092a) (w 0x1a3621187ba859f 0x125a34ac1491821 0x2e1c3ed46a9884a 0x40c08286a08da3)) (q (w 0x1c462ba87748d43 0x1d7e1ca839707e1 0x3a3e6cbaf136d 0x2dca431c4490872) (w 0x5b43f787a91782 0xdc35082f10f3e 0x22863ba871107fa 0x2654195838f0a9d))) (q (q (w 0x2a8c3dd48cf863a 0x233c3d485710f72 0x1c44450879f02da 0x1c463ba83fd0eea) (w 0x22860e881cb0599 0x33606680d1024d 0x24ea467c5790ee9 0x2e3c41848f986c2)) (q (w 0xaec3d98ae30496 0x15c43dd822701fa 0x1dd4467872502da 0xcba467c7110f0a) (w 0x2432190c32100da 0x1644392856102fa 0x31d2486c16d1062 0x21ec072491d844e)))) (q (q (q (w 0x1f3c000879913ee 0x2d8430785ed0c0a 0x924150829d0496 0x1a5463140e581fa) (w 0x193c56b880d16c2 0x130c59a835f04e6 0x1d843d98b510b22 0x2474392817d0f3e)) (q (w 0x15a42b2870b02da 0x15ac1f48381045a 0x15c43dd80fd0fb2 0x1cf438887850eea) (w 0x5f43a444c3919e 0x233c39e891d0e4a 0x5b43ba85710f76 0x173c3cf45ed8e16))) (q (q (w 0x1cf448e872502fa 0x5b42b887bb119e 0x39234ac7750e16 0x1a5448686d504e6) (w 0x1c940be879f0f66 0x1eec467873d123a 0x1c443c287750ae2 0x3962f6870b02da)) (q (w 0x1e7c07285cf0985 0x1c2c48e872502fa 0x1dd42b887bb02da 0x852072c8cf0e7a) (w 0x174c30e80fb11c6 0xb1c0f086170c1e 0x2e1c12444c3859a 0x17b623383f28b9f)))))))) (q (q (q (q (q (q (q (w 0x125a34ac4410dc9 0x3a372c42311ee 0x1d12388c9870632 0xda45af47498ade) (w 0xfaa1c7c413071e 0x104e07e83491176 0x129a45dc52d1701 0x227a098c75f0262)) (q (w 0x191c30a899d0b02 0x255c371475f8c8a 0x1bbc30946e39506 0x4140818c668ddf) (w 0x13445aa48cf87e6 0x232c0e38a02921b 0x13a44ae493b8a0e 0x1b2c38d49758a06))) (q (q (w 0x11924c3c30d063a 0xaa448d49bf873e 0x1d7c4ec49f5854e 0x27de0a386ae8ebf) (w 0x662512c12116bd 0x17e26f84e100be 0xf720ccc5750e89 0x51c0ce4327864e)) (q (w 0xecc1da87170d5e 0x10ec5af419d873a 0x27220cec369033a 0x1c82270c7170832) (w 0x1c944208a070a92 0x2df24e4c29b056a 0xd41eb81a10ad6 0x33409380f101aa)))) (q (q (q (w 0x2b404780f304fe 0x272409f813d0156 0x52438686cd0446 0x13840a181470d5e) (w 0xe3c1b4844d082a 0x67439184190e26 0x125a055c6f10e2e 0x10dc5af40ad8296)) (q (w 0x2ac1b480cd8766 0xecc4518b5e8157 0x2ae0cc80aa89c3 0xed438b8b090d5d) (w 0x10641ce8b5f0766 0x1c624e4c43906d2 0x94c280850316d6 0x149405782d70aae))) (q (q (w 0x7ec2db813f04fe 0x56c1ce86cd056a 0x40c08280110a9e 0xc741fc84150e46) (w 0x11341a683c1071e 0xc438a84e1033a 0x2ac39089c90e26 0x125c0a4870d06d2)) (q (w 0xc438a84e10e2e 0x10641ce89c90e26 0x1c32057c0ab06d2 0x11640b543c19616) (w 0x1d442db416b9462 0x1c924e4c2b50ea3 0x10e438989c902d6 0xed45af8405082a))))) (q (q (q (q (w 0xf045c581430d5e 0x1c7438784970922 0xda41c78419073a 0x674391872107be) (w 0x1c5a057c0af0e36 0x2be1b480af019a 0x2d2066c2a313e9 0x41c35780510ff2)) (q (w 0x1c340a186cd028e 0x34408f81250e2e 0x50c15a8141027e 0x1c5c5af84970726) (w 0x10641ce84410872 0xc43898369071e 0x1c3405580af0e2a 0x316c1da8b5e820f))) (q (q (w 0xda41ce80ad0d5e 0x2bc38a80310e26 0x2b608384190156 0x2b4083c4410e2d) (w 0x2bc38a80310e26 0x2a5c08340ad8156 0xc438980ad0e4a 0xe7405580af0e2a)) (q (w 0xe343e440ab8832 0x28c0118114815b 0x115c3ff402380ce 0xefc62386ae8147) (w 0x2c629380b0815f 0x24cc28b85351645 0x215c2978b04820f 0x12f426081cf020e)))) (q (q (q (w 0x4964a789d4820f 0x2d7a0b5c8391895 0x1aca0cec47b0902 0x25bc394438d8206) (w 0x295c2cd438f8a4a 0x105618e854e8727 0xf52260c7570e49 0xc3426a4517850e)) (q (w 0x139229ac56707de 0x7dc2a2831d03f2 0xa8c3ea898883ef 0x312c1f880f303f3) (w 0x1e8c537834e8a8b 0x52454182a31936 0x1c5c389845308b2 0x1c3c2a283ff07fa))) (q (q (w 0x261c2278c4b0e3a 0x15162b787191896 0x15bc38c89871895 0x15162a28a4e8f93) (w 0x1514394831d0bad 0xfe22ebc2a31896 0x312c2a28729063a 0x9322ebc5d7089e)) (q (w 0xa8c2eb80f305c2 0x1514394831d0a4a 0x2ac55242e19896 0x69c01a8037065e) (w 0x41408182510022 0x83c35786f100ee 0x1c9415d86cd0402 0xde625831d05c2)))))) (q (q (q (q (q (w 0x1564166850711dd 0x16dc38b85250292 0xa6c14e82a10e6e 0x1c9462587190e3a) (w 0x161c3a4856f05c2 0x16e41df8a2284a3 0x1abc2a2c71707fe 0x94438f834f0baf)) (q (w 0xb843928c4b0906 0x3042ed4037806e 0x199c2ec80690186 0x1c3c0878113003a) (w 0x1c6425580f30e3a 0x15bc3a480370e36 0x30610782050416 0x1abc06081490a89))) (q (q (w 0xb843928c4b041e 0x5240a285d68183 0x96461940c39896 0x30c16582cd1396) (w 0xdc38d84ab0182 0x15bc38c87490e3a 0xde17087250b0e 0x12ac292896f0e35)) (q (w 0x30628385990ab2 0x1c9401b831d02d1 0x23ba0b4cc4b05c2 0x3040b4871b1396) (w 0x1c7416582cd04b2 0x1d242b78c4b0e32 0x24c0d040c18b0e 0x13643f181830a9a)))) (q (q (q (w 0xc3418e871b0956 0x1c643a48c7d07f2 0x312c17087250ade 0x1bc403b8201006e) (w 0x311201bc20f0d5e 0x20c439409388de 0x1bc401b83bb00ee 0x304100820f0d5e)) (q (w 0xde17087250186 0xdc3868c591895 0x30e47486e28183 0x5ac62589b516bd) (w 0x1c644c384c082d3 0x312c01b870d0ade 0x140420c839282d7 0xe7c22c8b370922))) (q (q (w 0x1c9436587290ebe 0x1c3c38d84ab0eae 0xdc38683df0e3a 0x15bc38c874906ae) (w 0x30438b8c4b02d2 0x26f44fb81ba84a3 0x40c00881bb8602 0x1c5c0b4816b124e)) (q (w 0x312c12887ef0182 0x16ec3e4872482d3 0x5a601b870d02d2 0x5ae0b483f51895) (w 0x441f781bb0339 0x312c0b581050206 0x5a6060871702d2 0x15745548583192d))))) (q (q (q (q (w 0x30c1cf8b1d028e 0x24ec26b88d70ebe 0x1c3c3ab87250e52 0xdc38683df0e3a) (w 0x12ac62583fd0e26 0x1d2406087170e36 0x5ae0b4856f0e32 0x4b409b811f179d)) (q (w 0xeec52b844b0106 0x67451386af02aa 0x1c3462586cd089e 0x4de0608717006e) (w 0x8843fc82b104c9 0xdc52b870d0d9a 0x30438b81470d5e 0x6ec48389008377))) (q (q (w 0x50c0a386af1072 0x40c00880c10e2e 0x312c09b83f9020a 0x49c05581328377) (w 0x2582099c07d025e 0x21345c5806508b2 0x295c0a881330d5e 0x44c087806301aa)) (q (w 0x6c0dd8a8311d2 0x3cc08281030022 0x1d5c392813707f2 0xdc386871d0e1e) (w 0xff438980c10e2e 0xc742c38c4b02d2 0xde3908c4b02d6 0x1fc2060c5370b55)))) (q (q (q (w 0x211412c858f06ea 0x23ea099c57b0f7e 0x2ac251413780e2 0x31453a4169894e) (w 0xad447840c5881a 0x51c3578483020a 0x524610416b8286 0x4141fe88148377)) (q (w 0x11bc2de816884a3 0xdd62cc882e85c3 0x2f9a1c9c0370e45 0x103612883f581da) (w 0xe3226cc4490339 0x734262438d820a 0x1364402819c898b 0xc141c683f2833b))) (q (q (w 0x1ffc09944d9833a 0x9341168c008267 0x114c52e8a070492 0x143409984590266) (w 0x211442080f303a2 0x10641f987230e32 0x13641ee85710aea 0x67438e870f0e2e)) (q (w 0x3441a841338882 0xd463888305082e 0xf741f783f307ee 0x4ce0ce86cd0266) (w 0xfcc1ee83090719 0x4cc2248133033a 0x27bc09d4133881a 0x414045881100c2))))))) (q (q (q (q (q (q (w 0x10e45c64061829e 0x6760e482ca8277 0x5241518c650376 0x4f40488a248613) (w 0x2ac05c440d8282 0xa34093812f026a 0xab415887f90102 0x50c0a4870d081a)) (q (w 0x2e7c37841358d9a 0x2e604580b8882f 0x86c3fc827f10bd 0x4ce1fe813289b3) (w 0x1acc05a80710de1 0x4a413f811d011e 0x4a61fa86cd025e 0x4cc39283fb05c1))) (q (q (w 0x1b3426c812887f7 0x1c5c099872502d6 0x4d2094c14307f6 0x4a4041807d071a) (w 0x1c5c0b583f50906 0x4cc392814307f6 0xfec38b81470d5e 0xbf41a841298286)) (q (w 0x9441f783f507ba 0x120c36683fd127a 0x4d620c81330e4a 0x2b1a128c1c918c9) (w 0xd4625589510cce 0x2a321fac0dd0b15 0x7c40143fb88ae 0x1622286c88b01ba)))) (q (q (q (w 0xab456545378776 0x144a2a2c14f0ff2 0x10aa289c5d10d16 0x1d72215c4310672) (w 0x4435144319226 0x3600686e88023 0x4201cc0eb0071 0x1be22c5c0e701d6)) (q (w 0x1c522ebc6fb0062 0x1652345c7130062 0xcfa351c433087a 0x163c2c9833f84b2) (w 0xd241f381e70ac6 0x1f3a371c0fd14c6 0xa3a374c3171826 0xd8c414428f8a3a))) (q (q (w 0x15ec42285910962 0xe142bd8593080e 0x1f8a1b1ca070f7e 0x16d21e6c553079a) (w 0x1f44126801d009a 0xb1a258c0fd1602 0x1f3c125451d8212 0x28842db45b58492)) (q (w 0x23f44e747498ac2 0x72c2c847c995c2 0x1fc2162c273058a 0x4fa40ac7bf03de) (w 0x11a41774829823e 0x20be0ab8bd285df 0x138242fc4851915 0x13d428944e18772))))) (q (q (q (q (w 0xcfe27a833e8a27 0x262a374c04d0dd1 0x34497487389ee 0x13660ad84d89117) (w 0x80a478c2a118c5 0xb942e442038362 0x80e10182088b93 0x199a104c92515e9)) (q (w 0x243c00c466789d6 0xd4627583508033 0x2da247dc0e91009 0xc4008857714fe) (w 0xa6c0af82d6920f 0x8fc0cb80fd049a 0x340c1818f10d6 0x65e018824f16d2))) (q (q (w 0x1e9a435c00d0235 0x39c435490f89da 0x162c0cb4907920e 0x5ec03a81a30aee) (w 0x2e12789070016 0xd7c0888a4d14b5 0x65e3fb83c307ae 0x241e00580d51431)) (q (w 0x1f04001838116b1 0x27c20cbca5b032e 0x4aa489c3c30016 0x63c1cc827f141e) (w 0x4fc0af84e509be 0x44126829b023a 0xc344be803b009a 0x282c5e1844f0702)))) (q (q (q (w 0x37c06c80fd12a6 0x57c00683c301c2 0xaf40188b7509da 0x244c5ba84ef16f2) (w 0x241c005863d0062 0x25f401d89b68017 0xc341c080df01b2 0x27ec52d89530382)) (q (w 0x1c0c4fc874b01fa 0x3102005c00b0062 0x1bc226fc0e116a6 0x18f438484df0aee) (w 0x241e01886f313da 0x241a1b0c361128d 0x243c3db49078016 0x18f42bb874c921f))) (q (q (w 0x2abc2a049138062 0x18f42a0c7af1226 0x6de26481b69227 0xc40db84df1831) (w 0x65a0dbc00b1226 0xd7c25c82c901f6 0x245c11e82390fee 0x9c407088550fa6)) (q (w 0xc43a581b7183e 0x65e00589130c7a 0xcbc57883bf0d7d 0x43c0318043028a) (w 0xbc41af841f0222 0x244c1e187f707ae 0xc345b484c9183e 0x3f452d87c10702)))))) (q (q (q (q (q (w 0x1eaa0dbc00b0062 0x2a62164c79709de 0x12e620f87b116f6 0xcbc17883d50832) (w 0x1b743618077077e 0x137e227848709de 0xf5420c84270971 0x1dc1df832f05e2)) (q (w 0x51416484df0d76 0x25f402181130286 0x6dc17380df01b2 0x1f04186844f0702) (w 0x2da426480fd14b6 0xf0c0188487183e 0x2c48389130c7a 0x19e45758462836f))) (q (q (w 0xf54213841f0c9a 0xe0417383c3090e 0x164a164ca5b0f82 0x15941268113057e) (w 0x25f4360804d0086 0x70406f80d907a6 0x1f041c082e70592 0x1c320e0ca5b0992)) (q (w 0x65c48981c10aee 0x2f0a005c00b036e 0x65c018800b0aee 0x1c72005c0fd036e) (w 0x65c0db800b0aee 0xf5c4928b5a8017 0x13d461f419787aa 0x22b44e88992836f)))) (q (q (q (w 0xf0c19c841f0fa6 0xb261398ab08383 0x22b40e084b71325 0x6320e0c031083e) (w 0x302173c121023a 0x2cfc34f834108b6 0x28040e788308183 0x10a442043d584ea)) (q (w 0x12e6308866b1306 0x233a26fcad71081 0xffc085847116c6 0x11bc1f7410b9146) (w 0x19e631e87688cd7 0x45408980f906e5 0x1ec60e384be8d7f 0x1f4e2238295025d))) (q (q (w 0x1fde395800b0e59 0x96e12d82590491 0x1b0229bc0830a6d 0x115437446c1899a) (w 0x215607e8a0b07ce 0x18f4483c5710ed5 0x24ce50487e4925f 0x2db2497c92f0ef5)) (q (w 0x11c4497494f8766 0x20e44a784a092a3 0x253e497844702a6 0x253c236846716d9) (w 0x54c517494f925e 0x24ba4a7c94f12a2 0x1e324a7c94f07fe 0xdf43f8478d8702))))) (q (q (q (q (w 0x9c4166437f86fe 0x254e127888292a3 0x96c0e885091241 0x1c22490c5930b1e) (w 0x11ac4724961989a 0x25f605684a691cb 0x261e0a2820f1075 0xdbe195836f1371)) (q (w 0x1c424c5c4411421 0x48452249b9945e 0x27260a386c4937b 0x115c4e7c4d314e1) (w 0x29a24e8c0fd113a 0xa7463249d584c2 0x1ba24f8c1b30356 0x2a7c46f8a5b099a))) (q (q (w 0xd2a07fc03101fe 0x4843a8434b85fe 0x1d2c2868bb88ea3 0x3e43a58a1c93eb) (w 0x1a7419283f893ef 0x30e422789f70036 0x238447780d31362 0x1e9c3d781c90546)) (q (w 0x3e44fa872301e6 0x1d2c3d787830612 0x23f415188e10376 0x1a7640f81491076) (w 0x1a7c5708a831011 0x58c302860d0c2a 0x9744d88b251302 0x72440c869d11de)))) (q (q (q (w 0x1d2c18480f913ea 0xa8c470883b11fa 0x202626481490376 0x20344c184250b1d) (w 0x281c13589810f92 0x132440487c98af6 0xa8c40c88fd0e96 0x6ec0a4883b0392)) (q (w 0x23f43a587c89013 0x1f260e482a31032 0x83c1918bdb0d79 0x1a7c1ab8ae116da) (w 0x181430686a70c2a 0x60c50e81630036 0x9744d88b251302 0x1f2434e88ef1072))) (q (q (w 0x1dec38d870101a6 0x3cc0e48819103e 0x1d2c18480f913ea 0xa8c470883b11fa) (w 0xc2640481490376 0x1aa2191c4eb12b9 0x115422883411132 0x1664500469d9672)) (q (w 0x115c40a450f8a1e 0x20a43fc802c8d4f 0x2d7c2068091071a 0x10e43578483056a) (w 0x4a40a380ab0892 0x4cc39286cd0286 0x96c593869e8253 0xf343f1855303a2))))))))) (q (q (q (q (q (q (q (q (w 0x1c6444485930b1e 0x1c7415a85750e92 0xc3449e80f3026a 0x4cc39283fd07de) (w 0xdf40cc89950e36 0x4d42418493092e 0xe4c09481330e4a 0x12442a3855c8253)) (q (w 0x1036308875a879b 0x22622a3c1491229 0x5a22a9c50303ea 0x150c30b416982a6) (w 0xd0c1a6844c8d53 0x1af64508a00889b 0x15ec420833f0b25 0xfe426e85b6867f))) (q (q (w 0x124c21183928e93 0x1f263948a788eb7 0x262a404c1530d29 0xd742c748158802) (w 0x13624aec4250922 0x1b3405a80b70156 0x27d615085d0816f 0x27de504802905f5)) (q (w 0x22b42c78563032d 0x1c8c5f287c893f3 0x1c543e4c717006e 0xaa419f4a098266) (w 0x281a507c4230546 0x1f2438a8a0f071e 0xdc3918a090e26 0x104c38d47c98e2e)))) (q (q (q (w 0x115407e83eb061e 0x8442ae44138e2e 0xaac37181ab091e 0x13b42698149028e) (w 0x18dc14b87cf003a 0x193c1a0861b0c16 0x158c1e4895d0c22 0xfac1f381e7009a)) (q (w 0x1c745298a63152a 0x3f420987c90e1e 0xf7c62587230e2e 0x155c637856c8dc7) (w 0x13b426984d103ce 0x21ec54f822f12e2 0x182c3cc85eb0796 0x12c4089810f003a))) (q (q (w 0x109424584890c9e 0x104c387871d0846 0xf7c625872301fa 0x1f3e38b86e308a2) (w 0x6430484ed0b69 0x31bc15585970c6a 0x1f54536824b03ce 0x24842b285630afe)) (q (w 0x1c3c38e84970292 0x1c8c07e84130f92 0x1b8c22883df1896 0x1a2209c7cf0e2e) (w 0x44c00e85e10f32 0x2e2c209848d1132 0x1c7437184510f9e 0x1c8438b80fd0e1e))))) (q (q (q (q (w 0x1ace43f86b28827 0x104c38a87c90981 0x1ace1c686b28983 0x1abc15a8223026e) (w 0x50c0a3816b073a 0x108c4d184830922 0x4a438984c10e46 0x1f2439286f10e2e)) (q (w 0x1d6a371c4130e2a 0x4d4249475b8292 0x1c340a4875b0e26 0x104c38a87170dc6) (w 0x1c6430c85528dc7 0x281439085750f46 0xf0401b87231292 0x1c3c38e8713026a))) (q (q (w 0x1c340a484130e2a 0x2e9c10441358e2e 0x1c840a487a30a06 0x119406f88ad1326) (w 0x1b942a3837d18c2 0x1f24387871d0846 0x4d40a486e30826 0x4d61c987170e1a)) (q (w 0x1c6c2b5831d0a2d 0x44c0208ad10496 0x152c2a88a9d01f2 0x1dc1ce870f0a06) (w 0x37c3788b8b0d5e 0x24541be8c6101b2 0x1b9438e84230dc6 0x4a438984c10e46)))) (q (q (q (w 0x104c38a8717026a 0x154c2cc89c68783 0x27e42b084ef123e 0x37c1e0858f0b2e) (w 0x1b9448a837d18c2 0x108c371870f0e3a 0x4a438984c10e46 0x1c5c09a84130e2a)) (q (w 0x145e0c187ec8783 0x640848bc30496 0x163c2cb8b5110ce 0x1c4c26087230846) (w 0x4d420987150252 0x1c5c37183c1091a 0x104c35987148033 0x4b2359c6e3089e))) (q (q (w 0x23c13f81db13de 0x4dc03e80ab016e 0x1c64359807102fe 0xad400c85010a06) (w 0x88c1e0814302d6 0x1bc43668b8b0d5e 0x1c8c21187c90e4a 0x1c5409487130982)) (q (w 0x1c8438b81350826 0x1d1428180ae8033 0x312c39185750e32 0x2c389839d0e42) (w 0x62038c0190e2a 0x1c32057c0ab0fce 0x2022038c0af00e2 0x11dc51d40af88ee)))))) (q (q (q (q (q (w 0x1c5400587130882 0x1c4c20080710032 0x1c9400c87150016 0x1c4270801880e3) (w 0x4a61df8018816f 0xecc0a9875116bd 0x1c3438f829b0772 0x1c400c846f0fce)) (q (w 0x1abc39080ab0e4a 0x641ff80b70252 0xd344dd40ab80e2 0x641ff8070816f) (w 0x643928a230253 0x224420b41358156 0x2d7c0488395005a 0x11bc3668445086e))) (q (q (w 0x640ab872500e2 0x11bc46483ef071a 0x127439280ab00e2 0x1c2016c019026a) (w 0xb400c8157112e 0x364389402d8156 0x184c58f85cd021e 0x23c441a806700ca)) (q (w 0x1c740a2811313e2 0x2ac03880190e1e 0xb6390802d0d5e 0x1c340af812905c1) (w 0x1c9400c8071005a 0xffc4dc402d8726 0x11bc1ff83f28123 0x3cc39280710032)))) (q (q (q (w 0x72c64b402d805a 0xb2038c5570aba 0x2bf41a440ab871e 0x3f446881830253) (w 0x4d601680ab0e2a 0x153a094c0fd0251 0x1c4c005871518aa 0xb42ce80190332)) (q (w 0x138401788ce826f 0x5ae00c86cd07fe 0x1a2a0ccc41f067d 0x1fc422783cf02d6) (w 0x4d41c9802d026e 0x117428584de82d7 0x4cc38a8abb156a 0x1fc40b581338e26))) (q (q (w 0x281c44382a70552 0x1c3c38e8135026e 0x15ec3908019090e 0x4ca09ac02d0726) (w 0x64243870f0e3a 0xa9c2bd88870267 0x2f0c3f88a070552 0x5ae01687290e42)) (q (w 0x66601682a90331 0x76e088809b021d 0x185c30e85430422 0x142c12281890c1e) (w 0x1e3456e870509b6 0x5ac00581990fca 0x221c15382a90fe2 0x1c6c3948bc3140e))))) (q (q (q (q (w 0x121c387871d026a 0xe4c2bd87210032 0x1ca45034135805a 0xb409a82a30726) (w 0x1a2c200816882d7 0x281c3df80ab089e 0xa8c2e1816b026e 0xe4c2c381350576)) (q (w 0x2ae016859d0032 0xc7438a82250059 0xd4c38a41358156 0x1694055830d063a) (w 0x1c4a09ac02d026a 0xc7438a800b0aea 0x4de05580190e8a 0xb439081330fe1))) (q (q (w 0xf3c18e868a8267 0x221c15382a90266 0xb42bd8135140e 0xe4c09b80ab0e42) (w 0x1c441c685ec8267 0x1c541ff83b916d6 0x158428085a9185a 0x1b2c26a85570e32)) (q (w 0x1c8400c86cd0de2 0x1ca438d80ab061a 0xe740998bc3005a 0x1c8c20c833e826b) (w 0x61409a8037112e 0x1c3400c815909b6 0x16a461687151312 0x2ac18684d50ac2)))) (q (q (q (w 0x4cc5e1871b0e52 0x2efc4c84019805a 0x22943bb402d9166 0x2ae2b98018806f) (w 0x62099c38109a9 0xa2c00c41358aee 0x5a61af8858826f 0x303a0b5cb7f0665)) (q (w 0x275a0ccc5710dda 0xa64009428b81ea 0xa4206429985c6 0x14578897085c3) (w 0x8b41538262800b 0x18644ea438d8b06 0x19e21c7c2610b46 0x136434343938ae2))) (q (q (w 0x10e4449439584fe 0xacc4fe8a5c8783 0x884158882887e7 0x20cc44f44138ff2) (w 0x1e0c2a08772882f 0x13062698b16893b 0x10dc5e389e51359 0x119c59544df888a)) (q (w 0x138662b84a30952 0x3b607680e90021 0x4233cc0e114f5 0xe1c052468b945a) (w 0x1f7c0a6837f0fe2 0xf14213842315b6 0x7c0128b9907b6 0xc000802b0a1a))))))) (q (q (q (q (q (q (w 0x17dc30e892b0426 0x184c30b860f0bfa 0x38443087c704da 0x1abe1138ad307aa) (w 0x1d5435785750ee1 0x1e943ac87ab16d2 0x28b43c046b38f6e 0x275c44683cb0022)) (q (w 0x8e449c826704da 0x10044c587590f56 0x26f2366c2270882 0x1bb64d686e388d6) (w 0x15b436680d51042 0x28dc2ba879b0956 0x1b3611384010882 0xf543df895d14b9))) (q (q (w 0x40c49e46f18af6 0x28444da88628e1b 0xff41fb870d0022 0x115c4e883488e1b) (w 0x124c0a383ae8e1f 0x185c20e865f0922 0x1c342278c390de2 0x1e3c58e870f0f02)) (q (w 0xf543ac87ab0d9a 0x15b21d7c57b15a6 0x12ac4eb86cd878e 0x1f1c357893904da) (w 0x1acc1d7877101c2 0xf542bd8ad316e2 0x89c3ac87ab0f6e 0x2bea1d7c7b90f4a)))) (q (q (q (w 0x452357c3ff0b7e 0x18c361878f028e 0x60c0d080770d5e 0x2d144d88801089e) (w 0xaec5698b0304ae 0x3842c387ab001a 0x7340b6863d0f02 0x7c212bc7c710c2)) (q (w 0x7a42998185107a 0x15c43b846af8552 0x1aca387c8610d67 0x1c343c046b38f8e) (w 0x95c2278ae3117e 0x1fac5a282591936 0x1abc2c387ab0576 0x1acc38782270f4a))) (q (q (w 0x1c4e286882c84af 0x7c212bc2570e0d 0x14cc0c2871591fa 0x326a38bc2a903d2) (w 0x1c5c3f589b10996 0x89c3d5870f0d66 0x18f43b847198b0e 0x1c6412b471b8ae2)) (q (w 0x1e9415d87b9075e 0xebe3ab878084af 0x14ec00847198e36 0x23cc5328a1111f6) (w 0x48c407471d87fa 0x26b44ef812388f2 0x23cc5328a110e3a 0x1e6a390c00d07fa))))) (q (q (q (q (w 0xf6c17884bb098e 0x200c433816d0a02 0x1c963db84230e47 0xffc0af84df09c1) (w 0x384392878f161e 0x137e38c87210ee2 0x12a425183b9178d 0x1dc4200815f0882)) (q (w 0x1e3c58784e18016 0x1ca613686f68e43 0x2b3c31b80dd0556 0xf24187895d0c9e) (w 0xf9c54a83eb0ac6 0x3f4125818515c6 0x9b44944637844e 0x194415584250e8b))) (q (q (w 0x3741fa85cd0c62 0x2e4437b475581ae 0x114422a87551006 0x92c0c281890c6e) (w 0x1e0407e872115c6 0x167438c87b709be 0x1eac15d87a504ae 0x248a12bc2270eb2)) (q (w 0x44c245859314d6 0x158c50e8bef0f32 0x2f8c42a80d701ba 0x89c07e824b03ce) (w 0x13243ac87ab15c6 0x11e44d644df8f6e 0x1c9238cc9950e3a 0x1c6438ec77101c2)))) (q (q (q (w 0x92c0c184e30a7a 0xc741aa831d044e 0xd562ce84df0f02 0xaec1aa81d9075d) (w 0x42a1aac2570462 0x110425143af801a 0xebc270878089bf 0x95c1aa878f161e)) (q (w 0xee447289ac86ab 0x57c22084a91512 0x2c0858780875f 0x42e00683af0ee2) (w 0x1864060878d07d5 0xd5c1ea82a9054e 0x1e044d680fd0f7e 0x1edc238847508d6))) (q (q (w 0x113c3ac87ab0b7e 0x1e0400587708183 0x42c1d7c3ff0802 0x13861d789368217) (w 0x11045178a370dd9 0x1e04005877102b2 0xebc08580c109c2 0x1faa060c7b90992)) (q (w 0x92c124825b03ce 0x267461c82788217 0xac085882d0c52 0x89c1ec83d706be) (w 0xaca270c1cd046a 0xfe42278c3915fe 0x3cc4bd877109c2 0x1acc3c0831d0216)))))) (q (q (q (q (q (w 0x1eac2c381d90e1e 0x138611382310eb2 0x3f43c0897b0e39 0x1fb43c0453d81e6) (w 0x14f4125818317ca 0x1e3c11382bb09c2 0x95c1aa87b90182 0xac25d85148183)) (q (w 0x95e401886707b6 0x1f6c12581e71725 0x10f44024355844e 0x2c2bc877089c3) (w 0x1ace06080190a7b 0x1bb6006871107dd 0x28bc37684371125 0x1e0423882890b16))) (q (q (w 0x1ace06080190d66 0x1acc516853d0f01 0xebc0ac80c10032 0x46c2bb89ec875f) (w 0x340188a7b01aa 0xebc3c780c10032 0x14f63c0871b0f6e 0x64006811b0e0d)) (q (w 0x30400c80ef0182 0x170229ec53d0ee2 0x162c02c853b0ae6 0xa24383886b001a) (w 0xebc06080190a7a 0x14ee060801917f6 0x1b0a359c99918b9 0xde41d080130a6e)))) (q (q (q (w 0x24d460189108ddb 0xec3ac87ab0dda 0x1b0a376c4210836 0x2674030882d00ce) (w 0x20e43768495089e 0x108c21087b712d2 0x43c08a80f50d66 0xc7c3ac87ab001a)) (q (w 0x254c40882b080c3 0x1e6c03081470d86 0x3542c58c150aee 0x34127811b00b2) (w 0x34c15d8b710512 0x1e3c29d83fd0ee2 0x14f40608019075e 0x4c23d814080c3))) (q (q (w 0x2ec04083b50562 0x22c29b8545016a 0x1c1a060c10500da 0x27ec018406180c2) (w 0x14ee38d87b6875f 0x214a04ac22b0129 0x2c3ba453d81c2 0xbc452445458f0a)) (q (w 0x2c36c45778a02 0x100427046ed8dae 0x1dec005876a89c3 0x8f60e7823c8e1f) (w 0x1c2238cc2751402 0xfe20ccc49d0332 0x2fd43bb471d8e22 0x1c963fa83d68e43))))) (q (q (q (q (w 0x2c621c9c3930ef1 0x9a455e475581ba 0x8e406b8ad88eb3 0x1f2623e8bba8eb7) (w 0x18623e7c99b13cd 0xa5c34e47df84e6 0x1fd607588a88fcf 0x1502402c8f71019)) (q (w 0x1eb22a0c63d14f6 0x11445ef47ad888e 0x204628188689013 0x1862419c2710ded) (w 0x5243a5869d1356 0x215614e874090a7 0xcc42718bf90665 0x40401385d28667))) (q (q (w 0x8dc11c84fd16c2 0x1d2c41f824b153e 0x3cc1fc4101844e 0x295242cca4109c7) (w 0x3c009801701ee 0x231a007c443087e 0x229c48f405380a6 0x10ba07bc4230a06)) (q (w 0x4fa217c495080e 0x32a21fc08f0572 0x47421f87bd0506 0x2d8c01740cb81ce) (w 0x10fe0c08140805f 0x146028805d0665 0x4e00b80130319 0x1cb202ec5810fc9)))) (q (q (q (w 0x20920c6c72b0c7a 0x112c009433384be 0x14c4db443b8876 0x110e41687da80a7) (w 0x1642225c1511365 0x4c2025c2750096 0x11bc049894b015a 0x4c659b87e2815b)) (q (w 0x21a65178a370025 0x1a6a435c0f30fb5 0x8ea34dc103020a 0x292a449c2390216) (w 0xa744fa48a78786 0xee423385949153 0x315c1ff84a90946 0x12a6290859a8947))) (q (q (w 0x842290c2890031 0x14ae2ab855f0a56 0x22ce2e985ff1255 0xab614482ad04c9) (w 0x231e2b8875718a5 0xbf42ba851f06ed 0xad413243778892 0x2f410d87f904fe)) (q (w 0xeac356815b0106 0x1c2c38386c9073a 0xcbc26e87ec8437 0x113c4fd8c6b1122) (w 0x1be42118491079a 0x8843fc82b506ee 0x56c04180bd0402 0xcd2110c7090d92)))))))) (q (q (q (q (q (q (w 0x108c37c82fd07fa 0x1c2411086ad1716 0x23ec1fb86888443 0x1be422783fd1422) (w 0x2e2c0a38423092a 0x8841b483bb0d5a 0x231c38487070436 0xff41ee421b8e16)) (q (w 0x45437c80d505fa 0x2e2c0a384190846 0x120c081887e8443 0x1cc3448265856a) (w 0x884356815b00da 0x1c24383821b00c6 0x992039c70b118e 0x1f1c00c421b82a2))) (q (q (w 0x94a110c2670512 0x136416b812f0b16 0x2e2c356807d02a2 0x1be422684230442) (w 0x99408286890e1a 0x1b2415a815110be 0x11fc4638709090e 0x1f1a129c7070b2a)) (q (w 0x642b5850b0da2 0x3542c58ae710ce 0x1a240c0807d024e 0x3cc082813f0442) (w 0x16dc37c841904ca 0x21bc0a887c90242 0x94c23c82b518b6 0x1c2415d870300e6)))) (q (q (q (w 0x1ce3858707118e 0x22e40c0c5750dfd 0x16d2129c25b0e0e 0x18d430a8609061e) (w 0x257412982ab0c62 0x1be402681e70ac6 0xfac52987d907ce 0x1c0c37a87c11012)) (q (w 0x1c2403986fb0576 0x1f64124870b118e 0x94e03986fb01fa 0x122c132c9210e0d) (w 0xaec38186f50962 0x1f6c3ea845108aa 0x2bc2144c8c70e12 0xa2401880b3099a))) (q (q (w 0x1f5412688ed009a 0x115446387090e06 0x12dc0cb428988a2 0x2ce1e180b30b1e) (w 0x2cc2b286c10495 0x150407f8a5b0052 0x2ce2118031114e 0x109428889450335)) (q (w 0x134c31886150c1e 0x79c37482ab099a 0x15942bf82ed0496 0x115422882890576) (w 0x1c0c463870904a6 0x1c2c03986fb0dea 0x92c113826481ff 0x163c0e8892303ce))))) (q (q (q (q (w 0xaec38186f50b26 0x9964a084fe8337 0x43cc804712b1 0x157412585b50422) (w 0xaac29c81ab045a 0xbb615d870704ca 0xf2c4b884d110b5 0x8b4125801d0b9a)) (q (w 0x18ec37a82650556 0x1a5c2f182ed0e0e 0x1844303861d0c62 0x12242458adf0c2a) (w 0xa2415d819b084a 0x1bec129845508a2 0x1c2c463870900e6 0x3fe07f86f50e06))) (q (q (w 0x3fc0cdc57513d9 0x231c38480b30df2 0x94c22884550e16 0x1bec07e80730df6) (w 0x12145e8407380e6 0x94e1ce88c281ff 0x1c2c03988a50df9 0x6140c486a880e7)) (q (w 0xa2625d83da84cb 0xf0409d828d010d 0x602043c34702a2 0x4ee03987070db6) (w 0x113c00c8add0de1 0x27b438685790a06 0x4ec20e85750dfe 0x1c1c2bd87030dea)))) (q (q (q (w 0x1345e4413b80e6 0x29e44f5895d1012 0x223c07e8349162e 0x1c1c2ce87030df6) (w 0x4ee09d80730af6 0x1064133815f1119 0x1bfc28188411402 0x1a242ba80730e0e)) (q (w 0x10044c5813b0dfa 0x1bf2146c13b0dfa 0xa36146813b145a 0x22741f0890d15a1) (w 0xbb607e8527113e 0x221c22e82a90971 0x2ad43f88a071936 0x30c458043478af6))) (q (q (w 0x58c3058649062e 0xd1c297852d0252 0xc5e07e857b05da 0x1345f085a51601) (w 0xd1c18b81290002 0xa3437d819b05da 0x1c0c37a857b0276 0x4a61e7870700e6)) (q (w 0x4a409dc5710e11 0x1b243e6871c8253 0xd341a18397063a 0x16744fd896f03ee) (w 0x2e0c43a428d80e6 0xc5e07085690ace 0xd0e28388cd097d 0x29721a6c1290df1)))))) (q (q (q (w 0x14b42a584910836 0x1c0c37a85ab0b4e 0xdde283850500e6 0x160c2c085a1020d) (w 0x4740428688820f 0xde42e9803b05ce 0x1574498880d0c2e 0x36c097812b020e)) (q (w 0x8e425d817301aa 0x141438186f5046e 0x160c2c085650a0e 0x106438483770522) (w 0x13bc24a81430922 0x24c42ae410780e6 0x1c0c0838b030a5e 0xddc2c185070576))) (w 0x83c07309de 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,32040297760950510332510227),(3,17282053283485685419283165918626234387),(4,1805979735667294212),(5,15100207189),(6,163),(7,76472860120873842840051777),(8,9798992004),(9,14631420108),(11,119860593524883),(12,1474612),(14,2147663877),(17,360305563516649477),(22,633901772974213054394031931478),(23,1013429777422925957),(24,6980034645),(25,108313439240333),(27,1148535565676445782),(28,7231938918596048126085),(37,563017027187785773),(40,8523377665533124206727),(41,1040450275138650280),(42,37783101295547711215902773),(43,67102504278602267642634375),(44,9445602263833815359650),(46,2576170584953502769928000296812610),(47,130857387368625),(48,1581168),(56,2292184664061653044444680373518352),(57,12953387134),(67,8080633277118218895492),(72,68010268689594547740885152),(73,9408979014756534509774),(74,549493036447866899),(81,572025878663061569),(85,2072628),(86,633902378470203586279122854079),(87,140202833780944),(88,4685981958661636407358),(89,37782510936679262286626838),(91,1153061707776245979),(92,7674638256168252833927),(96,7932969235494370156679),(97,1416251146015577968656245512340924378250756128),(98,2150170652589545835751205056823317),(99,155037179535383),(101,77077212170041940662968465),(102,4685950410921437724716),(105,14429888659),(114,139649050722388),(118,14295408774),(123,3732411546100996186389453847928917),(127,9408771827179080302737),(128,32040260853939468195242022),(131,2152250602014102120658510426970585115654750261),(133,37480611406061045452939286),(141,869294245227544724),(145,77077138554231571340345476),(146,468430992672440327),(148,14295769256),(152,34156213174255431560503375),(153,4058752127208774164559),(154,1876020),(155,139101174472756),(157,14295564412),(176,32040223829836485148057604),(177,1324114368627269638),(178,123706870472837),(179,218259904036963),(180,68727664648261),(181,65289299967055072836042856),(184,3984965149814423920645),(186,1315079681447600132),(187,1315106069726666756),(192,14295564388),(195,572019281995743291),(197,14351972260597132320786),(198,1139528367697559616),(201,14647264289761727758386),(202,126455515504774),(203,309515236361441714717917298764),(204,1135024766795030652),(205,14295564393),(206,292768064733552672),(218,1806001728584532012),(219,864790092891242603),(220,139104060448961),(221,69825498456124),(222,14905541226988472623148),(223,139103322169489),(224,563011532180086869),(225,102266259734690),(234,113260906021007),(235,9445800424966601416864),(236,1139537711398051893),(237,26939511439377),(244,3355828239),(249,563017031214440493),(250,68726725288027),(251,139654017507534),(252,69826370871318),(253,140203236507823),(254,16040902799),(257,18611342099260499994968268333807779889),(260,14610384306913283522592),(269,140202162528403),(272,12953559125),(274,127002116546622),(281,31435797993673398306627605),(286,490925348289355796),(289,15089914069593136472110),(296,262463238002880245957528911894),(297,792725903193022545),(298,7084396500551491420308),(299,309518863138878035657555804180),(301,4094124054),(303,32040297616812779986280454),(306,262474421304599456974683562005),(318,77077322904560024413290656),(319,106115557081250),(320,9408979015304142626978),(321,103915996954786),(322,1153061707775983790),(323,114362497957957),(324,4021845122214286106644),(325,2150190453584585924434242635489284),(326,118210453373033),(327,9445872497405053116589),(329,4612140935321771057205),(331,1842008532686258180),(332,1013428677844238471),(335,554003234286264358),(342,12953542837),(343,247613700556247612757293187076),(344,106115691282594),(345,69825297276990),(347,140200551743650),(350,1135033011521355909),(352,1013431426019229760),(354,563017027993190445),(356,68723839180817),(359,20771337609743962300903640347586166816),(360,46732801130504),(362,1315079681447600149),(367,9445881489759759958176),(368,262470492258846274375257702421),(369,1013430327178879111),(371,113263389139078),(373,216060880781411),(374,4686022496006152446039),(375,1148557008301678808),(378,382851053470777349),(380,1459212463857246212),(381,1459221259950268420),(388,572015433638223937),(389,1026937276964839556),(392,6912925703),(393,1468229559387799623),(394,1468220762757849094),(395,55531981676597),(397,140203236384913),(400,1040445876286398599),(401,59380540940356),(403,8117540287063730061449),(409,2576128493782097382598474989928454),(415,38388006873149258003284014),(416,15053020595190753755202),(417,4169459613798752862253),(418,923326993851793540),(419,21104030014093694190864445687936483394),(420,6308945958),(421,1031437027898433672),(422,12953387092),(423,53330676531248),(424,17614360282423148789742580150055354372),(425,6308945990),(426,2150190453584585937943940529537028),(432,4021840605965778468868),(433,2576175538527417607266719249186876),(439,8412710711890688999622),(440,4686036006805034360880),(441,1842018981268070406),(442,17614380564842423958690922368594124804),(443,3914921038234379232948925022060629),(447,69827377635407),(454,69823015378970),(455,37481238784529428497416236),(457,139103523487844),(458,544751954929962657785800917128),(461,1071978770998018193),(471,126455112196181),(475,68010121088617062100770900),(490,69827377405997),(505,2576145826152643252826559937527852),(506,1769950940997263366),(507,122060287959175),(509,572010484829118496),(517,1837537925454864445),(518,262470492258846274375257702404),(519,123709689569486),(521,67102504229050576308150414),(522,139653480636622),(523,4685981958661636603974),(533,1567320846489067604),(535,20605184110272661353157096541172285472),(536,8322187331),(541,16980353230),(543,72241508932114720427737222),(545,1787965340110987268),(549,986394433883897996),(550,1135030266232471759),(560,17614238573116594006839822205619388460),(562,311992929939422362203222278210),(590,138552828133500),(593,9445746396616157626528),(596,9445872497404985966764),(598,213861857525859),(600,47834393460768),(604,1416267480067650652310865052586768851905495086),(608,4685972950912223338535),(609,152464114416257645017047235912217445679108),(610,3984965149812410785837),(620,8117436684477937098892),(623,9445746397715736731808),(624,123709353992340),(625,122060220710935),(633,563003284902903825),(638,454899300049502253),(646,3557031941),(647,4686036001857030864941),(649,37480832969673354212917292),(650,33853944789819434383802372),(651,15503908903),(652,13429788191944442740780),(653,139103590523025),(654,292768064666263573),(656,12953559092),(657,1639378441399312433),(661,6166132326603820821099157276426256),(666,67103352950386161726840915),(667,112710680453255),(668,13503584176538181550126),(669,8322416727),(670,50583239565348),(672,53332153114644),(673,1824004582758588422),(674,1144038014773264510),(675,563003285440168001),(679,139653480562886),(681,1010196855158174859230102298690),(699,125901396811813),(706,15053110685878018850874),(708,936836693155217543),(709,12147925126),(714,119860593524904),(716,468429893160902701),(728,38387564205351728073662512),(730,1324114368895565830),(739,1751936540138848260),(740,247613700076686311137898283014),(741,1769950938648330244),(742,1787965337157812228),(743,38085074315868360040349718),(744,1751958533056086060),(745,1823994134176776196),(746,2535563670948496279326200072478766),(747,117661972627560),(748,2435051291319650533380),(750,3252489),(751,3318025),(752,3350793),(754,3318029),(755,3318031),(756,3350799),(757,25389877416323669033009156),(758,1013430327178879126),(760,3318043),(761,3350811),(763,3318049),(765,3219749),(766,3252517),(768,3350821),(769,3186983),(771,3252519),(772,3285287),(774,3350823),(775,1769972931565568044),(777,1783483730447679532),(778,14499618272979467206722),(779,1819512527466643500),(780,1842030525603495980),(785,3350833),(787,3219773),(791,3350845),(795,20937876497287303204485386083500556341),(796,9445881440825787473990),(797,57181517570055),(798,16979255381),(799,3252549),(800,3318085),(803,3252551),(804,3318087),(806,14794766178158820032578),(807,14942340130748496445506),(808,14610298737421724516418),(809,14942268070955837972498),(810,14647120165776485146642),(811,990388907281769675807300927506),(812,14462814842529937571886),(813,468430992672546863),(815,3318097),(816,224307217989731),(817,15052948535398095282194),(818,60480052568102),(819,463926293533294599),(820,4169432579004164341805),(821,1148541614534877382),(823,508967238012477517),(824,3318109),(828,563003285574426677),(829,3318111),(830,80273342496875),(832,3187055),(833,3219821),(834,3252585),(835,6494042131851214160008),(836,92368775725188),(837,123709487726724),(838,9372080965826292457557),(839,3285357),(842,1013431976244936864),(844,3006759),(845,968379483135443008),(846,1010196855158174857030407831584),(848,1144032512986611838),(849,1013431426489106600),(850,963850593599782998),(851,572025878663061551),(853,572024230469156911),(855,572014334193319983),(857,32040260898990309553471508),(862,4686035980413802225696),(863,1842018981268160520),(869,572019281996062790),(870,549493036313624595),(871,14942295096402295554124),(872,311992928795593607100215164950),(873,8194355953691415560143200380420102),(874,59380540940324),(877,572025879736918108),(878,68726255427661),(879,4686036006804833181781),(881,1843419),(882,563003285440143392),(883,307042076661112988414421516332),(885,563012082607079492),(886,123709421158563),(887,18279035134983241956655650267629731884),(891,4026966036),(898,508963938873499696),(902,14899929301),(903,1035951623716372582),(904,981902929958592674),(905,1787965339506835479),(906,4685968424769251753998),(907,69825900986415),(908,572025875709927444),(909,16979460183),(911,62126769553425),(912,139103255052384),(913,4612190472168892964884),(914,4685968442364458082324),(916,68723436593172),(923,1148557008301646014),(928,562985691710447648),(930,68725651234869),(932,77077544396111991228653718),(933,67),(934,138553766936681),(935,125358553505876),(936,9408875427566655619232),(937,58337607600934473249865883),(938,262470492037476332792856092678),(939,140204712845505),(940,46733606740021),(941,30225580730828577084637190),(943,1416251146015577968656245512340924377781076034),(945,32039670540121858879045636),(951,139103724535895),(959,441403896880578610),(966,69827377619015),(972,5838544903),(977,62126769430560),(982,9445872500154570506385),(984,3984965149814423953453),(986,1841981044291584004),(990,1148517422460141730),(991,69827377741886),(992,51682885672982),(993,563012082606710829),(994,46733271146546),(995,5704745013),(996,1148538314254712982),(997,46732801212438),(999,21103786607843360405955800022187941920),(1000,5838733332),(1001,9335065910729732423820),(1003,999920077381402771),(1005,4161183766),(1006,4612194982366663966756),(1007,123617277219031559224901678),(1008,1134995625105686592),(1009,495453140528439366),(1010,262472306053458114634320543810),(1011,20771479608897131142536888386639151108),(1012,508967237945262128),(1013,37480611406061045989883941),(1014,15503909030),(1015,127008090284182),(1016,69827377872990),(1017,17614238573116593933007782423428120580),(1018,954862636805177428),(1019,1013427578131185728),(1020,869296994543485073),(1021,105014165512252),(1022,69827176415297),(1023,69827377741889),(1024,869296994543542434),(1025,3557064724),(1026,20771337592412197324946041076980236332),(1027,6494015112451868573746),(1028,53332421566486),(1029,572019281995890736),(1030,262470492037476332793191841836),(1031,968383332164452484),(1032,4612194982366664163396),(1033,572019281996005438),(1034,15101239429),(1035,118761551667347),(1036,69825498669118),(1037,46733808001044),(1038,8523287566048020906046),(1039,69825498636353),(1040,118761551667348),(1041,963839047049715798),(1042,69823350849574),(1043,414377898989232148),(1044,999903583431557262),(1045,2271904730338006202848682145497134),(1046,218257487486980),(1047,1013423728363749521),(1048,4026966052),(1049,68723839246356),(1050,563012080190726176),(1051,572010484829143110),(1052,16980336855),(1053,69823350833184),(1054,57181517258799),(1055,4161183782),(1056,69827377856604),(1057,69823350874150),(1058,69827377725500),(1059,53332622934081),(1060,572025879736623164),(1061,1153027619828400290),(1062,508960090515308561),(1063,572024227247915055),(1064,68725181521973),(1065,309519165886895822622364745772),(1066,68723839295520),(1067,572019281593229374),(1068,8191322751507100082229),(1069,68726054076475),(1070,3914970574576034927205941131452465),(1071,1148531717184946326),(1072,5704687652),(1073,121510330744965),(1074,7084360464604760604757),(1075,563009333223923732),(1076,8302034753247485034656),(1077,10133946421),(1078,16980386011),(1080,382843355278901268),(1081,33854018585804027250196524),(1082,46732801359908),(1083,4685968437415044956180),(1084,8707709976289488437393),(1085,161635055099923),(1086,69825297104947),(1088,7121298997547969544253),(1089,7121298999747529744529),(1090,3557081110),(1091,4612235519711716900941),(1092,563017031214735452),(1093,9445881505701604622486),(1094,990909028627644563),(1095,1144031964371361887),(1096,140203706269883),(1097,37480611406056647406305300),(1098,563017031214342189),(1099,1013430876867526816),(1100,123314603042287727034376258),(1101,495453140528291910),(1104,59927746158624),(1105,127008694296791),(1106,17114603713),(1107,563003285574426692),(1108,1751958533525987372),(1109,69826371133531),(1110,68726725238869),(1111,4686022496006420889647),(1112,9445746394417000456352),(1113,30226281734124973664026628),(1114,9445746394417134698656),(1115,9445746396066469306528),(1116,563017031214735420),(1117,172884213875458018691234231915361341915180),(1118,563017030409134125),(1119,1035944471051493460),(1120,9408852906269715513494),(1121,936845490791792785),(1122,495453140528439334),(1125,572019282331623472),(1127,999917878961782916),(1129,8275537589216073184804686313168962),(1130,9445881505701738938530),(1131,4169459613798752854093),(1132,1008905279020638229),(1133,62129588469808),(1134,563007134804615245),(1135,5838979091),(1136,507923),(1137,17593662578695),(1139,53332421550148),(1140,572010485097603104),(1141,4685981960860726730799),(1143,37480611392548597437677612),(1144,35737282281494),(1145,140202229817551),(1146,572019282063188035),(1148,4021768548371941965830),(1150,8523227183),(1151,7674638256168252833925),(1152,936845490254913669),(1153,1148557008100139198),(1154,1153061705292939440),(1155,139103656788052),(1156,495453140528414767),(1157,508960090381459488),(1159,138553901154409),(1160,123314344747336099095494722),(1161,8322211925),(1162,563003285440167968),(1163,16912310332),(1164,572025879736918076),(1165,32038895677780574549164076),(1166,68723839246372),(1167,37783101295547713162223652),(1169,38085074315869460290191404),(1170,8389484636),(1171,14497276039),(1173,1315106072478261252),(1174,69827176046639),(1175,139103657705574),(1177,2150173131189781296628164591108116),(1180,454892702778163205),(1181,572019281996062765),(1182,122060220833942),(1183,18777455061154226417482989511427604516),(1185,88255274419400942188396548),(1187,3689691126247949647876),(1188,68725651284027),(1190,1004420927289540672),(1191,139103657795686),(1192,562985691106377760),(1194,262473817100029646078455365636),(1195,3837386691975785865248),(1197,1135029716073300092),(1198,563017030140936269),(1199,468429892825489444),(1200,11275305044),(1201,8523702366),(1202,69825297129531),(1203,508963939410526255),(1205,418872699906048006),(1206,7181500496),(1207,15973802199),(1208,5839044627),(1209,572024229395554336),(1210,563012082741321796),(1211,572025876515348512),(1212,4612172464368527114300),(1213,127008023158934),(1214,633902377437149884406499500192),(1215,972895727079120967),(1216,572024229395554366),(1217,309519165997544756919495245870),(1218,69826370846779),(1219,69826572197905),(1220,69827176546369),(1222,14905446628856040955950),(1223,571992890025566240),(1226,127008492937429),(1227,1040450275608494216),(1229,122408425186410819356295234),(1230,119688342092277903713206338),(1231,1004420928631717972),(1232,7423673909982550660257605573017646),(1233,563003286044188704),(1234,7121289990347640266801),(1235,81919992356949),(1236,37783101295547713162223684),(1237,62128917061679),(1239,563017579627978772),(1240,4094124070),(1245,1153061707776245966),(1247,20937633108370245921905885530626293826),(1248,38388006967750141496008737),(1249,8117490733720645304465),(1250,6493974569610130817159),(1252,1134986279256858657),(1253,3837386693622905561120),(1254,549493036985049138),(1255,38387195225429858958237718),(1257,56629211316271),(1259,2150190453584585924434242635448324),(1260,98531513050719486512644174),(1261,279808000370424893023302664236),(1262,292766964148076561),(1263,1148538315999994054),(1264,55531511914501),(1265,563017030878896181),(1267,122106193763037305243082784),(1268,4685981960860727042128),(1269,572025879736934494),(1270,15302197353),(1272,297273313494040598),(1273,4169450606599229276177),(1275,97926681165491703145660485),(1277,15436415081),(1278,572019281391935567),(1279,7181500464),(1280,69827377856572),(1281,508966138433806372),(1282,563000535318634528),(1283,69827377872958),(1285,5839142982),(1286,53330676203540),(1288,120960776315013),(1289,1013431976714756241),(1290,8302034753247350358161),(1291,17114652879),(1293,7231862348606625349765),(1294,30830043577577798159613956),(1295,129757741752484),(1299,62128917299217),(1300,118210788769887),(1301,67076786634805),(1302,15101255815),(1304,572025879736934462),(1305,8302025731202339782804),(1306,1031448024491663508),(1307,1013430876934627488),(1308,69823350931504),(1309,1013431976714764496),(1310,1013431976446238865),(1311,69823350849558),(1312,69823350874134),(1313,69824827367477),(1315,7674768869354546274440),(1320,563003284097843253),(1321,51682885287958),(1322,9335034403677772824780),(1324,139654017433777),(1326,314468809833471633322033012780),(1327,572024227046481959),(1331,563017029805056045),(1333,563000534513369133),(1334,47834259144711),(1336,572017632124526614),(1339,1004372544080191591),(1340,572025879535558743),(1345,508960089911697440),(1347,3099395315890183536646),(1349,572010485164728385),(1351,114905475432480),(1353,53330676514864),(1354,6308945939),(1357,4169432590551519699012),(1359,5838782483),(1360,563017029335531597),(1363,53332421533776),(1364,508963937866604583),(1365,20605326119329653072614739004164243522),(1366,14757823148216879308818),(1368,35738154803217),(1369,55617266090229096805867612),(1371,69826370846742),(1372,2435145868011806728196),(1373,2576128491667288936085707345477676),(1375,1013429776952729733),(1376,53332622811168),(1377,4169432591651232735311),(1378,117662039179350),(1380,1747451633954234372),(1382,572017631654699070),(1383,262474421489161483201370275844),(1385,69825901010991),(1386,46733808074805),(1387,262472305979671137239970709570),(1389,2576175536713549185944262510354485),(1390,4686022496006420889679),(1392,13503521126143398363185),(1393,5838979125),(1395,563003285440184340),(1396,499956188252192790),(1397,127002116546625),(1398,572013783363862550),(1399,508966138500735024),(1401,30830043577577798159638532),(1403,4612176961917619044372),(1404,4169459613797343174701),(1408,5839044670),(1409,37480611406061045989883948),(1410,279807395833728110513388732462),(1411,1148557008704381135),(1414,454899300049461268),(1416,17614360195764928003663795611616059396),(1417,2150190453584585937947240675246101),(1418,32038969451239472898433028),(1419,69825498636358),(1421,68723436593188),(1422,572024229798355023),(1423,123709488275664),(1424,68725584339012),(1428,8302034753247283642528),(1430,68726725025851),(1431,53881573187643),(1432,1013431976714739857),(1433,7181320242),(1434,68726725271643),(1437,68726724976693),(1438,18777495616067495222851165422361100332),(1440,572019281391763503),(1441,7305658333200229924999),(1442,69825297096763),(1443,1324114368627269655),(1444,21104030014093391959346481739516624959),(1445,2150158270771006118243477641109550),(1446,1216014784571498502),(1447,4169459613796068098093),(1451,16912310364),(1454,12886417461),(1456,1819512527936544812),(1458,47834259169287),(1459,9408875427564709216406),(1460,15436906601),(1463,563009333223759925),(1465,468430992873914404),(1467,67623992074276),(1472,2535563671855448907461402672087084),(1474,38085074315869460290175015),(1476,2555846079644937008643969332379670),(1477,62128917282833),(1482,69820151979125755559075862),(1483,4169459613798484017169),(1485,932341890627543176),(1486,88255274473445787856699396),(1488,4169450606599229415441),(1489,62126769537041),(1490,990879888884990013),(1492,37480611406062145702838309),(1493,77379554359467531004379298),(1494,311994441502579288907440308268),(1496,125359358812256),(1498,932333093527847048),(1499,508960090515693600),(1500,2150098845719558045365482201071620),(1502,932340241360101512),(1506,126458870440032),(1509,1000293939306801620495058288684),(1510,8302025743848468381841),(1514,508963937866588197),(1515,436884902143975441),(1516,3837377684773577949189),(1518,32989308690452),(1520,572013234078015492),(1521,56080931921940),(1522,127002116628567),(1524,69825095983126),(1525,292763115857379348),(1526,756683909819277361),(1527,51682885386247),(1528,53330676531260),(1529,139101106503744),(1530,139103254085719),(1535,14905541226988338266156),(1538,14905478176593689411616),(1539,6308978775),(1540,110621398472192531379150926),(1541,119860794556561),(1542,1842008535035191302),(1547,486445941138726917),(1548,126456722956352),(1549,1035953271506542656),(1550,2515281263461055152098503842873376),(1551,125357211328576),(1553,123706333732928),(1554,1013430876934627473),(1555,4169459615997977272337),(1556,4685981960860659458085),(1557,1013431976714764433),(1561,2515281265576933626857288125284398),(1562,33853833920188962826453008),(1563,139649251549247),(1564,8523595835),(1569,1787965339305558020),(1572,116555279818836),(1576,122060287959247),(1578,15101255887),(1580,139103322169537),(1581,17114554581),(1583,1010196854899879905402200621122),(1584,32039928803546090067722260),(1590,963875880353570880),(1592,18777536198221792417160497933645725740),(1594,562985691106394148),(1603,269902968640626434002379194434),(1606,50583239294995),(1607,50583239565331),(1608,15089995133836673368108),(1613,8523726907),(1614,91881941247319434204643361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719986 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226431782790f89 0x15942c08583020e 0xaec38186f506ee 0x1bf2083c50700e6) (w 0x140438481070372 0x302a083c503069a 0x4fc08188c30242 0x54436481410826)) (q (w 0x20e428d85948207 0x108c44381968243 0xd5c1d58aaa832f 0x20e409085950d5a) (w 0xc6437c81970e12 0x223c2b085670252 0x1bfc26a845308b2 0x1c1c3658527082e))) (q (q (w 0x167418686f50e02 0xc742eb412180e6 0x6f2090c1210252 0xeac3da41b98d7a) (w 0x9cc42941bd9132 0x15442aa8b2d059a 0x1f721a6c1490e06 0x305c08a8a87004e)) (q (w 0x7d432880050b9a 0xc437c81810a06 0x5241d2839f069a 0x1626487030dea) (w 0x620c0c5030301 0x1bcc13880ef81de 0xd5e20e8492869b 0x50451e808b05cd)))) (q (q (q (w 0xb2a1bbc82f027a 0x15c43b643c18b62 0x15cc3b743cd8f5e 0x29c42d182ec87c3) (w 0x3f43b888bf156e 0x1dac624863d0ed6 0x15c41f0c3e10c7a 0x278c0e38b768827)) (q (w 0x105e13788a1059a 0x11e63ba84130ec9 0x11fe25285b907fe 0x11fa1dbc3bd076d) (w 0xef61df844702ae 0xef423b847108f1 0x642c587d2877b 0x4c04185891486))) (q (q (w 0x1d940ab8447179a 0x1cac23b877508e2 0x11ac1db87ad0b7e 0x111c1de8a15077a) (w 0x5e400c43b782ae 0x8fe11f801882f3 0x62078c23101e1 0x39c00c40eb81d6)) (q (w 0xef62bc801881cf 0x62127c24f0031 0x5f400c417b82f6 0xa5614a801882fb) (w 0x6223cc23110c9 0x34c00c42838506 0x95612a801881a7 0x6223fca330031))))) (q (q (q (q (w 0x8c446c44859566 0x13363de8018896f 0x6213ec27d0031 0x8c40ec411b8236) (w 0x6de11881b683b3 0x6201cc0390031 0x66400c42318b16 0x13763fa80188333)) (q (w 0x6207bc0f70031 0xab400c40cb8196 0xbdc40d89388033 0x8400f8870855b) (w 0xecc23a84a485ef 0x232c02f877a88eb 0x2eac16e820114b2 0x167436c828f0562))) (q (q (w 0x16fc2cd85010f02 0x1bec14d880680bf 0x12940eb81d30652 0x17c52a846b0952) (w 0x99c0b6859b005a 0x11d411387c710c2 0xb62df8765088e 0x121c01680370a89)) (q (w 0x97a016c1590156 0x20fc3558a3101f2 0x16d201bc57b0fb6 0x19404d809d1016) (w 0x17e0878111029a 0x4740d0806f0d49 0x50409e820103aa 0xdfc296844f0ab6)))) (q (q (q (w 0x2b6c2c683f306f2 0xf6c04b83c5084e 0x1434015814d07b2 0x17c079882d0036) (w 0x174430985f50c0e 0x1e0401b829b0552 0x1d0c3be82bb090e 0x9b411380e102b2)) (q (w 0xb424e87c704ea 0xde3b2886102da 0x1b4407984771115 0x16f415a82dd043a) (w 0x99c13a80370a8a 0x1df415d82270f8e 0x1d940ac802d093a 0x1f944d3811a806f))) (q (q (w 0x2a843a186d90efa 0x1efc12483850ad6 0x15ec3b284870b52 0x56401b827d0a8a) (w 0x17e016849d0db2 0xcd2032c0d50235 0x4b424d84990066 0x200410e811f00ae)) (q (w 0x106416b88830462 0xcfc110811b00b2 0xa6c016849d0576 0x444031824f0552) (w 0x9f42a2805f00ca 0x1d9436c803702b2 0x1b6c09a877880bf 0x1efc1c287e480cb)))))) (q (q (q (q (q (w 0xcaa04dc57b0b52 0x126c24c803300b6 0x1d4c02b812d0272 0x16407980cd038a) (w 0x220c20c811b0462 0x107c213809b0536 0x121c3be874300ca 0x9f42a287810442)) (q (w 0xb424e86d902b2 0xdc127805f0eca 0x1e0409a87791172 0xdc13e85450af6) (w 0x564016849d0db2 0xce4168110805b 0x4a016c02d0df5 0x275a01bc4390892))) (q (q (w 0x24b45a540579936 0x2b742ac8b3504b2 0x221c3f88a071402 0xc7433540598af6) (w 0xffc056805b87fe 0xecc207405f8e6e 0x2034179881080cb 0x26e28188ad1702)) (q (w 0x2da04ec3ff132d 0x11bc25380651146 0x2de13587de815b 0xff45088c5110c5) (w 0x47e1fe88f28237 0x4e650880e90689 0x2c7a0e9c50300b1 0x284434541d78772)))) (q (q (q (w 0x5a074c0e907fe 0xc1400887d708ce 0x3a414c8c5507ba 0x1e9200bc3ff03ae) (w 0x1e9c3d487950db6 0x75e030873881d3 0x4c388846d07dd 0x10f421983ff001a)) (q (w 0x2e541f54017802e 0x13b4176422194a6 0x4ac08e801084fb 0x16d406a803b057a) (w 0x246c302822717c6 0x99c2ad81c90c1e 0x2104500841906b6 0x117422d89830972))) (q (q (w 0x88415482a70b4a 0x1cfc3b6874f044a 0x3f424385870df2 0x9f43b5872b02b2) (w 0xee3b287710af6 0x3f411285a50441 0xa6653c8346851f 0x1dac39f876d051e)) (q (w 0x1d9a15ec57b04fa 0xaf45f28aeb0076 0x15ec3b2827d0ed6 0x72c3d8403b8ee2) (w 0x25bc2928a0684fb 0xaf63b5803b0546 0xaf426488bf140d 0x11bc4be42bd8546))))) (q (q (q (q (w 0xf6c0b4825685db 0x8a12bc57b0846 0x8e10a8089074e 0x22b2044c9731019) (w 0x1e02182c3390a2a 0x22a456443298a4e 0xd1e1788a1a868b 0xece0f581ef107d)) (q (w 0x165c2bf850302c1 0x23e21dcc59314d6 0x12fc4018b7301ae 0x89c25584eb10ea) (w 0x107e2b28590881f 0xd2458b89cf17c1 0x3741a4c45701fa 0xc3c44d83e48867))) (q (q (w 0x1f9a1f2c4550a52 0x115c538443d803a 0x119e1da801288b7 0x2582235c1290de5) (w 0x2ba4580446d9226 0x15ec07e82a31312 0x6e4163447588da 0x12662208c248373)) (q (w 0xbc43ee83030dfd 0xd3412a83dd02da 0x5145d1895104ce 0x9565f686f308da) (w 0x110409486f30e0e 0x5c37d84990d5a 0x1541de43038336 0xf7451a82f10dfe)))) (q (q (q (w 0x15609486f30d46 0x15406a81430fa1 0x11b418187070336 0x128224cc0170df6) (w 0xc0c351849908ee 0x1c2c0c08a008933 0x66c02a834d0932 0x11b409483030e0e)) (q (w 0x1ab202ac0170df6 0x1bcc02a83bf04aa 0x1c1c18186a30252 0x15600b86fb0336) (w 0x1520c0cc071055 0x7cc41540558802 0x11d44b2841d101a 0x1e3409486f31516))) (q (q (w 0x1a9c53c86f50e06 0x15437e845712ba 0x20aa094c46d0af6 0xfec24a8701000a) (w 0x1bd4381814908ea 0x115c4ae86a714f2 0x3ec235846d0af6 0x4a441b83eb0792)) (q (w 0x1602a86fd08ae 0x115424a837b06a5 0x1403986f30292 0xa5a07dc0550dfa) (w 0xfac00e81130086 0x2b0420e834101fa 0x1bd43818a950926 0x1cc379814908da))))))) (q (q (q (q (q (q (w 0x3ec02a86fd000a 0x35c4eb825e8087 0x27c41138885082e 0x13cc034412991e2) (w 0x5245b0880d0bbe 0x281421287f28337 0x23c4258819b0592 0x74089879913e2)) (q (w 0x11b41e786f50e06 0x1403986f30292 0x1bf4021845101f6 0x1bca002c0fd00aa) (w 0xd4437f4043853a 0x1a2400e8575017e 0x24f41fb870101e6 0x1bd438189950236))) (q (q (w 0x1600286fb07fa 0x226410183a10429 0x113c1ab84951582 0x174430c861b000a) (w 0xb340f084170086 0x1bcc138814914a2 0x1bf437a870300e6 0x25dc044400580aa)) (q (w 0xb34212841d0396 0x21144f18149109e 0xd5a021c57b04e2 0x10c235408988a6) (w 0x1bd402a86fd000a 0x11244e140058e06 0x4ec00283bc80ab 0x3ee23886fc800b)))) (q (q (q (w 0x16b208dc8990aad 0x4ee2ce8527186e 0x82c11b81cf0ab1 0x9a45ee419b84de) (w 0x80e2b787088397 0x80a12ac70713d6 0x1437c81491346 0x95403983038de6)) (q (w 0x5742378b28869b 0x1c1c3798ba30d5a 0x1bcc5d186ad077e 0x9c409a415d8e0e) (w 0x15bc38486f302ba 0x1bf412a870b00e6 0x2c37d415d869a 0x1be41a686fd02ba))) (q (q (w 0xa945a0415d800a 0x1f4075812e84ab 0x1be4211884681d7 0x71c418434d800a) (w 0x25bc29287f086a3 0xd4e2b7870900e6 0x108c42085490b4d 0x1bec2eb800b0dfa)) (q (w 0x15bc384857b06a6 0x1437c80730e0e 0x2c1a686fc86a7 0x1437c86fb1226) (w 0x194029434d8de6 0x14e18e88a307fe 0xd3402983030df9 0x5760ae870106a6))))) (q (q (q (q (w 0x116442088871691 0x1c1c2bd8a0708a6 0x1bd43818073051a 0xc0e00286f90846) (w 0x108c18184790269 0x149437e856f0e12 0x1be40ae896f00a6 0x2bdc29e4303800a)) (q (w 0x674163434d81c2 0x1be43e38134833b 0x149c02c858d000a 0x1c0437a87030e0e) (w 0x9941eb43578606 0xe0426d84d50ace 0x225c032840508be 0x1be41ef86f51846))) (q (q (w 0x1c0c3078675000a 0x185c4cd8c370dfa 0x221c51882590552 0x167437a87030a4e) (w 0x21042bd859303a2 0x1c040ae83570e0e 0x19144ec43578606 0x26142d4860f0ac2)) (q (w 0x24b40ef829e8793 0x80e1ab8202853f 0x1c121abcc23112d 0x80a1ebc37d15f2) (w 0x4d2101c30313f6 0x1bcc384830390a2 0x80c03980050df2 0xc0c37942038ade)))) (q (q (q (w 0x2c37e845700e6 0x80c37d891302ba 0x1f6a0aec0050df2 0x3182101c83f0092) (w 0x384181c3db06b2 0x1c0c0a4849706fa 0x1437c815d0832 0x57420c8847026a)) (q (w 0x158c53b853486b3 0x159c0cb43fb8a4e 0x27ac58e875f08a6 0x14244b787010a4e) (w 0x11342bd884103ee 0x1bec146856f0e12 0x106425786f50e06 0x1674383848702ba))) (q (q (w 0x1be41ac86f300e6 0xd4c1d74197800a 0x1bcc039819708ae 0x65e00286f906b2) (w 0x1bf4002800b0df1 0x10dc2ca4353832e 0x65c37e815d088a 0x1424499872486b3)) (q (w 0x1cc38388410a4e 0x1c0420c86f50e06 0x1be409a80e100a6 0x5742238709000a) (w 0x65c37e835906f2 0x1c2423c83530df6 0x106400286f9088e 0x4d40cb86fd02ba)))))) (q (q (q (q (q (w 0x57636f870880a7 0x111421b871106dd 0xffc02980050d92 0x65e23783ff1476) (w 0x1c2427485030abd 0x2fb445182ef0e02 0x65c1ce83bf00ca 0x1c1c02986ff07fe)) (q (w 0x65e2ce80730de6 0x1c140f782591609 0xd3c166855f0aba 0x302a0f7c149092a) (w 0x1c240f78bed1072 0x27b424b84230836 0x1c1c02986ff0dea 0x167403986f30292))) (q (q (w 0x1437c81970dfa 0x2fc2ec42ef873a 0x8045f6820f1186 0xfc20d81bd03de) (w 0x1f2c5ec81150d66 0x1bd438180e1062e 0x1437c80530dfe 0xe1430a40bf8292)) (q (w 0x6f42ed84950aae 0xfc60b841b00d2 0x2a0c08781150d66 0x27b405f80aa837b) (w 0x65c37e82ef00a6 0x1c1c2ce80730de6 0x268c0fa89be83df 0x52454185030a8e)))) (q (q (q (w 0xbbc0f7870885df 0x1cc37981970dfa 0x1bfc37a87030b3a 0xf7c00286f900a6) (w 0x1f3c54740738e0e 0x2a0c37a8703017e 0x27b405580050df2 0x1c1c039870b00a6)) (q (w 0x1bfc00286f902ba 0x1cc385870700a6 0x12ac29380c2817f 0x5761cf8a5c8187) (w 0x1bd438184950b5a 0x1bfc1a18a8311d2 0x65e00286f900a6 0x7be03988fd0e15))) (q (q (w 0x27844168a5d156d 0x14c37f86f50e06 0x1572177c0050df2 0x2034177848903de) (w 0x65c22c899d1936 0x1bfc37a87030686 0x1cc38588e900a6 0x2fc379828d1506)) (q (w 0x65e38380050df2 0x8b41238b470491 0x10ec05484d885df 0x1ab41cd82530206) (w 0x1c244f9855f01a6 0x143c13e816f0562 0x203449f8b05038a 0x1b2422785a505de))))) (q (q (q (q (w 0x1bfc1ef80c30242 0x1814297852500a6 0x1c0c0cb852d0c2a 0x23a437a87071506) (w 0x1c2c05f86f3051a 0x2a600286f900e6 0x152c25e83d30379 0x2a44268493092a)) (q (w 0x1bfc37a8703032e 0x1be4146870700a6 0x2a605f86f3000a 0x152c0de80df1885) (w 0x19442b4884d092a 0x2a0c474856112e6 0x48429284e70306 0xa3406187010152))) (q (q (w 0x1cc38580bf0de6 0x14c37f83df0e0e 0x1c0c37a80050df2 0x40c2d282468207) (w 0x48429284e70306 0x1cc38580c30e02 0x1c0c37a83df0e0e 0x14c37f80a90ad2)) (q (w 0x1bcc00286f9051a 0x230c35640c3817e 0x155c100820d073a 0x29741548b050ab2) (w 0x30c2d48c9b01a6 0x2a42b0831712e6 0x1bcc14688e91506 0x1bfc37a8703017e)))) (q (q (q (w 0x1cc385870700a6 0x842054c0050df2 0x15742ab81ef0a0e 0x1c0c4cd848d0c42) (w 0xa3446b81470dea 0x1cc38581490de6 0x2a402986ff0e0e 0x41c06988c2817f)) (q (w 0x302c2ae85570402 0x1c1c4e087091072 0x51c35680530dfe 0xa3405f85a70ac2) (w 0x1c2c05481490de6 0x16041a1815d00e6 0x2fc2d385ad0ac2 0x1bfc37a870311ae))) (q (q (w 0x1cc385870700a6 0x2a40a486f3051a 0x94c00c87f8817f 0x1faa061c6c901a6) (w 0x38429e8827168a 0x123c2a588410186 0x1be40a386ad0e06 0x2a40a486f3000a)) (q (w 0x1c2c38380bf0a5e 0x5bc10840c380e6 0xc5c08384bf0abe 0x1437c80530dfe) (w 0x3ac34441038de6 0x188c148810301a6 0x106421189110e12 0x1bd438180c30922)))))))) (q (q (q (q (q (q (q (w 0x1b240a386ad0182 0x1437c828d0286 0x14b405481490de6 0x1c2c38380bf0a5e) (w 0x33c46140c180e6 0x20c097812d09b2 0x20e421d8c0b0b2a 0xe6c44487090522)) (q (w 0x304227859f0916 0xa3409080bf0a4a 0x5240a386f30d5a 0x1bfc36480a90286) (w 0x1cc385870700a6 0x111c36d87088153 0x2fe02986ff0832 0x1c04451806506ad))) (q (q (w 0x1c2428180590a4e 0xa3405f84a30b7e 0x1bd438182bb02be 0x1c2c38380530dfe) (w 0x30605486fd00e6 0x193c29689ed00b1 0x140c37a87031796 0x30e38380530dfe)) (q (w 0x1f92067c05313d9 0x30ac5f680c306e2 0x22b4596842701f6 0x1bd438186db03e6) (w 0xffc1ef80050df2 0x30437980a90dfa 0x14c37f8503019e 0x1cc385857b0e0e)))) (q (q (q (w 0x1c2c38380bf0e12 0x2fe05486fd00e6 0x2fb41ce81450781 0x113c61584a10d5a) (w 0x19444b40c382a6 0x4ec38088a301f7 0x2fc22381530186 0xffc06086f3019e)) (q (w 0x1cc38580a90dfa 0x38c15640738e0e 0x2fe0e884c48153 0x2ca060c58d07b5) (w 0x244c07e87c108aa 0x1cc4f685d68167 0x3a002c00500a6 0x15c43ba400f886a))) (q (q (w 0x31643c2863d00a7 0xb2061c8a500e7 0x15c462c80c307c2 0x33e10b80048187) (w 0x2872081c20304bd 0xa741aa41078406 0x3f457180d7125e 0x161c1e6874b03b2)) (q (w 0x297c41f41218c7a 0x108c433412d8552 0x3d407c85c68277 0xb4402085b482bb) (w 0x17e4301815d110a 0xf545ff41979256 0x18f43c241bd8552 0x89c0cb41ef8eea))))) (q (q (q (q (w 0x2dc496898e841b 0x22432783410372 0x2262bd814b09e6 0x120bdc17b0009) (w 0x148411f41a7834e 0x5e60bc80048373 0x120c8c1910009 0x113c61c417d82fa)) (q (w 0x67e0cf8004842f 0x244a0c7c18f0009 0x13b40184253914e 0x68e0d1800484fb) (w 0xa36150829d1629 0x176212cc2591309 0x43c08a80f501f2 0xbbe1c28872855b))) (q (q (w 0xd0e2b2887d1312 0x1721a9c2a90d55 0x14244f4405d86ba 0xd66118812e86af) (w 0xdbe35b800b0d69 0x4aa1cdc1490d71 0x1ea2095c11d01ce 0x1eec3dc879f12ea)) (q (w 0xd6e1ad8ad6875f 0x10c20d0c1a10009 0x244c1e643c19226 0xf4e07784dc879b) (w 0x2b0a1cdc1450735 0x13ec0db43e189d2 0x109e0a78536836f 0x22c21c7c4fb071d)))) (q (q (q (w 0x110459844318802 0x2b61ff80ac886b 0x244a21dc4f71759 0xba406241c18382) (w 0x1036172840c818b 0x32a170c2e505c1 0x79414f4015802a 0x79623e87508197)) (q (w 0xbda0aac1550729 0x12ac333429f81be 0xba617483f285cb 0x1210ec21d0009) (w 0x88c002421f843e 0x93e12780048447 0x1210cc2190009 0x1ac002407780ee))) (q (q (w 0x1be037800480d7 0x120bfc17f0009 0x694002407580ea 0x6960188298800b) (w 0x9461658251058d 0x2b5214cc3b31211 0x3841a684bb0182 0xbde4968c348183)) (q (w 0x93411681eb0685 0x210423242498492 0x1734104434383ea 0xe5617289cb069b) (w 0x2c5c4ae83830301 0x15ec22b86a714f2 0x262445e82488303 0x1dca124c57b0546)))))) (q (q (q (q (q (w 0x7c11d403b8076 0xaba088c0dd0222 0xd7c17d42af8ad6 0xe6c08a435f87b2) (w 0x1fc10f88fe8707 0x150c64685d280ff 0x11160c181a087e7 0x1d92224c42316dd)) (q (w 0x3bc0dc444d88e2 0xb5c24f82d88373 0x282c268888485b3 0x6e2235c56701fa) (w 0x76449741b9849e 0x9c0bb446d87be 0x35c115823a88eb 0x11e64318a108457))) (q (q (w 0x11e44ef84390245 0x15d43b34123823e 0xfec2b6443981c2 0x204c4bf80b087f7) (w 0xac014880288fb 0x124630786588913 0x126628187c31676 0xfa61f4838107cd)) (q (w 0x1caa24dc06b1389 0x100426f449f8186 0x11cc23480128947 0x1caa218c4310946) (w 0x724334446998da 0x37c17d8b2088e7 0x128e1c087e285f7 0x129e42f87c90025)))) (q (q (q (w 0xa2a254c1b70f5d 0x10243bf44b197d6 0x13462b08124898b 0x14f409d857707b5) (w 0x4a26cc42301c2 0x2e405d8083011a 0x10dc55f807e811b 0x424132824c80ff)) (q (w 0x1cdc3fd82ec8173 0x1e42049c5b90126 0x33c26642ed8eae 0x251a16bc2d7043a) (w 0x14242448567024a 0x148416b44378182 0xb5e15a824f02a2 0xb7a26ec48907b5))) (q (q (w 0x93c2de815f0a42 0x10942c68c7085bf 0x83c5cb44df883a 0x255c488895489cf) (w 0x89c5ce84ab024a 0x1e8c3d244ff8e96 0x13fe5f5861309fe 0x13fc27a8ba10f55)) (q (w 0x3d441685f9052e 0x43c156815d007e 0x3842868759022a 0x2d8227fc74b0292) (w 0x80427582cb0f42 0x17e42e981a7173a 0x5b407c80f500c6 0x1f2c5f5811502ba))))) (q (q (q (q (w 0x524070850d10c2 0x2d743a5822709fe 0xe14251817689ff 0x2e2c51385f91222) (w 0x3d4156815d052e 0x454087850d007e 0x21840e680e10e96 0x60c0cf44a38f8e)) (q (w 0xa6c15b883f043e 0x3cc5b3419f801a 0x14462c3810b0a1f 0x14560928489128d) (w 0x2b9c1ed8c8d086d 0x144439d842310ce 0x51c3588077033e 0x89c39c84a30286))) (q (q (w 0x1f1c39a80e10e66 0x3064241886102da 0x43a21bcb5d09fe 0x143a27fc74b0e26) (w 0xafc03b87db033e 0x184c27f81430736 0x1d64137816d0906 0x12dc4e987c710c2)) (q (w 0x10dc3c587890e5e 0x17a1cdc22716ba 0x1b8c07d405f8b72 0xafc435443782a6) (w 0x184c04884ff1182 0x9bc4e981530dc6 0x21443e387590f4e 0x17c254822701c2)))) (q (q (q (w 0xe6c1ff846f001a 0x10dc62a82c08953 0x2c42160c39b0952 0x2a4c37b829d0416) (w 0x14343d1822717e2 0x35c27f420b8292 0x9bc13489d70c26 0x89c3d1850d0416)) (q (w 0x1cfc3b687710292 0xb043b3876b0e56 0x252453583548417 0x67c1bb841901e6) (w 0x37406b816d1426 0x89c37b883102a6 0x1dcc35a807716ba 0x1cfc3b680931746))) (q (q (w 0x82c3b883ff08de 0x24e160872b0ed6 0x24c138805f0ee5 0x17e10582c10e56) (w 0x1dec3be81490945 0x24e01887770f02 0x1e040cfc8511225 0x24bc42887a68417)) (q (w 0x24e049820b09da 0x82e39088510f21 0x1272049c05f0125 0xb063e382710ade) (w 0x28aa1bbc00b0ef2 0x275c1f9840b078e 0x4944b386d30486 0x1d6458682270f8e))))))) (q (q (q (q (q (q (w 0xddc05484ab01c2 0x1df4387874b0b3a 0x1e021bbc00b0f02 0x2c1bb839b89da) (w 0x24e02f80930e1e 0x1cbc60d84d90939 0x24c3fb8469031a 0x3fc009409380be)) (q (w 0x9bc55885d881ff 0x1434089812101ae 0x1cfc07e863b0fa2 0x4860a487650ed6) (w 0x20cc31d850d0251 0x524090877301fa 0x1dac39f876d0ece 0x17c049872b0eca))) (q (q (w 0x4a603284a48243 0x111c23b886d02a6 0xfa423143778b72 0x12c2b1857d07ce) (w 0x35c1fa89d70cea 0x274c31d8111053a 0x3f41138ae31066 0x1db42ce83770ee6)) (q (w 0x1cac3b2876b0e7e 0x484243805f0126 0x17e049876b1892 0x4fc1da83bb05cd) (w 0x2d9c0fe81050176 0xb3414d82010b6e 0xd32049c14f058e 0x272c17289e101b2)))) (q (q (q (w 0x4fe02f80aa8243 0x43c122827b17e1 0x1914325862706e6 0x135c4ec81490312) (w 0x6cc0d684f709f2 0x9ee3a58031067a 0x14a40e8841b0dcd 0x139c5d08b8b1746)) (q (w 0x26ec5de82b683a3 0xade0a7800d0b66 0x7441a6c6c500ee 0x1c7c14e8c3283a3) (w 0x744255834d1746 0x5243d18a8312b6 0x167413d813f0b8a 0x1e420e8c74b00be))) (q (q (w 0x74602f81d10156 0x17c0e880ab0f4d 0x20344fb8b2083a3 0x125c104837d0c7e) (w 0x1e8c5418493106a 0x25242c38b570e96 0xd360a4827b8846 0x1bac015896706e9)) (q (w 0x1e8c10443758956 0x9cc0ba81490bfa 0x140c2cb89a90056 0xd36211834d123e) (w 0xade03b8483056d 0x280c1ba8ba30d72 0x4d43c38503165a 0x17141a6878b0f12))))) (q (q (q (q (w 0x74602f81d10b0e 0xc121a6c0ab0f6d 0x11941818b210052 0x268c3728a0506fa) (w 0xc42ce81490a8e 0x161c2118b570e96 0x5ec04280388053 0xe6197880f0e22)) (q (w 0x21603780750021 0xbc437080d30072 0x3642028b21072a 0x1acc1ce837d08ca) (w 0x5242a389a313c2 0x108c5ab80290dba 0xc42ce834d0b0e 0x17c0e8878f0e96))) (q (q (w 0xe61798a9a8053 0x1ac206cc0ab0e75 0x17142118b8b056e 0x1ce439780d90b0e) (w 0x4ea014c05f0052 0x140c1a140d981aa 0x151c4d1827b073e 0x2a0c055849d0846)) (q (w 0x1df4234805f0292 0xa401887770e86 0xa601880290f02 0x22b457788050abd) (w 0x1b8c04883ee83a3 0xffc006846f02a6 0x133215bc02904f7 0x22c04080bb0432)))) (q (q (q (w 0x4205dc0770b12 0x5405d82311436 0x2e8c1b783bf00ee 0x2cb4178816d06ea) (w 0x1de428189751406 0x127423b8153026a 0xc43be86ed0156 0xadc234877b0f02)) (q (w 0xa602f80310052 0xa402f813516d1 0x18f41cd892e8053 0x2ce0e080b2856f) (w 0x24a0e0c05f0269 0x1dc1ba8149133e 0x2e845018b2d0d6a 0x1da409f87730a06))) (q (q (w 0x1cac02f859d0382 0x1dac3b884ed0eda 0x24e13d80290ece 0xc34269816b0341) (w 0x18c54f89710306 0x1f4400e81130bd6 0x5f427680fd0c76 0x1c54a413f8e7e)) (q (w 0x1f4400e85eb0796 0x1da4003c2e501fa 0x100c0a483e5027e 0x1cfc395805f0ece) (w 0x1dc427680930eca 0xd1a09fc0290ed6 0xf4c00886eb02f6 0xedc05d80150ee6)))))) (q (q (q (q (q (w 0x1ad423b83bf00ee 0x1b5c0038143028a 0x13b41f084ab0e7e 0x17c09f81350ed2) (w 0x1dc404987650e56 0x2202003c0290ed6 0x69c0b68831056a 0x20a40fe88908053)) (q (w 0xa410e80cf0386 0x3415a848302a2 0x17e10d80108053 0xa4037c06f00ea) (w 0x5fc0ea81a08053 0xcd41f6880f0282 0x24e00982ff065e 0xcbc08283070021))) (q (q (w 0x120c049831910be 0x20c40788ba48127 0xda4263816d02fe 0x3c61b3836b06da) (w 0x3c400983910b6d 0x23400840f18906 0x235209fc2231202 0x24c10e80cf05a6)) (q (w 0x86c0f280f1027e 0xa415a848302a2 0x1c0378007001a 0x1be281813a8053) (w 0x51c09d80c10d75 0x25b2049c0e11392 0x128c28682ad0756 0xeec23340f181c2)))) (q (q (q (w 0x4fe03b813f02d7 0x86c0f280f10126 0x1843ab82b502a2 0x1bc3d3409396d2) (w 0x24c3ca80e10eae 0x14a4098406f80c2 0xbb413685030136 0x1bdc18b859912ce)) (q (w 0x1e2c3c484b70f0e 0xa45b4806100de 0x259a014c74b000e 0x20fc57389230ace) (w 0x6842dd8183093a 0x1adc1118077120a 0x99c0e6816d028e 0x3843e3886101e2))) (q (q (w 0x1674018877d0ef6 0x1d2c00380610576 0x19e43bd406f8052 0x1bc27682b7121e) (w 0x1be014800700c2 0x1bc3c4827d0eed 0xa600380610052 0x2c016815f0159)) (q (w 0x1c014806f8b7a 0x24e005802c8053 0xa404dc00d05ad 0x20f42ac4029800e) (w 0x9d42c689d713b6 0x8ac58d823701ba 0x3c627682271006 0x123c1d5850d0559))))) (q (q (q (q (w 0x1bdc394827509be 0x62426d413189da 0x14a41eb83810eb6 0x5f61138a2708ca) (w 0x56c04182b5094d 0x20c0aa812e8107 0x6840c1888501e6 0x1ad4111807702b6)) (q (w 0x4c406a823502fa 0x107421280f102da 0x1db4006859d0832 0x1dcc1ef84af0e7e) (w 0x1c03084ed0ade 0x652041c0290ed6 0x3cc0ee81410116 0x60c41f88851246))) (q (q (w 0x5b44cf81a1056a 0xaec2ce86f71006 0x1c11180290eda 0x13443ad408b80ee) (w 0x5561138a6b0b26 0xc3414d834b094d 0x61407984db107e 0x9b44eb83550766)) (q (w 0x22c06e80d702aa 0x29ac35a807702b6 0x15bc3b980831716 0x1d9c257873f0eda) (w 0xa43b584ed044e 0x10f2041c00700c2 0x18ec098848b01ae 0x552045c0fd09da)))) (q (q (q (w 0x79c0458a6b1246 0x18dc07e8ae30496 0xaec2ce856f0ee6 0x89c257873f0eda) (w 0x184014876b09da 0x1d9c0418765000e 0x9d40b040838052 0x22e37b88030e52)) (q (w 0x4c6262866f15ad 0x554535826d13ad 0x134c04580d70262 0x92c08881e7061e) (w 0x3f4571863908d6 0x89c0af80ad0eca 0x1dac276873f0eda 0x16f424384af00c2))) (q (q (w 0xaec041849f0ee6 0x275a041c029000e 0x140c24c8b3b11c2 0x33c14240ad844e) (w 0x16ec15a8291120a 0x5bc0b980ad0ee6 0x89c4b38125081e 0x1cfc3b682bb0b3a)) (q (w 0x13b404187690956 0xa43b5800700c2 0x452003c0070136 0x200c1068149003e) (w 0x2144070874b0f22 0xa626484af0ade 0x221414d80f30e91 0x120c2728183107e))))))))) (q (q (q (q (q (q (q (q (w 0x18c03b83828107 0x13fc4ff86128263 0x80441f82a1057e 0x4c40d181a70306) (w 0x1f1c40181cd02da 0x2d820aac0e10eb2 0x83441f84ef0f56 0x3e414f81830ba6)) (q (w 0x43c08a81a301ea 0x52409881cd02da 0x5545d887c71006 0x1d2c0148b5d01c2) (w 0x15bc39d40298992 0x1d434d413189b2 0x55618e81a307f2 0x18a42ac80c104f1))) (q (q (w 0x248c41683b303c2 0x60c41f88851362 0x307c398893902aa 0x7340b6894d0262) (w 0x2d7411387c71006 0x1ce439a87270b3a 0x1c014872f01c2 0xd82060c2c10053)) (q (w 0x11245b280db01c6 0x244c1e1854104a6 0x14ec3c040db8ef2 0x36e06d84ef0526) (w 0x1e8c071c4ff0c25 0x3840a4875909fa 0x1df43c08779044e 0x82c06080db0062)))) (q (q (q (w 0x136439d40c18052 0x1cbc234818d183e 0x4a2014c0290182 0x3c23b81530dc6) (w 0x214424e85b9160e 0x2c003805b0f02 0xa402d87f70052 0x6c02f400f800e)) (q (w 0x12bc3f68191041a 0x42a00dc74b0992 0x1f1c43a895b09c6 0x16743ab82270f5e) (w 0x1c007831d0576 0x140c24481968053 0x108c070813b07b6 0x1324014805f844e))) (q (q (w 0x1c007874b00c2 0x26bc1e88a2a8053 0x140c18b88670dd6 0x12dc176801b0f0e) (w 0x3c00380610052 0x289c11186b68037 0xad4481844f120a 0x1ddc3c085bb0502)) (q (w 0x1c0068913093a 0x12014c01b001e 0x17c3c040c1843a 0x1dda02fc6790e96) (w 0xa402f84b717c6 0x6e00384c90036 0x24a014c0e10275 0x1c007801b00b6))))) (q (q (q (q (w 0xb2a049c0ab0037 0x193c35f8b61013e 0x5243a583a10682 0x20410f80bc813f) (w 0xe9c04f40bd829e 0x1b142808878813f 0xe14100820f0aae 0x125420d84650e0a)) (q (w 0x36e54187af092e 0xe741d580bd0d89 0x5e409a874d01b6 0x34c14188d5010a) (w 0x1edc0a4895b03f6 0x24c2e2873b0f22 0x6c003800d0b3a 0xbea06dc74b07be))) (q (q (w 0xc0c406863f0aa6 0x28141cf82090c32 0x5242a387a30dca 0x108c5ab89490e96) (w 0xa1c59041298b0e 0xdf40698465010a 0x5242a389a3073a 0xc74094879b0dba)) (q (w 0x1c2ce8b57026a 0x161c3a583df0036 0x17f431441318846 0x15fc2cc82d504ee) (w 0x222425a85970276 0x307c48f89a90a06 0x4c439c81350e62 0x4c606d801b0846)))) (q (q (q (w 0xe7410780bd0d71 0x16bc29285570ab2 0x2ec428180d3010a 0x7ec46a81350f0e) (w 0x4c4397878f0906 0x3406d85870b8a 0x127206dc01b000e 0x4c606d801b0156)) (q (w 0x4a609480b30f01 0x4a42348135183d 0x4a606d801b0262 0x1ddc01881351761) (w 0x36e06d801b0252 0x26e06d801b0135 0x64403581051685 0x1e8c0e8406b864a))) (q (q (w 0x1d2c10782c9028a 0x16c00340db965a 0x6c09a41058136 0x133410c81648253) (w 0x1dc05d80bd0022 0xdbc23b8015077e 0x6c00680db02a6 0x1de428184ef0efa)) (q (w 0x24c24e87810252 0x26c00581050fee 0x20a00dc09b00de 0x1d92037c007063a) (w 0x1c00d806f03b2 0x1ca428184748107 0x180430c8b2d1636 0x2a4c34e8417040a)))))) (q (q (q (q (q (w 0x1274049c2710292 0x1cac03787650106 0x1dc43b3873f0eda 0x21ec2e6409b8036) (w 0xd422240bb8c0e 0x9fc079844b110a 0xeec04784a70026 0x4403e8901016a)) (q (w 0xad4111806b0636 0x10fc10d808502a2 0x3cc14d899f02a2 0x60c0c88885107e) (w 0x342ce896f0fda 0xd600d809b000e 0x122c2c98a671709 0x2d945f781130ac6))) (q (q (w 0x22140f38a1d0f32 0x2b8c3b980dd01ae 0x1d940ec8be301fa 0x13242ce8227006a) (w 0x1d9c39f876d000e 0xd604d82bb0036 0x2cec2b18b6504bd 0x140c3e188b90202)) (q (w 0x89c63a834504e2 0x2d62de85b28137 0x12c227809b0e56 0x2d94026856307d6) (w 0x35c44281e7143a 0x2f8c07e829b01ba 0x1dcc037876515c6 0x1c26482270106)))) (q (q (q (w 0x1dc401a873f0eda 0x1be05580358036 0x7d45968b3d0aad 0x1d3c292850311ae) (w 0x71409a85af0ed2 0x1e8c4cf81fb099a 0x52403785c50ee6 0x1c006859d0576)) (q (w 0x1dc401a873f0eda 0x1caa041c01b0ece 0x3404180db85ae 0x7fa041c01b006a) (w 0x63c15c808f0432 0x2dc34e408f8a7e 0x3f40a482cf11e2 0x13340e280bd073a))) (q (q (w 0x1c0068077011e 0x6c01a873f0eda 0x115422885d4817b 0x13cc3d18495059a) (w 0x1ad40a5820f0756 0x1dc439f876d017a 0x1dcc04187650ece 0x3406d801b00de)) (q (w 0x16c041c0350036 0x1fc008405b800e 0x87c040849b06b2 0x11dc00a84cd0506) (w 0x2ea00ac08f02ae 0x44c00e86130f32 0x51416487a310aa 0x5435a407f81fa))))) (q (q (q (q (w 0x34037877300fe 0x1cfc3b680070992 0x1d940418771006a 0x1caa003c01b00b6) (w 0x6c041800705be 0x11cc4914007806a 0x6e11786cc802b 0x146201ac4251215)) (q (w 0x1be2ac805b874a 0x1fe21182890275 0x2832019c0330c25 0x52411389d30962) (w 0x20e2ba8b688103 0x143437b82690101 0x10bc24b40818292 0x203c40b8710811f))) (q (q (w 0x47c1fe84790246 0x1c1fe83ef001a 0x2f641688848177 0xc9a05dc4830175) (w 0xcac02883690272 0xff418e897b0662 0x1bda028c00d05fa 0xbda06dc8030fd6)) (q (w 0x2622044c9770112 0x16b2080c4fb09ee 0x2c0a082c2a90766 0x2ea411d411f84b2) (w 0x253c3c441238472 0x54c41c88688253 0x108c39d413188e2 0x1a1a09cc72b0e5e)))) (q (q (q (w 0x81c2ae413b8432 0x56e346877482ab 0x1c520b0c52f1175 0x59615481e91552) (w 0x184a0b9c9670ddd 0x70a0bcc26d04ea 0x34158417d801a 0x636006884a82ff)) (q (w 0x9fa0cac00d0505 0x344674197801a 0x3600680908383 0x4c2048c6e30025) (w 0xb6a098c3ff088e 0x6340a8821d02fe 0x23843ac89d68387 0x22641ab41d1844e))) (q (q (w 0x1920f2c4531336 0x1b8c03241fb916e 0x3f41138b8883fb 0x16f40af843083ff) (w 0x316c03280ae82bf 0x82e04a89d6815f 0x65a107c14711c5 0x6360c681c3019e)) (q (w 0x2b3a0e1c5bd0861 0x3f458b81111012 0x86622b8a95044e 0x294a10dc82902f9) (w 0x87622b845b0982 0x26c210fc43317c5 0x9e430281af02c6 0x57407a86250b96))))))) (q (q (q (q (q (q (w 0x8ae0e6874b0216 0x1d2c309825f0179 0x89c1d98164817b 0x107456e864e82cb) (w 0x1b6c2818617084a 0xd2211ac57b04da 0x8e43b28775004e 0x92e11387c71062)) (q (w 0x40441d88fd0205 0x94e0a482a31086 0x17ba12cc51d0471 0x114c3ed8119105a) (w 0x160c61c82a704c6 0x35c41880270e96 0x30a208cc2270472 0x9c06b89d7039e))) (q (q (w 0x1d2c11388310472 0x73e0e48b4e804f 0x62a0f2c1e513d5 0x17e4256856d154e) (w 0x141c25f426382ee 0x844311864a84ef 0x9f649787a684f7 0x110a13fc5710f05)) (q (w 0x1d1453586130922 0xedc35a4281844e 0x262406187348507 0x13ec27b87b30f5e) (w 0xa1e061872c850b 0x1dca019c7290065 0xa1c3c14289893e 0xa460708052850f)))) (q (q (q (w 0x1dea149c41f0471 0x1e0a156c7a90176 0x98a158c7bb0176 0x211406e80d7091e) (w 0x89c2bd86f71062 0xcec60442b787aa 0x1e2a15cc655155a 0x1d12160c4f714f2)) (q (w 0x91a164cb3b190e 0x1cb2123c92304be 0x1e4a167c73d0176 0x462169c7770176) (w 0x89c58942d784da 0x80c5dc825885b7 0x89c35782a3147e 0xa2a12cc0d701ba))) (q (q (w 0x1eca145c22713a6 0xa4216fc77d0176 0x2fd43c842ed8176 0x89c07e889285e7) (w 0xbee5f9873a85ef 0x8f613a823d0525 0x28e213ac58108bd 0x1bda149c26f06a2)) (q (w 0x2c0c17ec83108ea 0x2cba17fc6130bfa 0x122c17583db0ca6 0x122406e86050c16) (w 0x80c50e81630a1a 0x46422988e1107e 0x13a182cc39054e 0xbfa183c10d0212))))) (q (q (q (q (w 0x4a43d34305860a 0x117c1e28aac8253 0x1824175867b0ada 0x80c0b186050c16) (w 0x326c1c288e1107e 0x160c1148c39054e 0x1b9a175c30505fe 0x160422c8559074a)) (q (w 0x4b408288fd02ca 0xbfe17581058a5e 0x1564382835d0fc9 0x16b429788fd02ca) (w 0x5961a982a90b02 0xbae175852f05fe 0x24e409182030455 0xbfe11388030dee))) (q (q (w 0x157a083c107107d 0x15b2182cb051132 0x2a9c2af830d8966 0x12f42b38410861f) (w 0xbe4187854b091e 0x289c10883050672 0x190c29685a50b42 0xc16307861d0c32)) (q (w 0x235c038899b11a5 0x1040898305041e 0x20b44188117110a 0x184c05e8b030be2) (w 0x41c15386190c2e 0xbfc07080dd01ae 0xd92038c2eb044e 0x157c2b68099096a)))) (q (q (q (w 0x203458286530752 0x153405240998c2e 0x159c25e83058a96 0xce4208807b05f2) (w 0x14b42d285a10132 0x185c2f286190c86 0x20345828c2680f7 0x155c05085588133)) (q (w 0x169c062856c8143 0x15b204cc0990b02 0xe8c329838b071e 0x141425980990676) (w 0x53403d804d0142 0x221402380410226 0x20b4418842b022e 0x2c0c33985f10bee))) (q (q (w 0x186430b8613017a 0x37406b8107054e 0x11e11382ff01c2 0x1ee087803f0229) (w 0x8ca04cc30d046d 0xa1c3bb40a18ad2 0x1c402382ea818b 0x1c61448766808f)) (q (w 0x8e208bc3ab02a9 0x193c2b2862d04f2 0x6bc42b86ab1032 0x169c2468bd882ab) (w 0x8ce49c85650ad2 0x177408a807b00d1 0x226203dc99d091a 0x15942c082391922)))))) (q (q (q (q (q (w 0x1574119807b0b4e 0x235c0d7815503c2 0x7c203dc52f022e 0x7c2022c049008a) (w 0x1140898041007a 0x13a01ec08f0a46 0x1234554855d03c6 0xc4c01e810d0212)) (q (w 0x12f43488c0d0c8e 0x158432783410ca2 0x1aac40c85ad05c2 0x38429788d710ae) (w 0x168c1838c1c807b 0x28413c83130132 0x18b460686470caa 0x193c1a0865105c2))) (q (q (w 0xe7c45580d701c2 0x7b40f085590aba 0x235c03d803d03ce 0x59401ec52f035e) (w 0x11617580470a5e 0x5dc0008163107d 0x8a42fd860d0476 0x14e421d86970d3e)) (q (w 0x14641088aee808f 0x181430386830c3e 0x289c41f820302c6 0x11e0238337070a) (w 0x11e02382270245 0x1262ac805b0ab9 0x51c341861f0422 0x58c28686050c0e)))) (q (q (q (w 0x48c4d880f9020e 0x200c37b810b01ea 0x11e113804701b6 0x187c10885191341) (w 0xe7c1d286810d26 0x17e430085fd0756 0x98417e883104c6 0x35c08384911246)) (q (w 0x89c02380e101ba 0x1c05d827e808f 0xbfc027c0e100a6 0x1e4a023c2b1008e) (w 0xac406280bb00e6 0x45428685d880b7 0x2aa40ef806e80f7 0x20fc0f0804880df))) (q (q (w 0x9e4315868f00de 0x11c0d783b30dee 0x3e4115404780b6 0x200c37b89390b9e) (w 0xac40278047044e 0x47c37b4045808a 0x1cb4399896f0a4a 0x3845f94047859e)) (q (w 0xfba023c73b008e 0x12618e83ff08e2 0x1cbc023803d0209 0x1ccc39682cf0092) (w 0x40c421403d808a 0x19404e40458546 0x72c02240479146 0x35c1518106809f))))) (q (q (q (q (w 0x38a027c04f01ba 0x15c4003406f8396 0x20fa047c0e100a6 0x1bdc03782bf0206) (w 0x1de204cc08f0396 0xac2050c79f0176 0x172027c04f0132 0x157438286ab069e)) (q (w 0x23ac2978255054a 0x161432b405d840a 0x2432e83ad0676 0x24e4259882d052e) (w 0x10b2004c35d044e 0xf641ed866d078a 0x24e425d8009105a 0x15741ae856f0142))) (q (q (w 0x2384401871f0ab2 0xa841d987db0406 0x26ac10281af044e 0x174158808f0562) (w 0x682004c03d009e 0x2084009403d80ee 0x75a027c48108f6 0x1243c7405d8012)) (q (w 0x2418481290f02 0x2ec3dc405d80ba 0x2402e808f8f02 0x17600b87708013) (w 0x2214168811115e5 0xfe43b680f30036 0xc742d3844f132a 0x1e843be82df044e)))) (q (q (q (w 0x13ec0d884f709f2 0x122c17440098012 0x239c1ec83db0842 0x38410684890a1a) (w 0x1d2c2ba876b0133 0x30c3c484ef16d2 0x1d2c00481d70e66 0x1f3c5db40db8f4e)) (q (w 0x1dac4748a830c9e 0x1e944f38b690aea 0x2406d81290292 0x145c44240db8e96) (w 0x1d3a071c97b01e6 0x38c27780990ade 0x26543b940e38e96 0x25bc0fb83970132))) (q (q (w 0x2ec3a584ef01c6 0x11ec028801281c7 0x75a028c9950902 0x36c3a5800901c6) (w 0x94c134811881c7 0x2c0a071c0e30207 0x158c1a983f9042e 0x122408883d901e6)) (q (w 0x1c407087c7041a 0x13bc18e82270ae2 0x30c39841058e96 0x41608281d6820f) (w 0x18c16880f30fdd 0x228c0388065013a 0x4143c883ff002e 0x60c227881c820b)))))))) (q (q (q (q (q (q (w 0x436151884310b2 0x36c071831d020a 0x2ae206dc74b0012 0xb444428111028e) (w 0xfe400d80f30f96 0x113c3c589950eda 0x258c1428227063a 0x36c27d84f90f42)) (q (w 0x28206dc0bb0e96 0x8ac05480e38ade 0x1f1c43085cf01f2 0xb7c11380510eea) (w 0x36c15680bb0562 0xa845eb85d8820b 0x3e407a80bd022a 0x1f2c28680e10eb2))) (q (q (w 0xab43a580510eea 0x4140a480bb05be 0x51408a410581b6 0x27403180770d8e) (w 0xbb445182cf00ca 0xac4082879300e6 0x27605d80db055a 0x8ac054809903ad)) (q (w 0x92c430810b01f2 0x1d2c11385710eca 0x167404e87830efa 0x51435b40db8206) (w 0x23f40d182cb00ee 0x1145ae818302da 0x1df4151884310c2 0x15c43b287590576)))) (q (q (q (w 0x2743c180db018a 0x1e0427780e2808b 0x2404e8783008a 0x21c03240098e96) (w 0x113c21a8695102a 0x3f411080d50fc2 0x87c179849d17c6 0x290c39d83df04fa)) (q (w 0x2724111803c808b 0x2d441882f302da 0x44c1f5844f03fe 0x79c50e8799009a) (w 0x35c442829b0306 0x2f8c07e8ae301ba 0x1143dd83c1079a 0xf6004846d0e76))) (q (q (w 0x113c362843505e5 0x44c1f581450292 0xa8450e8799009a 0x2b8c06e80d7110a) (w 0x12741e08be301fa 0x11b401e804587be 0x73437b40098012 0x384483403d9006)) (q (w 0x86a043c7a7007a 0x153c0c78399072e 0x54418e87ed12de 0x434028872b02fe) (w 0x71401e80e100a6 0xa0a04ec31d0176 0x27404340b5828a 0x1443b9409d8012))))) (q (q (q (q (w 0x21c04e803d01c2 0x9fc3b240878012 0x764004803d01c2 0x9da04ec08704fa) (w 0x1e740b781d70e9a 0x287453685670aea 0x11406e80d7110a 0x6a41138be301fa)) (q (w 0x2743c1849d0eba 0x502004c009010e 0x25bc20a83990902 0x1e3c0df86c2808b) (w 0x9c0e7811e810f 0x89c35785271936 0xf3c05d8053013b 0xeac13d405389da))) (q (q (w 0x13e44b689ff13b2 0xcf40d681b109ee 0x240eb84ed00a6 0xeac246807a80a7) (w 0x25b400d812501c2 0x13ec27c89630eda 0x89c3a584ed013a 0x14c00481d70037)) (q (w 0x146c5cd801281b7 0x51c363822300ee 0x54405088b30a1a 0x255c64e87e881c7) (w 0xf143b188990a52 0x259c01c89d7165e 0xf43e3822709da 0x2a414b84ab01c2)))) (q (q (q (w 0x2a40ae861b03ae 0x3e407a883901c6 0x3843e3803d0b9e 0x36c16f82cf0eea) (w 0x14c3a580bb044e 0x14e13f80398012 0x1c0f7801b0f01 0x6e004803900a6)) (q (w 0x15c4003841303dd 0xa2a00dc01b07be 0x290414982c704d2 0xe63a581010546) (w 0xe416f82910101 0xf7c0a4850d0e96 0xe600d80090176 0x1d2c137826905b5))) (q (q (w 0xb6a029c22713a6 0xb1c41881c7053a 0x5240408053059a 0x14e11389d30e96) (w 0x20602983cd0ef9 0x202054c00703dd 0x6e00d80090072 0x1c5c08f852703ad)) (q (w 0xe611387c7007a 0x2062b8807101c2 0x384157894310e9 0xfcc064835e81b7) (w 0x17e42ff85c70c82 0x1e2a064c0e101b6 0x167404080db850a 0x2c2b882888103)))))) (w 0x62c721018a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,101166882275464),(3,2089172),(4,8322334773),(5,15100207189),(6,8302034752147771941024),(7,1148534466097618997),(8,9798992004),(9,14631420108),(10,2555863416549360472237644370649134),(11,15101255893),(12,12953542708),(13,139096543207477),(14,2147663877),(17,3390080793744088858916265813238012479551881221),(19,314470926044064350475848687662),(20,563009333559468085),(22,1013427578131193942),(23,1013429777422925957),(24,6980034645),(25,2535563663694018889314653077307396),(26,563012082338471968),(27,14832804046),(28,314474250590068304450377130004),(29,1135024768069656660),(30,3557138452),(33,38388006936217794929762357),(34,9371986439168626786454),(35,127008694263944),(36,15503990999),(37,563017027187785773),(39,1004421478589571220),(40,15503909077),(41,477438191860195381),(42,7859236316688711581841),(43,21103725760616361769645689262204665860),(44,314474553079809162984198832194),(45,7121010734181099683904),(46,123709487448148),(47,7895769469582712676405),(48,1581168),(50,15101280465),(53,127008022601863),(55,32038932535233327342551060),(56,954831297166606400),(57,1144053408674095230),(58,1122437),(59,1187977),(61,19949231522639378995347462),(63,4612140935321770827796),(64,76469244122123002612023349),(65,15436783721),(66,1196169),(67,1139528910741700624),(68,1416267481563153866787433504103048448768835616),(69,37782843023089891016867844),(70,65894131807253458274287751),(71,8456634454),(72,15101182156),(73,309519165886895822622431911989),(74,549493036447866899),(76,21103786607844871747792345083354193964),(77,170159960956097677720018289608782084669444),(78,314474250848336242729170763829),(79,262472608100423056806730104849),(80,125352782102614),(81,572025878663061569),(84,139102583947390),(85,2072628),(86,1405117107468385358074581625303859055917629444),(87,17114603733),(88,4685981958661636407358),(89,61579161428053),(90,9335065927767061700641),(91,15089999660526313381934),(92,2150190459327278769558703166464021),(93,2089175),(94,262474118076961819944848244740),(95,468429891147636781),(96,869295894763454600),(97,16980385985),(98,1139528361791193152),(99,155037179535383),(100,30226281734124973999570948),(101,572014334193311791),(102,4685950410921437724716),(103,12953460911),(105,14429610036),(108,671105071203491925),(109,139646299103328),(114,139649050722388),(115,10000425012),(116,9372081023009688436828),(117,8117414157132810461236),(118,14295408774),(119,14295408692),(120,20771479608898944752735349798450143268),(123,3732329835106637126115377539620916),(125,1013430877068910752),(127,77077064699687535578890385),(128,8523702337),(131,1139536065150615616),(136,29140413759493),(139,4169459613798484008977),(141,8275502925988205042473570910552130),(144,20771297059784267152163433666025095189),(146,468430992672440327),(148,126452159529056),(149,990895282853142580),(150,69827176079407),(152,16980386007),(153,4058752127208774164559),(154,1876020),(155,139101174472756),(156,9298167936027263213632),(157,788217905451991176),(159,981890832377462929),(173,9372081013107238641757),(175,140202833780929),(176,21104030014093996422269803700605632556),(177,1324114368627269638),(179,218259904036963),(180,68727664648261),(181,14631444625),(184,3984965149814423920645),(185,18777576767993062588794186793142927404),(186,1315079681447600132),(187,1315106069726666756),(188,14610384314609596538926),(189,11074052148),(190,12483674284),(192,314474553042897657139131244610),(195,572019281995743291),(197,14351972260597132320786),(198,17181450424),(200,15503515783),(201,14647264289761727758386),(202,12685000756),(203,12953559214),(204,1135024766794563636),(205,34156213156219589218418733),(206,35738289020960),(207,47834460594229),(208,96768164659336),(210,314474553079809161884552847426),(211,101166882259080),(218,1806001728584532012),(219,105561505751093),(220,117110941712436),(221,69825498456124),(222,14905541237436584550453),(224,122060287959172),(225,1148541614333370528),(229,35738087759892),(231,508967238012215341),(232,17614360242809067790923380129114980356),(233,314474553079809161884552962114),(234,113260906021007),(235,917568),(237,26939511439377),(242,67798842475394741524407005097533120578),(244,3355828239),(247,1144053407936053374),(249,563017031214440493),(250,68726725288027),(252,69826370871318),(253,9445746394417134706848),(254,1843409),(255,38085074419452801475584044),(257,4161183751),(260,14610384306913283522592),(261,1360489753949740826835653264544003888588881924),(263,53327790481415),(268,38387305946432196494065717),(270,572013784035155990),(271,572013234279342133),(273,12953460881),(274,127002116546622),(280,10000318516),(282,1416267480067650672121230706718087954232098860),(286,68723033874452),(287,846777896022474804),(289,15089914069593136472110),(291,20937491121589525153395323016099233798),(292,38388006963242143821864982),(295,12953526324),(296,3911007016940120309782),(299,314474553042857115393682931732),(300,314468810350093051878959390741),(301,4094124054),(303,32040297616812779986280454),(306,262474421304599456974683562005),(314,105785695243270312113651790),(320,2555893127109860536456077465993220),(323,1013427572224737344),(324,1013426472713093184),(326,32038969482774016138862596),(327,127002116743255),(329,69823350874157),(330,16980090932),(331,1842008532686258180),(332,468430992672464943),(335,46732801024005),(342,126452293746774),(344,138546921832534),(345,69825297276990),(347,21104029986855990679914578348272427041),(348,66469452812068939642549872732802801682),(350,954832948380205121),(352,1008876143908839511),(354,563017027993190445),(356,2535563672762327766641307019599925),(359,105561572687936),(361,123153758814294),(362,1315079681447600149),(363,572025878662832181),(364,68010084109550075327742128),(365,262474420603587150628056825877),(367,8456593494),(369,1013430327178879111),(370,56631627087879),(371,113263389139078),(375,33854018585813373099032620),(378,382851053470777349),(379,4575269959673521283092),(381,105561438453824),(382,1315106070800539692),(385,32039928803547739469381652),(386,34156250072199343877750792),(388,572015433638223937),(389,1026937276964839556),(392,6912925703),(394,1468220762757849094),(400,1040445876286398599),(401,59380540940356),(404,963840146695577686),(409,2576128493782097382598474989928454),(415,38388006873149258003284014),(416,15053020595190753755202),(423,53330676531248),(429,262472305979671137240172052546),(433,2576175538527417607266719249186876),(440,4686036006805034360880),(441,1842018981268070406),(447,69827377635407),(454,69823015378970),(457,139103523487844),(458,20771297059784267152077864721134534660),(471,9372081023009688633412),(473,7449518127),(476,20771479608895618989079653222183116804),(478,1744948),(480,8322211907),(484,21103725760616665366321801553984733228),(486,8322375767),(490,69827377405997),(496,508963389520404559),(498,4169432591650964299855),(500,47834259382294),(506,1769950940997263366),(507,122060287959175),(509,4381532826993549812373213739237426),(518,32039855012066195602448388),(523,562985691106353184),(531,13758505095),(533,1567320846489067604),(540,1031447466413039637),(550,1013432525932642388),(560,17614238573116594006839822205619388460),(562,311992929939422362203222278210),(565,56631493320757),(574,534855082268683806469490794558),(575,8302025731200527794228),(578,55616048501530842670792756),(580,4630945797),(584,38085074315869460088864812),(588,2555893129225997387241730018287662),(604,1416267480067650652310865052586768851905495086),(609,152464114416257645017047235912217445679108),(610,53882311630898),(622,414377898519199749),(624,123709353992340),(633,563003284902903825),(646,3557031941),(649,37480832969673354212917292),(650,2109625644654627906942828181602322),(656,12953559092),(661,6166132326603820821099157276426256),(669,8322416727),(673,1824004582758588422),(674,1144038014773264510),(716,468429893160902701),(740,247613700076686311137898283014),(741,1769950938648330244),(742,1787965337157812228),(743,38085074315868360040349718),(744,1751958533056086060),(745,1823994134176776196),(750,3252489),(752,3350793),(755,3318031),(756,3350799),(757,25389877416323669033009156),(758,1013430327178879126),(761,3350811),(763,3318049),(766,3252517),(771,3252519),(775,1769972931565568044),(777,1783483730447679532),(779,1819512527466643500),(780,1842030525603495980),(795,20937876497287303204485386083500556341),(797,57181517570055),(803,3252551),(804,3318087),(806,14794766178158820032578),(807,14942340130748496445506),(810,14647120165776485146642),(813,468430992672546863),(815,3318097),(816,224307217989731),(817,15052948535398095282194),(818,60480052568102),(824,3318109),(829,3318111),(830,80273342496875),(834,3252585),(844,3006759),(846,1010196855158174857030407831584),(848,1144032512986611838),(855,572014334193319983),(857,32040260898990309553471508),(863,1842018981268160520),(869,572019281996062790),(871,14942295096402295554124),(874,59380540940324),(877,572025879736918108),(878,68726255427661),(885,563012082607079492),(891,4026966036),(902,14899929301),(907,69825900986415),(908,572025875709927444),(909,16979460183),(911,62126769553425),(912,139103255052384),(913,4612190472168892964884),(916,68723436593172),(928,562985691710447648),(933,67),(938,262470492037476332792856092678),(940,46733606740021),(966,69827377619015),(972,5838544903),(977,62126769430560),(991,69827377741886),(993,563012082606710829),(995,5704745013),(1000,5838733332),(1010,262472306053458114634320543810),(1012,508967237945262128),(1015,127008090284182),(1016,69827377872990),(1022,69827176415297),(1023,69827377741889),(1025,3557064724),(1028,53332421566486),(1030,262470492037476332793191841836),(1033,572019281996005438),(1036,69825498669118),(1039,69825498636353),(1041,963839047049715798),(1042,69823350849574),(1046,218257487486980),(1048,4026966052),(1049,68723839246356),(1052,16980336855),(1053,69823350833184),(1055,4161183782),(1056,69827377856604),(1057,69823350874150),(1060,572025879736623164),(1066,68723839295520),(1069,68726054076475),(1070,3914970574576034927205941131452465),(1072,5704687652),(1075,563009333223923732),(1083,4685968437415044956180),(1090,3557081110),(1094,990909028627644563),(1098,563017031214342189),(1099,1013430876867526816),(1100,123314603042287727034376258),(1105,127008694296791),(1111,4686022496006420889647),(1114,9445746394417134698656),(1116,563017031214735420),(1122,495453140528439334),(1125,572019282331623472),(1133,62129588469808),(1134,563007134804615245),(1135,5838979091),(1136,507923),(1140,572010485097603104),(1143,37480611392548597437677612),(1146,572019282063188035),(1150,8523227183),(1152,936845490254913669),(1159,138553901154409),(1160,123314344747336099095494722),(1161,8322211925),(1162,563003285440167968),(1163,16912310332),(1164,572025879736918076),(1165,32038895677780574549164076),(1166,68723839246372),(1170,8389484636),(1171,14497276039),(1177,2150173131189781296628164591108116),(1180,454892702778163205),(1181,572019281996062765),(1195,3837386691975785865248),(1198,563017030140936269),(1199,468429892825489444),(1201,8523702366),(1203,508963939410526255),(1205,418872699906048006),(1206,7181500496),(1207,15973802199),(1209,572024229395554336),(1210,563012082741321796),(1212,4612172464368527114300),(1213,127008023158934),(1216,572024229395554366),(1217,309519165997544756919495245870),(1219,69826572197905),(1220,69827176546369),(1222,14905446628856040955950),(1229,122408425186410819356295234),(1230,119688342092277903713206338),(1233,563003286044188704),(1234,7121289990347640266801),(1240,4094124070),(1253,3837386693622905561120),(1254,549493036985049138),(1259,2150190453584585924434242635448324),(1260,98531513050719486512644174),(1262,292766964148076561),(1278,572019281391935567),(1280,69827377856572),(1281,508966138433806372),(1282,563000535318634528),(1283,69827377872958),(1286,53330676203540),(1288,120960776315013),(1291,17114652879),(1293,7231862348606625349765),(1294,30830043577577798159613956),(1295,129757741752484),(1299,62128917299217),(1300,118210788769887),(1302,15101255815),(1304,572025879736934462),(1306,1031448024491663508),(1307,1013430876934627488),(1311,69823350849558),(1313,69824827367477),(1315,7674768869354546274440),(1320,563003284097843253),(1334,47834259144711),(1347,3099395315890183536646),(1353,53330676514864),(1360,563017029335531597),(1363,53332421533776),(1366,14757823148216879308818),(1371,69826370846742),(1373,2576128491667288936085707345477676),(1378,117662039179350),(1382,572017631654699070),(1385,69825901010991),(1387,262472305979671137239970709570),(1389,2576175536713549185944262510354485),(1390,4686022496006420889679),(1392,13503521126143398363185),(1393,5838979125),(1395,563003285440184340),(1398,572013783363862550),(1408,5839044670),(1410,279807395833728110513388732462),(1424,68725584339012),(1430,68726725025851),(1431,53881573187643),(1433,7181320242),(1437,68726724976693),(1446,1216014784571498502),(1454,12886417461),(1460,15436906601),(1472,2535563671855448907461402672087084),(1477,62128917282833),(1496,125359358812256),(1498,932333093527847048),(1506,126458870440032),(1514,508963937866588197),(1520,572013234078015492),(1521,56080931921940),(1524,69825095983126),(1525,292763115857379348),(1527,51682885386247),(1538,14905478176593689411616),(1542,1842008535035191302),(1564,8523595835),(1581,17114554581),(1583,1010196854899879905402200621122),(1607,50583239565331),(1613,8523726907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2719986 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xf7c040805b059d 0x27343fe405b818a 0xec41b283410b02 0x210c1138531099e) (w 0x16b42b081328103 0xa8c08089890792 0x2040a2850c81c7 0x10ac07185270a26)) (q (w 0x19c42448939004a 0x263412185d30cbe 0x1abc47082030396 0xa4c12c88030dee) (w 0xf7c08082270546 0x10e43c3408180b6 0x2400d80808207 0x117c32386768103))) (q (q (w 0x160426a838113b2 0xa942d485ad0ac2 0x117c15941058a66 0x14c433d83d9078a) (w 0x74407186170056 0x404151829310c2 0x4163ac80e1020a 0x6c02d83df0102)) (q (w 0xca407140818012 0x38e02d8a430526 0xa9416585710169 0x1c8402d80e30196) (w 0x2d40058104816b 0x6c02d80810e42 0x1745e240818012 0x204276801b0992)))) (q (q (q (w 0xfc064405d8012 0x3840878115053e 0x132c2e48876807f 0xa8c42188e10406) (w 0x2d607084eb044e 0x17401f8145010d 0x13b4275801b00b6 0x1e0202ec0090102)) (q (w 0x204276805d0e36 0x20e407d405d8012 0x1763a5805c8103 0x2ec3c980170ee9) (w 0x21c2b880a8810f 0x111c0a180808153 0x13ac4e5806e8103 0x1e4c040803f17d6))) (q (q (w 0x1d2c1e7800f03de 0x2a4070891305be 0x6c02e805b0576 0x243c04e400f8012) (w 0x243d784c903ae 0x1ebc029401b801e 0x6e00780090036 0x1c5c16d81cf004d)) (q (w 0x149c11382f71936 0x1e0c3d7875d03ae 0x13244878791002e 0x1e4400b87831486) (w 0x3c00d80090ee6 0x3843d78038804f 0xe405a81048073 0x6c01389130eba))))) (q (q (q (q (w 0x2e2a00dc00f0012 0x1414191852b12d6 0xaac00a81ab05fa 0xf9444c834101ae) (w 0x20242358ae30cb6 0xfd4318861d181a 0x3f408885d30bfe 0x1edc06b863b044e)) (q (w 0xac43d7875d05ee 0x2400d84c9121e 0x3c3d78053001e 0x2bc3c840098012) (w 0x6c3dd80070012 0x1b40464009801e 0x2102007c9010022 0x107455387f10a96))) (q (q (w 0xc2b68655155a 0x8d42fe817702ce 0x1c643948179036a 0x4b437b8803044e) (w 0x1443be40158af6 0x104442401b8f42 0x1ca405e8033105a 0x64a013c6f702f2)) (q (w 0x9c00189390572 0x183c0da80150d2e 0x89c38c872902f2 0x562bd812d0dee) (w 0x3cc562897b0105 0x9c00a81111272 0x1c643a583cf0036 0x242bd812d044e)))) (q (q (q (w 0x5411a80988067 0x15ec09686f70e32 0x13d4014876c8073 0x5401c8256807f) (w 0xea00ac7190e96 0x26414d876b008a 0x3cc0a184f1107e 0x54286893904be)) (q (w 0x9c34280010222 0x4b4019803f02f2 0x16742c382270dee 0x1c64394874b0af6) (w 0x246415b40158012 0x161c2e082dd04ce 0x1c32019c59d090e 0xca01cc3fd009e))) (q (q (w 0x83c39686b70446 0x44c0a182030536 0xe407c88850082 0xf5400d80bd03ae) (w 0x3742bd812d05ae 0x2400a80d501c2 0x22140c184e48037 0x1d9405e831d01f2)) (q (w 0x4b400d803f0ed6 0x242bd83d505ae 0x87c00a80dd01c2 0x6dc3a58042802b) (w 0x5600480150576 0x56c03f84dd0191 0x161c05d80510eea 0x6e07c88030012)))))) (q (q (q (q (q (w 0x7d41d982970235 0x2b1428184ef1272 0xb7c3a5805f0eca 0x1e040048227002a) (w 0x3e407a82470036 0x1ca437b803d0b9e 0x89c16f82ad0e96 0x1dd200dc0150012)) (q (w 0x2f2019c0bb00a2 0x2b12021c4910406 0x116136857f1172 0x29a027c7c31589) (w 0x1e40a383ab040e 0x65c02a812f0d6e 0x13c02181dd03d2 0xdc0a882df008a))) (q (q (w 0xb3c1138a170026 0x1e043c28c5b055a 0x38406e80330eca 0xab4004801b01aa) (w 0xa34089401b802a 0x69c0318a510a1a 0x2a4c0b68201038e 0x9c415d891d16ba)) (q (w 0xb7c00d81490012 0xa0200dc0150e96 0x2fbc089848b124a 0x22140f38a1d0f32) (w 0x2b8c07e80dd01ae 0xce1138be30e96 0x88c03b816b148d 0x54019801a806f)))) (q (q (q (w 0x1c3ba40158012 0x35c04984c28067 0x2f8c3a5850d053a 0xaec0db8a5104e2) (w 0x682021c149082e 0x10c00a4045810a 0x79200ac0090036 0x186430b81d709da)) (q (w 0xf5411387170e96 0xfdc33e401b85ae 0x99c2278a11111a 0xfc1fe81510832) (w 0x6dc492891712c6 0x6e2c3801b0efa 0x289c00980370d8d 0x1c34227848108f6))) (q (q (w 0x45a009c1510176 0x143403d89d70766 0x13b401e874b044e 0x1adc01b80fe807f) (w 0xad462d803f028e 0x54416f80130f0a 0x3cc07c80f503ae 0x1bdc01e87290b9e)) (q (w 0x6c16782df044e 0x12ac2ba80a08027 0xa5a01bc4ed0532 0x2f542b08899024a) (w 0x13b43a582270096 0x2842808a1e807b 0xf416d80ad1676 0x109420e80f102da))))) (q (q (q (q (w 0xb7c3a580370502 0x4c0eb80d701ba 0x13b428a40138036 0x323c1ed85670a12) (w 0xa4430807f0e46 0x1dd40ad80e115ce 0x89c00d8013000e 0x4e00a80090b0e)) (q (w 0x6e15d81b700a5 0x4e00a80090026 0xb0422b895d0431 0x18ca014c4870af6) (w 0x6cc04a82ab0b9a 0x1d543e8403789f6 0xa0422a848b084a 0x2b8c3a580370c6e))) (q (q (w 0x89c088880908d6 0x3f444281850312 0x109462f40298052 0x540148012806f) (w 0x2400a801b0012 0x5609680268027 0x1e1200dc23d0af6 0x21c019877702be)) (q (w 0xa601781c0804f 0x1c3c980490f09 0xab41678027079e 0x15ec2868014805f) (w 0xbc004874b047a 0xc1442040158026 0xcec20487f1169a 0x53441f8655155a)))) (q (q (q (w 0x17dc30381630ada 0x7c01286610bce 0x184c0da80030002 0x6c49c86190c2e) (w 0x15ec1138803025a 0x11201ec729047a 0x4f40a0811d03aa 0x113c04b829b0402)) (q (w 0x27f40a6883f0ab6 0x5842c6837906fe 0x17dc303816301e6 0x4441ed83d915b6) (w 0x5b430b86130002 0x4b400d8489007a 0x1d2c11386f71006 0xbc394823d0af6))) (q (q (w 0x5400980090286 0xe1c1c487f0807b 0x1c8c56d837f014a 0x15b40a682130572) (w 0x1a7c33085f70c36 0x6d4001801f004a 0x186430b86130ba2 0x200c096801b1272)) (q (w 0x15ec3a582270dee 0xf40178729047a 0xe0098009002a 0x563bd80170ed5) (w 0x1e243bb80510ecd 0xffc22680288037 0x9600b88a3063a 0x10042708a370121))))))) (q (q (q (q (q (q (w 0x1d94014c1530882 0x6c00a8025804a 0xc06a80e10026 0x136c3c683148007) (w 0x40888649048a 0x89c38b808b037a 0x149c02c85031462 0x3200ac4ed11ea)) (q (w 0x173c07983f10bda 0xffc23882270f8e 0x1c0a887930f0a 0x541678027079e) (w 0x15a006c1d7047a 0x23d444a822715a6 0x35c06e857b0a4e 0x13b40048013001a))) (q (q (w 0x9c16740158006 0x9c00a81d6804f 0x24001800d01c2 0x15d45d840038026) (w 0x1d1c3b3828f034a 0x365f180e10f12 0x106420081fd0941 0x260c08988410286)) (q (w 0x2f4227845d0082 0xec5f08be9110a 0x2b8c07e812d054e 0x22541ef85870e96) (w 0x374070800d0af6 0x24009800317c6 0x142436785fe801b 0x7fc418859102ee)))) (q (q (q (w 0x29b42048563112a 0x79c50e84990502 0x1d2c57180fd110a 0x374070800d044e) (w 0x4c0018be301ae 0x82a006c1d70012 0x2b4c1ea82a70222 0x1d2c57180fd08d6)) (q (w 0x1bda00ac57b044e 0xb22013c23d03fe 0x19cc1558429066e 0x3841fa8c0d0c62) (w 0x61414084c5004e 0x11ac08888850312 0x89c3a58ae301fa 0x24001800d002a))) (q (q (w 0x13b43d040038026 0x3ec1ce88a312da 0x3844338419112e 0x1df400b876d03ae) (w 0x3639a815909ea 0xe743cb84ef12d9 0x106422784a10aea 0x1ecc492896303ae)) (q (w 0x2c3b684010386 0x1cd43c58159001a 0xe00980090006 0x3639980490e59) (w 0x287444a856314d9 0x89c15d81b70136 0xd6a00ac2a10e96 0x66c5ea84c50a52))))) (q (q (q (q (w 0x54276846b05b6 0x221408883b901ae 0x67c419829d0542 0x24743a58ae301fa) (w 0xaec0db8271044e 0x9e06a8028802b 0x2c01980af0f71 0xc00a8a430f1e)) (q (w 0x9200ac0090026 0xa43b5402581aa 0x38400a80d5004a 0x38401382bc804b) (w 0x25e2013c0090006 0x28417884eb1046 0x11042008a3507ba 0x9401380870066))) (q (q (w 0x2400182710026 0x9607080d5002a 0x40c00d84eb04b1 0x943c5874705a6) (w 0x54001801301c2 0x2441980028027 0xb439640038026 0x3e0b5800e8013)) (q (w 0xff401c892701d9 0x204c1f180b08027 0xc240c388ee802b 0x6e00182a30376) (w 0xa8c0fc80f308f9 0x33c0be40258a4e 0x2604044834e804f 0x1d2c1518149058a)))) (q (q (q (w 0xc0dc402d8af6 0x1d2c10e8180805f 0x2dc602403981fa 0x2ccc1f4869d0c9e) (w 0x1e642f5822f0796 0x1e8c01a8113003a 0x20243a58149141a 0xa201dc00301fa)) (q (w 0xf6001878f01de 0xe624382c10071 0x85201fc0030269 0x1afc0b180670a4e) (w 0x244430385cd0c42 0x26c44b9899d1336 0x23bc12e8c391936 0xc0e484230842))) (q (q (w 0x226431082148083 0xc0c04f83730a86 0x104249849708b2 0x238447e81c901f2) (w 0x20ec4748251058e 0x1060a482a30202 0x63200cc0030031 0x10e2e08003049e)) (q (w 0x5440698839027d 0xbc459040458006 0x13e001823e8097 0x5d2028c00301dd) (w 0xc05540538006 0x15e00183bc80ab 0xa5202dc003026d 0xc0ca405d8006)))))) (q (q (q (q (q (w 0x18e00180d280bf 0x1482033c00311dd 0xc2f5406d8006 0x1e6001847e80df) (w 0x246a03dc0030909 0xc066407f8006 0x20e001833e8103 0x3da043c0030331)) (q (w 0xc07340898006 0x23600182308117 0x93a048c00301d5 0xc0bd40938006) (w 0x25e001812a812b 0xbba001c00305a9 0x1efc503826b04e6 0x101c2d5409986c6))) (q (q (w 0xa8c518409b8b02 0x4a42768024813b 0xdcc17a402587fe 0x117c33a867f0b96) (w 0x160426a83810fca 0x204c07c85610ac6 0x149c55b85a911c2 0x21741b88b80813f)) (q (w 0x142c2bd806d0106 0x17cc0638a3e8107 0xd04116826b071a 0x1c3c240a5901a) (w 0x1c0058792814f 0x17e02f81268153 0x1932055c0070a89 0x186c2f482970046)))) (q (q (q (w 0x5240c58663155a 0x12ac4b7876a8047 0x25cc2928023165e 0x19c2c18c9b1872) (w 0x23f440c80f90392 0xd3c12882c711c2 0x1da43b682a3057a 0xfc0a4874b0026)) (q (w 0x58c34c8ae0815b 0x25cc0118b2f0956 0x160c4d88c9b1872 0x206407c81c900ce) (w 0x94416388e111fa 0x1df4151802d069e 0x1d2c0a480ad0ef2 0x4c3954023807e))) (q (q (w 0x8e011802d8e5a 0x19e3bb80130ecd 0x27418440238046 0x5240ce87a30036) (w 0x4c3b6801b8546 0x1df400d40138046 0xb403380230026 0x6e3a580408027)) (q (w 0x17a011c0130f1e 0x2ed409d830105ce 0x23404a807d1436 0x20e4007402d8022) (w 0x582007c063029e 0x1e4436d8a070e82 0x20ec0ce8201001e 0x261c35c82a30f0e))))) (q (q (q (q (w 0x18c016400f807e 0x1ac03b800f0286 0x1d2c3c489870d72 0x6c5d882a3013e) (w 0x1d2c00981010046 0x15409c400f807e 0x15439d401b879e 0xfc39887390db6)) (q (w 0x3e009800f0036 0x4c3bb87430081 0x302007c00f0e5a 0x25402740138126) (w 0x10a00dc08d0022 0x10a011c59d0b0e 0x9c002402d8b3a 0x21400d81910026))) (q (q (w 0x16c04980630032 0x154016800e800b 0x244c40f82fa801f 0x1cea009c00f0072) (w 0x18400940198ae2 0x9e40f800e8027 0x9c395402d8032 0x9e0078913005a)) (q (w 0xb601f83930f39 0x28042b385990101 0x140c27787bf07ce 0x28c07e87310e6a) (w 0x9c009800f08ae 0x1540434013807e 0x8c009800f07be 0x8e3c780138026)))) (q (q (q (w 0x9e00985710f21 0x2fc2b48a3f00fd 0x96c25c81690dd6 0x1d1c1e780fd17d2) (w 0x22bc48c8add0f16 0x8c277800f0a06 0x9c2bd80130f0e 0x13bc0184027807e)) (q (w 0x3c01387670073 0xfc01180130f0e 0x24ca009c017001f 0x934084856b1542) (w 0x23f40f582cb104a 0xe14151800f090e 0x8e2bd89890ffe 0x1e6a013c0510051))) (q (q (w 0x2e41ca4041807e 0x26c25580df10b6 0x29404c8933078a 0x3c24380230dba) (w 0x281c27b87bf070a 0x23842bd82c50e96 0xaf2011c2a30082 0x8e0078023002e)) (q (w 0x10e243801700e1 0x1edc00781310f01 0x8e0eb87810046 0x3c011804916d1) (w 0x922011c03f0f02 0x8c07e82a315da 0x21c00c40418082 0xf7c2438289018a)))))))) (q (q (q (q (q (q (w 0x10429d40198016 0x92011c1d70046 0x3c01184870092 0x2e0402480e8804b) (w 0x14b4162884904d6 0xaf450384f70a5e 0x1d2c007859d002e 0x274151857b0b0e)) (q (w 0x5e012803f0046 0x44213830b0641 0x17422380970122 0x9c3b2809f0ef6) (w 0x1c7c35b83bf02ae 0x3c243878309de 0x1df43bc87430046 0x4601f82a3002e))) (q (q (w 0x7c00182c30229 0x257c2fc855f00a6 0x9cc40685d111ba 0x101c297852d04d6) (w 0x1efc50388411402 0xa8c3be874309de 0x1de401180110a06 0x5ca001c03f002e)) (q (w 0x41c3ce401186f6 0xe0413a4017807e 0x3c24388130b52 0x76a00fc0230a4e) (w 0x1874108804304ca 0x443f440258c1e 0x1b2c2938287004a 0x24ec27484ab12ce)))) (q (q (q (w 0x3c00180170046 0x185c33d801f048a 0x24ec25589671936 0x1b2c2ce848701b6) (w 0xc00b84e9118a 0x1d2c0118527001e 0x3c001800c8023 0x17442fc8052801b)) (q (w 0x30c02487a6802f 0xc0088287001a 0x149c3324011801e 0x1cd40e9401f8046) (w 0x8c27685270e62 0x20c3b44025807e 0x326c15481590026 0x28c4007879700b2))) (q (q (w 0x24c011852709da 0xc008874b004a 0x9041fd4013807e 0x232c133820105b2) (w 0x140c2558919003e 0xa6c01280930026 0xc0078a3109da 0x443a580230af6)) (q (w 0x18c00d400d801a 0x3c516809300da 0x15c004400d801a 0xe0068003001e) (w 0xc0fc82a30029 0x64011852709de 0xc1ef802d001e 0x8c2968acc8013))))) (q (q (q (q (w 0x2c140b8400d8006 0x15a4116825f143a 0x28fc126804d0a5e 0x3f45808be903f2) (w 0x237c00483cd0782 0xb401184ef001a 0x64151800307be 0xcca004c003001e)) (q (w 0x12f400b85690002 0x14bc55d816912be 0x1efc135827309ee 0x13bc4208a01140e) (w 0x2742bd80030a06 0x615180090046 0xc00082250f29 0xa8c0048023013a))) (q (q (w 0x1da2000c74b007e 0xc007800b004e 0x5a405f400d807e 0x2c24384b900fe) (w 0x15ec4578add001e 0x13bc00180090a06 0x5644d2400b8046 0x1cd446d85a90126)) (q (w 0x15ec011800f09ee 0x96c005400f8012 0x280400080fd17d2 0xc00480230a06) (w 0x13bc5008267001e 0x24011800d0a06 0x1e1a000c74b0002 0xb43cd803b015e)))) (q (q (q (w 0x28400380bb079e 0xe000803f0f3e 0x15c00380550f75 0x404740098002) (w 0x2a1c010840c8017 0x140c375803503ea 0xb9416f83cf0016 0x13ac255814912ae)) (q (w 0x484359400b8002 0x360a484eb0846 0x1d2c006800b0065 0x400182df0012) (w 0xbc44ba808e8017 0x1004220805107ba 0x7ec45a400d8002 0x29c1ff81530b86))) (q (q (w 0x161c15d800d000e 0x2c16980030012 0x255c232400b8002 0x203405b89dc801b) (w 0x1182007c41d006e 0x13cc0078493140a 0x12ac42a89cb12ae 0x822007c14b09d6)) (q (w 0x1a42f085dd006e 0x8bc1e58b33001e 0x272c089801d00de 0x12ac0a48957141a) (w 0x13ac18880fd0062 0x463a5803d001f 0x165c2be88dd15ad 0x5c13981f317aa)))))) (q (q (q (q (w 0x1e2a009c503165a 0x259c01580130052 0x140c3758a0307c2 0xc402884ab0022) (w 0xcc3a5800f09d6 0xc00484eb0062 0x268a001c0010016 0xc7416981491452)) (q (w 0x1ea435080010092 0x15c01987850006 0x12c23240098002 0x24541ce837d065e) (w 0xc7416981491346 0x1ea43d980750092 0x2400087850006 0x15c01940038dba))) (q (q (w 0xc3dd40098002 0x4004879f00aa 0x2ca001c74b007e 0x1e7c1e780a90072) (w 0x1ee2004c03f0002 0x2401387930076 0xcc00085710f76 0xe00080030012)) (q (w 0xc003c057000d 0x2600087b88007 0xc39e80e5005d 0x2e00080330002) (w 0x12ac0a3800d144d 0x1402282ad0d8e 0xe427784210836 0x1ecc00487bb0f3e)))) (q (q (q (w 0x4001873d0ec2 0x1143634005807e 0x1cf43dd80051716 0x1600080090006) (w 0x13bc28180d90111 0x2401c80a7000a 0x24c3cf800b079e 0xfc00080030e7a)) (q (w 0xcb41718064800b 0x11c18f83af05e2 0x1cc04980850036 0xc39e806d07fe) (w 0x1ea2004c001007e 0x1e436a80d10fde 0x1ec027841902da 0x24c03680090116))) (q (w 0x1eec3cf87b90a06 0xffc001873d00e6 0xf3c055803f0002 0x400287930016) (w 0xe 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h44 h58 h59 h60 h64 h78 h79 h91 h100 h116 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2719986 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1182,(R u100 Z2260 100),Z3496⟩,⟨(R u78 Z287 78),Z1530,(R u79 Z2426 79),Z3765⟩,⟨(R u27 Z532 27),(R u100 Z1751 100),Z2753,(R Z4027 u20 20)⟩,⟨Z932,(R u37 Z1969 37),(R u57 Z3117 57),(R Z4129 u120 120)⟩⟩,⟨⟨(R u1 Z39 1),Z1222,Z2340,Z3550⟩,⟨Z373,(R u27 Z1558 27),Z2483,Z3854⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z1801 100),(R Z2802 u120 120),(R Z4046 u120 120)⟩,⟨(R Z1038 u116 116),Z2020,Z3226,Z4148⟩⟩,⟨⟨(R u1 Z91 1),(R u27 Z1352 27),(R u78 Z2368 78),Z3639⟩,⟨(R u1 Z408 1),Z1614,(R (R Z2565 u58 58) u178 178),Z3913⟩,⟨(R u79 Z775 79),(R u37 (R Z1888 u5 5) 37),Z2851,Z4082⟩,⟨(R u85 Z1073 85),(R Z2061 u120 120),(R (R Z3311 u120 120) u124 124),(R u85 Z1073 85)⟩⟩,⟨⟨Z139,(R u21 Z1462 21),(R Z2405 u15 15),Z3697⟩,⟨(R u12 Z475 12),Z1658,(R (R (R Z2642 u113 113) u116 116) u123 123),Z4004⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),(R u57 Z2923 57),Z4101⟩,⟨(R u21 Z1131 21),Z2181,Z3359,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1196,(R u37 Z2281 37),Z3503⟩,⟨(R (R Z326 u5 5) u15 15),(R u78 Z1538 78),Z2437,Z3795⟩,⟨(R u12 Z566 12),Z1756,Z2767,(R Z4032 u20 20)⟩,⟨(R u27 Z956 27),(R u37 Z1974 37),Z3167,Z4134⟩⟩,⟨⟨(R u1 Z44 1),(R u57 Z1242 57),(R Z2351 u14 14),Z3601⟩,⟨Z382,(R u27 Z1571 27),Z2487,Z3872⟩,⟨(R u78 Z719 78),(R u100 Z1862 100),Z2812,Z4066⟩,⟨(R u21 Z1044 21),Z2027,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4153⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u78 Z2373 78),Z3649⟩,⟨(R u1 Z421 1),(R (R Z1630 u64 64) u160 160),Z2594,(R Z3982 u20 20)⟩,⟨(R u12 Z796 12),(R u101 Z1892 101),Z2860,Z4086⟩,⟨(R u21 Z1078 21),(R u57 Z2076 57),Z3318,(R u21 Z1078 21)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1501,Z2411,Z3706⟩,⟨(R u78 Z492 78),(R u37 (R u1 Z1677 1) 37),Z2648,(R Z4010 u120 120)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1933 101),(R u57 Z2927 57),Z4116⟩,⟨(R u21 Z1141 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3390,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1203 u20 20),(R Z2299 u173 173),Z3519⟩,⟨(R u79 Z335 79),(R u78 Z1542 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3816⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1785,Z2773,Z4037⟩,⟨Z972,(R u101 Z1987 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4139⟩⟩,⟨⟨(R u65 Z67 65),Z1288,(R Z2355 u14 14),Z3608⟩,⟨Z395,(R u79 Z1587 79),Z2547,Z3903⟩,⟨(R u79 Z756 79),(R (R u100 Z1868 100) u116 116),Z2823,Z4071⟩,⟨(R u21 Z1052 21),(R Z2036 u36 36),(R (R Z3259 u123 123) u125 125),Z4159⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1443 u76 76) u91 91) u124 124),Z2383,Z3665⟩,⟨(R u65 Z443 65),Z1641,Z2610,Z3991⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1898 101),Z2871,Z4091⟩,⟨(R u21 Z1085 21),Z2122,Z3323,(R u21 Z1085 21)⟩⟩,⟨⟨Z179,Z1513,(R u79 Z2415 79),Z3747⟩,⟨(R Z509 u76 76),Z1712,(R (R Z2670 u20 20) u36 36),(R Z4017 u20 20)⟩,⟨Z902,(R u101 Z1938 101),(R u122 (R u121 Z2978 121) 122),(R Z4120 u120 120)⟩,⟨(R Z1154 u151 151),(R Z2218 u105 105),Z3447,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1214,Z2329,Z3525⟩,⟨Z367,Z1548,Z2467,Z3821⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1796 100),Z2778,Z4042⟩,⟨Z1020,(R u101 Z2000 101),(R u122 Z3196 122),Z4143⟩⟩,⟨⟨Z87,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2362 78),Z3612⟩,⟨Z403,(R u79 Z1599 79),Z2557,Z3909⟩,⟨(R u79 Z771 79),(R u37 Z1875 37),Z2830,(R Z4075 u120 120)⟩,⟨(R u85 Z1064 85),(R u100 Z2048 100),Z3293,(R Z4164 u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1449 21),Z2390,Z3689⟩,⟨(R u12 Z463 12),Z1654,(R (R Z2618 u59 59) u179 179),Z3998⟩,⟨(R u79 Z813 79),(R u37 Z1906 37),(R (R Z2881 u64 64) u184 184),(R Z4095 u120 120)⟩,⟨(R u85 Z1112 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3351,(R u85 Z1112 85)⟩⟩,⟨⟨Z247,(R Z1524 u14 14),Z2420,Z3754⟩,⟨(R u27 (R u12 Z520 12) 27),(R Z1734 u36 36),(R u37 (R u21 Z2719 21) 37),(R Z4023 u20 20)⟩,⟨Z920,Z1958,(R u122 (R u121 Z2982 121) 122),Z4125⟩,⟨(R u85 Z1168 85),(R (R Z2222 u105 105) u123 123),Z3488,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1190,(R (R Z2272 u76 76) u124 124),Z3498⟩,⟨(R u78 Z288 78),(R u78 Z1532 78),(R u79 Z2427 79),Z3767⟩,⟨(R u79 Z551 79),(R u100 Z1752 100),Z2764,(R Z4028 u20 20)⟩,⟨Z936,(R u37 Z1970 37),(R u57 Z3118 57),Z4131⟩⟩,⟨⟨(R u1 Z40 1),Z1225,Z2341,Z3551⟩,⟨(R Z375 u136 136),(R u27 Z1560 27),Z2484,Z3866⟩,⟨(R u78 Z651 78),Z1809,(R Z2803 u120 120),Z4048⟩,⟨(R Z1039 u116 116),Z2021,Z3227,Z4149⟩⟩,⟨⟨(R u1 Z92 1),(R u27 Z1355 27),Z2369,Z3641⟩,⟨(R u1 Z414 1),Z1620,(R (R Z2566 u58 58) u178 178),(R Z3914 u120 120)⟩,⟨Z777,(R u101 Z1889 101),(R Z2853 u120 120),Z4083⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2067 57),(R (R Z3312 u120 120) u124 124),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z141,(R Z1470 u157 157),(R Z2406 u15 15),Z3701⟩,⟨Z479,Z1659,(R (R Z2643 u113 113) u116 116),Z4007⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1913 37),(R u57 Z2924 57),Z4102⟩,⟨(R u21 Z1132 21),Z2188,Z3372,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1197,(R u37 Z2284 37),Z3505⟩,⟨(R u79 Z331 79),Z1539,Z2439,Z3810⟩,⟨(R u12 Z570 12),Z1763,Z2768,(R Z4033 u20 20)⟩,⟨(R Z959 u20 20),(R Z1983 u167 167),Z3168,Z4135⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z1245 57),(R Z2352 u14 14),Z3602⟩,⟨Z383,(R Z1577 u15 15),(R u57 Z2490 57),Z3899⟩,⟨(R u78 Z720 78),(R (R u100 Z1865 100) u116 116),Z2813,Z4068⟩,⟨(R u21 Z1046 21),Z2031,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4154 u120 120)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u78 Z2375 78),Z3651⟩,⟨(R Z429 u137 137),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2601,Z3983⟩,⟨Z797,(R u101 Z1894 101),Z2862,Z4087⟩,⟨(R u21 Z1080 21),(R u57 Z2080 57),Z3319,(R u21 Z1080 21)⟩⟩,⟨⟨Z173,Z1504,(R u79 Z2412 79),Z3742⟩,⟨(R u78 Z502 78),(R u37 (R u1 Z1678 1) 37),(R u60 Z2649 60),Z4013⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),(R u57 Z2928 57),Z4117⟩,⟨(R u21 Z1142 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3417,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1204 u20 20),(R u101 Z2304 101),Z3521⟩,⟨(R u79 Z343 79),(R u78 Z1543 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3817⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1786 u36 36),Z2775,Z4039⟩,⟨(R Z983 u91 91),(R u101 Z1988 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4140⟩⟩,⟨⟨(R u65 Z68 65),Z1296,Z2356,Z3609⟩,⟨Z399,Z1588,Z2548,Z3905⟩,⟨(R u79 Z761 79),(R (R u100 Z1869 100) u116 116),Z2824,Z4072⟩,⟨(R u21 Z1057 21),(R u100 Z2042 100),(R (R Z3260 u123 123) u125 125),Z4160⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1444 u76 76) u91 91) u124 124),Z2385,Z3666⟩,⟨(R (R Z455 u89 89) u105 105),Z1650,Z2613,Z3992⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1901 101),Z2875,Z4092⟩,⟨(R u85 Z1106 85),Z2135,Z3325,(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1515,Z2416,Z3749⟩,⟨Z512,Z1729,Z2700,(R Z4019 u20 20)⟩,⟨Z903,(R u101 Z1940 101),(R u122 (R u121 Z2979 121) 122),Z4122⟩,⟨(R u85 Z1156 85),(R (R Z2219 u105 105) u123 123),Z3449,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨Z35,Z1216,Z2330,Z3545⟩,⟨Z370,Z1553,Z2469,Z3822⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1797 100),Z2796,Z4043⟩,⟨Z1026,Z2009,(R Z3208 u125 125),(R Z4144 u120 120)⟩⟩,⟨⟨Z88,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2365 78),Z3613⟩,⟨Z404,Z1606,Z2560,Z3910⟩,⟨(R u79 Z772 79),(R u37 Z1879 37),Z2832,Z4077⟩,⟨(R u85 Z1065 85),(R u100 Z2050 100),Z3294,Z4167⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1452 21),Z2394,Z3690⟩,⟨Z469,Z1655,(R (R Z2619 u59 59) u179 179),Z4000⟩,⟨(R u78 Z817 78),(R u37 Z1907 37),(R (R Z2883 u64 64) u184 184),(R Z4096 u120 120)⟩,⟨Z1128,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3352,Z1128⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z1525 u14 14),(R u79 Z2421 79),Z3755⟩,⟨(R u12 Z521 12),(R Z1735 u36 36),(R u37 (R u21 Z2720 21) 37),(R Z4024 u20 20)⟩,⟨Z923,(R u37 Z1959 37),(R u57 Z3106 57),Z4126⟩,⟨(R u85 Z1170 85),Z2250,Z3489,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1191,Z2276,Z3500⟩,⟨(R u78 Z291 78),(R u78 Z1536 78),(R u79 Z2428 79),Z3769⟩,⟨(R u79 Z556 79),(R u100 Z1753 100),Z2765,(R Z4029 u20 20)⟩,⟨(R u27 Z954 27),(R u37 Z1972 37),Z3129,Z4132⟩⟩,⟨⟨(R u1 Z41 1),(R Z1232 u120 120),Z2343,Z3598⟩,⟨(R Z376 u136 136),Z1562,Z2485,Z3868⟩,⟨(R u78 Z706 78),Z1811,Z2806,Z4049⟩,⟨(R Z1040 u116 116),Z2025,Z3231,(R Z4150 u120 120)⟩⟩,⟨⟨(R u1 Z99 1),(R u27 Z1358 27),(R u78 Z2370 78),Z3644⟩,⟨(R u1 Z415 1),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3916⟩,⟨(R u12 Z794 12),(R u101 Z1890 101),(R Z2855 u120 120),Z4084⟩,⟨Z1076,(R u57 Z2070 57),(R (R Z3316 u120 120) u124 124),Z1076⟩⟩,⟨⟨(R u12 Z146 12),(R (R Z1496 u89 89) u125 125),(R Z2408 u15 15),Z3703⟩,⟨(R Z484 u14 14),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2644 u113 113) u116 116) u123 123),Z4008⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1931 u166 166),(R u57 Z2925 57),Z4114⟩,⟨(R u21 Z1133 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3378,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1198,(R u37 Z2287 37),Z3506⟩,⟨Z333,(R u78 Z1540 78),Z2444,Z3811⟩,⟨(R u12 Z576 12),Z1765,Z2770,Z4035⟩,⟨Z968,(R u101 Z1985 101),Z3178,Z4136⟩⟩,⟨⟨(R u65 Z62 65),(R u57 (R u27 Z1248 27) 57),(R Z2353 u14 14),Z3603⟩,⟨Z386,(R u79 Z1582 79),Z2511,(R Z3900 u20 20)⟩,⟨(R u78 Z721 78),(R u100 Z1866 100),Z2814,Z4069⟩,⟨(R u21 Z1048 21),(R Z2033 u36 36),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4155 u120 120)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2376,Z3661⟩,⟨(R u65 Z434 65),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2604,Z3984⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1895 101),Z2863,Z4088⟩,⟨(R u21 Z1081 21),Z2086,Z3321,(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z174 100),Z1507,Z2413,Z3745⟩,⟨(R u78 Z503 78),(R u101 (R u65 Z1692 65) 101),(R u60 Z2652 60),Z4014⟩,⟨Z883,(R u101 Z1935 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4118⟩,⟨(R u21 Z1143 21),Z2205,Z3418,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1205 u20 20),(R u101 Z2311 101),Z3522⟩,⟨(R Z349 u69 69),(R u78 Z1545 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3818⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1787 u36 36),Z2776,Z4040⟩,⟨(R Z988 u91 91),(R u101 Z1996 101),(R (R Z3183 u58 58) u190 190),Z4141⟩⟩,⟨⟨(R u65 Z69 65),Z1305,Z2358,Z3610⟩,⟨Z400,(R u79 Z1589 79),Z2551,Z3907⟩,⟨(R u79 Z764 79),(R (R u100 Z1870 100) u116 116),Z2826,Z4073⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2044 100),(R Z3261 u125 125),Z4161⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1445 u76 76) u91 91) u124 124),Z2387,Z3668⟩,⟨Z459,Z1652,(R (R Z2615 u59 59) u179 179),Z3995⟩,⟨(R u79 Z811 79),(R u101 (R Z1904 u69 69) 101),Z2878,Z4093⟩,⟨(R u85 Z1108 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3327,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1518,(R u79 Z2417 79),Z3752⟩,⟨(R u27 (R u12 Z515 12) 27),Z1730,(R u37 (R u21 Z2710 21) 37),(R Z4020 u20 20)⟩,⟨(R Z904 u20 20),(R u101 Z1941 101),(R u122 (R u121 Z2980 121) 122),Z4123⟩,⟨(R u85 Z1159 85),(R (R Z2220 u105 105) u123 123),Z3469,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1219,Z2332,Z3546⟩,⟨Z371,(R u27 Z1554 27),Z2473,Z3823⟩,⟨(R u79 (R u78 Z645 78) 79),(R u100 Z1799 100),Z2799,Z4044⟩,⟨Z1032,Z2011,Z3211,Z4146⟩⟩,⟨⟨(R u1 Z89 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2366,Z3632⟩,⟨Z405,Z1608,(R (R Z2562 u58 58) u178 178),Z3911⟩,⟨(R u79 Z773 79),(R u37 Z1880 37),Z2849,Z4078⟩,⟨(R u85 Z1068 85),Z2052,Z3300,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1456 21),Z2399,Z3691⟩,⟨(R u12 Z473 12),Z1656,Z2639,Z4001⟩,⟨(R u78 Z818 78),(R u37 Z1908 37),(R (R Z2884 u64 64) u184 184),Z4099⟩,⟨Z1129,(R Z2165 u105 105),Z3353,Z1129⟩⟩,⟨⟨(R u78 Z284 78),Z1527,(R u79 Z2424 79),Z3756⟩,⟨(R u27 (R u12 Z522 12) 27),(R u100 Z1749 100),(R u101 (R u85 Z2736 85) 101),(R Z4025 u20 20)⟩,⟨Z924,(R u37 Z1960 37),(R u57 Z3111 57),Z4127⟩,⟨(R u85 Z1171 85),(R u100 Z2251 100),Z3491,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1192,(R u37 Z2278 37),Z3501⟩,⟨(R Z296 u69 69),Z1537,Z2435,Z3774⟩,⟨(R (R Z562 u76 76) u91 91),(R u100 Z1754 100),Z2766,(R (R Z4030 u20 20) u120 120)⟩,⟨Z955,(R u37 Z1973 37),Z3158,Z4133⟩⟩,⟨⟨(R u1 Z43 1),(R u57 (R u27 Z1239 27) 57),Z2346,Z3599⟩,⟨(R Z377 u136 136),(R u27 Z1566 27),Z2486,Z3870⟩,⟨(R u78 Z718 78),(R u100 Z1857 100),Z2811,Z4065⟩,⟨(R Z1041 u116 116),Z2026,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4152⟩⟩,⟨⟨(R u1 Z100 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u78 Z2371 78),Z3645⟩,⟨(R u1 Z417 1),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2590 u113 113) u116 116),Z3917⟩,⟨(R u12 Z795 12),(R u101 Z1891 101),(R Z2856 u120 120),Z4085⟩,⟨(R u21 Z1077 21),(R u57 Z2074 57),Z3317,(R u21 Z1077 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1500,Z2409,Z3704⟩,⟨(R u78 Z491 78),(R u37 (R u1 Z1672 1) 37),(R (R Z2646 u113 113) u123 123),(R Z4009 u120 120)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1932 101),(R u57 Z2926 57),Z4115⟩,⟨(R u21 Z1140 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3388,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1202,(R u37 Z2290 37),Z3517⟩,⟨(R u79 Z334 79),Z1541,Z2450,Z3814⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1782,Z2771,Z4036⟩,⟨Z969,(R u101 Z1986 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4137 u120 120)⟩⟩,⟨⟨(R u65 Z65 65),(R u57 (R u27 Z1251 27) 57),(R Z2354 u14 14),Z3604⟩,⟨Z389,Z1583,Z2541,Z3901⟩,⟨(R u78 Z723 78),(R (R u100 Z1867 100) u116 116),Z2815,Z4070⟩,⟨(R u21 Z1050 21),(R Z2034 u36 36),(R (R Z3258 u123 123) u125 125),Z4158⟩⟩,⟨⟨(R Z113 u131 131),Z1431,Z2382,Z3663⟩,⟨(R u65 Z437 65),Z1634,Z2607,Z3988⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1896 101),Z2869,Z4090⟩,⟨(R u21 Z1083 21),Z2117,Z3322,(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1511,Z2414,Z3746⟩,⟨(R u78 Z504 78),(R u101 (R u65 Z1698 65) 101),(R u60 Z2658 60),Z4016⟩,⟨Z901,(R u101 Z1936 101),(R u122 (R u121 Z2977 121) 122),Z4119⟩,⟨(R u21 Z1144 21),(R (R Z2217 u105 105) u123 123),Z3445,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1213,(R (R Z2325 u105 105) u125 125),Z3524⟩,⟨Z353,(R u78 Z1546 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3820⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1788 u36 36),Z2777,Z4041⟩,⟨Z1016,(R u101 Z1998 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4142⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2359 78),Z3611⟩,⟨Z401,(R u79 Z1595 79),Z2553,Z3908⟩,⟨(R u79 Z765 79),(R u37 Z1873 37),Z2829,Z4074⟩,⟨(R u85 Z1061 85),Z2046,(R (R Z3263 u123 123) u125 125),(R Z4163 u120 120)⟩⟩,⟨⟨(R u65 Z125 65),Z1447,Z2388,Z3670⟩,⟨(R u12 Z462 12),Z1653,(R (R Z2616 u59 59) u179 179),Z3996⟩,⟨(R u79 Z812 79),Z1905,(R (R Z2880 u64 64) u184 184),Z4094⟩,⟨(R u85 Z1111 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3328,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z186 100),(R Z1521 u14 14),(R u79 Z2418 79),Z3753⟩,⟨(R u12 Z516 12),Z1732,(R u37 (R u21 Z2716 21) 37),(R Z4021 u20 20)⟩,⟨(R Z906 u20 20),Z1957,(R u122 (R u121 Z2981 121) 122),Z4124⟩,⟨(R u85 Z1167 85),(R Z2221 u123 123),Z3473,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1220,Z2335,Z3547⟩,⟨Z372,Z1557,Z2480,Z3825⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1800 100),(R Z2801 u120 120),Z4045⟩,⟨Z1036,Z2019,Z3225,Z4147⟩⟩,⟨⟨(R u1 Z90 1),(R Z1335 u89 89),Z2367,Z3635⟩,⟨Z406,Z1609,(R (R Z2563 u58 58) u178 178),Z3912⟩,⟨(R u79 Z774 79),(R u37 Z1885 37),Z2850,Z4081⟩,⟨(R u85 Z1069 85),(R u100 Z2055 100),Z3306,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1461 21),(R Z2404 u15 15),Z3694⟩,⟨(R u12 Z474 12),Z1657,(R (R (R Z2641 u113 113) u116 116) u123 123),Z4002⟩,⟨(R u78 Z819 78),(R u37 Z1910 37),(R (R Z2885 u64 64) u184 184),Z4100⟩,⟨(R u21 Z1130 21),Z2170,Z3357,(R u21 Z1130 21)⟩⟩,⟨⟨Z285,(R u78 Z1529 78),Z2425,Z3757⟩,⟨(R u27 Z528 27),(R u100 Z1750 100),(R u101 (R u85 Z2742 85) 101),(R Z4026 u20 20)⟩,⟨Z925,(R u37 Z1961 37),(R u57 Z3112 57),Z4128⟩,⟨Z1180,(R u100 Z2254 100),Z3495,Z1180⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
