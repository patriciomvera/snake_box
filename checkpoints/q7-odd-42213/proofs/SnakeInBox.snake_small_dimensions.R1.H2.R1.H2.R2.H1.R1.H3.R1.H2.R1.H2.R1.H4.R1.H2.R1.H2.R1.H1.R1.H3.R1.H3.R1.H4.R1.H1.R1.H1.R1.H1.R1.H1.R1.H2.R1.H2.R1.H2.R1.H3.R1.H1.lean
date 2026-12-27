import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2742139 : Store4 := (node (node (node (node (node (lf 57349) (lf 4058562945784431820814) (lf 9224371956933029675162) (lf 3227907)) (node (lf 112161729912964) (lf 1107989974220161174) (lf 59380406452260) (lf 3227973)) (node (lf 14429905047) (lf 1613957) (lf 69826438291535) (lf 126454038577176)) (node (lf 56627600613383) (lf 16040714383) (lf 140754200477928) (lf 56627600613383))) (node (node (lf 10000343173) (lf 11215841098488869093392) (lf 69825498701915) (lf 3227925)) (node (lf 7674638256168252833928) (lf 68723570810925) (lf 9076870068535266394310) (lf 3293521)) (node (lf 87971199090824) (lf 1035945575865442438) (lf 140203773255855) (lf 100066832859176)) (node (lf 26940786663461) (lf 16175079633) (lf 1144052860663316666) (lf 26940786663461))) (node (node (lf 4765048839) (lf 3557187603) (lf 17114587355) (lf 3162407)) (node (lf 1243006692703223812) (lf 1564859) (lf 15638241449) (lf 3244397)) (node (lf 15100813457) (lf 1679437) (lf 9445818464107209818288) (lf 131953610063926)) (node (lf 1044931881915941000) (lf 14765670548) (lf 69827243663455) (lf 1044931881915941000))) (node (node (lf 9739988966106397196292) (lf 103915996881045) (lf 1153045214564942032) (lf 3326257)) (node (lf 47832446984199) (lf 17248542909) (lf 132507057823949) (lf 98965710602256)) (node (lf 95119098552453) (lf 5436465223) (lf 2056371) (lf 131956697071716)) (node (lf 12684992677) (lf 1108007568553951382) (lf 17249067261) (lf 12684992677)))) (node (node (node (lf 1106053) (lf 12819226791) (lf 1567305453124927564) (lf 3318163)) (node (lf 113809185431687) (lf 4228358203) (lf 1044961022799544484) (lf 3227975)) (node (lf 13745439023113) (lf 56630687948871) (lf 13503584177088541540398) (lf 1376296)) (node (lf 10847144907794660253702) (lf 62128917192781) (lf 17181909224) (lf 10847144907794660253702))) (node (node (lf 11074117765) (lf 11879702673) (lf 69825364451415) (lf 3277079)) (node (lf 5570207763) (lf 12685107381) (lf 9076870068535266164902) (lf 3342675)) (node (lf 10805797015) (lf 127557309087940) (lf 62129856946257) (lf 139649252048936)) (node (lf 26391030841380) (lf 1728595) (lf 68727664902236) (lf 26391030841380))) (node (node (lf 13355786375) (lf 12282405043) (lf 17114587343) (lf 3326247)) (node (lf 99516071190661) (lf 17114325175) (lf 1941613) (lf 3162479)) (node (lf 15100813457) (lf 6241755205) (lf 1007699) (lf 123159664394326)) (node (lf 1532077) (lf 1761367) (lf 69827176546398) (lf 1532077))) (node (node (lf 92919001325703) (lf 846776247694688404) (lf 1859683) (lf 3195197)) (node (lf 100615582834835) (lf 17248526513) (lf 132507057627309) (lf 125353990062096)) (node (lf 125905424130181) (lf 7449731143) (lf 1126035161941164210) (lf 131956831289446)) (node (lf 15906349229) (lf 6376104027) (lf 17249067233) (lf 15906349229)))) (node (node (node (lf 1409359877) (lf 8781505959783715618958) (lf 16980353243) (lf 3211529)) (node (lf 927837190414786694) (lf 8254906427) (lf 61029808365639) (lf 3195211)) (node (lf 13745371906056) (lf 1468229559387742214) (lf 140203907735783) (lf 1835104)) (node (lf 127005338443943) (lf 12396716465226540220432) (lf 8389615675) (lf 127005338443943))) (node (node (lf 7231862348606289805445) (lf 11879686289) (lf 140202833862875) (lf 3277083)) (node (lf 10403094675) (lf 16980091053) (lf 128108608659625) (lf 3162463)) (node (lf 999903581619536014) (lf 127557309071496) (lf 62129789829168) (lf 126455917625396)) (node (lf 92919941079177) (lf 1761491) (lf 141304224768221) (lf 92919941079177))) (node (node (lf 13355901063) (lf 12282388627) (lf 53332689952801) (lf 3260715)) (node (lf 810731505810817156) (lf 12819325111) (lf 68727060930637) (lf 3309935)) (node (lf 29139809902597) (lf 14832771277) (lf 679987) (lf 138552827412566)) (node (lf 4094042157) (lf 52232641372183) (lf 9445881521099734106334) (lf 4094042157))) (node (node (lf 10268778629) (lf 30239992635415) (lf 15436906723) (lf 3211583)) (node (lf 100615582834823) (lf 1153025970829394080) (lf 1080994217999302828) (lf 139647641436176)) (node (lf 810742502202318980) (lf 4058707078566841466894) (lf 16712130743) (lf 139654083887216)) (node (lf 4228259887) (lf 6376087635) (lf 17249050849) (lf 4228259887)))) (node (node (node (lf 4630683653) (lf 62125695688721) (lf 16980353229) (lf 3260685)) (node (lf 7674566190327676371080) (lf 16845856923) (lf 60480052543526) (lf 3342667)) (node (lf 720660063086346376) (lf 15503909063) (lf 132507191861423) (lf 2031736)) (node (lf 127005875298439) (lf 132506252353743) (lf 16980599003) (lf 127005875298439))) (node (node (lf 4764803079) (lf 16174686353) (lf 140202833862863) (lf 3244321)) (node (lf 7748434236364146507923) (lf 69823216672815) (lf 16175145189) (lf 3309923)) (node (lf 10805780625) (lf 181425459019852) (lf 132507057856689) (lf 117659958689846)) (node (lf 1044931881915957412) (lf 14698569875) (lf 1153060609606779068) (lf 1044931881915957412))) (node (node (lf 22541666164743) (lf 32988906012692) (lf 53332622934048) (lf 3211569)) (node (lf 30238247673863) (lf 140200551833775) (lf 13429734148748914294828) (lf 3219847)) (node (lf 55528894275589) (lf 15906611405) (lf 2023635) (lf 131956428636256)) (node (lf 7315365933) (lf 51682885550102) (lf 9445881518900173848766) (lf 7315365933))) (node (node (lf 11342651529) (lf 30239925518358) (lf 55531981545509) (lf 3326271)) (node (lf 14429642899) (lf 178125984538628) (lf 62129856897103) (lf 100065759117336)) (node (lf 30239724216359) (lf 14027448463) (lf 16577781975) (lf 30239724216359)) (node (lf 3154436111) (lf 16846135515) (lf 9482770506747171700960) (lf 3154436111))))) (node (node (node (node (lf 155653) (lf 11879702695) (lf 1810525) (lf 3252619)) (node (lf 1215997189231337478) (lf 1107986125593821334) (lf 130307766132933) (lf 3260741)) (node (lf 118209782145159) (lf 15369609413) (lf 69826438291503) (lf 131951596797976)) (node (lf 56628540203047) (lf 1712209) (lf 140754200477928) (lf 56628540203047))) (node (node (lf 11074084997) (lf 11216124826914795126800) (lf 53332690001999) (lf 3277077)) (node (lf 1543675923) (lf 1423171021246464044) (lf 9076870068535266394278) (lf 3162451)) (node (lf 155035032051730) (lf 15638077639) (lf 1080995317645164718) (lf 117659019165736)) (node (lf 22542605918217) (lf 15101206673) (lf 2072701) (lf 22542605918217))) (node (node (lf 9597689991) (lf 3959873587) (lf 140202699579599) (lf 3211559)) (node (lf 1243022085866012676) (lf 17114325179) (lf 16712081641) (lf 3260781)) (node (lf 1843361) (lf 5436448837) (lf 9445818464106941382832) (lf 136351656640566)) (node (lf 483373) (lf 14094467220) (lf 69827243663423) (lf 483373))) (node (node (lf 9740061023700435124228) (lf 103366241173668) (lf 1153045214564941984) (lf 3162419)) (node (lf 10256632912558071889926) (lf 12819243169) (lf 132507057823917) (lf 100065222246416)) (node (lf 125905692598437) (lf 6376005711) (lf 1859795) (lf 136354743648356)) (node (lf 11611185293) (lf 1108003719927611542) (lf 141304358969569) (lf 11611185293)))) (node (node (node (lf 1204359) (lf 11745419407) (lf 1567320846287716428) (lf 3326211)) (node (lf 11745239183) (lf 4094124083) (lf 1062975421309026468) (lf 3293511)) (node (lf 18143619768329) (lf 56630687883271) (lf 13503521126143398363182) (lf 1474612)) (node (lf 10847144912193109417990) (lf 53331750395921) (lf 2056315) (lf 10847144912193109417990))) (node (node (lf 11074183301) (lf 16174686383) (lf 69825364418639) (lf 3293463)) (node (lf 5570224147) (lf 16980091067) (lf 9076870067985174806694) (lf 3178845)) (node (lf 14966595735) (lf 114362498449544) (lf 62129856946225) (lf 100067638165556)) (node (lf 22542538801160) (lf 6107619411) (lf 68727664902204) (lf 22542538801160))) (node (node (lf 11208351879) (lf 12550840499) (lf 1843297) (lf 3162411)) (node (lf 10268876933) (lf 1564847) (lf 68727060930661) (lf 3211631)) (node (lf 1351717) (lf 7315497029) (lf 1007667) (lf 125358687682646)) (node (lf 12483674284) (lf 52232641470535) (lf 69827176546366) (lf 12483674284))) (node (node (lf 10268778631) (lf 103366241058964) (lf 6913040483) (lf 3244349)) (node (lf 10268893319) (lf 104466222547104) (lf 139104127590605) (lf 126453501706256)) (node (lf 125906229502117) (lf 5302181903) (lf 17114800375) (lf 138553901154406)) (node (lf 15906218125) (lf 6241869907) (lf 141304224751841) (lf 15906218125)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 15101305037) (lf 3227913)) (node (lf 26940249612297) (lf 4501284810151336230938) (lf 56631493189671) (lf 3244363)) (node (lf 17593863946248) (lf 14430101703) (lf 132507192058031) (lf 1867876)) (node (lf 100616656707719) (lf 15101206735) (lf 8523833435) (lf 100616656707719))) (node (node (lf 1105927) (lf 16174686381) (lf 15101321435) (lf 3293467)) (node (lf 12013707411) (lf 139100905971885) (lf 16175145191) (lf 3211615)) (node (lf 1318945) (lf 647245) (lf 508967238280806448) (lf 131953475846196)) (node (lf 97318121808009) (lf 1794259) (lf 139104127525053) (lf 97318121808009))) (node (node (lf 13356032135) (lf 1482805) (lf 53332555735073) (lf 3309867)) (node (lf 1237015) (lf 140200551866551) (lf 68727060930605) (lf 3342703)) (node (lf 55528894308389) (lf 15906513101) (lf 67076786634802) (lf 139652339056726)) (node (lf 7315267629) (lf 51682885648454) (lf 9445881521099734106302) (lf 7315267629))) (node (node (lf 11342520453) (lf 34638307581975) (lf 1876069) (lf 3244351)) (node (lf 118207768879239) (lf 140750240481440) (lf 1135039063399170220) (lf 1245208)) (node (lf 1026915284316102788) (lf 14027448519) (lf 17114783975) (lf 139654889193596)) (node (lf 3288719375) (lf 8255168603) (lf 17249018097) (lf 3288719375)))) (node (node (node (lf 4630814725) (lf 26941055115281) (lf 1135030266232520908) (lf 3162383)) (node (lf 7674638247921714299016) (lf 9224227824150620029082) (lf 56631426072614) (lf 3178833)) (node (lf 87971199107220) (lf 14430036103) (lf 140203773452495) (lf 2064508)) (node (lf 1035923583082487942) (lf 15101206733) (lf 16980598971) (lf 1035923583082487942))) (node (node (lf 1543626759) (lf 1466419) (lf 15101321423) (lf 3178789)) (node (lf 1220629) (lf 1432179320012849198) (lf 132506789388457) (lf 3342691)) (node (lf 1319065) (lf 1695949) (lf 141303419347153) (lf 123157516910646)) (node (lf 8560081976655523119240) (lf 14832787605) (lf 1139548160517701820) (lf 8560081976655523119240))) (node (node (lf 13745036271621) (lf 29140413874196) (lf 53332622835744) (lf 3244337)) (node (lf 47830433718279) (lf 17114325175) (lf 13429788193594314162220) (lf 83572547584016)) (node (lf 10773132750418941878276) (lf 14832738445) (lf 2023603) (lf 138553498501216)) (node (lf 11879686309) (lf 423386199232135190) (lf 9408965512754617893054) (lf 11879686309))) (node (node (lf 6198790635083801870468) (lf 34088551759894) (lf 59380406698052) (lf 3350935)) (node (lf 118209782145171) (lf 1679557) (lf 62129856897071) (lf 117657945423896)) (node (lf 56628003282983) (lf 14966972615) (lf 16577781943) (lf 56628003282983)) (node (lf 7449468967) (lf 14832853147) (lf 3162371) (lf 7449468967))))) (node (node (node (node (lf 155655) (lf 12819243183) (lf 68725987057755) (lf 3260675)) (node (lf 1216014783430647814) (lf 1107989974220062870) (lf 1062977070778040516) (lf 3342661)) (node (lf 1253401) (lf 15369543813) (lf 61029808201775) (lf 138548666662936)) (node (lf 56628540137479) (lf 62128917192783) (lf 17181909238) (lf 56628540137479))) (node (node (lf 13221568645) (lf 11879702697) (lf 69825498701911) (lf 3211543)) (node (lf 1812111379) (lf 1423205656064114732) (lf 8781695141208057757862) (lf 3195219)) (node (lf 155037179535378) (lf 15637995657) (lf 1144046262788145326) (lf 131952670539816)) (node (lf 26940786663433) (lf 16174948497) (lf 68727732019293) (lf 26940786663433))) (node (node (lf 10134560903) (lf 3691405331) (lf 14967038159) (lf 3227943)) (node (lf 10268876947) (lf 12819292335) (lf 16175145129) (lf 3309933)) (node (lf 10805780625) (lf 6241787981) (lf 9445818463007429755056) (lf 138550679928886)) (node (lf 483375) (lf 120960373522580) (lf 69827243532351) (lf 483375))) (node (node (lf 84122371432583) (lf 103366241173652) (lf 1153045214564843680) (lf 3227955)) (node (lf 10256777044238822162438) (lf 17248542897) (lf 139104396091597) (lf 117657408552976)) (node (lf 99517145063557) (lf 7449747535) (lf 1859763) (lf 138553766936676)) (node (lf 15906218149) (lf 1108007568553853078) (lf 17249067257) (lf 15906218149)))) (node (node (node (lf 9798992004) (lf 16040583343) (lf 15101305051) (lf 3350935)) (node (lf 13892722831) (lf 8254890043) (lf 1062977070777794724) (lf 3342663)) (node (lf 18143619751945) (lf 1468220762757849094) (lf 13503584177088541343790) (lf 1490998)) (node (lf 100617059377319) (lf 62128917192721) (lf 8523849851) (lf 100617059377319))) (node (node (lf 13221666949) (lf 11879686313) (lf 12913288357382577635406) (lf 3195163)) (node (lf 3025491222364862709779) (lf 12685058221) (lf 132506789404901) (lf 3277149)) (node (lf 855771900466610318) (lf 1044949476048404616) (lf 62129856716849) (lf 117659824472116)) (node (lf 26391030841352) (lf 5839151123) (lf 68727664771132) (lf 26391030841352))) (node (node (lf 13355835527) (lf 12148170899) (lf 53332690051153) (lf 3195179)) (node (lf 12147957909) (lf 17114325167) (lf 62129722662989) (lf 3244399)) (node (lf 29140078370853) (lf 7315628109) (lf 811091) (lf 126458199326806)) (node (lf 1417261) (lf 52232641470487) (lf 69827176415294) (lf 1417261))) (node (node (lf 11342520455) (lf 1499191) (lf 194620404039779) (lf 3277117)) (node (lf 12282175639) (lf 140750240579760) (lf 139104127590573) (lf 131951059927056)) (node (lf 125905692565637) (lf 7449862223) (lf 16712130791) (lf 139653412798566)) (node (lf 1433647) (lf 8255152219) (lf 17249050873) (lf 1433647)))) (node (node (node (lf 4630585349) (lf 26941189333009) (lf 16980386013) (lf 3178765)) (node (lf 2951623176328392572936) (lf 16845873339) (lf 61029808136231) (lf 3260747)) (node (lf 17593863929864) (lf 15503843527) (lf 140203907735759) (lf 1884262)) (node (lf 127005875314855) (lf 16174948559) (lf 8523833403) (lf 127005875314855))) (node (node (lf 1543577607) (lf 11879653521) (lf 123710025162959) (lf 3326235)) (node (lf 14161191059) (lf 1564735) (lf 16712016103) (lf 3277151)) (node (lf 53328528744465) (lf 745549) (lf 62129789599792) (lf 138550545711156)) (node (lf 128104447385737) (lf 1728659) (lf 1153060609606910172) (lf 128104447385737))) (node (node (lf 1122313) (lf 33538661720085) (lf 53332622934096) (lf 3326251)) (node (lf 30238247673875) (lf 17114325179) (lf 68726792429645) (lf 3252619)) (node (lf 55528088969221) (lf 14832738501) (lf 2056439) (lf 125359358771296)) (node (lf 4094009381) (lf 51682885648406) (lf 9445881521099733975230) (lf 4094009381))) (node (node (lf 10268844169) (lf 34088551858214) (lf 59930162520133) (lf 3277119)) (node (lf 118209782161559) (lf 140750106263712) (lf 1957999) (lf 92369177608216)) (node (lf 1026919682631049348) (lf 14966989007) (lf 17114783959) (lf 1026919682631049348)) (node (lf 7449485359) (lf 4501428942933745877018) (lf 17249018081) (lf 7449485359)))) (node (node (node (lf 2508919334607006007301) (lf 62125695672361) (lf 1826911) (lf 3211535)) (node (lf 7674638256168252850316) (lf 1548349) (lf 60480052314150) (lf 3211601)) (node (lf 84122707067016) (lf 15503777927) (lf 140203773452463) (lf 2080894)) (node (lf 1035927981531652230) (lf 16174948557) (lf 17114816731) (lf 1035927981531652230))) (node (node (lf 2617434119) (lf 3691421747) (lf 17114603743) (lf 3227941)) (node (lf 29138736029715) (lf 1432213954964701230) (lf 16712016101) (lf 3178861)) (node (lf 15100813465) (lf 1794255) (lf 132507057660081) (lf 125356540198966)) (node (lf 1044928033423917192) (lf 14832672917) (lf 1153060608667254972) (lf 1044928033423917192))) (node (node (lf 22541666164741) (lf 32988905898004) (lf 53332488618016) (lf 3260721)) (node (lf 47832447000599) (lf 17114325167) (lf 13429788191944442740780) (lf 1179664)) (node (lf 10773348923201055662084) (lf 8707854109071898083468) (lf 2056419) (lf 139653010145376)) (node (lf 11879686285) (lf 1108007568553951430) (lf 141304359002361) (lf 11879686285))) (node (node (lf 1207006484530069517) (lf 855784546461073558) (lf 59380406698020) (lf 3178821)) (node (lf 12282159239) (lf 15369609413) (lf 69826572574799) (lf 123155503644696)) (node (lf 30239321546759) (lf 16040714439) (lf 16577650871) (lf 30239321546759)) (node (lf 4228243471) (lf 16846151899) (lf 3187075) (lf 4228243471))))) (node (node (node (node (lf 141838207991812) (lf 16040468655) (lf 68725987057741) (lf 3293443)) (node (lf 9731956871) (lf 9076653868811560468630) (lf 1062977070778040484) (lf 3211591)) (node (lf 18143619768341) (lf 1630279) (lf 13503584177088541540430) (lf 139648178307096)) (node (lf 10846928735012546469894) (lf 53331750412305) (lf 16712122600) (lf 10846928735012546469894))) (node (node (lf 10000375941) (lf 97318524493969) (lf 69825498701903) (lf 3227927)) (node (lf 3422724115) (lf 1423205656064065580) (lf 9076843046387410583718) (lf 3277139)) (node (lf 155037179789339) (lf 15637979273) (lf 1974385) (lf 138549740404776)) (node (lf 26940786647049) (lf 8855446076609906966672) (lf 68726792364093) (lf 26940786647049))) (node (node (lf 11208302727) (lf 11289668611578937106450) (lf 17114587351) (lf 3309863)) (node (lf 12147925139) (lf 1564855) (lf 16712016041) (lf 3342701)) (node (lf 15100813465) (lf 7315529805) (lf 1007715) (lf 139650191573046)) (node (lf 163831125229612) (lf 14765555860) (lf 69826438225983) (lf 163831125229612))) (node (node (lf 9731907719) (lf 99517749035156) (lf 1153045214430625952) (lf 3178813)) (node (lf 10268893331) (lf 12685025441) (lf 139104396091565) (lf 123154966773776)) (node (lf 125906229469349) (lf 6375989319) (lf 1728691) (lf 139653278580836)) (node (lf 12684992653) (lf 9076798001593970114710) (lf 17249067249) (lf 12684992653)))) (node (node (node (lf 1089541) (lf 16040452239) (lf 139103322218715) (lf 3178761)) (node (lf 113811198713999) (lf 4228341811) (lf 1892455) (lf 3162443)) (node (lf 17593863946260) (lf 1468229558850871302) (lf 13503584176538181550126) (lf 1753174)) (node (lf 96218610196615) (lf 12396644407632502292496) (lf 8389615707) (lf 96218610196615))) (node (node (lf 13221798021) (lf 132503030833321) (lf 123710025195735) (lf 3244315)) (node (lf 10134659219) (lf 16980091061) (lf 15638257893) (lf 3293533)) (node (lf 999887088542466190) (lf 127556637982856) (lf 62129789829200) (lf 123157382692916)) (node (lf 26391030824968) (lf 1522266157846519826) (lf 68726725247036) (lf 26391030824968))) (node (node (lf 11208417415) (lf 12550856883) (lf 53332690051105) (lf 3244331)) (node (lf 12147925125) (lf 2089151) (lf 62129722662957) (lf 3285391)) (node (lf 55528357437477) (lf 6241755149) (lf 811059) (lf 131955757547606)) (node (lf 3288703013) (lf 47834326425623) (lf 69826371108926) (lf 3288703013))) (node (node (lf 9731907717) (lf 34638307680279) (lf 15504023779) (lf 3326269)) (node (lf 14429659287) (lf 140750240579744) (lf 130307497500845) (lf 138548129792016)) (node (lf 125906229436549) (lf 7449731087) (lf 16712130775) (lf 138554572243056)) (node (lf 3288719399) (lf 6241869851) (lf 17249050865) (lf 3288719399)))) (node (node (node (lf 2483200005) (lf 62125695688745) (lf 139103322218701) (lf 3195149)) (node (lf 114910844690577) (lf 12550824091) (lf 60480052543558) (lf 3293515)) (node (lf 720660063086346376) (lf 13893165191) (lf 140203907735727) (lf 1966192)) (node (lf 127005875364007) (lf 14027448465) (lf 17114833147) (lf 127005875364007))) (node (node (lf 2617319431) (lf 16174686377) (lf 15101321431) (lf 3178785)) (node (lf 14161207443) (lf 69823216705591) (lf 15638257833) (lf 3318163)) (node (lf 158336117121040) (lf 745551) (lf 62129655382064) (lf 139650057355316)) (node (lf 792726454291169416) (lf 14698602707) (lf 1153060609606910140) (lf 792726454291169416))) (node (node (lf 13745036271623) (lf 32988906012708) (lf 436900847076114464) (lf 3178801)) (node (lf 47830433718291) (lf 12819292335) (lf 68726792429613) (lf 3187075)) (node (lf 55528894341157) (lf 15906480325) (lf 2023651) (lf 126458870415456)) (node (lf 7315234853) (lf 47834259308566) (lf 9445881521099197104318) (lf 7315234853))) (node (node (lf 11342585993) (lf 34088551858198) (lf 59930162520101) (lf 3309887)) (node (lf 12282159251) (lf 1613893) (lf 69826572574823) (lf 98966247473176)) (node (lf 1368103) (lf 16040730831) (lf 17114783927) (lf 1368103)) (node (lf 4228243495) (lf 14967087323) (lf 17248952545) (lf 4228243495)))) (node (node (node (lf 9463472261) (lf 62125695639569) (lf 53332690034775) (lf 3178773)) (node (lf 7674638256168252850312) (lf 68723570860085) (lf 128108608413863) (lf 3260753)) (node (lf 87971199107208) (lf 127008023044231) (lf 131407143362735) (lf 98967321215016)) (node (lf 1384489) (lf 132506252353741) (lf 17114816699) (lf 1384489))) (node (node (lf 4764917767) (lf 3959857203) (lf 14967070935) (lf 3309861)) (node (lf 29138736029701) (lf 12819325111) (lf 136904835899561) (lf 3195245)) (node (lf 1319057) (lf 14631420108) (lf 9445818464107210014896) (lf 126456051843126)) (node (lf 1044931881915957384) (lf 14765670596) (lf 2089087) (lf 1044931881915957384))) (node (node (lf 22541666230281) (lf 99517816152213) (lf 123710025212065) (lf 3309873)) (node (lf 47832446984211) (lf 12819341489) (lf 139104396091621) (lf 92368640737296)) (node (lf 99517413531813) (lf 1695823) (lf 2056403) (lf 126459138850916)) (node (lf 15906250925) (lf 999917328870719638) (lf 141304359002353) (lf 15906250925))) (node (node (lf 1207006484530044932) (lf 1107989974220161190) (lf 55531914428452) (lf 3195205)) (node (lf 14429642887) (lf 1876165) (lf 69826572574767) (lf 125354526933016)) (node (lf 56628540153895) (lf 16040845519) (lf 2039929) (lf 56628540153895)) (node (lf 7449600047) (lf 14967070875) (lf 3195139) (lf 7449600047))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dd6184842307a5 0x9f613e855b0509 0x1732142c2490501 0xb340e547778b1a) (w 0x15242e642c38586 0x15d422183dc8ef3 0xae40bc82748ef7 0x18ec327815d038e)) (q (w 0x17ec30085fd0c06 0x1594251477d800e 0x13dc2e5477f8ab6 0x204044809a8f03) (w 0x10cc19f4089867e 0x15441ea409b8876 0x16d42af83c08f07 0x1e1e11e82768f0b))) (q (q (w 0xf823c4c5970b69 0x3ac006478b8aea 0xf923c7c0e70f1b 0xc4c1efc3df0ab2) (w 0xc041e14791886a 0x1e562af8793819e 0x1e5e2f685f50eb5 0x72a3ccc1430eb5)) (q (w 0x47a160c2c10596 0x11ac24b42cb8276 0x165c2f085b88f37 0x1e7e36c86908f3b) (w 0x1b0e35686cf0d85 0x1e2a3d0c2af0f39 0x131c2c447a3888e 0x15dc16d82808f4b)))) (q (q (q (w 0x1ea626084848f4f 0xf8a3d5c57d0501 0x15242e447ad8632 0xefa3d8c3d30f5f) (w 0x165c2db47b385f6 0x111c18d83e48f6b 0xc6c1ef43e58aea 0x18b636c862c8f6f)) (q (w 0x1622071c62501c5 0x33438546258986 0x1eee11681ca8f73 0x7e60fe81f904e9) (w 0x119a0fec2fb078d 0x8f412d47bd8742 0x100c26485ba8f7f 0x131c2b885868f83))) (q (q (w 0x1f1626f85bc8f87 0x16da304c6090c55 0x1adc34b462b8ac2 0x1f1e0e383390ca6) (w 0x16123e4c56f0b09 0x93413247cb8ae2 0x31c00647cd818e 0xdac1b787b08f9f)) (q (w 0xdbe263858686d7 0x323d8c23705d9 0x183432a47d18636 0xec41e04655838e) (w 0x1f562bb82808fa7 0x1f5e163819304f9 0xabc0af82c305d9 0x1f6e2a7847e8fb3))))) (q (q (q (q (w 0x189a3eec59b0395 0x76c0e546278daa 0x1f8618d83e28fbf 0x72a3f1c18d04f9) (w 0x13242de42d385a6 0x1f9e2c985cc8fcb 0x1fa62ac85670505 0x45a096c0b10259)) (q (w 0x194c0e341178276 0x1fae2b585848ca7 0x15123f6c4f70b9d 0x1f3a117c4e7045e) (w 0x8f412c47ef819e 0x1fce1fc85688fe3 0xcc23fac0750231 0x47a3fbc38300aa))) (q (q (w 0x100c2d647f980ea 0x1ff61d883e08ff7 0x95a3ffc58d0b59 0x16c41e0480182a6) (w 0xbfc24445b18ad2 0x20162a585ac9007 0xf4a403c2b504e9 0x1e7c3654809884a)) (q (w 0x2022405c50b0672 0x8f413a480d8752 0x20462cb85d0901f 0x193c409c6d50c01) (w 0x7942794815800e 0x6a240bc4850912 0x204c349481982a6 0x9e2409c339000e)))) (q (q (q (w 0x132c29b481b82ee 0x207e11e8256903b 0x16aa410c54708f9 0x13ac2424823853a) (w 0x209e0a9847e904b 0x2e2305c60d0c15 0x7840e5460d849a 0xa14133826505a2)) (q (w 0x93c0e542d18492 0x167e2cf81ca9053 0x9e2415c0dd07b1 0x1094415482d847a) (w 0x20be06981129057 0x1a418c38d08b5 0x44a300c6030c02 0xd2c2d4460380be))) (q (q (w 0x65c41482809067 0x20de1248262906b 0x71a41cc2b50b95 0x193c0e34815902a) (w 0x20ee2a782748c9f 0xce241ec54708f5 0xaa40e546938d26 0x21060f08264907f)) (q (w 0x1a421c54b0b99 0xf5a2fdc5fd0bf6 0x34c1ec45fd81ba 0x211e06c8112908b) (w 0x1b92424c5970ba5 0x2fc08a484b827e 0x2ec20183c0909b 0xf5c2a88278909f)))))) (q (q (q (q (q (w 0xc14244485181ba 0x215616d85da90a7 0x96242bc80504b1 0x34c3d148598476) (w 0x211618388448f47 0x1ca242dc40308b9 0x16a242ec723084a 0xa5c2b4485f8996)) (q (w 0xa842d542978532 0x1e7c359429989a6 0x2423cfc42d0672 0x1e409040918416) (w 0x20fe156883e90c3 0xf0a431c2f7078d 0x3b414048658762 0x21a62a7847c90cf))) (q (q (w 0xd4c29f486b84b6 0x153424b486d8a86 0x20fa438c3d710df 0x21ce17982ef0452) (w 0xbbc17a82310585 0x15840ed826290eb 0x27a43bc1df0b6e 0x13dc2e448798116)) (q (w 0x21f61d883e290f7 0x19fa43fc46b0931 0x220634e867f8db2 0x98a441c4bd0b0d) (w 0x7260e4824b02e6 0x221602880530505 0x1f1a443c37d0a49 0x126a444c5010a06)))) (q (q (q (w 0x11bc251488b8a9a 0x223e0bf849c911b 0xbca448c4f710fd 0xe6c23348938456) (w 0x172244bc417112b 0x8cc16048998b1a 0x119244dc2ef05ea 0x132c2d5489d886e)) (q (w 0x13d418384aa913f 0x228e06982829143 0x8408d48a582ee 0x941e148a7823e) (w 0xbca454c0cb0242 0x20fc16088ab8406 0x8c416048ad855a 0x842457c2ef05ea))) (q (q (w 0xb0411488b18116 0x22bc156883f115a 0xb1411981ca915b 0x22ce17782f5057e) (w 0xf5a45ac19704fd 0xc1c24d488b9116 0x22e615f81ca916f 0x22ee2bb82c904fd)) (q (w 0x16da45ec2f708fd 0x8143ef48bf89be 0x230602484a68fbf 0x994135824b0fbd) (w 0x3341e147df85ea 0x231627b88989187 0x1a463c56504cd 0x10bc1ef460b8c16))))) (q (q (q (q (w 0xbcc10685409193 0x16342d448cb8456 0x233e2bc84a6919b 0x9fa468c22b107d) (w 0x1bc2455c2c51156 0xb4a469c771043e 0x5bc13342d385b2 0xa14104828285b3)) (q (w 0x13dc29a48d58492 0x22d62bd88b491af 0x99a46cc57b0509 0xad413e48419082) (w 0x13dc29848db82ee 0x237e101827c91bb 0x16ea470c46b0935 0xb42471c4c90b16))) (q (q (w 0x15dc14242d191aa 0x167c2e948d58592 0xf0c17f817291cb 0x87c3b748e784ce) (w 0xb0417948e98dde 0xaac0e548eb8286 0x81c42448ed8562 0x237c17948ef91da)) (q (w 0x156445448df858a 0x23c6163827c9153 0x172a479c0ed0235 0x145c2cf48f58b1a) (w 0xbd247bc5d90baa 0x122a47cc2ad0466 0x175247dc5b50aba 0x167e2cf81cb05aa)))) (q (q (q (w 0x1f7e15787df05dd 0x175e2eb85550bb1 0x176601481e302e5 0x161a048c04b0121) (w 0x3f43eb48fd8ade 0xf9607f83e48faf 0x21da433c57110cd 0x15ec41a48778566)) (q (w 0x22be09f88ae906b 0x23ba1b5c42b06d5 0x4fc45642e985d2 0x181e3038006915b) (w 0x1a2ffc5ff000d 0x192c0e340078c0a 0x192e32681c68c0b 0x91a0e3c651038d))) (q (q (w 0x198c123464d8cca 0x19463478338848f 0xce2331c6910671 0x1a5c19c46658d2a) (w 0xce634c83388d1f 0xeba348c6a7075d 0x1a941d746958d52 0xebe35183ae8d2f)) (q (w 0x11b234cc6bb08d9 0x1b5c30d446d8d72 0x190636b86408c37 0x1b22351c6d70d61) (w 0x1b5c30246a58dae 0x91e36b82468c0b 0xeba328c6d70ca1 0x1b6430b43af8dae))))))) (q (q (q (q (q (q (w 0x19a636c86688c2f 0x17fa353c6d90d7d 0x1b6432545ff8db2 0x198e36c86628c97) (w 0x184a34bc6d90d2d 0x1b5431046138daa 0x18f636a863c8c43 0x1a02322c6d50c89)) (q (w 0x1b5434446818daa 0x193636a864c8d13 0x1862341c6cf0d05 0x1b3c32e46198d9e) (w 0x1a7e367869e8cbb 0x71a003c6cf000d 0x1b3c33241c78d9e 0x18ce35b86328ccb))) (q (q (w 0x1a82345c6b70d15 0x1adc35746a18d6e 0x181e35b86068d53 0x19e2347c6b70d1d) (w 0x19ec31a46798cf6 0x192633d86488c6b 0x1982337c67b0cdd 0x20d413e46618cf6)) (q (w 0xb7e16f82e88cf7 0x96a044c0090111 0x54c43542e98a9e 0x1ac60a984808d5f) (w 0x1ade0a987db04ad 0x1ae6120823f1029 0x1aee12e825902a2 0xe8425c82ff0661)))) (q (q (q (w 0x1b2643482568d7f 0x654367c57b094d 0x10c421c833e8dab 0x13c40f485b88863) (w 0xf1c1ab855f0873 0x1b5e20a87850782 0x76e0de81db02e9 0x3236cc2d30fa9)) (q (w 0x1f1a3c2c0c50196 0x11f423f81d30696 0x1ccc27b87308fab 0x20d6078800c8fb7) (w 0x16d2435c16504cd 0xefc1ab84398872 0x87c02f81ae91df 0xb7c16682f291ff))) (q (q (w 0x8c445c42df91da 0x22e617a82ef0452 0xf12480c2c505e5 0xb7c177490385ee) (w 0x227c2a5880085bf 0x241e27a85ca920b 0x98a484c0d307c5 0x724125890b8056)) (q (w 0x21dc10281cb0393 0x8163ef82f505de 0x19440aa867d05f1 0x16a2486c47d08f6) (w 0x9da487c47d0a8e 0xe2422e491190d2 0xd640f284f09227 0x156c2db85b904c6))))) (q (q (q (q (w 0x77c3ee49158aaa 0x20523eec5bd0b72 0x175248bc17b0302 0xabc10249198b2e) (w 0xac0f28172840b 0x16e42b0826304ca 0x5dc0d4491b8b7a 0x92441b827f0296)) (q (w 0x92c0e48264923b 0x8c411481ca8393 0x6bc02a80a0923f 0x2860cf814b0bb2) (w 0x1f522ecc0d50c01 0x12623eac54f0486 0x248623584f702fe 0x194a491c3190955))) (q (q (w 0x9cc15b81a9029e 0x10843f349258572 0xe141c483388fcf 0x109c2668338924f) (w 0x1f9c493845b0a6e 0x3543058607124a 0x454087805d00b2 0x249c2c983f49253)) (q (w 0x154a495c45308a2 0x14dc29a84770b86 0x181c05280a91256 0x9dc15b86550ca6) (w 0x5f40bc82690476 0x6b40a5814f02aa 0x2ec0868107035e 0x6b41398110814b)))) (q (q (q (w 0xfbc12280ac8b87 0x115419c860707d6 0x194c02e80590216 0xadc2e185c70caa) (w 0x24b62c985c89257 0x24be228852d124e 0x171c34784cd0a5d 0x24bc22a84270842)) (q (w 0x24be15b86550ca6 0x24c6228852d0b9d 0x24ce08881a504f5 0x14b449384211259) (w 0x172c2ca8654926b 0x24de3f3852d124e 0x14da49cc17f10fd 0x6b23e0c45d0f82))) (q (q (w 0x204a49dc11304e6 0x10742e8493d81aa 0x100c298845909ea 0x165c3da85b90992) (w 0x11a449145d18aea 0x14ac0bb81a108fa 0x24fe2bc892389ea 0x247a495c4fd1255)) (q (w 0x181c49249418392 0x43c02e805901aa 0x15f448e49259276 0x17402c860a923b) (w 0x133427e83389277 0x9da4a1c5370a6a 0x1954305824301aa 0x5540a7817d02f2)))))) (q (q (q (q (q (w 0x9da4a2c1af035a 0x252606a8947848a 0x24ee4a4893b1289 0xa0248ec2c71239) (w 0x15f41248101058e 0x6a4452810e928b 0x252e2ba8918914b 0x253616382cf0e8d)) (q (w 0x14c24a7c55104ed 0x21c0064951899e 0x255648f82ea92a7 0x4d4099824b0dba) (w 0x3e40064957856a 0xf8c18080ff12b3 0x15a423883190656 0x248438a495b8762))) (q (q (w 0x170c02a895b0af2 0x256e1c1871d014a 0x254e0638953013d 0xbc42e185b100aa) (w 0x1c7448f80a50f2a 0x15542ae859b0dba 0x4d4099895712b6 0x16c61c182b50762)) (q (w 0x7fc38e80a51255 0x14dc29a84cf099a 0x250a052c7130b62 0x29449d87e7124e) (w 0x1c32052c71d0e26 0x252a052c0a5123a 0x178422385b1859e 0x29638780a50b87)))) (q (q (q (w 0xadc2e389510ca9 0x108419c893b0572 0x11744898459070a 0x24a405d83c10806) (w 0x1e561d8871d0e26 0x9341f080ff0019 0xbe424049138ab6 0x20dc48f80a09253)) (q (w 0x67c36e870d0392 0x11f40aa82f89257 0xe34495493b88f6 0x24ae05287950706) (w 0x1cfc4a1c31907b9 0xec448e842d09ee 0x22924a8c36d083a 0x20dc132814b0176))) (q (q (w 0x199435a8950914b 0x15541a6836d07d2 0x117422d85370a6a 0x247437147c18f82) (w 0x924452491d827e 0x247449548a58afa 0x2943ca87c1071a 0x1e542f085d08f2b)) (q (w 0x5fc24d40a5814a 0x43a3cac46b0ba3 0xb3c2eb47c19212 0x296052870e9213) (w 0x1dea48ec3170655 0x10643d9477b8626 0x254621f833e9257 0x13dc24b4957888a))))) (q (q (q (q (w 0xabc052495b88d6 0x114c4978930814b 0x14bc47185c89263 0x25762a5827491c7) (w 0x257e2e785cd1246 0x9ec13b81a10fa9 0x107421383e701a6 0x1f5618c871487cf)) (q (w 0x1f9c490821707ce 0x25860be827887cf 0x24624b1c5e105e1 0x1db42ba89658bc2) (w 0x4cc4b1871c92cf 0x1db4223896692d3 0x1e5618383190f2a 0x259e38e82cf12d1))) (q (q (w 0x1c324b4c2cf05e1 0xb1c175496b928a 0x25344b1874692db 0x2514371496392da) (w 0xf9c22a496f827e 0x85c10e8931125e 0x259c49087150af2 0x3642ec43e78426)) (q (w 0x554497c2790bb3 0x11ec24089230a9e 0x15e426683490a5e 0x914061811092e3) (w 0x6ac0aa892f04de 0x69c49449738c42 0x14ac491897300ba 0x102a491c6810af2)))) (q (q (q (w 0x1aac4b88923125a 0x257c15b864f0c0a 0x1c542bc83e7089e 0x1c344b389211262) (w 0x1c4c38783b112da 0x84c2d182530266 0xf9e052821d042e 0x248e109896d0e19)) (q (w 0xf7406380cf0fa1 0x117420183b10782 0x1202494c45b083a 0x2ec17b8115034e) (w 0x13dc3af83c1077e 0x15e42dd84c90a5e 0x100c49483b10aaa 0xadc32a492988ba))) (q (q (w 0x24a4496c935126e 0x1eda494c21d042e 0x33c087800d01a6 0x24c61e080bb018e) (w 0x117422d8403083a 0xb3c3b649358762 0xec41ee87950632 0x148a49bc9390f2b)) (q (w 0xb341ee877b0632 0x1d9c2f088111232 0x1f0249bc3b1126e 0x1db41e083190176) (w 0x100c3ce87671272 0xec449b841d08b2 0x1d9c49c876c8f83 0x1f063e085750af2)))))))) (q (q (q (q (q (q (q (w 0x24a449ac9350a5a 0x14ba491c5271246 0x248c387493789ee 0x25ba491c3e7014a) (w 0x24a6494895f843e 0x24a44af85271269 0x87c1f389231096 0x1eda052c2af014a)) (q (w 0x132c23d43e781fe 0x212e2c6889e8f6f 0x248e30286670545 0x19544934929851a) (w 0x16a422e858f051a 0xb242fc49358b5e 0x9d24afc2f505d6 0x69c0d0864f12e6))) (q (q (w 0x152c2a3859108fa 0xaf40e3867492e3 0x116a4bbc28912eb 0x249c19c853506da) (w 0x151c2c7890c92f3 0x16bc49485a8921b 0x17e415a82f09253 0x1c724bdc5bf0eee)) (q (w 0xf0405d89330f46 0x25ec4bb89338762 0x4cc10985270896 0x25c444f829d089e) (w 0x132c494840312d6 0x1c6c1298217043a 0x9d449f871492f7 0x24ec121828908d6)))) (q (q (q (w 0x243433e8653113e 0x14bc1b686510d1e 0x24d4202840708b6 0x24fe10b821d0996) (w 0x195444f82891265 0x85c493890d125a 0x24fc1c284cb043a 0x100c203840512d6)) (q (w 0x85c265897b126a 0x1e7a496c71b043a 0x24ce3ff85ad0b1e 0x1e7c32982890b95) (w 0x24b438949358d1e 0x3fc3f0492d814a 0x120402e82f88fc3 0xa243bb493f835e))) (q (q (w 0xa8a4bdc50f0caa 0x24fc0a7897b038a 0x19f4365893b08d6 0x25e432886630cde) (w 0x16a42028453089a 0xe141c4890d113e 0x243626585370a62 0xf7a49fc2430aa5)) (q (w 0x16442d64979888a 0x25f62ba85da92f7 0x24b438d890d0e25 0x2963878253014a) (w 0x106a486c2cf0bb5 0x5ec24c492d87ee 0x7d42e5417b89f6 0x7d42e7497f83e2))))) (q (q (q (q (w 0x17843da498183e2 0x241e2c589069307 0xb0c4a54985856a 0x261e2f7898309ce) (w 0x164089803d0355 0x136c35386589313 0x74c1a3898b8446 0x194435e84da931b)) (q (w 0x26460e98347131f 0x15024c9c05d0355 0xe9417885b7130a 0x259c38b86dd0bde) (w 0x259e15781350266 0x17bc27382c105e1 0x4cc15789670e2e 0x263a4c2c71b12cf))) (q (q (w 0x25744bf499583a6 0x25a24aec1f103de 0x142c2e449978bce 0x266e2a3846b1333) (w 0x267611186050cad 0x26124cfc0190901 0x15024c2c213014a 0xb0427385b7120e)) (q (w 0x1d042f782f1056a 0x2686328869a920f 0xadc13a49a38722 0x153c0e781a1133a) (w 0x268c1a1847b0902 0x153c0d08274934b 0x26924d3c47b0902 0x241c4d4c95d131a)))) (q (q (q (w 0x25ba4d5c3830426 0xabc4a289ab1352 0x250e2bc89429353 0x26a61b184211351) (w 0x1f0226dc1d309b5 0x15e43ca47c1855e 0x141c3e089970eda 0x1a9426d893b08d6)) (q (w 0x1a7434d867f0d4e 0x84c15789630722 0x7c432e82228a0f 0x12044d386b5039e) (w 0xcd41a18347085a 0x107410989630a0e 0x16c2283c2af06c6 0x4fc37686f10bde))) (q (q (w 0x141e4d4841d0a0e 0x10442d8c313067d 0xec449583c107be 0xbe430586848d4f) (w 0x204a376c0190d6b 0x263c376848102aa 0x9923cac0a301b2 0x10843ca47c18492)) (q (w 0x17ec30f80c28f2b 0x2ec06986a692c7 0x141c02f81150226 0x141e22e8459083a) (w 0x2462353c2d71161 0x4043fe42db85b6 0x34c3fe48b18afa 0x44c0d28278931f)))))) (q (q (q (q (q (w 0x26a600c8114934f 0x1ace2ff86b30859 0x141e4c280a50a0d 0x241e157896f120d) (w 0x25be3a389870e81 0x1936147864d0c9d 0xe2c08a87950225 0xd8c4d2805f0436)) (q (w 0x25143a2895d0842 0x86e1b184211322 0x23da3cac50b0b95 0x179c16482ed055a) (w 0x6942a7849a930f 0xc6408989a70ed6 0x1ff41ee80d3060e 0x84c4c387450762))) (q (q (w 0x3ec00649918aea 0x1ff43c989a58206 0x26443b949ab8762 0x1074283876f0436) (w 0x2944c2845d08b2 0x88c33083388437 0x16a44bf81d109aa 0x16343ff8421084e)) (q (w 0x7c40f7827a8a0f 0x36400e86008cc3 0x11d423b810b020e 0x185c2a9827700fa) (w 0x252432c865b0516 0x74c4bb8223133a 0x1c0aa81aa803b 0x9ec336810b01b2)))) (q (q (q (w 0x7c40f782a31292 0x163c1f8801d038a 0x74c26a879f1266 0x11d60f8827480fb) (w 0x7442a589710342 0x185e2d785a9121e 0x744bb8949075d 0x267432b85910b5a)) (q (w 0x7626a81d30446 0x55415186010cd5 0x3642a581ab0b5a 0x252413d82750216) (w 0x25c60e281f103de 0x74c03e8337003a 0x4d4283896b0c2e 0x4061407d84a6))) (q (q (w 0x199430f862901ca 0x45408980a30ca2 0xd8c129850700be 0x16a426a842108ba) (w 0x11ac2a946178b1a 0x1f1c49a82430a16 0x1994348868f0da2 0x17c08a81130146)) (q (w 0x74426a86170a0e 0x1ffc21085a912fe 0x11741b180a50b1a 0x135c0e885ae8a0f) (w 0x16a426a83908c2f 0x267432f85910d42 0x11741b186170446 0x1a7433482a28c53))))) (q (q (q (q (w 0xd8c12989330722 0x24d609f89968da3 0x16a2368c6d108b9 0x264626a8343107a) (w 0x185c31481c50da1 0x18a603e845d1322 0x154a368c8810721 0x15e43fe488188ee)) (q (w 0x15d43fe49ad8eda 0x1e7a4d6c9ad135f 0x26b4235855307e2 0x10742c885ad0516) (w 0xa8c499479f81a6 0x94c3cf86050cce 0x18a402f82150226 0x11741b185071322))) (q (q (w 0x86c30b80a500fa 0x2604144899c80fb 0x7210ac7ff0eee 0x197c3508391066e) (w 0x7630b82231252 0x4d400e861712e1 0x4d410a896b1322 0x185c03e845908aa)) (q (w 0x7605282530436 0x21fa03ec03f0935 0x269a10ac1f503de 0x196412185ff01b2) (w 0x11f210dc223133a 0x1744d4450788d6 0x44c051860a8c2f 0x18a60d38155022a)))) (q (q (q (w 0x1f023cfc2af0e35 0xf403e4929855e 0x73c15e891080fb 0x196c11181c303a6) (w 0x11f2339c6610ce6 0x19840d3854f131a 0xbe2488c113134e 0xd1c26d49338686)) (q (w 0x2606223877292e3 0x1db42598319119d 0x11ac23d48cf8ee2 0x267e0aa899e9353) (w 0x1b1c2fd86291325 0xabc41b49938d7a 0x26c446a87729363 0xcdc19a83909367))) (q (q (w 0xd64221833e936b 0x1e743da896f07ee 0x110e3a28747055e 0x26de3a285ef0e81) (w 0x26e61a4834d0901 0x26ee33286ad0815 0x2a61f580a9075d 0xbe24c5c1d31315)) (q (w 0x3542ff467f8cfe 0x44c32c89bd81b2 0x73c0d381550446 0x185c49e89a6937f) (w 0x265423e84810a9e 0x1fa49ec9891372 0x18540428095069e 0x3542ff85fb0c3a))))))) (q (q (q (q (q (q (w 0x5544df811301b2 0x109c49e81cf034e 0x216227844d07d2 0x6840d3897304f5) (w 0x26f40e782230cb6 0x73c0aa82230cb2 0x142c33f86ca869f 0x1ab434182f88c2b)) (q (w 0x267c30a83370816 0x185613c81a50222 0x185408582730355 0x153c2a385cd0b92) (w 0x262c283847d0902 0x257409a834f1372 0x1b341b2850a869f 0x151c30b86010b92))) (q (q (w 0x11f4240898901aa 0x26344df89110a0e 0x266c49d461592ba 0x264c34286d312e2) (w 0x18761a281a10c52 0x6ac49e82730fcd 0x44c06c80d50c3a 0x116c30a805f070e)) (q (w 0x25ac4ae8085069e 0x21600e80a504a6 0x16e21a7c4e70581 0x185615782690ac2) (w 0x187626d86550d8d 0x1dc2314c5950b99 0x9e232dc5e10bde 0x88c1218659137a)))) (q (q (q (w 0x179c3b9467f933a 0x110a32dc65b0ede 0x258a488c65b1366 0x44c08a80d501b2) (w 0x20be41789109277 0x1dac4c085110bad 0x24e2488c76f0ee6 0xb3c48885d709ea)) (q (w 0x2ec30a87731302 0x52c0d3882f022a 0x1f4a30ac65b0806 0x20be201810f0176) (w 0x9242be894d0501 0x20bc32d844301a6 0x914376847e905f 0x26244d3810f0a9e))) (q (q (w 0x19bc153495d9372 0x136c30e86c70526 0x267c1f783ed03a6 0x4544dc893b127a) (w 0x6ac138827303de 0x1bb424042a792ba 0x262430086c109b6 0x4544ae80d51372)) (q (w 0x136c361840a87df 0xa9c19b83ef133e 0xa9e4dc8253022a 0x7c415e81c30435) (w 0x136c23e854f04ea 0x69400389930cea 0x354153805d00be 0x20bc4c489b912ba))))) (q (q (q (q (w 0x7404289850c2a 0x11ac03e4085814a 0x2a405581108437 0x16ac23b8553075e) (w 0x195c4ce828f0512 0x4d422782230eee 0x73c2c6897f080a 0x11341c389988153)) (q (w 0x197403f8223012a 0x187c31186a50c32 0x258c061803b0436 0x2a408981150146) (w 0x101c0e781a702aa 0x392054c58d12fe 0x11ac0c586470c12 0x28c4b1861708fe))) (q (q (w 0x25fc0d58113022a 0x1202147c9890b1a 0x19f411182f909ae 0xd942e442a78cae) (w 0x16aa1f7c42708b6 0x1dda23bc4d703a2 0x113c4b5899d056e 0x136e2c6897f026a)) (q (w 0xa3c0bf82730f29 0x88c02f81ab0226 0x194433186570d96 0x94c05484db07de) (w 0x11dc4bf8405080e 0xc441b840a98b1a 0x182c3468339051f 0x198410a894901b2)))) (q (q (q (w 0x19fc0f881f503e6 0x4d4229844f12d6 0x6840e78405080e 0xe1c32841f382aa) (w 0x16944404095812a 0xe1e41e85aa8623 0x91c15182f90622 0x1fc04a8223038a)) (q (w 0x1a0c30c865d0cd6 0x188406c803b075e 0x30c4b1861f0c46 0x7cc08981150146) (w 0x73c202840704a6 0x258a01dc155034e 0xbc006407f8146 0x153c23a82a6805f))) (q (q (w 0x17ec08a847f034a 0x25606a807f0d6a 0xa4c32c862d0249 0x74c2d3899d0446) (w 0x7bc13882730a8e 0x185c0d5847f0902 0x25606a809500ba 0x11a446784471359)) (q (w 0x1fc30b847f0187 0x6ac08a817702fe 0x2574069809500be 0x101420382531312) (w 0x135c4108476812b 0x1a5c061855283e7 0x267411185910cb2 0x5dc0f7817f04e2)))))) (q (q (q (q (q (w 0x34c08580d50356 0x20c284828e8187 0x186c352817d02fe 0x196432b82790cc6) (w 0x267411186890486 0x7cc06186610ce6 0x25409a8453089e 0x1014054803b12d6)) (q (w 0x29400e8085080e 0x164423401d8e26 0x20e00b81aa8077 0x2160aa805d035d) (w 0x22c204ac57d1355 0x68c13c40a9888e 0x45401e807e8187 0xa8a03fc1ad0226))) (q (q (w 0x53c18883870512 0x1c34881a90cda 0x35413782730d6a 0x1dda003c0850076) (w 0x1e8c1ef871d083a 0x43c18d80d3000e 0xf0405d80c7001a 0x100c12983b10f26)) (q (w 0x32003c407080a 0x139c2cc80c70112 0x16e43c9892b0782 0xe9411c83b10b7a) (w 0x1c5c36e871b0bde 0x1fc02a805f0f3e 0x25ac003808504a6 0x1e201801d014a)))) (q (q (q (w 0xec43c989530781 0x1c5c36e83a50472 0xec43e783c08077 0xec36e806f00ce) (w 0x100c01dc133026a 0x1732003c007014a 0xec4498406f856a 0x1d1a044c459083a)) (q (w 0x17fc21080d5135e 0x91e069841d0cc6 0x29401d80070111 0x24cc1a186d08077) (w 0x16b42c7842c8113 0x25240c5426f8ffe 0xa8c2ff81c50512 0x243c23f84d708d6))) (q (q (w 0x71633480850352 0xa24123827b0e19 0x7140a781a30546 0x19a402c808504a6) (w 0x1a8c137829d114a 0xe4434e869b0c82 0xd8c042805f0112 0x71622e899108b2)) (q (w 0x2140e2825300fd 0x233c4a5891080ff 0xad4234846b02ee 0x110c13b855304f2) (w 0xfcc087865b014e 0x198c123842107e2 0xe4434e841d0bfe 0x249435940a786c6))))) (q (q (q (q (w 0x9e413a810901aa 0x11ec240854f0346 0x1640538335068e 0x2141b1805f0112) (w 0x25bc11c89068113 0x2243a287410dc6 0x229402f841d0706 0x2540448744814f)) (q (w 0x22620e80a7055e 0x1ff2053c5950b95 0x44c06982690ab6 0x6bc0a581150176) (w 0x5fc2bc876a81ab 0xabc04a87450ffa 0x44c0d680d301aa 0x116403f841d0112))) (q (q (w 0x1c00e80a508ba 0xf0c1aa841a80ff 0xacc27387b48113 0x1e4c1f28958812b) (w 0xec438e84470f16 0xd54496891281ab 0x7161d883c304d2 0x3418d80670655)) (q (w 0x2840e280c7077a 0x1b744a083a50f26 0x2861d8819f0bf2 0x150417884f51071) (w 0x1c5c36e83a50472 0x16342d484c90142 0x259a050c5bf0b46 0x1c6c38b86dd0472)))) (q (q (q (w 0x4d4099844b0142 0xa743ff879e8143 0xec03f80d50142 0x1e00e80a5000e) (w 0x7634786c509b1 0x1c4a01dc6d30a15 0xd3c2a24007800e 0x65c251407f85e2)) (q (w 0x177c04a40a18a26 0x261c11988f6814b 0x3562f385770592 0xfdc0e2c449067d) (w 0x1e003870e848f 0x176a137c2c705d9 0x210447342718aba 0xa3e3c9824d018e))) (q (q (w 0x15f418d810307c5 0x179c16188f68547 0x8ac16188e4854f 0xefa159c5e70466) (w 0x11ac23f43118abe 0xebe20c833e866b 0xbc21f2c3470b51 0x1fa1f8c239027e)) (q (w 0x17bc11c83a5027e 0x12cc288886c80ff 0xace2f385110566 0x106a1f9c3b11285) (w 0x166c2db442d867a 0x109c210868e8887 0x109c210869288ef 0x21cc106883e89b7))))))))) (q (q (q (q (q (q (q (q (w 0x142609f88af115a 0x72a1c5c38b08b9 0xb0a115c2330456 0xec43c94095812a) (w 0x16962c785a88467 0x1826189844507b9 0xf8c1ff82fb0b61 0x3e405c83c30ffa)) (q (w 0x2e61d8824d018e 0x8cc05c87e10019 0x31c1e140b98762 0x1856485826487ff) (w 0x14c22d0c3f90b41 0x185e23e887f0342 0x1e003856f0171 0x2e627284190f11))) (q (q (w 0x139623584f70c2d 0x9e2003c0070e1d 0x181c2ec8617830a 0x125a30cc6530c9e) (w 0x27230dc36506c2 0x162230ec09f003e 0x202261c4c30be6 0x7e04e809f003e)) (q (w 0x1192310c0d304f9 0x1faa311c43b0726 0x31408d45e38bc6 0xd6c0404641801a) (w 0x26404f81dd004e 0x2061bd8320804f 0x14c204cc3bd0655 0x32409041dd8996)))) (q (q (q (w 0x10541e340c980e2 0x196626f85b486b7 0xb7e164857705bd 0xaac476822b1201) (w 0x159c461465d9166 0x19a614e87fa8cc3 0x1faa335c0471181 0x178416f466f8bca)) (q (w 0x19ce2f0884885bf 0x161232ec5ef0cb9 0x1fa41f1467f8bda 0x1ac00640f581ea) (w 0x1a461c6845c8d07 0xf9a34bc0eb023d 0xb0c17746a3883a 0x11409046a591f2))) (q (q (w 0x15ec0cd46b38236 0x16543e3420b8416 0x173c2e6836909fe 0x132c46646b587a6) (w 0x3dc07e800c8d83 0x1b1e10985308d87 0x1722365c5ed0f91 0xdac1b846d189fa)) (q (w 0xdc623587b686d7 0xefa25ac4b50b0d 0x4fc4aa478b8762 0x1e7e17f83be8f2b) (w 0x15a23d1c0fd0505 0x17d423147e988de 0xefc01683c08fd7 0x1fae0a387ea8ff7))))) (q (q (q (q (w 0x9ac132824d005d 0x20be28b85d6805f 0x20e62eb820f0261 0x4c2146c28d127d) (w 0xf8a1bcc46506f2 0xbfc1e1483d8af2 0x21ce0f28170908f 0x1eb2440c13b0241)) (q (w 0x11242eb45798af2 0x16da452c5150f5b 0x22b627685970562 0x1232458c63d02b9) (w 0xdec1f148b385fe 0x4e43fa48c187c2 0x22604483c08feb 0xf720a0c14108c9))) (q (q (w 0x1441f048cf8762 0x37413b48e587ba 0x23de1d8892a91cf 0xcba483c44507cd) (w 0x10dc1f3490b863a 0x244611b8544886f 0x334489c2ff078d 0x15e61d88578924b)) (q (w 0x211a221c4df0885 0x51c232492d876a 0x50621e81409263 0x117221ec3950a85) (w 0xca23fbc1150fee 0xc4c1ca84b905fe 0x1ac1ba832a9277 0x1e2a49ec0f307be)))) (q (q (q (w 0xedc1f0494185fe 0x250e2b18484876f 0x158c24488730909 0x24b6062892c90e7) (w 0x252e078806b023d 0xa0a2eec5dd0b09 0x12407a4953832a 0x62a07ac57d008e)) (q (w 0x78c0b849558c8a 0x21562bb885483c7 0x14924aec78304f1 0x92c1314207840e) (w 0x8943dd452582ce 0x259e2bd827e8f77 0xcc41be80490641 0x15cc254496b8652))) (q (q (w 0xae43e3496f8a22 0x7ec0c34971856e 0x18320c3c4970936 0xcfa306c3b5018e) (w 0x9da1cdc3930736 0x9f24b9c0dd0f06 0x962048c09101da 0x3141e146b98d72)) (q (w 0xa842d649818ab2 0x1ece20987b2930b 0x18f4070896102b9 0x261e329864f0c0e) (w 0x148a4c4c1d70b5d 0x95a107c20f0702 0xf5a1c0c2a11312 0x262607082790082)))))) (q (q (q (q (q (w 0x21aa4c5c361061d 0x15dc3d1486b819e 0x1e8c02787a68f47 0x132c487404f8492) (w 0x1e9e16287e28f47 0xf1216bc2d704f9 0x92443548bd917a 0x22360cb888c931b)) (q (w 0x4523d7c7af07a9 0x3343ef499380be 0x26561d888468fbf 0x266628885731091) (w 0x175a4cdc21305d9 0x1f224d3c4f5083a 0x109443d47c98bca 0x10942e449ab8b1a))) (q (q (w 0x17942c149ad8b1a 0x179626c85aa8b07 0xa3a4d7c5730ba9 0xaa4292428f876a) (w 0x20fc16188928a4b 0xf62352c6a511f2 0xbfc1e24893820e 0x10f628a843c9367)) (q (w 0x12122c1c56b0b05 0x3744ae49bd86a6 0x2706127827e937f 0xf123f2c29d0fc9) (w 0x2ec43149c38abe 0x21e6113887890c7 0x20224e2c3450815 0xfbe1f783610a92)))) (q (q (q (w 0x1eba446c57b1119 0x34c2b283d91142 0x10942bd827d04fe 0x22b62f088ac9143) (w 0x17722efc5df1331 0x8e449a45dd8ad6 0x1f662f087d8926b 0x1a92159c5730565)) (q (w 0x179c04a46a58bce 0x7ce0e781f2812b 0x12a2216c33b0859 0x2642252c4a50aae) (w 0x54c3df44a9868a 0x209e23588269323 0xa24051807d1029 0x6a412d825703e2))) (q (q (w 0x5fc11e880f04f2 0x6a40e882569333 0x26660bf823d1332 0x8f44cc801104b5) (w 0x54c235817f0356 0x1a0634082f89333 0x1a642a949c78d26 0x272e0ac825a9393)) (q (w 0x27360c080590355 0x1b124e7c17f04f1 0xd5c2de46a18d42 0x274e0bf895c93a3) (w 0x27561d680d707ad 0x9d216dc57705b5 0x12624ebc2890516 0x7c60fa81f11076))))) (q (q (q (q (w 0x26ba0fac0dd0221 0x1bb241dc5970bc2 0x26be08a81130146 0xf024ecc0d707a9) (w 0x91413c49db8fde 0x159c3c9424581be 0x63c0db479390d6 0x132c410889e831f)) (q (w 0x39e073800c836f 0x4820dac1b51101 0x6fa0d9c2e70366 0x6ce06681b300f2) (w 0x1a43dd818f0395 0xab4154824d001a 0x1e4c066826b04ce 0x3340d88880831f))) (q (q (w 0x4ec35941b1831e 0x334132824d001a 0x6d40d942a98f26 0x63e0c781b10552) (w 0x7ec29a41b1819a 0x152436841b383de 0x11402483de836b 0xd2c26787c68553)) (q (w 0x1722368c47f08fa 0xc3a3c9c5930852 0x10ac3e3468d8d1a 0x158c1e248218852) (w 0x116c1a28458913f 0x181c323818893bb 0x271433286ac93bf 0x27162fd860e8d5b)))) (q (q (q (w 0x181c31f49e180c6 0x1ec437a49e382ba 0x1bf449984568deb 0x17ec20e845f0cfa) (w 0x126c27a830b0bae 0x15d437d82451272 0x5fc099846b0806 0xfdc1bf833e88af)) (q (w 0x1e841ac82a70ce6 0x29404a82af1306 0x14e429e8328814b 0x126c22b830705e2) (w 0x55413483bd08f6 0x1be40bf85070296 0x11ac052855b0aee 0x2542ef86f50e02))) (q (q (w 0x260c26487a10bc2 0x178445f86ff055e 0x126204ac2af0b2e 0x115e13c80a58a9e) (w 0xbb438184c90d8d 0xabc4c185e109ea 0x91c2eb4095812a 0x1e841ac85e1012a)) (q (w 0x25616782af1306 0x91e0c182b9101d 0x96a1aac35513a1 0x8c0dc445f82a6) (w 0x1aac2044539837e 0x5c4f1455b8ca2 0xbc22efc25704b2 0x14ba33ec1e903be))))))) (q (q (q (q (q (q (w 0x1bd627e85c906c6 0x1a4a071c5ff01c5 0x20a237dc423083e 0x1b6613e86d9031a) (w 0xf1a37fc57b12a5 0x1e02380c3010196 0x8f447347038b1a 0x20a621287768f03)) (q (w 0x1acc132802f0cc1 0x1a24187402f819a 0x5fc13a46618d26 0x2bc09048e7847a) (w 0x13dc0ee4933823e 0x254e0bf81ac9273 0xe3a4e8c4b90909 0x15bc441438f9342))) (q (q (w 0x278e26987c69343 0x3744f2c17f1059 0x27a625e858893cf 0x20624f5c0bd0dd9) (w 0x17c0d649ed82fe 0x27c62e3827a93df 0x11724f9c29f0fe1 0xe3429a49f5826a)) (q (w 0x1a36305868c93ef 0x17f2422c845050d 0x154a4fcc2790aa2 0xc1424549fb875a) (w 0x27fe06f83d493fb 0x32339c5730ce5 0x17f2016c02d0162 0x11f2058c0dd129e)))) (q (q (q (w 0x136a4a7c1d503b2 0x27140304a018c02 0xc2c070888a80c3 0x271631e864e9117) (w 0x1b4a501c17f04f5 0x14362868a058caa 0x141a503c4fb0f8d 0x16aa504c4cb02a6)) (q (w 0x249c29b4a0b8b1a 0x283e23b85cc941b 0x1e02032c065023d 0x2f430c4a11856a) (w 0x17643274a13817e 0x285e0158170942b 0x1a5250cc40508a9 0x2f440946958c16))) (q (q (w 0x287611f82569437 0x172250fc0d307a9 0x2382510c4270a02 0x6b20c0c1810616) (w 0x5f430048e183ee 0xfa42d44a238c9e 0x101449343e98b1e 0xbb2512c45908b6)) (q (w 0x36c3054a27859e 0xa7c2d54a2981ae 0x7443e34a2b8b22 0x34c0bb88f0945b) (w 0x13dc2a387af0932 0xdc4fc4a2f90f6 0x190a518c0dd0072 0xd142974a338c96))))) (q (q (q (q (w 0x6221a2c4d10b52 0x13442974a339466 0x151c24c4a35924e 0x28e627b887b146f) (w 0xe2a51dc4050f8d 0x107c19c438b880e 0x28fe0708600947b 0x3062fd861f0181)) (q (w 0x126230fc1851115 0xbaa445c1f703fe 0x1340974a418276 0x16406d81109487) (w 0x291e02081ac948b 0xf5a524c0e10c15 0x292e514860b0616 0x2262526c4d10a6d))) (q (q (w 0x10ac1e98a4f86d2 0x294e0fb81a894a3 0x1c3252ac98b07a5 0x62a52bc71d11aa) (w 0x62e0d581af03de 0x20ea52cc0410355 0x162c2e4483b859e 0x71c3364a5b8b76)) (q (w 0x29760e8866d854a 0xca252fc1ff0575 0x193a530c4b30742 0x254383495592aa) (w 0x1fb237bc6f70e0a 0x129a46dca3911b6 0x1bc1404a638332 0x72a037c5550b16)))) (q (q (q (w 0x20a532c2bf058a 0x5c0d740838022 0x12cc4b74a678022 0x29ae321818a94d3) (w 0xbba536c5930671 0x5343be4a6f858e 0x17323bec153047a 0x14ca538c5950512)) (q (w 0x14ce10b81ad03f6 0x154a539c68f08d9 0x85c327446d88da 0xd3426e4a75843a) (w 0x287614f8a1c89bb 0x16a253bc4950a5d 0x295c3854a798a96 0x29ee2cc833e94af))) (q (q (w 0x6aa52cc03914b1 0x29641eb803d006a 0x122c01481e294b3 0x15dc16489648053) (w 0x5fc2e289c883c7 0x17522e2c27904ee 0x11b24b2c5770592 0x82a236c5c109ee)) (q (w 0xb6c395404b8096 0x1574242420b8e6e 0x1cdc2f0820a8b83 0x12b625684848417) (w 0x5c24a3c0df128d 0x5fc18749c989da 0x12b623784ac94fb 0x20ee39b883b0e61)))))) (q (q (q (q (q (w 0x24fa53fc0a301c5 0x50c37e493f8b22 0x12c0984a818276 0x3b4163827d0502) (w 0x3f413e404b8492 0x7ec0fb88f481fb 0x82e10587349507 0x1b72353c5130d4d)) (q (w 0x179c3ac4a85827e 0x50c3884a878bd2 0x138e27182c29513 0x9943ec824b0f75) (w 0x1eea3ecc2af04d6 0xafe17a82ef057e 0xaac47687bb1201 0x4a414d42bf857e))) (q (q (w 0x4a636c81cb049e 0x95a14dc07d030d 0x24062d686d98a96 0xb542eb820f0261) (w 0xb562cf81cb0ae6 0x175a2cfc2dd1071 0x167c16a483989ea 0x167e2d3853085ab)) (q (w 0x44a545c4cb0901 0x8b4094405780ae 0x4a616482ed044a 0x2a361d084c50a85) (w 0x14d2547c8350e89 0x7dc0c44a9189f6 0x2a5612289471527 0x8dc262896b1519)))) (q (q (q (w 0x1c6c494870c92d7 0x17c40a182be951b 0x2a6627f85ca952f 0x14c2234c4690955) (w 0x137c2e04a9b89fe 0x6e22e0c6590976 0x96a29cc53902ea 0x3dc0064a9d82ba)) (q (w 0x221e44384a2953f 0x2a860ff81d91245 0x43a551c5130945 0x10ec19f4aa581ba) (w 0x146628c8540954f 0x2a6a554c0eb0595 0x57c0e54a9b92fe 0x92e132826b0496))) (q (q (w 0x2aae27d81830931 0x290a4f1c4d113c5 0xd942984a4380a2 0x105c19f4aad8a6e) (w 0x13d42524417881e 0x2ac62ab8488955f 0x672559c0370935 0x7dc4bb419d8406)) (q (w 0x1e0455ac2790407 0x1a4609a8690956f 0xb963dd82e51381 0x119a3ddca5508a9) (w 0xe742a2439f873e 0x47c499883488cf 0x295654482ee906b 0x2ae615a813305dd))))) (q (q (q (q (w 0x2aee18583091025 0x572557c307155d 0x16c51449c5938a 0x2afe02d884c957b) (w 0x15941278aa30395 0x2a8e2bd8a65050e 0xa24560c1d50cd9 0xafc2cb81289587)) (q (w 0x36c18588708253 0x71622081c4958b 0x1ac23bec1510ef9 0x236a563c5bd0992) (w 0xb0a46dc3d501a6 0x14742e94ac9915a 0xac438a88ed0586 0xdfc48c4acb8b2e))) (q (q (w 0x180a1bfc5970ba6 0x4d44c945d3826a 0x6bc3228a748c07 0x103c19f49198316) (w 0x264e44b84630c46 0x22e417982ab123d 0x1aba179c2c7027e 0x16023f2c25d0fca)) (q (w 0x65c5514581897a 0x16dc1a782ec9173 0x7860f08170869f 0x1222537c13b14dd) (w 0x19ca4e4c4851392 0x3b446f46738a3a 0x221c25348df8276 0xac41618672910f)))) (q (q (q (w 0x63429c467391da 0xde621d83788a73 0x209221dc4430455 0x139c0e5444385fa) (w 0x166c05085bd104b 0x2aba050c5b90aba 0x148c4244aa382ee 0x212620e82da8a47)) (q (w 0x1ba2557c0ed023d 0x71416d47f58fea 0x2b363be825685b7 0x26a567c0590225) (w 0x188c20b8463112e 0x225e1a98438882f 0xcfc0e5851f1119 0x16642cd84eb09da))) (q (q (w 0x148a28fc5b90b7a 0x225c2da452386fe 0x2b4628e888c912f 0x95a503c4f9140d) (w 0xd243764ad3829a 0x2b2e2f08aca95ab 0x1ba0f8c18303e1 0x1454a406f8ac2)) (q (w 0x4a62f08128800b 0x16e40f4862509e1 0xefc1ab85890906 0x155420a85b50ab2) (w 0x12a1abc5eb0b0a 0x110419f404b8276 0x16f42cd88248907 0x13dc34645eb8b72)))))))) (q (q (q (q (q (q (q (w 0x764298482589fa 0x2b5e0be8660952b 0x96a287ca050a1d 0x2640904a0582a2) (w 0x180437d84588133 0xa1c15a85ce95b3 0x129c252856509ea 0x20241ea830701a6)) (q (w 0xa1a253c4250af6 0x54c3f24adb94ca 0x2b76120825a8fcb 0xf4a56fc0d7021d) (w 0x1a2c347898b07d6 0x2b8606d83d49317 0xd6a571c3ad1049 0xbfc40189c90056))) (q (q (w 0xeba1adc46f095e 0xb241bf43af8822 0xbce17986dc8593 0x272620e84251075) (w 0x217620e81e310b9 0x107421281e30e0d 0x2b9e339879c95cb 0x23b4289c5130a85)) (q (w 0xf1a03fc07f0472 0xc1618288530056 0x28447682e70a25 0x15ec1d087bd0966) (w 0x1f72173c5f1082a 0xa74289c2f10452 0x2ba642487708fbb 0x2862bd84b30141)))) (q (q (q (w 0x1fa037c42500dd 0x2ba4378807f8966 0x1074212838303c6 0x2ba6301845908ba) (w 0x17406b838915b1 0x291408a810f08ba 0xe9403f4ad995d2 0x1fe57386f10ee2)) (q (w 0x19ec03782b10b71 0x22c476406f858e 0x34c037807e8cf7 0x249a037c603021e) (w 0xf4c03fc3ab0c16 0x2ba622d83850d1a 0x12bc28f867b0261 0x78c3788767027e))) (q (q (w 0x123c3f28ae9083a 0x2b9c39b4131858e 0x2022098c1310a3f 0x116c1c2868d00fe) (w 0x35c098807f884a 0x454087805d01a6 0x123c0378603148a 0x23b2037cad90806)) (q (w 0x12cc05082b11172 0x4fc3ee825c8263 0xe3403f86df0026 0x2b9c39481310e4a) (w 0x116c01a80d30806 0x2b7c08a810f08b2 0x1bc38f885d058e 0x1be386848f0792))))) (q (q (q (q (w 0xbc447681970d4d 0xb1c36e87170472 0x1c3409a82f28263 0xfbc22d406f80de) (w 0x1c5c03f871c8cf7 0x454087805d01ae 0x17842f7848f148a 0x210c52f85c88d4f)) (q (w 0x97412d8a710a96 0x1fc4c580130cee 0x277422d8035070a 0x2b7c08a810f08b2) (w 0x1c7c42e87250e52 0xf242f785e10d4e 0x1d1a353c06f091e 0x35c4db85e100fe))) (q (q (w 0x291408a810f00ba 0x123c2d186a70e42 0x29c448c46a780de 0xeac493472184ba) (w 0x1aea3ddc4550f76 0x14dc2998a7514e2 0x1af43dd845309ba 0x17ec30586010d0e)) (q (w 0xa1a26ec4250bfe 0xda434645338476 0x1af637d87828bf7 0x10941ec88250f5d) (w 0x1cdc1ea83ad0df7 0x54c26e47bb9392 0x42c390814d02a2 0x137621285a301ae)))) (q (q (q (w 0xf643d7805d15c5 0x109426e811107aa 0x291438b871d0e16 0x1bc24785ef0bc2) (w 0x14ca037c7090d4e 0x23b412c8a65032e 0x13762bd829d0562 0x296a299c1970395)) (q (w 0xeba353c4c90a52 0x7fc30247218592 0xa944218a5b0cce 0x96c26484cf14e2) (w 0x168c0a986af04ba 0x38e52c80e2854b 0x62a037c06f0de5 0x12bc401418b82a2))) (q (q (w 0x1bc38844cf88de 0x199e2f8841680df 0x1f760eb81cf0a6d 0x1bc421c1430ccd) (w 0x6ee10381ba80df 0x157c2cc892b067d 0x16dc0f281b8840f 0x9f42b082e314ca)) (q (w 0x6e615f81950dfe 0x13d4252877f1089 0x15243bc85c9056a 0xb8e2bd8425094e) (w 0x1b540a5837d0375 0x8ec2b2877f04b6 0x1cc00641bb832a 0x159412881bb0cd6)))))) (q (q (q (q (q (w 0x34c47841bb8af6 0x129e16388a0894b 0x43c06984dd0371 0x4420dcc2bf0266) (w 0x6fc02a81bb1146 0x6e42f785e105ca 0x4a20dcc1950af6 0xb8c39b41298ce6)) (q (w 0x2a5c0ca81b90e5e 0x1c3403784b70252 0x6ee31681268373 0x259a172c23f04b1) (w 0x13d415a84ab0aca 0xf643d78779060e 0x1bf4572857b07aa 0x4a43838195152e))) (q (q (w 0x6e437c8195094a 0xeb44ef406f80de 0x7541448a328253 0x7d43f881f71462) (w 0x8f43df878104f2 0x2a8c3d741b981ba 0x1376415895d094b 0x4cc333872f1392)) (q (w 0x19ae06e848f021e 0x1bc0cf81b9096e 0xb3c1bf46d5891e 0x2b9c2088419067e) (w 0x1b5439b85e10ae6 0x1bc247819f0372 0x1efc06181b88dab 0x1cba061c0dd047a)))) (q (q (q (w 0x12cc39986670f76 0x4cc51885bf0cd6 0x7d406180dd021e 0x19cc43a4667891e) (w 0x1b8433387370bc2 0x30c38f805f00ba 0x1b540fa810f0266 0x1be03780dd091e)) (q (w 0x25741ea82b90251 0x1372061c0dd12e6 0x1bca094c42501ba 0x1041ec406f80de) (w 0x199e070827909bb 0xcfa335c1530d91 0xe434643038606 0x4241ec87af06d2))) (q (q (w 0x42621280bd017e 0x19ce3868a89057d 0x19cc388835b0dad 0x29aa1adc06f0176) (w 0xb9c38846738bfe 0x129a173c70d06b6 0x129e386835b832a 0x26cc0d581530e25)) (q (w 0xf6437d83a90082 0x1fa346c42507aa 0x2f405f80db020e 0x1fc2e982f280ff) (w 0x1c3424787090e2e 0xbce03782e7094e 0x284171819711d9 0x4d409840a18966))))) (q (q (q (q (w 0x28420184590266 0xbcc29384250e1a 0x17c438840a185ce 0x14b422a41318142) (w 0x1a340208403035a 0x42437d83d90f5e 0x1c5c1ad870900fe 0x2fc05d848f0e1a)) (q (w 0x4c42f78425017a 0x2b3a03fc0a100de 0x1fc38540a181b6 0x4c60be896280ff) (w 0x107438885f11325 0x44c41583d90266 0x67c4ef80370082 0xae411e80dd04f2))) (q (q (w 0x5344c342e38f02 0x95c38482e782a6 0x2952179c23d053a 0xd6e388844b0be2) (w 0x20ac3d786670bf5 0xb8c179835b084a 0x1e0415a82b9056e 0x2f405f823d01ba)) (q (w 0x1be037807f091e 0x3744ae84dd0185 0x1be037870a80ff 0x1c72061c23d05cd) (w 0x284438642e380de 0x146c22488550bb6 0x2b9c2088419067e 0x2782173c5730b2e)))) (q (q (q (w 0xb9c17142f39462 0xb8c037851e85c7 0xcfc224883a85cf 0x123c17384110832) (w 0x1be171806f0e6e 0x10a4171c3ab07a9 0x30400b825685cf 0x1be03786f286b7)) (q (w 0xf52247c3ad13fd 0x129e0608a7f075a 0x137615c8179101d 0x15cc2f0872115cd) (w 0x147e065878c8a37 0x123c2e281f70ca9 0xeb406f8245128e 0x75411e89910efa))) (q (q (w 0x2582296c7bf0fe2 0x8f429685c581c2 0xf34303846c8a5b 0x29c413b894702fa) (w 0x14b415b89d7014e 0x8f43df899102a2 0x11b614e86b6879b 0x1adc296c0bb1205)) (q (w 0x218c12e45db8fca 0xea2fdc1530d6e 0x4ec32e403b8caa 0x1b2611e88008d1b) (w 0x211a164c5770591 0x137c17f84b91286 0x97412086ec8dab 0x10441d983be8daf))))))) (q (q (q (q (q (q (w 0x1bee062800c8df3 0x78c291812b0fc5 0x78e1678577057e 0x23b419f84110f39) (w 0x175a15fc5170a2a 0x2e416782bf038a 0x7162a683d28173 0x22f215fc52d0d61)) (q (w 0x245228ac3a90a9a 0x252291c2af08e6 0x34c06e82d50276 0x1494392817f08ae) (w 0x148c3b088ad0396 0x15cc27a85210ed2 0x11241bf87410bae 0x104420c833f05b6))) (q (q (w 0xb3c05c87330f42 0xb6e06e85d2812b 0xb042b0815f04c5 0xabc11b87b1069e) (w 0x21dc21d8172869f 0x26c4124826f0c2a 0x1ba2137c2af069e 0x7bc4ce434f871a)) (q (w 0x17042cc83028a47 0xbdc35843038cb2 0x122c50b83c48a4b 0x23b41158518878b) (w 0x18540b9422b8556 0x5ce15782491362 0x229228cc8ed0bd5 0x1914366452d859e)))) (q (q (q (w 0x174e27a87ac8b83 0x1e7a2f5c17f10a1 0x44a37ec5b90abe 0x1bfe06e87811572) (w 0x20e2383c3ab1025 0x3740588871056a 0x1dfe1c984608e43 0xf623c6c0af01a1)) (q (w 0x1c8606e8721083a 0x299a3d0c2b5134d 0x29c424780c114ba 0x8f42e2842509ba) (w 0x4641da86828f5b 0x100c56347b18782 0x1eee4ee84590dda 0x11b23f1c0b90e39))) (q (q (w 0x296405187bb0dda 0x1f9405d851507aa 0x54c4ee84590806 0x1eb408486fe88db) (w 0x26644c88801053a 0x1ec2084c5a3047a 0x1a3438645158e02 0x16d405d89c28d1b)) (q (w 0xfc436e46ff8fca 0xebc16381350456 0x11541c1870d0de6 0xbdc26486ff0806) (w 0x1bc38a88270a0e 0x11b40a982530d1a 0x1452084c109084a 0x246a115c7010f1e))))) (q (q (q (q (w 0x1164201870b055e 0x81438543f1884a 0x1c2408483f10266 0x4cc10241098fc6) (w 0x1c440848712840b 0x8ae3dc822a8213 0xac415782ff0789 0x19643e2855d0abe)) (q (w 0xadc56643c589be 0xfc611e85c5091e 0x95c2e286290ef9 0xfc611e848f07e2) (w 0x11b609988cb11d9 0x172427a843b0a81 0x137c23688bf0b16 0x79c00f443b884a))) (q (q (w 0xe0c21d409d813a 0xf14201845908aa 0x1c4408487e3084a 0xa7433587128213) (w 0x1c2438584c903cf 0x1ca42ed8736878b 0x14a43b0443b8ece 0x116c14e81e70bb6)) (q (w 0x81c2da41e7884a 0x22ac4764207878a 0xa741f885db0e7a 0x81e1578206878b) (w 0x247c0478145003d 0xac4476806f0dc2 0x1ccc3ed8383071a 0x172438481e708b6)))) (q (q (q (w 0xa742af843b084a 0x10e42c5859b0b2e 0xf1438541e78676 0x109438481e70266) (w 0x157c2aa829d0876 0xcec21c85970ac2 0x79e0848207055e 0x7e48f808f003d)) (q (w 0x23b416185210bad 0x7b4368408f8562 0x2004476854f047e 0x1d9c39b877102a6) (w 0x107c14e833f011e 0x7b620e84250846 0x1c74047c449011d 0x640714207867e))) (q (q (w 0x15441208783020e 0x1adc0a9880104ba 0x7c476401987e2 0x1b8400fc2b10556) (w 0x38e1c18733071a 0x643b0801f069d 0xe0c103833f01c6 0x7b422c84550266)) (q (w 0x106438482af053a 0x4240f384030822 0x7e09989688033 0x1f92071c1450a25) (w 0x246c39b41e7857e 0x1d9c264855f03ce 0x7b63ce85bd0b72 0x1ed427882cf0cf9)))))) (q (q (q (q (q (w 0x22bc37842078266 0x289a155c771071a 0xaac3da84f103be 0x1174103871c83bf) (w 0x7b420c840303be 0x81422c41df8e12 0x1ba4071806e83db 0x1d8443d88310ebe)) (q (w 0x8162dc858b084a 0x20c403780e30dc1 0x8140f387330fb6 0x17242af85bd0992) (w 0x162c21285cd056a 0xd541df40e38b72 0x38c099867d09e2 0x16f421285cd056a))) (q (q (w 0x246c2dc858b0abe 0x42400c81df0e12 0xd0c35a873281c7 0x1de423e847b02a6) (w 0x1d841c486b483cf 0x132427881cd03ce 0x1de42c585470b6e 0x73621285cd0fce)) (q (w 0x1bc38a84f70e2d 0x115455c81cc83cf 0x1b720e6c42508b2 0x732102c6f3026a) (w 0x38c201841903da 0x640ef84250e12 0x91406040198212 0x8f42e289e702fe)))) (q (q (q (w 0x2b2c2b9871481c7 0x1fc404180e2839b 0xabc38540e382fe 0xa7407181cc83bf) (w 0x73624780c081c7 0x1c344b282c90905 0x1e2427580e30b2e 0xeba071c71d03be)) (q (w 0x64071871d011e 0x1b1c178408f8e12 0x1b7c2eb813f09ea 0x117422c838d083a) (w 0x84c2e9853081c7 0xebc071801f03db 0x1ed43ce84c90806 0x7e39287291592))) (q (q (w 0x175c27a899b0a61 0x38e22c841d059e 0x34c4e742078e2e 0x112416a823d0ed2) (w 0xb241bf87410ae6 0xaae099833f1592 0xebc56481ed05e1 0x165c2dc87b50992)) (q (w 0x81c15581ed8266 0x13b42648109003e 0x100c00c87b509d6 0x23c2cb85b90822) (w 0x1324071401f812a 0x165c2dc84030f6a 0x7a04ac08f003e 0x25400c808f03da))))) (q (q (q (q (w 0x5c447d401f8e3a 0x4fc04e861d09d6 0xaea047c2290116 0x2563f6887b0522) (w 0x164c037887b0e29 0x1c3435688df013b 0xa741f882af0b46 0x116c1f789dd08b2)) (q (w 0x38e38b88ed084a 0x100c1c1808f0dc1 0xbfc22c845b1062 0x1094071873311da) (w 0x23e15782b10e12 0x1c32071c1971141 0x29fa0f6c8ed11be 0x96412b810702a2))) (q (q (w 0x1ebc2a5854700fa 0x79c03787150b92 0xabc14e842503da 0x77c14e842507e2) (w 0x6400f808f0e12 0xea450f408f8212 0x81e18885b883db 0x109417f84590806)) (q (w 0x8a600c801f011e 0x10941f887ad0799 0xaae0cc89668523 0x9c183880d108d) (w 0x23603a808d0656 0x11541c1838d0dbe 0xbfc1038403075e 0x1b8a158c133084a)))) (q (q (q (w 0xcfc1c1838d011a 0x81c201841908aa 0x4cc21282ff0df2 0x168c158829114de) (w 0xbfc0464207820a 0x4cc3ef833f0dc2 0xe341c184190822 0x1bf4212840308aa)) (q (w 0x5fc51c408d840e 0x2344578204840f 0x7c00c81090e2e 0x115a00cc229011e) (w 0x23627a801f82fe 0x1c42047c9f1137d 0xf3c3d740198032 0x42627b895b11b6))) (q (q (w 0x38e17080e311d9 0x5ce0b9823112d9 0x26ea102cabf1369 0x17bc00c42299372) (w 0x7b428a42318896 0x1b5c35b41ed8782 0x1ac2158c1531002 0x100c35382a510c6)) (q (w 0x7b215fc45908b6 0x2620f6c2a50176 0xe3436e8075062a 0x100c1d784550706) (w 0x38c15f813303da 0xa4438681090e2a 0x178438e81050b46 0x1c2c09d802e8133)))))))))) (q (q (q (w 0x6438b809903be 0xbe11887090896 0x109404cc5e10e39 0x64389802f01c7) (w 0x174514402f8896 0x7b62478a488213 0x182c0f687830ccd 0xadc36841ed891e)) (q (w 0x1984404854d0ef2 0x24840f6800102aa 0xabc0b940018672 0x13fc27e800082e7) (w 0x115420188e283db 0x173c15c8001070a 0xc243cd400183da 0x26400c41ed89f2))) (q (q (w 0x8c438b42918896 0x11ac4458094854b 0x79c38a85cf1332 0x1c320f3c06f0e16) (w 0xabc00086dd02e6 0x1a4433a813303ce 0x168c4dd866508b2 0xbc14882a50de6)) (q (w 0x1aaa000c7090462 0x85c10e85950c0a 0x115429a85c90816 0x168c000838509fa) (w 0x615282910e12 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5132014181160397853682170185048140),(2,10847144930335655264275),(3,8412530502476195242009),(12,1153060607861522519),(14,33853944789827131569438764),(15,495452587550908438),(19,66800826099900788803485832),(20,71335072983970160288530573),(22,108312298430598),(23,9335079414381318774871),(29,33854018585804027250196524),(37,999899734738272409),(39,140200014946439),(43,144128933447737351),(48,885524789128048197636),(50,720660063086321799),(55,1139537711398584407),(62,56631425687559),(63,314467601055266492132563820548),(64,1035950524204638342),(65,22542538678277),(66,454889953395154949),(68,1135030266031128724),(70,1076416939481702422),(71,38387490341792246518718486),(72,7600914342913118437519),(74,96114288641321130665623598),(76,17249050750),(77,15101321420),(78,626452067148667295100914327639),(80,391835709717291015),(82,60480052158502),(83,69826370846779),(84,17114521783),(88,391851654649405465),(92,140754603188465),(96,108097937136992260),(97,1764713253186938012756388855562244),(100,99516540985477),(106,1148550411030290613),(113,1157564198965469271),(115,84122774061188),(122,968374535467376775),(126,104465886920839),(132,15089828488003660734473),(139,84122707067016),(148,70126220505421030774726681),(150,7010483406423381401742),(152,16624648665753843553943556),(160,1153061707440586897),(189,508963389318750249),(192,463926292795170823),(195,88859848212345678522023942),(197,727939572700690847966047551493),(199,99517144965268),(206,1035927981732978822),(216,12148088985),(217,62127776063527),(218,572019281391935567),(219,563012082606768164),(220,30830818381368988665061396),(221,216060075130907),(226,54432134520902),(227,220455974060076),(228,1026924081684324520),(230,28412966742123786121822212),(237,574473093641759578005508784260),(238,563012083211083824),(239,16980090932),(240,851279296895164548),(241,77380661434356521609126057),(246,508963389520404559),(248,56628540219439),(249,68726255132717),(250,391843405828882440),(252,30239925592079),(254,14765629588),(257,567488191758958631),(258,831929559680396996473264480261),(259,4685981958111276490793),(261,8191165085937522098228),(263,131957436235919),(266,56631627227183),(269,56631627014151),(276,4575247444975664349220),(277,120957017727028),(279,77380587593332631719485609),(280,1139543208150966359),(281,14429888645),(290,47832447107091),(291,572013781216305199),(293,846776247426293908),(311,1153060609002496181),(312,9408947493957323702462),(318,104465886920854),(322,1107989974220185750),(326,441397847553171511),(327,12148080787),(328,1139503073157980247),(331,1108009767241474203),(332,563017031214342189),(333,88859848212345678522023959),(337,118211594346631),(338,1139503072218456151),(339,1148553161084747948),(340,122060220211335),(341,1040435979809603719),(344,3726584609449915523078),(345,140203907670221),(352,1564844),(357,10268885128),(360,1107986125795016852),(361,140200551833772),(363,100617059352726),(364,1031423832416747653),(365,3579060193706555678737),(367,140204712583328),(369,51683154124822),(370,32989308690452),(371,69825095983126),(372,54429382639636),(377,215418191041527994767726682116),(385,77380587593330983257620649),(386,1044961022799741061),(410,56631627382820),(412,224306412503116),(418,563017031214809165),(427,16980582625),(429,18135842874284427750555654),(437,38387453479846891496267846),(439,16712122537),(440,563012082741321796),(444,9445746389467654258838),(448,563000534513369133),(451,563009333827764284),(453,563003284902903825),(455,3542180230654153293840),(461,15101280465),(463,9445818456959310471328),(471,16980353230),(475,1108007568822427798),(495,122060220711062),(498,563017029805285453),(499,14899929223),(500,68726725271643),(505,15503966423),(511,115461875736723),(523,140754468741280),(534,138553499295951),(536,140202833862860),(539,15101255815),(542,9445881516150992003248),(545,1139538264443338957),(555,495452587550883862),(559,454892702778335252),(563,9445818463007429730480),(564,9076870067983295496291),(570,247725470584791078),(571,1824027674583752780),(577,140202699505868),(583,51682885427219),(594,574473998380395573308752715798),(595,28412966737620186494451716),(596,68726255394893),(598,1085497268072390852),(602,16712122599),(609,2040049),(615,15504023716),(621,1783495277937418316),(622,571987392802971689),(625,1148550412037300415),(626,4685981960860659916841),(643,59380540940324),(644,17181352081),(646,38085295888475773427105836),(647,38085258954455229361668140),(652,1153060609002799278),(653,140204712976567),(655,84122774184082),(657,4132331908230315040784),(658,887268506998317097),(662,140754603090127),(665,1040433780786299047),(668,574473093752453557095543177385),(685,432396697558696012),(700,15503909014),(704,140754200477925),(705,17114800360),(719,4612194985664661921840),(720,1144052860663341242),(722,68726725247067),(728,119861197504711),(736,3006759),(737,17114833111),(738,391843407506776071),(744,463924642386993193),(748,1787959290313760772),(750,17114833145),(751,247606143699950350403966746630),(753,17114800353),(754,901258132033129809412350246956),(757,3800421130838347161625),(765,990847447385677865),(766,391858252256043033),(767,216055242866692),(768,218254266122244),(769,436871705521192977),(770,213858904293420),(771,222652312633348),(772,135254360342735),(773,224851335888900),(774,99516138307731),(777,3252489),(778,103366241173637),(779,463901001544548359),(780,2089231806845254059076751080964100),(781,56631426162767),(783,56630687752199),(784,104465886920727),(785,140752589545632),(786,17181909233),(787,3252503),(789,1153060608666992819),(790,3219739),(793,3318043),(794,3350811),(798,3252517),(800,720660063086231684),(802,3252519),(804,3350823),(805,216057927548972),(806,19042574141505591390339090),(807,217707194990636),(808,213861052039244),(809,222105241501740),(810,224854020571180),(813,141295700902000),(814,139104395649184),(816,3763541157889266212870),(817,216060075294796),(819,423386197420032007),(820,121508719468666),(822,558479892791279660),(823,2089209),(825,252556090025577527100190015492),(828,3350847),(829,4685909895568966672416),(831,16980582646),(832,218258158952452),(833,84122438541444),(836,3252551),(837,3318087),(839,222657145061452),(841,217709342736460),(842,3320801288466613714948),(843,87971198992519),(844,224307217989731),(847,3285329),(848,2990417),(849,14429511775),(850,140203907260576),(852,3318109),(854,4575211414528773963852),(855,486444288650321940),(857,87971199090823),(860,18135842856281024290144260),(861,18135842856281025699545094),(862,14610258203375676317718),(863,132506520920200),(864,572025879736918108),(865,12282159236),(868,454896551404675113),(869,16980582615),(871,8560329705973257527462),(874,139104396026004),(876,67623992074276),(886,342311506240749574),(890,572024230469533775),(891,684616420914790424),(892,16980336836),(893,84122639843460),(896,14765203589),(897,572025879736934462),(899,26297199087456973920190468),(912,77380660758732454125559833),(954,463924093772251215),(955,69827377741886),(956,69825297276990),(957,140202162667727),(959,1153045214564942031),(960,391847256133115929),(961,51682885394454),(962,10268876934),(963,34088551882774),(964,1153061709319864540),(965,14765711556),(966,810731505945059460),(967,10268893316),(968,123709488226454),(969,69826371084375),(970,104466222629009),(971,141303955292256),(972,138549270642784),(973,60480052568134),(974,140204712886460),(975,15369732306),(976,1153061699789250623),(977,563012082607030308),(978,17181909161),(979,100617059377302),(980,1062975421309026473),(981,968378385771675798),(983,572017632124526614),(985,15101214925),(987,563012082607079492),(988,10268876852),(990,1153054010859290784),(991,30240126828564),(992,103366375415956),(993,16711606441),(995,3320765255823988736044),(996,17114800343),(997,17181909175),(998,12617949331),(999,99515802632324),(1000,118210855846020),(1001,14765711508),(1002,14430036070),(1003,12282306695),(1004,1148557005348479124),(1006,62127776047141),(1008,135254360342663),(1011,69825498669118),(1012,9224480049372071608498),(1013,1121520017173348505),(1014,572019281996005438),(1015,12147925126),(1016,32989040254996),(1017,9076816019291618558130),(1018,8412404430827848237072),(1019,70124929098225129814695956),(1020,87971199107217),(1021,14765670533),(1022,135254830145686),(1023,69827377725500),(1024,454896551270432809),(1025,127558718603428),(1026,68725651243059),(1027,105007051849766),(1028,572010484829143110),(1029,33854018585810625662386222),(1031,34088551882790),(1032,9445881522749001547998),(1034,2140029502323630850052),(1035,76171182117838041390874820),(1036,454892702644117542),(1037,91812912316438),(1038,563012082606932016),(1039,32989040255012),(1040,38386900045993434027507756),(1041,103912238432364),(1042,38387564236863727164506116),(1043,463926291520200745),(1044,572025878663061566),(1045,4685909891719534927897),(1046,30240126844950),(1047,9445881516150320775343),(1048,508960090515308561),(1049,563017029805252677),(1050,824246703007793284),(1051,103366375415972),(1054,1040449725517054102),(1055,12685058222),(1056,99517749108884),(1057,2072801),(1059,15369650324),(1060,1153061709319430239),(1061,572025879736918076),(1062,238708374114467845),(1063,14093623317),(1065,1044961022799282309),(1067,563000534983155732),(1068,98410317651988),(1069,121502545084448),(1071,563017031214735452),(1072,92919471218836),(1074,14430011540),(1075,1121500773102272665),(1076,59380406312996),(1077,99517749076101),(1078,9445818464106941358256),(1079,60480052420678),(1080,495452589698629654),(1081,70126147096801536703266948),(1084,7674633757517434462344),(1085,572024230469492830),(1086,135254360244374),(1087,60480052568102),(1088,10268868744),(1089,16712122597),(1090,1107994922022486151),(1091,628947897750361596845895303334),(1092,38387490413869084560539692),(1093,56631426015279),(1094,8781695141208258961583),(1095,495452588557656105),(1096,572019281996062758),(1097,3468379737510098706453),(1098,1153045214430601376),(1099,77380587633869427754893521),(1100,69827377872990),(1101,140753663131808),(1102,1153045214095081632),(1103,124809335308436),(1107,87971199107205),(1108,135800424702085),(1112,14647165178680061501444),(1113,129757943210148),(1114,1040435979809603759),(1115,109408319979558),(1117,140200014921894),(1120,1108003719927685270),(1121,115461875736729),(1122,572025879736934494),(1123,124806717800596),(1124,1013430327111630998),(1126,69827377856604),(1127,135254830145734),(1128,132503836205233),(1129,9372026932528314458153),(1130,140200014946454),(1131,572019281995890736),(1132,1040435979809628310),(1134,572019282331623472),(1136,283753167957860360),(1138,1108007568553951367),(1139,463904850171043881),(1140,9298239956233342033961),(1141,140752589291692),(1142,16980091054),(1143,633901773896658357116427010258),(1145,100616052613268),(1146,69827377872958),(1147,16980304077),(1148,1153054007906115744),(1150,16712007895),(1151,508929300297359377),(1152,563000534983155748),(1154,4612194980714644938793),(1155,14430101639),(1156,140754603065566),(1157,1044962120297414791),(1158,1148555360443678942),(1159,563009333827960868),(1160,9445818463007429755049),(1161,15369732244),(1163,31131979875570177766735876),(1166,936862535100989575),(1168,4685981958111746252841),(1169,274751466596843564),(1170,125908846813337),(1171,1837530776884428881),(1172,139100503318676),(1173,16980263117),(1174,15369183379),(1175,14646962519995230396420),(1176,1153045214564843673),(1177,87971199082632),(1178,140203907317905),(1179,572019282331623504),(1180,4686036006804967432240),(1181,132506520838351),(1182,7933032305682778628231),(1183,563003834994483255),(1184,15369732311),(1186,14429905077),(1187,47832917008403),(1188,34088551653395),(1189,100616052613255),(1190,12818825270),(1191,55531914371117),(1192,122609976590540),(1193,463901001410486280),(1194,30829748465705265861550086),(1195,14967038156),(1196,118207634522244),(1198,423386197419933718),(1199,623996742056093830621481533600),(1201,234198726703366148),(1203,1040435979809603750),(1205,633898146381262183640384176297),(1207,9408924972660920205478),(1208,38386715538020300621275180),(1209,423386197889835033),(1210,567488191557648428),(1211,567488191758975020),(1212,118211393142934),(1213,68725651243067),(1214,9408965508355497582782),(1215,69827176046639),(1216,135802840621203),(1217,140204713017532),(1218,563017029805056045),(1220,391858251249369095),(1222,100617462030469),(1223,135254830145559),(1224,454893802491289620),(1226,15369691284),(1227,1148550408748531872),(1228,463926290647785513),(1231,486444287844851717),(1232,16711983319),(1233,4132476041012858945552),(1234,118209782145156),(1236,59380540940356),(1237,4686036006804967399511),(1238,572025879535558743),(1239,2804215865172004241414),(1241,125908847050900),(1244,55531578957860),(1245,558497487125069900),(1246,8560320698774741164228),(1247,423386197419933721),(1248,1107989974488637606),(1250,30225285519868054475153412),(1251,405366852517666820),(1253,454892702778163205),(1254,463893304023654407),(1255,463901001544704022),(1256,1085497267938148548),(1257,3800452665381587591190),(1258,47833453633555),(1260,423386199231766547),(1261,120960373399686),(1262,53332622811168),(1263,30829305680793252013326340),(1264,1475820599486753849348),(1265,37783101318059662709833774),(1266,463901001746030614),(1268,17181909221),(1269,2804215876716876439558),(1270,3800484172986658979881),(1271,216195324652494865),(1273,562982392705753108),(1274,436899746758729745),(1275,508967237542346769),(1276,3210048751038498021398),(1277,549493036447842323),(1278,1062975421308764293),(1280,38386973868998523199995908),(1281,463904850170945558),(1282,238718270792957957),(1283,34156250045217882449068076),(1284,4612194981816908029993),(1285,69827377856572),(1286,15053052130285025181744),(1287,14942434723934132338750),(1289,2089231806845364757556692634509333),(1290,17531453733450004876681220),(1292,563003286044237904),(1293,222852783928994738480156295172),(1294,68723436593188),(1296,572024229798355023),(1297,143617668984422448746939432964),(1298,15053106176229332729888),(1299,140754602655920),(1300,1842020078028251140),(1301,68726724976693),(1302,27203708975711765798461486),(1303,6752080350259691896919),(1304,391843405828792327),(1306,123315045795677840750624845),(1307,67627347927078),(1308,572019281996005414),(1309,309514329703916443748513726508),(1310,15052980065543490486348),(1311,14647106637931078631428),(1312,104466222547097),(1313,999908529421893767),(1314,391835709247488007),(1315,319781964573900807),(1317,123616465476733266517180420),(1318,563012081197621296),(1319,572025878461669447),(1320,572025877991931983),(1321,283753167957860388),(1323,82471828242484),(1324,391858250309730311),(1328,1085494518890414276),(1329,74357498236005667501957255),(1330,12819292332),(1331,26391030702085),(1332,1148550411634393254),(1334,1837538475210555468),(1336,69825297096763),(1337,3763586205431351590988),(1338,1783487578738401321),(1339,4169450606048332800039),(1340,68726725247027),(1341,139105066926284),(1342,98530332310453589293457414),(1344,10805313560),(1345,69827377356839),(1346,1318928),(1347,141304357847136),(1348,1319008),(1349,563012082606833700),(1350,99515735441462),(1351,76167972019532010070442038),(1352,508963388110798895),(1353,10847144917140509089798),(1354,508967235126427693),(1356,572024230469156911),(1357,572024230469533743),(1358,722987208043732522256977526788),(1359,100615448477828),(1360,4095668111361614233652),(1362,391843406298685460),(1363,123710025187532),(1364,10268770439),(1365,508963389318815791),(1366,62129655373872),(1367,100616052613256),(1368,1112516666678870180),(1369,463924642386616327),(1370,38083487882363923601915926),(1371,2555799030065094259274660068925462),(1373,31133160660864922755940356),(1374,15089828479207433445385),(1376,558479892791279653),(1377,558480992504234021),(1378,495452589698260999),(1384,9408884439714383716527),(1385,270245118056177705),(1386,418872699906048006),(1387,252566971723193293342576549927),(1389,9076622340864987152534),(1390,29139474219027),(1392,423386199231766535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742139,get4 s2742139 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742139 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27438a88d90e19 0x21ec15a80d301ba 0xeac2c987e707aa 0xbc14882a50de6) (w 0xfc06b8824813b 0x11ec2a6880907aa 0x14bc114834902aa 0xccc1c484cd08aa)) (q (w 0xa94379809d0002 0x1c2401785a30522 0x112c00c80e30e26 0xbe212871c8003) (w 0x25204ec4250cf5 0x25651c87ed03ee 0x5ce2e481ff0a15 0x1c520f3c5490ef2))) (q (q (w 0xbfc1948229895e 0xf4c183871710f6 0x19ec35683ab0b26 0x116422d83830132) (w 0x6400082310b46 0x112c00c80e30896 0x26407189dc8133 0x1fe204cc44b0032)) (q (w 0xea41ea86dd01a6 0x152443d40e38f3e 0x12bc18387151012 0x1d41cb83310656) (w 0xbfc07186dd075e 0x2494114887280eb 0x100c27b87010f3e 0xe3410f84550a6a)))) (q (q (q (w 0xa9409982ff00ea 0x178438e80990e12 0x1094000844b0032 0x112c00c85e10e3a) (w 0x5dc15a862080eb 0x28e43f687af0e1a 0xaaa04cc4f7040e 0xb0438687ef04be)) (q (w 0x1bc0b58129151a 0x26438a84cf095e 0xa4438485a30de6 0xbc03a8001054a) (w 0x622580190bc2 0x147a00cc5ef0171 0x1d6430811f1266 0xb2a04cc4f70f25))) (q (q (w 0xd6c3f840e381da 0x8a62f789108253 0xbfc03c84c10661 0xddc42d83028463) (w 0x8dc114853f0706 0x8a626f84bb0bde 0x242212fc0df147d 0x158c22142918bc2)) (q (w 0x163248004854b 0x1d603c813b00e9 0x2e438b42af8002 0x2e62df85a30cb6) (w 0xd3429784f50521 0x21e447642bf9376 0x1e7409f80770587 0xe3420186db0593))))) (q (q (q (q (w 0x37422d84590706 0xe144dd83ab07aa 0x168c22d845913ba 0x168c15f845c85ab) (w 0x2fc05e82f2857f 0x1bcc06e810f0226 0x108c20f82bf071a 0x40cf82d5083a)) (q (w 0x29da15fc2af0172 0x17843c487150992 0x14bc1a689ba85ab 0x115420182d485c3) (w 0xaf414487f085e7 0x198455d8679017e 0xbcc1c28389124e 0x123c1ec83d50756))) (q (q (w 0x94c03785bf0cce 0x37413c81f70172 0xabc3798781047a 0xb541cb83ae85e7) (w 0x1c8411a8077013e 0xa4438a86dd041e 0x182a04fc5270bc2 0x27a107c0bf017a)) (q (w 0x9e4179841d08a2 0x4cc379813501ba 0x8f403780b9057e 0x27e157800104a6) (w 0x43c05d87d90e15 0x8d436e42bf81ba 0x77c16785e105e2 0x1bdc15f8133026a)))) (q (q (q (w 0xabc00085a3013e 0x8f4094409f8b7e 0xafe170845c8253 0x62216ac2af0de5) (w 0xda424a81e70b82 0x40cf871d0f5e 0x3741ec804107aa 0xb86345864683cf)) (q (w 0x6d443d8189061e 0x1042a481e70e3a 0x25741ec83d503ee 0x27c000819f12e6) (w 0x27c01782d501ba 0x178400c81e2805f 0x626000851b013f 0x131428c822f0a71))) (q (q (w 0x6d611485ef046e 0x78e2a683cb092d 0xb7a0f3c2c90dc5 0x2e41c681e7150a) (w 0x116c22c83830806 0x81205cc02f0002 0x19c433a85ff0d3e 0x35c2a9823f0576)) (q (w 0xf4c0ff849101b6 0xfb43f3879307aa 0x1c7433d86ad0756 0x168c22d845913ba) (w 0x79e01782d50172 0x13dc33887930cc5 0x79c1c2871d012a 0x2e4017845b13ba)))))) (q (q (q (q (q (w 0xe0c20181b4812b 0x1cac000845b08b2 0x28bc39941e7805e 0x254395873703ce) (w 0x204ac02f0172 0x27e017873f013e 0xbc39f81b50001 0x1164201845b0706)) (q (w 0x2e604a82af00de 0xb1c09f82c305d5 0x20c4375823500ee 0x116c1c180b90ed2) (w 0xbc00080950e7e 0x1d0204ac2af00de 0xa6a05cc5e11092 0xf44514801305d2))) (q (q (w 0xafa0dac10f022a 0x6d20f3c41f0846 0x2f452541b58c92 0x79a0dac1b5017e) (w 0x78c0da841f124e 0x6405c829109ea 0xbc000819f0b46 0x82c38e82d5083a)) (q (w 0x109420e802f0b46 0x27c3b64019812a 0x1bc04a84250032 0xbc3864019855e) (w 0x24a43eb87ce805f 0x400c8095931a 0x4cc16f4019805e 0x2e60c4802e813f)))) (q (q (q (w 0x64099865d0e2d 0x28bc38e4189805e 0x2e601780b90312 0x27e212809f0e39) (w 0x1bc04f80b90e29 0x2540178019055e 0x24aa000c001005e 0xcbc1b9833f054a)) (q (w 0xbfc03c82310df2 0xbe0a187bc8033 0x1c42037c0cb10e5 0x50c20b40018002) (w 0x600085f10002 0x25619880490651 0x220404fcaa90f09 0x6260bb88b68173))) (q (q (w 0xf620dac1cf11b9 0x27620e7c0db0616 0x171c1ec41e3875a 0x79e06e80b110e2) (w 0x27f2051c0a30181 0xadc2e640c182de 0x33c16c42058b2a 0x8a60bc8a228417)) (q (w 0x1be1e3806f077d 0x71630d83630389 0x2f405f8229125d 0x60c43f422f847a) (w 0x226c46888ea8523 0x1e7c44b42a591f2 0xecc20785990742 0xabe217840f08c2))))) (q (q (q (q (w 0x12aa15fc4350efd 0x43a161c46f0a66 0xce2164c1130022 0xb1c3d542d58716) (w 0xba61508ad285bf 0x214a0e6c1cd094d 0xce2179c16f118e 0xe424d4303880a)) (q (w 0xde10d8113006e 0x92a10dca070a5d 0x74c0d4424b907e 0x1f1a0e9c14f0a0e) (w 0x104c44a431186ce 0xd0e15b80a68667 0x272a1a6c4050b49 0x1e921a7c15910d2))) (q (q (w 0x17d43d243558bda 0xdfe0a1889c86b7 0x118a1e2c35108c5 0x1aa420443cd881a) (w 0xeac2148ae0879f 0x2fc05e84090c0e 0x13442d443ed8d52 0xfc625e881687df)) (q (w 0x19fa205c21f0a6d 0x132c357440f8ae2 0xa840ab86d8882f 0x5dc44844398532) (w 0xd140fb88208877 0x1152224c49d0e06 0x15241eb4461883e 0xb6612482d888db)))) (q (q (q (w 0xa5e30683b5052d 0xf0a23dc9bd102d 0x1e044b144a78196 0x201440044bb928e) (w 0x12d62b684b4899b 0x21ca26fc40708b9 0xb2a276c84705fe 0x103419f44f18f1e)) (q (w 0x1e6c0fd850c8a17 0xe7a24dc46b0936 0x28f422c439f8826 0xffe1da83fe8a1b) (w 0x2f405f829f0451 0x9e43df881f05d2 0x19c1964513847a 0x2ad413b4067863a))) (q (q (w 0x146621783b68a2b 0x1c1a253c301094d 0x11fc2a98155075a 0xed406383c082ab) (w 0xac059800c88ff 0x229c06286828057 0x4f609e811f0236 0x32c062800d01d6)) (q (w 0x4f435980e68a37 0x51c2c288a90a36 0x119a073c44b0f2e 0xe64285413d89d2) (w 0x26c232839988c6 0x208c17a409b873e 0x163426589390426 0x1ecc17f83f088cf))))))) (q (q (q (q (q (q (w 0x1cd21f8c5590aae 0x16c41f144e98bba 0xec447b87fd087e 0x1b2c39a450b8202) (w 0x1ccc21282068a37 0x146c312872b0e5a 0x13a439b85ed0f96 0x1cd41ab872f0e3e)) (q (w 0x1cd41aa84b50e62 0xd5e00480d086ab 0x27ba15fc2bf067d 0xff42b444e9843e) (w 0x2ce05780b307c2 0x106a1fec4e10959 0xe4e1a8833f0726 0x233a043c087025d))) (q (q (w 0x1f430b44ad8ade 0x5061d1814080fb 0x17321d1c0710d05 0x2a8444c417382e6) (w 0x1ddc3ff82890b52 0x76c0df451b8b1a 0xc7e18f883c83b7 0x15f412880fb0505)) (q (w 0x70c53885e48a3f 0x3fc18f41c38b1a 0x7560ea848081ff 0x22640ff8a710575) (w 0x1a3c33b858d0b9a 0xd5e0058356863f 0xb61df802d0801 0x11ac10a80371029)))) (q (q (q (w 0x85607782ca806f 0xf8a0e2c3610389 0x4c3df4325864a 0xd721b0c84d017e) (w 0x5417c40298052 0xf4c2a6829a85f3 0xc74531429b87b2 0xee43f9431d8af6)) (q (w 0xa1e106828686bb 0xee62bd8197111a 0x15a414a80c70f81 0x924237857b076a) (w 0x7a40638268852b 0x65c0e5816b090e 0xf8e14a824908de 0xf8c12480af0505))) (q (q (w 0x7a413442838af6 0x29ea0f4c16b090e 0x16844ed44018886 0xee405b85690802) (w 0xa0c0f481cb15a2 0xf8c36784a306fa 0x11bc2bd800b052a 0x214c00640b78492)) (q (w 0xc740f4c00d02de 0x259a05bc0b708de 0x2dc24f8249058e 0xb0c0cb8286816f) (w 0x2dc124857b0396 0x31c12482971082 0x65e07b846f0af6 0x20da141c4190b75))))) (q (q (q (q (w 0xa1e532883f02d6 0x15ec0cc84ab041a 0x92415580b708de 0x3406782d8816f) (w 0xf0a05bc197016e 0x1bea0cbc3b306ae 0x2a4a106c11b114e 0x226214ac30f05c2)) (q (w 0x14b214bc77703fe 0x33c17942ab8bce 0xb6608082de8587 0xa52143c2c5050d) (w 0x17dc15242958082 0xb7e05e8adc854b 0x2702170c2fd07f9 0x29cc2a942d385a6))) (q (q (w 0xce4214817285e7 0x207a1dcca6d0da6 0xf8e1508a0b03ae 0x1aac4f184091199) (w 0xa544ae43fd8ca2 0x9fa14ac0dd1056 0x11d40d4440194ca 0xa2c14482768813)) (q (w 0x10661b38a4e8517 0xd8e1b283631131 0xd960fb81ff0939 0x1c9a1e6c4330799) (w 0x1e5c2c2443386b6 0x24843b244758896 0xd5415289e90ede 0x1e5c13c8799047a)))) (q (q (q (w 0x1dcc219817f0896 0xdfa152c4750ad6 0x1d442b785190736 0x1c1415280d301ba) (w 0x39e225879701ce 0x39c3b5856d08e9 0x1d143cb87ca81cf 0x209a073c44b01ce)) (q (w 0x10343cf42a585ee 0x12543d742f78766 0x3740f3842506ab 0xdfe128886683cf) (w 0x10ce06e842513a5 0x11062ce84410ba9 0x3223ac1510c15 0x4ec14780c90d66))) (q (q (w 0x452064c0cd031e 0x137a066c10f0212 0x108c20f8339124e 0x50c04d4109944a) (w 0x253c505409b8bee 0x109414b418f89ae 0x12060a287f8851f 0x26bc066868505f1)) (q (w 0x219217cc0a10dda 0x8c40144958042 0x1742011c56310e6 0x17dc017449f8a9e) (w 0x101c1f28454805f 0x12ae1da89b287cb 0x15cc1598441067d 0x137e16782ab0bce)))))) (q (q (q (q (q (w 0x11520f3c1e712b9 0xe161c285198846 0x1022047c0dd011d 0x1a94385440982f2) (w 0x14a641f870a8a43 0x20ca296c3a112d5 0x438d452f8692 0x14e604189628a67)) (q (w 0x7320a0c5e90281 0x2a6400e41cd8cce 0x1ddc2e5836d0f8e 0x14fe2618716803b) (w 0xc822a0c06b0d2d 0x15122a3c32b085a 0x8e41d282f109c6 0x105447b82be85e3))) (q (q (w 0xf944b842af855e 0xafe2c683e30eee 0x140c0c181f10401 0x17620f8c2b903f2) (w 0x27cc15e41f986c2 0x1a3c55d8677017e 0x15241d5830907ca 0x1e041ea81e307b2)) (q (w 0x8f406e82790306 0xaf614f897a8403 0x13321b0c1530a25 0x14941e344158806) (w 0x7f2271c4030b4e 0x3e43c841fd8826 0xca2289c40d067e 0x2ec4ca4525862e)))) (q (q (q (w 0x154e128800c8a8b 0x4ec076894b0419 0x142e2be850a841b 0xcaa2aec24113f5) (w 0xcaa2b0c053008e 0x104c017456b80a2 0xc5618a8a608adb 0x9f22b8c5f70c45)) (q (w 0x15c2023c047008a 0xba2b8c33f0286 0xbe38b8571081a 0xba2b8c0d50e15) (w 0x2162017c7170ada 0x19c415d456d853a 0x164e0eb825c8b17 0x13622cbc2a11416))) (q (q (w 0xd1e1a383910d42 0x146c21289450e1d 0x180c36e44d98e16 0x7243e087950176) (w 0x88c04241c9858e 0xbe44e3865f026a 0x73c51081550d1e 0x135c38a864d08d6)) (q (w 0xa7441f85ab116a 0x1ddc0f1828f0392 0x9b438787090e26 0x1014203858d0492) (w 0x1c2c4a282c709b2 0x92c07b87a6810b 0x1f5c43587ef001a 0x70c15d41558492))))) (q (q (q (q (w 0x288434786770d8a 0x1c3c38a8777051e 0x9b40428473016e 0x251420284070b1a) (w 0x21638584d902aa 0x251404284250e1d 0x1c12042c71b0e16 0x100c11541558192)) (q (w 0x70e379851b0276 0x70c20e81b10095 0x2140aa870b0de6 0x12e01787110e16) (w 0x1a9406a812b11a9 0x1c2c38b804b0e3a 0x12c2f7826e8097 0x32025c7170e16))) (q (q (w 0x43a640858042 0x6c6000874881ab 0x162a0e1c34b13d5 0x2fc50d41c98c96) (w 0x96405e85de8447 0x92e073875a8457 0x243c35780bb09c5 0x132c482826f82a6)) (q (w 0xd2e20a85fa85f3 0x1c2a20ac60b0211 0xb1c07e4007800e 0xb8e20f82e288e7) (w 0x25e21e2c3c508c9 0x5dc27444d981de 0x162e10f81ae89c7 0x28622cdc1b70ea9)))) (q (q (q (w 0x13f44f145a1883e 0x16de2ec87868b4b 0x193a2dcc17712dd 0xba43f885bb845e) (w 0xb41e045bd847a 0xc822ccc5990822 0xccc19f45c19486 0x98a2e6c623079a)) (q (w 0x22020b5c16b055a 0x1c2a193c3bd064e 0xc4c26c45cf8c2a 0x174e4ac83de89b3) (w 0x175e3bb8971063d 0xd1421582b907f9 0x1e4c44c88f50686 0xc4c49e45db8b1a))) (q (q (w 0x1be17f806e8627 0xce2126c24d0e15 0x25fc29a45dd868a 0x212c11545df89fe) (w 0x163414c829f047e 0x6ee0dd86108457 0x1c2a0afc15f0e15 0x99c385423f84c6)) (q (w 0x99e142870a84c7 0x1c2a132c2650e15 0x9a43854285855a 0x9ae135870a84d3) (w 0x1c2a068c25301a1 0x33c38540c7818e 0x5960b2870a819f 0x1c2a124c2490e15)))))))) (q (q (q (q (q (q (q (w 0x5bc385416782ce 0x5c6129817082df 0x1c2a0bac25302e9 0xb44385426184c2) (w 0xb4646a870a855b 0x1c2a2f2c8c30e15 0x20dc38545f1918e 0x17fe3f7870a8bf7)) (q (w 0x1c2a284c5090e15 0x8cc385460d924a 0x18464ed870a8467 0x1c2a060c0c10e15) (w 0x94c3c642c38586 0x11fe23f870a8c2b 0x1c2a0f0c25303c1 0x1f3438543ff87fe))) (q (q (w 0x13e027870a8c2f 0x1c2a05bc0b70e15 0x7a43854287850e 0x76e12981da83d3) (w 0x65a014c2530051 0x94c1ab419784a6 0x82e105870a86af 0x8a064c0c90e15)) (q (w 0x554385402384a6 0x13b612984ec82ab 0x1ba0b5c16b0e15 0x1764088406f84a6) (w 0x187644f848a84a7 0x8f413c84dd1429 0x188e05f8a048c43 0x53440782b70c41)))) (q (q (q (w 0x25fc516462182a2 0x1bd429883e90512 0xd1444c88f51416 0xa740db43e98b1a) (w 0x7a42b188468a63 0xca419880490bfe 0x17c4244404987fe 0x18961d8877a8be3)) (q (w 0x158c06581e10915 0x32065c3bf078e 0xec43d941e1886e 0x1e44016833e8c53) (w 0xec42aa87fb0c2a 0x232419f402d8c52 0xeda323c31b0f22 0x1e4419f842f005a))) (q (q (w 0x18a4005847f015e 0xec43fd800c805b 0x191a016c02d086e 0x1c04062800d01e6) (w 0xec41e0802d0c52 0xb42098512805b 0xcac1548084815f 0xc040f04085877a)) (q (w 0x16c421a80850786 0x10341d8833f0736 0xb6057802d0826 0x2164ae84a507b1) (w 0x2be0bf808f08ad 0x9d20f0c9ad0bb5 0x274213ac17f093e 0x181a154c2fd09c2))))) (q (q (q (q (w 0x7fc40742fd939a 0x7fe10b853503f6 0xcd21dbc5b309e5 0x11ac23e87bf0386) (w 0xef61428a268387 0x5b424581eb0061 0x20b40bf87148063 0x28744c2844882db)) (q (w 0x1d141ed84f70b1a 0xea40b687390e7e 0x51c20d41eb8762 0x1c740f580d30232) (w 0xecc279848b0296 0x4662b180310806 0x4640f5c0010e1d 0x243418387090e2e))) (q (q (w 0x244c2ac855f0762 0xdec18b8785001a 0x12bc19d832b06fa 0xe8c11883310972) (w 0xe8c07182ff125a 0xedc13440e3925a 0xc4071816f0182 0xc5c3c2800d1226)) (q (w 0xcac2b185670676 0x24b41d183310972 0x1ee408e403185fe 0xec4018832100a2) (w 0xbfc1958331095e 0x45a060c92d0746 0xec419080510776 0xbfc1958331095e)))) (q (q (q (w 0x38e49680310746 0x1d1408bc54b0b55 0x30a08cc7f104b2 0x5fc13a824506ca) (w 0x1c6c387829f0e2a 0x1c3438487bf02a2 0x2b6c08c83b10176 0x13ac05d85670ab2)) (q (w 0x244c01484c909de 0x158402880c101c6 0xc1c018833f0642 0x8c4198832b095e) (w 0xec41d9856305fe 0x106a014c92d0746 0xdcc19f403186a2 0xecc1c980288183))) (q (q (w 0x153c0bd86b881c7 0x97412c814d02a2 0x47610b8a908233 0x5362d3846113c5) (w 0x1b741a08397067d 0x14dc2d0821f0f8e 0x1c3c3ba811d029a 0xea408c829f0542)) (q (w 0x1c5438487170706 0x12bc019871b0e22 0x1bc00680bb0972 0xec407187011226) (w 0x24b41d980290736 0xcbc1a980c080df 0x158c17f84c10f52 0xa449683a30766)))))) (q (q (q (q (q (w 0xcbc22180c081c7 0x32c14140c18ac6 0x157c19f83af06a6 0x13dc38e40cb8766) (w 0x1b9410f85350bc2 0x406a87230e9e 0x87c46b416f8762 0x354391874f0dca)) (q (w 0x5bc408871d0002 0x1b920b7c3b10ab2 0x4391874f0816 0xe5c1ba816e84d3) (w 0x12e425780cb06ee 0xe8c17f806f0182 0x24b41d980290706 0x4018406f81c6))) (q (q (w 0xe6c037860d0e1e 0xa61d983b10052 0x14d44c184f70ea5 0x132408c821f053a) (w 0x9a4391874f0dca 0xe9c216800101aa 0x14da037c38306a2 0xe3410f811d029a)) (q (w 0x1c2438b86dd070a 0x1c6c42b829f0e2a 0xc5c1d7870f0e22 0xcc201806f0656) (w 0xe6c48e833e8067 0x1e7c17f82f70826 0x129c496800d00d6 0xe5c48e406f8052)))) (q (q (q (w 0xcac02680268183 0xfec0758086804f 0x4e4013803107ee 0x2ec01980c1075e) (w 0x12bc485402780d6 0xebc1fb80308067 0xc6c18983df0656 0x9e013806b01e6)) (q (w 0xe9c08f8097037d 0x10b41a8805100a6 0x130400c8231065e 0xcc42385e5004e) (w 0x24b4006806f00d6 0xbfc014879f094e 0x9e34183308033 0x1c4422e81330b81))) (q (q (w 0xfdc1fd831b009b 0x1ac19f8033065e 0x1e7c1a883830806 0x12e401383950742) (w 0xa400c892d094e 0xa4253800d05fe 0x27d436e4019925a 0xe841d287110de6)) (q (w 0x6417f83290706 0x1c32013c4030972 0xac3f4857b0f7e 0xecc1fc88470176) (w 0x133c170814b0836 0xf24000842d0642 0x1c32014c44b004e 0x15940a587bf05b2))))) (q (q (q (q (w 0x23342648485091a 0x12e44ca80bb0806 0xbfc49d83af0e36 0x4d417886dc8057) (w 0x1c742f387f70266 0x1c6c42b829d0056 0x6417f86f3075e 0x2ec49d84030972)) (q (w 0xa6014870f132a 0x17dc296402b8e22 0x211c010807a8067 0xcc23280230292) (w 0x12e400c82ff0102 0xc542fb86bf0742 0xac17b8413067e 0x1c42010c02705fe))) (q (q (w 0xa40108023805a 0xaa435f841a8043 0x1b54276856300da 0x241ab8197108e) (w 0x12e400c82ff0042 0xed418280d08013 0x241df83c70ac6 0x2625c801905fe)) (q (w 0x8619f83950a49 0xbfc00483ff0019 0x841ce8094804f 0x2416182ff004e) (w 0xe0c02640218972 0xfec20182f7067a 0x155c472846f012a 0xffc25c82c3001a)))) (q (q (q (w 0xbfc00483bf07ee 0x4ba013c0210766 0x10c37981150266 0x9c1978055008a) (w 0xfdc42380bb0032 0x341d983bf07f6 0x241ff82c30042 0xbd2013c2ff0972)) (q (w 0x14ec388845d0266 0x200c24282610a7a 0x100c04a8383004e 0xecc0068847077e) (w 0xffc161802105ee 0x2625c82ff0012 0x15a2010c5270095 0xd5403f4027849a))) (q (q (w 0x109406e89bf1056 0x3740574029817e 0xce2ab82708057 0x1eba021c3e5063d) (w 0x132430e404589ee 0x146143827c809b 0x265411980c70019 0x334050820e80d7)) (q (w 0x21bc1e9406f8212 0x1ee21184f90612 0x1eba040c2c90829 0x10940224087884a) (w 0xf5406e82ba808b 0x202c1dc83ab0cf2 0x177c0d98a36812b 0xf43c3409789ee))))))) (q (q (q (q (q (q (w 0x152c1c0403d901e 0x3060ec81d4815f 0xd8c280842b06d5 0x33642785ac8197) (w 0x1c2206ac1c10e11 0x51403240e382ce 0x3ae00c875480cb 0x1c22079c13b0a81)) (q (w 0x273c384406980d2 0xc9410a4119847a 0xec447e856f01de 0x84c14e8a40823b) (w 0x239c4f686c9056a 0x13c208fc0c90e12 0xdbc03c8559094e 0x1dac00c8765023e))) (q (q (w 0x23a44fb412f896a 0x1dbc27b84810dde 0xecc01885468273 0x1c04253830100e2) (w 0x4e407480f1151e 0x4bc3a287c30e12 0x39c25a876b0be6 0x92c08e866f0ee6)) (q (w 0x1e9408f876481cf 0x1d1425a876b0032 0x16d2073c0e70f96 0x3cc00640e991de) (w 0x19fc2ac84a71302 0x3a42c4832701ce 0x15542ac84c30032 0x39e07385ed0cfe)))) (q (q (q (w 0x1564253843b03b5 0x6403c84c706de 0x26b43aa40e98192 0x6427b80e701d2) (w 0x131c47e870f06b6 0x2abc023878481d3 0xde2078c73b11e6 0x22a4206833f0f1e)) (q (w 0x17d42c287eb078a 0xad420e8a8101e2 0x39c0828703118a 0x156406687f081e3) (w 0x17d42c282ef053a 0x239c15a8a8101d6 0x32408280f11412 0x3a438480e70b1a))) (q (q (w 0x4744d6870e819b 0x1c5407384f7019a 0x32066c53f096a 0xdfc45380e7808e) (w 0x253409d80ed155e 0x3a6066866f0e8e 0x6b4006806511a5 0x229c08d8055018a)) (q (w 0x5fc29f85270596 0x12d4066876d01d2 0x15609d87090cde 0x1db402a80d30231) (w 0x19bc06680c9096a 0x27c090405581d2 0x15603a805480cb 0x27e203ac1bd0e11))))) (q (q (q (q (w 0x1284251830702ee 0xc1c2dc409f81ba 0xcc15a80b104f6 0x15cc28880dd013e) (w 0x27e14480a68067 0xec447b85990b61 0xdb401d40a78636 0x2c626889368077)) (q (w 0xf4051c0170145 0x135429789a8819b 0x3ae016875c81d3 0x1c22078c0010e71) (w 0x241f84119898a 0x47e1248400823b 0x2ca090c5030521 0x13fc2d240b3816a))) (q (q (w 0x32e18480ca816b 0xd2a061c1510185 0x8b4384412f84de 0x5160b087088273) (w 0x1c220a4c15f0e11 0x8d4384414d844a 0x58611b870882bf 0x1c220b3c4bf0e11)) (q (w 0x12c4384416f898e 0x6f62608708832f 0x1c220e0c4b70e11 0x1dc38441d5844e) (w 0x1e603c870880ef 0x1c22036c06d0e11 0x634384416582ca 0x6460c88708831b)))) (q (q (q (w 0x1c220cac1950e11 0x5a4384416382c6 0x1ce039870882d3 0x1c220c9c1930e11) (w 0x67c0cd41bf837e 0x5c60cf81708337 0x5c20cfc28704cd 0x5c6242848903ca)) (q (w 0x11f20ecc19504f9 0x96c12e854f0b4e 0x6ac0f9852283b7 0x154452c41e5835e) (w 0x7220f9c2570562 0xda404a42258b2e 0x26b441583e5040a 0x16342128829051e))) (q (q (w 0x299c09881ac844f 0x444009825a8263 0x514532422d817e 0x1f1a0a2c07512ce) (w 0x101c213844d0bbe 0x65445d42318b1a 0x17f4249882c846b 0x20d211bc54d01ba)) (q (w 0x438240e781ce 0x1a6034821484c3 0x40e0c9810304f9 0x1cec17c850b0eb5) (w 0xfb432942678eb2 0xa7c20b8a9b1372 0x132c21c86c11096 0x1d240d8875b0b1a)))))) (q (q (q (q (q (w 0x99e3ac815304ce 0x25f2134c14b0a61 0x174427a854f100e 0x11ea137c17f111e) (w 0x12f444180490aae 0x19a4132427185fe 0x5bc2c342658782 0x3d607a821484eb)) (q (w 0x5d40e5824f0289 0x6fc03a8139029a 0x5ba0a2c1c1032a 0x12520bac33108be) (w 0x8240cd4025804a 0x94407d851f0502 0x3540ce80748337 0x4ec03c8064833b))) (q (q (w 0x7740fd881880cb 0x28ac4ba4079842e 0x30a0fdc4cb0872 0x30e3df87f1053e) (w 0xf52104c29f05c9 0xce210ac3d706ce 0x278c2688a1d08ea 0xa0e2bb82d28503)) (q (w 0x1e6c44c888b0621 0x163423588890b96 0xa2621281ce850f 0x1d520d8c5c30361) (w 0x63408f42918012 0xe6208fc2850a52 0xa160a38931073e 0xa141cf83cd154d)))) (q (q (q (w 0x10341cd4147828e 0xccc218846508c6 0x101c2d3821a850b 0x7e4087421b880a) (w 0x5600a833483f3 0x14e03a80530339 0x1d60af807701a9 0x6760878abd0229)) (q (w 0x1efc10482a11389 0x21b424142a98fe2 0x14a41668517105e 0x32158c5e7087a) (w 0x84215dc06d00e6 0x64416e808b03aa 0xc1c137408b8a3a 0x15d41f083df0abe))) (q (q (w 0x6a20c8c9e501a6 0x6a61018977042e 0x39a0eac1a30f7d 0x54403040e7914e) (w 0x152c22783ee80c3 0x9e402e80811576 0x254c2f589bf048a 0x374171817f0c3e)) (q (w 0x9e412189748407 0x299c0fa421184f6 0x8f4174424380ba 0x94e129864e84df) (w 0xcaa0f9c15303e5 0xc43e8800d00da 0xec411983bf07fe 0x166a036c33f05f6))))) (q (q (q (q (w 0x98c14e814b01c6 0xb0e063824d0c2e 0x7ec15485450e25 0x1c343c387d506ca) (w 0x1c5c2e185bf0e36 0x3e4006800f060e 0x34c1d883dd11ca 0x3e605485750ffa)) (q (w 0x1f442ce8471004d 0x3e4119806d00d6 0x18942e188e507ba 0x9e1d88575005a) (w 0x1cc0de816901a9 0x22c29482ea80db 0x22e167815f027e 0x1c32013c3f3004d))) (q (q (w 0x16742ea82b50f0e 0x4f41ee80d30b62 0x179c15381190ffa 0x9c1d8857502c2) (w 0x2261ae808881ab 0x5842f383bd054d 0x2a406a80270aea 0x1c340c88714804f)) (q (w 0x2a605483f3004e 0x1ac053800702a9 0x15d41e488e507ba 0x9e05480270762) (w 0x184412684710111 0xf743e8806b0bfe 0x15d41f9823311ca 0x9c2d180898762)))) (q (q (q (w 0x2a404481b10152 0xf02013c447005a 0xca403983510c2a 0xec418c8579065e) (w 0xb1c081408985f6 0x1efc56087f0814f 0x27e04f866c8153 0x35612c8ac304b5)) (q (w 0x2ce19f84710165 0x66a07cc197090d 0x2e2b784b50016 0x23044a082fb0165) (w 0x1f4c3fd861501a2 0x15bc25a83b10f16 0x14d2068c4030167 0x34438c41038432))) (q (q (w 0x1fec03486fa81a3 0x34420183b10782 0x117c00c876280d3 0x3407a8743047a) (w 0xf043fd80bb018a 0x1a406884030762 0x193a034c0d100aa 0x1764062c29f0542)) (q (w 0x3d611d82d881a3 0x9d209ec6c10ebd 0xebc059413f8ade 0x2ce1d8856f0c12) (w 0x263a09fc13f0e31 0x1c7410389e5083a 0x5562b784b50e2a 0x1c5a06cc0d90619))))))))) (q (q (q (q (q (q (q (q (w 0x55609f871902aa 0x108423b89270161 0x1dac4d0813c8163 0x12d43b6873f081e) (w 0x1d94207873c827b 0xc8c1fb84ac82d3 0x3d40ba40318062 0x1fec01283010062)) (q (w 0xa8c2c3800b001a 0x112c2b780b30e8a 0x2e4d081690762 0x2c05d82a510c9) (w 0x1c5c09e89a102d2 0x163442f87128017 0x1c74012c7171342 0xabc39d400b8016))) (q (q (w 0x1e5c3e587970496 0x9407540318016 0x1a40aa800b0062 0x1c643e4813f0e32) (w 0x1c64261871900aa 0x13f421588988017 0x22d40368552804b 0xc7444382c5029a)) (q (w 0x15ec0ca81c108de 0x1a652286ba8063 0x10a43bb82970391 0x2ce00d89c680db) (w 0x3d606e823d156d 0x51201cc0390225 0x4f611a82510576 0x4fe2f481430509)))) (q (q (q (w 0x186207cc46f01f1 0x4d455241558aba 0x15e09a805682d3 0x8a20bac05b0c0d) (w 0x6464ae848f040a 0x190209cc1390395 0x2e407980710f1e 0x17a414240718276)) (q (w 0x24409680e68173 0x24607682c70236 0x5b2073c0550de5 0x43a076c0dd096a) (w 0x5bc2c1871d0052 0x1c6a079c0dd01da 0x26ac38e411b881e 0x46c25a87150cde))) (q (q (w 0x1c5c079811b8e1a 0x2c387871901ce 0x57c40d81be81cf 0x374076816f00ee) (w 0x46c02a86f3047a 0x15437981350dba 0x2c387871701ce 0x1602005c7110e32)) (q (w 0x2a242334055823a 0x162438e81670e26 0x12d438a844b0bc6 0x15438940778bea) (w 0x12d438a80771412 0x1c64421871b0bea 0x11ca005c00b0e2e 0xaf202ac00d0326))))) (q (q (q (q (w 0xb8c55d4077880a 0x8f406e882b045a 0x1802073c42503c6 0x29e4236862301b6) (w 0xaf432789e30b52 0x3b620f806f089e 0x2aea079c4071475 0x46e203844f03c6)) (q (w 0x47648782550b5d 0x2a096c42503cd 0x6e2005c7190986 0x171c0f040298052) (w 0x101437a868e82cf 0x1b042658653080e 0x18ba0b6c58d053e 0x10843c381250bb2))) (q (q (w 0x165410282b70526 0x96405e881f002e 0x75c0da4125847a 0x96400b80bd0c32) (w 0x2a520b7c23d103e 0x2c4462419783a2 0x13f421385c88163 0x6c609285bc8337)) (q (w 0x6d610b88e11531 0x9c0dfc1eb0e35 0x193c4ba85b683a3 0x75e11e82bd0702) (w 0x94a0f3c8430ea1 0x62c30041eb8412 0x53409c418b8c8a 0xb1c13f82eb049e)))) (q (q (q (w 0x5362bd81950273 0xb1c09c856d04fd 0x1d1c2bd81950286 0x165c1b281c88273) (w 0x8aa0a1c2090e06 0xa64173806d01b6 0x3e439e42078b1a 0x45c12c40f98e7e)) (q (w 0x1ddc01d88f4822f 0x135c505403b8392 0x136c0b942198542 0x2a0c0d641738d9a) (w 0xea114c58d12fe 0x1c4211ac5970412 0x9c38e423b851e 0x1d24013875c8497))) (q (q (w 0x1f9c34a828c849f 0xa7c09242519292 0x9d611e8a1284a7 0x1d12125c24b0e1d) (w 0x164c08b40f181e2 0x33413b427f8542 0x33611e82b7143a 0x16344bf8a831031)) (q (w 0x43c01a811484ef 0x79e0f38748806b 0x392081c38d0205 0xd403140038006) (w 0x136c2288613022a 0x7460e8871c81cb 0xa161f988f712ad 0x111421f8089067d)))))) (q (q (q (q (q (w 0x1b0c0ec408987e6 0xc40a282c700e6 0x1ce0e080888063 0x4f41418ad10395) (w 0x1c52044c1950382 0x142c3864145850a 0x6fc0a2871a832b 0x20b40ea81f4828b)) (q (w 0x65c04f41c181ba 0x7c427b834302de 0x27e013871d047a 0x1fc405480d504a1) (w 0x95409240a9847a 0x55c0ac80a904ea 0x7c4235807d0386 0x2438e8713047a))) (q (q (w 0x654013809f0e2e 0x27e000870f028a 0x8c054c00103cd 0x4962a2875481ab) (w 0x45401a80d702e9 0x9c0754145821e 0x1c6c04f80d481d7 0x1c54039870e813f)) (q (w 0x2d411888cc80e7 0x2d647a87770fce 0xd408786270005 0x40c22884db01ca) (w 0x13fc2ef83451132 0x8242c680b50392 0x82411240038b2e 0x212c4588a1c81ab)))) (q (q (q (w 0x81c2eb81c90d26 0x16341f282990336 0x10943bb80d5017e 0x224c04e40e5851e) (w 0x25204ec4250832 0x39404e880b00ee 0x26b43bb83e501aa 0x1cc0148425051e)) (q (w 0x75a014c09f0b1a 0x28c43338113089e 0x2f441681f713be 0x6e43c080dd017e) (w 0x58c2674077847a 0x1c34044c089027a 0x1cc38a80770e3a 0x7aa014c09f0052))) (q (q (w 0x11ac4e5807d00c6 0x1ce1f1823d03e2 0x1cc03bc0090e25 0x7e405881350e2e) (w 0x193c32a86530c1e 0x8f40f882750c0a 0x1ce125825307c6 0xa03ec1bd1165)) (q (w 0x62443e400380e6 0x15f4163846b04fa 0x1c3c38687130202 0xc04ac7170012) (w 0xe04f802900e6 0xd94228803f0071 0x57450e81c9012e 0x136c265863f0c02))))) (q (q (q (q (w 0xa641a283e908ee 0x163427b870310f6 0xc05f80bd012a 0x92c04f802900e6) (w 0x31420287fe8007 0x2fc10786010672 0x1ddc1f280e701aa 0x2884147842503c6)) (q (w 0x2a9201cc58d0512 0x108c22784070446 0x8b4171820103ae 0x20b40c18185047a) (w 0x167a01fc03901ba 0xf4424c845903de 0x153c32a818709f6 0x4c12e825b0542))) (q (q (w 0x45401a86491452 0xd61048109021e 0x48a039c4070605 0xeac2c783f503c6) (w 0x278c5064095883e 0x195c1108073012a 0x195432986050c66 0x6cc0528258812f)) (q (w 0x13ec10484530436 0x1b740af895e814b 0x168c005857f0e1a 0x25c0528857053a) (w 0x82403d85270896 0xfc01a81350266 0x2e04f80290006 0x2c15084d3022d)))) (q (q (q (w 0x1534559400b813e 0x83c52581130616 0x2f405f81091452 0x113c08d83d8806b) (w 0x28d455d40b185c6 0x2fc5628871041e 0xd408382e3017a 0x278c15085ae81cb)) (q (w 0xaf407284fb012e 0x4d408382e30162 0x27c00580bf006a 0x2e014800300f6) (w 0xd621181c508b5 0x96c1e8854f030d 0x1a6c1c8801308b6 0x1944324819d1452))) (q (q (w 0x454203840500e6 0x25e01a810f01b6 0x4c1a38a7904b5 0xb544f0405b80b6) (w 0xf4424d805b1452 0x25c22c845d083e 0x4541048039006a 0xfc08780d701b6)) (q (w 0x25e03b871680b7 0x182c04b815903b5 0x1414325409780e6 0xa6c2a68643092e) (w 0x78c04b83090eea 0x82401f844f039e 0x5201fc27f00b6 0x6ec056401582b2))))))) (q (q (q (q (q (q (w 0x544f080630482 0x107c1e883cb0222 0x18b434e40158616 0x12a44d18391012a) (w 0xe424d801508aa 0x146200ac27f0412 0x11ac00a80638c36 0x4d438b803f00ee)) (q (w 0x15a00ac27f00b6 0xfe05f820f1452 0xe2c01f80730a19 0x15345598112807f) (w 0x2aec1078a4b1452 0x2fc203840500e6 0x1da02dc035017a 0x117420f89a30952))) (q (q (w 0xd401f805b08b2 0x2aea01ac0150e2e 0x1dc24d811d09aa 0xaf405e80bf0e2e) (w 0x16e0578984807f 0x1dc2358063007d 0x41c17180b100b6 0xe400a80bf006a)) (q (w 0xc04f800b0e2e 0xb438740038052 0x56011870e8017 0x52011c02d0249) (w 0x7643af40158006 0x44406980f900fa 0xad431e815d0026 0x52c2c6801d0d26)))) (q (q (q (w 0x15442688a510992 0x6e412c825d1416 0x1c32009c20904fe 0x2a24009829d029a) (w 0x1802009c1b90e2a 0x24c08880db01ae 0x195c29b8221028a 0x194c32786050952)) (q (w 0xd3c37a8a9b0ab6 0x82413f84cb0d82 0x6e403680130b1a 0x1cea009c27f0412) (w 0x763ab875d0112 0x2a2438a80b90271 0x4e0dc8013003a 0x6e411a802f0475))) (q (q (w 0xbc00e40298026 0x4e0dc80130052 0xa63c0816700fd 0x1c54018c0310e19) (w 0x4c05f80290b7e 0x149c04f8003002a 0x13441e7863e8053 0x3d440f85ab02ba)) (q (w 0x26241f585490532 0x7dc4ef81fb03ae 0x8f43c080dd105a 0x17342f48030806b) (w 0xd400e8a890e2a 0x2f405f85270052 0x27c00180150026 0x7601787108027))))) (q (q (q (q (w 0x552009c0030026 0x91c1f182b7045a 0x8f43c080dd046e 0x8b454e40298b1a) (w 0x50c44583d10a9e 0x8ac31e820f0caa 0x2b1426586930672 0x231414c83e9068a)) (q (w 0x1634381809909ee 0x7600e80290196 0x1c4454480b90e39 0x27c00a8013003a) (w 0x83c2ee40038006 0xf4c06d830e8027 0xcdc21483ab05ce 0x7611780c4802b))) (q (q (w 0xa60f581a30c41 0x31402e80590c01 0x9dc1a582df03ca 0x1c44301871302a6) (w 0xc610487170012 0x904055814305e5 0x1a24300810f061a 0xd1421084db08a2)) (q (w 0x177c02e80591132 0x2d40e4822909fe 0x66c20b820904fe 0xc601887110b1a) (w 0x287432982fd0075 0x1d2c0a982770432 0x1ddc50e81c8806b 0x1c4c20e815304ee)))) (q (q (q (w 0xfe2be81010ffa 0x72432984d5141d 0x54c13b812f143a 0x18e10c871280b7) (w 0x163401f805b0e79 0xd43888063007f 0x2f405f87170012 0x1e40b640358062)) (q (w 0x16e2c68299120a 0x132031c1c90169 0x287451584030296 0xd14500404d857a) (w 0x8a427f80591132 0x1d2c17f804d00c6 0x163414c874900b6 0x265401f871080b7))) (q (q (w 0x2f401a829900b6 0x163401880bb017e 0xd8406886c88063 0x7201ac23d0c46) (w 0x1c4a00ec1b104a6 0xfe00484dd006a 0xf8c26e80290f7d 0x1d22014c23d0c46)) (q (w 0xd4014801d0046 0xc01883e309ba 0xa2005c09f0016 0x7626e83e3003a) (w 0x1574303805d0315 0x195432787030d32 0x291410480d50ca6 0xe3a011c58d0532)))))) (q (q (q (q (q (w 0x177c215805f068a 0x8c14b81b509fe 0x163414c820900da 0x85c5298a988047) (w 0x1ffc46689e304aa 0xcfc201806d06be 0xbfc17b8913009a 0x8c05d81fd0e26)) (q (w 0x1634017829905f2 0xadc2dd40298896 0x1e040e084dd07c6 0x105c01140298052) (w 0x23fc09b40238382 0x180450580a104aa 0x181432789e30c6e 0x2fc012858d0532))) (q (q (w 0x1640094031817a 0x1b401881b509fe 0xc014800a8027 0xa1c01d4029813e) (w 0x9fc13b86af09aa 0xe411a40318412 0x1c5c0188291051e 0x70413f820900da)) (q (w 0x193c0c086008063 0x9dc10c8a1d0076 0x1d64004875502a6 0x5201ac0bd017e) (w 0xf940b9880b0d12 0x26b42128039013a 0xd200ac58d051e 0xc400a8759007e)))) (q (q (q (w 0xbfc0268012802b 0xa6429382670eaa 0x4e05d80250b1a 0x3740f085c70321) (w 0x8c05f80130f02 0x4e2c680150532 0xf64140852b148d 0x41c0868a2b05c6)) (q (w 0x20a406a806303c6 0xa3c4d68425003a 0x163414c801300de 0x2c0148015004a) (w 0x1a02005c003013e 0x31408e80bf0692 0x1e426584171516 0xa62009c90502a6))) (q (q (w 0x92a00ac2e90a96 0x2438b401d8016 0x2c09f871c8047 0x1c740a086dc8053) (w 0x13344dc81f28063 0xdc38a403582a6 0x4d4159884d035e 0x110436e833f00be)) (q (w 0xaac16785e7126a 0x1c342bb81530e22 0xd414e82a101ea 0x54c16f8a1d0e3a) (w 0x740058003013e 0x2438987170052 0x113c3c140358e2e 0x97412b8901020e))))) (q (q (q (q (w 0x2c429585ae806f 0x85c034810701ca 0x1bc01b8151002a 0x215c05280688073) (w 0x6b201dc06f002a 0x2f4086804d122e 0x1c5401c803b0176 0xdc0a58151099e)) (q (w 0x5438982ff00de 0xa401a80130e22 0xde04f8003003a 0x96c300810b0d79) (w 0xd0400782df0ce6 0x133c40b81710296 0xbfc38a84af08de 0x2544f1400f948a))) (q (q (w 0x71c03986310b52 0x152c2a7817b0caa 0x6b201cc07b002a 0x35c300891714ea) (w 0x293201dca450222 0x2b201fc339124e 0x18d43058127075a 0x69c08582e3007e)) (q (w 0xe4311825b0076 0x168c522800f00f6 0x3e03780150a4e 0x1041ec842301d9) (w 0x6ac10b891712aa 0x954083810d035e 0x1bc00780bf017a 0x3d414f80150e26)))) (q (q (q (w 0x4c00a8711006e 0xd400e800b0052 0xe379809f0006 0x16c422289070ba5) (w 0xf0c20883af0602 0x2e47b83b10fa6 0xa007c5f7028d 0x28c12c40138032)) (q (w 0x56001810504ae 0x73200ec23d01c2 0x95c00b8003020a 0xa00bc23d04b2) (w 0x2664389402980ca 0xc01480190e2a 0xc07785790e1a 0xd42408090806b))) (q (q (w 0xc077813b09b2 0x6fa01bc70f006b 0x3341044035806a 0x5201cc003020a) (w 0x5611e8787007a 0xb8c1ec8419057d 0x30c300808304e6 0x109401c848f0c9e)) (q (w 0x171413784dd1052 0x1c4a01cc029047a 0x265c38e40138026 0x145412f8a670426) (w 0x2644204829d018a 0x4ec00981530d92 0xa4137823d0006 0x4e38b80370072)))))))) (q (q (q (q (q (q (w 0x442c580190fe9 0x37c0a880c30176 0x31428a825f01a6 0xa4009826f047a) (w 0x4601b80030072 0x164415e840705e5 0xb8c4ba83ad0846 0x54094801713ca)) (q (w 0xc0828011003a 0xa411e85c504de 0x182008c0370072 0x10240d6838d048a) (w 0x41410b81ff02f2 0xa411e85c50006 0x7ec4a38ad4802b 0x54c4c88a8b0f46))) (q (q (w 0x171400980150022 0xdc01c8029047a 0xc00787168023 0x1c4a007c0110e22) (w 0xc01482f90032 0x8343868035001e 0x11ec02440038006 0xc23782ff095e)) (q (w 0x6f455887e0801f 0x38c1d882ff00d6 0x82c4d240118006 0x4e2be8249033e) (w 0x25040358907075d 0x438780030e36 0x4438740158e36 0xbdc1cd80488023)))) (q (q (q (w 0x5e00182ff037a 0x6600180c90de5 0x7612680c704c5 0xa606e812d044d) (w 0x109402282951051 0x5a2012c0dd004a 0x1d42f886dd0176 0xc07182ff037a)) (q (w 0xcb2008c0190022 0x13cc15d835300a6 0x200c2b2816b0586 0xbfc0de807d099e) (w 0x38c13680150b46 0x8c00880030a4e 0xc00e4011802e 0x275410a8a7c802f))) (q (q (w 0x1a2430083ad048a 0x1a8c462401d81ba 0x1a1c06c403580d6 0x10642a7864b04f2) (w 0xfa424e849909a6 0x1c0c27b82b70572 0x1c5201bc74d02fe 0xdc0018015006a)) (q (w 0xd612580150046 0x8c29385a3001d 0x640088035002a 0x23c1f28ad6806b) (w 0x374043882b084a 0x3c38a40378b1a 0x8c29385a3001f 0xd400880150056))))) (q (q (q (q (w 0x1e844df40398032 0xee0bf8a03003e 0x13ec101821d0421 0xf606e817f003e) (w 0xd642ff84ab03d1 0x11ec242881700ce 0x11bc36e82ff095e 0x168c16d803d0e2a)) (q (w 0x5400c80350022 0xc01185270072 0xf600185388073 0x17409b801d0c71) (w 0x13a401e8aa50222 0x3740bf861f048a 0x542d1800f003b 0x6401a80390a4e))) (q (q (w 0x142007c0110046 0x342b080470ad6 0xbdc1ff839b0416 0xc12482c705fe) (w 0x8e007870c8023 0x924105801700a9 0x8200bc00301c6 0x4c38740218006)) (q (w 0x2a7a009c0230006 0x1c7452b820b009e 0x2dc00a87151356 0xc01087170492) (w 0x14427186e6806b 0x17e410586c30a12 0x5400b82490b46 0x4c01a80210e2e)))) (q (q (q (w 0x16fc00780190046 0x4401140178006 0x82c3614017802e 0xc124875d05a2) (w 0x8c01a80170022 0x9c2007c013001e 0xc00780150b46 0xc11f40098012)) (q (w 0x460018262801f 0x31a009c00304d5 0xc06740158006 0x86001824c802f) (w 0x922011c00302b5 0xc0ef40358006 0xf600182ac8073 0xb4201fc0030a51))) (q (q (w 0xc2fd40418006 0x11e0018570808b 0x1482003c003000d 0xc2e740498006) (w 0x1460018232809b 0x185a029c0031245 0xc02740558006 0x166001851a809f)) (q (w 0x12a02dc0030bfd 0xc0b2404b8006 0x186001814880bb 0x992031c0030561) (w 0xc09840658006 0x1a6001811e80cf 0x32001c0030115 0x2542035c05107ce)))))) (q (q (q (q (q (w 0x5402d806b120e 0x32005c00b11ee 0x42026c055009a 0xf2035c01700ba) (w 0x1ac006801501f6 0x562be8035014e 0xe40b085ef05d9 0x4e02e8012807b)) (q (w 0x4a005c00b0e35 0x3ca009c00d002e 0x4845108059031e 0x107438a820508d6) (w 0x1c4c2c683e701fe 0x8403240178012 0x14400b805b001a 0x5438683b10b1a))) (q (q (w 0x154009400b8016 0x2e00587108027 0x2c00480070031 0x18ac007400b8e22) (w 0xf4160806109ce 0x1c3a007c0390bde 0x63416b400b8016 0x5e0c980fc802b)) (q (w 0x1daa007c00f0e35 0x1c413080010056 0x8425980848043 0x1c4130842501ba) (w 0x8402580f08043 0x2c1e48717001e 0x2c0148018801f 0x12c386400f801e)))) (q (q (q (w 0xd34021400f801e 0x163421286f51096 0x14cc00540218996 0xa401280188053) (w 0xda012c00b001e 0x1640f0840509fa 0x640128433084a 0x96005800f0052)) (q (w 0x84015c0090e25 0xa4007800b004a 0x3e016800b8e22 0x1c6a010c09b0015) (w 0xf24012c44b0152 0x8601087168053 0x8e302863b0045 0x2a007c00f0e1d))) (q (q (w 0x302014c00f0052 0x112c1fe80530a5e 0x163454d86f50016 0xa2c01080290996) (w 0x132c50580dd05ce 0x6400780290042 0x52005c70d0056 0x4c006803f01ee)) (q (w 0xd403582c7002e 0x11a423e400d8016 0x1340a58199110a 0xd438a80450af6) (w 0x139400583e909ea 0xac425829d0996 0x2e0108029001a 0x1f72006c0690025))))) (q (q (q (q (w 0x6c4e380230712 0x5dc1838a68801f 0xcc20e89bf07b2 0x2c38e401381ba) (w 0x7b40598506802b 0x289a00bc4cb06e2 0x5842f3811900c6 0x3a00dc717002a)) (q (w 0x26a428380e90b22 0x11ac55581ed002e 0x202007c4cb069a 0x4d402b8109000a) (w 0x5e005824a800b 0x1c5400180050db9 0xac38680dd001e 0x5c000871b0032))) (q (q (w 0x4fc388801b002a 0x153c28a4001802a 0x132c1c387b70182 0x13c00640038016) (w 0x600a80010aee 0x5fc13d888b0421 0x1c4c0e980010016 0x5fc390801f0922)) (q (w 0x1c06e84b30e2a 0x1c52002c0090002 0x8e40098543011a 0x37436e8005074a) (w 0x400385e705b6 0x1c3400c80150012 0x1d5c543803a800b 0x1cec3a480dd09be)))) (q (q (q (w 0x6400a8027000a 0x122002c7170002 0x1c5c02080470256 0x160178015000a) (w 0x240058007049d 0x6429980078002 0x90c1c489c68013 0x14265881d155a)) (q (w 0x267c25d400d8002 0x6840fa81b70352 0x85c108817d034a 0x132c001800d043a) (w 0x400280dd05c6 0x24fa006c0190016 0x11e4033850f075a 0x2ab40018179029e))) (q (q (w 0x13a447f81f503ba 0x132c06e805f043e 0xe000800b000a 0x64003800d0e21) (w 0x1e38680090056 0x16c02682690021 0x2c01a871d009e 0x24006c0050056)) (q (w 0x2c0e84007800e 0x7400180308013 0x64003844b0e1a 0xac00b8009000a) (w 0x92000c0010016 0x1c22580eb001a 0xb0002 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h108 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742139 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1154 u151 151),Z2325,Z3321⟩,⟨(R (R Z298 u69 69) u78 78),(R Z1390 u92 92),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3635⟩,⟨(R u79 Z557 79),(R u106 (R u100 Z1753 100) 106),Z2823,Z3933⟩,⟨Z946,(R u101 Z2000 101),(R (R Z3099 u108 108) u122 122),Z946⟩⟩,⟨⟨(R u65 Z63 65),(R Z1203 u32 32),Z2385,Z3415⟩,⟨Z405,Z1518,Z2641,Z3694⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1817 u97 97),Z2852,Z4018⟩,⟨Z990,(R u100 Z2054 100),(R Z3155 u117 117),Z990⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),(R u79 Z2424 79),Z3498⟩,⟨(R (R Z481 u14 14) u42 42),(R u96 (R u79 Z1582 79) 96),(R u100 Z2689 100),Z3813⟩,⟨(R u79 Z812 79),Z1905,Z2909,Z4061⟩,⟨(R Z1041 u92 92),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3225,(R Z1041 u92 92)⟩⟩,⟨⟨(R Z163 u36 36),Z1331,(R Z2482 u108 108),Z3551⟩,⟨Z532,(R u96 Z1636 96),Z2791,Z3901⟩,⟨Z921,(R u37 Z1959 37),(R u121 Z2941 121),Z4144⟩,⟨(R u85 Z1107 85),(R Z2219 u108 108),(R u96 Z3294 96),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1166 85),(R (R Z2351 u14 14) u42 42),Z3326⟩,⟨Z333,(R u21 Z1449 21),(R Z2591 u122 122),Z3645⟩,⟨Z567,Z1782,(R Z2828 u53 53),(R (R Z3943 u14 14) u78 78)⟩,⟨(R Z959 u17 17),Z2025,(R (R (R Z3104 u92 92) u108 108) u122 122),(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1216 96),Z2394,Z3427⟩,⟨(R u1 Z415 1),(R u96 Z1527 96),Z2645,Z3706⟩,⟨(R u79 Z751 79),(R (R u100 Z1865 100) u108 108),Z2862,Z4033⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1265 121),(R u79 Z2428 79),Z3506⟩,⟨Z499,(R u96 Z1586 96),Z2753,Z3818⟩,⟨(R u96 Z823 96),(R u37 Z1910 37),(R u57 Z2924 57),Z4124⟩,⟨(R u85 Z1062 85),Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1062 85)⟩⟩,⟨⟨Z175,(R Z1339 u122 122),Z2488,Z3599⟩,⟨Z541,(R u96 Z1647 96),Z2795,Z3910⟩,⟨Z925,(R u37 Z1970 37),(R (R u121 Z2945 121) u122 122),Z4150⟩,⟨(R u85 Z1111 85),(R u37 Z2278 37),(R u96 Z3300 96),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1180,(R u106 Z2361 106),Z3352⟩,⟨(R Z349 u69 69),(R u21 Z1462 21),Z2606,Z3663⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1789 u33 33) u36 36),Z2837,(R (R Z3952 u14 14) u78 78)⟩,⟨Z969,(R Z2034 u36 36),(R u57 Z3112 57),Z969⟩⟩,⟨⟨Z87,(R u96 Z1222 96),Z2411,Z3446⟩,⟨(R u65 Z437 65),(R u96 Z1541 96),Z2677,Z3750⟩,⟨(R u79 Z775 79),(R (R u100 Z1870 100) u108 108),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4043⟩,⟨Z1018,(R u121 (R u106 Z2093 106) 121),Z3187,Z1018⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1277 121),Z2444,Z3522⟩,⟨(R Z506 u78 78),(R u79 Z1591 79),Z2767,Z3824⟩,⟨Z897,(R u101 Z1933 101),(R u57 Z2928 57),Z4131⟩,⟨(R u21 Z1078 21),Z2188,Z3258,(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z182 100),Z1355,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3608⟩,⟨Z546,(R u96 Z1656 96),(R Z2802 u117 117),Z3917⟩,⟨(R Z930 u81 81),(R Z1983 u167 167),(R u121 Z3029 121),Z4164⟩,⟨(R u21 Z1131 21),(R u37 Z2287 37),(R u96 Z3306 96),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1192,(R u106 Z2372 106),Z3376⟩,⟨Z401,(R u85 Z1493 85),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3670⟩,⟨(R Z613 u108 108),(R u100 Z1799 100),Z2842,(R (R Z3958 u14 14) u78 78)⟩,⟨Z982,Z2045,(R u121 Z3137 121),Z982⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1228 96),Z2416,Z3471⟩,⟨Z455,Z1571,(R u100 Z2685 100),Z3773⟩,⟨(R u79 Z808 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2898,Z4055⟩,⟨(R Z1037 u92 92),(R u121 Z2109 121),(R Z3207 u122 122),(R Z1037 u92 92)⟩⟩,⟨⟨Z149,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3546⟩,⟨Z520,Z1597,(R Z2776 u53 53),Z3868⟩,⟨Z903,(R u101 Z1939 101),(R u121 Z2937 121),Z4137⟩,⟨(R u21 Z1085 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3262,(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z187 100),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2551,Z3612⟩,⟨(R u79 Z551 79),(R (R (R Z1734 u33 33) u36 36) u42 42),Z2812,Z3924⟩,⟨Z941,(R u101 Z1988 101),(R u121 Z3039 121),Z941⟩,⟨(R u21 Z1141 21),(R u101 Z2310 101),Z3311,(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1156 85),Z2329,Z3322⟩,⟨(R (R Z321 u5 5) u15 15),(R Z1391 u92 92),Z2579,Z3637⟩,⟨Z558,(R u106 Z1755 106),Z2824,Z3936⟩,⟨Z954,Z2011,(R (R Z3100 u92 92) u122 122),Z954⟩⟩,⟨⟨(R u65 Z64 65),(R Z1206 u32 32),Z2387,Z3417⟩,⟨(R u1 Z408 1),(R (R Z1521 u14 14) u32 32),Z2642,Z3697⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z1850 100),(R Z2855 u117 117),Z4024⟩,⟨Z992,(R u100 Z2055 100),Z3158,Z992⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1248 57),Z2425,Z3500⟩,⟨(R (R Z484 u14 14) u42 42),(R u96 Z1583 96),(R u100 Z2690 100),Z3814⟩,⟨(R u96 (R u79 Z813 79) 96),(R u37 Z1906 37),Z2910,Z4062⟩,⟨(R u21 Z1046 21),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3226,(R u21 Z1046 21)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z1336 u92 92) u122 122),(R Z2484 u108 108),Z3553⟩,⟨(R Z533 u15 15),(R u96 Z1640 96),Z2792,Z3902⟩,⟨Z922,(R u37 Z1960 37),(R u121 Z2942 121),Z4145⟩,⟨(R u85 Z1108 85),(R Z2220 u108 108),Z3296,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1167 85),(R (R Z2354 u14 14) u42 42),Z3327⟩,⟨(R u79 Z334 79),(R u21 Z1452 21),(R Z2592 u122 122),Z3649⟩,⟨Z570,Z1785,(R Z2829 u53 53),(R (R Z3944 u14 14) u78 78)⟩,⟨(R Z962 u17 17),Z2026,Z3105,(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1217 96),Z2399,Z3428⟩,⟨(R u1 Z421 1),(R u96 Z1530 96),Z2646,Z3742⟩,⟨(R u79 Z757 79),(R (R u100 Z1866 100) u108 108),Z2863,Z4034⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u57 Z2076 57),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1268 121),Z2435,Z3517⟩,⟨(R u106 Z500 106),(R u96 (R u79 Z1587 79) 96),Z2764,Z3820⟩,⟨Z883,(R u37 Z1911 37),(R u57 Z2925 57),Z4125⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2181,(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z1340 u92 92) u122 122),(R u57 Z2490 57),Z3601⟩,⟨(R u79 Z543 79),(R u96 (R Z1653 u92 92) 96),Z2796,Z3911⟩,⟨Z927,(R u37 Z1971 37),(R u121 Z3026 121),Z4152⟩,⟨(R u85 Z1112 85),(R u37 Z2281 37),Z3302,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,(R u106 Z2366 106),Z3353⟩,⟨Z370,(R Z1470 u157 157),Z2610,Z3665⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u100 Z1796 100),Z2839,(R (R Z3953 u14 14) u78 78)⟩,⟨Z970,(R u100 Z2042 100),(R u57 Z3117 57),Z970⟩⟩,⟨⟨Z88,(R u96 Z1223 96),(R u79 Z2412 79),Z3447⟩,⟨(R u65 Z440 65),Z1544,(R u100 Z2679 100),Z3752⟩,⟨Z777,(R u37 Z1873 37),(R (R Z2882 u52 52) u184 184),Z4046⟩,⟨Z1027,(R u121 (R u106 Z2096 106) 121),Z3204,Z1027⟩⟩,⟨⟨(R u65 Z130 65),Z1288,Z2450,Z3524⟩,⟨Z512,Z1592,Z2768,Z3825⟩,⟨Z898,(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4132⟩,⟨(R u21 Z1080 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3259,(R u21 Z1080 21)⟩⟩,⟨⟨(R u100 Z183 100),Z1358,Z2541,Z3609⟩,⟨Z547,(R u96 (R Z1657 u92 92) 96),(R Z2803 u117 117),(R (R Z3918 u14 14) u78 78)⟩,⟨(R Z932 u81 81),(R u101 Z1985 101),(R u121 Z3036 121),Z4167⟩,⟨(R u21 Z1132 21),(R u37 Z2290 37),(R u96 Z3308 96),(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1194,(R Z2379 u78 78),Z3382⟩,⟨Z402,Z1496,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3689⟩,⟨(R (R Z614 u92 92) u108 108),(R u100 Z1800 100),Z2849,(R (R Z3959 u14 14) u78 78)⟩,⟨(R Z985 u81 81),(R u100 Z2048 100),(R u121 Z3138 121),(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z99 1),Z1235,(R u79 Z2417 79),Z3488⟩,⟨Z459,(R (R Z1574 u15 15) u32 32),Z2686,Z3774⟩,⟨(R u96 (R u79 Z809 79) 96),(R u101 Z1889 101),Z2899,Z4056⟩,⟨Z1038,(R u106 Z2150 106),(R Z3209 u122 122),Z1038⟩⟩,⟨⟨Z152,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3547⟩,⟨Z521,(R u79 Z1598 79),(R Z2777 u53 53),Z3895⟩,⟨(R Z904 u17 17),(R u101 Z1940 101),(R u121 Z2938 121),Z4139⟩,⟨(R u85 Z1103 85),(R (R Z2196 u59 59) u171 171),Z3263,(R u85 Z1103 85)⟩⟩,⟨⟨Z188,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3613⟩,⟨Z554,(R u106 (R u100 Z1749 100) 106),Z2813,Z3930⟩,⟨Z943,(R u101 Z1995 101),(R u121 Z3040 121),Z943⟩,⟨(R u21 Z1142 21),(R u101 Z2311 101),Z3317,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1157 85),Z2332,Z3323⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1392 u92 92),(R Z2588 u122 122),Z3641⟩,⟨Z565,(R u106 Z1758 106),Z2825,Z3938⟩,⟨Z956,Z2019,(R (R (R Z3101 u92 92) u108 108) u122 122),Z956⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1213 96),Z2388,Z3424⟩,⟨(R u1 Z411 1),(R (R Z1524 u14 14) u32 32),Z2643,Z3699⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1854 100),(R Z2856 u117 117),Z4030⟩,⟨Z995,(R u100 Z2056 100),Z3166,Z995⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1251 57),(R u79 Z2426 79),Z3501⟩,⟨(R u106 Z489 106),(R u96 Z1584 96),(R u100 Z2692 100),Z3816⟩,⟨(R u96 Z820 96),(R u37 Z1907 37),Z2911,Z4063⟩,⟨(R u21 Z1050 21),(R (R u106 Z2168 106) u122 122),Z3227,(R u21 Z1050 21)⟩⟩,⟨⟨Z172,(R (R Z1337 u92 92) u122 122),(R Z2486 u108 108),Z3557⟩,⟨(R Z538 u15 15),(R u96 Z1641 96),Z2793,Z3908⟩,⟨Z923,(R u37 Z1961 37),(R u121 Z2943 121),Z4146⟩,⟨(R u85 Z1109 85),(R Z2221 u108 108),(R u96 Z3297 96),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1170 85),(R u106 Z2356 106),Z3328⟩,⟨(R u79 Z335 79),(R u21 Z1456 21),(R Z2593 u122 122),Z3651⟩,⟨Z576,(R (R Z1787 u33 33) u36 36),(R Z2830 u53 53),(R (R Z3945 u14 14) u78 78)⟩,⟨Z967,Z2031,(R u57 Z3106 57),Z967⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1219 96),(R Z2408 u15 15),Z3443⟩,⟨(R Z429 u137 137),(R u96 Z1537 96),Z2674,Z3746⟩,⟨(R u79 Z771 79),(R u100 Z1867 100),Z2869,Z4040⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u57 Z2080 57),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1271 121),Z2437,Z3519⟩,⟨(R u106 Z501 106),(R u96 Z1588 96),Z2765,Z3821⟩,⟨Z894,(R u37 Z1913 37),(R u57 Z2926 57),Z4126⟩,⟨Z1076,Z2183,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1076⟩⟩,⟨⟨(R u100 Z177 100),Z1341,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3602⟩,⟨(R u79 Z544 79),(R u96 (R Z1654 u92 92) 96),Z2797,Z3914⟩,⟨Z928,(R u37 Z1972 37),(R u121 Z3027 121),Z4153⟩,⟨Z1129,(R u37 Z2284 37),(R u96 Z3303 96),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1188,(R u106 Z2367 106),Z3372⟩,⟨(R Z375 u136 136),(R u85 Z1482 85),Z2613,Z3666⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u100 Z1797 100),Z2840,(R (R Z3954 u14 14) u78 78)⟩,⟨Z971,(R u100 Z2043 100),(R u57 Z3118 57),Z971⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1225 96),Z2413,Z3449⟩,⟨(R u65 Z441 65),Z1553,(R u100 Z2681 100),Z3754⟩,⟨Z795,(R u37 Z1875 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4048⟩,⟨Z1031,(R u121 (R u106 Z2100 106) 121),(R Z3205 u122 122),Z1031⟩⟩,⟨⟨Z141,Z1305,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3525⟩,⟨Z515,(R u79 Z1595 79),Z2770,Z3854⟩,⟨Z899,(R u101 Z1936 101),(R u121 Z2935 121),Z4133⟩,⟨(R u21 Z1081 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3260,(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z185 100),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2547,Z3610⟩,⟨Z548,(R u96 (R Z1658 u92 92) 96),Z2806,Z3922⟩,⟨(R Z934 u81 81),(R u101 Z1986 101),(R u121 Z3037 121),(R Z934 u81 81)⟩,⟨(R u21 Z1133 21),(R Z2299 u173 173),(R u96 Z3309 96),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1195,Z2382,Z3384⟩,⟨Z403,Z1500,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3690⟩,⟨(R (R Z615 u92 92) u108 108),(R u100 Z1801 100),Z2850,(R (R Z3960 u14 14) u78 78)⟩,⟨(R Z988 u81 81),(R u100 Z2049 100),(R u121 Z3143 121),(R Z988 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1239 57),(R u79 Z2418 79),Z3491⟩,⟨Z462,(R (R Z1577 u15 15) u32 32),(R u100 Z2687 100),Z3810⟩,⟨(R u79 Z810 79),(R u101 Z1895 101),Z2901,Z4057⟩,⟨(R Z1039 u92 92),(R u106 Z2161 106),(R Z3210 u122 122),(R Z1039 u92 92)⟩⟩,⟨⟨Z155,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3548⟩,⟨Z522,(R u79 Z1599 79),(R Z2778 u53 53),(R (R Z3896 u14 14) u78 78)⟩,⟨(R Z906 u17 17),Z1957,(R u121 Z2939 121),Z4140⟩,⟨(R u85 Z1105 85),(R Z2217 u108 108),Z3291,(R u85 Z1105 85)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R Z1388 u92 92),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3632⟩,⟨(R u79 Z555 79),(R u100 Z1750 100),Z2814,Z3931⟩,⟨Z944,(R u101 Z1996 101),(R u121 Z3041 121),Z944⟩,⟨(R u21 Z1143 21),(R u101 Z2316 101),Z3318,(R u21 Z1143 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1159 85),Z2343,Z3325⟩,⟨(R u79 Z331 79),Z1393,(R Z2589 u122 122),Z3644⟩,⟨Z566,Z1765,(R Z2827 u53 53),Z3939⟩,⟨(R Z957 u17 17),Z2020,(R (R (R Z3102 u92 92) u108 108) u122 122),(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z66 65),Z1214,Z2390,Z3425⟩,⟨(R u1 Z414 1),(R (R Z1526 u14 14) u32 32),Z2644,Z3703⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1860 100),Z2859,Z4032⟩,⟨Z1001,Z2061,Z3178,Z1001⟩⟩,⟨⟨(R u65 Z117 65),(R Z1256 u17 17),(R u79 Z2427 79),Z3505⟩,⟨(R u106 Z495 106),(R u96 (R u79 Z1585 79) 96),(R u100 Z2693 100),Z3817⟩,⟨(R u96 Z822 96),(R u37 Z1908 37),(R u57 Z2923 57),Z4064⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3231,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1338 u92 92) u122 122),(R Z2487 u108 108),Z3598⟩,⟨(R u79 Z539 79),(R u96 Z1646 96),Z2794,Z3909⟩,⟨Z924,(R u37 Z1969 37),(R u121 Z2944 121),Z4147⟩,⟨(R u85 Z1110 85),Z2222,(R u96 Z3299 96),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1171 85),Z2358,Z3351⟩,⟨Z336,(R u21 Z1458 21),Z2594,Z3661⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1788 u33 33) u36 36),(R Z2832 u53 53),(R (R Z3951 u14 14) u78 78)⟩,⟨Z968,(R Z2033 u36 36),(R u57 Z3111 57),Z968⟩⟩,⟨⟨(R u65 Z71 65),Z1221,Z2409,Z3445⟩,⟨(R u65 Z434 65),(R u96 Z1539 96),(R u100 Z2676 100),Z3747⟩,⟨(R u79 Z772 79),(R (R u100 Z1868 100) u108 108),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4041⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R Z2086 u33 33) u42 42),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1274 121),Z2439,Z3521⟩,⟨(R u106 Z505 106),(R u96 (R u79 Z1589 79) 96),Z2766,Z3823⟩,⟨Z896,(R u37 Z1914 37),(R u57 Z2927 57),Z4129⟩,⟨(R u21 Z1077 21),Z2185,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1077 21)⟩⟩,⟨⟨(R u100 Z180 100),Z1353,(R u121 Z2516 121),Z3604⟩,⟨(R u79 Z545 79),(R u96 (R Z1655 u92 92) 96),Z2798,Z3916⟩,⟨Z929,(R u37 Z1974 37),(R u121 Z3028 121),Z4163⟩,⟨(R u21 Z1130 21),(R u37 Z2285 37),(R u96 Z3305 96),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1189,Z2369,Z3373⟩,⟨Z399,(R u85 Z1490 85),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3668⟩,⟨(R Z612 u92 92),(R u100 Z1798 100),Z2841,(R (R Z3957 u14 14) u78 78)⟩,⟨Z980,(R u100 Z2044 100),(R u121 Z3132 121),Z980⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1226 96),(R u79 Z2415 79),Z3469⟩,⟨(R u65 Z447 65),Z1566,(R u100 Z2683 100),Z3756⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u37 Z1879 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4049⟩,⟨(R Z1036 u92 92),(R u121 Z2102 121),(R Z3206 u122 122),(R Z1036 u92 92)⟩⟩,⟨⟨Z146,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2457 u44 44) u176 176),Z3545⟩,⟨Z516,(R u79 Z1596 79),Z2771,Z3866⟩,⟨Z901,(R u101 Z1937 101),(R u121 Z2936 121),Z4134⟩,⟨(R u21 Z1083 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3261,(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2548,Z3611⟩,⟨(R u79 Z550 79),Z1712,Z2811,Z3923⟩,⟨Z936,(R u101 Z1987 101),(R u121 Z3038 121),Z936⟩,⟨(R u21 Z1140 21),(R u101 Z2304 101),(R u96 Z3310 96),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1201,Z2383,Z3412⟩,⟨Z404,Z1507,Z2630,Z3692⟩,⟨(R (R Z616 u92 92) u108 108),Z1811,Z2851,Z4017⟩,⟨Z989,Z2051,(R u121 Z3144 121),Z989⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),(R u79 Z2421 79),Z3495⟩,⟨Z473,(R u96 Z1580 96),Z2688,Z3811⟩,⟨(R u96 (R u79 Z811 79) 96),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2907,Z4058⟩,⟨(R Z1040 u92 92),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3211,(R Z1040 u92 92)⟩⟩,⟨⟨Z158,Z1322,Z2465,Z3550⟩,⟨Z528,(R u96 Z1634 96),Z2790,Z3900⟩,⟨Z920,Z1958,(R u121 Z2940 121),Z4141⟩,⟨(R u85 Z1106 85),(R Z2218 u108 108),Z3292,(R u85 Z1106 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z1389 u92 92),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3633⟩,⟨(R u79 Z556 79),(R u106 (R u100 Z1752 100) 106),Z2815,Z3932⟩,⟨Z945,(R u101 Z1998 101),Z3052,Z945⟩,⟨(R u21 Z1144 21),(R u101 Z2317 101),Z3319,(R u21 Z1144 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
