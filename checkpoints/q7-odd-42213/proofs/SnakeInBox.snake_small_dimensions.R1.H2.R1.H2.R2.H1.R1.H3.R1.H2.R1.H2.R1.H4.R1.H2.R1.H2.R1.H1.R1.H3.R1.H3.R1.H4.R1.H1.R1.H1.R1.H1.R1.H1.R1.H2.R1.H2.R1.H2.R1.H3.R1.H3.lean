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
private def s2742652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550545711156) (lf 57349) (lf 57349)) (lf 4094009381) (lf 1761491) (lf 140754200477928)) (node (node (lf 6198790635083801870468) (lf 16108052592) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 32988906012708) (lf 69825498701911) (lf 3227907)) (node (lf 14429642887) (lf 1548449) (lf 9076870068535266394310) (lf 3293515)) (node (lf 1859747) (lf 1679437) (lf 110620845065368920025317422) (lf 139648178307096))) (node (node (node (lf 1409359877) (lf 15033172035) (lf 1409359877) (lf 1409359877)) (lf 7449485359) (lf 51682885648454) (lf 68726792364093)) (node (lf 7674638247921714299016) (lf 1384601) (lf 14967070935) (lf 3326231)) (node (lf 1269787) (lf 1459208065340948484) (lf 16712016101) (lf 3309923)) (node (lf 125905692565637) (lf 8707854109071898083468) (lf 62129856946257) (lf 16912449564))) (node (node (node (lf 1105927) (lf 17046683715) (lf 1105927) (lf 1105927)) (lf 62125695688745) (lf 6376087635) (lf 69827176546366)) (node (lf 7748434236364146507923) (lf 68723570860085) (lf 141302345474257) (lf 3260715)) (node (lf 14966595735) (lf 15503909063) (lf 68727060930661) (lf 10939924496)) (node (lf 8486322024707362447522) (lf 16040714439) (lf 9445818464107209818288) (lf 15436374118))) (node (node (node (lf 7305658333200028598407) (lf 136354475212896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16174686377) (lf 68725987057693) (lf 141304358904033)) (node (lf 1237015) (lf 1564859) (lf 59380406698020) (lf 3326271)) (node (lf 10805780625) (lf 127557309071496) (lf 139104127590605) (lf 10200834072)) (node (lf 483373) (lf 132506252353743) (lf 2056371) (lf 15771959336)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362787926) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686285) (lf 14430134419) (lf 8389615675)) (node (node (lf 1216014781417381894) (lf 16913358972) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 12148056213) (lf 12913153249393756520526) (lf 3326211)) (node (lf 1253401) (lf 2105505) (lf 9076870068535266164902) (lf 3244369)) (node (lf 29139809902597) (lf 5436448781) (lf 132507192058031) (lf 12080021532))) (node (node (node (lf 4630683653) (lf 15435874371) (lf 4630683653) (lf 4630683653)) (lf 4058562945784431820814) (lf 423386199232135190) (lf 68726725247036)) (node (lf 1204243) (lf 1531963) (lf 17114587351) (lf 3195173)) (node (lf 14698111123) (lf 1613957) (lf 16712016041) (lf 3342701)) (node (lf 8412526037914533249156) (lf 7449747535) (lf 62129789829200) (lf 12080021539))) (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 11215841098488869093392) (lf 14832853203) (lf 9445881521099734106302)) (node (lf 29139004465171) (lf 68723570810909) (lf 9445746397716005126304) (lf 3309873)) (node (lf 999887088542466190) (lf 118211393151111) (lf 68727060930605) (lf 9664225296)) (node (lf 26940786663461) (lf 16040714383) (lf 1007699) (lf 16644333688))) (node (node (node (lf 22541666164741) (lf 15301697636) (lf 22541666164741) (lf 22541666164741)) (lf 3959857203) (lf 15101305051) (lf 17249050873)) (node (lf 1252047976952643590) (lf 17114325175) (lf 1062977070778040516) (lf 3227973)) (node (lf 15100813457) (lf 745539) (lf 9298240007368015970476) (lf 12215058456)) (node (lf 1433773) (lf 16174948557) (lf 1126035161941164210) (lf 139649252048936)))) (node (node (node (node (lf 1597573) (lf 1491051) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 14765670596) (lf 16980599003)) (node (node (lf 13892722831) (lf 138554572243056) (lf 13892722831) (lf 13892722831)) (lf 9076653868811560468630) (lf 15101321435) (lf 3195149)) (node (lf 18143619751945) (lf 581699) (lf 15638257893) (lf 3178845)) (node (lf 55528894275589) (lf 14027432133) (lf 140203773452495) (lf 14362001436))) (node (node (node (lf 11074084997) (lf 1597547) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 1108007568553951382) (lf 1153060609606910172)) (node (lf 3025491222364862709779) (lf 8254890043) (lf 53332690051153) (lf 3211559)) (node (lf 33537319477269) (lf 1630279) (lf 909419) (lf 3285391)) (node (lf 10846892702916925472774) (lf 7449862223) (lf 62129655382064) (lf 548899))) (node (node (node (lf 10134560903) (lf 136353804124246) (lf 10134560903) (lf 10134560903)) (lf 11879702673) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 29139004465157) (lf 16980091067) (lf 6913040483) (lf 3309875)) (node (lf 999903581216882830) (lf 15638077639) (lf 110016824881924623630434348) (lf 125353990062096)) (node (lf 26391030841380) (lf 62128917192781) (lf 679987) (lf 12215189544))) (node (node (node (lf 10268778631) (lf 138553766936676) (lf 10268778631) (lf 10268778631)) (lf 12148170899) (lf 16980386013) (lf 141303956250849)) (node (lf 12282175639) (lf 12819325111) (lf 1062977070777794724) (lf 3211591)) (node (lf 15100813457) (lf 1794253) (lf 62129856897103) (lf 123155503644696)) (node (lf 1433763) (lf 16175079633) (lf 16712130743) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 16912924796) (lf 1335443) (lf 1335443)) (lf 8707709976289488437388) (lf 14765555860) (lf 9372081034554964132026)) (node (node (lf 1187857) (lf 139654889193596) (lf 1187857) (lf 1187857)) (lf 2039991) (lf 140202833862863) (lf 3277077)) (node (lf 17593863929864) (lf 1630403) (lf 16712016103) (lf 3211615)) (node (lf 95119098552453) (lf 15906480325) (lf 8855513644349823500462) (lf 876572))) (node (node (node (lf 11074183301) (lf 16643981379) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 1794139) (lf 1153060608667254972)) (node (lf 14161191059) (lf 4501284810151336230938) (lf 53332622934096) (lf 3326247)) (node (lf 3394345040695296950284) (lf 12027736546106338197510) (lf 1958123) (lf 3187075)) (node (lf 127004935774343) (lf 14966989007) (lf 132507057660081) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 126458870415456) (lf 13355835527) (lf 13355835527)) (lf 132503030833321) (lf 53332555816989) (lf 17249067261)) (node (lf 10268876933) (lf 1564735) (lf 1876069) (lf 3162431)) (node (lf 53328528777233) (lf 114362498449544) (lf 132507057823917) (lf 136349106503696)) (node (lf 97318121808009) (lf 12396716465226540220432) (lf 2023635) (lf 123156577386536))) (node (node (node (lf 11342520453) (lf 136354877866086) (lf 11342520453) (lf 11342520453)) (lf 6863008549520194945170) (lf 1826911) (lf 9482770506747171700960)) (node (lf 12282159251) (lf 17114325167) (lf 60480052543526) (lf 3162443)) (node (lf 811043) (lf 1925327) (lf 62129856700463) (lf 15771828248)) (node (lf 1417261) (lf 8855446076609906966672) (lf 16577781975) (lf 12080472116))))) (node (node (node (node (node (lf 155653) (lf 139650057355316) (lf 155653) (lf 155653)) (lf 7315234853) (lf 1794259) (lf 2056315)) (node (node (lf 1155085) (lf 16643981419) (lf 1155085) (lf 1155085)) (lf 32988906012692) (lf 69825498701903) (lf 3252619)) (node (lf 14429905047) (lf 2105533) (lf 9076870068535266394278) (lf 3342667)) (node (lf 1351717) (lf 5436448837) (lf 110621361574202983892762670) (lf 286748))) (node (node (node (lf 2483101701) (lf 15033983072) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 51682885648406) (lf 68727664902236)) (node (lf 7674638256168252850316) (lf 2039977) (lf 17114587355) (lf 3277083)) (node (lf 50029725442067) (lf 1679557) (lf 15638241449) (lf 3342691)) (node (lf 125906229436549) (lf 1695823) (lf 62129856946225) (lf 17046683676))) (node (node (node (lf 1543577607) (lf 17047249022) (lf 1543577607) (lf 1543577607)) (lf 62125695688721) (lf 6376087579) (lf 69827176415294)) (node (lf 1220629) (lf 68723570860061) (lf 1153045214564942032) (lf 3309867)) (node (lf 10403111055) (lf 14430036103) (lf 62129722662989) (lf 92368640737296)) (node (lf 8486285992611741450374) (lf 13893165199) (lf 9445818464106941382832) (lf 1335403))) (node (node (node (lf 1122313) (lf 138553498501216) (lf 1122313) (lf 1122313)) (lf 16174686353) (lf 68725718491165) (lf 17249067249)) (node (lf 47830433718291) (lf 17114325179) (lf 55531914428452) (lf 3350935)) (node (lf 1319065) (lf 647245) (lf 139104127590573) (lf 10939990040)) (node (lf 385059) (lf 123709085573265) (lf 1859795) (lf 131952670539816)))) (node (node (node (node (lf 1106053) (lf 15033876576) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 14698569875) (lf 8523833435)) (node (node (lf 9731956871) (lf 17046683755) (lf 9731956871) (lf 9731956871)) (lf 846776247694688404) (lf 12913288357382577635406) (lf 3350935)) (node (lf 18143619768341) (lf 1153025970829394080) (lf 9076870067985174806694) (lf 3260753)) (node (lf 55528894308389) (lf 6241755205) (lf 140203907735759) (lf 1490972))) (node (node (node (lf 4630814725) (lf 15436636262) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 118211661586583) (lf 141304224768221)) (node (lf 1543675923) (lf 4228358203) (lf 17114587343) (lf 3227941)) (node (lf 119859250946194) (lf 15369543813) (lf 9150666052579048063144) (lf 3162479)) (node (lf 1368103) (lf 6375989319) (lf 62129789829168) (lf 12080930868))) (node (node (node (lf 4764917767) (lf 14362173526) (lf 4764917767) (lf 4764917767)) (lf 11216124826914795126800) (lf 16846135515) (lf 9445881521099733975230)) (node (lf 15944596496389) (lf 68723570745373) (lf 1153045214564843680) (lf 3326257)) (node (lf 999903581619568790) (lf 127008023044231) (lf 68726792429645) (lf 13087408144)) (node (lf 22542605918217) (lf 8781650092566125265038) (lf 1007667) (lf 16912769148))) (node (node (node (lf 22541666230281) (lf 15772450916) (lf 22541666230281) (lf 22541666230281)) (lf 3557187603) (lf 139103322218715) (lf 141304224686305)) (node (lf 10268893331) (lf 1564847) (lf 1062977070778040484) (lf 3293509)) (node (lf 1843361) (lf 12175328519692063703106) (lf 9298226494919463764140) (lf 10201096216)) (node (lf 1417379) (lf 14027432081) (lf 17114800375) (lf 12215287860)))) (node (node (node (node (lf 1204359) (lf 1925302) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 14765670548) (lf 16980598971)) (node (node (lf 113811198713999) (lf 139654083887216) (lf 113811198713999) (lf 113811198713999)) (lf 1499317) (lf 123710025162959) (lf 3326221)) (node (lf 17593863946260) (lf 680003) (lf 128108608659625) (lf 3277149)) (node (lf 88253503491431971867082756) (lf 14832771277) (lf 140203773452463) (lf 15033171996))) (node (node (node (lf 13221568645) (lf 1925315) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 1108003719927611542) (lf 1153060609606910140)) (node (lf 10134659219) (lf 4228341811) (lf 53332690051105) (lf 3227943)) (node (lf 51129505521685) (lf 56630687948871) (lf 876643) (lf 3309935)) (node (lf 10847144907794593103878) (lf 7449731087) (lf 132507192107241) (lf 1335363))) (node (node (node (lf 11208302727) (lf 138552827412566) (lf 11208302727) (lf 11208302727)) (lf 16174686383) (lf 9224371956933029675162) (lf 141304359002361)) (node (lf 10182836931262867980292) (lf 12685058221) (lf 106993846205060452603936802) (lf 3178813)) (node (lf 1318945) (lf 14027382921) (lf 110016824868412175078228012) (lf 126453501706256)) (node (lf 22542538801160) (lf 53331750395921) (lf 67076786634802) (lf 11274838056))) (node (node (node (lf 11342520455) (lf 139653278580836) (lf 11342520455) (lf 11342520455)) (lf 12550856883) (lf 139103322218701) (lf 17249018097)) (node (lf 14429659287) (lf 17114325179) (lf 1892455) (lf 3227975)) (node (lf 303139) (lf 1925325) (lf 62129856897071) (lf 125354526933016)) (node (lf 1532079) (lf 15101206673) (lf 17114783975) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 17047142526) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 1761367) (lf 2072701)) (node (lf 44532435656713) (lf 1482921) (lf 15101321423) (lf 3326229)) (node (lf 10268893333) (lf 1728707) (lf 15638257833) (lf 3277151)) (node (lf 125905692598437) (lf 15906611405) (lf 9372026984762365821102) (lf 1925148))) (node (node (node (lf 13221666949) (lf 16644595832) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 6376104027) (lf 2089087)) (node (lf 10403111059) (lf 12819341499) (lf 53332622934048) (lf 3162411)) (node (lf 3394471143134332141588) (lf 14430101703) (lf 1925347) (lf 3219847)) (node (lf 127005875364007) (lf 16040730831) (lf 9445818464107210014928) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 15033262176) (lf 11208417415) (lf 11208417415)) (lf 11879686289) (lf 68725718605853) (lf 141304358969585)) (node (lf 12147957909) (lf 174826577149998) (lf 59930162520101) (lf 3211583)) (node (lf 53328528744465) (lf 1044949476048404616) (lf 139104396091597) (lf 138548129792016)) (node (lf 11342749833) (lf 15101206735) (lf 2023603) (lf 125355600674856))) (node (node (node (lf 10268844169) (lf 138553901154406) (lf 10268844169) (lf 10268844169)) (lf 1482805) (lf 53332690034775) (lf 3162371)) (node (lf 14429642899) (lf 1564849) (lf 56631426072614) (lf 3195211)) (node (lf 1351843) (lf 1794243) (lf 69826438291535) (lf 131951596797976)) (node (lf 3288703013) (lf 1728595) (lf 16577781943) (lf 15772057652))))) (node (node (node (node (node (lf 286725) (lf 1491011) (lf 286725) (lf 286725)) (lf 7315365933) (lf 1728659) (lf 8523849851)) (node (node (lf 9887797121270329483268) (lf 16644923512) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 29140413874196) (lf 69825364451415) (lf 3260675)) (node (lf 118209782145159) (lf 12685025441) (lf 8781695141208057757862) (lf 3178833)) (node (lf 29140078370853) (lf 6241787981) (lf 140203907735783) (lf 1335324))) (node (node (node (lf 4630585349) (lf 15301640259) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 47834259308566) (lf 68727664902204)) (node (lf 7674638256168252850312) (lf 2039961) (lf 140202699579599) (lf 3326235)) (node (lf 1270046982634954770) (lf 15369609413) (lf 16712081641) (lf 3178861)) (node (lf 6641602578041397330052) (lf 5436465223) (lf 62129856716849) (lf 11274616867))) (node (node (node (lf 2617319431) (lf 123159664394326) (lf 2617319431) (lf 2617319431)) (lf 62125695672361) (lf 4501428942933745877018) (lf 69826371108926)) (node (lf 15944596496403) (lf 33538661785629) (lf 1013431976714698912) (lf 3326251)) (node (lf 14966546575) (lf 15503777927) (lf 62129722662957) (lf 98965710602256)) (node (lf 8486322024707295297670) (lf 16040845519) (lf 9445818463007429755056) (lf 1925283))) (node (node (node (lf 22541666164743) (lf 139653010145376) (lf 22541666164743) (lf 22541666164743)) (lf 8855234388183685070992) (lf 12839366271999406604316) (lf 17249067233)) (node (lf 47830433718279) (lf 12819292335) (lf 59380406452260) (lf 3178821)) (node (lf 15100813465) (lf 745549) (lf 130307497500845) (lf 92369177608216)) (node (lf 483375) (lf 132505178595473) (lf 1859763) (lf 136350717116456)))) (node (node (node (node (lf 1204357) (lf 15302312036) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 14832787605) (lf 8523833403)) (node (node (lf 113809185431687) (lf 17047576702) (lf 113809185431687) (lf 113809185431687)) (lf 12282290327) (lf 123710025195735) (lf 3178761)) (node (lf 13745439023113) (lf 1597507) (lf 132506789404901) (lf 3293521)) (node (lf 55528088969221) (lf 7315497029) (lf 140203907735727) (lf 548892))) (node (node (node (lf 9463472261) (lf 876611) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 1108007568553951430) (lf 141304224653533)) (node (lf 1812127763) (lf 4094124083) (lf 9371954918371161194702) (lf 3309861)) (node (lf 33537319477275) (lf 15369609413) (lf 1925227) (lf 3211631)) (node (lf 56628003282983) (lf 7449731143) (lf 508967238280806448) (lf 1490979))) (node (node (node (lf 4765048839) (lf 15772336214) (lf 4765048839) (lf 4765048839)) (lf 11879702697) (lf 14832853147) (lf 9445881521099197104318)) (node (lf 29139004497941) (lf 11658617006051033448476) (lf 1153045214430625952) (lf 3195187)) (node (lf 999903581619568782) (lf 8486466157489704943750) (lf 68726792429613) (lf 117657408552976)) (node (lf 26940786663433) (lf 1712209) (lf 811091) (lf 17046986878))) (node (node (node (lf 9740061023700435124228) (lf 131956697071716) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11289668610479358230546) (lf 16980353243) (lf 17249050865)) (node (lf 118207768879251) (lf 17114325167) (lf 1044961022799544484) (lf 3342661)) (node (lf 10805780625) (lf 1695949) (lf 1957999) (lf 13087473688)) (node (lf 1532077) (lf 132506252353741) (lf 16712130791) (lf 12080144436)))) (node (node (node (node (lf 1335431) (lf 16107618416) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 14094467220) (lf 17114816731)) (node (node (lf 11745222791) (lf 138555109113976) (lf 11745222791) (lf 11745222791)) (lf 1499305) (lf 140202833862871) (lf 3162383)) (node (lf 13745371906056) (lf 811075) (lf 16175145191) (lf 3293533)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 131407143362735) (lf 15301640220))) (node (node (node (lf 10000375941) (lf 16107044931) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 1108007568553853078) (lf 1153060609606779068)) (node (lf 10403094675) (lf 4228341787) (lf 53332689952801) (lf 3260711)) (node (lf 51131384602653) (lf 56630687883271) (lf 1007723) (lf 3342703)) (node (lf 127005338443943) (lf 4058707078566841466894) (lf 132507192107217) (lf 1597603))) (node (node (node (lf 13355786375) (lf 139652339056726) (lf 13355786375) (lf 13355786375)) (lf 132503030849681) (lf 1810525) (lf 141304359002353)) (node (lf 10268876947) (lf 16980091061) (lf 15504023779) (lf 3195197)) (node (lf 18143888220177) (lf 15637995657) (lf 139104396091621) (lf 15771762704)) (node (lf 26391030841352) (lf 62128917192721) (lf 2056439) (lf 13087604776))) (node (node (node (lf 9731907717) (lf 15772467302) (lf 9731907717) (lf 9731907717)) (lf 12282388627) (lf 16980353229) (lf 17249018081)) (node (lf 118207768879239) (lf 12819292335) (lf 61029808365639) (lf 3293511)) (node (lf 319523) (lf 1695939) (lf 69826572574799) (lf 126454038577176)) (node (lf 1925295) (lf 16174948497) (lf 17114783959) (lf 125356405981236)))) (node (node (node (node (lf 873787397950718084) (lf 14362001475) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 52232641470535) (lf 68727732019261)) (node (lf 6493974569610265067656) (lf 1482905) (lf 17114603743) (lf 3211543)) (node (lf 10805780629) (lf 1859779) (lf 136905372803301) (lf 3293535)) (node (lf 125906229469349) (lf 14832738445) (lf 9372022478413690945710) (lf 16107044892))) (node (node (node (lf 13221798021) (lf 16912449603) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 6241869907) (lf 69826438225983)) (node (lf 12013723795) (lf 1548349) (lf 53332622835744) (lf 3195179)) (node (lf 3394471143134332141580) (lf 15503843527) (lf 2056427) (lf 83572547584016)) (node (lf 127005875298439) (lf 14027448463) (lf 9445818464107210014896) (lf 15301640227))) (node (node (node (lf 13355901063) (lf 15772418144) (lf 13355901063) (lf 13355901063)) (lf 16174686381) (lf 68725987057741) (lf 141304358969569)) (node (lf 12147925125) (lf 174830805049402) (lf 59930162274341) (lf 3277119)) (node (lf 1297054836503805968) (lf 127556637982856) (lf 139104396091565) (lf 139647641436176)) (node (lf 8560081976655523119240) (lf 16174948559) (lf 2056419) (lf 126455112319016))) (node (node (node (lf 11342585993) (lf 139653412798566) (lf 11342585993) (lf 11342585993)) (lf 33538661834789) (lf 69825498701915) (lf 3187075)) (node (lf 118209782145171) (lf 2105535) (lf 60480052314150) (lf 3244363)) (node (lf 1368227) (lf 1925339) (lf 69826438291503) (lf 136349643374616)) (node (lf 4094042157) (lf 6107619411) (lf 16577650871) (lf 131953475846196))))) (node (node (node (node (node (lf 286727) (lf 1597622) (lf 286727) (lf 286727)) (lf 11879686309) (lf 14698602707) (lf 8389615707)) (node (node (lf 112161729912964) (lf 16912449643) (lf 112161729912964) (lf 112161729912964)) (lf 32988905898004) (lf 69825364418639) (lf 3293443)) (node (lf 7896026202252887867526) (lf 2105521) (lf 9076843046387410583718) (lf 3211601)) (node (lf 55528357437477) (lf 7315529805) (lf 132507192058063) (lf 11274616860))) (node (node (node (lf 2483200005) (lf 15302418532) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 51682885550102) (lf 68727664771132)) (node (lf 7674638256168252833928) (lf 1116992775226982552) (lf 14967038159) (lf 3178785)) (node (lf 1270064576834273307) (lf 1876165) (lf 16175145129) (lf 3309933)) (node (lf 8412490009117514285188) (lf 6376005711) (lf 62129722499121) (lf 11275624488))) (node (node (node (lf 4764803079) (lf 125358687682646) (lf 4764803079) (lf 4764803079)) (lf 62125695639569) (lf 14967087323) (lf 9445881521099734106334)) (node (lf 29138736029715) (lf 68723570810925) (lf 1153045214564941984) (lf 3178801)) (node (lf 855771900466610318) (lf 127008023109831) (lf 68727060930637) (lf 12214992912)) (node (lf 1384489) (lf 14966972559) (lf 1007715) (lf 16107462768))) (node (node (node (lf 13745036271621) (lf 126459138850916) (lf 13745036271621) (lf 13745036271621)) (lf 1466419) (lf 12839492372788972978204) (lf 141304224751857)) (node (lf 1252013892092182534) (lf 1564855) (lf 130307766132933) (lf 3195205)) (node (lf 1319057) (lf 745551) (lf 8855504637150434525356) (lf 98966247473176)) (node (lf 10994736881380318609442) (lf 15101206733) (lf 1728691) (lf 138549740404776)))) (node (node (node (node (lf 1335429) (lf 15436529766) (lf 1335429) (lf 1335429)) (lf 11611185293) (lf 14832672917) (lf 17114833147)) (node (node (lf 11745239183) (lf 136355548954736) (lf 11745239183) (lf 11745239183)) (lf 105015642742935) (lf 140202833862875) (lf 3326217)) (node (lf 18143619768329) (lf 565315) (lf 136904835916005) (lf 3342673)) (node (lf 55528894341157) (lf 7315628109) (lf 132507191861423) (lf 1597468))) (node (node (node (lf 10000343173) (lf 1925187) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 999917328870719638) (lf 139104127525053)) (node (lf 5570224147) (lf 4094124059) (lf 1843297) (lf 3326245)) (node (lf 51129237069845) (lf 15369543813) (lf 893035) (lf 3244399)) (node (lf 56627600613383) (lf 5302181903) (lf 62129789599792) (lf 1491107))) (node (node (node (lf 9597689991) (lf 131955757547606) (lf 9597689991) (lf 9597689991)) (lf 97318524493969) (lf 16846151899) (lf 9445881518900173848766)) (node (lf 29138736029701) (lf 12685107381) (lf 1859683) (lf 3277107)) (node (lf 999903581619536014) (lf 15637995717) (lf 110016382146554406048989228) (lf 123154966773776)) (node (lf 26940786647049) (lf 62128917192783) (lf 811059) (lf 98967321215016))) (node (node (node (lf 9731907719) (lf 136354743648356) (lf 9731907719) (lf 9731907719)) (lf 12282405043) (lf 15101305037) (lf 17249050849)) (node (lf 10268893319) (lf 2089151) (lf 1062975421309026468) (lf 3162439)) (node (lf 15100813465) (lf 1679555) (lf 69826572574823) (lf 117657945423896)) (node (lf 1925293) (lf 123709085556881) (lf 16712130775) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 16644489336) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 120960373522580) (lf 17114816699)) (node (node (lf 13892968591) (lf 139654620758136) (lf 13892968591) (lf 13892968591)) (lf 1499289) (lf 15101321431) (lf 3178773)) (node (lf 17593863946248) (lf 1614019) (lf 132506789404841) (lf 3162463)) (node (lf 88255274414894044026257412) (lf 14832738501) (lf 140203773255855) (lf 15435874332))) (node (node (node (lf 11074117765) (lf 16107724912) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 9076798001593970114710) (lf 1139548160517701820)) (node (lf 12013707411) (lf 8254906427) (lf 53332555735073) (lf 3309863)) (node (lf 51131384569877) (lf 12027664488512300269574) (lf 1941739) (lf 3252619)) (node (lf 127005875314855) (lf 14027448519) (lf 141303419347153) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 125359358771296) (lf 11208351879) (lf 11208351879)) (lf 11879686313) (lf 68725987057755) (lf 141304359002337)) (node (lf 12147925139) (lf 16980091053) (lf 8634112179769926238370) (lf 3326269)) (node (lf 53328528777241) (lf 127557309087940) (lf 132507057823949) (lf 131951059927056)) (node (lf 26391030824968) (lf 12396644407632502292496) (lf 2023651) (lf 117659019165736))) (node (node (node (lf 10268778629) (lf 131956831289446) (lf 10268778629) (lf 10268778629)) (lf 12550824083) (lf 1135030266232520908) (lf 17248952545)) (node (lf 118209782161559) (lf 17114325175) (lf 60480052543558) (lf 3342663)) (node (lf 417827) (lf 1794255) (lf 69826572574767) (lf 10201423896)) (node (lf 1053944579064430754) (lf 132506252353681) (lf 17114783927) (lf 126455917625396)))) (node (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 52232641372183) (lf 68727731888189)) (node (lf 7674566190327676371080) (lf 2039989) (lf 140202699612375) (lf 3277079)) (node (lf 720660063086346376) (lf 1613893) (lf 16175145189) (lf 3318163)) (node (lf 125905424130181) (lf 15906480269) (lf 1974385) (lf 16643981340))) (node (node (node (lf 7231862348606289805445) (lf 16913031292) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26941189333009) (lf 8255152219) (lf 69827176546398)) (node (lf 14161240211) (lf 33539064504349) (lf 53332488618016) (lf 3244331)) (node (lf 10805764239) (lf 13893165191) (lf 1941613) (lf 9663905808)) (node (lf 6715398561535624495238) (lf 14966972615) (lf 8892402629997261095088) (lf 15302156388))) (node (node (node (lf 13356032135) (lf 131956428636256) (lf 13356032135) (lf 13356032135)) (lf 11879653521) (lf 53332555702301) (lf 17249067257)) (node (lf 810731505810817156) (lf 174830805049390) (lf 59380406698052) (lf 3309887)) (node (lf 1297089471455658000) (lf 127557309087880) (lf 132507057627309) (lf 10200776728)) (node (lf 385069) (lf 14027448465) (lf 2056403) (lf 11275165736))) (node (node (node (lf 11342651529) (lf 16107044971) (lf 11342651529) (lf 11342651529)) (lf 33538661720085) (lf 53332690001999) (lf 3195139)) (node (lf 12282159239) (lf 1548465) (lf 128108608413863) (lf 3260747)) (node (lf 1466531) (lf 1053962173398220994) (lf 110621361578709332567834702) (lf 138548666662936)) (node (lf 7315267629) (lf 5839151123) (lf 2039929) (lf 136351522422836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x226e199847f0841 0x7da44ec6050c85 0x190a171c2e305da 0x1994266489f8b92) (w 0x17d4252842c9143 0x176c2f285029147 0x229e2b78640914b 0xdfc043808d0141)) (q (w 0x126c248837e811b 0x22ae2e884229153 0x22b631885df0825 0x10c2457c60f0c61) (w 0x22ce07988b18bea 0x10be21785d90869 0x105245ac4930676 0x22e606e88b78652))) (q (q (w 0x22ee13a82730255 0x1fd235ac7310d69 0x22f63fe88010aaa 0x22fe334867510c5) (w 0x7da460c16b10c5 0x13da170c2e105d6 0x196431a48c389a2 0x5ac43048c58c1e)) (q (w 0x197c3348898918f 0x232e39d86fa9193 0x233615282a10fc9 0x2312467c60f0c69) (w 0x199426348d185aa 0x23560b5849d11a7 0x232444a8659112d 0x235e2aa84e89193)))) (q (q (q (w 0x1f4246cc52309d1 0x1d9246dc2970542 0x236c46ec769052a 0x23861a0843291bf) (w 0x23343b282a30ef9 0x238e2e4863e919b 0xc8c20848e58842 0x23a6307863291cf)) (q (w 0x17d425483430869 0x23ae1a1842e886b 0x39a467c657119d 0x95c0fb48ed8d3a) (w 0x23be191841884af 0x18da478c3f10999 0x18e2479c4550a7e 0x36c3fe48f58aaa))) (q (q (w 0x1b0c38f870091ef 0x7da47cc1e706d6 0xb4416b85390b1a 0x23f606b801c91f7) (w 0xebe1d783b311c9 0x18d21d9c3430039 0x1a2c36248e585aa 0x100420946c583ce)) (q (w 0x24062e784e291ff 0x22ca481c61303ed 0x1a2c35048b38952 0x1f2441d801c8d43) (w 0x24161a184329077 0xeca483c16f0fe5 0x14fc31c43b38632 0x242e30586429213))))) (q (q (q (q (w 0x79a486c61108a5 0x15bc32246c38d86 0x244622684c6921f 0x9662ae82590b89) (w 0x244e23082c90c4d 0x17a247ec0dd11f9 0x18c1b049158896 0x10042184917879a)) (q (w 0x246e30286269233 0x13b248ec18b0501 0x62c3b9891f864e 0x30c14349218306) (w 0x24962e586269247 0x1082493c2990ed1 0x232c39649298902 0x24a2495c58106d6))) (q (q (w 0x183c323492d87f6 0x1afc39b8680925f 0x8442b449318012 0x742499c4e909da) (w 0x118425f49358316 0x5460958150926f 0x138249cc7370df9 0x1584274493b8b8e)) (q (w 0x24fe0c584e2927b 0x17a2344c68b0d11 0x168431f468b84e6 0x20342a088149283) (w 0xedc2af837e9287 0x251618c85c30b7a 0x251e2e1820b0b75 0x25262f684ff0c01)))) (q (q (q (w 0x15ae2dd89470ad5 0x4624a3c61703ed 0xf5425e494b819a 0x253e1e684be929b) (w 0x1a0634186810011 0x45a341c2bd0c4d 0x6d40fb495180d6 0x254e16c8640836b)) (q (w 0x17a2498c93103cd 0x79a13bc61704ee 0x171c26f46bf8d7e 0x1bf637e836a92ab) (w 0x462167c2cf03ed 0x99c145495780c6 0x256e2e5864292b3 0x19ee33e867b0011))) (q (q (w 0x192233ec1570975 0x384213495d85d2 0x251e29e894692bf 0x258607080c30225) (w 0x20224b1c60f0c91 0x33c08c49658532 0x25a6066879c92cf 0x25ae06184550825)) (q (w 0x13b24a4c6691291 0xbdc328496d865e 0x1814489878a92df 0x25264a4881912e3) (w 0x206a4b9c9250505 0xa0a4a4c9490cbe 0x12e24bac0cd0592 0xcc44af49778902)))))) (q (q (q (q (q (w 0x25e6066811292bf 0x12ea4bdc6051225 0x12043f4497d8902 0x9d42f4497f8fae) (w 0x11843c44981880a 0xa7c4a487ea9307 0xa6427f85ed0c02 0x25262e5828289ff)) (q (w 0x188a4c2c0b50291 0xb1c31249878a82 0x232c38c49898a92 0x232e245871986d6) (w 0x53c0a680eb0255 0xb3e16982ce9317 0x1d3a169c5770c7d 0x17b4300498d80d6))) (q (q (w 0x13b41cc84ea931f 0x264e18f84189323 0x1e4a4cac03106c1 0x100420a4997819a) (w 0x266e2e784e09333 0xe542de499d850a 0x173427b499f8b86 0x2924d1c4251343)) (q (w 0x15bc31f49a5811e 0xd741f8852a934f 0x16cc10c49a986b2 0x124c216421984ba) (w 0x101c246842c8b67 0x26b620484329357 0x10ca4d7c5fd01fa 0x100c09549b18802)))) (q (q (q (w 0xb5444482ce9367 0x26de24e864a936b 0x1b9a4dcc4d109f1 0x166a373c7070e76) (w 0x15f447c49bb8782 0xc6447e49bd8af6 0x26fe26a850291fb 0x13da4e0c56f1371)) (q (w 0xf9c26649c38b8e 0x18fa4e3c473138b 0x1fec45449c98c0a 0x125c26548a98fde) (w 0x27362a086249397 0x8ea4e7c4550831 0x11c431c49d1811e 0x275618f84e293a7))) (q (q (w 0x8c4147805b037d 0xa3e2aa86328463 0x27224ebc0db0829 0x10044eb49d98ade) (w 0x1a26344800893b7 0x10ba4eec5f30a05 0x181431149df891a 0x278e2fc850693c3)) (q (w 0x279644982470eb9 0x16ba4f3c08b0149 0x125445849e98ade 0x27b62b785aa93d7) (w 0x13ea4f7c56d0ca1 0x180c31b49f189a2 0x2441e549f38a7e 0x27de4a3864893eb))))) (q (q (q (q (w 0x27e643682470ea1 0x7da4fdc4710825 0x14024fec2d705a2 0x181432049ff89aa) (w 0x192c2c689469403 0x24e43744a038c9e 0x1774277493986d6 0xbcc3254a058c62)) (q (w 0x193a179c94703ee 0x69a326c64d0baa 0x8c2327c037041e 0x5ec327423182fa) (w 0x7060be81c08c9f 0x186213cc17f04f1 0x14e42ce46198a7a 0xd3618c834c8b3b))) (q (q (w 0x135a2ccc5390b31 0x5f40df44d7863a 0x7160be81c4837f 0x166a0e1c17d0385) (w 0x14dc2b3459b8a72 0x15a629b85688acf 0x6920d3c17b034d 0x5ec0d441a582f6)) (q (w 0x281e2f786008353 0x154a4ddc5391375 0x14bc2a845538a5e 0x153e297854e8aa3) (w 0x6ca0d8c1750361 0x5dc13641b382ea 0xcde188833684db 0x64a19cc3110671)))) (q (q (q (w 0xc3c190419382e6 0x160e29885828643 0x16022bfc5310afd 0x14cc26945818a62) (w 0x6560b9819489a7 0x10d20cbc173032d 0x7bc4a244358202 0xebe24383ae928b)) (q (w 0x2324dec5311379 0x1a1c004408d802e 0x19fe33f80088d0f 0x79a004c6850011) (w 0x1af40f346858d76 0x79e36081e68d77 0x9b235ec6cf04d9 0x1b4413646c18d9a))) (q (q (w 0x1b3637c836a84db 0xdaa367c6fb06d5 0x1c041b546d18dfe 0xdae381836a8df3) (w 0x134a37dc72309a5 0x1ce436c44d38e42 0x1a5639c86948db3 0x1c5a377c7390ddd)) (q (w 0x1ce439546ff8e72 0x1a1639c86848e03 0x1a42366c7390d99 0x1cec35446918e76) (w 0x1b5639d86d48d53 0x1aea33fc73b0cfd 0x1cec36046bb8e76 0x1b3e39d86ce8d83))))))) (q (q (q (q (q (q (w 0x1aca355c7370d55 0x1cdc37446b38e6e 0x1bce39b86f28dd3 0x22381c7310e15) (w 0x1cc40f340098e62 0x1b4639886d083cf 0x1bd2375c71f0dd5 0x1c7c38646f58e3e)) (q (w 0x1c3638f87148e17 0x1a1a38ac71f0e39 0x1c7c37c46878e3e 0x1b8637186e08df3) (w 0x1a92357c6e30d5d 0x1b8c35c46a58dc6 0x1a3e371868e8d73 0x1b5a34dc6e30d35))) (q (q (w 0x1b8c34946d78dc6 0x1b2e37186ca8d27 0x72371c8330039 0xc6c00e437586ea) (w 0xc5e18b801c8637 0x7238bc8310039 0xc6400e430d861a 0xc7618e801c8633)) (q (w 0x721b7c36f0039 0x1f5400e437b86f6 0x1c7e413801c8e3b 0x72390c83f0039) (w 0x20dc00e47239086 0x1cc640f801c8e57 0x7239bc8070039 0x1db400e47399056)))) (q (q (q (w 0x1db6411801c8e77 0x723eac7ef0039 0x1e3c00e474b8e96 0x6e00d837e803b) (w 0xdfa3c7c7b506fd 0x5c1bf40118022 0xdfe3e2878e802f 0x135a371c7c50dc5)) (q (w 0x1f0c38b44d78302 0xc363d9830c8e2f 0x1bea18ec1810639 0x5e426946fb82f2) (w 0x1c763d3871c89a7 0x1c8238fc7bf0e3d 0x1f3439147218f96 0x1cae3e3872a8e47))) (q (q (w 0x1cda398c7b90e61 0x1f0439c47378f5e 0x1cee3b1873a8e73 0x1f523b6c7bb0ed9) (w 0x1d043a5478f8f56 0x763c2801c8e83 0xa12046c00b0119 0x62c4ce474b8b9e)) (q (w 0x1f160c584e48f6b 0x1f560c589010501 0x1fbe13582691261 0x201e14382830312) (w 0xfc428f832706c1 0x5c00d883a903f 0xa02411c8850022 0x17ec28348279336))))) (q (q (q (q (w 0x126400b482b836e 0x85431a4831891e 0x177c41bc5671067 0x22b420984190732) (w 0x36438e483f88e2 0x15bc3fb484381aa 0x20dc31848858ffa 0x91c03581d6906f)) (q (w 0x267618f84169203 0x2734504c5cb1239 0x28362b686409417 0xc82507c0e10865) (w 0x137c366818d0dca 0x171c3114a1189c2 0x82c4814a1389c2 0x24c2481c6390c6a))) (q (q (w 0x192a498c1ad035e 0x6ac0e84a158c1e 0x9440fb4a178306 0x18c0534a1984b6) (w 0x71c0c1864f03ae 0x286e1a0850a8c9f 0xdaa485c47d1215 0x111250ec3cf07a2)) (q (w 0x182c31f4a1f8c16 0x288e2a185a89443 0x169450e847d1441 0x190430686c49443) (w 0x289648585a5143a 0x16c2513c0cb0231 0x286a479c4bf11e6 0x6ac0e484e1099e)))) (q (q (q (w 0x16aa50dc56d0b46 0x742514c52f0a62 0x302515c17502e6 0x2862516c40901f6) (w 0x28be3a388130f5e 0x1a7a518c1670ea1 0x124519c0e90012 0x1be43938552946b)) (q (w 0x28e6149880c946f 0x285251dc47d0975 0x14fc4744a3d8bea 0xc54412884109be) (w 0x79416f4a3f861e 0xbbc40d42dd85ba 0xe6c2b342df85ce 0x184c31a4a418c66))) (q (q (w 0x291604880a29487 0xc5a523c08b029d 0xa4c3c54a498116 0x28f2526c1571497) (w 0x19642548a4f85de 0x26004869894a3 0xc5a34cc4591475 0x176c13884310202)) (q (w 0x193c10381a69477 0x12ec23c8a3b0516 0x104c20a84550652 0x1392529c401038e) (w 0x32c51a4a558642 0x46408b81d5018a 0xd7c2fc852a946b 0x1cdc07083430866)))))) (q (q (q (q (q (w 0x35c06e80630226 0x71c5298a350186 0x1d1c3d784010b3e 0x6341904a578526) (w 0x292a52cc4df09c2 0x29341e683d514ae 0x296e1a0842c94af 0xa4c245856f101e)) (q (w 0x1c6c1d884790802 0xe3c1d8843b0da2 0x12f42d885af0baa 0x1d1a38dc8f3097e) (w 0x295c52ec1670526 0x28a4515871b07aa 0x31409c471b949a 0x6ac4e0879694af))) (q (q (w 0x40c21982910682 0x1e2c3ca85fd04de 0x283c089426f8802 0x20a406185f90682) (w 0x16843a484f714a6 0x1ecc20083cd07aa 0x20a24e0c311062a 0x11e42b7842d0682)) (q (w 0x23cc25e85af0baa 0x10cc0a089c091e7 0x20a42fc8341085a 0x100447985a109ee) (w 0x21020a0c311062a 0x137c0a08a3f0cb2 0x5061878315104a 0x1c6a479c0e11209)))) (q (q (q (w 0x19320a0ca4d0282 0xcfc1ac471b85de 0x27061498808920b 0xe6c31a41418282) (w 0x294e19d88a2941f 0x208a52fc47511cd 0x10c4530c4a70942 0x100452f85fd0206)) (q (w 0x13442b784f694c7 0x50616a814094cb 0x27ce2d489f30c7d 0x223400880170e45) (w 0x29a632c830a94cf 0x1e8a535c6591429 0x29b60ab815314d2 0x29b24f3c06f13cd))) (q (q (w 0x29b60ab87a305de 0xb6a537c2ef0615 0x203a538c6e10c1a 0xcc41a08a650526) (w 0xb7c534881a94e7 0x13843de4a698526 0x295253ac17302f2 0x10b252ac069039e)) (q (w 0x14fc31b85d514e6 0x11e425f84550802 0x256415c4a73897a 0x30c09b812f0306) (w 0x286c52a811903a6 0x15bc31e880f0bf2 0x1b143068a730b52 0x117c37e836b0dd2))))) (q (q (q (q (w 0x90451c82930f16 0x120c25f843b048a 0x4be14987ad097a 0x4ec09e80cb0109) (w 0xad431f84b104de 0x289430682d90556 0x288453a86930d8a 0x4bc1e885a50b4e)) (q (w 0x4be1228241048e 0x4be09782931021 0x4bc09dc2931009 0x10c2097c23d14d2) (w 0x115423c841312c2 0x4f620084bf097a 0x29340a0812f1381 0x4bc1238a5c825f))) (q (q (w 0x23aa097c2d50282 0x150426f41418202 0xc54412883d04df 0x18144e642b5861e) (w 0x18f636982cc8573 0x2872349c2b10d0a 0x12fc30382b10d8a 0x12f2158c6290c46)) (q (w 0x28741b585af0762 0x181c50848eb9452 0x55c3d049598b8e 0xd04461887a92c3) (w 0x17f440c4a118662 0x12ec4b581129437 0x10b4219847901c2 0x286c09e85a51422)))) (q (q (q (w 0x25ae200887112c2 0x18a431185350d25 0x288629a86228d27 0x118452542b18562) (w 0x150453a82b1144b 0xad4120824512d6 0x181c4654a55949a 0x1e52539c91b0c4e)) (q (w 0x169c25f4a7582ae 0x11843ca42b18562 0x1ef453a82b114ef 0x904122896b14aa) (w 0x13823dec12f056a 0x45c26884fb0396 0x2844070887b0b42 0x10b421883310682))) (q (q (w 0x23cc390496b9436 0x30c06b80dd0226 0x11e425d84550826 0x286c4b0813d12d6) (w 0xc8209ec40110e2 0x23ce0eb84e500d2 0x160c36282ab1139 0x25ac0f282cc92d7)) (q (w 0x296426888f3030e 0x1b3c36b86e50e5a 0x12dc25888eb0d9a 0x2734311845708c2) (w 0x16ac1e783d112b2 0x28a451585410b62 0x1cb6253842e8daf 0xb0c475c6090c4d)))))))) (q (q (q (q (q (q (q (w 0x18c194836091e7 0xd0408b871f0a56 0x10b407080fd020a 0x203420085fd0862) (w 0x12ec25f8479079a 0x1b5c53a859f038e 0x4bc15a87bd027a 0x4f436b8a7704f6)) (q (w 0x4bc15a827b0f7a 0xac40ab8692827b 0xac423087908563 0x1edc13d8241048a) (w 0x214c36b88470a82 0x9ec15a813d108e 0xbbc328412f825e 0xac62238476827b))) (q (q (w 0x1b5e2b981ad09f1 0x1ede07d81011075 0x1ef610f82210c81 0x23a24acc2930f59) (w 0x180c506496b8cb2 0x1702508c2d9141b 0xb8c51e4a1b8ada 0x28f6336896b0aba)) (q (w 0x74a52ac0c30231 0x296603281170092 0x154253bc1030865 0x29e629786cd0e4a) (w 0xc2c3198a110b81 0x1e7439f866d07ea 0x56c0ab815314da 0xb841854a1185aa)))) (q (q (q (w 0x19b453dc55d14db 0x284429b879d0f0a 0x28460ab815305aa 0x198c537496192c2) (w 0x92c34286c694fb 0x29fe01484e48d8f 0x258611e812f12c1 0x15743198a0d0b81)) (q (w 0x19b418582d905c2 0x283640987af102a 0xf64540c6cd0e09 0xf3411e8a0c9507) (w 0x2a1616a829314ba 0x154252dc5f914b5 0x8f45344a8783fe 0x19b45274a6985aa))) (q (q (w 0x29a40b387570eba 0xc5a527ca8508f2 0x11b41a1833b0036 0x297c2098415085e) (w 0x204c3d784011172 0xc8434486ec94d3 0x29a2542c30f0052 0x45c06180e10526)) (q (w 0x11e4527806b0232 0x2742527c4bf0976 0x195449749d185ea 0x2a2617b8a1494d3) (w 0x2a2e2fe81031231 0x25864b0812f149d 0x283616a8a5d1419 0x204c3d78a3d1029))))) (q (q (q (q (w 0x14cc2704a3d9036 0x2a361498818949f 0x22e408280fd0e41 0x2a32547c4011232) (w 0x1b2c1b5496192c2 0x7f4297854b0496 0x11f424186230f7a 0x174a548c6051236)) (q (w 0x20b418a86c7055a 0x1ef40fe83130f62 0x1ec6302891b1522 0x34a416c52f1441) (w 0x1c00088f90586 0x1b4434b869f01d2 0x45c09d80ab0d9a 0x9ec3d8806b0232))) (q (q (w 0x11f425f83a7105a 0x152c48d81fd0f7a 0x74a000c6050c46 0x2003c17502e6) (w 0x7f43144001825e 0x152c1ec413b8a9a 0x1b24304870b0c46 0x4ec416824b0d8e)) (q (w 0x174a0bac4bf074e 0x136c1ec87070d82 0x46408b81d30156 0x295c166469784f6) (w 0x1a4436a867f010a 0x1a403283d90e0e 0x110422186230d2e 0x9ec4658a730c0e)))) (q (q (q (w 0x29f2042c3a7105a 0x2104167844382ce 0x1ecc41788350e92 0x188a042c4bf010a) (w 0xb3e2a5838312aa 0x86c0f2821d0109 0xb3c09d823d02ea 0x1b22042ca4d097e)) (q (w 0x138c12583210dd6 0x140b9817903c6 0x12fc167813b010a 0x1b9c1ec4005949a) (w 0x5d626d85d2810b 0x2462004c00901a5 0x24620bcc87d0bf2 0x5e60bc81e38bea))) (q (q (w 0x174c18984411195 0x189c156817909a2 0x38423c882d0c12 0x296435e817482f3) (w 0x188c16680cb0d02 0xda4303844114e6 0x1afc38a86d30916 0x5e4361868503ce)) (q (w 0x1c055882d04f6 0x1ac11f8119022e 0xe9c00082cf000a 0x4ec0978a4d097e) (w 0x293425d400192c2 0x12c27d40018002 0x88410e89b8800b 0x5d626884e08277)))))) (q (q (q (q (q (w 0x5e61d583b109ed 0x1e820f2c6ed0641 0x124002423f85aa 0x92e1c18320800b) (w 0x22343ae816714d9 0xd044f142ad8f9a 0xb36449887d0a2a 0x137a1b4c5850b85)) (q (w 0x63453f444189a2 0xd9c1b283d889b7 0x2064336881486cb 0xe2c1c784e48d23) (w 0x1c4c06284668d2f 0x1a7e37e86d10d02 0x17f435ec1030521 0x4bc14986908d83))) (q (q (w 0x1b4e2ae82e08d93 0xb5452e8a7b0c71 0x206440987af102a 0x1b5622a823d0526) (w 0xa2c519818314b1 0x2ac29f85e109b6 0x46431c86350186 0x1eb403582d5022e)) (q (w 0x115414986d51032 0xa2c2f086348dab 0x1b52375c2d50dcf 0x29343648001025e) (w 0x137c16a89088dab 0x1b541878315107a 0x1b2600084550d92 0x14bc54386c50e51)))) (q (q (q (w 0x14d4298863e8dab 0x196433688928e17 0x224433188988e2b 0xd0428047158e2a) (w 0x1ec62c285150e93 0x18c2465c4d10009 0xea431f49618a7e 0x288624184bd13c7)) (q (w 0x1892526c52f149d 0x1892527c54d03fa 0xf418b495592aa 0x153449d8a4e94af) (w 0x451286c89277 0x5c38f40019472 0x75a364c0110036 0x2a3a527c18d00d2))) (q (q (w 0x12a45454a598bfa 0x1574308808c94bb 0x297c31c86350e6e 0x100416a80dd01ae) (w 0x206447f826307ea 0x204c40a86910e8e 0x29b6031806b0526 0x26d616a87cb1369)) (q (w 0x1eb44028a6d1469 0x4bc5128a4b0526 0x1422512c4550002 0x292251ac5f50b0a) (w 0x104c20880a501ae 0xfd413184011172 0x29263ce87850e7e 0x100420980d70039))))) (q (q (q (q (w 0x292439f807500de 0x29260a9815702b6 0x2896512812f08aa 0x10ba52bc17b14ad) (w 0x12ec536c0e108f2 0x60c2724a738226 0x29cc1a1873694f7 0x23fc06180dd01ae)) (q (w 0x1d1a539ca250526 0x29ca53fc81504c6 0x224a524c12f1492 0x212539c75d04c6) (w 0x122a042c24b0706 0x122e48d86270c0e 0xb3428a83411469 0x133c40a880f0c82))) (q (q (w 0x88c0d682250c3a 0x74450984e30356 0x201434c86ce859b 0x12fc1d3882d05ba) (w 0x201436642dd8976 0xb74114857f0d32 0x1aec16681cb13e2 0xa4c3c588f30596)) (q (w 0x1c0404483370916 0x1b6434a86ef0dfe 0x2141ec87070e0a 0x293c515806500d6) (w 0xb3c41684bb074e 0x201433f4085897e 0x22434e80e88113 0x75402480ab0526)))) (q (q (q (w 0x28ac04281170232 0x98c5064085949e 0x206440a8747147a 0xa4c0358479079a) (w 0xb5452c88188113 0x22623c80890453 0x2462166c60d0c81 0x45c070828b0bb6)) (q (w 0x75c0c181190186 0x21423c80890452 0x409784bf0976 0xe5c23b4085944a) (w 0x15744744089882a 0xb7618b84148453 0x22e421a80fb0631 0x12a42fa88b1085a))) (q (q (w 0x55c20087850f46 0xac451d4435810a 0x100420a828b072e 0xd0c03783588563) (w 0xac406b840f003a 0xc1c1fa88b90c9e 0x100433c87850e7e 0xc2c2b689528563)) (q (w 0x1cfc1fa82630b82 0x188c29f82b10f3a 0xac631d861b0c0a 0x1e7439f82631421) (w 0x54c25782b10f42 0x8fa158c15b02ae 0x55c15882bd1236 0x28945248085086a))))))) (q (q (q (q (q (q (w 0xc62000c001025e 0x1c9c2a740858036 0x1cd42c0412f8df2 0x60008a38847f) (w 0xac618586d30b89 0x10d62c481bb0a05 0x6c00880170e61 0x44e0448b909a)) (q (w 0x10dc2f185008003 0x133e28a83410b0a 0x140411885dd0ca1 0x17e42c28a35099e) (w 0x41421942318682 0x4e2267c5fd0686 0x298421743898712 0xb8c501457f8f6e))) (q (q (w 0xb8c4fb464f8cc6 0x19e6331825d04a6 0x138a34ac5df0821 0x11d4411469d89a2) (w 0x8c628a82308da7 0xc2a36cc3870c45 0x1bfe13186ef82ce 0x98c1fa81670561)) (q (w 0x16144cf42b18cda 0x198c2c286790a2a 0x1ede2008a5a8e03 0x208a4a9c56d0c7d) (w 0x11da4e0c3dd07d2 0x184c31949f786ee 0x283600b8a569407 0x1be2508c4610975)))) (q (q (q (w 0x1bf2512c48308fa 0x299a515c48308fa 0x23a251ac88d0036 0xf4c25f4a3b8ca6) (w 0x97412981f6947b 0x295e515863e9493 0x7252cc1831201 0xd0c0424a5b81ba)) (q (w 0x5c39540858676 0x22e2533c8810036 0x181c3114a878802 0x2a46253842c951f) (w 0x35c52d4a938676 0x140411a81be94b7 0x14ec26b41bf8a0e 0xd7c019835689af))) (q (q (w 0x2a5606b841486bf 0x28ea54bc2370b31 0x7242d54a0f941e 0x10ba51dc4e11372) (w 0xc6a54cc343020a 0x4043914a9b8812 0x614f8000953b 0x2a7e2ad8475115d)) (q (w 0x1802550c08f0145 0x28ea32dc5eb0cb6 0x1e1a51dc4d10ade 0x5e425e4aa388c2) (w 0x2a96026833682f3 0x2a9e1d483a509ed 0xc5426f417982f2 0xb40514aa9861e))))) (q (q (q (q (w 0x17d43d84aab814a 0x2ab6392854e8f63 0x28420d3c327034d 0xb40434a1182ae) (w 0x29a016c0a3014a 0x132a557c07b010e 0x2ace24d8ab187b6 0x82401a839d010d)) (q (w 0xd3201ac09f014a 0x15042d54ab5877e 0x2ae623c8420956f 0x18c255dc4710831) (w 0x139c41b4abd8aaa 0x17cc2c2867889cf 0x2afe2ab85c48cf3 0x258a560c0f70861))) (q (q (w 0xf542d84ac38cb2 0x2b1e038831a958b 0x502564c3d5097d 0xca40d34acb88f2) (w 0x15dc30688f8834f 0x10843228643075a 0x2b3e2a089e0959b 0x13fe28084ff0a05)) (q (w 0x2b4607c80ff0e39 0x2b4e06e80d70e39 0x18fa56ac23d0b55 0xebc1da4ad78aea) (w 0xed62008410875f 0x104256cc65f0c95 0x4144d84adb864e 0x2b761f884ca9363)))) (q (q (q (w 0x104a56fc4d50bd1 0x12fa570c4110076 0x55c4bc4ae382ae 0x2b9e0b284c695cb) (w 0x130a574c58d0c99 0xfdc2644aeb87e2 0xcf428043f78cd6 0x17cc2c2864695db)) (q (w 0xc4c188892895df 0x22ce20088b295e3 0x162c579c4990c99 0x2bde2fc843295eb) (w 0xc3e18a830f127d 0x209257cc3270829 0x8440d24afb861e 0x23862fc88e095fb))) (q (q (w 0x162c57fc4ab0c99 0x183c16b86329603 0xc9c2784b038ac6 0x10c41df8432960b) (w 0x2c262f78430960f 0x263a32dc5250cb5 0x2bc44104b0b8a32 0x104c1cb8414961b)) (q (w 0x2260448412961f 0x10624c7c50f131d 0x5a42654b1188de 0x2c56200842c9627) (w 0x2c5e216805d0861 0x10ba58cc3990acd 0x100458b43498692 0x187426f4b1b8bde)))))) (q (q (q (q (q (w 0x2c7602d84328c3b 0x108258fc5650349 0x130a590c3130622 0x130a591c3cd08f2) (w 0x2a5c3254b258936 0xc9c2744a978c8e 0x2ca62008a5e964f 0x47a595c15b1299)) (q (w 0x129c0a043098612 0x2cbe1a2835c965b 0x502573c66f15cd 0x11444884b31892e) (w 0x2cce1f384c49223 0x36c59ac3270831 0x2ce620088e0966f 0x132a501c5551405))) (q (q (w 0x85c2b44b3b8936 0x2cfe2028af8967b 0x13125a0c4d509d9 0x19bc4724b438936) (w 0x123c30a8452968b 0xee41dd864c968f 0x2d1e2018b469693 0x18c25a5cb170631)) (q (w 0xe542088b4d8bbe 0x59426643918722 0x2d4623784cc969f 0x2d4e18a831109ed) (w 0x2d4a589c49d1625 0xe4c1c84b558ade 0x2d5e1ee85c28723 0x245e08c8917097d)))) (q (q (q (w 0x147c5acc32706ad 0xd625adc33b07ba 0x3d421780710772 0x2d7e19383b496bb) (w 0x24625b0c4070861 0x13a25b1c5fd01ee 0x2bf42744b658bc6 0x2d9e2f18afd89da)) (q (w 0x20125b4c3f106c1 0x35459f4b6b852e 0x2dbe17b829096db 0x10425b8c5fd0521) (w 0x195c4574b7388e2 0x17f448c4b7588e2 0x2de635981b296ef 0x25ba5bdc20f0349))) (q (q (w 0x17dc5b7496f8bee 0x2df60b380a696df 0x2a6a5bfc07506b1 0x17e421784310696) (w 0x93612682569537 0xd841e080550699 0x17cc280425786ae 0xe3c21d836a9703)) (q (w 0x1a2e2fd868a9707 0x6c25c2c03d0349 0x2e1e27b84fb044a 0x27d2415c4d51055) (w 0x6c39d49f587be 0x2e263bc8011002e 0x5a4c2c0b31309 0x7da5c5c3db07ce))))) (q (q (q (q (w 0x18d431882150576 0x22040088a668577 0x1fbe3f7828294cf 0x13ba5c6c2c70c4d) (w 0x144c4154b8f8aca 0x239e23788e69057 0xf2611c83c90b31 0x1eb25c8c3a50671)) (q (w 0x3dc21940f181e2 0x1eb62a08a1281ef 0x108a4eac9d5082d 0x26fa5c9c65108f2) (w 0x238c21149bf8376 0x2e56035811891c7 0x2be25cbc4710c61 0x17cc4b14b998802))) (q (q (w 0x1a8450e4b9b8b0a 0x1d2626a8748973b 0x2e7e3028481134d 0x2e8630284810c7d) (w 0x192a5d1c54f0c49 0x12a40f14ba58be6 0x1e031800683c7 0x1e0a5d3c1550231)) (q (w 0x12ea3c1c285019a 0x42c2134ba982b6 0x5cc0bb87829757 0x2eb619384168f07) (w 0x2d5a3b0c7830ec1 0x197c30047838b16 0xe542744b578bd6 0x242615e8908975f)))) (q (q (q (w 0x1ea40b981770509 0x177c20b417392b2 0x2ec6061899282ef 0x26925d9c58d13f9) (w 0xee4266424f849e 0x2ede1c28466976b 0x28841d285c91251 0x26fe2fd89be9773)) (q (w 0x2eee2fb82e91585 0x16f42e283bb0b39 0x58c003811e977b 0xa843d281730186) (w 0x25643d4876101e2 0x4dc09884ba800f 0x5ce5b5876a81e3 0x1bea269c31509a5))) (q (q (w 0xe7c59e4315862a 0x1d862008b088df7 0x2e6a3b5c6591605 0x98c22147a58caa) (w 0x13fe2f684fe8887 0x26c23d4c5eb15b1 0x14bc5c149598bfa 0x283e3078a0e9363)) (q (w 0x1c0251bc52f146d 0x7ec49d47018be6 0x27de1b689f69277 0x141628285d70a11) (w 0x1c02284c653141d 0xe14167470186e6 0x26b605989ac859f 0x283249fc4d1127d))))))))) (q (q (q (q (q (q (q (q (w 0x1ba41904a0d8036 0xa1256cc6fd141f 0x1940e94b038322 0x195c4974b09835e) (w 0x2dae1cc8638967b 0x10925c1c3f30999 0x2a225cdc3ff01c6 0x19645d24a898bee)) (q (w 0x21ac3644ba58c1e 0x183c2fb85e88d93 0x45c0558a84977f 0x108a5e0c0070232) (w 0x23f42094bc381c6 0x2f1e0ac84be978b 0x1d025e4c4610c51 0x1d5400b80110036))) (q (q (w 0x2ed65da84c69797 0x2f3610e82250b5d 0x26da5e7c5c915ad 0x15421749b785de) (w 0x151447c4bd180a2 0x1c27184e1071a 0x17e41a089aa97a7 0x2dfe1948b7e9357)) (q (w 0x2f5630584850c7d 0x23e25ebc6f70671 0x2f660038485090e 0x105a5edc6571511) (w 0xe1425d4bdd8bc6 0x1c4de4bdf897a 0x201e0038806937b 0x19ea498c0071261)))) (q (q (q (w 0x1c33f467b800e 0x1a2600386888cff 0x1a1a340c0070d01 0x1c3614687800e) (w 0x1b1600386c48d87 0x1a1235fc0070d7d 0x1c35d4685800e 0x79e00381e68d77)) (q (w 0x28ca349c0070d25 0x1c47c4a33800e 0x1b1e00386c691f3 0x1a7a542c0071509) (w 0x1c004469f800e 0x1b5600386d48013 0x1fba566c0071599 0x17b44074007800e))) (q (q (w 0x1c4e36887128fdf 0x14443a44bb7976e 0x2f8634386c28e93 0x13540db85130a05) (w 0x211c0c587d697c7 0x13841c6855097cb 0x2f9e0c584d1127e 0x2fa610882070b7d)) (q (w 0x1a36036867b0d19 0x1ab60ca86870d59 0x2fae35f86b30361 0x6c00880170ed9) (w 0x1a241b54bed90ba 0x111c1e28b8897df 0x2fce2fb876897e3 0x19645618bf11429))))) (q (q (q (q (w 0xb544b588d10736 0x2fd62e784f897e3 0x2fc61778bf317e1 0x10242fe80fd0861) (w 0xe5e1cb8b6a8813 0x2b0a5b5c18b0509 0x5f40da4bb39766 0x2fe05f89b2836b)) (q (w 0x26ce366871108c9 0xa0414180270d59 0x854105830a8d5b 0x1814141880297e7) (w 0x16a25fbc6270b96 0x2fe62ba863f074e 0x141a476c67f11d9 0x6e62fc81b90696))) (q (q (w 0x2fee23f847b0df9 0x2ff619480d90831 0xca420c802f06b1 0x229e30288a697ff) (w 0x300629b853d0c65 0x2c9a5f1c5fb17c5 0x2c9e29d85370a22 0x2202601c4811139)) (q (w 0x1e6a602c75504c6 0x1a143724c0788c2 0x16ac012824b044a 0x24d40eb84e50b62) (w 0x150450582c70582 0x1bcc19c4c098316 0x30044444c0b8dfa 0x30160358c04981b)))) (q (q (q (w 0x14dc607c51f09d1 0x13ba608c3270a76 0x7440c18c13864e 0xf5a60ac53b0a6e) (w 0x19419b4a819502 0xa5c0ea84fd1712 0x23e43798813035a 0xaac1e7847d1456)) (q (w 0x16bc31f85470a92 0x229c4f6891b1742 0xde41b9856f0c0a 0x305e417852d06fa) (w 0x306629d85371825 0x192460dc5f71025 0x295a60ec5390a7a 0x3242e583d10d02))) (q (q (w 0xa1c14085af035e 0x11c400f8bed03a2 0xaf43cd87fb034a 0x7bc60082d50c62) (w 0xdf41bc83730a7a 0x1f8441785370a5a 0x305a52bc56f0306 0x15bc31f85af0962)) (q (w 0xf342654c178c0a 0x5c431f85af08f2 0x307e44486051102 0x222460f8c1717d9) (w 0x3074446856f14ae 0xde41b9823d1832 0x7bc13282fb06fa 0x21ac608888103ea)))))) (q (q (q (q (q (w 0x23e2132c3070fc2 0x31c5424a578a92 0x305e03581d49823 0x5d40eb85411809) (w 0x30343f08265047a 0x62c40982971712 0x1f841be837906e6 0x99613282ff060e)) (q (w 0x1fec602c2931025 0x204a132c265181b 0x1e6a132c265052a 0x300260ec283019a) (w 0x7d444489b50cb2 0x307e0618bac9803 0x1922610c15b097d 0x24d43644c238be6))) (q (q (w 0x1f841498b270ff6 0x17ec28181ab036e 0xdf41bc8373047a 0x99443a85390a76) (w 0x1a245eb453b9026 0x11c44f0888897af 0xa4c3fd4c2588aa 0x1fec6048888984f)) (q (w 0x8f417f82930c66 0x302629e85370a5a 0x142c4afc95f0521 0x30243644c298bf6) (w 0x145428887e11102 0xdf41bc83730a36 0x204c29d826510ea 0x2c9c4354265860e)))) (q (q (q (w 0x13ac5c284e886e7 0xdf6593887486f3 0x13ba29dc3ff0ba5 0x17cc5614b27865e) (w 0xec05a8318970b 0x30262008b728077 0x30ae238840115c1 0x1382616c3fd0841)) (q (w 0x23e2100c201040a 0x1a045154c2f844e 0x30ce079842e9863 0x1cd258ec05f1639) (w 0x15cc47c4c358d8a 0x30e60c58174986f 0x18143124c3b8a82 0x30fe34386b6987b))) (q (q (w 0x13e2620c1570231 0x301c3114c438392 0x311e0ab879a988b 0x12ea624ca250c85) (w 0xa644094c4b980e 0x307615e8c1c989b 0x2572603cc07097d 0x257629c853d0bee)) (q (w 0x31463318c4f9026 0x11e4240842f1099 0x56c08b84bd01c2 0xfd43f0875500d6) (w 0xf342de852706a2 0x99429b85390b82 0x2204628888d10ba 0x314e0c184ee86a3))))) (q (q (q (q (w 0xd4262ac0390349 0x14dc29c85c107e2 0xd463bc888104ca 0xfd43aa815b180d) (w 0x115c25c4c07879a 0x14b451586fd18af 0x301c2df4c59905e 0x217429b853904ca)) (q (w 0x220433688890cee 0x2a404586e2980f 0xb0416389308153 0xa14140801f018e) (w 0x7bc0c181a503a6 0x1fec3f0882f0a5a 0x1b8e134828083df 0x18fa62dc0e10845))) (q (q (w 0xc8262ec4830af6 0x1b1a62fc285019e 0x259c527815b0f7a 0x9a4135868100d2) (w 0x20bc29686e918be 0x62c4408c51111a 0xf6422b8ba898bf 0x1c2462c8a2b0dfa)) (q (w 0x2c242a5854d18be 0x14b40c5893f02ea 0x22343028c5d105e 0x21d4606888118a2) (w 0x149c28a886b0fc2 0x21744448c070a3e 0x1de41a886770cda 0x125c26243519102)))) (q (q (q (w 0x294054868887b3 0x20bc031806900ca 0xcd44f840a984ca 0x2f3c2104709835e) (w 0x19bc5cb4881874a 0x1e6a5cbc5370a7a 0x181431189cd026a 0x21745cb88890a82)) (q (w 0x10ec4d94ba986a2 0x26e40e48174980f 0x21d45d48372981b 0x1c3c01b80a898a3) (w 0x1ac3aa83d7014e 0x30640c181d700c6 0x16bc2a383cd074e 0x31442b789ed134e))) (q (q (w 0x2e5c444860504ca 0x1de43f0835110ba 0x29e5d4886b02a6 0x121c42685f90e91) (w 0xdf443540a98a72 0x204c4038c2684cb 0x246c21d89b30266 0xdf63f0882f0a5a)) (q (w 0x1c3e35d86db05b5 0x14b41be87498556 0xdf63f081831612 0x173c0e68c0503dd) (w 0xdf41d584f709fa 0x229c2d485471832 0x1814132856f134e 0x1de442e8b971112))))))) (q (q (q (q (q (q (w 0x9141208ba910d6 0x7be1a887e1014e 0x189409a8385180d 0x169c31f8bf90c46) (w 0x14b405381ef0b4a 0x2e5c4448605105e 0xf5a053c35110ba 0x15d42d741ef80d6)) (q (w 0x15041b94265874e 0x116c3cd437386a2 0xdf6417852d11f2 0xe141be82cb0f35) (w 0x188c31285b10556 0x21d42bb857506e6 0x181444e89a70c7e 0xdf61a88b971112))) (q (q (w 0x15bc1b9c37310e9 0x3340cb4ba986a2 0x7bc08c81d7004e 0x1b3c4d986af0e0e) (w 0x20bc296843b1362 0x26c6296870e832f 0xaac4d882231829 0x28042d781971236)) (q (w 0x15242a3886b1752 0x9945cb88890a82 0x1de442e80a706fa 0x23e20cbc3510fc2) (w 0xe144d982c30596 0x16ac2d8843b0aee 0x9940cb86230c4a 0x1814417852d06fa)))) (q (q (q (w 0xd4442e8b971112 0x60c1408c26832f 0x23e415988131832 0x20bc296891b0876) (w 0x21ac2a382450482 0x168c31f8a010a82 0x2e5c4448605032e 0x1d241a887e110ba)) (q (w 0x280412282410a5a 0x2e5c44481970b46 0x9963f0835110ba 0x13f457c81cd14a9) (w 0x2a442688750802 0x18fc13284870756 0x18142a085a310d6 0xd4442e8b971112))) (q (q (w 0x1f8405381970ef2 0x18143a48624814f 0x22742968b971112 0x2e5c44482450482) (w 0x1312054c7e106a2 0x3094054847907e6 0x91c3aa8171014e 0x21741a887e1032e)) (q (w 0x2a611181d4814f 0xa1c16981850d89 0x3342e58269143a 0x1fec3cd8c1d0d32) (w 0x115431b82bd136a 0x7d429e84bb097a 0xd4441785370a5a 0x65e3bc8889188e))))) (q (q (q (q (w 0x12044268a8b1025 0x29c0cb81f588f2 0x269c1b941978fc2 0x31140fa860506a2) (w 0x29e05381970c0a 0x29c4468665189d 0x10ec311419790ba 0x311c0cb41f58c0e)) (q (w 0x115c50e42658ef2 0xa9a159c4bb097a 0x2224600865912ba 0xb4e62680a7111a) (w 0xd4607180e50d11 0x65c16982651895 0xbbc60d8650832f 0x65c23c85390a7a))) (q (q (w 0x1892053c0a7111a 0x24620cbc6090582 0x9962fe8103092e 0x29a169c1fd11f1) (w 0x2a2a053c813052a 0xe142d4437388f2 0x16a21bec5470c46 0x201a1c2ca1d0a8e)) (q (w 0x29a21dc287030a 0x13f2053c813052e 0x171c27c452d8356 0x14e62b789a70a6f) (w 0x28f229ec07b0149 0x89c27c454988ba 0xcc44f847498446 0x1de61e683588eab)))) (q (q (q (w 0x4523cdc0590291 0x7523f0c06501ca 0xce402387fb809a 0xec41d385ae9027) (w 0x213624e8bda905f 0xd4434483350849 0x21ae2a385b090bb 0x108443ac3ad1391)) (q (w 0x88c0e84889890e 0x25765c88420911b 0x74c0eb821d0365 0x26d602681d29363) (w 0x18fa51ec2ef1749 0x21fa545c6370c06 0x21344014b978b52 0x2e963f588010fe6))) (q (q (w 0x9b25d4c22705b5 0xfc41ab426d8d0e 0x6b447c4bdb8a2a 0x2de435f4c018666) (w 0x1dfc5f8878096f3 0x6f42834c058ece 0x1b9c29f8a7a980f 0x9c0eb46e78c72)) (q (w 0x14cc2e940218042 0x1ac44d840278a6a 0xe941d685a88a67 0x14bc4f088868a6b) (w 0xa1c10285508d63 0x20322a8c18b0f6a 0x98c1854a7b852e 0x30660458060982b)))))) (q (q (q (q (q (w 0x1d9c60dc2930ed1 0x18341558642983b 0x75411285ac984b 0x13545c045ad8482) (w 0x21ca613c50d0b0a 0x31164068857109a 0x258a269c6f909a5 0x1afa623c5f705d2)) (q (w 0x154a625c2450482 0x147c2784553871e 0xb043714c4d8aaa 0x313e31784ee8dc7) (w 0x1dca628c5cb0c45 0xa4c40d4c5994f6 0x31863088a3498bf 0x74a4dac0471369))) (q (q (w 0x26d421280490086 0x26d601b8b7a8093 0xba45354b7b89de 0x19bc4324c638bee) (w 0xb141434c658cb2 0xba43254c67830a 0xa4c3f94c698bee 0x19ac3fe4c6b9016)) (q (w 0x2a243f54c6d8fe6 0x31be40186591006 0x2cf62f985931679 0x692638c50d09d1) (w 0x14fc6294c738ac6 0x31c626a8c7098eb 0x1fd43fb88bd0ffa 0xb8e05382e2917b)))) (q (q (q (w 0x2320fbc0a703ed 0x29c170408d814e 0x24ce053893285c3 0x27f22b5c0a70ad5) (w 0x29c17949fd814e 0x46053801085e7 0x2862481c0a71205 0x29c00b4a19814e)) (q (w 0x6e053801a802f 0xac2418c0a71061 0x29c32742b1814e 0x29260538a488c9f) (w 0x21233cc0a70cf1 0x29c15d4085814e 0x936053824c8577 0x28325c5c0a71715))) (q (q (w 0x29c0da4a0d814e 0x29e0538bb2836b 0x28f64018a3d0fed 0x23b25d9c82d110d) (w 0x1da263bc1730156 0x16c263cc293053a 0x160e2d485830482 0x31ee0b1816b0ee1)) (q (w 0x280263ec0110f1d 0x18f263fc2250446 0x31bc400463d8d0a 0x4400d873698df) (w 0x2742641cb8b1903 0x6c39049d18b12 0x6c00b8738990b 0x198c42f4c878022))))) (q (q (q (q (w 0x5ac3c94c898cca 0x32362ac82e29917 0x31f600d801718f9 0x66e0cd855909d5) (w 0x323e008801b0e39 0x2e1a648c2f915d1 0x172c1404b87800a 0x2d062898b409927)) (q (w 0x321600880171909 0x193264acc930c4d 0x139264bc5a90ada 0x21343e84c998a82) (w 0x318c3e8484d8fce 0xbc40fb4c9b8fce 0x18c3bc42f185ea 0x7217ac119097a))) (q (q (w 0x1de6008801b002e 0x32761f885270b85 0x3202647c017191d 0x15cc2d74c81802e) (w 0x3286059878e993f 0x202a651c16b1015 0x95c64e4ca58526 0x190264ec2610a4e)) (q (w 0x15dc2d54ca78aee 0x29c61118a709953 0xc2a655c1950509 0x81431e4cad9492) (w 0x11e44f74caf844e 0x32c61e4814c93df 0x20ea659c5410fe9 0x140a65ac0eb01de)))) (q (q (q (w 0x126c4114cb78b12 0x32ee2c785c09973 0x2fea65ec56f1385 0xe545a74cbf8d02) (w 0x32a25a7c8370c62 0x151c52b4cc18f7a 0x330e075878e94af 0x1e6a3d4c2ef0f51)) (q (w 0xc94278479b80ba 0xcfc00b4cc58aae 0x11ac2398c7c998f 0x332e19884209993) (w 0xd741b083b70699 0x53c1e48650999b 0x33462eb84ec999f 0x1c82669c04509f5))) (q (q (w 0x2b2266ac0f901fe 0x257425c4ac982b6 0x32c62f98cb092bb 0x171266bc3ed0999) (w 0x32c44db4cd987d2 0x2d2441186151222 0x5ac26384cb0726 0x32c6177849d0c9a)) (q (w 0x2fbe19a833317dd 0x218266dc0910149 0x186c464866f0902 0x337e033896699bb) (w 0x17941398cb703ed 0x9ce2fd82f10522 0x11e42408a89112d 0x3062ed80c0996f)))))))) (q (q (q (q (q (q (q (w 0x338607283351345 0x338e25184ab1901 0x339631c853f0f89 0xb8a673c5211019) (w 0x271c2b34ce98ed6 0x19241e28a1499d7 0x56c4a84ced8c1e 0x184c520890292a3)) (q (w 0xc2c50c825104b6 0x2e560ad8b949483 0x312a677c3f50b89 0x33c64d881d70d66) (w 0x132c559846b1905 0x320e65189c7098e 0x2aca679c2bd050d 0x12446404cf59946))) (q (q (w 0x271c641ccf51906 0x33de633880699eb 0x1faa67cc2ef1481 0x33f614f8cfb8532) (w 0x242614389090f69 0x131a67fc5210c01 0x15741714d0182d6 0x9ce0dd82729a07)) (q (w 0x170a682c20d0349 0x111c4114d078b0e 0x27f447488c50736 0x28545c28ced0b26) (w 0x1dae3e4876b05c6 0x31ce2748c7309d9 0x16143d28d030b79 0x68c2764d038cf2)))) (q (q (q (w 0x16c2834d098656 0x28341ee85c480b7 0x13a43088a49064a 0xa3c50185dd09d6) (w 0x164c5c24a0d8aaa 0x342e2c98502970b 0x2d02686c2a10ec5 0x340a5a0c32b033e)) (q (w 0xb8c5c24d038a2a 0x2e9a5c2c9fd05ae 0x147c5064d0f80d6 0x34460318358941b) (w 0x215a689c5c7134d 0x1eba68ac85f141a 0x280c5244d17852a 0x7dc0da8d0a9407))) (q (q (w 0xc9449e41b58be6 0x341e1ee8d06927b 0x18e4685c55d03ed 0x18d42ee8613086a) (w 0x95612a89a49a33 0x16f2576c58715d9 0x13aa115c2350456 0x7da103c379040e)) (q (w 0x8d62ee8613086a 0x2a2268dc59912c5 0xf6c5924d1d88f2 0x128c2558a66964b) (w 0x17741bc4a899512 0xf3c51b4d1f8c62 0x348e26a88589a43 0x45a692c387146d))))) (q (q (q (q (w 0x271c4544d2780ca 0x34a65598cc9098e 0x20da61fcc3f0365 0x16544df4d2b872a) (w 0x15842b18a3503ee 0x18d431c86110c26 0x33b468d4d2d8f9a 0x34ae69586309a37)) (q (w 0x26fa106c20d09dd 0x15c461b45938b26 0x34be0c28280986f 0xcac08f803909d9) (w 0x147c662432b80ee 0x26de33289b6998b 0x10d256ec67115b9 0x145457644358bf6))) (q (q (w 0x7fe0ff86d495db 0x22f236ac17311d9 0xc445eb48bd8c36 0x2f5e1888c0a91db) (w 0x2fba52bc52f14ad 0x19946584bef8622 0x30de2988c369817 0x2202188c3111801)) (q (w 0x12bc6414881874e 0x2f4e5268bd29803 0xaea600c66f1801 0x2e2250aca15167a) (w 0x184c6854b3d8946 0x170a641c6350c72 0x2d3a658c3dd0b1e 0xa42685c61108d6)))) (q (q (q (w 0x32e2698c5d50bc2 0x147c46b4cb98922 0x15d42b788ec91af 0x34d610285aa9a67) (w 0xa120a8c2f902a1 0x2fec25d42f98312 0xcc46884d378d02 0x34e62558c7c9a23)) (q (w 0x34ee2358491098d 0xc625a1c3db1685 0xb643224d3d868a 0x14142f2856d0522) (w 0x108c19880e10a0e 0x34fe24085fb1252 0x6043e6858513b9 0x4418e49dd82fa))) (q (q (w 0x18d26a0c0170036 0xbc41484d438bba 0x330e0778cc29a8b 0x24226a3c48f14cd) (w 0x9ac14249098316 0x352e07181129a93 0x23e26a6c0e50225 0x10f42104d4f97aa)) (q (w 0x1bd637a86f91722 0x1ed25c8c0e50845 0xffc6994d518a7e 0x355630888369aa7) (w 0x184c34584031045 0x26fc28081f7067a 0x84449e85fb0f92 0x135419384e9123e)))))) (q (q (q (q (q (w 0xe455d49bf8a22 0x1444193891f18e6 0xf8c2624d5789aa 0x11b423a8c8e9ab3) (w 0x30660378c189ab7 0x17b428c86690c01 0x35761748cec8a33 0x357e23c84811479)) (q (w 0x358623c8c6312fd 0x1e026b1c1570f15 0x359623c848118c6 0x359e39e81590ebd) (w 0x170a6b4cb851189 0x98c4fe8d6b8b12 0x2e543ac82b18562 0x1f2428a84bd079a))) (q (q (w 0x1e7a6b6c88f196e 0x1df46b68d6f82ae 0x33cc5204d6d8fca 0x12f41ea875902ce) (w 0x62c2cf87c905ce 0x26ea679ccb710de 0xf341ad809f0472 0x31cc0188037097a)) (q (w 0x144419389bf123e 0x2cac3ac816709aa 0x1f943ff8cf30ed6 0x167c65b877d0bf6) (w 0x8e63be8d6f1ada 0x1a244768c2d1439 0xf3c6a5806500d2 0x20e444184bd0232)))) (q (q (q (w 0x223c3f28cdd09e6 0x1df440b82390cda 0xe420c42398a32 0x1dae197896d06b7) (w 0x14643be8d6f0471 0x27f41828d6a8473 0xfc447885151a32 0xc1633784710bf6)) (q (w 0x231c4e38cb9098d 0x240a4dfc8610cde 0xaf4595c30b04a2 0x218423889be985b) (w 0x8e628c8239196f 0xdfa66ecd1d1125 0x145468c8aed0ab6 0x184431c8d430bf6))) (q (q (w 0x20cc4574cf38c6a 0x145415848338c1e 0x33743ae87cd0563 0x11e424083cd18c6) (w 0x33765ca84bb097e 0x318c44588411a6d 0x38c23c848107a2 0x44c25d84bf00d2)) (q (w 0x337666e87e10232 0x1f3444983f50561 0x1f1c6b44d198eba 0x1e9616f8d190f4a) (w 0xa0c2e185cb12a5 0x145467982bd05fe 0xbfc4d289fc92a7 0x1f1c3ab81671656))))) (q (q (q (q (w 0x1d5e24082e712a6 0x1d124a9c08f13f9 0x1d5c3d587fd0562 0x1e9424084bd079a) (w 0xac65ca811900c6 0x1a240e78a291439 0x174418983fd050a 0x12f41e788ed0842)) (q (w 0x34b44a9814e8eaf 0x1f3443981670a22 0x1d5c23c8c630eba 0x1e9617384f31212) (w 0x1eac4a9cd691005 0x1a2450e47a58f4a 0x23b4494831307fa 0x120438584bd079e))) (q (q (w 0x38407187a50627 0x1f8408c811300d2 0x115427982b1172a 0x9cc4fe42b199ba) (w 0x9ce28a8cf305ae 0x8c0b38c2d050d 0x1f8c1ea83130e86 0x11546b487e904e6)) (q (w 0x12ec25e804301c2 0xb9c6a581190226 0xac43d387cf1ac2 0x17fc15384f30836) (w 0x6ec4e842b18472 0x1e74131830b13fa 0x1e9617387850e7e 0x2904193851106ad)))) (q (q (q (w 0xb5c17f802c934b 0x11d419e83df134a 0x1cfc3bc89d18122 0x1e942cf847508da) (w 0x30a2514c78505ce 0x8bc0dd85e10902 0xc2c48186350eba 0x30a66b48d431656)) (q (w 0x1e643c6821b0875 0x30a415e89fd0f12 0x28a417387e10f0a 0x1e1c0ab815b02a6) (w 0xac40ab878b02ae 0x1ff43da886c8563 0x1c541e88d368877 0x12fc240888b1082))) (q (q (w 0x2fec3ab4c298976 0xc4c40188410d02 0x30b65dc84bc8eaf 0x117c344848106d6) (w 0x20d443f871508b2 0x117c3ab4cdd8f3a 0x3374189888b0f46 0x44c03480e31852)) (q (w 0x13cc30d87e10232 0x18fa3abc6590cda 0x172c4ad8ba99752 0x1b7c1438285184a) (w 0xf3c18986f50046 0x12ec5ef84bd0086 0x1fa46a581190226 0x1f7c3e78d610fc6))))))) (q (q (q (q (q (q (w 0x19b432c87570fa6 0x1d5e15884f30836 0x1a4432c83131035 0x464089806901c6) (w 0x186c3ab87d10fc2 0x33c23abc2b109e6 0xa12614c287184a 0x287266eccf104d2)) (q (w 0x257625c895d07fa 0x16b46258c25100d 0x257425b85530b62 0x1a2434086f10e4a) (w 0x1204385867f0cf6 0x6f41a28c188aa7 0x99e1338290837b 0x22aa2d6c3ad11d9))) (q (q (w 0x34cc471495d97f6 0x154a60cc481084e 0x30a40c281890316 0x120430d80e3021e) (w 0x238c0348d528aa7 0x154c08a8423084e 0x1e243cc878d0902 0x1f840ab879d0f46)) (q (w 0xac4279866d0cb2 0x55c3c342b18eae 0xac63ab82b10aa7 0x99a3abc18b0ee5) (w 0x27f414182f10376 0x99e2fd82bd05ae 0xa442b181bb03ed 0x190c3da82d90ee6)))) (q (q (q (w 0x178430186130a7e 0x1d8c3b286350c72 0x168454542f18bf6 0x12418945e18a7e) (w 0xa1400f85d104d6 0xc9c288892118e6 0x17843da877309aa 0x1e04178866d0ef6)) (q (w 0x12ec25e84551ad2 0x13cc3b282671aca 0x3052545c7670ec6 0x1d7c0ac873d05ce) (w 0xb9c4d24c1582a6 0xf341ea833d0e7a 0x11b423a84b91712 0x54c6b282f108aa))) (q (q (w 0x1d8c1338c150ef6 0x11b423a8b8885e3 0x1e044628d5d134b 0x1d8c13385fb05e2) (w 0x74c26a875685e3 0x29439d80631302 0xa440d583071556 0xb9c0de81471176)) (q (w 0xf341ea873d0122 0x11b423a84b91712 0x35942fd84550c56 0x6f6336877b02a6) (w 0xa1c2f081350971 0x1b52315c18b0f6a 0x174413586d58092 0x24846398285003e))))) (q (q (q (q (w 0x1d943b383270a22 0x1d7c315877309aa 0x19643bd8781037a 0x99c54582f10cda) (w 0x1d943b3876301c2 0x6f615887691aca 0x238c44f8c25185d 0x11541d28d690f02)) (q (w 0x5cc25d8bdf097a 0x108c1fe87770ec6 0xa342888506874b 0xa3626a85fb05e2) (w 0x238c2b685110a01 0xe9414686590f02 0x6140c5877309aa 0x22ac19882850506))) (q (q (w 0x17ec6b281bd084e 0xac43b387650ed2 0xa360c489b0837b 0x22ac21283ab11d9) (w 0x53a158c5d104d6 0x2fb2178c49b0122 0x98c236847513a2 0xb9c3dd830b1656)) (q (w 0x20c0908138874b 0xf7c048809f028e 0x11b423a879317da 0xc84271408388aa) (w 0x1ed414285430b9e 0x24400841398316 0x2eb41838403013a 0x247c49e8039006e)))) (q (q (q (w 0x1354193851118e6 0x217c041813910ae 0xd4437683a50cda 0x18c03580690e9e) (w 0x99c41087d90232 0xb9c3f987bb01c2 0x1354288891e8107 0x60c0c58857013b)) (q (w 0x19b442f8cdd0273 0x1f64279874f074a 0x1fcc3dd826710b6 0x240c0dd8d30874b) (w 0x1e4a315c30b0c6a 0x20c08783a502aa 0x6f43ec87e101c2 0xac409c82848107))) (q (q (w 0x1f84279811500d2 0x59c4c681188273 0x1fcc09c808302a6 0x34c2041c1bd0fb2) (w 0x4e631a862b02fa 0x99c0bf817d0521 0xb9c09cc5fb0272 0x19bc238826781c2)) (q (w 0x2e0c6ab8750874b 0x1a415882850316 0x13cc1d2811500d6 0xac63f0866f08e2) (w 0xac41d2c66f1a51 0x18d42ef8ae08563 0x16c2315c66f08e2 0x1f8c1e6820303f6)))))) (q (q (q (q (q (w 0x11c1fb84c9000e 0x55421284790e86 0x1e1c10d85d11156 0xaf44fe8283050e) (w 0x4e4568801f0c56 0x1e9c3ef87d305ce 0x454238866f04ce 0xac43e782670226)) (q (w 0x20c0b5866f08e2 0x20e11c85ff054e 0xefc1db8c7b0991 0x2e240dd85950a16) (w 0x1dcc2b1856103ee 0x14fc30986110f6a 0x1d9c4e98d430c6a 0x1d8c33785fb0eca))) (q (q (w 0x1dca09cc77108e2 0xaf4143818b1aae 0x1d943b487710272 0x20e0de80830ece) (w 0x320209cc46d0da5 0x208a0dec46d08ea 0x8e62ef861114be 0x99e23684750ef1)) (q (w 0xac626a819f12d9 0x15b428288a512bd 0x172444f863f05b2 0xfde2fd84811a7e) (w 0x138c270838d17b1 0x173c13e895b194e 0xa1c14282690b96 0x12141fe8a1e84fb)))) (q (q (q (w 0xafc16286c28993 0xa1c0c780068b2b 0x1b4e14a80828c57 0x338a3abcd630225) (w 0x17cc6b48a6b08ea 0x138a452c81b05be 0x127450a48bb804a 0x195e30785f30cae)) (q (w 0x328c33784af19e9 0x358c4054903895e 0x1b7c5d449219206 0x1bd461285cb12b6) (w 0x8c1e78287050a 0xc4c25e84bb17be 0x1ebc45246f58902 0x7dc4fe8a42914b))) (q (q (w 0x9842e182590b12 0x115437a88150d22 0x46425e84bb079a 0x39445284811242) (w 0x240c405875701c6 0x1fac3d788110a36 0x13cc30d86d3100a 0x9a414142598106)) (q (w 0x1bd614a87688da7 0x195a041c08304b2 0x101406f425988e2 0xc9c2388adb0832) (w 0x34ec4e38b888caf 0x1d5e2578c7b1566 0x2743b949038cde 0x35a467689a49243))))) (q (q (q (q (w 0x3343ca495f85de 0x209e0c58826931b 0xdfc00b801b062d 0xfda197c32f065a) (w 0x23b20dbc517036e 0x109c47183ad008e 0x120406380cf021a 0x269614a878a821b)) (q (w 0x1e4c4d8cd57107d 0x20c06680c3134a 0x14ce33f853293a3 0x27443c987850609) (w 0x3343c58083019a 0x62c3ca49d18106 0xfec0268bad03a6 0x120421184271832))) (q (q (w 0x3940858312942b 0x28a250fc0c7019e 0x45c4a88a1502a6 0x1e1c3ce810d143e) (w 0x33c06680c309e6 0x27444d2878b018e 0x27f24d2c083019a 0x145467983f70376)) (q (w 0x56c3d24a298f0a 0x28a422a84bb02a6 0x26942cf84810f16 0x1e9604180cd13a2) (w 0x1e9433789970105 0x7542d284b8932f 0x238c50a804d08aa 0x287c0868c19084e)))) (q (q (q (w 0x1e2c3ce82950f0e 0x33c06680c309e6 0x265c3368481018e 0x16b2086c7a50106) (w 0x45c21388e300ca 0x1e960728d268b5b 0x238c1d683fd1505 0x120421389510846)) (q (w 0x265e33789b0875b 0x55c2d680e50625 0x1f3c4cb87f31abe 0x13cc06280cb052a) (w 0x1ff43f580830186 0xc4e0868789021a 0x1eac18281b70fe5 0xc163d58304932f))) (q (q (w 0x16b422a80e104e5 0x31406581570976 0x265c3e7866d0f56 0x1fcc3c484f31abe) (w 0x4343f58313060a 0x5ac1d2410d8106 0x1e1412c879284e7 0x4343d142598f46)) (q (w 0x35a2182c083019a 0x1e2a189c0cd0f0a 0x1de42c884ab12de 0x334189846d08ea) (w 0xc1604183050c1e 0xc143d5810d12a5 0x31f42558a3c8627 0x13cc189846d08ea)))))))))) (q (q (q (q (q (w 0xc4e182810d1006 0xe96236847518f9 0x12142d6c3fd0845 0xc4c481877092a7) (w 0x269663b8c18932f 0x24860c1818b1241 0x1242e880f10501 0xa543b289a51242)) (q (w 0x324068877b0902 0x1d9c3c089970ebe 0xc4c3b483130106 0x11d46838b888107) (w 0x744679823d08da 0x14543b1866d13fa 0x6ec3b387651242 0x6dc28a83f70356))) (q (q (w 0x265c04187690626 0x23e2041c3130f02 0x19644af40f188be 0xc4c0dbc5f30ec6) (w 0x265e14b895f8106 0x342a4d2c2a112bd 0x2ed41c880171aae 0x1cdc4d2866f099a)) (q (w 0x36406a8471023a 0xcba4d2c99712be 0x11c4337883f176a 0x5944fd84031576) (w 0x265c405895f134a 0x26c615e87d4934b 0x2746335847111e1 0x5964af89a502ca)))) (q (q (q (w 0x209a4cdc99b1239 0x2af431888570a7e 0x287e061899c942b 0xa1a514c9090faa) (w 0x28f60c587d51762 0x202a11fc6c5047d 0x290e0b28997932e 0x3572545c403177d)) (q (w 0x2d9457c4ad18bee 0x2d962aa83270a3e 0x2a125d4c46d106d 0xa045d8c28704d6) (w 0x14fc1c6896b057a 0x24fc0c581750e12 0x11b42018410977f 0x306614b8814982b))) (q (q (w 0x22bc29f85610875 0xa5454487e308ea 0x1e74066827b102a 0x23ec326443b8ef6) (w 0x323c6ad84a3118a 0x23ee1778b01153e 0x29c64885f719c5 0xb72614c2ef13fa)) (q (w 0x6c14b831b01be 0x11b464080170022 0x2c0454f8c29118a 0x2a2c1bf42dd85de) (w 0xb740bf81810f5e 0x2a7c13d82ef1602 0x277628a89dc85bb 0x53c0a384510255))))) (q (q (q (w 0x104c06a8317012a 0x12b2545c41115c2 0xf1e0a58147078e 0x206a614c0bf028d) (w 0x39467b4c2f852a 0x33760668113019a 0x2e5416f86ff0eb9 0xa5c40d4cf1819a)) (q (w 0x337267ac78119e7 0x27f43d1821b02ae 0x210444587cd057a 0x287e50f87c49a0f) (w 0x27561fd85cd13a9 0x324268cc29d0f55 0x1eac63e81f70946 0x2c0416a82d705a2))) (q (q (w 0xa4c39b4c9185de 0x31f400d80111a4f 0x3244462846d002e 0x2a7e1778a9f1602) (w 0x234423a8a891029 0x29a544ca9f0ffa 0x1d42053c2d705c6 0x37c20b4c9187aa)) (q (w 0x6c00880170636 0x34b62b0832f06fe 0x1fba69bc5250c01 0x87436345f18be2) (w 0x34fe3088a668fdf 0x1f6442b8c3910b1 0xd438fe6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(2,56631425687559),(3,2150098844208105591415719610859524),(4,19949194611137382822494212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(16,26391030702085),(19,7181320242),(22,62871669684270893737582734),(26,66800826099900788803485832),(29,7342691439533838475398),(36,391858250309730311),(45,74357498236005667501695111),(65,9372085527155850805335),(66,8043748802220791185540),(68,1135030266031128724),(70,539804728798110070748749037703),(78,15504023716),(83,9408979023553701060770),(84,283753167957860360),(95,14161494171),(96,9113637413006729183379),(120,17614238568165740544017971682778382365),(123,9076766473646994022553),(134,76473081297118853446950937),(151,2271899778577775274351287710793772),(156,1139547059999326328),(157,56631627227183),(158,1148555360443678942),(160,14899929223),(168,631416523462150734003139920014),(178,9335092956518094209111),(185,548888),(186,59380540940324),(187,138003474841748),(188,463924644199129120),(201,10773132750418941878276),(202,10773348923201055662084),(203,68726724976693),(205,8892375604550803234985),(210,810742502202318980),(211,108313439436965),(212,1026919682362613892),(216,1324083581899038726),(217,1324114368627269638),(218,631419546256495266526410383522),(219,1148557008703782936),(220,8560329705974398263431),(222,139103053660342),(223,609136625549358428175966994566),(224,1035927981531660455),(225,1035923583082487942),(226,1035927981531652230),(241,17114521750),(242,224305472905220),(243,1806001728584532012),(247,831924723608170158328480210953),(250,68726725271643),(251,102266259734690),(255,37480832969660160073408558),(256,55531914371117),(259,71335183677961894102442152),(262,8707894651363545030829),(268,72846599224890719823233164),(276,9445881522748665594029),(277,9445818463007429484711),(280,9408924972110560551080),(282,5132071149981424160061995609325730),(284,1139548711078707320),(287,277332120402588641210264829996),(293,178126320082948),(294,102266461036706),(295,7674633757517434462344),(298,8892267488468502978696),(299,8818588628804915822788),(300,1139537707774246940),(306,15101255863),(307,139103053660188),(310,19949416080169151068422148),(311,563012082607079492),(313,139103321882676),(315,9408947487359112798355),(316,837769598330101906),(318,172882219891462709547683604692234089562132),(326,88859811116179601865359365),(327,9445872513900143747260),(342,77380624248099210146070544),(344,1044962122512277637),(345,1010196855158174857030877593632),(346,138553766846531),(348,572025879736918076),(349,77380587633858430155210914),(358,69826370846779),(359,68726255394893),(361,2150158270771006118243477641109550),(366,1153061709319905333),(367,1564798),(368,12819202210),(369,140200551743650),(376,8301967182756507205777),(377,77380661402821424854696098),(378,59849059631501881341321236),(380,238718270792957957),(386,76473081297118850762317849),(388,1157509226941284488),(390,80273342496835),(391,55529833930793),(392,17614360255194815450199064448174727207),(393,9335092931777203462169),(394,224307217989731),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(400,178125984538628),(405,70126147164335738092437637),(407,125908712800453),(411,1468220762757849094),(412,1468229558850871302),(420,999917328668999815),(422,1035945575865442438),(424,15089828501747556081668),(429,120959433744517),(431,127557309087877),(434,1513271053555212304),(436,77380661380308928101482672),(437,15053020595190753755202),(439,923326993851793540),(441,14429904991),(442,932334193106534532),(444,71335183677961894102401192),(445,986377388634980484),(446,563017031214809165),(447,119860593524899),(450,8275532637455916043283586448203842),(452,27808282570471177405546516),(456,140754468610253),(459,1153060606586691772),(466,1139532215585505332),(470,172882053737953332913438674053905055424534),(471,38387453479846891496267846),(473,968383332164452484),(474,14765711556),(483,628941247846615889804503761046),(484,131957436235919),(492,1013430876867526816),(507,70126220757660545743331415),(516,122060220588179),(535,122060220711062),(538,8892375605650314944687),(541,77380661434356516374052917),(544,59380540940356),(545,140203907317905),(581,981902380337037398),(612,572007736318550042),(615,118211594346631),(617,262474119626695511910847709250),(619,15436906723),(621,486444287844851717),(627,5192923331761425261500518847054021),(639,9187550532977523703905),(642,1071984270166769830),(644,1148557009912176828),(652,16980582631),(662,91816603738182),(665,252559716803036370987714134020),(666,62129655373895),(667,67627347927078),(668,572019281996005414),(669,549493036447842323),(670,7674638256168789745806),(676,563003284902903825),(679,13429734148748914294828),(680,901257829432690471489281269780),(681,756658066396815385),(691,1080994217999302828),(692,1135039063399170220),(693,633901471333153050184327495884),(703,9150553446643296927864),(704,13503521126143398363182),(705,906210194089666827543739220009),(713,9408884439714383716527),(714,14905446626656480772125),(716,1080995317645164718),(717,1144046262788145326),(718,1144045712428351662),(726,51683154124822),(729,9076811512392852299974),(752,626464157735029014700755763281),(760,16712130662),(780,1144052860663316666),(782,4612240016713468903485),(789,2150185501824502583400235148558340),(798,32038784983802034472189980),(806,1153061708313116862),(807,9408947495606255190178),(811,9335083949318839926916),(813,17114800369),(828,1148550411634221218),(829,1751936540138848260),(830,436900847075696665),(831,1769950938648330244),(832,1787965337157812228),(833,103912238432348),(834,1751958533056086060),(835,1823994134176776196),(836,1842008532686258180),(837,9224412492627606724791),(838,19948751844240868136501252),(839,3350793),(840,141299458998384),(841,37782916774036839080493084),(842,16846127300),(843,55531578957860),(844,572010485097168925),(845,3350805),(846,56631627382820),(847,168797668150216573936684183442075429158916),(848,3350807),(850,3350811),(852,3219749),(853,3252517),(854,2028404386586195586886435954900998),(855,3350821),(856,138546988802140),(857,3252519),(858,3285287),(860,3350823),(861,1769972931565568044),(862,9076766462650871070886),(863,1783483730447679532),(864,968378385771675814),(865,1819512527466643500),(866,1842030525603495980),(867,33853833920188962826453008),(868,1026940575633997924),(869,3350833),(870,14352044320389790793794),(871,14499618272979467206722),(872,14794766178158820032578),(873,32989308690452),(874,215426351327753424556980846596),(875,508963389318750249),(876,563017029805285453),(880,3350847),(881,68723436593188),(883,633901772789619494721535385668),(884,3252549),(885,9445872497403442266260),(887,1153025970829394065),(889,3252551),(890,11342643224),(892,14942340130748496445506),(893,138554573168781),(894,14610298737421724516418),(895,1153054008510218385),(896,1148550411634450594),(897,3285329),(900,463926292795170823),(901,8523702366),(902,3318109),(903,477416199010238508),(905,12876304794493026664514),(906,141295700902000),(907,80273342496875),(908,12950091770787864870978),(909,140754603065566),(910,756685010740740136),(911,1026900988382969956),(912,1134987379439861884),(913,1143994578694602878),(917,1080944183911415920),(918,118211393142934),(920,963850593599782998),(923,100065357119620),(924,1035908187637710950),(925,684627416702812184),(928,657604719426961424),(932,56631426015279),(933,54429382639636),(938,109408320004134),(939,1153060607928500248),(944,136904097587350),(949,1044961022799741061),(950,1008886589873487968),(956,119860593524764),(961,9445881516150992003248),(967,810728206269186100),(973,999908529421893767),(978,391835709717291015),(980,140204511797470),(982,563012082607030308),(984,1148550411634622679),(986,486444288650321940),(987,15503966423),(990,69827176046639),(994,486444289657053225),(1002,454900949786730537),(1008,391835709247488007),(1015,33853833920188962692194320),(1021,319781964573900807),(1027,2150098844208105591415721020260358),(1033,12027736546106338050089),(1039,132506520920200),(1041,1117012568181407864),(1043,486444289120182313),(1045,1040457421293019305),(1046,8389484636),(1047,62128782958640),(1048,1148541615004549255),(1049,1153061709319733421),(1051,77380587633869427754893516),(1053,1116972980930379896),(1055,9445872508401713160340),(1057,756688860038086696),(1062,1148541611312906280),(1070,1012666085185398941849200246788),(1077,563012081197621296),(1082,572025878461669447),(1088,572019280922157135),(1090,8855473082259450224692),(1092,572025877991931983),(1094,283753167957860388),(1101,463924093772251215),(1102,69827377741886),(1103,69825297276990),(1104,1148541614803255456),(1105,1148536116574019782),(1106,139103724552318),(1107,572025879736934462),(1108,1013432525396541492),(1109,51682885394454),(1110,1153060608667254932),(1111,1153061709319864540),(1112,1148539965200285846),(1113,17114521753),(1114,123709488226454),(1115,14094073989),(1116,14094344325),(1117,454917440850173957),(1118,76471790025011701868167220),(1119,141303955292256),(1120,138549270642784),(1121,60480052568134),(1122,140204712886460),(1123,136350247354464),(1124,141295700902008),(1125,56631627014151),(1126,8053391384),(1127,1148557008301686972),(1128,140204712886453),(1129,1148541614937571488),(1130,17114603740),(1131,1139543212245663940),(1132,1062975421309026473),(1133,1253416),(1134,10200875032),(1135,327704),(1136,127008023134358),(1137,572017632124526614),(1138,1153060609606779061),(1139,15101214925),(1140,1153061709319864508),(1141,68725651243067),(1142,3763487110841554223108),(1143,14765629588),(1144,1153054010859290784),(1145,68725651234845),(1146,9445872508951536042172),(1147,1080948033208582196),(1148,262470492037476332793191841836),(1149,77380661434357067204018216),(1150,896315842521899142),(1151,14765711508),(1152,508929300297359377),(1153,139103321653272),(1154,936862535100989575),(1155,810736453881167924),(1156,77380587498685011130130452),(1157,69825498669118),(1158,9335052421375286984858),(1159,572019281996005438),(1160,1153045214363123867),(1161,563017030140600349),(1162,9076816019291618558130),(1163,70124929098225129814695956),(1164,135254830145686),(1165,69827377725500),(1166,454896551270432809),(1167,127558718603428),(1168,8523080338336983064600),(1169,81917643235364),(1170,68725651243059),(1171,16711352344),(1172,572010484829143110),(1173,2271904730338006202848682145497134),(1174,950329346873811014),(1175,9445881522749001547998),(1176,2150190453584585897409895756611588),(1177,76171182117838041390874820),(1178,454892702644117542),(1179,563003285104230429),(1180,11990861078954968186946),(1181,68726255132717),(1182,1139538264443338957),(1183,463926291520200745),(1184,4686022496006487916625),(1185,1080989267109322861),(1186,633898146676441616215547707565),(1187,1148555905367113890),(1188,67623992074260),(1189,238708374383042568),(1190,508960090515308561),(1191,114905475416096),(1192,436871705521209361),(1193,69825095983126),(1194,563009333827764284),(1195,75318694191124),(1196,118210789040263),(1197,69825297104947),(1198,980480551227301170646341804054),(1199,1139537711398584407),(1200,1153060609606778989),(1201,9445881522749001547966),(1202,16711860310),(1203,238708374114467845),(1204,1080925486777049109),(1205,140204713017532),(1206,1044961022799282309),(1207,1148555359906676919),(1208,819724959559196725),(1209,563000534983155732),(1210,562979093835128857),(1211,572010485164728400),(1212,238708374383042582),(1213,572025878662783005),(1214,572010485164728352),(1215,9371909852130196578344),(1216,1126035161940942995),(1217,810716658913746996),(1218,999887088206897294),(1219,563017031214735452),(1220,563017031214342189),(1221,67103426624814251081146510),(1222,1026875694178836501),(1223,140754200355045),(1224,1044961022799618212),(1225,14765162565),(1226,1044949475913932933),(1227,9335092955968338395223),(1228,14430011540),(1229,3984951616472533508132),(1230,120960373129285),(1231,9445818464106941358256),(1232,60480052420678),(1233,495452589698629654),(1234,9335133492213275426903),(1235,572024230469492830),(1236,614087781132905173920030982280),(1237,127008694296791),(1238,1108003719121903763),(1239,118210789040275),(1240,851235859474063401),(1241,262472305979671133941301526556),(1242,98967322140813),(1243,140204511772897),(1244,60480052568102),(1245,1144046262788087982),(1246,314470321470415540720478142508),(1247,1139547059931512928),(1248,1117025213370474616),(1249,67627347927110),(1250,1153045214430601376),(1251,1153060607928934560),(1252,69827377872990),(1253,1153045214095081632),(1254,563017031214735420),(1255,13154549853),(1256,139104395993248),(1257,1153060608667295932),(1258,990873288660639780),(1259,115461875736729),(1260,572025879736934494),(1261,118210654806169),(1262,132506654630014),(1263,1013430327111630998),(1264,69827377856604),(1265,572024229194244175),(1266,9372026932528314458153),(1267,936845490254913671),(1268,572019281995890736),(1269,1148541614467727510),(1270,572019282331623472),(1271,9408965512751395758175),(1272,56631627399206),(1273,626464157735029014700822872144),(1274,1071978770998018193),(1275,138553499295951),(1276,8855464055267173736489),(1277,139103322128532),(1278,139100905914530),(1279,9076870068535266418886),(1280,69827377872958),(1281,77380587593330981109899426),(1282,77380587570812985120686244),(1283,140754200363223),(1284,553998283530739753),(1285,4612194980714644938793),(1286,9445872508951535780002),(1287,218258158952452),(1288,563003286043729945),(1289,563009333827960868),(1290,42540427933789897493993193161370279977),(1291,91820294275113),(1292,102266460979345),(1293,9445818463005818880111),(1294,123314603042287727034376258),(1295,66498668197759851270840341),(1296,572024229395554336),(1297,508967237811044429),(1298,122408425186410819356295234),(1299,144131132672245765),(1300,633901772789718529926966452265),(1301,119688342092277903713206338),(1302,968371786755506323),(1303,102266796646416),(1304,125355130912784),(1305,3173137230899041058820),(1306,1144034165945630846),(1307,307042076661112988414421516332),(1308,15302303844),(1309,4685981960860659916841),(1310,990847447385677865),(1311,9445872501801958228035),(1312,5192923328738667778912251490336913),(1313,1139537711398125655),(1314,7674777876553801015436),(1315,8191210140627239051399),(1316,132503634845858),(1317,1482780),(1318,7181475876),(1319,454889953395154949),(1320,17114833111),(1321,140202162667727),(1322,81915763957768),(1323,309519165997544756919495245870),(1324,743156063674769425),(1325,99515802632220),(1326,17114521783),(1327,16980263117),(1328,1117015317564457080),(1329,1139547059596484728),(1330,572019281996062790),(1331,1080983771162443888),(1332,9408979023553701462238),(1333,1148557009710989502),(1334,118210788319255),(1335,1153061704957296800),(1336,1842042074837803047),(1337,1144011620587798544),(1338,1026875697131692057),(1339,1108003719927611575),(1340,307042983687519092713074475052),(1341,15302074468),(1342,1148550408748531872),(1343,100067437314064),(1344,262472305868950137102397882384),(1345,277330608654923736974124138512),(1346,342311506240749574),(1347,14429888645),(1348,1153061709318848564),(1349,4462650105050706761693164637200534),(1350,16912916604),(1351,68726725247067),(1352,1108003719927685318),(1353,135254360342735),(1354,115461875736723),(1355,633902378359595187678180262094),(1356,122060220588167),(1357,8523395679379461947524),(1358,9371914346387263750270),(1359,1153061709319905332),(1360,7674638264415596716172),(1361,756673463385301032),(1362,1468220762757849127),(1363,56631426162767),(1364,7248584771),(1365,7674638256168252850309),(1366,14315177864286972772396),(1367,515044718053547161498814652548),(1368,1153045214564835488),(1369,140752589545632),(1370,1035950524204638342),(1371,563012083211083824),(1372,122601385640006),(1373,139103322013844),(1374,9445872513900143747292),(1375,77380144830940816776732848),(1376,9076798001593969991833),(1377,1148557009711120574),(1378,508966138030718993),(1379,7785255666367503343748),(1380,508960090381033489),(1381,14429511775),(1382,172882219891445379294602827415091591757868),(1383,572025879736918108),(1384,1153061709319626935),(1385,815243901531111464),(1386,97314363261036),(1387,572024230469419087),(1388,32039854985043497856811012),(1389,15369732306),(1390,1121528813467713696),(1391,9224480049372071608498),(1392,14765670533),(1393,436899746758762521),(1394,436878302859436054),(1395,1139534415682830489),(1396,9445881516150320775343),(1397,1153054010859307228),(1398,1108018014988288207),(1399,9445881521099398504670),(1400,69825498636355),(1401,9445881514501254799550),(1402,9445881516150522241214),(1403,1040449725517054102),(1404,15369650324),(1405,125348822294569),(1406,70126147164355531113824388),(1407,1153061708312993982),(1408,1153061708514320574),(1409,454892702778163205),(1410,129757943210148),(1411,1108003719927685270),(1412,463893304023654407),(1413,17181909223),(1414,123153825849411),(1415,14094540948),(1416,123708817047700),(1417,1153061707440586897),(1418,135254830145734),(1419,1108007568553951367),(1420,1080994217999245484),(1421,136904097587335),(1422,1108003719927357575),(1423,71637304344289428509073540),(1424,6308945987),(1425,1153045214429700177),(1426,140752589652175),(1427,1062975421308764293),(1428,16980304077),(1429,633901772789628505770020831377),(1430,14430101639),(1431,1044962120297414791),(1432,15101255815),(1433,1013431976714674336),(1434,15369732244),(1435,125908846813337),(1436,15503909014),(1437,1153045213625311392),(1438,9408843893572164059160),(1439,15369142419),(1440,127008962322565),(1441,123709823770784),(1442,1139548159779504309),(1443,1148541614803345562),(1444,1153061706366836926),(1445,609133602644441524198700105860),(1446,1153060608667254995),(1447,633901773896658352168423358617),(1448,1153045213625295008),(1449,7382818883),(1450,69826572509251),(1451,17114800360),(1452,127558718456006),(1453,132506520838351),(1454,7933032305682778628231),(1455,15369732311),(1456,1108007568822427798),(1457,122060220588185),(1458,139104396026004),(1459,70126147096801536703266948),(1460,1085495068646211720),(1461,454892702778335252),(1462,15369183379),(1463,1148518522240155798),(1464,7932955736241568268438),(1465,139103322128580),(1466,140204713017569),(1467,122060220588182),(1468,32040297616812779986280454),(1469,71335072983970160288530573),(1470,936845489248239752),(1471,114362498031749),(1472,9408911461862038323398),(1473,1153045214430232721),(1474,1148557008704086178),(1475,10847149439983603220503),(1476,981897982155882520),(1477,123709689569415),(1478,563017029805056045),(1479,8449626711987856973988),(1480,423386199231766535),(1481,631424986976139899957829845014),(1482,436871705521192977),(1483,1080924390957080656),(1484,15369691284),(1485,47833453633555),(1486,84326745359715936150102082),(1487,4686036006804967399511),(1488,572025879535558743),(1489,901258132033129809412350246956),(1490,810717210481524788),(1491,130618134431408136),(1492,77380587633869427754885324),(1493,3468379737510098706453),(1494,125908847050900),(1495,8560320698774741164228),(1496,22972136493605244360753158),(1497,16912310364),(1498,1153045214430617760),(1499,2515281262251981717995589676318748),(1500,4685909891720273322016),(1501,140204713033911),(1502,633902075796053850299794063534),(1503,77078355516860199715905577),(1504,2804215865172004241414),(1505,423386199231766547),(1506,8117513257767505510534),(1507,436899746758762513),(1508,563009333559263261),(1509,981897982155816976),(1510,62127776063527),(1511,572019281391935567),(1512,122060220211335),(1513,2292162378722577750530310229311524),(1514,69826371084375),(1515,32040297760945562395926534),(1516,2576128491667288936085707345477676),(1517,1085494518890414276),(1518,124809335308436),(1519,53332622811168),(1520,262463237744553761983627837444),(1521,1071983720276615337),(1522,8412679160296561352741),(1523,901257829432699492432431382569),(1524,8892402627796626940069),(1525,32038674249289998237229062),(1526,1008926177124515936),(1527,262474421489161483201370275844),(1528,1148557005348339736),(1529,1153051809486839968),(1530,60480052158502),(1531,9371756706103030153236),(1532,572024230469533775),(1533,119687567288493311217205314),(1534,14765203589),(1535,120960239321221),(1536,139103322079414),(1537,572025878663061566),(1538,684616420914790424),(1539,74357498236005667501957255),(1540,139103322169540),(1541,1148554260529291384),(1542,4058770141607484596265),(1543,1085497267938148548),(1544,2804215876716876439558),(1545,129757741858980),(1546,16980336836),(1547,216195324652494865),(1548,16107380848),(1549,12147949592),(1550,10200973336),(1551,125908847050773),(1552,436899746758729745),(1553,9445881521099197178046),(1554,69825297096763),(1555,1148550411634647238),(1556,7785381785299951206542),(1557,139103322169477),(1558,4685909895568966672416),(1559,17047036030),(1560,2576128492272046993798198600974340),(1561,122060220711065),(1562,1652879341253935148),(1563,279808000370424893023302664236),(1564,486445391383273513),(1565,4612194981816908029993),(1566,69827377856572),(1567,30830043577577798159613956),(1568,436865108451426312),(1569,4058747620857078947877),(1570,1139536058506838112),(1571,1153061709319880887),(1572,1002769819717413776021634170942),(1573,14610330271413866733609),(1574,1139543212245418148),(1575,76473007717346079250292900),(1576,68726725247027),(1577,1062975421309026341),(1578,810742502202318997),(1579,563003286044237904),(1580,15301640216),(1581,83019436843090),(1582,572024229798355023),(1583,17047134334),(1584,9372085538152712339582),(1585,140204712902839),(1586,141304223744096),(1587,238715522013962260),(1588,1153061709118423223),(1589,15033172020),(1590,9482765963555997745204),(1591,999898081779482676),(1592,1085497268072390852),(1593,626467786025566774630070681732),(1594,1031448572636012581),(1595,108099036849946628),(1596,1482776),(1597,10805313560),(1598,981897982156111924),(1599,69827377356839),(1600,119860593524918),(1601,77380587593326033307549858),(1602,1135026966690889852),(1603,1035947774888738918),(1604,141304357847136),(1605,10805313564),(1606,9408924975409564999842),(1607,981897982156013608),(1608,8412363878087015538769),(1609,67623992074276),(1610,563000534983155748),(1611,77380661294717437517594704),(1612,563012082606833700),(1613,1148539962045464616),(1614,633898146381262183640384176297),(1615,508963388110798895),(1616,6641507992001781465140),(1617,12215132256),(1618,15033868384),(1619,572024230469156911),(1620,572019282331172911),(1621,722987208043732522256977526788),(1622,77380144641767090962055328),(1623,274855635860932423614562992156),(1624,9445818460806728515759),(1625,8412526014271543156788),(1626,1116976830361927800),(1627,139104864895072),(1628,1117016417612955768),(1629,77380144848943670346776751),(1630,572024780225306694),(1631,2150175607069896720337864199553028),(1632,572024230469533743),(1633,810732055700734004),(1634,132506520756388),(1635,119860459266183),(1636,9335065932723052249140),(1637,109407715909714),(1638,8560325195776425787526),(1639,5172633493308612027649046307143830),(1640,1112516666678870180),(1641,463924642386616327),(1642,1135007721545826428),(1643,9445818456959310471328),(1644,9445818463007429730480),(1645,7674777876553801015432),(1646,17614035677211874039828802622089043993),(1647,238708374114541573),(1648,495452589698260999),(1649,140202699489462),(1650,633901772789619450735701172265),(1651,136904835514468),(1652,1148557008569884834),(1653,633901773527709959895349821600),(1654,9445881522749001294014),(1655,9445818463007429492881),(1656,42540448193900558555301073481858523161),(1657,17046904958),(1658,17046683672),(1659,2150098844208105591414070947512326),(1660,5192928284428276727175450773946513),(1661,16711581748),(1662,2039860),(1663,140754200477925),(1664,140752589668572),(1665,9445881522748665946274),(1666,851279296895164548),(1667,5152358494113796683296500263231513),(1668,1044961022799421573),(1669,77380587588826834210087065),(1670,11342733336),(1671,184663529318678545),(1672,114362363207689),(1673,572019281996046430),(1674,633901772937193436863435407456),(1675,1384611),(1676,10939998260),(1677,633902378470275652120437309614),(1678,1153061709319430239),(1679,5192923327529889708908190853595304),(1680,20605326116852563957543899932555493420),(1681,1031449124270817376),(1682,307042076661112990063823175724),(1683,99515601305732),(1684,9445872500152154193972),(1685,77380587633869427754893521),(1686,626469297182814283415147675800),(1687,270245118056177705),(1688,1130507972356915350),(1689,38387564236863727164506116),(1690,508967235126427693),(1691,140754200477937),(1692,9408843900169234055220),(1693,1153060607929049248),(1694,1040440926202380420),(1695,9335183036758724542576),(1696,124809201172684),(1697,69521647352044072953806944),(1698,74355690216365974753656982),(1699,77077876451020516003250288),(1700,29139474219027),(1701,391830761445163027),(1702,391830761445163015),(1703,21103725760611526509206193100902744108),(1704,1067408640581115924),(1706,77380587588826833874542796),(1708,8302034753246746378385),(1709,1139532215585407016),(1713,100062067957785),(1715,684626314707345432),(1716,1148557008704340130),(1719,1116958684795379737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742652,get4 s2742652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x354e06687e119ed 0x285651485df1429 0x105c6abc31f0f89 0x18d431c85df0a7e) (w 0x24240618a15057a 0x202c14b8770942b 0x1dc26aec287019a 0xa5c09680251782)) (q (w 0x202c26481230cf6 0x1c241c68a790e4a 0x21646a1893f17ce 0x62c6ae82c51042) (w 0x48e3f987d910ae 0x1e545f3c21b1aa5 0x1efc43482bd13fa 0x147c68f4d43904a))) (q (q (w 0x170268fc2d70aaa 0x11d45f6858f07ba 0xbfc4fe8d1f08da 0x167c68a87bb0aaa) (w 0x105a17fc7bb09b2 0x32ea2c7c4ef18aa 0x315616889fd1492 0x1eec2cf82d51a29)) (q (w 0x26743734cbb89b2 0x1b9e47285df05aa 0x202a4cec9fd1905 0xbbc5804c83852a) (w 0x11b423a8bec9603 0x2bce1768af29a2b 0x2fb468fc3271829 0x219468a88af0ac2)))) (q (q (q (w 0x357e2b68afe9aa7 0x21946a98ad11015 0x35860b788a09aa7 0x35963b28c390ee5) (w 0x35944268c391a85 0x6dc3ba4d6b8c36 0x96612c8796836f 0xa1c426818b1889)) (q (w 0x35ac0db8259019a 0x2dd429f863b0c36 0x2e9423888cf057a 0x3584468863b0c36) (w 0x6de238860f1a56 0x9663f1882710d9 0x4400d831b16e5 0x123c418832f06fe))) (q (q (w 0x2dd42b0847115ce 0x21362018ada9063 0x23445ba88311a5a 0xc5c208483188e2) (w 0xe441bf801715cf 0x342c2ef80d901aa 0x5bc5a7883f099a 0x34fc41b4b4f88e2)) (q (w 0x21b44b48908974b 0x23941cb869492d3 0x2e944b487fd05aa 0x25a623887e30ef6) (w 0x299a630cc61106d 0x5bc2668391109a 0x2f9c3fe439188e2 0x2d1415e89fd0f3a))))) (q (q (q (q (w 0x1f8c23886110c6a 0x342e3e3887f106a 0xb542ee85df0b1d 0x15844e9863105ae) (w 0x1dec6858a67065e 0x2f9c4014d0b88e2 0x2d1415e89fd0f46 0x210444584710c6a)) (q (w 0x5bc5da4be78f9a 0x35862388b249a7f 0x27f2579c59715e5 0x233c5688af30f5e) (w 0x2ec0954af388e2 0xb8404b814f029a 0xb444fe816b0936 0x25e3e3837705ae))) (q (q (w 0x25c31a85df15b5 0x21740f2409788e2 0x9ac0c88aa909be 0xa1c62285cf0ba2) (w 0x203c3c580cd0506 0x14fc31d8d69052a 0xe0446782bd16ea 0x1bd43078471106e)) (q (w 0x234468b82950fd6 0xf6c26146f588e2 0x234605980de919f 0x2aa62388d3f169d) (w 0x2dca5bac0cd1211 0x11c41978d2d169a 0x31161bf831a969b 0x247259dc3e11675)))) (q (q (q (w 0x14fc47482bd1762 0x1c2449f8175071a 0x290c42c4d6b8316 0x1e8c6838cf09adb) (w 0x33c640d82970f02 0x11460a38451029d 0x1dd262fcc5f1005 0x1f426b8c79702ae)) (q (w 0x35d63e78d738526 0x35de1498d6318f1 0xd426bcc45f097d 0x23ec3f44d7b8196) (w 0x101456348fb8f4e 0x336a6bec413023e 0x1a2266dc26300f6 0x19e1b58a8300ce))) (q (q (w 0x33408c8d4b1a9a 0x120425e8bdf0d32 0x13440bc87871a9b 0x236c04187650fba) (w 0x18ec3ef87d30b3e 0x1d926bfc8fb0f9e 0x1f446bf82970aa6 0x115467245539ae6)) (q (w 0x33965ef84bb150a 0x22bc15e853f1335 0x266e307818b0c6a 0x2ac6728a851361) (w 0x30c4ea84230092 0x2f7c25d84551212 0x29cc18549b18316 0x1e04683815b05be)))))) (q (q (q (q (q (w 0x206c4d88153052e 0x203a539c59f05ba 0x183c6b58aef18c6 0x29ce539847919e2) (w 0x167c5398a8918bd 0x9ec54f4a738aa6 0x35f2672c27b18be 0x6f44ce4d6b97fa)) (q (w 0x1ec0528091011e 0x56453f874707ea 0x54c2cf82970f16 0x18c40618176837b) (w 0x286c5ea41779212 0x55c39e8a8304c6 0x286e1e6859f02b2 0x56c62a86ff0e7d))) (q (q (w 0x1e2c3af826705ce 0x12e41e68aa71436 0x14fc1c6817708aa 0x134449f8175063e) (w 0x18ec0de80831ae2 0x62c13d870b15e2 0x1d8a0bbc4811362 0x2754211810b052e)) (q (w 0x6f60c589090186 0x1d0413180910059 0xdfc0ac83cd13ab 0x11b423a87850972) (w 0x543d781bd08aa 0x5dc0f58019001e 0x5de24089b102a6 0x106407780eb062d)))) (q (q (q (w 0x30a2075cbfd1ad6 0x46c3c78a8b012a 0x7cc17580eb01aa 0x58c5fe87ab133a) (w 0x336c3a24095853a 0x1e2463e83cd02b2 0x115423684750972 0x46e0a9829d012a)) (q (w 0x6f63b181570f09 0xdac4d8cd7b1729 0x134434c81791506 0x20c1d687f70f12) (w 0x2bc431d859f0ece 0x120425e8bdf0e16 0x2e5434c8a829437 0x30c63c878b1442))) (q (q (w 0x239437382930c06 0x12ec22a80951436 0x2bc42cf8bdf097a 0x1e2204ac4810e16) (w 0x286e3b386e782ae 0x120404a811b1aee 0x256539855302ee 0x46e43982dd153d)) (q (w 0xc2c518898d1729 0xb9453d87731a86 0x11544ce8253101a 0x5de24087bf0976) (w 0x1f6c0bb8a7518b1 0x28e43fa411b8236 0x216204ac0950236 0x340c635811b977e))))) (q (q (q (q (w 0x5de42b87d90f76 0x34543c983a30245 0x9ec50a899708aa 0x215c3ec859f0c36) (w 0x31ac04a817710ca 0xc9c2c74095812a 0x177c16b82d50247 0x155455e88f50bba)) (q (w 0x2441f2853c82ef 0x5643b2874304c6 0x356c25d815302ae 0x23ec240817708aa) (w 0x33c2172c0950f0e 0x2a7c40143e585ba 0x1cea1f2cce507ca 0x4400d829702ae))) (q (q (w 0x31541338c81002e 0x27522a9c47508da 0x543c2837f02b2 0xb5c2a98019001e) (w 0x154e0a9847508da 0x543c281590e81 0x98c5018019001e 0x180c31f856d0b82)) (q (w 0x12042aa8553051e 0x28c109802c8aa7 0x12e41e685528427 0x12040bb84550976) (w 0xb541bc417787ca 0x2af447a85dd05ae 0x5dc17243e58aaa 0x32ec17f4177812a)))) (q (q (q (w 0x24e204ac177012a 0x12ec25e824b08b2 0x137c0c88c9b08f2 0x1f74268817502f2) (w 0x1fa43e78d690f0e 0x1f4c3ed87a70fbe 0x159c1c0853f0c36 0x311c4064177842a)) (q (w 0x1ec05042e59336 0x8bc3b985ab13f2 0x27f46b4856d0792 0x1efc43982e51a86) (w 0x14fc15e8259104e 0x8542b3839f072a 0x9662ec84108143 0x200c3d582e31586))) (q (q (w 0x15b460685aa85cb 0x200c6b487f705ca 0x2843fe87f50f56 0x159c1cc853f02ee) (w 0x28645504177842a 0x1e1c0ac874305cb 0x54c3d382d113fa 0x564172874485ff)) (q (w 0x1eac16889fd0f12 0x54c17f80a105cb 0x159c1cf839502ee 0x59c05140a1842a) (w 0x154e50c808f02ef 0x253416889fd0e86 0x23d624087a70fc6 0x20346a182970ee5))))))) (q (q (q (q (q (q (w 0x24e615e882711f7 0xb444fe85530e89 0x24e43fe87ab129a 0xe7c1ca853f11ea) (w 0x28424082150ace 0xbfc49c82e48143 0xe541cf80a102a6 0x28629f82150ace)) (q (w 0x21cc3f48a291005 0xb9652f8c8e842b 0x24e451485a110d9 0xbfe24084bd057a) (w 0x23ea2a9ca5f18f9 0x154c47ac2bd1452 0x18c42ef861105ca 0x28604a82d50142))) (q (q (w 0x2864049816d0059 0x12f43a183cd05cb 0x154e3d3836d129a 0x286404983df0059) (w 0x54c0ac874311f7 0x1f743c380830aa6 0x1f8c4d382d713fa 0x154e240836d0f4e)) (q (w 0x27f404182e50e89 0x22141e683d505ae 0xbfc25e87fd0f56 0x854240863f0aa6) (w 0x184c30782bd0bbe 0xb961b688370c06 0x1e240ac88fb0e89 0x23d43d582d713fa)))) (q (q (q (w 0x8542a982e502a6 0x184c30185df057a 0xb541b688370c1e 0x2bfa050c0950142) (w 0xb210ac2ed0b2e 0x1d0c172ca190126 0x12e40a98159079a 0x27f410a897f0976)) (q (w 0x356c3c382d105ae 0x11d422a841b0f4e 0x2efc5c28c86842b 0x1b241bf8c7d146a) (w 0xb8c2cb864c85db 0x1ebc17fc2d713fa 0x86c5e9455395a2 0x24744fe85cf04d2))) (q (q (w 0x210440188930316 0xbb42a988730f9a 0x120423f847b057a 0x12ac2a948f588f2) (w 0x22ac06886d48aa7 0x247414385d104d6 0x200c68387a30316 0xaf4176855310e6)) (q (w 0x209c2e5894085db 0x1b245338c7d123a 0x42c01486d48aa7 0xa1c2e8826b1156) (w 0x1b563ea818b123a 0xb5c16882e513f9 0xf543a287ab05cb 0x324247dc3cd0ffa))))) (q (q (q (q (w 0x1b543df886d05ca 0xf34176855311f6 0x23d425d84b902a6 0x11d410a82d5057a) (w 0x254050845508da 0xbb60a98a6e8143 0xf543a181671489 0x85c17684bf079a)) (q (w 0x11546ad85670416 0x1f8c47488c50736 0x23d60b68b2a8aa7 0x253447dc1590f0d) (w 0x1f8c3d388f50e86 0x24e46b980829273 0x190c4d382d90fba 0x1fa43f186350c06))) (q (q (w 0x24e620d855312fe 0x1ec4a0c2fb0149 0x1d944c6ca410122 0x5641e681570e86) (w 0x12ec25c878702a6 0x25fc49c84551ab6 0x154e20d87a70aa6 0x317c49cca1f1211)) (q (w 0x18d4439853f0bbe 0x2fca4cbc8c50c72 0x23a42b3899b85de 0x26343c049d582a6) (w 0x28d41ea81570eba 0x27543e688930f46 0x12ec25c8153079a 0x2fec374824a931b)))) (q (q (q (w 0x1f1452684db0706 0xc2a4eac18b0f6a 0xa9c501c2ef02c6 0x318c2b3820b142b) (w 0x11e450fc5ff11d2 0x290403189409453 0x169c048816703ae 0x62c1ea89d50eba)) (q (w 0x1f344498a351006 0x28fc1e68a2910e6 0x28a61058a029283 0x1d74518c2df1481) (w 0x287c3e687a302b2 0x11e44a084bf02a6 0x11d42368455131a 0x1cfa4a0c553132e))) (q (q (w 0x55c0ad87a319f2 0x54c14e81bd180a 0x9ec22a861b0976 0x14ac2078256931b) (w 0x29ac2ed85f30516 0x8442ff841b0c9a 0xbbc23a88e90ace 0x11e422a84bf079a)) (q (w 0x95c0a9899a84af 0x263423a88e90ace 0x95e2a989971282 0x2b243ae81671461) (w 0x1f34449829d180a 0x186c13d845504ae 0x95e2a989971282 0x4c425d89d5097d)))))) (q (q (q (q (q (w 0x20a2edc8270f6a 0x2534433875111ea 0x18ec3df886d134e 0x250631a86030902) (w 0x253404188f50e89 0x24e43fe87ab110a 0x18e429f863b1282 0x190c16c863f0bbe)) (q (w 0x23d631a86030902 0x2fcc2b383970821 0x190c16c88f502a6 0x180c2ef86390902) (w 0x253439e48f58c6a 0x2e543a3473d8ef6 0xc2a39ec4810e7a 0x1cf404c8167145e))) (q (q (w 0x1cf614986350c26 0x1bac20b8211034d 0xdb4256814c834f 0xc2c0fb8567045a) (w 0x4ac0a981bd17e6 0x69c06180d70e7a 0x23d414e864305b2 0x177c30186130c22)) (q (w 0x154c20d86390c6a 0x28412b84810c76 0x2fcc2b3412b812a 0x75c04d8a2e834f) (w 0x1d1204dc23d0316 0x1ff43d583d51482 0x21b45208c90845b 0x184c116809b0f7e)))) (q (q (q (w 0xc2c14b81a70c66 0x2b343fe409b82a6 0x138426f818b0706 0xf44566422d913e) (w 0x159c0fc822d10da 0x180c2e386330a7e 0x2bc4321890b113e 0x1dea116c4810e16)) (q (w 0x35c42b7879d02ae 0x18fc04d84ad92be 0xb640d386330c06 0x12ec25c8153045a) (w 0x56c39f409b8902 0x2e220d3cd6702ae 0x28c048826702ae 0x190c3018633042e))) (q (q (w 0x290416c82fb05c2 0xf3414e81bd034e 0x26c25d84b902a6 0x4ac22a846d08ea) (w 0x28412b84810aa6 0x634125409b812a 0x24a42e684e109be 0x1bf437486f31026)) (q (w 0x12f45ef86990b4a 0xd62050ca3b0902 0x1ec1fd812b9996 0x35943ba41a794be) (w 0x95e62387d0845b 0x100c0fd8923082d 0x165c2d58c8f0492 0xc9c36582570ada))))) (q (q (q (q (w 0x12f422c83d5143a 0x86c3ef87d30976 0x92645785610a7e 0x85412484791935) (w 0x27f416a87870f9e 0x186c3d387e30fd2 0x306421d4249857a 0x25444982d50ffa)) (q (w 0x96612c896284af 0x311c3d782e3064e 0x14fc41985ab0ada 0x2ff45574553915e) (w 0xa5c2cbc74702da 0x8f445785611066 0x204466e87688b4b 0x2b442518d2c8d97))) (q (q (w 0xaf42d286cb18d2 0x154c12088af0c1e 0x2c8425e83d5079a 0x16960b382128aa7) (w 0x2e1450c82590792 0x1d14168832719d2 0xf541e685530f56 0x9664578561097a)) (q (w 0x10e43bc8ad10f15 0x186c12c8799176e 0x12f41e78bdf0976 0xb5445785611642) (w 0x200c6838cf484b3 0x96612c855385aa 0x1b2e2d4856d0e35 0xf242d2ca190b49)))) (q (q (q (w 0x1ebc3a382d10c9a 0xf341ea82df114a 0x11e43078c690d96 0x154c457853f0ac2) (w 0x1b2e16a87888aa7 0x92412b855304b1 0x3202124c0950136 0x96663187af05fe)) (q (w 0xb543d582ff18f9 0x12ec23c82588aa7 0xb4404885a48dd7 0x1bac3e68a350eba) (w 0x11d425f83cd07aa 0x95c124845508da 0x1d9414b87d08493 0x9243c385a582ae))) (q (q (w 0x201c02584208dd7 0x14c411085d11156 0x16a42d8828318ce 0x1cf659084b70266) (w 0x165e51785970ed1 0x31a456882971679 0x1cf425c83cd0b2e 0x20cc307815702b2)) (q (w 0x1de2409c8af0a7e 0x1e2c6348ad10946 0xb4430782bd1026 0x12d416f8c968ef3) (w 0x22bc29f877908f2 0x31f23bcc8af0ac2 0x23c0168b49109a 0x1d1467489fd1432)))))))) (q (q (q (q (q (q (q (w 0x20cc16882d50f56 0x1b2c0ac88af0ac2 0x33d2016c1530ef2 0xb43bcc7a302ae) (w 0x6c18e8c4e805b 0x11b400b8011065e 0x604609481388ea 0x204c31784ab05fe)) (q (w 0x12ac00881a485ff 0x11d4236825905fe 0x96613d809b05ae 0x96416a8d390aa5) (w 0x262a12cc47508da 0x23c17282eb0772 0x55c0ac87810eba 0x1e8c51a82d113fa))) (q (q (w 0x11b423a82590f9a 0x9240a9809b005a 0xc2a016c6eb04ae 0x19340b3856d15aa) (w 0x12ec1ea84790e86 0x357c2d54249897e 0x9241768257847a 0x231429f84551ab6)) (q (w 0x1f8c3f48ce911d2 0x8f450a42498f4e 0xbbc326856d0b56 0x11e413d85ff04b3) (w 0x11e463488150976 0x2052172c60f0976 0xd62176ca6715a2 0x2f2c5c4807b0632)))) (q (q (q (w 0x5c008832f0036 0x12e41e684ab06fe 0x5640ab845508f2 0xbfc634825885ff) (w 0x11b447485610a7e 0xc2a12cc60f0c6a 0x99c3c28ce904ae 0x18d4474853f04b2)) (q (w 0xbb412bc1530c1e 0x2542ff827b05ca 0x26c47485610a7e 0x183c31a846d08aa) (w 0x1d1a12cca89005a 0x16ac11e830b02ce 0x31a4177864d0ada 0x12ec25f847907aa))) (q (q (w 0x18d422a88e90a7e 0xb9601682590c1e 0x55c32684ab04cd 0xa742d58bf10ada) (w 0x95c177830b047a 0x18d4474853f0bfe 0x26c01682590c1e 0x1d7212bc2e502a6)) (q (w 0x96644989e5158a 0xb8412c81671655 0x1f3431c853f0ac6 0x13ec0d7868084b3) (w 0x21f400f85cd07fe 0xcf419f8319084a 0x16ac2b683cb0662 0x2ec30986330a7e))))) (q (q (q (q (w 0x53411e8a1901c2 0x1f3417082ad029e 0x1d7404881671082 0x177410784ee8177) (w 0x158c12d86330146 0xc9c0b380910176 0xf5423c8bfb0eba 0x12ec51a83cd07a2)) (q (w 0x11542368475097e 0x224c420888b04b2 0xb412b87790492 0xd82016c09b012a) (w 0x69450240a380f6 0x59c1098aab0ac2 0xc9c05dc251011e 0x12f44a683cd0e86))) (q (q (w 0xb5c3d389fd0902 0x1e1c2d282d5042a 0x33743bd420f8fc6 0x20544fe821b052e) (w 0xaf438587c70f3a 0x69a10ac48115e2 0xa5c2cb8747065a 0x269c15b82da8493)) (q (w 0x20c3ba8257921e 0x33741b586e10492 0x2bc4385863b0d32 0xf3425d845517be) (w 0x12044a684bd1772 0x269c3cb42498436 0xa5c12cc60b0106 0x186c124878b176e)))) (q (q (q (w 0xb5416b82d10c76 0x12ec57882bd0e16 0x120425e8bb917be 0x14e453889a68493) (w 0x1f04156c36b121e 0x5ec3c2809d0d32 0x2ee410a824913fa 0x2bc438584bd17be)) (q (w 0x2ec3a242158902 0x12f44a68455079a 0x1eac4fe83270976 0x83c24082150ffa) (w 0x1dea05dc2d505ae 0x1e7440a8157052e 0x28dc2e58ad6842b 0x1cf422c8c670506))) (q (q (w 0x2bc4240845f0266 0x12e41e6853c8493 0x1d1c517808f0492 0x1e2c0a9848102b2) (w 0xb4415e861b052e 0x62463b42b793fa 0x1414182810216 0x18fc47185cb0b8e)) (q (w 0xadc25680831ae2 0xb5415e84810c76 0xa5c3d74005842a 0x1600281bd056f) (w 0x1faa0dec60312c1 0x55c3b382e5852e 0x83c26c80050d96 0x26c01680bb05aa)))))) (q (q (q (q (q (w 0xfec62d4005812a 0x83e34a86348177 0x120419384bb08aa 0xbb604d802d000a) (w 0x2be217fc29d0ff9 0xd419883cb925a 0x12ae03d809106b2 0x32041e683d50e8e)) (q (w 0x83c22a84750972 0x54c2408327182a 0xc9c255453d852e 0x1d4a255cc7d0e8a) (w 0x1f0416c815b1656 0x180c4d386430eea 0x95a2a9c1530c6a 0x2f541118a1d0dc2))) (q (q (w 0x35c42568539121e 0x20c2a984550972 0x12043858af10c76 0x25410a853d1aee) (w 0xbb4002802d0136 0xd6419f8c8e800b 0x1ec0d38c150e3a 0xf341938b6d17fa)) (q (w 0xb625d84bd08aa 0x1fca04dc1e70db9 0x1eec16a8b850236 0x354c00288570fb2) (w 0x357208dc00510ca 0x6f44f642158316 0x177c09141bd934e 0x27b429f86310bba)))) (q (q (q (w 0xa0c05f8c1e8247 0x13e423c85cf029a 0x59c6ae81c90a72 0x91c3a782e1011e) (w 0x290c42c856f0246 0x1fcc10a885705a2 0x1eec4fe879305aa 0x217c15e811b05ae)) (q (w 0x53600287d9012a 0x32406881af0d11 0x28dc0c28c6703a2 0x2f542d7838706d6) (w 0x84a168c56f13da 0x1d3c049816707be 0x2164168823d048e 0x11d468a83a31486))) (q (q (w 0x1e4c3f98215029a 0x208430d82d513fa 0x217c3ec87bb10b6 0x46c15e8095000a) (w 0x33450187708127 0x215c2b387b50416 0x2543ec8d530a7e 0x18d43c988e90736)) (q (w 0x1404988650c1e 0x46c0028c6a8237 0x177c49c8c6a8237 0x1f6431c86350a7e) (w 0x53600288570126 0x9ac01489311ad9 0x1f54143854504d2 0x216c4108827123a))))) (q (q (q (q (w 0xa60c5893504f6 0x13440d68bd517a5 0xa415f8d6d0ade 0x9ec1d18821126a) (w 0x9a46a740298316 0x209c48e85430b46 0x9f2105c2450482 0xa5c3b880cd05b6)) (q (w 0xafc40586bb0db6 0xa412082450416 0xe8c42d88210316 0x215c0a68d1518d6) (w 0x46c04a885f0fb2 0x1bbc3a74029800a 0x190411e824705b2 0x290c42c856f0246))) (q (q (w 0x18e431a85630c06 0x254002885f0fb2 0x290a091c11b0126 0xb9c377414d800a) (w 0x8f4123874f1016 0xe8c0a6885905a2 0x186c13d81231a2a 0x217c3ec885b1042)) (q (w 0x46c0498095000a 0x140148c6b09b2 0x2c0a002c0050f26 0x269c022868d0b96) (w 0x4646a5856f1372 0x55c06687dd129a 0x1f3c3e98765021a 0x24e18380a48053)))) (q (q (q (w 0xa204ac09100f6 0x1fa43ed827b11b6 0x1f8c20d865912fe 0x35d425780050cda) (w 0x6c435a86dc8053 0x243c19a822304ae 0x4362b78a651372 0x35e2014c0290f0d)) (q (w 0x337c1b2411b87a2 0x536068824a8247 0x29e20d8c5510faa 0x1ed42e5838713c6) (w 0x119a105c2c516d6 0x85634b82138e26 0xdac1d689b11505 0x1a645ef84bd1772))) (q (q (w 0x12125c48102ae 0xb16257827d8cda 0x1f1c47b816301d5 0x154409b81b081d7) (w 0x1bf439386e901d6 0x21b438a8bb90df2 0x4240b9861b10fe 0xa1a075c45908aa)) (q (w 0x5360c587d5029a 0x2ee20980bb1ad5 0x1e3c049c08b0125 0x1eac03d80bb01aa) (w 0x6c614e8bfd0e8a 0x6c40b6829d0e89 0x4dc2f087b48363 0x1ba40d8814d057a))))))) (q (q (q (q (q (q (w 0x5cc679870b0dfa 0x19641e684550212 0x3ac1e783d514f6 0x2f7c01484af000a) (w 0xb1425e84bb08b2 0x12e4264820a81d7 0x1b5409a8131025a 0x186c436871505fe)) (q (w 0xb1401484af000a 0x536075810902e6 0x4ce09a8133050d 0x62c48e8bb10fa9) (w 0x39c2228b9c8417 0x172c2e8826b1156 0x82c098812d16d6 0x169c49a81d7008a))) (q (q (w 0x4cc25c85db07a2 0x39e0b9818b149a 0x114205dcd190175 0x22c0778c7d05fa) (w 0x1d143c783eb07be 0x2ec06d80d901aa 0x54c25780050362 0x3ac0a680e702b2)) (q (w 0x12e422a80290212 0x1d1404a8c7c8177 0x6c42368475053a 0x1407380bb079a) (w 0x54c0848029095e 0x29ec0a680eb02b2 0x120432c8cf2812b 0x25425780050177)))) (q (q (q (w 0x36e14b878a812b 0x19643d14095812a 0x1dea098c48101d7 0x2872099c7150496) (w 0x464012845906a2 0x24fc25d84bd0226 0x1e0443e8157019a 0x5360c58a4d1642)) (q (w 0x151410582ab0621 0x29943848539121e 0x1dd45ef86991476 0x39e0c58a4d01ce) (w 0x28740d8c06906a1 0x12f434c81130232 0x5340738157019a 0x62c0418a4d0266))) (q (q (w 0x39e590861b04f6 0x23e2099c87f0265 0x16ac3068241048a 0x2ee42f080a10c7e) (w 0x12ec25e869908aa 0x2863858b2117be 0x5361e8845f0971 0x30740ab83030141)) (q (w 0x4cc32c80e718be 0x1a7a050c61b1642 0xd44089811700ca 0x92e0348a2681cf) (w 0x1a44b342ed81ce 0xa4c3fa80e705ff 0x1a645dc8a1d101a 0x55c43984bb097a))))) (q (q (q (q (w 0x28443487730cb2 0x186c5908133029a 0x31403286888143 0x92c1a88113022e) (w 0x222c0ab811b06d6 0x1c5432c88410f02 0x11fc23d80e78c36 0x28605083ad8902)) (q (w 0xb1401480950f46 0x114625780050cb2 0xa404a80a10f39 0x14f616284af000a) (w 0x1914268874904ad 0x292c04184ad0f2e 0x84c36884bb0dba 0x1c2c32c8b210c36))) (q (q (w 0x25405084510a7a 0x12bc0028029058a 0x183434287108107 0x18fc2338241048a) (w 0xf3c2ba84b90b5e 0x254050861b0106 0x1c2c25780050052 0x20e29e82c508a2)) (q (w 0x14f432c8a4b04b1 0xb1404a80a108a2 0x96625780050052 0x108c02580e31a65) (w 0x63426f85cd1252 0x12e42d482150716 0x20c1b183d10a86 0x1c2c29e875f04b2)))) (q (q (q (w 0x254050861b08a2 0x2c8425780050052 0x2540508795058a 0x12bc0028029058a) (w 0x25405081308107 0x140418029058a 0x1c2c4454029895e 0x25624087a28107)) (q (w 0x95a050c4811859 0x85629c890f0446 0x8543ee829312bd 0x1b4401686dd0fa2) (w 0x30b44a686990e86 0x1fa43ef87d30052 0x1f8c20d865912fe 0x1e1c25780050cda))) (q (q (w 0x106c32c897f17be 0x1602016c4af000a 0x4aa12bc63f044e 0x104439583fb00e2) (w 0x11541938bfd16da 0x4ae25e83cd0976 0x30543918cc706b1 0x2ff45b6807b034e)) (q (w 0xab20d3c75d064e 0x12ec22c84bd079e 0x108c0258bd684b3 0xfec56d44518842) (w 0x20c0d3825908a2 0x4ac1ea83cf0cb2 0x12f422a8459079a 0x2ec08481730976)))))) (q (q (q (q (q (w 0xf0c1838aaa8177 0x24c1ac8723069a 0x58c1938b6d00f6 0x28a095c6590eba) (w 0x4ac3ae8511064e 0x116407340a38cb2 0xbb41b540e78976 0x274144895e8257)) (q (w 0xfec0958775175a 0x39c385825908a2 0x4cc22a8459079e 0x186c59084bb097a) (w 0x217447640e78176 0x44c08b80c500ca 0x4ae1258351084a 0x2ee05d83ad01cd))) (q (q (w 0xc9c1ab85110f2d 0x1084198879d134e 0x30b45db83fd0c16 0x12f41e680eb0e16) (w 0x2ec30d8b210976 0x14014802d058a 0xb1405d8131095e 0xb401484af000a)) (q (w 0x1c5408d8130805b 0x186c0168bdf0902 0x922016c4af000a 0xa5c34840bb826a) (w 0x39e25780050c36 0x4c61f583df191d 0x24c19888430795 0x1d0c03d813106b2)))) (q (q (q (w 0x1e1c193815302b2 0x196419387e9182a 0x28d2098c4af000a 0xc22099c3eb07be) (w 0xc6421380d901c2 0x4cc1ac80930662 0xc9c5b6807b182a 0x24e32c87cd0eba)) (q (w 0x132416c8121078d 0xf3c22884391216 0x20c257841b0972 0xa0a090c42301c2) (w 0x12e41e684ab0b2a 0x1be411384550186 0x2b6c52f841513ae 0xff45e7889f0c7e))) (q (q (w 0x5cc2e885c907f6 0xc9c60a814d0212 0x226c5ea82ac834f 0x2ec09042498ade) (w 0x2cdc5b385110fee 0x54c26c8bfd15b6 0x48205dc327029a 0x69c12480bb08aa)) (q (w 0x186c041814d0126 0x39c084817302a6 0x1432c80290262 0x24e0168159095e) (w 0x1d741938c150265 0x56404984810146 0x196401680290836 0x24e06d84af000a))))) (q (q (q (q (w 0x922051c5e309dd 0x2ee24089a70b92 0x2ec3ba8c1b12bd 0x1ddc3c08481029a) (w 0x19640ab81730ef6 0xf444f940db8cda 0x39e240856f0176 0x12bc002866d0f39)) (q (w 0x12bc07580048243 0x2c8418180e681d7 0x257a073c6590106 0x3ac0738d711496) (w 0x12bc00280db0242 0x13a2073c02d0126 0x35c426a81318a22 0x18b425c83d10176))) (q (q (w 0x20c07580e708aa 0x48419386591642 0x24c257800501b6 0x36c04a8029005a) (w 0xb425780050cb2 0x116450e40298126 0x2f52016c4bd0976 0xa8401440938ade)) (q (w 0x1fc2918360812b 0x14c45cb40bb864e 0x196438d40db8a5e 0x3ae32a82dc81cf) (w 0x10ea090c5e31279 0x18ec30d871505ba 0x1f412789fc8267 0x84a0a6c8c502ce)))) (q (q (q (w 0x1a220d3c5a9071e 0x12fa124c0cf018e 0x30bc01441a7834e 0xa40e388de849f) (w 0x173420e84f684b3 0x1ebc0a68746855b 0x115409983d5052a 0xa425e84bb079a)) (q (w 0xa543f54133812a 0x4ce0148133029b 0x1b7433f87030245 0x174c13482db0db6) (w 0x89c27a80e501c6 0x242c5ea84230842 0x35345db83fd087e 0x12ec5ef824f185a))) (q (q (w 0x186c5908083097a 0x1b3a091c2590266 0x8542b786db17aa 0x2f7c09183cf185e) (w 0xa45908083097a 0x48e014814d0266 0x203c099c2950051 0x93e14a880e829b)) (q (w 0x2544af80290246 0x259c0c888ba8247 0x196468e8814858b 0x8c3a58b8685bb) (w 0x44c08c841f06a2 0x84c35980cd05db 0x11ec23f8bfb06d6 0x11fc25f81a70236))))))))) (q (q (q (q (q (q (q (q (w 0x1ae417641a788f6 0x33c063885c85db 0x28740d342ed85da 0x69e15682ed08f6) (w 0x69a156cc631021 0x39c2b682ad16a6 0x71c30d80eb05ba 0x30bc12c84790052)) (q (w 0x11e4014861b18de 0x257c0a681230902 0xa6c0144095812a 0x148c48f4029812a) (w 0x9646b18028812b 0x34f41ae40298266 0xac403f8b6d064e 0x297a073c09d02f6))) (q (q (w 0xedc1a680170242 0x1fc05d8c1506ba 0x4418d40eb864e 0x48e0b588f08243) (w 0x48a099c20d0b1d 0x9f40a6c4710cd6 0x8365798830834f 0x26a12cc0971a15)) (q (w 0x8540d6860d048a 0x26e29c89a7037a 0x69210ac0d916cd 0x347c5a74037806e) (w 0x5bc69f89c7191e 0x1f640d384710cde 0x11e4680427d8052 0x6dc3ed87e9021a)))) (q (q (q (w 0x1f6433784710fc6 0x2c945a642dd8052 0xc9c60a820f05aa 0x1f64238866f05ba) (w 0x9f60d3827d0052 0x1fcc16682ab0415 0x15142a182930622 0x299440589b917aa)) (q (w 0x216c632856f1476 0xa4002870910be 0xa442b827d034e 0x121c6898aa685bb) (w 0xb462b782d10b5e 0x158c2d483cd0119 0xaf431b853f0ac2 0x91c120874f19ee))) (q (q (w 0x186c2b782d1047a 0x1e4c26c885b1042 0x177c0388c650082 0x2b6c3b687f30186) (w 0xa45fe8b37166a 0x2361938c1516da 0xf7c1ac83c30149 0x91c3a7807b02da)) (q (w 0xa743f982d1047a 0x216c410861b18ca 0x23468a87930052 0x1dc416e84d9064e) (w 0x69c42f800504fa 0x7bc0eb408d8052 0x28dc36782030e0e 0x27b42d783871102))))) (q (q (q (q (w 0xa12168c56f17aa 0x19042e585c71886 0xafc35d86db05b6 0x1e4c06687e119ee) (w 0x31ac014885b1042 0x15bc16882450482 0x216c410861b18ca 0x217c00284d90052)) (q (w 0x69c04682dd0052 0x19bc554408d84fa 0xbb6554875685bb 0xbb2181c1711705) (w 0xbb60d3808d0cde 0x6da184cd6112d1 0x5ac69443118052 0xeb65928016870f))) (q (q (w 0xb54308820f072e 0xf0e238872317ce 0x15bc0de8b230b5d 0x45420f809a837b) (w 0x6f451d81cd0a5e 0xf0c2b78a651372 0xc441c380d701ba 0x30c238827d1212)) (q (w 0xbb40848309107e 0x27e20dec1a7011a 0x6dc43982d10606 0xc240de882510d2) (w 0x11c413e80290c36 0x69c04682ed0212 0xd5a0dbc08d0cde 0xe420dec36100aa)))) (q (q (q (w 0x25e3bd866f012e 0xb463c08d3f1469 0x130c23c80830135 0x26e2b785a9079a) (w 0x14fc2b0820d05a2 0x177c1938c150c62 0x19bc04b847115b6 0x83404d8be6812f)) (q (w 0x177c318853f04b2 0x25c084847115b6 0x9f404681b70cde 0xeb439c408d834e) (w 0x35c10783970c22 0x1fdc16a8b4501ba 0x19bc41f80c31212 0x69c43384710fba))) (q (q (w 0x25e014808d10b2 0x18c42b08b25190d 0x177c1938c150cde 0x2164238809715b6) (w 0x1dc2046c029011a 0x25e04680290542 0x240c04b82dd029a 0x320c0464097812e)) (q (w 0x5360a6809b8052 0x2e9423c810d18c1 0x5ac4e384c7176a 0x42437a8471038e) (w 0x1b22086c66f0052 0x5ac5928d3b138e 0x26c238866f021a 0x25e0a68097011a)))))) (q (q (q (q (q (w 0x26e1ee83e90021 0x4360728335084d 0x20d20a6c3ff1785 0x148c07541a796aa) (w 0xa420d8771036f 0x6da106c097011a 0x240c04680970836 0x178c04a41b7841a)) (q (w 0xa4641420d95b6 0x195c0cf820c84b3 0x96423881090536 0x25e0468097036e) (w 0xd820dbc4991a8d 0x93c04641db83b6 0x9ec4d2408d812e 0xa4002866d011a))) (q (q (w 0x1414e87f2800b 0x1601487710052 0x140848ca50625 0xa84002c029011a) (w 0xc4a04bc0290ee2 0x1404b81090536 0xa40b24005811a 0x8ea014c005011a)) (q (w 0x6ca046c291027e 0xa4c6004097844a 0x19bc16a820f072e 0x16002802908e2) (w 0x7da014c1a3164d 0x185c21a8501128a 0x19e461185dd0c2a 0x4fe17486630b0a)))) (q (q (q (w 0x596434818b1499 0x27aa0d9c49516ed 0x11843cc420d8206 0xab211dc8871766) (w 0x212c445823b0952 0x20440d9885a8477 0x2c54215820c8367 0x6cc40884950bfa)) (q (w 0x222c425823b10b6 0x8362c389fe8367 0x20a11dc103085d 0x212c0d9863b06e6) (w 0x16745f440839022 0x6ce0f4836d07d2 0x1312127c4690825 0x104212cc49108d2))) (q (q (w 0x356210ac419042a 0x207c438427d8936 0x2b6c69542ad90c6 0x100c235861107e2) (w 0x17a2168c46b0986 0xb4216ec17f0302 0x123c63442ed891a 0xc2600287b88607)) (q (w 0xb46337849105a1 0x18c447882d719d5 0xc4633784710c6a 0x11c43188bb51a59) (w 0x19bc16883110526 0xa645da82388623 0x19bc188800508e2 0x1414c88c68473))))) (q (q (q (q (w 0x1e4211cc239095e 0xcec216431196ea 0x30ac06f89fa8627 0xc4442343738802) (w 0xc463f8876f0fae 0xe1e00c83730f71 0x133c04289af062d 0x10046048c2b1652)) (q (w 0x3343c8439185a2 0x11c41c88310872f 0x8e414983870cde 0x281416b80368623) (w 0xc942b083a10c72 0x233a01bc66f07ce 0x10245a543918926 0x30ac5a68493162a))) (q (q (w 0x35821d6c5fd0802 0x177c09943c38cde 0x158431889d30bba 0xeb41e1832f0916) (w 0xa4c1c3831108e2 0xa5411c82d10cde 0x8e629b86408267 0xc6a168c4930625)) (q (w 0xb4454c840906be 0x124c2fe83db0676 0xde23980368623 0x3da189c4931561) (w 0xa5c09940f78bfa 0xc4e0b583128267 0xe1e3e882a3102d 0xeb624185750c89)))) (q (q (q (w 0xf1e193852309e1 0x26b448c84470109 0x16441a38b808797 0x41407e831687d7) (w 0x1ee03d8744883b 0x10ae197846f0821 0xdaa21cc2c71a5d 0x11c27d443b88ae)) (q (w 0x10fe4658117008a 0x119e18c831b0859 0x13b21e8c3d11445 0x181c52b446b8a1e) (w 0x11ce23088f30c4e 0xa1a255cc370b51 0x2b6c06185e318a6 0x189422a853f166a))) (q (q (w 0x141a256c3270c4e 0x17e41a0817d0302 0x127c63e44f58f72 0x143f844fb894a) (w 0x14f628e8afc8a0f 0x346a16ec40105b9 0x12222a1c5eb0ca6 0x115431444898e32)) (q (w 0x137618f84dd0832 0xa3a2a2c4a706fd 0x13ba147c60f0caa 0x15460c0817b0aaa) (w 0x15122a9c3ab11f1 0x147c48f45458942 0xdfa2b1c18102f6 0x132c234846f07b6))))))) (q (q (q (q (q (q (w 0x11bc4e24581898e 0x1264247837f0b1f 0x1cda2c0c6650b02 0xadc3b14591852e) (w 0x1eac52d828a8b2b 0x6040bd89908b2f 0x1e122cec4eb0ad2 0x7ac2ce45a588c2)) (q (w 0x282a2cec18102f6 0x65c2cb45a78592 0xaf4230845d11f2 0x540bf86250c46) (w 0x165e3e187b302f6 0x10b42edc5fd0e6d 0x1004594833b0a8a 0x6400780050e62))) (q (q (w 0x176c16e4545802a 0x2ca42a2837f0c22 0x3c41d80050e62 0x13da16ec0150032) (w 0x1e122a2c4f9154a 0x169431445e18592 0xb743e585410b4b 0x18b415e828a8c5b)) (q (w 0x30c0bd817f0f56 0x139422a89928c5b 0x13744aa44e59426 0x150431684e504fe) (w 0x137606182dd0f96 0xdac272c457151d 0x2eb41fd889b10ba 0x14fc2b483810736)))) (q (q (q (w 0xc9c3dc873909de 0x33c0638b99013a 0x54007801903d6 0x1f0c3d9818102f6) (w 0x1692316c0c30f96 0x60419384ef0a7e 0x5fc14582bd0f96 0x18b43d585a582f6)) (q (w 0x30c2ca84dd0f7e 0x1ee226ec2dd0b3e 0x2d7c1e78a1d0256 0xe6c25f85c90c0e) (w 0x15a423081570c46 0x16942778a5b0a7e 0x1674291871d064e 0x6040bd81eb0b3e))) (q (q (w 0xb743e587c30f66 0x4ae00a8019001e 0x2dbc2fb80e11725 0x1f3430185c905be) (w 0x5f40bf89e10c46 0x6400a800f0e6e 0x172c30f82828b3b 0xf3c12085968b4b)) (q (w 0x262461b85a90b56 0x1ee42ce84570b4a 0xe6c2cc8b5f032e 0x14fc2b4836d0702) (w 0xc9c39c871d09de 0x7ac2cf809d012a 0x1ecc0f8818102f6 0x1e3c26e82dd0f96))))) (q (q (q (q (w 0x5400c800f0256 0x349a095c5950f7e 0x7ae00a8019001e 0x150438e87b50f56) (w 0xb743e584dd0256 0x4ae00a8019001e 0x4aa0f8c2950e6d 0xa6439b412b9a2e)) (q (w 0xb7600a800f0032 0x5ac4e5412b8256 0x165e23484c689bb 0x5ec4e68c130f7d) (w 0x606312853f0302 0x1a1c1fe84851721 0x33c06680c708ca 0x18140c045998e1a))) (q (q (w 0x20ec00287cb0f9a 0x5400c800f05ba 0x1f2c0f5878f0bc2 0x3c16e883b000a) (w 0xdfa0c0c0150032 0x16020f5c46f08d2 0x60409587bb02d6 0x40c17382908257)) (q (w 0x5f40bf87370bfa 0x64007812b0e62 0x40c59c412b802a 0x176c18d8a768303) (w 0xb7639b812b0632 0x12b22c0c0e1085d 0x30c00e82c91292 0x30c4e744ad95f2)))) (q (q (q (w 0x62c3da8a130b3b 0xc5c256871f0a82 0x24ca256c12b0636 0x91c2d845a58a42) (w 0x105415280de8bb7 0x4ac13d831b062e 0x1425687208bc3 0xb7424585e11076)) (q (w 0x4ac1bd836f06ea 0x17862a087b4895b 0x2624163818f1925 0x181c2318c368c3f) (w 0x273431485a9031e 0xb242a08175032e 0x4ac18d8ae68c5b 0xd7403e83f88c63))) (q (q (w 0x1423b463986ae 0x167c31c85291076 0xb742458319062e 0x4ac1b7837506f6) (w 0xb7631884ad0e3a 0xf34291862d0e3d 0x37c03f835906ba 0xb745b98721003a)) (q (w 0xc6418b830d082a 0x12b438e827b0636 0x1fc06f42dd8256 0x1ce428d835d082a) (w 0xc6c18c831705ba 0x12b438e827b0256 0xb74149878e85bb 0x3344b942dd8e6e)))))) (q (q (q (q (q (w 0x88c5ec430d8592 0x12b627e88a706fa 0xb0c1658cc111f1 0x1082316c46308b6) (w 0x12e2318c3fd03ea 0x123458b463988f6 0x195e0b788d28cab 0x24ca212c5c90849)) (q (w 0xb2c312466b975e 0x105233fc6c514ae 0x18b44e6468d81b2 0x150430289e117f2) (w 0x299c00882dc8c5b 0xf9c5c5801b0d23 0x1a7e492891c8d2b 0x177c1cc84e70c01))) (q (q (w 0x104c20c88ad0bb2 0x139e22e84be8733 0x21f2106c3470419 0x5ac559469d8d3a) (w 0x33416482868d6b 0x60c364c7a30d73 0x1b5614c881a8d97 0xf41ad46e1912e)) (q (w 0x2be41938b6686b7 0x1bbe2508b608dd7 0x105237ac0fb1539 0x1c3601e87038072) (w 0x1bd445a47138802 0x10044738469146a 0xbd453681128e2b 0x133c40d42f582ae)))) (q (q (q (w 0x10043c08b6d0e46 0x226238ccb990072 0xf2c3d184750592 0x17f426787230166) (w 0x10043e682871036 0xd0c17a43cb8186 0x200c06b87a30e46 0x1c6438a88650796)) (q (w 0x30c5af83270306 0xcba17acb990072 0x2a6c2198447077e 0x10b21e5c5f90802) (w 0x14062fc8501078a 0x16ca02dc05b037d 0x420dfc5f9068e 0xd6e1ad846f08d2))) (q (q (w 0x16ce200870d0de9 0x276c18f88e10d39 0x60c0d480010f02 0x1fa443984010836) (w 0x1bd638982f50b66 0xd22381c4010e05 0x35c51a87230926 0x104420a846f08d2)) (q (w 0x6a620087030352 0x125c3e68a9b0d39 0xf418f88730306 0x16cc37a88650352) (w 0x1004127403d85ea 0xf6617803c8353 0x2262127c46f19ad 0x200c42a80050d96))))) (q (q (q (q (w 0xf601e86e10526 0x206a17ac4051529 0x2d8201eccf5007a 0x13542354349891a) (w 0x16ce194868c88d7 0x104a30ec5c70c39 0x114a346c40501ae 0xd2424680b50baa)) (q (w 0xa1a0d4c4010352 0xc620fdc1fd03f6 0xda234ec039016e 0x6a406f43698cc2) (w 0x11a42098ae111a2 0x157c66c41a9880e 0x1b2e62087668abf 0x1b2c06a80710f1d))) (q (q (w 0x1b2e03180c3005e 0x42370c52116b1 0x3054042c0850676 0xee41c98c7c8deb) (w 0xf1c3fa4703888e 0xcb61968b10878f 0xf84386c46918f9 0x93c45484cb098e)) (q (w 0xfbc1f18c7c8e2b 0x239c19385a487c7 0x31f21f7c5d90bae 0x1c6624985a588de) (w 0x1c6e07a80ed0f1d 0x269a393ca650fed 0x1bcc3678a2b0c16 0x214219473d8de2)))) (q (q (q (w 0x100459489190942 0xe9457044338206 0x14e624085388e97 0x11543b3867d0f11) (w 0x1d4e1a38a908cfb 0x1faa3abc00b01bd 0xfb463e475d8206 0x3f43c743e187c2)) (q (w 0x19d467f4763820a 0x150451d47798bde 0x11c41c88c7c8f0b 0x1efe06c8cc28f67) (w 0x1c9e19883410e4d 0x31f42c6855f128d 0x185452487830b86 0x1ffa3c1c7ab0c2e))) (q (q (w 0x91c60b47c399fa 0x19cc28e86008f97 0x1f3639e85448a3b 0x31f2409c3e9157d) (w 0x113c2f4442b8856 0x2de05980b70862 0x112c1e580bd0bd1 0x100405b8413082a)) (q (w 0x83205ec4d50bf2 0x155c638420d8bf2 0x209e0ad81188797 0x188a38dcbfd0e35) (w 0x200429f86051306 0x6d2418c8bd09d2 0x2b8465041b584ee 0x11a41a486550826)))))))) (q (q (q (q (q (q (w 0x17e420081bf0856 0x3600680bc837f 0x17a42cd81f304f1 0x113c27d850b12b2) (w 0x100458e8b170696 0x1eda13bc3710bf2 0x9dc3c78ae1088e 0x135420087ab001a)) (q (w 0x10441cd8130801b 0x10040068c7d065e 0x17e4200875309aa 0x1fcc1978830801b) (w 0x13cc26c81bf017a 0x6d4401820d0b3e 0xac43c784010bf2 0x34286819b0372))) (q (q (w 0x200a098c7ab09aa 0x105a0cdc4d50f62 0x27840d284550072 0x13b4400853f0ab2) (w 0x13cc26c88bd18e2 0xc9c286859f09aa 0x34098819b0802 0x4c607d878e801b)) (q (w 0x66e08185fd086d 0x6d60ad8c330ecd 0x30ca04ac19f0129 0x1d9c2838703076e) (w 0x11c43c487f315c6 0x2b020cfc455079a 0x67c1d241b98bfa 0xf6c4d58c7c833f)))) (q (q (q (w 0x31f41ed8476837f 0x32ca106c19f0726 0x15b43df85a915f2 0x17cc17786510296) (w 0x1d9c25c84811006 0x1e2425f815302ae 0x11a4225844d0fe6 0x1edc3f8820d0806)) (q (w 0x20043818455079a 0xf82106c7fd033e 0x9e6106827788d2 0x2d82158c66315dd) (w 0x1e240ab876701e6 0xedc58a43e18bf2 0x12fa20bc5f90e06 0xf3420b8c7d07c2))) (q (q (w 0x1fcc1c9870308aa 0x112c15843e184f2 0x12e4240880308ee 0x11541e683e10fe2) (w 0x1fcc10683930e06 0x1faa106c19f04f2 0x1eac04284490372 0x1c0c61983930e06)) (q (w 0xf3437384be8373 0x6e60dc876708aa 0x6e43f983db0e19 0x22c0a441b98726) (w 0x31f41778b488117 0x9e61c984c108d2 0x52c66187bf116d 0x11240a9876705de))))) (q (q (q (q (w 0x11dc25f8ae3089a 0xf343c482790fe6 0x67c1c9870308aa 0x16bc1218bd884f3) (w 0x23cc3a289a70a8e 0x1e241f187fd110a 0x25dc3f9846904ee 0x181448d89e1040a)) (q (w 0x6e43f882791006 0x67c400820d0fee 0x11541e687f90fda 0x17bc58a419f8f86) (w 0x8362ac8c708373 0xf1a13bc0c31331 0x1fca13cc53f0a82 0x128463e43c79306))) (q (q (w 0x10bc1dc84110646 0xf86200819f0e36 0x105e25084a718f9 0x141c3f98c6d05d9) (w 0x2d7a21bccfd0ffe 0x33f43ff8507033e 0x1ffc5af85068893 0xd5a227c46d19fa)) (q (w 0x113c5948327010a 0x33f43ff85070f56 0xc4c63e444f8892 0x141c337803705da) (w 0x113c2918cfd0ffe 0x8ee23c823a806f 0xc9c1ac86cb0f11 0xcec01b87f31732)))) (q (q (q (w 0x112467e87ff0a0e 0x141c1d28b5e806f 0xde01b8cfd0ffe 0xdc3fa87270a0d) (w 0x11261f98b128627 0x141a227c077158d 0x130667e87ff0802 0x33f43ff8b290a0d)) (q (w 0x3cc20b842e8a17 0x11545ff459b8ece 0x10b416e83b90976 0x17f426789af0476) (w 0x21413987f30fd6 0x13042838c7d0f56 0x1fca11dccfd0ffe 0x166c11d82730dce))) (q (q (w 0x1ffc28387ab010a 0x18445d4423b99fa 0x2ca42cf80370476 0x8ee67e87ff0a0e) (w 0x8ec32c83131005 0x1d2a189ccfd0ffe 0xf443e682dd0746 0x1fdc44280fb09a2)) (q (w 0x105c3db842f0282 0x196440183131652 0x106c3fc87ed0476 0x167c01b87f50a0e) (w 0x1ffc13987f30982 0x17d4534423b99fa 0xfc466484c284e7 0x8ec3fe87f318da)))))) (q (q (w 0x21401d890c8627 0x1eac2008b290822 0x33f43ff85070686 0x33f43ff850711fe) (w 0xcec23c83a50983 0x17e667e87ff0a0e 0x56425d84550981 0x1ffc283833b0626)) (w 0x31399fa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(2,16979533911),(3,2150098844208105591415719610859524),(4,19949194611137382822494212),(6,1040457422433845300),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496796),(16,26391030702085),(19,7181320242),(20,1062975421308903557),(22,1010193228122421062063626649629),(26,66800826099900788803485832),(27,139103590318132),(29,7342691439533838475398),(30,17047003262),(36,391858250309730311),(45,609136625549358428175966994583),(51,152464114477142015958780054168560415612934),(61,810732054760554512),(65,876630),(66,981902929958592674),(68,1135030266031128724),(69,8191075029339883053191),(70,4990062079387739507065241734529185),(73,572019281995980887),(74,125909249368197),(75,1324119320187691014),(77,132505782591621),(78,15504023716),(80,572010484829118496),(81,1062975420302393508),(83,9408979023553701060770),(84,283753167957860360),(91,74357276821027540949966995),(93,125908041408665),(94,69823915677937120580886660),(95,14161494171),(96,9113637413006729183379),(109,16107003984),(115,1044962122512277657),(117,76473118415829319271391385),(120,17614238568165740544017971682778382365),(123,968389381894627481),(134,463922444504342535),(141,508960089374457885),(144,65894242622850079749456006),(145,140753663434972),(149,1335409),(151,2271899778577775274351287710793772),(152,7932910682650155450420),(153,16980385975),(156,1139547059999326328),(157,56631627227183),(158,1148555360443678942),(159,77078097884011944035672226),(160,14899929223),(166,51682885181459),(168,631416523462150734003139920014),(178,125351506649129),(185,548888),(186,59380540940324),(187,936845489248256140),(188,463924644199129120),(192,15503909047),(201,10773132750418941878276),(202,10773348923201055662084),(203,68726724976693),(205,999917328870719671),(207,121510062096436),(210,810742502202318980),(211,131949919002691),(212,1013430327111483544),(216,123615875086324775648419849),(217,76775681921134051743604901),(218,549710364511234482825064620049),(219,9408920465212465315952),(220,136904097587398),(222,127557309071495),(223,69823768085966836678950964),(224,1035927981531660455),(225,1035923583082487942),(226,1035927981531652230),(237,1044949475913965733),(241,17114521750),(242,224305472905220),(243,1806001728584532012),(245,123709890871459),(247,831924723608170158328480210953),(248,92918531539076),(250,68726725271643),(251,102266259734690),(253,29140346839060),(255,37480832969660160073408558),(256,55531914371117),(259,71335183677961894102442152),(261,3726584609449915523078),(262,1085494519158833325),(263,1153060607593316540),(265,307041169708493860410606764060),(266,70126147137333933349601433),(268,72846599224890719823233164),(276,9445881522748665594029),(277,9445818463007429484711),(278,69521647099827096631287832),(280,9408924972110560551080),(282,5132071149981424160061995609325730),(284,572017632728301606),(285,139100301434932),(287,277332120402588641210264829996),(292,15089733919008555704326),(293,184665178854596613),(294,102266461036706),(295,1153054010859167904),(298,8892267488468502978696),(299,906210496653181138927253831743),(300,123709756670112),(306,15101255863),(307,139103053660188),(310,19949416080169151068422148),(311,563012082607079492),(313,9408979020804720935127),(315,14430011413),(316,54407897620814292639916084),(318,1013430876330262673),(326,88859811116179601865359365),(327,1148557009375502524),(342,9298244455434923311200),(344,1148555360108077278),(345,1010196855158174857030877593632),(346,138553766846531),(347,1335449),(348,572025879736918076),(349,77380587633858430155210914),(354,3726683684792017559557),(358,69826370846779),(359,68726255394893),(360,1108009217821393103),(361,2150158270771006118243477641109550),(366,80273342496881),(367,1564798),(368,12819202210),(369,140200551743650),(370,12080848948),(374,1153060607929049303),(376,8301967182756507205777),(377,77380661402821424854696098),(378,13154820243),(380,238718270792957957),(383,238713322386694149),(385,9445881521098324664503),(386,76473081297118850762317849),(388,139102583545977),(390,563000534513197081),(391,55529833930793),(392,8560302678328783331490),(393,626464762604005871968017686545),(394,224307217989731),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(400,178125984538628),(405,70126147164335738092437637),(406,125909182554260),(407,125908712800453),(411,1468220762757849094),(412,1468229558850871302),(420,1108009218089869462),(422,1035945575865442438),(424,15089828501747556081668),(429,123708883902597),(431,127557309087877),(434,1513271053555212304),(436,77077913376038260135559344),(437,15053020595190753755202),(439,923326993851793540),(441,9335065929422772306066),(442,932334193106534532),(444,71335183677961894102401192),(445,986377388634980484),(446,563017031214809165),(447,119860593524899),(450,8275532637455916043283586448203842),(451,12214796328),(452,27808282570471177405546516),(456,1153045214430683343),(459,963817602814255125),(460,9445872513350320750740),(466,1139532215585505332),(470,572019281593229374),(471,38387453479846891496267846),(473,968383332164452484),(474,14765711556),(481,16980385999),(483,1008905280966860852),(484,131957436235919),(485,1085494519158907076),(488,508967237811183693),(492,1013430876867526816),(496,7933041312880959627316),(497,8302016732799110881332),(498,77380587593332633129156776),(501,9408884439714182652111),(503,9298280545262623301857),(507,70126220757660545743331415),(516,122060220588179),(523,1004420928095289396),(526,7932987261437885997188),(530,67625804152854),(533,69219305189670870863740980),(535,122060220711062),(537,1139545960084856994),(538,8892375605650314944687),(539,9335038888578990735412),(540,562979093835259945),(541,1010196854899879905402200621122),(543,3800484196624749502471),(544,59380540940356),(545,140203907317905),(548,140754602958993),(551,950348592085876873),(552,262474119405294048980687765580),(563,74357129229031411410845828),(565,1121523316177797284),(569,2535581007852144903101537122107421),(580,262472306053458114634320543810),(581,981902380337037398),(597,2292179711394285029385142635282476),(598,11602063208965522711374057272266487247379672547372),(612,572007736318550042),(615,118211594346631),(617,262474119626695511910847709250),(619,15436906723),(621,486444287844851717),(622,140752589611216),(626,68726725288027),(627,563003285104599072),(634,127558852304982),(637,9408843898519966613556),(639,9187550532977523703905),(640,70126220951342273326080198),(642,1071984270166769830),(643,1139528365549494324),(644,1148557009912176828),(645,139101979705396),(652,16980582631),(654,136905708413157),(662,91816603738182),(665,252559716803036370987714134020),(666,62129655373895),(667,67627347927078),(668,4685981958111478079526),(669,549493036447842323),(670,616566985794377865346520776836),(673,77078356174462170967818414),(674,12027772588649064611918),(676,563003284902903825),(679,13429734148748914294828),(680,1139543212245418147),(681,2150170653798176453410861072367660),(687,9445818460806594298029),(689,16175112355),(691,1080994217999302828),(692,1135039063399170220),(693,633901471333153050184327495884),(703,9150553446643296927864),(704,122060220710935),(705,906210194089666827543739220009),(711,140752589529248),(712,84122438516868),(713,9408884439714383716527),(714,1335320),(715,1153045214564933792),(716,67294743390343628106073905321132367893),(717,7933018794882821947416),(718,13154099221),(722,8302030248547540434996),(723,4612194980714175078429),(726,51683154124822),(729,14094114949),(749,508966136889810961),(752,4612194980714175078420),(760,16712130662),(764,1139520119212073012),(780,1144052860663316666),(782,563017580164972605),(783,563012082606710829),(789,2150185501824502583400235148558340),(790,38388006967747942472499229),(792,563009333156831302),(796,436899747497435216),(798,32038784983802034472189980),(806,1153061708313116862),(807,9408947495606255190178),(810,9076811514592211124359),(811,1148541614937571481),(813,17114800369),(821,76171182117838041390915780),(828,1148550411634221218),(829,1751936540138848260),(830,8154271612081942544436),(831,556722723944823243670832252445381093605405),(832,1787965337157812228),(833,103912238432348),(834,1751958533056086060),(835,1823994134176776196),(836,1842008532686258180),(837,9224412492627606724791),(838,14765432979),(839,3350793),(840,8855419053362740609158),(841,37782916774036839080493084),(842,1080987620258488526),(843,55531578957860),(844,572010485097168925),(845,3350805),(846,7342610376390283010182),(847,4612140932571314167849),(848,3350807),(850,3350811),(852,3219749),(853,3252517),(854,2028404386586195586886435954900998),(855,3350821),(856,138546988802140),(857,3252519),(858,17181712591),(860,562979092895604761),(861,1769972931565568044),(862,9076766462650871070886),(863,1783483730447679532),(864,968378385771675814),(865,1819512527466643500),(866,1842030525603495980),(867,33853833920188962826453008),(868,9371513511720534704153),(870,14352044320389790793794),(871,14499618272979467206722),(872,14794766178158820032578),(873,32989308690452),(874,17047691390),(875,508963389318750249),(876,563017029805285453),(880,136904567292102),(881,68723436593188),(883,810701262730567705),(884,3252549),(885,8560320673483221794948),(887,135254628819094),(889,3252551),(890,9335020887380460077218),(892,14942340130748496445506),(893,138554573168781),(894,14610298737421724516418),(895,1153054008510218385),(896,1148550411634450594),(900,463926292795170823),(901,8523702366),(903,477416199010238508),(905,14429757573),(906,9445818456956625748020),(907,80273342496875),(908,68010305596595144383430708),(910,756685010740740136),(911,1026900988382969956),(912,1134987379439861884),(913,1143994578694602878),(917,1080944183911415920),(918,118211393142934),(920,963850593599782998),(923,100065357119620),(924,1035908187637710950),(925,684627416702812184),(926,6632662411320140293001569326694466),(928,657604719426961424),(932,56631426015279),(938,109408320004134),(939,810731505810817159),(942,118209580818484),(944,136904097587350),(945,7932924209393097015348),(949,1044961022799741061),(950,1008886589873487968),(956,136904567431383),(961,633902378396466153427939262516),(962,4686036006804967432233),(967,810728206269186100),(973,999908529421893767),(978,391835709717291015),(980,140204511797470),(982,563012082607030308),(985,633901772974222062142908432436),(986,486444288650321940),(987,15503966423),(990,69827176046639),(993,12080578612),(994,486444289657053225),(997,508929300431577105),(1002,454900949786730537),(1008,391835709247488007),(1015,33853833920188962692194320),(1021,319781964573900807),(1027,2150098844208105591415721020260358),(1033,9445818460808205148336),(1039,132506520920200),(1041,1117012568181407864),(1043,436862909092601864),(1045,1040457421293019305),(1046,8389484636),(1047,62128782958640),(1049,1153061709319733421),(1051,77380587633869427754893516),(1053,1116972980930379896),(1057,756688860038086696),(1070,1012666085185398941849200246788),(1077,563012081197621296),(1082,572025878461669447),(1088,572019280922157135),(1090,8855473082259450224692),(1092,572025877991931983),(1094,283753167957860388),(1101,463924093772251215),(1102,69827377741886),(1104,1148541614803255456),(1105,1148536116574019782),(1107,572025879736934462),(1109,51682885394454),(1111,1153061709319864540),(1112,1148539965200285846),(1113,17114521753),(1114,123709488226454),(1116,14094344325),(1119,141303955292256),(1120,138549270642784),(1121,60480052568134),(1122,140204712886460),(1123,136350247354464),(1124,141295700902008),(1126,8053391384),(1128,810731505945059460),(1130,17114603740),(1131,1139543212245663940),(1132,1062975421309026473),(1133,1253416),(1134,10200875032),(1135,327704),(1136,127008023134358),(1137,572017632124526614),(1138,1153060609606779061),(1139,15101214925),(1141,68725651243067),(1142,3763487110841554223108),(1143,14765629588),(1145,68725651234845),(1148,262470492037476332793191841836),(1149,756658066396815377),(1150,896315842521899142),(1151,14765711508),(1152,508929300297359377),(1154,936862535100989575),(1155,810736453881167924),(1157,69825498669118),(1159,572019281996005438),(1160,1153045214363123867),(1161,563017030140600349),(1162,9076816019291618558130),(1163,70124929098225129814695956),(1164,135254830145686),(1165,69827377725500),(1166,454896551270432809),(1167,127558718603428),(1168,8523080338336983064600),(1170,68725651243059),(1171,16711352344),(1173,2271904730338006202848682145497134),(1175,9445881522749001547998),(1176,2150190453584585897409895756611588),(1177,76171182117838041390874820),(1178,454892702644117542),(1179,563003285104230429),(1181,68726255132717),(1182,1139538264443338957),(1183,463926291520200745),(1185,1080989267109322861),(1187,1148555905367113890),(1189,238708374383042568),(1191,114905475416096),(1192,436871705521209361),(1193,69825095983126),(1195,75318694191124),(1197,69825297104947),(1198,980480551227301170646341804054),(1199,1139537711398584407),(1201,9445881522749001547966),(1202,16711860310),(1203,238708374114467845),(1205,140204713017532),(1206,1044961022799282309),(1207,1148555359906676919),(1208,819724959559196725),(1209,563000534983155732),(1210,562979093835128857),(1211,572010485164728400),(1212,238708374383042582),(1213,572025878662783005),(1214,572010485164728352),(1215,9371909852130196578344),(1216,1126035161940942995),(1217,810716658913746996),(1218,999887088206897294),(1219,563017031214735452),(1220,563017031214342189),(1223,140754200355045),(1226,1044949475913932933),(1228,14430011540),(1230,9445872508950931685538),(1231,9445818464106941358256),(1232,60480052420678),(1233,495452589698629654),(1235,572024230469492830),(1236,614087781132905173920030982280),(1239,118210789040275),(1241,262472305979671133941301526556),(1242,98967322140813),(1243,140204511772897),(1244,60480052568102),(1245,1144046262788087982),(1246,314470321470415540720478142508),(1247,1139547059931512928),(1248,1117025213370474616),(1249,67627347927110),(1251,1153060607928934560),(1252,69827377872990),(1254,563017031214735420),(1256,139104395993248),(1259,115461875736729),(1260,572025879736934494),(1262,132506654630014),(1263,1013430327111630998),(1264,69827377856604),(1267,936845490254913671),(1268,572019281995890736),(1270,572019282331623472),(1271,9408965512751395758175),(1272,56631627399206),(1274,1071978770998018193),(1275,138553499295951),(1278,139100905914530),(1280,69827377872958),(1283,140754200363223),(1284,553998283530739753),(1285,4612194980714644938793),(1286,9445872508951535780002),(1287,218258158952452),(1288,563003286043729945),(1289,563009333827960868),(1291,91820294275113),(1292,102266460979345),(1293,810731502320386081),(1294,123314603042287727034376258),(1296,572024229395554336),(1298,122408425186410819356295234),(1300,9445881513949015679129),(1301,119688342092277903713206338),(1302,968371786755506323),(1305,3173137230899041058820),(1306,1144034165945630846),(1307,307042076661112988414421516332),(1310,990847447385677865),(1315,8191210140627239051399),(1316,132503634845858),(1319,454889953395154949),(1320,17114833111),(1321,140202162667727),(1322,81915763957768),(1323,309519165997544756919495245870),(1324,743156063674769425),(1326,17114521783),(1327,16980263117),(1328,1117015317564457080),(1329,1139547059596484728),(1330,572019281996062790),(1331,1080983771162443888),(1342,1148550408748531872),(1343,100067437314064),(1344,262472305868950137102397882384),(1346,342311506240749574),(1347,14429888645),(1350,16912916604),(1353,135254360342735),(1355,633902378359595187678180262094),(1361,756673463385301032),(1365,7674638256168252850309),(1366,14315177864286972772396),(1368,1153045214564835488),(1369,140752589545632),(1370,1035950524204638342),(1371,563012083211083824),(1372,122601385640006),(1373,139103322013844),(1377,1148557009711120574),(1378,508966138030718993),(1380,508960090381033489),(1381,14429511775),(1383,572025879736918108),(1384,1153061709319626935),(1385,815243901531111464),(1388,32039854985043497856811012),(1389,15369732306),(1390,1121528813467713696),(1391,9224480049372071608498),(1392,14765670533),(1393,436899746758762521),(1394,436878302859436054),(1396,9445881516150320775343),(1397,1153054010859307228),(1398,1108018014988288207),(1400,69825498636355),(1402,9445881516150522241214),(1403,1040449725517054102),(1404,15369650324),(1405,125348822294569),(1408,140754603090127),(1409,454892702778163205),(1410,129757943210148),(1411,1108003719927685270),(1412,463893304023654407),(1413,17181909223),(1414,123153825849411),(1415,14094540948),(1418,135254830145734),(1419,1108007568553951367),(1420,1080994217999245484),(1421,136904097587335),(1422,1108003719927357575),(1423,71637304344289428509073540),(1426,140752589652175),(1428,16980304077),(1430,14430101639),(1431,1044962120297414791),(1432,15101255815),(1433,1013431976714674336),(1434,15369732244),(1436,15503909014),(1437,1153054010859184288),(1439,15369142419),(1440,127008962322565),(1441,123709823770784),(1443,1148541614803345562),(1444,1153061706366836926),(1446,633901773121827541579378098328),(1448,1153045213625295008),(1450,69826572509251),(1451,17114800360),(1453,132506520838351),(1454,7933032305682778628231),(1455,15369732311),(1456,1108007568822427798),(1457,122060220588185),(1458,139104396026004),(1459,70126147096801536703266948),(1460,1085495068646211720),(1461,454892702778335252),(1462,15369183379),(1464,7932955736241568268438),(1468,32040297616812779986280454),(1469,71335072983970160288530573),(1470,936845489248239752),(1471,114362498031749),(1473,1153045214430232721),(1474,1148557008704086178),(1476,981897982155882520),(1477,123709689569415),(1478,563017029805056045),(1479,8449626711987856973988),(1482,436871705521192977),(1484,15369691284),(1485,47833453633555),(1487,4686036006804967399511),(1488,572025879535558743),(1489,901258132033129809412350246956),(1491,130618134431408136),(1493,3468379737510098706453),(1501,140204713033911),(1502,633902075796053850299794063534),(1504,2804215865172004241414),(1506,8117513257767505510534),(1507,436899746758762513),(1508,563009333559263261),(1510,62127776063527),(1512,122060220211335),(1514,69826371084375),(1515,32040297760945562395926534),(1517,1085494518890414276),(1518,124809335308436),(1519,53332622811168),(1520,262463237744553761983627837444),(1521,1071983720276615337),(1522,8412679160296561352741),(1524,8892402627796626940069),(1525,32038674249289998237229062),(1526,1008926177124515936),(1527,262474421489161483201370275844),(1530,60480052158502),(1531,9371756706103030153236),(1532,572024230469533775),(1533,119687567288493311217205314),(1534,14765203589),(1535,120960239321221),(1537,572025878663061566),(1539,74357498236005667501957255),(1541,1148554260529291384),(1542,4058770141607484596265),(1543,1085497267938148548),(1544,2804215876716876439558),(1546,16980336836),(1552,436899746758729745),(1554,69825297096763),(1555,1148550411634647238),(1560,2576128492272046993798198600974340),(1562,1652879341253935148),(1563,279808000370424893023302664236),(1564,486445391383273513),(1565,4612194981816908029993),(1566,69827377856572),(1567,30830043577577798159613956),(1570,65894242622850078675615876),(1571,1153061709319880887),(1572,1002769819717413776021634170942),(1573,14610330271413866733609),(1574,1139543212245418148),(1576,68726725247027),(1579,563003286044237904),(1582,572024229798355023),(1585,140204712902839),(1587,238715522013962260),(1588,1153061709118423223),(1590,9482765963555997745204),(1593,626467786025566774630070681732),(1594,1031448572636012581),(1596,1482776),(1597,10805313560),(1598,981897982156111924),(1599,69827377356839),(1600,119860593524918),(1602,1135026966690889852),(1604,141304357847136),(1605,10805313564),(1606,9408924975409564999842),(1607,981897982156013608),(1610,563000534983155748),(1612,563012082606833700),(1614,633898146381262183640384176297),(1615,508963388110798895),(1617,12215132256),(1619,572024230469156911),(1620,572019282331172911),(1621,722987208043732522256977526788),(1622,77380144641767090962055328),(1623,274855635860932423614562992156),(1624,9445818460806728515759),(1626,1116976830361927800),(1627,139104864895072),(1628,1117016417612955768),(1630,572024780225306694),(1631,2150175607069896720337864199553028),(1632,572024230469533743),(1634,132506520756388),(1638,8560325195776425787526),(1639,5172633493308612027649046307143830),(1640,1112516666678870180),(1641,463924642386616327),(1642,1135007721545826428),(1648,495452589698260999),(1649,140202699489462),(1651,136904835514468),(1654,9445881522749001294014),(1655,9445818463007429492881),(1659,2150098844208105591414070947512326),(1661,16711581748),(1662,2039860),(1663,140754200477925),(1666,851279296895164548),(1668,1044961022799421573),(1670,11342733336),(1671,184663529318678545),(1672,114362363207689),(1673,572019281996046430),(1677,633902378470275652120437309614),(1680,20605326116852563957543899932555493420),(1681,1031449124270817376),(1682,307042076661112990063823175724),(1685,77380587633869427754893521),(1688,1130507972356915350),(1690,508967235126427693),(1691,140754200477937),(1693,1153060607929049248),(1695,1153045214430617753),(1696,124809201172684),(1698,74355690216365974753656982),(1700,29139474219027),(1701,391830761445163027),(1704,1067408640581115924),(1706,77380587588826833874542796),(1707,887268506998317097),(1709,1139532215585407016),(1715,684626314707345432),(1719,1116958684795379737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742652 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e41898b29082d 0x33f43ff85070f12 0xd3c37a43138e8a 0x98c2e085c30ab6) (w 0xc4c1fa87ab0cda 0x230c11d87fd0ada 0x1fdc19880370fea 0x33f43ff85070682)) (q (w 0xc4e0d589f0806f 0x31b421b850b0f65 0x1ffc28387f30476 0x504098434f99fa) (w 0xdc2508437885e 0x2b8467e87ff0a0e 0x33f43ff8507080e 0xe962858c7d074a))) (q (q (w 0x141c23c819b0fd5 0x66e67e87ff006e 0x10da139c58b04e5 0x6d425d845517fe) (w 0xf7401b89f50e8a 0x141c11d87fd074a 0x6d61a78cfd0ffe 0x1bc436786e717bd)) (q (w 0x1fdc2e3860b0a8a 0x6d42b685870c7e 0xe8c20d87f90fda 0x1ff41d282731006) (w 0x33f43ff85070476 0x1ffc283859b069e 0xe941b6803719fa 0x1ffc28384a70336)))) (q (q (q (w 0x141c20083a519fa 0x190a01bccfd0ffe 0x32bc4e4419b84ae 0x227448d82ab0c46) (w 0x67c26341b58c0a 0x17d4327423b8996 0xf3449b878884af 0x95c053822884e7)) (q (w 0x291a114c66d0bea 0xd2c57b434f85de 0x1306336899c874b 0x18140f08c251745) (w 0x105c06f8b0e83c3 0xd0c0058013085e 0x105a285c1010802 0xf8421783590646))) (q (q (w 0xd0c285807101ea 0x142e332823a87c3 0x2cc18c455b892a 0x6e60dc8b1b0ec2) (w 0x162e23c82e50cf9 0x111c2c587190fe5 0x40608081308b17 0x302098c58b11fd)) (q (w 0x4040428431089a 0xf84194878f086e 0x104c09884010f56 0x55c0da40c18802) (w 0x30420a41018976 0x3062008b0f0802 0x4c621885fd0fd5 0x55c25d84790eba))))) (q (q (q (q (w 0x115423787f30f12 0xf8617287670802 0x27241138c2505b5 0x1be436f86050c86) (w 0x11e44c18100886f 0x1fe43f585fd0862 0x1fcc17287670802 0x166e01b88008b17)) (q (w 0x162e20088e70b16 0xf62127c677049d 0x1fb431687fd07da 0x1e243fa83e10ff2) (w 0xdb421583731002 0x2cc17283710802 0x44a1b9c0c10b16 0xb943b3837302a6))) (q (q (w 0x3042c580e10186 0xf861728a1a86e7 0x3841b987f30226 0x30c17287670b16) (w 0x4c3ab43738182 0x384200813087db 0x55c06080c30226 0x4c617287670f12)) (q (w 0xee208803b08a5 0x4c61b984170261 0xf8c048803507b1 0x54c0aa80630e8a) (w 0xb943b38113022a 0x38445a43d98186 0x1fcc0608c7d07b2 0x6a2060c3730262)))) (q (q (q (w 0x4c43f980c105ca 0x11842cd40c18f12 0x185454b41318f12 0x6fc1f88c7d0353) (w 0x2c5426183b707ce 0x200c2fa84950cca 0x4c43f941bf8182 0x200a0dfc455037e)) (q (w 0x8dc49743738952 0x8de307864b0576 0x2ce215dc4690b49 0x2f821ecc329083a) (w 0x4ee268813b087e 0x1dba1d0cb7b0741 0x105e3f88397872e 0x66c61282271869))) (q (q (w 0x18142428bd5113a 0xcc429686bc8857 0x40c218842f0bce 0x130e01283208863) (w 0x301a296c0051079 0x24521a2c5fb068a 0x158c3e3440b8816 0x25b418b45638256)) (q (w 0xb74395458b89da 0x162e2c581a30b4b 0x18da2e0c12b0f8d 0xcbc27445c388ea) (w 0x100c1f684148bf3 0x17e458f846a8c17 0x11ae28784d5065e 0x18664dd81f30c31)))))) (q (q (q (q (q (w 0x18de06a80d906e9 0x190e234846f191d 0xd82106c3270419 0x1af6191867d87d2) (w 0x1fd43fe826f1001 0x1b2e0668ba684df 0x1b7e12587a50d01 0x4ae09589dd0f8d)) (q (w 0x1bd644e82271391 0x1c0e234846f1045 0x2b422a8c5510b81 0x198c580470d8cb2) (w 0x1a760bd869c8e33 0x39a0b4c16905e1 0x185418140e78a46 0xc0e203865485e3))) (q (q (w 0x2832203c51f1025 0x17dc09f46558cda 0xd1e1a38500827f 0x8d211fc531047d) (w 0x39c07542358baa 0x3ae33683e481cf 0x10da1f2c0c71a91 0xc941e544378e16)) (q (w 0x9b4013836a8797 0x9b607280e306a2 0x174a1b4c67906d1 0x2782013c02709a6) (w 0x181452b867f08ca 0x1196366871106d6 0xc6418d80f70e6d 0x16841d4823e81ef)))) (q (q (q (w 0x272425c89bd044e 0xeac43a44d3913a 0xea41d389c88757 0x174e0828b708a03) (w 0x13f233cc0050fcd 0x165a27ec223044e 0x99440c44918922 0x19fe06687a08b2f)) (q (w 0x24fa388c2991031 0x230c438471b863e 0x100c2348ada8e4f 0x1854251864a8e57) (w 0x1d2e0c486888947 0xb23a9cae50f41 0x1a04344875797f6 0x4a404447618012))) (q (q (w 0x44c0d881188f63 0xdac50e84e68363 0xace159847f08f6 0x139e33b816b0e29) (w 0x12ec48d812d0369 0x4b624084570992 0x246238ac4810de9 0x30440185f50eba)) (q (w 0x1d7606088030952 0x1ece25c89ef0b5d 0x1efe3a289831591 0x1f1e3e185071002) (w 0x14fc28884d5040d 0x8f455b85ab0fea 0x27450b8502840f 0x34a281c51109aa))))) (q (q (q (q (w 0x1a6c3f087a502ae 0x293c2d88a1d0d12 0x1fb43fc854109ca 0x34c28187f481a7) (w 0x17cc3288479029a 0x20043d5861705c6 0x1f0c3f881ed0a0e 0x6c4010868881a7)) (q (w 0x16c425b8a1d0f4a 0x120452b8101029a 0x200c2bb8575025a 0x1f3c103856d01a6) (w 0x1fe415487c704be 0x141c40087f10fda 0x34e3b3823d0f86 0x39407180210ec1))) (q (q (w 0x25445ca815b0a92 0x93450c87cf0e8a 0x1fe43d5876701a6 0x141c40087f10fda) (w 0x142a010c23d0f86 0x1872069c7f3120e 0x18a40c6860715b2 0x7b62a08a13130e)) (q (w 0x2ada103c62d0f11 0x1ba43428c4b0af2 0x182430e83210dca 0x261c3148187031a) (w 0x9361b185411426 0x10845e081cf105d 0x171c2e4826f09c2 0xd8c30d859f09b2)))) (q (q (q (w 0x166c3d285410a6a 0x46409b800884df 0x130a004c18d039e 0x2a145e081b10dda) (w 0x20bc21041378f4a 0x137c64c85cd0012 0x2e6c13789cd026e 0x9340df87f10f4a)) (q (w 0x1fb43fc83630a6a 0xae20dfc59b0a82 0x16c42c189e10012 0x1a2439a836b059e) (w 0x1fb43fc8b9b0c62 0x166c3d2818d0a82 0x1b3c16785b08013 0x53408b81f5039e))) (q (q (w 0xce447686f101c6 0x1fb43fc87a50012 0x6340df859b0a82 0x3041b987b68013) (w 0x5340fa8bd6849b 0x326434b81371736 0x6fc3d280091426 0x166c2a087ed0ff2)) (q (w 0x263fb824d0fe2 0x9b421141bf8dce 0x9362e486070c12 0x1a1c0ea86b7012d) (w 0x18c4211804b021e 0x273409a89b3087a 0xb3c1d481ed049a 0x1fe45278ab70b62))))))) (q (q (q (q (q (q (w 0x5340df85410fda 0x243ae87f10b36 0xc2c17482a6812f 0x273430189b6826b) (w 0x17cc3328135057a 0x9363e185ff026b 0xae43168c250c79 0x904122824d1006)) (q (w 0x1fb43fc8097047a 0x240a987f7038e 0x1d9c0df87f30b36 0x1fb43fc8206812f) (w 0x4d4401424d8b36 0x1fdc0e3823d049a 0x1f0c00481530bfe 0x1d9c0df87f30b36))) (q (q (w 0xf5c0aa89b2826b 0xb3c366870503da 0x7d409a85b1105e 0x1d9c00481bf012e) (w 0x166c2a087ed0ff2 0xf8a04bc2e50013 0x5b44508657091e 0x1e144018455078e)) (q (w 0x2ada09ac59b012e 0xd720dfc541181a 0x16c403d81c90eaa 0x181c3048c37059e) (w 0x1fb404c8135130e 0x13cc0e385ff0a56 0x110418f859f09b2 0x6fc2a08175030e)))) (q (q (q (w 0x1ee2cd80970f86 0x241c2ad80551569 0xf34069835706c2 0x91c56285b10fe6) (w 0xc7c401807b0e8a 0x17fc29584410f0a 0x167c0e384d90f86 0x25c279859b0a82)) (q (w 0x12644738c7c80f7 0xbc4324864d0bbe 0x26617485f70cca 0x117425f81570d25) (w 0x139456c40d38706 0x1fb43fc80d30a82 0x2643f540d38a82 0x15b42b880d30fe6))) (q (q (w 0x1b5c0df8187031a 0x11043c2880302ea 0x1d9c04b84d10a82 0x1fc203dc59b00f6) (w 0xbc4cc40978182 0x2d9c018891e8133 0x260c25d40d38bc6 0x66c2d08c3c826b)) (q (w 0x12043028ba1086e 0x1be4399845d08ae 0x1fb43fc84bd1442 0x115c240860509e6) (w 0x4244af880108ba 0x200c37384810976 0x48e33b8122830f 0x15aa0c6c7f30ffa))))) (q (q (q (q (w 0x145457684d50cee 0x161c084895f0bf6 0x6340cf846f0576 0x1fd20c6c7f30ffa) (w 0xd6c5b3419f840e 0x1444499836d11ce 0x1fd426a809d064e 0x167c27987cf0012)) (q (w 0x18644c0878e8013 0x2d04415872b068a 0x146c2fd84d517c6 0x6342cf8009033e) (w 0x257c40081870fe6 0x42440187ed0ff2 0x1d9a04bc803012e 0x25e04b8187852e))) (q (q (w 0x177c1fd8ab90ca1 0x1ff428a813e831b 0x1f3c04b87ab00f6 0x143409f419f852a) (w 0x1d1403a8b7c837f 0xe544808021034a 0x60c4da87f30422 0x27400484e91266)) (q (w 0x135428387cf064e 0x33ec3ff87670ffa 0x1fd43d58097037e 0x31f2004c295033e) (w 0x2b8a010c32f171e 0x144400441bf88c2 0x1a2a004c19f0fea 0x24ca0e4c1f7128e)))) (q (q (q (w 0xc9c10a84e90736 0x7b667d87ff0a0e 0x164c26a820d0391 0x309c198818d0a22) (w 0x1eac28881ed0b0a 0x1fc414a80970bf6 0x240cf87f509aa 0x251c0d080208013)) (q (w 0xd7a010c7ab0c2a 0x14541a084fb07d2 0x1fd403d87fd0462 0xa5404b87cf001a) (w 0x1d8c0f1400d8012 0xbdc04b8009001a 0x22145d04009812e 0x117436c84b8801b))) (q (q (w 0x198c3c18c68812f 0x67e3ae87f0831b 0x1fc4240818d1005 0xf3425d84790eba) (w 0x2b243fe8153097e 0x1e2401b880108c2 0x59c3a281630ece 0x1a045fd8a32831b)) (q (w 0x2e54268843f0156 0x1f3c3fa824b12a2 0x1ff40c685270a3e 0x152423084bb1592) (w 0x1fb43fc80371002 0x1d9c0a980090fee 0x1e240b3874502c6 0x6363368cac8157)))))) (q (q (q (q (q (w 0x72613183f513cd 0x974301868314f9 0x17dc331864f18d2 0x1eac23c84811006) (w 0x4c401b88010156 0x7b41f084ba83db 0x4c63fe819f0262 0x15c11982950385)) (q (w 0x200c2fb8ccf1a62 0x50c0a282e70012 0x15c006819e80af 0xdc40080ab0012) (w 0x8202bc1310b3e 0x25443fa87450122 0x862ee87cf00f6 0x64c3fa827902e9))) (q (q (w 0x840e380950332 0x20043d5894703f2 0x8600f85dd006e 0xa543a289510f9d) (w 0x3fc3c78021011e 0x52c4b780e101f2 0x241e482e70fee 0x11e409a40218b3e)) (q (w 0x200c3578021011f 0x1d743f8800d0566 0x2ac3f687f900ae 0x4c42cf80371002) (w 0x23c40040218012 0x9cc0524057806e 0x94418382f2811f 0x1eac03a808f04b6)))) (q (q (q (w 0x17dc07c80ff0f1e 0x40c3f8800d1006 0x2ac1738057029e 0xdc40081310b3e) (w 0x200401087bf0012 0x61c3738131006e 0x3427387f2801b 0xaec1f388a08043)) (q (w 0x199411d849918fa 0x1fcc33282f102d6 0xaec5994037801a 0x7bc0ea405798fa) (w 0x295c3de82230b5e 0x11543c488f30c46 0x1b3c38380571686 0x1fc40b58bd5090e))) (q (q (w 0x1fb43fc872b0182 0x1ec3fa82970ece 0xdf445382950f9e 0x276423c88850c0a) (w 0x843fe80371006 0x4cc40080090fee 0x75a004c00d0fe6 0x12e2006c0250056)) (q (w 0x132a010c3cf08fe 0xddc0d4402582d6 0x2600487ea8057 0x11d42454037853a) (w 0x15e3868c63088e 0x1ee1f8851506d1 0x22047c3f11939 0xe3409b409585aa))))) (q (q (q (q (w 0x1122055c4e309c2 0x32f44d340c18cca 0x1204444845081f3 0x4c614c881481ff) (w 0x4d60db8ab114cd 0x171209bc71b0829 0x98c1fa830b191a 0x247c01c853c8287)) (q (w 0x516292832715f2 0x34dc2eb85d9101a 0x4da0a7c27b0ce6 0x12044558b6b0186) (w 0x1d1c53f8cee826f 0x5d4055853f02b6 0x1b1a055c4d1100a 0x62c055418783f6))) (q (q (w 0x53c2ec813701c6 0x19cc5ab8d371036 0x4c415182990a4a 0x19cc69b85f119fa) (w 0xa8c14c87d10262 0x12a43d440ab92ca 0x149450380aa826f 0x2ef2055c1310ce6)) (q (w 0xbec17082eb0ab2 0x175c2ec81448327 0xf4c2a741458a3a 0x1a1439486a702ba) (w 0x2ac493415d8d8a 0x1b842b540ab854a 0x32041e283bf08e2 0x2b74266844716a2)))) (q (q (q (w 0x1494339880b07e2 0x2ae09880ab0532 0x203a0cfc18b0d71 0x53c14c818b02ea) (w 0x1f4433982991616 0xc042ea86330a7e 0x53e14c86731a6e 0x1e2a0a2c27b0289)) (q (w 0xa64406818b0d72 0x51414c88190fa2 0x2ae15180ab029e 0x249a0a2c2c90ebd) (w 0x4c467e82a50156 0x4c616088ea8157 0x10620a7c4550d3d 0x6a622a86211aae))) (q (q (w 0x6de2fa849f16c1 0x217c644858f0269 0x70e23788ee826b 0x2d1a0f6c0fb1169) (w 0x322409a891108d2 0xcfc1ab4135895e 0x7de0628cbe83df 0x24920fcc0c31731)) (q (w 0x81e4ba82c908c2 0x17f4219420d8f3a 0x83610688908463 0x170442785fd0866) (w 0xa4c00482970ef6 0x832119c81510be 0x243bd8233000a 0x223c42f8293052e)))))))) (q (q (q (q (q (q (q (w 0x2ab2106c8150156 0x30f40c5867b071e 0x1ae43f08bf718ce 0x8ce00480cd0592) (w 0x224a11dc2930011 0x6240b581350466 0x20d44ba86b904d6 0x14ea09ac0091122)) (q (w 0x4d43ce423384d6 0xd6209ac8150266 0x4d2029c05f00a6 0x21b209ac8150526) (w 0xb645af8b710626 0x224c43b889d08de 0xd2423c8331010a 0x10244d781e311c2))) (q (q (w 0x22442e0827501fa 0x21b20f1c4010bfa 0x2a1c0048891033e 0x239c533423d8f3a) (w 0x78c2d2823d0e56 0x4cc20082d1099e 0x205409a884f0bfa 0x4d414a87e2826b)) (q (w 0x83414b877b102a 0x19dc26e4135902a 0xb2461e41e387e2 0x8f612e855e841b) (w 0x2da2126c46f0245 0x10641a6802f0a2a 0xfc4008846917fe 0x2f6a128c3290016)))) (q (q (q (w 0x1ad4128425b867a 0x4d40f1824d0cee 0x424060808084a3 0x30414b8b888183) (w 0xc5c18c808f06b2 0xdfc00b801b00f6 0x19dc17482f115ea 0x1a0c37f407b87e2)) (q (w 0x5c45c1845505ce 0xd6404782970102 0x181418b831917b6 0x5c6428a350036) (w 0xfc433b813306fe 0x19dc559407b80f6 0x48a03dc07b02d6 0x94409a807b08d2))) (q (q (w 0x107418c835680f7 0xd5a060c10501fa 0x21400b801b062e 0x17f418880c10692) (w 0x26bc1a480848183 0x5a12ec5fd01fa 0x17f40828303116a 0x2415e869e820b)) (q (w 0xb6414984550616 0x22740b882631706 0x12544d487230102 0x1c7c18c871d08f2) (w 0x145407b84670e42 0x97418b85270a3e 0xfc433b81330182 0x2baa060c1050bfa))))) (q (q (q (q (w 0xb441bf81eb091a 0x1ec2fe80c10802 0x94409a86770156 0x30628a84f480f7) (w 0x1ee09a824d00f5 0x27f2082c53f0419 0x80c14341eb84aa 0x9461638c3d049b)) (q (w 0x134a12ac29d0efd 0xb0c09689e1012e 0x1184302891b0596 0x9b6017837484bb) (w 0x2112137c0051091 0xe346084273800a 0x24fc5848175172a 0x211c5f2876f0e9a))) (q (q (w 0x9bc13980050fae 0x1ec37f82758462 0x19b417382950476 0x9e614b81350caa) (w 0x211c31984171aa1 0xa5432a82310fae 0x9ec14b895f0cda 0x17144a78bec853b)) (q (w 0x157411e845502a6 0x13045768a49031a 0x17743098611046a 0x9e428a85fb053a) (w 0x19b4173823b00f6 0x17940464235826a 0x17ec21a85890376 0x105c3da408d8a2a)))) (q (q (q (w 0x8f613d87d7108e 0x8ec03d816704e9 0x7cc0c6808d052e 0xb9c14a823504a6) (w 0x33da046c1350caa 0x3344bc81190086 0x215c3ed879502ae 0x2a120c6c82510d2)) (q (w 0x13843cb838d1612 0xa1c2e7826b019a 0x8d60c5891d0faa 0x33421f82c50c55) (w 0x1f743c384d102ae 0x9d611a87df0fa6 0x63413a82350fb1 0x6364fe821b057a))) (q (q (w 0x141429f83410479 0x16240dd895f0b7a 0x9ec084818d0a2a 0x6364fe82530cda) (w 0x14fc1a0895f0479 0x6ec2de8505052e 0x19b413d85150b12 0x2f940ba41bb84a6)) (q (w 0x8d61378005108e 0x27f40dd82970459 0x7fc0d781d0845b 0x24741c682690416) (w 0x1dcc3ba818b0faa 0x6ec11682970eca 0xaf430d807b031a 0x4d404689fd0436)))))) (q (q (q (q (q (w 0x1ac365418d8476 0x8b63a687910377 0x8f6002876f0fae 0x3f418e846d0021) (w 0xa4414b823d0ba6 0x17142eb85e507ea 0x32c407583790456 0x63428f8555080e)) (q (w 0xb9c336823b04f6 0x2344fe825305ae 0x1ee2046c295026a 0x5fc0be80050d82) (w 0x130a046c2e7011a 0x1c3c44e40eb871a 0x206a07ec4810e2a 0x20644c7865f1742))) (q (q (w 0x143c26a84ff0ada 0x263c33a88091016 0xd2c02d83a482ff 0xcbc17a846a80b7) (w 0x1ebc39b80bd1902 0xa8c200805b068e 0x16e2f684d50a1e 0x135402d871312d9)) (q (w 0x263c334817f0a1e 0x2f64be881a80b7 0x5fe14180c70d59 0x1e2a02dc29900b5) (w 0x63640680090b4e 0x284c3da80c30351 0xa7c0c641a98316 0x16c40a82a30fa2)))) (q (q (q (w 0x6360d48a0a80b7 0x16e02d85191031 0x28f20c6c5410319 0xa6402d414f829e) (w 0x8ae0d882b280b7 0xae2000c0010011 0xb243c9423d8592 0x9d62cf80aa84a7)) (q (w 0x11ec2d6405b80b6 0xa4622a88d484f3 0x48214ec0f30e59 0x4861f383db1716) (w 0x21a14fc0111889 0x21e052809f0412 0x29600d80170d21 0xa7a104c47b18ad))) (q (q (w 0x15d452b429f802e 0x18d422380a48553 0xaee30786530a12 0xb2e23684750149) (w 0x2b8422980b5062d 0x101409040b58822 0x1cac56d836105ab 0x76c66242d7864e)) (q (w 0x104a0edc3e9064a 0xb66308846d0076 0x323a170cd5b0c69 0x5ac248824f1676) (w 0xb963cd834c85c7 0xaa175c3711aa9 0xae02d85eb091e 0xbaa178c2990fa1))))) (q (q (q (q (w 0xf0449742eb88da 0xbce2fa84a51146 0x29c24f832f1631 0x22bc11b88330822) (w 0x10041798d5b05c2 0x183c00287d70bea 0xbc43f287a70cb2 0x1d94103823a814f)) (q (w 0x1e1c05387e7052e 0x177c20a40a78fa2 0x29e05387e8846f 0x29c3ec849d0fd1) (w 0x1f643f486650996 0x190c46a42e1814e 0x1f6433282ef1692 0x5ac3f482e1014e))) (q (q (w 0xb8a053c0a70fb2 0xcec14e42e18cee 0x27842a680fc853b 0x572171c91b184a) (w 0x1c5461282e312f6 0x278410289770976 0x9740da415d9236 0x25fc33c8aa302ba)) (q (w 0x1f4c084829d0fae 0x1f642cf863b0fbe 0x29c17887e505c2 0x7840c886e282bb) (w 0x1f4416d86890476 0x24ac36d8725021a 0x1f4c36786cd06d6 0x25c44e814d0fbe)))) (q (q (q (w 0x1c545d084810c0a 0x29c17887e50cf2 0x246c15780fc8323 0x4b422b84c9171a) (w 0x1f7c33c86050322 0x3f605382f10fca 0x4b621780fb0e39 0x129c19d8a870282)) (q (w 0x5743b280fd0fae 0x167c17087d90746 0x1e1c2c08ae48323 0x129c19d81910012) (w 0x5743b280fd0fae 0x167c17087d90746 0x25c61288f881fb 0x1f4c3eb897f0e2a))) (q (q (w 0x189c102863b0fbe 0x57605386050c46 0x15144de82c30f0d 0x11e43db87dd09a2) (w 0x4bc36786f1086e 0x29c2cf87df0fa6 0x2462097c41b040a 0x2b4c2eb803911a2)) (q (w 0x2e6427484f11086 0x1f6c0a083270a3e 0x4bc04b854b08f2 0x188c29f862702ba) (w 0x29c30282e10fb2 0x1c1c47d8364825f 0x12e461282270d76 0x11f448589c90976))))))) (q (q (q (q (q (q (w 0x189c102859f0fbe 0x181417087d90c46 0x120c25c415d814e 0x1f640ae812f0a02) (w 0x1f6455180a705c2 0x50405a412f85c2 0x23fc64786110942 0x356c3eb84011652)) (q (w 0x2d63d387e70cf2 0xbc43f280fd025e 0x11e4173843081fb 0x6043ee89a70ade) (w 0x29c07e87e30bfa 0x25fc5088786825f 0x1d94302863b025e 0x4be3e880a711b6))) (q (q (w 0x18b40c1809d0fb5 0xa4c00487870d72 0x1f8c05387df0fa6 0x26cc567415d81fa) (w 0xb5426241818c5a 0x8ea0c8c72b15b6 0x115431387870592 0xdf40c087db0322)) (q (w 0x15bc23c8487090a 0x5ac0ae87dd134e 0x1f8c3d387df0fa6 0x1f64053860501fa) (w 0x18b43c3415d825e 0xb443218b5f0fb6 0x5743eb84010bfa 0x1f8c3ef87d311be)))) (q (q (q (w 0x4bc3ec80a701fa 0xbb464740a78fa2 0x2ca4238866f0722 0xbc43f286790fae) (w 0x2d2097c0a70fce 0x2d617887e5014e 0x29c33c8b2d0fad 0x1f420aec2f10fca)) (q (w 0xcec0ae871d135e 0x1f5c2008ae1016a 0xbc43f280a70cf2 0x3ee07d842e816b) (w 0x12ec5bf84790259 0x12fc1e683d50e86 0x1f6407e87e302ae 0x356c19d8455025e))) (q (q (w 0xbc43f286790fae 0x29c3f380b50f0e 0x3f414e876481fb 0xbc43f286790fae) (w 0x29c3f380b51ab6 0x4b619d8b5c81fb 0x2d46ad815d01f9 0x852053c0a70fce)) (q (w 0x9c400440b5864e 0x4be1be836a81fb 0x5762bb87bd0b5d 0xb0413482b902fd) (w 0x27b20bfc6051312 0xa240ee41818406 0x7861458008836b 0x2206fc27b01bd))))) (q (q (q (q (w 0x37400440d781ae 0x80e144800881bb 0x2210ac29b0011 0x68c004419d833a) (w 0x9c613d82a68347 0x220d2c27b0349 0x22e4004428993ae 0xa4e47280088517)) (q (w 0x2214dc27b16cd 0x2f1400442a7950e 0xb0e47e8008855f 0x31ca168cc790011) (w 0x342400442d584f6 0xb8e13d830485c3 0x22178c27b1699 0x9ec4af40298052))) (q (q (w 0xbde13d88d085e7 0x341217dc68d0011 0xbd4004430384f6 0xc1613d89b485eb) (w 0xe82183c58b0011 0x9ec305431184f6 0xc8613d83ec8627 0x22069c27b01a5)) (q (w 0x9ec375425584aa 0xd165468008865f 0x2205ac27b0169 0x15bc2a24009836a) (w 0xec424441b589a2 0x9ee3028641113a 0x13ba1a3c07b1011 0x33c17c434997ba)))) (q (q (q (w 0xd2e316879085f3 0x7d415587bd05a5 0x280461e8bf90b56 0x7d6302837d1392) (w 0xb4e0378b7f1075 0x29424c83db0049 0x302c0e1865d0056 0xae1ed8694804b)) (q (w 0xb0c18385e315f1 0xbd41ab836100aa 0x28e37d80a2860f 0x68c06e803f082a) (w 0x208a06ec2f51076 0x294a1adc4470726 0xc0c277435f8802 0x104420c85e301b2))) (q (q (w 0xc84017831881b3 0x2cd4202812106ae 0x1cac56d832705ae 0xc0e20088e685af) (w 0x10bc00c803b0035 0x2b8417b80df116a 0xee18184010baa 0x5a1b1c1230b49)) (q (w 0xd961a188b513be 0x6c246803b16c1 0x4c17d80b3116a 0x2b841b140138606) (w 0x4e0098b310802 0x104418b80f506c9 0x4245fe80d50b2a 0x104c00983030802)))))) (q (q (q (q (q (w 0xb244b940138802 0x11a40f6801a8077 0x9b206ac01308de 0x7b6207835917a2) (w 0x10541948b310b49 0xac042849303da 0x11a420085c1014a 0x78c06a801308de)) (q (w 0x185424f86468027 0x2f7c37e40d58bea 0x78e067810b0d02 0x218c0f6c59710a5) (w 0xbee009880884db 0x8c440541338266 0x9b409987bb108a 0x16bc4408d248267))) (q (q (w 0xd1449a8bd50b56 0x4cc002852d0cf2 0x4cc0028819052a 0x1440c886300f6) (w 0x87c11182270266 0x12d41c4413383be 0xc942ab8c0e84db 0x1ed407584e28607)) (q (w 0x207413586890dda 0x62c5b585cf008a 0x75c00687d7126a 0x62c5b585cf09c6) (w 0x9b425f400d8fae 0xe410881a4808b 0x176466884e9082a 0x2c2434340eb8bae)))) (q (q (q (w 0x148c0ce84f084db 0x147c04d8360833b 0xd8e4b288508137 0x20221b2c62f0ad1) (w 0x81c3c84369852e 0xa3c1b9c85306e3 0x1ee44fe8372851f 0xa3e3b7828f06e7)) (q (w 0xe5c08c81cd0019 0x54c14788471372 0x212411d83730616 0xba4331856d0b0a) (w 0x8ea006c76f0fae 0x34561885306e2 0x363b785f705d2 0x34131822d0475))) (q (q (w 0x363b787d7108a 0x211423c8a110f21 0x1ec0068ae90ede 0x214c174884f0cc6) (w 0x198c006858d188e 0x202403d8369109e 0xfa006c809052a 0xfe0d084ef042e)) (q (w 0x18143718b8d0959 0x203c40c84290ade 0x4240b986b11012 0x11da0d0c40107f6) (w 0x684070811f02de 0x15a42778183007a 0x178c01f84550806 0x73600288088343))))) (q (q (q (q (w 0xcc409a81a1102e 0x17642ef8401027a 0xcfc31b8319166a 0xdb41ac83c1077e) (w 0xd84290851f0a22 0x158c1938b6d089e 0xd940f041a1852e 0xfc0d081a30052)) (q (w 0xcfc31b8319166a 0xd642f185e706da 0x158c22783610a3e 0x47a014c32716da) (w 0xd3402e840d02c6 0xd641b085110802 0xa42b1844f064e 0x172c312403f96da))) (q (q (w 0x6861418819023f 0x68e3c582c91031 0x179c2ec8d450342 0x14fc2b285610186) (w 0xdc01f8b350622 0xa7c1a6805300ba 0xd841ac85110052 0x100c2f183270176)) (q (w 0x2db42b1844f0802 0xfe230803a8053 0x42029c39308ed 0x48402941a1876e) (w 0x2db420185630052 0x201c2e786d683c3 0x216c1648c670506 0x1f6442c885f0f26)))) (q (q (q (w 0x173c36b8006842f 0xa0c0c280078312 0x90464f422d850e 0x188431c8a5684c7) (w 0xe041ef829e851f 0x82412388f90e7e 0x226c131828f0b62 0xb2416082c70f22)) (q (w 0x1e741e683fb045a 0x36c01f87970f0e 0xd3a104c3cd042e 0x11e444c875b01de) (w 0x12e44bb815302b2 0x11640784159897e 0x98c15f815901e3 0x218c633889b045a))) (q (q (w 0x22443f3887b0f42 0x104104888710a6 0xc6c061851f0a22 0x7845fe8b35016a) (w 0x10041fd810902e6 0x158c0148121079a 0xa7a05acb6d0806 0x23641ae8395076e)) (q (w 0x100c2f183270a46 0xa45b68563089e 0xa6c49e81a08243 0x170a0acc5e306ba) (w 0xa7c165839501b2 0xf206cc4030bbe 0x91c2d786590ade 0x9bc3eb884f0e9a))))))))) (q (q (q (q (q (q (q (q (w 0x4f444b41a1800a 0x21e43ac824713d2 0x17640d087e5111e 0x177c2f184ef0802) (w 0x68612389e8827b 0x223c43c81e18eb2 0x6843a642098fca 0x1413787d7109e)) (q (w 0x4f4497803d0412 0x10042f185d909de 0x213c2ed874c827b 0x1d620d0c0050fae) (w 0x6843f2888f0bb6 0xf7c1dc813d0a7e 0x147c28880d90776 0xc9c05a81590a42))) (q (q (w 0xa41e6844f0802 0x4845b684030ac6 0x15bc42a4029806e 0x91c15e85af12d6) (w 0x213c3a6853f045a 0x1413781a10fae 0xe4c06d83f913ee 0xfc42940b5879a)) (q (w 0x16c206cc8450f22 0xf541238263051e 0x1e1c3ce873f0042 0x25cc01f82c10f2e) (w 0x1e841ea8bc68243 0x48609088910eb6 0x364090821710c5 0x2d41ac833f0596)))) (q (q (q (w 0x292020c04108aa 0x1cac2378b8b120a 0x16940388adb064e 0x2d601485b316da) (w 0xd206cc3df1209 0x22a090c35900b2 0x14c223844d01de 0x36416581610242)) (q (w 0x30c08481730082 0x1444597404180e2 0xb2c223805281b3 0xd0c096842f06b2) (w 0x104077c07101ea 0x113408e81488083 0x17402c80f5888e 0x39c05d835d00a6))) (q (q (w 0x2be414480410a46 0x2d4077807101b2 0x2b6c2d98b6d0b4a 0x292020c3270052) (w 0xedc02e805901ea 0x16cc5b685a515f2 0x1660148adb0726 0x113465a816d0115)) (q (w 0xe4c1fc80a506b6 0x7040f9815080bb 0x183c65a806112de 0xeec1de8209112e) (w 0xddc1ef83b913ee 0x1641ae852100ba 0x10403880d9079a 0x16cc5b685a5016a))))) (q (q (q (q (w 0xa84193802915b6 0x176061803e80b3 0x21843cf82cb112a 0xd841ac8521067e) (w 0x1c405a804100b2 0xc9c1448b6d0b4a 0xa456d8af90b66 0xd5c03883188083)) (q (w 0x54c172405986c2 0xec3c94061897e 0x11b41a18061055a 0x3641ae8447089a) (w 0x30c26c8071002e 0xe4c1e6845515f2 0x1641ee83f115b6 0x158c5b685b30a3e))) (q (q (w 0xc9c01482890082 0x11dc03f82d48077 0xc641bd831d06ba 0x1641c983f10076) (w 0x2b6c2d980410a3e 0x158c5b680290512 0x15542fc4029864e 0x1dba01dc4771a82)) (q (w 0x1063c88853040e 0x1663af8c210e7d 0x1c63ad86cb0efd 0x1e4c3a786cb0ee1) (w 0x22e6b384be80ff 0xa40388029040e 0x11b403f805900c6 0xfc41fa83dd0076)))) (q (q (q (w 0xd5c03183cd0726 0x147c014832706ba 0xfc3c5405988aa 0x1a7456f85fb1032) (w 0x100c2258af90186 0xd3404e83cb08ee 0x16420d800513ee 0x278440c4071895e)) (q (w 0xbdc0db8409007a 0xe4020844701be 0x2be429f855508ee 0x176466884e90606) (w 0x147c01483270bae 0x692020c4af08aa 0x1bbc23b82950366 0x13c401c82f70f16))) (q (q (w 0x115431d89e10a7e 0xa428f8b99095e 0xc9c5ad82670f42 0x56c0a1873e80ff) (w 0x1e8c331891702a6 0x1e844b982bd00fe 0xc9c2b1875f04ce 0x2d6c22a851f0052)) (q (w 0xea03fcb990186 0x147c1938b29182a 0x55c48b40b596b6 0x17405a877f0177) (w 0x2e641a080c300fe 0x115428f8029064e 0x2ec3b7405d895e 0x10402e83970f22)))))) (q (q (q (q (q (w 0x147c014832700e2 0x9ca020c05908aa 0x60c35c405d88e2 0x27dc1a6809d00e3) (w 0xa443187930ee2 0x176020805d00b2 0x20203fc677011d 0x34c0b88af9005e)) (q (w 0xc9c55a807f0996 0x207c1f8851f0052 0x34c57c407f8cee 0x2061938079005e) (w 0xc6400d825b00fd 0x207c395846f0102 0x147c193856300ba 0x414274405d80b2))) (q (q (w 0x246445885d710ca 0x23e0098401064e 0x331205dc1d90349 0x1c6223847700e2) (w 0x147c04082f7011e 0x1e4c05a88631732 0x17400980290ee2 0x2cc04740818082)) (q (w 0x834432408f9732 0x14fc2da85b701aa 0x23c1bd803909e2 0x2041b08053088e) (w 0x4c05a88630f26 0x158c020805d1732 0x225a020c51f064e 0x35444a879f041a)))) (q (q (q (w 0x14fc2da85b7140e 0xe404d836109e2 0x2e6428f8327005e 0x1e7c4bd889680bb) (w 0x6e4458889510c2 0xa42b1805d05ee 0x17620080131732 0x1c600980b500e1)) (q (w 0x196c0d981db0349 0x1e7a040ccc50a3e 0x2043be889500e2 0x14c66283610062) (w 0x2d402e844708ee 0xa419380130682 0xc602080590a3e 0x1e7c01486b90ef9))) (q (q (w 0x17602088950306 0x33345f480bb0b7d 0xb8c4e080390782 0x30545b285550272) (w 0x16428f832700ba 0x10442880290efa 0x1fc4fb40418062 0x10404e8c4d069a)) (q (w 0x1060188059064e 0xa8c33880eb1a6d 0x16ea02ec51f064e 0x1744fb85550cce) (w 0x33341a683530782 0x164018804100b6 0x11da018c51f064e 0x178c0398303103e))))) (q (q (q (q (w 0xc4c57c8b65065e 0xc9c018800b0642 0x37a018c51f0052 0x10642f184050ed6) (w 0xa419380310822 0xf740f740318a3e 0xfc401d4041802e 0xdd418d83570822)) (q (w 0x147c2b1831906de 0xee193803105ea 0x10602083e90379 0x16617085e30515) (w 0x16419380410075 0x1dc201dc51f0062 0x343c3ec40418116 0x10403087930e9e))) (q (q (w 0x1cac1bb8029079a 0x113422a8af90186 0x2c5c26a81bd07ea 0x147c02c837b0bae) (w 0x104422382f50ac6 0xec20183270062 0x6742dc800880bb 0x6f402a805f00ba)) (q (w 0xbd42b1805906f6 0xc401d840315f2 0x522004c3270a3e 0xf34020811902a6) (w 0xd740318051009e 0x30c39580290012 0x1134223845515f2 0x6f41fa84030822)))) (q (q (q (w 0x158c02c803b06f6 0xc9c28f803105ea 0x24101891e8013 0xc401d840315f2) (w 0x100c14f40098a3e 0x1ae43c94031880a 0x10607e85e88077 0x1d02027c2070f15)) (q (w 0x12f2028c73b104e 0x4640508bdf00ce 0x12040a681570d32 0x166230879e80ab) (w 0x37c02ec23b102d 0xd32030c02900bf 0x2c3b58bff0a22 0x9f42f1840500c2))) (q (q (w 0x54c19384110832 0x2184395802b0026 0x1e7c0aa87590012 0x28a030c0290efa) (w 0x27c12f8af9060a 0x1d455580dd006a 0x32dc0a983270016 0x244004872b0056)) (q (w 0x1d6443080610e06 0xa43be879f02aa 0x16944c28b3e8017 0x244005808700de) (w 0x18423787031972 0xac3cf81550eb2 0x1df400488610e56 0x238a005c1530052))))))) (q (q (q (q (q (q (w 0x35bc00540358ade 0xd22005c0290efa 0x2c4a540618a7e 0xa43be879f00c6) (w 0x46c3d2876080cf 0x223c00588831072 0x32c06280670012 0x464014877d0f3e)) (q (w 0xa43be80630016 0x1c610a80a680df 0x2252037c06700de 0x2c1c09c8075807e) (w 0xbd405988170bfa 0x10045af879f064e 0x1bc4288b990186 0x1694267881680ff))) (q (q (w 0x2e64200802f00fe 0x1be004806f10a2 0xbe014802f00bd 0x2964277853f13d9) (w 0x1f941698759048e 0x1444291835510f2 0x2be444b85e31266 0xbc1968abb004a)) (q (w 0xa43be888f064e 0x2184004872b0056 0x19c17a402580de 0x1692012c327004a) (w 0x245cc82a701ae 0x1b7c06281b0805f 0xdb4190834c80bf 0xefc46384c480cf)))) (q (q (q (w 0x2b6c59a80670062 0xd64009805d0052 0x1cac01583610a22 0xc9c012800910c2) (w 0x1e7c18688948063 0x2184018845508e2 0xc602e80290efa 0x18a431385a11385)) (q (w 0x1df4103889480cf 0x1e7c018805d0052 0x6c43d2824880df 0x206164879e80ff) (w 0x108203fc07f0565 0x11fc2b883331342 0x1df412587e4810f 0x22c14a88168117))) (q (q (w 0x22e014800b0f3e 0xf7c43c81e10fc9 0xd642888523079a 0xd7c19d889706ba) (w 0x223c1938b5f0272 0x9603780250012 0xb201ac4810069 0x205c63188970902)) (q (w 0x23e441883906a2 0xd444b8c63102d 0x22c005879f011e 0x21e4004888f0062) (w 0x1df4037805d05c6 0x23e01288510052 0x534344802d0f3d 0x2c4418839021a))))) (q (q (q (q (w 0x2444780310116 0x1bc02e82e310f2 0x9442880290efa 0xb2005c08f08f2) (w 0x120412e402586a2 0x22e0268bea8063 0x15bc0ae8bcd0a6d 0x1ef410e8536811f)) (q (w 0x274417580a48123 0x271c23880291a7e 0x29204dc66f02de 0x31ec69d8ab3138e) (w 0x143be80ab0b3e 0x19bc257809b0ede 0x12bc4df409b8026 0x122a04fc47119fa))) (q (q (w 0x4c04f8005164a 0x83c19182930c22 0x2563378471012a 0x133204fc72b05e1) (w 0x19bc175802b02d6 0xf0c04f812308e2 0x11c404d81090cde 0x1a240f24095812a)) (q (w 0x15ec24383ae8137 0xc036409f8a02 0x15c40440a381d2 0x2ce0618b3480af) (w 0x6bc27c856d1775 0xa0c67b85cf1012 0x86c15e881d1096 0x2e14137879113fa)))) (q (q (q (w 0x2cc11a40b58f72 0x15c05a88af0a7e 0x19640e387b9170a 0xa4514856680af) (w 0x23144b5839b0cb2 0x9c4006859f00ae 0x71c46282cb0e1a 0x15c006859f0bfe)) (q (w 0x15e06085a4801b 0x1184314802108e5 0x2ce014880c8043 0xac205ac2c91791) (w 0x2ee25283eb0bba 0x2fb2060c2ab0599 0x212062c4a70942 0xd0c2008b2905b2))) (q (q (w 0x34e1d8823e8197 0x1e4206cc133194d 0x4c43240dd800a 0x127c25280a481cf) (w 0x2fec02f836a81d7 0x3be49f800080bf 0x1cda07ac563062d 0xc5a082c2dd00f6)) (q (w 0x81c00e405780ae 0x4860f880a6823b 0xc7c02b873901de 0x165438f81050eda) (w 0x22242154057862e 0x152c2e6812b01fe 0x1f1427187c1040a 0x3be0c5893f0faa)))))) (q (q (q (q (q (w 0x3bc07fc23b0e6d 0x2ac41d80050e42 0xc5c18f871705ba 0x15c082876d0e3e) (w 0x14202bc0f50242 0x774031827700fa 0x9840be817b00ae 0x20ec68683090212)) (q (w 0x2543b685a50546 0x14639085a50a4e 0x403ec0df1331 0x15c2a880050612) (w 0x42405380950eda 0x3bc05587c881df 0x14415b873b05ba 0x15c03e40518e42))) (q (q (w 0x235c000407d8212 0x15c18e8215014e 0x1c8404a876d0b4a 0x1c84002873100fa) (w 0x1f4055882280fb 0xdbc1bd837505ba 0x3dc398407d80a2 0x2e24152883b000a)) (q (w 0xdbc1bd837500fa 0x29a028c72100a2 0xfc4015407d8a4e 0x31624b80c48057) (w 0x722077c05b0a85 0x241f740f582ce 0x4162b1819081ef 0x24aa05bc0b9016d)))) (q (q (q (w 0x88404840b98a62 0x4862bb82a88123 0x53a04fc333013d 0x66405341238352) (w 0x4b613080a68257 0x29a09ec529014d 0x148c05341438a26 0x54628b80a68293)) (q (w 0x29a0acc51b014d 0xa5405341618546 0x1ce03980a682db 0x29a03cc079014d) (w 0x71c0d240a783ba 0x5c60e3827082df 0x13a4276821102dd 0x74c49d87ee82f7))) (q (q (w 0x474028417d83ae 0x1c8a08ec5910e76 0x144164891b093a 0x37c00e841908aa) (w 0x1cda0c8c59100ae 0x115448d872318d2 0x7420c82370592 0x14433b819101be)) (q (w 0x762c880570b4a 0xa0410585d10091 0x7408e876c8093 0x146128870e803b) (w 0x21c202bc01d01fd 0x8c14240ff9372 0x23e208ec0cf022a 0x117424184b102ba))))) (q (q (q (q (w 0xa943ba41918c0a 0x143bf419980b6 0x6341188862833b 0x68642f880b0f76) (w 0x330434b85990d85 0x2b3c15c82c10bc2 0x218c30285410c3e 0x20840d0884504e6)) (q (w 0x68642f818b10b6 0x45204dca4f0135 0x1c42023c0470096 0x215c61c854114a2) (w 0x197c0b08cfd19fe 0x16c42c85eb0156 0x2ae58e81c48097 0x5ba0d2ca5d1015))) (q (q (w 0x147c33e416f8366 0xcc04c41a9864a 0x2adc11289348067 0xb0436940998482) (w 0x1b8c3a5836a835f 0x154a0d8ca570a8e 0x190446189c90e92 0x6ce30284d1137a)) (q (w 0x9ca086c4810219 0x2442b41b794a2 0x4b409580a68373 0x4ae03c807d04ae) (w 0x4400d80170039 0x5c0088056837b 0x124424d80118036 0x131c234802a802f)))) (q (q (q (w 0x123c008401b8996 0x7062c7801b0932 0x86430a839d0021 0x132a0e2c64d0c96) (w 0x1dfa0e3c24f002e 0x188425541c994a2 0x29a0ecc45708ba 0x55c08d40a78356)) (q (w 0x35405d801083b7 0x5444cf85850cc6 0x2ee09686630b0a 0x10b2024c18b0091) (w 0x17d459480eb0196 0xd62075c5c10802 0x14c1d985a500e6 0x1004153841105ea))) (q (q (w 0x14e05283230b82 0x15a039c46d0021 0x3e00c800f002a 0x1e2a00ac04f1015) (w 0x1da40148943016a 0x1e8457281c88033 0xa400a80188053 0x22cc0d2801301d6)) (q (w 0x662fa891901c2 0x2b943bf40298026 0x2974014404f8f42 0x185426b80408053) (w 0xa9c029802f0766 0x3ac58b842d0052 0x10042fa801306be 0x1c9c43d4029801e)))))))) (q (q (q (q (q (q (w 0xa63db80288083 0x10400ac0150ed1 0x3541d9856d01da 0x2ac04283310256) (w 0x2448c855f085a 0x198c32781e900fa 0x8a420085f5025a 0xa405d800f0052)) (q (w 0x10620580888053 0x218a014c02900e1 0x2974014404f809e 0x297400c40298026) (w 0x8a400a88188033 0x14e459800f0032 0x1af40e282bd12e5 0x214061803908aa))) (q (q (w 0x185411b8ae10066 0x198c32782e918d2 0x38400e8329009e 0x246458b842d0812) (w 0x17d40298b6306be 0x3c00c82290802 0x32c00082548033 0x106c58b842d005e)) (q (w 0x6401484010bea 0x135c020401d801e 0xbc16182af01fa 0xa9c58b842d0766) (w 0x3c20085f50f6e 0x6400e861b0053 0x4c00c8029036e 0xbdc20940198952)))) (q (q (q (w 0xd741ab80790726 0xc8c20083411672 0x2984065857e803b 0x2da014cb2915c2) (w 0x2d7c019c01109ae 0xbdc06f8b071652 0x50c27540398802 0x13e02c88948083)) (q (w 0x1042029c4a10021 0xc8c01940598e36 0xbdc06f8b0716be 0x10041da88ff15c2) (w 0x1154019c5ef00b6 0x226132881680f3 0xe2052c2430b5d 0x23fc2088ae107b2))) (q (q (w 0xe600785fd0802 0x115400784010051 0x1e4430804f00f2 0xa5c40b40298026) (w 0xa41528029009f 0x1e60b688168053 0x2ae16082c70d7d 0x33403a8a63102d)) (q (w 0x1d6430877d0f3e 0x2de37f82e702e1 0x7aa05dc6ef0021 0x2de00780b702ce) (w 0x1c0203ac08900e9 0x3c0424089801e 0x32e007813e810b 0x8c206ac00f0325))))) (q (q (q (q (w 0x3c16b40df801e 0x3e007830681db 0x5ba03ac04f00e9 0x147c0d48cc500ee) (w 0x2a4c165803280ef 0x1d2019c4010bde 0xcc388412b82c2 0x1b5414c89708067)) (q (w 0xac26e40338066 0x22fc388880b05da 0x188a09fc0330532 0xa6440587791286) (w 0xcc09f80e70c0a 0x33fa014c0750052 0x1e5a019c5ef0cbe 0x1e5209fc8670b4e))) (q (q (w 0x30ec09b86031226 0x4d440c805b027e 0xce14c803301d6 0xa401980130095) (w 0x1d415280750256 0x1e7a014c07504ea 0xe2c26f40338b4e 0x2992025c213071e)) (q (w 0x1b7c37e40758666 0x55c066845f1a96 0x1d403c80930096 0x2c430886f09a2) (w 0x2254179809510f2 0x225c3be88831072 0x1ba025c02910a2 0x8f443740eb8c36)))) (q (q (q (w 0x15d424389c88257 0x3ac095879e826f 0x12e447804b112e 0x12044d38a0900f1) (w 0x214444a809510c2 0x88c49a40eb8052 0x243c06082db0482 0x3ac03c84810ade)) (q (w 0x220c41c86d10dba 0x2184005886f00ea 0xa44288895012a 0x1d4049888e80eb) (w 0x2184005886f07a2 0xbcc43c856f012a 0x223c0148851112a 0x1f844034075912e))) (q (q (w 0x3ae20f81148183 0x12c44b891b00e9 0x12c04080748097 0x227437a870e8097) (w 0xcc0b64075890a 0xbcc44a806f10de 0xa4428881710f2 0x231c0e04033911e)) (q (w 0x1b2037c8610cca 0x5dc3ac406d9606 0x14fc1cf85a907aa 0x21842b683c9045e) (w 0x22bc00588371a56 0x183c04a8bbb1a36 0x18ec44788951192 0x4e2040c5f705d2)))))) (q (q (q (q (q (w 0x20644a80810e1a 0x21bc2a080b50f3d 0x205c040888f0016 0x2e025803309e6) (w 0xce332816b0381 0x2e025800b00dd 0x71a020c4d50081 0x231c025c67707e2)) (q (w 0x3345ca406f90c2 0xfd44ab80b68103 0x2dc0408758816f 0x55c066800b112a) (w 0x67c44a866d0efa 0x1e7c03c800b0efa 0x1bc005800910de 0x702005c04f0016))) (q (q (w 0xa943b4404f8cca 0x19e5f7806680df 0x1e0203cc02906c5 0x120440d4081854a) (w 0x44c17f8024816f 0x20444028387019a 0x4ac037800a8257 0x2de09a8079016e)) (q (w 0x2c05b815700dd 0x51c1908106816f 0x2fc1808399080a 0xf2415d82cb14be) (w 0x258c6768ce303e6 0x183c16f87a901de 0x16c014865f1032 0x42400585eb0c76)))) (q (q (q (w 0x2fe15287728053 0x2dc005802900dd 0x1be14c800a8053 0x38c1a886810ead) (w 0xa205bc11b01ca 0x118405e402980de 0x3be09e8b56817b 0x3bc2d38ce716ad)) (q (w 0x2d5a05ec135017a 0x282c05f40ef8a42 0x2f400540bf81de 0x2a05ec0790052) (w 0x2e7c04088cd017e 0x2f40ab8199026a 0xa416480790016 0xa643c5402980de))) (q (q (w 0x202a014c00b0052 0xa600580290532 0xa400580950e21 0x2060b0800a80f3) (w 0x219a05ec0f719fd 0x16c33a80bd0b4e 0x3dc30040bf8c36 0x19d461d8ce7101a)) (q (w 0x2c040861b017e 0x1e4014806f026a 0x30ec05e879480df 0x19d402d879702c2) (w 0x1e7400580950f42 0x1a02014c06f0052 0x314421282f901ca 0x4c435f8a570c46))))) (w 0x16e23d807f0966 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8412152194057900466201),(2,16979533911),(3,1260136400555703918738734290244283183413755910),(4,1974501),(5,16643981365),(6,77078356016770753403199529),(7,8855482116402176360500),(8,14631420108),(9,1843415),(10,1008906382290690101),(11,1153045214631919776),(12,17114521721),(13,140752589668512),(14,70126220901797175973290024),(16,309519165554809381754111377437),(18,153825244086834826198930671584319239282692),(19,2474706541639984282934696663859250),(20,16107110453),(21,15101280465),(22,1010193228122421062063626649629),(23,125908510883892),(24,314474552821496187609552420893),(25,2089185),(26,4685981958111478079510),(27,1253428),(28,9335043411424836780085),(29,8264704347755415633945),(30,17047003262),(31,563003283292266516),(32,1062976521021718568),(34,240189083004127325101326811156),(35,39034340671495),(36,3726634157842379481129),(37,16175079584),(39,17114603680),(40,314474552821343049278430756884),(41,122609976590540),(42,21103766325433756459092414555660386310),(43,9798992004),(44,8117513204985577775145),(45,766332336755203908679526040898670439923364960672009101330),(46,16643981364),(47,1182071540866896432860565192209923202076614681),(48,8449599685440142737517),(51,1393950400152372470678950544941793787569651716),(54,5354806215272088603193792767533062),(56,426024),(57,139103053660364),(58,38388006936214497804107820),(59,628946386224138671987802677289),(61,15100993648),(62,16175145000),(63,20771479608897131142536899933054959641),(65,876630),(66,119861197504711),(67,508963389251969103),(68,140203907670221),(69,32039153918680209994088487),(70,139100502827120),(71,572019281995890735),(72,69825900978223),(73,572019281995980887),(74,2072801),(75,563017030140936269),(76,4612194980714175127593),(77,2048711557711195665385863751286790),(78,15504023716),(79,572025879065714767),(80,572010484829118496),(81,688374454119786135678038908934),(82,508967236401487889),(83,8560081973904729767975),(84,283753167957860360),(85,14610384314609596538926),(89,12215066724),(90,563009333559205917),(91,18777495616066587974885953512409325572),(92,277332120254960645426268094510),(93,1108003719659225238),(96,17614035677211874039828804271960432660),(98,122609976574048),(101,1148550411701772471),(105,33854018585813373099032620),(106,77380624486820780615442623),(107,10000425012),(108,38387970114800438842490927),(109,16107003984),(110,139102583201820),(111,16980304055),(115,139652406165600),(117,3505273226206736711688),(118,8560320698225723113525),(120,2150175606465101724096830399414301),(122,16174424199),(124,572019281996005446),(125,122060220711059),(126,12013690932),(127,9298185902041758228518),(128,314474552821496191459587948569),(130,1031448024625938592),(134,4685936918815997894663),(141,508960089374457885),(142,238718269719232517),(143,68726724984883),(144,314474553079813667132507963450),(145,563009333827641385),(150,16174686248),(151,8275532640176109835900290660417602),(152,68725651234869),(153,4686031507602916499503),(154,1966192),(155,572025879736803407),(157,144296839433610434885571216589253932892164),(160,14899929223),(162,684615866931126296),(164,15638241320),(166,51682885181459),(167,563005482785480745),(172,15638257704),(174,572024230469304367),(178,125351506649129),(180,1013423728363749521),(182,1499176),(185,548888),(186,59380540940324),(188,463924644199129120),(189,70126147164355527891656745),(190,2535578531065519451496867065626632),(191,2576175538828173128982547298197510),(192,4685981958108189401125),(195,277330607474205999522214215696),(198,563012082606710825),(200,172884213875445636570832106997983241257004),(202,10773348923201055662084),(203,68726724976693),(205,110621398517234025747955790),(206,684615321202122776),(208,4868332940401860091857151604367385),(209,138550679412789),(211,131949919002691),(215,68723436593172),(216,1393950400650893811371717242802259910490996742),(217,21104029996760417836154294109888528428),(218,98532140280550389485060174),(220,132506184351840),(221,238713322185367569),(222,119860593524789),(223,563003285104205849),(224,140754602959008),(225,15101173908),(230,139102583701625),(236,20771479601469491128248604711125991468),(237,508960089374433305),(241,1182071540700742911100902374766373612128714758),(243,1806001728584532012),(246,138553565610070),(250,38388006967750141965844546),(251,144295842390971137499199812168315419279364),(252,15369691157),(253,29140346839060),(255,37480832969660160073408558),(256,55531914371117),(259,563003283292266521),(261,3726584609449915523078),(262,572025879400980509),(277,20771479608897131142536893335381155860),(281,549493036447866899),(284,572017632728301606),(285,1499188),(292,15089733919008555704326),(293,184665178854596613),(294,490925348289355796),(296,572025875709927444),(297,1008875042450677813),(300,123709756670112),(310,1002762564096167984476809478148),(311,1139537163924217958),(314,2040049),(316,53332421566486),(317,2576175536713659888931101622157374),(326,88859811116179601865359365),(328,17114603613),(334,14430101657),(339,14429495348),(345,1010196855158174857030407831584),(346,138553766846531),(348,572025879736918076),(354,3726683684792017559557),(357,139104328851662),(359,68726255394893),(360,426008),(377,1139537709519003701),(380,238718270792998917),(381,15100985430),(383,238713322386694149),(390,563000534513197081),(391,55529833930793),(394,224307217989731),(405,70126147164335738092437637),(411,1468220762757849094),(412,1468229558850871302),(418,16912449588),(419,123709420339286),(421,529876724821110505599297830978),(424,15089828501747556081668),(437,15053020595190753755202),(446,563017031214809165),(450,8275532637455916043283586448203842),(459,963853888912793621),(469,69827377619015),(470,572019281593229374),(488,508967237811183693),(498,29139474259987),(507,70126220757660545743331415),(540,562979093835259945),(541,1010196854899879905402200621122),(545,140203907317905),(548,140754602958993),(562,172884213875445636268416117091897860112430),(580,262472306053458114634320543810),(593,1153061708849963198),(621,486444287844851717),(638,56629546967087),(665,252559716803036370987714134020),(667,67627347927078),(668,4685981958111478079526),(711,140752589529248),(718,13154099221),(752,4612194980714175078420),(790,38388006967747942472499229),(813,17114800369),(821,76171182117838041390915780),(831,1134975279375261717),(832,1787965337157812228),(834,1751958533056086060),(835,1823994134176776196),(836,1842008532686258180),(839,3350793),(843,55531578957860),(844,572010485097168925),(847,4612140932571314167849),(848,3350807),(850,3350811),(852,3219749),(853,3252517),(857,3252519),(860,562979092895604761),(863,1783483730447679532),(865,1819512527466643500),(866,1842030525603495980),(867,33853833920188962826453008),(868,9371513511720534704153),(871,14499618272979467206722),(875,508963389318750249),(879,982950687764323439362969903122),(881,68723436593188),(889,3252551),(890,69827377741871),(892,14942340130748496445506),(894,14610298737421724516418),(900,463926292795170823),(901,8523702366),(903,477416199010238508),(906,572025878663061551),(908,17114734799),(917,15369773275),(926,6632662411320140293001569326694466),(932,56631426015279),(937,9297717512833278877718),(978,391835709717291015),(982,563012082607030308),(984,9298167934925269008531),(985,5172633493306766826251792895574064),(986,486444288650321940),(987,15503966423),(990,69827176046639),(997,508929300431577105),(1008,391835709247488007),(1021,319781964573900807),(1027,2150098844208105591415721020260358),(1046,8389484636),(1047,62128782958640),(1070,1012666085185398941849200246788),(1077,563012081197621296),(1094,283753167957860388),(1102,69827377741886),(1107,572025879736934462),(1109,51682885394454),(1120,138549270642784),(1133,1253416),(1134,10200875032),(1145,68725651234845),(1148,262470492037476332793191841836),(1151,14765711508),(1152,508929300297359377),(1157,69825498669118),(1159,572019281996005438),(1161,563017030140600349),(1164,135254830145686),(1165,69827377725500),(1168,8523080338336983064600),(1176,2150190453584585897409895756611588),(1177,76171182117838041390874820),(1178,454892702644117542),(1183,463926291520200745),(1185,1080989267109322861),(1193,69825095983126),(1197,69825297104947),(1198,980480551227301170646341804054),(1203,238708374114467845),(1208,819724959559196725),(1209,563000534983155732),(1210,562979093835128857),(1212,238708374383042582),(1213,572025878662783005),(1220,563017031214342189),(1226,1044949475913932933),(1233,495452589698629654),(1235,572024230469492830),(1244,60480052568102),(1252,69827377872990),(1260,572025879736934494),(1264,69827377856604),(1280,69827377872958),(1285,4612194980714644938793),(1287,218258158952452),(1288,563003286043729945),(1289,563009333827960868),(1294,123314603042287727034376258),(1298,122408425186410819356295234),(1301,119688342092277903713206338),(1302,968371786755506323),(1305,3173137230899041058820),(1307,307042076661112988414421516332),(1322,81915763957768),(1323,309519165997544756919495245870),(1344,262472305868950137102397882384),(1346,342311506240749574),(1381,14429511775),(1383,572025879736918108),(1394,436878302859436054),(1400,69825498636355),(1405,125348822294569),(1410,129757943210148),(1411,1108003719927685270),(1412,463893304023654407),(1414,123153825849411),(1415,14094540948),(1428,16980304077),(1430,14430101639),(1434,15369732244),(1436,15503909014),(1450,69826572509251),(1455,15369732311),(1461,454892702778335252),(1468,32040297616812779986280454),(1471,114362498031749),(1482,436871705521192977),(1484,15369691284),(1487,4686036006804967399511),(1488,572025879535558743),(1493,3468379737510098706453),(1510,62127776063527),(1527,262474421489161483201370275844),(1530,60480052158502),(1532,572024230469533775),(1537,572025878663061566),(1546,16980336836),(1560,2576128492272046993798198600974340),(1566,69827377856572),(1567,30830043577577798159613956),(1572,1002769819717413776021634170942),(1573,14610330271413866733609),(1582,572024229798355023),(1587,238715522013962260),(1594,1031448572636012581),(1597,10805313560),(1599,69827377356839),(1605,10805313564),(1610,563000534983155748),(1612,563012082606833700),(1617,12215132256),(1619,572024230469156911),(1620,572019282331172911),(1621,722987208043732522256977526788),(1641,463924642386616327),(1642,1135007721545826428),(1648,495452589698260999),(1662,2039860),(1672,114362363207689),(1673,572019281996046430),(1680,20605326116852563957543899932555493420),(1681,1031449124270817376),(1690,508967235126427693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742652 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1174259814d17dd 0x284c13f862880df 0x2c13a802880f3 0xa600487728017) (w 0x117422b8bf90df1 0xb0456785410d86 0x7f469a40818c0a 0x15d4241863e817b)) (q (w 0x9040548ca6817f 0x3be137887a8153 0x3206ec0dd0f41 0x3de0058019000a) (w 0x41e0d7859d0261 0x8430182410f65 0x86164891308c2 0x1222095c09510a5))) (q (q (w 0x1c3c4e487bd105e 0x151c22d827b0242 0x334106830d035e 0x5b43c541398c0a) (w 0x7ec0c08286827b 0x1a0205ec56f017a 0x206a09fc6b3051a 0x13f4387414382da)) (q (w 0x51e0d788a704a2 0x20320a8c0cd01b9 0xa0a020c80f0082 0x34c500411f823e) (w 0x206a069c70f113a 0x214a0b0c8090032 0x30f20b3c8990032 0x66a0b7c2c70a9a)))) (q (q (q (w 0x7520b8c72f1456 0x5de30287bd18fe 0x60612881af01a5 0x64e2988ba110b5) (w 0x21920ccc0190f45 0x202a0cdc8450032 0x6643c8419f82da 0x69600288628333)) (q (w 0x47a0d4c1cd1031 0x24d20dbc2c7049a 0x71630287bd18fe 0x28ca039c47500e5) (w 0x472011c26b0046 0xafc14140e981d2 0x289401641c784d2 0x76c0e386c50d86))) (q (q (w 0x462016c0cd02ae 0x72606689790086 0x292095c12b1089 0x1a3c03640a587aa) (w 0xeb4653836b0b96 0x1a3c35080a280db 0x1b410f85af143a 0x2b9434c81190392)) (q (w 0x15dc1e880a502ae 0xe00180e880db 0x312051c08d1011 0x2012052c7b71652) (w 0x7400840e982da 0x763db84a70942 0x21ea0e6c16d0351 0x720eec80f01be))))) (q (q (q (q (w 0x5660ee801d82b2 0x7320eec16d1011 0x203a0acc00b02b2 0x2dac51b41cd81be) (w 0x16bc51983cf04d6 0xbfc12085771952 0xb408d81c90d32 0x7260418ae502ae)) (q (w 0x2b940f0c0df0f15 0x7340528b3901c2 0x736046880c814b 0xf940348065187d) (w 0x77c12281d703a2 0x1d4c4314185830a 0x21ec59c801301c2 0x7243c840a5814a))) (q (q (w 0x6140958397103a 0x3bc179881d0146 0x7460ac80a50016 0x2c179800d10a9) (w 0x294077815903a2 0x92c012400d8016 0x374012cae502ae 0x2c4298887107a)) (q (w 0x256c10f818683a3 0x6ac5b5893504d2 0x145400483f710e2 0x221c5ca81d11122) (w 0x6a40a888530902 0x2c05280ef02b2 0x14440764187801a 0x256c06c870e81db)))) (q (q (q (w 0x3b44388b6b0b96 0x221c00584c508f2 0x36646087a1038e 0xcf40b48b7f19a9) (w 0x96406c846f0022 0xb9c0dd875b07e6 0x1ec0c287a11182 0x20f442981a50352)) (q (w 0x2c077800d030e 0x2940a88159014a 0xbfc05b40d98016 0x37405bcae502ae) (w 0x214c443883d02b2 0x37600580a5001a 0x37444885150195 0x2c05280ef0352))) (q (q (w 0x32e00680d91132 0x37633288c10381 0x29442980cb034a 0x3406c88990016) (w 0x1b46908ca8801b 0x2f4016808f0122 0x3340ab811b0d32 0xb6006808303c2)) (q (w 0x3c447c80450975 0x28cc05683e5031e 0x20342688179058a 0x10c0e3808301be) (w 0x2b9406681570232 0x4b405389b8808b 0xf9402281830afa 0x18c02182c51466)))))) (q (q (q (q (q (w 0x2b940ab86990232 0x734268807d019a 0x78400581350012 0x232016c00d005a) (w 0x34016880516aa 0x2c1c039402d8016 0x1004572803901c2 0xe60b087a30bfa)) (q (w 0x7740058019005a 0x722016c00b000a 0x784022c0cd18ce 0x14006802d16aa) (w 0x9a436340638016 0x8045ca8b6b0122 0xe341058a850136 0x134458483e502ea))) (q (q (w 0x734187818b127e 0x20c03181350012 0x2c002800d005a 0x3dc00580050072) (w 0x1143c84039805a 0xe440e88550146 0xb4005800501ee 0x16002812a805b)) (q (w 0xe600980df1015 0x15f40d681330471 0x2c01c800480c7 0xe60fc8856800b) (w 0x39a036c0131039 0xb4002407d8032 0xb60b68818800b 0x1143d0408d800a)))) (q (q (q (w 0x106c41e8009026a 0x7fc39e81b4808b 0x2dac2e5826918ba 0xe3404d8a850122) (w 0x24fc58483e502ea 0x23402288710316 0x34443883d0836 0x2f40454045800a)) (q (w 0x344c0f1860d0e92 0x24c4d3890f01f2 0x4d429c8035010e 0x5340868887107a) (w 0x33402a40358902 0x20f401a859f0f42 0x114429810d110e 0x15201ac00d000a))) (q (q (w 0x1e8424080cd004a 0x114429810d006a 0x340028887107a 0x6c2c78016804b) (w 0x13dc0e580ea802f 0x172c2e38537050a 0x71c38786410c8a 0x15bc3d080cd18ce)) (q (w 0x2064031888700f6 0x218c0098853005a 0x14012800d0016 0x9606e88628037) (w 0x1afc43882211269 0x24c436f800901fe 0x71c07182ff1122 0x319c5728157016e))))) (q (q (q (q (w 0x19fc3d08887107a 0x6c0b3800d011a 0x226401280050016 0x2782002c0050036) (w 0x227448581210322 0x129c029400d9402 0x960d780508037 0x12041d58bab0141)) (q (w 0xd61038198805b 0x14257816d0029 0x1460a48b04808b 0xdac05584571235) (w 0x9406782490d02 0x12040a6889d012e 0x2bc462e81930e2a 0x14e2578605021a))) (q (q (w 0x49202ac45d0875 0xff43038445029a 0x2fd4141406388f6 0x6bc25b81d9179a) (w 0x1734669408b8ae6 0x92442e8117066a 0x31c06782b306a2 0x12cc0378426811b)) (q (w 0xe145f7406f84f2 0x33c67089a30492 0x2340858279018e 0x23e0b58016811b) (w 0x1f4422803310a9 0x25d401186b880fb 0x44c08c813d0086 0x4e2011c00501d2)))) (q (q (q (w 0x2c03e81b701d2 0x10e0028045027a 0x1312048c3471089 0x272423c819f07e2) (w 0x115422d827b044e 0x30f448d8181071e 0x4d403e80e90592 0x54c021813d0016)) (q (w 0x8e02280050046 0x7642c801d1089 0x11400e80130f21 0x65200ec023019a) (w 0xa1435486a10006 0xcdc2e786f10dee 0x941d580470e92 0x150445381b7028e))) (q (q (w 0x1f45aa856f03ea 0x4c0cf40038016 0xe00180238122 0x15041cb80130071) (w 0xc2b78b5503ea 0x8c00e8005008a 0xe022800b00fa 0x60c00ec16d0081)) (q (w 0x1ae461e82b90a7e 0x72011c13d0592 0x47c0c1853f0a82 0x50a00ec2c90d72) (w 0x67c00e8c8b009e 0x328c025401d8046 0x4d40cf802380f6 0x4f200ec01d0073))))))) (q (q (q (q (q (q (w 0x14022801d019a 0x1e4c0118134803b 0x173c08e8caa8083 0x1b140a38749083e) (w 0xdac0bf86ab0492 0xdf467085410dfa 0x27644c481a703ea 0x167c45380930ade)) (q (w 0xc32021c09f0c0a 0x215c3c981b308c6 0x10c09a88210012 0x8c0db81af00ea) (w 0x102011c043026a 0x8e0218023019a 0x14fc028816d1285 0xb2435c811f0306))) (q (q (w 0x13c3d140418b3e 0x67c02080439916 0x1e4a01cc0390046 0x8c01c80cd0086) (w 0x1140028003003a 0x13141e680da8007 0x20b4385845508f2 0x13c00b888b0cee)) (q (w 0x14001885b02d6 0x9240974003808a 0x8e03d878a803b 0x254c21080e50671) (w 0xe61b3848507fa 0x1e42020c013072d 0x19dc09a81b70272 0x12bc020816b002e)))) (q (q (q (w 0x4c002884b00da 0x215c0c5803a802f 0x19418786808077 0xf940be80ab00d2) (w 0x1e540c581c5029e 0x2401d8207172a 0x1060d78083026a 0x20c41081390f25)) (q (w 0x2bc0a380268087 0x1a04089833704d6 0x11f451584b50de6 0x1a403289c906fa) (w 0x1c3c0bb857702ba 0x6bc0db8083001a 0x1e3430280bf0bc2 0x6dc0208043040e))) (q (q (w 0x1b0c13680d2804f 0x62c0e2816f0dc6 0x106041881d108e 0x71444e86e30e1d) (w 0x24643ca84790316 0x3122021c5fd0206 0x1b8c38786c30a96 0x1160c581c50246)) (q (w 0x2032023c16f0f29 0x10e3028043008a 0x10401d804715f6 0x33c04181350012) (w 0x10601380c7019a 0x262450580990101 0x1c3c00640458c0a 0x11540c18060801b))))) (q (q (q (q (w 0x11e09886e3032e 0x1944e4837d1861 0x11c00681770aee 0x21140228847064e) (w 0x18144c48083103a 0xec15a8042808b 0x1044c480451732 0x30c06780cd018e)) (q (w 0x181430d8083004e 0x5e00280170006 0x34c03a854b0365 0x7140b781230dc6) (w 0x1ec40640278316 0x9e01381350012 0x8cc3438069027d 0x1b1435f88a7062a))) (q (q (w 0x1f840d780250d86 0x2a0201dc6051312 0x574243806b06fa 0xec37a80a90aee) (w 0x18144c481af00ea 0x9044468ca68077 0x246c4f08a5704fe 0x4422a80750746)) (q (w 0xc9c3958b35008e 0x30c06681c30f2a 0x9c4c4818d0076 0x5ea013c4af0c0a) (w 0x27426a8511132a 0xac5aa88290083 0x24193872b106a 0x9e013830f104a)))) (q (q (q (w 0x115423c810502c9 0x9c416870b02d6 0xee2f0803a804f 0x1e9413f890102bd) (w 0x295c3538681187a 0x18144c486850d7e 0x31c06680cf026e 0x15dc032801c808b)) (q (w 0x7603a80450152 0x140018027002d 0x152c0d980d2804f 0x6bc0db81c50f6a) (w 0x1c540298180808b 0x1d409a80450372 0x1160c981b7035e 0x34c35f87090d01))) (q (q (w 0x62c0e2816f0dc6 0x64c42f800910ae 0xe2028c0c7019e 0x25c0b880b90de6) (w 0x2e842408053005a 0x11402886050e2a 0x11c00e402d8326 0x167c0d08857064e)) (q (w 0x30c09b86051312 0xec0058b0d0326 0x76586802d0326 0x109c0d885a30ff5) (w 0x42c088819704f2 0x300c012800d029a 0x1fc38a8ba10902 0x18144c48193003a)))))) (q (q (q (q (q (w 0x9c586802d026e 0x360018005002e 0x5e00584af00fa 0x283a00ec0350015) (w 0x1e406780258716 0x15042f08c990156 0x9e505818b0132 0xb621c85cb1311)) (q (w 0x2c00b801d0335 0x8a00bc00d000a 0x1d4200ec18b0d72 0x198422487950376) (w 0x4d2011c87310da 0x1400e80230012 0xc3200ec00d0006 0x8e43987950522))) (q (q (w 0x25d443e87e1000d 0x1e8c04e80cd0d72 0xcc0168841007a 0x1e8a003c18d0046) (w 0x1400382c90066 0x7400680170006 0xa1c63a811e800f 0x1c019888a803b)) (q (w 0x62c3644007801a 0x1a7c34b80488047 0x4ec3cb40358316 0x56c044896703ae) (w 0x128c39f801100d6 0x1c6417786630886 0x542fb818b0f26 0x8c01a82bd058e)))) (q (q (q (w 0x62c35c83e50dc6 0x340018005061e 0x3609a8007002e 0x3442b82070f29) (w 0x1c00281350012 0x216c05a8798801b 0x1400680158a5e 0x1b5c691400d800e)) (q (w 0x1f84403801d0b9e 0x208401680cd12ea 0x215c12983270f26 0x42c25988aa803b) (w 0x8e1438281192a 0x23403785a30c51 0xb412080c10216 0xe603f80230312))) (q (q (w 0xb44b9808b0181 0x24c40ea403b80fe 0x30c0638111008e 0x2743cb80390076) (w 0x1fc01181830312 0xb43ca878d064e 0x34013801d040e 0x140018017000e)) (q (w 0x1a04087895c8047 0x7c1f28533050a 0x24cc0bd81830702 0x1e5c28884d5013a) (w 0x7e3f083270f1a 0x1a8c311806314ad 0x1b5c36281e700aa 0x81c01685cb0b9e))))) (q (q (q (q (w 0x312c0ea4039810e 0x45407186811262 0x2874435403b8fc2 0xffc058403d86d6) (w 0xf43528689024e 0xec0e7810f04f2 0x21c01c82f9050a 0x167c30d87e1003e)) (q (w 0x81c3c6807f005a 0x109c23f805a803f 0x9044988b79009a 0x42c08881d703a6) (w 0x7c06780c704fe 0xb43ca878d00fe 0x7401182c1040e 0x3400b8007004e))) (q (q (w 0x1400a80050006 0x25ec3c04003800e 0x2c001876f0032 0x2cb407d8056800b) (w 0x1cc1948085094e 0x100447f841508da 0x1dfc06f8768800f 0x1dbc0098771000a)) (q (w 0x12a002c0030ebe 0x36001877118f6 0x1d7a00ac00311b9 0xc9c274853f016a) (w 0x4c3b8401789aa 0xc9c020401d8006 0x6343b9872b0056 0x67400a800d0ef6)))) (q (q (q (w 0x1dc4005801d0ede 0x344427e401f8006 0x1814453870f0152 0x1cac015802d0eee) (w 0x6343b98327020e 0x1dbc0ce800d0ef6 0x1dc4005801d002a 0x36001801f0eea)) (q (w 0x343c08c7b009d 0xd2006c0030ee2 0x140ce8015028a 0x1dec01480030016) (w 0x2ca4003401d8006 0x1ed426d8024800f 0x326404c87ad0156 0x6743bb8a0b0a82))) (q (q (w 0x2c00e80050006 0x144400b401f802a 0x34490801f0ee6 0xc002819d002a) (w 0x151c03340178016 0x34406480210c0e 0x1184489803f016a 0xb9c3bb81730592)) (q (w 0x1dd45cf87810bee 0x54005819d002e 0xc002801d001a 0xc3b480030ebe) (w 0x2ea002c8db0007 0x352006c0f3053a 0x15c094814b05fa 0x175c250832b0282)))))))) (q (q (q (q (q (w 0x1dc28f800d0022 0x3cc0058019000a 0x36001829d02c6 0xa7460a8b290379) (w 0x5bc02140118006 0xc7c008881912f6 0x5cc406880f127e 0x340b280030212)) (q (w 0x162006c80b000a 0x1420080b30596 0x25c440c8003053a 0x584006880f1016) (w 0x3cc59c800b0836 0xc14b80130006 0x2e00581a9001b 0xd2008c0b30005))) (q (q (w 0x2c30d80050346 0xa5c008800d1012 0x1601b80038006 0xc9c288866b001d) (w 0xd12005c00309aa 0xc038400d8006 0xbc59680728023 0x36001800d16be)) (q (w 0x6a200ac0030475 0x174001800d0476 0x360018cfd0006 0x5e00180370edd) (w 0x3a00ec0030061 0xc9c0a4872b0056 0x118c4f0400f8006 0xc168401f8a8e)))) (q (q (q (w 0x115456581008043 0x20440068b5f005e 0x84001880902c2 0x7dc11540239016) (w 0x28440ed824b0f4a 0x2054012c78b02ae 0x3440888050012 0x8440580110046)) (q (w 0x8c004800e8047 0x9e17d8022801f 0x57411187cb07ad 0x41422a88f308ca) (w 0x11e43678ca30e0e 0x4dc45389a70126 0x20444028605003e 0x2c4078815095e))) (q (q (w 0x26006861b0012 0x2440d8ca3009d 0x3c011878b095e 0x17400a80270042) (w 0xc67e40098006 0xc67e80088017 0x3600180d68013 0x2007c00301f9)) (q (w 0xc15340018006 0x7e0cd88608007 0x6c001814100ad 0x1e0038b29001a) (w 0x3c00687b11459 0x4010400d80ae 0x2c3a007c0090022 0x314035815514aa))))) (q (q (q (q (w 0x100407a81410e9e 0x217c00680050ee2 0xc00388630c5a 0x215c200885b1042) (w 0x4400787930012 0x211400080108007 0xe0048003002e 0x54002c1a9102d)) (q (w 0x1e2a003c0030836 0x544028811003a 0x2c00340038006 0x5440540038006) (w 0x1e00980038006 0x4d40018677011d 0x3e316878a801b 0xe001809503d9))) (q (q (w 0x211c425881d0695 0x24001800d000e 0x106c00a81a88007 0x2440640038006) (w 0x1c408800e800f 0x54001800d100a 0xc00588168007 0x19840474003802a)) (q (w 0xc00a881a800f 0xe9c23d805e801b 0x55c0df8a11059e 0x204440680050f16) (w 0x842ff88050002 0x24008800d0032 0x196c40b400f9016 0x540078135001a)))) (q (q (w 0x340038134801f 0x400f4007801e 0x600880090006 0x84000841b0009) (w 0x944054005802a 0x201400280071022 0x5400880210002 0xcc001881a8003)) (w 0x580150002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h108 h122 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4048,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1081 21),(R u121 (R u106 Z2093 106) 121),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z188,Z4155,Z188,Z188⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2388,Z3321⟩,⟨(R u79 Z556 79),(R u96 (R u92 Z1644 92) 96),Z2641,Z3668⟩,⟨(R u85 (R u65 Z875 65) 85),Z1905,Z2829,Z3939⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4085,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1133 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3178⟩,⟨Z402,(R u96 (R u92 Z1437 92) 96),(R u79 Z2421 79),Z3430⟩,⟨Z618,(R (R Z1734 u36 36) u42 42),(R u100 Z2687 100),Z3773⟩,⟨Z928,Z1957,Z2862,(R Z3959 u78 78)⟩⟩,⟨⟨⟨Z88,Z4101,Z88,Z88⟩,Z1189,(R u37 Z2287 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z455,Z1507,Z2475,Z3522⟩,⟨(R u79 Z757 79),(R u100 Z1799 100),Z2764,Z3899⟩,⟨Z984,(R u101 Z1996 101),Z2909,Z4004⟩⟩,⟨⟨⟨Z139,Z4138,Z139,Z139⟩,(R u96 Z1226 96),Z2345,Z3298⟩,⟨Z512,(R u96 (R u79 Z1582 79) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3612⟩,⟨(R u79 Z808 79),(R (R u100 Z1870 100) u108 108),Z2796,Z3920⟩,⟨(R u21 Z1046 21),Z2045,(R u121 Z2941 121),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4055 u27 27),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1105 85),(R u121 Z2106 121),(R u57 Z3112 57)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4159,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u92 Z1328 92),(R Z2404 u15 15),Z3327⟩,⟨Z565,(R u96 (R u92 Z1651 92) 96),Z2645,Z3691⟩,⟨Z897,(R u37 Z1909 37),Z2839,(R Z3944 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4089,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1154 u151 151),(R (R Z2196 u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z406,Z1447,(R u79 Z2427 79),Z3489⟩,⟨(R u79 Z657 79),(R u106 (R u100 Z1753 100) 106),(R u100 Z2693 100),Z3817⟩,⟨Z933,(R u37 Z1961 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z3983⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1203 u32 32),(R u101 Z2307 101),Z3259⟩,⟨Z465,Z1519,Z2485,Z3550⟩,⟨(R u79 Z772 79),Z1809,Z2768,Z3904⟩,⟨Z990,(R u101 Z2000 101),(R u57 Z2924 57),Z4012⟩⟩,⟨⟨⟨Z155,Z4142,Z155,Z155⟩,(R u57 Z1242 57),(R u106 Z2356 106),(R u96 Z3303 96)⟩,⟨(R (R Z538 u15 15) u27 27),(R u96 Z1586 96),(R Z2588 u122 122),Z3635⟩,⟨(R u79 Z812 79),(R u37 Z1882 37),Z2803,(R Z3924 u27 27)⟩,⟨(R u85 Z1060 85),(R u100 Z2049 100),(R (R u121 Z2945 121) u122 122),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4059 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z335 79),Z4163,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1393,(R u79 Z2412 79),Z3373⟩,⟨Z576,(R u37 (R u1 Z1672 1) 37),(R u100 Z2676 100),Z3742⟩,⟨Z903,(R u101 Z1932 101),Z2849,(R Z3951 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4093,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),(R Z2219 u108 108),(R Z3205 u122 122)⟩,⟨(R Z429 u137 137),(R u21 Z1456 21),Z2437,Z3500⟩,⟨Z683,Z1765,(R u37 (R u21 Z2716 21) 37),Z3823⟩,⟨(R Z957 u27 27),(R u37 Z1972 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z3989⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4130,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1216 96),(R u101 Z2317 101),Z3263⟩,⟨Z476,(R u96 Z1530 96),(R u57 Z2490 57),Z3560⟩,⟨(R u79 Z776 79),(R u100 Z1850 100),Z2777,Z3910⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2025,(R u57 Z2928 57),(R Z4018 u27 27)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4146,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u121 Z1271 121),(R u106 Z2367 106),Z3307⟩,⟨(R u79 Z544 79),(R u79 Z1591 79),(R Z2593 u122 122),Z3644⟩,⟨(R u96 Z823 96),(R u101 Z1891 101),Z2812,Z3931⟩,⟨(R u85 Z1065 85),(R u100 Z2054 100),(R u121 Z3029 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4063 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1128,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3155⟩,⟨⟨Z353,Z4167,Z353,Z353⟩,(R u96 (R u92 Z1427 92) 96),Z2416,Z3417⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R u100 Z2681 100),Z3752⟩,⟨Z921,(R u101 Z1937 101),Z2855,(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4097,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),Z2276,(R Z3210 u122 122)⟩,⟨(R u65 Z441 65),(R Z1470 u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3506⟩,⟨(R Z693 u142 142),(R Z1788 u36 36),(R u101 (R u85 Z2742 85) 101),Z3866⟩,⟨Z972,(R u101 Z1986 101),Z2901,Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4134,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1221,Z2333,(R u96 Z3294 96)⟩,⟨(R u106 Z500 106),Z1553,Z2541,Z3606⟩,⟨Z792,(R (R u100 Z1866 100) u108 108),Z2792,Z3915⟩,⟨Z1027,(R Z2034 u36 36),(R u121 Z2937 121),Z4025⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4151,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1282,Z2382,Z3311⟩,⟨(R u79 Z550 79),(R u79 Z1599 79),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3661⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1896 101),Z2816,Z3935⟩,⟨Z1076,Z2061,(R u121 Z3039 121),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4049,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1083 21),(R u121 (R u106 Z2096 106) 121),Z3105⟩,⟨⟨Z247,Z4156,Z247,Z247⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2390,Z3322⟩,⟨(R u79 Z557 79),(R u96 (R u92 Z1645 92) 96),Z2642,Z3670⟩,⟨Z883,(R u37 Z1906 37),Z2832,(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4086,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1140 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z403,(R u96 (R u92 Z1438 92) 96),(R u79 Z2424 79),Z3446⟩,⟨Z625,(R u106 (R u100 Z1749 100) 106),(R u100 Z2689 100),Z3774⟩,⟨Z929,Z1958,Z2863,(R Z3960 u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4102,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1192,(R u37 Z2291 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z459,Z1510,(R Z2482 u108 108),Z3524⟩,⟨(R u79 Z761 79),(R u100 Z1800 100),Z2765,Z3900⟩,⟨Z985,(R u101 Z1997 101),Z2910,Z4007⟩⟩,⟨⟨⟨Z141,Z4139,Z141,Z141⟩,(R u96 Z1228 96),Z2349,(R u96 Z3299 96)⟩,⟨Z516,(R u96 Z1583 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3613⟩,⟨(R u96 (R u79 Z809 79) 96),(R u37 Z1873 37),Z2797,Z3921⟩,⟨(R u21 Z1049 21),Z2046,(R u121 Z2942 121),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4056 u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨⟨(R u79 Z331 79),Z4160,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1339 u122 122),(R Z2408 u15 15),Z3328⟩,⟨Z566,(R u96 Z1656 96),Z2646,Z3692⟩,⟨Z898,(R u37 Z1910 37),Z2840,(R (R Z3945 u27 27) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4090,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),Z2211,Z3187⟩,⟨(R u1 Z408 1),(R u21 Z1449 21),(R u79 Z2428 79),Z3491⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1754 100),Z2695,Z3818⟩,⟨Z936,(R u37 Z1969 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z3984⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4127,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1206 u32 32),(R u101 Z2310 101),Z3260⟩,⟨Z470,Z1520,(R Z2486 u108 108),Z3551⟩,⟨(R u79 Z773 79),Z1811,Z2770,Z3905⟩,⟨Z992,Z2009,(R u57 Z2925 57),Z4014⟩⟩,⟨⟨⟨Z158,Z4143,Z158,Z158⟩,(R u57 Z1245 57),Z2358,Z3304⟩,⟨(R u79 Z539 79),(R u96 (R u79 Z1587 79) 96),(R Z2589 u122 122),Z3639⟩,⟨(R u96 (R u79 Z813 79) 96),(R u37 (R Z1888 u5 5) 37),Z2804,Z3926⟩,⟨(R u85 Z1061 85),(R u100 Z2050 100),(R u121 Z3026 121),(R Z4034 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4060 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1110 85),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3138 121)⟩,⟨⟨Z336,Z4164,Z336,Z336⟩,(R u96 (R u92 Z1421 92) 96),Z2413,Z3380⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),Z2677,Z3746⟩,⟨Z904,(R u101 Z1933 101),Z2850,(R Z3952 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4094,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),(R Z2220 u108 108),(R Z3206 u122 122)⟩,⟨(R u65 Z434 65),(R u21 Z1458 21),Z2439,Z3501⟩,⟨Z684,Z1782,(R u37 (R u21 Z2719 21) 37),Z3824⟩,⟨(R Z962 u27 27),(R u37 Z1974 37),Z2886,Z3991⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4131,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1217 96),Z2325,Z3291⟩,⟨(R Z484 u42 42),(R u96 Z1537 96),Z2511,Z3598⟩,⟨Z777,(R u100 Z1851 100),Z2778,Z3911⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2026,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4020⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4147,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u121 Z1274 121),Z2369,(R u96 Z3308 96)⟩,⟨(R u79 Z545 79),(R u79 Z1595 79),Z2594,Z3645⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1892 101),Z2813,Z3932⟩,⟨(R u85 Z1066 85),(R u100 Z2055 100),(R u121 Z3036 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4064 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,Z2170,Z3158⟩,⟨Z371,(R u96 (R u92 Z1431 92) 96),(R u79 Z2417 79),Z3420⟩,⟨(R u92 Z594 92),(R u101 (R u65 Z1703 65) 101),(R u100 Z2683 100),Z3754⟩,⟨Z922,(R u101 Z1939 101),Z2856,(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4098,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,(R u37 Z2278 37),Z3211⟩,⟨(R u65 Z443 65),(R u85 Z1475 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3517⟩,⟨(R Z694 u142 142),(R u100 Z1796 100),(R u101 (R u85 Z2745 85) 101),Z3868⟩,⟨Z980,(R u101 Z1987 101),Z2906,Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4135,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1222 96),Z2339,Z3295⟩,⟨(R u106 Z501 106),(R (R (R Z1574 u15 15) u27 27) u32 32),Z2548,Z3608⟩,⟨Z795,(R u100 Z1867 100),Z2793,Z3916⟩,⟨(R u92 Z1029 92),(R u100 Z2042 100),(R u121 Z2938 121),Z4026⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4152,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1288,Z2383,Z3317⟩,⟨(R u79 Z551 79),(R u96 (R u92 Z1637 92) 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3663⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1898 101),Z2823,Z3936⟩,⟨(R u21 Z1077 21),Z2064,(R u121 Z3040 121),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4051 u27 27),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1085 21),(R u121 (R u106 Z2100 106) 121),(R u57 Z3106 57)⟩,⟨⟨(R Z270 u5 5),Z4157,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2394,Z3323⟩,⟨Z558,(R u96 Z1646 96),Z2643,Z3689⟩,⟨Z894,(R u37 Z1907 37),Z2837,(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4087,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z404,(R u96 (R u92 Z1439 92) 96),Z2425,Z3449⟩,⟨(R (R Z639 u5 5) u15 15),(R u100 Z1750 100),(R u100 Z2690 100),Z3810⟩,⟨Z930,(R u37 Z1959 37),Z2869,Z3981⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4124,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1195,(R Z2299 u173 173),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z460,Z1517,(R Z2483 u108 108),Z3525⟩,⟨(R u79 Z765 79),(R u100 Z1801 100),Z2766,Z3901⟩,⟨Z988,(R u101 Z1998 101),Z2911,Z4008⟩⟩,⟨⟨⟨Z149,Z4140,Z149,Z149⟩,Z1231,(R Z2351 u42 42),(R u96 Z3300 96)⟩,⟨Z521,(R u96 Z1584 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3632⟩,⟨(R u79 Z810 79),(R u37 Z1875 37),Z2798,Z3922⟩,⟨(R u21 Z1050 21),Z2047,(R u121 Z2943 121),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4057 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R u106 Z2150 106),(R u57 Z3118 57)⟩,⟨⟨Z333,Z4161,Z333,Z333⟩,(R u92 Z1375 92),Z2409,Z3351⟩,⟨Z567,Z1659,Z2674,Z3694⟩,⟨Z899,(R u37 Z1911 37),Z2841,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4091,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),(R Z2217 u108 108),Z3198⟩,⟨(R u1 Z417 1),(R u21 Z1452 21),Z2429,Z3495⟩,⟨Z674,(R u106 Z1755 106),Z2700,Z3820⟩,⟨Z943,(R u37 Z1970 37),(R (R Z2882 u52 52) u184 184),(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1213 96),(R u101 Z2311 101),Z3261⟩,⟨Z471,(R Z1521 u32 32),(R Z2487 u108 108),Z3555⟩,⟨(R u79 Z774 79),Z1817,Z2771,Z3908⟩,⟨Z995,Z2011,(R u57 Z2926 57),Z4016⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4144,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1256 u27 27),(R u106 Z2361 106),(R u96 Z3305 96)⟩,⟨Z542,(R u96 Z1588 96),(R Z2591 u122 122),Z3641⟩,⟨(R u96 Z820 96),(R u101 Z1889 101),Z2806,Z3927⟩,⟨(R u85 Z1062 85),Z2051,(R u121 Z3027 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4061 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1111 85),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3143 121)⟩,⟨⟨(R u79 Z343 79),Z4165,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u96 (R u92 Z1425 92) 96),Z2414,Z3382⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),(R u100 Z2679 100),Z3747⟩,⟨Z906,(R u101 Z1934 101),Z2851,(R Z3953 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4095,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1168 85),(R Z2221 u108 108),(R Z3207 u122 122)⟩,⟨(R u65 Z437 65),(R u21 Z1461 21),Z2444,Z3503⟩,⟨Z687,Z1785,(R u37 (R u21 Z2720 21) 37),Z3825⟩,⟨Z969,(R Z1983 u167 167),Z2888,Z3992⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4132,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1218,Z2329,Z3292⟩,⟨(R u106 Z489 106),(R u96 Z1539 96),(R u121 Z2516 121),Z3599⟩,⟨Z788,(R u100 Z1854 100),Z2790,Z3913⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2031,(R u121 Z2935 121),Z4021⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4149,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u121 Z1277 121),(R u106 Z2372 106),(R u96 Z3309 96)⟩,⟨Z547,(R u79 Z1596 79),Z2606,Z3649⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1894 101),Z2814,Z3933⟩,⟨(R u85 Z1068 85),(R u100 Z2056 100),(R u121 Z3037 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4083,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),Z2181,Z3167⟩,⟨Z400,(R u96 (R u92 Z1432 92) 96),(R u79 Z2418 79),Z3424⟩,⟨(R u92 Z603 92),(R u101 (R u65 Z1704 65) 101),Z2684,Z3755⟩,⟨Z924,(R u101 Z1940 101),Z2858,(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4099,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R u37 Z2281 37),Z3231⟩,⟨(R u65 Z446 65),Z1500,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3519⟩,⟨(R Z695 u142 142),(R u100 Z1797 100),(R u101 (R u85 Z2746 85) 101),Z3895⟩,⟨Z982,(R u101 Z1988 101),Z2907,Z4001⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4136,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1223 96),Z2343,Z3296⟩,⟨(R u106 Z505 106),(R (R (R Z1576 u15 15) u27 27) u32 32),Z2560,Z3610⟩,⟨(R (R Z798 u15 15) u32 32),(R (R u100 Z1868 100) u108 108),Z2794,Z3917⟩,⟨Z1038,(R u100 Z2043 100),(R u121 Z2939 121),Z4027⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4153,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1293,Z2385,Z3318⟩,⟨Z554,(R u96 (R u92 Z1639 92) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3665⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1901 101),Z2824,Z3937⟩,⟨(R u21 Z1078 21),(R u57 Z2076 57),(R u121 Z3041 121),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4052 u27 27),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1103 85),(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4158,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2399,Z3325⟩,⟨Z562,(R u96 (R u92 Z1650 92) 96),Z2644,Z3690⟩,⟨Z896,(R u37 Z1908 37),Z2838,(R Z3943 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4088,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z405,(R u92 Z1444 92),(R u79 Z2426 79),Z3469⟩,⟨(R (R Z642 u5 5) u15 15),(R u106 (R u100 Z1752 100) 106),(R u100 Z2692 100),Z3816⟩,⟨Z932,(R u37 Z1960 37),Z2875,Z3982⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4125,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1201,(R u101 Z2304 101),Z3258⟩,⟨Z462,Z1518,(R Z2484 u108 108),Z3545⟩,⟨(R u79 Z771 79),Z1808,Z2767,(R Z3902 u27 27)⟩,⟨Z989,(R u101 Z1999 101),(R u57 Z2923 57),Z4010⟩⟩,⟨⟨⟨Z152,Z4141,Z152,Z152⟩,Z1235,(R Z2354 u42 42),Z3301⟩,⟨(R (R Z533 u15 15) u27 27),(R u96 (R u79 Z1585 79) 96),Z2579,Z3633⟩,⟨(R u96 (R u79 Z811 79) 96),(R u37 Z1879 37),Z2802,Z3923⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2048 100),(R u121 Z2944 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4058 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1108 85),(R u106 Z2161 106),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z334 79),Z4162,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1384,Z2411,Z3359⟩,⟨Z570,(R u37 (R u1 Z1666 1) 37),Z2675,Z3696⟩,⟨Z901,(R u37 Z1913 37),Z2842,(R Z3948 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4092,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),(R Z2218 u108 108),Z3204⟩,⟨(R u1 Z421 1),(R u21 Z1455 21),Z2435,Z3496⟩,⟨Z678,(R u106 Z1758 106),(R u37 (R u21 Z2710 21) 37),Z3821⟩,⟨Z946,(R u37 Z1971 37),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4129,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1214,(R u101 Z2316 101),Z3262⟩,⟨Z473,(R u96 Z1527 96),Z2488,Z3559⟩,⟨(R u79 Z775 79),(R u100 Z1847 100),Z2776,Z3909⟩,⟨Z1001,Z2019,(R u57 Z2927 57),Z4017⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4145,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u121 Z1265 121),(R u106 Z2366 106),(R u96 Z3306 96)⟩,⟨(R u79 Z543 79),(R u96 (R u79 Z1589 79) 96),(R Z2592 u122 122),Z3642⟩,⟨(R u96 Z822 96),(R u101 Z1890 101),Z2811,Z3930⟩,⟨(R u85 Z1064 85),Z2052,(R u121 Z3028 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4062 u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1112 85),(R (R u106 Z2168 106) u122 122),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z346 79),Z4166,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u96 (R u92 Z1426 92) 96),(R u79 Z2415 79),Z3412⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2680,Z3750⟩,⟨Z908,(R u101 Z1936 101),Z2852,(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4096,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),Z2222,(R Z3209 u122 122)⟩,⟨(R u65 Z440 65),(R u21 Z1462 21),Z2450,Z3505⟩,⟨Z690,(R Z1787 u36 36),(R u101 (R u85 Z2736 85) 101),Z3854⟩,⟨Z971,(R u101 Z1985 101),Z2899,Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4133,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1219 96),Z2332,Z3293⟩,⟨(R u106 Z495 106),(R u96 Z1541 96),Z2537,Z3604⟩,⟨Z790,(R (R u100 Z1865 100) u108 108),Z2791,Z3914⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2033 u36 36),(R u121 Z2936 121),Z4024⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4150,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u121 Z1280 121),(R Z2379 u78 78),(R u96 Z3310 96)⟩,⟨Z548,(R u79 Z1598 79),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3651⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1895 101),Z2815,Z3934⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2057,(R u121 Z3038 121),Z4043⟩⟩⟩,⟨⟨⟨⟨Z35,Z4084,Z35,Z35⟩,(R u21 Z1131 21),Z2188,Z3168⟩,⟨Z401,(R u96 (R u92 Z1433 92) 96),Z2420,Z3427⟩,⟨(R Z613 u108 108),Z1712,(R u100 Z2685 100),Z3756⟩,⟨Z925,(R u101 Z1941 101),Z2859,(R Z3958 u78 78)⟩⟩,⟨⟨⟨Z87,Z4100,Z87,Z87⟩,Z1188,(R u37 Z2284 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z450 65),Z1506,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3521⟩,⟨(R u79 Z755 79),(R u100 Z1798 100),Z2753,(R Z3896 u78 78)⟩,⟨Z983,(R u101 Z1995 101),Z2908,Z4002⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4137,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1225 96),Z2344,(R u96 Z3297 96)⟩,⟨(R Z506 u78 78),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3611⟩,⟨(R (R Z801 u15 15) u32 32),(R (R u100 Z1869 100) u108 108),Z2795,(R Z3918 u78 78)⟩,⟨(R u21 Z1044 21),(R u100 Z2044 100),(R u121 Z2940 121),Z4028⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4154,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1305,Z2387,Z3319⟩,⟨(R u79 Z555 79),(R u96 (R u92 Z1643 92) 96),Z2630,Z3666⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R Z1904 u69 69) 101),Z2827,Z3938⟩,⟨(R u21 Z1080 21),(R u57 Z2080 57),Z3052,Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
